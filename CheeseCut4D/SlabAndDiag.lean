/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCut4D.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Lemma K (Exact 4-Slab Identity) and 4D Diagonal-Line Decomposition

Proves unconditionally over `ℝ⁴`:
* `lemmaK_four_slabs`: for every `n ≥ 1`, strictly positive normal `v > 0`, and generic
  offset `t`, `cutCount4 n v t = ∑ k : Fin 4, slabCount4 n v k (t - prefixSum4 v k.castSucc)`.
* For `n ≥ 1`, `∀ i, 0 < v i` and `IsGeneric4 n v t`, `lemmaK_tail_form` gives
  `cutCount4 n v t + ∑ k, (tailCount3 n (dropCoord k v) α_k + tailCount3 n (dropCoord k v) β_k) = 4 n³`.
  For `n ≥ 1` and arbitrary `v, t`, `lemmaK_alpha_add_beta` gives
  `α_k + β_k = (n - 1) W - (2n - 1) v_k`.
* `diag_line_partition_4`: for any `n : ℕ`, partition of `(Fin 4 → Fin n)` into
  `n⁴ - (n - 1)⁴` diagonal lines parallel to `(1, 1, 1, 1)` (in `ℕ` subtraction: `0` at
  `n = 0`, and `4n³ - 6n² + 4n - 1` for `n ≥ 1`); for any coordinatewise nonnegative normal
  `v ≥ 0` with positive coordinate sum `∑ i, v i > 0`, each diagonal line is cut at most once.
* `diag_line_cut_identity` (Identity (7.1)): for `n ≥ 1`, strictly positive normal `v > 0`
  (`∀ i, 0 < v i`), and generic offset `t` (`IsGeneric4 n v t`),
  `cutCount4 n v t + (missedLower n v t).card + (missedUpper n v t).card = n⁴ - (n - 1)⁴`.
* `cutCount4_le_diag_lines`: for every nonzero hyperplane `(v, t)` and `n ≥ 1`,
  `cutCount4 n v t ≤ n⁴ - (n - 1)⁴`.
-/

@[expose] public section

namespace CheeseCut4D

open Finset

/-! ### Prefix sums, 3D projections, and genericity -/

/-- Prefix sum `c_k = ∑_{i < k} v_i` for `k : Fin 5`. -/
def prefixSum4 (v : Fin 4 → ℝ) (k : Fin 5) : ℝ :=
  ∑ i : Fin 4, if (i : ℕ) < (k : ℕ) then v i else 0

lemma prefixSum4_zero (v : Fin 4 → ℝ) : prefixSum4 v 0 = 0 := by
  unfold prefixSum4
  simp

lemma prefixSum4_last (v : Fin 4 → ℝ) : prefixSum4 v 4 = ∑ i : Fin 4, v i := by
  unfold prefixSum4
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : ℕ) < 4 := i.isLt
  simp [hi]

lemma prefixSum4_succ (v : Fin 4 → ℝ) (k : Fin 4) :
    prefixSum4 v k.succ = prefixSum4 v k.castSucc + v k := by
  unfold prefixSum4
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have h1 : (if (k : ℕ) < (k.succ : ℕ) then v k else 0) = v k := by
    simp
  have h2 : (if (k : ℕ) < (k.castSucc : ℕ) then v k else 0) = 0 := by
    simp
  have hrest : ∑ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k.succ : ℕ) then v i else 0) =
      ∑ i ∈ Finset.univ.erase k, (if (i : ℕ) < (k.castSucc : ℕ) then v i else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hik : (i : ℕ) ≠ (k : ℕ) := by
      intro h; exact Finset.ne_of_mem_erase hi (Fin.ext h)
    have hiff : (i : ℕ) < (k : ℕ) + 1 ↔ (i : ℕ) < (k : ℕ) := by omega
    simp only [Fin.val_succ, Fin.val_castSucc, hiff]
  rw [h1, h2, hrest]
  ring

lemma prefixSum4_mono {v : Fin 4 → ℝ} (hv : ∀ i, 0 ≤ v i) {a b : Fin 5} (hab : a ≤ b) :
    prefixSum4 v a ≤ prefixSum4 v b := by
  unfold prefixSum4
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (lt_of_lt_of_le h1 hab)
  · exact hv i
  · exact le_rfl

/-- Offset `t` is generic for `(n, v)` if `t ≠ v · z + c_k` for every cell `z` and `k : Fin 5`. -/
def IsGeneric4 (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) : Prop :=
  ∀ z : Fin 4 → Fin n, ∀ k : Fin 5,
    t ≠ dot4 v (fun i => (z i : ℕ)) + prefixSum4 v k

/-- The finite set of non-generic offsets for `(n, v)`. -/
noncomputable def badOffsets4 (n : ℕ) (v : Fin 4 → ℝ) : Finset ℝ :=
  ((Finset.univ : Finset (Fin 4 → Fin n)) ×ˢ (Finset.univ : Finset (Fin 5))).image
    (fun p => dot4 v (fun i => (p.1 i : ℕ)) + prefixSum4 v p.2)

lemma not_mem_badOffsets4_iff (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) :
    t ∉ badOffsets4 n v ↔ IsGeneric4 n v t := by
  unfold badOffsets4 IsGeneric4
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, true_and,
    Prod.exists, not_exists]
  constructor
  · intro h z k heq; exact h z k heq.symm
  · intro h z k heq; exact h z k heq.symm

/-- Drop coordinate `k` from a 4-tuple, yielding a 3-tuple. -/
def dropCoord {α : Type*} (k : Fin 4) (f : Fin 4 → α) : Fin 3 → α :=
  fun j => f (k.succAbove j)

/-- 3D inner product `w · y`. -/
def dot3 (w : Fin 3 → ℝ) (y : Fin 3 → ℕ) : ℝ :=
  ∑ j : Fin 3, w j * (y j : ℝ)

lemma dot4_insertNth (v : Fin 4 → ℝ) (k : Fin 4) (m : ℕ) (y : Fin 3 → ℕ) :
    dot4 v (k.insertNth m y) = dot3 (dropCoord k v) y + v k * (m : ℝ) := by
  unfold dot4 dot3 dropCoord
  rw [Fin.sum_univ_succAbove _ k]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  ring

lemma sum_dropCoord (v : Fin 4 → ℝ) (k : Fin 4) :
    ∑ j : Fin 3, dropCoord k v j = (∑ i : Fin 4, v i) - v k := by
  unfold dropCoord
  have h := Fin.sum_univ_succAbove v k
  linarith

/-! ### Lemma K: Exact 4-Slab Identity -/

open Classical in
/-- `S_k(τ)`: number of 3D lattice points `y ∈ {0..n-1}³` in the open slab
`τ - n v_k < v^(k) · y < τ`. -/
noncomputable def slabCount4 (n : ℕ) (v : Fin 4 → ℝ) (k : Fin 4) (tau : ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin 3 → Fin n)).filter (fun y =>
    tau - (n : ℝ) * v k < dot3 (dropCoord k v) (fun j => (y j : ℕ)) ∧
    dot3 (dropCoord k v) (fun j => (y j : ℕ)) < tau)).card

open Classical in
/-- `T_k(c)`: number of 3D lattice points `a ∈ {0..n-1}³` with `w · a < c`. -/
noncomputable def tailCount3 (n : ℕ) (w : Fin 3 → ℝ) (c : ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin 3 → Fin n)).filter (fun a =>
    dot3 w (fun j => (a j : ℕ)) < c)).card

/-- A strictly increasing progression of step `d > 0` avoiding `tau` crosses `tau` at a unique
index `m : Fin n` iff `a < tau < a + n * d`. -/
private lemma exists_unique_step_crossing {n : ℕ} (hn : 1 ≤ n) {a d tau : ℝ} (hd : 0 < d)
    (havoid : ∀ m : ℕ, m ≤ n → a + d * (m : ℝ) ≠ tau) :
    (tau - (n : ℝ) * d < a ∧ a < tau) ↔
      ∃! m : Fin n, tau - d < a + d * (m.1 : ℝ) ∧ a + d * (m.1 : ℝ) < tau := by
  constructor
  · rintro ⟨hlo, hhi⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun m => a + d * (m.1 : ℝ) < tau)
    have h0 : (⟨0, by omega⟩ : Fin n) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero, mul_zero,
        add_zero]
      exact hhi
    have hne : S.Nonempty := ⟨⟨0, by omega⟩, h0⟩
    let m₀ := S.max' hne
    have hm₀_mem : m₀ ∈ S := Finset.max'_mem S hne
    have hm₀_lt : a + d * (m₀.1 : ℝ) < tau := (Finset.mem_filter.1 hm₀_mem).2
    have hm₀_gt : tau - d < a + d * (m₀.1 : ℝ) := by
      have hne_succ : a + d * ((m₀.1 + 1 : ℕ) : ℝ) ≠ tau :=
        havoid (m₀.1 + 1) (by omega)
      have hnot_lt : ¬(a + d * ((m₀.1 + 1 : ℕ) : ℝ) < tau) := by
        intro hlt
        by_cases hlast : m₀.1 + 1 < n
        · have hmem : (⟨m₀.1 + 1, hlast⟩ : Fin n) ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hlt
          have hle := Finset.le_max' S ⟨m₀.1 + 1, hlast⟩ hmem
          have : m₀.1 + 1 ≤ m₀.1 := hle
          omega
        · have heq : m₀.1 + 1 = n := by omega
          rw [heq] at hlt
          linarith
      have hgt : tau < a + d * ((m₀.1 + 1 : ℕ) : ℝ) :=
        lt_of_le_of_ne (not_lt.1 hnot_lt) hne_succ.symm
      push_cast at hgt
      linarith
    refine ⟨m₀, ⟨hm₀_gt, hm₀_lt⟩, ?_⟩
    rintro m ⟨h1, h2⟩
    by_contra hne_m
    have hlt_or : m.1 + 1 ≤ m₀.1 ∨ m₀.1 + 1 ≤ m.1 := by
      have : m.1 ≠ m₀.1 := fun h => hne_m (Fin.ext h)
      omega
    rcases hlt_or with h | h
    · have hr : (m.1 : ℝ) + 1 ≤ (m₀.1 : ℝ) := by exact_mod_cast h
      nlinarith
    · have hr : (m₀.1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast h
      nlinarith
  · rintro ⟨m, ⟨h1, h2⟩, _⟩
    have hm0 : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg _
    have hmn : (m.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast m.isLt
    constructor <;> nlinarith

/-- **Lemma K (Four-Slab Identity):** For `n ≥ 1`, `v > 0`, and generic offset `t`,
`cutCount4 n v t = ∑ k : Fin 4, slabCount4 n v k (t - prefixSum4 v k.castSucc)`. -/
theorem lemmaK_four_slabs {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} {t : ℝ}
    (hv : ∀ i, 0 < v i) (hgen : IsGeneric4 n v t) :
    cutCount4 n v t = ∑ k : Fin 4, slabCount4 n v k (t - prefixSum4 v k.castSucc) := by
  classical
  have hW_pos : 0 < ∑ i : Fin 4, v i :=
    Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  -- Partition cutSet4 into 4 disjoint classes C k where v·z + c_k < t < v·z + c_{k+1}
  let classSet (k : Fin 4) : Finset (Fin 4 → Fin n) :=
    (Finset.univ : Finset (Fin 4 → Fin n)).filter (fun z =>
      dot4 v (fun i => (z i : ℕ)) + prefixSum4 v k.castSucc < t ∧
      t < dot4 v (fun i => (z i : ℕ)) + prefixSum4 v k.succ)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4))) classSet := by
    intro k1 _ k2 _ hne
    change Disjoint (classSet k1) (classSet k2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [classSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz1 hz2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hle : k1.succ ≤ k2.castSucc := by
        change k1.1 + 1 ≤ k2.1; exact hlt
      have hpm := prefixSum4_mono (fun i => (hv i).le) hle
      linarith
    · have hle : k2.succ ≤ k1.castSucc := by
        change k2.1 + 1 ≤ k1.1; exact hlt
      have hpm := prefixSum4_mono (fun i => (hv i).le) hle
      linarith
  have hunion : cutSet4 n v t = (Finset.univ : Finset (Fin 4)).biUnion classSet := by
    ext z
    simp only [mem_cutSet4, meets4_iff_nonneg (fun i => (hv i).le) hW_pos, Finset.mem_biUnion,
      Finset.mem_univ, true_and, classSet, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      -- Find largest k : Fin 5 with dot4 v z + prefixSum4 v k < t
      let S : Finset (Fin 5) := Finset.univ.filter
        (fun k => dot4 v (fun i => (z i : ℕ)) + prefixSum4 v k < t)
      have h0 : (0 : Fin 5) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, prefixSum4_zero, add_zero]
        exact h1
      let k₀ := S.max' ⟨0, h0⟩
      have hk₀_lt : dot4 v (fun i => (z i : ℕ)) + prefixSum4 v k₀ < t :=
        (Finset.mem_filter.1 (Finset.max'_mem S ⟨0, h0⟩)).2
      have hk₀_ne4 : k₀.1 < 4 := by
        by_contra h4
        have hk4 : k₀ = 4 := Fin.ext (by omega)
        rw [hk4, prefixSum4_last] at hk₀_lt
        linarith
      let k : Fin 4 := ⟨k₀.1, hk₀_ne4⟩
      have hk_cast : k.castSucc = k₀ := Fin.ext rfl
      refine ⟨k, by rwa [hk_cast], ?_⟩
      have hne_succ : t ≠ dot4 v (fun i => (z i : ℕ)) + prefixSum4 v k.succ := hgen z k.succ
      have hnot_lt : ¬(dot4 v (fun i => (z i : ℕ)) + prefixSum4 v k.succ < t) := by
        intro hlt
        have hmem : k.succ ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
        have hle := Finset.le_max' S k.succ hmem
        have : k.1 + 1 ≤ k₀.1 := hle
        change k₀.1 + 1 ≤ k₀.1 at this
        omega
      exact lt_of_le_of_ne (not_lt.1 hnot_lt) hne_succ
    · rintro ⟨k, h1, h2⟩
      have hlo := prefixSum4_mono (fun i => (hv i).le) (Fin.zero_le k.castSucc)
      have hhi := prefixSum4_mono (fun i => (hv i).le) (show k.succ ≤ 4 from Fin.le_last _)
      rw [prefixSum4_zero] at hlo
      rw [prefixSum4_last] at hhi
      exact ⟨by linarith, by linarith⟩
  rw [show cutCount4 n v t = (cutSet4 n v t).card from rfl, hunion,
      Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro k _
  -- Bijection between classSet k and the slab Finset via z ↦ dropCoord k z
  let slabSet := (Finset.univ : Finset (Fin 3 → Fin n)).filter (fun y =>
    (t - prefixSum4 v k.castSucc) - (n : ℝ) * v k < dot3 (dropCoord k v) (fun j => (y j : ℕ)) ∧
    dot3 (dropCoord k v) (fun j => (y j : ℕ)) < t - prefixSum4 v k.castSucc)
  change (classSet k).card = slabSet.card
  -- Every z ∈ classSet k projects to slabSet, and every y ∈ slabSet has a unique lift in classSet k
  have havoid : ∀ (y : Fin 3 → Fin n) (m : ℕ), m ≤ n →
      dot3 (dropCoord k v) (fun j => (y j : ℕ)) + v k * (m : ℝ) ≠
        t - prefixSum4 v k.castSucc := by
    intro y m hm heq
    by_cases hmn : m < n
    · let z : Fin 4 → Fin n := k.insertNth ⟨m, hmn⟩ y
      have hdot : dot4 v (fun i => (z i : ℕ)) =
          dot3 (dropCoord k v) (fun j => (y j : ℕ)) + v k * (m : ℝ) := by
        have hfun : (fun i => (z i : ℕ)) = k.insertNth m (fun j => (y j : ℕ)) := by
          funext i
          refine Fin.succAboveCases k ?_ ?_ i
          · simp [z]
          · intro j; simp [z]
        rw [hfun, dot4_insertNth]
      exact hgen z k.castSucc (by linarith)
    · have hmeq : m = n := by omega
      rw [hmeq] at heq
      let z : Fin 4 → Fin n := k.insertNth ⟨n - 1, by omega⟩ y
      have hdot : dot4 v (fun i => (z i : ℕ)) =
          dot3 (dropCoord k v) (fun j => (y j : ℕ)) + v k * ((n - 1 : ℕ) : ℝ) := by
        have hfun : (fun i => (z i : ℕ)) = k.insertNth (n - 1) (fun j => (y j : ℕ)) := by
          funext i
          refine Fin.succAboveCases k ?_ ?_ i
          · simp [z]
          · intro j; simp [z]
        rw [hfun, dot4_insertNth]
      have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
      have hps := prefixSum4_succ v k
      rw [← hn1] at heq
      exact hgen z k.succ (by linarith)
  have hcond_eq : ∀ (z : Fin 4 → Fin n),
      z ∈ classSet k ↔
        (t - prefixSum4 v k.castSucc) - v k <
          dot3 (dropCoord k v) (fun j => ((dropCoord k z) j : ℕ)) + v k * ((z k).1 : ℝ) ∧
        dot3 (dropCoord k v) (fun j => ((dropCoord k z) j : ℕ)) + v k * ((z k).1 : ℝ) <
          t - prefixSum4 v k.castSucc := by
    intro z
    have hdot : dot4 v (fun i => (z i : ℕ)) =
        dot3 (dropCoord k v) (fun j => ((dropCoord k z) j : ℕ)) + v k * ((z k).1 : ℝ) := by
      have hfun : (fun i => (z i : ℕ)) =
          k.insertNth (z k).1 (fun j => ((dropCoord k z) j : ℕ)) := by
        funext i
        refine Fin.succAboveCases k ?_ ?_ i
        · simp
        · intro j; simp [dropCoord]
      rw [hfun, dot4_insertNth]
    have hps := prefixSum4_succ v k
    simp only [classSet, Finset.mem_filter, Finset.mem_univ, true_and, hdot, hps]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  -- Use Finset.card_bij on dropCoord k : classSet k → slabSet
  apply Finset.card_bij (fun z _ => dropCoord k z)
  · intro z hz
    simp only [slabSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [exists_unique_step_crossing hn (hv k) (havoid (dropCoord k z))]
    have hzc := (hcond_eq z).1 hz
    refine ⟨z k, hzc, ?_⟩
    rintro m ⟨h1, h2⟩
    by_contra hne_m
    have hlt_or : m.1 + 1 ≤ (z k).1 ∨ (z k).1 + 1 ≤ m.1 := by
      have : m.1 ≠ (z k).1 := fun h => hne_m (Fin.ext h)
      omega
    rcases hlt_or with h | h
    · have hr : (m.1 : ℝ) + 1 ≤ ((z k).1 : ℝ) := by exact_mod_cast h
      nlinarith [hv k]
    · have hr : ((z k).1 : ℝ) + 1 ≤ (m.1 : ℝ) := by exact_mod_cast h
      nlinarith [hv k]
  · intro z1 hz1 z2 hz2 hdrop
    have h1 := (hcond_eq z1).1 hz1
    have h2 := (hcond_eq z2).1 hz2
    rw [hdrop] at h1
    have hk_eq : z1 k = z2 k := by
      by_contra hne_k
      have hlt_or : (z1 k).1 + 1 ≤ (z2 k).1 ∨ (z2 k).1 + 1 ≤ (z1 k).1 := by
        have : (z1 k).1 ≠ (z2 k).1 := fun h => hne_k (Fin.ext h)
        omega
      rcases hlt_or with h | h
      · have hr : ((z1 k).1 : ℝ) + 1 ≤ ((z2 k).1 : ℝ) := by exact_mod_cast h
        nlinarith [hv k]
      · have hr : ((z2 k).1 : ℝ) + 1 ≤ ((z1 k).1 : ℝ) := by exact_mod_cast h
        nlinarith [hv k]
    funext i
    refine Fin.succAboveCases k ?_ ?_ i
    · exact hk_eq
    · intro j; exact congrFun hdrop j
  · intro y hy
    simp only [slabSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    obtain ⟨m, hm, _⟩ := (exists_unique_step_crossing hn (hv k) (havoid y)).1 hy
    let z : Fin 4 → Fin n := k.insertNth m y
    have hdz : dropCoord k z = y := by
      funext j; simp [dropCoord, z]
    refine ⟨z, ?_, hdz⟩
    rw [hcond_eq z, hdz]
    simpa [z] using hm

/-- **Lemma K (Tail Form):** For `n ≥ 1`, `v > 0`, and generic `t`,
with `α_k = (n - 1)(W - v_k) - t_k` and `β_k = t_k - n v_k`,
`cutCount4 n v t + ∑ k, (T_k(α_k) + T_k(β_k)) = 4 n³`. -/
theorem lemmaK_tail_form {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} {t : ℝ}
    (hv : ∀ i, 0 < v i) (hgen : IsGeneric4 n v t) :
    cutCount4 n v t + ∑ k : Fin 4,
      (tailCount3 n (dropCoord k v)
          (((n - 1 : ℕ) : ℝ) * ((∑ i, v i) - v k) - (t - prefixSum4 v k.castSucc)) +
       tailCount3 n (dropCoord k v)
          ((t - prefixSum4 v k.castSucc) - (n : ℝ) * v k)) = 4 * n ^ 3 := by
  classical
  rw [lemmaK_four_slabs hn hv hgen, ← Finset.sum_add_distrib]
  have hterm : ∀ k : Fin 4,
      slabCount4 n v k (t - prefixSum4 v k.castSucc) +
      (tailCount3 n (dropCoord k v)
          (((n - 1 : ℕ) : ℝ) * ((∑ i, v i) - v k) - (t - prefixSum4 v k.castSucc)) +
       tailCount3 n (dropCoord k v)
          ((t - prefixSum4 v k.castSucc) - (n : ℝ) * v k)) = n ^ 3 := by
    intro k
    set tk := t - prefixSum4 v k.castSucc
    set αk := ((n - 1 : ℕ) : ℝ) * ((∑ i, v i) - v k) - tk
    set βk := tk - (n : ℝ) * v k
    -- Map a ↦ (n - 1 - a_j) sends {dot3 < αk} bijectively to {tk < dot3}
    let refl3 : (Fin 3 → Fin n) ≃ (Fin 3 → Fin n) :=
      { toFun := fun a j => ⟨n - 1 - (a j).1, by omega⟩
        invFun := fun a j => ⟨n - 1 - (a j).1, by omega⟩
        left_inv := fun a => by funext j; ext; dsimp; omega
        right_inv := fun a => by funext j; ext; dsimp; omega }
    have hdot_refl : ∀ a : Fin 3 → Fin n,
        dot3 (dropCoord k v) (fun j => (refl3 a j : ℕ)) =
          ((n - 1 : ℕ) : ℝ) * ((∑ i, v i) - v k) - dot3 (dropCoord k v) (fun j => (a j : ℕ)) := by
      intro a
      unfold dot3
      have hterm' : ∀ j : Fin 3,
          dropCoord k v j * ((refl3 a j : ℕ) : ℝ) =
            dropCoord k v j * ((n - 1 : ℕ) : ℝ) - dropCoord k v j * ((a j : ℕ) : ℝ) := by
        intro j
        have hc : ((n - 1 - (a j).1 : ℕ) : ℝ) + ((a j).1 : ℝ) = ((n - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show n - 1 - (a j).1 + (a j).1 = n - 1 by omega)
        dsimp [refl3]
        calc dropCoord k v j * ((n - 1 - (a j).1 : ℕ) : ℝ)
            = dropCoord k v j * (((n - 1 : ℕ) : ℝ) - ((a j).1 : ℝ)) := by congr 1; linarith
          _ = dropCoord k v j * ((n - 1 : ℕ) : ℝ) - dropCoord k v j * ((a j).1 : ℝ) := by ring
      simp_rw [hterm', Finset.sum_sub_distrib, ← Finset.sum_mul, sum_dropCoord]
      ring
    let S_mid := (Finset.univ : Finset (Fin 3 → Fin n)).filter
      (fun y => βk < dot3 (dropCoord k v) (fun j => (y j : ℕ)) ∧
                dot3 (dropCoord k v) (fun j => (y j : ℕ)) < tk)
    let S_hi := (Finset.univ : Finset (Fin 3 → Fin n)).filter
      (fun y => tk < dot3 (dropCoord k v) (fun j => (y j : ℕ)))
    let S_lo := (Finset.univ : Finset (Fin 3 → Fin n)).filter
      (fun y => dot3 (dropCoord k v) (fun j => (y j : ℕ)) < βk)
    have hcard_hi : tailCount3 n (dropCoord k v) αk = S_hi.card := by
      unfold tailCount3
      apply Finset.card_nbij' (fun a => refl3 a) (fun a => refl3 a)
      · intro a ha
        simp only [S_hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [hdot_refl]; linarith
      · intro a ha
        simp only [S_hi, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        rw [hdot_refl]; linarith
      · intro a _; exact refl3.left_inv a
      · intro a _; exact refl3.right_inv a
    -- Genericity: dot3 y ≠ tk and dot3 y ≠ βk for all y
    have hne_tk : ∀ y : Fin 3 → Fin n, dot3 (dropCoord k v) (fun j => (y j : ℕ)) ≠ tk := by
      intro y heq
      let z : Fin 4 → Fin n := k.insertNth ⟨0, by omega⟩ y
      have hfun : (fun i => (z i : ℕ)) = k.insertNth 0 (fun j => (y j : ℕ)) := by
        funext i; refine Fin.succAboveCases k ?_ ?_ i <;> simp [z]
      have hdot : dot4 v (fun i => (z i : ℕ)) = dot3 (dropCoord k v) (fun j => (y j : ℕ)) := by
        rw [hfun, dot4_insertNth]; simp
      exact hgen z k.castSucc (by linarith)
    have hne_bk : ∀ y : Fin 3 → Fin n, dot3 (dropCoord k v) (fun j => (y j : ℕ)) ≠ βk := by
      intro y heq
      let z : Fin 4 → Fin n := k.insertNth ⟨n - 1, by omega⟩ y
      have hfun : (fun i => (z i : ℕ)) = k.insertNth (n - 1) (fun j => (y j : ℕ)) := by
        funext i; refine Fin.succAboveCases k ?_ ?_ i <;> simp [z]
      have hdot : dot4 v (fun i => (z i : ℕ)) =
          dot3 (dropCoord k v) (fun j => (y j : ℕ)) + v k * ((n - 1 : ℕ) : ℝ) := by
        rw [hfun, dot4_insertNth]
      have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
      have hps := prefixSum4_succ v k
      rw [heq] at hdot
      dsimp only [βk, tk] at hdot
      rw [← hn1] at hdot
      exact hgen z k.succ (by linarith)
    have hβ_lt_tk : βk < tk := by
      have : (0 : ℝ) < (n : ℝ) * v k := mul_pos (by exact_mod_cast hn) (hv k)
      linarith
    have hd1 : Disjoint S_mid S_hi := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [S_mid, S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; linarith
    have hd2 : Disjoint (S_mid ∪ S_hi) S_lo := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [S_mid, S_hi, S_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2
      rcases h1 with ⟨h1a, _⟩ | h1b <;> linarith
    have huniv : S_mid ∪ S_hi ∪ S_lo = Finset.univ := by
      ext y
      simp only [S_mid, S_hi, S_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_or_gt_of_ne (hne_bk y) with hlo | hgt
      · exact Or.inr hlo
      · rcases lt_or_gt_of_ne (hne_tk y) with hmid | hhi
        · exact Or.inl (Or.inl ⟨hgt, hmid⟩)
        · exact Or.inl (Or.inr hhi)
    have hcard_all : S_mid.card + S_hi.card + S_lo.card = n ^ 3 := by
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2, huniv]
      simp
    rw [hcard_hi]
    change S_mid.card + (S_hi.card + S_lo.card) = n ^ 3
    omega
  rw [Finset.sum_congr rfl (fun k _ => hterm k)]
  simp

/-- In Lemma K, `α_k + β_k = (n - 1) W - (2n - 1) v_k` is independent of the offset `t`. -/
theorem lemmaK_alpha_add_beta {n : ℕ} (hn : 1 ≤ n) (v : Fin 4 → ℝ) (t : ℝ) (k : Fin 4) :
    (((n - 1 : ℕ) : ℝ) * ((∑ i, v i) - v k) - (t - prefixSum4 v k.castSucc)) +
      ((t - prefixSum4 v k.castSucc) - (n : ℝ) * v k) =
      ((n - 1 : ℕ) : ℝ) * (∑ i, v i) - (2 * (n : ℝ) - 1) * v k := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have : n - 1 + 1 = n := by omega
    have hr : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
    linarith
  rw [hn1]
  ring

/-! ### 4D Diagonal-Line Decomposition and Identity (7.1) -/

/-- Lower boundary `{z ∈ {0..n-1}⁴ | ∃ i, z_i = 0}`: starting cells of diagonal lines. -/
def LowerBdry (n : ℕ) : Finset (Fin 4 → Fin n) :=
  (Finset.univ : Finset (Fin 4 → Fin n)).filter (fun z => ∃ i : Fin 4, (z i : ℕ) = 0)

/-- Upper boundary `{z ∈ {0..n-1}⁴ | ∃ i, z_i = n - 1}`: ending cells of diagonal lines. -/
def UpperBdry (n : ℕ) : Finset (Fin 4 → Fin n) :=
  (Finset.univ : Finset (Fin 4 → Fin n)).filter (fun z => ∃ i : Fin 4, (z i : ℕ) = n - 1)

theorem card_lowerBdry (n : ℕ) : (LowerBdry n).card = n ^ 4 - (n - 1) ^ 4 := by
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (Fin 4 → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
    simp [LowerBdry]
  · let posSet : Finset (Fin 4 → Fin n) :=
      Finset.univ.filter (fun z => ∀ i : Fin 4, 0 < (z i : ℕ))
    have hcompl : (LowerBdry n).card + posSet.card = n ^ 4 := by
      have hd : Disjoint (LowerBdry n) posSet := by
        rw [Finset.disjoint_left]; intro z h1 h2
        simp only [LowerBdry, posSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨i, hi⟩ := h1
        have := h2 i; omega
      have hu : LowerBdry n ∪ posSet = Finset.univ := by
        ext z
        simp only [LowerBdry, posSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        by_cases h : ∃ i : Fin 4, (z i : ℕ) = 0
        · exact Or.inl h
        · right; intro i
          have : (z i : ℕ) ≠ 0 := fun hi => h ⟨i, hi⟩
          omega
      rw [← Finset.card_union_of_disjoint hd, hu]
      simp
    have hpos : posSet.card = (n - 1) ^ 4 := by
      by_cases hn1 : n = 1
      · subst hn1
        have hempty : posSet = ∅ := by
          ext z
          simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_forall, not_lt]
          exact ⟨0, Nat.le_of_lt_succ (z 0).isLt⟩
        simp [hempty]
      · have hcard : posSet.card = (Finset.univ : Finset (Fin 4 → Fin (n - 1))).card := by
          apply Finset.card_nbij'
            (fun z i => ⟨(z i).1 - 1, by have := (z i).isLt; omega⟩)
            (fun w i => ⟨(w i).1 + 1, by have := (w i).isLt; omega⟩)
          · intro _ _; simp
          · intro w _
            simp only [posSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
            intro i; omega
          · intro z hz
            simp only [posSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
            funext i; ext; change (z i).1 - 1 + 1 = (z i).1; have := hz i; omega
          · intro w _
            funext i; ext; change (w i).1 + 1 - 1 = (w i).1; omega
        rw [hcard]; simp
    have hpow : (n - 1) ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left (Nat.sub_le n 1) 4
    omega

theorem card_upperBdry (n : ℕ) : (UpperBdry n).card = n ^ 4 - (n - 1) ^ 4 := by
  by_cases hn : n = 0
  · subst hn
    have : IsEmpty (Fin 4 → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
    simp [UpperBdry]
  · rw [← card_lowerBdry n]
    apply Finset.card_nbij'
      (fun z i => ⟨n - 1 - (z i).1, by omega⟩)
      (fun z i => ⟨n - 1 - (z i).1, by omega⟩)
    · intro z hz
      simp only [UpperBdry, LowerBdry, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hz ⊢
      obtain ⟨i, hi⟩ := hz; exact ⟨i, by omega⟩
    · intro z hz
      simp only [UpperBdry, LowerBdry, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] at hz ⊢
      obtain ⟨i, hi⟩ := hz; exact ⟨i, by have := (z i).isLt; omega⟩
    · intro z _; funext i; ext; change n - 1 - (n - 1 - (z i).1) = (z i).1; have := (z i).isLt; omega
    · intro z _; funext i; ext; change n - 1 - (n - 1 - (z i).1) = (z i).1; have := (z i).isLt; omega

/-- Minimum coordinate value of `z : Fin 4 → Fin n`. -/
def minCoord {n : ℕ} (z : Fin 4 → Fin n) : ℕ :=
  min (min (z 0).1 (z 1).1) (min (z 2).1 (z 3).1)

/-- Maximum coordinate value of `z : Fin 4 → Fin n`. -/
def maxCoord {n : ℕ} (z : Fin 4 → Fin n) : ℕ :=
  max (max (z 0).1 (z 1).1) (max (z 2).1 (z 3).1)

lemma minCoord_le {n : ℕ} (z : Fin 4 → Fin n) (i : Fin 4) : minCoord z ≤ (z i).1 := by
  unfold minCoord
  fin_cases i
  · exact le_trans (min_le_left _ _) (min_le_left _ _)
  · exact le_trans (min_le_left _ _) (min_le_right _ _)
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

lemma exists_eq_minCoord {n : ℕ} (z : Fin 4 → Fin n) : ∃ i : Fin 4, (z i).1 = minCoord z := by
  unfold minCoord
  rcases min_cases (min (z 0).1 (z 1).1) (min (z 2).1 (z 3).1) with ⟨h, _⟩ | ⟨h, _⟩
  · rcases min_cases (z 0).1 (z 1).1 with ⟨h', _⟩ | ⟨h', _⟩
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  · rcases min_cases (z 2).1 (z 3).1 with ⟨h', _⟩ | ⟨h', _⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩

lemma le_maxCoord {n : ℕ} (z : Fin 4 → Fin n) (i : Fin 4) : (z i).1 ≤ maxCoord z := by
  unfold maxCoord
  fin_cases i
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

lemma exists_eq_maxCoord {n : ℕ} (z : Fin 4 → Fin n) : ∃ i : Fin 4, (z i).1 = maxCoord z := by
  unfold maxCoord
  rcases max_cases (max (z 0).1 (z 1).1) (max (z 2).1 (z 3).1) with ⟨h, _⟩ | ⟨h, _⟩
  · rcases max_cases (z 0).1 (z 1).1 with ⟨h', _⟩ | ⟨h', _⟩
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  · rcases max_cases (z 2).1 (z 3).1 with ⟨h', _⟩ | ⟨h', _⟩
    · exact ⟨2, by omega⟩
    · exact ⟨3, by omega⟩

lemma maxCoord_lt {n : ℕ} (_hn : 1 ≤ n) (z : Fin 4 → Fin n) : maxCoord z < n := by
  obtain ⟨i, hi⟩ := exists_eq_maxCoord z
  rw [← hi]; exact (z i).isLt

/-- Starting cell of the diagonal line containing `z`. -/
def diagStart {n : ℕ} (z : Fin 4 → Fin n) : Fin 4 → Fin n :=
  fun i => ⟨(z i).1 - minCoord z, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (z i).isLt⟩

/-- Ending cell of the diagonal line containing `z`. -/
def diagEnd {n : ℕ} (hn : 1 ≤ n) (z : Fin 4 → Fin n) : Fin 4 → Fin n :=
  fun i => ⟨(z i).1 + (n - 1 - maxCoord z),
    Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.add_le_add_right (le_maxCoord z i) _)
        (Nat.le_of_eq (Nat.add_sub_of_le (Nat.le_sub_one_of_lt (maxCoord_lt hn z)))))
      (Nat.sub_lt hn Nat.one_pos)⟩

/-- The diagonal line of cells starting at `z0`. -/
def diagLine (n : ℕ) (z0 : Fin 4 → Fin n) : Finset (Fin 4 → Fin n) :=
  (Finset.univ : Finset (Fin 4 → Fin n)).filter (fun z => diagStart z = z0)

lemma diagStart_mem_lowerBdry {n : ℕ} (z : Fin 4 → Fin n) : diagStart z ∈ LowerBdry n := by
  simp only [LowerBdry, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨i, hi⟩ := exists_eq_minCoord z
  exact ⟨i, by simp [diagStart, hi]⟩

lemma diagEnd_mem_upperBdry {n : ℕ} (hn : 1 ≤ n) (z : Fin 4 → Fin n) :
    diagEnd hn z ∈ UpperBdry n := by
  simp only [UpperBdry, Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨i, hi⟩ := exists_eq_maxCoord z
  have hlt := maxCoord_lt hn z
  exact ⟨i, by simp [diagEnd]; omega⟩

lemma diagStart_diagEnd {n : ℕ} (hn : 1 ≤ n) (z0 : Fin 4 → Fin n) (hz0 : z0 ∈ LowerBdry n) :
    diagStart (diagEnd hn z0) = z0 := by
  simp only [LowerBdry, Finset.mem_filter, Finset.mem_univ, true_and] at hz0
  obtain ⟨i₀, hi₀⟩ := hz0
  have hmin0 : minCoord z0 = 0 := by
    have := minCoord_le z0 i₀; omega
  have hminE : minCoord (diagEnd hn z0) = n - 1 - maxCoord z0 := by
    apply le_antisymm
    · have := minCoord_le (diagEnd hn z0) i₀
      simp only [diagEnd, hi₀, zero_add] at this
      exact this
    · obtain ⟨j, hj⟩ := exists_eq_minCoord (diagEnd hn z0)
      rw [← hj]; simp only [diagEnd]; omega
  funext i; ext; simp [diagStart, diagEnd, hminE]

lemma diagEnd_diagStart {n : ℕ} (hn : 1 ≤ n) (z1 : Fin 4 → Fin n) (hz1 : z1 ∈ UpperBdry n) :
    diagEnd hn (diagStart z1) = z1 := by
  simp only [UpperBdry, Finset.mem_filter, Finset.mem_univ, true_and] at hz1
  obtain ⟨i₁, hi₁⟩ := hz1
  have hmax1 : maxCoord z1 = n - 1 := by
    have h1 := le_maxCoord z1 i₁
    have h2 := maxCoord_lt hn z1
    omega
  have hmaxS : maxCoord (diagStart z1) = n - 1 - minCoord z1 := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := exists_eq_maxCoord (diagStart z1)
      rw [← hj]; simp only [diagStart]; have := (z1 j).isLt; omega
    · have := le_maxCoord (diagStart z1) i₁
      simp only [diagStart, hi₁] at this
      exact this
  funext i; ext
  simp only [diagEnd, diagStart, hmaxS]
  have := minCoord_le z1 i
  have hml : minCoord z1 ≤ n - 1 := by have := minCoord_le z1 i₁; omega
  omega

open Classical in
/-- **4D Diagonal-Line Partition (`diag_line_partition_4`):**
The grid `(Fin 4 → Fin n)` is the disjoint union of the `n⁴ - (n - 1)⁴` diagonal lines
indexed by `LowerBdry n`, and any hyperplane with `v ≥ 0` (`∑ v > 0`) cuts at most one
cell on each diagonal line. -/
theorem diag_line_partition_4 (n : ℕ) :
    (Finset.univ : Finset (Fin 4 → Fin n)) = (LowerBdry n).biUnion (diagLine n) ∧
    Set.PairwiseDisjoint (↑(LowerBdry n)) (diagLine n) ∧
    ∀ {v : Fin 4 → ℝ} {t : ℝ}, (∀ i, 0 ≤ v i) → (0 < ∑ i, v i) →
      ∀ z0 ∈ LowerBdry n, ((diagLine n z0).filter (fun (z : Fin 4 → Fin n) =>
        Meets4 v t (fun i => (z i : ℕ)))).card ≤ 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_univ, Finset.mem_biUnion, diagLine, Finset.mem_filter, true_and, true_iff]
    exact ⟨diagStart z, diagStart_mem_lowerBdry z, rfl⟩
  · intro z1 _ z2 _ hne
    change Disjoint (diagLine n z1) (diagLine n z2)
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [diagLine, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  · intro v t hv hW z0 _
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [diagLine, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hma := (meets4_iff_nonneg hv hW _).1 ha.2
    have hmb := (meets4_iff_nonneg hv hW _).1 hb.2
    have hcoord : ∀ i : Fin 4, (a i).1 - minCoord a = (b i).1 - minCoord b := fun i => by
      have := congrFun (ha.1.trans hb.1.symm) i
      exact congrArg Fin.val this
    have hdot_diff : dot4 v (fun i => (a i : ℕ)) - dot4 v (fun i => (b i : ℕ)) =
        ((minCoord a : ℝ) - (minCoord b : ℝ)) * ∑ i : Fin 4, v i := by
      unfold dot4
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have ha_le := minCoord_le a i
      have hb_le := minCoord_le b i
      have hi : ((a i).1 : ℝ) - (minCoord a : ℝ) = ((b i).1 : ℝ) - (minCoord b : ℝ) := by
        have h1 : ((a i).1 - minCoord a : ℕ) = (b i).1 - minCoord b := hcoord i
        have h2 : (((a i).1 - minCoord a : ℕ) : ℝ) = (((b i).1 - minCoord b : ℕ) : ℝ) := by
          exact_mod_cast h1
        rw [Nat.cast_sub ha_le, Nat.cast_sub hb_le] at h2
        exact h2
      calc v i * ((a i).1 : ℝ) - v i * ((b i).1 : ℝ)
          = v i * (((a i).1 : ℝ) - ((b i).1 : ℝ)) := by ring
        _ = v i * ((minCoord a : ℝ) - (minCoord b : ℝ)) := by congr 1; linarith
        _ = ((minCoord a : ℝ) - (minCoord b : ℝ)) * v i := by ring
    have hmin_eq : minCoord a = minCoord b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have h1 : (minCoord a : ℝ) + 1 ≤ (minCoord b : ℝ) := by exact_mod_cast hlt
        nlinarith
      · have h1 : (minCoord b : ℝ) + 1 ≤ (minCoord a : ℝ) := by exact_mod_cast hlt
        nlinarith
    funext i; ext
    have := hcoord i
    have ha_le := minCoord_le a i
    have hb_le := minCoord_le b i
    omega

open Classical in
/-- Boundary filter `{z ∈ LowerBdry n | t < dot4 v z}` defined for arbitrary `v : Fin 4 → ℝ`
and `t : ℝ`. Under a nonnegative normal with positive coordinate sum (`∀ i, 0 ≤ v i` and
`0 < ∑ i, v i`, and in particular `∀ i, 0 < v i` in `diag_line_cut_identity`), these are the
lower-boundary starting cells of diagonal lines passing entirely above the hyperplane
(`t < v · z`); for normals with negative coordinates, cells in this filter can still be cut. -/
noncomputable def missedLower (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) : Finset (Fin 4 → Fin n) :=
  (LowerBdry n).filter (fun z => t < dot4 v (fun i => (z i : ℕ)))

open Classical in
/-- Boundary filter `{z ∈ UpperBdry n | dot4 v z < t - ∑ i, v i}` defined for arbitrary
`v : Fin 4 → ℝ` and `t : ℝ`. Under a nonnegative normal with positive coordinate sum
(`∀ i, 0 ≤ v i` and `0 < ∑ i, v i`, and in particular `∀ i, 0 < v i` in
`diag_line_cut_identity`), these are the upper-boundary ending cells of diagonal lines passing
entirely below the hyperplane (`v · z + W < t`); for normals with negative coordinates, cells
in this filter can still be cut. -/
noncomputable def missedUpper (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) : Finset (Fin 4 → Fin n) :=
  (UpperBdry n).filter (fun z => dot4 v (fun i => (z i : ℕ)) < t - ∑ i, v i)

/-- **Identity (7.1) (`diag_line_cut_identity`):** For `n ≥ 1`, `v > 0`, and generic `t`,
`cutCount4 n v t + (missedLower n v t).card + (missedUpper n v t).card = n⁴ - (n - 1)⁴`. -/
theorem diag_line_cut_identity {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} {t : ℝ}
    (hv : ∀ i, 0 < v i) (hgen : IsGeneric4 n v t) :
    cutCount4 n v t + (missedLower n v t).card + (missedUpper n v t).card =
      n ^ 4 - (n - 1) ^ 4 := by
  classical
  have hW_pos : 0 < ∑ i : Fin 4, v i :=
    Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  set W := ∑ i : Fin 4, v i
  -- Classify each z0 ∈ LowerBdry n into 3 disjoint sets: cut, missed-above, missed-below
  let L_cut := (LowerBdry n).filter (fun z0 =>
    dot4 v (fun i => (z0 i : ℕ)) < t ∧ t < dot4 v (fun i => (diagEnd hn z0 i : ℕ)) + W)
  let L_hi := missedLower n v t
  let L_lo := (LowerBdry n).filter (fun z0 =>
    dot4 v (fun i => (diagEnd hn z0 i : ℕ)) < t - W)
  -- 1. L_lo has the same cardinality as missedUpper n v t via diagEnd / diagStart
  have hcard_lo : L_lo.card = (missedUpper n v t).card := by
    apply Finset.card_nbij' (fun z0 => diagEnd hn z0) (fun z1 => diagStart z1)
    · intro z0 hz0
      simp only [L_lo, missedUpper, Finset.mem_coe, Finset.mem_filter] at hz0 ⊢
      exact ⟨diagEnd_mem_upperBdry hn z0, hz0.2⟩
    · intro z1 hz1
      simp only [L_lo, missedUpper, Finset.mem_coe, Finset.mem_filter] at hz1 ⊢
      refine ⟨diagStart_mem_lowerBdry z1, ?_⟩
      rw [diagEnd_diagStart hn z1 hz1.1]
      exact hz1.2
    · intro z0 hz0
      simp only [L_lo, Finset.mem_coe, Finset.mem_filter] at hz0
      exact diagStart_diagEnd hn z0 hz0.1
    · intro z1 hz1
      simp only [missedUpper, Finset.mem_coe, Finset.mem_filter] at hz1
      exact diagEnd_diagStart hn z1 hz1.1
  -- 2. L_cut has the same cardinality as cutSet4 n v t via diagStart
  have hdot_shift : ∀ (z0 : Fin 4 → Fin n) (k : ℕ) (hk : k ≤ n - 1 - maxCoord z0),
      let zk : Fin 4 → Fin n := fun i => ⟨(z0 i).1 + k, by
        have := le_maxCoord z0 i; have := maxCoord_lt hn z0; omega⟩
      dot4 v (fun i => (zk i : ℕ)) = dot4 v (fun i => (z0 i : ℕ)) + W * (k : ℝ) := by
    intro z0 k hk
    unfold dot4
    have hterm : ∀ i : Fin 4, v i * (((z0 i).1 + k : ℕ) : ℝ) =
        v i * ((z0 i).1 : ℝ) + v i * (k : ℝ) := by
      intro i; push_cast; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rfl
  have hcard_cut : cutCount4 n v t = L_cut.card := by
    unfold cutCount4
    apply Finset.card_bij (fun z _ => diagStart z)
    · intro z hz
      simp only [L_cut, Finset.mem_filter]
      refine ⟨diagStart_mem_lowerBdry z, ?_⟩
      have hm := (meets4_iff_nonneg (fun i => (hv i).le) hW_pos _).1 (mem_cutSet4.1 hz)
      have hdot_le1 : dot4 v (fun i => (diagStart z i : ℕ)) ≤ dot4 v (fun i => (z i : ℕ)) := by
        unfold dot4
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hv i).le
        exact_mod_cast Nat.sub_le (z i).1 (minCoord z)
      have hdot_le2 : dot4 v (fun i => (z i : ℕ)) ≤
          dot4 v (fun i => (diagEnd hn (diagStart z) i : ℕ)) := by
        unfold dot4
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hv i).le
        -- (z i).1 ≤ (diagStart z i).1 + (n - 1 - maxCoord (diagStart z))
        have hmaxS : maxCoord (diagStart z) = maxCoord z - minCoord z := by
          apply le_antisymm
          · obtain ⟨j, hj⟩ := exists_eq_maxCoord (diagStart z)
            rw [← hj]; simp only [diagStart]
            have := le_maxCoord z j; omega
          · obtain ⟨j, hj⟩ := exists_eq_maxCoord z
            have := le_maxCoord (diagStart z) j
            simp only [diagStart, hj] at this
            exact this
        simp only [diagEnd, diagStart, hmaxS]
        have h1 := minCoord_le z i
        have h2 := le_maxCoord z i
        have h3 := maxCoord_lt hn z
        exact_mod_cast (show (z i).1 ≤ (z i).1 - minCoord z + (n - 1 - (maxCoord z - minCoord z)) by omega)
      exact ⟨by linarith, by linarith⟩
    · intro z1 hz1 z2 hz2 hstart
      have hpart := (diag_line_partition_4 n).2.2 (t := t) (fun i => (hv i).le) hW_pos
        (diagStart z1) (diagStart_mem_lowerBdry z1)
      rw [Finset.card_le_one] at hpart
      apply hpart
      · simp only [diagLine, Finset.mem_filter, Finset.mem_univ, true_and]
        exact mem_cutSet4.1 hz1
      · simp only [diagLine, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hstart.symm, mem_cutSet4.1 hz2⟩
    · intro z0 hz0
      simp only [L_cut, Finset.mem_filter] at hz0
      obtain ⟨hz0_bdry, hlo, hhi⟩ := hz0
      let L := n - 1 - maxCoord z0
      have hdot_end : dot4 v (fun i => (diagEnd hn z0 i : ℕ)) =
          dot4 v (fun i => (z0 i : ℕ)) + W * (L : ℝ) := hdot_shift z0 L le_rfl
      have havoid : ∀ m : ℕ, m ≤ L + 1 →
          dot4 v (fun i => (z0 i : ℕ)) + W * (m : ℝ) ≠ t := by
        intro m hm heq
        by_cases hml : m ≤ L
        · let zm : Fin 4 → Fin n := fun i => ⟨(z0 i).1 + m, by
            have := le_maxCoord z0 i; have := maxCoord_lt hn z0; omega⟩
          have hdm := hdot_shift z0 m hml
          have hg := hgen zm 0
          rw [prefixSum4_zero, add_zero] at hg
          exact hg (by linarith)
        · have hmeq : m = L + 1 := by omega
          subst hmeq
          have hg := hgen (diagEnd hn z0) 4
          rw [prefixSum4_last] at hg
          push_cast at heq
          exact hg (by linarith)
      have hhi' : t - ((L + 1 : ℕ) : ℝ) * W < dot4 v (fun i => (z0 i : ℕ)) := by
        push_cast; linarith
      obtain ⟨m, ⟨hm1, hm2⟩, _⟩ :=
        (exists_unique_step_crossing (n := L + 1) (by omega) hW_pos havoid).1 ⟨hhi', hlo⟩
      have hml : m.1 ≤ L := by omega
      let z : Fin 4 → Fin n := fun i => ⟨(z0 i).1 + m.1, by
        have := le_maxCoord z0 i; have := maxCoord_lt hn z0; omega⟩
      have hdz : dot4 v (fun i => (z i : ℕ)) = dot4 v (fun i => (z0 i : ℕ)) + W * (m.1 : ℝ) :=
        hdot_shift z0 m.1 hml
      have hstart_z : diagStart z = z0 := by
        simp only [LowerBdry, Finset.mem_filter, Finset.mem_univ, true_and] at hz0_bdry
        obtain ⟨i₀, hi₀⟩ := hz0_bdry
        have hmin_z : minCoord z = m.1 := by
          apply le_antisymm
          · have := minCoord_le z i₀; simp only [z, hi₀, zero_add] at this; exact this
          · obtain ⟨j, hj⟩ := exists_eq_minCoord z; rw [← hj]; simp only [z]; omega
        funext i; ext; simp [diagStart, z, hmin_z]
      refine ⟨z, ?_, hstart_z⟩
      rw [mem_cutSet4, meets4_iff_nonneg (fun i => (hv i).le) hW_pos]
      exact ⟨by linarith, by linarith⟩
  -- 3. L_cut, L_hi, L_lo partition LowerBdry n
  have hle_end : ∀ z0 : Fin 4 → Fin n,
      dot4 v (fun i => (z0 i : ℕ)) ≤ dot4 v (fun i => (diagEnd hn z0 i : ℕ)) := by
    intro z0
    have hsh := hdot_shift z0 (n - 1 - maxCoord z0) le_rfl
    change dot4 v (fun i => (diagEnd hn z0 i : ℕ)) =
        dot4 v (fun i => (z0 i : ℕ)) + W * ((n - 1 - maxCoord z0 : ℕ) : ℝ) at hsh
    rw [hsh]
    have : 0 ≤ W * ((n - 1 - maxCoord z0 : ℕ) : ℝ) := mul_nonneg hW_pos.le (Nat.cast_nonneg _)
    linarith
  have hd1 : Disjoint L_cut L_hi := by
    rw [Finset.disjoint_left]; intro z0 h1 h2
    simp only [L_cut, L_hi, missedLower, Finset.mem_filter] at h1 h2; linarith
  have hd2 : Disjoint (L_cut ∪ L_hi) L_lo := by
    rw [Finset.disjoint_left]; intro z0 h1 h2
    simp only [L_cut, L_hi, L_lo, missedLower, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, _, h1b⟩ | ⟨_, h1c⟩
    · linarith
    · linarith [hle_end z0]
  have hunion : L_cut ∪ L_hi ∪ L_lo = LowerBdry n := by
    ext z0
    simp only [L_cut, L_hi, L_lo, missedLower, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hz0
      have hne0 : dot4 v (fun i => (z0 i : ℕ)) ≠ t := by
        have hg := hgen z0 0; rw [prefixSum4_zero, add_zero] at hg; exact hg.symm
      have hne1 : dot4 v (fun i => (diagEnd hn z0 i : ℕ)) ≠ t - W := by
        have hg := hgen (diagEnd hn z0) 4; rw [prefixSum4_last] at hg
        intro heq; exact hg (by linarith)
      rcases lt_or_gt_of_ne hne0 with hlo | hhi
      · rcases lt_or_gt_of_ne hne1 with hbelow | habove
        · exact Or.inr ⟨hz0, hbelow⟩
        · exact Or.inl (Or.inl ⟨hz0, hlo, by linarith⟩)
      · exact Or.inl (Or.inr ⟨hz0, hhi⟩)
  rw [hcard_cut, ← hcard_lo, ← Finset.card_union_of_disjoint hd1,
      ← Finset.card_union_of_disjoint hd2, hunion, card_lowerBdry]

/-- Every nonzero hyperplane cuts at most `n⁴ - (n - 1)⁴` cells of `[0, n]⁴` (`n ≥ 1`). -/
theorem cutCount4_le_diag_lines {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} {t : ℝ} (hv : IsNormal4 v) :
    cutCount4 n v t ≤ n ^ 4 - (n - 1) ^ 4 := by
  obtain ⟨v', t', hv', _, _, _, _, ht', hle⟩ :=
    exists_pos_generic_ge n v t hv (badOffsets4 n)
  have hgen : IsGeneric4 n v' t' := (not_mem_badOffsets4_iff n v' t').1 ht'
  have hid := diag_line_cut_identity hn hv' hgen
  omega

end CheeseCut4D
