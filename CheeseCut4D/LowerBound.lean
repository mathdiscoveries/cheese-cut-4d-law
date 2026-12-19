/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCut4D.SlabAndDiag
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditional Lemma A Lower Bound (`N⁴(n) ≥ F₄(n)` for all `n ≥ 4`) and Exact Small Values

Proves lattice-layer counting lemmas over `ℕ` and unconditional 4D cheese-cut lower bounds and
exact small values over `ℝ⁴`:
* `card_sum_eq_3`: `#{z : Fin 3 → ℕ | ∑ i, z i = s} = Nat.choose (s + 2) 2`.
* `card_sum_eq_4`: `#{z : Fin 4 → ℕ | ∑ i, z i = s} = Nat.choose (s + 3) 3`.
* `card_box_sum_eq_4`: for `n ≤ s < 2 * n`,
  `(boxLayer4 n s).card + 4 * Nat.choose (s - n + 3) 3 = Nat.choose (s + 3) 3`
  (i.e. `#{z : Fin 4 → Fin n | ∑ i, (z i : ℕ) = s} = Nat.choose (s + 3) 3 - 4 * Nat.choose (s - n + 3) 3`).
  Separately, for `s < n`, every `z : Fin 4 → ℕ` with `∑ i, z i = s` satisfies `z i < n`, so
  the 4D box layer count reduces to the unrestricted simplex count `Nat.choose (s + 3) 3` from
  `card_sum_eq_4` (a consequence used in `lemmaA_hyperplane_count`, not part of `card_box_sum_eq_4`).
* `lemmaA_hyperplane_count`: for every `n ≥ 4`, the explicit hyperplane
  `v = ![(n - 1 : ℝ), (n - 1 : ℝ), (n - 1 : ℝ), (n : ℝ)]`, `t = 2 * n * (n - 1) + 1 / 2`
  meets exact `F4 n` open unit 4-cubes of `[0, n]⁴`.
* `lower_bound_F4_all_n`: `F4 n ≤ maxCutCount4 n` for EVERY `n ≥ 4`.
* Unconditional exact small values:
  - `maxCutCount4_1 : maxCutCount4 1 = 1`
  - `maxCutCount4_2 : maxCutCount4 2 = 15`
  - `maxCutCount4_3 : maxCutCount4 3 = 63` (paired with `witness_n3_63`, where
    `![1, 2, 2, 2], t = 21/2` cuts 63 cells, exceeding `F4 3 = 62` proved in
    `F4_small_values`; `lemmaA_hyperplane_count` covers `n ≥ 4`, and the separate finite count
    of 62 for the `n = 3` plane `![2, 2, 2, 3], t = 25/2` is not proved as a separate theorem
    in this module).
  - `lower_bound_small_4_to_7`: `159 ≤ maxCutCount4 4 ∧ 322 ≤ maxCutCount4 5 ∧ 567 ≤ maxCutCount4 6 ∧ 910 ≤ maxCutCount4 7`.
-/

@[expose] public section

namespace CheeseCut4D

open Finset

/-! ### Exact lattice-simplex and box-layer counting -/

/-- Finite set of `k`-tuples in `ℕ` with coordinate sum `s`. -/
def simplexSet (k s : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ : Fin k => Finset.range (s + 1))).filter (fun z => ∑ i, z i = s)

lemma mem_simplexSet {k s : ℕ} {z : Fin k → ℕ} :
    z ∈ simplexSet k s ↔ ∑ i, z i = s := by
  unfold simplexSet
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h i
  have hi : z i ≤ ∑ j, z j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Bijection `simplexSet (k + 1) s ≃ Σ r ∈ range (s + 1), simplexSet k (s - r)` via `z 0 = r`. -/
private lemma card_simplexSet_succ (k s : ℕ) :
    (simplexSet (k + 1) s).card = ∑ r ∈ Finset.range (s + 1), (simplexSet k (s - r)).card := by
  classical
  have hpart : simplexSet (k + 1) s =
      (Finset.range (s + 1)).biUnion (fun r => (simplexSet (k + 1) s).filter (fun z => z 0 = r)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hz
      have hs := mem_simplexSet.1 hz
      have h0 : z 0 ≤ s := by
        have := Finset.single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin (k + 1)))
        omega
      exact ⟨z 0, by omega, hz, rfl⟩
    · rintro ⟨r, _, hz, _⟩; exact hz
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (s + 1)))
      (fun r => (simplexSet (k + 1) s).filter (fun z => z 0 = r)) := by
    intro r1 _ r2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.2.symm.trans h2.2)
  rw [hpart, Finset.card_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro r hr
  have hrs : r ≤ s := by simp only [Finset.mem_range] at hr; omega
  apply Finset.card_nbij' (fun z => fun j : Fin k => z j.succ) (fun y => Fin.cons r y)
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, mem_simplexSet] at hz ⊢
    rw [Fin.sum_univ_succ] at hz
    omega
  · intro y hy
    simp only [Finset.mem_coe, Finset.mem_filter, mem_simplexSet] at hy ⊢
    constructor
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
    · simp
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter] at hz
    funext i
    refine Fin.cases ?_ ?_ i
    · simp [hz.2]
    · intro j; simp
  · intro y _
    funext j; simp

lemma card_simplexSet_one (s : ℕ) : (simplexSet 1 s).card = 1 := by
  have heq : simplexSet 1 s = {fun _ => s} := by
    ext z
    simp only [mem_simplexSet, Finset.mem_singleton, Fin.sum_univ_one]
    constructor
    · intro h; funext i; fin_cases i; exact h
    · intro h; rw [h]
  rw [heq, Finset.card_singleton]

lemma card_simplexSet_two (s : ℕ) : (simplexSet 2 s).card = s + 1 := by
  rw [card_simplexSet_succ]
  simp [card_simplexSet_one]

/-- Exact formula `#{z : Fin 3 → ℕ | ∑ i, z i = s} = Nat.choose (s + 2) 2`. -/
theorem card_sum_eq_3 (s : ℕ) : (simplexSet 3 s).card = Nat.choose (s + 2) 2 := by
  rw [card_simplexSet_succ]
  simp_rw [card_simplexSet_two]
  induction s with
  | zero => decide
  | succ m ih =>
    have hsum : ∑ r ∈ Finset.range (m + 2), (m + 1 - r + 1) =
        (m + 2) + ∑ r ∈ Finset.range (m + 1), (m - r + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hsum, ih]
    have hch : Nat.choose (m + 3) 2 = Nat.choose (m + 2) 2 + (m + 2) := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
    have heq : m + 1 + 2 = m + 3 := by omega
    rw [heq]; omega

/-- Exact formula `#{z : Fin 4 → ℕ | ∑ i, z i = s} = Nat.choose (s + 3) 3`. -/
theorem card_sum_eq_4 (s : ℕ) : (simplexSet 4 s).card = Nat.choose (s + 3) 3 := by
  rw [card_simplexSet_succ]
  simp_rw [card_sum_eq_3]
  induction s with
  | zero => decide
  | succ m ih =>
    have hsum : ∑ r ∈ Finset.range (m + 2), Nat.choose (m + 1 - r + 2) 2 =
        Nat.choose (m + 3) 2 + ∑ r ∈ Finset.range (m + 1), Nat.choose (m - r + 2) 2 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hsum, ih]
    have heq : m + 1 + 3 = m + 4 := by omega
    rw [heq, Nat.choose_succ_succ (m + 3) 2]

/-- Number of cells `z : Fin 4 → Fin n` with coordinate sum `s`. -/
def boxLayer4 (n s : ℕ) : Finset (Fin 4 → Fin n) :=
  (Finset.univ : Finset (Fin 4 → Fin n)).filter (fun z => ∑ i : Fin 4, (z i : ℕ) = s)

/-- Number of triples `z : Fin 3 → Fin n` with coordinate sum `s`. -/
def boxLayer3 (n s : ℕ) : Finset (Fin 3 → Fin n) :=
  (Finset.univ : Finset (Fin 3 → Fin n)).filter (fun z => ∑ i : Fin 3, (z i : ℕ) = s)

lemma card_boxLayer3_of_lt {n s : ℕ} (hs : s < n) :
    (boxLayer3 n s).card = Nat.choose (s + 2) 2 := by
  rw [← card_sum_eq_3 s]
  apply Finset.card_bij (fun z _ i => (z i : ℕ))
  · intro z hz
    simp only [boxLayer3, Finset.mem_filter, Finset.mem_univ, true_and, mem_simplexSet] at hz ⊢
    exact hz
  · intro z1 _ z2 _ heq
    funext i; ext; exact congrFun heq i
  · intro y hy
    have hys : ∑ j : Fin 3, y j = s := mem_simplexSet.1 hy
    refine ⟨fun i => ⟨y i, ?_⟩, ?_, by funext i; rfl⟩
    · have := Finset.single_le_sum (f := y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
    · simp only [boxLayer3, Finset.mem_filter, Finset.mem_univ, true_and]; exact hys

/-- Exact 4D box layer count for `n ≤ s < 2n`:
`#{z ∈ {0..n-1}⁴ | ∑ z = s} = C(s+3, 3) - 4 * C(s - n + 3, 3)`. -/
theorem card_box_sum_eq_4 {n s : ℕ} (hlo : n ≤ s) (hhi : s < 2 * n) :
    (boxLayer4 n s).card + 4 * Nat.choose (s - n + 3) 3 = Nat.choose (s + 3) 3 := by
  classical
  -- Partition simplexSet 4 s into Good (all < n) and 4 disjoint Bad k (n ≤ z k)
  let Good : Finset (Fin 4 → ℕ) := (simplexSet 4 s).filter (fun z => ∀ i : Fin 4, z i < n)
  let Bad (k : Fin 4) : Finset (Fin 4 → ℕ) := (simplexSet 4 s).filter (fun z => n ≤ z k)
  have hdisj_bad : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4))) Bad := by
    intro k1 _ k2 _ hne
    change Disjoint (Bad k1) (Bad k2)
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [Bad, Finset.mem_filter, mem_simplexSet] at h1 h2
    have hsum2 : z k1 + z k2 ≤ ∑ i : Fin 4, z i := by
      have hsub : ({k1, k2} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := z) hsub
      rw [Finset.sum_pair hne] at this
      exact this
    omega
  have hdisj_gb : Disjoint Good ((Finset.univ : Finset (Fin 4)).biUnion Bad) := by
    rw [Finset.disjoint_left]
    intro z hg hb
    simp only [Good, Bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hg hb
    obtain ⟨k, _, hk⟩ := hb
    have := hg.2 k; omega
  have hunion : Good ∪ (Finset.univ : Finset (Fin 4)).biUnion Bad = simplexSet 4 s := by
    ext z
    simp only [Good, Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> exact h
    · intro hz
      by_cases hall : ∀ i : Fin 4, z i < n
      · exact Or.inl ⟨hz, hall⟩
      · push Not at hall
        obtain ⟨k, hk⟩ := hall
        exact Or.inr ⟨k, hz, hk⟩
  have hcard_good : (boxLayer4 n s).card = Good.card := by
    apply Finset.card_bij (fun z _ i => (z i : ℕ))
    · intro z hz
      simp only [boxLayer4, Good, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_simplexSet] at hz ⊢
      exact ⟨hz, fun i => (z i).isLt⟩
    · intro z1 _ z2 _ heq
      funext i; ext; exact congrFun heq i
    · intro y hy
      simp only [Good, Finset.mem_filter, mem_simplexSet] at hy
      refine ⟨fun i => ⟨y i, hy.2 i⟩, ?_, by funext i; rfl⟩
      simp only [boxLayer4, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy.1
  have hcard_bad : ∀ k : Fin 4, (Bad k).card = Nat.choose (s - n + 3) 3 := by
    intro k
    rw [← card_sum_eq_4 (s - n)]
    apply Finset.card_nbij'
      (fun z => Function.update z k (z k - n))
      (fun y => Function.update y k (y k + n))
    · intro z hz
      simp only [Bad, Finset.mem_coe, Finset.mem_filter, mem_simplexSet] at hz ⊢
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) z (Finset.mem_univ k)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
        (Function.update z k (z k - n)) (Finset.mem_univ k)
      have hrest : ∑ i ∈ Finset.univ.erase k, Function.update z k (z k - n) i =
          ∑ i ∈ Finset.univ.erase k, z i := by
        apply Finset.sum_congr rfl
        intro i hi; simp [Finset.ne_of_mem_erase hi]
      rw [Function.update_self, hrest] at h2
      omega
    · intro y hy
      simp only [Bad, Finset.mem_coe, Finset.mem_filter, mem_simplexSet] at hy ⊢
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin 4)) y (Finset.mem_univ k)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin 4))
        (Function.update y k (y k + n)) (Finset.mem_univ k)
      have hrest : ∑ i ∈ Finset.univ.erase k, Function.update y k (y k + n) i =
          ∑ i ∈ Finset.univ.erase k, y i := by
        apply Finset.sum_congr rfl
        intro i hi; simp [Finset.ne_of_mem_erase hi]
      rw [Function.update_self, hrest] at h2
      exact ⟨by omega, by simp⟩
    · intro z hz
      simp only [Bad, Finset.mem_coe, Finset.mem_filter] at hz
      funext i
      by_cases hik : i = k
      · subst hik; simp; omega
      · simp [hik]
    · intro y _
      funext i
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
  have htotal : Good.card + ((Finset.univ : Finset (Fin 4)).biUnion Bad).card =
      (simplexSet 4 s).card := by
    rw [← Finset.card_union_of_disjoint hdisj_gb, hunion]
  rw [Finset.card_biUnion hdisj_bad] at htotal
  simp_rw [hcard_bad] at htotal
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      card_sum_eq_4 s, ← hcard_good] at htotal
  exact htotal

/-! ### Unconditional Lemma A Lower Bound for all `n ≥ 4` -/

private lemma choose_two_formula (k : ℕ) (hk : 1 ≤ k) :
    2 * (Nat.choose k 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  have h : 2 * Nat.choose k 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ k * (k - 1) := by
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * (k - 1), by subst hr; ring⟩
      · refine ⟨k * r, ?_⟩
        subst hr
        have hsub : 2 * r + 1 - 1 = 2 * r := by omega
        rw [hsub]; ring
    exact Nat.mul_div_cancel' hdvd
  have hc : (2 * (Nat.choose k 2 : ℤ)) = ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast h
  rw [hc]
  zify [hk]

private lemma choose_three_formula (k : ℕ) (hk : 2 ≤ k) :
    6 * (Nat.choose k 3 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [Nat.choose_succ_succ]
    have h2 := choose_two_formula m (by omega)
    push_cast
    linarith

/-- **Unconditional Lemma A (`lemmaA_hyperplane_count`):** For every `n ≥ 4`, the explicit
hyperplane `(n - 1)(x₁ + x₂ + x₃) + n x₄ = 2n(n - 1) + 1/2` cuts exactly `F₄(n)` open
unit 4-cubes of `[0, n]⁴`. -/
theorem lemmaA_hyperplane_count (n : ℕ) (hn : 4 ≤ n) :
    let v : Fin 4 → ℝ := ![((n - 1 : ℕ) : ℝ), ((n - 1 : ℕ) : ℝ), ((n - 1 : ℕ) : ℝ), (n : ℝ)]
    let t : ℝ := 2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) + 1 / 2
    IsNormal4 v ∧ cutCount4 n v t = F4 n := by
  classical
  set h : ℕ := n - 1
  have hh : 3 ≤ h := by omega
  let v : Fin 4 → ℝ := ![(h : ℝ), (h : ℝ), (h : ℝ), (n : ℝ)]
  let t : ℝ := 2 * (n : ℝ) * (h : ℝ) + 1 / 2
  have hv_nn : ∀ i, 0 ≤ v i := by
    intro i; fin_cases i <;> simp [v]
  have hsum_v : ∑ i : Fin 4, v i = (4 * h + 1 : ℕ) := by
    rw [Fin.sum_univ_four]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hn_eq : (n : ℝ) = (h : ℝ) + 1 := by exact_mod_cast (show n = h + 1 by omega)
    push_cast; linarith
  have hW_pos : 0 < ∑ i : Fin 4, v i := by rw [hsum_v]; positivity
  refine ⟨isNormal4_of_nonneg_pos_sum hv_nn hW_pos, ?_⟩
  -- Characterize cutSet4 n v t via coordinate sum s = ∑ z_i and z_3
  have hdot : ∀ z : Fin 4 → Fin n,
      dot4 v (fun i => (z i : ℕ)) = ((h * (∑ i : Fin 4, (z i : ℕ)) + (z 3 : ℕ) : ℕ) : ℝ) := by
    intro z
    unfold dot4
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hn_eq : (n : ℝ) = (h : ℝ) + 1 := by exact_mod_cast (show n = h + 1 by omega)
    rw [hn_eq]; push_cast; ring
  set m : ℕ := 2 * n - 4
  have hmem_iff : ∀ z : Fin 4 → Fin n,
      z ∈ cutSet4 n v t ↔
        (∑ i : Fin 4, (z i : ℕ) = m ∨ ∑ i : Fin 4, (z i : ℕ) = m + 1 ∨
         ∑ i : Fin 4, (z i : ℕ) = m + 2 ∨ ∑ i : Fin 4, (z i : ℕ) = m + 3) ∨
        (∑ i : Fin 4, (z i : ℕ) = m - 1 ∧ (z 3 : ℕ) = h) ∨
        (∑ i : Fin 4, (z i : ℕ) = m + 4 ∧ (z 3 : ℕ) = 0) := by
    intro z
    rw [mem_cutSet4, meets4_iff_nonneg hv_nn hW_pos, hdot, hsum_v]
    set s : ℕ := ∑ i : Fin 4, (z i : ℕ)
    have hz3 : (z 3 : ℕ) ≤ h := by have := (z 3).isLt; omega
    have hnat_iff :
        (((h * s + (z 3 : ℕ) : ℕ) : ℝ) < t ∧
         t < ((h * s + (z 3 : ℕ) : ℕ) : ℝ) + ((4 * h + 1 : ℕ) : ℝ)) ↔
        (h * m ≤ h * s + (z 3 : ℕ) ∧ h * s + (z 3 : ℕ) ≤ h * m + 4 * h) := by
      have h2nh : 2 * n * h = h * m + 4 * h := by
        have hm_eq : m + 4 = 2 * n := by omega
        calc 2 * n * h = (m + 4) * h := by rw [hm_eq]
          _ = h * m + 4 * h := by ring
      have ht_eq : t = ((h * m + 4 * h : ℕ) : ℝ) + 1 / 2 := by
        dsimp [t]; rw [← h2nh]; push_cast; ring
      rw [ht_eq]
      constructor
      · rintro ⟨h1, h2⟩
        have h1' : h * s + (z 3 : ℕ) < h * m + 4 * h + 1 := by
          have : ((h * s + (z 3 : ℕ) : ℕ) : ℝ) < ((h * m + 4 * h + 1 : ℕ) : ℝ) := by
            push_cast at h1 ⊢; linarith
          exact_mod_cast this
        have h2' : h * m < h * s + (z 3 : ℕ) + 1 := by
          have : ((h * m : ℕ) : ℝ) < ((h * s + (z 3 : ℕ) + 1 : ℕ) : ℝ) := by
            push_cast at h2 ⊢; linarith
          exact_mod_cast this
        omega
      · rintro ⟨h1, h2⟩
        have h1r : ((h * m : ℕ) : ℝ) ≤ ((h * s + (z 3 : ℕ) : ℕ) : ℝ) := by exact_mod_cast h1
        have h2r : ((h * s + (z 3 : ℕ) : ℕ) : ℝ) ≤ ((h * m + 4 * h : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at h1r h2r ⊢
        constructor <;> linarith
    rw [hnat_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hsm : s ≤ m - 2
      · exfalso
        have : h * s + (z 3 : ℕ) ≤ h * (m - 2) + h := by
          have : h * s ≤ h * (m - 2) := Nat.mul_le_mul_left h hsm
          omega
        have : h * (m - 2) + h + h = h * m := by
          have hm2 : m - 2 + 2 = m := by omega
          calc h * (m - 2) + h + h = h * (m - 2 + 2) := by ring
            _ = h * m := by rw [hm2]
        omega
      · by_cases hsm5 : m + 5 ≤ s
        · exfalso
          have : h * (m + 5) ≤ h * s := Nat.mul_le_mul_left h hsm5
          have : h * (m + 5) = h * m + 4 * h + h := by ring
          omega
        · have hcases : s = m - 1 ∨ s = m ∨ s = m + 1 ∨ s = m + 2 ∨ s = m + 3 ∨ s = m + 4 := by
            omega
          rcases hcases with hs | hs | hs | hs | hs | hs
          · right; left; refine ⟨hs, ?_⟩
            rw [hs] at h1
            have : h * (m - 1) + h = h * m := by
              have hm1 : m - 1 + 1 = m := by omega
              calc h * (m - 1) + h = h * (m - 1 + 1) := by ring
                _ = h * m := by rw [hm1]
            omega
          · exact Or.inl (Or.inl hs)
          · exact Or.inl (Or.inr (Or.inl hs))
          · exact Or.inl (Or.inr (Or.inr (Or.inl hs)))
          · exact Or.inl (Or.inr (Or.inr (Or.inr hs)))
          · right; right; refine ⟨hs, ?_⟩
            rw [hs] at h2
            have : h * (m + 4) = h * m + 4 * h := by ring
            omega
    · rintro ((hs | hs | hs | hs) | ⟨hs, hz⟩ | ⟨hs, hz⟩)
      · rw [hs]; constructor <;> nlinarith
      · rw [hs]; constructor <;> nlinarith
      · rw [hs]; constructor <;> nlinarith
      · rw [hs]; constructor <;> nlinarith
      · rw [hs, hz]
        have hm1 : m - 1 + 1 = m := by omega
        have : h * (m - 1) + h = h * m := by
          calc h * (m - 1) + h = h * (m - 1 + 1) := by ring
            _ = h * m := by rw [hm1]
        omega
      · rw [hs, hz]
        have : h * (m + 4) = h * m + 4 * h := by ring
        omega
  -- Split cutSet4 into 6 pairwise disjoint Finsets
  let L0 := boxLayer4 n m
  let L1 := boxLayer4 n (m + 1)
  let L2 := boxLayer4 n (m + 2)
  let L3 := boxLayer4 n (m + 3)
  let B_lo := (Finset.univ : Finset (Fin 4 → Fin n)).filter
    (fun z => ∑ i : Fin 4, (z i : ℕ) = m - 1 ∧ (z 3 : ℕ) = h)
  let B_hi := (Finset.univ : Finset (Fin 4 → Fin n)).filter
    (fun z => ∑ i : Fin 4, (z i : ℕ) = m + 4 ∧ (z 3 : ℕ) = 0)
  have hcut_eq : cutSet4 n v t = L0 ∪ L1 ∪ L2 ∪ L3 ∪ B_lo ∪ B_hi := by
    ext z
    rw [hmem_iff]
    simp only [L0, L1, L2, L3, B_lo, B_hi, boxLayer4, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hdisj_sum : ∀ {A B : Finset (Fin 4 → Fin n)} {s1 s2 : ℕ}, s1 ≠ s2 →
      (∀ z ∈ A, ∑ i, (z i : ℕ) = s1) → (∀ z ∈ B, ∑ i, (z i : ℕ) = s2) → Disjoint A B := by
    intro A B s1 s2 hne hA hB
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact hne ((hA z h1).symm.trans (hB z h2))
  have hcard_cut : cutCount4 n v t =
      L0.card + L1.card + L2.card + L3.card + B_lo.card + B_hi.card := by
    unfold cutCount4
    rw [hcut_eq]
    have d1 : Disjoint L0 L1 := hdisj_sum (by omega)
      (fun z hz => (Finset.mem_filter.1 hz).2) (fun z hz => (Finset.mem_filter.1 hz).2)
    have d2 : Disjoint (L0 ∪ L1) L2 := Finset.disjoint_union_left.2 ⟨
      hdisj_sum (by omega) (fun z hz => (Finset.mem_filter.1 hz).2) (fun z hz => (Finset.mem_filter.1 hz).2),
      hdisj_sum (by omega) (fun z hz => (Finset.mem_filter.1 hz).2) (fun z hz => (Finset.mem_filter.1 hz).2)⟩
    have d3 : Disjoint (L0 ∪ L1 ∪ L2) L3 := Finset.disjoint_union_left.2 ⟨
      Finset.disjoint_union_left.2 ⟨
        hdisj_sum (by omega) (fun z hz => (Finset.mem_filter.1 hz).2) (fun z hz => (Finset.mem_filter.1 hz).2),
        hdisj_sum (by omega) (fun z hz => (Finset.mem_filter.1 hz).2) (fun z hz => (Finset.mem_filter.1 hz).2)⟩,
      hdisj_sum (by omega) (fun z hz => (Finset.mem_filter.1 hz).2) (fun z hz => (Finset.mem_filter.1 hz).2)⟩
    have d4 : Disjoint (L0 ∪ L1 ∪ L2 ∪ L3) B_lo := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [L0, L1, L2, L3, B_lo, boxLayer4, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      omega
    have d5 : Disjoint (L0 ∪ L1 ∪ L2 ∪ L3 ∪ B_lo) B_hi := by
      rw [Finset.disjoint_left]; intro z h1 h2
      simp only [L0, L1, L2, L3, B_lo, B_hi, boxLayer4, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and] at h1 h2
      omega
    rw [Finset.card_union_of_disjoint d5, Finset.card_union_of_disjoint d4,
        Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2,
        Finset.card_union_of_disjoint d1]
  -- Count B_lo = C(n - 2, 2)
  have hcard_Blo : B_lo.card = Nat.choose (n - 2) 2 := by
    have hlt : n - 4 < n := by omega
    rw [show n - 2 = (n - 4) + 2 by omega, ← card_boxLayer3_of_lt hlt]
    apply Finset.card_nbij'
      (fun z j => z j.castSucc)
      (fun y => Fin.snoc y ⟨h, by omega⟩)
    · intro z hz
      simp only [B_lo, boxLayer3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [Fin.sum_univ_castSucc] at hz
      have hlast : z (Fin.last 3) = z 3 := rfl
      rw [hlast] at hz
      omega
    · intro y hy
      simp only [B_lo, boxLayer3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact ⟨by omega, rfl⟩
    · intro z hz
      simp only [B_lo, Finset.mem_coe, Finset.mem_filter] at hz
      funext i
      refine Fin.lastCases ?_ ?_ i
      · ext; simp only [Fin.snoc_last]; exact hz.2.2.symm
      · intro j; simp
    · intro y _; funext j; simp
  -- Count B_hi = C(n - 1, 2) via reflection y_j ↦ h - y_j
  have hcard_Bhi : B_hi.card = Nat.choose (n - 1) 2 := by
    have hlt : n - 3 < n := by omega
    rw [show n - 1 = (n - 3) + 2 by omega, ← card_boxLayer3_of_lt hlt]
    apply Finset.card_nbij'
      (fun z j => ⟨h - (z j.castSucc).1, by omega⟩)
      (fun y => Fin.snoc (fun j => ⟨h - (y j).1, by omega⟩) ⟨0, by omega⟩)
    · intro z hz
      simp only [B_hi, boxLayer3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rw [Fin.sum_univ_four] at hz
      rw [Fin.sum_univ_three]
      have h0 : (z 0).1 ≤ h := by have := (z 0).isLt; omega
      have h1 : (z 1).1 ≤ h := by have := (z 1).isLt; omega
      have h2 : (z 2).1 ≤ h := by have := (z 2).isLt; omega
      change h - (z 0).1 + (h - (z 1).1) + (h - (z 2).1) = n - 3
      omega
    · intro y hy
      simp only [B_hi, boxLayer3, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [Fin.sum_univ_three] at hy ⊢
      have h0 : (y 0).1 ≤ h := by have := (y 0).isLt; omega
      have h1 : (y 1).1 ≤ h := by have := (y 1).isLt; omega
      have h2 : (y 2).1 ≤ h := by have := (y 2).isLt; omega
      exact ⟨by dsimp; omega, rfl⟩
    · intro z hz
      simp only [B_hi, Finset.mem_coe, Finset.mem_filter] at hz
      funext i
      refine Fin.lastCases ?_ ?_ i
      · ext; simp only [Fin.snoc_last]; exact hz.2.2.symm
      · intro j; ext; simp; have := (z j.castSucc).isLt; omega
    · intro y _
      funext j; ext; simp; have := (y j).isLt; omega
  -- Count L0, L1, L2, L3 using card_box_sum_eq_4
  have hL0 := card_box_sum_eq_4 (n := n) (s := m) (by omega) (by omega)
  have hL1 := card_box_sum_eq_4 (n := n) (s := m + 1) (by omega) (by omega)
  have hL2 := card_box_sum_eq_4 (n := n) (s := m + 2) (by omega) (by omega)
  have hL3 := card_box_sum_eq_4 (n := n) (s := m + 3) (by omega) (by omega)
  -- Assemble in ℤ by multiplying by 6
  have hL0z : (L0.card : ℤ) + 4 * (Nat.choose (n - 1) 3 : ℤ) = (Nat.choose (2 * n - 1) 3 : ℤ) := by
    have e1 : m - n + 3 = n - 1 := by omega
    have e2 : m + 3 = 2 * n - 1 := by omega
    rw [e1, e2] at hL0; exact_mod_cast hL0
  have hL1z : (L1.card : ℤ) + 4 * (Nat.choose n 3 : ℤ) = (Nat.choose (2 * n) 3 : ℤ) := by
    have e1 : m + 1 - n + 3 = n := by omega
    have e2 : m + 1 + 3 = 2 * n := by omega
    rw [e1, e2] at hL1; exact_mod_cast hL1
  have hL2z : (L2.card : ℤ) + 4 * (Nat.choose (n + 1) 3 : ℤ) = (Nat.choose (2 * n + 1) 3 : ℤ) := by
    have e1 : m + 2 - n + 3 = n + 1 := by omega
    have e2 : m + 2 + 3 = 2 * n + 1 := by omega
    rw [e1, e2] at hL2; exact_mod_cast hL2
  have hL3z : (L3.card : ℤ) + 4 * (Nat.choose (n + 2) 3 : ℤ) = (Nat.choose (2 * n + 2) 3 : ℤ) := by
    have e1 : m + 3 - n + 3 = n + 2 := by omega
    have e2 : m + 3 + 3 = 2 * n + 2 := by omega
    rw [e1, e2] at hL3; exact_mod_cast hL3
  have hc1 := choose_three_formula (n - 1) (by omega)
  have hc2 := choose_three_formula n (by omega)
  have hc3 := choose_three_formula (n + 1) (by omega)
  have hc4 := choose_three_formula (n + 2) (by omega)
  have hc5 := choose_three_formula (2 * n - 1) (by omega)
  have hc6 := choose_three_formula (2 * n) (by omega)
  have hc7 := choose_three_formula (2 * n + 1) (by omega)
  have hc8 := choose_three_formula (2 * n + 2) (by omega)
  have hb1 := choose_two_formula (n - 2) (by omega)
  have hb2 := choose_two_formula (n - 1) (by omega)
  have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hn2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have h2n1 : ((2 * n - 1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 := by omega
  rw [hn1] at hc1 hb2
  rw [hn2] at hb1
  rw [h2n1] at hc5
  push_cast at hc3 hc4 hc6 hc7 hc8
  have hF4 := three_mul_F4 n (by omega)
  have hcutz : (cutCount4 n v t : ℤ) =
      (L0.card : ℤ) + (L1.card : ℤ) + (L2.card : ℤ) + (L3.card : ℤ) +
      (Nat.choose (n - 2) 2 : ℤ) + (Nat.choose (n - 1) 2 : ℤ) := by
    rw [hcard_cut, hcard_Blo, hcard_Bhi]; push_cast; rfl
  have h6eq : 6 * (cutCount4 n v t : ℤ) = 6 * (F4 n : ℤ) := by
    linarith
  have hres : cutCount4 n v t = F4 n := by
    exact_mod_cast (show (cutCount4 n v t : ℤ) = (F4 n : ℤ) by omega)
  exact hres

/-- **Unconditional Lemma A Lower Bound (`lower_bound_F4_all_n`):**
For every `n ≥ 4`, `F₄(n) ≤ N⁴(n)`. -/
theorem lower_bound_F4_all_n (n : ℕ) (hn : 4 ≤ n) : F4 n ≤ maxCutCount4 n := by
  obtain ⟨hv, hcnt⟩ := lemmaA_hyperplane_count n hn
  rw [← hcnt]
  exact cutCount4_le_maxCutCount4 hv

/-- Immediate corollaries of Lemma A for `n = 4, 5, 6, 7`:
`159 ≤ N⁴(4)`, `322 ≤ N⁴(5)`, `567 ≤ N⁴(6)`, `910 ≤ N⁴(7)`. -/
theorem lower_bound_small_4_to_7 :
    159 ≤ maxCutCount4 4 ∧ 322 ≤ maxCutCount4 5 ∧
    567 ≤ maxCutCount4 6 ∧ 910 ≤ maxCutCount4 7 := by
  have hvals := F4_small_values
  exact ⟨hvals.2.2.1 ▸ lower_bound_F4_all_n 4 (by omega),
         hvals.2.2.2.1 ▸ lower_bound_F4_all_n 5 (by omega),
         hvals.2.2.2.2.1 ▸ lower_bound_F4_all_n 6 (by omega),
         hvals.2.2.2.2.2 ▸ lower_bound_F4_all_n 7 (by omega)⟩

/-! ### Unconditional Exact Small Values: `N⁴(1) = 1`, `N⁴(2) = 15`, `N⁴(3) = 63` -/

/-- Exact value `N⁴(1) = 1`. -/
theorem maxCutCount4_1 : maxCutCount4 1 = 1 := by
  apply le_antisymm
  · apply maxCutCount4_le_of_forall
    intro v t _
    exact cutCount4_le_pow4 1 v t
  · let v : Fin 4 → ℝ := fun _ => 1
    have hv : IsNormal4 v := by rw [isNormal4_iff]; exact ⟨0, one_ne_zero⟩
    have hcnt : cutCount4 1 v 2 = 1 := by
      classical
      have hset : cutSet4 1 v 2 = Finset.univ := by
        ext z
        simp only [mem_cutSet4, Finset.mem_univ, iff_true]
        rw [meets4_iff_nonneg (fun _ => zero_le_one) (by simp)]
        have hz0 : ∀ i : Fin 4, (z i : ℕ) = 0 := fun i => Nat.lt_one_iff.1 (z i).isLt
        have hd : dot4 v (fun i => (z i : ℕ)) = 0 := by
          unfold dot4
          exact Finset.sum_eq_zero (fun i _ => by dsimp only; rw [hz0 i]; simp)
        have hW : ∑ i : Fin 4, v i = 4 := by simp [v]
        rw [hd, hW]
        norm_num
      unfold cutCount4
      rw [hset]
      simp
    calc 1 = cutCount4 1 v 2 := hcnt.symm
      _ ≤ maxCutCount4 1 := cutCount4_le_maxCutCount4 hv

/-- Exact value `N⁴(2) = 15`. -/
theorem maxCutCount4_2 : maxCutCount4 2 = 15 := by
  apply le_antisymm
  · apply maxCutCount4_le_of_forall
    intro v t hv
    obtain ⟨v', t', hv'_nn, _, _, _, hsum, hceq⟩ := wlog_ordered_nonneg_4 2 v t hv
    rw [hceq]
    -- (0,0,0,0) and (1,1,1,1) cannot both be cut when v' ≥ 0 and ∑ v' = 1
    let z0 : Fin 4 → Fin 2 := fun _ => 0
    let z1 : Fin 4 → Fin 2 := fun _ => 1
    have hnotboth : ¬(z0 ∈ cutSet4 2 v' t' ∧ z1 ∈ cutSet4 2 v' t') := by
      rintro ⟨h0, h1⟩
      rw [mem_cutSet4, meets4_iff_nonneg hv'_nn (by linarith)] at h0 h1
      have hd0 : dot4 v' (fun i => (z0 i : ℕ)) = 0 := by unfold dot4; simp [z0]
      have hd1 : dot4 v' (fun i => (z1 i : ℕ)) = 1 := by
        unfold dot4; simp [z1, hsum]
      linarith
    have hsub : cutSet4 2 v' t' ⊂ (Finset.univ : Finset (Fin 4 → Fin 2)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => hnotboth ⟨?_, ?_⟩⟩ <;>
        rw [heq] <;> exact Finset.mem_univ _
    have hlt := Finset.card_lt_card hsub
    have hcard : (Finset.univ : Finset (Fin 4 → Fin 2)).card = 16 := by simp
    unfold cutCount4
    omega
  · -- Witness v = (1, 1, 1, 1), t = 7/2 cuts all 15 cells except (1, 1, 1, 1)
    let v : Fin 4 → ℝ := fun _ => 1
    have hv : IsNormal4 v := by rw [isNormal4_iff]; exact ⟨0, one_ne_zero⟩
    have hcnt : cutCount4 2 v (7 / 2) = 15 := by
      classical
      have hset : cutSet4 2 v (7 / 2) =
          (Finset.univ : Finset (Fin 4 → Fin 2)).filter
            (fun z => ∑ i : Fin 4, (z i : ℕ) ≤ 3) := by
        ext z
        simp only [mem_cutSet4, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [meets4_iff_nonneg (fun _ => zero_le_one) (by simp)]
        have hd : dot4 v (fun i => (z i : ℕ)) = ((∑ i : Fin 4, (z i : ℕ) : ℕ) : ℝ) := by
          unfold dot4; simp [v]
        have hW : ∑ i : Fin 4, v i = 4 := by simp [v]
        rw [hd, hW]
        constructor
        · rintro ⟨h1, _⟩
          have hlt_r : ((∑ i : Fin 4, (z i : ℕ) : ℕ) : ℝ) < ((4 : ℕ) : ℝ) := by
            have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
            linarith
          have hlt : ∑ i : Fin 4, (z i : ℕ) < 4 := by exact_mod_cast hlt_r
          omega
        · intro hle
          have hr : ((∑ i : Fin 4, (z i : ℕ) : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hle
          have hnn : (0 : ℝ) ≤ ((∑ i : Fin 4, (z i : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
          constructor <;> linarith
      unfold cutCount4
      rw [hset]
      decide
    rw [← hcnt]
    exact cutCount4_le_maxCutCount4 hv

/-- Exact witness for the `n = 3` departure: `x₁ + 2(x₂ + x₃ + x₄) = 21/2` cuts `63` cells
of `[0, 3]⁴` (one more than `F₄(3) = 62`). -/
theorem witness_n3_63 :
    let v : Fin 4 → ℝ := ![1, 2, 2, 2]
    IsNormal4 v ∧ cutCount4 3 v (21 / 2) = 63 := by
  classical
  let v : Fin 4 → ℝ := ![1, 2, 2, 2]
  have hv_nn : ∀ i, 0 ≤ v i := by intro i; fin_cases i <;> simp [v]
  have hsum : ∑ i : Fin 4, v i = 7 := by
    rw [Fin.sum_univ_four]; simp [v]; norm_num
  have hW : 0 < ∑ i : Fin 4, v i := by linarith
  refine ⟨isNormal4_of_nonneg_pos_sum hv_nn hW, ?_⟩
  have hset : cutSet4 3 v (21 / 2) =
      (Finset.univ : Finset (Fin 4 → Fin 3)).filter (fun z =>
        4 ≤ (z 0).1 + 2 * (z 1).1 + 2 * (z 2).1 + 2 * (z 3).1 ∧
        (z 0).1 + 2 * (z 1).1 + 2 * (z 2).1 + 2 * (z 3).1 ≤ 10) := by
    ext z
    simp only [mem_cutSet4, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [meets4_iff_nonneg hv_nn hW, hsum]
    have hd : dot4 v (fun i => (z i : ℕ)) =
        (((z 0).1 + 2 * (z 1).1 + 2 * (z 2).1 + 2 * (z 3).1 : ℕ) : ℝ) := by
      unfold dot4; rw [Fin.sum_univ_four]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [hd]
    set s := (z 0).1 + 2 * (z 1).1 + 2 * (z 2).1 + 2 * (z 3).1
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : s < 11 := by
        have : (s : ℝ) < (11 : ℕ) := by push_cast; linarith
        exact_mod_cast this
      have h2' : 3 < s := by
        have : ((3 : ℕ) : ℝ) < (s : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · rintro ⟨h1, h2⟩
      have h1r : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
      have h2r : (s : ℝ) ≤ 10 := by exact_mod_cast h2
      constructor <;> linarith
  unfold cutCount4
  rw [hset]
  decide

/-- Exact value `N⁴(3) = 63` (proving `N⁴(3) = 63 > 62 = F₄(3)` unconditionally over `ℝ⁴`). -/
theorem maxCutCount4_3 : maxCutCount4 3 = 63 := by
  apply le_antisymm
  · apply maxCutCount4_le_of_forall
    intro v t hv
    obtain ⟨v', t', hv'_pos, h01, h12, h23, hsum, ht', hle⟩ :=
      exists_pos_generic_ge 3 v t hv (badOffsets4 3)
    have hgen : IsGeneric4 3 v' t' := (not_mem_badOffsets4_iff 3 v' t').1 ht'
    have hid := diag_line_cut_identity (n := 3) (by omega) hv'_pos hgen
    -- Show (missedLower 3 v' t').card + (missedUpper 3 v' t').card ≥ 2
    have hsum01 : 2 * v' 0 + 2 * v' 1 ≤ 1 := by
      have h4 : v' 0 + v' 1 + v' 2 + v' 3 = 1 := by
        rw [← Fin.sum_univ_four]; exact hsum
      linarith
    let p0 : Fin 4 → Fin 3 := ![0, 2, 2, 2]
    let p1 : Fin 4 → Fin 3 := ![2, 0, 2, 2]
    let q0 : Fin 4 → Fin 3 := ![2, 0, 0, 0]
    let q1 : Fin 4 → Fin 3 := ![0, 2, 0, 0]
    have hp0_mem : p0 ∈ LowerBdry 3 := by
      simp only [LowerBdry, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, by simp [p0]⟩
    have hp1_mem : p1 ∈ LowerBdry 3 := by
      simp only [LowerBdry, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, by simp [p1]⟩
    have hq0_mem : q0 ∈ UpperBdry 3 := by
      simp only [UpperBdry, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨0, by simp [q0]⟩
    have hq1_mem : q1 ∈ UpperBdry 3 := by
      simp only [UpperBdry, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨1, by simp [q1]⟩
    have hdp0 : dot4 v' (fun i => (p0 i : ℕ)) = 2 - 2 * v' 0 := by
      unfold dot4; rw [Fin.sum_univ_four]
      have h4 : v' 0 + v' 1 + v' 2 + v' 3 = 1 := by rw [← Fin.sum_univ_four]; exact hsum
      simp [p0]; linarith
    have hdp1 : dot4 v' (fun i => (p1 i : ℕ)) = 2 - 2 * v' 1 := by
      unfold dot4; rw [Fin.sum_univ_four]
      have h4 : v' 0 + v' 1 + v' 2 + v' 3 = 1 := by rw [← Fin.sum_univ_four]; exact hsum
      simp [p1]; linarith
    have hdq0 : dot4 v' (fun i => (q0 i : ℕ)) = 2 * v' 0 := by
      unfold dot4; rw [Fin.sum_univ_four]; simp [q0]; ring
    have hdq1 : dot4 v' (fun i => (q1 i : ℕ)) = 2 * v' 1 := by
      unfold dot4; rw [Fin.sum_univ_four]; simp [q1]; ring
    have hp_ne : p0 ≠ p1 := by
      intro h; have := congrFun h 0; simp [p0, p1] at this
    have hq_ne : q0 ≠ q1 := by
      intro h; have := congrFun h 0; simp [q0, q1] at this
    have hge2 : 2 ≤ (missedLower 3 v' t').card + (missedUpper 3 v' t').card := by
      by_contra hlt2
      have hcases : (missedUpper 3 v' t').card = 0 ∨ (missedLower 3 v' t').card = 0 := by omega
      rcases hcases with hU0 | hL0
      · -- q0 ∉ missedUpper ⇒ t' - 1 < 2 v' 0 ⇒ t' < 2 - 2 v' 1 ≤ 2 - 2 v' 0 ⇒ p0, p1 ∈ missedLower
        have hq0_not : q0 ∉ missedUpper 3 v' t' := by
          rw [Finset.card_eq_zero.1 hU0]; simp
        simp only [missedUpper, Finset.mem_filter, hq0_mem, true_and, hsum, hdq0, not_lt] at hq0_not
        have hq0_ne : t' ≠ dot4 v' (fun i => (q0 i : ℕ)) + 1 := by
          have hg := hgen q0 4; rw [prefixSum4_last, hsum] at hg; exact hg
        rw [hdq0] at hq0_ne
        have ht_lt : t' < 2 * v' 0 + 1 := lt_of_le_of_ne (by linarith) hq0_ne
        have hp0_in : p0 ∈ missedLower 3 v' t' := by
          simp only [missedLower, Finset.mem_filter, hp0_mem, true_and, hdp0]; linarith
        have hp1_in : p1 ∈ missedLower 3 v' t' := by
          simp only [missedLower, Finset.mem_filter, hp1_mem, true_and, hdp1]; linarith
        have hsub : ({p0, p1} : Finset (Fin 4 → Fin 3)) ⊆ missedLower 3 v' t' := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ (missedLower 3 v' t').card := by
          calc 2 = ({p0, p1} : Finset _).card := (Finset.card_pair hp_ne).symm
            _ ≤ (missedLower 3 v' t').card := Finset.card_le_card hsub
        omega
      · -- p0 ∉ missedLower ⇒ 2 - 2 v' 0 < t' ⇒ 2 v' 0 ≤ 2 v' 1 < t' - 1 ⇒ q0, q1 ∈ missedUpper
        have hp0_not : p0 ∉ missedLower 3 v' t' := by
          rw [Finset.card_eq_zero.1 hL0]; simp
        simp only [missedLower, Finset.mem_filter, hp0_mem, true_and, hdp0, not_lt] at hp0_not
        have hp0_ne : t' ≠ dot4 v' (fun i => (p0 i : ℕ)) := by
          have hg := hgen p0 0; rw [prefixSum4_zero, add_zero] at hg; exact hg
        rw [hdp0] at hp0_ne
        have ht_gt : 2 - 2 * v' 0 < t' := lt_of_le_of_ne hp0_not hp0_ne.symm
        have hq0_in : q0 ∈ missedUpper 3 v' t' := by
          simp only [missedUpper, Finset.mem_filter, hq0_mem, true_and, hsum, hdq0]; linarith
        have hq1_in : q1 ∈ missedUpper 3 v' t' := by
          simp only [missedUpper, Finset.mem_filter, hq1_mem, true_and, hsum, hdq1]; linarith
        have hsub : ({q0, q1} : Finset (Fin 4 → Fin 3)) ⊆ missedUpper 3 v' t' := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : 2 ≤ (missedUpper 3 v' t').card := by
          calc 2 = ({q0, q1} : Finset _).card := (Finset.card_pair hq_ne).symm
            _ ≤ (missedUpper 3 v' t').card := Finset.card_le_card hsub
        omega
    have h65 : (3 : ℕ) ^ 4 - (3 - 1) ^ 4 = 65 := by decide
    omega
  · obtain ⟨hv, hcnt⟩ := witness_n3_63
    rw [← hcnt]
    exact cutCount4_le_maxCutCount4 hv

end CheeseCut4D
