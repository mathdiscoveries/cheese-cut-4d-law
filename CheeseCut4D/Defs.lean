/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# 4D Real-Geometry Definitions, Symmetry Reduction, and `F₄(n)` (Z4 / ZO02)

Defines the `n⁴` open unit 4-cubes of `[0, n]⁴` in `ℝ⁴`, hyperplanes meeting open cubes,
the cut count `cutCount4`, the maximum cut count `maxCutCount4`, and the conjectured 4D
cheese-cut formula `F4 n = (8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21) / 3` (a total `ℕ` definition
using truncating subtraction, which equals `7` at `n = 1` vs `2` for the signed polynomial, and
matches the signed polynomial `(8n³ + 3n² - 26n + 21) / 3` for all `n ≥ 2` by `three_mul_F4` and
`F4_real_eq`).

Proves unconditionally over `ℝ`:
* `meets4_iff_range` / `meets4_iff_nonneg`: exact open-interval characterization of when
  a hyperplane meets an open unit 4-cube.
* `wlog_ordered_nonneg_4`: symmetry reduction by coordinate reflections, permutations
  (`Equiv.Perm (Fin 4)`), and positive scaling to `0 ≤ v 0 ≤ v 1 ≤ v 2 ≤ v 3` with
  `∑ i, v i = 1`.
* `exists_pos_generic_ge`: open perturbation reducing any nonzero hyperplane to a strictly
  positive ordered normalized normal `0 < v 0 ≤ v 1 ≤ v 2 ≤ v 3`, `∑ i, v i = 1`, and an
  offset `t` avoiding the finite set `Bad v` for any given `Bad : (Fin 4 → ℝ) → Finset ℝ`,
  without decreasing `cutCount4`.
* `three_dvd_F4_num_int`, `three_dvd_F4_num`, `three_mul_F4`, and exact small values
  `F4 2 = 15`, `F4 3 = 62`, `F4 4 = 159`, `F4 5 = 322`, `F4 6 = 567`, `F4 7 = 910`.
-/

@[expose] public section

namespace CheeseCut4D

open Finset

/-! ### Core 4D real-geometry definitions -/

/-- The open unit 4-cube `∏ i, (z i, z i + 1)` in `ℝ⁴`. -/
def OpenCube4 (z : Fin 4 → ℕ) : Set (Fin 4 → ℝ) :=
  {x | ∀ i, (z i : ℝ) < x i ∧ x i < (z i : ℝ) + 1}

/-- The affine hyperplane `{x ∈ ℝ⁴ | ∑ i, v i * x i = t}`. -/
def hyperplane4 (v : Fin 4 → ℝ) (t : ℝ) : Set (Fin 4 → ℝ) :=
  {x | ∑ i, v i * x i = t}

/-- `v` is a nonzero normal vector in `ℝ⁴`. -/
def IsNormal4 (v : Fin 4 → ℝ) : Prop := v ≠ 0

/-- The hyperplane `v · x = t` meets the interior of the unit 4-cube `OpenCube4 z`. -/
def Meets4 (v : Fin 4 → ℝ) (t : ℝ) (z : Fin 4 → ℕ) : Prop :=
  ∃ x ∈ OpenCube4 z, ∑ i, v i * x i = t

/-- Inner product `v · z` for an integer corner `z : Fin 4 → ℕ`. -/
def dot4 (v : Fin 4 → ℝ) (z : Fin 4 → ℕ) : ℝ :=
  ∑ i : Fin 4, v i * (z i : ℝ)

/-- Positive part sum `∑ i, max (v i) 0`. -/
def posSum4 (v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, max (v i) 0

/-- Negative part sum `∑ i, max (-v i) 0`. -/
def negSum4 (v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, max (-v i) 0

open Classical in
/-- The finite set of grid cells `z : Fin 4 → Fin n` whose open unit 4-cube is cut. -/
noncomputable def cutSet4 (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) : Finset (Fin 4 → Fin n) :=
  (Finset.univ : Finset (Fin 4 → Fin n)).filter (fun z => Meets4 v t (fun i => (z i : ℕ)))

/-- The number of open unit 4-cubes of `[0, n]⁴` cut by `v · x = t`. -/
noncomputable def cutCount4 (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) : ℕ :=
  (cutSet4 n v t).card

/-- `N⁴(n)`: the maximum number of open unit 4-cubes of `[0, n]⁴` cut by one hyperplane. -/
noncomputable def maxCutCount4 (n : ℕ) : ℕ :=
  sSup {k | ∃ v : Fin 4 → ℝ, ∃ t : ℝ, IsNormal4 v ∧ cutCount4 n v t = k}

/-- Total natural-number definition `F4 n = (8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21) / 3` using
`ℕ` truncating subtraction and Euclidean division by `3`. At `n = 1`, `8 + 3 - 26` truncates to
`0` so `F4 1 = 7`, whereas the signed polynomial `(8n³ + 3n² - 26n + 21) / 3` evaluates to `2`.
The exact signed polynomial identities `three_mul_F4` and `F4_real_eq` are proved for `n ≥ 2`. -/
def F4 (n : ℕ) : ℕ :=
  (8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21) / 3

/-! ### Divisibility and small values of `F₄(n)` -/

/-- For every integer `n`, `3 ∣ 8n³ + 3n² - 26n + 21`. -/
theorem three_dvd_F4_num_int (n : ℤ) :
    (3 : ℤ) ∣ (8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21) := by
  have h : 8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21 =
      3 * (2 * n ^ 3 + n ^ 2 - 8 * n + 7) + 2 * ((n - 1) * n * (n + 1)) := by ring
  rw [h]
  apply dvd_add (dvd_mul_right 3 _)
  apply dvd_mul_of_dvd_right
  have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hm with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    exact ⟨(3 * k - 1) * k * (3 * k + 1), by ring⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    exact ⟨k * (3 * k + 1) * (3 * k + 2), by ring⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    exact ⟨(3 * k + 1) * (3 * k + 2) * (k + 1), by ring⟩

/-- For every natural number `n ≥ 1`, `3 ∣ (8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21)` in `ℕ`
(with `ℕ` truncating subtraction: equal to the signed numerator for `n ≥ 2`, and `21` at `n = 1`). -/
theorem three_dvd_F4_num (n : ℕ) (hn : 1 ≤ n) :
    3 ∣ (8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21) := by
  by_cases h1 : n = 1
  · subst h1; decide
  · have hn2 : 2 ≤ n := by omega
    have hge : 26 * n ≤ 8 * n ^ 3 + 3 * n ^ 2 := by nlinarith
    have hdvd := three_dvd_F4_num_int (n : ℤ)
    rw [← Int.natCast_dvd_natCast]
    have hcast : ((8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21 : ℕ) : ℤ) =
        8 * (n : ℤ) ^ 3 + 3 * (n : ℤ) ^ 2 - 26 * (n : ℤ) + 21 := by
      zify [hge]
    rw [hcast]
    exact hdvd

/-- Exact integer identity `3 * F₄(n) = 8n³ + 3n² - 26n + 21` for all `n ≥ 2`. -/
theorem three_mul_F4 (n : ℕ) (hn : 2 ≤ n) :
    3 * (F4 n : ℤ) = 8 * (n : ℤ) ^ 3 + 3 * (n : ℤ) ^ 2 - 26 * (n : ℤ) + 21 := by
  have hge : 26 * n ≤ 8 * n ^ 3 + 3 * n ^ 2 := by nlinarith
  have hdvd := three_dvd_F4_num n (by omega)
  have hnat : 3 * F4 n = 8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21 := by
    unfold F4
    exact Nat.mul_div_cancel' hdvd
  have hcast : (3 * (F4 n : ℤ)) = ((8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21 : ℕ) : ℤ) := by
    exact_mod_cast hnat
  rw [hcast]
  zify [hge]

/-- Exact real identity `F₄(n) = (8/3)n³ + n² - (26/3)n + 7` for all `n ≥ 2`. -/
theorem F4_real_eq (n : ℕ) (hn : 2 ≤ n) :
    (F4 n : ℝ) = (8 / 3 : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 - (26 / 3 : ℝ) * (n : ℝ) + 7 := by
  have h := three_mul_F4 n hn
  have hr : (3 : ℝ) * (F4 n : ℝ) =
      8 * (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 - 26 * (n : ℝ) + 21 := by
    exact_mod_cast h
  linarith

/-- Exact small values of `F₄(n)` for `n = 2..7`. -/
theorem F4_small_values :
    F4 2 = 15 ∧ F4 3 = 62 ∧ F4 4 = 159 ∧ F4 5 = 322 ∧ F4 6 = 567 ∧ F4 7 = 910 := by
  decide

/-! ### Basic facts on `IsNormal4`, `cutCount4`, and `maxCutCount4` -/

lemma isNormal4_iff (v : Fin 4 → ℝ) : IsNormal4 v ↔ ∃ i, v i ≠ 0 := by
  unfold IsNormal4
  constructor
  · intro hv
    by_contra h
    push Not at h
    apply hv
    funext i
    exact h i
  · rintro ⟨i, hi⟩ h0
    exact hi (congrFun h0 i)

lemma mem_cutSet4 {n : ℕ} {v : Fin 4 → ℝ} {t : ℝ} {z : Fin 4 → Fin n} :
    z ∈ cutSet4 n v t ↔ Meets4 v t (fun i => (z i : ℕ)) := by
  unfold cutSet4
  classical simp

lemma cutCount4_le_pow4 (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) : cutCount4 n v t ≤ n ^ 4 := by
  classical
  unfold cutCount4 cutSet4
  calc ((Finset.univ : Finset (Fin 4 → Fin n)).filter _).card
      ≤ (Finset.univ : Finset (Fin 4 → Fin n)).card := Finset.card_filter_le _ _
    _ = n ^ 4 := by simp

lemma bddAbove_counts4 (n : ℕ) :
    BddAbove {k | ∃ v : Fin 4 → ℝ, ∃ t : ℝ, IsNormal4 v ∧ cutCount4 n v t = k} := by
  refine ⟨n ^ 4, ?_⟩
  rintro k ⟨v, t, _, rfl⟩
  exact cutCount4_le_pow4 n v t

lemma cutCount4_le_maxCutCount4 {n : ℕ} {v : Fin 4 → ℝ} {t : ℝ} (hv : IsNormal4 v) :
    cutCount4 n v t ≤ maxCutCount4 n :=
  le_csSup (bddAbove_counts4 n) ⟨v, t, hv, rfl⟩

lemma maxCutCount4_le_of_forall {n B : ℕ}
    (h : ∀ v : Fin 4 → ℝ, ∀ t : ℝ, IsNormal4 v → cutCount4 n v t ≤ B) :
    maxCutCount4 n ≤ B := by
  unfold maxCutCount4
  have hne : {k | ∃ v : Fin 4 → ℝ, ∃ t : ℝ, IsNormal4 v ∧ cutCount4 n v t = k}.Nonempty := by
    refine ⟨cutCount4 n (fun _ => 1) 0, fun _ => 1, 0, ?_, rfl⟩
    rw [isNormal4_iff]
    exact ⟨0, one_ne_zero⟩
  refine csSup_le hne ?_
  rintro k ⟨v, t, hv, rfl⟩
  exact h v t hv

/-! ### Exact open-interval criterion (`meets4_iff_range`) -/

private lemma coord_lo (a z x : ℝ) (h1 : z < x) (h2 : x < z + 1) :
    a * z - max (-a) 0 ≤ a * x := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right (by linarith : -a ≤ 0)]; nlinarith
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -a)]; nlinarith

private lemma coord_hi (a z x : ℝ) (h1 : z < x) (h2 : x < z + 1) :
    a * x ≤ a * z + max a 0 := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha]; nlinarith
  · rw [max_eq_right ha]; nlinarith

private lemma coord_lo_strict (a z x : ℝ) (h1 : z < x) (h2 : x < z + 1) (ha : a ≠ 0) :
    a * z - max (-a) 0 < a * x := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · rw [max_eq_left (by linarith : (0 : ℝ) ≤ -a)]; nlinarith
  · rw [max_eq_right (by linarith : -a ≤ 0)]; nlinarith

private lemma coord_hi_strict (a z x : ℝ) (h1 : z < x) (h2 : x < z + 1) (ha : a ≠ 0) :
    a * x < a * z + max a 0 := by
  rcases lt_or_gt_of_ne ha with ha | ha
  · rw [max_eq_right ha.le]; nlinarith
  · rw [max_eq_left ha.le]; nlinarith

private noncomputable def sel (a p : ℝ) : ℝ := if 0 ≤ a then p else 1 - p

private lemma sel_mul (a p : ℝ) :
    a * sel a p = p * max a 0 - (1 - p) * max (-a) 0 := by
  unfold sel
  split_ifs with h
  · rw [max_eq_left h, max_eq_right (by linarith : -a ≤ 0)]; ring
  · push Not at h
    rw [max_eq_right h.le, max_eq_left (by linarith : (0 : ℝ) ≤ -a)]; ring

private lemma sel_mem (a : ℝ) {p : ℝ} (h0 : 0 < p) (h1 : p < 1) :
    0 < sel a p ∧ sel a p < 1 := by
  unfold sel
  split_ifs <;> constructor <;> linarith

lemma normal4_pos_sum {v : Fin 4 → ℝ} (hv : IsNormal4 v) :
    0 < posSum4 v + negSum4 v := by
  rw [isNormal4_iff] at hv
  obtain ⟨i₀, hi₀⟩ := hv
  unfold posSum4 negSum4
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_pos'
  · intro i _
    exact add_nonneg (le_max_right _ _) (le_max_right _ _)
  · refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rcases lt_or_gt_of_ne hi₀ with h | h
    · have e : max (-v i₀) 0 = -v i₀ := max_eq_left (by linarith)
      have f : 0 ≤ max (v i₀) 0 := le_max_right _ _
      linarith
    · have e : max (v i₀) 0 = v i₀ := max_eq_left h.le
      have f : 0 ≤ max (-v i₀) 0 := le_max_right _ _
      linarith

/-- **Exact open-interval criterion:** A hyperplane `v · x = t` with `v ≠ 0` meets `OpenCube4 z`
if and only if `v · z - negSum4 v < t < v · z + posSum4 v`. -/
theorem meets4_iff_range {v : Fin 4 → ℝ} {t : ℝ} (hv : IsNormal4 v) (z : Fin 4 → ℕ) :
    Meets4 v t z ↔ dot4 v z - negSum4 v < t ∧ t < dot4 v z + posSum4 v := by
  obtain ⟨i₀, hi₀⟩ := (isNormal4_iff v).1 hv
  constructor
  · rintro ⟨x, hx, hxt⟩
    constructor
    · rw [← hxt, dot4, negSum4, ← Finset.sum_sub_distrib]
      apply Finset.sum_lt_sum
      · intro i _
        exact coord_lo (v i) (z i : ℝ) (x i) (hx i).1 (hx i).2
      · exact ⟨i₀, Finset.mem_univ i₀,
          coord_lo_strict (v i₀) (z i₀ : ℝ) (x i₀) (hx i₀).1 (hx i₀).2 hi₀⟩
    · rw [← hxt, dot4, posSum4, ← Finset.sum_add_distrib]
      apply Finset.sum_lt_sum
      · intro i _
        exact coord_hi (v i) (z i : ℝ) (x i) (hx i).1 (hx i).2
      · exact ⟨i₀, Finset.mem_univ i₀,
          coord_hi_strict (v i₀) (z i₀ : ℝ) (x i₀) (hx i₀).1 (hx i₀).2 hi₀⟩
  · rintro ⟨h1, h2⟩
    have hD := normal4_pos_sum hv
    have hD' : posSum4 v + negSum4 v ≠ 0 := ne_of_gt hD
    set q : ℝ := (t - dot4 v z + negSum4 v) / (posSum4 v + negSum4 v) with hq
    have hq0 : 0 < q := div_pos (by linarith) hD
    have hq1 : q < 1 := by rw [hq, div_lt_one hD]; linarith
    have hqD : q * (posSum4 v + negSum4 v) = t - dot4 v z + negSum4 v :=
      div_mul_cancel₀ _ hD'
    refine ⟨fun i => (z i : ℝ) + sel (v i) q, ?_, ?_⟩
    · intro i
      obtain ⟨s0, s1⟩ := sel_mem (v i) hq0 hq1
      exact ⟨by linarith, by linarith⟩
    · have hsum : ∑ i : Fin 4, v i * ((z i : ℝ) + sel (v i) q) =
          dot4 v z + q * posSum4 v - (1 - q) * negSum4 v := by
        have hterm : ∀ i : Fin 4, v i * ((z i : ℝ) + sel (v i) q) =
            v i * (z i : ℝ) + (q * max (v i) 0 - (1 - q) * max (-v i) 0) := by
          intro i
          rw [mul_add, sel_mul]
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        unfold dot4 posSum4 negSum4
        ring
      rw [hsum]
      linarith

lemma isNormal4_of_nonneg_pos_sum {v : Fin 4 → ℝ} (_hv : ∀ i, 0 ≤ v i)
    (hW : 0 < ∑ i, v i) : IsNormal4 v := by
  rw [isNormal4_iff]
  by_contra h
  push Not at h
  have : ∑ i : Fin 4, v i = 0 := Finset.sum_eq_zero (fun i _ => h i)
  linarith

/-- For a nonnegative normal `v ≥ 0` with `∑ i, v i > 0`, `Meets4 v t z` holds iff
`v · z < t < v · z + ∑ i, v i`. -/
theorem meets4_iff_nonneg {v : Fin 4 → ℝ} {t : ℝ} (hv : ∀ i, 0 ≤ v i)
    (hW : 0 < ∑ i, v i) (z : Fin 4 → ℕ) :
    Meets4 v t z ↔ dot4 v z < t ∧ t < dot4 v z + ∑ i, v i := by
  rw [meets4_iff_range (isNormal4_of_nonneg_pos_sum hv hW)]
  have hneg : negSum4 v = 0 := by
    unfold negSum4
    exact Finset.sum_eq_zero (fun i _ => max_eq_right (by linarith [hv i]))
  have hpos : posSum4 v = ∑ i, v i := by
    unfold posSum4
    exact Finset.sum_congr rfl (fun i _ => max_eq_left (hv i))
  rw [hneg, hpos, sub_zero]

/-! ### Symmetry group preserving `cutCount4` -/

lemma cutCount4_eq_of_equiv {n : ℕ} {v v' : Fin 4 → ℝ} {t t' : ℝ}
    (e : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n))
    (h : ∀ z : Fin 4 → Fin n,
      Meets4 v t (fun i => (z i : ℕ)) ↔ Meets4 v' t' (fun i => (e z i : ℕ))) :
    cutCount4 n v t = cutCount4 n v' t' := by
  classical
  unfold cutCount4 cutSet4
  apply Finset.card_nbij' (fun z => e z) (fun z => e.symm z)
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact (h z).1 hz
  · intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have h' := (h (e.symm z)).2
    simp only [Equiv.apply_symm_apply] at h'
    exact h' hz
  · intro z _; exact e.symm_apply_apply z
  · intro z _; exact e.apply_symm_apply z

/-- Reflecting coordinate `k` (`x_k ↦ n - x_k`) preserves `cutCount4`. -/
lemma cutCount4_flip (n : ℕ) (k : Fin 4) (v : Fin 4 → ℝ) (t : ℝ) :
    cutCount4 n v t =
      cutCount4 n (Function.update v k (-v k)) (t - (n : ℝ) * v k) := by
  by_cases hn : n = 0
  · subst hn
    unfold cutCount4 cutSet4
    have : IsEmpty (Fin 4 → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
    simp
  · let flipFin : Fin n ≃ Fin n :=
      { toFun := fun a => ⟨n - 1 - a.1, by omega⟩
        invFun := fun a => ⟨n - 1 - a.1, by omega⟩
        left_inv := fun a => by ext; dsimp; omega
        right_inv := fun a => by ext; dsimp; omega }
    let e : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n) :=
      { toFun := fun z => Function.update z k (flipFin (z k))
        invFun := fun z => Function.update z k (flipFin (z k))
        left_inv := fun z => by
          funext i
          by_cases hik : i = k
          · subst hik; simp [flipFin]; ext; dsimp; omega
          · simp [hik]
        right_inv := fun z => by
          funext i
          by_cases hik : i = k
          · subst hik; simp [flipFin]; ext; dsimp; omega
          · simp [hik] }
    have hmeets : ∀ (v₁ : Fin 4 → ℝ) (t₁ : ℝ) (z : Fin 4 → Fin n),
        Meets4 v₁ t₁ (fun i => (z i : ℕ)) →
        Meets4 (Function.update v₁ k (-v₁ k)) (t₁ - (n : ℝ) * v₁ k)
          (fun i => (e z i : ℕ)) := by
      rintro v₁ t₁ z ⟨x, hx, hxt⟩
      refine ⟨Function.update x k ((n : ℝ) - x k), ?_, ?_⟩
      · intro i
        by_cases hik : i = k
        · subst hik
          simp only [e, flipFin, Function.update_self, Equiv.coe_fn_mk]
          have hc : ((n - 1 - (z i).1 : ℕ) : ℝ) + ((z i).1 : ℝ) + 1 = (n : ℝ) := by
            exact_mod_cast (show n - 1 - (z i).1 + (z i).1 + 1 = n by omega)
          obtain ⟨h1, h2⟩ := hx i
          exact ⟨by linarith, by linarith⟩
        · simp only [e, Equiv.coe_fn_mk, Function.update_of_ne hik]
          exact hx i
      · have hsum : ∑ i : Fin 4, Function.update v₁ k (-v₁ k) i *
            Function.update x k ((n : ℝ) - x k) i =
            (∑ i : Fin 4, v₁ i * x i) - (n : ℝ) * v₁ k := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
          have hrest : ∑ i ∈ Finset.univ.erase k,
              Function.update v₁ k (-v₁ k) i * Function.update x k ((n : ℝ) - x k) i =
              ∑ i ∈ Finset.univ.erase k, v₁ i * x i := by
            apply Finset.sum_congr rfl
            intro i hi
            have hik : i ≠ k := Finset.ne_of_mem_erase hi
            simp [hik]
          rw [hrest, Function.update_self, Function.update_self]
          ring
        rw [hsum, hxt]
    apply cutCount4_eq_of_equiv e
    intro z
    constructor
    · exact hmeets v t z
    · intro h'
      have h'' := hmeets (Function.update v k (-v k)) (t - (n : ℝ) * v k) (e z) h'
      have hv2 : Function.update (Function.update v k (-v k)) k
          (-(Function.update v k (-v k) k)) = v := by
        funext i
        by_cases hik : i = k
        · subst hik; simp
        · simp [hik]
      have ht2 : t - (n : ℝ) * v k - (n : ℝ) * Function.update v k (-v k) k = t := by
        simp
      have hz2 : e (e z) = z := e.left_inv z
      rw [hv2, ht2, hz2] at h''
      exact h''

/-- Permuting coordinates by any `σ : Equiv.Perm (Fin 4)` preserves `cutCount4`. -/
lemma cutCount4_perm (n : ℕ) (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℝ) (t : ℝ) :
    cutCount4 n v t = cutCount4 n (v ∘ σ) t := by
  let e : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n) :=
    { toFun := fun z => z ∘ σ
      invFun := fun z => z ∘ σ.symm
      left_inv := fun z => by funext i; simp
      right_inv := fun z => by funext i; simp }
  apply cutCount4_eq_of_equiv e
  intro z
  constructor
  · rintro ⟨x, hx, hxt⟩
    refine ⟨x ∘ σ, fun i => hx (σ i), ?_⟩
    simpa [Function.comp] using (Equiv.sum_comp σ (fun i => v i * x i)).trans hxt
  · rintro ⟨x, hx, hxt⟩
    refine ⟨x ∘ σ.symm, fun i => ?_, ?_⟩
    · simpa [e, Function.comp] using hx (σ.symm i)
    · have h1 := Equiv.sum_comp σ.symm (fun i => (v ∘ σ) i * x i)
      simpa [Function.comp] using h1.trans hxt

/-- Positive (or any nonzero) scaling preserves `cutCount4`. -/
lemma cutCount4_scale {n : ℕ} {v : Fin 4 → ℝ} {t lam : ℝ} (hlam : lam ≠ 0) :
    cutCount4 n (fun i => lam * v i) (lam * t) = cutCount4 n v t := by
  apply cutCount4_eq_of_equiv (Equiv.refl _)
  intro z
  constructor
  · rintro ⟨x, hx, hxt⟩
    refine ⟨x, hx, ?_⟩
    apply mul_left_cancel₀ hlam
    rw [Finset.mul_sum]
    simpa [mul_assoc] using hxt
  · rintro ⟨x, hx, hxt⟩
    refine ⟨x, hx, ?_⟩
    calc ∑ i : Fin 4, lam * v i * x i
        = lam * ∑ i : Fin 4, v i * x i := by rw [Finset.mul_sum]; simp [mul_assoc]
      _ = lam * t := by rw [hxt]

private lemma exists_nonneg_eq (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) :
    ∃ v' : Fin 4 → ℝ, ∃ t' : ℝ,
      (∀ i, v' i = |v i|) ∧ cutCount4 n v t = cutCount4 n v' t' := by
  have step : ∀ (k : Fin 4) (w : Fin 4 → ℝ) (s : ℝ),
      ∃ w' : Fin 4 → ℝ, ∃ s' : ℝ,
        w' k = |w k| ∧ (∀ i ≠ k, w' i = w i) ∧ cutCount4 n w s = cutCount4 n w' s' := by
    intro k w s
    by_cases hk : 0 ≤ w k
    · exact ⟨w, s, (abs_of_nonneg hk).symm, fun _ _ => rfl, rfl⟩
    · refine ⟨Function.update w k (-w k), s - (n : ℝ) * w k, ?_, ?_, cutCount4_flip n k w s⟩
      · simp [abs_of_neg (lt_of_not_ge hk)]
      · intro i hi; simp [hi]
  obtain ⟨v1, t1, h10, h1r, hc1⟩ := step 0 v t
  obtain ⟨v2, t2, h21, h2r, hc2⟩ := step 1 v1 t1
  obtain ⟨v3, t3, h32, h3r, hc3⟩ := step 2 v2 t2
  obtain ⟨v4, t4, h43, h4r, hc4⟩ := step 3 v3 t3
  refine ⟨v4, t4, ?_, by rw [hc1, hc2, hc3, hc4]⟩
  intro i
  fin_cases i
  · change v4 0 = |v 0|
    rw [h4r 0 (by decide), h3r 0 (by decide), h2r 0 (by decide), h10]
  · change v4 1 = |v 1|
    rw [h4r 1 (by decide), h3r 1 (by decide), h21, h1r 1 (by decide)]
  · change v4 2 = |v 2|
    rw [h4r 2 (by decide), h32, h2r 2 (by decide), h1r 2 (by decide)]
  · change v4 3 = |v 3|
    rw [h43, h3r 3 (by decide), h2r 3 (by decide), h1r 3 (by decide)]

private lemma exists_perm_sorted4 (v : Fin 4 → ℝ) :
    ∃ σ : Equiv.Perm (Fin 4),
      v (σ 0) ≤ v (σ 1) ∧ v (σ 1) ≤ v (σ 2) ∧ v (σ 2) ≤ v (σ 3) := by
  let swapIf : Fin 4 → Fin 4 → (Fin 4 → ℝ) → Equiv.Perm (Fin 4) := fun i j w =>
    if w i ≤ w j then 1 else Equiv.swap i j
  have hswap : ∀ (i j : Fin 4) (w : Fin 4 → ℝ),
      w (swapIf i j w i) ≤ w (swapIf i j w j) := by
    intro i j w
    dsimp only [swapIf]
    split_ifs with h
    · exact h
    · simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      linarith
  -- Sorting network for 4 elements: (0,1), (2,3), (0,2), (1,3), (1,2)
  let σ1 := swapIf 0 1 v
  let v1 := v ∘ σ1
  let σ2 := swapIf 2 3 v1
  let v2 := v1 ∘ σ2
  let σ3 := swapIf 0 2 v2
  let v3 := v2 ∘ σ3
  let σ4 := swapIf 1 3 v3
  let v4 := v3 ∘ σ4
  let σ5 := swapIf 1 2 v4
  let v5 := v4 ∘ σ5
  have h1 : v1 0 ≤ v1 1 := hswap 0 1 v
  have h2_01 : v2 0 ≤ v2 1 := by
    have h0 : σ2 0 = 0 := by dsimp [σ2, swapIf]; split_ifs <;> decide
    have h1' : σ2 1 = 1 := by dsimp [σ2, swapIf]; split_ifs <;> decide
    simpa [v2, h0, h1'] using h1
  have h2_23 : v2 2 ≤ v2 3 := hswap 2 3 v1
  have h3_02 : v3 0 ≤ v3 2 := hswap 0 2 v2
  have h3_01 : v3 0 ≤ v3 1 := by
    dsimp [v3, σ3, swapIf]
    split_ifs with h
    · simpa using h2_01
    · have h1' : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
      simp only [Equiv.swap_apply_left, h1']
      linarith
  have h3_03 : v3 0 ≤ v3 3 := by
    dsimp [v3, σ3, swapIf]
    split_ifs with h
    · simp only [Equiv.Perm.one_apply]; linarith
    · have h3' : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
      simp only [Equiv.swap_apply_left, h3']
      exact h2_23
  have h3_2le : v3 2 ≤ v3 1 ∨ v3 2 ≤ v3 3 := by
    dsimp [v3, σ3, swapIf]
    split_ifs with h
    · right; simpa using h2_23
    · left
      have h1' : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
      simp only [Equiv.swap_apply_right, h1']
      exact h2_01
  have h4_01 : v4 0 ≤ v4 1 := by
    dsimp [v4, σ4, swapIf]
    split_ifs with h
    · simpa using h3_01
    · have h0 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
      simp only [h0, Equiv.swap_apply_left]
      exact h3_03
  have h4_02 : v4 0 ≤ v4 2 := by
    dsimp [v4, σ4, swapIf]
    split_ifs with h
    · simpa using h3_02
    · have h0 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
      have h2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
      simp only [h0, h2]
      exact h3_02
  have h4_13 : v4 1 ≤ v4 3 := hswap 1 3 v3
  have h4_23 : v4 2 ≤ v4 3 := by
    dsimp [v4, σ4, swapIf]
    split_ifs with h
    · simp only [Equiv.Perm.one_apply]
      rcases h3_2le with h' | h' <;> linarith
    · have h2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
      simp only [h2, Equiv.swap_apply_right]
      rcases h3_2le with h' | h' <;> linarith
  have h5_01 : v5 0 ≤ v5 1 := by
    dsimp [v5, σ5, swapIf]
    split_ifs with h
    · simpa using h4_01
    · have h0 : (Equiv.swap (1 : Fin 4) 2) 0 = 0 := by decide
      simp only [h0, Equiv.swap_apply_left]
      exact h4_02
  have h5_12 : v5 1 ≤ v5 2 := hswap 1 2 v4
  have h5_23 : v5 2 ≤ v5 3 := by
    dsimp [v5, σ5, swapIf]
    split_ifs with h
    · simpa using h4_23
    · have h3 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := by decide
      simp only [h3, Equiv.swap_apply_right]
      exact h4_13
  refine ⟨σ1 * σ2 * σ3 * σ4 * σ5, ?_, ?_, ?_⟩
  · simpa [v5, v4, v3, v2, v1, Function.comp] using h5_01
  · simpa [v5, v4, v3, v2, v1, Function.comp] using h5_12
  · simpa [v5, v4, v3, v2, v1, Function.comp] using h5_23

/-- **Symmetry reduction (`wlog_ordered_nonneg_4`):** Every nonzero hyperplane `(v, t)` in `ℝ⁴`
has the same `cutCount4` as some `(v', t')` with `0 ≤ v' 0 ≤ v' 1 ≤ v' 2 ≤ v' 3` and
`∑ i, v' i = 1`. -/
theorem wlog_ordered_nonneg_4 (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (hv : IsNormal4 v) :
    ∃ v' : Fin 4 → ℝ, ∃ t' : ℝ,
      (∀ i, 0 ≤ v' i) ∧
      v' 0 ≤ v' 1 ∧ v' 1 ≤ v' 2 ∧ v' 2 ≤ v' 3 ∧
      (∑ i : Fin 4, v' i = 1) ∧
      cutCount4 n v t = cutCount4 n v' t' := by
  obtain ⟨v1, t1, habs, hc1⟩ := exists_nonneg_eq n v t
  obtain ⟨σ, h01, h12, h23⟩ := exists_perm_sorted4 v1
  have hc2 : cutCount4 n v1 t1 = cutCount4 n (v1 ∘ σ) t1 := cutCount4_perm n σ v1 t1
  set v2 := v1 ∘ σ
  have hv2_nn : ∀ i, 0 ≤ v2 i := fun i => by simp [v2, habs]
  have hW_pos : 0 < ∑ i : Fin 4, v2 i := by
    obtain ⟨i₀, hi₀⟩ := (isNormal4_iff v).1 hv
    apply Finset.sum_pos' (fun i _ => hv2_nn i)
    refine ⟨σ.symm i₀, Finset.mem_univ _, ?_⟩
    simp [v2, habs, abs_pos.2 hi₀]
  have hW_ne : (∑ i : Fin 4, v2 i) ≠ 0 := ne_of_gt hW_pos
  let lam := (∑ i : Fin 4, v2 i)⁻¹
  have hlam_pos : 0 < lam := inv_pos.2 hW_pos
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  refine ⟨fun i => lam * v2 i, lam * t1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; exact mul_nonneg hlam_pos.le (hv2_nn i)
  · exact mul_le_mul_of_nonneg_left h01 hlam_pos.le
  · exact mul_le_mul_of_nonneg_left h12 hlam_pos.le
  · exact mul_le_mul_of_nonneg_left h23 hlam_pos.le
  · rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hW_ne
  · rw [hc1, hc2, cutCount4_scale hlam_ne]

/-! ### Open perturbation to strictly positive normal and generic offset -/

private lemma exists_real_in_Ioo_not_mem (a b : ℝ) (hab : a < b) (S : Finset ℝ) :
    ∃ x : ℝ, a < x ∧ x < b ∧ x ∉ S := by
  classical
  let S' := S.filter (fun y => a < y ∧ y < b)
  by_cases hne : S'.Nonempty
  · let m := S'.min' hne
    have hm_mem : m ∈ S' := Finset.min'_mem S' hne
    have hm_gt : a < m := (Finset.mem_filter.1 hm_mem).2.1
    have hm_lt : m < b := (Finset.mem_filter.1 hm_mem).2.2
    refine ⟨(a + m) / 2, by linarith, by linarith, ?_⟩
    intro hmem
    have hmem' : (a + m) / 2 ∈ S' := Finset.mem_filter.2 ⟨hmem, by linarith, by linarith⟩
    have hle : m ≤ (a + m) / 2 := Finset.min'_le S' _ hmem'
    linarith
  · refine ⟨(a + b) / 2, by linarith, by linarith, ?_⟩
    intro hmem
    exact hne ⟨(a + b) / 2, Finset.mem_filter.2 ⟨hmem, by linarith, by linarith⟩⟩

/-- **Open perturbation (`exists_pos_generic_ge`):** For any `n : ℕ`, nonzero normal `v`,
offset `t : ℝ` and function `Bad : (Fin 4 → ℝ) → Finset ℝ` assigning forbidden offsets to
each normal, there exist `v'` and `t'` with `0 < v' 0 ≤ v' 1 ≤ v' 2 ≤ v' 3`, `∑ i, v' i = 1`, and `t' ∉ Bad v'`
such that `cutCount4 n v t ≤ cutCount4 n v' t'`. -/
theorem exists_pos_generic_ge (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (hv : IsNormal4 v)
    (Bad : (Fin 4 → ℝ) → Finset ℝ) :
    ∃ v' : Fin 4 → ℝ, ∃ t' : ℝ,
      (∀ i, 0 < v' i) ∧
      v' 0 ≤ v' 1 ∧ v' 1 ≤ v' 2 ∧ v' 2 ≤ v' 3 ∧
      (∑ i : Fin 4, v' i = 1) ∧
      t' ∉ Bad v' ∧
      cutCount4 n v t ≤ cutCount4 n v' t' := by
  obtain ⟨v0, t0, hv0_nn, h01, h12, h23, hsum0, hceq⟩ := wlog_ordered_nonneg_4 n v t hv
  -- Step 1: perturb v0 to strictly positive v1 = fun i => v0 i + ε without losing any cut cell
  let S0 := cutSet4 n v0 t0
  have hS0_cond : ∀ z ∈ S0,
      dot4 v0 (fun i => (z i : ℕ)) < t0 ∧
      t0 < dot4 v0 (fun i => (z i : ℕ)) + 1 := by
    intro z hz
    have hm := mem_cutSet4.1 hz
    rw [meets4_iff_nonneg hv0_nn (by linarith : 0 < ∑ i, v0 i), hsum0] at hm
    exact hm
  have hmargin : ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ S0, dot4 v0 (fun i => (z i : ℕ)) + δ ≤ t0 := by
    by_cases hne : S0.Nonempty
    · let g : (Fin 4 → Fin n) → ℝ := fun z => t0 - dot4 v0 (fun i => (z i : ℕ))
      obtain ⟨z₀, hz₀, hmin⟩ := S0.exists_min_image g hne
      refine ⟨g z₀, ?_, ?_⟩
      · have := (hS0_cond z₀ hz₀).1; dsimp [g]; linarith
      · intro z hz
        have := hmin z hz; dsimp [g] at this; linarith
    · refine ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨δ, hδ, hδ_le⟩ := hmargin
  let M : ℝ := 4 * (n : ℝ) + 1
  have hM : 0 < M := by positivity
  let ε : ℝ := δ / (2 * M)
  have hε : 0 < ε := by positivity
  let v1 : Fin 4 → ℝ := fun i => v0 i + ε
  have hv1_pos : ∀ i, 0 < v1 i := fun i => by linarith [hv0_nn i]
  have hsum1 : ∑ i : Fin 4, v1 i = 1 + 4 * ε := by
    simp only [v1, Finset.sum_add_distrib, hsum0, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hS0_sub : S0 ⊆ cutSet4 n v1 t0 := by
    intro z hz
    rw [mem_cutSet4, meets4_iff_nonneg (fun i => (hv1_pos i).le) (by linarith)]
    have hdot1 : dot4 v1 (fun i => (z i : ℕ)) =
        dot4 v0 (fun i => (z i : ℕ)) + ε * ∑ i : Fin 4, ((z i : ℕ) : ℝ) := by
      unfold dot4
      simp_rw [v1, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsumz_le : ∑ i : Fin 4, ((z i : ℕ) : ℝ) ≤ 4 * (n : ℝ) := by
      have h1 : ∀ i : Fin 4, ((z i : ℕ) : ℝ) ≤ (n : ℝ) := fun i => by
        exact_mod_cast (z i).isLt.le
      calc ∑ i : Fin 4, ((z i : ℕ) : ℝ) ≤ ∑ _ : Fin 4, (n : ℝ) :=
            Finset.sum_le_sum (fun i _ => h1 i)
        _ = 4 * (n : ℝ) := by simp
    have hsumz_nn : 0 ≤ ∑ i : Fin 4, ((z i : ℕ) : ℝ) :=
      Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
    have hεz : ε * ∑ i : Fin 4, ((z i : ℕ) : ℝ) < δ := by
      calc ε * ∑ i : Fin 4, ((z i : ℕ) : ℝ) ≤ ε * (4 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hsumz_le hε.le
        _ < ε * M := by dsimp [M]; nlinarith
        _ = δ / 2 := by dsimp [ε]; field_simp
        _ < δ := by linarith
    constructor
    · rw [hdot1]; linarith [hδ_le z hz]
    · rw [hdot1, hsum1]
      have := (hS0_cond z hz).2
      nlinarith
  -- Step 2: normalize v1 to v' with ∑ v' = 1
  let W1 : ℝ := ∑ i : Fin 4, v1 i
  have hW1 : 0 < W1 := by rw [show W1 = 1 + 4 * ε from hsum1]; linarith
  let v' : Fin 4 → ℝ := fun i => W1⁻¹ * v1 i
  let t1 : ℝ := W1⁻¹ * t0
  have hv'_pos : ∀ i, 0 < v' i := fun i => mul_pos (inv_pos.2 hW1) (hv1_pos i)
  have hsum' : ∑ i : Fin 4, v' i = 1 := by
    simp only [v', ← Finset.mul_sum]
    exact inv_mul_cancel₀ (ne_of_gt hW1)
  -- Step 3: perturb t1 slightly to avoid Bad v' without losing any cut cell of (v', t1)
  let S1 := cutSet4 n v' t1
  have hS1_cond : ∀ z ∈ S1,
      dot4 v' (fun i => (z i : ℕ)) < t1 ∧
      t1 < dot4 v' (fun i => (z i : ℕ)) + 1 := by
    intro z hz
    have hm := mem_cutSet4.1 hz
    rw [meets4_iff_nonneg (fun i => (hv'_pos i).le) (by linarith), hsum'] at hm
    exact hm
  have hη_ex : ∃ η : ℝ, 0 < η ∧
      ∀ z ∈ S1, t1 + η ≤ dot4 v' (fun i => (z i : ℕ)) + 1 := by
    by_cases hne : S1.Nonempty
    · let g : (Fin 4 → Fin n) → ℝ := fun z => dot4 v' (fun i => (z i : ℕ)) + 1 - t1
      obtain ⟨z₀, hz₀, hmin⟩ := S1.exists_min_image g hne
      refine ⟨g z₀, ?_, ?_⟩
      · have := (hS1_cond z₀ hz₀).2; dsimp [g]; linarith
      · intro z hz
        have := hmin z hz; dsimp [g] at this; linarith
    · refine ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨η, hη, hη_le⟩ := hη_ex
  obtain ⟨t', ht'1, ht'2, ht'_not⟩ := exists_real_in_Ioo_not_mem t1 (t1 + η) (by linarith) (Bad v')
  have hS1_sub : S1 ⊆ cutSet4 n v' t' := by
    intro z hz
    rw [mem_cutSet4, meets4_iff_nonneg (fun i => (hv'_pos i).le) (by linarith), hsum']
    exact ⟨by linarith [(hS1_cond z hz).1], by linarith [hη_le z hz]⟩
  refine ⟨v', t', hv'_pos, ?_, ?_, ?_, hsum', ht'_not, ?_⟩
  · exact mul_le_mul_of_nonneg_left (by linarith : v1 0 ≤ v1 1) (inv_pos.2 hW1).le
  · exact mul_le_mul_of_nonneg_left (by linarith : v1 1 ≤ v1 2) (inv_pos.2 hW1).le
  · exact mul_le_mul_of_nonneg_left (by linarith : v1 2 ≤ v1 3) (inv_pos.2 hW1).le
  · calc cutCount4 n v t = cutCount4 n v0 t0 := hceq
      _ ≤ cutCount4 n v1 t0 := Finset.card_le_card hS0_sub
      _ = cutCount4 n v' t1 := (cutCount4_scale (ne_of_gt (inv_pos.2 hW1))).symm
      _ ≤ cutCount4 n v' t' := Finset.card_le_card hS1_sub

end CheeseCut4D
