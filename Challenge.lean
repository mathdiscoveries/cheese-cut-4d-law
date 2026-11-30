/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section

namespace CheeseCut4D

/-- For every integer `n`, `3 ∣ 8n³ + 3n² - 26n + 21`. -/
theorem three_dvd_F4_num_int (n : ℤ) : (3 : ℤ) ∣ (8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21) := by
  sorry

/-- For every natural number `n ≥ 1`, `3 ∣ (8n³ + 3n² - 26n + 21)` in `ℕ`. -/
theorem three_dvd_F4_num (n : ℕ) (hn : 1 ≤ n) : 3 ∣ (8 * n ^ 3 + 3 * n ^ 2 - 26 * n + 21) := by
  sorry

/-- Exact integer identity `3 * F₄(n) = 8n³ + 3n² - 26n + 21` for all `n ≥ 2`. -/
theorem three_mul_F4 (n : ℕ) (hn : 2 ≤ n) : 3 * (F4 n : ℤ) = 8 * (n : ℤ) ^ 3 + 3 * (n : ℤ) ^ 2 - 26 * (n : ℤ) + 21 := by
  sorry

/-- Exact real identity `F₄(n) = (8/3)n³ + n² - (26/3)n + 7` for all `n ≥ 2`. -/
theorem F4_real_eq (n : ℕ) (hn : 2 ≤ n) : (F4 n : ℝ) = (8 / 3 : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 - (26 / 3 : ℝ) * (n : ℝ) + 7 := by
  sorry

/-- Exact small values of `F₄(n)` for `n = 2..7`. -/
theorem F4_small_values : F4 2 = 15 ∧ F4 3 = 62 ∧ F4 4 = 159 ∧ F4 5 = 322 ∧ F4 6 = 567 ∧ F4 7 = 910 := by
  sorry

theorem isNormal4_iff (v : Fin 4 → ℝ) : IsNormal4 v ↔ ∃ i, v i ≠ 0 := by
  sorry

theorem mem_cutSet4 {n : ℕ} {v : Fin 4 → ℝ} {t : ℝ} {z : Fin 4 → Fin n} : z ∈ cutSet4 n v t ↔ Meets4 v t (fun i => (z i : ℕ)) := by
  sorry

theorem cutCount4_le_pow4 (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) : cutCount4 n v t ≤ n ^ 4 := by
  sorry

theorem bddAbove_counts4 (n : ℕ) : BddAbove {k | ∃ v : Fin 4 → ℝ, ∃ t : ℝ, IsNormal4 v ∧ cutCount4 n v t = k} := by
  sorry

theorem cutCount4_le_maxCutCount4 {n : ℕ} {v : Fin 4 → ℝ} {t : ℝ} (hv : IsNormal4 v) : cutCount4 n v t ≤ maxCutCount4 n := by
  sorry

theorem maxCutCount4_le_of_forall {n B : ℕ} (h : ∀ v : Fin 4 → ℝ, ∀ t : ℝ, IsNormal4 v → cutCount4 n v t ≤ B) : maxCutCount4 n ≤ B := by
  sorry

theorem normal4_pos_sum {v : Fin 4 → ℝ} (hv : IsNormal4 v) : 0 < posSum4 v + negSum4 v := by
  sorry

/-- **Exact open-interval criterion:** A hyperplane `v · x = t` with `v ≠ 0` meets `OpenCube4 z` if and only if `v · z - negSum4 v < t < v · z + posSum4 v`. -/
theorem meets4_iff_range {v : Fin 4 → ℝ} {t : ℝ} (hv : IsNormal4 v) (z : Fin 4 → ℕ) : Meets4 v t z ↔ dot4 v z - negSum4 v < t ∧ t < dot4 v z + posSum4 v := by
  sorry

theorem isNormal4_of_nonneg_pos_sum {v : Fin 4 → ℝ} (_hv : ∀ i, 0 ≤ v i) (hW : 0 < ∑ i, v i) : IsNormal4 v := by
  sorry

/-- For a nonnegative normal `v ≥ 0` with `∑ i, v i > 0`, `Meets4 v t z` holds iff `v · z < t < v · z + ∑ i, v i`. -/
theorem meets4_iff_nonneg {v : Fin 4 → ℝ} {t : ℝ} (hv : ∀ i, 0 ≤ v i) (hW : 0 < ∑ i, v i) (z : Fin 4 → ℕ) : Meets4 v t z ↔ dot4 v z < t ∧ t < dot4 v z + ∑ i, v i := by
  sorry

theorem cutCount4_eq_of_equiv {n : ℕ} {v v' : Fin 4 → ℝ} {t t' : ℝ} (e : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n)) (h : ∀ z : Fin 4 → Fin n, Meets4 v t (fun i => (z i : ℕ)) ↔ Meets4 v' t' (fun i => (e z i : ℕ))) : cutCount4 n v t = cutCount4 n v' t' := by
  sorry

/-- Reflecting coordinate `k` (`x_k ↦ n - x_k`) preserves `cutCount4`. -/
theorem cutCount4_flip (n : ℕ) (k : Fin 4) (v : Fin 4 → ℝ) (t : ℝ) : cutCount4 n v t = cutCount4 n (Function.update v k (-v k)) (t - (n : ℝ) * v k) := by
  sorry

/-- Permuting coordinates by any `σ : Equiv.Perm (Fin 4)` preserves `cutCount4`. -/
theorem cutCount4_perm (n : ℕ) (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℝ) (t : ℝ) : cutCount4 n v t = cutCount4 n (v ∘ σ) t := by
  sorry

/-- Positive (or any nonzero) scaling preserves `cutCount4`. -/
theorem cutCount4_scale {n : ℕ} {v : Fin 4 → ℝ} {t lam : ℝ} (hlam : lam ≠ 0) : cutCount4 n (fun i => lam * v i) (lam * t) = cutCount4 n v t := by
  sorry

/-- **Symmetry reduction (`wlog_ordered_nonneg_4`):** Every nonzero hyperplane `(v, t)` in `ℝ⁴` has the same `cutCount4` as some `(v', t')` with `0 ≤ v' 0 ≤ v' 1 ≤ v' 2 ≤ v' 3` and `∑ i, v' i = 1`. -/
theorem wlog_ordered_nonneg_4 (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (hv : IsNormal4 v) : ∃ v' : Fin 4 → ℝ, ∃ t' : ℝ, (∀ i, 0 ≤ v' i) ∧ v' 0 ≤ v' 1 ∧ v' 1 ≤ v' 2 ∧ v' 2 ≤ v' 3 ∧ (∑ i : Fin 4, v' i = 1) ∧ cutCount4 n v t = cutCount4 n v' t' := by
  sorry

/-- **Open perturbation (`exists_pos_generic_ge`):** For any nonzero hyperplane `(v, t)` and any finite forbidden offset set `Bad : Finset ℝ` (depending on the perturbed normal `v'`), there exist `v'` with `0 < v' 0 ≤ v' 1 ≤ v' 2 ≤ v' 3`, `∑ i, v' i = 1`, and `t' ∉ Bad v'` such that `cutCount4 n v t ≤ cutCount4 n v' t'`. -/
theorem exists_pos_generic_ge (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (hv : IsNormal4 v) (Bad : (Fin 4 → ℝ) → Finset ℝ) : ∃ v' : Fin 4 → ℝ, ∃ t' : ℝ, (∀ i, 0 < v' i) ∧ v' 0 ≤ v' 1 ∧ v' 1 ≤ v' 2 ∧ v' 2 ≤ v' 3 ∧ (∑ i : Fin 4, v' i = 1) ∧ t' ∉ Bad v' ∧ cutCount4 n v t ≤ cutCount4 n v' t' := by
  sorry

/-- Identity `∑_{s=0}^h w_h(s) f(s) = trapSum h f + f(0) / 2`. -/
theorem sum_wHalf_eq_trapSum (h : ℕ) (f : ℝ → ℝ) : ∑ s ∈ Finset.range (h + 1), wHalf h s * f (s : ℝ) = trapSum h f + f 0 / 2 := by
  sorry

theorem hasDerivAt_quadRamp (u : ℝ) : HasDerivAt quadRamp (max u 0) u := by
  sorry

theorem lam1_eq_diff {h : ℕ} {p : ℝ} (hp : 0 < p) (u : ℝ) : lam1 h p u = (max u 0 - max (u - (h : ℝ) * p) 0) / p := by
  sorry

theorem lam1_nonneg {h : ℕ} {p : ℝ} (hp : 0 < p) (u : ℝ) : 0 ≤ lam1 h p u := by
  sorry

theorem continuous_lam1 (h : ℕ) (p : ℝ) : Continuous (lam1 h p) := by
  sorry

theorem lam1_eq_intervalIntegral {h : ℕ} {p : ℝ} (hp : 0 < p) (u : ℝ) : lam1 h p u = ∫ x in (0 : ℝ)..(h : ℝ), (if p * x < u then (1 : ℝ) else 0) := by
  sorry

theorem integral_max_linear {a b α β : ℝ} (hβ : 0 < β) : ∫ x in a..b, max (α - β * x) 0 = (quadRamp (α - β * a) - quadRamp (α - β * b)) / β := by
  sorry

/-- Exact closed form of `Ar h p1 p2 u` as a 4-term quadratic ramp combination (manifestly symmetric in `p1` and `p2`). -/
theorem Ar_closed_form {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) : Ar h p1 p2 u = (quadRamp u - quadRamp (u - (h : ℝ) * p1) - quadRamp (u - (h : ℝ) * p2) + quadRamp (u - (h : ℝ) * p1 - (h : ℝ) * p2)) / (p1 * p2) := by
  sorry

theorem Ar_symm {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) : Ar h p1 p2 u = Ar h p2 p1 u := by
  sorry

/-- Complement identity `Ar h p1 p2 (h*(p1+p2) - u) + Ar h p1 p2 u = h²`. -/
theorem Ar_compl {h : ℕ} {p1 p2 : ℝ} (_hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) : Ar h p1 p2 ((h : ℝ) * (p1 + p2) - u) + Ar h p1 p2 u = (h : ℝ) ^ 2 := by
  sorry

theorem chordDown_mono {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) : Monotone (chordDown h p1 p2) := by
  sorry

theorem chordUp_mono {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) : Monotone (chordUp h p1 p2) := by
  sorry

theorem chordDown_bounds {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) : 0 ≤ chordDown h p1 p2 u ∧ chordDown h p1 p2 u ≤ (h : ℝ) / max p1 p2 := by
  sorry

theorem chordLen_le {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) : chordLen h p1 p2 u ≤ (h : ℝ) / max p1 p2 := by
  sorry

theorem hasDerivAt_Ar {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) : HasDerivAt (Ar h p1 p2) (chordLen h p1 p2 u) u := by
  sorry

theorem continuous_chordLen (h : ℕ) (p1 p2 : ℝ) : Continuous (chordLen h p1 p2) := by
  sorry

/-- Strip area bound: `Ar h p1 p2 u - Ar h p1 p2 (u - W) ≤ W * h / max p1 p2` for `W ≥ 0`. -/
theorem Ar_sub_le_strip {h : ℕ} {p1 p2 W : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (hW : 0 ≤ W) (u : ℝ) : Ar h p1 p2 u - Ar h p1 p2 (u - W) ≤ W * ((h : ℝ) / max p1 p2) := by
  sorry

/-- Exact unit-interval trapezoid error for a linear ramp `r(x) = max (α - β x) 0` (`β > 0`): `0 ≤ (r(s) + r(s+1))/2 - ∫_s^{s+1} r(x) dx ≤ if s < α/β < s+1 then β/8 else 0`. -/
theorem ramp_unit_trap {α β : ℝ} (hβ : 0 < β) (s : ℕ) : let r : ℝ → ℝ := fun x => max (α - β * x) 0 0 ≤ (r (s : ℝ) + r ((s + 1 : ℕ) : ℝ)) / 2 - ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), r x ∧ (r (s : ℝ) + r ((s + 1 : ℕ) : ℝ)) / 2 - ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), r x ≤ if (s : ℝ) < α / β ∧ α / β < (s : ℝ) + 1 then β / 8 else 0 := by
  sorry

/-- Global trapezoid bounds for a linear ramp `r(x) = max (α - β x) 0` on `[0, h]`: `0 ≤ trapSum h r - ∫_0^h r(x) dx ≤ β / 8`. -/
theorem ramp_trap_bounds (h : ℕ) {α β : ℝ} (hβ : 0 < β) : let r : ℝ → ℝ := fun x => max (α - β * x) 0 0 ≤ trapSum h r - ∫ x in (0 : ℝ)..(h : ℝ), r x ∧ trapSum h r - ∫ x in (0 : ℝ)..(h : ℝ), r x ≤ β / 8 := by
  sorry

/-- Trapezoid lower bound for `f(x) = lam1 h p_i (c - p_m * x)`: `trapSum h f ≥ ∫_0^h f - p_m / (8 * p_i)`. -/
theorem lam_trap_bound (h : ℕ) {p_m p_i : ℝ} (hpm : 0 < p_m) (hpi : 0 < p_i) (c : ℝ) : (∫ x in (0 : ℝ)..(h : ℝ), lam1 h p_i (c - p_m * x)) - p_m / (8 * p_i) ≤ trapSum h (fun x => lam1 h p_i (c - p_m * x)) := by
  sorry

/-- Trapezoid lower bound for `g(x) = Ar h p_m p_i (c - p_o * x)`: `trapSum h g ≥ ∫_0^h g - (h / 8) * (p_o / max p_m p_i)`. -/
theorem ar_trap_bound (h : ℕ) {p_o p_m p_i : ℝ} (hpo : 0 < p_o) (hpm : 0 < p_m) (hpi : 0 < p_i) (c : ℝ) : (∫ x in (0 : ℝ)..(h : ℝ), Ar h p_m p_i (c - p_o * x)) - ((h : ℝ) / 8) * (p_o / max p_m p_i) ≤ trapSum h (fun x => Ar h p_m p_i (c - p_o * x)) := by
  sorry

/-- Step 1 (inner coordinate): exact lower bound `∑_{a=0}^h w_h(a) 1[p_i a < c'] ≥ lam1 h p_i c'`. -/
theorem lemmaG_step1 (h : ℕ) {p_i : ℝ} (hpi : 0 < p_i) (c' : ℝ) : lam1 h p_i c' ≤ ∑ a ∈ Finset.range (h + 1), if p_i * (a : ℝ) < c' then wHalf h a else 0 := by
  sorry

/-- **Lemma G (`lemmaG_ordered`):** For positive weights `(p_o, p_m, p_i)` (outer, middle, inner), integer `h ≥ 0`, and real `c`: `S((p_o, p_m, p_i), c) ≥ vol3Box h ![p_o, p_m, p_i] c + Ar h p_m p_i c / 2 + Ar h p_o p_i c / 2 - E`, where `E = (h/8) p_o / max(p_m, p_i) + p_o / (16 p_i) + ((2h + 1) / 16) p_m / p_i`. -/
theorem lemmaG_ordered (h : ℕ) {p_o p_m p_i : ℝ} (hpo : 0 < p_o) (hpm : 0 < p_m) (hpi : 0 < p_i) (c : ℝ) : vol3Box h ![p_o, p_m, p_i] c + Ar h p_m p_i c / 2 + Ar h p_o p_i c / 2 - (((h : ℝ) / 8) * (p_o / max p_m p_i) + p_o / (16 * p_i) + ((2 * (h : ℝ) + 1) / 16) * (p_m / p_i)) ≤ weightedCount3 h ![p_o, p_m, p_i] c := by
  sorry

/-- `Ar h p1 p2 c` equals the iterated integral of the 2D box indicator. -/
theorem Ar_eq_double_integral {h : ℕ} {p1 p2 : ℝ} (_hp1 : 0 < p1) (hp2 : 0 < p2) (c : ℝ) : Ar h p1 p2 c = ∫ x1 in (0 : ℝ)..(h : ℝ), ∫ x2 in (0 : ℝ)..(h : ℝ), (if p1 * x1 + p2 * x2 < c then (1 : ℝ) else 0) := by
  sorry

/-- `vol3Box h p c` equals the 3D Lebesgue volume of `{x ∈ (0, h)³ | ∑ j, p j * x j < c}`. -/
theorem vol3Box_eq_measure {h : ℕ} {p : Fin 3 → ℝ} (hp : ∀ j, 0 < p j) (c : ℝ) : vol3Box h p c = (volume {x : Fin 3 → ℝ | (∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)) ∧ ∑ j : Fin 3, p j * x j < c}).toReal := by
  sorry

/-- `vol3Box h p c` is invariant under any permutation `σ : Equiv.Perm (Fin 3)` of `p`. -/
theorem vol3Box_perm {h : ℕ} {p : Fin 3 → ℝ} (hp : ∀ j, 0 < p j) (σ : Equiv.Perm (Fin 3)) (c : ℝ) : vol3Box h (p ∘ σ) c = vol3Box h p c := by
  sorry

/-- For every `h : ℕ`, `v > 0`, and `t : ℝ`: `∑ l, vol3Box h (dropCoord l v) (h*(W - v_l) - t) ≤ #missedLower (h + 1) v t` and `∑ l, vol3Box h (dropCoord l v) (t - W - h*v_l) ≤ #missedUpper (h + 1) v t`. -/
theorem theoremD_counting_step (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ) : let W := ∑ i : Fin 4, v i (∑ l : Fin 4, vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) ≤ ((missedLower (h + 1) v t).card : ℝ)) ∧ (∑ l : Fin 4, vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l) ≤ ((missedUpper (h + 1) v t).card : ℝ)) := by
  sorry

/-- `weightedCount3` is invariant under permuting its 3 coordinates. -/
theorem weightedCount3_perm (h : ℕ) (p : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (c : ℝ) : weightedCount3 h (p ∘ σ) c = weightedCount3 h p c := by
  sorry

/-- Weighted facet lower bounds for `missedLower` and `missedUpper`. -/
theorem weighted_facets_le_missed (h : ℕ) {v : Fin 4 → ℝ} (t : ℝ) : let W := ∑ i : Fin 4, v i (∑ l : Fin 4, weightedCount3 h (dropCoord l v) ((h : ℝ) * (W - v l) - t) ≤ ((missedLower (h + 1) v t).card : ℝ)) ∧ (∑ l : Fin 4, weightedCount3 h (dropCoord l v) (t - W - (h : ℝ) * v l) ≤ ((missedUpper (h + 1) v t).card : ℝ)) := by
  sorry

/-- **Proposition S (`propositionS_4D`):** For `h ≥ 1`, `0 < v 0 ≤ v 1 ≤ v 2 ≤ v 3`, `W = ∑ v`, and generic `t`, writing `volUL = ∑ l, (vol3Box h (dropCoord l v) α_l + vol3Box h (dropCoord l v) β_l)`: `cutCount4 (h+1) v t ≤ (4*h^3 - volUL) + 2*h^2 + 4*h + 1 + 2*h*W*(1/v 3 + 1/v 2) + 2*(E_0 + E_1 + E_2 + E_3)`. -/
theorem propositionS_4D {h : ℕ} (hh : 1 ≤ h) {v : Fin 4 → ℝ} {t : ℝ} (hv : ∀ i, 0 < v i) (h01 : v 0 ≤ v 1) (h12 : v 1 ≤ v 2) (h23 : v 2 ≤ v 3) (hgen : IsGeneric4 (h + 1) v t) : let W := ∑ i : Fin 4, v i let volUL := ∑ l : Fin 4, (vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) + vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l)) let E0 := ((h : ℝ) / 8) * (v 2 / v 3) + v 2 / (16 * v 1) + ((2 * (h : ℝ) + 1) / 16) * (v 3 / v 1) let E1 := ((h : ℝ) / 8) * (v 2 / v 3) + v 2 / (16 * v 0) + ((2 * (h : ℝ) + 1) / 16) * (v 3 / v 0) let E2 := ((h : ℝ) / 8) * (v 0 / v 3) + v 0 / (16 * v 3) + ((2 * (h : ℝ) + 1) / 16) * (v 1 / v 3) let E3 := ((h : ℝ) / 8) * (v 0 / v 2) + v 0 / (16 * v 2) + ((2 * (h : ℝ) + 1) / 16) * (v 1 / v 2) (cutCount4 (h + 1) v t : ℝ) ≤ (4 * (h : ℝ) ^ 3 - volUL) + 2 * (h : ℝ) ^ 2 + 4 * (h : ℝ) + 1 + 2 * (h : ℝ) * W * (1 / v 3 + 1 / v 2) + 2 * (E0 + E1 + E2 + E3) := by
  sorry

theorem mem_simplexSet {k s : ℕ} {z : Fin k → ℕ} : z ∈ simplexSet k s ↔ ∑ i, z i = s := by
  sorry

theorem card_simplexSet_one (s : ℕ) : (simplexSet 1 s).card = 1 := by
  sorry

theorem card_simplexSet_two (s : ℕ) : (simplexSet 2 s).card = s + 1 := by
  sorry

/-- Exact formula `#{z : Fin 3 → ℕ | ∑ i, z i = s} = Nat.choose (s + 2) 2`. -/
theorem card_sum_eq_3 (s : ℕ) : (simplexSet 3 s).card = Nat.choose (s + 2) 2 := by
  sorry

/-- Exact formula `#{z : Fin 4 → ℕ | ∑ i, z i = s} = Nat.choose (s + 3) 3`. -/
theorem card_sum_eq_4 (s : ℕ) : (simplexSet 4 s).card = Nat.choose (s + 3) 3 := by
  sorry

theorem card_boxLayer3_of_lt {n s : ℕ} (hs : s < n) : (boxLayer3 n s).card = Nat.choose (s + 2) 2 := by
  sorry

/-- Exact 4D box layer count for `n ≤ s < 2n`: `#{z ∈ {0..n-1}⁴ | ∑ z = s} = C(s+3, 3) - 4 * C(s - n + 3, 3)`. -/
theorem card_box_sum_eq_4 {n s : ℕ} (hlo : n ≤ s) (hhi : s < 2 * n) : (boxLayer4 n s).card + 4 * Nat.choose (s - n + 3) 3 = Nat.choose (s + 3) 3 := by
  sorry

/-- **Unconditional Lemma A (`lemmaA_hyperplane_count`):** For every `n ≥ 4`, the explicit hyperplane `(n - 1)(x₁ + x₂ + x₃) + n x₄ = 2n(n - 1) + 1/2` cuts exactly `F₄(n)` open unit 4-cubes of `[0, n]⁴`. -/
theorem lemmaA_hyperplane_count (n : ℕ) (hn : 4 ≤ n) : let v : Fin 4 → ℝ := ![((n - 1 : ℕ) : ℝ), ((n - 1 : ℕ) : ℝ), ((n - 1 : ℕ) : ℝ), (n : ℝ)] let t : ℝ := 2 * (n : ℝ) * ((n - 1 : ℕ) : ℝ) + 1 / 2 IsNormal4 v ∧ cutCount4 n v t = F4 n := by
  sorry

/-- **Unconditional Lemma A Lower Bound (`lower_bound_F4_all_n`):** For every `n ≥ 4`, `F₄(n) ≤ N⁴(n)`. -/
theorem lower_bound_F4_all_n (n : ℕ) (hn : 4 ≤ n) : F4 n ≤ maxCutCount4 n := by
  sorry

/-- Immediate corollaries of Lemma A for `n = 4, 5, 6, 7`: `159 ≤ N⁴(4)`, `322 ≤ N⁴(5)`, `567 ≤ N⁴(6)`, `910 ≤ N⁴(7)`. -/
theorem lower_bound_small_4_to_7 : 159 ≤ maxCutCount4 4 ∧ 322 ≤ maxCutCount4 5 ∧ 567 ≤ maxCutCount4 6 ∧ 910 ≤ maxCutCount4 7 := by
  sorry

/-- Exact value `N⁴(1) = 1`. -/
theorem maxCutCount4_1 : maxCutCount4 1 = 1 := by
  sorry

/-- Exact value `N⁴(2) = 15`. -/
theorem maxCutCount4_2 : maxCutCount4 2 = 15 := by
  sorry

/-- Exact witness for the `n = 3` departure: `x₁ + 2(x₂ + x₃ + x₄) = 21/2` cuts `63` cells of `[0, 3]⁴` (one more than `F₄(3) = 62`). -/
theorem witness_n3_63 : let v : Fin 4 → ℝ := ![1, 2, 2, 2] IsNormal4 v ∧ cutCount4 3 v (21 / 2) = 63 := by
  sorry

/-- Exact value `N⁴(3) = 63` (proving `N⁴(3) = 63 > 62 = F₄(3)` unconditionally over `ℝ⁴`). -/
theorem maxCutCount4_3 : maxCutCount4 3 = 63 := by
  sorry

theorem prefixSum4_zero (v : Fin 4 → ℝ) : prefixSum4 v 0 = 0 := by
  sorry

theorem prefixSum4_last (v : Fin 4 → ℝ) : prefixSum4 v 4 = ∑ i : Fin 4, v i := by
  sorry

theorem prefixSum4_succ (v : Fin 4 → ℝ) (k : Fin 4) : prefixSum4 v k.succ = prefixSum4 v k.castSucc + v k := by
  sorry

theorem prefixSum4_mono {v : Fin 4 → ℝ} (hv : ∀ i, 0 ≤ v i) {a b : Fin 5} (hab : a ≤ b) : prefixSum4 v a ≤ prefixSum4 v b := by
  sorry

theorem not_mem_badOffsets4_iff (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) : t ∉ badOffsets4 n v ↔ IsGeneric4 n v t := by
  sorry

theorem dot4_insertNth (v : Fin 4 → ℝ) (k : Fin 4) (m : ℕ) (y : Fin 3 → ℕ) : dot4 v (k.insertNth m y) = dot3 (dropCoord k v) y + v k * (m : ℝ) := by
  sorry

theorem sum_dropCoord (v : Fin 4 → ℝ) (k : Fin 4) : ∑ j : Fin 3, dropCoord k v j = (∑ i : Fin 4, v i) - v k := by
  sorry

/-- **Lemma K (Four-Slab Identity):** For `n ≥ 1`, `v > 0`, and generic offset `t`, `cutCount4 n v t = ∑ k : Fin 4, slabCount4 n v k (t - prefixSum4 v k.castSucc)`. -/
theorem lemmaK_four_slabs {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} {t : ℝ} (hv : ∀ i, 0 < v i) (hgen : IsGeneric4 n v t) : cutCount4 n v t = ∑ k : Fin 4, slabCount4 n v k (t - prefixSum4 v k.castSucc) := by
  sorry

/-- **Lemma K (Tail Form):** For `n ≥ 1`, `v > 0`, and generic `t`, with `α_k = (n - 1)(W - v_k) - t_k` and `β_k = t_k - n v_k`, `cutCount4 n v t + ∑ k, (T_k(α_k) + T_k(β_k)) = 4 n³`. -/
theorem lemmaK_tail_form {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} {t : ℝ} (hv : ∀ i, 0 < v i) (hgen : IsGeneric4 n v t) : cutCount4 n v t + ∑ k : Fin 4, (tailCount3 n (dropCoord k v) (((n - 1 : ℕ) : ℝ) * ((∑ i, v i) - v k) - (t - prefixSum4 v k.castSucc)) + tailCount3 n (dropCoord k v) ((t - prefixSum4 v k.castSucc) - (n : ℝ) * v k)) = 4 * n ^ 3 := by
  sorry

/-- In Lemma K, `α_k + β_k = (n - 1) W - (2n - 1) v_k` is independent of the offset `t`. -/
theorem lemmaK_alpha_add_beta {n : ℕ} (hn : 1 ≤ n) (v : Fin 4 → ℝ) (t : ℝ) (k : Fin 4) : (((n - 1 : ℕ) : ℝ) * ((∑ i, v i) - v k) - (t - prefixSum4 v k.castSucc)) + ((t - prefixSum4 v k.castSucc) - (n : ℝ) * v k) = ((n - 1 : ℕ) : ℝ) * (∑ i, v i) - (2 * (n : ℝ) - 1) * v k := by
  sorry

theorem card_lowerBdry (n : ℕ) : (LowerBdry n).card = n ^ 4 - (n - 1) ^ 4 := by
  sorry

theorem card_upperBdry (n : ℕ) : (UpperBdry n).card = n ^ 4 - (n - 1) ^ 4 := by
  sorry

theorem minCoord_le {n : ℕ} (z : Fin 4 → Fin n) (i : Fin 4) : minCoord z ≤ (z i).1 := by
  sorry

theorem exists_eq_minCoord {n : ℕ} (z : Fin 4 → Fin n) : ∃ i : Fin 4, (z i).1 = minCoord z := by
  sorry

theorem le_maxCoord {n : ℕ} (z : Fin 4 → Fin n) (i : Fin 4) : (z i).1 ≤ maxCoord z := by
  sorry

theorem exists_eq_maxCoord {n : ℕ} (z : Fin 4 → Fin n) : ∃ i : Fin 4, (z i).1 = maxCoord z := by
  sorry

theorem maxCoord_lt {n : ℕ} (_hn : 1 ≤ n) (z : Fin 4 → Fin n) : maxCoord z < n := by
  sorry

theorem diagStart_mem_lowerBdry {n : ℕ} (z : Fin 4 → Fin n) : diagStart z ∈ LowerBdry n := by
  sorry

theorem diagEnd_mem_upperBdry {n : ℕ} (hn : 1 ≤ n) (z : Fin 4 → Fin n) : diagEnd hn z ∈ UpperBdry n := by
  sorry

theorem diagStart_diagEnd {n : ℕ} (hn : 1 ≤ n) (z0 : Fin 4 → Fin n) (hz0 : z0 ∈ LowerBdry n) : diagStart (diagEnd hn z0) = z0 := by
  sorry

theorem diagEnd_diagStart {n : ℕ} (hn : 1 ≤ n) (z1 : Fin 4 → Fin n) (hz1 : z1 ∈ UpperBdry n) : diagEnd hn (diagStart z1) = z1 := by
  sorry

/-- **4D Diagonal-Line Partition (`diag_line_partition_4`):** The grid `(Fin 4 → Fin n)` is the disjoint union of the `n⁴ - (n - 1)⁴` diagonal lines indexed by `LowerBdry n`, and any hyperplane with `v ≥ 0` (`∑ v > 0`) cuts at most one cell on each diagonal line. -/
theorem diag_line_partition_4 (n : ℕ) : (Finset.univ : Finset (Fin 4 → Fin n)) = (LowerBdry n).biUnion (diagLine n) ∧ Set.PairwiseDisjoint (↑(LowerBdry n)) (diagLine n) ∧ ∀ {v : Fin 4 → ℝ} {t : ℝ}, (∀ i, 0 ≤ v i) → (0 < ∑ i, v i) → ∀ z0 ∈ LowerBdry n, ((diagLine n z0).filter (fun (z : Fin 4 → Fin n) => Meets4 v t (fun i => (z i : ℕ)))).card ≤ 1 := by
  sorry

/-- **Identity (7.1) (`diag_line_cut_identity`):** For `n ≥ 1`, `v > 0`, and generic `t`, `cutCount4 n v t + (missedLower n v t).card + (missedUpper n v t).card = n⁴ - (n - 1)⁴`. -/
theorem diag_line_cut_identity {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} {t : ℝ} (hv : ∀ i, 0 < v i) (hgen : IsGeneric4 n v t) : cutCount4 n v t + (missedLower n v t).card + (missedUpper n v t).card = n ^ 4 - (n - 1) ^ 4 := by
  sorry

/-- Every nonzero hyperplane cuts at most `n⁴ - (n - 1)⁴` cells of `[0, n]⁴` (`n ≥ 1`). -/
theorem cutCount4_le_diag_lines {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} {t : ℝ} (hv : IsNormal4 v) : cutCount4 n v t ≤ n ^ 4 - (n - 1) ^ 4 := by
  sorry

/-- Positive 1D scaling change of variables for `lintegral`. -/
theorem lintegral_comp_mul_left_pos {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x : ℝ, f (a * x) = ENNReal.ofReal (1 / a) * ∫⁻ y : ℝ, f y := by
  sorry

/-- Base 1D `lintegral` identity for `a U` (`U ~ Unif[-1/2, 1/2]`). -/
theorem lintegral_unif_base {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) : ∫⁻ u in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ψ (a * u) = ∫⁻ z : ℝ, ENNReal.ofReal (unifDensity a z) * ψ z := by
  sorry

/-- Inductive 1D convolution step for `lintegral`. -/
theorem lintegral_unif_conv {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ} (hφ : IsBddCompact φ) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) : ∫⁻ u in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), (∫⁻ s : ℝ, ENNReal.ofReal (φ s) * ψ (a * u + s)) = ∫⁻ z : ℝ, ENNReal.ofReal (conv (unifDensity a) φ z) * ψ z := by
  sorry

/-- **Unit-cube slab volume bound (`volume_unit_cube_slab_le`):** If `v > 0` and `densityList [v 0, v 1, v 2, v 3] y ≤ M` (`M ≥ 0`) for all `y : ℝ`, then `volume {u ∈ [-1/2, 1/2]⁴ | α < v·u < β} ≤ ENNReal.ofReal ((β - α) * M)`. -/
theorem volume_unit_cube_slab_le {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ y : ℝ, densityList [v 0, v 1, v 2, v 3] y ≤ M) {α β : ℝ} : volume {u : Fin 4 → ℝ | (∀ i : Fin 4, |u i| ≤ 1 / 2) ∧ α < ∑ i : Fin 4, v i * u i ∧ ∑ i : Fin 4, v i * u i < β} ≤ ENNReal.ofReal ((β - α) * M) := by
  sorry

/-- **Scaled & centered cube-slab volume bound (`volume_box_slab_le`):** For any center `c : ℝ`, side length `L > 0`, and density bound `M ≥ 0`: `volume {x ∈ [c - L/2, c + L/2]⁴ | α < v·x < β} ≤ ENNReal.ofReal (L³ * (β - α) * M)`. -/
theorem volume_box_slab_le {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ y : ℝ, densityList [v 0, v 1, v 2, v 3] y ≤ M) {c L α β : ℝ} (hL : 0 < L) : volume {x : Fin 4 → ℝ | (∀ i : Fin 4, c - L / 2 ≤ x i ∧ x i ≤ c + L / 2) ∧ α < ∑ i : Fin 4, v i * x i ∧ ∑ i : Fin 4, v i * x i < β} ≤ ENNReal.ofReal (L ^ 3 * (β - α) * M) := by
  sorry

/-- Any affine hyperplane `{y : Fin 3 → ℝ | ∑ j, p j * y j = c}` with `p ≠ 0` has 3D volume `0`. -/
theorem measure_hyperplane3_eq_zero {p : Fin 3 → ℝ} (hp : ∃ j0 : Fin 3, p j0 ≠ 0) (c : ℝ) : volume {y : Fin 3 → ℝ | ∑ j : Fin 3, p j * y j = c} = 0 := by
  sorry

theorem measurableSet_lowerMissCont (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) : MeasurableSet (LowerMissCont h v t l) := by
  sorry

theorem measurableSet_upperMissCont (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) : MeasurableSet (UpperMissCont h v t l) := by
  sorry

theorem measurableSet_cutCont (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) : MeasurableSet (CutCont h v t l) := by
  sorry

/-- `volume (LowerMissCont h v t l) = ENNReal.ofReal (vol3Box h (dropCoord l v) (h * (W - v l) - t))`. -/
theorem volume_lowerMissCont (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ) (l : Fin 4) : volume (LowerMissCont h v t l) = ENNReal.ofReal (vol3Box h (dropCoord l v) ((h : ℝ) * ((∑ i : Fin 4, v i) - v l) - t)) := by
  sorry

/-- **Upper-to-Lower Boundary Volume Transfer (`upper_facet_sum_eq`):** `∑ m, ENNReal.ofReal (vol3Box h (dropCoord m v) (t - W - h v_m)) = ∑ l, volume (UpperMissCont h v t l)`. -/
theorem upper_facet_sum_eq (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ) : let W := ∑ i : Fin 4, v i ∑ m : Fin 4, ENNReal.ofReal (vol3Box h (dropCoord m v) (t - W - (h : ℝ) * v m)) = ∑ l : Fin 4, volume (UpperMissCont h v t l) := by
  sorry

/-- Exact volume identity `∑ l, (volume (CutCont h v t l)).toReal = 4 * h³ - volUL`. -/
theorem vol_cutCont_sum_eq (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ) : let W := ∑ i : Fin 4, v i let volUL := ∑ l : Fin 4, (vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) + vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l)) ∑ l : Fin 4, (volume (CutCont h v t l)).toReal = 4 * (h : ℝ) ^ 3 - volUL := by
  sorry

/-- **Main 4D Section Volume Inequality (`vol_Kprime_le_of_density_bound`):** If `v > 0` with `W = ∑ v` and `densityList [v 0, v 1, v 2, v 3] y ≤ C / W` (`C ≥ 0`) for all `y`, then `4 * h³ - volUL ≤ C * (h + 1)³` for every `h : ℕ`. -/
theorem vol_Kprime_le_of_density_bound (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ y : ℝ, densityList [v 0, v 1, v 2, v 3] y ≤ C / (∑ i : Fin 4, v i)) : let W := ∑ i : Fin 4, v i let volUL := ∑ l : Fin 4, (vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) + vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l)) 4 * (h : ℝ) ^ 3 - volUL ≤ C * ((h : ℝ) + 1) ^ 3 := by
  sorry

/-- **Theorem D (for positive generic hyperplanes, parameterized by density bound `C`):** If `v > 0`, `t` is generic, and `∀ y, densityList [v 0, v 1, v 2, v 3] y ≤ C / ∑ v`, then `cutCount4 (h + 1) v t ≤ C * (h + 1)³ + 6 h² + 4 h + 1`. -/
theorem theoremD_of_density_bound (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) {t : ℝ} (hgen : IsGeneric4 (h + 1) v t) {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ y : ℝ, densityList [v 0, v 1, v 2, v 3] y ≤ C / (∑ i : Fin 4, v i)) : (cutCount4 (h + 1) v t : ℝ) ≤ C * ((h : ℝ) + 1) ^ 3 + 6 * (h : ℝ) ^ 2 + 4 * (h : ℝ) + 1 := by
  sorry

/-- **Unconditional Theorem D (`theoremD_4D_upper_bound`):** For EVERY `n ≥ 1`, EVERY nonzero normal `v : Fin 4 → ℝ`, and EVERY `t : ℝ`: `cutCount4 n v t ≤ (8 / 3) n³ + 6 n² - 8 n + 3`. -/
theorem theoremD_4D_upper_bound {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} (hv : IsNormal4 v) (t : ℝ) : (cutCount4 n v t : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 3 := by
  sorry

/-- **Unconditional Theorem D for `maxCutCount4` (`maxCutCount4_le_theoremD`):** For EVERY `n ≥ 1`, `N⁴(n) ≤ (8 / 3) n³ + 6 n² - 8 n + 3`. -/
theorem maxCutCount4_le_theoremD {n : ℕ} (hn : 1 ≤ n) : (maxCutCount4 n : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 3 := by
  sorry

/-- **Theorem E Case 1 (`cutCount4_le_two_cube_of_half`):** If `v ≥ 0` with `W = ∑ v > 0` and `v 3 ≥ W / 2`, then `cutCount4 n v t ≤ 2 * n³`. Proof: along each of the `n³` lines `(z₀, z₁, z₂, ·)`, `v·z` steps by `v 3 ≥ W / 2`, so the open interval `(t - W, t)` holds at most `2` grid points. -/
theorem cutCount4_le_two_cube_of_half (n : ℕ) {v : Fin 4 → ℝ} (hv_nn : ∀ i, 0 ≤ v i) (hW : 0 < ∑ i : Fin 4, v i) (hhalf : (∑ i : Fin 4, v i) / 2 ≤ v 3) (t : ℝ) : cutCount4 n v t ≤ 2 * n ^ 3 := by
  sorry

/-- **Unconditional Theorem E (`theoremE_4D_upper_bound`):** For EVERY `n ≥ 1`, EVERY nonzero normal `v : Fin 4 → ℝ`, and EVERY `t : ℝ`: `cutCount4 n v t ≤ (8 / 3) n³ + 2 n² + 24 n - 22`. -/
theorem theoremE_4D_upper_bound {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} (hv : IsNormal4 v) (t : ℝ) : (cutCount4 n v t : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 22 := by
  sorry

/-- **Unconditional Theorem E for `maxCutCount4` (`maxCutCount4_le_theoremE`):** For EVERY `n ≥ 1`, `N⁴(n) ≤ (8 / 3) n³ + 2 n² + 24 n - 22`. -/
theorem maxCutCount4_le_theoremE {n : ℕ} (hn : 1 ≤ n) : (maxCutCount4 n : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 22 := by
  sorry

/-- **Unconditional Two-Sided 4D Cheese-Cut Sandwich (`zo02_4D_sandwich`):** For EVERY `n ≥ 4`: `(8 / 3) n³ + n² - (26 / 3) n + 7 ≤ N⁴(n) ≤ (8 / 3) n³ + 2 n² + 24 n - 22`. -/
theorem zo02_4D_sandwich {n : ℕ} (hn : 4 ≤ n) : (8 / 3 : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 - (26 / 3 : ℝ) * (n : ℝ) + 7 ≤ (maxCutCount4 n : ℝ) ∧ (maxCutCount4 n : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 22 := by
  sorry

theorem isBddCompact_integrable {g : ℝ → ℝ} (hg : IsBddCompact g) : Integrable g volume := by
  sorry

theorem unifDensity_isSU {a : ℝ} (ha : 0 < a) : IsSU (unifDensity a) := by
  sorry

theorem unifDensity_isBddCompact {a : ℝ} (ha : 0 < a) : IsBddCompact (unifDensity a) := by
  sorry

theorem integral_unifDensity {a : ℝ} (ha : 0 < a) : ∫ x : ℝ, unifDensity a x = 1 := by
  sorry

theorem conv_comm (g k : ℝ → ℝ) (x : ℝ) : conv g k x = conv k g x := by
  sorry

theorem conv_isBddCompact {g k : ℝ → ℝ} (hg : IsBddCompact g) (hk : IsBddCompact k) : IsBddCompact (conv g k) := by
  sorry

theorem conv_assoc {g k h : ℝ → ℝ} (hg : IsBddCompact g) (hk : IsBddCompact k) (hh : IsBddCompact h) (x : ℝ) : conv (conv g k) h x = conv g (conv k h) x := by
  sorry

theorem densityList_isBddCompact : ∀ {as : List ℝ}, as ≠ [] → (∀ a ∈ as, 0 < a) → IsBddCompact (densityList as) := by
  sorry

theorem densityList_cons_cons (a b : ℝ) (rest : List ℝ) : densityList (a :: b :: rest) = conv (unifDensity a) (densityList (b :: rest)) := by
  sorry

theorem densityList_perm {as bs : List ℝ} (hp : as.Perm bs) (hpos : ∀ a ∈ as, 0 < a) : densityList as = densityList bs := by
  sorry

theorem conv_scale {g k : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (y : ℝ) : conv (fun x => g (x / c) / c) (fun x => k (x / c) / c) y = conv g k (y / c) / c := by
  sorry

theorem unifDensity_scale {c a : ℝ} (hc : 0 < c) (y : ℝ) : unifDensity (c * a) y = unifDensity a (y / c) / c := by
  sorry

theorem densityList_scale {c : ℝ} (hc : 0 < c) : ∀ (as : List ℝ) (y : ℝ), densityList (as.map (c * ·)) y = densityList as (y / c) / c := by
  sorry

/-- Layer-cake identity: for `0 ≤ v ≤ M`, `v = ∫ lam in Ioc 0 M, 1[lam < v]`. -/
theorem layerCake_real {v M : ℝ} (hv0 : 0 ≤ v) (hvM : v ≤ M) : v = ∫ lam in Set.Ioc (0 : ℝ) M, (if lam < v then (1 : ℝ) else 0) := by
  sorry

theorem superlevelRadius_nonneg {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ x, R < |x| → g x = 0) {lam : ℝ} (hlam : 0 < lam) : 0 ≤ superlevelRadius g lam ∧ superlevelRadius g lam ≤ R := by
  sorry

theorem su_superlevel_ae {g : ℝ → ℝ} (hsu : IsSU g) {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ x, R < |x| → g x = 0) {lam : ℝ} (hlam : 0 < lam) : (fun x : ℝ => if lam < g x then (1 : ℝ) else 0) =ᵐ[volume] (fun x : ℝ => if |x| ≤ superlevelRadius g lam then (1 : ℝ) else 0) := by
  sorry

/-- Explicit convolution of two symmetric interval indicators `1_{[-r, r]} * 1_{[-s, s]}`. -/
theorem conv_symm_interval {r s : ℝ} (_hr : 0 ≤ r) (_hs : 0 ≤ s) (x : ℝ) : conv (fun t => if |t| ≤ r then (1 : ℝ) else 0) (fun t => if |t| ≤ s then (1 : ℝ) else 0) x = max 0 (min (2 * r) (min (2 * s) (r + s - |x|))) := by
  sorry

/-- **Step 1 (Wintner SU Closure):** The convolution of two bounded compactly supported SU functions is SU. -/
theorem conv_isSU {g k : ℝ → ℝ} (hg_su : IsSU g) (hk_su : IsSU k) (hg_bc : IsBddCompact g) (hk_bc : IsBddCompact k) : IsSU (conv g k) := by
  sorry

theorem densityList_isSU : ∀ {as : List ℝ}, as ≠ [] → (∀ a ∈ as, 0 < a) → IsSU (densityList as) := by
  sorry

theorem densityList_le_zero {as : List ℝ} (hne : as ≠ []) (hpos : ∀ a ∈ as, 0 < a) (y : ℝ) : densityList as y ≤ densityList as 0 := by
  sorry

/-- Exact trapezoid density of `b U₁ + c U₂` for `b ≥ c > 0`. -/
theorem twoWeight_density_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcb : c ≤ b) (y : ℝ) : densityList [b, c] y = max 0 (min c ((b + c) / 2 - |y|)) / (b * c) := by
  sorry

/-- Exact integral `∫ y in (-x)..x, densityList [b, c] y = twoWeightCdf (b + c) ((b - c) / 2) x`. -/
theorem integral_twoWeightDensity {b c x : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hx : 0 ≤ x) : ∫ y in (-x)..x, densityList [b, c] y = twoWeightCdf (b + c) ((b - c) / 2) x := by
  sorry

/-- **Step 2 (Robin Hood Monotonicity):** For fixed `s > 0` and `x ≥ 0`, `twoWeightCdf s δ x` is non-increasing in `δ ∈ [0, s / 2)`. -/
theorem twoWeightCdf_antitone {s δ' δ x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hδ' : 0 ≤ δ') (hδle : δ' ≤ δ) (hδs : δ < s / 2) : twoWeightCdf s δ x ≤ twoWeightCdf s δ' x := by
  sorry

/-- **Step 3 (Transfer Never Lowers Central Density):** For `b ≥ c > 0`, `0 ≤ ε ≤ (b - c) / 2`, and positive weights `rest`, `densityList (b :: c :: rest) 0 ≤ densityList ((b - ε) :: (c + ε) :: rest) 0`. -/
theorem transfer_central_le {b c ε : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hε0 : 0 ≤ ε) (hε : ε ≤ (b - c) / 2) (rest : List ℝ) (hrest : ∀ w ∈ rest, 0 < w) : densityList (b :: c :: rest) 0 ≤ densityList ((b - ε) :: (c + ε) :: rest) 0 := by
  sorry

/-- **Step 4 (Theorem V General Bound):** For every `d ≥ 2`, positive weights `as` of length `d` summing to `1`, and every `y : ℝ`, `densityList as y ≤ densityList (List.replicate d (1 / (d : ℝ))) 0`. -/
theorem densityList_le_uniform {d : ℕ} (hd : 2 ≤ d) {as : List ℝ} (hlen : as.length = d) (hpos : ∀ a ∈ as, 0 < a) (hsum : as.sum = 1) (y : ℝ) : densityList as y ≤ densityList (List.replicate d (1 / (d : ℝ))) 0 := by
  sorry

/-- Exact value `V₂ = f_{[1/2, 1/2]}(0) = 2`. -/
theorem theoremV_val_2 : densityList [1 / 2, 1 / 2] 0 = 2 := by
  sorry

/-- Helper: triangle density `densityList [1, 1] y = max 0 (1 - |y|)`. -/
theorem densityList_one_one (y : ℝ) : densityList [1, 1] y = max 0 (1 - |y|) := by
  sorry

/-- Exact value `V₃ = f_{[1/3, 1/3, 1/3]}(0) = 9 / 4`. -/
theorem theoremV_val_3 : densityList [1 / 3, 1 / 3, 1 / 3] 0 = 9 / 4 := by
  sorry

/-- Exact value `V₄ = f_{[1/4, 1/4, 1/4, 1/4]}(0) = 8 / 3`. -/
theorem theoremV_val_4 : densityList [1 / 4, 1 / 4, 1 / 4, 1 / 4] 0 = 8 / 3 := by
  sorry

/-- **Theorem V (`d = 2`):** For all `a, b > 0` and `y : ℝ`, `f_{[a, b]}(y) ≤ 2 / (a + b)`. -/
theorem theoremV_bound_2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) : densityList [a, b] y ≤ 2 / (a + b) := by
  sorry

/-- **Theorem V (`d = 3`):** For all `a, b, c > 0` and `y : ℝ`, `f_{[a, b, c]}(y) ≤ (9 / 4) / (a + b + c)`. -/
theorem theoremV_bound_3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (y : ℝ) : densityList [a, b, c] y ≤ (9 / 4) / (a + b + c) := by
  sorry

/-- **Theorem V (`d = 4`):** For all `v > 0` and `y : ℝ`, `f_v(y) ≤ (8 / 3) / ∑ v`. -/
theorem theoremV_bound_4 {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (y : ℝ) : densityList [v 0, v 1, v 2, v 3] y ≤ (8 / 3) / (∑ i : Fin 4, v i) := by
  sorry

/-- **Far-Field 4D Density Bound (Theorem E Case 2):** When `v > 0` and `v 0 / ∑ v < 1 / 10`, `f_v(y) ≤ (5 / 2) / ∑ v` for every `y : ℝ`. -/
theorem theoremV_4D_far_field {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (hfar : v 0 / (∑ i : Fin 4, v i) < 1 / 10) (y : ℝ) : densityList [v 0, v 1, v 2, v 3] y ≤ (5 / 2) / (∑ i : Fin 4, v i) := by
  sorry

/-- Pointwise window for `secondOrderRatio n` for every `n ≥ 4`. -/
theorem secondOrderRatio_bounds {n : ℕ} (hn : 4 ≤ n) : 1 - 26 / (3 * (n : ℝ)) + 7 / (n : ℝ) ^ 2 ≤ secondOrderRatio n ∧ secondOrderRatio n ≤ 2 + 24 / (n : ℝ) - 22 / (n : ℝ) ^ 2 := by
  sorry

/-- **Second-Order Asymptotic Window (`asymptotic_window`, Corollary 11):** Combines the pointwise bounds for `R(n) = (N⁴(n) - (8/3) n³) / n²` for `n ≥ 4`, the asymptotic estimate `N⁴(n) - (8/3) n³ = O(n²)`, and the limit-point window `1 ≤ liminf R(n) ≤ limsup R(n) ≤ 2`. -/
theorem asymptotic_window : (∀ n : ℕ, 4 ≤ n → 1 - 26 / (3 * (n : ℝ)) + 7 / (n : ℝ) ^ 2 ≤ secondOrderRatio n ∧ secondOrderRatio n ≤ 2 + 24 / (n : ℝ) - 22 / (n : ℝ) ^ 2) ∧ ((fun n : ℕ => (maxCutCount4 n : ℝ) - (8 / 3 : ℝ) * (n : ℝ) ^ 3) =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2)) ∧ (1 ≤ liminf secondOrderRatio atTop ∧ liminf secondOrderRatio atTop ≤ limsup secondOrderRatio atTop ∧ limsup secondOrderRatio atTop ≤ 2) := by
  sorry

end CheeseCut4D
