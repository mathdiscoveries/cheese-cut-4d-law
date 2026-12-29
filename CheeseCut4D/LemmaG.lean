/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCut4D.SlabAndDiag
public import CheeseCut4D.RealDefs
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Lemma G (Trapezoid Weighted Lattice-Point Lower Bound) and Proposition S (4D)

Formalizes the Lemma G trapezoid bound and Proposition S of the companion analysis
unconditionally over `ℝ`, using pure elementary 1D calculus (`intervalIntegral`, integration by
parts once, and telescoping monotone differences — no Stieltjes integration or bounded-variation
machinery required):

* `ramp_trap_bounds`: exact trapezoid error bounds `0 ≤ T(r) - ∫ r ≤ β / 8` for a linear
  ramp `r(x) = max (α - β x) 0` (`β > 0`).
* `lam_trap_bound`: Step 2 trapezoid lower bound for `lam1 h p_i (c - p_m * x)` (`p_m, p_i > 0`).
* `ar_trap_bound`: Step 3 trapezoid lower bound for `Ar h p_m p_i (c - p_o * x)`
  (`p_o, p_m, p_i > 0`) via `∫_0^{1/2} t (g'(s + 1/2 + t) - g'(s + 1/2 - t)) dt`.
* `lemmaG_ordered`: **Lemma G** for arbitrary positive weights `(p_o, p_m, p_i)`.
* `vol3Box_eq_measure` & `vol3Box_perm`: identification of `vol3Box` with 3D Lebesgue volume
  and symmetry under coordinate permutations for positive weights (`∀ j, 0 < p j`).
* `theoremD_counting_step`: `#A ≥ vol(U')` and `#A' ≥ vol(L')` (covering step of Theorem D, for
  positive normal `v`).
* For `h ≥ 1`, `0 < v 0 ≤ v 1 ≤ v 2 ≤ v 3` and `IsGeneric4 (h + 1) v t`, `propositionS_4D`
  pairs the 16 facet terms across `(0, 2)`, `(0, 3)`, `(1, 2)`, `(1, 3)` and their reversals.
  With `W = ∑ i, v i` and `i, k` the two remaining coordinates, `Ar_compl` and
  `Ar_sub_le_strip` give the lower bound `h² - W * h / max(v_i, v_k)` for each unweighted
  sum of two areas. The proof uses `Ar_symm` to match the terms and halves the bound
  for each pair's weighted contribution.
-/

@[expose] public section

namespace CheeseCut4D

open Finset MeasureTheory

/-! ### Weights, 1D/2D/3D continuous box volumes, and trapezoid sum -/

/-- Identity `∑_{s=0}^h w_h(s) f(s) = trapSum h f + f(0) / 2`. -/
lemma sum_wHalf_eq_trapSum (h : ℕ) (f : ℝ → ℝ) :
    ∑ s ∈ Finset.range (h + 1), wHalf h s * f (s : ℝ) = trapSum h f + f 0 / 2 := by
  induction h with
  | zero =>
    simp [wHalf, trapSum]
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hprev : ∑ s ∈ Finset.range m, wHalf (m + 1) s * f (s : ℝ) =
        ∑ s ∈ Finset.range m, wHalf m s * f (s : ℝ) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hsm : s < m := Finset.mem_range.1 hs
      have h1 : s ≠ m + 1 := by omega
      have h2 : s ≠ m := by omega
      simp [wHalf, h1, h2]
    have ih' : ∑ s ∈ Finset.range m, wHalf m s * f (s : ℝ) + wHalf m m * f (m : ℝ) =
        trapSum m f + f 0 / 2 := by
      rwa [Finset.sum_range_succ] at ih
    rw [hprev]
    have hw1 : wHalf (m + 1) m = 1 := by simp [wHalf]
    have hw2 : wHalf (m + 1) (m + 1) = 1 / 2 := by simp [wHalf]
    have hw0 : wHalf m m = 1 / 2 := by simp [wHalf]
    rw [hw1, hw2]
    rw [hw0] at ih'
    have htrap : trapSum (m + 1) f =
        trapSum m f + (f (m : ℝ) + f ((m + 1 : ℕ) : ℝ)) / 2 := by
      unfold trapSum; rw [Finset.sum_range_succ]
    rw [htrap]
    linarith

lemma hasDerivAt_quadRamp (u : ℝ) : HasDerivAt quadRamp (max u 0) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · -- u < 0: locally 0
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 u := hasDerivAt_const u 0
    have hev : quadRamp =ᶠ[nhds u] (fun _ => 0) := by
      filter_upwards [gt_mem_nhds hu] with x hx
      simp [quadRamp, max_eq_right hx.le]
    simpa [max_eq_right hu.le] using h0.congr_of_eventuallyEq hev
  · -- u = 0: directly from definition
    rw [max_self, hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • (quadRamp (0 + t) - quadRamp 0)‖ ≤ |t| / 2 := by
      intro t
      by_cases ht : t = 0
      · subst ht; simp [quadRamp]
      · simp only [zero_add, quadRamp, max_self, sq, mul_zero, zero_div, sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm : |max t 0| ≤ |t| := by
          rcases le_total 0 t with h | h
          · rw [max_eq_left h]
          · rw [max_eq_right h, abs_zero]; exact abs_nonneg t
        have hsq : |max t 0| * |max t 0| ≤ |t| * |t| :=
          mul_le_mul hm hm (abs_nonneg _) (abs_nonneg _)
        have hpos : (0 : ℝ) < |t| := abs_pos.2 ht
        calc |t|⁻¹ * (|max t 0| * |max t 0| / 2)
            ≤ |t|⁻¹ * (|t| * |t| / 2) := by gcongr
          _ = |t| / 2 := by field_simp
    refine squeeze_zero_norm hbound ?_
    have hc : Continuous (fun t : ℝ => |t| / 2) := continuous_abs.div_const 2
    have hlim := hc.continuousAt (x := (0 : ℝ))
    simpa using hlim.mono_left nhdsWithin_le_nhds
  · -- u > 0: locally x^2 / 2
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := by
      simpa using ((hasDerivAt_pow 2 u).div_const 2)
    have hev : quadRamp =ᶠ[nhds u] (fun x => x ^ 2 / 2) := by
      filter_upwards [lt_mem_nhds hu] with x hx
      simp [quadRamp, max_eq_left hx.le]
    simpa [max_eq_left hu.le] using h1.congr_of_eventuallyEq hev

/-- Total 1D slice function `lam1 h p u = min(h, max(u, 0) / p)`. Under the positive-weight
hypothesis `p > 0`, it equals the 1D sublevel-set length `∫ x in 0..h, 1[p * x < u]`
(`lam1_eq_intervalIntegral`). Outside `p > 0` (for example `p = 0`, where `max u 0 / 0 = 0` in
Lean so `lam1 h 0 u = 0`), this definition need not equal the geometric sublevel-set length,
and `continuous_lam1` concerns this total Lean function. -/
noncomputable def lam1 (h : ℕ) (p : ℝ) (u : ℝ) : ℝ :=
  min (h : ℝ) (max u 0 / p)

lemma lam1_eq_diff {h : ℕ} {p : ℝ} (hp : 0 < p) (u : ℝ) :
    lam1 h p u = (max u 0 - max (u - (h : ℝ) * p) 0) / p := by
  unfold lam1
  have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  rcases le_total u 0 with h1 | h1
  · rw [max_eq_right h1, max_eq_right (by nlinarith : u - (h : ℝ) * p ≤ 0)]
    simp [hh]
  · rcases le_total u ((h : ℝ) * p) with h2 | h2
    · rw [max_eq_left h1, max_eq_right (by linarith : u - (h : ℝ) * p ≤ 0), sub_zero]
      exact min_eq_right ((div_le_iff₀ hp).2 (by linarith))
    · rw [max_eq_left h1, max_eq_left (by linarith : 0 ≤ u - (h : ℝ) * p)]
      have hge : (h : ℝ) ≤ u / p := (le_div_iff₀ hp).2 (by linarith)
      rw [min_eq_left hge]
      field_simp
      ring

lemma lam1_nonneg {h : ℕ} {p : ℝ} (hp : 0 < p) (u : ℝ) : 0 ≤ lam1 h p u := by
  unfold lam1
  exact le_min (Nat.cast_nonneg h) (div_nonneg (le_max_right _ _) hp.le)

-- Note: continuity of the total Lean function `lam1 h p` for any `p : ℝ` (equals 1D
-- geometric sublevel-set length only under `p > 0`; identically `0` at `p = 0`).
lemma continuous_lam1 (h : ℕ) (p : ℝ) : Continuous (lam1 h p) := by
  unfold lam1
  exact continuous_const.min ((continuous_id.max continuous_const).div_const p)

lemma lam1_eq_intervalIntegral {h : ℕ} {p : ℝ} (hp : 0 < p) (u : ℝ) :
    lam1 h p u = ∫ x in (0 : ℝ)..(h : ℝ), (if p * x < u then (1 : ℝ) else 0) := by
  have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  rw [intervalIntegral.integral_of_le hh]
  rcases le_total u 0 with hu0 | hu0
  · have hlam : lam1 h p u = 0 := by
      unfold lam1; rw [max_eq_right hu0, zero_div, min_eq_right hh]
    rw [hlam]
    symm
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hnot : ¬(p * x < u) := by nlinarith [hx.1]
    simp [hnot]
  · rcases le_total ((h : ℝ) * p) u with huh | huh
    · have hlam : lam1 h p u = (h : ℝ) := by
        unfold lam1; rw [max_eq_left hu0, min_eq_left ((le_div_iff₀ hp).2 (by linarith))]
      rw [hlam]
      have hmeas : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0 : ℝ) (h : ℝ) →
          (if p * x < u then (1 : ℝ) else 0) = (1 : ℝ) := by
        filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ (h : ℝ) by rw [ae_iff]; simp] with x hxh hxI
        have hxlt : x < (h : ℝ) := lt_of_le_of_ne hxI.2 hxh
        simp [show p * x < u by nlinarith]
      rw [setIntegral_congr_ae measurableSet_Ioc hmeas, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioc_of_le hh, sub_zero]
    · set c := u / p
      have hc0 : 0 ≤ c := div_nonneg hu0 hp.le
      have hch : c ≤ (h : ℝ) := (div_le_iff₀ hp).2 (by linarith)
      have hlam : lam1 h p u = c := by
        unfold lam1; rw [max_eq_left hu0, min_eq_right hch]
      rw [hlam]
      have hsplit : Set.Ioc (0 : ℝ) (h : ℝ) = Set.Ioc 0 c ∪ Set.Ioc c (h : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc hc0 hch).symm
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) c) (Set.Ioc c (h : ℝ)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hmeas_fn : Measurable (fun x : ℝ => if p * x < u then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)
          measurable_const measurable_const
      have hi1 : IntegrableOn (fun x : ℝ => if p * x < u then (1 : ℝ) else 0) (Set.Ioc 0 c) volume :=
        IntegrableOn.of_bound measure_Ioc_lt_top hmeas_fn.aestronglyMeasurable 1
          (ae_of_all _ fun x => by dsimp; split_ifs <;> norm_num)
      have hi2 : IntegrableOn (fun x : ℝ => if p * x < u then (1 : ℝ) else 0) (Set.Ioc c (h : ℝ)) volume :=
        IntegrableOn.of_bound measure_Ioc_lt_top hmeas_fn.aestronglyMeasurable 1
          (ae_of_all _ fun x => by dsimp; split_ifs <;> norm_num)
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
      have hI1 : ∫ x in Set.Ioc (0 : ℝ) c, (if p * x < u then (1 : ℝ) else 0) = c := by
        have hmeas : ∀ᵐ x ∂volume, x ∈ Set.Ioc 0 c → (if p * x < u then (1 : ℝ) else 0) = (1 : ℝ) := by
          filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ c by rw [ae_iff]; simp] with x hxc hxI
          have hlt : x < c := lt_of_le_of_ne hxI.2 hxc
          have hpx : p * x < u := by have := (lt_div_iff₀ hp).1 hlt; linarith
          simp [hpx]
        rw [setIntegral_congr_ae measurableSet_Ioc hmeas, setIntegral_const, smul_eq_mul, mul_one,
            Real.volume_real_Ioc_of_le hc0, sub_zero]
      have hI2 : ∫ x in Set.Ioc c (h : ℝ), (if p * x < u then (1 : ℝ) else 0) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro x hx
        have hpx : ¬(p * x < u) := by
          have := (div_le_iff₀ hp).1 hx.1.le; linarith
        simp [hpx]
      rw [hI1, hI2, add_zero]

/-- Total 2D iterated integral `Ar h p1 p2 u = ∫_0^h lam1 h p2 (u - p1 * x) dx`. Under the
positive-weight hypotheses `p1 > 0` and `p2 > 0`, it equals the iterated integral of the 2D
sublevel indicator on `[0, h]²` (`Ar_eq_double_integral`), i.e. the 2D sublevel area of
`{(x, y) ∈ [0, h]² | p1 * x + p2 * y < u}`. -/
noncomputable def Ar (h : ℕ) (p1 p2 : ℝ) (u : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(h : ℝ), lam1 h p2 (u - p1 * x)

lemma integral_max_linear {a b α β : ℝ} (hβ : 0 < β) :
    ∫ x in a..b, max (α - β * x) 0 =
      (quadRamp (α - β * a) - quadRamp (α - β * b)) / β := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => -(quadRamp (α - β * y) / β)) (max (α - β * x) 0) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ => α - β * y) (-β) x := by
      have hm : HasDerivAt (fun y : ℝ => β * y) β x := by
        simpa using (hasDerivAt_id x).const_mul β
      have hs := (hasDerivAt_const x α).sub hm
      convert hs using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => quadRamp (α - β * y)) (max (α - β * x) 0 * (-β)) x := by
      have hc := HasDerivAt.comp x (hasDerivAt_quadRamp (α - β * x)) h1
      exact hc
    have h3 : HasDerivAt (fun y : ℝ => -(quadRamp (α - β * y) / β))
        (-(max (α - β * x) 0 * (-β) / β)) x := (h2.div_const β).neg
    convert h3 using 1
    field_simp
  have hcont : Continuous (fun x => max (α - β * x) 0) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  ring

/-- For `p1 > 0` and `p2 > 0`, exact closed form of `Ar h p1 p2 u` as a 4-term quadratic ramp
combination (manifestly symmetric in `p1` and `p2`). -/
theorem Ar_closed_form {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) :
    Ar h p1 p2 u =
      (quadRamp u - quadRamp (u - (h : ℝ) * p1) - quadRamp (u - (h : ℝ) * p2) +
        quadRamp (u - (h : ℝ) * p1 - (h : ℝ) * p2)) / (p1 * p2) := by
  unfold Ar
  simp_rw [lam1_eq_diff hp2]
  have h1 : IntervalIntegrable (fun x => max (u - p1 * x) 0) volume 0 (h : ℝ) :=
    ((continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x => max (u - p1 * x - (h : ℝ) * p2) 0) volume 0 (h : ℝ) :=
    (((continuous_const.sub (continuous_const.mul continuous_id)).sub continuous_const).max
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub h1 h2]
  have hI1 := integral_max_linear (a := (0 : ℝ)) (b := (h : ℝ)) (α := u) hp1
  have hI2 : ∫ x in (0 : ℝ)..(h : ℝ), max (u - p1 * x - (h : ℝ) * p2) 0 =
      (quadRamp (u - (h : ℝ) * p2) - quadRamp (u - (h : ℝ) * p2 - p1 * (h : ℝ))) / p1 := by
    have heq : (fun x => max (u - p1 * x - (h : ℝ) * p2) 0) =
        (fun x => max ((u - (h : ℝ) * p2) - p1 * x) 0) := by
      funext x; congr 1; ring
    rw [heq]
    simpa using integral_max_linear (a := (0 : ℝ)) (b := (h : ℝ)) (α := u - (h : ℝ) * p2) hp1
  rw [hI1, hI2]
  have e1 : u - p1 * 0 = u := by ring
  have e2 : u - p1 * (h : ℝ) = u - (h : ℝ) * p1 := by ring
  have e3 : u - (h : ℝ) * p2 - p1 * (h : ℝ) = u - (h : ℝ) * p1 - (h : ℝ) * p2 := by ring
  rw [e1, e2, e3]
  field_simp
  ring

lemma Ar_symm {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) :
    Ar h p1 p2 u = Ar h p2 p1 u := by
  rw [Ar_closed_form hp1 hp2, Ar_closed_form hp2 hp1]
  have e : u - (h : ℝ) * p2 - (h : ℝ) * p1 = u - (h : ℝ) * p1 - (h : ℝ) * p2 := by ring
  rw [e]
  ring

/-- For `p1 > 0` and `p2 > 0`, complement identity `Ar h p1 p2 (h*(p1+p2) - u) + Ar h p1 p2 u = h²`. -/
lemma Ar_compl {h : ℕ} {p1 p2 : ℝ} (_hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) :
    Ar h p1 p2 ((h : ℝ) * (p1 + p2) - u) + Ar h p1 p2 u = (h : ℝ) ^ 2 := by
  -- Use direct integral reflection x ↦ h - x and lam1(w) + lam1(h*p2 - w) = h
  have hlam_compl : ∀ w : ℝ, lam1 h p2 ((h : ℝ) * p2 - w) + lam1 h p2 w = (h : ℝ) := by
    intro w
    rw [lam1_eq_diff hp2, lam1_eq_diff hp2]
    have hpos : ∀ z : ℝ, max z 0 - max (-z) 0 = z := fun z => by
      rcases le_total 0 z with hz | hz
      · rw [max_eq_left hz, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hz, max_eq_left (by linarith)]; ring
    have e1 : (h : ℝ) * p2 - w - (h : ℝ) * p2 = -w := by ring
    have e2 : (h : ℝ) * p2 - w = -(w - (h : ℝ) * p2) := by ring
    rw [e1]
    have hA := hpos w
    have hB := hpos (w - (h : ℝ) * p2)
    rw [← e2] at hB
    field_simp
    linarith
  unfold Ar
  have hrefl : ∫ x in (0 : ℝ)..(h : ℝ), lam1 h p2 ((h : ℝ) * (p1 + p2) - u - p1 * x) =
      ∫ x in (0 : ℝ)..(h : ℝ), lam1 h p2 ((h : ℝ) * p2 - (u - p1 * x)) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun y => lam1 h p2 ((h : ℝ) * (p1 + p2) - u - p1 * y)) (h : ℝ) (a := (0 : ℝ)) (b := (h : ℝ))
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only
    congr 1; ring
  rw [hrefl]
  have hi1 : IntervalIntegrable (fun x => lam1 h p2 ((h : ℝ) * p2 - (u - p1 * x))) volume 0 (h : ℝ) :=
    ((continuous_lam1 h p2).comp (continuous_const.sub
      (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => lam1 h p2 (u - p1 * x)) volume 0 (h : ℝ) :=
    ((continuous_lam1 h p2).comp
      (continuous_const.sub (continuous_const.mul continuous_id))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hi1 hi2]
  simp_rw [hlam_compl]
  simp [sq]

/-- Total real-valued function `L_up(u) = min(h / max p1 p2, max u 0 / (p1 * p2))`.
Under the positive-weight hypotheses `p1 > 0` and `p2 > 0`, it is a nondecreasing ramp
(`chordUp_mono`) rising linearly from `0` to the plateau `h / max p1 p2` and forms the
positive term in `Ar'(u) = chordUp h p1 p2 u - chordDown h p1 p2 u` (`hasDerivAt_Ar`). -/
noncomputable def chordUp (h : ℕ) (p1 p2 : ℝ) (u : ℝ) : ℝ :=
  min ((h : ℝ) / max p1 p2) (max u 0 / (p1 * p2))

/-- Total real-valued function
`L_down(u) = min(h / max p1 p2, max (u - h * max p1 p2) 0 / (p1 * p2))`. Under the
positive-weight hypotheses `p1 > 0` and `p2 > 0`, it is a nondecreasing shifted ramp
(`chordDown_mono`) subtracted from `chordUp` to produce the falling branch of
`Ar'(u) = chordUp h p1 p2 u - chordDown h p1 p2 u` (`hasDerivAt_Ar`). -/
noncomputable def chordDown (h : ℕ) (p1 p2 : ℝ) (u : ℝ) : ℝ :=
  min ((h : ℝ) / max p1 p2) (max (u - (h : ℝ) * max p1 p2) 0 / (p1 * p2))

/-- Total chord-length helper `chordUp h p1 p2 u - chordDown h p1 p2 u`. Under the
positive-weight hypotheses `p1 > 0` and `p2 > 0`, `chordUp - chordDown` equals the derivative
`Ar'(u)` (`hasDerivAt_Ar`); outside that domain, `continuous_chordLen` concerns this total Lean
function rather than a geometric chord derivative. -/
noncomputable def chordLen (h : ℕ) (p1 p2 : ℝ) (u : ℝ) : ℝ :=
  chordUp h p1 p2 u - chordDown h p1 p2 u

lemma chordDown_mono {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) :
    Monotone (chordDown h p1 p2) := by
  intro a b hab
  unfold chordDown
  apply min_le_min_left
  apply div_le_div_of_nonneg_right _ (mul_pos hp1 hp2).le
  exact max_le_max_right 0 (by linarith)

lemma chordUp_mono {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) :
    Monotone (chordUp h p1 p2) := by
  intro a b hab
  unfold chordUp
  apply min_le_min_left
  apply div_le_div_of_nonneg_right _ (mul_pos hp1 hp2).le
  exact max_le_max_right 0 hab

lemma chordDown_bounds {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) :
    0 ≤ chordDown h p1 p2 u ∧ chordDown h p1 p2 u ≤ (h : ℝ) / max p1 p2 := by
  unfold chordDown
  refine ⟨le_min ?_ ?_, min_le_left _ _⟩
  · exact div_nonneg (Nat.cast_nonneg h) (le_max_of_le_left hp1.le)
  · exact div_nonneg (le_max_right _ _) (mul_pos hp1 hp2).le

lemma chordLen_le {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) :
    chordLen h p1 p2 u ≤ (h : ℝ) / max p1 p2 := by
  unfold chordLen
  have h1 : chordUp h p1 p2 u ≤ (h : ℝ) / max p1 p2 := min_le_left _ _
  have h2 : 0 ≤ chordDown h p1 p2 u := (chordDown_bounds hp1 hp2 u).1
  linarith

lemma hasDerivAt_Ar {h : ℕ} {p1 p2 : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (u : ℝ) :
    HasDerivAt (Ar h p1 p2) (chordLen h p1 p2 u) u := by
  have heq : Ar h p1 p2 = fun y =>
      (quadRamp y - quadRamp (y - (h : ℝ) * p1) - quadRamp (y - (h : ℝ) * p2) +
        quadRamp (y - (h : ℝ) * p1 - (h : ℝ) * p2)) / (p1 * p2) := by
    funext y; exact Ar_closed_form hp1 hp2 y
  rw [heq]
  have hd1 := hasDerivAt_quadRamp u
  have hd_shift : ∀ c : ℝ, HasDerivAt (fun y : ℝ => quadRamp (y - c)) (max (u - c) 0) u := fun c => by
    have hsub : HasDerivAt (fun y : ℝ => y - c) 1 u := (hasDerivAt_id u).sub_const c
    have hc := (hasDerivAt_quadRamp (u - c)).comp u hsub
    exact hc.congr_deriv (mul_one _)
  have hd2 := hd_shift ((h : ℝ) * p1)
  have hd3 := hd_shift ((h : ℝ) * p2)
  have hd4 : HasDerivAt (fun y : ℝ => quadRamp (y - (h : ℝ) * p1 - (h : ℝ) * p2))
      (max (u - (h : ℝ) * p1 - (h : ℝ) * p2) 0) u := by
    have heq4 : (fun y : ℝ => quadRamp (y - (h : ℝ) * p1 - (h : ℝ) * p2)) =
        (fun y : ℝ => quadRamp (y - ((h : ℝ) * p1 + (h : ℝ) * p2))) := by
      funext y; congr 1; ring
    rw [heq4, show u - (h : ℝ) * p1 - (h : ℝ) * p2 = u - ((h : ℝ) * p1 + (h : ℝ) * p2) by ring]
    exact hd_shift ((h : ℝ) * p1 + (h : ℝ) * p2)
  have hcomb := (((hd1.sub hd2).sub hd3).add hd4).div_const (p1 * p2)
  convert hcomb using 1
  -- Show chordLen h p1 p2 u = (max u 0 - max (u - h*p1) 0 - max (u - h*p2) 0 + max (u - h*p1 - h*p2) 0) / (p1 * p2)
  set a := min p1 p2
  set b := max p1 p2
  have ha : 0 < a := lt_min hp1 hp2
  have hb : 0 < b := lt_max_of_lt_left hp1
  have hab : a ≤ b := min_le_max
  have hprod : a * b = p1 * p2 := min_mul_max p1 p2
  have hsum : a + b = p1 + p2 := min_add_max p1 p2
  have hpair : max (u - (h : ℝ) * p1) 0 + max (u - (h : ℝ) * p2) 0 =
      max (u - (h : ℝ) * a) 0 + max (u - (h : ℝ) * b) 0 := by
    rcases le_total p1 p2 with hle | hle
    · simp [a, b, min_eq_left hle, max_eq_right hle]
    · simp [a, b, min_eq_right hle, max_eq_left hle, add_comm]
  have hhh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hup : chordUp h p1 p2 u = (max u 0 - max (u - (h : ℝ) * a) 0) / (p1 * p2) := by
    unfold chordUp
    have hha : (h : ℝ) / b = ((h : ℝ) * a) / (p1 * p2) := by
      rw [← hprod]; field_simp
    rw [show max p1 p2 = b from rfl, hha]
    rcases le_total u 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by nlinarith : u - (h : ℝ) * a ≤ 0), sub_self, zero_div]
      exact min_eq_right (div_nonneg (mul_nonneg hhh ha.le) (mul_pos hp1 hp2).le)
    · rcases le_total u ((h : ℝ) * a) with h2 | h2
      · rw [max_eq_left h1, max_eq_right (by linarith : u - (h : ℝ) * a ≤ 0), sub_zero]
        exact min_eq_right (div_le_div_of_nonneg_right h2 (mul_pos hp1 hp2).le)
      · rw [max_eq_left h1, max_eq_left (by linarith : 0 ≤ u - (h : ℝ) * a)]
        rw [min_eq_left (div_le_div_of_nonneg_right h2 (mul_pos hp1 hp2).le)]
        ring
  have hdown : chordDown h p1 p2 u =
      (max (u - (h : ℝ) * b) 0 - max (u - (h : ℝ) * p1 - (h : ℝ) * p2) 0) / (p1 * p2) := by
    unfold chordDown
    have hha : (h : ℝ) / b = ((h : ℝ) * a) / (p1 * p2) := by
      rw [← hprod]; field_simp
    have hsub_eq : u - (h : ℝ) * p1 - (h : ℝ) * p2 = u - (h : ℝ) * b - (h : ℝ) * a := by
      nlinarith
    rw [show max p1 p2 = b from rfl, hha, hsub_eq]
    rcases le_total (u - (h : ℝ) * b) 0 with h1 | h1
    · rw [max_eq_right h1, max_eq_right (by nlinarith : u - (h : ℝ) * b - (h : ℝ) * a ≤ 0),
          sub_self, zero_div]
      exact min_eq_right (div_nonneg (mul_nonneg hhh ha.le) (mul_pos hp1 hp2).le)
    · rcases le_total (u - (h : ℝ) * b) ((h : ℝ) * a) with h2 | h2
      · rw [max_eq_left h1, max_eq_right (by linarith : u - (h : ℝ) * b - (h : ℝ) * a ≤ 0),
            sub_zero]
        exact min_eq_right (div_le_div_of_nonneg_right h2 (mul_pos hp1 hp2).le)
      · rw [max_eq_left h1, max_eq_left (by linarith : 0 ≤ u - (h : ℝ) * b - (h : ℝ) * a)]
        rw [min_eq_left (div_le_div_of_nonneg_right h2 (mul_pos hp1 hp2).le)]
        ring
  unfold chordLen
  rw [hup, hdown]
  have hlin : (max u 0 - max (u - (h : ℝ) * a) 0) -
      (max (u - (h : ℝ) * b) 0 - max (u - (h : ℝ) * p1 - (h : ℝ) * p2) 0) =
      max u 0 - max (u - (h : ℝ) * p1) 0 - max (u - (h : ℝ) * p2) 0 +
      max (u - (h : ℝ) * p1 - (h : ℝ) * p2) 0 := by linarith
  rw [← sub_div, hlin]

-- Note: continuity of the total Lean function `chordLen h p1 p2` for any `p1, p2 : ℝ`
-- (equals `Ar'(u)` under `p1 > 0` and `p2 > 0`).
lemma continuous_chordLen (h : ℕ) (p1 p2 : ℝ) : Continuous (chordLen h p1 p2) := by
  unfold chordLen chordUp chordDown
  have c1 : Continuous (fun u : ℝ => min ((h : ℝ) / max p1 p2) (max u 0 / (p1 * p2))) :=
    continuous_const.min ((continuous_id.max continuous_const).div_const _)
  have c2 : Continuous (fun u : ℝ =>
      min ((h : ℝ) / max p1 p2) (max (u - (h : ℝ) * max p1 p2) 0 / (p1 * p2))) :=
    continuous_const.min (((continuous_id.sub continuous_const).max continuous_const).div_const _)
  exact c1.sub c2

/-- Strip area bound: for `p1 > 0`, `p2 > 0`, and `W ≥ 0`,
`Ar h p1 p2 u - Ar h p1 p2 (u - W) ≤ W * h / max p1 p2`. -/
theorem Ar_sub_le_strip {h : ℕ} {p1 p2 W : ℝ} (hp1 : 0 < p1) (hp2 : 0 < p2) (hW : 0 ≤ W)
    (u : ℝ) :
    Ar h p1 p2 u - Ar h p1 p2 (u - W) ≤ W * ((h : ℝ) / max p1 p2) := by
  have hint : IntervalIntegrable (chordLen h p1 p2) volume (u - W) u :=
    (continuous_chordLen h p1 p2).intervalIntegrable (u - W) u
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => hasDerivAt_Ar hp1 hp2 y) hint
  rw [← hftc]
  have hle : ∫ y in (u - W)..u, chordLen h p1 p2 y ≤
      ∫ _ in (u - W)..u, ((h : ℝ) / max p1 p2) :=
    intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
      (fun y _ => chordLen_le hp1 hp2 y)
  simp only [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at hle
  exact hle

/-! ### Elementary 1D Trapezoid Inequalities -/

/-- Exact unit-interval trapezoid error for a linear ramp `r(x) = max (α - β x) 0` (`β > 0`):
`0 ≤ (r(s) + r(s+1))/2 - ∫_s^{s+1} r(x) dx ≤ if s < α/β < s+1 then β/8 else 0`. -/
lemma ramp_unit_trap {α β : ℝ} (hβ : 0 < β) (s : ℕ) :
    let r : ℝ → ℝ := fun x => max (α - β * x) 0
    0 ≤ (r (s : ℝ) + r ((s + 1 : ℕ) : ℝ)) / 2 - ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), r x ∧
    (r (s : ℝ) + r ((s + 1 : ℕ) : ℝ)) / 2 - ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), r x ≤
      if (s : ℝ) < α / β ∧ α / β < (s : ℝ) + 1 then β / 8 else 0 := by
  intro r
  have hint := integral_max_linear (a := (s : ℝ)) (b := ((s + 1 : ℕ) : ℝ)) (α := α) hβ
  change 0 ≤ (max (α - β * (s : ℝ)) 0 + max (α - β * ((s + 1 : ℕ) : ℝ)) 0) / 2 -
      ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), max (α - β * x) 0 ∧ _
  rw [hint]
  set u0 : ℝ := α - β * (s : ℝ)
  have hu1 : α - β * ((s + 1 : ℕ) : ℝ) = u0 - β := by push_cast; ring
  rw [hu1]
  have hiff : ((s : ℝ) < α / β ∧ α / β < (s : ℝ) + 1) ↔ (0 < u0 ∧ u0 < β) := by
    rw [lt_div_iff₀ hβ, div_lt_iff₀ hβ]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hgoal_eq : (r (s : ℝ) + r ((s + 1 : ℕ) : ℝ)) / 2 - (quadRamp u0 - quadRamp (u0 - β)) / β =
      (max u0 0 + max (u0 - β) 0) / 2 - (quadRamp u0 - quadRamp (u0 - β)) / β := by
    dsimp [r]; rw [hu1]
  rw [hgoal_eq]
  simp only [hiff]
  rcases le_total u0 0 with h0 | h0
  · -- u0 ≤ 0: both terms 0
    have hnot : ¬(0 < u0 ∧ u0 < β) := by rintro ⟨h1', _⟩; linarith
    rw [ite_eq_right hnot, max_eq_right h0, max_eq_right (by linarith : u0 - β ≤ 0)]
    simp [quadRamp, max_eq_right h0, max_eq_right (by linarith : u0 - β ≤ 0)]
  · rcases le_total β u0 with h1 | h1
    · -- β ≤ u0: affine on whole interval, error = 0
      have hnot : ¬(0 < u0 ∧ u0 < β) := by rintro ⟨_, h2'⟩; linarith
      rw [ite_eq_right hnot, max_eq_left h0, max_eq_left (by linarith : 0 ≤ u0 - β)]
      simp only [quadRamp, max_eq_left h0, max_eq_left (by linarith : 0 ≤ u0 - β)]
      have hzero : (u0 + (u0 - β)) / 2 - (u0 ^ 2 / 2 - (u0 - β) ^ 2 / 2) / β = 0 := by
        field_simp [hβ.ne']; ring
      rw [hzero]; exact ⟨le_rfl, le_rfl⟩
    · -- 0 ≤ u0 ≤ β
      rw [max_eq_left h0, max_eq_right (by linarith : u0 - β ≤ 0)]
      simp only [quadRamp, max_eq_left h0, max_eq_right (by linarith : u0 - β ≤ 0),
        sq, mul_zero, zero_div, sub_zero, add_zero]
      have hdiff : u0 / 2 - (u0 * u0 / 2) / β = u0 * (β - u0) / (2 * β) := by
        field_simp [hβ.ne']
      rw [hdiff]
      have hnn : 0 ≤ u0 * (β - u0) / (2 * β) :=
        div_nonneg (mul_nonneg h0 (by linarith)) (by positivity)
      refine ⟨hnn, ?_⟩
      split_ifs with hstr
      · rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 8)]
        nlinarith [sq_nonneg (2 * u0 - β)]
      · -- u0 = 0 or u0 = β, so u0 * (β - u0) = 0
        have hor : u0 = 0 ∨ u0 = β := by
          by_contra hne; push Not at hne
          exact hstr ⟨lt_of_le_of_ne h0 (Ne.symm hne.1), lt_of_le_of_ne h1 hne.2⟩
        rcases hor with heq | heq <;> rw [heq] <;> simp

/-- For `h : ℕ` and `α, β : ℝ` with `β > 0`, the linear ramp `r(x) = max (α - β x) 0`
on `[0, h]` satisfies
`0 ≤ trapSum h r - ∫_0^h r(x) dx ≤ β / 8`. -/
theorem ramp_trap_bounds (h : ℕ) {α β : ℝ} (hβ : 0 < β) :
    let r : ℝ → ℝ := fun x => max (α - β * x) 0
    0 ≤ trapSum h r - ∫ x in (0 : ℝ)..(h : ℝ), r x ∧
    trapSum h r - ∫ x in (0 : ℝ)..(h : ℝ), r x ≤ β / 8 := by
  intro r
  have hcont : Continuous r :=
    (continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const
  have hsplit : ∫ x in (0 : ℝ)..(h : ℝ), r x =
      ∑ s ∈ Finset.range h, ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), r x := by
    induction h with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 m) (hcont.intervalIntegrable m (m + 1 : ℕ))).symm
  rw [hsplit, show trapSum h r = ∑ s ∈ Finset.range h,
      (r (s : ℝ) + r ((s + 1 : ℕ) : ℝ)) / 2 from rfl, ← Finset.sum_sub_distrib]
  constructor
  · exact Finset.sum_nonneg (fun s _ => (ramp_unit_trap hβ s).1)
  · calc ∑ s ∈ Finset.range h,
          ((r (s : ℝ) + r ((s + 1 : ℕ) : ℝ)) / 2 - ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), r x)
        ≤ ∑ s ∈ Finset.range h,
            (if (s : ℝ) < α / β ∧ α / β < (s : ℝ) + 1 then β / 8 else 0) :=
          Finset.sum_le_sum (fun s _ => (ramp_unit_trap hβ s).2)
      _ ≤ β / 8 := by
          classical
          let S := (Finset.range h).filter (fun s : ℕ => (s : ℝ) < α / β ∧ α / β < (s : ℝ) + 1)
          rw [← Finset.sum_filter]
          have hcard : S.card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [S, Finset.mem_filter] at ha hb
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hlt
            · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
              linarith
            · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hlt
              linarith
          rw [Finset.sum_const, nsmul_eq_mul]
          have hcardr : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
          nlinarith

/-- Trapezoid lower bound for `f(x) = lam1 h p_i (c - p_m * x)` with `p_m > 0` and `p_i > 0`:
`trapSum h f ≥ ∫_0^h f - p_m / (8 * p_i)`. -/
theorem lam_trap_bound (h : ℕ) {p_m p_i : ℝ} (hpm : 0 < p_m) (hpi : 0 < p_i) (c : ℝ) :
    (∫ x in (0 : ℝ)..(h : ℝ), lam1 h p_i (c - p_m * x)) - p_m / (8 * p_i) ≤
      trapSum h (fun x => lam1 h p_i (c - p_m * x)) := by
  let r1 : ℝ → ℝ := fun x => max (c - p_m * x) 0
  let r2 : ℝ → ℝ := fun x => max ((c - (h : ℝ) * p_i) - p_m * x) 0
  have hf : (fun x => lam1 h p_i (c - p_m * x)) = fun x => (r1 x - r2 x) / p_i := by
    funext x
    rw [lam1_eq_diff hpi]
    dsimp [r1, r2]
    congr 2; congr 1; ring
  rw [hf]
  have hr1 := ramp_trap_bounds h (α := c) hpm
  have hr2 := ramp_trap_bounds h (α := c - (h : ℝ) * p_i) hpm
  have hc1 : Continuous r1 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const
  have hc2 : Continuous r2 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).max continuous_const
  have hint : ∫ x in (0 : ℝ)..(h : ℝ), (r1 x - r2 x) / p_i =
      ((∫ x in (0 : ℝ)..(h : ℝ), r1 x) - ∫ x in (0 : ℝ)..(h : ℝ), r2 x) / p_i := by
    rw [intervalIntegral.integral_div,
        intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have htrap : trapSum h (fun x => (r1 x - r2 x) / p_i) =
      (trapSum h r1 - trapSum h r2) / p_i := by
    unfold trapSum
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _; ring
  rw [hint, htrap]
  have hnum : (∫ x in (0 : ℝ)..(h : ℝ), r1 x) - (∫ x in (0 : ℝ)..(h : ℝ), r2 x) - p_m / 8 ≤
      trapSum h r1 - trapSum h r2 := by linarith [hr1.1, hr2.2]
  have hdiv := div_le_div_of_nonneg_right hnum hpi.le
  convert hdiv using 1
  field_simp

/-- 1-step IBP trapezoid identity for any `C^1` function `g` with continuous derivative `g'`:
`(g(s) + g(s+1))/2 - ∫_s^{s+1} g = ∫_0^{1/2} t * (g'(s + 1/2 + t) - g'(s + 1/2 - t)) dt`. -/
private lemma c1_unit_trap_eq {g g' : ℝ → ℝ} (s : ℝ)
    (hderiv : ∀ x, HasDerivAt g (g' x) x) (hcont : Continuous g') :
    (g s + g (s + 1)) / 2 - ∫ x in s..(s + 1), g x =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t * (g' (s + 1 / 2 + t) - g' (s + 1 / 2 - t)) := by
  have hu : ∀ x ∈ Set.uIcc s (s + 1), HasDerivAt (fun y => y - s - 1 / 2) 1 x := by
    intro x _
    simpa using ((hasDerivAt_id x).sub_const s).sub_const (1 / 2 : ℝ)
  have hv : ∀ x ∈ Set.uIcc s (s + 1), HasDerivAt g (g' x) x := fun x _ => hderiv x
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    intervalIntegrable_const (hcont.intervalIntegrable s (s + 1))
  have hstep1 : (g s + g (s + 1)) / 2 - ∫ x in s..(s + 1), g x =
      ∫ x in s..(s + 1), (x - s - 1 / 2) * g' x := by
    have hsimp : (s + 1 - s - 1 / 2) * g (s + 1) - (s - s - 1 / 2) * g s =
        (g s + g (s + 1)) / 2 := by ring
    simp only [one_mul] at hibp
    linarith
  rw [hstep1]
  have hint_full : Continuous (fun x => (x - s - 1 / 2) * g' x) :=
    ((continuous_id.sub continuous_const).sub continuous_const).mul hcont
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_full.intervalIntegrable s (s + 1 / 2))
      (hint_full.intervalIntegrable (s + 1 / 2) (s + 1))]
  -- Right half: substitute x = s + 1/2 + t, t ∈ [0, 1/2]
  have hright : ∫ x in (s + 1 / 2)..(s + 1), (x - s - 1 / 2) * g' x =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t * g' (s + 1 / 2 + t) := by
    have hsub := intervalIntegral.integral_comp_add_left
      (f := fun x => (x - s - 1 / 2) * g' x) (s + 1 / 2) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    have e1 : s + 1 / 2 + 0 = s + 1 / 2 := by ring
    have e2 : s + 1 / 2 + 1 / 2 = s + 1 := by ring
    rw [e1, e2] at hsub
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro t _; ring
  -- Left half: substitute x = s + 1/2 - t, t ∈ [0, 1/2]
  have hleft : ∫ x in s..(s + 1 / 2), (x - s - 1 / 2) * g' x =
      ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (-t) * g' (s + 1 / 2 - t) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun x => (x - s - 1 / 2) * g' x) (s + 1 / 2) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    have e1 : s + 1 / 2 - 1 / 2 = s := by ring
    have e2 : s + 1 / 2 - 0 = s + 1 / 2 := by ring
    rw [e1, e2] at hsub
    rw [← hsub]
    apply intervalIntegral.integral_congr
    intro t _; ring
  rw [hleft, hright]
  have hcL : Continuous (fun t : ℝ => (-t) * g' (s + 1 / 2 - t)) :=
    continuous_neg.mul (hcont.comp (continuous_const.sub continuous_id))
  have hcR : Continuous (fun t : ℝ => t * g' (s + 1 / 2 + t)) :=
    continuous_id.mul (hcont.comp (continuous_const.add continuous_id))
  rw [← intervalIntegral.integral_add (hcL.intervalIntegrable _ _) (hcR.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro t _; ring

/-- Trapezoid lower bound for `g(x) = Ar h p_m p_i (c - p_o * x)` with `p_o > 0`, `p_m > 0`,
and `p_i > 0`: `trapSum h g ≥ ∫_0^h g - (h / 8) * (p_o / max p_m p_i)`. -/
theorem ar_trap_bound (h : ℕ) {p_o p_m p_i : ℝ} (hpo : 0 < p_o) (hpm : 0 < p_m) (hpi : 0 < p_i)
    (c : ℝ) :
    (∫ x in (0 : ℝ)..(h : ℝ), Ar h p_m p_i (c - p_o * x)) -
        ((h : ℝ) / 8) * (p_o / max p_m p_i) ≤
      trapSum h (fun x => Ar h p_m p_i (c - p_o * x)) := by
  let g : ℝ → ℝ := fun x => Ar h p_m p_i (c - p_o * x)
  let g' : ℝ → ℝ := fun x => -p_o * chordLen h p_m p_i (c - p_o * x)
  have hderiv : ∀ x, HasDerivAt g (g' x) x := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ => c - p_o * y) (-p_o) x := by
      have hm : HasDerivAt (fun y : ℝ => p_o * y) p_o x := by
        simpa using (hasDerivAt_id x).const_mul p_o
      have hs := (hasDerivAt_const x c).sub hm
      convert hs using 1; ring
    have hc := (hasDerivAt_Ar (h := h) hpm hpi (c - p_o * x)).comp x hlin
    exact hc.congr_deriv (by dsimp [g']; ring)
  have hcont' : Continuous g' :=
    continuous_const.mul ((continuous_chordLen h p_m p_i).comp
      (continuous_const.sub (continuous_const.mul continuous_id)))
  have hcont : Continuous g := continuous_iff_continuousAt.2 (fun x => (hderiv x).continuousAt)
  have hunit : ∀ s : ℕ,
      -(p_o / 8) * (chordDown h p_m p_i (c - p_o * (s : ℝ)) -
          chordDown h p_m p_i (c - p_o * ((s + 1 : ℕ) : ℝ))) ≤
        (g (s : ℝ) + g ((s + 1 : ℕ) : ℝ)) / 2 - ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), g x := by
    intro s
    have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    rw [hcast, c1_unit_trap_eq (s : ℝ) hderiv hcont']
    set D : ℝ := chordDown h p_m p_i (c - p_o * (s : ℝ)) -
      chordDown h p_m p_i (c - p_o * ((s : ℝ) + 1))
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ),
        t * (-p_o * D) ≤ t * (g' ((s : ℝ) + 1 / 2 + t) - g' ((s : ℝ) + 1 / 2 - t)) := by
      intro t ht
      apply mul_le_mul_of_nonneg_left _ ht.1
      set uPlus := c - p_o * ((s : ℝ) + 1 / 2 + t)
      set uMinus := c - p_o * ((s : ℝ) + 1 / 2 - t)
      have ht1 : 0 ≤ t := ht.1
      have ht2 : t ≤ 1 / 2 := ht.2
      have hu_le : uPlus ≤ uMinus := by dsimp [uPlus, uMinus]; nlinarith
      have hu_lo : c - p_o * ((s : ℝ) + 1) ≤ uPlus := by dsimp [uPlus]; nlinarith
      have hu_hi : uMinus ≤ c - p_o * (s : ℝ) := by dsimp [uMinus]; nlinarith
      have hup_le : chordUp h p_m p_i uPlus ≤ chordUp h p_m p_i uMinus :=
        chordUp_mono hpm hpi hu_le
      have hdown_le1 : chordDown h p_m p_i (c - p_o * ((s : ℝ) + 1)) ≤
          chordDown h p_m p_i uPlus := chordDown_mono hpm hpi hu_lo
      have hdown_le2 : chordDown h p_m p_i uMinus ≤
          chordDown h p_m p_i (c - p_o * (s : ℝ)) := chordDown_mono hpm hpi hu_hi
      dsimp [g', chordLen, D]
      nlinarith
    have hint1 : IntervalIntegrable (fun t : ℝ => t * (-p_o * D)) volume 0 (1 / 2 : ℝ) :=
      (continuous_id.mul continuous_const).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun t : ℝ => t * (g' ((s : ℝ) + 1 / 2 + t) - g' ((s : ℝ) + 1 / 2 - t)))
        volume 0 (1 / 2 : ℝ) :=
      (continuous_id.mul ((hcont'.comp (continuous_const.add continuous_id)).sub
        (hcont'.comp (continuous_const.sub continuous_id)))).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2) hint1 hint2 hpt
    have hval : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t * (-p_o * D) = -(p_o / 8) * D := by
      rw [intervalIntegral.integral_mul_const]
      have hid : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), t = 1 / 8 := by
        rw [integral_id]; norm_num
      rw [hid]; ring
    linarith
  have hsplit_aux : ∀ k : ℕ, ∫ x in (0 : ℝ)..(k : ℝ), g x =
      ∑ s ∈ Finset.range k, ∫ x in (s : ℝ)..((s + 1 : ℕ) : ℝ), g x := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 m) (hcont.intervalIntegrable m (m + 1 : ℕ))).symm
  have hsplit := hsplit_aux h
  have hsum_le : ∑ s ∈ Finset.range h,
      (-(p_o / 8) * (chordDown h p_m p_i (c - p_o * (s : ℝ)) -
          chordDown h p_m p_i (c - p_o * ((s + 1 : ℕ) : ℝ)))) ≤
      trapSum h g - ∫ x in (0 : ℝ)..(h : ℝ), g x := by
    rw [hsplit, show trapSum h g = ∑ s ∈ Finset.range h,
        (g (s : ℝ) + g ((s + 1 : ℕ) : ℝ)) / 2 from rfl, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun s _ => hunit s)
  have htele_aux : ∀ k : ℕ, ∑ s ∈ Finset.range k,
      (chordDown h p_m p_i (c - p_o * (s : ℝ)) -
          chordDown h p_m p_i (c - p_o * ((s + 1 : ℕ) : ℝ))) =
      chordDown h p_m p_i c - chordDown h p_m p_i (c - p_o * (k : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]; ring
  have htele := htele_aux h
  rw [← Finset.mul_sum, htele] at hsum_le
  have hb1 := (chordDown_bounds (h := h) hpm hpi c).2
  have hb2 := (chordDown_bounds (h := h) hpm hpi (c - p_o * (h : ℝ))).1
  have hdiff_le : chordDown h p_m p_i c - chordDown h p_m p_i (c - p_o * (h : ℝ)) ≤
      (h : ℝ) / max p_m p_i := by linarith
  have hbound : -((h : ℝ) / 8) * (p_o / max p_m p_i) ≤
      -(p_o / 8) * (chordDown h p_m p_i c - chordDown h p_m p_i (c - p_o * (h : ℝ))) := by
    rw [show -((h : ℝ) / 8) * (p_o / max p_m p_i) = -(p_o / 8) * ((h : ℝ) / max p_m p_i) by ring]
    nlinarith
  have hsum_le' : -(p_o / 8) * (chordDown h p_m p_i c - chordDown h p_m p_i (c - p_o * (h : ℝ))) ≤
      trapSum h (fun x => Ar h p_m p_i (c - p_o * x)) -
        ∫ x in (0 : ℝ)..(h : ℝ), Ar h p_m p_i (c - p_o * x) := hsum_le
  linarith

/-! ### 3D Box Volume and Lemma G -/

/-- Total 3D iterated integral `vol3Box h p c = ∫_0^h Ar h (p 1) (p 2) (c - p 0 * x) dx`. Under
the positive-weight hypotheses `∀ j, 0 < p j`, it equals the 3D Lebesgue volume of
`{x ∈ (0, h)³ | ∑ j, p j * x j < c}` (`vol3Box_eq_measure`) and is invariant under coordinate
permutations (`vol3Box_perm`). -/
noncomputable def vol3Box (h : ℕ) (p : Fin 3 → ℝ) (c : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(h : ℝ), Ar h (p 1) (p 2) (c - p 0 * x)

/-- Weighted 3D lattice-point count `S(p, c) = ∑_{a ∈ {0..h}³, p·a < c} ∏ w_h(a_j)`. -/
noncomputable def weightedCount3 (h : ℕ) (p : Fin 3 → ℝ) (c : ℝ) : ℝ :=
  ∑ a : Fin 3 → Fin (h + 1),
    if dot3 p (fun j => (a j : ℕ)) < c then
      wHalf h (a 0).1 * wHalf h (a 1).1 * wHalf h (a 2).1
    else 0

/-- Continuous lower missed region on facet `l : Fin 4`:
`{y ∈ (0, h)³ | t < ∑ j, dropCoord l v j * y j}`. -/
def LowerMissCont (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) : Set (Fin 3 → ℝ) :=
  {y | (∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)) ∧ t < ∑ j : Fin 3, dropCoord l v j * y j}

/-- Continuous upper missed region projected back to lower facet `l : Fin 4`:
`{y ∈ (0, h)³ | (h - max y) * W + ∑ j, dropCoord l v j * y j < t - W}`. -/
def UpperMissCont (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) : Set (Fin 3 → ℝ) :=
  {y | (∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)) ∧
       ((h : ℝ) - max (y 0) (max (y 1) (y 2))) * (∑ i : Fin 4, v i) +
         ∑ j : Fin 3, dropCoord l v j * y j < t - ∑ i : Fin 4, v i}

/-- Continuous cut region on lower facet `l : Fin 4`. -/
def CutCont (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) : Set (Fin 3 → ℝ) :=
  {y | (∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)) ∧
       ∑ j : Fin 3, dropCoord l v j * y j < t ∧
       t - ∑ i : Fin 4, v i <
         ((h : ℝ) - max (y 0) (max (y 1) (y 2))) * (∑ i : Fin 4, v i) +
           ∑ j : Fin 3, dropCoord l v j * y j}

/-- Step 1 (inner coordinate): for `p_i > 0`, exact lower bound
`∑_{a=0}^h w_h(a) 1[p_i a < c'] ≥ lam1 h p_i c'`. -/
lemma lemmaG_step1 (h : ℕ) {p_i : ℝ} (hpi : 0 < p_i) (c' : ℝ) :
    lam1 h p_i c' ≤
      ∑ a ∈ Finset.range (h + 1), if p_i * (a : ℝ) < c' then wHalf h a else 0 := by
  have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  have hw_nn : ∀ a : ℕ, 0 ≤ wHalf h a := fun a => by unfold wHalf; split_ifs <;> norm_num
  rcases le_total c' 0 with hc0 | hc0
  · have hlam : lam1 h p_i c' = 0 := by
      unfold lam1; rw [max_eq_right hc0, zero_div, min_eq_right hh]
    rw [hlam]
    exact Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact hw_nn a; exact le_rfl])
  · rcases lt_or_ge ((h : ℝ) * p_i) c' with hbig | hmid
    · -- All h + 1 terms qualify: sum is h + 1/2 ≥ h ≥ lam1
      have hlam : lam1 h p_i c' ≤ (h : ℝ) := min_le_left _ _
      have hall : ∀ a ∈ Finset.range (h + 1), p_i * (a : ℝ) < c' := by
        intro a ha
        have ha_le : (a : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
        nlinarith
      have hsum : ∑ a ∈ Finset.range (h + 1), (if p_i * (a : ℝ) < c' then wHalf h a else 0) =
          (h : ℝ) + 1 / 2 := by
        rw [Finset.sum_congr rfl (fun a ha => ite_eq_left (hall a ha)), Finset.sum_range_succ]
        have hprev : ∑ a ∈ Finset.range h, wHalf h a = (h : ℝ) := by
          have : ∀ a ∈ Finset.range h, wHalf h a = 1 := fun a ha => by
            have : a ≠ h := by have := Finset.mem_range.1 ha; omega
            simp [wHalf, this]
          rw [Finset.sum_congr rfl this]; simp
        rw [hprev]; simp [wHalf]
      linarith
    · -- 0 ≤ c' ≤ h * p_i: let k = ⌈c'/p_i⌉ ≤ h; every a ∈ {0..k-1} qualifies with weight 1
      by_cases h0 : c' = 0
      · subst h0
        have hlam : lam1 h p_i 0 = 0 := by unfold lam1; simp [hh]
        rw [hlam]
        exact Finset.sum_nonneg (fun a _ => by split_ifs <;> [exact hw_nn a; exact le_rfl])
      · have hcpos : 0 < c' := lt_of_le_of_ne hc0 (Ne.symm h0)
        set k : ℕ := Nat.ceil (c' / p_i)
        have hk_le : k ≤ h := Nat.ceil_le.2 ((div_le_iff₀ hpi).2 (by linarith))
        have hsub : Finset.range k ⊆ Finset.range (h + 1) :=
          Finset.range_mono (hk_le.trans (Nat.le_succ h))
        have hqual : ∀ a ∈ Finset.range k, p_i * (a : ℝ) < c' := by
          intro a ha
          have hak : a < k := Finset.mem_range.1 ha
          have hlt : (a : ℝ) < c' / p_i := by
            by_contra hge; push Not at hge
            have hle_k : ⌈c' / p_i⌉₊ ≤ a := Nat.ceil_le.2 hge
            change a < ⌈c' / p_i⌉₊ at hak
            omega
          have := (lt_div_iff₀ hpi).1 hlt; linarith
        have hnonneg : ∀ a ∈ Finset.range (h + 1),
            0 ≤ (if p_i * (a : ℝ) < c' then wHalf h a else 0) :=
          fun a _ => by split_ifs <;> [exact hw_nn a; exact le_rfl]
        have hle_sum : (k : ℝ) ≤
            ∑ a ∈ Finset.range (h + 1), if p_i * (a : ℝ) < c' then wHalf h a else 0 := by
          calc (k : ℝ)
              = ∑ _a ∈ Finset.range k, (1 : ℝ) := by simp
            _ = ∑ a ∈ Finset.range k, (if p_i * (a : ℝ) < c' then wHalf h a else 0) := by
                apply Finset.sum_congr rfl
                intro a ha
                have hah : a ≠ h := by have := Finset.mem_range.1 ha; omega
                rw [ite_eq_left (hqual a ha)]; simp [wHalf, hah]
            _ ≤ ∑ a ∈ Finset.range (h + 1), if p_i * (a : ℝ) < c' then wHalf h a else 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha _ => hnonneg a ha)
        have hlam_le : lam1 h p_i c' ≤ (k : ℝ) := by
          calc lam1 h p_i c' ≤ max c' 0 / p_i := min_le_right _ _
            _ = c' / p_i := by rw [max_eq_left hc0]
            _ ≤ (k : ℝ) := Nat.le_ceil _
        exact hlam_le.trans hle_sum

/-- **Lemma G (`lemmaG_ordered`):** For positive weights `(p_o, p_m, p_i)` (outer, middle,
inner), integer `h ≥ 0`, and real `c`:
`S((p_o, p_m, p_i), c) ≥ vol3Box h ![p_o, p_m, p_i] c + Ar h p_m p_i c / 2 + Ar h p_o p_i c / 2 - E`,
where `E = (h/8) p_o / max(p_m, p_i) + p_o / (16 p_i) + ((2h + 1) / 16) p_m / p_i`. -/
theorem lemmaG_ordered (h : ℕ) {p_o p_m p_i : ℝ} (hpo : 0 < p_o) (hpm : 0 < p_m) (hpi : 0 < p_i)
    (c : ℝ) :
    vol3Box h ![p_o, p_m, p_i] c + Ar h p_m p_i c / 2 + Ar h p_o p_i c / 2 -
      (((h : ℝ) / 8) * (p_o / max p_m p_i) + p_o / (16 * p_i) +
        ((2 * (h : ℝ) + 1) / 16) * (p_m / p_i)) ≤
      weightedCount3 h ![p_o, p_m, p_i] c := by
  -- Rewrite weightedCount3 as a nested sum over (a_o, a_m, a_i) ∈ range (h + 1)
  have hS3 : weightedCount3 h ![p_o, p_m, p_i] c =
      ∑ ao ∈ Finset.range (h + 1), wHalf h ao *
        (∑ am ∈ Finset.range (h + 1), wHalf h am *
          (∑ ai ∈ Finset.range (h + 1),
            if p_i * (ai : ℝ) < c - p_o * (ao : ℝ) - p_m * (am : ℝ) then wHalf h ai else 0)) := by
    -- Biject Fin 3 → Fin (h + 1) with range (h + 1) × range (h + 1) × range (h + 1)
    unfold weightedCount3
    let e : (Fin 3 → Fin (h + 1)) ≃ Fin (h + 1) × Fin (h + 1) × Fin (h + 1) :=
      { toFun := fun a => (a 0, a 1, a 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun a => by funext j; fin_cases j <;> rfl
        right_inv := fun t => by rfl }
    rw [Fintype.sum_equiv e _
      (fun t => if p_o * (t.1.1 : ℝ) + p_m * (t.2.1.1 : ℝ) + p_i * (t.2.2.1 : ℝ) < c
        then wHalf h t.1.1 * wHalf h t.2.1.1 * wHalf h t.2.2.1 else 0)
      (fun a => by
        have hd : dot3 ![p_o, p_m, p_i] (fun j => (a j : ℕ)) =
            p_o * ((a 0).1 : ℝ) + p_m * ((a 1).1 : ℝ) + p_i * ((a 2).1 : ℝ) := by
          unfold dot3; rw [Fin.sum_univ_three]; simp
        rw [hd]; rfl)]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_eq_sum_range (fun ao => ∑ y : Fin (h + 1), ∑ z : Fin (h + 1),
      if p_o * (ao : ℝ) + p_m * (y.1 : ℝ) + p_i * (z.1 : ℝ) < c
      then wHalf h ao * wHalf h y.1 * wHalf h z.1 else 0)]
    apply Finset.sum_congr rfl; intro ao _
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun am => ∑ z : Fin (h + 1),
      if p_o * (ao : ℝ) + p_m * (am : ℝ) + p_i * (z.1 : ℝ) < c
      then wHalf h ao * wHalf h am * wHalf h z.1 else 0)]
    apply Finset.sum_congr rfl; intro am _
    rw [Finset.mul_sum, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun ai =>
      if p_o * (ao : ℝ) + p_m * (am : ℝ) + p_i * (ai : ℝ) < c
      then wHalf h ao * wHalf h am * wHalf h ai else 0)]
    apply Finset.sum_congr rfl; intro ai _
    have hiff : p_o * (ao : ℝ) + p_m * (am : ℝ) + p_i * (ai : ℝ) < c ↔
        p_i * (ai : ℝ) < c - p_o * (ao : ℝ) - p_m * (am : ℝ) := by
      constructor <;> intro h' <;> linarith
    simp only [hiff]
    split_ifs <;> ring
  rw [hS3]
  have hw_nn : ∀ s : ℕ, 0 ≤ wHalf h s := fun s => by unfold wHalf; split_ifs <;> norm_num
  -- Step 2: bound inner two sums by Ar h p_m p_i c'' + lam1 h p_i c'' / 2 - p_m / (8 * p_i)
  have hS2 : ∀ c'' : ℝ,
      Ar h p_m p_i c'' + lam1 h p_i c'' / 2 - p_m / (8 * p_i) ≤
        ∑ am ∈ Finset.range (h + 1), wHalf h am *
          (∑ ai ∈ Finset.range (h + 1),
            if p_i * (ai : ℝ) < c'' - p_m * (am : ℝ) then wHalf h ai else 0) := by
    intro c''
    calc Ar h p_m p_i c'' + lam1 h p_i c'' / 2 - p_m / (8 * p_i)
        ≤ trapSum h (fun x => lam1 h p_i (c'' - p_m * x)) + lam1 h p_i (c'' - p_m * 0) / 2 := by
          have := lam_trap_bound h hpm hpi c''
          simp only [mul_zero, sub_zero]
          unfold Ar; linarith
      _ = ∑ am ∈ Finset.range (h + 1), wHalf h am * lam1 h p_i (c'' - p_m * (am : ℝ)) :=
          (sum_wHalf_eq_trapSum h (fun x => lam1 h p_i (c'' - p_m * x))).symm
      _ ≤ _ := Finset.sum_le_sum (fun am _ =>
          mul_le_mul_of_nonneg_left (lemmaG_step1 h hpi _) (hw_nn am))
  -- Sum wHalf over range (h + 1) equals h + 1/2 = (2h + 1) / 2
  have hsum_w : ∑ ao ∈ Finset.range (h + 1), wHalf h ao = (2 * (h : ℝ) + 1) / 2 := by
    have := sum_wHalf_eq_trapSum h (fun _ => (1 : ℝ))
    simp only [mul_one, trapSum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at this
    linarith
  -- Step 3: apply hS2 inside the outer sum, then use ar_trap_bound and lam_trap_bound
  let Phi : ℝ → ℝ := fun x => Ar h p_m p_i (c - p_o * x) + lam1 h p_i (c - p_o * x) / 2
  have houter_le : ∑ ao ∈ Finset.range (h + 1), wHalf h ao * Phi (ao : ℝ) -
      ((2 * (h : ℝ) + 1) / 16) * (p_m / p_i) ≤
      ∑ ao ∈ Finset.range (h + 1), wHalf h ao *
        (∑ am ∈ Finset.range (h + 1), wHalf h am *
          (∑ ai ∈ Finset.range (h + 1),
            if p_i * (ai : ℝ) < c - p_o * (ao : ℝ) - p_m * (am : ℝ) then wHalf h ai else 0)) := by
    have hstep : ∑ ao ∈ Finset.range (h + 1), wHalf h ao * (Phi (ao : ℝ) - p_m / (8 * p_i)) ≤ _ :=
      Finset.sum_le_sum (fun ao _ => mul_le_mul_of_nonneg_left (hS2 (c - p_o * (ao : ℝ))) (hw_nn ao))
    have hsplit : ∑ ao ∈ Finset.range (h + 1), wHalf h ao * (Phi (ao : ℝ) - p_m / (8 * p_i)) =
        (∑ ao ∈ Finset.range (h + 1), wHalf h ao * Phi (ao : ℝ)) -
          (∑ ao ∈ Finset.range (h + 1), wHalf h ao) * (p_m / (8 * p_i)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [hsplit, hsum_w] at hstep
    have halg : (2 * (h : ℝ) + 1) / 2 * (p_m / (8 * p_i)) =
        ((2 * (h : ℝ) + 1) / 16) * (p_m / p_i) := by ring
    linarith
  have htrap_Phi : trapSum h Phi =
      trapSum h (fun x => Ar h p_m p_i (c - p_o * x)) +
      trapSum h (fun x => lam1 h p_i (c - p_o * x)) / 2 := by
    unfold trapSum
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _; dsimp [Phi]; ring
  have hPhi0 : Ar h p_m p_i c / 2 ≤ Phi 0 / 2 := by
    dsimp [Phi]
    simp only [mul_zero, sub_zero]
    have := lam1_nonneg (h := h) hpi c
    linarith
  have hvol_eq : vol3Box h ![p_o, p_m, p_i] c =
      ∫ x in (0 : ℝ)..(h : ℝ), Ar h p_m p_i (c - p_o * x) := by
    unfold vol3Box; simp
  have har_eq : Ar h p_o p_i c = ∫ x in (0 : ℝ)..(h : ℝ), lam1 h p_i (c - p_o * x) := rfl
  have hB1 := ar_trap_bound h hpo hpm hpi c
  have hB2 := lam_trap_bound h hpo hpi c
  have hsum_Phi := sum_wHalf_eq_trapSum h Phi
  rw [htrap_Phi] at hsum_Phi
  rw [hvol_eq, har_eq]
  have halg : p_o / (8 * p_i) / 2 = p_o / (16 * p_i) := by ring
  linarith

/-! ### 3D Lebesgue Volume Identification and Permutation Symmetry of `vol3Box` -/

private lemma integral_Ioc_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    ∫ x in Set.Ioc a b, f x = ∫ x in a..b, f x :=
  (intervalIntegral.integral_of_le hab).symm

/-- For `h : ℕ`, `p1, p2 > 0` and `c : ℝ`, `Ar h p1 p2 c` equals the iterated integral
of the indicator of `p1 * x1 + p2 * x2 < c` over `[0, h]²`. -/
lemma Ar_eq_double_integral {h : ℕ} {p1 p2 : ℝ} (_hp1 : 0 < p1) (hp2 : 0 < p2) (c : ℝ) :
    Ar h p1 p2 c =
      ∫ x1 in (0 : ℝ)..(h : ℝ), ∫ x2 in (0 : ℝ)..(h : ℝ),
        (if p1 * x1 + p2 * x2 < c then (1 : ℝ) else 0) := by
  unfold Ar
  apply intervalIntegral.integral_congr
  intro x1 _
  dsimp only
  rw [lam1_eq_intervalIntegral hp2]
  apply intervalIntegral.integral_congr
  intro x2 _
  dsimp only
  have hiff : p2 * x2 < c - p1 * x1 ↔ p1 * x1 + p2 * x2 < c := by
    constructor <;> intro h' <;> linarith
  simp [hiff]

/-- For positive weights `p` (`∀ j, 0 < p j`), `vol3Box h p c` equals the 3D Lebesgue volume of
`{x ∈ (0, h)³ | ∑ j, p j * x j < c}`. -/
theorem vol3Box_eq_measure {h : ℕ} {p : Fin 3 → ℝ} (hp : ∀ j, 0 < p j) (c : ℝ) :
    vol3Box h p c =
      (volume {x : Fin 3 → ℝ | (∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)) ∧
        ∑ j : Fin 3, p j * x j < c}).toReal := by
  have hh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  -- Define the measure-preserving equivalence (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ)
  let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e2 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  let e3 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × ℝ × ℝ :=
    e1.trans ((MeasurableEquiv.refl ℝ).prodCongr (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr e3)))
  have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have hmp3 : MeasurePreserving e3 volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod volume)) :=
    ((MeasurePreserving.id volume).prod (hmp2.trans ((MeasurePreserving.id volume).prod hmp3))).comp hmp1
  let S : Set (Fin 3 → ℝ) :=
    {x : Fin 3 → ℝ | (∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)) ∧ ∑ j : Fin 3, p j * x j < c}
  let T : Set (ℝ × ℝ × ℝ) :=
    {q | (0 < q.1 ∧ q.1 < (h : ℝ)) ∧ (0 < q.2.1 ∧ q.2.1 < (h : ℝ)) ∧
         (0 < q.2.2 ∧ q.2.2 < (h : ℝ)) ∧ p 0 * q.1 + p 1 * q.2.1 + p 2 * q.2.2 < c}
  have he_pre : e ⁻¹' T = S := by
    ext x
    have he_val : e x = (x 0, x 1, x 2) := rfl
    simp only [Set.mem_preimage, T, S, Set.mem_ofPred_eq, he_val, Fin.sum_univ_three]
    constructor
    · rintro ⟨h0, h1, h2, hdot⟩
      refine ⟨fun j => ?_, hdot⟩
      fin_cases j <;> assumption
    · rintro ⟨hall, hdot⟩
      exact ⟨hall 0, hall 1, hall 2, hdot⟩
  have hT_meas : MeasurableSet T := by
    have m1 : MeasurableSet {q : ℝ × ℝ × ℝ | 0 < q.1 ∧ q.1 < (h : ℝ)} :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    have m2 : MeasurableSet {q : ℝ × ℝ × ℝ | 0 < q.2.1 ∧ q.2.1 < (h : ℝ)} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_const)
    have m3 : MeasurableSet {q : ℝ × ℝ × ℝ | 0 < q.2.2 ∧ q.2.2 < (h : ℝ)} :=
      (measurableSet_lt measurable_const (measurable_snd.comp measurable_snd)).inter
        (measurableSet_lt (measurable_snd.comp measurable_snd) measurable_const)
    have m4 : MeasurableSet {q : ℝ × ℝ × ℝ | p 0 * q.1 + p 1 * q.2.1 + p 2 * q.2.2 < c} :=
      measurableSet_lt
        (((measurable_const.mul measurable_fst).add
          (measurable_const.mul (measurable_fst.comp measurable_snd))).add
          (measurable_const.mul (measurable_snd.comp measurable_snd)))
        measurable_const
    exact m1.inter (m2.inter (m3.inter m4))
  have hvol_eq : volume S = (volume.prod (volume.prod volume)) T := by
    rw [← he_pre]
    exact hmp.measure_preimage hT_meas.nullMeasurableSet
  rw [show {x : Fin 3 → ℝ | (∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)) ∧
        ∑ j : Fin 3, p j * x j < c} = S from rfl, hvol_eq]
  -- Evaluate (volume.prod (volume.prod volume)) T via Measure.prod_apply twice
  have hprod : (volume.prod (volume.prod volume)) T =
      ∫⁻ x0 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ,
        T.indicator (fun _ => (1 : ENNReal)) (x0, x1, x2) := by
    rw [Measure.prod_apply hT_meas]
    apply lintegral_congr
    intro x0
    have hslice : MeasurableSet (Prod.mk x0 ⁻¹' T) := hT_meas.preimage measurable_prodMk_left
    rw [Measure.prod_apply hslice]
    apply lintegral_congr
    intro x1
    have hslice2 : MeasurableSet (Prod.mk x1 ⁻¹' (Prod.mk x0 ⁻¹' T)) :=
      hslice.preimage measurable_prodMk_left
    rw [← lintegral_indicator_one hslice2]
    apply lintegral_congr
    intro x2
    by_cases hmem : (x0, x1, x2) ∈ T <;> simp [Set.indicator, hmem]
  -- Compute the inner two lintegrals as ENNReal.ofReal of lam1 and Ar
  have hinner2 : ∀ x0 x1 : ℝ,
      (∫⁻ x2 : ℝ, T.indicator (fun _ => (1 : ENNReal)) (x0, x1, x2)) =
        if (0 < x0 ∧ x0 < (h : ℝ)) ∧ (0 < x1 ∧ x1 < (h : ℝ)) then
          ENNReal.ofReal (lam1 h (p 2) (c - p 0 * x0 - p 1 * x1))
        else 0 := by
    intro x0 x1
    split_ifs with hx01
    · have hI : (fun x2 : ℝ => T.indicator (fun _ => (1 : ENNReal)) (x0, x1, x2)) =
          Set.indicator (Set.Ioo (0 : ℝ) (h : ℝ))
            (fun x2 => ENNReal.ofReal (if p 2 * x2 < c - p 0 * x0 - p 1 * x1 then (1 : ℝ) else 0)) := by
        funext x2
        by_cases h2 : 0 < x2 ∧ x2 < (h : ℝ)
        · have hmem : (x0, x1, x2) ∈ T ↔ p 2 * x2 < c - p 0 * x0 - p 1 * x1 := by
            simp only [T, Set.mem_ofPred_eq, hx01.1, hx01.2, h2, true_and]
            constructor <;> intro h' <;> linarith
          by_cases hlt : p 2 * x2 < c - p 0 * x0 - p 1 * x1
          · simp [Set.indicator, h2, hmem.2 hlt, hlt]
          · simp [Set.indicator, h2, mt hmem.1 hlt, hlt]
        · have hnot : (x0, x1, x2) ∉ T := by simp [T, h2]
          simp [Set.indicator, h2, hnot]
      rw [hI, lintegral_indicator measurableSet_Ioo]
      have hIOO : volume.restrict (Set.Ioo (0 : ℝ) (h : ℝ)) =
          volume.restrict (Set.Ioc (0 : ℝ) (h : ℝ)) := Measure.restrict_congr_set Ioo_ae_eq_Ioc
      rw [hIOO]
      have hint_nn : IntegrableOn
          (fun x2 : ℝ => if p 2 * x2 < c - p 0 * x0 - p 1 * x1 then (1 : ℝ) else 0)
          (Set.Ioc (0 : ℝ) (h : ℝ)) volume := by
        have hm : Measurable (fun x2 : ℝ =>
            if p 2 * x2 < c - p 0 * x0 - p 1 * x1 then (1 : ℝ) else 0) :=
          Measurable.ite (measurableSet_lt (measurable_const.mul measurable_id) measurable_const)
            measurable_const measurable_const
        exact IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 1
          (ae_of_all _ fun x2 => by dsimp; split_ifs <;> norm_num)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_nn
          (ae_of_all _ fun x2 => by dsimp; split_ifs <;> norm_num)]
      rw [integral_Ioc_eq_intervalIntegral hh, ← lam1_eq_intervalIntegral (hp 2)]
    · have hzero : ∀ x2 : ℝ, T.indicator (fun _ => (1 : ENNReal)) (x0, x1, x2) = 0 := fun x2 => by
        have hnot : (x0, x1, x2) ∉ T := by
          intro hm; exact hx01 ⟨hm.1, hm.2.1⟩
        simp [Set.indicator, hnot]
      simp [hzero]
  have hinner1 : ∀ x0 : ℝ,
      (∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, T.indicator (fun _ => (1 : ENNReal)) (x0, x1, x2)) =
        if 0 < x0 ∧ x0 < (h : ℝ) then
          ENNReal.ofReal (Ar h (p 1) (p 2) (c - p 0 * x0))
        else 0 := by
    intro x0
    simp_rw [hinner2]
    split_ifs with hx0
    · have hI : (fun x1 : ℝ =>
          if (0 < x0 ∧ x0 < (h : ℝ)) ∧ (0 < x1 ∧ x1 < (h : ℝ)) then
            ENNReal.ofReal (lam1 h (p 2) (c - p 0 * x0 - p 1 * x1))
          else 0) =
          Set.indicator (Set.Ioo (0 : ℝ) (h : ℝ))
            (fun x1 => ENNReal.ofReal (lam1 h (p 2) (c - p 0 * x0 - p 1 * x1))) := by
        funext x1
        by_cases hx1 : 0 < x1 ∧ x1 < (h : ℝ) <;> simp [Set.indicator, hx0, hx1]
      rw [hI, lintegral_indicator measurableSet_Ioo,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hcont : Continuous (fun x1 : ℝ => lam1 h (p 2) (c - p 0 * x0 - p 1 * x1)) :=
        (continuous_lam1 h (p 2)).comp (continuous_const.sub (continuous_const.mul continuous_id))
      have hint := (hcont.intervalIntegrable (μ := volume) 0 (h : ℝ)).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_of_all _ fun x1 => lam1_nonneg (hp 2) _)]
      rw [integral_Ioc_eq_intervalIntegral hh]
      rfl
    · simp [hx0]
  rw [hprod]
  simp_rw [hinner1]
  have hI0 : (fun x0 : ℝ =>
      if 0 < x0 ∧ x0 < (h : ℝ) then ENNReal.ofReal (Ar h (p 1) (p 2) (c - p 0 * x0)) else 0) =
      Set.indicator (Set.Ioo (0 : ℝ) (h : ℝ))
        (fun x0 => ENNReal.ofReal (Ar h (p 1) (p 2) (c - p 0 * x0))) := by
    funext x0
    by_cases hx0 : 0 < x0 ∧ x0 < (h : ℝ) <;> simp [Set.indicator, hx0]
  rw [hI0, lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hcontAr : Continuous (fun x0 : ℝ => Ar h (p 1) (p 2) (c - p 0 * x0)) := by
    have h1 : Continuous (Ar h (p 1) (p 2)) :=
      continuous_iff_continuousAt.2 (fun u => (hasDerivAt_Ar (hp 1) (hp 2) u).continuousAt)
    exact h1.comp (continuous_const.sub (continuous_const.mul continuous_id))
  have hintAr : IntegrableOn (fun x0 : ℝ => Ar h (p 1) (p 2) (c - p 0 * x0))
      (Set.Ioc (0 : ℝ) (h : ℝ)) volume := by
    have hi : IntervalIntegrable (fun x0 : ℝ => Ar h (p 1) (p 2) (c - p 0 * x0)) volume 0 (h : ℝ) :=
      hcontAr.intervalIntegrable 0 (h : ℝ)
    simpa [Set.uIoc_of_le hh] using hi.1
  have hAr_nn : ∀ u : ℝ, 0 ≤ Ar h (p 1) (p 2) u := fun u =>
    intervalIntegral.integral_nonneg hh (fun x _ => lam1_nonneg (hp 2) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hintAr (ae_of_all _ fun x0 => hAr_nn _)]
  rw [integral_Ioc_eq_intervalIntegral hh]
  have hvol_nn : 0 ≤ vol3Box h p c :=
    intervalIntegral.integral_nonneg hh (fun x _ => hAr_nn _)
  exact (ENNReal.toReal_ofReal hvol_nn).symm

/-- For positive weights `p` (`∀ j, 0 < p j`), `vol3Box h p c` is invariant under any permutation
`σ : Equiv.Perm (Fin 3)` of `p`. -/
theorem vol3Box_perm {h : ℕ} {p : Fin 3 → ℝ} (hp : ∀ j, 0 < p j)
    (σ : Equiv.Perm (Fin 3)) (c : ℝ) :
    vol3Box h (p ∘ σ) c = vol3Box h p c := by
  rw [vol3Box_eq_measure (p := p ∘ σ) (fun j => hp (σ j)), vol3Box_eq_measure hp]
  congr 1
  let e : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ
  let S : Set (Fin 3 → ℝ) :=
    {x | (∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)) ∧ ∑ j : Fin 3, p j * x j < c}
  let S' : Set (Fin 3 → ℝ) :=
    {x | (∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)) ∧ ∑ j : Fin 3, (p ∘ σ) j * x j < c}
  have hS_meas : MeasurableSet S := by
    have m1 : MeasurableSet {x : Fin 3 → ℝ | ∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)} := by
      have : {x : Fin 3 → ℝ | ∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)} =
          Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) (h : ℝ)) := by ext x; simp
      rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
    have m2 : MeasurableSet {x : Fin 3 → ℝ | ∑ j : Fin 3, p j * x j < c} :=
      measurableSet_lt (Finset.measurable_sum _ (fun j _ =>
        measurable_const.mul (measurable_pi_apply j))) measurable_const
    exact m1.inter m2
  have hpre : e ⁻¹' S = S' := by
    ext x
    simp only [Set.mem_preimage, S, S', Set.mem_ofPred_eq, e, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, cast_eq]
    have hsum : ∑ j : Fin 3, (p ∘ σ) j * x j = ∑ i : Fin 3, p i * x (σ.symm i) := by
      have hc := Equiv.sum_comp σ (fun i => p i * x (σ.symm i))
      simpa [Function.comp] using hc
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun j => by simpa using h1 (σ j), hsum.trans_lt h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i => h1 (σ.symm i), hsum.symm.trans_lt h2⟩
  rw [show {x : Fin 3 → ℝ | (∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)) ∧
        ∑ j : Fin 3, (p ∘ σ) j * x j < c} = S' from rfl,
      show {x : Fin 3 → ℝ | (∀ j : Fin 3, 0 < x j ∧ x j < (h : ℝ)) ∧
        ∑ j : Fin 3, p j * x j < c} = S from rfl, ← hpre]
  exact hmp.measure_preimage hS_meas.nullMeasurableSet

/-! ### Covering Step of Theorem D (`#A ≥ vol(U')` and `#A' ≥ vol(L')`) -/

/-- For every `h : ℕ`, `v > 0`, and `t : ℝ`:
`∑ l, vol3Box h (dropCoord l v) (h*(W - v_l) - t) ≤ #missedLower (h + 1) v t` and
`∑ l, vol3Box h (dropCoord l v) (t - W - h*v_l) ≤ #missedUpper (h + 1) v t`. -/
theorem theoremD_counting_step (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ) :
    let W := ∑ i : Fin 4, v i
    (∑ l : Fin 4, vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) ≤
        ((missedLower (h + 1) v t).card : ℝ)) ∧
    (∑ l : Fin 4, vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l) ≤
        ((missedUpper (h + 1) v t).card : ℝ)) := by
  classical
  intro W
  -- Helper: measure of a single unit box ∏ j, Ioc (a_j) (a_j + 1) is 1
  have hunit_vol : ∀ (a : Fin 3 → ℝ),
      volume (Set.univ.pi (fun j : Fin 3 => Set.Ioc (a j) (a j + 1))) = 1 := by
    intro a
    rw [volume_pi_pi]
    simp [Real.volume_Ioc]
  -- Helper: measure of a single unit box ∏ j, Ico (a_j) (a_j + 1) is 1
  have hunit_vol_Ico : ∀ (a : Fin 3 → ℝ),
      volume (Set.univ.pi (fun j : Fin 3 => Set.Ico (a j) (a j + 1))) = 1 := by
    intro a
    rw [volume_pi_pi]
    simp [Real.volume_Ico]
  -- Helper: reflection y ↦ h - y preserves volume on (Fin 3 → ℝ)
  have hrefl_vol : ∀ (p : Fin 3 → ℝ) (c : ℝ),
      volume {y : Fin 3 → ℝ | (∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)) ∧
          c < ∑ j : Fin 3, p j * y j} =
      volume {a : Fin 3 → ℝ | (∀ j : Fin 3, 0 < a j ∧ a j < (h : ℝ)) ∧
          ∑ j : Fin 3, p j * a j < (h : ℝ) * (∑ j : Fin 3, p j) - c} := by
    intro p c
    let R : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun y j => (h : ℝ) - y j
    have hmp : MeasurePreserving R volume volume := by
      have h1 : MeasurePreserving (fun y : Fin 3 → ℝ => -y) volume volume :=
        Measure.measurePreserving_neg volume
      have h2 : MeasurePreserving (fun y : Fin 3 → ℝ => (fun _ : Fin 3 => (h : ℝ)) + y) volume volume :=
        measurePreserving_add_left volume (fun _ : Fin 3 => (h : ℝ))
      have hcomp := h2.comp h1
      convert hcomp using 1
      funext y j; simp [R, sub_eq_add_neg]
    let S2 : Set (Fin 3 → ℝ) :=
      {a | (∀ j : Fin 3, 0 < a j ∧ a j < (h : ℝ)) ∧
        ∑ j : Fin 3, p j * a j < (h : ℝ) * (∑ j : Fin 3, p j) - c}
    have hS2_meas : MeasurableSet S2 := by
      have m1 : MeasurableSet {a : Fin 3 → ℝ | ∀ j : Fin 3, 0 < a j ∧ a j < (h : ℝ)} := by
        have : {a : Fin 3 → ℝ | ∀ j : Fin 3, 0 < a j ∧ a j < (h : ℝ)} =
            Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) (h : ℝ)) := by ext x; simp
        rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
      have m2 : MeasurableSet {a : Fin 3 → ℝ |
          ∑ j : Fin 3, p j * a j < (h : ℝ) * (∑ j : Fin 3, p j) - c} :=
        measurableSet_lt (Finset.measurable_sum _ (fun j _ =>
          measurable_const.mul (measurable_pi_apply j))) measurable_const
      exact m1.inter m2
    have hpre : R ⁻¹' S2 = {y : Fin 3 → ℝ | (∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)) ∧
        c < ∑ j : Fin 3, p j * y j} := by
      ext y
      simp only [Set.mem_preimage, S2, Set.mem_ofPred_eq, R]
      have hsum : ∑ j : Fin 3, p j * ((h : ℝ) - y j) =
          (h : ℝ) * (∑ j : Fin 3, p j) - ∑ j : Fin 3, p j * y j := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
      rw [hsum]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun j => ⟨by linarith [(h1 j).2], by linarith [(h1 j).1]⟩, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun j => ⟨by linarith [(h1 j).2], by linarith [(h1 j).1]⟩, by linarith⟩
    rw [← hpre]
    exact hmp.measure_preimage hS2_meas.nullMeasurableSet
  constructor
  · -- Part 1: ∑ l, vol3Box h (dropCoord l v) (h*(W - v_l) - t) ≤ #missedLower (h + 1) v t
    let Astar (l : Fin 4) : Finset (Fin 4 → Fin (h + 1)) :=
      (missedLower (h + 1) v t).filter (fun z => (z l).1 = 0 ∧ ∀ i : Fin 4, i ≠ l → 1 ≤ (z i).1)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4))) Astar := by
      intro l1 _ l2 _ hne
      change Disjoint (Astar l1) (Astar l2)
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Astar, Finset.mem_filter] at h1 h2
      have := h1.2.2 l2 hne.symm
      omega
    have hsub_all : (Finset.univ : Finset (Fin 4)).biUnion Astar ⊆ missedLower (h + 1) v t := by
      intro z hz
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Astar, Finset.mem_filter] at hz
      obtain ⟨l, hl, _⟩ := hz; exact hl
    have hper_l : ∀ l : Fin 4,
        vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) ≤ ((Astar l).card : ℝ) := by
      intro l
      rw [vol3Box_eq_measure (p := dropCoord l v) (fun j => hv (l.succAbove j))]
      have hW_eq : (h : ℝ) * (W - v l) - t =
          (h : ℝ) * (∑ j : Fin 3, dropCoord l v j) - t := by rw [sum_dropCoord]
      rw [hW_eq, ← hrefl_vol (dropCoord l v) t]
      let Rl : Set (Fin 3 → ℝ) :=
        {y | (∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)) ∧ t < ∑ j : Fin 3, dropCoord l v j * y j}
      have hcov : Rl ⊆ ⋃ z ∈ Astar l,
          Set.univ.pi (fun j : Fin 3 =>
            Set.Ioc (((dropCoord l z) j : ℕ) - 1 : ℝ) (((dropCoord l z) j : ℕ) : ℝ)) := by
        intro y hy
        -- Build z : Fin 4 → Fin (h + 1) with z_l = 0 and z_(l.succAbove j) = ⌈y j⌉
        have hceil : ∀ j : Fin 3, 1 ≤ Nat.ceil (y j) ∧ Nat.ceil (y j) ≤ h := fun j =>
          ⟨Nat.one_le_iff_ne_zero.2 (ne_of_gt (Nat.ceil_pos.2 (hy.1 j).1)),
           Nat.ceil_le.2 (hy.1 j).2.le⟩
        let yNat : Fin 3 → Fin (h + 1) := fun j => ⟨Nat.ceil (y j), by have := (hceil j).2; omega⟩
        let z : Fin 4 → Fin (h + 1) := l.insertNth ⟨0, by omega⟩ yNat
        have hz_mem : z ∈ Astar l := by
          simp only [Astar, missedLower, LowerBdry, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨⟨l, by simp [z]⟩, ?_⟩, by simp [z], ?_⟩
          · have hfun : (fun i => (z i : ℕ)) = l.insertNth 0 (fun j => Nat.ceil (y j)) := by
              funext i; refine Fin.succAboveCases l ?_ ?_ i <;> simp [z, yNat]
            rw [hfun, dot4_insertNth]
            simp only [Nat.cast_zero, mul_zero, add_zero]
            have hge : ∑ j : Fin 3, dropCoord l v j * y j ≤
                dot3 (dropCoord l v) (fun j => Nat.ceil (y j)) := by
              unfold dot3
              exact Finset.sum_le_sum (fun j _ =>
                mul_le_mul_of_nonneg_left (Nat.le_ceil (y j)) (hv (l.succAbove j)).le)
            linarith [hy.2]
          · intro i hil
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hil
            simp [z, yNat, (hceil j).1]
        refine Set.mem_biUnion hz_mem ?_
        intro j _
        dsimp only
        have hj_eq : ((dropCoord l z) j : ℕ) = Nat.ceil (y j) := by simp [dropCoord, z, yNat]
        rw [hj_eq]
        have hlt1 : ((Nat.ceil (y j) : ℝ) - 1) < y j := by
          have hc1 : 1 ≤ Nat.ceil (y j) := (hceil j).1
          by_contra hle; push Not at hle
          have hle' : y j ≤ ((Nat.ceil (y j) - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_sub hc1]; simpa using hle
          have := Nat.ceil_le.2 hle'
          omega
        exact ⟨hlt1, Nat.le_ceil (y j)⟩
      have hmeas_le : volume Rl ≤ ((Astar l).card : ENNReal) := by
        calc volume Rl
            ≤ volume (⋃ z ∈ Astar l, Set.univ.pi (fun j : Fin 3 =>
                Set.Ioc (((dropCoord l z) j : ℕ) - 1 : ℝ) (((dropCoord l z) j : ℕ) : ℝ))) :=
              measure_mono hcov
          _ ≤ ∑ z ∈ Astar l, volume (Set.univ.pi (fun j : Fin 3 =>
                Set.Ioc (((dropCoord l z) j : ℕ) - 1 : ℝ) (((dropCoord l z) j : ℕ) : ℝ))) :=
              measure_biUnion_finset_le _ _
          _ = ∑ _ ∈ Astar l, (1 : ENNReal) := by
              apply Finset.sum_congr rfl
              intro z _
              convert hunit_vol (fun j : Fin 3 => ((dropCoord l z) j : ℕ) - 1 : Fin 3 → ℝ) using 2
              ext y; simp
          _ = ((Astar l).card : ENNReal) := by simp
      have hfin : ((Astar l).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have htoReal := ENNReal.toReal_mono hfin hmeas_le
      simpa using htoReal
    calc ∑ l : Fin 4, vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t)
        ≤ ∑ l : Fin 4, ((Astar l).card : ℝ) := Finset.sum_le_sum (fun l _ => hper_l l)
      _ = (((Finset.univ : Finset (Fin 4)).biUnion Astar).card : ℝ) := by
          rw [Finset.card_biUnion hdisj]; push_cast; rfl
      _ ≤ ((missedLower (h + 1) v t).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_all
  · -- Part 2: ∑ l, vol3Box h (dropCoord l v) (t - W - h*v_l) ≤ #missedUpper (h + 1) v t
    let Bstar (l : Fin 4) : Finset (Fin 4 → Fin (h + 1)) :=
      (missedUpper (h + 1) v t).filter (fun z => (z l).1 = h ∧ ∀ i : Fin 4, i ≠ l → (z i).1 < h)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 4))) Bstar := by
      intro l1 _ l2 _ hne
      change Disjoint (Bstar l1) (Bstar l2)
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Bstar, Finset.mem_filter] at h1 h2
      have := h1.2.2 l2 hne.symm
      omega
    have hsub_all : (Finset.univ : Finset (Fin 4)).biUnion Bstar ⊆ missedUpper (h + 1) v t := by
      intro z hz
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Bstar, Finset.mem_filter] at hz
      obtain ⟨l, hl, _⟩ := hz; exact hl
    have hper_l : ∀ l : Fin 4,
        vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l) ≤ ((Bstar l).card : ℝ) := by
      intro l
      rw [vol3Box_eq_measure (p := dropCoord l v) (fun j => hv (l.succAbove j))]
      let Ql : Set (Fin 3 → ℝ) :=
        {y | (∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)) ∧
          ∑ j : Fin 3, dropCoord l v j * y j < t - W - (h : ℝ) * v l}
      have hcov : Ql ⊆ ⋃ z ∈ Bstar l,
          Set.univ.pi (fun j : Fin 3 =>
            Set.Ico (((dropCoord l z) j : ℕ) : ℝ) (((dropCoord l z) j : ℕ) + 1 : ℝ)) := by
        intro y hy
        have hfl : ∀ j : Fin 3, Nat.floor (y j) < h := fun j =>
          (Nat.floor_lt (hy.1 j).1.le).2 (hy.1 j).2
        let yNat : Fin 3 → Fin (h + 1) := fun j => ⟨Nat.floor (y j), by have := hfl j; omega⟩
        let z : Fin 4 → Fin (h + 1) := l.insertNth ⟨h, by omega⟩ yNat
        have hz_mem : z ∈ Bstar l := by
          simp only [Bstar, missedUpper, UpperBdry, Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.add_sub_cancel]
          refine ⟨⟨⟨l, by simp [z]⟩, ?_⟩, by simp [z], ?_⟩
          · have hfun : (fun i => (z i : ℕ)) = l.insertNth h (fun j => Nat.floor (y j)) := by
              funext i; refine Fin.succAboveCases l ?_ ?_ i <;> simp [z, yNat]
            rw [hfun, dot4_insertNth]
            have hle : dot3 (dropCoord l v) (fun j => Nat.floor (y j)) ≤
                ∑ j : Fin 3, dropCoord l v j * y j := by
              unfold dot3
              exact Finset.sum_le_sum (fun j _ =>
                mul_le_mul_of_nonneg_left (Nat.floor_le (hy.1 j).1.le) (hv (l.succAbove j)).le)
            linarith [hy.2]
          · intro i hil
            obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hil
            simp [z, yNat, hfl j]
        refine Set.mem_biUnion hz_mem ?_
        intro j _
        dsimp only
        have hj_eq : ((dropCoord l z) j : ℕ) = Nat.floor (y j) := by simp [dropCoord, z, yNat]
        rw [hj_eq]
        exact ⟨Nat.floor_le (hy.1 j).1.le, Nat.lt_floor_add_one (y j)⟩
      have hmeas_le : volume Ql ≤ ((Bstar l).card : ENNReal) := by
        calc volume Ql
            ≤ volume (⋃ z ∈ Bstar l, Set.univ.pi (fun j : Fin 3 =>
                Set.Ico (((dropCoord l z) j : ℕ) : ℝ) (((dropCoord l z) j : ℕ) + 1 : ℝ))) :=
              measure_mono hcov
          _ ≤ ∑ z ∈ Bstar l, volume (Set.univ.pi (fun j : Fin 3 =>
                Set.Ico (((dropCoord l z) j : ℕ) : ℝ) (((dropCoord l z) j : ℕ) + 1 : ℝ))) :=
              measure_biUnion_finset_le _ _
          _ = ∑ _ ∈ Bstar l, (1 : ENNReal) := by
              apply Finset.sum_congr rfl
              intro z _
              exact hunit_vol_Ico (fun j : Fin 3 => (((dropCoord l z) j : ℕ) : ℝ))
          _ = ((Bstar l).card : ENNReal) := by simp
      have hfin : ((Bstar l).card : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      have htoReal := ENNReal.toReal_mono hfin hmeas_le
      simpa using htoReal
    calc ∑ l : Fin 4, vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l)
        ≤ ∑ l : Fin 4, ((Bstar l).card : ℝ) := Finset.sum_le_sum (fun l _ => hper_l l)
      _ = (((Finset.univ : Finset (Fin 4)).biUnion Bstar).card : ℝ) := by
          rw [Finset.card_biUnion hdisj]; push_cast; rfl
      _ ≤ ((missedUpper (h + 1) v t).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub_all

/-! ### Proposition S (4D Weighted-Facet & Complement-Pair Bound) -/

/-- `weightedCount3` is invariant under permuting its 3 coordinates. -/
lemma weightedCount3_perm (h : ℕ) (p : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (c : ℝ) :
    weightedCount3 h (p ∘ σ) c = weightedCount3 h p c := by
  unfold weightedCount3
  let e : (Fin 3 → Fin (h + 1)) ≃ (Fin 3 → Fin (h + 1)) :=
    { toFun := fun a => a ∘ σ.symm
      invFun := fun a => a ∘ σ
      left_inv := fun a => by funext j; simp
      right_inv := fun a => by funext j; simp }
  apply Fintype.sum_equiv e
  intro a
  have hdot : dot3 (p ∘ σ) (fun j => (a j : ℕ)) = dot3 p (fun j => (e a j : ℕ)) := by
    unfold dot3
    have hsum := Equiv.sum_comp σ (fun i => p i * ((a (σ.symm i) : ℕ) : ℝ))
    simp only [Equiv.symm_apply_apply] at hsum
    exact hsum
  have hw : wHalf h (a 0).1 * wHalf h (a 1).1 * wHalf h (a 2).1 =
      wHalf h (e a 0).1 * wHalf h (e a 1).1 * wHalf h (e a 2).1 := by
    have h1 : ∏ j : Fin 3, wHalf h (a j).1 = ∏ j : Fin 3, wHalf h (e a j).1 := by
      have hp := Equiv.prod_comp σ (fun i => wHalf h (a (σ.symm i)).1)
      simp only [Equiv.symm_apply_apply] at hp
      exact hp
    simpa [Fin.prod_univ_three, mul_assoc] using h1
  rw [hdot, hw]

/-- Weighted facet lower bounds for the boundary filters `missedLower` and `missedUpper`
(valid for arbitrary `v : Fin 4 → ℝ` and `t : ℝ`). -/
lemma weighted_facets_le_missed (h : ℕ) {v : Fin 4 → ℝ} (t : ℝ) :
    let W := ∑ i : Fin 4, v i
    (∑ l : Fin 4, weightedCount3 h (dropCoord l v) ((h : ℝ) * (W - v l) - t) ≤
        ((missedLower (h + 1) v t).card : ℝ)) ∧
    (∑ l : Fin 4, weightedCount3 h (dropCoord l v) (t - W - (h : ℝ) * v l) ≤
        ((missedUpper (h + 1) v t).card : ℝ)) := by
  classical
  intro W
  have hk_bound : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) ≤ 1 := by
    intro k hk
    have hcases : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
    rcases hcases with rfl | rfl | hk3
    · norm_num
    · norm_num
    · induction k, hk3 using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hstep : ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (m + 1 - 1) =
            (((m : ℝ) + 1) / (2 * (m : ℝ))) * ((m : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) := by
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
          have heq : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [heq, pow_succ]
          push_cast
          field_simp
        rw [hstep]
        have hfrac : ((m : ℝ) + 1) / (2 * (m : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [show (3 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm]
        have hnn : 0 ≤ (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) := by positivity
        have hih : (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) ≤ 1 := ih (by omega)
        nlinarith
  have hprod_w : ∀ (S : Finset (Fin 4)) (l : Fin 4), l ∈ S →
      (∏ j : Fin 3, if l.succAbove j ∈ S then (1 / 2 : ℝ) else 1) =
        (1 / 2 : ℝ) ^ (S.card - 1) := by
    intro S l hl
    have hprod_all : (∏ i : Fin 4, if i ∈ S then (1 / 2 : ℝ) else 1) =
        (1 / 2 : ℝ) ^ S.card := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      have hflt : (Finset.univ.filter (fun i : Fin 4 => i ∈ S)) = S := by ext i; simp
      rw [hflt]
    have hsplit := Fin.prod_univ_succAbove (fun i : Fin 4 => if i ∈ S then (1 / 2 : ℝ) else 1) l
    rw [hprod_all, ite_eq_left hl] at hsplit
    have hpos : 1 ≤ S.card := Finset.card_pos.2 ⟨l, hl⟩
    have hpow : (1 / 2 : ℝ) ^ S.card = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (S.card - 1) := by
      conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, pow_succ']
    rw [hpow] at hsplit
    exact mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) hsplit.symm
  constructor
  · -- Part 1: lower facets via a_j = h - z_(l.succAbove j)
    have hl_eq : ∀ l : Fin 4,
        weightedCount3 h (dropCoord l v) ((h : ℝ) * (W - v l) - t) =
          ∑ z ∈ missedLower (h + 1) v t,
            if (z l).1 = 0 then
              (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)).card - 1)
            else 0 := by
      intro l
      -- Rewrite LHS by reflecting a_j ↦ h - a_j and inserting 0 at coordinate l
      unfold weightedCount3
      let f : (Fin 3 → Fin (h + 1)) → (Fin 4 → Fin (h + 1)) :=
        fun a => l.insertNth ⟨0, by omega⟩ (fun j => ⟨h - (a j).1, by omega⟩)
      have hsum_univ :
          ∑ a : Fin 3 → Fin (h + 1),
            (if dot3 (dropCoord l v) (fun j => (a j : ℕ)) < (h : ℝ) * (W - v l) - t then
              wHalf h (a 0).1 * wHalf h (a 1).1 * wHalf h (a 2).1 else 0) =
          ∑ z : Fin 4 → Fin (h + 1),
            if (z l).1 = 0 ∧ t < dot4 v (fun i => (z i : ℕ)) then
              (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)).card - 1)
            else 0 := by
        have hrhs : (∑ z : Fin 4 → Fin (h + 1),
            if (z l).1 = 0 ∧ t < dot4 v (fun i => (z i : ℕ)) then
              (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)).card - 1)
            else 0) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin 4 → Fin (h + 1) => (z l).1 = 0),
              if (z l).1 = 0 ∧ t < dot4 v (fun i => (z i : ℕ)) then
                (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)).card - 1)
              else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro z _; by_cases hzl : (z l).1 = 0 <;> simp [hzl]
        rw [hrhs]
        symm
        apply Finset.sum_nbij'
          (fun z j => ⟨h - (z (l.succAbove j)).1, by omega⟩) f
        · intro _ _; simp
        · intro a _; simp [f]
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          funext i
          refine Fin.succAboveCases l ?_ ?_ i
          · ext; simp [f, hz]
          · intro j; ext; simp [f]; have := (z (l.succAbove j)).isLt; omega
        · intro a _
          funext j; ext; simp [f]; have := (a j).isLt; omega
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have hdot : dot3 (dropCoord l v) (fun j => h - (z (l.succAbove j)).1) =
              (h : ℝ) * (W - v l) - dot4 v (fun i => (z i : ℕ)) := by
            have h4 : dot4 v (fun i => (z i : ℕ)) =
                dot3 (dropCoord l v) (fun j => (z (l.succAbove j)).1) := by
              have hfun : (fun i => (z i : ℕ)) =
                  l.insertNth 0 (fun j => (z (l.succAbove j)).1) := by
                funext i; refine Fin.succAboveCases l ?_ ?_ i
                · simp [hz]
                · intro j; simp
              rw [hfun, dot4_insertNth]; simp
            rw [h4]
            unfold dot3
            have hterm : ∀ j : Fin 3,
                dropCoord l v j * ((h - (z (l.succAbove j)).1 : ℕ) : ℝ) =
                  dropCoord l v j * (h : ℝ) - dropCoord l v j * ((z (l.succAbove j)).1 : ℝ) := by
              intro j
              have hle : (z (l.succAbove j)).1 ≤ h := by have := (z (l.succAbove j)).isLt; omega
              rw [Nat.cast_sub hle]; ring
            simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_dropCoord]
            ring
          have hiff : ((z l).1 = 0 ∧ t < dot4 v (fun i => (z i : ℕ))) ↔
              dot3 (dropCoord l v) (fun j => h - (z (l.succAbove j)).1) < (h : ℝ) * (W - v l) - t := by
            rw [hdot]; simp only [hz, true_and]
            constructor <;> intro h' <;> linarith
          rw [if_congr hiff ?_ rfl]
          · have hS := hprod_w (Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)) l
              (Finset.mem_filter.2 ⟨Finset.mem_univ l, hz⟩)
            rw [← hS, Fin.prod_univ_three]
            have harg : ∀ j : Fin 3,
                (if l.succAbove j ∈ Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)
                  then (1 / 2 : ℝ) else 1) =
                wHalf h (h - (z (l.succAbove j)).1) := by
              intro j
              have hle : (z (l.succAbove j)).1 ≤ h := by have := (z (l.succAbove j)).isLt; omega
              have hiff0 : (z (l.succAbove j)).1 = 0 ↔ h - (z (l.succAbove j)).1 = h := by omega
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, wHalf, hiff0]
            simp_rw [harg]
      rw [hsum_univ]
      symm
      calc ∑ z ∈ missedLower (h + 1) v t,
              (if (z l).1 = 0 then
                (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)).card - 1)
              else 0)
          = ∑ z ∈ missedLower (h + 1) v t,
              (if (z l).1 = 0 ∧ t < dot4 v (fun i => (z i : ℕ)) then
                (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)).card - 1)
              else 0) := by
            apply Finset.sum_congr rfl
            intro z hz
            have hlt : t < dot4 v (fun i => (z i : ℕ)) := (Finset.mem_filter.1 hz).2
            simp [hlt]
        _ = ∑ z : Fin 4 → Fin (h + 1),
              (if (z l).1 = 0 ∧ t < dot4 v (fun i => (z i : ℕ)) then
                (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)).card - 1)
              else 0) := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro z _ hz
            have hnot : ¬((z l).1 = 0 ∧ t < dot4 v (fun i => (z i : ℕ))) := by
              rintro ⟨hzl, hlt⟩
              exact hz (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨l, hzl⟩⟩, hlt⟩)
            exact ite_eq_right hnot
    simp_rw [hl_eq]
    rw [Finset.sum_comm]
    calc ∑ z ∈ missedLower (h + 1) v t, ∑ l : Fin 4,
            (if (z l).1 = 0 then
              (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)).card - 1)
            else 0)
        ≤ ∑ _z ∈ missedLower (h + 1) v t, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro z hz
          simp only [missedLower, LowerBdry, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          obtain ⟨i₀, hi₀⟩ := hz.1
          let S := Finset.univ.filter (fun i : Fin 4 => (z i).1 = 0)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact hk_bound S.card (Finset.card_pos.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩)
      _ = ((missedLower (h + 1) v t).card : ℝ) := by simp
  · -- Part 2: upper facets via y_j = z_(l.succAbove j)
    have hl_eq : ∀ l : Fin 4,
        weightedCount3 h (dropCoord l v) (t - W - (h : ℝ) * v l) =
          ∑ z ∈ missedUpper (h + 1) v t,
            if (z l).1 = h then
              (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)).card - 1)
            else 0 := by
      intro l
      unfold weightedCount3
      let f : (Fin 3 → Fin (h + 1)) → (Fin 4 → Fin (h + 1)) :=
        fun y => l.insertNth ⟨h, by omega⟩ y
      have hsum_univ :
          ∑ y : Fin 3 → Fin (h + 1),
            (if dot3 (dropCoord l v) (fun j => (y j : ℕ)) < t - W - (h : ℝ) * v l then
              wHalf h (y 0).1 * wHalf h (y 1).1 * wHalf h (y 2).1 else 0) =
          ∑ z : Fin 4 → Fin (h + 1),
            if (z l).1 = h ∧ dot4 v (fun i => (z i : ℕ)) < t - W then
              (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)).card - 1)
            else 0 := by
        have hrhs : (∑ z : Fin 4 → Fin (h + 1),
            if (z l).1 = h ∧ dot4 v (fun i => (z i : ℕ)) < t - W then
              (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)).card - 1)
            else 0) =
            ∑ z ∈ Finset.univ.filter (fun z : Fin 4 → Fin (h + 1) => (z l).1 = h),
              if (z l).1 = h ∧ dot4 v (fun i => (z i : ℕ)) < t - W then
                (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)).card - 1)
              else 0 := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro z _; by_cases hzl : (z l).1 = h <;> simp [hzl]
        rw [hrhs]
        symm
        apply Finset.sum_nbij' (fun z => dropCoord l z) f
        · intro _ _; simp
        · intro y _; simp [f]
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          funext i
          refine Fin.succAboveCases l ?_ ?_ i
          · ext; simp [f, hz]
          · intro j; simp [f, dropCoord]
        · intro y _
          funext j; simp [f, dropCoord]
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have hdot : dot4 v (fun i => (z i : ℕ)) =
              dot3 (dropCoord l v) (fun j => ((dropCoord l z) j : ℕ)) + v l * (h : ℝ) := by
            have hfun : (fun i => (z i : ℕ)) =
                l.insertNth h (fun j => ((dropCoord l z) j : ℕ)) := by
              funext i; refine Fin.succAboveCases l ?_ ?_ i
              · simp [hz]
              · intro j; simp [dropCoord]
            rw [hfun, dot4_insertNth]
          have hiff : ((z l).1 = h ∧ dot4 v (fun i => (z i : ℕ)) < t - W) ↔
              dot3 (dropCoord l v) (fun j => ((dropCoord l z) j : ℕ)) < t - W - (h : ℝ) * v l := by
            rw [hdot]; simp only [hz, true_and]
            constructor <;> intro h' <;> linarith
          rw [if_congr hiff ?_ rfl]
          · have hS := hprod_w (Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)) l
              (Finset.mem_filter.2 ⟨Finset.mem_univ l, hz⟩)
            rw [← hS, Fin.prod_univ_three]
            have harg : ∀ j : Fin 3,
                (if l.succAbove j ∈ Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)
                  then (1 / 2 : ℝ) else 1) =
                wHalf h ((dropCoord l z) j).1 := by
              intro j; simp [wHalf, dropCoord]
            simp_rw [harg]
      rw [hsum_univ]
      symm
      calc ∑ z ∈ missedUpper (h + 1) v t,
              (if (z l).1 = h then
                (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)).card - 1)
              else 0)
          = ∑ z ∈ missedUpper (h + 1) v t,
              (if (z l).1 = h ∧ dot4 v (fun i => (z i : ℕ)) < t - W then
                (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)).card - 1)
              else 0) := by
            apply Finset.sum_congr rfl
            intro z hz
            have hlt : dot4 v (fun i => (z i : ℕ)) < t - W := (Finset.mem_filter.1 hz).2
            simp [hlt]
        _ = ∑ z : Fin 4 → Fin (h + 1),
              (if (z l).1 = h ∧ dot4 v (fun i => (z i : ℕ)) < t - W then
                (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)).card - 1)
              else 0) := by
            apply Finset.sum_subset (Finset.subset_univ _)
            intro z _ hz
            have hnot : ¬((z l).1 = h ∧ dot4 v (fun i => (z i : ℕ)) < t - W) := by
              rintro ⟨hzl, hlt⟩
              exact hz (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
                ⟨l, by simpa using hzl⟩⟩, hlt⟩)
            exact ite_eq_right hnot
    simp_rw [hl_eq]
    rw [Finset.sum_comm]
    calc ∑ z ∈ missedUpper (h + 1) v t, ∑ l : Fin 4,
            (if (z l).1 = h then
              (1 / 2 : ℝ) ^ ((Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)).card - 1)
            else 0)
        ≤ ∑ _z ∈ missedUpper (h + 1) v t, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro z hz
          simp only [missedUpper, UpperBdry, Finset.mem_filter, Finset.mem_univ, true_and,
            Nat.add_sub_cancel] at hz
          obtain ⟨i₀, hi₀⟩ := hz.1
          let S := Finset.univ.filter (fun i : Fin 4 => (z i).1 = h)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          exact hk_bound S.card (Finset.card_pos.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩)
      _ = ((missedUpper (h + 1) v t).card : ℝ) := by simp

/-- **Proposition S (`propositionS_4D`):** For `h ≥ 1`, `0 < v 0 ≤ v 1 ≤ v 2 ≤ v 3`,
`W = ∑ v`, and generic `t`, writing
`volUL = ∑ l, (vol3Box h (dropCoord l v) (h * (W - v l) - t) + vol3Box h (dropCoord l v) (t - W - h * v l))`
(using the boundary-miss thresholds `h * (W - v l) - t` and `t - W - h * v l`, distinct from Lemma K's prefix-shifted thresholds):
`cutCount4 (h+1) v t ≤ (4*h^3 - volUL) + 2*h^2 + 4*h + 1 + 2*h*W*(1/v 3 + 1/v 2) + 2*(E_0 + E_1 + E_2 + E_3)`. -/
theorem propositionS_4D {h : ℕ} (hh : 1 ≤ h) {v : Fin 4 → ℝ} {t : ℝ}
    (hv : ∀ i, 0 < v i) (h01 : v 0 ≤ v 1) (h12 : v 1 ≤ v 2) (h23 : v 2 ≤ v 3)
    (hgen : IsGeneric4 (h + 1) v t) :
    let W := ∑ i : Fin 4, v i
    let volUL := ∑ l : Fin 4,
      (vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) +
       vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l))
    let E0 := ((h : ℝ) / 8) * (v 2 / v 3) + v 2 / (16 * v 1) + ((2 * (h : ℝ) + 1) / 16) * (v 3 / v 1)
    let E1 := ((h : ℝ) / 8) * (v 2 / v 3) + v 2 / (16 * v 0) + ((2 * (h : ℝ) + 1) / 16) * (v 3 / v 0)
    let E2 := ((h : ℝ) / 8) * (v 0 / v 3) + v 0 / (16 * v 3) + ((2 * (h : ℝ) + 1) / 16) * (v 1 / v 3)
    let E3 := ((h : ℝ) / 8) * (v 0 / v 2) + v 0 / (16 * v 2) + ((2 * (h : ℝ) + 1) / 16) * (v 1 / v 2)
    (cutCount4 (h + 1) v t : ℝ) ≤
      (4 * (h : ℝ) ^ 3 - volUL) + 2 * (h : ℝ) ^ 2 + 4 * (h : ℝ) + 1 +
      2 * (h : ℝ) * W * (1 / v 3 + 1 / v 2) + 2 * (E0 + E1 + E2 + E3) := by
  intro W volUL E0 E1 E2 E3
  have hW_eq : W = v 0 + v 1 + v 2 + v 3 := by
    dsimp [W]; exact Fin.sum_univ_four v
  have hW_nn : 0 ≤ W := by linarith [hv 0, hv 1, hv 2, hv 3]
  -- Apply Lemma G with the 4 role permutations of dropCoord l v
  -- l = 0: dropCoord 0 v = ![v 1, v 2, v 3], want ![v 2, v 3, v 1] (o=2, m=3, i=1)
  have hdrop0 : ∀ c : ℝ,
      vol3Box h (dropCoord 0 v) c + Ar h (v 3) (v 1) c / 2 + Ar h (v 2) (v 1) c / 2 - E0 ≤
        weightedCount3 h (dropCoord 0 v) c := by
    intro c
    let σ : Equiv.Perm (Fin 3) :=
      { toFun := ![1, 2, 0]
        invFun := ![2, 0, 1]
        left_inv := fun j => by fin_cases j <;> rfl
        right_inv := fun j => by fin_cases j <;> rfl }
    have hcomp : dropCoord 0 v ∘ σ = ![v 2, v 3, v 1] := by
      funext j; fin_cases j <;> rfl
    have h1 := lemmaG_ordered h (hv 2) (hv 3) (hv 1) c
    have hmax : max (v 3) (v 1) = v 3 := max_eq_left (by linarith)
    rw [hmax] at h1
    rw [← hcomp, vol3Box_perm (p := dropCoord 0 v) (fun j => hv _) σ,
        weightedCount3_perm h (dropCoord 0 v) σ] at h1
    exact h1
  -- l = 1: dropCoord 1 v = ![v 0, v 2, v 3], want ![v 2, v 3, v 0] (o=2, m=3, i=0)
  have hdrop1 : ∀ c : ℝ,
      vol3Box h (dropCoord 1 v) c + Ar h (v 3) (v 0) c / 2 + Ar h (v 2) (v 0) c / 2 - E1 ≤
        weightedCount3 h (dropCoord 1 v) c := by
    intro c
    let σ : Equiv.Perm (Fin 3) :=
      { toFun := ![1, 2, 0]
        invFun := ![2, 0, 1]
        left_inv := fun j => by fin_cases j <;> rfl
        right_inv := fun j => by fin_cases j <;> rfl }
    have hcomp : dropCoord 1 v ∘ σ = ![v 2, v 3, v 0] := by
      funext j; fin_cases j <;> rfl
    have h1 := lemmaG_ordered h (hv 2) (hv 3) (hv 0) c
    have hmax : max (v 3) (v 0) = v 3 := max_eq_left (by linarith)
    rw [hmax] at h1
    rw [← hcomp, vol3Box_perm (p := dropCoord 1 v) (fun j => hv _) σ,
        weightedCount3_perm h (dropCoord 1 v) σ] at h1
    exact h1
  -- l = 2: dropCoord 2 v = ![v 0, v 1, v 3], already ![v 0, v 1, v 3] (o=0, m=1, i=3)
  have hdrop2 : ∀ c : ℝ,
      vol3Box h (dropCoord 2 v) c + Ar h (v 1) (v 3) c / 2 + Ar h (v 0) (v 3) c / 2 - E2 ≤
        weightedCount3 h (dropCoord 2 v) c := by
    intro c
    have heq : dropCoord 2 v = ![v 0, v 1, v 3] := by
      funext j; fin_cases j <;> rfl
    have h1 := lemmaG_ordered h (hv 0) (hv 1) (hv 3) c
    have hmax : max (v 1) (v 3) = v 3 := max_eq_right (by linarith)
    rw [hmax, ← heq] at h1
    exact h1
  -- l = 3: dropCoord 3 v = ![v 0, v 1, v 2], already ![v 0, v 1, v 2] (o=0, m=1, i=2)
  have hdrop3 : ∀ c : ℝ,
      vol3Box h (dropCoord 3 v) c + Ar h (v 1) (v 2) c / 2 + Ar h (v 0) (v 2) c / 2 - E3 ≤
        weightedCount3 h (dropCoord 3 v) c := by
    intro c
    have heq : dropCoord 3 v = ![v 0, v 1, v 2] := by
      funext j; fin_cases j <;> rfl
    have h1 := lemmaG_ordered h (hv 0) (hv 1) (hv 2) c
    have hmax : max (v 1) (v 2) = v 2 := max_eq_right (by linarith)
    rw [hmax, ← heq] at h1
    exact h1
  -- Pair the 8 gained squares using Ar_compl + Ar_sub_le_strip
  have hpair : ∀ {a b i k : Fin 4},
      v a + v b + v i + v k = W →
      (h : ℝ) ^ 2 - W * ((h : ℝ) / max (v i) (v k)) ≤
        Ar h (v i) (v k) ((h : ℝ) * (W - v a) - t) +
        Ar h (v i) (v k) (t - W - (h : ℝ) * v b) := by
    intro a b i k hsum4
    have harg : (h : ℝ) * (W - v a) - t = (h : ℝ) * (v i + v k) - (t - (h : ℝ) * v b) := by
      rw [← hsum4]; ring
    have harg2 : t - W - (h : ℝ) * v b = (t - (h : ℝ) * v b) - W := by ring
    rw [harg, harg2]
    have hcmpl := Ar_compl (h := h) (hv i) (hv k) (t - (h : ℝ) * v b)
    have hstr := Ar_sub_le_strip (h := h) (hv i) (hv k) hW_nn (t - (h : ℝ) * v b)
    linarith
  have hp02 := hpair (a := 0) (b := 2) (i := 3) (k := 1) (by linarith)
  have hp03 := hpair (a := 0) (b := 3) (i := 2) (k := 1) (by linarith)
  have hp12 := hpair (a := 1) (b := 2) (i := 3) (k := 0) (by linarith)
  have hp13 := hpair (a := 1) (b := 3) (i := 2) (k := 0) (by linarith)
  have hp20 := hpair (a := 2) (b := 0) (i := 1) (k := 3) (by linarith)
  have hp21 := hpair (a := 2) (b := 1) (i := 0) (k := 3) (by linarith)
  have hp30 := hpair (a := 3) (b := 0) (i := 1) (k := 2) (by linarith)
  have hp31 := hpair (a := 3) (b := 1) (i := 0) (k := 2) (by linarith)
  -- Rewrite Ar symmetry and max values
  rw [max_eq_left (by linarith : v 1 ≤ v 3)] at hp02
  rw [max_eq_left (by linarith : v 1 ≤ v 2)] at hp03
  rw [max_eq_left (by linarith : v 0 ≤ v 3)] at hp12
  rw [max_eq_left (by linarith : v 0 ≤ v 2)] at hp13
  rw [max_eq_right (by linarith : v 1 ≤ v 3)] at hp20
  rw [max_eq_right (by linarith : v 0 ≤ v 3)] at hp21
  rw [max_eq_right (by linarith : v 1 ≤ v 2)] at hp30
  rw [max_eq_right (by linarith : v 0 ≤ v 2)] at hp31
  rw [Ar_symm (hv 3) (hv 1) (t - W - (h : ℝ) * v 2)] at hp02
  rw [Ar_symm (hv 2) (hv 1) (t - W - (h : ℝ) * v 3)] at hp03
  rw [Ar_symm (hv 3) (hv 0) (t - W - (h : ℝ) * v 2)] at hp12
  rw [Ar_symm (hv 2) (hv 0) (t - W - (h : ℝ) * v 3)] at hp13
  rw [Ar_symm (hv 1) (hv 3) (t - W - (h : ℝ) * v 0)] at hp20
  rw [Ar_symm (hv 0) (hv 3) (t - W - (h : ℝ) * v 1)] at hp21
  rw [Ar_symm (hv 1) (hv 2) (t - W - (h : ℝ) * v 0)] at hp30
  rw [Ar_symm (hv 0) (hv 2) (t - W - (h : ℝ) * v 1)] at hp31
  -- Combine weighted facet bounds, 8 Lemma G applications, and Identity (7.1)
  obtain ⟨hmissL, hmissU⟩ := weighted_facets_le_missed h (v := v) t
  have hsum_wL : ∑ l : Fin 4, weightedCount3 h (dropCoord l v) ((h : ℝ) * (W - v l) - t) =
      weightedCount3 h (dropCoord 0 v) ((h : ℝ) * (W - v 0) - t) +
      weightedCount3 h (dropCoord 1 v) ((h : ℝ) * (W - v 1) - t) +
      weightedCount3 h (dropCoord 2 v) ((h : ℝ) * (W - v 2) - t) +
      weightedCount3 h (dropCoord 3 v) ((h : ℝ) * (W - v 3) - t) :=
    Fin.sum_univ_four _
  have hsum_wU : ∑ l : Fin 4, weightedCount3 h (dropCoord l v) (t - W - (h : ℝ) * v l) =
      weightedCount3 h (dropCoord 0 v) (t - W - (h : ℝ) * v 0) +
      weightedCount3 h (dropCoord 1 v) (t - W - (h : ℝ) * v 1) +
      weightedCount3 h (dropCoord 2 v) (t - W - (h : ℝ) * v 2) +
      weightedCount3 h (dropCoord 3 v) (t - W - (h : ℝ) * v 3) :=
    Fin.sum_univ_four _
  have hvolUL_eq : volUL =
      (vol3Box h (dropCoord 0 v) ((h : ℝ) * (W - v 0) - t) +
       vol3Box h (dropCoord 0 v) (t - W - (h : ℝ) * v 0)) +
      (vol3Box h (dropCoord 1 v) ((h : ℝ) * (W - v 1) - t) +
       vol3Box h (dropCoord 1 v) (t - W - (h : ℝ) * v 1)) +
      (vol3Box h (dropCoord 2 v) ((h : ℝ) * (W - v 2) - t) +
       vol3Box h (dropCoord 2 v) (t - W - (h : ℝ) * v 2)) +
      (vol3Box h (dropCoord 3 v) ((h : ℝ) * (W - v 3) - t) +
       vol3Box h (dropCoord 3 v) (t - W - (h : ℝ) * v 3)) := by
    dsimp [volUL]; exact Fin.sum_univ_four _
  have hL0 := hdrop0 ((h : ℝ) * (W - v 0) - t)
  have hL1 := hdrop1 ((h : ℝ) * (W - v 1) - t)
  have hL2 := hdrop2 ((h : ℝ) * (W - v 2) - t)
  have hL3 := hdrop3 ((h : ℝ) * (W - v 3) - t)
  have hU0 := hdrop0 (t - W - (h : ℝ) * v 0)
  have hU1 := hdrop1 (t - W - (h : ℝ) * v 1)
  have hU2 := hdrop2 (t - W - (h : ℝ) * v 2)
  have hU3 := hdrop3 (t - W - (h : ℝ) * v 3)
  have hid := diag_line_cut_identity (n := h + 1) (by omega) hv hgen
  have hidR : (cutCount4 (h + 1) v t : ℝ) + ((missedLower (h + 1) v t).card : ℝ) +
      ((missedUpper (h + 1) v t).card : ℝ) =
      4 * (h : ℝ) ^ 3 + 6 * (h : ℝ) ^ 2 + 4 * (h : ℝ) + 1 := by
    have hpow : h ^ 4 ≤ (h + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ h) 4
    have hsub_eq : (h + 1) ^ 4 - (h + 1 - 1) ^ 4 =
        4 * h ^ 3 + 6 * h ^ 2 + 4 * h + 1 := by
      simp only [Nat.add_sub_cancel]
      zify [hpow]; ring
    rw [hsub_eq] at hid
    exact_mod_cast hid
  have hstrip_alg :
      (1 / 2 : ℝ) * (4 * (W * ((h : ℝ) / v 3)) + 4 * (W * ((h : ℝ) / v 2))) =
      2 * (h : ℝ) * W * (1 / v 3 + 1 / v 2) := by ring
  linarith

end CheeseCut4D

