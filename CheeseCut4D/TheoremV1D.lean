/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCut4D.RealDefs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Theorem V (1D Convolution-Density Formulation of Aliev's Constants `V₂ = 2, V₃ = 9/4, V₄ = 8/3`)

Formalizes the 1D convolution-density maximality bounds for strictly positive weights (`∀ i, 0 < v i`)
from Section 3.1 of the companion analysis completely from scratch over `ℝ` (distinct from Aliev's
full geometric hyperplane-section theorem, which also identifies the density with normalized
hyperplane-section measure and includes normals with zero coordinates), with
ZERO Brunn–Minkowski or Busemann intersection-body input — only 1D Lebesgue integration
and convolution of symmetric unimodal densities:

* `unifDensity a`: density `(1 / a) 1_{[-a/2, a/2]}` of `a U` (`U ~ Unif[-1/2, 1/2]`) for `a > 0`.
* `conv g k`: 1D convolution `(g * k)(x) = ∫ t, g t * k (x - t)`.
* `densityList as`: iterated convolution of `unifDensity a` over positive weight lists `as`.
* **Step 1 (`conv_isSU`, `densityList_isSU`, `densityList_le_zero`):** Wintner's theorem via
  layer-cake decomposition: convolution of two bounded compactly supported symmetric unimodal
  (SU) functions is SU, hence `f_a(y) ≤ f_a(0)` for all `y : ℝ`.
* **Step 2 (`integral_twoWeightDensity`, `twoWeightCdf_antitone`):** Central probability
  `G(x; s, δ) = P(|b U₁ + c U₂| ≤ x)` (CDF of `|b U₁ + c U₂|`, not of the signed sum
  `b U₁ + c U₂`) on `b ≥ c > 0` and `x ≥ 0` (`s = b + c > 0`, `δ = (b - c) / 2 ∈ [0, s / 2)`)
  is non-increasing in `δ ∈ [0, s / 2)`.
* **Step 3 (`transfer_central_le`):** A Robin Hood transfer `(b, c) ↦ (b - ε, c + ε)`
  (`0 ≤ ε ≤ (b - c) / 2`) never lowers the central density `f_a(0)`.
* **Step 4 (`densityList_le_uniform`):** For every `d ≥ 2` and positive weights `a` of length `d`
  summing to `1`, `f_a(y) ≤ f_{e/d}(0)` for all `y : ℝ`.
* **Step 5 (`theoremV_val_2`, `theoremV_val_3`, `theoremV_val_4`):** Exact values
  `V₂ = 2`, `V₃ = 9 / 4`, `V₄ = 8 / 3`, general weight bounds `theoremV_bound_2/3/4`, and
  the far-field 4D slice bound `theoremV_4D_far_field` (`v₀ / W < 1 / 10 → W f_v(y) ≤ 5 / 2`).
-/

@[expose] public section

namespace CheeseCut4D

open MeasureTheory

/-! ### Core 1D density definitions and basic properties -/

/-- 1D convolution `(g * k)(x) = ∫ t : ℝ, g t * k (x - t)`. -/
noncomputable def conv (g k : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t : ℝ, g t * k (x - t)

/-- Iterated 1D convolution density of `∑ a_i U_i` for a nonempty list of positive weights. -/
noncomputable def densityList : List ℝ → (ℝ → ℝ)
  | [] => fun _ => 0
  | [a] => unifDensity a
  | a :: b :: rest => conv (unifDensity a) (densityList (b :: rest))

/-- Symmetric unimodal (SU) predicate: nonnegative, even, and non-increasing in `|x|`. -/
def IsSU (g : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ g x) ∧ (∀ x, g (-x) = g x) ∧ (∀ x y, |x| ≤ |y| → g y ≤ g x)

/-- Bounded measurable compactly supported nonnegative function on `ℝ`. -/
def IsBddCompact (g : ℝ → ℝ) : Prop :=
  Measurable g ∧ (∀ x, 0 ≤ g x) ∧
  (∃ M : ℝ, 0 ≤ M ∧ ∀ x, g x ≤ M) ∧
  (∃ R : ℝ, 0 ≤ R ∧ ∀ x, R < |x| → g x = 0)

lemma isBddCompact_integrable {g : ℝ → ℝ} (hg : IsBddCompact g) : Integrable g volume := by
  obtain ⟨hm, hnn, ⟨M, hM, hleM⟩, ⟨R, hR, hsupp⟩⟩ := hg
  have heq : g = Set.indicator (Set.Icc (-R) R) g := by
    funext x
    by_cases hx : x ∈ Set.Icc (-R) R
    · simp [Set.indicator, hx]
    · simp only [Set.indicator, hx, ↓reduceIte]
      apply hsupp
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable M
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
      exact hleM x)

lemma unifDensity_isSU {a : ℝ} (ha : 0 < a) : IsSU (unifDensity a) := by
  refine ⟨fun x => by unfold unifDensity; split_ifs <;> positivity,
    fun x => by unfold unifDensity; simp [abs_neg],
    fun x y hxy => ?_⟩
  unfold unifDensity
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (hxy.trans h1)
  · positivity
  · exact le_rfl

lemma unifDensity_isBddCompact {a : ℝ} (ha : 0 < a) : IsBddCompact (unifDensity a) := by
  refine ⟨?_, fun x => by unfold unifDensity; split_ifs <;> positivity,
    ⟨1 / a, by positivity, fun x => by unfold unifDensity; split_ifs <;> [exact le_rfl; positivity]⟩,
    ⟨a / 2, by positivity, fun x hx => by unfold unifDensity; exact ite_eq_right (not_le.2 hx)⟩⟩
  unfold unifDensity
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_const

lemma integral_unifDensity {a : ℝ} (ha : 0 < a) : ∫ x : ℝ, unifDensity a x = 1 := by
  have heq : unifDensity a = Set.indicator (Set.Icc (-(a / 2)) (a / 2)) (fun _ => 1 / a) := by
    funext x
    unfold unifDensity
    have hiff : |x| ≤ a / 2 ↔ x ∈ Set.Icc (-(a / 2)) (a / 2) := abs_le
    by_cases hx : |x| ≤ a / 2
    · simp [Set.indicator, hx, hiff.1 hx]
    · simp [Set.indicator, hx, mt hiff.2 hx]
  rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith)]
  field_simp
  ring

lemma conv_comm (g k : ℝ → ℝ) (x : ℝ) : conv g k x = conv k g x := by
  unfold conv
  have h := integral_sub_left_eq_self (fun t => g t * k (x - t)) volume x
  convert h.symm using 1
  congr 1; funext t; ring_nf

lemma conv_isBddCompact {g k : ℝ → ℝ} (hg : IsBddCompact g) (hk : IsBddCompact k) :
    IsBddCompact (conv g k) := by
  obtain ⟨hmg, hnng, ⟨Mg, hMg, hleg⟩, ⟨Rg, hRg, hsuppg⟩⟩ := hg
  obtain ⟨hmk, hnnk, ⟨Mk, hMk, hlek⟩, ⟨Rk, hRk, hsuppk⟩⟩ := hk
  have hmeas : Measurable (conv g k) := by
    unfold conv
    have hprod : Measurable (fun p : ℝ × ℝ => g p.2 * k (p.1 - p.2)) :=
      (hmg.comp measurable_snd).mul (hmk.comp (measurable_fst.sub measurable_snd))
    exact hprod.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨hmeas, ?_, ?_, ?_⟩
  · intro x
    exact integral_nonneg (fun t => mul_nonneg (hnng t) (hnnk (x - t)))
  · refine ⟨Mg * Mk * (2 * Rg), by positivity, fun x => ?_⟩
    unfold conv
    have hbound : ∀ t : ℝ, g t * k (x - t) ≤
        Set.indicator (Set.Icc (-Rg) Rg) (fun _ => Mg * Mk) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (-Rg) Rg
      · simp only [Set.indicator, ht, ↓reduceIte]
        exact mul_le_mul (hleg t) (hlek (x - t)) (hnnk (x - t)) hMg
      · simp only [Set.indicator, ht, ↓reduceIte]
        have hgt : Rg < |t| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hsuppg t hgt, zero_mul]
    have hint_rhs : Integrable (Set.indicator (Set.Icc (-Rg) Rg) (fun _ : ℝ => Mg * Mk)) volume :=
      (integrableOn_const (C := Mg * Mk) (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    have hint_lhs : Integrable (fun t => g t * k (x - t)) volume := by
      refine hint_rhs.mono' ((hmg.mul (hmk.comp (measurable_const.sub measurable_id))).aestronglyMeasurable) ?_
      filter_upwards with t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnng t) (hnnk (x - t)))]
      exact hbound t
    calc ∫ t : ℝ, g t * k (x - t)
        ≤ ∫ t : ℝ, Set.indicator (Set.Icc (-Rg) Rg) (fun _ => Mg * Mk) t :=
          integral_mono hint_lhs hint_rhs hbound
      _ = Mg * Mk * (2 * Rg) := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Real.volume_real_Icc_of_le (by linarith)]
          ring
  · refine ⟨Rg + Rk, by positivity, fun x hx => ?_⟩
    unfold conv
    apply integral_eq_zero_of_ae
    filter_upwards with t
    show g t * k (x - t) = 0
    by_cases ht : Rg < |t|
    · rw [hsuppg t ht, zero_mul]
    · push Not at ht
      have hxt : Rk < |x - t| := by
        have htri := abs_sub_abs_le_abs_sub x t
        linarith
      rw [hsuppk (x - t) hxt, mul_zero]

lemma conv_assoc {g k h : ℝ → ℝ} (hg : IsBddCompact g) (hk : IsBddCompact k) (hh : IsBddCompact h)
    (x : ℝ) : conv (conv g k) h x = conv g (conv k h) x := by
  obtain ⟨hmg, hnng, ⟨Mg, hMg, hleg⟩, ⟨Rg, hRg, hsuppg⟩⟩ := hg
  obtain ⟨hmk, hnnk, ⟨Mk, hMk, hlek⟩, ⟨Rk, hRk, hsuppk⟩⟩ := hk
  obtain ⟨hmh, hnnh, ⟨Mh, hMh, hleh⟩, ⟨Rh, hRh, hsupph⟩⟩ := hh
  -- Show both sides equal ∫ s, ∫ t, g t * k (s - t) * h (x - s)
  have hlhs : conv (conv g k) h x = ∫ s : ℝ, ∫ t : ℝ, g t * k (s - t) * h (x - s) := by
    unfold conv
    apply integral_congr_ae
    filter_upwards with s
    rw [← integral_mul_const]
  have hrhs : conv g (conv k h) x = ∫ t : ℝ, ∫ s : ℝ, g t * k (s - t) * h (x - s) := by
    unfold conv
    apply integral_congr_ae
    filter_upwards with t
    rw [← integral_const_mul]
    have hshift := integral_add_right_eq_self (μ := volume) (fun u => g t * (k u * h (x - t - u))) (-t)
    convert hshift.symm using 1
    congr 1; funext s
    have h1 : x - t - (s + -t) = x - s := by ring
    have h2 : s + -t = s - t := by ring
    rw [h1, h2]
    ring
  rw [hlhs, hrhs]
  -- Fubini on ℝ × ℝ: integrand supported on [-Rg-Rk, Rg+Rk] × [-Rg, Rg]
  let F : ℝ × ℝ → ℝ := fun p => g p.2 * k (p.1 - p.2) * h (x - p.1)
  have hF_meas : Measurable F :=
    ((hmg.comp measurable_snd).mul (hmk.comp (measurable_fst.sub measurable_snd))).mul
      (hmh.comp (measurable_const.sub measurable_fst))
  let B : Set (ℝ × ℝ) := Set.Icc (-(Rg + Rk)) (Rg + Rk) ×ˢ Set.Icc (-Rg) Rg
  have hB_meas : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hB_fin : (volume.prod volume) B < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hF_supp : ∀ p : ℝ × ℝ, p ∉ B → F p = 0 := by
    intro p hp
    simp only [B, Set.mem_prod, not_and_or] at hp
    rcases hp with h1 | h2
    · by_cases ht : Rg < |p.2|
      · simp [F, hsuppg p.2 ht]
      · push Not at ht
        have hs : Rg + Rk < |p.1| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at h1
          rcases h1 with ha | hb
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hst : Rk < |p.1 - p.2| := by
          have := abs_sub_abs_le_abs_sub p.1 p.2; linarith
        simp [F, hsuppk (p.1 - p.2) hst]
    · have ht : Rg < |p.2| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at h2
        rcases h2 with ha | hb
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      simp [F, hsuppg p.2 ht]
  have hF_int : Integrable F (volume.prod volume) := by
    have heq : F = Set.indicator B F := by
      funext p; by_cases hp : p ∈ B <;> simp [Set.indicator, hp, hF_supp p]
    rw [heq, integrable_indicator_iff hB_meas]
    exact IntegrableOn.of_bound hB_fin hF_meas.aestronglyMeasurable (Mg * Mk * Mh)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hnng p.2) (hnnk _)) (hnnh _))]
        exact mul_le_mul (mul_le_mul (hleg _) (hlek _) (hnnk _) hMg) (hleh _) (hnnh _) (by positivity))
  exact integral_integral_swap hF_int

lemma densityList_isBddCompact :
    ∀ {as : List ℝ}, as ≠ [] → (∀ a ∈ as, 0 < a) → IsBddCompact (densityList as)
  | [], hne, _ => (hne rfl).elim
  | [a], _, hpos => unifDensity_isBddCompact (hpos a (by simp))
  | a :: b :: rest, _, hpos => by
    unfold densityList
    exact conv_isBddCompact
      (unifDensity_isBddCompact (hpos a (by simp)))
      (densityList_isBddCompact (List.cons_ne_nil b rest) (fun w hw => hpos w (List.mem_cons_of_mem a hw)))

lemma densityList_cons_cons (a b : ℝ) (rest : List ℝ) :
    densityList (a :: b :: rest) = conv (unifDensity a) (densityList (b :: rest)) := rfl

lemma densityList_perm {as bs : List ℝ} (hp : as.Perm bs) (hpos : ∀ a ∈ as, 0 < a) :
    densityList as = densityList bs := by
  induction hp with
  | nil => rfl
  | @cons x l1 l2 hperm ih =>
    have hpos1 : ∀ a ∈ l1, 0 < a := fun a ha => hpos a (List.mem_cons_of_mem x ha)
    have heq := ih hpos1
    cases l1 with
    | nil =>
      have hl2 : l2 = [] := hperm.nil_eq.symm
      subst hl2; rfl
    | cons y rest1 =>
      cases l2 with
      | nil => exact absurd hperm.symm.nil_eq.symm (List.cons_ne_nil y rest1)
      | cons z rest2 =>
        rw [densityList_cons_cons, densityList_cons_cons, heq]
  | @swap x y l =>
    have hx : 0 < x := hpos x (by simp)
    have hy : 0 < y := hpos y (by simp)
    cases l with
    | nil =>
      funext t
      exact conv_comm (unifDensity y) (unifDensity x) t
    | cons z rest =>
      have hz : ∀ a ∈ z :: rest, 0 < a := fun a ha => hpos a (by simp [ha])
      have hbc := densityList_isBddCompact (List.cons_ne_nil z rest) hz
      funext t
      rw [densityList_cons_cons, densityList_cons_cons, densityList_cons_cons, densityList_cons_cons]
      rw [← conv_assoc (unifDensity_isBddCompact hy) (unifDensity_isBddCompact hx) hbc,
          ← conv_assoc (unifDensity_isBddCompact hx) (unifDensity_isBddCompact hy) hbc]
      have hcomm : conv (unifDensity y) (unifDensity x) = conv (unifDensity x) (unifDensity y) :=
        funext (conv_comm _ _)
      rw [hcomm]
  | @trans l1 l2 l3 h12 h23 ih12 ih23 =>
    have hpos2 : ∀ a ∈ l2, 0 < a := fun a ha => hpos a (h12.mem_iff.2 ha)
    exact (ih12 hpos).trans (ih23 hpos2)

lemma conv_scale {g k : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (y : ℝ) :
    conv (fun x => g (x / c) / c) (fun x => k (x / c) / c) y = conv g k (y / c) / c := by
  unfold conv
  have hsub := Measure.integral_comp_mul_left (fun t => g (t / c) / c * (k ((y - t) / c) / c)) c
  have hsimp : |c⁻¹| = c⁻¹ := abs_of_pos (inv_pos.2 hc)
  have hcne : c ≠ 0 := ne_of_gt hc
  rw [hsimp] at hsub
  have heq : ∫ t : ℝ, g (c * t / c) / c * (k ((y - c * t) / c) / c) =
      (∫ t : ℝ, g t * k (y / c - t)) / (c * c) := by
    have hpt : ∀ t : ℝ, g (c * t / c) / c * (k ((y - c * t) / c) / c) =
        (g t * k (y / c - t)) / (c * c) := fun t => by
      have e1 : c * t / c = t := mul_div_cancel_left₀ t hcne
      have e2 : (y - c * t) / c = y / c - t := by field_simp
      rw [e1, e2]; ring
    simp_rw [hpt, integral_div]
  rw [heq] at hsub
  have hres : ∫ t : ℝ, g (t / c) / c * (k ((y - t) / c) / c) =
      c * ((∫ t : ℝ, g t * k (y / c - t)) / (c * c)) := by
    have := congrArg (c * ·) hsub
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcne, one_mul] at this
    exact this.symm
  rw [hres]
  field_simp

lemma unifDensity_scale {c a : ℝ} (hc : 0 < c) (y : ℝ) :
    unifDensity (c * a) y = unifDensity a (y / c) / c := by
  simp only [unifDensity]
  have hiff : |y| ≤ c * a / 2 ↔ |y / c| ≤ a / 2 := by
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    constructor <;> intro h <;> linarith
  by_cases h : |y| ≤ c * a / 2
  · rw [ite_eq_left h, ite_eq_left (hiff.1 h)]; field_simp
  · rw [ite_eq_right h, ite_eq_right (mt hiff.2 h), zero_div]

lemma densityList_scale {c : ℝ} (hc : 0 < c) :
    ∀ (as : List ℝ) (y : ℝ), densityList (as.map (c * ·)) y = densityList as (y / c) / c
  | [], y => by simp [densityList]
  | [a], y => unifDensity_scale hc y
  | a :: b :: rest, y => by
    have hmap : ((a :: b :: rest).map (c * ·)) = (c * a) :: ((b :: rest).map (c * ·)) := rfl
    rw [hmap]
    change conv (unifDensity (c * a)) (densityList ((b :: rest).map (c * ·))) y =
      conv (unifDensity a) (densityList (b :: rest)) (y / c) / c
    have h1 : unifDensity (c * a) = fun x => unifDensity a (x / c) / c :=
      funext (unifDensity_scale hc)
    have h2 : densityList ((b :: rest).map (c * ·)) =
        fun x => densityList (b :: rest) (x / c) / c :=
      funext (fun x => densityList_scale hc (b :: rest) x)
    rw [h1, h2]
    exact conv_scale hc y

/-! ### Step 1: Wintner SU Closure via Layer-Cake Decomposition -/

/-- Layer-cake identity: for `0 ≤ v ≤ M`, `v = ∫ lam in Ioc 0 M, 1[lam < v]`. -/
lemma layerCake_real {v M : ℝ} (hv0 : 0 ≤ v) (hvM : v ≤ M) :
    v = ∫ lam in Set.Ioc (0 : ℝ) M, (if lam < v then (1 : ℝ) else 0) := by
  have hsplit : Set.Ioc (0 : ℝ) M = Set.Ioc 0 v ∪ Set.Ioc v M :=
    (Set.Ioc_union_Ioc_eq_Ioc hv0 hvM).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) v) (Set.Ioc v M) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hm : Measurable (fun lam : ℝ => if lam < v then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const
  have hi1 : IntegrableOn (fun lam : ℝ => if lam < v then (1 : ℝ) else 0) (Set.Ioc 0 v) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 1
      (ae_of_all _ fun lam => by dsimp; split_ifs <;> norm_num)
  have hi2 : IntegrableOn (fun lam : ℝ => if lam < v then (1 : ℝ) else 0) (Set.Ioc v M) volume :=
    IntegrableOn.of_bound measure_Ioc_lt_top hm.aestronglyMeasurable 1
      (ae_of_all _ fun lam => by dsimp; split_ifs <;> norm_num)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
  have h1 : ∫ lam in Set.Ioc (0 : ℝ) v, (if lam < v then (1 : ℝ) else 0) = v := by
    have hae : ∀ᵐ lam ∂volume, lam ∈ Set.Ioc (0 : ℝ) v →
        (if lam < v then (1 : ℝ) else 0) = 1 := by
      filter_upwards [show ∀ᵐ lam : ℝ ∂volume, lam ≠ v by rw [ae_iff]; simp] with lam hne hI
      exact ite_eq_left (lt_of_le_of_ne hI.2 hne)
    rw [setIntegral_congr_ae measurableSet_Ioc hae, setIntegral_const, smul_eq_mul, mul_one,
        Real.volume_real_Ioc_of_le hv0, sub_zero]
  have h2 : ∫ lam in Set.Ioc v M, (if lam < v then (1 : ℝ) else 0) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro lam hI
    exact ite_eq_right (not_lt.2 hI.1.le)
  rw [h1, h2, add_zero]

/-- Half-length of the superlevel set `{x | lam < g x}` for an SU compactly supported `g`. -/
noncomputable def superlevelRadius (g : ℝ → ℝ) (lam : ℝ) : ℝ :=
  sSup {x : ℝ | 0 ≤ x ∧ lam < g x}

lemma superlevelRadius_nonneg {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hsupp : ∀ x, R < |x| → g x = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ superlevelRadius g lam ∧ superlevelRadius g lam ≤ R := by
  unfold superlevelRadius
  set S : Set ℝ := {x : ℝ | 0 ≤ x ∧ lam < g x}
  have hbdd : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    by_contra hgt; push Not at hgt
    have habs : R < |x| := by rw [abs_of_nonneg hx.1]; exact hgt
    have := hsupp x habs
    linarith [hx.2]
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨le_trans hx₀.1 (le_csSup hbdd hx₀), csSup_le ⟨x₀, hx₀⟩ (fun x hx => by
      by_contra hgt; push Not at hgt
      have habs : R < |x| := by rw [abs_of_nonneg hx.1]; exact hgt
      linarith [hx.2, hsupp x habs])⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact ⟨le_rfl, hR⟩

lemma su_superlevel_ae {g : ℝ → ℝ} (hsu : IsSU g) {R : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ x, R < |x| → g x = 0) {lam : ℝ} (hlam : 0 < lam) :
    (fun x : ℝ => if lam < g x then (1 : ℝ) else 0) =ᵐ[volume]
      (fun x : ℝ => if |x| ≤ superlevelRadius g lam then (1 : ℝ) else 0) := by
  set ρ := superlevelRadius g lam
  set S : Set ℝ := {x : ℝ | 0 ≤ x ∧ lam < g x}
  have hbdd : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    by_contra hgt; push Not at hgt
    have habs : R < |x| := by rw [abs_of_nonneg hx.1]; exact hgt
    linarith [hx.2, hsupp x habs]
  have hρ_nn : 0 ≤ ρ := (superlevelRadius_nonneg hR hsupp hlam).1
  have hne_pts : ∀ᵐ x : ℝ ∂volume, x ≠ ρ ∧ x ≠ -ρ := by
    have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ ρ := by rw [ae_iff]; simp
    have h2 : ∀ᵐ x : ℝ ∂volume, x ≠ -ρ := by rw [ae_iff]; simp
    exact h1.and h2
  filter_upwards [hne_pts] with x ⟨hx1, hx2⟩
  have habs_ne : |x| ≠ ρ := by
    intro heq
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · exact hx1 (h.symm.trans heq)
    · exact hx2 (by linarith)
  rcases lt_or_gt_of_ne habs_ne with hlt | hgt
  · -- |x| < ρ ⇒ S is nonempty and ∃ y ∈ S with |x| < y ⇒ lam < g y ≤ g x
    have hne : S.Nonempty := by
      by_contra hempty
      have hρ0 : ρ = 0 := by
        change sSup S = 0
        rw [Set.not_nonempty_iff_eq_empty.1 hempty, Real.sSup_empty]
      linarith [abs_nonneg x]
    obtain ⟨y, hyS, hxy⟩ := exists_lt_of_lt_csSup hne hlt
    have hle : |x| ≤ |y| := by rw [abs_of_nonneg hyS.1]; exact hxy.le
    have hgx : lam < g x := lt_of_lt_of_le hyS.2 (hsu.2.2 x y hle)
    rw [ite_eq_left hgx, ite_eq_left hlt.le]
  · -- ρ < |x| ⇒ g x ≤ lam (else |x| ∈ S ⇒ |x| ≤ ρ)
    have hnot : ¬(lam < g x) := by
      intro hlt
      have hgx_abs : g |x| = g x := by
        rcases le_total 0 x with hx | hx
        · rw [abs_of_nonneg hx]
        · rw [abs_of_nonpos hx, hsu.2.1]
      have hmem : |x| ∈ S := ⟨abs_nonneg x, by rwa [hgx_abs]⟩
      have hle : |x| ≤ ρ := le_csSup hbdd hmem
      linarith
    rw [ite_eq_right hnot, ite_eq_right (not_le.2 hgt)]

/-- Explicit convolution of two symmetric interval indicators `1_{[-r, r]} * 1_{[-s, s]}`. -/
lemma conv_symm_interval {r s : ℝ} (_hr : 0 ≤ r) (_hs : 0 ≤ s) (x : ℝ) :
    conv (fun t => if |t| ≤ r then (1 : ℝ) else 0) (fun t => if |t| ≤ s then (1 : ℝ) else 0) x =
      max 0 (min (2 * r) (min (2 * s) (r + s - |x|))) := by
  unfold conv
  set a := max (-r) (x - s)
  set b := min r (x + s)
  have hpt : (fun t : ℝ => (if |t| ≤ r then (1 : ℝ) else 0) * (if |x - t| ≤ s then (1 : ℝ) else 0)) =
      Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) := by
    funext t
    have hiff : (|t| ≤ r ∧ |x - t| ≤ s) ↔ t ∈ Set.Icc a b := by
      rw [abs_le, abs_le, Set.mem_Icc, max_le_iff, le_min_iff]
      constructor <;> intro h <;> constructor <;> constructor <;> linarith
    by_cases h1 : |t| ≤ r
    · by_cases h2 : |x - t| ≤ s
      · simp [Set.indicator, h1, h2, hiff.1 ⟨h1, h2⟩]
      · have hnot : t ∉ Set.Icc a b := fun hm => h2 (hiff.2 hm).2
        simp [Set.indicator, h1, h2, hnot]
    · have hnot : t ∉ Set.Icc a b := fun hm => h1 (hiff.2 hm).1
      simp [Set.indicator, h1, hnot]
  rw [hpt, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc, max_comm]
  congr 1
  -- Show b - a = min (2*r) (min (2*s) (r + s - |x|))
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    rcases le_total (-r) (x - s) with h1 | h1 <;> rcases le_total r (x + s) with h2 | h2
    · simp only [a, b, max_eq_right h1, min_eq_left h2]
      have : r - (x - s) = r + s - x := by ring
      rw [this]
      symm
      rw [min_eq_right (by linarith : r + s - x ≤ 2 * s),
          min_eq_right (by linarith : r + s - x ≤ 2 * r)]
    · simp only [a, b, max_eq_right h1, min_eq_right h2]
      have : x + s - (x - s) = 2 * s := by ring
      rw [this]
      symm
      rw [min_eq_left (by linarith : 2 * s ≤ r + s - x), min_eq_right (by linarith : 2 * s ≤ 2 * r)]
    · simp only [a, b, max_eq_left h1, min_eq_left h2]
      have : r - -r = 2 * r := by ring
      rw [this]
      symm
      rw [min_eq_left]
      exact le_min (by linarith) (by linarith)
    · simp only [a, b, max_eq_left h1, min_eq_right h2]
      have h0 : x = 0 := by linarith
      subst h0
      have hsr : s = r := by linarith
      subst hsr
      have h2s : s + s - 0 = 2 * s := by ring
      have h2s' : 0 + s - -s = 2 * s := by ring
      rw [h2s, h2s', min_self, min_self]
  · rw [abs_of_nonpos hx]
    rcases le_total (-r) (x - s) with h1 | h1 <;> rcases le_total r (x + s) with h2 | h2
    · simp only [a, b, max_eq_right h1, min_eq_left h2]
      have h0 : x = 0 := by linarith
      subst h0
      have hsr : s = r := by linarith
      subst hsr
      have h2s : s + s - -0 = 2 * s := by ring
      have h2s' : s - (0 - s) = 2 * s := by ring
      rw [h2s, h2s', min_self, min_self]
    · simp only [a, b, max_eq_right h1, min_eq_right h2]
      have : x + s - (x - s) = 2 * s := by ring
      rw [this]
      symm
      rw [min_eq_left (by linarith : 2 * s ≤ r + s - -x), min_eq_right (by linarith : 2 * s ≤ 2 * r)]
    · simp only [a, b, max_eq_left h1, min_eq_left h2]
      have : r - -r = 2 * r := by ring
      rw [this]
      symm
      rw [min_eq_left]
      exact le_min (by linarith) (by linarith)
    · simp only [a, b, max_eq_left h1, min_eq_right h2]
      have : x + s - -r = r + s - -x := by ring
      rw [this]
      symm
      rw [min_eq_right (by linarith : r + s - -x ≤ 2 * s),
          min_eq_right (by linarith : r + s - -x ≤ 2 * r)]

/-- **Step 1 (Wintner SU Closure):** The convolution of two bounded compactly supported SU
functions is SU. -/
theorem conv_isSU {g k : ℝ → ℝ} (hg_su : IsSU g) (hk_su : IsSU k)
    (hg_bc : IsBddCompact g) (hk_bc : IsBddCompact k) :
    IsSU (conv g k) := by
  obtain ⟨hmg, hnng, ⟨Mg, hMg, hleg⟩, ⟨Rg, hRg, hsuppg⟩⟩ := hg_bc
  obtain ⟨hmk, hnnk, ⟨Mk, hMk, hlek⟩, ⟨Rk, hRk, hsuppk⟩⟩ := hk_bc
  -- Express conv g k x as a double layer-cake integral of symmetric-interval convolutions
  have hrepr : ∀ x : ℝ, conv g k x =
      ∫ lam in Set.Ioc (0 : ℝ) Mg, ∫ mu in Set.Ioc (0 : ℝ) Mk,
        max 0 (min (2 * superlevelRadius g lam)
          (min (2 * superlevelRadius k mu)
            (superlevelRadius g lam + superlevelRadius k mu - |x|))) := by
    intro x
    -- First rewrite g t and k (x - t) by layerCake_real
    have h1 : conv g k x =
        ∫ t : ℝ, (∫ lam in Set.Ioc (0 : ℝ) Mg, if lam < g t then (1 : ℝ) else 0) *
                 (∫ mu in Set.Ioc (0 : ℝ) Mk, if mu < k (x - t) then (1 : ℝ) else 0) := by
      unfold conv
      congr 1; funext t
      rw [← layerCake_real (hnng t) (hleg t), ← layerCake_real (hnnk (x - t)) (hlek (x - t))]
    rw [h1]
    -- Pull integrals out by Fubini on compactly supported indicator functions
    have hstep1 : (∫ t : ℝ,
        (∫ lam in Set.Ioc (0 : ℝ) Mg, if lam < g t then (1 : ℝ) else 0) *
        (∫ mu in Set.Ioc (0 : ℝ) Mk, if mu < k (x - t) then (1 : ℝ) else 0)) =
      ∫ lam in Set.Ioc (0 : ℝ) Mg, ∫ t : ℝ,
        (if lam < g t then (1 : ℝ) else 0) *
        (∫ mu in Set.Ioc (0 : ℝ) Mk, if mu < k (x - t) then (1 : ℝ) else 0) := by
      have hpull : ∀ t : ℝ,
          (∫ lam in Set.Ioc (0 : ℝ) Mg, if lam < g t then (1 : ℝ) else 0) *
          (∫ mu in Set.Ioc (0 : ℝ) Mk, if mu < k (x - t) then (1 : ℝ) else 0) =
          ∫ lam in Set.Ioc (0 : ℝ) Mg,
            (if lam < g t then (1 : ℝ) else 0) *
            (∫ mu in Set.Ioc (0 : ℝ) Mk, if mu < k (x - t) then (1 : ℝ) else 0) :=
        fun t => (integral_mul_const _ _).symm
      simp_rw [hpull]
      -- Integrability on volume × (volume.restrict (Ioc 0 Mg))
      let Φ : ℝ × ℝ → ℝ := fun p =>
        (if p.2 < g p.1 then (1 : ℝ) else 0) * k (x - p.1)
      have hΦ_eq : ∀ t lam : ℝ,
          (if lam < g t then (1 : ℝ) else 0) *
          (∫ mu in Set.Ioc (0 : ℝ) Mk, if mu < k (x - t) then (1 : ℝ) else 0) = Φ (t, lam) := by
        intro t lam; dsimp [Φ]; rw [← layerCake_real (hnnk (x - t)) (hlek (x - t))]
      simp_rw [hΦ_eq]
      have hΦ_meas : Measurable Φ :=
        (Measurable.ite (measurableSet_lt measurable_snd (hmg.comp measurable_fst))
          measurable_const measurable_const).mul
          (hmk.comp (measurable_const.sub measurable_fst))
      let B1 : Set (ℝ × ℝ) := Set.Icc (-Rg) Rg ×ˢ Set.univ
      have hB1_meas : MeasurableSet B1 := measurableSet_Icc.prod MeasurableSet.univ
      have hB1_fin : (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mg))) B1 < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Icc_lt_top (by simp)
      have hΦ_supp : ∀ p : ℝ × ℝ, p.2 ∈ Set.Ioc (0 : ℝ) Mg → p ∉ B1 → Φ p = 0 := by
        intro p hp2 hpB
        have ht : Rg < |p.1| := by
          simp only [B1, Set.mem_prod, Set.mem_univ, and_true, Set.mem_Icc, not_and_or,
            not_le] at hpB
          rcases hpB with ha | hb
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hgt : g p.1 = 0 := hsuppg p.1 ht
        have hnot : ¬(p.2 < g p.1) := by linarith [hp2.1]
        simp [Φ, hnot]
      have hΦ_int : Integrable Φ (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mg))) := by
        have hbound : Integrable (Set.indicator B1 (fun _ : ℝ × ℝ => Mk))
            (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mg))) :=
          (integrableOn_const (C := Mk) (hs := hB1_fin.ne)).integrable_indicator hB1_meas
        refine hbound.mono' hΦ_meas.aestronglyMeasurable ?_
        have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mg))),
            p.2 ∈ Set.Ioc (0 : ℝ) Mg := by
          rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)]
          exact ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioc
        filter_upwards [hae] with p hp2
        by_cases hpB : p ∈ B1
        · simp only [Set.indicator, hpB, ↓reduceIte, Φ]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hnnk _))]
          split_ifs
          · simpa using hlek (x - p.1)
          · simpa using hMk
        · simp only [Set.indicator, hpB, ↓reduceIte, hΦ_supp p hp2 hpB, norm_zero, le_rfl]
      exact integral_integral_swap hΦ_int
    rw [hstep1]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro lam hlam
    -- Now swap ∫ t and ∫ mu in Ioc 0 Mk
    have hpull2 : ∀ t : ℝ,
        (if lam < g t then (1 : ℝ) else 0) *
        (∫ mu in Set.Ioc (0 : ℝ) Mk, if mu < k (x - t) then (1 : ℝ) else 0) =
        ∫ mu in Set.Ioc (0 : ℝ) Mk,
          (if lam < g t then (1 : ℝ) else 0) * (if mu < k (x - t) then (1 : ℝ) else 0) :=
      fun t => (integral_const_mul _ _).symm
    simp_rw [hpull2]
    let Ψ : ℝ × ℝ → ℝ := fun p =>
      (if lam < g p.1 then (1 : ℝ) else 0) * (if p.2 < k (x - p.1) then (1 : ℝ) else 0)
    have hΨ_meas : Measurable Ψ :=
      (Measurable.ite (measurableSet_lt measurable_const (hmg.comp measurable_fst))
        measurable_const measurable_const).mul
      (Measurable.ite (measurableSet_lt measurable_snd (hmk.comp (measurable_const.sub measurable_fst)))
        measurable_const measurable_const)
    let B2 : Set (ℝ × ℝ) := Set.Icc (-Rg) Rg ×ˢ Set.univ
    have hB2_meas : MeasurableSet B2 := measurableSet_Icc.prod MeasurableSet.univ
    have hB2_fin : (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mk))) B2 < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top (by simp)
    have hΨ_int : Integrable Ψ (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mk))) := by
      have hbound : Integrable (Set.indicator B2 (fun _ : ℝ × ℝ => (1 : ℝ)))
          (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mk))) :=
        (integrableOn_const (C := (1 : ℝ)) (hs := hB2_fin.ne)).integrable_indicator hB2_meas
      refine hbound.mono' hΨ_meas.aestronglyMeasurable ?_
      filter_upwards with p
      by_cases hpB : p ∈ B2
      · simp only [Set.indicator, hpB, ↓reduceIte, Ψ]
        rw [Real.norm_eq_abs]; split_ifs <;> norm_num
      · simp only [Set.indicator, hpB, ↓reduceIte, Ψ]
        have ht : Rg < |p.1| := by
          simp only [B2, Set.mem_prod, Set.mem_univ, and_true, Set.mem_Icc, not_and_or,
            not_le] at hpB
          rcases hpB with ha | hb
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hnot : ¬(lam < g p.1) := by rw [hsuppg p.1 ht]; linarith [hlam.1]
        simp [hnot]
    rw [integral_integral_swap hΨ_int]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro mu hmu
    have hae1 := su_superlevel_ae hg_su hRg hsuppg hlam.1
    have hae2 := su_superlevel_ae hk_su hRk hsuppk hmu.1
    have hae2_shift : (fun t : ℝ => if mu < k (x - t) then (1 : ℝ) else 0) =ᵐ[volume]
        (fun t : ℝ => if |x - t| ≤ superlevelRadius k mu then (1 : ℝ) else 0) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hae2
    have hconv_eq : (∫ t : ℝ, (if lam < g t then (1 : ℝ) else 0) *
        (if mu < k (x - t) then (1 : ℝ) else 0)) =
      conv (fun t => if |t| ≤ superlevelRadius g lam then (1 : ℝ) else 0)
           (fun t => if |t| ≤ superlevelRadius k mu then (1 : ℝ) else 0) x := by
      unfold conv
      apply integral_congr_ae
      filter_upwards [hae1, hae2_shift] with t ht1 ht2
      rw [ht1, ht2]
    dsimp only
    rw [hconv_eq, conv_symm_interval (superlevelRadius_nonneg hRg hsuppg hlam.1).1
        (superlevelRadius_nonneg hRk hsuppk hmu.1).1]
  -- Now SU properties are immediate from hrepr!
  refine ⟨fun x => integral_nonneg (fun t => mul_nonneg (hnng t) (hnnk (x - t))), ?_, ?_⟩
  · intro x
    rw [hrepr (-x), hrepr x]
    simp [abs_neg]
  · intro x y hxy
    rw [hrepr x, hrepr y]
    have hpt : ∀ lam ∈ Set.Ioc (0 : ℝ) Mg, ∀ mu ∈ Set.Ioc (0 : ℝ) Mk,
        max 0 (min (2 * superlevelRadius g lam)
          (min (2 * superlevelRadius k mu)
            (superlevelRadius g lam + superlevelRadius k mu - |y|))) ≤
        max 0 (min (2 * superlevelRadius g lam)
          (min (2 * superlevelRadius k mu)
            (superlevelRadius g lam + superlevelRadius k mu - |x|))) := by
      intro lam _ mu _
      exact max_le_max_left 0 (min_le_min_left _ (min_le_min_left _ (by linarith)))
    -- Clamp superlevelRadius at lam ≤ 0 to obtain a globally antitone (hence measurable) version!
    let ρk : ℝ → ℝ := fun mu => if mu ≤ 0 then Rk else superlevelRadius k mu
    have hanti_ρk : Antitone ρk := by
      intro a b hab
      dsimp only [ρk]
      by_cases ha : a ≤ 0
      · rw [ite_eq_left ha]
        by_cases hb : b ≤ 0
        · rw [ite_eq_left hb]
        · rw [ite_eq_right hb]
          exact (superlevelRadius_nonneg hRk hsuppk (lt_of_not_ge hb)).2
      · have ha' : 0 < a := lt_of_not_ge ha
        have hb' : 0 < b := lt_of_lt_of_le ha' hab
        rw [ite_eq_right ha, ite_eq_right (not_le.2 hb')]
        unfold superlevelRadius
        have hbdd_a : BddAbove {z : ℝ | 0 ≤ z ∧ a < k z} := by
          refine ⟨Rk, fun z hz => ?_⟩
          by_contra hgt; push Not at hgt
          have := hsuppk z (by rw [abs_of_nonneg hz.1]; exact hgt)
          linarith [ha', hz.2]
        by_cases hne : {z : ℝ | 0 ≤ z ∧ b < k z}.Nonempty
        · exact csSup_le_csSup hbdd_a hne (fun z hz => ⟨hz.1, lt_of_le_of_lt hab hz.2⟩)
        · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
          exact (superlevelRadius_nonneg hRk hsuppk ha').1
    have hmk_r : AEMeasurable (superlevelRadius k) (volume.restrict (Set.Ioc (0 : ℝ) Mk)) :=
      (hanti_ρk.measurable.aemeasurable).congr
        (ae_restrict_of_forall_mem measurableSet_Ioc (fun mu hmu => by
          dsimp only [ρk]; rw [ite_eq_right (not_le.2 hmu.1)]))
    have hint_inner : ∀ (z : ℝ) (lam : ℝ), lam ∈ Set.Ioc (0 : ℝ) Mg →
        IntegrableOn (fun mu => max 0 (min (2 * superlevelRadius g lam)
          (min (2 * superlevelRadius k mu)
            (superlevelRadius g lam + superlevelRadius k mu - |z|))))
          (Set.Ioc (0 : ℝ) Mk) volume := by
      intro z lam hlam
      have hmeas_in : AEMeasurable (fun mu => max 0 (min (2 * superlevelRadius g lam)
          (min (2 * superlevelRadius k mu)
            (superlevelRadius g lam + superlevelRadius k mu - |z|))))
          (volume.restrict (Set.Ioc (0 : ℝ) Mk)) :=
        aemeasurable_const.max (aemeasurable_const.min ((aemeasurable_const.mul hmk_r).min
          ((aemeasurable_const.add hmk_r).sub aemeasurable_const)))
      refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas_in.aestronglyMeasurable (2 * Rg) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with mu _
      have hnn : 0 ≤ max 0 (min (2 * superlevelRadius g lam)
          (min (2 * superlevelRadius k mu)
            (superlevelRadius g lam + superlevelRadius k mu - |z|))) := le_max_left _ _
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have hρg := (superlevelRadius_nonneg hRg hsuppg hlam.1).2
      exact max_le (by positivity) ((min_le_left _ _).trans (by linarith))
    have hint_outer : ∀ (z : ℝ),
        IntegrableOn (fun lam => ∫ mu in Set.Ioc (0 : ℝ) Mk, max 0 (min (2 * superlevelRadius g lam)
          (min (2 * superlevelRadius k mu)
            (superlevelRadius g lam + superlevelRadius k mu - |z|))))
          (Set.Ioc (0 : ℝ) Mg) volume := by
      intro z
      -- Use the fact that this function equals ∫ t, 1[lam < g t] * k (x - t), which is measurable and bounded by 2 * Rg * Mk
      have hae_eq : ∀ lam ∈ Set.Ioc (0 : ℝ) Mg,
          (∫ mu in Set.Ioc (0 : ℝ) Mk, max 0 (min (2 * superlevelRadius g lam)
            (min (2 * superlevelRadius k mu)
              (superlevelRadius g lam + superlevelRadius k mu - |z|)))) =
          ∫ t : ℝ, (if lam < g t then (1 : ℝ) else 0) * k (z - t) := by
        intro lam hlam
        -- By the exact same Fubini step in reverse:
        have hpull : ∀ t : ℝ, (if lam < g t then (1 : ℝ) else 0) * k (z - t) =
            ∫ mu in Set.Ioc (0 : ℝ) Mk,
              (if lam < g t then (1 : ℝ) else 0) * (if mu < k (z - t) then (1 : ℝ) else 0) := by
          intro t
          conv_lhs => rw [layerCake_real (hnnk (z - t)) (hlek (z - t))]
          rw [integral_const_mul]
        simp_rw [hpull]
        let Ψ : ℝ × ℝ → ℝ := fun p =>
          (if lam < g p.1 then (1 : ℝ) else 0) * (if p.2 < k (z - p.1) then (1 : ℝ) else 0)
        have hΨ_meas : Measurable Ψ :=
          (Measurable.ite (measurableSet_lt measurable_const (hmg.comp measurable_fst))
            measurable_const measurable_const).mul
          (Measurable.ite (measurableSet_lt measurable_snd (hmk.comp (measurable_const.sub measurable_fst)))
            measurable_const measurable_const)
        let B2 : Set (ℝ × ℝ) := Set.Icc (-Rg) Rg ×ˢ Set.univ
        have hB2_meas : MeasurableSet B2 := measurableSet_Icc.prod MeasurableSet.univ
        have hB2_fin : (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mk))) B2 < ⊤ := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Icc_lt_top (by simp)
        have hΨ_int : Integrable Ψ (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mk))) := by
          have hbound : Integrable (Set.indicator B2 (fun _ : ℝ × ℝ => (1 : ℝ)))
              (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mk))) :=
            (integrableOn_const (C := (1 : ℝ)) (hs := hB2_fin.ne)).integrable_indicator hB2_meas
          refine hbound.mono' hΨ_meas.aestronglyMeasurable ?_
          filter_upwards with p
          by_cases hpB : p ∈ B2
          · simp only [Set.indicator, hpB, ↓reduceIte, Ψ]
            rw [Real.norm_eq_abs]; split_ifs <;> norm_num
          · simp only [Set.indicator, hpB, ↓reduceIte, Ψ]
            have ht : Rg < |p.1| := by
              simp only [B2, Set.mem_prod, Set.mem_univ, and_true, Set.mem_Icc, not_and_or,
                not_le] at hpB
              rcases hpB with ha | hb
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            have hnot : ¬(lam < g p.1) := by rw [hsuppg p.1 ht]; linarith [hlam.1]
            simp [hnot]
        rw [integral_integral_swap hΨ_int]
        apply setIntegral_congr_fun measurableSet_Ioc
        intro mu hmu
        have hae1 := su_superlevel_ae hg_su hRg hsuppg hlam.1
        have hae2 := su_superlevel_ae hk_su hRk hsuppk hmu.1
        have hae2_shift : (fun t : ℝ => if mu < k (z - t) then (1 : ℝ) else 0) =ᵐ[volume]
            (fun t : ℝ => if |z - t| ≤ superlevelRadius k mu then (1 : ℝ) else 0) :=
          (Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae_eq_comp hae2
        symm
        calc ∫ t : ℝ, (if lam < g t then (1 : ℝ) else 0) * (if mu < k (z - t) then (1 : ℝ) else 0)
            = conv (fun t => if |t| ≤ superlevelRadius g lam then (1 : ℝ) else 0)
                   (fun t => if |t| ≤ superlevelRadius k mu then (1 : ℝ) else 0) z := by
              unfold conv; apply integral_congr_ae
              filter_upwards [hae1, hae2_shift] with t ht1 ht2
              rw [ht1, ht2]
          _ = _ := conv_symm_interval (superlevelRadius_nonneg hRg hsuppg hlam.1).1
                (superlevelRadius_nonneg hRk hsuppk hmu.1).1 z
      have hmeas_rhs : Measurable (fun lam : ℝ => ∫ t : ℝ, (if lam < g t then (1 : ℝ) else 0) * k (z - t)) := by
        have hp : Measurable (fun p : ℝ × ℝ => (if p.1 < g p.2 then (1 : ℝ) else 0) * k (z - p.2)) :=
          (Measurable.ite (measurableSet_lt measurable_fst (hmg.comp measurable_snd))
            measurable_const measurable_const).mul (hmk.comp (measurable_const.sub measurable_snd))
        exact hp.stronglyMeasurable.integral_prod_right'.measurable
      have hint_rhs : IntegrableOn (fun lam : ℝ => ∫ t : ℝ, (if lam < g t then (1 : ℝ) else 0) * k (z - t))
          (Set.Ioc (0 : ℝ) Mg) volume := by
        refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas_rhs.aestronglyMeasurable (2 * Rg * Mk) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with lam hlam
        have hnn : 0 ≤ ∫ t : ℝ, (if lam < g t then (1 : ℝ) else 0) * k (z - t) :=
          integral_nonneg (fun t => mul_nonneg (by split_ifs <;> norm_num) (hnnk _))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hle_ind : ∀ t : ℝ, (if lam < g t then (1 : ℝ) else 0) * k (z - t) ≤
            Set.indicator (Set.Icc (-Rg) Rg) (fun _ => Mk) t := fun t => by
          by_cases ht : t ∈ Set.Icc (-Rg) Rg
          · simp only [Set.indicator, ht, ↓reduceIte]
            split_ifs
            · simpa using hlek (z - t)
            · simpa using hMk
          · simp only [Set.indicator, ht, ↓reduceIte]
            have hgt : Rg < |t| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
              rcases ht with ha | hb
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            have hnot : ¬(lam < g t) := by rw [hsuppg t hgt]; linarith [hlam.1]
            simp [hnot]
        have hint_ind : Integrable (Set.indicator (Set.Icc (-Rg) Rg) (fun _ : ℝ => Mk)) volume :=
          (integrableOn_const (C := Mk) (hs := measure_Icc_lt_top.ne)).integrable_indicator
            measurableSet_Icc
        have hint_f : Integrable (fun t : ℝ => (if lam < g t then (1 : ℝ) else 0) * k (z - t)) volume :=
          hint_ind.mono' ((Measurable.ite (measurableSet_lt measurable_const hmg)
            measurable_const measurable_const).mul
            (hmk.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
            (ae_of_all _ fun t => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by split_ifs <;> norm_num) (hnnk _))]
              exact hle_ind t)
        calc ∫ t : ℝ, (if lam < g t then (1 : ℝ) else 0) * k (z - t)
            ≤ ∫ t : ℝ, Set.indicator (Set.Icc (-Rg) Rg) (fun _ => Mk) t :=
              integral_mono hint_f hint_ind hle_ind
          _ = 2 * Rg * Mk := by
              rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
                  Real.volume_real_Icc_of_le (by linarith)]; ring
      exact hint_rhs.congr_fun (fun lam hlam => (hae_eq lam hlam).symm) measurableSet_Ioc
    exact setIntegral_mono_on (hint_outer y) (hint_outer x) measurableSet_Ioc (fun lam hlam =>
      setIntegral_mono_on (hint_inner y lam hlam) (hint_inner x lam hlam) measurableSet_Ioc
        (fun mu hmu => hpt lam hlam mu hmu))

theorem densityList_isSU :
    ∀ {as : List ℝ}, as ≠ [] → (∀ a ∈ as, 0 < a) → IsSU (densityList as)
  | [], hne, _ => (hne rfl).elim
  | [a], _, hpos => unifDensity_isSU (hpos a (by simp))
  | a :: b :: rest, _, hpos => by
    unfold densityList
    exact conv_isSU
      (unifDensity_isSU (hpos a (by simp)))
      (densityList_isSU (List.cons_ne_nil b rest) (fun w hw => hpos w (List.mem_cons_of_mem a hw)))
      (unifDensity_isBddCompact (hpos a (by simp)))
      (densityList_isBddCompact (List.cons_ne_nil b rest) (fun w hw => hpos w (List.mem_cons_of_mem a hw)))

theorem densityList_le_zero {as : List ℝ} (hne : as ≠ []) (hpos : ∀ a ∈ as, 0 < a) (y : ℝ) :
    densityList as y ≤ densityList as 0 := by
  have hsu := densityList_isSU hne hpos
  exact hsu.2.2 0 y (by simp)

/-! ### Step 2: Two-Weight Robin Hood Transfer -/

/-- Exact trapezoid density of `b U₁ + c U₂` for `b ≥ c > 0`. -/
lemma twoWeight_density_eq {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hcb : c ≤ b) (y : ℝ) :
    densityList [b, c] y = max 0 (min c ((b + c) / 2 - |y|)) / (b * c) := by
  simp only [densityList, conv, unifDensity]
  have hpt : ∀ t : ℝ,
      (if |t| ≤ b / 2 then 1 / b else 0) * (if |y - t| ≤ c / 2 then 1 / c else 0) =
      ((if |t| ≤ b / 2 then (1 : ℝ) else 0) * (if |y - t| ≤ c / 2 then (1 : ℝ) else 0)) / (b * c) := by
    intro t; split_ifs <;> ring
  simp_rw [hpt, integral_div]
  have hconv := conv_symm_interval (r := b / 2) (s := c / 2) (by positivity) (by positivity) y
  unfold conv at hconv
  rw [hconv]
  have e1 : 2 * (b / 2) = b := by ring
  have e2 : 2 * (c / 2) = c := by ring
  have e3 : b / 2 + c / 2 = (b + c) / 2 := by ring
  rw [e1, e2, e3]
  congr 2
  exact min_eq_right (le_trans (min_le_left _ _) hcb)

/-- For `b ≥ c > 0` and `x ≥ 0`, exact central probability `P(|b U₁ + c U₂| ≤ x)` (CDF of
`|b U₁ + c U₂|`): `∫ y in (-x)..x, densityList [b, c] y = twoWeightCdf (b + c) ((b - c) / 2) x`. -/
theorem integral_twoWeightDensity {b c x : ℝ} (hc : 0 < c) (hcb : c ≤ b) (hx : 0 ≤ x) :
    ∫ y in (-x)..x, densityList [b, c] y = twoWeightCdf (b + c) ((b - c) / 2) x := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  set s := b + c
  set δ := (b - c) / 2
  have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  have hδs : δ < s / 2 := by dsimp [δ, s]; linarith
  have hbc_eq : b * c = s ^ 2 / 4 - δ ^ 2 := by dsimp [s, δ]; ring
  have hb_eq : b = s / 2 + δ := by dsimp [s, δ]; ring
  -- Evenness: ∫_{-x}^x f = 2 * ∫_0^x f
  have hsu := densityList_isSU (List.cons_ne_nil b [c]) (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)
  have hcont : Continuous (densityList [b, c]) := by
    have heq : densityList [b, c] = fun y => max 0 (min c ((b + c) / 2 - |y|)) / (b * c) :=
      funext (twoWeight_density_eq hb hc hcb)
    rw [heq]
    exact (continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))).div_const _
  have heven : ∫ y in (-x)..x, densityList [b, c] y = 2 * ∫ y in (0 : ℝ)..x, densityList [b, c] y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-x) 0) (hcont.intervalIntegrable 0 x)]
    have hrefl : ∫ y in (-x)..(0 : ℝ), densityList [b, c] y =
        ∫ y in (0 : ℝ)..x, densityList [b, c] y := by
      have h := intervalIntegral.integral_comp_neg (f := densityList [b, c]) (a := (0 : ℝ)) (b := x)
      simp only [neg_zero] at h
      rw [← h]
      apply intervalIntegral.integral_congr
      intro y _; exact hsu.2.1 y
    rw [hrefl]; ring
  rw [heven]
  -- Evaluate 2 * ∫_0^x densityList [b, c] y in the 3 regions
  have hd_pos : ∀ y : ℝ, 0 ≤ y → densityList [b, c] y =
      if y ≤ δ then 1 / b
      else if y ≤ s / 2 then (s / 2 - y) / (b * c)
      else 0 := by
    intro y hy
    rw [twoWeight_density_eq hb hc hcb, abs_of_nonneg hy]
    split_ifs with h1 h2
    · have hmin : min c ((b + c) / 2 - y) = c := min_eq_left (by dsimp [δ] at h1; linarith)
      rw [hmin, max_eq_right hc.le]; field_simp
    · have hmin : min c ((b + c) / 2 - y) = s / 2 - y := min_eq_right (by dsimp [δ, s] at h1 ⊢; linarith)
      rw [hmin, max_eq_right (by linarith)]
    · have hmin : min c ((b + c) / 2 - y) ≤ 0 := le_trans (min_le_right _ _) (by dsimp [s] at h2; linarith)
      rw [max_eq_left hmin, zero_div]
  have hint_0_δ : ∀ u : ℝ, 0 ≤ u → u ≤ δ → ∫ y in (0 : ℝ)..u, densityList [b, c] y = u / b := by
    intro u hu0 huδ
    have hcongr : ∫ y in (0 : ℝ)..u, densityList [b, c] y = ∫ _ in (0 : ℝ)..u, (1 / b) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hu0] at hy
      rw [hd_pos y hy.1, ite_eq_left (hy.2.trans huδ)]
    rw [hcongr]; simp [div_eq_mul_inv, mul_comm]
  have hint_δ_u : ∀ u : ℝ, δ ≤ u → u ≤ s / 2 →
      ∫ y in δ..u, densityList [b, c] y = ((s / 2 - δ) ^ 2 - (s / 2 - u) ^ 2) / (2 * (b * c)) := by
    intro u hδu hus
    have hcongr : ∫ y in δ..u, densityList [b, c] y = ∫ y in δ..u, (s / 2 - y) / (b * c) := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le hδu] at hy
      rw [hd_pos y (hδ0.trans hy.1)]
      by_cases hyδ : y ≤ δ
      · have hyeq : y = δ := le_antisymm hyδ hy.1
        subst hyeq
        rw [ite_eq_left le_rfl]
        have : s / 2 - δ = c := by dsimp [s, δ]; ring
        dsimp only; rw [this]; field_simp
      · rw [ite_eq_right hyδ, ite_eq_left (hy.2.trans hus)]
    rw [hcongr, intervalIntegral.integral_div]
    have hlin : ∫ y in δ..u, (s / 2 - y) = ((s / 2 - δ) ^ 2 - (s / 2 - u) ^ 2) / 2 := by
      have hid : IntervalIntegrable (fun y : ℝ => y) volume δ u :=
        continuous_id.intervalIntegrable δ u
      rw [intervalIntegral.integral_sub intervalIntegrable_const hid,
          intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul]; ring
    rw [hlin]; ring
  unfold twoWeightCdf
  split_ifs with h1 h2
  · rw [hint_0_δ x hx h1, hb_eq]; ring
  · have hδx : δ ≤ x := le_of_not_ge h1
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ x),
        hint_0_δ δ hδ0 le_rfl, hint_δ_u x hδx h2]
    have hbc_ne : b * c ≠ 0 := ne_of_gt (mul_pos hb hc)
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have hsd : s / 2 - δ = c := by dsimp [s, δ]; ring
    rw [← hbc_eq, hsd]
    field_simp
    have hcb_eq : 2 * δ + c = b := by dsimp [δ]; ring
    nlinarith
  · have hxs : s / 2 ≤ x := le_of_not_ge h2
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 (s / 2)) (hcont.intervalIntegrable (s / 2) x)]
    have hzero : ∫ y in (s / 2)..x, densityList [b, c] y = 0 := by
      have hcongr : ∫ y in (s / 2)..x, densityList [b, c] y = ∫ _ in (s / 2)..x, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [Set.uIcc_of_le hxs] at hy
        rw [hd_pos y (by linarith [hy.1])]
        have hnot1 : ¬(y ≤ δ) := by linarith [hy.1]
        rw [ite_eq_right hnot1]
        by_cases hys : y ≤ s / 2
        · have heq : y = s / 2 := le_antisymm hys hy.1
          subst heq; simp
        · rw [ite_eq_right hys]
      rw [hcongr]; simp
    rw [hzero, add_zero, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ (s / 2)),
        hint_0_δ δ hδ0 le_rfl, hint_δ_u (s / 2) hδs.le le_rfl]
    have hbc_ne : b * c ≠ 0 := ne_of_gt (mul_pos hb hc)
    have hb_ne : b ≠ 0 := ne_of_gt hb
    have hsd : s / 2 - δ = c := by dsimp [s, δ]; ring
    rw [hsd]
    field_simp
    have hcb_eq : 2 * δ + c = b := by dsimp [δ]; ring
    nlinarith

/-- **Step 2 (Robin Hood Monotonicity):** For fixed `s > 0` and `x ≥ 0`, `twoWeightCdf s δ x`
is non-increasing in `δ ∈ [0, s / 2)`. -/
theorem twoWeightCdf_antitone {s δ' δ x : ℝ} (hs : 0 < s) (hx : 0 ≤ x)
    (hδ' : 0 ≤ δ') (hδle : δ' ≤ δ) (hδs : δ < s / 2) :
    twoWeightCdf s δ x ≤ twoWeightCdf s δ' x := by
  have hd1 : 0 < s / 2 + δ' := by linarith
  have hd2 : 0 < s / 2 + δ := by linarith
  have hq1 : 0 < s ^ 2 / 4 - δ ^ 2 := by nlinarith
  have hq2 : 0 < s ^ 2 / 4 - δ' ^ 2 := by nlinarith
  unfold twoWeightCdf
  split_ifs with h1 h2 h3 h4 h5 h6
  · -- x ≤ δ and x ≤ δ'
    exact div_le_div_of_nonneg_left (by linarith) hd1 (by linarith)
  · -- x ≤ δ, δ' < x ≤ s / 2
    have hmid : 2 * x / (s / 2 + δ) ≤ 2 * x / (s / 2 + x) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have hbridge : 2 * x / (s / 2 + x) = 1 - (s / 2 - x) ^ 2 / (s ^ 2 / 4 - x ^ 2) := by
      have hne1 : s / 2 + x ≠ 0 := by linarith
      have hne3 : s / 2 - x ≠ 0 := by linarith
      rw [show s ^ 2 / 4 - x ^ 2 = (s / 2 - x) * (s / 2 + x) by ring]
      field_simp [hne1, hne3]; ring
    have hsq_le : s ^ 2 / 4 - x ^ 2 ≤ s ^ 2 / 4 - δ' ^ 2 := by nlinarith
    have hden_pos : 0 < s ^ 2 / 4 - x ^ 2 := by
      have : x < s / 2 := lt_of_le_of_lt h1 hδs; nlinarith
    have hdiv : (s / 2 - x) ^ 2 / (s ^ 2 / 4 - δ' ^ 2) ≤ (s / 2 - x) ^ 2 / (s ^ 2 / 4 - x ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hsq_le
    linarith
  · -- x ≤ δ and x > s / 2: impossible
    linarith
  · -- δ < x and x ≤ δ': impossible
    linarith
  · -- δ < x ≤ s / 2 and δ' < x ≤ s / 2
    have hsq_le : s ^ 2 / 4 - δ ^ 2 ≤ s ^ 2 / 4 - δ' ^ 2 := by nlinarith
    have hdiv : (s / 2 - x) ^ 2 / (s ^ 2 / 4 - δ' ^ 2) ≤ (s / 2 - x) ^ 2 / (s ^ 2 / 4 - δ ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hq1 hsq_le
    linarith
  · -- δ < x ≤ s / 2 and x > s / 2: impossible
    linarith
  · -- x > s / 2 both sides: 1 ≤ 1
    exact le_rfl

/-! ### Step 3 & Step 4: Robin Hood Transfer and Reaching `e / d` -/

/-- **Step 3 (Transfer Never Lowers Central Density):**
For `b ≥ c > 0`, `0 ≤ ε ≤ (b - c) / 2`, and positive weights `rest`,
`densityList (b :: c :: rest) 0 ≤ densityList ((b - ε) :: (c + ε) :: rest) 0`. -/
theorem transfer_central_le {b c ε : ℝ} (hc : 0 < c) (hcb : c ≤ b)
    (hε0 : 0 ≤ ε) (hε : ε ≤ (b - c) / 2) (rest : List ℝ) (hrest : ∀ w ∈ rest, 0 < w) :
    densityList (b :: c :: rest) 0 ≤ densityList ((b - ε) :: (c + ε) :: rest) 0 := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have hc' : 0 < c + ε := by linarith
  have hcb' : c + ε ≤ b - ε := by linarith
  have hb' : 0 < b - ε := lt_of_lt_of_le hc' hcb'
  cases rest with
  | nil =>
    rw [twoWeight_density_eq hb hc hcb 0, twoWeight_density_eq hb' hc' hcb' 0]
    simp only [abs_zero, sub_zero]
    have h1 : min c ((b + c) / 2) = c := min_eq_left (by linarith)
    have h2 : min (c + ε) ((b - ε + (c + ε)) / 2) = c + ε := min_eq_left (by linarith)
    rw [h1, h2, max_eq_right hc.le, max_eq_right hc'.le]
    have e1 : c / (b * c) = 1 / b := by field_simp
    have e2 : (c + ε) / ((b - ε) * (c + ε)) = 1 / (b - ε) := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_left zero_le_one hb' (by linarith)
  | cons d rest' =>
    set r := densityList (d :: rest')
    have hr_bc : IsBddCompact r := densityList_isBddCompact (List.cons_ne_nil d rest') hrest
    have hr_su : IsSU r := densityList_isSU (List.cons_ne_nil d rest') hrest
    have ⟨hmr, hnnr, ⟨Mr, hMr, hler⟩, ⟨Rr, hRr, hsuppr⟩⟩ := hr_bc
    -- Express densityList (b1 :: c1 :: d :: rest') 0 as ∫ lam in Ioc 0 Mr, twoWeightCdf (b1+c1) ((b1-c1)/2) (ρ(r, lam))
    have hformula : ∀ {b1 c1 : ℝ}, 0 < c1 → c1 ≤ b1 →
        densityList (b1 :: c1 :: d :: rest') 0 =
          ∫ lam in Set.Ioc (0 : ℝ) Mr,
            twoWeightCdf (b1 + c1) ((b1 - c1) / 2) (superlevelRadius r lam) := by
      intro b1 c1 hc1 hcb1
      have hb1 : 0 < b1 := lt_of_lt_of_le hc1 hcb1
      rw [densityList_cons_cons, densityList_cons_cons,
          ← conv_assoc (unifDensity_isBddCompact hb1) (unifDensity_isBddCompact hc1) hr_bc]
      change conv (densityList [b1, c1]) r 0 = _
      unfold conv
      have hsymm : ∀ y : ℝ, densityList [b1, c1] y * r (0 - y) = densityList [b1, c1] y * r y := by
        intro y; rw [zero_sub, hr_su.2.1]
      simp_rw [hsymm]
      have hpull : ∀ y : ℝ, densityList [b1, c1] y * r y =
          ∫ lam in Set.Ioc (0 : ℝ) Mr, densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0) := by
        intro y
        conv_lhs => rw [layerCake_real (hnnr y) (hler y)]
        rw [integral_const_mul]
      simp_rw [hpull]
      have h2_bc := densityList_isBddCompact (as := [b1, c1]) (by simp)
        (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> assumption)
      obtain ⟨hm2, hnn2, ⟨M2, hM2, hle2⟩, ⟨R2, hR2, hsupp2⟩⟩ := h2_bc
      let Φ : ℝ × ℝ → ℝ := fun p => densityList [b1, c1] p.1 * (if p.2 < r p.1 then (1 : ℝ) else 0)
      have hΦ_meas : Measurable Φ :=
        (hm2.comp measurable_fst).mul
          (Measurable.ite (measurableSet_lt measurable_snd (hmr.comp measurable_fst))
            measurable_const measurable_const)
      let B : Set (ℝ × ℝ) := Set.Icc (-R2) R2 ×ˢ Set.univ
      have hB_meas : MeasurableSet B := measurableSet_Icc.prod MeasurableSet.univ
      have hB_fin : (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mr))) B < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Icc_lt_top (by simp)
      have hΦ_int : Integrable Φ (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mr))) := by
        have hbound : Integrable (Set.indicator B (fun _ : ℝ × ℝ => M2))
            (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) Mr))) :=
          (integrableOn_const (C := M2) (hs := hB_fin.ne)).integrable_indicator hB_meas
        refine hbound.mono' hΦ_meas.aestronglyMeasurable ?_
        filter_upwards with p
        by_cases hpB : p ∈ B
        · simp only [Set.indicator, hpB, ↓reduceIte, Φ]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn2 p.1) (by split_ifs <;> norm_num))]
          split_ifs
          · simpa using hle2 p.1
          · simpa using hM2
        · simp only [Set.indicator, hpB, ↓reduceIte, Φ]
          have ht : R2 < |p.1| := by
            simp only [B, Set.mem_prod, Set.mem_univ, and_true, Set.mem_Icc, not_and_or,
              not_le] at hpB
            rcases hpB with ha | hb
            · rw [abs_of_neg (by linarith)]; linarith
            · rw [abs_of_pos (by linarith)]; linarith
          rw [hsupp2 p.1 ht, zero_mul, norm_zero]
      rw [integral_integral_swap hΦ_int]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro lam hlam
      set ρ := superlevelRadius r lam
      have hρ_nn : 0 ≤ ρ := (superlevelRadius_nonneg hRr hsuppr hlam.1).1
      have hae := su_superlevel_ae hr_su hRr hsuppr hlam.1
      have heq1 : (∫ y : ℝ, densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0)) =
          ∫ y : ℝ, Set.indicator (Set.Icc (-ρ) ρ) (densityList [b1, c1]) y := by
        apply integral_congr_ae
        filter_upwards [hae] with y hy
        change (if lam < r y then (1 : ℝ) else 0) = if |y| ≤ ρ then (1 : ℝ) else 0 at hy
        rw [hy]
        have hiff : |y| ≤ ρ ↔ y ∈ Set.Icc (-ρ) ρ := abs_le
        by_cases hmem : |y| ≤ ρ
        · simp [Set.indicator, hmem, hiff.1 hmem]
        · simp [Set.indicator, hmem, mt hiff.2 hmem]
      dsimp only
      rw [heq1, integral_indicator measurableSet_Icc,
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
          ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ),
          integral_twoWeightDensity hc1 hcb1 hρ_nn]
    rw [hformula hc hcb, hformula hc' hcb']
    have hint_cdf : ∀ {b1 c1 : ℝ}, 0 < c1 → c1 ≤ b1 →
        IntegrableOn (fun lam => twoWeightCdf (b1 + c1) ((b1 - c1) / 2) (superlevelRadius r lam))
          (Set.Ioc (0 : ℝ) Mr) volume := by
      intro b1 c1 hc1 hcb1
      -- Antitone composition or direct equality with measurable function ∫ y, g(y) 1[lam < r y]
      have hae_meas : ∀ lam ∈ Set.Ioc (0 : ℝ) Mr,
          twoWeightCdf (b1 + c1) ((b1 - c1) / 2) (superlevelRadius r lam) =
            ∫ y : ℝ, densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0) := by
        intro lam hlam
        set ρ := superlevelRadius r lam
        have hρ_nn : 0 ≤ ρ := (superlevelRadius_nonneg hRr hsuppr hlam.1).1
        have hae := su_superlevel_ae hr_su hRr hsuppr hlam.1
        symm
        calc ∫ y : ℝ, densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0)
            = ∫ y : ℝ, Set.indicator (Set.Icc (-ρ) ρ) (densityList [b1, c1]) y := by
              apply integral_congr_ae
              filter_upwards [hae] with y hy
              change (if lam < r y then (1 : ℝ) else 0) = if |y| ≤ ρ then (1 : ℝ) else 0 at hy
              rw [hy]
              have hiff : |y| ≤ ρ ↔ y ∈ Set.Icc (-ρ) ρ := abs_le
              by_cases hmem : |y| ≤ ρ
              · simp [Set.indicator, hmem, hiff.1 hmem]
              · simp [Set.indicator, hmem, mt hiff.2 hmem]
          _ = twoWeightCdf (b1 + c1) ((b1 - c1) / 2) ρ := by
              rw [integral_indicator measurableSet_Icc,
                  Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
                  ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ),
                  integral_twoWeightDensity hc1 hcb1 hρ_nn]
      have h2_bc := densityList_isBddCompact (as := [b1, c1]) (by simp)
        (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> linarith)
      obtain ⟨hm2, hnn2, ⟨M2, hM2, hle2⟩, ⟨R2, hR2, hsupp2⟩⟩ := h2_bc
      have hmeas_int : Measurable (fun lam : ℝ =>
          ∫ y : ℝ, densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0)) :=
        (((hm2.comp measurable_snd).mul
          (Measurable.ite (measurableSet_lt measurable_fst (hmr.comp measurable_snd))
            measurable_const measurable_const)).stronglyMeasurable.integral_prod_right').measurable
      have hint_int : IntegrableOn (fun lam : ℝ =>
          ∫ y : ℝ, densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0))
          (Set.Ioc (0 : ℝ) Mr) volume := by
        refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas_int.aestronglyMeasurable (2 * R2 * M2) ?_
        filter_upwards with lam
        have hnn : 0 ≤ ∫ y : ℝ, densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0) :=
          integral_nonneg (fun y => mul_nonneg (hnn2 y) (by split_ifs <;> norm_num))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have hle_i : ∀ y : ℝ, densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0) ≤
            Set.indicator (Set.Icc (-R2) R2) (fun _ => M2) y := fun y => by
          by_cases hy : y ∈ Set.Icc (-R2) R2
          · simp only [Set.indicator, hy, ↓reduceIte]
            split_ifs
            · simpa using hle2 y
            · simpa using hM2
          · simp only [Set.indicator, hy, ↓reduceIte]
            have hgt : R2 < |y| := by
              rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
              rcases hy with ha | hb
              · rw [abs_of_neg (by linarith)]; linarith
              · rw [abs_of_pos (by linarith)]; linarith
            rw [hsupp2 y hgt, zero_mul]
        have hint_ind : Integrable (Set.indicator (Set.Icc (-R2) R2) (fun _ : ℝ => M2)) volume :=
          (integrableOn_const (C := M2) (hs := measure_Icc_lt_top.ne)).integrable_indicator
            measurableSet_Icc
        have hint_f : Integrable (fun y : ℝ => densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0)) volume :=
          hint_ind.mono' (hm2.mul (Measurable.ite (measurableSet_lt measurable_const hmr)
            measurable_const measurable_const)).aestronglyMeasurable
            (ae_of_all _ fun y => by
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn2 y) (by split_ifs <;> norm_num))]
              exact hle_i y)
        calc ∫ y : ℝ, densityList [b1, c1] y * (if lam < r y then (1 : ℝ) else 0)
            ≤ ∫ y : ℝ, Set.indicator (Set.Icc (-R2) R2) (fun _ => M2) y :=
              integral_mono hint_f hint_ind hle_i
          _ = 2 * R2 * M2 := by
              rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
                  Real.volume_real_Icc_of_le (by linarith)]; ring
      exact hint_int.congr_fun (fun lam hlam => (hae_meas lam hlam).symm) measurableSet_Ioc
    refine setIntegral_mono_on (hint_cdf hc hcb) (hint_cdf hc' hcb') measurableSet_Ioc ?_
    intro lam hlam
    have hsum_eq : b - ε + (c + ε) = b + c := by ring
    rw [hsum_eq]
    exact twoWeightCdf_antitone (by linarith) (superlevelRadius_nonneg hRr hsuppr hlam.1).1
      (by linarith) (by linarith) (by linarith)

/-- Helper: if a list of length `d` summing to `1` is not all equal to `1 / d`, it contains
elements `b > 1 / d` and `c < 1 / d`, and can be permuted to `b :: c :: rest`. -/
private lemma exists_gt_lt_perm {d : ℕ} (hd : 2 ≤ d) {as : List ℝ} (hlen : as.length = d)
    (hsum : as.sum = 1) (hnot : ∃ a ∈ as, a ≠ 1 / (d : ℝ)) :
    ∃ (b c : ℝ) (rest : List ℝ),
      1 / (d : ℝ) < b ∧ c < 1 / (d : ℝ) ∧ as.Perm (b :: c :: rest) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsum_le : ∀ l : List ℝ, (∀ w ∈ l, w ≤ 1 / (d : ℝ)) →
      l.sum ≤ (l.length : ℝ) * (1 / (d : ℝ)) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons z zs ihz =>
      intro hle
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hz := hle z (List.mem_cons_self ..)
      have hzs := ihz (fun w hw => hle w (List.mem_cons_of_mem z hw))
      linarith
  have hsum_ge : ∀ l : List ℝ, (∀ w ∈ l, 1 / (d : ℝ) ≤ w) →
      (l.length : ℝ) * (1 / (d : ℝ)) ≤ l.sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons z zs ihz =>
      intro hge
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hz := hge z (List.mem_cons_self ..)
      have hzs := ihz (fun w hw => hge w (List.mem_cons_of_mem z hw))
      linarith
  have hgt_ex : ∃ b ∈ as, 1 / (d : ℝ) < b := by
    by_contra hall; push Not at hall
    obtain ⟨a₀, ha₀, hne⟩ := hnot
    have hlt : a₀ < 1 / (d : ℝ) := lt_of_le_of_ne (hall a₀ ha₀) hne
    have hlt_sum : as.sum < (as.length : ℝ) * (1 / (d : ℝ)) := by
      have h1 : ∀ l : List ℝ, (∀ x ∈ l, x ≤ 1 / (d : ℝ)) → (∃ x ∈ l, x < 1 / (d : ℝ)) →
          l.sum < (l.length : ℝ) * (1 / (d : ℝ)) := by
        intro l
        induction l with
        | nil => intro _ ⟨_, h, _⟩; simp at h
        | cons x xs ih =>
          intro hle ⟨y, hy, hylt⟩
          simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hxs_le := hsum_le xs (fun w hw => hle w (List.mem_cons_of_mem x hw))
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hmem
          · linarith
          · have hx := hle x (List.mem_cons_self ..)
            have := ih (fun w hw => hle w (List.mem_cons_of_mem x hw)) ⟨y, hmem, hylt⟩
            linarith
      exact h1 as hall ⟨a₀, ha₀, hlt⟩
    rw [hlen, mul_one_div_cancel (ne_of_gt hd_pos)] at hlt_sum
    linarith
  have hlt_ex : ∃ c ∈ as, c < 1 / (d : ℝ) := by
    by_contra hall; push Not at hall
    obtain ⟨b₀, hb₀, hgt⟩ := hgt_ex
    have hgt_sum : (as.length : ℝ) * (1 / (d : ℝ)) < as.sum := by
      have h1 : ∀ l : List ℝ, (∀ x ∈ l, 1 / (d : ℝ) ≤ x) → (∃ x ∈ l, 1 / (d : ℝ) < x) →
          (l.length : ℝ) * (1 / (d : ℝ)) < l.sum := by
        intro l
        induction l with
        | nil => intro _ ⟨_, h, _⟩; simp at h
        | cons x xs ih =>
          intro hge ⟨y, hy, hygt⟩
          simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have hxs_ge := hsum_ge xs (fun w hw => hge w (List.mem_cons_of_mem x hw))
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hmem
          · linarith
          · have hx := hge x (List.mem_cons_self ..)
            have := ih (fun w hw => hge w (List.mem_cons_of_mem x hw)) ⟨y, hmem, hygt⟩
            linarith
      exact h1 as hall ⟨b₀, hb₀, hgt⟩
    rw [hlen, mul_one_div_cancel (ne_of_gt hd_pos)] at hgt_sum
    linarith
  obtain ⟨b, hb_mem, hb_gt⟩ := hgt_ex
  obtain ⟨c, hc_mem, hc_lt⟩ := hlt_ex
  have hperm1 := List.perm_cons_erase hb_mem
  have hc_in_l1 : c ∈ as.erase b := by
    have hbc : c ≠ b := by linarith
    exact (List.mem_erase_of_ne hbc).2 hc_mem
  have hperm2 := List.perm_cons_erase hc_in_l1
  refine ⟨b, c, (as.erase b).erase c, hb_gt, hc_lt, ?_⟩
  exact hperm1.trans (hperm2.cons b)

/-- **Step 4 (Theorem V General Bound):** For every `d ≥ 2`, positive weights `as` of length `d`
summing to `1`, and every `y : ℝ`,
`densityList as y ≤ densityList (List.replicate d (1 / (d : ℝ))) 0`. -/
theorem densityList_le_uniform {d : ℕ} (hd : 2 ≤ d) {as : List ℝ} (hlen : as.length = d)
    (hpos : ∀ a ∈ as, 0 < a) (hsum : as.sum = 1) (y : ℝ) :
    densityList as y ≤ densityList (List.replicate d (1 / (d : ℝ))) 0 := by
  have hne : as ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  refine (densityList_le_zero hne hpos y).trans ?_
  -- Strong induction on the number of entries of `as` not equal to `1 / d`
  classical
  suffices hmain : ∀ k : ℕ, ∀ bs : List ℝ,
      bs.length = d → (∀ a ∈ bs, 0 < a) → bs.sum = 1 →
      (bs.filter (fun a => decide (a ≠ 1 / (d : ℝ)))).length ≤ k →
      densityList bs 0 ≤ densityList (List.replicate d (1 / (d : ℝ))) 0 by
    exact hmain _ as hlen hpos hsum le_rfl
  intro k
  induction k with
  | zero =>
    intro bs hlen' _ _ hflt
    have hall : ∀ a ∈ bs, a = 1 / (d : ℝ) := by
      intro a ha
      by_contra hne'
      have hmem : a ∈ bs.filter (fun x => decide (x ≠ 1 / (d : ℝ))) :=
        List.mem_filter.2 ⟨ha, decide_eq_true hne'⟩
      have hpos_len : 0 < (bs.filter (fun x => decide (x ≠ 1 / (d : ℝ)))).length :=
        List.length_pos_of_mem hmem
      omega
    have heq : bs = List.replicate d (1 / (d : ℝ)) :=
      List.eq_replicate_iff.2 ⟨hlen', hall⟩
    rw [heq]
  | succ m ih =>
    intro bs hlen' hpos' hsum' hflt
    by_cases hnot : ∃ a ∈ bs, a ≠ 1 / (d : ℝ)
    · obtain ⟨b, c, rest, hb_gt, hc_lt, hperm⟩ := exists_gt_lt_perm hd hlen' hsum' hnot
      have hpos_bc : ∀ a ∈ b :: c :: rest, 0 < a := fun a ha => hpos' a (hperm.mem_iff.2 ha)
      have hb_pos : 0 < b := hpos_bc b (by simp)
      have hc_pos : 0 < c := hpos_bc c (by simp)
      have hrest_pos : ∀ w ∈ rest, 0 < w := fun w hw => hpos_bc w (by simp [hw])
      set ε := min (b - 1 / (d : ℝ)) (1 / (d : ℝ) - c)
      have hε0 : 0 ≤ ε := le_min (by linarith) (by linarith)
      have hε_le : ε ≤ (b - c) / 2 := by
        have h1 : ε ≤ b - 1 / (d : ℝ) := min_le_left _ _
        have h2 : ε ≤ 1 / (d : ℝ) - c := min_le_right _ _
        linarith
      let bs' : List ℝ := (b - ε) :: (c + ε) :: rest
      have hstep : densityList bs 0 ≤ densityList bs' 0 := by
        rw [densityList_perm hperm hpos']
        exact transfer_central_le hc_pos (by linarith) hε0 hε_le rest hrest_pos
      have hlen_bs' : bs'.length = d := by
        have hp_len := hperm.length_eq
        simp only [bs', List.length_cons] at hp_len ⊢; omega
      have hpos_bs' : ∀ a ∈ bs', 0 < a := by
        intro a ha
        simp only [bs', List.mem_cons] at ha
        rcases ha with rfl | rfl | hr
        · have : ε ≤ b - 1 / (d : ℝ) := min_le_left _ _
          have : (0 : ℝ) < 1 / (d : ℝ) := by positivity
          linarith
        · linarith
        · exact hrest_pos a hr
      have hsum_bs' : bs'.sum = 1 := by
        have hs := hperm.sum_eq
        simp only [bs', List.sum_cons] at hs ⊢; linarith
      have hflt_bs' : (bs'.filter (fun a => decide (a ≠ 1 / (d : ℝ)))).length ≤ m := by
        have hfp := (hperm.filter (fun a => decide (a ≠ 1 / (d : ℝ)))).length_eq
        have hb_ne : decide (b ≠ 1 / (d : ℝ)) = true := decide_eq_true (ne_of_gt hb_gt)
        have hc_ne : decide (c ≠ 1 / (d : ℝ)) = true := decide_eq_true (ne_of_lt hc_lt)
        have horig : ((b :: c :: rest).filter (fun a => decide (a ≠ 1 / (d : ℝ)))).length =
            (rest.filter (fun a => decide (a ≠ 1 / (d : ℝ)))).length + 2 := by
          simp only [List.filter_cons, hb_ne, hc_ne, ↓reduceIte, List.length_cons]
        have hone : b - ε = 1 / (d : ℝ) ∨ c + ε = 1 / (d : ℝ) := by
          rcases le_total (b - 1 / (d : ℝ)) (1 / (d : ℝ) - c) with hle | hle
          · left; dsimp [ε]; rw [min_eq_left hle]; ring
          · right; dsimp [ε]; rw [min_eq_right hle]; ring
        have hnew_le : (bs'.filter (fun a => decide (a ≠ 1 / (d : ℝ)))).length ≤
            (rest.filter (fun a => decide (a ≠ 1 / (d : ℝ)))).length + 1 := by
          simp only [bs', List.filter_cons]
          rcases hone with h1 | h2
          · simp only [h1, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
          · simp only [h2, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
        omega
      exact hstep.trans (ih bs' hlen_bs' hpos_bs' hsum_bs' hflt_bs')
    · push Not at hnot
      have heq : bs = List.replicate d (1 / (d : ℝ)) :=
        List.eq_replicate_iff.2 ⟨hlen', hnot⟩
      rw [heq]

/-! ### Step 5: Exact Values `V₂ = 2`, `V₃ = 9 / 4`, `V₄ = 8 / 3`, and Far-Field Bound -/

/-- Exact value `V₂ = f_{[1/2, 1/2]}(0) = 2`. -/
theorem theoremV_val_2 : densityList [1 / 2, 1 / 2] 0 = 2 := by
  rw [twoWeight_density_eq (by norm_num) (by norm_num) le_rfl]
  norm_num

/-- Helper: triangle density `densityList [1, 1] y = max 0 (1 - |y|)`. -/
lemma densityList_one_one (y : ℝ) : densityList [1, 1] y = max 0 (1 - |y|) := by
  rw [twoWeight_density_eq zero_lt_one zero_lt_one le_rfl]
  have h1 : (1 + 1 : ℝ) / 2 = 1 := by norm_num
  have h2 : min (1 : ℝ) (1 - |y|) = 1 - |y| := min_eq_right (by linarith [abs_nonneg y])
  rw [h1, h2]; norm_num

/-- Exact value `V₃ = f_{[1/3, 1/3, 1/3]}(0) = 9 / 4`. -/
theorem theoremV_val_3 : densityList [1 / 3, 1 / 3, 1 / 3] 0 = 9 / 4 := by
  have hsc := densityList_scale (c := 1 / 3) (by norm_num) [1, 1, 1] 0
  have hmap : ([1, 1, 1] : List ℝ).map ((1 / 3 : ℝ) * ·) = [1 / 3, 1 / 3, 1 / 3] := by
    simp
  rw [hmap, zero_div] at hsc
  rw [hsc]
  -- Compute densityList [1, 1, 1] 0 = ∫_{-1/2}^{1/2} (1 - |t|) dt = 3 / 4
  have h111 : densityList [1, 1, 1] 0 = 3 / 4 := by
    rw [densityList_cons_cons]
    unfold conv unifDensity
    have hpt : ∀ t : ℝ,
        (if |t| ≤ 1 / 2 then (1 / 1 : ℝ) else 0) * densityList [1, 1] (0 - t) =
        Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) (fun t => 1 - |t|) t := by
      intro t
      rw [zero_sub, densityList_one_one, abs_neg]
      have hiff : |t| ≤ 1 / 2 ↔ t ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := abs_le
      by_cases ht : |t| ≤ 1 / 2
      · simp only [Set.indicator, ht, hiff.1 ht, ↓reduceIte, div_one, one_mul]
        exact max_eq_right (by linarith)
      · simp only [Set.indicator, ht, mt hiff.2 ht, ↓reduceIte, zero_mul]
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2)]
    have hcont : Continuous (fun t : ℝ => 1 - |t|) := continuous_const.sub continuous_abs
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-(1 / 2)) 0) (hcont.intervalIntegrable 0 (1 / 2))]
    have hL : ∫ t in (-(1 / 2 : ℝ))..(0 : ℝ), (1 - |t|) = 3 / 8 := by
      have hc : ∫ t in (-(1 / 2 : ℝ))..(0 : ℝ), (1 - |t|) = ∫ t in (-(1 / 2 : ℝ))..(0 : ℝ), (1 + t) := by
        apply intervalIntegral.integral_congr
        intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp only; rw [abs_of_nonpos ht.2]; ring
      have hid : IntervalIntegrable (fun t : ℝ => t) volume (-(1 / 2 : ℝ)) (0 : ℝ) :=
        continuous_id.intervalIntegrable _ _
      rw [hc, intervalIntegral.integral_add intervalIntegrable_const hid,
          intervalIntegral.integral_const, integral_id]
      norm_num
    have hR : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - |t|) = 3 / 8 := by
      have hc : ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - |t|) = ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t) := by
        apply intervalIntegral.integral_congr
        intro t ht; rw [Set.uIcc_of_le (by norm_num)] at ht
        dsimp only; rw [abs_of_nonneg ht.1]
      have hid : IntervalIntegrable (fun t : ℝ => t) volume (0 : ℝ) (1 / 2 : ℝ) :=
        continuous_id.intervalIntegrable _ _
      rw [hc, intervalIntegral.integral_sub intervalIntegrable_const hid,
          intervalIntegral.integral_const, integral_id]
      norm_num
    rw [hL, hR]; norm_num
  rw [h111]; norm_num

/-- Exact value `V₄ = f_{[1/4, 1/4, 1/4, 1/4]}(0) = 8 / 3`. -/
theorem theoremV_val_4 : densityList [1 / 4, 1 / 4, 1 / 4, 1 / 4] 0 = 8 / 3 := by
  have hsc := densityList_scale (c := 1 / 4) (by norm_num) [1, 1, 1, 1] 0
  have hmap : ([1, 1, 1, 1] : List ℝ).map ((1 / 4 : ℝ) * ·) = [1 / 4, 1 / 4, 1 / 4, 1 / 4] := by
    simp
  rw [hmap, zero_div] at hsc
  rw [hsc]
  -- Compute densityList [1, 1, 1, 1] 0 = conv [1,1] [1,1] 0 = ∫_{-1}^1 (1 - |t|)^2 dt = 2 / 3
  have h1111 : densityList [1, 1, 1, 1] 0 = 2 / 3 := by
    have hbc1 : IsBddCompact (unifDensity 1) := unifDensity_isBddCompact zero_lt_one
    have hbc2 : IsBddCompact (densityList [1, 1]) :=
      densityList_isBddCompact (by simp) (by intro a ha; simp at ha; subst ha; norm_num)
    rw [densityList_cons_cons, densityList_cons_cons, ← conv_assoc hbc1 hbc1 hbc2]
    change conv (densityList [1, 1]) (densityList [1, 1]) 0 = 2 / 3
    unfold conv
    have hpt : ∀ t : ℝ, densityList [1, 1] t * densityList [1, 1] (0 - t) =
        Set.indicator (Set.Icc (-1 : ℝ) 1) (fun t => (1 - |t|) ^ 2) t := by
      intro t
      rw [zero_sub, densityList_one_one, densityList_one_one, abs_neg]
      have hiff : |t| ≤ 1 ↔ t ∈ Set.Icc (-1 : ℝ) 1 := abs_le
      by_cases ht : |t| ≤ 1
      · simp only [Set.indicator, hiff.1 ht, ↓reduceIte, max_eq_right (by linarith : 0 ≤ 1 - |t|), sq]
      · simp only [Set.indicator, mt hiff.2 ht, ↓reduceIte, max_eq_left (by linarith : 1 - |t| ≤ 0), mul_zero]
    simp_rw [hpt]
    rw [integral_indicator measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hcont : Continuous (fun t : ℝ => (1 - |t|) ^ 2) :=
      (continuous_const.sub continuous_abs).pow 2
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
    have hR : ∫ t in (0 : ℝ)..(1 : ℝ), (1 - |t|) ^ 2 = 1 / 3 := by
      have hc : ∫ t in (0 : ℝ)..(1 : ℝ), (1 - |t|) ^ 2 = ∫ t in (0 : ℝ)..(1 : ℝ), (1 - 2 * t + t ^ 2) := by
        apply intervalIntegral.integral_congr
        intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
        dsimp only; rw [abs_of_nonneg ht.1]; ring
      have h2t : IntervalIntegrable (fun t : ℝ => 2 * t) volume (0 : ℝ) (1 : ℝ) :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have ht2 : IntervalIntegrable (fun t : ℝ => t ^ 2) volume (0 : ℝ) (1 : ℝ) :=
        (continuous_pow 2).intervalIntegrable _ _
      rw [hc, intervalIntegral.integral_add (intervalIntegrable_const.sub h2t) ht2,
          intervalIntegral.integral_sub intervalIntegrable_const h2t,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          integral_id, integral_pow]
      norm_num
    have hL : ∫ t in (-1 : ℝ)..(0 : ℝ), (1 - |t|) ^ 2 = 1 / 3 := by
      have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (1 - |t|) ^ 2) (a := (0 : ℝ)) (b := 1)
      simp only [neg_zero, abs_neg] at h
      rw [← h, hR]
    rw [hL, hR]; norm_num
  rw [h1111]; norm_num

/-- **Theorem V (`d = 2`):** For all `a, b > 0` and `y : ℝ`, `f_{[a, b]}(y) ≤ 2 / (a + b)`. -/
theorem theoremV_bound_2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    densityList [a, b] y ≤ 2 / (a + b) := by
  set W := a + b
  have hW : 0 < W := by linarith
  have hsc := densityList_scale hW [a / W, b / W] y
  have hmap : ([a / W, b / W] : List ℝ).map (W * ·) = [a, b] := by
    simp [mul_div_cancel₀ _ (ne_of_gt hW)]
  rw [hmap] at hsc
  rw [hsc]
  have hle := densityList_le_uniform (d := 2) le_rfl (as := [a / W, b / W]) (by simp)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> positivity)
    (by simp only [List.sum_cons, List.sum_nil, add_zero]; field_simp; rfl) (y / W)
  have hrep : List.replicate 2 (1 / ((2 : ℕ) : ℝ)) = [1 / 2, 1 / 2] := by norm_num
  rw [hrep, theoremV_val_2] at hle
  exact div_le_div_of_nonneg_right hle hW.le

/-- **Theorem V (`d = 3`):** For all `a, b, c > 0` and `y : ℝ`, `f_{[a, b, c]}(y) ≤ (9 / 4) / (a + b + c)`. -/
theorem theoremV_bound_3 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (y : ℝ) :
    densityList [a, b, c] y ≤ (9 / 4) / (a + b + c) := by
  set W := a + b + c
  have hW : 0 < W := by linarith
  have hsc := densityList_scale hW [a / W, b / W, c / W] y
  have hmap : ([a / W, b / W, c / W] : List ℝ).map (W * ·) = [a, b, c] := by
    simp [mul_div_cancel₀ _ (ne_of_gt hW)]
  rw [hmap] at hsc
  rw [hsc]
  have hle := densityList_le_uniform (d := 3) (by omega) (as := [a / W, b / W, c / W]) (by simp)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> positivity)
    (by simp only [List.sum_cons, List.sum_nil, add_zero]; field_simp; dsimp [W]; ring) (y / W)
  have hrep : List.replicate 3 (1 / ((3 : ℕ) : ℝ)) = [1 / 3, 1 / 3, 1 / 3] := by norm_num
  rw [hrep, theoremV_val_3] at hle
  exact div_le_div_of_nonneg_right hle hW.le

/-- **Theorem V (`d = 4`):** For all `v > 0` and `y : ℝ`, `f_v(y) ≤ (8 / 3) / ∑ v`. -/
theorem theoremV_bound_4 {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (y : ℝ) :
    densityList [v 0, v 1, v 2, v 3] y ≤ (8 / 3) / (∑ i : Fin 4, v i) := by
  set W := ∑ i : Fin 4, v i
  have hW_eq : W = v 0 + v 1 + v 2 + v 3 := Fin.sum_univ_four v
  have hW : 0 < W := by linarith [hv 0, hv 1, hv 2, hv 3]
  have hsc := densityList_scale hW [v 0 / W, v 1 / W, v 2 / W, v 3 / W] y
  have hmap : ([v 0 / W, v 1 / W, v 2 / W, v 3 / W] : List ℝ).map (W * ·) = [v 0, v 1, v 2, v 3] := by
    simp [mul_div_cancel₀ _ (ne_of_gt hW)]
  rw [hmap] at hsc
  rw [hsc]
  have hle := densityList_le_uniform (d := 4) (by omega) (as := [v 0 / W, v 1 / W, v 2 / W, v 3 / W])
    (by simp)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> exact div_pos (hv _) hW)
    (by simp only [List.sum_cons, List.sum_nil, add_zero]; field_simp; linarith) (y / W)
  have hrep : List.replicate 4 (1 / ((4 : ℕ) : ℝ)) = [1 / 4, 1 / 4, 1 / 4, 1 / 4] := by norm_num
  rw [hrep, theoremV_val_4] at hle
  exact div_le_div_of_nonneg_right hle hW.le

/-- **Far-Field 4D Density Bound (Theorem E Case 2):**
When `v > 0` and `v 0 / ∑ v < 1 / 10`, `f_v(y) ≤ (5 / 2) / ∑ v` for every `y : ℝ`. -/
theorem theoremV_4D_far_field {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    (hfar : v 0 / (∑ i : Fin 4, v i) < 1 / 10) (y : ℝ) :
    densityList [v 0, v 1, v 2, v 3] y ≤ (5 / 2) / (∑ i : Fin 4, v i) := by
  set W := ∑ i : Fin 4, v i
  have hW_eq : W = v 0 + v 1 + v 2 + v 3 := Fin.sum_univ_four v
  have hW : 0 < W := by linarith [hv 0, hv 1, hv 2, hv 3]
  set W' := v 1 + v 2 + v 3
  have hW' : 0 < W' := by linarith [hv 1, hv 2, hv 3]
  have hW'_gt : (9 / 10 : ℝ) * W < W' := by
    have hv0 : v 0 < (1 / 10 : ℝ) * W := by
      have := (div_lt_iff₀ hW).1 hfar; linarith
    linarith
  rw [densityList_cons_cons]
  unfold conv
  have hint_u : Integrable (unifDensity (v 0)) volume :=
    isBddCompact_integrable (unifDensity_isBddCompact (hv 0))
  have hint_prod : Integrable (fun t => unifDensity (v 0) t * densityList [v 1, v 2, v 3] (y - t)) volume := by
    have hbc3 := densityList_isBddCompact (as := [v 1, v 2, v 3]) (by simp)
      (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> exact hv _)
    obtain ⟨hm3, hnn3, ⟨M3, _, hle3⟩, _⟩ := hbc3
    refine (hint_u.mul_const M3).mono'
      (((unifDensity_isBddCompact (hv 0)).1).mul (hm3.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    filter_upwards with t
    have hu_nn : 0 ≤ unifDensity (v 0) t := (unifDensity_isSU (hv 0)).1 t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu_nn (hnn3 _))]
    exact mul_le_mul_of_nonneg_left (hle3 _) hu_nn
  calc ∫ t : ℝ, unifDensity (v 0) t * densityList [v 1, v 2, v 3] (y - t)
      ≤ ∫ t : ℝ, unifDensity (v 0) t * ((9 / 4 : ℝ) / W') :=
        integral_mono hint_prod (hint_u.mul_const _) (fun t =>
          mul_le_mul_of_nonneg_left (theoremV_bound_3 (hv 1) (hv 2) (hv 3) (y - t))
            ((unifDensity_isSU (hv 0)).1 t))
    _ = (∫ t : ℝ, unifDensity (v 0) t) * ((9 / 4 : ℝ) / W') := integral_mul_const _ _
    _ = (9 / 4 : ℝ) / W' := by rw [integral_unifDensity (hv 0), one_mul]
    _ ≤ (5 / 2 : ℝ) / W := by
        rw [div_le_div_iff₀ hW' hW]; linarith

end CheeseCut4D
