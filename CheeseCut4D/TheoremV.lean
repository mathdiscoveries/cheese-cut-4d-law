/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCut4D.TheoremV1D
public import CheeseCut4D.LemmaG
public import CheeseCut4D.LowerBound

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# 4D Slab Volume Bridge, Unconditional Theorem D, Theorem E, and Two-Sided Sandwich

Connects the self-contained 1D proof of Aliev's section bound (`TheoremV1D.lean`) with
the 4D diagonal-line decomposition (`SlabAndDiag.lean`), Lemma G / Proposition S (`LemmaG.lean`),
and Lemma A (`LowerBound.lean`) to prove 100% unconditionally over `ℝ⁴`:

* **4D Cube-Slab Density Bridge (`volume_unit_cube_slab_le`, `volume_box_slab_le`):**
  Iterated 1D `lintegral` Fubini + affine Haar scaling relates the 4D Lebesgue volume of
  a cube-slab `{x ∈ [c - L/2, c + L/2]⁴ | α < v·x < β}` directly to `densityList [v₀,v₁,v₂,v₃]`.
* **Upper-to-Lower Boundary Volume Transfer (`upper_facet_sum_eq`):**
  Zero-matrix 12-sector fiberwise-translation transfer proving
  `∑ m, vol3Box h (dropCoord m v) (t - W - h v_m) = ∑ l, volume (UpperMissCont h v t l)`.
* **Diagonal Shear & `ε → 0⁺` Bound (`vol_Kprime_le_of_density_bound`):**
  Zero-determinant fiberwise-translation shear proving `4 h³ - volUL ≤ C (h + 1)³`
  whenever `∀ y, densityList [v₀, v₁, v₂, v₃] y ≤ C / W`.
* **Unconditional Theorem D (`theoremD_4D_upper_bound`, `maxCutCount4_le_theoremD`):**
  For all `n ≥ 1`, `N⁴(n) ≤ (8/3) n³ + 6 n² - 8 n + 3`.
* **Unconditional Theorem E (`theoremE_4D_upper_bound`, `maxCutCount4_le_theoremE`):**
  For all `n ≥ 1`, `N⁴(n) ≤ (8/3) n³ + 2 n² + 24 n - 22`.
* **Two-Sided 4D Sandwich (`zo02_4D_sandwich`):**
  For all `n ≥ 4`,
  `(8/3) n³ + n² - (26/3) n + 7 ≤ N⁴(n) ≤ (8/3) n³ + 2 n² + 24 n - 22`.
-/

@[expose] public section

namespace CheeseCut4D

open MeasureTheory Function
open scoped ENNReal Pointwise

/-! ### Part 1: 4D Cube-Slab Density Bridge (Pure 1D `lintegral` Fubini + Haar Scaling) -/

/-- Positive 1D scaling change of variables for `lintegral`. -/
lemma lintegral_comp_mul_left_pos {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x : ℝ, f (a * x) = ENNReal.ofReal (1 / a) * ∫⁻ y : ℝ, f y := by
  have h1 : (∫⁻ x : ℝ, f (a * x)) = ∫⁻ y : ℝ, f y ∂(Measure.map (fun x : ℝ => a • x) volume) := by
    rw [lintegral_map hf (measurable_const_smul a)]
    simp only [smul_eq_mul]
  rw [h1, Measure.map_addHaar_smul volume ha.ne', lintegral_smul_measure,
      Module.finrank_self, pow_one, abs_of_pos (inv_pos.2 ha), one_div]
  rfl

/-- Base 1D `lintegral` identity for `a U` (`U ~ Unif[-1/2, 1/2]`). -/
lemma lintegral_unif_base {a : ℝ} (ha : 0 < a) {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ u in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ), ψ (a * u) =
      ∫⁻ z : ℝ, ENNReal.ofReal (unifDensity a z) * ψ z := by
  rw [← lintegral_indicator measurableSet_Icc]
  have hpt : ∀ u : ℝ,
      Set.indicator (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) (fun u => ψ (a * u)) u =
      ENNReal.ofReal a * (ENNReal.ofReal (unifDensity a (a * u)) * ψ (a * u)) := by
    intro u
    have hiff : |a * u| ≤ a / 2 ↔ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      rw [abs_mul, abs_of_pos ha, Set.mem_Icc, ← abs_le]
      constructor <;> intro h <;> nlinarith
    unfold unifDensity
    by_cases hu : u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
    · rw [Set.indicator_of_mem hu, ite_eq_left (hiff.2 hu), ← mul_assoc,
          ← ENNReal.ofReal_mul ha.le, mul_one_div_cancel ha.ne', ENNReal.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem hu, ite_eq_right (mt hiff.1 hu), ENNReal.ofReal_zero,
          zero_mul, mul_zero]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas : Measurable (fun z : ℝ => ENNReal.ofReal (unifDensity a z) * ψ z) :=
    (ENNReal.measurable_ofReal.comp (unifDensity_isBddCompact ha).1).mul hψ
  rw [lintegral_comp_mul_left_pos ha hmeas, ← mul_assoc, ← ENNReal.ofReal_mul ha.le,
      mul_one_div_cancel ha.ne', ENNReal.ofReal_one, one_mul]

/-- Inductive 1D convolution step for `lintegral`. -/
lemma lintegral_unif_conv {a : ℝ} (ha : 0 < a) {φ : ℝ → ℝ} (hφ : IsBddCompact φ)
    {ψ : ℝ → ℝ≥0∞} (hψ : Measurable ψ) :
    ∫⁻ u in Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ),
        (∫⁻ s : ℝ, ENNReal.ofReal (φ s) * ψ (a * u + s)) =
      ∫⁻ z : ℝ, ENNReal.ofReal (conv (unifDensity a) φ z) * ψ z := by
  have hmφ := hφ.1
  have hnnφ := hφ.2.1
  have hF_meas : Measurable (fun t : ℝ => ∫⁻ s : ℝ, ENNReal.ofReal (φ s) * ψ (t + s)) := by
    have hp : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (φ p.2) * ψ (p.1 + p.2)) :=
      (ENNReal.measurable_ofReal.comp (hmφ.comp measurable_snd)).mul
        (hψ.comp (measurable_fst.add measurable_snd))
    exact hp.lintegral_prod_right'
  rw [lintegral_unif_base ha hF_meas]
  have hpush : ∀ t : ℝ,
      ENNReal.ofReal (unifDensity a t) * (∫⁻ s : ℝ, ENNReal.ofReal (φ s) * ψ (t + s)) =
      ∫⁻ z : ℝ, ENNReal.ofReal (unifDensity a t * φ (z - t)) * ψ z := by
    intro t
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hshift := lintegral_sub_right_eq_self (μ := volume)
      (fun s : ℝ => ENNReal.ofReal (unifDensity a t) * (ENNReal.ofReal (φ s) * ψ (t + s))) t
    rw [← hshift]
    apply lintegral_congr
    intro z
    have hadd : t + (z - t) = z := by ring
    rw [hadd, ← mul_assoc, ← ENNReal.ofReal_mul ((unifDensity_isSU ha).1 t)]
  simp_rw [hpush]
  have hp2 : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (unifDensity a p.1 * φ (p.2 - p.1)) * ψ p.2) :=
    (ENNReal.measurable_ofReal.comp (((unifDensity_isBddCompact ha).1.comp measurable_fst).mul
      (hmφ.comp (measurable_snd.sub measurable_fst)))).mul (hψ.comp measurable_snd)
  rw [lintegral_lintegral_swap hp2.aemeasurable]
  apply lintegral_congr
  intro z
  have hm_z : Measurable (fun x : ℝ => ENNReal.ofReal (unifDensity a x * φ (z - x))) :=
    ENNReal.measurable_ofReal.comp
      ((unifDensity_isBddCompact ha).1.mul (hmφ.comp (measurable_const.sub measurable_id)))
  rw [lintegral_mul_const _ hm_z]
  congr 1
  -- Show ∫⁻ t, ofReal (unifDensity a t * φ (z - t)) = ofReal (conv (unifDensity a) φ z)
  obtain ⟨_, _, ⟨Mφ, hMφ, hleφ⟩, _⟩ := hφ
  have hint_rhs : Integrable (Set.indicator (Set.Icc (-(a / 2)) (a / 2)) (fun _ : ℝ => (1 / a) * Mφ)) volume :=
    (integrableOn_const (C := (1 / a) * Mφ) (hs := measure_Icc_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  have hint : Integrable (fun t : ℝ => unifDensity a t * φ (z - t)) volume := by
    refine hint_rhs.mono'
      (((unifDensity_isBddCompact ha).1).mul (hmφ.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((unifDensity_isSU ha).1 t) (hnnφ _))]
    have hiff : |t| ≤ a / 2 ↔ t ∈ Set.Icc (-(a / 2)) (a / 2) := abs_le
    unfold unifDensity
    by_cases ht : |t| ≤ a / 2
    · rw [ite_eq_left ht, Set.indicator_of_mem (hiff.1 ht)]
      exact mul_le_mul_of_nonneg_left (hleφ _) (by positivity)
    · rw [ite_eq_right ht, zero_mul, Set.indicator_of_notMem (mt hiff.2 ht)]
  exact (ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun t => mul_nonneg ((unifDensity_isSU ha).1 t) (hnnφ _))).symm

/-- **Unit-cube slab volume bound (`volume_unit_cube_slab_le`):**
If `v > 0` and `densityList [v 0, v 1, v 2, v 3] y ≤ M` (`M ≥ 0`) for all `y : ℝ`, then
`volume {u ∈ [-1/2, 1/2]⁴ | α < v·u < β} ≤ ENNReal.ofReal ((β - α) * M)`. -/
theorem volume_unit_cube_slab_le {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ y : ℝ, densityList [v 0, v 1, v 2, v 3] y ≤ M)
    {α β : ℝ} :
    volume {u : Fin 4 → ℝ | (∀ i : Fin 4, |u i| ≤ 1 / 2) ∧
        α < ∑ i : Fin 4, v i * u i ∧ ∑ i : Fin 4, v i * u i < β} ≤
      ENNReal.ofReal ((β - α) * M) := by
  let S : Set (Fin 4 → ℝ) :=
    {u | (∀ i : Fin 4, |u i| ≤ 1 / 2) ∧ α < ∑ i : Fin 4, v i * u i ∧ ∑ i : Fin 4, v i * u i < β}
  let ψ : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioo α β) (fun _ => 1)
  have hψ : Measurable ψ := measurable_const.indicator measurableSet_Ioo
  let e1 : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e2 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e3 : (Fin 2 → ℝ) ≃ᵐ ℝ × (Fin 1 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let e4 : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
  let e : (Fin 4 → ℝ) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)) :=
    e1.trans ((MeasurableEquiv.refl ℝ).prodCongr
      (e2.trans ((MeasurableEquiv.refl ℝ).prodCongr
        (e3.trans ((MeasurableEquiv.refl ℝ).prodCongr e4)))))
  have hmp1 : MeasurePreserving e1 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hmp2 : MeasurePreserving e2 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hmp3 : MeasurePreserving e3 volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
  have hmp4 : MeasurePreserving e4 volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hmp : MeasurePreserving e volume (volume.prod (volume.prod (volume.prod volume))) :=
    hmp1.trans ((MeasurePreserving.id volume).prod
      (hmp2.trans ((MeasurePreserving.id volume).prod
        (hmp3.trans ((MeasurePreserving.id volume).prod hmp4)))))
  let I : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)
  let T : Set (ℝ × ℝ × ℝ × ℝ) :=
    {q | q.1 ∈ I ∧ q.2.1 ∈ I ∧ q.2.2.1 ∈ I ∧ q.2.2.2 ∈ I ∧
         v 0 * q.1 + (v 1 * q.2.1 + (v 2 * q.2.2.1 + v 3 * q.2.2.2)) ∈ Set.Ioo α β}
  have he_pre : e ⁻¹' T = S := by
    ext u
    have he_val : e u = (u 0, u 1, u 2, u 3) := rfl
    simp only [Set.mem_preimage, he_val, T, S, Set.mem_ofPred_eq,
      Fin.sum_univ_four, I, Set.mem_Icc, Set.mem_Ioo, ← abs_le]
    have hsum : v 0 * u 0 + v 1 * u 1 + v 2 * u 2 + v 3 * u 3 =
        v 0 * u 0 + (v 1 * u 1 + (v 2 * u 2 + v 3 * u 3)) := by ring
    rw [hsum]
    constructor
    · rintro ⟨h0, h1, h2, h3, hlo, hhi⟩
      exact ⟨fun i => by fin_cases i <;> assumption, hlo, hhi⟩
    · rintro ⟨hall, hlo, hhi⟩
      exact ⟨hall 0, hall 1, hall 2, hall 3, hlo, hhi⟩
  have hT_meas : MeasurableSet T := by
    have m0 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.1 ∈ I} := measurableSet_Icc.preimage measurable_fst
    have m1 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.1 ∈ I} :=
      measurableSet_Icc.preimage (measurable_fst.comp measurable_snd)
    have m2 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.2.1 ∈ I} :=
      measurableSet_Icc.preimage (measurable_fst.comp (measurable_snd.comp measurable_snd))
    have m3 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ | q.2.2.2 ∈ I} :=
      measurableSet_Icc.preimage (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have m4 : MeasurableSet {q : ℝ × ℝ × ℝ × ℝ |
        v 0 * q.1 + (v 1 * q.2.1 + (v 2 * q.2.2.1 + v 3 * q.2.2.2)) ∈ Set.Ioo α β} :=
      measurableSet_Ioo.preimage (
        (measurable_const.mul measurable_fst).add
          ((measurable_const.mul (measurable_fst.comp measurable_snd)).add
            ((measurable_const.mul (measurable_fst.comp (measurable_snd.comp measurable_snd))).add
              (measurable_const.mul (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    exact m0.inter (m1.inter (m2.inter (m3.inter m4)))
  have hvol_eq : volume S = (volume.prod (volume.prod (volume.prod volume))) T := by
    rw [← he_pre]; exact hmp.measure_preimage hT_meas.nullMeasurableSet
  rw [show {u : Fin 4 → ℝ | (∀ i : Fin 4, |u i| ≤ 1 / 2) ∧
        α < ∑ i : Fin 4, v i * u i ∧ ∑ i : Fin 4, v i * u i < β} = S from rfl, hvol_eq]
  rw [← lintegral_indicator_one hT_meas]
  change ∫⁻ a : ℝ × ℝ × ℝ × ℝ, T.indicator (fun _ => (1 : ℝ≥0∞)) a
      ∂(volume.prod (volume.prod (volume.prod volume))) ≤ _
  rw [lintegral_prod _ (measurable_const.indicator hT_meas).aemeasurable]
  have hstep : ∀ u0 : ℝ,
      ∫⁻ q : ℝ × ℝ × ℝ, T.indicator (fun _ => (1 : ℝ≥0∞)) (u0, q) ∂(volume.prod (volume.prod volume)) =
      I.indicator (fun u0 => ∫⁻ u1 in I, ∫⁻ u2 in I, ∫⁻ u3 in I,
        ψ (v 0 * u0 + (v 1 * u1 + (v 2 * u2 + v 3 * u3)))) u0 := by
    intro u0
    have hm1 : Measurable (fun q : ℝ × ℝ × ℝ => T.indicator (fun _ => (1 : ℝ≥0∞)) (u0, q)) :=
      (measurable_const.indicator hT_meas).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hm1.aemeasurable]
    have hinner1 : ∀ u1 : ℝ,
        ∫⁻ r : ℝ × ℝ, T.indicator (fun _ => (1 : ℝ≥0∞)) (u0, u1, r) ∂(volume.prod volume) =
        I.indicator (fun u1 => I.indicator (fun u0 => ∫⁻ u2 in I, ∫⁻ u3 in I,
          ψ (v 0 * u0 + (v 1 * u1 + (v 2 * u2 + v 3 * u3)))) u0) u1 := by
      intro u1
      have hm2 : Measurable (fun r : ℝ × ℝ => T.indicator (fun _ => (1 : ℝ≥0∞)) (u0, u1, r)) :=
        (measurable_const.indicator hT_meas).comp
          (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [lintegral_prod _ hm2.aemeasurable]
      have hinner2 : ∀ u2 : ℝ,
          ∫⁻ u3 : ℝ, T.indicator (fun _ => (1 : ℝ≥0∞)) (u0, u1, u2, u3) =
          I.indicator (fun u2 => I.indicator (fun u1 => I.indicator (fun u0 => ∫⁻ u3 in I,
            ψ (v 0 * u0 + (v 1 * u1 + (v 2 * u2 + v 3 * u3)))) u0) u1) u2 := by
        intro u2
        by_cases h0 : u0 ∈ I <;> by_cases h1 : u1 ∈ I <;> by_cases h2 : u2 ∈ I
        · simp only [Set.indicator_of_mem h0, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
          rw [← lintegral_indicator measurableSet_Icc]
          apply lintegral_congr; intro u3
          by_cases h3 : u3 ∈ I
          · rw [Set.indicator_of_mem h3]
            by_cases h4 : v 0 * u0 + (v 1 * u1 + (v 2 * u2 + v 3 * u3)) ∈ Set.Ioo α β
            · have hT : (u0, u1, u2, u3) ∈ T := ⟨h0, h1, h2, h3, h4⟩
              rw [Set.indicator_of_mem hT]; simp only [ψ, Set.indicator_of_mem h4]
            · have hT : (u0, u1, u2, u3) ∉ T := fun ht => h4 ht.2.2.2.2
              rw [Set.indicator_of_notMem hT]; simp only [ψ, Set.indicator_of_notMem h4]
          · have hT : (u0, u1, u2, u3) ∉ T := fun ht => h3 ht.2.2.2.1
            rw [Set.indicator_of_notMem hT, Set.indicator_of_notMem h3]
        all_goals
          · have hzero : ∀ u3 : ℝ, T.indicator (fun _ => (1 : ℝ≥0∞)) (u0, u1, u2, u3) = 0 := fun u3 => by
              have hT : (u0, u1, u2, u3) ∉ T := by
                intro ht; rcases ht with ⟨a0, a1, a2, _, _⟩
                first | exact h0 a0 | exact h1 a1 | exact h2 a2
              exact Set.indicator_of_notMem hT _
            simp_rw [hzero, lintegral_zero]
            symm
            first
            | exact Set.indicator_of_notMem h2 _
            | (rw [Set.indicator_of_mem h2]; exact Set.indicator_of_notMem h1 _)
            | (rw [Set.indicator_of_mem h2, Set.indicator_of_mem h1]; exact Set.indicator_of_notMem h0 _)
      simp_rw [hinner2]
      rw [lintegral_indicator measurableSet_Icc]
      by_cases h1 : u1 ∈ I
      · rw [Set.indicator_of_mem h1]
        by_cases h0 : u0 ∈ I
        · rw [Set.indicator_of_mem h0]
          apply setLIntegral_congr_fun measurableSet_Icc
          intro u2 _; dsimp only; rw [Set.indicator_of_mem h1, Set.indicator_of_mem h0]
        · rw [Set.indicator_of_notMem h0]
          simp_rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h0, lintegral_zero]
      · rw [Set.indicator_of_notMem h1]
        simp_rw [Set.indicator_of_notMem h1, lintegral_zero]
    simp_rw [hinner1]
    rw [lintegral_indicator measurableSet_Icc]
    by_cases h0 : u0 ∈ I
    · rw [Set.indicator_of_mem h0]
      apply setLIntegral_congr_fun measurableSet_Icc
      intro u1 _; dsimp only; rw [Set.indicator_of_mem h0]
    · rw [Set.indicator_of_notMem h0]
      simp_rw [Set.indicator_of_notMem h0, lintegral_zero]
  simp_rw [hstep]
  rw [lintegral_indicator measurableSet_Icc]
  -- Collapse the 4 iterated 1D integrals via lintegral_unif_base and 3 applications of lintegral_unif_conv!
  have hc3 : ∀ c : ℝ, ∫⁻ u3 in I, ψ (c + v 3 * u3) =
      ∫⁻ s : ℝ, ENNReal.ofReal (unifDensity (v 3) s) * ψ (c + s) := fun c =>
    lintegral_unif_base (hv 3) (hψ.comp (measurable_const.add measurable_id))
  have h1 : ∀ u0 u1 u2 : ℝ,
      ∫⁻ u3 in I, ψ (v 0 * u0 + (v 1 * u1 + (v 2 * u2 + v 3 * u3))) =
      ∫⁻ s : ℝ, ENNReal.ofReal (unifDensity (v 3) s) * ψ (v 0 * u0 + (v 1 * u1 + (v 2 * u2 + s))) := by
    intro u0 u1 u2
    have heq := hc3 (v 0 * u0 + v 1 * u1 + v 2 * u2)
    have hpt1 : ∀ u3, v 0 * u0 + (v 1 * u1 + (v 2 * u2 + v 3 * u3)) =
        (v 0 * u0 + v 1 * u1 + v 2 * u2) + v 3 * u3 := fun u3 => by ring
    have hpt2 : ∀ s, (v 0 * u0 + v 1 * u1 + v 2 * u2) + s =
        v 0 * u0 + (v 1 * u1 + (v 2 * u2 + s)) := fun s => by ring
    simp_rw [hpt1, heq, hpt2]
  simp_rw [h1]
  have h2 : ∀ u0 u1 : ℝ,
      ∫⁻ u2 in I, (∫⁻ s : ℝ, ENNReal.ofReal (unifDensity (v 3) s) *
          ψ (v 0 * u0 + (v 1 * u1 + (v 2 * u2 + s)))) =
      ∫⁻ s : ℝ, ENNReal.ofReal (densityList [v 2, v 3] s) * ψ (v 0 * u0 + (v 1 * u1 + s)) := by
    intro u0 u1
    exact lintegral_unif_conv (hv 2) (unifDensity_isBddCompact (hv 3))
      (hψ.comp (measurable_const.add (measurable_const.add measurable_id)))
  simp_rw [h2]
  have hbc23 : IsBddCompact (densityList [v 2, v 3]) :=
    densityList_isBddCompact (by simp) (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> exact hv _)
  have h3 : ∀ u0 : ℝ,
      ∫⁻ u1 in I, (∫⁻ s : ℝ, ENNReal.ofReal (densityList [v 2, v 3] s) *
          ψ (v 0 * u0 + (v 1 * u1 + s))) =
      ∫⁻ s : ℝ, ENNReal.ofReal (densityList [v 1, v 2, v 3] s) * ψ (v 0 * u0 + s) := by
    intro u0
    exact lintegral_unif_conv (hv 1) hbc23 (hψ.comp (measurable_const.add measurable_id))
  simp_rw [h3]
  have hbc123 : IsBddCompact (densityList [v 1, v 2, v 3]) :=
    densityList_isBddCompact (by simp) (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> exact hv _)
  have h4 := lintegral_unif_conv (hv 0) hbc123 hψ
  change ∫⁻ u0 in I, (∫⁻ s : ℝ, ENNReal.ofReal (densityList [v 1, v 2, v 3] s) * ψ (v 0 * u0 + s)) ≤ _
  rw [h4]
  change ∫⁻ z : ℝ, ENNReal.ofReal (densityList [v 0, v 1, v 2, v 3] z) * ψ z ≤ _
  calc ∫⁻ z : ℝ, ENNReal.ofReal (densityList [v 0, v 1, v 2, v 3] z) * ψ z
      ≤ ∫⁻ z : ℝ, ENNReal.ofReal M * ψ z :=
        lintegral_mono (fun z => mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hbd z)) zero_le)
    _ = ENNReal.ofReal M * ∫⁻ z : ℝ, ψ z := lintegral_const_mul _ hψ
    _ = ENNReal.ofReal M * volume (Set.Ioo α β) := by
        dsimp only [ψ]; rw [lintegral_indicator_const measurableSet_Ioo, one_mul]
    _ = ENNReal.ofReal M * ENNReal.ofReal (β - α) := by rw [Real.volume_Ioo]
    _ = ENNReal.ofReal ((β - α) * M) := by rw [← ENNReal.ofReal_mul hM, mul_comm]

/-- **Scaled & centered cube-slab volume bound (`volume_box_slab_le`):**
For any center `c : ℝ`, side length `L > 0`, and density bound `M ≥ 0`:
`volume {x ∈ [c - L/2, c + L/2]⁴ | α < v·x < β} ≤ ENNReal.ofReal (L³ * (β - α) * M)`. -/
theorem volume_box_slab_le {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i)
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ y : ℝ, densityList [v 0, v 1, v 2, v 3] y ≤ M)
    {c L α β : ℝ} (hL : 0 < L) :
    volume {x : Fin 4 → ℝ | (∀ i : Fin 4, c - L / 2 ≤ x i ∧ x i ≤ c + L / 2) ∧
        α < ∑ i : Fin 4, v i * x i ∧ ∑ i : Fin 4, v i * x i < β} ≤
      ENNReal.ofReal (L ^ 3 * (β - α) * M) := by
  let W : ℝ := ∑ i : Fin 4, v i
  let A : Set (Fin 4 → ℝ) :=
    {u | (∀ i : Fin 4, |u i| ≤ 1 / 2) ∧
         (α - c * W) / L < ∑ i : Fin 4, v i * u i ∧ ∑ i : Fin 4, v i * u i < (β - c * W) / L}
  let B : Set (Fin 4 → ℝ) :=
    {x | (∀ i : Fin 4, c - L / 2 ≤ x i ∧ x i ≤ c + L / 2) ∧
         α < ∑ i : Fin 4, v i * x i ∧ ∑ i : Fin 4, v i * x i < β}
  let shift : Fin 4 → ℝ := fun _ => c
  have hpre : (fun y : Fin 4 → ℝ => shift + y) ⁻¹' B = L • A := by
    ext y
    simp only [Set.mem_preimage, B, Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne',
      A, Pi.add_apply, Pi.smul_apply, smul_eq_mul, shift]
    have hsum : ∑ i : Fin 4, v i * (c + y i) = c * W + ∑ i : Fin 4, v i * y i := by
      have : ∀ i : Fin 4, v i * (c + y i) = c * v i + v i * y i := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hsum2 : ∑ i : Fin 4, v i * (L⁻¹ * y i) = (∑ i : Fin 4, v i * y i) / L := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hsum, hsum2]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => ?_, ?_, ?_⟩
      · rw [abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL, abs_le]
        have hi := h1 i
        constructor <;> linarith
      · rw [div_lt_div_iff_of_pos_right hL]; linarith
      · rw [div_lt_div_iff_of_pos_right hL]; linarith
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => ?_, ?_, ?_⟩
      · have hi := h1 i
        rw [abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL, abs_le] at hi
        constructor <;> linarith
      · rw [div_lt_div_iff_of_pos_right hL] at h2; linarith
      · rw [div_lt_div_iff_of_pos_right hL] at h3; linarith
  have hvol_B : volume B = ENNReal.ofReal (L ^ 4) * volume A := by
    have htr : volume B = volume ((fun y : Fin 4 → ℝ => shift + y) ⁻¹' B) :=
      (measure_preimage_add volume shift B).symm
    rw [htr, hpre, Measure.addHaar_smul_of_nonneg volume hL.le A, Module.finrank_fin_fun]
  have hA_le := volume_unit_cube_slab_le hv hM hbd
    (α := (α - c * W) / L) (β := (β - c * W) / L)
  change volume B ≤ ENNReal.ofReal (L ^ 3 * (β - α) * M)
  rw [hvol_B]
  calc ENNReal.ofReal (L ^ 4) * volume A
      ≤ ENNReal.ofReal (L ^ 4) * ENNReal.ofReal (((β - c * W) / L - (α - c * W) / L) * M) :=
        mul_le_mul_of_nonneg_left hA_le zero_le
    _ = ENNReal.ofReal (L ^ 4 * (((β - c * W) / L - (α - c * W) / L) * M)) :=
        (ENNReal.ofReal_mul (pow_nonneg hL.le 4)).symm
    _ = ENNReal.ofReal (L ^ 3 * (β - α) * M) := by
        congr 1; field_simp; ring

/-! ### Part 2: Hyperplane Measure Zero & 3D Boundary Volume Transfer -/

/-- Any affine hyperplane `{y : Fin 3 → ℝ | ∑ j, p j * y j = c}` with `p ≠ 0` has 3D volume `0`. -/
lemma measure_hyperplane3_eq_zero {p : Fin 3 → ℝ} (hp : ∃ j0 : Fin 3, p j0 ≠ 0) (c : ℝ) :
    volume {y : Fin 3 → ℝ | ∑ j : Fin 3, p j * y j = c} = 0 := by
  obtain ⟨j0, hj0⟩ := hp
  let S : Set (Fin 3 → ℝ) := {y | ∑ j : Fin 3, p j * y j = c}
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) j0
  let T : Set (ℝ × (Fin 2 → ℝ)) :=
    {q | p j0 * q.1 + ∑ k : Fin 2, p (j0.succAbove k) * q.2 k = c}
  have hpre : e ⁻¹' T = S := by
    ext y
    have he1 : (e y).1 = y j0 := rfl
    have he2 : ∀ k : Fin 2, (e y).2 k = y (j0.succAbove k) := fun _ => rfl
    simp only [Set.mem_preimage, T, S, Set.mem_ofPred_eq, he1, he2]
    rw [Fin.sum_univ_succAbove _ j0]
  have hT_meas : MeasurableSet T :=
    measurableSet_eq_fun
      ((measurable_const.mul measurable_fst).add
        (Finset.measurable_sum _ (fun k _ =>
          measurable_const.mul ((measurable_pi_apply k).comp measurable_snd))))
      measurable_const
  change volume S = 0
  rw [← hpre, hmp.measure_preimage hT_meas.nullMeasurableSet, ← lintegral_indicator_one hT_meas]
  change (∫⁻ a : ℝ × (Fin 2 → ℝ), T.indicator (fun _ => (1 : ℝ≥0∞)) a ∂(volume.prod volume)) = 0
  rw [lintegral_prod_symm _ (measurable_const.indicator hT_meas).aemeasurable]
  apply lintegral_eq_zero_iff (by
    exact (measurable_const.indicator hT_meas).lintegral_prod_left') |>.2
  filter_upwards with w
  show (∫⁻ s : ℝ, T.indicator (fun _ => (1 : ℝ≥0∞)) (s, w)) = 0
  let s0 : ℝ := (c - ∑ k : Fin 2, p (j0.succAbove k) * w k) / p j0
  have hslice : (fun s : ℝ => T.indicator (fun _ => (1 : ℝ≥0∞)) (s, w)) =
      Set.indicator {s0} (fun _ => (1 : ℝ≥0∞)) := by
    funext s
    have hiff : p j0 * s + ∑ k : Fin 2, p (j0.succAbove k) * w k = c ↔ s = s0 := by
      dsimp only [s0]
      constructor
      · intro h; field_simp [hj0]; linarith
      · intro h; rw [h]; field_simp [hj0]; ring
    by_cases hs : s = s0
    · have hmem : (s, w) ∈ T := hiff.2 hs
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (Set.mem_singleton_iff.2 hs)]
    · have hnot : (s, w) ∉ T := mt hiff.1 hs
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem (mt Set.mem_singleton_iff.1 hs)]
  rw [hslice, lintegral_indicator_const (measurableSet_singleton s0), one_mul, Real.volume_singleton]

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

lemma measurableSet_lowerMissCont (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) :
    MeasurableSet (LowerMissCont h v t l) := by
  have m1 : MeasurableSet {y : Fin 3 → ℝ | ∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)} := by
    have : {y : Fin 3 → ℝ | ∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)} =
        Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) (h : ℝ)) := by ext y; simp
    rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have m2 : MeasurableSet {y : Fin 3 → ℝ | t < ∑ j : Fin 3, dropCoord l v j * y j} :=
    measurableSet_lt measurable_const (Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul (measurable_pi_apply j)))
  exact m1.inter m2

lemma measurableSet_upperMissCont (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) :
    MeasurableSet (UpperMissCont h v t l) := by
  have m1 : MeasurableSet {y : Fin 3 → ℝ | ∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)} := by
    have : {y : Fin 3 → ℝ | ∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)} =
        Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) (h : ℝ)) := by ext y; simp
    rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hmax : Measurable (fun y : Fin 3 → ℝ => max (y 0) (max (y 1) (y 2))) :=
    (measurable_pi_apply 0).max ((measurable_pi_apply 1).max (measurable_pi_apply 2))
  have m2 : MeasurableSet {y : Fin 3 → ℝ |
      ((h : ℝ) - max (y 0) (max (y 1) (y 2))) * (∑ i : Fin 4, v i) +
        ∑ j : Fin 3, dropCoord l v j * y j < t - ∑ i : Fin 4, v i} :=
    measurableSet_lt
      (((measurable_const.sub hmax).mul measurable_const).add
        (Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))))
      measurable_const
  exact m1.inter m2

lemma measurableSet_cutCont (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4) :
    MeasurableSet (CutCont h v t l) := by
  have m1 : MeasurableSet {y : Fin 3 → ℝ | ∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)} := by
    have : {y : Fin 3 → ℝ | ∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)} =
        Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) (h : ℝ)) := by ext y; simp
    rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have hmax : Measurable (fun y : Fin 3 → ℝ => max (y 0) (max (y 1) (y 2))) :=
    (measurable_pi_apply 0).max ((measurable_pi_apply 1).max (measurable_pi_apply 2))
  have m2 : MeasurableSet {y : Fin 3 → ℝ | ∑ j : Fin 3, dropCoord l v j * y j < t} :=
    measurableSet_lt (Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul (measurable_pi_apply j))) measurable_const
  have m3 : MeasurableSet {y : Fin 3 → ℝ | t - ∑ i : Fin 4, v i <
      ((h : ℝ) - max (y 0) (max (y 1) (y 2))) * (∑ i : Fin 4, v i) +
        ∑ j : Fin 3, dropCoord l v j * y j} :=
    measurableSet_lt measurable_const
      (((measurable_const.sub hmax).mul measurable_const).add
        (Finset.measurable_sum _ (fun j _ => measurable_const.mul (measurable_pi_apply j))))
  exact m1.inter (m2.inter m3)

/-- `volume (LowerMissCont h v t l) = ENNReal.ofReal (vol3Box h (dropCoord l v) (h * (W - v l) - t))`. -/
lemma volume_lowerMissCont (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ) (l : Fin 4) :
    volume (LowerMissCont h v t l) =
      ENNReal.ofReal (vol3Box h (dropCoord l v) ((h : ℝ) * ((∑ i : Fin 4, v i) - v l) - t)) := by
  let S : Set (Fin 3 → ℝ) :=
    {y | (∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ)) ∧
         ∑ j : Fin 3, dropCoord l v j * y j < (h : ℝ) * ((∑ i : Fin 4, v i) - v l) - t}
  have hsum_drop : ∑ j : Fin 3, dropCoord l v j = (∑ i : Fin 4, v i) - v l := by
    have := Fin.sum_univ_succAbove v l
    unfold dropCoord; linarith
  have hpre : (fun y : Fin 3 → ℝ => (fun _ => (h : ℝ)) - y) ⁻¹' LowerMissCont h v t l = S := by
    ext y
    simp only [Set.mem_preimage, LowerMissCont, S, Set.mem_ofPred_eq, Pi.sub_apply]
    have hdot : ∑ j : Fin 3, dropCoord l v j * ((h : ℝ) - y j) =
        (h : ℝ) * ((∑ i : Fin 4, v i) - v l) - ∑ j : Fin 3, dropCoord l v j * y j := by
      have : ∀ j : Fin 3, dropCoord l v j * ((h : ℝ) - y j) =
          (h : ℝ) * dropCoord l v j - dropCoord l v j * y j := fun j => by ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_drop]
    rw [hdot]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun j => ⟨by linarith [(h1 j).2], by linarith [(h1 j).1]⟩, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun j => ⟨by linarith [(h1 j).2], by linarith [(h1 j).1]⟩, by linarith⟩
  have hmp : MeasurePreserving (fun y : Fin 3 → ℝ => (fun _ => (h : ℝ)) - y) volume volume :=
    Measure.measurePreserving_sub_left volume (fun _ : Fin 3 => (h : ℝ))
  have hvol_eq : volume (LowerMissCont h v t l) = volume S := by
    rw [← hpre]; exact (hmp.measure_preimage (measurableSet_lowerMissCont h v t l).nullMeasurableSet).symm
  rw [hvol_eq]
  have hS_lt : volume S ≠ ⊤ := by
    have hsub : S ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) (h : ℝ)) :=
      fun y hy j _ => hy.1 j
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [volume_pi_pi]
    exact ENNReal.prod_ne_top (fun _ _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [vol3Box_eq_measure (p := dropCoord l v) (fun j => hv _), ENNReal.ofReal_toReal hS_lt]

/-- Explicit index deletion: unique `k : Fin 3` with `m.succAbove k = i` when `i ≠ m`. -/
private def idxDrop (m i : Fin 4) (_h : i ≠ m) : Fin 3 :=
  if hlt : i.1 < m.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩

private lemma succAbove_idxDrop (m i : Fin 4) (h : i ≠ m) : m.succAbove (idxDrop m i h) = i := by
  fin_cases m <;> fin_cases i <;> first | exact (h rfl).elim | decide +revert

private lemma idxDrop_succAbove (m : Fin 4) (k : Fin 3) :
    idxDrop m (m.succAbove k) (Fin.succAbove_ne m k) = k := by
  fin_cases m <;> fin_cases k <;> decide

/-- Coordinate permutation matching lower facet `l` (argmax `m'`) with upper facet `m = l.succAbove m'`. -/
private def sectorPerm (l : Fin 4) (m' : Fin 3) : Equiv.Perm (Fin 3) :=
  let m := l.succAbove m'
  let l' := idxDrop m l (Fin.succAbove_ne l m').symm
  { toFun := fun j =>
      if h : j = m' then l'
      else idxDrop m (l.succAbove j) (fun heq => h (Fin.succAbove_right_injective heq))
    invFun := fun k =>
      if h : k = l' then m'
      else idxDrop l (m.succAbove k) (fun heq => h (by
        have h1 : m.succAbove k = m.succAbove l' := by rw [heq, succAbove_idxDrop]
        exact Fin.succAbove_right_injective h1))
    left_inv := fun j => by
      fin_cases l <;> fin_cases m' <;> fin_cases j <;> decide
    right_inv := fun k => by
      fin_cases l <;> fin_cases m' <;> fin_cases k <;> decide }

private lemma succAbove_sectorPerm_self (l : Fin 4) (m' : Fin 3) :
    (l.succAbove m').succAbove (sectorPerm l m' m') = l := by
  fin_cases l <;> fin_cases m' <;> decide

private lemma succAbove_sectorPerm_ne (l : Fin 4) (m' j : Fin 3) (hj : j ≠ m') :
    (l.succAbove m').succAbove (sectorPerm l m' j) = l.succAbove j := by
  fin_cases l <;> fin_cases m' <;> fin_cases j <;> first | exact (hj rfl).elim | decide

/-- The fiberwise-translation map `T_{m'}(y)_j = if j = m' then h - y m' else y j + h - y m'`
preserves 3D Lebesgue volume. -/
private lemma sectorMap_measurePreserving (h : ℕ) (m' : Fin 3) :
    MeasurePreserving
      (fun y : Fin 3 → ℝ => fun j : Fin 3 => if j = m' then (h : ℝ) - y m' else y j + (h : ℝ) - y m')
      volume volume := by
  let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun y j => if j = m' then (h : ℝ) - y m' else y j + (h : ℝ) - y m'
  have hT_meas : Measurable T := by
    rw [measurable_pi_iff]
    intro j
    by_cases hj : j = m'
    · subst hj
      have heq : (fun y : Fin 3 → ℝ => T y j) = fun y => (h : ℝ) - y j := by funext y; simp [T]
      rw [heq]; exact measurable_const.sub (measurable_pi_apply j)
    · have heq : (fun y : Fin 3 → ℝ => T y j) = fun y => y j + (h : ℝ) - y m' := by
        funext y; simp [T, hj]
      rw [heq]; exact ((measurable_pi_apply j).add measurable_const).sub (measurable_pi_apply m')
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) m'
  have hmpe : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) m'
  have hmap : Measure.map T volume = volume := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hT_meas hA]
    -- Compute volume (T ⁻¹' A) and volume A via e and Tonelli
    have hA1 : volume (T ⁻¹' A) = (volume.prod volume) (e.symm ⁻¹' (T ⁻¹' A)) := by
      have h1 := hmpe.symm.measure_preimage (hT_meas hA).nullMeasurableSet
      exact h1.symm
    have hA2 : volume A = (volume.prod volume) (e.symm ⁻¹' A) :=
      (hmpe.symm.measure_preimage hA.nullMeasurableSet).symm
    rw [hA1, hA2]
    have hmeas1 : MeasurableSet (e.symm ⁻¹' (T ⁻¹' A)) := e.symm.measurable (hT_meas hA)
    have hmeas2 : MeasurableSet (e.symm ⁻¹' A) := e.symm.measurable hA
    rw [← lintegral_indicator_one hmeas1, ← lintegral_indicator_one hmeas2]
    change (∫⁻ a : ℝ × (Fin 2 → ℝ), (e.symm ⁻¹' (T ⁻¹' A)).indicator (fun _ => (1 : ℝ≥0∞)) a
        ∂(volume.prod volume)) =
      ∫⁻ a : ℝ × (Fin 2 → ℝ), (e.symm ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) a
        ∂(volume.prod volume)
    rw [lintegral_prod _ (measurable_const.indicator hmeas1).aemeasurable,
        lintegral_prod _ (measurable_const.indicator hmeas2).aemeasurable]
    -- Change variable s ↦ h - s on the outer ℝ integral
    have hsub := lintegral_sub_left_eq_self (μ := volume)
      (fun s : ℝ => ∫⁻ w : Fin 2 → ℝ,
        (e.symm ⁻¹' (T ⁻¹' A)).indicator (fun _ => (1 : ℝ≥0∞)) (s, w)) (h : ℝ)
    rw [← hsub]
    apply lintegral_congr
    intro s
    -- On the inner Fin 2 → ℝ integral, translate w ↦ w + (fun _ => s)
    have htr := lintegral_add_right_eq_self (μ := volume)
      (fun w : Fin 2 → ℝ =>
        (e.symm ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) (s, w)) (fun _ : Fin 2 => s)
    rw [← htr]
    apply lintegral_congr
    intro w
    have heq : T (e.symm ((h : ℝ) - s, w)) = e.symm (s, w + fun _ => s) := by
      funext j
      simp only [T, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      by_cases hj : j = m'
      · subst hj
        simp only [↓reduceIte, Fin.insertNth_apply_same]; ring
      · simp only [hj, ↓reduceIte]
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
        simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, Pi.add_apply]
        ring
    have hiff : ((h : ℝ) - s, w) ∈ e.symm ⁻¹' (T ⁻¹' A) ↔ (s, w + fun _ => s) ∈ e.symm ⁻¹' A := by
      simp only [Set.mem_preimage, heq]
    by_cases hm : ((h : ℝ) - s, w) ∈ e.symm ⁻¹' (T ⁻¹' A)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.1 hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.2 hm)]
  exact ⟨hT_meas, hmap⟩

/-- **Upper-to-Lower Boundary Volume Transfer (`upper_facet_sum_eq`):**
`∑ m, ENNReal.ofReal (vol3Box h (dropCoord m v) (t - W - h v_m)) = ∑ l, volume (UpperMissCont h v t l)`. -/
theorem upper_facet_sum_eq (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ) :
    let W := ∑ i : Fin 4, v i
    ∑ m : Fin 4, ENNReal.ofReal (vol3Box h (dropCoord m v) (t - W - (h : ℝ) * v m)) =
      ∑ l : Fin 4, volume (UpperMissCont h v t l) := by
  intro W
  -- Upper facet box set V_m and its open argmin sectors V_{m, l'}
  let V : Fin 4 → Set (Fin 3 → ℝ) := fun m =>
    {u | (∀ k : Fin 3, 0 < u k ∧ u k < (h : ℝ)) ∧
         ∑ k : Fin 3, dropCoord m v k * u k < t - W - (h : ℝ) * v m}
  let Vsec : Fin 4 → Fin 3 → Set (Fin 3 → ℝ) := fun m l' =>
    {u | u ∈ V m ∧ ∀ k : Fin 3, k ≠ l' → u l' < u k}
  let Lsec : Fin 4 → Fin 3 → Set (Fin 3 → ℝ) := fun l m' =>
    {y | y ∈ UpperMissCont h v t l ∧ ∀ j : Fin 3, j ≠ m' → y j < y m'}
  -- Measure of the union of diagonal hyperplanes {y_a = y_b} is 0
  let Diag3 : Set (Fin 3 → ℝ) :=
    {y | y 0 = y 1 ∨ y 0 = y 2 ∨ y 1 = y 2}
  have hDiag_zero : volume Diag3 = 0 := by
    have hsub : Diag3 ⊆
        {y : Fin 3 → ℝ | ∑ j : Fin 3, ![1, -1, 0] j * y j = 0} ∪
        ({y : Fin 3 → ℝ | ∑ j : Fin 3, ![1, 0, -1] j * y j = 0} ∪
         {y : Fin 3 → ℝ | ∑ j : Fin 3, ![0, 1, -1] j * y j = 0}) := by
      intro y hy
      simp only [Diag3, Set.mem_ofPred_eq, Set.mem_union] at hy ⊢
      rcases hy with h01 | h02 | h12
      · left; simp [Fin.sum_univ_three, h01]
      · right; left; simp [Fin.sum_univ_three, h02]
      · right; right; simp [Fin.sum_univ_three, h12]
    have z1 := measure_hyperplane3_eq_zero (p := ![1, -1, 0]) ⟨0, by simp⟩ 0
    have z2 := measure_hyperplane3_eq_zero (p := ![1, 0, -1]) ⟨0, by simp⟩ 0
    have z3 := measure_hyperplane3_eq_zero (p := ![0, 1, -1]) ⟨1, by simp⟩ 0
    exact measure_mono_null hsub (measure_union_null z1 (measure_union_null z2 z3))
  -- Step A: volume (V m) = ∑ l' : Fin 3, volume (Vsec m l')
  have hV_part : ∀ m : Fin 4, volume (V m) = ∑ l' : Fin 3, volume (Vsec m l') := by
    intro m
    have hmeas : ∀ l' : Fin 3, MeasurableSet (Vsec m l') := fun l' => by
      have mV : MeasurableSet (V m) := by
        have m1 : MeasurableSet {u : Fin 3 → ℝ | ∀ k : Fin 3, 0 < u k ∧ u k < (h : ℝ)} := by
          have : {u : Fin 3 → ℝ | ∀ k : Fin 3, 0 < u k ∧ u k < (h : ℝ)} =
              Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) (h : ℝ)) := by ext u; simp
          rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
        have m2 : MeasurableSet {u : Fin 3 → ℝ |
            ∑ k : Fin 3, dropCoord m v k * u k < t - W - (h : ℝ) * v m} :=
          measurableSet_lt (Finset.measurable_sum _ (fun k _ =>
            measurable_const.mul (measurable_pi_apply k))) measurable_const
        exact m1.inter m2
      have mLT : MeasurableSet {u : Fin 3 → ℝ | ∀ k : Fin 3, k ≠ l' → u l' < u k} := by
        have : {u : Fin 3 → ℝ | ∀ k : Fin 3, k ≠ l' → u l' < u k} =
            ⋂ k : Fin 3, ⋂ (_ : k ≠ l'), {u : Fin 3 → ℝ | u l' < u k} := by ext u; simp
        rw [this]
        exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
          measurableSet_lt (measurable_pi_apply l') (measurable_pi_apply k)))
      exact mV.inter mLT
    have hdisj : Pairwise (Disjoint on Vsec m) := by
      intro a b hab
      change Disjoint (Vsec m a) (Vsec m b)
      rw [Set.disjoint_left]
      intro u hua hub
      have h1 := hua.2 b hab.symm
      have h2 := hub.2 a hab
      linarith
    have hae : V m =ᵐ[volume] ⋃ l' : Fin 3, Vsec m l' := by
      change ∀ᵐ u : Fin 3 → ℝ ∂volume, (u ∈ V m) = (u ∈ ⋃ l' : Fin 3, Vsec m l')
      rw [ae_iff]
      apply measure_mono_null _ hDiag_zero
      intro u hu
      simp only [Set.mem_ofPred_eq, eq_iff_iff, Set.mem_iUnion] at hu
      by_contra hnd
      simp only [Diag3, Set.mem_ofPred_eq, not_or] at hnd
      obtain ⟨h01, h02, h12⟩ := hnd
      by_cases huV : u ∈ V m
      · have hex : ∃ l' : Fin 3, ∀ k : Fin 3, k ≠ l' → u l' < u k := by
          rcases lt_or_gt_of_ne h01 with hlt01 | hgt01
          · rcases lt_or_gt_of_ne h02 with hlt02 | hgt02
            · exact ⟨0, fun k hk => by fin_cases k <;> [exact (hk rfl).elim; exact hlt01; exact hlt02]⟩
            · exact ⟨2, fun k hk => by fin_cases k <;> [exact hgt02; exact hgt02.trans hlt01; exact (hk rfl).elim]⟩
          · rcases lt_or_gt_of_ne h12 with hlt12 | hgt12
            · exact ⟨1, fun k hk => by fin_cases k <;> [exact hgt01; exact (hk rfl).elim; exact hlt12]⟩
            · exact ⟨2, fun k hk => by fin_cases k <;> [exact hgt12.trans hgt01; exact hgt12; exact (hk rfl).elim]⟩
        obtain ⟨l', hl'⟩ := hex
        exact hu ⟨fun _ => ⟨l', huV, hl'⟩, fun _ => huV⟩
      · exact hu ⟨fun h => (huV h).elim, fun ⟨_, hl'⟩ => hl'.1⟩
    rw [measure_congr hae, measure_iUnion hdisj hmeas, tsum_fintype]
  -- Step B: volume (UpperMissCont h v t l) = ∑ m' : Fin 3, volume (Lsec l m')
  have hL_part : ∀ l : Fin 4, volume (UpperMissCont h v t l) = ∑ m' : Fin 3, volume (Lsec l m') := by
    intro l
    have hmeas : ∀ m' : Fin 3, MeasurableSet (Lsec l m') := fun m' => by
      have mLT : MeasurableSet {y : Fin 3 → ℝ | ∀ j : Fin 3, j ≠ m' → y j < y m'} := by
        have : {y : Fin 3 → ℝ | ∀ j : Fin 3, j ≠ m' → y j < y m'} =
            ⋂ j : Fin 3, ⋂ (_ : j ≠ m'), {y : Fin 3 → ℝ | y j < y m'} := by ext y; simp
        rw [this]
        exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
          measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply m')))
      exact (measurableSet_upperMissCont h v t l).inter mLT
    have hdisj : Pairwise (Disjoint on Lsec l) := by
      intro a b hab
      change Disjoint (Lsec l a) (Lsec l b)
      rw [Set.disjoint_left]
      intro y hya hyb
      have h1 := hya.2 b hab.symm
      have h2 := hyb.2 a hab
      linarith
    have hae : UpperMissCont h v t l =ᵐ[volume] ⋃ m' : Fin 3, Lsec l m' := by
      change ∀ᵐ y : Fin 3 → ℝ ∂volume, (y ∈ UpperMissCont h v t l) = (y ∈ ⋃ m' : Fin 3, Lsec l m')
      rw [ae_iff]
      apply measure_mono_null _ hDiag_zero
      intro y hy
      simp only [Set.mem_ofPred_eq, eq_iff_iff, Set.mem_iUnion] at hy
      by_contra hnd
      simp only [Diag3, Set.mem_ofPred_eq, not_or] at hnd
      obtain ⟨h01, h02, h12⟩ := hnd
      by_cases hyU : y ∈ UpperMissCont h v t l
      · have hex : ∃ m' : Fin 3, ∀ j : Fin 3, j ≠ m' → y j < y m' := by
          rcases lt_or_gt_of_ne h01 with hlt01 | hgt01
          · rcases lt_or_gt_of_ne h12 with hlt12 | hgt12
            · exact ⟨2, fun j hj => by fin_cases j <;> [exact hlt01.trans hlt12; exact hlt12; exact (hj rfl).elim]⟩
            · exact ⟨1, fun j hj => by fin_cases j <;> [exact hlt01; exact (hj rfl).elim; exact hgt12]⟩
          · rcases lt_or_gt_of_ne h02 with hlt02 | hgt02
            · exact ⟨2, fun j hj => by fin_cases j <;> [exact hlt02; exact hgt01.trans hlt02; exact (hj rfl).elim]⟩
            · exact ⟨0, fun j hj => by fin_cases j <;> [exact (hj rfl).elim; exact hgt01; exact hgt02]⟩
        obtain ⟨m', hm'⟩ := hex
        exact hy ⟨fun _ => ⟨m', hyU, hm'⟩, fun _ => hyU⟩
      · exact hy ⟨fun h => (hyU h).elim, fun ⟨_, hm'⟩ => hm'.1⟩
    rw [measure_congr hae, measure_iUnion hdisj hmeas, tsum_fintype]
  -- Step C: For each (l, m'), volume (Lsec l m') = volume (Vsec (l.succAbove m') (sectorPerm l m' m'))
  have hsec_eq : ∀ (l : Fin 4) (m' : Fin 3),
      volume (Lsec l m') = volume (Vsec (l.succAbove m') (sectorPerm l m' m')) := by
    intro l m'
    set m := l.succAbove m'
    set σ := sectorPerm l m'
    set l' := σ m'
    let T : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
      fun y j => if j = m' then (h : ℝ) - y m' else y j + (h : ℝ) - y m'
    let P : (Fin 3 → ℝ) ≃ᵐ (Fin 3 → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) σ
    have hmpT : MeasurePreserving T volume volume := sectorMap_measurePreserving h m'
    have hmpP : MeasurePreserving P volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) σ
    have hmpPT : MeasurePreserving (P ∘ T) volume volume := hmpP.comp hmpT
    have hpre : (P ∘ T) ⁻¹' (Vsec m l') = Lsec l m' := by
      ext y
      simp only [Set.mem_preimage, Function.comp_apply, P, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_eq_cast, cast_eq, Vsec, V, Lsec, UpperMissCont, Set.mem_ofPred_eq]
      -- Compute ∑ k, dropCoord m v k * T y (σ.symm k) + h * v m
      have hsum_eq : ∑ k : Fin 3, dropCoord m v k * T y (σ.symm k) =
          ((h : ℝ) - y m') * W + ∑ j : Fin 3, dropCoord l v j * y j - (h : ℝ) * v m := by
        have hcomp := Equiv.sum_comp σ (fun k => dropCoord m v k * T y (σ.symm k))
        simp only [Equiv.symm_apply_apply] at hcomp
        rw [← hcomp]
        have hterm : ∀ j : Fin 3,
            dropCoord m v (σ j) * T y j =
            if j = m' then v l * ((h : ℝ) - y m')
            else dropCoord l v j * (y j + (h : ℝ) - y m') := by
          intro j
          by_cases hj : j = m'
          · subst hj
            have hs : dropCoord m v (σ j) = v l := by
              unfold dropCoord; exact congrArg v (succAbove_sectorPerm_self l j)
            simp only [hs, T, ↓reduceIte]
          · have hs : dropCoord m v (σ j) = dropCoord l v j := by
              unfold dropCoord; exact congrArg v (succAbove_sectorPerm_ne l m' j hj)
            simp only [hs, T, hj, ↓reduceIte]
        simp_rw [hterm]
        have hsplit := Finset.sum_ite_eq' (Finset.univ : Finset (Fin 3)) m'
          (fun j => if j = m' then v l * ((h : ℝ) - y m')
                    else dropCoord l v j * (y j + (h : ℝ) - y m'))
        -- Evaluate explicitly over Fin 3
        have hW4 : W = v l + ∑ j : Fin 3, dropCoord l v j := by
          dsimp only [W, dropCoord]; exact Fin.sum_univ_succAbove v l
        have hvm : v m = dropCoord l v m' := rfl
        rw [hW4, hvm, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
        fin_cases m' <;> simp <;> ring
      rw [hsum_eq]
      constructor
      · rintro ⟨⟨hB, hdot⟩, hmin⟩
        have hy_m'_hi : y m' < (h : ℝ) := by
          have hm0 := hB l'
          simp only [l', Equiv.symm_apply_apply, T, ↓reduceIte] at hm0; linarith
        have hy_m'_lo : 0 < y m' := by
          have hm0 := hB l'
          simp only [l', Equiv.symm_apply_apply, T, ↓reduceIte] at hm0; linarith
        have hlt_all : ∀ j : Fin 3, j ≠ m' → y j < y m' := by
          intro j hj
          have hbj := hB (σ j)
          simp only [Equiv.symm_apply_apply, T, hj, ↓reduceIte] at hbj
          linarith
        have hpos_all : ∀ j : Fin 3, 0 < y j := by
          intro j
          by_cases hj : j = m'
          · subst hj; exact hy_m'_lo
          · have hmj := hmin (σ j) (fun heq => hj (σ.injective heq))
            simp only [l', Equiv.symm_apply_apply, T, hj, ↓reduceIte] at hmj
            linarith
        have hmax_eq : max (y 0) (max (y 1) (y 2)) = y m' := by
          have hle : ∀ j : Fin 3, y j ≤ y m' := fun j =>
            if hj : j = m' then hj ▸ le_rfl else (hlt_all j hj).le
          apply le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2)))
          fin_cases m'
          · exact le_max_left _ _
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_right _ _)
        refine ⟨⟨fun j => ⟨hpos_all j, ?_⟩, ?_⟩, hlt_all⟩
        · by_cases hj : j = m'
          · subst hj; exact hy_m'_hi
          · exact (hlt_all j hj).trans hy_m'_hi
        · rw [hmax_eq]; linarith
      · rintro ⟨⟨hyB, hdot⟩, hmax⟩
        have hmax_eq : max (y 0) (max (y 1) (y 2)) = y m' := by
          have hle : ∀ j : Fin 3, y j ≤ y m' := fun j =>
            if hj : j = m' then hj ▸ le_rfl else (hmax j hj).le
          apply le_antisymm (max_le (hle 0) (max_le (hle 1) (hle 2)))
          fin_cases m'
          · exact le_max_left _ _
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_right _ _)
        rw [hmax_eq] at hdot
        refine ⟨⟨fun k => ?_, by linarith⟩, fun k hk => ?_⟩
        · by_cases hkl : k = l'
          · subst hkl
            simp only [l', Equiv.symm_apply_apply, T, ↓reduceIte]
            exact ⟨by linarith [(hyB m').2], by linarith [(hyB m').1]⟩
          · have hne : σ.symm k ≠ m' := fun heq =>
              hkl (by rw [show l' = σ m' from rfl, ← heq, Equiv.apply_symm_apply])
            simp only [T, hne, ↓reduceIte]
            have hlt := hmax (σ.symm k) hne
            exact ⟨by linarith [(hyB (σ.symm k)).1, (hyB m').2], by linarith⟩
        · have hne : σ.symm k ≠ m' := fun heq =>
            hk (by rw [show l' = σ m' from rfl, ← heq, Equiv.apply_symm_apply])
          simp only [l', Equiv.symm_apply_apply, T, hne, ↓reduceIte]
          linarith [(hyB (σ.symm k)).1]
    have hVsec_meas : MeasurableSet (Vsec m l') := by
      have mV : MeasurableSet (V m) := by
        have m1 : MeasurableSet {u : Fin 3 → ℝ | ∀ k : Fin 3, 0 < u k ∧ u k < (h : ℝ)} := by
          have : {u : Fin 3 → ℝ | ∀ k : Fin 3, 0 < u k ∧ u k < (h : ℝ)} =
              Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) (h : ℝ)) := by ext u; simp
          rw [this]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
        have m2 : MeasurableSet {u : Fin 3 → ℝ |
            ∑ k : Fin 3, dropCoord m v k * u k < t - W - (h : ℝ) * v m} :=
          measurableSet_lt (Finset.measurable_sum _ (fun k _ =>
            measurable_const.mul (measurable_pi_apply k))) measurable_const
        exact m1.inter m2
      have mLT : MeasurableSet {u : Fin 3 → ℝ | ∀ k : Fin 3, k ≠ l' → u l' < u k} := by
        have : {u : Fin 3 → ℝ | ∀ k : Fin 3, k ≠ l' → u l' < u k} =
            ⋂ k : Fin 3, ⋂ (_ : k ≠ l'), {u : Fin 3 → ℝ | u l' < u k} := by ext u; simp
        rw [this]
        exact MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun _ =>
          measurableSet_lt (measurable_pi_apply l') (measurable_pi_apply k)))
      exact mV.inter mLT
    rw [← hpre]
    exact hmpPT.measure_preimage hVsec_meas.nullMeasurableSet
  -- Step D: Biject the 12 pairs (l, m') ↔ (m, l')
  have hvol_V : ∀ m : Fin 4,
      ENNReal.ofReal (vol3Box h (dropCoord m v) (t - W - (h : ℝ) * v m)) = volume (V m) := by
    intro m
    have hV_lt : volume (V m) ≠ ⊤ := by
      have hsub : V m ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) (h : ℝ)) :=
        fun u hu k _ => hu.1 k
      refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
      rw [volume_pi_pi]
      exact ENNReal.prod_ne_top (fun _ _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    rw [vol3Box_eq_measure (p := dropCoord m v) (fun j => hv _), ENNReal.ofReal_toReal hV_lt]
  simp_rw [hvol_V, hV_part, hL_part]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let pairEquiv : (Fin 4 × Fin 3) ≃ (Fin 4 × Fin 3) :=
    { toFun := fun p => (p.1.succAbove p.2, sectorPerm p.1 p.2 p.2)
      invFun := fun q => (q.1.succAbove q.2, sectorPerm q.1 q.2 q.2)
      left_inv := fun p => by
        rcases p with ⟨l, m'⟩
        fin_cases l <;> fin_cases m' <;> decide
      right_inv := fun q => by
        rcases q with ⟨m, l'⟩
        fin_cases m <;> fin_cases l' <;> decide }
  symm
  exact Fintype.sum_equiv pairEquiv _ _ (fun p => hsec_eq p.1 p.2)

/-! ### Part 3: Partition of `(0, h)³` and Diagonal Shear Bound (`vol_Kprime_le_of_density_bound`) -/

/-- Exact volume identity `∑ l, (volume (CutCont h v t l)).toReal = 4 * h³ - volUL`. -/
lemma vol_cutCont_sum_eq (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ) :
    let W := ∑ i : Fin 4, v i
    let volUL := ∑ l : Fin 4,
      (vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) +
       vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l))
    ∑ l : Fin 4, (volume (CutCont h v t l)).toReal = 4 * (h : ℝ) ^ 3 - volUL := by
  intro W volUL
  have hW : 0 < W := by
    dsimp only [W]; rw [Fin.sum_univ_four]; linarith [hv 0, hv 1, hv 2, hv 3]
  -- For each l, volume (LowerMissCont l) + volume (UpperMissCont l) + volume (CutCont l) = ofReal (h³)
  have hpart_l : ∀ l : Fin 4,
      volume (LowerMissCont h v t l) + volume (UpperMissCont h v t l) +
        volume (CutCont h v t l) = ENNReal.ofReal ((h : ℝ) ^ 3) := by
    intro l
    let Box3 : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ => Set.Ioo (0 : ℝ) (h : ℝ))
    have hBox_vol : volume Box3 = ENNReal.ofReal ((h : ℝ) ^ 3) := by
      rw [volume_pi_pi]
      simp only [Real.volume_Ioo, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (Nat.cast_nonneg h)]
    have hd1 : Disjoint (LowerMissCont h v t l) (UpperMissCont h v t l) := by
      rw [Set.disjoint_left]
      intro y hyL hyU
      have hmax_lt : max (y 0) (max (y 1) (y 2)) < (h : ℝ) :=
        max_lt (hyL.1 0).2 (max_lt (hyL.1 1).2 (hyL.1 2).2)
      have hpos : 0 < ((h : ℝ) - max (y 0) (max (y 1) (y 2))) * W :=
        mul_pos (by linarith) hW
      have h1 : t < ∑ j : Fin 3, dropCoord l v j * y j := hyL.2
      have h2 : ((h : ℝ) - max (y 0) (max (y 1) (y 2))) * W +
          ∑ j : Fin 3, dropCoord l v j * y j < t - W := hyU.2
      linarith
    have hd2 : Disjoint (LowerMissCont h v t l ∪ UpperMissCont h v t l) (CutCont h v t l) := by
      rw [Set.disjoint_left]
      rintro y (hyL | hyU) hyC
      · linarith [hyL.2, hyC.2.1]
      · linarith [hyU.2, hyC.2.2]
    have hae : Box3 =ᵐ[volume]
        (LowerMissCont h v t l ∪ UpperMissCont h v t l) ∪ CutCont h v t l := by
      -- Difference is contained in 4 hyperplanes of measure 0!
      let H0 : Set (Fin 3 → ℝ) := {y | ∑ j : Fin 3, dropCoord l v j * y j = t}
      let Hm : Fin 3 → Set (Fin 3 → ℝ) := fun m' =>
        {y | ∑ j : Fin 3, (dropCoord l v j - if j = m' then W else 0) * y j =
             t - W - (h : ℝ) * W}
      have hH0 : volume H0 = 0 :=
        measure_hyperplane3_eq_zero ⟨0, ne_of_gt (hv _)⟩ t
      have hHm : ∀ m' : Fin 3, volume (Hm m') = 0 := fun m' => by
        refine measure_hyperplane3_eq_zero ⟨m', ?_⟩ _
        simp only [↓reduceIte]
        have hlt : dropCoord l v m' < W := by
          dsimp only [W, dropCoord]
          have hsum := Fin.sum_univ_succAbove v l
          have hother : 0 < v l := hv l
          have hnn : ∀ j : Fin 3, 0 ≤ v (l.succAbove j) := fun j => (hv _).le
          have hge : v (l.succAbove m') ≤ ∑ j : Fin 3, v (l.succAbove j) :=
            Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ m')
          linarith
        linarith
      have hnull : volume (H0 ∪ (Hm 0 ∪ (Hm 1 ∪ Hm 2))) = 0 :=
        measure_union_null hH0 (measure_union_null (hHm 0) (measure_union_null (hHm 1) (hHm 2)))
      change ∀ᵐ y : Fin 3 → ℝ ∂volume,
        (y ∈ Box3) = (y ∈ (LowerMissCont h v t l ∪ UpperMissCont h v t l) ∪ CutCont h v t l)
      rw [ae_iff]
      apply measure_mono_null _ hnull
      intro y hy
      simp only [Set.mem_ofPred_eq, eq_iff_iff] at hy
      by_cases hyB : y ∈ Box3
      · have hbox : ∀ j : Fin 3, 0 < y j ∧ y j < (h : ℝ) := fun j => hyB j (Set.mem_univ j)
        have hnotU : y ∉ (LowerMissCont h v t l ∪ UpperMissCont h v t l) ∪ CutCont h v t l :=
          fun hm => hy ⟨fun _ => hm, fun _ => hyB⟩
        simp only [Set.mem_union, not_or] at hnotU
        obtain ⟨⟨hnL, hnU⟩, hnC⟩ := hnotU
        by_cases h1 : t < ∑ j : Fin 3, dropCoord l v j * y j
        · exact (hnL ⟨hbox, h1⟩).elim
        · by_cases h1eq : ∑ j : Fin 3, dropCoord l v j * y j = t
          · exact Or.inl h1eq
          · have h1lt : ∑ j : Fin 3, dropCoord l v j * y j < t :=
              lt_of_le_of_ne (le_of_not_gt h1) h1eq
            by_cases h2 : ((h : ℝ) - max (y 0) (max (y 1) (y 2))) * W +
                ∑ j : Fin 3, dropCoord l v j * y j < t - W
            · exact (hnU ⟨hbox, h2⟩).elim
            · have h2eq : ((h : ℝ) - max (y 0) (max (y 1) (y 2))) * W +
                  ∑ j : Fin 3, dropCoord l v j * y j = t - W := by
                by_contra hne
                exact hnC ⟨hbox, h1lt, lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm hne)⟩
              right
              have hmax_mem : max (y 0) (max (y 1) (y 2)) = y 0 ∨
                  max (y 0) (max (y 1) (y 2)) = y 1 ∨
                  max (y 0) (max (y 1) (y 2)) = y 2 := by
                rcases max_choice (y 0) (max (y 1) (y 2)) with h0 | h12
                · exact Or.inl h0
                · rcases max_choice (y 1) (y 2) with h1' | h2'
                  · exact Or.inr (Or.inl (h12.trans h1'))
                  · exact Or.inr (Or.inr (h12.trans h2'))
              rcases hmax_mem with hm0 | hm1 | hm2
              · left; simp only [Hm, Set.mem_ofPred_eq, Fin.sum_univ_three]
                simp only [Fin.sum_univ_three] at h2eq; rw [hm0] at h2eq; simp; linarith
              · right; left; simp only [Hm, Set.mem_ofPred_eq, Fin.sum_univ_three]
                simp only [Fin.sum_univ_three] at h2eq; rw [hm1] at h2eq; simp; linarith
              · right; right; simp only [Hm, Set.mem_ofPred_eq, Fin.sum_univ_three]
                simp only [Fin.sum_univ_three] at h2eq; rw [hm2] at h2eq; simp; linarith
      · exfalso
        have hm : y ∈ (LowerMissCont h v t l ∪ UpperMissCont h v t l) ∪ CutCont h v t l := by
          by_contra hnm; exact hy ⟨fun h => (hyB h).elim, fun h => (hnm h).elim⟩
        rcases hm with (hL | hU) | hC
        · exact hyB (fun j _ => hL.1 j)
        · exact hyB (fun j _ => hU.1 j)
        · exact hyB (fun j _ => hC.1 j)
    rw [← hBox_vol, measure_congr hae,
        measure_union hd2 (measurableSet_cutCont h v t l),
        measure_union hd1 (measurableSet_upperMissCont h v t l)]
  -- Sum over l : Fin 4 and convert to ℝ
  have hsum_enn :
      (∑ l : Fin 4, volume (LowerMissCont h v t l)) +
      (∑ l : Fin 4, volume (UpperMissCont h v t l)) +
      (∑ l : Fin 4, volume (CutCont h v t l)) =
      ENNReal.ofReal (4 * (h : ℝ) ^ 3) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simp_rw [hpart_l]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  have hL_sum : ∑ l : Fin 4, volume (LowerMissCont h v t l) =
      ∑ l : Fin 4, ENNReal.ofReal (vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t)) :=
    Finset.sum_congr rfl (fun l _ => volume_lowerMissCont h hv t l)
  have hU_sum : ∑ l : Fin 4, volume (UpperMissCont h v t l) =
      ∑ m : Fin 4, ENNReal.ofReal (vol3Box h (dropCoord m v) (t - W - (h : ℝ) * v m)) :=
    (upper_facet_sum_eq h hv t).symm
  have hvol_nn : ∀ (p : Fin 3 → ℝ), (∀ j, 0 < p j) → ∀ c : ℝ, 0 ≤ vol3Box h p c := by
    intro p hp c
    rw [vol3Box_eq_measure hp]
    exact ENNReal.toReal_nonneg
  have hfin_cut : ∀ l : Fin 4, volume (CutCont h v t l) ≠ ⊤ := fun l => by
    have hle : volume (CutCont h v t l) ≤ ENNReal.ofReal ((h : ℝ) ^ 3) := by
      rw [← hpart_l l]; exact le_add_self
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hfin_L : ∑ l : Fin 4, volume (LowerMissCont h v t l) ≠ ⊤ := by
    rw [hL_sum]; exact ENNReal.sum_ne_top.2 (fun _ _ => ENNReal.ofReal_ne_top)
  have hfin_U : ∑ l : Fin 4, volume (UpperMissCont h v t l) ≠ ⊤ := by
    rw [hU_sum]; exact ENNReal.sum_ne_top.2 (fun _ _ => ENNReal.ofReal_ne_top)
  have hfin_C : ∑ l : Fin 4, volume (CutCont h v t l) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun l _ => hfin_cut l)
  have hreal := congrArg ENNReal.toReal hsum_enn
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hfin_L, hfin_U⟩) hfin_C,
      ENNReal.toReal_add hfin_L hfin_U,
      ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [hL_sum, hU_sum,
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun l _ => hfin_cut l)] at hreal
  have htoR1 : ∑ l : Fin 4, (ENNReal.ofReal (vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t))).toReal =
      ∑ l : Fin 4, vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) :=
    Finset.sum_congr rfl (fun l _ => ENNReal.toReal_ofReal (hvol_nn _ (fun j => hv _) _))
  have htoR2 : ∑ m : Fin 4, (ENNReal.ofReal (vol3Box h (dropCoord m v) (t - W - (h : ℝ) * v m))).toReal =
      ∑ m : Fin 4, vol3Box h (dropCoord m v) (t - W - (h : ℝ) * v m) :=
    Finset.sum_congr rfl (fun m _ => ENNReal.toReal_ofReal (hvol_nn _ (fun j => hv _) _))
  rw [htoR1, htoR2] at hreal
  have hvolUL_split : volUL =
      (∑ l : Fin 4, vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t)) +
      (∑ l : Fin 4, vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l)) := by
    dsimp only [volUL]; exact Finset.sum_add_distrib
  linarith

/-- The 4D diagonal shear `Φ_l(w)_i = if i = l then w l else w i + w l` preserves 4D volume. -/
private lemma diagShear4_measurePreserving (l : Fin 4) :
    MeasurePreserving
      (fun w : Fin 4 → ℝ => fun i : Fin 4 => if i = l then w l else w i + w l)
      volume volume := by
  let Φ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun w i => if i = l then w l else w i + w l
  have hΦ_meas : Measurable Φ := by
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i = l
    · subst hi
      have heq : (fun w : Fin 4 → ℝ => Φ w i) = fun w => w i := by funext w; simp [Φ]
      rw [heq]; exact measurable_pi_apply i
    · have heq : (fun w : Fin 4 → ℝ => Φ w i) = fun w => w i + w l := by funext w; simp [Φ, hi]
      rw [heq]; exact (measurable_pi_apply i).add (measurable_pi_apply l)
  let e : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) l
  have hmpe : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) l
  have hmap : Measure.map Φ volume = volume := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hΦ_meas hA]
    have hA1 : volume (Φ ⁻¹' A) = (volume.prod volume) (e.symm ⁻¹' (Φ ⁻¹' A)) :=
      (hmpe.symm.measure_preimage (hΦ_meas hA).nullMeasurableSet).symm
    have hA2 : volume A = (volume.prod volume) (e.symm ⁻¹' A) :=
      (hmpe.symm.measure_preimage hA.nullMeasurableSet).symm
    rw [hA1, hA2]
    have hm1 : MeasurableSet (e.symm ⁻¹' (Φ ⁻¹' A)) := e.symm.measurable (hΦ_meas hA)
    have hm2 : MeasurableSet (e.symm ⁻¹' A) := e.symm.measurable hA
    rw [← lintegral_indicator_one hm1, ← lintegral_indicator_one hm2]
    change (∫⁻ a : ℝ × (Fin 3 → ℝ), (e.symm ⁻¹' (Φ ⁻¹' A)).indicator (fun _ => (1 : ℝ≥0∞)) a
        ∂(volume.prod volume)) =
      ∫⁻ a : ℝ × (Fin 3 → ℝ), (e.symm ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) a
        ∂(volume.prod volume)
    rw [lintegral_prod _ (measurable_const.indicator hm1).aemeasurable,
        lintegral_prod _ (measurable_const.indicator hm2).aemeasurable]
    apply lintegral_congr
    intro s
    have htr := lintegral_add_right_eq_self (μ := volume)
      (fun y : Fin 3 → ℝ => (e.symm ⁻¹' A).indicator (fun _ => (1 : ℝ≥0∞)) (s, y))
      (fun _ : Fin 3 => s)
    rw [← htr]
    apply lintegral_congr
    intro y
    have heq : Φ (e.symm (s, y)) = e.symm (s, y + fun _ => s) := by
      funext i
      simp only [Φ, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      by_cases hi : i = l
      · subst hi; simp
      · simp only [hi, ↓reduceIte]
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    have hiff : (s, y) ∈ e.symm ⁻¹' (Φ ⁻¹' A) ↔ (s, y + fun _ => s) ∈ e.symm ⁻¹' A := by
      simp only [Set.mem_preimage, heq]
    by_cases hm : (s, y) ∈ e.symm ⁻¹' (Φ ⁻¹' A)
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.1 hm)]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.2 hm)]
  exact ⟨hΦ_meas, hmap⟩

/-- **Main 4D Section Volume Inequality (`vol_Kprime_le_of_density_bound`):**
If `v > 0` with `W = ∑ v` and `densityList [v 0, v 1, v 2, v 3] y ≤ C / W` (`C ≥ 0`) for all `y`,
then `4 * h³ - volUL ≤ C * (h + 1)³` for every `h : ℕ`. -/
theorem vol_Kprime_le_of_density_bound (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) (t : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ y : ℝ, densityList [v 0, v 1, v 2, v 3] y ≤ C / (∑ i : Fin 4, v i)) :
    let W := ∑ i : Fin 4, v i
    let volUL := ∑ l : Fin 4,
      (vol3Box h (dropCoord l v) ((h : ℝ) * (W - v l) - t) +
       vol3Box h (dropCoord l v) (t - W - (h : ℝ) * v l))
    4 * (h : ℝ) ^ 3 - volUL ≤ C * ((h : ℝ) + 1) ^ 3 := by
  intro W volUL
  have hW : 0 < W := by
    dsimp only [W]; rw [Fin.sum_univ_four]; linarith [hv 0, hv 1, hv 2, hv 3]
  rw [← vol_cutCont_sum_eq h hv t]
  -- Prove for every ε > 0 that ∑ l, (volume (CutCont h v t l)).toReal ≤ C * (h + 1 + 2 * ε)³
  have hε_bound : ∀ ε : ℝ, 0 < ε →
      ∑ l : Fin 4, (volume (CutCont h v t l)).toReal ≤ C * ((h : ℝ) + 1 + 2 * ε) ^ 3 := by
    intro ε hε
    let nR : ℝ := (h : ℝ) + 1
    let Slab : Set (Fin 4 → ℝ) :=
      {x | (∀ i : Fin 4, nR / 2 - (nR + 2 * ε) / 2 ≤ x i ∧
                         x i ≤ nR / 2 + (nR + 2 * ε) / 2) ∧
           t - ε * W < ∑ i : Fin 4, v i * x i ∧ ∑ i : Fin 4, v i * x i < t + ε * W}
    -- For each l : Fin 4, define the sheared slab slice D l ⊆ Slab
    let sStar : Fin 4 → (Fin 3 → ℝ) → ℝ := fun l y =>
      (t - ∑ j : Fin 3, dropCoord l v j * y j) / W
    let E : Fin 4 → Set (Fin 4 → ℝ) := fun l =>
      {w | dropCoord l w ∈ CutCont h v t l ∧ |w l - sStar l (dropCoord l w)| < ε}
    let Φ : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun l w i =>
      if i = l then w l else w i + w l
    let Ψ : Fin 4 → (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun l x i =>
      if i = l then x l else x i - x l
    let D : Fin 4 → Set (Fin 4 → ℝ) := fun l => Ψ l ⁻¹' E l
    have hΦΨ : ∀ (l : Fin 4) (w : Fin 4 → ℝ), Ψ l (Φ l w) = w := fun l w => by
      funext i; dsimp only [Φ, Ψ]; by_cases hi : i = l <;> simp [hi]
    have hΨΦ : ∀ (l : Fin 4) (x : Fin 4 → ℝ), Φ l (Ψ l x) = x := fun l x => by
      funext i; dsimp only [Φ, Ψ]; by_cases hi : i = l <;> simp [hi]
    have hE_meas : ∀ l : Fin 4, MeasurableSet (E l) := fun l => by
      have mdrop : Measurable (fun w : Fin 4 → ℝ => dropCoord l w) := by
        rw [measurable_pi_iff]; intro j; exact measurable_pi_apply (l.succAbove j)
      have m1 : MeasurableSet {w : Fin 4 → ℝ | dropCoord l w ∈ CutCont h v t l} :=
        (measurableSet_cutCont h v t l).preimage mdrop
      have ms : Measurable (fun w : Fin 4 → ℝ => sStar l (dropCoord l w)) :=
        (measurable_const.sub (Finset.measurable_sum _ (fun j _ =>
          measurable_const.mul (measurable_pi_apply (l.succAbove j))))).div_const W
      have m2 : MeasurableSet {w : Fin 4 → ℝ | |w l - sStar l (dropCoord l w)| < ε} :=
        measurableSet_lt (continuous_abs.measurable.comp ((measurable_pi_apply l).sub ms))
          measurable_const
      exact m1.inter m2
    have hD_meas : ∀ l : Fin 4, MeasurableSet (D l) := fun l => by
      have hΨ_meas : Measurable (Ψ l) := by
        rw [measurable_pi_iff]; intro i
        by_cases hi : i = l
        · subst hi
          have heq : (fun x : Fin 4 → ℝ => Ψ i x i) = fun x => x i := by funext x; simp [Ψ]
          rw [heq]; exact measurable_pi_apply i
        · have heq : (fun x : Fin 4 → ℝ => Ψ l x i) = fun x => x i - x l := by funext x; simp [Ψ, hi]
          rw [heq]; exact (measurable_pi_apply i).sub (measurable_pi_apply l)
      exact hΨ_meas (hE_meas l)
    -- Step 1: volume (D l) = volume (E l) = ofReal (2 * ε) * volume (CutCont h v t l)
    have hvol_D : ∀ l : Fin 4,
        volume (D l) = ENNReal.ofReal (2 * ε) * volume (CutCont h v t l) := by
      intro l
      have hpre : Φ l ⁻¹' D l = E l := by
        ext w; simp only [Set.mem_preimage, D, hΦΨ]
      have h1 : volume (D l) = volume (E l) := by
        rw [← hpre]
        exact ((diagShear4_measurePreserving l).measure_preimage (hD_meas l).nullMeasurableSet).symm
      rw [h1]
      let e : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) l
      have hmpe : MeasurePreserving e volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ => ℝ) l
      rw [← hmpe.symm.measure_preimage (hE_meas l).nullMeasurableSet]
      have hmeas_pre : MeasurableSet (e.symm ⁻¹' E l) := e.symm.measurable (hE_meas l)
      rw [← lintegral_indicator_one hmeas_pre]
      change (∫⁻ a : ℝ × (Fin 3 → ℝ), (e.symm ⁻¹' E l).indicator (fun _ => (1 : ℝ≥0∞)) a
          ∂(volume.prod volume)) = _
      rw [lintegral_prod_symm _ (measurable_const.indicator hmeas_pre).aemeasurable]
      have hslice : ∀ y : Fin 3 → ℝ,
          ∫⁻ s : ℝ, (e.symm ⁻¹' E l).indicator (fun _ => (1 : ℝ≥0∞)) (s, y) =
          (CutCont h v t l).indicator (fun _ => ENNReal.ofReal (2 * ε)) y := by
        intro y
        have hdrop_eq : dropCoord l (e.symm (0, y)) = y := by
          funext j; simp [dropCoord, e]
        by_cases hy : y ∈ CutCont h v t l
        · rw [Set.indicator_of_mem hy]
          have hpt : (fun s : ℝ => (e.symm ⁻¹' E l).indicator (fun _ => (1 : ℝ≥0∞)) (s, y)) =
              Set.indicator (Set.Ioo (sStar l y - ε) (sStar l y + ε)) (fun _ => (1 : ℝ≥0∞)) := by
            funext s
            have hd : dropCoord l (e.symm (s, y)) = y := by
              funext j; simp [dropCoord, e]
            have hself : e.symm (s, y) l = s := by
              simp [e]
            have hmem : e.symm (s, y) ∈ E l ↔ s ∈ Set.Ioo (sStar l y - ε) (sStar l y + ε) := by
              simp only [E, Set.mem_ofPred_eq, hd, hself, Set.mem_Ioo, abs_lt]
              constructor
              · rintro ⟨_, hlo, hhi⟩; exact ⟨by linarith, by linarith⟩
              · rintro ⟨hlo, hhi⟩; exact ⟨hy, by linarith, by linarith⟩
            by_cases hs : s ∈ Set.Ioo (sStar l y - ε) (sStar l y + ε)
            · rw [Set.indicator_of_mem (show (s, y) ∈ e.symm ⁻¹' E l from hmem.2 hs),
                  Set.indicator_of_mem hs]
            · rw [Set.indicator_of_notMem (show (s, y) ∉ e.symm ⁻¹' E l from mt hmem.1 hs),
                  Set.indicator_of_notMem hs]
          rw [hpt, lintegral_indicator_const measurableSet_Ioo, one_mul, Real.volume_Ioo]
          congr 1; ring
        · rw [Set.indicator_of_notMem hy]
          have hzero : ∀ s : ℝ, (e.symm ⁻¹' E l).indicator (fun _ => (1 : ℝ≥0∞)) (s, y) = 0 := fun s => by
            have hd : dropCoord l (e.symm (s, y)) = y := by funext j; simp [dropCoord, e]
            have hnot : (s, y) ∉ e.symm ⁻¹' E l := fun hm => hy (by rw [← hd]; exact hm.1)
            exact Set.indicator_of_notMem hnot _
          simp_rw [hzero]; simp
      simp_rw [hslice]
      rw [lintegral_indicator_const (measurableSet_cutCont h v t l)]
    -- Step 2: The 4 sets D l are pairwise disjoint (l is the unique strict argmin of x ∈ D l!)
    have hD_disj : Pairwise (Disjoint on D) := by
      intro l1 l2 hne
      change Disjoint (D l1) (D l2)
      rw [Set.disjoint_left]
      intro x hx1 hx2
      obtain ⟨j1, hj1⟩ := Fin.exists_succAbove_eq hne.symm
      obtain ⟨j2, hj2⟩ := Fin.exists_succAbove_eq hne
      have hlt1 : 0 < dropCoord l1 (Ψ l1 x) j1 := (hx1.1.1 j1).1
      have hlt2 : 0 < dropCoord l2 (Ψ l2 x) j2 := (hx2.1.1 j2).1
      simp only [dropCoord, Ψ, hj1, hj2, hne, hne.symm, ↓reduceIte] at hlt1 hlt2
      linarith
    -- Step 3: Every D l is contained in Slab
    have hD_sub : ∀ l : Fin 4, D l ⊆ Slab := by
      intro l x hx
      set y := dropCoord l (Ψ l x)
      have hyC : y ∈ CutCont h v t l := hx.1
      have hs_abs : |x l - sStar l y| < ε := by
        simpa [D, E, Ψ, y] using hx.2
      rw [abs_lt] at hs_abs
      have hs_pos : 0 < sStar l y := div_pos (by linarith [hyC.2.1]) hW
      set M := max (y 0) (max (y 1) (y 2))
      have hM_pos : 0 < M := lt_of_lt_of_le (hyC.1 0).1 (le_max_left _ _)
      have hs_hi : sStar l y < nR - M := by
        dsimp only [sStar, nR]
        rw [div_lt_iff₀ hW]
        have := hyC.2.2
        linarith
      have hx_box : ∀ i : Fin 4, nR / 2 - (nR + 2 * ε) / 2 ≤ x i ∧
          x i ≤ nR / 2 + (nR + 2 * ε) / 2 := by
        intro i
        have hlo_eq : nR / 2 - (nR + 2 * ε) / 2 = -ε := by ring
        have hhi_eq : nR / 2 + (nR + 2 * ε) / 2 = nR + ε := by ring
        rw [hlo_eq, hhi_eq]
        by_cases hi : i = l
        · subst hi; constructor <;> linarith
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
          have hxj : x (l.succAbove j) = y j + x l := by
            have : y j = x (l.succAbove j) - x l := by
              simp [y, dropCoord, Ψ, Fin.succAbove_ne l j]
            linarith
          have hyj_pos : 0 < y j := (hyC.1 j).1
          have hyj_le_M : y j ≤ M := by
            fin_cases j
            · exact le_max_left _ _
            · exact (le_max_left _ _).trans (le_max_right _ _)
            · exact (le_max_right _ _).trans (le_max_right _ _)
          rw [hxj]
          constructor <;> linarith
      have hx_dot : ∑ i : Fin 4, v i * x i = W * (x l - sStar l y) + t := by
        rw [Fin.sum_univ_succAbove _ l]
        have hxj : ∀ j : Fin 3, x (l.succAbove j) = y j + x l := fun j => by
          have : y j = x (l.succAbove j) - x l := by
            simp [y, dropCoord, Ψ, Fin.succAbove_ne l j]
          linarith
        have hterm : ∀ j : Fin 3, v (l.succAbove j) * x (l.succAbove j) =
            dropCoord l v j * y j + v (l.succAbove j) * x l := fun j => by
          rw [hxj j]; unfold dropCoord; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
        have hWsum : v l + ∑ j : Fin 3, v (l.succAbove j) = W := (Fin.sum_univ_succAbove v l).symm
        have hWs : W * sStar l y = t - ∑ j : Fin 3, dropCoord l v j * y j :=
          mul_div_cancel₀ _ hW.ne'
        nlinarith
      refine ⟨hx_box, ?_, ?_⟩
      · rw [hx_dot]; nlinarith
      · rw [hx_dot]; nlinarith
    -- Step 4: Compare measures and cancel 2 * ε > 0!
    have hUnion_le : ∑ l : Fin 4, volume (D l) ≤ volume Slab := by
      have h1 : ∑ l : Fin 4, volume (D l) = volume (⋃ l : Fin 4, D l) := by
        rw [measure_iUnion hD_disj hD_meas, tsum_fintype]
      rw [h1]
      exact measure_mono (Set.iUnion_subset hD_sub)
    have hSlab_le : volume Slab ≤ ENNReal.ofReal ((nR + 2 * ε) ^ 3 * (2 * ε * W) * (C / W)) := by
      have h1 := volume_box_slab_le hv (div_nonneg hC hW.le) hbd
        (c := nR / 2) (L := nR + 2 * ε) (α := t - ε * W) (β := t + ε * W)
        (by dsimp only [nR]; positivity)
      convert h1 using 2
      ring
    have hcomb : ENNReal.ofReal (2 * ε) * ∑ l : Fin 4, volume (CutCont h v t l) ≤
        ENNReal.ofReal (2 * ε * (C * (nR + 2 * ε) ^ 3)) := by
      rw [Finset.mul_sum]
      simp_rw [← hvol_D]
      refine hUnion_le.trans (hSlab_le.trans_eq ?_)
      congr 1; field_simp [hW.ne']
    have hfin_cut : ∀ l : Fin 4, volume (CutCont h v t l) ≠ ⊤ := fun l => by
      have hsub : CutCont h v t l ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) (h : ℝ)) :=
        fun y hy j _ => hy.1 j
      refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
      rw [volume_pi_pi]
      exact ENNReal.prod_ne_top (fun _ _ => by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_sum (fun l _ => hfin_cut l),
        ENNReal.toReal_ofReal (by dsimp only [nR]; positivity)] at hreal
    exact le_of_mul_le_mul_left hreal (by positivity : (0 : ℝ) < 2 * ε)
  -- Elementary ε → 0⁺ contradiction (zero Filter/Tendsto boilerplate!)
  by_contra hgt
  push Not at hgt
  set A : ℝ := ∑ l : Fin 4, (volume (CutCont h v t l)).toReal
  set nR : ℝ := (h : ℝ) + 1
  have hnR : 0 < nR := by dsimp only [nR]; positivity
  set Δ : ℝ := A - C * nR ^ 3
  have hΔ : 0 < Δ := by dsimp only [Δ]; linarith
  set K : ℝ := 6 * nR ^ 2 + 12 * nR + 8
  have hK : 0 < K := by dsimp only [K]; positivity
  set ε : ℝ := min 1 (Δ / (2 * (C + 1) * K))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hΔ (by positivity))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ Δ / (2 * (C + 1) * K) := min_le_right _ _
  have hpoly : (nR + 2 * ε) ^ 3 - nR ^ 3 ≤ K * ε := by
    have hexp : (nR + 2 * ε) ^ 3 - nR ^ 3 = (6 * nR ^ 2 + 12 * nR * ε + 8 * ε ^ 2) * ε := by ring
    rw [hexp]
    apply mul_le_mul_of_nonneg_right _ hε_pos.le
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    dsimp only [K]; nlinarith
  have hC_step : C * (nR + 2 * ε) ^ 3 - C * nR ^ 3 ≤ Δ / 2 := by
    have h1 : C * (nR + 2 * ε) ^ 3 - C * nR ^ 3 ≤ C * (K * ε) := by
      have : C * (nR + 2 * ε) ^ 3 - C * nR ^ 3 = C * ((nR + 2 * ε) ^ 3 - nR ^ 3) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hpoly hC
    have h2 : C * (K * ε) ≤ (C + 1) * K * ε := by nlinarith
    have h3 : (C + 1) * K * ε ≤ Δ / 2 := by
      have hm := mul_le_mul_of_nonneg_left hε_le2 (show 0 ≤ 2 * (C + 1) * K by positivity)
      rw [mul_div_cancel₀ _ (show 2 * (C + 1) * K ≠ 0 by positivity)] at hm
      linarith
    linarith
  have hbd_ε := hε_bound ε hε_pos
  change A ≤ C * (nR + 2 * ε) ^ 3 at hbd_ε
  linarith

/-! ### Part 4: Unconditional Theorem D (`N⁴(n) ≤ (8/3) n³ + 6 n² - 8 n + 3`) -/

/-- The supremum `maxCutCount4 n` is attained by some nonzero hyperplane `(v, t)`. -/
private lemma exists_maxCutCount4 (n : ℕ) :
    ∃ v : Fin 4 → ℝ, ∃ t : ℝ, IsNormal4 v ∧ cutCount4 n v t = maxCutCount4 n := by
  let S : Set ℕ := {k | ∃ v : Fin 4 → ℝ, ∃ t : ℝ, IsNormal4 v ∧ cutCount4 n v t = k}
  have hne : S.Nonempty := by
    refine ⟨cutCount4 n (fun _ => 1) 0, fun _ => 1, 0, ?_, rfl⟩
    rw [isNormal4_iff]; exact ⟨0, one_ne_zero⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne (bddAbove_counts4 n)
  exact hmem

/-- **Theorem D (for positive generic hyperplanes, parameterized by density bound `C`):**
If `v > 0`, `t` is generic, and `∀ y, densityList [v 0, v 1, v 2, v 3] y ≤ C / ∑ v`, then
`cutCount4 (h + 1) v t ≤ C * (h + 1)³ + 6 h² + 4 h + 1`. -/
theorem theoremD_of_density_bound (h : ℕ) {v : Fin 4 → ℝ} (hv : ∀ i, 0 < v i) {t : ℝ}
    (hgen : IsGeneric4 (h + 1) v t)
    {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ y : ℝ, densityList [v 0, v 1, v 2, v 3] y ≤ C / (∑ i : Fin 4, v i)) :
    (cutCount4 (h + 1) v t : ℝ) ≤
      C * ((h : ℝ) + 1) ^ 3 + 6 * (h : ℝ) ^ 2 + 4 * (h : ℝ) + 1 := by
  have hid := diag_line_cut_identity (n := h + 1) (by omega) hv hgen
  have hidR : (cutCount4 (h + 1) v t : ℝ) + ((missedLower (h + 1) v t).card : ℝ) +
      ((missedUpper (h + 1) v t).card : ℝ) =
      4 * (h : ℝ) ^ 3 + 6 * (h : ℝ) ^ 2 + 4 * (h : ℝ) + 1 := by
    have hpow : h ^ 4 ≤ (h + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ h) 4
    have hsub_eq : (h + 1) ^ 4 - (h + 1 - 1) ^ 4 = 4 * h ^ 3 + 6 * h ^ 2 + 4 * h + 1 := by
      simp only [Nat.add_sub_cancel]; zify [hpow]; ring
    rw [hsub_eq] at hid
    exact_mod_cast hid
  obtain ⟨hL, hU⟩ := theoremD_counting_step h hv t
  have hK' := vol_Kprime_le_of_density_bound h hv t hC hbd
  dsimp only at hL hU hK'
  rw [Finset.sum_add_distrib] at hK'
  linarith

/-- **Unconditional Theorem D (`theoremD_4D_upper_bound`):**
For EVERY `n ≥ 1`, EVERY nonzero normal `v : Fin 4 → ℝ`, and EVERY `t : ℝ`:
`cutCount4 n v t ≤ (8 / 3) n³ + 6 n² - 8 n + 3`. -/
theorem theoremD_4D_upper_bound {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} (hv : IsNormal4 v) (t : ℝ) :
    (cutCount4 n v t : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 3 := by
  obtain ⟨v2, t2, hv2_pos, _, _, _, _, ht2_not_bad, hle2⟩ :=
    exists_pos_generic_ge n v t hv (badOffsets4 n)
  have hgen2 : IsGeneric4 n v2 t2 := (not_mem_badOffsets4_iff n v2 t2).1 ht2_not_bad
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, n = h + 1 := ⟨n - 1, by omega⟩
  have hbound := theoremD_of_density_bound h hv2_pos hgen2 (C := 8 / 3) (by norm_num)
    (fun y => theoremV_bound_4 hv2_pos y)
  have hcnt_le : (cutCount4 (h + 1) v t : ℝ) ≤ (cutCount4 (h + 1) v2 t2 : ℝ) := by
    exact_mod_cast hle2
  have halg : (8 / 3 : ℝ) * ((h : ℝ) + 1) ^ 3 + 6 * (h : ℝ) ^ 2 + 4 * (h : ℝ) + 1 =
      (8 / 3 : ℝ) * (((h + 1 : ℕ) : ℝ)) ^ 3 + 6 * (((h + 1 : ℕ) : ℝ)) ^ 2 -
        8 * (((h + 1 : ℕ) : ℝ)) + 3 := by
    push_cast; ring
  linarith

/-- **Unconditional Theorem D for `maxCutCount4` (`maxCutCount4_le_theoremD`):**
For EVERY `n ≥ 1`, `N⁴(n) ≤ (8 / 3) n³ + 6 n² - 8 n + 3`. -/
theorem maxCutCount4_le_theoremD {n : ℕ} (hn : 1 ≤ n) :
    (maxCutCount4 n : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 6 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 3 := by
  obtain ⟨v, t, hv, hmax⟩ := exists_maxCutCount4 n
  rw [← hmax]
  exact theoremD_4D_upper_bound hn hv t

/-! ### Part 5: Unconditional Theorem E (`N⁴(n) ≤ (8/3) n³ + 2 n² + 24 n - 22`) & Sandwich -/

/-- **Theorem E Case 1 (`cutCount4_le_two_cube_of_half`):**
If `v ≥ 0` with `W = ∑ v > 0` and `v 3 ≥ W / 2`, then `cutCount4 n v t ≤ 2 * n³`.
Proof: along each of the `n³` lines `(z₀, z₁, z₂, ·)`, `v·z` steps by `v 3 ≥ W / 2`, so the
open interval `(t - W, t)` holds at most `2` grid points. -/
theorem cutCount4_le_two_cube_of_half (n : ℕ) {v : Fin 4 → ℝ} (hv_nn : ∀ i, 0 ≤ v i)
    (hW : 0 < ∑ i : Fin 4, v i) (hhalf : (∑ i : Fin 4, v i) / 2 ≤ v 3) (t : ℝ) :
    cutCount4 n v t ≤ 2 * n ^ 3 := by
  classical
  let proj : (Fin 4 → Fin n) → (Fin 3 → Fin n) := fun z j => z j.castSucc
  have hfiber : ∀ a : Fin 3 → Fin n,
      ((cutSet4 n v t).filter (fun z => proj z = a)).card ≤ 2 := by
    intro a
    by_contra hgt
    push Not at hgt
    -- Extract 3 distinct elements in the fiber; map to Fin n via z 3 (injective on the fiber!)
    let S := (cutSet4 n v t).filter (fun z => proj z = a)
    let img : Finset ℕ := S.image (fun z => (z 3).1)
    have hinj : Set.InjOn (fun z : Fin 4 → Fin n => (z 3).1) (S : Set (Fin 4 → Fin n)) := by
      intro z1 hz1 z2 hz2 heq
      have hp1 : proj z1 = a := (Finset.mem_filter.1 hz1).2
      have hp2 : proj z2 = a := (Finset.mem_filter.1 hz2).2
      funext i
      fin_cases i
      · exact congrFun (hp1.trans hp2.symm) 0
      · exact congrFun (hp1.trans hp2.symm) 1
      · exact congrFun (hp1.trans hp2.symm) 2
      · exact Fin.ext heq
    have hcard : 3 ≤ img.card := by
      rw [Finset.card_image_of_injOn hinj]
      change 3 ≤ ((cutSet4 n v t).filter (fun z => proj z = a)).card
      omega
    have hne : img.Nonempty := Finset.card_pos.1 (by omega)
    set m0 := img.min' hne
    set m2 := img.max' hne
    have hdiff : 2 ≤ m2 - m0 := by
      have hsub : img ⊆ Finset.Icc m0 m2 := fun x hx =>
        Finset.mem_Icc.2 ⟨Finset.min'_le img x hx, Finset.le_max' img x hx⟩
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle
      omega
    obtain ⟨z0, hz0S, hz0_eq⟩ := Finset.mem_image.1 (Finset.min'_mem img hne)
    obtain ⟨z2, hz2S, hz2_eq⟩ := Finset.mem_image.1 (Finset.max'_mem img hne)
    have hz0_cut := (mem_cutSet4.1 (Finset.mem_filter.1 hz0S).1)
    have hz2_cut := (mem_cutSet4.1 (Finset.mem_filter.1 hz2S).1)
    have hp0 : proj z0 = a := (Finset.mem_filter.1 hz0S).2
    have hp2 : proj z2 = a := (Finset.mem_filter.1 hz2S).2
    rw [meets4_iff_nonneg hv_nn hW] at hz0_cut hz2_cut
    have hdot_diff : dot4 v (fun i => (z2 i : ℕ)) - dot4 v (fun i => (z0 i : ℕ)) =
        v 3 * (((z2 3).1 : ℝ) - ((z0 3).1 : ℝ)) := by
      unfold dot4
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      have e0 : z2 0 = z0 0 := congrFun (hp2.trans hp0.symm) 0
      have e1 : z2 1 = z0 1 := congrFun (hp2.trans hp0.symm) 1
      have e2 : z2 2 = z0 2 := congrFun (hp2.trans hp0.symm) 2
      dsimp only; rw [e0, e1, e2]; ring
    have hm_le : m0 ≤ m2 := Finset.min'_le img m2 (Finset.max'_mem img hne)
    have h2_le : (2 : ℝ) ≤ ((z2 3).1 : ℝ) - ((z0 3).1 : ℝ) := by
      rw [hz0_eq, hz2_eq]
      have : m0 + 2 ≤ m2 := by omega
      have hR : (m0 : ℝ) + 2 ≤ (m2 : ℝ) := by exact_mod_cast this
      linarith
    have hstep : ∑ i : Fin 4, v i ≤ dot4 v (fun i => (z2 i : ℕ)) - dot4 v (fun i => (z0 i : ℕ)) := by
      rw [hdot_diff]
      nlinarith
    linarith [hz0_cut.2, hz2_cut.1]
  unfold cutCount4
  have hpart : (cutSet4 n v t).card =
      ∑ a : Fin 3 → Fin n, ((cutSet4 n v t).filter (fun z => proj z = a)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext z; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro z hza hzb
      exact hab ((Finset.mem_filter.1 hza).2.symm.trans (Finset.mem_filter.1 hzb).2)
  rw [hpart]
  calc ∑ a : Fin 3 → Fin n, ((cutSet4 n v t).filter (fun z => proj z = a)).card
      ≤ ∑ _a : Fin 3 → Fin n, 2 := Finset.sum_le_sum (fun a _ => hfiber a)
    _ = 2 * n ^ 3 := by simp [mul_comm]

/-- **Unconditional Theorem E (`theoremE_4D_upper_bound`):**
For EVERY `n ≥ 1`, EVERY nonzero normal `v : Fin 4 → ℝ`, and EVERY `t : ℝ`:
`cutCount4 n v t ≤ (8 / 3) n³ + 2 n² + 24 n - 22`. -/
theorem theoremE_4D_upper_bound {n : ℕ} (hn : 1 ≤ n) {v : Fin 4 → ℝ} (hv : IsNormal4 v) (t : ℝ) :
    (cutCount4 n v t : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 22 := by
  by_cases hn1 : n = 1
  · subst hn1
    have h1 : cutCount4 1 v t ≤ 1 := by simpa using cutCount4_le_pow4 1 v t
    have h1R : (cutCount4 1 v t : ℝ) ≤ 1 := by exact_mod_cast h1
    norm_num; linarith
  have hn2 : 2 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  -- Perturb & reduce to 0 < w 0 ≤ w 1 ≤ w 2 ≤ w 3, ∑ w = 1, t2 generic, cutCount4 n v t ≤ cutCount4 n w t2
  obtain ⟨w, t2, hw_pos, hw01, hw12, hw23, hw_sum, ht2_not_bad, hle_w⟩ :=
    exists_pos_generic_ge n v t hv (badOffsets4 n)
  have hw_gen : IsGeneric4 n w t2 := (not_mem_badOffsets4_iff n w t2).1 ht2_not_bad
  have hle_wR : (cutCount4 n v t : ℝ) ≤ (cutCount4 n w t2 : ℝ) := by exact_mod_cast hle_w
  refine hle_wR.trans ?_
  set W : ℝ := ∑ i : Fin 4, w i
  have hW_eq : W = w 0 + w 1 + w 2 + w 3 := Fin.sum_univ_four w
  have hW : 0 < W := by linarith [hw_pos 0, hw_pos 1, hw_pos 2, hw_pos 3]
  -- Case 1: w 3 ≥ W / 2 ⇒ cutCount4 ≤ 2 n³ ≤ (8/3) n³ + 2 n² + 24 n - 22
  by_cases hw_half : W / 2 ≤ w 3
  · have hle2' := cutCount4_le_two_cube_of_half n (fun i => (hw_pos i).le) hW hw_half t2
    have hle2R : (cutCount4 n w t2 : ℝ) ≤ 2 * (n : ℝ) ^ 3 := by exact_mod_cast hle2'
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    nlinarith
  push Not at hw_half
  obtain ⟨h, rfl⟩ : ∃ h : ℕ, n = h + 1 := ⟨n - 1, by omega⟩
  have hh1 : 1 ≤ h := by omega
  -- Case 2 (far field): w 0 / W < 1 / 10
  by_cases hfar : w 0 / W < 1 / 10
  · have hD := theoremD_of_density_bound h hw_pos hw_gen (C := 5 / 2) (by norm_num)
      (fun y => theoremV_4D_far_field hw_pos hfar y)
    set N : ℝ := ((h + 1 : ℕ) : ℝ)
    have hN1 : (1 : ℝ) ≤ N := by dsimp only [N]; push_cast; linarith
    have hN_eq : (h : ℝ) = N - 1 := by dsimp only [N]; push_cast; ring
    have hcube_ge : (-343 : ℝ) ≤ (N - 8) ^ 3 := by
      have hm7 : (-7 : ℝ) ≤ N - 8 := by linarith
      have hsq : 0 ≤ (N - 8) ^ 2 - 7 * (N - 8) + 49 := by
        nlinarith [sq_nonneg (N - 8 - 7 / 2)]
      nlinarith
    have hdiff : ((8 / 3 : ℝ) * N ^ 3 + 2 * N ^ 2 + 24 * N - 22) -
        ((5 / 2 : ℝ) * ((h : ℝ) + 1) ^ 3 + 6 * (h : ℝ) ^ 2 + 4 * (h : ℝ) + 1) =
        ((N - 8) ^ 3 + 362) / 6 := by
      rw [hN_eq]; ring
    linarith
  -- Case 3 (near field): w 0 / W ≥ 1 / 10 and w 3 < W / 2!
  push Not at hfar
  have hS := propositionS_4D hh1 hw_pos hw01 hw12 hw23 hw_gen
  have hK' := vol_Kprime_le_of_density_bound h hw_pos t2 (C := 8 / 3) (by norm_num)
    (fun y => theoremV_bound_4 hw_pos y)
  dsimp only at hS hK'
  set volUL : ℝ := ∑ l : Fin 4,
    (vol3Box h (dropCoord l w) ((h : ℝ) * (W - w l) - t2) +
     vol3Box h (dropCoord l w) (t2 - W - (h : ℝ) * w l))
  change (cutCount4 (h + 1) w t2 : ℝ) ≤ (4 * (h : ℝ) ^ 3 - volUL) + 2 * (h : ℝ) ^ 2 + 4 * (h : ℝ) + 1 +
    2 * (h : ℝ) * W * (1 / w 3 + 1 / w 2) +
    2 * (((h : ℝ) / 8 * (w 2 / w 3) + w 2 / (16 * w 1) + (2 * (h : ℝ) + 1) / 16 * (w 3 / w 1)) +
         ((h : ℝ) / 8 * (w 2 / w 3) + w 2 / (16 * w 0) + (2 * (h : ℝ) + 1) / 16 * (w 3 / w 0)) +
         ((h : ℝ) / 8 * (w 0 / w 3) + w 0 / (16 * w 3) + (2 * (h : ℝ) + 1) / 16 * (w 1 / w 3)) +
         ((h : ℝ) / 8 * (w 0 / w 2) + w 0 / (16 * w 2) + (2 * (h : ℝ) + 1) / 16 * (w 1 / w 2))) at hS
  change 4 * (h : ℝ) ^ 3 - volUL ≤ (8 / 3 : ℝ) * ((h : ℝ) + 1) ^ 3 at hK'
  -- Key ratio inequalities from w 0 ≥ W / 10 and w 3 < W / 2:
  have hw0_ge : W / 10 ≤ w 0 := by
    have := (le_div_iff₀ hW).1 hfar; linarith only [this]
  have hw3_ge : W / 4 ≤ w 3 := by linarith only [hW_eq, hw01, hw12, hw23]
  have hw2_gt : W / 6 < w 2 := by linarith only [hW_eq, hw01, hw12, hw_half]
  have hw2_le : w 2 ≤ (2 / 5 : ℝ) * W := by linarith only [hW_eq, hw0_ge, hw01, hw23]
  have hr_W3 : W / w 3 ≤ 4 := (div_le_iff₀ (hw_pos 3)).2 (by linarith only [hw3_ge])
  have hr_W2 : W / w 2 ≤ 6 := (div_le_iff₀ (hw_pos 2)).2 (by linarith only [hw2_gt])
  have hr_30 : w 3 / w 0 ≤ 5 := (div_le_iff₀ (hw_pos 0)).2 (by linarith only [hw0_ge, hw_half])
  have hr_31 : w 3 / w 1 ≤ 5 := (div_le_iff₀ (hw_pos 1)).2 (by linarith only [hw0_ge, hw01, hw_half])
  have hr_20 : w 2 / w 0 ≤ 4 := (div_le_iff₀ (hw_pos 0)).2 (by linarith only [hw0_ge, hw2_le])
  have hr_21 : w 2 / w 1 ≤ 4 := (div_le_iff₀ (hw_pos 1)).2 (by linarith only [hw0_ge, hw01, hw2_le])
  have hr_23 : w 2 / w 3 ≤ 1 := (div_le_iff₀ (hw_pos 3)).2 (by linarith only [hw23])
  have hr_03 : w 0 / w 3 ≤ 1 := (div_le_iff₀ (hw_pos 3)).2 (by linarith only [hw01, hw12, hw23])
  have hr_13 : w 1 / w 3 ≤ 1 := (div_le_iff₀ (hw_pos 3)).2 (by linarith only [hw12, hw23])
  have hr_02 : w 0 / w 2 ≤ 1 := (div_le_iff₀ (hw_pos 2)).2 (by linarith only [hw01, hw12])
  have hr_12 : w 1 / w 2 ≤ 1 := (div_le_iff₀ (hw_pos 2)).2 (by linarith only [hw12])
  have hhh : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
  -- Bound the 4 error terms E0, E1, E2, E3 and the strip term 2 * h * W * (1/w3 + 1/w2)
  have hE0 : ((h : ℝ) / 8) * (w 2 / w 3) + w 2 / (16 * w 1) +
      ((2 * (h : ℝ) + 1) / 16) * (w 3 / w 1) ≤ (3 / 4 : ℝ) * (h : ℝ) + 9 / 16 := by
    have hdiv : w 2 / (16 * w 1) = (w 2 / w 1) / 16 := by ring
    rw [hdiv]; nlinarith only [hr_23, hr_21, hr_31, hhh]
  have hE1 : ((h : ℝ) / 8) * (w 2 / w 3) + w 2 / (16 * w 0) +
      ((2 * (h : ℝ) + 1) / 16) * (w 3 / w 0) ≤ (3 / 4 : ℝ) * (h : ℝ) + 9 / 16 := by
    have hdiv : w 2 / (16 * w 0) = (w 2 / w 0) / 16 := by ring
    rw [hdiv]; nlinarith only [hr_23, hr_20, hr_30, hhh]
  have hE2 : ((h : ℝ) / 8) * (w 0 / w 3) + w 0 / (16 * w 3) +
      ((2 * (h : ℝ) + 1) / 16) * (w 1 / w 3) ≤ (1 / 4 : ℝ) * (h : ℝ) + 1 / 8 := by
    have hdiv : w 0 / (16 * w 3) = (w 0 / w 3) / 16 := by ring
    rw [hdiv]; nlinarith only [hr_03, hr_13, hhh]
  have hE3 : ((h : ℝ) / 8) * (w 0 / w 2) + w 0 / (16 * w 2) +
      ((2 * (h : ℝ) + 1) / 16) * (w 1 / w 2) ≤ (1 / 4 : ℝ) * (h : ℝ) + 1 / 8 := by
    have hdiv : w 0 / (16 * w 2) = (w 0 / w 2) / 16 := by ring
    rw [hdiv]; nlinarith only [hr_02, hr_12, hhh]
  have hstrip : 2 * (h : ℝ) * W * (1 / w 3 + 1 / w 2) ≤ 20 * (h : ℝ) := by
    have hrewrite : 2 * (h : ℝ) * W * (1 / w 3 + 1 / w 2) = 2 * (h : ℝ) * (W / w 3 + W / w 2) := by
      ring
    rw [hrewrite]; nlinarith only [hr_W3, hr_W2, hhh]
  have halg : (8 / 3 : ℝ) * ((h : ℝ) + 1) ^ 3 + 2 * (h : ℝ) ^ 2 + 28 * (h : ℝ) + 15 / 4 =
      (8 / 3 : ℝ) * (((h + 1 : ℕ) : ℝ)) ^ 3 + 2 * (((h + 1 : ℕ) : ℝ)) ^ 2 +
        24 * (((h + 1 : ℕ) : ℝ)) - 89 / 4 := by
    push_cast; ring
  linarith only [hS, hK', hE0, hE1, hE2, hE3, hstrip, halg]

/-- **Unconditional Theorem E for `maxCutCount4` (`maxCutCount4_le_theoremE`):**
For EVERY `n ≥ 1`, `N⁴(n) ≤ (8 / 3) n³ + 2 n² + 24 n - 22`. -/
theorem maxCutCount4_le_theoremE {n : ℕ} (hn : 1 ≤ n) :
    (maxCutCount4 n : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 22 := by
  obtain ⟨v, t, hv, hmax⟩ := exists_maxCutCount4 n
  rw [← hmax]
  exact theoremE_4D_upper_bound hn hv t

/-- **Unconditional Two-Sided 4D Cheese-Cut Sandwich (`zo02_4D_sandwich`):**
For EVERY `n ≥ 4`:
`(8 / 3) n³ + n² - (26 / 3) n + 7 ≤ N⁴(n) ≤ (8 / 3) n³ + 2 n² + 24 n - 22`. -/
theorem zo02_4D_sandwich {n : ℕ} (hn : 4 ≤ n) :
    (8 / 3 : ℝ) * (n : ℝ) ^ 3 + (n : ℝ) ^ 2 - (26 / 3 : ℝ) * (n : ℝ) + 7 ≤ (maxCutCount4 n : ℝ) ∧
    (maxCutCount4 n : ℝ) ≤ (8 / 3 : ℝ) * (n : ℝ) ^ 3 + 2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 22 := by
  constructor
  · have hlo : (F4 n : ℝ) ≤ (maxCutCount4 n : ℝ) := by
      exact_mod_cast lower_bound_F4_all_n n hn
    rw [F4_real_eq n (by omega)] at hlo
    exact hlo
  · exact maxCutCount4_le_theoremE (by omega)

end CheeseCut4D
