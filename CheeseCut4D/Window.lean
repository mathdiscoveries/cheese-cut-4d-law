/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCut4D.TheoremV
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Second-Order Asymptotic Window for `N⁴(n)` (Corollary 11)

Defines the normalized second-order remainder
`secondOrderRatio n = (maxCutCount4 n - (8 / 3) * n ^ 3) / n ^ 2`
and proves unconditionally in pure-kernel Lean 4 (`asymptotic_window`):
1. For every `n ≥ 4`,
   `1 - 26 / (3 * n) + 7 / n ^ 2 ≤ secondOrderRatio n ≤ 2 + 24 / n - 22 / n ^ 2`.
2. `maxCutCount4 n - (8 / 3) * n ^ 3 = O(n ^ 2)` as `n → ∞`.
3. `1 ≤ liminf_{n → ∞} secondOrderRatio n ≤ limsup_{n → ∞} secondOrderRatio n ≤ 2`.
-/

@[expose] public section

namespace CheeseCut4D

open Filter Asymptotics

/-- Normalized second-order remainder `R(n) = (N⁴(n) - (8/3) n³) / n²`. -/
noncomputable def secondOrderRatio (n : ℕ) : ℝ :=
  ((maxCutCount4 n : ℝ) - (8 / 3 : ℝ) * (n : ℝ) ^ 3) / (n : ℝ) ^ 2

/-- Pointwise window for `secondOrderRatio n` for every `n ≥ 4`. -/
theorem secondOrderRatio_bounds {n : ℕ} (hn : 4 ≤ n) :
    1 - 26 / (3 * (n : ℝ)) + 7 / (n : ℝ) ^ 2 ≤ secondOrderRatio n ∧
    secondOrderRatio n ≤ 2 + 24 / (n : ℝ) - 22 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  obtain ⟨hlo, hhi⟩ := zo02_4D_sandwich hn
  unfold secondOrderRatio
  constructor
  · rw [le_div_iff₀ hn2_pos]
    have h1 : (1 - 26 / (3 * (n : ℝ)) + 7 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 =
        (n : ℝ) ^ 2 - (26 / 3 : ℝ) * (n : ℝ) + 7 := by
      field_simp
    linarith
  · rw [div_le_iff₀ hn2_pos]
    have h2 : (2 + 24 / (n : ℝ) - 22 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 =
        2 * (n : ℝ) ^ 2 + 24 * (n : ℝ) - 22 := by
      field_simp
    linarith

private lemma secondOrderRatio_abs_le {n : ℕ} (hn : 4 ≤ n) :
    -8 ≤ secondOrderRatio n ∧ secondOrderRatio n ≤ 8 := by
  obtain ⟨hlo, hhi⟩ := secondOrderRatio_bounds hn
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h7_nonneg : (0 : ℝ) ≤ 7 / (n : ℝ) ^ 2 := by positivity
  have h22_nonneg : (0 : ℝ) ≤ 22 / (n : ℝ) ^ 2 := by positivity
  have h26 : 26 / (3 * (n : ℝ)) ≤ 26 / 12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h24 : 24 / (n : ℝ) ≤ 6 := by
    rw [div_le_iff₀ hn_pos]
    linarith
  constructor <;> linarith

private lemma tendsto_lowerWindow :
    Tendsto (fun n : ℕ => 1 - 26 / (3 * (n : ℝ)) + 7 / (n : ℝ) ^ 2) atTop (nhds (1 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 26 / (3 * (n : ℝ))) atTop (nhds 0) := by
    have hfun : (fun n : ℕ => 26 / (3 * (n : ℝ))) = (fun n : ℕ => (26 / 3 : ℝ) * (n : ℝ)⁻¹) := by
      ext n; ring
    rw [hfun]
    simpa using hinv.const_mul (26 / 3 : ℝ)
  have h2 : Tendsto (fun n : ℕ => 7 / (n : ℝ) ^ 2) atTop (nhds 0) := by
    have hfun : (fun n : ℕ => 7 / (n : ℝ) ^ 2) = (fun n : ℕ => (7 : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) := by
      ext n; ring
    rw [hfun]
    simpa using (hinv.mul hinv).const_mul (7 : ℝ)
  simpa using (tendsto_const_nhds.sub h1).add h2

private lemma tendsto_upperWindow :
    Tendsto (fun n : ℕ => 2 + 24 / (n : ℝ) - 22 / (n : ℝ) ^ 2) atTop (nhds (2 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ => 24 / (n : ℝ)) atTop (nhds 0) := by
    have hfun : (fun n : ℕ => 24 / (n : ℝ)) = (fun n : ℕ => (24 : ℝ) * (n : ℝ)⁻¹) := by
      ext n; ring
    rw [hfun]
    simpa using hinv.const_mul (24 : ℝ)
  have h2 : Tendsto (fun n : ℕ => 22 / (n : ℝ) ^ 2) atTop (nhds 0) := by
    have hfun : (fun n : ℕ => 22 / (n : ℝ) ^ 2) = (fun n : ℕ => (22 : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ)⁻¹)) := by
      ext n; ring
    rw [hfun]
    simpa using (hinv.mul hinv).const_mul (22 : ℝ)
  simpa using (tendsto_const_nhds.add h1).sub h2

/-- **Second-Order Asymptotic Window (`asymptotic_window`, Corollary 11):**
Combines the pointwise bounds for `R(n) = (N⁴(n) - (8/3) n³) / n²` for `n ≥ 4`,
the asymptotic estimate `N⁴(n) - (8/3) n³ = O(n²)`, and the limit-point window
`1 ≤ liminf R(n) ≤ limsup R(n) ≤ 2`. -/
theorem asymptotic_window :
    (∀ n : ℕ, 4 ≤ n →
      1 - 26 / (3 * (n : ℝ)) + 7 / (n : ℝ) ^ 2 ≤ secondOrderRatio n ∧
      secondOrderRatio n ≤ 2 + 24 / (n : ℝ) - 22 / (n : ℝ) ^ 2) ∧
    ((fun n : ℕ => (maxCutCount4 n : ℝ) - (8 / 3 : ℝ) * (n : ℝ) ^ 3) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ 2)) ∧
    (1 ≤ liminf secondOrderRatio atTop ∧
      liminf secondOrderRatio atTop ≤ limsup secondOrderRatio atTop ∧
      limsup secondOrderRatio atTop ≤ 2) := by
  refine ⟨fun _ hn => secondOrderRatio_bounds hn, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨8, eventually_atTop.mpr ⟨4, fun n hn => ?_⟩⟩
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    obtain ⟨hlo, hhi⟩ := secondOrderRatio_abs_le hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn2_pos, abs_le]
    unfold secondOrderRatio at hlo hhi
    rw [le_div_iff₀ hn2_pos] at hlo
    rw [div_le_iff₀ hn2_pos] at hhi
    exact ⟨by linarith, by linarith⟩
  · have hbdd_le : IsBoundedUnder (· ≤ ·) atTop secondOrderRatio :=
      ⟨8, eventually_map.mpr (eventually_atTop.mpr ⟨4, fun n hn => (secondOrderRatio_abs_le hn).2⟩)⟩
    have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop secondOrderRatio :=
      ⟨-8, eventually_map.mpr (eventually_atTop.mpr ⟨4, fun n hn => (secondOrderRatio_abs_le hn).1⟩)⟩
    have hlo_bdd : IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ => 1 - 26 / (3 * (n : ℝ)) + 7 / (n : ℝ) ^ 2) :=
      tendsto_lowerWindow.isBoundedUnder_ge
    have hhi_bdd : IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ => 2 + 24 / (n : ℝ) - 22 / (n : ℝ) ^ 2) :=
      tendsto_upperWindow.isBoundedUnder_le
    refine ⟨?_, ?_, ?_⟩
    · rw [← tendsto_lowerWindow.liminf_eq]
      exact liminf_le_liminf
        (eventually_atTop.mpr ⟨4, fun n hn => (secondOrderRatio_bounds hn).1⟩)
        hlo_bdd hbdd_le.isCoboundedUnder_ge
    · exact liminf_le_limsup hbdd_le hbdd_ge
    · rw [← tendsto_upperWindow.limsup_eq]
      exact limsup_le_limsup
        (eventually_atTop.mpr ⟨4, fun n hn => (secondOrderRatio_bounds hn).2⟩)
        hbdd_ge.isCoboundedUnder_le hhi_bdd

end CheeseCut4D
