/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CheeseCut4D
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace CheeseCut4D

set_option linter.unusedVariables false

/-! # Sanity checks for `CheeseCut4D`

`NonVacuityWitnesses`: concrete instances satisfying the hypotheses of each
Challenge theorem. `DefinitionTests` gives one affirmative and one negative fact for
each of 50 public definitions. It omits `hyperplane4`.
-/

section NonVacuityWitnesses

theorem three_dvd_F4_num_int_nonvacuous :
    ∃ (n : ℤ), True :=
  ⟨-2, trivial⟩

theorem three_dvd_F4_num_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨1, le_rfl, trivial⟩

theorem three_mul_F4_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem F4_real_eq_nonvacuous :
    ∃ (n : ℕ) (_ : 2 ≤ n), True :=
  ⟨3, by norm_num, trivial⟩

theorem isNormal4_iff_nonvacuous :
    ∃ (v : Fin 4 → ℝ), True :=
  ⟨![1, 0, 0, 0], trivial⟩

theorem mem_cutSet4_nonvacuous :
    ∃ (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (z : Fin 4 → Fin n), True :=
  ⟨2, fun _ => 1, 5 / 2, ![0, 1, 0, 1], trivial⟩

theorem cutCount4_le_pow4_nonvacuous :
    ∃ (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ), True :=
  ⟨2, fun _ => 1, 7 / 2, trivial⟩

theorem bddAbove_counts4_nonvacuous :
    ∃ (n : ℕ), True :=
  ⟨2, trivial⟩

theorem cutCount4_le_maxCutCount4_nonvacuous :
    ∃ (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (_ : CheeseCut4D.IsNormal4 v), True :=
  ⟨2, fun _ => 1, 7 / 2, isNormal4_of_nonneg_pos_sum (fun _ => zero_le_one) (by norm_num), trivial⟩

theorem maxCutCount4_le_of_forall_nonvacuous :
    ∃ (n : ℕ) (B : ℕ) (_ : ∀ (v : Fin 4 → ℝ) (t : ℝ), CheeseCut4D.IsNormal4 v → CheeseCut4D.cutCount4 n v t ≤ B), True :=
  ⟨2, 2 ^ 4, fun v t _ => cutCount4_le_pow4 2 v t, trivial⟩

theorem normal4_pos_sum_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (_ : CheeseCut4D.IsNormal4 v), True :=
  ⟨fun _ => 1, isNormal4_of_nonneg_pos_sum (fun _ => zero_le_one) (by norm_num), trivial⟩

theorem meets4_iff_range_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (t : ℝ) (_ : CheeseCut4D.IsNormal4 v) (z : Fin 4 → ℕ), True :=
  ⟨fun _ => 1, 2, isNormal4_of_nonneg_pos_sum (fun _ => zero_le_one) (by norm_num), fun _ => 0, trivial⟩

theorem isNormal4_of_nonneg_pos_sum_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 ≤ v i) (_ : 0 < ∑ i : Fin 4, v i), True :=
  ⟨fun _ => 1, fun _ => zero_le_one, by norm_num, trivial⟩

theorem meets4_iff_nonneg_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (t : ℝ) (_ : ∀ (i : Fin 4), 0 ≤ v i) (_ : 0 < ∑ i : Fin 4, v i) (z : Fin 4 → ℕ), True :=
  ⟨fun _ => 1, 2, fun _ => zero_le_one, by norm_num, fun _ => 0, trivial⟩

theorem cutCount4_eq_of_equiv_nonvacuous :
    ∃ (n : ℕ) (v : Fin 4 → ℝ) (v' : Fin 4 → ℝ) (t : ℝ) (t' : ℝ) (e : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n)) (_ : ∀ (z : Fin 4 → Fin n), (CheeseCut4D.Meets4 v t fun (i : Fin 4) => ↑(z i)) ↔ CheeseCut4D.Meets4 v' t' fun (i : Fin 4) => ↑(e z i)), True :=
  ⟨2, fun _ => 1, fun _ => 1, 7 / 2, 7 / 2, Equiv.refl _, fun _ => Iff.rfl, trivial⟩

theorem cutCount4_flip_nonvacuous :
    ∃ (n : ℕ) (k : Fin 4) (v : Fin 4 → ℝ) (t : ℝ), True :=
  ⟨2, 1, ![1, -2, 3, 1], 1 / 2, trivial⟩

theorem cutCount4_perm_nonvacuous :
    ∃ (n : ℕ) (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℝ) (t : ℝ), True :=
  ⟨2, Equiv.swap 0 1, ![1, 2, 3, 4], 1 / 2, trivial⟩

theorem cutCount4_scale_nonvacuous :
    ∃ (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (lam : ℝ) (_ : lam ≠ 0), True :=
  ⟨2, fun _ => 1, 7 / 2, -2, by norm_num, trivial⟩

theorem wlog_ordered_nonneg_4_nonvacuous :
    ∃ (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (_ : CheeseCut4D.IsNormal4 v), True :=
  ⟨2, ![3, -1, 2, 1], 1 / 2, fun h => by simpa using congrFun h 0, trivial⟩

theorem exists_pos_generic_ge_nonvacuous :
    ∃ (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (_ : CheeseCut4D.IsNormal4 v) (Bad : (Fin 4 → ℝ) → Finset ℝ), True :=
  ⟨2, fun _ => 1, 7 / 2, isNormal4_of_nonneg_pos_sum (fun _ => zero_le_one) (by norm_num), fun _ => {0}, trivial⟩

theorem sum_wHalf_eq_trapSum_nonvacuous :
    ∃ (h : ℕ) (f : ℝ → ℝ), True :=
  ⟨2, fun x => x ^ 2, trivial⟩

theorem hasDerivAt_quadRamp_nonvacuous :
    ∃ (u : ℝ), True :=
  ⟨1, trivial⟩

theorem lam1_eq_diff_nonvacuous :
    ∃ (h : ℕ) (p : ℝ) (_ : 0 < p) (u : ℝ), True :=
  ⟨2, 1, one_pos, 3 / 2, trivial⟩

theorem lam1_nonneg_nonvacuous :
    ∃ (h : ℕ) (p : ℝ) (_ : 0 < p) (u : ℝ), True :=
  ⟨2, 1, one_pos, 3 / 2, trivial⟩

theorem continuous_lam1_nonvacuous :
    ∃ (h : ℕ) (p : ℝ), True :=
  ⟨2, 1, trivial⟩

theorem lam1_eq_intervalIntegral_nonvacuous :
    ∃ (h : ℕ) (p : ℝ) (_ : 0 < p) (u : ℝ), True :=
  ⟨2, 1, one_pos, 3 / 2, trivial⟩

theorem integral_max_linear_nonvacuous :
    ∃ (a : ℝ) (b : ℝ) (α : ℝ) (β : ℝ) (_ : 0 < β), True :=
  ⟨0, 1, 1, 2, two_pos, trivial⟩

theorem Ar_closed_form_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (_ : 0 < p1) (_ : 0 < p2) (u : ℝ), True :=
  ⟨2, 1, 2, one_pos, two_pos, 3, trivial⟩

theorem Ar_symm_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (_ : 0 < p1) (_ : 0 < p2) (u : ℝ), True :=
  ⟨2, 1, 2, one_pos, two_pos, 3, trivial⟩

theorem Ar_compl_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (_ : 0 < p1) (_ : 0 < p2) (u : ℝ), True :=
  ⟨2, 1, 2, one_pos, two_pos, 3, trivial⟩

theorem chordDown_mono_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (_ : 0 < p1) (_ : 0 < p2), True :=
  ⟨2, 1, 2, one_pos, two_pos, trivial⟩

theorem chordUp_mono_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (_ : 0 < p1) (_ : 0 < p2), True :=
  ⟨2, 1, 2, one_pos, two_pos, trivial⟩

theorem chordDown_bounds_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (_ : 0 < p1) (_ : 0 < p2) (u : ℝ), True :=
  ⟨2, 1, 2, one_pos, two_pos, 3, trivial⟩

theorem chordLen_le_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (_ : 0 < p1) (_ : 0 < p2) (u : ℝ), True :=
  ⟨2, 1, 2, one_pos, two_pos, 3, trivial⟩

theorem hasDerivAt_Ar_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (_ : 0 < p1) (_ : 0 < p2) (u : ℝ), True :=
  ⟨2, 1, 2, one_pos, two_pos, 3, trivial⟩

theorem continuous_chordLen_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ), True :=
  ⟨2, 1, 2, trivial⟩

theorem Ar_sub_le_strip_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (W : ℝ) (_ : 0 < p1) (_ : 0 < p2) (_ : 0 ≤ W) (u : ℝ), True :=
  ⟨2, 1, 2, 1, one_pos, two_pos, zero_le_one, 3, trivial⟩

theorem ramp_unit_trap_nonvacuous :
    ∃ (α : ℝ) (β : ℝ) (_ : 0 < β) (s : ℕ), True :=
  ⟨1, 2, two_pos, 1, trivial⟩

theorem ramp_trap_bounds_nonvacuous :
    ∃ (h : ℕ) (α : ℝ) (β : ℝ) (_ : 0 < β), True :=
  ⟨2, 1, 2, two_pos, trivial⟩

theorem lam_trap_bound_nonvacuous :
    ∃ (h : ℕ) (p_m : ℝ) (p_i : ℝ) (_ : 0 < p_m) (_ : 0 < p_i) (c : ℝ), True :=
  ⟨2, 1, 2, one_pos, two_pos, 3, trivial⟩

theorem ar_trap_bound_nonvacuous :
    ∃ (h : ℕ) (p_o : ℝ) (p_m : ℝ) (p_i : ℝ) (_ : 0 < p_o) (_ : 0 < p_m) (_ : 0 < p_i) (c : ℝ), True :=
  ⟨2, 1, 2, 3, one_pos, two_pos, three_pos, 4, trivial⟩

theorem lemmaG_step1_nonvacuous :
    ∃ (h : ℕ) (p_i : ℝ) (_ : 0 < p_i) (c' : ℝ), True :=
  ⟨2, 1, one_pos, 3 / 2, trivial⟩

theorem lemmaG_ordered_nonvacuous :
    ∃ (h : ℕ) (p_o : ℝ) (p_m : ℝ) (p_i : ℝ) (_ : 0 < p_o) (_ : 0 < p_m) (_ : 0 < p_i) (c : ℝ), True :=
  ⟨2, 1, 2, 3, one_pos, two_pos, three_pos, 4, trivial⟩

theorem Ar_eq_double_integral_nonvacuous :
    ∃ (h : ℕ) (p1 : ℝ) (p2 : ℝ) (_ : 0 < p1) (_ : 0 < p2) (c : ℝ), True :=
  ⟨2, 1, 2, one_pos, two_pos, 3, trivial⟩

theorem vol3Box_eq_measure_nonvacuous :
    ∃ (h : ℕ) (p : Fin 3 → ℝ) (_ : ∀ (j : Fin 3), 0 < p j) (c : ℝ), True :=
  ⟨2, fun _ => 1, fun _ => one_pos, 3 / 2, trivial⟩

theorem vol3Box_perm_nonvacuous :
    ∃ (h : ℕ) (p : Fin 3 → ℝ) (_ : ∀ (j : Fin 3), 0 < p j) (σ : Equiv.Perm (Fin 3)) (c : ℝ), True :=
  ⟨2, ![1, 2, 3], by intro j; fin_cases j <;> norm_num, Equiv.swap 0 2, 5 / 2, trivial⟩

theorem theoremD_counting_step_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (t : ℝ), True :=
  ⟨2, fun _ => 1, fun _ => one_pos, 7 / 2, trivial⟩

theorem weightedCount3_perm_nonvacuous :
    ∃ (h : ℕ) (p : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (c : ℝ), True :=
  ⟨2, ![1, 2, 3], Equiv.swap 0 1, 5 / 2, trivial⟩

theorem weighted_facets_le_missed_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ), True :=
  ⟨2, fun _ => 1, 7 / 2, trivial⟩

theorem propositionS_4D_nonvacuous :
    ∃ (h : ℕ) (_ : 1 ≤ h) (v : Fin 4 → ℝ) (t : ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (_ : v 0 ≤ v 1) (_ : v 1 ≤ v 2) (_ : v 2 ≤ v 3) (_ : CheeseCut4D.IsGeneric4 (h + 1) v t), True :=
  ⟨1, le_rfl, fun _ => 1, 1 / 2, fun _ => one_pos, le_rfl, le_rfl, le_rfl, (by
      intro z k hz
      have hd : dot4 (fun _ => (1 : ℝ)) (fun i => ((z i : ℕ))) +
          prefixSum4 (fun _ => (1 : ℝ)) k =
          (((∑ i : Fin 4, (z i : ℕ)) +
            ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0) : ℕ) : ℝ) := by
        unfold dot4 prefixSum4; push_cast; simp
      rw [hd] at hz
      set m := (∑ i : Fin 4, (z i : ℕ)) +
        ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0)
      have h2 : ((2 * m : ℕ) : ℝ) = 1 := by push_cast; rw [← hz]; norm_num
      have h3 : 2 * m = 1 := by exact_mod_cast h2
      omega), trivial⟩

theorem mem_simplexSet_nonvacuous :
    ∃ (k : ℕ) (s : ℕ) (z : Fin k → ℕ), True :=
  ⟨3, 4, ![1, 0, 3], trivial⟩

theorem card_simplexSet_one_nonvacuous :
    ∃ (s : ℕ), True :=
  ⟨3, trivial⟩

theorem card_simplexSet_two_nonvacuous :
    ∃ (s : ℕ), True :=
  ⟨3, trivial⟩

theorem card_sum_eq_3_nonvacuous :
    ∃ (s : ℕ), True :=
  ⟨3, trivial⟩

theorem card_sum_eq_4_nonvacuous :
    ∃ (s : ℕ), True :=
  ⟨3, trivial⟩

theorem card_boxLayer3_of_lt_nonvacuous :
    ∃ (n : ℕ) (s : ℕ) (_ : s < n), True :=
  ⟨3, 2, by norm_num, trivial⟩

theorem card_box_sum_eq_4_nonvacuous :
    ∃ (n : ℕ) (s : ℕ) (_ : n ≤ s) (_ : s < 2 * n), True :=
  ⟨2, 3, by norm_num, by norm_num, trivial⟩

theorem lemmaA_hyperplane_count_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n), True :=
  ⟨4, le_rfl, trivial⟩

theorem lower_bound_F4_all_n_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n), True :=
  ⟨4, le_rfl, trivial⟩

theorem prefixSum4_zero_nonvacuous :
    ∃ (v : Fin 4 → ℝ), True :=
  ⟨![1, 2, 3, 4], trivial⟩

theorem prefixSum4_last_nonvacuous :
    ∃ (v : Fin 4 → ℝ), True :=
  ⟨![1, 2, 3, 4], trivial⟩

theorem prefixSum4_succ_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (k : Fin 4), True :=
  ⟨![1, 2, 3, 4], 2, trivial⟩

theorem prefixSum4_mono_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 ≤ v i) (a : Fin 5) (b : Fin 5) (_ : a ≤ b), True :=
  ⟨fun _ => 1, fun _ => zero_le_one, 1, 3, by decide, trivial⟩

theorem not_mem_badOffsets4_iff_nonvacuous :
    ∃ (n : ℕ) (v : Fin 4 → ℝ) (t : ℝ), True :=
  ⟨2, fun _ => 1, 1 / 2, trivial⟩

theorem dot4_insertNth_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (k : Fin 4) (m : ℕ) (y : Fin 3 → ℕ), True :=
  ⟨![1, 2, 3, 4], 2, 5, ![1, 0, 2], trivial⟩

theorem sum_dropCoord_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (k : Fin 4), True :=
  ⟨![1, 2, 3, 4], 2, trivial⟩

theorem lemmaK_four_slabs_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (v : Fin 4 → ℝ) (t : ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (_ : CheeseCut4D.IsGeneric4 n v t), True :=
  ⟨1, le_rfl, fun _ => 1, 1 / 2, fun _ => one_pos, (by
      intro z k hz
      have hd : dot4 (fun _ => (1 : ℝ)) (fun i => ((z i : ℕ))) +
          prefixSum4 (fun _ => (1 : ℝ)) k =
          (((∑ i : Fin 4, (z i : ℕ)) +
            ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0) : ℕ) : ℝ) := by
        unfold dot4 prefixSum4; push_cast; simp
      rw [hd] at hz
      set m := (∑ i : Fin 4, (z i : ℕ)) +
        ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0)
      have h2 : ((2 * m : ℕ) : ℝ) = 1 := by push_cast; rw [← hz]; norm_num
      have h3 : 2 * m = 1 := by exact_mod_cast h2
      omega), trivial⟩

theorem lemmaK_tail_form_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (v : Fin 4 → ℝ) (t : ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (_ : CheeseCut4D.IsGeneric4 n v t), True :=
  ⟨1, le_rfl, fun _ => 1, 1 / 2, fun _ => one_pos, (by
      intro z k hz
      have hd : dot4 (fun _ => (1 : ℝ)) (fun i => ((z i : ℕ))) +
          prefixSum4 (fun _ => (1 : ℝ)) k =
          (((∑ i : Fin 4, (z i : ℕ)) +
            ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0) : ℕ) : ℝ) := by
        unfold dot4 prefixSum4; push_cast; simp
      rw [hd] at hz
      set m := (∑ i : Fin 4, (z i : ℕ)) +
        ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0)
      have h2 : ((2 * m : ℕ) : ℝ) = 1 := by push_cast; rw [← hz]; norm_num
      have h3 : 2 * m = 1 := by exact_mod_cast h2
      omega), trivial⟩

theorem lemmaK_alpha_add_beta_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (v : Fin 4 → ℝ) (t : ℝ) (k : Fin 4), True :=
  ⟨2, by norm_num, fun _ => 1, 7 / 2, 1, trivial⟩

theorem card_lowerBdry_nonvacuous :
    ∃ (n : ℕ), True :=
  ⟨3, trivial⟩

theorem card_upperBdry_nonvacuous :
    ∃ (n : ℕ), True :=
  ⟨3, trivial⟩

theorem minCoord_le_nonvacuous :
    ∃ (n : ℕ) (z : Fin 4 → Fin n) (i : Fin 4), True :=
  ⟨3, ![2, 1, 0, 2], 1, trivial⟩

theorem exists_eq_minCoord_nonvacuous :
    ∃ (n : ℕ) (z : Fin 4 → Fin n), True :=
  ⟨3, ![2, 1, 0, 2], trivial⟩

theorem le_maxCoord_nonvacuous :
    ∃ (n : ℕ) (z : Fin 4 → Fin n) (i : Fin 4), True :=
  ⟨3, ![2, 1, 0, 2], 1, trivial⟩

theorem exists_eq_maxCoord_nonvacuous :
    ∃ (n : ℕ) (z : Fin 4 → Fin n), True :=
  ⟨3, ![2, 1, 0, 2], trivial⟩

theorem maxCoord_lt_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (z : Fin 4 → Fin n), True :=
  ⟨3, by norm_num, ![2, 1, 0, 2], trivial⟩

theorem diagStart_mem_lowerBdry_nonvacuous :
    ∃ (n : ℕ) (z : Fin 4 → Fin n), True :=
  ⟨3, ![2, 1, 1, 2], trivial⟩

theorem diagEnd_mem_upperBdry_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (z : Fin 4 → Fin n), True :=
  ⟨3, by norm_num, ![0, 1, 1, 0], trivial⟩

theorem diagStart_diagEnd_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (z0 : Fin 4 → Fin n) (_ : z0 ∈ CheeseCut4D.LowerBdry n), True :=
  ⟨3, by norm_num, ![0, 1, 1, 0], Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩, trivial⟩

theorem diagEnd_diagStart_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (z1 : Fin 4 → Fin n) (_ : z1 ∈ CheeseCut4D.UpperBdry n), True :=
  ⟨3, by norm_num, ![2, 1, 1, 2], Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩, trivial⟩

theorem diag_line_partition_4_nonvacuous :
    ∃ (n : ℕ), True :=
  ⟨3, trivial⟩

theorem diag_line_cut_identity_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (v : Fin 4 → ℝ) (t : ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (_ : CheeseCut4D.IsGeneric4 n v t), True :=
  ⟨1, le_rfl, fun _ => 1, 1 / 2, fun _ => one_pos, (by
      intro z k hz
      have hd : dot4 (fun _ => (1 : ℝ)) (fun i => ((z i : ℕ))) +
          prefixSum4 (fun _ => (1 : ℝ)) k =
          (((∑ i : Fin 4, (z i : ℕ)) +
            ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0) : ℕ) : ℝ) := by
        unfold dot4 prefixSum4; push_cast; simp
      rw [hd] at hz
      set m := (∑ i : Fin 4, (z i : ℕ)) +
        ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0)
      have h2 : ((2 * m : ℕ) : ℝ) = 1 := by push_cast; rw [← hz]; norm_num
      have h3 : 2 * m = 1 := by exact_mod_cast h2
      omega), trivial⟩

theorem cutCount4_le_diag_lines_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (v : Fin 4 → ℝ) (t : ℝ) (_ : CheeseCut4D.IsNormal4 v), True :=
  ⟨2, by norm_num, fun _ => 1, 7 / 2, isNormal4_of_nonneg_pos_sum (fun _ => zero_le_one) (by norm_num), trivial⟩

theorem lintegral_comp_mul_left_pos_nonvacuous :
    ∃ (a : ℝ) (_ : 0 < a) (f : ℝ → ENNReal) (_ : Measurable f), True :=
  ⟨2, two_pos, fun _ => 1, measurable_const, trivial⟩

theorem lintegral_unif_base_nonvacuous :
    ∃ (a : ℝ) (_ : 0 < a) (ψ : ℝ → ENNReal) (_ : Measurable ψ), True :=
  ⟨2, two_pos, fun _ => 1, measurable_const, trivial⟩

theorem lintegral_unif_conv_nonvacuous :
    ∃ (a : ℝ) (_ : 0 < a) (φ : ℝ → ℝ) (_ : CheeseCut4D.IsBddCompact φ) (ψ : ℝ → ENNReal) (_ : Measurable ψ), True :=
  ⟨2, two_pos, unifDensity 1, unifDensity_isBddCompact one_pos, fun _ => 1, measurable_const, trivial⟩

theorem volume_unit_cube_slab_le_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (M : ℝ) (_ : 0 ≤ M) (_ : ∀ (y : ℝ), CheeseCut4D.densityList [v 0, v 1, v 2, v 3] y ≤ M) (α : ℝ) (β : ℝ), True :=
  ⟨fun _ => 1, fun _ => one_pos, (8 / 3) / ∑ i : Fin 4, (fun _ => (1 : ℝ)) i, by positivity, theoremV_bound_4 (fun _ => one_pos), 0, 1, trivial⟩

theorem volume_box_slab_le_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (M : ℝ) (_ : 0 ≤ M) (_ : ∀ (y : ℝ), CheeseCut4D.densityList [v 0, v 1, v 2, v 3] y ≤ M) (c : ℝ) (L : ℝ) (α : ℝ) (β : ℝ) (_ : 0 < L), True :=
  ⟨fun _ => 1, fun _ => one_pos, (8 / 3) / ∑ i : Fin 4, (fun _ => (1 : ℝ)) i, by positivity, theoremV_bound_4 (fun _ => one_pos), 1, 2, 0, 1, two_pos, trivial⟩

theorem measure_hyperplane3_eq_zero_nonvacuous :
    ∃ (p : Fin 3 → ℝ) (_ : ∃ (j0 : Fin 3), p j0 ≠ 0) (c : ℝ), True :=
  ⟨![1, 0, 2], ⟨0, by norm_num⟩, 1, trivial⟩

theorem measurableSet_lowerMissCont_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4), True :=
  ⟨2, fun _ => 1, 5 / 2, 0, trivial⟩

theorem measurableSet_upperMissCont_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4), True :=
  ⟨2, fun _ => 1, 5 / 2, 0, trivial⟩

theorem measurableSet_cutCont_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (t : ℝ) (l : Fin 4), True :=
  ⟨2, fun _ => 1, 5 / 2, 0, trivial⟩

theorem volume_lowerMissCont_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (t : ℝ) (l : Fin 4), True :=
  ⟨2, fun _ => 1, fun _ => one_pos, 5 / 2, 0, trivial⟩

theorem upper_facet_sum_eq_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (t : ℝ), True :=
  ⟨2, fun _ => 1, fun _ => one_pos, 5 / 2, trivial⟩

theorem vol_cutCont_sum_eq_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (t : ℝ), True :=
  ⟨2, fun _ => 1, fun _ => one_pos, 5 / 2, trivial⟩

theorem vol_Kprime_le_of_density_bound_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (t : ℝ) (C : ℝ) (_ : 0 ≤ C) (_ : ∀ (y : ℝ), CheeseCut4D.densityList [v 0, v 1, v 2, v 3] y ≤ C / ∑ i : Fin 4, v i), True :=
  ⟨2, fun _ => 1, fun _ => one_pos, 5 / 2, 8 / 3, by norm_num, theoremV_bound_4 (fun _ => one_pos), trivial⟩

theorem theoremD_of_density_bound_nonvacuous :
    ∃ (h : ℕ) (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (t : ℝ) (_ : CheeseCut4D.IsGeneric4 (h + 1) v t) (C : ℝ) (_ : 0 ≤ C) (_ : ∀ (y : ℝ), CheeseCut4D.densityList [v 0, v 1, v 2, v 3] y ≤ C / ∑ i : Fin 4, v i), True :=
  ⟨0, fun _ => 1, fun _ => one_pos, 1 / 2, (by
      intro z k hz
      have hd : dot4 (fun _ => (1 : ℝ)) (fun i => ((z i : ℕ))) +
          prefixSum4 (fun _ => (1 : ℝ)) k =
          (((∑ i : Fin 4, (z i : ℕ)) +
            ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0) : ℕ) : ℝ) := by
        unfold dot4 prefixSum4; push_cast; simp
      rw [hd] at hz
      set m := (∑ i : Fin 4, (z i : ℕ)) +
        ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0)
      have h2 : ((2 * m : ℕ) : ℝ) = 1 := by push_cast; rw [← hz]; norm_num
      have h3 : 2 * m = 1 := by exact_mod_cast h2
      omega), 8 / 3, by norm_num, theoremV_bound_4 (fun _ => one_pos), trivial⟩

theorem theoremD_4D_upper_bound_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (v : Fin 4 → ℝ) (_ : CheeseCut4D.IsNormal4 v) (t : ℝ), True :=
  ⟨2, by norm_num, fun _ => 1, isNormal4_of_nonneg_pos_sum (fun _ => zero_le_one) (by norm_num), 7 / 2, trivial⟩

theorem maxCutCount4_le_theoremD_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨2, by norm_num, trivial⟩

theorem cutCount4_le_two_cube_of_half_nonvacuous :
    ∃ (n : ℕ) (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 ≤ v i) (_ : 0 < ∑ i : Fin 4, v i) (_ : (∑ i : Fin 4, v i) / 2 ≤ v 3) (t : ℝ), True :=
  ⟨2, ![0, 0, 0, 1], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_four], by norm_num [Fin.sum_univ_four], 1 / 2, trivial⟩

theorem theoremE_4D_upper_bound_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n) (v : Fin 4 → ℝ) (_ : CheeseCut4D.IsNormal4 v) (t : ℝ), True :=
  ⟨2, by norm_num, fun _ => 1, isNormal4_of_nonneg_pos_sum (fun _ => zero_le_one) (by norm_num), 7 / 2, trivial⟩

theorem maxCutCount4_le_theoremE_nonvacuous :
    ∃ (n : ℕ) (_ : 1 ≤ n), True :=
  ⟨2, by norm_num, trivial⟩

theorem zo02_4D_sandwich_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n), True :=
  ⟨4, le_rfl, trivial⟩

theorem isBddCompact_integrable_nonvacuous :
    ∃ (g : ℝ → ℝ) (_ : CheeseCut4D.IsBddCompact g), True :=
  ⟨unifDensity 1, unifDensity_isBddCompact one_pos, trivial⟩

theorem unifDensity_isSU_nonvacuous :
    ∃ (a : ℝ) (_ : 0 < a), True :=
  ⟨1, one_pos, trivial⟩

theorem unifDensity_isBddCompact_nonvacuous :
    ∃ (a : ℝ) (_ : 0 < a), True :=
  ⟨1, one_pos, trivial⟩

theorem integral_unifDensity_nonvacuous :
    ∃ (a : ℝ) (_ : 0 < a), True :=
  ⟨1, one_pos, trivial⟩

theorem conv_comm_nonvacuous :
    ∃ (g : ℝ → ℝ) (k : ℝ → ℝ) (x : ℝ), True :=
  ⟨unifDensity 1, unifDensity 2, 0, trivial⟩

theorem conv_isBddCompact_nonvacuous :
    ∃ (g : ℝ → ℝ) (k : ℝ → ℝ) (_ : CheeseCut4D.IsBddCompact g) (_ : CheeseCut4D.IsBddCompact k), True :=
  ⟨unifDensity 1, unifDensity 2, unifDensity_isBddCompact one_pos, unifDensity_isBddCompact two_pos, trivial⟩

theorem conv_assoc_nonvacuous :
    ∃ (g : ℝ → ℝ) (k : ℝ → ℝ) (h : ℝ → ℝ) (_ : CheeseCut4D.IsBddCompact g) (_ : CheeseCut4D.IsBddCompact k) (_ : CheeseCut4D.IsBddCompact h) (x : ℝ), True :=
  ⟨unifDensity 1, unifDensity 2, unifDensity 3, unifDensity_isBddCompact one_pos, unifDensity_isBddCompact two_pos, unifDensity_isBddCompact three_pos, 0, trivial⟩

theorem densityList_isBddCompact_nonvacuous :
    ∃ (as : List ℝ) (_ : as ≠ []) (_ : ∀ a ∈ as, 0 < a), True :=
  ⟨[1, 2], by simp, by norm_num, trivial⟩

theorem densityList_cons_cons_nonvacuous :
    ∃ (a : ℝ) (b : ℝ) (rest : List ℝ), True :=
  ⟨1, 2, [3], trivial⟩

theorem densityList_perm_nonvacuous :
    ∃ (as : List ℝ) (bs : List ℝ) (_ : as.Perm bs) (_ : ∀ a ∈ as, 0 < a), True :=
  ⟨[1, 2], [2, 1], List.Perm.swap 2 1 [], by norm_num, trivial⟩

theorem conv_scale_nonvacuous :
    ∃ (g : ℝ → ℝ) (k : ℝ → ℝ) (c : ℝ) (_ : 0 < c) (y : ℝ), True :=
  ⟨unifDensity 1, unifDensity 2, 2, two_pos, 0, trivial⟩

theorem unifDensity_scale_nonvacuous :
    ∃ (c : ℝ) (a : ℝ) (_ : 0 < c) (y : ℝ), True :=
  ⟨2, 1, two_pos, 0, trivial⟩

theorem densityList_scale_nonvacuous :
    ∃ (c : ℝ) (_ : 0 < c) (as : List ℝ) (y : ℝ), True :=
  ⟨2, two_pos, [1, 2], 0, trivial⟩

theorem layerCake_real_nonvacuous :
    ∃ (v : ℝ) (M : ℝ) (_ : 0 ≤ v) (_ : v ≤ M), True :=
  ⟨1, 2, zero_le_one, one_le_two, trivial⟩

theorem superlevelRadius_nonneg_nonvacuous :
    ∃ (g : ℝ → ℝ) (R : ℝ) (_ : 0 ≤ R) (_ : ∀ (x : ℝ), R < |x| → g x = 0) (lam : ℝ) (_ : 0 < lam), True :=
  ⟨unifDensity 1, 1, zero_le_one, fun x hx => by unfold unifDensity; exact ite_eq_right (not_le.2 (by linarith)), 1 / 2, by norm_num, trivial⟩

theorem su_superlevel_ae_nonvacuous :
    ∃ (g : ℝ → ℝ) (_ : CheeseCut4D.IsSU g) (R : ℝ) (_ : 0 ≤ R) (_ : ∀ (x : ℝ), R < |x| → g x = 0) (lam : ℝ) (_ : 0 < lam), True :=
  ⟨unifDensity 1, unifDensity_isSU one_pos, 1, zero_le_one, fun x hx => by unfold unifDensity; exact ite_eq_right (not_le.2 (by linarith)), 1 / 2, by norm_num, trivial⟩

theorem conv_symm_interval_nonvacuous :
    ∃ (r : ℝ) (s : ℝ) (_ : 0 ≤ r) (_ : 0 ≤ s) (x : ℝ), True :=
  ⟨1, 2, zero_le_one, zero_le_two, 1 / 2, trivial⟩

theorem conv_isSU_nonvacuous :
    ∃ (g : ℝ → ℝ) (k : ℝ → ℝ) (_ : CheeseCut4D.IsSU g) (_ : CheeseCut4D.IsSU k) (_ : CheeseCut4D.IsBddCompact g) (_ : CheeseCut4D.IsBddCompact k), True :=
  ⟨unifDensity 1, unifDensity 2, unifDensity_isSU one_pos, unifDensity_isSU two_pos, unifDensity_isBddCompact one_pos, unifDensity_isBddCompact two_pos, trivial⟩

theorem densityList_isSU_nonvacuous :
    ∃ (as : List ℝ) (_ : as ≠ []) (_ : ∀ a ∈ as, 0 < a), True :=
  ⟨[1, 2], by simp, by norm_num, trivial⟩

theorem densityList_le_zero_nonvacuous :
    ∃ (as : List ℝ) (_ : as ≠ []) (_ : ∀ a ∈ as, 0 < a) (y : ℝ), True :=
  ⟨[1, 2], by simp, by norm_num, 1, trivial⟩

theorem twoWeight_density_eq_nonvacuous :
    ∃ (b : ℝ) (c : ℝ) (_ : 0 < b) (_ : 0 < c) (_ : c ≤ b) (y : ℝ), True :=
  ⟨2, 1, two_pos, one_pos, one_le_two, 1 / 2, trivial⟩

theorem integral_twoWeightDensity_nonvacuous :
    ∃ (b : ℝ) (c : ℝ) (x : ℝ) (_ : 0 < c) (_ : c ≤ b) (_ : 0 ≤ x), True :=
  ⟨2, 1, 1 / 2, one_pos, one_le_two, by norm_num, trivial⟩

theorem twoWeightCdf_antitone_nonvacuous :
    ∃ (s : ℝ) (δ' : ℝ) (δ : ℝ) (x : ℝ) (_ : 0 < s) (_ : 0 ≤ x) (_ : 0 ≤ δ') (_ : δ' ≤ δ) (_ : δ < s / 2), True :=
  ⟨3, 1 / 4, 1 / 2, 1, three_pos, zero_le_one, by norm_num, by norm_num, by norm_num, trivial⟩

theorem transfer_central_le_nonvacuous :
    ∃ (b : ℝ) (c : ℝ) (ε : ℝ) (_ : 0 < c) (_ : c ≤ b) (_ : 0 ≤ ε) (_ : ε ≤ (b - c) / 2) (rest : List ℝ) (_ : ∀ w ∈ rest, 0 < w), True :=
  ⟨3, 1, 1 / 2, one_pos, by norm_num, by norm_num, by norm_num, [1], by norm_num, trivial⟩

theorem densityList_le_uniform_nonvacuous :
    ∃ (d : ℕ) (_ : 2 ≤ d) (as : List ℝ) (_ : as.length = d) (_ : ∀ a ∈ as, 0 < a) (_ : as.sum = 1) (y : ℝ), True :=
  ⟨2, le_rfl, [1 / 2, 1 / 2], rfl, by norm_num, by norm_num, 0, trivial⟩

theorem densityList_one_one_nonvacuous :
    ∃ (y : ℝ), True :=
  ⟨1 / 2, trivial⟩

theorem theoremV_bound_2_nonvacuous :
    ∃ (a : ℝ) (b : ℝ) (_ : 0 < a) (_ : 0 < b) (y : ℝ), True :=
  ⟨1, 2, one_pos, two_pos, 0, trivial⟩

theorem theoremV_bound_3_nonvacuous :
    ∃ (a : ℝ) (b : ℝ) (c : ℝ) (_ : 0 < a) (_ : 0 < b) (_ : 0 < c) (y : ℝ), True :=
  ⟨1, 2, 3, one_pos, two_pos, three_pos, 0, trivial⟩

theorem theoremV_bound_4_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (y : ℝ), True :=
  ⟨![1, 2, 3, 4], by intro i; fin_cases i <;> norm_num, 0, trivial⟩

theorem theoremV_4D_far_field_nonvacuous :
    ∃ (v : Fin 4 → ℝ) (_ : ∀ (i : Fin 4), 0 < v i) (_ : v 0 / ∑ i : Fin 4, v i < 1 / 10) (y : ℝ), True :=
  ⟨![1, 10, 10, 10], by intro i; fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_four], 0, trivial⟩

theorem secondOrderRatio_bounds_nonvacuous :
    ∃ (n : ℕ) (_ : 4 ≤ n), True :=
  ⟨4, le_rfl, trivial⟩

end NonVacuityWitnesses

section DefinitionTests

/-- `F4` -/
theorem sanity_F4_pos : F4 4 = 159 := by decide

theorem sanity_F4_neg : F4 4 ≠ 160 := by decide

/-- `IsNormal4` -/
theorem sanity_IsNormal4_pos : IsNormal4 ![0, 0, 2, 0] := fun h => by
  simpa using congrFun h 2

theorem sanity_IsNormal4_neg : ¬ IsNormal4 (0 : Fin 4 → ℝ) := fun h => h rfl

/-- `Meets4` -/
theorem sanity_Meets4_pos : Meets4 (fun _ => 1) 2 (fun _ => 0) :=
  ⟨fun _ => 1 / 2, fun i => by norm_num, by
    simp only [Fin.sum_univ_four]; norm_num⟩

theorem sanity_Meets4_neg : ¬ Meets4 (fun _ => 1) 5 (fun _ => 0) := by
  rintro ⟨x, hx, hs⟩
  simp only [OpenCube4, Set.mem_ofPred_eq] at hx
  simp only [Fin.sum_univ_four, one_mul] at hs
  have h0 := (hx 0).2
  have h1 := (hx 1).2
  have h2 := (hx 2).2
  have h3 := (hx 3).2
  norm_num at h0 h1 h2 h3
  linarith

/-- `OpenCube4` -/
theorem sanity_OpenCube4_pos :
    (fun _ => (1 / 2 : ℝ)) ∈ OpenCube4 (fun _ => 0) := fun i => by norm_num

theorem sanity_OpenCube4_neg :
    (fun _ => (1 : ℝ)) ∉ OpenCube4 (fun _ => 0) := fun h => by
  have := (h 0).2
  norm_num at this

/-- `cutSet4` -/
theorem sanity_cutSet4_pos :
    (fun _ => 0 : Fin 4 → Fin 1) ∈ cutSet4 1 (fun _ => 1) 2 :=
  mem_cutSet4.2 ⟨fun _ => 1 / 2, fun i => by norm_num, by
    simp only [Fin.sum_univ_four]; norm_num⟩

theorem sanity_cutSet4_neg :
    (fun _ => 0 : Fin 4 → Fin 1) ∉ cutSet4 1 (fun _ => 1) 5 := by
  rw [mem_cutSet4]
  rintro ⟨x, hx, hs⟩
  simp only [OpenCube4, Set.mem_ofPred_eq] at hx
  simp only [Fin.sum_univ_four, one_mul] at hs
  have h0 := (hx 0).2
  have h1 := (hx 1).2
  have h2 := (hx 2).2
  have h3 := (hx 3).2
  norm_num at h0 h1 h2 h3
  linarith

/-- `cutCount4` -/
theorem sanity_cutCount4_pos : cutCount4 1 (fun _ => 1) 2 = 1 :=
  le_antisymm (by simpa using cutCount4_le_pow4 1 (fun _ => 1) 2)
    (Finset.card_pos.2 ⟨_, sanity_cutSet4_pos⟩)

theorem sanity_cutCount4_neg : cutCount4 1 (fun _ => 1) 5 ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
  have hmem : a ∈ cutSet4 1 (fun _ => 1) 5 := by rw [ha]; exact Finset.mem_singleton_self a
  have : a = fun _ => 0 := Subsingleton.elim _ _
  exact sanity_cutSet4_neg (this ▸ hmem)

/-- `maxCutCount4` -/
theorem sanity_maxCutCount4_pos : maxCutCount4 2 = 15 := maxCutCount4_2

theorem sanity_maxCutCount4_neg : maxCutCount4 1 ≠ 2 := by
  rw [maxCutCount4_1]; decide

/-- `negSum4` -/
theorem sanity_negSum4_pos : negSum4 ![-1, 2, 0, -3] = 4 := by
  simp only [negSum4, Fin.sum_univ_four]; norm_num

theorem sanity_negSum4_neg : negSum4 (fun _ => 1) ≠ 4 := by
  simp only [negSum4, Fin.sum_univ_four]; norm_num

/-- `posSum4` -/
theorem sanity_posSum4_pos : posSum4 ![-1, 2, 0, -3] = 2 := by
  simp only [posSum4, Fin.sum_univ_four]; norm_num

theorem sanity_posSum4_neg : posSum4 (fun _ => -1) ≠ 4 := by
  simp only [posSum4, Fin.sum_univ_four]; norm_num

/-- `dot4` -/
theorem sanity_dot4_pos : dot4 ![1, 2, 3, 4] ![1, 1, 0, 2] = 11 := by
  simp only [dot4, Fin.sum_univ_four]; norm_num

theorem sanity_dot4_neg : dot4 ![1, 2, 3, 4] ![1, 1, 0, 2] ≠ 10 := by
  simp only [dot4, Fin.sum_univ_four]; norm_num

/-- `prefixSum4` -/
theorem sanity_prefixSum4_pos : prefixSum4 ![1, 2, 3, 4] 2 = 3 := by
  simp only [prefixSum4, Fin.sum_univ_four]; norm_num

theorem sanity_prefixSum4_neg : prefixSum4 ![1, 2, 3, 4] 2 ≠ 6 := by
  simp only [prefixSum4, Fin.sum_univ_four]; norm_num

/-- `IsGeneric4` -/
theorem sanity_IsGeneric4_pos : IsGeneric4 1 (fun _ => 1) (1 / 2) := by
  intro z k hz
  have hd : dot4 (fun _ => (1 : ℝ)) (fun i => ((z i : ℕ))) +
      prefixSum4 (fun _ => (1 : ℝ)) k =
      (((∑ i : Fin 4, (z i : ℕ)) +
        ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0) : ℕ) : ℝ) := by
    unfold dot4 prefixSum4; push_cast; simp
  rw [hd] at hz
  set m := (∑ i : Fin 4, (z i : ℕ)) +
    ∑ i : Fin 4, (if (i : ℕ) < (k : ℕ) then 1 else 0)
  have h2 : ((2 * m : ℕ) : ℝ) = 1 := by push_cast; rw [← hz]; norm_num
  have h3 : 2 * m = 1 := by exact_mod_cast h2
  omega

theorem sanity_IsGeneric4_neg : ¬ IsGeneric4 1 (fun _ => 1) 0 := fun h =>
  h (fun _ => 0) 0 (by simp [dot4, prefixSum4])

/-- `badOffsets4` -/
theorem sanity_badOffsets4_pos : (0 : ℝ) ∈ badOffsets4 1 (fun _ => 1) :=
  Finset.mem_image.2 ⟨((fun _ => 0), 0), by simp, by simp [dot4, prefixSum4]⟩

theorem sanity_badOffsets4_neg : (1 / 2 : ℝ) ∉ badOffsets4 1 (fun _ => 1) :=
  (not_mem_badOffsets4_iff 1 _ _).2 sanity_IsGeneric4_pos

/-- `dropCoord` -/
theorem sanity_dropCoord_pos :
    dropCoord 1 (![10, 20, 30, 40] : Fin 4 → ℕ) = ![10, 30, 40] := by decide

theorem sanity_dropCoord_neg :
    dropCoord 1 (![10, 20, 30, 40] : Fin 4 → ℕ) ≠ ![20, 30, 40] := by decide

/-- `dot3` -/
theorem sanity_dot3_pos : dot3 ![1, 2, 3] ![2, 1, 1] = 7 := by
  simp only [dot3, Fin.sum_univ_three]; norm_num

theorem sanity_dot3_neg : dot3 ![1, 2, 3] ![2, 1, 1] ≠ 6 := by
  simp only [dot3, Fin.sum_univ_three]; norm_num

/-- `slabCount4` -/
theorem sanity_slabCount4_pos : slabCount4 1 (fun _ => 1) 0 (1 / 2) = 1 := by
  unfold slabCount4
  rw [Finset.filter_true_of_mem (fun y _ => by
    simp [dot3]; norm_num)]
  simp

theorem sanity_slabCount4_neg : slabCount4 1 (fun _ => 1) 0 2 ≠ 1 := by
  unfold slabCount4
  rw [Finset.filter_false_of_mem (fun y _ => by simp [dot3])]
  simp

/-- `tailCount3` -/
theorem sanity_tailCount3_pos : tailCount3 1 (fun _ => 1) 1 = 1 := by
  unfold tailCount3
  rw [Finset.filter_true_of_mem (fun y _ => by simp [dot3])]
  simp

theorem sanity_tailCount3_neg : tailCount3 1 (fun _ => 1) 0 ≠ 1 := by
  unfold tailCount3
  rw [Finset.filter_false_of_mem (fun y _ => by simp [dot3])]
  simp

/-- `LowerBdry` -/
theorem sanity_LowerBdry_pos : (![1, 0, 1, 1] : Fin 4 → Fin 2) ∈ LowerBdry 2 :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, rfl⟩

theorem sanity_LowerBdry_neg : (fun _ => 1 : Fin 4 → Fin 2) ∉ LowerBdry 2 := by
  decide

/-- `UpperBdry` -/
theorem sanity_UpperBdry_pos : (![0, 0, 1, 0] : Fin 4 → Fin 2) ∈ UpperBdry 2 :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, 2, rfl⟩

theorem sanity_UpperBdry_neg : (fun _ => 0 : Fin 4 → Fin 2) ∉ UpperBdry 2 := by
  decide

/-- `minCoord` -/
theorem sanity_minCoord_pos : minCoord (n := 4) ![2, 1, 3, 1] = 1 := by decide

theorem sanity_minCoord_neg : minCoord (n := 4) ![2, 1, 3, 1] ≠ 2 := by decide

/-- `maxCoord` -/
theorem sanity_maxCoord_pos : maxCoord (n := 4) ![2, 1, 3, 1] = 3 := by decide

theorem sanity_maxCoord_neg : maxCoord (n := 4) ![2, 1, 3, 1] ≠ 2 := by decide

/-- `diagStart` -/
theorem sanity_diagStart_pos :
    diagStart (n := 4) ![2, 1, 3, 1] = ![1, 0, 2, 0] := by decide

theorem sanity_diagStart_neg :
    diagStart (n := 4) ![2, 1, 3, 1] ≠ ![2, 1, 3, 1] := by decide

/-- `diagEnd` -/
theorem sanity_diagEnd_pos :
    diagEnd (n := 4) (by norm_num) ![1, 0, 2, 0] = ![2, 1, 3, 1] := by decide

theorem sanity_diagEnd_neg :
    diagEnd (n := 4) (by norm_num) ![1, 0, 2, 0] ≠ ![1, 0, 2, 0] := by decide

/-- `diagLine` -/
theorem sanity_diagLine_pos :
    (![2, 1, 2, 1] : Fin 4 → Fin 3) ∈ diagLine 3 ![1, 0, 1, 0] :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩

theorem sanity_diagLine_neg :
    (![2, 1, 2, 1] : Fin 4 → Fin 3) ∉ diagLine 3 ![1, 1, 1, 1] := fun h => by
  have := (Finset.mem_filter.1 h).2
  revert this
  decide

/-- `missedUpper` -/
theorem sanity_missedUpper_pos :
    (fun _ => 0 : Fin 4 → Fin 1) ∈ missedUpper 1 (fun _ => 1) 10 :=
  Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩, by
    simp [dot4]; norm_num⟩

theorem sanity_missedUpper_neg :
    (fun _ => 0 : Fin 4 → Fin 1) ∉ missedUpper 1 (fun _ => 1) 2 := fun h => by
  have := (Finset.mem_filter.1 h).2
  simp [dot4] at this
  norm_num at this

/-- `missedLower` -/
theorem sanity_missedLower_pos :
    (fun _ => 0 : Fin 4 → Fin 1) ∈ missedLower 1 (fun _ => 1) (-1) :=
  Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, rfl⟩, by
    simp [dot4]⟩

theorem sanity_missedLower_neg :
    (fun _ => 0 : Fin 4 → Fin 1) ∉ missedLower 1 (fun _ => 1) 1 := fun h => by
  have := (Finset.mem_filter.1 h).2
  simp [dot4] at this
  norm_num at this

/-- `simplexSet` -/
theorem sanity_simplexSet_pos : (![1, 2] : Fin 2 → ℕ) ∈ simplexSet 2 3 :=
  mem_simplexSet.2 (by simp [Fin.sum_univ_two])

theorem sanity_simplexSet_neg : (![1, 1] : Fin 2 → ℕ) ∉ simplexSet 2 3 := by
  rw [mem_simplexSet]; simp [Fin.sum_univ_two]

/-- `boxLayer3` -/
theorem sanity_boxLayer3_pos : (boxLayer3 2 1).card = 3 := by decide

theorem sanity_boxLayer3_neg : (boxLayer3 2 1).card ≠ 4 := by decide

/-- `boxLayer4` -/
theorem sanity_boxLayer4_pos : (boxLayer4 2 2).card = 6 := by decide

theorem sanity_boxLayer4_neg : (boxLayer4 2 2).card ≠ 5 := by decide

/-- `trapSum` -/
theorem sanity_trapSum_pos : trapSum 2 id = 2 := by
  simp [trapSum, Finset.sum_range_succ]; norm_num

theorem sanity_trapSum_neg : trapSum 2 id ≠ 1 := by
  simp [trapSum, Finset.sum_range_succ]; norm_num

/-- `wHalf` -/
theorem sanity_wHalf_pos : wHalf 2 2 = 1 / 2 := by simp [wHalf]

theorem sanity_wHalf_neg : wHalf 2 1 ≠ 1 / 2 := by norm_num [wHalf]

/-- `quadRamp` -/
theorem sanity_quadRamp_pos : quadRamp 2 = 2 := by norm_num [quadRamp]

theorem sanity_quadRamp_neg : quadRamp (-1) ≠ 1 / 2 := by norm_num [quadRamp]

/-- `lam1` -/
theorem sanity_lam1_pos : lam1 2 1 1 = 1 := by norm_num [lam1]

theorem sanity_lam1_neg : lam1 2 1 5 ≠ 5 := by norm_num [lam1]

/-- `Ar` -/
theorem sanity_Ar_pos : Ar 1 1 1 2 = 1 := by
  rw [Ar_closed_form one_pos one_pos]; norm_num [quadRamp]

theorem sanity_Ar_neg : Ar 1 1 1 1 ≠ 1 := by
  rw [Ar_closed_form one_pos one_pos]; norm_num [quadRamp]

/-- `chordDown` -/
theorem sanity_chordDown_pos : chordDown 1 1 1 (3 / 2) = 1 / 2 := by
  norm_num [chordDown]

theorem sanity_chordDown_neg : chordDown 1 1 1 (1 / 2) ≠ 1 / 2 := by
  norm_num [chordDown]

/-- `chordUp` -/
theorem sanity_chordUp_pos : chordUp 1 1 1 (1 / 2) = 1 / 2 := by
  norm_num [chordUp]

theorem sanity_chordUp_neg : chordUp 1 1 1 3 ≠ 3 := by norm_num [chordUp]

/-- `chordLen` -/
theorem sanity_chordLen_pos : chordLen 1 1 1 (3 / 2) = 1 / 2 := by
  norm_num [chordLen, chordUp, chordDown]

theorem sanity_chordLen_neg : chordLen 1 1 1 3 ≠ 1 := by
  norm_num [chordLen, chordUp, chordDown]

/-- `weightedCount3` -/
theorem sanity_weightedCount3_pos : weightedCount3 0 (fun _ => 1) 1 = 1 / 8 := by
  simp [weightedCount3, dot3, wHalf]; norm_num

theorem sanity_weightedCount3_neg : weightedCount3 0 (fun _ => 1) 0 ≠ 1 / 8 := by
  simp [weightedCount3, dot3]

/-- `vol3Box` -/
theorem sanity_vol3Box_pos : vol3Box 1 (fun _ => 1) 3 = 1 := by
  unfold vol3Box
  have hc : ∀ x ∈ Set.uIcc (0 : ℝ) ((1 : ℕ) : ℝ),
      Ar 1 ((fun _ => (1 : ℝ)) 1) ((fun _ => (1 : ℝ)) 2)
        (3 - (fun _ => (1 : ℝ)) 0 * x) = 1 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    obtain ⟨h0, h1⟩ := hx
    push_cast at h1
    rw [Ar_closed_form one_pos one_pos]
    simp only [quadRamp]
    push_cast
    rw [max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith)]
    ring
  rw [intervalIntegral.integral_congr hc]
  simp

theorem sanity_vol3Box_neg : vol3Box 1 (fun _ => 1) 0 ≠ 1 := by
  unfold vol3Box
  have hc : ∀ x ∈ Set.uIcc (0 : ℝ) ((1 : ℕ) : ℝ),
      Ar 1 ((fun _ => (1 : ℝ)) 1) ((fun _ => (1 : ℝ)) 2)
        (0 - (fun _ => (1 : ℝ)) 0 * x) = 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    obtain ⟨h0, h1⟩ := hx
    push_cast at h1
    rw [Ar_closed_form one_pos one_pos]
    simp only [quadRamp]
    push_cast
    rw [max_eq_right (by linarith : (0 : ℝ) - 1 * x ≤ 0),
      max_eq_right (by linarith : (0 : ℝ) - 1 * x - 1 * 1 ≤ 0),
      max_eq_right (by linarith : (0 : ℝ) - 1 * x - 1 * 1 - 1 * 1 ≤ 0)]
    norm_num
  rw [intervalIntegral.integral_congr hc]
  simp

/-- `IsBddCompact` -/
theorem sanity_IsBddCompact_pos : IsBddCompact (unifDensity 1) :=
  unifDensity_isBddCompact one_pos

theorem sanity_IsBddCompact_neg : ¬ IsBddCompact (fun _ => 1) := by
  rintro ⟨-, -, -, R, hR, h⟩
  have := h (R + 1) (by rw [abs_of_pos (by linarith)]; linarith)
  norm_num at this

/-- `unifDensity` -/
theorem sanity_unifDensity_pos : unifDensity 2 0 = 1 / 2 := by
  norm_num [unifDensity]

theorem sanity_unifDensity_neg : unifDensity 2 2 ≠ 1 / 2 := by
  norm_num [unifDensity]

/-- `IsSU` -/
theorem sanity_IsSU_pos : IsSU (unifDensity 1) := unifDensity_isSU one_pos

theorem sanity_IsSU_neg : ¬ IsSU (fun x => x) := fun h => by
  have := h.1 (-1)
  norm_num at this

/-- `conv` -/
theorem sanity_conv_pos : conv (unifDensity 1) (unifDensity 1) 0 = 1 := by
  show densityList [1, 1] 0 = 1
  rw [densityList_one_one]; norm_num

theorem sanity_conv_neg : conv (unifDensity 1) (unifDensity 1) 1 ≠ 1 := by
  show densityList [1, 1] 1 ≠ 1
  rw [densityList_one_one]; norm_num

/-- `densityList` -/
theorem sanity_densityList_pos : densityList [1 / 2, 1 / 2] 0 = 2 :=
  theoremV_val_2

theorem sanity_densityList_neg : densityList [1, 1] 0 ≠ 2 := by
  rw [densityList_one_one]; norm_num

/-- `superlevelRadius` -/
theorem sanity_superlevelRadius_pos :
    superlevelRadius (unifDensity 1) (1 / 2) = 1 / 2 := by
  unfold superlevelRadius
  have hs : {x : ℝ | 0 ≤ x ∧ 1 / 2 < unifDensity 1 x} = Set.Icc 0 (1 / 2) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, unifDensity]
    constructor
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      split_ifs at h with hc
      · rwa [abs_of_nonneg hx] at hc
      · norm_num at h
    · rintro ⟨hx, h⟩
      refine ⟨hx, ?_⟩
      split_ifs with hc
      · norm_num
      · exact absurd (by rw [abs_of_nonneg hx]; linarith) hc
  rw [hs, csSup_Icc (by norm_num)]

theorem sanity_superlevelRadius_neg :
    superlevelRadius (unifDensity 1) 2 ≠ 1 / 2 := by
  unfold superlevelRadius
  have hs : {x : ℝ | 0 ≤ x ∧ 2 < unifDensity 1 x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      unifDensity]
    intro _
    split_ifs <;> norm_num
  rw [hs, Real.sSup_empty]; norm_num

/-- `twoWeightCdf` -/
theorem sanity_twoWeightCdf_pos : twoWeightCdf 2 0 (1 / 2) = 3 / 4 := by
  norm_num [twoWeightCdf]

theorem sanity_twoWeightCdf_neg : twoWeightCdf 3 1 (1 / 2) ≠ 1 / 2 := by
  norm_num [twoWeightCdf]

/-- `LowerMissCont` -/
theorem sanity_LowerMissCont_pos :
    (fun _ => (1 / 2 : ℝ)) ∈ LowerMissCont 1 (fun _ => 1) 1 0 := by
  refine ⟨fun j => by norm_num, ?_⟩
  simp [dropCoord]; norm_num

theorem sanity_LowerMissCont_neg :
    (fun _ => (1 / 2 : ℝ)) ∉ LowerMissCont 1 (fun _ => 1) 2 0 := fun h => by
  have := h.2
  simp [dropCoord] at this
  norm_num at this

/-- `UpperMissCont` -/
theorem sanity_UpperMissCont_pos :
    (fun _ => (1 / 2 : ℝ)) ∈ UpperMissCont 1 (fun _ => 1) 8 0 := by
  refine ⟨fun j => by norm_num, ?_⟩
  simp [dropCoord]; norm_num

theorem sanity_UpperMissCont_neg :
    (fun _ => (1 / 2 : ℝ)) ∉ UpperMissCont 1 (fun _ => 1) 4 0 := fun h => by
  have := h.2
  simp [dropCoord] at this
  norm_num at this

/-- `CutCont` -/
theorem sanity_CutCont_pos :
    (fun _ => (1 / 2 : ℝ)) ∈ CutCont 1 (fun _ => 1) 2 0 := by
  refine ⟨fun j => by norm_num, ?_, ?_⟩
  · simp [dropCoord]; norm_num
  · simp [dropCoord]; norm_num

theorem sanity_CutCont_neg :
    (fun _ => (1 / 2 : ℝ)) ∉ CutCont 1 (fun _ => 1) 1 0 := fun h => by
  have := h.2.1
  simp [dropCoord] at this
  norm_num at this

/-- `secondOrderRatio` -/
theorem sanity_secondOrderRatio_pos : secondOrderRatio 2 = -19 / 12 := by
  rw [secondOrderRatio, maxCutCount4_2]; norm_num

theorem sanity_secondOrderRatio_neg : secondOrderRatio 1 ≠ 0 := by
  rw [secondOrderRatio, maxCutCount4_1]; norm_num

end DefinitionTests

end CheeseCut4D
