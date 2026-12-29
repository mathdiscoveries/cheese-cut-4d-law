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
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Data.List.Perm.Basic

/-!
# Real-valued weights, ramps and 1D densities

The five real-valued definitions shared by Lemma G and Theorem V (1D):

* `wHalf h s`: endpoint half-weight (`1/2` at `s = h`, else `1`).
* `trapSum h f`: trapezoid-rule sum of `f` over `[0, h]`.
* `quadRamp u`: quadratic ramp `max(u, 0)² / 2`.
* `unifDensity a`: density of `a U` for `U ~ Unif[-1/2, 1/2]` (for `a > 0`).
* `twoWeightCdf s δ x`: total piecewise real function giving the central probability (CDF of
  `|b U₁ + c U₂|`, not of the signed sum `b U₁ + c U₂`) `P(|b U₁ + c U₂| ≤ x)` on the proved
  domain `b ≥ c > 0` and `x ≥ 0` (`s = b + c > 0`, `δ = (b - c) / 2 ∈ [0, s / 2)`).

They live in one module so that the proof terms Lean abstracts out of their
numerals (`(2 : ℝ)`) have one owner here, exactly as in the one-file
`Challenge.lean`, and the kernel comparator sees identical values.
-/

@[expose] public section

namespace CheeseCut4D

open Finset MeasureTheory

/-- Endpoint half-weight `w_h(s) = 1/2` if `s = h`, `1` otherwise. -/
noncomputable def wHalf (h s : ℕ) : ℝ :=
  if s = h then 1 / 2 else 1

/-- Trapezoid rule sum `∑_{s=0}^{h-1} (f(s) + f(s+1)) / 2`. -/
noncomputable def trapSum (h : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ s ∈ Finset.range h, (f (s : ℝ) + f ((s + 1 : ℕ) : ℝ)) / 2

/-- Quadratic ramp `max(u, 0)² / 2`, continuously differentiable with derivative `max(u, 0)`. -/
noncomputable def quadRamp (u : ℝ) : ℝ :=
  (max u 0) ^ 2 / 2

/-- Density of `a U` (`U ~ Unif[-1/2, 1/2]`) for `a > 0`: `(1 / a) 1_{[-a/2, a/2]}`. -/
noncomputable def unifDensity (a : ℝ) (x : ℝ) : ℝ :=
  if |x| ≤ a / 2 then 1 / a else 0

/-- Total piecewise real function giving the central probability (CDF of the absolute sum)
`G(x; s, δ) = P(|b U₁ + c U₂| ≤ x)` for independent `U₁, U₂ ~ Unif[-1/2, 1/2]` on the proved
parameter range `b ≥ c > 0` and `x ≥ 0` (equivalently `s = b + c > 0`,
`δ = (b - c) / 2 ∈ [0, s / 2)`, and `x ≥ 0`; see `integral_twoWeightDensity`). Not the CDF of
the signed sum `b U₁ + c U₂`. -/
noncomputable def twoWeightCdf (s δ x : ℝ) : ℝ :=
  if x ≤ δ then 2 * x / (s / 2 + δ)
  else if x ≤ s / 2 then 1 - (s / 2 - x) ^ 2 / (s ^ 2 / 4 - δ ^ 2)
  else 1

end CheeseCut4D
