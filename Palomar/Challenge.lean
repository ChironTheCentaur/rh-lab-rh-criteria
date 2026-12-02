/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Challenge: Analytic Equivalences to the Riemann Hypothesis (Li, Beurling–Nyman, Weil)

Verbatim definitions and statements of `li_criterion`, `beurling_nyman_criterion`, and
`weil_positivity_criterion` from `google-deepmind/formal-conjectures`
(`FormalConjectures/Paper/RiemannHypothesisEquivalents.lean`).
-/

@[expose] public section

open Real MeasureTheory
open scoped ArithmeticFunction.sigma CompactlySupported Convolution ContDiff

namespace RiemannHypothesis

/-- The nontrivial zeros of the Riemann zeta function with positive imaginary part. -/
def nontrivialPosZeros : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ riemannZeta z = 0}

/-- Li's coefficients `λ_n = ∑_ρ 2 Re(1 - (1 - 1/ρ)^n)`. -/
noncomputable def lambda (n : ℕ) : ℝ := ∑' ρ : nontrivialPosZeros, 2 * (1 - (1 - 1 / ρ.1) ^ n).re

/-- The function `ρ_θ(x) = {θ / x}` appearing in the Beurling–Nyman criterion. -/
noncomputable def fractScalarInv (θ : ℝ) (x : ℝ) : ℝ := Int.fract (θ / x)

theorem aEStronglyMeasurable_fractScalarInv (θ : ℝ) : AEStronglyMeasurable (fractScalarInv θ) :=
  (measurable_fract.comp (measurable_const.div measurable_id)).aestronglyMeasurable

theorem fractScalarInv_memLp2 (θ : ℝ) :
    MemLp (fractScalarInv θ) 2 (volume.restrict (Set.Ioc 0 1)) :=
  .of_bound (aEStronglyMeasurable_fractScalarInv θ).restrict 1 <|
    Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le

/-- The linear combination `∑_ν c_ν ρ_{θ_ν}` in `L^2(0, 1)`. -/
noncomputable def fractScalarInvSumL2 (n : ℕ) (c θ : Fin n → ℝ) :
    Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ∑ ν, c ν • (fractScalarInv_memLp2 (θ ν)).toLp _

/-- The additive Archimedean factor appearing in the Weil criterion. -/
noncomputable def weilArchimedean (f : ℝ → ℝ) : ℝ :=
  ((4 * π).log + eulerMascheroniConstant) * f 0 +
    ∫ x in Set.Ioi 0, (f x + f (-x) - 2 * exp (-x / 2) * f 0) * exp (x / 2) / (exp x - exp (-x))

/-- The additive non-Archimedean factor appearing in the Weil criterion. -/
noncomputable def weilNonArchimedean (p : ℕ) (f : ℝ → ℝ) : ℝ :=
    log p * ∑' m : ℕ, exp (-(m + 1) * log p / 2) * (f ((m + 1) * log p) + f (-(m + 1) * log p))

/-- The additive vanishing condition on Weil test functions. -/
def IsTestFunction (g : ℝ → ℝ) : Prop := ∫ x, g x * exp (x / 2) = 0 ∧ ∫ x, g x * exp (-x / 2) = 0

/-- **Li's Criterion (1997):** RH is equivalent to `λ_n > 0` for all `n > 0`. -/
theorem li_criterion : _root_.RiemannHypothesis ↔ ∀ n > 0, 0 < lambda n := by
  sorry

/-- **Beurling–Nyman Criterion (1950/1955):** RH is equivalent to density of `∑ c_ν ρ_{θ_ν}` in `L²(0, 1)`. -/
theorem beurling_nyman_criterion : _root_.RiemannHypothesis ↔
    Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) } := by
  sorry

/-- **Weil's Positivity Criterion (1952):** RH is equivalent to non-positivity of Weil's functional on `g ⋆ g*`. -/
theorem weil_positivity_criterion :
    _root_.RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 := by
  sorry

end RiemannHypothesis
