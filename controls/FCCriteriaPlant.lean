import LeanClassics.FCNyman
import LeanClassics.FCWeil
-- Control for FCNyman / FCWeil (formal-conjectures' beurling_nyman_criterion and weil_positivity_criterion): every
-- example before "Positive controls" MUST fail (lines pinned in controls/plant_fc_criteria.sh); the positive controls
-- after it MUST NOT.
open Real MeasureTheory
open scoped CompactlySupported Convolution ContDiff
open LeanClassics.FCRH.RiemannHypothesis

-- 1. Nyman with θ ∈ (0, 1) open instead of (0, 1]
example : RiemannHypothesis ↔ Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioo 0 1) (h : ∑ ν, c ν * θ ν = 0) } :=
  beurling_nyman_criterion
-- 2. Nyman without the constraint Σ c_ν θ_ν = 0
example : RiemannHypothesis ↔ Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) } :=
  beurling_nyman_criterion
-- 3. Weil with the inequality reversed
example : RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      0 ≤ weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) :=
  weil_positivity_criterion
-- 4. Weil without the test-function condition
example : RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 :=
  weil_positivity_criterion
-- 5. Weil with the prime factors dropped
example : RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) ≤ 0 :=
  weil_positivity_criterion
-- 6. Weil on g ⋆ g instead of g ⋆ g(−·)
example : RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ g) + ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ g) ≤ 0 :=
  weil_positivity_criterion
-- 7. Weil with False in place of RH (the statement must not be vacuous)
example : False ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 :=
  weil_positivity_criterion

-- Positive controls: the true statements, retyped
example : RiemannHypothesis ↔ Dense { fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) } :=
  beurling_nyman_criterion
example : RiemannHypothesis ↔ ∀ g : C_c(ℝ, ℝ), ContDiff ℝ ∞ g → IsTestFunction g →
      weilArchimedean (g ⋆ fun x ↦ g (-x)) +
        ∑' p : Nat.Primes, weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 :=
  weil_positivity_criterion
example (g : ℝ → ℝ) : IsTestFunction g ↔
    (∫ x, g x * exp (x / 2) = 0 ∧ ∫ x, g x * exp (-x / 2) = 0) := Iff.rfl
