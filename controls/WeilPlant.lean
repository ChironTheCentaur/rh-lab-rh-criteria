import LeanClassics.WeilConverse
-- Control for WeilPositivity/WeilLaplace/WeilConverse: every example in part A MUST fail (one error line each,
-- checked as a set by controls/plant_weil.sh); every example in part B MUST be accepted.
open Complex Zeta23 Zeta23.EF LeanClassics.Weil
open scoped ComplexConjugate ComplexOrder ContDiff

-- A. Near misses (each is false or not what is proved).
-- A1. Positivity for merely continuous f (the explicit formula needs C²).
example (hRH : RiemannHypothesis) {f : ℝ → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f) :
    0 ≤ weilDistribution (weilSquare f) := weilDistribution_weilSquare_nonneg hRH hf hfc
-- A2. Strict positivity (false: f = 0).
example (hRH : RiemannHypothesis) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    0 < weilDistribution (weilSquare f) := weilDistribution_weilSquare_nonneg hRH hf hfc
-- A3. The uniqueness theorem with Re p ≥ 0 (false: a constant).
example {ι : Type} [Countable ι] (p a : ι → ℂ) (hp : Function.Injective p)
    (hre : ∀ i, |(p i).re| ≤ 1 / 2) (hfin : ∀ s₁ : ℂ, {i | ‖p i - s₁‖ < 1}.Finite)
    (ha : Summable fun i => ‖a i‖) {B : ℝ}
    (hB : ∀ t : ℝ, 0 ≤ t → ‖∑' i, a i * cexp (p i * t)‖ ≤ B) (i₀ : ι) (hi₀ : 0 ≤ (p i₀).re) :
    a i₀ = 0 := exp_sum_coeff_eq_zero p a hp hre hfin ha hB i₀ hi₀
-- A4. Weil's form symmetric instead of Hermitian.
example (f g : ℝ → ℂ) : Z.W g f = Z.W f g := W_swap f g
-- A5. The criterion with strict positivity.
example : RiemannHypothesis ↔ ∀ f : ℝ → ℂ, ContDiff ℝ 2 f → HasCompactSupport f →
    0 < weilDistribution (weilSquare f) := riemannHypothesis_iff_weil_nonneg
-- A6. The Weil distribution with the prime sum added instead of subtracted.
example (k : ℝ → ℂ) : weilDistribution k = paperFT k (I / 2) + paperFT k (-I / 2)
    + ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n))
    + (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * (gammaBracket r : ℂ) := rfl
-- A7. The explicit formula for f ⋆ f̃ against W(f, f̃) instead of W(f, f).
example {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    weilDistribution (weilSquare f) = Z.W f (tilde f) := weilDistribution_weilSquare hf hfc
-- A8. The 2 × 2 bound with the factor 1/2.
example {w b : ℂ} (h : ∀ c : ℂ, 0 ≤ (w + conj c * b + c * conj b + c * conj c * w).re) :
    ‖b‖ ≤ w.re / 2 := norm_le_of_forall_re_nonneg h

-- B. Positive controls: the true statements and definitions, retyped, are accepted.
example (hRH : RiemannHypothesis) {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    0 ≤ weilDistribution (weilSquare f) := weilDistribution_weilSquare_nonneg hRH hf hfc
example {ι : Type} [Countable ι] (p a : ι → ℂ) (hp : Function.Injective p)
    (hre : ∀ i, |(p i).re| ≤ 1 / 2) (hfin : ∀ s₁ : ℂ, {i | ‖p i - s₁‖ < 1}.Finite)
    (ha : Summable fun i => ‖a i‖) {B : ℝ}
    (hB : ∀ t : ℝ, 0 ≤ t → ‖∑' i, a i * cexp (p i * t)‖ ≤ B) (i₀ : ι) (hi₀ : 0 < (p i₀).re) :
    a i₀ = 0 := exp_sum_coeff_eq_zero p a hp hre hfin ha hB i₀ hi₀
example (f g : ℝ → ℂ) : Z.W g f = conj (Z.W f g) := W_swap f g
example : RiemannHypothesis ↔ ∀ f : ℝ → ℂ, ContDiff ℝ 2 f → HasCompactSupport f →
    0 ≤ weilDistribution (weilSquare f) := riemannHypothesis_iff_weil_nonneg
example : RiemannHypothesis ↔ ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
    0 ≤ (weilDistribution (weilSquare f)).re := riemannHypothesis_iff_weil_nonneg_smooth
example (k : ℝ → ℂ) : weilDistribution k = paperFT k (I / 2) + paperFT k (-I / 2)
    - ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n))
    + (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * (gammaBracket r : ℂ) := rfl
example {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    weilDistribution (weilSquare f) = Z.W f f := weilDistribution_weilSquare hf hfc
example (f : ℝ → ℂ) (x : ℝ) : weilSquare f x = ∫ t : ℝ, f t * conj (f (t - x)) := weilSquare_apply f x
example : Z = zetaZeroConfig := rfl
example : Z.carrier = {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} := rfl
example : Z.mult = fun ρ => (analyticOrderAt riemannZeta ρ).toNat := rfl
example {w b : ℂ} (h : ∀ c : ℂ, 0 ≤ (w + conj c * b + c * conj b + c * conj c * w).re) :
    ‖b‖ ≤ w.re := norm_le_of_forall_re_nonneg h
