import LeanClassics.SalemConverse
-- Control for SalemConverse.lean: lines 7, 11, 14, 17, 21, 24 and 27 MUST each fail;
-- the positive controls after them MUST NOT. Each failing example is a near miss of a proved statement.
open Complex MeasureTheory FourierTransform LeanClassics.Salem LeanClassics.SalemConverse

-- 1. The Fourier transform of K on the conjugate line σ − 2πiξ
example (σ ξ : ℝ) : 𝓕 (K σ) ξ = mellin g (σ - 2 * Real.pi * ξ * I) := fourier_K σ ξ

-- 2. RH ⇒ Salem's condition, asked for 1/4 < σ
example (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 4 < σ) (h2 : σ < 1) : SalemCondition σ :=
  salemCondition_of_riemannHypothesis hRH h1 h2

-- 3. The kernel bound with e^{−2σ|u|}
example {σ : ℝ} (h1 : σ ≤ 1) (u : ℝ) : ‖K σ u‖ ≤ Real.exp (-(2 * σ) * |u|) := norm_K_le h1 u

-- 4. The criterion with σ < 2
example : RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → σ < 2 → SalemCondition σ := riemannHypothesis_iff_salem

-- 5. The line criterion at σ = 1 allowed
example {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1) : SalemCondition σ ↔ ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0 :=
  salemCondition_iff h0 h1

-- 6. The approximate identity with total mass 2
example : ∫ t, (ρ : ℝ → ℂ) t = 2 := integral_ρ

-- 7. Zero-free line dropped
example {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : SalemCondition σ := salemCondition_of_forall_ne_zero h0 h1

-- Positive controls: the true statements, retyped, are accepted.
example (σ ξ : ℝ) : 𝓕 (K σ) ξ = mellin g (σ + 2 * Real.pi * ξ * I) := fourier_K σ ξ
example (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ) (h2 : σ < 1) : SalemCondition σ :=
  salemCondition_of_riemannHypothesis hRH h1 h2
example {σ : ℝ} (h1 : σ ≤ 1) (u : ℝ) : ‖K σ u‖ ≤ Real.exp (-σ * |u|) := norm_K_le h1 u
example : RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → SalemCondition σ := riemannHypothesis_iff_salem
example {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : SalemCondition σ ↔ ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0 :=
  salemCondition_iff h0 h1
example : ∫ t, (ρ : ℝ → ℂ) t = 1 := integral_ρ
example (u : ℝ) (σ : ℝ) : K σ u = (Real.exp (-σ * u) : ℂ) * g (Real.exp (-u)) := rfl
