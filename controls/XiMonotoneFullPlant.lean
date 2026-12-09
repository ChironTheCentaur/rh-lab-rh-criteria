import LeanClassics.XiMonotoneFull
-- Control for XiMonotoneFull: every example before "Positive controls" MUST fail
-- (lines pinned in controls/plant_xi_monotone_full.sh); the positive controls after it MUST NOT.
open Complex LeanClassics.Lagarias LeanClassics.SondowDumitrescu

-- 1. the unconditional right half-line moved to σ ≥ 9/10
example (t : ℝ) : StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ici (9 / 10)) :=
  strictMonoOn_norm_xi_one t
-- 2. the unconditional left half-line moved to σ ≤ 1/10
example (t : ℝ) : StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 10)) :=
  strictAntiOn_norm_xi_zero t
-- 3. Corollary 1 with "increasing" on the left half-line
example : RiemannHypothesis ↔
    ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) :=
  riemannHypothesis_iff_strictAntiOn_norm_xi
-- 4. Theorem 1 (right) from zeros to the RIGHT of σ₀
example {σ₀ : ℝ} (h : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → σ₀ ≤ ρ.re) (t : ℝ) :
    StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ici σ₀) :=
  strictMonoOn_norm_xi_Ici h t
-- 5. the reflection about 0 instead of 1/2
example (σ t : ℝ) : ‖ξ ((σ : ℂ) + t * I)‖ = ‖ξ (((-σ : ℝ) : ℂ) + t * I)‖ :=
  norm_xi_reflect σ t
-- 6. the closed criterion with the half-line moved to σ ≤ 1/4
example : RiemannHypothesis ↔
    ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 4)) :=
  riemannHypothesis_iff_strictAntiOn_norm_xi_Iic

-- Positive controls: the true statements, same proof terms.
example (t : ℝ) : StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ici 1) :=
  strictMonoOn_norm_xi_one t
example (t : ℝ) : StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iic 0) :=
  strictAntiOn_norm_xi_zero t
example : RiemannHypothesis ↔
    ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) :=
  riemannHypothesis_iff_strictAntiOn_norm_xi
example {σ₀ : ℝ} (h : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → ρ.re ≤ σ₀) (t : ℝ) :
    StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ici σ₀) :=
  strictMonoOn_norm_xi_Ici h t
example (σ t : ℝ) : ‖ξ ((σ : ℂ) + t * I)‖ = ‖ξ (((1 - σ : ℝ) : ℂ) + t * I)‖ :=
  norm_xi_reflect σ t
example : RiemannHypothesis ↔
    ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) :=
  riemannHypothesis_iff_strictAntiOn_norm_xi_Iic
example : RiemannHypothesis ↔
    ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ici (1 / 2)) :=
  riemannHypothesis_iff_strictMonoOn_norm_xi_Ici
