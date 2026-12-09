import LeanClassics.BagchiHardy
-- Control for BagchiHardy.lean: the near misses numbered 1-9 below MUST each fail (at the line of their
-- proof term, listed in controls/plant_bagchi.sh); the positive controls after them MUST NOT.
open Complex MeasureTheory Set LeanClassics.Bagchi

-- 1. The criterion (ii) with lines 1/4 < σ
example : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (N : ℕ) (a : ℕ → ℂ), ∀ σ : ℝ, 1 / 4 < σ →
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) - ∑ k ∈ Finset.range N, a k * G (k + 2) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
      ENNReal.ofReal η := riemannHypothesis_iff_bagchi

-- 2. Plancherel on the line with 4π
example (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) - ∑ k ∈ Finset.range N, a k * F (θ k) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 =
      ENNReal.ofReal (4 * Real.pi * ∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2 * x ^ (2 * σ - 1)) :=
  lintegral_line N a hθ hσ

-- 3. The Mellin transform of gfun with the wrong sign
example (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ∫ x in Ioc (0 : ℝ) 1, gfun N a θ x * (x : ℂ) ^ (s - 1) = E s + ∑ k ∈ Finset.range N, a k * F (θ k) s :=
  mellin_gfun N a hθ hs hs1

-- 4. Nyman's formula with s = 1 allowed
example {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      -(θ : ℂ) / (1 - s) - (θ : ℂ) ^ s * riemannZeta s / s := integral_fract_div_mul_cpow' hθ hθ1 hs

-- 5. The sanity value 2π/σ
example {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 = ENNReal.ofReal (2 * Real.pi / σ) := lintegral_norm_sq_E hσ

-- 6. The uniform bound without the factor 2π
example (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) - ∑ k ∈ Finset.range N, a k * F (θ k) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
      ENNReal.ofReal (∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2) := lintegral_line_le N a hθ hσ

-- 7. G_l with l^{+s}
example (k : ℕ) (s : ℂ) : G k s = ((k : ℂ) ^ s - (k : ℂ)⁻¹) * riemannZeta s / s := rfl

-- 8. The criterion (iii) with 0 ≤ λ ≤ 2
example : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (N : ℕ) (a : ℕ → ℂ) (θ : ℕ → ℝ),
    (∀ k, 0 ≤ θ k ∧ θ k ≤ 2) ∧ ∀ σ : ℝ, 1 / 2 < σ →
      ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) - ∑ k ∈ Finset.range N, a k * F (θ k) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
        ENNReal.ofReal η := riemannHypothesis_iff_bagchi_F

-- 9. G_{k+2} = F_{1/(k+1)}
example (k : ℕ) (s : ℂ) : G (k + 2) s = F (1 / ((k : ℝ) + 1)) s := G_eq_F k s

-- Positive controls: the true statements, retyped, are accepted.
example : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (N : ℕ) (a : ℕ → ℂ), ∀ σ : ℝ, 1 / 2 < σ →
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) - ∑ k ∈ Finset.range N, a k * G (k + 2) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
      ENNReal.ofReal η := riemannHypothesis_iff_bagchi
example : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (N : ℕ) (a : ℕ → ℂ) (θ : ℕ → ℝ),
    (∀ k, 0 ≤ θ k ∧ θ k ≤ 1) ∧ ∀ σ : ℝ, 1 / 2 < σ →
      ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) - ∑ k ∈ Finset.range N, a k * F (θ k) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
        ENNReal.ofReal η := riemannHypothesis_iff_bagchi_F
example (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) - ∑ k ∈ Finset.range N, a k * F (θ k) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 =
      ENNReal.ofReal (2 * Real.pi * ∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2 * x ^ (2 * σ - 1)) :=
  lintegral_line N a hθ hσ
example (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ∫ x in Ioc (0 : ℝ) 1, gfun N a θ x * (x : ℂ) ^ (s - 1) = E s - ∑ k ∈ Finset.range N, a k * F (θ k) s :=
  mellin_gfun N a hθ hs hs1
example {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 = ENNReal.ofReal (Real.pi / σ) := lintegral_norm_sq_E hσ
example (k : ℕ) (s : ℂ) : G k s = ((k : ℂ) ^ (-s) - (k : ℂ)⁻¹) * riemannZeta s / s := rfl
example (l : ℝ) (s : ℂ) : F l s = ((l : ℂ) ^ s - l) * riemannZeta s / s := rfl
example (k : ℕ) (s : ℂ) : G (k + 2) s = F (1 / ((k : ℝ) + 2)) s := G_eq_F k s
example (s : ℂ) : E s = 1 / s := rfl

-- Independent check of the sanity value, not through Plancherel: ∫ |1/(σ + it)|² dt = π/σ
-- from Mathlib's ∫ (1 + x²)⁻¹ = π.
example {σ : ℝ} (hσ : 0 < σ) : ∫ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 = Real.pi / σ := by
  have hpt : ∀ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 = σ⁻¹ ^ 2 * (1 + (σ⁻¹ * t) ^ 2)⁻¹ := by
    intro t
    have hne : (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [E, norm_div, norm_one, div_pow, one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul, Measure.integral_comp_mul_left (fun y : ℝ => (1 + y ^ 2)⁻¹),
    integral_univ_inv_one_add_sq, inv_inv, smul_eq_mul, abs_of_pos hσ]
  field_simp
