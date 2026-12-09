import LeanClassics.Amoroso
-- Control for AmorosoBasic/AmorosoFourier/AmorosoUpper/AmorosoLower/Amoroso: every example before "Positive
-- controls" MUST fail (lines are pinned in controls/plant_amoroso.sh); the positive controls after it MUST NOT.
-- Each is a near miss.
open Real Filter Asymptotics LeanClassics.Amoroso

-- 1. the exponent 1/2 itself (ε = 0)
example : RiemannHypothesis ↔ (fun N : ℕ => height (F N)) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2) :=
  riemannHypothesis_iff_amoroso
-- 2. the constant 2 instead of 4 in |M(N)| ≤ 4 h̃(F_N)
example (N : ℕ) : |M N| ≤ 2 * height (F N) := abs_M_le_four_mul_height N
-- 3. log instead of log⁺ in the height
example (N : ℕ) : |M N| ≤ 4 * ((2 * π)⁻¹ * ∫ θ in (-π)..π,
    Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖) := abs_M_le_four_mul_height N
-- 4. the cosine coefficient with the sign flipped
example (N : ℕ) : (∫ θ in (0 : ℝ)..2 * π,
    Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖ * Real.cos θ) = M N * π := (integrals_circle N).2
-- 5. the height bound at the boundary exponent a = 1/2
example {C a : ℝ} (hC : 0 ≤ C) (ha : 1 / 2 ≤ a) (ha1 : a ≤ 1) (hM : ∀ n : ℕ, |M n| ≤ C * (n : ℝ) ^ a) :
    ∃ B : ℝ, ∀ N : ℕ, 1 ≤ N → height (F N) ≤ B * (N : ℝ) ^ a := height_F_le hC ha ha1 hM
-- 6. the Möbius identity with M(N) in place of M(⌊N/d⌋)
example {z : ℂ} (hz : ‖z‖ ≠ 1) (N : ℕ) : Real.log ‖(F N).eval z‖ =
    ∑ d ∈ Finset.Icc 1 N, M N * Real.log ‖z ^ d - 1‖ := log_norm_eval_F hz N
-- 7. the Möbius identity on the unit circle
example {z : ℂ} (hz : ‖z‖ = 1) (N : ℕ) : Real.log ‖(F N).eval z‖ =
    ∑ d ∈ Finset.Icc 1 N, M (N / d) * Real.log ‖z ^ d - 1‖ := log_norm_eval_F hz N
-- 8. the outward comparison for R < 1
example (N : ℕ) {w : ℂ} (hw : ‖w‖ = 1) {R : ℝ} (hR : 0 < R) :
    ‖(F N).eval w‖ ≤ ‖(F N).eval ((R : ℂ) * w)‖ := norm_eval_F_le_of_one_le N hw hR

-- Positive controls: the true statements, retyped
example : RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
    (fun N : ℕ => (2 * π)⁻¹ * ∫ θ in (-π)..π,
      Real.posLog ‖(∏ n ∈ Finset.Icc 1 N, Polynomial.cyclotomic n ℂ).eval (Complex.exp (θ * Complex.I))‖)
      =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  riemannHypothesis_iff_amoroso
example (N : ℕ) : |∑ k ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius k : ℝ)| ≤ 4 * height (F N) :=
  abs_M_le_four_mul_height N
