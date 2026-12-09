import LeanClassics.XiDifference
-- Control for XiDifference: every example before "Positive controls" MUST fail (lines are pinned in
-- controls/plant_xi_difference.sh); the positive controls after it MUST NOT. Each is a near miss.
open Complex ComplexConjugate LeanClassics.Lagarias LeanClassics.XiDifference

-- 1. the closed half-plane Re s ≥ 1/2 (false: equality on the line)
example : RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ s : ℂ, 1 / 2 ≤ s.re → ‖ξ (s - h)‖ < ‖ξ (s + h)‖ := riemannHypothesis_iff_norm_xi_sub_lt
-- 2. h ≥ 0 (false at h = 0)
example : RiemannHypothesis ↔ ∀ h : ℝ, 0 ≤ h → ∀ s : ℂ, 1 / 2 < s.re → ‖ξ (s - h)‖ < ‖ξ (s + h)‖ := riemannHypothesis_iff_norm_xi_sub_lt
-- 3. the inequality reversed
example : RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ s : ℂ, 1 / 2 < s.re → ‖ξ (s + h)‖ < ‖ξ (s - h)‖ := riemannHypothesis_iff_norm_xi_sub_lt
-- 4. any c, not only unimodular ones
example : RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ c : ℂ, ∀ s : ℂ, ξ (s + h) = c * ξ (s - h) → s.re = 1 / 2 := riemannHypothesis_iff_differenced_zeros
-- 5. Hermite–Biehler without the outer conjugation
example : RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ z : ℂ, 0 < z.im → ‖E h (conj z)‖ < ‖E h z‖ := riemannHypothesis_iff_hermiteBiehler
-- 6. a single h in the converse
example (H : ∃ h : ℝ, 0 < h ∧ ∀ s : ℂ, 1 / 2 < s.re → ‖ξ (s - h)‖ < ‖ξ (s + h)‖) : RiemannHypothesis := rh_of_norm_xi_sub_lt H
-- 7. the strict inequality on the critical line
example {s : ℂ} (hs : s.re = 1 / 2) (h : ℝ) : ‖ξ (s - h)‖ < ‖ξ (s + h)‖ := norm_xi_sub_eq_norm_xi_add_of_re_eq_half hs h
-- 8. A_h's sign with B_h's theorem
example (hRH : RiemannHypothesis) {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : ξ (s + h) + ξ (s - h) = 0) : s.re = 1 / 2 := re_eq_half_of_B_eq_zero hRH hh hs

-- Positive controls: the true statements, retyped
example : RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ s : ℂ, 1 / 2 < s.re →
    ‖(s - h) * (s - h - 1) / 2 * completedRiemannZeta₀ (s - h) + 1 / 2‖ <
      ‖(s + h) * (s + h - 1) / 2 * completedRiemannZeta₀ (s + h) + 1 / 2‖ :=
  riemannHypothesis_iff_norm_xi_sub_lt
example : RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ c : ℂ, ‖c‖ = 1 → ∀ s : ℂ, ξ (s + h) = c * ξ (s - h) → s.re = 1 / 2 :=
  riemannHypothesis_iff_differenced_zeros
example : RiemannHypothesis ↔ ∀ h : ℝ, 0 < h → ∀ z : ℂ, 0 < z.im →
    ‖conj (ξ (1 / 2 + h - I * conj z))‖ < ‖ξ (1 / 2 + h - I * z)‖ :=
  riemannHypothesis_iff_hermiteBiehler
example (H : ∀ ε : ℝ, 0 < ε → ∃ h : ℝ, 0 < h ∧ h < ε ∧
    ∀ c : ℂ, ‖c‖ = 1 → ∀ s : ℂ, ξ (s + h) = c * ξ (s - h) → s.re = 1 / 2) : RiemannHypothesis :=
  rh_of_differenced_zeros H
example {s : ℂ} (hs : s.re = 1 / 2) (h : ℝ) : ‖ξ (s - h)‖ = ‖ξ (s + h)‖ := norm_xi_sub_eq_norm_xi_add_of_re_eq_half hs h
