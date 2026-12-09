import LeanClassics.UnifyMaster
-- Control for RectCauchy/CauchyTransform/PrimeLaplace/PrimeTransform/PrimeDensity/UnimodRound/HoloLog/BagchiConverse:
-- every example before "Positive controls" MUST fail (lines pinned in controls/plant_bagchi_converse.sh); the
-- positive controls after it MUST NOT.
open scoped Interval
open Complex Set LeanClassics.SBMGen LeanClassics.BagchiRecurrence LeanClassics.BagchiSupport LeanClassics.PrimeDensity LeanClassics.UnimodRound LeanClassics.HoloLog LeanClassics.BagchiConverse
-- 1. the converse at b = 1/4 (b ≥ 1/2 is needed)
example (h : ZeroFreeRight (1 / 4)) : EulerDense (1 / 4) := eulerDense_of_zeroFreeRight (by norm_num) h
-- 2. Bagchi's iff at b = 1/4 in place of 1/2
example : StronglyRecurrent (1 / 4) ↔ RiemannHypothesis := stronglyRecurrent_half_iff_RH
-- 3. the density theorem with the rectangle reaching Re s = 1
example {M : ℕ} (hM : 3 ≤ M) {β C : ℝ} (hβ : β < 3 / 4) (hC : 0 ≤ C) (hθ : ∀ x : ℝ, (M : ℝ) ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ β) {z w : ℂ} (hzw : z.re < 3 / 4 ∧ 1 < w.re ∧ z.im < -1 ∧ 1 < w.im) {U : Set ℂ} (hU : IsOpen U) (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) : True := by obtain ⟨-, -, -, -⟩ := dense_prime_sums hM hβ (by norm_num : (3 / 4 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 1) hC hθ hzw hU hrect hh one_pos; trivial
-- 4. every point of the disc of radius 2 is a midpoint of two unimodular numbers (false: c = 2)
example {c : ℂ} (hc : ‖c‖ ≤ 2) : ∃ d : ℂ, ‖c + d‖ = 1 ∧ ‖c - d‖ = 1 := exists_unimod_pair hc
-- 5. the pairing bound without the factor 2
example {Θ A : ℕ → ℂ} (hΘ : ∀ n, ‖Θ n‖ = 1) (hA : ∀ n, ‖A n‖ ≤ 1) (hpair : ∀ i, Θ (2 * i) - A (2 * i) = -(Θ (2 * i + 1) - A (2 * i + 1))) (f : ℕ → ℂ) (G : ℕ → ℝ) (hG : ∀ n, ‖f (n + 1) - f n‖ ≤ G n - G (n + 1)) {a b : ℕ} (hab : a ≤ b) : ‖∑ n ∈ Finset.Ico (2 * a) (2 * b), (Θ n - A n) * f n‖ ≤ G (2 * a) - G (2 * b) := norm_round_le hΘ hA hpair f G hG hab
-- 6. the cpow difference bound on the line Re s = 0
example {s : ℂ} (hs : s.re = 0) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : ‖(y : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ / s.re * (x ^ (-s.re) - y ^ (-s.re)) := norm_cpow_sub_le (by rw [hs]) hx hxy
-- 7. a holomorphic log of the identity on the punctured plane (not convex)
example : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {s | s ≠ 0} ∧ ∀ s ∈ {s : ℂ | s ≠ 0}, exp (f s) = s := exists_holo_log isOpen_ne convex_univ differentiableOn_id fun s hs => hs
-- 8. a thirty-first row of the master statement
example (b : ℝ) : True := by have := (LeanClassics.UnifyMaster.master_tfae_full b).out 1 31; trivial

-- Positive controls: the true statements, retyped
example (h : ZeroFreeRight (1 / 2)) : EulerDense (1 / 2) := eulerDense_of_zeroFreeRight le_rfl h
example : StronglyRecurrent (1 / 2) ↔ RiemannHypothesis := stronglyRecurrent_half_iff_RH
example {M : ℕ} (hM : 3 ≤ M) {β C : ℝ} (hβ : β < 3 / 4) (hC : 0 ≤ C)
    (hθ : ∀ x : ℝ, (M : ℝ) ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ β) {z w : ℂ}
    (hzw : z.re < 3 / 4 ∧ 7 / 8 < w.re ∧ z.im < -1 ∧ 1 < w.im) {U : Set ℂ} (hU : IsOpen U)
    (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) : True := by
  obtain ⟨-, -, -, -⟩ := dense_prime_sums hM hβ (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8) (by norm_num : (7 / 8 : ℝ) < 1)
    hC hθ hzw hU hrect hh one_pos
  trivial
example {c : ℂ} (hc : ‖c‖ ≤ 1) : ∃ d : ℂ, ‖c + d‖ = 1 ∧ ‖c - d‖ = 1 := exists_unimod_pair hc
example {Θ A : ℕ → ℂ} (hΘ : ∀ n, ‖Θ n‖ = 1) (hA : ∀ n, ‖A n‖ ≤ 1)
    (hpair : ∀ i, Θ (2 * i) - A (2 * i) = -(Θ (2 * i + 1) - A (2 * i + 1))) (f : ℕ → ℂ) (G : ℕ → ℝ)
    (hG : ∀ n, ‖f (n + 1) - f n‖ ≤ G n - G (n + 1)) {a b : ℕ} (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Ico (2 * a) (2 * b), (Θ n - A n) * f n‖ ≤ 2 * (G (2 * a) - G (2 * b)) :=
  norm_round_le hΘ hA hpair f G hG hab
example {s : ℂ} (hs : s.re = 1) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ‖(y : ℂ) ^ (-s) - (x : ℂ) ^ (-s)‖ ≤ ‖s‖ / s.re * (x ^ (-s.re) - y ^ (-s.re)) :=
  norm_cpow_sub_le (by rw [hs]; norm_num) hx hxy
example : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {s | 0 < s.re} ∧ ∀ s ∈ {s : ℂ | 0 < s.re}, exp (f s) = s :=
  exists_holo_log (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0) differentiableOn_id
    fun s hs h => by simp [h] at hs
example (b : ℝ) : (1 / 2 ≤ b ∧ StronglyRecurrent b) ↔ (1 / 2 ≤ b ∧ EulerDense b) :=
  (LeanClassics.UnifyMaster.master_tfae_full b).out 29 30
