/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BSYShift.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Under RH, the Jensen identity holds with equality on the shifted line Re s = 1/2 + δ, δ > 0
(Balazard–Saias–Yor criterion, step RH ⇒ I = 0).

For g_δ(z) = (s + δ − 1)ζ(s + δ), s = 1/(1 − z): under RH g_δ has no zero on the closed disc minus {1},
so circleAverage (log‖g_δ‖) 0 r = log‖g_δ(0)‖ for r < 1 (mean value property), and the polynomial
bounds above and below (`norm_riemannZeta₁_le`, `exists_log_norm_R_ge`) give an integrable majorant
of |log‖g_δ(rw)‖| on the unit circle, so dominated convergence (r → 1) gives
  circleAverage (log‖g_δ‖) 0 1 = log‖(s − 1)ζ(s)‖ at s = 1 + δ,
and, on the line,
  ∫ log‖(s − 1)ζ(s)‖ at s = 1/2 + δ + it, divided by (1/4 + t²), dt = 2π log‖δ ζ(1 + δ)‖.
-/
import LeanClassics.BSYLower

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.BSY

/-- g_δ(z) = R(1/(1 − z) + δ), R = `riemannZeta₁`. -/
def gδ (δ : ℝ) (z : ℂ) : ℂ := riemannZeta₁ (toS z + δ)

lemma gδ_zero (δ : ℝ) : gδ δ 0 = riemannZeta₁ (1 + δ) := by simp [gδ, toS_zero]

lemma differentiableAt_gδ (δ : ℝ) {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ (gδ δ) z := by
  have h : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold gδ toS
  exact differentiable_riemannZeta₁.differentiableAt.comp z
    (((differentiableAt_const _).sub differentiableAt_id |>.inv h).add_const _)

lemma measurable_gδ (δ : ℝ) : Measurable (gδ δ) :=
  differentiable_riemannZeta₁.continuous.measurable.comp
    (((measurable_const.sub measurable_id).inv).add_const _)

/-- The majorant D(w) = C₀ − (2 + K) log‖w − 1‖. -/
lemma abs_log_norm_gδ_le (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ C₀ A : ℝ, ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      |Real.log ‖gδ δ ((r : ℂ) * w)‖| ≤ C₀ - A * Real.log ‖w - 1‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_log_norm_R_ge hRH hδ hδ1
  refine ⟨Real.log 144 + K + K * Real.log 8 + (2 + K) * Real.log 2, 2 + K, ?_⟩
  intro w hw hw1 r hr0 hr1
  set z : ℂ := (r : ℂ) * w with hzdef
  have hzn : ‖z‖ = r := by rw [hzdef, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr0]
  have hz1 : z ≠ 1 := by
    intro h
    rcases lt_or_eq_of_le hr1 with hlt | heq
    · have := congrArg norm h; rw [hzn, norm_one] at this; linarith
    · apply hw1; rw [hzdef, heq] at h; simpa using h
  set x : ℝ := ‖1 - w‖ with hx
  have hx0 : 0 < x := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
  have hx2 : x ≤ 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hw]; norm_num
  have hxw : Real.log ‖w - 1‖ = Real.log x := by rw [hx, norm_sub_rev]
  have hlx : Real.log x ≤ Real.log 2 := Real.log_le_log hx0 hx2
  have hd : x ≤ 2 * ‖1 - z‖ := norm_one_sub_le hw hr0.le hr1
  have hd0 : 0 < ‖1 - z‖ := by linarith
  have hS : ‖toS z‖ ≤ 2 / x := by
    rw [toS, norm_inv, inv_eq_one_div, div_le_div_iff₀ hd0 hx0]; linarith
  set s' : ℂ := toS z + δ with hs'
  have hs'n : ‖s'‖ ≤ 1 + 2 / x := by
    calc ‖s'‖ ≤ ‖toS z‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 / x + 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]; linarith
      _ = 1 + 2 / x := by ring
  have hre : 1 / 2 + δ ≤ s'.re := by
    have := half_le_re_toS (by rw [hzn]; exact hr1) hz1
    simp [hs']; linarith
  have h2x : 2 ≤ 4 / x := by rw [le_div_iff₀ hx0]; linarith
  -- upper bound
  have hup : Real.log ‖gδ δ z‖ ≤ Real.log 144 - 2 * Real.log x := by
    have hB := norm_riemannZeta₁_le (s := s') (by linarith)
    have hB' : ‖gδ δ z‖ ≤ 144 / x ^ 2 := by
      refine hB.trans ?_
      have : 1 + ‖s'‖ ≤ 6 / x := by
        have : 2 + 2 / x ≤ 6 / x := by
          have : 6 / x = 4 / x + 2 / x := by ring
          linarith
        linarith
      calc 4 * (1 + ‖s'‖) ^ 2 ≤ 4 * (6 / x) ^ 2 := by gcongr
        _ = 144 / x ^ 2 := by ring
    have hM : Real.log (144 / x ^ 2) = Real.log 144 - 2 * Real.log x := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rcases eq_or_ne (gδ δ z) 0 with h0 | h0
    · rw [h0, norm_zero, Real.log_zero, ← hM]
      apply Real.log_nonneg; rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [← hM]; exact Real.log_le_log (norm_pos_iff.mpr h0) hB'
  -- lower bound
  have hlow : -K - K * (Real.log 8 - Real.log x) ≤ Real.log ‖gδ δ z‖ := by
    have h := hK s' hre
    have h8 : 2 + ‖s'‖ ≤ 8 / x := by
      have : 3 + 2 / x ≤ 8 / x := by
        have : 8 / x = 6 / x + 2 / x := by ring
        have : 3 ≤ 6 / x := by rw [le_div_iff₀ hx0]; linarith
        linarith
      linarith
    have hl8 : Real.log (2 + ‖s'‖) ≤ Real.log 8 - Real.log x := by
      rw [← Real.log_div (by norm_num) hx0.ne']
      exact Real.log_le_log (by positivity) h8
    have := mul_le_mul_of_nonneg_left hl8 hK0
    exact le_trans (by linarith) h
  have hl8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hl2 : 0 ≤ Real.log 2 - Real.log x := by linarith
  have p1 := mul_nonneg hK0 hl8
  have p2 := mul_nonneg hK0 hl2
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have p3 := mul_nonneg hK0 hl2'
  have hl144 : 0 ≤ Real.log 144 := Real.log_nonneg (by norm_num)
  rw [hxw, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- **Under RH, exact Jensen identity on the shifted line**, circle form. -/
theorem circleAverage_log_norm_gδ (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    CircleIntegrable (fun w => Real.log ‖gδ δ w‖) 0 1 ∧
      circleAverage (fun w => Real.log ‖gδ δ w‖) 0 1 = Real.log ‖riemannZeta₁ (1 + δ)‖ := by
  obtain ⟨C₀, A, hD⟩ := abs_log_norm_gδ_le hRH hδ hδ1
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hμ
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hae : ∀ᵐ θ ∂μ, circleMap 0 1 θ ≠ 1 := ae_restrict_of_ae ae_circleMap_ne_one
  set D : ℝ → ℝ := fun θ => C₀ - A * Real.log ‖circleMap 0 1 θ - 1‖ with hDdef
  have hDint : Integrable D μ := by
    have : CircleIntegrable (fun w => C₀ - A * Real.log ‖w - 1‖) 0 1 :=
      (circleIntegrable_const _ _ _).sub
        ((circleIntegrable_log_norm_sub_const (a := (1 : ℂ)) (c := 0) 1).const_mul A)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp this
  set f : ℕ → ℝ → ℝ := fun n θ => Real.log ‖gδ δ (circleMap 0 (rn n) θ)‖ with hf
  set f₁ : ℝ → ℝ := fun θ => Real.log ‖gδ δ (circleMap 0 1 θ)‖ with hf₁
  have hmeas : ∀ R : ℝ, Measurable (fun θ => Real.log ‖gδ δ (circleMap 0 R θ)‖) := fun R =>
    Real.measurable_log.comp (measurable_norm.comp
      ((measurable_gδ δ).comp (continuous_circleMap 0 R).measurable))
  have hbound : ∀ n, ∀ᵐ θ ∂μ, ‖f n θ‖ ≤ D θ := by
    intro n
    filter_upwards [hae] with θ hθ
    simp only [hf, hDdef, Real.norm_eq_abs]
    rw [circleMap_scale]
    exact hD _ (norm_circleMap_one θ) hθ _ (rn_pos n) (rn_lt_one n).le
  have hbound₁ : ∀ᵐ θ ∂μ, ‖f₁ θ‖ ≤ D θ := by
    filter_upwards [hae] with θ hθ
    have := hD _ (norm_circleMap_one θ) hθ 1 one_pos le_rfl
    simpa [hf₁, hDdef] using this
  have hint₁ : Integrable f₁ μ :=
    hDint.mono' (hmeas 1).aestronglyMeasurable hbound₁
  have hlim : ∀ᵐ θ ∂μ, Tendsto (fun n => f n θ) atTop (𝓝 (f₁ θ)) := by
    filter_upwards [hae] with θ hθ
    set w := circleMap 0 1 θ
    have hz : Tendsto (fun n => (rn n : ℂ) * w) atTop (𝓝 w) := by
      have := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_rn).mul_const w
      simpa using this
    have hw : ‖w‖ = 1 := norm_circleMap_one θ
    have hne : gδ δ w ≠ 0 := by
      apply R_ne_zero_of_RH hRH
      have := half_le_re_toS (le_of_eq hw) hθ
      simp; linarith
    have hc := (differentiableAt_gδ δ hθ).continuousAt
    have e : ∀ n, f n θ = Real.log ‖gδ δ ((rn n : ℂ) * w)‖ := fun n => by
      simp only [hf]; rw [circleMap_scale]
    simp only [e]
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)).tendsto.comp
      ((continuous_norm.tendsto _).comp (hc.tendsto.comp hz))
  have hDCT := tendsto_integral_of_dominated_convergence D
    (fun n => (hmeas (rn n)).aestronglyMeasurable) hDint hbound hlim
  have havg : ∀ R : ℝ, circleAverage (fun w => Real.log ‖gδ δ w‖) 0 R
      = (2 * π)⁻¹ * ∫ θ, Real.log ‖gδ δ (circleMap 0 R θ)‖ ∂μ := by
    intro R
    rw [circleAverage_def, intervalIntegral.integral_of_le h2π, smul_eq_mul]
  -- Jensen (mean value) at each radius r_n
  have hJ : ∀ n, (2 * π)⁻¹ * ∫ θ, f n θ ∂μ = Real.log ‖riemannZeta₁ (1 + δ)‖ := by
    intro n
    rw [← gδ_zero, ← havg]
    have hr0 := rn_pos n
    have hr1 := rn_lt_one n
    have hA : AnalyticOnNhd ℂ (gδ δ) (closedBall 0 |rn n|) := by
      have hd : DifferentiableOn ℂ (gδ δ) (ball 0 1) := fun z hz =>
        (differentiableAt_gδ δ (by rintro rfl; simp at hz)).differentiableWithinAt
      intro z hz
      apply hd.analyticAt (isOpen_ball.mem_nhds _)
      rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hz
      rw [mem_ball, dist_zero_right]; linarith
    have hnz : ∀ u ∈ closedBall (0 : ℂ) |rn n|, gδ δ u ≠ 0 := by
      intro u hu
      rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hu
      apply R_ne_zero_of_RH hRH
      have := half_lt_re_toS (lt_of_le_of_lt hu hr1)
      simp; linarith
    exact hA.circleAverage_log_norm_of_ne_zero hnz
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mpr hint₁, ?_⟩
  rw [havg]
  have hconst : Tendsto (fun n => (2 * π)⁻¹ * ∫ θ, f n θ ∂μ) atTop
      (𝓝 ((2 * π)⁻¹ * ∫ θ, f₁ θ ∂μ)) := hDCT.const_mul _
  simp only [hJ] at hconst
  exact tendsto_nhds_unique hconst tendsto_const_nhds

/-- **Under RH, exact Jensen identity on the shifted line**, line form:
∫ log‖(s − 1)ζ(s)‖ / (1/4 + t²) dt over s = 1/2 + δ + it equals 2π log‖δ ζ(1 + δ)‖. -/
theorem line_integral_shift (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    Integrable (fun t : ℝ => Real.log ‖riemannZeta₁ (1 / 2 + (t : ℂ) * I + δ)‖ / (1 / 4 + t ^ 2)) ∧
      ∫ t : ℝ, Real.log ‖riemannZeta₁ (1 / 2 + (t : ℂ) * I + δ)‖ / (1 / 4 + t ^ 2)
        = 2 * π * Real.log ‖riemannZeta₁ (1 + δ)‖ := by
  obtain ⟨hci, havg⟩ := circleAverage_log_norm_gδ hRH hδ hδ1
  exact ⟨(integrable_line_iff (fun s => Real.log ‖riemannZeta₁ (s + δ)‖)).mpr hci,
    by rw [line_integral_eq (fun s => Real.log ‖riemannZeta₁ (s + δ)‖)]; exact congrArg _ havg⟩

end LeanClassics.BSY
