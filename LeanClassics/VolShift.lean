/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolShift.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Volchkov's criterion, step 1: the shifted Jensen identity of `BSYShift` with a complex shift w, Re w > 0.
Under RH, for g_w(z) = R(1/(1 − z) + w), R = `riemannZeta₁`:
  ∫ log‖R(1/2 + it + w)‖ / (1/4 + t²) dt = 2π log‖R(1 + w)‖.
Same proof as `BSYShift` (mean value at r < 1, dominated convergence r → 1); the constants now depend on ‖w‖.
-/
import LeanClassics.BSYShift

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.Volchkov

open LeanClassics.BSY

/-- g_w(z) = R(1/(1 − z) + w). -/
def gw (w : ℂ) (z : ℂ) : ℂ := riemannZeta₁ (toS z + w)

lemma gw_zero (w : ℂ) : gw w 0 = riemannZeta₁ (1 + w) := by simp [gw, toS_zero]

lemma differentiableAt_gw (w : ℂ) {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ (gw w) z := by
  have h : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold gw toS
  exact differentiable_riemannZeta₁.differentiableAt.comp z
    (((differentiableAt_const _).sub differentiableAt_id |>.inv h).add_const _)

lemma measurable_gw (w : ℂ) : Measurable (gw w) :=
  differentiable_riemannZeta₁.continuous.measurable.comp
    (((measurable_const.sub measurable_id).inv).add_const _)

/-- The majorant D(w) = C₀ − (2 + K) log‖w − 1‖, for a complex shift v with Re v > 0. -/
lemma abs_log_norm_gw_le (hRH : RiemannHypothesis) {v : ℂ} (hv : 0 < v.re) :
    ∃ C₀ A : ℝ, ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      |Real.log ‖gw v ((r : ℂ) * w)‖| ≤ C₀ - A * Real.log ‖w - 1‖ := by
  set δ : ℝ := min v.re (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min hv (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδv : δ ≤ v.re := min_le_left _ _
  obtain ⟨K, hK0, hK⟩ := exists_log_norm_R_ge hRH hδ hδ1
  set m : ℝ := 1 + ‖v‖ with hm
  have hm1 : 1 ≤ m := by have := norm_nonneg v; linarith
  set P : ℝ := 4 * (2 + 2 * m) ^ 2 with hP
  have hP1 : 1 ≤ P := by rw [hP]; nlinarith
  refine ⟨Real.log P + K + K * Real.log (4 + 2 * m) + (2 + K) * Real.log 2, 2 + K, ?_⟩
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
  have h1x : 1 ≤ 2 / x := by rw [le_div_iff₀ hx0]; linarith
  set s' : ℂ := toS z + v with hs'
  have hvx : ‖v‖ ≤ ‖v‖ * (2 / x) := le_mul_of_one_le_right (norm_nonneg _) h1x
  have hs'n : ‖s'‖ ≤ 2 / x + ‖v‖ * (2 / x) := by
    calc ‖s'‖ ≤ ‖toS z‖ + ‖v‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hre : 1 / 2 + δ ≤ s'.re := by
    have := half_le_re_toS (by rw [hzn]; exact hr1) hz1
    simp [hs']; linarith
  -- upper bound
  have hup : Real.log ‖gw v z‖ ≤ Real.log P - 2 * Real.log x := by
    have hB := norm_riemannZeta₁_le (s := s') (by linarith)
    have hB' : ‖gw v z‖ ≤ P / x ^ 2 := by
      refine hB.trans ?_
      have : 1 + ‖s'‖ ≤ (2 + 2 * m) / x := by
        have e : (2 + 2 * m) / x = 2 / x + 2 / x + ‖v‖ * (2 / x) := by rw [hm]; ring
        rw [e]; linarith
      calc 4 * (1 + ‖s'‖) ^ 2 ≤ 4 * ((2 + 2 * m) / x) ^ 2 := by
            gcongr
        _ = P / x ^ 2 := by rw [hP]; ring
    have hM : Real.log (P / x ^ 2) = Real.log P - 2 * Real.log x := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rcases eq_or_ne (gw v z) 0 with h0 | h0
    · rw [h0, norm_zero, Real.log_zero, ← hM]
      apply Real.log_nonneg; rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [← hM]; exact Real.log_le_log (norm_pos_iff.mpr h0) hB'
  -- lower bound
  have hlow : -K - K * (Real.log (4 + 2 * m) - Real.log x) ≤ Real.log ‖gw v z‖ := by
    have h := hK s' hre
    have h8 : 2 + ‖s'‖ ≤ (4 + 2 * m) / x := by
      have e : (4 + 2 * m) / x = 2 * (2 / x) + 2 / x + ‖v‖ * (2 / x) := by rw [hm]; ring
      rw [e]; linarith
    have hl8 : Real.log (2 + ‖s'‖) ≤ Real.log (4 + 2 * m) - Real.log x := by
      rw [← Real.log_div (by positivity) hx0.ne']
      exact Real.log_le_log (by positivity) h8
    have := mul_le_mul_of_nonneg_left hl8 hK0
    exact le_trans (by linarith) h
  have hl8 : 0 ≤ Real.log (4 + 2 * m) := Real.log_nonneg (by linarith)
  have hl2 : 0 ≤ Real.log 2 - Real.log x := by linarith
  have p1 := mul_nonneg hK0 hl8
  have p2 := mul_nonneg hK0 hl2
  have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have p3 := mul_nonneg hK0 hl2'
  have hlP : 0 ≤ Real.log P := Real.log_nonneg hP1
  rw [hxw, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- **Under RH, exact Jensen identity on the shifted line**, circle form. -/
theorem circleAverage_log_norm_gw (hRH : RiemannHypothesis) {v : ℂ} (hv : 0 < v.re) :
    CircleIntegrable (fun w => Real.log ‖gw v w‖) 0 1 ∧
      circleAverage (fun w => Real.log ‖gw v w‖) 0 1 = Real.log ‖riemannZeta₁ (1 + v)‖ := by
  obtain ⟨C₀, A, hD⟩ := abs_log_norm_gw_le hRH hv
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hμ
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hae : ∀ᵐ θ ∂μ, circleMap 0 1 θ ≠ 1 := ae_restrict_of_ae ae_circleMap_ne_one
  set D : ℝ → ℝ := fun θ => C₀ - A * Real.log ‖circleMap 0 1 θ - 1‖ with hDdef
  have hDint : Integrable D μ := by
    have : CircleIntegrable (fun w => C₀ - A * Real.log ‖w - 1‖) 0 1 :=
      (circleIntegrable_const _ _ _).sub
        ((circleIntegrable_log_norm_sub_const (a := (1 : ℂ)) (c := 0) 1).const_mul A)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp this
  set f : ℕ → ℝ → ℝ := fun n θ => Real.log ‖gw v (circleMap 0 (rn n) θ)‖ with hf
  set f₁ : ℝ → ℝ := fun θ => Real.log ‖gw v (circleMap 0 1 θ)‖ with hf₁
  have hmeas : ∀ R : ℝ, Measurable (fun θ => Real.log ‖gw v (circleMap 0 R θ)‖) := fun R =>
    Real.measurable_log.comp (measurable_norm.comp
      ((measurable_gw v).comp (continuous_circleMap 0 R).measurable))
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
    have hne : gw v w ≠ 0 := by
      apply R_ne_zero_of_RH hRH
      have := half_le_re_toS (le_of_eq hw) hθ
      simp; linarith
    have hc := (differentiableAt_gw v hθ).continuousAt
    have e : ∀ n, f n θ = Real.log ‖gw v ((rn n : ℂ) * w)‖ := fun n => by
      simp only [hf]; rw [circleMap_scale]
    simp only [e]
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)).tendsto.comp
      ((continuous_norm.tendsto _).comp (hc.tendsto.comp hz))
  have hDCT := tendsto_integral_of_dominated_convergence D
    (fun n => (hmeas (rn n)).aestronglyMeasurable) hDint hbound hlim
  have havg : ∀ R : ℝ, circleAverage (fun w => Real.log ‖gw v w‖) 0 R
      = (2 * π)⁻¹ * ∫ θ, Real.log ‖gw v (circleMap 0 R θ)‖ ∂μ := by
    intro R
    rw [circleAverage_def, intervalIntegral.integral_of_le h2π, smul_eq_mul]
  -- Jensen (mean value) at each radius r_n
  have hJ : ∀ n, (2 * π)⁻¹ * ∫ θ, f n θ ∂μ = Real.log ‖riemannZeta₁ (1 + v)‖ := by
    intro n
    rw [← gw_zero, ← havg]
    have hr0 := rn_pos n
    have hr1 := rn_lt_one n
    have hA : AnalyticOnNhd ℂ (gw v) (closedBall 0 |rn n|) := by
      have hd : DifferentiableOn ℂ (gw v) (ball 0 1) := fun z hz =>
        (differentiableAt_gw v (by rintro rfl; simp at hz)).differentiableWithinAt
      intro z hz
      apply hd.analyticAt (isOpen_ball.mem_nhds _)
      rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hz
      rw [mem_ball, dist_zero_right]; linarith
    have hnz : ∀ u ∈ closedBall (0 : ℂ) |rn n|, gw v u ≠ 0 := by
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
∫ log‖(s − 1)ζ(s)‖ / (1/4 + t²) dt over s = 1/2 + v + it equals 2π log‖R(1 + v)‖. -/
theorem line_integral_shiftC (hRH : RiemannHypothesis) {v : ℂ} (hv : 0 < v.re) :
    Integrable (fun t : ℝ => Real.log ‖riemannZeta₁ (1 / 2 + (t : ℂ) * I + v)‖ / (1 / 4 + t ^ 2)) ∧
      ∫ t : ℝ, Real.log ‖riemannZeta₁ (1 / 2 + (t : ℂ) * I + v)‖ / (1 / 4 + t ^ 2)
        = 2 * π * Real.log ‖riemannZeta₁ (1 + v)‖ := by
  obtain ⟨hci, havg⟩ := circleAverage_log_norm_gw hRH hv
  exact ⟨(integrable_line_iff (fun s => Real.log ‖riemannZeta₁ (s + v)‖)).mpr hci,
    by rw [line_integral_eq (fun s => Real.log ‖riemannZeta₁ (s + v)‖)]; exact congrArg _ havg⟩

end LeanClassics.Volchkov
