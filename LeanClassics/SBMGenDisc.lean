/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SBMGenDisc.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Sekatskii–Beltraminelli–Merlini on a general line Re s = b, the disc side: `SBMDisc`'s two RH steps
(the two-sided majorant and the exact Jensen identity on the shifted circle) from `ZeroFreeRight b`.
With δ > b − 1/2 the map A(s) = 1/2 + δ + c(s − 1/2) sends the closed disc (via `toS`) into
Re s ≥ 1/2 + δ > b, where `SBMGen.exists_log_norm_R_ge` and `SBMGen.R_ne_zero` replace
`BSY.exists_log_norm_R_ge` and `BSY.R_ne_zero_of_RH`.
-/
import LeanClassics.SBMGenBase

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.SBMGen

open LeanClassics.BSY LeanClassics.SBM

/-- **Two-sided majorant**, given no zeros right of `b`, for b − 1/2 < δ ≤ b + 1/2. -/
lemma abs_log_norm_G_le {b : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1) {c δ : ℝ}
    (hc : 0 < c) (hδ : b - 1 / 2 < δ) (hδ1 : δ ≤ b + 1 / 2) :
    ∃ C₀ B : ℝ, ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      |Real.log ‖G c δ ((r : ℂ) * w)‖| ≤ C₀ - B * Real.log ‖w - 1‖ := by
  have hδ0 : 0 < δ := by linarith
  obtain ⟨K, hK0, hK⟩ := exists_log_norm_R_ge hH hb hb1 (δ := δ - (b - 1 / 2)) (by linarith)
    (by linarith)
  set L' : ℝ := 5 / 2 + δ + 3 * c / 2 with hL'
  have hL'1 : 1 ≤ L' := by rw [hL']; linarith
  have hlL' : 0 ≤ Real.log L' := Real.log_nonneg hL'1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL4 : 0 ≤ Real.log (4 * L c δ ^ 2) := by
    apply Real.log_nonneg; unfold L; nlinarith
  refine ⟨Real.log (4 * L c δ ^ 2) + K + K * Real.log L' + K * Real.log 2 + 2 * Real.log 2,
    2 + K, ?_⟩
  intro w hw hw1 r hr0 hr1
  obtain ⟨hre, hn⟩ := geom hc hδ0.le hw hw1 hr0 hr1
  set s' := A c δ (toS ((r : ℂ) * w)) with hs'
  set x : ℝ := ‖1 - w‖ with hxdef
  have hx : 0 < x := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
  have hx2 : x ≤ 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hw]; norm_num
  have hxw : Real.log ‖w - 1‖ = Real.log x := by rw [hxdef, norm_sub_rev]
  have hlx : Real.log x ≤ Real.log 2 := Real.log_le_log hx hx2
  set y : ℝ := 2 / x with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hx]; linarith
  have hup : Real.log ‖G c δ ((r : ℂ) * w)‖ ≤ Real.log (4 * L c δ ^ 2) - 2 * Real.log x := by
    have := log_norm_G_le hc hδ0.le hw hw1 hr0 hr1
    rw [MM, hxw] at this; exact this
  have h2s : 2 + ‖s'‖ ≤ L' * y := by
    have : (5 / 2 + δ + c / 2) * 1 ≤ (5 / 2 + δ + c / 2) * y :=
      mul_le_mul_of_nonneg_left hy1 (by linarith)
    rw [hL']; nlinarith
  have hlog2s : Real.log (2 + ‖s'‖) ≤ Real.log L' + Real.log 2 - Real.log x := by
    have h := Real.log_le_log (by positivity) h2s
    rw [Real.log_mul (by linarith) (by positivity), hy, Real.log_div two_ne_zero hx.ne'] at h
    linarith
  have hlow : -K - K * (Real.log L' + Real.log 2 - Real.log x) ≤ Real.log ‖G c δ ((r : ℂ) * w)‖ := by
    have h := hK s' (by linarith)
    have := mul_le_mul_of_nonneg_left hlog2s hK0
    exact le_trans (by linarith) h
  have p1 : K * Real.log x ≤ K * Real.log 2 := mul_le_mul_of_nonneg_left hlx hK0
  have p2 := mul_nonneg hK0 hlL'
  have p3 := mul_nonneg hK0 hl2
  rw [hxw, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- **Exact Jensen identity for G_{c,δ}**, given no zeros right of `b`, for b − 1/2 < δ ≤ b + 1/2. -/
theorem circleAverage_log_norm_G {b : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    {c δ : ℝ} (hc : 0 < c) (hδ : b - 1 / 2 < δ) (hδ1 : δ ≤ b + 1 / 2) :
    CircleIntegrable (fun w => Real.log ‖G c δ w‖) 0 1 ∧
      circleAverage (fun w => Real.log ‖G c δ w‖) 0 1
        = Real.log ‖riemannZeta₁ ((1 / 2 + δ + c / 2 : ℝ) : ℂ)‖ := by
  obtain ⟨C₀, B, hD⟩ := abs_log_norm_G_le hH hb hb1 hc hδ hδ1
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hμ
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hae : ∀ᵐ θ ∂μ, circleMap 0 1 θ ≠ 1 := ae_restrict_of_ae ae_circleMap_ne_one
  set D : ℝ → ℝ := fun θ => C₀ - B * Real.log ‖circleMap 0 1 θ - 1‖ with hDdef
  have hDint : Integrable D μ := by
    have : CircleIntegrable (fun w => C₀ - B * Real.log ‖w - 1‖) 0 1 :=
      (circleIntegrable_const _ _ _).sub
        ((circleIntegrable_log_norm_sub_const (a := (1 : ℂ)) (c := 0) 1).const_mul B)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp this
  set f : ℕ → ℝ → ℝ := fun n θ => Real.log ‖G c δ (circleMap 0 (rn n) θ)‖ with hf
  set f₁ : ℝ → ℝ := fun θ => Real.log ‖G c δ (circleMap 0 1 θ)‖ with hf₁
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
    hDint.mono' (measurable_log_norm_G_circle c δ 1).aestronglyMeasurable hbound₁
  have hlim : ∀ᵐ θ ∂μ, Tendsto (fun n => f n θ) atTop (𝓝 (f₁ θ)) := by
    filter_upwards [hae] with θ hθ
    set w := circleMap 0 1 θ
    have hz : Tendsto (fun n => (rn n : ℂ) * w) atTop (𝓝 w) := by
      have := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_rn).mul_const w
      simpa using this
    have hw : ‖w‖ = 1 := norm_circleMap_one θ
    have hne : G c δ w ≠ 0 := by
      apply R_ne_zero hH
      have := re_A_toS_ge (δ := δ) hc (le_of_eq hw) hθ
      linarith
    have hcont := (differentiableAt_G c δ hθ).continuousAt
    have e : ∀ n, f n θ = Real.log ‖G c δ ((rn n : ℂ) * w)‖ := fun n => by
      simp only [hf]; rw [circleMap_scale]
    simp only [e]
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)).tendsto.comp
      ((continuous_norm.tendsto _).comp (hcont.tendsto.comp hz))
  have hDCT := tendsto_integral_of_dominated_convergence D
    (fun n => (measurable_log_norm_G_circle c δ (rn n)).aestronglyMeasurable) hDint hbound hlim
  have havg : ∀ R : ℝ, circleAverage (fun w => Real.log ‖G c δ w‖) 0 R
      = (2 * π)⁻¹ * ∫ θ, Real.log ‖G c δ (circleMap 0 R θ)‖ ∂μ := by
    intro R
    rw [circleAverage_def, intervalIntegral.integral_of_le h2π, smul_eq_mul]
  have hJ : ∀ n, (2 * π)⁻¹ * ∫ θ, f n θ ∂μ
      = Real.log ‖riemannZeta₁ ((1 / 2 + δ + c / 2 : ℝ) : ℂ)‖ := by
    intro n
    rw [← G_zero, ← havg]
    have hr0 := rn_pos n
    have hr1 := rn_lt_one n
    have hA := analyticOnNhd_G (c := c) (δ := δ) hr0 hr1
    have hnz : ∀ u ∈ closedBall (0 : ℂ) |rn n|, G c δ u ≠ 0 := by
      intro u hu
      rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hu
      apply R_ne_zero hH
      have := re_A_toS_gt (δ := δ) hc (lt_of_le_of_lt hu hr1)
      linarith
    exact hA.circleAverage_log_norm_of_ne_zero hnz
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mpr hint₁, ?_⟩
  rw [havg]
  have hconst : Tendsto (fun n => (2 * π)⁻¹ * ∫ θ, f n θ ∂μ) atTop
      (𝓝 ((2 * π)⁻¹ * ∫ θ, f₁ θ ∂μ)) := hDCT.const_mul _
  simp only [hJ] at hconst
  exact tendsto_nhds_unique hconst tendsto_const_nhds

end LeanClassics.SBMGen
