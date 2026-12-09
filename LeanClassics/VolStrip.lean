/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolStrip.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.BSYIff

/-
Volchkov's criterion, converse, step 2: **integrability on the strip**, unconditionally.

`integrable_strip`: log‖R(σ + it)‖/(1/4 + t²) is integrable on (1/2, 3] × ℝ, R = riemannZeta₁ = (s − 1)ζ(s).
No RH. Route: on each vertical line σ ∈ [1/2, 3], the shifted Jensen formula on the disc image of the
half-plane Re s > σ − 1/2 (copy of the BSY argument with a real shift δ = σ − 1/2) gives integrability and
the lower bound 2π log‖R(σ + 1/2)‖ ≤ ∫ log‖R(σ + it)‖/(1/4 + t²) dt (Fatou); together with the upper bound
log‖R(σ + it)‖ ≤ log 4 + 2 log(4 + |t|) this bounds ∫ |·| dt uniformly in σ, and Tonelli concludes.
-/

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.Volchkov.Strip

open LeanClassics.BSY MeromorphicOn

lemma R_eq {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

lemma R_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [riemannZeta₁_one]; exact one_ne_zero
  rw [R_eq hs1]
  exact mul_ne_zero (sub_ne_zero.mpr hs1) (riemannZeta_ne_zero_of_one_le_re hs)

lemma gδ_zero_ne {δ : ℝ} (hδ : 0 ≤ δ) : gδ δ 0 ≠ 0 := by
  rw [gδ_zero]; exact R_ne_zero (by simp; linarith)

/-- A lower bound for log‖R(1 + δ)‖, 0 ≤ δ ≤ 5/2. -/
lemma exists_log_R_ge : ∃ B : ℝ, ∀ δ ∈ Icc (0 : ℝ) (5 / 2), -B ≤ Real.log ‖riemannZeta₁ (1 + δ)‖ := by
  have hc : ContinuousOn (fun δ : ℝ => Real.log ‖riemannZeta₁ (1 + δ)‖) (Icc 0 (5 / 2)) := by
    intro δ hδ
    have h0 : riemannZeta₁ (1 + δ) ≠ 0 := R_ne_zero (by simp; linarith [hδ.1])
    have : ContinuousAt (fun δ : ℝ => riemannZeta₁ (1 + δ)) δ :=
      (differentiable_riemannZeta₁.continuous.comp (continuous_const.add continuous_ofReal)).continuousAt
    exact (this.norm.log (norm_ne_zero_iff.mpr h0)).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨B, fun δ hδ => by have := hB δ hδ; rw [Real.norm_eq_abs] at this; linarith [neg_abs_le (Real.log ‖riemannZeta₁ (1 + δ)‖)]⟩

/-- The uniform majorant on the unit circle: Mb(w) = log 324 − 2 log‖w − 1‖. -/
def Mb (w : ℂ) : ℝ := Real.log 324 - 2 * Real.log ‖w - 1‖

theorem log_norm_gδ_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 2) {w : ℂ} (hw : ‖w‖ = 1)
    (hw1 : w ≠ 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.log ‖gδ δ ((r : ℂ) * w)‖ ≤ Mb w := by
  set z : ℂ := (r : ℂ) * w with hzdef
  have hzn : ‖z‖ = r := by rw [hzdef, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr0]
  have hz1 : z ≠ 1 := by
    intro h
    rcases lt_or_eq_of_le hr1 with hlt | heq
    · have := congrArg norm h; rw [hzn, norm_one] at this; linarith
    · apply hw1; rw [hzdef, heq] at h; simpa using h
  have hx : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
  have hx2 : ‖1 - w‖ ≤ 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hw]; norm_num
  have hd : ‖1 - w‖ ≤ 2 * ‖1 - z‖ := norm_one_sub_le hw hr0.le hr1
  have hd0 : 0 < ‖1 - z‖ := by linarith
  have hS : ‖toS z‖ ≤ 2 / ‖1 - w‖ := by
    rw [toS, norm_inv, inv_eq_one_div, div_le_div_iff₀ hd0 hx]; linarith
  have hre : 1 / 2 ≤ (toS z + δ).re := by
    have := half_le_re_toS (by rw [hzn]; exact hr1) hz1
    simp; linarith
  have hB := norm_riemannZeta₁_le hre
  have h1x : 1 ≤ 2 / ‖1 - w‖ := by rw [le_div_iff₀ hx]; linarith
  have hB' : ‖gδ δ z‖ ≤ 324 / ‖1 - w‖ ^ 2 := by
    refine hB.trans ?_
    have hsn : ‖toS z + δ‖ ≤ ‖toS z‖ + δ := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ0]
    have : 1 + ‖toS z + δ‖ ≤ 9 / ‖1 - w‖ := by
      have h5 : δ ≤ 5 / ‖1 - w‖ := by
        have : (5 / 2 : ℝ) * 1 ≤ 5 / 2 * (2 / ‖1 - w‖) := by gcongr
        calc δ ≤ 5 / 2 := hδ1
          _ ≤ 5 / 2 * (2 / ‖1 - w‖) := by linarith
          _ = 5 / ‖1 - w‖ := by ring
      calc 1 + ‖toS z + δ‖ ≤ 2 / ‖1 - w‖ + (2 / ‖1 - w‖ + 5 / ‖1 - w‖) := by linarith
        _ = 9 / ‖1 - w‖ := by ring
    calc 4 * (1 + ‖toS z + δ‖) ^ 2 ≤ 4 * (9 / ‖1 - w‖) ^ 2 := by
          gcongr
      _ = 324 / ‖1 - w‖ ^ 2 := by ring
  have hM : Mb w = Real.log (324 / ‖1 - w‖ ^ 2) := by
    rw [Mb, Real.log_div (by norm_num) (by positivity), Real.log_pow, norm_sub_rev]
    push_cast; ring
  rw [hM]
  rcases eq_or_ne (gδ δ z) 0 with h0 | h0
  · rw [h0, norm_zero, Real.log_zero]
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · exact Real.log_le_log (norm_pos_iff.mpr h0) hB'

lemma circleIntegrable_Mb : CircleIntegrable Mb 0 1 := by
  unfold Mb
  exact (circleIntegrable_const _ _ _).sub
    ((circleIntegrable_log_norm_sub_const (a := (1 : ℂ)) (c := 0) 1).const_mul 2)

lemma analyticOnNhd_gδ (δ : ℝ) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    AnalyticOnNhd ℂ (gδ δ) (closedBall 0 |r|) := by
  have hopen : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have hd : DifferentiableOn ℂ (gδ δ) (ball 0 1) := fun z hz =>
    (differentiableAt_gδ δ (by rintro rfl; simp at hz)).differentiableWithinAt
  intro z hz
  apply hd.analyticAt (hopen.mem_nhds _)
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball, dist_zero_right]
  rw [abs_of_pos hr0] at hz; linarith

/-- Jensen's inequality for `gδ` at radius `r < 1`. -/
lemma log_le_circleAverage_gδ {δ : ℝ} (hδ : 0 ≤ δ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Real.log ‖gδ δ 0‖ ≤ circleAverage (fun z => Real.log ‖gδ δ z‖) 0 r := by
  have hAn := analyticOnNhd_gδ δ hr0 hr1
  rw [hAn.circleAverage_log_norm hr0.ne' (gδ_zero_ne hδ)]
  set CB := closedBall (0 : ℂ) |r|
  have hterm_nonneg : ∀ u, 0 ≤ (divisor (gδ δ) CB u : ℝ) * Real.log (r * ‖0 - u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ CB
    · have hd : (0 : ℝ) ≤ divisor (gδ δ) CB u := by exact_mod_cast hAn.divisor_nonneg u
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · apply mul_nonneg hd
        apply Real.log_nonneg
        rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hu
        rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hu0)]
        exact hu
    · simp [hu]
  linarith [finsum_nonneg hterm_nonneg]

lemma gδ_eventually_ne_zero {δ : ℝ} (hδ : 0 ≤ δ) {w : ℂ} (hw1 : w ≠ 1) :
    ∀ᶠ z in 𝓝[≠] w, gδ δ z ≠ 0 := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hD : DifferentiableOn ℂ (gδ δ) {1}ᶜ := fun z hz =>
    (differentiableAt_gδ δ hz).differentiableWithinAt
  have hA : AnalyticOnNhd ℂ (gδ δ) {1}ᶜ := hD.analyticOnNhd hU
  rcases (hA w hw1).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank hrank 1).isPreconnected
    have h0 := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hw1 h
      (show (0 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp)
    exact gδ_zero_ne hδ h0
  · exact h

lemma measurable_log_norm_gδ_circle (δ R : ℝ) :
    Measurable (fun θ => Real.log ‖gδ δ (circleMap 0 R θ)‖) :=
  Real.measurable_log.comp (measurable_norm.comp
    ((measurable_gδ δ).comp (continuous_circleMap 0 R).measurable))

/-- The pointwise liminf inequality at a point w ≠ 1 of the unit circle. -/
lemma le_liminf_gδ {δ : ℝ} (hδ : 0 ≤ δ) {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ENNReal.ofReal (Mb w - Real.log ‖gδ δ w‖)
      ≤ liminf (fun n => ENNReal.ofReal (Mb w - Real.log ‖gδ δ ((rn n : ℂ) * w)‖)) atTop := by
  have hz : Tendsto (fun n => (rn n : ℂ) * w) atTop (𝓝 w) := by
    have := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_rn).mul_const w
    simpa using this
  have hg : ContinuousAt (gδ δ) w := (differentiableAt_gδ δ hw1).continuousAt
  rcases ne_or_eq (gδ δ w) 0 with h0 | h0
  · have ht : Tendsto (fun n => ENNReal.ofReal (Mb w - Real.log ‖gδ δ ((rn n : ℂ) * w)‖)) atTop
        (𝓝 (ENNReal.ofReal (Mb w - Real.log ‖gδ δ w‖))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub
        ((Real.continuousAt_log (norm_ne_zero_iff.mpr h0)).tendsto.comp
          ((continuous_norm.tendsto _).comp (hg.tendsto.comp hz))))
    rw [ht.liminf_eq]
  · have hzw : Tendsto (fun n => (rn n : ℂ) * w) atTop (𝓝[≠] w) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz (Eventually.of_forall ?_)
      intro n h
      have := congrArg norm h
      rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rn_pos n)] at this
      exact absurd this (rn_lt_one n).ne
    have hne : ∀ᶠ n in atTop, gδ δ ((rn n : ℂ) * w) ≠ 0 :=
      hzw.eventually (gδ_eventually_ne_zero hδ hw1)
    have hnorm : Tendsto (fun n => ‖gδ δ ((rn n : ℂ) * w)‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hne.mono fun n hn => norm_pos_iff.mpr hn⟩
      have := (continuous_norm.tendsto _).comp (hg.tendsto.comp hz)
      rw [h0, norm_zero] at this
      exact this
    have hlog := Real.tendsto_log_nhdsGT_zero.comp hnorm
    have hsub : Tendsto (fun n => Mb w - Real.log ‖gδ δ ((rn n : ℂ) * w)‖) atTop atTop := by
      have := tendsto_neg_atBot_atTop.comp hlog
      refine (tendsto_atTop_add_const_left _ (Mb w) this).congr fun n => ?_
      simp [sub_eq_add_neg]
    have ht : Tendsto (fun n => ENNReal.ofReal (Mb w - Real.log ‖gδ δ ((rn n : ℂ) * w)‖)) atTop
        (𝓝 ⊤) := ENNReal.tendsto_ofReal_atTop.comp hsub
    rw [ht.liminf_eq]
    exact le_top

/-- **Fatou step on the shifted line.** For 0 ≤ δ ≤ 5/2, log‖gδ δ‖ is circle integrable on the unit
circle and its average is at least log‖R(1 + δ)‖. -/
theorem circleIntegrable_and_le_gδ {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 5 / 2) :
    CircleIntegrable (fun w => Real.log ‖gδ δ w‖) 0 1 ∧
      Real.log ‖gδ δ 0‖ ≤ circleAverage (fun w => Real.log ‖gδ δ w‖) 0 1 := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hμ
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  set Mθ : ℝ → ℝ := fun θ => Mb (circleMap 0 1 θ) with hMθ
  set f : ℕ → ℝ → ℝ := fun n θ => Real.log ‖gδ δ (circleMap 0 (rn n) θ)‖ with hf
  set f₁ : ℝ → ℝ := fun θ => Real.log ‖gδ δ (circleMap 0 1 θ)‖ with hf₁
  have hae : ∀ᵐ θ ∂μ, circleMap 0 1 θ ≠ 1 := ae_restrict_of_ae ae_circleMap_ne_one
  have hMint : Integrable Mθ μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp circleIntegrable_Mb
  have hfint : ∀ n, Integrable (f n) μ := by
    intro n
    have hA := analyticOnNhd_gδ δ (rn_pos n) (rn_lt_one n)
    have hmer : MeromorphicOn (gδ δ) (sphere (0 : ℂ) |rn n|) :=
      fun x hx => hA.meromorphicOn x (sphere_subset_closedBall hx)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp hmer.circleIntegrable_log_norm
  have hle : ∀ n, ∀ᵐ θ ∂μ, f n θ ≤ Mθ θ := by
    intro n
    filter_upwards [hae] with θ hθ
    simp only [hf, hMθ]
    rw [circleMap_scale]
    exact log_norm_gδ_le hδ0 hδ1 (norm_circleMap_one θ) hθ (rn_pos n) (rn_lt_one n).le
  have hle₁ : ∀ᵐ θ ∂μ, f₁ θ ≤ Mθ θ := by
    filter_upwards [hae] with θ hθ
    have := log_norm_gδ_le hδ0 hδ1 (norm_circleMap_one θ) hθ one_pos le_rfl
    simpa [hf₁, hMθ] using this
  have havg : ∀ (F : ℂ → ℝ) (R : ℝ),
      circleAverage F 0 R = (2 * π)⁻¹ * ∫ θ, F (circleMap 0 R θ) ∂μ := by
    intro F R
    rw [circleAverage_def, intervalIntegral.integral_of_le h2π, smul_eq_mul]
  set c₁ : ℝ := Real.log ‖gδ δ 0‖ with hc₁
  have hJ : ∀ n, 2 * π * c₁ ≤ ∫ θ, f n θ ∂μ := by
    intro n
    have := log_le_circleAverage_gδ hδ0 (rn_pos n) (rn_lt_one n)
    rw [havg] at this
    have hπ : 0 < 2 * π := by positivity
    simp only [hf]
    rw [inv_mul_eq_div, le_div_iff₀ hπ] at this
    linarith
  set K : ℝ := ∫ θ, Mθ θ ∂μ with hK
  set F : ℕ → ℝ → ENNReal := fun n θ => ENNReal.ofReal (Mθ θ - f n θ) with hF
  have hMmeas : Measurable Mθ :=
    (Real.measurable_log.comp (measurable_norm.comp
      ((measurable_id.sub measurable_const).comp (continuous_circleMap 0 1).measurable))).const_mul _
      |>.const_sub _
  have hFmeas : ∀ n, Measurable (F n) := fun n =>
    ENNReal.measurable_ofReal.comp (hMmeas.sub (measurable_log_norm_gδ_circle δ _))
  have hFint : ∀ n, ∫⁻ θ, F n θ ∂μ ≤ ENNReal.ofReal (K - 2 * π * c₁) := by
    intro n
    simp only [hF]
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun θ => Mθ θ - f n θ) (hMint.sub (hfint n))
      ((hle n).mono fun θ hθ => by simp only [Pi.zero_apply]; linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub hMint (hfint n)]
    linarith [hJ n]
  have hFatou : ∫⁻ θ, ENNReal.ofReal (Mθ θ - f₁ θ) ∂μ ≤ ENNReal.ofReal (K - 2 * π * c₁) := by
    calc ∫⁻ θ, ENNReal.ofReal (Mθ θ - f₁ θ) ∂μ
        ≤ ∫⁻ θ, liminf (fun n => F n θ) atTop ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hae] with θ hθ
          have := le_liminf_gδ hδ0 (norm_circleMap_one θ) hθ
          have e : ∀ n, circleMap 0 (rn n) θ = (rn n : ℂ) * circleMap 0 1 θ :=
            fun n => circleMap_scale _ _
          show ENNReal.ofReal (Mb (circleMap 0 1 θ) - Real.log ‖gδ δ (circleMap 0 1 θ)‖) ≤
            liminf (fun n => ENNReal.ofReal (Mb (circleMap 0 1 θ) -
              Real.log ‖gδ δ (circleMap 0 (rn n) θ)‖)) atTop
          simp only [e]
          exact this
      _ ≤ liminf (fun n => ∫⁻ θ, F n θ ∂μ) atTop := lintegral_liminf_le hFmeas
      _ ≤ ENNReal.ofReal (K - 2 * π * c₁) := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => hFint n)
  have hnn : 0 ≤ᵐ[μ] fun θ => Mθ θ - f₁ θ := hle₁.mono fun θ hθ => by
    simp only [Pi.zero_apply]; linarith
  have hmeas₁ : AEMeasurable (fun θ => ENNReal.ofReal (Mθ θ - f₁ θ)) μ :=
    (ENNReal.measurable_ofReal.comp (hMmeas.sub (measurable_log_norm_gδ_circle δ 1))).aemeasurable
  have hfin : ∫⁻ θ, ENNReal.ofReal (Mθ θ - f₁ θ) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFatou
  have hint_sub : Integrable (fun θ => Mθ θ - f₁ θ) μ := by
    refine (integrable_toReal_of_lintegral_ne_top hmeas₁ hfin).congr ?_
    filter_upwards [hnn] with θ hθ
    exact ENNReal.toReal_ofReal hθ
  have hint₁ : Integrable f₁ μ := by
    have := hMint.sub hint_sub
    refine this.congr (Eventually.of_forall fun θ => ?_)
    simp
  have hKc : 0 ≤ K - 2 * π * c₁ := by
    have : ∫ θ, f 0 θ ∂μ ≤ K := integral_mono_ae (hfint 0) hMint (hle 0)
    linarith [hJ 0]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mpr hint₁, ?_⟩
  have hI : ∫ θ, (Mθ θ - f₁ θ) ∂μ ≤ K - 2 * π * c₁ := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hint_sub.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hKc hFatou
  rw [integral_sub hMint hint₁] at hI
  rw [havg]
  have hπ : 0 < 2 * π := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hπ]
  simp only [hf₁] at hI
  linarith

/-- The strip integrand log‖R(σ + it)‖ / (1/4 + t²). -/
def stripF (σ t : ℝ) : ℝ := Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ / (1 / 4 + t ^ 2)

lemma line_shift_eq (σ t : ℝ) :
    (1 / 2 + (t : ℂ) * I) + ((σ - 1 / 2 : ℝ) : ℂ) = (σ : ℂ) + t * I := by
  push_cast; ring

/-- Integrability on the line Re s = σ and the Jensen lower bound, 1/2 ≤ σ ≤ 3. -/
theorem integrable_stripF_and_ge {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3) :
    Integrable (stripF σ) ∧
      2 * π * Real.log ‖riemannZeta₁ ((σ + 1 / 2 : ℝ) : ℂ)‖ ≤ ∫ t, stripF σ t := by
  set δ : ℝ := σ - 1 / 2 with hδ
  obtain ⟨h1, h2⟩ := circleIntegrable_and_le_gδ (δ := δ) (by linarith) (by linarith)
  set H : ℂ → ℝ := fun s => Real.log ‖riemannZeta₁ (s + δ)‖ with hH
  have hHS : (fun w => H (toS w)) = fun w => Real.log ‖gδ δ w‖ := rfl
  have hF : (fun t : ℝ => H (1 / 2 + (t : ℂ) * I) / (1 / 4 + t ^ 2)) = stripF σ := by
    funext t; simp only [hH, stripF]; rw [hδ, line_shift_eq]
  refine ⟨?_, ?_⟩
  · rw [← hF]; exact (integrable_line_iff H).mpr (hHS ▸ h1)
  · rw [← hF, line_integral_eq H, hHS]
    rw [gδ_zero] at h2
    have e : (1 : ℂ) + (δ : ℂ) = ((σ + 1 / 2 : ℝ) : ℂ) := by rw [hδ]; push_cast; ring
    rw [e] at h2
    have hπ : 0 < 2 * π := by positivity
    nlinarith

/-- The pointwise majorant of log‖R‖ on 1/2 ≤ σ ≤ 3. -/
lemma log_norm_R_le_strip {σ : ℝ} (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3) (t : ℝ) :
    Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ ≤ Real.log 4 + 2 * Real.log (4 + |t|) := by
  set s : ℂ := (σ : ℂ) + t * I
  have hre : 1 / 2 ≤ s.re := by simp [s]; linarith
  have hB := norm_riemannZeta₁_le hre
  have hs : ‖s‖ ≤ 3 + |t| := by
    calc ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = |σ| + |t| := by simp
      _ ≤ 3 + |t| := by rw [abs_of_nonneg (by linarith)]; linarith
  have h4 : 0 < 4 + |t| := by positivity
  have hrhs : Real.log 4 + 2 * Real.log (4 + |t|) = Real.log (4 * (4 + |t|) ^ 2) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  rw [hrhs]
  rcases eq_or_ne (riemannZeta₁ s) 0 with h0 | h0
  · rw [h0, norm_zero, Real.log_zero]
    exact Real.log_nonneg (by nlinarith [abs_nonneg t])
  · apply Real.log_le_log (norm_pos_iff.mpr h0)
    refine hB.trans ?_
    have : 1 + ‖s‖ ≤ 4 + |t| := by linarith
    gcongr

lemma integrable_majorant :
    Integrable (fun t : ℝ => (Real.log 4 + 2 * Real.log (4 + |t|)) / (1 / 4 + t ^ 2)) := by
  have h1 : Integrable (fun t : ℝ => 1 / (1 / 4 + t ^ 2)) := integrable_inv_quarter
  have h2 := integrable_log_two_add
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (Real.log 4 + 2 * Real.log (4 + |t|)) / (1 / 4 + t ^ 2)) volume := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  refine ((h1.const_mul (Real.log 4 + 2 * Real.log 2)).add (h2.const_mul 2)).mono' hmeas
    (Eventually.of_forall fun t => ?_)
  have hq : 0 < 1 / 4 + t ^ 2 := by positivity
  have hl2 : Real.log (4 + |t|) ≤ Real.log 2 + Real.log (2 + |t|) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
  have hl0 : 0 ≤ Real.log (4 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  rw [div_le_iff₀ hq]
  field_simp
  nlinarith

/-- **Uniform line bound.** There is C with ∫ |log‖R(σ + it)‖| / (1/4 + t²) dt ≤ C for 1/2 ≤ σ ≤ 3. -/
theorem exists_line_abs_bound : ∃ C : ℝ, ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ 3 →
    ∫ t, |stripF σ t| ≤ C := by
  obtain ⟨B, hB⟩ := exists_log_R_ge
  set m : ℝ → ℝ := fun t => (Real.log 4 + 2 * Real.log (4 + |t|)) / (1 / 4 + t ^ 2) with hm
  refine ⟨2 * (∫ t, m t) + 2 * π * B, fun σ hσ0 hσ1 => ?_⟩
  obtain ⟨hI, hge⟩ := integrable_stripF_and_ge hσ0 hσ1
  have hmI := integrable_majorant
  have hpt : ∀ t, |stripF σ t| ≤ 2 * m t - stripF σ t := by
    intro t
    have hq : 0 < 1 / 4 + t ^ 2 := by positivity
    have hle := log_norm_R_le_strip hσ0 hσ1 t
    have hm0 : 0 ≤ Real.log 4 + 2 * Real.log (4 + |t|) :=
      add_nonneg (Real.log_nonneg (by norm_num))
        (mul_nonneg zero_le_two (Real.log_nonneg (by linarith [abs_nonneg t])))
    simp only [stripF, hm]
    rw [abs_div, abs_of_pos hq]
    rw [div_le_iff₀ hq]
    have : 2 * ((Real.log 4 + 2 * Real.log (4 + |t|)) / (1 / 4 + t ^ 2))
        - Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ / (1 / 4 + t ^ 2)
        = (2 * (Real.log 4 + 2 * Real.log (4 + |t|)) - Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖)
          / (1 / 4 + t ^ 2) := by field_simp
    rw [this, div_mul_cancel₀ _ hq.ne']
    rcases abs_cases (Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hδ : -B ≤ Real.log ‖riemannZeta₁ ((σ + 1 / 2 : ℝ) : ℂ)‖ := by
    have := hB (σ - 1 / 2) ⟨by linarith, by linarith⟩
    have e : (1 : ℂ) + ((σ - 1 / 2 : ℝ) : ℂ) = ((σ + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e] at this; exact this
  calc ∫ t, |stripF σ t| ≤ ∫ t, (2 * m t - stripF σ t) :=
        integral_mono hI.abs ((hmI.const_mul 2).sub hI) hpt
    _ = 2 * (∫ t, m t) - ∫ t, stripF σ t := by
        rw [integral_sub (hmI.const_mul 2) hI, integral_const_mul]
    _ ≤ 2 * (∫ t, m t) + 2 * π * B := by
        have hπ : 0 < 2 * π := by positivity
        have := mul_le_mul_of_nonneg_left hδ hπ.le
        have e : 2 * π * -B = -(2 * π * B) := by ring
        rw [e] at this
        linarith

lemma measurable_stripF : Measurable (Function.uncurry stripF) := by
  have hR : Measurable riemannZeta₁ := differentiable_riemannZeta₁.continuous.measurable
  have hs : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I := by fun_prop
  unfold Function.uncurry stripF
  exact (Real.measurable_log.comp (measurable_norm.comp (hR.comp hs))).div (by fun_prop)

/-- **Strip integrability.** log‖R(σ + it)‖ / (1/4 + t²) is integrable on (1/2, 3] × ℝ. -/
theorem integrable_strip :
    Integrable (Function.uncurry stripF) ((volume.restrict (Ioc (1 / 2 : ℝ) 3)).prod volume) := by
  obtain ⟨C, hC⟩ := exists_line_abs_bound
  have : IsFiniteMeasure (volume.restrict (Ioc (1 / 2 : ℝ) 3)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  rw [integrable_prod_iff measurable_stripF.aestronglyMeasurable]
  have hmem : ∀ᵐ σ ∂(volume.restrict (Ioc (1 / 2 : ℝ) 3)), σ ∈ Ioc (1 / 2 : ℝ) 3 :=
    ae_restrict_mem measurableSet_Ioc
  refine ⟨?_, ?_⟩
  · filter_upwards [hmem] with σ hσ
    exact (integrable_stripF_and_ge hσ.1.le hσ.2).1
  · refine Integrable.of_bound (C := C) ?_ ?_
    · exact (measurable_stripF.norm.stronglyMeasurable.integral_prod_right'
        (ν := volume)).aestronglyMeasurable
    · filter_upwards [hmem] with σ hσ
      have h := hC σ hσ.1.le hσ.2
      have h0 : 0 ≤ ∫ t, ‖Function.uncurry stripF (σ, t)‖ := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      simpa [Function.uncurry, Real.norm_eq_abs] using h

end LeanClassics.Volchkov.Strip
