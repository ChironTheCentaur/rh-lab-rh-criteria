/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BSYBoundary.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
The Balazard–Saias–Yor criterion on the boundary circle, one inequality (Fatou's lemma).

For every finite set S of zeros of g in the open unit disc,
  log‖g‖ is circle integrable on |w| = 1   and   ∑_{a ∈ S} log ‖a‖⁻¹ ≤ circleAverage (log‖g‖) 0 1.

Proof: Jensen at radius r_n = 1 − 1/(n + 2) (`sum_log_le_circleAverage`) and Fatou's lemma for the
nonnegative functions M(w) − log‖g(r_n w)‖, where M is the integrable majorant of `BSYBound`. At a
point w ≠ 1 of the circle, log‖g(r_n w)‖ → log‖g(w)‖ if g(w) ≠ 0, and → −∞ if g(w) = 0 (zeros of g
are isolated), so the liminf of the integrands dominates M(w) − log‖g(w)‖ everywhere but at w = 1.
-/
import LeanClassics.BSYBound

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.BSY

lemma measurable_g : Measurable g :=
  differentiable_riemannZeta₁.continuous.measurable.comp ((measurable_const.sub measurable_id).inv)

lemma measurable_log_norm_g_circle (R : ℝ) :
    Measurable (fun θ => Real.log ‖g (circleMap 0 R θ)‖) :=
  Real.measurable_log.comp (measurable_norm.comp (measurable_g.comp (continuous_circleMap 0 R).measurable))

lemma circleMap_scale (R θ : ℝ) : circleMap 0 R θ = (R : ℂ) * circleMap 0 1 θ := by
  simp [circleMap]

lemma norm_circleMap_one (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp

/-- g is not identically zero near any point other than 1. -/
lemma g_eventually_ne_zero {w : ℂ} (hw1 : w ≠ 1) : ∀ᶠ z in 𝓝[≠] w, g z ≠ 0 := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hD : DifferentiableOn ℂ g {1}ᶜ := fun z hz => (differentiableAt_g hz).differentiableWithinAt
  have hA : AnalyticOnNhd ℂ g {1}ᶜ := hD.analyticOnNhd hU
  rcases (hA w hw1).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank hrank 1).isPreconnected
    have h0 := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hw1 h
      (show (0 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp)
    rw [g_zero] at h0; simp at h0
  · exact h

/-- The radii r_n = 1 − 1/(n + 2). -/
def rn (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

lemma rn_pos (n : ℕ) : 0 < rn n := by
  unfold rn
  have : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith [n.cast_nonneg (α := ℝ)]
  linarith

lemma rn_lt_one (n : ℕ) : rn n < 1 := by
  unfold rn; have : 0 < 1 / ((n : ℝ) + 2) := by positivity
  linarith

lemma tendsto_rn : Tendsto rn atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at this
  exact this.congr (fun n => by simp [rn, one_div])

/-- The pointwise liminf inequality at a point w ≠ 1 of the unit circle. -/
lemma le_liminf {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ENNReal.ofReal (M w - Real.log ‖g w‖)
      ≤ liminf (fun n => ENNReal.ofReal (M w - Real.log ‖g ((rn n : ℂ) * w)‖)) atTop := by
  have hz : Tendsto (fun n => (rn n : ℂ) * w) atTop (𝓝 w) := by
    have := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_rn).mul_const w
    simpa using this
  have hg : ContinuousAt g w := (differentiableAt_g hw1).continuousAt
  rcases ne_or_eq (g w) 0 with h0 | h0
  · have ht : Tendsto (fun n => ENNReal.ofReal (M w - Real.log ‖g ((rn n : ℂ) * w)‖)) atTop
        (𝓝 (ENNReal.ofReal (M w - Real.log ‖g w‖))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub
        ((Real.continuousAt_log (norm_ne_zero_iff.mpr h0)).tendsto.comp
          ((continuous_norm.tendsto _).comp (hg.tendsto.comp hz))))
    rw [ht.liminf_eq]
  · -- g(w) = 0: the integrands tend to +∞
    have hzw : Tendsto (fun n => (rn n : ℂ) * w) atTop (𝓝[≠] w) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz (Eventually.of_forall ?_)
      intro n h
      have := congrArg norm h
      rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rn_pos n)] at this
      exact absurd this (rn_lt_one n).ne
    have hne : ∀ᶠ n in atTop, g ((rn n : ℂ) * w) ≠ 0 := hzw.eventually (g_eventually_ne_zero hw1)
    have hnorm : Tendsto (fun n => ‖g ((rn n : ℂ) * w)‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hne.mono fun n hn => norm_pos_iff.mpr hn⟩
      have := (continuous_norm.tendsto _).comp (hg.tendsto.comp hz)
      rw [h0, norm_zero] at this
      exact this
    have hlog := Real.tendsto_log_nhdsGT_zero.comp hnorm
    have hsub : Tendsto (fun n => M w - Real.log ‖g ((rn n : ℂ) * w)‖) atTop atTop := by
      have := tendsto_neg_atBot_atTop.comp hlog
      refine (tendsto_atTop_add_const_left _ (M w) this).congr fun n => ?_
      simp [sub_eq_add_neg]
    have ht : Tendsto (fun n => ENNReal.ofReal (M w - Real.log ‖g ((rn n : ℂ) * w)‖)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp hsub
    rw [ht.liminf_eq]
    exact le_top

/-- The points of `[0, 2π]` where the circle passes through 1 form a null set. -/
lemma ae_circleMap_ne_one : ∀ᵐ θ : ℝ, circleMap 0 1 θ ≠ 1 := by
  have hsub : {θ : ℝ | circleMap 0 1 θ = 1} ⊆ Set.range (fun n : ℤ => (n : ℝ) * (2 * π)) := by
    intro θ hθ
    simp only [mem_ofPred_eq, circleMap, zero_add, Complex.ofReal_one, one_mul] at hθ
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hθ
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hc : (Set.range (fun n : ℤ => (n : ℝ) * (2 * π))).Countable := Set.countable_range _
  rw [ae_iff]
  simpa using measure_mono_null hsub (hc.measure_zero volume)

/-- **Fatou step.** For a finite set S of zeros of g in the open unit disc, log‖g‖ is circle integrable
on the unit circle and ∑_{a ∈ S} log ‖a‖⁻¹ ≤ circleAverage (log‖g‖) 0 1. -/
theorem circleIntegrable_and_sum_le (S : Finset ℂ) (hS : ∀ a ∈ S, g a = 0)
    (hS1 : ∀ a ∈ S, ‖a‖ < 1) :
    CircleIntegrable (fun w => Real.log ‖g w‖) 0 1 ∧
      ∑ a ∈ S, Real.log ‖a‖⁻¹ ≤ circleAverage (fun w => Real.log ‖g w‖) 0 1 := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hμ
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  set Mθ : ℝ → ℝ := fun θ => M (circleMap 0 1 θ) with hMθ
  set f : ℕ → ℝ → ℝ := fun n θ => Real.log ‖g (circleMap 0 (rn n) θ)‖ with hf
  set f₁ : ℝ → ℝ := fun θ => Real.log ‖g (circleMap 0 1 θ)‖ with hf₁
  have hae : ∀ᵐ θ ∂μ, circleMap 0 1 θ ≠ 1 := ae_restrict_of_ae ae_circleMap_ne_one
  -- integrability facts on μ
  have hMint : Integrable Mθ μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp circleIntegrable_M
  have hfint : ∀ n, Integrable (f n) μ := by
    intro n
    have hA := analyticOnNhd_g (rn_pos n) (rn_lt_one n)
    have hmer : MeromorphicOn g (sphere (0 : ℂ) |rn n|) :=
      fun x hx => hA.meromorphicOn x (sphere_subset_closedBall hx)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp hmer.circleIntegrable_log_norm
  have hle : ∀ n, ∀ᵐ θ ∂μ, f n θ ≤ Mθ θ := by
    intro n
    filter_upwards [hae] with θ hθ
    simp only [hf, hMθ]
    rw [circleMap_scale]
    exact log_norm_g_le (norm_circleMap_one θ) hθ (rn_pos n) (rn_lt_one n).le
  have hle₁ : ∀ᵐ θ ∂μ, f₁ θ ≤ Mθ θ := by
    filter_upwards [hae] with θ hθ
    have := log_norm_g_le (norm_circleMap_one θ) hθ one_pos le_rfl
    simpa [hf₁, hMθ] using this
  -- the circle averages as integrals over μ
  have havg : ∀ (F : ℂ → ℝ) (R : ℝ), circleAverage F 0 R = (2 * π)⁻¹ * ∫ θ, F (circleMap 0 R θ) ∂μ := by
    intro F R
    rw [circleAverage_def, intervalIntegral.integral_of_le h2π, smul_eq_mul]
  -- Jensen at radius r_n, for n large
  set c : ℕ → ℝ := fun n => ∑ a ∈ S, Real.log (rn n * ‖a‖⁻¹) with hc
  set c₁ : ℝ := ∑ a ∈ S, Real.log ‖a‖⁻¹ with hc₁
  have ha0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha h0; have := hS a ha; rw [h0, g_zero] at this; exact one_ne_zero this
  have hevent : ∀ᶠ n in atTop, ∀ a ∈ S, ‖a‖ < rn n := by
    rw [Filter.eventually_all_finset]
    intro a ha
    exact tendsto_rn.eventually (lt_mem_nhds (hS1 a ha))
  have hJ : ∀ᶠ n in atTop, 2 * π * c n ≤ ∫ θ, f n θ ∂μ := by
    filter_upwards [hevent] with n hn
    have := sum_log_le_circleAverage hS (rn_pos n) (rn_lt_one n) hn
    rw [havg] at this
    have hπ : 0 < 2 * π := by positivity
    simp only [hc, hf]
    rw [inv_mul_eq_div, le_div_iff₀ hπ] at this
    linarith
  have hctend : Tendsto c atTop (𝓝 c₁) := by
    simp only [hc, hc₁]
    apply tendsto_finsetSum
    intro a ha
    have hpos : (0 : ℝ) < 1 * ‖a‖⁻¹ := by
      rw [one_mul]; exact inv_pos.mpr (norm_pos_iff.mpr (ha0 a ha))
    have : Tendsto (fun b => Real.log (rn b * ‖a‖⁻¹)) atTop (𝓝 (Real.log (1 * ‖a‖⁻¹))) :=
      (Real.continuousAt_log hpos.ne').tendsto.comp (tendsto_rn.mul_const ‖a‖⁻¹)
    rwa [one_mul] at this
  set K : ℝ := ∫ θ, Mθ θ ∂μ with hK
  -- Fatou
  set F : ℕ → ℝ → ENNReal := fun n θ => ENNReal.ofReal (Mθ θ - f n θ) with hF
  have hFmeas : ∀ n, Measurable (F n) := by
    intro n
    apply ENNReal.measurable_ofReal.comp
    refine Measurable.sub ?_ (measurable_log_norm_g_circle _)
    exact (Real.measurable_log.comp (measurable_norm.comp
      ((measurable_id.sub measurable_const).comp (continuous_circleMap 0 1).measurable))).const_mul _
      |>.const_sub _
  have hFint : ∀ᶠ n in atTop, ∫⁻ θ, F n θ ∂μ ≤ ENNReal.ofReal (K - 2 * π * c n) := by
    filter_upwards [hJ] with n hn
    simp only [hF]
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun θ => Mθ θ - f n θ) (hMint.sub (hfint n))
      ((hle n).mono fun θ hθ => by simp only [Pi.zero_apply]; linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub hMint (hfint n)]
    linarith
  have hFatou : ∫⁻ θ, ENNReal.ofReal (Mθ θ - f₁ θ) ∂μ ≤ ENNReal.ofReal (K - 2 * π * c₁) := by
    calc ∫⁻ θ, ENNReal.ofReal (Mθ θ - f₁ θ) ∂μ
        ≤ ∫⁻ θ, liminf (fun n => F n θ) atTop ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hae] with θ hθ
          have := le_liminf (norm_circleMap_one θ) hθ
          have e : ∀ n, circleMap 0 (rn n) θ = (rn n : ℂ) * circleMap 0 1 θ :=
            fun n => circleMap_scale _ _
          show ENNReal.ofReal (M (circleMap 0 1 θ) - Real.log ‖g (circleMap 0 1 θ)‖) ≤
            liminf (fun n => ENNReal.ofReal (M (circleMap 0 1 θ) -
              Real.log ‖g (circleMap 0 (rn n) θ)‖)) atTop
          simp only [e]
          exact this
      _ ≤ liminf (fun n => ∫⁻ θ, F n θ ∂μ) atTop := lintegral_liminf_le hFmeas
      _ ≤ liminf (fun n => ENNReal.ofReal (K - 2 * π * c n)) atTop := liminf_le_liminf hFint
      _ = ENNReal.ofReal (K - 2 * π * c₁) := by
          apply Tendsto.liminf_eq
          exact (ENNReal.continuous_ofReal.tendsto _).comp
            (tendsto_const_nhds.sub (hctend.const_mul (2 * π)))
  -- integrability of M − f₁, hence of f₁
  have hnn : 0 ≤ᵐ[μ] fun θ => Mθ θ - f₁ θ := hle₁.mono fun θ hθ => by
    simp only [Pi.zero_apply]; linarith
  have hmeas₁ : AEMeasurable (fun θ => ENNReal.ofReal (Mθ θ - f₁ θ)) μ := by
    apply (ENNReal.measurable_ofReal.comp _).aemeasurable
    refine Measurable.sub ?_ (measurable_log_norm_g_circle 1)
    exact (Real.measurable_log.comp (measurable_norm.comp
      ((measurable_id.sub measurable_const).comp (continuous_circleMap 0 1).measurable))).const_mul _
      |>.const_sub _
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
  -- K − 2π c₁ ≥ 0
  have hKc : 0 ≤ K - 2 * π * c₁ := by
    have hlim : Tendsto (fun n => K - 2 * π * c n) atTop (𝓝 (K - 2 * π * c₁)) :=
      tendsto_const_nhds.sub (hctend.const_mul (2 * π))
    apply ge_of_tendsto hlim
    filter_upwards [hJ] with n hn
    have : ∫ θ, f n θ ∂μ ≤ K := integral_mono_ae (hfint n) hMint (hle n)
    linarith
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

end LeanClassics.BSY
