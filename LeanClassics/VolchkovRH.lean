/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolchkovRH.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**Volchkov's criterion, the direction RH ⇒ equality.**

Volchkov (1995): RH holds if and only if
  ∫₀^∞ ∫_{1/2}^∞ (1 − 12t²)/(1 + 4t²)³ · log|ζ(σ + it)| dσ dt = π(3 − γ)/32.
This file proves: under RH the integral equals π(3 − γ)/32.

Assembly: Fubini on (1/2, ∞) × ℝ (`integrable_gV`), the t ↦ −t symmetry, and for a.e. σ
  ∫ k(t) log|ζ(σ + it)| dt = (π/16) Re (R′/R)′(σ + 1/2) + π/(4(2|σ − 1| + 1)²)
(`integral_volK_log_norm_R`, `integral_volK_log_norm`); then ∫_{σ>1/2} of the first term is −πγ/16
(`integral_deriv_logDeriv_R`) and of the second 3π/16.
-/
import LeanClassics.VolBound

open Complex Real Set Filter MeasureTheory Topology

noncomputable section

namespace LeanClassics.Volchkov

open LeanClassics.BSY

/-- Volchkov's double integral ∫₀^∞ ∫_{1/2}^∞ k(t) log|ζ(σ + it)| dσ dt. -/
def volchkovIntegral : ℝ :=
  ∫ t in Ioi (0 : ℝ), ∫ σ in Ioi (1 / 2 : ℝ), volK t * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖

/-- j(σ) = π/(4(2|σ − 1| + 1)²). -/
def jσ (σ : ℝ) : ℝ := π / (4 * (2 * |σ - 1| + 1) ^ 2)

/-- ∫_{σ > 1/2} π/(4(2|σ − 1| + 1)²) dσ = 3π/16. -/
lemma integrableOn_jσ_and_integral :
    IntegrableOn jσ (Ioi (1 / 2)) ∧ ∫ σ in Ioi (1 / 2 : ℝ), jσ σ = 3 * π / 16 := by
  -- the piece σ > 1
  have hd1 : ∀ σ ∈ Ioi (1 : ℝ), HasDerivAt (fun σ : ℝ => -π / (8 * (2 * σ - 1)))
      (π / (4 * (2 * σ - 1) ^ 2)) σ := by
    intro σ hσ
    simp only [mem_Ioi] at hσ
    have h0 : (8 : ℝ) * (2 * σ - 1) ≠ 0 := by
      have : 0 < 2 * σ - 1 := by linarith
      positivity
    have := (((hasDerivAt_id' σ).const_mul 2).sub_const 1 |>.const_mul 8).inv h0 |>.const_mul (-π)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · have : 2 * σ - 1 ≠ 0 := by linarith
      field_simp; ring
    · simp only [div_eq_mul_inv, Pi.inv_apply]
  have hc1 : ContinuousWithinAt (fun σ : ℝ => -π / (8 * (2 * σ - 1))) (Ici 1) 1 := by
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    norm_num
  have hpos1 : ∀ σ ∈ Ioi (1 : ℝ), 0 ≤ π / (4 * (2 * σ - 1) ^ 2) := fun σ _ => by positivity
  have hlim1 : Tendsto (fun σ : ℝ => -π / (8 * (2 * σ - 1))) atTop (𝓝 0) := by
    have h : Tendsto (fun σ : ℝ => 8 * (2 * σ - 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop (by norm_num))).const_mul_atTop
        (by norm_num)
    have h2 := h.inv_tendsto_atTop.const_mul (-π)
    rw [mul_zero] at h2
    exact h2.congr fun σ => by simp only [Pi.inv_apply, div_eq_mul_inv]
  have hI1 := integrableOn_Ioi_deriv_of_nonneg hc1 hd1 hpos1 hlim1
  have hV1 := integral_Ioi_of_hasDerivAt_of_nonneg hc1 hd1 hpos1 hlim1
  have heq1 : EqOn jσ (fun σ => π / (4 * (2 * σ - 1) ^ 2)) (Ioi 1) := by
    intro σ hσ
    simp only [mem_Ioi] at hσ
    simp only [jσ, abs_of_pos (sub_pos.mpr hσ)]; ring_nf
  -- the piece 1/2 < σ ≤ 1
  have hd2 : ∀ σ ∈ uIcc (1 / 2 : ℝ) 1, HasDerivAt (fun σ : ℝ => π / (8 * (3 - 2 * σ)))
      (π / (4 * (3 - 2 * σ) ^ 2)) σ := by
    intro σ hσ
    rw [uIcc_of_le (by norm_num)] at hσ
    have h0 : (8 : ℝ) * (3 - 2 * σ) ≠ 0 := by
      have : 0 < 3 - 2 * σ := by linarith [hσ.2]
      positivity
    have := ((((hasDerivAt_id' σ).const_mul 2).const_sub 3).const_mul 8).inv h0 |>.const_mul π
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    · have : 3 - 2 * σ ≠ 0 := by linarith [hσ.2]
      field_simp; ring
    · simp only [div_eq_mul_inv, Pi.inv_apply]
  have hcont2 : ContinuousOn (fun σ : ℝ => π / (4 * (3 - 2 * σ) ^ 2)) (uIcc (1 / 2) 1) := by
    rw [uIcc_of_le (by norm_num)]
    intro σ hσ
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div continuousAt_const (by fun_prop)
    have : 0 < 3 - 2 * σ := by linarith [hσ.2]
    positivity
  have hII2 := hcont2.intervalIntegrable (μ := volume)
  have hV2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hII2
  have hI2 : IntegrableOn (fun σ : ℝ => π / (4 * (3 - 2 * σ) ^ 2)) (Ioc (1 / 2) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hII2
  have heq2 : EqOn jσ (fun σ => π / (4 * (3 - 2 * σ) ^ 2)) (Ioc (1 / 2) 1) := by
    intro σ hσ
    simp only [jσ, abs_of_nonpos (sub_nonpos.mpr hσ.2)]; ring_nf
  have hunion : Ioc (1 / 2 : ℝ) 1 ∪ Ioi 1 = Ioi (1 / 2) := Ioc_union_Ioi_eq_Ioi (by norm_num)
  have hJ1 : IntegrableOn jσ (Ioi 1) := hI1.congr_fun heq1.symm measurableSet_Ioi
  have hJ2 : IntegrableOn jσ (Ioc (1 / 2) 1) := hI2.congr_fun heq2.symm measurableSet_Ioc
  refine ⟨hunion ▸ hJ2.union hJ1, ?_⟩
  rw [← hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hJ2 hJ1,
    setIntegral_congr_fun measurableSet_Ioi heq1, setIntegral_congr_fun measurableSet_Ioc heq2,
    hV1, ← intervalIntegral.integral_of_le (by norm_num), hV2]
  norm_num
  ring

lemma volK_neg (t : ℝ) : volK (-t) = volK t := by simp [volK]

lemma norm_zeta_neg (σ t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + ((-t : ℝ) : ℂ) * I)‖ = ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  have e : (σ : ℂ) + ((-t : ℝ) : ℂ) * I = (starRingEnd ℂ) ((σ : ℂ) + t * I) := by
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [e, riemannZeta_conj, Complex.norm_conj]

/-- **Volchkov's criterion, RH ⇒ equality.** -/
theorem volchkovIntegral_of_riemannHypothesis (hRH : RiemannHypothesis) :
    volchkovIntegral = π * (3 - Real.eulerMascheroniConstant) / 32 := by
  set μ : Measure ℝ := volume.restrict (Ioi (1 / 2 : ℝ)) with hμ
  have hI := integrable_gV hRH
  -- inner integral in measurable form
  have hne1 : ∀ σ t : ℝ, t ≠ 0 → (σ : ℂ) + t * I ≠ 1 := by
    intro σ t ht h; have := congrArg Complex.im h; simp at this; exact ht this
  set Gt : ℝ → ℝ := fun t => ∫ σ, gV σ t ∂μ with hGt
  have hin : ∀ t : ℝ, t ≠ 0 →
      ∫ σ in Ioi (1 / 2 : ℝ), volK t * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ = Gt t := by
    intro t ht
    exact setIntegral_congr_fun measurableSet_Ioi fun σ hσ => (gV_eq hRH hσ (hne1 σ t ht)).symm
  have hsym : ∀ t : ℝ, t ≠ 0 → Gt (-t) = Gt t := by
    intro t ht
    rw [← hin t ht, ← hin (-t) (neg_ne_zero.mpr ht)]
    congr 1; funext σ
    rw [volK_neg, ← norm_zeta_neg σ t]
  have hGint : Integrable Gt := by
    have := hI.integral_prod_right
    simpa only [Function.uncurry_apply_pair] using this
  have haet : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  -- ∫ Gt = 2 ∫_{t > 0} Gt
  have hsplit : ∫ t, Gt t = 2 * ∫ t in Ioi (0 : ℝ), Gt t := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hGint.integrableOn
        hGint.integrableOn]
    have hneg : ∫ t in Iic (0 : ℝ), Gt t = ∫ t in Iic (0 : ℝ), Gt (-t) := by
      refine setIntegral_congr_ae measurableSet_Iic ?_
      filter_upwards [haet] with t ht _
      exact (hsym t ht).symm
    rw [hneg, integral_comp_neg_Iic, neg_zero]
    ring
  -- the Volchkov integral is ∫_{t > 0} Gt
  have hV : volchkovIntegral = ∫ t in Ioi (0 : ℝ), Gt t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => hin t (ne_of_gt ht)
  -- Fubini
  have hswap : ∫ t, Gt t = ∫ σ, (∫ t, gV σ t) ∂μ := (integral_integral_swap hI).symm
  -- the inner t-integral, for a.e. σ
  have hinner : ∀ σ : ℝ, 1 / 2 < σ → σ ≠ 1 → σ ≠ 3 / 2 →
      ∫ t, gV σ t = π / 16 * (deriv (logDeriv riemannZeta₁) (((σ + 1 / 2 : ℝ) : ℂ))).re + jσ σ := by
    intro σ hσ hσ1 hσ3
    obtain ⟨hR1, hR2⟩ := integral_volK_log_norm_R hRH hσ
    have hx : σ - 1 ≠ 0 := sub_ne_zero.mpr hσ1
    have hd : 4 * (σ - 1) ^ 2 - 1 ≠ 0 := by
      intro h
      have : (2 * σ - 1) * (2 * σ - 3) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · exact hσ3 (by linarith)
    have e : (fun t => gV σ t) = fun t => volK t * Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖
        - volK t * Real.log ‖((σ - 1 : ℝ) : ℂ) + t * I‖ := by
      funext t; simp only [gV]; push_cast; ring_nf
    rw [e, integral_sub hR1 (integrable_volK_log_norm hx), hR2, integral_volK_log_norm hx hd, jσ]
    ring
  obtain ⟨hjint, hjval⟩ := integrableOn_jσ_and_integral
  have haeσ : ∀ᵐ σ ∂μ, ∫ t, gV σ t
      = π / 16 * (deriv (logDeriv riemannZeta₁) (((σ + 1 / 2 : ℝ) : ℂ))).re + jσ σ := by
    have h1 : ∀ᵐ σ ∂μ, 1 / 2 < σ := ae_restrict_mem measurableSet_Ioi
    have h2 : ∀ᵐ σ ∂μ, σ ≠ 1 := ae_restrict_of_ae (by rw [ae_iff]; simp)
    have h3 : ∀ᵐ σ ∂μ, σ ≠ 3 / 2 := ae_restrict_of_ae (by rw [ae_iff]; simp)
    filter_upwards [h1, h2, h3] with σ a b c using hinner σ a b c
  have hFint : Integrable (fun σ => ∫ t, gV σ t) μ := by
    have := hI.integral_prod_left
    simpa only [Function.uncurry_apply_pair] using this
  -- integrability of the derivative term
  have hDint : IntegrableOn (fun σ : ℝ => (deriv (logDeriv riemannZeta₁) (((σ + 1 / 2 : ℝ) : ℂ))).re)
      (Ioi (1 / 2)) := by
    have h := (hFint.sub hjint).const_mul (16 / π)
    refine h.congr ?_
    filter_upwards [haeσ] with σ hσ
    simp only [Pi.sub_apply]
    rw [hσ]; field_simp; ring
  have hDval := integral_deriv_logDeriv_R hRH hDint
  have htot : ∫ σ, (∫ t, gV σ t) ∂μ = π / 16 * (-Real.eulerMascheroniConstant) + 3 * π / 16 := by
    rw [integral_congr_ae haeσ, integral_add (hDint.const_mul _) hjint, integral_const_mul,
      hDval, hjval]
  rw [hV]
  have := hsplit.symm.trans (hswap.trans htot)
  linarith

end LeanClassics.Volchkov
