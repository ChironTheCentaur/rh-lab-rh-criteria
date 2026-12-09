/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolGamma.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Volchkov's criterion, step 4: integrating the per-line identity over c.
With L = R′/R (R = `riemannZeta₁`), the function c ↦ Re L(c + 1/2) has derivative Re L′(c + 1/2),
equals Re L(1) = R′(1) = γ at c = 1/2 (`deriv_riemannZeta₁_one`), and tends to 0 as c → ∞
(L(s) = 1/(s − 1) + ζ′/ζ(s) and ζ′/ζ = −L(Λ, ·) → −Λ(1) = 0). Hence, given integrability,
  ∫_{c > 1/2} Re L′(c + 1/2) dc = −γ.
-/
import LeanClassics.VolJ

open Complex Real Set Filter MeasureTheory Topology

noncomputable section

namespace LeanClassics.Volchkov

open LeanClassics.BSY

lemma differentiableAt_logDeriv_R {s : ℂ} (h0 : riemannZeta₁ s ≠ 0) :
    DifferentiableAt ℂ (logDeriv riemannZeta₁) s := by
  have hdF : DifferentiableAt ℂ (deriv riemannZeta₁) s :=
    ((differentiable_riemannZeta₁.differentiableOn.deriv isOpen_univ) s (mem_univ _)).differentiableAt
      (isOpen_univ.mem_nhds (mem_univ _))
  have : logDeriv riemannZeta₁ = fun z => deriv riemannZeta₁ z / riemannZeta₁ z := by
    funext z; rw [logDeriv_apply]
  rw [this]; exact hdF.div (differentiable_riemannZeta₁ s) h0

lemma logDeriv_R_one : logDeriv riemannZeta₁ 1 = (Real.eulerMascheroniConstant : ℂ) := by
  rw [logDeriv_apply, deriv_riemannZeta₁_one, riemannZeta₁_one, div_one]

/-- L(s) = 1/(s − 1) + ζ′(s)/ζ(s) for Re s > 1. -/
lemma logDeriv_R_eq {s : ℂ} (hs : 1 < s.re) :
    logDeriv riemannZeta₁ s = 1 / (s - 1) + deriv riemannZeta s / riemannZeta s := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have heq : riemannZeta₁ =ᶠ[𝓝 s] fun z => (z - 1) * riemannZeta z := by
    filter_upwards [isOpen_ne.mem_nhds hs1] with z hz1
    rw [riemannZeta_eq_inv_sub_mul hz1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz1), one_mul]
  have hd : HasDerivAt (fun z => (z - 1) * riemannZeta z)
      (1 * riemannZeta s + (s - 1) * deriv riemannZeta s) s :=
    ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs1).hasDerivAt
  rw [logDeriv_apply, heq.deriv_eq, hd.deriv, heq.eq_of_nhds]
  field_simp

lemma tendsto_zeta_logDeriv_atTop :
    Tendsto (fun x : ℝ => deriv riemannZeta x / riemannZeta x) atTop (𝓝 0) := by
  have habs : LSeries.abscissaOfAbsConv (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) < ⊤ :=
    lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num))) (by simp)
  have h := LSeries.tendsto_atTop habs
  simp only [ArithmeticFunction.vonMangoldt_apply_one, ofReal_zero] at h
  have h' := h.neg
  rw [neg_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 1] with x hx
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hx)]
  ring

lemma tendsto_re_logDeriv_R :
    Tendsto (fun c : ℝ => (logDeriv riemannZeta₁ ((c + 1 / 2 : ℝ) : ℂ)).re) atTop (𝓝 0) := by
  have h1 : Tendsto (fun c : ℝ => c + 1 / 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  have hinv : Tendsto (fun x : ℝ => ((1 / ((x : ℂ) - 1)) : ℂ)) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => (x - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have := (Complex.continuous_ofReal.tendsto 0).comp this
    simpa [one_div, Function.comp_def] using this
  have hsum := (hinv.add tendsto_zeta_logDeriv_atTop).comp h1
  rw [add_zero] at hsum
  have hre := (Complex.continuous_re.tendsto 0).comp hsum
  rw [Complex.zero_re] at hre
  apply hre.congr'
  filter_upwards [eventually_gt_atTop (1 / 2 : ℝ)] with c hc
  simp only [Function.comp_def]
  rw [logDeriv_R_eq (by simp; linarith)]

/-- **FTC**: under RH, given integrability, ∫_{c > 1/2} Re L′(c + 1/2) dc = −γ. -/
theorem integral_deriv_logDeriv_R (hRH : RiemannHypothesis)
    (hint : IntegrableOn (fun c : ℝ => (deriv (logDeriv riemannZeta₁) ((c + 1 / 2 : ℝ) : ℂ)).re)
      (Ioi (1 / 2))) :
    ∫ c in Ioi (1 / 2 : ℝ), (deriv (logDeriv riemannZeta₁) ((c + 1 / 2 : ℝ) : ℂ)).re = -Real.eulerMascheroniConstant := by
  have hne : ∀ c : ℝ, 0 < c → riemannZeta₁ ((c + 1 / 2 : ℝ) : ℂ) ≠ 0 := fun c hc =>
    R_ne_zero_of_RH hRH (by simp; linarith)
  have hder : ∀ c : ℝ, 0 < c → HasDerivAt (fun c : ℝ => (logDeriv riemannZeta₁ ((c + 1 / 2 : ℝ) : ℂ)).re)
      ((deriv (logDeriv riemannZeta₁) ((c + 1 / 2 : ℝ) : ℂ)).re) c := by
    intro c hc
    have h1 : HasDerivAt (logDeriv riemannZeta₁) (deriv (logDeriv riemannZeta₁) ((c + 1 / 2 : ℝ) : ℂ))
        ((fun z : ℂ => z + 1 / 2) (c : ℂ)) := by
      simp only [ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat] at hne ⊢
      exact (differentiableAt_logDeriv_R (by simpa using hne c hc)).hasDerivAt
    have h2 : HasDerivAt (fun z : ℂ => z + 1 / 2) 1 (c : ℂ) := (hasDerivAt_id _).add_const _
    have h3 := (HasDerivAt.comp (h := fun z : ℂ => z + 1 / 2) _ h1 h2).real_of_complex
    simp only [mul_one, Function.comp_def] at h3
    convert h3 using 2; push_cast; ring_nf
  have hcont : ContinuousWithinAt (fun c : ℝ => (logDeriv riemannZeta₁ ((c + 1 / 2 : ℝ) : ℂ)).re)
      (Ici (1 / 2)) (1 / 2) :=
    (hder (1 / 2) (by norm_num)).continuousAt.continuousWithinAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun c hc => hder c (by
    simp only [mem_Ioi] at hc; linarith)) hint tendsto_re_logDeriv_R]
  norm_num [logDeriv_R_one]

end LeanClassics.Volchkov
