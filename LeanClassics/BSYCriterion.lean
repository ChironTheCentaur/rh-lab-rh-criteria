/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BSYCriterion.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
The Balazard–Saias–Yor integral over the critical line: integrability, the identity with the boundary
circle average, the lower bound by the zeros off the line, and "integral ≤ 0 ⇒ RH".

  I := (1/2π) ∫_ℝ log|ζ(1/2 + it)| / (1/4 + t²) dt   (= (1/2π) ∫_{Re s = 1/2} log|ζ(s)| / |s|² |ds|).

Proved here, unconditionally:
* `integrable_bsy`: the integrand is Lebesgue integrable on ℝ;
* `bsy_eq_circleAverage`: I = circleAverage (log‖g‖) 0 1, the Jensen average on the unit circle;
* `sum_le_bsy`: ∑_{ρ ∈ S} log(|ρ| / |ρ − 1|) ≤ I for every finite set S of distinct zeros of ζ with
  Re ρ > 1/2 (each term is > 0);
* `riemannHypothesis_of_bsy_nonpos`: I ≤ 0 ⇒ RH; with RH ⇒ I = 0 this would be the BSY criterion.
NOT proved here: RH ⇒ I = 0 (equivalently, equality in Fatou's lemma; BSY prove the identity
I = ∑_{Re ρ > 1/2} log|ρ/(1 − ρ)| with multiplicity).
-/
import LeanClassics.BSYBoundary

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.BSY

/-- The BSY integrand on the critical line. -/
def bsyIntegrand (t : ℝ) : ℝ := Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2)

lemma line_ne_one (t : ℝ) : (1 / 2 + (t : ℂ) * I) ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The zeros of ζ on the critical line form a null set (they are zeros of the entire function
(s − 1)ζ(s), which is not identically zero, so they are countable). -/
lemma ae_zeta_line_ne_zero : ∀ᵐ t : ℝ, riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0 := by
  have hA : AnalyticOnNhd ℂ riemannZeta₁ univ :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  have hcod := hA.preimage_zero_mem_codiscrete (x := 1) (by simp)
  have hdisc : IsDiscrete (riemannZeta₁ ⁻¹' {0}) := by
    have h0 := isDiscrete_of_codiscreteWithin (U := univ) (s := riemannZeta₁ ⁻¹' {0}) hcod
    rwa [Set.inter_univ] at h0
  have hcount : (riemannZeta₁ ⁻¹' {0}).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
  have hinj : Function.Injective (fun t : ℝ => (1 / 2 + (t : ℂ) * I)) := by
    intro a b h
    have := congrArg Complex.im h
    simpa using this
  have hcount' : ((fun t : ℝ => (1 / 2 + (t : ℂ) * I)) ⁻¹' (riemannZeta₁ ⁻¹' {0})).Countable :=
    hcount.preimage hinj
  rw [ae_iff]
  refine measure_mono_null ?_ (hcount'.measure_zero volume)
  intro t ht
  simp only [mem_ofPred_eq, not_not] at ht
  simp only [mem_preimage, mem_singleton_iff]
  rw [riemannZeta_eq_inv_sub_mul (line_ne_one t)] at ht
  rcases mul_eq_zero.mp ht with h | h
  · exact absurd (inv_eq_zero.mp h) (sub_ne_zero.mpr (line_ne_one t))
  · exact h

/-- On the unit circle, log‖toS w − 1‖ = −log‖w − 1‖. -/
lemma log_norm_toS_sub_one {w : ℂ} (hw : w ∈ sphere (0 : ℂ) |1|) :
    Real.log ‖toS w - 1‖ = -Real.log ‖w - 1‖ := by
  rw [mem_sphere, dist_zero_right, abs_one] at hw
  rcases eq_or_ne w 1 with rfl | hw1
  · simp [toS]
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have : toS w - 1 = w / (1 - w) := by
    rw [toS]; field_simp; ring
  rw [this, norm_div, hw, Real.log_div one_ne_zero (norm_ne_zero_iff.mpr h1), Real.log_one,
    zero_sub, norm_sub_rev]

lemma circleIntegrable_log_toS_sub_one :
    CircleIntegrable (fun w => Real.log ‖toS w - 1‖) 0 1 := by
  rw [circleIntegrable_congr (f₂ := fun w => -Real.log ‖w - 1‖) (fun w hw => log_norm_toS_sub_one hw)]
  exact (circleIntegrable_log_norm_sub_const (a := (1 : ℂ)) (c := 0) 1).neg

lemma circleAverage_log_toS_sub_one :
    circleAverage (fun w => Real.log ‖toS w - 1‖) 0 1 = 0 := by
  rw [circleAverage_congr_sphere (f₂ := fun w => -Real.log ‖w - 1‖)
    (fun w hw => log_norm_toS_sub_one hw)]
  have h := circleAverage_log_norm_sub_const₁ (a := (1 : ℂ)) (by simp)
  rw [circleAverage_def] at h ⊢
  rw [intervalIntegral.integral_neg, smul_neg, h, neg_zero]

lemma log_norm_g_toS (w : ℂ) : Real.log ‖riemannZeta₁ (toS w)‖ = Real.log ‖g w‖ := rfl

/-- a.e. on ℝ, the BSY integrand is the difference of the two pulled-back integrands. -/
lemma bsyIntegrand_ae :
    (fun t : ℝ => Real.log ‖riemannZeta₁ (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2)
        - Real.log ‖(1 / 2 + (t : ℂ) * I) - 1‖ / (1 / 4 + t ^ 2)) =ᵐ[volume] bsyIntegrand := by
  filter_upwards [ae_zeta_line_ne_zero] with t ht
  have h1 := line_ne_one t
  have hs1 : (1 / 2 + (t : ℂ) * I) - 1 ≠ 0 := sub_ne_zero.mpr h1
  have : riemannZeta₁ (1 / 2 + (t : ℂ) * I) = ((1 / 2 + (t : ℂ) * I) - 1) * riemannZeta (1 / 2 + (t : ℂ) * I) := by
    rw [riemannZeta_eq_inv_sub_mul h1, ← mul_assoc, mul_inv_cancel₀ hs1, one_mul]
  rw [this, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hs1) (norm_ne_zero_iff.mpr ht), bsyIntegrand]
  ring

lemma integrable_part₁ :
    Integrable (fun t : ℝ => Real.log ‖riemannZeta₁ (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2)) :=
  (integrable_line_iff (fun s => Real.log ‖riemannZeta₁ s‖)).mpr
    (circleIntegrable_and_sum_le ∅ (by simp) (by simp)).1

lemma integrable_part₂ :
    Integrable (fun t : ℝ => Real.log ‖(1 / 2 + (t : ℂ) * I) - 1‖ / (1 / 4 + t ^ 2)) :=
  (integrable_line_iff (fun s => Real.log ‖s - 1‖)).mpr circleIntegrable_log_toS_sub_one

/-- **The BSY integrand is integrable on ℝ.** -/
theorem integrable_bsy : Integrable bsyIntegrand :=
  (integrable_part₁.sub integrable_part₂).congr bsyIntegrand_ae

/-- **The BSY integral is the Jensen average of log‖g‖ on the unit circle.** -/
theorem bsy_eq_circleAverage :
    (2 * π)⁻¹ * ∫ t, bsyIntegrand t = circleAverage (fun w => Real.log ‖g w‖) 0 1 := by
  rw [← integral_congr_ae bsyIntegrand_ae, integral_sub integrable_part₁ integrable_part₂,
    line_integral_eq (fun s => Real.log ‖riemannZeta₁ s‖),
    line_integral_eq (fun s => Real.log ‖s - 1‖), circleAverage_log_toS_sub_one]
  have hπ : (2 * π) ≠ 0 := by positivity
  simp only [mul_zero, sub_zero]
  rw [← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
  rfl

/-- **Lower bound by the zeros off the line.** For every finite set S of zeros of ζ with Re ρ > 1/2,
∑_{ρ ∈ S} log(‖ρ‖/‖ρ − 1‖) ≤ (1/2π) ∫ log‖ζ(1/2 + it)‖ / (1/4 + t²) dt. -/
theorem sum_le_bsy (S : Finset ℂ) (hS : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 1 / 2 < ρ.re) :
    ∑ ρ ∈ S, Real.log (‖ρ‖ / ‖ρ - 1‖) ≤ (2 * π)⁻¹ * ∫ t, bsyIntegrand t := by
  rw [bsy_eq_circleAverage]
  have hρ1 : ∀ ρ ∈ S, ρ ≠ 1 := by
    intro ρ hρ h; rw [h] at hρ; exact riemannZeta_one_ne_zero (hS 1 hρ).1
  have hρ0 : ∀ ρ ∈ S, ρ ≠ 0 := by
    intro ρ hρ h; have := (hS ρ hρ).2; rw [h, zero_re] at this; norm_num at this
  set T : Finset ℂ := S.image (fun ρ => 1 - ρ⁻¹) with hT
  have hinj : Set.InjOn (fun ρ : ℂ => 1 - ρ⁻¹) S := by
    intro a _ b _ h
    simpa using h
  have hT0 : ∀ a ∈ T, g a = 0 := by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_, hsa⟩ := exists_toS (hS ρ hρ).2
    rw [g_eq (by rw [hsa]; exact hρ1 ρ hρ), hsa, (hS ρ hρ).1, mul_zero]
  have hT1 : ∀ a ∈ T, ‖a‖ < 1 := by
    intro a ha
    obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp ha
    exact (exists_toS (hS ρ hρ).2).1
  have h := (circleIntegrable_and_sum_le T hT0 hT1).2
  rw [hT, Finset.sum_image hinj] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun ρ hρ => ?_)) h
  have h0 := hρ0 ρ hρ
  have : 1 - ρ⁻¹ = (ρ - 1) / ρ := by field_simp
  rw [this, norm_div, inv_div]

/-- **One direction of the Balazard–Saias–Yor criterion.** If the BSY integral is ≤ 0, then RH. -/
theorem riemannHypothesis_of_bsy_nonpos (h : ∫ t, bsyIntegrand t ≤ 0) : RiemannHypothesis := by
  apply Psi.rh_of_no_zeros
  intro ρ hρ hρ1 hz
  have hle := sum_le_bsy {ρ} (by
    intro x hx; rw [Finset.mem_singleton] at hx; subst hx; exact ⟨hz, hρ⟩)
  rw [Finset.sum_singleton] at hle
  have hρ0 : ρ ≠ 0 := by intro h0; rw [h0, zero_re] at hρ; norm_num at hρ
  have hlt : ‖ρ - 1‖ < ‖ρ‖ := by
    have key : ‖ρ - 1‖ ^ 2 < ‖ρ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key
  have hpos : 0 < Real.log (‖ρ‖ / ‖ρ - 1‖) := by
    apply Real.log_pos
    rw [one_lt_div (norm_pos_iff.mpr (sub_ne_zero.mpr hρ1))]; exact hlt
  have hπ : 0 < (2 * π)⁻¹ := by positivity
  nlinarith

end LeanClassics.BSY
