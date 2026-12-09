/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BSYLine.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Change of variables between the unit circle and the critical line, for the Balazard–Saias–Yor
criterion.

With s = toS w = 1/(1 − w), the point w = e^{2iu} (0 < u < π) of the unit circle goes to
s = 1/2 + i t with t = ψ(u) = cot(u)/2, and |ds|/|s|² = dθ on the circle (θ = 2u). So for any H,
  ∫_ℝ H(1/2 + it) / (1/4 + t²) dt = 2π · circleAverage (H ∘ toS) 0 1,
with the left side integrable iff H ∘ toS is circle integrable on the unit circle.
-/
import LeanClassics.BSYJensen

open Complex Real Set Filter MeasureTheory

noncomputable section

namespace LeanClassics.BSY

/-- t = cot(u)/2, the height on the critical line of the image of e^{2iu}. -/
def ψ (u : ℝ) : ℝ := Real.cos u / (2 * Real.sin u)

/-- −1/(2 sin² u), the derivative of `ψ`. -/
def ψ' (u : ℝ) : ℝ := -1 / (2 * Real.sin u ^ 2)

lemma sin_pos_of_mem {u : ℝ} (hu : u ∈ Ioo 0 π) : 0 < Real.sin u :=
  Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2

lemma hasDerivAt_ψ {u : ℝ} (hu : Real.sin u ≠ 0) : HasDerivAt ψ (ψ' u) u := by
  have h := (Real.hasDerivAt_cos u).div ((Real.hasDerivAt_sin u).const_mul 2)
    (mul_ne_zero two_ne_zero hu)
  refine h.congr_deriv ?_
  unfold ψ'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-4 * Real.sin u ^ 2 : ℝ) * Real.sin_sq_add_cos_sq u

lemma ψ'_neg {u : ℝ} (hu : Real.sin u ≠ 0) : ψ' u < 0 := by
  unfold ψ'
  have : 0 < 2 * Real.sin u ^ 2 := by positivity
  exact div_neg_of_neg_of_pos (by norm_num) this

lemma strictAntiOn_ψ : StrictAntiOn ψ (Ioo 0 π) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 π)
  · intro u hu
    exact (hasDerivAt_ψ (sin_pos_of_mem hu).ne').continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(hasDerivAt_ψ (sin_pos_of_mem hu).ne').deriv]
    exact ψ'_neg (sin_pos_of_mem hu).ne'

lemma image_ψ : ψ '' Ioo 0 π = univ := by
  refine eq_univ_of_forall fun t => ⟨π / 2 - Real.arctan (2 * t), ⟨?_, ?_⟩, ?_⟩
  · linarith [Real.arctan_lt_pi_div_two (2 * t)]
  · linarith [Real.neg_pi_div_two_lt_arctan (2 * t)]
  · unfold ψ
    rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    have hc : 0 < Real.cos (Real.arctan (2 * t)) := Real.cos_arctan_pos _
    have := Real.tan_arctan (2 * t)
    rw [Real.tan_eq_sin_div_cos] at this
    field_simp
    field_simp at this
    linarith

/-- The point e^{2iu} of the unit circle goes to 1/2 + iψ(u) on the critical line. -/
lemma toS_circleMap {u : ℝ} (hu : Real.sin u ≠ 0) :
    toS (circleMap 0 1 (2 * u)) = 1 / 2 + (ψ u : ℂ) * I := by
  have hs : Complex.sin (u : ℂ) ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hu
  have hw : circleMap 0 1 (2 * u) = (Complex.cos u + Complex.sin u * I) ^ 2 := by
    rw [circleMap]
    simp only [zero_add, Complex.ofReal_one, one_mul]
    rw [← Complex.exp_mul_I, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hψ : (ψ u : ℂ) = Complex.cos u / (2 * Complex.sin u) := by
    unfold ψ; push_cast; rfl
  rw [toS, hw, hψ]
  apply inv_eq_of_mul_eq_one_left
  have h1 := Complex.cos_sq_add_sin_sq (u : ℂ)
  field_simp
  ring_nf
  rw [Complex.I_sq, show I ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
  linear_combination (Complex.sin u - Complex.cos u * I) * h1

lemma weight_ψ {u : ℝ} (hu : Real.sin u ≠ 0) :
    |ψ' u| * (1 / 4 + ψ u ^ 2)⁻¹ = 2 := by
  unfold ψ ψ'
  have h2 : 0 < Real.sin u ^ 2 := by positivity
  rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) (by positivity))]
  have : 1 / 4 + (Real.cos u / (2 * Real.sin u)) ^ 2 = 1 / (4 * Real.sin u ^ 2) := by
    field_simp
    linear_combination 4 * Real.sin_sq_add_cos_sq u
  rw [this]
  field_simp
  ring

/-- The line integrand, pulled back to `(0, π)`. -/
lemma line_pullback (H : ℂ → ℝ) {u : ℝ} (hu : u ∈ Ioo 0 π) :
    |ψ' u| • (H (1 / 2 + (ψ u : ℂ) * I) / (1 / 4 + ψ u ^ 2))
      = 2 * H (toS (circleMap 0 1 (2 * u))) := by
  have hs := (sin_pos_of_mem hu).ne'
  rw [toS_circleMap hs, smul_eq_mul, div_eq_mul_inv, mul_comm (H _), ← mul_assoc, weight_ψ hs]

lemma injOn_ψ : InjOn ψ (Ioo 0 π) := strictAntiOn_ψ.injOn

lemma hasDerivWithinAt_ψ : ∀ u ∈ Ioo 0 π, HasDerivWithinAt ψ (ψ' u) (Ioo 0 π) u :=
  fun _ hu => (hasDerivAt_ψ (sin_pos_of_mem hu).ne').hasDerivWithinAt

/-- The circle integral as an integral over `u ∈ (0, π)` with θ = 2u. -/
lemma circle_eq_Ioo (F : ℂ → ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 1 θ)
      = ∫ u in Ioo 0 π, 2 * F (circleMap 0 1 (2 * u)) := by
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_comp_mul_left (fun θ => F (circleMap 0 1 θ)) two_ne_zero]
  simp

lemma circleIntegrable_iff_Ioo (F : ℂ → ℝ) :
    CircleIntegrable F 0 1 ↔ IntegrableOn (fun u => 2 * F (circleMap 0 1 (2 * u))) (Ioo 0 π) := by
  rw [CircleIntegrable, ← intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
  · rw [← IntervalIntegrable.comp_mul_left_iff (c := 2) two_ne_zero]
    simp only [zero_div, mul_div_cancel_left₀ π two_ne_zero]
    constructor
    · intro h; exact h.const_mul 2
    · intro h; simpa using h.const_mul (1 / 2)

/-- **Change of variables, integral.** -/
theorem line_integral_eq (H : ℂ → ℝ) :
    ∫ t : ℝ, H (1 / 2 + (t : ℂ) * I) / (1 / 4 + t ^ 2)
      = 2 * π * circleAverage (fun w => H (toS w)) 0 1 := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hasDerivWithinAt_ψ injOn_ψ
    (fun t : ℝ => H (1 / 2 + (t : ℂ) * I) / (1 / 4 + t ^ 2))
  rw [image_ψ, setIntegral_univ] at h
  rw [h, setIntegral_congr_fun measurableSet_Ioo (fun u hu => line_pullback H hu),
    ← circle_eq_Ioo (fun w => H (toS w)), circleAverage_def, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- **Change of variables, integrability.** -/
theorem integrable_line_iff (H : ℂ → ℝ) :
    Integrable (fun t : ℝ => H (1 / 2 + (t : ℂ) * I) / (1 / 4 + t ^ 2))
      ↔ CircleIntegrable (fun w => H (toS w)) 0 1 := by
  rw [← integrableOn_univ, ← image_ψ,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hasDerivWithinAt_ψ injOn_ψ,
    circleIntegrable_iff_Ioo]
  exact integrableOn_congr_fun (fun u hu => line_pullback H hu) measurableSet_Ioo

end LeanClassics.BSY
