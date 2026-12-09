/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SBoundExplicit.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.SBoundPerron
import LeanClassics.ZetaPartialFractions

/-!
# The explicit formula behind Selberg's bound for `S(T)`

`D(z) := F(z) − F(z + 2)` with `F = −ζ′/ζ`. Hadamard's partial fractions for `ζ′/ζ`
(`ZeroSum.hasSum_logDeriv_riemannZeta`) and `Γℝ(z + 2) = Γℝ(z)·z/(2π)` give, for `Re z > 0`, `z ≠ 1`,
`ζ(z) ≠ 0`,

  `D(z) = 1/(z−1) − 1/(z+1) − 1/(z+2) − ∑_ρ m_ρ (1/(z−ρ) − 1/(z+2−ρ))`   (absolutely convergent).
-/

open Complex Set MeasureTheory Filter Topology Asymptotics

noncomputable section

namespace LeanClassics.SBound

open LeanClassics.ZeroSum

instance : Countable StripZero := carrier_countable.to_subtype

/-- Multiplicity of a strip zero. -/
abbrev mult (ρ : StripZero) : ℂ := ((analyticOrderAt riemannZeta ρ.1).toNat : ℂ)

lemma differentiableAt_Gammaℝ {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ Gammaℝ z := by
  have h := (differentiable_Gammaℝ_inv z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
  have e : (fun s => (Gammaℝ s)⁻¹)⁻¹ = Gammaℝ := by funext s; simp
  rwa [e] at h

/-- `Γℝ′/Γℝ(z + 2) = Γℝ′/Γℝ(z) + 1/z` for `Re z > 0`. -/
lemma logDeriv_Gammaℝ_add_two {z : ℂ} (hz : 0 < z.re) :
    logDeriv Gammaℝ (z + 2) = logDeriv Gammaℝ z + 1 / z := by
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hg := Gammaℝ_ne_zero_of_re_pos hz
  have hev : (fun u => Gammaℝ (u + 2)) =ᶠ[𝓝 z] fun u => Gammaℝ u * u / 2 / Real.pi := by
    filter_upwards [isOpen_ne.mem_nhds hz0] with u hu using Gammaℝ_add_two hu
  have hd : deriv Gammaℝ (z + 2) = (deriv Gammaℝ z * z + Gammaℝ z) / 2 / Real.pi := by
    rw [← deriv_comp_add_const, hev.deriv_eq]
    have h1 : HasDerivAt (fun u => Gammaℝ u * u / 2 / Real.pi)
        ((deriv Gammaℝ z * z + Gammaℝ z * 1) / 2 / Real.pi) z :=
      (((differentiableAt_Gammaℝ hz).hasDerivAt.mul (hasDerivAt_id' z)).div_const 2).div_const _
    rw [h1.deriv, mul_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [logDeriv_apply, logDeriv_apply, hd, Gammaℝ_add_two hz0]
  field_simp

/-- **Hadamard for `D`.** -/
theorem hasSum_D {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) (hζ : riemannZeta z ≠ 0) :
    HasSum (fun ρ : StripZero => mult ρ * (1 / (z - ρ.1) - 1 / (z + 2 - ρ.1)))
      (1 / (z - 1) - 1 / (z + 1) - 1 / (z + 2)
        - (logDeriv riemannZeta (z + 2) - logDeriv riemannZeta z)) := by
  have hz0 : z ≠ 0 := fun h => by rw [h, Complex.zero_re] at hz; exact lt_irrefl _ hz
  have hre2 : 1 ≤ (z + 2).re := by simp; linarith
  have h2ne0 : z + 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h2ne1 : z + 2 ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hζ2 : riemannZeta (z + 2) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre2
  have hA := hasSum_logDeriv_riemannZeta hz0 hz1 hζ
  have hB := hasSum_logDeriv_riemannZeta h2ne0 h2ne1 hζ2
  have hsub := hA.sub hB
  have hG := logDeriv_Gammaℝ_add_two hz
  have e1 : z + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have e : (fun ρ : StripZero => mult ρ * (1 / (z - ρ.1) - 1 / (z + 2 - ρ.1)))
      = fun ρ => mult ρ * (1 / (z - ρ.1) + 1 / ρ.1) - mult ρ * (1 / (z + 2 - ρ.1) + 1 / ρ.1) := by
    funext ρ; ring
  rw [e]
  have hv : 1 / (z - 1) - 1 / (z + 1) - 1 / (z + 2)
        - (logDeriv riemannZeta (z + 2) - logDeriv riemannZeta z)
      = (logDeriv riemannZeta z + 1 / z + 1 / (z - 1) + logDeriv Gammaℝ z +
          ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ))
        - (logDeriv riemannZeta (z + 2) + 1 / (z + 2) + 1 / (z + 2 - 1) + logDeriv Gammaℝ (z + 2) +
          ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ)) := by
    rw [hG, show z + 2 - 1 = z + 1 by ring]
    ring
  rw [hv]
  exact hsub

/-! ### Summability of `∑ m_ρ / |2 + it − ρ|²` -/

lemma summable_mult_div_normSq_two (t : ℝ) :
    Summable (fun ρ : StripZero => ‖mult ρ‖ / ‖((2 : ℂ) + t * I) - ρ.1‖ ^ 2) := by
  set z : ℂ := (2 : ℂ) + t * I with hz
  have hzre : z.re = 2 := by simp [hz]
  have hz1 : z ≠ 1 := fun h => by have := congrArg Complex.re h; rw [hzre] at this; simp at this
  have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hzre]; norm_num)
  have hs := summable_norm_iff.mpr (hasSum_D (by rw [hzre]; norm_num) hz1 hζ).summable
  refine (hs.mul_left (3 / 2)).of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_)
  set u : ℂ := z - ρ.1 with hu
  have hure : 1 < u.re := by
    have := ρ.2.2.2
    simp [hu, hzre]; linarith
  have hu1 : 1 ≤ ‖u‖ := le_trans hure.le (Complex.re_le_norm u)
  have hu0 : u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hure; linarith
  have hu2 : u + 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hg : 1 / (z - ρ.1) - 1 / (z + 2 - ρ.1) = 2 / (u * (u + 2)) := by
    rw [show z + 2 - ρ.1 = u + 2 by rw [hu]; ring, ← hu]
    field_simp
    ring
  have hnu2 : ‖u + 2‖ ≤ 3 * ‖u‖ := by
    calc ‖u + 2‖ ≤ ‖u‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = ‖u‖ + 2 := by simp
      _ ≤ 3 * ‖u‖ := by linarith
  rw [norm_mul, hg, norm_div, norm_mul]
  have hpos : 0 < ‖u‖ := by linarith
  have hpos2 : 0 < ‖u + 2‖ := norm_pos_iff.mpr hu2
  rw [show ‖(2 : ℂ)‖ = 2 by simp]
  have hm := norm_nonneg (mult ρ)
  rw [div_le_iff₀ (by positivity)]
  calc ‖mult ρ‖ = 3 / 2 * (‖mult ρ‖ * (2 / (‖u‖ * ‖u + 2‖))) * (‖u‖ * ‖u + 2‖) / 3 := by
        field_simp
    _ ≤ 3 / 2 * (‖mult ρ‖ * (2 / (‖u‖ * ‖u + 2‖))) * (‖u‖ * (3 * ‖u‖)) / 3 := by
        gcongr
    _ = 3 / 2 * (‖mult ρ‖ * (2 / (‖u‖ * ‖u + 2‖))) * ‖u‖ ^ 2 := by ring

/-! ### The termwise integrand -/

/-- `∫ dv / (d² + (v − a)²) = π/d`. -/
lemma integral_inv_shift_sq {d : ℝ} (hd : 0 < d) (a : ℝ) :
    ∫ v : ℝ, 1 / (d ^ 2 + (v - a) ^ 2) = Real.pi / d := by
  rw [integral_sub_right_eq_self (fun u => 1 / (d ^ 2 + u ^ 2)) a]
  have e : (fun u : ℝ => 1 / (d ^ 2 + u ^ 2)) = fun u => (d ^ 2)⁻¹ * (1 + (u / d) ^ 2)⁻¹ := by
    funext u; field_simp
  rw [e, integral_const_mul, Measure.integral_comp_div (fun y => (1 + y ^ 2)⁻¹) d,
    integral_univ_inv_one_add_sq, abs_of_pos hd, smul_eq_mul]
  field_simp

lemma integrable_inv_shift_sq {d : ℝ} (hd : 0 < d) (a : ℝ) :
    Integrable (fun v : ℝ => 1 / (d ^ 2 + (v - a) ^ 2)) := by
  have h : Integrable (fun u : ℝ => (d ^ 2)⁻¹ * (1 + (u / d) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_div hd.ne').const_mul _
  have h2 := h.comp_sub_right a
  refine h2.congr (Eventually.of_forall fun v => ?_)
  simp only [Function.comp]
  field_simp

/-- The elementary inequality behind the termwise bound. -/
lemma inv_mul_le {d v a : ℝ} :
    1 / ((1 + v ^ 2) * (d ^ 2 + (v - a) ^ 2))
      ≤ 4 / (1 + a ^ 2) * (1 / (1 + v ^ 2) + 1 / (d ^ 2 + (v - a) ^ 2)) := by
  have hA : 0 < 1 + v ^ 2 := by positivity
  have hB : 0 ≤ d ^ 2 + (v - a) ^ 2 := by positivity
  rcases hB.lt_or_eq with hB | hB
  · rw [div_add_div _ _ hA.ne' hB.ne', div_mul_div_comm, div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith [sq_nonneg (2 * v - a), sq_nonneg d, mul_pos hA hB]
  · rw [← hB]; simp only [mul_zero, div_zero, add_zero]; positivity

/-- The Hadamard term against the kernel, on the line `w = 1 + iv`. -/
def Fz (s : ℂ) (x : ℝ) (ρ : StripZero) (v : ℝ) : ℂ :=
  mult ρ * (kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s - ρ.1)))
    - kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s + 2 - ρ.1))))

lemma re_add_pos {s : ℂ} (hs : 0 < s.re) (ρ : StripZero) : 0 < 1 + (s - ρ.1).re := by
  have := ρ.2.2.2; simp; linarith

lemma re_add_two_pos {s : ℂ} (hs : 0 < s.re) (ρ : StripZero) : 0 < 1 + (s + 2 - ρ.1).re := by
  have := ρ.2.2.2; simp; linarith

lemma integrable_Fz {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) (ρ : StripZero) :
    Integrable (Fz s x ρ) :=
  ((integrable_kern_pole one_pos hx (re_add_pos hs ρ)).sub
    (integrable_kern_pole one_pos hx (re_add_two_pos hs ρ))).const_mul _

lemma integral_Fz {s : ℂ} (hs : 0 < s.re) (hζ : riemannZeta s ≠ 0) {x : ℝ} (hx : 1 < x)
    (ρ : StripZero) :
    (1 / (2 * Real.pi) : ℂ) * ∫ v, Fz s x ρ v
      = mult ρ * (Pk x (s - ρ.1) - Pk x (s + 2 - ρ.1)) := by
  have hx0 : 0 < x := by linarith
  have ha1 : s - ρ.1 ≠ 0 := fun h => hζ (by rw [sub_eq_zero.mp h]; exact ρ.2.1)
  have ha2 : s + 2 - ρ.1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; have := ρ.2.2.2; simp at *; linarith
  unfold Fz
  rw [integral_const_mul, integral_sub (integrable_kern_pole one_pos hx0 (re_add_pos hs ρ))
    (integrable_kern_pole one_pos hx0 (re_add_two_pos hs ρ)), mul_left_comm, mul_sub,
    perron_kern_pole one_pos hx ha1 (re_add_pos hs ρ),
    perron_kern_pole one_pos hx ha2 (re_add_two_pos hs ρ)]

/-- The pointwise bound. -/
lemma norm_Fz_le {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) (ρ : StripZero) (v : ℝ) :
    ‖Fz s x ρ v‖ ≤ 8 * x * ‖mult ρ‖ / (1 + (ρ.1.im - s.im) ^ 2)
      * (1 / (1 + v ^ 2) + 1 / ((s.re + 1 - ρ.1.re) ^ 2 + (v - (ρ.1.im - s.im)) ^ 2)) := by
  set d : ℝ := s.re + 1 - ρ.1.re with hd
  set a : ℝ := ρ.1.im - s.im with ha
  set u : ℂ := ((1 : ℝ) : ℂ) + v * I + (s - ρ.1) with hu
  have hure : u.re = d := by simp [hu, hd]; ring
  have huim : u.im = v - a := by simp [hu, ha]; ring
  have hd0 : 0 < d := by have := ρ.2.2.2; rw [hd]; linarith
  have hu0 : u ≠ 0 := fun h => by rw [h, Complex.zero_re] at hure; linarith
  have hu2 : u + 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [hure] at this; linarith
  have hnu : ‖u‖ ^ 2 = d ^ 2 + (v - a) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hure, huim]; ring
  have hnu2 : ‖u‖ ≤ ‖u + 2‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
    simp [hure]; nlinarith
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hg : kern 1 x v * (1 / u) - kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s + 2 - ρ.1)))
      = kern 1 x v * (2 / (u * (u + 2))) := by
    rw [show ((1 : ℝ) : ℂ) + v * I + (s + 2 - ρ.1) = u + 2 by rw [hu]; ring, ← mul_sub]
    congr 1
    field_simp
    ring
  have hk : ‖kern 1 x v‖ = x * (1 / (1 + v ^ 2)) := by
    rw [norm_kern hx, norm_inv_sq_line, Real.rpow_one]; norm_num
  rw [Fz, ← hu, hg, norm_mul, norm_mul, hk, norm_div, norm_mul, show ‖(2 : ℂ)‖ = 2 by simp]
  have h2 : 2 / (‖u‖ * ‖u + 2‖) ≤ 2 / (d ^ 2 + (v - a) ^ 2) := by
    rw [← hnu, sq]
    gcongr
  have hm := norm_nonneg (mult ρ)
  have hkey := inv_mul_le (d := d) (v := v) (a := a)
  calc ‖mult ρ‖ * (x * (1 / (1 + v ^ 2)) * (2 / (‖u‖ * ‖u + 2‖)))
      ≤ ‖mult ρ‖ * (x * (1 / (1 + v ^ 2)) * (2 / (d ^ 2 + (v - a) ^ 2))) := by gcongr
    _ = 2 * x * ‖mult ρ‖ * (1 / ((1 + v ^ 2) * (d ^ 2 + (v - a) ^ 2))) := by
        field_simp
    _ ≤ 2 * x * ‖mult ρ‖ * (4 / (1 + a ^ 2) * (1 / (1 + v ^ 2) + 1 / (d ^ 2 + (v - a) ^ 2))) := by
        gcongr
    _ = 8 * x * ‖mult ρ‖ / (1 + a ^ 2) * (1 / (1 + v ^ 2) + 1 / (d ^ 2 + (v - a) ^ 2)) := by ring

lemma inv_one_add_sq_le {s : ℂ} (ρ : StripZero) :
    1 / (1 + (ρ.1.im - s.im) ^ 2) ≤ 4 / ‖((2 : ℂ) + s.im * I) - ρ.1‖ ^ 2 := by
  have h1 := ρ.2.2.1; have h2 := ρ.2.2.2
  have hn : ‖((2 : ℂ) + s.im * I) - ρ.1‖ ^ 2 = (2 - ρ.1.re) ^ 2 + (s.im - ρ.1.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hpos : 0 < ‖((2 : ℂ) + s.im * I) - ρ.1‖ ^ 2 := by rw [hn]; nlinarith
  rw [div_le_div_iff₀ (by positivity) hpos, hn]
  nlinarith

lemma integral_norm_Fz_le {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) (ρ : StripZero) :
    ∫ v, ‖Fz s x ρ v‖ ≤ 32 * x * (Real.pi + Real.pi / s.re)
      * (‖mult ρ‖ / ‖((2 : ℂ) + s.im * I) - ρ.1‖ ^ 2) := by
  set d : ℝ := s.re + 1 - ρ.1.re with hd
  set a : ℝ := ρ.1.im - s.im with ha
  have hd0 : s.re < d := by have := ρ.2.2.2; rw [hd]; linarith
  have hdpos : 0 < d := by linarith
  have hb : Integrable (fun v : ℝ => 8 * x * ‖mult ρ‖ / (1 + a ^ 2)
      * (1 / (1 + v ^ 2) + 1 / (d ^ 2 + (v - a) ^ 2))) := by
    refine Integrable.const_mul ?_ _
    refine Integrable.add ?_ (integrable_inv_shift_sq hdpos a)
    simpa [one_div] using integrable_inv_one_add_sq
  have h1 : ∫ v, ‖Fz s x ρ v‖ ≤ 8 * x * ‖mult ρ‖ / (1 + a ^ 2) * (Real.pi + Real.pi / d) := by
    refine (integral_mono (integrable_Fz hs hx ρ).norm hb (fun v => norm_Fz_le hs hx ρ v)).trans
      (le_of_eq ?_)
    rw [integral_const_mul, integral_add (by simpa [one_div] using integrable_inv_one_add_sq)
      (integrable_inv_shift_sq hdpos a), integral_inv_shift_sq hdpos a]
    simp [one_div, integral_univ_inv_one_add_sq]
  have h2 : Real.pi / d ≤ Real.pi / s.re := div_le_div_of_nonneg_left Real.pi_pos.le hs hd0.le
  have h3 := inv_one_add_sq_le (s := s) ρ
  have hm := norm_nonneg (mult ρ)
  calc ∫ v, ‖Fz s x ρ v‖ ≤ 8 * x * ‖mult ρ‖ / (1 + a ^ 2) * (Real.pi + Real.pi / d) := h1
    _ ≤ 8 * x * ‖mult ρ‖ / (1 + a ^ 2) * (Real.pi + Real.pi / s.re) := by gcongr
    _ = 8 * x * ‖mult ρ‖ * (Real.pi + Real.pi / s.re) * (1 / (1 + a ^ 2)) := by ring
    _ ≤ 8 * x * ‖mult ρ‖ * (Real.pi + Real.pi / s.re) * (4 / ‖((2 : ℂ) + s.im * I) - ρ.1‖ ^ 2) := by
        gcongr
    _ = 32 * x * (Real.pi + Real.pi / s.re) * (‖mult ρ‖ / ‖((2 : ℂ) + s.im * I) - ρ.1‖ ^ 2) := by
        ring

lemma summable_integral_norm_Fz {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    Summable fun ρ => ∫ v, ‖Fz s x ρ v‖ :=
  ((summable_mult_div_normSq_two s.im).mul_left _).of_nonneg_of_le
    (fun ρ => integral_nonneg fun v => norm_nonneg _) (integral_norm_Fz_le hs hx)

lemma continuous_Fz {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) (ρ : StripZero) :
    Continuous (Fz s x ρ) := by
  unfold Fz
  refine continuous_const.mul (Continuous.sub ?_ ?_)
  · exact (continuous_kern 1 x one_pos hx).mul
      (Continuous.div continuous_const (by fun_prop) (pole_ne_zero (re_add_pos hs ρ)))
  · exact (continuous_kern 1 x one_pos hx).mul
      (Continuous.div continuous_const (by fun_prop) (pole_ne_zero (re_add_two_pos hs ρ)))

lemma continuous_tsum_Fz {s : ℂ} (hs : 0 < s.re) {x : ℝ} (hx : 0 < x) :
    Continuous (fun v => ∑' ρ, Fz s x ρ v) := by
  refine continuous_tsum (u := fun ρ => 32 * x * (1 + 1 / s.re ^ 2)
      * (‖mult ρ‖ / ‖((2 : ℂ) + s.im * I) - ρ.1‖ ^ 2)) (continuous_Fz hs hx)
    ((summable_mult_div_normSq_two s.im).mul_left _) (fun ρ v => ?_)
  set d : ℝ := s.re + 1 - ρ.1.re with hd
  set a : ℝ := ρ.1.im - s.im with ha
  have hd0 : s.re < d := by have := ρ.2.2.2; rw [hd]; linarith
  have hb1 : 1 / (1 + v ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [sq_nonneg v]
  have hb2 : 1 / (d ^ 2 + (v - a) ^ 2) ≤ 1 / s.re ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg (v - a)]
  have h3 := inv_one_add_sq_le (s := s) ρ
  have hm := norm_nonneg (mult ρ)
  calc ‖Fz s x ρ v‖ ≤ 8 * x * ‖mult ρ‖ / (1 + a ^ 2)
        * (1 / (1 + v ^ 2) + 1 / (d ^ 2 + (v - a) ^ 2)) := norm_Fz_le hs hx ρ v
    _ ≤ 8 * x * ‖mult ρ‖ / (1 + a ^ 2) * (1 + 1 / s.re ^ 2) := by gcongr
    _ = 8 * x * ‖mult ρ‖ * (1 + 1 / s.re ^ 2) * (1 / (1 + a ^ 2)) := by ring
    _ ≤ 8 * x * ‖mult ρ‖ * (1 + 1 / s.re ^ 2) * (4 / ‖((2 : ℂ) + s.im * I) - ρ.1‖ ^ 2) := by
        gcongr
    _ = _ := by ring

/-! ### The explicit formula -/

/-- `Λ` as a complex coefficient sequence. -/
abbrev vM : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)

/-- The Dirichlet polynomial `∑_{n ≤ x} Λ(n) (n^{−s} − n^{−s−2}) log(x/n)`. -/
def Dir (x : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, LSeries.term vM s n * ((max (Real.log (x / n)) 0 : ℝ) : ℂ)
    - ∑' n : ℕ, LSeries.term vM (s + 2) n * ((max (Real.log (x / n)) 0 : ℝ) : ℂ)

lemma logDeriv_zeta_eq {z : ℂ} (hz : 1 < z.re) : logDeriv riemannZeta z = -LSeries vM z := by
  rw [logDeriv_apply, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz]
  ring

/-- **The explicit formula** (Montgomery–Vaughan §12.1 with the weight `log(x/n)`, differenced at
`s` and `s + 2`): for `Re s > 0`, `s ≠ 1`, `ζ(s) ≠ 0` and `x > 1`,
`∑_ρ m_ρ (P_x(s − ρ) − P_x(s + 2 − ρ)) = P_x(s − 1) − P_x(s + 1) − P_x(s + 2) − Dir x s`,
absolutely convergent, with `P_x(a) = log x/a − 1/a² + x^{−a}/a²`. -/
theorem explicit_formula {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0)
    {x : ℝ} (hx : 1 < x) :
    HasSum (fun ρ : StripZero => mult ρ * (Pk x (s - ρ.1) - Pk x (s + 2 - ρ.1)))
      (Pk x (s - 1) - Pk x (s + 1) - Pk x (s + 2) - Dir x s) := by
  have hx0 : 0 < x := by linarith
  have hpt : ∀ v : ℝ, ∑' ρ, Fz s x ρ v
      = kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s - 1)))
        - kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s + 1)))
        - kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s + 2)))
        - (LSeries vM (s + (((1 : ℝ) : ℂ) + v * I)) * kern 1 x v
          - LSeries vM ((s + 2) + (((1 : ℝ) : ℂ) + v * I)) * kern 1 x v) := by
    intro v
    set z : ℂ := s + (((1 : ℝ) : ℂ) + v * I) with hz
    have hzre : z.re = s.re + 1 := by simp [hz]
    have hz0 : 0 < z.re := by linarith
    have hz1 : z ≠ 1 := fun h => by
      have := congrArg Complex.re h; rw [hzre] at this; simp at this; linarith
    have hζz : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by linarith)
    have h := (hasSum_D hz0 hz1 hζz).mul_right (kern 1 x v)
    have e1 : (fun ρ : StripZero => mult ρ * (1 / (z - ρ.1) - 1 / (z + 2 - ρ.1)) * kern 1 x v)
        = fun ρ => Fz s x ρ v := by
      funext ρ
      unfold Fz
      rw [show z - ρ.1 = ((1 : ℝ) : ℂ) + v * I + (s - ρ.1) by rw [hz]; ring,
        show z + 2 - ρ.1 = ((1 : ℝ) : ℂ) + v * I + (s + 2 - ρ.1) by rw [hz]; ring]
      ring
    rw [e1] at h
    have hz2 : 1 < (z + 2).re := by rw [Complex.add_re, hzre]; norm_num; linarith
    rw [h.tsum_eq, logDeriv_zeta_eq (z := z + 2) hz2, logDeriv_zeta_eq (z := z) (by linarith),
      show z - 1 = ((1 : ℝ) : ℂ) + v * I + (s - 1) by rw [hz]; ring,
      show z + 1 = ((1 : ℝ) : ℂ) + v * I + (s + 1) by rw [hz]; ring,
      show (s + 2) + (((1 : ℝ) : ℂ) + v * I) = z + 2 by rw [hz]; ring]
    rw [show 1 / (z + 2) = 1 / (((1 : ℝ) : ℂ) + v * I + (s + 2)) by rw [hz]; ring_nf]
    ring
  -- integrability of the pieces
  have hp1 := integrable_kern_pole (a := s - 1) one_pos hx0 (by simp; linarith)
  have hp2 := integrable_kern_pole (a := s + 1) one_pos hx0 (by simp; linarith)
  have hp3 := integrable_kern_pole (a := s + 2) one_pos hx0 (by simp; linarith)
  have hsum1 : LSeriesSummable vM (s + ((1 : ℝ) : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; linarith)
  have hsum2 : LSeriesSummable vM ((s + 2) + ((1 : ℝ) : ℂ)) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simp; linarith)
  have hL1 := integrable_LSeries_kern vM s one_pos hx0 hsum1
  have hL2 := integrable_LSeries_kern vM (s + 2) one_pos hx0 hsum2
  -- the zero side, termwise
  have hH := hasSum_integral_of_summable_integral_norm (integrable_Fz hs hx0)
    (summable_integral_norm_Fz hs hx0)
  have hH2 := hH.mul_left (1 / (2 * Real.pi) : ℂ)
  have e2 : (fun ρ : StripZero => (1 / (2 * Real.pi) : ℂ) * ∫ v, Fz s x ρ v)
      = fun ρ => mult ρ * (Pk x (s - ρ.1) - Pk x (s + 2 - ρ.1)) := by
    funext ρ; exact integral_Fz hs hζ hx ρ
  rw [e2] at hH2
  suffices hv : Pk x (s - 1) - Pk x (s + 1) - Pk x (s + 2) - Dir x s
      = (1 / (2 * Real.pi) : ℂ) * ∫ v, ∑' ρ, Fz s x ρ v by rw [hv]; exact hH2
  simp_rw [hpt]
  have ha1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have ha2 : s + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have ha3 : s + 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hA : Integrable (fun v : ℝ => kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s - 1)))
      - kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s + 1)))) := hp1.sub hp2
  have hB : Integrable (fun v : ℝ => kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s - 1)))
      - kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s + 1)))
      - kern 1 x v * (1 / (((1 : ℝ) : ℂ) + v * I + (s + 2)))) := hA.sub hp3
  have hC : Integrable (fun v : ℝ => LSeries vM (s + (((1 : ℝ) : ℂ) + v * I)) * kern 1 x v
      - LSeries vM ((s + 2) + (((1 : ℝ) : ℂ) + v * I)) * kern 1 x v) := hL1.sub hL2
  rw [integral_sub hB hC, integral_sub hA hp3, integral_sub hp1 hp2, integral_sub hL1 hL2]
  have q1 := perron_kern_pole one_pos hx ha1 (by simp; linarith)
  have q2 := perron_kern_pole one_pos hx ha2 (by simp; linarith)
  have q3 := perron_kern_pole one_pos hx ha3 (by simp; linarith)
  have d1 := perron_LSeries vM s one_pos hx0 hsum1
  have d2 := perron_LSeries vM (s + 2) one_pos hx0 hsum2
  rw [Dir, ← q1, ← q2, ← q3, ← d1, ← d2]
  ring

end LeanClassics.SBound
