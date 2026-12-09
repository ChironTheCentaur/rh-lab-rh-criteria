/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolLine.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Volchkov's criterion, step 2: under RH, for every c > 1/2, the Volchkov kernel
k(t) = (1 − 12t²)/(1 + 4t²)³ integrated against log‖R(c + it)‖, R(s) = (s − 1)ζ(s), is
  ∫ k(t) log‖R(c + it)‖ dt = (π/16) Re (R′/R)′(c + 1/2).

Proof: `line_integral_shiftC` with v = c − 1/2 + iτ, after t ↦ t − τ, reads
  Φ(τ) := ∫ log‖R(c + it)‖ / (1/4 + (t − τ)²) dt = 2π log‖R(c + 1/2 + iτ)‖ =: 2π V(τ)
for every τ. Differentiate twice at τ = 0: under the integral (dominated, |log‖R(c+it)‖| ≤ A + B log(2+|t|)),
∂²_τ of the kernel at τ = 0 is −32 k(t); and V″(0) = −Re (R′/R)′(c + 1/2).
-/
import LeanClassics.VolShift
import LeanClassics.BSYIff

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.Volchkov

open LeanClassics.BSY

/-- Volchkov's kernel k(t) = (1 − 12t²)/(1 + 4t²)³. -/
def volK (t : ℝ) : ℝ := (1 - 12 * t ^ 2) / (1 + 4 * t ^ 2) ^ 3

/-- |log‖R(c + it)‖| ≤ A + B log(2 + |t|) under RH, c > 1/2. -/
lemma abs_log_norm_R_line_le (hRH : RiemannHypothesis) {c : ℝ} (hc : 1 / 2 < c) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t : ℝ,
      |Real.log ‖riemannZeta₁ ((c : ℂ) + t * I)‖| ≤ A + B * Real.log (2 + |t|) := by
  set δ : ℝ := min (c - 1 / 2) (1 / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδc : δ ≤ c - 1 / 2 := min_le_left _ _
  obtain ⟨K, hK0, hK⟩ := exists_log_norm_R_ge hRH hδ hδ1
  have hc0 : 0 < c := by linarith
  have hL1 : 0 ≤ Real.log (4 * (1 + c) ^ 2) := Real.log_nonneg (by nlinarith)
  have hL2 : 0 ≤ Real.log (2 + c) := Real.log_nonneg (by linarith)
  refine ⟨Real.log (4 * (1 + c) ^ 2) + K + K * Real.log (2 + c), 2 + K, by positivity,
    by linarith, ?_⟩
  intro t
  set s : ℂ := (c : ℂ) + t * I with hs
  have hsn : ‖s‖ ≤ c + |t| := by
    calc ‖s‖ ≤ ‖(c : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = c + |t| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0, norm_mul, Complex.norm_I,
            mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsre : s.re = c := by simp [hs]
  have hL : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by have := abs_nonneg t; linarith)
  have ht0 : 0 ≤ |t| := abs_nonneg t
  -- upper
  have hup : Real.log ‖riemannZeta₁ s‖ ≤ Real.log (4 * (1 + c) ^ 2) + 2 * Real.log (2 + |t|) := by
    have hB := norm_riemannZeta₁_le (s := s) (by rw [hsre]; linarith)
    have hB' : ‖riemannZeta₁ s‖ ≤ 4 * (1 + c) ^ 2 * (2 + |t|) ^ 2 := by
      refine hB.trans ?_
      have h1 : 1 + ‖s‖ ≤ (1 + c) * (2 + |t|) := by nlinarith
      have h0 : 0 ≤ 1 + ‖s‖ := by have := norm_nonneg s; linarith
      calc 4 * (1 + ‖s‖) ^ 2 ≤ 4 * ((1 + c) * (2 + |t|)) ^ 2 := by gcongr
        _ = _ := by ring
    have hM : Real.log (4 * (1 + c) ^ 2 * (2 + |t|) ^ 2)
        = Real.log (4 * (1 + c) ^ 2) + 2 * Real.log (2 + |t|) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rcases eq_or_ne (riemannZeta₁ s) 0 with h0 | h0
    · rw [h0, norm_zero, Real.log_zero]; linarith
    · rw [← hM]; exact Real.log_le_log (norm_pos_iff.mpr h0) hB'
  -- lower
  have hlow : -K - K * (Real.log (2 + c) + Real.log (2 + |t|)) ≤ Real.log ‖riemannZeta₁ s‖ := by
    have h := hK s (by rw [hsre]; linarith)
    have h2 : 2 + ‖s‖ ≤ (2 + c) * (2 + |t|) := by nlinarith
    have hl : Real.log (2 + ‖s‖) ≤ Real.log (2 + c) + Real.log (2 + |t|) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by have := norm_nonneg s; linarith) h2
    have := mul_le_mul_of_nonneg_left hl hK0
    linarith
  have p1 := mul_nonneg hK0 hL
  have p2 := mul_nonneg hK0 hL2
  rw [abs_le]; constructor <;> nlinarith

/-! ### The kernel 1/(1/4 + (t − τ)²) and its τ-derivatives -/

/-- κ₀(τ, t) = 1/(1/4 + (t − τ)²). -/
def κ₀ (τ t : ℝ) : ℝ := (1 / 4 + (t - τ) ^ 2)⁻¹
/-- κ₁ = ∂_τ κ₀. -/
def κ₁ (τ t : ℝ) : ℝ := 2 * (t - τ) / (1 / 4 + (t - τ) ^ 2) ^ 2
/-- κ₂ = ∂_τ κ₁. -/
def κ₂ (τ t : ℝ) : ℝ := (6 * (t - τ) ^ 2 - 1 / 2) / (1 / 4 + (t - τ) ^ 2) ^ 3

lemma q_pos (y : ℝ) : 0 < 1 / 4 + y ^ 2 := by positivity

lemma hasDerivAt_q (τ t : ℝ) : HasDerivAt (fun τ : ℝ => 1 / 4 + (t - τ) ^ 2) (-(2 * (t - τ))) τ :=
  ((((hasDerivAt_id' τ).const_sub t).fun_pow 2).const_add (1 / 4)).congr_deriv (by push_cast; ring)

lemma hasDerivAt_κ₀ (τ t : ℝ) : HasDerivAt (fun τ => κ₀ τ t) (κ₁ τ t) τ := by
  have := (hasDerivAt_q τ t).inv (q_pos (t - τ)).ne'
  have e : κ₁ τ t = -(-(2 * (t - τ))) / (1 / 4 + (t - τ) ^ 2) ^ 2 := by unfold κ₁; ring
  rw [e]; exact this

lemma hasDerivAt_κ₁ (τ t : ℝ) : HasDerivAt (fun τ => κ₁ τ t) (κ₂ τ t) τ := by
  have hq := (hasDerivAt_q τ t).fun_pow 2
  have hn : HasDerivAt (fun τ : ℝ => 2 * (t - τ)) (2 * -1) τ :=
    ((hasDerivAt_id' τ).const_sub t).const_mul 2
  have := hn.div hq (pow_ne_zero 2 (q_pos (t - τ)).ne')
  have hq0 := (q_pos (t - τ)).ne'
  refine this.congr_deriv ?_
  unfold κ₂; field_simp; push_cast; ring

lemma measurable_κ₀ (τ : ℝ) : Measurable (fun t => κ₀ τ t) := by unfold κ₀; fun_prop
lemma measurable_κ₁ (τ : ℝ) : Measurable (fun t => κ₁ τ t) := by unfold κ₁; fun_prop
lemma measurable_κ₂ (τ : ℝ) : Measurable (fun t => κ₂ τ t) := by unfold κ₂; fun_prop

/-- 1/(1/4 + (t − τ)²) ≤ 9/(1/4 + t²) for |τ| ≤ 1. -/
lemma κ₀_le {τ : ℝ} (hτ : |τ| ≤ 1) (t : ℝ) : (1 / 4 + (t - τ) ^ 2)⁻¹ ≤ 9 / (1 / 4 + t ^ 2) := by
  have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [abs_nonneg τ, sq_abs τ]
  rw [inv_eq_one_div, div_le_div_iff₀ (q_pos _) (q_pos _)]
  nlinarith [sq_nonneg (t - 2 * τ), sq_nonneg τ]

lemma abs_κ₁_le {τ : ℝ} (hτ : |τ| ≤ 1) (t : ℝ) : |κ₁ τ t| ≤ 18 / (1 / 4 + t ^ 2) := by
  set y := t - τ
  have hq := q_pos y
  have hy : |y| ≤ 1 / 4 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1 / 2), sq_abs y]
  have e : |κ₁ τ t| = 2 * |y| / (1 / 4 + y ^ 2) ^ 2 := by
    simp only [κ₁]; rw [abs_div, abs_mul, abs_two, abs_of_pos (pow_pos hq 2)]
  have h1 : |κ₁ τ t| ≤ 2 * (1 / 4 + y ^ 2)⁻¹ := by
    rw [e, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hq]
    nlinarith [abs_nonneg y]
  have := κ₀_le hτ t
  calc |κ₁ τ t| ≤ 2 * (1 / 4 + y ^ 2)⁻¹ := h1
    _ ≤ 2 * (9 / (1 / 4 + t ^ 2)) := by gcongr
    _ = 18 / (1 / 4 + t ^ 2) := by ring

lemma abs_κ₂_le {τ : ℝ} (hτ : |τ| ≤ 1) (t : ℝ) : |κ₂ τ t| ≤ 288 / (1 / 4 + t ^ 2) := by
  set y := t - τ
  have hq := q_pos y
  have e : |κ₂ τ t| = |6 * y ^ 2 - 1 / 2| / (1 / 4 + y ^ 2) ^ 3 := by
    simp only [κ₂]; rw [abs_div, abs_of_pos (pow_pos hq 3)]
  have h1 : |κ₂ τ t| ≤ 32 * (1 / 4 + y ^ 2)⁻¹ := by
    rw [e, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) hq]
    have hab : |6 * y ^ 2 - 1 / 2| ≤ 6 * y ^ 2 + 1 / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
    have h3 : 0 < (1 / 4 + y ^ 2) ^ 2 := by positivity
    nlinarith [sq_nonneg y, sq_nonneg (y ^ 2), mul_le_mul_of_nonneg_right hab hq.le]
  have := κ₀_le hτ t
  calc |κ₂ τ t| ≤ 32 * (1 / 4 + y ^ 2)⁻¹ := h1
    _ ≤ 32 * (9 / (1 / 4 + t ^ 2)) := by gcongr
    _ = 288 / (1 / 4 + t ^ 2) := by ring

lemma κ₂_zero (t : ℝ) : κ₂ 0 t = -32 * volK t := by
  simp only [κ₂, volK, sub_zero]
  have h1 : (1 : ℝ) / 4 + t ^ 2 ≠ 0 := (q_pos t).ne'
  have h2 : (1 : ℝ) + 4 * t ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-! ### Vertical derivatives of log‖F‖ -/

lemma hasDerivAt_log_norm_vert {F : ℂ → ℂ} (hF : Differentiable ℂ F) (x : ℂ) {τ : ℝ}
    (h0 : F (x + τ * I) ≠ 0) :
    HasDerivAt (fun σ : ℝ => Real.log ‖F (x + σ * I)‖) ((logDeriv F (x + τ * I) * I).re) τ := by
  set s₀ : ℂ := x + τ * I with hs₀
  set a : ℂ := F s₀ with ha
  have hslit : F s₀ / a ∈ slitPlane := by rw [← ha, div_self h0]; exact one_mem_slitPlane
  have hG : HasDerivAt (fun z => Complex.log (F z / a)) (deriv F s₀ / a / (F s₀ / a)) s₀ :=
    ((hF s₀).hasDerivAt.div_const a).clog hslit
  have hlin : HasDerivAt (fun z : ℂ => x + z * I) I (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).mul_const I).const_add x
  have he : HasDerivAt (fun z : ℂ => Complex.log (F (x + z * I) / a))
      (deriv F s₀ / a / (F s₀ / a) * I) (τ : ℂ) := by
    have := hG.comp (τ : ℂ) hlin
    simp only [Function.comp_def] at this
    exact this
  have hre := (he.real_of_complex).add_const (Real.log ‖a‖)
  have hval : deriv F s₀ / a / (F s₀ / a) * I = logDeriv F s₀ * I := by
    rw [logDeriv_apply]; field_simp
  rw [hval] at hre
  apply hre.congr_of_eventuallyEq
  have hc : ContinuousAt (fun σ : ℝ => F (x + σ * I)) τ :=
    (hF.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousAt
  filter_upwards [hc.eventually_ne h0] with σ hσ
  rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hσ) (norm_ne_zero_iff.mpr h0)]
  ring

lemma hasDerivAt_logDeriv_vert {F : ℂ → ℂ} (hF : Differentiable ℂ F) {x : ℂ} (h0 : F x ≠ 0) :
    HasDerivAt (fun σ : ℝ => (logDeriv F (x + σ * I) * I).re)
      ((deriv (logDeriv F) x * I * I).re) 0 := by
  have hdF : DifferentiableAt ℂ (deriv F) x :=
    ((hF.differentiableOn.deriv isOpen_univ) x (mem_univ _)).differentiableAt
      (isOpen_univ.mem_nhds (mem_univ _))
  have hL : DifferentiableAt ℂ (logDeriv F) x := by
    have : logDeriv F = fun z => deriv F z / F z := by funext z; rw [logDeriv_apply]
    rw [this]; exact hdF.div (hF x) h0
  have hlin : HasDerivAt (fun z : ℂ => x + z * I) I ((0 : ℝ) : ℂ) := by
    simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const I).const_add x
  have hx : x + ((0 : ℝ) : ℂ) * I = x := by simp
  have he : HasDerivAt (fun z : ℂ => logDeriv F (x + z * I) * I)
      (deriv (logDeriv F) x * I * I) ((0 : ℝ) : ℂ) := by
    have h1 : HasDerivAt (logDeriv F) (deriv (logDeriv F) x)
        ((fun z : ℂ => x + z * I) ((0 : ℝ) : ℂ)) := by
      simp only [ofReal_zero, zero_mul, add_zero]; exact hL.hasDerivAt
    exact (HasDerivAt.comp (h := fun z : ℂ => x + z * I) _ h1 hlin).mul_const I
  exact he.real_of_complex

/-! ### The line identity -/

/-- Φ(τ) = 2π V(τ): the shifted Jensen identity, recentred. -/
lemma integral_u_κ₀ (hRH : RiemannHypothesis) {c : ℝ} (hc : 1 / 2 < c) (τ : ℝ) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ ((c : ℂ) + t * I)‖ * κ₀ τ t
      = 2 * π * Real.log ‖riemannZeta₁ (((c + 1 / 2 : ℝ) : ℂ) + τ * I)‖ := by
  set v : ℂ := ((c - 1 / 2 : ℝ) : ℂ) + τ * I with hv
  have hvre : 0 < v.re := by simp [hv]; linarith
  obtain ⟨-, h⟩ := line_integral_shiftC hRH hvre
  have e1 : 1 + v = ((c + 1 / 2 : ℝ) : ℂ) + τ * I := by rw [hv]; push_cast; ring
  rw [e1] at h
  rw [← h]
  conv_rhs => rw [← integral_sub_right_eq_self _ τ]
  congr 1; funext t
  simp only [κ₀]
  have e2 : (1 / 2 + ((t - τ : ℝ) : ℂ) * I + v) = (c : ℂ) + t * I := by rw [hv]; push_cast; ring
  rw [e2]; ring

/-- **Under RH, the Volchkov kernel on the line Re s = c > 1/2**:
∫ k(t) log‖R(c + it)‖ dt = (π/16) Re (R′/R)′(c + 1/2). -/
theorem integral_volK_log_norm_R (hRH : RiemannHypothesis) {c : ℝ} (hc : 1 / 2 < c) :
    Integrable (fun t : ℝ => volK t * Real.log ‖riemannZeta₁ ((c : ℂ) + t * I)‖) ∧
    ∫ t : ℝ, volK t * Real.log ‖riemannZeta₁ ((c : ℂ) + t * I)‖
      = π / 16 * (deriv (logDeriv riemannZeta₁) (((c + 1 / 2 : ℝ) : ℂ))).re := by
  obtain ⟨A, B, hA, hB, hu⟩ := abs_log_norm_R_line_le hRH hc
  set u : ℝ → ℝ := fun t => Real.log ‖riemannZeta₁ ((c : ℂ) + t * I)‖ with hudef
  have hum : Measurable u := Real.measurable_log.comp (measurable_norm.comp
    (differentiable_riemannZeta₁.continuous.measurable.comp
      (measurable_const.add (Complex.measurable_ofReal.mul_const I))))
  set bnd : ℝ → ℝ := fun t => 288 * (A * (1 / (1 / 4 + t ^ 2))
    + B * (Real.log (2 + |t|) / (1 / 4 + t ^ 2))) with hbnd
  have hbndi : Integrable bnd :=
    ((integrable_inv_quarter.const_mul A).add (integrable_log_two_add.const_mul B)).const_mul 288
  have hub : ∀ t, ∀ (C : ℝ), 0 ≤ C → ∀ y : ℝ, |y| ≤ C / (1 / 4 + t ^ 2) → C ≤ 288 →
      ‖u t * y‖ ≤ bnd t := by
    intro t C hC y hy hC2
    have hq := q_pos t
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |u t| * |y| ≤ (A + B * Real.log (2 + |t|)) * (C / (1 / 4 + t ^ 2)) :=
      mul_le_mul (hu t) hy (abs_nonneg _)
        (by have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + |t| by have := abs_nonneg t; linarith)
            positivity)
    refine h1.trans ?_
    have hL : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by have := abs_nonneg t; linarith)
    simp only [hbnd]
    rw [show (A + B * Real.log (2 + |t|)) * (C / (1 / 4 + t ^ 2))
        = C * (A * (1 / (1 / 4 + t ^ 2)) + B * (Real.log (2 + |t|) / (1 / 4 + t ^ 2))) by ring]
    gcongr
  -- first derivative of Φ near 0
  have hΦ1 : ∀ τ ∈ ball (0 : ℝ) (1 / 2), HasDerivAt (fun τ => ∫ t, u t * κ₀ τ t)
      (∫ t, u t * κ₁ τ t) τ := by
    intro τ hτ
    have hball : ball τ (1 / 2) ⊆ {x : ℝ | |x| ≤ 1} := by
      intro x hx
      rw [mem_ball, Real.dist_eq] at hx hτ
      simp only [Set.mem_ofPred_eq]
      rw [sub_zero] at hτ
      have := abs_sub_abs_le_abs_sub x τ
      linarith
    have hs : ball τ (1 / 2) ∈ 𝓝 τ := ball_mem_nhds τ (by norm_num)
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun τ t => u t * κ₀ τ t)
      (F' := fun τ t => u t * κ₁ τ t) hs ?_ ?_ ?_ ?_ hbndi ?_).2
    · exact Filter.Eventually.of_forall fun x => (hum.mul (measurable_κ₀ x)).aestronglyMeasurable
    · have hτ1 : |τ| ≤ 1 := by
        rw [mem_ball, Real.dist_eq, sub_zero] at hτ; linarith
      refine hbndi.mono' (hum.mul (measurable_κ₀ τ)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun t => ?_
      have h9 := κ₀_le hτ1 t
      refine (hub t 9 (by norm_num) _ ?_ (by norm_num))
      simp only [κ₀]; rw [abs_of_pos (inv_pos.mpr (q_pos _))]; exact h9
    · exact (hum.mul (measurable_κ₁ _)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t x hx => ?_
      exact hub t 18 (by norm_num) _ (abs_κ₁_le (hball hx) t) (by norm_num)
    · exact Filter.Eventually.of_forall fun t x _ => (hasDerivAt_κ₀ x t).const_mul (u t)
  -- second derivative at 0
  have hΦ2 : Integrable (fun t => u t * κ₂ 0 t) ∧
      HasDerivAt (fun τ => ∫ t, u t * κ₁ τ t) (∫ t, u t * κ₂ 0 t) 0 := by
    have hball : ball (0 : ℝ) 1 ⊆ {x : ℝ | |x| ≤ 1} := by
      intro x hx; rw [mem_ball, Real.dist_eq, sub_zero] at hx; exact hx.le
    have hs : ball (0 : ℝ) 1 ∈ 𝓝 0 := ball_mem_nhds 0 one_pos
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun τ t => u t * κ₁ τ t)
      (F' := fun τ t => u t * κ₂ τ t) hs ?_ ?_ ?_ ?_ hbndi ?_
    · exact Filter.Eventually.of_forall fun x => (hum.mul (measurable_κ₁ x)).aestronglyMeasurable
    · refine hbndi.mono' (hum.mul (measurable_κ₁ _)).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun t =>
        hub t 18 (by norm_num) _ (abs_κ₁_le (by simp) t) (by norm_num)
    · exact (hum.mul (measurable_κ₂ _)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun t x hx => ?_
      exact hub t 288 (by norm_num) _ (abs_κ₂_le (hball hx) t) le_rfl
    · exact Filter.Eventually.of_forall fun t x _ => (hasDerivAt_κ₁ x t).const_mul (u t)
  -- the V side
  set x : ℂ := ((c + 1 / 2 : ℝ) : ℂ) with hx
  have hRne : ∀ σ : ℝ, riemannZeta₁ (x + σ * I) ≠ 0 := fun σ =>
    R_ne_zero_of_RH hRH (by simp [hx]; linarith)
  have hV1 : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ => Real.log ‖riemannZeta₁ (x + σ * I)‖)
      ((logDeriv riemannZeta₁ (x + σ * I) * I).re) σ := fun σ =>
    hasDerivAt_log_norm_vert differentiable_riemannZeta₁ x (hRne σ)
  have hV2 := hasDerivAt_logDeriv_vert differentiable_riemannZeta₁ (x := x)
    (by simpa using hRne 0)
  -- Φ₁ = 2π V₁ near 0
  have hΦeq : ∀ τ, ∫ t, u t * κ₀ τ t = 2 * π * Real.log ‖riemannZeta₁ (x + τ * I)‖ :=
    fun τ => integral_u_κ₀ hRH hc τ
  have h1eq : ∀ τ ∈ ball (0 : ℝ) (1 / 2),
      ∫ t, u t * κ₁ τ t = 2 * π * (logDeriv riemannZeta₁ (x + τ * I) * I).re := by
    intro τ hτ
    have hA := hΦ1 τ hτ
    have hB := ((hV1 τ).const_mul (2 * π))
    have : (fun τ => ∫ t, u t * κ₀ τ t) = fun τ : ℝ => 2 * π * Real.log ‖riemannZeta₁ (x + τ * I)‖ :=
      funext hΦeq
    rw [this] at hA
    exact hA.unique hB
  have h2 := hΦ2.2
  have h2' : HasDerivAt (fun τ : ℝ => 2 * π * (logDeriv riemannZeta₁ (x + τ * I) * I).re)
      (∫ t, u t * κ₂ 0 t) 0 := by
    apply h2.congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with τ hτ
    exact (h1eq τ hτ).symm
  have hval := h2'.unique (hV2.const_mul (2 * π))
  have hint : ∫ t, u t * κ₂ 0 t = -32 * ∫ t, volK t * u t := by
    rw [← integral_const_mul]; congr 1; funext t; rw [κ₂_zero]; ring
  have hI2 : Integrable (fun t => volK t * u t) := by
    have := hΦ2.1.const_mul (-1 / 32)
    refine this.congr (Filter.Eventually.of_forall fun t => ?_)
    simp only; rw [κ₂_zero]; ring
  refine ⟨hI2, ?_⟩
  rw [hint] at hval
  have hII : (deriv (logDeriv riemannZeta₁) x * I * I).re = -(deriv (logDeriv riemannZeta₁) x).re := by
    rw [mul_assoc, I_mul_I]; simp
  rw [hII] at hval
  linarith

end LeanClassics.Volchkov
