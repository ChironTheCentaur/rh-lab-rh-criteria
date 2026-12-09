/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SBM.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**Merlini's criterion** (Sekatskii, Beltraminelli, Merlini, *A few equalities involving integrals of
the logarithm of the Riemann ζ-function and equivalent to the Riemann hypothesis I*, arXiv:0806.1596,
Theorems 2 and 3 with b = 1/2; Theorem 2 is credited there to Merlini). For every real a > 0:

  RH  ⇔  (a/π) ∫_ℝ log|ζ(1/2 + it)| / (a² + t²) dt = log|ζ(a + 1/2)(a − 1/2)/(a + 1/2)|   (Thm 2)
  RH  ⇔  (a/π) ∫_ℝ log|ζ(1/2 + it)(−1/2 + it)| / (a² + t²) dt = log|ζ(a + 1/2)(a − 1/2)|  (Thm 3)

Both integrands are Lebesgue integrable unconditionally (`integrable_sbm`, `integrable_sbm_mul`), so
the integrals are not Mathlib's junk value 0. At a = 1/2 the right-hand sides contain the factor
a − 1/2 = 0 and Lean's `Real.log 0 = 0`; the true value there is log|lim_{s→1}(s − 1)ζ(s)| = log 1 = 0
as well, so the statements hold for a = 1/2 too, where Thm 2 is the Balazard–Saias–Yor criterion
(the paper's Thm 3 excludes a + b = 1, i.e. a = 1/2).

Proof. With c = 2a, the substitution t = c τ turns (a/π) ∫ H(1/2 + it)/(a² + t²) dt into
(1/2π) ∫ H(1/2 + icτ)/(1/4 + τ²) dτ, which `BSY.line_integral_eq` turns into the average over the
unit circle of H ∘ A ∘ toS with A(s) = 1/2 + c(s − 1/2) (`SBMDisc`). For H = log|R|, R(s) = (s − 1)ζ(s):
* (⇐) Jensen + Fatou (`circleIntegrable_and_le_G`): a zero ρ of ζ with Re ρ > 1/2 is a zero of
  R ∘ A ∘ toS at a ≠ 0 in the disc, and adds log‖a‖⁻¹ > 0 to log|R(a + 1/2)|;
* (⇒) under RH, the mean value identity on the shifted lines Re s = 1/2 + δ (`circleAverage_log_norm_G`)
  and dominated convergence δ → 0 (majorant from `BSY.abs_log_norm_R_shift_le`).
For Thm 2, the term log|−1/2 + it| averages to log(a + 1/2) (`circleAverage_log_norm_A_sub_one`).
-/
import LeanClassics.SBMDisc

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.SBM

open LeanClassics.BSY

/-! ### The line Re s = 1/2, scaled -/

lemma line_ne_one' (x : ℝ) : (1 / 2 + (x : ℂ) * I) ≠ 1 := line_ne_one x

/-- The zeros of ζ on the critical line, pulled back by t ↦ ct, form a null set. -/
lemma ae_zeta_scaled_ne_zero {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ t : ℝ, riemannZeta (1 / 2 + ((c * t : ℝ) : ℂ) * I) ≠ 0 := by
  have hA : AnalyticOnNhd ℂ riemannZeta₁ univ :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  have hcod := hA.preimage_zero_mem_codiscrete (x := 1) (by simp)
  have hdisc : IsDiscrete (riemannZeta₁ ⁻¹' {0}) := by
    have h0 := isDiscrete_of_codiscreteWithin (U := univ) (s := riemannZeta₁ ⁻¹' {0}) hcod
    rwa [Set.inter_univ] at h0
  have hcount : (riemannZeta₁ ⁻¹' {0}).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
  have hinj : Function.Injective (fun t : ℝ => (1 / 2 + ((c * t : ℝ) : ℂ) * I)) := by
    intro x y h
    have := congrArg Complex.im h
    simp at this
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 hc
  have hcount' : ((fun t : ℝ => (1 / 2 + ((c * t : ℝ) : ℂ) * I)) ⁻¹'
      (riemannZeta₁ ⁻¹' {0})).Countable := hcount.preimage hinj
  rw [ae_iff]
  refine measure_mono_null ?_ (hcount'.measure_zero volume)
  intro t ht
  simp only [mem_ofPred_eq, not_not] at ht
  simp only [mem_preimage, mem_singleton_iff]
  rw [riemannZeta_eq_inv_sub_mul (line_ne_one' _)] at ht
  rcases mul_eq_zero.mp ht with h | h
  · exact absurd (inv_eq_zero.mp h) (sub_ne_zero.mpr (line_ne_one' _))
  · exact h

/-- The circle average of log‖G_{c,δ}‖ is the weighted line integral of log‖R(1/2 + δ + ict)‖. -/
lemma line_integral_G (c δ : ℝ) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ (A c δ (1 / 2 + (t : ℂ) * I))‖ / (1 / 4 + t ^ 2)
      = 2 * π * circleAverage (fun w => Real.log ‖G c δ w‖) 0 1 :=
  line_integral_eq (fun s => Real.log ‖riemannZeta₁ (A c δ s)‖)

lemma integrable_line_G (c δ : ℝ) :
    Integrable (fun t : ℝ => Real.log ‖riemannZeta₁ (A c δ (1 / 2 + (t : ℂ) * I))‖ / (1 / 4 + t ^ 2))
      ↔ CircleIntegrable (fun w => Real.log ‖G c δ w‖) 0 1 :=
  integrable_line_iff (fun s => Real.log ‖riemannZeta₁ (A c δ s)‖)

/-- **Under RH, the exact identity on the shifted line**, δ > 0. -/
theorem line_integral_shift_G (hRH : RiemannHypothesis) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I + δ)‖ / (1 / 4 + t ^ 2)
      = 2 * π * Real.log ‖riemannZeta₁ ((1 / 2 + δ + c / 2 : ℝ) : ℂ)‖ := by
  have h := line_integral_G c δ
  simp only [A_line] at h
  rw [h, (circleAverage_log_norm_G hRH hc hδ hδ1).2]

/-- **Under RH**, ∫ log‖R(1/2 + ict)‖ / (1/4 + t²) dt = 2π log‖R(1/2 + c/2)‖. -/
theorem integral_R_line_of_RH (hRH : RiemannHypothesis) {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2)
      = 2 * π * Real.log ‖riemannZeta₁ ((1 / 2 + c / 2 : ℝ) : ℂ)‖ := by
  set F : ℕ → ℝ → ℝ := fun n t =>
    Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I + δn n)‖ / (1 / 4 + t ^ 2) with hF
  set f : ℝ → ℝ := fun t =>
    Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2) with hf
  set Gm : ℝ → ℝ := fun t => (12 + 3 * Real.log (2 + c)) * (1 / (1 / 4 + t ^ 2))
      + 3 * (Real.log (2 + |t|) / (1 / 4 + t ^ 2)) + (1 + c ^ 2) * |bsyIntegrand (c * t)| with hGm
  have hGint : Integrable Gm := by
    have h1 := integrable_inv_quarter.const_mul (12 + 3 * Real.log (2 + c))
    have h2 := integrable_log_two_add.const_mul 3
    have h3 := ((integrable_comp_mul_left_iff bsyIntegrand hc.ne').mpr integrable_bsy).abs.const_mul
      (1 + c ^ 2)
    exact (h1.add h2).add h3
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) := by
    intro n
    have hcont : Continuous fun t : ℝ => (1 / 2 + ((c * t : ℝ) : ℂ) * I + (δn n : ℂ)) := by
      fun_prop
    exact ((Real.measurable_log.comp (measurable_norm.comp
      (differentiable_riemannZeta₁.continuous.measurable.comp hcont.measurable))).div
      (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ t, ‖F n t‖ ≤ Gm t := by
    intro n
    filter_upwards [ae_zeta_scaled_ne_zero hc.ne'] with t ht
    have hq : 0 < 1 / 4 + t ^ 2 := by positivity
    have hL := abs_log_norm_R_shift_le hRH ht (δn_pos n) (δn_le n)
    have hlog : Real.log (2 + |c * t|) ≤ Real.log (2 + c) + Real.log (2 + |t|) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      apply Real.log_le_log (by positivity)
      rw [abs_mul, abs_of_pos hc]
      nlinarith [abs_nonneg t]
    set Lz := |Real.log ‖riemannZeta (1 / 2 + ((c * t : ℝ) : ℂ) * I)‖| with hLz
    have hLz0 : 0 ≤ Lz := abs_nonneg _
    have hqc : 1 / 4 + (c * t) ^ 2 ≤ (1 + c ^ 2) * (1 / 4 + t ^ 2) := by nlinarith [sq_nonneg t]
    have hz : Lz / (1 / 4 + t ^ 2) ≤ (1 + c ^ 2) * |bsyIntegrand (c * t)| := by
      have hq' : 0 < 1 / 4 + (c * t) ^ 2 := by positivity
      rw [bsyIntegrand, abs_div, abs_of_pos hq', ← hLz,
        ← mul_div_mul_left Lz (1 / 4 + t ^ 2) (by positivity : (1 + c ^ 2) ≠ 0), mul_div_assoc']
      exact div_le_div_of_nonneg_left (by positivity) hq' hqc
    simp only [hF, hGm, Real.norm_eq_abs, abs_div, abs_of_pos hq]
    have hnum : |Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I + δn n)‖|
        ≤ (12 + 3 * Real.log (2 + c)) + 3 * Real.log (2 + |t|) + Lz := by linarith
    calc |Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I + δn n)‖| / (1 / 4 + t ^ 2)
        ≤ ((12 + 3 * Real.log (2 + c)) + 3 * Real.log (2 + |t|) + Lz) / (1 / 4 + t ^ 2) :=
          div_le_div_of_nonneg_right hnum hq.le
      _ = (12 + 3 * Real.log (2 + c)) * (1 / (1 / 4 + t ^ 2))
            + 3 * (Real.log (2 + |t|) / (1 / 4 + t ^ 2)) + Lz / (1 / 4 + t ^ 2) := by ring
      _ ≤ _ := by linarith
  have hlim : ∀ᵐ t, Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_zeta_scaled_ne_zero hc.ne'] with t ht
    have hR : riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I) ≠ 0 := by
      rw [riemannZeta_eq_inv_sub_mul (line_ne_one' _)] at ht
      exact right_ne_zero_of_mul ht
    have hcv : Tendsto (fun n => (1 / 2 + ((c * t : ℝ) : ℂ) * I + δn n)) atTop
        (𝓝 (1 / 2 + ((c * t : ℝ) : ℂ) * I)) := by
      have := (tendsto_const_nhds (x := (1 / 2 + ((c * t : ℝ) : ℂ) * I))).add
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_δn)
      simpa using this
    exact (((Real.continuousAt_log (norm_ne_zero_iff.mpr hR)).tendsto.comp
      ((continuous_norm.tendsto _).comp
        ((differentiable_riemannZeta₁.continuous.tendsto _).comp hcv))).div_const _)
  have hDCT := tendsto_integral_of_dominated_convergence Gm hFmeas hGint hbound hlim
  have hval : ∀ n, ∫ t, F n t
      = 2 * π * Real.log ‖riemannZeta₁ ((1 / 2 + δn n + c / 2 : ℝ) : ℂ)‖ := fun n =>
    line_integral_shift_G hRH hc (δn_pos n) ((δn_le n).trans (by norm_num))
  have hto : Tendsto (fun n => ∫ t, F n t) atTop
      (𝓝 (2 * π * Real.log ‖riemannZeta₁ ((1 / 2 + c / 2 : ℝ) : ℂ)‖)) := by
    simp only [hval]
    have hr : Tendsto (fun n => 1 / 2 + δn n + c / 2) atTop (𝓝 (1 / 2 + 0 + c / 2)) :=
      (tendsto_δn.const_add (1 / 2)).add_const (c / 2)
    rw [add_zero] at hr
    have hcv : Tendsto (fun n => ((1 / 2 + δn n + c / 2 : ℝ) : ℂ)) atTop
        (𝓝 ((1 / 2 + c / 2 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hr
    have hR0 : riemannZeta₁ ((1 / 2 + c / 2 : ℝ) : ℂ) ≠ 0 := R_real_ne_zero (by linarith)
    exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr hR0)).tendsto.comp
      ((continuous_norm.tendsto _).comp
        ((differentiable_riemannZeta₁.continuous.tendsto _).comp hcv))).const_mul (2 * π)
  exact tendsto_nhds_unique hDCT hto

/-- **Unconditionally**, the line integrand is integrable. -/
theorem integrable_R_line {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ =>
      Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2)) := by
  have h := (integrable_line_G c 0).mpr (circleIntegrable_and_le_G hc le_rfl ∅ (by simp)
    (by simp)).1
  simpa only [A_line₀] using h

/-- **Unconditionally**, a zero of ζ with Re ρ > 1/2 makes the line integral exceed
2π log‖R(1/2 + c/2)‖. -/
theorem lt_integral_R_line {c : ℝ} (hc : 0 < c) {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (hρ : 1 / 2 < ρ.re) :
    2 * π * Real.log ‖riemannZeta₁ ((1 / 2 + c / 2 : ℝ) : ℂ)‖
      < ∫ t : ℝ, Real.log ‖riemannZeta₁ (1 / 2 + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2) := by
  have hρ1 : ρ ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  set s : ℂ := 1 / 2 + (ρ - 1 / 2) / c with hs
  have hsre : s.re = 1 / 2 + (ρ.re - 1 / 2) / c := by
    rw [hs, Complex.add_re, Complex.div_ofReal_re]; simp
  have hs2 : 1 / 2 < s.re := by
    rw [hsre]; have : 0 < (ρ.re - 1 / 2) / c := div_pos (by linarith) hc; linarith
  obtain ⟨ha1, hsa⟩ := exists_toS hs2
  set a : ℂ := 1 - s⁻¹ with ha
  have hAs : A c 0 s = ρ := by
    rw [A, hs]; field_simp; push_cast; ring
  have hGa : G c 0 a = 0 := by
    have hR : riemannZeta₁ ρ = (ρ - 1) * riemannZeta ρ := by
      rw [riemannZeta_eq_inv_sub_mul hρ1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hρ1),
        one_mul]
    rw [G, hsa, hAs, hR, hz, mul_zero]
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at hGa; exact G_zero_ne_zero hc le_rfl hGa
  have hlog : 0 < Real.log ‖a‖⁻¹ := by
    apply Real.log_pos
    rw [one_lt_inv₀ (norm_pos_iff.mpr ha0)]; exact ha1
  obtain ⟨_, hle⟩ := circleIntegrable_and_le_G hc le_rfl {a} (by simpa using hGa)
    (by simpa using ha1)
  rw [Finset.sum_singleton, G_zero, add_zero] at hle
  have h := line_integral_G c 0
  simp only [A_line₀] at h
  rw [h]
  have hπ : 0 < 2 * π := by positivity
  nlinarith

/-! ### Rescaling t = 2a τ -/

lemma integral_scale (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, g u / (a ^ 2 + u ^ 2) = (2 * a)⁻¹ * ∫ t : ℝ, g (2 * a * t) / (1 / 4 + t ^ 2) := by
  have h := Measure.integral_comp_mul_left (fun u => g u / (a ^ 2 + u ^ 2)) (2 * a)
  have e : ∀ t : ℝ, g (2 * a * t) / (a ^ 2 + (2 * a * t) ^ 2)
      = (4 * a ^ 2)⁻¹ * (g (2 * a * t) / (1 / 4 + t ^ 2)) := by
    intro t
    rw [show a ^ 2 + (2 * a * t) ^ 2 = 4 * a ^ 2 * (1 / 4 + t ^ 2) by ring]
    field_simp
  simp only [e, integral_const_mul, smul_eq_mul] at h
  rw [abs_of_pos (by positivity)] at h
  have ha0 : a ≠ 0 := ha.ne'
  field_simp at h ⊢
  linarith

lemma integrable_scale (g : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => g u / (a ^ 2 + u ^ 2))
      ↔ Integrable (fun t : ℝ => g (2 * a * t) / (1 / 4 + t ^ 2)) := by
  rw [← integrable_comp_mul_left_iff (fun u => g u / (a ^ 2 + u ^ 2)) (by positivity : 2 * a ≠ 0)]
  have e : (fun t : ℝ => g (2 * a * t) / (a ^ 2 + (2 * a * t) ^ 2))
      = fun t => (4 * a ^ 2)⁻¹ * (g (2 * a * t) / (1 / 4 + t ^ 2)) := by
    funext t
    rw [show a ^ 2 + (2 * a * t) ^ 2 = 4 * a ^ 2 * (1 / 4 + t ^ 2) by ring]
    field_simp
  show Integrable (fun t : ℝ => g (2 * a * t) / (a ^ 2 + (2 * a * t) ^ 2)) ↔ _
  rw [e]
  constructor
  · intro h
    have := h.const_mul (4 * a ^ 2)
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only
    field_simp
  · intro h
    exact h.const_mul _

/-! ### Theorem 3 (the factor −1/2 + it kept) -/

lemma zeta_mul_line (u : ℝ) :
    riemannZeta (1 / 2 + (u : ℂ) * I) * (-1 / 2 + (u : ℂ) * I) = riemannZeta₁ (1 / 2 + (u : ℂ) * I) := by
  have h1 := line_ne_one' u
  rw [riemannZeta_eq_inv_sub_mul h1, mul_comm, ← mul_assoc,
    show (-1 / 2 + (u : ℂ) * I) = (1 / 2 + (u : ℂ) * I) - 1 by ring,
    mul_inv_cancel₀ (sub_ne_zero.mpr h1), one_mul]

lemma log_R_center (a : ℝ) :
    Real.log ‖riemannZeta₁ ((1 / 2 + 2 * a / 2 : ℝ) : ℂ)‖
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2)‖ := by
  have e : ((1 / 2 + 2 * a / 2 : ℝ) : ℂ) = (a : ℂ) + 1 / 2 := by push_cast; ring
  rw [e]
  by_cases h : (a : ℂ) + 1 / 2 = 1
  · have h0 : (a : ℂ) - 1 / 2 = 0 := by linear_combination h
    rw [h, h0, riemannZeta₁_one]; simp
  · have h' : (a : ℂ) + 1 / 2 - 1 = (a : ℂ) - 1 / 2 := by ring
    rw [riemannZeta_eq_inv_sub_mul h, h', mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (by rw [← h']; exact sub_ne_zero.mpr h), one_mul]

/-- The Thm 3 integrand, as a function of `u`. -/
lemma sbm_mul_integrand_eq (a u : ℝ) :
    Real.log ‖riemannZeta (1 / 2 + (u : ℂ) * I) * (-1 / 2 + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2)
      = (fun x : ℝ => Real.log ‖riemannZeta₁ (1 / 2 + (x : ℂ) * I)‖) u / (a ^ 2 + u ^ 2) := by
  simp only [zeta_mul_line]

/-- **The Thm 3 integrand is integrable**, unconditionally. -/
theorem integrable_sbm_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ =>
      Real.log ‖riemannZeta (1 / 2 + (u : ℂ) * I) * (-1 / 2 + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2)) := by
  simp only [sbm_mul_integrand_eq]
  rw [integrable_scale _ ha]
  exact integrable_R_line (c := 2 * a) (by positivity)

lemma sbm_mul_eq_line {a : ℝ} (ha : 0 < a) :
    a / π * ∫ u : ℝ,
        Real.log ‖riemannZeta (1 / 2 + (u : ℂ) * I) * (-1 / 2 + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2)
      = (2 * π)⁻¹ * ∫ t : ℝ,
          Real.log ‖riemannZeta₁ (1 / 2 + ((2 * a * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2) := by
  simp only [sbm_mul_integrand_eq]
  rw [integral_scale _ ha, ← mul_assoc]
  congr 1
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have ha0 : a ≠ 0 := ha.ne'
  field_simp

/-- **Sekatskii–Beltraminelli–Merlini, Theorem 3 at b = 1/2.** For every a > 0, RH holds iff
(a/π) ∫ log|ζ(1/2 + it)(−1/2 + it)| / (a² + t²) dt = log|ζ(a + 1/2)(a − 1/2)|. -/
theorem riemannHypothesis_iff_sbm_mul {a : ℝ} (ha : 0 < a) :
    RiemannHypothesis ↔
      a / π * ∫ t : ℝ,
          Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I) * (-1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
        = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2)‖ := by
  have hc : 0 < 2 * a := by positivity
  rw [sbm_mul_eq_line ha, ← log_R_center]
  have hπ : 0 < 2 * π := by positivity
  constructor
  · intro hRH
    rw [integral_R_line_of_RH hRH hc, ← mul_assoc, inv_mul_cancel₀ hπ.ne', one_mul]
  · intro h
    apply Psi.rh_of_no_zeros
    intro ρ hρ _ hz
    have hlt := lt_integral_R_line hc hz hρ
    have : 2 * π * ((2 * π)⁻¹ * ∫ t : ℝ,
        Real.log ‖riemannZeta₁ (1 / 2 + ((2 * a * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2))
        = ∫ t : ℝ, Real.log ‖riemannZeta₁ (1 / 2 + ((2 * a * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2) := by
      rw [← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul]
    rw [h] at this
    linarith

/-! ### Theorem 2: the term log|−1/2 + it| -/

lemma A_sub_one_line (c t : ℝ) : A c 0 (1 / 2 + (t : ℂ) * I) - 1 = -1 / 2 + ((c * t : ℝ) : ℂ) * I := by
  rw [A]; push_cast; ring

/-- On the unit circle minus {1}: A(toS w) − 1 = ((1 + c)/2) (w − b) toS w with b = (1 − c)/(1 + c). -/
lemma log_norm_A_sub_one_circle {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    Real.log ‖A c 0 (toS w) - 1‖
      = Real.log ((1 + c) / 2) + Real.log ‖w - (((1 - c) / (1 + c) : ℝ) : ℂ)‖ - Real.log ‖w - 1‖ := by
  have h1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have hc1 : (1 + c : ℝ) ≠ 0 := by linarith
  have hb : ‖(((1 - c) / (1 + c) : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hwb : w - (((1 - c) / (1 + c) : ℝ) : ℂ) ≠ 0 := by
    intro h
    have : w = (((1 - c) / (1 + c) : ℝ) : ℂ) := by linear_combination h
    rw [this] at hw; linarith
  have e : A c 0 (toS w) - 1
      = (((1 + c) / 2 : ℝ) : ℂ) * (w - (((1 - c) / (1 + c) : ℝ) : ℂ)) / (1 - w) := by
    rw [A, toS]
    have hc1' : (1 + c : ℂ) ≠ 0 := by exact_mod_cast hc1
    field_simp
    push_cast
    field_simp
    ring
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
    Real.log_div (mul_ne_zero (by linarith) (norm_ne_zero_iff.mpr hwb)) (norm_ne_zero_iff.mpr h1),
    Real.log_mul (by linarith) (norm_ne_zero_iff.mpr hwb), norm_sub_rev 1 w]

/-- The average of log‖A(toS w) − 1‖ over the unit circle is log((1 + c)/2). -/
lemma circleAverage_log_norm_A_sub_one {c : ℝ} (hc : 0 < c) :
    circleAverage (fun w => Real.log ‖A c 0 (toS w) - 1‖) 0 1 = Real.log ((1 + c) / 2) := by
  set b : ℂ := (((1 - c) / (1 + c) : ℝ) : ℂ) with hbdef
  have hb : ‖b‖ < 1 := by
    rw [hbdef, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hcongr : circleAverage (fun w => Real.log ‖A c 0 (toS w) - 1‖) 0 1
      = circleAverage (fun w => Real.log ((1 + c) / 2) + Real.log ‖w - b‖ - Real.log ‖w - 1‖) 0 1 := by
    unfold circleAverage
    congr 1
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_circleMap_ne_one] with θ hθ _
    exact log_norm_A_sub_one_circle hc (norm_circleMap_one θ) hθ
  rw [hcongr]
  have i1 : CircleIntegrable (fun _ : ℂ => Real.log ((1 + c) / 2)) 0 1 := circleIntegrable_const _ _ _
  have i2 : CircleIntegrable (fun w : ℂ => Real.log ‖w - b‖) 0 1 :=
    circleIntegrable_log_norm_sub_const (a := b) (c := 0) 1
  have i3 : CircleIntegrable (fun w : ℂ => Real.log ‖w - 1‖) 0 1 :=
    circleIntegrable_log_norm_sub_const (a := (1 : ℂ)) (c := 0) 1
  change circleAverage (((fun _ : ℂ => Real.log ((1 + c) / 2)) + fun w => Real.log ‖w - b‖)
    - fun w => Real.log ‖w - 1‖) 0 1 = _
  rw [circleAverage_sub (i1.add i2) i3, circleAverage_add i1 i2, circleAverage_const,
    circleAverage_log_norm_sub_const₀ hb, circleAverage_log_norm_sub_const₁ (by simp)]
  ring

/-- ∫ log‖−1/2 + ict‖ / (1/4 + t²) dt = 2π log((1 + c)/2). -/
lemma integral_log_line_sub_one {c : ℝ} (hc : 0 < c) :
    ∫ t : ℝ, Real.log ‖-1 / 2 + ((c * t : ℝ) : ℂ) * I‖ / (1 / 4 + t ^ 2)
      = 2 * π * Real.log ((1 + c) / 2) := by
  have h := line_integral_eq (fun s => Real.log ‖A c 0 s - 1‖)
  simp only [A_sub_one_line] at h
  rw [h, circleAverage_log_norm_A_sub_one hc]

lemma integrable_log_line_sub_one {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.log ‖-1 / 2 + ((c * t : ℝ) : ℂ) * I‖ / (1 / 4 + t ^ 2)) := by
  have hint := (integrable_inv_quarter.const_mul (Real.log 2 + Real.log (2 + c))).add
    integrable_log_two_add
  refine hint.mono' ?_ (Eventually.of_forall fun t => ?_)
  · have hcont : Continuous fun t : ℝ => (-1 / 2 + ((c * t : ℝ) : ℂ) * I) := by fun_prop
    exact ((Real.measurable_log.comp (measurable_norm.comp hcont.measurable)).div
      (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
  · have hq : 0 < 1 / 4 + t ^ 2 := by positivity
    set z : ℂ := -1 / 2 + ((c * t : ℝ) : ℂ) * I with hz
    have hzre : z.re = -1 / 2 := by simp [hz]
    have hzim : z.im = c * t := by simp [hz]
    have hz1 : 1 / 2 ≤ ‖z‖ := by
      have := Complex.abs_re_le_norm z; rw [hzre] at this; norm_num at this; linarith
    have hz2 : ‖z‖ ≤ (2 + c) * (2 + |t|) := by
      calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ (2 + c) * (2 + |t|) := by
          rw [hzre, hzim, abs_mul, abs_of_pos hc]; norm_num; nlinarith [abs_nonneg t]
    have hl : |Real.log ‖z‖| ≤ Real.log 2 + Real.log (2 + c) + Real.log (2 + |t|) := by
      have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hlc : 0 ≤ Real.log (2 + c) := Real.log_nonneg (by linarith)
      have hlt : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
      rw [abs_le]; constructor
      · have := Real.log_le_log (by norm_num) hz1
        rw [one_div, Real.log_inv] at this; linarith
      · have := Real.log_le_log (by linarith) hz2
        rw [Real.log_mul (by linarith) (by positivity)] at this; linarith
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hq]
    simp only [Pi.add_apply]
    calc |Real.log ‖z‖| / (1 / 4 + t ^ 2)
        ≤ (Real.log 2 + Real.log (2 + c) + Real.log (2 + |t|)) / (1 / 4 + t ^ 2) :=
          div_le_div_of_nonneg_right hl hq.le
      _ = _ := by ring

/-- **The Thm 2 integrand is integrable**, unconditionally. -/
theorem integrable_sbm {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => Real.log ‖riemannZeta (1 / 2 + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2)) := by
  have hP : Integrable (fun u : ℝ => Real.log ‖-1 / 2 + (u : ℂ) * I‖ / (a ^ 2 + u ^ 2)) := by
    have h := (integrable_scale (fun x : ℝ => Real.log ‖-1 / 2 + (x : ℂ) * I‖) ha).mpr
      (integrable_log_line_sub_one (c := 2 * a) (by positivity))
    exact h
  refine ((integrable_sbm_mul ha).sub hP).congr ?_
  filter_upwards [ae_zeta_line_ne_zero] with u hu
  have hne : (-1 / 2 + (u : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  simp only [Pi.sub_apply]
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hne)]
  ring

lemma sbm_eq_sbm_mul_sub {a : ℝ} (ha : 0 < a) :
    a / π * ∫ u : ℝ, Real.log ‖riemannZeta (1 / 2 + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2)
      = a / π * (∫ u : ℝ,
          Real.log ‖riemannZeta (1 / 2 + (u : ℂ) * I) * (-1 / 2 + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2))
        - Real.log (a + 1 / 2) := by
  have hP : Integrable (fun u : ℝ => Real.log ‖-1 / 2 + (u : ℂ) * I‖ / (a ^ 2 + u ^ 2)) :=
    (integrable_scale (fun x : ℝ => Real.log ‖-1 / 2 + (x : ℂ) * I‖) ha).mpr
      (integrable_log_line_sub_one (c := 2 * a) (by positivity))
  have hsplit : ∫ u : ℝ,
        Real.log ‖riemannZeta (1 / 2 + (u : ℂ) * I) * (-1 / 2 + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2)
      = (∫ u : ℝ, Real.log ‖riemannZeta (1 / 2 + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2))
        + ∫ u : ℝ, Real.log ‖-1 / 2 + (u : ℂ) * I‖ / (a ^ 2 + u ^ 2) := by
    rw [← integral_add (integrable_sbm ha) hP]
    apply integral_congr_ae
    filter_upwards [ae_zeta_line_ne_zero] with u hu
    have hne : (-1 / 2 + (u : ℂ) * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hne)]
    ring
  have hval : a / π * ∫ u : ℝ, Real.log ‖-1 / 2 + (u : ℂ) * I‖ / (a ^ 2 + u ^ 2)
      = Real.log (a + 1 / 2) := by
    rw [integral_scale (fun x : ℝ => Real.log ‖-1 / 2 + (x : ℂ) * I‖) ha]
    have h := integral_log_line_sub_one (c := 2 * a) (by positivity)
    rw [h, show (1 + 2 * a) / 2 = a + 1 / 2 by ring]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
  have h2 := congrArg (fun x => a / π * x) hsplit
  rw [mul_add] at h2
  linarith

lemma log_rhs_div {a : ℝ} (ha : 0 < a) :
    Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2) / ((a : ℂ) + 1 / 2)‖
      = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2)‖ - Real.log (a + 1 / 2) := by
  have hn : ‖(a : ℂ) + 1 / 2‖ = a + 1 / 2 := by
    rw [show (a : ℂ) + 1 / 2 = ((a + 1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  rw [norm_div, hn]
  by_cases h : a = 1 / 2
  · subst h
    norm_num
  · have hR := R_real_ne_zero (x := a + 1 / 2) (by linarith)
    have hx : ((a + 1 / 2 : ℝ) : ℂ) ≠ 1 := by
      intro h1; apply h; have := congrArg Complex.re h1; simp at this; linarith
    have e : riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2) = riemannZeta₁ ((a + 1 / 2 : ℝ) : ℂ) := by
      have h2 : ((a + 1 / 2 : ℝ) : ℂ) = (a : ℂ) + 1 / 2 := by push_cast; ring
      rw [← h2, riemannZeta_eq_inv_sub_mul hx, mul_comm, ← mul_assoc,
        show ((a : ℂ) - 1 / 2) = ((a + 1 / 2 : ℝ) : ℂ) - 1 by push_cast; ring,
        mul_inv_cancel₀ (sub_ne_zero.mpr hx), one_mul]
    rw [e, Real.log_div (norm_ne_zero_iff.mpr hR) (by linarith)]

/-- **Merlini's criterion** (Sekatskii–Beltraminelli–Merlini, Theorem 2 at b = 1/2). For every
a > 0, RH holds iff (a/π) ∫ log|ζ(1/2 + it)| / (a² + t²) dt = log|ζ(a + 1/2)(a − 1/2)/(a + 1/2)|.
(The integrand is integrable: `integrable_sbm`.) -/
theorem riemannHypothesis_iff_sbm {a : ℝ} (ha : 0 < a) :
    RiemannHypothesis ↔
      a / π * ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
        = Real.log ‖riemannZeta ((a : ℂ) + 1 / 2) * ((a : ℂ) - 1 / 2) / ((a : ℂ) + 1 / 2)‖ := by
  rw [sbm_eq_sbm_mul_sub ha, log_rhs_div ha]
  refine (riemannHypothesis_iff_sbm_mul ha).trans ⟨fun h => by linarith, fun h => by linarith⟩

end LeanClassics.SBM
