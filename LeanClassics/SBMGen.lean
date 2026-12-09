/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SBMGen.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**Sekatskii–Beltraminelli–Merlini, Theorems 2, 3 and 4 on every line Re s = b, 1/2 ≤ b < 1**
(S. K. Sekatskii, S. Beltraminelli, D. Merlini, *A few equalities involving integrals of the logarithm
of the Riemann ζ-function and equivalent to the Riemann hypothesis I*, arXiv:0806.1596; Theorem 2 is
credited there to Merlini). For real a > 0 and 1/2 ≤ b < 1, ζ has no zero with Re s > b if and only if

  (a/π) ∫_ℝ log|ζ(b + it)| / (a² + t²) dt = log|ζ(a + b)(a + b − 1)/(a − b + 1)|        (Thm 2)
  (a/π) ∫_ℝ log|ζ(b + it)(b − 1 + it)| / (a² + t²) dt = log|ζ(a + b)(a + b − 1)|        (Thm 3)

and, for 0 ≤ α < 1/2 (Thm 3 with a + b = 1, b = 1/2 + α),

  ∫_ℝ log|ζ(1/2 + α + it)(−1/2 + α + it)| / ((1/2 − α)² + t²) dt = 0                     (Thm 4).

At b = 1/2 these are RH (`riemannHypothesis_iff_zeroFreeRight_half`; `LeanClassics.SBM` has that case).
For b ∈ (1/2, 1) they characterise the zero-free half-planes Re s > b. Where a + b = 1 the right sides
contain the factor a + b − 1 = 0 and Lean's `Real.log 0 = 0`; the true value there is
log|lim_{s→1}(s − 1)ζ(s)| = log 1 = 0, so the statements hold there too (the paper's Thm 3 excludes
a + b = 1 and states that case separately as Thm 4).

Proof. As in `LeanClassics.SBM` with the disc map A(s) = 1/2 + δ + c(s − 1/2) at δ = b − 1/2, which
sends the line Re s = 1/2 to Re s = b:
* (⇐, unconditional) Jensen + Fatou (`SBM.circleIntegrable_and_le_G`, valid for δ ≥ 0): a zero ρ of ζ
  with Re ρ > b adds log‖a‖⁻¹ > 0 (`lt_integral_R_line`);
* (⇒) the exact identity on the shifted lines Re s = b + ε (`SBMGen.circleAverage_log_norm_G`) and
  dominated convergence ε → 0, with the majorant `abs_log_norm_R_shift_le` from the near-monotonicity
  `SBMGen.log_norm_zeta_ge`, both proved from "no zeros right of b" alone (`SBMGenBase`).
For Thm 2, (a/π) ∫ log|b − 1 + it| / (a² + t²) dt = log(a − b + 1) (`sbm_log_lineb_sub_one`).
-/
import LeanClassics.SBMGenDisc

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.SBMGen

open LeanClassics.BSY LeanClassics.SBM

/-! ### The line Re s = b -/

lemma lineb_ne_one {b : ℝ} (hb1 : b < 1) (x : ℝ) : (b : ℂ) + (x : ℂ) * I ≠ 1 := by
  intro h; have := congrArg Complex.re h; simp at this; linarith

/-- The zeros of ζ on the line Re s = b, pulled back by t ↦ ct, form a null set. -/
lemma ae_zeta_lineb_ne_zero {b : ℝ} (hb1 : b < 1) {c : ℝ} (hc : c ≠ 0) :
    ∀ᵐ t : ℝ, riemannZeta ((b : ℂ) + ((c * t : ℝ) : ℂ) * I) ≠ 0 := by
  have hA : AnalyticOnNhd ℂ riemannZeta₁ univ :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd isOpen_univ
  have hcod := hA.preimage_zero_mem_codiscrete (x := 1) (by simp)
  have hdisc : IsDiscrete (riemannZeta₁ ⁻¹' {0}) := by
    have h0 := isDiscrete_of_codiscreteWithin (U := univ) (s := riemannZeta₁ ⁻¹' {0}) hcod
    rwa [Set.inter_univ] at h0
  have hcount : (riemannZeta₁ ⁻¹' {0}).Countable :=
    (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
  have hinj : Function.Injective (fun t : ℝ => ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)) := by
    intro x y h
    have := congrArg Complex.im h
    simp at this
    rcases this with h1 | h1
    · exact h1
    · exact absurd h1 hc
  have hcount' : ((fun t : ℝ => ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)) ⁻¹'
      (riemannZeta₁ ⁻¹' {0})).Countable := hcount.preimage hinj
  rw [ae_iff]
  refine measure_mono_null ?_ (hcount'.measure_zero volume)
  intro t ht
  simp only [mem_ofPred_eq, not_not] at ht
  simp only [mem_preimage, mem_singleton_iff]
  rw [riemannZeta_eq_inv_sub_mul (lineb_ne_one hb1 _)] at ht
  rcases mul_eq_zero.mp ht with h | h
  · exact absurd (inv_eq_zero.mp h) (sub_ne_zero.mpr (lineb_ne_one hb1 _))
  · exact h

lemma ae_zeta_lineb_ne_zero' {b : ℝ} (hb1 : b < 1) :
    ∀ᵐ t : ℝ, riemannZeta ((b : ℂ) + (t : ℂ) * I) ≠ 0 := by
  simpa using ae_zeta_lineb_ne_zero hb1 (c := 1) one_ne_zero

lemma A_line_b (b c δ t : ℝ) :
    A c (b - 1 / 2 + δ) (1 / 2 + (t : ℂ) * I) = (b : ℂ) + ((c * t : ℝ) : ℂ) * I + δ := by
  rw [A]; push_cast; ring

lemma A_line_b₀ (b c t : ℝ) :
    A c (b - 1 / 2) (1 / 2 + (t : ℂ) * I) = (b : ℂ) + ((c * t : ℝ) : ℂ) * I := by
  rw [A]; push_cast; ring

/-- **The exact identity on the shifted line Re s = b + ε**, given no zeros right of `b`. -/
theorem line_integral_shift {b : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I + ε)‖ / (1 / 4 + t ^ 2)
      = 2 * π * Real.log ‖riemannZeta₁ ((b + ε + c / 2 : ℝ) : ℂ)‖ := by
  have h := line_integral_G c (b - 1 / 2 + ε)
  simp only [A_line_b] at h
  rw [h, (circleAverage_log_norm_G hH hb hb1 hc (δ := b - 1 / 2 + ε) (by linarith)
    (by linarith)).2, show (1 / 2 + (b - 1 / 2 + ε) + c / 2 : ℝ) = b + ε + c / 2 by ring]

/-- The pointwise majorant on the shifted lines, at t with (b + it − 1)ζ(b + it) ≠ 0. -/
lemma abs_log_norm_R_shift_le {b : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    {t : ℝ} (ht : riemannZeta₁ ((b : ℂ) + t * I) ≠ 0) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ (1 - b) / 2) :
    |Real.log ‖riemannZeta₁ ((b : ℂ) + t * I + ε)‖|
      ≤ |Real.log ((1 - b) / 2)| + 5 + 2 * Real.log (2 + |t|)
        + |Real.log ‖riemannZeta₁ ((b : ℂ) + t * I)‖| := by
  set σ : ℝ := b + ε with hσ
  have hs : (b : ℂ) + t * I + ε = (σ : ℂ) + t * I := by rw [hσ]; push_cast; ring
  rw [hs]
  set s : ℂ := (σ : ℂ) + t * I with hsdef
  set s₀ : ℂ := (b : ℂ) + t * I with hs₀def
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hs₀re : s₀.re = b := by simp [hs₀def]
  have hs₀im : s₀.im = t := by simp [hs₀def]
  have hσ1 : σ ≤ (b + 1) / 2 := by rw [hσ]; linarith
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hsdef] at this; linarith
  have hs₀1 : s₀ ≠ 1 := lineb_ne_one hb1 t
  have hz : riemannZeta s ≠ 0 := zeta_ne_zero hH (by rw [hsre]; linarith)
  have hz₀ : riemannZeta s₀ ≠ 0 := by
    intro h0; apply ht
    rw [show riemannZeta₁ s₀ = (s₀ - 1) * riemannZeta s₀ by
      rw [riemannZeta_eq_inv_sub_mul hs₀1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs₀1),
        one_mul], h0, mul_zero]
  have e := log_norm_R_eq hs1 hz
  have e₀ := log_norm_R_eq hs₀1 hz₀
  set d : ℝ := (1 - b) / 2 with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set L : ℝ := Real.log (2 + |t|) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith [abs_nonneg t])
  -- ‖s − 1‖ and ‖s₀ − 1‖ lie in [d, 2 + |t|]
  have hn_low : ∀ x : ℝ, x ≤ (b + 1) / 2 → d ≤ ‖(x : ℂ) + t * I - 1‖ := by
    intro x hx
    have := Complex.abs_re_le_norm ((x : ℂ) + t * I - 1)
    simp at this; rw [abs_of_neg (by linarith)] at this; linarith
  have hn_up : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖(x : ℂ) + t * I - 1‖ ≤ 2 + |t| := by
    intro x hx0 hx1
    calc ‖(x : ℂ) + t * I - 1‖ ≤ |((x : ℂ) + t * I - 1).re| + |((x : ℂ) + t * I - 1).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 + |t| := by simp; rw [abs_of_nonpos (by linarith)]; linarith
  have hlog_s1 : Real.log d ≤ Real.log ‖s - 1‖ :=
    Real.log_le_log hd0 (hn_low σ hσ1)
  have hlog_s01 : Real.log ‖s₀ - 1‖ ≤ L :=
    Real.log_le_log (by linarith [hn_low b (by linarith)]) (hn_up b (by linarith) hb1.le)
  -- upper bound for log‖R s‖
  have hns : ‖s‖ ≤ 1 + |t| := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 + |t| := by rw [hsre, hsim, abs_of_pos (by linarith)]; linarith
  have hR0 : riemannZeta₁ s ≠ 0 := R_ne_zero hH (by rw [hsre]; linarith)
  have hup : Real.log ‖riemannZeta₁ s‖ ≤ Real.log 4 + 2 * L := by
    have hB := norm_riemannZeta₁_le (s := s) (by rw [hsre]; linarith)
    have hb' : ‖riemannZeta₁ s‖ ≤ 4 * (2 + |t|) ^ 2 := by
      refine hB.trans ?_
      have h := pow_le_pow_left₀ (by positivity) (show 1 + ‖s‖ ≤ 2 + |t| by linarith) 2
      linarith
    calc Real.log ‖riemannZeta₁ s‖ ≤ Real.log (4 * (2 + |t|) ^ 2) :=
          Real.log_le_log (norm_pos_iff.mpr hR0) hb'
      _ = Real.log 4 + 2 * L := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
  -- lower bound
  have hlow := log_norm_zeta_ge hH hb hb1 (t := t) hz₀ (σ := σ) (by linarith) hσ1
  have hBt : (σ - b) * B t ≤ 3 + L := by
    have hB0 : 0 ≤ B t := by
      unfold B; have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + |t| by linarith [abs_nonneg t])
      linarith
    have h1 : (σ - b) * B t ≤ (1 / 4) * B t := mul_le_mul_of_nonneg_right (by linarith) hB0
    have h2 : Real.log (1 + |t|) ≤ L := Real.log_le_log (by positivity) (by linarith)
    have h3 : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    unfold B at h1 ⊢; linarith
  have hl4 : Real.log 4 ≤ 2 := by
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hl4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have ha1 := le_abs_self (Real.log d)
  have ha2 := neg_abs_le (Real.log d)
  have ha3 := neg_abs_le (Real.log ‖riemannZeta₁ s₀‖)
  have ha4 := abs_nonneg (Real.log ‖riemannZeta₁ s₀‖)
  rw [abs_le]
  constructor <;> linarith

/-- **Unconditionally**, the line integrand on Re s = b is integrable. -/
theorem integrable_R_line {b : ℝ} (hb : 1 / 2 ≤ b) {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ =>
      Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2)) := by
  have h := (integrable_line_G c (b - 1 / 2)).mpr (circleIntegrable_and_le_G hc (by linarith) ∅
    (by simp) (by simp)).1
  simpa only [A_line_b₀] using h

/-- **Given no zeros right of `b`**, ∫ log‖R(b + ict)‖ / (1/4 + t²) dt = 2π log‖R(b + c/2)‖. -/
theorem integral_R_line {b : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1) {c : ℝ}
    (hc : 0 < c) :
    ∫ t : ℝ, Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2)
      = 2 * π * Real.log ‖riemannZeta₁ ((b + c / 2 : ℝ) : ℂ)‖ := by
  set εn : ℕ → ℝ := fun n => (1 - b) / 2 * δn n with hεn
  have hεpos : ∀ n, 0 < εn n := fun n => mul_pos (by linarith) (δn_pos n)
  have hεle : ∀ n, εn n ≤ (1 - b) / 2 := by
    intro n
    have := δn_le n
    have h1 : (1 - b) / 2 * δn n ≤ (1 - b) / 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    simp only [hεn]; linarith
  have hεle1 : ∀ n, εn n ≤ 1 := fun n => (hεle n).trans (by linarith)
  have hεto : Tendsto εn atTop (𝓝 0) := by
    have := tendsto_δn.const_mul ((1 - b) / 2)
    rwa [mul_zero] at this
  set F : ℕ → ℝ → ℝ := fun n t =>
    Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I + εn n)‖ / (1 / 4 + t ^ 2) with hF
  set f : ℝ → ℝ := fun t =>
    Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2) with hf
  set K₀ : ℝ := |Real.log ((1 - b) / 2)| + 5 with hK₀
  set Gm : ℝ → ℝ := fun t => (K₀ + 2 * Real.log (2 + c)) * (1 / (1 / 4 + t ^ 2))
      + 2 * (Real.log (2 + |t|) / (1 / 4 + t ^ 2)) + |f t| with hGm
  have hGint : Integrable Gm := by
    have h1 := integrable_inv_quarter.const_mul (K₀ + 2 * Real.log (2 + c))
    have h2 := integrable_log_two_add.const_mul 2
    have h3 := (integrable_R_line hb hc).abs
    exact (h1.add h2).add h3
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) := by
    intro n
    have hcont : Continuous fun t : ℝ => ((b : ℂ) + ((c * t : ℝ) : ℂ) * I + (εn n : ℂ)) := by
      fun_prop
    exact ((Real.measurable_log.comp (measurable_norm.comp
      (differentiable_riemannZeta₁.continuous.measurable.comp hcont.measurable))).div
      (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
  have hRne : ∀ t : ℝ, riemannZeta ((b : ℂ) + ((c * t : ℝ) : ℂ) * I) ≠ 0 →
      riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I) ≠ 0 := by
    intro t ht
    have h1 := lineb_ne_one hb1 (c * t)
    rw [show riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)
        = ((b : ℂ) + ((c * t : ℝ) : ℂ) * I - 1) * riemannZeta ((b : ℂ) + ((c * t : ℝ) : ℂ) * I) by
      rw [riemannZeta_eq_inv_sub_mul h1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h1),
        one_mul]]
    exact mul_ne_zero (sub_ne_zero.mpr h1) ht
  have hbound : ∀ n, ∀ᵐ t, ‖F n t‖ ≤ Gm t := by
    intro n
    filter_upwards [ae_zeta_lineb_ne_zero hb1 hc.ne'] with t ht
    have hq : 0 < 1 / 4 + t ^ 2 := by positivity
    have hL := abs_log_norm_R_shift_le hH hb hb1 (t := c * t) (hRne t ht) (hεpos n) (hεle n)
    have hlog : Real.log (2 + |c * t|) ≤ Real.log (2 + c) + Real.log (2 + |t|) := by
      rw [← Real.log_mul (by linarith) (by positivity)]
      apply Real.log_le_log (by positivity)
      rw [abs_mul, abs_of_pos hc]
      nlinarith [abs_nonneg t]
    set Lz := |Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)‖| with hLz
    have hft : |f t| = Lz / (1 / 4 + t ^ 2) := by
      simp only [hf, hLz]; rw [abs_div, abs_of_pos hq]
    simp only [hF, hGm, Real.norm_eq_abs, abs_div, abs_of_pos hq, hft]
    have hnum : |Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I + εn n)‖|
        ≤ (K₀ + 2 * Real.log (2 + c)) + 2 * Real.log (2 + |t|) + Lz := by
      rw [hK₀]; linarith
    calc |Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I + εn n)‖| / (1 / 4 + t ^ 2)
        ≤ ((K₀ + 2 * Real.log (2 + c)) + 2 * Real.log (2 + |t|) + Lz) / (1 / 4 + t ^ 2) :=
          div_le_div_of_nonneg_right hnum hq.le
      _ = (K₀ + 2 * Real.log (2 + c)) * (1 / (1 / 4 + t ^ 2))
            + 2 * (Real.log (2 + |t|) / (1 / 4 + t ^ 2)) + Lz / (1 / 4 + t ^ 2) := by ring
  have hlim : ∀ᵐ t, Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_zeta_lineb_ne_zero hb1 hc.ne'] with t ht
    have hR := hRne t ht
    have hcv : Tendsto (fun n => ((b : ℂ) + ((c * t : ℝ) : ℂ) * I + εn n)) atTop
        (𝓝 ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)) := by
      have := (tendsto_const_nhds (x := ((b : ℂ) + ((c * t : ℝ) : ℂ) * I))).add
        ((Complex.continuous_ofReal.tendsto 0).comp hεto)
      simpa using this
    exact (((Real.continuousAt_log (norm_ne_zero_iff.mpr hR)).tendsto.comp
      ((continuous_norm.tendsto _).comp
        ((differentiable_riemannZeta₁.continuous.tendsto _).comp hcv))).div_const _)
  have hDCT := tendsto_integral_of_dominated_convergence Gm hFmeas hGint hbound hlim
  have hval : ∀ n, ∫ t, F n t
      = 2 * π * Real.log ‖riemannZeta₁ ((b + εn n + c / 2 : ℝ) : ℂ)‖ := fun n =>
    line_integral_shift hH hb hb1 hc (hεpos n) (hεle1 n)
  have hto : Tendsto (fun n => ∫ t, F n t) atTop
      (𝓝 (2 * π * Real.log ‖riemannZeta₁ ((b + c / 2 : ℝ) : ℂ)‖)) := by
    simp only [hval]
    have hr : Tendsto (fun n => b + εn n + c / 2) atTop (𝓝 (b + 0 + c / 2)) :=
      (hεto.const_add b).add_const (c / 2)
    rw [add_zero] at hr
    have hcv : Tendsto (fun n => ((b + εn n + c / 2 : ℝ) : ℂ)) atTop
        (𝓝 ((b + c / 2 : ℝ) : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hr
    have hR0 : riemannZeta₁ ((b + c / 2 : ℝ) : ℂ) ≠ 0 := R_real_ne_zero (by linarith)
    exact ((Real.continuousAt_log (norm_ne_zero_iff.mpr hR0)).tendsto.comp
      ((continuous_norm.tendsto _).comp
        ((differentiable_riemannZeta₁.continuous.tendsto _).comp hcv))).const_mul (2 * π)
  exact tendsto_nhds_unique hDCT hto

/-- **Unconditionally**, a zero of ζ with Re ρ > b makes the line integral on Re s = b exceed
2π log‖R(b + c/2)‖. -/
theorem lt_integral_R_line {b : ℝ} (hb : 1 / 2 ≤ b) {c : ℝ} (hc : 0 < c) {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hρ : b < ρ.re) :
    2 * π * Real.log ‖riemannZeta₁ ((b + c / 2 : ℝ) : ℂ)‖
      < ∫ t : ℝ, Real.log ‖riemannZeta₁ ((b : ℂ) + ((c * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2) := by
  have hρ1 : ρ ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  set s : ℂ := 1 / 2 + (ρ - b) / c with hs
  have hsre : s.re = 1 / 2 + (ρ.re - b) / c := by
    rw [hs, Complex.add_re, Complex.div_ofReal_re]; simp
  have hs2 : 1 / 2 < s.re := by
    rw [hsre]; have : 0 < (ρ.re - b) / c := div_pos (by linarith) hc; linarith
  obtain ⟨ha1, hsa⟩ := exists_toS hs2
  set a : ℂ := 1 - s⁻¹ with ha
  have hAs : A c (b - 1 / 2) s = ρ := by
    rw [A, hs]; field_simp; push_cast; ring
  have hGa : G c (b - 1 / 2) a = 0 := by
    have hR : riemannZeta₁ ρ = (ρ - 1) * riemannZeta ρ := by
      rw [riemannZeta_eq_inv_sub_mul hρ1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hρ1),
        one_mul]
    rw [G, hsa, hAs, hR, hz, mul_zero]
  have ha0 : a ≠ 0 := by
    intro h0; rw [h0] at hGa; exact G_zero_ne_zero hc (by linarith) hGa
  have hlog : 0 < Real.log ‖a‖⁻¹ := by
    apply Real.log_pos
    rw [one_lt_inv₀ (norm_pos_iff.mpr ha0)]; exact ha1
  obtain ⟨_, hle⟩ := circleIntegrable_and_le_G hc (δ := b - 1 / 2) (by linarith) {a}
    (by simpa using hGa) (by simpa using ha1)
  rw [Finset.sum_singleton, G_zero, show (1 / 2 + (b - 1 / 2) + c / 2 : ℝ) = b + c / 2 by ring]
    at hle
  have h := line_integral_G c (b - 1 / 2)
  simp only [A_line_b₀] at h
  rw [h]
  have hπ : 0 < 2 * π := by positivity
  nlinarith

/-! ### Rescaling t = 2a τ and the theorems -/

lemma zeta_mul_lineb {b : ℝ} (hb1 : b < 1) (u : ℝ) :
    riemannZeta ((b : ℂ) + (u : ℂ) * I) * ((b : ℂ) - 1 + (u : ℂ) * I)
      = riemannZeta₁ ((b : ℂ) + (u : ℂ) * I) := by
  have h1 := lineb_ne_one hb1 u
  rw [riemannZeta_eq_inv_sub_mul h1, mul_comm, ← mul_assoc,
    show ((b : ℂ) - 1 + (u : ℂ) * I) = ((b : ℂ) + (u : ℂ) * I) - 1 by ring,
    mul_inv_cancel₀ (sub_ne_zero.mpr h1), one_mul]

lemma log_R_center_b (a b : ℝ) :
    Real.log ‖riemannZeta₁ ((b + 2 * a / 2 : ℝ) : ℂ)‖
      = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1)‖ := by
  have e : ((b + 2 * a / 2 : ℝ) : ℂ) = (a : ℂ) + b := by push_cast; ring
  rw [e]
  by_cases h : (a : ℂ) + b = 1
  · have h0 : (a : ℂ) + b - 1 = 0 := by rw [h]; ring
    rw [h0, mul_zero, h, riemannZeta₁_one]; simp
  · rw [riemannZeta_eq_inv_sub_mul h, mul_comm, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr h), one_mul]

/-- The Thm 3 integrand on Re s = b, as a function of `u`. -/
lemma sbm_mul_integrand_eq_b {b : ℝ} (hb1 : b < 1) (a u : ℝ) :
    Real.log ‖riemannZeta ((b : ℂ) + (u : ℂ) * I) * ((b : ℂ) - 1 + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2)
      = (fun x : ℝ => Real.log ‖riemannZeta₁ ((b : ℂ) + (x : ℂ) * I)‖) u / (a ^ 2 + u ^ 2) := by
  simp only [zeta_mul_lineb hb1]

/-- **The Thm 3 integrand on Re s = b is integrable**, unconditionally. -/
theorem integrable_sbm_mul_b {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) :
    Integrable (fun u : ℝ =>
      Real.log ‖riemannZeta ((b : ℂ) + (u : ℂ) * I) * ((b : ℂ) - 1 + (u : ℂ) * I)‖
        / (a ^ 2 + u ^ 2)) := by
  simp only [sbm_mul_integrand_eq_b hb1]
  rw [integrable_scale _ ha]
  exact integrable_R_line hb (c := 2 * a) (by positivity)

lemma sbm_mul_eq_line_b {a b : ℝ} (ha : 0 < a) (hb1 : b < 1) :
    a / π * ∫ u : ℝ,
        Real.log ‖riemannZeta ((b : ℂ) + (u : ℂ) * I) * ((b : ℂ) - 1 + (u : ℂ) * I)‖
          / (a ^ 2 + u ^ 2)
      = (2 * π)⁻¹ * ∫ t : ℝ,
          Real.log ‖riemannZeta₁ ((b : ℂ) + ((2 * a * t : ℝ) : ℂ) * I)‖ / (1 / 4 + t ^ 2) := by
  simp only [sbm_mul_integrand_eq_b hb1]
  rw [integral_scale _ ha, ← mul_assoc]
  congr 1
  have hπ : π ≠ 0 := Real.pi_ne_zero
  have ha0 : a ≠ 0 := ha.ne'
  field_simp

/-- **Sekatskii–Beltraminelli–Merlini, Theorem 3, on the line Re s = b.** For a > 0 and
1/2 ≤ b < 1, ζ has no zero with Re s > b iff
(a/π) ∫ log|ζ(b + it)(b − 1 + it)| / (a² + t²) dt = log|ζ(a + b)(a + b − 1)|. -/
theorem zeroFreeRight_iff_sbm_mul {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) :
    ZeroFreeRight b ↔
      a / π * ∫ t : ℝ,
          Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I) * ((b : ℂ) - 1 + (t : ℂ) * I)‖
            / (a ^ 2 + t ^ 2)
        = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1)‖ := by
  have hc : 0 < 2 * a := by positivity
  rw [sbm_mul_eq_line_b ha hb1, ← log_R_center_b]
  have hπ : 0 < 2 * π := by positivity
  constructor
  · intro hH
    rw [integral_R_line hH hb hb1 hc, ← mul_assoc, inv_mul_cancel₀ hπ.ne', one_mul]
  · intro h ρ hz
    by_contra hρ
    push Not at hρ
    have hlt := lt_integral_R_line hb hc hz hρ
    have h2 := congrArg (fun x => 2 * π * x) h
    rw [← mul_assoc, mul_inv_cancel₀ hπ.ne', one_mul] at h2
    linarith

/-! ### Theorem 2: the term log|b − 1 + it| -/

lemma log_norm_lineb_sub_one {b : ℝ} (hb1 : b < 1) (a t : ℝ) :
    Real.log ‖(b : ℂ) - 1 + ((2 * a * t : ℝ) : ℂ) * I‖
      = Real.log (2 * (1 - b)) + Real.log ‖-1 / 2 + ((a / (1 - b) * t : ℝ) : ℂ) * I‖ := by
  have hb' : (1 - b) ≠ 0 := by linarith
  have hbC : (1 : ℂ) - (b : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; exact_mod_cast hb'
  have hne' : ∀ r : ℝ, (-1 / 2 + (r : ℂ) * I) ≠ 0 := by
    intro r h; have := congrArg Complex.re h; simp at this
  have hne := hne' (a / (1 - b) * t)
  have e : (b : ℂ) - 1 + ((2 * a * t : ℝ) : ℂ) * I
      = ((2 * (1 - b) : ℝ) : ℂ) * (-1 / 2 + ((a / (1 - b) * t : ℝ) : ℂ) * I) := by
    push_cast; field_simp; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
    Real.log_mul (by linarith) (norm_ne_zero_iff.mpr hne)]

lemma integral_inv_quarter : ∫ t : ℝ, 1 / (1 / 4 + t ^ 2) = 2 * π := by
  have h := line_integral_eq (fun _ => (1 : ℝ))
  rw [h, circleAverage_const, mul_one]

/-- (a/π) ∫ log|b − 1 + it| / (a² + t²) dt = log(a − b + 1), and the integrand is integrable. -/
lemma sbm_log_lineb_sub_one {a b : ℝ} (ha : 0 < a) (hb1 : b < 1) :
    Integrable (fun u : ℝ => Real.log ‖(b : ℂ) - 1 + (u : ℂ) * I‖ / (a ^ 2 + u ^ 2)) ∧
      a / π * ∫ u : ℝ, Real.log ‖(b : ℂ) - 1 + (u : ℂ) * I‖ / (a ^ 2 + u ^ 2)
        = Real.log (a - b + 1) := by
  have hb' : 0 < 1 - b := by linarith
  set c' : ℝ := a / (1 - b) with hc'
  have hc'0 : 0 < c' := div_pos ha hb'
  have hfun : (fun t : ℝ => (fun x : ℝ => Real.log ‖(b : ℂ) - 1 + (x : ℂ) * I‖) (2 * a * t)
      / (1 / 4 + t ^ 2))
      = fun t => Real.log (2 * (1 - b)) * (1 / (1 / 4 + t ^ 2))
          + Real.log ‖-1 / 2 + ((c' * t : ℝ) : ℂ) * I‖ / (1 / 4 + t ^ 2) := by
    funext t
    show Real.log ‖(b : ℂ) - 1 + ((2 * a * t : ℝ) : ℂ) * I‖ / (1 / 4 + t ^ 2) = _
    rw [log_norm_lineb_sub_one hb1 a t, hc']
    ring
  have hi1 := integrable_inv_quarter.const_mul (Real.log (2 * (1 - b)))
  have hi2 := integrable_log_line_sub_one hc'0
  refine ⟨?_, ?_⟩
  · have : Integrable (fun u : ℝ =>
        (fun x : ℝ => Real.log ‖(b : ℂ) - 1 + (x : ℂ) * I‖) u / (a ^ 2 + u ^ 2)) := by
      rw [integrable_scale _ ha, hfun]
      exact hi1.add hi2
    exact this
  · have hs := integral_scale (fun x : ℝ => Real.log ‖(b : ℂ) - 1 + (x : ℂ) * I‖) ha
    rw [hs]
    have hfun' : (fun t : ℝ => Real.log ‖(b : ℂ) - 1 + ((2 * a * t : ℝ) : ℂ) * I‖
        / (1 / 4 + t ^ 2))
        = fun t => Real.log (2 * (1 - b)) * (1 / (1 / 4 + t ^ 2))
            + Real.log ‖-1 / 2 + ((c' * t : ℝ) : ℂ) * I‖ / (1 / 4 + t ^ 2) := hfun
    rw [hfun', integral_add hi1 hi2, integral_const_mul, integral_inv_quarter,
      integral_log_line_sub_one hc'0]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    have ha0 : a ≠ 0 := ha.ne'
    have e1 : a / π * ((2 * a)⁻¹ * (Real.log (2 * (1 - b)) * (2 * π)
        + 2 * π * Real.log ((1 + c') / 2)))
        = Real.log (2 * (1 - b)) + Real.log ((1 + c') / 2) := by
      field_simp
    rw [e1, ← Real.log_mul (by linarith) (by linarith)]
    congr 1
    rw [hc']
    field_simp
    ring

/-- **The Thm 2 integrand on Re s = b is integrable**, unconditionally. -/
theorem integrable_sbm_b {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) :
    Integrable (fun u : ℝ => Real.log ‖riemannZeta ((b : ℂ) + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2)) := by
  refine ((integrable_sbm_mul_b ha hb hb1).sub (sbm_log_lineb_sub_one ha hb1).1).congr ?_
  filter_upwards [ae_zeta_lineb_ne_zero' hb1] with u hu
  have hne : ((b : ℂ) - 1 + (u : ℂ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  simp only [Pi.sub_apply]
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hne)]
  ring

lemma sbm_eq_sbm_mul_sub_b {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) :
    a / π * ∫ u : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2)
      = a / π * (∫ u : ℝ,
          Real.log ‖riemannZeta ((b : ℂ) + (u : ℂ) * I) * ((b : ℂ) - 1 + (u : ℂ) * I)‖
            / (a ^ 2 + u ^ 2))
        - Real.log (a - b + 1) := by
  obtain ⟨hP, hval⟩ := sbm_log_lineb_sub_one ha hb1
  have hsplit : ∫ u : ℝ,
        Real.log ‖riemannZeta ((b : ℂ) + (u : ℂ) * I) * ((b : ℂ) - 1 + (u : ℂ) * I)‖
          / (a ^ 2 + u ^ 2)
      = (∫ u : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (u : ℂ) * I)‖ / (a ^ 2 + u ^ 2))
        + ∫ u : ℝ, Real.log ‖(b : ℂ) - 1 + (u : ℂ) * I‖ / (a ^ 2 + u ^ 2) := by
    rw [← integral_add (integrable_sbm_b ha hb hb1) hP]
    apply integral_congr_ae
    filter_upwards [ae_zeta_lineb_ne_zero' hb1] with u hu
    have hne : ((b : ℂ) - 1 + (u : ℂ) * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hne)]
    ring
  have h2 := congrArg (fun x => a / π * x) hsplit
  rw [mul_add] at h2
  linarith

lemma log_rhs_div_b {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1) (hab : a + b ≠ 1) :
    Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1) / ((a : ℂ) - b + 1)‖
      = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1)‖ - Real.log (a - b + 1) := by
  have hn : ‖(a : ℂ) - b + 1‖ = a - b + 1 := by
    rw [show (a : ℂ) - b + 1 = ((a - b + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hX : riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1) ≠ 0 := by
    have hx1 : (a : ℂ) + b ≠ 1 := by
      intro h; apply hab; have := congrArg Complex.re h; simpa using this
    have e : riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1) = riemannZeta₁ ((a : ℂ) + b) := by
      rw [riemannZeta_eq_inv_sub_mul hx1, mul_comm, ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hx1), one_mul]
    rw [e, show (a : ℂ) + b = ((a + b : ℝ) : ℂ) by push_cast; ring]
    exact R_real_ne_zero (by linarith)
  rw [norm_div, hn, Real.log_div (norm_ne_zero_iff.mpr hX) (by linarith)]

/-- **Sekatskii–Beltraminelli–Merlini, Theorem 2 (Merlini), on the line Re s = b.** For a > 0 and
1/2 ≤ b < 1, ζ has no zero with Re s > b iff
(a/π) ∫ log|ζ(b + it)| / (a² + t²) dt = log|ζ(a + b)(a + b − 1)/(a − b + 1)|.
(The integrand is integrable: `integrable_sbm_b`.) At a + b = 1 the right side is Lean's log 0 = 0
while the left side is −log(a − b + 1) under the hypothesis, so that case is excluded; Theorem 4 is
the form that covers it. -/
theorem zeroFreeRight_iff_sbm {a b : ℝ} (ha : 0 < a) (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    (hab : a + b ≠ 1) :
    ZeroFreeRight b ↔
      a / π * ∫ t : ℝ, Real.log ‖riemannZeta ((b : ℂ) + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
        = Real.log ‖riemannZeta ((a : ℂ) + b) * ((a : ℂ) + b - 1) / ((a : ℂ) - b + 1)‖ := by
  rw [sbm_eq_sbm_mul_sub_b ha hb hb1, log_rhs_div_b ha hb hb1 hab]
  refine (zeroFreeRight_iff_sbm_mul ha hb hb1).trans ⟨fun h => by linarith, fun h => by linarith⟩

/-- **Sekatskii–Beltraminelli–Merlini, Theorem 4.** For 0 ≤ α < 1/2, ζ has no zero with
Re s > 1/2 + α iff ∫ log|ζ(1/2 + α + it)(−1/2 + α + it)| / ((1/2 − α)² + t²) dt = 0. -/
theorem zeroFreeRight_iff_sbm_four {α : ℝ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) :
    ZeroFreeRight (1 / 2 + α) ↔
      ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (α : ℂ) + (t : ℂ) * I)
          * (-1 / 2 + (α : ℂ) + (t : ℂ) * I)‖ / ((1 / 2 - α) ^ 2 + t ^ 2) = 0 := by
  have h := zeroFreeRight_iff_sbm_mul (a := 1 / 2 - α) (b := 1 / 2 + α) (by linarith)
    (by linarith) (by linarith)
  have e1 : ∀ t : ℝ, (((1 / 2 + α : ℝ)) : ℂ) + (t : ℂ) * I = 1 / 2 + (α : ℂ) + (t : ℂ) * I := by
    intro t; push_cast; ring
  have e2 : ∀ t : ℝ, (((1 / 2 + α : ℝ)) : ℂ) - 1 + (t : ℂ) * I = -1 / 2 + (α : ℂ) + (t : ℂ) * I := by
    intro t; push_cast; ring
  have e3 : ((1 / 2 - α : ℝ) : ℂ) + ((1 / 2 + α : ℝ) : ℂ) - 1 = 0 := by push_cast; ring
  simp only [e1, e2, e3, mul_zero, norm_zero, Real.log_zero] at h
  rw [h]
  have hπ : (1 / 2 - α) / π ≠ 0 := div_ne_zero (by linarith) Real.pi_ne_zero
  constructor
  · intro h0; exact (mul_eq_zero.mp h0).resolve_left hπ
  · intro h0; rw [h0, mul_zero]

/-- At b = 1/2, Theorem 3 on the line is RH (consistency with `LeanClassics.SBM`). -/
theorem riemannHypothesis_iff_sbm_mul_b {a : ℝ} (ha : 0 < a) :
    RiemannHypothesis ↔
      a / π * ∫ t : ℝ,
          Real.log ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)
            * (((1 / 2 : ℝ) : ℂ) - 1 + (t : ℂ) * I)‖ / (a ^ 2 + t ^ 2)
        = Real.log ‖riemannZeta ((a : ℂ) + ((1 / 2 : ℝ) : ℂ)) * ((a : ℂ) + ((1 / 2 : ℝ) : ℂ) - 1)‖ :=
  riemannHypothesis_iff_zeroFreeRight_half.trans
    (zeroFreeRight_iff_sbm_mul ha le_rfl (by norm_num))

end LeanClassics.SBMGen
