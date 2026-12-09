/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BSYIff.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
**The Balazard–Saias–Yor criterion.**

  RH  ⇔  ∫_ℝ log|ζ(1/2 + it)| / (1/4 + t²) dt = 0,

i.e. ∫_{Re s = 1/2} log|ζ(s)| / |s|² |ds| = 0 (Balazard, Saias, Yor, *Notes sur la fonction ζ de
Riemann, 2*, Adv. Math. 143 (1999) 284–287). The integrand is Lebesgue integrable unconditionally
(`integrable_bsy`), so the integral is not Mathlib's junk value 0.

(⇐) is `riemannHypothesis_of_bsy_nonpos` (Fatou + Jensen). (⇒): under RH, for δ = 1/(n + 4) the
shifted identity `line_integral_shift` gives
  ∫ log|(s − 1)ζ(s)| / (1/4 + t²) dt over s = 1/2 + δ + it  =  2π log|δ ζ(1 + δ)|  →  0,
and dominated convergence (majorant from `log_norm_zeta_ge`, the RH monotonicity, and the polynomial
bound `norm_riemannZeta₁_le`) moves the limit inside; the term log|s − 1| integrates to 0.
-/
import LeanClassics.BSYShift

open Complex Real Set Filter Metric MeasureTheory Topology

noncomputable section

namespace LeanClassics.BSY

lemma integrable_inv_quarter : Integrable (fun t : ℝ => 1 / (1 / 4 + t ^ 2)) :=
  (integrable_line_iff (fun _ => (1 : ℝ))).mpr (circleIntegrable_const _ _ _)

lemma log_norm_toS_add_one {w : ℂ} (hw : w ∈ sphere (0 : ℂ) |1|) :
    Real.log ‖toS w + 1‖ = Real.log ‖w - 2‖ - Real.log ‖w - 1‖ := by
  rcases eq_or_ne w 1 with rfl | hw1
  · norm_num [toS]
  have h1 : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
  have h2 : 2 - w ≠ 0 := by
    intro h
    rw [mem_sphere, dist_zero_right, abs_one] at hw
    have : w = 2 := by linear_combination -h
    rw [this] at hw; norm_num at hw
  have : toS w + 1 = (2 - w) / (1 - w) := by rw [toS]; field_simp; ring
  rw [this, norm_div, Real.log_div (norm_ne_zero_iff.mpr h2) (norm_ne_zero_iff.mpr h1),
    norm_sub_rev 2 w, norm_sub_rev 1 w]

lemma integrable_log_two_add : Integrable (fun t : ℝ => Real.log (2 + |t|) / (1 / 4 + t ^ 2)) := by
  have hci : CircleIntegrable (fun w => Real.log ‖toS w + 1‖) 0 1 := by
    rw [circleIntegrable_congr (f₂ := fun w => Real.log ‖w - 2‖ - Real.log ‖w - 1‖)
      (fun w hw => log_norm_toS_add_one hw)]
    exact (circleIntegrable_log_norm_sub_const 1).sub (circleIntegrable_log_norm_sub_const 1)
  have h1 := (integrable_line_iff (fun s => Real.log ‖s + 1‖)).mpr hci
  have h2 := integrable_inv_quarter.const_mul (Real.log 3)
  refine (h1.add h2).mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact ((Real.measurable_log.comp (measurable_const.add (measurable_abs))).div
      (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
  · have hq : 0 < 1 / 4 + t ^ 2 := by positivity
    have hl0 : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hl0 hq.le)]
    have hn : (2 + |t|) ≤ 3 * ‖1 / 2 + (t : ℂ) * I + 1‖ := by
      have h1 : |t| ≤ ‖1 / 2 + (t : ℂ) * I + 1‖ := by
        have := Complex.abs_im_le_norm (1 / 2 + (t : ℂ) * I + 1); simpa using this
      have h2 : 3 / 2 ≤ ‖1 / 2 + (t : ℂ) * I + 1‖ := by
        have := Complex.abs_re_le_norm (1 / 2 + (t : ℂ) * I + 1)
        norm_num at this; linarith
      linarith
    have hpos : 0 < ‖1 / 2 + (t : ℂ) * I + 1‖ := by linarith [abs_nonneg t]
    have hlog : Real.log (2 + |t|) ≤ Real.log 3 + Real.log ‖1 / 2 + (t : ℂ) * I + 1‖ := by
      rw [← Real.log_mul (by norm_num) hpos.ne']
      exact Real.log_le_log (by linarith [abs_nonneg t]) hn
    simp only [Pi.add_apply]
    have e : Real.log ‖1 / 2 + (t : ℂ) * I + 1‖ / (1 / 4 + t ^ 2) + Real.log 3 * (1 / (1 / 4 + t ^ 2))
        = (Real.log 3 + Real.log ‖1 / 2 + (t : ℂ) * I + 1‖) / (1 / 4 + t ^ 2) := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hlog hq.le

/-- The shift δ_n = 1/(n + 4). -/
def δn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 4)

lemma δn_pos (n : ℕ) : 0 < δn n := by unfold δn; positivity

lemma δn_le (n : ℕ) : δn n ≤ 1 / 4 := by
  unfold δn; gcongr; linarith [n.cast_nonneg (α := ℝ)]

lemma tendsto_δn : Tendsto δn atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 4)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)
  exact h.congr (fun n => by simp [δn, one_div])

/-- The pointwise majorant, for t off the zeros of ζ on the line. -/
lemma abs_log_norm_R_shift_le (hRH : RiemannHypothesis) {t : ℝ}
    (ht : riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    |Real.log ‖riemannZeta₁ (1 / 2 + (t : ℂ) * I + δ)‖|
      ≤ 12 + 3 * Real.log (2 + |t|) + |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖| := by
  set σ : ℝ := 1 / 2 + δ with hσ
  have hs : (1 / 2 + (t : ℂ) * I + δ) = (σ : ℂ) + t * I := by rw [hσ]; push_cast; ring
  rw [hs]
  set s : ℂ := (σ : ℂ) + t * I with hsdef
  have hsre : s.re = σ := by simp [hsdef]
  have hsim : s.im = t := by simp [hsdef]
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hsdef] at this; linarith
  have hz : riemannZeta s ≠ 0 := RHLindelof.zeta_ne_zero_of_RH hRH (by rw [hsre]; linarith) hs1
  rw [log_norm_R_eq hs1 hz]
  have hl2 : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hl4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num); linarith
  have hl4' : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  -- the factor s − 1
  have hn1 : 1 / 4 ≤ ‖s - 1‖ := by
    have := Complex.abs_re_le_norm (s - 1)
    simp [hsre] at this; rw [abs_of_neg (by linarith)] at this; linarith
  have hn2 : ‖s - 1‖ ≤ 2 + |t| := by
    calc ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 + |t| := by
          simp [hsre, hsim]; rw [abs_of_neg (by linarith)]; linarith
  have hlog1 : |Real.log ‖s - 1‖| ≤ Real.log 4 + Real.log (2 + |t|) := by
    rw [abs_le]; constructor
    · have := Real.log_le_log (by norm_num) hn1
      rw [one_div, Real.log_inv] at this; linarith
    · have := Real.log_le_log (by linarith) hn2; linarith
  -- ζ(s): upper bound
  have hns : ‖s‖ ≤ 1 + |t| := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1 + |t| := by rw [hsre, hsim, abs_of_pos (by linarith)]; linarith
  have hup : Real.log ‖riemannZeta s‖ ≤ 2 * Real.log 4 + 2 * Real.log (2 + |t|) := by
    have hB := norm_riemannZeta₁_le (s := s) (by rw [hsre]; linarith)
    have hR : ‖riemannZeta₁ s‖ = ‖s - 1‖ * ‖riemannZeta s‖ := by
      rw [riemannZeta_eq_inv_sub_mul hs1, norm_mul, norm_inv, ← mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs1)), one_mul]
    have hzpos : 0 < ‖riemannZeta s‖ := norm_pos_iff.mpr hz
    have hb : ‖riemannZeta s‖ ≤ 16 * (2 + |t|) ^ 2 := by
      have h1 : (1 / 4) * ‖riemannZeta s‖ ≤ 4 * (2 + |t|) ^ 2 := by
        calc (1 / 4) * ‖riemannZeta s‖ ≤ ‖s - 1‖ * ‖riemannZeta s‖ :=
              mul_le_mul_of_nonneg_right hn1 hzpos.le
          _ = ‖riemannZeta₁ s‖ := hR.symm
          _ ≤ 4 * (1 + ‖s‖) ^ 2 := hB
          _ ≤ 4 * (2 + |t|) ^ 2 := by
              have h := pow_le_pow_left₀ (by positivity) (show 1 + ‖s‖ ≤ 2 + |t| by linarith) 2
              linarith
      linarith
    calc Real.log ‖riemannZeta s‖ ≤ Real.log (16 * (2 + |t|) ^ 2) := Real.log_le_log hzpos hb
      _ = 2 * Real.log 4 + 2 * Real.log (2 + |t|) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  -- ζ(s): lower bound from the RH monotonicity
  have hlow := log_norm_zeta_ge hRH ht (σ := σ) (by linarith) (by linarith)
  have hB : B t ≤ 12 + Real.log (2 + |t|) := by
    unfold B; have := Real.log_le_log (by positivity) (show 1 + |t| ≤ 2 + |t| by linarith); linarith
  have hBδ : (σ - 1 / 2) * B t ≤ 3 + Real.log (2 + |t|) := by
    have hB0 : 0 ≤ B t := by unfold B; have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + |t| by
      linarith [abs_nonneg t]); linarith
    have : (σ - 1 / 2) * B t ≤ (1 / 4) * B t := mul_le_mul_of_nonneg_right (by linarith) hB0
    linarith
  have hab := neg_abs_le (Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖)
  have hab' := abs_nonneg (Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖)
  have hlogz : |Real.log ‖riemannZeta s‖| ≤
      9 + 2 * Real.log (2 + |t|) + |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖| := by
    rw [abs_le]; constructor <;> linarith
  calc |Real.log ‖s - 1‖ + Real.log ‖riemannZeta s‖|
      ≤ |Real.log ‖s - 1‖| + |Real.log ‖riemannZeta s‖| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- **Under RH, the BSY integral vanishes.** -/
theorem bsy_eq_zero_of_riemannHypothesis (hRH : RiemannHypothesis) : ∫ t, bsyIntegrand t = 0 := by
  set F : ℕ → ℝ → ℝ := fun n t =>
    Real.log ‖riemannZeta₁ (1 / 2 + (t : ℂ) * I + δn n)‖ / (1 / 4 + t ^ 2) with hF
  set f : ℝ → ℝ := fun t => Real.log ‖riemannZeta₁ (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) with hf
  set G : ℝ → ℝ := fun t =>
    (12 + 3 * Real.log (2 + |t|) + |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖|) / (1 / 4 + t ^ 2)
    with hG
  have hGint : Integrable G := by
    have h1 := integrable_inv_quarter.const_mul 12
    have h2 := integrable_log_two_add.const_mul 3
    have h3 := integrable_bsy.abs
    refine ((h1.add h2).add h3).congr (Eventually.of_forall fun t => ?_)
    have hq : 0 < 1 / 4 + t ^ 2 := by positivity
    simp only [Pi.add_apply, hG, bsyIntegrand, abs_div, abs_of_pos hq]
    field_simp
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) := by
    intro n
    exact ((Real.measurable_log.comp (measurable_norm.comp
      (differentiable_riemannZeta₁.continuous.measurable.comp
        (((measurable_const.add (Complex.measurable_ofReal.mul_const _))).add_const _)))).div
      (measurable_const.add (measurable_id.pow_const 2))).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ t, ‖F n t‖ ≤ G t := by
    intro n
    filter_upwards [ae_zeta_line_ne_zero] with t ht
    have hq : 0 < 1 / 4 + t ^ 2 := by positivity
    simp only [hF, hG, Real.norm_eq_abs, abs_div, abs_of_pos hq]
    exact div_le_div_of_nonneg_right (abs_log_norm_R_shift_le hRH ht (δn_pos n) (δn_le n)) hq.le
  have hlim : ∀ᵐ t, Tendsto (fun n => F n t) atTop (𝓝 (f t)) := by
    filter_upwards [ae_zeta_line_ne_zero] with t ht
    have hR : riemannZeta₁ (1 / 2 + (t : ℂ) * I) ≠ 0 := by
      rw [riemannZeta_eq_inv_sub_mul (line_ne_one t)] at ht
      exact right_ne_zero_of_mul ht
    have hc : Tendsto (fun n => (1 / 2 + (t : ℂ) * I + δn n)) atTop (𝓝 (1 / 2 + (t : ℂ) * I)) := by
      have := (tendsto_const_nhds (x := (1 / 2 + (t : ℂ) * I))).add
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_δn)
      simpa using this
    exact (((Real.continuousAt_log (norm_ne_zero_iff.mpr hR)).tendsto.comp
      ((continuous_norm.tendsto _).comp
        ((differentiable_riemannZeta₁.continuous.tendsto _).comp hc))).div_const _)
  have hDCT := tendsto_integral_of_dominated_convergence G hFmeas hGint hbound hlim
  -- the integrals are 2π log‖R(1 + δ_n)‖ → 0
  have hval : ∀ n, ∫ t, F n t = 2 * π * Real.log ‖riemannZeta₁ (1 + δn n)‖ := fun n =>
    (line_integral_shift hRH (δn_pos n) ((δn_le n).trans (by norm_num))).2
  have hto0 : Tendsto (fun n => ∫ t, F n t) atTop (𝓝 0) := by
    simp only [hval]
    have hc : Tendsto (fun n => riemannZeta₁ (1 + δn n)) atTop (𝓝 (riemannZeta₁ 1)) := by
      have := (tendsto_const_nhds (x := (1 : ℂ))).add
        ((Complex.continuous_ofReal.tendsto 0).comp tendsto_δn)
      simp only [Complex.ofReal_zero, add_zero] at this
      exact (differentiable_riemannZeta₁.continuous.tendsto _).comp this
    rw [riemannZeta₁_one] at hc
    have := ((Real.continuousAt_log (by norm_num : ‖(1 : ℂ)‖ ≠ 0)).tendsto.comp
      ((continuous_norm.tendsto _).comp hc)).const_mul (2 * π)
    simpa using this
  have hf0 : ∫ t, f t = 0 := tendsto_nhds_unique hDCT hto0
  -- back to the circle, then to the BSY integral
  have hcirc : circleAverage (fun w => Real.log ‖g w‖) 0 1 = 0 := by
    have h := line_integral_eq (fun s => Real.log ‖riemannZeta₁ s‖)
    have hπ : (2 * π) ≠ 0 := by positivity
    have : 2 * π * circleAverage (fun w => Real.log ‖g w‖) 0 1 = 0 := by
      rw [← hf0]; exact h.symm
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hπ
    · exact h0
  have := bsy_eq_circleAverage
  rw [hcirc] at this
  have hπ : (2 * π)⁻¹ ≠ 0 := by positivity
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hπ
  · exact h0

/-- **The Balazard–Saias–Yor criterion.** RH holds if and only if
∫_ℝ log|ζ(1/2 + it)| / (1/4 + t²) dt = 0. (The integrand is integrable: `integrable_bsy`.) -/
theorem riemannHypothesis_iff_bsy :
    RiemannHypothesis ↔ ∫ t : ℝ, Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ / (1 / 4 + t ^ 2) = 0 :=
  ⟨bsy_eq_zero_of_riemannHypothesis, fun h => riemannHypothesis_of_bsy_nonpos (le_of_eq h)⟩

end LeanClassics.BSY
