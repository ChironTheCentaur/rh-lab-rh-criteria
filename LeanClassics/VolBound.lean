/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolBound.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Volchkov's criterion, step 5: under RH, the integrand k(t) log‖ζ(σ + it)‖ is integrable on
(1/2, ∞) × ℝ, in the form g(σ, t) = k(t) (log‖R(σ + it)‖ − log‖σ + it − 1‖), which equals it off
the point s = 1.

Majorant: for 1/2 < σ ≤ 3 (σ ≠ 1, ζ(1/2 + it) ≠ 0),
  |log‖R(σ + it)‖| ≤ A + B log(2 + |t|) + |log‖ζ(1/2 + it)‖|   (BSY bounds near and off the line),
  |log‖σ − 1 + it‖| ≤ |log|σ − 1|| + log(2 + |t|);
for σ > 3, |log‖ζ(σ + it)‖| ≤ 8·2^{−σ} (from ‖ζ(s) − 1‖ ≤ 4·2^{−σ}, σ ≥ 2). Each piece is a product
of an integrable function of σ and an integrable function of t.
-/
import LeanClassics.VolGamma

open Complex Real Set Filter MeasureTheory Topology

noncomputable section

namespace LeanClassics.Volchkov

open LeanClassics.BSY

/-- ‖ζ(s) − 1‖ ≤ 4·2^{−σ}·(π²/6 − 1) ≤ 4 e^{−σ log 2} for σ ≥ 2. -/
lemma norm_zeta_sub_one_le_exp {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 4 * Real.exp (-Real.log 2 * s.re) := by
  have hs1 : 1 < s.re := by linarith
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ s with hf
  have hsum : Summable f := by
    have h0 := Complex.summable_one_div_nat_cpow.mpr hs1
    have := (summable_nat_add_iff 1).mpr h0
    simpa [f] using this
  have hzeta : riemannZeta s = ∑' n, f n := zeta_eq_tsum_one_div_nat_add_one_cpow hs1
  have hf0 : f 0 = 1 := by simp [f]
  have hsplit : riemannZeta s - 1 = ∑' n, f (n + 1) := by
    rw [hzeta, hsum.tsum_eq_zero_add, hf0]; ring
  set e : ℝ := (2 : ℝ) ^ (2 - s.re) with he
  have he0 : 0 < e := by positivity
  have hle : ∀ n : ℕ, ‖f (n + 1)‖ ≤ e * (1 / ((n : ℝ) + 2) ^ 2) := by
    intro n
    have hpos : 0 < n + 2 := by omega
    have hf1 : f (n + 1) = 1 / ((n + 2 : ℕ) : ℂ) ^ s := by
      simp only [f]; congr 2; push_cast; ring
    rw [hf1, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hpos]
    set N : ℝ := ((n + 2 : ℕ) : ℝ) with hN
    have hN2 : (2 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hN0 : 0 < N := by linarith
    have hsplit' : N ^ s.re = N ^ (2 : ℝ) * N ^ (s.re - 2) := by
      rw [← Real.rpow_add hN0]; ring_nf
    have hmono : (2 : ℝ) ^ (s.re - 2) ≤ N ^ (s.re - 2) :=
      Real.rpow_le_rpow (by norm_num) hN2 (by linarith)
    have he' : e = 1 / (2 : ℝ) ^ (s.re - 2) := by
      rw [he, one_div, ← Real.rpow_neg (by norm_num)]; ring_nf
    rw [hsplit', he', show ((n : ℝ) + 2) = N by rw [hN]; push_cast; ring, Real.rpow_two]
    rw [div_mul_div_comm, one_mul, one_div_le_one_div (by positivity) (by positivity)]
    rw [mul_comm]
    gcongr
  have htwo : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
    have h := (hasSum_nat_add_iff' 2).mpr hasSum_zeta_two
    norm_num [Finset.sum_range_succ] at h
    exact h.congr_fun fun n => by ring
  have hsum' : Summable (fun n => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
  have hpi : Real.pi ^ 2 / 6 - 1 ≤ 1 := by
    have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  rw [hsplit]
  calc ‖∑' n, f (n + 1)‖ ≤ ∑' n, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hsum'.norm
    _ ≤ ∑' n : ℕ, e * (1 / ((n : ℝ) + 2) ^ 2) :=
        hsum'.norm.tsum_le_tsum hle (htwo.summable.mul_left e)
    _ = e * (Real.pi ^ 2 / 6 - 1) := by rw [tsum_mul_left, htwo.tsum_eq]
    _ ≤ e * 1 := by gcongr
    _ = 4 * Real.exp (-Real.log 2 * s.re) := by
        rw [mul_one, he, Real.rpow_def_of_pos (by norm_num), mul_sub, Real.exp_sub,
          show Real.log 2 * 2 = Real.log 4 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
          Real.exp_log (by norm_num), div_eq_mul_inv, ← Real.exp_neg]
        ring_nf

/-- |log‖w‖| ≤ 2‖w − 1‖ when ‖w − 1‖ ≤ 1/2. -/
lemma abs_log_norm_le_of_near_one {w : ℂ} (hw : ‖w - 1‖ ≤ 1 / 2) :
    |Real.log ‖w‖| ≤ 2 * ‖w - 1‖ := by
  set a := ‖w - 1‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have hlo : 1 - a ≤ ‖w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - w)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this; linarith
  have hup : ‖w‖ ≤ 1 + a := by
    have := norm_le_norm_sub_add w 1
    rw [norm_one] at this; linarith
  have hpos : 0 < 1 - a := by linarith
  rw [abs_le]; constructor
  · -- log‖w‖ ≥ log(1 − a) ≥ 1 − 1/(1 − a) = −a/(1 − a) ≥ −2a
    have h1 : Real.log (1 - a) ≤ Real.log ‖w‖ := Real.log_le_log hpos hlo
    have h2 := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : -(2 * a) ≤ 1 - (1 - a)⁻¹ := by
      rw [show 1 - (1 - a)⁻¹ = -(a / (1 - a)) by field_simp; ring]
      rw [neg_le_neg_iff, div_le_iff₀ hpos]; nlinarith
    linarith
  · have h1 : Real.log ‖w‖ ≤ Real.log (1 + a) := Real.log_le_log (by linarith) hup
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + a by linarith)
    linarith

/-- |log‖ζ(s)‖| ≤ 8 e^{−σ log 2} for σ ≥ 3. -/
lemma abs_log_norm_zeta_le_exp {s : ℂ} (hs : 3 ≤ s.re) :
    |Real.log ‖riemannZeta s‖| ≤ 8 * Real.exp (-Real.log 2 * s.re) := by
  have h := norm_zeta_sub_one_le_exp (s := s) (by linarith)
  have hsmall : 4 * Real.exp (-Real.log 2 * s.re) ≤ 1 / 2 := by
    have h1 : Real.exp (-Real.log 2 * s.re) ≤ Real.exp (-Real.log 2 * 3) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
    have h2 : Real.exp (-Real.log 2 * 3) = 1 / 8 := by
      rw [show -Real.log 2 * 3 = -Real.log 8 by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring,
        Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    linarith
  have := abs_log_norm_le_of_near_one (h.trans hsmall)
  linarith

/-- Uniform bound on the strip 3/4 ≤ σ ≤ 3 under RH. -/
lemma abs_log_norm_R_strip (hRH : RiemannHypothesis) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ σ t : ℝ, 3 / 4 ≤ σ → σ ≤ 3 →
      |Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖| ≤ A + B * Real.log (2 + |t|) := by
  obtain ⟨K, hK0, hK⟩ := exists_log_norm_R_ge hRH (δ := 1 / 4) (by norm_num) (by norm_num)
  have hL1 : 0 ≤ Real.log 64 := Real.log_nonneg (by norm_num)
  have hL2 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  refine ⟨Real.log 64 + K + K * Real.log 5, 2 + K, by positivity, by linarith, ?_⟩
  intro σ t hσ hσ3
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hσ0 : 0 < σ := by linarith
  have hsn : ‖s‖ ≤ σ + |t| := by
    calc ‖s‖ ≤ ‖(σ : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = σ + |t| := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hσ0, norm_mul, Complex.norm_I,
            mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsre : s.re = σ := by simp [hs]
  have hL : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by have := abs_nonneg t; linarith)
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hup : Real.log ‖riemannZeta₁ s‖ ≤ Real.log 64 + 2 * Real.log (2 + |t|) := by
    have hB := norm_riemannZeta₁_le (s := s) (by rw [hsre]; linarith)
    have hB' : ‖riemannZeta₁ s‖ ≤ 64 * (2 + |t|) ^ 2 := by
      refine hB.trans ?_
      have h1 : 1 + ‖s‖ ≤ 4 * (2 + |t|) := by linarith
      have h0 : 0 ≤ 1 + ‖s‖ := by have := norm_nonneg s; linarith
      calc 4 * (1 + ‖s‖) ^ 2 ≤ 4 * (4 * (2 + |t|)) ^ 2 := by gcongr
        _ = _ := by ring
    have hM : Real.log (64 * (2 + |t|) ^ 2) = Real.log 64 + 2 * Real.log (2 + |t|) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rcases eq_or_ne (riemannZeta₁ s) 0 with h0 | h0
    · rw [h0, norm_zero, Real.log_zero]; linarith
    · rw [← hM]; exact Real.log_le_log (norm_pos_iff.mpr h0) hB'
  have hlow : -K - K * (Real.log 5 + Real.log (2 + |t|)) ≤ Real.log ‖riemannZeta₁ s‖ := by
    have h := hK s (by rw [hsre]; linarith)
    have h2 : 2 + ‖s‖ ≤ 5 * (2 + |t|) := by linarith
    have hl : Real.log (2 + ‖s‖) ≤ Real.log 5 + Real.log (2 + |t|) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log (by have := norm_nonneg s; linarith) h2
    have := mul_le_mul_of_nonneg_left hl hK0
    linarith
  have p1 := mul_nonneg hK0 hL
  have p2 := mul_nonneg hK0 hL2
  rw [abs_le]; constructor <;> nlinarith

/-- Bound on 1/2 < σ ≤ 3, off the zeros on the line. -/
lemma abs_log_norm_R_near (hRH : RiemannHypothesis) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ σ t : ℝ, 1 / 2 < σ → σ ≤ 3 →
      riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0 →
      |Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖|
        ≤ A + B * Real.log (2 + |t|) + |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖| := by
  obtain ⟨A, B, hA, hB, h⟩ := abs_log_norm_R_strip hRH
  refine ⟨A + 12, B + 3, by linarith, by linarith, ?_⟩
  intro σ t hσ hσ3 ht
  have hL : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by have := abs_nonneg t; linarith)
  have hz := abs_nonneg (Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖)
  rcases le_or_gt (3 / 4) σ with h34 | h34
  · have := h σ t h34 hσ3
    nlinarith
  · have := abs_log_norm_R_shift_le hRH ht (δ := σ - 1 / 2) (by linarith) (by linarith)
    have e : (1 / 2 + (t : ℂ) * I + ((σ - 1 / 2 : ℝ) : ℂ)) = (σ : ℂ) + t * I := by push_cast; ring
    rw [e] at this
    nlinarith

/-- |log‖x + it‖| ≤ |log|x|| + log(2 + |t|) for 0 < |x| ≤ 2. -/
lemma abs_log_norm_add_le {x : ℝ} (hx : x ≠ 0) (hx2 : |x| ≤ 2) (t : ℝ) :
    |Real.log ‖(x : ℂ) + t * I‖| ≤ |Real.log (|x|)| + Real.log (2 + |t|) := by
  have hxa : 0 < |x| := abs_pos.mpr hx
  have hlo : |x| ≤ ‖(x : ℂ) + t * I‖ := by
    have := Complex.abs_re_le_norm ((x : ℂ) + t * I); simpa using this
  have hup : ‖(x : ℂ) + t * I‖ ≤ 2 + |t| := by
    calc ‖(x : ℂ) + t * I‖ ≤ ‖(x : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = |x| + |t| := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 2 + |t| := by linarith
  have h1 : Real.log |x| ≤ Real.log ‖(x : ℂ) + t * I‖ := Real.log_le_log hxa hlo
  have h2 : Real.log ‖(x : ℂ) + t * I‖ ≤ Real.log (2 + |t|) :=
    Real.log_le_log (lt_of_lt_of_le hxa hlo) hup
  have hL : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by have := abs_nonneg t; linarith)
  rw [abs_le]; constructor
  · have := neg_abs_le (Real.log |x|); linarith
  · have := abs_nonneg (Real.log |x|); linarith

/-- The integrand in measurable form: k(t) (log‖R(σ + it)‖ − log‖σ + it − 1‖). -/
def gV (σ t : ℝ) : ℝ :=
  volK t * (Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ - Real.log ‖(σ : ℂ) + t * I - 1‖)

lemma measurable_gV : Measurable (Function.uncurry gV) := by
  unfold gV Function.uncurry
  have hR : Measurable fun p : ℝ × ℝ => riemannZeta₁ ((p.1 : ℂ) + p.2 * I) :=
    differentiable_riemannZeta₁.continuous.measurable.comp (by fun_prop)
  exact (measurable_volK.comp measurable_snd).mul
    ((Real.measurable_log.comp (measurable_norm.comp hR)).sub
      (Real.measurable_log.comp (measurable_norm.comp (by fun_prop))))

/-- log‖ζ(s)‖ = log‖R(s)‖ − log‖s − 1‖ under RH, Re s > 1/2, s ≠ 1. -/
lemma log_norm_zeta_eq (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    Real.log ‖riemannZeta s‖ = Real.log ‖riemannZeta₁ s‖ - Real.log ‖s - 1‖ := by
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [riemannZeta_eq_inv_sub_mul hs1, norm_mul, norm_inv, Real.log_mul
    (inv_ne_zero (norm_ne_zero_iff.mpr hsub)) (norm_ne_zero_iff.mpr (R_ne_zero_of_RH hRH hs)),
    Real.log_inv]
  ring

lemma gV_eq (hRH : RiemannHypothesis) {σ t : ℝ} (hσ : 1 / 2 < σ) (h1 : (σ : ℂ) + t * I ≠ 1) :
    gV σ t = volK t * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  rw [gV, log_norm_zeta_eq hRH (by simpa using hσ) h1]

/-- **Under RH, the Volchkov integrand is integrable on (1/2, ∞) × ℝ.** -/
theorem integrable_gV (hRH : RiemannHypothesis) :
    Integrable (Function.uncurry gV) ((volume.restrict (Ioi (1 / 2 : ℝ))).prod volume) := by
  obtain ⟨A, B, hA, hB, hR⟩ := abs_log_norm_R_near hRH
  set μ : Measure ℝ := volume.restrict (Ioi (1 / 2 : ℝ)) with hμ
  -- t-factors
  set h₁ : ℝ → ℝ := fun t => |volK t| *
    (A + (B + 1) * Real.log (2 + |t|) + |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖|) with hh₁
  set h₂ : ℝ → ℝ := fun t => |volK t| with hh₂
  have hbsy : Integrable (fun t => |bsyIntegrand t|) := integrable_bsy.abs
  have hzm : Measurable fun t : ℝ => Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ := by
    have e : (fun t : ℝ => riemannZeta (1 / 2 + (t : ℂ) * I))
        = fun t : ℝ => (1 / 2 + (t : ℂ) * I - 1)⁻¹ * riemannZeta₁ (1 / 2 + (t : ℂ) * I) :=
      funext fun t => riemannZeta_eq_inv_sub_mul (line_ne_one t)
    have hm : Measurable fun t : ℝ => riemannZeta (1 / 2 + (t : ℂ) * I) := by
      rw [e]
      exact (by fun_prop : Measurable fun t : ℝ => (1 / 2 + (t : ℂ) * I - 1)⁻¹).mul
        (differentiable_riemannZeta₁.continuous.measurable.comp (by fun_prop))
    exact Real.measurable_log.comp (measurable_norm.comp hm)
  have hh₂i : Integrable h₂ := by
    refine ((integrable_inv_quarter).const_mul (3 / 4)).mono'
      (measurable_volK.abs.aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_abs]; exact abs_volK_le t
  have hh₁i : Integrable h₁ := by
    have hbi : Integrable (fun t : ℝ => 3 / 4 * (A * (1 / (1 / 4 + t ^ 2))
        + (B + 1) * (Real.log (2 + |t|) / (1 / 4 + t ^ 2)) + |bsyIntegrand t|)) :=
      (((integrable_inv_quarter.const_mul A).add (integrable_log_two_add.const_mul (B + 1))).add
        hbsy).const_mul _
    refine hbi.mono' ((measurable_volK.abs.mul ((measurable_const.add
      ((by fun_prop : Measurable fun t : ℝ => Real.log (2 + |t|)).const_mul _)).add
      hzm.abs)).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    have hq : 0 < 1 / 4 + t ^ 2 := by positivity
    have hk := abs_volK_le t
    have hL : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by have := abs_nonneg t; linarith)
    have hz := abs_nonneg (Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖)
    have hbe : |bsyIntegrand t| = |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖| * (1 / (1 / 4 + t ^ 2)) := by
      rw [bsyIntegrand, abs_div, abs_of_pos hq]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by simp only [hh₁]; positivity), hbe]
    simp only [hh₁]
    have hpos : 0 ≤ A + (B + 1) * Real.log (2 + |t|) + |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖| := by
      positivity
    calc |volK t| * (A + (B + 1) * Real.log (2 + |t|) + |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖|)
        ≤ (3 / 4 * (1 / (1 / 4 + t ^ 2))) * (A + (B + 1) * Real.log (2 + |t|)
          + |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖|) := by gcongr
      _ = _ := by ring
  -- σ-factors
  set g₁ : ℝ → ℝ := (Ioc (1 / 2 : ℝ) 3).indicator fun _ => 1 with hg₁
  set g₂ : ℝ → ℝ := (Ioc (1 / 2 : ℝ) 3).indicator fun σ => |Real.log (σ - 1)| with hg₂
  set g₃ : ℝ → ℝ := (Ioi (3 : ℝ)).indicator fun σ => 8 * Real.exp (-Real.log 2 * σ) with hg₃
  have hμle : μ ≤ volume := Measure.restrict_le_self
  have hg₁i : Integrable g₁ μ := by
    refine Integrable.mono_measure ?_ hμle
    rw [hg₁, integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (measure_Ioc_lt_top).ne
  have hg₂i : Integrable g₂ μ := by
    refine Integrable.mono_measure ?_ hμle
    rw [hg₂, integrable_indicator_iff measurableSet_Ioc]
    have h := (intervalIntegral.intervalIntegrable_log' (a := 1 / 2 - 1) (b := 3 - 1)).comp_sub_right 1
    simp only [sub_add_cancel] at h
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h).abs
  have hg₃i : Integrable g₃ μ := by
    refine Integrable.mono_measure ?_ hμle
    rw [hg₃, integrable_indicator_iff measurableSet_Ioi]
    exact (exp_neg_integrableOn_Ioi 3 (Real.log_pos (by norm_num : (1 : ℝ) < 2))).const_mul 8
  have hM : Integrable (fun p : ℝ × ℝ => g₁ p.1 * h₁ p.2 + g₂ p.1 * h₂ p.2 + g₃ p.1 * h₂ p.2)
      (μ.prod volume) :=
    ((hg₁i.mul_prod hh₁i).add (hg₂i.mul_prod hh₂i)).add (hg₃i.mul_prod hh₂i)
  -- almost-everywhere conditions
  have hae1 : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), 1 / 2 < p.1 ∧ p.1 ≠ 1 := by
    have h1 : ∀ᵐ σ ∂μ, 1 / 2 < σ := ae_restrict_mem measurableSet_Ioi
    have h2 : ∀ᵐ σ ∂μ, σ ≠ 1 := ae_restrict_of_ae (by rw [ae_iff]; simp)
    exact Measure.quasiMeasurePreserving_fst.ae (h1.and h2)
  have hae2 : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), p.2 ≠ 0 ∧ riemannZeta (1 / 2 + (p.2 : ℂ) * I) ≠ 0 := by
    have h1 : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
    exact Measure.quasiMeasurePreserving_snd.ae (h1.and ae_zeta_line_ne_zero)
  refine hM.mono' measurable_gV.aestronglyMeasurable ?_
  filter_upwards [hae1, hae2] with p hp1 hp2
  obtain ⟨σ, t⟩ := p
  simp only at hp1 hp2 ⊢
  obtain ⟨hσ, hσ1⟩ := hp1
  obtain ⟨ht0, htz⟩ := hp2
  have hs1 : (σ : ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; exact ht0 this
  have hk0 := abs_nonneg (volK t)
  rcases le_or_gt σ 3 with h3 | h3
  · have hmem : σ ∈ Ioc (1 / 2 : ℝ) 3 := ⟨hσ, h3⟩
    have hn3 : σ ∉ Ioi (3 : ℝ) := by simp [h3]
    simp only [hg₁, hg₂, hg₃, indicator_of_mem hmem, indicator_of_notMem hn3, one_mul, zero_mul,
      add_zero]
    have hRb := hR σ t hσ h3 htz
    have he : (σ : ℂ) + t * I - 1 = ((σ - 1 : ℝ) : ℂ) + t * I := by push_cast; ring
    have hlb := abs_log_norm_add_le (x := σ - 1) (sub_ne_zero.mpr hσ1)
      (by rw [abs_le]; constructor <;> linarith) t
    rw [← he] at hlb
    have hlog : Real.log (σ - 1) = Real.log |σ - 1| := (Real.log_abs _).symm
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, gV, abs_mul, hlog]
    have htri : |Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ - Real.log ‖(σ : ℂ) + t * I - 1‖|
        ≤ |Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖| + |Real.log ‖(σ : ℂ) + t * I - 1‖| :=
      abs_sub _ _
    simp only [hh₁, hh₂]
    calc |volK t| * |Real.log ‖riemannZeta₁ ((σ : ℂ) + t * I)‖ - Real.log ‖(σ : ℂ) + t * I - 1‖|
        ≤ |volK t| * ((A + B * Real.log (2 + |t|)
            + |Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖|)
          + (|Real.log (|σ - 1|)| + Real.log (2 + |t|))) := by
          gcongr; linarith
      _ = _ := by ring
  · have hmem : σ ∈ Ioi (3 : ℝ) := h3
    have hn : σ ∉ Ioc (1 / 2 : ℝ) 3 := by simp [h3.not_ge]
    simp only [hg₁, hg₂, hg₃, indicator_of_mem hmem, indicator_of_notMem hn, zero_mul, zero_add]
    rw [Real.norm_eq_abs, Function.uncurry_apply_pair, gV_eq hRH hσ hs1, abs_mul]
    have hz := abs_log_norm_zeta_le_exp (s := (σ : ℂ) + t * I) (by simp; linarith)
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im, mul_one, sub_self,
      add_zero] at hz
    simp only [hh₂]
    calc |volK t| * |Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖|
        ≤ |volK t| * (8 * Real.exp (-Real.log 2 * σ)) := by gcongr
      _ = _ := by ring

end LeanClassics.Volchkov
