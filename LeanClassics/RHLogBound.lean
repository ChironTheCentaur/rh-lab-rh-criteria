/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/RHLogBound.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.RHLindelof

/-!
# Under RH, `ζ(σ + it)^{±1} = O(exp((log t)^{2 − 2σ + ε}))` for `1/2 < σ < 1`

`zeta_exp_bound_of_riemannHypothesis`: under RH, for `1/2 < σ < 1` and `ε > 0` there are `C` and
`T` with `|ζ(σ + it)| ≤ exp(C (log t)^{2 − 2σ + ε})` and
`|ζ(σ + it)|⁻¹ ≤ exp(C (log t)^{2 − 2σ + ε})` for all `t ≥ T`. This is the bound on
`log |ζ| = Re log ζ` in Titchmarsh, *The Theory of the Riemann Zeta-Function*, §14.2; the bound on
`arg ζ = Im log ζ` is not proved here.

Proof. `RHLindelof`'s argument with a movable centre. Under RH, `B(z) = ζ(σ₁ + it + z)` has no
zeros on `|z| ≤ R = σ₁ − 1/2 − η/4`, so it has a holomorphic logarithm `J`, `J(0) = 0`,
`Re J = log |B| − log |B(0)|` (PNT+'s `LogOfAnalyticFunction`). Borel–Carathéodory
(`RHLindelof.bc_bound`) gives `|J| ≤ 4M₁r₁/η` on `|z| ≤ r₁ = σ₁ − 1 − η` (on the larger disc
`Re s ≥ 1 + η/2`, so `|ζ| ≤ ∑ n^{−1−η/2}`), and `|J| ≤ 4 r₃ log(6Kt)/η` on
`|z| ≤ r₃ = σ₁ − 1/2 − η` (`|ζ(s)| ≤ K |Im s|` on `Re s ≥ 1/2`, `|Im s| ≥ 4`). Hadamard's
three circles (`RHLindelof.three_circles`) at `r₂ = σ₁ − σ` gives
`|J| ≪ (log t)^θ`, `θ = log(r₂/r₁)/log(r₃/r₁) ≤ (r₂ − r₁)(r₃)/((r₃ − r₁) r₁)`, and with
`r₂ − r₁ = 1 + η − σ`, `r₃ − r₁ = 1/2`, `η ≤ ε/8` and `r₁ ≥ 1/ε` this is at most `2 − 2σ + ε`.
-/

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.RHLogBound

open LeanClassics.RHLindelof (zeta_ne_zero_of_RH norm_zeta_le_of_re norm_zeta_sub_one_le
  norm_zeta_ge bc_bound three_circles summable_one_div_rpow)

/-- The general bound: centre `σ₁ + it`, radii `r₁ = σ₁ − 1 − η`, `r₂ = σ₁ − σ`,
`r₃ = σ₁ − 1/2 − η`. -/
lemma log_bound_general (hRH : RiemannHypothesis) {σ₁ η σ : ℝ} (hσ₁ : 2 ≤ σ₁) (hη0 : 0 < η)
    (hη : η ≤ 1 / 4) (hσlo : 1 / 2 + η ≤ σ) (hσhi : σ ≤ 1 + η)
    {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| → ‖riemannZeta s‖ ≤ K * |s.im|)
    {t : ℝ} (ht : σ₁ + 4 ≤ t) :
    let M₁ := Real.log (3 * ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2)) + 1))
    let a := 4 * M₁ * (σ₁ - 1 - η) / η
    let b := 4 * (σ₁ - 1 / 2 - η) * Real.log (6 * K * t) / η
    let θ := (Real.log (σ₁ - σ) - Real.log (σ₁ - 1 - η)) /
      (Real.log (σ₁ - 1 / 2 - η) - Real.log (σ₁ - 1 - η))
    ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ 2 * Real.exp (a ^ (1 - θ) * b ^ θ) ∧
      ‖riemannZeta ((σ : ℂ) + t * I)‖⁻¹ ≤ 3 * Real.exp (a ^ (1 - θ) * b ^ θ) := by
  intro M₁ a b θ
  set c : ℂ := σ₁ + t * I with hc
  set B : ℂ → ℂ := fun z => riemannZeta (c + z) with hB
  set R : ℝ := σ₁ - 1 / 2 - η / 4 with hR
  have hre : ∀ z : ℂ, (c + z).re = σ₁ + z.re := fun z => by simp [hc]
  have him : ∀ z : ℂ, (c + z).im = t + z.im := fun z => by simp [hc]
  have hzre : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hzim : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ σ₁ → c + z ≠ 1 := by
    intro z hz h
    have h' := congrArg Complex.im h
    rw [him] at h'
    simp only [Complex.one_im] at h'
    have := (abs_le.mp ((hzim z).trans hz)).1
    linarith
  have hBan : AnalyticOnNhd ℂ B (Metric.closedBall 0 R) := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    have hU : {w : ℂ | c + w ≠ 1} ∈ 𝓝 z :=
      (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).mem_nhds
        (hne1 z (by linarith))
    refine DifferentiableOn.analyticAt (s := {w : ℂ | c + w ≠ 1}) (fun w hw => ?_) hU
    exact ((differentiableAt_riemannZeta hw).comp w
      ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
  have hBne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    refine zeta_ne_zero_of_RH hRH ?_ (hne1 z (by linarith))
    rw [hre]; linarith [hzre z]
  obtain ⟨J, hJan, hJ0, -, hJre⟩ := LogOfAnalyticFunction (r := 1) one_pos (by linarith) hBan hBne
  have hJd : DifferentiableOn ℂ J (Metric.ball 0 R) := hJan.differentiableOn
  have hB0re : (2 : ℝ) ≤ (c + 0).re := by rw [hre]; simp; linarith
  have hB0lo : 1 / 3 ≤ ‖B 0‖ := norm_zeta_ge hB0re
  have hB0hi : ‖B 0‖ ≤ 2 := by
    have h1 := norm_zeta_sub_one_le hB0re
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h2 := norm_le_norm_sub_add (B 0) 1
    rw [norm_one] at h2
    have : ‖B 0 - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := h1
    linarith
  have hReJ : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ U : ℝ, 0 < U → ‖B z‖ ≤ U →
      (J z).re ≤ Real.log (3 * U) := by
    intro z hz U hU hBz
    rw [← hJre z hz]
    have hBz0 : 0 < ‖B z‖ := norm_pos_iff.mpr (hBne z (Metric.ball_subset_closedBall hz))
    have hB00 : 0 < ‖B 0‖ := by linarith
    rw [← Real.log_div hBz0.ne' hB00.ne']
    apply Real.log_le_log (div_pos hBz0 hB00)
    rw [div_le_iff₀ hB00]
    nlinarith [mul_le_mul_of_nonneg_left hB0lo (by linarith : (0 : ℝ) ≤ 3 * U)]
  -- inner circle
  set Zη : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2) with hZη
  have hZη0 : 0 ≤ Zη := tsum_nonneg fun n => by positivity
  have hM₁pos : 0 < M₁ := Real.log_pos (by linarith)
  have hmaps₁ : ∀ w ∈ Metric.ball (0 : ℂ) (σ₁ - 1 - η / 2), (J w).re ≤ M₁ := by
    intro w hw
    have hw' : ‖w‖ < σ₁ - 1 - η / 2 := mem_ball_zero_iff.mp hw
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) (Zη + 1) (by linarith) ?_
    exact (norm_zeta_le_of_re (σ₀ := 1 + η / 2) (s := c + w) (by linarith)
      (by rw [hre]; linarith [hzre w])).trans (le_add_of_nonneg_right zero_le_one)
  have hinner : ∀ z : ℂ, ‖z‖ ≤ σ₁ - 1 - η → ‖J z‖ ≤ a := by
    intro z hz
    have := bc_bound (J := J) (R := σ₁ - 1 - η / 2) (r := σ₁ - 1 - η) hM₁pos
      (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₁ hJ0 (by linarith) (by linarith) hz
    have e : 2 * M₁ * (σ₁ - 1 - η) / (σ₁ - 1 - η / 2 - (σ₁ - 1 - η)) = a := by
      rw [show σ₁ - 1 - η / 2 - (σ₁ - 1 - η) = η / 2 by ring]; simp only [a]; field_simp; ring
    linarith
  -- outer circle
  set M₃ : ℝ := Real.log (6 * K * t) with hM₃
  have hM₃pos : 0 < M₃ := Real.log_pos (by nlinarith)
  have hmaps₃ : ∀ w ∈ Metric.ball (0 : ℂ) (σ₁ - 1 / 2 - η / 2), (J w).re ≤ M₃ := by
    intro w hw
    have hw' : ‖w‖ < σ₁ - 1 / 2 - η / 2 := mem_ball_zero_iff.mp hw
    have h6 : 6 * K * t = 3 * (2 * K * t) := by ring
    rw [hM₃, h6]
    have ht0 : 0 < t := by linarith
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) _ (by positivity) ?_
    have hi := abs_le.mp ((hzim w).trans hw'.le)
    have hsim : 4 ≤ |(c + w).im| := by rw [him, abs_of_pos (by linarith)]; linarith
    refine (hKb (c + w) (by rw [hre]; linarith [hzre w]) hsim).trans ?_
    rw [him, abs_of_pos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show w.im ≤ t by linarith) (by linarith : (0 : ℝ) ≤ K)]
  have houter : ∀ z : ℂ, ‖z‖ ≤ σ₁ - 1 / 2 - η → ‖J z‖ ≤ b := by
    intro z hz
    have := bc_bound (J := J) (R := σ₁ - 1 / 2 - η / 2) (r := σ₁ - 1 / 2 - η) hM₃pos
      (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₃ hJ0 (by linarith) (by linarith) hz
    have e : 2 * M₃ * (σ₁ - 1 / 2 - η) / (σ₁ - 1 / 2 - η / 2 - (σ₁ - 1 / 2 - η)) = b := by
      rw [show σ₁ - 1 / 2 - η / 2 - (σ₁ - 1 / 2 - η) = η / 2 by ring]
      simp only [b, hM₃]; field_simp; ring
    linarith
  -- three circles at z = −(σ₁ − σ)
  set z₂ : ℂ := -(((σ₁ - σ : ℝ)) : ℂ) with hz₂
  have hr2 : ‖z₂‖ = σ₁ - σ := by
    rw [hz₂, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have h3c := three_circles (J := J) (R := R) (r₁ := σ₁ - 1 - η) (r₂ := σ₁ - σ)
    (r₃ := σ₁ - 1 / 2 - η) (a := a) (b := b) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hJd (fun z hz => hinner z hz.le) (fun z hz => houter z hz.le) hr2
  have hcz : c + z₂ = (σ : ℂ) + t * I := by
    rw [hc, hz₂]; push_cast; ring
  have hz2b : z₂ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by rw [hr2]; linarith)
  have hBz2 : 0 < ‖B z₂‖ := norm_pos_iff.mpr (hBne z₂ (Metric.ball_subset_closedBall hz2b))
  have hlog : Real.log ‖B z₂‖ ≤ ‖J z₂‖ + Real.log 2 := by
    have h1 := hJre z₂ hz2b
    have h2 : (J z₂).re ≤ ‖J z₂‖ := Complex.re_le_norm _
    have h3 : Real.log ‖B 0‖ ≤ Real.log 2 := Real.log_le_log (by linarith) hB0hi
    linarith
  have hfin : ‖B z₂‖ ≤ 2 * Real.exp ‖J z₂‖ := by
    calc ‖B z₂‖ = Real.exp (Real.log ‖B z₂‖) := (Real.exp_log hBz2).symm
      _ ≤ Real.exp (‖J z₂‖ + Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = 2 * Real.exp ‖J z₂‖ := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hBz2' : B z₂ = riemannZeta ((σ : ℂ) + t * I) := by simp only [hB, hcz]
  have hlog' : -‖J z₂‖ - Real.log 3 ≤ Real.log ‖B z₂‖ := by
    have h1 := hJre z₂ hz2b
    have h2 : -‖J z₂‖ ≤ (J z₂).re := by
      linarith [Complex.abs_re_le_norm (J z₂), neg_abs_le (J z₂).re]
    have h3 : Real.log (1 / 3) ≤ Real.log ‖B 0‖ := Real.log_le_log (by norm_num) hB0lo
    have h4 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    linarith
  have hfin' : ‖B z₂‖⁻¹ ≤ 3 * Real.exp ‖J z₂‖ := by
    calc ‖B z₂‖⁻¹ = Real.exp (-Real.log ‖B z₂‖) := by rw [Real.exp_neg, Real.exp_log hBz2]
      _ ≤ Real.exp (‖J z₂‖ + Real.log 3) := Real.exp_le_exp.mpr (by linarith)
      _ = 3 * Real.exp ‖J z₂‖ := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  rw [← hBz2']
  exact ⟨hfin.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3c) (by norm_num)),
    hfin'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h3c) (by norm_num))⟩

/-- The three-circles exponent: with `x = r₁ > 0`, `r₂ = x + (1 + η − σ)`, `r₃ = x + 1/2`,
`θ ≤ 2(1 + η − σ) + (1 + η − σ)/x`. -/
lemma theta_le {x η σ : ℝ} (hx : 0 < x) (hσhi : σ ≤ 1 + η) :
    (Real.log (x + (1 + η - σ)) - Real.log x) / (Real.log (x + 1 / 2) - Real.log x) ≤
      2 * (1 + η - σ) + (1 + η - σ) / x := by
  set d := 1 + η - σ with hd
  have hd0 : 0 ≤ d := by linarith
  have hx2 : 0 < x + 1 / 2 := by linarith
  have hxd : 0 < x + d := by linarith
  have hnum : Real.log (x + d) - Real.log x ≤ d / x := by
    rw [← Real.log_div hxd.ne' hx.ne']
    have := Real.log_le_sub_one_of_pos (div_pos hxd hx)
    have e : (x + d) / x - 1 = d / x := by field_simp; ring
    linarith
  have hden : (1 / 2) / (x + 1 / 2) ≤ Real.log (x + 1 / 2) - Real.log x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hx2)
    rw [Real.log_div hx.ne' hx2.ne'] at h
    have e : x / (x + 1 / 2) - 1 = -((1 / 2) / (x + 1 / 2)) := by field_simp; ring
    linarith
  have hden0 : 0 < (1 / 2) / (x + 1 / 2) := by positivity
  have hnum0 : 0 ≤ Real.log (x + d) - Real.log x := by
    have := Real.log_le_log hx (show x ≤ x + d by linarith); linarith
  calc (Real.log (x + d) - Real.log x) / (Real.log (x + 1 / 2) - Real.log x)
      ≤ (d / x) / ((1 / 2) / (x + 1 / 2)) := by
        apply div_le_div₀ (by positivity) hnum hden0 hden
    _ = 2 * d + d / x := by field_simp

/-- **Under RH, `ζ(σ + it)^{±1} ≤ exp(C (log t)^{2 − 2σ + ε})` for `1/2 < σ < 1`, `ε > 0` and all
large `t`.** -/
theorem zeta_exp_bound_of_riemannHypothesis (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ)
    (hσ1 : σ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ Real.exp (C * Real.log t ^ (2 - 2 * σ + ε)) ∧
      ‖riemannZeta ((σ : ℂ) + t * I)‖⁻¹ ≤ Real.exp (C * Real.log t ^ (2 - 2 * σ + ε)) := by
  set η : ℝ := min (min (ε / 8) (σ - 1 / 2)) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hη1 : η ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ σ - 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ 1 / 4 := min_le_right _ _
  set x : ℝ := 1 + 1 / ε with hx
  have hx1 : 1 ≤ x := by
    have : 0 < 1 / ε := by positivity
    linarith
  have hxε : 1 / ε ≤ x := by linarith
  set σ₁ : ℝ := 1 + η + x with hσ₁
  have hσ₁2 : 2 ≤ σ₁ := by linarith
  have hσlo : 1 / 2 + η ≤ σ := by linarith
  have hσhi : σ ≤ 1 + η := by linarith
  obtain ⟨K, hK, hKb⟩ := RHLindelof.norm_zeta_le_lin
  set θ' : ℝ := 2 - 2 * σ + ε with hθ'
  set θ : ℝ := (Real.log (σ₁ - σ) - Real.log (σ₁ - 1 - η)) /
      (Real.log (σ₁ - 1 / 2 - η) - Real.log (σ₁ - 1 - η)) with hθ
  have hr1 : σ₁ - 1 - η = x := by rw [hσ₁]; ring
  have hlt13 : Real.log (σ₁ - 1 - η) < Real.log (σ₁ - 1 / 2 - η) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hl12 := Real.log_le_log (show 0 < σ₁ - 1 - η by linarith)
    (show σ₁ - 1 - η ≤ σ₁ - σ by linarith)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith [Real.log_le_log (show 0 < σ₁ - σ by linarith)
      (show σ₁ - σ ≤ σ₁ - 1 / 2 - η by linarith)]
  have hθθ' : θ ≤ θ' := by
    have h := theta_le (x := x) (η := η) (σ := σ) (by linarith) hσhi
    have e1 : x + (1 + η - σ) = σ₁ - σ := by rw [hσ₁]; ring
    have e2 : x + 1 / 2 = σ₁ - 1 / 2 - η := by rw [hσ₁]; ring
    rw [e1, e2, ← hr1] at h
    refine h.trans ?_
    rw [hr1]
    have h3 : (1 + η - σ) / x ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 ≤ ε * x := by
        have := mul_le_mul_of_nonneg_left hxε hε.le
        rwa [mul_one_div_cancel hε.ne'] at this
      nlinarith
    linarith
  -- constants
  set M₁ := Real.log (3 * ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2)) + 1)) with hM₁
  have hZ0 : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2) := tsum_nonneg fun n => by positivity
  have hM₁0 : 0 ≤ M₁ := (Real.log_pos (by linarith)).le
  set a := 4 * M₁ * (σ₁ - 1 - η) / η with ha
  have ha0 : 0 ≤ a := by rw [ha, hr1]; positivity
  set D := 8 * (σ₁ - 1 / 2 - η) / η with hD
  have hD0 : 0 ≤ D := by
    rw [hD]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    positivity
  set C₀ := max 1 a * max 1 D with hC₀
  refine ⟨C₀ + 2, max (σ₁ + 4) (max (Real.exp 1) (6 * K)), fun t ht => ?_⟩
  have ht4 : σ₁ + 4 ≤ t := (le_max_left _ _).trans ht
  have hte : Real.exp 1 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htK : 6 * K ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht0 : 0 < t := by linarith
  have hlog1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0]; exact hte
  have hL : Real.log (6 * K * t) ≤ 2 * Real.log t := by
    rw [show 2 * Real.log t = Real.log (t * t) by
      rw [Real.log_mul (by linarith) (by linarith)]; ring]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hL0 : 0 ≤ Real.log (6 * K * t) := Real.log_nonneg (by nlinarith)
  have hmain := log_bound_general hRH hσ₁2 hη0 hη3 hσlo hσhi hK hKb ht4
  simp only at hmain
  set b := 4 * (σ₁ - 1 / 2 - η) * Real.log (6 * K * t) / η with hb
  have hb0 : 0 ≤ b := by
    rw [hb]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    positivity
  have hbD : b ≤ D * Real.log t := by
    rw [hb, hD]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη0]
    have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * (σ₁ - 1 / 2 - η) by linarith)
    linarith
  have hA : a ^ (1 - θ) ≤ max 1 a := by
    rcases le_or_gt a 1 with h | h
    · exact (Real.rpow_le_one ha0 h (by linarith)).trans (le_max_left _ _)
    · calc a ^ (1 - θ) ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
        _ = a := Real.rpow_one a
        _ ≤ max 1 a := le_max_right _ _
  have hB : b ^ θ ≤ max 1 D * Real.log t ^ θ' := by
    calc b ^ θ ≤ (D * Real.log t) ^ θ := Real.rpow_le_rpow hb0 hbD hθ0
      _ = D ^ θ * Real.log t ^ θ := Real.mul_rpow hD0 (by linarith)
      _ ≤ max 1 D * Real.log t ^ θ' := by
          gcongr
          · rcases le_or_gt D 1 with h | h
            · exact (Real.rpow_le_one hD0 h hθ0).trans (le_max_left _ _)
            · calc D ^ θ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hθ1
                _ = D := Real.rpow_one D
                _ ≤ max 1 D := le_max_right _ _
  have hP : 1 ≤ Real.log t ^ θ' := Real.one_le_rpow hlog1 (by linarith)
  have hE : a ^ (1 - θ) * b ^ θ ≤ C₀ * Real.log t ^ θ' := by
    rw [hC₀, mul_assoc]
    exact mul_le_mul hA hB (by positivity) (by positivity)
  have hfin : ∀ c : ℝ, 0 < c → c ≤ Real.exp 2 →
      c * Real.exp (a ^ (1 - θ) * b ^ θ) ≤ Real.exp ((C₀ + 2) * Real.log t ^ θ') := by
    intro c hc hc2
    calc c * Real.exp (a ^ (1 - θ) * b ^ θ) ≤ Real.exp 2 * Real.exp (C₀ * Real.log t ^ θ') := by
          gcongr
      _ = Real.exp (2 + C₀ * Real.log t ^ θ') := by rw [Real.exp_add]
      _ ≤ Real.exp ((C₀ + 2) * Real.log t ^ θ') := by
          apply Real.exp_le_exp.mpr
          have e : (C₀ + 2) * Real.log t ^ θ' = C₀ * Real.log t ^ θ' + 2 * Real.log t ^ θ' := by
            ring
          linarith
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  exact ⟨hmain.1.trans (hfin 2 (by norm_num) h2), hmain.2.trans (hfin 3 (by norm_num) h3)⟩

end LeanClassics.RHLogBound
