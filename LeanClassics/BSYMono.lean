/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BSYMono.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Under RH, log|ζ(σ + it)| is almost nondecreasing in σ near the critical line (Balazard–Saias–Yor
criterion, step RH ⇒ I = 0).

Under RH, Re ξ'/ξ(s) > 0 for Re s > 1/2 (`Lagarias.rh_imp_pos`), and ξ'/ξ = Γℝ'/Γℝ + 1/s + 1/(s − 1)
+ ζ'/ζ (zeta23 `logDeriv_xi_eq`). With Γℝ'/Γℝ(s) = −(log π)/2 + ½ψ(s/2) and zeta23's Stirling bound
Re ψ(a + iy) ≤ log(1 + |y|) + 20 (0 < a < 1), this gives for 1/2 < σ < 1
  ∂/∂σ log|ζ(σ + it)| = Re ζ'/ζ(σ + it) ≥ −B(t),   B(t) = 12 + log(1 + |t|),
hence, for 1/2 ≤ σ ≤ 3/4 and ζ(1/2 + it) ≠ 0,
  log|ζ(σ + it)| ≥ log|ζ(1/2 + it)| − (σ − 1/2) B(t).
-/
import LeanClassics.BSYCriterion
import LeanClassics.Lagarias
import Zeta23.GammaFacts.Mu

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.BSY

/-- B(t) = 12 + log(1 + |t|). -/
def B (t : ℝ) : ℝ := 12 + Real.log (1 + |t|)

/-- Re ψ(a + iy) ≤ log(1 + |y|) + 20 for 0 < a < 1. -/
lemma re_digamma_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (y : ℝ) :
    (Complex.digamma ((a : ℂ) + Complex.I * y)).re ≤ Real.log (1 + |y|) + 20 := by
  have hlog0 : 0 ≤ Real.log (1 + |y|) := Real.log_nonneg (by linarith [abs_nonneg y])
  rcases le_or_gt (1 / 2) |y| with hy | hy
  · have h := Zeta23.StirlingVert.re_digamma_stirling' ha0 ha1.le hy
    have hy2 : 1 / 4 ≤ y ^ 2 := by rw [← sq_abs]; nlinarith
    have h5 : 5 / y ^ 2 ≤ 20 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hl : Real.log |y| ≤ Real.log (1 + |y|) :=
      Real.log_le_log (by linarith) (by linarith)
    have := (abs_le.mp h).2
    linarith
  · -- |y| < 1/2: the real part depends on y², and is monotone in |y|
    have heven : (Complex.digamma ((a : ℂ) + Complex.I * y)).re
        = (Complex.digamma ((a : ℂ) + Complex.I * |y|)).re := by
      rw [Zeta23.MuFields.re_digamma_vertical ha0 ha1, Zeta23.MuFields.re_digamma_vertical ha0 ha1,
        sq_abs]
    have hmono := Zeta23.MuFields.re_digamma_mono ha0 ha1 (abs_nonneg y)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) hy.le
    simp only at hmono
    have h := Zeta23.StirlingVert.re_digamma_stirling' ha0 ha1.le (t := 1 / 2) (by norm_num)
    have := (abs_le.mp h).2
    have hl : Real.log |(1 / 2 : ℝ)| ≤ 0 := by
      rw [abs_of_pos (by norm_num)]; exact (Real.log_neg (by norm_num) (by norm_num)).le
    norm_num at this hl hmono
    rw [heven]
    linarith

/-- **Under RH, Re ζ'/ζ(σ + it) ≥ −B(t) for 1/2 < σ < 1.** -/
lemma re_logDeriv_zeta_ge (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) (hσ1 : σ < 1)
    (t : ℝ) : -B t ≤ (logDeriv riemannZeta ((σ : ℂ) + t * I)).re := by
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hs0 : 0 < s.re := by rw [hsre]; linarith
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hs] at this; linarith
  have hζ : riemannZeta s ≠ 0 := RHLindelof.zeta_ne_zero_of_RH hRH (by rw [hsre]; exact hσ) hs1
  have hξ : Lagarias.ξ s ≠ 0 := by
    rw [Lagarias.ξ_eq, Zeta23.XiPrime.xi_eq_Gammaℝ_mul_zeta hs0 hs1]
    have hs0' : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
    exact mul_ne_zero (div_ne_zero (mul_ne_zero hs0' (sub_ne_zero.mpr hs1)) two_ne_zero)
      (mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs0) hζ)
  have hpos := Lagarias.rh_imp_pos hRH (by rw [hsre]; exact hσ) hξ
  rw [Lagarias.ξ_eq, Zeta23.XiPrime.logDeriv_xi_eq hs0 hs1 hζ, Zeta23.XiPrime.Lfn,
    Zeta23.RvM.logDeriv_Gammaℝ hs0] at hpos
  simp only [add_re] at hpos
  -- the four terms
  have h1 : ((1 : ℂ) / s).re ≤ 2 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hsre]
    have hn : σ * σ ≤ σ * σ + s.im * s.im := by nlinarith
    have hpos : 0 < σ * σ + s.im * s.im := by nlinarith
    rw [div_le_iff₀ hpos]
    nlinarith
  have h2 : ((1 : ℂ) / (s - 1)).re ≤ 0 := by
    rw [one_div, Complex.inv_re]
    apply div_nonpos_of_nonpos_of_nonneg
    · simp [hsre]; linarith
    · exact Complex.normSq_nonneg _
  have h3 : (-(Real.log Real.pi : ℂ) / 2).re ≤ 0 := by
    have : (-(Real.log Real.pi : ℂ) / 2).re = -(Real.log Real.pi) / 2 := by
      simp
    rw [this]
    have := Real.log_nonneg (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
    linarith
  have h4 : ((1 / 2 : ℂ) * Complex.digamma (s / 2)).re ≤ 10 + Real.log (1 + |t|) := by
    have e : s / 2 = ((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) := by
      rw [hs]; push_cast; ring
    rw [e]
    have hre : ((1 / 2 : ℂ) * Complex.digamma (((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))).re
        = (1 / 2) * (Complex.digamma (((σ / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))).re := by
      simp [Complex.mul_re]
    rw [hre]
    have hd := re_digamma_le (a := σ / 2) (by linarith) (by linarith) (t / 2)
    have hl : Real.log (1 + |t / 2|) ≤ Real.log (1 + |t|) := by
      apply Real.log_le_log (by positivity)
      rw [abs_div, abs_two]; linarith [abs_nonneg t]
    have hl0 : 0 ≤ Real.log (1 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    linarith
  unfold B
  linarith

/-- **Under RH, log|ζ| almost increases off the critical line.** For ζ(1/2 + it) ≠ 0 and
1/2 ≤ σ ≤ 3/4: log|ζ(1/2 + it)| − (σ − 1/2) B(t) ≤ log|ζ(σ + it)|. -/
theorem log_norm_zeta_ge (hRH : RiemannHypothesis) {t : ℝ}
    (ht : riemannZeta (1 / 2 + (t : ℂ) * I) ≠ 0) {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ 3 / 4) :
    Real.log ‖riemannZeta (1 / 2 + (t : ℂ) * I)‖ - (σ - 1 / 2) * B t
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  set p : ℝ → ℂ := fun x => riemannZeta ((x : ℂ) + t * I) with hp
  have hne1 : ∀ x : ℝ, x ≤ 3 / 4 → (x : ℂ) + t * I ≠ 1 := by
    intro x hx h; have := congrArg Complex.re h; simp at this; linarith
  have hpne : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 4), p x ≠ 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]; simpa [hp] using ht
    · exact RHLindelof.zeta_ne_zero_of_RH hRH (by simpa using h) (hne1 x hx.2)
  have hpd : ∀ x : ℝ, x ≤ 3 / 4 →
      HasDerivAt p (deriv riemannZeta ((x : ℂ) + t * I)) x := by
    intro x hx
    have h := ((differentiableAt_riemannZeta (hne1 x hx)).hasDerivAt.comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const (t * I)))
    simp only [mul_one] at h
    exact h.comp_ofReal
  -- φ(x) = log(‖p x‖²)/2 + B t · x is monotone on [1/2, 3/4]
  set φ : ℝ → ℝ := fun x => Real.log (‖p x‖ ^ 2) / 2 + B t * x with hφ
  have hφd : ∀ x ∈ Icc (1 / 2 : ℝ) (3 / 4), HasDerivAt φ
      ((2 * inner ℝ (p x) (deriv riemannZeta ((x : ℂ) + t * I))) / ‖p x‖ ^ 2 / 2 + B t) x := by
    intro x hx
    have hsq := (hpd x hx.2).norm_sq
    have hlog := hsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hpne x hx)))
    exact (hlog.div_const 2).add ((hasDerivAt_id x).const_mul (B t) |>.congr_deriv (by simp))
  have hmono : MonotoneOn φ (Icc (1 / 2 : ℝ) (3 / 4)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hφd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hφd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hφd x (Ioo_subset_Icc_self hx)).deriv]
      have hx' := Ioo_subset_Icc_self hx
      have hpx := hpne x hx'
      have hl := re_logDeriv_zeta_ge hRH hx.1 (by linarith [hx.2]) t
      set z : ℂ := (x : ℂ) + t * I
      have hd : deriv riemannZeta z = p x * logDeriv riemannZeta z := by
        rw [logDeriv_apply]
        have : p x = riemannZeta z := rfl
        rw [this, mul_div_cancel₀ _ (this ▸ hpx)]
      rw [hd, Complex.inner]
      have e : (p x * logDeriv riemannZeta z * (starRingEnd ℂ) (p x)).re
          = ‖p x‖ ^ 2 * (logDeriv riemannZeta z).re := by
        rw [mul_comm (p x) (logDeriv riemannZeta z), mul_assoc, Complex.mul_conj,
          Complex.re_mul_ofReal, mul_comm, Complex.sq_norm]
      rw [e]
      have hn : 0 < ‖p x‖ ^ 2 := by positivity
      field_simp
      linarith
  have hmem12 : (1 / 2 : ℝ) ∈ Icc (1 / 2 : ℝ) (3 / 4) := ⟨le_rfl, by norm_num⟩
  have hmemσ : σ ∈ Icc (1 / 2 : ℝ) (3 / 4) := ⟨h1, h2⟩
  have hm := hmono hmem12 hmemσ h1
  have hp12 : p (1 / 2) = riemannZeta (1 / 2 + (t : ℂ) * I) := by simp [hp]
  simp only [hφ, Real.log_pow, hp12] at hm
  have hpσ : p σ = riemannZeta ((σ : ℂ) + t * I) := rfl
  rw [hpσ] at hm
  push_cast at hm
  linarith

end LeanClassics.BSY
