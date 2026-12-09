/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LogZetaInvRH.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.LogZetaRH

/-!
# The matching bound under RH: `|log |ζ(σ + it)|| ≤ C log t / log log t` off the line

**Theorem** (Littlewood 1924; Titchmarsh §14.14). Under RH there are `C, T₀` with
`|log |ζ(σ + iT)|| ≤ C log T / log log T` for every `T ≥ T₀` and every `σ ≥ 1/2 + 16/log log T`.
Both signs are covered, so `|1/ζ(σ + iT)| ≤ exp(C log T / log log T)` as well as
`|ζ(σ + iT)| ≤ exp(C log T / log log T)` there. (On the line itself `1/ζ` is unbounded near every
zero, so some distance `σ − 1/2 ≫ 1/log log T` is needed for the lower bound.)

Proof: Selberg's method as in `LeanClassics.SBound` and `LeanClassics.LogZetaRH`, from a general
start point. With `ℓ = log x ≥ 8` and `σ ∈ [1/2 + 8/ℓ, 2]`,
  `log |ζ(σ + iT)| = log |ζ(2 + iT)| − Re ∫_σ^2 ζ′/ζ(u + iT) du`,
`|log |ζ(2 + iT)|| ≤ 2` (`‖ζ(s) − 1‖ ≤ π²/6 − 1` on `Re s ≥ 2`), and the integral is bounded by
`norm_integral_upper_of_le`, which is `SBound.norm_integral_upper` with `σ₁ = 1/2 + 8/ℓ` replaced by
any `σ₁ ≥ 1/2 + 8/ℓ`: the integrated zero sum (`SBound.norm_integral_K_le`) is already general, its
coefficient `(2/ℓ)/(σ₁ − 1/2)` is at most `1/4`, and `SBound.absorb` applies at `σ₁` because
`(σ₁ − 1/2) ℓ ≥ 8`. Then `x = √(log T)`, so `8/ℓ = 16/log log T`.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.LogZetaInvRH

open LeanClassics.SBound LeanClassics.ZeroSum LeanClassics.LogZetaRH

/-- **`SBound.norm_integral_upper` from a general start point** `σ₁ ∈ [1/2 + 8/log x, 2]`. -/
theorem norm_integral_upper_of_le (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T σ₁ : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) (h1' : 1 / 2 + 8 / Real.log x ≤ σ₁) (h2 : σ₁ ≤ 2) :
    Real.log x * ‖∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)‖
      ≤ 3 / 2 * (3 * (Real.log x + 1 + x) + 4 * x * Real.log x ^ 2 + Real.log x * (3 / 2)
          + Real.log x * M)
        + (3 + 3 * M + ‖logDeriv riemannZeta (pt T σ₁)‖ + Pv (pt T σ₁) / 4) := by
  set ℓ := Real.log x with hℓdef
  have hℓ0 : 0 < ℓ := by linarith
  have h80 : 0 < 8 / ℓ := by positivity
  have h1 : 1 / 2 < σ₁ := by linarith
  have hT0 : T ≠ 0 := by linarith
  have hTa : 2 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT
  have hIcc : ∀ σ ∈ Icc σ₁ 2, 1 / 2 < (pt T σ).re := fun σ hσ => by simp; linarith [hσ.1]
  set K : ℝ → ℂ := fun σ => ∑' ρ, kterm x T ρ σ with hK
  have hKval : ∀ σ ∈ Icc σ₁ 2,
      K σ = Ax x (pt T σ) - ℓ * Rr (pt T σ) + ℓ * Dd (pt T σ) := fun σ hσ =>
    (hasSum_K (by linarith [hIcc σ hσ]) (pt_ne_one hT0 σ)
      (zeta_ne_zero_of_half_lt hRH (hIcc σ hσ)) hx).tsum_eq
  have hKcont : ContinuousOn K (Icc σ₁ 2) :=
    continuousOn_tsum (fun ρ => (continuousOn_kterm hRH (by linarith) T ρ).mono
        fun σ hσ => by simpa using hIcc σ hσ)
      (hasSum_Q hRH (s := pt T σ₁) (by simpa using h1) (pt_ne_one hT0 σ₁) 4).summable
      fun ρ σ hσ => norm_kterm_le hRH hx.le h1 hσ.1 ρ
  have hZcont : ContinuousOn (fun σ : ℝ => logDeriv riemannZeta (pt T σ)) (Icc σ₁ 2) := by
    have := continuousOn_logDeriv_line (T := T) (S := Icc σ₁ 2) (c := 0)
      (fun σ hσ => by rw [add_zero]; exact zeta_ne_zero_of_half_lt hRH (hIcc σ hσ))
      (fun σ _ => by rw [add_zero]; exact pt_ne_one hT0 σ)
    simpa using this
  have i1 : IntervalIntegrable (fun σ : ℝ => (ℓ : ℂ) * logDeriv riemannZeta (pt T σ)) volume σ₁ 2 :=
    (hZcont.intervalIntegrable_of_Icc h2).const_mul _
  have iK : IntervalIntegrable K volume σ₁ 2 := hKcont.intervalIntegrable_of_Icc h2
  have hsplit : (ℓ : ℂ) * ∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)
      = (∫ σ in σ₁..2, ((ℓ : ℂ) * logDeriv riemannZeta (pt T σ) + K σ)) - ∫ σ in σ₁..2, K σ := by
    rw [intervalIntegral.integral_add i1 iK, intervalIntegral.integral_const_mul]; ring
  -- the bounded part
  set Wb := 3 * (ℓ + 1 + x) + 4 * x * ℓ ^ 2 + ℓ * (3 / 2) + ℓ * M with hWb
  have hW : ‖∫ σ in σ₁..2, ((ℓ : ℂ) * logDeriv riemannZeta (pt T σ) + K σ)‖ ≤ 3 / 2 * Wb := by
    have hpt : ∀ σ ∈ Ι σ₁ 2, ‖(ℓ : ℂ) * logDeriv riemannZeta (pt T σ) + K σ‖ ≤ Wb := by
      intro σ hσ
      rw [Set.uIoc_of_le h2] at hσ
      have hσ' : σ ∈ Icc σ₁ 2 := ⟨hσ.1.le, hσ.2⟩
      rw [hKval σ hσ']
      have e : (ℓ : ℂ) * logDeriv riemannZeta (pt T σ)
          + (Ax x (pt T σ) - ℓ * Rr (pt T σ) + ℓ * Dd (pt T σ))
          = Ax x (pt T σ) - ℓ * Rr (pt T σ) + ℓ * logDeriv riemannZeta (pt T σ + 2) := by
        unfold Dd; ring
      rw [e]
      have hA := norm_Ax_le hx.le (s := pt T σ) (by simp; linarith [hσ.1])
        (by simp; linarith)
      have hR := norm_Rr_le (s := pt T σ) (by simpa using hTa)
      have hZ := hM (pt T σ + 2) (by simp; linarith [hσ.1])
      have n1 : ‖(ℓ : ℂ) * Rr (pt T σ)‖ ≤ ℓ * (3 / 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ0.le]; gcongr
      have n2 : ‖(ℓ : ℂ) * logDeriv riemannZeta (pt T σ + 2)‖ ≤ ℓ * M := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ0.le]; gcongr
      have := norm_add_le (Ax x (pt T σ) - ℓ * Rr (pt T σ))
        ((ℓ : ℂ) * logDeriv riemannZeta (pt T σ + 2))
      have := norm_sub_le (Ax x (pt T σ)) ((ℓ : ℂ) * Rr (pt T σ))
      rw [hWb]; linarith
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
    have hWb0 : 0 ≤ Wb := by rw [hWb]; positivity
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    have hlen : |2 - σ₁| ≤ 3 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
    nlinarith [abs_nonneg (2 - σ₁)]
  -- the zero sum: the coefficient `(2/ℓ)/(σ₁ − 1/2)` is at most `1/4`
  have hKint : ‖∫ σ in σ₁..2, K σ‖ ≤ 3 + 3 * M + ‖logDeriv riemannZeta (pt T σ₁)‖
      + Pv (pt T σ₁) / 4 := by
    have h := norm_integral_K_le hRH hM hx hT h1 h2
    have hq : (2 / ℓ) / (σ₁ - 1 / 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      have : 2 / ℓ = 1 / 4 * (8 / ℓ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have hP0 : 0 ≤ Pv (pt T σ₁) := P_nonneg hRH (by simpa using h1) (pt_ne_one hT0 σ₁)
    have hq' := mul_le_mul_of_nonneg_right hq hP0
    rw [← hℓdef] at h
    have : ‖∫ σ in σ₁..2, K σ‖ = ‖∫ σ in σ₁..2, ∑' ρ, kterm x T ρ σ‖ := by rw [hK]
    rw [this]
    linarith
  have e : ℓ * ‖∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)‖
      = ‖(ℓ : ℂ) * ∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ0.le]
  rw [e, hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **Explicit integral bound**: under RH, for `x > 1` with `ℓ = log x ≥ 8`, `T ≥ 2` and
`σ ∈ [1/2 + 8/ℓ, 2]`, `|∫_σ^2 ζ′/ζ(u + iT) du| ≤ (13M + 124)(x ℓ + (log(T+3) + 5)/ℓ)`. -/
theorem norm_integral_le_explicit (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T σ₁ : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) (h1' : 1 / 2 + 8 / Real.log x ≤ σ₁) (h2 : σ₁ ≤ 2) :
    ‖∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)‖
      ≤ (13 * M + 124) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) := by
  have hℓ0 : 0 < Real.log x := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
  have hT0 : T ≠ 0 := by linarith
  have hTa : 2 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT
  have hδ0 : 0 < 8 / Real.log x := by positivity
  have hI2 := norm_integral_upper_of_le hRH hM hx hℓ hT h1' h2
  set G := Real.log (T + 3) + 5 with hG
  have hG0 : 0 ≤ G := by have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); linarith
  set s₁ := pt T σ₁ with hs₁
  have hs1re : s₁.re = σ₁ := by simp [hs₁]
  have hs1 : 1 / 2 < s₁.re := by rw [hs1re]; linarith
  have hab := absorb hRH hs1 (pt_ne_one hT0 σ₁) hx (by
    rw [hs1re]
    have := mul_le_mul_of_nonneg_right (show 8 / Real.log x ≤ σ₁ - 1 / 2 by linarith) hℓ0.le
    rwa [div_mul_cancel₀ _ hℓ0.ne'] at this)
  have hP := P_le s₁
  have hP0 : 0 ≤ Pv s₁ := P_nonneg hRH hs1 (pt_ne_one hT0 σ₁)
  have hAx := norm_Ax_le hx.le (s := s₁) (by linarith) (by simp [hs₁]; linarith)
  have hR := norm_Rr_le (s := s₁) (by simpa [hs₁] using hTa)
  have hM2 := hM (s₁ + 2) (by simp [hs₁]; linarith)
  have n1 := norm_one_div_le (w := s₁) (by simpa [hs₁] using hTa)
  have n2 := norm_one_div_le (w := s₁ - 1) (by simpa [hs₁] using hTa)
  have hΓ := norm_logDeriv_Gammaℝ_le (s := s₁) (by linarith) (by rw [hs1re]; linarith)
    (by simpa [hs₁] using hTa)
  have hs1im : |s₁.im| = T := by
    have e : s₁.im = T := by simp [hs₁]
    rw [e]; exact abs_of_pos (by linarith)
  rw [hs1im] at hΓ
  set Z := ‖logDeriv riemannZeta s₁‖ with hZ
  set ℓ := Real.log x with hℓdef
  have hBℓ : 2 * ‖Ax x s₁‖ / ℓ ≤ (3 * (ℓ + 1 + x) + 4 * x * ℓ ^ 2) / 4 := by
    rw [div_le_iff₀ hℓ0]
    have := norm_nonneg (Ax x s₁)
    have h3 : 0 ≤ 3 * (ℓ + 1 + x) + 4 * x * ℓ ^ 2 := by positivity
    nlinarith
  have hZb : Z ≤ 2 * M + (3 * (ℓ + 1 + x) + 4 * x * ℓ ^ 2) / 4 + 4 + G := by linarith
  have hPb : Pv s₁ ≤ Z + 1 + G := by linarith
  have hZ0 : 0 ≤ Z := norm_nonneg _
  have hI0 : ℓ * 0 ≤ 8 * (Z + 2 + 2 * G) + 32 * Pv s₁ := by rw [mul_zero]; positivity
  have key := assembly_arith hℓ hx.le hM0 hG0 hZb hPb hI0 hI2
  rw [zero_add] at key
  have hfin : (13 * M + 124) * (x * ℓ + G / ℓ) = (13 * M + 124) * (x * ℓ ^ 2 + G) / ℓ := by
    field_simp
  rw [hfin, le_div_iff₀ hℓ0, mul_comm]
  exact key

/-- `|log |ζ(s)|| ≤ 2` on `Re s ≥ 2`, from `‖ζ(s) − 1‖ ≤ π²/6 − 1`. -/
lemma abs_log_norm_le_two {s : ℂ} (hs : 2 ≤ s.re) : |Real.log ‖riemannZeta s‖| ≤ 2 := by
  have h := Zeta23.RvM.norm_riemannZeta_sub_one_le hs
  have hup : ‖riemannZeta s‖ ≤ Real.pi ^ 2 / 6 := by
    have := norm_le_norm_add_norm_sub' (riemannZeta s) 1
    rw [norm_one] at this
    linarith
  have hlo : 2 - Real.pi ^ 2 / 6 ≤ ‖riemannZeta s‖ := by
    have := norm_sub_norm_le (1 : ℂ) (riemannZeta s)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_three
  have he1 := Real.exp_one_gt_d9
  have hpos : 0 < ‖riemannZeta s‖ := by nlinarith
  rw [abs_le]
  constructor
  · -- `exp (−2) ≤ 1/3 ≤ 2 − π²/6`
    rw [neg_le, ← Real.log_inv, ← Real.log_exp 2]
    refine Real.log_le_log (inv_pos.mpr hpos) ?_
    have h3 : (1 : ℝ) / 3 ≤ ‖riemannZeta s‖ := by nlinarith
    have he2 : (3 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    rw [inv_le_comm₀ hpos (Real.exp_pos _)]
    calc (Real.exp 2)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) he2
      _ ≤ _ := by simpa using h3
  · rw [← Real.log_exp 2]
    refine Real.log_le_log hpos (hup.trans ?_)
    have := Real.add_one_le_exp (2 : ℝ)
    nlinarith

/-- **Explicit two-sided form**: under RH, for `x > 1` with `ℓ = log x ≥ 8`, `T ≥ 2` and
`σ ≥ 1/2 + 8/ℓ`, `|log |ζ(σ + iT)|| ≤ 2 + (13M + 124)(x ℓ + (log(T+3) + 5)/ℓ)`. -/
theorem abs_log_norm_le_explicit (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T σ : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) (hσ : 1 / 2 + 8 / Real.log x ≤ σ) :
    |Real.log ‖riemannZeta (pt T σ)‖|
      ≤ 2 + (13 * M + 124) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) := by
  have hℓ0 : 0 < Real.log x := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
  have hx0 : 0 ≤ x := by linarith
  have hT0 : T ≠ 0 := by linarith
  have hG0 : 0 ≤ Real.log (T + 3) + 5 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); linarith
  have hR0 : 0 ≤ (13 * M + 124) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) := by
    positivity
  rcases le_or_gt 2 σ with h2 | h2
  · have := abs_log_norm_le_two (s := pt T σ) (by simpa using h2)
    linarith
  have hδ0 : 0 < 8 / Real.log x := by positivity
  have hσ0 : 1 / 2 < σ := by linarith
  have hζ : ∀ u ∈ Icc σ 2, riemannZeta (pt T u) ≠ 0 := fun u hu =>
    zeta_ne_zero_of_half_lt hRH (by simp; linarith [hu.1])
  have hc : ContinuousOn (fun u : ℝ => logDeriv riemannZeta (pt T u)) (Icc σ 2) := by
    have := continuousOn_logDeriv_line (T := T) (S := Icc σ 2) (c := 0)
      (fun u hu => by rw [add_zero]; exact hζ u hu)
      (fun u _ => by rw [add_zero]; exact pt_ne_one hT0 u)
    simpa using this
  have hcr : ContinuousOn (fun u : ℝ => (logDeriv riemannZeta (pt T u)).re) (Icc σ 2) :=
    Complex.continuous_re.comp_continuousOn hc
  have hftc : Real.log ‖riemannZeta (pt T 2)‖ - Real.log ‖riemannZeta (pt T σ)‖
      = (∫ u in σ..2, logDeriv riemannZeta (pt T u)).re := by
    have hd : ∀ u ∈ uIcc σ 2, HasDerivAt (fun u : ℝ => Real.log ‖riemannZeta (pt T u)‖)
        (logDeriv riemannZeta (pt T u)).re u := fun u hu => by
      rw [Set.uIcc_of_le h2.le] at hu
      exact hasDerivAt_log_norm hT0 (hζ u hu)
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.intervalIntegral_comp_comm _
      ((hc.mono (by rw [Set.uIcc_of_le h2.le])).intervalIntegrable)]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcr.mono (by rw [Set.uIcc_of_le h2.le])).intervalIntegrable)).symm
  have hI := norm_integral_le_explicit hRH hM hx hℓ hT hσ h2.le
  have hre := Complex.abs_re_le_norm (∫ u in σ..2, logDeriv riemannZeta (pt T u))
  have h2b := abs_log_norm_le_two (s := pt T 2) (by simp)
  rw [← hftc] at hre
  have := abs_sub_abs_le_abs_sub (Real.log ‖riemannZeta (pt T σ)‖)
    (Real.log ‖riemannZeta (pt T 2)‖)
  rw [abs_sub_comm] at this
  linarith

/-- **Littlewood under RH, off the line, both signs**: there are `C, T₀` such that
`|log |ζ(σ + iT)|| ≤ C log T / log log T` for all `T ≥ T₀` and `σ ≥ 1/2 + 16 / log log T`. -/
theorem abs_log_norm_zeta_le (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log T) ≤ σ →
      |Real.log ‖riemannZeta (σ + T * I)‖| ≤ C * (Real.log T / Real.log (Real.log T)) := by
  obtain ⟨M, hM0, hM⟩ := exists_logDeriv_bound_two
  refine ⟨2 + 12 * (13 * M + 124), Real.exp (Real.exp 16), fun T hT σ hσ => ?_⟩
  have hTpos : 0 < T := by linarith [Real.exp_pos (Real.exp 16)]
  have hT2 : Real.exp 16 + 1 ≤ T := le_trans (Real.add_one_le_exp _) hT
  set L := Real.log T with hLdef
  have hL : Real.exp 16 ≤ L := by
    rw [hLdef, ← Real.log_exp (Real.exp 16)]
    exact Real.log_le_log (Real.exp_pos _) hT
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (16 : ℝ)]
  set lam := Real.log L with hlam
  have hlam16 : 16 ≤ lam := by
    rw [hlam, ← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hlam0 : 0 < lam := by linarith
  have hq1 : 1 ≤ L / lam := by
    rw [le_div_iff₀ hlam0, one_mul]
    have := Real.log_le_sub_one_of_pos (show 0 < L by linarith)
    linarith
  set x := Real.sqrt L with hxdef
  have hx1 : 1 < x := by
    rw [hxdef, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.add_one_le_exp (16 : ℝ)])
  have hℓ : Real.log x = lam / 2 := by rw [hxdef, Real.log_sqrt (by linarith)]
  have hℓ8 : 8 ≤ Real.log x := by rw [hℓ]; linarith
  have hσ' : 1 / 2 + 8 / Real.log x ≤ σ := by
    rw [hℓ, show 8 / (lam / 2) = 16 / lam by field_simp; ring]; exact hσ
  have hE := abs_log_norm_le_explicit (T := T) hRH hM hx1 hℓ8
    (by linarith [Real.add_one_le_exp (16 : ℝ)]) hσ'
  have hsq := log_sq_le_sqrt hL1
  rw [← hlam, ← hxdef] at hsq
  have hxx : x * x = L := Real.mul_self_sqrt (by linarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hA : x * Real.log x ≤ 8 * (L / lam) := by
    rw [hℓ, show 8 * (L / lam) = 8 * L / lam by ring, le_div_iff₀ hlam0]
    nlinarith [mul_le_mul_of_nonneg_left hsq hx0]
  have hG : Real.log (T + 3) + 5 ≤ 2 * L := by
    have h1 : Real.log (T + 3) ≤ Real.log 2 + L := by
      rw [hLdef, ← Real.log_mul (by norm_num) hTpos.ne']
      exact Real.log_le_log (by linarith) (by linarith [Real.add_one_le_exp (16 : ℝ)])
    have := Real.log_two_lt_d9
    have : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    linarith
  have hB : (Real.log (T + 3) + 5) / Real.log x ≤ 4 * (L / lam) := by
    rw [hℓ, div_le_iff₀ (by linarith), show 4 * (L / lam) * (lam / 2) = 2 * L by field_simp; ring]
    exact hG
  have hc0 : 0 ≤ 13 * M + 124 := by positivity
  have e : pt T σ = (σ : ℂ) + T * I := rfl
  rw [e] at hE
  calc _ ≤ 2 + (13 * M + 124) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) := hE
    _ ≤ 2 + (13 * M + 124) * (8 * (L / lam) + 4 * (L / lam)) := by gcongr
    _ ≤ 2 * (L / lam) + 12 * (13 * M + 124) * (L / lam) := by linarith
    _ = (2 + 12 * (13 * M + 124)) * (L / lam) := by ring

/-- **The `1/ζ` bound** (Titchmarsh §14.14): under RH,
`log |1/ζ(σ + iT)| ≤ C log T / log log T` for `T ≥ T₀`, `σ ≥ 1/2 + 16 / log log T`. -/
theorem log_norm_inv_zeta_le (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log T) ≤ σ →
      Real.log ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ C * (Real.log T / Real.log (Real.log T)) := by
  obtain ⟨C, T₀, h⟩ := abs_log_norm_zeta_le hRH
  refine ⟨C, T₀, fun T hT σ hσ => ?_⟩
  rw [norm_inv, Real.log_inv]
  exact (neg_le_abs _).trans (h T hT σ hσ)

/-- **Exponential form**: under RH, `|1/ζ(σ + iT)| ≤ exp(C log T / log log T)` and
`|ζ(σ + iT)| ≤ exp(C log T / log log T)` for `T ≥ T₀`, `σ ≥ 1/2 + 16 / log log T`. -/
theorem norm_inv_zeta_le_exp (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log T) ≤ σ →
      ‖(riemannZeta (σ + T * I))⁻¹‖ ≤ Real.exp (C * (Real.log T / Real.log (Real.log T))) ∧
      ‖riemannZeta (σ + T * I)‖ ≤ Real.exp (C * (Real.log T / Real.log (Real.log T))) := by
  obtain ⟨C, T₀, h⟩ := abs_log_norm_zeta_le hRH
  refine ⟨C, max T₀ (Real.exp 1 + 1), fun T hT σ hσ => ?_⟩
  have hT' : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp 1 + 1 ≤ T := le_trans (le_max_right _ _) hT
  have hL : 1 < Real.log T := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos _) (by linarith)
  have hlam : 0 < Real.log (Real.log T) := Real.log_pos hL
  have hσ0 : 1 / 2 < σ := by
    have : 0 < 16 / Real.log (Real.log T) := by positivity
    linarith
  have h0 : riemannZeta (σ + T * I) ≠ 0 :=
    zeta_ne_zero_of_half_lt hRH (by simpa using hσ0)
  have hpos : 0 < ‖riemannZeta (σ + T * I)‖ := norm_pos_iff.mpr h0
  have hb := abs_le.mp (h T hT' σ hσ)
  constructor
  · rw [norm_inv, ← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
    exact Real.exp_le_exp.mpr (by linarith [hb.1])
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hb.2

/-- **Both signs of `t`**: under RH, `|log |ζ(σ + it)|| ≤ C log |t| / log log |t|` for `|t| ≥ T₀`,
`σ ≥ 1/2 + 16 / log log |t|` (`ζ(conj s) = conj ζ(s)`). -/
theorem abs_log_norm_zeta_le_abs (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
    ∀ σ : ℝ, 1 / 2 + 16 / Real.log (Real.log |t|) ≤ σ →
      |Real.log ‖riemannZeta (σ + t * I)‖| ≤ C * (Real.log |t| / Real.log (Real.log |t|)) := by
  obtain ⟨C, T₀, h⟩ := abs_log_norm_zeta_le hRH
  refine ⟨C, T₀, fun t ht σ hσ => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht hσ ⊢; exact h t ht σ hσ
  · rw [abs_of_neg h0] at ht hσ ⊢
    have e : ((σ : ℂ) + (t : ℂ) * I) = (starRingEnd ℂ) ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e, riemannZeta_conj, Complex.norm_conj]
    exact h (-t) ht σ hσ

/-- **Fixed `σ > 1/2`**: under RH, `log |ζ(σ + iT)|` and `log |1/ζ(σ + iT)|` are both
`O(log T / log log T)` as `T → ∞`. -/
theorem log_norm_zeta_isBigO (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) :
    (fun T : ℝ => Real.log ‖riemannZeta (σ + T * I)‖) =O[atTop]
      fun T => Real.log T / Real.log (Real.log T) := by
  obtain ⟨C, T₀, h⟩ := abs_log_norm_zeta_le hRH
  have hd : 0 < σ - 1 / 2 := by linarith
  -- eventually `16 / log log T ≤ σ − 1/2`
  have hev : ∀ᶠ T : ℝ in atTop, 16 / Real.log (Real.log T) ≤ σ - 1 / 2 := by
    have h1 : Tendsto (fun T : ℝ => Real.log (Real.log T)) atTop atTop :=
      Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
    filter_upwards [h1.eventually_ge_atTop (16 / (σ - 1 / 2))] with T hT
    have hpos : 0 < 16 / (σ - 1 / 2) := by positivity
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ hd] at hT
    linarith
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp (Real.exp 1)), hev]
    with T hT he hT16
  have hL : Real.exp 1 ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) he
  have hlam : 0 ≤ Real.log (Real.log T) :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hq : 0 ≤ Real.log T / Real.log (Real.log T) :=
    div_nonneg (by linarith [Real.exp_pos 1]) hlam
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hq]
  exact (h T hT σ (by linarith)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)

theorem log_norm_inv_zeta_isBigO (hRH : RiemannHypothesis) {σ : ℝ} (hσ : 1 / 2 < σ) :
    (fun T : ℝ => Real.log ‖(riemannZeta (σ + T * I))⁻¹‖) =O[atTop]
      fun T => Real.log T / Real.log (Real.log T) := by
  refine (log_norm_zeta_isBigO hRH hσ).neg_left.congr_left fun T => ?_
  rw [norm_inv, Real.log_inv]

end LeanClassics.LogZetaInvRH
