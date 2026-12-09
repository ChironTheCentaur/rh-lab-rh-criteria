/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LogZetaRH.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.SBound

/-!
# Littlewood's bound under RH: `log |ζ(1/2 + it)| ≤ C log t / log log t`

**Theorem** (Littlewood 1924; Titchmarsh Thm 14.14 (A)). Under RH there are `C, T₀` with
`log |ζ(1/2 + iT)| ≤ C log T / log log T` for every `T ≥ T₀`; equivalently
`|ζ(1/2 + iT)| ≤ exp(C log T / log log T)`, which is `O(T^ε)` for every `ε > 0` (Lindelöf).

Proof: the real-part twin of `LeanClassics.SBound` (Selberg's method). With `x = √(log T)`,
`ℓ = log x` and `σ₁ = 1/2 + 8/ℓ`, when `ζ(1/2 + iT) ≠ 0`,
  `log |ζ(1/2 + iT)| = log |ζ(2 + iT)| − ∫_{1/2}^{σ₁} Re ζ′/ζ − ∫_{σ₁}^{2} Re ζ′/ζ`.
* `log |ζ(2 + iT)| ≤ 1`;
* on `(1/2, σ₁]`, Hadamard and RH give `Re ζ′/ζ(s) ≥ −(Re 1/s + Re 1/(s−1) + Re Γℝ′/Γℝ(s))`
  (the zero sum `∑ m_ρ Re 1/(s − ρ)` is `≥ 0`), so the first integral is `≥ −(8/ℓ)(log(T+3) + 6)`:
  only one side is needed, which is why the bound is one-sided;
* `|∫_{σ₁}^{2} ζ′/ζ| ≤ …/ℓ` is `SBound.norm_integral_upper` with the absorbed bounds on
  `|ζ′/ζ(s₁)|` and `P(s₁)`, exactly as in `SBound.abs_integral_le_explicit`.
If `ζ(1/2 + iT) = 0` then `Real.log 0 = 0` and the bound is trivial.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.LogZetaRH

open LeanClassics.SBound LeanClassics.ZeroSum

/-- `d/dσ log |ζ(σ + iT)| = Re ζ′/ζ(σ + iT)` where `ζ(σ + iT) ≠ 0`, `T ≠ 0`. -/
lemma hasDerivAt_log_norm {T σ : ℝ} (hT : T ≠ 0) (hζ : riemannZeta (pt T σ) ≠ 0) :
    HasDerivAt (fun σ : ℝ => Real.log ‖riemannZeta (pt T σ)‖)
      (logDeriv riemannZeta (pt T σ)).re σ := by
  set p : ℝ → ℂ := fun x => riemannZeta (pt T x) with hp
  have hpx : p σ ≠ 0 := hζ
  have hpd : HasDerivAt p (deriv riemannZeta (pt T σ)) σ := by
    have h := ((differentiableAt_riemannZeta (pt_ne_one hT σ)).hasDerivAt.comp (σ : ℂ)
      ((hasDerivAt_id (σ : ℂ)).add_const (T * I)))
    simp only [mul_one] at h
    exact h.comp_ofReal
  have hre : (2 * inner ℝ (p σ) (deriv riemannZeta (pt T σ))) / ‖p σ‖ ^ 2 / 2 =
      (logDeriv riemannZeta (pt T σ)).re := by
    set z : ℂ := pt T σ
    rw [logDeriv_apply]
    have hd : deriv riemannZeta z = p σ * (deriv riemannZeta z / riemannZeta z) := by
      have : p σ = riemannZeta z := rfl
      rw [this, mul_div_cancel₀ _ (this ▸ hpx)]
    conv_lhs => rw [hd, Complex.inner]
    have e : (p σ * (deriv riemannZeta z / riemannZeta z) * (starRingEnd ℂ) (p σ)).re
        = ‖p σ‖ ^ 2 * (deriv riemannZeta z / riemannZeta z).re := by
      rw [mul_comm (p σ) (deriv riemannZeta z / riemannZeta z), mul_assoc, Complex.mul_conj,
        Complex.re_mul_ofReal, mul_comm, Complex.sq_norm]
    rw [e]
    have hn : 0 < ‖p σ‖ ^ 2 := by have := norm_pos_iff.mpr hpx; positivity
    generalize (deriv riemannZeta z / riemannZeta z).re = r
    field_simp
  have hsq := hpd.norm_sq
  have hl := (hsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hpx))).div_const 2
  rw [hre] at hl
  refine hl.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [hp, Real.log_pow]; push_cast; ring

/-- **One-sided bound** (Hadamard + RH): for `1/2 < σ ≤ 4` and `T ≥ 2`,
`−Re ζ′/ζ(σ + iT) ≤ log(T + 3) + 6`. -/
lemma neg_re_logDeriv_le (hRH : RiemannHypothesis) {T σ : ℝ} (hT : 2 ≤ T) (hσ : 1 / 2 < σ)
    (hσ4 : σ ≤ 4) : -(logDeriv riemannZeta (pt T σ)).re ≤ Real.log (T + 3) + 6 := by
  have hT0 : T ≠ 0 := by linarith
  have hTa : 2 ≤ |(pt T σ).im| := by simp; rw [abs_of_pos (by linarith)]; exact hT
  have hs : 1 / 2 < (pt T σ).re := by simpa using hσ
  have hP := P_nonneg hRH hs (pt_ne_one hT0 σ)
  simp only [Complex.add_re] at hP
  have n1 := norm_one_div_le (w := pt T σ) hTa
  have n2 := norm_one_div_le (w := pt T σ - 1) (by simpa using hTa)
  have hΓ := norm_logDeriv_Gammaℝ_le (s := pt T σ) (by simp; linarith) (by simpa using hσ4) hTa
  have him : |(pt T σ).im| = T := by
    have e : (pt T σ).im = T := by simp
    rw [e]; exact abs_of_pos (by linarith)
  rw [him] at hΓ
  have r1 := Complex.re_le_norm (1 / pt T σ)
  have r2 := Complex.re_le_norm (1 / (pt T σ - 1))
  have r3 := Complex.re_le_norm (logDeriv Gammaℝ (pt T σ))
  linarith

lemma log_norm_two_le (T : ℝ) : Real.log ‖riemannZeta (pt T 2)‖ ≤ 1 := by
  have h := Zeta23.RvM.norm_riemannZeta_sub_one_le (s := pt T 2) (by simp)
  have h1 : ‖riemannZeta (pt T 2)‖ ≤ Real.pi ^ 2 / 6 := by
    have := norm_le_norm_add_norm_sub' (riemannZeta (pt T 2)) 1
    rw [norm_one] at this
    linarith
  have hpi : Real.pi ^ 2 / 6 ≤ Real.exp 1 := by
    have := Real.pi_lt_d2
    have := Real.exp_one_gt_d9
    nlinarith [Real.pi_pos]
  rcases eq_or_ne (riemannZeta (pt T 2)) 0 with h0 | h0
  · rw [h0, norm_zero, Real.log_zero]; norm_num
  · rw [← Real.log_exp 1]
    exact Real.log_le_log (norm_pos_iff.mpr h0) (h1.trans hpi)

/-- **Explicit form**: under RH, for `x > 1` with `ℓ = log x ≥ 8`, `T ≥ 2` and `ζ(1/2 + iT) ≠ 0`,
`log |ζ(1/2 + iT)| ≤ 1 + (13M + 124)(x ℓ + (log(T+3) + 5)/ℓ)`, where `M` bounds `|ζ′/ζ|` on
`Re s ≥ 2`. -/
theorem log_norm_le_explicit (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) (h0 : riemannZeta (pt T (1 / 2)) ≠ 0) :
    Real.log ‖riemannZeta (pt T (1 / 2))‖
      ≤ 1 + (13 * M + 124) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) := by
  have hℓ0 : 0 < Real.log x := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
  have hT0 : T ≠ 0 := by linarith
  have hTa : 2 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT
  have hδ0 : 0 < 8 / Real.log x := by positivity
  have hδ1 : 8 / Real.log x ≤ 1 := (div_le_one hℓ0).mpr hℓ
  set σ₁ := 1 / 2 + 8 / Real.log x with hσ₁
  have hle1 : (1 : ℝ) / 2 ≤ σ₁ := by linarith
  have hle2 : σ₁ ≤ 2 := by linarith
  have hζ : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, riemannZeta (pt T σ) ≠ 0 := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with h | h
    · rw [← h]; exact h0
    · exact zeta_ne_zero_of_half_lt hRH (by simpa using h)
  have hc : ContinuousOn (fun σ : ℝ => logDeriv riemannZeta (pt T σ)) (Icc (1 / 2 : ℝ) 2) := by
    have := continuousOn_logDeriv_line (T := T) (S := Icc (1 / 2 : ℝ) 2) (c := 0)
      (fun σ hσ => by rw [add_zero]; exact hζ σ hσ)
      (fun σ _ => by rw [add_zero]; exact pt_ne_one hT0 σ)
    simpa using this
  have hcr : ContinuousOn (fun σ : ℝ => (logDeriv riemannZeta (pt T σ)).re) (Icc (1 / 2 : ℝ) 2) :=
    Complex.continuous_re.comp_continuousOn hc
  have i1 : IntervalIntegrable (fun σ : ℝ => (logDeriv riemannZeta (pt T σ)).re) volume (1 / 2) σ₁ :=
    (hcr.mono (by rw [Set.uIcc_of_le hle1]; exact Icc_subset_Icc le_rfl hle2)).intervalIntegrable
  have i2 : IntervalIntegrable (fun σ : ℝ => (logDeriv riemannZeta (pt T σ)).re) volume σ₁ 2 :=
    (hcr.mono (by rw [Set.uIcc_of_le hle2]; exact Icc_subset_Icc hle1 le_rfl)).intervalIntegrable
  have i2c : IntervalIntegrable (fun σ : ℝ => logDeriv riemannZeta (pt T σ)) volume σ₁ 2 :=
    (hc.mono (by rw [Set.uIcc_of_le hle2]; exact Icc_subset_Icc hle1 le_rfl)).intervalIntegrable
  -- the fundamental theorem of calculus on `[1/2, 2]`
  have hftc : Real.log ‖riemannZeta (pt T 2)‖ - Real.log ‖riemannZeta (pt T (1 / 2))‖
      = ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (pt T σ)).re := by
    have hd : ∀ σ ∈ uIcc (1 / 2 : ℝ) 2, HasDerivAt (fun σ : ℝ => Real.log ‖riemannZeta (pt T σ)‖)
        (logDeriv riemannZeta (pt T σ)).re σ := fun σ hσ => by
      rw [Set.uIcc_of_le (by norm_num)] at hσ
      exact hasDerivAt_log_norm hT0 (hζ σ hσ)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((hcr.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable)).symm
  have hsplit : ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (pt T σ)).re
      = (∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta (pt T σ)).re)
        + (∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)).re := by
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    congr 1
    exact Complex.reCLM.intervalIntegral_comp_comm i2c
  -- the segment `[1/2, σ₁]`: the one-sided bound
  set G := Real.log (T + 3) + 5 with hG
  have hG0 : 0 ≤ G := by have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); linarith
  have hI1 : -(∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta (pt T σ)).re)
      ≤ 8 / Real.log x * (G + 1) := by
    have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hle1 intervalIntegrable_const i1
      (f := fun _ => -(G + 1)) (fun σ hσ => by
        have := neg_re_logDeriv_le hRH hT hσ.1 (by linarith [hσ.2])
        simp only [hG]; linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul, hσ₁] at hmono
    linarith
  -- the upper range `[σ₁, 2]`
  have hI2 := norm_integral_upper hRH hM hx hℓ hT
  rw [← hσ₁] at hI2
  set s₁ := pt T σ₁ with hs₁
  have hs1 : 1 / 2 < s₁.re := by simp [hs₁]; linarith
  have hs1re : s₁.re = σ₁ := by simp [hs₁]
  have hab := absorb hRH hs1 (pt_ne_one hT0 σ₁) hx
    (by rw [hs1re, hσ₁, add_sub_cancel_left, div_mul_cancel₀ _ hℓ0.ne'])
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
  have hℓI1 : ℓ * (8 / ℓ * (G + 1)) ≤ 8 * (Z + 2 + 2 * G) + 32 * Pv s₁ := by
    rw [show ℓ * (8 / ℓ * (G + 1)) = 8 * (G + 1) by field_simp]
    nlinarith
  have key := assembly_arith hℓ hx.le hM0 hG0 hZb hPb hℓI1 hI2
  have hfin : (13 * M + 124) * (x * ℓ + G / ℓ) = (13 * M + 124) * (x * ℓ ^ 2 + G) / ℓ := by
    field_simp
  have hsum : 8 / ℓ * (G + 1) + ‖∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)‖
      ≤ (13 * M + 124) * (x * ℓ + G / ℓ) := by
    rw [hfin, le_div_iff₀ hℓ0, mul_comm]
    exact key
  have hre := Complex.re_le_norm (-(∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)))
  rw [Complex.neg_re, norm_neg] at hre
  have h2 := log_norm_two_le T
  have e := hftc
  rw [hsplit] at e
  linarith

/-- **Littlewood (1924), under RH: `log |ζ(1/2 + iT)| ≤ C log T / log log T`** for all `T ≥ T₀`
(at an ordinate of a zero the left side is `Real.log 0 = 0`). -/
theorem log_norm_zeta_half_le (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    Real.log ‖riemannZeta (1 / 2 + T * I)‖ ≤ C * (Real.log T / Real.log (Real.log T)) := by
  obtain ⟨M, hM0, hM⟩ := exists_logDeriv_bound_two
  refine ⟨1 + 12 * (13 * M + 124), Real.exp (Real.exp 16), fun T hT => ?_⟩
  have hT2 : Real.exp 16 + 1 ≤ T := le_trans (Real.add_one_le_exp _) hT
  have hTpos : 0 < T := by linarith [Real.exp_pos 16]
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
  have hc0 : 0 ≤ 13 * M + 124 := by positivity
  rcases eq_or_ne (riemannZeta (1 / 2 + T * I)) 0 with hz | h0
  · rw [hz, norm_zero, Real.log_zero]
    have : 0 ≤ 1 + 12 * (13 * M + 124) := by positivity
    have : 0 ≤ L / lam := by linarith
    positivity
  set x := Real.sqrt L with hxdef
  have hx1 : 1 < x := by
    rw [hxdef, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.add_one_le_exp (16 : ℝ)])
  have hℓ : Real.log x = lam / 2 := by rw [hxdef, Real.log_sqrt (by linarith)]
  have hℓ8 : 8 ≤ Real.log x := by rw [hℓ]; linarith
  have h0' : riemannZeta (pt T (1 / 2)) ≠ 0 := by
    have e : pt T (1 / 2) = 1 / 2 + T * I := by simp [pt]
    rw [e]; exact h0
  have hE := log_norm_le_explicit hRH hM hx1 hℓ8 (by linarith [Real.add_one_le_exp (16 : ℝ)]) h0'
  have hxx : x * x = L := Real.mul_self_sqrt (by linarith)
  have hsq := log_sq_le_sqrt hL1
  rw [← hlam, ← hxdef] at hsq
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
  have e : pt T (1 / 2) = 1 / 2 + T * I := by simp [pt]
  rw [e] at hE
  calc _ ≤ 1 + (13 * M + 124) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) := hE
    _ ≤ 1 + (13 * M + 124) * (8 * (L / lam) + 4 * (L / lam)) := by gcongr
    _ ≤ (L / lam) + 12 * (13 * M + 124) * (L / lam) := by linarith
    _ = (1 + 12 * (13 * M + 124)) * (L / lam) := by ring

/-- **Lindelöf-strength form**: under RH, `|ζ(1/2 + iT)| ≤ exp(C log T / log log T)` for `T ≥ T₀`. -/
theorem norm_zeta_half_le_exp (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ‖riemannZeta (1 / 2 + T * I)‖ ≤ Real.exp (C * (Real.log T / Real.log (Real.log T))) := by
  obtain ⟨C, T₀, h⟩ := log_norm_zeta_half_le hRH
  refine ⟨C, T₀, fun T hT => ?_⟩
  rcases eq_or_ne (riemannZeta (1 / 2 + T * I)) 0 with hz | h0
  · rw [hz, norm_zero]; exact (Real.exp_pos _).le
  · rw [← Real.exp_log (norm_pos_iff.mpr h0)]
    exact Real.exp_le_exp.mpr (h T hT)

/-- **Both signs of `T`**: under RH, `log |ζ(1/2 + it)| ≤ C log |t| / log log |t|` for `|t| ≥ T₀`
(`ζ(conj s) = conj ζ(s)`). -/
theorem log_norm_zeta_half_le_abs (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
    Real.log ‖riemannZeta (1 / 2 + t * I)‖ ≤ C * (Real.log |t| / Real.log (Real.log |t|)) := by
  obtain ⟨C, T₀, h⟩ := log_norm_zeta_half_le hRH
  refine ⟨C, T₀, fun t ht => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact h t ht
  · rw [abs_of_neg h0] at ht ⊢
    have e : (1 / 2 + (t : ℂ) * I) = (starRingEnd ℂ) (1 / 2 + ((-t : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e, riemannZeta_conj, Complex.norm_conj]
    exact h (-t) ht

/-- The same as a big-O statement for the positive part along `T → ∞`. -/
theorem posLog_norm_zeta_half_isBigO (hRH : RiemannHypothesis) :
    (fun T : ℝ => Real.posLog ‖riemannZeta (1 / 2 + T * I)‖) =O[atTop]
      fun T => Real.log T / Real.log (Real.log T) := by
  obtain ⟨C, T₀, h⟩ := log_norm_zeta_half_le hRH
  refine Asymptotics.IsBigO.of_bound (max C 0) ?_
  filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp (Real.exp 1))] with T hT he
  have hL : Real.exp 1 ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) he
  have hlam : 0 ≤ Real.log (Real.log T) :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hq : 0 ≤ Real.log T / Real.log (Real.log T) :=
    div_nonneg (by linarith [Real.exp_pos 1]) hlam
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.posLog_nonneg), abs_of_nonneg hq]
  rw [Real.posLog, max_le_iff]
  exact ⟨by positivity, (h T hT).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hq)⟩

end LeanClassics.LogZetaRH
