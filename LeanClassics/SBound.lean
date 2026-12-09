/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SBound.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.SBoundRH
import Zeta23.RvM.ZetaGrowth

/-!
# Littlewood's bound under RH: `S(T) = O(log T / log log T)`

`S(T) = π⁻¹ arg ζ(1/2 + iT)`, the argument by continuous variation along `2 → 2 + iT → 1/2 + iT`
from `arg ζ(2) = 0` (Titchmarsh §9.3):

  `π S(T) = Im ( i ∫₀ᵀ ζ′/ζ(2 + it) dt − ∫_{1/2}^{2} ζ′/ζ(σ + iT) dσ )`.

(Same definition as `LeanClassics.S1.argVar`.)

**Theorem** (Littlewood 1924; Titchmarsh Thm 14.13). Under RH there are `C, T₀` with
`|S(T)| ≤ C log T / log log T` for every `T ≥ T₀` that is not the ordinate of a zero.

Proof (Selberg's method, Montgomery–Vaughan §13.2 style). With `x = √(log T)`, `ℓ = log x` and
`σ₁ = 1/2 + 8/ℓ`:
* the vertical side is `arg ζ(2 + iT) ∈ (−π/2, π/2)`;
* `∫_{σ₁}^{2}`: the differenced explicit formula integrated in `σ` (`SBoundRH.norm_integral_upper`);
* `∫_{1/2}^{σ₁}`: Hadamard's partial fractions and the arctan bound (`abs_integral_segment_le`);
* both are `≪ (1 + M)(x ℓ + log T / ℓ)` (`abs_integral_le_explicit`), and
  `x ℓ ≪ log T / log log T` since `log² L ≤ 16 √L`.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.SBound

/-- `π S(T)`: the continuous variation of `arg ζ` along `2 → 2 + iT → 1/2 + iT`. -/
def argVar (T : ℝ) : ℝ :=
  (I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + t * I))
    - ∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (σ + T * I)).im

/-- `S(T) = π⁻¹ arg ζ(1/2 + iT)`. -/
def S (T : ℝ) : ℝ := argVar T / Real.pi

/-! ### The vertical side -/

lemma re_zeta_pos {s : ℂ} (hs : 2 ≤ s.re) : 0 < (riemannZeta s).re := by
  have h := Zeta23.RvM.norm_riemannZeta_sub_one_le hs
  have hpi : Real.pi ^ 2 / 6 - 1 < 1 := by
    have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
  have h2 := Complex.abs_re_le_norm (riemannZeta s - 1)
  rw [Complex.sub_re, Complex.one_re] at h2
  have := neg_abs_le ((riemannZeta s).re - 1)
  linarith

lemma continuous_logDeriv_two : Continuous fun t : ℝ => logDeriv riemannZeta (2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have h1 : (2 : ℂ) + t * I ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have hz : riemannZeta (2 + t * I) ≠ 0 := by
    intro h; have := re_zeta_pos (s := 2 + t * I) (by simp); rw [h] at this; simp at this
  exact (continuousAt_logDeriv_zeta h1 hz).comp (f := fun t : ℝ => (2 : ℂ) + t * I)
    (by fun_prop : Continuous fun t : ℝ => (2 : ℂ) + t * I).continuousAt

/-- `i ∫₀ᵀ ζ′/ζ(2 + it) dt = log ζ(2 + iT) − log ζ(2)` (principal branch, `Re ζ > 0` there). -/
lemma integral_vertical (T : ℝ) :
    I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + t * I))
      = Complex.log (riemannZeta (2 + T * I)) - Complex.log (riemannZeta 2) := by
  have hd : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun t : ℝ => Complex.log (riemannZeta (2 + t * I)))
      (I * logDeriv riemannZeta (2 + t * I)) t := by
    intro t _
    have h1 : (2 : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have hpos := re_zeta_pos (s := 2 + t * I) (by simp)
    have hζ := (differentiableAt_riemannZeta h1).hasDerivAt
    have hl := hζ.clog (Or.inl hpos)
    have hline : HasDerivAt (fun w : ℂ => (2 : ℂ) + w * I) I (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).const_add 2
    have := (hl.comp (t : ℂ) hline).comp_ofReal
    rw [logDeriv_apply]
    exact this.congr_deriv (mul_comm _ _)
  rw [← intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul continuous_logDeriv_two).intervalIntegrable _ _)]
  simp

lemma abs_vertical_le (T : ℝ) :
    |(I * (∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + t * I))).im| ≤ Real.pi / 2 := by
  rw [integral_vertical, Complex.sub_im, Complex.log_im, Complex.log_im]
  have h2 : (riemannZeta 2).arg = 0 := by
    rw [riemannZeta_two]
    exact_mod_cast Complex.arg_ofReal_of_nonneg (by positivity)
  rw [h2, sub_zero]
  exact (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (re_zeta_pos (by simp)))).le

/-! ### The horizontal side -/

/-- The arithmetic of the final assembly. -/
lemma assembly_arith {ℓ x M G Z P I1 I2 : ℝ} (hℓ : 8 ≤ ℓ) (hx : 1 ≤ x) (hM0 : 0 ≤ M)
    (hG0 : 0 ≤ G)
    (hZ : Z ≤ 2 * M + (3 * (ℓ + 1 + x) + 4 * x * ℓ ^ 2) / 4 + 4 + G) (hP : P ≤ Z + 1 + G)
    (h1 : ℓ * I1 ≤ 8 * (Z + 2 + 2 * G) + 32 * P)
    (h2 : ℓ * I2 ≤ 3 / 2 * (3 * (ℓ + 1 + x) + 4 * x * ℓ ^ 2 + ℓ * (3 / 2) + ℓ * M)
      + (3 + 3 * M + Z + P / 4)) :
    ℓ * (I1 + I2) ≤ (13 * M + 124) * (x * ℓ ^ 2 + G) := by
  have hl2 : 64 ≤ ℓ ^ 2 := by nlinarith
  have hq1 : 64 ≤ x * ℓ ^ 2 := by nlinarith
  have hq2 : 8 * ℓ ≤ x * ℓ ^ 2 := by nlinarith
  have hq3 : 64 * x ≤ x * ℓ ^ 2 := by nlinarith
  have hMq : 64 * M ≤ M * (x * ℓ ^ 2) := by nlinarith
  have hMl : 8 * (ℓ * M) ≤ M * (x * ℓ ^ 2) := by nlinarith
  have hMG : 0 ≤ M * G := mul_nonneg hM0 hG0
  rw [mul_add]
  linarith

/-- **Explicit form**: under RH, for `x > 1` with `ℓ = log x ≥ 8`, `T ≥ 2` and `ζ(1/2 + iT) ≠ 0`,
`|∫_{1/2}^{2} Im ζ′/ζ(σ+iT) dσ| ≤ (13M + 124)(x ℓ + (log(T+3) + 5)/ℓ)`, where `M` bounds `|ζ′/ζ|` on
`Re s ≥ 2`. -/
theorem abs_integral_le_explicit (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) (h0 : riemannZeta (pt T (1 / 2)) ≠ 0) :
    |∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im|
      ≤ (13 * M + 124) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) := by
  have hℓ0 : 0 < Real.log x := by linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
  have hT0 : T ≠ 0 := by linarith
  have hTa : 2 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT
  have hδ0 : 0 < 8 / Real.log x := by positivity
  have hδ1 : 8 / Real.log x ≤ 1 := (div_le_one hℓ0).mpr hℓ
  set σ₁ := 1 / 2 + 8 / Real.log x with hσ₁
  have hle1 : (1 : ℝ) / 2 ≤ σ₁ := by linarith
  have hle2 : σ₁ ≤ 2 := by linarith
  -- integrability and the split at σ₁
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
  have hci : ContinuousOn (fun σ : ℝ => (logDeriv riemannZeta (pt T σ)).im) (Icc (1 / 2 : ℝ) 2) :=
    Complex.continuous_im.comp_continuousOn hc
  have i1 : IntervalIntegrable (fun σ : ℝ => (logDeriv riemannZeta (pt T σ)).im) volume (1 / 2) σ₁ :=
    (hci.mono (by rw [Set.uIcc_of_le hle1]; exact Icc_subset_Icc le_rfl hle2)).intervalIntegrable
  have i2 : IntervalIntegrable (fun σ : ℝ => (logDeriv riemannZeta (pt T σ)).im) volume σ₁ 2 :=
    (hci.mono (by rw [Set.uIcc_of_le hle2]; exact Icc_subset_Icc hle1 le_rfl)).intervalIntegrable
  have i2c : IntervalIntegrable (fun σ : ℝ => logDeriv riemannZeta (pt T σ)) volume σ₁ 2 :=
    (hc.mono (by rw [Set.uIcc_of_le hle2]; exact Icc_subset_Icc hle1 le_rfl)).intervalIntegrable
  have hsplit : ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im
      = (∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta (pt T σ)).im)
        + (∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)).im := by
    rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2]
    congr 1
    exact Complex.imCLM.intervalIntegral_comp_comm i2c
  -- the three estimates
  have hI1 := abs_integral_segment_le hRH hT hδ0 hδ1 h0
  have hI2 := norm_integral_upper hRH hM hx hℓ hT
  rw [← hσ₁] at hI1 hI2
  set s₁ := pt T σ₁ with hs₁
  have hs1 : 1 / 2 < s₁.re := by simp [hs₁]; linarith
  have hs1re : s₁.re = σ₁ := by simp [hs₁]
  have hab := absorb hRH hs1 (pt_ne_one hT0 σ₁) hx
    (by rw [hs1re, hσ₁, add_sub_cancel_left, div_mul_cancel₀ _ hℓ0.ne'])
  have hP := P_le s₁
  have hP0 : 0 ≤ Pv s₁ := P_nonneg hRH hs1 (pt_ne_one hT0 σ₁)
  set G := Real.log (T + 3) + 5 with hG
  have hG0 : 0 ≤ G := by have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); linarith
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
  have hℓI1 : ℓ * |∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta (pt T σ)).im|
      ≤ 8 * (Z + 2 + 2 * G) + 32 * Pv s₁ := by
    have h := mul_le_mul_of_nonneg_left hI1 hℓ0.le
    have e : ℓ * (8 / ℓ * (Z + 2 + 2 * G) + Real.pi * (8 / ℓ) * Pv s₁)
        = 8 * (Z + 2 + 2 * G) + 8 * Real.pi * Pv s₁ := by field_simp
    rw [e] at h
    have : 8 * Real.pi * Pv s₁ ≤ 32 * Pv s₁ := by
      have := Real.pi_le_four
      nlinarith
    linarith
  have key := assembly_arith hℓ hx.le hM0 hG0 hZb hPb hℓI1 hI2
  rw [hsplit]
  have hfin : (13 * M + 124) * (x * ℓ + G / ℓ) = (13 * M + 124) * (x * ℓ ^ 2 + G) / ℓ := by
    field_simp
  rw [hfin, le_div_iff₀ hℓ0]
  refine le_trans ?_ key
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add le_rfl
    (Complex.abs_im_le_norm _))) hℓ0.le

lemma log_sq_le_sqrt {L : ℝ} (hL : 1 ≤ L) : Real.log L ^ 2 ≤ 16 * Real.sqrt L := by
  have hL0 : 0 ≤ L := by linarith
  have h := Real.log_le_rpow_div hL0 (show (0 : ℝ) < 1 / 4 by norm_num)
  have h4 : L ^ (1 / 4 : ℝ) / (1 / 4) = 4 * L ^ (1 / 4 : ℝ) := by ring
  rw [h4] at h
  have hsq : (L ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0, Real.sqrt_eq_rpow]; norm_num
  calc Real.log L ^ 2 ≤ (4 * L ^ (1 / 4 : ℝ)) ^ 2 := by gcongr; exact Real.log_nonneg hL
    _ = 16 * Real.sqrt L := by rw [mul_pow, hsq]; norm_num

lemma intervalIntegrable_horizontal (hRH : RiemannHypothesis) {T : ℝ} (hT : T ≠ 0)
    (h0 : riemannZeta (pt T (1 / 2)) ≠ 0) :
    IntervalIntegrable (fun σ : ℝ => logDeriv riemannZeta (σ + T * I)) volume (1 / 2) 2 := by
  have hζ : ∀ σ ∈ Icc (1 / 2 : ℝ) 2, riemannZeta (pt T σ + 0) ≠ 0 := by
    intro σ hσ
    rw [add_zero]
    rcases eq_or_lt_of_le hσ.1 with h | h
    · rw [← h]; exact h0
    · exact zeta_ne_zero_of_half_lt hRH (by simpa using h)
  have := continuousOn_logDeriv_line (T := T) (S := Icc (1 / 2 : ℝ) 2) (c := 0) hζ
    (fun σ _ => by rw [add_zero]; exact pt_ne_one hT σ)
  simp only [add_zero] at this
  exact (this.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable

/-- **Littlewood's bound for the horizontal side** under RH. -/
theorem abs_integral_horizontal_le (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T : ℝ,
    T₀ ≤ T → riemannZeta (1 / 2 + T * I) ≠ 0 →
    |∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im|
      ≤ C * (Real.log T / Real.log (Real.log T)) := by
  obtain ⟨M, hM0, hM⟩ := exists_logDeriv_bound_two
  refine ⟨12 * (13 * M + 124), Real.exp (Real.exp 16), by positivity, fun T hT h0 => ?_⟩
  have he16 : 17 ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hT2 : Real.exp 16 + 1 ≤ T := le_trans (Real.add_one_le_exp _) hT
  have hTpos : 0 < T := by linarith
  set L := Real.log T with hLdef
  have hL : Real.exp 16 ≤ L := by
    rw [hLdef, ← Real.log_exp (Real.exp 16)]
    exact Real.log_le_log (Real.exp_pos _) hT
  have hL1 : 1 ≤ L := by linarith
  set lam := Real.log L with hlam
  have hlam16 : 16 ≤ lam := by
    rw [hlam, ← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hlam0 : 0 < lam := by linarith
  set x := Real.sqrt L with hxdef
  have hx1 : 1 < x := by
    rw [hxdef, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hℓ : Real.log x = lam / 2 := by rw [hxdef, Real.log_sqrt (by linarith)]
  have hℓ8 : 8 ≤ Real.log x := by rw [hℓ]; linarith
  have h0' : riemannZeta (pt T (1 / 2)) ≠ 0 := by
    have e : pt T (1 / 2) = 1 / 2 + T * I := by simp [pt]
    rw [e]; exact h0
  have hE := abs_integral_le_explicit hRH hM hx1 hℓ8 (by linarith) h0'
  -- `x ℓ ≤ 8 L / λ`
  have hxx : x * x = L := Real.mul_self_sqrt (by linarith)
  have hsq := log_sq_le_sqrt hL1
  rw [← hlam, ← hxdef] at hsq
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hA : x * Real.log x ≤ 8 * (L / lam) := by
    rw [hℓ, show 8 * (L / lam) = 8 * L / lam by ring, le_div_iff₀ hlam0]
    nlinarith [mul_le_mul_of_nonneg_left hsq hx0]
  -- `(log(T+3) + 5)/ℓ ≤ 4 L / λ`
  have hG : Real.log (T + 3) + 5 ≤ 2 * L := by
    have h1 : Real.log (T + 3) ≤ Real.log 2 + L := by
      rw [hLdef, ← Real.log_mul (by norm_num) hTpos.ne']
      exact Real.log_le_log (by linarith) (by linarith)
    have := Real.log_two_lt_d9
    linarith
  have hB : (Real.log (T + 3) + 5) / Real.log x ≤ 4 * (L / lam) := by
    rw [hℓ, div_le_iff₀ (by linarith), show 4 * (L / lam) * (lam / 2) = 2 * L by field_simp; ring]
    exact hG
  have hc0 : 0 ≤ 13 * M + 124 := by positivity
  calc _ ≤ (13 * M + 124) * (x * Real.log x + (Real.log (T + 3) + 5) / Real.log x) := hE
    _ ≤ (13 * M + 124) * (8 * (L / lam) + 4 * (L / lam)) := by gcongr
    _ = 12 * (13 * M + 124) * (L / lam) := by ring

/-- **Littlewood (1924), Selberg's proof: under RH, `S(T) = O(log T / log log T)`.** There are `C` and
`T₀` such that `|S(T)| ≤ C log T / log log T` for every `T ≥ T₀` that is not the ordinate of a
zero of `ζ`. -/
theorem S_bound (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    riemannZeta (1 / 2 + T * I) ≠ 0 → |S T| ≤ C * (Real.log T / Real.log (Real.log T)) := by
  obtain ⟨C, T₀, hC0, h⟩ := abs_integral_horizontal_le hRH
  refine ⟨1 + C, max T₀ (Real.exp (Real.exp 1)), fun T hT h0 => ?_⟩
  have hT₀ : T₀ ≤ T := le_of_max_le_left hT
  have hTe : Real.exp (Real.exp 1) ≤ T := le_of_max_le_right hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hT0 : T ≠ 0 := hTpos.ne'
  have hL : Real.exp 1 ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) hTe
  have hL0 : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlam : 1 ≤ Real.log (Real.log T) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos _) hL
  have hq : 1 ≤ Real.log T / Real.log (Real.log T) := by
    rw [le_div_iff₀ (by linarith), one_mul]
    have := Real.log_le_sub_one_of_pos hL0
    linarith
  have h0' : riemannZeta (pt T (1 / 2)) ≠ 0 := by
    have e : pt T (1 / 2) = 1 / 2 + T * I := by simp [pt]
    rw [e]; exact h0
  have hint := intervalIntegrable_horizontal hRH hT0 h0'
  have hH := h T hT₀ h0
  have hV := abs_vertical_le T
  have him : (∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (σ + T * I)).im
      = ∫ σ in (1 / 2 : ℝ)..2, (logDeriv riemannZeta (σ + T * I)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hint).symm
  have harg : |argVar T| ≤ Real.pi / 2 + C * (Real.log T / Real.log (Real.log T)) := by
    unfold argVar
    rw [Complex.sub_im, him]
    exact (abs_sub _ _).trans (add_le_add hV hH)
  unfold S
  rw [abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
  have hpi := Real.pi_gt_three
  set q := Real.log T / Real.log (Real.log T)
  have h1 : Real.pi / 2 ≤ q * Real.pi := by nlinarith
  have h2 : C * q ≤ C * q * Real.pi := by
    have : 0 ≤ C * q := mul_nonneg hC0 (by linarith)
    nlinarith
  linarith

/-- **Mathlib-only statement.** With `π S(T) = Im(i ∫₀ᵀ ζ′/ζ(2 + it) dt − ∫_{1/2}^{2} ζ′/ζ(σ + iT) dσ)`
(`ζ′/ζ` written `deriv riemannZeta / riemannZeta`), RH implies `|S(T)| ≤ C log T / log log T` for all
`T ≥ T₀` with `ζ(1/2 + iT) ≠ 0`. -/
theorem riemannHypothesis_S_bound (hRH : RiemannHypothesis) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    riemannZeta (1 / 2 + T * I) ≠ 0 →
    |(I * (∫ t in (0 : ℝ)..T, deriv riemannZeta (2 + t * I) / riemannZeta (2 + t * I))
      - ∫ σ in (1 / 2 : ℝ)..2, deriv riemannZeta (σ + T * I) / riemannZeta (σ + T * I)).im
        / Real.pi| ≤ C * (Real.log T / Real.log (Real.log T)) :=
  S_bound hRH

/-- The same as a big-O statement along `T → ∞` off the zero ordinates. -/
theorem S_isBigO (hRH : RiemannHypothesis) :
    S =O[atTop ⊓ 𝓟 {T : ℝ | riemannZeta (1 / 2 + T * I) ≠ 0}]
      fun T => Real.log T / Real.log (Real.log T) := by
  obtain ⟨C, T₀, h⟩ := S_bound hRH
  refine Asymptotics.IsBigO.of_bound C ?_
  have h1 : ∀ᶠ T : ℝ in atTop ⊓ 𝓟 {T : ℝ | riemannZeta (1 / 2 + T * I) ≠ 0}, T₀ ≤ T :=
    (eventually_ge_atTop T₀).filter_mono inf_le_left
  have h2 : ∀ᶠ T : ℝ in atTop ⊓ 𝓟 {T : ℝ | riemannZeta (1 / 2 + T * I) ≠ 0},
      riemannZeta (1 / 2 + T * I) ≠ 0 :=
    (Filter.eventually_principal.mpr fun T hT => hT).filter_mono inf_le_right
  have h3 : ∀ᶠ T : ℝ in atTop ⊓ 𝓟 {T : ℝ | riemannZeta (1 / 2 + T * I) ≠ 0}, Real.exp (Real.exp 1) ≤ T :=
    (eventually_ge_atTop _).filter_mono inf_le_left
  filter_upwards [h1, h2, h3] with T hT hz he
  have hL : Real.exp 1 ≤ Real.log T := by
    rw [← Real.log_exp (Real.exp 1)]; exact Real.log_le_log (Real.exp_pos _) he
  have hlam : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (by linarith [Real.exp_pos 1]) hlam)]
  exact h T hT hz
