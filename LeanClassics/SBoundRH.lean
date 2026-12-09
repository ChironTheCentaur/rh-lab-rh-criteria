/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SBoundRH.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.SBoundExplicit
import LeanClassics.LiCriterion
import LeanClassics.LittlewoodOne
import Zeta23.XiPrime.ZeroCount.Y

/-!
# Selberg's bound under RH: the zero sums near the critical line

Under RH every strip zero is `ρ = 1/2 + iγ`, so at `s = σ + iT` with `σ > 1/2`
  `P(s) := ∑_ρ m_ρ Re 1/(s − ρ) = (σ − 1/2) ∑_ρ m_ρ / |s − ρ|²`,
and by Hadamard `P(s) = Re(ζ′/ζ(s) + 1/s + 1/(s − 1) + Γℝ′/Γℝ(s))`.
-/

open Complex Set MeasureTheory Filter Topology
open scoped Interval

noncomputable section

namespace LeanClassics.SBound

open LeanClassics.ZeroSum

lemma re_eq_half (hRH : RiemannHypothesis) (ρ : StripZero) : ρ.1.re = 1 / 2 := by
  apply hRH ρ.1 ρ.2.1
  · rintro ⟨n, hn⟩
    have := ρ.2.2.1
    rw [hn] at this
    simp at this
    linarith
  · intro h
    have := ρ.2.2.2
    rw [h] at this
    simp at this

lemma zeta_ne_zero_of_half_lt (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  intro h
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 h
  · have := hRH s h ?_ ?_
    · linarith
    · rintro ⟨n, hn⟩
      rw [hn] at hs
      simp at hs
      linarith
    · rintro rfl
      simp at h1

lemma norm_mult (ρ : StripZero) : ‖mult ρ‖ = ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) := by
  simp [mult]

lemma mult_eq_ofReal (ρ : StripZero) : mult ρ = ((‖mult ρ‖ : ℝ) : ℂ) := by
  rw [norm_mult]; simp [mult]

lemma sub_zero_eq (hRH : RiemannHypothesis) (s : ℂ) (ρ : StripZero) :
    s - ρ.1 = (((s.re - 1 / 2 : ℝ)) : ℂ) + ((s.im - ρ.1.im : ℝ) : ℂ) * I := by
  apply Complex.ext <;> simp [re_eq_half hRH ρ]

lemma sq_norm_sub_zero (hRH : RiemannHypothesis) (s : ℂ) (ρ : StripZero) :
    ‖s - ρ.1‖ ^ 2 = (s.re - 1 / 2) ^ 2 + (s.im - ρ.1.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [re_eq_half hRH ρ]; ring

lemma sub_zero_ne (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (ρ : StripZero) :
    s - ρ.1 ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [re_eq_half hRH ρ] at this
  linarith

/-- `P(s)` as a sum over zeros, under RH. -/
theorem hasSum_P (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    HasSum (fun ρ : StripZero => ‖mult ρ‖ * ((s.re - 1 / 2) / ‖s - ρ.1‖ ^ 2))
      (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re := by
  have h0 : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have h := Complex.reCLM.hasSum (hasSum_logDeriv_riemannZeta h0 hs1 (zeta_ne_zero_of_half_lt hRH hs))
  have h2 := hasSum_re_inv_zeros
  have h3 := h.sub h2
  have hv : (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re
      = Complex.reCLM (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s
        + ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ))
        - (1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2) := by
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re]; ring
  have hf : (fun ρ : StripZero => ‖mult ρ‖ * ((s.re - 1 / 2) / ‖s - ρ.1‖ ^ 2))
      = fun ρ : StripZero => Complex.reCLM (((analyticOrderAt riemannZeta ρ.1).toNat : ℂ)
          * (1 / (s - ρ.1) + 1 / ρ.1))
        - ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) * (1 / ρ.1).re := by
    funext ρ
    have e : (((analyticOrderAt riemannZeta ρ.1).toNat : ℂ)) =
        (((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) : ℂ) := by simp
    rw [Complex.reCLM_apply, e, Complex.re_ofReal_mul, norm_mult, Complex.add_re, mul_add,
      add_sub_cancel_right]
    congr 1
    simp [Complex.normSq_eq_norm_sq, re_eq_half hRH ρ]
  rw [hf, hv]; exact h3

lemma P_nonneg (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    0 ≤ (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re :=
  (hasSum_P hRH hs hs1).nonneg fun ρ => by
    have : 0 ≤ s.re - 1 / 2 := by linarith
    positivity

lemma P_le (s : ℂ) :
    (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re
      ≤ ‖logDeriv riemannZeta s‖ + ‖1 / s‖ + ‖1 / (s - 1)‖ + ‖logDeriv Gammaℝ s‖ := by
  have h1 := norm_add_le (logDeriv riemannZeta s + 1 / s + 1 / (s - 1)) (logDeriv Gammaℝ s)
  have h2 := norm_add_le (logDeriv riemannZeta s + 1 / s) (1 / (s - 1))
  have h3 := norm_add_le (logDeriv riemannZeta s) (1 / s)
  linarith [Complex.re_le_norm (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s)]

/-! ### The `1/a²` part of the kernel -/

/-- `P_x(a) − log x / a`. -/
def kk (x : ℝ) (a : ℂ) : ℂ := -1 / a ^ 2 + (x : ℂ) ^ (-a) / a ^ 2

lemma Pk_eq (x : ℝ) (a : ℂ) : Pk x a = (Real.log x : ℂ) / a + kk x a := by unfold Pk kk; ring

/-- `1/(s−1) − 1/(s+1) − 1/(s+2)`. -/
def Rr (s : ℂ) : ℂ := 1 / (s - 1) - 1 / (s + 1) - 1 / (s + 2)

/-- `D(s) = F(s) − F(s+2)` with `F = −ζ′/ζ`. -/
def Dd (s : ℂ) : ℂ := logDeriv riemannZeta (s + 2) - logDeriv riemannZeta s

/-- The right side of the explicit formula. -/
def Ax (x : ℝ) (s : ℂ) : ℂ := Pk x (s - 1) - Pk x (s + 1) - Pk x (s + 2) - Dir x s

theorem hasSum_K {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) {x : ℝ}
    (hx : 1 < x) :
    HasSum (fun ρ : StripZero => mult ρ * (kk x (s - ρ.1) - kk x (s + 2 - ρ.1)))
      (Ax x s - Real.log x * Rr s + Real.log x * Dd s) := by
  have h := (explicit_formula hs hs1 hζ hx).sub ((hasSum_D hs hs1 hζ).mul_left (Real.log x : ℂ))
  have hf : (fun ρ : StripZero => mult ρ * (kk x (s - ρ.1) - kk x (s + 2 - ρ.1)))
      = fun ρ : StripZero => mult ρ * (Pk x (s - ρ.1) - Pk x (s + 2 - ρ.1))
        - (Real.log x : ℂ) * (mult ρ * (1 / (s - ρ.1) - 1 / (s + 2 - ρ.1))) := by
    funext ρ; rw [Pk_eq, Pk_eq]; ring
  have hv : Ax x s - Real.log x * Rr s + Real.log x * Dd s
      = (Pk x (s - 1) - Pk x (s + 1) - Pk x (s + 2) - Dir x s)
        - (Real.log x : ℂ) * (1 / (s - 1) - 1 / (s + 1) - 1 / (s + 2)
          - (logDeriv riemannZeta (s + 2) - logDeriv riemannZeta s)) := by
    unfold Ax Rr Dd; ring
  rw [hf, hv]; exact h

lemma norm_le_norm_add_two {w : ℂ} (hw : 0 ≤ w.re) : ‖w‖ ≤ ‖w + 2‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

lemma norm_cpow_neg {x : ℝ} (hx : 0 < x) (a : ℂ) : ‖(x : ℂ) ^ (-a)‖ = x ^ (-a.re) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; simp

lemma norm_kk_le {x : ℝ} (hx : 1 ≤ x) {a : ℂ} (ha : 0 ≤ a.re) : ‖kk x a‖ ≤ 2 / ‖a‖ ^ 2 := by
  unfold kk
  have h1 : ‖(x : ℂ) ^ (-a)‖ ≤ 1 := by
    rw [norm_cpow_neg (by linarith)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  calc ‖-1 / a ^ 2 + (x : ℂ) ^ (-a) / a ^ 2‖ ≤ ‖-1 / a ^ 2‖ + ‖(x : ℂ) ^ (-a) / a ^ 2‖ :=
        norm_add_le _ _
    _ = (1 + ‖(x : ℂ) ^ (-a)‖) / ‖a‖ ^ 2 := by
        rw [norm_div, norm_div, norm_neg, norm_one, norm_pow]; ring
    _ ≤ 2 / ‖a‖ ^ 2 := by gcongr; linarith

lemma norm_sub_zero_le_add_two (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re)
    (ρ : StripZero) : ‖s - ρ.1‖ ≤ ‖s + 2 - ρ.1‖ := by
  have hre : 0 ≤ (s - ρ.1).re := by simp [re_eq_half hRH ρ]; linarith
  have := norm_le_norm_add_two hre
  rwa [show s - ρ.1 + 2 = s + 2 - ρ.1 by ring] at this

lemma norm_k_le (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) {x : ℝ} (hx : 1 ≤ x)
    (ρ : StripZero) :
    ‖mult ρ * (kk x (s - ρ.1) - kk x (s + 2 - ρ.1))‖ ≤ ‖mult ρ‖ * (4 / ‖s - ρ.1‖ ^ 2) := by
  have hre : 0 ≤ (s - ρ.1).re := by simp [re_eq_half hRH ρ]; linarith
  have hre2 : 0 ≤ (s + 2 - ρ.1).re := by simp [re_eq_half hRH ρ]; linarith
  have hpos : 0 < ‖s - ρ.1‖ := norm_pos_iff.mpr (sub_zero_ne hRH hs ρ)
  have hle := norm_sub_zero_le_add_two hRH hs ρ
  rw [norm_mul]
  gcongr
  calc _ ≤ ‖kk x (s - ρ.1)‖ + ‖kk x (s + 2 - ρ.1)‖ := norm_sub_le _ _
    _ ≤ 2 / ‖s - ρ.1‖ ^ 2 + 2 / ‖s + 2 - ρ.1‖ ^ 2 :=
        add_le_add (norm_kk_le hx hre) (norm_kk_le hx hre2)
    _ ≤ 2 / ‖s - ρ.1‖ ^ 2 + 2 / ‖s - ρ.1‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- `∑ m_ρ · c/|s − ρ|² = (c/(σ − 1/2)) P(s)`. -/
lemma hasSum_Q (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) (c : ℝ) :
    HasSum (fun ρ : StripZero => ‖mult ρ‖ * (c / ‖s - ρ.1‖ ^ 2))
      (c / (s.re - 1 / 2) *
        (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re) := by
  have hδ : s.re - 1 / 2 ≠ 0 := by linarith
  have h := (hasSum_P hRH hs hs1).mul_left (c / (s.re - 1 / 2))
  have hf : (fun ρ : StripZero => ‖mult ρ‖ * (c / ‖s - ρ.1‖ ^ 2))
      = fun ρ : StripZero => c / (s.re - 1 / 2) * (‖mult ρ‖ * ((s.re - 1 / 2) / ‖s - ρ.1‖ ^ 2)) := by
    funext ρ
    have h2 : s.re * 2 - 1 ≠ 0 := fun h => hδ (by linarith)
    field_simp
  rw [hf]; exact h

/-- **Absorption** (Selberg): under RH, if `(σ − 1/2) log x ≥ 8` then `|ζ′/ζ(s)|` is bounded by the
explicit-formula side, the zero sum having been absorbed into the left. -/
theorem absorb (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) {x : ℝ}
    (hx : 1 < x) (hδ : 8 ≤ (s.re - 1 / 2) * Real.log x) :
    ‖logDeriv riemannZeta s‖ ≤ 2 * ‖logDeriv riemannZeta (s + 2)‖ + 2 * ‖Ax x s‖ / Real.log x
      + 2 * ‖Rr s‖ + (‖1 / s‖ + ‖1 / (s - 1)‖ + ‖logDeriv Gammaℝ s‖) := by
  have hs0 : 0 < s.re := by linarith
  have hℓ : 0 < Real.log x := Real.log_pos hx
  have hd : 0 < s.re - 1 / 2 := by linarith
  set ℓ := Real.log x with hℓdef
  set Pv := (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re with hPv
  set E := ‖1 / s‖ + ‖1 / (s - 1)‖ + ‖logDeriv Gammaℝ s‖ with hE
  set Z := ‖logDeriv riemannZeta s‖ with hZ
  have hP0 : 0 ≤ Pv := P_nonneg hRH hs hs1
  have hPle : Pv ≤ Z + E := by have := P_le s; rw [hE, hZ]; linarith
  have hK := hasSum_K hs0 hs1 (zeta_ne_zero_of_half_lt hRH hs) hx
  have hKn : ‖Ax x s - ℓ * Rr s + ℓ * Dd s‖ ≤ 4 / (s.re - 1 / 2) * Pv := by
    rw [← hK.tsum_eq]
    exact tsum_of_norm_bounded (hasSum_Q hRH hs hs1 4) (norm_k_le hRH hs hx.le)
  have h4 : 4 / (s.re - 1 / 2) ≤ ℓ / 2 := by
    rw [div_le_iff₀ hd]; nlinarith
  have hKn' : ‖Ax x s - ℓ * Rr s + ℓ * Dd s‖ ≤ ℓ / 2 * Pv :=
    hKn.trans (mul_le_mul_of_nonneg_right h4 hP0)
  have hid : (ℓ : ℂ) * logDeriv riemannZeta s = Ax x s - ℓ * Rr s
      + ℓ * logDeriv riemannZeta (s + 2) - (Ax x s - ℓ * Rr s + ℓ * Dd s) := by
    unfold Dd; ring
  have key : ℓ * Z ≤ ‖Ax x s‖ + ℓ * ‖Rr s‖ + ℓ * ‖logDeriv riemannZeta (s + 2)‖ + ℓ / 2 * Pv := by
    have e1 : ℓ * Z = ‖(ℓ : ℂ) * logDeriv riemannZeta s‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
    rw [e1, hid]
    refine (norm_sub_le _ _).trans (add_le_add ?_ hKn')
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
  have e2 : 2 * ‖Ax x s‖ / ℓ * ℓ = 2 * ‖Ax x s‖ := by field_simp
  refine le_of_mul_le_mul_left ?_ hℓ
  nlinarith

/-! ### Crude bounds at height `T ≥ 2` -/

lemma norm_one_div_le {w : ℂ} (hw : 2 ≤ |w.im|) : ‖1 / w‖ ≤ 1 / 2 := by
  have h := Complex.abs_im_le_norm w
  rw [norm_div, norm_one]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma norm_Rr_le {s : ℂ} (hs : 2 ≤ |s.im|) : ‖Rr s‖ ≤ 3 / 2 := by
  unfold Rr
  have h1 := norm_one_div_le (w := s - 1) (by simpa using hs)
  have h2 := norm_one_div_le (w := s + 1) (by simpa using hs)
  have h3 := norm_one_div_le (w := s + 2) (by simpa using hs)
  have := norm_sub_le (1 / (s - 1) - 1 / (s + 1)) (1 / (s + 2))
  have := norm_sub_le (1 / (s - 1)) (1 / (s + 1))
  linarith

lemma norm_Pk_le {x : ℝ} (hx : 1 ≤ x) {a : ℂ} (ha : 1 ≤ |a.im|) (hre : -1 ≤ a.re) :
    ‖Pk x a‖ ≤ Real.log x + 1 + x := by
  unfold Pk
  have hn : 1 ≤ ‖a‖ := ha.trans (Complex.abs_im_le_norm a)
  have hℓ : 0 ≤ Real.log x := Real.log_nonneg hx
  have hc : ‖(x : ℂ) ^ (-a)‖ ≤ x := by
    rw [norm_cpow_neg (by linarith)]
    calc x ^ (-a.re) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = x := Real.rpow_one x
  have e1 : ‖(Real.log x : ℂ) / a‖ ≤ Real.log x := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hℓ]
    exact div_le_self hℓ hn
  have e2 : ‖(1 : ℂ) / a ^ 2‖ ≤ 1 := by
    rw [norm_div, norm_one, norm_pow]
    exact div_le_one_of_le₀ (one_le_pow₀ hn) (by positivity)
  have e3 : ‖(x : ℂ) ^ (-a) / a ^ 2‖ ≤ x := by
    rw [norm_div, norm_pow]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ hn)).trans hc
  have := norm_add_le ((Real.log x : ℂ) / a - 1 / a ^ 2) ((x : ℂ) ^ (-a) / a ^ 2)
  have := norm_sub_le ((Real.log x : ℂ) / a) (1 / a ^ 2)
  linarith

lemma norm_dirSum_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∑' n : ℕ, LSeries.term vM s n * ((max (Real.log (x / n)) 0 : ℝ) : ℂ)‖
      ≤ 2 * x * Real.log x ^ 2 := by
  set N := ⌊x⌋₊ with hN
  have hℓ : 0 ≤ Real.log x := Real.log_nonneg hx
  have hz : ∀ n ∉ Finset.range (N + 1),
      LSeries.term vM s n * ((max (Real.log (x / n)) 0 : ℝ) : ℂ) = 0 := by
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hxn : x < n := Nat.lt_of_floor_lt (by omega)
    have hn0 : (0 : ℝ) < n := by linarith
    have : Real.log (x / n) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_one hn0).mpr hxn.le)
    rw [max_eq_right this]; simp
  rw [tsum_eq_sum hz]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      ‖LSeries.term vM s n * ((max (Real.log (x / n)) 0 : ℝ) : ℂ)‖ ≤ Real.log x * Real.log x := by
    intro n hn
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp; positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
    have hnx : (n : ℝ) ≤ x := by
      have := Finset.mem_range.mp hn
      exact (Nat.cast_le.mpr (by omega : n ≤ N)).trans (Nat.floor_le (by linarith))
    gcongr
    · rw [LSeries.norm_term_eq, if_neg (by omega)]
      have hpow : 1 ≤ (n : ℝ) ^ s.re := Real.one_le_rpow hn1 hs
      have hΛ : ‖vM n‖ ≤ Real.log x := by
        simp only [vM, Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by linarith) hnx)
      exact (div_le_self (norm_nonneg _) hpow).trans hΛ
    · rw [Complex.norm_real, Real.norm_of_nonneg (le_max_right _ _)]
      refine max_le ?_ hℓ
      exact Real.log_le_log (by positivity) (div_le_self (by linarith) hn1)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ((N + 1 : ℕ) : ℝ) ≤ 2 * x := by
    push_cast
    linarith [Nat.floor_le (show 0 ≤ x by linarith)]
  nlinarith [sq_nonneg (Real.log x)]

lemma norm_Dir_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖Dir x s‖ ≤ 4 * x * Real.log x ^ 2 := by
  unfold Dir
  have h1 := norm_dirSum_le hx hs
  have h2 := norm_dirSum_le (s := s + 2) hx (by simp; linarith)
  have := norm_sub_le (∑' n : ℕ, LSeries.term vM s n * ((max (Real.log (x / n)) 0 : ℝ) : ℂ))
    (∑' n : ℕ, LSeries.term vM (s + 2) n * ((max (Real.log (x / n)) 0 : ℝ) : ℂ))
  linarith

/-- `‖A_x(s)‖ ≤ B_x := 3(log x + 1 + x) + 4 x log² x` for `Re s ≥ 0`, `|Im s| ≥ 1`. -/
lemma norm_Ax_le {x : ℝ} (hx : 1 ≤ x) {s : ℂ} (hs : 0 ≤ s.re) (him : 1 ≤ |s.im|) :
    ‖Ax x s‖ ≤ 3 * (Real.log x + 1 + x) + 4 * x * Real.log x ^ 2 := by
  unfold Ax
  have h1 := norm_Pk_le hx (a := s - 1) (by simpa using him) (by simp; linarith)
  have h2 := norm_Pk_le hx (a := s + 1) (by simpa using him) (by simp; linarith)
  have h3 := norm_Pk_le hx (a := s + 2) (by simpa using him) (by simp; linarith)
  have h4 := norm_Dir_le hx hs
  have := norm_sub_le (Pk x (s - 1) - Pk x (s + 1) - Pk x (s + 2)) (Dir x s)
  have := norm_sub_le (Pk x (s - 1) - Pk x (s + 1)) (Pk x (s + 2))
  have := norm_sub_le (Pk x (s - 1)) (Pk x (s + 1))
  linarith

lemma norm_logDeriv_Gammaℝ_le {s : ℂ} (hre : 0 < s.re) (hre' : s.re ≤ 4) (him : 2 ≤ |s.im|) :
    ‖logDeriv Gammaℝ s‖ ≤ Real.log (|s.im| + 3) + 5 :=
  Zeta23.XiPrime.ZeroCount.norm_logDeriv_Gammaℝ_le_log hre hre' him

lemma exists_logDeriv_bound_two : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 2 ≤ z.re →
    ‖logDeriv riemannZeta z‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := LeanClassics.LittlewoodOne.logDeriv_bound_two
  exact ⟨M, hM0, fun z hz => by rw [logDeriv_apply]; exact hM z hz⟩

/-! ### Integrating over `σ ∈ [σ₁, 2]` -/

/-- The point `σ + iT`. -/
abbrev pt (T σ : ℝ) : ℂ := (σ : ℂ) + T * I

lemma pt_ne_one {T : ℝ} (hT : T ≠ 0) (σ : ℝ) : pt T σ ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hT this

lemma continuousAt_logDeriv_zeta {z : ℂ} (hz1 : z ≠ 1) (hζ : riemannZeta z ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) z := by
  have hA : AnalyticOnNhd ℂ riemannZeta {1}ᶜ :=
    DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt)
      isOpen_compl_singleton
  exact ((hA z hz1).deriv.continuousAt).div (hA z hz1).continuousAt hζ

lemma continuousOn_logDeriv_line {T : ℝ} {S : Set ℝ} {c : ℂ}
    (h : ∀ σ ∈ S, riemannZeta (pt T σ + c) ≠ 0) (hc : ∀ σ ∈ S, pt T σ + c ≠ 1) :
    ContinuousOn (fun σ : ℝ => logDeriv riemannZeta (pt T σ + c)) S := fun σ hσ =>
  ((continuousAt_logDeriv_zeta (hc σ hσ) (h σ hσ)).comp (f := fun σ : ℝ => pt T σ + c)
    (by fun_prop : Continuous fun σ : ℝ => pt T σ + c).continuousAt).continuousWithinAt

lemma continuousOn_kk {x : ℝ} (hx : 0 < x) {f : ℝ → ℂ} {S : Set ℝ} (hf : Continuous f)
    (hne : ∀ σ ∈ S, f σ ≠ 0) : ContinuousOn (fun σ => kk x (f σ)) S := by
  unfold kk
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine ContinuousOn.add ?_ ?_
  · exact continuousOn_const.div (hf.pow 2).continuousOn fun σ hσ => pow_ne_zero _ (hne σ hσ)
  · exact (hf.neg.const_cpow (Or.inl hx0)).continuousOn.div (hf.pow 2).continuousOn
      fun σ hσ => pow_ne_zero _ (hne σ hσ)

/-- The `ρ`-th term of the zero sum in the explicit formula at `σ + iT`. -/
def kterm (x T : ℝ) (ρ : StripZero) (σ : ℝ) : ℂ :=
  mult ρ * (kk x (pt T σ - ρ.1) - kk x (pt T σ + 2 - ρ.1))

lemma continuousOn_kterm (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) (T : ℝ) (ρ : StripZero) :
    ContinuousOn (kterm x T ρ) (Ioi (1 / 2)) := by
  unfold kterm
  refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
  · exact continuousOn_kk hx (by fun_prop) fun σ hσ => sub_zero_ne hRH (by simpa using hσ) ρ
  · refine continuousOn_kk hx (by fun_prop) fun σ hσ => ?_
    have := sub_zero_ne hRH (s := pt T σ + 2) (by simp at hσ ⊢; linarith) ρ
    exact this

lemma sq_norm_le_of_le (hRH : RiemannHypothesis) {T σ₁ σ : ℝ} (h1 : 1 / 2 < σ₁) (h : σ₁ ≤ σ)
    (ρ : StripZero) : ‖pt T σ₁ - ρ.1‖ ^ 2 ≤ ‖pt T σ - ρ.1‖ ^ 2 := by
  rw [sq_norm_sub_zero hRH, sq_norm_sub_zero hRH]
  simp
  nlinarith

theorem hasSum_integral_K (hRH : RiemannHypothesis) {x T σ₁ : ℝ} (hx : 1 < x) (hT : T ≠ 0)
    (h1 : 1 / 2 < σ₁) (h2 : σ₁ ≤ 2) :
    HasSum (fun ρ => ∫ σ in σ₁..2, kterm x T ρ σ) (∫ σ in σ₁..2, ∑' ρ, kterm x T ρ σ) := by
  have hsub : Ι σ₁ 2 ⊆ Ioi (1 / 2) := by
    rw [Set.uIoc_of_le h2]; intro σ hσ; exact lt_trans h1 hσ.1
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun ρ _ => ‖mult ρ‖ * (4 / ‖pt T σ₁ - ρ.1‖ ^ 2)) (fun ρ => ?_) (fun ρ => ?_) ?_
    intervalIntegrable_const ?_
  · exact ((continuousOn_kterm hRH (by linarith) T ρ).mono hsub).aestronglyMeasurable
      measurableSet_uIoc
  · refine Filter.Eventually.of_forall fun σ hσ => ?_
    rw [Set.uIoc_of_le h2] at hσ
    have hs : 1 / 2 < (pt T σ).re := by simp; linarith [hσ.1]
    refine (norm_k_le hRH hs hx.le ρ).trans ?_
    have hp : 0 < ‖pt T σ₁ - ρ.1‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr (sub_zero_ne hRH (by simpa using h1) ρ)) 2
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hp
      (sq_norm_le_of_le hRH h1 hσ.1.le ρ)) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun _ _ =>
      (hasSum_Q hRH (s := pt T σ₁) (by simpa using h1) (pt_ne_one hT σ₁) 4).summable
  · refine Filter.Eventually.of_forall fun σ hσ => ?_
    have hs : 1 / 2 < (pt T σ).re := by simpa using hsub hσ
    exact (hasSum_K (by linarith) (pt_ne_one hT σ) (zeta_ne_zero_of_half_lt hRH hs) hx).summable.hasSum

/-- The `x^{−a}/a²` part of `kterm`. -/
def xpart (x T : ℝ) (ρ : StripZero) (σ : ℝ) : ℂ :=
  (x : ℂ) ^ (-(pt T σ - ρ.1)) / (pt T σ - ρ.1) ^ 2
    - (x : ℂ) ^ (-(pt T σ + 2 - ρ.1)) / (pt T σ + 2 - ρ.1) ^ 2

/-- `1/(s − ρ) − 1/(s + 2 − ρ)`. -/
def hh (ρ : StripZero) (s : ℂ) : ℂ := 1 / (s - ρ.1) - 1 / (s + 2 - ρ.1)

lemma kterm_eq (x T : ℝ) (ρ : StripZero) (σ : ℝ) :
    kterm x T ρ σ = mult ρ * (-1 / (pt T σ - ρ.1) ^ 2 + 1 / (pt T σ + 2 - ρ.1) ^ 2)
      + mult ρ * xpart x T ρ σ := by
  unfold kterm kk xpart; ring

lemma hasDerivAt_hh (hRH : RiemannHypothesis) {T σ : ℝ} (hσ : 1 / 2 < σ) (ρ : StripZero) :
    HasDerivAt (fun σ : ℝ => hh ρ (pt T σ))
      (-1 / (pt T σ - ρ.1) ^ 2 + 1 / (pt T σ + 2 - ρ.1) ^ 2) σ := by
  have ha := sub_zero_ne hRH (s := pt T σ) (by simpa using hσ) ρ
  have hb := sub_zero_ne hRH (s := pt T σ + 2) (by simp; linarith) ρ
  have h1 := (((hasDerivAt_id (σ : ℂ)).add_const ((T : ℂ) * I)).sub_const ρ.1).inv
    (by simpa using ha)
  have h2 := ((((hasDerivAt_id (σ : ℂ)).add_const ((T : ℂ) * I)).add_const 2).sub_const ρ.1).inv
    (by simpa using hb)
  have := (h1.sub h2).comp_ofReal
  unfold hh pt
  convert this using 1
  · funext σ; simp [one_div]
  · simp only [id]; ring

lemma continuousOn_inv_sq {f : ℝ → ℂ} {S : Set ℝ} (hf : Continuous f) (hne : ∀ σ ∈ S, f σ ≠ 0)
    (c : ℂ) : ContinuousOn (fun σ => c / f σ ^ 2) S :=
  continuousOn_const.div (hf.pow 2).continuousOn fun σ hσ => pow_ne_zero _ (hne σ hσ)

lemma continuousOn_cpow_div {x : ℝ} (hx : 0 < x) {f : ℝ → ℂ} {S : Set ℝ} (hf : Continuous f)
    (hne : ∀ σ ∈ S, f σ ≠ 0) : ContinuousOn (fun σ => (x : ℂ) ^ (-f σ) / f σ ^ 2) S := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  exact (hf.neg.const_cpow (Or.inl hx0)).continuousOn.div (hf.pow 2).continuousOn
    fun σ hσ => pow_ne_zero _ (hne σ hσ)

lemma integral_kterm (hRH : RiemannHypothesis) {x T σ₁ : ℝ} (hx : 0 < x) (h1 : 1 / 2 < σ₁)
    (h2 : σ₁ ≤ 2) (ρ : StripZero) :
    ∫ σ in σ₁..2, kterm x T ρ σ = mult ρ * (hh ρ (pt T 2) - hh ρ (pt T σ₁))
      + mult ρ * ∫ σ in σ₁..2, xpart x T ρ σ := by
  have hsub : uIcc σ₁ 2 ⊆ Ioi (1 / 2) := by
    rw [Set.uIcc_of_le h2]; intro σ hσ; exact lt_of_lt_of_le h1 hσ.1
  have hna : ∀ σ ∈ uIcc σ₁ 2, pt T σ - ρ.1 ≠ 0 := fun σ hσ =>
    sub_zero_ne hRH (by simpa using hsub hσ) ρ
  have hnb : ∀ σ ∈ uIcc σ₁ 2, pt T σ + 2 - ρ.1 ≠ 0 := fun σ hσ => by
    have := hsub hσ
    exact sub_zero_ne hRH (s := pt T σ + 2) (by simp at this ⊢; linarith) ρ
  have hca : Continuous fun σ : ℝ => pt T σ - ρ.1 := by fun_prop
  have hcb : Continuous fun σ : ℝ => pt T σ + 2 - ρ.1 := by fun_prop
  have i0 : IntervalIntegrable (fun σ => -1 / (pt T σ - ρ.1) ^ 2 + 1 / (pt T σ + 2 - ρ.1) ^ 2)
      volume σ₁ 2 :=
    ((continuousOn_inv_sq hca hna (-1)).add (continuousOn_inv_sq hcb hnb 1)).intervalIntegrable
  have ix : IntervalIntegrable (xpart x T ρ) volume σ₁ 2 :=
    ((continuousOn_cpow_div hx hca hna).sub (continuousOn_cpow_div hx hcb hnb)).intervalIntegrable
  simp_rw [kterm_eq]
  rw [intervalIntegral.integral_add (i0.const_mul _) (ix.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ hσ => hasDerivAt_hh hRH (hsub hσ) ρ) i0]

lemma integral_exp_le {ℓ σ₁ : ℝ} (hℓ : 0 < ℓ) (h1 : 1 / 2 ≤ σ₁) :
    ∫ σ in σ₁..2, Real.exp (-(ℓ * (σ - 1 / 2))) ≤ 1 / ℓ := by
  have hd : ∀ σ ∈ uIcc σ₁ 2, HasDerivAt (fun σ => -1 / ℓ * Real.exp (-(ℓ * (σ - 1 / 2))))
      (Real.exp (-(ℓ * (σ - 1 / 2)))) σ := by
    intro σ _
    have hin : HasDerivAt (fun y => -(ℓ * (y - 1 / 2))) (-(ℓ * 1)) σ :=
      (((hasDerivAt_id σ).sub_const (1 / 2)).const_mul ℓ).neg
    have h3 := ((Real.hasDerivAt_exp _).comp σ hin).const_mul (-1 / ℓ)
    refine h3.congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun σ : ℝ => Real.exp (-(ℓ * (σ - 1 / 2)))).intervalIntegrable _ _)]
  have : Real.exp (-(ℓ * (σ₁ - 1 / 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have e := Real.exp_pos (-(ℓ * (2 - 1 / 2)))
  rw [show -1 / ℓ * Real.exp (-(ℓ * (2 - 1 / 2))) - -1 / ℓ * Real.exp (-(ℓ * (σ₁ - 1 / 2)))
    = (Real.exp (-(ℓ * (σ₁ - 1 / 2))) - Real.exp (-(ℓ * (2 - 1 / 2)))) / ℓ by ring]
  exact div_le_div_of_nonneg_right (by linarith) hℓ.le

lemma norm_xpart_le (hRH : RiemannHypothesis) {x T σ₁ σ : ℝ} (hx : 1 < x) (h1 : 1 / 2 < σ₁)
    (hσ : σ₁ ≤ σ) (ρ : StripZero) :
    ‖xpart x T ρ σ‖ ≤ 2 / ‖pt T σ₁ - ρ.1‖ ^ 2 * Real.exp (-(Real.log x * (σ - 1 / 2))) := by
  have hx0 : 0 < x := by linarith
  have hq : 0 < ‖pt T σ₁ - ρ.1‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_zero_ne hRH (by simpa using h1) ρ)) 2
  have hqa := sq_norm_le_of_le hRH (T := T) h1 hσ ρ
  have hab : ‖pt T σ - ρ.1‖ ^ 2 ≤ ‖pt T σ + 2 - ρ.1‖ ^ 2 := by
    have := norm_sub_zero_le_add_two hRH (s := pt T σ) (by simp; linarith) ρ
    gcongr
  set E := Real.exp (-(Real.log x * (σ - 1 / 2))) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have ha : ‖(x : ℂ) ^ (-(pt T σ - ρ.1))‖ = E := by
    rw [norm_cpow_neg hx0, Real.rpow_def_of_pos hx0, hE]
    simp [re_eq_half hRH ρ]; ring
  have hb : ‖(x : ℂ) ^ (-(pt T σ + 2 - ρ.1))‖ ≤ E := by
    rw [norm_cpow_neg hx0, ← ha, norm_cpow_neg hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by simp [re_eq_half hRH ρ]; linarith)
  unfold xpart
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_pow, norm_pow, ha]
  have t1 : E / ‖pt T σ - ρ.1‖ ^ 2 ≤ E / ‖pt T σ₁ - ρ.1‖ ^ 2 :=
    div_le_div_of_nonneg_left hE0 hq hqa
  have t2 : ‖(x : ℂ) ^ (-(pt T σ + 2 - ρ.1))‖ / ‖pt T σ + 2 - ρ.1‖ ^ 2
      ≤ E / ‖pt T σ₁ - ρ.1‖ ^ 2 :=
    (div_le_div_of_nonneg_right hb (by positivity)).trans
      (div_le_div_of_nonneg_left hE0 hq (hqa.trans hab))
  have : 2 / ‖pt T σ₁ - ρ.1‖ ^ 2 * E = E / ‖pt T σ₁ - ρ.1‖ ^ 2 + E / ‖pt T σ₁ - ρ.1‖ ^ 2 := by
    ring
  linarith

lemma norm_integral_xpart_le (hRH : RiemannHypothesis) {x T σ₁ : ℝ} (hx : 1 < x)
    (h1 : 1 / 2 < σ₁) (h2 : σ₁ ≤ 2) (ρ : StripZero) :
    ‖∫ σ in σ₁..2, xpart x T ρ σ‖ ≤ (2 / Real.log x) / ‖pt T σ₁ - ρ.1‖ ^ 2 := by
  have hℓ : 0 < Real.log x := Real.log_pos hx
  have hq : 0 < ‖pt T σ₁ - ρ.1‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_zero_ne hRH (by simpa using h1) ρ)) 2
  have hg : IntervalIntegrable (fun σ => 2 / ‖pt T σ₁ - ρ.1‖ ^ 2
      * Real.exp (-(Real.log x * (σ - 1 / 2)))) volume σ₁ 2 :=
    (by fun_prop : Continuous fun σ : ℝ => 2 / ‖pt T σ₁ - ρ.1‖ ^ 2
      * Real.exp (-(Real.log x * (σ - 1 / 2)))).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le h2
    (Filter.Eventually.of_forall fun σ hσ => norm_xpart_le hRH hx h1 hσ.1.le ρ) hg).trans ?_
  rw [intervalIntegral.integral_const_mul]
  have := integral_exp_le hℓ h1.le
  calc 2 / ‖pt T σ₁ - ρ.1‖ ^ 2 * ∫ σ in σ₁..2, Real.exp (-(Real.log x * (σ - 1 / 2)))
      ≤ 2 / ‖pt T σ₁ - ρ.1‖ ^ 2 * (1 / Real.log x) := by gcongr
    _ = _ := by ring

/-- `P(s) = Re(ζ′/ζ(s) + 1/s + 1/(s−1) + Γℝ′/Γℝ(s))`. -/
abbrev Pv (s : ℂ) : ℝ := (logDeriv riemannZeta s + 1 / s + 1 / (s - 1) + logDeriv Gammaℝ s).re

lemma norm_kterm_le (hRH : RiemannHypothesis) {x T σ₁ σ : ℝ} (hx : 1 ≤ x) (h1 : 1 / 2 < σ₁)
    (hσ : σ₁ ≤ σ) (ρ : StripZero) :
    ‖kterm x T ρ σ‖ ≤ ‖mult ρ‖ * (4 / ‖pt T σ₁ - ρ.1‖ ^ 2) := by
  have hs : 1 / 2 < (pt T σ).re := by simp; linarith
  refine (norm_k_le hRH hs hx ρ).trans ?_
  have hp : 0 < ‖pt T σ₁ - ρ.1‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_zero_ne hRH (by simpa using h1) ρ)) 2
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hp
    (sq_norm_le_of_le hRH h1 hσ ρ)) (norm_nonneg _)

lemma hasSum_D_eq {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) (hζ : riemannZeta z ≠ 0) :
    HasSum (fun ρ : StripZero => mult ρ * hh ρ z) (Rr z - Dd z) := hasSum_D hz hz1 hζ

/-- The integrated zero sum: `|∫_{σ₁}^2 K| ≤ 3 + 3M + |ζ′/ζ(s₁)| + (2/ℓ)/(σ₁ − 1/2) · P(s₁)`. -/
theorem norm_integral_K_le (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T σ₁ : ℝ} (hx : 1 < x)
    (hT : 2 ≤ T) (h1 : 1 / 2 < σ₁) (h2 : σ₁ ≤ 2) :
    ‖∫ σ in σ₁..2, ∑' ρ, kterm x T ρ σ‖ ≤ 3 + 3 * M + ‖logDeriv riemannZeta (pt T σ₁)‖
      + (2 / Real.log x) / (σ₁ - 1 / 2) * Pv (pt T σ₁) := by
  have hT0 : T ≠ 0 := by linarith
  have hTa : 2 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT
  have hS := hasSum_integral_K hRH hx hT0 h1 h2
  have hs2 : 1 / 2 < (pt T 2).re := by simp; norm_num
  have hs1 : 1 / 2 < (pt T σ₁).re := by simpa using h1
  have hD2 := hasSum_D_eq (z := pt T 2) (by linarith) (pt_ne_one hT0 2)
    (zeta_ne_zero_of_half_lt hRH hs2)
  have hD1 := hasSum_D_eq (z := pt T σ₁) (by linarith) (pt_ne_one hT0 σ₁)
    (zeta_ne_zero_of_half_lt hRH hs1)
  have hX := hS.sub (hD2.sub hD1)
  have hf : (fun ρ : StripZero => (∫ σ in σ₁..2, kterm x T ρ σ)
      - (mult ρ * hh ρ (pt T 2) - mult ρ * hh ρ (pt T σ₁)))
      = fun ρ => mult ρ * ∫ σ in σ₁..2, xpart x T ρ σ := by
    funext ρ; rw [integral_kterm hRH (by linarith) h1 h2]; ring
  rw [hf] at hX
  have hre : (pt T σ₁).re = σ₁ := by simp
  have hXn : ‖(∫ σ in σ₁..2, ∑' ρ, kterm x T ρ σ)
      - ((Rr (pt T 2) - Dd (pt T 2)) - (Rr (pt T σ₁) - Dd (pt T σ₁)))‖
      ≤ (2 / Real.log x) / (σ₁ - 1 / 2) * Pv (pt T σ₁) := by
    rw [← hX.tsum_eq]
    have hQ := hasSum_Q hRH hs1 (pt_ne_one hT0 σ₁) (2 / Real.log x)
    rw [hre] at hQ
    refine tsum_of_norm_bounded hQ fun ρ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_integral_xpart_le hRH hx h1 h2 ρ) (norm_nonneg _)
  have hR2 := norm_Rr_le (s := pt T 2) (by simpa using hTa)
  have hR1 := norm_Rr_le (s := pt T σ₁) (by simpa using hTa)
  have hM2 := hM (pt T 2 + 2) (by norm_num)
  have hM2' := hM (pt T 2) (by norm_num)
  have hM1 := hM (pt T σ₁ + 2) (by simp; linarith)
  have hD2n : ‖Dd (pt T 2)‖ ≤ M + M := (norm_sub_le _ _).trans (add_le_add hM2 hM2')
  have hD1n : ‖Dd (pt T σ₁)‖ ≤ M + ‖logDeriv riemannZeta (pt T σ₁)‖ :=
    (norm_sub_le _ _).trans (add_le_add hM1 le_rfl)
  have e1 := norm_sub_le (Rr (pt T 2)) (Dd (pt T 2))
  have e2 := norm_sub_le (Rr (pt T σ₁)) (Dd (pt T σ₁))
  have e3 := norm_sub_le (Rr (pt T 2) - Dd (pt T 2)) (Rr (pt T σ₁) - Dd (pt T σ₁))
  have e4 := norm_sub_norm_le (∫ σ in σ₁..2, ∑' ρ, kterm x T ρ σ)
    ((Rr (pt T 2) - Dd (pt T 2)) - (Rr (pt T σ₁) - Dd (pt T σ₁)))
  linarith

/-- **The `σ`-integrated bound on `[σ₁, 2]`**, `σ₁ = 1/2 + 8/log x`: with `ℓ = log x`,
`ℓ |∫_{σ₁}^2 ζ′/ζ(σ+iT) dσ| ≤ (3/2)(B_x + (3/2)ℓ + ℓM) + 3 + 3M + |ζ′/ζ(s₁)| + P(s₁)/4`. -/
theorem norm_integral_upper (hRH : RiemannHypothesis) {M : ℝ}
    (hM : ∀ z : ℂ, 2 ≤ z.re → ‖logDeriv riemannZeta z‖ ≤ M) {x T : ℝ} (hx : 1 < x)
    (hℓ : 8 ≤ Real.log x) (hT : 2 ≤ T) :
    Real.log x * ‖∫ σ in (1 / 2 + 8 / Real.log x)..2, logDeriv riemannZeta (pt T σ)‖
      ≤ 3 / 2 * (3 * (Real.log x + 1 + x) + 4 * x * Real.log x ^ 2 + Real.log x * (3 / 2)
          + Real.log x * M)
        + (3 + 3 * M + ‖logDeriv riemannZeta (pt T (1 / 2 + 8 / Real.log x))‖
          + Pv (pt T (1 / 2 + 8 / Real.log x)) / 4) := by
  set ℓ := Real.log x with hℓdef
  set σ₁ := 1 / 2 + 8 / ℓ with hσ₁
  have hℓ0 : 0 < ℓ := by linarith
  have h80 : 0 < 8 / ℓ := by positivity
  have h1 : 1 / 2 < σ₁ := by rw [hσ₁]; linarith
  have h8 : 8 / ℓ ≤ 1 := (div_le_one hℓ0).mpr hℓ
  have h2 : σ₁ ≤ 2 := by rw [hσ₁]; linarith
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
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  -- the zero sum
  have hKint : ‖∫ σ in σ₁..2, K σ‖ ≤ 3 + 3 * M + ‖logDeriv riemannZeta (pt T σ₁)‖
      + Pv (pt T σ₁) / 4 := by
    have h := norm_integral_K_le hRH hM hx hT h1 h2
    have hq : (2 / ℓ) / (σ₁ - 1 / 2) = 1 / 4 := by
      rw [hσ₁]; field_simp; ring
    rw [← hℓdef, hq] at h
    simpa [hK, div_eq_mul_inv, mul_comm] using h
  have e : ℓ * ‖∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)‖
      = ‖(ℓ : ℂ) * ∫ σ in σ₁..2, logDeriv riemannZeta (pt T σ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ0.le]
  rw [e, hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-! ### The segment `[1/2, σ₁]` -/

lemma exists_gap (hRH : RiemannHypothesis) {T : ℝ} (h0 : riemannZeta (pt T (1 / 2)) ≠ 0) :
    ∃ g > 0, ∀ ρ : StripZero, g ≤ |T - ρ.1.im| := by
  have hne : ∀ ρ : StripZero, T - ρ.1.im ≠ 0 := by
    intro ρ h
    apply h0
    have : pt T (1 / 2) = ρ.1 := by
      apply Complex.ext
      · simp [re_eq_half hRH ρ]
      · simp; linarith
    rw [this]; exact ρ.2.1
  have far : ∀ ρ : StripZero, |T| + 2 ≤ ‖ρ.1‖ → 1 ≤ |T - ρ.1.im| := by
    intro ρ hρ
    have h1 := Complex.norm_le_abs_re_add_abs_im ρ.1
    have h2 : |ρ.1.re| < 1 := by
      rw [abs_lt]; constructor <;> linarith [ρ.2.2.1, ρ.2.2.2]
    have h3 := abs_sub_abs_le_abs_sub ρ.1.im T
    rw [abs_sub_comm] at h3
    linarith
  set F := (LeanClassics.Li.finite_norm_lt (|T| + 2)).toFinset with hF
  have hmemF : ∀ ρ, ρ ∉ F → |T| + 2 ≤ ‖ρ.1‖ := by
    intro ρ hρ
    rw [hF, Set.Finite.mem_toFinset] at hρ
    simpa using hρ
  by_cases hFn : F.Nonempty
  · obtain ⟨ρ0, -, hmin⟩ := F.exists_min_image (fun ρ => |T - ρ.1.im|) hFn
    refine ⟨min 1 |T - ρ0.1.im|, lt_min one_pos (abs_pos.mpr (hne ρ0)), fun ρ => ?_⟩
    by_cases hρ : ρ ∈ F
    · exact (min_le_right _ _).trans (hmin ρ hρ)
    · exact (min_le_left _ _).trans (far ρ (hmemF ρ hρ))
  · refine ⟨1, one_pos, fun ρ => far ρ (hmemF ρ ?_)⟩
    intro hρ; exact hFn ⟨ρ, hρ⟩

lemma im_inv_sub (v δ a : ℝ) (hv : v ^ 2 + a ^ 2 ≠ 0) (hδ : δ ^ 2 + a ^ 2 ≠ 0) :
    (1 / ((v : ℂ) + a * I) - 1 / ((δ : ℂ) + a * I)).im
      = a * (v ^ 2 - δ ^ 2) / ((v ^ 2 + a ^ 2) * (δ ^ 2 + a ^ 2)) := by
  simp [Complex.normSq_apply]
  field_simp
  ring

lemma abs_im_term_le (hRH : RiemannHypothesis) {T δ σ : ℝ} (hσ0 : 1 / 2 ≤ σ)
    (hσ1 : σ ≤ 1 / 2 + δ) (ρ : StripZero) (ha : T - ρ.1.im ≠ 0) :
    |(mult ρ * (1 / (pt T σ - ρ.1) - 1 / (pt T (1 / 2 + δ) - ρ.1))).im|
      ≤ ‖mult ρ‖ * (δ ^ 2 / ‖pt T (1 / 2 + δ) - ρ.1‖ ^ 2)
        * (|T - ρ.1.im| / ((σ - 1 / 2) ^ 2 + (T - ρ.1.im) ^ 2)) := by
  set a := T - ρ.1.im with hadef
  set v := σ - 1 / 2 with hvdef
  have e1 : pt T σ - ρ.1 = ((v : ℝ) : ℂ) + ((a : ℝ) : ℂ) * I := by rw [sub_zero_eq hRH]; simp [hvdef, hadef]
  have e2 : pt T (1 / 2 + δ) - ρ.1 = ((δ : ℝ) : ℂ) + ((a : ℝ) : ℂ) * I := by
    rw [sub_zero_eq hRH]; simp [hadef]
  have hn : ‖pt T (1 / 2 + δ) - ρ.1‖ ^ 2 = δ ^ 2 + a ^ 2 := by
    rw [sq_norm_sub_zero hRH]; simp [hadef]
  have ha2 : 0 < a ^ 2 := by positivity
  have hv2 : 0 < v ^ 2 + a ^ 2 := by positivity
  have hδ2 : 0 < δ ^ 2 + a ^ 2 := by positivity
  have hv0 : 0 ≤ v := by rw [hvdef]; linarith
  have hvδ : v ≤ δ := by rw [hvdef]; linarith
  rw [hn]
  conv_lhs => rw [mult_eq_ofReal, Complex.im_ofReal_mul, abs_mul, abs_of_nonneg (norm_nonneg _), e1,
    e2, im_inv_sub v δ a hv2.ne' hδ2.ne']
  rw [mul_assoc]
  gcongr
  have hD : 0 < (v ^ 2 + a ^ 2) * (δ ^ 2 + a ^ 2) := by positivity
  have hneg : v ^ 2 - δ ^ 2 ≤ 0 := by nlinarith
  calc |a * (v ^ 2 - δ ^ 2) / ((v ^ 2 + a ^ 2) * (δ ^ 2 + a ^ 2))|
      = |a| * (δ ^ 2 - v ^ 2) / ((v ^ 2 + a ^ 2) * (δ ^ 2 + a ^ 2)) := by
        rw [abs_div, abs_mul, abs_of_pos hD, abs_of_nonpos hneg]; ring
    _ ≤ |a| * δ ^ 2 / ((v ^ 2 + a ^ 2) * (δ ^ 2 + a ^ 2)) := by
        gcongr; nlinarith [sq_nonneg v]
    _ = δ ^ 2 / (δ ^ 2 + a ^ 2) * (|a| / (v ^ 2 + a ^ 2)) := by
        field_simp

lemma abs_div_sq_le {a v g : ℝ} (hg : 0 < g) (hga : g ≤ |a|) : |a| / (v ^ 2 + a ^ 2) ≤ 1 / g := by
  have ha : 0 < |a| := by linarith
  have ha2 : 0 < a ^ 2 := by rw [← sq_abs]; positivity
  rw [div_le_div_iff₀ (by positivity) hg]
  nlinarith [sq_abs a, sq_nonneg v]

lemma integral_abs_div_le {a : ℝ} (ha : a ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), |a| / ((σ - 1 / 2) ^ 2 + a ^ 2) ≤ Real.pi := by
  have hpos : 0 < |a| := abs_pos.mpr ha
  have e : (fun σ : ℝ => |a| / ((σ - 1 / 2) ^ 2 + a ^ 2))
      = fun σ => |a| * (1 / (|a| ^ 2 + (σ - 1 / 2) ^ 2)) := by
    funext σ; rw [sq_abs]; ring
  have hI : Integrable (fun σ : ℝ => |a| * (1 / (|a| ^ 2 + (σ - 1 / 2) ^ 2))) :=
    (integrable_inv_shift_sq hpos (1 / 2)).const_mul _
  rw [e, intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_le_integral hI (Eventually.of_forall fun σ => by positivity)).trans ?_
  rw [integral_const_mul, integral_inv_shift_sq hpos]
  field_simp
  rfl

lemma continuousAt_logDeriv_Gammaℝ {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt (logDeriv Gammaℝ) z := by
  have hA : AnalyticOnNhd ℂ Gammaℝ {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd (fun w hw => (differentiableAt_Gammaℝ hw).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  exact ((hA z hz).deriv.continuousAt).div (hA z hz).continuousAt (Gammaℝ_ne_zero_of_re_pos hz)

lemma pt_ne_zero {T : ℝ} (hT : T ≠ 0) (σ : ℝ) : pt T σ ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hT this

/-- **The segment** `[1/2, 1/2 + δ]` (Selberg's arctan bound): under RH, if `ζ(1/2 + iT) ≠ 0`,
`|∫_{1/2}^{1/2+δ} Im ζ′/ζ(σ+iT) dσ| ≤ δ (|ζ′/ζ(s₁)| + 2 + 2(log(T+3) + 5)) + π δ P(s₁)`. -/
theorem abs_integral_segment_le (hRH : RiemannHypothesis) {T δ : ℝ} (hT : 2 ≤ T) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (h0 : riemannZeta (pt T (1 / 2)) ≠ 0) :
    |∫ σ in (1 / 2 : ℝ)..(1 / 2 + δ), (logDeriv riemannZeta (pt T σ)).im|
      ≤ δ * (‖logDeriv riemannZeta (pt T (1 / 2 + δ))‖ + 2 + 2 * (Real.log (T + 3) + 5))
        + Real.pi * δ * Pv (pt T (1 / 2 + δ)) := by
  set σ₁ := 1 / 2 + δ with hσ₁
  set s₁ := pt T σ₁ with hs₁
  have hT0 : T ≠ 0 := by linarith
  have hTa : 2 ≤ |T| := by rw [abs_of_pos (by linarith)]; exact hT
  have hle : (1 : ℝ) / 2 ≤ σ₁ := by rw [hσ₁]; linarith
  have hs1 : 1 / 2 < s₁.re := by simp [hs₁, hσ₁]; linarith
  have hζ : ∀ σ ∈ Icc (1 / 2 : ℝ) σ₁, riemannZeta (pt T σ) ≠ 0 := by
    intro σ hσ
    rcases eq_or_lt_of_le hσ.1 with h | h
    · rw [← h]; exact h0
    · exact zeta_ne_zero_of_half_lt hRH (by simpa using h)
  obtain ⟨g, hg, hgap⟩ := exists_gap hRH h0
  have hne : ∀ ρ : StripZero, T - ρ.1.im ≠ 0 := fun ρ h => by
    have := hgap ρ; rw [h, abs_zero] at this; linarith
  set Ev : ℝ → ℂ := fun σ => 1 / pt T σ + 1 / (pt T σ - 1) + logDeriv Gammaℝ (pt T σ)
    - (1 / s₁ + 1 / (s₁ - 1) + logDeriv Gammaℝ s₁) with hEv
  set f : StripZero → ℝ → ℝ := fun ρ σ => (mult ρ * (1 / (pt T σ - ρ.1) - 1 / (s₁ - ρ.1))).im
    with hf
  set val : ℝ → ℝ := fun σ =>
    (logDeriv riemannZeta (pt T σ) - logDeriv riemannZeta s₁ + Ev σ).im with hval
  have hpt : ∀ σ ∈ Icc (1 / 2 : ℝ) σ₁, HasSum (fun ρ => f ρ σ) (val σ) := by
    intro σ hσ
    have hA := hasSum_logDeriv_riemannZeta (pt_ne_zero hT0 σ) (pt_ne_one hT0 σ) (hζ σ hσ)
    have hB := hasSum_logDeriv_riemannZeta (pt_ne_zero hT0 σ₁) (pt_ne_one hT0 σ₁)
      (zeta_ne_zero_of_half_lt hRH hs1)
    have hC := Complex.imCLM.hasSum (hA.sub hB)
    have e1 : (fun ρ => f ρ σ) = fun ρ : StripZero => Complex.imCLM
        (((analyticOrderAt riemannZeta ρ.1).toNat : ℂ) * (1 / (pt T σ - ρ.1) + 1 / ρ.1)
          - ((analyticOrderAt riemannZeta ρ.1).toNat : ℂ) * (1 / (pt T σ₁ - ρ.1) + 1 / ρ.1)) := by
      funext ρ; simp only [hf, Complex.imCLM_apply, hs₁]; congr 1; ring
    have e2 : val σ = Complex.imCLM
        ((logDeriv riemannZeta (pt T σ) + 1 / pt T σ + 1 / (pt T σ - 1) + logDeriv Gammaℝ (pt T σ)
          + ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ))
        - (logDeriv riemannZeta (pt T σ₁) + 1 / pt T σ₁ + 1 / (pt T σ₁ - 1)
          + logDeriv Gammaℝ (pt T σ₁)
          + ((1 + Real.eulerMascheroniConstant / 2 - Real.log (4 * Real.pi) / 2 : ℝ) : ℂ))) := by
      simp only [hval, hEv, Complex.imCLM_apply, hs₁]; congr 1; ring
    rw [e1, e2]; exact hC
  have hsub : Ι (1 / 2 : ℝ) σ₁ ⊆ Icc (1 / 2 : ℝ) σ₁ := by
    rw [Set.uIoc_of_le hle]; exact Ioc_subset_Icc_self
  have hcont : ∀ ρ, ContinuousOn (f ρ) (Icc (1 / 2 : ℝ) σ₁) := by
    intro ρ
    have hna : ∀ σ ∈ Icc (1 / 2 : ℝ) σ₁, pt T σ - ρ.1 ≠ 0 := fun σ _ h => hne ρ (by
      have := congrArg Complex.im h; simp at this; linarith)
    exact Complex.continuous_im.comp_continuousOn (continuousOn_const.mul
      ((continuousOn_const.div (by fun_prop : Continuous fun σ : ℝ => pt T σ - ρ.1).continuousOn
        hna).sub continuousOn_const))
  have hbd : ∀ ρ σ, σ ∈ Icc (1 / 2 : ℝ) σ₁ → |f ρ σ|
      ≤ ‖mult ρ‖ * (δ ^ 2 / ‖s₁ - ρ.1‖ ^ 2)
        * (|T - ρ.1.im| / ((σ - 1 / 2) ^ 2 + (T - ρ.1.im) ^ 2)) := fun ρ σ hσ =>
    abs_im_term_le hRH hσ.1 hσ.2 ρ (hne ρ)
  have hInt := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 1 / 2) (b := σ₁) (F := f) (f := val)
    (fun ρ _ => ‖mult ρ‖ * ((δ ^ 2 / g) / ‖s₁ - ρ.1‖ ^ 2))
    (fun ρ => ((hcont ρ).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (fun ρ => Eventually.of_forall fun σ hσ => by
      rw [Real.norm_eq_abs]
      refine (hbd ρ σ (hsub hσ)).trans ?_
      have h1 := abs_div_sq_le (v := σ - 1 / 2) hg (hgap ρ)
      have h2 : 0 ≤ ‖mult ρ‖ * (δ ^ 2 / ‖s₁ - ρ.1‖ ^ 2) := by positivity
      calc _ ≤ ‖mult ρ‖ * (δ ^ 2 / ‖s₁ - ρ.1‖ ^ 2) * (1 / g) := mul_le_mul_of_nonneg_left h1 h2
        _ = _ := by ring)
    (Eventually.of_forall fun _ _ => (hasSum_Q hRH hs1 (pt_ne_one hT0 σ₁) (δ ^ 2 / g)).summable)
    intervalIntegrable_const
    (Eventually.of_forall fun σ hσ => hpt σ (hsub hσ))
  -- the zero sum
  have hre : s₁.re - 1 / 2 = δ := by simp [hs₁, hσ₁]
  have hvb : |∫ σ in (1 / 2 : ℝ)..σ₁, val σ| ≤ Real.pi * δ * Pv s₁ := by
    rw [← hInt.tsum_eq, ← Real.norm_eq_abs]
    have hQ := hasSum_Q hRH hs1 (pt_ne_one hT0 σ₁) (Real.pi * δ ^ 2)
    rw [hre] at hQ
    have hv : Real.pi * δ ^ 2 / δ * Pv s₁ = Real.pi * δ * Pv s₁ := by field_simp
    rw [← hv]
    refine tsum_of_norm_bounded hQ fun ρ => ?_
    have hpos : 0 < |T - ρ.1.im| := abs_pos.mpr (hne ρ)
    have hcg : Continuous fun σ : ℝ => ‖mult ρ‖ * (δ ^ 2 / ‖s₁ - ρ.1‖ ^ 2)
        * (|T - ρ.1.im| / ((σ - 1 / 2) ^ 2 + (T - ρ.1.im) ^ 2)) :=
      continuous_const.mul (continuous_const.div (by fun_prop) fun σ => by
        have h := hne ρ
        have : 0 < (T - ρ.1.im) ^ 2 := by positivity
        exact (add_pos_of_nonneg_of_pos (sq_nonneg _) this).ne')
    refine (intervalIntegral.norm_integral_le_of_norm_le hle
      (Eventually.of_forall fun σ hσ => by
        rw [Real.norm_eq_abs]; exact hbd ρ σ ⟨hσ.1.le, hσ.2⟩) (hcg.intervalIntegrable _ _)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    have := integral_abs_div_le (hne ρ) hδ0.le
    rw [← hσ₁] at this
    have h2 : 0 ≤ ‖mult ρ‖ * (δ ^ 2 / ‖s₁ - ρ.1‖ ^ 2) := by positivity
    calc _ ≤ ‖mult ρ‖ * (δ ^ 2 / ‖s₁ - ρ.1‖ ^ 2) * Real.pi := mul_le_mul_of_nonneg_left this h2
      _ = _ := by ring
  -- the rest
  set G := Real.log (T + 3) + 5 with hG
  set u : ℝ → ℝ := fun σ => (logDeriv riemannZeta s₁ - Ev σ).im with hu
  have hZc : ContinuousOn (fun σ : ℝ => logDeriv riemannZeta (pt T σ)) (Icc (1 / 2 : ℝ) σ₁) := by
    have := continuousOn_logDeriv_line (T := T) (S := Icc (1 / 2 : ℝ) σ₁) (c := 0)
      (fun σ hσ => by rw [add_zero]; exact hζ σ hσ)
      (fun σ _ => by rw [add_zero]; exact pt_ne_one hT0 σ)
    simpa using this
  have hEc : ContinuousOn Ev (Icc (1 / 2 : ℝ) σ₁) := by
    have hG' : ContinuousOn (fun σ : ℝ => logDeriv Gammaℝ (pt T σ)) (Icc (1 / 2 : ℝ) σ₁) :=
      fun σ hσ => ((continuousAt_logDeriv_Gammaℝ (by simp; linarith [hσ.1])).comp
        (f := fun σ : ℝ => pt T σ) (by fun_prop : Continuous fun σ : ℝ => pt T σ).continuousAt
        ).continuousWithinAt
    refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.add ?_ ?_) hG') continuousOn_const
    · exact continuousOn_const.div (by fun_prop : Continuous fun σ : ℝ => pt T σ).continuousOn
        fun σ _ => pt_ne_zero hT0 σ
    · exact continuousOn_const.div (by fun_prop : Continuous fun σ : ℝ => pt T σ - 1).continuousOn
        fun σ _ => sub_ne_zero.mpr (pt_ne_one hT0 σ)
  have iv : IntervalIntegrable val volume (1 / 2) σ₁ :=
    (Complex.continuous_im.comp_continuousOn ((hZc.sub continuousOn_const).add hEc)
      ).intervalIntegrable_of_Icc hle
  have iu : IntervalIntegrable u volume (1 / 2) σ₁ :=
    (Complex.continuous_im.comp_continuousOn (continuousOn_const.sub hEc)).intervalIntegrable_of_Icc hle
  have hsplit : ∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta (pt T σ)).im
      = (∫ σ in (1 / 2 : ℝ)..σ₁, val σ) + ∫ σ in (1 / 2 : ℝ)..σ₁, u σ := by
    rw [← intervalIntegral.integral_add iv iu]
    congr 1; funext σ
    simp only [hval, hu, Complex.add_im, Complex.sub_im]; ring
  have hub : |∫ σ in (1 / 2 : ℝ)..σ₁, u σ| ≤ (‖logDeriv riemannZeta s₁‖ + 2 + 2 * G) * δ := by
    rw [← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 2) (b := σ₁) (f := u)
      (C := ‖logDeriv riemannZeta s₁‖ + 2 + 2 * G) (fun σ hσ => by
        have hσ' := hsub hσ
        have hre' : 0 < (pt T σ).re := by simp; linarith [hσ'.1]
        have hre4 : (pt T σ).re ≤ 4 := by simp; linarith [hσ'.2]
        have hΓ := norm_logDeriv_Gammaℝ_le hre' hre4 (by simpa using hTa)
        have hΓ1 := norm_logDeriv_Gammaℝ_le (s := s₁) (by linarith) (by simp [hs₁, hσ₁]; linarith)
          (by simpa [hs₁] using hTa)
        have hs1im : s₁.im = T := by simp [hs₁]
        rw [hs1im, abs_of_pos (by linarith)] at hΓ1
        simp only [abs_of_pos (show (0:ℝ) < T by linarith), pt, Complex.add_im, Complex.ofReal_im,
          Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
          zero_add, add_zero] at hΓ
        have n1 := norm_one_div_le (w := pt T σ) (by simpa using hTa)
        have n2 := norm_one_div_le (w := pt T σ - 1) (by simpa using hTa)
        have n3 := norm_one_div_le (w := s₁) (by simpa [hs₁] using hTa)
        have n4 := norm_one_div_le (w := s₁ - 1) (by simpa [hs₁] using hTa)
        have hEn : ‖Ev σ‖ ≤ 2 + 2 * G := by
          simp only [hEv]
          have := norm_sub_le (1 / pt T σ + 1 / (pt T σ - 1) + logDeriv Gammaℝ (pt T σ))
            (1 / s₁ + 1 / (s₁ - 1) + logDeriv Gammaℝ s₁)
          have := norm_add_le (1 / pt T σ + 1 / (pt T σ - 1)) (logDeriv Gammaℝ (pt T σ))
          have := norm_add_le (1 / pt T σ) (1 / (pt T σ - 1))
          have := norm_add_le (1 / s₁ + 1 / (s₁ - 1)) (logDeriv Gammaℝ s₁)
          have := norm_add_le (1 / s₁) (1 / (s₁ - 1))
          rw [hG]; simp only [pt] at *; linarith
        rw [Real.norm_eq_abs]
        refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
        linarith)
    rw [abs_of_nonneg (by linarith)] at h
    convert h using 2
    rw [hσ₁]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  linarith
