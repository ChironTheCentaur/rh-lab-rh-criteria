/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SBMGenBase.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Sekatskii–Beltraminelli–Merlini on a general line Re s = b, 1/2 ≤ b < 1: the estimates that the
b = 1/2 proof (`BSYMono`, `BSYLower`) takes from RH, re-proved from the weaker hypothesis

  `ZeroFreeRight b`:  ζ has no zero with Re s > b.

* `re_logDeriv_xi_nonneg`: Re ξ'/ξ(s) ≥ 0 for Re s > b (every term m_ρ (σ − β)/|s − ρ|² of zeta23's
  identity `re_logDeriv_xi_eq_tsum` is ≥ 0 when β ≤ b < σ).
* `log_norm_zeta_ge`: hence Re ζ'/ζ(σ + it) ≥ −B(t) on b < σ < 1 and, for ζ(b + it) ≠ 0 and
  b ≤ σ ≤ (b + 1)/2, log|ζ(σ + it)| ≥ log|ζ(b + it)| − (σ − b) B(t) (as in `BSYMono`).
* `exists_log_norm_R_ge`: a polynomial lower bound for R(s) = (s − 1)ζ(s) on Re s ≥ b + δ. In place of
  the Littlewood-type bound `RHLogUniform` (which needs RH), compare the zero sums termwise:
  for u ∈ [b + δ, 2], (u − β)/|u + it − ρ|² ≤ (8/δ²) (2 − β)/|2 + it − ρ|², so
  Re ξ'/ξ(u + it) ≤ (8/δ²) Re ξ'/ξ(2 + it) = O(log(2 + |t|)); then Re ζ'/ζ(u + it) = O(log(2 + |t|))
  and integrating in u from σ to 2 gives −log|ζ(σ + it)| = O(log(2 + |t|)).
-/
import LeanClassics.SBM
import Zeta23.FromPNTPlus.MediumPNT

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.SBMGen

open LeanClassics.BSY Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree

/-- ζ has no zero with real part greater than `b`. -/
def ZeroFreeRight (b : ℝ) : Prop := ∀ s : ℂ, riemannZeta s = 0 → s.re ≤ b

lemma zeta_ne_zero {b : ℝ} (hH : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) : riemannZeta s ≠ 0 :=
  fun hz => absurd (hH s hz) (not_le.mpr hs)

/-- `ZeroFreeRight (1/2)` is RH. -/
theorem riemannHypothesis_iff_zeroFreeRight_half : RiemannHypothesis ↔ ZeroFreeRight (1 / 2) := by
  constructor
  · intro hRH s hz
    by_contra h
    push Not at h
    rcases eq_or_ne s 1 with rfl | hs1
    · exact riemannZeta_one_ne_zero hz
    · exact RHLindelof.zeta_ne_zero_of_RH hRH h hs1 hz
  · intro hH
    exact Psi.rh_of_no_zeros fun s hs _ => zeta_ne_zero hH hs

lemma xi_ne_zero {b : ℝ} (hH : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) : xi s ≠ 0 :=
  fun h => zeta_ne_zero hH hs ((xi_eq_zero_iff s).mp h).1

/-- **Re ξ'/ξ(s) ≥ 0 for Re s > b**, given no zeros right of `b`. -/
lemma re_logDeriv_xi_nonneg {b : ℝ} (hH : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) :
    0 ≤ (logDeriv xi s).re := by
  rw [re_logDeriv_xi_eq_tsum (xi_ne_zero hH hs)]
  refine tsum_nonneg fun ρ => ?_
  have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
  have h1 : 0 ≤ s.re - (ρ : ℂ).re := by linarith [hH _ hρ.1]
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg h1 (Complex.normSq_nonneg _))

/-- **Re ζ'/ζ(σ + it) ≥ −B(t) for b < σ < 1**, given no zeros right of `b ≥ 1/2`. -/
lemma re_logDeriv_zeta_ge {b : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) {σ : ℝ} (hσ : b < σ)
    (hσ1 : σ < 1) (t : ℝ) : -B t ≤ (logDeriv riemannZeta ((σ : ℂ) + t * I)).re := by
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hσ' : 1 / 2 < σ := by linarith
  have hs0 : 0 < s.re := by rw [hsre]; linarith
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [hs] at this; linarith
  have hζ : riemannZeta s ≠ 0 := zeta_ne_zero hH (by rw [hsre]; exact hσ)
  have hpos := re_logDeriv_xi_nonneg hH (s := s) (by rw [hsre]; exact hσ)
  rw [logDeriv_xi_eq hs0 hs1 hζ, Lfn, Zeta23.RvM.logDeriv_Gammaℝ hs0] at hpos
  simp only [add_re] at hpos
  have h1 : ((1 : ℂ) / s).re ≤ 2 := by
    rw [one_div, Complex.inv_re, Complex.normSq_apply, hsre]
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

/-- **log|ζ| almost increases right of the line Re s = b**, given no zeros right of `b`. For
ζ(b + it) ≠ 0 and b ≤ σ ≤ (b + 1)/2: log|ζ(b + it)| − (σ − b) B(t) ≤ log|ζ(σ + it)|. -/
theorem log_norm_zeta_ge {b : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1) {t : ℝ}
    (ht : riemannZeta ((b : ℂ) + t * I) ≠ 0) {σ : ℝ} (h1 : b ≤ σ) (h2 : σ ≤ (b + 1) / 2) :
    Real.log ‖riemannZeta ((b : ℂ) + t * I)‖ - (σ - b) * B t
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  set p : ℝ → ℂ := fun x => riemannZeta ((x : ℂ) + t * I) with hp
  have hne1 : ∀ x : ℝ, x ≤ (b + 1) / 2 → (x : ℂ) + t * I ≠ 1 := by
    intro x hx h; have := congrArg Complex.re h; simp at this; linarith
  have hpne : ∀ x ∈ Icc b ((b + 1) / 2), p x ≠ 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h]; simpa [hp] using ht
    · exact zeta_ne_zero hH (by simpa using h)
  have hpd : ∀ x : ℝ, x ≤ (b + 1) / 2 →
      HasDerivAt p (deriv riemannZeta ((x : ℂ) + t * I)) x := by
    intro x hx
    have h := ((differentiableAt_riemannZeta (hne1 x hx)).hasDerivAt.comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const (t * I)))
    simp only [mul_one] at h
    exact h.comp_ofReal
  set φ : ℝ → ℝ := fun x => Real.log (‖p x‖ ^ 2) / 2 + B t * x with hφ
  have hφd : ∀ x ∈ Icc b ((b + 1) / 2), HasDerivAt φ
      ((2 * inner ℝ (p x) (deriv riemannZeta ((x : ℂ) + t * I))) / ‖p x‖ ^ 2 / 2 + B t) x := by
    intro x hx
    have hsq := (hpd x hx.2).norm_sq
    have hlog := hsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hpne x hx)))
    exact (hlog.div_const 2).add ((hasDerivAt_id x).const_mul (B t) |>.congr_deriv (by simp))
  have hmono : MonotoneOn φ (Icc b ((b + 1) / 2)) := by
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
      have hl := re_logDeriv_zeta_ge hH hb hx.1 (by linarith [hx.2]) t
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
  have hmemb : b ∈ Icc b ((b + 1) / 2) := ⟨le_rfl, by linarith⟩
  have hmemσ : σ ∈ Icc b ((b + 1) / 2) := ⟨h1, h2⟩
  have hm := hmono hmemb hmemσ h1
  have hpb : p b = riemannZeta ((b : ℂ) + t * I) := rfl
  simp only [hφ, Real.log_pow, hpb] at hm
  have hpσ : p σ = riemannZeta ((σ : ℂ) + t * I) := rfl
  rw [hpσ] at hm
  push_cast at hm
  linarith

/-! ### A polynomial lower bound on Re s ≥ b + δ -/

/-- Bounds on Re L(u + it), L = Γℝ'/Γℝ + 1/s + 1/(s − 1), for 0 < u ≤ 2 and |t| ≥ 1. -/
lemma re_Lfn_bounds {u t : ℝ} (hu0 : 0 < u) (hu2 : u ≤ 2) (ht : 1 ≤ |t|) :
    Real.log (|t| / 2) / 2 - 12 ≤ (Lfn ((u : ℂ) + t * I)).re ∧
      (Lfn ((u : ℂ) + t * I)).re ≤ Real.log (|t| / 2) / 2 + 13 := by
  set s : ℂ := (u : ℂ) + t * I with hs
  have hsre : s.re = u := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hs0 : 0 < s.re := by rw [hsre]; exact hu0
  have ht2 : 1 ≤ t ^ 2 := (one_le_sq_iff_one_le_abs t).mpr ht
  rw [Lfn, Zeta23.RvM.logDeriv_Gammaℝ hs0]
  simp only [add_re]
  have e : s / 2 = ((u / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) := by
    rw [hs]; push_cast; ring
  have hd := Zeta23.StirlingVert.re_digamma_stirling' (a := u / 2) (by linarith) (by linarith)
    (t := t / 2) (by rw [abs_div, abs_two]; linarith)
  have hq : 1 / 4 ≤ (t / 2) ^ 2 := by nlinarith
  have h5 : 5 / (t / 2) ^ 2 ≤ 20 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hlog : Real.log |t / 2| = Real.log (|t| / 2) := by rw [abs_div, abs_two]
  rw [hlog] at hd
  have hpsi := abs_le.mp hd
  have hre_half : ((1 / 2 : ℂ) * Complex.digamma (s / 2)).re
      = (1 / 2) * (Complex.digamma (((u / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ))).re := by
    rw [e]; simp [Complex.mul_re]
  have hlogpi : (-(Real.log Real.pi : ℂ) / 2).re = -(Real.log Real.pi) / 2 := by simp
  have hpi0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hpi2 : Real.log Real.pi ≤ 2 := by
    rw [Real.log_le_iff_le_exp Real.pi_pos]
    have h1 := Real.add_one_le_exp (2 : ℝ)
    have h2 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [h3]; nlinarith
    linarith [Real.pi_lt_four]
  have hn : Complex.normSq s = u ^ 2 + t ^ 2 := by rw [Complex.normSq_apply, hsre, hsim]; ring
  have hn1 : Complex.normSq (s - 1) = (u - 1) ^ 2 + t ^ 2 := by
    rw [Complex.normSq_apply]; simp [hsre, hsim]; ring
  have r1 : ((1 : ℂ) / s).re = u / (u ^ 2 + t ^ 2) := by rw [one_div, Complex.inv_re, hn, hsre]
  have r2 : ((1 : ℂ) / (s - 1)).re = (u - 1) / ((u - 1) ^ 2 + t ^ 2) := by
    rw [one_div, Complex.inv_re, hn1]; simp [hsre]
  have b1 : 0 ≤ u / (u ^ 2 + t ^ 2) := div_nonneg hu0.le (by positivity)
  have b2 : u / (u ^ 2 + t ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have b3 : -1 ≤ (u - 1) / ((u - 1) ^ 2 + t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have b4 : (u - 1) / ((u - 1) ^ 2 + t ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  rw [hre_half, hlogpi, r1, r2]
  constructor <;> linarith

/-- The real inequality behind the termwise comparison: x/(x² + y²) ≤ (8/δ²) X/(X² + y²) for
δ ≤ x ≤ 2, 1 ≤ X ≤ 2, 0 < δ ≤ 1. -/
lemma ratio_le {δ x X y2 : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx1 : δ ≤ x) (hx2 : x ≤ 2)
    (hX1 : 1 ≤ X) (hX2 : X ≤ 2) (hy : 0 ≤ y2) :
    x / (x ^ 2 + y2) ≤ 8 / δ ^ 2 * (X / (X ^ 2 + y2)) := by
  have hx0 : 0 < x := by linarith
  have hp1 : 0 < x ^ 2 + y2 := by positivity
  have hp2 : 0 < X ^ 2 + y2 := by positivity
  have hX2' : X ^ 2 ≤ 4 := by nlinarith
  have k1 : x * X ^ 2 ≤ 2 * 4 := mul_le_mul hx2 hX2' (sq_nonneg X) (by norm_num)
  have k2 : δ ^ 2 * (x * X ^ 2) ≤ δ ^ 2 * (2 * 4) := mul_le_mul_of_nonneg_left k1 (sq_nonneg δ)
  have k3 : δ ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hδ.le hx1 2
  have k4 : x ^ 2 ≤ X * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) hX1
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have k5 : x * δ ^ 2 ≤ 8 * X := by nlinarith
  have k6 : x * δ ^ 2 * y2 ≤ 8 * X * y2 := mul_le_mul_of_nonneg_right k5 hy
  have key : x * (δ ^ 2 * (X ^ 2 + y2)) ≤ 8 * X * (x ^ 2 + y2) := by
    have e1 : x * (δ ^ 2 * (X ^ 2 + y2)) = δ ^ 2 * (x * X ^ 2) + x * δ ^ 2 * y2 := by ring
    have e2 : 8 * X * (x ^ 2 + y2) = 8 * (X * x ^ 2) + 8 * X * y2 := by ring
    rw [e1, e2]; linarith
  calc x / (x ^ 2 + y2) ≤ (8 * X) / (δ ^ 2 * (X ^ 2 + y2)) := by
        rw [div_le_div_iff₀ hp1 (by positivity)]; linarith
    _ = 8 / δ ^ 2 * (X / (X ^ 2 + y2)) := by field_simp

/-- Termwise comparison of the zero sums at u + it and 2 + it. -/
lemma re_logDeriv_xi_le {b δ : ℝ} (hH : ZeroFreeRight b) (hb1 : b < 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {u : ℝ} (hu : b + δ ≤ u) (hu2 : u ≤ 2) (t : ℝ) :
    (logDeriv xi ((u : ℂ) + t * I)).re ≤ 8 / δ ^ 2 * (logDeriv xi ((2 : ℂ) + t * I)).re := by
  have hs : b < ((u : ℂ) + t * I).re := by simp; linarith
  have hs2 : b < ((2 : ℂ) + t * I).re := by simp; linarith
  rw [re_logDeriv_xi_eq_tsum (xi_ne_zero hH hs), re_logDeriv_xi_eq_tsum (xi_ne_zero hH hs2),
    ← tsum_mul_left]
  refine (summable_re_one_div (xi_ne_zero hH hs)).tsum_le_tsum (fun ρ => ?_)
    ((summable_re_one_div (xi_ne_zero hH hs2)).mul_left _)
  have hρ : IsNontrivialZero (ρ : ℂ) := ρ.2
  have hβ : (ρ : ℂ).re ≤ b := hH _ hρ.1
  have hβ0 : 0 < (ρ : ℂ).re := hρ.2.1
  have hn1 : Complex.normSq ((u : ℂ) + t * I - ρ) = (u - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have hn2 : Complex.normSq ((2 : ℂ) + t * I - ρ)
      = (2 - (ρ : ℂ).re) ^ 2 + (t - (ρ : ℂ).im) ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  have hr1 : ((u : ℂ) + t * I).re = u := by simp
  have hr2 : ((2 : ℂ) + t * I).re = 2 := by simp
  rw [hn1, hn2, hr1, hr2, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact ratio_le hδ hδ1 (by linarith) (by linarith) (by linarith) (by linarith) (sq_nonneg _)

/-- **Re ζ'/ζ(u + it) = O(log(2 + |t|)) on b + δ ≤ u ≤ 2**, |t| ≥ 1, given no zeros right of `b`;
`c₂` bounds |ζ'/ζ| on the line Re s = 2. -/
lemma re_logDeriv_zeta_le {b δ c₂ : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc₂ : ∀ t : ℝ, ‖deriv riemannZeta (((2 : ℝ) : ℂ) + t * I) / riemannZeta (((2 : ℝ) : ℂ) + t * I)‖ ≤ c₂)
    {u t : ℝ} (hu : b + δ ≤ u) (hu2 : u ≤ 2) (ht : 1 ≤ |t|) :
    (logDeriv riemannZeta ((u : ℂ) + t * I)).re
      ≤ (8 / δ ^ 2 + 1) * (Real.log (2 + |t|) + 13 + c₂) := by
  set s : ℂ := (u : ℂ) + t * I with hsdef
  set s₂ : ℂ := (2 : ℂ) + t * I with hs₂def
  have hsre : s.re = u := by simp [hsdef]
  have hs₂re : s₂.re = 2 := by simp [hs₂def]
  have hs0 : 0 < s.re := by rw [hsre]; linarith
  have hs₂0 : 0 < s₂.re := by rw [hs₂re]; norm_num
  have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.im h; simp [hsdef] at this; exact ht0 this
  have hs₂1 : s₂ ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [hs₂def] at this; exact ht0 this
  have hζ : riemannZeta s ≠ 0 := zeta_ne_zero hH (by rw [hsre]; linarith)
  have hζ₂ : riemannZeta s₂ ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by rw [hs₂re]; norm_num)
  have hc := re_logDeriv_xi_le hH hb1 hδ hδ1 hu hu2 t
  rw [logDeriv_xi_eq hs0 hs1 hζ, logDeriv_xi_eq hs₂0 hs₂1 hζ₂, Complex.add_re, Complex.add_re] at hc
  obtain ⟨hL1, -⟩ := re_Lfn_bounds (by linarith) hu2 ht
  rw [← hsdef] at hL1
  have hL2 : (Lfn s₂).re ≤ Real.log (|t| / 2) / 2 + 13 := by
    have := (re_Lfn_bounds (u := 2) (by norm_num) le_rfl ht).2
    simpa [hs₂def] using this
  have hz2 : (logDeriv riemannZeta s₂).re ≤ c₂ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [logDeriv_apply]
    have := hc₂ t
    simpa [hs₂def] using this
  have hc0 : 0 ≤ c₂ := le_trans (norm_nonneg _) (hc₂ 0)
  have hlt : Real.log (|t| / 2) ≤ Real.log (2 + |t|) :=
    Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
  have hlt' : -Real.log (2 + |t|) ≤ Real.log (|t| / 2) := by
    have h1 : Real.log (1 / 2) ≤ Real.log (|t| / 2) := Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have h3 : Real.log 2 ≤ Real.log (2 + |t|) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
    linarith
  have hl0 : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hD : 0 ≤ 8 / δ ^ 2 := by positivity
  have hm : 8 / δ ^ 2 * ((Lfn s₂).re + (logDeriv riemannZeta s₂).re)
      ≤ 8 / δ ^ 2 * (Real.log (2 + |t|) + 13 + c₂) := by
    apply mul_le_mul_of_nonneg_left _ hD; linarith
  nlinarith

/-- **log|ζ(σ + it)| ≥ log|ζ(2 + it)| − (2 − σ) M(t) on b + δ ≤ σ ≤ 2**, |t| ≥ 1, given no zeros
right of `b`, with M(t) = (8/δ² + 1)(log(2 + |t|) + 13 + c₂). -/
lemma log_norm_zeta_ge_two {b δ c₂ : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hc₂ : ∀ t : ℝ, ‖deriv riemannZeta (((2 : ℝ) : ℂ) + t * I) / riemannZeta (((2 : ℝ) : ℂ) + t * I)‖ ≤ c₂)
    {σ t : ℝ} (hσ : b + δ ≤ σ) (hσ2 : σ ≤ 2) (ht : 1 ≤ |t|) :
    Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + t * I)‖
        - (2 - σ) * ((8 / δ ^ 2 + 1) * (Real.log (2 + |t|) + 13 + c₂))
      ≤ Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ := by
  set M : ℝ := (8 / δ ^ 2 + 1) * (Real.log (2 + |t|) + 13 + c₂) with hM
  set p : ℝ → ℂ := fun x => riemannZeta ((x : ℂ) + t * I) with hp
  have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
  have hne1 : ∀ x : ℝ, (x : ℂ) + t * I ≠ 1 := by
    intro x h; have := congrArg Complex.im h; simp at this; exact ht0 this
  have hpne : ∀ x ∈ Icc σ 2, p x ≠ 0 := by
    intro x hx
    exact zeta_ne_zero hH (by simp; linarith [hx.1])
  have hpd : ∀ x : ℝ, HasDerivAt p (deriv riemannZeta ((x : ℂ) + t * I)) x := by
    intro x
    have h := ((differentiableAt_riemannZeta (hne1 x)).hasDerivAt.comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const (t * I)))
    simp only [mul_one] at h
    exact h.comp_ofReal
  set φ : ℝ → ℝ := fun x => Real.log (‖p x‖ ^ 2) / 2 - M * x with hφ
  have hφd : ∀ x ∈ Icc σ 2, HasDerivAt φ
      ((2 * inner ℝ (p x) (deriv riemannZeta ((x : ℂ) + t * I))) / ‖p x‖ ^ 2 / 2 - M) x := by
    intro x hx
    have hsq := (hpd x).norm_sq
    have hlog := hsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hpne x hx)))
    exact (hlog.div_const 2).sub ((hasDerivAt_id x).const_mul M |>.congr_deriv (by simp))
  have hanti : AntitoneOn φ (Icc σ 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (hφd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hφd x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hφd x (Ioo_subset_Icc_self hx)).deriv]
      have hx' := Ioo_subset_Icc_self hx
      have hpx := hpne x hx'
      have hl := re_logDeriv_zeta_le hH hb hb1 hδ hδ1 hc₂ (u := x) (t := t) (by linarith [hx.1])
        hx.2.le ht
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
  have hmemσ : σ ∈ Icc σ 2 := ⟨le_rfl, hσ2⟩
  have hmem2 : (2 : ℝ) ∈ Icc σ 2 := ⟨hσ2, le_rfl⟩
  have hm := hanti hmemσ hmem2 hσ2
  have hp2 : p 2 = riemannZeta (((2 : ℝ) : ℂ) + t * I) := rfl
  have hpσ : p σ = riemannZeta ((σ : ℂ) + t * I) := rfl
  simp only [hφ, Real.log_pow, hp2, hpσ] at hm
  push_cast at hm ⊢
  linarith

/-- **−log|ζ(s)| ≤ K(1 + log(2 + ‖s‖)) on b + δ ≤ Re s ≤ 2, |Im s| ≥ 1**, given no zeros right of `b`. -/
lemma exists_neg_log_zeta_le_mid {b δ : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, b + δ ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      -Real.log ‖riemannZeta s‖ ≤ K * (1 + Real.log (2 + ‖s‖)) := by
  obtain ⟨c₂, hc₂0, hc₂⟩ := dlog_riemannZeta_bdd_on_vertical_lines (σ₀ := 2) (by norm_num)
  set D : ℝ := 8 / δ ^ 2 + 1 with hD
  have hD1 : 1 ≤ D := by rw [hD]; have : 0 ≤ 8 / δ ^ 2 := by positivity
                         linarith
  refine ⟨D * (2 * c₂ + 30) + 5, by positivity, fun s hσ hσ2 ht => ?_⟩
  set σ := s.re
  set t := s.im
  have hsd : s = (σ : ℂ) + t * I := (Complex.re_add_im s).symm
  have hlow := log_norm_zeta_ge_two hH hb hb1 hδ hδ1 hc₂ (σ := σ) (t := t) hσ hσ2 ht
  rw [← hsd] at hlow
  set s₂ : ℂ := ((2 : ℝ) : ℂ) + t * I with hs₂
  have hs₂re : s₂.re = 2 := by simp [hs₂]
  have h2 := neg_log_zeta_le_of_two_le (s := s₂) (by rw [hs₂re])
  have hts : |t| ≤ ‖s‖ := Complex.abs_im_le_norm s
  have hn2 : ‖s₂‖ ≤ 2 + ‖s‖ := by
    calc ‖s₂‖ ≤ |s₂.re| + |s₂.im| := Complex.norm_le_abs_re_add_abs_im _
      _ = 2 + |t| := by rw [hs₂re]; simp [hs₂]
      _ ≤ 2 + ‖s‖ := by linarith
  set X := Real.log (2 + ‖s‖) with hX
  have hX0 : 0 ≤ X := log_two_add_norm_nonneg s
  have hl2 : Real.log (2 + ‖s₂‖) ≤ Real.log 2 + X := by
    rw [hX, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith [norm_nonneg s])
  have hlt : Real.log (2 + |t|) ≤ X := Real.log_le_log (by positivity) (by linarith)
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have hσ0 : 0 ≤ 2 - σ := by linarith
  have hσ1 : 2 - σ ≤ 2 := by linarith
  have hM0 : 0 ≤ D * (Real.log (2 + |t|) + 13 + c₂) := by
    have : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    positivity
  have hMle : D * (Real.log (2 + |t|) + 13 + c₂) ≤ D * (X + 13 + c₂) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hprod : (2 - σ) * (D * (Real.log (2 + |t|) + 13 + c₂)) ≤ 2 * (D * (X + 13 + c₂)) :=
    mul_le_mul hσ1 hMle hM0 (by norm_num)
  have hDX : 2 * D ≤ D * 30 := by nlinarith
  have hDX' : 2 * D * X ≤ D * 30 * X := mul_le_mul_of_nonneg_right hDX hX0
  have hKX : 0 ≤ (D * (2 * c₂ + 30) + 5) * X := by positivity
  nlinarith

/-- R(s) = (s − 1)ζ(s) has no zero in Re s > b ≥ 1/2, given no zeros of ζ right of `b`. -/
lemma R_ne_zero {b : ℝ} (hH : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [riemannZeta₁_one]; exact one_ne_zero
  · have : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (zeta_ne_zero hH hs)

/-- On a compact rectangle b + δ ≤ Re s ≤ 2, |Im s| ≤ T, ‖(s − 1)ζ(s)‖ ≥ m > 0. -/
lemma exists_R_lower_compact {b : ℝ} (hH : ZeroFreeRight b) {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ s : ℂ, b + δ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → m ≤ ‖riemannZeta₁ s‖ := by
  set S : Set ℂ := {s | b + δ ≤ s.re} ∩ {s | s.re ≤ 2} ∩ {s | |s.im| ≤ T} with hS
  have hclosed : IsClosed S :=
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 + |b + δ| + |T|)).subset ?_
    intro s hs
    rw [Metric.mem_closedBall, dist_zero_right]
    have hs1 : b + δ ≤ s.re := hs.1.1
    have hs2 : s.re ≤ 2 := hs.1.2
    have h1 : |s.re| ≤ 2 + |b + δ| := by
      rw [abs_le]; constructor
      · have := neg_abs_le (b + δ); linarith
      · linarith [abs_nonneg (b + δ)]
    have h2 : |s.im| ≤ |T| := hs.2.trans (le_abs_self T)
    linarith [Complex.norm_le_abs_re_add_abs_im s]
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun s h1 h2 h3 => ?_⟩
    have : s ∈ S := ⟨⟨h1, h2⟩, h3⟩
    rw [he] at this; exact absurd this (Set.notMem_empty s)
  obtain ⟨s₀, hs₀, hmin⟩ := hcpt.exists_isMinOn hne
    (differentiable_riemannZeta₁.continuous.norm.continuousOn)
  have h0 : b + δ ≤ s₀.re := hs₀.1.1
  refine ⟨‖riemannZeta₁ s₀‖, norm_pos_iff.mpr (R_ne_zero hH (by linarith)),
    fun s h1 h2 h3 => hmin ⟨⟨h1, h2⟩, h3⟩⟩

/-- **A polynomial lower bound for (s − 1)ζ(s) on Re s ≥ b + δ**, given no zeros right of `b`. -/
theorem exists_log_norm_R_ge {b δ : ℝ} (hH : ZeroFreeRight b) (hb : 1 / 2 ≤ b) (hb1 : b < 1)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, b + δ ≤ s.re →
      -K - K * Real.log (2 + ‖s‖) ≤ Real.log ‖riemannZeta₁ s‖ := by
  obtain ⟨K₃, hK₃, hmid⟩ := exists_neg_log_zeta_le_mid hH hb hb1 hδ hδ1
  obtain ⟨m, hm, hcpt⟩ := exists_R_lower_compact hH hδ 1
  refine ⟨K₃ + |Real.log m| + 4, by positivity, fun s hs => ?_⟩
  have hl := log_two_add_norm_nonneg s
  set K := K₃ + |Real.log m| + 4 with hK
  have hlm := neg_abs_le (Real.log m)
  have hm0 := abs_nonneg (Real.log m)
  have hKl : (1 : ℝ) * Real.log (2 + ‖s‖) ≤ K * Real.log (2 + ‖s‖) := by
    apply mul_le_mul_of_nonneg_right _ hl; rw [hK]; linarith
  have hK3l : K₃ * Real.log (2 + ‖s‖) ≤ K * Real.log (2 + ‖s‖) := by
    apply mul_le_mul_of_nonneg_right _ hl; rw [hK]; linarith
  -- where ‖s − 1‖ ≥ 1, log‖R s‖ ≥ log‖ζ s‖
  have hsplit : ∀ c : ℝ, 1 ≤ ‖s - 1‖ → riemannZeta s ≠ 0 →
      -Real.log ‖riemannZeta s‖ ≤ c → -c ≤ Real.log ‖riemannZeta₁ s‖ := by
    intro c h1 hz hc
    have hs1 : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at h1; linarith
    rw [log_norm_R_eq hs1 hz]
    have := Real.log_nonneg h1
    linarith
  rcases le_or_gt 2 s.re with hre | hre
  · have h1 : 1 ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1); simp at this
      rw [abs_of_pos (by linarith)] at this; linarith
    have := hsplit _ h1 (riemannZeta_ne_zero_of_one_le_re (by linarith))
      (neg_log_zeta_le_of_two_le hre)
    linarith
  rcases le_or_gt |s.im| 1 with him | him
  · have := Real.log_le_log hm (hcpt s hs hre.le him)
    linarith
  · have h1 : 1 ≤ ‖s - 1‖ := by
      have := norm_sub_one_ge_im s; linarith
    have hz : riemannZeta s ≠ 0 := zeta_ne_zero hH (by linarith)
    have := hsplit _ h1 hz (hmid s hs hre.le him.le)
    nlinarith

end LeanClassics.SBMGen
