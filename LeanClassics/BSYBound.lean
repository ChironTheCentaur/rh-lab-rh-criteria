/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BSYBound.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
A polynomial bound for (s − 1)ζ(s) on Re s ≥ 1/2, and the resulting majorant for log‖g‖ near the
unit circle (Balazard–Saias–Yor criterion, boundary step).

From PNT+'s Euler–Maclaurin formula with N = 1 (vendored in zeta23, `Zeta0EqZeta`):
  ζ(s) = 1/2 + 1/(s − 1) + s ∫_1^∞ (⌊x⌋ + 1/2 − x) x^{−s−1} dx,   Re s > 0, s ≠ 1,
with the integral bounded by 1/Re s (`ZetaBnd_aux1b`). Hence ‖(s − 1)ζ(s)‖ ≤ 4(1 + ‖s‖)² for
Re s ≥ 1/2, and for |w| = 1, w ≠ 1, 0 < r ≤ 1:
  log‖g(rw)‖ ≤ log 64 − 2 log‖w − 1‖.
-/
import LeanClassics.BSYLine
import Zeta23.FromPNTPlus.ZetaBounds

open Complex Real Set Filter Metric

noncomputable section

namespace LeanClassics.BSY

/-- ‖(s − 1)ζ(s)‖ ≤ 4(1 + ‖s‖)² on Re s ≥ 1/2. -/
theorem norm_riemannZeta₁_le {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖riemannZeta₁ s‖ ≤ 4 * (1 + ‖s‖) ^ 2 := by
  have hn : 0 ≤ ‖s‖ := norm_nonneg s
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [riemannZeta₁_one, norm_one]; nlinarith
  have hσ : 0 < s.re := by linarith
  have hs0 : s ≠ 0 := by rintro rfl; simp at hσ
  have hz := Zeta0EqZeta (N := 1) one_pos hσ hs1
  set J : ℂ := ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1) with hJ
  have hJb : ‖J‖ ≤ 2 := by
    have h := ZetaBnd_aux1b 1 le_rfl (t := s.im) hσ
    rw [Complex.re_add_im s] at h
    have : ((1 : ℕ) : ℝ) ^ (-s.re) / s.re ≤ 2 := by
      rw [Nat.cast_one, Real.one_rpow, div_le_iff₀ hσ]; linarith
    exact h.trans this
  have hzeta : riemannZeta s = 1 / 2 + (s - 1)⁻¹ + s * J := by
    rw [← hz, riemannZeta0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Complex.one_cpow, zero_add]
    rw [Complex.zero_cpow hs0]
    have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    rw [hJ]
    field_simp
    ring_nf
  have hrz : riemannZeta₁ s = (s - 1) / 2 + 1 + (s - 1) * s * J := by
    have h := riemannZeta_eq_inv_sub_mul hs1
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hs1', one_mul]
    rw [this, hzeta]
    field_simp
  rw [hrz]
  have hm : ‖s - 1‖ ≤ 1 + ‖s‖ := by
    calc ‖s - 1‖ ≤ ‖s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + ‖s‖ := by rw [norm_one]; ring
  calc ‖(s - 1) / 2 + 1 + (s - 1) * s * J‖
      ≤ ‖s - 1‖ / 2 + 1 + ‖s - 1‖ * ‖s‖ * 2 := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ((norm_add_le _ _).trans (by simp)) ?_
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left hJb (by positivity)
    _ ≤ 4 * (1 + ‖s‖) ^ 2 := by
        have h1 : ‖s - 1‖ * ‖s‖ ≤ (1 + ‖s‖) * (1 + ‖s‖) :=
          mul_le_mul hm (by linarith) hn (by linarith)
        nlinarith [norm_nonneg (s - 1)]

/-- The closed disc minus {1} maps into Re s ≥ 1/2. -/
lemma half_le_re_toS {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) : 1 / 2 ≤ (toS z).re := by
  have hne : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hpos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hne
  have hz2 : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  rw [toS, Complex.inv_re, Complex.normSq_apply] at *
  simp only [sub_re, one_re, sub_im, one_im] at *
  rw [le_div_iff₀ (by simpa [Complex.normSq_apply] using hpos)]
  nlinarith

/-- ‖1 − w‖ ≤ 2‖1 − rw‖ for ‖w‖ = 1 and 0 ≤ r ≤ 1. -/
lemma norm_one_sub_le {w : ℂ} (hw : ‖w‖ = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖1 - w‖ ≤ 2 * ‖1 - (r : ℂ) * w‖ := by
  have h1 : ‖1 - w‖ ≤ ‖1 - (r : ℂ) * w‖ + ‖(r : ℂ) * w - w‖ := by
    calc ‖1 - w‖ = ‖(1 - (r : ℂ) * w) + ((r : ℂ) * w - w)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖(r : ℂ) * w - w‖ = 1 - r := by
    rw [show (r : ℂ) * w - w = ((r - 1 : ℝ) : ℂ) * w by push_cast; ring, norm_mul, hw, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  have h3 : 1 - r ≤ ‖1 - (r : ℂ) * w‖ := by
    have := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * w)
    rw [norm_one, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0] at this
    exact this
  linarith

/-- The majorant on the unit circle: M(w) = log 64 − 2 log‖w − 1‖. -/
def M (w : ℂ) : ℝ := Real.log 64 - 2 * Real.log ‖w - 1‖

/-- **The majorant.** For ‖w‖ = 1, w ≠ 1 and 0 < r ≤ 1: log‖g(rw)‖ ≤ M(w). -/
theorem log_norm_g_le {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.log ‖g ((r : ℂ) * w)‖ ≤ M w := by
  set z : ℂ := (r : ℂ) * w with hzdef
  have hzn : ‖z‖ = r := by rw [hzdef, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr0]
  have hz1 : z ≠ 1 := by
    intro h
    rcases lt_or_eq_of_le hr1 with hlt | heq
    · have := congrArg norm h; rw [hzn, norm_one] at this; linarith
    · apply hw1; rw [hzdef, heq] at h; simpa using h
  have hx : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
  have hx2 : ‖1 - w‖ ≤ 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hw]; norm_num
  have hd : ‖1 - w‖ ≤ 2 * ‖1 - z‖ := norm_one_sub_le hw hr0.le hr1
  have hd0 : 0 < ‖1 - z‖ := by linarith
  have hS : ‖toS z‖ ≤ 2 / ‖1 - w‖ := by
    rw [toS, norm_inv, inv_eq_one_div, div_le_div_iff₀ hd0 hx]; linarith
  have hB := norm_riemannZeta₁_le (half_le_re_toS (by rw [hzn]; exact hr1) hz1)
  have hB' : ‖g z‖ ≤ 64 / ‖1 - w‖ ^ 2 := by
    refine hB.trans ?_
    have : 1 + ‖toS z‖ ≤ 4 / ‖1 - w‖ := by
      have : 1 ≤ 2 / ‖1 - w‖ := by rw [le_div_iff₀ hx]; linarith
      calc 1 + ‖toS z‖ ≤ 2 / ‖1 - w‖ + 2 / ‖1 - w‖ := add_le_add this hS
        _ = 4 / ‖1 - w‖ := by ring
    calc 4 * (1 + ‖toS z‖) ^ 2 ≤ 4 * (4 / ‖1 - w‖) ^ 2 := by gcongr
      _ = 64 / ‖1 - w‖ ^ 2 := by ring
  have hM : M w = Real.log (64 / ‖1 - w‖ ^ 2) := by
    rw [M, Real.log_div (by norm_num) (by positivity), Real.log_pow, norm_sub_rev]
    push_cast; ring
  rw [hM]
  rcases eq_or_ne (g z) 0 with h0 | h0
  · rw [h0, norm_zero, Real.log_zero]
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · exact Real.log_le_log (norm_pos_iff.mpr h0) hB'

lemma circleIntegrable_M : CircleIntegrable M 0 1 := by
  unfold M
  exact (circleIntegrable_const _ _ _).sub
    ((circleIntegrable_log_norm_sub_const (a := (1 : ℂ)) (c := 0) 1).const_mul 2)

end LeanClassics.BSY
