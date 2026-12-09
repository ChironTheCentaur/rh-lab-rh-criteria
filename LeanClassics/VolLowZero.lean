/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolLowZero.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.RealZeros

/-
Volchkov's criterion, converse: **ζ has no zeros with 1/2 ≤ σ < 1 and t² ≤ 1/12**.

From the Euler–Maclaurin form ζ(s) = 1/2 + 1/(s − 1) + J(s), |J(s)| ≤ |s|/(2σ) (as in `RealZeros`):
a zero would force 1/|s − 1| ≤ 1/2 + |s|, false since |s − 1|² ≤ 1/3 and |s|² ≤ 13/12.
-/

open Complex MeasureTheory Set

namespace LeanClassics.Volchkov.LowZero

open LeanClassics.RealZeros

lemma integral_term_bound_c {s : ℂ} (h0 : 0 < s.re) :
    ‖s * ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖ ≤ ‖s‖ * (1 / 2 * (1 / s.re)) := by
  have ha : -s.re - 1 < -1 := by linarith
  have hint : ∫ x in Ioi (1 : ℝ), x ^ (-s.re - 1) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt ha one_pos]
    simp
  have hbound : ∀ᵐ x : ℝ ∂(volume.restrict (Ioi (1 : ℝ))),
      ‖((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))‖ ≤ 1 / 2 * x ^ (-s.re - 1) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    have hx0 : (0 : ℝ) < x := lt_trans one_pos hx
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have : (-(s + 1)).re = -s.re - 1 := by simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (frac_bound x) (Real.rpow_nonneg hx0.le _)
  have hI := norm_integral_le_of_norm_le
    ((integrableOn_Ioi_rpow_of_lt ha one_pos).const_mul (1 / 2)) hbound
  rw [integral_const_mul, hint] at hI
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hI (norm_nonneg _)

/-- ζ has no zeros with `1/2 ≤ σ < 1` and `t² ≤ 1/12`. -/
theorem riemannZeta_ne_zero_low {s : ℂ} (h0 : 1 / 2 ≤ s.re) (h1 : s.re < 1) (ht : s.im ^ 2 ≤ 1 / 12) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hpos : 0 < s.re := by linarith
  have hne : s ≠ 1 := by intro h; rw [h] at h1; simp at h1
  have hs0 : s ≠ 0 := by intro h; rw [h] at hpos; simp at hpos
  rw [← Zeta0EqZeta (N := 1) one_pos hpos hne, riemannZeta0_apply] at hz
  have hsum : (∑ n ∈ Finset.range (1 + 1), 1 / (n : ℂ) ^ s) = 1 := by
    simp [Finset.sum_range_succ, Complex.zero_cpow hs0]
  set J := s * ∫ x in Ioi ((1 : ℕ) : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) with hJdef
  have hJ : ‖J‖ ≤ ‖s‖ := by
    have := integral_term_bound_c hpos
    simp only [Nat.cast_one] at hJdef
    rw [hJdef]
    refine this.trans ?_
    have : 1 / 2 * (1 / s.re) ≤ 1 := by
      rw [show 1 / 2 * (1 / s.re) = 1 / (2 * s.re) by ring, div_le_one (by linarith)]; linarith
    calc ‖s‖ * (1 / 2 * (1 / s.re)) ≤ ‖s‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = ‖s‖ := mul_one _
  rw [hsum] at hz
  simp only [Nat.cast_one, Complex.one_cpow] at hz
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  -- 1/(1 - s) = 1/2 + J
  have key : (1 : ℂ) / (1 - s) = 1 / 2 + J := by
    have : (1 : ℂ) + (-1 / (1 - s) + -1 / 2 + J) = 0 := hz
    have e : (1 : ℂ) / (1 - s) = -(-1 / (1 - s)) := by ring
    rw [e]; linear_combination -this
  have hn1 : ‖(1 : ℂ) - s‖ ^ 2 ≤ 1 / 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    nlinarith
  have hns : ‖s‖ ^ 2 ≤ 13 / 12 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  have ha : ‖(1 : ℂ) - s‖ ≤ 0.58 := by nlinarith [norm_nonneg ((1 : ℂ) - s)]
  have hb : ‖s‖ ≤ 1.05 := by nlinarith [norm_nonneg s]
  have hapos : 0 < ‖(1 : ℂ) - s‖ := norm_pos_iff.mpr h1s
  have h2 : 1 / ‖(1 : ℂ) - s‖ ≤ 1 / 2 + ‖s‖ := by
    have := congrArg norm key
    rw [norm_div, norm_one] at this
    rw [this]
    refine (norm_add_le _ _).trans ?_
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    linarith
  rw [div_le_iff₀ hapos] at h2
  nlinarith

end LeanClassics.Volchkov.LowZero
