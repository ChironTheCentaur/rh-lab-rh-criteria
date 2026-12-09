/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BSYJensen.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
The Balazard–Saias–Yor criterion, Jensen form at every radius below 1.

Balazard, Saias and Yor (*Notes sur la fonction ζ de Riemann, 2*, Adv. Math. 143 (1999)) prove
  (1/2π) ∫_{Re s = 1/2} log|ζ(s)| / |s|² |ds| = ∑_{Re ρ > 1/2} log |ρ / (1 − ρ)|,
so RH holds iff the integral vanishes. Their proof is Jensen's formula on the unit disc for
  g(z) = (s − 1) ζ(s),   s = 1 / (1 − z),
since z ↦ 1/(1 − z) maps the open unit disc onto Re s > 1/2, 0 to 1 (where (s − 1)ζ(s) = 1), and
the unit circle minus {1} onto the line Re s = 1/2.

This file proves the radius-r form (r < 1), with Mathlib's Jensen formula
`AnalyticOnNhd.circleAverage_log_norm`:
  circleAverage (log‖g‖) 0 r = ∑ᶠ u, divisor g (closedBall 0 r) u · log (r / ‖u‖),
and the criterion RH ⇔ circleAverage (log‖g‖) 0 r = 0 for every 0 < r < 1.
The boundary case r = 1, which is the integral over the critical line, is `LeanClassics.BSY.Boundary`.
-/
import LeanClassics.PsiCriterion
import LeanClassics.RHLindelof

open Complex Real Set Filter Metric MeromorphicOn

noncomputable section

namespace LeanClassics.BSY

/-- The map z ↦ s = 1/(1 − z), from the unit disc onto Re s > 1/2. -/
def toS (z : ℂ) : ℂ := (1 - z)⁻¹

/-- g(z) = (s − 1) ζ(s) at s = 1/(1 − z), completed at s = 1 (Mathlib's `riemannZeta₁`). -/
def g (z : ℂ) : ℂ := riemannZeta₁ (toS z)

lemma toS_zero : toS 0 = 1 := by simp [toS]

lemma g_zero : g 0 = 1 := by simp [g, toS_zero]

lemma one_sub_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this, norm_one] at hz
  exact lt_irrefl _ hz

/-- The disc maps into the half-plane Re s > 1/2. -/
lemma half_lt_re_toS {z : ℂ} (hz : ‖z‖ < 1) : 1 / 2 < (toS z).re := by
  have hne := one_sub_ne_zero hz
  have hpos : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hne
  have hz2 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  rw [toS, Complex.inv_re, Complex.normSq_apply] at *
  simp only [sub_re, one_re, sub_im, one_im] at *
  rw [lt_div_iff₀ (by simpa [Complex.normSq_apply] using hpos)]
  nlinarith

/-- Every point of Re s > 1/2 is `toS` of a point of the open disc. -/
lemma exists_toS {s : ℂ} (hs : 1 / 2 < s.re) : ‖1 - s⁻¹‖ < 1 ∧ toS (1 - s⁻¹) = s := by
  have hs0 : s ≠ 0 := by
    intro h; rw [h, zero_re] at hs; norm_num at hs
  refine ⟨?_, by simp [toS]⟩
  -- ‖1 − 1/s‖ = ‖s − 1‖/‖s‖ and ‖s − 1‖ < ‖s‖ when Re s > 1/2
  have hn : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have h1 : 1 - s⁻¹ = (s - 1) / s := by field_simp
  rw [h1, norm_div, div_lt_one hn]
  have key : ‖s - 1‖ ^ 2 < ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, one_re, sub_im, one_im]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key

lemma differentiableAt_g {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ g z := by
  have h : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold g toS
  exact differentiable_riemannZeta₁.differentiableAt.comp z
    ((differentiableAt_const _).sub differentiableAt_id |>.inv h)

lemma analyticOnNhd_g {r : ℝ} (hr0 : 0 < r) (hr : r < 1) : AnalyticOnNhd ℂ g (closedBall 0 |r|) := by
  have hopen : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have hd : DifferentiableOn ℂ g (ball 0 1) := fun z hz =>
    (differentiableAt_g (by
      rintro rfl; simp at hz)).differentiableWithinAt
  intro z hz
  apply hd.analyticAt (hopen.mem_nhds _)
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball, dist_zero_right]
  rw [abs_of_pos hr0] at hz; linarith

lemma g_eq {z : ℂ} (h : toS z ≠ 1) : g z = (toS z - 1) * riemannZeta (toS z) := by
  unfold g
  rw [riemannZeta_eq_inv_sub_mul h, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h), one_mul]

/-- **Jensen's formula for g at radius r < 1.** The sum runs over the zeros `u` of g in the closed
disc of radius r (with multiplicity), i.e. over the zeros ρ = 1/(1 − u) of ζ with Re ρ > 1/2 inside the
corresponding disc of the s-plane. -/
theorem circleAverage_log_norm_g {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    circleAverage (fun z => Real.log ‖g z‖) 0 r
      = ∑ᶠ u, divisor g (closedBall 0 |r|) u * Real.log (r * ‖u‖⁻¹) := by
  have h := (analyticOnNhd_g hr0 hr1).circleAverage_log_norm hr0.ne' (by rw [g_zero]; exact one_ne_zero)
  rw [h, g_zero, norm_one, Real.log_one, add_zero]
  simp

/-- **Jensen lower bound.** If `S` is a finite set of zeros of g in the disc of radius r < 1, then
∑_{a ∈ S} log(r/‖a‖) ≤ circleAverage (log‖g‖) 0 r. -/
theorem sum_log_le_circleAverage {S : Finset ℂ} (hS : ∀ a ∈ S, g a = 0) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (hSr : ∀ a ∈ S, ‖a‖ < r) :
    ∑ a ∈ S, Real.log (r * ‖a‖⁻¹) ≤ circleAverage (fun z => Real.log ‖g z‖) 0 r := by
  rw [circleAverage_log_norm_g hr0 hr1]
  set CB := closedBall (0 : ℂ) |r|
  have hAn := analyticOnNhd_g hr0 hr1
  have hfin := (divisor g CB).finiteSupport (isCompact_closedBall 0 |r|)
  have h0CB : (0 : ℂ) ∈ CB := by simp [CB]
  have hmemCB : ∀ a, ‖a‖ ≤ r → a ∈ CB := fun a ha => by
    rw [mem_closedBall, dist_zero_right, abs_of_pos hr0]; exact ha
  have hterm_nonneg : ∀ u, 0 ≤ (divisor g CB u : ℝ) * Real.log (r * ‖u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ CB
    · have hd : (0 : ℝ) ≤ divisor g CB u := by exact_mod_cast hAn.divisor_nonneg u
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · apply mul_nonneg hd
        apply Real.log_nonneg
        rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hu
        rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hu0)]
        exact hu
    · simp [hu]
  -- the divisor at a zero of the disc is at least 1
  have hda : ∀ a ∈ S, (1 : ℝ) ≤ divisor g CB a := by
    intro a ha
    have haCB := hmemCB a (hSr a ha).le
    have hAa : AnalyticAt ℂ g a := hAn a haCB
    have hne0 : analyticOrderAt g a ≠ 0 := hAa.analyticOrderAt_ne_zero.mpr (hS a ha)
    have hneTop : analyticOrderAt g a ≠ ⊤ :=
      hAn.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 |r|).isPreconnected
        h0CB haCB ((hAn 0 h0CB).analyticOrderAt_eq_zero.mpr (by rw [g_zero]; exact one_ne_zero)
          ▸ ENat.zero_ne_top)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hneTop
    rw [hAn.divisor_apply haCB, ← hn]
    have hn0 : n ≠ 0 := by rintro rfl; exact hne0 hn.symm
    simp only [ENat.map_natCast, WithTop.untop₀_coe, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hsupp : (Function.support fun u => (divisor g CB u : ℝ) * Real.log (r * ‖u‖⁻¹)) ⊆
      hfin.toFinset := by
    intro u hu
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; apply hu; simp [h0]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsub : S ⊆ hfin.toFinset := by
    intro a ha
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; have := hda a ha; rw [h0] at this; norm_num at this
  calc ∑ a ∈ S, Real.log (r * ‖a‖⁻¹)
      ≤ ∑ a ∈ S, (divisor g CB a : ℝ) * Real.log (r * ‖a‖⁻¹) := by
        apply Finset.sum_le_sum
        intro a ha
        have hlog : 0 ≤ Real.log (r * ‖a‖⁻¹) := by
          rcases eq_or_ne a 0 with rfl | ha0
          · simp
          · apply Real.log_nonneg
            rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr ha0)]; exact (hSr a ha).le
        nlinarith [hda a ha]
    _ ≤ ∑ u ∈ hfin.toFinset, (divisor g CB u : ℝ) * Real.log (r * ‖u‖⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hterm_nonneg u)

/-- **Balazard–Saias–Yor criterion, Jensen form.** RH holds iff the circle average of log‖g‖ vanishes
on every circle |z| = r with 0 < r < 1. -/
theorem riemannHypothesis_iff_circleAverage_eq_zero :
    RiemannHypothesis ↔
      ∀ r : ℝ, 0 < r → r < 1 → circleAverage (fun z => Real.log ‖g z‖) 0 r = 0 := by
  constructor
  · intro hRH r hr0 hr1
    have hnz : ∀ u ∈ closedBall (0 : ℂ) |r|, g u ≠ 0 := by
      intro u hu
      rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hu
      have hu1 : ‖u‖ < 1 := lt_of_le_of_lt hu hr1
      by_cases h1 : toS u = 1
      · rw [g, h1, riemannZeta₁_one]; exact one_ne_zero
      · rw [g_eq h1]
        exact mul_ne_zero (sub_ne_zero.mpr h1)
          (RHLindelof.zeta_ne_zero_of_RH hRH (half_lt_re_toS hu1) h1)
    rw [(analyticOnNhd_g hr0 hr1).circleAverage_log_norm_of_ne_zero hnz, g_zero, norm_one,
      Real.log_one]
  · intro h
    apply Psi.rh_of_no_zeros
    intro s hs hs1 hz
    obtain ⟨ha1, hsa⟩ := exists_toS hs
    set a : ℂ := 1 - s⁻¹ with ha
    have hga : g a = 0 := by
      rw [g_eq (by rw [hsa]; exact hs1), hsa, hz, mul_zero]
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, toS_zero] at hsa; exact hs1 hsa.symm
    have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    set r : ℝ := (‖a‖ + 1) / 2 with hr
    have hr0 : 0 < r := by positivity
    have hr1 : r < 1 := by rw [hr]; linarith
    have har : ‖a‖ < r := by rw [hr]; linarith
    have hJ := sum_log_le_circleAverage (S := {a}) (by simpa using hga) hr0 hr1 (by simpa using har)
    rw [h r hr0 hr1, Finset.sum_singleton] at hJ
    have hlog : 0 < Real.log (r * ‖a‖⁻¹) := by
      apply Real.log_pos
      rw [← div_eq_mul_inv, one_lt_div hapos]; exact har
    linarith

end LeanClassics.BSY
