/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SBMDisc.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Merlini's criterion (Sekatskii–Beltraminelli–Merlini, Theorems 2 and 3 at b = 1/2), the disc side.

For c > 0 and δ ≥ 0 the affine map A(s) = 1/2 + δ + c (s − 1/2) takes the half-plane Re s > 1/2 onto
Re s > 1/2 + δ and the line Re s = 1/2 + it onto 1/2 + δ + ict. Composed with `BSY.toS`, the disc
z ↦ s = 1/(1 − z) is sent onto Re s > 1/2 + δ with 0 ↦ 1/2 + δ + c/2, and the Balazard–Saias–Yor
argument runs for
  G_{c,δ}(z) = R(A(toS z)),   R(s) = (s − 1)ζ(s) (`riemannZeta₁`),
in place of g = R ∘ toS (the case c = 1, δ = 0):

* `circleIntegrable_and_le_G` (unconditional, Jensen + Fatou): for a finite set S of zeros of G_{c,0}
  in the open disc, log‖G‖ is circle integrable on |w| = 1 and
    log‖R(1/2 + c/2)‖ + ∑_{a ∈ S} log ‖a‖⁻¹ ≤ circleAverage (log‖G_{c,0}‖) 0 1;
* `circleAverage_log_norm_G` (under RH, δ > 0): circleAverage (log‖G_{c,δ}‖) 0 1 = log‖R(1/2 + δ + c/2)‖
  (mean value property at radius r < 1 and dominated convergence r → 1, majorant from
  `BSY.norm_riemannZeta₁_le` above and `BSY.exists_log_norm_R_ge` below).
-/
import LeanClassics.BSYIff
import LeanClassics.RealZeros

open Complex Real Set Filter Metric MeasureTheory Topology MeromorphicOn

noncomputable section

namespace LeanClassics.SBM

open LeanClassics.BSY

/-- A(s) = 1/2 + δ + c (s − 1/2). -/
def A (c δ : ℝ) (s : ℂ) : ℂ := 1 / 2 + δ + c * (s - 1 / 2)

/-- G_{c,δ}(z) = R(A(1/(1 − z))), R = `riemannZeta₁`. -/
def G (c δ : ℝ) (z : ℂ) : ℂ := riemannZeta₁ (A c δ (toS z))

lemma re_A (c δ : ℝ) (s : ℂ) : (A c δ s).re = 1 / 2 + δ + c * (s.re - 1 / 2) := by
  simp [A]

lemma A_one (c δ : ℝ) : A c δ 1 = ((1 / 2 + δ + c / 2 : ℝ) : ℂ) := by
  rw [A]; push_cast; ring

lemma A_line (c δ t : ℝ) : A c δ (1 / 2 + (t : ℂ) * I) = 1 / 2 + ((c * t : ℝ) : ℂ) * I + δ := by
  rw [A]; push_cast; ring

lemma A_line₀ (c t : ℝ) : A c 0 (1 / 2 + (t : ℂ) * I) = 1 / 2 + ((c * t : ℝ) : ℂ) * I := by
  rw [A]; push_cast; ring

lemma G_zero (c δ : ℝ) : G c δ 0 = riemannZeta₁ ((1 / 2 + δ + c / 2 : ℝ) : ℂ) := by
  rw [G, toS_zero, A_one]

lemma differentiable_A (c δ : ℝ) : Differentiable ℂ (A c δ) := by
  unfold A; fun_prop

lemma differentiableAt_toS {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ toS z := by
  have h : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  unfold toS
  exact ((differentiableAt_const _).sub differentiableAt_id).inv h

lemma differentiableAt_G (c δ : ℝ) {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ (G c δ) z :=
  differentiable_riemannZeta₁.differentiableAt.comp z
    ((differentiable_A c δ).differentiableAt.comp z (differentiableAt_toS hz))

lemma measurable_G (c δ : ℝ) : Measurable (G c δ) :=
  differentiable_riemannZeta₁.continuous.measurable.comp
    ((differentiable_A c δ).continuous.measurable.comp ((measurable_const.sub measurable_id).inv))

lemma re_A_toS_ge {c δ : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    1 / 2 + δ ≤ (A c δ (toS z)).re := by
  rw [re_A]
  have := half_le_re_toS hz hz1
  have : 0 ≤ c * ((toS z).re - 1 / 2) := mul_nonneg hc.le (by linarith)
  linarith

lemma re_A_toS_gt {c δ : ℝ} (hc : 0 < c) {z : ℂ} (hz : ‖z‖ < 1) :
    1 / 2 + δ < (A c δ (toS z)).re := by
  rw [re_A]
  have := half_lt_re_toS hz
  have : 0 < c * ((toS z).re - 1 / 2) := mul_pos hc (by linarith)
  linarith

lemma norm_A_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) (s : ℂ) :
    ‖A c δ s‖ ≤ 1 / 2 + δ + c / 2 + c * ‖s‖ := by
  unfold A
  have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h2 : ‖(δ : ℂ)‖ = δ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
  have h3 : ‖(c : ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  have h4 : ‖s - 1 / 2‖ ≤ ‖s‖ + 1 / 2 := by
    calc ‖s - 1 / 2‖ ≤ ‖s‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
      _ = ‖s‖ + 1 / 2 := by rw [h1]
  calc ‖1 / 2 + (δ : ℂ) + c * (s - 1 / 2)‖
      ≤ ‖(1 / 2 : ℂ) + δ‖ + ‖(c : ℂ) * (s - 1 / 2)‖ := norm_add_le _ _
    _ ≤ ‖(1 / 2 : ℂ)‖ + ‖(δ : ℂ)‖ + ‖(c : ℂ) * (s - 1 / 2)‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ 1 / 2 + δ + c * (‖s‖ + 1 / 2) := by
        rw [h1, h2, norm_mul, h3]; gcongr
    _ = 1 / 2 + δ + c / 2 + c * ‖s‖ := by ring

/-- R(x) ≠ 0 for real x > 1/2, unconditionally. -/
lemma R_real_ne_zero {x : ℝ} (hx : 1 / 2 < x) : riemannZeta₁ (x : ℂ) ≠ 0 := by
  rcases eq_or_ne x 1 with rfl | hx1
  · simp [riemannZeta₁_one]
  have hx1' : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
  have hz : riemannZeta (x : ℂ) ≠ 0 := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · exact RealZeros.riemannZeta_ne_zero_of_mem_Ioo (by linarith) h
    · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  have : riemannZeta₁ (x : ℂ) = ((x : ℂ) - 1) * riemannZeta (x : ℂ) := by
    rw [riemannZeta_eq_inv_sub_mul hx1', ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hx1'),
      one_mul]
  rw [this]
  exact mul_ne_zero (sub_ne_zero.mpr hx1') hz

lemma G_zero_ne_zero {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) : G c δ 0 ≠ 0 := by
  rw [G_zero]; exact R_real_ne_zero (by linarith)

/-! ### The majorants -/

/-- The common geometry: for ‖w‖ = 1, w ≠ 1, 0 < r ≤ 1, the point s' = A(toS(rw)) has
Re s' ≥ 1/2 + δ and ‖s'‖ ≤ 1/2 + δ + c/2 + c · (2/‖1 − w‖). -/
lemma geom {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 / 2 + δ ≤ (A c δ (toS ((r : ℂ) * w))).re ∧
      ‖A c δ (toS ((r : ℂ) * w))‖ ≤ 1 / 2 + δ + c / 2 + c * (2 / ‖1 - w‖) := by
  set z : ℂ := (r : ℂ) * w with hzdef
  have hzn : ‖z‖ = r := by rw [hzdef, norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr0]
  have hz1 : z ≠ 1 := by
    intro h
    rcases lt_or_eq_of_le hr1 with hlt | heq
    · have := congrArg norm h; rw [hzn, norm_one] at this; linarith
    · apply hw1; rw [hzdef, heq] at h; simpa using h
  have hx : 0 < ‖1 - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
  have hd : ‖1 - w‖ ≤ 2 * ‖1 - z‖ := norm_one_sub_le hw hr0.le hr1
  have hd0 : 0 < ‖1 - z‖ := by linarith
  have hS : ‖toS z‖ ≤ 2 / ‖1 - w‖ := by
    rw [toS, norm_inv, inv_eq_one_div, div_le_div_iff₀ hd0 hx]; linarith
  refine ⟨re_A_toS_ge hc (by rw [hzn]; exact hr1) hz1, ?_⟩
  calc ‖A c δ (toS z)‖ ≤ 1 / 2 + δ + c / 2 + c * ‖toS z‖ := norm_A_le hc hδ _
    _ ≤ 1 / 2 + δ + c / 2 + c * (2 / ‖1 - w‖) := by gcongr

/-- L = 3 + 2δ + 3c. -/
def L (c δ : ℝ) : ℝ := 3 + 2 * δ + 3 * c

/-- The upper majorant MM(w) = log(4L²) − 2 log‖w − 1‖. -/
def MM (c δ : ℝ) (w : ℂ) : ℝ := Real.log (4 * L c δ ^ 2) - 2 * Real.log ‖w - 1‖

/-- **Upper majorant**, unconditional. -/
theorem log_norm_G_le {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Real.log ‖G c δ ((r : ℂ) * w)‖ ≤ MM c δ w := by
  obtain ⟨hre, hn⟩ := geom hc hδ hw hw1 hr0 hr1
  set s' := A c δ (toS ((r : ℂ) * w)) with hs'
  set x : ℝ := ‖1 - w‖ with hxdef
  have hx : 0 < x := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
  have hx2 : x ≤ 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hw]; norm_num
  set y : ℝ := 2 / x with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hx]; linarith
  have hL : 3 ≤ L c δ := by unfold L; linarith
  have h1s : 1 + ‖s'‖ ≤ L c δ / 2 * y := by
    have : (3 / 2 + δ + c / 2) * 1 ≤ (3 / 2 + δ + c / 2) * y :=
      mul_le_mul_of_nonneg_left hy1 (by linarith)
    unfold L; nlinarith
  have hB := norm_riemannZeta₁_le (s := s') (by linarith)
  have hB' : ‖G c δ ((r : ℂ) * w)‖ ≤ L c δ ^ 2 * y ^ 2 := by
    refine hB.trans ?_
    calc 4 * (1 + ‖s'‖) ^ 2 ≤ 4 * (L c δ / 2 * y) ^ 2 := by
          gcongr
      _ = L c δ ^ 2 * y ^ 2 := by ring
  have hM : MM c δ w = Real.log (L c δ ^ 2 * y ^ 2) := by
    have hL0 : 0 < L c δ := by linarith
    have hxw : ‖w - 1‖ = x := by rw [hxdef, norm_sub_rev]
    rw [MM, hxw, hy, show L c δ ^ 2 * (2 / x) ^ 2 = 4 * L c δ ^ 2 / x ^ 2 by field_simp; ring,
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  rw [hM]
  rcases eq_or_ne (G c δ ((r : ℂ) * w)) 0 with h0 | h0
  · rw [h0, norm_zero, Real.log_zero]
    apply Real.log_nonneg
    have : 1 ≤ y ^ 2 := one_le_pow₀ hy1
    nlinarith
  · exact Real.log_le_log (norm_pos_iff.mpr h0) hB'

lemma circleIntegrable_MM (c δ : ℝ) : CircleIntegrable (MM c δ) 0 1 := by
  unfold MM
  exact (circleIntegrable_const _ _ _).sub
    ((circleIntegrable_log_norm_sub_const (a := (1 : ℂ)) (c := 0) 1).const_mul 2)

/-- **Two-sided majorant under RH** (δ > 0). -/
lemma abs_log_norm_G_le (hRH : RiemannHypothesis) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) :
    ∃ C₀ B : ℝ, ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → ∀ r : ℝ, 0 < r → r ≤ 1 →
      |Real.log ‖G c δ ((r : ℂ) * w)‖| ≤ C₀ - B * Real.log ‖w - 1‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_log_norm_R_ge hRH hδ hδ1
  set L' : ℝ := 5 / 2 + δ + 3 * c / 2 with hL'
  have hL'1 : 1 ≤ L' := by rw [hL']; linarith
  have hlL' : 0 ≤ Real.log L' := Real.log_nonneg hL'1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL4 : 0 ≤ Real.log (4 * L c δ ^ 2) := by
    apply Real.log_nonneg; unfold L; nlinarith
  refine ⟨Real.log (4 * L c δ ^ 2) + K + K * Real.log L' + K * Real.log 2 + 2 * Real.log 2,
    2 + K, ?_⟩
  intro w hw hw1 r hr0 hr1
  obtain ⟨hre, hn⟩ := geom hc hδ.le hw hw1 hr0 hr1
  set s' := A c δ (toS ((r : ℂ) * w)) with hs'
  set x : ℝ := ‖1 - w‖ with hxdef
  have hx : 0 < x := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw1))
  have hx2 : x ≤ 2 := by
    calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, hw]; norm_num
  have hxw : Real.log ‖w - 1‖ = Real.log x := by rw [hxdef, norm_sub_rev]
  have hlx : Real.log x ≤ Real.log 2 := Real.log_le_log hx hx2
  set y : ℝ := 2 / x with hy
  have hy1 : 1 ≤ y := by rw [hy, le_div_iff₀ hx]; linarith
  -- upper
  have hup : Real.log ‖G c δ ((r : ℂ) * w)‖ ≤ Real.log (4 * L c δ ^ 2) - 2 * Real.log x := by
    have := log_norm_G_le hc hδ.le hw hw1 hr0 hr1
    rw [MM, hxw] at this; exact this
  -- lower
  have h2s : 2 + ‖s'‖ ≤ L' * y := by
    have : (5 / 2 + δ + c / 2) * 1 ≤ (5 / 2 + δ + c / 2) * y :=
      mul_le_mul_of_nonneg_left hy1 (by linarith)
    rw [hL']; nlinarith
  have hlog2s : Real.log (2 + ‖s'‖) ≤ Real.log L' + Real.log 2 - Real.log x := by
    have h := Real.log_le_log (by positivity) h2s
    rw [Real.log_mul (by linarith) (by positivity), hy, Real.log_div two_ne_zero hx.ne'] at h
    linarith
  have hlow : -K - K * (Real.log L' + Real.log 2 - Real.log x) ≤ Real.log ‖G c δ ((r : ℂ) * w)‖ := by
    have h := hK s' hre
    have := mul_le_mul_of_nonneg_left hlog2s hK0
    exact le_trans (by linarith) h
  have p1 : K * Real.log x ≤ K * Real.log 2 := mul_le_mul_of_nonneg_left hlx hK0
  have p2 := mul_nonneg hK0 hlL'
  have p3 := mul_nonneg hK0 hl2
  rw [hxw, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ### Jensen at radius r < 1 -/

lemma analyticOnNhd_G {c δ : ℝ} {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    AnalyticOnNhd ℂ (G c δ) (closedBall 0 |r|) := by
  have hd : DifferentiableOn ℂ (G c δ) (ball 0 1) := fun z hz =>
    (differentiableAt_G c δ (by rintro rfl; simp at hz)).differentiableWithinAt
  intro z hz
  apply hd.analyticAt (isOpen_ball.mem_nhds _)
  rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hz
  rw [mem_ball, dist_zero_right]; linarith

/-- **Jensen lower bound** at radius r < 1. -/
theorem sum_log_le_circleAverage_G {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) {S : Finset ℂ}
    (hS : ∀ a ∈ S, G c δ a = 0) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hSr : ∀ a ∈ S, ‖a‖ < r) :
    Real.log ‖G c δ 0‖ + ∑ a ∈ S, Real.log (r * ‖a‖⁻¹)
      ≤ circleAverage (fun z => Real.log ‖G c δ z‖) 0 r := by
  have hAn := analyticOnNhd_G (c := c) (δ := δ) hr0 hr1
  have hG0 := G_zero_ne_zero hc hδ
  rw [hAn.circleAverage_log_norm hr0.ne' hG0]
  simp only [zero_sub, norm_neg]
  set CB := closedBall (0 : ℂ) |r|
  have hfin := (divisor (G c δ) CB).finiteSupport (isCompact_closedBall 0 |r|)
  have h0CB : (0 : ℂ) ∈ CB := by simp [CB]
  have hmemCB : ∀ a, ‖a‖ ≤ r → a ∈ CB := fun a ha => by
    rw [mem_closedBall, dist_zero_right, abs_of_pos hr0]; exact ha
  have hterm_nonneg : ∀ u, 0 ≤ (divisor (G c δ) CB u : ℝ) * Real.log (r * ‖u‖⁻¹) := by
    intro u
    by_cases hu : u ∈ CB
    · have hd : (0 : ℝ) ≤ divisor (G c δ) CB u := by exact_mod_cast hAn.divisor_nonneg u
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · apply mul_nonneg hd
        apply Real.log_nonneg
        rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hu
        rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr hu0)]
        exact hu
    · simp [hu]
  have hda : ∀ a ∈ S, (1 : ℝ) ≤ divisor (G c δ) CB a := by
    intro a ha
    have haCB := hmemCB a (hSr a ha).le
    have hAa : AnalyticAt ℂ (G c δ) a := hAn a haCB
    have hne0 : analyticOrderAt (G c δ) a ≠ 0 := hAa.analyticOrderAt_ne_zero.mpr (hS a ha)
    have hneTop : analyticOrderAt (G c δ) a ≠ ⊤ :=
      hAn.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 |r|).isPreconnected
        h0CB haCB ((hAn 0 h0CB).analyticOrderAt_eq_zero.mpr hG0 ▸ ENat.zero_ne_top)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hneTop
    rw [hAn.divisor_apply haCB, ← hn]
    have hn0 : n ≠ 0 := by rintro rfl; exact hne0 hn.symm
    simp only [ENat.map_natCast, WithTop.untop₀_coe, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hsupp : (Function.support fun u => (divisor (G c δ) CB u : ℝ) * Real.log (r * ‖u‖⁻¹)) ⊆
      hfin.toFinset := by
    intro u hu
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; apply hu; simp [h0]
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  have hsub : S ⊆ hfin.toFinset := by
    intro a ha
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    intro h0; have := hda a ha; rw [h0] at this; norm_num at this
  have key : ∑ a ∈ S, Real.log (r * ‖a‖⁻¹)
      ≤ ∑ u ∈ hfin.toFinset, (divisor (G c δ) CB u : ℝ) * Real.log (r * ‖u‖⁻¹) := by
    calc ∑ a ∈ S, Real.log (r * ‖a‖⁻¹)
        ≤ ∑ a ∈ S, (divisor (G c δ) CB a : ℝ) * Real.log (r * ‖a‖⁻¹) := by
          apply Finset.sum_le_sum
          intro a ha
          have hlog : 0 ≤ Real.log (r * ‖a‖⁻¹) := by
            rcases eq_or_ne a 0 with rfl | ha0
            · simp
            · apply Real.log_nonneg
              rw [← div_eq_mul_inv, one_le_div (norm_pos_iff.mpr ha0)]; exact (hSr a ha).le
          nlinarith [hda a ha]
      _ ≤ ∑ u ∈ hfin.toFinset, (divisor (G c δ) CB u : ℝ) * Real.log (r * ‖u‖⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hterm_nonneg u)
  linarith

/-! ### Fatou on the unit circle (unconditional) -/

lemma G_eventually_ne_zero {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) {w : ℂ} (hw1 : w ≠ 1) :
    ∀ᶠ z in 𝓝[≠] w, G c δ z ≠ 0 := by
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hD : DifferentiableOn ℂ (G c δ) {1}ᶜ := fun z hz =>
    (differentiableAt_G c δ hz).differentiableWithinAt
  have hA : AnalyticOnNhd ℂ (G c δ) {1}ᶜ := hD.analyticOnNhd hU
  rcases (hA w hw1).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num
    have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
      (isConnected_compl_singleton_of_one_lt_rank hrank 1).isPreconnected
    have h0 := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hw1 h
      (show (0 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp)
    exact G_zero_ne_zero hc hδ h0
  · exact h

lemma le_liminf_G {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ENNReal.ofReal (MM c δ w - Real.log ‖G c δ w‖)
      ≤ liminf (fun n => ENNReal.ofReal (MM c δ w - Real.log ‖G c δ ((rn n : ℂ) * w)‖)) atTop := by
  have hz : Tendsto (fun n => (rn n : ℂ) * w) atTop (𝓝 w) := by
    have := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_rn).mul_const w
    simpa using this
  have hg : ContinuousAt (G c δ) w := (differentiableAt_G c δ hw1).continuousAt
  rcases ne_or_eq (G c δ w) 0 with h0 | h0
  · have ht : Tendsto (fun n => ENNReal.ofReal (MM c δ w - Real.log ‖G c δ ((rn n : ℂ) * w)‖))
        atTop (𝓝 (ENNReal.ofReal (MM c δ w - Real.log ‖G c δ w‖))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.sub
        ((Real.continuousAt_log (norm_ne_zero_iff.mpr h0)).tendsto.comp
          ((continuous_norm.tendsto _).comp (hg.tendsto.comp hz))))
    rw [ht.liminf_eq]
  · have hzw : Tendsto (fun n => (rn n : ℂ) * w) atTop (𝓝[≠] w) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz (Eventually.of_forall ?_)
      intro n h
      have := congrArg norm h
      rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rn_pos n)] at this
      exact absurd this (rn_lt_one n).ne
    have hne : ∀ᶠ n in atTop, G c δ ((rn n : ℂ) * w) ≠ 0 :=
      hzw.eventually (G_eventually_ne_zero hc hδ hw1)
    have hnorm : Tendsto (fun n => ‖G c δ ((rn n : ℂ) * w)‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, hne.mono fun n hn => norm_pos_iff.mpr hn⟩
      have := (continuous_norm.tendsto _).comp (hg.tendsto.comp hz)
      rw [h0, norm_zero] at this
      exact this
    have hlog := Real.tendsto_log_nhdsGT_zero.comp hnorm
    have hsub : Tendsto (fun n => MM c δ w - Real.log ‖G c δ ((rn n : ℂ) * w)‖) atTop atTop := by
      have := tendsto_neg_atBot_atTop.comp hlog
      refine (tendsto_atTop_add_const_left _ (MM c δ w) this).congr fun n => ?_
      simp [sub_eq_add_neg]
    have ht : Tendsto (fun n => ENNReal.ofReal (MM c δ w - Real.log ‖G c δ ((rn n : ℂ) * w)‖))
        atTop (𝓝 ⊤) := ENNReal.tendsto_ofReal_atTop.comp hsub
    rw [ht.liminf_eq]
    exact le_top

lemma measurable_MM_circle (c δ : ℝ) : Measurable (fun θ => MM c δ (circleMap 0 1 θ)) := by
  unfold MM
  exact ((Real.measurable_log.comp (measurable_norm.comp
    ((measurable_id.sub measurable_const).comp (continuous_circleMap 0 1).measurable))).const_mul _
    |>.const_sub _)

lemma measurable_log_norm_G_circle (c δ R : ℝ) :
    Measurable (fun θ => Real.log ‖G c δ (circleMap 0 R θ)‖) :=
  Real.measurable_log.comp (measurable_norm.comp
    ((measurable_G c δ).comp (continuous_circleMap 0 R).measurable))

/-- **Fatou step.** For a finite set S of zeros of G in the open unit disc, log‖G‖ is circle
integrable on the unit circle and log‖G(0)‖ + ∑_{a ∈ S} log ‖a‖⁻¹ ≤ circleAverage (log‖G‖) 0 1. -/
theorem circleIntegrable_and_le_G {c δ : ℝ} (hc : 0 < c) (hδ : 0 ≤ δ) (S : Finset ℂ)
    (hS : ∀ a ∈ S, G c δ a = 0) (hS1 : ∀ a ∈ S, ‖a‖ < 1) :
    CircleIntegrable (fun w => Real.log ‖G c δ w‖) 0 1 ∧
      Real.log ‖G c δ 0‖ + ∑ a ∈ S, Real.log ‖a‖⁻¹
        ≤ circleAverage (fun w => Real.log ‖G c δ w‖) 0 1 := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hμ
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  set Mθ : ℝ → ℝ := fun θ => MM c δ (circleMap 0 1 θ) with hMθ
  set f : ℕ → ℝ → ℝ := fun n θ => Real.log ‖G c δ (circleMap 0 (rn n) θ)‖ with hf
  set f₁ : ℝ → ℝ := fun θ => Real.log ‖G c δ (circleMap 0 1 θ)‖ with hf₁
  have hae : ∀ᵐ θ ∂μ, circleMap 0 1 θ ≠ 1 := ae_restrict_of_ae ae_circleMap_ne_one
  have hMint : Integrable Mθ μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp (circleIntegrable_MM c δ)
  have hfint : ∀ n, Integrable (f n) μ := by
    intro n
    have hA := analyticOnNhd_G (c := c) (δ := δ) (rn_pos n) (rn_lt_one n)
    have hmer : MeromorphicOn (G c δ) (sphere (0 : ℂ) |rn n|) :=
      fun x hx => hA.meromorphicOn x (sphere_subset_closedBall hx)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp hmer.circleIntegrable_log_norm
  have hle : ∀ n, ∀ᵐ θ ∂μ, f n θ ≤ Mθ θ := by
    intro n
    filter_upwards [hae] with θ hθ
    simp only [hf, hMθ]
    rw [circleMap_scale]
    exact log_norm_G_le hc hδ (norm_circleMap_one θ) hθ (rn_pos n) (rn_lt_one n).le
  have hle₁ : ∀ᵐ θ ∂μ, f₁ θ ≤ Mθ θ := by
    filter_upwards [hae] with θ hθ
    have := log_norm_G_le hc hδ (norm_circleMap_one θ) hθ one_pos le_rfl
    simpa [hf₁, hMθ] using this
  have havg : ∀ (F : ℂ → ℝ) (R : ℝ),
      circleAverage F 0 R = (2 * π)⁻¹ * ∫ θ, F (circleMap 0 R θ) ∂μ := by
    intro F R
    rw [circleAverage_def, intervalIntegral.integral_of_le h2π, smul_eq_mul]
  set c' : ℕ → ℝ := fun n => Real.log ‖G c δ 0‖ + ∑ a ∈ S, Real.log (rn n * ‖a‖⁻¹) with hc'
  set c₁ : ℝ := Real.log ‖G c δ 0‖ + ∑ a ∈ S, Real.log ‖a‖⁻¹ with hc₁
  have ha0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha h0; have := hS a ha; rw [h0] at this; exact G_zero_ne_zero hc hδ this
  have hevent : ∀ᶠ n in atTop, ∀ a ∈ S, ‖a‖ < rn n := by
    rw [Filter.eventually_all_finset]
    intro a ha
    exact tendsto_rn.eventually (lt_mem_nhds (hS1 a ha))
  have hJ : ∀ᶠ n in atTop, 2 * π * c' n ≤ ∫ θ, f n θ ∂μ := by
    filter_upwards [hevent] with n hn
    have := sum_log_le_circleAverage_G hc hδ hS (rn_pos n) (rn_lt_one n) hn
    rw [havg] at this
    have hπ : 0 < 2 * π := by positivity
    simp only [hc', hf]
    rw [inv_mul_eq_div, le_div_iff₀ hπ] at this
    linarith
  have hctend : Tendsto c' atTop (𝓝 c₁) := by
    simp only [hc', hc₁]
    refine tendsto_const_nhds.add ?_
    apply tendsto_finsetSum
    intro a ha
    have hpos : (0 : ℝ) < 1 * ‖a‖⁻¹ := by
      rw [one_mul]; exact inv_pos.mpr (norm_pos_iff.mpr (ha0 a ha))
    have : Tendsto (fun b => Real.log (rn b * ‖a‖⁻¹)) atTop (𝓝 (Real.log (1 * ‖a‖⁻¹))) :=
      (Real.continuousAt_log hpos.ne').tendsto.comp (tendsto_rn.mul_const ‖a‖⁻¹)
    rwa [one_mul] at this
  set K : ℝ := ∫ θ, Mθ θ ∂μ with hK
  set F : ℕ → ℝ → ENNReal := fun n θ => ENNReal.ofReal (Mθ θ - f n θ) with hF
  have hFmeas : ∀ n, Measurable (F n) := fun n =>
    ENNReal.measurable_ofReal.comp ((measurable_MM_circle c δ).sub
      (measurable_log_norm_G_circle c δ _))
  have hFint : ∀ᶠ n in atTop, ∫⁻ θ, F n θ ∂μ ≤ ENNReal.ofReal (K - 2 * π * c' n) := by
    filter_upwards [hJ] with n hn
    simp only [hF]
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun θ => Mθ θ - f n θ) (hMint.sub (hfint n))
      ((hle n).mono fun θ hθ => by simp only [Pi.zero_apply]; linarith)]
    apply ENNReal.ofReal_le_ofReal
    rw [integral_sub hMint (hfint n)]
    linarith
  have hFatou : ∫⁻ θ, ENNReal.ofReal (Mθ θ - f₁ θ) ∂μ ≤ ENNReal.ofReal (K - 2 * π * c₁) := by
    calc ∫⁻ θ, ENNReal.ofReal (Mθ θ - f₁ θ) ∂μ
        ≤ ∫⁻ θ, liminf (fun n => F n θ) atTop ∂μ := by
          apply lintegral_mono_ae
          filter_upwards [hae] with θ hθ
          have := le_liminf_G hc hδ (norm_circleMap_one θ) hθ
          have e : ∀ n, circleMap 0 (rn n) θ = (rn n : ℂ) * circleMap 0 1 θ :=
            fun n => circleMap_scale _ _
          show ENNReal.ofReal (MM c δ (circleMap 0 1 θ) - Real.log ‖G c δ (circleMap 0 1 θ)‖) ≤
            liminf (fun n => ENNReal.ofReal (MM c δ (circleMap 0 1 θ) -
              Real.log ‖G c δ (circleMap 0 (rn n) θ)‖)) atTop
          simp only [e]
          exact this
      _ ≤ liminf (fun n => ∫⁻ θ, F n θ ∂μ) atTop := lintegral_liminf_le hFmeas
      _ ≤ liminf (fun n => ENNReal.ofReal (K - 2 * π * c' n)) atTop := liminf_le_liminf hFint
      _ = ENNReal.ofReal (K - 2 * π * c₁) := by
          apply Tendsto.liminf_eq
          exact (ENNReal.continuous_ofReal.tendsto _).comp
            (tendsto_const_nhds.sub (hctend.const_mul (2 * π)))
  have hnn : 0 ≤ᵐ[μ] fun θ => Mθ θ - f₁ θ := hle₁.mono fun θ hθ => by
    simp only [Pi.zero_apply]; linarith
  have hmeas₁ : AEMeasurable (fun θ => ENNReal.ofReal (Mθ θ - f₁ θ)) μ :=
    (ENNReal.measurable_ofReal.comp ((measurable_MM_circle c δ).sub
      (measurable_log_norm_G_circle c δ 1))).aemeasurable
  have hfin : ∫⁻ θ, ENNReal.ofReal (Mθ θ - f₁ θ) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hFatou
  have hint_sub : Integrable (fun θ => Mθ θ - f₁ θ) μ := by
    refine (integrable_toReal_of_lintegral_ne_top hmeas₁ hfin).congr ?_
    filter_upwards [hnn] with θ hθ
    exact ENNReal.toReal_ofReal hθ
  have hint₁ : Integrable f₁ μ := by
    have := hMint.sub hint_sub
    refine this.congr (Eventually.of_forall fun θ => ?_)
    simp
  have hKc : 0 ≤ K - 2 * π * c₁ := by
    have hlim : Tendsto (fun n => K - 2 * π * c' n) atTop (𝓝 (K - 2 * π * c₁)) :=
      tendsto_const_nhds.sub (hctend.const_mul (2 * π))
    apply ge_of_tendsto hlim
    filter_upwards [hJ] with n hn
    have : ∫ θ, f n θ ∂μ ≤ K := integral_mono_ae (hfint n) hMint (hle n)
    linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mpr hint₁, ?_⟩
  have hI : ∫ θ, (Mθ θ - f₁ θ) ∂μ ≤ K - 2 * π * c₁ := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hint_sub.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hKc hFatou
  rw [integral_sub hMint hint₁] at hI
  rw [havg]
  have hπ : 0 < 2 * π := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ hπ]
  simp only [hf₁] at hI
  linarith

/-! ### Under RH: the mean value identity on the shifted circle -/

/-- **Under RH, exact Jensen identity for G_{c,δ}**, δ > 0, circle form. -/
theorem circleAverage_log_norm_G (hRH : RiemannHypothesis) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1 / 2) :
    CircleIntegrable (fun w => Real.log ‖G c δ w‖) 0 1 ∧
      circleAverage (fun w => Real.log ‖G c δ w‖) 0 1
        = Real.log ‖riemannZeta₁ ((1 / 2 + δ + c / 2 : ℝ) : ℂ)‖ := by
  obtain ⟨C₀, B, hD⟩ := abs_log_norm_G_le hRH hc hδ hδ1
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π)) with hμ
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hae : ∀ᵐ θ ∂μ, circleMap 0 1 θ ≠ 1 := ae_restrict_of_ae ae_circleMap_ne_one
  set D : ℝ → ℝ := fun θ => C₀ - B * Real.log ‖circleMap 0 1 θ - 1‖ with hDdef
  have hDint : Integrable D μ := by
    have : CircleIntegrable (fun w => C₀ - B * Real.log ‖w - 1‖) 0 1 :=
      (circleIntegrable_const _ _ _).sub
        ((circleIntegrable_log_norm_sub_const (a := (1 : ℂ)) (c := 0) 1).const_mul B)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mp this
  set f : ℕ → ℝ → ℝ := fun n θ => Real.log ‖G c δ (circleMap 0 (rn n) θ)‖ with hf
  set f₁ : ℝ → ℝ := fun θ => Real.log ‖G c δ (circleMap 0 1 θ)‖ with hf₁
  have hbound : ∀ n, ∀ᵐ θ ∂μ, ‖f n θ‖ ≤ D θ := by
    intro n
    filter_upwards [hae] with θ hθ
    simp only [hf, hDdef, Real.norm_eq_abs]
    rw [circleMap_scale]
    exact hD _ (norm_circleMap_one θ) hθ _ (rn_pos n) (rn_lt_one n).le
  have hbound₁ : ∀ᵐ θ ∂μ, ‖f₁ θ‖ ≤ D θ := by
    filter_upwards [hae] with θ hθ
    have := hD _ (norm_circleMap_one θ) hθ 1 one_pos le_rfl
    simpa [hf₁, hDdef] using this
  have hint₁ : Integrable f₁ μ :=
    hDint.mono' (measurable_log_norm_G_circle c δ 1).aestronglyMeasurable hbound₁
  have hlim : ∀ᵐ θ ∂μ, Tendsto (fun n => f n θ) atTop (𝓝 (f₁ θ)) := by
    filter_upwards [hae] with θ hθ
    set w := circleMap 0 1 θ
    have hz : Tendsto (fun n => (rn n : ℂ) * w) atTop (𝓝 w) := by
      have := ((Complex.continuous_ofReal.tendsto 1).comp tendsto_rn).mul_const w
      simpa using this
    have hw : ‖w‖ = 1 := norm_circleMap_one θ
    have hne : G c δ w ≠ 0 := by
      apply R_ne_zero_of_RH hRH
      have := re_A_toS_ge (δ := δ) hc (le_of_eq hw) hθ
      linarith
    have hcont := (differentiableAt_G c δ hθ).continuousAt
    have e : ∀ n, f n θ = Real.log ‖G c δ ((rn n : ℂ) * w)‖ := fun n => by
      simp only [hf]; rw [circleMap_scale]
    simp only [e]
    exact (Real.continuousAt_log (norm_ne_zero_iff.mpr hne)).tendsto.comp
      ((continuous_norm.tendsto _).comp (hcont.tendsto.comp hz))
  have hDCT := tendsto_integral_of_dominated_convergence D
    (fun n => (measurable_log_norm_G_circle c δ (rn n)).aestronglyMeasurable) hDint hbound hlim
  have havg : ∀ R : ℝ, circleAverage (fun w => Real.log ‖G c δ w‖) 0 R
      = (2 * π)⁻¹ * ∫ θ, Real.log ‖G c δ (circleMap 0 R θ)‖ ∂μ := by
    intro R
    rw [circleAverage_def, intervalIntegral.integral_of_le h2π, smul_eq_mul]
  have hJ : ∀ n, (2 * π)⁻¹ * ∫ θ, f n θ ∂μ
      = Real.log ‖riemannZeta₁ ((1 / 2 + δ + c / 2 : ℝ) : ℂ)‖ := by
    intro n
    rw [← G_zero, ← havg]
    have hr0 := rn_pos n
    have hr1 := rn_lt_one n
    have hA := analyticOnNhd_G (c := c) (δ := δ) hr0 hr1
    have hnz : ∀ u ∈ closedBall (0 : ℂ) |rn n|, G c δ u ≠ 0 := by
      intro u hu
      rw [mem_closedBall, dist_zero_right, abs_of_pos hr0] at hu
      apply R_ne_zero_of_RH hRH
      have := re_A_toS_gt (δ := δ) hc (lt_of_le_of_lt hu hr1)
      linarith
    exact hA.circleAverage_log_norm_of_ne_zero hnz
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h2π).mpr hint₁, ?_⟩
  rw [havg]
  have hconst : Tendsto (fun n => (2 * π)⁻¹ * ∫ θ, f n θ ∂μ) atTop
      (𝓝 ((2 * π)⁻¹ * ∫ θ, f₁ θ ∂μ)) := hDCT.const_mul _
  simp only [hJ] at hconst
  exact tendsto_nhds_unique hconst tendsto_const_nhds

end LeanClassics.SBM
