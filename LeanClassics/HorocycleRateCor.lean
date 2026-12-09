/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HorocycleRateCor.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib
import LeanClassics.HorocycleUnfold
import LeanClassics.HorocycleRate

/-!
# Horocycle tangent, rung H4 (corollary): the horocycle rate under no zero right of `b`

Joins H3b (`HorocycleUnfold.integral_Eh_X`) to H4 forward (`HorocycleRate.phiRate_of_zeroFreeRight`).

* `contDiff_param`: `v ↦ ∫_a^b F(v, s) ds` is smooth when `F` is jointly smooth (induction on the order, using
  Mathlib's differentiation under the integral sign; Mathlib has no `ContDiff` statement for this).
* `gW_smooth`: for `ψ` smooth and supported in `[a, B] ⊂ (0, ∞)`, the unfolded weight
  `g_ψ(v) = ∫ ψ(1/(s² + v²)) ds` is smooth with compact support.
* `horocycle_rate`: if ζ has no zero with `Re s > b`, `b < 1`, the average of `E(·|ψ)` over the closed horocycle at
  height `y = X⁻²` is `ψ(y) + c₁ + c₀ X⁻¹ + O(X^{b−2+ε})`, i.e. `O(y^{1−b/2−ε/2})` after the main terms; at `b = 1/2`
  this is the `y^{3/4−ε}` rate of Zagier's criterion (forward direction only; the converse is not proved here).

`E` is the coset-sum model of `HorocycleUnfold` (identity plus coprime rows `(c, d)`, `c > 0`); that these rows index
`Γ_∞\Γ` is the standard description and is not formalised. Nothing here is claimed new.
-/

open Real Set Filter Topology MeasureTheory
open scoped ContDiff

noncomputable section

namespace LeanClassics.HorocycleRateCor

/-- Partial `v`-derivative of a jointly smooth `F`. -/
def pd (F : ℝ → ℝ → ℝ) (v s : ℝ) : ℝ := fderiv ℝ (fun p : ℝ × ℝ => F p.1 p.2) (v, s) (1, 0)

lemma hasDerivAt_pd {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2)) (v s : ℝ) :
    HasDerivAt (fun v => F v s) (pd F v s) v := by
  have h1 : HasDerivAt (fun v : ℝ => (v, s)) ((1:ℝ), (0:ℝ)) v :=
    (hasDerivAt_id v).prodMk (hasDerivAt_const v s)
  have := ((hF.differentiable (by simp)) (v, s)).hasFDerivAt.comp_hasDerivAt v h1
  exact this

lemma contDiff_pd {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => pd F p.1 p.2) := by
  unfold pd
  have := (hF.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const (c := ((1:ℝ), (0:ℝ))))
  simpa using this

lemma hasDerivAt_param {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2))
    (a b v : ℝ) :
    HasDerivAt (fun v => ∫ s in a..b, F v s) (∫ s in a..b, pd F v s) v := by
  have hc : Continuous (fun p : ℝ × ℝ => pd F p.1 p.2) := (contDiff_pd hF).continuous
  have hcF : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hF.continuous
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (v - 1) (v + 1) ×ˢ uIcc a b))
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := pd F) (x₀ := v) (s := Icc (v - 1) (v + 1)) (bound := fun _ => K)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun x => (hcF.comp (Continuous.prodMk_right x)).aestronglyMeasurable)
    ((hcF.comp (Continuous.prodMk_right v)).intervalIntegrable _ _)
    ((hc.comp (Continuous.prodMk_right v)).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => hK (x, t) ⟨hx, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ x _ => hasDerivAt_pd hF x t)
  exact this.2

/-- A parametric integral over a fixed interval of a jointly smooth function is smooth. -/
theorem contDiff_param {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2))
    (a b : ℝ) : ContDiff ℝ ∞ (fun v => ∫ s in a..b, F v s) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := F) hF.continuous a b)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
    refine ⟨fun v => (hasDerivAt_param hF a b v).differentiableAt, by simp, ?_⟩
    have : deriv (fun v => ∫ s in a..b, F v s) = fun v => ∫ s in a..b, pd F v s :=
      funext fun v => (hasDerivAt_param hF a b v).deriv
    rw [this]
    exact ih (contDiff_pd hF)

section weight

variable {ψ : ℝ → ℝ} {a B : ℝ}

/-- `t ↦ ψ(1/t)` is smooth when `ψ` is smooth and vanishes outside `[a, B]`. -/
lemma contDiff_psi_inv (hs : ContDiff ℝ ∞ ψ) (ha : 0 < a) (hB : 0 < B)
    (hb : ∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) : ContDiff ℝ ∞ (fun t => ψ (1 / t)) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge 0 t with ht | ht
  · simp only [one_div]
    exact hs.contDiffAt.comp t (contDiffAt_inv ℝ ht.ne')
  · have hev : (fun t => ψ (1 / t)) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [Iio_mem_nhds (show t < 1 / (B + 1) by
        have : 0 < 1 / (B + 1) := by positivity
        linarith)] with t' ht'
      by_contra hne
      have := hb _ hne
      rcases le_or_gt t' 0 with h0 | h0
      · have : 1 / t' ≤ 0 := by rw [one_div]; exact inv_nonpos.mpr h0
        linarith [this]
      · have h1 : B + 1 < 1 / t' := by
          rw [lt_div_iff₀ h0]; rw [mem_Iio, lt_div_iff₀ (by linarith)] at ht'; linarith
        linarith [this.2]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- The unfolded weight `g_ψ` is smooth with compact support. -/
theorem gW_smooth (hs : ContDiff ℝ ∞ ψ) (ha : 0 < a) (hB : 0 < B)
    (hb : ∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) :
    ContDiff ℝ ∞ (HorocycleUnfold.gW ψ) ∧ HasCompactSupport (HorocycleUnfold.gW ψ) := by
  set S := 1 / a + 1 with hS
  have hS0 : 0 < S := by positivity
  have hz : ∀ v s, S < |s| ∨ S < |v| → ψ (1 / (s ^ 2 + v ^ 2)) = 0 := by
    intro v s hsv
    by_contra hne
    have h1 := (hb _ hne).1
    have hpos : 0 < s ^ 2 + v ^ 2 := by
      rcases hsv with h | h
      · have : 0 < s ^ 2 := by
          rw [← sq_abs]; exact pow_pos (by linarith) 2
        positivity
      · have : 0 < v ^ 2 := by
          rw [← sq_abs]; exact pow_pos (by linarith) 2
        positivity
    rw [le_div_iff₀ hpos] at h1
    have hS2 : 1 / a < S ^ 2 := by nlinarith
    have hbig : S ^ 2 < s ^ 2 + v ^ 2 := by
      rcases hsv with h | h
      · have := sq_lt_sq' (by linarith [abs_nonneg s]) h
        rw [sq_abs] at this; nlinarith [sq_nonneg v]
      · have := sq_lt_sq' (by linarith [abs_nonneg v]) h
        rw [sq_abs] at this; nlinarith [sq_nonneg s]
    have : 1 < a * (s ^ 2 + v ^ 2) := by
      have := mul_lt_mul_of_pos_left (hS2.trans hbig) ha
      rwa [mul_one_div_cancel ha.ne'] at this
    linarith
  have heq : HorocycleUnfold.gW ψ = fun v => ∫ s in (-(S + 1))..(S + 1), ψ (1 / (s ^ 2 + v ^ 2)) := by
    funext v
    unfold HorocycleUnfold.gW
    rw [intervalIntegral.integral_of_le (by linarith)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-(S + 1)) (S + 1))]
    intro s hs
    apply hz; left
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hs
    rcases hs with hs | hs
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ (1 / (p.2 ^ 2 + p.1 ^ 2))) :=
    (contDiff_psi_inv hs ha hB hb).comp ((contDiff_snd.pow 2).add (contDiff_fst.pow 2))
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact contDiff_param (F := fun v s => ψ (1 / (s ^ 2 + v ^ 2))) hF _ _
  · refine HasCompactSupport.intro (isCompact_Icc (a := -S) (b := S)) (fun v hv => ?_)
    unfold HorocycleUnfold.gW
    have hv' : S < |v| := by
      simp only [mem_Icc, not_and_or, not_le] at hv
      rcases hv with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h
    have : (fun s => ψ (1 / (s ^ 2 + v ^ 2))) = fun _ => 0 := funext fun s => hz v s (Or.inr hv')
    rw [this, integral_zero]

end weight

section corollary

open LeanClassics.HorocycleTotient LeanClassics.HorocycleRate LeanClassics.HorocycleUnfold

/-- **H4 corollary (horocycle rate).** If ζ has no zero with `Re s > b`, `b < 1`, then for every smooth `ψ`
supported in `[a, B] ⊂ (0, ∞)` the average of `E(·|ψ)` over the closed horocycle at height `y = X⁻²` is
`ψ(y) + c₁ + c₀ X⁻¹ + O(X^{b−2+ε})`, i.e. `ψ(y) + c₁ + c₀ y^{1/2} + O(y^{1−b/2−ε/2})`; at `b = 1/2` the error is
`O(y^{3/4−ε})`. -/
theorem horocycle_rate {b : ℝ} (h : ZeroFreeRight b) (hb1 : b < 1) {ψ : ℝ → ℝ} (hs : ContDiff ℝ ∞ ψ)
    {a B : ℝ} (ha : 0 < a) (hB : 0 < B) (hb : ∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) :
    ∃ c₁ c₀ : ℝ, ∀ ε > 0,
      (fun X : ℝ => (∫ x in (0:ℝ)..1, Eh ψ x (1 / X ^ 2)) - ψ (1 / X ^ 2) - c₁ - c₀ * X⁻¹)
        =O[atTop] fun X : ℝ => X ^ (b - 2 + ε) := by
  obtain ⟨hgs, hgc⟩ := gW_smooth hs ha hB hb
  obtain ⟨c₁, c₀, hc⟩ := phiRate_of_zeroFreeRight h hb1 (gW ψ) hgs hgc
  refine ⟨c₁, c₀, fun ε hε => ?_⟩
  have hinv : (fun X : ℝ => X⁻¹) =O[atTop] fun X : ℝ => X⁻¹ := Asymptotics.isBigO_refl _ _
  have hprod := hinv.mul (hc ε hε)
  refine (hprod.congr' ?_ ?_)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [integral_Eh_X hs.continuous ha (fun v hv => (hb v hv).1) hX]
    unfold T
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [show b - 2 + ε = (b - 1 + ε) - 1 by ring, Real.rpow_sub_one hX.ne']
    field_simp

end corollary

end LeanClassics.HorocycleRateCor
