/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZetaContinuation.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.PsiCriterion

open Filter Complex

/-!
# RH as a continuation property of 1/ζ and of ζ'/ζ

* `riemannHypothesis_iff_inv_zeta_continuation`: RH holds iff `1/ζ(s)`, from `Re s > 1`, has a
  holomorphic continuation to `Re s > 1/2`.
* `riemannHypothesis_iff_logDeriv_continuation`: RH holds iff `ζ'(s)/ζ(s) + 1/(s − 1)`, from
  `Re s > 1`, has a holomorphic continuation to `Re s > 1/2`.

Proof. Write `h = riemannZeta₁`, the entire function equal to `(s − 1)ζ(s)` off `s = 1` with
`h(1) = 1`. Under RH, `h` has no zeros on `Re s > 1/2`, so `(s − 1)/h` and `h'/h` are the
continuations. Conversely, if `g` continues `1/ζ`, then `g·h − (s − 1)` vanishes on `Re s > 1`, hence
on the connected half-plane `Re s > 1/2`; at a zero `ρ ≠ 1` of `ζ` it equals `1 − ρ ≠ 0`. If `g`
continues `ζ'/ζ + 1/(s − 1)`, then `h' − g·h` vanishes on `Re s > 1`, hence on `Re s > 1/2`; at a
zero `ρ` of `h` the order of `h'` is `ord h − 1`, while the order of `g·h` is at least `ord h`, which
is finite because `h(1) = 1`. Zeros with `Re s < 1/2` reflect through `Λ(s) = Λ(1 − s)`
(`LeanClassics.Psi.rh_of_no_zeros`).
-/

noncomputable section

namespace LeanClassics.ZetaContinuation

/-- The half-plane `Re s > 1/2`. -/
def U : Set ℂ := {s | 1 / 2 < s.re}

lemma isOpen_U : IsOpen U := isOpen_lt continuous_const Complex.continuous_re

lemma isPreconnected_U : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected

lemma two_mem_U : (2 : ℂ) ∈ U := by simp [U]; norm_num

lemma one_lt_re_mem_nhds_two : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
  (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)

lemma riemannZeta₁_eq {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs]; field_simp [sub_ne_zero.mpr hs]

/-- Under RH, `riemannZeta₁` has no zeros on `Re s > 1/2`. -/
lemma riemannZeta₁_ne_zero (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp
  rw [riemannZeta₁_eq hs1]
  refine mul_ne_zero (sub_ne_zero.mpr hs1) fun hz => ?_
  have := hRH s hz (fun ⟨n, hn⟩ => by
    rw [hn] at hs; simp at hs; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]) hs1
  linarith

/-- Zeros of ζ with `Re s > 1/2` are zeros of `riemannZeta₁`. -/
lemma riemannZeta₁_eq_zero {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    riemannZeta₁ s = 0 := by
  rw [riemannZeta₁_eq hs1, hz, mul_zero]

/-- **RH iff `1/ζ` continues holomorphically from `Re s > 1` to `Re s > 1/2`.** -/
theorem riemannHypothesis_iff_inv_zeta_continuation :
    RiemannHypothesis ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → g s = (riemannZeta s)⁻¹ := by
  constructor
  · intro hRH
    refine ⟨fun s => (s - 1) / riemannZeta₁ s, fun s hs => ?_, fun s hs => ?_⟩
    · exact ((differentiableAt_id.sub_const 1).div (differentiable_riemannZeta₁ s)
        (riemannZeta₁_ne_zero hRH hs)).differentiableWithinAt
    · have hs1 : s ≠ 1 := by rintro rfl; simp at hs
      have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
      simp only
      rw [riemannZeta₁_eq hs1]
      field_simp [sub_ne_zero.mpr hs1]
  · rintro ⟨g, hg, hgeq⟩
    have hgA : AnalyticOnNhd ℂ g U := hg.analyticOnNhd isOpen_U
    set Φ : ℂ → ℂ := fun z => g z * riemannZeta₁ z - (z - 1) with hΦ
    have hΦA : AnalyticOnNhd ℂ Φ U := fun z hz =>
      ((hgA z hz).mul (differentiable_riemannZeta₁.analyticAt z)).sub (by fun_prop)
    have hΦ0 : Φ =ᶠ[nhds 2] 0 := by
      filter_upwards [one_lt_re_mem_nhds_two] with z hz
      have hz1 : z ≠ 1 := by rintro rfl; simp at hz
      have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
      simp only [hΦ, Pi.zero_apply, hgeq z hz, riemannZeta₁_eq hz1]
      field_simp
      ring
    have hEq := hΦA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_U two_mem_U hΦ0
    refine Psi.rh_of_no_zeros fun s hs hs1 hz => ?_
    have := hEq (show s ∈ U from hs)
    simp only [hΦ, Pi.zero_apply, riemannZeta₁_eq_zero hs1 hz, mul_zero, zero_sub,
      neg_eq_zero] at this
    exact hs1 (sub_eq_zero.mp this)

/-- **RH iff `ζ'/ζ + 1/(s − 1)` continues holomorphically from `Re s > 1` to `Re s > 1/2`.** -/
theorem riemannHypothesis_iff_logDeriv_continuation :
    RiemannHypothesis ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → g s = deriv riemannZeta s / riemannZeta s + (s - 1)⁻¹ := by
  set h := riemannZeta₁ with hh
  have hhA : ∀ z, AnalyticAt ℂ h z := fun z => differentiable_riemannZeta₁.analyticAt z
  -- on Re s > 1: h'/h = ζ'/ζ + 1/(s − 1)
  have key : ∀ z : ℂ, 1 < z.re →
      deriv h z = (deriv riemannZeta z / riemannZeta z + (z - 1)⁻¹) * h z := by
    intro z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    have hd := deriv_riemannZeta_eq_neg_inv_sub_sq_mul_add hz1
    have hhz : h z = (z - 1) * riemannZeta z := riemannZeta₁_eq hz1
    rw [hd, show riemannZeta₁ = h from rfl, hhz]
    field_simp
    ring
  constructor
  · intro hRH
    refine ⟨fun s => deriv h s / h s, fun s hs => ?_, fun s hs => ?_⟩
    · exact ((hhA s).deriv.differentiableAt.div (hhA s).differentiableAt
        (riemannZeta₁_ne_zero hRH hs)).differentiableWithinAt
    · have hne : h s ≠ 0 := riemannZeta₁_ne_zero hRH (by linarith)
      simp only
      rw [key s hs]
      field_simp
  · rintro ⟨g, hg, hgeq⟩
    have hgA : AnalyticOnNhd ℂ g U := hg.analyticOnNhd isOpen_U
    set Φ : ℂ → ℂ := fun z => deriv h z - g z * h z with hΦ
    have hΦA : AnalyticOnNhd ℂ Φ U := fun z hz => (hhA z).deriv.sub ((hgA z hz).mul (hhA z))
    have hΦ0 : Φ =ᶠ[nhds 2] 0 := by
      filter_upwards [one_lt_re_mem_nhds_two] with z hz
      simp only [hΦ, Pi.zero_apply, hgeq z hz, key z hz, sub_self]
    have hEq := hΦA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_U two_mem_U hΦ0
    refine Psi.rh_of_no_zeros fun s hs hs1 hz => ?_
    have hρ : h s = 0 := riemannZeta₁_eq_zero hs1 hz
    have hloc : deriv h =ᶠ[nhds s] h * g := by
      filter_upwards [isOpen_U.mem_nhds (show s ∈ U from hs)] with z hz
      have := hEq hz
      simp only [hΦ, Pi.zero_apply, Pi.mul_apply] at this ⊢
      linear_combination this
    have hord := analyticOrderAt_congr hloc
    rw [analyticOrderAt_mul (hhA s) (hgA s hs)] at hord
    have hder := (hhA s).analyticOrderAt_deriv_add_one
    simp only [hρ, sub_zero] at hder
    have hfin : analyticOrderAt h s ≠ ⊤ := by
      refine (AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (U := Set.univ)
        (fun z _ => hhA z) isPreconnected_univ trivial trivial ?_)
      rw [(hhA 1).analyticOrderAt_eq_zero.mpr (by simp [hh])]
      simp
    have hfin' : analyticOrderAt (deriv h) s ≠ ⊤ := by
      intro htop; rw [htop] at hder; simp at hder; exact hfin hder.symm
    have : analyticOrderAt (deriv h) s + 1 ≤ analyticOrderAt (deriv h) s := by
      calc analyticOrderAt (deriv h) s + 1 = analyticOrderAt h s := hder
        _ ≤ analyticOrderAt h s + analyticOrderAt g s := le_self_add
        _ = analyticOrderAt (deriv h) s := hord.symm
    exact absurd this (not_le.mpr (ENat.lt_add_one_iff hfin' |>.mpr le_rfl))

end LeanClassics.ZetaContinuation
