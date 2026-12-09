/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LiouvilleOmega.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.Polya

/-!
# Liouville's function: `L(N) = ∑_{n ≤ N} λ(n)` is not `O(N^α)` for any `α < 1/2`

`liouville_not_isBigO`: unconditional. Unlike `MertensOmega.mertens_not_isBigO`, no zero of ζ is
needed: the obstruction is the pole of `ζ(2s)` at `s = 1/2`.

Proof. Abel summation (`Polya.E_eq`) gives `ζ(2s)/ζ(s) = s L(L, s + 1) + E(s)` on `Re s > 1`, with
`E` holomorphic on `Re s > 0` (`Polya.E_differentiableOn`). If `|L(n)| ≤ C n^β` for all `n ≥ 1`,
`0 ≤ β < 1/2`, the L-series of `L` converges absolutely on `Re w > 1 + β`, so
`F(s) = s L(L, s + 1) + E(s)` is holomorphic on `Re s > β`. With `h = riemannZeta₁ = (s − 1)ζ(s)`,
  `Ψ(s) = (2s − 1) h(s) F(s) − (s − 1) h(2s)`
vanishes on `Re s > 1`, hence on `Re s > β` (identity theorem). At `s = 1/2` it equals
`−(−1/2) h(1) = 1/2`, a contradiction.
-/

open Complex Filter Topology LSeries Asymptotics
open ArithmeticFunction (liouville)

noncomputable section

namespace LeanClassics.LiouvilleOmega

open LeanClassics.LiouvilleLSeries (Lr Lc abs_Lr_le norm_Lc Lr_eq_icc)
open LeanClassics.Polya (E E_eq E_differentiableOn)

section
variable {β C : ℝ} (hβ0 : 0 ≤ β) (hC : ∀ n : ℕ, n ≠ 0 → |Lr n| ≤ C * (n : ℝ) ^ β)
include hβ0 hC

omit hβ0 in
lemma LSeriesSummable_Lc {w : ℂ} (hw : 1 + β < w.re) : LSeriesSummable Lc w :=
  LSeriesSummable_of_le_const_mul_rpow (x := 1 + β) hw
    ⟨C, fun n hn => by rw [norm_Lc, show 1 + β - 1 = β by ring]; exact hC n hn⟩

omit hβ0 in
lemma abscissa_Lc_le : abscissaOfAbsConv Lc ≤ ((1 + β : ℝ) : EReal) :=
  abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
    LSeriesSummable_Lc hC (by simpa using hy)

/-- `F(s) = s L(L, s + 1) + E(s)`. -/
def F (s : ℂ) : ℂ := s * LSeries Lc (s + 1) + E s

omit hβ0 hC in
lemma F_eq {s : ℂ} (hs : 1 < s.re) : F s = riemannZeta (2 * s) / riemannZeta s := by
  rw [F, E_eq hs]; ring

lemma F_differentiableAt {s : ℂ} (hs : β < s.re) : DifferentiableAt ℂ F s := by
  have hs1 : 1 + β < (s + 1).re := by simp; linarith
  have hL : DifferentiableAt ℂ (LSeries Lc) (s + 1) :=
    (LSeries_hasDerivAt ((abscissa_Lc_le hC).trans_lt
      (by exact_mod_cast hs1))).differentiableAt
  have hL' : DifferentiableAt ℂ (fun s => LSeries Lc (s + 1)) s :=
    hL.comp (f := fun s : ℂ => s + 1) s (differentiableAt_id.add_const (1 : ℂ))
  have hE : DifferentiableAt ℂ E s :=
    E_differentiableOn.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show 0 < s.re by linarith))
  exact (differentiableAt_id.mul hL').add hE

lemma false_of_bound (hβ : β < 1 / 2) : False := by
  set U : Set ℂ := {z | β < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  set Ψ : ℂ → ℂ := fun z =>
    (2 * z - 1) * riemannZeta₁ z * F z - (z - 1) * riemannZeta₁ (2 * z) with hΨ
  have hΨd : DifferentiableOn ℂ Ψ U := fun z hz =>
    ((((differentiableAt_id.const_mul 2).sub_const 1).mul (differentiable_riemannZeta₁ z)).mul
      (F_differentiableAt hβ0 hC hz) |>.sub ((differentiableAt_id.sub_const 1).mul
        ((differentiable_riemannZeta₁ (2 * z)).comp z
          (differentiableAt_id.const_mul 2)))).differentiableWithinAt
  have hΨ0 : Ψ =ᶠ[𝓝 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz : 1 < z.re := hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have h2z1 : 2 * z ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have hζ := riemannZeta_ne_zero_of_one_lt_re hz
    have e1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    have e2 : riemannZeta₁ (2 * z) = (2 * z - 1) * riemannZeta (2 * z) := by
      rw [riemannZeta_eq_inv_sub_mul h2z1]; field_simp [sub_ne_zero.mpr h2z1]
    simp only [hΨ, Pi.zero_apply, F_eq hz, e1, e2]
    field_simp
    ring
  have hEq := (hΨd.analyticOnNhd hUo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2 : ℂ) ∈ U by simp [hU]; linarith) hΨ0
  have h := hEq (show ((1 : ℂ) / 2) ∈ U by simp [hU]; linarith)
  simp only [hΨ, Pi.zero_apply, show (2 : ℂ) * (1 / 2) = 1 by norm_num, riemannZeta₁_one] at h
  norm_num at h

end

/-- **Liouville's summatory function is not `O(N^α)` for any `α < 1/2`.** -/
theorem liouville_not_isBigO {α : ℝ} (hα : α < 1 / 2) :
    ¬ (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ α := by
  intro hL
  set β := max α 0 with hβ
  have hβ0 : 0 ≤ β := le_max_right _ _
  have hβ2 : β < 1 / 2 := max_lt hα (by norm_num)
  obtain ⟨C, hCe⟩ := hL.bound
  obtain ⟨N, hN⟩ := eventually_atTop.1 hCe
  refine false_of_bound (C := |C| + N) hβ0 (fun n hn => ?_) hβ2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hpow1 : 1 ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1 hβ0
  have hαβ : (n : ℝ) ^ α ≤ (n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
  have hp0 : 0 ≤ (n : ℝ) ^ α := Real.rpow_nonneg (by linarith) _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rcases le_or_gt N n with hnN | hnN
  · have h := hN n hnN
    rw [Lr_eq_icc, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0] at h
    calc |Lr n| ≤ C * (n : ℝ) ^ α := h
      _ ≤ |C| * (n : ℝ) ^ β := mul_le_mul (le_abs_self C) hαβ hp0 (abs_nonneg C)
      _ ≤ (|C| + N) * (n : ℝ) ^ β := by gcongr; linarith
  · have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN.le
    calc |Lr n| ≤ n := abs_Lr_le n
      _ ≤ N * 1 := by linarith
      _ ≤ (|C| + N) * (n : ℝ) ^ β := by
          gcongr
          linarith [abs_nonneg C]

end LeanClassics.LiouvilleOmega
