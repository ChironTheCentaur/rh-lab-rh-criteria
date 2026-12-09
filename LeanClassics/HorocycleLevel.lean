/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HorocycleLevel.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib
import LeanClassics.HorocycleTotient
import LeanClassics.HorocycleUnfold
import LeanClassics.HorocycleRateCor
import LeanClassics.HorocycleSep

/-!
# Horocycle tangent, rung H4: the horocycle-level converse, and the criterion at every `b`

`HoroRate b`: for every smooth `ψ` supported in `[a, B] ⊂ (0, ∞)` the average of `E(·|ψ)` over the closed horocycle at
height `y = X⁻²` is `ψ(y) + c₁ + c₀ X⁻¹ + O(X^{b−2+ε})` for every `ε > 0` (the conclusion of
`HorocycleRateCor.horocycle_rate`, with `c₁, c₀` depending on `ψ`).

* `zeroFreeRight_of_horoRate`: `0 ≤ b` and `HoroRate b` give `ZeroFreeRight b`.
* `zeroFreeRight_iff_horoRate`: for `0 ≤ b < 1`, `ZeroFreeRight b ↔ HoroRate b`. At `b = 1/2` this is the shape of
  Zagier's criterion (RH iff error `O(y^{3/4−ε})`).

Why the arithmetic converse (`HorocycleConverse`) is not enough: every unfolded weight `g_ψ(u) = G(u²)`,
`G(w) = ∫ κ(s² + w) ds`, `κ(w) = ψ(1/w)`, is real-analytic at `0` with non-vanishing Taylor data, so no combination of
them is supported away from `0`; the converse has to be run on the Mellin side.

Route.
* L2. From the rate, `T(X) = ∑ (φ(c)/c) g_ψ(c/X) = c₁ X + c₀ + O(X^{b−1+ε})` (`T_rate`, via H3b `integral_Eh_X`). The
  dilation difference `V = g − g(·/2)` kills `c₀`, and `W = V/u` (`Wd`) is continuous, `0` at `0` (`g` even), and
  supported in `[0, A]` (`Wd_weak`); `S_W(X) = X (T(X) − T(2X)) = −c₁ X² + O(X^{b+ε})` (`S_Wd_rate`).
* L1. Landau's step for such weights (`mellin_vanish_weak`, H1's argument with the Mellin transform analytic on
  `Re s > 0 ⊇ Re s > b`): `𝓜W(ρ) = 0` at a zero `ρ` with `b < Re ρ < 1`.
* N. Separation (`horoSeparates`, using `HorocycleSep.mellin_G_sub`): with `p = (ρ − 1)/2`,
  `𝓜W(ρ) = ½ ((4^p − 1)/p) B(p + 1, 1/2) (−ρ/2) 𝓜κ(ρ/2)`; every factor is non-zero for `0 < Re ρ < 1`, and `κ` is
  chosen with `𝓜κ(ρ/2) ≠ 0` (`HorocycleTotient.exists_testWeight_mellin_ne_zero`).

`E` is the coset-sum model of `HorocycleUnfold` (as in `HorocycleRateCor`); that its rows index `Γ_∞\Γ` is standard and
not formalised. Nothing here is claimed new.
-/

open Complex Real Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

noncomputable section

namespace LeanClassics.HorocycleLevel

open LeanClassics.HorocycleTotient (ZeroFreeRight S riemannZeta₁_eq' zeta_sub_one_ne_zero mellin_comp_div
  mellinConvergent_comp_div indicator_part)

variable {b : ℝ}

/-! ### L1: Landau's step for weights whose support may touch `0` -/

section weak

/-- A weak weight: continuous, and on `(0, ∞)` supported in `(0, A]`. -/
structure WeakWeight (W : ℝ → ℝ) : Prop where
  cont : Continuous W
  bound : ∃ A : ℝ, 0 < A ∧ ∀ x, 0 < x → W x ≠ 0 → x ≤ A

variable {W : ℝ → ℝ}

lemma S_eq_sum' {A : ℝ} (hA0 : 0 < A) (hA : ∀ x, 0 < x → W x ≠ 0 → x ≤ A) {X : ℝ} (hX : 0 < X)
    {N : ℕ} (hN : A * X < N) : S W X = ∑ n ∈ Finset.range N, (n.totient : ℝ) * W (n / X) := by
  unfold S
  refine tsum_eq_sum (fun n hn => ?_)
  simp only [Finset.mem_range, not_lt] at hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hAX : 0 < A * X := mul_pos hA0 hX
  have hpos : 0 < (n : ℝ) / X := div_pos (by linarith) hX
  by_contra hne
  have hW : W (n / X) ≠ 0 := by
    intro h; apply hne; rw [h, mul_zero]
  have h1 := hA _ hpos hW
  rw [div_le_iff₀ hX] at h1
  linarith

lemma S_eq_zero' {A : ℝ} (hA0 : 0 < A) (hA : ∀ x, 0 < x → W x ≠ 0 → x ≤ A) {X : ℝ} (hX : 0 < X)
    (hXA : A * X < 1) : S W X = 0 := by
  rw [S_eq_sum' hA0 hA hX (N := 1) (by exact_mod_cast hXA)]
  simp

lemma S_continuousOn' (hW : WeakWeight W) : ContinuousOn (S W) (Ioi 0) := by
  obtain ⟨A, hA0, hA⟩ := hW.bound
  intro X0 hX0
  have hX0 : 0 < X0 := hX0
  obtain ⟨N, hN⟩ := exists_nat_gt (A * (2 * X0))
  have hev : (fun X => ∑ n ∈ Finset.range N, (n.totient : ℝ) * W (n / X)) =ᶠ[𝓝 X0] S W := by
    filter_upwards [Ioo_mem_nhds (by linarith : X0 / 2 < X0) (by linarith : X0 < 2 * X0)] with X hX
    refine (S_eq_sum' hA0 hA (by linarith [hX.1, half_pos hX0]) (lt_of_le_of_lt ?_ hN)).symm
    exact mul_le_mul_of_nonneg_left hX.2.le hA0.le
  refine (ContinuousAt.congr ?_ hev).continuousWithinAt
  refine tendsto_finsetSum _ (fun n _ => ?_)
  exact continuousAt_const.mul (hW.cont.continuousAt.comp
    (continuousAt_const.div continuousAt_id hX0.ne'))

/-- `W` as a complex function. -/
def Wc (W : ℝ → ℝ) : ℝ → ℂ := fun t => (W t : ℂ)

/-- `|W|` as a complex function. -/
def Wa (W : ℝ → ℝ) : ℝ → ℂ := fun t => ((|W t| : ℝ) : ℂ)

lemma zero_atTop' {V : ℝ → ℂ} {A : ℝ} (hA : ∀ x, 0 < x → V x ≠ 0 → x ≤ A) (hA0 : 0 < A) :
    V =ᶠ[atTop] fun _ => 0 := by
  filter_upwards [eventually_gt_atTop A] with x hx
  by_contra h
  linarith [hA x (by linarith) h]

lemma bdd_nhdsGT {V : ℝ → ℂ} (hc : Continuous V) : V =O[𝓝[>] 0] fun x : ℝ => x ^ (-(0:ℝ)) := by
  have h1 : V =O[𝓝 0] (fun _ : ℝ => (1:ℝ)) := (hc.tendsto 0).isBigO_one ℝ
  refine (h1.mono nhdsWithin_le_nhds).congr' (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp

lemma mellinConvergent_weak {V : ℝ → ℂ} {A : ℝ} (hc : Continuous V) (hA0 : 0 < A)
    (hA : ∀ x, 0 < x → V x ≠ 0 → x ≤ A) {s : ℂ} (hs : 0 < s.re) : MellinConvergent V s :=
  mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0)
    (hc.locallyIntegrable.locallyIntegrableOn _)
    ((zero_atTop' hA hA0).trans_isBigO (isBigO_zero _ _)) (by linarith) (bdd_nhdsGT hc) hs

lemma mellin_differentiableAt_weak {V : ℝ → ℂ} {A : ℝ} (hc : Continuous V) (hA0 : 0 < A)
    (hA : ∀ x, 0 < x → V x ≠ 0 → x ≤ A) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (mellin V) s :=
  mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := 0)
    (hc.locallyIntegrable.locallyIntegrableOn _)
    ((zero_atTop' hA hA0).trans_isBigO (isBigO_zero _ _)) (by linarith) (bdd_nhdsGT hc) hs

lemma Wc_bound (hW : WeakWeight W) :
    ∃ A : ℝ, 0 < A ∧ (∀ x, 0 < x → Wc W x ≠ 0 → x ≤ A) ∧ (∀ x, 0 < x → Wa W x ≠ 0 → x ≤ A) := by
  obtain ⟨A, hA0, hA⟩ := hW.bound
  refine ⟨A, hA0, fun x hx h => hA x hx ?_, fun x hx h => hA x hx ?_⟩
  · intro h'; exact h (by simp [Wc, h'])
  · intro h'; exact h (by simp [Wa, h'])

lemma Wc_cont (hW : WeakWeight W) : Continuous (Wc W) := continuous_ofReal.comp hW.cont

lemma Wa_cont (hW : WeakWeight W) : Continuous (Wa W) := continuous_ofReal.comp hW.cont.abs

/-! The remainder `f = S − c t² 1_{t>1}` and `g(s) = 𝓜f(−s)`, as in `HorocycleTotient`. -/

variable (c : ℝ)

/-- `f(t) = S_W(t) − c t² 1_{t > 1}`. -/
def fr (W : ℝ → ℝ) (c : ℝ) : ℝ → ℂ := fun t =>
  (S W t : ℂ) - (Ioi (1 : ℝ)).indicator (fun t : ℝ => (c : ℂ) * (t : ℂ) ^ 2) t

/-- `g(s) = 𝓜f(−s)`. -/
def gr (W : ℝ → ℝ) (c : ℝ) (s : ℂ) : ℂ := mellin (fr W c) (-s)

lemma fr_locallyIntegrableOn (hW : WeakWeight W) : LocallyIntegrableOn (fr W c) (Ioi 0) := by
  refine LocallyIntegrableOn.sub ?_ ?_
  · exact (continuous_ofReal.comp_continuousOn (S_continuousOn' hW)).locallyIntegrableOn
      measurableSet_Ioi
  · exact ((by fun_prop : Continuous fun t : ℝ => (c : ℂ) * (t : ℂ) ^ 2).locallyIntegrable.indicator
      measurableSet_Ioi).locallyIntegrableOn _

lemma fr_nhdsGT (hW : WeakWeight W) : fr W c =ᶠ[𝓝[>] 0] fun _ => 0 := by
  obtain ⟨A, hA0, hA⟩ := hW.bound
  have hδ : (0 : ℝ) < 1 / (A + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (by rw [div_le_one (by linarith)]; linarith)
  have hAt : A * t < 1 := by
    have := ht.2
    rw [lt_div_iff₀ (by linarith)] at this
    nlinarith [ht.1]
  simp only [fr, S_eq_zero' hA0 hA ht.1 hAt, ofReal_zero, zero_sub, neg_eq_zero]
  exact indicator_of_notMem (by simpa using ht1.le) _

lemma fr_isBigO (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε))
    {r : ℝ} (hr : b < r) : fr W c =O[atTop] fun t : ℝ => t ^ r := by
  have h := hR (r - b) (by linarith)
  rw [show b + (r - b) = r by ring] at h
  have hev : fr W c =ᶠ[atTop] fun t => ((S W t - c * t ^ 2 : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [fr, indicator_of_mem (show t ∈ Ioi (1:ℝ) from ht)]
  exact hev.trans_isBigO (isBigO_ofReal_left.mpr h)

lemma gr_differentiableAt (hW : WeakWeight W)
    (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε))
    {s : ℂ} (hs : b < s.re) : DifferentiableAt ℂ (gr W c) s := by
  have hm : DifferentiableAt ℂ (mellin (fr W c)) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -((s.re + b) / 2)) (b := -s.re - 1)
      (fr_locallyIntegrableOn c hW) ?_ ?_ ((fr_nhdsGT c hW).trans_isBigO (isBigO_zero _ _)) ?_
    · simpa using fr_isBigO c hR (r := (s.re + b) / 2) (by linarith)
    · simp; linarith
    · simp
  exact hm.comp s differentiableAt_id.neg

lemma mellinConvergent_fr (hW : WeakWeight W)
    (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε))
    {s : ℂ} (hs : b < s.re) : MellinConvergent (fr W c) (-s) :=
  mellinConvergent_of_isBigO_rpow (a := -((s.re + b) / 2)) (b := -s.re - 1)
    (fr_locallyIntegrableOn c hW) (by simpa using fr_isBigO c hR (r := (s.re + b) / 2) (by linarith))
    (by simp; linarith) ((fr_nhdsGT c hW).trans_isBigO (isBigO_zero _ _)) (by simp)

/-- The `n`-th summand of the Mellin integrand of `S`. -/
def Fn (W : ℝ → ℝ) (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) • ((n.totient : ℂ) * Wc W (n / t))

lemma Fn_integrable (hW : WeakWeight W) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    Integrable (Fn W s n) (volume.restrict (Ioi 0)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Fn W s 0 = 0 := by funext t; simp [Fn]
    rw [this]; exact integrable_zero _ _ _
  obtain ⟨A, hA0, hb, -⟩ := Wc_bound hW
  have h := (mellinConvergent_comp_div (V := Wc W) (s := s) (n := (n : ℝ)) (by exact_mod_cast hn)
    (mellinConvergent_weak (Wc_cont hW) hA0 hb hs)).const_smul (n.totient : ℂ)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Fn, smul_eq_mul]

lemma integral_Fn (s : ℂ) (n : ℕ) :
    ∫ t in Ioi (0:ℝ), Fn W s n t =
      LSeries.term (fun n => (n.totient : ℂ)) s n * mellin (Wc W) s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Fn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∫ t in Ioi (0:ℝ), Fn W s n t =
      (n.totient : ℂ) * mellin (fun t => Wc W ((n : ℝ) / t)) (-s) := by
    rw [mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [Fn, smul_eq_mul]; ring
  rw [h1, mellin_comp_div _ _ hn', LSeries.term_of_ne_zero hn.ne', cpow_neg, ofReal_natCast]
  field_simp

lemma norm_integral_Fn_le (hW : WeakWeight W) {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0:ℝ), ‖Fn W s n t‖ ≤
      (n : ℝ) ^ (1 - s.re) * ‖mellin (Wa W) (s.re : ℂ)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Fn, Nat.totient_zero, Nat.cast_zero, zero_mul, smul_zero, norm_zero, integral_zero]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (norm_nonneg _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨A, hA0, -, hb⟩ := Wc_bound hW
  set σ : ℝ := s.re
  have hpt : EqOn (fun t => ‖Fn W s n t‖)
      (fun t => RCLike.re ((n.totient : ℂ) * ((t : ℂ) ^ (-(σ : ℂ) - 1) • Wa W ((n : ℝ) / t))))
      (Ioi 0) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hc : (t : ℂ) ^ (-(σ : ℂ) - 1) = ((t ^ (-σ - 1) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht'.le]; push_cast; ring_nf
    simp only [Fn, Wa, Wc, norm_mul, norm_cpow_eq_rpow_re_of_pos ht', smul_eq_mul, hc,
      RCLike.re_to_complex, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_mul, ofReal_re]
    simp [σ]; ring
  have hconv := mellinConvergent_comp_div (V := Wa W) (s := (σ : ℂ)) (n := (n : ℝ)) hn'
    (mellinConvergent_weak (Wa_cont hW) hA0 hb (by simpa using hs))
  have hint : Integrable (fun t : ℝ => (n.totient : ℂ) * ((t : ℂ) ^ (-(σ : ℂ) - 1) •
      Wa W ((n : ℝ) / t))) (volume.restrict (Ioi 0)) := hconv.const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_re hint, integral_const_mul,
    ← mellin, mellin_comp_div _ _ hn']
  refine (RCLike.re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast,
    norm_cpow_eq_rpow_re_of_pos hn', neg_re, ofReal_re]
  have htot : (n.totient : ℝ) ≤ n := by exact_mod_cast Nat.totient_le n
  have hpow : (n : ℝ) ^ (1 - σ) = n * (n : ℝ) ^ (-σ) := by
    rw [sub_eq_add_neg, Real.rpow_add hn', Real.rpow_one]
  rw [hpow, ← mul_assoc]
  gcongr

lemma integral_S' (hW : WeakWeight W) {s : ℂ} (hs : 2 < s.re) :
    ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (-s - 1) • (S W t : ℂ) =
      LSeries (fun n => (n.totient : ℂ)) s * mellin (Wc W) s := by
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • (S W t : ℂ) = ∑' n, Fn W s n t := by
    intro t
    simp only [S, ofReal_tsum, Fn, smul_eq_mul, Wc]
    rw [← tsum_mul_left]
    congr 1; funext n; push_cast; ring
  have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖Fn W s n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _))
      (fun n => norm_integral_Fn_le hW (by linarith) n) ?_
    exact (Real.summable_nat_rpow.mpr (by linarith)).mul_right _
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm (Fn_integrable hW (by linarith)) hsum]
  simp_rw [integral_Fn]
  rw [tsum_mul_right]
  rfl

theorem gr_eq (hW : WeakWeight W)
    (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε))
    (hb2 : b < 2) {s : ℂ} (hs : 2 < s.re) :
    gr W c s = LSeries (fun n => (n.totient : ℂ)) s * mellin (Wc W) s - c / (s - 2) := by
  obtain ⟨hQi, hQ⟩ := indicator_part c hs
  have hf := mellinConvergent_fr c hW hR (s := s) (by linarith)
  have hP : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • (S W t : ℂ)) (Ioi 0) := by
    refine (hf.add hQi).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, fr, smul_sub, sub_add_cancel]
  rw [gr, mellin]
  simp_rw [fr, smul_sub]
  rw [integral_sub hP hQi, integral_S' hW hs, hQ]

/-- **Landau's step for a weak weight.** If `S_W(X) = c X² + O(X^{b+ε})` (`0 ≤ b`), then `𝓜W(ρ) = 0` at every
zero `ρ` of ζ with `b < Re ρ < 1`. -/
lemma mellin_vanish_weak (hW : WeakWeight W)
    (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε)) {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hbρ : b < ρ.re) (hρ1 : ρ.re < 1) (hb0 : 0 ≤ b) :
    mellin (Wc W) ρ = 0 := by
  obtain ⟨A, hA0, hbc, -⟩ := Wc_bound hW
  set U : Set ℂ := {z | b < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hgA : AnalyticOnNhd ℂ (gr W c) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (gr_differentiableAt c hW hR hz).differentiableWithinAt) hUo
  have hhA : ∀ z, AnalyticAt ℂ riemannZeta₁ z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hMA : AnalyticOnNhd ℂ (mellin (Wc W)) U :=
    DifferentiableOn.analyticOnNhd (fun z hz =>
      (mellin_differentiableAt_weak (Wc_cont hW) hA0 hbc
        (lt_of_le_of_lt hb0 hz)).differentiableWithinAt) hUo
  set Φ : ℂ → ℂ := fun z => (z - 1) * riemannZeta₁ (z - 1) * mellin (Wc W) z -
      riemannZeta₁ z * ((z - 2) * gr W c z + c) with hΦ
  have hΦA : AnalyticOnNhd ℂ Φ U := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun z => riemannZeta₁ (z - 1)) z :=
      (differentiable_riemannZeta₁.comp (differentiable_id.sub_const 1)).analyticAt z
    exact (((analyticAt_id.sub analyticAt_const).mul h1).mul (hMA z hz)).sub
      ((hhA z).mul (((analyticAt_id.sub analyticAt_const).mul (hgA z hz)).add analyticAt_const))
  have hΦ0 : Φ =ᶠ[𝓝 3] 0 := by
    have : {z : ℂ | 2 < z.re} ∈ 𝓝 (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; norm_num)
    filter_upwards [this] with z hz
    have hz : 2 < z.re := hz
    have hz1 : z ≠ 1 := by rintro rfl; norm_num at hz
    have hz2 : z - 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hz1' : z - 1 ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by linarith)
    have hgz := gr_eq c hW hR (by linarith) hz
    rw [SigmaTotientLSeries.LSeries_totient hz] at hgz
    simp only [hΦ, Pi.zero_apply, hgz, riemannZeta₁_eq' hz1, riemannZeta₁_eq' hz1']
    field_simp
    ring
  have hEq := hΦA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc.isPreconnected
    (show (3 : ℂ) ∈ U by simp [hU]; linarith) hΦ0
  have hρU : ρ ∈ U := hbρ
  have hΦρ := hEq hρU
  have hρ1' : ρ ≠ 1 := by rintro rfl; simp at hρ1
  have hh0 : riemannZeta₁ ρ = 0 := by rw [riemannZeta₁_eq' hρ1', hz, mul_zero]
  simp only [hΦ, Pi.zero_apply, hh0, zero_mul, sub_zero] at hΦρ
  have hρ2 : ρ - 1 ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [riemannZeta₁_eq' hρ2] at hΦρ
  have hne1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1'
  have hne2 : ρ - 1 - 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne3 := zeta_sub_one_ne_zero (ρ := ρ) (by linarith) hρ1
  have hprod : (ρ - 1) * ((ρ - 1 - 1) * riemannZeta (ρ - 1)) ≠ 0 :=
    mul_ne_zero hne1 (mul_ne_zero hne2 hne3)
  rcases mul_eq_zero.mp hΦρ with h1 | h1
  · exact absurd h1 hprod
  · exact h1

end weak

/-! ### L2: the horocycle rate gives a totient-sum rate for `W = (g_ψ − g_ψ(·/2))/u` -/

section rate

open LeanClassics.HorocycleUnfold

/-- The horocycle rate at `b`: the conclusion of `HorocycleRateCor.horocycle_rate`, for every admissible `ψ`. -/
def HoroRate (b : ℝ) : Prop := ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → ∀ a B : ℝ, 0 < a → 0 < B →
  (∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) → ∃ c₁ c₀ : ℝ, ∀ ε > 0,
    (fun X : ℝ => (∫ x in (0:ℝ)..1, Eh ψ x (1 / X ^ 2)) - ψ (1 / X ^ 2) - c₁ - c₀ * X⁻¹)
      =O[atTop] fun X : ℝ => X ^ (b - 2 + ε)

/-- `T_g(X) = ∑_{c ≥ 1} (φ(c)/c) g(c/X)`. -/
def Tg (g : ℝ → ℝ) (X : ℝ) : ℝ := ∑' c : ℕ, ((c.totient : ℝ) / c) * g (c / X)

/-- The dilation difference `V = g − g(·/2)` divided by `u`. -/
def Wd (g : ℝ → ℝ) : ℝ → ℝ := fun u => (g u - g (u / 2)) / u

lemma gW_even (ψ : ℝ → ℝ) (v : ℝ) : gW ψ (-v) = gW ψ v := by
  unfold gW; simp

variable {ψ : ℝ → ℝ} {a B : ℝ}

lemma T_rate (h : HoroRate b) (hs : ContDiff ℝ ∞ ψ) (ha : 0 < a) (hB : 0 < B)
    (hb : ∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) :
    ∃ c₁ c₀ : ℝ, ∀ ε > 0,
      (fun X : ℝ => Tg (gW ψ) X - c₁ * X - c₀) =O[atTop] fun X : ℝ => X ^ (b - 1 + ε) := by
  obtain ⟨c₁, c₀, hc⟩ := h ψ hs a B ha hB hb
  refine ⟨c₁, c₀, fun ε hε => ?_⟩
  have hprod := (isBigO_refl (fun X : ℝ => X) atTop).mul (hc ε hε)
  refine hprod.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [integral_Eh_X hs.continuous ha (fun v hv => (hb v hv).1) hX]
    unfold Tg
    field_simp
    ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [show b - 2 + ε = (b - 1 + ε) - 1 by ring, Real.rpow_sub_one hX.ne']
    field_simp

lemma exists_bound_of_compact {g : ℝ → ℝ} (hgc : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ v, g v ≠ 0 → |v| ≤ R := by
  obtain ⟨R, hR⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun v hv => ?_⟩
  have := hR (subset_tsupport g hv)
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

lemma deriv_even_zero {g : ℝ → ℝ} (he : ∀ v, g (-v) = g v) : deriv g 0 = 0 := by
  have h1 : deriv (fun x => g (-x)) 0 = -deriv g (-0) := deriv_comp_neg (f := g) 0
  have h2 : (fun x => g (-x)) = g := funext he
  rw [h2, neg_zero] at h1
  linarith

lemma Wd_continuous {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (he : ∀ v, g (-v) = g v) :
    Continuous (Wd g) := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · rw [← continuousWithinAt_compl_self]
    set V : ℝ → ℝ := fun u => g u - g (u / 2)
    have hd : Differentiable ℝ g := hg.differentiable (by simp)
    have hV : HasDerivAt V (deriv g 0 - deriv g (0 / 2) * (1 / 2)) 0 := by
      refine (hd 0).hasDerivAt.sub ?_
      have := (hd (0 / 2)).hasDerivAt.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).div_const 2)
      simpa [Function.comp_def] using this
    have hV0 : deriv g 0 - deriv g (0 / 2) * (1 / 2) = 0 := by
      rw [zero_div, deriv_even_zero he]; ring
    rw [hV0, hasDerivAt_iff_tendsto_slope_zero] at hV
    have hW0 : Wd g 0 = 0 := by simp [Wd]
    rw [ContinuousWithinAt, hW0]
    refine hV.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [V, Wd, zero_add, zero_div, sub_self, sub_zero, smul_eq_mul]
    ring
  · unfold Wd
    exact ((hg.continuous.sub (hg.continuous.comp (continuous_id.div_const 2))).continuousAt).div
      continuousAt_id hu

lemma Wd_weak {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (he : ∀ v, g (-v) = g v) : WeakWeight (Wd g) := by
  obtain ⟨R, hR0, hR⟩ := exists_bound_of_compact hgc
  refine ⟨Wd_continuous hg he, 2 * R, by linarith, fun x hx hne => ?_⟩
  unfold Wd at hne
  by_cases h1 : g x = 0
  · have h2 : g (x / 2) ≠ 0 := by intro h; apply hne; rw [h1, h]; simp
    have := hR _ h2
    rw [abs_of_pos (by positivity)] at this
    linarith
  · have := hR _ h1
    rw [abs_of_pos hx] at this
    linarith

lemma tsum_range {f : ℕ → ℝ} (N : ℕ) (h : ∀ n, N ≤ n → f n = 0) :
    ∑' n, f n = ∑ n ∈ Finset.range N, f n :=
  tsum_eq_sum (fun n hn => h n (by simpa using hn))

lemma S_Wd {g : ℝ → ℝ} (hgc : HasCompactSupport g) {X : ℝ} (hX : 0 < X) :
    S (Wd g) X = X * (Tg g X - Tg g (2 * X)) := by
  obtain ⟨R, hR0, hR⟩ := exists_bound_of_compact hgc
  obtain ⟨N, hN⟩ := exists_nat_gt (R * (2 * X))
  have hz : ∀ n : ℕ, N ≤ n → ∀ Y, 0 < Y → Y ≤ 2 * X → g (n / Y) = 0 := by
    intro n hn Y hY0 hY
    by_contra hne
    have := hR _ hne
    rw [abs_of_nonneg (by positivity), div_le_iff₀ hY0] at this
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  unfold S Tg
  rw [tsum_range N (fun n hn => by simp [Wd, hz n hn X hX (by linarith), hz n hn (2 * X) (by linarith) le_rfl,
      div_div, mul_comm X 2]),
    tsum_range N (fun n hn => by simp [hz n hn X hX (by linarith)]),
    tsum_range N (fun n hn => by simp [hz n hn (2 * X) (by linarith) le_rfl]),
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Wd]
  rw [div_div, mul_comm X 2]
  field_simp

lemma S_Wd_rate (h : HoroRate b) (hs : ContDiff ℝ ∞ ψ) (ha : 0 < a) (hB : 0 < B)
    (hb : ∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) :
    ∃ c : ℝ, ∀ ε > 0,
      (fun X : ℝ => S (Wd (gW ψ)) X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε) := by
  obtain ⟨-, hgc⟩ := LeanClassics.HorocycleRateCor.gW_smooth hs ha hB hb
  obtain ⟨c₁, c₀, hc⟩ := T_rate h hs ha hB hb
  refine ⟨-c₁, fun ε hε => ?_⟩
  have h1 := hc ε hε
  have h2 : (fun X : ℝ => Tg (gW ψ) (2 * X) - c₁ * (2 * X) - c₀) =O[atTop]
      fun X : ℝ => X ^ (b - 1 + ε) := by
    have := h1.comp_tendsto (tendsto_id.const_mul_atTop two_pos)
    refine this.trans ?_
    refine IsBigO.of_bound ((2:ℝ) ^ (b - 1 + ε)) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    simp only [Function.comp, id]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity), Real.mul_rpow (by norm_num) hX.le]
  have hprod := (isBigO_refl (fun X : ℝ => X) atTop).mul (h1.sub h2)
  refine hprod.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [S_Wd hgc hX]; ring
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [show b + ε = 1 + (b - 1 + ε) by ring, Real.rpow_add hX 1 (b - 1 + ε), Real.rpow_one]

/-- The separation property still to be discharged: at `ρ` some admissible `ψ` has `𝓜(W_ψ)(ρ) ≠ 0`. -/
def HoroSeparates (ρ : ℂ) : Prop := ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
  (∀ v, ψ v ≠ 0 → a ≤ v ∧ v ≤ B) ∧ mellin (Wc (Wd (gW ψ))) ρ ≠ 0

/-- **Horocycle-level converse, reduced to separation.** -/
theorem zeroFreeRight_of_horoRate_of_sep (hb0 : 0 ≤ b) (h : HoroRate b)
    (hsep : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → HoroSeparates ρ) : ZeroFreeRight b := by
  intro ρ hz
  by_contra hlt
  push Not at hlt
  have hρ1 : ρ.re < 1 := by
    by_contra h1
    push Not at h1
    exact riemannZeta_ne_zero_of_one_le_re h1 hz
  obtain ⟨ψ, hs, a, B, ha, hB, hb, hne⟩ := hsep ρ (by linarith) hρ1
  obtain ⟨hgs, hgc⟩ := LeanClassics.HorocycleRateCor.gW_smooth hs ha hB hb
  obtain ⟨c, hc⟩ := S_Wd_rate h hs ha hB hb
  exact hne (mellin_vanish_weak c (Wd_weak hgs hgc (gW_even ψ)) hc hz hlt hρ1 hb0)

/-! ### N: separation -/

lemma gW_inv (κ : ℝ → ℝ) (v : ℝ) : gW (fun t => κ (1 / t)) v = HorocycleSep.G κ (v ^ 2) := by
  unfold gW HorocycleSep.G
  simp only [one_div_one_div]

lemma mellin_Wd_gW (κ : ℝ → ℝ) (ρ : ℂ) :
    mellin (Wc (Wd (gW (fun t => κ (1 / t))))) ρ =
      (1 / 2 : ℂ) * mellin (fun w => ((HorocycleSep.G κ w - HorocycleSep.G κ (w / 4) : ℝ) : ℂ))
        ((ρ - 1) / 2) := by
  set H : ℝ → ℂ := fun w => ((HorocycleSep.G κ w - HorocycleSep.G κ (w / 4) : ℝ) : ℂ)
  have h1 : mellin (Wc (Wd (gW (fun t => κ (1 / t))))) ρ = mellin (fun t => H (t ^ (2:ℝ))) (ρ - 1) := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht : 0 < t := ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    simp only [Wc, Wd, gW_inv, H, smul_eq_mul, Real.rpow_two]
    rw [show (t / 2) ^ 2 = t ^ 2 / 4 by ring]
    have e : (t : ℂ) ^ (ρ - 1) = (t : ℂ) ^ (ρ - 1 - 1) * t := by
      rw [cpow_sub (ρ - 1) 1 ht0, cpow_one, div_mul_cancel₀ _ ht0]
    rw [e, ofReal_div, mul_assoc]
    congr 1
    field_simp
  rw [h1, mellin_comp_rpow H (ρ - 1) 2]
  norm_num

/-- **Separation.** For every `ρ` with `0 < Re ρ < 1` some admissible `ψ` has `𝓜(W_ψ)(ρ) ≠ 0`. -/
theorem horoSeparates {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) : HoroSeparates ρ := by
  obtain ⟨κ, hκ, hne⟩ := LeanClassics.HorocycleTotient.exists_testWeight_mellin_ne_zero (ρ / 2)
  obtain ⟨α, β, hα, hβ, hb⟩ := hκ.exists_bounds
  have hψs : ContDiff ℝ ∞ (fun t => κ (1 / t)) :=
    LeanClassics.HorocycleRateCor.contDiff_psi_inv hκ.smooth hα hβ hb
  have hψb : ∀ v, κ (1 / v) ≠ 0 → 1 / β ≤ v ∧ v ≤ 1 / α := by
    intro v hv
    obtain ⟨h1, h2⟩ := hb _ hv
    have hv0 : 0 < v := by
      by_contra hle; push Not at hle
      have : 1 / v ≤ 0 := by rw [one_div]; exact inv_nonpos.mpr hle
      linarith
    constructor
    · rw [div_le_iff₀ hβ]; rw [div_le_iff₀ hv0] at h2; linarith [mul_comm v β]
    · rw [le_div_iff₀ hα]; rw [le_div_iff₀ hv0] at h1; linarith [mul_comm v α]
  refine ⟨fun t => κ (1 / t), hψs, 1 / β, 1 / α, by positivity, by positivity, hψb, ?_⟩
  set p : ℂ := (ρ - 1) / 2 with hp
  have hpre : p.re = (ρ.re - 1) / 2 := by simp [hp]
  have hp1 : -1 < p.re := by rw [hpre]; linarith
  have hp0 : p ≠ 0 := by
    intro h; have := congrArg Complex.re h; rw [hpre] at this; simp at this; linarith
  rw [mellin_Wd_gW, HorocycleSep.mellin_G_sub hκ.smooth hα hb hp1 hp0]
  have hq : p + 1 / 2 = ρ / 2 := by rw [hp]; ring
  rw [hq]
  have hm : mellin (fun m => (κ m : ℂ)) (ρ / 2) ≠ 0 := hne
  have h4 : (4:ℂ) ^ p - 1 ≠ 0 := by
    intro h
    have h' : (4:ℂ) ^ p = 1 := sub_eq_zero.mp h
    have hn : ‖((4:ℝ):ℂ) ^ p‖ = (4:ℝ) ^ p.re := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num) _
    push_cast at hn
    rw [h', norm_one] at hn
    have : (4:ℝ) ^ p.re < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [hpre]; linarith)
    linarith
  have hB : betaIntegral (p + 1) (1 / 2) ≠ 0 :=
    HorocycleSep.beta_half_ne_zero (by simp [hpre]; linarith)
  have hρ2 : -(ρ / 2) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero h4 hp0) hB) hρ2) hm)

/-- **H4, horocycle-level converse.** If for every smooth `ψ` supported in `[a, B] ⊂ (0, ∞)` the average of
`E(·|ψ)` over the closed horocycle at height `y = X⁻²` is `ψ(y) + c₁ + c₀ X⁻¹ + O(X^{b−2+ε})` (`HoroRate b`,
`0 ≤ b`), then ζ has no zero with `Re s > b`. -/
theorem zeroFreeRight_of_horoRate (hb0 : 0 ≤ b) (h : HoroRate b) : ZeroFreeRight b :=
  zeroFreeRight_of_horoRate_of_sep hb0 h (fun _ h0 h1 => horoSeparates h0 h1)

/-- **The horocycle criterion at every `b`** (H4 corollary + horocycle-level converse): for `0 ≤ b < 1`, ζ has no
zero with `Re s > b` iff every admissible `ψ` has horocycle average `ψ(y) + c₁ + c₀ X⁻¹ + O(X^{b−2+ε})` at
`y = X⁻²`. At `b = 1/2` this is Zagier's criterion (error `O(y^{3/4−ε})`). -/
theorem zeroFreeRight_iff_horoRate (hb0 : 0 ≤ b) (hb1 : b < 1) : ZeroFreeRight b ↔ HoroRate b :=
  ⟨fun h _ hs _ _ ha hB hb => LeanClassics.HorocycleRateCor.horocycle_rate h hb1 hs ha hB hb,
    zeroFreeRight_of_horoRate hb0⟩

end rate

end LeanClassics.HorocycleLevel
