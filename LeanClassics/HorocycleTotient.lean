/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/HorocycleTotient.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib
import LeanClassics.SigmaTotientLSeries

/-!
# Horocycle tangent, rung H1: a smoothed totient bound on the line `b` forces a zero-free half-plane

For a smooth weight `W` compactly supported in `(0, ∞)` (`TestWeight`) let
`S_W(X) = ∑_{n ≥ 1} φ(n) W(n/X)` (`S`). The expected main term is `(6/π²) X² ∫₀^∞ t W(t) dt`
(`mainConst`), the residue of `ζ(s − 1)/ζ(s) · 𝓜W(s) X^s` at `s = 2`.

* `zeroFreeRight_of_totientRate`: if for every such `W` and every `ε > 0`
  `S_W(X) − mainConst W · X² = O(X^{b+ε})`, then ζ has no zero with `Re s > b` (`0 ≤ b`).
* `zeroFreeRight_of_totientRateSome`: the same with `mainConst W` replaced by an arbitrary constant `c_W`
  per weight (a weaker hypothesis, so a stronger theorem; the value of the constant is never used).

Why this sum. Unfolding the incomplete Eisenstein series `E(z | ψ) = ∑_{(c,d)=1, ±} ψ(Im(z)/|cz + d|²)` on
`SL₂(ℤ)\ℍ`, its average over the closed horocycle at height `y` is `ψ(y) + y ∑_c φ(c) K_ψ(c² y)` with an
explicit transform `K_ψ`, so the equidistribution rate of long closed horocycles is a smoothed totient
problem at `X = y^{−1/2}`; a bound `O(X^{b+ε})` there is a horocycle error `O(y^{1−b/2−ε})`. At `b = 1/2` this is the
shape of Zagier's criterion (D. Zagier, *Eisenstein series and the Riemann zeta function*, 1981; statement from
memory, not re-read). The unfolding and the forward direction are later rungs (H3, H2); see
`problems/horocycle/attack.md`. Nothing here is claimed new: the argument is Landau's.

Proof. `g(s) = 𝓜f(−s)` with `f(t) = S_W(t) − c t² 1_{t>1}` is holomorphic on `Re s > b` by the bound
(`g_differentiableAt`), and for `Re s > 2` it equals `(∑ φ(n) n^{−s}) 𝓜W(s) − c/(s − 2)` (`g_eq`: the series is
interchanged with the integral by `integral_tsum_of_summable_integral_norm`, each term is `𝓜W` rescaled). With
`∑ φ(n) n^{−s} = ζ(s − 1)/ζ(s)` (`SigmaTotientLSeries.LSeries_totient`) and `h = riemannZeta₁ = (s − 1)ζ(s)`, the
function `(s − 1) h(s − 1) 𝓜W(s) − h(s)((s − 2) g(s) + c)` vanishes on `Re s > 2`, hence on the half-plane. At a
zero `ρ` with `b < Re ρ < 1`, `h(ρ) = 0` and `ζ(ρ − 1) ≠ 0` (functional equation, `zeta_sub_one_ne_zero`), so
`𝓜W(ρ) = 0` for every test weight (`mellin_vanish`). That contradicts the fundamental lemma of the calculus of
variations (Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) applied to `t ↦ t^{ρ−1}` on `(0, ∞)`
(`exists_testWeight_mellin_ne_zero`).

`ZeroFreeRight` below has the same text as `LeanClassics.SBMGen.ZeroFreeRight`; this file imports only Mathlib
and `SigmaTotientLSeries`, so the join to `UnifyMaster.master_tfae_full` is left to rung H4.
-/

open Complex Real Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

noncomputable section

namespace LeanClassics.HorocycleTotient

variable {b : ℝ}

/-- Same text as `LeanClassics.SBMGen.ZeroFreeRight`. -/
def ZeroFreeRight (b : ℝ) : Prop := ∀ s : ℂ, riemannZeta s = 0 → s.re ≤ b

/-- A test weight: smooth, compactly supported, support inside `(0, ∞)`. -/
structure TestWeight (W : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ W
  compact : HasCompactSupport W
  pos : tsupport W ⊆ Ioi 0

/-- The smoothed totient sum `S_W(X) = ∑ φ(n) W(n/X)`. -/
def S (W : ℝ → ℝ) (X : ℝ) : ℝ := ∑' n : ℕ, (n.totient : ℝ) * W (n / X)

/-- The expected main-term constant `(6/π²) ∫₀^∞ t W(t) dt`. -/
def mainConst (W : ℝ → ℝ) : ℝ := 6 / π ^ 2 * ∫ t in Ioi (0:ℝ), t * W t

/-- The smoothed totient bound on the line `b`. -/
def TotientRate (b : ℝ) : Prop := ∀ W : ℝ → ℝ, TestWeight W → ∀ ε > 0,
  (fun X : ℝ => S W X - mainConst W * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε)

section weight

variable {W : ℝ → ℝ}

lemma TestWeight.exists_bounds (hW : TestWeight W) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A := by
  by_cases hK : (tsupport W).Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := hW.compact.isCompact.exists_isMinOn hK continuous_id.continuousOn
    obtain ⟨A0, hA0⟩ := hW.compact.isCompact.bddAbove
    have hx0pos : 0 < x0 := hW.pos hx0
    refine ⟨x0, max A0 1, hx0pos, by positivity, fun x hx => ?_⟩
    have hxK : x ∈ tsupport W := subset_tsupport W hx
    exact ⟨hmin hxK, (hA0 hxK).trans (le_max_left _ _)⟩
  · refine ⟨1, 1, one_pos, one_pos, fun x hx => ?_⟩
    exact absurd ⟨x, subset_tsupport W hx⟩ hK

lemma eq_zero_of_bounds {a A : ℝ}
    (hb : ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A) {x : ℝ} (hx : A < x ∨ x < a) : W x = 0 := by
  by_contra h
  have := hb x h
  rcases hx with hx | hx <;> linarith [this.1, this.2]


/-- For `0 < X` and `A X < N`, the series is the finite sum over `n < N`. -/
lemma S_eq_sum {a A : ℝ} (hb : ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A) {X : ℝ} (hX : 0 < X) {N : ℕ}
    (hN : A * X < N) : S W X = ∑ n ∈ Finset.range N, (n.totient : ℝ) * W (n / X) := by
  unfold S
  refine tsum_eq_sum (fun n hn => ?_)
  rw [Finset.mem_range, not_lt] at hn
  have : A < n / X := by
    rw [lt_div_iff₀ hX]; exact lt_of_lt_of_le hN (by exact_mod_cast hn)
  rw [eq_zero_of_bounds hb (Or.inl this), mul_zero]

lemma S_eq_zero {a A : ℝ} (hb : ∀ x, W x ≠ 0 → a ≤ x ∧ x ≤ A) {X : ℝ} (hX : 0 < X)
    (hXA : A * X < 1) : S W X = 0 := by
  rw [S_eq_sum hb hX (N := 1) (by exact_mod_cast hXA)]
  simp

lemma S_continuousOn (hW : TestWeight W) : ContinuousOn (S W) (Ioi 0) := by
  obtain ⟨a, A, ha, hA, hb⟩ := hW.exists_bounds
  intro X0 hX0
  have hX0 : 0 < X0 := hX0
  obtain ⟨N, hN⟩ := exists_nat_gt (A * (2 * X0))
  have hev : (fun X => ∑ n ∈ Finset.range N, (n.totient : ℝ) * W (n / X)) =ᶠ[𝓝 X0] S W := by
    filter_upwards [Ioo_mem_nhds (by linarith : X0 / 2 < X0) (by linarith : X0 < 2 * X0)] with X hX
    refine (S_eq_sum hb (by linarith [hX.1, half_pos hX0]) (lt_of_le_of_lt ?_ hN)).symm
    exact mul_le_mul_of_nonneg_left hX.2.le hA.le
  refine (ContinuousAt.congr ?_ hev).continuousWithinAt
  refine tendsto_finsetSum _ (fun n _ => ?_)
  exact continuousAt_const.mul (hW.smooth.continuous.continuousAt.comp
    (continuousAt_const.div continuousAt_id hX0.ne'))

end weight


/-! ### Mellin transforms of the weight and of the sum -/

section mellinSec

lemma mellin_comp_div (V : ℝ → ℂ) (s : ℂ) {n : ℝ} (hn : 0 < n) :
    mellin (fun t => V (n / t)) (-s) = (n : ℂ) ^ (-s) * mellin V s := by
  have h1 : (fun t : ℝ => V (n / t)) = fun t => (fun u => V (n * u)) t⁻¹ := by
    funext t; simp [div_eq_mul_inv]
  rw [h1, mellin_comp_inv (fun u => V (n * u)) (-s), neg_neg, mellin_comp_mul_left _ _ hn,
    smul_eq_mul]

lemma mellinConvergent_comp_div {V : ℝ → ℂ} {s : ℂ} {n : ℝ} (hn : 0 < n)
    (hV : MellinConvergent V s) : MellinConvergent (fun t => V (n / t)) (-s) := by
  have h1 : (fun t : ℝ => V (n / t)) = fun t => (fun u => V (n * u)) (t ^ (-1 : ℝ)) := by
    funext t; simp [div_eq_mul_inv, Real.rpow_neg_one]
  rw [h1]
  refine (MellinConvergent.comp_rpow (f := fun u => V (n * u)) (by norm_num)).mpr ?_
  rw [show -s / ((-1 : ℝ) : ℂ) = s by push_cast; ring]
  exact (MellinConvergent.comp_mul_left hn).mpr hV

variable {V : ℝ → ℂ} {a A : ℝ}

lemma eventually_zero_atTop (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) : V =ᶠ[atTop] fun _ => 0 := by
  filter_upwards [eventually_gt_atTop A] with x hx
  by_contra h
  linarith [(hb x h).2]

lemma eventually_zero_nhdsGT (ha : 0 < a) (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) :
    V =ᶠ[𝓝[>] 0] fun _ => 0 := by
  filter_upwards [Ioo_mem_nhdsGT ha] with x hx
  by_contra h
  linarith [(hb x h).1, hx.2]

lemma mellinConvergent_of_bounds (hc : Continuous V) (ha : 0 < a)
    (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) (s : ℂ) : MellinConvergent V s :=
  mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hc.locallyIntegrable.locallyIntegrableOn _)
    ((eventually_zero_atTop hb).trans_isBigO (isBigO_zero _ _)) (by linarith)
    ((eventually_zero_nhdsGT ha hb).trans_isBigO (isBigO_zero _ _)) (by linarith)

lemma mellin_differentiableAt_of_bounds (hc : Continuous V) (ha : 0 < a)
    (hb : ∀ x, V x ≠ 0 → a ≤ x ∧ x ≤ A) (s : ℂ) : DifferentiableAt ℂ (mellin V) s :=
  mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (hc.locallyIntegrable.locallyIntegrableOn _)
    ((eventually_zero_atTop hb).trans_isBigO (isBigO_zero _ _)) (by linarith)
    ((eventually_zero_nhdsGT ha hb).trans_isBigO (isBigO_zero _ _)) (by linarith)

end mellinSec

/-! ### The remainder `f = S − c t²·1_{t>1}` and its Mellin transform -/

section remainder

variable {W : ℝ → ℝ} (c : ℝ)

/-- `f(t) = S_W(t) − c t² 1_{t > 1}`. -/
def f (W : ℝ → ℝ) (c : ℝ) : ℝ → ℂ := fun t =>
  (S W t : ℂ) - (Ioi (1 : ℝ)).indicator (fun t : ℝ => (c : ℂ) * (t : ℂ) ^ 2) t

/-- `g(s) = 𝓜f(−s) = ∫₀^∞ f(t) t^{−s−1} dt`. -/
def g (W : ℝ → ℝ) (c : ℝ) (s : ℂ) : ℂ := mellin (f W c) (-s)

lemma f_locallyIntegrableOn (hW : TestWeight W) : LocallyIntegrableOn (f W c) (Ioi 0) := by
  refine LocallyIntegrableOn.sub ?_ ?_
  · exact (continuous_ofReal.comp_continuousOn (S_continuousOn hW)).locallyIntegrableOn
      measurableSet_Ioi
  · exact ((by fun_prop : Continuous fun t : ℝ => (c : ℂ) * (t : ℂ) ^ 2).locallyIntegrable.indicator
      measurableSet_Ioi).locallyIntegrableOn _

lemma f_nhdsGT (hW : TestWeight W) : f W c =ᶠ[𝓝[>] 0] fun _ => 0 := by
  obtain ⟨a, A, ha, hA, hb⟩ := hW.exists_bounds
  have hδ : (0 : ℝ) < 1 / (A + 1) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (by rw [div_le_one (by linarith)]; linarith)
  have hAt : A * t < 1 := by
    have := ht.2
    rw [lt_div_iff₀ (by linarith)] at this
    nlinarith [ht.1]
  simp only [f, S_eq_zero hb ht.1 hAt, ofReal_zero, zero_sub, neg_eq_zero]
  exact indicator_of_notMem (by simpa using ht1.le) _

lemma f_isBigO (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε))
    {r : ℝ} (hr : b < r) : f W c =O[atTop] fun t : ℝ => t ^ r := by
  have h := hR (r - b) (by linarith)
  rw [show b + (r - b) = r by ring] at h
  have hev : f W c =ᶠ[atTop] fun t => ((S W t - c * t ^ 2 : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [f, indicator_of_mem (show t ∈ Ioi (1:ℝ) from ht)]
  exact hev.trans_isBigO (isBigO_ofReal_left.mpr h)

lemma g_differentiableAt (hW : TestWeight W)
    (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε))
    {s : ℂ} (hs : b < s.re) : DifferentiableAt ℂ (g W c) s := by
  have hm : DifferentiableAt ℂ (mellin (f W c)) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -((s.re + b) / 2)) (b := -s.re - 1)
      (f_locallyIntegrableOn c hW) ?_ ?_ ((f_nhdsGT c hW).trans_isBigO (isBigO_zero _ _)) ?_
    · simpa using f_isBigO c hR (r := (s.re + b) / 2) (by linarith)
    · simp; linarith
    · simp
  exact hm.comp s differentiableAt_id.neg

lemma mellinConvergent_f (hW : TestWeight W)
    (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε))
    {s : ℂ} (hs : b < s.re) : MellinConvergent (f W c) (-s) :=
  mellinConvergent_of_isBigO_rpow (a := -((s.re + b) / 2)) (b := -s.re - 1)
    (f_locallyIntegrableOn c hW) (by simpa using f_isBigO c hR (r := (s.re + b) / 2) (by linarith))
    (by simp; linarith) ((f_nhdsGT c hW).trans_isBigO (isBigO_zero _ _)) (by simp)

end remainder

/-! ### The identity `𝓜f(−s) = (∑ φ(n) n^{−s}) 𝓜W(s) − c/(s − 2)` for `Re s > 2` -/

section identity

variable {W : ℝ → ℝ} (c : ℝ)

/-- `W` as a complex function. -/
def Wc (W : ℝ → ℝ) : ℝ → ℂ := fun t => (W t : ℂ)

/-- `|W|` as a complex function. -/
def Wa (W : ℝ → ℝ) : ℝ → ℂ := fun t => ((|W t| : ℝ) : ℂ)

lemma Wc_bounds (hW : TestWeight W) :
    ∃ a A : ℝ, 0 < a ∧ (∀ x, Wc W x ≠ 0 → a ≤ x ∧ x ≤ A) ∧ (∀ x, Wa W x ≠ 0 → a ≤ x ∧ x ≤ A) := by
  obtain ⟨a, A, ha, -, hb⟩ := hW.exists_bounds
  refine ⟨a, A, ha, fun x hx => hb x ?_, fun x hx => hb x ?_⟩
  · intro h; exact hx (by simp [Wc, h])
  · intro h; exact hx (by simp [Wa, h])

lemma Wc_continuous (hW : TestWeight W) : Continuous (Wc W) :=
  continuous_ofReal.comp hW.smooth.continuous

lemma Wa_continuous (hW : TestWeight W) : Continuous (Wa W) :=
  continuous_ofReal.comp hW.smooth.continuous.abs

lemma indicator_part {s : ℂ} (hs : 2 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) •
      (Ioi (1:ℝ)).indicator (fun t : ℝ => (c : ℂ) * (t : ℂ) ^ 2) t) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (-s - 1) •
      (Ioi (1:ℝ)).indicator (fun t : ℝ => (c : ℂ) * (t : ℂ) ^ 2) t = c / (s - 2) := by
  have hpow : ∀ t : ℝ, 0 < t → (t : ℂ) ^ (-s - 1) * ((c : ℂ) * (t : ℂ) ^ 2) =
      c * (t : ℂ) ^ (1 - s) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    rw [show (1 - s) = (-s - 1) + 2 by ring, cpow_add _ _ ht0, cpow_two]
    ring
  have heq : EqOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) •
      (Ioi (1:ℝ)).indicator (fun t : ℝ => (c : ℂ) * (t : ℂ) ^ 2) t)
      ((Ioi (1:ℝ)).indicator (fun t : ℝ => (c : ℂ) * (t : ℂ) ^ (1 - s))) (Ioi 0) := by
    intro t ht
    by_cases h1 : t ∈ Ioi (1:ℝ)
    · simp only [indicator_of_mem h1, smul_eq_mul]; exact hpow t ht
    · simp [indicator_of_notMem h1]
  have hre : (1 - s).re < -1 := by simp; linarith
  have hint : IntegrableOn (fun t : ℝ => (c : ℂ) * (t : ℂ) ^ (1 - s)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre zero_lt_one).const_mul _
  refine ⟨?_, ?_⟩
  · refine (integrableOn_congr_fun heq measurableSet_Ioi).mpr ?_
    exact (hint.integrable_indicator measurableSet_Ioi).integrableOn
  · have hs2 : s - 2 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hs2' : 1 - s + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      Ioi_inter_Ioi, sup_of_le_right zero_le_one, integral_const_mul,
      integral_Ioi_cpow_of_lt hre zero_lt_one, ofReal_one, one_cpow]
    field_simp
    ring

/-- The `n`-th summand of the Mellin integrand of `S`. -/
def F (W : ℝ → ℝ) (s : ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-s - 1) • ((n.totient : ℂ) * Wc W (n / t))

lemma F_integrable (hW : TestWeight W) (s : ℂ) (n : ℕ) :
    Integrable (F W s n) (volume.restrict (Ioi 0)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : F W s 0 = 0 := by funext t; simp [F]
    rw [this]; exact integrable_zero _ _ _
  obtain ⟨a, A, ha, hb, -⟩ := Wc_bounds hW
  have h := (mellinConvergent_comp_div (V := Wc W) (s := s) (n := (n : ℝ)) (by exact_mod_cast hn)
    (mellinConvergent_of_bounds (Wc_continuous hW) ha hb s)).const_smul (n.totient : ℂ)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [F, smul_eq_mul]

lemma integral_F (s : ℂ) (n : ℕ) :
    ∫ t in Ioi (0:ℝ), F W s n t =
      LSeries.term (fun n => (n.totient : ℂ)) s n * mellin (Wc W) s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [F]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : ∫ t in Ioi (0:ℝ), F W s n t =
      (n.totient : ℂ) * mellin (fun t => Wc W ((n : ℝ) / t)) (-s) := by
    rw [mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [F, smul_eq_mul]; ring
  rw [h1, mellin_comp_div _ _ hn', LSeries.term_of_ne_zero hn.ne', cpow_neg, ofReal_natCast]
  field_simp

lemma norm_integral_F_le (hW : TestWeight W) {s : ℂ} (n : ℕ) :
    ∫ t in Ioi (0:ℝ), ‖F W s n t‖ ≤
      (n : ℝ) ^ (1 - s.re) * ‖mellin (Wa W) (s.re : ℂ)‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [F, Nat.totient_zero, Nat.cast_zero, zero_mul, smul_zero, norm_zero, integral_zero]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) (norm_nonneg _)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨a, A, ha, -, hb⟩ := Wc_bounds hW
  set σ : ℝ := s.re
  -- the norm integrand is the real part of a Mellin integrand of |W|
  have hpt : EqOn (fun t => ‖F W s n t‖)
      (fun t => RCLike.re ((n.totient : ℂ) * ((t : ℂ) ^ (-(σ : ℂ) - 1) • Wa W ((n : ℝ) / t))))
      (Ioi 0) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have hc : (t : ℂ) ^ (-(σ : ℂ) - 1) = ((t ^ (-σ - 1) : ℝ) : ℂ) := by
      rw [ofReal_cpow ht'.le]; push_cast; ring_nf
    simp only [F, Wa, Wc, norm_mul, norm_cpow_eq_rpow_re_of_pos ht', smul_eq_mul, hc,
      RCLike.re_to_complex, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_mul, ofReal_re]
    simp [σ]; ring
  have hconv := mellinConvergent_comp_div (V := Wa W) (s := (σ : ℂ)) (n := (n : ℝ)) hn'
    (mellinConvergent_of_bounds (Wa_continuous hW) ha hb _)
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

lemma integral_S (hW : TestWeight W) {s : ℂ} (hs : 2 < s.re) :
    ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (-s - 1) • (S W t : ℂ) =
      LSeries (fun n => (n.totient : ℂ)) s * mellin (Wc W) s := by
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (-s - 1) • (S W t : ℂ) = ∑' n, F W s n t := by
    intro t
    simp only [S, ofReal_tsum, F, smul_eq_mul, Wc]
    rw [← tsum_mul_left]
    congr 1; funext n; push_cast; ring
  have hsum : Summable fun n => ∫ t in Ioi (0:ℝ), ‖F W s n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun t => norm_nonneg _))
      (fun n => norm_integral_F_le hW n) ?_
    exact (Real.summable_nat_rpow.mpr (by linarith)).mul_right _
  simp_rw [hpt]
  rw [← integral_tsum_of_summable_integral_norm (F_integrable hW s) hsum]
  simp_rw [integral_F]
  rw [tsum_mul_right]
  rfl

theorem g_eq (hW : TestWeight W)
    (hR : ∀ ε > 0, (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε))
    (hb2 : b < 2) {s : ℂ} (hs : 2 < s.re) :
    g W c s = LSeries (fun n => (n.totient : ℂ)) s * mellin (Wc W) s - c / (s - 2) := by
  obtain ⟨hQi, hQ⟩ := indicator_part c hs
  have hf := mellinConvergent_f c hW hR (s := s) (by linarith)
  have hP : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • (S W t : ℂ)) (Ioi 0) := by
    refine (hf.add hQi).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, f, smul_sub, sub_add_cancel]
  rw [g, mellin]
  simp_rw [f, smul_sub]
  rw [integral_sub hP hQi, integral_S hW hs, hQ]

end identity

/-! ### Landau's step and the fundamental lemma -/

lemma riemannZeta₁_eq' {s : ℂ} (hs : s ≠ 1) : riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs]; field_simp [sub_ne_zero.mpr hs]

lemma zeta_sub_one_ne_zero {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    riemannZeta (ρ - 1) ≠ 0 := by
  have hs : ∀ n : ℕ, (2 - ρ) ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
  have hs' : (2 - ρ) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [show ρ - 1 = 1 - (2 - ρ) by ring, riemannZeta_one_sub hs hs']
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_) ?_
  · rw [Ne, cpow_eq_zero_iff]
    push Not
    intro h
    exfalso
    have := congrArg Complex.re h
    simp at this
  · exact Complex.Gamma_ne_zero hs
  · intro h
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp h
    have := congrArg Complex.re hk
    simp at this
    have hk1 : (0 : ℝ) < k := by nlinarith [Real.pi_pos]
    have hk2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have : (0 : ℤ) < k := by exact_mod_cast hk1
    have : k < (1 : ℤ) := by exact_mod_cast hk2
    omega
  · exact riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)

/-- The weaker hypothesis: each weight has SOME constant `c_W` with `S_W(X) = c_W X² + O(X^{b+ε})`.
`TotientRate b` implies it (`totientRateSome_of_totientRate`) with `c_W = mainConst W`. -/
def TotientRateSome (b : ℝ) : Prop := ∀ W : ℝ → ℝ, TestWeight W → ∃ c : ℝ, ∀ ε > 0,
  (fun X : ℝ => S W X - c * X ^ 2) =O[atTop] fun X : ℝ => X ^ (b + ε)

lemma totientRateSome_of_totientRate (h : TotientRate b) : TotientRateSome b :=
  fun W hW => ⟨mainConst W, h W hW⟩

/-- Landau's step: under the rate on the line `b`, the Mellin transform of every test weight
vanishes at every zero `ρ` of ζ with `b < Re ρ < 1`. -/
lemma mellin_vanish (h : TotientRateSome b) {W : ℝ → ℝ} (hW : TestWeight W) {ρ : ℂ}
    (hz : riemannZeta ρ = 0) (hbρ : b < ρ.re) (hρ1 : ρ.re < 1) (hb0 : 0 ≤ b) :
    mellin (Wc W) ρ = 0 := by
  obtain ⟨c, hR⟩ := h W hW
  obtain ⟨a, A, ha, hbc, -⟩ := Wc_bounds hW
  set U : Set ℂ := {z | b < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hgA : AnalyticOnNhd ℂ (g W c) U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (g_differentiableAt c hW hR hz).differentiableWithinAt) hUo
  have hhA : ∀ z, AnalyticAt ℂ riemannZeta₁ z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hMA : ∀ z, AnalyticAt ℂ (mellin (Wc W)) z := fun z =>
    (show Differentiable ℂ (mellin (Wc W)) from
      fun w => mellin_differentiableAt_of_bounds (Wc_continuous hW) ha hbc w).analyticAt z
  set Φ : ℂ → ℂ := fun z => (z - 1) * riemannZeta₁ (z - 1) * mellin (Wc W) z -
      riemannZeta₁ z * ((z - 2) * g W c z + c) with hΦ
  have hΦA : AnalyticOnNhd ℂ Φ U := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun z => riemannZeta₁ (z - 1)) z :=
      (differentiable_riemannZeta₁.comp (differentiable_id.sub_const 1)).analyticAt z
    exact (((analyticAt_id.sub analyticAt_const).mul h1).mul (hMA z)).sub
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
    have hgz := g_eq c hW hR (by linarith) hz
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

/-- A smooth bump has a nonzero Mellin transform at `ρ` (fundamental lemma of the calculus of
variations, Mathlib's `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`). -/
lemma exists_testWeight_mellin_ne_zero (ρ : ℂ) :
    ∃ W : ℝ → ℝ, TestWeight W ∧ mellin (Wc W) ρ ≠ 0 := by
  by_contra hall
  push Not at hall
  set fρ : ℝ → ℂ := fun t => (t : ℂ) ^ (ρ - 1)
  have hloc : LocallyIntegrableOn fρ (Ioi 0) volume := by
    refine ContinuousOn.locallyIntegrableOn (fun t ht => ?_) measurableSet_Ioi
    exact (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))).continuousWithinAt
  have hint : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      ∫ x, φ x • fρ x = 0 := by
    intro φ hφ hc hs
    have h0 := hall φ ⟨hφ, hc, hs⟩
    rw [mellin] at h0
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) (fun x hx => ?_)]
    · rw [← h0]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      simp only [fρ, Wc, Complex.real_smul, smul_eq_mul]; ring
    · have : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
      simp [this]
  have hae := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hint
  have hnull : volume (Ioi (0 : ℝ)) = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun x hx => ?_) hae
    simp only [Set.mem_ofPred_eq, not_imp]
    refine ⟨hx, ?_⟩
    simp only [fρ, Ne, cpow_eq_zero_iff, ofReal_eq_zero, not_and]
    intro h; exact absurd h (ne_of_gt hx)
  simp at hnull

/-- **Rung H1, strong form.** If for every smooth weight `W` compactly supported in `(0, ∞)` the
smoothed totient sum `∑ φ(n) W(n/X)` is `c_W X² + O(X^{b+ε})` for some constant `c_W` and every
`ε > 0`, then ζ has no zero with `Re s > b` (`0 ≤ b`). -/
theorem zeroFreeRight_of_totientRateSome (hb0 : 0 ≤ b) (h : TotientRateSome b) :
    ZeroFreeRight b := by
  intro ρ hz
  by_contra hlt
  push Not at hlt
  have hρ1 : ρ.re < 1 := by
    by_contra h1
    push Not at h1
    exact riemannZeta_ne_zero_of_one_le_re h1 hz
  obtain ⟨W, hW, hne⟩ := exists_testWeight_mellin_ne_zero ρ
  exact hne (mellin_vanish h hW hz hlt hρ1 hb0)


/-- **Rung H1.** If for every smooth weight `W` compactly supported in `(0, ∞)` the smoothed totient
sum `∑ φ(n) W(n/X)` is `(6/π²) X² ∫ t W(t) dt + O(X^{b+ε})` for every `ε > 0`, then ζ has no zero
with `Re s > b` (`0 ≤ b`). -/
theorem zeroFreeRight_of_totientRate (hb0 : 0 ≤ b) (h : TotientRate b) : ZeroFreeRight b :=
  zeroFreeRight_of_totientRateSome hb0 (totientRateSome_of_totientRate h)

end LeanClassics.HorocycleTotient
