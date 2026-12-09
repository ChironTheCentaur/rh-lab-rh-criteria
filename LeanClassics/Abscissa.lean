/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Abscissa.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
The zero abscissa Θ = sup {Re ρ : ζ(ρ) = 0} and criteria for `Θ ≤ b` that hold for **every real b**.

Most RH criteria in this library are the b = 1/2 slice of a statement "ζ has no zero with Re s > b ⇔ X_b"
(`SBMGen.ZeroFreeRight b`). Stated for every real b they need no range condition: for b < 1/2 both sides
fail (Hardy: zeros on the line, `riemannZeta_zeros_on_critical_line_infinite`), for b ≥ 1 both hold (no zeros
on Re s ≥ 1). This file proves the masters and re-derives the b = 1/2 criteria from them.

* `zeroAbscissa` (Θ): `zeroFreeRight_iff_zeroAbscissa_le`, `half_le_zeroAbscissa`, `zeroAbscissa_le_one`,
  `riemannHypothesis_iff_zeroAbscissa_eq_half`.
* Positivity (Lagarias, every b): `zeroFreeRight_iff_re_logDeriv_xi_pos`.
* Monotonicity (Sondow–Dumitrescu, every b): `zeroFreeRight_iff_strictMonoOn_norm_xi`.
* Continuation of 1/ζ (every b): `zeroFreeRight_iff_inv_zeta_continuation`.
* Salem's integral equation (every b): `zeroFreeRight_iff_salem`.
* Littlewood's Mertens bound, sufficient direction (every b): `zeroFreeRight_of_mertens_bound`.
* `master_tfae`: the five conditions above are equivalent for every real b.

The b = 1/2 corollaries are `LeanClassics.Lagarias.riemannHypothesis_iff_re_logDeriv_xi_pos`,
`LeanClassics.Lagarias.riemannHypothesis_iff_strictMonoOn_norm_xi`,
`LeanClassics.ZetaContinuation.riemannHypothesis_iff_inv_zeta_continuation`,
`LeanClassics.SalemConverse.riemannHypothesis_iff_salem` and `LeanClassics.Mertens.littlewood_criterion`,
re-derived below (`*_of_master`) with the same statements.
-/
import LeanClassics.SBMGen
import LeanClassics.XiMonotone
import LeanClassics.ZetaContinuation
import LeanClassics.SalemConverse
import LeanClassics.MertensCriterion
import LeanClassics.Hardy

open Complex Filter Asymptotics
open scoped ArithmeticFunction.Moebius LSeries.notation

noncomputable section

namespace LeanClassics.Abscissa

open LeanClassics.SBMGen
open LeanClassics.Lagarias (ξ)

/-! ### Θ and the basic facts about `ZeroFreeRight` -/

lemma zeroFreeRight_mono {b b' : ℝ} (h : b ≤ b') (hb : ZeroFreeRight b) : ZeroFreeRight b' :=
  fun s hs => (hb s hs).trans h

/-- No zeros with Re s ≥ 1, so `ZeroFreeRight b` for every b ≥ 1. -/
lemma zeroFreeRight_of_one_le {b : ℝ} (hb : 1 ≤ b) : ZeroFreeRight b := by
  intro s hs
  by_contra h
  exact riemannZeta_ne_zero_of_one_le_re (by linarith) hs

/-- A zero on the critical line (Hardy). -/
lemma exists_zero_re_half : ∃ s : ℂ, riemannZeta s = 0 ∧ s.re = 1 / 2 :=
  LeanClassics.riemannZeta_zeros_on_critical_line_infinite.nonempty

/-- Zeros on the critical line, so `ZeroFreeRight b` fails for every b < 1/2. -/
lemma not_zeroFreeRight_of_lt_half {b : ℝ} (hb : b < 1 / 2) : ¬ ZeroFreeRight b := by
  intro h
  obtain ⟨s, hs, hre⟩ := exists_zero_re_half
  have := h s hs
  linarith

lemma half_le_of_zeroFreeRight {b : ℝ} (h : ZeroFreeRight b) : 1 / 2 ≤ b := by
  by_contra hb
  exact not_zeroFreeRight_of_lt_half (not_le.mp hb) h

/-- `ZeroFreeRight` is closed: no zeros right of every b' > b means none right of b. -/
lemma zeroFreeRight_of_forall_gt {b : ℝ} (h : ∀ b' : ℝ, b < b' → ZeroFreeRight b') :
    ZeroFreeRight b := by
  intro s hs
  by_contra hlt
  have := h ((b + s.re) / 2) (by linarith [not_le.mp hlt]) s hs
  linarith [not_le.mp hlt]

/-- A nontrivial zero with real part ≥ 1/2 (a zero on the critical line). -/
lemma exists_nontrivial_re_half : ∃ ρ : ℂ, Zeta23.IsNontrivialZero ρ ∧ ρ.re = 1 / 2 := by
  obtain ⟨s, hs, hre⟩ := exists_zero_re_half
  exact ⟨s, ⟨hs, by rw [hre]; norm_num, by rw [hre]; norm_num⟩, hre⟩

/-- To get `ZeroFreeRight b` it is enough to control the nontrivial zeros: a trivial zero −2n lying right
of b forces b < 0, and then the critical-line zeros already violate the bound. -/
lemma zeroFreeRight_of_nontrivial {b : ℝ}
    (h : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → ρ.re ≤ b) : ZeroFreeRight b := by
  intro s hs
  by_contra hlt
  push Not at hlt
  rcases le_or_gt 1 s.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hs
  rcases le_or_gt s.re 0 with h0 | h0
  · obtain ⟨ρ, hρ, hre⟩ := exists_nontrivial_re_half
    have := h ρ hρ
    linarith
  · have := h s ⟨hs, h0, h1⟩
    linarith

lemma nontrivial_re_le {b : ℝ} (h : ZeroFreeRight b) {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    ρ.re ≤ b :=
  h ρ hρ.1

/-- **The zero abscissa** Θ = inf {b : ζ has no zero with Re s > b} = sup {Re ρ : ζ(ρ) = 0}. -/
def zeroAbscissa : ℝ := sInf {b : ℝ | ZeroFreeRight b}

lemma bddBelow_zeroFreeRight : BddBelow {b : ℝ | ZeroFreeRight b} :=
  ⟨1 / 2, fun _ hb => half_le_of_zeroFreeRight hb⟩

lemma nonempty_zeroFreeRight : {b : ℝ | ZeroFreeRight b}.Nonempty :=
  ⟨1, zeroFreeRight_of_one_le le_rfl⟩

/-- **ζ has no zero with Re s > b iff Θ ≤ b.** -/
theorem zeroFreeRight_iff_zeroAbscissa_le (b : ℝ) : ZeroFreeRight b ↔ zeroAbscissa ≤ b := by
  refine ⟨fun h => csInf_le bddBelow_zeroFreeRight h, fun h => ?_⟩
  refine zeroFreeRight_of_forall_gt fun b' hb' => ?_
  obtain ⟨c, hc, hcb⟩ := exists_lt_of_csInf_lt nonempty_zeroFreeRight (lt_of_le_of_lt h hb')
  exact zeroFreeRight_mono hcb.le hc

theorem half_le_zeroAbscissa : 1 / 2 ≤ zeroAbscissa :=
  le_csInf nonempty_zeroFreeRight fun _ hb => half_le_of_zeroFreeRight hb

theorem zeroAbscissa_le_one : zeroAbscissa ≤ 1 :=
  (zeroFreeRight_iff_zeroAbscissa_le 1).mp (zeroFreeRight_of_one_le le_rfl)

/-- Θ is attained: ζ has no zero with Re s > Θ. -/
theorem zeroFreeRight_zeroAbscissa : ZeroFreeRight zeroAbscissa :=
  (zeroFreeRight_iff_zeroAbscissa_le _).mpr le_rfl

/-- **RH ⇔ Θ = 1/2.** -/
theorem riemannHypothesis_iff_zeroAbscissa_eq_half : RiemannHypothesis ↔ zeroAbscissa = 1 / 2 := by
  rw [riemannHypothesis_iff_zeroFreeRight_half, zeroFreeRight_iff_zeroAbscissa_le]
  exact ⟨fun h => le_antisymm h half_le_zeroAbscissa, fun h => h.le⟩

/-! ### Positivity of Re ξ'/ξ (Lagarias), every b -/

lemma xi_eq_zero_iff (s : ℂ) : ξ s = 0 ↔ Zeta23.IsNontrivialZero s :=
  Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff s

lemma xi_ne_zero_of_zeroFreeRight {b : ℝ} (h : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) :
    ξ s ≠ 0 := fun h0 => by
  have := h s ((xi_eq_zero_iff s).mp h0).1
  linarith

/-- Given no zeros right of `b`, Re ξ'/ξ(s) > 0 for Re s > b. -/
lemma re_logDeriv_xi_pos {b : ℝ} (h : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) :
    0 < (logDeriv ξ s).re := by
  have hξ := xi_ne_zero_of_zeroFreeRight h hs
  rw [Lagarias.ξ_eq] at hξ ⊢
  rw [Zeta23.XiPrime.ZeroFree.re_logDeriv_xi_eq_tsum hξ]
  have hsum := Zeta23.XiPrime.ZeroFree.summable_re_one_div hξ
  have hpos : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      0 < (Zeta23.zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
    intro ρ
    have hρ : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
    have hle : (ρ : ℂ).re ≤ b := h _ hρ.1
    have hm : (1 : ℝ) ≤ Zeta23.zeroMult (ρ : ℂ) := by
      exact_mod_cast Zeta23.zetaSeam.one_le_mult ρ hρ
    have hne : s - ρ ≠ 0 := by
      intro h'
      rw [sub_eq_zero] at h'
      apply hξ
      rw [h']
      exact (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff _).mpr hρ
    have h1 : 0 < s.re - (ρ : ℂ).re := by linarith
    exact mul_pos (by linarith) (div_pos h1 (Complex.normSq_pos.mpr hne))
  obtain ⟨ρ₀, hρ₀⟩ := Zeta23.XiPrime.ZeroFree.exists_isNontrivialZero
  exact hsum.tsum_pos (fun ρ => (hpos ρ).le) ⟨ρ₀, hρ₀⟩ (hpos _)

/-- If σ ↦ |ξ(σ + it)| is monotone on (b, ∞) for every t, every nontrivial zero has Re ρ ≤ b: a zero
β + iγ with β > b would force ξ = 0 on all of (b, β] + iγ, infinitely many zeros in a bounded window. -/
lemma nontrivial_re_le_of_monotoneOn {b : ℝ}
    (h : ∀ t : ℝ, MonotoneOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi b))
    {s₀ : ℂ} (hnt : Zeta23.IsNontrivialZero s₀) : s₀.re ≤ b := by
  by_contra hs₀
  push Not at hs₀
  set γ : ℝ := s₀.im
  set β : ℝ := s₀.re
  have hβ0 : ‖ξ ((β : ℂ) + γ * I)‖ = 0 := by
    have : ((β : ℂ) + γ * I) = s₀ := Complex.re_add_im s₀
    have h0 : ξ s₀ = 0 := (xi_eq_zero_iff s₀).mpr hnt
    rw [this, h0, norm_zero]
  have hzeros : ∀ σ ∈ Set.Ioc b β, (σ : ℂ) + γ * I ∈ Zeta23.zerosIn (γ - 1) γ := by
    intro σ hσ
    have hle := h γ hσ.1 (show β ∈ Set.Ioi b from hs₀) hσ.2
    simp only at hle
    rw [hβ0] at hle
    have hp0 : ξ ((σ : ℂ) + γ * I) = 0 := norm_le_zero_iff.mp hle
    have hnt' := (xi_eq_zero_iff _).mp hp0
    refine ⟨hnt', ?_, ?_⟩ <;> simp
  have hinj : Set.InjOn (fun σ : ℝ => (σ : ℂ) + γ * I) (Set.Ioc b β) := by
    intro a _ c _ hac
    have := congrArg Complex.re hac
    simpa using this
  have hinf := (Set.Ioc_infinite hs₀).image hinj
  exact hinf ((Zeta23.zerosIn_finite (γ - 1) γ).subset (by
    rintro _ ⟨σ, hσ, rfl⟩; exact hzeros σ hσ))

/-- Positivity of Re ξ'/ξ on Re s > b makes |ξ(σ + it)| monotone on (b, ∞). -/
lemma monotoneOn_norm_xi_of_pos {b : ℝ}
    (h : ∀ s : ℂ, b < s.re → ξ s ≠ 0 → 0 < (logDeriv ξ s).re) (t : ℝ) :
    MonotoneOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi b) := by
  have hsq : MonotoneOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖ ^ 2) (Set.Ioi b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) ?_ ?_ ?_
    · exact fun σ _ => (Lagarias.hasDerivAt_normSq_path t σ).continuousAt.continuousWithinAt
    · exact fun σ _ => (Lagarias.hasDerivAt_normSq_path t σ).differentiableAt.differentiableWithinAt
    · intro σ hσ
      rw [interior_Ioi] at hσ
      rw [(Lagarias.hasDerivAt_normSq_path t σ).deriv]
      by_cases h0 : ξ ((σ : ℂ) + t * I) = 0
      · rw [h0]; simp
      rw [Lagarias.inner_deriv_eq h0]
      have h1 := h ((σ : ℂ) + t * I) (by simpa using hσ) h0
      have h2 := Complex.normSq_nonneg (ξ ((σ : ℂ) + t * I))
      positivity
  intro a ha c hc hac
  have := hsq ha hc hac
  simp only at this
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- **Lagarias's criterion for every real b.** ζ has no zero with Re s > b iff Re ξ'/ξ(s) > 0 at every
s with Re s > b and ξ(s) ≠ 0. -/
theorem zeroFreeRight_iff_re_logDeriv_xi_pos (b : ℝ) :
    ZeroFreeRight b ↔ ∀ s : ℂ, b < s.re → ξ s ≠ 0 → 0 < (logDeriv ξ s).re :=
  ⟨fun h _ hs _ => re_logDeriv_xi_pos h hs, fun h => zeroFreeRight_of_nontrivial fun _ hρ =>
    nontrivial_re_le_of_monotoneOn (monotoneOn_norm_xi_of_pos h) hρ⟩

/-! ### Monotonicity of |ξ| (Sondow–Dumitrescu), every b -/

/-- **Sondow–Dumitrescu for every real b.** ζ has no zero with Re s > b iff σ ↦ |ξ(σ + it)| is strictly
increasing on (b, ∞) for every t. -/
theorem zeroFreeRight_iff_strictMonoOn_norm_xi (b : ℝ) :
    ZeroFreeRight b ↔ ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi b) := by
  constructor
  · intro h t
    have hne : ∀ σ : ℝ, b < σ → ξ ((σ : ℂ) + t * I) ≠ 0 := fun σ hσ =>
      xi_ne_zero_of_zeroFreeRight h (by simpa using hσ)
    have hsq : StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖ ^ 2) (Set.Ioi b) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
      · exact fun σ _ => (Lagarias.hasDerivAt_normSq_path t σ).continuousAt.continuousWithinAt
      · intro σ hσ
        rw [interior_Ioi] at hσ
        rw [(Lagarias.hasDerivAt_normSq_path t σ).deriv, Lagarias.inner_deriv_eq (hne σ hσ)]
        have h1 := re_logDeriv_xi_pos h (s := (σ : ℂ) + t * I) (by simpa using hσ)
        have h2 := Complex.normSq_pos.mpr (hne σ hσ)
        positivity
    intro a ha c hc hac
    have := hsq ha hc hac
    simp only at this
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  · intro h
    exact zeroFreeRight_of_nontrivial fun _ hρ =>
      nontrivial_re_le_of_monotoneOn (fun t => (h t).monotoneOn) hρ

/-! ### Continuation of 1/ζ, every b -/

lemma riemannZeta₁_ne_zero {b : ℝ} (h : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) :
    riemannZeta₁ s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; simp
  rw [ZetaContinuation.riemannZeta₁_eq hs1]
  exact mul_ne_zero (sub_ne_zero.mpr hs1) (zeta_ne_zero h hs)

/-- **1/ζ continues holomorphically from Re s > 1 to Re s > b iff ζ has no zero with Re s > b**, for every
real b. -/
theorem zeroFreeRight_iff_inv_zeta_continuation (b : ℝ) :
    ZeroFreeRight b ↔ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {s | b < s.re} ∧
      ∀ s : ℂ, 1 < s.re → g s = (riemannZeta s)⁻¹ := by
  constructor
  · intro h
    refine ⟨fun s => (s - 1) / riemannZeta₁ s, fun s hs => ?_, fun s hs => ?_⟩
    · exact ((differentiableAt_id.sub_const 1).div (differentiable_riemannZeta₁ s)
        (riemannZeta₁_ne_zero h hs)).differentiableWithinAt
    · have hs1 : s ≠ 1 := by rintro rfl; simp at hs
      have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
      simp only
      rw [ZetaContinuation.riemannZeta₁_eq hs1]
      field_simp [sub_ne_zero.mpr hs1]
  · rintro ⟨g, hg, hgeq⟩
    rcases le_or_gt 1 b with hb1 | hb1
    · exact zeroFreeRight_of_one_le hb1
    set U : Set ℂ := {s | b < s.re} with hU
    have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
    have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
    have h2U : (2 : ℂ) ∈ U := by simp [hU]; linarith
    have hgA : AnalyticOnNhd ℂ g U := hg.analyticOnNhd hUo
    set Φ : ℂ → ℂ := fun z => g z * riemannZeta₁ z - (z - 1) with hΦ
    have hΦA : AnalyticOnNhd ℂ Φ U := fun z hz =>
      ((hgA z hz).mul (differentiable_riemannZeta₁.analyticAt z)).sub (by fun_prop)
    have hΦ0 : Φ =ᶠ[nhds 2] 0 := by
      filter_upwards [ZetaContinuation.one_lt_re_mem_nhds_two] with z hz
      have hz1 : z ≠ 1 := by rintro rfl; simp at hz
      have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
      simp only [hΦ, Pi.zero_apply, hgeq z hz, ZetaContinuation.riemannZeta₁_eq hz1]
      field_simp
      ring
    have hEq := hΦA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h2U hΦ0
    intro s hz
    by_contra hlt
    push Not at hlt
    have hs1 : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
    have := hEq (show s ∈ U from hlt)
    simp only [hΦ, Pi.zero_apply, ZetaContinuation.riemannZeta₁_eq_zero hs1 hz, mul_zero, zero_sub,
      neg_eq_zero] at this
    exact hs1 (sub_eq_zero.mp this)

/-! ### Salem's integral equation, every b -/

/-- **Salem's criterion for every real b.** ζ has no zero with Re s > b iff Salem's condition holds at
every σ ∈ (b, 1) with σ > 0. (`Salem.SalemCondition σ` is only meaningful for 0 < σ < 1, where it says
"no zero on Re s = σ", `SalemConverse.salemCondition_iff`.) -/
theorem zeroFreeRight_iff_salem (b : ℝ) :
    ZeroFreeRight b ↔ ∀ σ : ℝ, b < σ → 0 < σ → σ < 1 → Salem.SalemCondition σ := by
  constructor
  · intro h σ hbσ h0 h1
    exact SalemConverse.salemCondition_of_forall_ne_zero h0 h1 fun t =>
      zeta_ne_zero h (by simpa using hbσ)
  · intro h
    refine zeroFreeRight_of_nontrivial fun ρ hρ => ?_
    by_contra hlt
    push Not at hlt
    have hρ1 : ρ ≠ 1 := by rintro rfl; exact absurd hρ.2.2 (by simp)
    exact Salem.not_salemCondition_of_zero hρ.2.1 hρ1 hρ.1 (h _ hlt hρ.2.1 hρ.2.2)

/-! ### Littlewood's Mertens bound, sufficient direction, every b -/

section Mertens

open LeanClassics.Mertens (f g f_locallyIntegrableOn f_bot)

variable {b : ℝ}
  (hM : ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
    fun n : ℕ => (n : ℝ) ^ (b + ε))
include hM

lemma f_isBigO {r : ℝ} (hr : b < r) (hr0 : 0 ≤ r) : f =O[atTop] fun t : ℝ => t ^ r := by
  have hO := hM (r - b) (by linarith)
  rw [show b + (r - b) = r by ring] at hO
  have h1 : (fun t : ℝ => Mertens.M ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r :=
    (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow hr0 (eventually_ge_atTop 0)
  refine (IsBigO.of_bound 1 ?_).trans h1
  filter_upwards [eventually_gt_atTop 1] with t ht
  simp [f, Set.indicator_of_mem (show t ∈ Set.Ioi (1:ℝ) from ht)]

lemma g_differentiableAt {s : ℂ} (hs : max b 0 < s.re) : DifferentiableAt ℂ g s := by
  have hb := (le_max_left b 0).trans_lt hs
  have h0 := (le_max_right b 0).trans_lt hs
  have hm : DifferentiableAt ℂ (mellin f) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -((s.re + max b 0) / 2)) (b := -s.re - 1)
      f_locallyIntegrableOn ?_ ?_ (f_bot _) ?_
    · simpa using f_isBigO hM (r := (s.re + max b 0) / 2) (by linarith [le_max_left b 0])
        (by linarith [le_max_right b 0])
    · simp; linarith
    · simp
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

lemma g_eq_inv_zeta (hb1 : b < 1) {s : ℂ} (hs : 1 < s.re) : g s = (riemannZeta s)⁻¹ := by
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, (↗μ : ℕ → ℂ) k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    have := hM (1 - b) (by linarith)
    rw [show b + (1 - b) = 1 by ring] at this
    simpa using this
  have hL : g s = L ↗μ s := by
    rw [LSeries_eq_mul_integral _ zero_le_one hs
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs) hO, g, mellin]
    congr 1
    rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioi 1)
      measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)]
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      simp only [f, Set.indicator_of_mem ht, one_mul, smul_eq_mul, Mertens.M]
      rw [mul_comm]; congr 1; ring_nf
    · intro t ht
      have : t ∉ Set.Ioi (1 : ℝ) := ht.2
      simp [f, Set.indicator_of_notMem this]
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  rw [hL]
  exact eq_inv_of_mul_eq_one_right h1

/-- **Littlewood's criterion for every real b** (sufficient direction): if M(x) = O(x^{b+ε}) for every
ε > 0, then ζ has no zero with Re s > b. -/
theorem zeroFreeRight_of_mertens_bound : ZeroFreeRight b := by
  rcases le_or_gt 1 b with hb1 | hb1
  · exact zeroFreeRight_of_one_le hb1
  have hc : ZeroFreeRight (max b 0) := (zeroFreeRight_iff_inv_zeta_continuation _).mpr
    ⟨g, fun s hs => (g_differentiableAt hM hs).differentiableWithinAt,
      fun s hs => g_eq_inv_zeta hM hb1 hs⟩
  refine zeroFreeRight_of_nontrivial fun ρ hρ => ?_
  have h := hc ρ hρ.1
  rcases le_total b 0 with hb0 | hb0
  · rw [max_eq_right hb0] at h; linarith [hρ.2.1]
  · rwa [max_eq_left hb0] at h

end Mertens

end LeanClassics.Abscissa
