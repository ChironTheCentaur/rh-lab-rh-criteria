/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BagchiHardy.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Bagchi's Hardy-space form of the Nyman–Beurling–Báez-Duarte criterion (B. Bagchi, "On Nyman,
Beurling and Baez-Duarte's Hilbert space reformulation of the Riemann hypothesis", Proc. Indian
Acad. Sci. Math. Sci. 116 (2006) 137–146, arXiv:math/0607733, Theorem 2). In the Hardy space
H²(Ω) of the half-plane Ω = {Re s > 1/2}, with ‖F‖² = sup_{σ > 1/2} (1/2π) ∫ |F(σ + it)|² dt, put
  E(s) = 1/s,   F_λ(s) = (λ^s − λ) ζ(s)/s (0 ≤ λ ≤ 1),   G_l = F_{1/l}: G_l(s) = (l^{−s} − l^{−1}) ζ(s)/s.
Then RH ⇔ (ii) E is in the closed linear span of {G_l} ⇔ (iii) E is in the closed linear span of
{F_λ : 0 ≤ λ ≤ 1}. Both are stated as: for every η > 0 some finite combination has
∫ |E − ∑ a_k G_k|²(σ + it) dt ≤ η on every line σ > 1/2 (`riemannHypothesis_iff_bagchi`, over
l ≥ 2 since G_1 = 0; `riemannHypothesis_iff_bagchi_F`). The integrals are lower Lebesgue integrals,
so they are never a junk value.

Proof. For a finite combination put
  g(x) = 1 + ∑ a_k ({θ_k/x} − θ_k {1/x})        (0 < x ≤ 1, 0 ≤ θ_k ≤ 1),
a Nyman function (coefficients −a_k at θ_k and ∑ a_k θ_k at θ = 1, so ∑ c θ = 0).
* Mellin side (`mellin_gfun`): ∫₀¹ g(x) x^{s−1} dx = E(s) − ∑ a_k F_{θ_k}(s) for Re s > 0, s ≠ 1, from
  ∫₀¹ {θ/x} x^{s−1} dx = −θ/(1 − s) − θ^s ζ(s)/s (`integral_fract_div_mul_cpow'`, Nyman's formula
  extended from 0 < Re s < 1 to Re s > 0, s ≠ 1).
* Plancherel on the line Re s = σ ≥ 1/2 (`lintegral_line`, from `Nyman.Plancherel` applied to
  g(x) x^{σ−1/2}): ∫ |E − ∑ a_k F_{θ_k}|²(σ + it) dt = 2π ∫₀¹ |g(x)|² x^{2σ−1} dx. So the H² norm of
  E − ∑ a_k F_{θ_k} is ∫₀¹ |g|², the sup being the limit σ → 1/2⁺ (dominated convergence).
* Hence the H² distance from E to either span is an L²(0, 1) distance from 1 to Nyman functions:
  RH ⇒ (ii) is `Nyman.Converse.nyman_integer_of_riemannHypothesis` (θ_k = 1/k), (ii) ⇒ (iii) is
  G_l = F_{1/l}, and (iii) ⇒ RH is `Nyman.riemannHypothesis_of_nyman` (terms with θ_k = 0 vanish).
Bagchi's own proof of (iii) ⇒ (i) uses invariant subspaces of H²(Ω); here it goes through Nyman.
-/
import LeanClassics.NymanConverse

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace LeanClassics.Bagchi

/-- Bagchi's `E(s) = 1/s`. -/
def E (s : ℂ) : ℂ := 1 / s

/-- Bagchi's `G_l(s) = (l^{−s} − l^{−1}) ζ(s)/s`. (At `s = 1` Mathlib's `ζ(1)` is a junk value; a
single point is invisible to every line integral below.) -/
def G (k : ℕ) (s : ℂ) : ℂ := ((k : ℂ) ^ (-s) - (k : ℂ)⁻¹) * riemannZeta s / s

/-- Bagchi's `F_λ(s) = (λ^s − λ) ζ(s)/s`. -/
def F (l : ℝ) (s : ℂ) : ℂ := ((l : ℂ) ^ s - l) * riemannZeta s / s

/-- The function on `(0, 1]` whose Mellin transform is `E − ∑_{k<N} a_k F_{θ_k}`:
`g(x) = 1 + ∑_{k<N} a_k ({θ_k/x} − θ_k {1/x})`. -/
def gfun (N : ℕ) (a : ℕ → ℂ) (θ : ℕ → ℝ) (x : ℝ) : ℂ :=
  1 + ∑ k ∈ Finset.range N, a k * (((Int.fract (θ k / x) : ℝ) : ℂ) -
    ((θ k : ℝ) : ℂ) * ((Int.fract (1 / x) : ℝ) : ℂ))

/-- The dilations of (ii): `θ_k = 1/(k+2)`, so that `F_{θ_k} = G_{k+2}`. -/
def θG (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)

/-! ### 1. Nyman's Mellin formula on the whole half-plane `Re s > 0` -/

open Nyman in
/-- `∫₀¹ {θ/x} x^{s−1} dx = −θ/(1 − s) − θ^s ζ(s)/s` for `0 < θ ≤ 1`, `Re s > 0`, `s ≠ 1`
(Nyman's `integral_fract_div_mul_cpow` has `0 < Re s < 1`). -/
theorem integral_fract_div_mul_cpow' {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {s : ℂ} (hs : 0 < s.re)
    (hsne1 : s ≠ 1) :
    ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      -(θ : ℂ) / (1 - s) - (θ : ℂ) ^ s * riemannZeta s / s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have h1s : 1 - s ≠ 0 := sub_ne_zero.2 (Ne.symm hsne1)
  have hs10 : s - 1 ≠ 0 := sub_ne_zero.2 hsne1
  have hθc : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
  have step1 : ∫ x in Ioc (0 : ℝ) 1, ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) =
      mellin (fun t => H θ (θ * t⁻¹)) s := by
    rw [mellin, ← Ioi_inter_Iic, ← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := ht
    simp only [H, Set.indicator, mem_Iic, mem_Ici, smul_eq_mul]
    by_cases h1 : t ≤ 1
    · have : θ ≤ θ * t⁻¹ := le_mul_of_one_le_right hθ.le ((one_le_inv₀ ht0).2 h1)
      rw [if_pos h1, if_pos this, div_eq_mul_inv, mul_comm]
    · have : ¬ θ ≤ θ * t⁻¹ := by
        intro h
        exact h1 ((one_le_inv₀ ht0).1 ((le_mul_iff_one_le_right hθ).1 h))
      rw [if_neg h1, if_neg this, mul_zero]
  have step2 : mellin (fun t => H θ (θ * t⁻¹)) s = (θ : ℂ) ^ s * mellin (H θ) (-s) := by
    rw [show mellin (fun t => H θ (θ * t⁻¹)) s = mellin (fun u => H θ (θ * u)) (-s) from
      mellin_comp_inv (fun u => H θ (θ * u)) s, mellin_comp_mul_left (H θ) (-s) hθ, neg_neg,
      smul_eq_mul]
  have step4 : mellin (H θ) (-s) =
      ∫ u in Ioi θ, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) := by
    rw [mellin]
    conv_rhs => rw [← integral_Ici_eq_integral_Ioi]
    have hset : Ici θ = Ioi 0 ∩ Ici θ := by
      ext u
      simp only [mem_Ici, mem_inter_iff, mem_Ioi]
      constructor
      · intro h; exact ⟨by linarith, h⟩
      · exact fun h => h.2
    rw [hset, ← setIntegral_indicator measurableSet_Ici]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [H, Set.indicator, mem_Ici, smul_eq_mul]
    split_ifs <;> ring
  have hInt := integrableOn_fract_cpow hs hθ
  have step5 : ∫ u in Ioi θ, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      (∫ u in Ioc θ 1, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) + K s := by
    have h1 : IntegrableOn (fun u : ℝ => ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1)) (Ioi 1) :=
      hInt.mono_set (Ioi_subset_Ioi hθ1)
    rw [← Ioc_union_Ioi_eq_Ioi hθ1, setIntegral_union
      (Set.disjoint_left.2 fun u hu hu' => (not_lt.2 hu.2) hu' : Disjoint (Ioc θ 1) (Ioi (1 : ℝ)))
      (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))
      (hInt.mono_set Ioc_subset_Ioi_self) h1]
    rfl
  have step6 : ∫ u in Ioc θ 1, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
      (1 - (θ : ℂ) ^ (1 - s)) / (1 - s) := by
    rw [integral_Ioc_eq_integral_Ioo]
    have : ∫ u in Ioo θ 1, ((Int.fract u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 1) =
        ∫ u in Ioo θ 1, (u : ℂ) ^ (-s) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hu0 : (0 : ℝ) < u := hθ.trans hu.1
      have hu0c : (u : ℂ) ≠ 0 := by exact_mod_cast hu0.ne'
      rw [Int.fract_eq_self.2 ⟨hu0.le, hu.2⟩, Complex.cpow_sub _ _ hu0c, Complex.cpow_one]
      field_simp
    have hne : -s ≠ -1 := fun h => hsne1 (neg_inj.1 h)
    have h0 : (0 : ℝ) ∉ uIcc θ 1 := by
      rw [uIcc_of_le hθ1]; exact fun h => (not_le.2 hθ) h.1
    rw [this, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ1,
      integral_cpow (Or.inr ⟨hne, h0⟩), show -s + 1 = 1 - s by ring]
    push_cast
    rw [Complex.one_cpow]
  have hKs : K s = (s / (s - 1) - riemannZeta s) / s := by
    rw [zeta_eq_K hs hsne1]; field_simp; ring
  have hθs : (θ : ℂ) ^ s * (θ : ℂ) ^ (1 - s) = θ := by
    rw [← Complex.cpow_add _ _ hθc, show s + (1 - s) = 1 by ring, Complex.cpow_one]
  have hz : 1 / (1 - s) + 1 / (s - 1) = 0 := by field_simp; ring
  rw [step1, step2, step4, step5, step6, hKs]
  rw [show (θ : ℂ) ^ s * ((1 - (θ : ℂ) ^ (1 - s)) / (1 - s) + (s / (s - 1) - riemannZeta s) / s) =
      (θ : ℂ) ^ s * (1 / (1 - s) + 1 / (s - 1)) - ((θ : ℂ) ^ s * (θ : ℂ) ^ (1 - s)) / (1 - s) -
        (θ : ℂ) ^ s * riemannZeta s / s by field_simp; ring, hθs, hz]
  ring

/-! ### 2. The Mellin transform of `gfun` -/

lemma measurable_fract_div (θ : ℝ) : Measurable (fun x : ℝ => ((Int.fract (θ / x) : ℝ) : ℂ)) :=
  Complex.measurable_ofReal.comp (measurable_fract.comp (measurable_const.div measurable_id))

lemma measurable_gfun (N : ℕ) (a : ℕ → ℂ) (θ : ℕ → ℝ) : Measurable (gfun N a θ) := by
  unfold gfun
  refine measurable_const.add (Finset.measurable_sum _ fun k _ => measurable_const.mul ?_)
  exact (measurable_fract_div _).sub (measurable_const.mul (measurable_fract_div _))

lemma norm_fract_div_le (θ x : ℝ) : ‖((Int.fract (θ / x) : ℝ) : ℂ)‖ ≤ 1 := Nyman.norm_fract_le _

lemma theta_mem (k : ℕ) : 0 < θG k ∧ θG k ≤ 1 := by
  unfold θG
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

lemma thetaG_mem (k : ℕ) : 0 ≤ θG k ∧ θG k ≤ 1 := ⟨(theta_mem k).1.le, (theta_mem k).2⟩

/-- `gfun` is bounded by `1 + 2 ∑ ‖a_k‖` when every `θ_k ∈ [0, 1]`. -/
lemma norm_gfun_le (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) (x : ℝ) :
    ‖gfun N a θ x‖ ≤ 1 + ∑ k ∈ Finset.range N, ‖a k‖ * 2 := by
  unfold gfun
  refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_fract_div_le (θ k) x
  have h2 : ‖((θ k : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hθ k).1]; exact (hθ k).2
  have h3 : ‖((Int.fract (1 / x) : ℝ) : ℂ)‖ ≤ 1 := Nyman.norm_fract_le _
  rw [norm_mul]
  nlinarith [norm_nonneg ((θ k : ℝ) : ℂ), norm_nonneg ((Int.fract (1 / x) : ℝ) : ℂ)]

/-- `((1/r : ℝ) : ℂ)^s = r^{−s}` for `r > 0`. -/
lemma one_div_cpow {r : ℝ} (hr : 0 < r) (s : ℂ) : ((1 / r : ℝ) : ℂ) ^ s = (r : ℂ) ^ (-s) := by
  have harg : (r : ℂ).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_pos.ne
  rw [Complex.cpow_neg, one_div, Complex.ofReal_inv, Complex.inv_cpow _ _ harg]

/-- `G_{k+2} = F_{1/(k+2)}`. -/
lemma G_eq_F (k : ℕ) (s : ℂ) : G (k + 2) s = F (θG k) s := by
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [G, F, θG, one_div_cpow hk2]
  push_cast
  ring

/-- **Mellin transform of `gfun`.** For `θ_k ∈ [0, 1]`, `Re s > 0`, `s ≠ 1`:
`∫₀¹ g(x) x^{s−1} dx = E(s) − ∑_{k<N} a_k F_{θ_k}(s)`. -/
theorem mellin_gfun (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ∫ x in Ioc (0 : ℝ) 1, gfun N a θ x * (x : ℂ) ^ (s - 1) =
      E s - ∑ k ∈ Finset.range N, a k * F (θ k) s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  have hh : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_cpow' (by simp; linarith))
  have hfrac : ∀ θ : ℝ, IntegrableOn
      (fun x : ℝ => ((Int.fract (θ / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) (Ioc 0 1) := fun θ => by
    refine hh.norm.mono'
      ((measurable_fract_div θ).mul (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_fract_div_le _ _)
  set u : ℕ → ℝ → ℂ := fun k x =>
    ((Int.fract (θ k / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) -
      ((θ k : ℝ) : ℂ) * (((Int.fract (1 / x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1)) with hu
  have hui : ∀ k, IntegrableOn (u k) (Ioc 0 1) := fun k =>
    (hfrac _).sub ((hfrac 1).const_mul _)
  have hpt : ∀ x : ℝ, gfun N a θ x * (x : ℂ) ^ (s - 1) =
      (x : ℂ) ^ (s - 1) + ∑ k ∈ Finset.range N, a k * u k x := fun x => by
    simp only [gfun, hu, add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_add hh (integrable_finsetSum _ fun k _ => (hui k).const_mul (a k)),
    integral_finsetSum _ fun k _ => (hui k).const_mul (a k)]
  simp_rw [integral_const_mul]
  have hk : ∀ k ∈ Finset.range N, a k * ∫ x in Ioc (0 : ℝ) 1, u k x = -(a k * F (θ k) s) := by
    intro k _
    rw [hu]
    simp only
    rcases (hθ k).1.eq_or_lt with h0 | hpos
    · rw [← h0]
      simp [F, Complex.zero_cpow hs0]
    rw [integral_sub (hfrac _) ((hfrac 1).const_mul _), integral_const_mul,
      integral_fract_div_mul_cpow' hpos (hθ k).2 hs hs1,
      integral_fract_div_mul_cpow' one_pos le_rfl hs hs1, F]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.2 (Ne.symm hs1)
    field_simp
    ring
  rw [Finset.sum_congr rfl hk, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  have h1 : ∫ x in Ioc (0 : ℝ) 1, (x : ℂ) ^ (s - 1) = 1 / s := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl (by simp; linarith)), show s - 1 + 1 = s by ring]
    simp [Complex.zero_cpow hs0]
  rw [h1, E]

/-! ### 3. Plancherel on the line `Re s = σ` -/

/-- **Plancherel on `Re s = σ ≥ 1/2`.** For `g` measurable and bounded on `(0, 1]`,
`∫₀¹ |g(x)|² x^{2σ−1} dx = ∫ |∫₀¹ g(x) x^{σ + 2πiξ − 1} dx|² dξ`. -/
theorem integral_norm_sq_mellin_sigma {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1) =
      ∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1,
        g x * (x : ℂ) ^ ((σ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I - 1)‖ ^ 2 := by
  set h : ℝ → ℂ := fun x => g x * ((x ^ (σ - 1 / 2) : ℝ) : ℂ) with hh
  have hhm : Measurable h :=
    hg.mul (Complex.measurable_ofReal.comp (measurable_id.pow_const _))
  have hhB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖h x‖ ≤ B := by
    intro x hx
    simp only [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le _)]
    have : x ^ (σ - 1 / 2) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by linarith)
    calc ‖g x‖ * x ^ (σ - 1 / 2) ≤ ‖g x‖ * 1 := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ ≤ B := by rw [mul_one]; exact hB x hx
  have key := Nyman.Plancherel.integral_norm_sq_mellin hhm hhB
  have lhs : ∫ x in Ioc (0 : ℝ) 1, ‖h x‖ ^ 2 = ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le _), mul_pow]
    rw [← Real.rpow_natCast (x ^ (σ - 1 / 2)), ← Real.rpow_mul hx.1.le]
    congr 2
    push_cast; ring
  have rhs : ∀ ξ : ℝ, ∫ x in Ioc (0 : ℝ) 1, h x * (x : ℂ) ^ (Nyman.Plancherel.sLine ξ - 1) =
      ∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ ((σ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I - 1) := by
    intro ξ
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    simp only [hh]
    rw [Complex.ofReal_cpow hx.1.le, mul_assoc, ← Complex.cpow_add _ _ hx0]
    congr 2
    simp only [Nyman.Plancherel.sLine]
    push_cast; ring
  rw [← lhs, key]
  congr 1
  funext ξ
  rw [rhs]

/-- The Mellin transform `M(s) = ∫₀¹ g(x) x^{s−1} dx`. -/
def M (g : ℝ → ℂ) (s : ℂ) : ℂ := ∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ (s - 1)

lemma integrableOn_norm_sq_mul_rpow {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    IntegrableOn (fun x => ‖g x‖ ^ 2 * x ^ (2 * σ - 1)) (Ioc (0 : ℝ) 1) := by
  refine Measure.integrableOn_of_bounded (M := B ^ 2) measure_Ioc_lt_top.ne
    ((hg.norm.pow_const 2).mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx1 : x ^ (2 * σ - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by linarith)
  have hx0 : 0 ≤ x ^ (2 * σ - 1) := Real.rpow_nonneg hx.1.le _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hg' : ‖g x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB x hx) 2
  nlinarith [sq_nonneg ‖g x‖]

/-- **Plancherel on the line, in `t`, as a lower integral.** For `g` measurable and bounded on
`(0, 1]` and `σ ≥ 1/2`: `∫⁻ |M(σ + it)|² dt = 2π ∫₀¹ |g(x)|² x^{2σ−1} dx`. -/
theorem lintegral_norm_sq_M {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    ∫⁻ t : ℝ, ‖M g ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 =
      ENNReal.ofReal (2 * π * ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1)) := by
  set I0 := ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 * x ^ (2 * σ - 1) with hI0
  set Φ : ℝ → ℝ := fun ξ => ‖M g ((σ : ℂ) + ((2 * π * ξ : ℝ) : ℂ) * I)‖ ^ 2 with hΦ
  have hPl : ∫ ξ, Φ ξ = I0 := (integral_norm_sq_mellin_sigma hg hB hσ).symm
  have hΦi : Integrable Φ := by
    by_cases h0 : I0 = 0
    · -- `g = 0` a.e. on `(0, 1]`, so `M g ≡ 0`
      have hint := integrableOn_norm_sq_mul_rpow hg hB hσ
      have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun x => ‖g x‖ ^ 2 * x ^ (2 * σ - 1) :=
        by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
           exact mul_nonneg (by positivity) (Real.rpow_nonneg hx.1.le _)
      have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 h0
      have hg0 : ∀ s : ℂ, M g s = 0 := fun s => by
        unfold M
        refine (integral_congr_ae ?_).trans (integral_zero ℝ ℂ)
        filter_upwards [hae, ae_restrict_mem measurableSet_Ioc] with x hx hxm
        have hxp : 0 < x ^ (2 * σ - 1) := Real.rpow_pos_of_pos hxm.1 _
        have h2 : ‖g x‖ ^ 2 = 0 := by
          rcases mul_eq_zero.1 hx with h | h
          · exact h
          · exact absurd h hxp.ne'
        have hgx : g x = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2)
        simp [hgx]
      have : Φ = 0 := by funext ξ; simp [hΦ, hg0]
      rw [this]; exact integrable_zero _ _ _
    · exact Integrable.of_integral_ne_zero (by rw [hPl]; exact h0)
  set Ψ : ℝ → ℝ := fun t => ‖M g ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 with hΨ
  have hc : (2 * π)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hΨΦ : Ψ = fun t => Φ ((2 * π)⁻¹ * t) := by
    funext t
    simp only [hΨ, hΦ]
    congr 4
    push_cast
    field_simp
  have hΨi : Integrable Ψ := by rw [hΨΦ]; exact hΦi.comp_mul_left' hc
  have hΨint : ∫ t, Ψ t = 2 * π * I0 := by
    rw [hΨΦ, Measure.integral_comp_mul_left, hPl, inv_inv, smul_eq_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  rw [← hΨint, ofReal_integral_eq_lintegral_ofReal hΨi (Eventually.of_forall fun t => by positivity)]
  refine lintegral_congr fun t => ?_
  simp only [hΨ]
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### 4. The line integral of `E − ∑ a_k F_{θ_k}` -/

lemma ae_ne_zero : ∀ᵐ t : ℝ, t ≠ 0 := by
  rw [ae_iff]
  simp

/-- **The H²-norm identity.** For `θ_k ∈ [0, 1]` and `σ > 1/2`:
`∫⁻ |E − ∑_{k<N} a_k F_{θ_k}|²(σ + it) dt = 2π ∫₀¹ |g(x)|² x^{2σ−1} dx`, `g = gfun N a θ`. -/
theorem lintegral_line (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) -
        ∑ k ∈ Finset.range N, a k * F (θ k) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 =
      ENNReal.ofReal (2 * π * ∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2 * x ^ (2 * σ - 1)) := by
  rw [← lintegral_norm_sq_M (measurable_gfun N a θ) (fun x _ => norm_gfun_le N a hθ x) hσ.le]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_zero] with t ht
  have hre : 0 < ((σ : ℂ) + (t : ℂ) * I).re := by simp; linarith
  have hne : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h => by
    have := congrArg Complex.im h; simp at this; exact ht this
  rw [M, mellin_gfun N a hθ hre hne]

/-- The difference `E − ∑ a_k F_{θ_k}` has finite norm on every line `σ > 1/2`, bounded by
`2π ∫₀¹ |g|²` uniformly in `σ`. -/
theorem lintegral_line_le (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) {σ : ℝ}
    (hσ : 1 / 2 < σ) :
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) -
        ∑ k ∈ Finset.range N, a k * F (θ k) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * π * ∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2) := by
  rw [lintegral_line N a hθ hσ]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hB := fun x (_ : x ∈ Ioc (0 : ℝ) 1) => norm_gfun_le N a hθ x
  refine setIntegral_mono_on (integrableOn_norm_sq_mul_rpow (measurable_gfun N a θ) hB hσ.le)
    ?_ measurableSet_Ioc fun x hx => ?_
  · refine (integrableOn_norm_sq_mul_rpow (measurable_gfun N a θ) hB
      (le_refl (1 / 2 : ℝ))).congr_fun (fun x _ => ?_) measurableSet_Ioc
    norm_num
  · have hx1 : x ^ (2 * σ - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by linarith)
    nlinarith [sq_nonneg ‖gfun N a θ x‖]

/-- Sanity value: `∫ |E(σ + it)|² dt = ∫ dt/(σ² + t²) = π/σ` (the case `N = 0`, `g = 1`). -/
theorem lintegral_norm_sq_E {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 = ENNReal.ofReal (π / σ) := by
  have h := lintegral_line 0 (fun _ => 0) thetaG_mem hσ
  simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h
  rw [h]
  congr 1
  have hb : ∀ x : ℝ, gfun 0 (fun _ => 0) θG x = 1 := fun x => by simp [gfun]
  simp only [hb, norm_one, one_pow, one_mul]
  have hσ0 : (0 : ℝ) < σ := by linarith
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith))]
  rw [show 2 * σ - 1 + 1 = 2 * σ by ring, Real.one_rpow,
    Real.zero_rpow (by positivity : (2 * σ) ≠ 0), sub_zero]
  field_simp

/-- As `σ → 1/2⁺`, `∫₀¹ |g|² x^{2σ−1} → ∫₀¹ |g|²`. -/
theorem tendsto_integral_sigma (N : ℕ) (a : ℕ → ℂ) {θ : ℕ → ℝ} (hθ : ∀ k, 0 ≤ θ k ∧ θ k ≤ 1) :
    Tendsto (fun σ : ℝ => ∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2 * x ^ (2 * σ - 1))
      (𝓝[>] (1 / 2)) (𝓝 (∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2)) := by
  set B := 1 + ∑ k ∈ Finset.range N, ‖a k‖ * 2
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B ^ 2) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun σ =>
      (((measurable_gfun N a θ).norm.pow_const 2).mul
        (measurable_id.pow_const _)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hσ' : (1 / 2 : ℝ) < σ := hσ
    have hx1 : x ^ (2 * σ - 1) ≤ 1 := Real.rpow_le_one hx.1.le hx.2 (by linarith)
    have hx0 : 0 ≤ x ^ (2 * σ - 1) := Real.rpow_nonneg hx.1.le _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hg' : ‖gfun N a θ x‖ ^ 2 ≤ B ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_gfun_le N a hθ x) 2
    nlinarith [sq_nonneg ‖gfun N a θ x‖]
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have : Tendsto (fun σ : ℝ => x ^ (2 * σ - 1)) (𝓝[>] (1 / 2)) (𝓝 (x ^ (2 * (1 / 2 : ℝ) - 1))) :=
      tendsto_const_nhds.rpow
        ((((continuous_const.mul continuous_id).sub continuous_const).tendsto (1 / 2)).mono_left
          nhdsWithin_le_nhds) (Or.inl hx.1.ne')
    have h0 : x ^ (2 * (1 / 2 : ℝ) - 1) = 1 := by norm_num
    rw [h0] at this
    simpa using this.const_mul (‖gfun N a θ x‖ ^ 2)

/-! ### 5. The criterion -/

/-- **Bagchi (2006), Theorem 2 (i) ⇒ (ii).** Under RH, `E(s) = 1/s` is an `H²(Ω)` limit of finite
combinations of `G_l(s) = (l^{−s} − l^{−1}) ζ(s)/s`, `l ≥ 2`. -/
theorem bagchi_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ η : ℝ, 0 < η → ∃ (N : ℕ) (a : ℕ → ℂ), ∀ σ : ℝ, 1 / 2 < σ →
      ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) -
        ∑ k ∈ Finset.range N, a k * G (k + 2) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
          ENNReal.ofReal η := by
  intro η hη
  obtain ⟨n, c, hsum, hint⟩ :=
    Nyman.Converse.nyman_integer_of_riemannHypothesis hRH (η / (2 * π)) (by positivity)
  set c' : ℕ → ℂ := fun j => if h : j < n then c ⟨j, h⟩ else 0 with hc'
  have hfin : ∀ f : ℕ → ℂ,
      ∑ k : Fin n, c k * f k = c' 0 * f 0 + ∑ j ∈ Finset.range n, c' (j + 1) * f (j + 1) := by
    intro f
    have h1 : ∑ k : Fin n, c k * f k = ∑ j ∈ Finset.range n, c' j * f j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => c' j * f j)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [hc', k.isLt]
    rw [h1, ← add_zero (∑ j ∈ Finset.range n, c' j * f j),
      show (0 : ℂ) = c' n * f n by simp [hc'], ← Finset.sum_range_succ, Finset.sum_range_succ']
    ring
  refine ⟨n, fun j => -c' (j + 1), fun σ hσ => ?_⟩
  simp_rw [G_eq_F]
  refine (lintegral_line_le n _ thetaG_mem hσ).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcast : ∀ j : ℕ, (((j + 1 : ℕ) : ℝ) + 1) = (j : ℝ) + 2 := fun j => by push_cast; ring
  have hsum' := hsum
  rw [hfin (fun j => ((1 / ((j : ℝ) + 1) : ℝ) : ℂ))] at hsum'
  simp only [hcast, Nat.cast_zero, zero_add, div_one, Complex.ofReal_one, mul_one] at hsum'
  have hpt : ∀ x : ℝ, gfun n (fun j => -c' (j + 1)) θG x =
      1 - ∑ k : Fin n, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ) := by
    intro x
    rw [hfin (fun j => ((Int.fract ((1 / ((j : ℝ) + 1)) / x) : ℝ) : ℂ))]
    simp only [hcast, Nat.cast_zero, zero_add, div_one, gfun, θG]
    have e : ∑ j ∈ Finset.range n, -c' (j + 1) * (((Int.fract ((1 / ((j : ℝ) + 2)) / x) : ℝ) : ℂ) -
          ((1 / ((j : ℝ) + 2) : ℝ) : ℂ) * ((Int.fract (1 / x) : ℝ) : ℂ)) =
        ((Int.fract (1 / x) : ℝ) : ℂ) *
            ∑ j ∈ Finset.range n, c' (j + 1) * ((1 / ((j : ℝ) + 2) : ℝ) : ℂ) -
          ∑ j ∈ Finset.range n, c' (j + 1) * ((Int.fract ((1 / ((j : ℝ) + 2)) / x) : ℝ) : ℂ) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [e]
    linear_combination ((Int.fract (1 / x) : ℝ) : ℂ) * hsum'
  have hle : ∫ x in Ioc (0 : ℝ) 1, ‖gfun n (fun j => -c' (j + 1)) θG x‖ ^ 2 ≤ η / (2 * π) := by
    simp_rw [hpt]; exact hint.le
  have h2π : 0 < 2 * π := by positivity
  calc 2 * π * ∫ x in Ioc (0 : ℝ) 1, ‖gfun n (fun j => -c' (j + 1)) θG x‖ ^ 2
      ≤ 2 * π * (η / (2 * π)) := mul_le_mul_of_nonneg_left hle h2π.le
    _ = η := by field_simp

/-- **Bagchi (2006), Theorem 2 (iii) ⇒ (i).** If `E(s) = 1/s` is an `H²(Ω)` limit of finite
combinations of `F_λ(s) = (λ^s − λ) ζ(s)/s`, `0 ≤ λ ≤ 1`, then RH holds. -/
theorem riemannHypothesis_of_bagchi_F
    (h : ∀ η : ℝ, 0 < η → ∃ (N : ℕ) (a : ℕ → ℂ) (θ : ℕ → ℝ), (∀ k, 0 ≤ θ k ∧ θ k ≤ 1) ∧
      ∀ σ : ℝ, 1 / 2 < σ →
        ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) -
          ∑ k ∈ Finset.range N, a k * F (θ k) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
            ENNReal.ofReal η) :
    RiemannHypothesis := by
  refine Nyman.riemannHypothesis_of_nyman fun ε hε => ?_
  obtain ⟨N, a, θ, hθ, ha⟩ := h (π * ε) (by positivity)
  have h2π : 0 < 2 * π := by positivity
  -- on every line, `∫₀¹ |g|² x^{2σ−1} ≤ ε/2`
  have hline : ∀ σ : ℝ, 1 / 2 < σ →
      ∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2 * x ^ (2 * σ - 1) ≤ ε / 2 := by
    intro σ hσ
    have := ha σ hσ
    rw [lintegral_line N a hθ hσ, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    have : 2 * π * ∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2 * x ^ (2 * σ - 1) ≤
        2 * π * (ε / 2) := by linarith
    exact le_of_mul_le_mul_left this h2π
  have hlim : ∫ x in Ioc (0 : ℝ) 1, ‖gfun N a θ x‖ ^ 2 ≤ ε / 2 :=
    le_of_tendsto (tendsto_integral_sigma N a hθ)
      (eventually_nhdsWithin_of_forall fun σ hσ => hline σ hσ)
  -- the Nyman function: θ_k with coefficient −a_k (θ_k = 0 replaced by θ = 1 with coefficient 0),
  -- and θ = 1 with ∑ a_k θ_k
  set θ' : Fin (N + 1) → ℝ := Fin.snoc (fun k : Fin N => if θ k = 0 then 1 else θ k) 1 with hθ'
  set c : Fin (N + 1) → ℂ := Fin.snoc (fun k : Fin N => if θ k = 0 then 0 else -a k)
    (∑ k ∈ Finset.range N, a k * ((θ k : ℝ) : ℂ)) with hc
  have hterm : ∀ (k : ℕ) (y : ℝ), (if θ k = 0 then (0 : ℂ) else -a k) *
      ((Int.fract ((if θ k = 0 then 1 else θ k) / y) : ℝ) : ℂ) =
        -(a k * ((Int.fract (θ k / y) : ℝ) : ℂ)) := by
    intro k y
    split_ifs with h0
    · simp [h0]
    · ring
  have hterm' : ∀ k : ℕ, (if θ k = 0 then (0 : ℂ) else -a k) *
      (((if θ k = 0 then 1 else θ k) : ℝ) : ℂ) = -(a k * ((θ k : ℝ) : ℂ)) := by
    intro k
    split_ifs with h0
    · simp [h0]
    · ring
  refine ⟨N + 1, c, θ', fun k => ?_, ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [hθ']
    · simp only [hθ', Fin.snoc_castSucc]
      split_ifs with h0
      · exact ⟨one_pos, le_rfl⟩
      · exact ⟨lt_of_le_of_ne (hθ k).1 (Ne.symm h0), (hθ k).2⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [hθ', hc, Fin.snoc_castSucc, Fin.snoc_last, Complex.ofReal_one, mul_one]
    simp only [hterm']
    rw [← Fin.sum_univ_eq_sum_range (fun k => a k * ((θ k : ℝ) : ℂ)), Finset.sum_neg_distrib]
    ring
  · have hpt : ∀ x : ℝ, 1 - ∑ k, c k * ((Int.fract (θ' k / x) : ℝ) : ℂ) = gfun N a θ x := by
      intro x
      rw [Fin.sum_univ_castSucc]
      simp only [hθ', hc, Fin.snoc_castSucc, Fin.snoc_last, gfun]
      simp only [hterm]
      rw [← Fin.sum_univ_eq_sum_range (fun k => a k * (((Int.fract (θ k / x) : ℝ) : ℂ) -
          ((θ k : ℝ) : ℂ) * ((Int.fract (1 / x) : ℝ) : ℂ))),
        ← Fin.sum_univ_eq_sum_range (fun k => a k * ((θ k : ℝ) : ℂ)), Finset.sum_mul]
      simp only [Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
      have : ∀ k : Fin N, a k * (((θ k : ℝ) : ℂ) * ((Int.fract (1 / x) : ℝ) : ℂ)) =
          a k * ((θ k : ℝ) : ℂ) * ((Int.fract (1 / x) : ℝ) : ℂ) := fun k => by ring
      simp only [this]
      ring
    simp_rw [hpt]
    linarith

/-- **Bagchi (2006), Theorem 2 (ii) ⇒ (i).** If `E(s) = 1/s` is an `H²(Ω)` limit of finite
combinations of `G_l(s) = (l^{−s} − l^{−1}) ζ(s)/s`, `l ≥ 2`, then RH holds. -/
theorem riemannHypothesis_of_bagchi
    (h : ∀ η : ℝ, 0 < η → ∃ (N : ℕ) (a : ℕ → ℂ), ∀ σ : ℝ, 1 / 2 < σ →
      ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) -
        ∑ k ∈ Finset.range N, a k * G (k + 2) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
          ENNReal.ofReal η) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_bagchi_F fun η hη => ?_
  obtain ⟨N, a, ha⟩ := h η hη
  refine ⟨N, a, θG, thetaG_mem, fun σ hσ => ?_⟩
  simpa only [G_eq_F] using ha σ hσ

/-- **Bagchi's criterion (2006), Theorem 2 (i) ⇔ (ii)**: RH holds iff `E(s) = 1/s` lies in the
closure, in the Hardy space `H²(Ω)`, `Ω = {Re s > 1/2}`, of the linear span of
`G_l(s) = (l^{−s} − l^{−1}) ζ(s)/s`, `l ≥ 2`: for every `η > 0` some finite combination has
`∫ |E − ∑ a_k G_k|²(σ + it) dt ≤ η` on every line `σ > 1/2`. -/
theorem riemannHypothesis_iff_bagchi :
    RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (N : ℕ) (a : ℕ → ℂ), ∀ σ : ℝ, 1 / 2 < σ →
      ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) -
        ∑ k ∈ Finset.range N, a k * G (k + 2) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤ ENNReal.ofReal η :=
  ⟨bagchi_of_riemannHypothesis, riemannHypothesis_of_bagchi⟩

/-- **Bagchi's criterion (2006), Theorem 2 (i) ⇔ (iii)**: RH holds iff `E(s) = 1/s` lies in the
closure, in `H²(Ω)`, of the linear span of `F_λ(s) = (λ^s − λ) ζ(s)/s`, `0 ≤ λ ≤ 1`. -/
theorem riemannHypothesis_iff_bagchi_F :
    RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (N : ℕ) (a : ℕ → ℂ) (θ : ℕ → ℝ),
      (∀ k, 0 ≤ θ k ∧ θ k ≤ 1) ∧ ∀ σ : ℝ, 1 / 2 < σ →
        ∫⁻ t : ℝ, ‖E ((σ : ℂ) + (t : ℂ) * I) -
          ∑ k ∈ Finset.range N, a k * F (θ k) ((σ : ℂ) + (t : ℂ) * I)‖ₑ ^ 2 ≤
            ENNReal.ofReal η := by
  refine ⟨fun hRH η hη => ?_, riemannHypothesis_of_bagchi_F⟩
  obtain ⟨N, a, ha⟩ := bagchi_of_riemannHypothesis hRH η hη
  refine ⟨N, a, θG, thetaG_mem, fun σ hσ => ?_⟩
  simpa only [G_eq_F] using ha σ hσ

end LeanClassics.Bagchi
