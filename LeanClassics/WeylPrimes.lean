/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/WeylPrimes.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.KroneckerPrimes
import Mathlib.Analysis.Fourier.AddCircleMulti

/-!
# Weyl equidistribution of the prime phases `(p^{-iτ})_{p ∈ Q}` on the finite torus

`weyl_primes`: for a finite set `Q` of primes and any continuous `F` on the torus
`UnitAddTorus Q = Q → ℝ/ℤ`, the time average of `F` along the flow
`τ ↦ (−τ log p / 2π mod 1)_{p ∈ Q}` converges to the Haar integral of `F`:
`(1/T) ∫_0^T F(ang τ) dτ → ∫ F dHaar`. `weyl_primes_phase` restates it for a continuous `f` of the
unimodular phases themselves: `(1/T) ∫_0^T f((p^{-iτ})_{p ∈ Q}) dτ → ∫ f((e(x_p))_{p ∈ Q}) dHaar(x)`.
This is the finite-torus limit law that Bagchi's limit theorem needs (plan:
`BAGCHI_CONVERSE_PLAN.md`, "Missing" item 1); `KroneckerPrimes.kronecker_primes` gave only lower
bounds on boxes.

Proof (Weyl's criterion). For a monomial `mFourier m`, `m : Q → ℤ`, the flow gives the exponential
`e^{iλ_m τ}` with `λ_m = −∑ m_p log p`; `λ_m ≠ 0` for `m ≠ 0` by unique factorisation
(`KroneckerPrimes.lam_injective`, applied to the positive and negative parts of `m`), so the mean
tends to `0 = ∫ mFourier m` (`ZetaMeanSquare.norm_integral_exp_le`), and for `m = 0` both sides are `1`.
Both sides are linear in `F` and `1`-Lipschitz for the sup norm, so the set of good `F` is a closed
submodule; it contains the span of the monomials, which is dense by Stone–Weierstrass
(`UnitAddTorus.span_mFourier_closure_eq_top` in Mathlib). This replaces the product-Fejér route: the
density statement is already in Mathlib.
-/

open Complex Real Set Filter Topology MeasureTheory UnitAddTorus

noncomputable section

namespace LeanClassics.WeylPrimes

open LeanClassics.ZetaMeanSquare LeanClassics.KroneckerPrimes

/-- Normalised Haar measure on the torus `Q → ℝ/ℤ` (product of the probability Haar measures). -/
abbrev haarTorus (Q : Finset ℕ) : Measure (UnitAddTorus Q) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

instance (Q : Finset ℕ) : IsProbabilityMeasure (haarTorus Q) := by
  unfold haarTorus; infer_instance

/-- The prime flow on the torus: `ang Q τ p = −τ log p / 2π mod 1`, so `e(ang Q τ p) = p^{-iτ}`. -/
def ang (Q : Finset ℕ) (τ : ℝ) : UnitAddTorus Q :=
  fun p => ((-(τ * Real.log p) / (2 * π) : ℝ) : UnitAddCircle)

lemma continuous_ang (Q : Finset ℕ) : Continuous (ang Q) := by
  unfold ang
  exact continuous_pi fun p => (AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)

lemma fourier_ang (Q : Finset ℕ) (n : ℤ) (τ : ℝ) (p : Q) :
    fourier n (ang Q τ p) = cexp ((-((n : ℝ) * Real.log p) : ℝ) * τ * I) := by
  rw [ang, fourier_coe_apply]
  congr 1
  push_cast
  field_simp

/-- `e(ang Q τ p) = p^{-iτ}`. -/
lemma fourier_one_ang {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (τ : ℝ) (p : Q) :
    fourier 1 (ang Q τ p) = (p : ℂ) ^ (-(τ : ℂ) * I) := by
  rw [fourier_ang, ← u_eq_cpow (hQ p p.2).ne_zero, u]
  push_cast; ring_nf

/-- The frequency of the monomial `mFourier m` along the flow: `λ_m = −∑ m_p log p`. -/
def lamZ (Q : Finset ℕ) (m : Q → ℤ) : ℝ := ∑ p : Q, -((m p : ℝ) * Real.log p)

lemma mFourier_ang (Q : Finset ℕ) (m : Q → ℤ) (τ : ℝ) :
    mFourier m (ang Q τ) = cexp ((lamZ Q m : ℂ) * τ * I) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_ang, lamZ]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]

/-- **Unique factorisation, integer exponents**: `λ_m = 0` only for `m = 0`. -/
lemma lamZ_ne_zero {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {m : Q → ℤ} (hm : m ≠ 0) :
    lamZ Q m ≠ 0 := by
  intro h
  apply hm
  set a : Q → ℕ := fun p => (m p).toNat
  set b : Q → ℕ := fun p => (-m p).toNat
  have hab : lamZ Q m = lam Q a - lam Q b := by
    simp only [lamZ, lam, a, b, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have e : (((m p).toNat : ℤ) : ℝ) - (((-m p).toNat : ℤ) : ℝ) = (m p : ℝ) := by
      rw [← Int.cast_sub, Int.toNat_sub_toNat_neg]
    push_cast at e
    rw [← e]; ring
  have hab' : a = b := lam_injective hQ (by linarith)
  funext p
  have := congrFun hab' p
  simp only [a, b] at this
  have e := Int.toNat_sub_toNat_neg (m p)
  rw [this, sub_self] at e
  exact e.symm

/-- Haar integral of a monomial: `1` at `m = 0`, else `0`. -/
lemma integral_mFourier (Q : Finset ℕ) (m : Q → ℤ) :
    ∫ x, mFourier m x ∂haarTorus Q = if m = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [mFourier_zero]
  · rw [haarTorus, show (mFourier m : UnitAddTorus Q → ℂ) = fun x => ∏ i, fourier (m i) (x i) from rfl,
      integral_fintype_prod_eq_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle)
      (fourier_add_half_inv_index hi one_pos)

/-- The time average `(1/T) ∫_0^T F(ang Q τ) dτ`. -/
def mean (Q : Finset ℕ) (F : C(UnitAddTorus Q, ℂ)) (T : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, F (ang Q τ)

/-- The test functions whose time average converges to the Haar integral. -/
def Good (Q : Finset ℕ) (F : C(UnitAddTorus Q, ℂ)) : Prop :=
  Tendsto (mean Q F) atTop (𝓝 (∫ x, F x ∂haarTorus Q))

lemma intervalIntegrable_comp (Q : Finset ℕ) (F : C(UnitAddTorus Q, ℂ)) (a b : ℝ) :
    IntervalIntegrable (fun τ => F (ang Q τ)) volume a b :=
  (F.continuous.comp (continuous_ang Q)).intervalIntegrable a b

lemma integrable_torus (Q : Finset ℕ) (F : C(UnitAddTorus Q, ℂ)) :
    Integrable (fun x => F x) (haarTorus Q) := by
  refine Integrable.of_bound F.continuous.aestronglyMeasurable ‖F‖ ?_
  exact Eventually.of_forall fun x => F.norm_coe_le_norm x

lemma mean_add (Q : Finset ℕ) (F G : C(UnitAddTorus Q, ℂ)) (T : ℝ) :
    mean Q (F + G) T = mean Q F T + mean Q G T := by
  simp only [mean, ContinuousMap.add_apply]
  rw [intervalIntegral.integral_add (intervalIntegrable_comp Q F 0 T)
    (intervalIntegrable_comp Q G 0 T), mul_add]

lemma mean_smul (Q : Finset ℕ) (c : ℂ) (F : C(UnitAddTorus Q, ℂ)) (T : ℝ) :
    mean Q (c • F) T = c * mean Q F T := by
  simp only [mean, ContinuousMap.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

/-- The time average is `1`-Lipschitz in `F` for the sup norm. -/
lemma norm_mean_sub_le (Q : Finset ℕ) (F G : C(UnitAddTorus Q, ℂ)) {T : ℝ} (hT : 0 < T) :
    ‖mean Q F T - mean Q G T‖ ≤ ‖F - G‖ := by
  have e : mean Q F T - mean Q G T = (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, (F - G) (ang Q τ) := by
    simp only [mean, ContinuousMap.sub_apply]
    rw [intervalIntegral.integral_sub (intervalIntegrable_comp Q F 0 T)
      (intervalIntegrable_comp Q G 0 T), mul_sub]
  rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun τ => (F - G) (ang Q τ)) (C := ‖F - G‖) fun τ _ => (F - G).norm_coe_le_norm _
  rw [sub_zero, abs_of_pos hT] at h
  calc T⁻¹ * ‖∫ τ in (0 : ℝ)..T, (F - G) (ang Q τ)‖ ≤ T⁻¹ * (‖F - G‖ * T) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = ‖F - G‖ := by field_simp

/-- The Haar integral is `1`-Lipschitz in `F` for the sup norm. -/
lemma norm_integral_sub_le (Q : Finset ℕ) (F G : C(UnitAddTorus Q, ℂ)) :
    ‖(∫ x, F x ∂haarTorus Q) - ∫ x, G x ∂haarTorus Q‖ ≤ ‖F - G‖ := by
  rw [← integral_sub (integrable_torus Q F) (integrable_torus Q G)]
  have h := norm_integral_le_of_norm_le_const (μ := haarTorus Q)
    (f := fun x => F x - G x) (C := ‖F - G‖)
    (Eventually.of_forall fun x => by
      rw [← ContinuousMap.sub_apply]; exact (F - G).norm_coe_le_norm x)
  rwa [probReal_univ, mul_one] at h

/-- The good test functions form a submodule. -/
def goodSubmodule (Q : Finset ℕ) : Submodule ℂ C(UnitAddTorus Q, ℂ) where
  carrier := {F | Good Q F}
  add_mem' {F G} hF hG := by
    show Good Q (F + G)
    unfold Good
    simp only [funext (mean_add Q F G), ContinuousMap.add_apply]
    rw [integral_add (integrable_torus Q F) (integrable_torus Q G)]
    exact hF.add hG
  zero_mem' := by
    show Good Q 0
    unfold Good
    have : mean Q 0 = fun _ => 0 := by funext T; simp [mean]
    rw [this]
    simp
  smul_mem' c F hF := by
    show Good Q (c • F)
    unfold Good
    simp only [funext (mean_smul Q c F), ContinuousMap.smul_apply, smul_eq_mul]
    rw [integral_const_mul]
    exact hF.const_mul c

/-- **Weyl's criterion** for the monomials. -/
lemma good_mFourier {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (m : Q → ℤ) : Good Q (mFourier m) := by
  unfold Good
  rw [integral_mFourier]
  split_ifs with h
  · subst h
    rw [mFourier_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [mean, ContinuousMap.one_apply, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one]
    have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
  · have hl := lamZ_ne_zero hQ h
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_const_nhds (x := 2 / |lamZ Q m|)).mul tendsto_inv_atTop_zero |>.trans
        (by rw [mul_zero]))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simp only [mean, mFourier_ang]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_integral_exp_le hl T) (by positivity)

lemma isClosed_good (Q : Finset ℕ) : IsClosed {F : C(UnitAddTorus Q, ℂ) | Good Q F} := by
  refine isClosed_of_closure_subset fun F hF => ?_
  show Good Q F
  unfold Good
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.mp hF (ε / 3) (by positivity)
  have hG' : Good Q G := hG
  rw [dist_eq_norm] at hFG
  filter_upwards [Metric.tendsto_nhds.mp hG' (ε / 3) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with T hT hT0
  rw [dist_eq_norm] at hT ⊢
  have h1 := norm_mean_sub_le Q F G hT0
  have h2 := norm_integral_sub_le Q G F
  rw [← norm_neg (G - F), neg_sub] at h2
  have t1 := norm_sub_le_norm_sub_add_norm_sub (mean Q F T) (mean Q G T) (∫ x, F x ∂haarTorus Q)
  have t2 := norm_sub_le_norm_sub_add_norm_sub (mean Q G T) (∫ x, G x ∂haarTorus Q)
    (∫ x, F x ∂haarTorus Q)
  linarith

/-- **Weyl equidistribution of the prime phases on the finite torus**: for a finite set `Q` of
primes and every continuous `F : C((ℝ/ℤ)^Q, ℂ)`,
`(1/T) ∫_0^T F(−τ log p / 2π mod 1)_{p ∈ Q} dτ → ∫ F dHaar` as `T → ∞`. -/
theorem weyl_primes (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (F : C(UnitAddTorus Q, ℂ)) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, F (ang Q τ)) atTop
      (𝓝 (∫ x, F x ∂haarTorus Q)) := by
  have hspan : Submodule.span ℂ (range (mFourier (d := Q))) ≤ goodSubmodule Q :=
    Submodule.span_le.mpr (by rintro _ ⟨m, rfl⟩; exact good_mFourier hQ m)
  have hcl : (Submodule.span ℂ (range (mFourier (d := Q)))).topologicalClosure ≤
      goodSubmodule Q :=
    Submodule.topologicalClosure_minimal _ hspan (isClosed_good Q)
  rw [span_mFourier_closure_eq_top] at hcl
  exact hcl (Submodule.mem_top (x := F))

/-- **Weyl equidistribution, phase form**: for a finite set `Q` of primes and every continuous
`f : (Q → ℂ) → ℂ`, `(1/T) ∫_0^T f((p^{-iτ})_{p ∈ Q}) dτ → ∫ f((e(x_p))_{p ∈ Q}) dHaar(x)`. -/
theorem weyl_primes_phase (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (f : (Q → ℂ) → ℂ)
    (hf : Continuous f) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, f fun p => (p : ℂ) ^ (-(τ : ℂ) * I))
      atTop (𝓝 (∫ x, f (fun p => fourier 1 (x p)) ∂haarTorus Q)) := by
  let F : C(UnitAddTorus Q, ℂ) :=
    ⟨fun x => f fun p => fourier 1 (x p), hf.comp (continuous_pi fun p =>
      (fourier 1).continuous.comp (continuous_apply p))⟩
  have h := weyl_primes Q hQ F
  have e : ∀ τ : ℝ, F (ang Q τ) = f fun p => (p : ℂ) ^ (-(τ : ℂ) * I) := fun τ => by
    show (f fun p => fourier 1 (ang Q τ p)) = _
    simp_rw [fourier_one_ang hQ]
  simp_rw [e] at h
  exact h

end LeanClassics.WeylPrimes
