/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/PrimeDensity.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.PrimeTransform

/-!
# Density of prime sums with coefficients in the unit disc

Let `R = [σ₁, σ₂] × [−T, T]` with `σ₂ < 1`, and suppose `|θ(x) − x| ≤ C x^β` for `x ≥ M` with `β < σ₁`
(`M ≥ 3`). Then every function `h` holomorphic on an open set containing a closed rectangle around `R` is a
uniform limit on `R` of prime sums `∑_{M<p≤N} α_p p^{-s}` with `|α_p| ≤ 1` (`dense_prime_sums`).

Proof (Hahn–Banach). The set `C` of such sums is convex and contains `0`. If `h` is not in its closure,
a real functional `f` on `C(R, ℂ)` separates: `f < u` on `C`, `f(h) > u > 0`. Its complexification `L`
has `|L(S_x)| ≤ u` for every partial prime sum `S_x` (rotate `S_x` by a unimodular constant), so the weighted
Cauchy transform of `L` vanishes (`PrimeTransform.transform_vanishes`), so `L` kills every function
holomorphic near the rectangle (`CauchyTransform.annihilate`), in particular `h = M^{-s}·(M^s h)`:
`f(h) = Re L(h) = 0`, a contradiction.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory Metric
open scoped Interval

noncomputable section

namespace LeanClassics.PrimeDensity

open LeanClassics.CauchyTransform LeanClassics.PrimeTransform

variable {R : Set ℂ} [CompactSpace R]

/-- The disc-coefficient prime sums `∑_{M<k≤N} α_k c(k) ν_k`. -/
def Cset (R : Set ℂ) [CompactSpace R] (M : ℕ) : Set C(R, ℂ) :=
  {x | ∃ N : ℕ, ∃ α : ℕ → ℂ, (∀ k, ‖α k‖ ≤ 1) ∧ x = ∑ k ∈ Finset.Ioc M N, (α k * cv k) • nu R k}

lemma sum_extend {M N N' : ℕ} (hN : N ≤ N') (a : ℕ → C(R, ℂ)) :
    ∑ k ∈ Finset.Ioc M N, a k = ∑ k ∈ Finset.Ioc M N', if k ≤ N then a k else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext k; simp only [Finset.mem_Ioc, Finset.mem_filter]; omega

lemma zero_mem_Cset (M : ℕ) : (0 : C(R, ℂ)) ∈ Cset R M :=
  ⟨M, fun _ => 0, fun _ => by simp, by simp⟩

lemma convex_Cset (M : ℕ) : Convex ℝ (Cset R M) := by
  rintro x ⟨N₁, α, hα, rfl⟩ y ⟨N₂, β, hβ, rfl⟩ a b ha hb hab
  refine ⟨max N₁ N₂, fun k => (a : ℂ) * (if k ≤ N₁ then α k else 0) + (b : ℂ) * (if k ≤ N₂ then β k else 0),
    fun k => ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 : ‖(if k ≤ N₁ then α k else 0)‖ ≤ 1 := by split_ifs <;> simp [hα]
    have h2 : ‖(if k ≤ N₂ then β k else 0)‖ ≤ 1 := by split_ifs <;> simp [hβ]
    nlinarith
  · rw [sum_extend (le_max_left N₁ N₂), sum_extend (le_max_right N₁ N₂) (M := M), Finset.smul_sum,
      Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Complex.coe_smul, ← Complex.coe_smul]
    by_cases h1 : k ≤ N₁ <;> by_cases h2 : k ≤ N₂ <;>
      simp only [h1, h2, if_true, if_false, smul_zero, mul_zero, zero_mul, add_zero, zero_add, zero_smul,
        smul_smul, add_mul, add_smul, mul_assoc]

/-- `ρ`-bound for points of the rectangle. -/
lemma norm_le_of_mem_rect {σ₁ σ₂ T : ℝ} {s : ℂ} (hs : s ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T) :
    ‖s‖ ≤ |σ₁| + |σ₂| + |T| := by
  rw [mem_reProdIm] at hs
  refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
  have h1 : |s.re| ≤ |σ₁| + |σ₂| := by
    rw [abs_le]; constructor <;> linarith [hs.1.1, hs.1.2, neg_abs_le σ₁, le_abs_self σ₂, abs_nonneg σ₁,
      abs_nonneg σ₂]
  have h2 : |s.im| ≤ |T| := by
    rw [abs_le]; constructor <;> linarith [hs.2.1, hs.2.2, neg_abs_le T, le_abs_self T]
  linarith

/-- Under PNT with error `x^β`, every function holomorphic near a rectangle around `R` lies in the closure of
the disc-coefficient prime sums. `R` is any compact set to the left of `Re s = 1`, to the right of `β`,
whose complement in the half-plane `Re u < 1` is preconnected. -/
theorem mem_closure_Cset {M : ℕ} (hM : 3 ≤ M) {σ₁ β C ρ : ℝ} (hβ : β < σ₁) (hσ : σ₁ < 1)
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hθ : ∀ x : ℝ, (M : ℝ) ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ β)
    (hR : ∀ s ∈ R, σ₁ ≤ s.re ∧ s.re < 1 ∧ ‖s‖ ≤ ρ) (hconn : IsPreconnected ({u : ℂ | u.re < 1} \ R))
    {z w : ℂ} (hRin : ∀ s ∈ R, z.re < s.re ∧ s.re < w.re ∧ z.im < s.im ∧ s.im < w.im)
    {U : Set ℂ} (hU : IsOpen U) (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) :
    ∃ hhR : ContinuousOn h R, toC h hhR ∈ closure (Cset R M) := by
  have hRU : R ⊆ U := fun s hs => hrect (by
    obtain ⟨a, b, c, d⟩ := hRin s hs
    exact ⟨Set.mem_uIcc.2 (Or.inl ⟨a.le, b.le⟩), Set.mem_uIcc.2 (Or.inl ⟨c.le, d.le⟩)⟩)
  have hhR : ContinuousOn h R := hh.continuousOn.mono hRU
  refine ⟨hhR, ?_⟩
  by_contra hnot
  obtain ⟨L, u, hLC, hLh⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) (convex_Cset (R := R) M).closure isClosed_closure hnot
  have hu : 0 < u := by
    have := hLC 0 (subset_closure (zero_mem_Cset M)); simpa using this
  -- partial prime sums have `‖L S_x‖ ≤ u`
  have hA : ∀ x : ℝ, (M : ℝ) ≤ x → ‖L (Ssum R M x)‖ ≤ u := by
    intro x _
    set y := L (Ssum R M x)
    rcases eq_or_ne y 0 with hy | hy
    · rw [hy, norm_zero]; exact hu.le
    have hny : (‖y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hy
    set a : ℂ := (starRingEnd ℂ) y / ‖y‖
    have ha : ‖a‖ = 1 := by
      simp only [a, norm_div, Complex.norm_conj, norm_real, norm_norm]; exact div_self (norm_ne_zero_iff.mpr hy)
    have hmem : a • Ssum R M x ∈ Cset R M := by
      refine ⟨⌊x⌋₊, fun _ => a, fun _ => ha.le, ?_⟩
      simp only [Ssum, Finset.smul_sum, smul_smul]
    have h1 := hLC _ (subset_closure hmem)
    rw [map_smul, smul_eq_mul] at h1
    have h2 : a * y = (‖y‖ : ℂ) := by
      simp only [a]; rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hny]; ring
    rw [h2] at h1
    exact (by simpa using h1 : ‖y‖ < u).le
  have hvan := transform_vanishes hM hβ hσ hC hρ0 hθ hR hconn L hA
  set Lw : C(R, ℂ) →L[ℂ] ℂ := L.comp (ContinuousLinearMap.mul ℂ C(R, ℂ) (mulM R M))
  have hLw : ∀ v, v ∉ R → Lw (kern R v) = 0 := fun v hv => by
    simpa [Lw, ContinuousLinearMap.mul_apply'] using hvan v hv
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  set g : ℂ → ℂ := fun s => (M : ℂ) ^ s * h s
  have hg : DifferentiableOn ℂ g U := fun s hs =>
    ((differentiableAt_id.const_cpow (Or.inl hM0)).differentiableWithinAt).mul (hh s hs)
  have hz := annihilate Lw hLw hRin hU hrect hg (hg.continuousOn.mono hRU)
  have heq : mulM R M * toC g (hg.continuousOn.mono hRU) = toC h hhR := by
    ext s
    simp only [ContinuousMap.mul_apply, toC_apply, mulM_apply (show 1 ≤ M by omega), g, cpow_neg]
    rw [inv_mul_cancel_left₀ (cpow_ne_zero_iff.mpr (Or.inl hM0))]
  have : L (toC h hhR) = 0 := by
    rw [← heq]; simpa [Lw, ContinuousLinearMap.mul_apply'] using hz
  rw [this] at hLh
  simp at hLh
  linarith

/-- Pointwise form on a rectangle: if `|θ(x) − x| ≤ C x^β` for `x ≥ M ≥ 3` and `β < σ₁ ≤ σ₂ < 1`, every `h`
holomorphic on an open set containing a closed rectangle around `[σ₁, σ₂] × [−T, T]` is uniformly approximated
there by `∑_{M<p≤N} α_p p^{-s}` with `|α_p| ≤ 1`. -/
theorem dense_prime_sums {M : ℕ} (hM : 3 ≤ M) {σ₁ σ₂ T β C : ℝ} (hβ : β < σ₁) (h12 : σ₁ ≤ σ₂)
    (hσ₂ : σ₂ < 1) (hC : 0 ≤ C) (hθ : ∀ x : ℝ, (M : ℝ) ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ β)
    {z w : ℂ} (hzw : z.re < σ₁ ∧ σ₂ < w.re ∧ z.im < -T ∧ T < w.im)
    {U : Set ℂ} (hU : IsOpen U) (hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∃ α : ℕ → ℂ, (∀ k, ‖α k‖ ≤ 1) ∧ ∀ s ∈ Icc σ₁ σ₂ ×ℂ Icc (-T) T,
      ‖∑ k ∈ (Finset.Ioc M N).filter Nat.Prime, α k * (k : ℂ) ^ (-s) - h s‖ < ε := by
  set R := Icc σ₁ σ₂ ×ℂ Icc (-T) T
  have : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_Icc.reProdIm isCompact_Icc)
  have hR : ∀ s ∈ R, σ₁ ≤ s.re ∧ s.re < 1 ∧ ‖s‖ ≤ |σ₁| + |σ₂| + |T| := fun s hs => by
    have hs' := hs; rw [mem_reProdIm] at hs'
    exact ⟨hs'.1.1, hs'.1.2.trans_lt hσ₂, norm_le_of_mem_rect hs⟩
  have hRin : ∀ s ∈ R, z.re < s.re ∧ s.re < w.re ∧ z.im < s.im ∧ s.im < w.im := fun s hs => by
    rw [mem_reProdIm] at hs
    exact ⟨hzw.1.trans_le hs.1.1, hs.1.2.trans_lt hzw.2.1, hzw.2.2.1.trans_le hs.2.1, hs.2.2.trans_lt hzw.2.2.2⟩
  obtain ⟨hhR, hcl⟩ := mem_closure_Cset (R := R) hM hβ (h12.trans_lt hσ₂) hC (by positivity) hθ hR
    (isPreconnected_halfPlane_diff_rect h12 hσ₂) hRin hU hrect hh
  obtain ⟨x, ⟨N, α, hα, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hcl ε hε
  refine ⟨N, α, hα, fun s hs => ?_⟩
  have hle := ContinuousMap.norm_coe_le_norm
    ((∑ k ∈ Finset.Ioc M N, (α k * cv k) • nu R k) - toC h hhR) ⟨s, hs⟩
  rw [← dist_eq_norm, dist_comm] at hle
  refine lt_of_le_of_lt (le_of_eq ?_) (hle.trans_lt hd)
  congr 1
  rw [ContinuousMap.sub_apply, toC_apply, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk3 : (3 : ℝ) ≤ k := by
    have := (Finset.mem_Ioc.mp hk).1; exact_mod_cast (show 3 ≤ k by omega)
  rw [ContinuousMap.smul_apply, nu_apply, smul_eq_mul, max_eq_left (by linarith), fs, cv]
  have hlog : (Real.log k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (lt_of_lt_of_le one_pos (one_le_log hk3)).ne'
  split_ifs
  · simp only [ofReal_natCast]; field_simp
  · simp

end LeanClassics.PrimeDensity
