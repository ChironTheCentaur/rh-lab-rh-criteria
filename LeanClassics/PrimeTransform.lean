/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/PrimeTransform.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.CauchyTransform
import LeanClassics.PrimeLaplace

/-!
# PNT with a power-saving error kills the Cauchy transform of a functional with bounded prime sums

Setting: `R ⊆ {σ₁ ≤ Re s < 1, |s| ≤ ρ}` compact, `M ≥ 3` a natural number, and the Chebyshev bound
`|θ(x) − x| ≤ C x^β` for `x ≥ M` with `β < σ₁` (under `Θ ≤ b` this holds for every `β > b`).
`L ∈ C(R, ℂ)*` has bounded prime sums: `|L(∑_{M<p≤x} p^{-s})| ≤ A` for all `x ≥ M`.

* `abel_bound`: `|∑_{M<p≤x} p^{-s} − ∫_M^x t^{-s}/log t dt| ≤ B` uniformly in `x ≥ M`, `s ∈ R`
  (Abel summation against `θ`, and integration by parts against `t`).
* `transform_vanishes`: then `L(M^{-s}(u − s)^{-1}) = 0` for every `u ∉ R`, provided
  `{Re u < 1} ∖ R` is preconnected. For `Re u < σ₁`, `L(M^{u−s}/(s−u)) = Ψ(u)` (`PrimeLaplace`), so the
  weighted Cauchy transform extends to an entire function tending to `0` at infinity (`CauchyTransform`).
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory Asymptotics Metric
open scoped Interval

noncomputable section

namespace LeanClassics.PrimeTransform

open LeanClassics.CauchyTransform LeanClassics.PrimeLaplace

/-- `f_s(t) = t^{-s}/log t`. -/
def fs (s : ℂ) (t : ℝ) : ℂ := (t : ℂ) ^ (-s) / (Real.log t : ℂ)

/-- Its derivative `−s t^{-s-1}/log t − t^{-s}/(t log² t)`. -/
def fd (s : ℂ) (t : ℝ) : ℂ :=
  -s * (t : ℂ) ^ (-s - 1) / (Real.log t : ℂ) - (t : ℂ) ^ (-s) * ((t⁻¹ : ℝ) : ℂ) / (Real.log t : ℂ) ^ 2

lemma hasDerivAt_fs (s : ℂ) {t : ℝ} (ht : 1 < t) : HasDerivAt (fs s) (fd s t) t := by
  have ht0 : 0 < t := by linarith
  have hl : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos ht).ne'
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := by
    have := ((hasDerivAt_id (t : ℂ)).cpow_const (c := -s) (by simp [ht0])).comp_ofReal
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
    (Real.hasDerivAt_log ht0.ne').ofReal_comp
  refine (h1.div h2 hl).congr_deriv ?_
  rw [fd]
  field_simp

lemma continuousOn_fd (s : ℂ) : ContinuousOn (fd s) (Ioi 1) := by
  intro t ht
  have ht0 : 0 < t := by linarith [mem_Ioi.mp ht]
  have hl : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos ht).ne'
  refine ContinuousAt.continuousWithinAt ?_
  have c1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s - 1)) t :=
    continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne')
  have c2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-s)) t :=
    continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne')
  have c3 : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) t :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0.ne')
  have c4 : ContinuousAt (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) t :=
    continuous_ofReal.continuousAt.comp (continuousAt_inv₀ ht0.ne')
  exact ((continuousAt_const.mul c1).div c3 hl).sub ((c2.mul c4).div (c3.pow 2) (pow_ne_zero 2 hl))

/-- `c(k) = log k` on primes, `0` elsewhere; `∑_{k ≤ x} c(k) = θ(x)`. -/
def cv (k : ℕ) : ℂ := if k.Prime then (Real.log k : ℂ) else 0

lemma sum_cv (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cv k = (Chebyshev.theta t : ℂ) := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by unfold cv; split_ifs <;> simp

lemma norm_cpow_le {t : ℝ} (ht : 1 ≤ t) {s : ℂ} {σ₁ : ℝ} (hs : σ₁ ≤ s.re) (a : ℝ) :
    ‖(t : ℂ) ^ (-s - a)‖ ≤ t ^ (-σ₁ - a) := by
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le ht (by simp; linarith)

lemma norm_cpow_neg_le {t : ℝ} (ht : 1 ≤ t) {s : ℂ} {σ₁ : ℝ} (hs : σ₁ ≤ s.re) :
    ‖(t : ℂ) ^ (-s)‖ ≤ t ^ (-σ₁) := by
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le ht (by simp; linarith)

lemma one_le_log {t : ℝ} (ht : 3 ≤ t) : 1 ≤ Real.log t := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma norm_fs_le {t : ℝ} (ht : 3 ≤ t) {s : ℂ} {σ₁ : ℝ} (hs : σ₁ ≤ s.re) : ‖fs s t‖ ≤ t ^ (-σ₁) := by
  have hl := one_le_log ht
  rw [fs, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  exact (div_le_self (norm_nonneg _) hl).trans (norm_cpow_neg_le (by linarith) hs)

lemma norm_fd_le {t : ℝ} (ht : 3 ≤ t) {s : ℂ} {σ₁ ρ : ℝ} (hs : σ₁ ≤ s.re) (hsρ : ‖s‖ ≤ ρ) :
    ‖fd s t‖ ≤ (ρ + 1) * t ^ (-σ₁ - 1) := by
  have hl := one_le_log ht
  have ht0 : 0 < t := by linarith
  have hl0 : (0 : ℝ) < Real.log t := by linarith
  have e1 : ‖(t : ℂ) ^ (-s - 1)‖ ≤ t ^ (-σ₁ - 1) := by
    rw [norm_cpow_eq_rpow_re_of_pos ht0]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith)
  have e2 : ‖(t : ℂ) ^ (-s)‖ * t⁻¹ ≤ t ^ (-σ₁ - 1) := by
    rw [Real.rpow_sub ht0, Real.rpow_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (norm_cpow_neg_le (by linarith) hs) (by positivity)
  unfold fd
  refine (norm_sub_le _ _).trans ?_
  rw [norm_div, norm_div, norm_mul, norm_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs,
    abs_of_pos hl0, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hsρ
  have a1 : ‖s‖ * ‖(t : ℂ) ^ (-s - 1)‖ / Real.log t ≤ ρ * t ^ (-σ₁ - 1) :=
    (div_le_self (by positivity) hl).trans (mul_le_mul hsρ e1 (norm_nonneg _) hρ)
  have a2 : ‖(t : ℂ) ^ (-s)‖ * t⁻¹ / Real.log t ^ 2 ≤ t ^ (-σ₁ - 1) :=
    (div_le_self (by positivity) (one_le_pow₀ hl)).trans e2
  linarith

/-- Abel summation against `θ` and integration by parts against `t`. -/
lemma abel_identity (s : ℂ) {M : ℕ} (hM : 3 ≤ M) {x : ℝ} (hx : (M : ℝ) ≤ x) :
    (∑ k ∈ Finset.Ioc M ⌊x⌋₊, fs s k * cv k) - (∫ t in (M : ℝ)..x, fs s t) =
      fs s x * ((Chebyshev.theta x : ℂ) - x) - fs s M * ((Chebyshev.theta M : ℂ) - M) -
        ∫ t in (M : ℝ)..x, fd s t * ((Chebyshev.theta t : ℂ) - t) := by
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hgt : ∀ t ∈ Icc (M : ℝ) x, 1 < t := fun t ht => by linarith [ht.1]
  have hfdc : ContinuousOn (fd s) (Icc (M : ℝ) x) := (continuousOn_fd s).mono fun t ht => hgt t ht
  have hderiv : ∀ t ∈ Icc (M : ℝ) x, deriv (fs s) t = fd s t := fun t ht =>
    (hasDerivAt_fs s (hgt t ht)).deriv
  have hdi : IntegrableOn (deriv (fs s)) (Icc (M : ℝ) x) :=
    (hfdc.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have abel := sum_mul_eq_sub_sub_integral_mul cv (f := fs s) (Nat.cast_nonneg M) hx
    (fun t ht => (hasDerivAt_fs s (hgt t ht)).differentiableAt) hdi
  rw [Nat.floor_natCast] at abel
  have hsM : ∑ k ∈ Finset.Icc 0 M, cv k = (Chebyshev.theta M : ℂ) := by
    have := sum_cv (M : ℝ); rwa [Nat.floor_natCast] at this
  have hI : ∫ t in Ioc (M : ℝ) x, deriv (fs s) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, cv k =
      ∫ t in (M : ℝ)..x, fd s t * (Chebyshev.theta t : ℂ) := by
    rw [integral_of_le hx]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
      rw [hderiv t (Ioc_subset_Icc_self ht), sum_cv]
  rw [abel, sum_cv, hsM, hI]
  have hθi : IntervalIntegrable (fun t => fd s t * (Chebyshev.theta t : ℂ)) volume (M : ℝ) x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have := integrableOn_mul_sum_Icc cv (m := 0) (Nat.cast_nonneg M) (hfdc.integrableOn_Icc)
    refine this.congr_fun (fun t _ => by simp only [sum_cv]) measurableSet_Icc
  have hidi : IntervalIntegrable (fun t : ℝ => fd s t * (t : ℂ)) volume (M : ℝ) x :=
    (hfdc.mul (continuous_ofReal.continuousOn)).intervalIntegrable_of_Icc hx
  have ibp := integral_mul_deriv_eq_deriv_mul (u := fs s) (u' := fd s) (v := fun t : ℝ => (t : ℂ))
    (v' := fun _ => 1) (a := (M : ℝ)) (b := x)
    (fun t ht => hasDerivAt_fs s (hgt t (by rwa [uIcc_of_le hx] at ht)))
    (fun t _ => by simpa using (hasDerivAt_id t).ofReal_comp)
    (hfdc.intervalIntegrable_of_Icc hx) intervalIntegrable_const
  simp only [mul_one] at ibp
  rw [ibp, mul_sub, mul_sub]
  have hsub := integral_sub hθi hidi
  simp only [← mul_sub] at hsub
  rw [hsub]
  push_cast
  ring

/-- **PNT-b in the strip:** `|∑_{M<p≤x} p^{-s} − ∫_M^x t^{-s}/log t dt| ≤ 2C + (ρ+1)C/(σ₁−β)`. -/
lemma abel_bound {M : ℕ} (hM : 3 ≤ M) {σ₁ β C ρ : ℝ} (hβ : β < σ₁) (hC : 0 ≤ C)
    (hθ : ∀ x : ℝ, (M : ℝ) ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ β) {s : ℂ} (hs : σ₁ ≤ s.re)
    (hsρ : ‖s‖ ≤ ρ) {x : ℝ} (hx : (M : ℝ) ≤ x) :
    ‖(∑ k ∈ Finset.Ioc M ⌊x⌋₊, fs s k * cv k) - (∫ t in (M : ℝ)..x, fs s t)‖ ≤
      2 * C + (ρ + 1) * C / (σ₁ - β) := by
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans hsρ
  rw [abel_identity s hM hx]
  -- boundary terms
  have hb : ∀ y : ℝ, (M : ℝ) ≤ y → ‖fs s y * ((Chebyshev.theta y : ℂ) - y)‖ ≤ C := by
    intro y hy
    have hy1 : 1 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    rw [norm_mul, show ((Chebyshev.theta y : ℂ) - y) = ((Chebyshev.theta y - y : ℝ) : ℂ) by push_cast; rfl,
      norm_real, Real.norm_eq_abs]
    calc ‖fs s y‖ * |Chebyshev.theta y - y| ≤ y ^ (-σ₁) * (C * y ^ β) :=
          mul_le_mul (norm_fs_le (by linarith) hs) (hθ y hy) (abs_nonneg _) (by positivity)
      _ = C * y ^ (β - σ₁) := by
          rw [Real.rpow_sub hy0, Real.rpow_neg hy0.le]; field_simp
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hy1 (by linarith)) hC
      _ = C := mul_one C
  -- the integral
  have hint : ‖∫ t in (M : ℝ)..x, fd s t * ((Chebyshev.theta t : ℂ) - t)‖ ≤ (ρ + 1) * C / (σ₁ - β) := by
    have hg : IntervalIntegrable (fun t : ℝ => (ρ + 1) * C * t ^ (β - σ₁ - 1)) volume (M : ℝ) x :=
      (continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (by
        rw [uIcc_of_le hx] at ht; simp only [id]; linarith [ht.1])) |>.intervalIntegrable)
    refine (norm_integral_le_of_norm_le hx (Eventually.of_forall fun t ht => ?_) hg).trans ?_
    · have ht3 : 3 ≤ t := by linarith [ht.1]
      have ht0 : 0 < t := by linarith
      rw [norm_mul, show ((Chebyshev.theta t : ℂ) - t) = ((Chebyshev.theta t - t : ℝ) : ℂ) by
        push_cast; rfl, norm_real, Real.norm_eq_abs]
      calc ‖fd s t‖ * |Chebyshev.theta t - t| ≤ (ρ + 1) * t ^ (-σ₁ - 1) * (C * t ^ β) :=
            mul_le_mul (norm_fd_le ht3 hs hsρ) (hθ t ht.1.le) (abs_nonneg _) (by positivity)
        _ = (ρ + 1) * C * t ^ (β - σ₁ - 1) := by
            rw [show β - σ₁ - 1 = (-σ₁ - 1) + β by ring, Real.rpow_add ht0]; ring
    · have hne : β - σ₁ - 1 ≠ -1 := by linarith
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hne, fun h => by
        rw [uIcc_of_le hx] at h; linarith [h.1]⟩)]
      have hM0 : (0 : ℝ) < M := by linarith
      have e : β - σ₁ - 1 + 1 = β - σ₁ := by ring
      rw [e]
      have h1 : x ^ (β - σ₁) ≥ 0 := Real.rpow_nonneg (by linarith) _
      have h2 : (M : ℝ) ^ (β - σ₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
      have hd : β - σ₁ < 0 := by linarith
      rw [div_eq_mul_inv, show (ρ + 1) * C / (σ₁ - β) = (ρ + 1) * C * (σ₁ - β)⁻¹ by ring]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show (β - σ₁)⁻¹ = -(σ₁ - β)⁻¹ by rw [← inv_neg]; ring_nf]
      have hi : 0 < (σ₁ - β)⁻¹ := inv_pos.mpr (by linarith)
      nlinarith
  have h3 := norm_sub_le (fs s x * ((Chebyshev.theta x : ℂ) - x) - fs s M * ((Chebyshev.theta M : ℂ) - M))
    (∫ t in (M : ℝ)..x, fd s t * ((Chebyshev.theta t : ℂ) - t))
  have h4 := norm_sub_le (fs s x * ((Chebyshev.theta x : ℂ) - x)) (fs s M * ((Chebyshev.theta M : ℂ) - M))
  have hbM := hb M le_rfl
  push_cast at hbM
  linarith [hb x hx]

/-! ### The `C(R, ℂ)`-valued objects -/

section Xvalued

variable {R : Set ℂ} [CompactSpace R]

lemma max2_pos (t : ℝ) : 0 < max t 2 := lt_max_of_lt_right two_pos

lemma continuous_fs_max : Continuous fun p : ℝ × ℂ => fs p.2 (max p.1 2) := by
  unfold fs
  have hb : Continuous fun p : ℝ × ℂ => ((max p.1 2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_fst.max continuous_const)
  have hlog : Continuous fun p : ℝ × ℂ => (Real.log (max p.1 2) : ℂ) :=
    continuous_ofReal.comp (Real.continuousOn_log.comp_continuous (continuous_fst.max continuous_const)
      fun p => by simp only [mem_compl_iff, mem_singleton_iff]; exact (max2_pos _).ne')
  refine (hb.cpow continuous_snd.neg fun p => ?_).div hlog fun p => ?_
  · exact ofReal_mem_slitPlane.mpr (max2_pos _)
  · exact_mod_cast (Real.log_pos (lt_max_of_lt_right one_lt_two)).ne'

/-- `ν_t(s) = t^{-s}/log t` (with `t` replaced by `max t 2`, so that `ν` is defined and continuous on `ℝ`). -/
def nu (R : Set ℂ) [CompactSpace R] (t : ℝ) : C(R, ℂ) :=
  toC (fun s => fs s (max t 2)) ((continuous_fs_max.comp (Continuous.prodMk_right t)).continuousOn)

lemma nu_apply (t : ℝ) (s : R) : nu R t s = fs s (max t 2) := rfl

lemma continuous_nu : Continuous (nu R) :=
  ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fs_max.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

/-- The prime sum `S_x = ∑_{M<p≤x} p^{-s}`, written as `∑_{M<k≤x} c(k) ν_k`. -/
def Ssum (R : Set ℂ) [CompactSpace R] (M : ℕ) (x : ℝ) : C(R, ℂ) :=
  ∑ k ∈ Finset.Ioc M ⌊x⌋₊, cv k • nu R k

/-- `V_x = ∫_M^x ν_t dt`. -/
def Vint (R : Set ℂ) [CompactSpace R] (M : ℕ) (x : ℝ) : C(R, ℂ) := ∫ t in (M : ℝ)..x, nu R t

lemma norm_S_sub_V {M : ℕ} (hM : 3 ≤ M) {σ₁ β C ρ : ℝ} (hβ : β < σ₁) (hC : 0 ≤ C)
    (hθ : ∀ x : ℝ, (M : ℝ) ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ β)
    (hρ0 : 0 ≤ ρ) (hR : ∀ s ∈ R, σ₁ ≤ s.re ∧ ‖s‖ ≤ ρ) {x : ℝ} (hx : (M : ℝ) ≤ x) :
    ‖Ssum R M x - Vint R M x‖ ≤ 2 * C + (ρ + 1) * C / (σ₁ - β) := by
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hB : 0 ≤ 2 * C + (ρ + 1) * C / (σ₁ - β) := by
    have : 0 < σ₁ - β := by linarith
    positivity
  rcases R.eq_empty_or_nonempty with hRe | ⟨s₀, hs₀⟩
  · subst hRe
    have : Ssum (∅ : Set ℂ) M x - Vint ∅ M x = 0 := by ext s; exact absurd s.2 (notMem_empty _)
    rw [this, norm_zero]
    have : 0 < σ₁ - β := by linarith
    positivity
  refine (ContinuousMap.norm_le _ hB).mpr fun s => ?_
  have hS : Ssum R M x s = ∑ k ∈ Finset.Ioc M ⌊x⌋₊, fs s k * cv k := by
    unfold Ssum
    rw [show (∑ k ∈ Finset.Ioc M ⌊x⌋₊, cv k • nu R k) s =
      ContinuousMap.evalCLM ℂ s (∑ k ∈ Finset.Ioc M ⌊x⌋₊, cv k • nu R k) from rfl, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : (2 : ℝ) ≤ k := by
      have h1 := (Finset.mem_Ioc.mp hk).1
      have h2 : (M : ℝ) < k := by exact_mod_cast h1
      linarith
    simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, nu_apply, smul_eq_mul,
      max_eq_left hk2]
    ring
  have hV : Vint R M x s = ∫ t in (M : ℝ)..x, fs s t := by
    unfold Vint
    rw [eval_integral (continuous_nu.intervalIntegrable _ _)]
    refine integral_congr fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    simp only [nu_apply, max_eq_left (show (2 : ℝ) ≤ t by linarith [ht.1])]
  rw [ContinuousMap.sub_apply, hS, hV]
  exact abel_bound hM hβ hC hθ (hR s s.2).1 (hR s s.2).2 hx

lemma max1_pos (t : ℝ) : 0 < max t 1 := lt_max_of_lt_right one_pos

lemma continuousOn_kW (N : ℝ) {u : ℂ} (hu : u ∉ R) :
    ContinuousOn (fun s : ℂ => ((max N 1 : ℝ) : ℂ) ^ (u - s) / (s - u)) R :=
  ((continuous_const.cpow (continuous_const.sub continuous_id)
    fun _ => ofReal_mem_slitPlane.mpr (max1_pos N)).continuousOn).div
    (continuous_id.sub continuous_const).continuousOn fun s hs h => hu ((sub_eq_zero.mp h) ▸ hs)

open scoped Classical in
/-- `k^N_u(s) = N^{u−s}/(s − u)` (with `N` replaced by `max N 1`). -/
def kW (R : Set ℂ) [CompactSpace R] (N : ℝ) (u : ℂ) : C(R, ℂ) :=
  if hu : u ∈ R then 0 else toC _ (continuousOn_kW N hu)

lemma kW_apply (N : ℝ) {u : ℂ} (hu : u ∉ R) (s : R) :
    kW R N u s = ((max N 1 : ℝ) : ℂ) ^ (u - s) / (s - u) := by
  simp [kW, hu]

/-- The weight `s ↦ M^{-s}`. -/
def mulM (R : Set ℂ) [CompactSpace R] (M : ℕ) : C(R, ℂ) :=
  toC (fun s : ℂ => ((max (M : ℝ) 1 : ℝ) : ℂ) ^ (-s))
    ((continuous_const.cpow continuous_neg fun _ => ofReal_mem_slitPlane.mpr (max1_pos _)).continuousOn)

lemma mulM_apply {M : ℕ} (hM : 1 ≤ M) (s : R) : mulM R M s = (M : ℂ) ^ (-(s : ℂ)) := by
  simp [mulM, max_eq_left (show (1 : ℝ) ≤ M by exact_mod_cast hM)]

/-- `k^M_u − k^N_u = ∫_M^N t^{u−1} log t · ν_t dt`, after applying `L`. -/
lemma key_identity (L : C(R, ℂ) →L[ℂ] ℂ) {M : ℕ} (hM : 3 ≤ M) {u : ℂ}
    (hu : ∀ s ∈ R, u.re < s.re) {N : ℝ} (hN : (M : ℝ) ≤ N) :
    L (kW R M u) - L (kW R N u) =
      ∫ t in (M : ℝ)..N, (t : ℂ) ^ (u - 1) * (Real.log t : ℂ) * L (nu R t) := by
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have huR : u ∉ R := fun h => lt_irrefl _ (hu u h)
  have hpos : ∀ t ∈ [[(M : ℝ), N]], 0 < t := fun t ht => by
    rw [uIcc_of_le hN] at ht; linarith [ht.1]
  have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (u - 1) * (Real.log t : ℂ)) [[(M : ℝ), N]] := by
    intro t ht
    have ht0 := hpos t ht
    exact ((continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne')).mul
      (continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0.ne'))).continuousWithinAt
  have hint : IntervalIntegrable (fun t : ℝ => ((t : ℂ) ^ (u - 1) * (Real.log t : ℂ)) • nu R t)
      volume (M : ℝ) N := (hc.smul continuous_nu.continuousOn).intervalIntegrable
  have X : kW R M u - kW R N u = ∫ t in (M : ℝ)..N, ((t : ℂ) ^ (u - 1) * (Real.log t : ℂ)) • nu R t := by
    ext s
    have hsu : u - (s : ℂ) ≠ 0 := fun h => huR ((sub_eq_zero.mp h) ▸ s.2)
    rw [ContinuousMap.sub_apply, kW_apply _ huR, kW_apply _ huR, eval_integral hint,
      integral_congr (g := fun t : ℝ => (t : ℂ) ^ (u - s - 1)) (fun t ht => by
        have ht0 := hpos t ht
        have ht2 : (2 : ℝ) ≤ t := by rw [uIcc_of_le hN] at ht; linarith [ht.1]
        have hl : (Real.log t : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos (by linarith)).ne'
        have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
        simp only [ContinuousMap.smul_apply, nu_apply, max_eq_left ht2, fs, smul_eq_mul]
        rw [show u - (s : ℂ) - 1 = (u - 1) + -(s : ℂ) by ring, cpow_add _ _ ht0']
        field_simp),
      integral_cpow (Or.inr ⟨fun h => hsu (by linear_combination h), fun h => by
        have := hpos 0 h; linarith⟩)]
    rw [max_eq_left (show (1 : ℝ) ≤ M by linarith), max_eq_left (show (1 : ℝ) ≤ N by linarith),
      show u - (s : ℂ) - 1 + 1 = u - s by ring]
    have hsu' : (s : ℂ) - u ≠ 0 := fun h => hsu (by linear_combination -h)
    field_simp
    push_cast
    ring
  rw [← map_sub, X, ← L.intervalIntegral_comp_comm hint]
  simp only [map_smul, smul_eq_mul]

lemma norm_kW_le {σ₁ : ℝ} (hR : ∀ s ∈ R, σ₁ ≤ s.re) {u : ℂ} (hu : u.re < σ₁) {N : ℝ} (hN : 1 ≤ N) :
    ‖kW R N u‖ ≤ N ^ (u.re - σ₁) / (σ₁ - u.re) := by
  have huR : u ∉ R := fun h => by linarith [hR u h]
  have hN0 : 0 < N := by linarith
  refine (ContinuousMap.norm_le _ (div_nonneg (Real.rpow_nonneg hN0.le _) (by linarith))).mpr fun s => ?_
  have hs := hR s s.2
  rw [kW_apply _ huR, max_eq_left hN, norm_div, norm_cpow_eq_rpow_re_of_pos hN0]
  have h1 : N ^ (u - (s : ℂ)).re ≤ N ^ (u.re - σ₁) :=
    Real.rpow_le_rpow_of_exponent_le hN (by simp; linarith)
  have h2 : σ₁ - u.re ≤ ‖(s : ℂ) - u‖ := by
    have := Complex.re_le_norm ((s : ℂ) - u); simp at this; linarith
  exact div_le_div₀ (by positivity) h1 (by linarith) h2

lemma norm_kern_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hR : ∀ s ∈ R, ‖s‖ ≤ ρ) {u : ℂ} (hu : 2 * ρ + 1 ≤ ‖u‖) :
    ‖kern R u‖ ≤ 2 / ‖u‖ := by
  have hu0 : 0 < ‖u‖ := by linarith
  have huR : u ∉ R := fun h => by linarith [hR u h]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun s => ?_
  rw [kern_apply huR, norm_inv]
  have h1 : ‖u‖ / 2 ≤ ‖u - (s : ℂ)‖ := by
    have := norm_sub_norm_le u (s : ℂ); linarith [hR s s.2]
  calc ‖u - (s : ℂ)‖⁻¹ ≤ (‖u‖ / 2)⁻¹ := inv_anti₀ (by positivity) h1
    _ = 2 / ‖u‖ := by field_simp

/-- **The weighted Cauchy transform of a functional with bounded prime sums vanishes.** -/
theorem transform_vanishes {M : ℕ} (hM : 3 ≤ M) {σ₁ β C ρ A : ℝ} (hβ : β < σ₁) (hσ : σ₁ < 1)
    (hC : 0 ≤ C) (hρ0 : 0 ≤ ρ) (hθ : ∀ x : ℝ, (M : ℝ) ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ β)
    (hR : ∀ s ∈ R, σ₁ ≤ s.re ∧ s.re < 1 ∧ ‖s‖ ≤ ρ) (hconn : IsPreconnected ({u : ℂ | u.re < 1} \ R))
    (L : C(R, ℂ) →L[ℂ] ℂ) (hA : ∀ x : ℝ, (M : ℝ) ≤ x → ‖L (Ssum R M x)‖ ≤ A) :
    ∀ u ∉ R, L (mulM R M * kern R u) = 0 := by
  have hM3 : (3 : ℝ) ≤ M := by exact_mod_cast hM
  have hM1 : 1 ≤ M := by omega
  set lam : ℝ → ℂ := fun t => L (nu R t) with hlam_def
  have hlam : Continuous lam := L.continuous.comp continuous_nu
  set B := 2 * C + (ρ + 1) * C / (σ₁ - β)
  have hg : ∀ t, (M : ℝ) ≤ t → ‖gI M lam t‖ ≤ A + ‖L‖ * B := by
    intro t ht
    have e : gI M lam t = L (Vint R M t) :=
      L.intervalIntegral_comp_comm (continuous_nu.intervalIntegrable _ _)
    rw [e]
    have := norm_S_sub_V hM hβ hC hθ hρ0 (fun s hs => ⟨(hR s hs).1, (hR s hs).2.2⟩) ht
    calc ‖L (Vint R M t)‖ = ‖L (Ssum R M t) - L (Ssum R M t - Vint R M t)‖ := by
          rw [map_sub, sub_sub_cancel]
      _ ≤ ‖L (Ssum R M t)‖ + ‖L (Ssum R M t - Vint R M t)‖ := norm_sub_le _ _
      _ ≤ A + ‖L‖ * B := add_le_add (hA t ht)
          ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left this (norm_nonneg _)))
  set Lw : C(R, ℂ) →L[ℂ] ℂ := L.comp (ContinuousLinearMap.mul ℂ C(R, ℂ) (mulM R M)) with hLw_def
  have hLw : ∀ u, Lw (kern R u) = L (mulM R M * kern R u) := fun u => rfl
  have heq : ∀ u : ℂ, u.re < σ₁ → Lw (kern R u) = -((M : ℂ) ^ (-u)) * Psi (M : ℝ) lam u := by
    intro u hu
    have hus : ∀ s ∈ R, u.re < s.re := fun s hs => lt_of_lt_of_le hu (hR s hs).1
    have huR : u ∉ R := fun h => lt_irrefl _ (hus u h)
    have hlim1 : Tendsto (fun N : ℝ => L (kW R M u) - L (kW R N u)) atTop (𝓝 (Psi M lam u)) := by
      refine (tendsto_integral_Psi hlam (by linarith) hg (by linarith)).congr' ?_
      filter_upwards [eventually_ge_atTop (M : ℝ)] with N hN
      exact (key_identity L hM hus hN).symm
    have hlim2 : Tendsto (fun N : ℝ => L (kW R N u)) atTop (𝓝 0) := by
      have hd : 0 < σ₁ - u.re := by linarith
      have ht := ((tendsto_rpow_neg_atTop hd).const_mul (‖L‖ / (σ₁ - u.re)))
      rw [mul_zero] at ht
      refine squeeze_zero_norm' ?_ ht
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
      refine (L.le_opNorm _).trans ?_
      have := norm_kW_le (R := R) (fun s hs => (hR s hs).1) hu hN
      rw [show N ^ (-(σ₁ - u.re)) = N ^ (u.re - σ₁) by ring_nf]
      calc ‖L‖ * ‖kW R N u‖ ≤ ‖L‖ * (N ^ (u.re - σ₁) / (σ₁ - u.re)) :=
            mul_le_mul_of_nonneg_left this (norm_nonneg _)
        _ = ‖L‖ / (σ₁ - u.re) * N ^ (u.re - σ₁) := by ring
    have hval : L (kW R M u) = Psi M lam u := by
      have := hlim1.add hlim2
      simp only [sub_add_cancel, add_zero] at this
      exact tendsto_nhds_unique tendsto_const_nhds this
    have hrel : mulM R M * kern R u = (-((M : ℂ) ^ (-u))) • kW R M u := by
      ext s
      have hsu : (s : ℂ) - u ≠ 0 := fun h => huR ((sub_eq_zero.mp h) ▸ s.2)
      have hus' : u - (s : ℂ) ≠ 0 := fun h => hsu (by linear_combination -h)
      have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      rw [ContinuousMap.mul_apply, mulM_apply hM1, kern_apply huR, ContinuousMap.smul_apply,
        kW_apply _ huR, max_eq_left (show (1 : ℝ) ≤ M by linarith), smul_eq_mul]
      push_cast
      rw [show (-(s : ℂ)) = -u + (u - s) by ring, cpow_add _ _ hM0]
      field_simp
      ring
    rw [hLw, hrel, map_smul, hval, smul_eq_mul]
  have hΦ0 : Tendsto (fun u => Lw (kern R u)) (cocompact ℂ) (𝓝 0) := by
    have ht := ((tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℂ))).const_mul (‖Lw‖ * 2))
    rw [mul_zero] at ht
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (2 * ρ + 1))] with u hu
    refine (Lw.le_opNorm _).trans ?_
    have := norm_kern_le hρ0 (fun s hs => (hR s hs).2.2) hu
    calc ‖Lw‖ * ‖kern R u‖ ≤ ‖Lw‖ * (2 / ‖u‖) := mul_le_mul_of_nonneg_left this (norm_nonneg _)
      _ = ‖Lw‖ * 2 * (Function.comp Inv.inv norm u) := by simp [div_eq_mul_inv]; ring
  have hΨ : DifferentiableOn ℂ (fun u => -((M : ℂ) ^ (-u)) * Psi (M : ℝ) lam u) {u | u.re < 1} := by
    refine DifferentiableOn.mul ?_ (differentiableOn_Psi hlam (by linarith) hg)
    intro u _
    exact ((differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast (show M ≠ 0 by omega)))).neg
      ).differentiableWithinAt
  have hV : IsOpen {u : ℂ | u.re < 1} := isOpen_lt continuous_re continuous_const
  have hW : IsOpen {u : ℂ | u.re < σ₁} := isOpen_lt continuous_re continuous_const
  have key := eq_zero_of_extends (K := R) isCompact_R (differentiableOn_transform Lw) hΦ0 hV
    (fun s hs => (hR s hs).2.1) hΨ hconn hW ⟨(σ₁ - 1 : ℝ), by simp⟩
    (fun u hu => ⟨lt_trans hu hσ, fun h => by have := (hR u h).1; simp at hu; linarith⟩)
    (fun u hu => heq u hu)
  intro u hu
  rw [← hLw]
  exact key u hu

end Xvalued

end LeanClassics.PrimeTransform
