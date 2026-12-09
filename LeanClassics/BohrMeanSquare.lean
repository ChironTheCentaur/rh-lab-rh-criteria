/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BohrMeanSquare.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.DensityMeanSquare
import LeanClassics.CarlsonMV

/-!
# Mean square of `ζ − D_N` on vertical lines `Re s = σ ∈ (1/2, 1]`

`D_N(s) = ∑_{n<N} (n+1)^{−s}`. `integral_norm_sq_sub_D_le`: for `1/2 < σ₁ ≤ 1`, every `N` and
`η > 0`, eventually in `X`,
`∫_1^X |ζ(σ + it) − D_N(σ + it)|² dt ≤ X (4 τ_N + η)` for all `σ ∈ [σ₁, σ₂]`,
where `τ_N = ∑_{n ≥ N} (n+1)^{−2σ₁} → 0` (`tendsto_tl`). So the mean square of `ζ − D_N` on the line is
at most `4 τ_N`, small for large `N`: this is the mean-square form of H. Bohr's approximation of `ζ` by
its Dirichlet polynomials right of `1/2`, the first step of Bagchi's limit theorem (Bagchi 1981,
Laurinčikas' book; references not checked against the sources here).

Proof. With `M = ⌈X⌉ ≥ N`, `Density.zeta_split` writes
`ζ − D_N = ∑_{N ≤ n < M} (n+1)^{−s} − M^{1−s}/(1−s) − M^{−s}/2 + s·tail_M(s)`. Montgomery–Vaughan
(`Carlson.integral_norm_sq_coeff_le'`) bounds the first mean square by `X τ_N + 52 ∑_{n<M} (n+1)^{1−2σ₁}`,
which is `X τ_N + o(X)` (Cesàro); the other three are `≤ M^{2−2σ₁}`, `X^{1−2σ₁}/4` and
`(π/2)(σ₂² + X^{2−2σ₁})` as in `Density.integral_norm_sq_zeta_le`, all `o(X)`.
-/

open Complex Real Set MeasureTheory Filter Topology

noncomputable section

namespace LeanClassics.BohrMean

open LeanClassics.Density LeanClassics.Carlson

/-- The Dirichlet polynomial `D_N(s) = ∑_{n<N} (n+1)^{−s}`. -/
def D (N : ℕ) (s : ℂ) : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s

/-- `(n+1)^{−2σ}`. -/
def f (σ : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(2 * σ))

/-- The tail `τ_N = ∑_{n ≥ N} (n+1)^{−2σ}`. -/
def tl (σ : ℝ) (N : ℕ) : ℝ := ∑' k : ℕ, f σ (k + N)

lemma summable_f {σ : ℝ} (hσ : 1 / 2 < σ) : Summable (f σ) := by
  have := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 2 * σ))
  have h' := (summable_nat_add_iff 1).mpr this
  refine h'.congr fun n => ?_
  simp only [f]
  push_cast
  rw [Real.rpow_neg (by positivity)]

lemma tendsto_tl {σ : ℝ} (hσ : 1 / 2 < σ) : Tendsto (tl σ) atTop (𝓝 0) :=
  tendsto_sum_nat_add (f σ)

lemma tl_nonneg (σ : ℝ) (N : ℕ) : 0 ≤ tl σ N := tsum_nonneg fun k => by unfold f; positivity

/-- `D_M − D_N = ∑_{n<M} c_n (n+1)^{−s}` with `c_n = [N ≤ n]`, for `N ≤ M`. -/
lemma D_sub_D {N M : ℕ} (hNM : N ≤ M) (s : ℂ) :
    D M s - D N s = ∑ n ∈ Finset.range M, (if N ≤ n then (1 : ℂ) else 0) / ((n : ℂ) + 1) ^ s := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [D, D, Finset.sum_range_add, Finset.sum_range_add, add_sub_cancel_left]
  have h1 : ∑ x ∈ Finset.range N, (if N ≤ x then (1 : ℂ) else 0) / ((x : ℂ) + 1) ^ s = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [if_neg (by simpa using Finset.mem_range.mp hx), zero_div]
  rw [h1, zero_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos (Nat.le_add_right N x)]

/-- The head sum in Montgomery–Vaughan: `∑_{n<M} [N ≤ n] (n+1)^{−2σ} ≤ τ_N(σ₁)`. -/
lemma head_le {σ₁ σ : ℝ} (h₁ : 1 / 2 < σ₁) (hσ : σ₁ ≤ σ) {N M : ℕ} (hNM : N ≤ M) :
    ∑ n ∈ Finset.range M, ‖(if N ≤ n then (1 : ℂ) else 0)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) ≤
      tl σ₁ N := by
  obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range N,
      ‖(if N ≤ x then (1 : ℂ) else 0)‖ ^ 2 * ((x : ℝ) + 1) ^ (-(2 * σ)) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [if_neg (by simpa using Finset.mem_range.mp hx)]; simp
  rw [h1, zero_add]
  have h2 : ∀ x ∈ Finset.range L,
      ‖(if N ≤ N + x then (1 : ℂ) else 0)‖ ^ 2 * (((N + x : ℕ) : ℝ) + 1) ^ (-(2 * σ)) ≤
        f σ₁ (x + N) := fun x _ => by
    rw [if_pos (Nat.le_add_right N x), norm_one, one_pow, one_mul, f, add_comm x N]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg (N + x) : (0:ℝ) ≤ _)])
      (by linarith)
  refine (Finset.sum_le_sum h2).trans ?_
  exact ((summable_nat_add_iff N).mpr (summable_f h₁)).sum_le_tsum _ fun k _ => by
    unfold f; positivity

/-- The Montgomery–Vaughan error: `E(M) = ∑_{n<M} (n+1)^{1−2σ₁}`. -/
def E (σ₁ : ℝ) (M : ℕ) : ℝ := ∑ n ∈ Finset.range M, ((n : ℝ) + 1) ^ (1 - 2 * σ₁)

lemma err_le {σ₁ σ : ℝ} (hσ : σ₁ ≤ σ) (N M : ℕ) :
    26 * ∑ n ∈ Finset.range M, ‖(if N ≤ n then (1 : ℂ) else 0)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) *
      ((n : ℝ) + 2) ≤ 52 * E σ₁ M := by
  rw [E, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hc : ‖(if N ≤ n then (1 : ℂ) else 0)‖ ^ 2 ≤ 1 := by split_ifs <;> simp
  have h1 : ((n : ℝ) + 1) ^ (-(2 * σ)) * ((n : ℝ) + 1) = ((n : ℝ) + 1) ^ (1 - 2 * σ) := by
    rw [show (1 : ℝ) - 2 * σ = -(2 * σ) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]
  have h2 : ((n : ℝ) + 1) ^ (1 - 2 * σ) ≤ ((n : ℝ) + 1) ^ (1 - 2 * σ₁) :=
    Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  have h3 : (n : ℝ) + 2 ≤ 2 * ((n : ℝ) + 1) := by linarith
  have h0 : 0 ≤ ((n : ℝ) + 1) ^ (-(2 * σ)) := by positivity
  calc 26 * (‖(if N ≤ n then (1 : ℂ) else 0)‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) * ((n : ℝ) + 2))
      ≤ 26 * (1 * ((n : ℝ) + 1) ^ (-(2 * σ)) * (2 * ((n : ℝ) + 1))) := by gcongr
    _ = 52 * (((n : ℝ) + 1) ^ (-(2 * σ)) * ((n : ℝ) + 1)) := by ring
    _ ≤ 52 * ((n : ℝ) + 1) ^ (1 - 2 * σ₁) := by rw [h1]; gcongr

/-- `E(M) = o(M)` (Cesàro), in the form: eventually in `X`, `52 E(⌈X⌉) ≤ δ X`. -/
lemma ev_E_le {σ₁ : ℝ} (h₁ : 1 / 2 < σ₁) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, 52 * E σ₁ ⌈X⌉₊ ≤ δ * X := by
  have hu : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (1 - 2 * σ₁)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := 2 * σ₁ - 1) (by linarith)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds |>.mono_right le_rfl :
        Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop)
    refine h.congr fun n => ?_
    simp only [Function.comp, neg_sub]
  have hc := hu.cesaro
  have hev : ∀ᶠ n : ℕ in atTop, (n⁻¹ : ℝ) * E σ₁ n < δ / 104 :=
    hc.eventually (gt_mem_nhds (by positivity))
  have hev' := (tendsto_nat_ceil_atTop (α := ℝ)).eventually (hev.and (eventually_ge_atTop 1))
  filter_upwards [hev', eventually_ge_atTop (1 : ℝ)] with X ⟨hX, hX1⟩ hX1'
  have hM : (1 : ℝ) ≤ ⌈X⌉₊ := by exact_mod_cast hX1
  have hMX : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)
    linarith
  rw [inv_mul_lt_iff₀ (by linarith)] at hX
  nlinarith

/-- For `a < 1`, eventually `X^a ≤ δ X`. -/
lemma ev_rpow_le {a : ℝ} (ha : a < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, X ^ a ≤ δ * X := by
  have h := (tendsto_rpow_neg_atTop (y := 1 - a) (by linarith)).eventually
    (gt_mem_nhds hδ)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with X hX hX0
  have e : X ^ a = X ^ (-(1 - a)) * X := by
    rw [← Real.rpow_add_one hX0.ne']; ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_right hX.le hX0.le

set_option maxHeartbeats 1000000 in
/-- **Mean square of `ζ − D_N` on the lines `Re s = σ ∈ [σ₁, σ₂]`, `1/2 < σ₁ ≤ 1`.** -/
theorem integral_norm_sq_sub_D_le {σ₁ σ₂ : ℝ} (h₁ : 1 / 2 < σ₁) (h₁' : σ₁ ≤ 1) (N₀ : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ σ ∈ Icc σ₁ σ₂,
      ∫ t in (1 : ℝ)..X, ‖riemannZeta ((σ : ℂ) + t * I) - D N₀ ((σ : ℂ) + t * I)‖ ^ 2 ≤
        X * (4 * tl σ₁ N₀ + η) := by
  have hδ : 0 < η / 40 := by positivity
  filter_upwards [ev_E_le h₁ hδ, ev_rpow_le (a := 2 - 2 * σ₁) (by linarith) hδ,
    ev_rpow_le (a := 1 - 2 * σ₁) (by linarith) hδ, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (N₀ : ℝ), eventually_ge_atTop (40 * (π / 2 * σ₂ ^ 2) / η)]
    with X hE hR2 hR1 hX hXN hXc
  intro σ hσ
  have hσ0 : 0 < σ := by linarith [hσ.1]
  have hσh : 1 / 2 ≤ σ := by linarith [hσ.1]
  set M : ℕ := ⌈X⌉₊ with hMdef
  have hXM : X ≤ M := Nat.le_ceil X
  have hMX : (M : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hM1 : (1 : ℝ) ≤ M := le_trans hX hXM
  have hM : 0 < M := by exact_mod_cast (lt_of_lt_of_le one_pos hM1)
  have hMr : (0 : ℝ) < M := by linarith
  have hNM : N₀ ≤ M := by exact_mod_cast hXN.trans hXM
  set c : ℕ → ℂ := fun n => if N₀ ≤ n then (1 : ℂ) else 0 with hc
  set A : ℝ → ℂ := fun t => ∑ n ∈ Finset.range M, c n / ((n : ℂ) + 1) ^ ((σ : ℂ) + t * I) with hA
  -- the pointwise bound on `[1, X]`
  have hpt : ∀ t ∈ Icc (1 : ℝ) X,
      ‖riemannZeta ((σ : ℂ) + t * I) - D N₀ ((σ : ℂ) + t * I)‖ ^ 2 ≤
        4 * ‖A t‖ ^ 2 + 4 * ((M : ℝ) ^ (2 - 2 * σ₁) * (t ^ (-2 : ℝ))) +
          (M : ℝ) ^ (-(2 * σ₁)) + 4 * (σ₂ ^ 2 + X ^ 2) * ‖tailFn M σ t‖ ^ 2 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    set s : ℂ := (σ : ℂ) + t * I with hs
    have hsre : s.re = σ := by simp [hs]
    have hA' : A t = D M s - D N₀ s := by rw [D_sub_D hNM s]
    have hsplit : riemannZeta s - D N₀ s = A t + (-((M : ℂ) ^ (1 - s))) / (1 - s) +
        (-((M : ℂ) ^ (-s))) / 2 + s * tailFn M σ t := by
      rw [hA', hs, zeta_split hσ0 ht0.ne' hM, ← hs]
      simp only [D]
      ring
    rw [hsplit]
    refine (norm_add4_sq_le _ _ _ _).trans ?_
    have hB : ‖(-((M : ℂ) ^ (1 - s))) / (1 - s)‖ ^ 2 ≤ (M : ℝ) ^ (2 - 2 * σ₁) * t ^ (-2 : ℝ) := by
      rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hM]
      have h1s : t ≤ ‖1 - s‖ := by
        have := Complex.abs_im_le_norm (1 - s)
        simp [hs] at this
        rwa [abs_of_pos ht0] at this
      have hre1 : (1 - s).re = 1 - σ := by simp [hs]
      rw [hre1, div_pow, Real.rpow_neg ht0.le, Real.rpow_two]
      have hpow : ((M : ℝ) ^ (1 - σ)) ^ 2 ≤ (M : ℝ) ^ (2 - 2 * σ₁) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMr.le]
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; linarith [hσ.1])
      rw [div_eq_mul_inv]
      gcongr
    have hC : ‖(-((M : ℂ) ^ (-s))) / 2‖ ^ 2 ≤ (M : ℝ) ^ (-(2 * σ₁)) / 4 := by
      rw [norm_div, norm_neg, Complex.norm_natCast_cpow_of_pos hM]
      have hre2 : (-s).re = -σ := by simp [hs]
      rw [hre2, show ‖(2 : ℂ)‖ = 2 by simp, div_pow]
      have : ((M : ℝ) ^ (-σ)) ^ 2 ≤ (M : ℝ) ^ (-(2 * σ₁)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hMr.le]
        exact Real.rpow_le_rpow_of_exponent_le hM1 (by push_cast; linarith [hσ.1])
      linarith
    have hD : ‖s * tailFn M σ t‖ ^ 2 ≤ (σ₂ ^ 2 + X ^ 2) * ‖tailFn M σ t‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      gcongr
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsre]
      simp only [hs, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
      have h1 : σ * σ ≤ σ₂ ^ 2 := by nlinarith [hσ.2]
      have h2 : t * t ≤ X ^ 2 := by nlinarith [ht.2]
      linarith
    linarith
  -- integrability
  have hcA : Continuous fun t : ℝ => ‖A t‖ ^ 2 := by
    have e : A = fun t : ℝ => ∑ n ∈ Finset.range M, c n * ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) *
        cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I) := by
      funext t
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [div_eq_mul_one_div, ZetaMeanSquare.term_eq n σ t]
      ring
    rw [e]
    exact (continuous_finsetSum _ fun n _ => by fun_prop).norm.pow 2
  have hiA : IntervalIntegrable (fun t => 4 * ‖A t‖ ^ 2) volume 1 X :=
    (hcA.const_mul 4).intervalIntegrable _ _
  have hiB : IntervalIntegrable (fun t : ℝ => 4 * ((M : ℝ) ^ (2 - 2 * σ₁) * (t ^ (-2 : ℝ))))
      volume 1 X := by
    refine (ContinuousOn.intervalIntegrable ?_)
    rw [uIcc_of_le hX]
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_const ?_)
    exact fun t ht => (Real.continuousAt_rpow_const _ _ (Or.inl
      (lt_of_lt_of_le one_pos ht.1).ne')).continuousWithinAt
  have hiD : IntervalIntegrable (fun t => 4 * (σ₂ ^ 2 + X ^ 2) * ‖tailFn M σ t‖ ^ 2) volume 1 X :=
    ((integrable_norm_sq_tailFn hσh hMr).const_mul _).intervalIntegrable
  have hiZ : IntervalIntegrable
      (fun t : ℝ => ‖riemannZeta ((σ : ℂ) + t * I) - D N₀ ((σ : ℂ) + t * I)‖ ^ 2) volume 1 X := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hX]
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le one_pos ht.1).ne'
    have h1 : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    have h2 : ContinuousAt riemannZeta ((σ : ℂ) + t * I) :=
      (differentiableAt_riemannZeta (line_ne_one ht0)).continuousAt
    have h3 : Continuous fun t : ℝ => D N₀ ((σ : ℂ) + t * I) := by
      have e : (fun t : ℝ => D N₀ ((σ : ℂ) + t * I)) = fun t : ℝ =>
          ∑ n ∈ Finset.range N₀, ((((n : ℝ) + 1) ^ (-σ) : ℝ) : ℂ) *
            cexp (((-Real.log ((n : ℝ) + 1) : ℝ) : ℂ) * t * I) := by
        funext t
        exact Finset.sum_congr rfl fun n _ => ZetaMeanSquare.term_eq n σ t
      rw [e]; exact continuous_finsetSum _ fun n _ => ZetaMeanSquare.continuous_term _ _
    exact (((ContinuousAt.comp (g := riemannZeta) (f := fun t : ℝ => (σ : ℂ) + t * I) h2
      h1).sub h3.continuousAt).norm.pow 2).continuousWithinAt
  have hmono := intervalIntegral.integral_mono_on hX hiZ
    (((hiA.add hiB).add intervalIntegrable_const).add hiD) hpt
  refine hmono.trans ?_
  rw [intervalIntegral.integral_add ((hiA.add hiB).add intervalIntegrable_const) hiD,
    intervalIntegral.integral_add (hiA.add hiB) intervalIntegrable_const,
    intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  -- the four integrals
  have IA : ∫ t in (1 : ℝ)..X, ‖A t‖ ^ 2 ≤
      (X - 1) * ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) +
        26 * ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) * ((n : ℝ) + 2) :=
    integral_norm_sq_coeff_le' σ M c (a := 1) (b := X)
  have IA1 : ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) ≤ tl σ₁ N₀ :=
    head_le h₁ hσ.1 hNM
  have IA2 : 26 * ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) * ((n : ℝ) + 2) ≤
      52 * E σ₁ M := err_le hσ.1 N₀ M
  have htl := tl_nonneg σ₁ N₀
  have IB : ∫ t in (1 : ℝ)..X, t ^ (-2 : ℝ) ≤ 1 := by
    rw [integral_rpow (Or.inr ⟨by norm_num, by
      rw [uIcc_of_le hX]; exact fun h => by linarith [h.1]⟩)]
    norm_num
    have : 0 < X ^ (-1 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    linarith
  have ID := integral_norm_sq_tail_le hσh hMr hX
  have hIDp : 0 ≤ ∫ t in (1 : ℝ)..X, ‖tailFn M σ t‖ ^ 2 :=
    intervalIntegral.integral_nonneg hX fun t _ => by positivity
  -- the error terms
  have hπ : 0 < π := Real.pi_pos
  have hM2 : (M : ℝ) ^ (2 - 2 * σ₁) ≤ 2 * X ^ (2 - 2 * σ₁) := by
    have h1 : (M : ℝ) ^ (2 - 2 * σ₁) ≤ (2 * X) ^ (2 - 2 * σ₁) :=
      Real.rpow_le_rpow hMr.le (by linarith) (by linarith)
    have h2 : (2 * X) ^ (2 - 2 * σ₁) = 2 ^ (2 - 2 * σ₁) * X ^ (2 - 2 * σ₁) :=
      Real.mul_rpow (by norm_num) (by linarith)
    have h3 : (2 : ℝ) ^ (2 - 2 * σ₁) ≤ 2 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at h3
    have h4 : 0 ≤ X ^ (2 - 2 * σ₁) := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hMB : 0 ≤ (M : ℝ) ^ (2 - 2 * σ₁) := Real.rpow_nonneg hMr.le _
  have hC1 : (X - 1) * (M : ℝ) ^ (-(2 * σ₁)) ≤ X ^ (1 - 2 * σ₁) := by
    have h1 : (M : ℝ) ^ (-(2 * σ₁)) ≤ X ^ (-(2 * σ₁)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hXM (by linarith)
    have h2 : X * X ^ (-(2 * σ₁)) = X ^ (1 - 2 * σ₁) := by
      rw [show (1 : ℝ) - 2 * σ₁ = -(2 * σ₁) + 1 by ring, Real.rpow_add_one (by linarith)]; ring
    have h0 : 0 ≤ (M : ℝ) ^ (-(2 * σ₁)) := Real.rpow_nonneg hMr.le _
    nlinarith
  have hD1 : (σ₂ ^ 2 + X ^ 2) * (π / 2 * (M : ℝ) ^ (-(2 * σ))) ≤
      π / 2 * σ₂ ^ 2 + π / 2 * X ^ (2 - 2 * σ₁) := by
    have hMp : (M : ℝ) ^ (-(2 * σ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1 (by linarith)
    have h1 : (M : ℝ) ^ (-(2 * σ)) ≤ X ^ (-(2 * σ₁)) :=
      (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith [hσ.1])).trans
        (Real.rpow_le_rpow_of_nonpos (by linarith) hXM (by linarith))
    have h2 : X ^ 2 * X ^ (-(2 * σ₁)) = X ^ (2 - 2 * σ₁) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by linarith)]; push_cast; ring_nf
    have h0 : 0 ≤ (M : ℝ) ^ (-(2 * σ)) := Real.rpow_nonneg hMr.le _
    have hX2 : X ^ 2 * (M : ℝ) ^ (-(2 * σ)) ≤ X ^ (2 - 2 * σ₁) := by
      rw [← h2]; gcongr
    have hs2 : σ₂ ^ 2 * (M : ℝ) ^ (-(2 * σ)) ≤ σ₂ ^ 2 := by
      calc σ₂ ^ 2 * (M : ℝ) ^ (-(2 * σ)) ≤ σ₂ ^ 2 * 1 := by gcongr
        _ = σ₂ ^ 2 := mul_one _
    nlinarith
  have hD2 : 4 * (σ₂ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn M σ t‖ ^ 2 ≤
      4 * (π / 2 * σ₂ ^ 2 + π / 2 * X ^ (2 - 2 * σ₁)) := by
    calc 4 * (σ₂ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn M σ t‖ ^ 2
        = 4 * ((σ₂ ^ 2 + X ^ 2) * ∫ t in (1 : ℝ)..X, ‖tailFn M σ t‖ ^ 2) := by ring
      _ ≤ 4 * ((σ₂ ^ 2 + X ^ 2) * (π / 2 * (M : ℝ) ^ (-(2 * σ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ID (by positivity)) (by norm_num)
      _ ≤ 4 * (π / 2 * σ₂ ^ 2 + π / 2 * X ^ (2 - 2 * σ₁)) :=
          mul_le_mul_of_nonneg_left hD1 (by norm_num)
  have hc1 : 40 * (π / 2 * σ₂ ^ 2) ≤ η * X := by rw [div_le_iff₀ hη] at hXc; linarith
  have hπ2 : π / 2 ≤ 2 := by linarith [Real.pi_lt_four]
  have hXr : 0 ≤ X ^ (2 - 2 * σ₁) := Real.rpow_nonneg (by linarith) _
  simp only [smul_eq_mul]
  have hH : (X - 1) * ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ)) ≤ X * tl σ₁ N₀ :=
    calc (X - 1) * ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * σ))
        ≤ (X - 1) * tl σ₁ N₀ := mul_le_mul_of_nonneg_left IA1 (by linarith)
      _ ≤ X * tl σ₁ N₀ := by nlinarith
  have hBB : (M : ℝ) ^ (2 - 2 * σ₁) * ∫ t in (1 : ℝ)..X, t ^ (-2 : ℝ) ≤ (M : ℝ) ^ (2 - 2 * σ₁) :=
    by simpa using mul_le_mul_of_nonneg_left IB hMB
  have hπX : π / 2 * X ^ (2 - 2 * σ₁) ≤ 2 * (η / 40 * X) :=
    (mul_le_mul_of_nonneg_right hπ2 hXr).trans (by linarith)
  linarith

end LeanClassics.BohrMean
