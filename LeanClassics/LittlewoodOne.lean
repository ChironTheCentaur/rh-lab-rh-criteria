/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LittlewoodOne.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
# Littlewood (1912): under RH, `ζ(1 + it)^{±1} = O(log log t)` and `ζ'/ζ(1 + it) = O(log log t)`

Under `RiemannHypothesis`, for `t ≥ T`:

* `logDeriv_one_line_of_riemannHypothesis`: `‖ζ'(1 + it)/ζ(1 + it)‖ ≤ C log log t`;
* `zeta_one_line_of_riemannHypothesis`: `‖ζ(1 + it)‖ ≤ C log log t` and `‖ζ(1 + it)‖⁻¹ ≤ C log log t`;
* the `_abs_` versions: the same for `|t| ≥ T` with `log log |t|` (by `ζ(conj s) = conj ζ(s)`).

The work is `logDeriv_le_sum`: for `1 ≤ u ≤ 2` and `t ≥ T`,
`‖ζ'/ζ(u + it)‖ ≤ E + ∑_{n < ⌈2X⌉} Λ(n) n^{−u}` with `X = log⁴⁰ t`. Proof: the smoothed Perron formula (PNT+'s
`Smooth1`, a fixed bump `ν`, `ε = 1/2`) for the coefficients `Λ(n) n^{−s} − [n = 1] F(s)`, `F = −ζ'/ζ`, gives
`∑ Λ(n) n^{−s} S(n/X) − F(s) = (2πi)⁻¹ ∫_{Re w = 3/2} g(w) dw` with `g(w) = (F(s + w) − F(s))/w · 𝓜ν(w/2) X^w`,
which is holomorphic at `w = 0`, so no residue is taken. Under RH, `F` is holomorphic on `Re > 1/2` off `1`, and the
line is moved (Cauchy on the half-strip `Im w ≥ −t/2`, `half_shift`, and its mirror) to `Re (s + w) = 3/4`, staying
clear of the pole at `w = 1 − s`. There `‖ζ'/ζ‖ ≤ C log τ` (`RHLogUniform.logDeriv_bound_uniform`), on the
horizontal pieces PNT+'s uniform `log⁹` bound applies, and `X^{3/4 − u} ≤ log^{−10} t` makes the moved integral
`O(1)`; `S(n/X) = 0` for `n ≥ 2X`. Then:

* `ζ'/ζ`: `∑_{n < 2X} Λ(n)/n ≤ log 2X + C` (`Zeta23.Cheb.mertensFirst`) and `log 2X = 40 log log t + log 2`.
* `ζ`: `σ ↦ ± log ‖ζ(σ + it)‖ + P(σ)`, `P(σ) = ∑_{n < N} Λ(n) n^{−σ}/log n`, has derivative
  `∓ Re (ζ'/ζ) − ∑ Λ(n) n^{−σ}` (resp. `+`) of one sign on `[1, 2]`, so it is monotone (as in `BSYMono`); with
  `|log ‖ζ(2 + it)‖| ≤ C` this bounds `|log ‖ζ(1 + it)‖|` by `C + ∑_{n < N} Λ(n)/(n log n) ≤ log log N + C`
  (`MertensSecond`).

Source: J. E. Littlewood, C. R. Acad. Sci. Paris 154 (1912), 263–266; Titchmarsh, *The theory of the Riemann
zeta-function*, §14.8–14.9. Both from memory, not re-read; the proof here follows the smoothed-Perron route above,
not Littlewood's or Titchmarsh's.
-/
import LeanClassics.RHLogUniform
import Zeta23.FromPNTPlus.MediumPNT
import Zeta23.FromPNTPlus.ZetaConj
import LeanClassics.MertensSecond
import Zeta23.Chebyshev

open Complex Real Set Filter Topology
open scoped ArithmeticFunction.vonMangoldt

noncomputable section

namespace LeanClassics.LittlewoodOne

local notation "𝓜" => mellin

/-! ### 1. The Mellin transform of the bump `ν` -/

lemma nu_mellin_differentiable {ν : ℝ → ℝ} (hν : Continuous ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) : Differentiable ℂ (𝓜 (fun x ↦ (ν x : ℂ))) := by
  intro s
  have hzero : ∀ x : ℝ, x ∉ Icc (1 / 2 : ℝ) 2 → (ν x : ℂ) = 0 := by
    intro x hx
    have : ν x = 0 := by by_contra h; exact hx (suppν h)
    simp [this]
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1) ?_ ?_
    (by linarith) ?_ (by linarith)
  · exact (Complex.continuous_ofReal.comp hν).continuousOn.locallyIntegrableOn measurableSet_Ioi
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    rw [hzero x (fun h => by linarith [h.2])]; simp
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    rw [hzero x (fun h => by linarith [h.1, hx.2])]; simp

/-- On `[1/2, 2]`, `x^σ ≤ 4` for `-2 ≤ σ ≤ 2`. -/
lemma rpow_le_four {x σ : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) (h1 : -2 ≤ σ) (h2 : σ ≤ 2) :
    x ^ σ ≤ 4 := by
  have hx0 : 0 < x := by linarith [hx.1]
  rcases le_total x 1 with hx1 | hx1
  · calc x ^ σ ≤ x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 h1
      _ = (x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
      _ ≤ 4 := by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          nlinarith [hx.1]
  · calc x ^ σ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 h2
      _ = x ^ 2 := by norm_cast
      _ ≤ 4 := by nlinarith [hx.2]

/-- `∫ |f x| x^{σ}` over the support is at most `4 ∫ |f|`, for `f` continuous with support in
`[1/2, 2]` and `-2 ≤ σ ≤ 2`. -/
lemma integral_bound_aux {f : ℝ → ℝ} (hf : Continuous f) (suppf : f.support ⊆ Icc (1 / 2) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, -2 ≤ z.re → z.re ≤ 2 →
      ‖∫ x in Ioi (0 : ℝ), (f x : ℂ) * (x : ℂ) ^ z‖ ≤ C := by
  have hcs : HasCompactSupport (fun t : ℝ => 4 * |f t|) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)) (fun t ht => ?_)
    have : f t = 0 := by by_contra h; exact ht (suppf h)
    simp [this]
  have hint : MeasureTheory.Integrable (fun t : ℝ => 4 * |f t|) :=
    (continuous_const.mul hf.abs).integrable_of_hasCompactSupport hcs
  refine ⟨∫ t in Ioi 0, 4 * |f t|, MeasureTheory.setIntegral_nonneg measurableSet_Ioi
    (fun t _ => by positivity), fun z hz0 hz2 => ?_⟩
  refine MeasureTheory.norm_integral_le_of_norm_le hint.integrableOn
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
  have ht0 : 0 < t := ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne (f t) 0 with h | h
  · rw [h]; simp
  have htI : t ∈ Icc (1 / 2 : ℝ) 2 := suppf h
  rw [mul_comm 4]
  exact mul_le_mul_of_nonneg_left (rpow_le_four htI hz0 hz2) (abs_nonneg _)

/-- `|𝓜ν(z)| ≤ C₀` and `|𝓜ν(z)| ≤ C₁/|z|` for `-1 ≤ Re z ≤ 2`. -/
lemma nu_mellin_bounds {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 →
      ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₀ ∧ (z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹) := by
  obtain ⟨C₀, hC₀, hb0⟩ := integral_bound_aux diffν.continuous suppν
  have hd : Continuous (deriv ν) := diffν.continuous_deriv le_rfl
  obtain ⟨C₁, hC₁, hb1⟩ := integral_bound_aux hd (Function.support_deriv_subset_Icc suppν)
  refine ⟨C₀, C₁, hC₀, hC₁, fun z hz1 hz2 => ⟨?_, fun hz => ?_⟩⟩
  · unfold mellin
    simp_rw [smul_eq_mul]
    have := hb0 (z - 1) (by simp; linarith) (by simp; linarith)
    simpa [mul_comm] using this
  · unfold mellin
    simp_rw [smul_eq_mul]
    have e := MellinOfPsi_aux diffν suppν hz
    have e' : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (z - 1) * (ν x : ℂ) =
        ∫ x in Ioi (0 : ℝ), (ν x : ℂ) * (x : ℂ) ^ (z - 1) := by
      congr 1; ext x; ring
    rw [e', e, norm_mul, norm_neg, one_div, norm_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb1 z (by linarith) hz2) (by positivity)

/-! ### 2. The smoothed Perron formula for general coefficients (after `MertensRH`) -/

set_option backward.isDefEq.respectTransparency false in
lemma aux_tsum_integral {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ (x : ℝ) in Ioi 0, ν x / x = 1) {X : ℝ}
    (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε)
    (ε_lt_one : ε < 1) {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) (a : ℕ → ℂ)
    (ha0 : a 0 = 0) (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ σ) :
    ∫ (t : ℝ),
      ∑' (n : ℕ), a n / (n : ℂ) ^ (σ + t * I) *
        𝓜 (fun x ↦ ↑(Smooth1 ν ε x)) (σ + t * I) * (X : ℂ) ^ (σ + t * I) =
    ∑' (n : ℕ),
      ∫ (t : ℝ), a n / (n : ℂ) ^ (σ + ↑t * I) *
        𝓜 (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) * (X : ℂ) ^ (σ + t * I) := by
  have abs_two : ∀ t : ℝ, ∀ i : ℕ, ‖(i : ℂ) ^ ((σ : ℂ) + ↑t * I)‖₊ = i ^ σ := by
    intro t i
    simp_rw [← norm_toNNReal]
    rw [norm_natCast_cpow_of_re_ne_zero _ (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, ne_eq]; linarith)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, Real.toNNReal_of_nonneg <| rpow_nonneg (y := σ) (x := i) (by linarith)]
    norm_cast
  rw [MeasureTheory.integral_tsum]
  · have x_neq_zero : X ≠ 0 := by linarith
    intro i
    by_cases i_eq_zero : i = 0
    · simp only [i_eq_zero, ha0, zero_div, zero_mul]
      exact MeasureTheory.aestronglyMeasurable_const
    · apply Continuous.aestronglyMeasurable
      have cont_mellin_smooth : Continuous fun (t : ℝ) ↦
          𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + ↑t * I) := by
        rw [← continuousOn_univ]
        refine ContinuousOn.comp' ?_ ?_ ?_ (t := {z : ℂ | 0 < z.re })
        · refine continuousOn_of_forall_continuousAt ?_
          intro z hz
          exact (Smooth1MellinDifferentiable diffν suppν ⟨εpos, ε_lt_one⟩
            νpos mass_one hz).continuousAt
        · fun_prop
        · simp only [mapsTo_univ_iff, Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero, forall_const]; linarith
      fun_prop (disch := simp[i_eq_zero, x_neq_zero])
  · rw [← lt_top_iff_ne_top]
    simp_rw [enorm_mul, enorm_eq_nnnorm, nnnorm_div, ← norm_toNNReal,
      Complex.norm_cpow_eq_rpow_re_of_pos X_pos, norm_toNNReal, abs_two]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    simp_rw [MeasureTheory.lintegral_mul_const' (r := ↑(X ^ σ).toNNReal) (hr := by simp),
      ENNReal.tsum_mul_right]
    apply WithTop.mul_lt_top ?_ ENNReal.coe_lt_top
    conv =>
      arg 1
      arg 1
      intro i
      rw [MeasureTheory.lintegral_const_mul' (hr := by simp)]
    rw [ENNReal.tsum_mul_right]
    apply WithTop.mul_lt_top
    · rw [WithTop.lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable_coe]
      push_cast
      convert ha using 2 with n
    · simp_rw [← enorm_eq_nnnorm]
      rw [← MeasureTheory.hasFiniteIntegral_iff_enorm]
      exact SmoothedChebyshevDirichlet_aux_integrable diffν νpos suppν
            mass_one εpos ε_lt_one σ_gt σ_le |>.hasFiniteIntegral

set_option backward.isDefEq.respectTransparency false in
/-- `∑ a(n) Smooth1(n/X) = (1/2πi) ∫_{(σ)} (∑ a(n) n^{-s}) M̃(s) X^s ds` for `1 < σ ≤ 2`. -/
theorem smoothed_dirichlet {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : Function.support ν ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {X : ℝ} (X_pos : 0 < X) {ε : ℝ} (εpos : 0 < ε) (ε_lt_one : ε < 1)
    {σ : ℝ} (σ_gt : 1 < σ) (σ_le : σ ≤ 2) (a : ℕ → ℂ)
    (ha0 : a 0 = 0) (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ σ) :
    1 / (2 * π * I) * (I * ∫ t : ℝ, (∑' n : ℕ, a n / (n : ℂ) ^ (σ + t * I)) *
      𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) (σ + t * I) * (X : ℂ) ^ (σ + t * I)) =
    ∑' n : ℕ, a n * (Smooth1 ν ε (n / X) : ℂ) := by
  calc
    _ = 1 / (2 * π * I) * (I * ∫ (t : ℝ), ∑' n, a n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, ∫ (t : ℝ), a n / (n : ℂ) ^ (σ + ↑t * I) *
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) * X ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π * I) * (I * ∑' n, a n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = 1 / (2 * π) * (∑' n, a n * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, a n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) *
        (X / (n : ℂ)) ^ (σ + ↑t * I)) := ?_
    _ = ∑' n, a n * (1 / (2 * π) * ∫ (t : ℝ),
      mellin (fun x ↦ ↑(Smooth1 ν ε x)) (σ + ↑t * I) *
        ((n : ℂ) / X) ^ (-(σ + ↑t * I))) := ?_
    _ = _ := ?_
  · congr; ext t
    rw [← tsum_mul_right, ← tsum_mul_right]
  · congr
    exact aux_tsum_integral diffν νpos suppν mass_one X_pos εpos ε_lt_one σ_gt σ_le a ha0 ha
  · field_simp; congr; ext n; rw [← MeasureTheory.integral_const_mul]; congr; ext t
    by_cases n_ne_zero : n = 0
    · simp [n_ne_zero, ha0]
    rw [mul_div_assoc, mul_assoc]
    congr
    rw [(div_eq_iff ?_).mpr]
    · have := @mul_cpow_ofReal_nonneg (a := X / (n : ℝ)) (b := (n : ℝ)) (r := σ + I * t) ?_ ?_
      · push_cast at this ⊢
        rw [← this, div_mul_cancel₀]
        · simp only [ne_eq, Nat.cast_eq_zero, n_ne_zero, not_false_eq_true]
      · apply div_nonneg (by linarith : 0 ≤ X); simp
      · simp
    · simp only [ne_eq, cpow_eq_zero_iff, Nat.cast_eq_zero, n_ne_zero, false_and,
        not_false_eq_true]
  · conv => rw [← mul_assoc, div_mul]; lhs; lhs; rhs; simp
  · simp_rw [← tsum_mul_left, ← mul_assoc, mul_comm]
  · have ht (t : ℝ) : -(σ + t * I) = (-1) * (σ + t * I) := by simp
    have hn (n : ℂ) : (n / X) ^ (-1 : ℂ) = X / n := by simp [cpow_neg_one]
    have (n : ℕ) : (log ((n : ℂ) / (X : ℂ)) * -1).im = 0 := by
      simp [Complex.log_im, arg_eq_zero_iff, div_nonneg (Nat.cast_nonneg _) (by linarith : 0 ≤ X)]
    have h (n : ℕ) (t : ℝ) : ((n : ℂ) / X) ^ ((-1 : ℂ) * (σ + t * I)) =
        ((n / X) ^ (-1 : ℂ)) ^ (σ + ↑t * I) := by
      rw [cpow_mul] <;> {rw [this n]; simp [Real.pi_pos, Real.pi_nonneg]}
    conv => rhs; lhs; intro n; rhs; rhs; rhs; intro t; rhs; rw [ht t, h n t]; lhs; rw [hn]
  · congr
    ext n
    by_cases n_zero : n = 0
    · simp [n_zero, ha0]
    have n_pos : 0 < n := by
      simpa only [n_zero, gt_iff_lt, false_or] using (Nat.eq_zero_or_pos n)
    congr
    have := mellinInv_mellin_eq σ (f := fun x ↦ (Smooth1 ν ε x : ℂ)) (x := n / X)
      ?_ ?_ ?_ ?_
    · beta_reduce at this
      dsimp [mellinInv, VerticalIntegral] at this
      convert! this using 4
      · norm_cast
      · rw [mul_comm]
        norm_cast
    · exact div_pos (by exact_mod_cast n_pos) X_pos
    · apply Smooth1MellinConvergent diffν suppν ⟨εpos, ε_lt_one⟩ νpos mass_one
      simp only [ofReal_re]
      linarith
    · dsimp [VerticalIntegrable]
      apply SmoothedChebyshevDirichlet_aux_integrable diffν νpos suppν mass_one εpos ε_lt_one
        σ_gt σ_le
    · refine ContinuousAt.comp (g := ofReal) RCLike.continuous_ofReal.continuousAt ?_
      exact Smooth1ContinuousAt diffν νpos suppν εpos (by positivity)

/-! ### 3. Moving a vertical half-line -/

/-- Cauchy's theorem on the half-strip `a ≤ Re ≤ b`, `Im ≥ y₀`, when the top edge integral tends
to zero. -/
lemma half_shift {f : ℂ → ℂ} {a b y₀ : ℝ} (hab : a ≤ b)
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → y₀ ≤ s.im → DifferentiableAt ℂ f s)
    (ha : MeasureTheory.IntegrableOn (fun y : ℝ => f (a + y * I)) (Ioi y₀))
    (hb : MeasureTheory.IntegrableOn (fun y : ℝ => f (b + y * I)) (Ioi y₀))
    (htop : Tendsto (fun T : ℝ => HIntegral f a b T) atTop (𝓝 0)) :
    (∫ y in Ioi y₀, f (b + y * I)) - (∫ y in Ioi y₀, f (a + y * I)) = I * HIntegral f a b y₀ := by
  have hrect : ∀ T : ℝ, y₀ ≤ T →
      I * ((∫ y in y₀..T, f (b + y * I)) - ∫ y in y₀..T, f (a + y * I)) =
        HIntegral f a b T - HIntegral f a b y₀ := by
    intro T hT
    have h0 := HolomorphicOn.vanishesOnRectangle (f := f) (z := (a : ℂ) + y₀ * I)
      (w := (b : ℂ) + T * I) (U := {s : ℂ | a ≤ s.re ∧ s.re ≤ b ∧ y₀ ≤ s.im})
      (fun s hs => (hf s hs.1 hs.2.1 hs.2.2).differentiableWithinAt) (by
        intro s hs
        have h1 : s.re ∈ Set.uIcc ((a : ℂ) + y₀ * I).re ((b : ℂ) + T * I).re := hs.1
        have h2 : s.im ∈ Set.uIcc ((a : ℂ) + y₀ * I).im ((b : ℂ) + T * I).im := hs.2
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero,
          add_zero, Set.uIcc_of_le hab, Complex.add_im, Complex.mul_im, mul_one, zero_add,
          Set.uIcc_of_le hT] at h1 h2
        exact ⟨h1.1, h1.2, h2.1⟩)
    have hz1 : ((a : ℂ) + y₀ * I).re = a := by simp
    have hz2 : ((a : ℂ) + y₀ * I).im = y₀ := by simp
    have hw1 : ((b : ℂ) + T * I).re = b := by simp
    have hw2 : ((b : ℂ) + T * I).im = T := by simp
    unfold RectangleIntegral at h0
    rw [hz1, hz2, hw1, hw2] at h0
    simp only [VIntegral, smul_eq_mul] at h0
    linear_combination h0
  have hlim : Tendsto (fun T : ℝ => I * ((∫ y in y₀..T, f (b + y * I)) -
      ∫ y in y₀..T, f (a + y * I))) atTop
      (𝓝 (I * ((∫ y in Ioi y₀, f (b + y * I)) - ∫ y in Ioi y₀, f (a + y * I)))) :=
    ((MeasureTheory.intervalIntegral_tendsto_integral_Ioi y₀ hb tendsto_id).sub
      (MeasureTheory.intervalIntegral_tendsto_integral_Ioi y₀ ha tendsto_id)).const_mul I
  have hlim2 : Tendsto (fun T : ℝ => I * ((∫ y in y₀..T, f (b + y * I)) -
      ∫ y in y₀..T, f (a + y * I))) atTop (𝓝 (0 - HIntegral f a b y₀)) := by
    refine (htop.sub_const (HIntegral f a b y₀)).congr' ?_
    filter_upwards [eventually_ge_atTop y₀] with T hT
    exact (hrect T hT).symm
  have e := tendsto_nhds_unique hlim hlim2
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (-I) * e + ((∫ y in Ioi y₀, f (b + y * I)) - (∫ y in Ioi y₀, f (a + y * I))) * hI

/-! ### 4. Bounds for `ζ'/ζ` -/

open scoped LSeries.notation in
lemma logDeriv_bound_two : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, 2 ≤ z.re →
    ‖deriv riemannZeta z / riemannZeta z‖ ≤ M := by
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hs2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt h2).norm
  refine ⟨∑' n, ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖, tsum_nonneg fun _ => norm_nonneg _,
    fun z hz => ?_⟩
  have hz1 : 1 < z.re := by linarith
  have e := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz1
  rw [← norm_neg, ← neg_div, ← e]
  have hle : ∀ n, ‖LSeries.term (fun n => (Λ n : ℂ)) z n‖ ≤
      ‖LSeries.term (fun n => (Λ n : ℂ)) 2 n‖ :=
    LSeries.norm_term_le_of_re_le_re _ (by simpa using hz)
  calc ‖LSeries (fun n => (Λ n : ℂ)) z‖
      ≤ ∑' n, ‖LSeries.term (fun n => (Λ n : ℂ)) z n‖ :=
        norm_tsum_le_tsum_norm (hs2.of_nonneg_of_le (fun _ => norm_nonneg _) hle)
    _ ≤ _ := (hs2.of_nonneg_of_le (fun _ => norm_nonneg _) hle).tsum_le_tsum hle hs2

/-- Under RH, `|ζ'/ζ(3/4 + iτ)| ≤ C log τ` for `τ ≥ T`. -/
lemma logDeriv_bound_left (hRH : RiemannHypothesis) : ∃ C T : ℝ, 0 ≤ C ∧ 3 ≤ T ∧ ∀ τ : ℝ,
    T ≤ τ → ‖deriv riemannZeta ((3 / 4 : ℝ) + τ * I) / riemannZeta ((3 / 4 : ℝ) + τ * I)‖ ≤
      C * Real.log τ := by
  obtain ⟨C, T, h⟩ := RHLogUniform.logDeriv_bound_uniform hRH (σ₀ := 3 / 4) (by norm_num)
    (ε := 1 / 2) (by norm_num)
  refine ⟨max C 0, max T 3, le_max_right _ _, le_max_right _ _, fun τ hτ => ?_⟩
  have hτT : T ≤ τ := le_trans (le_max_left _ _) hτ
  have hτ3 : 3 ≤ τ := le_trans (le_max_right _ _) hτ
  have hl : 0 ≤ Real.log τ := Real.log_nonneg (by linarith)
  have := h (3 / 4) le_rfl (by norm_num) τ hτT
  rw [show (2 - 2 * (3 / 4 : ℝ) + 1 / 2) = 1 by norm_num, Real.rpow_one] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)

/-- Under RH, `|ζ'/ζ(σ + iτ)| ≤ C log⁹ τ` for `σ ≥ 3/4`, `τ ≥ T`. -/
lemma logDeriv_bound_strip (hRH : RiemannHypothesis) : ∃ C T : ℝ, 0 ≤ C ∧ 3 ≤ T ∧ ∀ σ τ : ℝ,
    3 / 4 ≤ σ → T ≤ τ → ‖deriv riemannZeta (σ + τ * I) / riemannZeta (σ + τ * I)‖ ≤
      C * Real.log τ ^ 9 := by
  obtain ⟨C, T, h⟩ := RHLogUniform.logDeriv_bound_uniform hRH (σ₀ := 3 / 4) (by norm_num)
    (ε := 1 / 2) (by norm_num)
  obtain ⟨A, hA, C', hC', h'⟩ := LogDerivZetaBndUnif
  refine ⟨max (max C 0) C', max T 4, le_trans (le_max_right _ _) (le_max_left _ _),
    by linarith [le_max_right T 4], fun σ τ hσ hτ => ?_⟩
  have hτT : T ≤ τ := le_trans (le_max_left _ _) hτ
  have hτ4 : 4 ≤ τ := le_trans (le_max_right _ _) hτ
  have hl1 : 1 ≤ Real.log τ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hl0 : 0 ≤ Real.log τ := by linarith
  rcases le_total σ 1 with hσ1 | hσ1
  · have := h σ hσ hσ1 τ hτT
    refine this.trans ?_
    have hp : Real.log τ ^ (2 - 2 * σ + 1 / 2) ≤ Real.log τ ^ 9 := by
      calc Real.log τ ^ (2 - 2 * σ + 1 / 2) ≤ Real.log τ ^ (9 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
        _ = Real.log τ ^ 9 := by norm_cast
    have hp0 : 0 ≤ Real.log τ ^ (2 - 2 * σ + 1 / 2) := Real.rpow_nonneg hl0 _
    calc C * Real.log τ ^ (2 - 2 * σ + 1 / 2) ≤ max C 0 * Real.log τ ^ (2 - 2 * σ + 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hp0
      _ ≤ max (max C 0) C' * Real.log τ ^ 9 :=
          mul_le_mul (le_max_left _ _) hp hp0 (le_trans (le_max_right _ _) (le_max_left _ _))
  · have habs : |τ| = τ := abs_of_pos (by linarith)
    have hmem : σ ∈ Ici (1 - A / Real.log |τ| ^ 9) := by
      rw [habs]
      have : 0 ≤ A / Real.log τ ^ 9 := div_nonneg hA.1.le (by positivity)
      simp only [mem_Ici]; linarith
    have := h' σ τ (by rw [habs]; linarith) hmem
    rw [habs] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ### 5. The integrand `g` -/

/-- `F = −ζ'/ζ`. -/
def F (z : ℂ) : ℂ := -(deriv riemannZeta z / riemannZeta z)

/-- `g(w) = (F(s + w) − F(s))/w · 𝓜ν(w/2) · X^w`, holomorphic at `w = 0`. -/
def g (ν : ℝ → ℝ) (s : ℂ) (X : ℝ) (w : ℂ) : ℂ :=
  dslope (fun w => F (s + w)) 0 w * 𝓜 (fun x ↦ (ν x : ℂ)) (((1 / 2 : ℝ) : ℂ) * w) * (X : ℂ) ^ w

lemma g_eq {ν : ℝ → ℝ} {s : ℂ} {X : ℝ} {w : ℂ} (hw : w ≠ 0) :
    g ν s X w = (F (s + w) - F s) * (w⁻¹ * 𝓜 (fun x ↦ (ν x : ℂ)) (((1 / 2 : ℝ) : ℂ) * w)) *
      (X : ℂ) ^ w := by
  unfold g
  rw [dslope_of_ne _ hw, slope_def_field, add_zero, sub_zero]
  ring

/-- The region `Re z > 1/2`, `z ≠ 1`, where `F` is holomorphic under RH. -/
def V : Set ℂ := {z : ℂ | 1 / 2 < z.re ∧ z ≠ 1}

lemma isOpen_V : IsOpen V :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne

lemma F_differentiableAt (hRH : RiemannHypothesis) {z : ℂ} (hz : z ∈ V) :
    DifferentiableAt ℂ F z := by
  have hO : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} :=
    fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hd : DifferentiableAt ℂ (deriv riemannZeta) z :=
    (hO.deriv isOpen_ne).differentiableAt (isOpen_ne.mem_nhds hz.2)
  exact (hd.div (differentiableAt_riemannZeta hz.2)
    (RHLindelof.zeta_ne_zero_of_RH hRH hz.1 hz.2)).neg

lemma g_differentiableAt (hRH : RiemannHypothesis) {ν : ℝ → ℝ} (hν : Continuous ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) {s : ℂ} (hs : s ∈ V) {X : ℝ} (hX : 0 < X) {w : ℂ}
    (hw : s + w ∈ V) : DifferentiableAt ℂ (g ν s X) w := by
  set U : Set ℂ := (fun w => s + w) ⁻¹' V with hU
  have hUo : IsOpen U := isOpen_V.preimage (continuous_const.add continuous_id)
  have hFU : DifferentiableOn ℂ (fun w => F (s + w)) U := fun w hw =>
    ((F_differentiableAt hRH hw).comp w ((differentiableAt_const s).add
      differentiableAt_id)).differentiableWithinAt
  have h0 : U ∈ 𝓝 (0 : ℂ) := hUo.mem_nhds (by simpa [hU] using hs)
  have hD : DifferentiableAt ℂ (dslope (fun w => F (s + w)) 0) w :=
    ((differentiableOn_dslope h0).mpr hFU).differentiableAt (hUo.mem_nhds hw)
  have hM : DifferentiableAt ℂ (fun w : ℂ => 𝓜 (fun x ↦ (ν x : ℂ)) (((1 / 2 : ℝ) : ℂ) * w)) w :=
    (nu_mellin_differentiable hν suppν _).comp w ((differentiableAt_id).const_mul _)
  exact (hD.mul hM).mul ((differentiableAt_id (x := w)).const_cpow
    (Or.inl (by exact_mod_cast hX.ne')))

lemma g_norm {ν : ℝ → ℝ} {C₁ : ℝ}
    (hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹)
    {s : ℂ} {X : ℝ} (hX : 0 < X) {w : ℂ} (hw : w ≠ 0) (h1 : -2 ≤ w.re) (h2 : w.re ≤ 4) :
    ‖g ν s X w‖ ≤ (‖F (s + w)‖ + ‖F s‖) * (2 * C₁ * (‖w‖ ^ 2)⁻¹) * X ^ w.re := by
  rw [g_eq hw, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX]
  have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hz : (((1 / 2 : ℝ) : ℂ) * w) ≠ 0 := mul_ne_zero (by norm_num) hw
  have hzre : (((1 / 2 : ℝ) : ℂ) * w).re = w.re / 2 := by simp; ring
  have hzn : ‖(((1 / 2 : ℝ) : ℂ) * w)‖ = ‖w‖ / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
  have hM := hC₁ _ (by rw [hzre]; linarith) (by rw [hzre]; linarith) hz
  rw [hzn] at hM
  have hK : ‖w⁻¹ * 𝓜 (fun x ↦ (ν x : ℂ)) (((1 / 2 : ℝ) : ℂ) * w)‖ ≤ 2 * C₁ * (‖w‖ ^ 2)⁻¹ := by
    rw [norm_mul, norm_inv]
    calc ‖w‖⁻¹ * ‖𝓜 (fun x ↦ (ν x : ℂ)) (((1 / 2 : ℝ) : ℂ) * w)‖ ≤ ‖w‖⁻¹ * (C₁ * (‖w‖ / 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 2 * C₁ * (‖w‖ ^ 2)⁻¹ := by field_simp
  have hF : ‖F (s + w) - F s‖ ≤ ‖F (s + w)‖ + ‖F s‖ := norm_sub_le _ _
  have hX0 : 0 ≤ X ^ w.re := Real.rpow_nonneg hX.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul hF hK (norm_nonneg _) (by positivity)) hX0

/-! ### 6. The smoothed Perron formula for `F` -/

/-- Beyond `n ≥ 2X` the smoothing vanishes. -/
lemma smooth_zero {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) {X : ℝ} (hX : 0 < X)
    {n : ℕ} (hn : ⌈2 * X⌉₊ ≤ n) : Smooth1 ν (1 / 2) (n / X) = 0 := by
  obtain ⟨c, -, hc, h⟩ := Smooth1Properties_above suppν
  apply h (1 / 2) _ ⟨by norm_num, by norm_num⟩
  have h2 : 2 * X ≤ n := (Nat.ceil_le.mp hn)
  have h3 : (2 : ℝ) ≤ n / X := by rw [le_div_iff₀ hX]; linarith
  rw [hc]
  linarith [Real.log_two_lt_d9]

lemma smooth_one {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {X : ℝ} (hX : 2 ≤ X) :
    Smooth1 ν (1 / 2) ((1 : ℕ) / X) = 1 := by
  obtain ⟨c, -, hc, h⟩ := Smooth1Properties_below suppν mass_one
  have hX0 : 0 < X := by linarith
  apply h (1 / 2) _ (by norm_num) (by push_cast; positivity)
  have : (1 : ℝ) / X ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hX0 (by norm_num)]; linarith
  rw [hc]; push_cast
  linarith [Real.log_two_lt_d9]

lemma tsum_smooth_eq_sum {ν : ℝ → ℝ} (suppν : ν.support ⊆ Icc (1 / 2) 2) {X : ℝ} (hX : 0 < X)
    (f : ℕ → ℂ) :
    ∑' n : ℕ, f n * (Smooth1 ν (1 / 2) (n / X) : ℂ) =
      ∑ n ∈ Finset.range ⌈2 * X⌉₊, f n * (Smooth1 ν (1 / 2) (n / X) : ℂ) := by
  refine tsum_eq_sum (fun n hn => ?_)
  rw [Finset.mem_range, not_lt] at hn
  rw [smooth_zero suppν hX hn]; simp

open scoped LSeries.notation in
lemma tsum_coeff {s w : ℂ} (h : 1 < (s + w).re) :
    ∑' n : ℕ, ((Λ n : ℂ) * (n : ℂ) ^ (-s) - if n = 1 then F s else 0) / (n : ℂ) ^ w =
      F (s + w) - F s := by
  have hterm : ∀ n : ℕ, (Λ n : ℂ) * (n : ℂ) ^ (-s) / (n : ℂ) ^ w =
      LSeries.term (fun n => (Λ n : ℂ)) (s + w) n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ (by exact_mod_cast hn),
      Complex.cpow_neg]
    field_simp
  have hsum1 : Summable fun n : ℕ => (Λ n : ℂ) * (n : ℂ) ^ (-s) / (n : ℂ) ^ w := by
    simp_rw [hterm]; exact ArithmeticFunction.LSeriesSummable_vonMangoldt h
  have hite : ∀ n : ℕ, (if n = 1 then F s else 0) / (n : ℂ) ^ w = if n = 1 then F s else 0 := by
    intro n; split_ifs with h1
    · subst h1; simp
    · simp
  have hsum2 : Summable fun n : ℕ => (if n = 1 then F s else 0) / (n : ℂ) ^ w := by
    simp_rw [hite]; exact (hasSum_ite_eq 1 (F s)).summable
  simp_rw [sub_div]
  rw [hsum1.tsum_sub hsum2]
  simp_rw [hterm, hite]
  rw [tsum_ite_eq]
  congr 1
  have e := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div h
  unfold LSeries at e
  rw [e, F, neg_div]

open scoped LSeries.notation in
/-- `∑ Λ(n) n^{−s} Smooth1(n/X) − F(s) = (1/2π) ∫ g(3/2 + iv) dv` for `Re s ≥ 1`, `X ≥ 2`. -/
theorem perron_F {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {s : ℂ} (hs : 1 ≤ s.re) {X : ℝ} (hX : 2 ≤ X) :
    (∑ n ∈ Finset.range ⌈2 * X⌉₊, (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Smooth1 ν (1 / 2) (n / X) : ℂ))
      - F s = 1 / (2 * π) * ∫ v : ℝ, g ν s X ((3 / 2 : ℝ) + v * I) := by
  have hX0 : 0 < X := by linarith
  set a : ℕ → ℂ := fun n => (Λ n : ℂ) * (n : ℂ) ^ (-s) - if n = 1 then F s else 0 with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have hsum : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (3 / 2 : ℝ) := by
    have h1 : 1 < (s + (3 / 2 : ℂ)).re := by simp; linarith
    have hS := (ArithmeticFunction.LSeriesSummable_vonMangoldt h1).norm.add
      (hasSum_ite_eq 1 ‖F s‖).summable
    refine hS.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [ha0]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hle : ‖a n‖ ≤ ‖(Λ n : ℂ) * (n : ℂ) ^ (-s)‖ + ‖(if n = 1 then F s else 0 : ℂ)‖ :=
      norm_sub_le _ _
    have e1 : ‖(Λ n : ℂ) * (n : ℂ) ^ (-s)‖ / (n : ℝ) ^ (3 / 2 : ℝ) =
        ‖LSeries.term (fun n => (Λ n : ℂ)) (s + (3 / 2 : ℂ)) n‖ := by
      rw [LSeries.norm_term_eq, if_neg hn, norm_mul, Complex.norm_natCast_cpow_of_pos
        (Nat.pos_of_ne_zero hn), Complex.neg_re]
      simp only [Complex.add_re]
      rw [show ((3 / 2 : ℂ)).re = 3 / 2 by norm_num, Real.rpow_add hn0, Real.rpow_neg hn0.le]
      field_simp
    have e2 : ‖(if n = 1 then F s else 0 : ℂ)‖ / (n : ℝ) ^ (3 / 2 : ℝ) ≤
        if n = 1 then ‖F s‖ else 0 := by
      split_ifs with h1
      · subst h1; simp
      · simp
    calc ‖a n‖ / (n : ℝ) ^ (3 / 2 : ℝ)
        ≤ (‖(Λ n : ℂ) * (n : ℂ) ^ (-s)‖ + ‖(if n = 1 then F s else 0 : ℂ)‖) /
            (n : ℝ) ^ (3 / 2 : ℝ) := div_le_div_of_nonneg_right hle (by positivity)
      _ = _ := by rw [add_div, e1]
      _ ≤ _ := by gcongr
  have hper := smoothed_dirichlet diffν νpos suppν mass_one hX0 (ε := 1 / 2) (by norm_num)
    (by norm_num) (σ := 3 / 2) (by norm_num) (by norm_num) a ha0 hsum
  have hint : ∀ v : ℝ, (∑' n : ℕ, a n / (n : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + v * I)) *
      𝓜 (fun x ↦ (Smooth1 ν (1 / 2) x : ℂ)) (((3 / 2 : ℝ) : ℂ) + v * I) *
        (X : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + v * I) = g ν s X ((3 / 2 : ℝ) + v * I) := by
    intro v
    set w : ℂ := ((3 / 2 : ℝ) : ℂ) + v * I with hw
    have hwre : w.re = 3 / 2 := by simp [hw]
    have hw0 : w ≠ 0 := fun h => by rw [h] at hwre; norm_num at hwre
    rw [tsum_coeff (by simp [hwre]; linarith), MellinOfSmooth1a diffν suppν (by norm_num)
      (by rw [hwre]; norm_num), g_eq hw0]
  simp_rw [hint] at hper
  rw [tsum_smooth_eq_sum suppν hX0] at hper
  have h1B : 1 ∈ Finset.range ⌈2 * X⌉₊ := by
    rw [Finset.mem_range, Nat.lt_ceil]; push_cast; linarith
  have hsplit : ∑ n ∈ Finset.range ⌈2 * X⌉₊, a n * (Smooth1 ν (1 / 2) (n / X) : ℂ) =
      (∑ n ∈ Finset.range ⌈2 * X⌉₊, (Λ n : ℂ) * (n : ℂ) ^ (-s) *
        (Smooth1 ν (1 / 2) (n / X) : ℂ)) - F s := by
    simp only [ha, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq' _ 1, if_pos h1B, smooth_one suppν mass_one hX]
    simp
  rw [← hsplit, ← hper]
  field_simp [Complex.I_ne_zero]

/-! ### 7. Bounds for `g` on the contour -/

lemma norm_ge_of_re {w : ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hre : r ≤ |w.re|) :
    r * (1 + |w.im|) / 2 ≤ ‖w‖ := by
  have h1 : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have h2 : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  rcases le_total |w.im| 1 with h | h
  · nlinarith
  · nlinarith

lemma inv_norm_sq_le {w : ℂ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hre : r ≤ |w.re|) :
    (‖w‖ ^ 2)⁻¹ ≤ 4 / r ^ 2 * (1 + |w.im|) ^ (-2 : ℝ) := by
  have h := norm_ge_of_re hr hr1 hre
  have hp : 0 < r * (1 + |w.im|) / 2 := by positivity
  have e : (1 + |w.im|) ^ (-2 : ℝ) = ((1 + |w.im|) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity)]; norm_cast
  rw [e]
  calc (‖w‖ ^ 2)⁻¹ ≤ ((r * (1 + |w.im|) / 2) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le h 2)
    _ = 4 / r ^ 2 * ((1 + |w.im|) ^ 2)⁻¹ := by field_simp; ring

lemma log_pow_nine_le {y : ℝ} (hy : 1 ≤ y) : Real.log y ^ 9 ≤ 9 ^ 9 * y := by
  have h0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ y) (by norm_num : (0 : ℝ) < 1 / 9)
  have h' : Real.log y ≤ 9 * y ^ (1 / 9 : ℝ) := by
    rw [div_eq_mul_inv, show ((1 : ℝ) / 9)⁻¹ = 9 by norm_num] at h; linarith
  calc Real.log y ^ 9 ≤ (9 * y ^ (1 / 9 : ℝ)) ^ 9 := pow_le_pow_left₀ h0 h' 9
    _ = (9 : ℝ) ^ (9 : ℕ) * (y ^ (1 / 9 : ℝ)) ^ (9 : ℕ) := by ring
    _ = 9 ^ 9 * y := by
        rw [← Real.rpow_natCast (y ^ (1 / 9 : ℝ)) 9, ← Real.rpow_mul (by linarith)]; norm_num

lemma log_add_le {t v : ℝ} (ht : 1 ≤ t) (htv : 0 < t + v) :
    Real.log (t + v) ≤ Real.log t + 2 * (1 + |v|) ^ (1 / 2 : ℝ) := by
  have h1 : t + v ≤ t * (1 + |v|) := by nlinarith [le_abs_self v, abs_nonneg v]
  have h2 : Real.log (t + v) ≤ Real.log t + Real.log (1 + |v|) := by
    rw [← Real.log_mul (by linarith) (by positivity)]
    exact Real.log_le_log htv h1
  have h3 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 1 + |v|)
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [div_eq_mul_inv, show ((1 : ℝ) / 2)⁻¹ = 2 by norm_num] at h3
  linarith

/-- On the left line `Re(s + w) = 3/4`, `Im w ≥ −t/2`. -/
lemma g_left {ν : ℝ → ℝ} {C₁ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹)
    {C_L T_L : ℝ} (hCL : 0 ≤ C_L)
    (hL : ∀ τ : ℝ, T_L ≤ τ →
      ‖deriv riemannZeta ((3 / 4 : ℝ) + τ * I) / riemannZeta ((3 / 4 : ℝ) + τ * I)‖ ≤
        C_L * Real.log τ)
    {u t X Q : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (ht1 : 1 ≤ t) (htL : T_L ≤ t / 2) (hX : 1 ≤ X)
    (hQ : ‖F (u + t * I)‖ ≤ Q) {v : ℝ} (hv : -(t / 2) ≤ v) :
    ‖g ν (u + t * I) X ((3 / 4 - u : ℝ) + v * I)‖ ≤
      128 * C₁ * X ^ (-(1 / 4) : ℝ) * (C_L * Real.log t + Q + 2 * C_L) *
        (1 + |v|) ^ (-(3 / 2) : ℝ) := by
  set w : ℂ := ((3 / 4 - u : ℝ) : ℂ) + v * I with hw
  have hwre : w.re = 3 / 4 - u := by simp [hw]
  have hwim : w.im = v := by simp [hw]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwre; simp at hwre; linarith
  have hb := g_norm (s := u + t * I) hC₁ (by linarith : (0 : ℝ) < X) hw0 (by rw [hwre]; linarith)
    (by rw [hwre]; linarith)
  have hsw : (u : ℂ) + t * I + w = ((3 / 4 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I := by
    rw [hw]; push_cast; ring
  have hF : ‖F ((u : ℂ) + t * I + w)‖ ≤ C_L * Real.log (t + v) := by
    rw [hsw, F, norm_neg]; exact hL _ (by linarith)
  have hlog := log_add_le ht1 (by linarith : 0 < t + v)
  have hn := inv_norm_sq_le (w := w) (r := 1 / 4) (by norm_num) (by norm_num)
    (by rw [hwre, abs_of_neg (by linarith)]; linarith)
  rw [hwim] at hn
  have hXw : X ^ w.re ≤ X ^ (-(1 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hX (by rw [hwre]; linarith)
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1
  set p : ℝ := 1 + |v| with hp
  have hp1 : 1 ≤ p := by linarith [abs_nonneg v]
  have hp0 : 0 < p := by linarith
  have e1 : p ^ (1 / 2 : ℝ) * p ^ (-2 : ℝ) = p ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add hp0]; norm_num
  have e2 : p ^ (-2 : ℝ) ≤ p ^ (-(3 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)
  have hA : ‖F ((u : ℂ) + t * I + w)‖ + ‖F (u + t * I)‖ ≤
      (C_L * Real.log t + Q) + 2 * C_L * p ^ (1 / 2 : ℝ) := by nlinarith
  have hXp : 0 ≤ X ^ (-(1 / 4) : ℝ) := Real.rpow_nonneg (by linarith) _
  calc ‖g ν (u + t * I) X w‖
      ≤ (‖F ((u : ℂ) + t * I + w)‖ + ‖F (u + t * I)‖) * (2 * C₁ * (‖w‖ ^ 2)⁻¹) * X ^ w.re := hb
    _ ≤ ((C_L * Real.log t + Q) + 2 * C_L * p ^ (1 / 2 : ℝ)) *
          (2 * C₁ * (4 / (1 / 4) ^ 2 * p ^ (-2 : ℝ))) * X ^ (-(1 / 4) : ℝ) := by
        gcongr
    _ = 128 * C₁ * X ^ (-(1 / 4) : ℝ) * ((C_L * Real.log t + Q) * p ^ (-2 : ℝ) +
          2 * C_L * (p ^ (1 / 2 : ℝ) * p ^ (-2 : ℝ))) := by ring
    _ ≤ 128 * C₁ * X ^ (-(1 / 4) : ℝ) * ((C_L * Real.log t + Q) * p ^ (-(3 / 2) : ℝ) +
          2 * C_L * p ^ (-(3 / 2) : ℝ)) := by
        rw [e1]; gcongr
    _ = _ := by ring

/-- On the right line `Re w = 3/2`. -/
lemma g_right {ν : ℝ → ℝ} {C₁ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹)
    {M : ℝ} (hM : ∀ z : ℂ, 2 ≤ z.re → ‖deriv riemannZeta z / riemannZeta z‖ ≤ M)
    {s : ℂ} (hs : 1 ≤ s.re) {X Q : ℝ} (hX : 1 ≤ X) (hQ : ‖F s‖ ≤ Q) (v : ℝ) :
    ‖g ν s X ((3 / 2 : ℝ) + v * I)‖ ≤ 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) *
      (1 + |v|) ^ (-2 : ℝ) := by
  set w : ℂ := ((3 / 2 : ℝ) : ℂ) + v * I with hw
  have hwre : w.re = 3 / 2 := by simp [hw]
  have hwim : w.im = v := by simp [hw]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwre; norm_num at hwre
  have hb := g_norm (s := s) hC₁ (by linarith : (0 : ℝ) < X) hw0 (by rw [hwre]; norm_num)
    (by rw [hwre]; norm_num)
  have hF : ‖F (s + w)‖ ≤ M := by
    rw [F, norm_neg]; exact hM _ (by simp [hwre]; linarith)
  have hn := inv_norm_sq_le (w := w) (r := 1) (by norm_num) le_rfl
    (by rw [hwre]; norm_num)
  rw [hwim] at hn
  rw [hwre] at hb
  have hX0 : 0 ≤ X ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hMQ : ‖F (s + w)‖ + ‖F s‖ ≤ M + Q := add_le_add hF hQ
  calc ‖g ν s X w‖ ≤ (‖F (s + w)‖ + ‖F s‖) * (2 * C₁ * (‖w‖ ^ 2)⁻¹) * X ^ (3 / 2 : ℝ) := hb
    _ ≤ (M + Q) * (2 * C₁ * (4 / 1 ^ 2 * (1 + |v|) ^ (-2 : ℝ))) * X ^ (3 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul hMQ ?_ (by positivity)
          ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hMQ)) hX0
        exact mul_le_mul_of_nonneg_left hn (by positivity)
    _ = _ := by ring

/-- On a horizontal segment `Im w = y`, `3/4 − Re s ≤ Re w ≤ 3/2`. -/
lemma g_horiz {ν : ℝ → ℝ} {C₁ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹)
    {C_S T_S : ℝ}
    (hS : ∀ σ τ : ℝ, 3 / 4 ≤ σ → T_S ≤ τ →
      ‖deriv riemannZeta (σ + τ * I) / riemannZeta (σ + τ * I)‖ ≤ C_S * Real.log τ ^ 9)
    {u t X Q : ℝ} (hu2 : u ≤ 2) (hX : 1 ≤ X) (hQ : ‖F (u + t * I)‖ ≤ Q)
    {x y : ℝ} (hx1 : 3 / 4 - u ≤ x) (hx2 : x ≤ 3 / 2) (hy : y ≠ 0) (hty : T_S ≤ t + y) :
    ‖g ν (u + t * I) X (x + y * I)‖ ≤
      (C_S * Real.log (t + y) ^ 9 + Q) * (2 * C₁ * (y ^ 2)⁻¹) * X ^ (3 / 2 : ℝ) := by
  set w : ℂ := (x : ℂ) + y * I with hw
  have hwre : w.re = x := by simp [hw]
  have hwim : w.im = y := by simp [hw]
  have hw0 : w ≠ 0 := fun h => by rw [h] at hwim; simp at hwim; exact hy hwim.symm
  have hb := g_norm (s := u + t * I) hC₁ (by linarith : (0 : ℝ) < X) hw0 (by rw [hwre]; linarith)
    (by rw [hwre]; linarith)
  have hsw : (u : ℂ) + t * I + w = ((u + x : ℝ) : ℂ) + ((t + y : ℝ) : ℂ) * I := by
    rw [hw]; push_cast; ring
  have hF : ‖F ((u : ℂ) + t * I + w)‖ ≤ C_S * Real.log (t + y) ^ 9 := by
    rw [hsw, F, norm_neg]; exact hS _ _ (by linarith) hty
  have hn : (‖w‖ ^ 2)⁻¹ ≤ (y ^ 2)⁻¹ := by
    have h1 : |y| ≤ ‖w‖ := by rw [← hwim]; exact Complex.abs_im_le_norm w
    have h2 : 0 < y ^ 2 := by positivity
    rw [← sq_abs y]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg y) h1 2)
  have hXw : X ^ w.re ≤ X ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by rw [hwre]; linarith)
  have hA : ‖F ((u : ℂ) + t * I + w)‖ + ‖F (u + t * I)‖ ≤ C_S * Real.log (t + y) ^ 9 + Q :=
    add_le_add hF hQ
  calc ‖g ν (u + t * I) X w‖
      ≤ (‖F ((u : ℂ) + t * I + w)‖ + ‖F (u + t * I)‖) * (2 * C₁ * (‖w‖ ^ 2)⁻¹) * X ^ w.re := hb
    _ ≤ _ := by
        refine mul_le_mul (mul_le_mul hA (mul_le_mul_of_nonneg_left hn (by positivity))
          (by positivity) ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hA)) hXw
          (Real.rpow_nonneg (by linarith) _) ?_
        exact mul_nonneg ((add_nonneg (norm_nonneg _) (norm_nonneg _)).trans hA) (by positivity)

/-! ### 8. Moving the contour -/

lemma integrable_pow_neg {r : ℝ} (hr : 1 < r) :
    MeasureTheory.Integrable (fun v : ℝ => (1 + |v|) ^ (-r)) := by
  have : MeasureTheory.Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-r)) MeasureTheory.volume :=
    integrable_one_add_norm (by simpa using hr)
  simpa [Real.norm_eq_abs] using this

/-- The contour estimate with explicit constants. -/
lemma contour_bound_explicit (hRH : RiemannHypothesis) {ν : ℝ → ℝ} (hν : Continuous ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) {C₁ : ℝ} (hC₁0 : 0 ≤ C₁)
    (hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹)
    {M : ℝ} (hM : ∀ z : ℂ, 2 ≤ z.re → ‖deriv riemannZeta z / riemannZeta z‖ ≤ M)
    {C_L T_L : ℝ} (hCL : 0 ≤ C_L)
    (hL : ∀ τ : ℝ, T_L ≤ τ →
      ‖deriv riemannZeta ((3 / 4 : ℝ) + τ * I) / riemannZeta ((3 / 4 : ℝ) + τ * I)‖ ≤
        C_L * Real.log τ)
    {C_S T_S : ℝ} (hCS0 : 0 ≤ C_S) (hTS1 : 1 ≤ T_S)
    (hS : ∀ σ τ : ℝ, 3 / 4 ≤ σ → T_S ≤ τ →
      ‖deriv riemannZeta (σ + τ * I) / riemannZeta (σ + τ * I)‖ ≤ C_S * Real.log τ ^ 9)
    {u t X Q : ℝ} (hu1 : 1 ≤ u) (hu2 : u ≤ 2) (ht2 : 2 ≤ t) (htL : T_L ≤ t / 2)
    (htS : T_S ≤ t / 2) (hX : 1 ≤ X) (hQ : ‖F (u + t * I)‖ ≤ Q) :
    ‖∫ v : ℝ, g ν (u + t * I) X ((3 / 2 : ℝ) + v * I)‖ ≤
      8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) * (1 + t / 2) ^ (-(1 / 2) : ℝ) *
          (∫ v : ℝ, (1 + |v|) ^ (-(3 / 2) : ℝ)) +
        128 * C₁ * X ^ (-(1 / 4) : ℝ) * (C_L * Real.log t + Q + 2 * C_L) *
          (∫ v : ℝ, (1 + |v|) ^ (-(3 / 2) : ℝ)) +
        3 * ((C_S * Real.log (t / 2) ^ 9 + Q) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
          X ^ (3 / 2 : ℝ)) := by
  set s : ℂ := u + t * I with hs
  set a : ℝ := 3 / 4 - u with ha
  set b : ℝ := 3 / 2 with hb
  set T₁ : ℝ := t / 2 with hT₁
  have hX0 : 0 < X := by linarith
  have hQ0 : 0 ≤ Q := (norm_nonneg _).trans hQ
  have hsre : s.re = u := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  have hsV : s ∈ V := ⟨by rw [hsre]; linarith, fun h => by
    have := congrArg Complex.im h; rw [hsim] at this; simp at this; linarith⟩
  have hdiff : ∀ z : ℂ, s + z ∈ V → DifferentiableAt ℂ (g ν s X) z :=
    fun z hz => g_differentiableAt hRH hν suppν hsV hX0 hz
  have hVof : ∀ z : ℂ, 1 / 2 < (s + z).re → 0 < (s + z).im → s + z ∈ V := by
    intro z h1 h2
    exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
  have hVre : ∀ z : ℂ, 1 / 2 < (s + z).re → (s + z).re ≠ 1 → s + z ∈ V := by
    intro z h1 h2
    exact ⟨h1, fun h => h2 (by rw [h]; simp)⟩
  set I32 : ℝ := ∫ v : ℝ, (1 + |v|) ^ (-(3 / 2) : ℝ) with hI32
  have hint32 := integrable_pow_neg (r := 3 / 2) (by norm_num)
  have hint2 := integrable_pow_neg (r := 2) (by norm_num)
  -- the right line
  set fR : ℝ → ℂ := fun v => g ν s X ((b : ℂ) + v * I) with hfR
  have hfRc : Continuous fR := by
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have hz : s + ((b : ℂ) + v * I) ∈ V := hVre _ (by simp [hsre, hb]; linarith)
      (by simp [hsre, hb]; linarith)
    exact ContinuousAt.comp (g := g ν s X) (f := fun v : ℝ => (b : ℂ) + (v : ℂ) * I)
      (hdiff _ hz).continuousAt (by fun_prop)
  have hRb : ∀ v : ℝ, ‖fR v‖ ≤ 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) * (1 + |v|) ^ (-2 : ℝ) :=
    fun v => g_right hC₁0 hC₁ hM (by rw [hsre]; exact hu1) hX hQ v
  have hfRi : MeasureTheory.Integrable fR := by
    refine (hint2.const_mul (8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ))).mono'
      hfRc.aestronglyMeasurable (MeasureTheory.ae_of_all _ fun v => ?_)
    exact hRb v
  -- the left line
  set fL : ℝ → ℂ := fun v => g ν s X ((a : ℂ) + v * I) with hfL
  set KL : ℝ := 128 * C₁ * X ^ (-(1 / 4) : ℝ) * (C_L * Real.log t + Q + 2 * C_L) with hKL
  have hLb : ∀ v : ℝ, -T₁ ≤ v → ‖fL v‖ ≤ KL * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
    fun v hv => g_left hC₁0 hC₁ hCL hL hu1 hu2 (by linarith) htL hX hQ hv
  have hfLc : ContinuousOn fL (Ioi (-T₁)) := by
    intro v hv
    have hv' : -T₁ < v := hv
    have hz : s + ((a : ℂ) + v * I) ∈ V := hVof _ (by simp [hsre, ha]; norm_num)
      (by simp [hsim]; linarith)
    exact (ContinuousAt.comp (g := g ν s X) (f := fun v : ℝ => (a : ℂ) + (v : ℂ) * I)
      (hdiff _ hz).continuousAt (by fun_prop)).continuousWithinAt
  have hfLi : MeasureTheory.IntegrableOn fL (Ioi (-T₁)) := by
    refine (hint32.const_mul KL).integrableOn.mono' (hfLc.aestronglyMeasurable measurableSet_Ioi)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
        (MeasureTheory.ae_of_all _ fun v hv => hLb v (le_of_lt hv)))
  -- Cauchy on the half-strip
  have hshift := half_shift (f := g ν s X) (a := a) (b := b) (y₀ := -T₁) (by
      simp [ha, hb]; linarith)
    (fun z h1 h2 h3 => hdiff z (hVof z (by simp [hsre]; linarith [show a = 3 / 4 - u from rfl])
      (by simp [hsim]; linarith)))
    hfLi hfRi.integrableOn (by
      -- the top edge tends to 0
      set K : ℝ := (2 * 9 ^ 9 * C_S + Q) * (2 * C₁) * X ^ (3 / 2 : ℝ) * (b - a) with hK
      have hba : 0 < b - a := by simp [ha, hb]; linarith
      have hev : ∀ᶠ T : ℝ in atTop, ‖HIntegral (g ν s X) a b T‖ ≤ K * T⁻¹ := by
        filter_upwards [eventually_ge_atTop (max t 1)] with T hT
        have hTt : t ≤ T := le_trans (le_max_left _ _) hT
        have hT1 : 1 ≤ T := le_trans (le_max_right _ _) hT
        have hT0 : 0 < T := by linarith
        have hXp : 0 ≤ X ^ (3 / 2 : ℝ) := Real.rpow_nonneg hX0.le _
        have hpt : ∀ x ∈ Set.uIoc a b, ‖g ν s X (x + T * I)‖ ≤
            (2 * 9 ^ 9 * C_S + Q) * (2 * C₁) * X ^ (3 / 2 : ℝ) * T⁻¹ := by
          intro x hx
          rw [Set.uIoc_of_le (by linarith : a ≤ b)] at hx
          have hgh := g_horiz hC₁0 hC₁ hS hu2 hX hQ (x := x) (y := T)
            (by linarith [hx.1]) (hx.2.trans_eq hb) (by linarith) (by linarith)
          have hlog : Real.log (t + T) ^ 9 ≤ 9 ^ 9 * (2 * T) :=
            (log_pow_nine_le (by linarith)).trans (by nlinarith)
          refine hgh.trans ?_
          have h1 : C_S * Real.log (t + T) ^ 9 + Q ≤ (2 * 9 ^ 9 * C_S + Q) * T := by
            nlinarith [mul_le_mul_of_nonneg_left hlog hCS0]
          calc (C_S * Real.log (t + T) ^ 9 + Q) * (2 * C₁ * (T ^ 2)⁻¹) * X ^ (3 / 2 : ℝ)
              ≤ ((2 * 9 ^ 9 * C_S + Q) * T) * (2 * C₁ * (T ^ 2)⁻¹) * X ^ (3 / 2 : ℝ) := by
                gcongr
            _ = (2 * 9 ^ 9 * C_S + Q) * (2 * C₁) * X ^ (3 / 2 : ℝ) * T⁻¹ := by
                field_simp
        unfold HIntegral
        refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans (le_of_eq ?_)
        rw [abs_of_pos hba, hK]
        ring
      exact squeeze_zero_norm' hev (by simpa using tendsto_inv_atTop_zero.const_mul K))
  -- split the right line
  have hsplit := intervalIntegral.integral_Iic_add_Ioi (b := -T₁) hfRi.integrableOn
    hfRi.integrableOn
  have heq : ∫ v : ℝ, fR v = (∫ v in Iic (-T₁), fR v) + (∫ v in Ioi (-T₁), fL v) +
      I * HIntegral (g ν s X) a b (-T₁) := by
    rw [← hsplit]
    have : (∫ v in Ioi (-T₁), fR v) = (∫ v in Ioi (-T₁), fL v) +
        I * HIntegral (g ν s X) a b (-T₁) := by
      rw [← hshift]; simp [hfR, hfL]
    rw [this]; ring
  -- the three bounds
  have hT1pos : 0 < 1 + T₁ := by linarith
  have hb1 : ‖∫ v in Iic (-T₁), fR v‖ ≤
      8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) * (1 + T₁) ^ (-(1 / 2) : ℝ) * I32 := by
    set K : ℝ := 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) * (1 + T₁) ^ (-(1 / 2) : ℝ) with hK
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 2 (by norm_num))
    have hK0 : 0 ≤ K := by positivity
    have hpt : ∀ v ∈ Iic (-T₁), ‖fR v‖ ≤ K * (1 + |v|) ^ (-(3 / 2) : ℝ) := by
      intro v hv
      have hv' : T₁ ≤ |v| := by rw [abs_of_neg (by simp at hv; linarith)]; simp at hv; linarith
      have hp0 : 0 < 1 + |v| := by positivity
      have e : (1 + |v|) ^ (-2 : ℝ) = (1 + |v|) ^ (-(1 / 2) : ℝ) * (1 + |v|) ^ (-(3 / 2) : ℝ) := by
        rw [← Real.rpow_add hp0]; norm_num
      have hle : (1 + |v|) ^ (-(1 / 2) : ℝ) ≤ (1 + T₁) ^ (-(1 / 2) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hT1pos (by linarith) (by norm_num)
      refine (hRb v).trans ?_
      rw [e, hK]
      have : 0 ≤ (1 + |v|) ^ (-(3 / 2) : ℝ) := by positivity
      have h8 : 0 ≤ 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) := by positivity
      calc 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) *
            ((1 + |v|) ^ (-(1 / 2) : ℝ) * (1 + |v|) ^ (-(3 / 2) : ℝ))
          ≤ 8 * C₁ * (M + Q) * X ^ (3 / 2 : ℝ) *
            ((1 + T₁) ^ (-(1 / 2) : ℝ) * (1 + |v|) ^ (-(3 / 2) : ℝ)) := by gcongr
        _ = _ := by ring
    calc ‖∫ v in Iic (-T₁), fR v‖ ≤ ∫ v in Iic (-T₁), K * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
          MeasureTheory.norm_integral_le_of_norm_le (hint32.const_mul K).integrableOn
            ((MeasureTheory.ae_restrict_iff' measurableSet_Iic).mpr
              (MeasureTheory.ae_of_all _ hpt))
      _ ≤ ∫ v : ℝ, K * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
          MeasureTheory.setIntegral_le_integral (hint32.const_mul K)
            (MeasureTheory.ae_of_all _ fun v => by positivity)
      _ = K * I32 := by rw [hI32, MeasureTheory.integral_const_mul]
  have hb2 : ‖∫ v in Ioi (-T₁), fL v‖ ≤ KL * I32 := by
    have hKL0 : 0 ≤ KL := by
      have : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
      positivity
    calc ‖∫ v in Ioi (-T₁), fL v‖ ≤ ∫ v in Ioi (-T₁), KL * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
          MeasureTheory.norm_integral_le_of_norm_le (hint32.const_mul KL).integrableOn
            ((MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr
              (MeasureTheory.ae_of_all _ fun v hv => hLb v (le_of_lt hv)))
      _ ≤ ∫ v : ℝ, KL * (1 + |v|) ^ (-(3 / 2) : ℝ) :=
          MeasureTheory.setIntegral_le_integral (hint32.const_mul KL)
            (MeasureTheory.ae_of_all _ fun v => by positivity)
      _ = KL * I32 := by rw [hI32, MeasureTheory.integral_const_mul]
  have hb3 : ‖I * HIntegral (g ν s X) a b (-T₁)‖ ≤
      3 * ((C_S * Real.log (t / 2) ^ 9 + Q) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
          X ^ (3 / 2 : ℝ)) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hpt : ∀ x ∈ Set.uIoc a b, ‖g ν s X (x + (-T₁ : ℝ) * I)‖ ≤
        (C_S * Real.log (t / 2) ^ 9 + Q) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) * X ^ (3 / 2 : ℝ) := by
      intro x hx
      rw [Set.uIoc_of_le (by simp [ha, hb]; linarith)] at hx
      have := g_horiz hC₁0 hC₁ hS hu2 hX hQ (x := x) (y := -T₁) (by linarith [hx.1])
        (hx.2.trans_eq hb) (by linarith) (by linarith)
      rwa [show t + -T₁ = t / 2 by rw [hT₁]; ring] at this
    unfold HIntegral
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
    rw [abs_of_pos (by simp [ha, hb]; linarith), mul_comm]
    have h0 : 0 ≤ (C_S * Real.log (t / 2) ^ 9 + Q) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
        X ^ (3 / 2 : ℝ) := by
      have := (norm_nonneg _).trans (hpt b (by
        rw [Set.uIoc_of_le (by simp [ha, hb]; linarith)]; exact ⟨by simp [ha, hb]; linarith, le_rfl⟩))
      exact this
    exact mul_le_mul_of_nonneg_right (show b - a ≤ 3 by rw [hb, ha]; linarith) h0
  rw [heq]
  calc ‖(∫ v in Iic (-T₁), fR v) + (∫ v in Ioi (-T₁), fL v) + I * HIntegral (g ν s X) a b (-T₁)‖
      ≤ ‖∫ v in Iic (-T₁), fR v‖ + ‖∫ v in Ioi (-T₁), fL v‖ +
          ‖I * HIntegral (g ν s X) a b (-T₁)‖ := norm_add₃_le
    _ ≤ _ := add_le_add (add_le_add hb1 hb2) hb3

/-! ### 9. Under RH, `|ζ'/ζ(u + it)| ≤ E + ∑_{n < 2X} Λ(n) n^{−u}` for `1 ≤ u ≤ 2`, `X = log⁴⁰ t` -/

/-- The bookkeeping: with `L = log t ≥ 1`, `X = L⁴⁰` and `L⁶⁹ ≤ t^{1/2}/2`, the three error terms
of `contour_bound_explicit` are bounded independently of `t`. -/
lemma error_terms_le {C₁ M C_L C_S I32 L t : ℝ} (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M) (hCL : 0 ≤ C_L)
    (hCS : 0 ≤ C_S) (hI : 0 ≤ I32) (hL1 : 1 ≤ L) (ht2 : 2 ≤ t) (hLt : L = Real.log t)
    (hP : L ^ (69 : ℝ) ≤ 1 / 2 * t ^ (1 / 2 : ℝ)) :
    8 * C₁ * (M + C_S * L ^ 9) * (L ^ (40 : ℝ)) ^ (3 / 2 : ℝ) * (1 + t / 2) ^ (-(1 / 2) : ℝ) * I32 +
        128 * C₁ * (L ^ (40 : ℝ)) ^ (-(1 / 4) : ℝ) * (C_L * Real.log t + C_S * L ^ 9 + 2 * C_L) *
          I32 +
        3 * ((C_S * Real.log (t / 2) ^ 9 + C_S * L ^ 9) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
          (L ^ (40 : ℝ)) ^ (3 / 2 : ℝ)) ≤
      8 * C₁ * (M + C_S) * I32 + 128 * C₁ * (3 * C_L + C_S) * I32 + 48 * C₁ * C_S := by
  have hL0 : 0 ≤ L := by linarith
  have ht0 : 0 < t := by linarith
  rw [← hLt]
  have e60 : (L ^ (40 : ℝ)) ^ (3 / 2 : ℝ) = L ^ (60 : ℝ) := by
    rw [← Real.rpow_mul hL0]; norm_num
  have e10 : (L ^ (40 : ℝ)) ^ (-(1 / 4) : ℝ) = L ^ (-10 : ℝ) := by
    rw [← Real.rpow_mul hL0]; norm_num
  have e9 : L ^ 9 = L ^ (9 : ℝ) := by norm_cast
  rw [e60, e10, e9]
  have hLog2 : Real.log (t / 2) ^ 9 ≤ L ^ (9 : ℝ) := by
    rw [← e9, hLt]
    have h1 : 0 ≤ Real.log (t / 2) := Real.log_nonneg (by linarith)
    exact pow_le_pow_left₀ h1 (Real.log_le_log (by linarith) (by linarith)) 9
  have hL60 : L ^ (60 : ℝ) ≤ L ^ (69 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h969 : L ^ (9 : ℝ) * L ^ (60 : ℝ) = L ^ (69 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have hroot : 1 / 2 * t ^ (1 / 2 : ℝ) ≤ (1 + t / 2) ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have : 1 / 2 * t ^ (1 / 2 : ℝ) = (t / 4) ^ (1 / 2 : ℝ) := by
      rw [Real.div_rpow ht0.le (by norm_num), h4]; ring
    rw [this]
    exact Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
  have hpos : 0 < (1 + t / 2) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hneg : (1 + t / 2) ^ (-(1 / 2) : ℝ) = ((1 + t / 2) ^ (1 / 2 : ℝ))⁻¹ :=
    Real.rpow_neg (by linarith) _
  -- term 1
  have hT1 : (M + C_S * L ^ (9 : ℝ)) * L ^ (60 : ℝ) * (1 + t / 2) ^ (-(1 / 2) : ℝ) ≤ M + C_S := by
    rw [hneg, ← div_eq_mul_inv, div_le_iff₀ hpos]
    have h1 : (M + C_S * L ^ (9 : ℝ)) * L ^ (60 : ℝ) ≤ (M + C_S) * L ^ (69 : ℝ) := by
      calc (M + C_S * L ^ (9 : ℝ)) * L ^ (60 : ℝ)
          = M * L ^ (60 : ℝ) + C_S * (L ^ (9 : ℝ) * L ^ (60 : ℝ)) := by ring
        _ = M * L ^ (60 : ℝ) + C_S * L ^ (69 : ℝ) := by rw [h969]
        _ ≤ M * L ^ (69 : ℝ) + C_S * L ^ (69 : ℝ) := by gcongr
        _ = _ := by ring
    have h2 : L ^ (69 : ℝ) ≤ (1 + t / 2) ^ (1 / 2 : ℝ) := hP.trans hroot
    nlinarith [mul_le_mul_of_nonneg_left h2 (add_nonneg hM hCS)]
  -- term 2
  have hT2 : L ^ (-10 : ℝ) * (C_L * L + C_S * L ^ (9 : ℝ) + 2 * C_L) ≤ 3 * C_L + C_S := by
    have a1 : L ^ (-10 : ℝ) * L ≤ 1 := by
      have : L ^ (-10 : ℝ) * L = L ^ (-9 : ℝ) := by
        rw [show L ^ (-9 : ℝ) = L ^ (-10 + 1 : ℝ) by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one]
      rw [this]; exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have a2 : L ^ (-10 : ℝ) * L ^ (9 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have a3 : L ^ (-10 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left a1 hCL, mul_le_mul_of_nonneg_left a2 hCS,
      mul_le_mul_of_nonneg_left a3 hCL]
  -- term 3
  have hT3 : (C_S * Real.log (t / 2) ^ 9 + C_S * L ^ (9 : ℝ)) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
      L ^ (60 : ℝ) ≤ 16 * C₁ * C_S := by
    have hsq : ((-(t / 2)) ^ 2)⁻¹ = 4 / t ^ 2 := by field_simp; ring
    rw [hsq]
    have h1 : C_S * Real.log (t / 2) ^ 9 + C_S * L ^ (9 : ℝ) ≤ 2 * C_S * L ^ (9 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hLog2 hCS]
    have ht12 : t ^ (1 / 2 : ℝ) ≤ t ^ 2 := by
      calc t ^ (1 / 2 : ℝ) ≤ t ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith)
            (by norm_num)
        _ = t ^ 2 := by norm_cast
    have h69 : L ^ (69 : ℝ) ≤ t ^ 2 := by nlinarith [Real.rpow_nonneg ht0.le (1 / 2 : ℝ)]
    have hL9 : 0 ≤ L ^ (9 : ℝ) := Real.rpow_nonneg hL0 _
    have hL60' : 0 ≤ L ^ (60 : ℝ) := Real.rpow_nonneg hL0 _
    calc (C_S * Real.log (t / 2) ^ 9 + C_S * L ^ (9 : ℝ)) * (2 * C₁ * (4 / t ^ 2)) * L ^ (60 : ℝ)
        ≤ (2 * C_S * L ^ (9 : ℝ)) * (2 * C₁ * (4 / t ^ 2)) * L ^ (60 : ℝ) := by gcongr
      _ = 16 * C₁ * C_S * (L ^ (9 : ℝ) * L ^ (60 : ℝ)) / t ^ 2 := by ring
      _ = 16 * C₁ * C_S * L ^ (69 : ℝ) / t ^ 2 := by rw [h969]
      _ ≤ 16 * C₁ * C_S := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left h69 (mul_nonneg hC₁ hCS)]
  have hT1' := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ 8 * C₁ by positivity)
  have hT1'' := mul_le_mul_of_nonneg_right hT1' hI
  have hT2' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT2
    (show 0 ≤ 128 * C₁ by positivity)) hI
  calc _ = 8 * C₁ * ((M + C_S * L ^ (9 : ℝ)) * L ^ (60 : ℝ) * (1 + t / 2) ^ (-(1 / 2) : ℝ)) *
          I32 + 128 * C₁ * (L ^ (-10 : ℝ) * (C_L * L + C_S * L ^ (9 : ℝ) + 2 * C_L)) * I32 +
        3 * ((C_S * Real.log (t / 2) ^ 9 + C_S * L ^ (9 : ℝ)) * (2 * C₁ * ((-(t / 2)) ^ 2)⁻¹) *
          L ^ (60 : ℝ)) := by ring
    _ ≤ 8 * C₁ * (M + C_S) * I32 + 128 * C₁ * (3 * C_L + C_S) * I32 + 3 * (16 * C₁ * C_S) := by
        gcongr
    _ = _ := by ring

/-- **Under RH**, uniformly for `1 ≤ u ≤ 2` and large `t`,
`|ζ'/ζ(u + it)| ≤ E + ∑_{n < ⌈2 log⁴⁰ t⌉} Λ(n) n^{−u}`. -/
theorem logDeriv_le_sum (hRH : RiemannHypothesis) : ∃ E T : ℝ, 0 ≤ E ∧ 8 ≤ T ∧ ∀ u t : ℝ,
    1 ≤ u → u ≤ 2 → T ≤ t →
      ‖deriv riemannZeta (u + t * I) / riemannZeta (u + t * I)‖ ≤
        E + ∑ n ∈ Finset.range ⌈2 * Real.log t ^ (40 : ℝ)⌉₊, Λ n * (n : ℝ) ^ (-u) := by
  obtain ⟨ν, ContDiffν, ν_nonneg', ν_supp, ν_massOne'⟩ := SmoothExistence
  have diffν : ContDiff ℝ 1 ν := ContDiffν.of_le (by simp)
  have νpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have mass_one : ∫ x in Ioi 0, ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  obtain ⟨C₀, C₁, -, hC₁0, hMel⟩ := nu_mellin_bounds diffν ν_supp
  have hC₁ : ∀ z : ℂ, -1 ≤ z.re → z.re ≤ 2 → z ≠ 0 → ‖𝓜 (fun x ↦ (ν x : ℂ)) z‖ ≤ C₁ * ‖z‖⁻¹ :=
    fun z h1 h2 hz => (hMel z h1 h2).2 hz
  obtain ⟨M, hM0, hM⟩ := logDeriv_bound_two
  obtain ⟨C_L, T_L, hCL, hTL, hL⟩ := logDeriv_bound_left hRH
  obtain ⟨C_S, T_S, hCS, hTS, hS⟩ := logDeriv_bound_strip hRH
  set I32 : ℝ := ∫ v : ℝ, (1 + |v|) ^ (-(3 / 2) : ℝ) with hI32
  have hI0 : 0 ≤ I32 := MeasureTheory.integral_nonneg fun v => by positivity
  -- eventually L⁶⁹ ≤ t^{1/2}/2
  have hlo := (isLittleO_log_rpow_rpow_atTop (69 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).def
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hlo
  set E₀ : ℝ := 8 * C₁ * (M + C_S) * I32 + 128 * C₁ * (3 * C_L + C_S) * I32 + 48 * C₁ * C_S
    with hE₀
  have hE₀0 : 0 ≤ E₀ := by positivity
  refine ⟨E₀ / (2 * π), max (max 8 T₀) (2 * max T_L T_S), by positivity,
    le_trans (le_max_left _ _) (le_max_left _ _), fun u t hu1 hu2 ht => ?_⟩
  have ht8 : 8 ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
  have htT₀ : T₀ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
  have htLS : 2 * max T_L T_S ≤ t := le_trans (le_max_right _ _) ht
  have htL : T_L ≤ t / 2 := by linarith [le_max_left T_L T_S]
  have htS : T_S ≤ t / 2 := by linarith [le_max_right T_L T_S]
  have ht0 : 0 < t := by linarith
  set Lg : ℝ := Real.log t with hLt
  have hL2 : 2 ≤ Lg := by
    rw [hLt, Real.le_log_iff_exp_le ht0]
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hL1 : 1 ≤ Lg := by linarith
  set X : ℝ := Lg ^ (40 : ℝ) with hX
  have hX2 : 2 ≤ X := by
    calc (2 : ℝ) ≤ Lg := hL2
      _ = Lg ^ (1 : ℝ) := (Real.rpow_one Lg).symm
      _ ≤ Lg ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hP : Lg ^ (69 : ℝ) ≤ 1 / 2 * t ^ (1 / 2 : ℝ) := by
    have := hT₀ t htT₀
    rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
      abs_of_nonneg (Real.rpow_nonneg ht0.le _)] at this
  set s : ℂ := u + t * I with hs
  have hsre : s.re = u := by simp [hs]
  have hQ : ‖F s‖ ≤ C_S * Lg ^ 9 := by
    rw [F, norm_neg]; exact hS u t (by linarith) (by linarith)
  have hcont := contour_bound_explicit hRH diffν.continuous ν_supp hC₁0 hC₁ hM hCL hL hCS
    (by linarith) hS hu1 hu2 (by linarith) htL htS hX1 hQ
  have hnum := error_terms_le hC₁0 hM0 hCL hCS hI0 hL1 (by linarith) hLt hP
  have hper := perron_F diffν νpos ν_supp mass_one (s := s) (by rw [hsre]; exact hu1) hX2
  set B : ℕ := ⌈2 * X⌉₊ with hB
  set S : ℂ := ∑ n ∈ Finset.range B, (Λ n : ℂ) * (n : ℂ) ^ (-s) * (Smooth1 ν (1 / 2) (n / X) : ℂ)
    with hS'
  have hSb : ‖S‖ ≤ ∑ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-u) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn0 : 0 < n := Nat.pos_of_ne_zero hn
    have hnX : (0 : ℝ) < n / X := div_pos (by exact_mod_cast hn0) hX0
    have hw0 := Smooth1Nonneg νpos hnX (by norm_num : (0 : ℝ) < 1 / 2)
    have hw1 := Smooth1LeOne νpos mass_one (by norm_num : (0 : ℝ) < 1 / 2) hnX
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn0, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, abs_of_nonneg hw0]
    simp only [Complex.neg_re, hsre]
    have : 0 ≤ Λ n * (n : ℝ) ^ (-u) := mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.rpow_nonneg (by positivity) _)
    nlinarith
  have hF : F s = S - 1 / (2 * π) * ∫ v : ℝ, g ν s X ((3 / 2 : ℝ) + v * I) := by
    rw [← hper]; ring
  have hint : ‖1 / (2 * (π : ℂ)) * ∫ v : ℝ, g ν s X ((3 / 2 : ℝ) + v * I)‖ ≤ E₀ / (2 * π) := by
    rw [norm_mul, show ‖1 / (2 * (π : ℂ))‖ = 1 / (2 * π) by
      rw [norm_div, norm_one, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos], div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (hcont.trans hnum) (by positivity)
  have : ‖deriv riemannZeta s / riemannZeta s‖ = ‖F s‖ := by rw [F, norm_neg]
  rw [this, hF]
  calc ‖S - 1 / (2 * (π : ℂ)) * ∫ v : ℝ, g ν s X ((3 / 2 : ℝ) + v * I)‖
      ≤ ‖S‖ + ‖1 / (2 * (π : ℂ)) * ∫ v : ℝ, g ν s X ((3 / 2 : ℝ) + v * I)‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-! ### 10. Littlewood: under RH, `ζ'/ζ(1 + it) = O(log log t)` -/

lemma log_card_le {Lg : ℝ} (hL : 1 ≤ Lg) :
    Real.log (⌈2 * Lg ^ (40 : ℝ)⌉₊ : ℝ) ≤ Real.log 3 + 40 * Real.log Lg := by
  have hX1 : 1 ≤ Lg ^ (40 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hB1 : (1 : ℝ) ≤ ⌈2 * Lg ^ (40 : ℝ)⌉₊ := by
    have := Nat.le_ceil (2 * Lg ^ (40 : ℝ)); linarith
  have hB : (⌈2 * Lg ^ (40 : ℝ)⌉₊ : ℝ) ≤ 3 * Lg ^ (40 : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * Lg ^ (40 : ℝ) by positivity); linarith
  calc Real.log (⌈2 * Lg ^ (40 : ℝ)⌉₊ : ℝ) ≤ Real.log (3 * Lg ^ (40 : ℝ)) :=
        Real.log_le_log (by linarith) hB
    _ = Real.log 3 + 40 * Real.log Lg := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow (by linarith)]

/-- **Littlewood (1912).** Under the Riemann hypothesis, `ζ'/ζ(1 + it) = O(log log t)`. -/
theorem logDeriv_one_line_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      ‖deriv riemannZeta (1 + t * I) / riemannZeta (1 + t * I)‖ ≤
        C * Real.log (Real.log t) := by
  obtain ⟨E, T, hE, hT8, h⟩ := logDeriv_le_sum hRH
  refine ⟨E + Real.log 3 + Real.log 4 + 4 + 40, max T (Real.exp (Real.exp 1)),
    fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have hte : Real.exp (Real.exp 1) ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) hte
  have hLe : Real.exp 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr hte
  have hL1 : 1 ≤ Real.log t := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hLe
  have hLL : 1 ≤ Real.log (Real.log t) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hLe
  have hb := h 1 t le_rfl (by norm_num) htT
  push_cast at hb
  set B : ℕ := ⌈2 * Real.log t ^ (40 : ℝ)⌉₊ with hB
  have hB1 : 1 ≤ B := by
    rw [hB, Nat.one_le_ceil_iff]; positivity
  -- Mertens: ∑_{n ≤ B} Λ(n)/n ≤ log B + log 4 + 4
  have hmert := Zeta23.Cheb.mertensFirst (x := (B : ℝ)) (by exact_mod_cast hB1)
  rw [Nat.floor_natCast] at hmert
  have hsum : ∑ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-1 : ℝ) ≤
      ∑ n ∈ Finset.Ioc 0 B, Λ n / n := by
    have e : ∀ n : ℕ, Λ n * (n : ℝ) ^ (-1 : ℝ) = Λ n / n := fun n => by
      rw [Real.rpow_neg_one, div_eq_mul_inv]
    simp_rw [e]
    calc ∑ n ∈ Finset.range B, Λ n / (n : ℝ) ≤ ∑ n ∈ Finset.Icc 0 B, Λ n / (n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => by simp at hn ⊢; omega)
            (fun n _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
      _ = ∑ n ∈ Finset.Ioc 0 B, Λ n / (n : ℝ) := by
          rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons]; simp
  have hlogB := log_card_le hL1
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h1 : ∑ n ∈ Finset.Ioc 0 B, Λ n / n ≤ Real.log B + Real.log 4 + 4 := by
    have := (abs_le.mp hmert).2; linarith
  calc ‖deriv riemannZeta (1 + t * I) / riemannZeta (1 + t * I)‖
      ≤ E + ∑ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-1 : ℝ) := hb
    _ ≤ E + (Real.log 3 + 40 * Real.log (Real.log t) + Real.log 4 + 4) := by linarith
    _ ≤ (E + Real.log 3 + Real.log 4 + 4 + 40) * Real.log (Real.log t) := by nlinarith

/-! ### 11. Littlewood: under RH, `ζ(1 + it)^{±1} = O(log log t)` -/

/-- `∑_{n < N} Λ(n)/(n log n) ≤ log log N + C` (Mertens). -/
lemma sum_vonMangoldt_div_log_le : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ Finset.range N, Λ n / (n * Real.log n) ≤ Real.log (Real.log N) + C := by
  obtain ⟨Bc, K, hK0, hP⟩ := MertensSecond.sum_inv_prime_explicit
  obtain ⟨D, hD⟩ := MertensSecond.lambda_sub_S_bound
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Bc + K / Real.log 2 + D / Real.log 2, fun N hN => ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have he0 : ∀ n : ℕ, 0 ≤ MertensSecond.e n := by
    intro n; unfold MertensSecond.e
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, sub_self]
    · simp [ArithmeticFunction.vonMangoldt_nonneg]
  have hpt : ∀ n : ℕ, Λ n / (n * Real.log n) ≤
      (if n.Prime then (1 / n : ℝ) else 0) + MertensSecond.e n / n / Real.log 2 := by
    intro n
    by_cases hp : n.Prime
    · have hn1 : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
      have hlog : 0 < Real.log n := Real.log_pos hn1
      have he : MertensSecond.e n = 0 := by
        unfold MertensSecond.e; rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp,
          sub_self]
      rw [if_pos hp, he, ArithmeticFunction.vonMangoldt_apply_prime hp]
      field_simp
      simp
    · have he : MertensSecond.e n = Λ n := by unfold MertensSecond.e; rw [if_neg hp, sub_zero]
      rw [if_neg hp, he, zero_add]
      rcases Nat.lt_or_ge n 2 with hn | hn
      · interval_cases n <;> simp
      · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hlog : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
        rw [div_div]
        exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
          (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hsub : Finset.range N ⊆ Finset.Icc 0 N := fun n hn => by simp at hn ⊢; omega
  have h1 : ∑ n ∈ Finset.range N, (if n.Prime then (1 / n : ℝ) else 0) ≤
      Real.log (Real.log N) + Bc + K / Real.log 2 := by
    have hfl : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
    have := hP N hN2
    rw [hfl, Finset.sum_filter] at this
    have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
    have hK : K / Real.log N ≤ K / Real.log 2 := div_le_div_of_nonneg_left hK0 hl2 hlN
    calc ∑ n ∈ Finset.range N, (if n.Prime then (1 / n : ℝ) else 0)
        ≤ ∑ n ∈ Finset.Icc 0 N, (if n.Prime then (1 / n : ℝ) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by
            split_ifs <;> positivity)
      _ ≤ _ := by linarith [(abs_le.mp this).2]
  have h2 : ∑ n ∈ Finset.range N, MertensSecond.e n / n / Real.log 2 ≤ D / Real.log 2 := by
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hl2.le
    have := hD N hN2
    rw [Nat.floor_natCast] at this
    have hS : MertensSecond.S N = ∑ k ∈ Finset.Icc 0 N, MertensSecond.c k := by
      rw [MertensSecond.S, Nat.floor_natCast]
    have heq : ∑ k ∈ Finset.Icc 0 N, MertensSecond.e k / k =
        (∑ k ∈ Finset.Icc 0 N, Λ k / (k : ℝ)) - MertensSecond.S N := by
      rw [hS, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold MertensSecond.e MertensSecond.c
      split_ifs <;> ring
    calc ∑ n ∈ Finset.range N, MertensSecond.e n / n
        ≤ ∑ k ∈ Finset.Icc 0 N, MertensSecond.e k / k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => div_nonneg (he0 n)
            (by positivity))
      _ ≤ D := by rw [heq]; exact (abs_le.mp this).2
  calc ∑ n ∈ Finset.range N, Λ n / (n * Real.log n)
      ≤ ∑ n ∈ Finset.range N, ((if n.Prime then (1 / n : ℝ) else 0) +
          MertensSecond.e n / n / Real.log 2) := Finset.sum_le_sum fun n _ => hpt n
    _ = _ := Finset.sum_add_distrib
    _ ≤ (Real.log (Real.log N) + Bc + K / Real.log 2) + D / Real.log 2 := add_le_add h1 h2
    _ = _ := by ring

/-- The primitive `P(u) = Eu − ∑ Λ(n) n^{−u}/log n` of `E + ∑ Λ(n) n^{−u}`. -/
lemma hasDerivAt_primitive (E : ℝ) (B : ℕ) (u : ℝ) :
    HasDerivAt (fun u : ℝ => E * u - ∑ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-u) / Real.log n)
      (E + ∑ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-u)) u := by
  have hterm : ∀ n ∈ Finset.range B, HasDerivAt
      (fun u : ℝ => Λ n * (n : ℝ) ^ (-u) / Real.log n) (-(Λ n * (n : ℝ) ^ (-u))) u := by
    intro n _
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hΛ : Λ n = 0 := by interval_cases n <;> simp
      simp only [hΛ, zero_mul, zero_div, neg_zero]
      exact hasDerivAt_const _ _
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hlog : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have h := ((hasDerivAt_neg u).const_rpow hn0).const_mul (Λ n) |>.div_const (Real.log n)
      refine h.congr_deriv ?_
      rw [div_eq_iff hlog]; ring
  have hsum := HasDerivAt.fun_sum hterm
  have := ((hasDerivAt_id' u).const_mul E).fun_sub hsum
  exact this.congr_deriv (by rw [Finset.sum_neg_distrib]; ring)

/-- Monotonicity in `σ`: if `|ζ'/ζ(u + it)| ≤ b(u)` on `[1, 2]` and `P' = b`, then
`|log |ζ(1 + it)| − log |ζ(2 + it)|| ≤ P(2) − P(1)`. -/
lemma log_norm_zeta_sub_le {t : ℝ} (ht : t ≠ 0) {P b : ℝ → ℝ}
    (hP : ∀ u, HasDerivAt P (b u) u)
    (hb : ∀ u ∈ Icc (1 : ℝ) 2,
      ‖deriv riemannZeta (u + t * I) / riemannZeta (u + t * I)‖ ≤ b u) :
    |Real.log ‖riemannZeta (1 + t * I)‖ - Real.log ‖riemannZeta (2 + t * I)‖| ≤ P 2 - P 1 := by
  set p : ℝ → ℂ := fun x => riemannZeta ((x : ℂ) + t * I) with hp
  have hne1 : ∀ x : ℝ, (x : ℂ) + t * I ≠ 1 := by
    intro x h; have := congrArg Complex.im h; simp at this; exact ht this
  have hpne : ∀ x ∈ Icc (1 : ℝ) 2, p x ≠ 0 := fun x hx =>
    riemannZeta_ne_zero_of_one_le_re (by simpa using hx.1)
  have hpd : ∀ x : ℝ, HasDerivAt p (deriv riemannZeta ((x : ℂ) + t * I)) x := by
    intro x
    have h := ((differentiableAt_riemannZeta (hne1 x)).hasDerivAt.comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const (t * I)))
    simp only [mul_one] at h
    exact h.comp_ofReal
  -- the derivative of log ‖p‖
  have hre : ∀ x ∈ Icc (1 : ℝ) 2,
      (2 * inner ℝ (p x) (deriv riemannZeta ((x : ℂ) + t * I))) / ‖p x‖ ^ 2 / 2 =
        (deriv riemannZeta ((x : ℂ) + t * I) / riemannZeta ((x : ℂ) + t * I)).re := by
    intro x hx
    have hpx := hpne x hx
    set z : ℂ := (x : ℂ) + t * I
    have hd : deriv riemannZeta z = p x * (deriv riemannZeta z / riemannZeta z) := by
      have : p x = riemannZeta z := rfl
      rw [this, mul_div_cancel₀ _ (this ▸ hpx)]
    conv_lhs => rw [hd, Complex.inner]
    have e : (p x * (deriv riemannZeta z / riemannZeta z) * (starRingEnd ℂ) (p x)).re
        = ‖p x‖ ^ 2 * (deriv riemannZeta z / riemannZeta z).re := by
      rw [mul_comm (p x) (deriv riemannZeta z / riemannZeta z), mul_assoc, Complex.mul_conj,
        Complex.re_mul_ofReal, mul_comm, Complex.sq_norm]
    rw [e]
    have hn : 0 < ‖p x‖ ^ 2 := by have := norm_pos_iff.mpr hpx; positivity
    generalize (deriv riemannZeta z / riemannZeta z).re = r
    field_simp
  have hlog : ∀ x ∈ Icc (1 : ℝ) 2, HasDerivAt (fun x => Real.log (‖p x‖ ^ 2) / 2)
      ((deriv riemannZeta ((x : ℂ) + t * I) / riemannZeta ((x : ℂ) + t * I)).re) x := by
    intro x hx
    have hsq := (hpd x).norm_sq
    have hl := hsq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hpne x hx)))
    rw [← hre x hx]
    exact hl.div_const 2
  have hreb : ∀ x ∈ Icc (1 : ℝ) 2,
      |(deriv riemannZeta ((x : ℂ) + t * I) / riemannZeta ((x : ℂ) + t * I)).re| ≤ b x :=
    fun x hx => (Complex.abs_re_le_norm _).trans (hb x hx)
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Icc (1 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  -- φ₊ = log ‖p‖ + P is monotone, φ₋ = log ‖p‖ − P is antitone
  have hmono : MonotoneOn (fun x => Real.log (‖p x‖ ^ 2) / 2 + P x) (Icc (1 : ℝ) 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => ((hlog x hx).fun_add (hP x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hlog x (Ioo_subset_Icc_self hx)).fun_add (hP x)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [((hlog x (Ioo_subset_Icc_self hx)).fun_add (hP x)).deriv]
      have := hreb x (Ioo_subset_Icc_self hx)
      linarith [(abs_le.mp this).1]
  have hanti : AntitoneOn (fun x => Real.log (‖p x‖ ^ 2) / 2 - P x) (Icc (1 : ℝ) 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => ((hlog x hx).fun_sub (hP x)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hlog x (Ioo_subset_Icc_self hx)).fun_sub (hP x)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [((hlog x (Ioo_subset_Icc_self hx)).fun_sub (hP x)).deriv]
      have := hreb x (Ioo_subset_Icc_self hx)
      linarith [(abs_le.mp this).2]
  have hm := hmono h1 h2 (by norm_num)
  have ha := hanti h1 h2 (by norm_num)
  simp only [Real.log_pow] at hm ha
  have hp1 : p 1 = riemannZeta (1 + t * I) := by simp [hp]
  have hp2 : p 2 = riemannZeta (2 + t * I) := by simp [hp]
  rw [hp1, hp2] at hm ha
  push_cast at hm ha
  rw [abs_le]; constructor <;> linarith

/-- **Littlewood (1912).** Under the Riemann hypothesis, `ζ(1 + it) = O(log log t)` and
`1/ζ(1 + it) = O(log log t)`. -/
theorem zeta_one_line_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ t →
      ‖riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log t) ∧
        ‖riemannZeta (1 + t * I)‖⁻¹ ≤ C * Real.log (Real.log t) := by
  obtain ⟨E, T, hE, hT8, h⟩ := logDeriv_le_sum hRH
  obtain ⟨C_P, hCP⟩ := sum_vonMangoldt_div_log_le
  set K : ℝ := Real.log 3 + E + C_P + Real.log 41 with hK
  refine ⟨Real.exp K, max T (Real.exp (Real.exp 3)), fun t ht => ?_⟩
  have htT : T ≤ t := le_trans (le_max_left _ _) ht
  have hte : Real.exp (Real.exp 3) ≤ t := le_trans (le_max_right _ _) ht
  have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) hte
  set Lg : ℝ := Real.log t with hLg
  have hLe : Real.exp 3 ≤ Lg := (Real.le_log_iff_exp_le ht0).mpr hte
  have hL3 : 3 ≤ Real.log Lg :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 3) hLe)).mpr hLe
  have hL1 : 1 ≤ Lg := le_trans (by linarith [Real.add_one_le_exp (3 : ℝ)]) hLe
  set B : ℕ := ⌈2 * Lg ^ (40 : ℝ)⌉₊ with hB
  have hB2 : 2 ≤ B := by
    have : 1 ≤ Lg ^ (40 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have h2 : (2 : ℝ) ≤ B := le_trans (by linarith) (Nat.le_ceil (2 * Lg ^ (40 : ℝ)))
    exact_mod_cast h2
  -- the primitive and the bound on [1, 2]
  set P : ℝ → ℝ := fun u => E * u - ∑ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-u) / Real.log n
    with hP
  have hdiff := log_norm_zeta_sub_le (t := t) (by linarith) (P := P)
    (b := fun u => E + ∑ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-u))
    (fun u => hasDerivAt_primitive E B u) (fun u hu => h u t hu.1 hu.2 htT)
  have hP21 : P 2 - P 1 ≤ E + ∑ n ∈ Finset.range B, Λ n / (n * Real.log n) := by
    simp only [hP]
    have : ∀ n ∈ Finset.range B, Λ n * (n : ℝ) ^ (-(1 : ℝ)) / Real.log n -
        Λ n * (n : ℝ) ^ (-(2 : ℝ)) / Real.log n ≤ Λ n / (n * Real.log n) := by
      intro n _
      have h0 : 0 ≤ Λ n * (n : ℝ) ^ (-(2 : ℝ)) / Real.log n := by
        rcases Nat.lt_or_ge n 1 with hn | hn
        · interval_cases n; simp
        · exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
            (Real.rpow_nonneg (by positivity) _)) (Real.log_nonneg (by exact_mod_cast hn))
      have e : Λ n * (n : ℝ) ^ (-(1 : ℝ)) / Real.log n = Λ n / (n * Real.log n) := by
        rw [Real.rpow_neg_one]; field_simp
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib] at hs
    linarith
  have hlogB : Real.log (Real.log B) ≤ Real.log 41 + Real.log (Real.log Lg) := by
    have h1 := log_card_le hL1
    rw [← hB] at h1
    have hB1 : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
    have hl3 : Real.log 3 ≤ Real.log Lg := by
      have : Real.log 3 < 3 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
      linarith
    calc Real.log (Real.log B) ≤ Real.log (41 * Real.log Lg) :=
          Real.log_le_log (Real.log_pos hB1) (by linarith)
      _ = Real.log 41 + Real.log (Real.log Lg) := Real.log_mul (by norm_num) (by linarith)
  have hsum := hCP B hB2
  have hz2lo : 1 / 3 ≤ ‖riemannZeta (2 + t * I)‖ := RHLindelof.norm_zeta_ge (by simp)
  have hz2hi : ‖riemannZeta (2 + t * I)‖ ≤ 2 := by
    have h1 := RHLindelof.norm_zeta_sub_one_le (s := 2 + t * I) (by simp)
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h2 := norm_le_norm_sub_add (riemannZeta (2 + t * I)) 1
    rw [norm_one] at h2
    linarith
  have hl2 : |Real.log ‖riemannZeta (2 + t * I)‖| ≤ Real.log 3 := by
    rw [abs_le]; constructor
    · have := Real.log_le_log (by norm_num) hz2lo
      rw [one_div, Real.log_inv] at this; linarith
    · exact (Real.log_le_log (by linarith) hz2hi).trans
        (Real.log_le_log (by norm_num) (by norm_num))
  have hmain : |Real.log ‖riemannZeta (1 + t * I)‖| ≤ K + Real.log (Real.log Lg) := by
    have := abs_sub_abs_le_abs_sub (Real.log ‖riemannZeta (1 + t * I)‖)
      (Real.log ‖riemannZeta (2 + t * I)‖)
    rw [hK]; linarith
  have hz1 : riemannZeta (1 + t * I) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp)
  have hn1 : 0 < ‖riemannZeta (1 + t * I)‖ := norm_pos_iff.mpr hz1
  have hLL : 0 < Real.log Lg := by linarith
  have hexp : Real.exp (K + Real.log (Real.log Lg)) = Real.exp K * Real.log (Real.log t) := by
    rw [Real.exp_add, Real.exp_log hLL]
  constructor
  · calc ‖riemannZeta (1 + t * I)‖ = Real.exp (Real.log ‖riemannZeta (1 + t * I)‖) :=
          (Real.exp_log hn1).symm
      _ ≤ Real.exp (K + Real.log (Real.log Lg)) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans hmain)
      _ = _ := hexp
  · calc ‖riemannZeta (1 + t * I)‖⁻¹ = Real.exp (-Real.log ‖riemannZeta (1 + t * I)‖) := by
          rw [Real.exp_neg, Real.exp_log hn1]
      _ ≤ Real.exp (K + Real.log (Real.log Lg)) :=
          Real.exp_le_exp.mpr ((neg_le_abs _).trans hmain)
      _ = _ := hexp

/-! ### 12. Both signs of `t` -/

lemma conj_one_add (t : ℝ) :
    (starRingEnd ℂ) ((1 : ℂ) + ((-t : ℝ) : ℂ) * I) = (1 : ℂ) + (t : ℂ) * I := by
  apply Complex.ext <;> simp

/-- **Littlewood (1912).** Under RH, `ζ(1 + it)` and `1/ζ(1 + it)` are `O(log log |t|)`. -/
theorem zeta_one_line_abs_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ |t| →
      ‖riemannZeta (1 + t * I)‖ ≤ C * Real.log (Real.log |t|) ∧
        ‖riemannZeta (1 + t * I)‖⁻¹ ≤ C * Real.log (Real.log |t|) := by
  obtain ⟨C, T, h⟩ := zeta_one_line_of_riemannHypothesis hRH
  refine ⟨C, T, fun t ht => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact h t ht
  · rw [abs_of_neg h0] at ht ⊢
    rw [← conj_one_add t, riemannZeta_conj, Complex.norm_conj]
    exact h (-t) ht

/-- **Littlewood (1912).** Under RH, `ζ'/ζ(1 + it) = O(log log |t|)`. -/
theorem logDeriv_one_line_abs_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C T : ℝ, ∀ t : ℝ, T ≤ |t| →
      ‖deriv riemannZeta (1 + t * I) / riemannZeta (1 + t * I)‖ ≤
        C * Real.log (Real.log |t|) := by
  obtain ⟨C, T, h⟩ := logDeriv_one_line_of_riemannHypothesis hRH
  refine ⟨C, T, fun t ht => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact h t ht
  · rw [abs_of_neg h0] at ht ⊢
    rw [← conj_one_add t, deriv_riemannZeta_conj, riemannZeta_conj, ← map_div₀,
      Complex.norm_conj]
    exact h (-t) ht

end LeanClassics.LittlewoodOne
