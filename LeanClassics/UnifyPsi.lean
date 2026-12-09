/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyPsi.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
# von Koch, θ, π and ψ₁ on every line: Θ ≤ b ⇔ ψ(x) = x + O(x^{b+ε}) and its relatives

For every real b, "ζ has no zero with Re s > b" (`ZeroFreeRight b`, i.e. Θ ≤ b) is equivalent to each of
* `zeroFreeRight_iff_psi_bound`: ψ(x) − x = O(x^{b+ε}) for every ε > 0;
* `zeroFreeRight_iff_theta_bound`: θ(x) − x = O(x^{b+ε});
* `zeroFreeRight_iff_primeCounting_bound`: π(x) − Li(x) = O(x^{b+ε}), Li(x) = ∫₂ˣ dt/log t;
* `zeroFreeRight_iff_psi1_bound`: ψ₁(x) − x²/2 = O(x^{b+1+ε}), ψ₁(x) = ∑_{n ≤ x} Λ(n)(x − n).
At b = 1/2 these are von Koch's criterion and its θ, π and ψ₁ forms (`VonKoch`, `PiCriterion`, `PsiOne`);
`UnifyMaster` re-derives each from the master statement and checks it `rfl`-identical to the library's.

Proof. (⇒) `UnifyPsiSmooth` for 1/2 ≤ b < 1; for b ≥ 1, ψ(x) − x = O(x) (Chebyshev); b < 1/2 is vacuous
(`Abscissa.half_le_of_zeroFreeRight`). (⇐) `PsiCriterion`'s argument with 1/2 replaced by b: the bound makes
s·𝓜f(−s) a continuation of −ζ'/ζ − ζ to Re s > b, and a zero of ζ there would give (s − 1)h' = h·k with the
order of the left side one less than the right; b < 0 by `UnifySeries.zeroFreeRight_of_mono`.
θ: ψ − θ = O(√x) (Mathlib) for b ≥ 1/2; for b < 1/2 a θ-bound is impossible, since θ ≤ ψ and
ψ(n) − n < −c n^e infinitely often for every e < 1/2 (Landau, `PsiOmegaPM`). π: `PiCriterion`'s two Abel
summations with the exponent left free. ψ₁: `PsiOne`'s two directions with the exponent left free.
-/
import LeanClassics.UnifyPsiSmooth
import LeanClassics.UnifySeries
import LeanClassics.PiCriterion
import LeanClassics.PsiOmegaPM
import LeanClassics.PsiOne

open Complex Real Set Filter Topology Asymptotics
open scoped Interval
open LeanClassics.RHLindelof LeanClassics.SBMGen LeanClassics.Abscissa

noncomputable section

namespace LeanClassics.UnifyPsi

variable {b : ℝ}

/-! ### 4. The converse on every line (`PsiCriterion` with 1/2 replaced by b) -/

section converse
open LeanClassics.Psi ArithmeticFunction
open scoped LSeries.notation

variable (hψ : ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (b + ε))
include hψ

lemma A_isBigO_b {r : ℝ} (hr : b < r) : (fun n : ℕ => A n) =O[atTop] fun n : ℕ => (n : ℝ) ^ r := by
  have hO := hψ (r - b) (by linarith)
  rw [show b + (r - b) = r by ring] at hO
  have h := hO.comp_tendsto tendsto_natCast_atTop_atTop
  simp only [A_eq]
  exact isBigO_ofReal_left.mpr h

lemma f_isBigO_b {r : ℝ} (hr : b < r) (hr0 : 0 ≤ r) : f =O[atTop] fun t : ℝ => t ^ r := by
  have h1 : (fun t : ℝ => A ⌊t⌋₊) =O[atTop] fun t : ℝ => t ^ r :=
    ((A_isBigO_b hψ hr).comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow hr0 (eventually_ge_atTop 0)
  refine (IsBigO.of_bound 1 ?_).trans h1
  filter_upwards [eventually_gt_atTop 1] with t ht
  simp [f, Set.indicator_of_mem (show t ∈ Set.Ioi (1:ℝ) from ht)]

lemma g_differentiableAt_b (hb0 : 0 ≤ b) {s : ℂ} (hs : b < s.re) : DifferentiableAt ℂ g s := by
  have hm : DifferentiableAt ℂ (mellin f) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -((s.re + b) / 2)) (b := -s.re - 1)
      f_locallyIntegrableOn ?_ ?_ (f_bot _) ?_
    · simpa using f_isBigO_b hψ (r := (s.re + b) / 2) (by linarith) (by linarith)
    · simp; linarith
    · simp
  exact differentiableAt_id.mul (hm.comp s differentiableAt_id.neg)

lemma g_eq_LSeries_b (hb1 : b < 1) {s : ℂ} (hs : 1 < s.re) : g s = L a s := by
  have hO : (fun n ↦ ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) :=
    A_isBigO_b hψ hb1
  have hS : LSeriesSummable a s :=
    (LSeriesSummable_vonMangoldt hs).sub (LSeriesSummable_one_iff.mpr hs)
  rw [LSeries_eq_mul_integral _ zero_le_one hs hS hO, g, mellin]
  congr 1
  rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioi 1)
    measurableSet_Ioi (Set.Ioi_subset_Ioi zero_le_one)]
  · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [f, Set.indicator_of_mem ht, one_mul, smul_eq_mul, A]
    rw [mul_comm]; congr 1; ring_nf
  · intro t ht
    have : t ∉ Set.Ioi (1 : ℝ) := ht.2
    simp [f, Set.indicator_of_notMem this]

/-- Under the hypothesis (0 ≤ b < 1), ζ has no zeros with Re s > b. -/
theorem zeroFreeRight_of_psi_bound_aux (hb0 : 0 ≤ b) (hb1 : b < 1) : ZeroFreeRight b := by
  intro s hz
  by_contra hlt
  push Not at hlt
  have hs := hlt
  have hs1 : s ≠ 1 := by rintro rfl; exact riemannZeta_one_ne_zero hz
  set h := riemannZeta₁ with hh
  set U : Set ℂ := {z | b < z.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt _
  have hgA : AnalyticOnNhd ℂ g U :=
    DifferentiableOn.analyticOnNhd (f := g)
      (fun z hz => (g_differentiableAt_b hψ hb0 hz).differentiableWithinAt) hUo
  have hhA : ∀ z, AnalyticAt ℂ h z := fun z => differentiable_riemannZeta₁.analyticAt z
  have hh'A : ∀ z, AnalyticAt ℂ (deriv h) z := fun z => (hhA z).deriv
  set Φ : ℂ → ℂ := fun z =>
    (z - 1) * deriv h z - h z + (z - 1) * h z * g z + h z ^ 2 with hΦ
  have hΦA : AnalyticOnNhd ℂ Φ U := fun z hz =>
    ((((analyticAt_id.sub analyticAt_const).mul (hh'A z)).sub (hhA z)).add
      (((analyticAt_id.sub analyticAt_const).mul (hhA z)).mul (hgA z hz))).add ((hhA z).pow 2)
  have hΦ0 : Φ =ᶠ[nhds 2] 0 := by
    have : {z : ℂ | 1 < z.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hζ : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
    have hg := g_eq_LSeries_b hψ hb1 hz
    rw [LSeries_a hz] at hg
    have hhz : h z = (z - 1) * riemannZeta z := by
      show riemannZeta₁ z = _
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp
    have hd := deriv_riemannZeta_eq hz1
    have key1 : (z - 1) * deriv h z - h z = (z - 1) ^ 2 * deriv riemannZeta z := by
      rw [hd]; field_simp; rfl
    have key2 : riemannZeta z * g z = -deriv riemannZeta z - riemannZeta z ^ 2 := by
      rw [hg]; field_simp
    simp only [hΦ, Pi.zero_apply]
    linear_combination key1 + (z - 1) ^ 2 * key2 + ((z - 1) * g z + h z + (z - 1) * riemannZeta z) * hhz
  have hEq := hΦA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hUc.isPreconnected (show (2:ℂ) ∈ U by simp [hU]; linarith) hΦ0
  have hρ : h s = 0 := by
    rw [riemannZeta_eq_inv_sub_mul hs1] at hz
    simpa [sub_ne_zero.mpr hs1] using hz
  set k : ℂ → ℂ := fun z => 1 - (z - 1) * g z - h z with hk
  have hloc : (fun z => (z - 1)) * deriv h =ᶠ[nhds s] h * k := by
    filter_upwards [hUo.mem_nhds hs] with z hz
    have := hEq hz
    simp only [hΦ, Pi.zero_apply] at this
    simp only [Pi.mul_apply, hk]
    linear_combination this
  have hkA : AnalyticAt ℂ k s :=
    (analyticAt_const.sub ((analyticAt_id.sub analyticAt_const).mul (hgA s hs))).sub (hhA s)
  have hlinA : AnalyticAt ℂ (fun z : ℂ => z - 1) s := by fun_prop
  have hord := analyticOrderAt_congr hloc
  rw [analyticOrderAt_mul hlinA (hh'A s),
    analyticOrderAt_mul (hhA s) hkA] at hord
  have hlin : analyticOrderAt (fun z : ℂ => z - 1) s = 0 :=
    hlinA.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hs1)
  rw [hlin, zero_add] at hord
  have hder := (hhA s).analyticOrderAt_deriv_add_one
  simp only [hρ, sub_zero] at hder
  have hfin : analyticOrderAt h s ≠ ⊤ := by
    refine (AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (x := 1) (U := Set.univ)
      (fun z _ => hhA z) isPreconnected_univ trivial trivial ?_)
    rw [(hhA 1).analyticOrderAt_eq_zero.mpr (by simp [hh])]
    simp
  have hfin' : analyticOrderAt (deriv h) s ≠ ⊤ := by
    intro htop; rw [htop] at hder; simp at hder; exact hfin hder.symm
  have : analyticOrderAt (deriv h) s + 1 ≤ analyticOrderAt (deriv h) s := by
    calc analyticOrderAt (deriv h) s + 1 = analyticOrderAt h s := hder
      _ ≤ analyticOrderAt h s + analyticOrderAt k s := le_self_add
      _ = analyticOrderAt (deriv h) s := hord.symm
  exact absurd this (not_le.mpr (ENat.lt_add_one_iff hfin' |>.mpr le_rfl))

end converse

/-- `ψ(x) = x + O(x^{b+ε})` for every `ε > 0` implies that ζ has no zero with Re s > b, for every real `b`. -/
theorem zeroFreeRight_of_psi_bound
    (hψ : ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (b + ε)) :
    ZeroFreeRight b := by
  refine UnifySeries.zeroFreeRight_of_mono (X := fun b => ∀ ε > 0,
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (b + ε)) ?_
    (fun b hb0 hb1 h => zeroFreeRight_of_psi_bound_aux h hb0 hb1) hψ
  intro b b' hbb' h ε hε
  refine (h ε hε).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-- Unconditionally `ψ(x) − x = O(x)`, so the bound holds on every line `b ≥ 1`. -/
lemma psi_sub_isBigO_self : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x := by
  refine IsBigO.of_bound (Real.log 4 + 5) ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  have h1 := Chebyshev.psi_le_const_mul_self hx
  have h0 := Chebyshev.psi_nonneg x
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hx, abs_le]
  constructor <;> nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]

/-- **von Koch on every line:** for every real `b`,
`ζ has no zero with Re s > b  ⇔  ψ(x) = x + O(x^{b+ε}) for every ε > 0`, i.e. `Θ = sup Re ρ` is the growth exponent
of `ψ(x) − x`. At `b = 1/2` this is von Koch's criterion `VonKoch.riemannHypothesis_iff_psi_bound`. -/
theorem zeroFreeRight_iff_psi_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop]
      fun x : ℝ => x ^ (b + ε) := by
  refine ⟨fun hH => ?_, zeroFreeRight_of_psi_bound⟩
  have hb₀ := half_le_of_zeroFreeRight hH
  rcases lt_or_ge b 1 with hb₁ | hb₁
  · exact psi_bound_of_zeroFreeRight_lt_one hH hb₀ hb₁
  intro ε hε
  refine psi_sub_isBigO_self.trans (IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ (b + ε) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)

/-! ### 5. θ and π on every line -/

section primes
open MeasureTheory LeanClassics.PiCriterion

/-- The exponent `b` of a θ-bound is at least `1/2` (Landau's `ψ(x) − x = Ω₋(x^θ)`, `θ < 1/2`, and `θ ≤ ψ`). -/
lemma half_le_of_theta_bound (h : ∀ ε > 0, (fun x : ℝ => Chebyshev.theta x - x) =O[atTop]
    fun x : ℝ => x ^ (b + ε)) : 1 / 2 ≤ b := by
  by_contra hb
  push Not at hb
  set ε : ℝ := (1 / 2 - b) / 2 with hε
  have hε0 : 0 < ε := by linarith
  set e : ℝ := max (b + ε) 0 with he
  have he0 : 0 ≤ e := le_max_right _ _
  have he1 : e < 1 / 2 := max_lt (by linarith) (by norm_num)
  have hO : (fun n : ℕ => Chebyshev.theta n - n) =O[atTop] fun n : ℕ => (n : ℝ) ^ e := by
    refine ((h ε hε0).comp_tendsto tendsto_natCast_atTop_atTop).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [Function.comp, one_mul]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _)
  obtain ⟨C, hC⟩ := hO.bound
  have hfr := (PsiOmegaPM.psi_sub_omega_pm he0 he1 C).2
  have hev := hC.and (eventually_ge_atTop 1)
  obtain ⟨n, hn3, hn2, hn1⟩ := (hfr.and_eventually hev).exists
  have hth := Chebyshev.theta_le_psi (n : ℝ)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hn2
  have := neg_abs_le (Chebyshev.theta n - n)
  linarith

/-- Mathlib's `ψ − θ = O(√x)` is `O(x^{b+ε})` once `b ≥ 1/2`. -/
lemma psi_sub_theta_isBigO (hb : 1 / 2 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => Chebyshev.psi x - Chebyshev.theta x) =O[atTop] fun x : ℝ => x ^ (b + ε) := by
  refine Chebyshev.isBigO_psi_sub_theta_sqrt.trans ((sqrt_isBigO (ε := b - 1 / 2 + ε) (by linarith)).trans ?_)
  rw [show (1 : ℝ) / 2 + (b - 1 / 2 + ε) = b + ε by ring]
  exact isBigO_refl _ _

/-- **θ on every line:** `ζ has no zero with Re s > b ⇔ θ(x) = x + O(x^{b+ε}) for every ε > 0`, every real `b`. -/
theorem zeroFreeRight_iff_theta_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε > 0, (fun x : ℝ => Chebyshev.theta x - x) =O[atTop]
      fun x : ℝ => x ^ (b + ε) := by
  constructor
  · intro hH ε hε
    have hb := half_le_of_zeroFreeRight hH
    have h := ((zeroFreeRight_iff_psi_bound b).mp hH ε hε).sub (psi_sub_theta_isBigO hb hε)
    refine h.congr_left fun x => ?_
    ring
  · intro h
    have hb := half_le_of_theta_bound h
    refine (zeroFreeRight_iff_psi_bound b).mpr fun ε hε => ?_
    have := (h ε hε).add (psi_sub_theta_isBigO hb hε)
    refine this.congr_left fun x => ?_
    ring


/-- `θ(x) − x = O(x^r)` ⇒ `π(x) − Li(x) = O(x^r)` for any `r > 0` (`PiCriterion`'s forward proof, exponent free). -/
lemma pi_bound_of_theta_bound {r : ℝ} (hr0 : 0 < r)
    (hθ : (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ r) :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ r := by
  obtain ⟨C, hC0, hC⟩ := global_bound (f := fun x => Chebyshev.theta x - x) hr0.le
    hθ (fun T => ⟨Chebyshev.theta T + T, fun t ht => by
      have h1 := Chebyshev.theta_mono ht.2
      have h2 := Chebyshev.theta_nonneg t
      have h3 := Chebyshev.theta_nonneg T
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]⟩)
  set l2 := Real.log 2 with hl2
  have hl20 : 0 < l2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound (C / l2 + C / l2 ^ 2 / r + 2 / l2) ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Real.norm_eq_abs, norm_rpow x r (by linarith)]
  have hx0 : 0 < x := by linarith
  have hxr : 1 ≤ x ^ r := Real.one_le_rpow (by linarith) hr0.le
  have hlx : l2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hθi : IntervalIntegrable (fun t => Chebyshev.theta t / (t * Real.log t ^ 2)) volume 2 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      (Chebyshev.integrableOn_theta_div_id_mul_log_sq x)
  have hi2 := Chebyshev.intervalIntegrable_one_div_log_sq (a := 2) (b := x) (by norm_num) (by linarith)
  have hid : (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t
      = (Chebyshev.theta x - x) / Real.log x
        + (∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2))
        + 2 / l2 := by
    rw [Chebyshev.primeCounting_eq_theta_div_log_add_integral hx, Li_eq hx,
      intervalIntegral.integral_sub hθi hi2, sub_div]
    ring
  rw [hid]
  refine (abs_add3_le _ _ _).trans ?_
  have hA : |(Chebyshev.theta x - x) / Real.log x| ≤ C / l2 * x ^ r := by
    rw [abs_div, abs_of_pos (hl20.trans_le hlx)]
    calc |Chebyshev.theta x - x| / Real.log x ≤ C * x ^ r / l2 :=
          div_le_div₀ (by positivity) (hC x hx) hl20 hlx
      _ = C / l2 * x ^ r := by ring
  have hB : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2)|
      ≤ C / l2 ^ 2 / r * x ^ r := by
    have := integral_bound (C := C / l2 ^ 2) (r := r - 1) (by linarith) (by positivity) hx
      (hθi.sub hi2) (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        have hlt : l2 ≤ Real.log t := Real.log_le_log (by norm_num) ht.1
        have hlt0 : 0 < Real.log t := hl20.trans_le hlt
        have e : Chebyshev.theta t / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2
            = (Chebyshev.theta t - t) / (t * Real.log t ^ 2) := by field_simp
        rw [e, abs_div, abs_of_pos (show 0 < t * Real.log t ^ 2 by positivity),
          Real.rpow_sub_one ht0.ne']
        calc |Chebyshev.theta t - t| / (t * Real.log t ^ 2) ≤ C * t ^ r / (t * l2 ^ 2) :=
              div_le_div₀ (by positivity) (hC t ht.1) (by positivity)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl20.le hlt 2) ht0.le)
          _ = C / l2 ^ 2 * (t ^ r / t) := by field_simp)
    rwa [sub_add_cancel] at this
  have hC2 : |2 / l2| ≤ 2 / l2 * x ^ r := by
    rw [abs_of_pos (by positivity)]; exact le_mul_of_one_le_right (by positivity) hxr
  have e : (C / l2 + C / l2 ^ 2 / r + 2 / l2) * x ^ r
      = C / l2 * x ^ r + C / l2 ^ 2 / r * x ^ r + 2 / l2 * x ^ r := by ring
  rw [e]; linarith


/-- `π(x) − Li(x) = O(x^r)` ⇒ `θ(x) − x = O(x^{r+δ})` for `r, δ > 0` (`PiCriterion`'s converse, exponent free). -/
lemma theta_bound_of_pi_bound {r δ : ℝ} (hr0 : 0 < r) (hδ0 : 0 < δ)
    (h : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
      =O[atTop] fun x : ℝ => x ^ r) :
    (fun x : ℝ => Chebyshev.theta x - x) =O[atTop] fun x : ℝ => x ^ (r + δ) := by
  set Li := fun x : ℝ => ∫ t in (2 : ℝ)..x, 1 / Real.log t with hLi
  obtain ⟨C, hC0, hC⟩ := global_bound (f := fun x => (Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x) hr0.le
    h (fun T => ⟨(Nat.primeCounting ⌊T⌋₊ : ℝ) + Li T, fun t ht => by
      have h1 := monotone_primeCounting_floor ht.2
      have h2 : (0 : ℝ) ≤ Nat.primeCounting ⌊t⌋₊ := Nat.cast_nonneg _
      have h3 := Li_nonneg ht.1
      have h4 := Li_mono ht.1 ht.2
      simp only [hLi] at h1 h2 h3 h4 ⊢
      rw [abs_le]; constructor <;> linarith⟩)
  refine IsBigO.of_bound (C / δ + C / r + 2) ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Real.norm_eq_abs, norm_rpow x _ (by linarith)]
  have hx0 : 0 < x := by linarith
  have hxe : 1 ≤ x ^ (r + δ) := Real.one_le_rpow (by linarith) (by positivity)
  have hsplit : x ^ (r + δ) = x ^ r * x ^ δ := by
    rw [← Real.rpow_add hx0]
  have hπi : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) volume 2 x := by
    have := monotone_primeCounting_floor.intervalIntegrable (a := 2) (b := x) (μ := volume)
      |>.mul_continuousOn (g := fun t : ℝ => t⁻¹) (continuousOn_inv₀.mono fun t ht =>
        ne_of_gt (lt_of_lt_of_le (by norm_num) ((le_min (le_refl 2) hx).trans ht.1)))
    simpa only [div_eq_mul_inv] using this
  have hLii : IntervalIntegrable (fun t : ℝ => Li t / t) volume 2 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have ht1 := one_lt_of_mem_uIcc (by norm_num) (by linarith) ht
    exact ((hasDerivAt_Li ht1).continuousAt.div continuousAt_id
      (ne_of_gt (by linarith : (0 : ℝ) < t))).continuousWithinAt
  have hid : Chebyshev.theta x - x
      = ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x) * Real.log x
        - (∫ t in (2 : ℝ)..x, ((Nat.primeCounting ⌊t⌋₊ : ℝ) / t - Li t / t)) - 2 := by
    have hL := Li_log_eq hx
    rw [Chebyshev.theta_eq_primeCounting_mul_log_sub_integral hx,
      intervalIntegral.integral_sub hπi hLii]
    simp only [hLi] at hL ⊢
    linarith
  rw [hid]
  refine (abs_sub3_le _ _ _).trans ?_
  have hA : |((Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x) * Real.log x|
      ≤ C / δ * x ^ (r + δ) := by
    have hlog := Real.log_le_rpow_div hx0.le hδ0
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    rw [abs_mul, abs_of_nonneg hl0, hsplit]
    calc |(Nat.primeCounting ⌊x⌋₊ : ℝ) - Li x| * Real.log x ≤ C * x ^ r * (x ^ δ / δ) :=
          mul_le_mul (hC x hx) hlog hl0 (by positivity)
      _ = C / δ * (x ^ r * x ^ δ) := by ring
  have hB : |∫ t in (2 : ℝ)..x, ((Nat.primeCounting ⌊t⌋₊ : ℝ) / t - Li t / t)|
      ≤ C / r * x ^ (r + δ) := by
    have := integral_bound (C := C) (r := r - 1) (by linarith) hC0 hx (hπi.sub hLii) (fun t ht => by
        have ht0 : 0 < t := by linarith [ht.1]
        rw [← sub_div, abs_div, abs_of_pos ht0, Real.rpow_sub_one ht0.ne', mul_div_assoc']
        exact div_le_div_of_nonneg_right (hC t ht.1) ht0.le)
    rw [sub_add_cancel] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : |(2 : ℝ)| ≤ 2 * x ^ (r + δ) := by
    rw [abs_of_pos (by norm_num)]; linarith
  have e : (C / δ + C / r + 2) * x ^ (r + δ)
      = C / δ * x ^ (r + δ) + C / r * x ^ (r + δ)
        + 2 * x ^ (r + δ) := by ring
  rw [e]; linarith


/-- **π on every line:** `ζ has no zero with Re s > b ⇔ π(x) = Li(x) + O(x^{b+ε}) for every ε > 0`, every real `b`,
`Li(x) = ∫₂ˣ dt/log t`. -/
theorem zeroFreeRight_iff_primeCounting_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε > 0,
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
        =O[atTop] fun x : ℝ => x ^ (b + ε) := by
  constructor
  · intro hH ε hε
    have hb := half_le_of_zeroFreeRight hH
    exact pi_bound_of_theta_bound (by linarith) ((zeroFreeRight_iff_theta_bound b).mp hH ε hε)
  · refine UnifySeries.zeroFreeRight_of_mono (X := fun b => ∀ ε > 0,
      (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in (2 : ℝ)..x, 1 / Real.log t)
        =O[atTop] fun x : ℝ => x ^ (b + ε)) ?_ ?_
    · intro b b' hbb' h ε hε
      refine (h ε hε).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    · intro b hb0 _ h
      refine (zeroFreeRight_iff_theta_bound b).mpr fun ε hε => ?_
      have := theta_bound_of_pi_bound (r := b + ε / 2) (δ := ε / 2) (by linarith) (by linarith)
        (h (ε / 2) (by linarith))
      rwa [show b + ε / 2 + ε / 2 = b + ε by ring] at this

end primes

/-! ### 6. ψ₁ on every line -/

section psione
open MeasureTheory

lemma F_isBigO_of_psi_bound {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hψ : (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ θ) :
    PsiOne.F =O[atTop] fun x : ℝ => x ^ (1 + θ) := by
  have hψ' := hψ.comp_tendsto tendsto_natCast_atTop_atTop
  have hA : (fun n : ℕ => PsiOne.A n) =O[atTop] fun n : ℕ => (n : ℝ) ^ (-(-θ)) := by
    rw [neg_neg]
    refine hψ'.congr' (Eventually.of_forall fun n => ?_) EventuallyEq.rfl
    simp [PsiOne.A_eq]
  obtain ⟨K, hK0, hK⟩ := VonMangoldtDivN.global_bound hA
  simp only [neg_neg] at hK
  refine IsBigO.of_bound (2 * K) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  set N := ⌊x⌋₊ with hN
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff _ |>.2 hx
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN : x - N < 1 := by have := Nat.lt_floor_add_one x; linarith
  have hAn : ∀ n ≤ N, |PsiOne.A n| ≤ K * (N : ℝ) ^ θ := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [PsiOne.A]; positivity
    · refine (hK n hn0).trans (mul_le_mul_of_nonneg_left ?_ hK0)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hn) hθ0
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), PsiOne.F_eq_sum, PsiOne.sum_Icc_eq]
  have h1 : |∑ n ∈ Finset.range N, PsiOne.A n| ≤ N * (K * (N : ℝ) ^ θ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have := Finset.sum_le_sum fun n (hn : n ∈ Finset.range N) =>
      hAn n (Finset.mem_range.1 hn).le
    simpa using this
  have h2 : |PsiOne.A N * (x - N)| ≤ K * (N : ℝ) ^ θ := by
    rw [abs_mul]
    have := hAn N le_rfl
    have h3 : |x - N| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (PsiOne.A N), abs_nonneg (x - N)]
  have hNθ : (N : ℝ) ^ θ ≤ x ^ θ := Real.rpow_le_rpow (Nat.cast_nonneg _) hNx hθ0
  have hx32 : x ^ (1 + θ) = x * x ^ θ := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [hx32]
  have hpos : 0 ≤ K * (N : ℝ) ^ θ := by positivity
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  calc |∑ n ∈ Finset.range N, PsiOne.A n + PsiOne.A N * (x - N)|
      ≤ N * (K * (N : ℝ) ^ θ) + K * (N : ℝ) ^ θ := (abs_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ 2 * K * (x * x ^ θ) := by
      have := mul_le_mul_of_nonneg_left hNθ hK0
      nlinarith

lemma psi1_g_differentiableAt_b
    (h : ∀ ε : ℝ, 0 < ε → PsiOne.F =O[atTop] fun x : ℝ => x ^ (b + 1 + ε))
    {s : ℂ} (hs : b < s.re) : DifferentiableAt ℂ PsiOne.g s := by
  set ε := (s.re - b) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hloc : LocallyIntegrableOn (fun t : ℝ => (PsiOne.F t : ℂ)) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp PsiOne.continuous_F).locallyIntegrable.locallyIntegrableOn _
  have htop : (fun t : ℝ => (PsiOne.F t : ℂ)) =O[atTop] fun t : ℝ => t ^ (-(-(b + 1 + ε))) := by
    rw [neg_neg]
    refine (IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)).trans (h ε hε0)
    simp
  have hm : DifferentiableAt ℂ (mellin fun t : ℝ => (PsiOne.F t : ℂ)) (-s - 1) :=
    mellin_differentiableAt_of_isBigO_rpow hloc htop (by simp; rw [hε]; linarith)
      (PsiOne.F_bot ((-s - 1).re - 1)) (by linarith)
  have hG : DifferentiableAt ℂ PsiOne.G s := by
    have hc : DifferentiableAt ℂ (fun z : ℂ => -z - 1) s :=
      (differentiableAt_id.neg).sub_const 1
    have hmc := DifferentiableAt.comp (f := fun z : ℂ => -z - 1)
      (g := mellin fun t : ℝ => (PsiOne.F t : ℂ)) s hm hc
    exact ((differentiableAt_id.mul (differentiableAt_id.add_const 1))).mul hmc
  exact hG.neg.sub (differentiable_riemannZeta₀ s)

/-- **ψ₁ on every line:** `ζ has no zero with Re s > b ⇔ ψ₁(x) = x²/2 + O(x^{b+1+ε}) for every ε > 0`,
every real `b`, `ψ₁(x) = ∑_{n ≤ x} Λ(n)(x − n)`. -/
theorem zeroFreeRight_iff_psi1_bound (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => PsiOne.psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ (b + 1 + ε) := by
  constructor
  · intro hH ε hε
    have hb := half_le_of_zeroFreeRight hH
    have hF := F_isBigO_of_psi_bound (θ := b + ε) (by linarith)
      ((zeroFreeRight_iff_psi_bound b).mp hH ε hε)
    rw [show 1 + (b + ε) = b + 1 + ε by ring] at hF
    refine ((PsiOne.O_x (by linarith)).add hF).congr' ?_ EventuallyEq.rfl
    exact Eventually.of_forall fun x => by simp
  · refine UnifySeries.zeroFreeRight_of_mono (X := fun b => ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => PsiOne.psi1 x - x ^ 2 / 2) =O[atTop] fun x : ℝ => x ^ (b + 1 + ε)) ?_ ?_
    · intro b b' hbb' h ε hε
      refine (h ε hε).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    · intro b hb0 _ h
      have hF : ∀ ε : ℝ, 0 < ε → PsiOne.F =O[atTop] fun x : ℝ => x ^ (b + 1 + ε) := by
        intro ε hε
        refine ((h ε hε).sub (PsiOne.O_x (by linarith))).congr' ?_ EventuallyEq.rfl
        exact Eventually.of_forall fun x => by simp
      exact (UnifySeries.zeroFreeRight_iff_logDeriv_continuation b).2
        ⟨PsiOne.g, fun s hs => (psi1_g_differentiableAt_b hF hs).differentiableWithinAt,
          fun s hs => PsiOne.g_eq hs⟩

end psione

end LeanClassics.UnifyPsi
