/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Salem.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Salem's criterion (1953), the direction that implies RH.

Salem (C. R. Acad. Sci. Paris 236 (1953) 1127–1128): RH holds iff, for every 1/2 < σ < 1, the integral equation
  ∫_ℝ e^{−σy} f(y) / (e^{e^{x−y}} + 1) dy = 0   (all real x)
has no bounded solution f other than f = 0. Here: if for every 1/2 < σ < 1 every bounded measurable solution vanishes
almost everywhere, then `RiemannHypothesis` (Mathlib's). The converse (RH ⇒ no bounded solution) is in
`LeanClassics/SalemConverse.lean` (`SalemConverse.riemannHypothesis_iff_salem`).

Proof: the Mellin transform of g(u) = 1/(e^u + 1) is Γ(s)(1 − 2^{1−s})ζ(s) on Re s > 0, s ≠ 1 (termwise from the
geometric series on Re s > 1, then by the identity theorem). Substituting u = e^{x−y}, the equation's left side for
f(y) = e^{−iτy} is e^{−sx}·mellin g (s) with s = σ + iτ. So a zero s of ζ with 1/2 < Re s < 1 gives the bounded
solution f(y) = e^{−i Im(s) y} at σ = Re s, which is nowhere zero. Zeros with Re s ≥ 1 do not exist, and
`Psi.rh_of_no_zeros` reflects the rest through the functional equation.
-/
import LeanClassics.PsiCriterion

open Complex Set Filter Topology MeasureTheory Asymptotics

noncomputable section

namespace LeanClassics.Salem

/-- Salem's kernel `g(u) = 1/(e^u + 1)`. -/
def g (u : ℝ) : ℂ := ((Real.exp u + 1)⁻¹ : ℝ)

/-- **Salem's condition at σ**: every bounded measurable `f : ℝ → ℂ` with
`∫ e^{−σy} f(y) / (e^{e^{x−y}} + 1) dy = 0` for every real `x` vanishes almost everywhere. -/
def SalemCondition (σ : ℝ) : Prop :=
  ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume → (∃ C, ∀ y, ‖f y‖ ≤ C) →
    (∀ x : ℝ, ∫ y : ℝ, (Real.exp (-σ * y) : ℂ) * f y / ((Real.exp (Real.exp (x - y)) + 1 : ℝ) : ℂ) = 0) →
    f =ᵐ[volume] 0

/-! ### The alternating zeta series -/

lemma tsum_alternating {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s = (1 - 2 ^ (1 - s)) * riemannZeta s := by
  set a : ℕ → ℂ := fun n => 1 / (n + 1 : ℂ) ^ s with ha
  have hsum : Summable a := by
    have := (Complex.summable_one_div_nat_cpow.mpr hs)
    exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by simp [ha]
  have hz : riemannZeta s = ∑' n, a n := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hodd : ∀ k : ℕ, a (2 * k + 1) = 2 ^ (-s) * a k := by
    intro k
    simp only [ha]
    have : ((2 * k + 1 : ℕ) + 1 : ℂ) = ((2 : ℝ) : ℂ) * ((k + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [show ((↑(2 * k + 1) : ℂ) + 1) = ((2 * k + 1 : ℕ) + 1 : ℂ) by push_cast; ring, this,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) (by positivity), cpow_neg]
    push_cast
    field_simp
  have hsO : Summable fun k => a (2 * k + 1) := hsum.comp_injective (fun x y h => by omega)
  have hsE : Summable fun k => a (2 * k) := hsum.comp_injective (fun x y h => by omega)
  have hsplit := tsum_even_add_odd hsE hsO
  have hO : ∑' k, a (2 * k + 1) = 2 ^ (-s) * ∑' n, a n := by
    simp_rw [hodd]; exact tsum_mul_left
  have hE : ∑' k, a (2 * k) = ∑' n, a n - 2 ^ (-s) * ∑' n, a n := by
    linear_combination hsplit - hO
  set b : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * a n with hb
  have hbs : Summable b := hsum.norm.of_norm_bounded fun n => by simp [hb]
  have halt : ∑' n : ℕ, (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s = ∑' n, b n :=
    tsum_congr fun n => by simp [hb, ha, div_eq_mul_inv]
  have hbE : ∀ k, b (2 * k) = a (2 * k) := fun k => by simp [hb, pow_mul]
  have hbO : ∀ k, b (2 * k + 1) = -a (2 * k + 1) := fun k => by simp [hb, pow_succ, pow_mul]
  rw [halt, ← tsum_even_add_odd (hbs.comp_injective (fun x y h => by omega))
    (hbs.comp_injective (fun x y h => by omega))]
  simp_rw [hbE, hbO]
  rw [tsum_neg, hE, hO, hz, show (2 : ℂ) ^ (1 - s) = 2 * 2 ^ (-s) by
    rw [sub_eq_add_neg, cpow_add _ _ h2, cpow_one]]
  ring

/-! ### Mellin transform of `g` on `Re s > 1` -/

lemma g_eq_tsum {t : ℝ} (ht : 0 < t) :
    g t = ∑' n : ℕ, (-1 : ℂ) ^ n * ((Real.exp (-((n + 1) * t)) : ℝ) : ℂ) := by
  set q : ℝ := Real.exp (-t) with hqdef
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by simpa [hqdef] using Real.exp_lt_exp.mpr (show -t < 0 by linarith)
  have hterm : ∀ n : ℕ, (-1 : ℂ) ^ n * ((Real.exp (-((n + 1) * t)) : ℝ) : ℂ) = (-(q : ℂ)) ^ n * q := by
    intro n
    have : Real.exp (-((n + 1) * t)) = q ^ n * q := by
      rw [← pow_succ, hqdef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this, neg_pow]; push_cast; ring
  simp_rw [hterm]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one (by simpa [abs_of_pos hq0] using hq1)]
  simp only [g]
  have : Real.exp t = q⁻¹ := by simp [q, Real.exp_neg]
  rw [this]
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have h1q : (1 + (q : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (1 + q : ℝ) ≠ 0)
  push_cast
  field_simp
  rw [sub_neg_eq_add, div_self h1q]

lemma integral_term {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ n * ((Real.exp (-((n + 1) * t)) : ℝ) : ℂ)) =
      (-1 : ℂ) ^ n * ((1 / (n + 1 : ℝ) : ℝ) : ℂ) ^ s * Gamma s := by
  have := integral_cpow_mul_exp_neg_mul_Ioi hs (show (0 : ℝ) < n + 1 by positivity)
  calc _ = ∫ t in Ioi (0 : ℝ), (-1 : ℂ) ^ n * ((t : ℂ) ^ (s - 1) * cexp (-(((n + 1 : ℝ) : ℂ) * t))) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ => by push_cast; ring
    _ = _ := by rw [integral_const_mul, this]; push_cast; ring

lemma integrable_term {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ n * ((Real.exp (-((n + 1) * t)) : ℝ) : ℂ)))
      (volume.restrict (Ioi 0)) := by
  have hR : IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * Real.exp (-(n + 1 : ℝ) * t ^ (1 : ℝ))) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) one_pos (by positivity)
  refine hR.mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    refine ContinuousOn.mul ?_ (by fun_prop)
    exact fun t ht => (continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt ht))).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), Real.rpow_one]
    simp only [sub_re, one_re]
    exact le_of_eq (by congr 2; ring)

lemma norm_integral_term {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ n * ((Real.exp (-((n + 1) * t)) : ℝ) : ℂ))‖ =
      (1 / (n + 1 : ℝ)) ^ s.re * Real.Gamma s.re := by
  rw [← Real.integral_rpow_mul_exp_neg_mul_Ioi hs (show (0 : ℝ) < n + 1 by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  simp

lemma ofReal_one_div_cpow (x : ℝ) (hx : 0 < x) (s : ℂ) :
    ((1 / x : ℝ) : ℂ) ^ s = 1 / (x : ℂ) ^ s := by
  rw [one_div, ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm),
    one_div]

lemma mellin_g_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    mellin g s = Gamma s * (1 - 2 ^ (1 - s)) * riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hsum : Summable fun n : ℕ => (1 / (n + 1 : ℝ)) ^ s.re * Real.Gamma s.re := by
    refine Summable.mul_right _ ?_
    have := (Real.summable_one_div_nat_rpow.mpr hs)
    refine ((summable_nat_add_iff 1).mpr this).congr fun n => ?_
    push_cast
    rw [Real.div_rpow zero_le_one (by positivity), Real.one_rpow]
  have hI := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
    (integrable_term hs0) (hsum.congr fun n => (norm_integral_term hs0 n).symm)
  rw [mellin]
  have hpt : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) • g t =
      ∫ t in Ioi (0 : ℝ), ∑' n : ℕ, (t : ℂ) ^ (s - 1) * ((-1 : ℂ) ^ n *
        ((Real.exp (-((n + 1) * t)) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
    rw [smul_eq_mul, g_eq_tsum ht, tsum_mul_left]
  rw [hpt, ← hI]
  simp_rw [integral_term hs0]
  rw [tsum_mul_right]
  have : ∀ n : ℕ, (-1 : ℂ) ^ n * ((1 / (n + 1 : ℝ) : ℝ) : ℂ) ^ s = (-1 : ℂ) ^ n / (n + 1 : ℂ) ^ s := by
    intro n
    rw [ofReal_one_div_cpow _ (by positivity)]
    push_cast; ring
  simp_rw [this]
  rw [tsum_alternating hs]
  ring

/-! ### Continuation to `Re s > 0`, `s ≠ 1` -/

lemma continuous_g : Continuous g :=
  continuous_ofReal.comp ((Real.continuous_exp.add continuous_const).inv₀ fun u => (add_pos (Real.exp_pos u) one_pos).ne')

lemma norm_g_le_exp (u : ℝ) : ‖g u‖ ≤ Real.exp (-u) := by
  rw [g, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos u) (by linarith)

lemma norm_g_le_one (u : ℝ) : ‖g u‖ ≤ 1 := by
  rw [g, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos u])

lemma differentiableAt_mellin_g {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ (mellin g) s := by
  refine mellin_differentiableAt_of_isBigO_rpow_exp (a := 1) (b := 0) one_pos
    (continuous_g.continuousOn.locallyIntegrableOn measurableSet_Ioi) ?_ ?_ hs
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul]
    exact norm_g_le_exp t
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
    simpa using norm_g_le_one t

lemma differentiableAt_rhs {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    DifferentiableAt ℂ (fun z => Gamma z * (1 - 2 ^ (1 - z)) * riemannZeta z) s := by
  refine ((differentiableAt_Gamma s fun m h => ?_).mul ?_).mul (differentiableAt_riemannZeta hs1)
  · have := congrArg re h
    simp at this
    linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  · exact (differentiableAt_const _).sub
      ((differentiableAt_const _).sub differentiableAt_id |>.const_cpow (Or.inl two_ne_zero))

/-- The region `Re s > 0`, `s ≠ 1`. -/
def U : Set ℂ := {s | 0 < s.re ∧ s ≠ 1}

lemma isOpen_U : IsOpen U :=
  (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton

lemma isPreconnected_U : IsPreconnected U := by
  set A : Set ℂ := {s | 0 < s.re} ∩ {s | 0 < s.im}
  set B : Set ℂ := {s | 0 < s.re} ∩ {s | s.im < 0}
  set C : Set ℂ := {s | 0 < s.re} ∩ {s | s.re < 1}
  set D : Set ℂ := {s | 1 < s.re}
  have hA : IsPreconnected A := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hB : IsPreconnected B := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hC : IsPreconnected C := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hD : IsPreconnected D := (convex_halfSpace_re_gt 1).isPreconnected
  have hU : U = ((C ∪ A) ∪ B) ∪ D := by
    ext s
    simp only [U, A, B, C, D, mem_ofPred_eq, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨h0, h1⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inr ⟨h0, him⟩)
      · have hre : s.re ≠ 1 := fun hre => h1 (Complex.ext (by simpa using hre) (by simpa using him))
        rcases lt_or_gt_of_ne hre with hlt | hgt
        · exact Or.inl (Or.inl (Or.inl ⟨h0, hlt⟩))
        · exact Or.inr hgt
      · exact Or.inl (Or.inl (Or.inr ⟨h0, him⟩))
    · rintro (((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) | h)
      · exact ⟨h0, fun h => by rw [h] at h1; simp at h1⟩
      · exact ⟨h0, fun h => by rw [h] at h1; simp at h1⟩
      · exact ⟨h0, fun h => by rw [h] at h1; simp at h1⟩
      · exact ⟨by linarith, fun h' => by rw [h'] at h; simp at h⟩
  rw [hU]
  refine ((hC.union (1 / 2 + I) ?_ ?_ hA).union (1 / 2 - I) ?_ ?_ hB).union (2 + I) ?_ ?_ hD
  · norm_num [C]
  · norm_num [A]
  · left; norm_num [C]
  · norm_num [B]
  · left; right; norm_num [A]
  · norm_num [D]

/-- The Mellin transform of `1/(e^u + 1)`: `Γ(s)(1 − 2^{1−s})ζ(s)` for `Re s > 0`, `s ≠ 1`. -/
theorem mellin_g {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    mellin g s = Gamma s * (1 - 2 ^ (1 - s)) * riemannZeta s := by
  have hf : AnalyticOnNhd ℂ (mellin g) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_mellin_g hz.1).differentiableWithinAt)
      isOpen_U
  have hg : AnalyticOnNhd ℂ (fun z => Gamma z * (1 - 2 ^ (1 - z)) * riemannZeta z) U :=
    DifferentiableOn.analyticOnNhd (fun z hz => (differentiableAt_rhs hz.1 hz.2).differentiableWithinAt)
      isOpen_U
  have hfg : mellin g =ᶠ[𝓝 2] fun z => Gamma z * (1 - 2 ^ (1 - z)) * riemannZeta z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using mellin_g_of_one_lt hz
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_U
    (show (2 : ℂ) ∈ U from ⟨by norm_num, by norm_num⟩) hfg ⟨hs, hs1⟩

/-! ### The substitution `u = e^{x−y}` -/

lemma mellin_eq_integral (f : ℝ → ℂ) (s : ℂ) :
    mellin f s = ∫ u : ℝ, cexp (-s * u) * f (Real.exp (-u)) := by
  have hderiv : ∀ x ∈ univ, HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x :=
    fun x _ ↦ mul_neg_one (Real.exp (-x)) ▸
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
  have himage : Real.exp ∘ Neg.neg '' univ = Ioi 0 := by
    rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]
  have hinj : univ.InjOn (Real.exp ∘ Neg.neg) :=
    Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)
  rw [mellin, ← himage, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj]
  simp only [Function.comp_apply, Measure.restrict_univ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [abs_neg, abs_of_pos (Real.exp_pos _), smul_eq_mul]
  rw [Complex.real_smul, ← mul_assoc]
  congr 1
  push_cast
  conv_lhs => lhs; rw [← cpow_one (cexp _)]
  rw [← cpow_add _ _ (Complex.exp_ne_zero _), cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [Real.pi_pos]) (by simpa using Real.pi_nonneg)]
  ring_nf

/-- Salem's integral for `f(y) = e^{−iτy}` is `e^{−sx}` times the Mellin transform of `g` at `s = σ + iτ`. -/
lemma salem_integral (σ τ x : ℝ) :
    ∫ y : ℝ, (Real.exp (-σ * y) : ℂ) * cexp (-(τ * y) * I) / ((Real.exp (Real.exp (x - y)) + 1 : ℝ) : ℂ) =
      cexp (-(σ + τ * I) * x) * mellin g (σ + τ * I) := by
  rw [mellin_eq_integral, ← integral_const_mul,
    ← integral_add_right_eq_self (fun y : ℝ => (Real.exp (-σ * y) : ℂ) * cexp (-(τ * y) * I) /
      ((Real.exp (Real.exp (x - y)) + 1 : ℝ) : ℂ)) x]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [g, div_eq_mul_inv, Complex.ofReal_exp]
  rw [show x - (u + x) = -u by ring]
  have : cexp (↑(-σ * (u + x))) * cexp (-(↑τ * ↑(u + x)) * I) =
      cexp (-(↑σ + ↑τ * I) * ↑x) * cexp (-(↑σ + ↑τ * I) * ↑u) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]
  push_cast
  ring

/-! ### Salem's criterion, the direction that implies RH -/

/-- A zero `s` of ζ with `1/2 < Re s < 1` gives a bounded, nowhere-zero solution of Salem's equation at
`σ = Re s`: `f(y) = e^{−i Im(s) y}`. -/
theorem not_salemCondition_of_zero {s : ℂ} (hs0 : 0 < s.re) (hs1 : s ≠ 1) (hz : riemannZeta s = 0) :
    ¬ SalemCondition s.re := by
  intro h
  have hf := h (fun y => cexp (-(s.im * y) * I))
    (by fun_prop : Continuous fun y : ℝ => cexp (-(s.im * y) * I)).aestronglyMeasurable
    ⟨1, fun y => by rw [Complex.norm_exp]; simp⟩
    (fun x => by
      have := salem_integral s.re s.im x
      rw [show (s.re : ℂ) + s.im * I = s from Complex.re_add_im s, mellin_g hs0 hs1, hz] at this
      rw [this]; simp)
  obtain ⟨y, hy⟩ := hf.exists
  exact Complex.exp_ne_zero _ hy

/-- **Salem's criterion (1953), sufficient direction.** If for every `1/2 < σ < 1` every bounded measurable
solution of `∫ e^{−σy} f(y)/(e^{e^{x−y}} + 1) dy = 0` (all real `x`) vanishes almost everywhere, then RH. -/
theorem riemannHypothesis_of_salem (h : ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → SalemCondition σ) :
    RiemannHypothesis := by
  refine LeanClassics.Psi.rh_of_no_zeros fun s hs hs1 hz => ?_
  have hlt : s.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hz
  exact not_salemCondition_of_zero (by linarith) hs1 hz (h s.re hs hlt)

end LeanClassics.Salem
