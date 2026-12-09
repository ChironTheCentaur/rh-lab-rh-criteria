/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SalemConverse.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Salem's criterion (1953), the converse direction: RH ⇒ Salem's condition.

Salem (C. R. Acad. Sci. Paris 236 (1953) 1127–1128): RH holds iff, for every 1/2 < σ < 1, the integral equation
  ∫_ℝ e^{−σy} f(y) / (e^{e^{x−y}} + 1) dy = 0   (all real x)
has no bounded solution f other than f = 0. `LeanClassics.Salem` proves the direction that implies RH. This file proves
the other one, so the criterion holds both ways (`riemannHypothesis_iff_salem`). More precisely, for 0 < σ < 1,
`SalemCondition σ` holds iff ζ has no zero on the line Re s = σ (`salemCondition_iff`).

Proof. Multiplying by e^{σx}, Salem's equation says ∫ f(y) K(y − x) dy = 0 for every x, with
K(u) = e^{−σu}/(e^{e^{−u}} + 1). K is integrable, |K(u)| ≤ e^{−σ|u|}, and its Fourier transform is
kap(ξ) = mellin g (σ + 2πiξ) = Γ(s)(1 − 2^{1−s})ζ(s), s = σ + 2πiξ (`Salem.mellin_g`), which is smooth in ξ and, when ζ
has no zero on Re s = σ, never zero. Wiener's Tauberian theorem is not needed in its general form, only this special
case:

1. For Ψ smooth with compact support, ψ = 𝓕⁻¹Ψ is a Schwartz function and h = ψ ⋆ K satisfies ∫ f h = 0 (Fubini) and
   𝓕h = Ψ kap (the convolution theorem).
2. Fix a smooth compactly supported test function φ and a bump χ (χ(0) = 1). For R > 0 take Ψ = χ(·/R) 𝓕φ / kap,
   which is smooth with compact support because kap is smooth and zero-free. Then 𝓕h = χ(·/R) 𝓕φ = 𝓕(ρ_R ⋆ φ), with
   ρ_R(t) = R ρ(Rt), ρ = 𝓕⁻¹χ, so h = ρ_R ⋆ φ by Fourier inversion, and ∫ f (ρ_R ⋆ φ) = 0.
3. ∫ f (ρ_R ⋆ φ) = ∫ ρ(s) F(s/R) ds with F(t) = ∫ f(y) φ(y − t) dy continuous and bounded; as R → ∞ this tends to
   F(0) ∫ ρ = F(0) = ∫ f φ (dominated convergence). So ∫ φ f = 0 for every test function φ, and f = 0 a.e.
-/
import LeanClassics.Salem

open Complex Set Filter Topology MeasureTheory Asymptotics FourierTransform
open scoped ContDiff Convolution SchwartzMap

noncomputable section

namespace LeanClassics.SalemConverse

open LeanClassics.Salem

/-! ### The kernel `K` and its Fourier transform -/

/-- Salem's kernel in convolution form: `K σ u = e^{−σu}/(e^{e^{−u}} + 1)`. -/
def K (σ : ℝ) (u : ℝ) : ℂ := (Real.exp (-σ * u) : ℂ) * g (Real.exp (-u))

lemma continuous_K (σ : ℝ) : Continuous (K σ) :=
  (continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
    (continuous_g.comp (Real.continuous_exp.comp continuous_neg))

lemma norm_K_le {σ : ℝ} (h1 : σ ≤ 1) (u : ℝ) : ‖K σ u‖ ≤ Real.exp (-σ * |u|) := by
  rw [K, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    calc Real.exp (-σ * u) * ‖g (Real.exp (-u))‖ ≤ Real.exp (-σ * u) * 1 :=
          mul_le_mul_of_nonneg_left (norm_g_le_one _) (Real.exp_pos _).le
      _ = _ := mul_one _
  · rw [abs_of_neg hu]
    calc Real.exp (-σ * u) * ‖g (Real.exp (-u))‖ ≤ Real.exp (-σ * u) * Real.exp (-Real.exp (-u)) :=
          mul_le_mul_of_nonneg_left (norm_g_le_exp _) (Real.exp_pos _).le
      _ = Real.exp (-σ * u + -Real.exp (-u)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-σ * -u) := by
          refine Real.exp_le_exp.mpr ?_
          have hv : 0 < -u := by linarith
          have := Real.quadratic_le_exp_of_nonneg hv.le
          nlinarith [sq_nonneg (-u - 1)]

lemma exp_neg_abs_le {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    Real.exp (-σ * |u|) ≤ (1 + 2 / σ ^ 2) * (1 + u ^ 2)⁻¹ := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hpos]
  have he := Real.quadratic_le_exp_of_nonneg (mul_nonneg hσ.le (abs_nonneg u))
  have hE : 0 < Real.exp (σ * |u|) := Real.exp_pos _
  have hprod : Real.exp (-σ * |u|) * Real.exp (σ * |u|) = 1 := by
    rw [← Real.exp_add]; simp
  have hle1 : Real.exp (-σ * |u|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg u])
  have hsq : u ^ 2 = |u| ^ 2 := (sq_abs u).symm
  have h2 : Real.exp (-σ * |u|) * u ^ 2 ≤ 2 / σ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : (σ * |u|) ^ 2 ≤ 2 * Real.exp (σ * |u|) := by nlinarith [mul_nonneg hσ.le (abs_nonneg u)]
    calc Real.exp (-σ * |u|) * u ^ 2 * σ ^ 2 = Real.exp (-σ * |u|) * (σ * |u|) ^ 2 := by rw [hsq]; ring
      _ ≤ Real.exp (-σ * |u|) * (2 * Real.exp (σ * |u|)) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = 2 := by rw [mul_left_comm, hprod, mul_one]
  nlinarith

lemma integrable_K {σ : ℝ} (h0 : 0 < σ) (h1 : σ ≤ 1) : Integrable (K σ) :=
  (integrable_inv_one_add_sq.const_mul (1 + 2 / σ ^ 2)).mono' (continuous_K σ).aestronglyMeasurable
    (Eventually.of_forall fun u => (norm_K_le h1 u).trans (exp_neg_abs_le h0 u))

lemma norm_K_le_one {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (u : ℝ) : ‖K σ u‖ ≤ 1 :=
  (norm_K_le h1 u).trans (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg u]))

/-- The Fourier transform of `K σ` is the Mellin transform of `g` on the line `Re s = σ`. -/
lemma fourier_K (σ ξ : ℝ) : 𝓕 (K σ) ξ = mellin g (σ + 2 * Real.pi * ξ * I) := by
  rw [Real.fourier_real_eq, mellin_eq_integral]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, K, smul_eq_mul, Complex.ofReal_exp]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- `kap σ ξ = mellin g (σ + 2πiξ)`, the Fourier transform of `K σ`. -/
def kap (σ : ℝ) (ξ : ℝ) : ℂ := mellin g (σ + 2 * Real.pi * ξ * I)

lemma contDiff_kap {σ : ℝ} (hσ : 0 < σ) : ContDiff ℝ ∞ (kap σ) := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd : DifferentiableOn ℂ (mellin g) {s : ℂ | 0 < s.re} :=
    fun s hs => (differentiableAt_mellin_g hs).differentiableWithinAt
  have hc : ContDiffOn ℂ ∞ (mellin g) {s : ℂ | 0 < s.re} := hd.contDiffOn hopen
  have hof : ContDiff ℝ ∞ (fun ξ : ℝ => (ξ : ℂ)) := Complex.ofRealCLM.contDiff
  have haff : ContDiff ℝ ∞ (fun ξ : ℝ => (σ : ℂ) + 2 * Real.pi * ξ * I) :=
    contDiff_const.add ((contDiff_const.mul hof).mul contDiff_const)
  exact (hc.restrict_scalars ℝ).comp_contDiff haff fun ξ => by simp [hσ]

lemma one_sub_two_cpow_ne_zero {s : ℂ} (hs : s.re < 1) : 1 - (2 : ℂ) ^ (1 - s) ≠ 0 := by
  intro h
  have h1 : (2 : ℂ) ^ (1 - s) = 1 := (sub_eq_zero.mp h).symm
  have h2 := congrArg norm h1
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos two_pos, norm_one] at h2
  have : (1 : ℝ) < 2 ^ (1 - s).re := Real.one_lt_rpow (by norm_num) (by simp; linarith)
  linarith

lemma kap_ne_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (hz : ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0) (ξ : ℝ) :
    kap σ ξ ≠ 0 := by
  set s : ℂ := σ + 2 * Real.pi * ξ * I with hs
  have hre : s.re = σ := by simp [hs]
  have hs1 : s ≠ 1 := fun h => by rw [h] at hre; simp at hre; linarith
  rw [kap, ← hs, mellin_g (by rw [hre]; exact h0) hs1]
  refine mul_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by rw [hre]; exact h0))
    (one_sub_two_cpow_ne_zero (by rw [hre]; exact h1))) ?_
  have := hz (2 * Real.pi * ξ)
  rwa [show s = σ + ((2 * Real.pi * ξ : ℝ) : ℂ) * I by rw [hs]; push_cast; ring]


/-! ### Salem's equation as a convolution, and Fubini -/

open ContinuousLinearMap in
/-- Pairing a bounded `f` with a convolution `ψ ⋆ k`: `∫ f (ψ ⋆ k) = ∫ ψ(t) ∫ f(y) k(y − t) dy dt`. -/
lemma integral_mul_convolution {f ψ k : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) (hψ : Integrable ψ) (hk : Integrable k) :
    ∫ y, f y * (ψ ⋆[mul ℂ ℂ] k) y = ∫ t, ψ t * ∫ y, f y * k (y - t) := by
  have hint : Integrable (fun p : ℝ × ℝ => mul ℂ ℂ (ψ p.2) (k (p.1 - p.2))) (volume.prod volume) :=
    hψ.convolution_integrand (mul ℂ ℂ) hk
  have hint' : Integrable (Function.uncurry fun y t => f y * (ψ t * k (y - t))) (volume.prod volume) := by
    refine (hint.norm.const_mul C).mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul hint.aestronglyMeasurable
    · show ‖f p.1 * (ψ p.2 * k (p.1 - p.2))‖ ≤ C * ‖mul ℂ ℂ (ψ p.2) (k (p.1 - p.2))‖
      rw [mul_apply', norm_mul]
      exact mul_le_mul_of_nonneg_right (hC p.1) (norm_nonneg _)
  calc ∫ y, f y * (ψ ⋆[mul ℂ ℂ] k) y = ∫ y, ∫ t, f y * (ψ t * k (y - t)) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [convolution_def, mul_apply']
        exact (integral_const_mul _ _).symm
    _ = ∫ t, ∫ y, f y * (ψ t * k (y - t)) := integral_integral_swap hint'
    _ = ∫ t, ψ t * ∫ y, f y * k (y - t) := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        beta_reduce
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        ring

/-- Salem's integral at `x` is `e^{−σx} ∫ f(y) K(y − x) dy`. -/
lemma salem_eq (σ x : ℝ) (f : ℝ → ℂ) :
    ∫ y : ℝ, (Real.exp (-σ * y) : ℂ) * f y / ((Real.exp (Real.exp (x - y)) + 1 : ℝ) : ℂ) =
      (Real.exp (-σ * x) : ℂ) * ∫ y, f y * K σ (y - x) := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have he : Real.exp (-σ * y) = Real.exp (-σ * x) * Real.exp (-σ * (y - x)) := by
    rw [← Real.exp_add]; ring_nf
  simp only [K, g, he, show -(y - x) = x - y by ring]
  push_cast
  ring


/-! ### A bump on the Fourier side and the band-limited approximate identity `ρ_R` -/

/-- A bump: `1` on `[−1, 1]`, support in `[−2, 2]`. -/
def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `χ`, the bump as a complex function. -/
def chi (ξ : ℝ) : ℂ := (bump ξ : ℂ)

lemma contDiff_chi : ContDiff ℝ ∞ chi := Complex.ofRealCLM.contDiff.comp bump.contDiff

lemma hasCompactSupport_chi : HasCompactSupport chi :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma chi_zero : chi 0 = 1 := by
  simp [chi, bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]

/-- `χ` as a Schwartz function. -/
def chiS : 𝓢(ℝ, ℂ) := hasCompactSupport_chi.toSchwartzMap contDiff_chi

/-- `ρ = 𝓕⁻¹χ`. -/
def ρ : 𝓢(ℝ, ℂ) := 𝓕⁻ chiS

lemma fourier_ρ (ξ : ℝ) : 𝓕 (ρ : ℝ → ℂ) ξ = chi ξ := by
  rw [← SchwartzMap.fourier_coe, ρ, fourier_fourierInv_eq]; rfl

lemma integral_ρ : ∫ t, (ρ : ℝ → ℂ) t = 1 := by
  have := fourier_ρ 0
  rw [Real.fourier_real_eq] at this
  simpa [chi_zero] using this

/-- `ρ_R(t) = R ρ(Rt)`. -/
def ρR (R : ℝ) (t : ℝ) : ℂ := (R : ℂ) * ρ (R * t)

lemma integrable_ρR {R : ℝ} (hR : R ≠ 0) : Integrable (ρR R) :=
  (ρ.integrable.comp_mul_left' hR).const_mul _

lemma fourier_ρR {R : ℝ} (hR : 0 < R) (ξ : ℝ) : 𝓕 (ρR R) ξ = chi (ξ / R) := by
  rw [Real.fourier_real_eq, ← fourier_ρ, Real.fourier_real_eq]
  have h := Measure.integral_comp_mul_left (fun w : ℝ => 𝐞 (-(w * (ξ / R))) • (ρ : ℝ → ℂ) w) R
  calc ∫ v, 𝐞 (-(v * ξ)) • ρR R v
      = (R : ℂ) * ∫ v, 𝐞 (-(R * v * (ξ / R))) • (ρ : ℝ → ℂ) (R * v) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        beta_reduce
        rw [show R * v * (ξ / R) = v * ξ by field_simp]
        simp only [ρR, Circle.smul_def, smul_eq_mul]
        ring
    _ = ∫ w, 𝐞 (-(w * (ξ / R))) • (ρ : ℝ → ℂ) w := by
        rw [h, abs_of_pos (inv_pos.mpr hR), Complex.real_smul, ← mul_assoc]
        push_cast
        rw [mul_inv_cancel₀ (by exact_mod_cast hR.ne'), one_mul]

/-! ### Band-limited functions are reached by `ψ ⋆ K` -/

/-- `Φ_R = χ(·/R) 𝓕u`. -/
def Phi (u : 𝓢(ℝ, ℂ)) (R : ℝ) (ξ : ℝ) : ℂ := chi (ξ / R) * 𝓕 (u : ℝ → ℂ) ξ

lemma contDiff_Phi (u : 𝓢(ℝ, ℂ)) (R : ℝ) : ContDiff ℝ ∞ (Phi u R) := by
  have h1 : ContDiff ℝ ∞ (𝓕 (u : ℝ → ℂ)) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 u).smooth ⊤
  exact (contDiff_chi.comp (contDiff_id.div_const R)).mul h1

lemma hasCompactSupport_Phi (u : 𝓢(ℝ, ℂ)) {R : ℝ} (hR : R ≠ 0) : HasCompactSupport (Phi u R) := by
  have h1 : HasCompactSupport (fun ξ : ℝ => chi (R⁻¹ • ξ)) := hasCompactSupport_chi.comp_smul (inv_ne_zero hR)
  have h2 := h1.mul_right (f' := 𝓕 (u : ℝ → ℂ))
  have : Phi u R = (fun ξ : ℝ => chi (R⁻¹ • ξ)) * 𝓕 (u : ℝ → ℂ) := by
    ext ξ; simp [Phi, smul_eq_mul, div_eq_inv_mul]
  rw [this]; exact h2

lemma integrable_Phi (u : 𝓢(ℝ, ℂ)) {R : ℝ} (hR : R ≠ 0) : Integrable (Phi u R) :=
  (contDiff_Phi u R).continuous.integrable_of_hasCompactSupport (hasCompactSupport_Phi u hR)

/-- `Ψ_R = Φ_R / κ`. -/
def PsiF (σ : ℝ) (u : 𝓢(ℝ, ℂ)) (R : ℝ) (ξ : ℝ) : ℂ := Phi u R ξ * (kap σ ξ)⁻¹

/-- `Ψ_R` as a Schwartz function (smooth, compact support), when κ has no zero. -/
def PsiS {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (hz : ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0)
    (u : 𝓢(ℝ, ℂ)) {R : ℝ} (hR : R ≠ 0) : 𝓢(ℝ, ℂ) :=
  ((hasCompactSupport_Phi u hR).mul_right (f' := fun ξ => (kap σ ξ)⁻¹)).toSchwartzMap
    ((contDiff_Phi u R).mul ((contDiff_kap h0).inv (kap_ne_zero h0 h1 hz)))

lemma bddAbove_norm_schwartz (u : 𝓢(ℝ, ℂ)) : BddAbove (range fun x => ‖u x‖) :=
  ⟨SchwartzMap.seminorm ℝ 0 0 u, fun _ ⟨y, hy⟩ => hy ▸ SchwartzMap.norm_le_seminorm ℝ u y⟩

open ContinuousLinearMap in
/-- The key identity: `𝓕⁻¹Ψ_R ⋆ K = ρ_R ⋆ u`. -/
lemma conv_eq {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (hz : ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0)
    (u : 𝓢(ℝ, ℂ)) {R : ℝ} (hR : 0 < R) :
    (⇑(𝓕⁻ (PsiS h0 h1 hz u hR.ne') : 𝓢(ℝ, ℂ)) ⋆[mul ℂ ℂ] K σ) = ρR R ⋆[mul ℂ ℂ] ⇑u := by
  set ψ : 𝓢(ℝ, ℂ) := 𝓕⁻ (PsiS h0 h1 hz u hR.ne')
  have hK := integrable_K h0 h1.le
  have e1 : 𝓕 (⇑ψ ⋆[mul ℂ ℂ] K σ) = Phi u R := by
    ext ξ
    rw [Real.fourier_mul_convolution_eq ψ.integrable hK, ← SchwartzMap.fourier_coe, fourier_fourierInv_eq,
      fourier_K]
    show Phi u R ξ * (kap σ ξ)⁻¹ * kap σ ξ = Phi u R ξ
    rw [mul_assoc, inv_mul_cancel₀ (kap_ne_zero h0 h1 hz ξ), mul_one]
  have e2 : 𝓕 (ρR R ⋆[mul ℂ ℂ] ⇑u) = Phi u R := by
    ext ξ
    rw [Real.fourier_mul_convolution_eq (integrable_ρR hR.ne') u.integrable, fourier_ρR hR]
    rfl
  have c1 : Continuous (⇑ψ ⋆[mul ℂ ℂ] K σ) :=
    BddAbove.continuous_convolution_right_of_integrable (mul ℂ ℂ)
      ⟨1, by rintro _ ⟨x, rfl⟩; exact norm_K_le_one h0.le h1.le x⟩ ψ.integrable (continuous_K σ)
  have c2 : Continuous (ρR R ⋆[mul ℂ ℂ] ⇑u) :=
    BddAbove.continuous_convolution_right_of_integrable (mul ℂ ℂ) (bddAbove_norm_schwartz u)
      (integrable_ρR hR.ne') u.continuous
  have i1 := ψ.integrable.integrable_convolution (mul ℂ ℂ) hK
  have i2 := (integrable_ρR hR.ne').integrable_convolution (mul ℂ ℂ) u.integrable
  rw [← c1.fourierInv_fourier_eq i1 (by rw [e1]; exact integrable_Phi u hR.ne'),
    ← c2.fourierInv_fourier_eq i2 (by rw [e2]; exact integrable_Phi u hR.ne'), e1, e2]


/-! ### The converse -/

lemma locallyIntegrable_of_bounded {f : ℝ → ℂ} (hf : AEStronglyMeasurable f volume) {C : ℝ}
    (hC : ∀ y, ‖f y‖ ≤ C) : LocallyIntegrable f volume :=
  locallyIntegrable_iff.mpr fun _ hk =>
    IntegrableOn.of_bound hk.measure_lt_top hf.restrict C (ae_of_all _ hC)

open ContinuousLinearMap in
/-- **Salem's condition from a zero-free line.** If `0 < σ < 1` and ζ has no zero on `Re s = σ`, every bounded
measurable solution of Salem's equation at `σ` vanishes almost everywhere. -/
theorem salemCondition_of_forall_ne_zero {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1)
    (hz : ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0) : SalemCondition σ := by
  intro f hf ⟨C, hC⟩ heq
  have hK0 : ∀ x, ∫ y, f y * K σ (y - x) = 0 := fun x => by
    have := heq x
    rw [salem_eq] at this
    exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast (Real.exp_pos _).ne')
  have hloc := locallyIntegrable_of_bounded hf hC
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc => ?_
  set u : 𝓢(ℝ, ℂ) := (hφc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ) with hudef
  have hu : ∀ x, u x = (φ x : ℂ) := fun x => rfl
  -- `∫ f (ρ_R ⋆ u) = 0` for every `R > 0`
  have hR0 : ∀ R : ℝ, 0 < R → ∫ y, f y * (ρR R ⋆[mul ℂ ℂ] ⇑u) y = 0 := by
    intro R hR
    rw [← conv_eq h0 h1 hz u hR, integral_mul_convolution hf hC (𝓕⁻ (PsiS h0 h1 hz u hR.ne') : 𝓢(ℝ, ℂ)).integrable
      (integrable_K h0 h1.le)]
    simp [hK0]
  -- `F(t) = ∫ f(y) u(y − t) dy`
  set F : ℝ → ℂ := fun t => ∫ y, f y * u (y - t) with hFdef
  have hFconv : F = f ⋆[mul ℂ ℂ] (fun z => u (-z)) := by
    ext t
    simp only [hFdef, convolution_def, mul_apply', neg_sub]
  have hFc : Continuous F := by
    rw [hFconv]
    refine HasCompactSupport.continuous_convolution_right (mul ℂ ℂ) ?_ hloc (u.continuous.comp continuous_neg)
    have := (hφc.comp_left Complex.ofReal_zero).comp_smul (neg_ne_zero.mpr (one_ne_zero (α := ℝ)))
    simpa [hu] using this
  have hFb : ∀ t, ‖F t‖ ≤ C * ∫ y, ‖u y‖ := by
    intro t
    calc ‖F t‖ ≤ ∫ y, C * ‖u (y - t)‖ := by
          refine norm_integral_le_of_norm_le ((u.integrable.comp_sub_right t).norm.const_mul C)
            (Eventually.of_forall fun y => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
      _ = C * ∫ y, ‖u y‖ := by
          rw [integral_const_mul, integral_sub_right_eq_self (fun y => ‖u y‖) t]
  -- `∫ f (ρ_R ⋆ u) = ∫ ρ(s) F(s/R) ds`
  have hF : ∀ R : ℝ, 0 < R → ∫ y, f y * (ρR R ⋆[mul ℂ ℂ] ⇑u) y = ∫ s, (ρ : ℝ → ℂ) s * F (s / R) := by
    intro R hR
    rw [integral_mul_convolution hf hC (integrable_ρR hR.ne') u.integrable]
    have h := Measure.integral_comp_mul_left (fun s => (ρ : ℝ → ℂ) s * F (s / R)) R
    calc ∫ t, ρR R t * ∫ y, f y * u (y - t) = (R : ℂ) * ∫ t, (ρ : ℝ → ℂ) (R * t) * F (R * t / R) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          beta_reduce
          rw [mul_div_cancel_left₀ t hR.ne']
          simp only [ρR, hFdef]
          ring
      _ = ∫ s, (ρ : ℝ → ℂ) s * F (s / R) := by
          rw [h, abs_of_pos (inv_pos.mpr hR), Complex.real_smul, ← mul_assoc]
          push_cast
          rw [mul_inv_cancel₀ (by exact_mod_cast hR.ne'), one_mul]
  -- let `R → ∞`
  have hlim : Tendsto (fun n : ℕ => ∫ s, (ρ : ℝ → ℂ) s * F (s / ((n : ℝ) + 1))) atTop
      (𝓝 (∫ s, (ρ : ℝ → ℂ) s * F 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun s => ‖(ρ : ℝ → ℂ) s‖ * (C * ∫ y, ‖u y‖))
      (fun n => (ρ.continuous.mul (hFc.comp (continuous_id.div_const _))).aestronglyMeasurable)
      (ρ.integrable.norm.mul_const _) (fun n => Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hFb _) (norm_nonneg _)
    · have h0' : Tendsto (fun n : ℕ => s / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have := (tendsto_const_div_atTop_nhds_zero_nat s).comp (tendsto_add_atTop_nat 1)
        refine this.congr fun n => ?_
        simp
      exact tendsto_const_nhds.mul ((hFc.tendsto 0).comp h0')
  have hzero : ∀ n : ℕ, ∫ s, (ρ : ℝ → ℂ) s * F (s / ((n : ℝ) + 1)) = 0 := fun n => by
    rw [← hF _ (by positivity), hR0 _ (by positivity)]
  have hlim0 : ∫ s, (ρ : ℝ → ℂ) s * F 0 = 0 :=
    tendsto_nhds_unique hlim (by simp only [hzero]; exact tendsto_const_nhds)
  rw [integral_mul_const, integral_ρ, one_mul] at hlim0
  rw [← hlim0]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [hu, Complex.real_smul, mul_comm]

/-- **RH ⇒ Salem's condition** for every `1/2 < σ < 1`. -/
theorem salemCondition_of_riemannHypothesis (hRH : RiemannHypothesis) {σ : ℝ} (h1 : 1 / 2 < σ) (h2 : σ < 1) :
    SalemCondition σ := by
  refine salemCondition_of_forall_ne_zero (by linarith) h2 fun t hz => ?_
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have hnt : ¬∃ n : ℕ, (σ : ℂ) + t * I = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hne1 : (σ : ℂ) + t * I ≠ 1 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have := hRH _ hz hnt hne1
  rw [hre] at this
  linarith

/-- **Salem's criterion (1953), both directions.** RH holds iff, for every `1/2 < σ < 1`, every bounded measurable
solution of `∫ e^{−σy} f(y)/(e^{e^{x−y}} + 1) dy = 0` (all real `x`) vanishes almost everywhere. -/
theorem riemannHypothesis_iff_salem :
    RiemannHypothesis ↔ ∀ σ : ℝ, 1 / 2 < σ → σ < 1 → SalemCondition σ :=
  ⟨fun hRH _ h1 h2 => salemCondition_of_riemannHypothesis hRH h1 h2, riemannHypothesis_of_salem⟩

/-- For `0 < σ < 1`, Salem's condition at `σ` holds exactly when ζ has no zero on the line `Re s = σ`. -/
theorem salemCondition_iff {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) :
    SalemCondition σ ↔ ∀ t : ℝ, riemannZeta (σ + t * I) ≠ 0 := by
  refine ⟨fun h t hz => ?_, salemCondition_of_forall_ne_zero h0 h1⟩
  have hre : ((σ : ℂ) + t * I).re = σ := by simp
  have hne1 : (σ : ℂ) + t * I ≠ 1 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have := not_salemCondition_of_zero (by rw [hre]; exact h0) hne1 hz
  rw [hre] at this
  exact this h

end LeanClassics.SalemConverse
