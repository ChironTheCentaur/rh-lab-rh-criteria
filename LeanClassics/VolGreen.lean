/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolGreen.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib
import Zeta23.Analytic.RectangleLogDeriv

/-
Volchkov's criterion, converse, step 1: **Green's identity on a rectangle** for `u = log‖f‖`.

For `f` analytic on a neighbourhood of `Q = [x₀, x₁] × [y₀, y₁]`, zero-free on the border of `Q`,
with zeros `Z ⊆ Q`, and a `C²` weight `ψ : ℂ → ℝ` (real derivatives `Dψ`, `D2ψ`, `D2ψ` continuous):

  ∫∫_Q log‖f‖ · Δψ  =  2π ∑_{ρ ∈ Z} ord_ρ f · ψ(ρ)  +  ∮_{∂Q} (log‖f‖ ∂ₙψ − ψ ∂ₙ log‖f‖)    (`green_rect`)

(`Δψ = D2ψ 1 1 + D2ψ I I`, the flux written out side by side in `flux`). Unconditional.

Proof. Choose a polynomial `P` with `P(ρ) = ψ(ρ)` and `P'(ρ) = ∂ₓψ(ρ) − i ∂ₜψ(ρ)` at every zero
(Hermite interpolation, `exists_hermite`), so `ψ̃ = ψ − Re P` vanishes to second order at the zeros.
The field `V = u ∇ψ̃ − ψ̃ ∇u` is then continuous on `Q` (near a zero of order `n`, `|u| ≤ n|log r| + B`,
`|∇u| ≤ n/r + B`, `|ψ̃| ≤ C r²`, `|∇ψ̃| ≤ C r`), real-differentiable off `Z`, with divergence `u Δψ`
(`Re P` is harmonic); `log‖f‖` is integrable on `Q` (local factorisation `f = (s − ρ)ⁿ h` and
`|log r| ≤ r⁻¹`). Mathlib's divergence theorem gives `∫∫ u Δψ = ∮ V·n`. For the harmonic part,
`∮ (u ∂ₙ Re P − Re P ∂ₙ u) = −2π ∑ ord_ρ f · Re P(ρ)` is the imaginary part of zeta23's weighted
argument principle `rectangleIntegral'_mul_logDeriv` plus the fundamental theorem of calculus for
`log‖f‖ · Im P` around the border (`flux_re_analytic`; a simple-pole weight is `flux_re_pole`).
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral Metric
open scoped Interval

noncomputable section

namespace LeanClassics.Volchkov.Green


/-- The real-linear map `v ↦ Re (v · L)`: the real derivative of `Re G` when `G' = L`. -/
def reD (L : ℂ) : ℂ →L[ℝ] ℝ :=
  reCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) L).restrictScalars ℝ)

/-- The real-linear map `v ↦ Im (v · L)`. -/
def imD (L : ℂ) : ℂ →L[ℝ] ℝ :=
  imCLM.comp ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) L).restrictScalars ℝ)

@[simp] lemma reD_apply (L v : ℂ) : reD L v = (v * L).re := by simp [reD]
@[simp] lemma imD_apply (L v : ℂ) : imD L v = (v * L).im := by simp [imD]

lemma hasFDerivAt_re_of {G : ℂ → ℂ} {L s : ℂ} (h : HasDerivAt G L s) :
    HasFDerivAt (fun z => (G z).re) (reD L) s :=
  reCLM.hasFDerivAt.comp s (h.hasFDerivAt.restrictScalars ℝ)

lemma hasFDerivAt_im_of {G : ℂ → ℂ} {L s : ℂ} (h : HasDerivAt G L s) :
    HasFDerivAt (fun z => (G z).im) (imD L) s :=
  imCLM.hasFDerivAt.comp s (h.hasFDerivAt.restrictScalars ℝ)

/-- The real derivative of `log ‖f‖` at a point where `f` is holomorphic and nonzero. -/
lemma hasFDerivAt_log_norm {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f s) (h0 : f s ≠ 0) :
    HasFDerivAt (fun z => Real.log ‖f z‖) (reD (logDeriv f s)) s := by
  set a : ℂ := f s with ha
  have hslit : f s / a ∈ slitPlane := by rw [← ha, div_self h0]; exact one_mem_slitPlane
  have hG : HasDerivAt (fun z => Complex.log (f z / a)) (deriv f s / a / (f s / a)) s :=
    (hf.hasDerivAt.div_const a).clog hslit
  have hval : deriv f s / a / (f s / a) = logDeriv f s := by
    rw [logDeriv_apply]; field_simp
  rw [hval] at hG
  have h1 := (hasFDerivAt_re_of hG).add_const (Real.log ‖a‖)
  apply h1.congr_of_eventuallyEq
  filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
  rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr h0)]
  ring

/-- Directional form: along `τ ↦ s + τ v`. -/
lemma hasDerivAt_line {φ : ℂ → ℝ} {D : ℂ →L[ℝ] ℝ} {p v : ℂ} {τ : ℝ}
    (h : HasFDerivAt φ D (p + τ * v)) :
    HasDerivAt (fun σ : ℝ => φ (p + σ * v)) (D v) τ := by
  have hl : HasDerivAt (fun σ : ℝ => p + (σ : ℂ) * v) v τ := by
    simpa using ((hasDerivAt_id (τ : ℝ)).ofReal_comp.mul_const v).const_add p
  exact h.comp_hasDerivAt τ hl

/-- The boundary flux `∮ (u ∂ₙφ − φ ∂ₙu) ds` around `[x₀, x₁] × [y₀, y₁]`, with the partial
derivatives supplied as functions. -/
def flux (u ux ut φ φx φt : ℂ → ℝ) (x₀ x₁ y₀ y₁ : ℝ) : ℝ :=
  (∫ y in y₀..y₁, (u (x₁ + y * I) * φx (x₁ + y * I) - φ (x₁ + y * I) * ux (x₁ + y * I)))
  - (∫ y in y₀..y₁, (u (x₀ + y * I) * φx (x₀ + y * I) - φ (x₀ + y * I) * ux (x₀ + y * I)))
  + (∫ x in x₀..x₁, (u (x + y₁ * I) * φt (x + y₁ * I) - φ (x + y₁ * I) * ut (x + y₁ * I)))
  - (∫ x in x₀..x₁, (u (x + y₀ * I) * φt (x + y₀ * I) - φ (x + y₀ * I) * ut (x + y₀ * I)))


/-! ### Sides of a rectangle -/

section sides
variable {x₀ x₁ y₀ y₁ : ℝ}

lemma right_mem_border {y : ℝ} (hy : y ∈ [[y₀, y₁]]) :
    (x₁ : ℂ) + y * I ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I) := by
  right; simp [mem_reProdIm, hy]

lemma left_mem_border {y : ℝ} (hy : y ∈ [[y₀, y₁]]) :
    (x₀ : ℂ) + y * I ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I) := by
  left; left; right; simp [mem_reProdIm, hy]

lemma top_mem_border {x : ℝ} (hx : x ∈ [[x₀, x₁]]) :
    (x : ℂ) + y₁ * I ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I) := by
  left; right; simp [mem_reProdIm, hx]

lemma bot_mem_border {x : ℝ} (hx : x ∈ [[x₀, x₁]]) :
    (x : ℂ) + y₀ * I ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I) := by
  left; left; left; simp [mem_reProdIm, hx]

lemma continuous_vline (x : ℝ) : Continuous (fun y : ℝ => (x : ℂ) + y * I) := by fun_prop
lemma continuous_hline (y : ℝ) : Continuous (fun x : ℝ => (x : ℂ) + y * I) := by fun_prop

end sides


/-! ### The harmonic-weight flux -/

section hw
variable {f g : ℂ → ℂ}

/-- FTC along one side for `W = log‖f‖ · Im g`, along `γ τ = p + τ v`. -/
lemma side_ftc {S : Set ℂ} (hf : ∀ s ∈ S, DifferentiableAt ℂ f s ∧ f s ≠ 0)
    (hg : ∀ s ∈ S, AnalyticAt ℂ g s) (hfc : ContinuousOn (logDeriv f) S)
    (γ : ℝ → ℂ) (p v : ℂ) (hγ : ∀ τ, γ τ = p + τ * v) (a b : ℝ)
    (hS : ∀ τ ∈ [[a, b]], γ τ ∈ S) :
    ∫ τ in a..b, (Real.log ‖f (γ τ)‖ * (v * deriv g (γ τ)).im
        + (g (γ τ)).im * (v * logDeriv f (γ τ)).re)
      = Real.log ‖f (γ b)‖ * (g (γ b)).im - Real.log ‖f (γ a)‖ * (g (γ a)).im := by
  have hγe : γ = fun τ : ℝ => p + τ * v := funext hγ
  subst hγe
  have hγc : Continuous (fun τ : ℝ => p + τ * v) := by fun_prop
  have hmaps : MapsTo (fun τ : ℝ => p + τ * v) [[a, b]] S := fun τ hτ => hS τ hτ
  refine integral_eq_sub_of_hasDerivAt
    (f := fun τ : ℝ => Real.log ‖f (p + τ * v)‖ * (g (p + τ * v)).im) (fun τ hτ => ?_) ?_
  · obtain ⟨h1, h2⟩ := hf _ (hS τ hτ)
    have hu := hasFDerivAt_log_norm h1 h2
    have hgi := hasFDerivAt_im_of (hg _ (hS τ hτ)).differentiableAt.hasDerivAt
    have := hasDerivAt_line (p := p) (v := v) (τ := τ) (hu.mul hgi)
    refine this.congr_deriv ?_
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      reD_apply, imD_apply]
  · apply ContinuousOn.intervalIntegrable
    have hlog : ContinuousOn (fun s => Real.log ‖f s‖) S := fun s hs =>
      ((hf s hs).1.continuousAt.norm.log (norm_ne_zero_iff.2 (hf s hs).2)).continuousWithinAt
    have hgc : ContinuousOn g S := fun s hs => (hg s hs).continuousAt.continuousWithinAt
    have hdg : ContinuousOn (deriv g) S := fun s hs =>
      (hg s hs).deriv.continuousAt.continuousWithinAt
    refine ((hlog.comp hγc.continuousOn hmaps).mul ?_).add ((?_ : ContinuousOn _ _).mul ?_)
    · exact (continuous_im.comp_continuousOn
        (continuousOn_const.mul (hdg.comp hγc.continuousOn hmaps)))
    · exact continuous_im.comp_continuousOn (hgc.comp hγc.continuousOn hmaps)
    · exact continuous_re.comp_continuousOn
        (continuousOn_const.mul (hfc.comp hγc.continuousOn hmaps))

/-- `Im (v · ∫ F) = ∫ Im (v · F)` for a continuous integrand. -/
lemma im_mul_integral {F : ℝ → ℂ} {a b : ℝ} (hF : ContinuousOn F [[a, b]]) (v : ℂ) :
    (v * ∫ τ in a..b, F τ).im = ∫ τ in a..b, (v * F τ).im := by
  rw [← intervalIntegral.integral_const_mul]
  exact (imCLM.intervalIntegral_comp_comm
    ((continuousOn_const.mul hF).intervalIntegrable)).symm

/-- **Harmonic-weight flux from a rectangle integral.** If `f` and `g` are analytic at every point of
the border of `[x₀, x₁] × [y₀, y₁]`, `f ≠ 0` there, and `∮ g · f'/f = 2πi S`, then
`∮ (log‖f‖ ∂ₙ Re g − Re g ∂ₙ log‖f‖) ds = −2π Re S`. -/
theorem flux_re_of_rectInt {x₀ x₁ y₀ y₁ : ℝ}
    (hfB : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), AnalyticAt ℂ f s)
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (hgB : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), AnalyticAt ℂ g s) (S : ℂ)
    (hRI : RectangleIntegral (fun s => g s * logDeriv f s) (x₀ + y₀ * I) (x₁ + y₁ * I)
      = 2 * Real.pi * I * S) :
    flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re) (fun s => -(logDeriv f s).im)
      (fun s => (g s).re) (fun s => (deriv g s).re) (fun s => -(deriv g s).im) x₀ x₁ y₀ y₁
      = -(2 * Real.pi * S.re) := by
  set z : ℂ := x₀ + y₀ * I with hz
  set w : ℂ := x₁ + y₁ * I with hw
  set B := RectangleBorder z w with hB
  have hzre : z.re = x₀ := by simp [hz]
  have hzim : z.im = y₀ := by simp [hz]
  have hwre : w.re = x₁ := by simp [hw]
  have hwim : w.im = y₁ := by simp [hw]
  set F : ℂ → ℂ := fun s => g s * logDeriv f s with hF
  -- regularity on the border
  have hfB' : ∀ s ∈ B, DifferentiableAt ℂ f s ∧ f s ≠ 0 := fun s hs =>
    ⟨(hfB s hs).differentiableAt, hborder s hs⟩
  have hLc : ContinuousOn (logDeriv f) B := fun s hs => by
    have hd : DifferentiableAt ℂ (deriv f) s := (hfB s hs).deriv.differentiableAt
    have : ContinuousAt (fun s => deriv f s / f s) s :=
      hd.continuousAt.div (hfB s hs).continuousAt (hborder s hs)
    exact this.continuousWithinAt
  have hFc : ContinuousOn F B := fun s hs =>
    ((hgB s hs).continuousAt.continuousWithinAt).mul (hLc s hs)
  -- the four sides
  have sR : ∀ y ∈ [[y₀, y₁]], (x₁ : ℂ) + y * I ∈ B := fun y hy => right_mem_border hy
  have sL : ∀ y ∈ [[y₀, y₁]], (x₀ : ℂ) + y * I ∈ B := fun y hy => left_mem_border hy
  have sT : ∀ x ∈ [[x₀, x₁]], (x : ℂ) + y₁ * I ∈ B := fun x hx => top_mem_border hx
  have sB : ∀ x ∈ [[x₀, x₁]], (x : ℂ) + y₀ * I ∈ B := fun x hx => bot_mem_border hx
  have fR := side_ftc hfB' hgB hLc (fun y : ℝ => (x₁ : ℂ) + y * I) x₁ I (fun _ => rfl) y₀ y₁ sR
  have fL := side_ftc hfB' hgB hLc (fun y : ℝ => (x₀ : ℂ) + y * I) x₀ I (fun _ => rfl) y₀ y₁ sL
  have fT := side_ftc hfB' hgB hLc (fun x : ℝ => (x : ℂ) + y₁ * I) (y₁ * I) 1
    (fun _ => by ring) x₀ x₁ sT
  have fB := side_ftc hfB' hgB hLc (fun x : ℝ => (x : ℂ) + y₀ * I) (y₀ * I) 1
    (fun _ => by ring) x₀ x₁ sB
  -- continuity of the side integrands
  have hu : ContinuousOn (fun s => Real.log ‖f s‖) B := fun s hs =>
    ((hfB' s hs).1.continuousAt.norm.log (norm_ne_zero_iff.2 (hfB' s hs).2)).continuousWithinAt
  have hgc : ContinuousOn g B := fun s hs => (hgB s hs).continuousAt.continuousWithinAt
  have hdg : ContinuousOn (deriv g) B := fun s hs =>
    (hgB s hs).deriv.continuousAt.continuousWithinAt
  have gen : ∀ (γ : ℝ → ℂ) (p v : ℂ), (∀ τ, γ τ = p + τ * v) → ∀ a b : ℝ,
      (∀ τ ∈ [[a, b]], γ τ ∈ B) →
      ∫ τ in a..b, ((Real.log ‖f (γ τ)‖ * (v * deriv g (γ τ)).im
        + (g (γ τ)).im * (v * logDeriv f (γ τ)).re) - (v * F (γ τ)).im)
      = (Real.log ‖f (γ b)‖ * (g (γ b)).im - Real.log ‖f (γ a)‖ * (g (γ a)).im)
        - (v * ∫ τ in a..b, F (γ τ)).im := by
    intro γ p v hγ a b hS
    have hγc : Continuous γ := by rw [funext hγ]; fun_prop
    have hcF : ContinuousOn (fun τ => F (γ τ)) [[a, b]] := hFc.comp hγc.continuousOn hS
    have h1 : IntervalIntegrable (fun τ => Real.log ‖f (γ τ)‖ * (v * deriv g (γ τ)).im
        + (g (γ τ)).im * (v * logDeriv f (γ τ)).re) volume a b := by
      apply ContinuousOn.intervalIntegrable
      refine ((hu.comp hγc.continuousOn hS).mul ?_).add ((?_ : ContinuousOn _ _).mul ?_)
      · exact continuous_im.comp_continuousOn
          (continuousOn_const.mul (hdg.comp hγc.continuousOn hS))
      · exact continuous_im.comp_continuousOn (hgc.comp hγc.continuousOn hS)
      · exact continuous_re.comp_continuousOn
          (continuousOn_const.mul (hLc.comp hγc.continuousOn hS))
    have h2 : IntervalIntegrable (fun τ => (v * F (γ τ)).im) volume a b :=
      (continuous_im.comp_continuousOn (continuousOn_const.mul hcF)).intervalIntegrable
    rw [integral_sub h1 h2, side_ftc hfB' hgB hLc γ p v hγ a b hS, im_mul_integral hcF]
  have gR := gen (fun y : ℝ => (x₁ : ℂ) + y * I) x₁ I (fun _ => rfl) y₀ y₁ sR
  have gL := gen (fun y : ℝ => (x₀ : ℂ) + y * I) x₀ I (fun _ => rfl) y₀ y₁ sL
  have gT := gen (fun x : ℝ => (x : ℂ) + y₁ * I) (y₁ * I) 1 (fun _ => by ring) x₀ x₁ sT
  have gB := gen (fun x : ℝ => (x : ℂ) + y₀ * I) (y₀ * I) 1 (fun _ => by ring) x₀ x₁ sB
  have eV : ∀ s : ℂ, Real.log ‖f s‖ * (deriv g s).re - (g s).re * (logDeriv f s).re
      = (Real.log ‖f s‖ * (I * deriv g s).im + (g s).im * (I * logDeriv f s).re)
        - (I * F s).im := by
    intro s; simp only [hF, mul_re, mul_im, I_re, I_im]; ring
  have eH : ∀ s : ℂ, Real.log ‖f s‖ * -(deriv g s).im - (g s).re * -(logDeriv f s).im
      = -((Real.log ‖f s‖ * (1 * deriv g s).im + (g s).im * (1 * logDeriv f s).re)
        - (1 * F s).im) := by
    intro s; simp only [hF, mul_re, mul_im, one_re, one_im]; ring
  have hfl : flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re)
      (fun s => -(logDeriv f s).im) (fun s => (g s).re) (fun s => (deriv g s).re)
      (fun s => -(deriv g s).im) x₀ x₁ y₀ y₁ = -(RectangleIntegral F z w).im := by
    simp only [flux, eV, eH, intervalIntegral.integral_neg, gR, gL, gT, gB]
    simp only [RectangleIntegral, HIntegral, VIntegral, hzre, hzim, hwre, hwim, smul_eq_mul,
      sub_im, add_im, one_mul]
    ring
  rw [hfl, hRI]
  have e : (2 * (Real.pi : ℂ) * I * S) = ((2 * Real.pi : ℝ) : ℂ) * (I * S) := by
    push_cast; ring
  rw [e, Complex.im_ofReal_mul, I_mul_im]

/-- **Harmonic-weight flux, analytic weight.** For `f, g` analytic on a neighbourhood of the
rectangle `[x₀, x₁] × [y₀, y₁]`, `f ≠ 0` on its border and `Z` its zeros:
`∮ (log‖f‖ ∂ₙ Re g − Re g ∂ₙ log‖f‖) ds = −2π ∑_{ρ ∈ Z} ord_ρ f · Re g(ρ)`. -/
theorem flux_re_analytic {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hg : AnalyticOnNhd ℂ g (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) :
    flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re) (fun s => -(logDeriv f s).im)
      (fun s => (g s).re) (fun s => (deriv g s).re) (fun s => -(deriv g s).im) x₀ x₁ y₀ y₁
      = -(2 * Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (g ρ).re) := by
  have hBR := rectangleBorder_subset_rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)
  have key := Zeta23.Analytic.rectangleIntegral'_mul_logDeriv (z := x₀ + y₀ * I)
    (w := x₁ + y₁ * I) (by simpa using hx) (by simpa using hy) hf hg hborder Z hZ hZsub
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [flux_re_of_rectInt (fun s hs => hf s (hBR hs)) hborder (fun s hs => hg s (hBR hs))
    (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ) (by
      rw [← key, RectangleIntegral', smul_eq_mul]; field_simp), Complex.re_sum]
  congr 2
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← ofReal_natCast, Complex.re_ofReal_mul]


/-- Zeros of `f` inside the rectangle are interior points (the border is zero-free). -/
lemma zero_interior {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0) {ρ : ℂ} (hρR : ρ ∈ Rectangle z w)
    (hfρ : f ρ = 0) : Rectangle z w ∈ 𝓝 ρ := by
  have hρB : ρ ∉ RectangleBorder z w := fun h => hborder ρ h hfρ
  obtain ⟨h1, h2⟩ := hρR
  have h1' : z.re ≤ ρ.re ∧ ρ.re ≤ w.re := by simpa [uIcc_of_le hre] using h1
  have h2' : z.im ≤ ρ.im ∧ ρ.im ≤ w.im := by simpa [uIcc_of_le him] using h2
  simp only [RectangleBorder, mem_union, mem_reProdIm, mem_singleton_iff, not_or] at hρB
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩ := hρB
  rw [rectangle_mem_nhds_iff, mem_reProdIm, uIoo_of_le hre, uIoo_of_le him]
  refine ⟨⟨lt_of_le_of_ne h1'.1 (fun h => hb2 ⟨h.symm, h2⟩),
    lt_of_le_of_ne h1'.2 (fun h => hb4 ⟨h, h2⟩)⟩,
    ⟨lt_of_le_of_ne h2'.1 (fun h => hb1 ⟨h1, h.symm⟩),
    lt_of_le_of_ne h2'.2 (fun h => hb3 ⟨h1, h⟩)⟩⟩

/-- Near a zero `ρ` of `f` at which `g` is analytic, `g · f'/f − ord·g(ρ)/(s − ρ)` is bounded
(zeta23's computation, `rectangleIntegral'_mul_logDeriv_of_poles`). -/
lemma near_zero_bound {ρ : ℂ} (hfa : AnalyticAt ℂ f ρ) (hga : AnalyticAt ℂ g ρ) :
    ((fun s => g s * logDeriv f s) - fun s => (analyticOrderNatAt f ρ : ℂ) * g ρ / (s - ρ))
      =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := by
  by_cases htop : analyticOrderAt f ρ = ⊤
  · have h0 : ∀ᶠ s in 𝓝 ρ, f s = 0 := analyticOrderAt_eq_top.mp htop
    have hO : (fun _ : ℂ => (0 : ℂ)) =O[𝓝[≠] ρ] (1 : ℂ → ℂ) := Asymptotics.isBigO_zero _ _
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (h0.eventually_nhds)] with s hs
    have hs' : f =ᶠ[𝓝 s] fun _ => (0 : ℂ) := hs
    have hds : deriv f s = 0 := by rw [hs'.deriv_eq]; simp
    simp [logDeriv_apply, hds, analyticOrderNatAt, htop]
  obtain ⟨h, hh, hh0, hfh⟩ := hfa.analyticOrderAt_ne_top.mp htop
  have hh_ne : ∀ᶠ s in 𝓝 ρ, h s ≠ 0 := hh.continuousAt.eventually_ne hh0
  have h2 : ∀ᶠ s in 𝓝 ρ, f =ᶠ[𝓝 s] (fun s => (s - ρ) ^ analyticOrderNatAt f ρ • h s) :=
    hfh.eventually_nhds
  have h3 : ∀ᶠ s in 𝓝 ρ, AnalyticAt ℂ h s := hh.eventually_analyticAt
  have hexp : ∀ᶠ s in 𝓝[≠] ρ,
      (analyticOrderNatAt f ρ : ℂ) * ((g s - g ρ) / (s - ρ)) + g s * logDeriv h s
        = ((fun s => g s * logDeriv f s)
            - fun s => (analyticOrderNatAt f ρ : ℂ) * g ρ / (s - ρ)) s := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h2,
      mem_nhdsWithin_of_mem_nhds hh_ne, mem_nhdsWithin_of_mem_nhds h3]
      with s hs hfs hhs hhas
    have hsq : s - ρ ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
    have hld : logDeriv f s = (analyticOrderNatAt f ρ : ℂ) / (s - ρ) + logDeriv h s := by
      have e1 : logDeriv f s
          = logDeriv (fun s => (s - ρ) ^ analyticOrderNatAt f ρ * h s) s := by
        simp only [logDeriv_apply, hfs.deriv_eq, hfs.self_of_nhds, smul_eq_mul]
      erw [e1, logDeriv_mul (f := fun s : ℂ => (s - ρ) ^ analyticOrderNatAt f ρ) (g := h) s
        (pow_ne_zero _ hsq) hhs (by fun_prop) hhas.differentiableAt]
      have e2 : logDeriv (fun s : ℂ => (s - ρ) ^ analyticOrderNatAt f ρ) s
          = (analyticOrderNatAt f ρ : ℂ) / (s - ρ) := by
        rw [show (fun s : ℂ => (s - ρ) ^ analyticOrderNatAt f ρ)
            = (fun x : ℂ => x ^ analyticOrderNatAt f ρ) ∘ (fun s => s - ρ) from rfl,
          logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
        simp
      rw [e2]
    simp only [Pi.sub_apply, hld]
    field_simp
    ring
  have hslope : Tendsto (fun s => (g s - g ρ) / (s - ρ)) (𝓝[≠] ρ) (𝓝 (deriv g ρ)) := by
    have := hasDerivAt_iff_tendsto_slope.mp hga.differentiableAt.hasDerivAt
    simpa only [slope_fun_def_field] using this
  have hcont : Tendsto (fun s => g s * logDeriv h s) (𝓝[≠] ρ) (𝓝 (g ρ * logDeriv h ρ)) := by
    have : ContinuousAt (fun s => g s * logDeriv h s) ρ := by
      show ContinuousAt (fun s => g s * (deriv h s / h s)) ρ
      exact hga.continuousAt.mul (hh.deriv.continuousAt.div hh.continuousAt hh0)
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have hO : (fun s => (analyticOrderNatAt f ρ : ℂ) * ((g s - g ρ) / (s - ρ))
      + g s * logDeriv h s) =O[𝓝[≠] ρ] (1 : ℂ → ℂ) :=
    ((hslope.const_mul (analyticOrderNatAt f ρ : ℂ)).add hcont).isBigO_one ℂ
  exact hO.congr' hexp EventuallyEq.rfl


/-- **Rectangle integral against a simple-pole weight.** -/
theorem rectInt_pole {z w s₀ A : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hf : AnalyticOnNhd ℂ f (Rectangle z w)) (hborder : ∀ s ∈ RectangleBorder z w, f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle z w, f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle z w) (hs₀ : Rectangle z w ∈ 𝓝 s₀) (hfs₀ : f s₀ ≠ 0) :
    RectangleIntegral' (fun s => A / (s - s₀) * logDeriv f s) z w
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * (A / (ρ - s₀)) + A * logDeriv f s₀ := by
  classical
  have hs₀R : s₀ ∈ Rectangle z w := mem_of_mem_nhds hs₀
  have hs₀Z : s₀ ∉ Z := fun h => hfs₀ ((hZ s₀ hs₀R).mpr h)
  have hZf : ∀ ρ ∈ Z, f ρ = 0 := fun ρ hρ => (hZ ρ (hZsub hρ)).mpr hρ
  set R : ℂ → ℂ := fun p => if p = s₀ then A * logDeriv f s₀
    else (analyticOrderNatAt f p : ℂ) * (A / (p - s₀)) with hR
  have key := Zeta23.Analytic.residueTheorem_finset (f := fun s => A / (s - s₀) * logDeriv f s)
    hre him (insert s₀ Z) R ?hint ?holo ?near
  · rw [key, Finset.sum_insert hs₀Z, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun ρ hρ => by
        simp [hR, show ρ ≠ s₀ from fun h => hs₀Z (h ▸ hρ)]
    · simp [hR]
  case hint =>
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hs₀
    · exact zero_interior hre him hborder (hZsub hq) (hZf q hq)
  case holo =>
    intro s hs
    have hss₀ : s ≠ s₀ := fun h => hs.2 (by simp [h])
    have hsZ : s ∉ Z := fun h => hs.2 (by simp [h])
    have hfs : f s ≠ 0 := fun h => hsZ ((hZ s hs.1).mp h)
    have hfa := hf s hs.1
    apply DifferentiableAt.differentiableWithinAt
    show DifferentiableAt ℂ (fun s => A / (s - s₀) * (deriv f s / f s)) s
    have : s - s₀ ≠ 0 := sub_ne_zero.mpr hss₀
    exact ((differentiableAt_const A).div ((differentiableAt_id (x := s)).sub
      (differentiableAt_const s₀)) this).mul
      (hfa.deriv.differentiableAt.div hfa.differentiableAt hfs)
  case near =>
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · -- the pole of the weight
      have hfa := hf q hs₀R
      have hL : DifferentiableAt ℂ (logDeriv f) q := by
        have : logDeriv f = fun s => deriv f s / f s := by funext s; rw [logDeriv_apply]
        rw [this]; exact hfa.deriv.differentiableAt.div hfa.differentiableAt hfs₀
      have hslope : Tendsto (fun s => (logDeriv f s - logDeriv f q) / (s - q)) (𝓝[≠] q)
          (𝓝 (deriv (logDeriv f) q)) := by
        have := hasDerivAt_iff_tendsto_slope.mp hL.hasDerivAt
        simpa only [slope_fun_def_field] using this
      have hO := (hslope.const_mul A).isBigO_one ℂ
      refine hO.congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hsq : s - q ≠ 0 := sub_ne_zero.mpr (by simpa using hs)
      simp only [Pi.sub_apply, hR, if_pos rfl]
      field_simp
    · -- a zero of f
      have hqs₀ : q ≠ s₀ := fun h => hs₀Z (h ▸ hq)
      have hga : AnalyticAt ℂ (fun s => A / (s - s₀)) q := by
        have : q - s₀ ≠ 0 := sub_ne_zero.mpr hqs₀
        exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) this
      have := near_zero_bound (g := fun s => A / (s - s₀)) (hf q (hZsub hq)) hga
      simpa [hR, hqs₀] using this


/-- **Harmonic-weight flux, simple-pole weight** `A / (s − s₀)`, `s₀` interior, `f(s₀) ≠ 0`. -/
theorem flux_re_pole {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) {s₀ A : ℂ}
    (hs₀ : Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I) ∈ 𝓝 s₀) (hfs₀ : f s₀ ≠ 0) :
    flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re) (fun s => -(logDeriv f s).im)
      (fun s => (A / (s - s₀)).re) (fun s => (deriv (fun s => A / (s - s₀)) s).re)
      (fun s => -(deriv (fun s => A / (s - s₀)) s).im) x₀ x₁ y₀ y₁
      = -(2 * Real.pi * (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * (A / (ρ - s₀))
          + A * logDeriv f s₀).re) := by
  have hBR := rectangleBorder_subset_rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)
  have key := rectInt_pole (z := x₀ + y₀ * I) (w := x₁ + y₁ * I) (A := A)
    (by simpa using hx) (by simpa using hy) hf hborder Z hZ hZsub hs₀ hfs₀
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  refine flux_re_of_rectInt (g := fun s => A / (s - s₀)) (fun s hs => hf s (hBR hs)) hborder
    (fun s hs => ?_) _ (by rw [← key, RectangleIntegral', smul_eq_mul]; field_simp)
  have : s - s₀ ≠ 0 := sub_ne_zero.mpr fun h =>
    not_mem_rectangleBorder_of_rectangle_mem_nhds hs₀ (h ▸ hs)
  exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) this

end hw



lemma norm_sub_le_of_mem_segment' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a s z : E} (hz : z ∈ segment ℝ a s) : ‖z - a‖ ≤ ‖s - a‖ := by
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact mul_le_of_le_one_left (norm_nonneg _) ht1

section taylorC
variable {F F' F'' : ℂ → ℂ} {U : Set ℂ} {a s : ℂ} {M : ℝ}

/-- Lipschitz bound for `F'` from a bound on `F''` on a convex set. -/
lemma lip_of_deriv2 (hU : Convex ℝ U) (h2 : ∀ z ∈ U, HasDerivAt F' (F'' z) z)
    (hM : ∀ z ∈ U, ‖F'' z‖ ≤ M) (ha : a ∈ U) (hs : s ∈ U) : ‖F' s - F' a‖ ≤ M * ‖s - a‖ :=
  hU.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (h2 z hz).hasDerivWithinAt) hM ha hs

/-- Second-order Taylor bound from a bound on `F''` on a convex set. -/
lemma taylor2 (hU : Convex ℝ U) (h1 : ∀ z ∈ U, HasDerivAt F (F' z) z)
    (h2 : ∀ z ∈ U, HasDerivAt F' (F'' z) z) (hM : ∀ z ∈ U, ‖F'' z‖ ≤ M) (ha : a ∈ U)
    (hs : s ∈ U) : ‖F s - F a - F' a * (s - a)‖ ≤ M * ‖s - a‖ ^ 2 := by
  have hSU : segment ℝ a s ⊆ U := hU.segment_subset ha hs
  have hd : ∀ z ∈ segment ℝ a s, HasDerivWithinAt (fun z => F z - F' a * z) (F' z - F' a)
      (segment ℝ a s) z := by
    intro z hz
    have := ((h1 z (hSU hz)).sub ((hasDerivAt_id' z).const_mul (F' a)))
    rw [mul_one] at this
    exact this.hasDerivWithinAt
  have hb : ∀ z ∈ segment ℝ a s, ‖F' z - F' a‖ ≤ M * ‖s - a‖ := by
    intro z hz
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM a ha)
    exact (lip_of_deriv2 hU h2 hM ha (hSU hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment' hz) hM0)
  have := (convex_segment a s).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_segment ℝ a s) (right_mem_segment ℝ a s)
  calc ‖F s - F a - F' a * (s - a)‖ = ‖(F s - F' a * s) - (F a - F' a * a)‖ := by ring_nf
    _ ≤ M * ‖s - a‖ * ‖s - a‖ := this
    _ = M * ‖s - a‖ ^ 2 := by ring

end taylorC

section taylorF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℝ} {DF : E → E →L[ℝ] ℝ}
  {D2F : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {a s : E} {M : ℝ}

/-- Lipschitz bound for the derivative from a bound on the second derivative. -/
lemma lip_of_fderiv2 (hU : Convex ℝ U) (h2 : ∀ z ∈ U, HasFDerivAt DF (D2F z) z)
    (hM : ∀ z ∈ U, ‖D2F z‖ ≤ M) (ha : a ∈ U) (hs : s ∈ U) : ‖DF s - DF a‖ ≤ M * ‖s - a‖ :=
  hU.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz => (h2 z hz).hasFDerivWithinAt)
    hM ha hs

/-- Second-order Taylor bound for a real function on a normed space. -/
lemma taylor2_fderiv (hU : Convex ℝ U) (h1 : ∀ z ∈ U, HasFDerivAt F (DF z) z)
    (h2 : ∀ z ∈ U, HasFDerivAt DF (D2F z) z) (hM : ∀ z ∈ U, ‖D2F z‖ ≤ M) (ha : a ∈ U)
    (hs : s ∈ U) : |F s - F a - DF a (s - a)| ≤ M * ‖s - a‖ ^ 2 := by
  have hSU : segment ℝ a s ⊆ U := hU.segment_subset ha hs
  have hd : ∀ z ∈ segment ℝ a s, HasFDerivWithinAt (fun z => F z - DF a z) (DF z - DF a)
      (segment ℝ a s) z := fun z hz =>
    ((h1 z (hSU hz)).sub (DF a).hasFDerivAt).hasFDerivWithinAt
  have hb : ∀ z ∈ segment ℝ a s, ‖DF z - DF a‖ ≤ M * ‖s - a‖ := by
    intro z hz
    have hM0 : 0 ≤ M := (norm_nonneg (D2F a)).trans (hM a ha)
    exact (lip_of_fderiv2 hU h2 hM ha (hSU hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment' hz) hM0)
  have := (convex_segment a s).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (left_mem_segment ℝ a s) (right_mem_segment ℝ a s)
  rw [Real.norm_eq_abs] at this
  calc |F s - F a - DF a (s - a)| = |(F s - DF a s) - (F a - DF a a)| := by
        rw [map_sub]; ring_nf
    _ ≤ M * ‖s - a‖ * ‖s - a‖ := this
    _ = M * ‖s - a‖ ^ 2 := by ring

end taylorF

/-- A real-linear functional on `ℂ` in coordinates. -/
lemma clm_apply_coords (L : ℂ →L[ℝ] ℝ) (v : ℂ) : L v = v.re * L 1 + v.im * L I := by
  have hv : v = v.re • (1 : ℂ) + v.im • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]


open Polynomial in
theorem exists_hermite (Z : Finset ℂ) (a b : ℂ → ℂ) :
    ∃ P : ℂ[X], ∀ ρ ∈ Z, P.eval ρ = a ρ ∧ (derivative P).eval ρ = b ρ := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p Z hp ih =>
    obtain ⟨P, hP⟩ := ih
    set Q : ℂ[X] := ∏ ρ ∈ Z, (X - C ρ) ^ 2 with hQ
    have hQp : Q.eval p ≠ 0 := by
      rw [hQ, eval_prod]
      refine Finset.prod_ne_zero_iff.2 fun ρ hρ => ?_
      simp only [eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ (sub_ne_zero.2 fun h => hp (h ▸ hρ))
    have hQρ : ∀ ρ ∈ Z, Q.eval ρ = 0 ∧ (derivative Q).eval ρ = 0 := by
      intro ρ hρ
      have hfac : Q = (X - C ρ) ^ 2 * ∏ σ ∈ Z.erase ρ, (X - C σ) ^ 2 := by
        rw [hQ, Finset.mul_prod_erase Z (fun σ => (X - C σ) ^ 2) hρ]
      rw [hfac]
      simp [derivative_mul, derivative_pow]
    set α := (a p - P.eval p) / Q.eval p
    set β := (b p - (derivative P).eval p - (derivative Q).eval p * α) / Q.eval p
    refine ⟨P + Q * (C α + C β * (X - C p)), fun ρ hρ => ?_⟩
    rcases Finset.mem_insert.1 hρ with rfl | hρ
    · constructor
      · simp only [eval_add, eval_mul, eval_C, eval_sub, eval_X, sub_self, mul_zero, add_zero]
        simp only [α]; field_simp; ring
      · simp only [derivative_add, derivative_mul, derivative_C, derivative_X, derivative_sub,
          zero_mul, zero_add, sub_zero, mul_one, eval_add, eval_mul, eval_C, eval_sub, eval_X,
          sub_self, mul_zero, add_zero]
        simp only [β, α]; field_simp; ring
    · obtain ⟨h1, h2⟩ := hP ρ hρ
      obtain ⟨q1, q2⟩ := hQρ ρ hρ
      constructor
      · simp [h1, q1]
      · simp [derivative_mul, h2, q1, q2]


/-! ### The Green field for a `C²` weight -/

section green
open Polynomial
variable {f : ℂ → ℂ} {ψ : ℂ → ℝ} {Dψ : ℂ → ℂ →L[ℝ] ℝ} {D2ψ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
  {P : ℂ[X]}

/-- `ψ̃ = ψ − Re P` and its partial derivatives. -/
def gψ (ψ : ℂ → ℝ) (P : ℂ[X]) (s : ℂ) : ℝ := ψ s - (P.eval s).re
def gψx (Dψ : ℂ → ℂ →L[ℝ] ℝ) (P : ℂ[X]) (s : ℂ) : ℝ := Dψ s 1 - ((derivative P).eval s).re
def gψt (Dψ : ℂ → ℂ →L[ℝ] ℝ) (P : ℂ[X]) (s : ℂ) : ℝ := Dψ s I + ((derivative P).eval s).im

/-- The field `V = u ∇ψ̃ − ψ̃ ∇u`, `u = log ‖f‖`. -/
def gV1 (f : ℂ → ℂ) (ψ : ℂ → ℝ) (Dψ : ℂ → ℂ →L[ℝ] ℝ) (P : ℂ[X]) (s : ℂ) : ℝ :=
  Real.log ‖f s‖ * gψx Dψ P s - gψ ψ P s * (logDeriv f s).re
def gV2 (f : ℂ → ℂ) (ψ : ℂ → ℝ) (Dψ : ℂ → ℂ →L[ℝ] ℝ) (P : ℂ[X]) (s : ℂ) : ℝ :=
  Real.log ‖f s‖ * gψt Dψ P s - gψ ψ P s * (-(logDeriv f s).im)

/-- Derivatives of the partial derivatives of `ψ̃`. -/
def gDx (Dψ : ℂ → ℂ →L[ℝ] ℝ) (D2ψ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (P : ℂ[X]) (s : ℂ) : ℂ →L[ℝ] ℝ :=
  ((Dψ s).comp (0 : ℂ →L[ℝ] ℂ) + (D2ψ s).flip 1) - reD ((derivative (derivative P)).eval s)
def gDt (Dψ : ℂ → ℂ →L[ℝ] ℝ) (D2ψ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (P : ℂ[X]) (s : ℂ) : ℂ →L[ℝ] ℝ :=
  ((Dψ s).comp (0 : ℂ →L[ℝ] ℂ) + (D2ψ s).flip I) + imD ((derivative (derivative P)).eval s)

/-- The real derivatives of the field. -/
def gV1' (f : ℂ → ℂ) (ψ : ℂ → ℝ) (Dψ : ℂ → ℂ →L[ℝ] ℝ) (D2ψ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (P : ℂ[X]) (s : ℂ) : ℂ →L[ℝ] ℝ :=
  (Real.log ‖f s‖ • gDx Dψ D2ψ P s + gψx Dψ P s • reD (logDeriv f s))
  - (gψ ψ P s • reD (deriv (logDeriv f) s)
      + (logDeriv f s).re • (Dψ s - reD ((derivative P).eval s)))
def gV2' (f : ℂ → ℂ) (ψ : ℂ → ℝ) (Dψ : ℂ → ℂ →L[ℝ] ℝ) (D2ψ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ)
    (P : ℂ[X]) (s : ℂ) : ℂ →L[ℝ] ℝ :=
  (Real.log ‖f s‖ • gDt Dψ D2ψ P s + gψt Dψ P s • reD (logDeriv f s))
  - (gψ ψ P s • (-imD (deriv (logDeriv f) s))
      + (-(logDeriv f s).im) • (Dψ s - reD ((derivative P).eval s)))

lemma hasDerivAt_eval (Q : ℂ[X]) (s : ℂ) :
    HasDerivAt (fun z => Q.eval z) ((derivative Q).eval s) s :=
  Q.hasDerivAt s

lemma hasFDerivAt_gV (hψ : ∀ s, HasFDerivAt ψ (Dψ s) s)
    (hDψ : ∀ s, HasFDerivAt Dψ (D2ψ s) s) {s : ℂ} (hfa : AnalyticAt ℂ f s) (h0 : f s ≠ 0) :
    HasFDerivAt (gV1 f ψ Dψ P) (gV1' f ψ Dψ D2ψ P s) s ∧
      HasFDerivAt (gV2 f ψ Dψ P) (gV2' f ψ Dψ D2ψ P s) s := by
  have hu := hasFDerivAt_log_norm hfa.differentiableAt h0
  have hL : HasDerivAt (logDeriv f) (deriv (logDeriv f) s) s := by
    have : logDeriv f = fun z => deriv f z / f z := by funext z; rw [logDeriv_apply]
    have hd : DifferentiableAt ℂ (logDeriv f) s := by
      rw [this]; exact hfa.deriv.differentiableAt.div hfa.differentiableAt h0
    exact hd.hasDerivAt
  have hux := hasFDerivAt_re_of hL
  have hut := (hasFDerivAt_im_of hL).neg
  have hP1 := hasFDerivAt_re_of (hasDerivAt_eval P s)
  have hP2 := hasFDerivAt_re_of (hasDerivAt_eval (derivative P) s)
  have hP2i := hasFDerivAt_im_of (hasDerivAt_eval (derivative P) s)
  have hD1 : HasFDerivAt (fun z => Dψ z 1) ((Dψ s).comp (0 : ℂ →L[ℝ] ℂ) + (D2ψ s).flip 1) s :=
    (hDψ s).clm_apply (hasFDerivAt_const 1 s)
  have hDI : HasFDerivAt (fun z => Dψ z I) ((Dψ s).comp (0 : ℂ →L[ℝ] ℂ) + (D2ψ s).flip I) s :=
    (hDψ s).clm_apply (hasFDerivAt_const I s)
  have hg : HasFDerivAt (gψ ψ P) (Dψ s - reD ((derivative P).eval s)) s := (hψ s).sub hP1
  have hgx : HasFDerivAt (gψx Dψ P) (gDx Dψ D2ψ P s) s := hD1.sub hP2
  have hgt : HasFDerivAt (gψt Dψ P) (gDt Dψ D2ψ P s) s := hDI.add hP2i
  exact ⟨(hu.mul hgx).sub (hg.mul hux), (hu.mul hgt).sub (hg.mul hut)⟩

/-- The divergence of `V` is `u Δψ`. -/
lemma gV_div (s : ℂ) :
    gV1' f ψ Dψ D2ψ P s 1 + gV2' f ψ Dψ D2ψ P s I
      = Real.log ‖f s‖ * (D2ψ s 1 1 + D2ψ s I I) := by
  simp only [gV1', gV2', gDx, gDt, gψx, gψt, gψ, FunLike.coe_add, FunLike.coe_sub,
    FunLike.coe_smul, FunLike.coe_neg, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
    smul_eq_mul, reD_apply, imD_apply, ContinuousLinearMap.comp_zero,
    ContinuousLinearMap.flip_apply, one_mul, mul_re, mul_im, I_re, I_im, zero_add]
  ring

end green

/-! ### Local structure at a zero -/

section zlocal
variable {f : ℂ → ℂ}

/-- A zero of `f` interior to a set on which the zeros form a finite set has finite order. -/
lemma order_ne_top_of_finite {R : Set ℂ} (Z : Finset ℂ) (hZ : ∀ s ∈ R, f s = 0 ↔ s ∈ Z)
    {ρ : ℂ} (hR : R ∈ 𝓝 ρ) : analyticOrderAt f ρ ≠ ⊤ := by
  intro htop
  have h0 : ∀ᶠ s in 𝓝 ρ, f s = 0 := analyticOrderAt_eq_top.mp htop
  have h1 : ∀ᶠ s in 𝓝[≠] ρ, s ∈ Z :=
    mem_nhdsWithin_of_mem_nhds ((h0.and hR).mono fun s hs => (hZ s hs.2).1 hs.1)
  have hcl : IsClosed ((Z : Set ℂ) \ {ρ}) := (Z.finite_toSet.sdiff).isClosed
  have h2 : ∀ᶠ s in 𝓝[≠] ρ, s ∉ ((Z : Set ℂ) \ {ρ}) :=
    mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds (by simp))
  obtain ⟨s, hs1, hs2, hs3⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  exact hs2 ⟨hs1, hs3⟩

/-- Local factorisation `f = (s − ρ)ⁿ h` with `h` analytic and zero-free on a ball. -/
lemma local_factor {ρ : ℂ} (hfa : AnalyticAt ℂ f ρ) (htop : analyticOrderAt f ρ ≠ ⊤) :
    ∃ ε > 0, ∃ h : ℂ → ℂ, ∀ s ∈ ball ρ ε, AnalyticAt ℂ h s ∧ h s ≠ 0 ∧
      f s = (s - ρ) ^ analyticOrderNatAt f ρ * h s := by
  obtain ⟨h, hh, hh0, hfh⟩ := hfa.analyticOrderAt_ne_top.mp htop
  have hall : ∀ᶠ s in 𝓝 ρ, AnalyticAt ℂ h s ∧ h s ≠ 0 ∧
      f s = (s - ρ) ^ analyticOrderNatAt f ρ * h s := by
    filter_upwards [hh.eventually_analyticAt, hh.continuousAt.eventually_ne hh0, hfh]
      with s h1 h2 h3
    exact ⟨h1, h2, by simpa [smul_eq_mul] using h3⟩
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff_ball.mp hall
  exact ⟨ε, hε, h, hεP⟩

lemma local_log {ρ : ℂ} {ε : ℝ} {h : ℂ → ℂ} {n : ℕ}
    (hP : ∀ s ∈ ball ρ ε, AnalyticAt ℂ h s ∧ h s ≠ 0 ∧ f s = (s - ρ) ^ n * h s)
    {s : ℂ} (hs : s ∈ ball ρ ε) (hsρ : s ≠ ρ) :
    Real.log ‖f s‖ = n * Real.log ‖s - ρ‖ + Real.log ‖h s‖ := by
  obtain ⟨-, h2, h3⟩ := hP s hs
  have hne : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  rw [h3, norm_mul, norm_pow, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
    (norm_ne_zero_iff.mpr h2), Real.log_pow]

lemma local_logDeriv {ρ : ℂ} {ε : ℝ} {h : ℂ → ℂ} {n : ℕ}
    (hP : ∀ s ∈ ball ρ ε, AnalyticAt ℂ h s ∧ h s ≠ 0 ∧ f s = (s - ρ) ^ n * h s)
    {s : ℂ} (hs : s ∈ ball ρ ε) (hsρ : s ≠ ρ) :
    logDeriv f s = n / (s - ρ) + logDeriv h s := by
  obtain ⟨h1, h2, -⟩ := hP s hs
  have hne : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  have hev : f =ᶠ[𝓝 s] fun z => (z - ρ) ^ n * h z := by
    filter_upwards [isOpen_ball.mem_nhds hs] with z hz using (hP z hz).2.2
  have e1 : logDeriv f s = logDeriv (fun z => (z - ρ) ^ n * h z) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.self_of_nhds]
  erw [e1, logDeriv_mul (f := fun z : ℂ => (z - ρ) ^ n) (g := h) s
    (pow_ne_zero _ hne) h2 (by fun_prop) h1.differentiableAt]
  have e2 : logDeriv (fun z : ℂ => (z - ρ) ^ n) s = (n : ℂ) / (s - ρ) := by
    rw [show (fun z : ℂ => (z - ρ) ^ n) = (fun x : ℂ => x ^ n) ∘ (fun z => z - ρ) from rfl,
      logDeriv_comp (by fun_prop) (by fun_prop), logDeriv_pow]
    simp
  rw [e2]

/-- Bounds for the zero-free factor on a smaller closed ball. -/
lemma local_bounds {ρ : ℂ} {ε : ℝ} (hε : 0 < ε) {h : ℂ → ℂ} {n : ℕ}
    (hP : ∀ s ∈ ball ρ ε, AnalyticAt ℂ h s ∧ h s ≠ 0 ∧ f s = (s - ρ) ^ n * h s) :
    ∃ B, ∀ s ∈ closedBall ρ (ε / 2), |Real.log ‖h s‖| ≤ B ∧ ‖logDeriv h s‖ ≤ B := by
  have hsub : closedBall ρ (ε / 2) ⊆ ball ρ ε := closedBall_subset_ball (by linarith)
  have hc1 : ContinuousOn (fun s => Real.log ‖h s‖) (closedBall ρ (ε / 2)) := by
    intro s hs
    obtain ⟨h1, h2, -⟩ := hP s (hsub hs)
    exact (h1.continuousAt.norm.log (norm_ne_zero_iff.mpr h2)).continuousWithinAt
  have hc2 : ContinuousOn (logDeriv h) (closedBall ρ (ε / 2)) := by
    intro s hs
    obtain ⟨h1, h2, -⟩ := hP s (hsub hs)
    have : ContinuousAt (fun z => deriv h z / h z) s :=
      h1.deriv.continuousAt.div h1.continuousAt h2
    exact this.continuousWithinAt
  obtain ⟨B1, hB1⟩ := (isCompact_closedBall ρ (ε / 2)).exists_bound_of_continuousOn hc1
  obtain ⟨B2, hB2⟩ := (isCompact_closedBall ρ (ε / 2)).exists_bound_of_continuousOn hc2
  refine ⟨max B1 B2, fun s hs => ⟨?_, ?_⟩⟩
  · have := hB1 s hs; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  · exact (hB2 s hs).trans (le_max_right _ _)

/-- `|log r| ≤ r⁻¹` for `0 ≤ r ≤ 1`, in the `rpow` form used by the integrability lemma. -/
lemma abs_log_le_rpow_neg_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |Real.log r| ≤ 1 * r ^ (-1 : ℝ) := by
  rcases hr0.eq_or_lt with rfl | hr
  · simp
  rw [one_mul, Real.rpow_neg_one, abs_of_nonpos (Real.log_nonpos hr0 hr1)]
  have := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at this
  linarith [inv_pos.mpr hr]

/-- `log ‖s − ρ‖` is integrable on the unit ball about `ρ`. -/
lemma integrableOn_log_norm_sub (ρ : ℂ) :
    IntegrableOn (fun s : ℂ => Real.log ‖s - ρ‖) (ball ρ 1) := by
  have h0 : IntegrableOn (fun s : ℂ => Real.log ‖s‖) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1)
      (by rw [Complex.finrank_real_complex]; norm_num)
      (by rw [Complex.finrank_real_complex]; norm_num) ?_ ?_
    · refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun s hs => ?_)
      rw [Real.norm_eq_abs]
      exact abs_log_le_rpow_neg_one (norm_nonneg _) (by simpa using (mem_ball_zero_iff.mp hs).le)
    · exact (continuous_norm.measurable.log).aestronglyMeasurable
  have hmp := measurePreserving_sub_right (volume : Measure ℂ) ρ
  have := (hmp.integrableOn_comp_preimage (measurableEmbedding_subRight ρ)
    (f := fun s : ℂ => Real.log ‖s‖) (s := ball 0 1)).mpr h0
  have hpre : (fun s : ℂ => s - ρ) ⁻¹' ball 0 1 = ball ρ 1 := by
    ext s; simp [dist_eq_norm]
  rw [hpre] at this
  exact this

end zlocal

/-! ### Behaviour of the Green field at the zeros -/

section green2
open Polynomial
variable {f : ℂ → ℂ} {ψ : ℂ → ℝ} {Dψ : ℂ → ℂ →L[ℝ] ℝ} {D2ψ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
  {P : ℂ[X]}

/-- With the Hermite conditions at `ρ`, `ψ̃` vanishes to second order there. -/
lemma psi_bounds (hψ : ∀ s, HasFDerivAt ψ (Dψ s) s) (hDψ : ∀ s, HasFDerivAt Dψ (D2ψ s) s)
    (hD2c : Continuous D2ψ) {ρ : ℂ} (hP0 : P.eval ρ = ψ ρ)
    (hP1 : (derivative P).eval ρ = Dψ ρ 1 - I * Dψ ρ I) :
    ∃ C, 0 ≤ C ∧ ∀ s ∈ ball ρ 1, |gψ ψ P s| ≤ C * ‖s - ρ‖ ^ 2 ∧
      |gψx Dψ P s| ≤ C * ‖s - ρ‖ ∧ |gψt Dψ P s| ≤ C * ‖s - ρ‖ := by
  obtain ⟨MP, hMP⟩ := (isCompact_closedBall ρ 1).exists_bound_of_continuousOn
    (derivative (derivative P)).continuous.continuousOn
  obtain ⟨MK, hMK⟩ := (isCompact_closedBall ρ 1).exists_bound_of_continuousOn (f := D2ψ)
    hD2c.continuousOn
  have hMP0 : 0 ≤ MP := (norm_nonneg _).trans (hMP ρ (mem_closedBall_self zero_le_one))
  have hMK0 : 0 ≤ MK := (norm_nonneg _).trans (hMK ρ (mem_closedBall_self zero_le_one))
  refine ⟨MK + MP, by positivity, fun s hs => ?_⟩
  have hMPb : ∀ z ∈ ball ρ 1, ‖(derivative (derivative P)).eval z‖ ≤ MP :=
    fun z hz => hMP z (ball_subset_closedBall hz)
  have hMKb : ∀ z ∈ ball ρ 1, ‖D2ψ z‖ ≤ MK := fun z hz => hMK z (ball_subset_closedBall hz)
  have hρ : ρ ∈ ball ρ 1 := mem_ball_self one_pos
  have tP := taylor2 (convex_ball ρ 1) (fun z _ => hasDerivAt_eval P z)
    (fun z _ => hasDerivAt_eval (derivative P) z) hMPb hρ hs
  have lP := lip_of_deriv2 (convex_ball ρ 1) (fun z _ => hasDerivAt_eval (derivative P) z)
    hMPb hρ hs
  have tK := taylor2_fderiv (convex_ball ρ 1) (fun z _ => hψ z) (fun z _ => hDψ z) hMKb hρ hs
  have lK := lip_of_fderiv2 (convex_ball ρ 1) (fun z _ => hDψ z) hMKb hρ hs
  set r := ‖s - ρ‖
  have hr0 : 0 ≤ r := norm_nonneg _
  rw [hP0, hP1] at tP
  rw [hP1] at lP
  have hlin : Dψ ρ (s - ρ) = ((Dψ ρ 1 - I * Dψ ρ I) * (s - ρ)).re := by
    rw [clm_apply_coords (Dψ ρ) (s - ρ)]
    simp only [mul_re, sub_re, sub_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have hop : ∀ v : ℂ, |(Dψ s - Dψ ρ) v| ≤ MK * r * ‖v‖ := fun v =>
    (Real.norm_eq_abs _ ▸ (Dψ s - Dψ ρ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right lK (norm_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · have e : gψ ψ P s = (ψ s - ψ ρ - Dψ ρ (s - ρ))
        - (P.eval s - ψ ρ - (Dψ ρ 1 - I * Dψ ρ I) * (s - ρ)).re := by
      rw [hlin]
      simp only [gψ, sub_re, ofReal_re]
      ring
    rw [e]
    have h1 := abs_re_le_norm (P.eval s - ψ ρ - (Dψ ρ 1 - I * Dψ ρ I) * (s - ρ))
    calc _ ≤ |ψ s - ψ ρ - Dψ ρ (s - ρ)|
          + |(P.eval s - ψ ρ - (Dψ ρ 1 - I * Dψ ρ I) * (s - ρ)).re| := abs_sub _ _
      _ ≤ MK * r ^ 2 + MP * r ^ 2 := add_le_add tK (h1.trans tP)
      _ = (MK + MP) * r ^ 2 := by ring
  · have e : gψx Dψ P s = (Dψ s - Dψ ρ) 1
        - ((derivative P).eval s - (Dψ ρ 1 - I * Dψ ρ I)).re := by
      simp only [gψx, sub_apply, sub_re, mul_re, I_re, I_im, ofReal_re,
        ofReal_im]
      ring
    rw [e]
    have h1 := hop 1
    rw [norm_one, mul_one] at h1
    calc _ ≤ |(Dψ s - Dψ ρ) 1| + |((derivative P).eval s - (Dψ ρ 1 - I * Dψ ρ I)).re| :=
          abs_sub _ _
      _ ≤ MK * r + MP * r := add_le_add h1 ((abs_re_le_norm _).trans lP)
      _ = (MK + MP) * r := by ring
  · have e : gψt Dψ P s = (Dψ s - Dψ ρ) I
        + ((derivative P).eval s - (Dψ ρ 1 - I * Dψ ρ I)).im := by
      simp only [gψt, sub_apply, sub_im, mul_im, I_re, I_im, ofReal_re,
        ofReal_im]
      ring
    rw [e]
    have h1 := hop I
    rw [norm_I, mul_one] at h1
    calc _ ≤ |(Dψ s - Dψ ρ) I| + |((derivative P).eval s - (Dψ ρ 1 - I * Dψ ρ I)).im| :=
          abs_add_le _ _
      _ ≤ MK * r + MP * r := add_le_add h1 ((abs_im_le_norm _).trans lP)
      _ = (MK + MP) * r := by ring

/-- Squeeze for fields of the form `u A − ψ B` near a zero. -/
lemma tendsto_field {ρ : ℂ} {u ψ A Bf : ℂ → ℝ} {n : ℕ} {C B δ : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : ∀ s ∈ ball ρ δ, s ≠ ρ → |u s| ≤ n * |Real.log ‖s - ρ‖| + B ∧
      |Bf s| * ‖s - ρ‖ ≤ n + B * ‖s - ρ‖ ∧ |A s| ≤ C * ‖s - ρ‖ ∧ |ψ s| ≤ C * ‖s - ρ‖ ^ 2) :
    Tendsto (fun s => u s * A s - ψ s * Bf s) (𝓝[≠] ρ) (𝓝 0) := by
  set g : ℂ → ℝ := fun s => C * n * |‖s - ρ‖ * Real.log ‖s - ρ‖| + B * C * ‖s - ρ‖
    + C * ‖s - ρ‖ * (n + B * ‖s - ρ‖)
  have hg : Continuous g := by
    have := Real.continuous_mul_log
    simp only [g]; fun_prop
  have hg0 : g ρ = 0 := by simp [g]
  have hgt : Tendsto g (𝓝[≠] ρ) (𝓝 0) := by
    rw [← hg0]; exact hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hgt
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ρ hδ)]
    with s hs hsb
  obtain ⟨hu, hB, hA, hψ⟩ := h s hsb hs
  set r := ‖s - ρ‖
  have hr : 0 ≤ r := norm_nonneg _
  have hX : 0 ≤ n * |Real.log r| + B := (abs_nonneg _).trans hu
  rw [Real.norm_eq_abs]
  have e1 : |r * Real.log r| = r * |Real.log r| := by rw [abs_mul, abs_of_nonneg hr]
  have k1 : |u s| * |A s| ≤ (n * |Real.log r| + B) * (C * r) :=
    mul_le_mul hu hA (abs_nonneg _) hX
  have k2 : |ψ s| * |Bf s| ≤ C * r * (n + B * r) := by
    calc |ψ s| * |Bf s| ≤ C * r ^ 2 * |Bf s| := mul_le_mul_of_nonneg_right hψ (abs_nonneg _)
      _ = C * r * (|Bf s| * r) := by ring
      _ ≤ C * r * (n + B * r) := mul_le_mul_of_nonneg_left hB (by positivity)
  calc |u s * A s - ψ s * Bf s| ≤ |u s| * |A s| + |ψ s| * |Bf s| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ (n * |Real.log r| + B) * (C * r) + C * r * (n + B * r) := add_le_add k1 k2
    _ = g s := by
        show _ = C * n * |r * Real.log r| + B * C * r + C * r * (n + B * r)
        rw [e1]; ring

/-- Local data at a zero `ρ`: `|u| ≤ n |log r| + B` and `|L| r ≤ n + B r`. -/
lemma zero_data {ρ : ℂ} (hfa : AnalyticAt ℂ f ρ) (htop : analyticOrderAt f ρ ≠ ⊤) :
    ∃ δ > 0, ∃ B, ∀ s ∈ ball ρ δ, s ≠ ρ →
      |Real.log ‖f s‖| ≤ analyticOrderNatAt f ρ * |Real.log ‖s - ρ‖| + B ∧
      ‖logDeriv f s‖ * ‖s - ρ‖ ≤ analyticOrderNatAt f ρ + B * ‖s - ρ‖ := by
  obtain ⟨ε, hε, h, hP⟩ := local_factor hfa htop
  obtain ⟨B, hB⟩ := local_bounds hε hP
  refine ⟨ε / 2, by positivity, B, fun s hs hsρ => ?_⟩
  have hs' : s ∈ ball ρ ε := ball_subset_ball (by linarith) hs
  obtain ⟨hB1, hB2⟩ := hB s (ball_subset_closedBall hs)
  have hne : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
  constructor
  · rw [local_log hP hs' hsρ]
    calc _ ≤ |(analyticOrderNatAt f ρ : ℝ) * Real.log ‖s - ρ‖| + |Real.log ‖h s‖| :=
          abs_add_le _ _
      _ ≤ _ := by rw [abs_mul, Nat.abs_cast]; linarith
  · rw [local_logDeriv hP hs' hsρ]
    calc ‖(analyticOrderNatAt f ρ : ℂ) / (s - ρ) + logDeriv h s‖ * ‖s - ρ‖
        ≤ (‖(analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ + ‖logDeriv h s‖) * ‖s - ρ‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ = analyticOrderNatAt f ρ + ‖logDeriv h s‖ * ‖s - ρ‖ := by
          rw [add_mul, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]; simp
      _ ≤ _ := by gcongr

/-- The Green field is continuous at a zero, given the Hermite conditions there. -/
lemma gV_continuousAt_zero (hψ : ∀ s, HasFDerivAt ψ (Dψ s) s)
    (hDψ : ∀ s, HasFDerivAt Dψ (D2ψ s) s) (hD2c : Continuous D2ψ) {ρ : ℂ}
    (hfa : AnalyticAt ℂ f ρ) (htop : analyticOrderAt f ρ ≠ ⊤) (hf0 : f ρ = 0)
    (hP0 : P.eval ρ = ψ ρ) (hP1 : (derivative P).eval ρ = Dψ ρ 1 - I * Dψ ρ I) :
    ContinuousAt (gV1 f ψ Dψ P) ρ ∧ ContinuousAt (gV2 f ψ Dψ P) ρ := by
  obtain ⟨C, hC, hb⟩ := psi_bounds hψ hDψ hD2c hP0 hP1
  obtain ⟨δ, hδ, B, hD⟩ := zero_data hfa htop
  have hψρ : gψ ψ P ρ = 0 := by simp [gψ, hP0]
  have hδ' : 0 < min δ 1 := lt_min hδ one_pos
  have hdat : ∀ s ∈ ball ρ (min δ 1), s ≠ ρ →
      (|Real.log ‖f s‖| ≤ analyticOrderNatAt f ρ * |Real.log ‖s - ρ‖| + B ∧
      ‖logDeriv f s‖ * ‖s - ρ‖ ≤ analyticOrderNatAt f ρ + B * ‖s - ρ‖) ∧
      (|gψ ψ P s| ≤ C * ‖s - ρ‖ ^ 2 ∧ |gψx Dψ P s| ≤ C * ‖s - ρ‖ ∧
        |gψt Dψ P s| ≤ C * ‖s - ρ‖) :=
    fun s hs hsρ =>
    And.intro (hD s (ball_subset_ball (min_le_left _ _) hs) hsρ)
      (hb s (ball_subset_ball (min_le_right _ _) hs))
  constructor
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hv : gV1 f ψ Dψ P ρ = 0 := by simp [gV1, hf0, hψρ]
    rw [hv]
    refine tendsto_field (u := fun s => Real.log ‖f s‖) (ψ := gψ ψ P) (A := gψx Dψ P)
      (Bf := fun s => (logDeriv f s).re) (n := analyticOrderNatAt f ρ) (B := B) hδ' hC
      fun s hs hsρ => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hdat s hs hsρ
    exact ⟨h1, (mul_le_mul_of_nonneg_right (abs_re_le_norm _) (norm_nonneg _)).trans h2, h4, h3⟩
  · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    have hv : gV2 f ψ Dψ P ρ = 0 := by simp [gV2, hf0, hψρ]
    rw [hv]
    refine tendsto_field (u := fun s => Real.log ‖f s‖) (ψ := gψ ψ P) (A := gψt Dψ P)
      (Bf := fun s => -(logDeriv f s).im) (n := analyticOrderNatAt f ρ) (B := B) hδ' hC
      fun s hs hsρ => ?_
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hdat s hs hsρ
    refine ⟨h1, ?_, h5, h3⟩
    rw [abs_neg]
    exact (mul_le_mul_of_nonneg_right (abs_im_le_norm _) (norm_nonneg _)).trans h2

end green2

/-! ### Integrability, the divergence theorem, flux linearity -/

section green3
open Polynomial
variable {f : ℂ → ℂ}

/-- `log ‖f‖` is integrable on a compact set on whose neighbourhood `f` is analytic, provided no
zero in the set has infinite order. -/
lemma integrableOn_log_norm {R : Set ℂ} (hRc : IsCompact R) (hf : AnalyticOnNhd ℂ f R)
    (htop : ∀ ρ ∈ R, f ρ = 0 → analyticOrderAt f ρ ≠ ⊤) :
    IntegrableOn (fun s => Real.log ‖f s‖) R := by
  have hloc : LocallyIntegrableOn (fun s => Real.log ‖f s‖) R := by
    intro x hx
    refine IntegrableAtFilter.filter_mono nhdsWithin_le_nhds ?_
    by_cases hx0 : f x = 0
    · obtain ⟨ε, hε, h, hP⟩ := local_factor (hf x hx) (htop x hx hx0)
      set δ := min (ε / 2) 1
      have hδ : 0 < δ := lt_min (by positivity) one_pos
      refine ⟨ball x δ, ball_mem_nhds x hδ, ?_⟩
      have i1 : IntegrableOn (fun s => (analyticOrderNatAt f x : ℝ) * Real.log ‖s - x‖)
          (ball x δ) :=
        ((integrableOn_log_norm_sub x).mono_set (ball_subset_ball (min_le_right _ _))).const_mul _
      have hsub : closedBall x (ε / 2) ⊆ ball x ε := closedBall_subset_ball (by linarith)
      have hc : ContinuousOn (fun s => Real.log ‖h s‖) (closedBall x (ε / 2)) := by
        intro s hs
        obtain ⟨h1, h2, -⟩ := hP s (hsub hs)
        exact (h1.continuousAt.norm.log (norm_ne_zero_iff.mpr h2)).continuousWithinAt
      have i2 : IntegrableOn (fun s => Real.log ‖h s‖) (ball x δ) :=
        (hc.integrableOn_compact (isCompact_closedBall x (ε / 2))).mono_set
          ((ball_subset_closedBall).trans (closedBall_subset_closedBall (min_le_left _ _)))
      refine (i1.add i2).congr_fun_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with s hs hsx
      exact (local_log hP (ball_subset_ball (by
        exact (min_le_left _ _).trans (by linarith)) hs) hsx).symm
    · have hev : ∀ᶠ s in 𝓝 x, AnalyticAt ℂ f s ∧ f s ≠ 0 :=
        (hf x hx).eventually_analyticAt.and ((hf x hx).continuousAt.eventually_ne hx0)
      obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff_ball.mp hev
      refine ⟨closedBall x (ε / 2), closedBall_mem_nhds x (by positivity), ?_⟩
      refine ContinuousOn.integrableOn_compact (isCompact_closedBall x (ε / 2)) ?_
      intro s hs
      obtain ⟨h1, h2⟩ := hεP s (closedBall_subset_ball (by linarith) hs)
      exact (h1.continuousAt.norm.log (norm_ne_zero_iff.mpr h2)).continuousWithinAt
  exact hloc.integrableOn_isCompact hRc

lemma rect_eq (x₀ x₁ y₀ y₁ : ℝ) :
    Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I) = [[x₀, x₁]] ×ℂ [[y₀, y₁]] := by
  simp [Rectangle]

/-- The real divergence theorem on a rectangle of `ℂ`. -/
lemma divergence_rect (V1 V2 : ℂ → ℝ) (V1' V2' : ℂ → ℂ →L[ℝ] ℝ) (x₀ x₁ y₀ y₁ : ℝ)
    (s : Set ℂ) (hs : s.Countable)
    (Hc1 : ContinuousOn V1 ([[x₀, x₁]] ×ℂ [[y₀, y₁]]))
    (Hc2 : ContinuousOn V2 ([[x₀, x₁]] ×ℂ [[y₀, y₁]]))
    (Hd : ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ℂ Ioo (min y₀ y₁) (max y₀ y₁) \ s,
      HasFDerivAt V1 (V1' p) p ∧ HasFDerivAt V2 (V2' p) p)
    (Hi : IntegrableOn (fun p => V1' p 1 + V2' p I) ([[x₀, x₁]] ×ℂ [[y₀, y₁]])) :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, (V1' (x + y * I) 1 + V2' (x + y * I) I))
      = (∫ y in y₀..y₁, V1 (x₁ + y * I)) - (∫ y in y₀..y₁, V1 (x₀ + y * I))
        + (∫ x in x₀..x₁, V2 (x + y₁ * I)) - (∫ x in x₀..x₁, V2 (x + y₀ * I)) := by
  set e : (ℝ × ℝ) ≃L[ℝ] ℂ := equivRealProdCLM.symm
  have he : ∀ x y : ℝ, (x : ℂ) + y * I = e (x, y) := fun x y => (mk_eq_add_mul_I x y).symm
  have he₁ : e (1, 0) = 1 := rfl
  have he₂ : e (0, 1) = I := rfl
  have Hi' := Hi
  rw [← (volume_preserving_equiv_real_prod.symm).integrableOn_comp_preimage
    (MeasurableEquiv.measurableEmbedding _)] at Hi'
  have key := integral2_divergence_prod_of_hasFDerivAt_off_countable (V1 ∘ e) (V2 ∘ e)
    (fun p => (V1' (e p)).comp (e : ℝ × ℝ →L[ℝ] ℂ))
    (fun p => (V2' (e p)).comp (e : ℝ × ℝ →L[ℝ] ℂ)) x₀ y₀ x₁ y₁ (e ⁻¹' s)
    (hs.preimage e.injective) (Hc1.comp e.continuousOn fun p hp => hp)
    (Hc2.comp e.continuousOn fun p hp => hp)
    (fun p hp => (Hd (e p) hp).1.comp p e.hasFDerivAt)
    (fun p hp => (Hd (e p) hp).2.comp p e.hasFDerivAt) (by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he₁, he₂]
      exact Hi')
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he₁, he₂,
    Function.comp_apply, ← he] at key
  rw [key]; ring

variable {x₀ x₁ y₀ y₁ : ℝ}

lemma side_int {G : ℂ → ℝ} (hG : ContinuousOn G (RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I))) :
    IntervalIntegrable (fun y : ℝ => G (x₁ + y * I)) volume y₀ y₁ ∧
    IntervalIntegrable (fun y : ℝ => G (x₀ + y * I)) volume y₀ y₁ ∧
    IntervalIntegrable (fun x : ℝ => G (x + y₁ * I)) volume x₀ x₁ ∧
    IntervalIntegrable (fun x : ℝ => G (x + y₀ * I)) volume x₀ x₁ :=
  ⟨(hG.comp (continuous_vline x₁).continuousOn fun _ hy => right_mem_border hy).intervalIntegrable,
   (hG.comp (continuous_vline x₀).continuousOn fun _ hy => left_mem_border hy).intervalIntegrable,
   (hG.comp (continuous_hline y₁).continuousOn fun _ hx => top_mem_border hx).intervalIntegrable,
   (hG.comp (continuous_hline y₀).continuousOn fun _ hx => bot_mem_border hx).intervalIntegrable⟩

/-- Linearity of the flux in the weight. -/
lemma flux_sub {u ux ut φ φx φt χ χx χt : ℂ → ℝ}
    (h1 : ContinuousOn (fun s => u s * φx s - φ s * ux s)
      (RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (h2 : ContinuousOn (fun s => u s * φt s - φ s * ut s)
      (RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (h3 : ContinuousOn (fun s => u s * χx s - χ s * ux s)
      (RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (h4 : ContinuousOn (fun s => u s * χt s - χ s * ut s)
      (RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I))) :
    flux u ux ut (fun s => φ s - χ s) (fun s => φx s - χx s) (fun s => φt s - χt s) x₀ x₁ y₀ y₁
      = flux u ux ut φ φx φt x₀ x₁ y₀ y₁ - flux u ux ut χ χx χt x₀ x₁ y₀ y₁ := by
  obtain ⟨a1, a2, a3, a4⟩ := side_int h1
  obtain ⟨b1, b2, b3, b4⟩ := side_int h2
  obtain ⟨c1, c2, c3, c4⟩ := side_int h3
  obtain ⟨d1, d2, d3, d4⟩ := side_int h4
  simp only [flux]
  rw [show (fun y : ℝ => u (x₁ + y * I) * (φx (x₁ + y * I) - χx (x₁ + y * I))
      - (φ (x₁ + y * I) - χ (x₁ + y * I)) * ux (x₁ + y * I))
      = fun y : ℝ => (u (x₁ + y * I) * φx (x₁ + y * I) - φ (x₁ + y * I) * ux (x₁ + y * I))
        - (u (x₁ + y * I) * χx (x₁ + y * I) - χ (x₁ + y * I) * ux (x₁ + y * I)) by
      funext y; ring, integral_sub a1 c1]
  rw [show (fun y : ℝ => u (x₀ + y * I) * (φx (x₀ + y * I) - χx (x₀ + y * I))
      - (φ (x₀ + y * I) - χ (x₀ + y * I)) * ux (x₀ + y * I))
      = fun y : ℝ => (u (x₀ + y * I) * φx (x₀ + y * I) - φ (x₀ + y * I) * ux (x₀ + y * I))
        - (u (x₀ + y * I) * χx (x₀ + y * I) - χ (x₀ + y * I) * ux (x₀ + y * I)) by
      funext y; ring, integral_sub a2 c2]
  rw [show (fun x : ℝ => u (x + y₁ * I) * (φt (x + y₁ * I) - χt (x + y₁ * I))
      - (φ (x + y₁ * I) - χ (x + y₁ * I)) * ut (x + y₁ * I))
      = fun x : ℝ => (u (x + y₁ * I) * φt (x + y₁ * I) - φ (x + y₁ * I) * ut (x + y₁ * I))
        - (u (x + y₁ * I) * χt (x + y₁ * I) - χ (x + y₁ * I) * ut (x + y₁ * I)) by
      funext x; ring, integral_sub b3 d3]
  rw [show (fun x : ℝ => u (x + y₀ * I) * (φt (x + y₀ * I) - χt (x + y₀ * I))
      - (φ (x + y₀ * I) - χ (x + y₀ * I)) * ut (x + y₀ * I))
      = fun x : ℝ => (u (x + y₀ * I) * φt (x + y₀ * I) - φ (x + y₀ * I) * ut (x + y₀ * I))
        - (u (x + y₀ * I) * χt (x + y₀ * I) - χ (x + y₀ * I) * ut (x + y₀ * I)) by
      funext x; ring, integral_sub b4 d4]
  ring

end green3

/-! ### The Green identity -/

section green4
open Polynomial
variable {f : ℂ → ℂ} {ψ : ℂ → ℝ} {Dψ : ℂ → ℂ →L[ℝ] ℝ} {D2ψ : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ}
  {x₀ x₁ y₀ y₁ : ℝ}

/-- **Green identity on a rectangle.** For `f` analytic on a neighbourhood of the rectangle
`[x₀, x₁] × [y₀, y₁]`, zero-free on its border, with zeros `Z` inside, and a `C²` weight `ψ`
(derivatives `Dψ`, `D2ψ`, the latter continuous):
`∫∫ log‖f‖ · Δψ = 2π ∑_{ρ ∈ Z} ord_ρ f · ψ(ρ) + ∮ (log‖f‖ ∂ₙψ − ψ ∂ₙ log‖f‖)`. -/
theorem green_rect (hψ : ∀ s, HasFDerivAt ψ (Dψ s) s) (hDψ : ∀ s, HasFDerivAt Dψ (D2ψ s) s)
    (hD2c : Continuous D2ψ) (hx : x₀ ≤ x₁) (hy : y₀ ≤ y₁)
    (hf : AnalyticOnNhd ℂ f (Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)))
    (hborder : ∀ s ∈ RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I), f s ≠ 0)
    (Z : Finset ℂ) (hZ : ∀ s ∈ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I), f s = 0 ↔ s ∈ Z)
    (hZsub : (Z : Set ℂ) ⊆ Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I)) :
    (∫ x in x₀..x₁, ∫ y in y₀..y₁, Real.log ‖f (x + y * I)‖
        * (D2ψ (x + y * I) 1 1 + D2ψ (x + y * I) I I))
      = 2 * Real.pi * ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * ψ ρ
        + flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re)
            (fun s => -(logDeriv f s).im) ψ (fun s => Dψ s 1) (fun s => Dψ s I)
            x₀ x₁ y₀ y₁ := by
  set R := Rectangle (x₀ + y₀ * I) (x₁ + y₁ * I) with hRdef
  set B := RectangleBorder (x₀ + y₀ * I) (x₁ + y₁ * I) with hBdef
  have hBR : B ⊆ R := rectangleBorder_subset_rectangle _ _
  have hRe : R = [[x₀, x₁]] ×ℂ [[y₀, y₁]] := rect_eq _ _ _ _
  obtain ⟨P, hP⟩ := exists_hermite Z (fun ρ => (ψ ρ : ℂ)) (fun ρ => Dψ ρ 1 - I * Dψ ρ I)
  have hint : ∀ ρ ∈ R, f ρ = 0 → R ∈ 𝓝 ρ := fun ρ hρ h0 =>
    zero_interior (by simpa using hx) (by simpa using hy) hborder hρ h0
  have htop : ∀ ρ ∈ R, f ρ = 0 → analyticOrderAt f ρ ≠ ⊤ := fun ρ hρ h0 =>
    order_ne_top_of_finite Z hZ (hint ρ hρ h0)
  have hcont : ∀ s ∈ R, ContinuousAt (gV1 f ψ Dψ P) s ∧ ContinuousAt (gV2 f ψ Dψ P) s := by
    intro s hs
    by_cases h0 : f s = 0
    · obtain ⟨a, b⟩ := hP s ((hZ s hs).1 h0)
      exact gV_continuousAt_zero hψ hDψ hD2c (hf s hs) (htop s hs h0) h0 a b
    · obtain ⟨d1, d2⟩ := hasFDerivAt_gV (P := P) (D2ψ := D2ψ) hψ hDψ (hf s hs) h0
      exact ⟨d1.continuousAt, d2.continuousAt⟩
  have hIoo : ∀ p ∈ Ioo (min x₀ x₁) (max x₀ x₁) ×ℂ Ioo (min y₀ y₁) (max y₀ y₁), p ∈ R := by
    intro p hp
    rw [hRe]
    exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hcpt : IsCompact R := hRe ▸ (isCompact_uIcc.reProdIm isCompact_uIcc)
  have hLc : Continuous fun s => D2ψ s 1 1 + D2ψ s I I := by
    have h1 : Continuous fun s => D2ψ s 1 := (ContinuousLinearMap.apply ℝ _ (1 : ℂ)).continuous.comp hD2c
    have h2 : Continuous fun s => D2ψ s I := (ContinuousLinearMap.apply ℝ _ I).continuous.comp hD2c
    exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp h1).add
      ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp h2)
  have hdiv := divergence_rect (gV1 f ψ Dψ P) (gV2 f ψ Dψ P) (gV1' f ψ Dψ D2ψ P)
    (gV2' f ψ Dψ D2ψ P) x₀ x₁ y₀ y₁ Z Z.countable_toSet
    (fun s hs => (hcont s (hRe ▸ hs)).1.continuousWithinAt)
    (fun s hs => (hcont s (hRe ▸ hs)).2.continuousWithinAt)
    (fun p hp => by
      have hpR := hIoo p hp.1
      have h0 : f p ≠ 0 := fun h => hp.2 ((hZ p hpR).1 h)
      exact hasFDerivAt_gV hψ hDψ (hf p hpR) h0)
    (by
      have hi : IntegrableOn (fun s => Real.log ‖f s‖ * (D2ψ s 1 1 + D2ψ s I I)) R :=
        (integrableOn_log_norm hcpt hf htop).mul_continuousOn hLc.continuousOn hcpt
      rw [hRe] at hi
      refine hi.congr_fun (fun s _ => (gV_div s).symm) ?_
      exact (measurableSet_Icc.preimage measurable_re).inter
        (measurableSet_Icc.preimage measurable_im))
  simp only [gV_div] at hdiv
  rw [hdiv]
  -- the field is `u ∇ψ̃ − ψ̃ ∇u` with `ψ̃ = ψ − Re P`
  have e1 : gV1 f ψ Dψ P = fun s => Real.log ‖f s‖ * (Dψ s 1 - ((derivative P).eval s).re)
      - (ψ s - (P.eval s).re) * (logDeriv f s).re := by
    funext s; simp only [gV1, gψx, gψ]
  have e2 : gV2 f ψ Dψ P = fun s => Real.log ‖f s‖ * (Dψ s I - -((derivative P).eval s).im)
      - (ψ s - (P.eval s).re) * -(logDeriv f s).im := by
    funext s; simp only [gV2, gψt, gψ]; ring
  -- regularity on the border
  have hu : ContinuousOn (fun s => Real.log ‖f s‖) B := fun s hs =>
    ((hf s (hBR hs)).continuousAt.norm.log (norm_ne_zero_iff.mpr (hborder s hs))).continuousWithinAt
  have hL : ContinuousOn (logDeriv f) B := fun s hs => by
    have : ContinuousAt (fun z => deriv f z / f z) s :=
      (hf s (hBR hs)).deriv.continuousAt.div (hf s (hBR hs)).continuousAt (hborder s hs)
    exact this.continuousWithinAt
  have hLre : ContinuousOn (fun s => (logDeriv f s).re) B := continuous_re.comp_continuousOn hL
  have hLim : ContinuousOn (fun s => -(logDeriv f s).im) B :=
    (continuous_im.comp_continuousOn hL).neg
  have hψc : ContinuousOn ψ B :=
    (continuous_iff_continuousAt.mpr fun s => (hψ s).continuousAt).continuousOn
  have hDc : Continuous Dψ := continuous_iff_continuousAt.mpr fun s => (hDψ s).continuousAt
  have hD1 : ContinuousOn (fun s => Dψ s 1) B :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp hDc).continuousOn
  have hDI : ContinuousOn (fun s => Dψ s I) B :=
    ((ContinuousLinearMap.apply ℝ ℝ I).continuous.comp hDc).continuousOn
  have hPre : ContinuousOn (fun s => (P.eval s).re) B :=
    (continuous_re.comp P.continuous).continuousOn
  have hP're : ContinuousOn (fun s => ((derivative P).eval s).re) B :=
    (continuous_re.comp (derivative P).continuous).continuousOn
  have hP'im : ContinuousOn (fun s => -((derivative P).eval s).im) B :=
    (continuous_im.comp (derivative P).continuous).continuousOn.neg
  have hsub := flux_sub (x₀ := x₀) (x₁ := x₁) (y₀ := y₀) (y₁ := y₁)
    (u := fun s => Real.log ‖f s‖) (ux := fun s => (logDeriv f s).re)
    (ut := fun s => -(logDeriv f s).im) (φ := ψ) (φx := fun s => Dψ s 1)
    (φt := fun s => Dψ s I) (χ := fun s => (P.eval s).re)
    (χx := fun s => ((derivative P).eval s).re) (χt := fun s => -((derivative P).eval s).im)
    ((hu.mul hD1).sub (hψc.mul hLre)) ((hu.mul hDI).sub (hψc.mul hLim))
    ((hu.mul hP're).sub (hPre.mul hLre)) ((hu.mul hP'im).sub (hPre.mul hLim))
  have hRP := flux_re_analytic hx hy hf (g := fun z => P.eval z)
    (fun z _ => P.differentiable.analyticAt z) hborder Z hZ hZsub
  simp only [Polynomial.deriv] at hRP
  rw [e1, e2]
  change flux (fun s => Real.log ‖f s‖) (fun s => (logDeriv f s).re)
    (fun s => -(logDeriv f s).im) (fun s => ψ s - (P.eval s).re)
    (fun s => Dψ s 1 - ((derivative P).eval s).re)
    (fun s => Dψ s I - -((derivative P).eval s).im) x₀ x₁ y₀ y₁ = _
  rw [hsub, hRP]
  have hs : ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * (P.eval ρ).re
      = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * ψ ρ :=
    Finset.sum_congr rfl fun ρ hρ => by rw [(hP ρ hρ).1, ofReal_re]
  rw [hs]; ring

end green4

end LeanClassics.Volchkov.Green
