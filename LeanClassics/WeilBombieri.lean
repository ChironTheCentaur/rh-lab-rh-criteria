/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/WeilBombieri.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.WeilConverse

/-!
# Weil's criterion in Bombieri's multiplicative form

Bombieri (2000) writes Weil's criterion for test functions `g ∈ C_c^∞(0, ∞)` with the Mellin transform
`ĝ(s) = ∫_0^∞ g(x) x^{s−1} dx`: RH holds iff `Σ_ρ m_ρ ĝ(ρ) conj ĝ(1 − conj ρ) ≥ 0` for all such `g` (this sum is
`W(g ⋆ g̃)` with the multiplicative convolution and `g̃(x) = conj g(1/x) / x`, by the explicit formula).

The substitution `x = e^u`, `f(u) = g(e^u) e^{u/2}` (`toAdd`) is a bijection from `C_c^∞(0, ∞)` onto `C_c^∞(ℝ)` (inverse
`fromAdd`) with `ĝ(ρ) = h_f(γ_ρ)` (`mellin_eq_paperFT`), so Bombieri's sum is Weil's form `W(f, f)` and the criterion
follows from `LeanClassics.Weil.riemannHypothesis_iff_weil_nonneg_smooth`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped ComplexConjugate ComplexOrder ContDiff

namespace LeanClassics.Weil

open Zeta23 Zeta23.EF

/-! ### The substitution `x = e^u` -/

/-- `f(u) = g(e^u) e^{u/2}`. -/
def toAdd (g : ℝ → ℂ) : ℝ → ℂ := fun u => g (Real.exp u) * ((Real.exp (u / 2) : ℝ) : ℂ)

/-- `g(x) = f(log x) x^{−1/2}` for `x > 0`, and `0` for `x ≤ 0`. -/
def fromAdd (f : ℝ → ℂ) : ℝ → ℂ := fun x =>
  if 0 < x then f (Real.log x) * ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) else 0

lemma toAdd_fromAdd (f : ℝ → ℂ) : toAdd (fromAdd f) = f := by
  funext u
  simp only [toAdd, fromAdd, Real.exp_pos, if_true, Real.log_exp]
  rw [mul_assoc, ← ofReal_mul, ← Real.exp_mul, ← Real.exp_add]
  rw [show u * -(1 / 2 : ℝ) + u / 2 = 0 by ring, Real.exp_zero, ofReal_one, mul_one]

/-- **Mellin transform = additive transform**: `ĝ(s) = h_f((s − 1/2)/i)` with `f = toAdd g`, for every `s`
(as Bochner integrals; both sides are `0` when the integrals diverge). -/
theorem mellin_eq_paperFT (g : ℝ → ℂ) (s : ℂ) :
    mellin g s = paperFT (toAdd g) (gammaOf s) := by
  have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hderiv : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  rw [mellin, ← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv
    Real.exp_injective.injOn, Measure.restrict_univ]
  unfold paperFT toAdd
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [abs_of_pos (Real.exp_pos u)]
  rw [Complex.real_smul, smul_eq_mul, I_mul_gammaOf]
  have hcp : ((Real.exp u : ℝ) : ℂ) ^ (s - 1) = cexp ((s - 1) * u) := by
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.2 (Real.exp_pos u).ne'), ← ofReal_log
      (Real.exp_pos u).le, Real.log_exp, mul_comm]
  rw [hcp, ofReal_exp, ofReal_exp]
  have e1 : cexp (↑u : ℂ) * cexp ((s - 1) * u) = cexp (↑(u / 2) : ℂ) * cexp ((s - 1 / 2) * u) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc cexp ↑u * (cexp ((s - 1) * ↑u) * g (Real.exp u))
      = (cexp ↑u * cexp ((s - 1) * ↑u)) * g (Real.exp u) := by ring
    _ = _ := by rw [e1]; ring

/-! ### Test-function classes -/

lemma toAdd_contDiff {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (toAdd g) := by
  unfold toAdd
  exact (hg.comp Real.contDiff_exp).mul
    (ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_id.div_const _)))

lemma toAdd_hasCompactSupport {g : ℝ → ℂ} (hgc : HasCompactSupport g) (hg0 : tsupport g ⊆ Ioi 0) :
    HasCompactSupport (toAdd g) := by
  refine HasCompactSupport.intro (K := Real.log '' tsupport g)
    (hgc.isCompact.image_of_continuousOn (Real.continuousOn_log.mono fun x hx =>
      ne_of_gt (hg0 hx))) fun u hu => ?_
  unfold toAdd
  have : Real.exp u ∉ tsupport g := fun h => hu ⟨Real.exp u, h, Real.log_exp u⟩
  rw [image_eq_zero_of_notMem_tsupport this, zero_mul]

lemma fromAdd_contDiff {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ContDiff ℝ ∞ (fromAdd f) := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ u, f u ≠ 0 → |u| ≤ R := Zeta23.EF.exists_abs_le_of_hasCompactSupport hfc
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge (Real.exp (-(R + 1))) x with hx | hx
  · -- near x > 0 the formula is smooth
    have hx0 : 0 < x := lt_trans (Real.exp_pos _) hx
    have heq : (fun y => f (Real.log y) * ((y ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =ᶠ[𝓝 x] fromAdd f := by
      filter_upwards [Ioi_mem_nhds hx0] with y hy
      simp [fromAdd, show 0 < y from hy]
    refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
    refine ContDiffAt.mul ((hf.contDiffAt).comp x (Real.contDiffAt_log.2 hx0.ne')) ?_
    exact ofRealCLM.contDiff.contDiffAt.comp x
      (Real.contDiffAt_rpow_const_of_ne (x := x) (p := -(1 / 2 : ℝ)) hx0.ne')
  · -- near x ≤ e^{−R} the function vanishes on a neighbourhood
    have hxlt : x < Real.exp (-R) := lt_of_le_of_lt hx (Real.exp_lt_exp.2 (by linarith))
    have hzero : fromAdd f =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [Iio_mem_nhds hxlt] with y hy
      unfold fromAdd
      split_ifs with hy0
      · have hlog : Real.log y < -R := by
          rw [Real.log_lt_iff_lt_exp hy0]; exact hy
        have : f (Real.log y) = 0 := by
          by_contra h
          have := hR _ h
          rw [abs_le] at this
          linarith [this.1]
        rw [this, zero_mul]
      · rfl
    exact contDiffAt_const.congr_of_eventuallyEq hzero

lemma fromAdd_support_subset {f : ℝ → ℂ} {R : ℝ} (hR : ∀ u, f u ≠ 0 → |u| ≤ R) :
    Function.support (fromAdd f) ⊆ Icc (Real.exp (-R)) (Real.exp R) := by
  intro x hx
  rw [Function.mem_support] at hx
  unfold fromAdd at hx
  split_ifs at hx with hx0
  · have hf : f (Real.log x) ≠ 0 := fun h => hx (by rw [h, zero_mul])
    have h := abs_le.1 (hR _ hf)
    constructor
    · rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 h.1
    · rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 h.2
  · exact absurd rfl hx

lemma fromAdd_hasCompactSupport {f : ℝ → ℂ} (hfc : HasCompactSupport f) :
    HasCompactSupport (fromAdd f) ∧ tsupport (fromAdd f) ⊆ Ioi 0 := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ u, f u ≠ 0 → |u| ≤ R := Zeta23.EF.exists_abs_le_of_hasCompactSupport hfc
  have hts : tsupport (fromAdd f) ⊆ Icc (Real.exp (-R)) (Real.exp R) :=
    closure_minimal (fromAdd_support_subset hR) isClosed_Icc
  refine ⟨IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) hts, fun x hx => ?_⟩
  exact lt_of_lt_of_le (Real.exp_pos _) (hts hx).1

/-! ### Bombieri's form -/

/-- **Bombieri's quadratic form** `Σ_ρ m_ρ ĝ(ρ) conj ĝ(1 − conj ρ)`, `ĝ = mellin g`, over the nontrivial zeros. -/
def bombieriSum (g : ℝ → ℂ) : ℂ :=
  ∑' ρ : Z.carrier, (Z.mult ρ : ℂ) * mellin g ρ * conj (mellin g (1 - conj (ρ : ℂ)))

/-- Bombieri's sum is Weil's form of `toAdd g`, termwise. -/
theorem bombieriSum_eq_W (g : ℝ → ℂ) : bombieriSum g = Z.W (toAdd g) (toAdd g) := by
  unfold bombieriSum ZeroConfig.W
  refine tsum_congr fun ρ => ?_
  unfold ZeroConfig.Wsummand
  rw [mellin_eq_paperFT, mellin_eq_paperFT, show (1 - conj (ρ : ℂ)) = reflect ρ from rfl,
    gammaOf_reflect]

/-- **Explicit formula, multiplicative form**: for `g ∈ C_c^∞(0, ∞)`, Bombieri's sum equals the Weil distribution at
`f ⋆ f̃`, `f(u) = g(e^u)e^{u/2}`. -/
theorem bombieriSum_eq_weilDistribution {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (hg0 : tsupport g ⊆ Ioi 0) :
    bombieriSum g = weilDistribution (weilSquare (toAdd g)) := by
  rw [bombieriSum_eq_W, weilDistribution_weilSquare (contDiff_two_of_smooth (toAdd_contDiff hg))
    (toAdd_hasCompactSupport hgc hg0)]

/-- **Weil's criterion in Bombieri's multiplicative form**: RH holds iff `Σ_ρ m_ρ ĝ(ρ) conj ĝ(1 − conj ρ) ≥ 0` (real
and nonnegative) for every smooth `g` with compact support in `(0, ∞)`. -/
theorem riemannHypothesis_iff_bombieri :
    RiemannHypothesis ↔ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
      0 ≤ bombieriSum g := by
  refine ⟨fun hRH g hg hgc hg0 => ?_, fun h => ?_⟩
  · rw [bombieriSum_eq_weilDistribution hg hgc hg0]
    exact weilDistribution_weilSquare_nonneg hRH (contDiff_two_of_smooth (toAdd_contDiff hg))
      (toAdd_hasCompactSupport hgc hg0)
  · refine riemannHypothesis_of_weil_nonneg fun f hf hfc => ?_
    obtain ⟨hc, h0⟩ := fromAdd_hasCompactSupport hfc
    have := h (fromAdd f) (fromAdd_contDiff hf hfc) hc h0
    rw [bombieriSum_eq_weilDistribution (fromAdd_contDiff hf hfc) hc h0, toAdd_fromAdd] at this
    exact (Complex.nonneg_iff.1 this).1

/-- The same with the Weil distribution (arithmetic side) of the transported test function. -/
theorem riemannHypothesis_iff_bombieri_weilDistribution :
    RiemannHypothesis ↔ ∀ g : ℝ → ℂ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioi 0 →
      0 ≤ weilDistribution (weilSquare (toAdd g)) := by
  rw [riemannHypothesis_iff_bombieri]
  refine forall_congr' fun g => ⟨fun h hg hgc hg0 => ?_, fun h hg hgc hg0 => ?_⟩
  · rw [← bombieriSum_eq_weilDistribution hg hgc hg0]; exact h hg hgc hg0
  · rw [bombieriSum_eq_weilDistribution hg hgc hg0]; exact h hg hgc hg0

end LeanClassics.Weil
