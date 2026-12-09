/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/XiMonotone.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Sondow–Dumitrescu (2010): RH holds if and only if, for every t, the modulus |ξ(σ + it)| is strictly
increasing in σ on (1/2, ∞). The "if" direction is proved here from plain monotonicity (weaker), the
"only if" direction gives strict monotonicity.

(⇒) Under RH, ξ has no zeros with Re s > 1/2, and Lagarias's direction gives Re ξ'/ξ > 0 there, so
    d/dσ |ξ(σ + it)|² = 2 |ξ|² Re ξ'/ξ > 0.
(⇐) A zero β + iγ with β > 1/2 and monotonicity force ξ = 0 on (1/2, β] + iγ, infinitely many zeros
    in a bounded window.
-/
import LeanClassics.Lagarias

open Complex

noncomputable section

namespace LeanClassics.Lagarias

lemma hasDerivAt_normSq_path (γ σ : ℝ) :
    HasDerivAt (fun σ : ℝ => ‖ξ ((σ : ℂ) + γ * I)‖ ^ 2)
      (2 * inner ℝ (ξ ((σ : ℂ) + γ * I)) (deriv ξ ((σ : ℂ) + γ * I))) σ := by
  have hdiff : Differentiable ℂ ξ := Zeta23.XiPrime.xi_differentiable
  have h := ((hdiff ((σ : ℂ) + γ * I)).hasDerivAt.comp (σ : ℂ)
    ((hasDerivAt_id (σ : ℂ)).add_const (γ * I)))
  simp only [mul_one] at h
  exact h.comp_ofReal.norm_sq

lemma inner_deriv_eq {z : ℂ} (hz : ξ z ≠ 0) :
    inner ℝ (ξ z) (deriv ξ z) = Complex.normSq (ξ z) * (logDeriv ξ z).re := by
  have hd : deriv ξ z = ξ z * logDeriv ξ z := by
    rw [logDeriv_apply]
    calc deriv ξ z = ξ z * deriv ξ z / ξ z := (mul_div_cancel_left₀ _ hz).symm
      _ = ξ z * (deriv ξ z / ξ z) := mul_div_assoc _ _ _
  rw [Complex.inner, hd, mul_comm (ξ z), mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal,
    mul_comm]

/-- **Sondow–Dumitrescu.** RH ⇒ |ξ(σ + it)| is strictly increasing in σ on (1/2, ∞), for every t. -/
theorem strictMonoOn_norm_xi_of_rh (hRH : RiemannHypothesis) (t : ℝ) :
    StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi (1 / 2)) := by
  -- ξ ≠ 0 on Re s > 1/2 under RH
  have hne : ∀ σ : ℝ, 1 / 2 < σ → ξ ((σ : ℂ) + t * I) ≠ 0 := by
    intro σ hσ h0
    have hnt := (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff _).mp h0
    have := hRH _ hnt.1 (by
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this
      have h2 := hnt.2.1
      simp at h2
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith) (by
      intro h; have := congrArg Complex.re h; simp at this; have := hnt.2.2; simp at this; linarith)
    simp at this; linarith
  have hsq : StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖ ^ 2) (Set.Ioi (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
    · exact fun σ _ => (hasDerivAt_normSq_path t σ).continuousAt.continuousWithinAt
    · intro σ hσ
      rw [interior_Ioi] at hσ
      rw [(hasDerivAt_normSq_path t σ).deriv, inner_deriv_eq (hne σ hσ)]
      have h1 := rh_imp_pos hRH (s := (σ : ℂ) + t * I) (by simpa using hσ) (hne σ hσ)
      have h2 := Complex.normSq_pos.mpr (hne σ hσ)
      positivity
  intro a ha b hb hab
  have := hsq ha hb hab
  simp only at this
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- Monotonicity of |ξ(σ + it)| on (1/2, ∞) for every t implies RH. -/
theorem rh_of_monotoneOn_norm_xi
    (h : ∀ t : ℝ, MonotoneOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi (1 / 2))) :
    RiemannHypothesis := by
  refine LeanClassics.Psi.rh_of_no_zeros fun s₀ hs₀ hs₁ hz => ?_
  rcases le_or_gt 1 s₀.re with h1 | h1
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  have hnt : Zeta23.IsNontrivialZero s₀ := ⟨hz, by linarith, h1⟩
  set γ : ℝ := s₀.im
  set β : ℝ := s₀.re
  have hβ0 : ‖ξ ((β : ℂ) + γ * I)‖ = 0 := by
    have : ((β : ℂ) + γ * I) = s₀ := Complex.re_add_im s₀
    have h0 : ξ s₀ = 0 := (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff s₀).mpr hnt
    rw [this, h0, norm_zero]
  have hzeros : ∀ σ ∈ Set.Ioc (1 / 2 : ℝ) β, (σ : ℂ) + γ * I ∈ Zeta23.zerosIn (γ - 1) γ := by
    intro σ hσ
    have hle := h γ hσ.1 (show β ∈ Set.Ioi (1 / 2 : ℝ) from hs₀) hσ.2
    simp only at hle
    rw [hβ0] at hle
    have hp0 : ξ ((σ : ℂ) + γ * I) = 0 := norm_le_zero_iff.mp hle
    have hnt' := (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff _).mp hp0
    refine ⟨hnt', ?_, ?_⟩ <;> simp
  have hinj : Set.InjOn (fun σ : ℝ => (σ : ℂ) + γ * I) (Set.Ioc (1 / 2 : ℝ) β) := by
    intro a _ b _ hab
    have := congrArg Complex.re hab
    simpa using this
  have hinf := (Set.Ioc_infinite hs₀).image hinj
  exact hinf ((Zeta23.zerosIn_finite (γ - 1) γ).subset (by
    rintro _ ⟨σ, hσ, rfl⟩; exact hzeros σ hσ))

/-- **Sondow–Dumitrescu criterion.** RH ⟺ for every t, σ ↦ |ξ(σ + it)| is strictly increasing on
(1/2, ∞). -/
theorem riemannHypothesis_iff_strictMonoOn_norm_xi :
    RiemannHypothesis ↔
      ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi (1 / 2)) :=
  ⟨strictMonoOn_norm_xi_of_rh, fun h => rh_of_monotoneOn_norm_xi fun t => (h t).monotoneOn⟩

end LeanClassics.Lagarias
