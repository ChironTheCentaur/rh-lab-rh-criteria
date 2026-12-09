/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/XiMonotoneFull.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Sondow–Dumitrescu (2010), "A monotonicity property of Riemann's xi function and a reformulation of the
Riemann hypothesis", Period. Math. Hungar. 60 (2010) 37-40, in full (`LeanClassics/XiMonotone.lean` has the
(1/2, ∞) form of Corollary 1):

* Theorem 1: if every zero of ξ has real part ≤ σ₀, then for every t, |ξ(σ + it)| is strictly increasing on
  σ ≥ σ₀; if every zero has real part ≥ σ₀, it is strictly decreasing on σ ≤ σ₀.
* Unconditionally (MSZ 2014, Corollary 2.5): strictly increasing on σ ≥ 1, strictly decreasing on σ ≤ 0.
* Corollary 1: RH ⟺ for every t, |ξ(σ + it)| is strictly decreasing on (−∞, 1/2); also with the closed
  half-lines σ ≥ 1/2 and σ ≤ 1/2.

Route. zeta23's Re ξ'/ξ(s) = ∑ m_ρ (σ − β)/|s − ρ|² has every term of one sign when σ is on one side of
every β, and a zero exists, so the sum is strictly signed; d/dσ |ξ(σ + it)|² = 2 |ξ|² Re ξ'/ξ. The
converses go through |ξ(σ + it)| = |ξ(1 − σ + it)| (ξ(1 − s) = ξ(s), ξ(s̄) = conj ξ(s)) and
`rh_of_monotoneOn_norm_xi`.
-/
import LeanClassics.XiMonotone

open Complex ComplexConjugate

noncomputable section

namespace LeanClassics.SondowDumitrescu

open LeanClassics.Lagarias

/-! ### The sign of Re ξ'/ξ -/

lemma xi_ne_zero_of_side {s : ℂ}
    (h : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → ρ.re ≠ s.re) : ξ s ≠ 0 := by
  intro h0
  exact h s ((Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff s).mp h0) rfl

lemma re_logDeriv_xi_tsum_term {s : ℂ} (hξ : ξ s ≠ 0) (ρ : Zeta23.zetaZeroConfig.carrier) :
    (1 : ℝ) ≤ Zeta23.zeroMult (ρ : ℂ) ∧ 0 < Complex.normSq (s - ρ) := by
  have hρ : Zeta23.IsNontrivialZero (ρ : ℂ) := ρ.2
  refine ⟨by exact_mod_cast Zeta23.zetaSeam.one_le_mult ρ hρ, Complex.normSq_pos.mpr ?_⟩
  intro h
  rw [sub_eq_zero] at h
  apply hξ
  rw [h]
  exact (Zeta23.XiPrime.ZeroFree.xi_eq_zero_iff _).mpr hρ

/-- Re ξ'/ξ(s) > 0 when every zero lies strictly left of s. -/
theorem re_logDeriv_xi_pos_of {s : ℂ} (h : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → ρ.re < s.re) :
    ξ s ≠ 0 ∧ 0 < (logDeriv ξ s).re := by
  have hξ : ξ s ≠ 0 := xi_ne_zero_of_side (fun ρ hρ => (h ρ hρ).ne)
  refine ⟨hξ, ?_⟩
  rw [ξ_eq] at hξ ⊢
  rw [Zeta23.XiPrime.ZeroFree.re_logDeriv_xi_eq_tsum hξ]
  have hsum := Zeta23.XiPrime.ZeroFree.summable_re_one_div hξ
  have hpos : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      0 < (Zeta23.zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ)) := by
    intro ρ
    obtain ⟨hm, hn⟩ := re_logDeriv_xi_tsum_term hξ ρ
    have h1 : 0 < s.re - (ρ : ℂ).re := by linarith [h ρ ρ.2]
    exact mul_pos (by linarith) (div_pos h1 hn)
  obtain ⟨ρ₀, hρ₀⟩ := Zeta23.XiPrime.ZeroFree.exists_isNontrivialZero
  exact hsum.tsum_pos (fun ρ => (hpos ρ).le) ⟨ρ₀, hρ₀⟩ (hpos _)

/-- Re ξ'/ξ(s) < 0 when every zero lies strictly right of s. -/
theorem re_logDeriv_xi_neg_of {s : ℂ} (h : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → s.re < ρ.re) :
    ξ s ≠ 0 ∧ (logDeriv ξ s).re < 0 := by
  have hξ : ξ s ≠ 0 := xi_ne_zero_of_side (fun ρ hρ => (h ρ hρ).ne')
  refine ⟨hξ, ?_⟩
  rw [ξ_eq] at hξ ⊢
  rw [Zeta23.XiPrime.ZeroFree.re_logDeriv_xi_eq_tsum hξ]
  have hsum := (Zeta23.XiPrime.ZeroFree.summable_re_one_div hξ).neg
  have hpos : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      0 < -((Zeta23.zeroMult ρ : ℝ) * ((s.re - (ρ : ℂ).re) / Complex.normSq (s - ρ))) := by
    intro ρ
    obtain ⟨hm, hn⟩ := re_logDeriv_xi_tsum_term hξ ρ
    have h1 : s.re - (ρ : ℂ).re < 0 := by linarith [h ρ ρ.2]
    have := mul_neg_of_pos_of_neg (by linarith : (0 : ℝ) < Zeta23.zeroMult (ρ : ℂ)) (div_neg_of_neg_of_pos h1 hn)
    linarith
  obtain ⟨ρ₀, hρ₀⟩ := Zeta23.XiPrime.ZeroFree.exists_isNontrivialZero
  have := hsum.tsum_pos (fun ρ => (hpos ρ).le) ⟨ρ₀, hρ₀⟩ (hpos _)
  rw [tsum_neg] at this
  linarith

/-! ### From the sign to strict monotonicity along a horizontal line -/

/-- If every zero lies strictly left of every point of the interior of S (convex), |ξ(σ + it)| is strictly
increasing on S. -/
theorem strictMonoOn_norm_xi_of {S : Set ℝ} (hS : Convex ℝ S) (t : ℝ)
    (h : ∀ σ ∈ interior S, ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → ρ.re < σ) :
    StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) S := by
  have hsq : StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖ ^ 2) S := by
    refine strictMonoOn_of_deriv_pos hS ?_ ?_
    · exact fun σ _ => (hasDerivAt_normSq_path t σ).continuousAt.continuousWithinAt
    · intro σ hσ
      obtain ⟨hne, hpos⟩ := re_logDeriv_xi_pos_of (s := (σ : ℂ) + t * I) (fun ρ hρ => by
        simpa using h σ hσ ρ hρ)
      rw [(hasDerivAt_normSq_path t σ).deriv, inner_deriv_eq hne]
      have := Complex.normSq_pos.mpr hne
      positivity
  intro a ha b hb hab
  have := hsq ha hb hab
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-- If every zero lies strictly right of every point of the interior of S (convex), |ξ(σ + it)| is strictly
decreasing on S. -/
theorem strictAntiOn_norm_xi_of {S : Set ℝ} (hS : Convex ℝ S) (t : ℝ)
    (h : ∀ σ ∈ interior S, ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → σ < ρ.re) :
    StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) S := by
  have hsq : StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖ ^ 2) S := by
    refine strictAntiOn_of_deriv_neg hS ?_ ?_
    · exact fun σ _ => (hasDerivAt_normSq_path t σ).continuousAt.continuousWithinAt
    · intro σ hσ
      obtain ⟨hne, hneg⟩ := re_logDeriv_xi_neg_of (s := (σ : ℂ) + t * I) (fun ρ hρ => by
        simpa using h σ hσ ρ hρ)
      rw [(hasDerivAt_normSq_path t σ).deriv, inner_deriv_eq hne]
      have := Complex.normSq_pos.mpr hne
      nlinarith
  intro a ha b hb hab
  have := hsq ha hb hab
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

/-! ### Sondow–Dumitrescu Theorem 1 and its unconditional cases -/

/-- **Sondow–Dumitrescu, Theorem 1 (right).** If every zero of ξ has real part ≤ σ₀, then for every t,
|ξ(σ + it)| is strictly increasing on σ ≥ σ₀. -/
theorem strictMonoOn_norm_xi_Ici {σ₀ : ℝ} (h : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → ρ.re ≤ σ₀) (t : ℝ) :
    StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ici σ₀) :=
  strictMonoOn_norm_xi_of (convex_Ici σ₀) t (fun σ hσ ρ hρ => by
    rw [interior_Ici] at hσ; exact lt_of_le_of_lt (h ρ hρ) hσ)

/-- **Sondow–Dumitrescu, Theorem 1 (left).** If every zero of ξ has real part ≥ σ₀, then for every t,
|ξ(σ + it)| is strictly decreasing on σ ≤ σ₀. -/
theorem strictAntiOn_norm_xi_Iic {σ₀ : ℝ} (h : ∀ ρ : ℂ, Zeta23.IsNontrivialZero ρ → σ₀ ≤ ρ.re) (t : ℝ) :
    StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iic σ₀) :=
  strictAntiOn_norm_xi_of (convex_Iic σ₀) t (fun σ hσ ρ hρ => by
    rw [interior_Iic] at hσ; exact lt_of_lt_of_le hσ (h ρ hρ))

/-- Unconditionally, |ξ(σ + it)| is strictly increasing on σ ≥ 1, for every t. -/
theorem strictMonoOn_norm_xi_one (t : ℝ) :
    StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ici 1) :=
  strictMonoOn_norm_xi_Ici (fun _ hρ => hρ.2.2.le) t

/-- Unconditionally, |ξ(σ + it)| is strictly decreasing on σ ≤ 0, for every t. -/
theorem strictAntiOn_norm_xi_zero (t : ℝ) :
    StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iic 0) :=
  strictAntiOn_norm_xi_Iic (fun _ hρ => hρ.2.1.le) t

/-! ### The reflection |ξ(σ + it)| = |ξ(1 − σ + it)| -/

lemma norm_xi_reflect (σ t : ℝ) : ‖ξ ((σ : ℂ) + t * I)‖ = ‖ξ (((1 - σ : ℝ) : ℂ) + t * I)‖ := by
  rw [ξ_eq]
  have e : ((σ : ℂ) + t * I) = 1 - conj (((1 - σ : ℝ) : ℂ) + t * I) := by
    apply Complex.ext <;> simp
  rw [e, Zeta23.XiPrime.xi_one_sub, Zeta23.XiPrime.xi_conj, Complex.norm_conj]

lemma strictMonoOn_Ioi_of_strictAntiOn_Iio {t : ℝ}
    (h : StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2))) :
    StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ioi (1 / 2)) := by
  intro a ha b hb hab
  simp only [Set.mem_Ioi] at ha hb
  have := h (show 1 - b ∈ Set.Iio (1 / 2 : ℝ) by simp; linarith)
    (show 1 - a ∈ Set.Iio (1 / 2 : ℝ) by simp; linarith) (by linarith)
  simp only at this
  show ‖ξ ((a : ℂ) + t * I)‖ < ‖ξ ((b : ℂ) + t * I)‖
  rw [norm_xi_reflect a t, norm_xi_reflect b t]
  exact this

/-! ### Sondow–Dumitrescu Corollary 1 -/

lemma re_eq_half_of_rh (hRH : RiemannHypothesis) {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    ρ.re = 1 / 2 := by
  refine hRH ρ hρ.1 ?_ ?_
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    have := hρ.2.1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  · intro h; have := hρ.2.2; rw [h] at this; simp at this

/-- **Sondow–Dumitrescu, Corollary 1 (ii) ⟺ (iii).** RH ⟺ for every t, σ ↦ |ξ(σ + it)| is strictly
decreasing on (−∞, 1/2). -/
theorem riemannHypothesis_iff_strictAntiOn_norm_xi :
    RiemannHypothesis ↔
      ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iio (1 / 2)) := by
  refine ⟨fun hRH t => (strictAntiOn_norm_xi_Iic (fun ρ hρ => (re_eq_half_of_rh hRH hρ).ge) t).mono
    (fun σ hσ => Set.mem_Iic.mpr (le_of_lt hσ)), fun h => ?_⟩
  exact rh_of_monotoneOn_norm_xi fun t => (strictMonoOn_Ioi_of_strictAntiOn_Iio (h t)).monotoneOn

/-- RH ⟺ for every t, |ξ(σ + it)| is strictly decreasing on the closed half-line σ ≤ 1/2. -/
theorem riemannHypothesis_iff_strictAntiOn_norm_xi_Iic :
    RiemannHypothesis ↔
      ∀ t : ℝ, StrictAntiOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Iic (1 / 2)) := by
  refine ⟨fun hRH t => strictAntiOn_norm_xi_Iic (fun ρ hρ => (re_eq_half_of_rh hRH hρ).ge) t,
    fun h => ?_⟩
  exact riemannHypothesis_iff_strictAntiOn_norm_xi.mpr fun t =>
    (h t).mono (fun σ hσ => Set.mem_Iic.mpr (le_of_lt hσ))

/-- RH ⟺ for every t, |ξ(σ + it)| is strictly increasing on the closed half-line σ ≥ 1/2. -/
theorem riemannHypothesis_iff_strictMonoOn_norm_xi_Ici :
    RiemannHypothesis ↔
      ∀ t : ℝ, StrictMonoOn (fun σ : ℝ => ‖ξ ((σ : ℂ) + t * I)‖) (Set.Ici (1 / 2)) := by
  refine ⟨fun hRH t => strictMonoOn_norm_xi_Ici (fun ρ hρ => (re_eq_half_of_rh hRH hρ).le) t,
    fun h => ?_⟩
  exact rh_of_monotoneOn_norm_xi fun t =>
    ((h t).mono (fun σ hσ => Set.mem_Ici.mpr (le_of_lt hσ))).monotoneOn

end LeanClassics.SondowDumitrescu
