/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/RHLogUniform.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.RHLogDeriv

/-!
# Under RH, the bounds of `RHLogBound` and `RHLogDeriv` hold uniformly in `σ`

For `σ₀ > 1/2` and `ε > 0` there are `C` and `T` such that, for all `σ₀ ≤ σ ≤ 1` and `t ≥ T`,
* `zeta_exp_bound_uniform`: `|ζ(σ + it)| ≤ exp(C (log t)^{2 − 2σ + ε})` and
  `|ζ(σ + it)|⁻¹ ≤ exp(C (log t)^{2 − 2σ + ε})`;
* `logDeriv_bound_uniform`: `|ζ'/ζ(σ + it)| ≤ C (log t)^{2 − 2σ + ε}`.
Titchmarsh, *The Theory of the Riemann Zeta-Function*, §14.2, states the bound on `log ζ`
uniformly in `σ` for `σ₀ ≤ σ ≤ σ₁ < 1`; only its real part `log |ζ|` is bounded here, not `arg ζ`.

Proof. The proofs of `zeta_exp_bound_of_riemannHypothesis` and
`logDeriv_bound_of_riemannHypothesis`, with `η` and `δ` chosen from `σ₀` instead of `σ`: the centre
`σ₁`, the radii `r₁, r₃` and the constants `a, D` then do not depend on `σ`, and
`RHLogBound.log_bound_general` and `RHLogDeriv.deriv_bound_general` hold for every `σ` with
`1/2 + η ≤ σ (− δ)` and `σ ≤ 1 + η`.
-/

open Complex Real Set Filter Topology

noncomputable section

namespace LeanClassics.RHLogUniform

open LeanClassics.RHLogBound (log_bound_general theta_le)
open LeanClassics.RHLogDeriv (deriv_bound_general)

set_option maxHeartbeats 800000 in
/-- **Under RH, `ζ(σ + it)^{±1} ≤ exp(C (log t)^{2 − 2σ + ε})` uniformly for `σ₀ ≤ σ ≤ 1`**, any
`σ₀ > 1/2`, `ε > 0`, and all large `t`. -/
theorem zeta_exp_bound_uniform (hRH : RiemannHypothesis) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C T : ℝ, ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 1 → ∀ t : ℝ, T ≤ t →
      ‖riemannZeta ((σ : ℂ) + t * I)‖ ≤ Real.exp (C * Real.log t ^ (2 - 2 * σ + ε)) ∧
      ‖riemannZeta ((σ : ℂ) + t * I)‖⁻¹ ≤ Real.exp (C * Real.log t ^ (2 - 2 * σ + ε)) := by
  set η : ℝ := min (min (ε / 8) (σ₀ - 1 / 2)) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hη1 : η ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ σ₀ - 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ 1 / 4 := min_le_right _ _
  set x : ℝ := 1 + 1 / ε with hx
  have hx1 : 1 ≤ x := by
    have : 0 < 1 / ε := by positivity
    linarith
  have hxε : 1 / ε ≤ x := by linarith
  set σ₁ : ℝ := 1 + η + x with hσ₁
  have hσ₁2 : 2 ≤ σ₁ := by linarith
  have hr1 : σ₁ - 1 - η = x := by rw [hσ₁]; ring
  obtain ⟨K, hK, hKb⟩ := RHLindelof.norm_zeta_le_lin
  -- constants
  set M₁ := Real.log (3 * ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2)) + 1)) with hM₁
  have hZ0 : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2) := tsum_nonneg fun n => by positivity
  have hM₁0 : 0 ≤ M₁ := (Real.log_pos (by linarith)).le
  set a := 4 * M₁ * (σ₁ - 1 - η) / η with ha
  have ha0 : 0 ≤ a := by rw [ha, hr1]; positivity
  set D := 8 * (σ₁ - 1 / 2 - η) / η with hD
  have hD0 : 0 ≤ D := by
    rw [hD]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    positivity
  set C₀ := max 1 a * max 1 D with hC₀
  refine ⟨C₀ + 2, max (σ₁ + 4) (max (Real.exp 1) (6 * K)), fun σ hσ hσ1 t ht => ?_⟩
  have hσlo : 1 / 2 + η ≤ σ := by linarith
  have hσhi : σ ≤ 1 + η := by linarith
  set θ' : ℝ := 2 - 2 * σ + ε with hθ'
  set θ : ℝ := (Real.log (σ₁ - σ) - Real.log (σ₁ - 1 - η)) /
      (Real.log (σ₁ - 1 / 2 - η) - Real.log (σ₁ - 1 - η)) with hθ
  have hlt13 : Real.log (σ₁ - 1 - η) < Real.log (σ₁ - 1 / 2 - η) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hl12 := Real.log_le_log (show 0 < σ₁ - 1 - η by linarith)
    (show σ₁ - 1 - η ≤ σ₁ - σ by linarith)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith [Real.log_le_log (show 0 < σ₁ - σ by linarith)
      (show σ₁ - σ ≤ σ₁ - 1 / 2 - η by linarith)]
  have hθθ' : θ ≤ θ' := by
    have h := theta_le (x := x) (η := η) (σ := σ) (by linarith) hσhi
    have e1 : x + (1 + η - σ) = σ₁ - σ := by rw [hσ₁]; ring
    have e2 : x + 1 / 2 = σ₁ - 1 / 2 - η := by rw [hσ₁]; ring
    rw [e1, e2, ← hr1] at h
    refine h.trans ?_
    rw [hr1]
    have h3 : (1 + η - σ) / x ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 ≤ ε * x := by
        have := mul_le_mul_of_nonneg_left hxε hε.le
        rwa [mul_one_div_cancel hε.ne'] at this
      nlinarith
    linarith
  have ht4 : σ₁ + 4 ≤ t := (le_max_left _ _).trans ht
  have hte : Real.exp 1 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htK : 6 * K ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht0 : 0 < t := by linarith
  have hlog1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0]; exact hte
  have hL : Real.log (6 * K * t) ≤ 2 * Real.log t := by
    rw [show 2 * Real.log t = Real.log (t * t) by
      rw [Real.log_mul (by linarith) (by linarith)]; ring]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hL0 : 0 ≤ Real.log (6 * K * t) := Real.log_nonneg (by nlinarith)
  have hmain := log_bound_general hRH hσ₁2 hη0 hη3 hσlo hσhi hK hKb ht4
  simp only at hmain
  set b := 4 * (σ₁ - 1 / 2 - η) * Real.log (6 * K * t) / η with hb
  have hb0 : 0 ≤ b := by
    rw [hb]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    positivity
  have hbD : b ≤ D * Real.log t := by
    rw [hb, hD]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη0]
    have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * (σ₁ - 1 / 2 - η) by linarith)
    linarith
  have hA : a ^ (1 - θ) ≤ max 1 a := by
    rcases le_or_gt a 1 with h | h
    · exact (Real.rpow_le_one ha0 h (by linarith)).trans (le_max_left _ _)
    · calc a ^ (1 - θ) ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
        _ = a := Real.rpow_one a
        _ ≤ max 1 a := le_max_right _ _
  have hB : b ^ θ ≤ max 1 D * Real.log t ^ θ' := by
    calc b ^ θ ≤ (D * Real.log t) ^ θ := Real.rpow_le_rpow hb0 hbD hθ0
      _ = D ^ θ * Real.log t ^ θ := Real.mul_rpow hD0 (by linarith)
      _ ≤ max 1 D * Real.log t ^ θ' := by
          gcongr
          · rcases le_or_gt D 1 with h | h
            · exact (Real.rpow_le_one hD0 h hθ0).trans (le_max_left _ _)
            · calc D ^ θ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hθ1
                _ = D := Real.rpow_one D
                _ ≤ max 1 D := le_max_right _ _
  have hP : 1 ≤ Real.log t ^ θ' := Real.one_le_rpow hlog1 (by linarith)
  have hE : a ^ (1 - θ) * b ^ θ ≤ C₀ * Real.log t ^ θ' := by
    rw [hC₀, mul_assoc]
    exact mul_le_mul hA hB (by positivity) (by positivity)
  have hfin : ∀ c : ℝ, 0 < c → c ≤ Real.exp 2 →
      c * Real.exp (a ^ (1 - θ) * b ^ θ) ≤ Real.exp ((C₀ + 2) * Real.log t ^ θ') := by
    intro c hc hc2
    calc c * Real.exp (a ^ (1 - θ) * b ^ θ) ≤ Real.exp 2 * Real.exp (C₀ * Real.log t ^ θ') := by
          gcongr
      _ = Real.exp (2 + C₀ * Real.log t ^ θ') := by rw [Real.exp_add]
      _ ≤ Real.exp ((C₀ + 2) * Real.log t ^ θ') :=
          Real.exp_le_exp.mpr (by linarith only [hP])
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp (2 : ℝ); linarith
  exact ⟨hmain.1.trans (hfin 2 (by norm_num) h2), hmain.2.trans (hfin 3 (by norm_num) h3)⟩


set_option maxHeartbeats 800000 in
/-- **Under RH, `ζ'/ζ(σ + it) = O((log t)^{2 − 2σ + ε})` uniformly for `σ₀ ≤ σ ≤ 1`**, any
`σ₀ > 1/2`, `ε > 0`. -/
theorem logDeriv_bound_uniform (hRH : RiemannHypothesis) {σ₀ : ℝ} (hσ₀ : 1 / 2 < σ₀) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C T : ℝ, ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 1 → ∀ t : ℝ, T ≤ t →
      ‖deriv riemannZeta ((σ : ℂ) + t * I) / riemannZeta ((σ : ℂ) + t * I)‖ ≤
        C * Real.log t ^ (2 - 2 * σ + ε) := by
  set δ : ℝ := min (ε / 8) ((σ₀ - 1 / 2) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ ε / 8 := min_le_left _ _
  have hδ2 : δ ≤ (σ₀ - 1 / 2) / 2 := min_le_right _ _
  set η : ℝ := min (min (ε / 8) (σ₀ - δ - 1 / 2)) (1 / 4) with hη
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hη1 : η ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ σ₀ - δ - 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη3 : η ≤ 1 / 4 := min_le_right _ _
  set x : ℝ := 1 + 1 / ε with hx
  have hx1 : 1 ≤ x := by
    have : 0 < 1 / ε := by positivity
    linarith
  have hxε : 1 / ε ≤ x := by linarith
  set σ₁ : ℝ := 1 + η + x with hσ₁
  have hσ₁2 : 2 ≤ σ₁ := by linarith
  have hr1 : σ₁ - 1 - η = x := by rw [hσ₁]; ring
  obtain ⟨K, hK, hKb⟩ := RHLindelof.norm_zeta_le_lin
  -- constants
  set M₁ := Real.log (3 * ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2)) + 1)) with hM₁
  have hZ0 : 0 ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (1 + η / 2) := tsum_nonneg fun n => by positivity
  have hM₁0 : 0 ≤ M₁ := (Real.log_pos (by linarith)).le
  set a := 4 * M₁ * (σ₁ - 1 - η) / η with ha
  have ha0 : 0 ≤ a := by rw [ha, hr1]; positivity
  set D := 8 * (σ₁ - 1 / 2 - η) / η with hD
  have hD0 : 0 ≤ D := by
    rw [hD]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    positivity
  set C₀ := max 1 a * max 1 D with hC₀
  refine ⟨C₀ / δ, max (σ₁ + 4) (max (Real.exp 1) (max (6 * K) (Real.exp M₁))),
    fun σ hσ hσ1 t ht => ?_⟩
  have hσlo : 1 / 2 + η ≤ σ - δ := by linarith
  have hσhi : σ ≤ 1 + η := by linarith
  set θ' : ℝ := 2 - 2 * σ + ε with hθ'
  set θ : ℝ := (Real.log (σ₁ - (σ - δ)) - Real.log (σ₁ - 1 - η)) /
      (Real.log (σ₁ - 1 / 2 - η) - Real.log (σ₁ - 1 - η)) with hθ
  have hlt13 : Real.log (σ₁ - 1 - η) < Real.log (σ₁ - 1 / 2 - η) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hl12 := Real.log_le_log (show 0 < σ₁ - 1 - η by linarith)
    (show σ₁ - 1 - η ≤ σ₁ - (σ - δ) by linarith)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by linarith)]
    linarith [Real.log_le_log (show 0 < σ₁ - (σ - δ) by linarith)
      (show σ₁ - (σ - δ) ≤ σ₁ - 1 / 2 - η by linarith)]
  have hθθ' : θ ≤ θ' := by
    have h := theta_le (x := x) (η := η) (σ := σ - δ) (by linarith) (by linarith)
    have e1 : x + (1 + η - (σ - δ)) = σ₁ - (σ - δ) := by rw [hσ₁]; ring
    have e2 : x + 1 / 2 = σ₁ - 1 / 2 - η := by rw [hσ₁]; ring
    rw [e1, e2, ← hr1] at h
    refine h.trans ?_
    rw [hr1]
    have h3 : (1 + η - (σ - δ)) / x ≤ ε / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : 1 ≤ ε * x := by
        have := mul_le_mul_of_nonneg_left hxε hε.le
        rwa [mul_one_div_cancel hε.ne'] at this
      nlinarith
    linarith
  have ht4 : σ₁ + 4 ≤ t := (le_max_left _ _).trans ht
  have hte : Real.exp 1 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htK : 6 * K ≤ t :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht
  have htM : Real.exp M₁ ≤ t :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans ht
  have ht0 : 0 < t := by linarith
  have hlog1 : 1 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0]; exact hte
  have hKt : t ≤ 6 * K * t := le_mul_of_one_le_left ht0.le (by linarith)
  have hL : Real.log (6 * K * t) ≤ 2 * Real.log t := by
    rw [show 2 * Real.log t = Real.log (t * t) by
      rw [Real.log_mul (by linarith) (by linarith)]; ring]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hM : M₁ ≤ Real.log (6 * K * t) := by
    have h1 : M₁ ≤ Real.log t := by rw [Real.le_log_iff_exp_le ht0]; exact htM
    exact h1.trans (Real.log_le_log ht0 hKt)
  have hmain := deriv_bound_general hRH hσ₁2 hη0 hη3 hδ0 hσlo hσhi hK hKb ht4 hM
  simp only at hmain
  set b := 4 * (σ₁ - 1 / 2 - η) * Real.log (6 * K * t) / η with hb
  have hb0 : 0 ≤ b := by
    rw [hb]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    have : 0 ≤ Real.log (6 * K * t) := Real.log_nonneg (by linarith)
    positivity
  have hbD : b ≤ D * Real.log t := by
    rw [hb, hD]
    have : 0 < σ₁ - 1 / 2 - η := by linarith
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hη0]
    have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * (σ₁ - 1 / 2 - η) by linarith)
    linarith
  have hA : a ^ (1 - θ) ≤ max 1 a := by
    rcases le_or_gt a 1 with h | h
    · exact (Real.rpow_le_one ha0 h (by linarith)).trans (le_max_left _ _)
    · calc a ^ (1 - θ) ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
        _ = a := Real.rpow_one a
        _ ≤ max 1 a := le_max_right _ _
  have hB : b ^ θ ≤ max 1 D * Real.log t ^ θ' := by
    calc b ^ θ ≤ (D * Real.log t) ^ θ := Real.rpow_le_rpow hb0 hbD hθ0
      _ = D ^ θ * Real.log t ^ θ := Real.mul_rpow hD0 (by linarith)
      _ ≤ max 1 D * Real.log t ^ θ' := by
          gcongr
          · rcases le_or_gt D 1 with h | h
            · exact (Real.rpow_le_one hD0 h hθ0).trans (le_max_left _ _)
            · calc D ^ θ ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h.le hθ1
                _ = D := Real.rpow_one D
                _ ≤ max 1 D := le_max_right _ _
  have hE : a ^ (1 - θ) * b ^ θ ≤ C₀ * Real.log t ^ θ' := by
    rw [hC₀, mul_assoc]
    exact mul_le_mul hA hB (by positivity) (by positivity)
  calc _ ≤ a ^ (1 - θ) * b ^ θ / δ := hmain
    _ ≤ C₀ * Real.log t ^ θ' / δ := div_le_div_of_nonneg_right hE hδ0.le
    _ = C₀ / δ * Real.log t ^ θ' := by ring


end LeanClassics.RHLogUniform
