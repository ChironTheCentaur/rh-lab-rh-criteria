import LeanClassics.NymanConverse
-- Control for NymanPlancherel/NymanRatio/NymanSmooth/NymanConverse: every example before "Positive controls" MUST
-- fail (lines are pinned in controls/plant_nyman.sh); the positive controls after it MUST NOT. Each is a near miss.
open Complex Real Set MeasureTheory LeanClassics.Nyman LeanClassics.Nyman.Converse
open scoped ArithmeticFunction.Moebius

-- 1. exact representation (error 0) instead of approximation
example (hRH : RiemannHypothesis) : ∃ (n : ℕ) (c : Fin n → ℂ) (θ : Fin n → ℝ),
    (∀ k, 0 < θ k ∧ θ k ≤ 1) ∧ ∑ k, c k * (θ k : ℂ) = 0 ∧
    ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2 ≤ 0 := by
  obtain ⟨n, c, θ, h1, h2, h3⟩ := nyman_of_riemannHypothesis hRH 0 (by norm_num)
  exact ⟨n, c, θ, h1, h2, h3.le⟩
-- 2. the Mellin identity without the constraint ∑ c_k θ_k = 0
example {n : ℕ} (c : Fin n → ℂ) (θ : Fin n → ℝ) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∫ x in Ioc (0 : ℝ) 1, (1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1) =
      (1 + riemannZeta s * ∑ k, c k * (θ k : ℂ) ^ s) / s :=
  mellin_nyman c θ hθ (by simp) hs hs1
-- 3. the Mellin identity on Re s = 1
example {n : ℕ} (c : Fin n → ℂ) (θ : Fin n → ℝ) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hsum : ∑ k, c k * (θ k : ℂ) = 0) {s : ℂ} (hs : 0 < s.re) (hs1 : s.re ≤ 1) :
    ∫ x in Ioc (0 : ℝ) 1, (1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1) =
      (1 + riemannZeta s * ∑ k, c k * (θ k : ℂ) ^ s) / s :=
  mellin_nyman c θ hθ hsum hs hs1
-- 4. A(s) with the sign flipped
example (ν : ℝ → ℝ) (suppν : ν.support ⊆ Icc (1 / 2) 2) {ε N : ℝ} (hN : 0 < N) (hM : 0 < Mn N)
    (s : ℂ) : ∑ k, cN ν ε N k * (θN N k : ℂ) ^ s = D ν N (s + ε) - D ν N (1 + ε) :=
  sum_cN_cpow ν suppν hN hM s
-- 5. the ratio bound without the (|t|+3)^{Kε} factor
example (hRH : RiemannHypothesis) : ∀ t ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ‖riemannZeta ((1 / 2 : ℂ) + t * I)‖ ≤ ‖riemannZeta (((1 / 2 + ε : ℝ) : ℂ) + t * I)‖ := by
  obtain ⟨K, -, hK⟩ := Ratio.norm_zeta_half_le hRH
  exact hK
-- 6. Plancherel with the line s = 1/2 + iξ (2π dropped)
example {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ} (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) :
    ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 =
      ∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ ((1 / 2 + ξ * I : ℂ) - 1)‖ ^ 2 :=
  Plancherel.integral_norm_sq_mellin hg hB
-- 7. the smoothed approximation with N^{−ε} (twice the proved decay)
example (hRH : RiemannHypothesis) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ,
      ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-Smooth.wε ε τ) * (Smooth1 ν κ (n / N) : ℂ)) -
        (riemannZeta (Smooth.wε ε τ))⁻¹‖ ≤ C * N ^ (-ε) * (1 + |τ|) ^ (1 / 8 : ℝ) :=
  Smooth.smoothed_inv_zeta hRH diffν νpos suppν mass_one hκ hκ1 hε hε4
-- 8. the smoothed approximation on the line Re w = 1/2 itself (ε = 0)
example (hRH : RiemannHypothesis) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ,
      ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-Smooth.wε 0 τ) * (Smooth1 ν κ (n / N) : ℂ)) -
        (riemannZeta (Smooth.wε 0 τ))⁻¹‖ ≤ C * N ^ (-(0 / 2 : ℝ)) * (1 + |τ|) ^ (1 / 8 : ℝ) :=
  Smooth.smoothed_inv_zeta hRH diffν νpos suppν mass_one hκ hκ1 (by norm_num) (by norm_num)

-- Positive controls: the true statements, retyped
example : RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ) (θ : Fin n → ℝ),
    (∀ k, 0 < θ k ∧ θ k ≤ 1) ∧ ∑ k, c k * (θ k : ℂ) = 0 ∧
    ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2 < η :=
  riemannHypothesis_iff_nyman
example {n : ℕ} (c : Fin n → ℂ) (θ : Fin n → ℝ) (hθ : ∀ k, 0 < θ k ∧ θ k ≤ 1)
    (hsum : ∑ k, c k * (θ k : ℂ) = 0) {s : ℂ} (hs : 0 < s.re) (hs1 : s.re < 1) :
    ∫ x in Ioc (0 : ℝ) 1, (1 - ∑ k, c k * ((Int.fract (θ k / x) : ℝ) : ℂ)) * (x : ℂ) ^ (s - 1) =
      (1 + riemannZeta s * ∑ k, c k * (θ k : ℂ) ^ s) / s :=
  mellin_nyman c θ hθ hsum hs hs1
example (ν : ℝ → ℝ) (suppν : ν.support ⊆ Icc (1 / 2) 2) {ε N : ℝ} (hN : 0 < N) (hM : 0 < Mn N)
    (s : ℂ) : ∑ k, cN ν ε N k * (θN N k : ℂ) ^ s = D ν N (1 + ε) - D ν N (s + ε) :=
  sum_cN_cpow ν suppν hN hM s
example {g : ℝ → ℂ} (hg : Measurable g) {B : ℝ} (hB : ∀ x ∈ Ioc (0 : ℝ) 1, ‖g x‖ ≤ B) :
    ∫ x in Ioc (0 : ℝ) 1, ‖g x‖ ^ 2 =
      ∫ ξ : ℝ, ‖∫ x in Ioc (0 : ℝ) 1, g x * (x : ℂ) ^ ((1 / 2 + 2 * π * ξ * I : ℂ) - 1)‖ ^ 2 :=
  Plancherel.integral_norm_sq_mellin hg hB
example (hRH : RiemannHypothesis) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1)
    {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 1 ≤ N → ∀ τ : ℝ,
      ‖(∑' n : ℕ, (μ n : ℂ) * (n : ℂ) ^ (-Smooth.wε ε τ) * (Smooth1 ν κ (n / N) : ℂ)) -
        (riemannZeta (Smooth.wε ε τ))⁻¹‖ ≤ C * N ^ (-(ε / 2)) * (1 + |τ|) ^ (1 / 8 : ℝ) :=
  Smooth.smoothed_inv_zeta hRH diffν νpos suppν mass_one hκ hκ1 hε hε4
