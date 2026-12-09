/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VonKochSharp.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
von Koch (1901), sharp form: under the Riemann hypothesis, ψ(x) = x + O(√x log² x).

Proof. The same test function as `VonKoch` (k(u) = e^{u/2} s(2u)(1 − s((u − a)/η)), a = log x or
log x − η, η = x^{-1/2}) and zeta23's Weil explicit formula, with two sharpenings:
* the L¹ norms are bounded through ∫₀^{a+η} e^{u/2} du ≤ 2e^{(a+η)/2} instead of by length × sup, so
  ‖k‖₁ ≤ 2M, ‖k′‖₁ ≤ 7cM and ‖k″‖₁ ≤ 14cM + 6c²M/η with M = e^{(a+η)/2} ≍ √x;
* the interpolation exponent is θ = 1/log x, with explicit constants: ∑_ρ m_ρ/|γ|^{1+θ} ≤ K₀/θ² (from
  zeta23's local count N(t, t+1] ≤ A₀ log(|t| + 3), log y ≤ y^δ/δ and ∑ n^{-1-u} ≤ 1 + 1/u), and the
  Γ-integral is ≤ K₁/θ² (A + B) using ∫ (1 + |r|)^{-1-δ} dr = 2/δ.
Then ‖k′‖₁^{1−θ}‖k″‖₁^θ ≤ 20c²M η^{−θ} = 20c²M e^{1/2}, and every error term is O(√x log² x).
-/
import LeanClassics.VonKoch

open Complex Filter Topology MeasureTheory Set
open LeanClassics.VonKoch

noncomputable section

namespace LeanClassics.VonKochSharp

local notation "sT" => Real.smoothTransition

/-! ### Pointwise bounds through e^{u/2} -/

lemma abs_E_self (u : ℝ) : |E u| ≤ E u := le_of_eq (abs_of_pos (E_pos u))

section bounds

variable {a η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {c : ℝ} (hc1 : 1 ≤ c)
  (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
include hη

lemma abs_F_le_E (u : ℝ) : |F a η u| ≤ (Icc 0 (a + η)).indicator (fun u => 1 * E u) u := by
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    have := abs_mul3_le (abs_E_self u) (abs_P_le u) (abs_Q_le a η u)
    simpa [F] using this
  · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).1, abs_zero]

include hc1 hc in
lemma abs_F1_le_E (u : ℝ) : |F1 a η u| ≤ (Icc 0 (a + η)).indicator (fun u => 3 * c * E u) u
    + (Icc a (a + η)).indicator (fun _ => c * M a η / η) u := by
  have hM : 0 ≤ M a η := (Real.exp_pos _).le
  have hE0 := E_pos u
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    have hEM := abs_E_le hu.2
    have hE2 : |E u / 2| ≤ E u / 2 := le_of_eq (abs_of_pos (by positivity))
    have t1 := abs_mul3_le hE2 (abs_P_le u) (abs_Q_le a η u)
    have t2 := abs_mul3_le (abs_E_self u) (abs_P1_le hc u) (abs_Q_le a η u)
    have hk : E u / 2 ≤ c * E u := by nlinarith
    unfold F1
    by_cases hJ : u ∈ Icc a (a + η)
    · rw [indicator_of_mem hJ]
      have t3 := abs_mul3_le hEM (abs_P_le u) (abs_Q1_le (a := a) hη hc u)
      have := abs_add_three (E u / 2 * P u * Q a η u) (E u * P1 u * Q a η u)
        (E u * P u * Q1 a η u)
      have e : M a η * 1 * (c / η) = c * M a η / η := by ring
      linarith [show E u * (2 * c) * 1 = 2 * (c * E u) by ring]
    · rw [indicator_of_notMem hJ, Q1_eq_zero hη hJ]
      have := abs_add_le (E u / 2 * P u * Q a η u) (E u * P1 u * Q a η u)
      simp only [mul_zero, add_zero]
      linarith [show E u * (2 * c) * 1 = 2 * (c * E u) by ring]
  · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).2.1, abs_zero, zero_add]
    exact indicator_nonneg (fun _ _ => by positivity) _

include hη1 hc1 hc in
lemma abs_F2_le_E (u : ℝ) : |F2 a η u| ≤ (Icc 0 (a + η)).indicator (fun u => 7 * c * E u) u
    + (Icc a (a + η)).indicator (fun _ => 6 * c ^ 2 * M a η / η ^ 2) u := by
  have hM : 0 ≤ M a η := (Real.exp_pos _).le
  have hE0 := E_pos u
  by_cases hu : u ∈ Icc 0 (a + η)
  · rw [indicator_of_mem hu]
    have hEM := abs_E_le hu.2
    have hE4 : |E u / 4| ≤ E u / 4 := le_of_eq (abs_of_pos (by positivity))
    have hE2 : |2 * (E u / 2)| ≤ E u := le_of_eq (by rw [show 2 * (E u / 2) = E u by ring,
      abs_of_pos hE0])
    have hE2M : |2 * (E u / 2)| ≤ M a η := by
      rw [show 2 * (E u / 2) = E u by ring]; exact hEM
    have hE2' : |2 * E u| ≤ 2 * M a η := by rw [abs_mul, abs_two]; linarith
    have t1 := abs_mul3_le hE4 (abs_P_le u) (abs_Q_le a η u)
    have t2 := abs_mul3_le hE2 (abs_P1_le hc u) (abs_Q_le a η u)
    have t4 := abs_mul3_le (abs_E_self u) (abs_P2_le hc u) (abs_Q_le a η u)
    have hk : E u / 4 ≤ c * E u := by nlinarith
    unfold F2
    by_cases hJ : u ∈ Icc a (a + η)
    · rw [indicator_of_mem hJ]
      have t3 := abs_mul3_le hE2M (abs_P_le u) (abs_Q1_le (a := a) hη hc u)
      have t5 := abs_mul3_le hE2' (abs_P1_le hc u) (abs_Q1_le (a := a) hη hc u)
      have t6 := abs_mul3_le hEM (abs_P_le u) (abs_Q2_le (a := a) hη hc u)
      have s1 := abs_add_three (E u / 4 * P u * Q a η u) (2 * (E u / 2) * P1 u * Q a η u)
        (2 * (E u / 2) * P u * Q1 a η u)
      have s2 := abs_add_three (E u * P2 u * Q a η u) (2 * E u * P1 u * Q1 a η u)
        (E u * P u * Q2 a η u)
      have s3 := abs_add_le (E u / 4 * P u * Q a η u + 2 * (E u / 2) * P1 u * Q a η u
        + 2 * (E u / 2) * P u * Q1 a η u)
        (E u * P2 u * Q a η u + 2 * E u * P1 u * Q1 a η u + E u * P u * Q2 a η u)
      have hη2 : 0 < η ^ 2 := pow_pos hη 2
      have k1 : c / η ≤ c / η ^ 2 := by
        apply div_le_div_of_nonneg_left (by linarith) hη2
        nlinarith
      have k2 : c ≤ c ^ 2 := by nlinarith
      have k3 : c / η ^ 2 ≤ c ^ 2 / η ^ 2 := div_le_div_of_nonneg_right k2 hη2.le
      have e : 6 * c ^ 2 * M a η / η ^ 2 = 6 * M a η * (c ^ 2 / η ^ 2) := by ring
      have e' : E u / 4 * P u * Q a η u + 2 * (E u / 2) * P1 u * Q a η u
          + 2 * (E u / 2) * P u * Q1 a η u + E u * P2 u * Q a η u + 2 * E u * P1 u * Q1 a η u
          + E u * P u * Q2 a η u
          = E u / 4 * P u * Q a η u + 2 * (E u / 2) * P1 u * Q a η u
            + 2 * (E u / 2) * P u * Q1 a η u
            + (E u * P2 u * Q a η u + 2 * E u * P1 u * Q1 a η u + E u * P u * Q2 a η u) := by
        ring
      rw [e, e']
      have b3 : M a η * 1 * (c / η) ≤ M a η * (c ^ 2 / η ^ 2) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left (k1.trans k3) hM
      have b5 : 2 * M a η * (2 * c) * (c / η) ≤ 4 * M a η * (c ^ 2 / η ^ 2) := by
        have : c * (c / η) ≤ c ^ 2 / η ^ 2 := by
          rw [show c * (c / η) = c ^ 2 / η by ring]
          exact div_le_div_of_nonneg_left (by positivity) hη2 (by nlinarith)
        nlinarith
      have b6 : M a η * 1 * (c / η ^ 2) ≤ M a η * (c ^ 2 / η ^ 2) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left k3 hM
      linarith [show E u * (2 * c) * 1 = 2 * (c * E u) by ring,
        show E u * (4 * c) * 1 = 4 * (c * E u) by ring,
        show 7 * c * E u = 7 * (c * E u) by ring]
    · rw [indicator_of_notMem hJ, Q1_eq_zero hη hJ, Q2_eq_zero hη hJ]
      have s1 := abs_add_three (E u / 4 * P u * Q a η u) (2 * (E u / 2) * P1 u * Q a η u)
        (E u * P2 u * Q a η u)
      simp only [mul_zero, add_zero]
      linarith [show E u * (2 * c) * 1 = 2 * (c * E u) by ring,
        show E u * (4 * c) * 1 = 4 * (c * E u) by ring,
        show 7 * c * E u = 7 * (c * E u) by ring]
  · rw [indicator_of_notMem hu, (F_eq_zero_of_not_mem hη hu).2.2, abs_zero, zero_add]
    exact indicator_nonneg (fun _ _ => by positivity) _

end bounds

/-! ### Sharp L¹ norms -/

lemma integral_indicator_E (C b : ℝ) (hb : 0 ≤ b) :
    ∫ u, (Icc 0 b).indicator (fun u => C * E u) u = C * (2 * (Real.exp (b / 2) - 1)) := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hb, intervalIntegral.integral_const_mul]
  congr 1
  have := intervalIntegral.integral_comp_div (a := 0) (b := b) Real.exp (two_ne_zero (α := ℝ))
  simp only [E]
  rw [this, integral_exp, zero_div, Real.exp_zero, smul_eq_mul]

lemma integrable_indicator_E (C b : ℝ) :
    Integrable ((Icc 0 b).indicator (fun u => C * E u)) :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const 2))).integrableOn_Icc
    ).integrable_indicator measurableSet_Icc

lemma two_E_le (C b : ℝ) (hC : 0 ≤ C) : C * (2 * (Real.exp (b / 2) - 1)) ≤ 2 * C * Real.exp (b / 2) := by
  nlinarith

section k

variable {a η : ℝ} (hη : 0 < η) (ha : 0 ≤ a)
include hη ha

lemma I0_le : ∫ u, ‖k a η u‖ ≤ 2 * M a η := by
  have := integral_mono_of_nonneg (f := fun u => ‖k a η u‖)
    (g := (Icc 0 (a + η)).indicator (fun u => 1 * E u)) (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_indicator_E _ _) (Eventually.of_forall fun u => by
      simp only [k, Complex.norm_real, Real.norm_eq_abs]; exact abs_F_le_E hη u)
  rw [integral_indicator_E _ _ (by linarith)] at this
  have h2 := two_E_le 1 (a + η) zero_le_one
  unfold M; linarith

variable {c : ℝ} (hc1 : 1 ≤ c) (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c)
include hc1 hc

lemma I1_le : ∫ u, ‖deriv (k a η) u‖ ≤ 7 * c * M a η := by
  have := integral_mono_of_nonneg (f := fun u => ‖deriv (k a η) u‖)
    (g := fun u => (Icc 0 (a + η)).indicator (fun u => 3 * c * E u) u
      + (Icc a (a + η)).indicator (fun _ => c * M a η / η) u)
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_indicator_E _ _).add (integrable_indicator_Icc _ _ _))
    (Eventually.of_forall fun u => by
      simp only [deriv_k, Complex.norm_real, Real.norm_eq_abs]; exact abs_F1_le_E hη hc1 hc u)
  rw [integral_add (integrable_indicator_E _ _) (integrable_indicator_Icc _ _ _),
    integral_indicator_E _ _ (by linarith), integral_indicator_Icc _ _ _ (by linarith)] at this
  have h2 := two_E_le (3 * c) (a + η) (by linarith)
  have e : c * M a η / η * (a + η - a) = c * M a η := by field_simp; ring
  unfold M at *; linarith

lemma I2_le (hη1 : η ≤ 1) :
    ∫ u, ‖deriv (deriv (k a η)) u‖ ≤ 14 * c * M a η + 6 * c ^ 2 * M a η / η := by
  have := integral_mono_of_nonneg (f := fun u => ‖deriv (deriv (k a η)) u‖)
    (g := fun u => (Icc 0 (a + η)).indicator (fun u => 7 * c * E u) u
      + (Icc a (a + η)).indicator (fun _ => 6 * c ^ 2 * M a η / η ^ 2) u)
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((integrable_indicator_E _ _).add (integrable_indicator_Icc _ _ _))
    (Eventually.of_forall fun u => by
      simp only [deriv_deriv_k, Complex.norm_real, Real.norm_eq_abs]
      exact abs_F2_le_E hη hη1 hc1 hc u)
  rw [integral_add (integrable_indicator_E _ _) (integrable_indicator_Icc _ _ _),
    integral_indicator_E _ _ (by linarith), integral_indicator_Icc _ _ _ (by linarith)] at this
  have h2 := two_E_le (7 * c) (a + η) (by linarith)
  have e : 6 * c ^ 2 * M a η / η ^ 2 * (a + η - a) = 6 * c ^ 2 * M a η / η := by
    field_simp; ring
  unfold M at *; linarith

end k

/-! ### Explicit bounds for the zero sums -/

lemma tsum_rpow_le {u : ℝ} (hu : 0 < u) :
    ∑' k : ℕ, (k : ℝ) ^ (-(1 + u)) ≤ 1 + 1 / u := by
  have hs : Summable fun k : ℕ => (k : ℝ) ^ (-(1 + u)) :=
    Real.summable_nat_rpow.2 (by linarith)
  rw [hs.tsum_eq_zero_add]
  have h0 : ((0 : ℕ) : ℝ) ^ (-(1 + u)) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  have e : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + u)) = 1 / ((n : ℝ) + 1) ^ (1 + u) := fun n => by
    rw [Real.rpow_neg (by positivity), one_div]; push_cast; ring
  simp only [h0, zero_add, e]
  have h1 := ZetaAsymptotics.zeta_limit_aux1 (s := 1 + u) (by linarith)
  have h2 : 0 ≤ ZetaAsymptotics.termTSum (1 + u) :=
    tsum_nonneg fun n => ZetaAsymptotics.term_nonneg _ _
  have h3 : 1 / (1 + u - 1) = 1 / u := by ring
  rw [h3] at h1
  nlinarith

lemma four_rpow_le {δ : ℝ} (hδ : δ ≤ 1 / 2) : (4 : ℝ) ^ δ ≤ 2 := by
  calc (4 : ℝ) ^ δ ≤ 4 ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ
    _ = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

lemma log_div_rpow_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (k : ℕ) :
    Real.log ((k : ℝ) + 3) / (k : ℝ) ^ (1 + θ) ≤ 4 / θ * (k : ℝ) ^ (-(1 + θ / 2)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), div_zero,
      mul_zero]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ : 0 < θ / 2 := by positivity
  have hlog := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ (k : ℝ) + 3) hδ
  have hpow : ((k : ℝ) + 3) ^ (θ / 2) ≤ 2 * (k : ℝ) ^ (θ / 2) := by
    calc ((k : ℝ) + 3) ^ (θ / 2) ≤ (4 * (k : ℝ)) ^ (θ / 2) :=
          Real.rpow_le_rpow (by positivity) (by linarith) hδ.le
      _ = 4 ^ (θ / 2) * (k : ℝ) ^ (θ / 2) := Real.mul_rpow (by norm_num) hk0.le
      _ ≤ 2 * (k : ℝ) ^ (θ / 2) := by
          gcongr; exact four_rpow_le (by linarith)
  have e : (k : ℝ) ^ (-(1 + θ / 2)) * (k : ℝ) ^ (1 + θ) = (k : ℝ) ^ (θ / 2) := by
    rw [← Real.rpow_add hk0]; congr 1; ring
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hk0 _), mul_assoc, e]
  calc Real.log ((k : ℝ) + 3) ≤ ((k : ℝ) + 3) ^ (θ / 2) / (θ / 2) := hlog
    _ ≤ 2 * (k : ℝ) ^ (θ / 2) / (θ / 2) := by gcongr
    _ = 4 / θ * (k : ℝ) ^ (θ / 2) := by field_simp; ring

lemma tsum_g_le {A₀ : ℝ} (hA₀ : 0 ≤ A₀) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑' k : ℕ, A₀ * Real.log ((k : ℝ) + 3) / (k : ℝ) ^ (1 + θ) ≤ 12 * A₀ / θ ^ 2 := by
  have hs2 : Summable fun k : ℕ => (k : ℝ) ^ (-(1 + θ / 2)) :=
    Real.summable_nat_rpow.2 (by linarith)
  have hs1 := LeanClassics.RvM.summable_log_div_rpow (a := 1 + θ) (by linarith) A₀ hA₀
  have hle : ∀ k : ℕ, A₀ * Real.log ((k : ℝ) + 3) / (k : ℝ) ^ (1 + θ) ≤
      A₀ * (4 / θ) * (k : ℝ) ^ (-(1 + θ / 2)) := fun k => by
    rw [mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (log_div_rpow_le hθ0 hθ1 k) hA₀
  refine (hs1.tsum_le_tsum hle (hs2.mul_left _)).trans ?_
  rw [tsum_mul_left]
  have h := tsum_rpow_le (u := θ / 2) (by positivity)
  have h1 : 1 / (θ / 2) = 2 / θ := one_div_div θ 2
  have h3 : 1 + 2 / θ ≤ 3 / θ := by
    have : 1 ≤ 1 / θ := by rw [le_div_iff₀ hθ0]; linarith
    rw [show 3 / θ = 1 / θ + 2 / θ by ring]; linarith
  calc A₀ * (4 / θ) * ∑' k : ℕ, (k : ℝ) ^ (-(1 + θ / 2)) ≤ A₀ * (4 / θ) * (3 / θ) :=
        mul_le_mul_of_nonneg_left (h.trans (by rw [h1]; exact h3)) (by positivity)
    _ = 12 * A₀ / θ ^ 2 := by field_simp; ring

open Zeta23 Zeta23.RvM LeanClassics.RvM in
lemma tsum_upper_le {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (hA : ∀ t : ℝ, (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∑' ρ : UpperZero, ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ (1 + θ) ≤
      W (wa 2) 0 1 + 12 * A₀ / θ ^ 2 := by
  set a : ℝ := 1 + θ with ha
  set g : ℕ → ℝ := fun k => A₀ * Real.log ((k : ℝ) + 3) / (k : ℝ) ^ a with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [hg]
    have : 0 ≤ Real.log ((k : ℝ) + 3) :=
      Real.log_nonneg (by linarith [k.cast_nonneg (α := ℝ)])
    positivity
  have hgs : Summable g := summable_log_div_rpow (by linarith) A₀ hA₀
  have hW0 : ∀ n : ℕ, W (wa a) 0 ((n : ℝ) + 1) ≤ W (wa a) 0 1 + ∑ k ∈ Finset.range (n + 1), g k := by
    intro n
    induction n with
    | zero =>
      have := hg0 0
      simpa using this
    | succ n ih =>
      have hsplit := W_add (wa a) (a := 0) (b := (n : ℝ) + 1) (c := ((n + 1 : ℕ) : ℝ) + 1)
        (by positivity) (by push_cast; linarith)
      have hwin := W_wa_window (by linarith : (0 : ℝ) ≤ a) (n := n + 1) (by omega) hA
      push_cast at hsplit hwin ⊢
      rw [hsplit, Finset.sum_range_succ]
      have : g (n + 1) = A₀ * Real.log ((n : ℝ) + 1 + 3) / ((n : ℝ) + 1) ^ a := by
        simp only [hg]; push_cast; ring_nf
      rw [this]
      linarith
  set B : ℝ := W (wa a) 0 1 + ∑' k, g k with hB
  have hWB : ∀ n : ℕ, W (wa a) 0 ((n : ℝ) + 1) ≤ B := fun n =>
    (hW0 n).trans (by
      have := hgs.sum_le_tsum (Finset.range (n + 1)) (fun k _ => hg0 k)
      simp only [hB]; linarith)
  have hfin : ∀ u : Finset UpperZero,
      ∑ x ∈ u, ((analyticOrderAt riemannZeta x.1).toNat : ℝ) / x.1.im ^ a ≤ B := by
    intro u
    set n : ℕ := ⌈∑ x ∈ u, x.1.im⌉₊ with hn
    have hsub : u.map (Function.Embedding.subtype _) ⊆
        (zerosIn_finite 0 ((n : ℝ) + 1)).toFinset := by
      intro ρ hρ
      rw [Finset.mem_map] at hρ
      obtain ⟨x, hx, rfl⟩ := hρ
      rw [Set.Finite.mem_toFinset]
      refine mem_zerosIn_of_upper x ?_
      have h1 : x.1.im ≤ ∑ y ∈ u, y.1.im :=
        Finset.single_le_sum (f := fun y : UpperZero => y.1.im) (fun y _ => y.2.2.2.2.le) hx
      have h2 : ∑ y ∈ u, y.1.im ≤ n := Nat.le_ceil _
      linarith
    have hnn' : ∀ ρ ∈ (zerosIn_finite 0 ((n : ℝ) + 1)).toFinset, 0 ≤ wa a ρ := fun ρ hρ => by
      rw [Set.Finite.mem_toFinset] at hρ
      have := (upper_of_mem_zerosIn le_rfl hρ).2.2.2
      unfold wa; positivity
    calc ∑ x ∈ u, ((analyticOrderAt riemannZeta x.1).toNat : ℝ) / x.1.im ^ a
        = ∑ ρ ∈ u.map (Function.Embedding.subtype _), wa a ρ := by
          rw [Finset.sum_map]; rfl
      _ ≤ W (wa a) 0 ((n : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ h _ => hnn' ρ h)
      _ ≤ B := hWB n
  have hB0 : 0 ≤ B := by simpa using hfin ∅
  refine (tsum_le_of_sum_le' hB0 hfin).trans ?_
  have hW12 : W (wa a) 0 1 ≤ W (wa 2) 0 1 := by
    unfold W
    refine Finset.sum_le_sum fun ρ hρ => ?_
    rw [Set.Finite.mem_toFinset] at hρ
    have hpos := (upper_of_mem_zerosIn le_rfl hρ).2.2.2
    have hle1 : ρ.im ≤ 1 := hρ.2.2
    unfold wa
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_ge hpos hle1 (by linarith))
  have := tsum_g_le hA₀ hθ0 hθ1
  simp only [hB]
  linarith

section carrier

open Zeta23 Zeta23.XiPrime Zeta23.XiPrime.ZeroFree
open scoped ComplexConjugate

local notation "C" => zetaZeroConfig.carrier

lemma tsum_carrier_le {s : ℝ} (hs : 1 < s) :
    ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ s ≤
      2 * ∑' ρ : LeanClassics.RvM.UpperZero,
        ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ s := by
  set g : LeanClassics.RvM.UpperZero → ℝ :=
    fun ρ => ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ s with hg
  have hgs : Summable g := LeanClassics.RvM.summable_mult_div_im_rpow hs
  have hg0 : ∀ ρ, 0 ≤ g ρ := fun ρ => by
    simp only [hg]; have := ρ.2.2.2.2; positivity
  set S : Set C := {ρ | 0 < (ρ : ℂ).im}
  let φp : S → LeanClassics.RvM.UpperZero := fun ρ =>
    ⟨ρ.1.1, ρ.1.2.1, ρ.1.2.2.1, ρ.1.2.2.2, ρ.2⟩
  have hφp : Function.Injective φp := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    have := congrArg Subtype.val h
    exact this
  have hne1 : ∀ ρ : C, (ρ : ℂ) ≠ 1 := fun ρ h => by
    have := ρ.2.2.2; rw [h, Complex.one_re] at this; exact lt_irrefl _ this
  let φm : (Sᶜ : Set C) → LeanClassics.RvM.UpperZero := fun ρ =>
    ⟨conj (ρ.1 : ℂ), by
      rw [riemannZeta_conj (hne1 ρ.1), ρ.1.2.1, map_zero], by
      rw [Complex.conj_re]; exact ρ.1.2.2.1, by
      rw [Complex.conj_re]; exact ρ.1.2.2.2, by
      rw [Complex.conj_im]
      have h1 : ¬ 0 < (ρ.1 : ℂ).im := ρ.2
      have h2 := im_ne_zero ρ.1
      have : (ρ.1 : ℂ).im < 0 := lt_of_le_of_ne (not_lt.mp h1) h2
      linarith⟩
  have hφm : Function.Injective φm := fun x y h => by
    apply Subtype.ext; apply Subtype.ext
    have := congrArg (fun z => conj (Subtype.val z)) h
    simpa [φm] using this
  have hf := summable_carrier_rpow hs
  rw [← hf.tsum_subtype_add_tsum_subtype_compl S, two_mul]
  refine add_le_add ?_ ?_
  · refine (hf.subtype S).tsum_le_tsum_of_inj φp hφp (fun c _ => hg0 c) (fun ρ => le_of_eq ?_) hgs
    have : 0 < (ρ.1 : ℂ).im := ρ.2
    simp only [hg, φp, abs_of_pos this]
    rfl
  · refine (hf.subtype Sᶜ).tsum_le_tsum_of_inj φm hφm (fun c _ => hg0 c) (fun ρ => le_of_eq ?_) hgs
    have h1 : ¬ 0 < (ρ.1 : ℂ).im := ρ.2
    simp only [hg, φm, Complex.conj_im]
    rw [abs_of_nonpos (not_lt.mp h1), analyticOrderAt_zeta_conj (hne1 ρ.1)]
    rfl

/-- `∑_ρ m_ρ/|γ|^{1+θ} ≤ K₀/θ²` for `0 < θ ≤ 1`. -/
lemma carrier_le : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 →
    ∑' ρ : C, (zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ) ≤ K₀ / θ ^ 2 := by
  obtain ⟨A₀, hA₀1, hA⟩ := Zeta23.RvM.zeta_local_zero_count
  set W2 := LeanClassics.RvM.W (LeanClassics.RvM.wa 2) 0 1 with hW2d
  have hW2 : 0 ≤ W2 := by
    refine Finset.sum_nonneg fun ρ hρ => ?_
    rw [Set.Finite.mem_toFinset] at hρ
    have := (LeanClassics.RvM.upper_of_mem_zerosIn le_rfl hρ).2.2.2
    unfold LeanClassics.RvM.wa; positivity
  refine ⟨2 * (W2 + 12 * A₀), by positivity, fun θ hθ0 hθ1 => ?_⟩
  have h1 := tsum_carrier_le (s := 1 + θ) (by linarith)
  have h2 := tsum_upper_le (by linarith) hA hθ0 hθ1
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ21 : θ ^ 2 ≤ 1 := by nlinarith
  have h3 : W2 ≤ W2 / θ ^ 2 := by
    rw [le_div_iff₀ hθ2]; nlinarith
  have e : 2 * (W2 + 12 * A₀) / θ ^ 2 = 2 * (W2 / θ ^ 2 + 12 * A₀ / θ ^ 2) := by ring
  rw [e]
  linarith

end carrier

/-! ### The Γ-integral with explicit dependence on θ -/

lemma integral_one_add_abs_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∫ r : ℝ, (1 + ‖r‖) ^ (-(1 + δ)) = 2 / δ := by
  simp only [Real.norm_eq_abs]
  rw [integral_comp_abs (f := fun x : ℝ => (1 + x) ^ (-(1 + δ)))]
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -(1 + x) ^ (-δ) / δ)
      ((1 + x) ^ (-(1 + δ))) x := by
    intro x hx
    have hx' : 0 < 1 + x := by linarith [mem_Ici.mp hx]
    have := ((hasDerivAt_id x).const_add 1).rpow_const (p := -δ) (Or.inl hx'.ne')
    have h2 := this.neg.div_const δ
    simp only [id] at h2
    refine h2.congr_deriv ?_
    rw [show -δ - 1 = -(1 + δ) by ring]
    field_simp
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (1 + x) ^ (-(1 + δ)) := fun x hx =>
    Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _
  have hlim : Tendsto (fun x : ℝ => -(1 + x) ^ (-δ) / δ) atTop (𝓝 0) := by
    have : Tendsto (fun x : ℝ => (1 + x) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    simpa using this.neg.div_const δ
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim]
  simp
  ring

lemma gamma_term_bound' : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ a η : ℝ, 0 < η →
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤
      Kg / θ ^ 2 * ((∫ u, ‖k a η u‖) + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) := by
  obtain ⟨Cd, hCd, hG⟩ := gammaBracket_bound
  refine ⟨64 * Cd, by positivity, fun θ hθ0 hθ1 a η hη => ?_⟩
  set δ := θ / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have hint : Integrable (fun r : ℝ => (1 + ‖r‖) ^ (-(1 + δ))) :=
    integrable_one_add_norm (by simp; linarith)
  have hI : ∫ r : ℝ, (1 + ‖r‖) ^ (-(1 + δ)) = 2 / δ := integral_one_add_abs_rpow hδ0
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hpt : ∀ r : ℝ, ‖Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖ ≤
      (4 * Cd * (2 / δ) * (A + B)) * (1 + ‖r‖) ^ (-(1 + δ)) := fun r => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := norm_h_le_decay (a := a) hη hθ0.le hθ1 r
    have h2 := (hG r).trans (mul_le_mul_of_nonneg_left (log_le_rpow_one_add hδ0 hδ1 r) hCd.le)
    have hp : 0 < 1 + |r| := by positivity
    have e : (1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ) = (1 + |r|) ^ (-(1 + δ)) := by
      rw [← Real.rpow_sub hp]; congr 1; rw [hδ]; ring
    calc ‖Zeta23.paperFT (k a η) r‖ * |Zeta23.EF.gammaBracket r|
        ≤ (4 * (A + B) / (1 + |r|) ^ (1 + θ)) * (Cd * (2 / δ * (1 + |r|) ^ δ)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = (4 * Cd * (2 / δ) * (A + B)) * ((1 + |r|) ^ δ / (1 + |r|) ^ (1 + θ)) := by ring
      _ = _ := by rw [e]
  have hnorm := norm_integral_le_of_norm_le (hint.const_mul (4 * Cd * (2 / δ) * (A + B)))
    (Eventually.of_forall hpt)
  rw [integral_const_mul, hI] at hnorm
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  rw [norm_mul]
  have e : 4 * Cd * (2 / δ) * (A + B) * (2 / δ) = 64 * Cd / θ ^ 2 * (A + B) := by
    rw [hδ]; field_simp; ring
  calc ‖(1 / (2 * Real.pi) : ℂ)‖ *
        ‖∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)‖
      ≤ 1 * (4 * Cd * (2 / δ) * (A + B) * (2 / δ)) :=
        mul_le_mul hc hnorm (norm_nonneg _) zero_le_one
    _ = 64 * Cd / θ ^ 2 * (A + B) := by rw [one_mul, e]

/-! ### The error bound with explicit dependence on θ -/

lemma err_bound' (hRH : RiemannHypothesis) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ a η : ℝ, 0 < η → 0 ≤ a →
      |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)| ≤ (a + η) + D / θ ^ 2 * ((∫ u, ‖k a η u‖)
        + (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ) := by
  obtain ⟨Kg, hKg, hΓ⟩ := gamma_term_bound'
  obtain ⟨K₀, hK₀, hS⟩ := carrier_le
  refine ⟨Kg + K₀, by positivity, fun θ hθ0 hθ1 a η hη ha => ?_⟩
  set A := ∫ u, ‖k a η u‖
  set B := (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
  have hA : 0 ≤ A := integral_nonneg fun _ => norm_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
    (Real.rpow_nonneg (integral_nonneg fun _ => norm_nonneg _) _)
  have hid := ef_identity (a := a) hη
  rw [paperFT_neg_I_half] at hid
  have hw := norm_paperFT_I_half (a := a) hη ha
  have hZ := zero_sum_bound (a := a) hRH hθ0 hθ1 hη
  have hSθ := hS θ hθ0 hθ1
  have hG := hΓ θ hθ0 hθ1 a η hη
  have hdiff : ((primeSum a η - ∫ u, F a η u * Real.exp (u / 2) : ℝ) : ℂ)
      = Zeta23.paperFT (k a η) (I / 2)
        + ((1 / (2 * Real.pi) : ℂ) *
          ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ))
        - ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ) := by
    rw [Complex.ofReal_sub, hid]
    generalize (∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)) = G
    generalize (∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ)) = Z
    ring
  have hn : |primeSum a η - ∫ u, F a η u * Real.exp (u / 2)|
      = ‖((primeSum a η - ∫ u, F a η u * Real.exp (u / 2) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hn, hdiff]
  have h1 := norm_sub_le (Zeta23.paperFT (k a η) (I / 2)
        + ((1 / (2 * Real.pi) : ℂ) *
          ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ)))
      (∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (ρ : ℂ) : ℂ) * Zeta23.paperFT (k a η) (Zeta23.gammaOf ρ))
  have h2 := norm_add_le (Zeta23.paperFT (k a η) (I / 2))
      ((1 / (2 * Real.pi) : ℂ) *
        ∫ r : ℝ, Zeta23.paperFT (k a η) r * (Zeta23.EF.gammaBracket r : ℂ))
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hBS : B * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (1 + θ) ≤ K₀ / θ ^ 2 * (A + B) := by
    calc _ ≤ B * (K₀ / θ ^ 2) := mul_le_mul_of_nonneg_left hSθ hB
      _ ≤ K₀ / θ ^ 2 * (A + B) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e : (Kg + K₀) / θ ^ 2 * (A + B) = Kg / θ ^ 2 * (A + B) + K₀ / θ ^ 2 * (A + B) := by ring
  rw [e]
  linarith

/-! ### Assembly -/

lemma B_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {c : ℝ} (hc1 : 1 ≤ c)
    (hc : ∀ u, |deriv sT u| ≤ c ∧ |deriv (deriv sT) u| ≤ c) {a η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (ha : 0 ≤ a) :
    (∫ u, ‖deriv (k a η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k a η)) u‖) ^ θ
      ≤ 20 * c ^ 2 * M a η * η ^ (-θ) := by
  have hM : 0 < M a η := Real.exp_pos _
  have h1 := I1_le hη ha hc1 hc
  have h2 := I2_le hη ha hc1 hc hη1
  have hc2 : c ≤ c ^ 2 := by nlinarith
  have hI1 : (∫ u, ‖deriv (k a η) u‖) ≤ 20 * c ^ 2 * M a η := by
    have : 7 * c * M a η ≤ 20 * c ^ 2 * M a η := by
      have : 7 * c ≤ 20 * c ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hM.le
    linarith
  have hI2 : (∫ u, ‖deriv (deriv (k a η)) u‖) ≤ 20 * c ^ 2 * M a η / η := by
    rw [le_div_iff₀ hη]
    have e : (14 * c * M a η + 6 * c ^ 2 * M a η / η) * η
        = 14 * c * M a η * η + 6 * c ^ 2 * M a η := by field_simp
    have h3 : 14 * c * M a η * η ≤ 14 * c ^ 2 * M a η := by
      have : c * η ≤ c ^ 2 := by nlinarith
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right h2 hη.le
    rw [e] at h5
    linarith
  exact rpow_mix (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    hI1 hI2 hη hθ0.le hθ1

/-- Explicit form: under RH, `|ψ(x) − x| ≤ C √x (log x)²` for `x ≥ 16`. -/
lemma psi_sharp_explicit (hRH : RiemannHypothesis) :
    ∃ Cψ : ℝ, ∀ x : ℝ, 16 ≤ x →
      |Chebyshev.psi x - x| ≤ Cψ * (Real.sqrt x * Real.log x ^ 2) := by
  obtain ⟨c, hc1, hc⟩ := exists_ramp_bound
  obtain ⟨D, hD, herr⟩ := err_bound' hRH
  set K := 84 * D * c ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨4 + K, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  set s := x ^ ((1 : ℝ) / 2) with hs
  set η := x ^ (-(1 : ℝ) / 2) with hηd
  set ℓ := Real.log x with hℓ
  have hsqrt : Real.sqrt x = s := by rw [hs, Real.sqrt_eq_rpow]
  rw [hsqrt]
  have hss : s * s = x := by rw [hs, ← Real.rpow_add hx0]; norm_num
  have hsη : s * η = 1 := by rw [hs, hηd, ← Real.rpow_add hx0]; norm_num
  have hs1 : 1 ≤ s := Real.one_le_rpow hx1 (by norm_num)
  have hη0 : 0 < η := Real.rpow_pos_of_pos hx0 _
  have hη1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)
  have hℓ32 := three_halves_le_log hx
  rw [← hℓ] at hℓ32
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hℓpos : 0 < ℓ := by linarith
  set θ := 1 / ℓ with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hℓpos]; linarith
  have hDθ : D / θ ^ 2 = D * ℓ ^ 2 := by rw [hθ]; field_simp
  have hηθ : η ^ (-θ) ≤ 2 := by
    have e : η ^ (-θ) = Real.exp (1 / 2) := by
      rw [hηd, ← Real.rpow_mul hx0.le, Real.rpow_def_of_pos hx0, ← hℓ, hθ]
      congr 1; field_simp
    rw [e]; exact exp_half_le_two
  have hsexp : Real.exp (ℓ / 2) = s := by rw [hs, Real.rpow_def_of_pos hx0]; congr 1; ring
  have hxη : x * η = s := by rw [← hss]; linear_combination s * hsη
  have hE := exp_half_le_two
  have hℓ2 : 0 ≤ ℓ ^ 2 := by positivity
  -- upper bound
  have hup : Chebyshev.psi x - x ≤ 2 * s + ℓ + 1 + K * s * ℓ ^ 2 := by
    have h1 := psi_le_primeSum hη0 hx1
    rw [← hℓ] at h1
    have h2 := (abs_le.mp (herr θ hθ0 hθ1 ℓ η hη0 hℓ0)).2
    have h3 := main_upper hη0 hℓ0
    have hA := I0_le (a := ℓ) hη0 hℓ0
    have hB := B_le hθ0 hθ1 hc1 hc hη0 hη1 hℓ0
    have hM : M ℓ η ≤ 2 * s := by
      rw [M, show (ℓ + η) / 2 = ℓ / 2 + η / 2 by ring, Real.exp_add, hsexp]
      have : Real.exp (η / 2) ≤ 2 :=
        (Real.exp_le_exp.mpr (by linarith)).trans hE
      nlinarith [Real.exp_pos (η / 2)]
    have hM0 : 0 ≤ M ℓ η := (Real.exp_pos _).le
    have hB' : (∫ u, ‖deriv (k ℓ η) u‖) ^ (1 - θ) * (∫ u, ‖deriv (deriv (k ℓ η)) u‖) ^ θ
        ≤ 40 * c ^ 2 * M ℓ η := by
      have : 20 * c ^ 2 * M ℓ η * η ^ (-θ) ≤ 20 * c ^ 2 * M ℓ η * 2 :=
        mul_le_mul_of_nonneg_left hηθ (by positivity)
      linarith
    have hc2 : 1 ≤ c ^ 2 := by nlinarith
    have hAB : (∫ u, ‖k ℓ η u‖) + (∫ u, ‖deriv (k ℓ η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k ℓ η)) u‖) ^ θ ≤ 84 * c ^ 2 * s := by
      have h5 : 1 * M ℓ η ≤ c ^ 2 * M ℓ η := mul_le_mul_of_nonneg_right hc2 hM0
      have h4 : c ^ 2 * M ℓ η ≤ c ^ 2 * (2 * s) := mul_le_mul_of_nonneg_left hM (by positivity)
      have e1 : 40 * c ^ 2 * M ℓ η = 40 * (c ^ 2 * M ℓ η) := by ring
      have e2 : 84 * c ^ 2 * s = 42 * (c ^ 2 * (2 * s)) := by ring
      linarith
    have hDAB := mul_le_mul_of_nonneg_left hAB (by positivity : 0 ≤ D * ℓ ^ 2)
    rw [hDθ] at h2
    have hexp : Real.exp (ℓ + η) ≤ x + 2 * s := by
      rw [Real.exp_add, hℓ, Real.exp_log hx0]
      have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_pos hη0]; exact hη1)
      rw [abs_of_pos hη0] at this
      have h := mul_le_mul_of_nonneg_left (abs_le.mp this).2 hx0.le
      linarith
    have e : D * ℓ ^ 2 * (84 * c ^ 2 * s) = K * s * ℓ ^ 2 := by rw [hK]; ring
    linarith
  -- lower bound
  have hlo : x - Chebyshev.psi x ≤ s + 2 + ℓ + K * s * ℓ ^ 2 := by
    have ha0 : 0 ≤ ℓ - η := by linarith
    have h1 := primeSum_le_psi hη0 hx1
    have h2 := (abs_le.mp (herr θ hθ0 hθ1 (ℓ - η) η hη0 ha0)).1
    have h3 := main_lower hη0 (by linarith : 1 / 2 ≤ ℓ - η)
    have hA := I0_le (a := ℓ - η) hη0 ha0
    have hB := B_le hθ0 hθ1 hc1 hc hη0 hη1 ha0
    have hM : M (ℓ - η) η = s := by rw [M, sub_add_cancel, hsexp]
    rw [hM] at hA hB
    have hB' : (∫ u, ‖deriv (k (ℓ - η) η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k (ℓ - η) η)) u‖) ^ θ ≤ 40 * c ^ 2 * s := by
      have : 20 * c ^ 2 * s * η ^ (-θ) ≤ 20 * c ^ 2 * s * 2 :=
        mul_le_mul_of_nonneg_left hηθ (by positivity)
      linarith
    have hc2 : 1 ≤ c ^ 2 := by nlinarith
    have hAB : (∫ u, ‖k (ℓ - η) η u‖) + (∫ u, ‖deriv (k (ℓ - η) η) u‖) ^ (1 - θ)
        * (∫ u, ‖deriv (deriv (k (ℓ - η) η)) u‖) ^ θ ≤ 84 * c ^ 2 * s := by
      have h5 : 1 * s ≤ c ^ 2 * s := mul_le_mul_of_nonneg_right hc2 (by linarith)
      have e1 : 40 * c ^ 2 * s = 40 * (c ^ 2 * s) := by ring
      have e2 : 84 * c ^ 2 * s = 84 * (c ^ 2 * s) := by ring
      linarith
    have hDAB := mul_le_mul_of_nonneg_left hAB (by positivity : 0 ≤ D * ℓ ^ 2)
    rw [hDθ, sub_add_cancel] at h2
    have hexp : x - s ≤ Real.exp (ℓ - η) := by
      rw [Real.exp_sub, hℓ, Real.exp_log hx0, le_div_iff₀ (Real.exp_pos _)]
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-η)) (Real.exp_pos η).le
      have e : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
      rw [e] at h
      have hxs : x - s = x * (1 - η) := by rw [← hxη]; ring
      rw [hxs]
      have h' := mul_le_mul_of_nonneg_left h hx0.le
      linarith
    have e : D * ℓ ^ 2 * (84 * c ^ 2 * s) = K * s * ℓ ^ 2 := by rw [hK]; ring
    linarith
  -- combine
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hl2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ1
  have hsl : s ≤ s * ℓ ^ 2 := le_mul_of_one_le_right (by linarith) hl2
  have hll : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hℓ1 two_ne_zero
  have hl2s : ℓ ^ 2 ≤ s * ℓ ^ 2 := le_mul_of_one_le_left (by positivity) hs1
  have hl : ℓ ≤ s * ℓ ^ 2 := hll.trans hl2s
  have h1 : 1 ≤ s * ℓ ^ 2 := hl2.trans hl2s
  have e : (4 + K) * (s * ℓ ^ 2) = 4 * (s * ℓ ^ 2) + K * s * ℓ ^ 2 := by ring
  rw [abs_le, e]
  constructor <;> linarith

/-- **von Koch (1901): the Riemann hypothesis implies `ψ(x) = x + O(√x log² x)`.** -/
theorem psi_sub_isBigO_of_riemannHypothesis (hRH : RiemannHypothesis) :
    (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => Real.sqrt x * Real.log x ^ 2 := by
  obtain ⟨Cψ, hC⟩ := psi_sharp_explicit hRH
  refine Asymptotics.IsBigO.of_bound Cψ ?_
  filter_upwards [eventually_ge_atTop 16] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact hC x hx

end LeanClassics.VonKochSharp
