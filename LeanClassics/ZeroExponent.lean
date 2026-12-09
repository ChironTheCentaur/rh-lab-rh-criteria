/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/ZeroExponent.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Hadamard (1893): the nontrivial zeros of ζ have exponent of convergence 1. Over the zeros
ρ = β + iγ with γ > 0, counted with multiplicity m_ρ,

  ∑ m_ρ / γ^a converges  ↔  a > 1.

(⇐) uses the local count N(t, t+1] = O(log t) (zeta23's `zeta_local_zero_count`) and
∑ log(k+3)/k^a < ∞. (⇒) compares with ∑ m_ρ/γ, which diverges (`not_summable_mult_div_im`):
only finitely many zeros have γ < 1, and γ^a ≤ γ for γ ≥ 1, a ≤ 1.
-/
import LeanClassics.ZeroSums

open Filter Asymptotics
open Zeta23 Zeta23.RvM

noncomputable section

namespace LeanClassics.RvM

/-- The weight m_ρ / γ^a. -/
def wa (a : ℝ) (ρ : ℂ) : ℝ := (zeroMult ρ : ℝ) / ρ.im ^ a

lemma W_wa_window {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) {A₀ : ℝ}
    (hA : ∀ t : ℝ, (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3)) :
    W (wa a) n (n + 1) ≤ A₀ * Real.log ((n : ℝ) + 3) / (n : ℝ) ^ a := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hle : W (wa a) n (n + 1) ≤ (Ncount n (n + 1) : ℝ) / (n : ℝ) ^ a := by
    rw [Ncount_eq_sum, Finset.sum_div, W]
    apply Finset.sum_le_sum
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    unfold wa
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
    have : (n : ℝ) < ρ.im := hρ.2.1
    exact Real.rpow_le_rpow (by positivity) this.le ha
  refine hle.trans ?_
  have := hA n
  rw [abs_of_nonneg (by positivity)] at this
  exact div_le_div_of_nonneg_right this (by positivity)

lemma summable_log_div_rpow {a : ℝ} (ha : 1 < a) (A₀ : ℝ) (hA₀ : 0 ≤ A₀) :
    Summable (fun k : ℕ => A₀ * Real.log ((k : ℝ) + 3) / (k : ℝ) ^ a) := by
  set δ : ℝ := (a - 1) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hg0 : ∀ k : ℕ, 0 ≤ A₀ * Real.log ((k : ℝ) + 3) / (k : ℝ) ^ a := fun k => by
    have : 0 ≤ Real.log ((k : ℝ) + 3) :=
      Real.log_nonneg (by linarith [k.cast_nonneg (α := ℝ)])
    positivity
  have hsum : Summable (fun k : ℕ => (A₀ * (4 ^ δ / δ)) * ((k : ℝ) ^ (a - δ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by rw [hδ]; linarith)).mul_left _
  refine Summable.of_nonneg_of_le hg0 (fun k => ?_) hsum
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have ha0 : a ≠ 0 := by linarith
    have had : a - δ ≠ 0 := by rw [hδ]; intro h; linarith
    simp [Real.zero_rpow ha0, Real.zero_rpow had]
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog : Real.log ((k : ℝ) + 3) ≤ ((k : ℝ) + 3) ^ δ / δ :=
    Real.log_le_rpow_div (by positivity) hδ0
  have hpow : ((k : ℝ) + 3) ^ δ ≤ 4 ^ δ * (k : ℝ) ^ δ := by
    rw [← Real.mul_rpow (by norm_num) hkpos.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hδ0.le
  have hsplit : (k : ℝ) ^ a = (k : ℝ) ^ δ * (k : ℝ) ^ (a - δ) := by
    rw [← Real.rpow_add hkpos]; ring_nf
  have hkδ : 0 < (k : ℝ) ^ δ := Real.rpow_pos_of_pos hkpos _
  have hkaδ : 0 < (k : ℝ) ^ (a - δ) := Real.rpow_pos_of_pos hkpos _
  rw [hsplit, div_le_iff₀ (by positivity)]
  calc A₀ * Real.log ((k : ℝ) + 3)
      ≤ A₀ * (4 ^ δ * (k : ℝ) ^ δ / δ) := by
        gcongr; exact hlog.trans (div_le_div_of_nonneg_right hpow hδ0.le)
    _ = A₀ * (4 ^ δ / δ) * ((k : ℝ) ^ (a - δ))⁻¹ * ((k : ℝ) ^ δ * (k : ℝ) ^ (a - δ)) := by
        field_simp

/-- **∑ m_ρ / γ^a converges for every a > 1.** -/
theorem summable_mult_div_im_rpow {a : ℝ} (ha : 1 < a) :
    Summable (fun ρ : UpperZero =>
      ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ a) := by
  obtain ⟨A₀, hA₀1, hA⟩ := zeta_local_zero_count
  have hA0 : 0 ≤ A₀ := by linarith
  set g : ℕ → ℝ := fun k => A₀ * Real.log ((k : ℝ) + 3) / (k : ℝ) ^ a with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [hg]
    have : 0 ≤ Real.log ((k : ℝ) + 3) :=
      Real.log_nonneg (by linarith [k.cast_nonneg (α := ℝ)])
    positivity
  have hgs : Summable g := summable_log_div_rpow ha A₀ hA0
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
  have hwnn : ∀ ρ : UpperZero, 0 ≤ wa a ρ.1 := fun ρ => by
    unfold wa; have := ρ.2.2.2.2; positivity
  refine summable_of_sum_le (c := B) (fun ρ => hwnn ρ) (fun u => ?_)
  set n : ℕ := ⌈∑ x ∈ u, x.1.im⌉₊ with hn
  have hsub : u.map (Function.Embedding.subtype _) ⊆ (zerosIn_finite 0 ((n : ℝ) + 1)).toFinset := by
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

/-- **Hadamard: the zeros have exponent of convergence 1.** ∑ m_ρ / γ^a over the zeros with γ > 0
converges if and only if a > 1. -/
theorem summable_mult_div_im_rpow_iff (a : ℝ) :
    Summable (fun ρ : UpperZero =>
      ((analyticOrderAt riemannZeta ρ.1).toNat : ℝ) / ρ.1.im ^ a) ↔ 1 < a := by
  refine ⟨fun hs => ?_, summable_mult_div_im_rpow⟩
  by_contra hle
  push Not at hle
  apply not_summable_mult_div_im
  have hfin : {ρ : UpperZero | ρ.1.im < 1}.Finite := by
    have := (zerosIn_finite 0 1).preimage (f := fun ρ : UpperZero => ρ.1)
      (Subtype.val_injective.injOn)
    refine this.subset (fun ρ hρ => ?_)
    exact mem_zerosIn_of_upper ρ (le_of_lt hρ)
  refine hs.of_norm_bounded_eventually ?_
  rw [Filter.eventually_cofinite]
  refine hfin.subset (fun ρ hρ => ?_)
  simp only [Set.mem_ofPred_eq] at hρ ⊢
  by_contra h1
  push Not at h1
  apply hρ
  have hγ : 0 < ρ.1.im := ρ.2.2.2.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hγ _)
  calc ρ.1.im ^ a ≤ ρ.1.im ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 hle
    _ = ρ.1.im := Real.rpow_one _

end LeanClassics.RvM
