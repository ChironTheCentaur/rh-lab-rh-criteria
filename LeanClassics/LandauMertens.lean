/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LandauMertens.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Landau's Mertens bound under RH (Titchmarsh (14.26.1)): if the Riemann hypothesis holds, then

  M(x) = ∑_{n ≤ x} μ(n) = O(√x exp(A log x / log log x))  for some constant A.

This sharpens `MertensRH.mertens_bound_of_riemannHypothesis` (O(x^{1/2+ε})) by replacing x^ε with
exp(A log x / log log x). The theorem here also assumes `LowLineZeroFree` (no zero of ζ on the critical line with
|t| ≤ 2), an explicit hypothesis used only to bound 1/ζ on the compact box 1/2 ≤ σ ≤ 2, |t| ≤ 2. It is true
(the first zero has t ≈ 14.13), but it is not proved in this file. `xi_jensen3`'s `ZetaSmall` proves |t| ≤ 8/5 and
`speiser`'s `LowZeros` proves |t| ≤ 12, both in other packages on other toolchains.

Proof. The line is at σ₀ = 1/2 + 16/log log X instead of 1/2 + 2δ.
1. For |t| ≥ 2 and σ ≥ σ₀, `LogZetaInvRH.abs_log_norm_le_explicit` at x = √(log X) gives
   |1/ζ(σ + it)| ≤ exp(2 + K + 8K log X/log log X)·exp((2K/log log X) log(|t| + 3)).
   For |t| ≤ 2 and 1/2 ≤ σ ≤ 2, 1/ζ is bounded by compactness (RH and `LowLineZeroFree`).
2. MertensRH's smoothed Perron formula and contour shift, with interpolation exponent l = 2a,
   a = 2K/log log X, so that |M̃(s)| ≤ C ε^{−l} |s|^{−(1+l)} and the line integral is
   ≪ B ε^{−l} X^{σ₀} ∫ (1 + |t|)^{−(1+a)} dt = B ε^{−l} X^{σ₀} · 2/a.
3. With ε = X^{−1/2}: ε^{−l} = X^a = exp(2K log X/log log X), X^{σ₀} = √X exp(16 log X/log log X) and
   2/a ≤ log log X ≤ log X/log log X; unsmoothing costs c√X + 1.
-/
import LeanClassics.LogZetaInvRH
import LeanClassics.MertensRH
import LeanClassics.VonKochSharp

open Complex Set Filter Topology
open LeanClassics.RHLindelof LeanClassics.MertensRH
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.LandauMertens

local notation "𝓜" => mellin

/-- **No zero of ζ on the critical line with |t| ≤ 2.** True (the first zero has t ≈ 14.13); an explicit
hypothesis here, not proved in this file. -/
def LowLineZeroFree : Prop := ∀ t : ℝ, |t| ≤ 2 → riemannZeta (((1 / 2 : ℝ) : ℂ) + t * I) ≠ 0

lemma zeta₁_ne_zero_of {s : ℂ} (h : s = 1 ∨ riemannZeta s ≠ 0) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · rw [riemannZeta₁_one]; exact one_ne_zero
  · rw [show riemannZeta₁ s = Lindelof.F s from rfl, Lindelof.F_eq h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (h.resolve_left h1)

/-! ### 1. Bounds for G = 1/ζ on and right of σ₀ -/

/-- Under RH and `LowLineZeroFree`, `G` is bounded on the box `1/2 ≤ σ ≤ 2`, `|t| ≤ 2`. -/
lemma G_low (hRH : RiemannHypothesis) (hLow : LowLineZeroFree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 2 → |t| ≤ 2 → ‖G (σ + t * I)‖ ≤ C := by
  set S : Set ℂ := (Icc (1 / 2 : ℝ) 2) ×ℂ (Icc (-2 : ℝ) 2) with hS
  have hSc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn G S := by
    intro s hs
    have hre : s.re ∈ Icc (1 / 2 : ℝ) 2 := hs.1
    have him : s.im ∈ Icc (-2 : ℝ) 2 := hs.2
    have hne : s = 1 ∨ riemannZeta s ≠ 0 := by
      rcases eq_or_lt_of_le hre.1 with h | h
      · right
        have e : s = ((1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * I := by
          apply Complex.ext <;> simp <;> linarith
        rw [e]; exact hLow s.im (abs_le.mpr ⟨him.1, him.2⟩)
      · rcases eq_or_ne s 1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (zeta_ne_zero_of_RH hRH h h1)
    exact ((differentiableAt_id.sub_const 1).div differentiable_riemannZeta₁.differentiableAt
      (zeta₁_ne_zero_of hne)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn hcont
  refine ⟨max C 0, le_max_right _ _, fun σ t h1 h2 ht => ?_⟩
  have hmem : (σ : ℂ) + t * I ∈ S := by
    refine ⟨?_, ?_⟩ <;> rw [Set.mem_preimage]
    · have : ((σ : ℂ) + t * I).re = σ := by simp
      rw [this]; exact ⟨h1, h2⟩
    · have : ((σ : ℂ) + t * I).im = t := by simp
      rw [this]; exact abs_le.mp ht
  exact (hC _ hmem).trans (le_max_left _ _)

/-- Littlewood's bound at the scale `X` (`x = √(log X)` in `abs_log_norm_le_explicit`), for `T ≥ 2`. -/
lemma abs_log_norm_le_scale (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 124 ≤ K ∧ ∀ X : ℝ, Real.exp (Real.exp 16) ≤ X → ∀ T σ : ℝ, 2 ≤ T →
      1 / 2 + 16 / Real.log (Real.log X) ≤ σ →
      |Real.log ‖riemannZeta (σ + T * I)‖| ≤ 2 + K + 8 * K * (Real.log X / Real.log (Real.log X))
        + 2 * K / Real.log (Real.log X) * Real.log (T + 3) := by
  obtain ⟨M, hM0, hM⟩ := LeanClassics.SBound.exists_logDeriv_bound_two
  refine ⟨13 * M + 124, by linarith, fun X hX T σ hT hσ => ?_⟩
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  set L := Real.log X with hLdef
  have hL : Real.exp 16 ≤ L := by
    rw [hLdef, ← Real.log_exp (Real.exp 16)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (16 : ℝ)]
  set lam := Real.log L with hlam
  have hlam16 : 16 ≤ lam := by
    rw [hlam, ← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hlam0 : 0 < lam := by linarith
  set x := Real.sqrt L with hxdef
  have hx1 : 1 < x := by
    rw [hxdef, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.add_one_le_exp (16 : ℝ)])
  have hℓ : Real.log x = lam / 2 := by rw [hxdef, Real.log_sqrt (by linarith)]
  have hℓ8 : 8 ≤ Real.log x := by rw [hℓ]; linarith
  have hσ' : 1 / 2 + 8 / Real.log x ≤ σ := by
    rw [hℓ, show 8 / (lam / 2) = 16 / lam by field_simp; ring]; exact hσ
  have hE := LogZetaInvRH.abs_log_norm_le_explicit (T := T) hRH hM hx1 hℓ8 hT hσ'
  have hsq := LeanClassics.SBound.log_sq_le_sqrt hL1
  rw [← hlam, ← hxdef] at hsq
  have hxx : x * x = L := Real.mul_self_sqrt (by linarith)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hA : x * Real.log x ≤ 8 * (L / lam) := by
    rw [hℓ, show 8 * (L / lam) = 8 * L / lam by ring, le_div_iff₀ hlam0]
    nlinarith [mul_le_mul_of_nonneg_left hsq hx0]
  have hB : (Real.log (T + 3) + 5) / Real.log x = 2 / lam * Real.log (T + 3) + 10 / lam := by
    rw [hℓ]; field_simp; ring
  have h10 : 10 / lam ≤ 1 := by rw [div_le_one hlam0]; linarith
  have hc0 : 0 ≤ 13 * M + 124 := by positivity
  have e : LeanClassics.SBound.pt T σ = (σ : ℂ) + T * I := rfl
  rw [e, hB] at hE
  calc _ ≤ 2 + (13 * M + 124) * (x * Real.log x + (2 / lam * Real.log (T + 3) + 10 / lam)) := hE
    _ ≤ 2 + (13 * M + 124) * (8 * (L / lam) + (2 / lam * Real.log (T + 3) + 1)) := (by gcongr)
    _ = _ := by ring

/-- `‖ζ(σ + it)‖ = ‖ζ(σ + |t| i)‖` (`ζ(conj s) = conj ζ(s)`). -/
lemma norm_zeta_abs (σ t : ℝ) :
    ‖riemannZeta (σ + t * I)‖ = ‖riemannZeta (σ + |t| * I)‖ := by
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_neg h0]
    have e : ((σ : ℂ) + (t : ℂ) * I) = (starRingEnd ℂ) ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp
    rw [e, riemannZeta_conj, Complex.norm_conj]

/-- **The bound on `G` used on the line**: for `X ≥ X₀`, `σ ∈ [σ₀, 2]` and every `t`,
`‖G(σ + it)‖ ≤ B(X) (|t| + 3)^a` with `a = 2K/log log X` and
`B(X) = (C + 1) exp(2 + K + 8K log X / log log X)`. -/
lemma G_bound_scale (hRH : RiemannHypothesis) (hLow : LowLineZeroFree) :
    ∃ K C : ℝ, 124 ≤ K ∧ 0 ≤ C ∧ ∀ X : ℝ, Real.exp (Real.exp 16) ≤ X → ∀ σ t : ℝ,
      1 / 2 + 16 / Real.log (Real.log X) ≤ σ → σ ≤ 2 →
      ‖G (σ + t * I)‖ ≤ (C + 1) * Real.exp (2 + K + 8 * K * (Real.log X / Real.log (Real.log X))) *
        (|t| + 3) ^ (2 * K / Real.log (Real.log X)) := by
  obtain ⟨K, hK, hhigh⟩ := abs_log_norm_le_scale hRH
  obtain ⟨C, hC, hlow⟩ := G_low hRH hLow
  refine ⟨K, C, hK, hC, fun X hX σ t hσ hσ2 => ?_⟩
  have hL : Real.exp 16 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 16)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hlam16 : 16 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hlam0 : 0 < Real.log (Real.log X) := by linarith
  set a : ℝ := 2 * K / Real.log (Real.log X) with ha
  have ha0 : 0 ≤ a := by positivity
  set E : ℝ := Real.exp (2 + K + 8 * K * (Real.log X / Real.log (Real.log X))) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by
    have : 0 ≤ Real.log X / Real.log (Real.log X) := by
      have : 0 ≤ Real.log X := by linarith [Real.exp_pos 16]
      positivity
    positivity)
  have hP1 : 1 ≤ (|t| + 3) ^ a := Real.one_le_rpow (by linarith [abs_nonneg t]) ha0
  have hσ0 : 1 / 2 < σ := by
    have : 0 < 16 / Real.log (Real.log X) := by positivity
    linarith
  rcases le_or_gt |t| 2 with ht | ht
  · calc ‖G (σ + t * I)‖ ≤ C := hlow σ t hσ0.le hσ2 ht
      _ ≤ (C + 1) * E * (|t| + 3) ^ a := by
          have : C + 1 ≤ (C + 1) * E * (|t| + 3) ^ a := by
            calc C + 1 = (C + 1) * 1 * 1 := by ring
              _ ≤ (C + 1) * E * (|t| + 3) ^ a := (by gcongr)
          linarith
  · have hne : (σ : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; rw [this] at ht; simp at ht
      linarith
    have hζ : riemannZeta ((σ : ℂ) + t * I) ≠ 0 :=
      zeta_ne_zero_of_RH hRH (by simpa using hσ0) hne
    have hpos : 0 < ‖riemannZeta ((σ : ℂ) + t * I)‖ := norm_pos_iff.mpr hζ
    have hb := hhigh X hX |t| σ ht.le hσ
    rw [← norm_zeta_abs] at hb
    rw [G_eq hne, norm_inv, ← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
    have hpow : (|t| + 3) ^ a = Real.exp (a * Real.log (|t| + 3)) := by
      rw [Real.rpow_def_of_pos (by linarith [abs_nonneg t]), mul_comm]
    rw [hpow]
    calc Real.exp (-Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖)
        ≤ Real.exp (2 + K + 8 * K * (Real.log X / Real.log (Real.log X))
            + a * Real.log (|t| + 3)) :=
          Real.exp_le_exp.mpr (by linarith [neg_le_abs (Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖)])
      _ = 1 * E * Real.exp (a * Real.log (|t| + 3)) := by rw [hE, Real.exp_add]; ring
      _ ≤ (C + 1) * E * Real.exp (a * Real.log (|t| + 3)) := by gcongr; linarith

/-! ### 2. The integrand on the moving line -/

/-- `x^{1−l} y^l ≤ x + y` for `0 ≤ l ≤ 1`. -/
lemma rpow_mix_le {x y l : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    x ^ (1 - l) * y ^ l ≤ x + y := by
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - l) (w₂ := l) (by linarith) hl0 hx hy
    (by ring)
  nlinarith [mul_le_mul_of_nonneg_right (show 1 - l ≤ 1 by linarith) hx,
    mul_le_mul_of_nonneg_right hl1 hy]

/-- Under RH and `LowLineZeroFree`: for `X ≥ X₀`, `0 < ε < 1` and `σ ∈ [σ₀, 2]`,
`‖φ(σ + it)‖ ≤ Kφ B(X) ε^{−2a} X^σ (1 + |t|)^{−(1+a)}`. -/
lemma φ_bound_scale (hRH : RiemannHypothesis) (hLow : LowLineZeroFree) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (suppν : ν.support ⊆ Icc (1 / 2) 2) :
    ∃ K C Kφ : ℝ, 124 ≤ K ∧ 0 ≤ C ∧ 0 ≤ Kφ ∧ ∀ X : ℝ, Real.exp (Real.exp 16) ≤ X →
      4 * K ≤ Real.log (Real.log X) → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ σ t : ℝ,
      1 / 2 + 16 / Real.log (Real.log X) ≤ σ → σ ≤ 2 →
      ‖MertensRH.φ ν ε X (σ + t * I)‖ ≤ Kφ * ((C + 1) *
          Real.exp (2 + K + 8 * K * (Real.log X / Real.log (Real.log X)))) *
        ε ^ (-(2 * (2 * K / Real.log (Real.log X)))) * X ^ σ *
        (1 + |t|) ^ (-(1 + 2 * K / Real.log (Real.log X))) := by
  obtain ⟨K, C, hK, hC, hG⟩ := G_bound_scale hRH hLow
  obtain ⟨C₀, C₂, hC₀, hC₂, hM⟩ := mellin_smooth_bounds diffν suppν
  set C₀' : ℝ := C₀ + 1 with hC₀'
  have hC₀'0 : 0 < C₀' := by linarith
  refine ⟨K, C, 48 * (C₀' + C₂), hK, hC, by positivity, fun X hX hX4 ε hε hε1 σ t hσ0 hσ1 => ?_⟩
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hL : Real.exp 16 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 16)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hlam16 : 16 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hlam0 : 0 < Real.log (Real.log X) := by linarith
  set lam := Real.log (Real.log X) with hlam
  set a : ℝ := 2 * K / lam with ha
  have ha0 : 0 ≤ a := by positivity
  have ha12 : a ≤ 1 / 2 := by
    rw [ha, div_le_iff₀ hlam0]; linarith
  set l : ℝ := 2 * a with hl
  set B : ℝ := (C + 1) * Real.exp (2 + K + 8 * K * (Real.log X / lam)) with hB
  have hB0 : 0 ≤ B := by positivity
  set s : ℂ := σ + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  set u : ℝ := 1 + |t| with hu
  have hu1 : 1 ≤ u := by linarith [abs_nonneg t]
  have hσhalf : 1 / 2 < σ := by
    have : 0 < 16 / lam := by positivity
    linarith
  have hsn : u / 4 ≤ ‖s‖ := by
    have h1 : |t| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
    have h2 : σ ≤ ‖s‖ := by
      rw [← hsre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm s)
    rw [hu]; linarith
  have hsn0 : 0 < ‖s‖ := by linarith
  obtain ⟨hM1, hM2⟩ := hM (1 / 2) (by norm_num) ε hε hε1 s
    (by rw [hsre]; exact hσhalf.le) (by rw [hsre]; exact hσ1)
  have hM1' : ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C₀' * ‖s‖⁻¹ :=
    hM1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hMg := min_le_geom (norm_nonneg _) (by positivity : 0 ≤ l) (by linarith : l ≤ 1) hM1' hM2
  rw [interp_alg hC₀'0 hC₂ hε hsn0] at hMg
  have hmix : C₀' ^ (1 - l) * C₂ ^ l ≤ C₀' + C₂ :=
    rpow_mix_le hC₀'0.le hC₂.le (by positivity) (by linarith)
  have h4 : (4 : ℝ) ^ (1 + l) ≤ 16 := by
    calc (4 : ℝ) ^ (1 + l) ≤ 4 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 16 := by norm_num
  have hspow : ‖s‖ ^ (-(1 + l)) ≤ 16 * u ^ (-(1 + l)) := by
    calc ‖s‖ ^ (-(1 + l)) ≤ (u / 4) ^ (-(1 + l)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsn (by linarith)
      _ = 4 ^ (1 + l) * u ^ (-(1 + l)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            div_eq_mul_inv, inv_inv, mul_comm]
      _ ≤ 16 * u ^ (-(1 + l)) := (by gcongr)
  have hM' : ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤
      (C₀' + C₂) * ε ^ (-l) * (16 * u ^ (-(1 + l))) := by
    refine hMg.trans ?_
    gcongr
  have hX' : ‖(X : ℂ) ^ s‖ = X ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hXpos, hsre]
  have hGs : ‖G s‖ ≤ B * (|t| + 3) ^ a := hG X hX σ t hσ0 hσ1
  have h3a : (3 : ℝ) ^ a ≤ 3 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 3) (by norm_num) (show a ≤ 1 by linarith)
    rwa [Real.rpow_one] at this
  have h3 : (|t| + 3) ^ a ≤ 3 * u ^ a := by
    have e1 : (|t| + 3) ^ a ≤ (3 * u) ^ a :=
      Real.rpow_le_rpow (by positivity) (by rw [hu]; linarith [abs_nonneg t]) ha0
    rw [Real.mul_rpow (by norm_num) (by positivity)] at e1
    exact e1.trans (mul_le_mul_of_nonneg_right h3a (by positivity))
  have hupow : u ^ a * u ^ (-(1 + l)) = u ^ (-(1 + a)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    rw [hl]
    ring
  show ‖G s * 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s * (X : ℂ) ^ s‖ ≤ _
  rw [norm_mul, norm_mul, hX']
  calc ‖G s‖ * ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ * X ^ σ
      ≤ (B * (3 * u ^ a)) * ((C₀' + C₂) * ε ^ (-l) * (16 * u ^ (-(1 + l)))) * X ^ σ := by
        gcongr
        exact hGs.trans (mul_le_mul_of_nonneg_left h3 hB0)
    _ = 48 * (C₀' + C₂) * B * ε ^ (-l) * X ^ σ * (u ^ a * u ^ (-(1 + l))) := by ring
    _ = _ := by rw [hupow]

/-! ### 3. The smoothed sum -/

/-- Under RH and `LowLineZeroFree`: for `X ≥ X₀` and `0 < ε < 1`,
`|∑ μ(n) Smooth1(n/X)| ≤ K' B(X) ε^{−2a} X^{σ₀} · (2/a)`. -/
theorem smoothed_bound_scale (hRH : RiemannHypothesis) (hLow : LowLineZeroFree) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) :
    ∃ K C Kφ : ℝ, 124 ≤ K ∧ 0 ≤ C ∧ 0 ≤ Kφ ∧ ∀ X : ℝ, Real.exp (Real.exp 16) ≤ X →
      4 * K ≤ Real.log (Real.log X) → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ‖∑' n : ℕ, (μ n : ℂ) * (Smooth1 ν ε (n / X) : ℂ)‖ ≤
        Kφ * ((C + 1) * Real.exp (2 + K + 8 * K * (Real.log X / Real.log (Real.log X)))) *
          ε ^ (-(2 * (2 * K / Real.log (Real.log X)))) *
          X ^ (1 / 2 + 16 / Real.log (Real.log X)) *
          (2 / (2 * K / Real.log (Real.log X))) / (2 * Real.pi) := by
  obtain ⟨K, C, Kφ, hK, hC, hKφ, hb⟩ := φ_bound_scale hRH hLow diffν suppν
  refine ⟨K, C, Kφ, hK, hC, hKφ, fun X hX hX4 ε hε hε1 => ?_⟩
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (Real.exp_pos 16).le) hX
  have hX0 : 0 < X := by linarith
  have hL : Real.exp 16 ≤ Real.log X := by
    rw [← Real.log_exp (Real.exp 16)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hlam16 : 16 ≤ Real.log (Real.log X) := by
    rw [← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hlam0 : 0 < Real.log (Real.log X) := by linarith
  set lam := Real.log (Real.log X) with hlam
  set a : ℝ := 2 * K / lam with ha
  have ha0 : 0 < a := by rw [ha]; have : (0 : ℝ) < K := by linarith
                         positivity
  set A : ℝ := Kφ * ((C + 1) * Real.exp (2 + K + 8 * K * (Real.log X / lam))) *
    ε ^ (-(2 * a)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hint : MeasureTheory.Integrable (fun t : ℝ => (1 + |t|) ^ (-(1 + a))) := by
    have : MeasureTheory.Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(1 + a))) MeasureTheory.volume :=
      integrable_one_add_norm (by simp; linarith)
    simpa [Real.norm_eq_abs] using this
  have hIa : ∫ t : ℝ, (1 + |t|) ^ (-(1 + a)) = 2 / a := by
    have := LeanClassics.VonKochSharp.integral_one_add_abs_rpow ha0
    simpa [Real.norm_eq_abs] using this
  set σ₀ : ℝ := 1 / 2 + 16 / lam with hσ₀
  have hσ₀2 : σ₀ ≤ 2 := by
    rw [hσ₀]; have : 16 / lam ≤ 1 := by rw [div_le_one hlam0]; linarith
    linarith
  have hσ₀half : 1 / 2 < σ₀ := by rw [hσ₀]; have : 0 < 16 / lam := by positivity
                                  linarith
  have hb' : ∀ σ t : ℝ, σ₀ ≤ σ → σ ≤ 2 →
      ‖MertensRH.φ ν ε X (σ + t * I)‖ ≤ A * X ^ σ * (1 + |t|) ^ (-(1 + a)) := by
    intro σ t h0 h1
    have := hb X hX hX4 ε hε hε1 σ t h0 h1
    simpa [hA, mul_assoc] using this
  have hcont : ∀ σ : ℝ, 1 / 2 < σ → Continuous (fun t : ℝ => MertensRH.φ ν ε X (σ + t * I)) := by
    intro σ hσ
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hc : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    exact ContinuousAt.comp (g := MertensRH.φ ν ε X) (f := fun t : ℝ => (σ : ℂ) + t * I)
      (φ_differentiableAt hRH diffν νpos suppν mass_one hε hε1 hX0 (by simpa using hσ)).continuousAt
      hc
  have hlineint : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 2 →
      MeasureTheory.Integrable (fun t : ℝ => MertensRH.φ ν ε X (σ + t * I)) := by
    intro σ h0 h1
    refine (hint.const_mul (A * X ^ σ)).mono'
      (hcont σ (by linarith)).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun t => ?_)
    exact hb' σ t h0 h1
  have hshift := vertical_shift (f := MertensRH.φ ν ε X) (a := σ₀) (b := 2) hσ₀2
    (fun s h0 h1 => φ_differentiableAt hRH diffν νpos suppν mass_one hε hε1 hX0 (by linarith))
    (hlineint σ₀ le_rfl hσ₀2) (hlineint 2 hσ₀2 le_rfl) (by
      intro η' hη'
      set A' : ℝ := A * X ^ (2 : ℝ) with hA'
      have hA'0 : 0 ≤ A' := by positivity
      refine ⟨A' / η', fun T hT σ hσ => ?_⟩
      have h1 := hb' σ T hσ.1 hσ.2
      have hXσ : X ^ σ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hσ.2
      have hu : (1 + |T|) ^ (-(1 + a)) ≤ (1 + |T|)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg T]) (by linarith)
      have hTpos : 0 < 1 + |T| := by linarith [abs_nonneg T]
      calc ‖MertensRH.φ ν ε X (σ + T * I)‖ ≤ A * X ^ σ * (1 + |T|) ^ (-(1 + a)) := h1
        _ ≤ A' * (1 + |T|)⁻¹ := by
            rw [hA']
            exact mul_le_mul (mul_le_mul_of_nonneg_left hXσ hA0) hu (by positivity)
              (by positivity)
        _ ≤ η' := by
            rw [← div_eq_mul_inv, div_le_iff₀ hTpos]
            have : A' ≤ η' * |T| := by rwa [div_le_iff₀ hη', mul_comm] at hT
            nlinarith)
  have hper := smoothed_moebius_dirichlet diffν νpos suppν mass_one hX0 hε hε1
    (σ := 2) (by norm_num) le_rfl
  have hint2 : (∫ t : ℝ, (riemannZeta ((2 : ℝ) + t * I))⁻¹ *
      𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) ((2 : ℝ) + t * I) * (X : ℂ) ^ ((2 : ℝ) + t * I)) =
      ∫ t : ℝ, MertensRH.φ ν ε X ((2 : ℝ) + t * I) := by
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun t => ?_)
    have hne : ((2 : ℝ) : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    simp only [MertensRH.φ, G_eq hne]
  rw [← hper, hint2, ← hshift]
  set Zi := ∫ t : ℝ, MertensRH.φ ν ε X (σ₀ + t * I) with hZi
  have hZ : ‖Zi‖ ≤ A * X ^ σ₀ * (2 / a) := by
    rw [← hIa, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.norm_integral_le_of_norm_le (hint.const_mul _)
      (MeasureTheory.ae_of_all _ fun t => hb' σ₀ t le_rfl hσ₀2)
  have e : 1 / (2 * Real.pi * I) * (I * Zi) = Zi / (2 * Real.pi) := by
    field_simp [Complex.I_ne_zero]
  have hpi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [e, norm_div, hpi]
  have : A * X ^ σ₀ * (2 / a) = Kφ * ((C + 1) * Real.exp (2 + K + 8 * K * (Real.log X / lam))) *
      ε ^ (-(2 * a)) * X ^ σ₀ * (2 / a) := by rw [hA]
  rw [← this]
  exact div_le_div_of_nonneg_right hZ (by positivity)

/-! ### 4. Landau's bound -/

/-- `λ² ≤ L` once `L ≥ e^16`, `λ = log L`. -/
lemma loglog_sq_le {L : ℝ} (hL : Real.exp 16 ≤ L) : Real.log L ^ 2 ≤ L := by
  have hL1 : 1 ≤ L := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have h := LeanClassics.SBound.log_sq_le_sqrt hL1
  have h256 : (256 : ℝ) ≤ L := by
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    have e : Real.exp 16 = Real.exp 4 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h625 : (5 : ℝ) ^ 4 ≤ Real.exp 4 ^ 4 := pow_le_pow_left₀ (by norm_num) h4 4
    norm_num at h625
    linarith
  have hs : 16 ≤ Real.sqrt L := by
    rw [show (16 : ℝ) = Real.sqrt 256 by
      rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt h256
  have hxx : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  nlinarith [Real.sqrt_nonneg L]

/-- **Landau's Mertens bound (Titchmarsh (14.26.1)).** Under RH and `LowLineZeroFree`,
`M(n) = ∑_{k ≤ n} μ(k) = O(√n exp(A log n / log log n))` for some `A`. -/
theorem mertens_landau_of_riemannHypothesis (hRH : RiemannHypothesis) (hLow : LowLineZeroFree) :
    ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) := by
  have ⟨ν, ContDiffν, ν_nonneg', ν_supp, ν_massOne'⟩ := SmoothExistence
  have diffν : ContDiff ℝ 1 ν := ContDiffν.of_le (by simp)
  have νpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have mass_one : ∫ x in Ioi 0, ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  obtain ⟨K, C, Kφ, hK, hC, hKφ, hsm⟩ := smoothed_bound_scale hRH hLow diffν νpos ν_supp mass_one
  obtain ⟨c, hc, hun⟩ := unsmooth νpos ν_supp mass_one
  set A : ℝ := 17 + 10 * K with hAdef
  set D : ℝ := Kφ * ((C + 1) * Real.exp (2 + K)) / (2 * Real.pi) with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨A, Asymptotics.IsBigO.of_bound (D + c + 1) ?_⟩
  -- the threshold: X ≥ e^{e^16} and log log X ≥ 4K
  set X₀ : ℝ := Real.exp (Real.exp (max 16 (4 * K))) with hX₀
  filter_upwards [eventually_ge_atTop ⌈X₀⌉₊] with n hn
  have hnX : X₀ ≤ n := (Nat.le_ceil X₀).trans (by exact_mod_cast hn)
  have hXe : Real.exp (Real.exp 16) ≤ (n : ℝ) :=
    le_trans (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (le_max_left _ _))) hnX
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hXe
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_exp (Real.exp_pos 16).le) hXe
  have hL : Real.exp 16 ≤ Real.log n := by
    rw [← Real.log_exp (Real.exp 16)]
    exact Real.log_le_log (Real.exp_pos _) hXe
  have hLpos : 0 < Real.log n := lt_of_lt_of_le (Real.exp_pos _) hL
  have hlam16 : 16 ≤ Real.log (Real.log n) := by
    rw [← Real.log_exp 16]
    exact Real.log_le_log (Real.exp_pos _) hL
  have hlam4 : 4 * K ≤ Real.log (Real.log n) := by
    have h1 : Real.exp (max 16 (4 * K)) ≤ Real.log n := by
      rw [← Real.log_exp (Real.exp (max 16 (4 * K)))]
      exact Real.log_le_log (Real.exp_pos _) hnX
    have h2 : max 16 (4 * K) ≤ Real.log (Real.log n) := by
      rw [← Real.log_exp (max 16 (4 * K))]
      exact Real.log_le_log (Real.exp_pos _) h1
    exact le_trans (le_max_right _ _) h2
  set L := Real.log n with hLdef
  set lam := Real.log L with hlam
  have hlam0 : 0 < lam := by linarith
  set q : ℝ := L / lam with hq
  have hq0 : 0 ≤ q := by positivity
  have hlamq : lam ≤ q := by
    rw [hq, le_div_iff₀ hlam0]; nlinarith [loglog_sq_le hL]
  set a : ℝ := 2 * K / lam with ha
  have hK0 : 0 < K := by linarith
  have ha0 : 0 < a := by positivity
  -- ε = n^{−1/2}
  set ε' : ℝ := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hε'
  have hε'0 : 0 < ε' := Real.rpow_pos_of_pos hn0 _
  have hn2 : (1 : ℝ) < n := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (Real.exp 16); linarith [Real.exp_pos 16]) hXe
  have hε'1 : ε' < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn2 (by norm_num)
  have h1 := hsm n hXe hlam4 ε' hε'0 hε'1
  have h2 := hun ε' hε'0 hε'1 n (by exact_mod_cast hn1)
  -- the pieces
  have hεpow : ε' ^ (-(2 * a)) = Real.exp (2 * K * q) := by
    rw [hε', ← Real.rpow_mul hn0.le, Real.rpow_def_of_pos hn0]
    congr 1; rw [ha, hq, hLdef]; field_simp
  have hXσ : (n : ℝ) ^ (1 / 2 + 16 / lam) = Real.sqrt n * Real.exp (16 * q) := by
    rw [Real.rpow_add hn0, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0 (16 / lam)]
    congr 2; rw [hq]; ring
  have h2a : 2 / a ≤ Real.exp q := by
    have : 2 / a = lam / K := by rw [ha]; field_simp
    rw [this]
    calc lam / K ≤ lam := by
          rw [div_le_iff₀ hK0]; nlinarith
      _ ≤ q := hlamq
      _ ≤ Real.exp q := by linarith [Real.add_one_le_exp q]
  have hsqrt0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  set P : ℝ := Real.sqrt n * Real.exp (A * q) with hP
  have hP0 : 0 ≤ P := by positivity
  have hEq1 : 1 ≤ Real.exp (A * q) := Real.one_le_exp (by positivity)
  have hsqrt1 : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have hsm' : ‖∑' m : ℕ, (μ m : ℂ) * (Smooth1 ν ε' (m / n) : ℂ)‖ ≤ D * P := by
    refine h1.trans ?_
    rw [hεpow, hXσ, ← hq]
    have hexp : Real.exp (2 + K + 8 * K * q) * Real.exp (2 * K * q) *
        (Real.sqrt n * Real.exp (16 * q)) * Real.exp q
        = Real.exp (2 + K) * (Real.sqrt n * Real.exp ((17 + 10 * K) * q)) := by
      rw [show (17 + 10 * K) * q = 8 * K * q + 2 * K * q + 16 * q + q by ring,
        show 2 + K + 8 * K * q = (2 + K) + 8 * K * q by ring]
      simp only [Real.exp_add]; ring
    calc Kφ * ((C + 1) * Real.exp (2 + K + 8 * K * q)) * Real.exp (2 * K * q) *
          (Real.sqrt n * Real.exp (16 * q)) * (2 / a) / (2 * Real.pi)
        ≤ Kφ * ((C + 1) * Real.exp (2 + K + 8 * K * q)) * Real.exp (2 * K * q) *
          (Real.sqrt n * Real.exp (16 * q)) * Real.exp q / (2 * Real.pi) := (by gcongr)
      _ = Kφ * (C + 1) / (2 * Real.pi) * (Real.exp (2 + K + 8 * K * q) * Real.exp (2 * K * q) *
          (Real.sqrt n * Real.exp (16 * q)) * Real.exp q) := by ring
      _ = D * P := by rw [hexp, hD, hP, hAdef]; ring
  have hmid : c * ε' * n + 1 ≤ (c + 1) * P := by
    have : ε' * n = Real.sqrt n := by
      rw [hε', Real.sqrt_eq_rpow]
      nth_rewrite 2 [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hn0]; norm_num
    have hsP : Real.sqrt n ≤ P := by
      rw [hP]; exact le_mul_of_one_le_right hsqrt0 hEq1
    have h1P : 1 ≤ P := hsqrt1.trans hsP
    calc c * ε' * n + 1 = c * Real.sqrt n + 1 := by rw [mul_assoc, this]
      _ ≤ c * P + P := (by gcongr)
      _ = (c + 1) * P := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg hP0]
  set S := ∑' m : ℕ, (μ m : ℂ) * (Smooth1 ν ε' (m / n) : ℂ)
  calc ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖
      = ‖S - (S - ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ))‖ := by ring_nf
    _ ≤ ‖S‖ + ‖S - ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ := norm_sub_le _ _
    _ ≤ D * P + (c * ε' * n + 1) := add_le_add hsm' h2
    _ ≤ D * P + (c + 1) * P := by linarith
    _ = (D + c + 1) * P := by ring

end LeanClassics.LandauMertens
