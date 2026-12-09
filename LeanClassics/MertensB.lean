/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/MertensB.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Littlewood's Mertens bound on every line: if ζ has no zero with Re s > b, where 1/2 ≤ b < 1, then
M(x) = ∑_{n ≤ x} μ(n) = O(x^{b+ε}) for every ε > 0. With `Abscissa.zeroFreeRight_of_mertens_bound` this gives,
for EVERY real b (`zeroFreeRight_iff_mertens_bound`),

  ζ has no zero with Re s > b  ⇔  M(x) = O(x^{b+ε}) for every ε > 0,

i.e. Θ = sup Re ρ is the growth exponent of the Mertens function. At b = 1/2 this is Littlewood's criterion
(`riemannHypothesis_iff_mertens_bound_of_master`).

Proof: `MertensRH` (b = 1/2) with 1/2 replaced by b. RH enters that proof only as "ζ ≠ 0 on Re s > 1/2"
(Borel–Carathéodory/three-circles on discs about 2 + it reaching Re s = 1/2 + δ/4, then Perron with the line at
1/2 + 2δ). Here the discs have radius 2 − b − δ/4 and reach Re s = b + δ/4, the line sits at b + 2δ, and the
smoothing width is X^{−(1−b)}.
-/
import LeanClassics.Abscissa
import LeanClassics.MertensRH

open Complex Real Set Filter Topology
open LeanClassics.RHLindelof LeanClassics.MertensRH LeanClassics.SBMGen
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.MertensB

local notation "𝓜" => mellin

variable {b : ℝ}

/-- The three-circles exponent for the radii 1/2 < 2 − b − 2δ < 2 − b − δ. -/
def thetaB (b δ : ℝ) : ℝ :=
  (Real.log (2 - b - 2 * δ) - Real.log (1 / 2)) / (Real.log (2 - b - δ) - Real.log (1 / 2))

lemma thetaB_nonneg (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ : δ ≤ (1 - b) / 4) :
    0 ≤ thetaB b δ := by
  unfold thetaB
  apply div_nonneg
  · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
      (show (1 : ℝ) / 2 ≤ 2 - b - 2 * δ by linarith)]
  · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
      (show (1 : ℝ) / 2 ≤ 2 - b - δ by linarith)]

lemma thetaB_lt_one (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4) :
    thetaB b δ < 1 := by
  unfold thetaB
  have h1 : Real.log (1 / 2) < Real.log (2 - b - δ) := Real.log_lt_log (by norm_num) (by linarith)
  have h2 : Real.log (2 - b - 2 * δ) < Real.log (2 - b - δ) :=
    Real.log_lt_log (by linarith) (by linarith)
  rw [div_lt_one (by linarith)]; linarith

/-- Given no zeros right of b, for t ≥ 6 and 0 ≤ r ≤ 2 − b − 2δ:
|ζ(2 − r + it)|⁻¹ ≤ 3 exp(4M₁ + (4M₁)^{1−θ}(6 log(6Kt)/δ)^θ). -/
lemma inv_bound_at_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4)
    {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| → ‖riemannZeta s‖ ≤ K * |s.im|)
    {t : ℝ} (ht : 6 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (2 - b) - 2 * δ) :
    ‖riemannZeta (((2 - r : ℝ) : ℂ) + t * I)‖⁻¹ ≤
      3 * Real.exp (4 * Real.log (3 * (Z (5 / 4) + 1)) +
        (4 * Real.log (3 * (Z (5 / 4) + 1))) ^ (1 - thetaB b δ) *
        (6 * Real.log (6 * K * t) / δ) ^ (thetaB b δ)) := by
  set c : ℂ := 2 + t * I with hc
  set B : ℂ → ℂ := fun z => riemannZeta (c + z) with hB
  set R : ℝ := (2 - b) - δ / 4 with hR
  have hre : ∀ z : ℂ, (c + z).re = 2 + z.re := fun z => by simp [hc]
  have him : ∀ z : ℂ, (c + z).im = t + z.im := fun z => by simp [hc]
  have hzre : ∀ z : ℂ, -‖z‖ ≤ z.re := fun z => by
    linarith [neg_abs_le z.re, Complex.abs_re_le_norm z]
  have hzim : ∀ z : ℂ, |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm
  have hne1 : ∀ z : ℂ, ‖z‖ ≤ (2 - b) → c + z ≠ 1 := by
    intro z hz h
    have h' := congrArg Complex.im h
    rw [him] at h'
    simp only [Complex.one_im] at h'
    have := (abs_le.mp ((hzim z).trans hz)).1
    linarith
  have hBan : AnalyticOnNhd ℂ B (Metric.closedBall 0 R) := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    have hU : {w : ℂ | c + w ≠ 1} ∈ 𝓝 z :=
      (isOpen_ne_fun (continuous_const.add continuous_id) continuous_const).mem_nhds
        (hne1 z (by linarith))
    refine DifferentiableOn.analyticAt (s := {w : ℂ | c + w ≠ 1}) (fun w hw => ?_) hU
    exact ((differentiableAt_riemannZeta hw).comp w
      ((differentiableAt_const c).add differentiableAt_id)).differentiableWithinAt
  have hBne : ∀ z ∈ Metric.closedBall (0 : ℂ) R, B z ≠ 0 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := mem_closedBall_zero_iff.mp hz
    refine SBMGen.zeta_ne_zero hH ?_
    rw [hre]; linarith [hzre z]
  obtain ⟨J, hJan, hJ0, -, hJre⟩ := LogOfAnalyticFunction (r := 1) one_pos (by linarith) hBan hBne
  have hJd : DifferentiableOn ℂ J (Metric.ball 0 R) := hJan.differentiableOn
  have hB0re : (2 : ℝ) ≤ (c + 0).re := by rw [hre]; simp
  have hB0lo : 1 / 3 ≤ ‖B 0‖ := norm_zeta_ge hB0re
  have hB0hi : ‖B 0‖ ≤ 2 := by
    have h1 := norm_zeta_sub_one_le hB0re
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h2 := norm_le_norm_sub_add (B 0) 1
    rw [norm_one] at h2
    have : ‖B 0 - 1‖ ≤ Real.pi ^ 2 / 6 - 1 := h1
    linarith
  have hReJ : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ U : ℝ, 0 < U → ‖B z‖ ≤ U →
      (J z).re ≤ Real.log (3 * U) := by
    intro z hz U hU hBz
    rw [← hJre z hz]
    have hBz0 : 0 < ‖B z‖ := norm_pos_iff.mpr (hBne z (Metric.ball_subset_closedBall hz))
    have hB00 : 0 < ‖B 0‖ := by linarith
    rw [← Real.log_div hBz0.ne' hB00.ne']
    apply Real.log_le_log (div_pos hBz0 hB00)
    rw [div_le_iff₀ hB00]
    nlinarith [mul_le_mul_of_nonneg_left hB0lo (by linarith : (0 : ℝ) ≤ 3 * U)]
  -- inner circle
  set M₁ : ℝ := Real.log (3 * (Z (5 / 4) + 1)) with hM₁
  have hM₁pos : 0 < M₁ := Real.log_pos (by linarith [Z_nonneg (5 / 4)])
  have hmaps₁ : ∀ w ∈ Metric.ball (0 : ℂ) (3 / 4), (J w).re ≤ M₁ := by
    intro w hw
    have hw' : ‖w‖ < 3 / 4 := mem_ball_zero_iff.mp hw
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) (Z (5 / 4) + 1)
      (by linarith [Z_nonneg (5 / 4)]) ?_
    exact (norm_zeta_le_of_re (σ₀ := 5 / 4) (s := c + w) (by norm_num)
      (by rw [hre]; linarith [hzre w])).trans (le_add_of_nonneg_right zero_le_one)
  have hinner : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖J z‖ ≤ 4 * M₁ := by
    intro z hz
    have := bc_bound (J := J) (R := 3 / 4) (r := 1 / 2) hM₁pos
      (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₁ hJ0 (by norm_num) (by norm_num) hz
    have e : 2 * M₁ * (1 / 2) / (3 / 4 - 1 / 2) = 4 * M₁ := by ring
    linarith
  -- outer circle
  set M₃ : ℝ := Real.log (6 * K * t) with hM₃
  have hM₃pos : 0 < M₃ := Real.log_pos (by nlinarith)
  have hmaps₃ : ∀ w ∈ Metric.ball (0 : ℂ) ((2 - b) - δ / 2), (J w).re ≤ M₃ := by
    intro w hw
    have hw' : ‖w‖ < (2 - b) - δ / 2 := mem_ball_zero_iff.mp hw
    have h6 : 6 * K * t = 3 * (2 * K * t) := by ring
    rw [hM₃, h6]
    refine hReJ w (Metric.ball_subset_ball (by linarith) hw) _ (by positivity) ?_
    have hi := abs_le.mp ((hzim w).trans hw'.le)
    have hsim : 4 ≤ |(c + w).im| := by rw [him, abs_of_pos (by linarith)]; linarith
    refine (hKb (c + w) (by rw [hre]; linarith [hzre w]) hsim).trans ?_
    rw [him, abs_of_pos (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show w.im ≤ t by linarith) (by linarith : (0 : ℝ) ≤ K)]
  have houter : ∀ z : ℂ, ‖z‖ ≤ (2 - b) - δ → ‖J z‖ ≤ 6 * M₃ / δ := by
    intro z hz
    have := bc_bound (J := J) hM₃pos (hJd.mono (Metric.ball_subset_ball (by linarith))) hmaps₃
      hJ0 (by linarith) (by linarith) hz
    refine this.trans ?_
    rw [div_le_div_iff₀ (by linarith) hδ0]
    nlinarith [mul_pos hM₃pos (mul_pos hδ0 hδ0)]
  -- the point z = −r
  set z₂ : ℂ := -((r : ℝ) : ℂ) with hz₂
  have hr2 : ‖z₂‖ = r := by
    rw [hz₂, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hθ0 : 0 ≤ thetaB b δ := thetaB_nonneg hb₀ hb₁ hδ
  have hθ1 : thetaB b δ < 1 := thetaB_lt_one hb₀ hb₁ hδ0 hδ
  have hJz : ‖J z₂‖ ≤ 4 * M₁ + (4 * M₁) ^ (1 - thetaB b δ) * (6 * M₃ / δ) ^ (thetaB b δ) := by
    rcases le_or_gt r (1 / 2) with hr1 | hr1
    · have := hinner z₂ (by rw [hr2]; exact hr1)
      have : 0 ≤ (4 * M₁) ^ (1 - thetaB b δ) * (6 * M₃ / δ) ^ (thetaB b δ) := by positivity
      linarith
    have h3c := three_circles (J := J) (R := R) (r₁ := 1 / 2) (r₂ := r)
      (r₃ := (2 - b) - δ) (a := 4 * M₁) (b := 6 * M₃ / δ) (by norm_num) hr1.le (by linarith)
      (by linarith) (by linarith) hJd (fun z hz => hinner z hz.le) (fun z hz => houter z hz.le) hr2
    refine h3c.trans (rpow_mono_aux (by positivity) (by positivity) ?_ ?_)
    · apply div_nonneg
      · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hr1.le]
      · linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2)
          (show (1 : ℝ) / 2 ≤ (2 - b) - δ by linarith)]
    · unfold thetaB
      have hden : 0 < Real.log ((2 - b) - δ) - Real.log (1 / 2) := by
        linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2)
          (show (1 : ℝ) / 2 < (2 - b) - δ by linarith)]
      apply div_le_div_of_nonneg_right _ hden.le
      linarith [Real.log_le_log (by linarith : (0 : ℝ) < r) hr]
  have hcz : c + z₂ = ((2 - r : ℝ) : ℂ) + t * I := by
    rw [hc, hz₂]; push_cast; ring
  have hz2b : z₂ ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by rw [hr2]; linarith)
  have hBz2 : 0 < ‖B z₂‖ := norm_pos_iff.mpr (hBne z₂ (Metric.ball_subset_closedBall hz2b))
  have hlog' : -‖J z₂‖ - Real.log 3 ≤ Real.log ‖B z₂‖ := by
    have h1 := hJre z₂ hz2b
    have h2 : -‖J z₂‖ ≤ (J z₂).re := by
      linarith [Complex.abs_re_le_norm (J z₂), neg_abs_le (J z₂).re]
    have h3 : Real.log (1 / 3) ≤ Real.log ‖B 0‖ := Real.log_le_log (by norm_num) hB0lo
    have h4 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    linarith
  have hfin' : ‖B z₂‖⁻¹ ≤ 3 * Real.exp ‖J z₂‖ := by
    calc ‖B z₂‖⁻¹ = Real.exp (-Real.log ‖B z₂‖) := by rw [Real.exp_neg, Real.exp_log hBz2]
      _ ≤ Real.exp (‖J z₂‖ + Real.log 3) := Real.exp_le_exp.mpr (by linarith)
      _ = 3 * Real.exp ‖J z₂‖ := by rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
  have hBz2' : B z₂ = riemannZeta (((2 - r : ℝ) : ℂ) + t * I) := by
    simp only [hB, hcz]
  rw [← hBz2']
  exact hfin'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hJz) (by norm_num))

/-- Given no zeros right of b: for 0 < δ ≤ (1 − b)/4 and ε > 0 there are C, T with |ζ(σ + it)|⁻¹ ≤ C|t|^ε whenever
|t| ≥ T and b + 2δ ≤ σ ≤ 2. -/
lemma inv_zeta_strip_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4)
    {ε : ℝ} (hε : 0 < ε) : ∃ C T : ℝ, 0 ≤ C ∧ 6 ≤ T ∧ ∀ σ t : ℝ, T ≤ |t| →
      b + 2 * δ ≤ σ → σ ≤ 2 → ‖riemannZeta (σ + t * I)‖⁻¹ ≤ C * |t| ^ ε := by
  obtain ⟨K, hK, hKb⟩ := norm_zeta_le_lin
  have hθ0 : 0 ≤ thetaB b δ := thetaB_nonneg hb₀ hb₁ hδ
  have hθ1 : thetaB b δ < 1 := thetaB_lt_one hb₀ hb₁ hδ0 hδ
  set θ := thetaB b δ with hθ
  set M₁ : ℝ := Real.log (3 * (Z (5 / 4) + 1)) with hM₁
  have hM₁0 : 0 ≤ M₁ := (Real.log_pos (by linarith [Z_nonneg (5 / 4)])).le
  set D : ℝ := (4 * M₁) ^ (1 - θ) * (6 / δ) ^ θ * 2 ^ θ with hD
  have hev : ∀ᶠ t : ℝ in atTop, D / ε ≤ Real.log t ^ (1 - θ) :=
    ((tendsto_rpow_atTop (by linarith)).comp Real.tendsto_log_atTop).eventually_ge_atTop _
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hev
  set T : ℝ := max (max T₁ 6) (6 * K) with hT
  have hpos : ∀ σ t : ℝ, T ≤ t → b + 2 * δ ≤ σ → σ ≤ 2 →
      ‖riemannZeta (σ + t * I)‖⁻¹ ≤ 3 * Real.exp (4 * M₁) * t ^ ε := by
    intro σ t ht hσ0 hσ1
    have htT₁ : T₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have ht6 : 6 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have htK : 6 * K ≤ t := le_trans (le_max_right _ _) ht
    have hmain := inv_bound_at_b hH hb₀ hb₁ hδ0 hδ hK hKb ht6 (r := 2 - σ) (by linarith) (by linarith)
    rw [show ((2 - (2 - σ) : ℝ)) = σ by ring] at hmain
    refine hmain.trans ?_
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hL : Real.log (6 * K * t) ≤ 2 * Real.log t := by
      rw [show 2 * Real.log t = Real.log (t * t) by
        rw [Real.log_mul (by linarith) (by linarith)]; ring]
      exact Real.log_le_log (by positivity) (by nlinarith)
    have hstep : (4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ ≤ ε * Real.log t := by
      calc (4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ
          ≤ (4 * M₁) ^ (1 - θ) * ((6 / δ) * (2 * Real.log t)) ^ θ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine Real.rpow_le_rpow (by
              have : 0 ≤ Real.log (6 * K * t) := Real.log_nonneg (by nlinarith)
              positivity) ?_ hθ0
            rw [mul_div_right_comm]
            exact mul_le_mul_of_nonneg_left hL (by positivity)
        _ = D * Real.log t ^ θ := by
            rw [Real.mul_rpow (x := 6 / δ) (by positivity) (by positivity),
              Real.mul_rpow (x := (2 : ℝ)) (by norm_num) hlt.le, hD]
            ring
        _ ≤ (ε * Real.log t ^ (1 - θ)) * Real.log t ^ θ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have := hT₁ t htT₁
            rwa [div_le_iff₀ hε, mul_comm] at this
        _ = ε * Real.log t := by
            rw [mul_assoc, ← Real.rpow_add hlt]; simp
    calc 3 * Real.exp (4 * M₁ + (4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ)
        = 3 * Real.exp (4 * M₁) *
            Real.exp ((4 * M₁) ^ (1 - θ) * (6 * Real.log (6 * K * t) / δ) ^ θ) := by
          rw [Real.exp_add]; ring
      _ ≤ 3 * Real.exp (4 * M₁) * Real.exp (ε * Real.log t) := by gcongr
      _ = 3 * Real.exp (4 * M₁) * t ^ ε := by
          rw [Real.rpow_def_of_pos (by linarith), mul_comm ε]
  refine ⟨3 * Real.exp (4 * M₁), T, by positivity,
    le_trans (le_max_right _ _) (le_max_left _ _), fun σ t ht hσ0 hσ1 => ?_⟩
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢; exact hpos σ t ht hσ0 hσ1
  · rw [abs_of_neg h0] at ht ⊢
    have hconj : (starRingEnd ℂ) ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) = (σ : ℂ) + t * I := by
      apply Complex.ext <;> simp
    rw [← hconj, riemannZeta_conj, Complex.norm_conj]
    exact hpos σ (-t) ht hσ0 hσ1

lemma zeta₁_ne_zero_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {s : ℂ} (hs : b < s.re) :
    riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · rw [riemannZeta₁_one]; exact one_ne_zero
  · rw [show riemannZeta₁ s = Lindelof.F s from rfl, Lindelof.F_eq h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (SBMGen.zeta_ne_zero hH hs)

lemma G_differentiableAt_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {s : ℂ} (hs : b < s.re) :
    DifferentiableAt ℂ G s :=
  (differentiableAt_id.sub_const 1).div differentiable_riemannZeta₁.differentiableAt
    (zeta₁_ne_zero_b hH hb₀ hb₁ hs)

/-- Under RH, |G(σ + it)| ≤ C(1 + |t|)^η uniformly on b + 2δ ≤ σ ≤ 2. -/
lemma G_bound_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4)
    {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, b + 2 * δ ≤ σ → σ ≤ 2 →
      ‖G (σ + t * I)‖ ≤ C * (1 + |t|) ^ η := by
  obtain ⟨C₁, T, hC₁, hT6, hb⟩ := inv_zeta_strip_b hH hb₀ hb₁ hδ0 hδ hη
  set S : Set ℂ := (Icc (b + 2 * δ) 2) ×ℂ (Icc (-T) T) with hS
  have hSc : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hcont : ContinuousOn G S := fun s hs =>
    (G_differentiableAt_b hH hb₀ hb₁ (by have := hs.1.1; linarith)).continuousAt.continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hSc.exists_bound_of_continuousOn hcont
  refine ⟨max C₁ M₂, le_trans hC₁ (le_max_left _ _), fun σ t hσ0 hσ1 => ?_⟩
  have hu : 1 ≤ (1 + |t|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg t]) hη.le
  have hC0 : 0 ≤ max C₁ M₂ := le_trans hC₁ (le_max_left _ _)
  rcases le_or_gt |t| T with htT | htT
  · have hmem : (σ : ℂ) + t * I ∈ S := by
      refine ⟨?_, ?_⟩ <;> rw [Set.mem_preimage]
      · have : ((σ : ℂ) + t * I).re = σ := by simp
        rw [this]; exact ⟨hσ0, hσ1⟩
      · have : ((σ : ℂ) + t * I).im = t := by simp
        rw [this]; exact abs_le.mp htT
    calc ‖G (σ + t * I)‖ ≤ M₂ := hM₂ _ hmem
      _ ≤ max C₁ M₂ := le_max_right _ _
      _ ≤ max C₁ M₂ * (1 + |t|) ^ η := le_mul_of_one_le_right hC0 hu
  · have hne : (σ : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; rw [this] at htT; simp at htT
      linarith
    rw [G_eq hne, norm_inv]
    refine (hb σ t htT.le hσ0 hσ1).trans ?_
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (abs_nonneg t) (by linarith) hη.le)
      (by positivity) hC0

lemma φ_differentiableAt_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {ε X : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hX : 0 < X) {s : ℂ} (hs : b < s.re) : DifferentiableAt ℂ (φ ν ε X) s := by
  unfold φ
  refine ((G_differentiableAt_b hH hb₀ hb₁ hs).mul (Smooth1MellinDifferentiable diffν suppν ⟨hε, hε1⟩
    νpos mass_one (by linarith))).mul ?_
  exact (differentiableAt_id (x := s)).const_cpow (Or.inl (by exact_mod_cast hX.ne'))

lemma φ_bound_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 0 < X → ∀ σ t : ℝ,
      b + 2 * δ ≤ σ → σ ≤ 2 →
      ‖φ ν ε X (σ + t * I)‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ * (1 + |t|) ^ (-(1 + η)) := by
  obtain ⟨CG, hCG, hG⟩ := G_bound_b hH hb₀ hb₁ hδ0 hδ hη
  obtain ⟨C₀, C₂, hC₀, hC₂, hM⟩ := mellin_smooth_bounds diffν suppν
  set l : ℝ := 2 * η with hl
  set C₀' : ℝ := C₀ + 1 with hC₀'
  have hC₀'0 : 0 < C₀' := by linarith
  refine ⟨CG * (C₀' ^ (1 - l) * C₂ ^ l) * 4 ^ (1 + l), by positivity,
    fun ε hε hε1 X hX σ t hσ0 hσ1 => ?_⟩
  set s : ℂ := σ + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  set u : ℝ := 1 + |t| with hu
  have hu1 : 1 ≤ u := by linarith [abs_nonneg t]
  have hsn : u / 4 ≤ ‖s‖ := by
    have h1 : |t| ≤ ‖s‖ := by rw [← hsim]; exact Complex.abs_im_le_norm s
    have h2 : σ ≤ ‖s‖ := by
      rw [← hsre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm s)
    rw [hu]; linarith
  have hsn0 : 0 < ‖s‖ := by linarith
  obtain ⟨hM1, hM2⟩ := hM (b + 2 * δ) (by linarith) ε hε hε1 s
    (by rw [hsre]; exact hσ0) (by rw [hsre]; exact hσ1)
  have hM1' : ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤ C₀' * ‖s‖⁻¹ :=
    hM1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hMg := min_le_geom (norm_nonneg _) (by positivity : 0 ≤ l) (by linarith : l ≤ 1) hM1' hM2
  rw [interp_alg hC₀'0 hC₂ hε hsn0] at hMg
  have hspow : ‖s‖ ^ (-(1 + l)) ≤ 4 ^ (1 + l) * u ^ (-(1 + l)) := by
    calc ‖s‖ ^ (-(1 + l)) ≤ (u / 4) ^ (-(1 + l)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsn (by linarith)
      _ = 4 ^ (1 + l) * u ^ (-(1 + l)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            div_eq_mul_inv, inv_inv, mul_comm]
  have hM' : ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ ≤
      C₀' ^ (1 - l) * C₂ ^ l * ε ^ (-l) * (4 ^ (1 + l) * u ^ (-(1 + l))) :=
    hMg.trans (mul_le_mul_of_nonneg_left hspow (by positivity))
  have hX' : ‖(X : ℂ) ^ s‖ = X ^ σ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, hsre]
  have hGs : ‖G s‖ ≤ CG * u ^ η := hG σ t hσ0 hσ1
  have hupow : u ^ η * u ^ (-(1 + l)) = u ^ (-(1 + η)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; rw [hl]; ring
  unfold φ
  rw [norm_mul, norm_mul, hX']
  calc ‖G s‖ * ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ * X ^ σ
      ≤ (CG * u ^ η) * (C₀' ^ (1 - l) * C₂ ^ l * ε ^ (-l) * (4 ^ (1 + l) * u ^ (-(1 + l)))) *
          X ^ σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hGs hM' (norm_nonneg _) (by positivity))
          (by positivity)
    _ = CG * (C₀' ^ (1 - l) * C₂ ^ l) * 4 ^ (1 + l) * ε ^ (-l) * X ^ σ *
          (u ^ η * u ^ (-(1 + l))) := by ring
    _ = _ := by rw [hupow]

/-- Given no zeros right of b: |∑ μ(n) Smooth1(n/X)| ≤ K ε^{−2η} X^{b+2δ} for X ≥ 1 and 0 < ε < 1. -/
theorem smoothed_bound_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 1 ≤ X →
      ‖∑' n : ℕ, (μ n : ℂ) * (Smooth1 ν ε (n / X) : ℂ)‖ ≤
        K * ε ^ (-(2 * η)) * X ^ (b + 2 * δ) := by
  obtain ⟨K, hK, hb⟩ := φ_bound_b hH hb₀ hb₁ diffν suppν hδ0 hδ hη hη1
  have hint : MeasureTheory.Integrable (fun t : ℝ => (1 + |t|) ^ (-(1 + η))) := by
    have : MeasureTheory.Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(1 + η))) MeasureTheory.volume :=
      integrable_one_add_norm (by simp; linarith)
    simpa [Real.norm_eq_abs] using this
  set Iη : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) with hIη
  have hIη0 : 0 ≤ Iη := MeasureTheory.integral_nonneg (fun t => by positivity)
  refine ⟨K * Iη / (2 * π), div_nonneg (mul_nonneg hK hIη0) (by positivity),
    fun ε hε hε1 X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  set σ₀ : ℝ := b + 2 * δ with hσ₀
  have hcont : ∀ σ : ℝ, b < σ → Continuous (fun t : ℝ => φ ν ε X (σ + t * I)) := by
    intro σ hσ
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hc : ContinuousAt (fun t : ℝ => (σ : ℂ) + t * I) t := by fun_prop
    exact ContinuousAt.comp (g := φ ν ε X) (f := fun t : ℝ => (σ : ℂ) + t * I)
      (φ_differentiableAt_b hH hb₀ hb₁ diffν νpos suppν mass_one hε hε1 hX0 (by simpa using hσ)).continuousAt
      hc
  have hlineint : ∀ σ : ℝ, σ₀ ≤ σ → σ ≤ 2 →
      MeasureTheory.Integrable (fun t : ℝ => φ ν ε X (σ + t * I)) := by
    intro σ h0 h1
    refine (hint.const_mul (K * ε ^ (-(2 * η)) * X ^ σ)).mono'
      (hcont σ (by linarith)).aestronglyMeasurable (MeasureTheory.ae_of_all _ fun t => ?_)
    exact hb ε hε hε1 X hX0 σ t h0 h1
  have hshift := vertical_shift (f := φ ν ε X) (a := σ₀) (b := 2) (by linarith)
    (fun s h0 h1 => φ_differentiableAt_b hH hb₀ hb₁ diffν νpos suppν mass_one hε hε1 hX0 (by linarith))
    (hlineint σ₀ le_rfl (by linarith)) (hlineint 2 (by linarith) le_rfl) (by
      intro η' hη'
      set A : ℝ := K * ε ^ (-(2 * η)) * X ^ (2 : ℝ) with hA
      have hA0 : 0 ≤ A := by positivity
      refine ⟨A / η', fun T hT σ hσ => ?_⟩
      have h1 := hb ε hε hε1 X hX0 σ T hσ.1 hσ.2
      have hXσ : X ^ σ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX hσ.2
      have hu : (1 + |T|) ^ (-(1 + η)) ≤ (1 + |T|)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg T]) (by linarith)
      have hTpos : 0 < 1 + |T| := by linarith [abs_nonneg T]
      calc ‖φ ν ε X (σ + T * I)‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ * (1 + |T|) ^ (-(1 + η)) := h1
        _ ≤ A * (1 + |T|)⁻¹ := by
            rw [hA]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hXσ (by positivity)) hu (by positivity)
              (by positivity)
        _ ≤ η' := by
            rw [← div_eq_mul_inv, div_le_iff₀ hTpos]
            have : A ≤ η' * |T| := by rwa [div_le_iff₀ hη', mul_comm] at hT
            nlinarith)
  have hper := smoothed_moebius_dirichlet diffν νpos suppν mass_one hX0 hε hε1
    (σ := 2) (by norm_num) le_rfl
  have hint2 : (∫ t : ℝ, (riemannZeta ((2 : ℝ) + t * I))⁻¹ *
      𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) ((2 : ℝ) + t * I) * (X : ℂ) ^ ((2 : ℝ) + t * I)) =
      ∫ t : ℝ, φ ν ε X ((2 : ℝ) + t * I) := by
    refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all _ fun t => ?_)
    have hne : ((2 : ℝ) : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    simp only [φ, G_eq hne]
  rw [← hper, hint2, ← hshift]
  set Zi := ∫ t : ℝ, φ ν ε X (σ₀ + t * I) with hZi
  have hZ : ‖Zi‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ₀ * Iη := by
    rw [hIη, ← MeasureTheory.integral_const_mul]
    exact MeasureTheory.norm_integral_le_of_norm_le (hint.const_mul _)
      (MeasureTheory.ae_of_all _ fun t => hb ε hε hε1 X hX0 σ₀ t le_rfl (by linarith))
  have e : 1 / (2 * π * I) * (I * Zi) = Zi / (2 * π) := by
    field_simp [Complex.I_ne_zero]
  have hpi : ‖(2 * (π : ℂ))‖ = 2 * π := by
    rw [norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [e, norm_div, hpi, div_le_iff₀ (by positivity)]
  calc ‖Zi‖ ≤ K * ε ^ (-(2 * η)) * X ^ σ₀ * Iη := hZ
    _ = K * Iη / (2 * π) * ε ^ (-(2 * η)) * X ^ σ₀ * (2 * π) := by
        field_simp

/-- **Littlewood's bound on the line b.** If ζ has no zero with Re s > b (1/2 ≤ b < 1), then
`M(n) = ∑_{k ≤ n} μ(k) = O(n^{b+ε})` for every `ε > 0`. -/
theorem mertens_bound_of_zeroFreeRight (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) :
    ∀ ε > 0, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (b + ε) := by
  intro ε hε
  have ⟨ν, ContDiffν, ν_nonneg', ν_supp, ν_massOne'⟩ := SmoothExistence
  have diffν : ContDiff ℝ 1 ν := ContDiffν.of_le (by simp)
  have νpos : ∀ x > 0, 0 ≤ ν x := fun x _ ↦ ν_nonneg' x
  have mass_one : ∫ x in Ioi 0, ν x / x = 1 := by
    rwa [← MeasureTheory.integral_Ici_eq_integral_Ioi]
  set e : ℝ := min ε (1 - b) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have he1 : e ≤ 1 - b := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  obtain ⟨K, hK, hsm⟩ := smoothed_bound_b hH hb₀ hb₁ diffν νpos ν_supp mass_one
    (δ := e / 8) (by positivity) (by linarith) (η := e / 4) (by positivity) (by linarith)
  obtain ⟨c, hc, hun⟩ := unsmooth νpos ν_supp mass_one
  refine Asymptotics.IsBigO.of_bound (K + c + 1) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set ε' : ℝ := (n : ℝ) ^ (-(1 - b)) with hε'
  have hε'0 : 0 < ε' := Real.rpow_pos_of_pos hn0 _
  have hε'1 : ε' < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have h1 := hsm ε' hε'0 hε'1 n hn1
  have h2 := hun ε' hε'0 hε'1 n (by omega)
  -- the three pieces, each ≤ its constant times n^{b+ε}
  have hpow : ε' ^ (-(2 * (e / 4))) * (n : ℝ) ^ (b + 2 * (e / 8)) ≤
      (n : ℝ) ^ (b + ε) := by
    rw [hε', ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by nlinarith)
  have hmid : ε' * n ≤ (n : ℝ) ^ (b + ε) := by
    have : ε' * n = (n : ℝ) ^ b := by
      rw [hε']
      nth_rewrite 2 [show (n : ℝ) = (n : ℝ) ^ (1 : ℝ) from (Real.rpow_one _).symm]
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hone : (1 : ℝ) ≤ (n : ℝ) ^ (b + ε) := Real.one_le_rpow hn1 (by linarith)
  have hP0 : 0 ≤ (n : ℝ) ^ (b + ε) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hP0]
  set S := ∑' m : ℕ, (μ m : ℂ) * (Smooth1 ν ε' (m / n) : ℂ)
  calc ‖∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖
      = ‖S - (S - ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ))‖ := by ring_nf
    _ ≤ ‖S‖ + ‖S - ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)‖ := norm_sub_le _ _
    _ ≤ K * ε' ^ (-(2 * (e / 4))) * (n : ℝ) ^ (b + 2 * (e / 8)) + (c * ε' * n + 1) :=
        add_le_add h1 h2
    _ = K * (ε' ^ (-(2 * (e / 4))) * (n : ℝ) ^ (b + 2 * (e / 8))) + c * (ε' * n) + 1 := by
        ring
    _ ≤ K * (n : ℝ) ^ (b + ε) + c * (n : ℝ) ^ (b + ε) +
          (n : ℝ) ^ (b + ε) := by
        gcongr
    _ = (K + c + 1) * (n : ℝ) ^ (b + ε) := by ring


end LeanClassics.MertensB

