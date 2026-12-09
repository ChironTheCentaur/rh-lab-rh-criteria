/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyPsiSmooth.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
# The ζ'/ζ bound and von Koch's bound on every line b ≥ 1/2

If ζ has no zero with Re s > b, where 1/2 ≤ b < 1:
* `logDeriv_bound_at_b`, `logDeriv_strip_b`: |ζ'/ζ(σ + it)| ≤ 6 log(6Kt)/δ² for t ≥ 6 and b + 2δ ≤ σ ≤ 2, hence
  ≤ C(1 + |t|)^η there (away from the pole). `MertensB.inv_bound_at_b`'s holomorphic logarithm J of
  ζ(2 + it + z) has |J| ≤ 6 log(6Kt)/δ on |z| ≤ 2 − b − δ (Borel–Carathéodory), and Cauchy's estimate on the
  circle of radius δ about z = σ − 2 bounds J' = ζ'/ζ.
* `smoothed_chebyshev_bound_b`: |ψ_ε(X) − 𝓜(Smooth1)(1)·X| ≤ K ε^{−2η} X^{b+2δ} for PNT+'s smoothed Chebyshev
  function. PNT+'s `SmoothedChebyshevPull1` moves the line of integration to b + 2δ inside a rectangle of height T
  and takes the residue at s = 1; the four other sides tend to 0 as T → ∞ (dominated convergence for the vertical
  tails, |ζ'/ζ| ≪ T^η against |𝓜(Smooth1)| ≪ 1/(εT²) on the horizontal ones).
* `psi_bound_of_zeroFreeRight_lt_one`: ψ(x) = x + O(x^{b+ε}) for every ε > 0, with PNT+'s
  `SmoothedChebyshevClose` (|ψ_ε − ψ| ≪ εX log X), `MellinOfSmooth1cExplicit` (|𝓜(Smooth1)(1) − 1| ≪ ε) and
  ε = X^{−(1−b)}.
The converse and the statement for every real b are in `UnifyPsi`.
-/
import LeanClassics.MertensB

open Complex Real Set Filter Topology Asymptotics
open scoped Interval
open LeanClassics.RHLindelof LeanClassics.SBMGen LeanClassics.Abscissa

noncomputable section

namespace LeanClassics.UnifyPsi

variable {b : ℝ}

/-! ### 1. ζ'/ζ ≪ log t on b + 2δ ≤ σ ≤ 2 -/

lemma logDeriv_bound_at_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {K : ℝ} (hK : 1 ≤ K)
    (hKb : ∀ s : ℂ, 1 / 2 ≤ s.re → 4 ≤ |s.im| → ‖riemannZeta s‖ ≤ K * |s.im|)
    {t : ℝ} (ht : 6 ≤ t) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (2 - b) - 2 * δ) :
    ‖deriv riemannZeta (((2 - r : ℝ) : ℂ) + t * I) / riemannZeta (((2 - r : ℝ) : ℂ) + t * I)‖ ≤
      6 * Real.log (6 * K * t) / δ ^ 2 := by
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
  obtain ⟨J, hJan, hJ0, hJd', hJre⟩ :=
    LogOfAnalyticFunction (r := (2 - b) - 2 * δ) (by linarith) (by linarith) hBan hBne
  have hJd : DifferentiableOn ℂ J (Metric.ball 0 R) := hJan.differentiableOn
  have hB0re : (2 : ℝ) ≤ (c + 0).re := by rw [hre]; simp
  have hB0lo : 1 / 3 ≤ ‖B 0‖ := norm_zeta_ge hB0re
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
  -- Cauchy's estimate at z₂ = −r
  set z₂ : ℂ := -((r : ℝ) : ℂ) with hz₂
  have hr2 : ‖z₂‖ = r := by
    rw [hz₂, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hsub : Metric.closedBall z₂ δ ⊆ Metric.closedBall (0 : ℂ) ((2 - b) - δ) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    have := norm_le_norm_add_norm_sub' w z₂
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    linarith
  have hDC : DiffContOnCl ℂ J (Metric.ball z₂ δ) := by
    refine hJd.diffContOnCl_ball fun w hw => ?_
    have := mem_closedBall_zero_iff.mp (hsub hw)
    exact mem_ball_zero_iff.mpr (by linarith)
  have hcircle : ∀ w ∈ Metric.sphere z₂ δ, ‖J w‖ ≤ 6 * M₃ / δ := fun w hw =>
    houter w (mem_closedBall_zero_iff.mp (hsub (Metric.sphere_subset_closedBall hw)))
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ0 hDC hcircle
  have hz2r : z₂ ∈ Metric.closedBall (0 : ℂ) ((2 - b) - 2 * δ) := by
    rw [mem_closedBall_zero_iff, hr2]; exact hr
  have hderiv : deriv J z₂ = deriv B z₂ / B z₂ := hJd' z₂ hz2r
  have hcz : c + z₂ = ((2 - r : ℝ) : ℂ) + t * I := by
    rw [hc, hz₂]; push_cast; ring
  have hBd : deriv B z₂ = deriv riemannZeta (c + z₂) := by
    simp only [hB]; exact deriv_comp_const_add (f := riemannZeta) (a := c) (x := z₂)
  rw [hBd, show B z₂ = riemannZeta (c + z₂) from rfl, hcz] at hderiv
  rw [← hderiv]
  refine hcauchy.trans (le_of_eq ?_)
  rw [hM₃]; field_simp

/-- `ζ'/ζ` is continuous at every `s ≠ 1` right of `b`. -/
lemma logDeriv_continuousAt (hH : ZeroFreeRight b) {s : ℂ} (hs : b < s.re) (hs1 : s ≠ 1) :
    ContinuousAt (fun z => deriv riemannZeta z / riemannZeta z) s := by
  have hU : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
  have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
    (differentiableAt_riemannZeta hz).differentiableWithinAt
  have hd' := (hd.analyticOnNhd hU).deriv
  exact (hd' s hs1).continuousAt.div (differentiableAt_riemannZeta hs1).continuousAt
    (SBMGen.zeta_ne_zero hH hs)

/-- Given no zeros right of `b`: for `0 < δ ≤ (1 − b)/4` and `η > 0` there is `C` with
`|ζ'/ζ(σ + it)| ≤ C (1 + |t|)^η` for `b + 2δ ≤ σ ≤ 2`, provided `σ = b + 2δ` or `|t| ≥ 1` (away from the pole). -/
lemma logDeriv_strip_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ ≤ (1 - b) / 4) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ t : ℝ, b + 2 * δ ≤ σ → σ ≤ 2 →
      (σ ≤ b + 2 * δ ∨ 1 ≤ |t|) →
      ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ C * (1 + |t|) ^ η := by
  obtain ⟨K, hK, hKb⟩ := norm_zeta_le_lin
  set T : ℝ := 6 * K with hT
  set C₁ : ℝ := 6 * (6 * K) ^ η / (η * δ ^ 2) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hpos : ∀ σ t : ℝ, T ≤ t → b + 2 * δ ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤ C₁ * (1 + |t|) ^ η := by
    intro σ t ht hσ0 hσ1
    have ht6 : 6 ≤ t := by nlinarith
    have h := logDeriv_bound_at_b hH hb₀ hδ0 hδ hK hKb ht6 (r := 2 - σ) (by linarith) (by linarith)
    rw [show ((2 - (2 - σ) : ℝ)) = σ by ring] at h
    refine h.trans ?_
    have hl := Real.log_le_rpow_div (x := 6 * K * t) (by positivity) hη
    have hmul : (6 * K * t) ^ η ≤ (6 * K) ^ η * (1 + |t|) ^ η := by
      rw [Real.mul_rpow (by positivity) (by linarith)]
      gcongr
      rw [abs_of_pos (by linarith)]; linarith
    calc 6 * Real.log (6 * K * t) / δ ^ 2 ≤ 6 * ((6 * K * t) ^ η / η) / δ ^ 2 := by gcongr
      _ ≤ 6 * ((6 * K) ^ η * (1 + |t|) ^ η / η) / δ ^ 2 := by gcongr
      _ = C₁ * (1 + |t|) ^ η := by rw [hC₁]; field_simp
  set S : Set ℂ := ((Icc (b + 2 * δ) 2) ×ℂ (Icc (-T) T)) ∩ {s | s.re ≤ b + 2 * δ ∨ 1 ≤ |s.im|} with hS
  have hSc : IsCompact S := by
    refine (isCompact_Icc.reProdIm isCompact_Icc).inter_right ?_
    exact (isClosed_le Complex.continuous_re continuous_const).union
      (isClosed_le continuous_const (continuous_abs.comp Complex.continuous_im))
  have hcont : ContinuousOn (fun z => deriv riemannZeta z / riemannZeta z) S := by
    intro s hs
    have hre : b + 2 * δ ≤ s.re := hs.1.1.1
    have hs1 : s ≠ 1 := by
      rintro rfl
      rcases hs.2 with h | h
      · simp at h; linarith
      · norm_num at h
    exact (logDeriv_continuousAt hH (by linarith) hs1).continuousWithinAt
  obtain ⟨M₂, hM₂⟩ := hSc.exists_bound_of_continuousOn hcont
  refine ⟨max C₁ M₂, le_trans hC₁0 (le_max_left _ _), fun σ t hσ0 hσ1 hor => ?_⟩
  have hu : 1 ≤ (1 + |t|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg t]) hη.le
  have hC0 : 0 ≤ max C₁ M₂ := le_trans hC₁0 (le_max_left _ _)
  rcases le_or_gt |t| T with htT | htT
  · have hmem : (σ : ℂ) + t * I ∈ S := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Set.mem_preimage]; simpa using ⟨hσ0, hσ1⟩
      · rw [Set.mem_preimage]; simpa using abs_le.mp htT
      · show ((σ : ℂ) + t * I).re ≤ _ ∨ 1 ≤ |((σ : ℂ) + t * I).im|; simpa using hor
    calc _ ≤ M₂ := hM₂ _ hmem
      _ ≤ max C₁ M₂ := le_max_right _ _
      _ ≤ max C₁ M₂ * (1 + |t|) ^ η := le_mul_of_one_le_right hC0 hu
  · have hmono : C₁ * (1 + |t|) ^ η ≤ max C₁ M₂ * (1 + |t|) ^ η :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    refine le_trans ?_ hmono
    rcases le_or_gt 0 t with h0 | h0
    · rw [abs_of_nonneg h0] at htT; exact hpos σ t htT.le hσ0 hσ1
    · rw [abs_of_neg h0] at htT
      have hconj : (starRingEnd ℂ) ((σ : ℂ) + ((-t : ℝ) : ℂ) * I) = (σ : ℂ) + t * I := by
        apply Complex.ext <;> simp
      rw [← hconj, deriv_riemannZeta_conj, riemannZeta_conj, ← map_div₀, Complex.norm_conj]
      have := hpos σ (-t) htT.le hσ0 hσ1
      rwa [abs_neg] at this

/-! ### 2. The smoothed Chebyshev function: the line moves to b + 2δ, leaving the residue at 1 -/

local notation "𝓜" => mellin

lemma integrand_bound_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) {ν : ℝ → ℝ} (diffν : ContDiff ℝ 1 ν)
    (suppν : ν.support ⊆ Icc (1 / 2) 2) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 0 < X → ∀ σ t : ℝ,
      b + 2 * δ ≤ σ → σ ≤ 2 → (σ ≤ b + 2 * δ ∨ 1 ≤ |t|) →
      ‖SmoothedChebyshevIntegrand ν ε X (σ + t * I)‖ ≤
        K * ε ^ (-(2 * η)) * X ^ σ * (1 + |t|) ^ (-(1 + η)) := by
  obtain ⟨CG, hCG, hG⟩ := logDeriv_strip_b hH hb₀ hδ0 hδ hη
  obtain ⟨C₀, C₂, hC₀, hC₂, hM⟩ := MertensRH.mellin_smooth_bounds diffν suppν
  set l : ℝ := 2 * η with hl
  set C₀' : ℝ := C₀ + 1 with hC₀'
  have hC₀'0 : 0 < C₀' := by linarith
  refine ⟨CG * (C₀' ^ (1 - l) * C₂ ^ l) * 4 ^ (1 + l), by positivity,
    fun ε hε hε1 X hX σ t hσ0 hσ1 hor => ?_⟩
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
  have hMg := MertensRH.min_le_geom (norm_nonneg _) (by positivity : 0 ≤ l) (by linarith : l ≤ 1) hM1' hM2
  rw [MertensRH.interp_alg hC₀'0 hC₂ hε hsn0] at hMg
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
  have hGs : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ CG * u ^ η := by
    rw [neg_div, norm_neg]; exact hG σ t hσ0 hσ1 hor
  have hupow : u ^ η * u ^ (-(1 + l)) = u ^ (-(1 + η)) := by
    rw [← Real.rpow_add (by positivity)]; congr 1; rw [hl]; ring
  simp only [SmoothedChebyshevIntegrand]
  rw [norm_mul, norm_mul, hX']
  calc ‖-deriv riemannZeta s / riemannZeta s‖ * ‖𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) s‖ * X ^ σ
      ≤ (CG * u ^ η) * (C₀' ^ (1 - l) * C₂ ^ l * ε ^ (-l) * (4 ^ (1 + l) * u ^ (-(1 + l)))) *
          X ^ σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hGs hM' (norm_nonneg _) (by positivity))
          (by positivity)
    _ = CG * (C₀' ^ (1 - l) * C₂ ^ l) * 4 ^ (1 + l) * ε ^ (-l) * X ^ σ *
          (u ^ η * u ^ (-(1 + l))) := by ring
    _ = _ := by rw [hupow]

lemma tail_Iic {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f) :
    Tendsto (fun T : ℝ => ∫ t in Iic (-T), f t) atTop (𝓝 0) := by
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := fun T : ℝ => (Iic (-T)).indicator f) (f := fun _ => (0 : ℂ)) (fun t => ‖f t‖)
    (Eventually.of_forall fun T => hf.aestronglyMeasurable.indicator measurableSet_Iic)
    (Eventually.of_forall fun T => MeasureTheory.ae_of_all _ fun t => norm_indicator_le_norm_self _ _)
    hf.norm (MeasureTheory.ae_of_all _ fun t => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (-t)] with T hT
      rw [Set.indicator_of_notMem (by simp; linarith)])
  simpa [MeasureTheory.integral_indicator measurableSet_Iic] using h

lemma tail_Ici {f : ℝ → ℂ} (hf : MeasureTheory.Integrable f) :
    Tendsto (fun T : ℝ => ∫ t in Ici T, f t) atTop (𝓝 0) := by
  have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (F := fun T : ℝ => (Ici T).indicator f) (f := fun _ => (0 : ℂ)) (fun t => ‖f t‖)
    (Eventually.of_forall fun T => hf.aestronglyMeasurable.indicator measurableSet_Ici)
    (Eventually.of_forall fun T => MeasureTheory.ae_of_all _ fun t => norm_indicator_le_norm_self _ _)
    hf.norm (MeasureTheory.ae_of_all _ fun t => by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop t] with T hT
      rw [Set.indicator_of_notMem (by simp; linarith)])
  simpa [MeasureTheory.integral_indicator measurableSet_Ici] using h

lemma norm_pref (z : ℂ) : ‖(1 / (2 * π * I)) * (I * z)‖ = ‖z‖ / (2 * π) := by
  have : (1 / (2 * π * I)) * (I * z) = z / (2 * π) := by
    field_simp [Complex.I_ne_zero]
  rw [this, norm_div, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]

lemma norm_pref' (z : ℂ) : ‖(1 / (2 * π * I)) * z‖ = ‖z‖ / (2 * π) := by
  rw [norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I]
  ring

/-- Given no zeros right of `b`: `|ψ_ε(X) − 𝓜(Smooth1)(1)·X| ≤ K ε^{−2η} X^{b+2δ}` for the smoothed Chebyshev
function `ψ_ε(X) = ∑ Λ(n) Smooth1(n/X)` (PNT+'s `SmoothedChebyshev`), `X > 3`, `0 < ε < 1`. -/
theorem smoothed_chebyshev_bound_b (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) {ν : ℝ → ℝ}
    (diffν : ContDiff ℝ 1 ν) (νpos : ∀ x > 0, 0 ≤ ν x) (suppν : ν.support ⊆ Icc (1 / 2) 2)
    (mass_one : ∫ x in Ioi (0 : ℝ), ν x / x = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ (1 - b) / 4)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ X : ℝ, 3 < X →
      ‖SmoothedChebyshev ν ε X - 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖ ≤
        K * ε ^ (-(2 * η)) * X ^ (b + 2 * δ) := by
  obtain ⟨K, hK, hbd⟩ := integrand_bound_b hH hb₀ diffν suppν hδ0 hδ hη hη1
  have hint : MeasureTheory.Integrable (fun t : ℝ => (1 + |t|) ^ (-(1 + η))) := by
    have : MeasureTheory.Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-(1 + η))) MeasureTheory.volume :=
      integrable_one_add_norm (by simp; linarith)
    simpa [Real.norm_eq_abs] using this
  set Iη : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-(1 + η)) with hIη
  have hIη0 : 0 ≤ Iη := MeasureTheory.integral_nonneg (fun t => by positivity)
  refine ⟨K * Iη / (2 * π), div_nonneg (mul_nonneg hK hIη0) (by positivity),
    fun ε hε hε1 X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set σ₁ : ℝ := b + 2 * δ with hσ₁
  have hσ₁0 : 0 < σ₁ := by linarith
  have hσ₁1 : σ₁ < 1 := by linarith
  set σ' : ℝ := 1 + (Real.log X)⁻¹ with hσ'
  have hlog : 1 < Real.log X := logt_gt_one hX.le
  have hσ'1 : 1 < σ' := by
    have : 0 < (Real.log X)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  have hσ'2 : σ' ≤ 2 := by
    have : (Real.log X)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlog
    linarith
  set F := SmoothedChebyshevIntegrand ν ε X with hF
  set A : ℝ := K * ε ^ (-(2 * η)) with hA
  have hA0 : 0 ≤ A := by positivity
  -- the pull, for every T > 0
  have hholo : ∀ T : ℝ, HolomorphicOn (deriv riemannZeta / riemannZeta)
      ((Icc σ₁ 2) ×ℂ (Icc (-T) T) \ {1}) := by
    intro T s hs
    have hre : σ₁ ≤ s.re := hs.1.1.1
    have hs1 : s ≠ 1 := hs.2
    have hU : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
    have hd : DifferentiableOn ℂ riemannZeta {z : ℂ | z ≠ 1} := fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    have hd' := ((hd.analyticOnNhd hU).deriv s hs1).differentiableAt
    exact (hd'.div (differentiableAt_riemannZeta hs1)
      (SBMGen.zeta_ne_zero hH (by linarith))).differentiableWithinAt
  have hpull : ∀ T : ℝ, 0 < T → SmoothedChebyshev ν ε X =
      I₁ ν ε X T - I₂ ν ε T X σ₁ + I₃₇ ν ε T X σ₁ + I₈ ν ε T X σ₁ + I₉ ν ε X T +
        𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X := fun T hT =>
    SmoothedChebyshevPull1 hε hε1 X hX hT hσ₁0 hσ₁1 (hholo T) suppν νpos mass_one diffν
  -- the moved line
  have h37 : ∀ T : ℝ, 0 < T → ‖I₃₇ ν ε T X σ₁‖ ≤ K * Iη / (2 * π) * ε ^ (-(2 * η)) * X ^ σ₁ := by
    intro T hT
    have hg : MeasureTheory.Integrable (fun t : ℝ => A * X ^ σ₁ * (1 + |t|) ^ (-(1 + η))) :=
      hint.const_mul _
    unfold I₃₇
    rw [norm_pref, intervalIntegral.integral_of_le (by linarith)]
    have h1 : ‖∫ t in Ioc (-T) T, F (σ₁ + t * I)‖ ≤
        ∫ t in Ioc (-T) T, A * X ^ σ₁ * (1 + |t|) ^ (-(1 + η)) :=
      MeasureTheory.norm_integral_le_of_norm_le hg.integrableOn
        (MeasureTheory.ae_of_all _ fun t => hbd ε hε hε1 X hX0 σ₁ t le_rfl (by linarith) (Or.inl le_rfl))
    have h2 : ∫ t in Ioc (-T) T, A * X ^ σ₁ * (1 + |t|) ^ (-(1 + η)) ≤
        ∫ t, A * X ^ σ₁ * (1 + |t|) ^ (-(1 + η)) :=
      MeasureTheory.setIntegral_le_integral hg (MeasureTheory.ae_of_all _ fun t => by positivity)
    have h3 : ∫ t, A * X ^ σ₁ * (1 + |t|) ^ (-(1 + η)) = A * X ^ σ₁ * Iη :=
      MeasureTheory.integral_const_mul _ _
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ A * X ^ σ₁ * Iη := h1.trans (h2.trans_eq h3)
      _ = _ := by rw [hA]; field_simp
  -- the rest tends to 0
  have hlineint := SmoothedChebyshevPull1_aux_integrable hε hε1 hX hσ'1 hσ'2 suppν νpos mass_one diffν
  set e : ℝ → ℝ := fun T => ‖I₁ ν ε X T‖ + ‖I₂ ν ε T X σ₁‖ + ‖I₈ ν ε T X σ₁‖ + ‖I₉ ν ε X T‖ with he
  have hhor : ∀ T : ℝ, 1 ≤ T → ‖I₂ ν ε T X σ₁‖ + ‖I₈ ν ε T X σ₁‖ ≤
      2 * (A * X ^ (2 : ℝ) * (1 + T) ^ (-(1 + η)) * |σ' - σ₁| / (2 * π)) := by
    intro T hT
    have hseg : ∀ y : ℝ, |y| = T → ∀ σ ∈ Ι σ₁ σ',
        ‖F (σ + y * I)‖ ≤ A * X ^ (2 : ℝ) * (1 + T) ^ (-(1 + η)) := by
      intro y hy σ hσ
      rw [Set.uIoc_of_le (by linarith)] at hσ
      have h := hbd ε hε hε1 X hX0 σ y (by linarith [hσ.1]) (by linarith [hσ.2])
        (Or.inr (by rw [hy]; exact hT))
      rw [hy] at h
      refine h.trans ?_
      have : X ^ σ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [hσ.2])
      gcongr
    have h2 : ‖I₂ ν ε T X σ₁‖ ≤ A * X ^ (2 : ℝ) * (1 + T) ^ (-(1 + η)) * |σ' - σ₁| / (2 * π) := by
      unfold I₂
      rw [norm_pref']
      gcongr
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
      have e1 : (σ : ℂ) - T * I = σ + ((-T : ℝ) : ℂ) * I := by push_cast; ring
      rw [e1]
      exact hseg (-T) (by rw [abs_neg, abs_of_pos (by linarith)]) σ hσ
    have h8 : ‖I₈ ν ε T X σ₁‖ ≤ A * X ^ (2 : ℝ) * (1 + T) ^ (-(1 + η)) * |σ' - σ₁| / (2 * π) := by
      unfold I₈
      rw [norm_pref']
      gcongr
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ =>
        hseg T (abs_of_pos (by linarith)) σ hσ
    linarith
  have hlim1 : Tendsto (fun T => ‖I₁ ν ε X T‖) atTop (𝓝 0) := by
    have := (tail_Iic hlineint).norm
    simp only [norm_zero] at this
    have e1 : (fun T : ℝ => ‖I₁ ν ε X T‖) = fun T : ℝ => ‖∫ t : ℝ in Iic (-T), F (σ' + t * I)‖ / (2 * π) := by
      funext T; unfold I₁; rw [norm_pref, hσ']; push_cast; rfl
    rw [e1]; simpa using this.div_const (2 * π)
  have hlim9 : Tendsto (fun T => ‖I₉ ν ε X T‖) atTop (𝓝 0) := by
    have := (tail_Ici hlineint).norm
    simp only [norm_zero] at this
    have e1 : (fun T : ℝ => ‖I₉ ν ε X T‖) = fun T : ℝ => ‖∫ t : ℝ in Ici T, F (σ' + t * I)‖ / (2 * π) := by
      funext T; unfold I₉; rw [norm_pref, hσ']; push_cast; rfl
    rw [e1]; simpa using this.div_const (2 * π)
  have hlimh : Tendsto (fun T : ℝ => 2 * (A * X ^ (2 : ℝ) * (1 + T) ^ (-(1 + η)) * |σ' - σ₁| / (2 * π)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => (1 + T) ^ (-(1 + η))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have := ((h1.const_mul (A * X ^ (2 : ℝ))).mul_const |σ' - σ₁|).div_const (2 * π) |>.const_mul 2
    simpa [mul_assoc] using this
  have hlim : Tendsto e atTop (𝓝 0) := by
    have hup : Tendsto (fun T : ℝ => ‖I₁ ν ε X T‖ + ‖I₉ ν ε X T‖ +
        2 * (A * X ^ (2 : ℝ) * (1 + T) ^ (-(1 + η)) * |σ' - σ₁| / (2 * π))) atTop (𝓝 0) := by
      simpa using (hlim1.add hlim9).add hlimh
    refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ hup
    filter_upwards [eventually_ge_atTop 1] with T hT
    have := hhor T hT
    simp only [he]; linarith
  -- conclude
  have hle : ∀ T : ℝ, 1 ≤ T → ‖SmoothedChebyshev ν ε X - 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X‖ ≤
      K * Iη / (2 * π) * ε ^ (-(2 * η)) * X ^ σ₁ + e T := by
    intro T hT
    rw [hpull T (by linarith)]
    have h := h37 T (by linarith)
    have : I₁ ν ε X T - I₂ ν ε T X σ₁ + I₃₇ ν ε T X σ₁ + I₈ ν ε T X σ₁ + I₉ ν ε X T +
        𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X - 𝓜 (fun x ↦ (Smooth1 ν ε x : ℂ)) 1 * X =
        I₃₇ ν ε T X σ₁ + (I₁ ν ε X T - I₂ ν ε T X σ₁ + I₈ ν ε T X σ₁ + I₉ ν ε X T) := by ring
    rw [this]
    refine (norm_add_le _ _).trans (add_le_add h ?_)
    simp only [he]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl
  have hfin := ge_of_tendsto (tendsto_const_nhds.add hlim) (eventually_ge_atTop 1 |>.mono hle)
  simpa using hfin

/-! ### 3. Unsmoothing: von Koch's bound on the line b -/

/-- **von Koch on the line b.** If ζ has no zero with Re s > b (1/2 ≤ b < 1), then
`ψ(x) = x + O(x^{b+ε})` for every `ε > 0`. -/
theorem psi_bound_of_zeroFreeRight_lt_one (hH : ZeroFreeRight b) (hb₀ : 1 / 2 ≤ b) (hb₁ : b < 1) :
    ∀ ε > 0, (fun x : ℝ => Chebyshev.psi x - x) =O[atTop] fun x : ℝ => x ^ (b + ε) := by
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
  obtain ⟨K, hK, hsm⟩ := smoothed_chebyshev_bound_b hH hb₀ diffν νpos ν_supp mass_one
    (δ := e / 8) (by positivity) (by linarith) (η := e / 4) (by positivity) (by linarith)
  obtain ⟨C, hC, hclose⟩ := SmoothedChebyshevClose diffν ν_supp νpos mass_one
  obtain ⟨ε₀, c, hε₀, hc, hmel⟩ := MellinOfSmooth1cExplicit diffν ν_supp mass_one
  have hb0 : 0 < b := by linarith
  have hev1 : ∀ᶠ x : ℝ in atTop, x ^ (-(1 - b)) < ε₀ :=
    (tendsto_rpow_neg_atTop (by linarith)).eventually (gt_mem_nhds hε₀)
  have hev2 : ∀ᶠ x : ℝ in atTop, 2 < x ^ b := (tendsto_rpow_atTop hb0).eventually_gt_atTop 2
  refine Asymptotics.IsBigO.of_bound (2 * C / e + K + c) ?_
  filter_upwards [hev1, hev2, eventually_gt_atTop 3] with x hx1 hx2 hx3
  have hx0 : 0 < x := by linarith
  have hx1' : 1 ≤ x := by linarith
  set ε' : ℝ := x ^ (-(1 - b)) with hε'
  have hε'0 : 0 < ε' := Real.rpow_pos_of_pos hx0 _
  have hε'1 : ε' < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hxε : x * ε' = x ^ b := by
    rw [hε']
    nth_rewrite 1 [show x = x ^ (1 : ℝ) from (Real.rpow_one _).symm]
    rw [← Real.rpow_add hx0]; congr 1; ring
  have h1 := hclose x hx3 ε' hε'0 hε'1 (by rw [hxε]; exact hx2)
  have h2 := hsm ε' hε'0 hε'1 x hx3
  have h3 := hmel ε' ⟨hε'0, hx1⟩
  have hP0 : 0 ≤ x ^ (b + ε) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP0]
  set SC := SmoothedChebyshev ν ε' x
  set M := 𝓜 (fun x ↦ (Smooth1 ν ε' x : ℂ)) 1
  have hsplit : ((Chebyshev.psi x - x : ℝ) : ℂ) =
      -(SC - (Chebyshev.psi x : ℂ)) + (SC - M * x) + (M - 1) * x := by push_cast; ring
  have habs : |Chebyshev.psi x - x| ≤ C * ε' * x * Real.log x + K * ε' ^ (-(2 * (e / 4))) *
      x ^ (b + 2 * (e / 8)) + c * ε' * x := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hsplit]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ h2)) ?_)
    · rw [norm_neg]; exact h1
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      exact mul_le_mul_of_nonneg_right h3 hx0.le
  -- the three pieces
  have hlog : Real.log x ≤ x ^ (e / 2) / (e / 2) := Real.log_le_rpow_div hx0.le (by positivity)
  have hp1 : C * ε' * x * Real.log x ≤ 2 * C / e * x ^ (b + ε) := by
    have : ε' * x * Real.log x ≤ 2 / e * x ^ (b + e / 2) := by
      rw [mul_comm ε' x, hxε]
      calc x ^ b * Real.log x ≤ x ^ b * (x ^ (e / 2) / (e / 2)) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 2 / e * x ^ (b + e / 2) := by rw [Real.rpow_add hx0]; field_simp
    have h' : x ^ (b + e / 2) ≤ x ^ (b + ε) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
    calc C * ε' * x * Real.log x = C * (ε' * x * Real.log x) := by ring
      _ ≤ C * (2 / e * x ^ (b + e / 2)) := mul_le_mul_of_nonneg_left this hC.le
      _ ≤ C * (2 / e * x ^ (b + ε)) := by gcongr
      _ = 2 * C / e * x ^ (b + ε) := by ring
  have hp2 : ε' ^ (-(2 * (e / 4))) * x ^ (b + 2 * (e / 8)) ≤ x ^ (b + ε) := by
    rw [hε', ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1' (by nlinarith)
  have hp3 : c * ε' * x ≤ c * x ^ (b + ε) := by
    rw [mul_assoc, mul_comm ε' x, hxε]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)) hc.le
  calc |Chebyshev.psi x - x| ≤ _ := habs
    _ ≤ 2 * C / e * x ^ (b + ε) + K * x ^ (b + ε) + c * x ^ (b + ε) := by
        have := mul_le_mul_of_nonneg_left hp2 hK
        nlinarith
    _ = (2 * C / e + K + c) * x ^ (b + ε) := by ring

end LeanClassics.UnifyPsi
