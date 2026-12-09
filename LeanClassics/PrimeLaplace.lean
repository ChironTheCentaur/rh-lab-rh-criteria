/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/PrimeLaplace.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib

/-!
# A Mellin–Laplace lemma for bounded primitives

Let `λ` be continuous on `ℝ`, `M > 1`, and suppose the primitive `g(t) = ∫_M^t λ` is bounded on `[M, ∞)`.
Then `∫_M^N t^{u−1} log t · λ(t) dt` converges as `N → ∞` for every `Re u < 1`, to a function `Ψ(u)`
holomorphic on `Re u < 1` (`tendsto_integral_Psi`, `differentiableOn_Psi`).

Proof. Integrate by parts: `∫_M^N t^{u−1} log t · λ = N^{u−1} log N · g(N) − ∫_M^N ∂_t(t^{u−1} log t) g(t) dt`.
The boundary term tends to 0 since `g` is bounded and `Re u < 1`; the integral is
`(u − 1)·𝓜G₂(u − 1) + 𝓜G₁(u − 1)` with `G₁ = 1_{(M,∞)} g`, `G₂ = 1_{(M,∞)} g log`, two Mellin transforms
that Mathlib proves holomorphic (`mellin_differentiableAt_of_isBigO_rpow`): `G₁ = O(1)`, `G₂ = O(t^ε)`.
-/

open Complex Set Filter Topology intervalIntegral MeasureTheory Asymptotics
open scoped Interval

noncomputable section

namespace LeanClassics.PrimeLaplace

/-- The primitive `g(t) = ∫_M^t λ`. -/
def gI (M : ℝ) (lam : ℝ → ℂ) (t : ℝ) : ℂ := ∫ τ in M..t, lam τ

/-- `G₁ = 1_{(M,∞)} g`. -/
def G1 (M : ℝ) (lam : ℝ → ℂ) : ℝ → ℂ := indicator (Ioi M) (gI M lam)

/-- `G₂ = 1_{(M,∞)} g log` (written with `log (max t M)` so that the function inside is continuous). -/
def G2 (M : ℝ) (lam : ℝ → ℂ) : ℝ → ℂ :=
  indicator (Ioi M) fun t => (Real.log (max t M) : ℂ) * gI M lam t

/-- The limit function `Ψ(u) = −((u − 1)𝓜G₂(u − 1) + 𝓜G₁(u − 1))`. -/
def Psi (M : ℝ) (lam : ℝ → ℂ) (u : ℂ) : ℂ :=
  -((u - 1) * mellin (G2 M lam) (u - 1) + mellin (G1 M lam) (u - 1))

variable {M : ℝ} {lam : ℝ → ℂ} {Gb : ℝ}

lemma continuous_gI (hlam : Continuous lam) : Continuous (gI M lam) :=
  continuous_primitive (fun _ _ => hlam.intervalIntegrable _ _) M

lemma gI_self : gI M lam M = 0 := integral_same

lemma G1_of_le {t : ℝ} (ht : t ≤ M) : G1 M lam t = 0 := indicator_of_notMem (by simpa using ht) _

lemma G2_of_le {t : ℝ} (ht : t ≤ M) : G2 M lam t = 0 := indicator_of_notMem (by simpa using ht) _

lemma G1_of_lt {t : ℝ} (ht : M < t) : G1 M lam t = gI M lam t := indicator_of_mem ht _

lemma G2_of_lt {t : ℝ} (ht : M < t) : G2 M lam t = Real.log t * gI M lam t := by
  rw [G2, indicator_of_mem (show t ∈ Ioi M from ht), max_eq_left ht.le]

lemma locInt_G1 (hlam : Continuous lam) : LocallyIntegrableOn (G1 M lam) (Ioi 0) :=
  ((continuous_gI hlam).locallyIntegrable.indicator measurableSet_Ioi).locallyIntegrableOn _

lemma locInt_G2 (hlam : Continuous lam) (hM : 0 < M) : LocallyIntegrableOn (G2 M lam) (Ioi 0) := by
  have hc : Continuous fun t : ℝ => (Real.log (max t M) : ℂ) * gI M lam t := by
    refine (continuous_ofReal.comp ?_).mul (continuous_gI hlam)
    exact Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const)
      fun t => by simp only [mem_compl_iff, mem_singleton_iff]; exact (lt_max_of_lt_right hM).ne'
  exact (hc.locallyIntegrable.indicator measurableSet_Ioi).locallyIntegrableOn _

lemma bot_G1 (hM : 0 < M) (b : ℝ) : G1 M lam =O[𝓝[>] 0] (· ^ (-b)) := by
  refine (EventuallyEq.trans_isBigO ?_ (isBigO_zero _ _))
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hM)] with t ht
  exact G1_of_le (le_of_lt ht)

lemma bot_G2 (hM : 0 < M) (b : ℝ) : G2 M lam =O[𝓝[>] 0] (· ^ (-b)) := by
  refine (EventuallyEq.trans_isBigO ?_ (isBigO_zero _ _))
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hM)] with t ht
  exact G2_of_le (le_of_lt ht)

lemma top_G1 (hG : ∀ t, M ≤ t → ‖gI M lam t‖ ≤ Gb) : G1 M lam =O[atTop] (· ^ (-(0 : ℝ))) := by
  refine IsBigO.of_bound Gb ?_
  filter_upwards [eventually_gt_atTop M] with t ht
  rw [G1_of_lt ht, neg_zero, Real.rpow_zero, norm_one, mul_one]
  exact hG t ht.le

lemma top_G2 (hG : ∀ t, M ≤ t → ‖gI M lam t‖ ≤ Gb) {ε : ℝ} (hε : 0 < ε) :
    G2 M lam =O[atTop] (· ^ (-(-ε))) := by
  have hl := (isLittleO_log_rpow_atTop hε).bound one_pos
  refine IsBigO.of_bound Gb ?_
  filter_upwards [eventually_gt_atTop M, hl, eventually_gt_atTop 0] with t ht hlt ht0
  rw [G2_of_lt ht, neg_neg, norm_mul, norm_real]
  have hg := hG t ht.le
  have h0 : 0 ≤ Gb := (norm_nonneg _).trans hg
  rw [one_mul] at hlt
  calc ‖Real.log t‖ * ‖gI M lam t‖ ≤ ‖t ^ ε‖ * Gb :=
        mul_le_mul hlt hg (norm_nonneg _) (norm_nonneg _)
    _ = Gb * ‖t ^ ε‖ := mul_comm _ _

lemma mellinConvergent_G1 (hlam : Continuous lam) (hM : 0 < M)
    (hG : ∀ t, M ≤ t → ‖gI M lam t‖ ≤ Gb) {s : ℂ} (hs : s.re < 0) : MellinConvergent (G1 M lam) s :=
  mellinConvergent_of_isBigO_rpow (locInt_G1 hlam) (top_G1 hG) hs (bot_G1 hM (s.re - 1))
    (by linarith)

lemma mellinConvergent_G2 (hlam : Continuous lam) (hM : 0 < M)
    (hG : ∀ t, M ≤ t → ‖gI M lam t‖ ≤ Gb) {s : ℂ} (hs : s.re < 0) : MellinConvergent (G2 M lam) s :=
  mellinConvergent_of_isBigO_rpow (locInt_G2 hlam hM) (top_G2 hG (ε := -s.re / 2) (by linarith))
    (by linarith) (bot_G2 hM (s.re - 1)) (by linarith)

/-- **`Ψ` is holomorphic on `Re u < 1`.** -/
theorem differentiableOn_Psi (hlam : Continuous lam) (hM : 0 < M)
    (hG : ∀ t, M ≤ t → ‖gI M lam t‖ ≤ Gb) : DifferentiableOn ℂ (Psi M lam) {u | u.re < 1} := by
  intro u hu
  have hs : (u - 1).re < 0 := by simp only [sub_re, one_re]; simp only [mem_ofPred_eq] at hu; linarith
  have d1 : DifferentiableAt ℂ (mellin (G1 M lam)) (u - 1) :=
    mellin_differentiableAt_of_isBigO_rpow (locInt_G1 hlam) (top_G1 hG) hs
      (bot_G1 hM ((u - 1).re - 1)) (by linarith)
  have d2 : DifferentiableAt ℂ (mellin (G2 M lam)) (u - 1) :=
    mellin_differentiableAt_of_isBigO_rpow (locInt_G2 hlam hM)
      (top_G2 hG (ε := -(u - 1).re / 2) (by linarith)) (by linarith)
      (bot_G2 hM ((u - 1).re - 1)) (by linarith)
  have hsub : DifferentiableAt ℂ (fun v : ℂ => v - 1) u := differentiableAt_id.sub_const 1
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold Psi
  exact (((differentiableAt_id.sub_const 1).mul (d2.comp u hsub)).add (d1.comp u hsub)).neg

/-- The weight `φ(t) = t^{u−1} log t` and its derivative. -/
lemma hasDerivAt_phi (u : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (u - 1) * (Real.log t : ℂ))
      ((u - 1) * (t : ℂ) ^ (u - 1 - 1) * Real.log t + (t : ℂ) ^ (u - 1) * ((t⁻¹ : ℝ) : ℂ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (u - 1)) ((u - 1) * (t : ℂ) ^ (u - 1 - 1)) t := by
    have := ((hasDerivAt_id (t : ℂ)).cpow_const (c := u - 1) (by simp [ht])).comp_ofReal
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((t⁻¹ : ℝ) : ℂ) t :=
    (Real.hasDerivAt_log ht.ne').ofReal_comp
  exact h1.mul h2

lemma cpow_mul_inv {t : ℝ} (ht : 0 < t) (u : ℂ) :
    (t : ℂ) ^ (u - 1) * ((t⁻¹ : ℝ) : ℂ) = (t : ℂ) ^ (u - 1 - 1) := by
  have h := cpow_sub (u - 1) 1 (x := (t : ℂ)) (by exact_mod_cast ht.ne')
  rw [cpow_one] at h
  rw [h, ofReal_inv, div_eq_mul_inv]

/-- **The Laplace–Mellin limit:** `∫_M^N t^{u−1} log t · λ(t) dt → Ψ(u)` for `Re u < 1`. -/
theorem tendsto_integral_Psi (hlam : Continuous lam) (hM : 1 < M)
    (hG : ∀ t, M ≤ t → ‖gI M lam t‖ ≤ Gb) {u : ℂ} (hu : u.re < 1) :
    Tendsto (fun N : ℝ => ∫ t in M..N, (t : ℂ) ^ (u - 1) * (Real.log t : ℂ) * lam t) atTop
      (𝓝 (Psi M lam u)) := by
  have hM0 : 0 < M := by linarith
  have hs : (u - 1).re < 0 := by simp only [sub_re, one_re]; linarith
  set F : ℝ → ℂ := fun t => (u - 1) * ((t : ℂ) ^ (u - 1 - 1) • G2 M lam t) +
    (t : ℂ) ^ (u - 1 - 1) • G1 M lam t with hF
  have hFi : IntegrableOn F (Ioi 0) :=
    ((mellinConvergent_G2 hlam hM0 hG hs).const_mul (u - 1)).add (mellinConvergent_G1 hlam hM0 hG hs)
  have hFint : ∫ t in Ioi 0, F t = (u - 1) * mellin (G2 M lam) (u - 1) + mellin (G1 M lam) (u - 1) := by
    rw [integral_add ((mellinConvergent_G2 hlam hM0 hG hs).const_mul (u - 1))
      (mellinConvergent_G1 hlam hM0 hG hs), MeasureTheory.integral_const_mul]
    rfl
  have hlimF : Tendsto (fun N : ℝ => ∫ t in (0 : ℝ)..N, F t) atTop
      (𝓝 ((u - 1) * mellin (G2 M lam) (u - 1) + mellin (G1 M lam) (u - 1))) :=
    hFint ▸ intervalIntegral_tendsto_integral_Ioi 0 hFi tendsto_id
  -- the boundary term
  have hbd : Tendsto (fun N : ℝ => (N : ℂ) ^ (u - 1) * (Real.log N : ℂ) * gI M lam N) atTop (𝓝 0) := by
    have hr : 0 < 1 - u.re := by linarith
    have hlo := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero
    have hG0 : 0 ≤ Gb := (norm_nonneg _).trans (hG M le_rfl)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (by simpa using hlo.mul_const Gb)
    filter_upwards [eventually_ge_atTop M] with N hN
    have hN0 : 0 < N := by linarith
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hN0, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith))]
    have e : N ^ (u - 1).re = (N ^ (1 - u.re))⁻¹ := by
      rw [← Real.rpow_neg hN0.le]; congr 1; simp
    rw [e, show (N ^ (1 - u.re))⁻¹ * Real.log N = Real.log N / N ^ (1 - u.re) by ring]
    exact mul_le_mul_of_nonneg_left (hG N hN)
      (div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hN0.le _))
  -- integration by parts, for `N ≥ M`
  have hibp : ∀ᶠ N : ℝ in atTop, (∫ t in M..N, (t : ℂ) ^ (u - 1) * (Real.log t : ℂ) * lam t) =
      (N : ℂ) ^ (u - 1) * (Real.log N : ℂ) * gI M lam N - ∫ t in (0 : ℝ)..N, F t := by
    filter_upwards [eventually_ge_atTop M] with N hN
    have hpos : ∀ t ∈ [[M, N]], 0 < t := fun t ht => by
      rw [uIcc_of_le hN] at ht; linarith [ht.1]
    have hgd : ∀ t ∈ [[M, N]], HasDerivAt (gI M lam) (lam t) t := fun t _ =>
      integral_hasDerivAt_right (hlam.intervalIntegrable _ _)
        hlam.aestronglyMeasurable.stronglyMeasurableAtFilter hlam.continuousAt
    have hcd : ContinuousOn (fun t : ℝ => (u - 1) * (t : ℂ) ^ (u - 1 - 1) * Real.log t +
        (t : ℂ) ^ (u - 1) * ((t⁻¹ : ℝ) : ℂ)) [[M, N]] := by
      intro t ht
      have ht0 := hpos t ht
      refine ContinuousAt.continuousWithinAt ?_
      have c1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (u - 1 - 1)) t :=
        continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne')
      have c2 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (u - 1)) t :=
        continuousAt_ofReal_cpow_const _ _ (Or.inr ht0.ne')
      have c3 : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) t :=
        continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht0.ne')
      have c4 : ContinuousAt (fun t : ℝ => ((t⁻¹ : ℝ) : ℂ)) t :=
        continuous_ofReal.continuousAt.comp (continuousAt_inv₀ ht0.ne')
      exact ((continuousAt_const.mul c1).mul c3).add (c2.mul c4)
    have ibp := integral_mul_deriv_eq_deriv_mul (fun t ht => hasDerivAt_phi u (hpos t ht)) hgd
      hcd.intervalIntegrable (hlam.intervalIntegrable _ _)
    rw [ibp, gI_self, mul_zero, sub_zero]
    congr 1
    -- `∫_M^N φ' g = ∫_0^N F`
    have hFz : ∫ t in (0 : ℝ)..M, F t = 0 := by
      rw [integral_congr (g := fun _ => (0 : ℂ)) (fun t ht => by
        rw [uIcc_of_le hM0.le] at ht
        simp [F, G1_of_le ht.2, G2_of_le ht.2]), intervalIntegral.integral_zero]
    have hFi' : ∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable F volume a b := fun a b ha hab =>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        (hFi.mono_set fun t ht => lt_of_le_of_lt ha ht.1)
    rw [← integral_add_adjacent_intervals (hFi' 0 M le_rfl hM0.le) (hFi' M N hM0.le hN), hFz, zero_add]
    refine integral_congr fun t ht => ?_
    have ht0 := hpos t ht
    rw [uIcc_of_le hN] at ht
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h]; simp [F, gI_self, G1_of_le (le_refl M), G2_of_le (le_refl M)]
    · simp only [F, G1_of_lt h, G2_of_lt h, smul_eq_mul, cpow_mul_inv ht0]
      ring
  have := (hbd.sub hlimF).congr' (hibp.mono fun N h => h.symm)
  rw [Psi, ← zero_sub]
  exact this

end LeanClassics.PrimeLaplace
