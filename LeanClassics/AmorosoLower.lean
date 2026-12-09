/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/AmorosoLower.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Amoroso's criterion, the direction from a height bound to a Mertens bound: `|M(N)| ≤ 4 h̃(F_N)`.

Proof. Write `G(θ) = log ‖F_N(e^{iθ})‖` and `G_r(θ) = log ‖F_N(r e^{iθ})‖`. For `0 ≤ r < 1`,
`G_r(θ) = ∑_d M(⌊N/d⌋) log ‖1 − (r e^{iθ})^d‖ = −∑_k r^k β_k cos kθ` with `β_0 = 0`, `β_1 = M(N)`, so
`∫₀^{2π} G_r = 0` and `∫₀^{2π} G_r(θ) cos θ dθ = −π r M(N)`. As `r → 1⁻`, `G_r → G` off the finitely many
roots on the circle, and `|G_r| ≤ D log 2 + |G|` for `r ≥ 1/2` (all roots of `F_N` are on the unit circle),
with `G` integrable, so by dominated convergence `∫ G = 0` and `∫ G cos = −π M(N)`. Hence
`π |M(N)| ≤ ∫ |G| = ∫ (2 log⁺ ‖F_N(e^{iθ})‖ − G) = 4π h̃(F_N)`.
-/
import LeanClassics.AmorosoUpper

open Real MeasureTheory intervalIntegral Finset Filter Topology

noncomputable section

namespace LeanClassics.Amoroso

lemma β_one (N : ℕ) : β N 1 = M N := by
  unfold β
  rw [Finset.sum_eq_single 1]
  · simp [c]
  · intro d _ hd
    have : ¬ d ∣ 1 := fun h => hd (Nat.dvd_one.mp h)
    simp [c, this]
  · intro h
    have : N = 0 := by
      by_contra hN; exact h (mem_Icc.mpr ⟨le_refl 1, Nat.one_le_iff_ne_zero.mpr hN⟩)
    subst this
    simp [M]

/-- `G_r` as a cosine series, `0 ≤ r < 1`. -/
lemma hasSum_inside {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) (θ : ℝ) :
    HasSum (fun k : ℕ => -(r ^ k * β N k) * Real.cos (k * θ))
      (Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖) := by
  have hz : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ ≠ 1 := by
    rw [norm_ofReal_mul_exp hr0]; exact hr1.ne
  rw [log_norm_eval_F hz N]
  have := hasSum_sum_ℓ hr0 hr1 N θ
  convert this using 2 with d
  rw [ℓ, norm_sub_rev]

lemma integrals_inside {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∫ θ in (0 : ℝ)..2 * π,
        Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.cos ((0 : ℕ) * θ)) = 0 ∧
    (∫ θ in (0 : ℝ)..2 * π,
        Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.cos ((1 : ℕ) * θ)) =
      -(r * M N) * π := by
  have hs := fun θ => hasSum_inside hr0 hr1 N θ
  have ha := summable_coeff hr0 hr1 N
  refine ⟨?_, ?_⟩
  · rw [integral_mul_cos_eq ha hs 0]; simp [β_zero]
  · rw [integral_mul_cos_eq ha hs 1]; simp [β_one]

/-- The circle points that are roots of `F N` form a countable set. -/
lemma countable_roots_on_circle (N : ℕ) :
    {θ : ℝ | (F N).eval (Complex.exp (θ * Complex.I)) = 0}.Countable := by
  have hF : F N ≠ 0 := by
    rw [F, prod_ne_zero_iff]
    intro n _
    exact Polynomial.cyclotomic_ne_zero n ℂ
  have hsub : {θ : ℝ | (F N).eval (Complex.exp (θ * Complex.I)) = 0} ⊆
      ⋃ ζ ∈ (F N).roots.toFinset, {θ : ℝ | Complex.exp (θ * Complex.I) = ζ} := by
    intro θ hθ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
    exact ⟨_, (Polynomial.mem_roots hF).mpr hθ, rfl⟩
  refine Set.Countable.mono hsub ((Finset.countable_toSet _).biUnion fun ζ _ => ?_)
  by_cases hne : ∃ θ₀ : ℝ, Complex.exp (θ₀ * Complex.I) = ζ
  · obtain ⟨θ₀, hθ₀⟩ := hne
    refine (Set.countable_range fun n : ℤ => θ₀ + n * (2 * π)).mono fun θ hθ => ?_
    simp only [Set.mem_ofPred_eq] at hθ
    rw [← hθ₀, Complex.exp_eq_exp_iff_exists_int] at hθ
    obtain ⟨n, hn⟩ := hθ
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  · push Not at hne
    convert Set.countable_empty
    ext θ
    simp [hne θ]

lemma ae_not_root (N : ℕ) :
    ∀ᵐ θ : ℝ ∂volume, (F N).eval (Complex.exp ((θ : ℂ) * Complex.I)) ≠ 0 := by
  have h := Set.Countable.ae_notMem (countable_roots_on_circle N) (volume : Measure ℝ)
  filter_upwards [h] with θ hθ
  exact hθ

lemma intervalIntegrable_G (N : ℕ) :
    IntervalIntegrable (fun θ : ℝ => Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖)
      volume 0 (2 * π) := by
  have h : CircleIntegrable (fun z => Real.log ‖(F N).eval z‖) 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z _ =>
      ((Polynomial.differentiable (F N)).analyticAt z).meromorphicAt
  simpa [CircleIntegrable, circleMap] using h

/-- The domination `|G_r| ≤ D log 2 + |G|` for `1/2 ≤ r < 1` off the roots. -/
lemma abs_log_inside_le (N : ℕ) {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) {θ : ℝ}
    (hθ : (F N).eval (Complex.exp (θ * Complex.I)) ≠ 0) :
    |Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖| ≤
      D N * Real.log 2 + |Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖| := by
  have hr0 : 0 ≤ r := by linarith
  have hw : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hz : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ ≠ 1 := by
    rw [norm_ofReal_mul_exp hr0]; exact hr1.ne
  have hpos : 0 < ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖ :=
    norm_pos_iff.mpr (eval_F_ne_zero N hz)
  have hpos1 : 0 < ‖(F N).eval (Complex.exp (θ * Complex.I))‖ := norm_pos_iff.mpr hθ
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hD : (0 : ℝ) ≤ D N := Nat.cast_nonneg _
  -- upper bound
  have hup : Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖ ≤ D N * Real.log 2 := by
    have := Real.log_le_log hpos (norm_eval_F_le_two_pow N hw hr0 hr1.le)
    rwa [Real.log_pow] at this
  -- lower bound
  have hsq : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith)
  have hlo : (D N : ℝ) * Real.log (Real.sqrt r) + Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖ ≤
      Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖ := by
    have := Real.log_le_log (by positivity) (sqrt_pow_mul_norm_eval_F_le N hw hr0)
    rwa [Real.log_mul (by positivity) hpos1.ne', Real.log_pow] at this
  have hsqr : -(Real.log 2 / 2) ≤ Real.log (Real.sqrt r) := by
    rw [Real.log_sqrt hr0]
    have : Real.log (1 / 2) ≤ Real.log r := Real.log_le_log (by norm_num) hr
    rw [one_div, Real.log_inv] at this
    linarith
  have : (D N : ℝ) * -(Real.log 2 / 2) ≤ D N * Real.log (Real.sqrt r) :=
    mul_le_mul_of_nonneg_left hsqr hD
  have hDl := mul_nonneg hD hlog2
  have habs := abs_nonneg (Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖)
  have hneg := neg_abs_le (Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖)
  rw [abs_le]
  constructor
  · linarith
  · linarith

/-- `∫ G cos kθ` as the limit of `∫ G_r cos kθ`, `r → 1⁻`. -/
lemma tendsto_integral_inside (N k : ℕ) :
    Tendsto (fun r : ℝ => ∫ θ in (0 : ℝ)..2 * π,
        Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.cos (k * θ))
      (𝓝[<] 1)
      (𝓝 (∫ θ in (0 : ℝ)..2 * π,
        Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖ * Real.cos (k * θ))) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (1 / 2 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ => D N * Real.log 2 + |Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖|) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with r hr
    have hr0 : 0 ≤ r := by linarith [hr.1]
    refine Continuous.aestronglyMeasurable ?_
    refine Continuous.mul (Continuous.log ?_ fun θ => ?_) (by fun_prop)
    · exact continuous_norm.comp ((F N).continuous.comp (by fun_prop))
    · refine norm_ne_zero_iff.mpr (eval_F_ne_zero N ?_)
      rw [norm_ofReal_mul_exp hr0]; exact hr.2.ne
  · filter_upwards [hev] with r hr
    filter_upwards [ae_not_root N] with θ hθ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖| * |Real.cos (k * θ)|
        ≤ |Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact abs_log_inside_le N hr.1.le hr.2 hθ
  · exact intervalIntegrable_const.add (intervalIntegrable_G N).abs
  · filter_upwards [ae_not_root N] with θ hθ _
    have hc : ContinuousAt (fun r : ℝ =>
        Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.cos (k * θ)) 1 := by
      refine ContinuousAt.mul (ContinuousAt.log ?_ ?_) continuousAt_const
      · exact (continuous_norm.comp ((F N).continuous.comp (by fun_prop))).continuousAt
      · simpa using hθ
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this

/-- `∫₀^{2π} G = 0` and `∫₀^{2π} G(θ) cos θ dθ = −π M(N)`. -/
theorem integrals_circle (N : ℕ) :
    (∫ θ in (0 : ℝ)..2 * π, Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖) = 0 ∧
    (∫ θ in (0 : ℝ)..2 * π,
        Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖ * Real.cos θ) = -(M N * π) := by
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have h0 := tendsto_integral_inside N 0
  have h1 := tendsto_integral_inside N 1
  have e0 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (0 : ℝ) = ∫ θ in (0 : ℝ)..2 * π,
      Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.cos ((0 : ℕ) * θ) := by
    filter_upwards [hev] with r hr
    exact (integrals_inside hr.1.le hr.2 N).1.symm
  have e1 : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), -(r * M N) * π = ∫ θ in (0 : ℝ)..2 * π,
      Real.log ‖(F N).eval ((r : ℂ) * Complex.exp (θ * Complex.I))‖ * Real.cos ((1 : ℕ) * θ) := by
    filter_upwards [hev] with r hr
    exact (integrals_inside hr.1.le hr.2 N).2.symm
  have t0 := (tendsto_const_nhds (x := (0 : ℝ))).congr' e0
  have t1 : Tendsto (fun r : ℝ => -(r * M N) * π) (𝓝[<] 1) (𝓝 (-(1 * M N) * π)) :=
    ((continuous_id.mul continuous_const).neg.mul continuous_const).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have u0 := tendsto_nhds_unique h0 t0
  have u1 := tendsto_nhds_unique h1 (t1.congr' e1)
  simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at u0
  simp only [Nat.cast_one, one_mul] at u1
  exact ⟨u0, by rw [u1]; ring⟩

/-- **Height bound ⇒ Mertens bound:** `|M(N)| ≤ 4 h̃(F_N)`. -/
theorem abs_M_le_four_mul_height (N : ℕ) : |M N| ≤ 4 * height (F N) := by
  obtain ⟨hG0, hG1⟩ := integrals_circle N
  set G : ℝ → ℝ := fun θ => Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖ with hG
  set P : ℝ → ℝ := fun θ => Real.posLog ‖(F N).eval (Complex.exp (θ * Complex.I))‖ with hP
  have hGi : IntervalIntegrable G volume 0 (2 * π) := intervalIntegrable_G N
  have hPc : Continuous P := by simpa using continuous_posLog_eval (F N) 1
  have hab : (0 : ℝ) ≤ 2 * π := by positivity
  have h1 : π * |M N| ≤ ∫ θ in (0 : ℝ)..2 * π, |G θ| := by
    have := intervalIntegral.norm_integral_le_of_norm_le hab
      (f := fun θ => G θ * Real.cos θ) (g := fun θ => |G θ|)
      (Filter.Eventually.of_forall fun θ _ => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)).trans
          (le_of_eq (mul_one _)))
      hGi.abs
    rw [hG1, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos pi_pos, mul_comm] at this
    exact this
  have h2 : ∫ θ in (0 : ℝ)..2 * π, |G θ| = 2 * ∫ θ in (0 : ℝ)..2 * π, P θ := by
    have hpt : ∀ θ, |G θ| = 2 * P θ - G θ := by
      intro θ
      simp only [hP, hG, Real.posLog_apply]
      rcases le_total 0 (Real.log ‖(F N).eval (Complex.exp (θ * Complex.I))‖) with h | h
      · rw [abs_of_nonneg h, max_eq_right h]; ring
      · rw [abs_of_nonpos h, max_eq_left h]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub ((hPc.intervalIntegrable _ _).const_mul 2) hGi,
      intervalIntegral.integral_const_mul, hG0, sub_zero]
  have h3 := height_eq (F N)
  rw [h2] at h1
  rw [h3]
  have : π * |M N| ≤ 2 * (2 * π * ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, P θ)) := by
    rw [← mul_assoc (2 * π), mul_inv_cancel₀ (by positivity), one_mul]; exact h1
  have hpi := pi_pos
  nlinarith

end LeanClassics.Amoroso
