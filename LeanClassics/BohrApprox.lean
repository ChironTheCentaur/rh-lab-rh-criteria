/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BohrApprox.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.BohrMeanSquare

/-!
# Bohr–Bagchi approximation: `ζ(s + iτ)` is close to `D_N(s + iτ)` on `K` for most `τ`

`approx_in_measure`: let `K` be a compact subset of the strip `1/2 < Re s < 1` and `η, ε > 0`. For all
large `N` and then all large `T`, the set of `τ ∈ [0, T]` with
`max_{s ∈ K} |ζ(s + iτ) − D_N(s + iτ)| ≥ η` has measure at most `εT`, where
`D_N(s) = ∑_{n<N} (n+1)^{−s}`. Unconditional.

This is the approximation step of Bagchi's limit theorem for `ζ` in the space of analytic functions on
the strip (B. Bagchi, thesis, ISI Calcutta 1981; A. Laurinčikas, *Limit theorems for the Riemann
zeta-function*, 1996; J. Steuding, *Value-distribution of L-functions*, LNM 1877, 2007, ch. 4–5;
references not checked against the sources here): the shifts `ζ(· + iτ)` restricted to `K` are, in
measure, uniformly close to the shifts of one Dirichlet polynomial, whose shifts are governed by
Kronecker's theorem (`KroneckerPrimes.kronecker_primes`). The remaining steps of Bagchi's converse
"RH ⇒ strong recurrence" (the limit measure and the denseness of the random Euler products in the
space of analytic functions) are NOT proved here.

Proof. Cover `K` by finitely many discs `B(c, R/2)`, `c ∈ K`, with `B̄(c, R)` inside the strip
shifted vertically. By Cauchy's formula, for `|s − c| < R/2`,
`|g(s + iτ)| ≤ (1/π) ∫_0^{2π} |g(c + iτ + Re^{iθ})| dθ` with `g = ζ − D_N` (`norm_le_circle`), so the
bad set lies in `{τ : h(τ) ≥ η}` for a continuous `h` that sums these circle averages. By Markov and
Fubini, its measure is `≤ (1/η) ∑_c (1/π) ∫_0^{2π} ∫_0^T |g(w_c(θ) + iτ)| dτ dθ`, and
`∫_0^T |g| ≤ λT/2 + (1/2λ) ∫_0^T |g|²`, where the line mean square is `≤ C + (T + H)(4τ_N + κ)` by
`integral_norm_sq_sub_D_le` (with `t ∈ [−H, 1]` handled by a bound on a compact rectangle).
-/

open Complex Real Set MeasureTheory Filter Topology Metric

noncomputable section

namespace LeanClassics.BohrMean

/-- `g_N = ζ − D_N`. -/
def g (N : ℕ) (s : ℂ) : ℂ := riemannZeta s - D N s

lemma differentiableAt_D (N : ℕ) (s : ℂ) : DifferentiableAt ℂ (D N) s := by
  show DifferentiableAt ℂ (fun s => ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s) s
  refine DifferentiableAt.fun_sum fun n _ => ?_
  have hb : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact (differentiableAt_const _).div (differentiableAt_id.const_cpow (Or.inl hb))
    (by rw [Complex.cpow_def_of_ne_zero hb]; exact Complex.exp_ne_zero _)

lemma ne_one_of_re_lt {s : ℂ} (hs : s.re < 1) : s ≠ 1 := fun h => by
  rw [h] at hs; simp at hs

lemma differentiableAt_g (N : ℕ) {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ (g N) s :=
  (differentiableAt_riemannZeta hs).sub (differentiableAt_D N s)

lemma continuousOn_g (N : ℕ) : ContinuousOn (g N) {s | s.re < 1} := fun _ hs =>
  (differentiableAt_g N (ne_one_of_re_lt hs)).continuousAt.continuousWithinAt

lemma abs_re_sub_le {z w : ℂ} : |z.re - w.re| ≤ ‖z - w‖ := by
  rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _

lemma abs_im_sub_le {z w : ℂ} : |z.im - w.im| ≤ ‖z - w‖ := by
  rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _

lemma norm_circleMap_sub {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖circleMap c R θ - c‖ = R := by
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR]

/-- **Cauchy's estimate on a circle**: for `|w − c| < R/2`,
`|g(w)| ≤ (1/π) ∫_0^{2π} |g(c + Re^{iθ})| dθ`, if `Re < 1` on `B̄(c, R)`. -/
lemma norm_le_circle (N : ℕ) {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hball : closedBall c R ⊆ {s | s.re < 1}) (hw : dist w c < R / 2) :
    ‖g N w‖ ≤ (1 / π) * ∫ θ in Icc 0 (2 * π), ‖g N (circleMap c R θ)‖ := by
  have hwb : w ∈ ball c R := by rw [mem_ball]; linarith
  have hcont : ContinuousOn (g N) (closedBall c R) := (continuousOn_g N).mono hball
  have hd : ∀ x ∈ ball c R \ ∅, DifferentiableAt ℂ (g N) x := fun x hx =>
    differentiableAt_g N (ne_one_of_re_lt (hball (ball_subset_closedBall hx.1)))
  have key := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    Set.countable_empty hwb hcont hd
  have hgc : Continuous fun θ => g N (circleMap c R θ) :=
    hcont.comp_continuous (continuous_circleMap c R) fun θ => circleMap_mem_closedBall c hR.le θ
  have hpt : ∀ θ, ‖deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • g N (circleMap c R θ))‖ ≤
      2 * ‖g N (circleMap c R θ)‖ := by
    intro θ
    rw [norm_smul, norm_smul, deriv_circleMap, norm_mul, norm_circleMap_zero, norm_I, mul_one,
      abs_of_pos hR, norm_inv]
    have hdist : R / 2 ≤ ‖circleMap c R θ - w‖ := by
      have h1 := norm_circleMap_sub (c := c) hR.le θ
      have h2 : ‖w - c‖ < R / 2 := by rwa [← dist_eq_norm]
      have h3 := norm_sub_norm_le (circleMap c R θ - c) (w - c)
      rw [sub_sub_sub_cancel_right] at h3
      linarith
    have hinv : ‖circleMap c R θ - w‖⁻¹ ≤ 2 / R := by
      rw [show 2 / R = (R / 2)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) hdist
    calc R * (‖circleMap c R θ - w‖⁻¹ * ‖g N (circleMap c R θ)‖)
        ≤ R * (2 / R * ‖g N (circleMap c R θ)‖) := by gcongr
      _ = 2 * ‖g N (circleMap c R θ)‖ := by field_simp
  rw [← key, circleIntegral_def_Icc, norm_smul]
  have h2pi : ‖(2 * π * I : ℂ)⁻¹‖ = 1 / (2 * π) := by
    rw [norm_inv, norm_mul, norm_I, mul_one, norm_mul, Complex.norm_real, Complex.norm_two,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  rw [h2pi]
  have hint : Integrable (fun θ => 2 * ‖g N (circleMap c R θ)‖) (volume.restrict (Icc 0 (2 * π))) :=
    ((continuous_const.mul hgc.norm).continuousOn.integrableOn_compact isCompact_Icc)
  have hle := norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
  rw [integral_const_mul] at hle
  calc 1 / (2 * π) * ‖∫ θ in Icc 0 (2 * π),
        deriv (circleMap c R) θ • (circleMap c R θ - w)⁻¹ • g N (circleMap c R θ)‖
      ≤ 1 / (2 * π) * (2 * ∫ θ in Icc 0 (2 * π), ‖g N (circleMap c R θ)‖) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 / π * ∫ θ in Icc 0 (2 * π), ‖g N (circleMap c R θ)‖ := by
        field_simp

lemma continuous_g_line (N : ℕ) {σ : ℝ} (hσ : σ < 1) :
    Continuous fun t : ℝ => g N ((σ : ℂ) + t * I) :=
  (continuousOn_g N).comp_continuous (by fun_prop) fun t => by simpa using hσ

/-- **The line mean square, shifted**: for `σ ∈ [σa, σb]`, `t₀ ∈ [−H, H]`,
`∫_0^T |g_N(σ + i(t₀ + τ))|² dτ ≤ C₁ + (T + H)(4τ_N + κ)` for large `T`. -/
lemma line_sq_bound (N : ℕ) {σa σb H κ : ℝ} (ha : 1 / 2 < σa) (hab : σa ≤ σb) (hb : σb < 1)
    (hH : 0 ≤ H)
    (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ T in atTop, ∀ σ ∈ Icc σa σb, ∀ t₀ ∈ Icc (-H) H,
      ∫ τ in (0 : ℝ)..T, ‖g N ((σ : ℂ) + ((t₀ + τ : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C₁ + (T + H) * (4 * tl σa N + κ) := by
  set Rk : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) '' (Icc σa σb ×ˢ Icc (-H) 1) with hRk
  have hRkc : IsCompact Rk := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hRk1 : Rk ⊆ {s | s.re < 1} := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [Set.mem_ofPred_eq, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero]
    exact lt_of_le_of_lt hp.1.2 hb
  obtain ⟨Cb, hCb⟩ := hRkc.exists_bound_of_continuousOn ((continuousOn_g N).mono hRk1)
  refine ⟨(1 + H) * Cb ^ 2, by positivity, ?_⟩
  have hline := integral_norm_sq_sub_D_le (σ₂ := σb) ha (by linarith) N hκ
  have hline' := (tendsto_atTop_add_const_right atTop H tendsto_id).eventually hline
  filter_upwards [hline', eventually_ge_atTop (H + 1)] with T hT hTH
  intro σ hσ t₀ ht₀
  have hσ1 : σ < 1 := lt_of_le_of_lt hσ.2 hb
  set F : ℝ → ℝ := fun t => ‖g N ((σ : ℂ) + t * I)‖ ^ 2 with hF
  have hFc : Continuous F := (continuous_g_line N hσ1).norm.pow 2
  have e1 : ∫ τ in (0 : ℝ)..T, ‖g N ((σ : ℂ) + ((t₀ + τ : ℝ) : ℂ) * I)‖ ^ 2 =
      ∫ t in t₀ + 0..t₀ + T, F t :=
    intervalIntegral.integral_comp_add_left F t₀
  rw [e1]
  have hmono : ∫ t in t₀ + 0..t₀ + T, F t ≤ ∫ t in -H..T + H, F t :=
    intervalIntegral.integral_mono_interval (by linarith [ht₀.1]) (by linarith)
      (by linarith [ht₀.2]) (Eventually.of_forall fun t => by positivity)
      (hFc.intervalIntegrable _ _)
  refine hmono.trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1) (hFc.intervalIntegrable _ _)
    (hFc.intervalIntegrable _ _)]
  have h1 : ∫ t in -H..1, F t ≤ (1 + H) * Cb ^ 2 := by
    have hle : ∀ t ∈ Icc (-H) 1, F t ≤ Cb ^ 2 := fun t ht => by
      have hz : ((σ : ℂ) + t * I) ∈ Rk := ⟨(σ, t), ⟨hσ, ht⟩, rfl⟩
      have := hCb _ hz
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have := intervalIntegral.integral_mono_on (by linarith) (hFc.intervalIntegrable (μ := volume) _ _)
      ((continuous_const : Continuous fun _ : ℝ => Cb ^ 2).intervalIntegrable (μ := volume) _ _) hle
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have h2 : ∫ t in (1 : ℝ)..T + H, F t ≤ (T + H) * (4 * tl σa N + κ) := hT σ hσ
  linarith

/-- **AM–GM in mean**: `∫_{[0,T]} |g| ≤ λT/2 + (1/2λ) ∫_0^T |g|²`. -/
lemma integral_norm_le_amgm (N : ℕ) {σ : ℝ} (hσ : σ < 1) (t₀ : ℝ) {T lam : ℝ} (hT : 0 ≤ T)
    (hlam : 0 < lam) :
    ∫ τ in Icc 0 T, ‖g N ((σ : ℂ) + ((t₀ + τ : ℝ) : ℂ) * I)‖ ≤
      lam / 2 * T + 1 / (2 * lam) *
        ∫ τ in (0 : ℝ)..T, ‖g N ((σ : ℂ) + ((t₀ + τ : ℝ) : ℂ) * I)‖ ^ 2 := by
  set G : ℝ → ℝ := fun τ => ‖g N ((σ : ℂ) + ((t₀ + τ : ℝ) : ℂ) * I)‖ with hG
  have hGc : Continuous G :=
    (continuous_g_line N hσ).norm.comp (continuous_const.add continuous_id)
  have hpt : ∀ τ, G τ ≤ lam / 2 + 1 / (2 * lam) * G τ ^ 2 := fun τ => by
    have h0 : 0 ≤ (G τ - lam) ^ 2 := sq_nonneg _
    rw [show lam / 2 + 1 / (2 * lam) * G τ ^ 2 = (lam ^ 2 + G τ ^ 2) / (2 * lam) by
      field_simp, le_div_iff₀ (by positivity)]
    nlinarith
  have hint2 : IntegrableOn (fun τ => lam / 2 + 1 / (2 * lam) * G τ ^ 2) (Icc 0 T) :=
    (continuous_const.add (continuous_const.mul (hGc.pow 2))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hle : ∫ τ in Icc 0 T, G τ ≤ ∫ τ in Icc 0 T, (lam / 2 + 1 / (2 * lam) * G τ ^ 2) :=
    setIntegral_mono_on (hGc.continuousOn.integrableOn_compact isCompact_Icc) hint2
      measurableSet_Icc fun τ _ => hpt τ
  refine hle.trans (le_of_eq ?_)
  have hi1 : Integrable (fun _ : ℝ => lam / 2) (volume.restrict (Icc 0 T)) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : Integrable (fun τ => 1 / (2 * lam) * G τ ^ 2) (volume.restrict (Icc 0 T)) :=
    (continuous_const.mul (hGc.pow 2)).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add hi1 hi2, setIntegral_const, integral_const_mul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hT, Real.volume_real_Icc_of_le hT, sub_zero, smul_eq_mul,
    mul_comm T]

/-- The arithmetic at the end of `approx_in_measure`. -/
lemma arith {J η ε T H C₁ t : ℝ} (hJ0 : 0 ≤ J) (hη : 0 < η) (hε : 0 < ε) (hT0 : 0 < T) (hTH : H ≤ T)
    (hC₁ : 0 ≤ C₁) (ht : 0 ≤ t)
    (hN : 4 * t ≤ ε * η / (4 * (J + 1)) * η * ε / (8 * (J + 1)))
    (hTC : 4 * J * C₁ / (ε * η / (4 * (J + 1)) * η * ε) ≤ T) :
    J * (2 * (ε * η / (4 * (J + 1)) / 2 * T + 1 / (2 * (ε * η / (4 * (J + 1)))) *
      (C₁ + (T + H) * (4 * t + ε * η / (4 * (J + 1)) * η * ε / (8 * (J + 1)))))) ≤
      η * (ε * T) := by
  set lam := ε * η / (4 * (J + 1)) with hlam
  set κ := lam * η * ε / (8 * (J + 1)) with hκ
  have hJ1 : 0 < J + 1 := by linarith
  have hlam0 : 0 < lam := by positivity
  have hκ0 : 0 < κ := by positivity
  have hQ : 4 * t + κ ≤ 2 * κ := by linarith
  have hTH2 : T + H ≤ 2 * T := by linarith
  have hH0 : 0 ≤ T + H ∨ T + H < 0 := le_or_gt 0 (T + H)
  -- three pieces
  have e1 : J * lam * T ≤ η * ε * T / 4 := by
    have : J * lam = ε * η * (J / (4 * (J + 1))) := by rw [hlam]; field_simp
    have hJJ : J / (4 * (J + 1)) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    rw [this]
    have := mul_le_mul_of_nonneg_left hJJ (by positivity : (0 : ℝ) ≤ ε * η)
    nlinarith
  have e2 : J / lam * ((T + H) * (4 * t + κ)) ≤ η * ε * T / 2 := by
    have h1 : (T + H) * (4 * t + κ) ≤ 2 * T * (2 * κ) := by
      rcases hH0 with h | h
      · exact mul_le_mul hTH2 hQ (by positivity) (by positivity)
      · have : (T + H) * (4 * t + κ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h.le (by positivity)
        nlinarith
    have h2 : J * κ / lam = η * ε * (J / (8 * (J + 1))) := by
      rw [hκ]; field_simp
    have hJJ : J / (8 * (J + 1)) ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : J / lam * ((T + H) * (4 * t + κ)) ≤ J / lam * (2 * T * (2 * κ)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : J / lam * (2 * T * (2 * κ)) = 4 * T * (J * κ / lam) := by ring
    rw [h4, h2] at h3
    have := mul_le_mul_of_nonneg_left hJJ (by positivity : (0 : ℝ) ≤ 4 * T * (η * ε))
    nlinarith
  have e3 : J / lam * C₁ ≤ η * ε * T / 4 := by
    have h1 : 4 * J * C₁ ≤ lam * η * ε * T := by
      rw [div_le_iff₀ (by positivity)] at hTC; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hlam0]
    nlinarith
  have eB : J * (2 * (lam / 2 * T + 1 / (2 * lam) * (C₁ + (T + H) * (4 * t + κ)))) =
      J * lam * T + J / lam * C₁ + J / lam * ((T + H) * (4 * t + κ)) := by
    field_simp
    ring
  rw [eB]
  linarith

/-- **Bohr–Bagchi approximation in measure** (unconditional): on a compact `K` in the strip
`1/2 < Re s < 1`, for all large `N` and then all large `T`, the `τ ∈ [0, T]` with
`|ζ(s + iτ) − D_N(s + iτ)| ≥ η` for some `s ∈ K` have measure at most `εT`. -/
theorem approx_in_measure {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ {s | 1 / 2 < s.re ∧ s.re < 1}) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∃ s ∈ K,
        η ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖} ≤ ENNReal.ofReal (ε * T) := by
  rcases K.eq_empty_or_nonempty with he | hne
  · refine Eventually.of_forall fun N => Eventually.of_forall fun T => ?_
    have : {τ : ℝ | τ ∈ Icc 0 T ∧ ∃ s ∈ K,
        η ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖} = ∅ := by
      ext τ; simp [he]
    rw [this, measure_empty]; simp
  -- geometry of `K`
  obtain ⟨s₁, hs₁, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
  obtain ⟨s₂, hs₂, hmax⟩ := hK.exists_isMaxOn hne Complex.continuous_re.continuousOn
  set σmin := s₁.re
  set σmax := s₂.re
  have hσmin : 1 / 2 < σmin := (hKs hs₁).1
  have hσmax : σmax < 1 := (hKs hs₂).2
  set R : ℝ := min (σmin - 1 / 2) (1 - σmax) / 2 with hRdef
  have hR : 0 < R := by
    have := lt_min (sub_pos.mpr hσmin) (sub_pos.mpr hσmax)
    positivity
  have hR1 : R < σmin - 1 / 2 := by
    have := min_le_left (σmin - 1 / 2) (1 - σmax); linarith
  have hR2 : R < 1 - σmax := by
    have := min_le_right (σmin - 1 / 2) (1 - σmax); linarith
  set σa := σmin - R
  set σb := σmax + R
  have hσa : 1 / 2 < σa := by linarith
  have hσb : σb < 1 := by linarith
  have hreK : ∀ s ∈ K, σmin ≤ s.re ∧ s.re ≤ σmax := fun s hs => ⟨hmin hs, hmax hs⟩
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hr s₁ hs₁)
  set H : ℝ := r + R with hHdef
  have hH : 0 ≤ H := by positivity
  -- the cover
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK (half_pos hR)
  set C : Finset ℂ := htf.toFinset with hC
  set J : ℝ := (C.card : ℝ) with hJ
  have hJ0 : 0 ≤ J := Nat.cast_nonneg _
  set lam : ℝ := ε * η / (4 * (J + 1)) with hlam
  have hlam0 : 0 < lam := by positivity
  set κ : ℝ := lam * η * ε / (8 * (J + 1)) with hκ
  have hκ0 : 0 < κ := by positivity
  -- the points on the circles
  have hcirc : ∀ c ∈ C, ∀ θ : ℝ, σa ≤ (circleMap c R θ).re ∧ (circleMap c R θ).re ≤ σb ∧
      -H ≤ (circleMap c R θ).im ∧ (circleMap c R θ).im ≤ H := by
    intro c hc θ
    have hcK : c ∈ K := htK (htf.mem_toFinset.mp hc)
    have h1 := norm_circleMap_sub (c := c) hR.le θ
    have hre := (abs_le.mp ((abs_re_sub_le (z := circleMap c R θ) (w := c)).trans h1.le))
    have him := (abs_le.mp ((abs_im_sub_le (z := circleMap c R θ) (w := c)).trans h1.le))
    have hci := abs_le.mp ((Complex.abs_im_le_norm c).trans (hr c hcK))
    obtain ⟨hk1, hk2⟩ := hreK c hcK
    refine ⟨by linarith [hre.1], by linarith [hre.2], by linarith [him.1, hci.1],
      by linarith [him.2, hci.2]⟩
  have hshift : ∀ (w : ℂ) (τ : ℝ), w + τ * I = (w.re : ℂ) + ((w.im + τ : ℝ) : ℂ) * I := by
    intro w τ; apply Complex.ext <;> simp
  -- choose `N`
  have hev : ∀ᶠ N : ℕ in atTop, 4 * tl σa N ≤ κ := by
    have := ((tendsto_tl hσa).const_mul 4).eventually (ge_mem_nhds (by simpa using hκ0))
    simpa using this
  filter_upwards [hev] with N hN
  have hab : σa ≤ σb := by
    have := hmin hs₂
    simp only [Set.mem_ofPred_eq] at this
    linarith
  obtain ⟨C₁, hC₁0, hT⟩ := line_sq_bound N hσa hab hσb hH hκ0
  filter_upwards [hT, eventually_ge_atTop H, eventually_ge_atTop (4 * J * C₁ / (lam * η * ε)),
    eventually_gt_atTop (0 : ℝ)] with T hT hTH hTC hT0
  -- the majorant `h`
  set F : ℂ → ℝ → ℝ → ℝ := fun c θ τ => ‖g N (circleMap c R θ + τ * I)‖ with hFdef
  have hFc : ∀ c ∈ C, Continuous fun p : ℝ × ℝ => F c p.2 p.1 := by
    intro c hc
    refine ((continuousOn_g N).comp_continuous (by fun_prop) fun p => ?_).norm
    have := hcirc c hc p.2
    show (circleMap c R p.2 + p.1 * I).re < 1
    simpa using lt_of_le_of_lt this.2.1 hσb
  set h : ℝ → ℝ := fun τ => ∑ c ∈ C, 1 / π * ∫ θ in Icc 0 (2 * π), F c θ τ with hhdef
  have hhc : Continuous h := continuous_finsetSum _ fun c hc =>
    continuous_const.mul (continuous_parametric_integral_of_continuous
      (f := fun τ θ => F c θ τ) (hFc c hc) isCompact_Icc)
  have hh0 : ∀ τ, 0 ≤ h τ := fun τ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun θ _ => norm_nonneg _)
  -- the bad set lies in `{η ≤ h}`
  have hsub : {τ : ℝ | τ ∈ Icc 0 T ∧ ∃ s ∈ K, η ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖} ⊆
      {τ | η ≤ h τ} ∩ Icc 0 T := by
    rintro τ ⟨hτ, s, hs, hηs⟩
    refine ⟨?_, hτ⟩
    obtain ⟨c, hct, hsc⟩ := Set.mem_iUnion₂.mp (hcov hs)
    have hcC : c ∈ C := htf.mem_toFinset.mpr hct
    have hcK : c ∈ K := htK hct
    have hball : closedBall (c + τ * I) R ⊆ {s | s.re < 1} := by
      intro z hz
      have h1 : |z.re - (c + τ * I).re| ≤ R := (abs_re_sub_le).trans (mem_closedBall_iff_norm.mp hz)
      have h2 : (c + τ * I).re = c.re := by simp
      rw [h2] at h1
      show z.re < 1
      linarith [(abs_le.mp h1).2, (hreK c hcK).2]
    have hw : dist (s + τ * I) (c + τ * I) < R / 2 := by
      rw [dist_eq_norm, show s + τ * I - (c + τ * I) = s - c by ring, ← dist_eq_norm]
      exact mem_ball.mp hsc
    have hcb := norm_le_circle N hR hball hw
    have e : ∀ θ, circleMap (c + τ * I) R θ = circleMap c R θ + τ * I := fun θ => by
      simp only [circleMap]; ring
    simp only [e] at hcb
    calc η ≤ ‖g N (s + τ * I)‖ := hηs
      _ ≤ 1 / π * ∫ θ in Icc 0 (2 * π), F c θ τ := hcb
      _ ≤ h τ := Finset.single_le_sum (f := fun c => 1 / π * ∫ θ in Icc 0 (2 * π), F c θ τ)
          (fun c _ => mul_nonneg (by positivity)
            (setIntegral_nonneg measurableSet_Icc fun θ _ => norm_nonneg _)) hcC
  -- Markov
  have hmeas : MeasurableSet {τ | η ≤ h τ} := measurableSet_le measurable_const hhc.measurable
  have hhint : Integrable h (volume.restrict (Icc 0 T)) :=
    hhc.continuousOn.integrableOn_compact isCompact_Icc
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Icc 0 T))
    (Eventually.of_forall hh0) hhint η
  rw [measureReal_restrict_apply hmeas] at hmark
  -- the integral of `h`
  set B : ℝ := lam / 2 * T + 1 / (2 * lam) * (C₁ + (T + H) * (4 * tl σa N + κ)) with hB
  have hinner : ∀ c ∈ C, ∀ θ ∈ Icc 0 (2 * π), ∫ τ in Icc 0 T, F c θ τ ≤ B := by
    intro c hc θ _
    obtain ⟨h1, h2, h3, h4⟩ := hcirc c hc θ
    have hσ1 : (circleMap c R θ).re < 1 := lt_of_le_of_lt h2 hσb
    have e : ∀ τ : ℝ, F c θ τ = ‖g N (((circleMap c R θ).re : ℂ) +
        (((circleMap c R θ).im + τ : ℝ) : ℂ) * I)‖ := fun τ => by
      simp only [hFdef]; rw [hshift]
    simp only [e]
    refine (integral_norm_le_amgm N hσ1 _ hT0.le hlam0).trans ?_
    have hT' := hT _ ⟨h1, h2⟩ _ ⟨h3, h4⟩
    have hl : (0 : ℝ) ≤ 1 / (2 * lam) := one_div_nonneg.mpr (by linarith)
    rw [hB]
    nlinarith [mul_le_mul_of_nonneg_left hT' hl]
  have hFubini : ∀ c ∈ C, ∫ τ in Icc 0 T, ∫ θ in Icc 0 (2 * π), F c θ τ =
      ∫ θ in Icc 0 (2 * π), ∫ τ in Icc 0 T, F c θ τ := by
    intro c hc
    have hi := (hFc c hc).continuousOn.integrableOn_compact (μ := (volume : Measure (ℝ × ℝ)))
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    exact integral_integral_swap hi
  have hint_h : ∫ τ in Icc 0 T, h τ ≤ J * (2 * B) := by
    show ∫ τ in Icc 0 T, ∑ c ∈ C, 1 / π * ∫ θ in Icc 0 (2 * π), F c θ τ ≤ J * (2 * B)
    refine (integral_finsetSum C fun c hc =>
      (continuous_const.mul (continuous_parametric_integral_of_continuous
        (f := fun τ θ => F c θ τ) (hFc c hc)
        isCompact_Icc)).continuousOn.integrableOn_compact isCompact_Icc).trans_le ?_
    rw [hJ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun c hc => ?_
    show ∫ τ in Icc 0 T, 1 / π * ∫ θ in Icc 0 (2 * π), F c θ τ ≤ 2 * B
    rw [integral_const_mul, hFubini c hc]
    have hle : ∫ θ in Icc 0 (2 * π), ∫ τ in Icc 0 T, F c θ τ ≤ ∫ θ in Icc 0 (2 * π), B :=
      integral_mono_of_nonneg (Eventually.of_forall fun θ =>
        setIntegral_nonneg measurableSet_Icc fun τ _ => norm_nonneg _)
        (integrable_const _) ((ae_restrict_iff' measurableSet_Icc).mpr
          (Eventually.of_forall fun θ hθ => hinner c hc θ hθ))
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by positivity), sub_zero,
      smul_eq_mul] at hle
    calc 1 / π * ∫ θ in Icc 0 (2 * π), ∫ τ in Icc 0 T, F c θ τ ≤ 1 / π * (2 * π * B) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * B := by field_simp
  -- the arithmetic
  have htl0 := tl_nonneg σa N
  have hfinal : J * (2 * B) ≤ η * (ε * T) :=
    arith hJ0 hη hε hT0 hTH hC₁0 htl0 hN hTC
  -- conclude
  have hreal : volume.real ({τ | η ≤ h τ} ∩ Icc 0 T) ≤ ε * T := by
    have := hmark.trans (hint_h.trans hfinal)
    exact le_of_mul_le_mul_left this hη
  calc volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∃ s ∈ K, η ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖}
      ≤ volume ({τ | η ≤ h τ} ∩ Icc 0 T) := measure_mono hsub
    _ = ENNReal.ofReal (volume.real ({τ | η ≤ h τ} ∩ Icc 0 T)) := by
        rw [measureReal_def, ENNReal.ofReal_toReal]
        exact ((measure_mono Set.inter_subset_right).trans_lt measure_Icc_lt_top).ne
    _ ≤ ENNReal.ofReal (ε * T) := ENNReal.ofReal_le_ofReal hreal

end LeanClassics.BohrMean
