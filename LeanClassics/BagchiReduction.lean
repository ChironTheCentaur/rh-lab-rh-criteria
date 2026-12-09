/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BagchiReduction.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.WeylDirichlet
import LeanClassics.BohrApprox
import LeanClassics.BohrRecurrence

/-!
# Bagchi's argument from the finite-`N` limit law to recurrence and universality

`universal_of_support`: let `K` be a compact subset of the strip `1/2 < Re s < 1` and let `f` be
continuous on `K`. Suppose the random Dirichlet polynomial `D_N(·, x)` (`WeylDirichlet.DT`) comes
`ε`-close to `f` on `K` with Haar probability at least `c(ε) > 0`, for all large `N` (`c` independent of
`N`). Then the shifts `ζ(· + iτ)` come `ε`-close to `f` on `K` for a set of `τ` of positive lower
density.

With `f = ζ|_K` this gives Bagchi's strong recurrence (`stronglyRecurrent_of_zetaSupport`); with `f`
zero-free it is the Voronin universality step. What remains for Bagchi's converse
`Θ ≤ b ⇒ strong recurrence` is exactly the hypothesis `ZetaSupport b` — the support/denseness half
of Bagchi's theorem together with the passage `N → ∞` — which is NOT proved here.

Proof. `lower_density_D`: for fixed `N`, apply `WeylDirichlet.limit_D` to the continuous
`φ(g) = max(0, 1 − ‖g − f‖/δ)`, which lies below the indicator of the open `δ`-ball and above
`1/2` on the closed `δ/2`-ball; so the `τ ∈ [0, T]` with `D_N(· + iτ)` within `δ` of `f` have measure
`≥ (c/4) T` eventually. Then `BohrMean.approx_in_measure` removes the `τ` where `ζ` and `D_N` differ by
`≥ ε/2` somewhere on `K`, a set of measure `≤ (c/8) T` for a suitable large `N`.
-/

open Complex Real Set Filter Topology MeasureTheory UnitAddTorus

noncomputable section

namespace LeanClassics.BagchiReduction

open LeanClassics.WeylPrimes LeanClassics.WeylDirichlet LeanClassics.BohrMean
  LeanClassics.BagchiRecurrence

/-- The cut-off `φ(g) = max(0, 1 − ‖g − F‖/δ)`. -/
def φ {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) (δ : ℝ) (g : C(K, ℂ)) : ℝ :=
  max 0 (1 - ‖g - F‖ / δ)

lemma continuous_φ {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) (δ : ℝ) : Continuous (φ F δ) := by
  unfold φ; fun_prop

lemma φ_nonneg {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) (δ : ℝ) (g : C(K, ℂ)) :
    0 ≤ φ F δ g := le_max_left _ _

lemma φ_le_indicator {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (g : C(K, ℂ)) : φ F δ g ≤ {g : C(K, ℂ) | ‖g - F‖ < δ}.indicator 1 g := by
  by_cases h : ‖g - F‖ < δ
  · rw [Set.indicator_of_mem (show g ∈ {g : C(K, ℂ) | ‖g - F‖ < δ} from h), Pi.one_apply]
    refine max_le zero_le_one ?_
    have : 0 ≤ ‖g - F‖ / δ := by positivity
    linarith
  · rw [Set.indicator_of_notMem (show g ∉ {g : C(K, ℂ) | ‖g - F‖ < δ} from h)]
    refine max_le le_rfl ?_
    rw [sub_nonpos, le_div_iff₀ hδ, one_mul]
    exact not_lt.mp h

lemma half_indicator_le_φ {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (g : C(K, ℂ)) : {g : C(K, ℂ) | ‖g - F‖ ≤ δ / 2}.indicator (fun _ => (1 / 2 : ℝ)) g ≤
      φ F δ g := by
  by_cases h : ‖g - F‖ ≤ δ / 2
  · rw [Set.indicator_of_mem (show g ∈ {g : C(K, ℂ) | ‖g - F‖ ≤ δ / 2} from h)]
    refine le_max_of_le_right ?_
    have : ‖g - F‖ / δ ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
    linarith
  · rw [Set.indicator_of_notMem (show g ∉ {g : C(K, ℂ) | ‖g - F‖ ≤ δ / 2} from h)]; exact φ_nonneg F δ g

lemma continuous_shift (N : ℕ) (K : Set ℂ) : Continuous (shift N K) := by
  have e : shift N K = DT N K ∘ ang (primesLe N) := funext fun τ => (DT_ang N K τ).symm
  rw [e]
  exact (continuous_DT N K).comp (continuous_ang _)

/-- **Fixed `N`: positive Haar probability near `F` gives positive lower density of shifts near
`F`.** If `D_N(·, x)` is within `δ/2` of `F` on `K` with Haar probability `≥ c > 0`, then eventually
the `τ ∈ [0, T]` with `D_N(· + iτ)` within `δ` of `F` on `K` have measure `≥ (c/4) T`. -/
theorem lower_density_D {K : Set ℂ} [CompactSpace K] (F : C(K, ℂ)) (N : ℕ) {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c)
    (hsupp : ENNReal.ofReal c ≤
      haarTorus (primesLe N) {x | ∀ s : K, ‖DT N K x s - F s‖ ≤ δ / 2}) :
    ∀ᶠ T in atTop, ENNReal.ofReal (c / 4 * T) ≤
      volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s : K, ‖D N ((s : ℂ) + τ * I) - F s‖ < δ} := by
  set μ := haarTorus (primesLe N)
  have hΦ : Continuous fun g : C(K, ℂ) => (φ F δ g : ℂ) :=
    continuous_ofReal.comp (continuous_φ F δ)
  have h := (Complex.continuous_re.tendsto _).comp (limit_D N K _ hΦ)
  -- the real form of the limit
  have hint : ∀ T : ℝ, ∫ τ in (0 : ℝ)..T, (φ F δ (shift N K τ) : ℂ) =
      ((∫ τ in (0 : ℝ)..T, φ F δ (shift N K τ) : ℝ) : ℂ) := fun T =>
    intervalIntegral.integral_ofReal
  rw [show (∫ x, (φ F δ (DT N K x) : ℂ) ∂μ) = ((∫ x, φ F δ (DT N K x) ∂μ : ℝ) : ℂ) from
    integral_ofReal] at h
  simp only [Function.comp_def, hint, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.ofReal_re] at h
  -- the Haar mean is at least c / 2
  set S := {x : UnitAddTorus (primesLe N) | ∀ s : K, ‖DT N K x s - F s‖ ≤ δ / 2}
  have hS : S = DT N K ⁻¹' {g : C(K, ℂ) | ‖g - F‖ ≤ δ / 2} := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage]
    rw [ContinuousMap.norm_le _ (by positivity)]
    rfl
  have hSm : MeasurableSet S := by
    rw [hS]
    exact (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
      continuous_const |>.preimage (continuous_DT N K)).measurableSet
  have hcS : c ≤ μ.real S :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hsupp
  have hφint : Integrable (fun x => φ F δ (DT N K x)) μ := by
    refine Integrable.of_bound ((continuous_φ F δ).comp (continuous_DT N K)).aestronglyMeasurable
      1 (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (φ_nonneg _ _ _)]
    exact (φ_le_indicator F hδ _).trans (Set.indicator_le_self' (fun _ _ => zero_le_one) _)
  have hL : c / 2 ≤ ∫ x, φ F δ (DT N K x) ∂μ := by
    have hmono : ∫ x, S.indicator (fun _ => (1 / 2 : ℝ)) x ∂μ ≤ ∫ x, φ F δ (DT N K x) ∂μ := by
      refine integral_mono ((integrable_const _).indicator hSm) hφint fun x => ?_
      have := half_indicator_le_φ F hδ (DT N K x)
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        rw [Set.indicator_of_mem (show DT N K x ∈ {g : C(K, ℂ) | ‖g - F‖ ≤ δ / 2} by
          rw [hS] at hx; exact hx)] at this
        exact this
      · rw [Set.indicator_of_notMem hx]; exact φ_nonneg _ _ _
    rw [integral_indicator_const _ hSm, smul_eq_mul] at hmono
    linarith
  -- eventually the time mean exceeds c / 4
  filter_upwards [h.eventually (lt_mem_nhds (show c / 4 < ∫ x, φ F δ (DT N K x) ∂μ by linarith)),
    eventually_gt_atTop (0 : ℝ)] with T hT hT0
  set A := {τ : ℝ | ‖shift N K τ - F‖ < δ}
  have hAo : IsOpen A :=
    isOpen_lt (continuous_norm.comp ((continuous_shift N K).sub continuous_const))
      continuous_const
  have hfin : volume (A ∩ Ioc 0 T) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hup : ∫ τ in (0 : ℝ)..T, φ F δ (shift N K τ) ≤ volume.real (A ∩ Ioc 0 T) := by
    rw [intervalIntegral.integral_of_le hT0.le]
    have hcont : Continuous fun τ => φ F δ (shift N K τ) :=
      (continuous_φ F δ).comp (continuous_shift N K)
    calc ∫ τ in Ioc 0 T, φ F δ (shift N K τ)
        ≤ ∫ τ in Ioc 0 T, A.indicator (fun _ => (1 : ℝ)) τ := by
          refine setIntegral_mono_on ((hcont.integrableOn_Icc (a := 0) (b := T)).mono_set
            Ioc_subset_Icc_self) ?_ measurableSet_Ioc fun τ _ => ?_
          · exact (integrable_indicator_iff hAo.measurableSet).mpr
              (integrableOn_const (by simpa [Measure.restrict_apply hAo.measurableSet] using hfin))
          · have := φ_le_indicator F hδ (shift N K τ)
            by_cases hτ : τ ∈ A
            · rw [Set.indicator_of_mem hτ]
              rw [Set.indicator_of_mem (show shift N K τ ∈ {g : C(K, ℂ) | ‖g - F‖ < δ} from hτ)]
                at this
              exact this
            · rw [Set.indicator_of_notMem hτ]
              rw [Set.indicator_of_notMem (show shift N K τ ∉ {g : C(K, ℂ) | ‖g - F‖ < δ} from hτ)]
                at this
              exact this
      _ = volume.real (A ∩ Ioc 0 T) := by
          rw [integral_indicator_const _ hAo.measurableSet, smul_eq_mul, mul_one,
            measureReal_restrict_apply hAo.measurableSet]
  have hv : c / 4 * T ≤ volume.real (A ∩ Ioc 0 T) := by
    have := hT
    rw [lt_inv_mul_iff₀ hT0] at this
    linarith
  have hsub : A ∩ Ioc 0 T ⊆
      {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s : K, ‖D N ((s : ℂ) + τ * I) - F s‖ < δ} := by
    rintro τ ⟨hτA, hτ⟩
    refine ⟨Ioc_subset_Icc_self hτ, fun s => ?_⟩
    have := ((ContinuousMap.norm_lt_iff _ hδ).mp hτA) s
    simpa [shift] using this
  calc ENNReal.ofReal (c / 4 * T) ≤ ENNReal.ofReal (volume.real (A ∩ Ioc 0 T)) :=
        ENNReal.ofReal_le_ofReal hv
    _ = volume (A ∩ Ioc 0 T) := by rw [measureReal_def, ENNReal.ofReal_toReal hfin]
    _ ≤ _ := measure_mono hsub

/-- **From the finite-`N` support to universality on the strip.** `K` compact in `1/2 < Re s < 1`,
`f` continuous on `K`; if for every `ε > 0` the random Dirichlet polynomial `D_N(·, x)` is within `ε`
of `f` on `K` with Haar probability `≥ c(ε) > 0` for all large `N`, then for every `ε > 0` the
`τ ∈ [0, T]` with `|ζ(s + iτ) − f(s)| < ε` on `K` have measure `≥ c'T` for all large `T`. -/
theorem universal_of_support {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ {s | 1 / 2 < s.re ∧ s.re < 1}) {f : ℂ → ℂ} (hf : ContinuousOn f K)
    (hsupp : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ENNReal.ofReal c ≤
      haarTorus (primesLe N) {x | ∀ s : K, ‖DT N K x s - f s‖ ≤ ε}) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤
      volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s ∈ K, ‖riemannZeta (s + τ * I) - f s‖ < ε} := by
  intro ε hε
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : C(K, ℂ) := ⟨K.domRestrict f, hf.domRestrict⟩
  obtain ⟨c, hc, hN1⟩ := hsupp (ε / 2 / 2) (by positivity)
  obtain ⟨N, hN, hN2⟩ := (hN1.and (approx_in_measure hK hKs (η := ε / 2) (ε := c / 8)
    (by positivity) (by positivity))).exists
  refine ⟨c / 8, by positivity, ?_⟩
  filter_upwards [lower_density_D F N (δ := ε / 2) (by positivity) hc hN, hN2] with T hG hB
  set G := {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s : K, ‖D N ((s : ℂ) + τ * I) - F s‖ < ε / 2}
  set B := {τ : ℝ | τ ∈ Icc 0 T ∧ ∃ s ∈ K,
    ε / 2 ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖}
  have hsub : G \ B ⊆
      {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ s ∈ K, ‖riemannZeta (s + τ * I) - f s‖ < ε} := by
    rintro τ ⟨⟨hτ, hGτ⟩, hBτ⟩
    refine ⟨hτ, fun s hs => ?_⟩
    have h1 : ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖ < ε / 2 := by
      by_contra hcon
      exact hBτ ⟨hτ, s, hs, not_lt.mp hcon⟩
    have h2 := hGτ ⟨s, hs⟩
    simp only [F] at h2
    calc ‖riemannZeta (s + τ * I) - f s‖
        ≤ ‖riemannZeta (s + τ * I) - D N (s + τ * I)‖ + ‖D N (s + τ * I) - f s‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := by ring
  calc ENNReal.ofReal (c / 8 * T)
      = ENNReal.ofReal (c / 4 * T) - ENNReal.ofReal (c / 8 * T) := by
        rcases le_or_gt T 0 with hT | hT
        · rw [ENNReal.ofReal_of_nonpos (by nlinarith), ENNReal.ofReal_of_nonpos (by nlinarith),
            tsub_zero]
        · rw [← ENNReal.ofReal_sub _ (by positivity)]; congr 1; ring
    _ ≤ volume G - volume B := tsub_le_tsub hG hB
    _ ≤ volume (G \ B) := le_measure_sdiff
    _ ≤ _ := measure_mono hsub

/-- **The remaining gap of Bagchi's converse, as one hypothesis.** `ZetaSupport b`: for every compact
`K` in `b < Re s < 1` and `ε > 0`, the random Dirichlet polynomial `D_N(·, x)` is within `ε` of `ζ` on
`K` with Haar probability bounded below by some `c > 0` for all large `N`. (Bagchi: this follows from
`Θ ≤ b` via the limit theorem in `H(D)` and the denseness lemma; NOT proved here.) -/
def ZetaSupport (b : ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ {s | b < s.re ∧ s.re < 1} → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ENNReal.ofReal c ≤
      haarTorus (primesLe N) {x | ∀ s : K, ‖DT N K x s - riemannZeta s‖ ≤ ε}

/-- **`ZetaSupport b` ⇒ Bagchi's strong recurrence on `b < Re s < 1`** (`b ≥ 1/2`). -/
theorem stronglyRecurrent_of_zetaSupport {b : ℝ} (hb : 1 / 2 ≤ b) (h : ZetaSupport b) :
    StronglyRecurrent b := by
  intro K hK hKs ε hε
  have hKs' : K ⊆ {s | 1 / 2 < s.re ∧ s.re < 1} := fun s hs =>
    ⟨lt_of_le_of_lt hb (hKs hs).1, (hKs hs).2⟩
  have hf : ContinuousOn riemannZeta K := fun s hs =>
    (differentiableAt_riemannZeta fun h1 => by
      have := (hKs hs).2; rw [h1] at this; simp at this).continuousAt.continuousWithinAt
  exact universal_of_support hK hKs' hf (h K hK hKs) ε hε

end LeanClassics.BagchiReduction
