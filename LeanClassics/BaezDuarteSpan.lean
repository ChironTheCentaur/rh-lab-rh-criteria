/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BaezDuarteSpan.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Báez-Duarte's criterion (2003) in its Hilbert-space form: with ρ_k(x) = {1/(kx)} and χ = 1_{(0,1]},
RH holds iff χ is an L²(0, ∞) limit of finite combinations ∑ c_k ρ_k, k ≥ 1 (integer dilations
only, no side condition on the c_k). The sequence form RH ⇔ c_k = O(k^{−3/4+ε}) is in
`BaezDuarte.lean`.

Proof, through Nyman's L²(0, 1) criterion (`Nyman.lean`, `NymanConverse.lean`). Write
f = ∑_{k<n} c_k ρ_{k+1} and A = ∑ c_k/(k+1). For x > 1 every 1/((k+1)x) lies in (0, 1), so
f(x) = A/x there, and
  ∫₀^∞ |χ − f|² = ∫₀¹ |1 − f|² + |A|²   (`integral_split`).
* RH ⇒ the approximation: `Converse.nyman_integer_of_riemannHypothesis` gives c with θ_k = 1/(k+1)
  and A = 0, so the two integrals coincide.
* The approximation ⇒ RH: if ∫₀^∞ |χ − f|² < η then |A|² < η, and adding −A·{1/x} (θ = 1) gives a
  Nyman function (∑ c'_k θ'_k = 0) with ∫₀¹ |1 − f'|² ≤ 2∫₀¹ |1 − f|² + 2|A|² < 2η;
  `Nyman.riemannHypothesis_of_nyman` gives RH.
The error χ − f is in L²(0, ∞) for every c (`memLp_err`), so the integrals are honest L² norms.
`riemannHypothesis_iff_mem_closure_span` restates the criterion as membership of χ in the closed
linear span of {ρ_k : k ≥ 1} in `Lp ℂ 2 (volume.restrict (Ioi 0))`.
-/
import LeanClassics.NymanConverse

open Complex Real Set Filter MeasureTheory

noncomputable section

namespace LeanClassics.BaezDuarteSpan

/-- Báez-Duarte's `ρ_k(x) = {1/(kx)}`. -/
def rho (k : ℕ) (x : ℝ) : ℝ := Int.fract (1 / ((k : ℝ) * x))

/-- `χ = 1_{(0,1]}`. -/
def chi : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator 1

/-- The error `χ − ∑_{k<n} c_k ρ_{k+1}`. -/
def err {n : ℕ} (c : Fin n → ℂ) (x : ℝ) : ℂ :=
  chi x - ∑ k : Fin n, c k * (rho ((k : ℕ) + 1) x : ℂ)

/-- `A = ∑_{k<n} c_k/(k+1)`, the coefficient of `1/x` in `∑ c_k ρ_{k+1}(x)` for `x > 1`. -/
def A {n : ℕ} (c : Fin n → ℂ) : ℂ := ∑ k : Fin n, c k * ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)

lemma rho_succ_eq (k : ℕ) (x : ℝ) : rho (k + 1) x = Int.fract ((1 / ((k : ℝ) + 1)) / x) := by
  simp only [rho, Nat.cast_add, Nat.cast_one, div_div]

lemma rho_succ_of_one_lt (k : ℕ) {x : ℝ} (hx : 1 < x) :
    rho (k + 1) x = (1 / ((k : ℝ) + 1)) / x := by
  rw [rho_succ_eq, Int.fract_eq_self]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  calc 1 / ((k : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hk
    _ < x := hx

lemma measurable_rho (k : ℕ) : Measurable (rho k) :=
  measurable_fract.comp (measurable_const.div (measurable_const.mul measurable_id))

lemma measurable_chi : Measurable chi :=
  measurable_one.indicator measurableSet_Ioc

lemma measurable_err {n : ℕ} (c : Fin n → ℂ) : Measurable (err c) :=
  measurable_chi.sub (Finset.measurable_fun_sum _ fun _ _ =>
    measurable_const.mul (Complex.measurable_ofReal.comp (measurable_rho _)))

lemma norm_chi_le (x : ℝ) : ‖chi x‖ ≤ 1 :=
  (norm_indicator_le_norm_self _ _).trans (by simp)

lemma norm_err_le {n : ℕ} (c : Fin n → ℂ) (x : ℝ) : ‖err c x‖ ≤ 1 + ∑ k, ‖c k‖ := by
  refine (norm_sub_le _ _).trans (add_le_add (norm_chi_le x) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)

lemma err_of_mem {n : ℕ} (c : Fin n → ℂ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    err c x = 1 - ∑ k : Fin n, c k * ((Int.fract ((1 / ((k : ℝ) + 1)) / x) : ℝ) : ℂ) := by
  simp only [err, chi, indicator_of_mem hx, Pi.one_apply, rho_succ_eq]

lemma err_of_one_lt {n : ℕ} (c : Fin n → ℂ) {x : ℝ} (hx : 1 < x) :
    err c x = -A c * ((x : ℂ))⁻¹ := by
  have hx' : x ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.2]
  simp only [err, chi, indicator_of_notMem hx', zero_sub, rho_succ_of_one_lt _ hx, A, neg_mul,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

lemma norm_sq_err_of_one_lt {n : ℕ} (c : Fin n → ℂ) {x : ℝ} (hx : 1 < x) :
    ‖err c x‖ ^ 2 = ‖A c‖ ^ 2 * x ^ (-2 : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [err_of_one_lt c hx, norm_mul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hx0.le, mul_pow, Real.rpow_neg hx0.le, Real.rpow_two, inv_pow]

lemma integrableOn_Ioc {n : ℕ} (c : Fin n → ℂ) :
    IntegrableOn (fun x => ‖err c x‖ ^ 2) (Ioc (0 : ℝ) 1) := by
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
    ((measurable_err c).norm.pow_const 2).aestronglyMeasurable (M := (1 + ∑ k, ‖c k‖) ^ 2) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_err_le c x) 2

lemma integrableOn_Ioi_one {n : ℕ} (c : Fin n → ℂ) :
    IntegrableOn (fun x => ‖err c x‖ ^ 2) (Ioi (1 : ℝ)) :=
  IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
    one_pos).const_mul (‖A c‖ ^ 2)) (fun x hx => (norm_sq_err_of_one_lt c hx).symm) measurableSet_Ioi

lemma integrableOn_Ioi {n : ℕ} (c : Fin n → ℂ) :
    IntegrableOn (fun x => ‖err c x‖ ^ 2) (Ioi (0 : ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact (integrableOn_Ioc c).union (integrableOn_Ioi_one c)

/-- The error `χ − ∑ c_k ρ_{k+1}` is in `L²(0, ∞)` for every choice of coefficients. -/
theorem memLp_err {n : ℕ} (c : Fin n → ℂ) : MemLp (err c) 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_two_iff_integrable_sq_norm (measurable_err c).aestronglyMeasurable).2 (integrableOn_Ioi c)

/-- `∫₀^∞ |χ − ∑ c_k ρ_{k+1}|² = ∫₀¹ |1 − ∑ c_k {θ_k/x}|² + |A|²`, `θ_k = 1/(k+1)`. -/
theorem integral_split {n : ℕ} (c : Fin n → ℂ) :
    ∫ x in Ioi (0 : ℝ), ‖err c x‖ ^ 2 = (∫ x in Ioc (0 : ℝ) 1, ‖err c x‖ ^ 2) + ‖A c‖ ^ 2 := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi_same) measurableSet_Ioi (integrableOn_Ioc c)
      (integrableOn_Ioi_one c),
    setIntegral_congr_fun measurableSet_Ioi fun x hx => norm_sq_err_of_one_lt c hx,
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

/-- **Báez-Duarte (2003), necessary direction.** Under RH, `χ = 1_{(0,1]}` is an `L²(0, ∞)` limit
of finite combinations of `ρ_k(x) = {1/(kx)}`, `k ≥ 1`. -/
theorem baezDuarte_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
      ∫ x in Ioi (0 : ℝ), ‖chi x - ∑ k : Fin n, c k * (rho ((k : ℕ) + 1) x : ℂ)‖ ^ 2 < η := by
  intro η hη
  obtain ⟨n, c, hsum, hint⟩ := Nyman.Converse.nyman_integer_of_riemannHypothesis hRH η hη
  refine ⟨n, c, ?_⟩
  have hA : A c = 0 := hsum
  change ∫ x in Ioi (0 : ℝ), ‖err c x‖ ^ 2 < η
  rw [integral_split, hA, norm_zero, zero_pow two_ne_zero, add_zero,
    setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [err_of_mem c hx]]
  exact hint

/-- **Báez-Duarte (2003), sufficient direction.** If `χ = 1_{(0,1]}` is an `L²(0, ∞)` limit of
finite combinations of `ρ_k(x) = {1/(kx)}`, `k ≥ 1`, then RH holds. -/
theorem riemannHypothesis_of_baezDuarte
    (h : ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
      ∫ x in Ioi (0 : ℝ), ‖chi x - ∑ k : Fin n, c k * (rho ((k : ℕ) + 1) x : ℂ)‖ ^ 2 < η) :
    RiemannHypothesis := by
  refine Nyman.riemannHypothesis_of_nyman fun ε hε => ?_
  obtain ⟨n, c, hc⟩ := h (ε / 4) (by positivity)
  change ∫ x in Ioi (0 : ℝ), ‖err c x‖ ^ 2 < ε / 4 at hc
  rw [integral_split] at hc
  set I := ∫ x in Ioc (0 : ℝ) 1, ‖err c x‖ ^ 2 with hI
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioc fun x _ => by positivity
  set θ : Fin (n + 1) → ℝ := Fin.snoc (fun k : Fin n => 1 / ((k : ℝ) + 1)) 1 with hθ
  set c' : Fin (n + 1) → ℂ := Fin.snoc c (-A c) with hc'
  refine ⟨n + 1, c', θ, fun k => ?_, ?_, ?_⟩
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [hθ]
    · simp only [hθ, Fin.snoc_castSucc]
      have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]
      exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact hk⟩
  · rw [Fin.sum_univ_castSucc]
    simp only [hθ, hc', Fin.snoc_castSucc, Fin.snoc_last, Complex.ofReal_one, mul_one]
    simp only [A]
    ring
  · have hpt : ∀ x ∈ Ioc (0 : ℝ) 1,
        ‖1 - ∑ k, c' k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2 ≤
          2 * ‖err c x‖ ^ 2 + 2 * ‖A c‖ ^ 2 := by
      intro x hx
      have e : 1 - ∑ k, c' k * ((Int.fract (θ k / x) : ℝ) : ℂ) =
          err c x + A c * ((Int.fract (1 / x) : ℝ) : ℂ) := by
        rw [Fin.sum_univ_castSucc, err_of_mem c hx]
        simp only [hθ, hc', Fin.snoc_castSucc, Fin.snoc_last]
        ring
      rw [e]
      have h1 : ‖A c * ((Int.fract (1 / x) : ℝ) : ℂ)‖ ≤ ‖A c‖ := by
        rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Nyman.norm_fract_le _)
      have h2 := norm_add_le (err c x) (A c * ((Int.fract (1 / x) : ℝ) : ℂ))
      have h3 : 0 ≤ ‖err c x + A c * ((Int.fract (1 / x) : ℝ) : ℂ)‖ := norm_nonneg _
      nlinarith [norm_nonneg (err c x), norm_nonneg (A c),
        norm_nonneg (A c * ((Int.fract (1 / x) : ℝ) : ℂ)),
        sq_nonneg (‖err c x‖ - ‖A c * ((Int.fract (1 / x) : ℝ) : ℂ)‖)]
    have hbint : IntegrableOn (fun x => 2 * ‖err c x‖ ^ 2 + 2 * ‖A c‖ ^ 2) (Ioc (0 : ℝ) 1) :=
      ((integrableOn_Ioc c).const_mul 2).add (integrableOn_const measure_Ioc_lt_top.ne)
    have hval : ∫ x in Ioc (0 : ℝ) 1, (2 * ‖err c x‖ ^ 2 + 2 * ‖A c‖ ^ 2) =
        2 * I + 2 * ‖A c‖ ^ 2 := by
      rw [integral_add ((integrableOn_Ioc c).const_mul 2)
        (integrableOn_const measure_Ioc_lt_top.ne), integral_const_mul, setIntegral_const]
      simp [hI]
    calc ∫ x in Ioc (0 : ℝ) 1, ‖1 - ∑ k, c' k * ((Int.fract (θ k / x) : ℝ) : ℂ)‖ ^ 2
        ≤ ∫ x in Ioc (0 : ℝ) 1, (2 * ‖err c x‖ ^ 2 + 2 * ‖A c‖ ^ 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hbint
            ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hpt))
      _ = 2 * I + 2 * ‖A c‖ ^ 2 := hval
      _ < ε := by nlinarith [norm_nonneg (A c)]

/-- **Báez-Duarte's criterion (2003)**: RH holds iff `χ = 1_{(0,1]}` is an `L²(0, ∞)` limit of
finite combinations `∑_{k<n} c_k ρ_{k+1}` of `ρ_k(x) = {1/(kx)}`. -/
theorem riemannHypothesis_iff_baezDuarte :
    RiemannHypothesis ↔ ∀ η : ℝ, 0 < η → ∃ (n : ℕ) (c : Fin n → ℂ),
      ∫ x in Ioi (0 : ℝ), ‖chi x - ∑ k : Fin n, c k * (rho ((k : ℕ) + 1) x : ℂ)‖ ^ 2 < η :=
  ⟨baezDuarte_of_riemannHypothesis, riemannHypothesis_of_baezDuarte⟩

/-! ### The closed-span form in `L²(0, ∞)` -/

lemma err_elim0 : err (Fin.elim0 : Fin 0 → ℂ) = chi := by
  funext x; simp [err]

lemma memLp_chi : MemLp chi 2 (volume.restrict (Ioi (0 : ℝ))) := by
  simpa [err_elim0] using memLp_err (Fin.elim0 : Fin 0 → ℂ)

lemma memLp_rho (k : ℕ) :
    MemLp (fun x => (rho (k + 1) x : ℂ)) 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have h : (fun x => (rho (k + 1) x : ℂ)) =
      fun x => chi x - err (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℂ) x := by
    funext x; simp [err, Pi.single_apply]
  rw [h]
  exact memLp_chi.sub (memLp_err _)

/-- `χ = 1_{(0,1]}` in `L²(0, ∞)`. -/
def chiL : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) := memLp_chi.toLp chi

/-- `ρ_{k+1}` in `L²(0, ∞)` (`rhoL 0 = ρ_1`, `rhoL 1 = ρ_2`, …). -/
def rhoL (k : ℕ) : Lp ℂ 2 (volume.restrict (Ioi (0 : ℝ))) := (memLp_rho k).toLp _

lemma norm_sq_Lp_eq {μ : Measure ℝ} (F : Lp ℂ 2 μ) : ‖F‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner F F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

lemma coeFn_comb {n : ℕ} (c : Fin n → ℂ) :
    ⇑(chiL - ∑ k : Fin n, c k • rhoL k) =ᵐ[volume.restrict (Ioi (0 : ℝ))] err c := by
  have hk : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))),
      ∀ k : Fin n, (c k • rhoL k) x = c k * (rho ((k : ℕ) + 1) x : ℂ) :=
    ae_all_iff.2 fun k => by
      filter_upwards [Lp.coeFn_smul (c k) (rhoL k), (memLp_rho k).coeFn_toLp] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul]
      exact congrArg (c k * ·) h2
  filter_upwards [Lp.coeFn_sub chiL (∑ k : Fin n, c k • rhoL k),
    Lp.coeFn_fun_finsetSum Finset.univ (fun k : Fin n => c k • rhoL k), memLp_chi.coeFn_toLp, hk]
    with x h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2]
  simp only [err]
  rw [show chiL x = chi x from h3]
  simp only [h4]

/-- `‖χ − ∑ c_k ρ_{k+1}‖²_{L²(0,∞)} = ∫₀^∞ |χ − ∑ c_k ρ_{k+1}|²`. -/
theorem norm_sq_comb {n : ℕ} (c : Fin n → ℂ) :
    ‖chiL - ∑ k : Fin n, c k • rhoL k‖ ^ 2 = ∫ x in Ioi (0 : ℝ), ‖err c x‖ ^ 2 := by
  rw [norm_sq_Lp_eq]
  exact integral_congr_ae (by filter_upwards [coeFn_comb c] with x hx; rw [hx])

/-- **Báez-Duarte's criterion (2003), Hilbert-space form**: RH holds iff `χ = 1_{(0,1]}` lies in
the closed linear span of `{ρ_k : k ≥ 1}`, `ρ_k(x) = {1/(kx)}`, in `L²(0, ∞)`. -/
theorem riemannHypothesis_iff_mem_closure_span :
    RiemannHypothesis ↔ chiL ∈ (Submodule.span ℂ (Set.range rhoL)).topologicalClosure := by
  rw [riemannHypothesis_iff_baezDuarte, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨n, c, hc⟩ := h (ε ^ 2) (by positivity)
    refine ⟨∑ k : Fin n, c k • rhoL k,
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
    change ∫ x in Ioi (0 : ℝ), ‖err c x‖ ^ 2 < ε ^ 2 at hc
    rw [← norm_sq_comb] at hc
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hc
  · intro h η hη
    obtain ⟨y, hy, hd⟩ := h (Real.sqrt η) (Real.sqrt_pos.2 hη)
    obtain ⟨d, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
    obtain ⟨n, hn⟩ : ∃ n, ∀ i ∈ d.support, i < n :=
      ⟨d.support.sup id + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)⟩
    refine ⟨n, fun k => d k, ?_⟩
    have hsum : (d.sum fun i a => a • rhoL i) = ∑ k : Fin n, d k • rhoL k := by
      rw [Finsupp.sum, Fin.sum_univ_eq_sum_range (fun i => d i • rhoL i) n]
      exact Finset.sum_subset (fun i hi => Finset.mem_range.2 (hn i hi))
        (fun i _ hi => by simp [Finsupp.notMem_support_iff.1 hi])
    rw [hsum, dist_eq_norm] at hd
    change ∫ x in Ioi (0 : ℝ), ‖err (fun k : Fin n => d k) x‖ ^ 2 < η
    rw [← norm_sq_comb]
    exact (Real.lt_sqrt (norm_nonneg _)).1 hd

end LeanClassics.BaezDuarteSpan
