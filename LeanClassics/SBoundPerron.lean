/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/SBoundPerron.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import Mathlib.Analysis.MellinInversion
import Mathlib.NumberTheory.LSeries.Basic

/-!
# Perron integrals with the kernel `x^w / w²`

For `c > 0` and `x > 0`,

  `(1/2π) ∫ x^{c+iv} / (c+iv)² dv = max (log x) 0`,

and for `x > 1`, `a ≠ 0`, `c + Re a > 0`,

  `(1/2π) ∫ x^{c+iv} / ((c+iv)² (c+iv+a)) dv = log x / a − 1/a² + x^{−a}/a²`.

Both are Mellin inversion (Mathlib's `mellinInv_mellin_eq`) for the functions `G(t/x)` with
`G(t) = 1_{(0,1]}(t) (−log t)` and `G(t) = 1_{(0,1]}(t) (−log t / a − 1/a² + t^a/a²)`, whose Mellin
transforms are `1/w²` and `1/(w²(w+a))`. The first is the Perron formula behind
`∑_{n ≤ x} Λ(n) n^{−s} log(x/n)` (Montgomery–Vaughan, *Multiplicative Number Theory I*, §12.1 and
§13.2); the second is the residue sum `Res_{w=0} + Res_{w=−a}` for one Hadamard term `1/(s+w−β)`.
-/

open Complex Set MeasureTheory Filter Topology Asymptotics

noncomputable section

namespace LeanClassics.SBound

/-- **Perron from a Mellin pair.** If `G` has Mellin transform `M` on the line `Re w = c` and `M` is
integrable there, then `(1/2π) ∫ x^{c+iv} M(c+iv) dv = G(1/x)` wherever `G` is continuous at `1/x`. -/
theorem perron_of_hasMellin {G : ℝ → ℂ} {M : ℂ → ℂ} {c x : ℝ} (hx : 0 < x)
    (hG : ∀ v : ℝ, HasMellin G ((c : ℂ) + v * I) (M ((c : ℂ) + v * I)))
    (hM : Integrable (fun v : ℝ => M ((c : ℂ) + v * I)))
    (hcont : ContinuousAt G x⁻¹) :
    (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, (x : ℂ) ^ ((c : ℂ) + v * I) * M ((c : ℂ) + v * I)
      = G x⁻¹ := by
  set H : ℝ → ℂ := fun t => G (t * x⁻¹) with hH
  have hxi : 0 < x⁻¹ := inv_pos.mpr hx
  have hpow : ∀ w : ℂ, ((x⁻¹ : ℝ) : ℂ) ^ (-w) = (x : ℂ) ^ w := by
    intro w
    have harg : (x : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm
    rw [Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv]
  have hmel : ∀ w : ℂ, mellin H w = (x : ℂ) ^ w * mellin G w := by
    intro w
    rw [hH, mellin_comp_mul_right G w hxi, smul_eq_mul, hpow]
  have hconvG : MellinConvergent G (c : ℂ) := by
    have := (hG 0).1
    simpa using this
  have hconv : MellinConvergent H (c : ℂ) := by
    have h := (MellinConvergent.comp_mul_left (f := G) (s := (c : ℂ)) hxi).mpr hconvG
    simpa [hH, mul_comm] using h
  have hlineH : ∀ v : ℝ, mellin H ((c : ℂ) + v * I) =
      (x : ℂ) ^ ((c : ℂ) + v * I) * M ((c : ℂ) + v * I) := by
    intro v
    rw [hmel, (hG v).2]
  have hcontpow : Continuous (fun v : ℝ => (x : ℂ) ^ ((c : ℂ) + v * I)) := by
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    exact Continuous.const_cpow (by fun_prop) (Or.inl hx0)
  have hvert : VerticalIntegrable (mellin H) c := by
    unfold VerticalIntegrable
    simp_rw [hlineH]
    refine (hM.norm.const_mul (x ^ c)).mono' ?_ ?_
    · exact hcontpow.aestronglyMeasurable.mul hM.aestronglyMeasurable
    · filter_upwards with v
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
      simp
  have hcH : ContinuousAt H 1 := by
    have : ContinuousAt (fun t : ℝ => t * x⁻¹) 1 := by fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => t * x⁻¹) (by simpa using hcont) this
  have key := mellinInv_mellin_eq (c : ℝ) H one_pos hconv hvert hcH
  rw [mellinInv] at key
  simp_rw [Complex.ofReal_one, Complex.one_cpow, one_smul, hlineH] at key
  rw [Complex.real_smul] at key
  simpa [hH] using key

/-! ### Two Mellin pairs -/

/-- Mellin data only depend on `(0, ∞)`. -/
lemma hasMellin_congr {f g : ℝ → ℂ} {s m : ℂ} (h : ∀ t : ℝ, 0 < t → f t = g t)
    (hf : HasMellin f s m) : HasMellin g s m := by
  refine ⟨?_, ?_⟩
  · refine (integrableOn_congr_fun (fun t ht => ?_) measurableSet_Ioi).mp hf.1
    simp only [h t ht]
  · rw [← hf.2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [h t ht]

/-- `1_{(0,1]}`. -/
def ind1 : ℝ → ℂ := (Ioc 0 1).indicator (fun _ => (1 : ℂ))

lemma hasMellin_ind1 {s : ℂ} (hs : 0 < s.re) : HasMellin ind1 s (1 / s) := hasMellin_one_Ioc hs

/-- `Glog t = max (−log t) 0`, which is `1_{(0,1]}(t) (−log t)` on `(0, ∞)`. -/
def Glog (t : ℝ) : ℂ := ((max (-Real.log t) 0 : ℝ) : ℂ)

lemma Glog_eq {t : ℝ} (ht : 0 < t) : Glog t = -(Real.log t • ind1 t) := by
  unfold Glog ind1
  by_cases h1 : t ≤ 1
  · have hl : Real.log t ≤ 0 := Real.log_nonpos ht.le h1
    rw [max_eq_left (by linarith), indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht, h1⟩)]
    simp
  · have h1 : 1 < t := lt_of_not_ge h1
    have hl : 0 < Real.log t := Real.log_pos h1
    rw [max_eq_right (by linarith), indicator_of_notMem (fun h => by linarith [h.2])]
    simp

lemma hasMellin_Glog {s : ℂ} (hs : 0 < s.re) : HasMellin Glog s (1 / s ^ 2) := by
  have hloc : LocallyIntegrableOn ind1 (Ioi 0) := by
    have : Integrable ind1 := by
      unfold ind1
      exact (integrableOn_const (by simp) (by simp)).integrable_indicator measurableSet_Ioc
    exact this.locallyIntegrable.locallyIntegrableOn _
  have htop : ind1 =O[atTop] (· ^ (-(s.re + 1))) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [ind1, indicator_of_notMem (fun h => by linarith [h.2])]
    simp
  have hbot : ind1 =O[𝓝[>] 0] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [neg_zero, Real.rpow_zero, norm_one, mul_one]
    unfold ind1
    by_cases h : t ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem h]; simp
    · rw [indicator_of_notMem h]; simp
  obtain ⟨hconv, hderiv⟩ :=
    mellin_hasDerivAt_of_isBigO_rpow hloc htop (by linarith) hbot hs
  have hev : mellin ind1 =ᶠ[𝓝 s] fun z => z⁻¹ := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z (hz : 0 < z.re)
    rw [(hasMellin_ind1 hz).2, one_div]
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have h2 : HasDerivAt (mellin ind1) (-(s ^ 2)⁻¹) s :=
    (hasDerivAt_inv hs0).congr_of_eventuallyEq hev
  have hval : mellin (fun t => Real.log t • ind1 t) s = -(s ^ 2)⁻¹ := hderiv.unique h2
  have hneg : HasMellin (fun t => -(Real.log t • ind1 t)) s (1 / s ^ 2) := by
    have := hasMellin_const_smul hconv (-1 : ℂ)
    refine ⟨?_, ?_⟩
    · simpa using this.1
    · have h3 := this.2
      simp only [neg_smul, one_smul] at h3
      rw [h3, hval]; ring
  exact hasMellin_congr (fun t ht => (Glog_eq ht).symm) hneg

/-- `Ga a t = 1_{(0,1]}(t) (−log t / a − 1/a² + t^a/a²)` on `(0, ∞)`; its Mellin transform is
`1/(w²(w+a))`. -/
def Ga (a : ℂ) (t : ℝ) : ℂ :=
  Glog t / a - ind1 t / a ^ 2 + (Ioc 0 1).indicator (fun t : ℝ => (t : ℂ) ^ a) t / a ^ 2

lemma hasMellin_Ga {a s : ℂ} (ha : a ≠ 0) (hs : 0 < s.re) (hsa : 0 < s.re + a.re) :
    HasMellin (Ga a) s (1 / (s ^ 2 * (s + a))) := by
  have h1 := hasMellin_Glog hs
  have h2 := hasMellin_ind1 hs
  have h3 := hasMellin_cpow_Ioc a hsa
  have hA := hasMellin_sub (h1.1.div_const a) (h2.1.div_const (a ^ 2))
  have hB := hasMellin_add hA.1 (h3.1.div_const (a ^ 2))
  have hs0 : s ≠ 0 := fun h => by rw [h, Complex.zero_re] at hs; exact lt_irrefl _ hs
  have hsa0 : s + a ≠ 0 := fun h => by
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.zero_re] at this; linarith
  refine ⟨hB.1, ?_⟩
  unfold Ga
  rw [hB.2, hA.2, mellin_div_const, mellin_div_const, mellin_div_const, h1.2, h2.2, h3.2]
  field_simp
  ring

/-! ### The two Perron formulas -/

lemma line_ne_zero {c : ℝ} (hc : 0 < c) (v : ℝ) : (c : ℂ) + v * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma integrable_inv_sq_line {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : ℝ => (1 / (((c : ℂ) + v * I) ^ 2) : ℂ)) := by
  have hint : Integrable (fun v : ℝ => (c ^ 2 + v ^ 2)⁻¹) := by
    have h := (integrable_inv_one_add_sq.comp_div (show c ≠ 0 from hc.ne')).const_mul (c ^ 2)⁻¹
    refine h.congr (Eventually.of_forall fun v => ?_)
    simp only
    field_simp
  refine hint.mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact (Continuous.div continuous_const (by fun_prop)
      (fun v => pow_ne_zero _ (line_ne_zero hc v))).aestronglyMeasurable
  rw [norm_div, norm_one, norm_pow, Complex.norm_add_mul_I]
  rw [Real.sq_sqrt (by positivity), one_div]

/-- **Perron, log kernel**: `(1/2π) ∫ x^{c+iv}/(c+iv)² dv = max(log x, 0)` for `c, x > 0`. -/
theorem perron_log {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, (x : ℂ) ^ ((c : ℂ) + v * I) * (1 / ((c : ℂ) + v * I) ^ 2)
      = ((max (Real.log x) 0 : ℝ) : ℂ) := by
  have h := perron_of_hasMellin (G := Glog) (M := fun w => 1 / w ^ 2) hx
    (fun v => hasMellin_Glog (by simpa using hc)) (integrable_inv_sq_line hc) ?_
  · rw [h, Glog, Real.log_inv, neg_neg]
  · unfold Glog
    have : ContinuousAt (fun t : ℝ => Real.log t) x⁻¹ :=
      Real.continuousAt_log (inv_ne_zero hx.ne')
    exact Complex.continuous_ofReal.continuousAt.comp ((this.neg).max continuousAt_const)

/-- **Perron, one Hadamard term**: for `x > 1`, `a ≠ 0` and `c + Re a > 0`,
`(1/2π) ∫ x^{c+iv}/((c+iv)²(c+iv+a)) dv = log x/a − 1/a² + x^{−a}/a²`. -/
theorem perron_pole {a : ℂ} {c x : ℝ} (hc : 0 < c) (hx : 1 < x) (ha : a ≠ 0)
    (hca : 0 < c + a.re) :
    (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, (x : ℂ) ^ ((c : ℂ) + v * I)
        * (1 / (((c : ℂ) + v * I) ^ 2 * ((c : ℂ) + v * I + a)))
      = (Real.log x : ℂ) / a - 1 / a ^ 2 + (x : ℂ) ^ (-a) / a ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hint : Integrable (fun v : ℝ => 1 / (((c : ℂ) + v * I) ^ 2 * ((c : ℂ) + v * I + a))) := by
    refine ((integrable_inv_sq_line hc).norm.const_mul (c + a.re)⁻¹).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      refine Continuous.div continuous_const (by fun_prop) (fun v => ?_)
      refine mul_ne_zero (pow_ne_zero _ fun h => ?_) fun h => ?_
      · have := congrArg Complex.re h; simp at this; linarith
      · have := congrArg Complex.re h; simp at this; linarith
    · filter_upwards with v
      have hre : c + a.re ≤ ‖(c : ℂ) + v * I + a‖ := by
        have := Complex.re_le_norm ((c : ℂ) + v * I + a)
        simpa using this
      have hpos : 0 < c + a.re := hca
      rw [← one_div_mul_one_div, norm_mul, mul_comm]
      gcongr
      rw [norm_div, norm_one, one_div]
      exact inv_anti₀ hpos hre
  have h := perron_of_hasMellin (G := Ga a) (M := fun w => 1 / (w ^ 2 * (w + a))) hx0
    (fun v => hasMellin_Ga ha (by simpa using hc) (by simpa using hca)) hint ?_
  · rw [h, Ga, Glog, ind1, indicator_of_mem, indicator_of_mem]
    · rw [Real.log_inv, neg_neg, max_eq_left (Real.log_nonneg hx.le)]
      rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg hx0.le]; exact Real.pi_ne_zero.symm), ← Complex.cpow_neg]
    · exact (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ hx.le⟩)
    · exact (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ hx.le⟩)
  · have hlt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    have hpos : 0 < x⁻¹ := inv_pos.mpr hx0
    have hev : (fun t : ℝ => -(Real.log t : ℂ) / a - 1 / a ^ 2 + (t : ℂ) ^ a / a ^ 2)
        =ᶠ[𝓝 x⁻¹] Ga a := by
      filter_upwards [Ioo_mem_nhds hpos hlt] with t ht
      unfold Ga Glog ind1
      rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩),
        indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht.1, ht.2.le⟩),
        max_eq_left (by linarith [Real.log_nonpos ht.1.le ht.2.le])]
      push_cast; ring
    refine ContinuousAt.congr ?_ hev
    have hlog : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) x⁻¹ :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hpos.ne')
    have hcp : ContinuousAt (fun t : ℝ => (t : ℂ) ^ a) x⁻¹ :=
      continuousAt_ofReal_cpow_const _ _ (Or.inr hpos.ne')
    exact ((hlog.neg.div_const a).sub continuousAt_const).add (hcp.div_const _)


/-! ### A countable sum of integrable functions with summable `L¹` norms is integrable -/

lemma integrable_tsum_of_summable {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ}
    (hF : ∀ i, Integrable (F i)) (hs : Summable fun i => ∫ v, ‖F i v‖)
    (hmeas : AEStronglyMeasurable (fun v => ∑' i, F i v)) :
    Integrable (fun v => ∑' i, F i v) := by
  refine ⟨hmeas, ?_⟩
  have hlin : ∀ i, ∫⁻ v, ‖F i v‖ₑ = ‖∫ v, ‖F i v‖‖ₑ := by
    intro i
    dsimp [enorm]
    rw [lintegral_coe_eq_integral _ (hF i).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
      Real.norm_of_nonneg (integral_nonneg (fun v => norm_nonneg (F i v)))]
    simp only [coe_nnnorm]
  have hfin : ∑' i, ∫⁻ v, ‖F i v‖ₑ ≠ ⊤ := by
    rw [funext hlin]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hs.abs
  unfold HasFiniteIntegral
  calc ∫⁻ v, ‖∑' i, F i v‖ₑ ≤ ∫⁻ v, ∑' i, ‖F i v‖ₑ :=
        lintegral_mono fun v => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ v, ‖F i v‖ₑ := lintegral_tsum fun i => (hF i).1.enorm
    _ < ⊤ := lt_top_iff_ne_top.mpr hfin

/-! ### Perron for a Dirichlet series -/

/-- The Perron kernel `x^w / w²` on the line `w = c + iv`. -/
def kern (c x v : ℝ) : ℂ := (x : ℂ) ^ ((c : ℂ) + v * I) * (1 / ((c : ℂ) + v * I) ^ 2)

lemma integrable_kern {c x : ℝ} (hc : 0 < c) (hx : 0 < x) : Integrable (kern c x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  refine ((integrable_inv_sq_line hc).norm.const_mul (x ^ c)).mono' ?_ ?_
  · exact ((Continuous.const_cpow (by fun_prop) (Or.inl hx0)).mul
      (Continuous.div continuous_const (by fun_prop)
        (fun v => pow_ne_zero _ (line_ne_zero hc v)))).aestronglyMeasurable
  · filter_upwards with v
    rw [kern, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
    simp

lemma norm_kern {c x : ℝ} (hx : 0 < x) (v : ℝ) :
    ‖kern c x v‖ = x ^ c * ‖(1 / ((c : ℂ) + v * I) ^ 2 : ℂ)‖ := by
  rw [kern, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
  simp

/-- `term f (s + w) n · x^w/w² = term f s n · (x/n)^w/w²`. -/
lemma term_mul_kern (f : ℕ → ℂ) (s : ℂ) {c x : ℝ} (hx : 0 < x) (n : ℕ) (v : ℝ) :
    LSeries.term f (s + ((c : ℂ) + v * I)) n * kern c x v
      = LSeries.term f s n * kern c (x / n) v := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, kern, kern,
    Complex.cpow_add _ _ hn0]
  have hdiv : (((x / n : ℝ)) : ℂ) ^ ((c : ℂ) + v * I)
      = (x : ℂ) ^ ((c : ℂ) + v * I) / (n : ℂ) ^ ((c : ℂ) + v * I) := by
    rw [div_eq_mul_inv x, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hx.le (inv_nonneg.mpr hnpos.le), Complex.ofReal_inv,
      Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg hnpos.le]; exact Real.pi_ne_zero.symm),
      Complex.ofReal_natCast, div_eq_mul_inv]
  rw [hdiv]
  have : (n : ℂ) ^ ((c : ℂ) + v * I) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  field_simp

/-- The `n`-th term of the Perron integrand. -/
def Fn (f : ℕ → ℂ) (s : ℂ) (c x : ℝ) (n : ℕ) (v : ℝ) : ℂ := LSeries.term f s n * kern c (x / n) v

lemma Fn_zero (f : ℕ → ℂ) (s : ℂ) (c x : ℝ) : Fn f s c x 0 = fun _ => 0 := by
  funext v; simp [Fn]

lemma norm_inv_sq_line (c v : ℝ) : ‖(1 / ((c : ℂ) + v * I) ^ 2 : ℂ)‖ = 1 / (c ^ 2 + v ^ 2) := by
  rw [norm_div, norm_one, norm_pow, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]

lemma norm_Fn (f : ℕ → ℂ) (s : ℂ) {c x : ℝ} (hx : 0 < x) (n : ℕ) (v : ℝ) :
    ‖Fn f s c x n v‖ = ‖LSeries.term f (s + c) n‖ * x ^ c * ‖(1 / ((c : ℂ) + v * I) ^ 2 : ℂ)‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Fn]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [Fn, norm_mul, norm_kern (div_pos hx hnpos), LSeries.norm_term_eq, LSeries.norm_term_eq,
    if_neg hn, if_neg hn, Real.div_rpow hx.le hnpos.le]
  simp only [Complex.add_re, Complex.ofReal_re]
  rw [Real.rpow_add hnpos]
  have : (n : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hnpos c).ne'
  field_simp

lemma integrable_Fn (f : ℕ → ℂ) (s : ℂ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (n : ℕ) :
    Integrable (Fn f s c x n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Fn_zero]; exact integrable_zero _ _ _
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  exact (integrable_kern hc (div_pos hx hnpos)).const_mul _

lemma integral_norm_Fn (f : ℕ → ℂ) (s : ℂ) {c x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∫ v, ‖Fn f s c x n v‖ = ‖LSeries.term f (s + c) n‖ * x ^ c
      * ∫ v : ℝ, ‖(1 / ((c : ℂ) + v * I) ^ 2 : ℂ)‖ := by
  simp_rw [norm_Fn f s hx]
  rw [integral_const_mul]

lemma summable_integral_norm_Fn (f : ℕ → ℂ) (s : ℂ) {c x : ℝ} (hx : 0 < x)
    (hsum : LSeriesSummable f (s + c)) : Summable fun n => ∫ v, ‖Fn f s c x n v‖ := by
  simp_rw [integral_norm_Fn f s hx]
  exact ((summable_norm_iff.mpr hsum).mul_right _).mul_right _

lemma LSeries_mul_kern (f : ℕ → ℂ) (s : ℂ) {c x : ℝ} (hx : 0 < x) (v : ℝ) :
    LSeries f (s + ((c : ℂ) + v * I)) * kern c x v = ∑' n, Fn f s c x n v := by
  rw [LSeries, ← tsum_mul_right]
  congr 1; funext n
  rw [term_mul_kern f s hx n v, Fn]

lemma continuous_kern (c x : ℝ) (hc : 0 < c) (hx : 0 < x) : Continuous (kern c x) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  exact (Continuous.const_cpow (by fun_prop) (Or.inl hx0)).mul
      (Continuous.div continuous_const (by fun_prop) (fun v => pow_ne_zero _ (line_ne_zero hc v)))

/-- The Perron integrand of a Dirichlet series is integrable on the line. -/
lemma integrable_LSeries_kern (f : ℕ → ℂ) (s : ℂ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hsum : LSeriesSummable f (s + c)) :
    Integrable (fun v : ℝ => LSeries f (s + ((c : ℂ) + v * I)) * kern c x v) := by
  simp_rw [LSeries_mul_kern f s hx]
  refine integrable_tsum_of_summable (integrable_Fn f s hc hx)
    (summable_integral_norm_Fn f s hx hsum) ?_
  refine Continuous.aestronglyMeasurable ?_
  refine continuous_tsum (u := fun n => ‖LSeries.term f (s + c) n‖ * x ^ c * (1 / c ^ 2))
    (fun n => ?_) (((summable_norm_iff.mpr hsum).mul_right _).mul_right _) (fun n v => ?_)
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [Fn_zero]; exact continuous_const
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    exact continuous_const.mul (continuous_kern c _ hc (div_pos hx hnpos))
  · rw [norm_Fn f s hx, norm_inv_sq_line]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hx.le _))
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg v])

/-- **Perron for a Dirichlet series**: if `∑ f(n) n^{−(s+c)}` converges absolutely, then
`(1/2π) ∫ L(f, s + c + iv) x^{c+iv}/(c+iv)² dv = ∑_n f(n) n^{−s} max(log(x/n), 0)`. -/
theorem perron_LSeries (f : ℕ → ℂ) (s : ℂ) {c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hsum : LSeriesSummable f (s + c)) :
    (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, LSeries f (s + ((c : ℂ) + v * I)) * kern c x v
      = ∑' n : ℕ, LSeries.term f s n * ((max (Real.log (x / n)) 0 : ℝ) : ℂ) := by
  have hswap := integral_tsum_of_summable_integral_norm (integrable_Fn f s hc hx)
    (summable_integral_norm_Fn f s hx hsum)
  simp_rw [LSeries_mul_kern f s hx]
  rw [← hswap, ← tsum_mul_left]
  congr 1; funext n
  simp only [Fn]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [integral_const_mul, mul_left_comm]
  congr 1
  exact perron_log hc (div_pos hx hnpos)

/-! ### One Hadamard term against the kernel -/

/-- `P_x(a) = log x / a − 1/a² + x^{−a}/a²`, the Perron transform of `1/(w + a)`. -/
def Pk (x : ℝ) (a : ℂ) : ℂ := (Real.log x : ℂ) / a - 1 / a ^ 2 + (x : ℂ) ^ (-a) / a ^ 2

lemma kern_mul_pole (c x v : ℝ) (a : ℂ) :
    kern c x v * (1 / ((c : ℂ) + v * I + a))
      = (x : ℂ) ^ ((c : ℂ) + v * I) * (1 / (((c : ℂ) + v * I) ^ 2 * ((c : ℂ) + v * I + a))) := by
  rw [kern, mul_assoc, one_div_mul_one_div]

lemma pole_ne_zero {c : ℝ} {a : ℂ} (hca : 0 < c + a.re) (v : ℝ) : (c : ℂ) + v * I + a ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

lemma integrable_kern_pole {a : ℂ} {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (hca : 0 < c + a.re) :
    Integrable (fun v : ℝ => kern c x v * (1 / ((c : ℂ) + v * I + a))) := by
  refine ((integrable_kern hc hx).norm.div_const (c + a.re)).mono' ?_ ?_
  · exact ((continuous_kern c x hc hx).mul (Continuous.div continuous_const (by fun_prop)
      (pole_ne_zero hca))).aestronglyMeasurable
  · filter_upwards with v
    have hre : c + a.re ≤ ‖(c : ℂ) + v * I + a‖ := by
      have := Complex.re_le_norm ((c : ℂ) + v * I + a)
      simpa using this
    rw [norm_mul, norm_div, norm_one, div_eq_mul_one_div ‖kern c x v‖]
    gcongr

/-- **Perron for one Hadamard term.** -/
theorem perron_kern_pole {a : ℂ} {c x : ℝ} (hc : 0 < c) (hx : 1 < x) (ha : a ≠ 0)
    (hca : 0 < c + a.re) :
    (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, kern c x v * (1 / ((c : ℂ) + v * I + a)) = Pk x a := by
  simp_rw [kern_mul_pole]
  exact perron_pole hc hx ha hca

end LeanClassics.SBound
