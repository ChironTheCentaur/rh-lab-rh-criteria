/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/VolConverse.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.VolConvBound

/-
**Volchkov's criterion, the converse: equality ⇒ RH**, and with `VolchkovRH` the full equivalence

  RH  ⇔  ∫₀^∞ ∫_{1/2}^∞ (1 − 12t²)/(1 + 4t²)³ · log|ζ(σ + it)| dσ dt = π(3 − γ)/32.

Step 5 of the converse. Let V(c) = ∫∫_{σ > c} k u. Unconditionally V(1/2) = 2 × Volchkov's integral
(`Vc_half`: Fubini and t ↦ −t symmetry; the zeros on each horizontal line are countable). If ζ(ρ) = 0 with
Re ρ > 1/2, pick good lines c_k ↓ 1/2 (`exists_good_c`) and pass to the limit in `bound_c`:
V(c_k) → V(1/2) by dominated convergence (`tendsto_Vc`), C(c) = C'(c) → π(3 − γ)/16 (`Cc_eq`, `Cc'_half`,
R′/R(1) = γ), and φ_c(ρ) → φ_{1/2}(ρ) < 0. Then V(1/2) < π(3 − γ)/16, so the integral is not π(3 − γ)/32.
-/

open Complex Real Set Filter MeasureTheory Topology

noncomputable section

namespace LeanClassics.Volchkov.Converse

open LeanClassics.BSY LeanClassics.Volchkov LeanClassics.Volchkov.Strip LeanClassics.Volchkov.Weight

/-- `V(c) = ∫∫_{σ > c} k u`. -/
def Vc (c : ℝ) : ℝ := ∫ p, Function.uncurry gV p ∂((volume.restrict (Ioi c)).prod volume)

/-- Good lines: `R ≠ 0` on `σ = c`. -/
lemma exists_good_c {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, ∀ y : ℝ, riemannZeta₁ ((c : ℂ) + y * I) ≠ 0 := by
  set B : Set ℝ := Complex.re '' (riemannZeta₁ ⁻¹' {0})
  have hB : B.Countable := zeros_countable.image _
  have hne : (Ioo a b \ B).Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := volume)
    rw [measure_sdiff_null (hB.measure_zero volume), Real.volume_Ioo]
    simp [hab]
  obtain ⟨c, hc, hcB⟩ := hne
  exact ⟨c, hc, fun y h => hcB ⟨_, h, by simp⟩⟩

/-- The constant without the cancelling pole: `C'(c) = π/4 − (π/16)/(3/2 − c) − (π/16) Re R′/R(c + 1/2)`. -/
def Cc' (c : ℝ) : ℝ :=
  Real.pi / 4 - Real.pi / 16 / (3 / 2 - c) - Real.pi / 16 * (logDeriv riemannZeta₁ (s0 c)).re

lemma Cc_eq {c : ℝ} (h1 : c ≠ 1 / 2) (h3 : c ≠ 3 / 2) : Cc c = Cc' c := by
  have e1 : (c : ℂ) - 1 / 2 ≠ 0 := by
    intro h; apply h1; have := congrArg Complex.re h; simp at this; linarith
  have e3 : (3 / 2 : ℂ) - c ≠ 0 := by
    intro h; apply h3; have := congrArg Complex.re h; simp at this; linarith
  have hF : Ff c 1 = (((1 / 32) * ((c - 1 / 2)⁻¹ + (3 / 2 - c)⁻¹) : ℝ) : ℂ) := by
    simp only [Ff, s0, s1]
    push_cast
    congr 2 <;> ring_nf
  have r1 : c - 1 / 2 ≠ 0 := sub_ne_zero.mpr h1
  have r3 : 3 / 2 - c ≠ 0 := by intro h; apply h3; linarith
  rw [Cc, Cc', hF, Complex.ofReal_re, Kf]
  field_simp
  ring

lemma continuousAt_Cc' : ContinuousAt Cc' (1 / 2) := by
  have hR : ContinuousAt (logDeriv riemannZeta₁) (s0 (1 / 2)) := by
    have : s0 (1 / 2) = 1 := by simp [s0]; norm_num
    rw [this]
    exact (differentiableAt_logDeriv_R (by rw [riemannZeta₁_one]; exact one_ne_zero)).continuousAt
  have hs : Continuous fun c : ℝ => s0 c := by unfold s0; fun_prop
  have h := Complex.continuous_re.continuousAt.comp (hR.comp hs.continuousAt)
  refine (continuousAt_const.sub (continuousAt_const.div (by fun_prop) (by norm_num))).sub
    (continuousAt_const.mul h)

lemma Cc'_half : Cc' (1 / 2) = Real.pi * (3 - Real.eulerMascheroniConstant) / 16 := by
  have : s0 (1 / 2) = 1 := by simp [s0]; norm_num
  rw [Cc', this, logDeriv_R_one, Complex.ofReal_re]
  ring

lemma continuousAt_phi {ρ : ℂ} (h1 : ρ ≠ 1) (h0 : ρ ≠ 0) :
    ContinuousAt (fun c : ℝ => Kf ρ.im + (Ff c ρ).re) (1 / 2) := by
  refine continuousAt_const.add (Complex.continuous_re.continuousAt.comp ?_)
  simp only [Ff, s0, s1]
  refine continuousAt_const.mul (ContinuousAt.add ?_ ?_)
  · refine ContinuousAt.inv₀ (by fun_prop) ?_
    intro h; apply h1
    have : ((1 / 2 : ℝ) : ℂ) + 1 / 2 = 1 := by push_cast; norm_num
    rw [this] at h; exact (sub_eq_zero.mp h).symm
  · refine ContinuousAt.inv₀ (by fun_prop) ?_
    intro h; apply h0
    have : ((1 / 2 : ℝ) : ℂ) - 1 / 2 = 0 := by push_cast; norm_num
    rw [this, sub_zero] at h; exact h

/-- `V(c)` as an integral over the fixed half-plane measure. -/
lemma Vc_eq_indicator {c : ℝ} (hc : 1 / 2 ≤ c) :
    Vc c = ∫ p, (Ioi c ×ˢ (univ : Set ℝ)).indicator (Function.uncurry gV) p
      ∂((volume.restrict (Ioi (1 / 2 : ℝ))).prod volume) := by
  rw [integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ), ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi hc), Vc]

lemma tendsto_Vc {cs : ℕ → ℝ} (hcs : ∀ k, 1 / 2 < cs k) (hto : Tendsto cs atTop (𝓝 (1 / 2))) :
    Tendsto (fun k => Vc (cs k)) atTop (𝓝 (Vc (1 / 2))) := by
  simp only [Vc_eq_indicator (hcs _).le, Vc_eq_indicator (le_refl (1 / 2 : ℝ))]
  refine tendsto_integral_of_dominated_convergence (fun p => ‖Function.uncurry gV p‖)
    (fun k => (measurable_gV.indicator (measurableSet_Ioi.prod MeasurableSet.univ)).aestronglyMeasurable)
    integrable_gV'.norm (fun k => Filter.Eventually.of_forall fun p => ?_) ?_
  · rw [norm_indicator_eq_indicator_norm]
    exact indicator_le_self' (fun _ _ => norm_nonneg _) p
  · have : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (1 / 2 : ℝ))).prod volume), p.1 ∈ Ioi (1 / 2 : ℝ) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [this] with p hp
    have hp' : p ∈ Ioi (1 / 2 : ℝ) ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
    rw [indicator_of_mem hp']
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hto.eventually_lt_const hp] with k hk
    have hm : p ∈ Ioi (cs k) ×ˢ (univ : Set ℝ) := ⟨hk, mem_univ _⟩
    exact (indicator_of_mem hm (Function.uncurry gV)).symm

/-- **Unconditionally, `V(1/2) = 2 × Volchkov's integral`** (Fubini and `t ↦ −t` symmetry). -/
theorem Vc_half : Vc (1 / 2) = 2 * volchkovIntegral := by
  set μ : Measure ℝ := volume.restrict (Ioi (1 / 2 : ℝ)) with hμ
  have hI := integrable_gV'
  set Gt : ℝ → ℝ := fun t => ∫ σ, gV σ t ∂μ with hGt
  have hin : ∀ t : ℝ, t ≠ 0 →
      ∫ σ in Ioi (1 / 2 : ℝ), volK t * Real.log ‖riemannZeta ((σ : ℂ) + t * I)‖ = Gt t := by
    intro t ht
    have hinj : Function.Injective fun σ : ℝ => (σ : ℂ) + t * I := by
      intro a b h; have := congrArg Complex.re h; simpa using this
    have hcnt : ((fun σ : ℝ => (σ : ℂ) + t * I) ⁻¹' (riemannZeta₁ ⁻¹' {0})).Countable :=
      zeros_countable.preimage hinj
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [hcnt.ae_notMem volume] with σ hσ _
    have h1 : (σ : ℂ) + t * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; exact ht this
    have hR : riemannZeta₁ ((σ : ℂ) + t * I) ≠ 0 := hσ
    have hz : riemannZeta ((σ : ℂ) + t * I) ≠ 0 := by
      intro h; apply hR; rw [R_eq h1, h, mul_zero]
    show _ = gV σ t
    rw [gV, ← uV, uV_eq_zeta h1 hz]
  have hsym : ∀ t : ℝ, t ≠ 0 → Gt (-t) = Gt t := by
    intro t ht
    rw [← hin t ht, ← hin (-t) (neg_ne_zero.mpr ht)]
    congr 1; funext σ
    rw [volK_neg, ← norm_zeta_neg σ t]
  have hGint : Integrable Gt := by
    have := hI.integral_prod_right
    simpa only [Function.uncurry_apply_pair] using this
  have haet : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
  have hsplit : ∫ t, Gt t = 2 * ∫ t in Ioi (0 : ℝ), Gt t := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hGint.integrableOn
        hGint.integrableOn]
    have hneg : ∫ t in Iic (0 : ℝ), Gt t = ∫ t in Iic (0 : ℝ), Gt (-t) := by
      refine setIntegral_congr_ae measurableSet_Iic ?_
      filter_upwards [haet] with t ht _
      exact (hsym t ht).symm
    rw [hneg, integral_comp_neg_Iic, neg_zero]
    ring
  have hV : volchkovIntegral = ∫ t in Ioi (0 : ℝ), Gt t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht => hin t (ne_of_gt ht)
  have hfub : Vc (1 / 2) = ∫ t, Gt t := by
    rw [Vc, integral_prod_symm _ hI]
    rfl
  rw [hfub, hsplit, hV]

/-- **Volchkov's criterion, the converse: equality ⇒ RH.** -/
theorem riemannHypothesis_of_volchkovIntegral
    (h : volchkovIntegral = Real.pi * (3 - Real.eulerMascheroniConstant) / 32) : RiemannHypothesis := by
  refine LeanClassics.Psi.rh_of_no_zeros fun ρ hρ hρ1 hz => ?_
  have hR : riemannZeta₁ ρ = 0 := by rw [R_eq hρ1, hz, mul_zero]
  have hρlt : ρ.re < 1 := by
    by_contra hge
    exact R_ne_zero (not_lt.mp hge) hR
  set ε : ℝ := min (ρ.re - 1 / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hgc : ∀ k : ℕ, ∃ c ∈ Ioo (1 / 2 : ℝ) (1 / 2 + ε * (1 / ((k : ℝ) + 1))),
      ∀ y : ℝ, riemannZeta₁ ((c : ℂ) + y * I) ≠ 0 := fun k =>
    exists_good_c (by have : 0 < ε * (1 / ((k : ℝ) + 1)) := by positivity
                      linarith)
  choose cs hcs hgood using hgc
  have hk1 : ∀ k : ℕ, ε * (1 / ((k : ℝ) + 1)) ≤ ε := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
    nlinarith
  have hcρ : ∀ k, cs k < ρ.re := fun k => by
    have := (hcs k).2; have := hk1 k; have := min_le_left (ρ.re - 1 / 2) (1 / 2); linarith
  have hc1 : ∀ k, cs k < 1 := fun k => by
    have := (hcs k).2; have := hk1 k; have := min_le_right (ρ.re - 1 / 2) (1 / 2); linarith
  have hto : Tendsto cs atTop (𝓝 (1 / 2)) := by
    have hup : Tendsto (fun k : ℕ => 1 / 2 + ε * (1 / ((k : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε).const_add (1 / 2 : ℝ)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k => (hcs k).1.le) (fun k => (hcs k).2.le)
  -- the bound along the sequence
  have hb : ∀ k, Vc (cs k) ≤ 2 * Real.pi * (Kf ρ.im + (Ff (cs k) ρ).re) + Cc' (cs k) := fun k => by
    rw [← Cc_eq (ne_of_gt (hcs k).1) (by have := hc1 k; intro h; linarith)]
    exact bound_c (hcs k).1 (hc1 k) (hgood k) hR (hcρ k)
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hρ; linarith
  have hlimR : Tendsto (fun k => 2 * Real.pi * (Kf ρ.im + (Ff (cs k) ρ).re) + Cc' (cs k)) atTop
      (𝓝 (2 * Real.pi * (Kf ρ.im + (Ff (1 / 2) ρ).re) + Cc' (1 / 2))) :=
    (((continuousAt_phi hρ1 hρ0).tendsto.comp hto).const_mul _).add
      (continuousAt_Cc'.tendsto.comp hto)
  have hle := le_of_tendsto_of_tendsto' (tendsto_Vc (fun k => (hcs k).1) hto) hlimR hb
  rw [Vc_half, h, Cc'_half] at hle
  have hneg : Kf ρ.im + (Ff (1 / 2) ρ).re < 0 := phi_neg (zero_height hR hρ) hρ
  have := mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 2 * Real.pi) hneg
  linarith

/-- **Volchkov's criterion (1995), both directions.** -/
theorem riemannHypothesis_iff_volchkovIntegral :
    RiemannHypothesis ↔ volchkovIntegral = Real.pi * (3 - Real.eulerMascheroniConstant) / 32 :=
  ⟨volchkovIntegral_of_riemannHypothesis, riemannHypothesis_of_volchkovIntegral⟩

end LeanClassics.Volchkov.Converse
