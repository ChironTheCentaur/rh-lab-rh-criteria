/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BagchiRecurrence.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.Carlson
import LeanClassics.Abscissa

/-!
# Bagchi: strong recurrence of `ζ` on `b < Re s < 1` forces `Θ ≤ max(b, 1/2)`

B. Bagchi (thesis, Indian Statistical Institute, Calcutta, 1981; "Recurrence in topological dynamics
and the Riemann hypothesis", Acta Math. Hungar. 50 (1987); references not checked against the
sources here) proved that RH holds if and only if `ζ` is
*strongly recurrent* in the strip `1/2 < Re s < 1`: for every compact `K` in the strip and every
`ε > 0`, the set of `τ ∈ [0, T]` with `max_{s ∈ K} |ζ(s + iτ) − ζ(s)| < ε` has measure `≥ cT` for some
`c > 0` and all large `T` (positive lower density). This file proves the direction
"strong recurrence ⇒ no zeros", for every line `b`:

* `zeroFreeRight_of_weaklyRecurrent`: if for every such `K`, `ε` the return set has positive *upper*
  density (`WeaklyRecurrent b`, weaker than Bagchi's lower density), then `ζ` has no zero with
  `Re s > max(b, 1/2)` (`SBMGen.ZeroFreeRight`).
* `zeroFreeRight_of_stronglyRecurrent`, `zeroAbscissa_le_of_stronglyRecurrent`: the same from
  `StronglyRecurrent b`, i.e. `Θ ≤ max(b, 1/2)`; `riemannHypothesis_of_stronglyRecurrent` is `b = 1/2`.
* `stronglyRecurrent_of_one_le`: for `b ≥ 1` the strip is empty and the condition holds, so the
  `max` is the only restriction on `b`.

The converse (RH ⇒ strong recurrence) needs Voronin universality and is NOT proved here.

Proof. Let `ζ(ρ) = 0` with `Re ρ > max(b, 1/2)`. Then `Re ρ < 1`, and `ρ` is an isolated zero; take a
small closed disc `K = B(ρ, r)` inside the strip with `ζ ≠ 0` on its boundary circle, and
`m = min_{|s−ρ|=r} |ζ(s)| > 0`. For a return time `τ` with `ε = m/2`, `g(s) = ζ(s + iτ)` has
`|g| > m/2` on the circle and `|g(ρ)| < m/2`, so `g` has a zero in `K` (minimum modulus, as in
`problems/hurwitz`): `ζ` has a zero `w` with `|w − (ρ + iτ)| ≤ r`, `Re w ≥ Re ρ − r > 1/2`. Each such
zero accounts for return times in an interval of length `2r`, so the return set in `[0, T]` has measure
`≤ 2r (K₀ + N(Re ρ − r; 0, T + O(1)))`, which is `o(T)` by `Carlson.Nsigma_isLittleO`; this
contradicts positive upper density.
-/

open Complex Real Set Filter Topology Metric MeasureTheory Asymptotics
open Zeta23

noncomputable section

namespace LeanClassics.BagchiRecurrence

open LeanClassics.Density LeanClassics.DensityHyp LeanClassics.SBMGen LeanClassics.Abscissa

/-- The return times in `[0, T]`: `τ` with `|ζ(s + iτ) − ζ(s)| < ε` for every `s ∈ K`. -/
def returnSet (K : Set ℂ) (ε T : ℝ) : Set ℝ :=
  {τ | τ ∈ Icc 0 T ∧ ∀ s ∈ K, ‖riemannZeta (s + τ * I) - riemannZeta s‖ < ε}

/-- **Bagchi's strong recurrence on `b < Re s < 1`**: for every compact `K` in the strip and `ε > 0`,
the return set has positive lower density. -/
def StronglyRecurrent (b : ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ {s | b < s.re ∧ s.re < 1} → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤ volume (returnSet K ε T)

/-- The same with positive upper density (weaker). -/
def WeaklyRecurrent (b : ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ {s | b < s.re ∧ s.re < 1} → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ T in atTop, ENNReal.ofReal (c * T) ≤ volume (returnSet K ε T)

lemma weaklyRecurrent_of_stronglyRecurrent {b : ℝ} (h : StronglyRecurrent b) : WeaklyRecurrent b :=
  fun K hK hKs ε hε => by
    obtain ⟨c, hc, hev⟩ := h K hK hKs ε hε
    exact ⟨c, hc, hev.frequently⟩

/-- For `b ≥ 1` the strip is empty: every `τ ∈ [0, T]` is a return time. -/
theorem stronglyRecurrent_of_one_le {b : ℝ} (hb : 1 ≤ b) : StronglyRecurrent b := by
  intro K _ hKs ε hε
  have hK : K = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun s hs => ?_
    have := hKs hs
    simp only [mem_ofPred_eq] at this
    linarith [this.1, this.2]
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 0] with T hT
  have : returnSet K ε T = Icc 0 T := by
    ext τ; simp [returnSet, hK]
  rw [this, Real.volume_Icc, one_mul, sub_zero]

/-- **Minimum modulus on a disc** (maximum modulus for `1/h`; as `Hurwitz.le_norm_center_of_forall_ne_zero`
in `problems/hurwitz`). -/
theorem le_norm_center_of_forall_ne_zero {h : ℂ → ℂ} {c : ℂ} {r m : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ h (closedBall c r)) (hne : ∀ z ∈ closedBall c r, h z ≠ 0)
    (hm : 0 < m) (hb : ∀ z ∈ sphere c r, m ≤ ‖h z‖) : m ≤ ‖h c‖ := by
  have hinv : DiffContOnCl ℂ (fun z => (h z)⁻¹) (ball c r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hr.ne']
    exact hd.inv hne
  have key : ‖(h c)⁻¹‖ ≤ m⁻¹ := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hinv (fun z hz => ?_)
      (subset_closure (mem_ball_self hr))
    rw [frontier_ball c hr.ne'] at hz
    have hz' : 0 < ‖h z‖ := norm_pos_iff.mpr (hne z (sphere_subset_closedBall hz))
    rw [norm_inv]
    exact inv_anti₀ hm (hb z hz)
  have hc : 0 < ‖h c‖ := norm_pos_iff.mpr (hne c (mem_closedBall_self hr.le))
  rw [norm_inv] at key
  exact (inv_le_inv₀ hc hm).mp key

/-- A zero of `ζ` and a return time give a zero of `ζ` near the shifted point. -/
theorem exists_zero_near_shift {ρ : ℂ} {r m τ : ℝ} (hr : 0 < r) (hm : 0 < m) (hρ : riemannZeta ρ = 0)
    (hK1 : ∀ z ∈ closedBall ρ r, z.re < 1) (hsph : ∀ z ∈ sphere ρ r, m ≤ ‖riemannZeta z‖)
    (hτ : ∀ s ∈ closedBall ρ r, ‖riemannZeta (s + τ * I) - riemannZeta s‖ < m / 2) :
    ∃ z ∈ closedBall ρ r, riemannZeta (z + τ * I) = 0 := by
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => riemannZeta (z + τ * I)
  have hne1 : ∀ z ∈ closedBall ρ r, z + τ * I ≠ 1 := fun z hz h => by
    have := congrArg Complex.re h
    simp at this
    linarith [hK1 z hz]
  have hd : DifferentiableOn ℂ g (closedBall ρ r) := fun z hz =>
    ((differentiableAt_riemannZeta (hne1 z hz)).comp z
      ((differentiableAt_id).add_const _)).differentiableWithinAt
  have hb : ∀ z ∈ sphere ρ r, m / 2 ≤ ‖g z‖ := fun z hz => by
    have h1 := hτ z (sphere_subset_closedBall hz)
    have h2 := hsph z hz
    have h3 : ‖riemannZeta z‖ ≤ ‖g z‖ + ‖riemannZeta (z + τ * I) - riemannZeta z‖ := by
      have := norm_sub_le (g z) (riemannZeta (z + τ * I) - riemannZeta z)
      simp only [g, sub_sub_cancel] at this
      linarith [norm_sub_rev (riemannZeta (z + τ * I)) (riemannZeta z)]
    linarith
  have hcen := le_norm_center_of_forall_ne_zero hr hd hcon (by positivity) hb
  have h0 := hτ ρ (mem_closedBall_self hr.le)
  rw [hρ, sub_zero] at h0
  simp only [g] at hcen
  linarith

/-- A zero `ρ` with `Re ρ > 1/2` that is not on `Re s ≥ 1` has a small zero-free circle around it. -/
theorem exists_sphere_min {ρ : ℂ} (hρ1 : ρ ≠ 1) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∃ m : ℝ, 0 < m ∧ ∀ z ∈ sphere ρ r, m ≤ ‖riemannZeta z‖ := by
  have hA : AnalyticAt ℂ riemannZeta ρ :=
    LeanClassics.DensityHyp.analyticAt_of_ne_one (fun _ h => differentiableAt_riemannZeta h) hρ1
  have hev : ∀ᶠ z in 𝓝[≠] ρ, riemannZeta z ≠ 0 := by
    rcases hA.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (analyticOrderAt_eq_top.mpr h) (analyticOrderAt_riemannZeta_ne_top hρ1)
    · exact h
  have hev1 : ∀ᶠ z in 𝓝 ρ, z ≠ 1 := isOpen_ne.mem_nhds hρ1
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hev.and (nhdsWithin_le_nhds hev1))
  set r : ℝ := min (r₀ / 2) (R / 2)
  have hr : 0 < r := lt_min (by linarith) (by linarith)
  have hrR : r < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hrr₀ : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsphne : ∀ z ∈ sphere ρ r, riemannZeta z ≠ 0 ∧ z ≠ 1 := fun z hz => by
    have hd : dist z ρ = r := mem_sphere.mp hz
    have hzρ : z ≠ ρ := fun h => by rw [h, dist_self] at hd; linarith
    exact hball ⟨by rw [mem_ball, hd]; exact hrr₀, hzρ⟩
  have hcont : ContinuousOn (fun z => ‖riemannZeta z‖) (sphere ρ r) := fun z hz =>
    (differentiableAt_riemannZeta (hsphne z hz).2).continuousAt.norm.continuousWithinAt
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere ρ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) hcont
  refine ⟨r, hr, hrR, ‖riemannZeta z₀‖, norm_pos_iff.mpr (hsphne z₀ hz₀).1, fun z hz => ?_⟩
  exact hmin hz

/-- `N(σ; A, B) ≤ N(σ; min A 0, 0) + N(σ; 0, B)` for `A ≤ B`, `0 ≤ B`. -/
lemma Nsigma_le_split {σ A B : ℝ} (hAB : A ≤ B) (hB : 0 ≤ B) :
    (Nsigma σ A B : ℝ) ≤ Nsigma σ (min A 0) 0 + Nsigma σ 0 B := by
  rcases le_or_gt A 0 with hA | hA
  · rw [min_eq_left hA, Nsigma_split' hA hB]; push_cast; exact le_rfl
  · rw [min_eq_right hA.le]
    have h := Nsigma_split' (σ := σ) hA.le hAB
    have : (Nsigma σ A B : ℝ) ≤ Nsigma σ 0 B := by
      rw [h]; push_cast; linarith [(Nat.cast_nonneg (Nsigma σ 0 A) : (0 : ℝ) ≤ _)]
    linarith [(Nat.cast_nonneg (Nsigma σ 0 0) : (0 : ℝ) ≤ _)]

/-- **Bagchi (easy half), every `b`, upper density**: positive upper density of return times on
`b < Re s < 1` forces `ζ(s) ≠ 0` for `Re s > max(b, 1/2)`. -/
theorem zeroFreeRight_of_weaklyRecurrent {b : ℝ} (h : WeaklyRecurrent b) :
    ZeroFreeRight (max b (1 / 2)) := by
  intro ρ hρ
  by_contra hlt
  push Not at hlt
  have hbρ : b < ρ.re := lt_of_le_of_lt (le_max_left _ _) hlt
  have hhρ : 1 / 2 < ρ.re := lt_of_le_of_lt (le_max_right _ _) hlt
  have hρ1 : ρ.re < 1 := by
    by_contra h1
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h1) hρ
  have hρne : ρ ≠ 1 := fun h => by rw [h] at hρ1; simp at hρ1
  set δ : ℝ := min (ρ.re - max b (1 / 2)) (1 - ρ.re) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  obtain ⟨r, hr, hrδ, m, hm, hsph⟩ := exists_sphere_min hρne (R := δ) hδ0
  have hδ1 : δ ≤ ρ.re - max b (1 / 2) := min_le_left _ _
  have hδ2 : δ ≤ 1 - ρ.re := min_le_right _ _
  -- the disc lies in the strip
  have hre : ∀ z ∈ closedBall ρ r, |z.re - ρ.re| ≤ r := fun z hz => by
    have h1 := Complex.abs_re_le_norm (z - ρ)
    rw [Complex.sub_re] at h1
    exact h1.trans (mem_closedBall_iff_norm.mp hz)
  have him : ∀ z ∈ closedBall ρ r, |z.im - ρ.im| ≤ r := fun z hz => by
    have h1 := Complex.abs_im_le_norm (z - ρ)
    rw [Complex.sub_im] at h1
    exact h1.trans (mem_closedBall_iff_norm.mp hz)
  have hKs : closedBall ρ r ⊆ {s | b < s.re ∧ s.re < 1} := fun z hz => by
    have := abs_le.mp (hre z hz)
    exact ⟨by linarith [le_max_left b (1 / 2)], by linarith⟩
  have hK1 : ∀ z ∈ closedBall ρ r, z.re < 1 := fun z hz => (hKs hz).2
  obtain ⟨c, hc, hfreq⟩ := h (closedBall ρ r) (isCompact_closedBall ρ r) hKs (m / 2) (by positivity)
  -- the count
  set σ₀ : ℝ := ρ.re - r with hσ₀
  have hσ₀h : 1 / 2 < σ₀ := by
    have := le_max_right b (1 / 2); rw [hσ₀]; linarith
  set A : ℝ := ρ.im - r - 1
  set K₀ : ℝ := (Nsigma σ₀ (min A 0) 0 : ℝ)
  have hK₀ : 0 ≤ K₀ := Nat.cast_nonneg _
  have hmeas : ∀ T : ℝ, 0 ≤ T → 0 ≤ ρ.im + r + T →
      volume (returnSet (closedBall ρ r) (m / 2) T) ≤
        ENNReal.ofReal (2 * r * (K₀ + Nsigma σ₀ 0 (ρ.im + r + T))) := by
    intro T hT hB
    set B : ℝ := ρ.im + r + T
    set S : Set ℂ := zerosIn A B ∩ {w | σ₀ ≤ w.re}
    have hSfin : S.Finite := (zerosIn_finite A B).subset inter_subset_left
    set F : Finset ℂ := hSfin.toFinset
    have hsub : returnSet (closedBall ρ r) (m / 2) T ⊆
        ⋃ w ∈ F, Icc (w.im - ρ.im - r) (w.im - ρ.im + r) := by
      intro τ hτ
      obtain ⟨hτI, hτK⟩ := hτ
      obtain ⟨z, hz, hz0⟩ := exists_zero_near_shift hr hm hρ hK1 hsph hτK
      set w : ℂ := z + τ * I
      have hwre : w.re = z.re := by simp [w]
      have hwim : w.im = z.im + τ := by simp [w]
      have h1 := abs_le.mp (hre z hz)
      have h2 := abs_le.mp (him z hz)
      have hwS : w ∈ S := by
        refine ⟨⟨⟨hz0, by rw [hwre]; linarith, by rw [hwre]; linarith⟩, ?_, ?_⟩, ?_⟩
        · rw [hwim]; simp only [A]; linarith [hτI.1]
        · rw [hwim]; simp only [B]; linarith [hτI.2]
        · simp only [mem_ofPred_eq]; rw [hwre, hσ₀]; linarith
      simp only [mem_iUnion]
      refine ⟨w, hSfin.mem_toFinset.mpr hwS, ?_, ?_⟩ <;> rw [hwim] <;> linarith
    have hcard : (F.card : ℝ) ≤ Nsigma σ₀ A B := by
      have hN : (Nsigma σ₀ A B : ℝ) = ∑ w ∈ F, (zeroMult w : ℝ) := by
        unfold Nsigma
        rw [finsum_mem_eq_finite_toFinset_sum _ hSfin]
        push_cast; rfl
      rw [hN, Finset.card_eq_sum_ones]
      push_cast
      refine Finset.sum_le_sum fun w hw => ?_
      have hwS : w ∈ S := hSfin.mem_toFinset.mp hw
      exact_mod_cast ZetaSeam.one_le_mult_holds w hwS.1.1
    have hsplit := Nsigma_le_split (σ := σ₀) (show A ≤ B by simp only [A, B]; linarith) hB
    calc volume (returnSet (closedBall ρ r) (m / 2) T)
        ≤ volume (⋃ w ∈ F, Icc (w.im - ρ.im - r) (w.im - ρ.im + r)) := measure_mono hsub
      _ ≤ ∑ w ∈ F, volume (Icc (w.im - ρ.im - r) (w.im - ρ.im + r)) :=
          measure_biUnion_finset_le F _
      _ = ∑ _w ∈ F, ENNReal.ofReal (2 * r) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [Real.volume_Icc]; congr 1; ring
      _ = ENNReal.ofReal (F.card * (2 * r)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (2 * r * (K₀ + Nsigma σ₀ 0 B)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : (F.card : ℝ) ≤ K₀ + Nsigma σ₀ 0 B := hcard.trans hsplit
          nlinarith
  -- `N(σ₀; 0, T + O(1)) = o(T)`
  have hlo := LeanClassics.Carlson.Nsigma_isLittleO hσ₀h
  have hshift : (fun T : ℝ => (Nsigma σ₀ 0 (ρ.im + r + T) : ℝ)) =o[atTop] fun T : ℝ => T := by
    have h1 := hlo.comp_tendsto (tendsto_atTop_add_const_left atTop (ρ.im + r) tendsto_id)
    refine h1.trans_isBigO ?_
    simp only [Function.comp_def, id]
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop (|ρ.im + r|)] with T hT
    have hT0 : 0 ≤ T := le_trans (abs_nonneg _) hT
    rw [Real.norm_of_nonneg hT0]
    have : ‖ρ.im + r + T‖ ≤ |ρ.im + r| + T := by
      rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hT0])
    linarith
  have hev1 : ∀ᶠ T : ℝ in atTop, (Nsigma σ₀ 0 (ρ.im + r + T) : ℝ) ≤ c / (8 * r) * T := by
    have := hshift.def (show 0 < c / (8 * r) by positivity)
    filter_upwards [this, eventually_ge_atTop 0] with T hT hT0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hT0] at hT
    exact hT
  have hev2 : ∀ᶠ T : ℝ in atTop, 2 * r * K₀ ≤ c / 4 * T :=
    (tendsto_id.const_mul_atTop (by positivity : 0 < c / 4)).eventually
      (eventually_ge_atTop (2 * r * K₀))
  obtain ⟨T, hcT, ⟨hT1, hT2⟩, hT0, hTB⟩ := (hfreq.and_eventually ((hev1.and hev2).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop (|ρ.im + r|))))).exists
  have hB : 0 ≤ ρ.im + r + T := by
    have := neg_abs_le (ρ.im + r); linarith
  have hm2 := hmeas T hT0.le hB
  have hle : ENNReal.ofReal (c * T) ≤ ENNReal.ofReal (2 * r * (K₀ + Nsigma σ₀ 0 (ρ.im + r + T))) :=
    hcT.trans hm2
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have : 2 * r * (K₀ + Nsigma σ₀ 0 (ρ.im + r + T)) ≤ 3 / 4 * (c * T) := by
    have h8 : 2 * r * (c / (8 * r) * T) = c / 4 * T := by field_simp; ring
    nlinarith
  nlinarith

/-- **Bagchi (easy half), every `b`**: strong recurrence on `b < Re s < 1` gives no zeros with
`Re s > max(b, 1/2)`. -/
theorem zeroFreeRight_of_stronglyRecurrent {b : ℝ} (h : StronglyRecurrent b) :
    ZeroFreeRight (max b (1 / 2)) :=
  zeroFreeRight_of_weaklyRecurrent (weaklyRecurrent_of_stronglyRecurrent h)

/-- **`Θ ≤ max(b, 1/2)`** under strong recurrence on `b < Re s < 1`. -/
theorem zeroAbscissa_le_of_stronglyRecurrent {b : ℝ} (h : StronglyRecurrent b) :
    zeroAbscissa ≤ max b (1 / 2) :=
  (zeroFreeRight_iff_zeroAbscissa_le _).mp (zeroFreeRight_of_stronglyRecurrent h)

/-- For `b ≥ 1/2`: strong recurrence on `b < Re s < 1` gives `Θ ≤ b`. -/
theorem zeroFreeRight_of_stronglyRecurrent_of_half_le {b : ℝ} (hb : 1 / 2 ≤ b)
    (h : StronglyRecurrent b) : ZeroFreeRight b := by
  have := zeroFreeRight_of_stronglyRecurrent h
  rwa [max_eq_left hb] at this

/-- **Bagchi (1981), the direction "strong recurrence ⇒ RH".** -/
theorem riemannHypothesis_of_stronglyRecurrent (h : StronglyRecurrent (1 / 2)) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff_zeroAbscissa_eq_half]
  have h1 := zeroAbscissa_le_of_stronglyRecurrent h
  rw [max_self] at h1
  exact le_antisymm h1 half_le_zeroAbscissa

end LeanClassics.BagchiRecurrence
