/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BagchiSupport.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.RandomEuler
import LeanClassics.BagchiReduction

/-!
# From a deterministic Euler-product approximation to `ZetaSupport`

`EulerDense b`: for every compact `K` in `b < Re s < 1`, every `ε > 0` and every `P₀`, there are
`P ≥ P₀` and unimodular `θ` with `|∏_{p ≤ P} (1 − θ_p p^{-s})^{-1} − ζ(s)| < ε` on `K`. This is purely
deterministic (no measure, no limit in `T`): it is the denseness half of Bagchi's theorem, where
`Θ ≤ b` enters (Pecherskii rearrangement + a Bernstein-type lemma, applied to `log ζ`). NOT proved here.

`zetaSupport_of_eulerDense`: `EulerDense b ⇒ ZetaSupport b` for `b ≥ 1/2`; with
`BagchiReduction.stronglyRecurrent_of_zetaSupport`, `EulerDense b ⇒ StronglyRecurrent b`
(`stronglyRecurrent_of_eulerDense`).

Proof. On the torus of the primes `≤ N` take the box `B` of points `x` with `|e(x_p) − θ_p| < ρ` for
`p ≤ P`; its Haar measure `c₀ = ∏_{p ≤ P} |arc_p|` does not depend on `N`. Truncate every Euler factor
at `k > N` terms: `E_k = E_k^{≤P} · E_k^{>P}` (`RandomEuler.EK_mul`), `E_k = D_N(·, x) + (terms with
nOf > N)` (`RandomEuler.DT_eq_G`), `E_k^{>P} = 1 + (terms with nOf > P)` (`RandomEuler.G_sdiff_zero`).
On `B`, `E_k^{≤P}` is within `3ε'` of `ζ` (`norm_EA_sub_EK_le`, `norm_EA_sub_Eθ_le`, the hypothesis).
The weighted sup bound (`RandomSup.weighted_sup_bound`) with the weight `1_B` (whose coordinates the
`> P` exponents avoid) puts at most half of `B` where `|E_k^{>P} − 1| ≥ η` somewhere on `K`, once
`∑_{n > P} n^{-2σ'}` is small; the unweighted bound puts measure `≤ c₀/4` where `|E_k − D_N| ≥ ε'`, once
`∑_{n > N} n^{-2σ'}` is small. So `|D_N(·, x) − ζ| ≤ 5ε'` on `K` for `x` in a set of measure `≥ c₀/4`.
-/

open Complex Real Set Filter Topology MeasureTheory UnitAddTorus

noncomputable section

namespace LeanClassics.BagchiSupport

open LeanClassics.WeylPrimes LeanClassics.WeylDirichlet LeanClassics.RandomL2
  LeanClassics.RandomSup LeanClassics.RandomEuler LeanClassics.BagchiReduction
  LeanClassics.BagchiRecurrence

/-- The twisted Euler product over the primes `≤ P`. -/
def eulerP (P : ℕ) (θ : ℕ → ℂ) (s : ℂ) : ℂ := ∏ p ∈ primesLe P, (1 - θ p * (p : ℂ) ^ (-s))⁻¹

/-- **The deterministic approximation hypothesis.** -/
def EulerDense (b : ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ {s | b < s.re ∧ s.re < 1} → ∀ ε : ℝ, 0 < ε → ∀ P₀ : ℕ,
    ∃ P : ℕ, P₀ ≤ P ∧ ∃ θ : ℕ → ℂ, (∀ p, ‖θ p‖ = 1) ∧
      ∀ s ∈ K, ‖eulerP P θ s - riemannZeta s‖ < ε

lemma primesLe_filter {P N : ℕ} (hPN : P ≤ N) : (primesLe N).filter (· ≤ P) = primesLe P := by
  ext p
  simp only [primesLe, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hp⟩, hpP⟩; exact ⟨by omega, hp⟩
  · rintro ⟨hpP, hp⟩; exact ⟨⟨by omega, hp⟩, by omega⟩

lemma prod_reindex {R : Type*} [CommMonoid R] {P N : ℕ} (hPN : P ≤ N) (g : ℕ → R) :
    ∏ q : primesLe N, (if (q : ℕ) ≤ P then g q else 1) = ∏ p ∈ primesLe P, g p := by
  rw [Finset.prod_coe_sort (primesLe N) (fun q => if q ≤ P then g q else 1), ← Finset.prod_filter,
    primesLe_filter hPN]

lemma card_filter_le (N P : ℕ) :
    (Finset.univ.filter fun q : primesLe N => (q : ℕ) ≤ P).card ≤ P + 1 := by
  calc (Finset.univ.filter fun q : primesLe N => (q : ℕ) ≤ P).card
      ≤ (Finset.range (P + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun q => (q : ℕ)) (fun q hq => ?_)
          (fun a _ b _ h => Subtype.ext h)
        have := (Finset.mem_filter.mp hq).2
        simp only [Finset.coe_range, Set.mem_Iio]
        omega
    _ = P + 1 := Finset.card_range _

lemma Eθ_eq_eulerP {P N : ℕ} (hPN : P ≤ N) (θ : ℕ → ℂ) (s : ℂ) :
    Eθ (fun q : primesLe N => (q : ℕ) ≤ P) θ s = eulerP P θ s := by
  rw [Eθ, eulerP]
  exact prod_reindex hPN (fun p => (1 - θ p * (p : ℂ) ^ (-s))⁻¹)

/-- The arc `{y : |e(y) − θ| < ρ}`. -/
def arc (θ : ℂ) (ρ : ℝ) : Set UnitAddCircle := {y | ‖fourier 1 y - θ‖ < ρ}

lemma isOpen_arc (θ : ℂ) (ρ : ℝ) : IsOpen (arc θ ρ) :=
  isOpen_lt ((fourier 1).continuous.sub continuous_const).norm continuous_const

lemma arc_pos {θ : ℂ} (hθ : ‖θ‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < (AddCircle.haarAddCircle : Measure UnitAddCircle).real (arc θ ρ) := by
  set y0 : UnitAddCircle := ((Complex.arg θ / (2 * π) : ℝ) : UnitAddCircle)
  have hy0 : fourier 1 y0 = θ := by
    rw [fourier_coe_apply]
    have e : 2 * (π : ℂ) * I * ((1 : ℤ) : ℂ) * ((Complex.arg θ / (2 * π) : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
        (Complex.arg θ : ℂ) * I := by
      push_cast
      field_simp
    rw [e]
    have := Complex.norm_mul_exp_arg_mul_I θ
    rwa [hθ, Complex.ofReal_one, one_mul] at this
  have hmem : y0 ∈ arc θ ρ := by
    show ‖(fourier 1 y0 : ℂ) - θ‖ < ρ
    rw [hy0, sub_self, norm_zero]; exact hρ
  rw [measureReal_def]
  exact ENNReal.toReal_pos ((isOpen_arc θ ρ).measure_pos _ ⟨y0, hmem⟩).ne' (measure_ne_top _ _)

/-- The box weight: the indicator of the arcs around `θ_p` for `p ≤ P`, `1` elsewhere. -/
def boxW (N P : ℕ) (θ : ℕ → ℂ) (ρ : ℝ) : primesLe N → UnitAddCircle → ℝ :=
  fun q y => if (q : ℕ) ≤ P then (arc (θ q) ρ).indicator 1 y else 1

/-- The box. -/
def boxSet (N P : ℕ) (θ : ℕ → ℂ) (ρ : ℝ) : Set (UnitAddTorus (primesLe N)) :=
  {x | ∀ q : primesLe N, (q : ℕ) ≤ P → ‖fourier 1 (x q) - θ q‖ < ρ}

lemma measurable_boxW (N P : ℕ) (θ : ℕ → ℂ) (ρ : ℝ) (q : primesLe N) :
    Measurable (boxW N P θ ρ q) := by
  unfold boxW
  split_ifs
  · exact measurable_one.indicator (isOpen_arc _ _).measurableSet
  · exact measurable_const

lemma boxW_le (N P : ℕ) (θ : ℕ → ℂ) (ρ : ℝ) (q : primesLe N) (y : UnitAddCircle) :
    |boxW N P θ ρ q y| ≤ 1 := by
  unfold boxW
  split_ifs
  · by_cases hy : y ∈ arc (θ q) ρ <;> simp [hy]
  · simp

lemma boxW_nonneg (N P : ℕ) (θ : ℕ → ℂ) (ρ : ℝ) (q : primesLe N) (y : UnitAddCircle) :
    0 ≤ boxW N P θ ρ q y := by
  unfold boxW
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · exact zero_le_one

lemma boxW_eq_one (N P : ℕ) (θ : ℕ → ℂ) (ρ : ℝ) (q : primesLe N)
    (hq : q ∉ {q : primesLe N | (q : ℕ) ≤ P}) : boxW N P θ ρ q = 1 := by
  funext y
  simp only [boxW, Set.mem_ofPred_eq] at hq ⊢
  rw [if_neg hq]; rfl

lemma W_boxW (N P : ℕ) (θ : ℕ → ℂ) (ρ : ℝ) (x : UnitAddTorus (primesLe N)) :
    W (boxW N P θ ρ) x = (boxSet N P θ ρ).indicator 1 x := by
  by_cases hx : x ∈ boxSet N P θ ρ
  · rw [Set.indicator_of_mem hx, Pi.one_apply, W]
    refine Finset.prod_eq_one fun q _ => ?_
    unfold boxW
    split_ifs with hq
    · rw [Set.indicator_of_mem (show x q ∈ arc (θ q) ρ from hx q hq)]; rfl
    · rfl
  · rw [Set.indicator_of_notMem hx, W]
    simp only [boxSet, Set.mem_ofPred_eq, not_forall, not_lt] at hx
    obtain ⟨q, hq, hρ⟩ := hx
    refine Finset.prod_eq_zero (Finset.mem_univ q) ?_
    simp only [boxW, if_pos hq]
    exact Set.indicator_of_notMem (show x q ∉ arc (θ q) ρ from not_lt.mpr hρ) _

lemma isOpen_boxSet (N P : ℕ) (θ : ℕ → ℂ) (ρ : ℝ) : IsOpen (boxSet N P θ ρ) := by
  have e : boxSet N P θ ρ = ⋂ q : primesLe N,
      {x : UnitAddTorus (primesLe N) | (q : ℕ) ≤ P → ‖fourier 1 (x q) - θ q‖ < ρ} := by
    ext x; simp [boxSet]
  rw [e]
  refine isOpen_iInter_of_finite fun q => ?_
  by_cases hq : (q : ℕ) ≤ P
  · simp only [hq, true_implies]
    exact isOpen_lt (((fourier 1).continuous.comp (continuous_apply q)).sub
      continuous_const).norm continuous_const
  · simp [hq]

/-- The Haar measure of the box, independent of `N ≥ P`. -/
lemma integral_W_boxW {N P : ℕ} (hPN : P ≤ N) (θ : ℕ → ℂ) (ρ : ℝ) :
    ∫ x, W (boxW N P θ ρ) x ∂haarTorus (primesLe N) =
      ∏ p ∈ primesLe P, (AddCircle.haarAddCircle : Measure UnitAddCircle).real (arc (θ p) ρ) := by
  rw [integral_W, ← prod_reindex hPN]
  refine Finset.prod_congr rfl fun q _ => ?_
  unfold boxW
  split_ifs
  · exact integral_indicator_one (isOpen_arc _ _).measurableSet
  · simp

lemma integral_W_boxW_mul_indicator {N P : ℕ} (θ : ℕ → ℂ) (ρ : ℝ)
    {S : Set (UnitAddTorus (primesLe N))} (hS : MeasurableSet S) :
    ∫ x, W (boxW N P θ ρ) x * S.indicator 1 x ∂haarTorus (primesLe N) =
      (haarTorus (primesLe N)).real (boxSet N P θ ρ ∩ S) := by
  have e : (fun x => W (boxW N P θ ρ) x * S.indicator 1 x) =
      (boxSet N P θ ρ ∩ S).indicator 1 := by
    funext x
    rw [W_boxW, Set.inter_indicator_one]
    rfl
  rw [e, integral_indicator_one ((isOpen_boxSet N P θ ρ).measurableSet.inter hS)]

/-- **Pointwise assembly** (deterministic). -/
lemma key_pointwise {N P k : ℕ} (hNk : N < k) (K : Set ℂ) {θ : ℕ → ℂ}
    (x : UnitAddTorus (primesLe N)) (s : ℂ) (hsK : s ∈ K) {e η M1 : ℝ}
    (h1 : ‖G (box (fun _ => True) k \ expSet N) 1 nOf x s‖ < e)
    (h2 : ‖G (box (fun q : primesLe N => ¬((q : ℕ) ≤ P)) k \ {0}) 1 nOf x s‖ < η)
    (h3 : ‖EA (fun q : primesLe N => (q : ℕ) ≤ P) x s -
      EK (fun q : primesLe N => (q : ℕ) ≤ P) k x s‖ ≤ e)
    (h4 : ‖EA (fun q : primesLe N => (q : ℕ) ≤ P) x s -
      Eθ (fun q : primesLe N => (q : ℕ) ≤ P) θ s‖ ≤ e)
    (h5 : ‖Eθ (fun q : primesLe N => (q : ℕ) ≤ P) θ s - riemannZeta s‖ ≤ e)
    (hM1 : ‖riemannZeta s‖ + 3 * e ≤ M1) (hη : M1 * η ≤ e) :
    ‖DT N K x ⟨s, hsK⟩ - riemannZeta s‖ ≤ 5 * e := by
  set A : primesLe N → Prop := fun q => (q : ℕ) ≤ P
  have hk : 0 < k := by omega
  set g1 := G (box (fun _ => True) k \ expSet N) 1 nOf x s
  set g2 := G (box (fun q : primesLe N => ¬((q : ℕ) ≤ P)) k \ {0}) 1 nOf x s
  set a := EK A k x s
  have hall : EK (fun _ => True) k x s = DT N K x ⟨s, hsK⟩ + g1 := by
    rw [EK_eq_G, DT_eq_G]
    unfold G
    rw [← Finset.sum_sdiff (expSet_subset_box hNk), add_comm]
    rfl
  have hnot : EK (fun q => ¬A q) k x s = 1 + g2 := by
    rw [EK_eq_G]
    have := G_sdiff_zero (A := fun q : primesLe N => ¬((q : ℕ) ≤ P)) hk x s
    simp only [g2]
    rw [← this]; ring
  have hmul := EK_mul A k x s
  rw [hall, hnot] at hmul
  have hDT : DT N K x ⟨s, hsK⟩ = a * (1 + g2) - g1 := by rw [← hmul]; ring
  set ea := EA A x s
  set et := Eθ A θ s
  have ha : ‖a‖ ≤ M1 := by
    have t1 := norm_sub_norm_le a ea
    have t2 := norm_sub_norm_le ea et
    have t3 := norm_sub_norm_le et (riemannZeta s)
    have h3' : ‖a - ea‖ ≤ e := by rw [norm_sub_rev]; exact h3
    linarith
  have e2 : DT N K x ⟨s, hsK⟩ - riemannZeta s =
      -g1 + a * g2 + (a - ea) + (ea - et) + (et - riemannZeta s) := by rw [hDT]; ring
  rw [e2]
  have hag : ‖a * g2‖ ≤ e := by
    rw [norm_mul]
    calc ‖a‖ * ‖g2‖ ≤ M1 * η := mul_le_mul ha h2.le (norm_nonneg _) ((norm_nonneg _).trans ha)
      _ ≤ e := hη
  have h3' : ‖a - ea‖ ≤ e := by rw [norm_sub_rev]; exact h3
  calc ‖-g1 + a * g2 + (a - ea) + (ea - et) + (et - riemannZeta s)‖
      ≤ ‖-g1‖ + ‖a * g2‖ + ‖a - ea‖ + ‖ea - et‖ + ‖et - riemannZeta s‖ := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)
    _ ≤ e + e + e + e + e := by
        rw [norm_neg]
        gcongr
    _ = 5 * e := by ring

lemma sum_one_le_tl {N : ℕ} {σ₁ σ' : ℝ} (hσ' : σ' = (σ₁ + 1 / 2) / 2) (hσ₁ : 1 / 2 < σ₁)
    (S : Finset (primesLe N → ℤ)) (hS : ∀ m ∈ S, ∀ q, 0 ≤ m q) {L : ℕ}
    (hL : ∀ m ∈ S, L + 1 ≤ nOf m) :
    ∑ m ∈ S, ‖(1 : (primesLe N → ℤ) → ℂ) m‖ ^ 2 * (nOf m : ℝ) ^ (-(σ₁ + 1 / 2)) ≤
      LeanClassics.BohrMean.tl σ' L := by
  have hQ : ∀ p ∈ primesLe N, p.Prime := fun _ hp => prime_of_mem_primesLe hp
  have e : -(σ₁ + 1 / 2) = -(2 * σ') := by rw [hσ']; ring
  simp only [Pi.one_apply, norm_one, one_pow, one_mul, e]
  exact sum_nOf_le_tl hQ (by rw [hσ']; linarith) S hS hL

/-- **`EulerDense b ⇒ ZetaSupport b`** (`b ≥ 1/2`). -/
theorem zetaSupport_of_eulerDense {b : ℝ} (hb : 1 / 2 ≤ b) (h : EulerDense b) : ZetaSupport b := by
  intro K hK hKs ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨1, one_pos, Filter.Eventually.of_forall fun N => ?_⟩
    have : {x : UnitAddTorus (primesLe N) |
        ∀ s : (∅ : Set ℂ), ‖DT N ∅ x s - riemannZeta s‖ ≤ ε} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact fun s => absurd s.2 (Set.notMem_empty _)
    rw [this, measure_univ, ENNReal.ofReal_one]
  obtain ⟨s0, hs0K, hs0⟩ := hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
  set σ₁ := s0.re
  have hσ₁ : 1 / 2 < σ₁ := lt_of_le_of_lt hb (hKs hs0K).1
  have hσ₁0 : 0 < σ₁ := by linarith
  have hKσ : ∀ s ∈ K, σ₁ ≤ s.re := fun s hs => hs0 hs
  have hf : ContinuousOn riemannZeta K := fun s hs =>
    (differentiableAt_riemannZeta fun h1 => by
      have := (hKs hs).2; rw [h1] at this; simp at this).continuousAt.continuousWithinAt
  obtain ⟨Z0, hZ0⟩ := hK.exists_bound_of_continuousOn hf
  set e := min ε 1 / 5
  have he : 0 < e := by have := lt_min hε one_pos; positivity
  have h5e : 5 * e ≤ ε := by simp only [e]; linarith [min_le_left ε 1]
  set M1 := max Z0 0 + 3 * e + 1
  have hM1 : 0 < M1 := by have := le_max_right Z0 0; simp only [M1]; linarith
  set η2 := e / M1
  have hη2 : 0 < η2 := div_pos he hM1
  obtain ⟨C, hC0, hC⟩ := weighted_sup_bound hK hσ₁ hKσ
  set σ' := (σ₁ + 1 / 2) / 2 with hσ'def
  have hσ' : 1 / 2 < σ' := by simp only [σ']; linarith
  have htl : Tendsto (fun L => C / η2 * Real.sqrt (LeanClassics.BohrMean.tl σ' L)) atTop (𝓝 0) := by
    have := ((LeanClassics.BohrMean.tendsto_tl hσ').sqrt).const_mul (C / η2)
    simpa using this
  obtain ⟨P0, hP0⟩ := eventually_atTop.mp (htl.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨P, hP0P, θ, hθ, happrox⟩ := h K hK hKs e he P0
  set r := (2 : ℝ) ^ (-σ₁)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := r_lt_one hσ₁0
  set Mf := 1 / (1 - r)
  have hMf : 0 < Mf := div_pos one_pos (by linarith)
  set X : ℝ := ((P + 1 : ℕ) : ℝ) * Mf ^ 2 * Mf ^ (P + 1)
  have hX : 0 ≤ X := by positivity
  set r0 := e / (X + 1)
  have hr0' : 0 < r0 := div_pos he (by linarith)
  have hr0X : ((P + 1 : ℕ) : ℝ) * (r0 * Mf ^ 2) * Mf ^ (P + 1) ≤ e := by
    have : ((P + 1 : ℕ) : ℝ) * (r0 * Mf ^ 2) * Mf ^ (P + 1) = r0 * X := by simp only [X]; ring
    rw [this, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  set c0 := ∏ p ∈ primesLe P, (AddCircle.haarAddCircle : Measure UnitAddCircle).real (arc (θ p) r0)
  have hc0 : 0 < c0 := Finset.prod_pos fun p _ => arc_pos (hθ p) hr0'
  refine ⟨c0 / 4, by positivity, ?_⟩
  have htl' : Tendsto (fun L => C / e * Real.sqrt (LeanClassics.BohrMean.tl σ' L)) atTop (𝓝 0) := by
    have := ((LeanClassics.BohrMean.tendsto_tl hσ').sqrt).const_mul (C / e)
    simpa using this
  filter_upwards [eventually_ge_atTop P, htl'.eventually (ge_mem_nhds (by positivity : 0 < c0 / 4))]
    with N hPN hN
  have hk : Tendsto (fun k : ℕ => ((P + 1 : ℕ) : ℝ) * (r ^ k / (1 - r)) * Mf ^ (P + 1)) atTop
      (𝓝 0) := by
    have := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).div_const (1 - r)).const_mul
      ((P + 1 : ℕ) : ℝ)).mul_const (Mf ^ (P + 1))
    simpa using this
  obtain ⟨k, hNk, hkb⟩ := ((eventually_gt_atTop N).and (hk.eventually (ge_mem_nhds he))).exists
  have hQ : ∀ p ∈ primesLe N, p.Prime := fun _ hp => prime_of_mem_primesLe hp
  set μ := haarTorus (primesLe N)
  set bad1 := {x : UnitAddTorus (primesLe N) |
    ∃ s ∈ K, e ≤ ‖G (box (fun _ => True) k \ expSet N) 1 nOf x s‖}
  set bad2 := {x : UnitAddTorus (primesLe N) |
    ∃ s ∈ K, η2 ≤ ‖G (box (fun q : primesLe N => ¬((q : ℕ) ≤ P)) k \ {0}) 1 nOf x s‖}
  have hm1 : MeasurableSet bad1 :=
    (isClosed_bad _ _ (fun m _ => one_le_nOf hQ m) hK e).measurableSet
  have hm2 : MeasurableSet bad2 :=
    (isClosed_bad _ _ (fun m _ => one_le_nOf hQ m) hK η2).measurableSet
  -- the unweighted bad set
  have hb1 : μ.real bad1 ≤ c0 / 4 := by
    have hB := hC (primesLe N) (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => by simp)
      (fun _ _ => zero_le_one) ∅ (fun _ _ => rfl) (box (fun _ => True) k \ expSet N) 1 nOf
      (fun m _ => one_le_nOf hQ m) (fun _ _ _ hq => absurd hq (Set.notMem_empty _)) e he
    have hW1 : W (fun (_ : primesLe N) (_ : UnitAddCircle) => (1 : ℝ)) = fun _ => 1 := by
      funext x; simp [W]
    rw [hW1] at hB
    simp only [one_mul, integral_const, smul_eq_mul, mul_one, probReal_univ] at hB
    rw [integral_indicator_one hm1] at hB
    have hsum := sum_one_le_tl (N := N) hσ'def hσ₁ (box (fun _ => True) k \ expSet N)
      (fun m hm => nonneg_of_mem_box (Finset.mem_sdiff.mp hm).1) (L := N)
      (fun m hm => lt_nOf_of_mem_sdiff hm)
    calc μ.real bad1 ≤ _ := hB
      _ ≤ C / e * Real.sqrt (LeanClassics.BohrMean.tl σ' N) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) (div_nonneg hC0 he.le)
      _ ≤ c0 / 4 := hN
  -- the weighted bad set
  have hb2 : μ.real (boxSet N P θ r0 ∩ bad2) ≤ c0 / 2 := by
    have hB := hC (primesLe N) (boxW N P θ r0) (measurable_boxW N P θ r0) (boxW_le N P θ r0)
      (boxW_nonneg N P θ r0) {q | (q : ℕ) ≤ P} (boxW_eq_one N P θ r0)
      (box (fun q : primesLe N => ¬((q : ℕ) ≤ P)) k \ {0}) 1 nOf (fun m _ => one_le_nOf hQ m)
      (fun m hm q hq => (mem_box.mp (Finset.mem_sdiff.mp hm).1 q).2 (not_not.mpr hq)) η2 hη2
    rw [integral_W_boxW_mul_indicator θ r0 hm2, integral_W_boxW hPN θ r0] at hB
    have hsum := sum_one_le_tl (N := N) hσ'def hσ₁ (box (fun q : primesLe N => ¬((q : ℕ) ≤ P)) k \ {0})
      (fun m hm => nonneg_of_mem_box (Finset.mem_sdiff.mp hm).1) (L := P)
      (fun m hm => lt_nOf_of_upper hQ hm)
    have hP := hP0 P hP0P
    calc μ.real (boxSet N P θ r0 ∩ bad2) ≤ _ := hB
      _ ≤ C / η2 * (c0 * Real.sqrt (LeanClassics.BohrMean.tl σ' P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsum) hc0.le)
            (div_nonneg hC0 hη2.le)
      _ = c0 * (C / η2 * Real.sqrt (LeanClassics.BohrMean.tl σ' P)) := by ring
      _ ≤ c0 * (1 / 2) := mul_le_mul_of_nonneg_left hP.le hc0.le
      _ = c0 / 2 := by ring
  -- the box
  have hbox : μ.real (boxSet N P θ r0) = c0 := by
    have := integral_W_boxW hPN θ r0
    simp only [W_boxW] at this
    rwa [integral_indicator_one (isOpen_boxSet N P θ r0).measurableSet] at this
  -- the good set
  have hsub : boxSet N P θ r0 \ (bad1 ∪ bad2) ⊆
      {x | ∀ s : K, ‖DT N K x s - riemannZeta s‖ ≤ ε} := by
    rintro x ⟨hxB, hxb⟩ ⟨s, hsK⟩
    have hx1 : x ∉ bad1 := fun hh => hxb (Or.inl hh)
    have hx2 : x ∉ bad2 := fun hh => hxb (Or.inr hh)
    have hcard := card_filter_le N P
    refine le_trans (key_pointwise hNk K x s hsK (θ := θ) (M1 := M1) (η := η2) (P := P) ?_ ?_ ?_ ?_ ?_ ?_ ?_) h5e
    · exact not_le.mp fun hh => hx1 ⟨s, hsK, hh⟩
    · exact not_le.mp fun hh => hx2 ⟨s, hsK, hh⟩
    · exact (norm_EA_sub_EK_le hQ _ hcard hσ₁0 (hKσ s hsK) x k).trans hkb
    · exact (norm_EA_sub_Eθ_le hQ _ hcard hσ₁0 (hKσ s hsK) hθ hr0'.le x
        (fun q hq => (hxB q hq).le)).trans hr0X
    · rw [Eθ_eq_eulerP hPN θ s]; exact (happrox s hsK).le
    · have := hZ0 s hsK; have := le_max_left Z0 0; simp only [M1]; linarith
    · simp only [η2]; rw [mul_div_cancel₀ _ hM1.ne']
  refine le_trans ?_ (measure_mono hsub)
  apply ENNReal.ofReal_le_of_le_toReal
  rw [← measureReal_def]
  have hcov : boxSet N P θ r0 ⊆ (boxSet N P θ r0 \ (bad1 ∪ bad2)) ∪ (boxSet N P θ r0 ∩ bad2) ∪ bad1 := by
    intro x hx
    by_cases h1 : x ∈ bad1
    · exact Or.inr h1
    by_cases h2 : x ∈ bad2
    · exact Or.inl (Or.inr ⟨hx, h2⟩)
    · exact Or.inl (Or.inl ⟨hx, fun hh => hh.elim h1 h2⟩)
  have := (measureReal_mono (μ := μ) hcov (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    (add_le_add_left (measureReal_union_le _ _) _))
  linarith

/-- **`EulerDense b ⇒` Bagchi's strong recurrence on `b < Re s < 1`** (`b ≥ 1/2`). -/
theorem stronglyRecurrent_of_eulerDense {b : ℝ} (hb : 1 / 2 ≤ b) (h : EulerDense b) :
    StronglyRecurrent b :=
  stronglyRecurrent_of_zetaSupport hb (zetaSupport_of_eulerDense hb h)

end LeanClassics.BagchiSupport
