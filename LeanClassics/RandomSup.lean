/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/RandomSup.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.RandomL2

/-!
# Uniform-on-compacts bound for random Dirichlet polynomials on the finite torus

`G S a ν x s = ∑_{m ∈ S} a_m ν_m^{-s} e(m·x)` (exponent vectors `m : Q → ℤ`, integers `ν_m ≥ 1`).
`weighted_sup_bound`: for a compact `K ⊆ {Re s ≥ σ₁}`, `σ₁ > 1/2`, there is `C = C(K, σ₁)` such that for
every product weight `0 ≤ W ≤ 1` whose weighted coordinates the exponents avoid, and every `η > 0`,
`∫ W · 1{∃ s ∈ K, |G(x, s)| ≥ η} ≤ (C/η) (∫ W) (∑_{m ∈ S} |a_m|² ν_m^{-(σ₁ + 1/2)})^{1/2}`.

Proof: Cauchy's estimate on circles of radius `R = (σ₁ − 1/2)/2` around finitely many centres covering
`K` (`norm_le_circle'`, for any entire function), Markov, Fubini, the weighted Parseval identity
`RandomL2.integral_W_normSq` and AM–GM.
-/

open Complex Real Set Filter Topology MeasureTheory UnitAddTorus Metric

noncomputable section

namespace LeanClassics.RandomSup

open LeanClassics.WeylPrimes LeanClassics.RandomL2

variable {Q : Finset ℕ}

/-- The random Dirichlet polynomial `∑_{m ∈ S} a_m ν_m^{-s} e(m·x)`. -/
def G (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) (ν : (Q → ℤ) → ℕ) (x : UnitAddTorus Q) (s : ℂ) : ℂ :=
  ∑ m ∈ S, a m * (ν m : ℂ) ^ (-s) * mFourier m x

lemma norm_circleMap_sub {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) : ‖circleMap c R θ - c‖ = R := by
  rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR]

/-- **Cauchy's estimate on a circle** for an entire function: for `|w − c| < R/2`,
`|g(w)| ≤ (1/π) ∫_0^{2π} |g(c + Re^{iθ})| dθ`. -/
lemma norm_le_circle' {g : ℂ → ℂ} (hg : Differentiable ℂ g) {c w : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : dist w c < R / 2) :
    ‖g w‖ ≤ (1 / π) * ∫ θ in Icc 0 (2 * π), ‖g (circleMap c R θ)‖ := by
  have hwb : w ∈ ball c R := by rw [mem_ball]; linarith
  have hcont : ContinuousOn g (closedBall c R) := hg.continuous.continuousOn
  have hd : ∀ x ∈ ball c R \ ∅, DifferentiableAt ℂ g x := fun x _ => hg x
  have key :=
    Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty hwb hcont hd
  have hgc : Continuous fun θ => g (circleMap c R θ) :=
    hg.continuous.comp (continuous_circleMap c R)
  have hpt : ∀ θ, ‖deriv (circleMap c R) θ • ((circleMap c R θ - w)⁻¹ • g (circleMap c R θ))‖ ≤
      2 * ‖g (circleMap c R θ)‖ := by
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
    calc R * (‖circleMap c R θ - w‖⁻¹ * ‖g (circleMap c R θ)‖)
        ≤ R * (2 / R * ‖g (circleMap c R θ)‖) := by gcongr
      _ = 2 * ‖g (circleMap c R θ)‖ := by field_simp
  rw [← key, circleIntegral_def_Icc, norm_smul]
  have h2pi : ‖(2 * π * I : ℂ)⁻¹‖ = 1 / (2 * π) := by
    rw [norm_inv, norm_mul, norm_I, mul_one, norm_mul, Complex.norm_real, Complex.norm_two,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, one_div]
  rw [h2pi]
  have hint : Integrable (fun θ => 2 * ‖g (circleMap c R θ)‖) (volume.restrict (Icc 0 (2 * π))) :=
    ((continuous_const.mul hgc.norm).continuousOn.integrableOn_compact isCompact_Icc)
  have hle := norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
  rw [integral_const_mul] at hle
  calc 1 / (2 * π) * ‖∫ θ in Icc 0 (2 * π),
        deriv (circleMap c R) θ • (circleMap c R θ - w)⁻¹ • g (circleMap c R θ)‖
      ≤ 1 / (2 * π) * (2 * ∫ θ in Icc 0 (2 * π), ‖g (circleMap c R θ)‖) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = 1 / π * ∫ θ in Icc 0 (2 * π), ‖g (circleMap c R θ)‖ := by field_simp

lemma differentiable_G (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) {ν : (Q → ℤ) → ℕ}
    (hν : ∀ m ∈ S, 1 ≤ ν m) (x : UnitAddTorus Q) : Differentiable ℂ (G S a ν x) := by
  intro s
  unfold G
  refine DifferentiableAt.fun_sum fun m hm => ?_
  have hb : (ν m : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hν m hm))
  exact ((differentiableAt_const _).mul (differentiableAt_neg_iff.mpr differentiableAt_id
    |>.const_cpow (Or.inl hb))).mul (differentiableAt_const _)

lemma continuous_G_uncurry (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) {ν : (Q → ℤ) → ℕ}
    (hν : ∀ m ∈ S, 1 ≤ ν m) : Continuous fun p : UnitAddTorus Q × ℂ => G S a ν p.1 p.2 := by
  unfold G
  refine continuous_finsetSum _ fun m hm => ?_
  have hb : (ν m : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hν m hm))
  have : NeZero (ν m : ℂ) := ⟨hb⟩
  exact (continuous_const.mul ((continuous_const_cpow _).comp continuous_snd.neg)).mul
    ((mFourier m).continuous.comp continuous_fst)

lemma continuous_G_left (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) (ν : (Q → ℤ) → ℕ) (z : ℂ) :
    Continuous fun x => G S a ν x z := by
  unfold G
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (mFourier m).continuous

/-- `|G(x, s)| ≤ ∑ |a_m|` for `Re s ≥ 0`. -/
lemma norm_G_le (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) {ν : (Q → ℤ) → ℕ}
    (hν : ∀ m ∈ S, 1 ≤ ν m) (x : UnitAddTorus Q) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖G S a ν x s‖ ≤ ∑ m ∈ S, ‖a m‖ := by
  unfold G
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_mul, norm_natCast_cpow_of_pos (hν m hm)]
  have h1 : (ν m : ℝ) ^ (-s).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hν m hm) (by simp [hs])
  have h2 : ‖mFourier m x‖ ≤ 1 := (mFourier m).norm_coe_le_norm x |>.trans_eq mFourier_norm
  calc ‖a m‖ * (ν m : ℝ) ^ (-s).re * ‖mFourier m x‖ ≤ ‖a m‖ * 1 * 1 := by gcongr
    _ = ‖a m‖ := by ring

/-- Mean square at a point: `∫ W |G(x, z)|² = (∫ W) ∑ |a_m|² ν_m^{-2 Re z}`. -/
lemma integral_W_normSq_G {w : Q → UnitAddCircle → ℝ} (hw : ∀ q, Measurable (w q))
    (hb : ∀ q y, |w q y| ≤ 1) {Z : Set Q} (hZ : ∀ q ∉ Z, w q = 1)
    (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) {ν : (Q → ℤ) → ℕ} (hν : ∀ m ∈ S, 1 ≤ ν m)
    (hS : ∀ m ∈ S, ∀ q ∈ Z, m q = 0) (z : ℂ) :
    ∫ x, W w x * ‖G S a ν x z‖ ^ 2 ∂haarTorus Q =
      (∫ x, W w x ∂haarTorus Q) * ∑ m ∈ S, ‖a m‖ ^ 2 * (ν m : ℝ) ^ (-2 * z.re) := by
  have := integral_W_normSq hw hb hZ S (fun m => a m * (ν m : ℂ) ^ (-z)) hS
  simp only [G]
  rw [this]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [norm_mul, norm_natCast_cpow_of_pos (hν m hm), mul_pow,
    ← Real.rpow_natCast ((ν m : ℝ) ^ (-z).re) 2, ← Real.rpow_mul (by positivity)]
  congr 2
  simp only [Complex.neg_re, Nat.cast_ofNat]
  ring

/-- From `X ≤ λA/2 + ASg/(2λ)` for every `λ > 0` to `X ≤ A √Sg`. -/
lemma le_of_forall_amgm {X A Sg : ℝ} (hA : 0 ≤ A) (hSg : 0 ≤ Sg)
    (h : ∀ lam : ℝ, 0 < lam → X ≤ lam / 2 * A + A * Sg / (2 * lam)) : X ≤ A * Real.sqrt Sg := by
  rcases hSg.eq_or_lt with h0 | hpos
  · subst h0
    simp only [Real.sqrt_zero, mul_zero, zero_div, add_zero] at h ⊢
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rcases hA.eq_or_lt with hA0 | hApos
    · have := h 1 one_pos; rw [← hA0] at this; linarith
    · have := h (2 * ε / A) (by positivity)
      have e : 2 * ε / A / 2 * A = ε := by field_simp
      linarith
  · have hs := Real.sqrt_pos.mpr hpos
    have := h (Real.sqrt Sg) hs
    have h2 := Real.mul_self_sqrt hSg
    have e : A * Sg / (2 * Real.sqrt Sg) = Real.sqrt Sg / 2 * A := by
      calc A * Sg / (2 * Real.sqrt Sg) = A * (Real.sqrt Sg * Real.sqrt Sg) / (2 * Real.sqrt Sg) := by
            rw [h2]
        _ = _ := by field_simp
    linarith

/-- First moment at a point: `∫ W |G(x, z)| ≤ (∫ W) (∑ |a_m|² ν_m^{-2 Re z})^{1/2}`. -/
lemma integral_W_norm_G_le {w : Q → UnitAddCircle → ℝ} (hw : ∀ q, Measurable (w q))
    (hb : ∀ q y, |w q y| ≤ 1) (hw0 : ∀ q y, 0 ≤ w q y) {Z : Set Q} (hZ : ∀ q ∉ Z, w q = 1)
    (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) {ν : (Q → ℤ) → ℕ} (hν : ∀ m ∈ S, 1 ≤ ν m)
    (hS : ∀ m ∈ S, ∀ q ∈ Z, m q = 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ∫ x, W w x * ‖G S a ν x z‖ ∂haarTorus Q ≤
      (∫ x, W w x ∂haarTorus Q) *
        Real.sqrt (∑ m ∈ S, ‖a m‖ ^ 2 * (ν m : ℝ) ^ (-2 * z.re)) := by
  have hW0 : ∀ x, 0 ≤ W w x := fun x => Finset.prod_nonneg fun q _ => hw0 q _
  have hWm := measurable_W hw
  have hGc : Continuous fun x => G S a ν x z := continuous_G_left S a ν z
  have hbd : ∀ x, ‖G S a ν x z‖ ≤ ∑ m ∈ S, ‖a m‖ := fun x => norm_G_le S a hν x hz
  have hint1 : Integrable (fun x => W w x * ‖G S a ν x z‖) (haarTorus Q) :=
    Integrable.of_bound (hWm.mul hGc.norm.measurable).aestronglyMeasurable (∑ m ∈ S, ‖a m‖)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 x), abs_norm]
        calc W w x * ‖G S a ν x z‖ ≤ 1 * ∑ m ∈ S, ‖a m‖ :=
              mul_le_mul (abs_le.mp (abs_W_le hb x)).2 (hbd x) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _)
  have hintW : Integrable (W w) (haarTorus Q) :=
    Integrable.of_bound hWm.aestronglyMeasurable 1
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact abs_W_le hb x)
  have hint2 : Integrable (fun x => W w x * ‖G S a ν x z‖ ^ 2) (haarTorus Q) :=
    Integrable.of_bound (hWm.mul (hGc.norm.measurable.pow_const 2)).aestronglyMeasurable
      ((∑ m ∈ S, ‖a m‖) ^ 2) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 x), abs_of_nonneg (by positivity)]
        calc W w x * ‖G S a ν x z‖ ^ 2 ≤ 1 * (∑ m ∈ S, ‖a m‖) ^ 2 :=
              mul_le_mul (abs_le.mp (abs_W_le hb x)).2
                (pow_le_pow_left₀ (norm_nonneg _) (hbd x) 2) (by positivity) zero_le_one
          _ = _ := one_mul _)
  refine le_of_forall_amgm (integral_nonneg hW0)
    (Finset.sum_nonneg fun m _ => by positivity) fun lam hlam => ?_
  have hpt : ∀ x, W w x * ‖G S a ν x z‖ ≤
      lam / 2 * W w x + 1 / (2 * lam) * (W w x * ‖G S a ν x z‖ ^ 2) := by
    intro x
    have h1 : 0 ≤ (‖G S a ν x z‖ - lam) ^ 2 := sq_nonneg _
    have h2 : ‖G S a ν x z‖ ≤ lam / 2 + ‖G S a ν x z‖ ^ 2 / (2 * lam) := by
      rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    calc W w x * ‖G S a ν x z‖ ≤ W w x * (lam / 2 + ‖G S a ν x z‖ ^ 2 / (2 * lam)) :=
          mul_le_mul_of_nonneg_left h2 (hW0 x)
      _ = _ := by ring
  calc ∫ x, W w x * ‖G S a ν x z‖ ∂haarTorus Q
      ≤ ∫ x, (lam / 2 * W w x + 1 / (2 * lam) * (W w x * ‖G S a ν x z‖ ^ 2)) ∂haarTorus Q :=
        integral_mono hint1 ((hintW.const_mul _).add (hint2.const_mul _)) hpt
    _ = lam / 2 * (∫ x, W w x ∂haarTorus Q) +
          1 / (2 * lam) * ∫ x, W w x * ‖G S a ν x z‖ ^ 2 ∂haarTorus Q := by
        rw [integral_add (hintW.const_mul _) (hint2.const_mul _), integral_const_mul,
          integral_const_mul]
    _ = _ := by
        rw [integral_W_normSq_G hw hb hZ S a hν hS z]; ring


lemma continuous_G_circle (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) {ν : (Q → ℤ) → ℕ}
    (hν : ∀ m ∈ S, 1 ≤ ν m) (c : ℂ) (R : ℝ) :
    Continuous fun p : UnitAddTorus Q × ℝ => G S a ν p.1 (circleMap c R p.2) := by
  unfold G
  refine continuous_finsetSum _ fun m hm => ?_
  have hb : (ν m : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hν m hm))
  have : NeZero (ν m : ℂ) := ⟨hb⟩
  exact (continuous_const.mul ((continuous_const_cpow _).comp
    ((continuous_circleMap c R).comp continuous_snd).neg)).mul
    ((mFourier m).continuous.comp continuous_fst)

lemma isClosed_bad (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) {ν : (Q → ℤ) → ℕ}
    (hν : ∀ m ∈ S, 1 ≤ ν m) {K : Set ℂ} (hK : IsCompact K) (η : ℝ) :
    IsClosed {x : UnitAddTorus Q | ∃ s ∈ K, η ≤ ‖G S a ν x s‖} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hc : Continuous fun p : UnitAddTorus Q × K => G S a ν p.1 p.2 := by
    unfold G
    refine continuous_finsetSum _ fun m hm => ?_
    have hb : (ν m : ℂ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hν m hm))
    have : NeZero (ν m : ℂ) := ⟨hb⟩
    exact (continuous_const.mul ((continuous_const_cpow _).comp
      (continuous_subtype_val.comp continuous_snd).neg)).mul
      ((mFourier m).continuous.comp continuous_fst)
  have hcl : IsClosed {p : UnitAddTorus Q × K | η ≤ ‖G S a ν p.1 p.2‖} :=
    isClosed_le continuous_const hc.norm
  have e : {x : UnitAddTorus Q | ∃ s ∈ K, η ≤ ‖G S a ν x s‖} =
      Prod.fst '' {p : UnitAddTorus Q × K | η ≤ ‖G S a ν p.1 p.2‖} := by
    ext x
    constructor
    · rintro ⟨s, hs, h⟩; exact ⟨(x, ⟨s, hs⟩), h, rfl⟩
    · rintro ⟨⟨y, s⟩, h, rfl⟩; exact ⟨s, s.2, h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ hcl

/-- The circle average, weighted: `∫_x ∫_{θ ∈ [0, 2π]} W(x) |G(x, c + Re^{iθ})| ≤ 2π (∫ W) √Σ` when the
circle lies in `Re z ≥ σ' ≥ 0`, `Σ = ∑ |a_m|² ν_m^{-2σ'}`. -/
lemma integral_circle_le {w : Q → UnitAddCircle → ℝ} (hw : ∀ q, Measurable (w q))
    (hb : ∀ q y, |w q y| ≤ 1) (hw0 : ∀ q y, 0 ≤ w q y) {Z : Set Q} (hZ : ∀ q ∉ Z, w q = 1)
    (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) {ν : (Q → ℤ) → ℕ} (hν : ∀ m ∈ S, 1 ≤ ν m)
    (hS : ∀ m ∈ S, ∀ q ∈ Z, m q = 0) {c : ℂ} {R σ' : ℝ} (hσ' : 0 ≤ σ')
    (hcirc : ∀ θ, σ' ≤ (circleMap c R θ).re) :
    (∫ x, (∫ θ in Icc 0 (2 * π), W w x * ‖G S a ν x (circleMap c R θ)‖) ∂haarTorus Q) ≤
      2 * π * ((∫ x, W w x ∂haarTorus Q) *
        Real.sqrt (∑ m ∈ S, ‖a m‖ ^ 2 * (ν m : ℝ) ^ (-2 * σ'))) ∧
    Integrable (fun x => ∫ θ in Icc 0 (2 * π), W w x * ‖G S a ν x (circleMap c R θ)‖)
      (haarTorus Q) := by
  have hW0 : ∀ x, 0 ≤ W w x := fun x => Finset.prod_nonneg fun q _ => hw0 q _
  set f : UnitAddTorus Q × ℝ → ℝ := fun p => W w p.1 * ‖G S a ν p.1 (circleMap c R p.2)‖
  have hfm : Measurable f :=
    ((measurable_W hw).comp measurable_fst).mul (continuous_G_circle S a hν c R).norm.measurable
  have hfi : Integrable f ((haarTorus Q).prod (volume.restrict (Icc 0 (2 * π)))) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (∑ m ∈ S, ‖a m‖)
      (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 _), abs_norm]
    calc W w p.1 * ‖G S a ν p.1 (circleMap c R p.2)‖ ≤ 1 * ∑ m ∈ S, ‖a m‖ :=
          mul_le_mul (abs_le.mp (abs_W_le hb _)).2
            (norm_G_le S a hν _ (hσ'.trans (hcirc p.2))) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨?_, hfi.integral_prod_left⟩
  have hswap := integral_integral_swap (f := fun x θ => f (x, θ)) hfi
  simp only [f] at hswap
  rw [hswap]
  set B := (∫ x, W w x ∂haarTorus Q) *
    Real.sqrt (∑ m ∈ S, ‖a m‖ ^ 2 * (ν m : ℝ) ^ (-2 * σ'))
  have hpt : ∀ θ, ∫ x, W w x * ‖G S a ν x (circleMap c R θ)‖ ∂haarTorus Q ≤ B := by
    intro θ
    refine (integral_W_norm_G_le hw hb hw0 hZ S a hν hS (hσ'.trans (hcirc θ))).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun m hm => ?_))
      (integral_nonneg hW0)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast hν m hm) (by linarith [hcirc θ])) (by positivity)
  calc ∫ θ in Icc 0 (2 * π), ∫ x, W w x * ‖G S a ν x (circleMap c R θ)‖ ∂haarTorus Q
      ≤ ∫ θ in Icc 0 (2 * π), B :=
        integral_mono_of_nonneg (Eventually.of_forall fun θ =>
          integral_nonneg fun x => mul_nonneg (hW0 x) (norm_nonneg _))
          (integrable_const B) (Eventually.of_forall hpt)
    _ = 2 * π * B := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by positivity), smul_eq_mul]; ring

/-- **Weighted sup bound in measure on a compact set.** -/
theorem weighted_sup_bound {K : Set ℂ} (hK : IsCompact K) {σ₁ : ℝ} (hσ : 1 / 2 < σ₁)
    (hKσ : ∀ s ∈ K, σ₁ ≤ s.re) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Finset ℕ) (w : Q → UnitAddCircle → ℝ), (∀ q, Measurable (w q)) →
      (∀ q y, |w q y| ≤ 1) → (∀ q y, 0 ≤ w q y) → ∀ Z : Set Q, (∀ q ∉ Z, w q = 1) →
      ∀ (S : Finset (Q → ℤ)) (a : (Q → ℤ) → ℂ) (ν : (Q → ℤ) → ℕ), (∀ m ∈ S, 1 ≤ ν m) →
      (∀ m ∈ S, ∀ q ∈ Z, m q = 0) → ∀ η : ℝ, 0 < η →
      ∫ x, W w x * {x | ∃ s ∈ K, η ≤ ‖G S a ν x s‖}.indicator 1 x ∂haarTorus Q ≤
        C / η * ((∫ x, W w x ∂haarTorus Q) *
          Real.sqrt (∑ m ∈ S, ‖a m‖ ^ 2 * (ν m : ℝ) ^ (-(σ₁ + 1 / 2)))) := by
  set R := (σ₁ - 1 / 2) / 2 with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK (e := R / 2) (by positivity)
  set T := htf.toFinset
  refine ⟨2 * T.card, by positivity, ?_⟩
  intro Q w hw hb hw0 Z hZ S a ν hν hS η hη
  have hW0 : ∀ x, 0 ≤ W w x := fun x => Finset.prod_nonneg fun q _ => hw0 q _
  set σ' := (σ₁ + 1 / 2) / 2
  have hcirc : ∀ c ∈ T, ∀ θ, σ' ≤ (circleMap c R θ).re := by
    intro c hc θ
    have hcK : c ∈ K := htK (htf.mem_toFinset.mp hc)
    have h1 := abs_le.mp (show |(circleMap c R θ).re - c.re| ≤ R from by
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (norm_circleMap_sub hR0.le θ).le)
    have := hKσ c hcK
    simp only [σ', hR] at h1 ⊢
    linarith [h1.1]
  have hσ'0 : 0 ≤ σ' := by simp only [σ']; linarith
  have hex : -(σ₁ + 1 / 2) = -2 * σ' := by simp only [σ']; ring
  rw [hex]
  set B := (∫ x, W w x ∂haarTorus Q) * Real.sqrt (∑ m ∈ S, ‖a m‖ ^ 2 * (ν m : ℝ) ^ (-2 * σ'))
  set hc : ℂ → UnitAddTorus Q → ℝ := fun c x =>
    ∫ θ in Icc 0 (2 * π), W w x * ‖G S a ν x (circleMap c R θ)‖
  have hpt : ∀ x, W w x * {x | ∃ s ∈ K, η ≤ ‖G S a ν x s‖}.indicator 1 x ≤
      1 / η * ∑ c ∈ T, 1 / π * hc c x := by
    intro x
    by_cases hx : x ∈ {x | ∃ s ∈ K, η ≤ ‖G S a ν x s‖}
    · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
      obtain ⟨s, hsK, hs⟩ := hx
      obtain ⟨c, hct, hsc⟩ := Set.mem_iUnion₂.mp (hcov hsK)
      have hcT : c ∈ T := htf.mem_toFinset.mpr hct
      have hcirc_le := norm_le_circle' (differentiable_G S a hν x) hR0 (mem_ball.mp hsc)
      have hterm : W w x * ‖G S a ν x s‖ ≤ 1 / π * hc c x := by
        simp only [hc]
        rw [integral_const_mul]
        calc W w x * ‖G S a ν x s‖
            ≤ W w x * ((1 / π) * ∫ θ in Icc 0 (2 * π), ‖G S a ν x (circleMap c R θ)‖) :=
              mul_le_mul_of_nonneg_left hcirc_le (hW0 x)
          _ = _ := by ring
      have hnn : ∀ c ∈ T, 0 ≤ 1 / π * hc c x := fun c _ => by
        refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun θ _ =>
          mul_nonneg (hW0 x) (norm_nonneg _))
      have hsum := Finset.single_le_sum hnn hcT
      calc W w x ≤ W w x * ‖G S a ν x s‖ / η := by
            rw [le_div_iff₀ hη]; exact mul_le_mul_of_nonneg_left hs (hW0 x)
        _ ≤ (1 / π * hc c x) / η := div_le_div_of_nonneg_right hterm hη.le
        _ ≤ (∑ c ∈ T, 1 / π * hc c x) / η := div_le_div_of_nonneg_right hsum hη.le
        _ = 1 / η * ∑ c ∈ T, 1 / π * hc c x := by ring
    · rw [Set.indicator_of_notMem hx, mul_zero]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Icc fun θ _ => mul_nonneg (hW0 x) (norm_nonneg _)))
  have hres := fun c (hc' : c ∈ T) =>
    integral_circle_le hw hb hw0 hZ S a hν hS hσ'0 (hcirc c hc')
  have hint : Integrable (fun x => 1 / η * ∑ c ∈ T, 1 / π * hc c x) (haarTorus Q) :=
    (integrable_finsetSum _ fun c hc' => (hres c hc').2.const_mul _).const_mul _
  calc ∫ x, W w x * {x | ∃ s ∈ K, η ≤ ‖G S a ν x s‖}.indicator 1 x ∂haarTorus Q
      ≤ ∫ x, 1 / η * ∑ c ∈ T, 1 / π * hc c x ∂haarTorus Q :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (hW0 x)
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)) hint (Eventually.of_forall hpt)
    _ = 1 / η * ∑ c ∈ T, 1 / π * ∫ x, hc c x ∂haarTorus Q := by
        rw [integral_const_mul, integral_finsetSum _ fun c hc' => (hres c hc').2.const_mul _,
          Finset.sum_congr rfl fun c _ => integral_const_mul _ _]
    _ ≤ 1 / η * ∑ c ∈ T, 1 / π * (2 * π * B) := by
        gcongr with c hc'
        exact (hres c hc').1
    _ = 2 * T.card / η * B := by
        rw [Finset.sum_const, nsmul_eq_mul]; field_simp

end LeanClassics.RandomSup
