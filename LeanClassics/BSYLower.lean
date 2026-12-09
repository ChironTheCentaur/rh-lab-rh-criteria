/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BSYLower.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Under RH, (s − 1)ζ(s) is bounded below by a negative power of |s| on each half-plane Re s ≥ 1/2 + δ
(Balazard–Saias–Yor criterion, step RH ⇒ I = 0).

  log‖(s − 1)ζ(s)‖ ≥ −K − A log(2 + ‖s‖)    for Re s ≥ 1/2 + δ.

Regions: Re s ≥ 2 (PNT+'s 3-4-1 inequality `ZetaInvBound1`); 1 ≤ Re s ≤ 2, |Im s| large (PNT+
`ZetaInvBnd`, `ZetaInvBound2`); 1/2 + δ ≤ Re s ≤ 1, |Im s| large (under RH, `RHLogUniform`); and the
remaining compact rectangle, where (s − 1)ζ(s) is continuous and, under RH, zero-free.
-/
import LeanClassics.BSYMono
import LeanClassics.RHLogUniform
import Zeta23.RvM.ZetaGrowth

open Complex Real Set Filter Metric

noncomputable section

namespace LeanClassics.BSY

lemma norm_sub_one_ge_im (s : ℂ) : |s.im| ≤ ‖s - 1‖ := by
  have := Complex.abs_im_le_norm (s - 1); simpa using this

lemma log_two_add_norm_nonneg (s : ℂ) : 0 ≤ Real.log (2 + ‖s‖) :=
  Real.log_nonneg (by linarith [norm_nonneg s])

/-- Re s ≥ 2: −log‖ζ(s)‖ ≤ log(2 + ‖s‖) + 3. -/
lemma neg_log_zeta_le_of_two_le {s : ℂ} (hs : 2 ≤ s.re) :
    -Real.log ‖riemannZeta s‖ ≤ Real.log (2 + ‖s‖) + 3 := by
  set σ := s.re
  set t := s.im
  have hσ1 : 1 < σ := by linarith
  have hsd : s = (σ : ℂ) + t * I := (Complex.re_add_im s).symm
  have h := ZetaInvBound1 (t := t) hσ1
  rw [← hsd] at h
  -- bounds for ζ σ and ζ(σ + 2it)
  have hb1 : ‖riemannZeta (σ : ℂ)‖ ≤ 3 := by
    have := Zeta23.RvM.norm_riemannZeta_le_of_re_pos (s := (σ : ℂ)) (by simp; linarith)
      (by intro h; have := congrArg Complex.re h; simp at this; linarith)
    have h1 : 1 / ‖1 - (σ : ℂ)‖ ≤ 1 := by
      rw [show (1 : ℂ) - σ = ((1 - σ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by linarith), div_le_one (by linarith)]
      linarith
    have h2 : ‖(σ : ℂ)‖ / (σ : ℂ).re = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; simp; linarith
    linarith
  have hb2 : ‖riemannZeta ((σ : ℂ) + 2 * t * I)‖ ≤ 3 + ‖s‖ := by
    set u : ℂ := (σ : ℂ) + 2 * t * I
    have hure : u.re = σ := by simp [u]
    have := Zeta23.RvM.norm_riemannZeta_le_of_re_pos (s := u) (by rw [hure]; linarith)
      (by intro h; have := congrArg Complex.re h; rw [hure] at this; simp at this; linarith)
    have h1 : 1 / ‖1 - u‖ ≤ 1 := by
      rw [div_le_one (norm_pos_iff.mpr (by
        intro h; have := congrArg Complex.re h; simp [hure] at this; linarith))]
      have := Complex.abs_re_le_norm (1 - u)
      simp [hure] at this
      rw [abs_of_neg (by linarith)] at this
      linarith
    have h2 : ‖u‖ / u.re ≤ 1 + ‖s‖ := by
      rw [hure, div_le_iff₀ (by linarith)]
      have hu : ‖u‖ ≤ σ + 2 * |t| := by
        calc ‖u‖ ≤ ‖(σ : ℂ)‖ + ‖2 * (t : ℂ) * I‖ := norm_add_le _ _
          _ = σ + 2 * |t| := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
            simp [Complex.norm_real]
      have ht : |t| ≤ ‖s‖ := Complex.abs_im_le_norm s
      nlinarith [norm_nonneg s]
    linarith
  have hz : 0 < ‖riemannZeta s‖ := by
    rw [norm_pos_iff]; exact riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hprod : 1 / ‖riemannZeta s‖ ≤ 3 * (3 + ‖s‖) := by
    refine h.trans ?_
    have e1 : ‖riemannZeta (σ : ℂ)‖ ^ ((3 : ℝ) / 4) ≤ 3 := by
      calc ‖riemannZeta (σ : ℂ)‖ ^ ((3 : ℝ) / 4) ≤ (3 : ℝ) ^ ((3 : ℝ) / 4) :=
            Real.rpow_le_rpow (norm_nonneg _) hb1 (by norm_num)
        _ ≤ 3 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    have e2 : ‖riemannZeta ((σ : ℂ) + 2 * t * I)‖ ^ ((1 : ℝ) / 4) ≤ 3 + ‖s‖ := by
      calc ‖riemannZeta ((σ : ℂ) + 2 * t * I)‖ ^ ((1 : ℝ) / 4) ≤ (3 + ‖s‖) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (norm_nonneg _) hb2 (by norm_num)
        _ ≤ (3 + ‖s‖) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg s]) (by norm_num)
        _ = 3 + ‖s‖ := Real.rpow_one _
    exact mul_le_mul e1 e2 (by positivity) (by norm_num)
  have hlog : Real.log (1 / ‖riemannZeta s‖) ≤ Real.log (3 * (3 + ‖s‖)) :=
    Real.log_le_log (by positivity) hprod
  rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (by positivity)] at hlog
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have h4 : Real.log (3 + ‖s‖) ≤ Real.log 2 + Real.log (2 + ‖s‖) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith [norm_nonneg s])
  have h5 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  linarith

/-- ‖(s − 1)ζ(s)‖ = ‖s − 1‖‖ζ(s)‖ splits into logs when both factors are nonzero. -/
lemma log_norm_R_eq {s : ℂ} (hs1 : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    Real.log ‖riemannZeta₁ s‖ = Real.log ‖s - 1‖ + Real.log ‖riemannZeta s‖ := by
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have : riemannZeta₁ s = (s - 1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ hs1', one_mul]
  rw [this, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hs1') (norm_ne_zero_iff.mpr hz)]

/-- 1 ≤ Re s ≤ 2, |Im s| > 3: −log‖ζ(s)‖ ≤ K + 7 log(2 + ‖s‖) (PNT+). -/
lemma exists_neg_log_zeta_le_right : ∃ K : ℝ, ∀ s : ℂ, 1 ≤ s.re → s.re ≤ 2 → 3 < |s.im| →
    -Real.log ‖riemannZeta s‖ ≤ K + 7 * Real.log (2 + ‖s‖) := by
  obtain ⟨A₀, hA₀, C, hC, h1⟩ := ZetaInvBnd
  obtain ⟨C', hC', h2⟩ := ZetaInvBound2
  refine ⟨|Real.log C| + |Real.log C'| + |Real.log A₀|, fun s hσ1 hσ2 ht => ?_⟩
  set σ := s.re
  set t := s.im
  have hsd : s = (σ : ℂ) + t * I := (Complex.re_add_im s).symm
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hσ1
  have hzn : 0 < ‖riemannZeta s‖ := norm_pos_iff.mpr hz
  set L := Real.log |t| with hL
  have hL1 : 1 < L := by
    rw [hL]
    have h3 : (1 : ℝ) < Real.log 3 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact he
    exact lt_trans h3 (Real.log_lt_log (by norm_num) ht)
  have hL0 : 0 < L := by linarith
  have hLs : Real.log L ≤ Real.log (2 + ‖s‖) := by
    apply Real.log_le_log hL0
    have h1 : L ≤ |t| := by
      rw [hL]; have := Real.log_le_sub_one_of_pos (show 0 < |t| by linarith); linarith
    have h2 : |t| ≤ ‖s‖ := Complex.abs_im_le_norm s
    linarith
  have hneg : -Real.log ‖riemannZeta s‖ = Real.log (1 / ‖riemannZeta s‖) := by
    rw [one_div, Real.log_inv]
  rw [hneg]
  rcases lt_or_ge σ (1 + A₀ / L ^ 9) with hlt | hge
  · have hb := h1 σ t ht ⟨by
      have : 0 < A₀ / L ^ 9 := div_pos hA₀.1 (by positivity)
      linarith, hlt⟩
    rw [← hsd] at hb
    calc Real.log (1 / ‖riemannZeta s‖) ≤ Real.log (C * L ^ (7 : ℝ)) :=
          Real.log_le_log (by positivity) hb
      _ = Real.log C + 7 * Real.log L := by
          rw [Real.log_mul hC.ne' (by positivity), Real.log_rpow hL0]
      _ ≤ _ := by
          have := le_abs_self (Real.log C)
          have h0 := abs_nonneg (Real.log C'); have h0' := abs_nonneg (Real.log A₀)
          linarith
  · have hpos : 0 < A₀ / L ^ 9 := div_pos hA₀.1 (by positivity)
    have hσ : σ ∈ Ioc 1 2 := ⟨by linarith, hσ2⟩
    have hb := h2 hσ t ht
    rw [← hsd] at hb
    have hσ1' : 0 < σ - 1 := by linarith
    have hlogσ : Real.log A₀ - 9 * Real.log L ≤ Real.log (σ - 1) := by
      have := Real.log_le_log hpos (show A₀ / L ^ 9 ≤ σ - 1 by linarith)
      rw [Real.log_div hA₀.1.ne' (by positivity), Real.log_pow] at this
      push_cast at this; linarith
    calc Real.log (1 / ‖riemannZeta s‖)
        ≤ Real.log (C' * (σ - 1) ^ (-(3 : ℝ) / 4) * L ^ ((1 : ℝ) / 4)) :=
          Real.log_le_log (by positivity) hb
      _ = Real.log C' + (-(3 : ℝ) / 4) * Real.log (σ - 1) + (1 / 4) * Real.log L := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC'.ne' (by positivity),
            Real.log_rpow hσ1', Real.log_rpow hL0]
      _ ≤ _ := by
          have := le_abs_self (Real.log C'); have h0 := abs_nonneg (Real.log C)
          have h0' := neg_abs_le (Real.log A₀)
          have h0'' := abs_nonneg (Real.log A₀)
          have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1.le
          linarith

lemma rpow_le_one_add {x e : ℝ} (hx : 0 ≤ x) (he0 : 0 ≤ e) (he1 : e ≤ 1) : x ^ e ≤ 1 + x := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h he0; linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le he1
    rw [Real.rpow_one] at this; linarith

/-- Under RH, 1/2 + δ ≤ Re s ≤ 1 and |Im s| ≥ T: −log‖ζ(s)‖ ≤ K(1 + log(2 + ‖s‖)). -/
lemma exists_neg_log_zeta_le_mid (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ K T : ℝ, 0 ≤ K ∧ 4 ≤ T ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 1 → T ≤ |s.im| →
      -Real.log ‖riemannZeta s‖ ≤ K * (1 + Real.log (2 + ‖s‖)) := by
  obtain ⟨C, T, h⟩ := RHLogUniform.zeta_exp_bound_uniform hRH (σ₀ := 1 / 2 + δ) (by linarith) hδ
  refine ⟨|C|, max T 4, abs_nonneg C, le_max_right _ _, fun s hσ hσ1 ht => ?_⟩
  -- reduce to Im s ≥ 0 by conjugation
  have key : ∀ u : ℂ, u.re = s.re → max T 4 ≤ u.im → ‖u‖ = ‖s‖ →
      ‖riemannZeta u‖ = ‖riemannZeta s‖ →
      -Real.log ‖riemannZeta s‖ ≤ |C| * (1 + Real.log (2 + ‖s‖)) := by
    intro u hure huim hnu hn
    have hT : T ≤ u.im := le_trans (le_max_left _ _) huim
    have hu4 : 4 ≤ u.im := le_trans (le_max_right _ _) huim
    have hb := (h s.re hσ hσ1 u.im hT).2
    rw [show (s.re : ℂ) + u.im * I = u by rw [← hure]; exact Complex.re_add_im u, hn] at hb
    have hz : 0 < ‖riemannZeta s‖ := by
      rw [← hn]; exact norm_pos_iff.mpr (RHLindelof.zeta_ne_zero_of_RH hRH (by rw [hure]; linarith)
        (by intro h1; have := congrArg Complex.im h1; simp at this; linarith))
    have hlog : -Real.log ‖riemannZeta s‖ ≤ C * Real.log u.im ^ (2 - 2 * s.re + δ) := by
      rw [← Real.log_inv]
      have := Real.log_le_log (inv_pos.mpr hz) hb
      rwa [Real.log_exp] at this
    have hlu : 0 ≤ Real.log u.im := Real.log_nonneg (by linarith)
    have hpow : Real.log u.im ^ (2 - 2 * s.re + δ) ≤ 1 + Real.log u.im :=
      rpow_le_one_add hlu (by linarith) (by linarith)
    have hpow0 : 0 ≤ Real.log u.im ^ (2 - 2 * s.re + δ) := Real.rpow_nonneg hlu _
    have hus : Real.log u.im ≤ Real.log (2 + ‖s‖) := by
      apply Real.log_le_log (by linarith)
      have : u.im ≤ ‖s‖ := by
        rw [← hnu]; exact (le_abs_self _).trans (Complex.abs_im_le_norm u)
      linarith
    calc -Real.log ‖riemannZeta s‖ ≤ C * Real.log u.im ^ (2 - 2 * s.re + δ) := hlog
      _ ≤ |C| * Real.log u.im ^ (2 - 2 * s.re + δ) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hpow0
      _ ≤ |C| * (1 + Real.log (2 + ‖s‖)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C); linarith
  rcases le_or_gt 0 s.im with hs | hs
  · exact key s rfl (by rwa [abs_of_nonneg hs] at ht) rfl rfl
  · refine key ((starRingEnd ℂ) s) (by simp) ?_ (by simp) ?_
    · simp only [Complex.conj_im]; rwa [abs_of_neg hs] at ht
    · rw [riemannZeta_conj, Complex.norm_conj]

/-- Under RH, (s − 1)ζ(s) has no zero in Re s > 1/2. -/
lemma R_ne_zero_of_RH (hRH : RiemannHypothesis) {s : ℂ} (hs : 1 / 2 < s.re) : riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | hs1
  · rw [riemannZeta₁_one]; exact one_ne_zero
  · have : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
    rw [this]
    exact mul_ne_zero (sub_ne_zero.mpr hs1) (RHLindelof.zeta_ne_zero_of_RH hRH hs hs1)

/-- Under RH, on a compact rectangle 1/2 + δ ≤ Re s ≤ 2, |Im s| ≤ T, ‖(s − 1)ζ(s)‖ ≥ m > 0. -/
lemma exists_R_lower_compact (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (T : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 → |s.im| ≤ T → m ≤ ‖riemannZeta₁ s‖ := by
  set S : Set ℂ := {s | 1 / 2 + δ ≤ s.re} ∩ {s | s.re ≤ 2} ∩ {s | |s.im| ≤ T} with hS
  have hclosed : IsClosed S :=
    ((isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le Complex.continuous_re continuous_const)).inter
      (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2 + |T|)).subset ?_
    intro s hs
    rw [mem_closedBall, dist_zero_right]
    have hs1 : 1 / 2 + δ ≤ s.re := hs.1.1
    have hs2 : s.re ≤ 2 := hs.1.2
    have h1 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith, hs2⟩
    have h2 : |s.im| ≤ |T| := hs.2.trans (le_abs_self T)
    linarith [Complex.norm_le_abs_re_add_abs_im s]
  have hcpt : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  rcases S.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun s h1 h2 h3 => ?_⟩
    have : s ∈ S := ⟨⟨h1, h2⟩, h3⟩
    rw [he] at this; exact absurd this (Set.notMem_empty s)
  obtain ⟨s₀, hs₀, hmin⟩ := hcpt.exists_isMinOn hne
    (differentiable_riemannZeta₁.continuous.norm.continuousOn)
  have h0 : 1 / 2 + δ ≤ s₀.re := hs₀.1.1
  refine ⟨‖riemannZeta₁ s₀‖, norm_pos_iff.mpr (R_ne_zero_of_RH hRH (by linarith)),
    fun s h1 h2 h3 => hmin ⟨⟨h1, h2⟩, h3⟩⟩

/-- **Under RH, a polynomial lower bound for (s − 1)ζ(s) on Re s ≥ 1/2 + δ.** -/
theorem exists_log_norm_R_ge (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℂ, 1 / 2 + δ ≤ s.re →
      -K - K * Real.log (2 + ‖s‖) ≤ Real.log ‖riemannZeta₁ s‖ := by
  obtain ⟨K₂, hK₂⟩ := exists_neg_log_zeta_le_right
  obtain ⟨K₃, T, hK₃, hT, hmid⟩ := exists_neg_log_zeta_le_mid hRH hδ hδ1
  obtain ⟨m, hm, hcpt⟩ := exists_R_lower_compact hRH hδ T
  refine ⟨|K₂| + K₃ + |Real.log m| + 7, by positivity, fun s hs => ?_⟩
  have hl := log_two_add_norm_nonneg s
  set K := |K₂| + K₃ + |Real.log m| + 7 with hK
  have hK7 : 7 ≤ K := by rw [hK]; linarith [abs_nonneg K₂, abs_nonneg (Real.log m)]
  have hKl : 7 * Real.log (2 + ‖s‖) ≤ K * Real.log (2 + ‖s‖) := mul_le_mul_of_nonneg_right hK7 hl
  have hK3l : K₃ * Real.log (2 + ‖s‖) ≤ K * Real.log (2 + ‖s‖) := by
    apply mul_le_mul_of_nonneg_right _ hl; rw [hK]; linarith [abs_nonneg K₂, abs_nonneg (Real.log m)]
  have hK₂' := le_abs_self K₂
  have hlm := neg_abs_le (Real.log m)
  have hK0 := abs_nonneg K₂
  have hm0 := abs_nonneg (Real.log m)
  -- outside the compact rectangle, ‖s − 1‖ ≥ 1 and s ≠ 1
  have hsplit : ∀ c : ℝ, (‖s - 1‖ ≥ 1) → s ≠ 1 → riemannZeta s ≠ 0 →
      -Real.log ‖riemannZeta s‖ ≤ c → -c ≤ Real.log ‖riemannZeta₁ s‖ := by
    intro c h1 hs1 hz hc
    rw [log_norm_R_eq hs1 hz]
    have := Real.log_nonneg h1
    linarith
  have hs1 : ∀ c : ℝ, 1 ≤ ‖s - 1‖ → s ≠ 1 := by
    intro c h h1; rw [h1, sub_self, norm_zero] at h; linarith
  rcases le_or_gt 2 s.re with hre | hre
  · have h1 : 1 ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1); simp at this
      rw [abs_of_pos (by linarith)] at this; linarith
    have := hsplit _ h1 (hs1 0 h1) (riemannZeta_ne_zero_of_one_le_re (by linarith))
      (neg_log_zeta_le_of_two_le hre)
    linarith
  rcases le_or_gt |s.im| T with him | him
  · have := Real.log_le_log hm (hcpt s hs hre.le him)
    linarith
  · have h1 : 1 ≤ ‖s - 1‖ := by
      have := norm_sub_one_ge_im s; linarith
    have hne : s ≠ 1 := hs1 0 h1
    rcases le_or_gt s.re 1 with hre1 | hre1
    · have hz : riemannZeta s ≠ 0 := RHLindelof.zeta_ne_zero_of_RH hRH (by linarith) hne
      have := hsplit _ h1 hne hz (hmid s hs hre1 him.le)
      linarith
    · have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre1.le
      have := hsplit _ h1 hne hz (hK₂ s hre1.le hre.le (by linarith))
      linarith

end LeanClassics.BSY
