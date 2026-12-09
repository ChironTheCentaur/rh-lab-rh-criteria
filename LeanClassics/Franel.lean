/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/Franel.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.Farey
import LeanClassics.LiouvilleRH

open Filter Asymptotics Finset MeasureTheory Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-!
# Franel's and Landau's criteria, both ways

`Farey.lean` proves the easy directions (a Franel or Landau bound implies RH). This file proves
the converses, so both criteria become equivalences:

* `riemannHypothesis_iff_franel_bound`: RH ⇔ `∑_ν (r_ν − ν/Φ)² = O(N^{−1+ε})` for every ε > 0;
* `riemannHypothesis_iff_landau_bound`: RH ⇔ `∑_ν |r_ν − ν/Φ| = O(N^{1/2+ε})` for every ε > 0.

The route is Franel's (1924), as in Edwards, *Riemann's Zeta Function*, ch. 12:

1. `integral_fract_mul_fract`: `∫₀¹ {mx}{nx} dx = 1/4 + gcd(m,n)²/(12mn)`;
2. `C_eq`: the Farey counting function is `C(x) = ∑_{e ≤ N} ⌊ex⌋ M(N/e)`, so
   `E(x) = C(x) − Φx = −∑_e M(N/e) {ex}` on `[0, 1]`;
3. `integral_Ef_sq_le`: a Mertens bound `|M(n)| ≤ K n^θ` (θ > 1/2) gives
   `∫₀¹ E² ≤ 1/4 + Z N^{2θ}`;
4. `D2_le`: since Farey points are `1/N²` apart, `Φ² ∑_ν δ_ν² ≤ 2N² ∫₀¹ E² + 2Φ`;
5. `Phi_eventually`: `Φ(N) ≥ N²/16` eventually, from `Φ = ∑_d μ(d) T(⌊N/d⌋)`;
6. RH gives the Mertens bound (`MertensRH.mertens_bound_of_riemannHypothesis`), hence
   Franel's bound, and Landau's follows by Cauchy–Schwarz (`Farey.D_sq_le`).
-/

noncomputable section

namespace LeanClassics.Franel

/-! ### The sawtooth correlation ∫₀¹ {mx}{nx} dx = 1/4 + gcd(m,n)²/(12mn) -/

/-- P(t) = t² − t + 1/6. -/
def Pp (t : ℝ) : ℝ := t ^ 2 - t + 1 / 6

/-- R(t) = t³/3 − t²/2 + t/6, a primitive of P with R(0) = R(1) = 0. -/
def Rp (t : ℝ) : ℝ := t ^ 3 / 3 - t ^ 2 / 2 + t / 6

lemma continuous_Pp_fract : Continuous fun t : ℝ => Pp (Int.fract t) :=
  ContinuousOn.comp_fract'' (f := Pp) (by unfold Pp; fun_prop) (by norm_num [Pp])

lemma continuous_Rp_fract : Continuous fun t : ℝ => Rp (Int.fract t) :=
  ContinuousOn.comp_fract'' (f := Rp) (by unfold Rp; fun_prop) (by norm_num [Rp])

/-- Right derivative of `z ↦ g({bz})`. -/
lemma hasDerivWithinAt_comp_fract {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) {b : ℝ}
    (hb : 0 < b) (y : ℝ) :
    HasDerivWithinAt (fun z => g (Int.fract (b * z))) (g' (Int.fract (b * y)) * b)
      (Set.Ioi y) y := by
  set k : ℤ := ⌊b * y⌋ with hk
  have h1 : HasDerivAt (fun z => g (b * z - k)) (g' (b * y - k) * b) y := by
    have := (hg (b * y - k)).comp y (((hasDerivAt_id y).const_mul b).sub_const (k : ℝ))
    simpa [Function.comp_def] using this
  have hfr : Int.fract (b * y) = b * y - k := rfl
  rw [hfr]
  refine h1.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [← hfr])
  have hlt : b * y < k + 1 := Int.lt_floor_add_one _
  have hev : ∀ᶠ z in 𝓝[>] y, b * z < k + 1 := by
    have hc : Tendsto (fun z => b * z) (𝓝[>] y) (𝓝 (b * y)) :=
      ((continuous_const.mul continuous_id).tendsto y).mono_left nhdsWithin_le_nhds
    exact hc.eventually (gt_mem_nhds hlt)
  filter_upwards [hev, self_mem_nhdsWithin] with z hz hz'
  have hfl : ⌊b * z⌋ = k := by
    rw [Int.floor_eq_iff]
    refine ⟨?_, hz⟩
    have h2 := Int.floor_le (b * y)
    have h3 : b * y < b * z := mul_lt_mul_of_pos_left hz' hb
    rw [← hk] at h2
    linarith
  simp only [Int.fract, hfl]

lemma hasDerivAt_Pp (t : ℝ) : HasDerivAt Pp (2 * t - 1) t := by
  show HasDerivAt (fun t : ℝ => t ^ 2 - t + 1 / 6) _ t
  have h := ((hasDerivAt_pow 2 t).sub (hasDerivAt_id' t)).add_const (1 / 6 : ℝ)
  exact h.congr_deriv (by norm_num)

lemma hasDerivAt_Rp (t : ℝ) : HasDerivAt Rp (Pp t) t := by
  show HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 2 / 2 + t / 6) _ t
  have h := (((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_pow 2 t).div_const 2)).add
    ((hasDerivAt_id' t).div_const 6)
  exact h.congr_deriv (by simp only [Pp]; norm_num)

lemma measurable_fract_mul (c : ℝ) : Measurable fun y : ℝ => Int.fract (c * y) :=
  measurable_fract.comp (measurable_const.mul measurable_id)

lemma intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := B)).mono_fun' hf.aestronglyMeasurable
    (Eventually.of_forall fun y => by simp only [Real.norm_eq_abs]; exact hB y)

lemma abs_fract_le (t : ℝ) : |Int.fract t| ≤ 1 := by
  rw [abs_of_nonneg (Int.fract_nonneg t)]; exact (Int.fract_lt_one t).le

/-- One piece: on [i/m, (i+1)/m], {my} = my − i. -/
lemma integral_piece {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (i : ℕ) :
    ∫ y in i / m..(i + 1) / m, Int.fract (m * y) * Int.fract (n * y) =
      Pp (Int.fract (n * ((i + 1) / m))) / (2 * n) -
        m / (2 * n ^ 2) * (Rp (Int.fract (n * ((i + 1) / m))) - Rp (Int.fract (n * (i / m)))) +
        1 / (4 * m) := by
  have hle : i / m ≤ (i + 1) / m := div_le_div_of_nonneg_right (by linarith) hm.le
  set Φ : ℝ → ℝ := fun y => (m * y - i) * Pp (Int.fract (n * y)) / (2 * n) -
    m / (2 * n ^ 2) * Rp (Int.fract (n * y)) + (m * y ^ 2 / 2 - i * y) / 2 with hΦ
  have hcongr : ∫ y in i / m..(i + 1) / m, Int.fract (m * y) * Int.fract (n * y) =
      ∫ y in i / m..(i + 1) / m, (m * y - i) * Int.fract (n * y) := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have h1 : i < m * y := by
      have := hy.1; rw [div_lt_iff₀ hm] at this; linarith
    have h2 : m * y < i + 1 := by
      have := hy.2; rw [lt_div_iff₀ hm] at this; linarith
    congr 1
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, ⟨i, by push_cast; ring⟩⟩
  rw [hcongr]
  have hint : IntervalIntegrable (fun y => (m * y - i) * Int.fract (n * y)) volume
      (i / m) ((i + 1) / m) :=
    (intervalIntegrable_of_bounded (measurable_fract_mul n) (fun y => abs_fract_le _) _ _
      ).continuousOn_mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hle (f := Φ) ?_ ?_ hint]
  · simp only [hΦ]
    field_simp
    ring
  · exact (Continuous.continuousOn (by
      simp only [hΦ]
      have h1 : Continuous fun y => Pp (Int.fract (n * y)) :=
        continuous_Pp_fract.comp (continuous_const_mul n)
      have h2 : Continuous fun y => Rp (Int.fract (n * y)) :=
        continuous_Rp_fract.comp (continuous_const_mul n)
      fun_prop))
  · intro y _
    have hP := hasDerivWithinAt_comp_fract hasDerivAt_Pp hn y
    have hR := hasDerivWithinAt_comp_fract hasDerivAt_Rp hn y
    have hL : HasDerivWithinAt (fun z : ℝ => m * z - i) m (Set.Ioi y) y := by
      simpa using (((hasDerivAt_id y).const_mul m).sub_const (i : ℝ)).hasDerivWithinAt
    have hQ : HasDerivWithinAt (fun z : ℝ => (m * z ^ 2 / 2 - i * z) / 2) ((m * y - i) / 2)
        (Set.Ioi y) y := by
      have := ((((hasDerivAt_pow 2 y).const_mul m).div_const 2).sub
        ((hasDerivAt_id y).const_mul (i : ℝ))).div_const 2
      exact (this.congr_deriv (by norm_num; ring)).hasDerivWithinAt
    have := ((hL.mul hP).div_const (2 * n)).sub (hR.const_mul (m / (2 * n ^ 2))) |>.add hQ
    exact this.congr_deriv (by simp only [Pp]; field_simp; ring)

lemma sum_range_mod_period (F : ℕ → ℝ) (a g : ℕ) :
    ∑ i ∈ range (g * a), F (i % a) = g * ∑ i ∈ range a, F i := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [show (g + 1) * a = g * a + a by ring, Finset.sum_range_add, ih]
    have : ∑ x ∈ range a, F ((g * a + x) % a) = ∑ x ∈ range a, F x :=
      Finset.sum_congr rfl fun x hx => by
        rw [Nat.mul_add_mod_of_lt (Finset.mem_range.1 hx)]
    rw [this]; push_cast; ring

lemma sum_range_cast_id (a : ℕ) : ∑ k ∈ range a, (k : ℝ) = a * (a - 1) / 2 := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_range_cast_sq (a : ℕ) : ∑ k ∈ range a, (k : ℝ) ^ 2 = a * (a - 1) * (2 * a - 1) / 6 := by
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

lemma sum_Pp_range {a : ℕ} (ha : 0 < a) : ∑ k ∈ range a, Pp ((k : ℝ) / a) = 1 / (6 * a) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  simp only [Pp, Finset.sum_add_distrib, Finset.sum_sub_distrib, div_pow, ← Finset.sum_div,
    sum_range_cast_id, sum_range_cast_sq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

lemma sum_Pp_coprime {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime b a) :
    ∑ i ∈ range a, Pp (((b * i % a : ℕ) : ℝ) / a) = 1 / (6 * a) := by
  rw [← sum_Pp_range ha]
  have hmaps : Set.MapsTo (fun i => b * i % a) (range a : Set ℕ) (range a : Set ℕ) :=
    fun i _ => by simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.mod_lt _ ha
  have hinj : Set.InjOn (fun i => b * i % a) (range a : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have h1 : b * i ≡ b * j [MOD a] := hij
    have h2 := Nat.ModEq.cancel_left_of_coprime (by rwa [Nat.gcd_comm]) h1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact Finset.sum_nbij (fun i => b * i % a) hmaps hinj
    (Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl) (fun i _ => rfl)

lemma sum_Pp (m n : ℕ) (hm : 0 < m) :
    ∑ i ∈ range m, Pp (Int.fract ((n : ℝ) * ((i : ℝ) / m))) =
      (Nat.gcd m n : ℝ) ^ 2 / (6 * m) := by
  obtain ⟨a, b, hab, hma, hnb⟩ := Nat.exists_coprime m n
  set g := Nat.gcd m n with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · rw [h, zero_mul] at hma; omega
    · exact h
  have hterm : ∀ i : ℕ, Int.fract ((n : ℝ) * ((i : ℝ) / m)) = ((b * (i % a) % a : ℕ) : ℝ) / a := by
    intro i
    rw [show (n : ℝ) * ((i : ℝ) / m) = ((n * i : ℕ) : ℝ) / (m : ℕ) by push_cast; ring,
      Int.fract_div_natCast_eq_div_natCast_mod, hma, hnb,
      show b * g * i = g * (b * i) by ring, show a * g = g * a by ring, Nat.mul_mod_mul_left,
      show b * (i % a) % a = b * i % a by simp [Nat.mul_mod]]
    push_cast
    have : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
    field_simp
  simp only [hterm]
  rw [hma, show a * g = g * a by ring,
    sum_range_mod_period (fun j => Pp (((b * j % a : ℕ) : ℝ) / a)) a g,
    sum_Pp_coprime ha (Nat.Coprime.symm hab)]
  push_cast
  have : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
  field_simp

/-- `∫₀¹ {my}{ny} dy = 1/4 + gcd(m,n)²/(12mn)`. -/
theorem integral_fract_mul_fract {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ y in (0 : ℝ)..1, Int.fract ((m : ℝ) * y) * Int.fract ((n : ℝ) * y) =
      1 / 4 + (Nat.gcd m n : ℝ) ^ 2 / (12 * m * n) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hint : ∀ k < m, IntervalIntegrable
      (fun y => Int.fract ((m : ℝ) * y) * Int.fract ((n : ℝ) * y)) volume
      ((fun k : ℕ => (k : ℝ) / m) k) ((fun k : ℕ => (k : ℝ) / m) (k + 1)) := fun k _ =>
    intervalIntegrable_of_bounded (B := 1) ((measurable_fract_mul _).mul (measurable_fract_mul _))
      (fun y => by
        simp only [Pi.mul_apply]
        rw [abs_mul]
        exact mul_le_one₀ (abs_fract_le _) (abs_nonneg _) (abs_fract_le _)) _ _
  have h01 := intervalIntegral.sum_integral_adjacent_intervals hint
  simp only [Nat.cast_zero, zero_div, div_self hm'.ne'] at h01
  rw [← h01]
  set f : ℕ → ℝ := fun j => Int.fract ((n : ℝ) * ((j : ℝ) / m)) with hf
  have hpiece : ∀ k ∈ range m,
      ∫ y in (k : ℝ) / m..((k + 1 : ℕ) : ℝ) / m, Int.fract ((m : ℝ) * y) * Int.fract ((n : ℝ) * y) =
        Pp (f (k + 1)) / (2 * n) - m / (2 * n ^ 2) * (Rp (f (k + 1)) - Rp (f k)) + 1 / (4 * m) := by
    intro k _
    have := integral_piece hm' hn' k
    simp only [hf]
    push_cast
    exact this
  rw [Finset.sum_congr rfl hpiece]
  have hf0 : f 0 = 0 := by simp [hf]
  have hfm : f m = 0 := by
    simp only [hf]
    rw [div_self hm'.ne', mul_one]
    exact Int.fract_natCast n
  have hP : ∑ k ∈ range m, Pp (f (k + 1)) = ∑ k ∈ range m, Pp (f k) := by
    have h1 := Finset.sum_range_succ (fun k => Pp (f k)) m
    have h2 := Finset.sum_range_succ' (fun k => Pp (f k)) m
    rw [hfm] at h1; rw [hf0] at h2
    linarith
  have hR : ∑ k ∈ range m, (Rp (f (k + 1)) - Rp (f k)) = 0 := by
    rw [Finset.sum_range_sub (fun k => Rp (f k)), hfm, hf0, sub_self]
  have hS := sum_Pp m n hm
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, hP, hR,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [hf]
  rw [hS]
  field_simp
  ring

/-! ### Counting Farey fractions below x -/

open ArithmeticFunction in
lemma card_coprime_le (q K : ℕ) (hq : 0 < q) :
    (((Ioc 0 K).filter fun a => Nat.Coprime a q).card : ℤ) =
      ∑ d ∈ q.divisors, μ d * ((K / d : ℕ) : ℤ) := by
  have hind : ∀ n : ℕ, ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := fun n => by
    have := congrArg (fun f : ArithmeticFunction ℤ => f n) moebius_mul_coe_zeta
    simp only [coe_mul_zeta_apply, one_apply] at this
    exact this
  rw [Finset.card_filter]
  push_cast
  calc ∑ a ∈ Ioc 0 K, (if Nat.Coprime a q then (1 : ℤ) else 0)
      = ∑ a ∈ Ioc 0 K, ∑ d ∈ q.divisors, if d ∣ a then μ d else 0 := by
        refine sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter]
        have hset : q.divisors.filter (· ∣ a) = (Nat.gcd a q).divisors := by
          ext d
          simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq,
            Nat.gcd_eq_zero_iff, hq.ne', and_false, not_false_eq_true, and_true]
          tauto
        rw [hset, hind]
    _ = ∑ d ∈ q.divisors, ∑ a ∈ Ioc 0 K, if d ∣ a then μ d else 0 := Finset.sum_comm
    _ = ∑ d ∈ q.divisors, μ d * ((K / d : ℕ) : ℤ) := by
        refine sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
        ring

lemma den_eq {a q : ℕ} (hq : 0 < q) (h : Nat.Coprime a q) : ((a : ℚ) / q).den = q := by
  have := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq)
    (by simpa using h)
  push_cast at this
  exact_mod_cast this

/-- `C(x) = #{y ∈ F_N : y ≤ x}`. -/
def C (N : ℕ) (x : ℝ) : ℕ := ((Farey.farey N).filter fun y : ℚ => ((y : ℚ) : ℝ) ≤ x).card

lemma C_eq_sum (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    C N x = ∑ q ∈ Icc 1 N, ((Ioc 0 ⌊(q : ℝ) * x⌋₊).filter fun a => Nat.Coprime a q).card := by
  unfold C Farey.farey
  rw [Finset.filter_biUnion, Finset.card_biUnion]
  · refine sum_congr rfl fun q hq => ?_
    have hq0 : 0 < q := (Finset.mem_Icc.1 hq).1
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
    rw [Finset.filter_image, Finset.card_image_of_injOn]
    · congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Rat.cast_div,
        Rat.cast_natCast]
      rw [div_le_iff₀ hq', Nat.le_floor_iff (by positivity)]
      have hfl : ⌊(q : ℝ) * x⌋₊ ≤ q := by
        have : (q : ℝ) * x ≤ q := by nlinarith
        have := Nat.floor_mono this
        rwa [Nat.floor_natCast] at this
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
        exact ⟨⟨h1, by rw [mul_comm]; exact h4⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h2' : a ≤ ⌊(q : ℝ) * x⌋₊ := (Nat.le_floor_iff (by positivity)).2 h2
        exact ⟨⟨⟨h1, h2'.trans hfl⟩, h3⟩, by rw [mul_comm]; exact h2⟩
    · intro a _ b _ hab
      have : (a : ℚ) = b := by
        have := hab; simp only at this
        field_simp at this
        exact_mod_cast this
      exact_mod_cast this
  · intro q hq q' hq' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    simp only [Finset.mem_filter, Finset.mem_image] at hy hy'
    obtain ⟨⟨a, ha, rfl⟩, _⟩ := hy
    obtain ⟨⟨a', ha', he⟩, _⟩ := hy'
    have h1 := den_eq (Finset.mem_Icc.1 hq).1 ha.2
    have h2 := den_eq (Finset.mem_Icc.1 hq').1 ha'.2
    rw [he] at h2
    exact hne (h1.symm.trans h2)

/-- `#{y ∈ F_N : y ≤ x} = ∑_{e ≤ N} ⌊ex⌋ M(N/e)` for `0 ≤ x ≤ 1`. -/
lemma C_eq (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (C N x : ℤ) = ∑ e ∈ Ioc 0 N, (⌊(e : ℝ) * x⌋₊ : ℤ) * ∑ d ∈ Ioc 0 (N / e), μ d := by
  set h : ArithmeticFunction ℤ := ⟨fun e => (⌊(e : ℝ) * x⌋₊ : ℤ), by simp⟩ with hh
  have happ : ∀ e, h e = (⌊(e : ℝ) * x⌋₊ : ℤ) := fun e => rfl
  have key : ∀ q ∈ Icc 1 N,
      ((((Ioc 0 ⌊(q : ℝ) * x⌋₊).filter fun a => Nat.Coprime a q).card : ℕ) : ℤ) = (h * μ) q := by
    intro q hq
    have hq0 : 0 < q := (Finset.mem_Icc.1 hq).1
    rw [card_coprime_le _ _ hq0, mul_comm h, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun a b => μ a * h b)]
    refine sum_congr rfl fun d hd => ?_
    congr 1
    obtain ⟨e, rfl⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [happ, Nat.mul_div_cancel_left e hd0]
    congr 1
    rw [← Nat.floor_div_natCast]
    congr 1
    have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    push_cast
    field_simp
  rw [C_eq_sum N hx0 hx1]
  push_cast
  rw [sum_congr rfl key, LiouvilleRH.icc_eq, ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
  simp only [happ]

/-- `M(N/e) = ∑_{d ≤ N/e} μ(d)`. -/
def Mn (N e : ℕ) : ℝ := ∑ d ∈ Ioc 0 (N / e), (μ d : ℝ)

/-- `E(x) = −∑_{e ≤ N} M(N/e) {ex}`, which is `C(x) − Φ x` on `[0, 1]`. -/
def Ef (N : ℕ) (x : ℝ) : ℝ := -∑ e ∈ Ioc 0 N, Mn N e * Int.fract ((e : ℝ) * x)

lemma C_real (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (C N x : ℝ) = ∑ e ∈ Ioc 0 N, Mn N e * (⌊(e : ℝ) * x⌋₊ : ℝ) := by
  have := congrArg (fun z : ℤ => (z : ℝ)) (C_eq N hx0 hx1)
  push_cast at this
  rw [this]
  refine sum_congr rfl fun e _ => ?_
  rw [Mn]; ring

lemma farey_pos_le {N : ℕ} {y : ℚ} (hy : y ∈ Farey.farey N) :
    1 / (N : ℝ) ≤ ((y : ℚ) : ℝ) ∧ ((y : ℚ) : ℝ) ≤ 1 := by
  obtain ⟨q, ⟨hq1, hqN⟩, a, ⟨⟨ha1, haq⟩, _⟩, rfl⟩ := Farey.mem_farey.1 hy
  have hq : (0 : ℝ) < q := by exact_mod_cast hq1
  push_cast
  constructor
  · rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < N by omega)) hq]
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have : (q : ℝ) ≤ N := by exact_mod_cast hqN
    nlinarith
  · rw [div_le_one hq]; exact_mod_cast haq

lemma C_one (N : ℕ) : C N 1 = Farey.Φ N := by
  unfold C
  rw [Finset.filter_true_of_mem fun y hy => (farey_pos_le hy).2]

lemma Phi_eq (N : ℕ) : (Farey.Φ N : ℝ) = ∑ e ∈ Ioc 0 N, Mn N e * e := by
  rw [← C_one, C_real N zero_le_one le_rfl]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_one, Nat.floor_natCast]

lemma E_eq (N : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (C N x : ℝ) - Farey.Φ N * x = Ef N x := by
  rw [C_real N hx0 hx1, Phi_eq, Ef, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun e _ => ?_
  have ha : (0 : ℝ) ≤ e * x := by positivity
  rw [natCast_floor_eq_intCast_floor ha, ← Int.self_sub_fract]
  ring

open ArithmeticFunction in
lemma sum_Mn {N : ℕ} (hN : 1 ≤ N) : ∑ e ∈ Ioc 0 N, Mn N e = 1 := by
  have h := sum_Ioc_mul_eq_sum_sum (ζ : ArithmeticFunction ℤ) μ N
  rw [coe_zeta_mul_moebius] at h
  have h1 : ∑ n ∈ Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb; simp [one_apply, hb]
    · intro h1; exact absurd (Finset.mem_Ioc.2 ⟨by norm_num, hN⟩) h1
  rw [h1] at h
  have h2 : ∑ n ∈ Ioc 0 N, (ζ : ArithmeticFunction ℤ) n * ∑ m ∈ Ioc 0 (N / n), μ m =
      ∑ n ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N / n), μ m := by
    refine sum_congr rfl fun n hn => ?_
    rw [natCoe_apply, zeta_apply, if_neg (Finset.mem_Ioc.1 hn).1.ne']
    simp
  rw [h2] at h
  have := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at this
  simp only [Mn]
  linarith

lemma intervalIntegrable_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  have h' := IntervalIntegrable.sum s h
  rwa [show (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x from funext fun x => Finset.sum_apply x s f]
    at h'

lemma intervalIntegrable_fract_mul (c d : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun x => Int.fract (c * x) * Int.fract (d * x)) volume a b :=
  intervalIntegrable_of_bounded (B := 1) ((measurable_fract_mul _).mul (measurable_fract_mul _))
    (fun y => by
      simp only [Pi.mul_apply]
      rw [abs_mul]
      exact mul_le_one₀ (abs_fract_le _) (abs_nonneg _) (abs_fract_le _)) _ _

lemma Ef_sq (N : ℕ) (x : ℝ) : Ef N x ^ 2 = ∑ e ∈ Ioc 0 N, ∑ e' ∈ Ioc 0 N,
    Mn N e * Mn N e' * (Int.fract ((e : ℝ) * x) * Int.fract ((e' : ℝ) * x)) := by
  rw [Ef, neg_sq, sq, Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- `∫₀¹ E² = 1/4 + (1/12) ∑_{e,e'} M(N/e) M(N/e') gcd(e,e')²/(ee')`. -/
lemma integral_Ef_sq {N : ℕ} (hN : 1 ≤ N) :
    ∫ x in (0 : ℝ)..1, Ef N x ^ 2 = 1 / 4 + 1 / 12 * ∑ e ∈ Ioc 0 N, ∑ e' ∈ Ioc 0 N,
      Mn N e * Mn N e' * ((Nat.gcd e e' : ℝ) ^ 2 / (e * e')) := by
  have hterm : ∀ e e' : ℕ, IntervalIntegrable (fun x => Mn N e * Mn N e' *
      (Int.fract ((e : ℝ) * x) * Int.fract ((e' : ℝ) * x))) volume 0 1 := fun e e' =>
    (intervalIntegrable_fract_mul _ _ _ _).const_mul _
  simp_rw [Ef_sq]
  rw [intervalIntegral.integral_finsetSum fun e _ => intervalIntegrable_sum _ fun e' _ => hterm e e']
  have hin : ∀ e ∈ Ioc 0 N, ∀ e' ∈ Ioc 0 N, ∫ x in (0 : ℝ)..1, Mn N e * Mn N e' *
      (Int.fract ((e : ℝ) * x) * Int.fract ((e' : ℝ) * x)) =
      Mn N e * Mn N e' * (1 / 4) + 1 / 12 * (Mn N e * Mn N e' * ((Nat.gcd e e' : ℝ) ^ 2 / (e * e'))) := by
    intro e he e' he'
    rw [intervalIntegral.integral_const_mul,
      integral_fract_mul_fract (Finset.mem_Ioc.1 he).1 (Finset.mem_Ioc.1 he').1]
    ring
  have hout : ∀ e ∈ Ioc 0 N, ∫ x in (0 : ℝ)..1, ∑ e' ∈ Ioc 0 N, Mn N e * Mn N e' *
      (Int.fract ((e : ℝ) * x) * Int.fract ((e' : ℝ) * x)) =
      ∑ e' ∈ Ioc 0 N, (Mn N e * Mn N e' * (1 / 4) +
        1 / 12 * (Mn N e * Mn N e' * ((Nat.gcd e e' : ℝ) ^ 2 / (e * e')))) := fun e he => by
    rw [intervalIntegral.integral_finsetSum fun e' _ => hterm e e']
    exact Finset.sum_congr rfl (hin e he)
  rw [Finset.sum_congr rfl hout]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_Mn hN]
  ring

/-! ### The gcd-weighted double sum -/

lemma sum_dvd_rpow_le {s : ℝ} (hs : 1 < s) {d : ℕ} (hd : 0 < d) (N : ℕ) :
    ∑ e ∈ (Ioc 0 N).filter (d ∣ ·), (e : ℝ) ^ (-s) ≤
      (d : ℝ) ^ (-s) * ∑' a : ℕ, (a : ℝ) ^ (-s) := by
  have hsum : Summable fun a : ℕ => (a : ℝ) ^ (-s) := Real.summable_nat_rpow.2 (by linarith)
  have hsub : (Ioc 0 N).filter (d ∣ ·) ⊆ (Ioc 0 N).image (d * ·) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_Ioc] at he
    obtain ⟨⟨he0, heN⟩, a, rfl⟩ := he
    refine Finset.mem_image.2 ⟨a, Finset.mem_Ioc.2 ⟨Nat.pos_of_mul_pos_left he0, ?_⟩, rfl⟩
    exact le_trans (Nat.le_mul_of_pos_left a hd) heN
  calc ∑ e ∈ (Ioc 0 N).filter (d ∣ ·), (e : ℝ) ^ (-s)
      ≤ ∑ e ∈ (Ioc 0 N).image (d * ·), (e : ℝ) ^ (-s) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ a ∈ Ioc 0 N, ((d * a : ℕ) : ℝ) ^ (-s) :=
        Finset.sum_image fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hd h
    _ = (d : ℝ) ^ (-s) * ∑ a ∈ Ioc 0 N, (a : ℝ) ^ (-s) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        push_cast
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    _ ≤ (d : ℝ) ^ (-s) * ∑' a : ℕ, (a : ℝ) ^ (-s) :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum _ fun _ _ => by positivity) (by positivity)

lemma gcd_sq_le (N e e' : ℕ) (he : e ∈ Ioc 0 N) :
    (Nat.gcd e e' : ℝ) ^ 2 ≤ ∑ d ∈ Ioc 0 N, if d ∣ e ∧ d ∣ e' then (d : ℝ) ^ 2 else 0 := by
  have he0 := (Finset.mem_Ioc.1 he).1
  have hg : Nat.gcd e e' ∈ Ioc 0 N := Finset.mem_Ioc.2
    ⟨Nat.gcd_pos_of_pos_left _ he0, (Nat.gcd_le_left _ he0).trans (Finset.mem_Ioc.1 he).2⟩
  have := Finset.single_le_sum (f := fun d => if d ∣ e ∧ d ∣ e' then (d : ℝ) ^ 2 else 0)
    (fun d _ => by positivity) hg
  simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using this

lemma gcd_sum_bound {s : ℝ} (hs : 3 / 2 < s) : ∃ Z, ∀ N : ℕ,
    ∑ e ∈ Ioc 0 N, ∑ e' ∈ Ioc 0 N, (Nat.gcd e e' : ℝ) ^ 2 * ((e : ℝ) ^ (-s) * (e' : ℝ) ^ (-s)) ≤ Z := by
  set T := ∑' a : ℕ, (a : ℝ) ^ (-s)
  have hU : Summable fun d : ℕ => (d : ℝ) ^ (2 - 2 * s) := Real.summable_nat_rpow.2 (by linarith)
  refine ⟨T ^ 2 * ∑' d : ℕ, (d : ℝ) ^ (2 - 2 * s), fun N => ?_⟩
  set w : ℕ → ℝ := fun e => (e : ℝ) ^ (-s)
  have hw : ∀ e, 0 ≤ w e := fun e => by positivity
  calc ∑ e ∈ Ioc 0 N, ∑ e' ∈ Ioc 0 N, (Nat.gcd e e' : ℝ) ^ 2 * (w e * w e')
      ≤ ∑ e ∈ Ioc 0 N, ∑ e' ∈ Ioc 0 N,
          (∑ d ∈ Ioc 0 N, if d ∣ e ∧ d ∣ e' then (d : ℝ) ^ 2 else 0) * (w e * w e') :=
        Finset.sum_le_sum fun e he => Finset.sum_le_sum fun e' _ =>
          mul_le_mul_of_nonneg_right (gcd_sq_le N e e' he) (mul_nonneg (hw e) (hw e'))
    _ = ∑ d ∈ Ioc 0 N, ∑ e ∈ Ioc 0 N, ∑ e' ∈ Ioc 0 N,
          (if d ∣ e ∧ d ∣ e' then (d : ℝ) ^ 2 else 0) * (w e * w e') := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm]
        exact Finset.sum_comm
    _ = ∑ d ∈ Ioc 0 N, (d : ℝ) ^ 2 * ((∑ e ∈ (Ioc 0 N).filter (d ∣ ·), w e) *
          (∑ e' ∈ (Ioc 0 N).filter (d ∣ ·), w e')) := by
        refine sum_congr rfl fun d _ => ?_
        rw [Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun e _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun e' _ => ?_
        by_cases h1 : d ∣ e <;> by_cases h2 : d ∣ e' <;> simp [h1, h2]
    _ ≤ ∑ d ∈ Ioc 0 N, (d : ℝ) ^ 2 * (((d : ℝ) ^ (-s) * T) * ((d : ℝ) ^ (-s) * T)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd0 := (Finset.mem_Ioc.1 hd).1
        have h1 := sum_dvd_rpow_le (by linarith) hd0 N
        refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h1 (Finset.sum_nonneg fun _ _ => hw _)
          (by positivity)) (by positivity)
    _ = T ^ 2 * ∑ d ∈ Ioc 0 N, (d : ℝ) ^ (2 - 2 * s) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun d hd => ?_
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (Finset.mem_Ioc.1 hd).1
        rw [show (2 : ℝ) - 2 * s = 2 + (-s) + (-s) by ring, Real.rpow_add hd0, Real.rpow_add hd0,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        ring
    _ ≤ T ^ 2 * ∑' d : ℕ, (d : ℝ) ^ (2 - 2 * s) :=
        mul_le_mul_of_nonneg_left (hU.sum_le_tsum _ fun _ _ => by positivity) (by positivity)

lemma abs_Mn_le {θ K : ℝ} (hθ : 0 ≤ θ) (hK0 : 0 ≤ K)
    (hK : ∀ n : ℕ, |∑ d ∈ Ioc 0 n, (μ d : ℝ)| ≤ K * (n : ℝ) ^ θ) {N e : ℕ} (he : 0 < e) :
    |Mn N e| ≤ K * (N : ℝ) ^ θ * (e : ℝ) ^ (-θ) := by
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  calc |Mn N e| ≤ K * ((N / e : ℕ) : ℝ) ^ θ := hK _
    _ ≤ K * ((N : ℝ) / e) ^ θ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le hθ) hK0
    _ = K * (N : ℝ) ^ θ * (e : ℝ) ^ (-θ) := by
        rw [Real.div_rpow (Nat.cast_nonneg _) he'.le, Real.rpow_neg he'.le]; ring

/-- Under `|M(n)| ≤ K n^θ` with `θ > 1/2`: `∫₀¹ E² ≤ 1/4 + Z N^{2θ}`. -/
lemma integral_Ef_sq_le {θ K : ℝ} (hθ : 1 / 2 < θ) (hK0 : 0 ≤ K)
    (hK : ∀ n : ℕ, |∑ d ∈ Ioc 0 n, (μ d : ℝ)| ≤ K * (n : ℝ) ^ θ) :
    ∃ Z, ∀ N : ℕ, 1 ≤ N → ∫ x in (0 : ℝ)..1, Ef N x ^ 2 ≤ 1 / 4 + Z * (N : ℝ) ^ (2 * θ) := by
  obtain ⟨Z, hZ⟩ := gcd_sum_bound (s := 1 + θ) (by linarith)
  refine ⟨K ^ 2 * Z / 12, fun N hN => ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [integral_Ef_sq hN]
  have hterm : ∀ e ∈ Ioc 0 N, ∀ e' ∈ Ioc 0 N,
      Mn N e * Mn N e' * ((Nat.gcd e e' : ℝ) ^ 2 / (e * e')) ≤
        K ^ 2 * (N : ℝ) ^ (2 * θ) *
          ((Nat.gcd e e' : ℝ) ^ 2 * ((e : ℝ) ^ (-(1 + θ)) * (e' : ℝ) ^ (-(1 + θ)))) := by
    intro e he e' he'
    have he0 := (Finset.mem_Ioc.1 he).1
    have he0' := (Finset.mem_Ioc.1 he').1
    have hr : (0 : ℝ) < e := by exact_mod_cast he0
    have hr' : (0 : ℝ) < e' := by exact_mod_cast he0'
    have h1 := abs_Mn_le (N := N) (by linarith) hK0 hK he0
    have h2 := abs_Mn_le (N := N) (by linarith) hK0 hK he0'
    have hg : 0 ≤ (Nat.gcd e e' : ℝ) ^ 2 / (e * e') := by positivity
    calc Mn N e * Mn N e' * ((Nat.gcd e e' : ℝ) ^ 2 / (e * e'))
        ≤ |Mn N e * Mn N e' * ((Nat.gcd e e' : ℝ) ^ 2 / (e * e'))| := le_abs_self _
      _ = |Mn N e| * |Mn N e'| * ((Nat.gcd e e' : ℝ) ^ 2 / (e * e')) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hg]
      _ ≤ (K * (N : ℝ) ^ θ * (e : ℝ) ^ (-θ)) * (K * (N : ℝ) ^ θ * (e' : ℝ) ^ (-θ)) *
            ((Nat.gcd e e' : ℝ) ^ 2 / (e * e')) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) hg
      _ = _ := by
          rw [show 2 * θ = θ + θ by ring, Real.rpow_add hN',
            show -(1 + θ) = -θ + -1 by ring, Real.rpow_add hr, Real.rpow_add hr',
            Real.rpow_neg_one, Real.rpow_neg_one]
          field_simp
  have hsum := Finset.sum_le_sum fun e he => Finset.sum_le_sum fun e' he' => hterm e he e' he'
  simp only [← Finset.mul_sum] at hsum
  have hZN := hZ N
  have hc : 0 ≤ K ^ 2 * (N : ℝ) ^ (2 * θ) := by positivity
  have := mul_le_mul_of_nonneg_left hZN hc
  nlinarith

/-! ### From the integral to Franel's sum -/

lemma farey_sep {N : ℕ} {y z : ℚ} (hy : y ∈ Farey.farey N) (hz : z ∈ Farey.farey N) (hyz : y < z) :
    ((y : ℚ) : ℝ) + 1 / (N : ℝ) ^ 2 ≤ ((z : ℚ) : ℝ) := by
  obtain ⟨q, ⟨hq1, hqN⟩, a, _, rfl⟩ := Farey.mem_farey.1 hy
  obtain ⟨q', ⟨hq1', hqN'⟩, b, _, rfl⟩ := Farey.mem_farey.1 hz
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq'r : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hlt : (a : ℝ) / q < (b : ℝ) / q' := by
    have := (Rat.cast_lt (K := ℝ)).2 hyz
    push_cast at this
    exact this
  have hk : (0 : ℤ) < (b : ℤ) * q - (a : ℤ) * q' := by
    rw [div_lt_div_iff₀ hqr hq'r] at hlt
    have : (0 : ℝ) < (b : ℝ) * q - a * q' := by linarith
    exact_mod_cast this
  have hk1 : (1 : ℝ) ≤ (b : ℝ) * q - a * q' := by
    have : (1 : ℤ) ≤ (b : ℤ) * q - (a : ℤ) * q' := hk
    exact_mod_cast this
  have hqq : (q : ℝ) * q' ≤ (N : ℝ) ^ 2 := by
    have h1 : (q : ℝ) ≤ N := by exact_mod_cast hqN
    have h2 : (q' : ℝ) ≤ N := by exact_mod_cast hqN'
    nlinarith
  push_cast
  have key : (b : ℝ) / q' - a / q = ((b : ℝ) * q - a * q') / (q * q') := by
    field_simp
  have h3 : 1 / (N : ℝ) ^ 2 ≤ 1 / ((q : ℝ) * q') :=
    one_div_le_one_div_of_le (by positivity) hqq
  have h4 : 1 / ((q : ℝ) * q') ≤ ((b : ℝ) * q - a * q') / (q * q') :=
    div_le_div_of_nonneg_right hk1 (by positivity)
  linarith

lemma C_r (N : ℕ) (ν : Fin (Farey.Φ N)) : C N ((Farey.r N ν : ℚ) : ℝ) = (ν : ℕ) + 1 := by
  unfold C
  rw [← Finset.image_orderEmbOfFin_univ (Farey.farey N) rfl, Finset.filter_image,
    Finset.card_image_of_injective _ ((Farey.farey N).orderEmbOfFin rfl).injective]
  have : (Finset.univ.filter fun i : Fin (Farey.Φ N) =>
      (((Farey.farey N).orderEmbOfFin rfl i : ℚ) : ℝ) ≤ ((Farey.r N ν : ℚ) : ℝ)) =
      Finset.Iic ν := by
    ext i
    simp [Farey.r, Rat.cast_le]
  rw [this, Fin.card_Iic]

lemma C_between {N : ℕ} (ν : Fin (Farey.Φ N)) {t : ℝ}
    (h1 : ((Farey.r N ν : ℚ) : ℝ) - 1 / (N : ℝ) ^ 2 < t) (h2 : t < ((Farey.r N ν : ℚ) : ℝ)) :
    C N t = ν := by
  unfold C
  rw [← Finset.image_orderEmbOfFin_univ (Farey.farey N) rfl, Finset.filter_image,
    Finset.card_image_of_injective _ ((Farey.farey N).orderEmbOfFin rfl).injective]
  have : (Finset.univ.filter fun i : Fin (Farey.Φ N) =>
      (((Farey.farey N).orderEmbOfFin rfl i : ℚ) : ℝ) ≤ t) = Finset.Iio ν := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro hi
      by_contra hc
      have hle : ν ≤ i := not_lt.1 hc
      have : (Farey.r N ν : ℚ) ≤ (Farey.farey N).orderEmbOfFin rfl i :=
        ((Farey.farey N).orderEmbOfFin rfl).le_iff_le.2 hle
      have := (Rat.cast_le (K := ℝ)).2 this
      unfold Farey.r at this h2
      linarith
    · intro hi
      have hlt : (Farey.farey N).orderEmbOfFin rfl i < Farey.r N ν :=
        ((Farey.farey N).orderEmbOfFin rfl).lt_iff_lt.2 hi
      have := farey_sep (Finset.orderEmbOfFin_mem _ rfl i) (Finset.orderEmbOfFin_mem _ rfl ν) hlt
      unfold Farey.r at this h1
      linarith
  rw [this, Fin.card_Iio]

lemma measurable_Ef (N : ℕ) : Measurable (Ef N) := by
  unfold Ef
  exact (Finset.measurable_sum _ fun e _ => measurable_const.mul (measurable_fract_mul _)).neg

lemma abs_Ef_le (N : ℕ) (x : ℝ) : |Ef N x| ≤ ∑ e ∈ Ioc 0 N, |Mn N e| := by
  unfold Ef
  rw [abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  rw [abs_mul]
  calc |Mn N e| * |Int.fract ((e : ℝ) * x)| ≤ |Mn N e| * 1 :=
        mul_le_mul_of_nonneg_left (abs_fract_le _) (abs_nonneg _)
    _ = |Mn N e| := mul_one _

lemma integrableOn_Ef_sq (N : ℕ) : IntegrableOn (fun x => Ef N x ^ 2) (Set.Icc 0 1) := by
  have hB := abs_Ef_le N
  have h := intervalIntegrable_of_bounded (f := fun x => Ef N x ^ 2) ((measurable_Ef N).pow_const 2)
    (B := (∑ e ∈ Ioc 0 N, |Mn N e|) ^ 2) (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2) 0 1
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 h

/-- `Φ² ∑_ν δ_ν² ≤ 2N² ∫₀¹ E² + 2Φ`. -/
lemma D2_le {N : ℕ} (hN : 1 ≤ N) :
    (Farey.Φ N : ℝ) ^ 2 * Farey.D2 N ≤ 2 * (N : ℝ) ^ 2 * (∫ x in (0 : ℝ)..1, Ef N x ^ 2) +
      2 * Farey.Φ N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set h : ℝ := 1 / (N : ℝ) ^ 2 with hh
  have hh0 : 0 < h := by positivity
  set Φr : ℝ := (Farey.Φ N : ℝ) with hΦr
  have hΦN : Φr ≤ (N : ℝ) ^ 2 := by
    have := Farey.card_farey_le N
    simp only [Φr, sq]; exact_mod_cast this
  have hΦh : Φr * h ≤ 1 := by
    rw [hh, mul_one_div, div_le_one (by positivity)]; exact hΦN
  set rr : Fin (Farey.Φ N) → ℝ := fun ν => ((Farey.r N ν : ℚ) : ℝ) with hrr
  set I : Fin (Farey.Φ N) → Set ℝ := fun ν => Set.Ioo (rr ν - h) (rr ν) with hI
  have hmem : ∀ ν, Farey.r N ν ∈ Farey.farey N := fun ν => Finset.orderEmbOfFin_mem _ rfl ν
  have hIsub : ∀ ν, I ν ⊆ Set.Icc 0 1 := by
    intro ν t ht
    obtain ⟨h1, h2⟩ := farey_pos_le (hmem ν)
    have : h ≤ 1 / (N : ℝ) := by
      rw [hh]
      exact one_div_le_one_div_of_le hN' (by nlinarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- pointwise bound
  have hpt : ∀ ν, ∀ t ∈ I ν, (Φr * rr ν - ((ν : ℕ) + 1)) ^ 2 ≤ 2 * Ef N t ^ 2 + 2 := by
    intro ν t ht
    have hC := C_between ν ht.1 ht.2
    have hE := E_eq N (hIsub ν ht).1 (hIsub ν ht).2
    rw [hC] at hE
    have hb : 0 ≤ Φr * (rr ν - t) ∧ Φr * (rr ν - t) ≤ 1 := by
      have : rr ν - t ≤ h := by linarith [ht.1]
      constructor
      · have : 0 < rr ν - t := by linarith [ht.2]
        positivity
      · calc Φr * (rr ν - t) ≤ Φr * h := mul_le_mul_of_nonneg_left this (by positivity)
          _ ≤ 1 := hΦh
    have heq : Φr * rr ν - ((ν : ℕ) + 1) = -Ef N t + (Φr * (rr ν - t) - 1) := by
      rw [← hE]; ring
    rw [heq]
    have hb2 : (Φr * (rr ν - t) - 1) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Ef N t + (Φr * (rr ν - t) - 1))]
  -- integrate over each piece
  have hint01 := integrableOn_Ef_sq N
  have hpiece : ∀ ν ∈ Finset.univ, h * (Φr * rr ν - ((ν : ℕ) + 1)) ^ 2 ≤
      2 * (∫ x in I ν, Ef N x ^ 2) + 2 * h := by
    intro ν _
    have hle : rr ν - h ≤ rr ν := by linarith
    have hvol : volume.real (I ν) = h := by
      rw [hI, Real.volume_real_Ioo_of_le hle]; ring
    have hIon : IntegrableOn (fun x => Ef N x ^ 2) (I ν) := hint01.mono_set (hIsub ν)
    have h1 : ∫ x in I ν, (Φr * rr ν - ((ν : ℕ) + 1)) ^ 2 ≤ ∫ x in I ν, (2 * Ef N x ^ 2 + 2) :=
      setIntegral_mono_on (integrableOn_const (by rw [hI]; exact measure_Ioo_lt_top.ne))
        ((hIon.const_mul 2).add (integrableOn_const (by rw [hI]; exact measure_Ioo_lt_top.ne)))
        measurableSet_Ioo (hpt ν)
    rw [setIntegral_const, integral_add (hIon.const_mul 2)
      (integrableOn_const (by rw [hI]; exact measure_Ioo_lt_top.ne)), integral_const_mul,
      setIntegral_const, hvol, smul_eq_mul, smul_eq_mul] at h1
    linarith
  have hsum := Finset.sum_le_sum hpiece
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  -- disjoint pieces inside [0, 1]
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin (Farey.Φ N)))) (Function.onFun Disjoint I) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hr : Farey.r N i < Farey.r N j :=
        ((Farey.farey N).orderEmbOfFin rfl).lt_iff_lt.2 hlt
      have := farey_sep (hmem i) (hmem j) hr
      have := hxi.2; have := hxj.1
      simp only [hrr] at *
      linarith
    · have hr : Farey.r N j < Farey.r N i :=
        ((Farey.farey N).orderEmbOfFin rfl).lt_iff_lt.2 hlt
      have := farey_sep (hmem j) (hmem i) hr
      have := hxj.2; have := hxi.1
      simp only [hrr] at *
      linarith
  have hU : ∑ ν, ∫ x in I ν, Ef N x ^ 2 ≤ ∫ x in (0 : ℝ)..1, Ef N x ^ 2 := by
    rw [← integral_biUnion_finset _ (fun ν _ => measurableSet_Ioo) hdisj
      (fun ν _ => hint01.mono_set (hIsub ν)), intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hint01 (Eventually.of_forall fun x => sq_nonneg _)
      (Eventually.of_forall (Set.iUnion₂_subset fun ν _ => hIsub ν))
  -- Φ² D2 = ∑ (Φ r − (ν+1))²
  have hD : Φr ^ 2 * Farey.D2 N = ∑ ν, (Φr * rr ν - ((ν : ℕ) + 1)) ^ 2 := by
    unfold Farey.D2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hΦ0 : Φr ≠ 0 := by
      have : 0 < Farey.Φ N := Fin.pos ν
      simp only [Φr]; exact_mod_cast this.ne'
    simp only [hrr, Φr] at hΦ0 ⊢
    rw [← mul_pow, mul_sub, mul_div_cancel₀ _ hΦ0]
  rw [hD]
  have hN2 : (N : ℝ) ^ 2 * h = 1 := by rw [hh]; field_simp
  have key : h * ∑ ν, (Φr * rr ν - ((ν : ℕ) + 1)) ^ 2 ≤
      h * (2 * (N : ℝ) ^ 2 * (∫ x in (0 : ℝ)..1, Ef N x ^ 2) + 2 * Φr) := by
    have : h * (2 * (N : ℝ) ^ 2 * (∫ x in (0 : ℝ)..1, Ef N x ^ 2) + 2 * Φr) =
        2 * ((N : ℝ) ^ 2 * h) * (∫ x in (0 : ℝ)..1, Ef N x ^ 2) + 2 * h * Φr := by ring
    rw [this, hN2]
    nlinarith
  exact le_of_mul_le_mul_left key hh0

/-! ### Φ(N) ≫ N² -/

lemma sum_Ioc_id (n : ℕ) : ∑ e ∈ Ioc 0 n, (e : ℝ) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), ih]; push_cast; ring

/-- `Φ(N) = ∑_{d ≤ N} μ(d) T(⌊N/d⌋)` with `T(n) = n(n+1)/2`. -/
lemma Phi_eq_moebius (N : ℕ) : (Farey.Φ N : ℝ) =
    ∑ d ∈ Ioc 0 N, (μ d : ℝ) * (((N / d : ℕ) : ℝ) * ((N / d : ℕ) + 1) / 2) := by
  rw [Phi_eq]
  simp only [Mn, Finset.sum_mul]
  rw [Finset.sum_comm' (t' := Ioc 0 N) (s' := fun d => Ioc 0 (N / d))]
  · refine sum_congr rfl fun d _ => ?_
    rw [← Finset.mul_sum, sum_Ioc_id]
  · intro e d
    simp only [mem_Ioc]
    constructor
    · rintro ⟨⟨he0, heN⟩, hd0, hdN⟩
      have h := (Nat.le_div_iff_mul_le he0).1 hdN
      refine ⟨⟨he0, (Nat.le_div_iff_mul_le hd0).2 (by rwa [mul_comm] at h)⟩, hd0,
        le_trans (Nat.le_mul_of_pos_right d he0) h⟩
    · rintro ⟨⟨he0, heN⟩, hd0, hdN⟩
      have h := (Nat.le_div_iff_mul_le hd0).1 heN
      refine ⟨⟨he0, le_trans (Nat.le_mul_of_pos_right e hd0) h⟩, hd0,
        (Nat.le_div_iff_mul_le he0).2 (by rwa [mul_comm] at h)⟩

lemma sum_inv_sq_le (n : ℕ) : ∑ d ∈ Ioc 1 n, 1 / (d : ℝ) ^ 2 ≤ 3 / 4 := by
  have key : ∀ n : ℕ, 2 ≤ n → ∑ d ∈ Ioc 1 n, 1 / (d : ℝ) ^ 2 ≤ 3 / 4 - 1 / (n : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [show (Ioc 1 2 : Finset ℕ) = {2} by decide]; norm_num
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have h : 1 / ((n : ℝ) + 1) ^ 2 ≤ 1 / n - 1 / (n + 1) := by
        rw [show 1 / (n : ℝ) - 1 / (n + 1) = 1 / (n * (n + 1)) by field_simp; ring]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      push_cast
      linarith
  rcases le_or_gt 2 n with hn | hn
  · have := key n hn
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  · rw [Finset.Ioc_eq_empty (by omega)]; norm_num

lemma sum_inv_le (n : ℕ) : ∑ d ∈ Ioc 1 n, 1 / (d : ℝ) ≤ 1 + Real.log n := by
  calc ∑ d ∈ Ioc 1 n, 1 / (d : ℝ) ≤ ∑ d ∈ Icc 1 n, (d : ℝ)⁻¹ := by
        simp only [one_div]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun d hd => by simp only [mem_Ioc, mem_Icc] at hd ⊢; omega)
          (fun _ _ _ => by positivity)
    _ = (harmonic n : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ 1 + Real.log n := harmonic_le_one_add_log n

lemma Phi_lower {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ 2 / 8 - N * (1 + Real.log N) / 2 ≤ Farey.Φ N := by
  rw [Phi_eq_moebius]
  have hsplit : Ioc 0 N = insert 1 (Ioc 1 N) := by
    ext d; simp only [mem_Ioc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp), ArithmeticFunction.moebius_apply_one, Nat.div_one]
  have hNr : (0 : ℝ) ≤ N := by positivity
  have hterm : ∀ d ∈ Ioc 1 N,
      -((N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) / 2 + N * (1 / (d : ℝ)) / 2) ≤
        (μ d : ℝ) * (((N / d : ℕ) : ℝ) * ((N / d : ℕ) + 1) / 2) := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by
      have : 0 < d := by simp only [mem_Ioc] at hd; omega
      exact_mod_cast this
    set k : ℝ := ((N / d : ℕ) : ℝ) with hk
    have hk0 : 0 ≤ k := by positivity
    have hkN : k ≤ (N : ℝ) / d := Nat.cast_div_le
    have hμ : -1 ≤ (μ d : ℝ) := by
      have := (abs_le.1 (ArithmeticFunction.abs_moebius_le_one (n := d))).1
      exact_mod_cast this
    have hkk : k * (k + 1) ≤ (N / d : ℝ) * (N / d + 1) :=
      mul_le_mul hkN (by linarith) (by positivity) (by positivity)
    have e : (N : ℝ) ^ 2 * (1 / (d : ℝ) ^ 2) / 2 + N * (1 / (d : ℝ)) / 2 =
        (N / d : ℝ) * (N / d + 1) / 2 := by field_simp
    rw [e]
    have hkk0 : 0 ≤ k * (k + 1) := by positivity
    nlinarith
  have hS := Finset.sum_le_sum hterm
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.mul_sum] at hS
  have h1 := sum_inv_sq_le N
  have h2 := sum_inv_le N
  have hlog : 0 ≤ 1 + Real.log N := by
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg (N : ℝ)),
    mul_le_mul_of_nonneg_left h2 hNr]

lemma Phi_eventually : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ 2 / 16 ≤ Farey.Φ N := by
  have h1 := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 16 by norm_num)
  have h2 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1
  filter_upwards [h2, eventually_ge_atTop 16] with N hN h16
  have hN1 : (16 : ℝ) ≤ N := by exact_mod_cast h16
  simp only [id, Real.norm_eq_abs] at hN
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ N)] at hN
  have hlog : Real.log N ≤ N / 16 := by linarith [le_abs_self (Real.log N)]
  have := Phi_lower (N := N) (by omega)
  nlinarith

/-! ### RH ⇒ Franel's and Landau's bounds -/

/-- **RH ⇒ Franel**: `∑_ν (r_ν − ν/Φ)² = O(N^{−1+ε})` for every ε > 0. -/
theorem franel_bound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε : ℝ, 0 < ε → (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-1 + ε) := by
  intro ε hε
  have hM := MertensRH.mertens_bound_of_riemannHypothesis hRH (ε / 4) (by positivity)
  rw [← isBigO_norm_left] at hM
  simp_rw [LiouvilleRH.norm_mertens] at hM
  rw [isBigO_norm_left] at hM
  obtain ⟨C, hC⟩ := hM.bound
  have hev : ∀ᶠ m : ℕ in atTop,
      |∑ k ∈ Ioc 0 m, (μ k : ℝ)| ≤ C * (m : ℝ) ^ ((1 : ℝ) / 2 + ε / 4) := by
    filter_upwards [hC] with m hm
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), LiouvilleRH.icc_eq] at hm
  obtain ⟨K, hK0, hK⟩ := LiouvilleRH.global_bound (G := fun m => ∑ k ∈ Ioc 0 m, (μ k : ℝ))
    (by positivity) (by simp) hev
  obtain ⟨Z, hZ⟩ := integral_Ef_sq_le (θ := 1 / 2 + ε / 4) (by linarith) hK0 hK
  refine IsBigO.of_bound (256 * (5 / 2 + 2 * |Z|)) ?_
  filter_upwards [Phi_eventually, eventually_ge_atTop 1] with N hΦ hN1
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) with hxdef
  set y : ℝ := x ^ (-1 + ε) with hydef
  have hy0 : 0 < y := by positivity
  have hD2 : 0 ≤ Farey.D2 N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg hD2, Real.norm_of_nonneg hy0.le]
  have hxy : x ^ ((2 : ℝ) + (-1 + ε)) = x ^ 2 * y := by
    rw [Real.rpow_add hx0, Real.rpow_two]
  have hy1 : x ^ (2 * ((1 : ℝ) / 2 + ε / 4)) ≤ x ^ 2 * y := by
    rw [← hxy]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hy2 : 1 ≤ x ^ 2 * y := by
    rw [← hxy]; exact Real.one_le_rpow hx1 (by linarith)
  have hint := hZ N hN1
  have hmain := D2_le hN1
  have hΦN : (Farey.Φ N : ℝ) ≤ x ^ 2 := by
    have := Farey.card_farey_le N
    have : ((Farey.farey N).card : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast this
    simpa [Farey.Φ, sq] using this
  have hZb : Z * x ^ (2 * ((1 : ℝ) / 2 + ε / 4)) ≤ |Z| * (x ^ 2 * y) :=
    (mul_le_mul_of_nonneg_right (le_abs_self Z) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hy1 (abs_nonneg Z))
  have hx2 : 0 ≤ x ^ 2 := by positivity
  -- Φ² D2 ≤ (5/2 + 2|Z|) x⁴ y
  have hup : (Farey.Φ N : ℝ) ^ 2 * Farey.D2 N ≤ (5 / 2 + 2 * |Z|) * (x ^ 2 * (x ^ 2 * y)) := by
    have hI : 2 * x ^ 2 * (∫ t in (0 : ℝ)..1, Ef N t ^ 2) ≤
        2 * x ^ 2 * (1 / 4 + |Z| * (x ^ 2 * y)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hA : x ^ 2 ≤ x ^ 2 * (x ^ 2 * y) := by nlinarith
    nlinarith
  have hlo : x ^ 2 * x ^ 2 / 256 * Farey.D2 N ≤ (Farey.Φ N : ℝ) ^ 2 * Farey.D2 N := by
    apply mul_le_mul_of_nonneg_right _ hD2
    have : 0 ≤ x ^ 2 / 16 := by positivity
    nlinarith
  have hx4 : 0 < x ^ 2 * x ^ 2 := by positivity
  have : x ^ 2 * x ^ 2 * Farey.D2 N ≤ x ^ 2 * x ^ 2 * (256 * (5 / 2 + 2 * |Z|) * y) := by
    nlinarith
  exact le_of_mul_le_mul_left this hx4

/-- **RH ⇒ Landau**: `∑_ν |r_ν − ν/Φ| = O(N^{1/2+ε})` for every ε > 0. -/
theorem landau_bound_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∀ ε > 0, (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := (franel_bound_of_riemannHypothesis hRH (2 * ε) (by positivity)).bound
  refine IsBigO.of_bound (Real.sqrt |C|) ?_
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1
  have hx1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hx0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) with hxdef
  have hD2 : 0 ≤ Farey.D2 N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw : 0 < x ^ ((1 : ℝ) / 2 + ε) := by positivity
  rw [Real.norm_of_nonneg hD2, Real.norm_of_nonneg (by positivity)] at hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hw.le]
  have hsq : x ^ 2 * x ^ (-1 + 2 * ε) = (x ^ ((1 : ℝ) / 2 + ε)) ^ 2 := by
    rw [← Real.rpow_two (x ^ _), ← Real.rpow_mul hx0.le, ← Real.rpow_two x, ← Real.rpow_add hx0]
    ring_nf
  have h1 := Farey.D_sq_le N
  have h2 : Farey.D N ^ 2 ≤ |C| * (x ^ ((1 : ℝ) / 2 + ε)) ^ 2 := by
    rw [← hsq]
    have := mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity))) (sq_nonneg x)
    nlinarith
  calc |Farey.D N| ≤ Real.sqrt (|C| * (x ^ ((1 : ℝ) / 2 + ε)) ^ 2) := Real.abs_le_sqrt h2
    _ = Real.sqrt |C| * x ^ ((1 : ℝ) / 2 + ε) := by
      rw [Real.sqrt_mul (abs_nonneg C), Real.sqrt_sq hw.le]

/-- **Franel's criterion**: RH ⇔ `∑_ν (r_ν − ν/Φ)² = O(N^{−1+ε})` for every ε > 0. -/
theorem riemannHypothesis_iff_franel_bound :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => Farey.D2 N) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-1 + ε) :=
  ⟨franel_bound_of_riemannHypothesis, Farey.riemannHypothesis_of_franel_bound⟩

/-- **Landau's criterion**: RH ⇔ `∑_ν |r_ν − ν/Φ| = O(N^{1/2+ε})` for every ε > 0. -/
theorem riemannHypothesis_iff_landau_bound :
    RiemannHypothesis ↔ ∀ ε > 0,
      (fun N : ℕ => Farey.D N) =O[atTop] fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) :=
  ⟨landau_bound_of_riemannHypothesis, Farey.riemannHypothesis_of_landau_bound⟩

end LeanClassics.Franel
