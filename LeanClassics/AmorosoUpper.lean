/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/AmorosoUpper.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Amoroso's criterion, the direction from a Mertens bound to a height bound.

If `|M(n)| ≤ C n^a` for all `n` (`1/2 < a ≤ 1`), then `h̃(F_N) ≤ B N^a` for all `N ≥ 1`.

Proof. Put `R = e^{1/N²}`, `q = 1/R`. Every root of `F_N` lies on the unit circle, so
`log⁺ ‖F_N(e^{iθ})‖ ≤ log⁺ ‖F_N(R e^{iθ})‖ ≤ |log ‖F_N(R e^{iθ})‖|`. Off the circle
`log ‖F_N(z)‖ = ∑_{d ≤ N} M(⌊N/d⌋) log ‖z^d − 1‖`, and for `z = R e^{iθ}` this is
`N^{-2} ∑_d d M(⌊N/d⌋) + E(θ)` with `|N^{-2} ∑_d d M(⌊N/d⌋)| ≤ 1` and
`E(θ) = ∑_d M(⌊N/d⌋) log ‖1 − (q e^{−iθ})^d‖ = ∑_k a_k cos kθ`,
`a_k = −q^k ∑_{d ≤ N, d ∣ k} M(⌊N/d⌋) d/k`. Then `|a_k| ≤ C N^a d(k) k^{−a}`, so by Parseval
`∫₀^{2π} E² = π ∑ a_k² ≤ π C² N^{2a} K` with `K = ∑ (d(k) k^{−a})² < ∞` (divisor bound), and
`∫ |E| ≤ (3/2) π A` for `A = C N^a √K + 1`.
-/
import LeanClassics.AmorosoFourier
import LeanClassics.DivisorBound

open Real MeasureTheory intervalIntegral Finset Filter Topology

noncomputable section

namespace LeanClassics.Amoroso

/-- `β N k = ∑_{d ≤ N} M(⌊N/d⌋) c d k`, with `c d k = d/k` on multiples of `d`. -/
def β (N k : ℕ) : ℝ := ∑ d ∈ Icc 1 N, M (N / d) * c d k

lemma β_zero (N : ℕ) : β N 0 = 0 := by simp [β, c_zero]

theorem hasSum_sum_ℓ {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) (θ : ℝ) :
    HasSum (fun k : ℕ => -(ρ ^ k * β N k) * Real.cos (k * θ))
      (∑ d ∈ Icc 1 N, M (N / d) * ℓ ρ θ d) := by
  have h := hasSum_sum (s := Icc 1 N) fun d hd =>
    (hasSum_ℓ hρ0 hρ1 θ (d := d) (by have := (mem_Icc.mp hd).1; omega)).mul_left (M (N / d))
  refine h.congr_fun fun k => ?_
  rw [β, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  exact sum_congr rfl fun d _ => by ring

lemma abs_β_le (N k : ℕ) : |β N k| ≤ ∑ d ∈ Icc 1 N, |M (N / d)| * d := by
  unfold β
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_c_le d k) (abs_nonneg _)

lemma summable_coeff {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    Summable fun k : ℕ => |-(ρ ^ k * β N k)| := by
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one hρ0 hρ1).mul_left (∑ d ∈ Icc 1 N, |M (N / d)| * d))
  rw [abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hρ0 k), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_β_le N k) (pow_nonneg hρ0 k)

lemma norm_pow_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) {d : ℕ} (hd : 0 < d) :
    ‖((ρ : ℂ) * Complex.exp (θ * Complex.I)) ^ d‖ < 1 := by
  rw [norm_pow, norm_ofReal_mul_exp hρ0]
  exact pow_lt_one₀ hρ0 hρ1 hd.ne'

lemma one_sub_pow_ne_zero {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (θ : ℝ) {d : ℕ} (hd : 0 < d) :
    ‖1 - ((ρ : ℂ) * Complex.exp (θ * Complex.I)) ^ d‖ ≠ 0 := by
  intro h0
  rw [norm_eq_zero, sub_eq_zero] at h0
  have := norm_pow_lt_one hρ0 hρ1 θ hd
  rw [← h0, norm_one] at this
  exact lt_irrefl _ this

lemma continuous_ℓ {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {d : ℕ} (hd : 0 < d) :
    Continuous fun θ : ℝ => ℓ ρ θ d := by
  unfold ℓ
  exact Continuous.log (by fun_prop) fun θ => one_sub_pow_ne_zero hρ0 hρ1 θ hd

/-- Outside the circle: `log ‖F_N(R e^{iθ})‖ = (log R) ∑_d d M(⌊N/d⌋) + ∑_d M(⌊N/d⌋) ℓ(1/R, −θ, d)`. -/
theorem log_norm_eval_F_outside (N : ℕ) {R : ℝ} (hR : 1 < R) (θ : ℝ) :
    Real.log ‖(F N).eval ((R : ℂ) * Complex.exp (θ * Complex.I))‖ =
      Real.log R * ∑ d ∈ Icc 1 N, M (N / d) * d + ∑ d ∈ Icc 1 N, M (N / d) * ℓ R⁻¹ (-θ) d := by
  have hR0 : 0 < R := by linarith
  set z : ℂ := (R : ℂ) * Complex.exp (θ * Complex.I) with hz
  set w : ℂ := ((R⁻¹ : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) with hw
  have hzn : ‖z‖ = R := norm_ofReal_mul_exp hR0.le θ
  have hzw : z * w = 1 := by
    rw [hz, hw, show (R : ℂ) * Complex.exp (θ * Complex.I) *
        (((R⁻¹ : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) =
        ((R * R⁻¹ : ℝ) : ℂ) * (Complex.exp (θ * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))
        by push_cast; ring, ← Complex.exp_add, mul_inv_cancel₀ hR0.ne']
    push_cast; simp
  rw [log_norm_eval_F (by rw [hzn]; exact hR.ne') N, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
  have hfac : z ^ d - 1 = z ^ d * (1 - w ^ d) := by
    rw [mul_sub, mul_one, ← mul_pow, hzw, one_pow]
  have hw1 := one_sub_pow_ne_zero (inv_nonneg.mpr hR0.le) (inv_lt_one_of_one_lt₀ hR) (-θ) hd0
  rw [hfac, norm_mul, norm_pow, hzn, Real.log_mul (pow_ne_zero _ hR0.ne') hw1, Real.log_pow]
  simp only [ℓ]
  ring

/-! ### The divisor-weighted bound on the coefficients -/

lemma abs_β_le_rpow {C a : ℝ} (hC : 0 ≤ C) (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hM : ∀ n : ℕ, |M n| ≤ C * (n : ℝ) ^ a) (N k : ℕ) (hk : 0 < k) :
    |β N k| ≤ C * (N : ℝ) ^ a * ((k.divisors.card : ℝ) * (k : ℝ) ^ (-a)) := by
  set X : ℝ := C * (N : ℝ) ^ a * (k : ℝ) ^ (-a) with hX
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (mul_nonneg hC (by positivity)) (by positivity)
  have hterm : ∀ d ∈ Icc 1 N, |M (N / d)| * |c d k| ≤ if d ∣ k then X else 0 := by
    intro d hd
    have hd0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
    unfold c
    split_ifs with hdk
    · have hdkle : (d : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk hdk
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      rw [abs_of_nonneg (show (0 : ℝ) ≤ d / k by positivity)]
      have h1 : |M (N / d)| ≤ C * ((N : ℝ) / d) ^ a := by
        refine (hM _).trans (mul_le_mul_of_nonneg_left ?_ hC)
        exact Real.rpow_le_rpow (by positivity) (Nat.cast_div_le) ha0.le
      have hd1 : (d : ℝ) ^ (1 - a) ≤ (k : ℝ) ^ (1 - a) :=
        Real.rpow_le_rpow hdpos.le hdkle (by linarith)
      have e1 : ((N : ℝ) / d) ^ a * d = (N : ℝ) ^ a * (d : ℝ) ^ (1 - a) := by
        rw [Real.div_rpow (by positivity) hdpos.le, Real.rpow_sub hdpos, Real.rpow_one]
        field_simp
      have e2 : (k : ℝ) ^ (-a) = (k : ℝ) ^ (1 - a) / k := by
        rw [Real.rpow_sub hkpos, Real.rpow_one, Real.rpow_neg hkpos.le]
        field_simp
      calc |M (N / d)| * ((d : ℝ) / k) ≤ C * ((N : ℝ) / d) ^ a * ((d : ℝ) / k) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = C * (((N : ℝ) / d) ^ a * d) / k := by ring
        _ = C * (N : ℝ) ^ a * (d : ℝ) ^ (1 - a) / k := by rw [e1]; ring
        _ ≤ C * (N : ℝ) ^ a * (k : ℝ) ^ (1 - a) / k := by gcongr
        _ = X := by rw [hX, e2]; ring
    · simp
  calc |β N k| ≤ ∑ d ∈ Icc 1 N, |M (N / d)| * |c d k| := by
        unfold β
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ d ∈ Icc 1 N, if d ∣ k then X else 0 := sum_le_sum hterm
    _ = ((Icc 1 N).filter (· ∣ k)).card * X := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ (k.divisors.card : ℝ) * X := by
        refine mul_le_mul_of_nonneg_right ?_ hX0
        exact_mod_cast card_le_card fun d hd => by
          rw [mem_filter] at hd
          exact Nat.mem_divisors.mpr ⟨hd.2, hk.ne'⟩
    _ = C * (N : ℝ) ^ a * ((k.divisors.card : ℝ) * (k : ℝ) ^ (-a)) := by rw [hX]; ring

/-- `T k = d(k) k^{−a}`, square-summable for `a > 1/2`. -/
def T (a : ℝ) (k : ℕ) : ℝ := (k.divisors.card : ℝ) * (k : ℝ) ^ (-a)

lemma T_nonneg (a : ℝ) (k : ℕ) : 0 ≤ T a k := by unfold T; positivity

lemma summable_T_sq {a : ℝ} (ha : 1 / 2 < a) : Summable fun k : ℕ => T a k ^ 2 := by
  set δ : ℝ := (2 * a - 1) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨Cτ, hCτ⟩ := LeanClassics.DivisorBound.sigma_zero_le_rpow hδ0
  have hp : 2 * (δ - a) < -1 := by rw [hδ]; linarith
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_)
    ((Real.summable_nat_rpow.mpr hp).mul_left (Cτ ^ 2))
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [T]
    positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (k.divisors.card : ℝ) ≤ Cτ * (k : ℝ) ^ δ := by
    have := hCτ k hk.ne'
    rwa [ArithmeticFunction.sigma_zero_apply] at this
  have h2 : T a k ≤ Cτ * (k : ℝ) ^ δ * (k : ℝ) ^ (-a) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  calc T a k ^ 2 ≤ (Cτ * (k : ℝ) ^ δ * (k : ℝ) ^ (-a)) ^ 2 :=
        pow_le_pow_left₀ (T_nonneg a k) h2 2
    _ = Cτ ^ 2 * ((k : ℝ) ^ (δ - a)) ^ 2 := by
        rw [mul_assoc, ← Real.rpow_add hkpos, ← sub_eq_add_neg, mul_pow]
    _ = Cτ ^ 2 * (k : ℝ) ^ (2 * (δ - a)) := by
        rw [← Real.rpow_natCast ((k : ℝ) ^ (δ - a)) 2, ← Real.rpow_mul hkpos.le]
        congr 2
        push_cast; ring

/-! ### The height bound -/

lemma posLog_le_abs_log (x : ℝ) : Real.posLog x ≤ |Real.log x| := by
  rw [Real.posLog_apply]
  exact max_le (abs_nonneg _) (le_abs_self _)

lemma continuous_posLog_eval (P : Polynomial ℂ) (ρ : ℝ) :
    Continuous fun θ : ℝ => Real.posLog ‖P.eval ((ρ : ℂ) * Complex.exp (θ * Complex.I))‖ :=
  Real.continuous_posLog.comp (continuous_norm.comp (P.continuous.comp (by fun_prop)))

lemma abs_sum_M_mul_le (N : ℕ) : |∑ d ∈ Icc 1 N, M (N / d) * d| ≤ (N : ℝ) * N := by
  calc |∑ d ∈ Icc 1 N, M (N / d) * d| ≤ ∑ d ∈ Icc 1 N, |M (N / d) * d| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Icc 1 N, (N : ℝ) := sum_le_sum fun d _ => by
        rw [abs_mul, Nat.abs_cast]
        calc |M (N / d)| * d ≤ ((N / d : ℕ) : ℝ) * d :=
              mul_le_mul_of_nonneg_right (abs_M_le _) (Nat.cast_nonneg _)
          _ ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
    _ = (N : ℝ) * N := by simp

/-- **Mertens bound ⇒ height bound.** -/
theorem height_F_le {C a : ℝ} (hC : 0 ≤ C) (ha : 1 / 2 < a) (ha1 : a ≤ 1)
    (hM : ∀ n : ℕ, |M n| ≤ C * (n : ℝ) ^ a) :
    ∃ B : ℝ, ∀ N : ℕ, 1 ≤ N → height (F N) ≤ B * (N : ℝ) ^ a := by
  set K : ℝ := ∑' k, T a k ^ 2 with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun k => sq_nonneg _
  refine ⟨7 / 4 + 3 / 4 * C * Real.sqrt K, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNa : 1 ≤ (N : ℝ) ^ a := Real.one_le_rpow (by exact_mod_cast hN) (by linarith)
  set R : ℝ := Real.exp (1 / ((N : ℝ) * N)) with hR
  have hR1 : 1 < R := Real.one_lt_exp_iff.mpr (by positivity)
  set q : ℝ := R⁻¹ with hq
  have hq0 : 0 ≤ q := inv_nonneg.mpr (by linarith)
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ hR1
  set a' : ℕ → ℝ := fun k => -(q ^ k * β N k) with ha'
  set E : ℝ → ℝ := fun θ => ∑ d ∈ Icc 1 N, M (N / d) * ℓ q (-θ) d with hE
  have hEs : ∀ θ, HasSum (fun k : ℕ => a' k * Real.cos (k * θ)) (E θ) := by
    intro θ
    have := hasSum_sum_ℓ hq0 hq1 N (-θ)
    simpa only [mul_neg, Real.cos_neg] using this
  have hEc : Continuous E := by
    refine continuous_finsetSum _ fun d hd => ?_
    have hd0 : 0 < d := by have := (mem_Icc.mp hd).1; omega
    exact continuous_const.mul ((continuous_ℓ hq0 hq1 hd0).comp continuous_neg)
  have ha's : Summable fun k => |a' k| := summable_coeff hq0 hq1 N
  have ha'0 : a' 0 = 0 := by simp [ha', β_zero]
  have hpars := integral_sq_eq ha's ha'0 hEc hEs
  -- ∑ a'_k² ≤ (C N^a)² K
  have hcoef : ∀ k, a' k ^ 2 ≤ (C * (N : ℝ) ^ a) ^ 2 * T a k ^ 2 := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [ha'0, zero_pow two_ne_zero]; positivity
    have h1 : |a' k| ≤ C * (N : ℝ) ^ a * T a k := by
      rw [ha', abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hq0 k)]
      calc q ^ k * |β N k| ≤ 1 * |β N k| :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1.le) (abs_nonneg _)
        _ ≤ C * (N : ℝ) ^ a * T a k := by
            rw [one_mul]; exact abs_β_le_rpow hC (by linarith) ha1 hM N k hk
    rw [← mul_pow, ← sq_abs (a' k)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsumsq : ∑' k, a' k ^ 2 ≤ (C * (N : ℝ) ^ a) ^ 2 * K := by
    rw [hK, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hcoef
      (Summable.of_nonneg_of_le (fun k => sq_nonneg _) hcoef ((summable_T_sq ha).mul_left _))
      ((summable_T_sq ha).mul_left _)
  set A : ℝ := C * (N : ℝ) ^ a * Real.sqrt K + 1 with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  have hE2 : ∫ θ in (0 : ℝ)..2 * π, E θ ^ 2 ≤ π * A ^ 2 := by
    rw [hpars]
    refine mul_le_mul_of_nonneg_left (hsumsq.trans ?_) pi_pos.le
    have : (C * (N : ℝ) ^ a) ^ 2 * K = (C * (N : ℝ) ^ a * Real.sqrt K) ^ 2 := by
      rw [mul_pow (C * (N : ℝ) ^ a), Real.sq_sqrt hK0]
    rw [this, hA]
    have : 0 ≤ C * (N : ℝ) ^ a * Real.sqrt K := by positivity
    nlinarith
  -- ∫ |E| ≤ (3/2) π A
  have hEabs : ∫ θ in (0 : ℝ)..2 * π, |E θ| ≤ 3 / 2 * π * A := by
    have hpt : ∀ θ, |E θ| ≤ E θ ^ 2 / (2 * A) + A / 2 := by
      intro θ
      rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (|E θ| - A), sq_abs (E θ)]
    calc ∫ θ in (0 : ℝ)..2 * π, |E θ| ≤ ∫ θ in (0 : ℝ)..2 * π, (E θ ^ 2 / (2 * A) + A / 2) :=
          integral_mono_on (by positivity) (hEc.abs.intervalIntegrable _ _)
            ((by fun_prop : Continuous fun θ => E θ ^ 2 / (2 * A) + A / 2).intervalIntegrable _ _)
            fun θ _ => hpt θ
      _ = (∫ θ in (0 : ℝ)..2 * π, E θ ^ 2) / (2 * A) + 2 * π * (A / 2) := by
          rw [intervalIntegral.integral_add (f := fun θ => E θ ^ 2 / (2 * A)) (g := fun _ => A / 2)
            (((hEc.pow 2).div_const _).intervalIntegrable _ _) intervalIntegrable_const,
            intervalIntegral.integral_div, intervalIntegral.integral_const]
          simp
      _ ≤ π * A ^ 2 / (2 * A) + 2 * π * (A / 2) := by gcongr
      _ = 3 / 2 * π * A := by field_simp; ring
  -- pointwise comparison with the outside circle
  have hpt : ∀ θ : ℝ, Real.posLog ‖(F N).eval (Complex.exp (θ * Complex.I))‖ ≤ 1 + |E θ| := by
    intro θ
    have hw : ‖Complex.exp (θ * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    calc Real.posLog ‖(F N).eval (Complex.exp (θ * Complex.I))‖
        ≤ Real.posLog ‖(F N).eval ((R : ℂ) * Complex.exp (θ * Complex.I))‖ :=
          Real.posLog_le_posLog ((neg_one_lt_zero.le).trans (norm_nonneg _)) (norm_eval_F_le_of_one_le N hw hR1.le)
      _ ≤ |Real.log ‖(F N).eval ((R : ℂ) * Complex.exp (θ * Complex.I))‖| := posLog_le_abs_log _
      _ = |Real.log R * ∑ d ∈ Icc 1 N, M (N / d) * d + E θ| := by
          rw [log_norm_eval_F_outside N hR1 θ]
      _ ≤ |Real.log R * ∑ d ∈ Icc 1 N, M (N / d) * d| + |E θ| := abs_add_le _ _
      _ ≤ 1 + |E θ| := by
          gcongr
          rw [abs_mul, hR, Real.log_exp, abs_of_pos (by positivity)]
          calc 1 / ((N : ℝ) * N) * |∑ d ∈ Icc 1 N, M (N / d) * d| ≤ 1 / ((N : ℝ) * N) * (N * N) :=
                mul_le_mul_of_nonneg_left (abs_sum_M_mul_le N) (by positivity)
            _ = 1 := by field_simp
  rw [height_eq]
  have hint : ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖(F N).eval (Complex.exp (θ * Complex.I))‖ ≤
      2 * π + 3 / 2 * π * A := by
    calc ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖(F N).eval (Complex.exp (θ * Complex.I))‖
        ≤ ∫ θ in (0 : ℝ)..2 * π, (1 + |E θ|) :=
          integral_mono_on (by positivity)
            ((show Continuous fun θ : ℝ => Real.posLog ‖(F N).eval (Complex.exp (θ * Complex.I))‖ by
              simpa using continuous_posLog_eval (F N) 1).intervalIntegrable _ _)
            ((continuous_const.add hEc.abs).intervalIntegrable _ _) fun θ _ => hpt θ
      _ = 2 * π + ∫ θ in (0 : ℝ)..2 * π, |E θ| := by
          rw [intervalIntegral.integral_add intervalIntegrable_const (hEc.abs.intervalIntegrable _ _)]
          simp
      _ ≤ 2 * π + 3 / 2 * π * A := by gcongr
  calc (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, Real.posLog ‖(F N).eval (Complex.exp (θ * Complex.I))‖
      ≤ (2 * π)⁻¹ * (2 * π + 3 / 2 * π * A) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 7 / 4 + 3 / 4 * C * Real.sqrt K * (N : ℝ) ^ a := by
        rw [hA]; field_simp; ring
    _ ≤ (7 / 4 + 3 / 4 * C * Real.sqrt K) * (N : ℝ) ^ a := by
        have : 0 ≤ 3 / 4 * C * Real.sqrt K * (N : ℝ) ^ a := by positivity
        nlinarith

end LeanClassics.Amoroso
