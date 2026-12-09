/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LiouvilleRH.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
RH holds iff Liouville's L(N) = ∑_{n ≤ N} λ(n) = O(N^{1/2+ε}) for every ε > 0 (Mathlib's `liouville`).

Both directions reduce to Littlewood's criterion for M(N) = ∑_{n ≤ N} μ(n) (`MertensRH`) through two
Dirichlet-convolution identities, read off on prime powers (all functions are multiplicative):
* λ = q * μ with q = λ * 1, since 1 * μ = 1; q(p^k) = ∑_{j ≤ k} (−1)^j = [k even].
* μ = ν * λ with ν = μ² * μ, since μ² * λ = 1 (on p^k, k ≥ 1: (−1)^k + (−1)^{k−1} = 0);
  ν(p^k) = 1, 0, −1, 0, 0, … for k = 0, 1, 2, ….
So q and ν are bounded by 1 and vanish off the squares, hence ∑_a |q(a)| a^{−θ} and ∑_a |ν(a)| a^{−θ}
converge for θ > 1/2. If G(m) = ∑_{k ≤ m} g(k) satisfies |G(m)| ≤ C m^θ, then
∑_{n ≤ N} (f * g)(n) = ∑_{a ≤ N} f(a) G(N/a) (Mathlib's `sum_Ioc_mul_eq_sum_sum`) is at most
C N^θ ∑_a |f(a)| a^{−θ}. With (f, g) = (q, μ) this turns RH's bound on M into one on L; with
(f, g) = (ν, λ) it turns a bound on L into one on M.
-/
import LeanClassics.MertensRH

open Filter Asymptotics Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable section

namespace LeanClassics.LiouvilleRH

/-- q = λ * 1, the indicator of the nonzero squares. -/
def q : ArithmeticFunction ℤ := liouville * (ζ : ArithmeticFunction ℤ)

/-- ν = μ² * μ, the coefficients of 1/ζ(2s). -/
def nu : ArithmeticFunction ℤ := (pmul μ μ) * μ

lemma mul_prime_pow (f g : ArithmeticFunction ℤ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ i ∈ range (k + 1), f (p ^ i) * g (p ^ (k - i)) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => f x * g y), Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.pow_div (by simpa [Nat.lt_succ_iff] using hi) hp.pos]

lemma liouville_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) : liouville (p ^ i) = (-1) ^ i := by
  rw [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp]

lemma moebius_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    μ (p ^ i) = if i = 0 then 1 else if i = 1 then -1 else 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · rw [moebius_apply_prime_pow hp hi.ne', if_neg hi.ne']

lemma musq_prime_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    (pmul μ μ) (p ^ i) = if i ≤ 1 then 1 else 0 := by
  rw [pmul_apply, moebius_prime_pow hp]
  rcases i with _ | _ | i <;> simp

lemma sum_neg_one_pow (k : ℕ) : ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i = if Even k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    rcases Nat.even_or_odd k with h | h
    · have h' : ¬Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.2 h
      rw [if_pos h, if_neg h', pow_succ, h.neg_one_pow]; norm_num
    · have h' : Even (k + 1) := by rw [Nat.even_add_one]; exact Nat.not_even_iff_odd.2 h
      rw [if_neg (Nat.not_even_iff_odd.2 h), if_pos h', pow_succ, h.neg_one_pow]; norm_num

lemma q_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) : q (p ^ k) = if Even k then 1 else 0 := by
  rw [q, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [liouville_prime_pow hp]
  exact sum_neg_one_pow k

lemma nu_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nu (p ^ k) = if k = 0 then 1 else if k = 2 then -1 else 0 := by
  rw [nu, mul_prime_pow _ _ hp]
  rcases k with _ | m
  · rw [sum_range_one, musq_prime_pow hp, moebius_prime_pow hp]; simp
  · rw [sum_range_succ', sum_range_succ',
      sum_eq_zero (fun i _ => by rw [musq_prime_pow hp, if_neg (by omega), zero_mul])]
    rw [musq_prime_pow hp, musq_prime_pow hp, if_pos (by omega), if_pos (by omega),
      moebius_prime_pow hp, moebius_prime_pow hp]
    rcases m with _ | _ | m <;> simp

lemma musq_mul_liouville : (pmul μ μ) * liouville = 1 := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((isMultiplicative_moebius.pmul isMultiplicative_moebius).mul isMultiplicative_liouville) _
    isMultiplicative_one).2 fun p k hp => ?_
  rw [mul_prime_pow _ _ hp, one_apply]
  rcases k with _ | m
  · rw [sum_range_one, musq_prime_pow hp, liouville_prime_pow hp]; simp
  · rw [sum_range_succ', sum_range_succ',
      sum_eq_zero (fun i _ => by rw [musq_prime_pow hp, if_neg (by omega), zero_mul])]
    rw [musq_prime_pow hp, musq_prime_pow hp, if_pos (by omega), if_pos (by omega),
      liouville_prime_pow hp, liouville_prime_pow hp,
      if_neg (by have := hp.one_lt; rw [Nat.pow_eq_one]; omega)]
    rw [show m + 1 - (0 + 1) = m by omega, show m + 1 - 0 = m + 1 by omega, pow_succ]
    ring

/-- λ = q * μ. -/
lemma liouville_eq : liouville = q * μ := by
  rw [q, mul_assoc, coe_zeta_mul_moebius, mul_one]

/-- μ = ν * λ. -/
lemma moebius_eq : (μ : ArithmeticFunction ℤ) = nu * liouville := by
  rw [nu, mul_assoc, mul_comm (μ : ArithmeticFunction ℤ) liouville, ← mul_assoc,
    musq_mul_liouville, one_mul]

/-- A multiplicative function with |f(p^k)| ≤ 1, vanishing at odd prime powers, is bounded by 1 and
vanishes off the squares. -/
lemma square_support {f : ArithmeticFunction ℤ} (hf : f.IsMultiplicative)
    (h1 : ∀ p k : ℕ, p.Prime → |f (p ^ k)| ≤ 1)
    (h2 : ∀ p k : ℕ, p.Prime → f (p ^ k) ≠ 0 → Even k) (n : ℕ) :
    |f n| ≤ 1 ∧ (f n ≠ 0 → ∃ e, n = e ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [IsMultiplicative.multiplicative_factorization f hf hn]
  refine ⟨?_, fun hne => ?_⟩
  · rw [Finsupp.prod, abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _)
      fun p hp => h1 p _ (Nat.prime_of_mem_primeFactors (by simpa using hp))
  · rw [Finsupp.prod, prod_ne_zero_iff] at hne
    have hev : ∀ p ∈ n.factorization.support, 2 ∣ n.factorization p := fun p hp =>
      even_iff_two_dvd.1 (h2 p _ (Nat.prime_of_mem_primeFactors (by simpa using hp)) (hne p hp))
    refine ⟨n.factorization.prod fun p k => p ^ (k / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [Finsupp.prod, Finsupp.prod, ← prod_pow]
    refine prod_congr rfl fun p hp => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hev p hp)]

lemma q_support (n : ℕ) : |q n| ≤ 1 ∧ (q n ≠ 0 → ∃ e, n = e ^ 2) :=
  square_support (f := q) (isMultiplicative_liouville.mul isMultiplicative_zeta.natCast)
    (fun p k hp => by rw [q_prime_pow hp]; split_ifs <;> simp)
    (fun p k hp h => by rw [q_prime_pow hp] at h; split_ifs at h with hk; exacts [hk, absurd rfl h]) n

lemma nu_support (n : ℕ) : |nu n| ≤ 1 ∧ (nu n ≠ 0 → ∃ e, n = e ^ 2) :=
  square_support (f := nu) ((isMultiplicative_moebius.pmul isMultiplicative_moebius).mul
      isMultiplicative_moebius)
    (fun p k hp => by rw [nu_prime_pow hp]; split_ifs <;> simp)
    (fun p k hp h => by
      rw [nu_prime_pow hp] at h
      split_ifs at h with h0 h2
      · rw [h0]; exact ⟨0, rfl⟩
      · rw [h2]; exact ⟨1, rfl⟩
      · exact absurd rfl h) n

lemma summable_square_support {f : ArithmeticFunction ℤ}
    (hQ : ∀ n, |f n| ≤ 1 ∧ (f n ≠ 0 → ∃ e, n = e ^ 2)) {θ : ℝ} (hθ : 1 / 2 < θ) :
    Summable (fun n : ℕ => |(f n : ℝ)| * (n : ℝ) ^ (-θ)) := by
  have hinj : Function.Injective (fun e : ℕ => e ^ 2) := Nat.pow_left_injective two_ne_zero
  have hzero : ∀ x ∉ Set.range (fun e : ℕ => e ^ 2),
      (fun n : ℕ => |(f n : ℝ)| * (n : ℝ) ^ (-θ)) x = 0 := by
    intro x hx
    by_contra hne
    have hfx : f x ≠ 0 := by intro h; apply hne; simp [h]
    obtain ⟨e, rfl⟩ := (hQ x).2 hfx
    exact hx ⟨e, rfl⟩
  rw [← hinj.summable_iff hzero]
  refine Summable.of_nonneg_of_le
    (fun e => mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (fun e => ?_)
    (Real.summable_nat_rpow.2 (show -(2 * θ) < -1 by linarith))
  show |(f (e ^ 2) : ℝ)| * (((e ^ 2 : ℕ) : ℝ)) ^ (-θ) ≤ (e : ℝ) ^ (-(2 * θ))
  have h1 : |(f (e ^ 2) : ℝ)| ≤ 1 := by
    rw [← Int.cast_abs]; exact_mod_cast (hQ _).1
  have h2 : (((e ^ 2 : ℕ) : ℝ)) ^ (-θ) = (e : ℝ) ^ (-(2 * θ)) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring
  rw [h2]
  calc |(f (e ^ 2) : ℝ)| * (e : ℝ) ^ (-(2 * θ)) ≤ 1 * (e : ℝ) ^ (-(2 * θ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := one_mul _

lemma global_bound {G : ℕ → ℝ} {C θ : ℝ} (hθ : 0 ≤ θ) (h0 : G 0 = 0)
    (h : ∀ᶠ m : ℕ in atTop, |G m| ≤ C * (m : ℝ) ^ θ) :
    ∃ C', 0 ≤ C' ∧ ∀ m : ℕ, |G m| ≤ C' * (m : ℝ) ^ θ := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  have hB : 0 ≤ ∑ m ∈ range N₀, |G m| := sum_nonneg fun _ _ => abs_nonneg _
  have hC : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨max C 0 + ∑ m ∈ range N₀, |G m|, by positivity, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [h0, abs_zero]; positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ θ := Real.one_le_rpow (by exact_mod_cast hm) hθ
  rcases le_or_gt N₀ m with hle | hlt
  · calc |G m| ≤ C * (m : ℝ) ^ θ := hN₀ m hle
      _ ≤ max C 0 * (m : ℝ) ^ θ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hle : |G m| ≤ ∑ m ∈ range N₀, |G m| :=
      single_le_sum (f := fun m => |G m|) (fun _ _ => abs_nonneg _) (mem_range.2 hlt)
    nlinarith

lemma transfer {f g : ArithmeticFunction ℤ} (hQ : ∀ n, |f n| ≤ 1 ∧ (f n ≠ 0 → ∃ e, n = e ^ 2))
    {θ C : ℝ} (hθ : 1 / 2 < θ) (hC0 : 0 ≤ C)
    (hG : ∀ m : ℕ, |∑ k ∈ Ioc 0 m, (g k : ℝ)| ≤ C * (m : ℝ) ^ θ) :
    ∃ K, ∀ N : ℕ, |∑ n ∈ Ioc 0 N, ((f * g) n : ℝ)| ≤ K * (N : ℝ) ^ θ := by
  have hs := summable_square_support hQ hθ
  have hθ0 : 0 < θ := by linarith
  refine ⟨C * ∑' n, |(f n : ℝ)| * (n : ℝ) ^ (-θ), fun N => ?_⟩
  have hid : ∑ n ∈ Ioc 0 N, ((f * g) n : ℝ) =
      ∑ n ∈ Ioc 0 N, (f n : ℝ) * ∑ m ∈ Ioc 0 (N / n), (g m : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (sum_Ioc_mul_eq_sum_sum f g N)
    push_cast at this
    exact this
  rw [hid]
  calc |∑ n ∈ Ioc 0 N, (f n : ℝ) * ∑ m ∈ Ioc 0 (N / n), (g m : ℝ)|
      ≤ ∑ n ∈ Ioc 0 N, |(f n : ℝ)| * (C * ((N / n : ℕ) : ℝ) ^ θ) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hG _) (abs_nonneg _)
    _ ≤ ∑ n ∈ Ioc 0 N, C * (N : ℝ) ^ θ * (|(f n : ℝ)| * (n : ℝ) ^ (-θ)) := by
        refine sum_le_sum fun n hn => ?_
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
        have h1 : ((N / n : ℕ) : ℝ) ^ θ ≤ (N : ℝ) ^ θ * (n : ℝ) ^ (-θ) := by
          rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, ← Real.div_rpow (Nat.cast_nonneg _) hn0.le]
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le hθ0.le
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg (f n : ℝ)) hC0)
        calc |(f n : ℝ)| * (C * ((N / n : ℕ) : ℝ) ^ θ)
            = |(f n : ℝ)| * C * ((N / n : ℕ) : ℝ) ^ θ := by ring
          _ ≤ |(f n : ℝ)| * C * ((N : ℝ) ^ θ * (n : ℝ) ^ (-θ)) := h2
          _ = C * (N : ℝ) ^ θ * (|(f n : ℝ)| * (n : ℝ) ^ (-θ)) := by ring
    _ = C * (N : ℝ) ^ θ * ∑ n ∈ Ioc 0 N, |(f n : ℝ)| * (n : ℝ) ^ (-θ) := by rw [mul_sum]
    _ ≤ C * (N : ℝ) ^ θ * ∑' n, |(f n : ℝ)| * (n : ℝ) ^ (-θ) :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ fun i _ => by positivity) (by positivity)
    _ = C * (∑' n, |(f n : ℝ)| * (n : ℝ) ^ (-θ)) * (N : ℝ) ^ θ := by ring

lemma icc_eq (N : ℕ) : Finset.Icc 1 N = Finset.Ioc 0 N := by
  ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

lemma isBigO_mul {f g : ArithmeticFunction ℤ} (hQ : ∀ n, |f n| ≤ 1 ∧ (f n ≠ 0 → ∃ e, n = e ^ 2))
    {θ : ℝ} (hθ : 1 / 2 < θ)
    (h : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (g n : ℝ)) =O[atTop] fun N : ℕ => (N : ℝ) ^ θ) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, ((f * g) n : ℝ)) =O[atTop] fun N : ℕ => (N : ℝ) ^ θ := by
  obtain ⟨C, hC⟩ := h.bound
  have hev : ∀ᶠ m : ℕ in atTop, |∑ k ∈ Ioc 0 m, (g k : ℝ)| ≤ C * (m : ℝ) ^ θ := by
    filter_upwards [hC] with m hm
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), icc_eq] at hm
  obtain ⟨C', hC'0, hC'⟩ := global_bound (G := fun m => ∑ k ∈ Ioc 0 m, (g k : ℝ))
    (by linarith) (by simp) hev
  obtain ⟨K, hK⟩ := transfer hQ hθ hC'0 hC'
  refine IsBigO.of_bound K (Eventually.of_forall fun N => ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), icc_eq]
  exact hK N

lemma norm_mertens (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, (μ k : ℂ)‖ = ‖∑ k ∈ Finset.Icc 1 N, ((μ k : ℤ) : ℝ)‖ := by
  rw [← Complex.norm_real]; push_cast; rfl

/-- **RH ⇔ L(N) = O(N^{1/2+ε})** for Liouville's λ, every ε > 0. -/
theorem riemannHypothesis_iff_liouville_bound :
    RiemannHypothesis ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (liouville n : ℝ)) =O[atTop]
        fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  rw [MertensRH.riemannHypothesis_iff_mertens_bound]
  constructor
  · intro h ε hε
    have hM := h ε hε
    rw [← isBigO_norm_left] at hM
    simp_rw [norm_mertens] at hM
    rw [isBigO_norm_left] at hM
    rw [liouville_eq]
    exact isBigO_mul q_support (by linarith) hM
  · intro h ε hε
    rw [← isBigO_norm_left]
    simp_rw [norm_mertens]
    rw [isBigO_norm_left, moebius_eq]
    exact isBigO_mul nu_support (by linarith) (h ε hε)

end LeanClassics.LiouvilleRH
