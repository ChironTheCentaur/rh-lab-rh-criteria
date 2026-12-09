/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/MoebiusSum.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
von Mangoldt (1897): ∑_{n ≥ 1} μ(n)/n = 0, i.e. m(N) = ∑_{n ≤ N} μ(n)/n → 0, from Landau's M(N) = o(N).

Proof. ∑_{d ≤ N} μ(d)⌊N/d⌋ = 1 gives N·m(N) = 1 + ∑_{d ≤ N} μ(d){N/d}. Fix K and split at a = ⌊N/K⌋:
the part d ≤ a is at most N/K. For a < d ≤ N, ⌊N/d⌋ < K and ∑_{a<d≤N} μ(d)⌊N/d⌋ = ∑_{k ≤ K} (M(N/k) − M(a)),
while summation by parts gives ∑_{a<d≤N} μ(d)/d = M(N)/(N+1) − M(a)/(a+1) + ∑_{a<d≤N} M(d)/(d(d+1)).
With |M(n)| ≤ ηn + C_η both are ≤ ηN·O(K) + O_η,K(1), so |m(N)| ≤ 1/K + O(η K) + o(1).
-/
import LeanClassics.Landau

open Real Filter Finset Topology

noncomputable section

namespace LeanClassics.MoebiusSum

local notation "μ" => ArithmeticFunction.moebius

/-- `M(n) = ∑_{d ≤ n} μ(d)`. -/
def Mf (n : ℕ) : ℝ := ∑ d ∈ Ioc 0 n, (μ d : ℝ)

lemma Mf_succ (n : ℕ) : Mf (n + 1) = Mf n + μ (n + 1) := by
  rw [Mf, Mf, Finset.sum_Ioc_succ_top (Nat.zero_le n)]

lemma abs_Mf_le (n : ℕ) : |Mf n| ≤ n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Ioc 0 n, |(μ d : ℝ)| ≤ ∑ d ∈ Ioc 0 n, (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => Landau.abs_moebius_le d
    _ = n := by simp

lemma Mf_bound {η : ℝ} (hη : 0 < η) : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, |Mf n| ≤ η * n + C := by
  have h := Landau.mertens_isLittleO.def hη
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h
  refine ⟨n₀, Nat.cast_nonneg _, fun n => ?_⟩
  rcases le_or_gt n₀ n with hn | hn
  · have := hn₀ n hn
    have e : Finset.Icc 1 n = Ioc 0 n := by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast] at this
    have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    rw [Mf]; linarith
  · have h1 := abs_Mf_le n
    have : (n : ℝ) ≤ n₀ := by exact_mod_cast hn.le
    have : 0 ≤ η * n := by positivity
    linarith

/-- Summation by parts on `(a, N]`. -/
lemma W_identity {a N : ℕ} (h : a ≤ N) :
    ∑ d ∈ Ioc a N, (μ d : ℝ) / d
      = Mf N / (N + 1) - Mf a / (a + 1) + ∑ d ∈ Ioc a N, Mf d / ((d : ℝ) * (d + 1)) := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    rw [Finset.sum_Ioc_succ_top hN, Finset.sum_Ioc_succ_top hN, ih, Mf_succ]
    push_cast
    field_simp
    ring

lemma div_lt_K {N K d : ℕ} (hK : 0 < K) (hd : N / K < d) : N / d < K := by
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) hd
  rw [Nat.div_lt_iff_lt_mul hd0]
  have h1 := Nat.lt_div_mul_add (a := N) hK
  have h2 : N / K * K + K ≤ d * K := by nlinarith
  linarith [mul_comm K d]

/-- `∑_{a<d≤N} μ(d)⌊N/d⌋ = ∑_{k ≤ K} (M(N/k) − M(a))` for `a = ⌊N/K⌋`. -/
lemma Z_identity {N K : ℕ} (hK : 0 < K) :
    ∑ d ∈ Ioc (N / K) N, (μ d : ℝ) * ((N / d : ℕ) : ℝ)
      = ∑ k ∈ Ioc 0 K, (Mf (N / k) - Mf (N / K)) := by
  have hcount : ∀ d ∈ Ioc (N / K) N,
      ((N / d : ℕ) : ℝ) = ∑ k ∈ Ioc 0 K, if k ≤ N / d then (1 : ℝ) else 0 := by
    intro d hd
    have hlt := div_lt_K hK (Finset.mem_Ioc.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Ioc 0 K).filter (fun k => k ≤ N / d) = Ioc 0 (N / d) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [this, Nat.card_Ioc, Nat.sub_zero]
  rw [Finset.sum_congr rfl fun d hd => by rw [hcount d hd], ]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (Finset.mem_Ioc.mp hk).1
  have hkK : k ≤ K := (Finset.mem_Ioc.mp hk).2
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hset : (Ioc (N / K) N).filter (fun d => k ≤ N / d) = Ioc (N / K) (N / k) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) h1
      refine ⟨h1, ?_⟩
      rw [Nat.le_div_iff_mul_le hk0]
      rw [Nat.le_div_iff_mul_le hd0] at h3
      linarith [mul_comm k d]
    · rintro ⟨h1, h2⟩
      have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) h1
      refine ⟨⟨h1, h2.trans (Nat.div_le_self _ _)⟩, ?_⟩
      rw [Nat.le_div_iff_mul_le hd0]
      rw [Nat.le_div_iff_mul_le hk0] at h2
      linarith [mul_comm k d]
  rw [hset]
  have hle : N / K ≤ N / k := Nat.div_le_div_left hkK hk0
  rw [Mf, Mf, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (N / K)) hle]
  ring

lemma main_identity {N : ℕ} (K : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * ∑ n ∈ Ioc 0 N, (μ n : ℝ) / n
      = 1 + ∑ d ∈ Ioc 0 (N / K), (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))
        + N * ∑ d ∈ Ioc (N / K) N, (μ d : ℝ) / d
        - ∑ d ∈ Ioc (N / K) N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) := by
  have h1 := Landau.sum_moebius_floor hN
  have haN : N / K ≤ N := Nat.div_le_self _ _
  have e1 : ∑ n ∈ Ioc 0 N, (N : ℝ) * ((μ n : ℝ) / n)
      = ∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N / d : ℕ) : ℝ)
        + ∑ d ∈ Ioc 0 N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [Finset.mul_sum, e1, h1, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (N / K)) haN]
  have e2 : ∑ d ∈ Ioc (N / K) N, (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))
      = N * ∑ d ∈ Ioc (N / K) N, (μ d : ℝ) / d - ∑ d ∈ Ioc (N / K) N, (μ d : ℝ) * ((N / d : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [e2]; ring

lemma S1_bound (N K : ℕ) :
    |∑ d ∈ Ioc 0 (N / K), (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))| ≤ ((N / K : ℕ) : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Ioc 0 (N / K), |(μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))|
      ≤ ∑ d ∈ Ioc 0 (N / K), (1 : ℝ) := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul]
        have hf : ((N / d : ℕ) : ℝ) = (⌊(N : ℝ) / d⌋₊ : ℝ) := by rw [Nat.floor_div_eq_div]
        have h0 : 0 ≤ (N : ℝ) / d := by positivity
        have h1 := Nat.floor_le h0
        have h2 := Nat.lt_floor_add_one ((N : ℝ) / d)
        have hfr : |(N : ℝ) / d - ((N / d : ℕ) : ℝ)| ≤ 1 := by
          rw [hf, abs_le]; constructor <;> linarith
        calc |(μ d : ℝ)| * |(N : ℝ) / d - ((N / d : ℕ) : ℝ)| ≤ 1 * 1 :=
              mul_le_mul (Landau.abs_moebius_le d) hfr (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = ((N / K : ℕ) : ℝ) := by simp

lemma NW_bound {η C : ℝ} (hη : 0 ≤ η) (hC0 : 0 ≤ C) (hC : ∀ n : ℕ, |Mf n| ≤ η * n + C)
    {N K : ℕ} (hK : 0 < K) :
    (N : ℝ) * |∑ d ∈ Ioc (N / K) N, (μ d : ℝ) / d|
      ≤ η * N * (K + 2) + C * (1 + K + K ^ 2) := by
  set a := N / K with ha
  have haN : a ≤ N := Nat.div_le_self _ _
  have hNa : (N : ℝ) ≤ ((a : ℝ) + 1) * K := by
    have := Nat.lt_div_mul_add (a := N) hK
    have : N ≤ (a + 1) * K := by rw [ha]; nlinarith
    exact_mod_cast this
  have hA : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hNA : (N : ℝ) / ((a : ℝ) + 1) ≤ K := by rw [div_le_iff₀ hA]; linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rw [W_identity haN]
  have t1 : |Mf N / ((N : ℝ) + 1)| * N ≤ η * N + C := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < N + 1)]
    have := hC N
    calc |Mf N| / ((N : ℝ) + 1) * N ≤ |Mf N| * 1 := by
          rw [div_mul_eq_mul_div, mul_one]
          exact div_le_of_le_mul₀ (by positivity) (abs_nonneg _) (by nlinarith [abs_nonneg (Mf N)])
      _ ≤ η * N + C := by linarith
  have t2 : |Mf a / ((a : ℝ) + 1)| * N ≤ η * N + C * K := by
    rw [abs_div, abs_of_pos hA]
    have h := hC a
    have haA : (a : ℝ) / ((a : ℝ) + 1) ≤ 1 := by rw [div_le_one hA]; linarith
    calc |Mf a| / ((a : ℝ) + 1) * N ≤ (η * a + C) / ((a : ℝ) + 1) * N := by gcongr
      _ = η * N * ((a : ℝ) / ((a : ℝ) + 1)) + C * ((N : ℝ) / ((a : ℝ) + 1)) := by ring
      _ ≤ η * N * 1 + C * K := by gcongr
      _ = η * N + C * K := by ring
  have t3 : |∑ d ∈ Ioc a N, Mf d / ((d : ℝ) * (d + 1))| * N ≤ η * N * K + C * K ^ 2 := by
    have hterm : ∀ d ∈ Ioc a N, |Mf d / ((d : ℝ) * (d + 1))|
        ≤ η / ((a : ℝ) + 1) + C / ((a : ℝ) + 1) ^ 2 := by
      intro d hd
      have hd1 : (a : ℝ) + 1 ≤ d := by
        have := (Finset.mem_Ioc.mp hd).1; exact_mod_cast this
      have hd0 : (0 : ℝ) < d := by linarith
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < d * (d + 1))]
      calc |Mf d| / ((d : ℝ) * (d + 1)) ≤ (η * d + C) / ((d : ℝ) * (d + 1)) := by
            gcongr; exact hC d
        _ = η / ((d : ℝ) + 1) + C / ((d : ℝ) * (d + 1)) := by field_simp
        _ ≤ η / ((a : ℝ) + 1) + C / ((a : ℝ) + 1) ^ 2 := by
            have e1 : η / ((d : ℝ) + 1) ≤ η / ((a : ℝ) + 1) :=
              div_le_div_of_nonneg_left hη hA (by linarith)
            have e2 : C / ((d : ℝ) * (d + 1)) ≤ C / ((a : ℝ) + 1) ^ 2 :=
              div_le_div_of_nonneg_left hC0 (by positivity)
                (by rw [sq]; exact mul_le_mul hd1 (by linarith) hA.le hd0.le)
            linarith
    have hsum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum
    have hcard : (((N - a : ℕ) : ℝ)) ≤ N := by
      rw [Nat.cast_sub haN]; linarith [Nat.cast_nonneg (α := ℝ) a]
    have hbr : 0 ≤ η / ((a : ℝ) + 1) + C / ((a : ℝ) + 1) ^ 2 := by positivity
    calc |∑ d ∈ Ioc a N, Mf d / ((d : ℝ) * (d + 1))| * N
        ≤ ((N - a : ℕ) : ℝ) * (η / ((a : ℝ) + 1) + C / ((a : ℝ) + 1) ^ 2) * N :=
          mul_le_mul_of_nonneg_right hsum hN0
      _ ≤ (N : ℝ) * (η / ((a : ℝ) + 1) + C / ((a : ℝ) + 1) ^ 2) * N := by gcongr
      _ = η * N * ((N : ℝ) / ((a : ℝ) + 1)) + C * ((N : ℝ) / ((a : ℝ) + 1)) ^ 2 := by
          field_simp
      _ ≤ η * N * K + C * K ^ 2 := by
          gcongr
  have habs := PiCriterion.abs_add3_le (Mf N / ((N : ℝ) + 1)) (-(Mf a / ((a : ℝ) + 1)))
    (∑ d ∈ Ioc a N, Mf d / ((d : ℝ) * (d + 1)))
  rw [abs_neg, ← sub_eq_add_neg] at habs
  calc (N : ℝ) * |Mf N / ((N : ℝ) + 1) - Mf a / ((a : ℝ) + 1)
        + ∑ d ∈ Ioc a N, Mf d / ((d : ℝ) * (d + 1))|
      ≤ (N : ℝ) * (|Mf N / ((N : ℝ) + 1)| + |Mf a / ((a : ℝ) + 1)|
        + |∑ d ∈ Ioc a N, Mf d / ((d : ℝ) * (d + 1))|) := mul_le_mul_of_nonneg_left habs hN0
    _ ≤ η * N * (K + 2) + C * (1 + K + K ^ 2) := by nlinarith

lemma Z_bound {η C : ℝ} (hC : ∀ n : ℕ, |Mf n| ≤ η * n + C) (hη : 0 ≤ η) {N K : ℕ} (hK : 0 < K) :
    |∑ d ∈ Ioc (N / K) N, (μ d : ℝ) * ((N / d : ℕ) : ℝ)| ≤ K * (2 * η * N + 2 * C) := by
  rw [Z_identity hK]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ m : ℕ, m ≤ N → |Mf m| ≤ η * N + C := fun m hm => by
    have := hC m
    have : (m : ℝ) ≤ N := by exact_mod_cast hm
    nlinarith
  calc ∑ k ∈ Ioc 0 K, |Mf (N / k) - Mf (N / K)| ≤ ∑ k ∈ Ioc 0 K, (2 * η * N + 2 * C) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 := hb (N / k) (Nat.div_le_self _ _)
        have h2 := hb (N / K) (Nat.div_le_self _ _)
        have := abs_sub (Mf (N / k)) (Mf (N / K))
        linarith
    _ = K * (2 * η * N + 2 * C) := by rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]

/-- **von Mangoldt (1897)**: `∑_{n ≥ 1} μ(n)/n = 0`, as the limit of the partial sums. -/
theorem tendsto_sum_moebius_div :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro c hc
  obtain ⟨K, hKc⟩ := exists_nat_gt (3 / c)
  have hKr : (0 : ℝ) < K := lt_trans (by positivity) hKc
  have hK0 : 0 < K := by exact_mod_cast hKr
  have hinvK : (1 : ℝ) / K < c / 3 := by
    rw [div_lt_iff₀ hKr]
    rw [div_lt_iff₀ hc] at hKc
    linarith
  set η := c / (3 * (3 * K + 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨C, hC0, hC⟩ := Mf_bound hη0
  set D := 1 + C * (1 + 3 * K + K ^ 2) with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (3 * D / c)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  have hND : 3 * D / c < N := lt_of_lt_of_le hN₀ (by exact_mod_cast (by omega : N₀ ≤ N))
  have hIcc : Finset.Icc 1 N = Ioc 0 N := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [Real.dist_eq, sub_zero, hIcc]
  have hid := main_identity K hN1
  have h1 := S1_bound N K
  have h2 := NW_bound hη0.le hC0 hC (N := N) hK0
  have h3 := Z_bound hC hη0.le (N := N) hK0
  have haK : ((N / K : ℕ) : ℝ) ≤ N / K := Nat.cast_div_le
  -- |N m| ≤ 1 + N/K + η N (3K+2) + C (1 + 3K + K²)
  have hNm : (N : ℝ) * |∑ n ∈ Ioc 0 N, (μ n : ℝ) / n| ≤ D + N / K + η * N * (3 * K + 2) := by
    rw [← abs_of_pos hNr, ← abs_mul, hid, abs_of_pos hNr]
    have hw := abs_mul (N : ℝ) (∑ d ∈ Ioc (N / K) N, (μ d : ℝ) / d)
    rw [abs_of_pos hNr] at hw
    have := abs_sub (1 + ∑ d ∈ Ioc 0 (N / K), (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ))
        + N * ∑ d ∈ Ioc (N / K) N, (μ d : ℝ) / d) (∑ d ∈ Ioc (N / K) N, (μ d : ℝ) * ((N / d : ℕ) : ℝ))
    have h4 := PiCriterion.abs_add3_le 1 (∑ d ∈ Ioc 0 (N / K), (μ d : ℝ) * ((N : ℝ) / d - ((N / d : ℕ) : ℝ)))
      (N * ∑ d ∈ Ioc (N / K) N, (μ d : ℝ) / d)
    rw [abs_one] at h4
    rw [hD]
    nlinarith
  have hηK : η * N * (3 * K + 2) = c / 3 * N := by rw [hη]; field_simp
  have hNK : (N : ℝ) / K < c / 3 * N := by
    calc (N : ℝ) / K = 1 / K * N := by ring
      _ < c / 3 * N := mul_lt_mul_of_pos_right hinvK hNr
  have hDN : D < c / 3 * N := by
    rw [div_lt_iff₀ hc] at hND; linarith
  have : (N : ℝ) * |∑ n ∈ Ioc 0 N, (μ n : ℝ) / n| < N * c := by linarith
  exact lt_of_mul_lt_mul_left this hNr.le

end LeanClassics.MoebiusSum
