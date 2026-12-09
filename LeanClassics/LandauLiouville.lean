/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/LandauLiouville.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
Landau's rate for Liouville's function, and both Landau rates as RH criteria.

* `liouville_landau_of_riemannHypothesis`: RH ⇒ L(n) = ∑_{k ≤ n} λ(k) = O(√n exp(A log n / log log n)) for some A.
* `riemannHypothesis_iff_mertens_landau`, `riemannHypothesis_iff_liouville_landau`: RH holds iff that bound holds
  for some A, for M(n) = ∑_{k ≤ n} μ(k), resp. for L(n).

Proof. λ = q * μ with q the indicator of the nonzero squares (`LiouvilleRH.liouville_eq`), so
L(N) = ∑_{n ≤ N} q(n) M(N/n). With g(y) = log y / log log y, for every m ≤ N we have
|M(m)| ≤ K √m exp(A g(N)) (`mertens_uniform`): from `LandauMertensRH.mertens_landau_of_riemannHypothesis` for large
m, because u ↦ u / log u increases on [e, ∞) (`div_log_le_div_log`), and with the small m absorbed in K. Hence
|L(N)| ≤ K √N exp(A g(N)) ∑_{e ≤ √N} 1/e ≤ K √N exp(A g(N)) (1 + log N) (`sum_q_le`), and
1 + log N ≤ 2 exp(g(N)) once (log log N)² ≤ log N (`LandauMertens.loglog_sq_le`), so A + 1 works for L.
Converse: exp(A g(n)) ≤ n^ε eventually for every ε > 0 (`exp_g_le_rpow`), so either Landau bound gives the
O(n^{1/2+ε}) criteria `MertensRH.riemannHypothesis_iff_mertens_bound`, `LiouvilleRH.riemannHypothesis_iff_liouville_bound`.
-/
import LeanClassics.LandauMertensRH
import LeanClassics.LiouvilleRH

open Filter Asymptotics Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

namespace LeanClassics.LandauLiouville

open LiouvilleRH (q q_support liouville_eq norm_mertens icc_eq)

/-- The exponent of Landau's rate, g(y) = log y / log log y. -/
def g (y : ℝ) : ℝ := Real.log y / Real.log (Real.log y)

/-- u ↦ u / log u increases on [e, ∞). -/
lemma div_log_le_div_log {u v : ℝ} (hu : Real.exp 1 ≤ u) (huv : u ≤ v) :
    u / Real.log u ≤ v / Real.log v := by
  have hu0 : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
  have hv0 : 0 < v := hu0.trans_le huv
  have hlu : 1 ≤ Real.log u := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hu
  have hlv : 1 ≤ Real.log v := hlu.trans (Real.log_le_log hu0 huv)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have h1 : Real.log v = Real.log u + Real.log (v / u) := by
    rw [Real.log_div hv0.ne' hu0.ne']; ring
  have h2 : Real.log (v / u) ≤ v / u - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : u * (v / u) = v := by field_simp
  have h4 : u * Real.log v ≤ u * Real.log u + (v - u) := by
    rw [h1, mul_add]
    have := mul_le_mul_of_nonneg_left h2 hu0.le
    rw [mul_sub, h3, mul_one] at this
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 hlu)]

lemma exp_one_le_three : Real.exp 1 ≤ 3 := by
  have := Real.exp_one_lt_d9; linarith

lemma three_le_log {y : ℝ} (hy : Real.exp 3 ≤ y) : 3 ≤ Real.log y := by
  rw [← Real.log_exp 3]; exact Real.log_le_log (Real.exp_pos 3) hy

lemma g_nonneg {y : ℝ} (hy : Real.exp 3 ≤ y) : 0 ≤ g y := by
  have h3 := three_le_log hy
  have : 0 ≤ Real.log (Real.log y) := Real.log_nonneg (by linarith)
  unfold g; positivity

lemma g_mono {m N : ℝ} (hm : Real.exp 3 ≤ m) (hmN : m ≤ N) : g m ≤ g N := by
  have h3 := three_le_log hm
  have hm0 : 0 < m := lt_of_lt_of_le (Real.exp_pos 3) hm
  exact div_log_le_div_log (exp_one_le_three.trans h3) (Real.log_le_log hm0 hmN)

/-- Under RH, a majorant for M(m), uniform over m ≤ N: |M(m)| ≤ K √m exp(A g(N)). -/
lemma mertens_uniform (hRH : RiemannHypothesis) :
    ∃ A K : ℝ, 0 ≤ A ∧ 0 ≤ K ∧ ∀ N : ℕ, Real.exp 3 ≤ N → ∀ m : ℕ, m ≤ N →
      |∑ k ∈ Ioc 0 m, (μ k : ℝ)| ≤ K * Real.sqrt m * Real.exp (A * g N) := by
  obtain ⟨A, hA⟩ := LandauMertensRH.mertens_landau_of_riemannHypothesis hRH
  obtain ⟨C, hC⟩ := hA.bound
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hC
  set M : ℕ → ℝ := fun m => ∑ k ∈ Ioc 0 m, (μ k : ℝ) with hMdef
  set N₁ : ℕ := max N₀ ⌈Real.exp 3⌉₊
  set B : ℝ := ∑ m ∈ range N₁, |M m|
  have hB : 0 ≤ B := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max A 0, max C 0 + B, le_max_right _ _, by positivity, fun N hN m hmN => ?_⟩
  show |M m| ≤ _
  have hgN := g_nonneg hN
  have hE1 : 1 ≤ Real.exp (max A 0 * g N) :=
    Real.one_le_exp (mul_nonneg (le_max_right _ _) hgN)
  rcases lt_or_ge m N₁ with hlt | hge
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hMdef]
    have hs : 1 ≤ Real.sqrt m := by
      rw [Real.one_le_sqrt]; exact_mod_cast hm
    have hle : |M m| ≤ B :=
      single_le_sum (f := fun m => |M m|) (fun _ _ => abs_nonneg _) (mem_range.2 hlt)
    have hC0 : 0 ≤ max C 0 := le_max_right _ _
    calc |M m| ≤ B := hle
      _ ≤ (max C 0 + B) * 1 * 1 := by linarith
      _ ≤ (max C 0 + B) * Real.sqrt m * Real.exp (max A 0 * g N) := by gcongr
  · have hm0 : N₀ ≤ m := le_trans (le_max_left _ _) hge
    have hm3 : Real.exp 3 ≤ (m : ℝ) :=
      (Nat.ceil_le.1 (le_trans (le_max_right _ _) hge))
    have hb := hN₀ m hm0
    have hnorm : ‖∑ k ∈ Finset.Icc 1 m, (μ k : ℂ)‖ = |M m| := by
      rw [norm_mertens, Real.norm_eq_abs, icc_eq]
    rw [hnorm, norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
      at hb
    have hgm := g_nonneg hm3
    have hexp : Real.exp (A * g m) ≤ Real.exp (max A 0 * g N) := by
      refine Real.exp_le_exp.2 ?_
      calc A * g m ≤ max A 0 * g m := mul_le_mul_of_nonneg_right (le_max_left _ _) hgm
        _ ≤ max A 0 * g N := mul_le_mul_of_nonneg_left (g_mono hm3 (by exact_mod_cast hmN))
            (le_max_right _ _)
    have hX : 0 ≤ Real.sqrt m * Real.exp (A * g m) := by positivity
    calc |M m| ≤ C * (Real.sqrt m * Real.exp (A * g m)) := hb
      _ ≤ max C 0 * (Real.sqrt m * Real.exp (A * g m)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hX
      _ ≤ (max C 0 + B) * (Real.sqrt m * Real.exp (max A 0 * g N)) := by
          gcongr
          · linarith
      _ = _ := by ring

lemma harmonic_eq_sum (N : ℕ) : (harmonic N : ℝ) = ∑ a ∈ Ioc 0 N, 1 / (a : ℝ) := by
  rw [harmonic_eq_sum_Icc, show Icc 1 N = Ioc 0 N by ext; simp; omega]
  push_cast
  simp [one_div]

/-- q lives on the squares, so ∑_{n ≤ N} |q(n)|/√n ≤ ∑_{e ≤ N} 1/e ≤ 1 + log N. -/
lemma sum_q_le (N : ℕ) : ∑ n ∈ Ioc 0 N, |(q n : ℝ)| / Real.sqrt n ≤ 1 + Real.log N := by
  set f : ℕ → ℝ := fun n => |(q n : ℝ)| / Real.sqrt n with hf
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have step1 : ∑ n ∈ Ioc 0 N, f n = ∑ n ∈ (Ioc 0 N).filter (fun n => q n ≠ 0), f n := by
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs with h
    · rfl
    · simp [hf, not_not.mp h]
  have hsub : (Ioc 0 N).filter (fun n => q n ≠ 0) ⊆ (Ioc 0 N).image (fun e : ℕ => e ^ 2) := by
    intro n hn
    rw [mem_filter] at hn
    obtain ⟨e, rfl⟩ := (q_support _).2 hn.2
    obtain ⟨h0, hN⟩ := mem_Ioc.1 hn.1
    rw [mem_image]
    refine ⟨e, mem_Ioc.2 ⟨Nat.pos_of_ne_zero ?_, le_trans (Nat.le_self_pow two_ne_zero e) hN⟩, rfl⟩
    rintro rfl; simp at h0
  have step2 : ∑ n ∈ (Ioc 0 N).filter (fun n => q n ≠ 0), f n ≤
      ∑ n ∈ (Ioc 0 N).image (fun e : ℕ => e ^ 2), f n :=
    sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hf0 i)
  have step3 : ∑ n ∈ (Ioc 0 N).image (fun e : ℕ => e ^ 2), f n = ∑ e ∈ Ioc 0 N, f (e ^ 2) :=
    sum_image fun a _ b _ h => Nat.pow_left_injective two_ne_zero h
  have step4 : ∑ e ∈ Ioc 0 N, f (e ^ 2) ≤ ∑ e ∈ Ioc 0 N, 1 / (e : ℝ) := by
    refine sum_le_sum fun e _ => ?_
    have h1 : |(q (e ^ 2) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]; exact_mod_cast (q_support _).1
    have h2 : Real.sqrt (((e ^ 2 : ℕ) : ℝ)) = e := by
      push_cast; exact Real.sqrt_sq (Nat.cast_nonneg _)
    simp only [hf, h2]
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
  calc ∑ n ∈ Ioc 0 N, |(q n : ℝ)| / Real.sqrt n = ∑ n ∈ Ioc 0 N, f n := rfl
    _ ≤ ∑ e ∈ Ioc 0 N, 1 / (e : ℝ) := by rw [step1]; exact step2.trans (step3 ▸ step4)
    _ ≤ 1 + Real.log N := by rw [← harmonic_eq_sum]; exact harmonic_le_one_add_log N

/-- 1 + log N ≤ 2 exp(g(N)) for N ≥ exp(exp 16). -/
lemma one_add_log_le {N : ℝ} (hN : Real.exp (Real.exp 16) ≤ N) : 1 + Real.log N ≤ 2 * Real.exp (g N) := by
  have hL : Real.exp 16 ≤ Real.log N := by
    rw [← Real.log_exp (Real.exp 16)]; exact Real.log_le_log (Real.exp_pos _) hN
  have h16 : (17 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hLL : 16 ≤ Real.log (Real.log N) := by
    rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos _) hL
  have hsq := LandauMertens.loglog_sq_le hL
  have hle : Real.log (Real.log N) ≤ g N := by
    unfold g
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have hpos : 0 < Real.log N := by linarith
  have h1 : Real.log N ≤ Real.exp (g N) := by
    calc Real.log N = Real.exp (Real.log (Real.log N)) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (g N) := Real.exp_le_exp.2 hle
  have h2 : 1 ≤ Real.exp (g N) := Real.one_le_exp (by linarith)
  linarith

/-- **Landau's rate for Liouville under RH.** If the Riemann hypothesis holds, then
`L(n) = ∑_{k ≤ n} λ(k) = O(√n exp(A log n / log log n))` for some constant `A`. -/
theorem liouville_landau_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop]
      fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) := by
  obtain ⟨A, K, hA, hK, hM⟩ := mertens_uniform hRH
  refine ⟨A + 1, IsBigO.of_bound (2 * K) ?_⟩
  filter_upwards [eventually_ge_atTop ⌈Real.exp (Real.exp 16)⌉₊] with N hN
  have hNr : Real.exp (Real.exp 16) ≤ (N : ℝ) := Nat.ceil_le.1 hN
  have h16 : (3 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
  have hN3 : Real.exp 3 ≤ (N : ℝ) := (Real.exp_le_exp.2 h16).trans hNr
  have hid : ∑ k ∈ Finset.Icc 1 N, (liouville k : ℝ) =
      ∑ n ∈ Ioc 0 N, (q n : ℝ) * ∑ m ∈ Ioc 0 (N / n), (μ m : ℝ) := by
    rw [icc_eq, liouville_eq]
    have := congrArg (fun z : ℤ => (z : ℝ)) (sum_Ioc_mul_eq_sum_sum q μ N)
    push_cast at this
    exact this
  set E := Real.exp (A * g N)
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  rw [hid, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  calc |∑ n ∈ Ioc 0 N, (q n : ℝ) * ∑ m ∈ Ioc 0 (N / n), (μ m : ℝ)|
      ≤ ∑ n ∈ Ioc 0 N, |(q n : ℝ)| * (K * Real.sqrt ((N / n : ℕ) : ℝ) * E) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM N hN3 _ (Nat.div_le_self _ _)) (abs_nonneg _)
    _ ≤ ∑ n ∈ Ioc 0 N, K * E * Real.sqrt N * (|(q n : ℝ)| / Real.sqrt n) := by
        refine sum_le_sum fun n hn => ?_
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.1 hn).1
        have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
        have h1 : Real.sqrt ((N / n : ℕ) : ℝ) ≤ Real.sqrt N / Real.sqrt n := by
          rw [← Real.sqrt_div' _ hn0.le]
          exact Real.sqrt_le_sqrt Nat.cast_div_le
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg (abs_nonneg (q n : ℝ)) hK) hE)
        calc |(q n : ℝ)| * (K * Real.sqrt ((N / n : ℕ) : ℝ) * E)
            = |(q n : ℝ)| * K * E * Real.sqrt ((N / n : ℕ) : ℝ) := by ring
          _ ≤ |(q n : ℝ)| * K * E * (Real.sqrt N / Real.sqrt n) := h2
          _ = K * E * Real.sqrt N * (|(q n : ℝ)| / Real.sqrt n) := by ring
    _ = K * E * Real.sqrt N * ∑ n ∈ Ioc 0 N, |(q n : ℝ)| / Real.sqrt n := by rw [mul_sum]
    _ ≤ K * E * Real.sqrt N * (2 * Real.exp (g N)) :=
        mul_le_mul_of_nonneg_left ((sum_q_le N).trans (one_add_log_le hNr)) (by positivity)
    _ = 2 * K * (Real.sqrt N * Real.exp ((A + 1) * (Real.log N / Real.log (Real.log N)))) := by
        have : Real.exp ((A + 1) * (Real.log N / Real.log (Real.log N))) = E * Real.exp (g N) := by
          rw [← Real.exp_add]; unfold g; ring_nf
        rw [this]; ring

/-- exp(A g(n)) ≤ n^ε eventually, for every A and every ε > 0. -/
lemma exp_g_le_rpow (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.exp (A * (Real.log n / Real.log (Real.log n))) ≤ (n : ℝ) ^ ε := by
  have hll : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hll.eventually_ge_atTop (|A| / ε + 1), eventually_ge_atTop ⌈Real.exp 3⌉₊] with n hn hn3
  have hn3r : Real.exp 3 ≤ (n : ℝ) := Nat.ceil_le.1 hn3
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 3) hn3r
  have hlog := three_le_log hn3r
  have hA : 0 ≤ |A| / ε := by positivity
  have hll0 : 0 < Real.log (Real.log n) := by linarith
  rw [Real.rpow_def_of_pos hn0]
  refine Real.exp_le_exp.2 ?_
  have hq : |A| / Real.log (Real.log n) ≤ ε := by
    rw [div_le_iff₀ hll0]
    have := (div_le_iff₀ hε).1 (le_refl (|A| / ε))
    nlinarith
  calc A * (Real.log n / Real.log (Real.log n))
      ≤ |A| * (Real.log n / Real.log (Real.log n)) :=
        mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
    _ = |A| / Real.log (Real.log n) * Real.log n := by ring
    _ ≤ ε * Real.log n := mul_le_mul_of_nonneg_right hq (by linarith)
    _ = Real.log n * ε := by ring

lemma landau_isBigO_rpow (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n)))) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 2 + ε) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [exp_g_le_rpow A hε] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    Real.rpow_add' (Nat.cast_nonneg _) (by positivity), Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- **RH ⇔ Landau's rate for M.** RH holds iff `M(n) = O(√n exp(A log n / log log n))` for some `A`. -/
theorem riemannHypothesis_iff_mertens_landau :
    RiemannHypothesis ↔ ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) := by
  refine ⟨LandauMertensRH.mertens_landau_of_riemannHypothesis, fun ⟨A, h⟩ => ?_⟩
  exact MertensRH.riemannHypothesis_iff_mertens_bound.2 fun ε hε => h.trans (landau_isBigO_rpow A hε)

/-- **RH ⇔ Landau's rate for L.** RH holds iff `L(n) = O(√n exp(A log n / log log n))` for some `A`. -/
theorem riemannHypothesis_iff_liouville_landau :
    RiemannHypothesis ↔ ∃ A : ℝ, (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (liouville k : ℝ)) =O[atTop]
      fun n : ℕ => Real.sqrt n * Real.exp (A * (Real.log n / Real.log (Real.log n))) := by
  refine ⟨liouville_landau_of_riemannHypothesis, fun ⟨A, h⟩ => ?_⟩
  exact LiouvilleRH.riemannHypothesis_iff_liouville_bound.2 fun ε hε => h.trans (landau_isBigO_rpow A hε)

end LeanClassics.LandauLiouville
