/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/UnifyMertens.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
/-
# Mertens' three theorems on every line

For every real b, `ZeroFreeRight b` (Θ ≤ b) is equivalent to each of
* `zeroFreeRight_iff_sum_log_prime_div`: ∑_{p ≤ N} log p/p = log N + E + O(N^{b−1+ε}) for every ε > 0;
* `zeroFreeRight_iff_sum_inv_prime`: ∑_{p ≤ x} 1/p = log log x + B + O(x^{b−1+ε});
* `zeroFreeRight_iff_log_prod`: log ∏_{p ≤ x} (1 − 1/p)⁻¹ = log log x + γ + O(x^{b−1+ε});
* `zeroFreeRight_iff_prod`: ∏_{p ≤ x} (1 − 1/p)⁻¹ = e^γ log x (1 + O(x^{b−1+ε})),
with the constants E, B of `MertensFirstRH`, `MertensSecondRH`. At b = 1/2 these are the library's RH criteria
(re-derived and checked `rfl` in `UnifyMaster`).

Proof. `MertensFirstRH`, `MertensSecondRH`, `MertensThirdRH` with the exponent left free, fed by the θ and ψ
bounds on the line b (`UnifyPsi`). Two things the RH proofs took from RH are replaced:
* the value −2γ of ∑ (Λ(n) − 1)/n (`limit_eq_of_bound`): any bound ψ(n) − n = O(n^θ), θ < 1, gives
  ∑_{n ≤ N} (Λ(n) − 1)/n − L = O(N^{θ−1}), and `VonMangoldtDivN`'s Dirichlet-series limit at σ → 1⁺ is
  generalized from the exponent −1/4 to any −e < 0 (`tendsto_D_e`);
* for b ≥ 1 the error is O(1) unconditionally (Mertens; `MertensSecond`), and the product form follows from the
  log form for every exponent because log Q(x) − log log x − γ → 0 unconditionally (`log_prod_tendsto`).
b < 0 by `UnifySeries.zeroFreeRight_of_mono`.
-/
import LeanClassics.UnifyPsi
import LeanClassics.UnifyLiouvilleDiv
import LeanClassics.MertensFirstRH
import LeanClassics.MertensThirdRH

open Complex Real Set Filter Topology Asymptotics
open scoped Interval
open LeanClassics.RHLindelof LeanClassics.SBMGen LeanClassics.Abscissa

noncomputable section

namespace LeanClassics.UnifyMertens

open LeanClassics.UnifyPsi

variable {b : ℝ}

/-! ### 7. Mertens' first theorem on every line -/

section mertens1
open LiouvilleSeries (S A)
open MoebiusDivN (abs_rpow_succ_sub_le)
open VonMangoldtDivN (a D)

lemma D_sub_le_e {L K e : ℝ} (he : 0 < e) (hK0 : 0 ≤ K)
    (hR : ∀ n : ℕ, 1 ≤ n → |S a 1 n - L| ≤ K * (n : ℝ) ^ (-e)) {δ : ℝ} (hδ : 0 < δ) :
    |D δ - L| ≤ δ * K * ∑' n : ℕ, (n : ℝ) ^ (-(1 + e)) := by
  set R : ℕ → ℝ := fun n => S a 1 n - L with hRdef
  set b : ℕ → ℝ := fun n => (n : ℝ) ^ (-δ) with hb
  set P : ℕ → ℝ := fun N => ∑ n ∈ Finset.range (N + 1), a n / (n : ℝ) ^ (1 + δ) with hP
  have hid : ∀ N, 1 ≤ N →
      P N - L = R N * b N + ∑ n ∈ Finset.Ico 1 N, R n * (b n - b (n + 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp [hP, hRdef, hb, S, a, Finset.sum_range_succ]
    | succ N hN ih =>
      have hN0 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      have hP1 : P (N + 1) = P N + a (N + 1) / ((N + 1 : ℕ) : ℝ) ^ (1 + δ) := by
        simp only [hP]; rw [Finset.sum_range_succ _ (N + 1)]
      have hS1 : S a 1 (N + 1) = S a 1 N + a (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) := by
        simp only [S]; rw [Finset.sum_range_succ _ (N + 1)]
      have hterm : a (N + 1) / ((N + 1 : ℕ) : ℝ) ^ (1 + δ) =
          a (N + 1) * ((N + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) * b (N + 1) := by
        simp only [hb]
        rw [mul_assoc, ← Real.rpow_add hN0, div_eq_mul_inv, ← Real.rpow_neg hN0.le]
        congr 2; ring
      rw [Finset.sum_Ico_succ_top hN, hP1]
      simp only [hRdef] at ih ⊢
      rw [hS1, hterm]
      linear_combination ih
  have hZs : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + e))) :=
    Real.summable_nat_rpow.2 (by linarith)
  set Z := ∑' n : ℕ, (n : ℝ) ^ (-(1 + e)) with hZ
  have hsumb : ∀ N, |∑ n ∈ Finset.Ico 1 N, R n * (b n - b (n + 1))| ≤ δ * K * Z := by
    intro N
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.Ico 1 N, |R n * (b n - b (n + 1))|
        ≤ ∑ n ∈ Finset.Ico 1 N, δ * K * (n : ℝ) ^ (-(1 + e)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Ico.1 hn).1
          have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have hn0 : (0 : ℝ) < n := by linarith
          have hd := abs_rpow_succ_sub_le hn1' (show -δ ≤ 1 by linarith)
          rw [abs_neg, abs_of_pos hδ] at hd
          have hc : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          have hd' : |b n - b (n + 1)| ≤ δ * (n : ℝ) ^ (-δ - 1) := by
            simp only [hb]; rw [abs_sub_comm, hc]; exact hd
          rw [abs_mul]
          calc |R n| * |b n - b (n + 1)|
              ≤ K * (n : ℝ) ^ (-e) * (δ * (n : ℝ) ^ (-δ - 1)) :=
                mul_le_mul (hR n hn1) hd' (abs_nonneg _) (by positivity)
            _ = δ * K * (n : ℝ) ^ (-e + (-δ - 1)) := by
                rw [Real.rpow_add hn0]; ring
            _ ≤ δ * K * (n : ℝ) ^ (-(1 + e)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)) (by positivity)
      _ = δ * K * ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-(1 + e)) := by rw [Finset.mul_sum]
      _ ≤ δ * K * Z :=
          mul_le_mul_of_nonneg_left (hZs.sum_le_tsum _ (fun n _ => by positivity))
            (by positivity)
  have hPt : Tendsto P atTop (𝓝 (D δ)) := by
    have := (VonMangoldtDivN.hasSum_D hδ).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact this
  have hbd : ∀ N, 1 ≤ N → |P N - L| ≤ K * (N : ℝ) ^ (-e) + δ * K * Z := by
    intro N hN
    rw [hid N hN]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hsumb N))
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ b N)]
    have hb1 : b N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    calc |R N| * b N ≤ (K * (N : ℝ) ^ (-e)) * 1 :=
          mul_le_mul (hR N hN) hb1 (by positivity) (by positivity)
      _ = _ := mul_one _
  have h0 : Tendsto (fun N : ℕ => K * (N : ℝ) ^ (-e)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop he).comp
      tendsto_natCast_atTop_atTop).const_mul K
  have hlimR := h0.add_const (δ * K * Z)
  have := le_of_tendsto_of_tendsto ((hPt.sub_const L).abs) hlimR (eventually_atTop.2 ⟨1, hbd⟩)
  linarith

lemma tendsto_D_e {L K e : ℝ} (he : 0 < e) (hK0 : 0 ≤ K)
    (hR : ∀ n : ℕ, 1 ≤ n → |S a 1 n - L| ≤ K * (n : ℝ) ^ (-e)) :
    Tendsto D (𝓝[>] 0) (𝓝 L) := by
  set Z := ∑' n : ℕ, (n : ℝ) ^ (-(1 + e))
  have h0 : Tendsto (fun δ : ℝ => δ * K * Z) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => δ * K * Z) (𝓝 0) (𝓝 (0 * K * Z)) :=
      ((continuous_id.mul continuous_const).mul continuous_const).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [Real.norm_eq_abs]; exact D_sub_le_e he hK0 hR hδ


/-- If `ψ(n) − n = O(n^θ)` with `θ < 1`, the limit of `∑_{n ≤ N} (Λ(n) − 1)/n` is `−2γ` (`VonMangoldtDivN.limit_eq`
without RH). -/
lemma limit_eq_of_bound {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hC : ∀ᶠ n : ℕ in atTop, |A a n| ≤ C * (n : ℝ) ^ θ) {L : ℝ} (hL : Tendsto (S a 1) atTop (𝓝 L)) :
    L = -2 * Real.eulerMascheroniConstant := by
  have hc0 : MertensFirstRH.shift a L 0 = 0 := by simp [MertensFirstRH.shift, VonMangoldtDivN.a_zero]
  have hC' : ∀ᶠ n : ℕ in atTop, |A (MertensFirstRH.shift a L) n| ≤ (C + |L|) * (n : ℝ) ^ θ := by
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 : 1 ≤ (n : ℝ) ^ θ := Real.one_le_rpow hn1' hθ0
    rw [MertensFirstRH.A_shift a L hn1]
    have i1 := abs_sub (A a n) L
    have i2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg L)
    nlinarith
  have hS : Tendsto (S (MertensFirstRH.shift a L) 1) atTop (𝓝 0) := by
    have : Tendsto (fun N => S a 1 N - L) atTop (𝓝 0) := by simpa using hL.sub_const L
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [MertensFirstRH.S_shift a L hN]
  have hR := UnifyLiouvilleDiv.S_one_isBigO_of_bound (MertensFirstRH.shift a L) hθ0 hθ1 hC' hS
  have hR' : (fun N : ℕ => S a 1 N - L) =O[atTop] fun N : ℕ => (N : ℝ) ^ (-(1 - θ)) := by
    rw [show -(1 - θ) = θ - 1 by ring]
    refine hR.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [MertensFirstRH.S_shift a L hN]
  obtain ⟨K, hK0, hK⟩ := VonMangoldtDivN.global_bound hR'
  have h1 := tendsto_D_e (by linarith) hK0 hK
  have h2 : Tendsto D (𝓝[>] 0) (𝓝 (-2 * Real.eulerMascheroniConstant)) := by
    refine VonMangoldtDivN.tendsto_D_zeta.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (VonMangoldtDivN.D_eq hδ).symm
  exact tendsto_nhds_unique h1 h2

/-- `∑_{n ≤ N} f(n)/n − L = O(N^{θ−1})` from `A f(n) = O(n^θ)` (`0 ≤ θ < 1`) and `∑ f(n)/n → L`. -/
lemma R_isBigO_b (f : ℕ → ℝ) {θ C : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hC : ∀ᶠ n : ℕ in atTop, |A f n| ≤ C * (n : ℝ) ^ θ) {L : ℝ} (hL : Tendsto (S f 1) atTop (𝓝 L)) :
    (fun N : ℕ => S f 1 N - L) =O[atTop] fun N : ℕ => (N : ℝ) ^ (θ - 1) := by
  have hC' : ∀ᶠ n : ℕ in atTop, |A (MertensFirstRH.shift f L) n| ≤ (C + |L|) * (n : ℝ) ^ θ := by
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have h1 : 1 ≤ (n : ℝ) ^ θ := Real.one_le_rpow hn1' hθ0
    rw [MertensFirstRH.A_shift f L hn1]
    have i1 := abs_sub (A f n) L
    have i2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg L)
    nlinarith
  have hS : Tendsto (S (MertensFirstRH.shift f L) 1) atTop (𝓝 0) := by
    have : Tendsto (fun N => S f 1 N - L) atTop (𝓝 0) := by simpa using hL.sub_const L
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [MertensFirstRH.S_shift f L hN]
  refine (UnifyLiouvilleDiv.S_one_isBigO_of_bound (MertensFirstRH.shift f L) hθ0 hθ1 hC' hS).congr' ?_
    EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [MertensFirstRH.S_shift f L hN]

lemma harmonic_isBigO_b (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    (fun N : ℕ => (harmonic N : ℝ) - Real.log N - Real.eulerMascheroniConstant) =O[atTop]
      fun N : ℕ => (N : ℝ) ^ (b - 1 + ε) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), one_mul]
  exact (VonMangoldtDivN.harmonic_sub_log_le hN).trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))

/-- A bound `f(x) − x = O(x^{b+ε})` on the reals restricted to `n ≤ C n^θ` on the integers, `θ = b + ε`. -/
lemma nat_bound_of_real {f : ℝ → ℝ} {θ : ℝ} (h : (fun x : ℝ => f x - x) =O[atTop] fun x : ℝ => x ^ θ) :
    ∃ C, ∀ᶠ n : ℕ in atTop, |f n - n| ≤ C * (n : ℝ) ^ θ := by
  obtain ⟨C, hC⟩ := (h.comp_tendsto tendsto_natCast_atTop_atTop).bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  simp only [Function.comp, Real.norm_eq_abs] at hn
  rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ θ)] at hn

/-- **Mertens' first theorem on every line:** for every real `b`, `ζ has no zero with Re s > b` iff
`∑_{p ≤ N} log p/p = log N + E + O(N^{b−1+ε})` for every `ε > 0`, `E = −γ − ∑_{n ≥ 1} (Λ(n) − w(n))/n`. -/
theorem zeroFreeRight_iff_sum_log_prime_div (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N - MertensFirstRH.E)
        =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε) := by
  constructor
  · intro hH ε hε
    have hb := half_le_of_zeroFreeRight hH
    rcases lt_or_ge b 1 with hb1 | hb1
    · -- b < 1: Abel summation at θ = b + e/2 < 1
      set e : ℝ := min ε (1 - b) with he
      have he0 : 0 < e := lt_min hε (by linarith)
      have he1 : e ≤ 1 - b := min_le_right _ _
      set θ : ℝ := b + e / 2 with hθ
      have hθ0 : 0 ≤ θ := by linarith
      have hθ1 : θ < 1 := by linarith
      obtain ⟨Cb, hCb⟩ := nat_bound_of_real ((zeroFreeRight_iff_theta_bound b).mp hH (e / 2) (by linarith))
      obtain ⟨Ca, hCa⟩ := nat_bound_of_real ((zeroFreeRight_iff_psi_bound b).mp hH (e / 2) (by linarith))
      have hAb : ∀ᶠ n : ℕ in atTop, |A MertensFirstRH.b n| ≤ Cb * (n : ℝ) ^ θ := by
        filter_upwards [hCb] with n hn; rwa [MertensFirstRH.A_b]
      have hAa : ∀ᶠ n : ℕ in atTop, |A a n| ≤ Ca * (n : ℝ) ^ θ := by
        filter_upwards [hCa] with n hn; rwa [VonMangoldtDivN.A_a]
      obtain ⟨Lψ, hLψ⟩ := LiouvilleSeries.converges_of_bound a (σ := 1) hθ1 (by norm_num) hAa
      have hLψγ := limit_eq_of_bound hθ0 hθ1 hAa hLψ
      obtain ⟨L, hL⟩ := LiouvilleSeries.converges_of_bound MertensFirstRH.b (σ := 1) hθ1 (by norm_num) hAb
      have hd : HasSum MertensFirstRH.d (Lψ - L) := by
        rw [hasSum_iff_tendsto_nat_of_nonneg MertensFirstRH.d_nonneg, ← Filter.tendsto_add_atTop_iff_nat 1]
        exact (hLψ.sub hL).congr fun N => (MertensFirstRH.sum_d N).symm
      have hLE : L + Real.eulerMascheroniConstant = MertensFirstRH.E := by
        rw [MertensFirstRH.E, hd.tsum_eq, hLψγ]; ring
      have hR := R_isBigO_b MertensFirstRH.b hθ0 hθ1 hAb hL
      have hR' : (fun N : ℕ => S MertensFirstRH.b 1 N - L) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε) := by
        refine hR.trans (IsBigO.of_bound 1 ?_)
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [min_le_left ε (1 - b)])
      refine (hR'.add (harmonic_isBigO_b (by linarith) hε)).congr' (Eventually.of_forall fun N => ?_)
        EventuallyEq.rfl
      dsimp only
      rw [MertensFirstRH.sum_eq, ← hLE]
      ring
    · -- b ≥ 1: Mertens' first theorem, O(1)
      obtain ⟨K, hK0, hK⟩ := MertensSecond.S_sub_log_bound
      refine IsBigO.of_bound (K + |MertensFirstRH.E| + 1) ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
      have h := hK N hN2
      rw [MertensSecondRH.S_eq_nat, Nat.floor_natCast] at h
      have hp : 1 ≤ (N : ℝ) ^ (b - 1 + ε) := Real.one_le_rpow (by linarith) (by linarith)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have := abs_sub (∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N) MertensFirstRH.E
      nlinarith [abs_nonneg MertensFirstRH.E]
  · refine UnifySeries.zeroFreeRight_of_mono (X := fun b => ∀ ε : ℝ, 0 < ε →
      (fun N : ℕ => ∑ p ∈ Finset.Icc 1 N with p.Prime, Real.log p / p - Real.log N - MertensFirstRH.E)
        =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε)) ?_ ?_
    · intro b b' hbb' h ε hε
      refine (h ε hε).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    · intro b hb0 _ h
      set K := MertensFirstRH.E - Real.eulerMascheroniConstant with hK
      set c : ℕ → ℝ := MertensFirstRH.shift MertensFirstRH.b K with hc
      have hc0 : c 0 = 0 := by simp [hc, MertensFirstRH.shift, MertensFirstRH.b_zero]
      have hcS : ∀ N, 1 ≤ N → ∑ n ∈ Finset.Icc 1 N, c n / n = S MertensFirstRH.b 1 N - K := by
        intro N hN
        rw [← MertensFirstRH.S_shift MertensFirstRH.b K hN, ← LiouvilleSeries.S_eq_icc c hc0]
        simp [Real.rpow_one]
      have hcO : ∀ ε : ℝ, 0 < ε → (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c n / n) =O[atTop]
          fun N : ℕ => (N : ℝ) ^ (b - 1 + ε) := by
        intro ε hε
        refine ((h ε hε).sub (harmonic_isBigO_b hb0 hε)).congr' ?_ EventuallyEq.rfl
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [hcS N hN, MertensFirstRH.sum_eq, hK]; ring
      have hconv : ∀ σ : ℝ, b < σ → ∃ L : ℝ,
          Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, c n / (n : ℝ) ^ σ) atTop (𝓝 L) := by
        intro σ hσ
        have hcO' : ∀ ε : ℝ, 0 < ε → S c 1 =O[atTop] fun N : ℕ => (N : ℝ) ^ (b - 1 + ε) := by
          intro ε hε
          refine (hcO ε hε).congr' (Eventually.of_forall fun N => ?_) EventuallyEq.rfl
          rw [← LiouvilleSeries.S_eq_icc c hc0]; simp [Real.rpow_one]
        obtain ⟨L, hL⟩ := UnifyLiouvilleDiv.converges_of_S_one_isBigO c hc0 hb0 hcO' hσ
        exact ⟨L, hL.congr fun N => (LiouvilleSeries.S_eq_icc c hc0 σ N).symm⟩
      have hAc := (UnifySeries.bound_iff_series_converges_b c hc0 hb0).2 hconv
      refine (zeroFreeRight_iff_theta_bound b).2 fun ε hε => MertensFirstRH.theta_real (by linarith) ?_
      have hconst : (fun _ : ℕ => K) =O[atTop] fun N : ℕ => (N : ℝ) ^ (b + ε) := by
        refine IsBigO.of_bound |K| ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
        have i1 := Real.one_le_rpow hN1 (show 0 ≤ b + ε by linarith)
        have i2 := mul_le_mul_of_nonneg_left i1 (abs_nonneg K)
        have i3 := le_abs_self K
        linarith
      refine ((hAc ε hε).add hconst).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [LiouvilleSeries.A_eq_icc c hc0, hc, MertensFirstRH.A_shift MertensFirstRH.b K hN,
        MertensFirstRH.A_b]; ring

end mertens1

/-! ### 8. Mertens' second theorem on every line -/

section mertens2
open MeasureTheory Set
open MertensSecond (S h c integrableOn_tail integral_tail integrableOn_h S_sub_log_bound)
open MertensSecondRH (P B F q P_eq theta_eq hasDerivAt_F)

/-- Given no zeros right of `b`: `|S(t) − log t − E| ≤ K t^{b−1+ε}` on `[2, ∞)`. -/
lemma R_bound_b (hH : ZeroFreeRight b) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ (1 - b) / 2) :
    ∃ K, 0 ≤ K ∧ ∀ t, 2 ≤ t →
      |S t - Real.log t - MertensFirstRH.E| ≤ K * t ^ (b - 1 + ε) := by
  have hb := half_le_of_zeroFreeRight hH
  set θ : ℝ := b - 1 + ε with hθ
  have hθ0 : θ < 0 := by rw [hθ]; linarith
  have hθ1 : -1 ≤ θ := by rw [hθ]; linarith
  obtain ⟨K₀, hK₀0, hK₀⟩ := S_sub_log_bound
  refine MertensSecondRH.global_bound (M := K₀ + |MertensFirstRH.E|) (fun t ht => ?_) ?_
  · have := hK₀ t ht
    have := abs_sub (S t - Real.log t) MertensFirstRH.E
    linarith
  have hN := ((zeroFreeRight_iff_sum_log_prime_div b).mp hH ε hε).comp_tendsto
    (tendsto_nat_floor_atTop (α := ℝ))
  have hfl : ∀ t : ℝ, 2 ≤ t → (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) ∧ t / 2 ≤ (⌊t⌋₊ : ℝ) ∧ (⌊t⌋₊ : ℝ) ≤ t := by
    intro t ht
    have h1 : (1 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
      have : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith)
      exact_mod_cast this
    have h2 := Nat.lt_floor_add_one t
    exact ⟨h1, by linarith, Nat.floor_le (by linarith)⟩
  have h2 : (fun t : ℝ => ((⌊t⌋₊ : ℕ) : ℝ) ^ θ) =O[atTop] fun t : ℝ => t ^ θ := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    obtain ⟨hf1, hf2, -⟩ := hfl t ht
    have hfl0 : 0 < t / 2 := by linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    calc ((⌊t⌋₊ : ℕ) : ℝ) ^ θ ≤ (t / 2) ^ θ := Real.rpow_le_rpow_of_nonpos hfl0 hf2 hθ0.le
      _ = t ^ θ * (1 / 2) ^ θ := by
          rw [div_eq_mul_one_div, Real.mul_rpow (by linarith) (by norm_num)]
      _ ≤ t ^ θ * 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (1 / 2 : ℝ) ^ θ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hθ1
            _ = 2 := by norm_num [Real.rpow_neg_one]
      _ = 2 * t ^ θ := by ring
  have h3 : (fun t : ℝ => Real.log ((⌊t⌋₊ : ℕ) : ℝ) - Real.log t) =O[atTop]
      fun t : ℝ => t ^ θ := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    obtain ⟨hf1, hf2, hf3⟩ := hfl t ht
    have ht0 : 0 < t := by linarith
    have hf0 : (0 : ℝ) < ⌊t⌋₊ := by linarith
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hlo : Real.log ((⌊t⌋₊ : ℕ) : ℝ) ≤ Real.log t := Real.log_le_log hf0 hf3
    have hup : Real.log t - Real.log ((⌊t⌋₊ : ℕ) : ℝ) ≤ 2 * t ^ (-1 : ℝ) := by
      rw [← Real.log_div ht0.ne' hf0.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos ht0 hf0)
      have hq : t / (⌊t⌋₊ : ℝ) - 1 ≤ 2 * t ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, div_sub_one hf0.ne', div_le_iff₀ hf0]
        have := Nat.lt_floor_add_one t
        have hinv : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne'
        nlinarith [inv_pos.mpr ht0]
      linarith
    have hpow : t ^ (-1 : ℝ) ≤ t ^ θ := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  refine ((hN.trans h2).add h3).congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
  simp only [Function.comp, MertensSecondRH.S_eq_nat]
  ring

/-- Given no zeros right of `b < 1`: `∑_{p ≤ x} 1/p = log log x + B + O(x^{b−1+ε})`. -/
theorem sum_inv_prime_of_zeroFreeRight_lt_one (hH : ZeroFreeRight b) (hb1 : b < 1) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => P x - Real.log (Real.log x) - B) =O[atTop]
      fun x : ℝ => x ^ (b - 1 + ε) := by
  set e := min ε ((1 - b) / 2) with he
  have he0 : 0 < e := lt_min hε (by linarith)
  have he1 : e ≤ (1 - b) / 2 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  set θ : ℝ := b - 1 + e with hθ
  have hθ0 : θ < 0 := by rw [hθ]; linarith
  obtain ⟨K, hK0, hK⟩ := R_bound_b hH he0 he1
  obtain ⟨K₀, hK₀0, hK₀⟩ := S_sub_log_bound
  set E := MertensFirstRH.E with hE
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C := K / Real.log 2 + K / Real.log 2 ^ 2 / (-θ) with hC
  have hC0 : 0 ≤ C := by
    have : 0 < -θ := by linarith
    positivity
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlx0 : 0 < Real.log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), MertensSecondRH.error_eq hx]
  set g : ℝ → ℝ := fun t => h t - E * (t⁻¹ / Real.log t ^ 2) with hg
  have hsplit : ∫ t in Ioi x, h t = (∫ t in Ioi x, g t) + E * (Real.log x)⁻¹ := by
    rw [hg, integral_sub (integrableOn_h hK₀ hx) ((integrableOn_tail hx1).const_mul E),
      integral_const_mul, integral_tail hx1]
    ring
  have hgb : |∫ t in Ioi x, g t| ≤ K / Real.log 2 ^ 2 / (-θ) * x ^ θ := by
    have hdom : IntegrableOn (fun t : ℝ => K / Real.log 2 ^ 2 * t ^ (θ - 1)) (Ioi x) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hx0).const_mul _
    have hb : ‖∫ t in Ioi x, g t‖ ≤ ∫ t in Ioi x, K / Real.log 2 ^ 2 * t ^ (θ - 1) := by
      refine norm_integral_le_of_norm_le hdom ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht2 : 2 ≤ t := by linarith [show x < t from ht]
      have ht0 : 0 < t := by linarith
      have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      have hlt0 : 0 < Real.log t := by linarith
      have hgt : g t = t⁻¹ * (S t - Real.log t - E) / Real.log t ^ 2 := by
        simp only [hg, h]; field_simp
      rw [hgt, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr ht0),
        abs_of_pos (by positivity : 0 < Real.log t ^ 2)]
      have hpow : t⁻¹ * t ^ θ = t ^ (θ - 1) := by
        rw [Real.rpow_sub ht0, Real.rpow_one]; field_simp
      have hsq : Real.log 2 ^ 2 ≤ Real.log t ^ 2 := by nlinarith
      calc t⁻¹ * |S t - Real.log t - E| / Real.log t ^ 2
          ≤ t⁻¹ * (K * t ^ θ) / Real.log 2 ^ 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hK t ht2) (by positivity))
              (by positivity) hsq
        _ = K / Real.log 2 ^ 2 * t ^ (θ - 1) := by rw [← hpow]; ring
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hx0, Real.norm_eq_abs] at hb
    have e1 : θ - 1 + 1 = θ := by ring
    rw [e1] at hb
    calc |∫ t in Ioi x, g t| ≤ K / Real.log 2 ^ 2 * (-x ^ θ / θ) := hb
      _ = K / Real.log 2 ^ 2 / (-θ) * x ^ θ := by
          have : θ ≠ 0 := hθ0.ne
          field_simp
  have hR := hK x hx
  rw [hsplit]
  have key : (Real.log x)⁻¹ * (S x - Real.log x) - ((∫ t in Ioi x, g t) + E * (Real.log x)⁻¹) =
      (Real.log x)⁻¹ * (S x - Real.log x - E) - ∫ t in Ioi x, g t := by ring
  rw [key]
  have h1 : |(Real.log x)⁻¹ * (S x - Real.log x - E)| ≤ K / Real.log 2 * x ^ θ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlx0)]
    calc (Real.log x)⁻¹ * |S x - Real.log x - E| ≤ (Real.log 2)⁻¹ * (K * x ^ θ) :=
          mul_le_mul (inv_anti₀ hl2 hlx) hR (abs_nonneg _) (by positivity)
      _ = K / Real.log 2 * x ^ θ := by ring
  have h2 := abs_sub ((Real.log x)⁻¹ * (S x - Real.log x - E)) (∫ t in Ioi x, g t)
  have h3 : x ^ θ ≤ x ^ (b - 1 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [hθ]; linarith)
  have h4 : C * x ^ θ ≤ C * x ^ (b - 1 + ε) := mul_le_mul_of_nonneg_left h3 hC0
  have h5 : C * x ^ θ = K / Real.log 2 * x ^ θ + K / Real.log 2 ^ 2 / (-θ) * x ^ θ := by
    rw [hC]; ring
  linarith

/-- `∑_{p ≤ x} 1/p = log log x + B + O(x^{b−1+ε})` for every `ε > 0` (`b ≥ 0`) gives no zeros right of `b`. -/
lemma zeroFreeRight_of_sum_inv_prime_aux (hb0 : 0 ≤ b)
    (hyp : ∀ ε : ℝ, 0 < ε → (fun x : ℝ => P x - Real.log (Real.log x) - B) =O[atTop]
      fun x : ℝ => x ^ (b - 1 + ε)) : ZeroFreeRight b := by
  obtain ⟨B', K₁, hK₁0, hK₁⟩ := MertensSecond.sum_inv_prime_explicit
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the θ bound for 0 < ε ≤ 1/2
  have key : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ C, ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x ^ (b + ε) := by
    intro ε hε hε'
    set e := ε / 2 with he
    have he0 : 0 < e := by rw [he]; linarith
    set α : ℝ := b - 1 + e with hα
    have hα1 : -1 < α := by rw [hα]; linarith
    obtain ⟨K, hK0, hK⟩ := MertensSecondRH.global_bound (f := fun x => P x - Real.log (Real.log x) - B)
      (M := K₁ / Real.log 2 + |B' - B|) (fun t ht => by
        have h1 : |P t - Real.log (Real.log t) - B'| ≤ K₁ / Real.log t := hK₁ t ht
        have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
        have h2 : K₁ / Real.log t ≤ K₁ / Real.log 2 := div_le_div_of_nonneg_left hK₁0 hl2 hlt
        have h3 := abs_add_le (P t - Real.log (Real.log t) - B') (B' - B)
        have e1 : P t - Real.log (Real.log t) - B' + (B' - B) = P t - Real.log (Real.log t) - B := by
          ring
        rw [e1] at h3
        exact h3.trans (by linarith)) (hyp e he0)
    rw [← hα] at hK
    refine ⟨K / e + K * (1 / e + 1) / (α + 1) + |F 2|, fun x hx => ?_⟩
    have hx0 : 0 < x := by linarith
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hlx0 : 0 < Real.log x := Real.log_pos (by linarith)
    have hlog : Real.log x ≤ x ^ e / e := Real.log_le_rpow_div hx0.le he0
    have hxe : 1 ≤ x ^ e := Real.one_le_rpow hx1 he0.le
    have hpow : x ^ (1 + α) * x ^ e = x ^ (b + ε) := by
      rw [← Real.rpow_add hx0]; congr 1; rw [hα, he]; ring
    have hxa : 1 ≤ x ^ (1 + α) := Real.one_le_rpow hx1 (by linarith)
    have hxε : 1 ≤ x ^ (b + ε) := Real.one_le_rpow hx1 (by linarith)
    -- integrability
    have hcont : ContinuousOn (fun t : ℝ => Real.log t + 1) (Icc 2 x) := fun t ht => by
      have : t ≠ 0 := by linarith [ht.1]
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hIP : IntegrableOn (fun t => (Real.log t + 1) * P t) (Ioc 2 x) := by
      have := integrableOn_mul_sum_Icc q (m := 0) (by norm_num : (0 : ℝ) ≤ 2) hcont.integrableOn_Icc
      refine (this.mono_set Ioc_subset_Icc_self).congr_fun (fun t _ => ?_) measurableSet_Ioc
      simp only [P_eq]
    have hcontQ : ContinuousOn (fun t : ℝ => (Real.log t + 1) * (Real.log (Real.log t) + B))
        (Icc 2 x) := fun t ht => by
      have : t ≠ 0 := by linarith [ht.1]
      have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hIQ : IntegrableOn (fun t : ℝ => (Real.log t + 1) * (Real.log (Real.log t) + B))
        (Ioc 2 x) := hcontQ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hQ : ∫ t in Ioc 2 x, (Real.log t + 1) * (Real.log (Real.log t) + B) = F x - F 2 := by
      rw [← intervalIntegral.integral_of_le hx]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
      · rw [Set.uIcc_of_le hx] at ht
        exact hasDerivAt_F (by linarith [ht.1])
      · exact (hcontQ.mono (by rw [Set.uIcc_of_le hx])).intervalIntegrable
    set J := ∫ t in Ioc 2 x, (Real.log t + 1) * (P t - Real.log (Real.log t) - B) with hJ
    have hJeq : J = (∫ t in Ioc 2 x, (Real.log t + 1) * P t) - (F x - F 2) := by
      rw [hJ, ← hQ, ← integral_sub hIP hIQ]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      ring
    have hθx : Chebyshev.theta x - x =
        x * Real.log x * (P x - Real.log (Real.log x) - B) - J + F 2 := by
      rw [theta_eq x, hJeq, F]; ring
    -- the bound on J
    have hJb : |J| ≤ (Real.log x + 1) * K * (x ^ (α + 1) / (α + 1)) := by
      have hdom : IntegrableOn (fun t : ℝ => (Real.log x + 1) * K * t ^ α) (Ioc 2 x) := by
        refine (ContinuousOn.integrableOn_Icc (fun t ht => ?_)).mono_set Ioc_subset_Icc_self
        have : 0 < t := by linarith [ht.1]
        exact (continuousAt_const.mul
          (Real.continuousAt_rpow_const _ _ (Or.inl this.ne'))).continuousWithinAt
      have hb : ‖J‖ ≤ ∫ t in Ioc 2 x, (Real.log x + 1) * K * t ^ α := by
        refine norm_integral_le_of_norm_le hdom ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
        have ht2 : 2 ≤ t := by linarith [ht.1]
        have hlt : Real.log t ≤ Real.log x := Real.log_le_log (by linarith) ht.2
        have hlt0 : 0 < Real.log t := Real.log_pos (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < Real.log t + 1)]
        calc (Real.log t + 1) * |P t - Real.log (Real.log t) - B| ≤ (Real.log x + 1) * (K * t ^ α) :=
              mul_le_mul (by linarith) (hK t ht2) (abs_nonneg _) (by linarith)
          _ = (Real.log x + 1) * K * t ^ α := by ring
      rw [integral_const_mul, ← intervalIntegral.integral_of_le hx,
        integral_rpow (Or.inl hα1), Real.norm_eq_abs] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : 0 < α + 1 := by linarith
      have : 0 ≤ (2 : ℝ) ^ (α + 1) := by positivity
      rw [div_le_div_iff_of_pos_right (by linarith)]
      linarith
    have hRx : |x * Real.log x * (P x - Real.log (Real.log x) - B)| ≤
        x * Real.log x * (K * x ^ α) := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (hK x hx) (by positivity)
    have hxα : x * x ^ α = x ^ (1 + α) := by
      rw [Real.rpow_add hx0 1 α, Real.rpow_one]
    rw [hθx]
    have t1 : x * Real.log x * (K * x ^ α) ≤ K / e * x ^ (b + ε) := by
      calc x * Real.log x * (K * x ^ α) = K * x ^ (1 + α) * Real.log x := by rw [← hxα]; ring
        _ ≤ K * x ^ (1 + α) * (x ^ e / e) :=
            mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = K / e * (x ^ (1 + α) * x ^ e) := by ring
        _ = K / e * x ^ (b + ε) := by rw [hpow]
    have t2 : (Real.log x + 1) * K * (x ^ (α + 1) / (α + 1)) ≤
        K * (1 / e + 1) / (α + 1) * x ^ (b + ε) := by
      have hα0 : 0 < α + 1 := by linarith
      have hinv : x ^ (α + 1) / (α + 1) = 1 / (α + 1) * x ^ (1 + α) := by
        rw [add_comm α 1]; ring
      have hl1 : Real.log x + 1 ≤ (1 / e + 1) * x ^ e := by
        have : x ^ e / e = 1 / e * x ^ e := by ring
        nlinarith
      calc (Real.log x + 1) * K * (x ^ (α + 1) / (α + 1))
          ≤ ((1 / e + 1) * x ^ e) * K * (1 / (α + 1) * x ^ (1 + α)) := by
            rw [hinv]
            exact mul_le_mul (mul_le_mul_of_nonneg_right hl1 hK0) le_rfl (by positivity) (by positivity)
        _ = K * (1 / e + 1) / (α + 1) * (x ^ (1 + α) * x ^ e) := by ring
        _ = K * (1 / e + 1) / (α + 1) * x ^ (b + ε) := by rw [hpow]
    have t3 : |F 2| ≤ |F 2| * x ^ (b + ε) := le_mul_of_one_le_right (abs_nonneg _) hxε
    have i1 := abs_add_le (x * Real.log x * (P x - Real.log (Real.log x) - B) - J) (F 2)
    have i2 := abs_sub (x * Real.log x * (P x - Real.log (Real.log x) - B)) J
    have e2 : (K / e + K * (1 / e + 1) / (α + 1) + |F 2|) * x ^ (b + ε) =
        K / e * x ^ (b + ε) + K * (1 / e + 1) / (α + 1) * x ^ (b + ε) +
          |F 2| * x ^ (b + ε) := by ring
    linarith
  refine (zeroFreeRight_iff_theta_bound b).2 fun ε hε => ?_
  set ε' := min ε (1 / 2) with hε'
  obtain ⟨C, hC⟩ := key ε' (lt_min hε (by norm_num)) (min_le_right _ _)
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine (hC x hx).trans ?_
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC x hx)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [min_le_left ε (1 / 2)])) hC0


/-- **Mertens' second theorem on every line:** for every real `b`, `ζ has no zero with Re s > b` iff
`∑_{p ≤ x} 1/p = log log x + B + O(x^{b−1+ε})` for every `ε > 0` (Mertens' constant `B` as in `MertensSecondRH`). -/
theorem zeroFreeRight_iff_sum_inv_prime (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => P x - Real.log (Real.log x) - B) =O[atTop] fun x : ℝ => x ^ (b - 1 + ε) := by
  constructor
  · intro hH ε hε
    rcases lt_or_ge b 1 with hb1 | hb1
    · exact sum_inv_prime_of_zeroFreeRight_lt_one hH hb1 hε
    · obtain ⟨B', K₁, hK₁0, hK₁⟩ := MertensSecond.sum_inv_prime_explicit
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      refine IsBigO.of_bound (K₁ / Real.log 2 + |B' - B|) ?_
      filter_upwards [eventually_ge_atTop 2] with t ht
      have h1 : |P t - Real.log (Real.log t) - B'| ≤ K₁ / Real.log t := hK₁ t ht
      have hlt : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
      have h2 : K₁ / Real.log t ≤ K₁ / Real.log 2 := div_le_div_of_nonneg_left hK₁0 hl2 hlt
      have h3 := abs_add_le (P t - Real.log (Real.log t) - B') (B' - B)
      have e1 : P t - Real.log (Real.log t) - B' + (B' - B) = P t - Real.log (Real.log t) - B := by ring
      rw [e1] at h3
      have hp : 1 ≤ t ^ (b - 1 + ε) := Real.one_le_rpow (by linarith) (by linarith)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
      have h4 : 0 ≤ K₁ / Real.log 2 + |B' - B| := by positivity
      nlinarith
  · refine UnifySeries.zeroFreeRight_of_mono (X := fun b => ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => P x - Real.log (Real.log x) - B) =O[atTop] fun x : ℝ => x ^ (b - 1 + ε)) ?_ ?_
    · intro b b' hbb' h ε hε
      refine (h ε hε).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    · intro b hb0 _ h
      exact zeroFreeRight_of_sum_inv_prime_aux hb0 h

end mertens2

/-! ### 9. Mertens' third theorem on every line -/

section mertens3
open MeasureTheory Set
open MertensThird (dd)
open MertensSecondRH (P B)
open MertensThirdRH (Q tail_le log_Q_eq ratio_eq)

lemma tail_isBigO_b (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    (fun x : ℝ => ∑' n, dd 1 n - ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n) =O[atTop]
      fun x : ℝ => x ^ (b - 1 + ε) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx0 : 0 < x := by linarith
  have hfl1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hfl := Nat.lt_floor_add_one x
  have hfl' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hfl1
  have h := tail_le (N := ⌊x⌋₊ + 1) (by omega)
  rw [← Nat.range_succ_eq_Icc_zero] at *
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  refine h.trans ?_
  push_cast
  rw [add_sub_cancel_right]
  have h1 : 2 / (⌊x⌋₊ : ℝ) ≤ 4 * x ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, div_le_iff₀ (by linarith)]
    have : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0.ne'
    nlinarith [inv_pos.mpr hx0]
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num))

/-- Unconditionally `log Q(x) − log log x − γ → 0` (Mertens' third theorem). -/
lemma log_prod_tendsto :
    Tendsto (fun x : ℝ => Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
      atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := MertensThirdRH.B_bound
  have h1 : Tendsto (fun x : ℝ => P x - Real.log (Real.log x) - B) atTop (𝓝 0) := by
    have hd : Tendsto (fun x : ℝ => K / Real.log x) atTop (𝓝 0) := by
      have := Real.tendsto_log_atTop.inv_tendsto_atTop.const_mul K
      simpa [div_eq_mul_inv] using this
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun x => abs_nonneg _) ?_ (by simpa using hd)
    filter_upwards [eventually_ge_atTop 2] with x hx using hK x hx
  have h2 : Tendsto (fun x : ℝ => ∑' n, dd 1 n - ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n) atTop (𝓝 0) := by
    refine (MertensThirdRH.tail_isBigO (ε := 1 / 4) (by norm_num)).trans_tendsto ?_
    have := tendsto_rpow_neg_atTop (show 0 < (1 : ℝ) / 4 by norm_num)
    refine this.congr fun x => ?_
    congr 1; ring
  simpa using (h1.sub h2).congr fun x => (log_Q_eq x).symm

/-- **Mertens' third theorem on every line, log form:** `ζ has no zero with Re s > b` iff
`log ∏_{p ≤ x} (1 − 1/p)⁻¹ = log log x + γ + O(x^{b−1+ε})` for every `ε > 0`, every real `b`. -/
theorem zeroFreeRight_iff_log_prod (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
        =O[atTop] fun x : ℝ => x ^ (b - 1 + ε) := by
  constructor
  · intro hH ε hε
    have hb := half_le_of_zeroFreeRight hH
    exact (((zeroFreeRight_iff_sum_inv_prime b).mp hH ε hε).sub (tail_isBigO_b (by linarith) hε)).congr
      (fun x => (log_Q_eq x).symm) fun _ => rfl
  · refine UnifySeries.zeroFreeRight_of_mono (X := fun b => ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant)
        =O[atTop] fun x : ℝ => x ^ (b - 1 + ε)) ?_ ?_
    · intro b b' hbb' h ε hε
      refine (h ε hε).trans (IsBigO.of_bound 1 ?_)
      filter_upwards [eventually_ge_atTop 1] with x hx
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    · intro b hb0 _ h
      refine (zeroFreeRight_iff_sum_inv_prime b).2 fun ε hε => ?_
      refine ((h ε hε).add (tail_isBigO_b hb0 hε)).congr (fun x => ?_) fun _ => rfl
      rw [log_Q_eq]; ring

/-- **Mertens' third theorem on every line, product form:** `ζ has no zero with Re s > b` iff
`∏_{p ≤ x} (1 − 1/p)⁻¹ = e^γ log x · (1 + O(x^{b−1+ε}))` for every `ε > 0`, every real `b`. -/
theorem zeroFreeRight_iff_prod (b : ℝ) :
    ZeroFreeRight b ↔ ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ => Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1)
        =O[atTop] fun x : ℝ => x ^ (b - 1 + ε) := by
  rw [zeroFreeRight_iff_log_prod]
  have hu := log_prod_tendsto
  have hv : Tendsto (fun x : ℝ => Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1)
      atTop (𝓝 0) := by
    have := (Real.continuous_exp.tendsto 0).comp hu
    rw [Real.exp_zero] at this
    have h1 := this.sub_const 1
    rw [sub_self] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with x hx
    exact (ratio_eq hx).symm
  refine forall₂_congr fun ε hε => ⟨fun h => ?_, fun h => ?_⟩
  · have hsmall : ∀ᶠ x : ℝ in atTop,
        |Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant| ≤ 1 := by
      have := hu.eventually (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
      filter_upwards [this] with x hx
      simpa [Real.dist_eq] using hx
    refine IsBigO.trans ?_ h
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hsmall, eventually_ge_atTop 2] with x hx hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ratio_eq hx2]
    exact Real.abs_exp_sub_one_le hx
  · have hsmall : ∀ᶠ x : ℝ in atTop,
        |Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1| ≤ 1 / 2 := by
      have := hv.eventually (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [this] with x hx
      simpa [Real.dist_eq] using hx
    refine IsBigO.trans ?_ h
    refine IsBigO.of_bound 2 ?_
    filter_upwards [hsmall, eventually_ge_atTop 2] with x hx hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    set v := Q x / (Real.exp Real.eulerMascheroniConstant * Real.log x) - 1 with hv
    set u := Real.log (Q x) - Real.log (Real.log x) - Real.eulerMascheroniConstant with hu
    have hvu : v = Real.exp u - 1 := ratio_eq hx2
    have hu' : u = Real.log (1 + v) := by rw [hvu]; simp
    have hlog := Real.abs_log_sub_add_sum_range_le (x := -v) (by rw [abs_neg]; linarith) 0
    simp only [Finset.sum_range_zero, zero_add, sub_neg_eq_add, abs_neg, pow_one] at hlog
    rw [hu']
    refine hlog.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg v]

end mertens3

end LeanClassics.UnifyMertens
