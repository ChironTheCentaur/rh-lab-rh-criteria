/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/KroneckerPrimes.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.ZetaMeanSquare

/-!
# Kronecker's theorem for the prime phases `p^{-iτ}`, with positive lower density

`kronecker_primes`: for a finite set `P` of primes, unimodular targets `θ_p` and `ε > 0`, the set of
`τ ∈ [0, T]` with `|p^{-iτ} − θ_p| < ε` for every `p ∈ P` has measure `≥ cT` for some `c > 0` and all
large `T`. This is the Kronecker–Weyl input to Bohr's and Bagchi's arguments: the numbers `log p` are
linearly independent over `ℚ` (unique factorisation), so the flow `τ ↦ (p^{-iτ})_{p ∈ P}` visits every
open box of the torus with positive lower density.

Proof (Fejér kernel, no Stone–Weierstrass). With `z_p(τ) = p^{-iτ} θ̄_p` and the geometric sums
`G(z) = ∑_{j < M} z^j`, put `S_Q(τ) = ∏_{p ∈ Q} G(z_p(τ))`. Expanding, `S_Q` is an exponential sum
with `M^{|Q|}` unimodular coefficients at the frequencies `−∑ m_p log p`, which are distinct by unique
factorisation (`lam_injective`); so `(1/T) ∫_0^T |S_Q|² → M^{|Q|}` (`mean_S`, from the finite case of
`ZetaMeanSquare.tendsto_mean_sq`). Pointwise `|S_P|² ≤ M^{2|P|}·1_good + (4/ε²) ∑_{q ∈ P} |S_{P∖q}|²`,
since `|G(z)| ≤ M` always and `|G(z)| ≤ 2/ε` when `|z − 1| ≥ ε`. Integrating,
`M^{|P|} T ≤ M^{2|P|} |good ∩ [0,T]| + (4|P|/ε²) M^{|P|−1} T + O(1)`, and `M ≥ 8|P|/ε²` gives
`|good ∩ [0,T]| ≥ T/(4M^{|P|})` for large `T`.
-/

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace LeanClassics.KroneckerPrimes

open LeanClassics.ZetaMeanSquare

/-- The squared norm of a finite exponential sum, expanded (any index type). -/
lemma sq_norm_sum' {ι : Type*} (s : Finset ι) (a : ι → ℂ) (lam : ι → ℝ) (t : ℝ) :
    ((‖∑ n ∈ s, a n * cexp ((lam n : ℂ) * t * I)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n) *
        cexp (((lam m - lam n : ℝ) : ℂ) * t * I) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, ← exp_mul_conj]; ring

/-- **Finite mean square** with frequencies distinct on the index set (any index type):
`|(1/T) ∫_0^T |∑_{n ∈ s} a_n e^{i λ_n t}|² dt − ∑ |a_n|²| ≤ K/T`. -/
lemma finite_mean' {ι : Type*} (s : Finset ι) (a : ι → ℂ) {lam : ι → ℝ}
    (hinj : Set.InjOn lam s) :
    ∃ K : ℝ, ∀ T : ℝ, 0 < T →
      |(1 / T) * (∫ t in (0 : ℝ)..T, ‖∑ n ∈ s, a n * cexp ((lam n : ℂ) * t * I)‖ ^ 2) -
        ∑ n ∈ s, ‖a n‖ ^ 2| ≤ K / T := by
  classical
  refine ⟨∑ m ∈ s, ∑ n ∈ s, if m = n then 0 else ‖a m‖ * ‖a n‖ * (2 / |lam m - lam n|),
    fun T hT => ?_⟩
  set X := ∫ t in (0 : ℝ)..T, ‖∑ n ∈ s, a n * cexp ((lam n : ℂ) * t * I)‖ ^ 2
  have hX : (X : ℂ) = ∑ m ∈ s, ∑ n ∈ s, a m * (starRingEnd ℂ) (a n) *
      ∫ t in (0 : ℝ)..T, cexp (((lam m - lam n : ℝ) : ℂ) * t * I) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [sq_norm_sum']
    rw [intervalIntegral.integral_finsetSum fun m _ => ?_]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum fun n _ => ?_]
      · refine Finset.sum_congr rfl fun n _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      · exact (continuous_term _ _).intervalIntegrable _ _
    · exact (continuous_finsetSum _ fun n _ => continuous_term _ _).intervalIntegrable _ _
  have hD : ((T * ∑ n ∈ s, ‖a n‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ s, ∑ n ∈ s,
      a m * (starRingEnd ℂ) (a n) * (if m = n then (T : ℂ) else 0) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, if_pos hm]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hdiff : |X - T * ∑ n ∈ s, ‖a n‖ ^ 2| ≤
      ∑ m ∈ s, ∑ n ∈ s, if m = n then 0 else ‖a m‖ * ‖a n‖ * (2 / |lam m - lam n|) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hX, hD,
      ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_conj]
    split_ifs with h
    · subst h
      simp
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (norm_integral_exp_le (sub_ne_zero.mpr
        fun e => h (hinj hm hn e)) T) (by positivity)
  rw [show (1 / T) * X - ∑ n ∈ s, ‖a n‖ ^ 2 = (X - T * ∑ n ∈ s, ‖a n‖ ^ 2) / T by
    field_simp, abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right hdiff hT.le

/-- The phase `p^{-iτ} = e^{-iτ log p}`, written as an exponential. -/
def u (p : ℕ) (τ : ℝ) : ℂ := cexp ((-Real.log p : ℝ) * τ * I)

lemma u_eq_cpow {p : ℕ} (hp : p ≠ 0) (τ : ℝ) : u p τ = (p : ℂ) ^ (-(τ : ℂ) * I) := by
  rw [u, Complex.cpow_def_of_ne_zero (by exact_mod_cast hp)]
  congr 1
  rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  push_cast; ring

lemma norm_u (p : ℕ) (τ : ℝ) : ‖u p τ‖ = 1 := norm_cexp_mul _ _

lemma continuous_u (p : ℕ) : Continuous (u p) := by
  unfold u; fun_prop

/-- The geometric sum `G_M(z) = ∑_{j < M} z^j`. -/
def G (M : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range M, z ^ j

lemma norm_G_le {M : ℕ} {z : ℂ} (hz : ‖z‖ = 1) : ‖G M z‖ ≤ M := by
  unfold G
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hz]

lemma norm_G_le_of {M : ℕ} {z : ℂ} (hz : ‖z‖ = 1) {ε : ℝ} (hε : 0 < ε) (hzε : ε ≤ ‖z - 1‖) :
    ‖G M z‖ ≤ 2 / ε := by
  have h1 : G M z * (z - 1) = z ^ M - 1 := geom_sum_mul z M
  have h2 : ‖G M z‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, h1]
    refine (norm_sub_le _ _).trans ?_
    simp [norm_pow, hz]; norm_num
  rw [le_div_iff₀ hε]
  calc ‖G M z‖ * ε ≤ ‖G M z‖ * ‖z - 1‖ := mul_le_mul_of_nonneg_left hzε (norm_nonneg _)
    _ ≤ 2 := h2

/-- `z_p(τ) = p^{-iτ} θ̄_p`. -/
def z (θ : ℕ → ℂ) (p : ℕ) (τ : ℝ) : ℂ := u p τ * (starRingEnd ℂ) (θ p)

lemma norm_z {θ : ℕ → ℂ} {p : ℕ} (hθ : ‖θ p‖ = 1) (τ : ℝ) : ‖z θ p τ‖ = 1 := by
  rw [z, norm_mul, norm_u, Complex.norm_conj, hθ, one_mul]

lemma norm_z_sub_one {θ : ℕ → ℂ} {p : ℕ} (hθ : ‖θ p‖ = 1) (τ : ℝ) :
    ‖z θ p τ - 1‖ = ‖u p τ - θ p‖ := by
  have hc : θ p * (starRingEnd ℂ) (θ p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hθ]; norm_num
  rw [z, show u p τ * (starRingEnd ℂ) (θ p) - 1 = (u p τ - θ p) * (starRingEnd ℂ) (θ p) by
    rw [sub_mul, hc], norm_mul, Complex.norm_conj, hθ, mul_one]

/-- `S_Q(τ) = ∏_{p ∈ Q} G_M(z_p(τ))`. -/
def S (Q : Finset ℕ) (M : ℕ) (θ : ℕ → ℂ) (τ : ℝ) : ℂ := ∏ p ∈ Q, G M (z θ p τ)

lemma continuous_S (Q : Finset ℕ) (M : ℕ) (θ : ℕ → ℂ) : Continuous (S Q M θ) := by
  unfold S G z
  refine continuous_finsetProd _ fun p _ => continuous_finsetSum _ fun j _ => ?_
  exact ((continuous_u p).mul continuous_const).pow j

/-- The frequency of the monomial `∏ z_p^{m_p}`. -/
def lam (Q : Finset ℕ) (m : Q → ℕ) : ℝ := ∑ p : Q, -((m p : ℝ) * Real.log p)

/-- The coefficient of the monomial `∏ z_p^{m_p}`. -/
def coef (Q : Finset ℕ) (θ : ℕ → ℂ) (m : Q → ℕ) : ℂ := ∏ p : Q, (starRingEnd ℂ) (θ p) ^ m p

lemma S_eq_sum (Q : Finset ℕ) (M : ℕ) (θ : ℕ → ℂ) (τ : ℝ) :
    S Q M θ τ = ∑ m ∈ Fintype.piFinset (fun _ : Q => Finset.range M),
      coef Q θ m * cexp ((lam Q m : ℂ) * τ * I) := by
  rw [S, ← Finset.prod_coe_sort Q]
  simp only [G]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [z, mul_pow, Finset.prod_mul_distrib, coef, lam]
  rw [mul_comm]
  congr 1
  simp only [u, ← Complex.exp_nat_mul]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- `∏_{q ∈ Q} q^{m_q}` has `p`-adic valuation `m_p` (`Q` a set of primes). -/
lemma factorization_prod_pow {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (m : Q → ℕ) (i : Q) :
    (∏ j : Q, (j : ℕ) ^ m j).factorization i = m i := by
  classical
  rw [Nat.factorization_prod (S := Finset.univ) (g := fun j : Q => (j : ℕ) ^ m j)
    fun j _ => pow_ne_zero _ (hQ j j.2).ne_zero]
  rw [Finsupp.finsetSum_apply]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [(hQ i i.2).factorization_self, mul_one]
  · intro j _ hj
    rw [(hQ j j.2).factorization, Finsupp.single_apply, if_neg, mul_zero]
    exact fun h => hj (Subtype.ext h)
  · simp

/-- **Unique factorisation**: the frequencies `−∑ m_p log p` are distinct. -/
lemma lam_injective {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) : Function.Injective (lam Q) := by
  intro m m' h
  have hpos : ∀ m : Q → ℕ, (0 : ℝ) < ((∏ j : Q, (j : ℕ) ^ m j : ℕ) : ℝ) := fun m => by
    have h0 : (∏ j : Q, (j : ℕ) ^ m j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun (j : Q) _ => pow_ne_zero _ (hQ j j.2).ne_zero
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  have hlog : ∀ m : Q → ℕ, Real.log ((∏ j : Q, (j : ℕ) ^ m j : ℕ) : ℝ) = -lam Q m := fun m => by
    rw [lam, Finset.sum_neg_distrib, neg_neg, Nat.cast_prod,
      Real.log_prod fun j _ => by
        have := (hQ j j.2).pos
        positivity]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  have e : ((∏ j : Q, (j : ℕ) ^ m j : ℕ) : ℝ) = ((∏ j : Q, (j : ℕ) ^ m' j : ℕ) : ℝ) :=
    Real.log_injOn_pos (hpos m) (hpos m') (by rw [hlog, hlog, h])
  have e' : (∏ j : Q, (j : ℕ) ^ m j) = ∏ j : Q, (j : ℕ) ^ m' j := by exact_mod_cast e
  funext i
  rw [← factorization_prod_pow hQ m i, ← factorization_prod_pow hQ m' i, e']

/-- **Mean square of `S_Q`**: `|(1/T) ∫_0^T |S_Q|² − M^{|Q|}| ≤ K/T`. -/
lemma mean_S {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (M : ℕ) {θ : ℕ → ℂ}
    (hθ : ∀ p ∈ Q, ‖θ p‖ = 1) :
    ∃ K : ℝ, ∀ T : ℝ, 0 < T →
      |(1 / T) * (∫ t in (0 : ℝ)..T, ‖S Q M θ t‖ ^ 2) - (M : ℝ) ^ Q.card| ≤ K / T := by
  obtain ⟨K, hK⟩ := finite_mean' (Fintype.piFinset fun _ : Q => Finset.range M) (coef Q θ)
    (lam_injective hQ).injOn
  refine ⟨K, fun T hT => ?_⟩
  have hc : ∀ m : Q → ℕ, ‖coef Q θ m‖ = 1 := fun m => by
    rw [coef, norm_prod]
    exact Finset.prod_eq_one fun p _ => by rw [norm_pow, Complex.norm_conj, hθ p p.2, one_pow]
  have hsum : ∑ m ∈ Fintype.piFinset (fun _ : Q => Finset.range M), ‖coef Q θ m‖ ^ 2 =
      (M : ℝ) ^ Q.card := by
    simp only [hc, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_piFinset,
      Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    push_cast; ring
  have := hK T hT
  simp_rw [← S_eq_sum] at this
  rwa [hsum] at this

/-- The good set: `|p^{-iτ} − θ_p| < ε` for every `p ∈ P`. -/
def good (P : Finset ℕ) (θ : ℕ → ℂ) (ε : ℝ) : Set ℝ := {τ | ∀ p ∈ P, ‖u p τ - θ p‖ < ε}

lemma isOpen_good (P : Finset ℕ) (θ : ℕ → ℂ) (ε : ℝ) : IsOpen (good P θ ε) := by
  have : good P θ ε = ⋂ p ∈ P, {τ | ‖u p τ - θ p‖ < ε} := by ext τ; simp [good]
  rw [this]
  exact isOpen_biInter_finset fun p _ =>
    isOpen_lt (((continuous_u p).sub continuous_const).norm) continuous_const

/-- **Pointwise kernel bound**: `|S_P|² ≤ M^{2|P|} 1_good + (4/ε²) ∑_{q ∈ P} |S_{P∖q}|²`. -/
lemma sq_S_le (P : Finset ℕ) (M : ℕ) {θ : ℕ → ℂ} (hθ : ∀ p ∈ P, ‖θ p‖ = 1) {ε : ℝ}
    (hε : 0 < ε) (τ : ℝ) :
    ‖S P M θ τ‖ ^ 2 ≤ (good P θ ε).indicator (fun _ => ((M : ℝ) ^ P.card) ^ 2) τ +
      4 / ε ^ 2 * ∑ q ∈ P, ‖S (P.erase q) M θ τ‖ ^ 2 := by
  have hnn : 0 ≤ 4 / ε ^ 2 * ∑ q ∈ P, ‖S (P.erase q) M θ τ‖ ^ 2 := by positivity
  by_cases hg : τ ∈ good P θ ε
  · rw [Set.indicator_of_mem hg]
    have h1 : ‖S P M θ τ‖ ≤ (M : ℝ) ^ P.card := by
      rw [S, norm_prod]
      calc ∏ p ∈ P, ‖G M (z θ p τ)‖ ≤ ∏ _p ∈ P, (M : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
              fun p hp => norm_G_le (norm_z (hθ p hp) τ)
        _ = (M : ℝ) ^ P.card := Finset.prod_const _
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  · rw [Set.indicator_of_notMem hg, zero_add]
    simp only [good, Set.mem_ofPred_eq, not_forall, not_lt] at hg
    obtain ⟨q, hq, hbad⟩ := hg
    rw [← norm_z_sub_one (hθ q hq)] at hbad
    have h1 : ‖S P M θ τ‖ ≤ 2 / ε * ‖S (P.erase q) M θ τ‖ := by
      rw [S, ← Finset.mul_prod_erase P _ hq, norm_mul, S]
      exact mul_le_mul_of_nonneg_right (norm_G_le_of (norm_z (hθ q hq) τ) hε hbad)
        (norm_nonneg _)
    have h2 : ‖S P M θ τ‖ ^ 2 ≤ 4 / ε ^ 2 * ‖S (P.erase q) M θ τ‖ ^ 2 := by
      calc ‖S P M θ τ‖ ^ 2 ≤ (2 / ε * ‖S (P.erase q) M θ τ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 4 / ε ^ 2 * ‖S (P.erase q) M θ τ‖ ^ 2 := by ring
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Finset.single_le_sum (f := fun q => ‖S (P.erase q) M θ τ‖ ^ 2)
      (fun _ _ => by positivity) hq

/-- **Kronecker's theorem for the prime phases, with positive lower density**: for a finite set `P`
of primes, unimodular `θ_p` and `ε > 0`, the set of `τ ∈ [0, T]` with `|p^{-iτ} − θ_p| < ε` for all
`p ∈ P` has measure at least `cT` for all large `T`. -/
theorem kronecker_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (θ : ℕ → ℂ)
    (hθ : ∀ p ∈ P, ‖θ p‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤
      volume {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ p ∈ P, ‖(p : ℂ) ^ (-(τ : ℂ) * I) - θ p‖ < ε} := by
  set k := P.card with hk
  obtain ⟨M, hM⟩ := exists_nat_gt (8 * k / ε ^ 2)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  set A : ℝ := (M : ℝ) ^ k with hA
  have hA0 : 0 < A := pow_pos hM0 k
  obtain ⟨K, hK⟩ := mean_S hP M hθ
  have hE : ∀ q ∈ P, ∃ K' : ℝ, ∀ T : ℝ, 0 < T →
      |(1 / T) * (∫ t in (0 : ℝ)..T, ‖S (P.erase q) M θ t‖ ^ 2) -
        (M : ℝ) ^ (P.erase q).card| ≤ K' / T := fun q _ =>
    mean_S (fun p hp => hP p (Finset.mem_of_mem_erase hp)) M
      fun p hp => hθ p (Finset.mem_of_mem_erase hp)
  choose! K' hK' using hE
  -- each erased power is `A / M`
  have hpowE : ∀ q ∈ P, (M : ℝ) ^ (P.erase q).card * M = A := fun q hq => by
    rw [hA, hk, ← Finset.card_erase_add_one hq, pow_succ]
  set B : ℝ := |K| + 4 / ε ^ 2 * ∑ q ∈ P, |K' q| with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨1 / (4 * A), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (4 * B / A)] with T hT hTB
  -- integrals as set integrals over `Ioc 0 T`
  set g := good P θ ε
  have hgm : MeasurableSet g := (isOpen_good P θ ε).measurableSet
  have hfin : volume (g ∩ Ioc 0 T) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hint : ∀ f : ℝ → ℝ, Continuous f →
      IntegrableOn f (Ioc 0 T) volume := fun f hf =>
    (hf.integrableOn_Icc (a := 0) (b := T)).mono_set Ioc_subset_Icc_self
  have hmono : ∫ t in Ioc 0 T, ‖S P M θ t‖ ^ 2 ≤
      ∫ t in Ioc 0 T, (g.indicator (fun _ => A ^ 2) t +
        4 / ε ^ 2 * ∑ q ∈ P, ‖S (P.erase q) M θ t‖ ^ 2) := by
    refine setIntegral_mono_on (hint _ ((continuous_S P M θ).norm.pow 2)) ?_ measurableSet_Ioc
      fun t _ => sq_S_le P M hθ hε t
    refine Integrable.add ?_ (hint _ (continuous_const.mul
      (continuous_finsetSum _ fun q _ => (continuous_S _ M θ).norm.pow 2)))
    exact (integrable_indicator_iff hgm).mpr (integrableOn_const (by simpa [Measure.restrict_apply hgm] using hfin))
  have hsplit : ∫ t in Ioc 0 T, (g.indicator (fun _ => A ^ 2) t +
        4 / ε ^ 2 * ∑ q ∈ P, ‖S (P.erase q) M θ t‖ ^ 2) =
      A ^ 2 * volume.real (g ∩ Ioc 0 T) +
        4 / ε ^ 2 * ∑ q ∈ P, ∫ t in Ioc 0 T, ‖S (P.erase q) M θ t‖ ^ 2 := by
    rw [integral_add, integral_indicator_const _ hgm, integral_const_mul,
      integral_finsetSum]
    · rw [measureReal_restrict_apply hgm, smul_eq_mul, mul_comm]
    · exact fun q _ => hint _ ((continuous_S _ M θ).norm.pow 2)
    · exact (integrable_indicator_iff hgm).mpr (integrableOn_const (by simpa [Measure.restrict_apply hgm] using hfin))
    · exact hint _ (continuous_const.mul
        (continuous_finsetSum _ fun q _ => (continuous_S _ M θ).norm.pow 2))
  -- the mean values
  have hlow : A * T - |K| ≤ ∫ t in Ioc 0 T, ‖S P M θ t‖ ^ 2 := by
    have h := hK T hT
    rw [← intervalIntegral.integral_of_le hT.le]
    rw [abs_le] at h
    have h' := h.1
    rw [le_sub_iff_add_le, ← hk, ← hA, show (1 / T) * ∫ t in (0 : ℝ)..T, ‖S P M θ t‖ ^ 2 =
      (∫ t in (0 : ℝ)..T, ‖S P M θ t‖ ^ 2) / T by ring, le_div_iff₀ hT] at h'
    have e : (-(K / T) + A) * T = A * T - K := by field_simp; ring
    rw [e] at h'
    linarith [le_abs_self K]
  have hup : ∀ q ∈ P, ∫ t in Ioc 0 T, ‖S (P.erase q) M θ t‖ ^ 2 ≤
      A / M * T + |K' q| := fun q hq => by
    have h := hK' q hq T hT
    rw [← intervalIntegral.integral_of_le hT.le]
    rw [abs_le] at h
    have h' := h.2
    rw [sub_le_iff_le_add] at h'
    have hAM : (M : ℝ) ^ (P.erase q).card = A / M := by
      rw [← hpowE q hq, mul_div_cancel_right₀ _ hM0.ne']
    rw [hAM, show (1 / T) * ∫ t in (0 : ℝ)..T, ‖S (P.erase q) M θ t‖ ^ 2 =
      (∫ t in (0 : ℝ)..T, ‖S (P.erase q) M θ t‖ ^ 2) / T by ring, div_le_iff₀ hT] at h'
    have e : (K' q / T + A / M) * T = A / M * T + K' q := by field_simp; ring
    rw [e] at h'
    linarith [le_abs_self (K' q)]
  have hsumup : 4 / ε ^ 2 * ∑ q ∈ P, ∫ t in Ioc 0 T, ‖S (P.erase q) M θ t‖ ^ 2 ≤
      A * T / 2 + 4 / ε ^ 2 * ∑ q ∈ P, |K' q| := by
    have h1 : ∑ q ∈ P, ∫ t in Ioc 0 T, ‖S (P.erase q) M θ t‖ ^ 2 ≤
        k * (A / M * T) + ∑ q ∈ P, |K' q| := by
      refine (Finset.sum_le_sum hup).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hk]
    have h2 : 4 / ε ^ 2 * (k * (A / M * T)) ≤ A * T / 2 := by
      have hkM : 4 / ε ^ 2 * k ≤ M / 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hM
        linarith
      have e : 4 / ε ^ 2 * (k * (A / M * T)) = (4 / ε ^ 2 * k) * (A * T / M) := by ring
      rw [e]
      calc (4 / ε ^ 2 * k) * (A * T / M) ≤ (M / 2) * (A * T / M) :=
            mul_le_mul_of_nonneg_right hkM (by positivity)
        _ = A * T / 2 := by field_simp
    calc 4 / ε ^ 2 * ∑ q ∈ P, ∫ t in Ioc 0 T, ‖S (P.erase q) M θ t‖ ^ 2
        ≤ 4 / ε ^ 2 * (k * (A / M * T) + ∑ q ∈ P, |K' q|) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ A * T / 2 + 4 / ε ^ 2 * ∑ q ∈ P, |K' q| := by rw [mul_add]; linarith
  have hvol : A * T / 2 - B ≤ A ^ 2 * volume.real (g ∩ Ioc 0 T) := by
    have := hmono.trans_eq hsplit
    rw [hB]; linarith
  -- conclude
  have hv : T / (4 * A) ≤ volume.real (g ∩ Ioc 0 T) := by
    have hTB' : 4 * B ≤ A * T := by rw [div_le_iff₀ hA0] at hTB; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsub : g ∩ Ioc 0 T ⊆
      {τ : ℝ | τ ∈ Icc 0 T ∧ ∀ p ∈ P, ‖(p : ℂ) ^ (-(τ : ℂ) * I) - θ p‖ < ε} := by
    rintro τ ⟨hτg, hτ⟩
    refine ⟨Ioc_subset_Icc_self hτ, fun p hp => ?_⟩
    rw [← u_eq_cpow (hP p hp).ne_zero]
    exact hτg p hp
  calc ENNReal.ofReal (1 / (4 * A) * T) = ENNReal.ofReal (T / (4 * A)) := by ring_nf
    _ ≤ ENNReal.ofReal (volume.real (g ∩ Ioc 0 T)) := ENNReal.ofReal_le_ofReal hv
    _ = volume (g ∩ Ioc 0 T) := by
        rw [measureReal_def, ENNReal.ofReal_toReal hfin]
    _ ≤ _ := measure_mono hsub

end LeanClassics.KroneckerPrimes
