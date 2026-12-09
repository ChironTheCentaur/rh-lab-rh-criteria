/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/RandomEuler.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.RandomSup
import LeanClassics.EulerBounds
import LeanClassics.WeylDirichlet

/-!
# Truncated random Euler products as random Dirichlet polynomials

On the torus `(ℝ/ℤ)^Q` (`Q` a finite set of primes) and for a predicate `A` on `Q`, the truncated
random Euler product `EK A k x s = ∏_{q ∈ A} ∑_{j < k} e(j x_q) q^{-js}` is the random Dirichlet
polynomial `RandomSup.G (box A k) 1 nOf` over the exponent box `{m : 0 ≤ m_q < k on A, m_q = 0 off A}`
with `nOf m = ∏ q^{m_q}` (`EK_eq_G`). For `Q` = the primes `≤ N` and `k > N`, the random Dirichlet
polynomial `WeylDirichlet.DT N K x` is the sub-sum over `{m : nOf m ≤ N}` (`DT_eq_G`), and the
remaining exponents have `nOf m > N` (`lt_nOf_of_mem_sdiff`); off-`A` exponents `m ≠ 0` with `A = (· ≤ P)`
have `nOf m > P` (`lt_nOf_of_upper`). Sums of `nOf(m)^{-2σ}` over such sets are bounded by the
tails `BohrMean.tl σ L → 0` (`sum_nOf_le_tl`).
-/

open Complex Real Set Filter Topology MeasureTheory UnitAddTorus

noncomputable section

namespace LeanClassics.RandomEuler

open LeanClassics.WeylPrimes LeanClassics.WeylDirichlet LeanClassics.RandomL2 LeanClassics.RandomSup

variable {Q : Finset ℕ}

/-- `nOf m = ∏_q q^{m_q}` (negative entries read as `0`). -/
def nOf (m : Q → ℤ) : ℕ := ∏ q : Q, (q : ℕ) ^ (m q).toNat

lemma one_le_nOf (hQ : ∀ p ∈ Q, p.Prime) (m : Q → ℤ) : 1 ≤ nOf m :=
  Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ =>
    pow_ne_zero _ (hQ q q.2).ne_zero)

lemma factorization_nOf (hQ : ∀ p ∈ Q, p.Prime) (m : Q → ℤ) (i : Q) :
    (nOf m).factorization i = (m i).toNat :=
  LeanClassics.KroneckerPrimes.factorization_prod_pow hQ (fun q => (m q).toNat) i

lemma nOf_injOn (hQ : ∀ p ∈ Q, p.Prime) : Set.InjOn (nOf (Q := Q)) {m | ∀ q, 0 ≤ m q} := by
  intro m hm m' hm' h
  funext i
  have h1 := factorization_nOf hQ m i
  have h2 := factorization_nOf hQ m' i
  rw [h] at h1
  have := h1.symm.trans h2
  rw [← Int.toNat_of_nonneg (hm i), ← Int.toNat_of_nonneg (hm' i), this]

/-- The exponent box: `0 ≤ m_q < k` where `A q`, `m_q = 0` elsewhere. -/
def box (A : Q → Prop) [DecidablePred A] (k : ℕ) : Finset (Q → ℤ) :=
  Fintype.piFinset fun q => if A q then (Finset.range k).image (Nat.cast : ℕ → ℤ) else {0}

lemma mem_box {A : Q → Prop} [DecidablePred A] {k : ℕ} {m : Q → ℤ} :
    m ∈ box A k ↔ ∀ q, (A q → 0 ≤ m q ∧ m q < k) ∧ (¬A q → m q = 0) := by
  simp only [box, Fintype.mem_piFinset]
  refine forall_congr' fun q => ?_
  by_cases hq : A q
  · simp only [hq, if_true, Finset.mem_image, Finset.mem_range, true_implies, not_true_eq_false,
      false_implies, and_true]
    constructor
    · rintro ⟨j, hj, h⟩; rw [← h]; exact ⟨by positivity, by exact_mod_cast hj⟩
    · rintro ⟨h0, hk⟩; exact ⟨(m q).toNat, by omega, Int.toNat_of_nonneg h0⟩
  · simp [hq]

lemma nonneg_of_mem_box {A : Q → Prop} [DecidablePred A] {k : ℕ} {m : Q → ℤ}
    (hm : m ∈ box A k) (q : Q) : 0 ≤ m q := by
  by_cases hq : A q
  · exact ((mem_box.mp hm q).1 hq).1
  · rw [(mem_box.mp hm q).2 hq]

lemma zero_mem_box (A : Q → Prop) [DecidablePred A] {k : ℕ} (hk : 0 < k) :
    (0 : Q → ℤ) ∈ box A k :=
  mem_box.mpr fun q => ⟨fun _ => ⟨le_rfl, show (0 : ℤ) < k by exact_mod_cast hk⟩, fun _ => rfl⟩

/-- The truncated random Euler product `∏_{q ∈ A} ∑_{j < k} e(j x_q) (q^j)^{-s}`. -/
def EK (A : Q → Prop) [DecidablePred A] (k : ℕ) (x : UnitAddTorus Q) (s : ℂ) : ℂ :=
  ∏ q : Q, if A q then ∑ j ∈ Finset.range k, fourier (j : ℤ) (x q) * (((q : ℕ) ^ j : ℕ) : ℂ) ^ (-s)
    else 1

lemma natCast_prod_cpow {ι : Type*} (s : Finset ι) (n : ι → ℕ) (z : ℂ) :
    (((∏ i ∈ s, n i : ℕ) : ℂ)) ^ z = ∏ i ∈ s, ((n i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul, natCast_mul_natCast_cpow, ih]

/-- **Expansion**: the truncated Euler product is the random Dirichlet polynomial over the box. -/
theorem EK_eq_G (A : Q → Prop) [DecidablePred A] (k : ℕ) (x : UnitAddTorus Q) (s : ℂ) :
    EK A k x s = G (box A k) 1 nOf x s := by
  classical
  set F : Q → ℤ → ℂ := fun q e => fourier e (x q) * (((q : ℕ) ^ e.toNat : ℕ) : ℂ) ^ (-s)
  have hfac : ∀ q : Q, (if A q then ∑ j ∈ Finset.range k, fourier (j : ℤ) (x q) *
      (((q : ℕ) ^ j : ℕ) : ℂ) ^ (-s) else 1) =
      ∑ e ∈ (if A q then (Finset.range k).image (Nat.cast : ℕ → ℤ) else {0}), F q e := by
    intro q
    by_cases hq : A q
    · rw [if_pos hq, if_pos hq, Finset.sum_image fun a _ b _ h => by exact_mod_cast h]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [F, Int.toNat_natCast]
    · rw [if_neg hq, if_neg hq, Finset.sum_singleton]
      simp [F]
  rw [EK, Finset.prod_congr rfl fun q _ => hfac q, Finset.prod_univ_sum]
  unfold G box
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [F, Finset.prod_mul_distrib, Pi.one_apply, one_mul, nOf, natCast_prod_cpow]
  rw [mul_comm]
  rfl

lemma EK_mul (A : Q → Prop) [DecidablePred A] (k : ℕ) (x : UnitAddTorus Q) (s : ℂ) :
    EK (fun _ => True) k x s = EK A k x s * EK (fun q => ¬A q) k x s := by
  rw [EK, EK, EK, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  by_cases hq : A q <;> simp [hq]

lemma G_sdiff_zero {A : Q → Prop} [DecidablePred A] {k : ℕ} (hk : 0 < k) (x : UnitAddTorus Q)
    (s : ℂ) : G (box A k) 1 nOf x s - 1 = G (box A k \ {0}) 1 nOf x s := by
  unfold G
  rw [← Finset.sum_sdiff (Finset.singleton_subset_iff.mpr (zero_mem_box A hk)),
    Finset.sum_singleton]
  simp [nOf, mFourier_zero]

/-- Exponents off `A` that are nonzero give `nOf m > P` when `A q ↔ q ≤ P`. -/
lemma lt_nOf_of_upper (hQ : ∀ p ∈ Q, p.Prime) {P k : ℕ} {m : Q → ℤ}
    (hm : m ∈ box (fun q : Q => ¬((q : ℕ) ≤ P)) k \ {0}) : P + 1 ≤ nOf m := by
  obtain ⟨hmb, hm0⟩ := Finset.mem_sdiff.mp hm
  have hne : m ≠ 0 := fun h => hm0 (Finset.mem_singleton.mpr h)
  obtain ⟨q, hq⟩ := Function.ne_iff.mp hne
  have hqA : ¬((q : ℕ) ≤ P) := by
    by_contra h
    exact hq ((mem_box.mp hmb q).2 (not_not.mpr h))
  have hpos : 0 < m q := lt_of_le_of_ne (nonneg_of_mem_box hmb q) (Ne.symm hq)
  have hdvd : (q : ℕ) ∣ nOf m := by
    unfold nOf
    exact (dvd_pow_self (q : ℕ) (by omega)).trans
      (Finset.dvd_prod_of_mem (fun i : Q => (i : ℕ) ^ (m i).toNat) (Finset.mem_univ q))
  have := Nat.le_of_dvd (one_le_nOf hQ m) hdvd
  omega

/-- Sums of `nOf(m)^{-2σ}` over exponent sets with `nOf m > L` are bounded by `tl σ L`. -/
lemma sum_nOf_le_tl (hQ : ∀ p ∈ Q, p.Prime) {σ : ℝ} (hσ : 1 / 2 < σ) (S : Finset (Q → ℤ))
    (hS : ∀ m ∈ S, ∀ q, 0 ≤ m q) {L : ℕ} (hL : ∀ m ∈ S, L + 1 ≤ nOf m) :
    ∑ m ∈ S, (nOf m : ℝ) ^ (-(2 * σ)) ≤ LeanClassics.BohrMean.tl σ L := by
  classical
  rw [← Finset.sum_image (f := fun n : ℕ => (n : ℝ) ^ (-(2 * σ)))
    fun a ha b hb h => nOf_injOn hQ (hS a ha) (hS b hb) h]
  set T := S.image nOf
  have hT : ∀ n ∈ T, L + 1 ≤ n := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact hL m hm
  have e : ∑ n ∈ T, (n : ℝ) ^ (-(2 * σ)) =
      ∑ j ∈ T.image (fun n => n - (L + 1)), LeanClassics.BohrMean.f σ (j + L) := by
    rw [Finset.sum_image (s := T) (g := fun n => n - (L + 1)) fun a ha b hb h => by
      have := hT a ha; have := hT b hb; simp only at h; omega]
    refine Finset.sum_congr rfl fun n hn => ?_
    have := hT n hn
    simp only [LeanClassics.BohrMean.f]
    congr 1
    have e2 : n - (L + 1) + L + 1 = n := by omega
    exact_mod_cast e2.symm
  rw [e]
  exact Summable.sum_le_tsum _ (fun j _ => by unfold LeanClassics.BohrMean.f; positivity)
    ((summable_nat_add_iff L).mpr (LeanClassics.BohrMean.summable_f hσ))

lemma vexp_nOf (hQ : ∀ p ∈ Q, p.Prime) {m : Q → ℤ} (hm : ∀ q, 0 ≤ m q) : vexp Q (nOf m) = m := by
  funext q
  simp only [vexp]
  rw [factorization_nOf hQ m q, Int.toNat_of_nonneg (hm q)]

lemma nOf_vexp {n : ℕ} (hn : n ≠ 0) (hQn : n.primeFactors ⊆ Q) : nOf (vexp Q n) = n := by
  unfold nOf vexp
  simp only [Int.toNat_natCast]
  rw [Finset.prod_coe_sort Q (fun q => q ^ n.factorization q)]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  exact (Finsupp.prod_of_support_subset _ (by rwa [Nat.support_factorization]) _
    fun _ _ => pow_zero _).symm

/-- The exponent vectors of `1, …, N` over the primes `≤ N`. -/
def expSet (N : ℕ) : Finset (primesLe N → ℤ) :=
  (Finset.range N).image fun n => vexp (primesLe N) (n + 1)

lemma expSet_subset_box {N k : ℕ} (hk : N < k) : expSet N ⊆ box (fun _ => True) k := by
  intro m hm
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
  have hn' := Finset.mem_range.mp hn
  refine mem_box.mpr fun q => ⟨fun _ => ⟨by simp [vexp], ?_⟩, fun h => absurd trivial h⟩
  have := Nat.factorization_lt (q : ℕ) (Nat.add_one_ne_zero n)
  simp only [vexp]
  omega

lemma lt_nOf_of_mem_sdiff {N k : ℕ} {m : primesLe N → ℤ}
    (hm : m ∈ box (fun _ => True) k \ expSet N) : N + 1 ≤ nOf m := by
  have hQ : ∀ p ∈ primesLe N, p.Prime := fun _ hp => prime_of_mem_primesLe hp
  obtain ⟨hmb, hmS⟩ := Finset.mem_sdiff.mp hm
  by_contra h
  rw [not_le] at h
  have h1 := one_le_nOf hQ m
  apply hmS
  refine Finset.mem_image.mpr ⟨nOf m - 1, Finset.mem_range.mpr (by omega), ?_⟩
  rw [show nOf m - 1 + 1 = nOf m by omega]
  exact vexp_nOf hQ (nonneg_of_mem_box hmb)

/-- **`D_N(·, x)` as a sub-sum of the expansion.** -/
theorem DT_eq_G (N : ℕ) (K : Set ℂ) (x : UnitAddTorus (primesLe N)) (s : K) :
    DT N K x s = G (expSet N) 1 nOf x s := by
  have hinj : Set.InjOn (fun n => vexp (primesLe N) (n + 1)) (Finset.range N : Set ℕ) := by
    intro a ha b hb h
    have ha' := Finset.mem_range.mp ha
    have hb' := Finset.mem_range.mp hb
    have e1 := nOf_vexp (Q := primesLe N) (Nat.add_one_ne_zero a) (primeFactors_subset ha')
    have e2 := nOf_vexp (Q := primesLe N) (Nat.add_one_ne_zero b) (primeFactors_subset hb')
    simp only at h
    rw [h] at e1
    omega
  unfold G expSet
  rw [Finset.sum_image fun a ha b hb h => hinj ha hb h]
  simp only [DT, term, ContinuousMap.coe_sum, ContinuousMap.coe_smul, ContinuousMap.coe_mk,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [nOf_vexp (Nat.add_one_ne_zero n) (primeFactors_subset (Finset.mem_range.mp hn)),
    Complex.cpow_neg, one_div, Pi.one_apply, one_mul]
  push_cast
  ring

/-! ### Untruncated and target Euler products, deterministic comparisons -/

lemma norm_fourier (n : ℤ) (y : UnitAddCircle) : ‖fourier n y‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

/-- `z_q(x, s) = e(x_q) q^{-s}`. -/
def zq (x : UnitAddTorus Q) (s : ℂ) (q : Q) : ℂ := fourier 1 (x q) * ((q : ℕ) : ℂ) ^ (-s)

lemma fourier_natCast_eq_pow (j : ℕ) (y : UnitAddCircle) :
    fourier (j : ℤ) y = (fourier 1 y) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

lemma EK_factor (k : ℕ) (x : UnitAddTorus Q) (s : ℂ) (q : Q) :
    ∑ j ∈ Finset.range k, fourier (j : ℤ) (x q) * (((q : ℕ) ^ j : ℕ) : ℂ) ^ (-s) =
      ∑ j ∈ Finset.range k, zq x s q ^ j := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zq, mul_pow, fourier_natCast_eq_pow, Nat.cast_pow, ← natCast_cpow_natCast_mul,
    cpow_nat_mul]

lemma norm_zq_le (hQ : ∀ p ∈ Q, p.Prime) (x : UnitAddTorus Q) {s : ℂ} {σ₁ : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hs : σ₁ ≤ s.re) (q : Q) : ‖zq x s q‖ ≤ (2 : ℝ) ^ (-σ₁) := by
  have hq2 : (2 : ℝ) ≤ (q : ℕ) := by exact_mod_cast (hQ q q.2).two_le
  rw [zq, norm_mul, norm_fourier, one_mul, norm_natCast_cpow_of_pos (hQ q q.2).pos]
  calc ((q : ℕ) : ℝ) ^ (-s).re ≤ ((q : ℕ) : ℝ) ^ (-σ₁) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp [hs])
    _ ≤ (2 : ℝ) ^ (-σ₁) := Real.rpow_le_rpow_of_nonpos (by norm_num) hq2 (by linarith)

/-- The untruncated random Euler product over `A`. -/
def EA (A : Q → Prop) [DecidablePred A] (x : UnitAddTorus Q) (s : ℂ) : ℂ :=
  ∏ q : Q, if A q then (1 - zq x s q)⁻¹ else 1

/-- The Euler product over `A` twisted by fixed unimodular `θ`. -/
def Eθ (A : Q → Prop) [DecidablePred A] (θ : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∏ q : Q, if A q then (1 - θ q * ((q : ℕ) : ℂ) ^ (-s))⁻¹ else 1

lemma r_lt_one {σ₁ : ℝ} (hσ₁ : 0 < σ₁) : (2 : ℝ) ^ (-σ₁) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

/-- **Truncation**: `|EA − EK| ≤ c (r^k/(1−r)) (1/(1−r))^c`, `r = 2^{-σ₁}`, `#A ≤ c`. -/
theorem norm_EA_sub_EK_le (hQ : ∀ p ∈ Q, p.Prime) (A : Q → Prop) [DecidablePred A] {c : ℕ}
    (hc : (Finset.univ.filter A).card ≤ c) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {s : ℂ} (hs : σ₁ ≤ s.re)
    (x : UnitAddTorus Q) (k : ℕ) :
    ‖EA A x s - EK A k x s‖ ≤
      c * (((2 : ℝ) ^ (-σ₁)) ^ k / (1 - (2 : ℝ) ^ (-σ₁))) * (1 / (1 - (2 : ℝ) ^ (-σ₁))) ^ c := by
  set r := (2 : ℝ) ^ (-σ₁)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := r_lt_one hσ₁
  have hM : 1 ≤ 1 / (1 - r) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hz := fun q => norm_zq_le hQ x hσ₁.le hs q
  rw [EA, EK, ← Finset.prod_filter, ← Finset.prod_filter]
  simp_rw [EK_factor]
  refine (LeanClassics.EulerBounds.norm_prod_sub_prod_le _ _ _ hM
    (fun q _ => LeanClassics.EulerBounds.norm_inv_one_sub_le hr1 (hz q))
    (fun q _ => LeanClassics.EulerBounds.norm_geom_le hr0 hr1 (hz q) k)).trans ?_
  have hsum : ∑ q ∈ Finset.univ.filter A, ‖(1 - zq x s q)⁻¹ - ∑ j ∈ Finset.range k, zq x s q ^ j‖
      ≤ c * (r ^ k / (1 - r)) := by
    refine (Finset.sum_le_sum fun q _ =>
      LeanClassics.EulerBounds.norm_inv_sub_geom_le hr0 hr1 (hz q) k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by have := sub_pos.mpr hr1; positivity)
  exact mul_le_mul hsum (pow_le_pow_right₀ hM hc) (by positivity)
    (by have := sub_pos.mpr hr1; positivity)

/-- **Perturbation of the phases**: if `|e(x_q) − θ_q| ≤ ρ` on `A`, then
`|EA − Eθ| ≤ c ρ (1/(1−r))² (1/(1−r))^c`. -/
theorem norm_EA_sub_Eθ_le (hQ : ∀ p ∈ Q, p.Prime) (A : Q → Prop) [DecidablePred A] {c : ℕ}
    (hc : (Finset.univ.filter A).card ≤ c) {σ₁ : ℝ} (hσ₁ : 0 < σ₁) {s : ℂ} (hs : σ₁ ≤ s.re)
    {θ : ℕ → ℂ} (hθ : ∀ p, ‖θ p‖ = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (x : UnitAddTorus Q)
    (hx : ∀ q, A q → ‖fourier 1 (x q) - θ q‖ ≤ ρ) :
    ‖EA A x s - Eθ A θ s‖ ≤
      c * (ρ * (1 / (1 - (2 : ℝ) ^ (-σ₁))) ^ 2) * (1 / (1 - (2 : ℝ) ^ (-σ₁))) ^ c := by
  set r := (2 : ℝ) ^ (-σ₁)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := r_lt_one hσ₁
  have hM : 1 ≤ 1 / (1 - r) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hz := fun q => norm_zq_le hQ x hσ₁.le hs q
  have hw : ∀ q : Q, ‖θ q * ((q : ℕ) : ℂ) ^ (-s)‖ ≤ r := fun q => by
    have := norm_zq_le hQ x hσ₁.le hs q
    rw [zq, norm_mul, norm_fourier, one_mul] at this
    rw [norm_mul, hθ, one_mul]; exact this
  rw [EA, Eθ, ← Finset.prod_filter, ← Finset.prod_filter]
  refine (LeanClassics.EulerBounds.norm_prod_sub_prod_le _ _ _ hM
    (fun q _ => LeanClassics.EulerBounds.norm_inv_one_sub_le hr1 (hz q))
    (fun q _ => LeanClassics.EulerBounds.norm_inv_one_sub_le hr1 (hw q))).trans ?_
  have hρ : ∀ q ∈ Finset.univ.filter A, ‖(1 - zq x s q)⁻¹ - (1 - θ q * ((q : ℕ) : ℂ) ^ (-s))⁻¹‖
      ≤ ρ * (1 / (1 - r)) ^ 2 := by
    intro q hq
    refine (LeanClassics.EulerBounds.norm_inv_sub_inv_le hr1 (hz q) (hw q)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [zq, ← sub_mul, norm_mul, norm_natCast_cpow_of_pos (hQ q q.2).pos]
    have h1 := hx q (Finset.mem_filter.mp hq).2
    have h2 : ((q : ℕ) : ℝ) ^ (-s).re ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (hQ q q.2).one_lt.le)
        (by simp; linarith)
    calc ‖(fourier 1 (x q) : ℂ) - θ q‖ * ((q : ℕ) : ℝ) ^ (-s).re ≤ ρ * 1 :=
          mul_le_mul h1 h2 (by positivity) ((norm_nonneg _).trans h1)
      _ = ρ := mul_one ρ
  have hsum : ∑ q ∈ Finset.univ.filter A,
      ‖(1 - zq x s q)⁻¹ - (1 - θ q * ((q : ℕ) : ℂ) ^ (-s))⁻¹‖ ≤ c * (ρ * (1 / (1 - r)) ^ 2) := by
    refine (Finset.sum_le_sum hρ).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  exact mul_le_mul hsum (pow_le_pow_right₀ hM hc) (by positivity)
    ((Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hsum)

end LeanClassics.RandomEuler
