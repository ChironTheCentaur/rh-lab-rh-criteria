/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/WeylDirichlet.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.WeylPrimes
import LeanClassics.BohrMeanSquare

/-!
# Limit theorem for the vertical shifts of a Dirichlet polynomial

`limit_D`: for `N : ℕ`, any set `K ⊆ ℂ` and any continuous `Φ : C(K, ℂ) → ℂ` (compact-open
topology), the time average of `Φ(D_N(· + iτ)|_K)` over `τ ∈ [0, T]` converges to the mean of
`Φ(D_N(·, x)|_K)` over the Haar torus of the primes `≤ N`, where
`D_N(s, x) = ∑_{n < N} (n+1)^{-s} ∏_{p ≤ N} e(x_p)^{v_p(n+1)}` is the random Dirichlet polynomial
(`DT`). For bounded `Φ` this says: the law of `τ ↦ D_N(· + iτ)|_K`, `τ` uniform on `[0, T]`,
converges weakly to the law of `D_N(·, x)|_K` — the finite-`N` limit theorem of Bagchi's argument
(`BAGCHI_CONVERSE_PLAN.md`, "Missing" item 1).

Proof: `n^{-iτ} = mFourier (v(n)) (ang Q τ)` for `n ≥ 1` with all prime factors in `Q`
(`cpow_eq_mFourier`, from `log n = ∑_p v_p(n) log p`), so `D_N(· + iτ)|_K = DT (ang Q τ)`;
`x ↦ DT x` is continuous, and `WeylPrimes.weyl_primes` applies to `Φ ∘ DT`.
-/

open Complex Real Set Filter Topology MeasureTheory UnitAddTorus

noncomputable section

namespace LeanClassics.WeylDirichlet

open LeanClassics.WeylPrimes LeanClassics.BohrMean

/-- The exponent vector `(v_p(n))_{p ∈ Q}`. -/
def vexp (Q : Finset ℕ) (n : ℕ) : Q → ℤ := fun p => (n.factorization p : ℤ)

/-- `n^{-iτ} = ∏_{p ∈ Q} e(ang Q τ p)^{v_p(n)}` when every prime factor of `n ≥ 1` lies in `Q`. -/
lemma cpow_eq_mFourier {Q : Finset ℕ} {n : ℕ} (hn : n ≠ 0) (hQn : n.primeFactors ⊆ Q) (τ : ℝ) :
    (n : ℂ) ^ (-(τ : ℂ) * I) = mFourier (vexp Q n) (ang Q τ) := by
  rw [mFourier_ang, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn)]
  congr 1
  have hlog : Real.log n = ∑ p ∈ Q, (n.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]
    exact Finsupp.sum_of_support_subset _ (by rwa [Nat.support_factorization]) _
      fun _ _ => by simp
  have hlamZ : lamZ Q (vexp Q n) = -Real.log n := by
    rw [lamZ, hlog, ← Finset.sum_coe_sort Q, ← Finset.sum_neg_distrib]
    simp [vexp]
  rw [hlamZ, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log (Nat.cast_nonneg n)]
  push_cast; ring

/-- The primes `≤ N`. -/
def primesLe (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime

lemma prime_of_mem_primesLe {N p : ℕ} (hp : p ∈ primesLe N) : p.Prime :=
  (Finset.mem_filter.mp hp).2

lemma primeFactors_subset {N n : ℕ} (hn : n < N) : (n + 1).primeFactors ⊆ primesLe N := by
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hle : p ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) (Nat.dvd_of_mem_primeFactors hp)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp'⟩

lemma continuous_term (n : ℕ) : Continuous fun s : ℂ => 1 / ((n : ℂ) + 1) ^ s := by
  have h0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have : NeZero ((n : ℂ) + 1) := ⟨h0⟩
  exact continuous_const.div (continuous_const_cpow _) fun s => cpow_ne_zero_iff.mpr (Or.inl h0)

/-- The term `s ↦ (n+1)^{-s}` as a continuous function on `K`. -/
def term (K : Set ℂ) (n : ℕ) : C(K, ℂ) :=
  ⟨fun s => 1 / ((n : ℂ) + 1) ^ (s : ℂ), (continuous_term n).comp continuous_subtype_val⟩

/-- The random Dirichlet polynomial `D_N(·, x)|_K = ∑_{n < N} (n+1)^{-s} ∏_p e(x_p)^{v_p(n+1)}`. -/
def DT (N : ℕ) (K : Set ℂ) (x : UnitAddTorus (primesLe N)) : C(K, ℂ) :=
  ∑ n ∈ Finset.range N, mFourier (vexp (primesLe N) (n + 1)) x • term K n

lemma continuous_DT (N : ℕ) (K : Set ℂ) : Continuous (DT N K) := by
  unfold DT
  exact continuous_finsetSum _ fun n _ => (mFourier _).continuous.smul continuous_const

/-- The vertical shift `D_N(· + iτ)|_K`. -/
def shift (N : ℕ) (K : Set ℂ) (τ : ℝ) : C(K, ℂ) :=
  ⟨fun s => D N ((s : ℂ) + τ * I), by
    unfold D
    exact continuous_finsetSum _ fun n _ =>
      (continuous_term n).comp (continuous_subtype_val.add continuous_const)⟩

lemma DT_ang (N : ℕ) (K : Set ℂ) (τ : ℝ) : DT N K (ang (primesLe N) τ) = shift N K τ := by
  ext s
  simp only [DT, shift, term, D, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    ContinuousMap.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n < N := Finset.mem_range.mp hn
  have h0 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hc := cpow_eq_mFourier (Nat.succ_ne_zero n) (primeFactors_subset hn') τ
  push_cast at hc
  rw [← hc, Complex.cpow_add _ _ h0, show -(τ : ℂ) * I = -((τ : ℂ) * I) by ring, Complex.cpow_neg]
  have h1 : ((n : ℂ) + 1) ^ (s : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h0)
  have h2 : ((n : ℂ) + 1) ^ ((τ : ℂ) * I) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl h0)
  field_simp

/-- **Limit theorem for the shifts of `D_N`**: for every continuous `Φ : C(K, ℂ) → ℂ`,
`(1/T) ∫_0^T Φ(D_N(· + iτ)|_K) dτ → ∫ Φ(D_N(·, x)|_K) dHaar(x)` over the torus of the primes `≤ N`. -/
theorem limit_D (N : ℕ) (K : Set ℂ) (Φ : C(K, ℂ) → ℂ) (hΦ : Continuous Φ) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, Φ (shift N K τ)) atTop
      (𝓝 (∫ x, Φ (DT N K x) ∂haarTorus (primesLe N))) := by
  have h := weyl_primes (primesLe N) (fun _ hp => prime_of_mem_primesLe hp)
    ⟨fun x => Φ (DT N K x), hΦ.comp (continuous_DT N K)⟩
  simp only [ContinuousMap.coe_mk, DT_ang] at h
  exact h

end LeanClassics.WeylDirichlet
