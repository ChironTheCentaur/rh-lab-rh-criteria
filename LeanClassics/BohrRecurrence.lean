/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BohrRecurrence.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.KroneckerPrimes
import LeanClassics.BagchiRecurrence

/-!
# Strong recurrence of `ζ` on compact subsets of `Re s > 1` (Bohr)

`StronglyRecurrentOn U`: for every compact `K ⊆ U` and `ε > 0` the return set
`{τ ∈ [0, T] : max_{s ∈ K} |ζ(s + iτ) − ζ(s)| < ε}` has positive lower density
(`BagchiRecurrence.StronglyRecurrent b` is the case `U = {b < Re s < 1}`, `stronglyRecurrent_iff`).

`stronglyRecurrentOn_one_lt`: `ζ` is strongly recurrent on `Re s > 1`. This is the half-plane of
absolute convergence, where the recurrence comes from Kronecker's theorem alone (H. Bohr's almost
periodicity of Dirichlet series; reference not checked against the source here). Bagchi's theorem
asks for the same on the strip `1/2 < Re s < 1`, where it is equivalent to RH; there the Dirichlet
series does not converge and the argument needs Voronin–Bagchi universality, which is NOT proved here.

Proof. Let `σ₀ = min_K Re s > 1`. Then
`ζ(s + iτ) − ζ(s) = ∑ (n+1)^{−s} ((n+1)^{−iτ} − 1)`. Choose `N` with `2 ∑_{n ≥ N} (n+1)^{−σ₀} < ε/4`.
If `|p^{−iτ} − 1| < η` for every prime `p ≤ N`, then `|m^{−iτ} − 1| ≤ mη` for `m ≤ N`
(`norm_u_sub_one_le`, multiplicativity), so the head is `≤ η ∑_{n<N} (n+1)^{1−σ₀}`. The τ with all
`|p^{−iτ} − 1| < η` have positive lower density by `KroneckerPrimes.kronecker_primes`.
-/

open Complex Real Set Filter Topology MeasureTheory

noncomputable section

namespace LeanClassics.BohrRecurrence

open LeanClassics.KroneckerPrimes LeanClassics.BagchiRecurrence

/-- **Strong recurrence of `ζ` on a set `U`**: for every compact `K ⊆ U` and `ε > 0` the return set
has positive lower density. -/
def StronglyRecurrentOn (U : Set ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T in atTop, ENNReal.ofReal (c * T) ≤ volume (returnSet K ε T)

theorem stronglyRecurrent_iff (b : ℝ) :
    StronglyRecurrent b ↔ StronglyRecurrentOn {s | b < s.re ∧ s.re < 1} := Iff.rfl

theorem StronglyRecurrentOn.mono {U V : Set ℂ} (h : StronglyRecurrentOn V) (hUV : U ⊆ V) :
    StronglyRecurrentOn U :=
  fun K hK hKU ε hε => h K hK (hKU.trans hUV) ε hε

lemma u_one (τ : ℝ) : u 1 τ = 1 := by simp [u]

lemma u_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (τ : ℝ) : u (a * b) τ = u a τ * u b τ := by
  simp only [u, ← Complex.exp_add]
  congr 1
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast ha) (by exact_mod_cast hb)]
  push_cast; ring

lemma norm_mul_sub_one_le {x y : ℂ} (hx : ‖x‖ = 1) : ‖x * y - 1‖ ≤ ‖x - 1‖ + ‖y - 1‖ := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, hx, one_mul, add_comm]

/-- If `|p^{−iτ} − 1| < η` for every prime `p ∣ m`, then `|m^{−iτ} − 1| ≤ mη`. -/
lemma norm_u_sub_one_le {η : ℝ} (hη : 0 ≤ η) (τ : ℝ) :
    ∀ m : ℕ, m ≠ 0 → (∀ p, p.Prime → p ∣ m → ‖u p τ - 1‖ < η) → ‖u m τ - 1‖ ≤ m * η := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hp
    by_cases h1 : m = 1
    · subst h1; simp [u_one, hη]
    · set p := m.minFac with hpdef
      have hpp : p.Prime := Nat.minFac_prime h1
      have hpm : p ∣ m := Nat.minFac_dvd m
      set q := m / p with hq
      have hmq : m = p * q := (Nat.mul_div_cancel' hpm).symm
      have hq0 : q ≠ 0 := by
        intro h; rw [h, mul_zero] at hmq; exact hm hmq
      have hqm : q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm) hpp.one_lt
      have ihq := ih q hqm hq0 fun r hr hrq => hp r hr (hrq.trans ⟨p, by rw [hmq, mul_comm]⟩)
      have hpη := hp p hpp hpm
      rw [hmq, u_mul hpp.ne_zero hq0]
      refine (norm_mul_sub_one_le (norm_u p τ)).trans ?_
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hq0
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      push_cast
      have hpq : (0 : ℝ) ≤ p * q - 1 - q := by nlinarith
      nlinarith [mul_nonneg hpq hη]

/-- The terms: `1/(n+1)^{s+iτ} − 1/(n+1)^s = (n+1)^{−s} ((n+1)^{−iτ} − 1)`. -/
lemma term_sub (n : ℕ) (s : ℂ) (τ : ℝ) :
    1 / ((n : ℂ) + 1) ^ (s + τ * I) - 1 / ((n : ℂ) + 1) ^ s =
      1 / ((n : ℂ) + 1) ^ s * (u (n + 1) τ - 1) := by
  have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [u_eq_cpow (Nat.succ_ne_zero n), Complex.cpow_add _ _ hn]
  push_cast
  rw [show -(τ : ℂ) * I = -((τ : ℂ) * I) by ring, Complex.cpow_neg]
  have h1 : ((n : ℂ) + 1) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn]; exact Complex.exp_ne_zero _
  have h2 : ((n : ℂ) + 1) ^ ((τ : ℂ) * I) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hn]; exact Complex.exp_ne_zero _
  field_simp

lemma norm_one_div_cpow_le (n : ℕ) {s : ℂ} {σ₀ : ℝ} (hs : σ₀ ≤ s.re) :
    ‖1 / ((n : ℂ) + 1) ^ s‖ ≤ ((n : ℝ) + 1) ^ (-σ₀) := by
  have e : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  rw [e, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), one_div,
    ← Real.rpow_neg (by positivity)]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    (by linarith)

lemma summable_rpow {σ : ℝ} (hσ : 1 < σ) : Summable fun n : ℕ => ((n : ℝ) + 1) ^ (-σ) := by
  have := (Real.summable_nat_rpow_inv.mpr hσ)
  have h' := (summable_nat_add_iff 1).mpr this
  refine h'.congr fun n => ?_
  push_cast
  rw [Real.rpow_neg (by positivity)]

lemma summable_one_div_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s :=
  Summable.of_norm_bounded (summable_rpow hs) fun n => norm_one_div_cpow_le n le_rfl

/-- **Bohr**: `ζ` is strongly recurrent on `Re s > 1`. -/
theorem stronglyRecurrentOn_one_lt : StronglyRecurrentOn {s | 1 < s.re} := by
  intro K hK hKs ε hε
  -- a uniform abscissa `σ₀ > 1` for `K`
  obtain ⟨σ₀, hσ₀, hKσ⟩ : ∃ σ₀ : ℝ, 1 < σ₀ ∧ ∀ s ∈ K, σ₀ ≤ s.re := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨2, by norm_num, by simp [he]⟩
    · obtain ⟨s₀, hs₀, hmin⟩ := hK.exists_isMinOn hne Complex.continuous_re.continuousOn
      exact ⟨s₀.re, hKs hs₀, fun s hs => hmin hs⟩
  set a : ℕ → ℝ := fun n => ((n : ℝ) + 1) ^ (-σ₀) with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  have hsum : Summable a := by
    have := (Real.summable_nat_rpow_inv.mpr hσ₀)
    have h' := (summable_nat_add_iff 1).mpr this
    refine h'.congr fun n => ?_
    simp only [ha]
    push_cast
    rw [Real.rpow_neg (by positivity)]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∑' k, a (k + N) < ε / 8 :=
    ((tendsto_sum_nat_add a).eventually (gt_mem_nhds (by positivity))).exists
  set C₀ : ℝ := ∑ n ∈ Finset.range N, a n * ((n : ℝ) + 1) with hC₀
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun n _ => by positivity
  set η : ℝ := ε / (4 * (C₀ + 1)) with hη
  have hη0 : 0 < η := by positivity
  set P : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime with hP
  obtain ⟨c, hc, hev⟩ := kronecker_primes P (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun _ => 1) (fun _ _ => by simp) hη0
  refine ⟨c, hc, hev.mono fun T hT => hT.trans (measure_mono ?_)⟩
  rintro τ ⟨hτ, hτP⟩
  refine ⟨hτ, fun s hs => ?_⟩
  have hσs := hKσ s hs
  have hre : 1 < s.re := lt_of_lt_of_le hσ₀ hσs
  have hre' : 1 < (s + τ * I).re := by simpa using hre
  have hph : ∀ m : ℕ, m ≠ 0 → m ≤ N → ‖u m τ - 1‖ ≤ m * η := fun m hm hmN =>
    norm_u_sub_one_le hη0.le τ m hm fun p hp hpm => by
      have hpP : p ∈ P := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm)
          hpm).trans hmN)), hp⟩
      have := hτP p hpP
      rwa [← u_eq_cpow hp.ne_zero] at this
  set f : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) ^ (s + τ * I) - 1 / ((n : ℂ) + 1) ^ s with hf
  have hfb : ∀ n, ‖f n‖ ≤ a n * ‖u (n + 1) τ - 1‖ := fun n => by
    simp only [hf]
    rw [term_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_one_div_cpow_le n hσs) (norm_nonneg _)
  have hfb2 : ∀ n, ‖f n‖ ≤ 2 * a n := fun n => by
    refine (hfb n).trans ?_
    have : ‖u (n + 1) τ - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_u]; norm_num
    nlinarith [ha0 n]
  have hfs : Summable fun n => ‖f n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfb2 (hsum.mul_left 2)
  have hzeta : riemannZeta (s + τ * I) - riemannZeta s = ∑' n, f n := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre', zeta_eq_tsum_one_div_nat_add_one_cpow hre,
      ← Summable.tsum_sub]
    · exact summable_one_div_cpow hre'
    · exact summable_one_div_cpow hre
  rw [hzeta]
  refine lt_of_le_of_lt (norm_tsum_le_tsum_norm hfs) ?_
  rw [← hfs.sum_add_tsum_nat_add N]
  have hhead : ∑ n ∈ Finset.range N, ‖f n‖ ≤ η * C₀ := by
    rw [hC₀, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    refine (hfb n).trans ?_
    have := hph (n + 1) (Nat.succ_ne_zero n) (Finset.mem_range.mp hn)
    push_cast at this
    nlinarith [ha0 n]
  have htail : ∑' k, ‖f (k + N)‖ ≤ 2 * (ε / 8) := by
    have hs' : Summable fun k => a (k + N) := (summable_nat_add_iff N).mpr hsum
    calc ∑' k, ‖f (k + N)‖ ≤ ∑' k, 2 * a (k + N) :=
          Summable.tsum_le_tsum (fun k => hfb2 (k + N)) ((summable_nat_add_iff N).mpr hfs)
            (hs'.mul_left 2)
      _ = 2 * ∑' k, a (k + N) := tsum_mul_left
      _ ≤ 2 * (ε / 8) := by linarith
  have hηC : η * C₀ < ε / 2 := by
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

end LeanClassics.BohrRecurrence
