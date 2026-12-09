/-
Copyright (c) 2026 ChironTheCentaur (GitHub). Released under the Apache License, Version 2.0,
as described in the file LICENSE.
Authors: ChironTheCentaur
Source: problems/lean_classics/LeanClassics/BagchiConverse.lean in ChironTheCentaur/rh-lab (a private research repository) at commit a6c7b7f6bf6bde9c93dea15b08431e3b0ab512a0.
-/
import LeanClassics.BagchiSupport
import LeanClassics.PrimeDensity
import LeanClassics.UnimodRound
import LeanClassics.HoloLog
import LeanClassics.UnifyPsi
import LeanClassics.Abscissa

/-!
# Bagchi's converse: `Θ ≤ b ⇒ EulerDense b`

For `b ≥ 1/2`, if `ζ` has no zeros with `Re s > b` then every compact `K` in `b < Re s < 1` admits, for every
`ε > 0` and `P₀`, unimodular `θ` and `P ≥ P₀` with `|∏_{p ≤ P} (1 − θ_p p^{-s})^{-1} − ζ(s)| < ε` on `K`
(`eulerDense_of_zeroFreeRight`). With `BagchiSupport.stronglyRecurrent_of_eulerDense` and
`BagchiRecurrence.zeroFreeRight_of_stronglyRecurrent_of_half_le` this closes Bagchi's theorem in `b`-form:
`StronglyRecurrent b ↔ ZeroFreeRight b` for `b ≥ 1/2` (`stronglyRecurrent_iff_zeroFreeRight`), and at
`b = 1/2`: strong recurrence of `ζ` in the critical strip ⇔ RH (`stronglyRecurrent_half_iff_RH`).

Route (Bernstein-free; no Pecherskii rearrangement).
1. `Θ ≤ b` gives `|θ(x) − x| ≤ C x^β` for every `β > b` (`UnifyPsi.zeroFreeRight_iff_theta_bound`).
2. `ζ` is holomorphic and zero-free on the convex strip `b < Re s < 1`, so it has a holomorphic logarithm
   `F` there (`HoloLog.exists_holo_log`).
3. Keep `θ_p = 1` for `p ≤ M`; the target for the remaining primes is `h = F − ∑_{p ≤ M} −log(1 − p^{-s})`,
   holomorphic on the strip. `PrimeDensity.dense_prime_sums` (Hahn–Banach + the PNT-`β` transform) gives
   disc coefficients `α_p` on `M < p ≤ N₀` with `∑ α_p p^{-s}` uniformly close to `h` on a rectangle around `K`.
4. Round `α` to unimodular `θ` by pairing consecutive primes (`UnimodRound`): the error is
   `≤ 2(|s|/σ) q_{2a}^{-σ}`, small once `M` is large.
5. `−log(1 − θ_p p^{-s}) = θ_p p^{-s} + O(p^{-2σ})` and `∑_{p > M} p^{-2σ}` is small (`σ > 1/2`).
6. So the log of the Euler product is within `η` of `F`, and exponentiating gives the claim.
-/

open Complex Set Filter Topology Asymptotics
open scoped Interval

noncomputable section

namespace LeanClassics.BagchiConverse

open LeanClassics.SBMGen LeanClassics.BagchiSupport LeanClassics.WeylDirichlet LeanClassics.PrimeDensity
  LeanClassics.PrimeTransform LeanClassics.UnimodRound LeanClassics.HoloLog

local notation "q" => Nat.nth Nat.Prime

lemma q_strictMono : StrictMono q := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma two_le_q (k : ℕ) : 2 ≤ q k := (Nat.prime_nth_prime k).two_le

/-- The primes in `(q_m − 1, q_n − 1]` are `q_m, …, q_{n−1}`. -/
lemma primes_Ioc_eq_image (m n : ℕ) :
    (Finset.Ioc (q m - 1) (q n - 1)).filter Nat.Prime = (Finset.Ico m n).image q := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨Nat.count Nat.Prime p, ⟨?_, ?_⟩, Nat.nth_count hp⟩
    · have : q m ≤ q (Nat.count Nat.Prime p) := by rw [Nat.nth_count hp]; have := two_le_q m; omega
      exact q_strictMono.le_iff_le.mp this
    · have : q (Nat.count Nat.Prime p) < q n := by rw [Nat.nth_count hp]; have := two_le_q n; omega
      exact q_strictMono.lt_iff_lt.mp this
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, Nat.prime_nth_prime k⟩
    · have := q_strictMono.monotone h1; have := two_le_q m; omega
    · have := q_strictMono h2; omega

lemma sum_primesLe_split {M N : ℕ} (h : M ≤ N) (g : ℕ → ℂ) :
    ∑ p ∈ primesLe N, g p = ∑ p ∈ primesLe M, g p + ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, g p := by
  rw [← Finset.sum_union]
  · congr 1
    ext p
    by_cases hp : p.Prime <;> simp [primesLe, hp]; omega
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [primesLe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at h1 h2
    omega

lemma tail_small {σ : ℝ} (hσ : 1 / 2 < σ) {η : ℝ} (hη : 0 < η) :
    ∃ Q₀ : ℕ, ∀ Q ≥ Q₀, ∀ N, ∑ n ∈ Finset.Ioc Q N, (n : ℝ) ^ (-(2 * σ)) ≤ η := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 * σ))) := Real.summable_nat_rpow.mpr (by linarith)
  obtain ⟨s, hs'⟩ := hs.vanishing (Iio_mem_nhds hη)
  refine ⟨s.sup id + 1, fun Q hQ N => (hs' _ ?_).le⟩
  rw [Finset.disjoint_left]
  intro n hn hns
  have := Finset.le_sup (f := id) hns
  simp only [Finset.mem_Ioc, id] at hn this
  omega

lemma theta_bound {b β : ℝ} (hH : ZeroFreeRight b) (hβ : b < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℕ, ∀ x : ℝ, (M₀ : ℝ) ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ β := by
  have h := (UnifyPsi.zeroFreeRight_iff_theta_bound b).mp hH (β - b) (by linarith)
  rw [show b + (β - b) = β by ring] at h
  obtain ⟨c, hc⟩ := h.bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp hc
  refine ⟨max c 0, le_max_right _ _, ⌈max X 1⌉₊, fun x hx => ?_⟩
  have hmx : max X 1 ≤ x := (Nat.le_ceil _).trans hx
  have hx0 : 0 ≤ x := by linarith [le_max_right X 1]
  have := hX x ((le_max_left _ _).trans hmx)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx0 _))

lemma norm_twist {θ : ℂ} (hθ : ‖θ‖ = 1) {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ‖θ * (p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
  rw [norm_mul, hθ, one_mul, norm_natCast_cpow_of_pos hp, neg_re]

lemma rpow_neg_lt_one {p : ℕ} (hp : 1 < p) {σ : ℝ} (hσ : 0 < σ) : (p : ℝ) ^ (-σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (by linarith)

lemma one_sub_twist_ne {θ : ℂ} (hθ : ‖θ‖ = 1) {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : 0 < s.re) :
    1 - θ * (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : θ * (p : ℂ) ^ (-s) = 1 := by linear_combination -h
  have := norm_twist hθ (by omega : 0 < p) s
  rw [h1, norm_one] at this
  linarith [rpow_neg_lt_one hp hs]

lemma eulerP_eq_exp {P : ℕ} {θ : ℕ → ℂ} (hθ : ∀ p, ‖θ p‖ = 1) {s : ℂ} (hs : 0 < s.re) :
    eulerP P θ s = exp (∑ p ∈ primesLe P, -log (1 - θ p * (p : ℂ) ^ (-s))) := by
  rw [exp_sum, eulerP]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [exp_neg, exp_log (one_sub_twist_ne (hθ p) (prime_of_mem_primesLe hp).one_lt hs)]

/-- `−log(1 − w) = w + O(|w|²)` for `|w| ≤ 1/2`. -/
lemma norm_neg_log_one_sub_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖-log (1 - w) - w‖ ≤ ‖w‖ ^ 2 := by
  have h := norm_log_one_add_sub_self_le (z := -w) (by rw [norm_neg]; linarith)
  rw [norm_neg] at h
  rw [show -log (1 - w) - w = -(log (1 + -w) - -w) by ring_nf, norm_neg]
  refine h.trans ?_
  have h1 : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  nlinarith [sq_nonneg ‖w‖]

/-- **Bagchi's converse, `b`-form**: `Θ ≤ b ⇒ EulerDense b` for `b ≥ 1/2`. -/
theorem eulerDense_of_zeroFreeRight {b : ℝ} (hb : 1 / 2 ≤ b) (hH : ZeroFreeRight b) : EulerDense b := by
  intro K hK hKs ε hε P₀
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨P₀, le_rfl, fun _ => 1, fun _ => by simp, by simp [hKe]⟩
  -- the rectangle `[σ₁, σ₂] × [−T, T]` around `K`
  obtain ⟨s₁, hs₁K, hs₁⟩ := hK.exists_isMinOn hKne continuous_re.continuousOn
  obtain ⟨s₂, hs₂K, hs₂⟩ := hK.exists_isMaxOn hKne continuous_re.continuousOn
  obtain ⟨s₃, -, hs₃⟩ := hK.exists_isMaxOn hKne (continuous_abs.comp continuous_im).continuousOn
  rw [isMinOn_iff] at hs₁
  rw [isMaxOn_iff] at hs₂ hs₃
  set σ₁ := s₁.re
  set σ₂ := s₂.re
  set T := |s₃.im|
  have hσ₁b : b < σ₁ := (hKs hs₁K).1
  have hσ₂1 : σ₂ < 1 := (hKs hs₂K).2
  have h12 : σ₁ ≤ σ₂ := hs₁ s₂ hs₂K
  have hT0 : 0 ≤ T := abs_nonneg _
  have hKR : K ⊆ Icc σ₁ σ₂ ×ℂ Icc (-T) T := fun s hs => by
    rw [mem_reProdIm]
    have h3 : |s.im| ≤ T := hs₃ s hs
    rw [abs_le] at h3
    exact ⟨⟨hs₁ s hs, hs₂ s hs⟩, h3⟩
  set β := (b + σ₁) / 2
  have hbβ : b < β := by simp only [β]; linarith
  have hβσ : β < σ₁ := by simp only [β]; linarith
  have hσ₁h : 1 / 2 < σ₁ := by linarith
  have hσ₁0 : 0 < σ₁ := by linarith
  obtain ⟨C, hC, M₀, hθ⟩ := theta_bound hH hbβ
  -- the strip, `ζ` and its logarithm
  set U : Set ℂ := {s | b < s.re ∧ s.re < 1}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hUc : Convex ℝ U := (convex_halfSpace_re_gt b).inter (convex_halfSpace_re_lt 1)
  have hζd : DifferentiableOn ℂ riemannZeta U := fun s hs =>
    (differentiableAt_riemannZeta (fun h => by
      have h2 : s.re < 1 := hs.2
      rw [h, one_re] at h2
      exact lt_irrefl _ h2)).differentiableWithinAt
  obtain ⟨F, hFd, hFe⟩ := exists_holo_log hUo hUc hζd fun s hs => zeta_ne_zero hH hs.1
  obtain ⟨Z, hZ⟩ := hK.exists_bound_of_continuousOn (hζd.continuousOn.mono hKs)
  set Z' := max Z 0
  have hZ'0 : 0 ≤ Z' := le_max_right _ _
  set η := min 1 (ε / (2 * Z' + 1))
  have hη : 0 < η := lt_min one_pos (div_pos hε (by linarith))
  set ρ := |σ₁| + |σ₂| + |T|
  have hρ0 : 0 ≤ ρ := by positivity
  -- choice of the cut `M = q_{2a} − 1`
  obtain ⟨Q₀, hQ₀⟩ := tail_small hσ₁h (show 0 < η / 4 by linarith)
  set δ' := η / (8 * (ρ / σ₁ + 1))
  have hδ' : 0 < δ' := div_pos hη (by have : 0 ≤ ρ / σ₁ := div_nonneg hρ0 hσ₁0.le; linarith)
  obtain ⟨X, hX⟩ := eventually_atTop.mp
    ((tendsto_rpow_neg_atTop hσ₁0).eventually (gt_mem_nhds hδ'))
  set a := M₀ + Q₀ + P₀ + ⌈X⌉₊ + 2
  have hqa : 2 * a + 2 ≤ q (2 * a) := Nat.add_two_le_nth_prime _
  set M := q (2 * a) - 1 with hMdef
  have hM3 : 3 ≤ M := by omega
  have hθM : ∀ x : ℝ, (M : ℝ) ≤ x → |Chebyshev.theta x - x| ≤ C * x ^ β := fun x hx =>
    hθ x (le_trans (by exact_mod_cast (show M₀ ≤ M by omega)) hx)
  -- the target `h = F − ∑_{p ≤ M} −log(1 − p^{-s})`
  set AM : ℂ → ℂ := fun s => ∑ p ∈ primesLe M, -log (1 - (p : ℂ) ^ (-s))
  have hslit : ∀ {p : ℕ}, 1 < p → ∀ {s : ℂ}, 0 < s.re → 1 - (p : ℂ) ^ (-s) ∈ slitPlane := by
    intro p hp s hs
    refine mem_slitPlane_iff.mpr (Or.inl ?_)
    have h1 := re_le_norm ((p : ℂ) ^ (-s))
    rw [norm_natCast_cpow_of_pos (by omega), neg_re] at h1
    have := rpow_neg_lt_one hp hs
    simp only [sub_re, one_re]
    linarith
  have hAd : DifferentiableOn ℂ AM U := by
    intro s hs
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_sum fun p hp => ?_
    have hp1 := (prime_of_mem_primesLe hp).one_lt
    have h1 : DifferentiableAt ℂ (fun s : ℂ => 1 - (p : ℂ) ^ (-s)) s := (differentiableAt_const _).sub
      (differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast (show p ≠ 0 by omega))))
    exact (h1.clog (hslit hp1 (by linarith [hs.1]))).neg
  set h : ℂ → ℂ := fun s => F s - AM s
  have hhd : DifferentiableOn ℂ h U := hFd.sub hAd
  set z : ℂ := ⟨β, -(T + 1)⟩
  set w : ℂ := ⟨(σ₂ + 1) / 2, T + 1⟩
  have hzw : z.re < σ₁ ∧ σ₂ < w.re ∧ z.im < -T ∧ T < w.im := by
    simp only [z, w]; refine ⟨hβσ, by linarith, by linarith, by linarith⟩
  have hrect : [[z.re, w.re]] ×ℂ [[z.im, w.im]] ⊆ U := by
    intro s hs
    rw [mem_reProdIm, uIcc_of_le (by simp only [z, w]; linarith), uIcc_of_le (by simp only [z, w]; linarith)] at hs
    simp only [z, w] at hs
    exact ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩
  obtain ⟨N₀, α, hα, happrox⟩ := dense_prime_sums hM3 hβσ h12 hσ₂1 hC hθM hzw hUo hrect hhd
    (show 0 < η / 4 by linarith)
  -- extend `α` by zero and pick the end `N = q_{2b'} − 1`
  set b' := N₀ + a + 1
  have hqb : 2 * b' + 2 ≤ q (2 * b') := Nat.add_two_le_nth_prime _
  set N := q (2 * b') - 1 with hNdef
  have hab : a ≤ b' := by omega
  have hMN : M ≤ N := by
    have := q_strictMono.monotone (show 2 * a ≤ 2 * b' by omega); omega
  have hN₀N : N₀ ≤ N := by omega
  set α' : ℕ → ℂ := fun k => if k ≤ N₀ then α k else 0
  have hα' : ∀ k, ‖α' k‖ ≤ 1 := fun k => by
    simp only [α']; split_ifs
    · exact hα k
    · simp
  set A : ℕ → ℂ := fun n => α' (q n)
  obtain ⟨Θ, hΘ, hpair⟩ := round_pairs A fun n => hα' _
  set θ : ℕ → ℂ := fun p => if p ≤ M then 1 else Θ (Nat.count Nat.Prime p)
  have hθu : ∀ p, ‖θ p‖ = 1 := fun p => by
    simp only [θ]; split_ifs
    · simp
    · exact hΘ _
  refine ⟨N, by omega, θ, hθu, fun s hs => ?_⟩
  -- the estimate at `s ∈ K`
  have hsR := hKR hs
  have hsU : s ∈ U := hKs hs
  have hsre : σ₁ ≤ s.re := hs₁ s hs
  have hspos : 0 < s.re := by linarith
  have hsρ : ‖s‖ ≤ ρ := norm_le_of_mem_rect hsR
  rw [eulerP_eq_exp hθu hspos, sum_primesLe_split hMN]
  set P' := (Finset.Ioc M N).filter Nat.Prime with hP'
  have hfirst : ∑ p ∈ primesLe M, -log (1 - θ p * (p : ℂ) ^ (-s)) = AM s := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have : p ≤ M := by simp only [primesLe, Finset.mem_filter, Finset.mem_range] at hp; omega
    simp only [θ, this, if_true, one_mul]
  rw [hfirst]
  set S1 := ∑ p ∈ P', -log (1 - θ p * (p : ℂ) ^ (-s))
  set S2 := ∑ p ∈ P', θ p * (p : ℂ) ^ (-s)
  set S3 := ∑ p ∈ P', α' p * (p : ℂ) ^ (-s)
  set S4 := ∑ p ∈ (Finset.Ioc M N₀).filter Nat.Prime, α p * (p : ℂ) ^ (-s)
  -- (1) the logarithms
  have hE1 : ‖S1 - S2‖ ≤ η / 4 := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun n _ _ => by positivity).trans (hQ₀ M (by omega) N))
    have hpM : M < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hp4 : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
    have hp1 : (1 : ℝ) ≤ p := by linarith
    have hnw := norm_twist (hθu p) (show 0 < p by omega) s
    have hle1 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-σ₁) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hle2 : (p : ℝ) ^ (-σ₁) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    have hhalf : (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, inv_le_comm₀ (by positivity) (by norm_num)]
      rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    have hwle : ‖θ p * (p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by rw [hnw]; linarith
    refine (norm_neg_log_one_sub_sub_le hwle).trans ?_
    rw [hnw, show -(2 * σ₁) = -σ₁ * 2 by ring, Real.rpow_mul (by linarith), Real.rpow_two]
    exact pow_le_pow_left₀ (by positivity) hle1 2
  -- (2) the rounding
  have hE2 : ‖S2 - S3‖ ≤ η / 4 := by
    have himg := primes_Ioc_eq_image (2 * a) (2 * b')
    rw [← hMdef, ← hNdef, ← hP'] at himg
    have hinj : Set.InjOn q (Finset.Ico (2 * a) (2 * b') : Set ℕ) := q_strictMono.injective.injOn
    have hS2 : S2 = ∑ n ∈ Finset.Ico (2 * a) (2 * b'), Θ n * ((q n : ℕ) : ℂ) ^ (-s) := by
      simp only [S2]; rw [himg, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' := (Finset.mem_Ico.mp hn).1
      have : M < q n := by have := q_strictMono.monotone hn'; omega
      simp only [θ, not_le.mpr this, if_false, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
    have hS3 : S3 = ∑ n ∈ Finset.Ico (2 * a) (2 * b'), A n * ((q n : ℕ) : ℂ) ^ (-s) := by
      simp only [S3]; rw [himg, Finset.sum_image hinj]
    rw [hS2, hS3, ← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    set G : ℕ → ℝ := fun n => ‖s‖ / s.re * ((q n : ℕ) : ℝ) ^ (-s.re)
    have hG : ∀ n, ‖((q (n + 1) : ℕ) : ℂ) ^ (-s) - ((q n : ℕ) : ℂ) ^ (-s)‖ ≤ G n - G (n + 1) := fun n => by
      have h := norm_cpow_sub_le hspos (x := (q n : ℝ)) (y := (q (n + 1) : ℝ))
        (by have := two_le_q n; positivity) (by exact_mod_cast (q_strictMono (Nat.lt_succ_self n)).le)
      simp only [ofReal_natCast] at h
      simp only [G]; rw [← mul_sub]; exact h
    refine (norm_round_le hΘ (fun n => hα' _) hpair (fun n => ((q n : ℕ) : ℂ) ^ (-s)) G hG hab).trans ?_
    have hGb : 0 ≤ G (2 * b') := by simp only [G]; positivity
    have hq1 : (1 : ℝ) ≤ (q (2 * a) : ℝ) := by exact_mod_cast (show 1 ≤ q (2 * a) by omega)
    have hGa : G (2 * a) ≤ ρ / σ₁ * δ' := by
      simp only [G]
      refine mul_le_mul (div_le_div₀ hρ0 hsρ hσ₁0 hsre) ?_ (by positivity) (by positivity)
      refine (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)).trans (hX _ ?_).le
      have : (⌈X⌉₊ : ℝ) ≤ (q (2 * a) : ℝ) := by exact_mod_cast (show ⌈X⌉₊ ≤ q (2 * a) by omega)
      exact (Nat.le_ceil X).trans this
    have hkey : 2 * (ρ / σ₁ * δ') ≤ η / 4 := by
      have hr : 0 ≤ ρ / σ₁ := div_nonneg hρ0 hσ₁0.le
      simp only [δ']
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- (3) the extension by zero
  have hS34 : S3 = S4 := by
    simp only [S3, S4]
    rw [show (Finset.Ioc M N₀).filter Nat.Prime = P'.filter (· ≤ N₀) by
      ext p; simp only [P', Finset.mem_filter, Finset.mem_Ioc]; constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨⟨h1, by omega⟩, hp⟩, h2⟩
      · rintro ⟨⟨⟨h1, _⟩, hp⟩, h2⟩; exact ⟨⟨h1, h2⟩, hp⟩,
      Finset.sum_filter (p := fun k => k ≤ N₀)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [α']; split_ifs <;> simp
  have hE3 : ‖S4 - h s‖ < η / 4 := happrox s hsR
  -- (4) exponentiate
  have hFs : exp (F s) = riemannZeta s := hFe s hsU
  set e := AM s + S1 - F s
  have he : ‖e‖ < η := by
    have : e = (S1 - S2) + (S2 - S3) + (S4 - h s) := by simp only [e, h, hS34]; ring
    rw [this]
    calc _ ≤ ‖S1 - S2‖ + ‖S2 - S3‖ + ‖S4 - h s‖ := norm_add₃_le
      _ < η := by linarith
  have he1 : ‖e‖ ≤ 1 := (he.trans_le (min_le_left _ _)).le
  rw [show AM s + S1 = F s + e by simp only [e]; ring, exp_add, hFs,
    show riemannZeta s * exp e - riemannZeta s = riemannZeta s * (exp e - 1) by ring, norm_mul]
  have hζs : ‖riemannZeta s‖ ≤ Z' := (hZ s hs).trans (le_max_left _ _)
  calc ‖riemannZeta s‖ * ‖exp e - 1‖ ≤ Z' * (2 * η) :=
        mul_le_mul hζs ((norm_exp_sub_one_le he1).trans (by linarith)) (norm_nonneg _) hZ'0
    _ ≤ Z' * (2 * (ε / (2 * Z' + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith [min_le_right 1 (ε / (2 * Z' + 1))]) hZ'0
    _ < ε := by
        rw [mul_div_assoc', mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith

open LeanClassics.BagchiRecurrence in
/-- `Θ ≤ b ⇒` Bagchi's strong recurrence on `b < Re s < 1` (`b ≥ 1/2`). -/
theorem stronglyRecurrent_of_zeroFreeRight {b : ℝ} (hb : 1 / 2 ≤ b) (hH : ZeroFreeRight b) :
    StronglyRecurrent b :=
  stronglyRecurrent_of_eulerDense hb (eulerDense_of_zeroFreeRight hb hH)

open LeanClassics.BagchiRecurrence in
/-- **Bagchi's theorem, `b`-form**: for `b ≥ 1/2`, `ζ` is strongly recurrent on `b < Re s < 1` iff it has
no zeros with `Re s > b`. -/
theorem stronglyRecurrent_iff_zeroFreeRight {b : ℝ} (hb : 1 / 2 ≤ b) :
    StronglyRecurrent b ↔ ZeroFreeRight b :=
  ⟨zeroFreeRight_of_stronglyRecurrent_of_half_le hb, stronglyRecurrent_of_zeroFreeRight hb⟩

open LeanClassics.BagchiRecurrence in
/-- `EulerDense b ↔ Θ ≤ b` for `b ≥ 1/2`. -/
theorem eulerDense_iff_zeroFreeRight {b : ℝ} (hb : 1 / 2 ≤ b) : EulerDense b ↔ ZeroFreeRight b :=
  ⟨fun h => zeroFreeRight_of_stronglyRecurrent_of_half_le hb (stronglyRecurrent_of_eulerDense hb h),
    eulerDense_of_zeroFreeRight hb⟩

open LeanClassics.BagchiRecurrence in
/-- **Bagchi (1981)**: `ζ` is strongly recurrent in the right half of the critical strip iff RH. -/
theorem stronglyRecurrent_half_iff_RH : StronglyRecurrent (1 / 2) ↔ RiemannHypothesis := by
  rw [riemannHypothesis_iff_zeroFreeRight_half]
  exact stronglyRecurrent_iff_zeroFreeRight le_rfl

end LeanClassics.BagchiConverse
