import ComponentBudgets
import Mathlib

/-! # Nine simple prime divisors when 3 is repeated

The main result is `SimpleSupport.nine_simple_of_repeated_three`. The
component identity and valuation budgets come from `ComponentBudgets`.
For exponent two at 3, we distinguish whether 5 and 11 occur exactly once.
When both do, their components exhaust the 3-adic budget and force
fourth-power bounds at 17 and 23. These sharpen the usual abundance
estimate enough to exclude a set of eight simple prime divisors.
-/

namespace UnitaryBaseline

def baseline (k : ℕ) : ℚ := 1 + 1 / (k : ℚ)^2

theorem baseline_one_le (k : ℕ) : 1 ≤ baseline k := by
  dsimp [baseline]
  have h : (0 : ℚ) ≤ 1 / (k : ℚ)^2 := by positivity
  linarith

theorem baseline_step {x : ℚ} (hx : 2 ≤ x) :
    ((x - 1) / x) * (1 + 1 / x^2) ≤ x / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  field_simp
  nlinarith

theorem baseline_interval_bound {C M : ℕ} (hC : 2 ≤ C) (hCM : C ≤ M) :
    ∏ k ∈ Finset.Ico C M, baseline k ≤
      ((C : ℚ) / (C - 1)) * (((M : ℚ) - 1) / M) := by
  have hCQ : (2 : ℚ) ≤ C := by exact_mod_cast hC
  have hCr : (0 : ℚ) ≤ (C : ℚ) / (C - 1) := div_nonneg (by linarith) (by linarith)
  have hC0 : (C : ℚ) ≠ 0 := by linarith
  have hC1 : (C : ℚ) - 1 ≠ 0 := by linarith
  induction M, hCM using Nat.le_induction with
  | base => simp; field_simp; ring_nf; norm_num
  | succ M hCM ih =>
    have hM : (2 : ℚ) ≤ M := by exact_mod_cast (hC.trans hCM)
    rw [Finset.prod_Ico_succ_top hCM]
    calc
      (∏ k ∈ Finset.Ico C M, baseline k) * baseline M ≤
          ((C : ℚ) / (C - 1) * (((M : ℚ) - 1) / M)) * baseline M :=
        mul_le_mul_of_nonneg_right ih (zero_le_one.trans (baseline_one_le M))
      _ = ((C : ℚ) / (C - 1)) * ((((M : ℚ) - 1) / M) * (1 + 1 / (M : ℚ)^2)) := by
        dsimp [baseline]; ring
      _ ≤ ((C : ℚ) / (C - 1)) * ((M : ℚ) / (M + 1)) :=
        mul_le_mul_of_nonneg_left (baseline_step hM) hCr
      _ = ((C : ℚ) / (C - 1)) * ((((M+1 : ℕ) : ℚ) - 1) / (M+1 : ℕ)) := by
        push_cast; ring

theorem baseline_tail_bound (T : Finset ℕ) {C : ℕ} (hC : 2 ≤ C)
    (hT : ∀ k ∈ T, C ≤ k) :
    ∏ k ∈ T, baseline k ≤ (C : ℚ) / (C - 1) := by
  let M := max C (T.sup id + 1)
  have hCM : C ≤ M := le_max_left _ _
  have hsub : T ⊆ Finset.Ico C M := by
    intro k hk
    exact Finset.mem_Ico.mpr ⟨hT k hk,
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) (le_max_right _ _)⟩
  have hCQ : (2 : ℚ) ≤ C := by exact_mod_cast hC
  have hCr : (0 : ℚ) ≤ (C : ℚ) / (C - 1) := div_nonneg (by linarith) (by linarith)
  have hM : (0 : ℚ) < M := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < C) hCM)
  calc
    (∏ k ∈ T, baseline k) ≤ ∏ k ∈ Finset.Ico C M, baseline k :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun k _ => zero_le_one.trans (baseline_one_le k)) (fun k _ _ => baseline_one_le k)
    _ ≤ ((C : ℚ) / (C - 1)) * (((M : ℚ) - 1) / M) := baseline_interval_bound hC hCM
    _ ≤ ((C : ℚ) / (C - 1)) * 1 := by
      apply mul_le_mul_of_nonneg_left _ hCr
      exact (div_le_one hM).mpr (by linarith)
    _ = _ := mul_one _

def smallPrimes : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251}

private theorem smallPrime_mem : ∀ p : Fin 256,
    p.val.Prime → 5 ≤ p.val → p.val ∈ smallPrimes := by decide +kernel

set_option maxRecDepth 4096 in
private theorem small_baseline_numeric :
    (∏ p ∈ smallPrimes, baseline p) * (256 / 255 : ℚ) ≤ 549 / 500 := by
  norm_num [smallPrimes, baseline]

theorem prime_baseline_bound (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    ∏ p ∈ P, baseline p ≤ (549 / 500 : ℚ) := by
  have hsmall : ∏ p ∈ P.filter (fun p => p < 256), baseline p ≤
      ∏ p ∈ smallPrimes, baseline p := by
    apply Finset.prod_le_prod_of_subset_of_one_le _
      (fun p _ => zero_le_one.trans (baseline_one_le p)) (fun p _ _ => baseline_one_le p)
    intro p hp
    obtain ⟨hpP, hplt⟩ := Finset.mem_filter.mp hp
    exact smallPrime_mem ⟨p,hplt⟩ (hP p hpP).1 (hP p hpP).2
  have htail : ∏ p ∈ P.filter (fun p => ¬p < 256), baseline p ≤ (256 / 255 : ℚ) := by
    convert baseline_tail_bound (P.filter (fun p => ¬p < 256)) (C := 256) (by decide)
      (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) using 1; norm_num
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p < 256) baseline]
  exact (mul_le_mul hsmall htail
    (Finset.prod_nonneg fun p _ => zero_le_one.trans (baseline_one_le p))
    (Finset.prod_nonneg fun p _ => zero_le_one.trans (baseline_one_le p))).trans small_baseline_numeric

end UnitaryBaseline

namespace SimpleSupport

def gain (p : ℕ) : ℚ :=
  (p : ℚ) * ((p : ℚ) + 1) / ((p : ℚ) ^ 2 + 1)

theorem gain_one_le {p : ℕ} (hp : 1 ≤ p) : 1 ≤ gain p := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  unfold gain
  apply (le_div_iff₀ (by positivity)).2
  nlinarith

theorem gain_antitone {p q : ℕ} (hp : 3 ≤ p) (hpq : p ≤ q) :
    gain q ≤ gain p := by
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  have hbase : (0 : ℚ) ≤ (p : ℚ) * q - p - q - 1 := by
    have h := mul_nonneg (show (0 : ℚ) ≤ (p : ℚ) - 2 by linarith)
      (show (0 : ℚ) ≤ (q : ℚ) - 2 by linarith)
    nlinarith
  have h := mul_nonneg (show (0 : ℚ) ≤ (q : ℚ) - p by linarith) hbase
  unfold gain
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

theorem gain_product_le_head (T H : Finset ℕ) (t : ℕ)
    (ht : 3 ≤ t) (hcard : T.card ≤ H.card)
    (hT : ∀ p ∈ T, 3 ≤ p)
    (hH : ∀ p ∈ H, 3 ≤ p ∧ p ≤ t)
    (hout : ∀ p ∈ T, p ∉ H → t ≤ p) :
    (∏ p ∈ T, gain p) ≤ ∏ p ∈ H, gain p := by
  have h := UnitaryParityBudget.product_majorant T H gain gain (gain t) H.card
    hcard le_rfl (gain_one_le (by omega))
    (fun p hp => (show (0 : ℚ) ≤ 1 by norm_num).trans (gain_one_le (by have := hT p hp; omega)))
    (fun _ _ _ => le_rfl)
    (fun p hp hn => gain_antitone ht (hout p hp hn))
    (fun p hp => gain_antitone (hH p hp).1 (hH p hp).2)
  simpa using h

end SimpleSupport

namespace SparseAbundance

open UnitaryParityBudget

def basePrimes (n : ℕ) : Finset ℕ := n.primeFactors.filter (5 ≤ ·)

def simplePrimes (n : ℕ) : Finset ℕ :=
  (basePrimes n).filter (fun p => n.factorization p = 1)

theorem large_ratio_bound (n : ℕ) :
    (∏ p ∈ basePrimes n, ratio n p) ≤
      (∏ p ∈ basePrimes n, (1 + ((p : ℚ) ^ 2)⁻¹)) *
      ∏ p ∈ simplePrimes n, (p : ℚ) * (p + 1) / (p ^ 2 + 1) := by
  have hpoint (p : ℕ) (hp : p ∈ basePrimes n) :
      ratio n p ≤ (1 + ((p : ℚ) ^ 2)⁻¹) *
        (if n.factorization p = 1 then (p : ℚ) * (p + 1) / (p ^ 2 + 1) else 1) := by
    obtain ⟨hpmem, hp5⟩ := Finset.mem_filter.mp hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
    by_cases he : n.factorization p = 1
    · simp only [ratio, he, pow_one, if_pos]
      apply le_of_eq
      field_simp
    · rw [if_neg he, mul_one]
      have hpos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpmem)
      exact ratio_exponent_le (by omega) (by omega)
  have h := Finset.prod_le_prod (fun p (_ : p ∈ basePrimes n) =>
    show 0 ≤ ratio n p by unfold ratio; positivity) hpoint
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter] at h
  exact h

theorem unitary_abundance_exact {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2mem : 2 ∈ n.primeFactors) (h3 : 2 ≤ n.factorization 3) :
    (2 : ℚ) ≤ (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (1 + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ basePrimes n, (1 + ((p : ℚ) ^ 2)⁻¹)) *
      ∏ p ∈ simplePrimes n, (p : ℚ) * (p + 1) / (p ^ 2 + 1) := by
  have h3mem : 3 ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr (by omega : n.factorization 3 ≠ 0)
  have hK : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h2mem
    · exact h3mem
  have hbase : basePrimes n = n.primeFactors \ {2, 3} := by
    ext p
    simp only [basePrimes, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hp, hp5⟩
      exact ⟨hp, by omega, by omega⟩
    · rintro ⟨hp, hp2, hp3⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hp4 : p ≠ 4 := by rintro rfl; norm_num at hprime
      have := hprime.two_le
      exact ⟨hp, by omega⟩
  have hsplit : (∏ p ∈ n.primeFactors, ratio n p) =
      ratio n 2 * ratio n 3 * ∏ p ∈ basePrimes n, ratio n p := by
    rw [hbase]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Finset.prod_sdiff (f := ratio n) hK).symm
  calc
    (2 : ℚ) = ratio n 2 * ratio n 3 * ∏ p ∈ basePrimes n, ratio n p := by
      rw [← hsplit, ratio_product hn]
    _ ≤ ratio n 2 * ratio n 3 *
        ((∏ p ∈ basePrimes n, (1 + ((p : ℚ) ^ 2)⁻¹)) *
          ∏ p ∈ simplePrimes n, (p : ℚ) * (p + 1) / (p ^ 2 + 1)) := by
      exact mul_le_mul_of_nonneg_left (large_ratio_bound n) (by unfold ratio; positivity)
    _ = _ := by unfold ratio; ring

theorem unitary_abundance_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 10 ≤ padicValNat 2 n) (h3 : 2 ≤ n.factorization 3) :
    (2 : ℚ) ≤ (1025 / 1024 : ℚ) * (1 + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ basePrimes n, (1 + ((p : ℚ) ^ 2)⁻¹)) *
      ∏ p ∈ simplePrimes n, (p : ℚ) * (p + 1) / (p ^ 2 + 1) := by
  have ha' : 10 ≤ n.factorization 2 := by
    simpa only [Nat.factorization_def _ Nat.prime_two] using ha
  have h2mem : 2 ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  have htwo : 1 + ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ (1025 / 1024 : ℚ) := by
    have h := ratio_exponent_le (n := n) (p := 2) (by decide) ha'
    norm_num at h
    exact h
  refine (unitary_abundance_exact hn h2mem h3).trans ?_
  apply mul_le_mul_of_nonneg_right
  · apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right htwo (by positivity)
    · exact Finset.prod_nonneg (fun _ _ => by positivity)
  · exact Finset.prod_nonneg (fun _ _ => by positivity)

theorem repeated_simple_card_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    (simplePrimes n).card + S.card ≤ padicValNat 2 n + 1 := by
  have hdisj : Disjoint (simplePrimes n) S := by
    apply Finset.disjoint_left.mpr
    intro p hp hps
    have he := (Finset.mem_filter.mp hp).2
    have hge := ((hS p hps).1.pow_dvd_iff_le_factorization hn.2.ne').mp (hS p hps).2.2
    omega
  have hsub : simplePrimes n ∪ S ⊆ n.primeFactors.filter (fun p => p ≠ 2) := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hpb, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpn, hp5⟩ := Finset.mem_filter.mp hpb
      exact Finset.mem_filter.mpr ⟨hpn, by omega⟩
    · obtain ⟨hpp, hp2, hpd⟩ := hS p hp
      have hd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpd
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hd, hn.2.ne'⟩, hp2⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hc
  exact hc.trans (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn)

theorem simple_card_plus_two_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hcard : 2 ≤ S.card) :
    (simplePrimes n).card + 2 ≤ padicValNat 2 n + 1 := by
  have h := repeated_simple_card_le hn S hS
  omega

end SparseAbundance

namespace SimpleSupport

/-- Rational upper bound obtained by charging every prime at least five at
the squared-prime baseline and multiplying by the correction for simple primes. -/
def scale (a e : ℕ) : ℚ := (1 + ((2:ℚ)^a)⁻¹) * (1 + ((3:ℚ)^e)⁻¹) * (11/10)

abbrev HeadCertificate (a e k t : ℕ) (X H : Finset ℕ) : Prop :=
  3 ≤ t ∧ H.card = k ∧ (∀ p ∈ H, 3 ≤ p ∧ p ≤ t) ∧
    (∀ j : Fin t, (j:ℕ).Prime → 5 ≤ (j:ℕ) → (j:ℕ) ∉ X → (j:ℕ) ∈ H) ∧
    scale a e * (∏ p ∈ H, gain p) < 2

theorem excludes_card {a e k t : ℕ} {X H T : Finset ℕ}
    (cert : HeadCertificate a e k t X H)
    (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hmiss : ∀ p ∈ T, p ∉ X)
    (hbalance : 2 ≤ scale a e * (∏ p ∈ T, gain p)) : k < T.card := by
  by_contra! hcard
  obtain ⟨ht0,hk,hsmall,hcover,hlt⟩ := cert
  have hprod := gain_product_le_head T H t ht0 (hk.symm ▸ hcard)
    (fun p hp => (by decide : 3 ≤ 5).trans (ht p hp).2) hsmall (by
      intro p hp hn
      by_contra! hp'
      exact hn (hcover ⟨p,hp'⟩ (ht p hp).1 (ht p hp).2 (hmiss p hp)))
  have hs : 0 ≤ scale a e := by unfold scale; positivity
  exact (not_lt_of_ge (hbalance.trans (mul_le_mul_of_nonneg_left hprod hs))) hlt

theorem small1 : HeadCertificate 1 2 0 5 ∅ ∅ := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem small2 : HeadCertificate 2 2 1 5 ∅ {5} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem small3 : HeadCertificate 3 2 2 7 ∅ {5,7} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem small4 : HeadCertificate 4 2 3 11 ∅ {5,7,11} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem small5 : HeadCertificate 5 2 4 13 ∅ {5,7,11,13} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem small6 : HeadCertificate 6 2 5 17 ∅ {5,7,11,13,17} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem twoNo5 : HeadCertificate 7 2 7 29 {5} {7,11,13,17,19,23,29} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem twoNo11or19 : HeadCertificate 7 2 7 31 {11,19} {5,7,13,17,23,29,31} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem twoFourMissing : HeadCertificate 7 2 7 41 {17,19,23,29} {5,7,11,13,31,37,41} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem threeNo5 : HeadCertificate 8 3 8 31 {5} {7,11,13,17,19,23,29,31} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem threeNo11 : HeadCertificate 8 3 8 31 {11} {5,7,13,17,19,23,29,31} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem threeNo17 : HeadCertificate 8 3 8 31 {17} {5,7,11,13,19,23,29,31} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem fourUnrestricted : HeadCertificate 8 4 8 29 ∅ {5,7,11,13,17,19,23,29} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem threeSmallA : HeadCertificate 7 3 7 23 ∅ {5,7,11,13,17,19,23} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

end SimpleSupport

namespace SimpleSupport

theorem three_from_five_seventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 3 ≤ 2) (h5 : n.factorization 5 = 1) (h17 : n.factorization 17 = 1) : False := by
  have hsub : ({5, 17} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h5]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h17]; decide)
  have hb := UnitaryParityBudget.odd_charge_le hn Nat.prime_three (by decide) {5, 17} hsub
    (fun p => if p = 17 then 2 else 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [h5]; decide
    · rw [h17]; decide)
  have total : (∑ p ∈ ({5, 17} : Finset ℕ), if p = 17 then 2 else 1) = 3 := by decide
  rw [total] at hb
  omega

theorem three_from_five_eleven_twenty_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 3 ≤ 2) (h5 : n.factorization 5 = 1) (h11 : n.factorization 11 = 1) (h23 : n.factorization 23 = 1) : False := by
  have hsub : ({5, 11, 23} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h5]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h11]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h23]; decide)
  have hb := UnitaryParityBudget.odd_charge_le hn Nat.prime_three (by decide) {5, 11, 23} hsub
    (fun _ => 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [h5]; decide
    · rw [h11]; decide
    · rw [h23]; decide)
  have total : (∑ p ∈ ({5, 11, 23} : Finset ℕ), (1 : ℕ)) = 3 := by decide
  rw [total] at hb
  omega

theorem five_from_three_nineteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 5 ≤ 1) (h3 : n.factorization 3 = 2) (h19 : n.factorization 19 = 1) : False := by
  have hsub : ({3, 19} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h3]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h19]; decide)
  have hb := UnitaryParityBudget.odd_charge_le hn Nat.prime_five (by decide) {3, 19} hsub
    (fun _ => 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [h3]; decide
    · rw [h19]; decide)
  have total : (∑ p ∈ ({3, 19} : Finset ℕ), (1 : ℕ)) = 2 := by decide
  rw [total] at hb
  omega

theorem five_from_three_twenty_nine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 5 ≤ 1) (h3 : n.factorization 3 = 2) (h29 : n.factorization 29 = 1) : False := by
  have hsub : ({3, 29} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h3]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h29]; decide)
  have hb := UnitaryParityBudget.odd_charge_le hn Nat.prime_five (by decide) {3, 29} hsub
    (fun _ => 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [h3]; decide
    · rw [h29]; decide)
  have total : (∑ p ∈ ({3, 29} : Finset ℕ), (1 : ℕ)) = 2 := by decide
  rw [total] at hb
  omega

theorem four_from_five_eleven_seventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hc : n.factorization 3 ≤ 3) (h5 : n.factorization 5 = 1) (h11 : n.factorization 11 = 1) (h17 : n.factorization 17 = 1) : False := by
  have hsub : ({5, 11, 17} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h5]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h11]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h17]; decide)
  have hb := UnitaryParityBudget.odd_charge_le hn Nat.prime_three (by decide) {5, 11, 17} hsub
    (fun p => if p = 17 then 2 else 1) (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [h5]; decide
    · rw [h11]; decide
    · rw [h17]; decide)
  have total : (∑ p ∈ ({5, 11, 17} : Finset ℕ), if p = 17 then 2 else 1) = 4 := by decide
  rw [total] at hb
  omega

end SimpleSupport

namespace SimpleSupport

/-- When 3 has exponent two, the factor 3²+1 consumes one factor of 5.
If 5 is simple, neither 19 nor 29 can then be simple. The factor 5+1
also limits how many of 11, 17, and 23 can be simple. -/
theorem eight_at_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hexp : ∀ p ∈ T, n.factorization p = 1) (h3 : n.factorization 3 = 2)
    (hb : 2 ≤ scale 7 2 * (∏ p ∈ T, gain p)) : 8 ≤ T.card := by
  by_cases h5 : n.factorization 5 = 1
  · have h19 : n.factorization 19 ≠ 1 := fun h =>
      five_from_three_nineteen hn h5.le h3 h
    by_cases h11 : n.factorization 11 = 1
    · apply excludes_card twoFourMissing ht _ hb
      intro p hp hbad
      have e := hexp p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hbad
      rcases hbad with rfl | rfl | rfl | rfl
      · exact three_from_five_seventeen hn h3.le h5 e
      · exact h19 e
      · exact three_from_five_eleven_twenty_three hn h3.le h5 h11 e
      · exact five_from_three_twenty_nine hn h5.le h3 e
    · apply excludes_card twoNo11or19 ht _ hb
      intro p hp hbad
      have e := hexp p hp
      rcases Finset.mem_insert.mp hbad with rfl | h
      · exact h11 e
      · obtain rfl := Finset.mem_singleton.mp h
        exact h19 e
  · apply excludes_card twoNo5 ht _ hb
    intro p hp hbad
    obtain rfl := Finset.mem_singleton.mp hbad
    exact h5 (hexp _ hp)

/-- At exponent three, the three candidate factors at 5, 11, and 17
cannot coexist as simple components: their total incoming valuation is four. -/
theorem nine_at_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hexp : ∀ p ∈ T, n.factorization p = 1) (h3 : n.factorization 3 = 3)
    (hb : 2 ≤ scale 8 3 * (∏ p ∈ T, gain p)) : 9 ≤ T.card := by
  have avoid (q : ℕ) (hq : n.factorization q ≠ 1) :
      ∀ p ∈ T, p ∉ ({q} : Finset ℕ) := by
    intro p hp hs
    obtain rfl := Finset.mem_singleton.mp hs
    exact hq (hexp _ hp)
  by_cases h5 : n.factorization 5 = 1
  · by_cases h11 : n.factorization 11 = 1
    · exact excludes_card threeNo17 ht
        (avoid 17 fun h => four_from_five_eleven_seventeen hn h3.le h5 h11 h) hb
    · exact excludes_card threeNo11 ht (avoid 11 h11) hb
  · exact excludes_card threeNo5 ht (avoid 5 h5) hb

end SimpleSupport

namespace SimpleSupport

theorem simple_class (n : ℕ) :
    ∀ p ∈ SparseAbundance.simplePrimes n, p.Prime ∧ 5 ≤ p := by
  intro p hp
  obtain ⟨hb, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpn, hp5⟩ := Finset.mem_filter.mp hb
  exact ⟨Nat.prime_of_mem_primeFactors hpn, hp5⟩

theorem simple_exp (n : ℕ) :
    ∀ p ∈ SparseAbundance.simplePrimes n, n.factorization p = 1 := by
  intro p hp
  exact (Finset.mem_filter.mp hp).2

theorem scaled_balance {n a e : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2mem : 2 ∈ n.primeFactors) (ha : a ≤ n.factorization 2)
    (he : e ≤ n.factorization 3) (h3 : 2 ≤ n.factorization 3) :
    (2 : ℚ) ≤ scale a e * (∏ p ∈ SparseAbundance.simplePrimes n, gain p) := by
  have hbase : (∏ p ∈ SparseAbundance.basePrimes n, (1 + ((p : ℚ)^2)⁻¹)) ≤
      (11 / 10 : ℚ) := by
    have h := UnitaryBaseline.prime_baseline_bound (SparseAbundance.basePrimes n) (by
      intro p hp
      obtain ⟨hpn, hp5⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hpn, hp5⟩)
    have h' : (∏ p ∈ SparseAbundance.basePrimes n, (1 + ((p : ℚ)^2)⁻¹)) ≤
        (549 / 500 : ℚ) := by
      simpa only [UnitaryBaseline.baseline, one_div] using h
    exact h'.trans (by norm_num)
  have htwo : 1 + ((2 : ℚ)^n.factorization 2)⁻¹ ≤ 1 + ((2 : ℚ)^a)⁻¹ :=
    UnitaryParityBudget.ratio_exponent_le (by decide) ha
  have hthree : 1 + ((3 : ℚ)^n.factorization 3)⁻¹ ≤ 1 + ((3 : ℚ)^e)⁻¹ :=
    UnitaryParityBudget.ratio_exponent_le (by decide) he
  have hscale : (1 + ((2 : ℚ)^n.factorization 2)⁻¹) *
      (1 + ((3 : ℚ)^n.factorization 3)⁻¹) *
      (∏ p ∈ SparseAbundance.basePrimes n, (1 + ((p : ℚ)^2)⁻¹)) ≤ scale a e := by
    exact mul_le_mul (mul_le_mul htwo hthree (by positivity) (by positivity)) hbase
      (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hgain : 0 ≤ ∏ p ∈ SparseAbundance.simplePrimes n, gain p :=
    Finset.prod_nonneg (fun _ _ => by unfold gain; positivity)
  have h := mul_le_mul_of_nonneg_right hscale hgain
  exact (SparseAbundance.unitary_abundance_exact hn h2mem h3).trans (by
    simpa only [gain, mul_assoc] using h)

theorem seven_le_two_exp {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 2 ≤ n.factorization 3) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hcard : 2 ≤ S.card) :
    7 ≤ n.factorization 2 := by
  have hc := SparseAbundance.simple_card_plus_two_le hn S hS hcard
  rw [← Nat.factorization_def n Nat.prime_two] at hc
  have h2pos : 1 ≤ n.factorization 2 := by omega
  have h2mem : 2 ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  have hb (a : ℕ) (ha : a ≤ n.factorization 2) :
      (2 : ℚ) ≤ scale a 2 * (∏ p ∈ SparseAbundance.simplePrimes n, gain p) :=
    scaled_balance hn h2mem ha h3 h3
  by_contra hlt
  have hcases : n.factorization 2 = 1 ∨ n.factorization 2 = 2 ∨
      n.factorization 2 = 3 ∨ n.factorization 2 = 4 ∨
      n.factorization 2 = 5 ∨ n.factorization 2 = 6 := by omega
  rcases hcases with ha | ha | ha | ha | ha | ha
  · have h := excludes_card small1 (simple_class n) (by simp) (hb 1 (by omega))
    omega
  · have h := excludes_card small2 (simple_class n) (by simp) (hb 2 (by omega))
    omega
  · have h := excludes_card small3 (simple_class n) (by simp) (hb 3 (by omega))
    omega
  · have h := excludes_card small4 (simple_class n) (by simp) (hb 4 (by omega))
    omega
  · have h := excludes_card small5 (simple_class n) (by simp) (hb 5 (by omega))
    omega
  · have h := excludes_card small6 (simple_class n) (by simp) (hb 6 (by omega))
    omega

end SimpleSupport

namespace SimpleSupport

/-- A unitary perfect number with at least two repeated odd prime divisors,
including 3, needs eight simple odd primes when 3 occurs twice, and nine
when 3 occurs at least three times. -/
theorem simple_prime_counts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 2 ≤ n.factorization 3) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hcard : 2 ≤ S.card) :
    (n.factorization 3 = 2 → 8 ≤ (SparseAbundance.simplePrimes n).card) ∧
    (3 ≤ n.factorization 3 → 9 ≤ (SparseAbundance.simplePrimes n).card) := by
  have ha := seven_le_two_exp hn h3 S hS hcard
  have h2 : 2 ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  have balance := fun {a e : ℕ} (ha' : a ≤ n.factorization 2) (he' : e ≤ n.factorization 3) =>
    scaled_balance hn h2 ha' he' h3
  constructor
  · intro he
    exact eight_at_two hn (simple_class n) (simple_exp n) he (balance ha h3)
  · intro he
    have ha8 : 8 ≤ n.factorization 2 := by
      by_contra! ha8
      have hsmall := excludes_card threeSmallA (simple_class n) (by simp) (balance ha he)
      have hcard' := SparseAbundance.simple_card_plus_two_le hn S hS hcard
      rw [← Nat.factorization_def n Nat.prime_two] at hcard'
      omega
    by_cases h3eq : n.factorization 3 = 3
    · exact nine_at_three hn (simple_class n) (simple_exp n) h3eq (balance ha8 he)
    · exact excludes_card fourUnrestricted (simple_class n) (by simp)
        (balance ha8 (by omega : 4 ≤ n.factorization 3))

end SimpleSupport

namespace SimpleSupport

/-- The simple components at 5 and 11 use the entire 3-adic capacity. -/
theorem no_third_three_component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 ≤ 2) (h5 : n.factorization 5 = 1)
    (h11 : n.factorization 11 = 1) (hp : p ∈ n.primeFactors)
    (hp5 : p ≠ 5) (hp11 : p ≠ 11) : ¬ 3 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hsub : ({5, 11, p} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h5]; decide)
    · exact Finsupp.mem_support_iff.mpr (by rw [h11]; decide)
    · exact hp
  have hb := UnitaryParityBudget.odd_charge_le hn Nat.prime_three (by decide)
    {5, 11, p} hsub (fun _ => 1) (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · rw [h5]; decide
      · rw [h11]; decide
      · simpa using hd)
  simp [Ne.symm hp5, Ne.symm hp11] at hb
  omega

/-- This includes absent primes, whose factorization exponent is zero. -/
theorem other_two_mod_three_even {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 ≤ 2) (h5 : n.factorization 5 = 1)
    (h11 : n.factorization 11 = 1) (hp5 : p ≠ 5) (hp11 : p ≠ 11)
    (hp3 : 3 ∣ p + 1) : Even (n.factorization p) := by
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have he0 : n.factorization p ≠ 0 := by rcases ho with ⟨k, hk⟩; omega
  have hp : p ∈ n.primeFactors := Finsupp.mem_support_iff.mpr he0
  apply no_third_three_component hn h3 h5 h11 hp hp5 hp11
  exact hp3.trans (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow p 1)

theorem seed_even_of_five_eleven {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 ≤ 2) (h5 : n.factorization 5 = 1)
    (h11 : n.factorization 11 = 1) : Even (n.factorization 2) :=
  other_two_mod_three_even hn h3 h5 h11 (by decide) (by decide) (by decide)

/-- The component 3²+1 already uses the sole factor 5. -/
theorem no_second_five_component {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 2) (h5 : n.factorization 5 ≤ 1)
    (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) : ¬ 5 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hsub : ({3, p} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Finsupp.mem_support_iff.mpr (by rw [h3]; decide)
    · exact hp
  have hb := UnitaryParityBudget.odd_charge_le hn Nat.prime_five (by decide)
    {3, p} hsub (fun _ => 1) (by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · rw [h3]; decide
      · simpa using hd)
  simp [Ne.symm hp3] at hb
  omega

theorem seventeen_twenty_three_fourth {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 2) (h5 : n.factorization 5 = 1)
    (h11 : n.factorization 11 = 1) (hp : p = 17 ∨ p = 23)
    (hpn : p ∈ n.primeFactors) : 4 ≤ n.factorization p := by
  have he : Even (n.factorization p) := other_two_mod_three_even hn h3.le h5 h11
    (by rcases hp with rfl | rfl <;> decide)
    (by rcases hp with rfl | rfl <;> decide)
    (by rcases hp with rfl | rfl <;> decide)
  have he0 : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpn
  have he2 : n.factorization p ≠ 2 := by
    intro he2
    apply no_second_five_component hn h3 h5.le hpn
      (by rcases hp with rfl | rfl <;> decide)
    rw [he2]
    rcases hp with rfl | rfl <;> decide
  have hev := Nat.even_iff.mp he
  omega

theorem nineteen_twenty_nine_not_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 2) (h5 : n.factorization 5 = 1)
    (hp : p = 19 ∨ p = 29) : n.factorization p ≠ 1 := by
  intro he
  have hpn : p ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [he]; decide)
  apply no_second_five_component hn h3 h5.le hpn
    (by rcases hp with rfl | rfl <;> decide)
  rw [he]
  rcases hp with rfl | rfl <;> decide

theorem seed_ge_ten_of_eight_simple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 2) (h5 : n.factorization 5 = 1)
    (h11 : n.factorization 11 = 1)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hS2 : 2 ≤ S.card) (hT : 8 ≤ (SparseAbundance.simplePrimes n).card) :
    10 ≤ n.factorization 2 := by
  have hc := SparseAbundance.simple_card_plus_two_le hn S hS hS2
  have hv : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have he := Nat.even_iff.mp (seed_even_of_five_eleven hn h3.le h5 h11)
  omega

theorem refined_eight_numeric :
    (1025 / 1024 : ℚ) * (10 / 9) * (549 / 500) *
      (∏ p ∈ ({5, 7, 11, 13, 31, 37, 43, 61} : Finset ℕ), gain p) *
      ((1 + 1 / (17 : ℚ)^4) / (1 + 1 / (17 : ℚ)^2)) *
      ((1 + 1 / (23 : ℚ)^4) / (1 + 1 / (23 : ℚ)^2)) < 2 := by
  norm_num [gain]

end SimpleSupport

namespace SparseAbundance

open UnitaryParityBudget

theorem large_ratio_fourth_bound {n : ℕ}
    (h17 : 17 ∈ n.primeFactors → 4 ≤ n.factorization 17)
    (h23 : 23 ∈ n.primeFactors → 4 ≤ n.factorization 23) :
    (∏ p ∈ basePrimes n, ratio n p) ≤ (549 / 500 : ℚ) *
      ((1 + 1 / (17 : ℚ)^4) / (1 + 1 / (17 : ℚ)^2)) *
      ((1 + 1 / (23 : ℚ)^4) / (1 + 1 / (23 : ℚ)^2)) *
      ∏ p ∈ simplePrimes n, (p : ℚ) * (p + 1) / (p^2 + 1) := by
  let w (p : ℕ) : ℚ := if p = 17 ∨ p = 23 then 1 + ((p : ℚ)^4)⁻¹
    else 1 + ((p : ℚ)^2)⁻¹
  let b (p : ℕ) : ℚ := 1 + ((p : ℚ)^2)⁻¹
  let c17 : ℚ := (1 + 1 / (17 : ℚ)^4) / (1 + 1 / (17 : ℚ)^2)
  let c23 : ℚ := (1 + 1 / (23 : ℚ)^4) / (1 + 1 / (23 : ℚ)^2)
  let P : Finset ℕ := insert 17 (insert 23 (basePrimes n))
  have hw (p : ℕ) : 1 ≤ w p := by
    dsimp [w]
    split_ifs <;> exact le_add_of_nonneg_right (by positivity)
  have hpoint (p : ℕ) (hp : p ∈ basePrimes n) :
      ratio n p ≤ w p *
        (if n.factorization p = 1 then (p : ℚ)*(p+1)/(p^2+1) else 1) := by
    obtain ⟨hpn, hp5⟩ := Finset.mem_filter.mp hp
    by_cases he : n.factorization p = 1
    · have hp17 : p ≠ 17 := by intro h; subst p; have := h17 hpn; omega
      have hp23 : p ≠ 23 := by intro h; subst p; have := h23 hpn; omega
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
      simp only [w, hp17, hp23, or_self, if_false, ratio, he, pow_one, if_pos]
      apply le_of_eq
      field_simp
    · rw [if_neg he, mul_one]
      dsimp [w]
      split_ifs with hspecial
      · rcases hspecial with rfl | rfl
        · exact ratio_exponent_le (by decide) (h17 hpn)
        · exact ratio_exponent_le (by decide) (h23 hpn)
      · have hpos : 0 < n.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpn)
        exact ratio_exponent_le (by omega) (by omega)
  have hprod : (∏ p ∈ basePrimes n, ratio n p) ≤
      (∏ p ∈ basePrimes n, w p) *
        ∏ p ∈ simplePrimes n, (p : ℚ)*(p+1)/(p^2+1) := by
    have h := Finset.prod_le_prod (fun p (_ : p ∈ basePrimes n) =>
      show 0 ≤ ratio n p by unfold ratio; positivity) hpoint
    rw [Finset.prod_mul_distrib, ← Finset.prod_filter] at h
    exact h
  have hsub : basePrimes n ⊆ P := by intro p hp; simp [P, hp]
  have h17P : 17 ∈ P := by simp [P]
  have h23P : 23 ∈ P := by simp [P]
  have hfactor (p : ℕ) :
      w p = b p * (if p = 17 then c17 else 1) * (if p = 23 then c23 else 1) := by
    by_cases hp17 : p = 17
    · subst p; norm_num [w, b, c17, c23]
    · by_cases hp23 : p = 23
      · subst p; norm_num [w, b, c17, c23]
      · simp [w, b, hp17, hp23]
  have hPprod : (∏ p ∈ P, w p) = (∏ p ∈ P, b p) * c17 * c23 := by
    simp only [hfactor, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_eq', h17P, h23P, if_true]
  have hbase : (∏ p ∈ P, b p) ≤ (549 / 500 : ℚ) := by
    suffices h : ∀ p ∈ P, p.Prime ∧ 5 ≤ p by
      simpa only [b, UnitaryBaseline.baseline, one_div] using UnitaryBaseline.prime_baseline_bound P h
    intro p hp
    simp only [P, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · norm_num
    · norm_num
    · obtain ⟨hpn, hp5⟩ := Finset.mem_filter.mp hp
      exact ⟨Nat.prime_of_mem_primeFactors hpn, hp5⟩
  have hbound : (∏ p ∈ basePrimes n, w p) ≤ (549 / 500 : ℚ) * c17 * c23 := by
    calc
      _ ≤ ∏ p ∈ P, w p := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun p _ => zero_le_one.trans (hw p)) (fun p _ _ => hw p)
      _ = (∏ p ∈ P, b p) * c17 * c23 := hPprod
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbase (by dsimp [c17]; positivity))
        (by dsimp [c23]; positivity)
  exact hprod.trans (mul_le_mul_of_nonneg_right hbound
    (Finset.prod_nonneg fun _ _ => by positivity))

theorem abundance_fourth_17_23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2mem : 2 ∈ n.primeFactors) (ha : 10 ≤ n.factorization 2)
    (h3 : n.factorization 3 = 2)
    (h17 : 17 ∈ n.primeFactors → 4 ≤ n.factorization 17)
    (h23 : 23 ∈ n.primeFactors → 4 ≤ n.factorization 23) :
    (2 : ℚ) ≤ (1025 / 1024 : ℚ) * (10 / 9) * (549 / 500) *
      ((1 + 1 / (17 : ℚ)^4) / (1 + 1 / (17 : ℚ)^2)) *
      ((1 + 1 / (23 : ℚ)^4) / (1 + 1 / (23 : ℚ)^2)) *
      ∏ p ∈ simplePrimes n, (p : ℚ) * (p + 1) / (p^2 + 1) := by
  have h3mem : 3 ∈ n.primeFactors :=
    Finsupp.mem_support_iff.mpr (by omega : n.factorization 3 ≠ 0)
  have hK : ({2, 3} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h2mem
    · exact h3mem
  have hbase : basePrimes n = n.primeFactors \ {2, 3} := by
    ext p
    simp only [basePrimes, Finset.mem_filter, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hp, hp5⟩
      exact ⟨hp, by omega, by omega⟩
    · rintro ⟨hp, hp2, hp3⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hp4 : p ≠ 4 := by rintro rfl; norm_num at hprime
      have := hprime.two_le
      exact ⟨hp, by omega⟩
  have hsplit : (∏ p ∈ n.primeFactors, ratio n p) =
      ratio n 2 * ratio n 3 * ∏ p ∈ basePrimes n, ratio n p := by
    rw [hbase]
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (Finset.prod_sdiff (f := ratio n) hK).symm
  have htwo : ratio n 2 ≤ (1025 / 1024 : ℚ) := by
    have h := ratio_exponent_le (n := n) (p := 2) (by decide) ha
    norm_num at h
    exact h
  have hthree : ratio n 3 = (10 / 9 : ℚ) := by norm_num [ratio, h3]
  have hlarge := large_ratio_fourth_bound h17 h23
  have hnonneg : 0 ≤ ∏ p ∈ basePrimes n, ratio n p :=
    Finset.prod_nonneg fun _ _ => by unfold ratio; positivity
  have h := mul_le_mul (mul_le_mul_of_nonneg_right htwo
    (show (0 : ℚ) ≤ 10 / 9 by norm_num)) hlarge hnonneg (by norm_num)
  rw [← hthree, ← hsplit, ratio_product hn] at h
  simpa only [hthree, mul_assoc] using h

end SparseAbundance

namespace SimpleSupport

/-- Eight simple primes cannot sustain the abundance balance when five is absent. -/
theorem twoNo5Eight : HeadCertificate 7 2 8 31 {5} {7,11,13,17,19,23,29,31} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

/-- The analogous eight-prime obstruction when eleven, seventeen, nineteen and
 twenty-nine are all absent. -/
theorem twoFourMissingEight :
    HeadCertificate 7 2 8 43 {11,17,19,29} {5,7,13,23,31,37,41,43} := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  norm_num [scale, gain, Finset.prod_insert]

theorem eight_no_five_bound (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hc : T.card ≤ 8) (h5 : 5 ∉ T) :
    scale 7 2 * (∏ p ∈ T, gain p) < 2 := by
  by_contra! hb
  have h := excludes_card twoNo5Eight ht (by
    intro p hp
    simp only [Finset.mem_singleton]
    intro he
    subst p
    exact h5 hp) hb
  omega

theorem eight_four_missing_bound (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hc : T.card ≤ 8)
    (h11 : 11 ∉ T) (h17 : 17 ∉ T) (h19 : 19 ∉ T) (h29 : 29 ∉ T) :
    scale 7 2 * (∏ p ∈ T, gain p) < 2 := by
  by_contra! hb
  have h := excludes_card twoFourMissingEight ht (by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun he => h11 (he ▸ hp), fun he => h17 (he ▸ hp),
      fun he => h19 (he ▸ hp), fun he => h29 (he ▸ hp)⟩) hb
  omega

/-- The first eight eligible primes under the residue and nineteen exclusions
 majorize an arbitrary finite simple-prime set of size at most eight. -/
theorem restricted_eight_gain_bound (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hc : T.card ≤ 8)
    (hmod : ∀ p ∈ T, p % 3 = 2 → p = 5 ∨ p = 11) (h19 : 19 ∉ T) :
    (∏ p ∈ T, gain p) ≤ ∏ p ∈ ({5,7,11,13,31,37,43,61} : Finset ℕ), gain p := by
  have hcover : ∀ j : Fin 61, (j : ℕ).Prime → 5 ≤ (j : ℕ) →
      ((j : ℕ) % 3 = 2 → (j : ℕ) = 5 ∨ (j : ℕ) = 11) → (j : ℕ) ≠ 19 →
      (j : ℕ) ∈ ({5,7,11,13,31,37,43,61} : Finset ℕ) := by decide
  apply gain_product_le_head T _ 61 (by decide) (by simpa using hc)
    (fun p hp => (by decide : 3 ≤ 5).trans (ht p hp).2) (by decide)
  intro p hp hn
  by_contra! hlt
  exact hn (hcover ⟨p, hlt⟩ (ht p hp).1 (ht p hp).2 (hmod p hp)
    (fun he => h19 (he ▸ hp)))

theorem restricted_eight_corrected_bound (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) (hc : T.card ≤ 8)
    (hmod : ∀ p ∈ T, p % 3 = 2 → p = 5 ∨ p = 11) (h19 : 19 ∉ T) :
    ((1025 / 1024 : ℚ) * (10 / 9) * (549 / 500) *
      ((1 + 1 / (17 : ℚ)^4) / (1 + 1 / (17 : ℚ)^2)) *
      ((1 + 1 / (23 : ℚ)^4) / (1 + 1 / (23 : ℚ)^2))) *
      (∏ p ∈ T, gain p) < 2 := by
  have h := restricted_eight_gain_bound T ht hc hmod h19
  have hscale : 0 ≤ ((1025 / 1024 : ℚ) * (10 / 9) * (549 / 500) *
      ((1 + 1 / (17 : ℚ)^4) / (1 + 1 / (17 : ℚ)^2)) *
      ((1 + 1 / (23 : ℚ)^4) / (1 + 1 / (23 : ℚ)^2))) := by norm_num
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hscale)
  norm_num [gain, Finset.prod_insert]

end SimpleSupport

namespace SimpleSupport

/-- If 3 and another odd prime occur at least twice in a unitary perfect
number, at least nine distinct primes at least 5 occur exactly once. -/
theorem nine_simple_of_repeated_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 2 ≤ n.factorization 3) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hcard : 2 ≤ S.card) :
    9 ≤ (SparseAbundance.simplePrimes n).card := by
  have counts := simple_prime_counts hn h3 S hS hcard
  by_cases he : n.factorization 3 = 2
  · by_contra! hc
    have h8 : (SparseAbundance.simplePrimes n).card ≤ 8 := by omega
    have ha := seven_le_two_exp hn h3 S hS hcard
    have h2 : 2 ∈ n.primeFactors :=
      Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
    have balance := scaled_balance hn h2 ha h3 h3
    have ht := simple_class n
    have hexp := simple_exp n
    by_cases h5 : n.factorization 5 = 1
    · have h19 : 19 ∉ SparseAbundance.simplePrimes n :=
        fun h => five_from_three_nineteen hn h5.le he (hexp _ h)
      by_cases h11 : n.factorization 11 = 1
      · have ha10 := seed_ge_ten_of_eight_simple hn he h5 h11 S hS hcard (counts.1 he)
        have hab := SparseAbundance.abundance_fourth_17_23 hn h2 ha10 he
          (seventeen_twenty_three_fourth hn he h5 h11 (Or.inl rfl))
          (seventeen_twenty_three_fourth hn he h5 h11 (Or.inr rfl))
        have hmod (p) (hp : p ∈ SparseAbundance.simplePrimes n) (hr : p % 3 = 2) :
            p = 5 ∨ p = 11 := by
          by_contra! hne
          have hd : 3 ∣ p + 1 := by omega
          have ev := Nat.even_iff.mp (other_two_mod_three_even hn he.le h5 h11 hne.1 hne.2 hd)
          rw [hexp p hp] at ev
          exact (by decide : (1 : ℕ) % 2 ≠ 0) ev
        have upper := restricted_eight_corrected_bound _ ht h8 hmod h19
        exact (not_lt_of_ge (by simpa only [gain] using hab)) upper
      · have upper := eight_four_missing_bound _ ht h8
          (fun h => h11 (hexp _ h))
          (fun h => three_from_five_seventeen hn he.le h5 (hexp _ h))
          h19 (fun h => five_from_three_twenty_nine hn h5.le he (hexp _ h))
        exact (not_lt_of_ge balance) upper
    · exact (not_lt_of_ge balance) (eight_no_five_bound _ ht h8 (fun h => h5 (hexp _ h)))
  · exact counts.2 (by omega)

/-- With two repeated odd primes and nine simple odd primes, the unitary
2-adic component budget forces at least ten factors of 2. -/
theorem ten_le_two_exp_of_repeated_three {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 2 ≤ n.factorization 3) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hcard : 2 ≤ S.card) :
    10 ≤ padicValNat 2 n := by
  have nine := nine_simple_of_repeated_three hn h3 S hS hcard
  have budget := SparseAbundance.simple_card_plus_two_le hn S hS hcard
  omega

end SimpleSupport
