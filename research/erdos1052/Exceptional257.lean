import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# Factors 19 and 37 in the exceptional 257 branch

Suppose 257 is the only repeated odd prime of a unitary perfect number n.
If 5 and 7 divide n and the exponent of two is eight modulo sixteen,
then at least one of 19 and 37 is absent.

When both divide n, the five simple primes 3, 5, 7, 19 and 37 leave an
abundancy ratio of 259/256. Splitting according to whether 127 divides n
gives lower bounds for the suppliers of 7 and 37. The registered product
bound then forces the exponent of two below 24. The only remaining value,
eight, contradicts the binary valuation of the five simple components
together with the component at 257.

The registered unitary product identity and path-weight theorem are due to
@adammcarter. The terminal-product estimates use the work of @Pixelstorm44
in PR #44047. The final binary valuation argument uses the exhaustion lemma
from @RubberDuckDebug316's PR #45724. Sources are identified at the
corresponding proofs below.
-/

namespace ExceptionalFiveBranch
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

theorem ratio_product_explicit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn.2.ne'
  have hquot (p : ℕ) (hp : p ∈ n.primeFactors) :
      1 + ((p : ℚ) ^ n.factorization p)⁻¹ =
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
    have hpos : 0 < (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    field_simp
    ring
  rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
  have hpos : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  field_simp


theorem simple_subset_ratio_le_two {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ n.primeFactors)
    (hsimple : ∀ p ∈ U, n.factorization p = 1) :
    (∏ p ∈ U, (1 + (p : ℚ)⁻¹)) ≤ 2 := by
  rw [← ratio_product_explicit hn]
  have heq : (∏ p ∈ U, (1 + (p : ℚ)⁻¹)) =
      ∏ p ∈ U, (1 + ((p : ℚ)^n.factorization p)⁻¹) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [hsimple p hp, pow_one]
  rw [heq]
  exact Finset.prod_le_prod_of_subset_of_one_le hU (fun _ _ => by positivity)
    (fun _ _ _ => by exact le_add_of_nonneg_right (by positivity))

theorem chain_ratio : (∏ p ∈ ({3,5,7,19,37} : Finset ℕ),
    (1 + (p : ℚ)⁻¹)) = 512 / 259 := by norm_num

theorem small_extra_cutoff {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hbase : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = 1)
    (hnew : p ∉ ({3,5,7,19,37} : Finset ℕ)) : 86 ≤ p := by
  have hbase_mem : ({3,5,7,19,37} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    exact Finsupp.mem_support_iff.mpr (by rw [hbase q hq]; decide)
  have h := simple_subset_ratio_le_two hn (insert p {3,5,7,19,37})
    (Finset.insert_subset hp hbase_mem) (by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact he
      · exact hbase q hq)
  rw [Finset.prod_insert hnew, chain_ratio] at h
  have hpos : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hmul := (mul_le_mul_of_nonneg_right h hpos.le)
  field_simp at hmul
  have hbound : (85 : ℚ) < p := by nlinarith
  exact_mod_cast hbound

theorem chain_must_break {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hbase : ∀ q ∈ ({3,5,7} : Finset ℕ), n.factorization q = 1) :
    n.factorization 19 ≠ 1 ∨ n.factorization 37 ≠ 1 ∨ n.factorization 73 ≠ 1 := by
  by_contra h
  push Not at h
  have hbase' : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q = 1 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact hbase _ (by simp)
    · exact hbase _ (by simp)
    · exact hbase _ (by simp)
    · exact h.1
    · exact h.2.1
  have hp : 73 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [h.2.2]; decide)
  have := small_extra_cutoff hn hbase' hp h.2.2 (by decide)
  omega

theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : 1 + p ^ n.factorization p ∣ 2*n := by
  rw [← prod_eq_two_mul hn]
  exact Finset.dvd_prod_of_mem _ hp

theorem simple_successor_mem {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ p+1) : q ∈ n.primeFactors := by
  have hc : p+1 ∣ 2*n := by simpa [he, Nat.add_comm] using component_dvd hn hp
  have hqn : q ∣ n := (hq.dvd_mul.mp (hd.trans hc)).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  exact Nat.mem_primeFactors.mpr ⟨hq,hqn,hn.2.ne'⟩

theorem simple_square_not_dvd {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (he : n.factorization q = 1) : ¬q^2 ∣ 2*n := by
  intro h
  have hc : (q^2).Coprime 2 := ((hq.odd_of_ne_two hq2).coprime_two_right).pow_left 2
  have hqn := hc.dvd_of_dvd_mul_left h
  have hb := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp hqn
  omega

theorem simple_incoming_unique {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors)
    (hep : n.factorization p = 1) (her : n.factorization r = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (heq : n.factorization q = 1)
    (hqp : q ∣ p+1) (hqr : q ∣ r+1) : p=r := by
  by_contra hne
  have hd := Finset.prod_dvd_prod_of_subset ({p,r} : Finset ℕ) n.primeFactors
    (fun x => 1+x^n.factorization x) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hr)
  rw [Finset.prod_pair hne, hep, her, pow_one, pow_one, prod_eq_two_mul hn] at hd
  have hsq : q^2 ∣ (1+p)*(1+r) := by
    simpa [pow_two, Nat.add_comm] using Nat.mul_dvd_mul hqp hqr
  exact simple_square_not_dvd hn hq hq2 heq (hsq.trans hd)

theorem simple_mod_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (he3 : n.factorization 3 = 1) (he5 : n.factorization 5 = 1)
    (hp : p ∈ n.primeFactors) (he : n.factorization p = 1)
    (hp3 : p ≠ 3) (hp5 : p ≠ 5) : p % 3 = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hnot0 : p % 3 ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  by_contra hmod
  have hrem : p % 3 = 2 := by omega
  have hp5mem : 5 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [he5]; decide)
  have heq := simple_incoming_unique hn hp hp5mem he he5 Nat.prime_three
    (by decide) he3 (by omega : 3 ∣ p+1) (by decide : 3 ∣ 5+1)
  exact hp5 heq

theorem simple_of_unique_repeated {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=z)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpz : p ≠ z) : n.factorization p = 1 := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  by_contra h
  have hsquare := (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (k := 2) hn.2.ne'
  exact hpz ((hs p).mp ⟨Nat.prime_of_mem_primeFactors hp,hp2,hsquare.mpr (by omega)⟩)

/-- Finite sieve in the multiplier of37; only eight small-prime divisibility tests. -/
theorem source37_small_list {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1)
    (hd : 37 ∣ p+1) (h5 : ¬5 ∣ p+1) (hb : p < 8287) :
    p ∈ ({73,1627,2293,3181,3847,4513,4957,5623,6067,6733,7177,7621} : Finset ℕ) := by
  have cert : ∀ k : Fin 224, let p := 37*k.val-1
      (∀ q ∈ ({2,5,7,11,17,19,31,41} : Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → ¬5∣p+1 →
      p ∈ ({73,1627,2293,3181,3847,4513,4957,5623,6067,6733,7177,7621} : Finset ℕ) := by
    decide +kernel
  obtain ⟨k,hk⟩ := hd
  have hkb : k < 224 := by omega
  have heq : p = 37*k-1 := by omega
  have hfilter : ∀ q ∈ ({2,5,7,11,17,19,31,41} : Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hd => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hd))
  have h := cert ⟨k,hkb⟩
  simpa only [← heq] using h (by simpa only [← heq] using hfilter)
    (by simpa only [← heq] using hm) (by simpa only [← heq] using h5)

/-- Every actual supplier of37 in the near-saturated branch is large. -/
theorem source37_gap {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z=17 ∨ z=257)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=z)
    (hbase : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q = 1)
    (hp : p ∈ n.primeFactors) (hd : 37 ∣ p+1) : 8287 ≤ p := by
  have h3 := hbase 3 (by simp)
  have h5 := hbase 5 (by simp)
  have h7 := hbase 7 (by simp)
  have h19 := hbase 19 (by simp)
  have h37 := hbase 37 (by simp)
  have mem19 : 19 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [h19]; decide)
  have mem37 : 37 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [h37]; decide)
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  have hpz : p ≠ z := by
    rintro rfl
    rcases hz with rfl|rfl <;> norm_num at hd
  have hep := simple_of_unique_repeated hn hs hp hp2 hpz
  have hp3 : p ≠ 3 := by rintro rfl; norm_num at hd
  have hp5 : p ≠ 5 := by rintro rfl; norm_num at hd
  have hm := simple_mod_three hn h3 h5 hp hep hp3 hp5
  have hn5 : ¬5 ∣ p+1 := by
    intro h
    have heq := simple_incoming_unique hn hp mem19 hep h19 (by norm_num : Nat.Prime 5)
      (by decide) h5 h (by decide)
    subst p
    norm_num at hd
  have hsmall (q : ℕ) (hq : q.Prime) (hqn : q ∈ n.primeFactors)
      (hq2 : q ≠ 2) (hqz : q ≠ z) (hnew : q ∉ ({3,5,7,19,37} : Finset ℕ))
      (hbound : q ≤ 85) : False := by
    have hqe := simple_of_unique_repeated hn hs hqn hq2 hqz
    have hg := small_extra_cutoff hn hbase hqn hqe hnew
    omega
  have hclosed (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hdiv : q ∣ p+1) :
      q ∈ n.primeFactors := simple_successor_mem hn hp hep hq hq2 hdiv
  by_contra hb
  have hl := source37_small_list (Nat.prime_of_mem_primeFactors hp) hm hd hn5 (by omega)
  have hx : p=73 ∨
      (∃ q ∈ ({11,13,31,41,43,61,67} : Finset ℕ), q ∣ p+1) ∨
      19 ∣ p+1 ∨ 97 ∣ p+1 ∨ 103 ∣ p+1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  rcases hx with rfl | hlow | h19p | h97p | h103p
  · exact hsmall 73 (by norm_num) hp (by decide) (by rcases hz with rfl|rfl <;> decide)
      (by decide) (by decide)
  · obtain ⟨q,hq,hqd⟩ := hlow
    have hprops : q.Prime ∧ q ≠ 2 ∧ q ≠ z ∧
        q ∉ ({3,5,7,19,37} : Finset ℕ) ∧ q ≤ 85 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases hz with rfl|rfl <;> norm_num
    exact hsmall q hprops.1 (hclosed q hprops.1 hprops.2.1 hqd)
      hprops.2.1 hprops.2.2.1 hprops.2.2.2.1 hprops.2.2.2.2
  · have heq := simple_incoming_unique hn hp mem37 hep h37 (by norm_num : Nat.Prime 19)
      (by decide) h19 h19p (by decide)
    subst p
    norm_num at hd
  · have h97 := hclosed 97 (by norm_num) (by decide) h97p
    have he97 := simple_of_unique_repeated hn hs h97 (by decide)
      (by rcases hz with rfl|rfl <;> decide)
    have hc : 98 ∣ 2*n := by simpa [he97] using component_dvd hn h97
    exact simple_square_not_dvd hn (by norm_num : Nat.Prime 7) (by decide) h7
      ((by decide : 7^2 ∣ 98).trans hc)
  · have h103 := hclosed 103 (by norm_num) (by decide) h103p
    have he103 := simple_of_unique_repeated hn hs h103 (by decide)
      (by rcases hz with rfl|rfl <;> decide)
    have h13 := simple_successor_mem hn h103 he103 (by norm_num : Nat.Prime 13)
      (by decide) (by decide)
    exact hsmall 13 (by norm_num) h13 (by decide) (by rcases hz with rfl|rfl <;> decide)
      (by decide) (by decide)

/-- Exact residual ratio; the residual includes the 2 and exceptional prime components. -/
theorem remaining_ratio_exact {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hbase : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q = 1) :
    (∏ p ∈ n.primeFactors \ {3,5,7,19,37},
      (1 + ((p:ℚ)^n.factorization p)⁻¹)) = 259/256 := by
  have hsub : ({3,5,7,19,37} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    exact Finsupp.mem_support_iff.mpr (by rw [hbase q hq]; decide)
  have hbaseprod : (∏ p ∈ ({3,5,7,19,37} : Finset ℕ),
      (1+((p:ℚ)^n.factorization p)⁻¹)) = 512/259 := by
    calc
      _ = ∏ p ∈ ({3,5,7,19,37} : Finset ℕ), (1+(p:ℚ)⁻¹) := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [hbase p hp, pow_one]
      _ = _ := chain_ratio
  have h := Finset.prod_sdiff (f := fun p : ℕ => 1+((p:ℚ)^n.factorization p)⁻¹) hsub
  rw [hbaseprod, ratio_product_explicit hn] at h
  linarith

/-- For these three bases a fourth-power exponent cannot supply37. -/
theorem no37_four_multiple {b e : ℕ} (hb : b=2 ∨ b=17 ∨ b=257)
    (he : 4 ∣ e) : ¬37 ∣ b^e+1 := by
  have hperiod : (b : ZMod 37)^36=1 := by
    rcases hb with rfl|rfl|rfl <;> decide +kernel
  obtain ⟨k,rfl⟩ := he
  intro hd
  have hzero : (b : ZMod 37)^(4*k)+1=0 := by
    have h := (ZMod.natCast_eq_zero_iff (b^(4*k)+1) 37).mpr hd
    simpa using h
  have hminus : (b : ZMod 37)^(4*k) = -1 := eq_neg_of_add_eq_zero_left hzero
  have hp : ((b : ZMod 37)^(4*k))^9=1 := by
    rw [← pow_mul, show 4*k*9=36*k by omega, pow_mul, hperiod, one_pow]
  rw [hminus] at hp
  norm_num at hp
  exact (by decide : (-1 : ZMod 37) ≠ 1) hp

/-- The large supplier is actual: neither the 2-component nor the exceptional
component can provide37 when both exponents are divisible by4. -/
theorem exists_large_source37 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z=17 ∨ z=257)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=z)
    (hbase : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q = 1)
    (ha4 : 4 ∣ n.factorization 2) (he4 : 4 ∣ n.factorization z) :
    ∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ 8287 ≤ p ∧ 37 ∣ p+1 := by
  have he37 := hbase 37 (by simp)
  have hm37 : 37 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [he37]; decide)
  have hd : 37 ∣ ∏ p ∈ n.primeFactors, (1+p^n.factorization p) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hm37) 2
  obtain ⟨p,hp,hpd⟩ := ((by norm_num : Nat.Prime 37).prime.dvd_finsetProd_iff _).mp hd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact no37_four_multiple (Or.inl rfl) ha4 (by simpa [Nat.add_comm] using hpd)
  have hpz : p ≠ z := by
    rintro rfl
    exact no37_four_multiple (Or.inr hz) he4 (by simpa [Nat.add_comm] using hpd)
  have he := simple_of_unique_repeated hn hs hp hp2 hpz
  have hfeed : 37 ∣ p+1 := by simpa [he, Nat.add_comm] using hpd
  exact ⟨p,hp,he,source37_gap hn hz hs hbase hp hfeed,hfeed⟩

/-- Logical alternatives after a separate theorem supplies the core3,5,7.
This does not assert that either missing19 or missing37 branch is impossible. -/
theorem forced_branch_alternatives {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z=17 ∨ z=257)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=z)
    (hbase : ∀ q ∈ ({3,5,7} : Finset ℕ), n.factorization q = 1)
    (ha4 : 4 ∣ n.factorization 2) (he4 : 4 ∣ n.factorization z) :
    19 ∉ n.primeFactors ∨ 37 ∉ n.primeFactors ∨
      (73 ∉ n.primeFactors ∧ ∃ p ∈ n.primeFactors,
        n.factorization p=1 ∧ 8287≤p ∧ 37∣p+1) := by
  by_cases h19 : 19 ∈ n.primeFactors
  · by_cases h37 : 37 ∈ n.primeFactors
    · right; right
      have he19 := simple_of_unique_repeated hn hs h19 (by decide)
        (by rcases hz with rfl|rfl <;> decide)
      have he37 := simple_of_unique_repeated hn hs h37 (by decide)
        (by rcases hz with rfl|rfl <;> decide)
      have hb : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q=1 := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl
        · exact hbase _ (by simp)
        · exact hbase _ (by simp)
        · exact hbase _ (by simp)
        · exact he19
        · exact he37
      refine ⟨?_, exists_large_source37 hn hz hs hb ha4 he4⟩
      intro h73
      have he73 := simple_of_unique_repeated hn hs h73 (by decide)
        (by rcases hz with rfl|rfl <;> decide)
      have := small_extra_cutoff hn hb h73 he73 (by decide)
      omega
    · exact Or.inr (Or.inl h37)
  · exact Or.inl h19

/-- Adding the simple prime127 leaves room only for further simple primes≥263. -/
theorem extra_cutoff_with127 {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hbase : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q = 1)
    (h127 : n.factorization 127=1)
    (hp : p ∈ n.primeFactors) (he : n.factorization p=1)
    (hnew : p ∉ ({3,5,7,19,37,127} : Finset ℕ)) : 263≤p := by
  have hbase' : ∀ q ∈ ({3,5,7,19,37,127} : Finset ℕ), n.factorization q=1 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hbase _ (by simp)
    · exact hbase _ (by simp)
    · exact hbase _ (by simp)
    · exact hbase _ (by simp)
    · exact hbase _ (by simp)
    · exact h127
  have hbase_mem : ({3,5,7,19,37,127} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    exact Finsupp.mem_support_iff.mpr (by rw [hbase' q hq]; decide)
  have h := simple_subset_ratio_le_two hn (insert p {3,5,7,19,37,127})
    (Finset.insert_subset hp hbase_mem) (by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact he
      · exact hbase' q hq)
  rw [Finset.prod_insert hnew] at h
  norm_num at h
  have hpos : (0:ℚ)<p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hh := mul_le_mul_of_nonneg_right h hpos.le
  field_simp at hh
  have hb : (262:ℚ)<p := by nlinarith
  exact_mod_cast hb

theorem source7_gap_with127 {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z=17 ∨ z=257)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=z)
    (hbase : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q=1)
    (h127 : n.factorization 127=1)
    (hp : p ∈ n.primeFactors) (hd : 7∣p+1) : 1777≤p := by
  have h3 := hbase 3 (by simp)
  have h5 := hbase 5 (by simp)
  have h7 := hbase 7 (by simp)
  have h19 := hbase 19 (by simp)
  have h37 := hbase 37 (by simp)
  have hp2 : p≠2 := by rintro rfl; norm_num at hd
  have hpz : p≠z := by rintro rfl; rcases hz with rfl|rfl <;> norm_num at hd
  have he := simple_of_unique_repeated hn hs hp hp2 hpz
  have hm := simple_mod_three hn h3 h5 hp he
    (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
  have h19mem : 19∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [h19]; decide)
  have h37mem : 37∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [h37]; decide)
  have hn5 : ¬5∣p+1 := by
    intro h
    have heq := simple_incoming_unique hn hp h19mem he h19 (by norm_num : Nat.Prime 5)
      (by decide) h5 h (by decide)
    subst p
    norm_num at hd
  have hnew : p∉({3,5,7,19,37,127}:Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at hd
  have hp263 := extra_cutoff_with127 hn hbase h127 hp he hnew
  by_contra hb
  have cert : ∀ k : Fin 254, let p:=7*k.val-1
      (∀ q∈({2,5,11,13,17,19,23,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → ¬5∣p+1 →
      p<263 ∨ (∃q∈({11,13,23,29,31,43,53,61,67,73}:Finset ℕ), q∣p+1) ∨
        19∣p+1 ∨ 49∣p+1 := by decide +kernel
  obtain ⟨k,hk⟩ := hd
  have hkb : k<254 := by omega
  have heq : p=7*k-1 := by omega
  have hfilter : ∀q∈({2,5,11,13,17,19,23,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdiv => hne
      ((Nat.prime_dvd_prime_iff_eq hqp (Nat.prime_of_mem_primeFactors hp)).mp hdiv))
  have hx : p<263 ∨ (∃q∈({11,13,23,29,31,43,53,61,67,73}:Finset ℕ), q∣p+1) ∨
      19∣p+1 ∨ 49∣p+1 := by
    have h := cert ⟨k,hkb⟩
    simpa only [←heq] using h (by simpa only [←heq] using hfilter)
      (by simpa only [←heq] using hm) (by simpa only [←heq] using hn5)
  rcases hx with hsmall | hchild | h19p | h49p
  · omega
  · obtain ⟨q,hq,hqd⟩ := hchild
    have hprops : q.Prime ∧ q≠2 ∧ q≠z ∧
        q∉({3,5,7,19,37}:Finset ℕ) ∧ q≤85 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        rcases hz with rfl|rfl <;> norm_num
    have hmem := simple_successor_mem hn hp he hprops.1 hprops.2.1 hqd
    have hsimple := simple_of_unique_repeated hn hs hmem hprops.2.1 hprops.2.2.1
    have hmin := small_extra_cutoff hn hbase hmem hsimple hprops.2.2.2.1
    omega
  · have heq := simple_incoming_unique hn hp h37mem he h37 (by norm_num : Nat.Prime 19)
      (by decide) h19 h19p (by decide)
    subst p
    omega
  · have hc : p+1∣2*n := by simpa [he,Nat.add_comm] using component_dvd hn hp
    exact simple_square_not_dvd hn (by norm_num : Nat.Prime 7) (by decide) h7
      (by simpa using h49p.trans hc)

/-- Pure rational target for a future path-weight assembly; this theorem alone
makes no assertion about the actual residual product. -/
theorem prospective257_envelope_no127 :
    (1+(2:ℚ)^(-24:ℤ))*(1+(257:ℚ)^(-4:ℤ)) *
      ((512/259)*(224/222)*(8288/8286)*(2048/2047)*
        ((4112/4110)*(8224/8222)*(257^2/(257^2-3)))) < 2 := by norm_num

theorem prospective257_envelope_with127 :
    (1+(2:ℚ)^(-24:ℤ))*(1+(257:ℚ)^(-4:ℤ)) *
      ((512/259)*(128/127)*(1778/1776)^2*(8288/8286)*(2048/2047)*
        ((4112/4110)*(8224/8222)*(257^2/(257^2-3)))) < 2 := by norm_num

theorem source7_gap {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z=17 ∨ z=257) (hs : ∀q,q.Prime∧q≠2∧q^2∣n ↔ q=z)
    (hbase : ∀q∈({3,5,7,19,37}:Finset ℕ),n.factorization q=1)
    (hp : p∈n.primeFactors) (hd : 7∣p+1) : 223≤p := by
  have hep := simple_of_unique_repeated hn hs hp
    (by rintro rfl; norm_num at hd)
    (by rintro rfl; rcases hz with rfl|rfl <;> norm_num at hd)
  have hm := simple_mod_three hn (hbase 3 (by simp)) (hbase 5 (by simp)) hp hep
    (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
  have h19 := hbase 19 (by simp)
  have hm19 : 19∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [h19]; decide)
  have hn5 : ¬5∣p+1 := by
    intro h
    have heq := simple_incoming_unique hn hp hm19 hep h19 (by norm_num : Nat.Prime 5)
      (by decide) (hbase 5 (by simp)) h (by decide)
    subst p
    norm_num at hd
  by_contra hb
  have cert : ∀k:Fin 32, let p:=7*k.val-1
      p.Prime→p%3=1→¬5∣p+1→p=13∨p=97∨p=181 := by decide +kernel
  obtain ⟨k,hk⟩ := hd
  have hk32 : k<32 := by omega
  have heq : p=7*k-1 := by omega
  have hc : p=13∨p=97∨p=181 := by
    have h := cert ⟨k,hk32⟩
    simpa only [←heq] using h (by simpa only [←heq] using Nat.prime_of_mem_primeFactors hp)
      (by simpa only [←heq] using hm) (by simpa only [←heq] using hn5)
  have h13not : 13∉n.primeFactors := by
    intro h13
    have he13 := simple_of_unique_repeated hn hs h13 (by decide)
      (by rcases hz with rfl|rfl <;> decide)
    have := small_extra_cutoff hn hbase h13 he13 (by decide)
    omega
  rcases hc with rfl|rfl|rfl
  · exact h13not hp
  · have hdiv : 98∣2*n := by simpa [hep] using component_dvd hn hp
    exact simple_square_not_dvd hn (by norm_num : Nat.Prime 7) (by decide)
      (hbase 7 (by simp)) ((by decide : 7^2∣98).trans hdiv)
  · exact h13not (simple_successor_mem hn hp hep (by norm_num) (by decide) (by decide))

/-- These two elementary predecessor gaps are adapted from @Pixelstorm44,
PR44047; only their namespace changes. -/
theorem nx5_no3 {p : ℕ} (hp : p.Prime) (hd : 5 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 19 ∨ 79 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 16 := by omega
  obtain rfl : p = 5 * k - 1 := by omega
  interval_cases k <;> solve | omega | norm_num at hp

theorem nx19_no3 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1) (h3 : ¬ 3 ∣ p + 1) :
    p = 37 ∨ 151 ≤ p := by
  by_contra hcon; push Not at hcon
  obtain ⟨k, hk⟩ := hd; have hklt : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;> solve | omega | norm_num at hp

/-- Same elementary gap used by PR44047, with the same hypotheses. -/
theorem nx127_no35 {p : ℕ} (hp : p.Prime) (hd : 127∣p+1)
    (h3 : ¬3∣p+1) (_h5 : ¬5∣p+1) : 1777≤p := by
  by_contra hb
  obtain ⟨k,hk⟩ := hd
  have hklt : k<14 := by omega
  obtain rfl : p=127*k-1 := by omega
  interval_cases k <;> solve | norm_num at hp | exact h3 (by decide)

end ExceptionalFiveBranch


/- # The terminal 257-leaf product

The eight generic rational-product lemmas in `Prior44047` are copied from
@Pixelstorm44, PR #44047, immutable commit 943964e6b121a956b0f5ecf3d6ac2f11d04264c8.
https://github.com/lefttosolve2/open-math-agents/pull/44047
The specialization below removes the impossible small linear leaves and treats
Mersenne leaves separately by requiring explicitly that 257 divides each successor.
-/
namespace Leaf257.Prior44047

theorem one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_subset_one_le {α : Type*} [DecidableEq α] {S T : Finset α} {f : α → ℚ}
    (hST : S ⊆ T) (h0 : ∀ x ∈ S, 0 ≤ f x) (h1 : ∀ x ∈ T, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hST]
  have hsd : 1 ≤ ∏ x ∈ T \ S, f x :=
    one_le_prod_rat (T \ S) f fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg h0
  nlinarith

theorem prod_range_two_pow (K : ℕ) : ∀ (M : ℚ), 3 ≤ M →
    ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * M) / ((2 : ℚ) ^ k * M - 1) ≤ M / (M - 2) := by
  induction K with
  | zero =>
    intro M hM
    simp only [Finset.prod_range_zero]
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ K ih =>
    intro M hM
    rw [Finset.prod_range_succ']
    simp only [pow_zero, one_mul]
    have hstep : ∏ k ∈ Finset.range K, ((2 : ℚ) ^ (k + 1) * M) / ((2 : ℚ) ^ (k + 1) * M - 1) =
        ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1) := by
      refine Finset.prod_congr rfl fun k _ => by ring
    rw [hstep]
    have hih := ih (2 * M) (by linarith)
    have h1 : (2 * M) / (2 * M - 2) = M / (M - 1) := by field_simp
    rw [h1] at hih
    have hmul : (∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1)) *
        (M / (M - 1)) ≤ (M / (M - 1)) * (M / (M - 1)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hsq : (M / (M - 1)) * (M / (M - 1)) ≤ M / (M - 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      nlinarith
    exact hmul.trans hsq

theorem prod_range_pow_bound (J : ℕ) {z : ℚ} (hz : 7 ≤ z) : ∀ (M : ℚ), 7 ≤ M →
    ∏ j ∈ Finset.range J, (z ^ j * M) / (z ^ j * M - 2) ≤ M / (M - 3) := by
  induction J with
  | zero =>
    intro M hM
    simp only [Finset.prod_range_zero]
    rw [le_div_iff₀ (by linarith)]
    linarith
  | succ J ih =>
    intro M hM
    rw [Finset.prod_range_succ']
    simp only [pow_zero, one_mul]
    have hstep : ∏ j ∈ Finset.range J, (z ^ (j + 1) * M) / (z ^ (j + 1) * M - 2) =
        ∏ j ∈ Finset.range J, (z ^ j * (z * M)) / (z ^ j * (z * M) - 2) := by
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hstep]
    have hih := ih (z * M) (by nlinarith)
    have hmul : (∏ j ∈ Finset.range J, (z ^ j * (z * M)) / (z ^ j * (z * M) - 2)) *
        (M / (M - 2)) ≤ ((z * M) / (z * M - 3)) * (M / (M - 2)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hstep2 : ((z * M) / (z * M - 3)) * (M / (M - 2)) ≤ M / (M - 3) := by
      have hzM : 49 ≤ z * M := by nlinarith
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      have hdiff : M * ((z * M - 3) * (M - 2)) - z * M * M * (M - 3) =
          (z - 3) * M * M + 6 * M := by ring
      have hpos : 0 ≤ (z - 3) * M * M + 6 * M := by
        nlinarith [mul_nonneg (show 0 ≤ z - 3 by linarith) (sq_nonneg M)]
      linarith
    exact hmul.trans hstep2

theorem one_le_div_sub_one {X : ℚ} (hX : 2 ≤ X) : 1 ≤ X / (X - 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith

theorem B_eq_half_ratio {q X : ℕ} (hX : 2 ≤ X) (heq : q + 1 = 2 * X) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) = (X : ℚ) / ((X : ℚ) - 1) := by
  have hq : (q : ℚ) = 2 * (X : ℚ) - 1 := by
    have : (q : ℚ) + 1 = 2 * (X : ℚ) := by exact_mod_cast heq
    linarith
  have hX2 : (2 : ℚ) ≤ X := by exact_mod_cast hX
  rw [hq]
  field_simp [show (2 * (X : ℚ) - 1 - 1) ≠ 0 by linarith, show ((X : ℚ) - 1) ≠ 0 by linarith]
  ring

theorem zleaf_box_bound {z k0 j0 : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hk0 : 1 ≤ k0) (hj0 : 1 ≤ j0)
    (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, k0 ≤ k ∧ j0 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) / ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 - 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact z.Prime := ⟨hz⟩
  let key : ℕ → ℕ × ℕ := fun q => (padicValNat 2 (q + 1) - k0, padicValNat z (q + 1) - j0)
  have hkey_prop : ∀ q ∈ S,
      q + 1 = 2 ^ (key q).1 * 2 ^ k0 * ((z ^ (key q).2) * z ^ j0) := by
    intro q hq
    obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
          omega), add_zero]
    have hvz : padicValNat z (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow hd)
          omega), zero_add, padicValNat.prime_pow]
    simp only [key, hv2, hvz]
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hk, Nat.sub_add_cancel hj, hkj]
  let f : ℕ × ℕ → ℚ := fun ab =>
    ((2 : ℚ) ^ ab.1 * ((z : ℚ) ^ ab.2 * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0))) /
      ((2 : ℚ) ^ ab.1 * ((z : ℚ) ^ ab.2 * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0)) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q).1 * (z ^ (key q).2 * (2 ^ (k0 - 1) * z ^ j0))
    have hq2X : q + 1 = 2 * X := by
      have hk0' : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk0, pow_succ, mul_comm]
      rw [hqeq, hk0']; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q).1 := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ z ^ (key q).2 := Nat.one_le_pow _ _ (by omega)
      have h3 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h4 : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      have h34 : 7 ≤ 2 ^ (k0 - 1) * z ^ j0 := by nlinarith
      have h234 : 7 ≤ z ^ (key q).2 * (2 ^ (k0 - 1) * z ^ j0) := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]
    simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1
    have h2 := hkey_prop q2 hq2
    rw [heq] at h1; omega
  set K : ℕ := S.sup (fun q => (key q).1) + 1
  set J : ℕ := S.sup (fun q => (key q).2) + 1
  have himg_sub : S.image key ⊆ Finset.range K ×ˢ Finset.range J := by
    intro ab hab
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hab
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).1) hqS)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).2) hqS)
  have hf_ge1 : ∀ ab ∈ Finset.range K ×ˢ Finset.range J, 1 ≤ f ab := by
    intro ab _
    refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ ab.1 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (z : ℚ) ^ ab.2 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ z))
    have h3 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h4 : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
      have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    have h34 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by nlinarith
    have h234 : (7 : ℚ) ≤ (z : ℚ) ^ ab.2 * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ ab ∈ S.image key, f ab := (Finset.prod_image hinj).symm
  have h2 : ∏ ab ∈ S.image key, f ab ≤ ∏ ab ∈ Finset.range K ×ˢ Finset.range J, f ab :=
    prod_subset_one_le himg_sub (fun ab hab => zero_le_one.trans (hf_ge1 ab (himg_sub hab))) hf_ge1
  rw [Finset.prod_product_right] at h2
  have h3 : ∏ b ∈ Finset.range J, ∏ a ∈ Finset.range K, f (a, b) ≤
      ∏ b ∈ Finset.range J,
        ((z : ℚ) ^ b * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0)) /
          ((z : ℚ) ^ b * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) - 2) := by
    refine Finset.prod_le_prod (fun b hb => Finset.prod_nonneg fun a ha => ?_) fun b _ => ?_
    · exact zero_le_one.trans (hf_ge1 (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩))
    · have hM3 : (3 : ℚ) ≤ (z : ℚ) ^ b * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0) := by
        have hb : (1 : ℚ) ≤ (z : ℚ) ^ b := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ z))
        have hk : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
        have hj : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
          have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z)
          exact_mod_cast this
        have hkj : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by nlinarith
        nlinarith
      exact prod_range_two_pow K _ hM3
  have hM7 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j0 := by
    have hk : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have hj : (7 : ℚ) ≤ (z : ℚ) ^ j0 := by
      have : 7 ≤ z ^ j0 := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    nlinarith
  have h4 := prod_range_pow_bound J (z := (z : ℚ)) (by exact_mod_cast hz7) _ hM7
  exact hle_f.trans (h1.le.trans (h2.trans (h3.trans h4)))

theorem zleaf_fixed_j_bound {z k0 j : ℕ} (hz : z.Prime) (hz7 : 7 ≤ z) (hk0 : 1 ≤ k0) (hj : 1 ≤ j)
    (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k, k0 ≤ k ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j) / ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j - 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let key : ℕ → ℕ := fun q => padicValNat 2 (q + 1) - k0
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q) * 2 ^ k0 * z ^ j := by
    intro q hq
    obtain ⟨k, hk, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hz).mp (Nat.prime_two.dvd_of_dvd_pow hd)
          omega), add_zero]
    simp only [key, hv2]
    rw [← pow_add, Nat.sub_add_cancel hk, hkj]
  let f : ℕ → ℚ := fun a =>
    ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j)) /
      ((2 : ℚ) ^ a * ((2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j) - 1)
  have hle_f : ∏ q ∈ S, β q ≤ ∏ q ∈ S, f (key q) := by
    refine Finset.prod_le_prod (fun q hq => (hβ q hq).1) fun q hq => ?_
    refine (hβ q hq).2.trans (le_of_eq ?_)
    have hqeq := hkey_prop q hq
    set X : ℕ := 2 ^ (key q) * (2 ^ (k0 - 1) * z ^ j)
    have hq2X : q + 1 = 2 * X := by
      have hk0' : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk0, pow_succ, mul_comm]
      rw [hqeq, hk0']; simp only [X]; ring
    have hX2 : 2 ≤ X := by
      have h1 : 1 ≤ 2 ^ (key q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 2 ^ (k0 - 1) := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      have h23 : 7 ≤ 2 ^ (k0 - 1) * z ^ j := by nlinarith
      simp only [X]; nlinarith
    rw [B_eq_half_ratio hX2 hq2X]
    simp only [f, X]; push_cast; ring
  have hinj : Set.InjOn key S := by
    intro q1 hq1 q2 hq2 heq
    have h1 := hkey_prop q1 hq1
    have h2 := hkey_prop q2 hq2
    rw [heq] at h1; omega
  set K : ℕ := S.sup key + 1
  have himg_sub : S.image key ⊆ Finset.range K := by
    intro a ha
    obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hqS))
  have hf_ge1 : ∀ a ∈ Finset.range K, 1 ≤ f a := by
    intro a _
    refine one_le_div_sub_one ?_
    have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (7 : ℚ) ≤ (z : ℚ) ^ j := by
      have : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    have h23 : (7 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j := by nlinarith
    nlinarith
  have h1 : ∏ q ∈ S, f (key q) = ∏ a ∈ S.image key, f a := (Finset.prod_image hinj).symm
  have h2 : ∏ a ∈ S.image key, f a ≤ ∏ a ∈ Finset.range K, f a :=
    prod_subset_one_le himg_sub (fun a ha => zero_le_one.trans (hf_ge1 a (himg_sub ha))) hf_ge1
  have hM3 : (3 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) * (z : ℚ) ^ j := by
    have h2' : (1 : ℚ) ≤ (2 : ℚ) ^ (k0 - 1) := one_le_pow₀ (by norm_num)
    have h3 : (7 : ℚ) ≤ (z : ℚ) ^ j := by
      have : 7 ≤ z ^ j := le_trans (by omega) (Nat.le_self_pow (by omega) z)
      exact_mod_cast this
    nlinarith
  exact hle_f.trans (h1.le.trans (h2.trans (prod_range_two_pow K _ hM3)))

end Leaf257.Prior44047

namespace Leaf257

open Prior44047
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)

private theorem linear_leaf_gap {q k : ℕ} (hq : q.Prime) (h3 : q % 3 = 1)
    (hk : 1 ≤ k) (heq : q + 1 = 2 ^ k * 257) : q = 4111 ∨ 6 ≤ k := by
  by_cases h6 : 6 ≤ k
  · exact Or.inr h6
  · left
    have hval : q = 2 ^ k * 257 - 1 := by omega
    rw [hval] at hq h3 ⊢
    interval_cases k <;> first | rfl | (norm_num at hq)

/-- Bound for the filtered terminal leaves whose successors contain 257.
The assumptions do not include an actual unitary perfect number or a global support graph. -/
theorem terminal_leaf257_bound (L : Finset ℕ) (β : ℕ → ℚ)
    (hprime : ∀ q ∈ L, q.Prime ∧ q ≠ 2)
    (hthree : ∀ q ∈ L, q % 3 = 1)
    (h257 : ∀ q ∈ L, 257 ∣ q + 1)
    (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 257)
    (hβ : ∀ q ∈ L, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1)) :
    ∏ q ∈ L, β q ≤ (4112 / 4110 : ℚ) * (8224 / 8222) * (257 ^ 2 / (257 ^ 2 - 3)) := by
  classical
  have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 257 ^ j := by
    intro q hq
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : q + 1 ≠ 0) (hleaf q hq)
    have hk : 1 ≤ k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      have hqo := (hprime q hq).1.odd_of_ne_two (hprime q hq).2
      have hzo : Odd (257 ^ j) := (by decide : Odd 257).pow
      rw [hk0, pow_zero, one_mul] at hkj
      rw [← hkj] at hzo
      have h1 := Nat.odd_iff.mp hqo
      have h2 := Nat.odd_iff.mp hzo
      omega
    have hj : 1 ≤ j := by
      by_contra hj
      have hj0 : j = 0 := by omega
      have hd := h257 q hq
      rw [hkj, hj0, pow_zero, mul_one] at hd
      have h := (show Nat.Prime 257 by norm_num).dvd_of_dvd_pow hd
      norm_num at h
    exact ⟨k, j, hk, hj, hkj⟩
  let S1 := L.filter (fun q => ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 257)
  let S2 := L.filter (fun q => ¬ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * 257)
  have hsplit : ∏ q ∈ L, β q = (∏ q ∈ S1, β q) * (∏ q ∈ S2, β q) :=
    (Finset.prod_filter_mul_prod_filter_not L _ β).symm
  have hb2 : ∏ q ∈ S2, β q ≤ (257 : ℚ) ^ 2 / (257 ^ 2 - 3) := by
    have h := zleaf_box_bound (by norm_num : Nat.Prime 257) (by norm_num)
      (k0 := 1) (j0 := 2) (by decide) (by decide) S2 β
      (fun q hq => hβ q (Finset.mem_filter.mp hq).1) (fun q hq => by
        obtain ⟨k, j, hk, hj, hkj⟩ := hform q (Finset.mem_filter.mp hq).1
        have hj2 : 2 ≤ j := by
          by_contra hj2
          have hj1 : j = 1 := by omega
          exact (Finset.mem_filter.mp hq).2 ⟨k, hk, by simpa [hj1] using hkj⟩
        exact ⟨k, j, hk, hj2, hkj⟩)
    simpa using h
  let Slo := S1.filter (fun q => q = 4111)
  let Shi := S1.filter (fun q => q ≠ 4111)
  have hlo : ∏ q ∈ Slo, β q ≤ (4112 / 4110 : ℚ) := by
    by_cases hmem : 4111 ∈ S1
    · have heq : Slo = {4111} := by simp [Slo, Finset.filter_eq', hmem]
      rw [heq, Finset.prod_singleton]
      convert (hβ 4111 (Finset.mem_filter.mp hmem).1).2 using 1
      norm_num
    · have heq : Slo = ∅ := by simp [Slo, Finset.filter_eq', hmem]
      rw [heq, Finset.prod_empty]
      norm_num
  have hhi : ∏ q ∈ Shi, β q ≤ (8224 / 8222 : ℚ) := by
    have h := zleaf_fixed_j_bound (by norm_num : Nat.Prime 257) (by norm_num)
      (k0 := 6) (j := 1) (by decide) (by decide) Shi β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => by
        obtain ⟨hq1, hne⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqL, k, hk, heq⟩ := Finset.mem_filter.mp hq1
        have hk6 := (linear_leaf_gap (hprime q hqL).1 (hthree q hqL) hk heq).resolve_left hne
        exact ⟨k, hk6, by simpa using heq⟩)
    norm_num at h ⊢
    exact h
  have hb1 : ∏ q ∈ S1, β q ≤ (4112 / 4110 : ℚ) * (8224 / 8222) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S1 (fun q => q = 4111) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
      (by norm_num)
  rw [hsplit]
  exact mul_le_mul hb1 hb2
    (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1)
    (by norm_num)

end Leaf257

namespace ExceptionalFiveBranch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- The path table has genuine physical content once its supplier gaps and
filtered terminal-leaf bound have been supplied. -/
theorem table257 {m e : ℕ} (P : Finset ℕ) (b : Bool)
    (hm : 24 ≤ m) (he : 4 ≤ e)
    (hP : ∀p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)*(∏p ∈ P,(p+1))=2^(m+1)*257^e*(∏p ∈ P,p))
    (h3source : ∀p ∈ P,3 ∣ p+1 → p=5)
    (h3res : ∀p ∈ P,p ≠ 3 → p ≠ 5 → p%3=1)
    (h31 : 31 ∉ P) (h127 : b=false → 127 ∉ P)
    (h7gap : ∀p ∈ P,7 ∣ p+1 → (if b then 1777 else 223) ≤ p)
    (h37gap : ∀p ∈ P,37 ∣ p+1 → 8287 ≤ p)
    (hLeaf : ∀ (L : Finset ℕ) (β : ℕ → ℚ),
      (∀p ∈ L,p.Prime ∧ p ≠ 2)  →  (∀p ∈ L,p%3=1)  →  (∀p ∈ L,257 ∣ p+1)  →
      (∀p ∈ L,∀q,q.Prime → q ≠ 2 → q ∣ p+1 → q=257)  →
      (∀p ∈ L,0 ≤ β p  ∧  β p ≤ ((p:ℚ)+1)/(p-1))  →
      (∏p ∈ L,β p) ≤ (4112/4110)*(8224/8222)*((257:ℚ)^2/(257^2-3))) : False := by
  classical
  let b37 : ℚ := (38/37)*(8288/8286)
  let b19 : ℚ := (20/19)*b37
  let b5 : ℚ := (6/5)*b19
  let b3 : ℚ := (4/3)*b5
  let b7 : ℚ := (8/7)*(if b then 1778/1776 else 224/222)
  let b127 : ℚ := if b then (128/127)*(1778/1776) else 1
  let β : ℕ → ℚ := fun x => if x=3 then b3 else if x=5 then b5 else
    if x=7 then b7 else if x=19 then b19 else if x=37 then b37 else
    if x=31 then 1 else if x=127 then b127 else ((x:ℚ)+1)/(x-1)
  have hB : ∀p ∈ P,1+1/(p:ℚ) ≤ β p  ∧  β p ≤ ((p:ℚ)+1)/(p-1) := by
    intro p hp
    by_cases h : p=3; · subst p; simp only [β]; norm_num [b3,b5,b19,b37]
    by_cases h5 : p=5; · subst p; simp only [β]; norm_num [b5,b19,b37]
    by_cases h7 : p=7; · subst p; cases b <;> norm_num [β,b7]
    by_cases h19 : p=19; · subst p; norm_num [β,b19,b37]
    by_cases h37 : p=37; · subst p; norm_num [β,b37]
    by_cases h31p : p=31; · subst p; exact (h31 hp).elim
    by_cases h127p : p=127
    · subst p; cases hb : b
      · exact (h127 hb hp).elim
      · norm_num [β,b127,hb]
    simp only [β,if_neg h,if_neg h5,if_neg h7,if_neg h19,if_neg h37,if_neg h31p,if_neg h127p]
    exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far {c p N : ℕ} {bc : ℚ} (hc : 0 ≤ 1+1/(c:ℚ)) (hN : 2 ≤ N)
      (hNp : N ≤ p) (hpb : β p ≤ ((p:ℚ)+1)/(p-1))
      (hnum : (1+1/(c:ℚ))*(((N:ℚ)+1)/(N-1)) ≤ bc) :
      (1+1/(c:ℚ))*β p ≤ bc :=
    (mul_le_mul_of_nonneg_left (hpb.trans (B_anti hN hNp)) hc).trans hnum
  have h4 : ∀p ∈ P,∀c ∈ P,c ∣ p+1 →
      (∀c',c'.Prime → c' ≠ 2 → c' ∉ ({257}:Finset ℕ) → c' ∣ p+1 → c ≤ c') →
      β c ≠ ((c:ℚ)+1)/(c-1) → (1+1/(c:ℚ))*β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hcases : c=3 ∨ c=5 ∨ c=7 ∨ c=19 ∨ c=37 ∨ c=31 ∨ c=127 := by
      by_contra h; push Not at h
      obtain ⟨h3,h5,h7,h19,h37,h31,h127⟩ := h
      exact hne (by simp only [β,if_neg h3,if_neg h5,if_neg h7,if_neg h19,if_neg h37,if_neg h31,if_neg h127])
    have hwp := (hB p hp).2
    have hpprime := (hP p hp).1
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h3source p hp hd]
      norm_num [β,b3,b5,b19,b37]
    · have hn3 : ¬3 ∣ p+1 := fun h => by
        have := hmin 3 (by norm_num) (by decide) (by simp) h; omega
      rw [show β 5=b5 by simp [β]]
      rcases nx5_no3 hpprime hd hn3 with rfl|hfar
      · norm_num [β,b5,b19,b37]
      · exact far (by positivity) (by decide : 2 ≤ 79) hfar hwp (by norm_num [b5,b19,b37])
    · rw [show β 7=b7 by simp [β]]
      have hgap := h7gap p hp hd
      cases hb : b
      · simp only [hb,Bool.false_eq_true,↓reduceIte] at hgap
        exact far (by positivity) (by decide : 2 ≤ 223) hgap hwp (by norm_num [b7,hb])
      · simp only [hb,↓reduceIte] at hgap
        exact far (by positivity) (by decide : 2 ≤ 1777) hgap hwp (by norm_num [b7,hb])
    · have hn3 : ¬3 ∣ p+1 := fun h => by
        have := hmin 3 (by norm_num) (by decide) (by simp) h; omega
      rw [show β 19=b19 by simp [β]]
      rcases nx19_no3 hpprime hd hn3 with rfl|hfar
      · norm_num [β,b19,b37]
      · exact far (by positivity) (by decide : 2 ≤ 151) hfar hwp (by norm_num [b19,b37])
    · rw [show β 37=b37 by simp [β]]
      exact far (by positivity) (by decide : 2 ≤ 8287) (h37gap p hp hd) hwp (by norm_num [b37])
    · exact (h31 hc).elim
    · have hn3 : ¬3 ∣ p+1 := fun h => by
        have := hmin 3 (by norm_num) (by decide) (by simp) h; omega
      have hn5 : ¬5 ∣ p+1 := fun h => by
        have := hmin 5 (by norm_num) (by decide) (by simp) h; omega
      rw [show β 127=b127 by simp [β]]
      cases hb : b
      · exact (h127 hb hc).elim
      · exact far (by positivity) (by decide : 2 ≤ 1777) (nx127_no35 hpprime hd hn3 hn5) hwp
          (by norm_num [b127,hb])
  obtain ⟨L,hLP,hLeaf',hmain⟩ := master_gen (m := m) (K := 257^e) (K' := 1+257^e) (N := {257}) hP
    (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) (by positivity : 0<257^e) E β hB h4
  have hpos : ∀p ∈ L,0<β p := fun p hp => lt_of_lt_of_le (by positivity) (hB p (hLP hp)).1
  have hzBound := hLeaf (L.filter (fun p=>257 ∣ p+1)) β
    (fun p hp => hP p (hLP (Finset.mem_filter.mp hp).1))
    (by intro p hp; obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hp
        exact h3res p (hLP hp) (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd))
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp q hq hq2 hd => Finset.mem_singleton.mp
      (hLeaf' p (Finset.mem_filter.mp hp).1 q hq hq2 hd))
    (fun p hp => ⟨(hpos p (Finset.mem_filter.mp hp).1).le,(hB p (hLP (Finset.mem_filter.mp hp).1)).2⟩)
  have hmBound := mersenne_bound β (L.filter (fun p=>¬257 ∣ p+1))
    (fun p hp => (hP p (hLP (Finset.mem_filter.mp hp).1)).1)
    (fun p hp => two_pow_of_no_odd_prime (by
      intro q hq hq2 hd
      have heq := Finset.mem_singleton.mp (hLeaf' p (Finset.mem_filter.mp hp).1 q hq hq2 hd)
      exact (Finset.mem_filter.mp hp).2 (heq ▸ hd)))
    (fun p hp => ⟨hpos p (Finset.mem_filter.mp hp).1,(hB p (hLP (Finset.mem_filter.mp hp).1)).2⟩)
    (by cases b <;> norm_num [β,b3,b5,b19,b37,b7,b127])
  have hprod : (∏p ∈ L,β p) ≤
      (b3*b7*b127*(2048/2047))*((4112/4110)*(8224/8222)*((257:ℚ)^2/(257^2-3))) := by
    rw [←Finset.prod_filter_mul_prod_filter_not L (fun p=>257 ∣ p+1) β,mul_comm]
    have hmB : (∏p ∈ L.filter (fun p=>¬257 ∣ p+1),β p) ≤ b3*b7*b127*(2048/2047) := by
      simpa [β] using hmBound
    exact mul_le_mul hmB hzBound
      (Finset.prod_nonneg fun p hp => (hpos p (Finset.mem_filter.mp hp).1).le)
      (by cases b <;> norm_num [b3,b5,b19,b37,b7,b127])
  have htwo : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^24 := by
    gcongr; norm_num
  have hcore : ((1+257^e:ℕ):ℚ)/(257^e:ℕ) ≤ 1+1/(257:ℚ)^4 := by
    have hrat : ((1+257^e:ℕ):ℚ)/(257^e:ℕ)=1+1/(257:ℚ)^e := by
      push_cast; field_simp; ring
    rw [hrat]
    gcongr; norm_num
  have hfinal := hmain.trans (mul_le_mul
    (mul_le_mul htwo hcore (by positivity) (by positivity)) hprod
    (Finset.prod_nonneg fun p hp => (hpos p hp).le) (by positivity))
  cases b <;> norm_num [b3,b5,b19,b37,b7,b127] at hfinal
end ExceptionalFiveBranch

namespace ExceptionalFiveBranch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- A conditional physical exclusion: the five simple primes 3,5,7,19,37
cannot coexist with a sole repeated odd prime257 of exponent at least4 and
2-adic exponent at least24. No condition on absent19/37 branches is claimed. -/
theorem exclude257_19_37 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (hbase : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q=1)
    (ha : 24 ≤ n.factorization 2) (he : 4 ≤ n.factorization 257) : False := by
  classical
  have hz : 257 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (show n.factorization 257 ≠ 0 from by omega)
  have hsimp : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 257 → n.factorization p=1 :=
    fun p hp hp2 hpz => simple_of_unique_repeated hn hs hp hp2 hpz
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ))
  have hpinfo {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 257 := by
    obtain ⟨hp,hpz⟩ := Finset.mem_filter.mp hp
    exact ⟨Finset.mem_of_mem_erase hp,Finset.ne_of_mem_erase hp,
      fun h => hpz (Finset.mem_singleton.mpr h)⟩
  have hPexp {p} (hp : p ∈ P) : n.factorization p=1 :=
    hsimp p (hpinfo hp).1 (hpinfo hp).2.1 (hpinfo hp).2.2
  obtain ⟨hP,E⟩ := kernel_balance_one hn hz (by decide) hsimp
  have h5 : 5 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by
    rw [hbase 5 (by simp)]; decide)
  have h3source : ∀p ∈ P,3 ∣ p+1 → p=5 := by
    intro p hp hd
    exact simple_incoming_unique hn (hpinfo hp).1 h5 (hPexp hp)
      (hbase 5 (by simp)) Nat.prime_three (by decide) (hbase 3 (by simp)) hd (by decide)
  have h3res : ∀p ∈ P,p ≠ 3 → p ≠ 5 → p%3=1 := by
    intro p hp hp3 hp5
    exact simple_mod_three hn (hbase 3 (by simp)) (hbase 5 (by simp))
      (hpinfo hp).1 (hPexp hp) hp3 hp5
  have h31 : 31 ∉ P := by
    intro hp
    have h := small_extra_cutoff hn hbase (hpinfo hp).1 (hPexp hp) (by decide)
    omega
  let b := decide (127 ∈ n.primeFactors)
  have h127 : b=false → 127 ∉ P := by
    intro hb hp
    have hmem := (hpinfo hp).1
    simp [b,hmem] at hb
  have h7gap : ∀p ∈ P,7 ∣ p+1 → (if b then 1777 else 223) ≤ p := by
    intro p hp hd
    by_cases hmem : 127 ∈ n.primeFactors
    · simp only [b,hmem,decide_true,↓reduceIte]
      exact source7_gap_with127 hn (Or.inr rfl) hs hbase
        (hsimp 127 hmem (by decide) (by decide)) (hpinfo hp).1 hd
    · simp only [b,hmem,decide_false,Bool.false_eq_true,↓reduceIte]
      exact source7_gap hn (Or.inr rfl) hs hbase (hpinfo hp).1 hd
  have h37gap : ∀p ∈ P,37 ∣ p+1 → 8287 ≤ p :=
    fun p hp hd => source37_gap hn (Or.inr rfl) hs hbase (hpinfo hp).1 hd
  exact table257 P b ha he hP E h3source h3res h31 h127 h7gap h37gap
    Leaf257.terminal_leaf257_bound

/-- The same conditional result in bounded-exponent form. -/
theorem near_saturated257_a_le23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (hbase : ∀ q ∈ ({3,5,7,19,37} : Finset ℕ), n.factorization q=1)
    (he : 4 ≤ n.factorization 257) : n.factorization 2 ≤ 23 := by
  by_contra h
  exact exclude257_19_37 hn hs hbase (by omega) he

/-- A disjunction which keeps the missing19 and missing37 cases explicit. -/
theorem branch257_alternatives {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (hbase : ∀ q ∈ ({3,5,7} : Finset ℕ), n.factorization q=1)
    (he : 4 ≤ n.factorization 257) :
    19 ∉ n.primeFactors ∨ 37 ∉ n.primeFactors ∨ n.factorization 2 ≤ 23 := by
  by_cases h19 : 19 ∈ n.primeFactors
  · by_cases h37 : 37 ∈ n.primeFactors
    · right; right
      apply near_saturated257_a_le23 hn hs _ he
      intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl
      · exact hbase 3 (by simp)
      · exact hbase 5 (by simp)
      · exact hbase 7 (by simp)
      · exact simple_of_unique_repeated hn hs h19 (by decide) (by decide)
      · exact simple_of_unique_repeated hn hs h37 (by decide) (by decide)
    · exact Or.inr (Or.inl h37)
  · exact Or.inl h19
end ExceptionalFiveBranch

namespace ExceptionalFiveBranch
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Adapted from @RubberDuckDebug316, PR45724 `exhausted`, immutable commit
79ced8c12590b711aaa91792e03a038b064394a6. The repeated odd component contributes
one additional factor2 beyond a full simple-component dyadic budget. -/
theorem exhausted_core {m z e : ℕ} {P A : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (zp : z.Prime) (z2 : z≠2)
    (Ain : A⊆P) (full : 2^(m+1)∣∏ p∈A,(p+1))
    (E : (2^m+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(m+1)*z^e*(∏ p∈P,p)) : False := by
  have even : 2∣1+z^e := by
    have odd := (zp.odd_of_ne_two z2).pow (n:=e)
    rw [add_comm]
    exact even_iff_two_dvd.mp odd.add_one
  have lower := full.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) Ain)
  have dv := (mul_dvd_mul even lower).mul_left (2^m+1)
  rw [←mul_assoc,E,Nat.mul_comm 2 (2^(m+1)),Nat.mul_assoc (2^(m+1))] at dv
  have h := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(m+1)) dv
  rcases Nat.prime_two.dvd_mul.mp h with dz|dp
  · exact z2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two zp).mp (Nat.prime_two.dvd_of_dvd_pow dz)).symm
  · obtain ⟨p,hp,h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp dp
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2p).symm

/-- The low dyadic exponent8 is impossible for the same five simple primes. -/
theorem exclude257_a8 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (hbase : ∀ q∈({3,5,7,19,37}:Finset ℕ),n.factorization q=1)
    (ha : n.factorization 2=8) : False := by
  classical
  have hz := (hs 257).mpr rfl
  have hzmem : 257∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz.1, (dvd_pow_self 257 (by decide : 2≠0)).trans hz.2.2,hn.2.ne'⟩
  have hsimp : ∀p∈n.primeFactors,p≠2 → p≠257 → n.factorization p=1 :=
    fun p hp hp2 hpz => simple_of_unique_repeated hn hs hp hp2 hpz
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzmem (by decide) hsimp
  apply exhausted_core hP (by norm_num : Nat.Prime 257) (by decide)
    (A := {3,5,7,19,37}) _ _ E
  · intro p hp
    have hmem : p∈n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [hbase p hp]; decide)
    have hp2 : p≠2 := by intro h; subst p; norm_num at hp
    have hp257 : p≠257 := by intro h; subst p; norm_num at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2,hmem⟩,by simpa using hp257⟩
  · rw [ha]
    decide +kernel

/-- Small core exponents2 and3 respectively oversupply the simple primes5 and3. -/
theorem core257_four_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (h3 : n.factorization 3=1) (h5 : n.factorization 5=1) :
    4≤n.factorization 257 := by
  have hz := (hs 257).mpr rfl
  have hzmem : 257∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz.1, (dvd_pow_self 257 (by decide : 2≠0)).trans hz.2.2,hn.2.ne'⟩
  have he2 : 2≤n.factorization 257 := (hz.1.pow_dvd_iff_le_factorization hn.2.ne').mp hz.2.2
  by_contra he4
  have hcases : n.factorization 257=2 ∨ n.factorization 257=3 := by omega
  rcases hcases with he|he
  · have hd := component_dvd hn hzmem
    rw [he] at hd
    exact simple_square_not_dvd hn (by norm_num : Nat.Prime 5) (by decide) h5
      ((by decide : 5^2∣1+257^2).trans hd)
  · have hd := component_dvd hn hzmem
    rw [he] at hd
    exact simple_square_not_dvd hn Nat.prime_three (by decide) h3
      ((by decide : 3^2∣1+257^3).trans hd)

/-- Actual exceptional257 dichotomy. This does not exclude the branches missing
19 or37; it removes their simultaneous presence when3,5,7 divide n. -/
theorem exceptional257_missing19_or37 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (ha : n.factorization 2%16=8) :
    ¬19∣n ∨ ¬37∣n := by
  classical
  by_contra h
  push Not at h
  obtain ⟨h19,h37⟩ := h
  have hbase : ∀q∈({3,5,7,19,37}:Finset ℕ),n.factorization q=1 := by
    intro q hq
    have hp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> norm_num
    have hd : q∣n := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl <;> assumption
    have hq2 : q≠2 := by intro h; subst q; norm_num at hq
    have hq257 : q≠257 := by intro h; subst q; norm_num at hq
    exact simple_of_unique_repeated hn hs (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩) hq2 hq257
  have he := core257_four_le hn hs (hbase 3 (by simp)) (hbase 5 (by simp))
  have hb := near_saturated257_a_le23 hn hs hbase he
  exact exclude257_a8 hn hs hbase (by omega)

/-- The desk-facing form:3 is forced by the simple component5+1=6. -/
theorem exceptional257_dichotomy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (h5 : 5∣n) (h7 : 7∣n) (ha : n.factorization 2%16=8) :
    ¬19∣n ∨ ¬37∣n := by
  have h5mem : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h5,hn.2.ne'⟩
  have he5 := simple_of_unique_repeated hn hs h5mem (by decide) (by decide)
  have h3mem := simple_successor_mem hn h5mem he5 Nat.prime_three (by decide) (by decide)
  exact exceptional257_missing19_or37 hn hs (Nat.dvd_of_mem_primeFactors h3mem) h5 h7 ha
end ExceptionalFiveBranch
