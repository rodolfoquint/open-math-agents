import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
The elementary support identity below uses Mathlib's factorization-sum formula.
Its normalized and physical specializations use the seed-squarefreeness and
single-core balance proved in the registered @Dugongue/@adammcarter framework.
These are exact counting interfaces, not uniform support bounds.
-/

namespace Erdos1052SeedSupport

open Finset ArithmeticFunction

/-- Retain multiplicities outside one distinguished factor, including at N=0. -/
theorem cardFactors_eq_factorization_add_sum (N q : ℕ) :
    cardFactors N = N.factorization q +
      ∑ p ∈ N.primeFactors.erase q, N.factorization p := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  by_cases hq : q ∈ N.primeFactors
  · exact (Finset.sum_erase_add _ _ hq).symm.trans (Nat.add_comm _ _)
  · have hz : N.factorization q = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using hq
    simp [Finset.erase_eq_of_notMem hq, hz]

/-- Weighted version: no squarefreeness assumption is needed. -/
theorem cardFactors_sub_padicVal_eq_sum {N q : ℕ} (hq : q.Prime) :
    cardFactors N - padicValNat q N =
      ∑ p ∈ N.primeFactors.erase q, N.factorization p := by
  rw [cardFactors_eq_factorization_add_sum N q, Nat.factorization_def N hq]
  omega

theorem cardFactors_sub_padicVal_eq_card {N q : ℕ} (hq : q.Prime)
    (hsimple : ∀ p ∈ N.primeFactors.erase q, N.factorization p = 1) :
    cardFactors N - padicValNat q N = (N.primeFactors.erase q).card := by
  rw [cardFactors_sub_padicVal_eq_sum hq]
  calc
    _ = ∑ p ∈ N.primeFactors.erase q, 1 := sum_congr rfl hsimple
    _ = _ := by simp

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- In a one-repeated-three normalized balance, every seed factor other than
three has multiplicity one. The coefficient K' is arbitrary. -/
theorem normalized_seed_factorization_one {a e K' : ℕ} {P : Finset ℕ}
    (ha : 0 < a) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*K'*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ∀ p ∈ (2^a+1).primeFactors.erase 3, (2^a+1).factorization p = 1 := by
  have hk := prime_dvd_prime_pow (e := e) Nat.prime_three
  obtain ⟨_,_,_,_,square,_,_,_⟩ := facts hP hk E
  intro p hp
  obtain ⟨hp3,hpm⟩ := mem_erase.mp hp
  have hprime := Nat.prime_of_mem_primeFactors hpm
  have hd := Nat.dvd_of_mem_primeFactors hpm
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2^a := dvd_pow_self _ (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right hpow).mpr hd
    norm_num at this
  have hn0 : (2 : ℕ)^a+1 ≠ 0 := Nat.succ_ne_zero _
  have hpos := hprime.factorization_pos_of_dvd hn0 hd
  have hsmall : ¬ 2 ≤ (2^a+1).factorization p := by
    intro h
    have hs := square p hprime hp2 (by simpa using hp3)
    exact hs (by simpa only [pow_two] using
      (hprime.pow_dvd_iff_le_factorization hn0).mpr h)
  omega

theorem normalized_seed_support_count {a e K' : ℕ} {P : Finset ℕ}
    (ha : 0 < a) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*K'*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) :
    cardFactors (2^a+1) - padicValNat 3 (2^a+1) =
      ((2^a+1).primeFactors.erase 3).card :=
  cardFactors_sub_padicVal_eq_card Nat.prime_three
    (normalized_seed_factorization_one ha hP E)

/-- The exact support count for an actual unitary perfect number with sole
repeated odd prime three; no exponent congruence or finite sieve is used. -/
theorem physical_seed_support_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) :
    cardFactors (2^(padicValNat 2 n)+1) -
        padicValNat 3 (2^(padicValNat 2 n)+1) =
      ((2^(padicValNat 2 n)+1).primeFactors.erase 3).card := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have pos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun h => hr3 ((hS r).mp
      ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3d : 3 ∣ n := dvd_trans (by decide : 3 ∣ 3^2) ((hS 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3d,hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  have ha := Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn)
  rw [Nat.factorization_def n Nat.prime_two] at E ha
  exact normalized_seed_support_count ha hP E

end Erdos1052SeedSupport
