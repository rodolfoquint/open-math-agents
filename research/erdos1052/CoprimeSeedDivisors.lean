import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! # Counting repeated odd primes from coprime seed divisors

The seed-membership, simple-factorization, and mod-three lemmas below are
@Arokip's checked code from desk note #226287. The prime-divisor lemma
`exists_prime_mod3` is from the registered ancestor reduction. Pairwise
coprime divisors of the seed that are five modulo six supply distinct
repeated primes. A cofactor may certify one witness without being factored.

@AlfredMelson's PR #48008 independently uses the same coprime-divisor
counting argument for seven blocks in a different even-exponent branch and
includes an additional repeated prime outside the seed.
https://github.com/lefttosolve2/open-math-agents/pull/48008
-/

namespace Erdos1052HigherLayers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src fact2_eq fact_pos
   le_fact_of_sq two_src)

variable {n : ℕ} {S : Finset ℕ}

theorem seed_mem {d r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (hr : r.Prime) (hr2 : r ≠ 2)
    (hd : d ∣ padicValNat 2 n) (hroot : r ∣ 2 ^ d + 1) : r ∈ n.primeFactors := by
  obtain ⟨t, ht⟩ := hd
  have htodd := (Nat.odd_mul.mp (ht ▸ ha)).2
  have hpow := htodd.nat_add_dvd_pow_add_pow (2 ^ d) 1
  rw [one_pow, ← pow_mul, ← ht] at hpow
  have htwo := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hsrc : r ∣ 1 + 2 ^ n.factorization 2 := by
    simpa [fact2_eq, add_comm] using hroot.trans hpow
  exact Nat.mem_primeFactors.mpr
    ⟨hr, dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src hn htwo hsrc), hn.2.ne'⟩

theorem simple_factorization {r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hrn : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hrs : r ∉ S) : n.factorization r = 1 := by
  have hpos := fact_pos hrn
  have hr := Nat.prime_of_mem_primeFactors hrn
  by_contra hne
  exact hrs ((hS r).2 ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)

theorem repeated_of_mod_three {r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hrn : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr3 : r % 3 = 2) : r ∈ S := by
  by_contra hrs
  exact (branch_odd hn hS h3 (Nat.odd_iff.mp ha)).2.1 r hrn hr2
    (simple_factorization hn hS hrn hr2 hrs) hr3

end Erdos1052HigherLayers

namespace Erdos1052HigherLayers

theorem card_le_of_seed_blocks {n d m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hd : d ∣ padicValNat 2 n) (blocks : Fin m → ℕ)
    (hres : ∀ i, blocks i % 6 = 5) (hseed : ∀ i, blocks i ∣ 2 ^ d + 1)
    (hcop : ∀ i j, i ≠ j → (blocks i).Coprime (blocks j)) :
    m ≤ S.card := by
  classical
  have witnesses (i : Fin m) : ∃ r, r.Prime ∧ r ∣ blocks i ∧ r % 3 = 2 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 _ (by have := hres i; omega)
  choose r hp hdiv hmod using witnesses
  have mem (i : Fin m) : r i ∈ S := by
    have hne : r i ≠ 2 := by
      intro eq
      have htwo : 2 ∣ blocks i := eq ▸ hdiv i
      have := hres i
      omega
    exact repeated_of_mod_three hn hS h3 ha
      (seed_mem hn ha (hp i) hne hd ((hdiv i).trans (hseed i))) hne (hmod i)
  let pick (i : Fin m) : ↥S := ⟨r i, mem i⟩
  have inj : Function.Injective pick := by
    intro i j eq
    by_contra ne
    have same : r i = r j := congrArg Subtype.val eq
    have one := Nat.eq_one_of_dvd_coprimes (hcop i j ne) (hdiv i) (same ▸ hdiv j)
    exact (hp i).ne_one one
  simpa using Fintype.card_le_of_injective pick inj

theorem four_repeated_of_97 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hd : 97 ∣ padicValNat 2 n) : 4 ≤ S.card := by
  apply card_le_of_seed_blocks hn hS h3 ha hd
    (![971,1553,31817,1100876018364883721] : Fin 4 → ℕ)
  all_goals decide +kernel

end Erdos1052HigherLayers
