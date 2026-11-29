import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2

/-!
Physical projections of @DPS0340's registered reduction #44600, at merged commit
41999e5451f8362d8797448456a44fba198b7aa3. The forcing theorem and the physical
3/49 closure argument are already present in that source (`e_odd_forced` and
the beginning of `main`). This module only exposes them as reusable theorems.
The normalized support and balance are @adammcarter's `setup`, on the
Graham framework developed by @Dugongue and @adammcarter.

The hypotheses below do not assume any of #44600's unresolved child statements.
In particular, the evenness of the dyadic exponent and extra congruence sieves
are not needed for this projection.
-/

namespace SoleFiveForcing

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2
  (e_odd_forced)

abbrev ordinaryPrimes (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))

theorem physical_closures {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (heodd : Odd (n.factorization 5)) :
    3 ∈ ordinaryPrimes n ∧
    (∀ p ∈ ordinaryPrimes n, ¬ 3 ∣ p + 1) ∧
    (∀ p ∈ ordinaryPrimes n, ¬ 49 ∣ p + 1) := by
  obtain ⟨hP, _, E⟩ := setup hn hS
  obtain ⟨_, _, _, _, _, S6, S7, S8⟩ := facts hP (hK5 (n.factorization 5)) E
  have h3K : 3 ∣ 1 + 5 ^ n.factorization 5 :=
    (by norm_num : 3 ∣ 1 + 5 ^ 1).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1)
        (e := n.factorization 5) (by rw [mul_one]; exact Nat.odd_iff.mp heodd))
  exact ⟨S7 3 (by norm_num) (by norm_num) (by decide) h3K,
    S8 3 (by norm_num) (by norm_num) (by decide) h3K,
    fun p hp => S6 7 (by norm_num) (by norm_num) (by decide) p hp⟩

theorem forced_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (heodd : Odd (n.factorization 5))
    (ha20 : 20 ≤ padicValNat 2 n) (he283 : 283 < n.factorization 5) :
    ((∀ p ∈ ordinaryPrimes n, ¬ 13 ∣ p + 1) → False) ∧
    3 ∈ ordinaryPrimes n ∧ 7 ∈ ordinaryPrimes n ∧
    13 ∈ ordinaryPrimes n ∧ 19 ∈ ordinaryPrimes n ∧
    31 ∈ ordinaryPrimes n ∧ 37 ∈ ordinaryPrimes n ∧
    61 ∈ ordinaryPrimes n ∧ 73 ∈ ordinaryPrimes n ∧
    79 ∈ ordinaryPrimes n ∧
    (103 ∈ ordinaryPrimes n ∨ 157 ∈ ordinaryPrimes n) := by
  obtain ⟨hP, h5P, E⟩ := setup hn hS
  obtain ⟨h3, h3cl, h49cl⟩ := physical_closures hn hS heodd
  obtain ⟨h13cl, h7, h13, h19, h31, h37, h61, h73, h79, h103_157⟩ :=
    e_odd_forced he283 ha20 hP h5P E h3cl h49cl
  exact ⟨h13cl, h3, h7, h13, h19, h31, h37, h61, h73, h79, h103_157⟩

theorem thirtySeven_and_sixtyOne_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (heodd : Odd (n.factorization 5))
    (ha20 : 20 ≤ padicValNat 2 n) (he283 : 283 < n.factorization 5) :
    37 ∈ ordinaryPrimes n ∧ 61 ∈ ordinaryPrimes n := by
  obtain ⟨_, _, _, _, _, _, h37, h61, _, _, _⟩ :=
    forced_support hn hS heodd ha20 he283
  exact ⟨h37, h61⟩

end SoleFiveForcing
