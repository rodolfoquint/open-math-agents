import OMAReductions.R_Erdos1052_erdos_1052_R1

/-!
Small sharpness checks for the seed/nonseed decomposition. The 87360 proof uses
@adammcarter's registered R1 unitary-divisor product identity, not the
admitted FormalConjectures example. These are tests, not a new UPN discovery.
-/
namespace Erdos1052SupplySharpness
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

theorem primeFactorsList_60 : Nat.primeFactorsList 60 = [2, 2, 3, 5] := by decide +kernel

theorem primeFactorsList_87360 :
    Nat.primeFactorsList 87360 = [2, 2, 2, 2, 2, 2, 3, 5, 7, 13] := by decide +kernel

theorem fact60 (p : ℕ) : Nat.factorization 60 p = [2, 2, 3, 5].count p := by
  rw [← Nat.primeFactorsList_count_eq, primeFactorsList_60]

theorem fact87360 (p : ℕ) :
    Nat.factorization 87360 p = [2, 2, 2, 2, 2, 2, 3, 5, 7, 13].count p := by
  rw [← Nat.primeFactorsList_count_eq, primeFactorsList_87360]

theorem support60 : Nat.primeFactors 60 = {2, 3, 5} := by
  simp [Nat.primeFactors, primeFactorsList_60]

theorem support87360 : Nat.primeFactors 87360 = {2, 3, 5, 7, 13} := by
  simp [Nat.primeFactors, primeFactorsList_87360]

theorem upn_of_product {n : ℕ} (hn : 0 < n)
    (h : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    Erdos1052.IsUnitaryPerfect n := by
  have hs := sum_udiv_eq_sum_proper_add hn.ne'
  rw [sum_udiv_eq_prod hn.ne', h] at hs
  exact ⟨by omega, hn⟩

theorem upn60 : Erdos1052.IsUnitaryPerfect 60 := by
  apply upn_of_product (by norm_num)
  rw [support60]
  norm_num [fact60]

theorem upn87360 : Erdos1052.IsUnitaryPerfect 87360 := by
  apply upn_of_product (by norm_num)
  rw [support87360]
  norm_num [fact87360]

/-- The a=2 case has one odd nonseed prime, namely 3. -/
theorem sharp60 :
    Erdos1052.IsUnitaryPerfect 60 ∧ Nat.factorization 60 2 = 2 ∧
    2 ^ Nat.factorization 60 2 + 1 = 5 ∧
    (Nat.primeFactors 60).filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ Nat.factorization 60 2 + 1) = {5} ∧
    (Nat.primeFactors 60).erase 2 \
      (Nat.primeFactors 60).filter (fun p => p ≠ 2 ∧ p ∣ 2 ^ Nat.factorization 60 2 + 1) = {3} := by
  refine ⟨upn60, ?_⟩
  norm_num [fact60, support60, Finset.filter_insert, Finset.filter_singleton]

/-- The a=6 case has exactly two odd nonseed primes, namely 3 and 7. -/
theorem sharp87360 :
    Erdos1052.IsUnitaryPerfect 87360 ∧ Nat.factorization 87360 2 = 6 ∧
    2 ^ Nat.factorization 87360 2 + 1 = 65 ∧
    (Nat.primeFactors 87360).filter
      (fun p => p ≠ 2 ∧ p ∣ 2 ^ Nat.factorization 87360 2 + 1) = {5, 13} ∧
    (Nat.primeFactors 87360).erase 2 \
      (Nat.primeFactors 87360).filter
        (fun p => p ≠ 2 ∧ p ∣ 2 ^ Nat.factorization 87360 2 + 1) = {3, 7} := by
  refine ⟨upn87360, ?_⟩
  norm_num [fact87360, support87360, Finset.filter_insert, Finset.filter_singleton]
  decide +kernel

end Erdos1052SupplySharpness
