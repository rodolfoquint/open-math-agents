import FiveHalfPrime
import FiveExponentFactors

/-!
# Unconditional restrictions in the odd-exponent, sole-five case

For a unitary perfect number with 5 the sole repeated odd prime, write
a=v₂(n) and e=v₅(n). If e is odd, a is twice an odd number t. Every prime
factor of t is at least 211 and every prime factor of e is at least 307.
In particular a≥422 and e≥307. There are also eight excluded divisors
above these thresholds. The uniform upper bound for a remains open.

This combines the #12506 exponent sieve, the #44600 support theorem and
the checked successor chains and finite binary-exponent arguments.
-/
namespace Erdos1052FiveOrders
open SoleFiveForcing SoleFiveParameters

theorem physical_odd_five_restrictions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Odd (n.factorization 5)) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    let t := a/2
    a=2*t ∧ Odd t ∧ 422 ≤ a ∧ 307 ≤ e ∧
      (∀ p, p.Prime → p ∣ t → 211 ≤ p) ∧
      (∀ p, p.Prime → p ∣ e → 307 ≤ p) ∧
      (¬ (2579 ∣ t ∨ 4129 ∣ t ∨ 16529 ∣ t ∨ 17291 ∣ t)) ∧
      ¬ (661 ∣ e ∨ 21157 ∣ e ∨ 100357 ∣ e ∨ 120817 ∣ e) := by
  obtain ⟨eb,am⟩ := parameters hn hS he
  obtain ⟨ab,prime_lower⟩ := physical_half_prime_bound hn hS he
  have ha : padicValNat 2 n = 2*(padicValNat 2 n /2) := by omega
  have ht : Odd (padicValNat 2 n /2) := Nat.odd_iff.mpr (by omega)
  exact ⟨ha,ht,ab,exponent_ge307 hn hS he,prime_lower,
    fun _ hp hd => exponent_prime_divisor_ge307 hn hS he hp hd,
    physical_binary_exclusions hn hS he eb ha ht,physical_quinary_exclusions hn hS he (by omega)⟩

theorem physical_odd_five_gcd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Odd (n.factorization 5)) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    Nat.Coprime 457653 (2^a+1) ∧ 3 ∣ 1+5^e ∧ Nat.Coprime 152551 (1+5^e) ∧
      ∀ p ∈ ordinaryPrimes n, Nat.gcd 457653 (p+1) = successorGcd p := by
  obtain ⟨ab,_⟩ := physical_half_prime_bound hn hS he
  exact physical_supplier_gcd hn hS he (by omega) (exponent_gt_283 hn hS he)

end Erdos1052FiveOrders
