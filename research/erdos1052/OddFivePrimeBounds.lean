import FiveHigherHalf
import OddFiveRestrictions

/-!
# Prime factors of both exponents are large

Suppose n is unitary perfect, 5 is the only repeated odd prime, and its
exponent e is odd. The exponent of 2 is twice an odd t. Both t and e are at
least 307 and have no prime divisor below 307. Thus the exponent of 2 is at
least 614. Four higher divisors on each side are also excluded. The result
is a necessary condition for this branch of Erdős 1052.
-/
namespace Erdos1052FiveOrders

theorem physical_prime_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Odd (n.factorization 5)) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    let t := a/2
    a=2*t ∧ Odd t ∧ 614 ≤ a ∧ 307 ≤ t ∧ 307 ≤ e ∧
      (∀ p, p.Prime → p ∣ t ∨ p ∣ e → 307 ≤ p) ∧
      (¬ (2579 ∣ t ∨ 4129 ∣ t ∨ 16529 ∣ t ∨ 17291 ∣ t)) ∧
      ¬ (661 ∣ e ∨ 21157 ∣ e ∨ 100357 ∣ e ∨ 120817 ∣ e) := by
  obtain ⟨ha,ht,_,eb,_,qe,binary,quinary⟩ := physical_odd_five_restrictions hn hS he
  obtain ⟨ab,qt⟩ := physical_higher_half_prime_bound hn hS he
  dsimp only
  exact ⟨ha,ht,ab,by omega,eb,fun p hp hd => hd.elim (qt p hp) (qe p hp),binary,quinary⟩

end Erdos1052FiveOrders
