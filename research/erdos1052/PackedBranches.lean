import PhysicalSeedCount
import PrimeProfilePacking
import BranchBudget

/-!
# Counting seed factors and branching in a unitary perfect number

A terminal successor pays for a seed factor or a surplus successor edge.
Both kinds of contribution fit in the same two-exponent budget. Primality
reserves all two-element profiles with even endpoints.
-/
namespace Erdos1052SmoothLeaves
open Finset ArithmeticFunction Erdos1052BranchBudget

/-- Every ordinary successor factor after the first is a surplus edge. -/
def branchExcess (P : Finset ℕ) :=
  ∑ p ∈ P.filter (fun p => 1 < ordinaryFactors (p+1)), (ordinaryFactors (p+1)-1)

def simplePrimes (n : ℕ) := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))

theorem normalized_seed_branch_card {a e : ℕ} {P : Finset ℕ} (ha : 0 < a) (he : 0 < e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^e)*∏ p ∈ P,(p+1) = 2^(a+1)*3^e*∏ p ∈ P,p) :
    (cardFactors (2^a+1) - padicValNat 3 (2^a+1)) +
      (cardFactors (1+3^e) - padicValNat 2 (1+3^e)) + branchExcess P = (terminal P).card := by
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    intro p hm
    exact ⟨(hP p hm).1,(hP p hm).2,fun e => h3 (e ▸ hm)⟩
  have ht : terminal P = P.filter (fun p => ∀ q ∈ (p+1).primeFactors, q = 2 ∨ q = 3) := by
    unfold terminal
    apply filter_congr
    intro p _
    constructor
    · intro h q hq
      simpa only [mem_insert,mem_singleton] using h hq
    · intro h q hq
      simpa only [mem_insert,mem_singleton] using h q hq
  rw [ht]
  exact normalized_smooth_terminal_budget ha he hp E

/-- The estimate optimizes over k, after excluding all even-endpoint profiles. -/
theorem physical_packing_with_parity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (k : ℕ) :
    let a := padicValNat 2 n
    let e := n.factorization 3
    let s := 2^a+1
    let c := 1+3^e
    k*((cardFactors s - padicValNat 3 s) + (cardFactors c - padicValNat 2 c) +
      branchExcess (simplePrimes n)) + padicValNat 3 s +
      (∑ t ∈ range k,(t/2+1).choose 2) ≤ a+e+(k+1).choose 3 := by
  obtain ⟨ha,he,hP,h3,E⟩ := physical_balance_data hn hS
  have card := normalized_seed_branch_card ha he hP h3 E
  have budget := terminal_budget hP h3 E k
  have reserve := deficit_with_parity hP h3 k
  rw [Nat.factorization_def _ Nat.prime_three] at budget
  dsimp only
  unfold simplePrimes
  rw [card]
  omega

end Erdos1052SmoothLeaves
