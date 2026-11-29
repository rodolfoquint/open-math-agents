import PackedBranches
import EvenDeficitCube

/-!
# A square bound for the ordinary prime factors from both component successors

For any unitary perfect number with sole repeated odd prime 3, write
a=v₂(n), e=v₃(n). If a+e≤m³ then the combined number of ordinary seed
factors and surplus branches is at most m². This estimate holds with no
congruence condition on either exponent. The requested uniform bound in
the H3 of reduction #44646 still requires control independent of a and e.
-/
namespace Erdos1052SmoothLeaves
open ArithmeticFunction Erdos1052EvenDeficit

theorem physical_cubic_family {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (m : ℕ) :
    let a := padicValNat 2 n
    let e := n.factorization 3
    let s := 2^a+1
    let c := 1+3^e
    2*m*((cardFactors s - padicValNat 3 s) + (cardFactors c - padicValNat 2 c) +
      branchExcess (simplePrimes n)) + padicValNat 3 s ≤ a+e+m^3 := by
  have h := physical_packing_with_parity hn hS (2*m)
  dsimp only at h ⊢
  have id := choose_three_eq_cube_add_savings m
  unfold evenSavings at id
  omega

theorem physical_square_bound {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (hm : 0 < m)
    (hB : padicValNat 2 n + n.factorization 3 ≤ m^3) :
    let s := 2^(padicValNat 2 n)+1
    let c := 1+3^(n.factorization 3)
    (cardFactors s - padicValNat 3 s) + (cardFactors c - padicValNat 2 c) +
      branchExcess (simplePrimes n) ≤ m^2 :=
  roots_le_square hm hB (physical_packing_with_parity hn hS (2*m))

/-- Direct specialization to the quantity used in the high-three assignment. -/
theorem physical_binary_square_bound {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (hm : 0 < m)
    (hB : padicValNat 2 n + n.factorization 3 ≤ m^3) :
    let s := 2^(padicValNat 2 n)+1
    cardFactors s - padicValNat 3 s ≤ m^2 := by
  have h := physical_square_bound hn hS hm hB
  dsimp only at h ⊢
  omega

end Erdos1052SmoothLeaves
