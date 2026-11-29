import PhysicalSoleFive
import FiveSupplierResidues

/-!
# Forbidden divisors of both exponents when five is the sole repeated odd prime

Combine the checked #44600 support projection with the independent modular
certificates. The quinary exclusions need no assumed lower bound on the
quinary exponent. Similarly the forbidden half-exponents themselves imply
the binary lower threshold in #44600.
-/
namespace Erdos1052FiveOrders
open SoleFiveForcing
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)

theorem physical_quinary_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Odd (n.factorization 5))
    (ha : 20 ≤ padicValNat 2 n) :
    let e := n.factorization 5
    ¬ (661 ∣ e ∨ 21157 ∣ e ∨ 100357 ∣ e ∨ 120817 ∣ e) := by
  dsimp only
  intro hit
  have ep : 0 < n.factorization 5 := Nat.pos_of_ne_zero (by rintro hz; simp [hz] at he)
  have eb : 283 < n.factorization 5 := by
    rcases hit with h | h | h | h <;> have hv := Nat.le_of_dvd ep h <;> omega
  obtain ⟨_,p61⟩ := thirtySeven_and_sixtyOne_mem hn hS he ha eb
  obtain ⟨hP,_,E⟩ := setup hn hS
  exact quinary_divisor_exclusions he hP E p61 hit

theorem physical_binary_exclusions {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Odd (n.factorization 5))
    (eb : 283 < n.factorization 5) (ha : padicValNat 2 n = 2*t) (ht : Odd t) :
    ¬ (2579 ∣ t ∨ 4129 ∣ t ∨ 16529 ∣ t ∨ 17291 ∣ t) := by
  intro hit
  have tp : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht)
  have ab : 20 ≤ padicValNat 2 n := by
    rcases hit with h | h | h | h <;> have hv := Nat.le_of_dvd tp h <;> omega
  obtain ⟨p37,p61⟩ := thirtySeven_and_sixtyOne_mem hn hS he ab eb
  obtain ⟨hP,_,E⟩ := setup hn hS
  rw [ha] at E
  exact binary_divisor_exclusions ht hP E p37 p61 hit

theorem physical_supplier_gcd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Odd (n.factorization 5))
    (ha : 20 ≤ padicValNat 2 n) (eb : 283 < n.factorization 5) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    Nat.Coprime 457653 (2^a+1) ∧ 3 ∣ 1+5^e ∧ Nat.Coprime 152551 (1+5^e) ∧
      ∀ p ∈ ordinaryPrimes n, Nat.gcd 457653 (p+1) = successorGcd p := by
  obtain ⟨_,_,_,p13,_,_,p37,p61,p73,_,_⟩ := forced_support hn hS he ha eb
  obtain ⟨hP,_,E⟩ := setup hn hS
  exact normalized_supplier_gcd he hP E p13 p37 p61 p73

end Erdos1052FiveOrders
