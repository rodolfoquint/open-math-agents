import SeedDonors
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1

/-! # A large prime in the registered singleton residue family

For the exceptional family in the registered H2, take the set of repeated
odd primes to be exactly {65537}. Then some prime factor is at least 3014701
and the exponent of 2 equals sixteen times an odd t with even valuation at
65537. These conditions still leave the uniform upper bound unresolved.

Reproduction uses the two sibling source files and the registered reductions
from open-math-agents at 7622db9032da130a162e2aa48e86dbee985f8a63.
These three files require Lean 4.33.1 and the formal-conjectures pin
9097e2f90e66d2f6244209cb1c07f7120d17ec53.

Uses the registered no-five-chain bound of @adammcarter through its original import;
no ancestor proof is copied here. -/

namespace SeedParity

theorem sparse_singleton_inputs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∣ n) (h4 : 4 ∣ padicValNat 2 n)
    (hS : ∀ p, p ∈ ({65537} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hall : ∀ N : Finset ℕ, ({65537} : Finset ℕ) ⊆ N →
      (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) :
    65537 ∣ 2 ^ padicValNat 2 n + 1 ∧ 16 ≤ padicValNat 2 n ∧
    2 ∈ n.primeFactors ∧ n.factorization 3 = 1 ∧ n.factorization 5 = 1 ∧
    4 ∣ n.factorization 2 ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q = 65537) := by
  have hN : ∀ z ∈ ({65537} : Finset ℕ), z.Prime ∧ 128 ≤ z ∧
      ({65537} : Finset ℕ).card + 3 ≤ z := by norm_num
  have hΛ : ∏ z ∈ ({65537} : Finset ℕ),
      (((z : ℚ) + 1) / ((z : ℚ) - 2 - (({65537} : Finset ℕ).card : ℚ))) ≤
      2101 / 2097 := by norm_num
  obtain ⟨⟨z, hz, hseed, _⟩, _⟩ := hall {65537} Finset.Subset.rfl hN hΛ
  have hz' : z = 65537 := Finset.mem_singleton.mp hz
  subst z
  have ha : 16 ≤ padicValNat 2 n := by
    by_contra hlt
    have hpow : 2 ^ padicValNat 2 n < 2 ^ 16 := Nat.pow_lt_pow_right (by decide) (by omega)
    have hseedle := Nat.le_of_dvd (Nat.succ_pos _) hseed
    norm_num at hpow
    omega
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({65537} : Finset ℕ) →
      n.factorization r = 1 := by
    intro r hr hr2 hrex
    have hpos : n.factorization r ≠ 0 := Finsupp.mem_support_iff.mp hr
    have hnot : ¬ r ^ 2 ∣ n := fun hsq =>
      hrex ((hS r).mpr ⟨Nat.prime_of_mem_primeFactors hr, hr2, hsq⟩)
    have hlt := mt ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hn.2.ne').mpr hnot
    omega
  have h5 : 5 ∣ n := by
    by_contra h5
    have hbound := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1.two_adic_le_nine_of_no_five_chain
      hn hN hΛ hs (fun hd _ _ _ _ _ _ => h5 hd)
    omega
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3, hn.2.ne'⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn.2.ne'⟩
  refine ⟨hseed, ha, h2mem, hs 3 h3mem (by decide) (by simp),
    hs 5 h5mem (by decide) (by simp), ?_, ?_⟩
  · simpa only [Nat.factorization_def _ Nat.prime_two] using h4
  · intro q hq hq2 hqdiv
    exact Finset.mem_singleton.mp ((hS q).mpr ⟨hq, hq2, hqdiv⟩)

/-- Necessary conditions for the singleton slice of the registered residue step. -/
theorem registered_singleton_frontier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : 3 ∣ n) (h4 : 4 ∣ padicValNat 2 n)
    (hS : ∀ p, p ∈ ({65537} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hall : ∀ N : Finset ℕ, ({65537} : Finset ℕ) ⊆ N →
      (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) :
    (∃ t : ℕ, padicValNat 2 n = 16*t ∧ Odd t ∧ Even (t.factorization 65537)) ∧
      ∃ p ∈ n.primeFactors, 3014701 ≤ p := by
  obtain ⟨_,_,h2,he3,he5,ha,hrep⟩ := sparse_singleton_inputs hn h3 h4 hS hall
  simpa only [Nat.factorization_def _ Nat.prime_two] using
    singleton_frontier hn h2 he3 he5 ha hrep

end SeedParity
