import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
import Mathlib

/-!
# Necessary bounds and seed eligibility for the five small cores

For every unitary perfect number, the number of nonseed prime factors and
the total dyadic charge of any subset of these primes are at most a+1.
Thus a uniform bound for the original exponent a implies uniform bounds
for both residual quantities in the five-core reduction.

Among the five candidates 7, 11, 17, 19 and 31 only 17 can be a seed prime
for even a. It divides the seed exactly when a is four modulo eight.

The unitary product formula and odd-prime count are due to @adammcarter.
The subset bound also appears in @AtTheGallows's SuccessorBudgets argument
in PR #44492. Gaining uniform control of the quantities is still open.
-/

namespace Erdos1052Supply

theorem seventeen_dvd_seed_iff (a : ℕ) : 17 ∣ 2^a+1 ↔ a%8=4 := by
  have period : (2:ℕ)^8 ≡ 1 [MOD 17] := by decide
  have hp : 2^a ≡ 2^(a%8) [MOD 17] := by
    calc
      2^a = 2^(8*(a/8)+a%8) := by rw [Nat.div_add_mod]
      _ = (2^8)^(a/8)*2^(a%8) := by rw [pow_add, pow_mul]
      _ ≡ 1^(a/8)*2^(a%8) [MOD 17] := (period.pow _).mul_right _
      _ = 2^(a%8) := by simp
  rw [(hp.add_right 1).dvd_iff (dvd_refl 17)]
  have h : a%8 < 8 := Nat.mod_lt _ (by decide)
  generalize a%8 = r at *
  interval_cases r <;> decide

/-- Among the five small repeated cores on the H3 desk, only 17
can divide an even dyadic seed, and its exponent class is exact. -/
theorem five_core_seed_iff {a z : ℕ} (ha : Even a)
    (hz : z ∈ ({7,11,17,19,31} : Finset ℕ)) :
    z ∣ 2^a+1 ↔ z=17 ∧ a%8=4 := by
  constructor
  · intro hd
    have hP : z.Prime ∧ z ≠ 2 := by
      fin_cases hz <;> decide
    have hm := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even
      (p := 2) hP.1 hP.2 ha (by rwa [Nat.add_comm])
    have he : z=17 := by fin_cases hz <;> norm_num at *
    exact ⟨he, (seventeen_dvd_seed_iff _).mp (he ▸ hd)⟩
  · rintro ⟨rfl, hc⟩
    exact (seventeen_dvd_seed_iff _).mpr hc

end Erdos1052Supply

namespace Erdos1052RegisteredForest

theorem subset_component_charge_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ n.primeFactors) :
    (∑ p ∈ U, padicValNat 2 (1 + p ^ n.factorization p)) ≤
      padicValNat 2 n + 1 := by
  have hbudget :
      (∑ p ∈ U, (1 + p ^ n.factorization p).factorization 2) ≤
        (2 : ℕ).factorization 2 + n.factorization 2 := by
    calc
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 :=
        Finset.sum_le_sum_of_subset hU
      _ = (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 :=
        (Nat.factorization_prod_apply (fun _ _ => by omega)).symm
      _ = _ := by
        rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
          Nat.factorization_mul (by decide) hn.2.ne']
        rfl
  simpa [Nat.factorization_def _ Nat.prime_two, Nat.add_comm] using hbudget

theorem nonseed_cut_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (z : ℕ) :
    let a := padicValNat 2 n
    let Q := (n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2 ^ a + 1)
    Q.card ≤ a + 1 ∧
      (∑ q ∈ Q.filter (fun q => 2 * q ≤ 1 + z ^ n.factorization z),
        padicValNat 2 (1 + q ^ n.factorization q)) ≤ a + 1 := by
  dsimp only
  constructor
  · exact (Finset.card_le_card (by
      intro p hp
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2,
          (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).1⟩)).trans
        (OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn)
  · apply subset_component_charge_le hn
    intro p hp
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2

theorem nonseed_cut_bounds_of_binary_bound {n A : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n ≤ A) (z : ℕ) :
    let a := padicValNat 2 n
    let Q := (n.primeFactors.erase 2).filter (fun q => ¬ q ∣ 2 ^ a + 1)
    Q.card ≤ A + 1 ∧
      (∑ q ∈ Q.filter (fun q => 2 * q ≤ 1 + z ^ n.factorization z),
        padicValNat 2 (1 + q ^ n.factorization q)) ≤ A + 1 := by
  have h := nonseed_cut_bounds hn z
  exact ⟨h.1.trans (Nat.add_le_add_right ha 1),
    h.2.trans (Nat.add_le_add_right ha 1)⟩

end Erdos1052RegisteredForest
