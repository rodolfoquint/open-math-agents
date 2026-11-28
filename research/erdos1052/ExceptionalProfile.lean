import ExceptionalStructure
import Nineteen257
import Thirteen257

/-! # Forced prime pairs in the exceptional 257 branch

The binary exponent is eight modulo sixteen. Under the sole repeated prime
and factor-five conditions, seven divides n and 37 does not. The remaining
support contains exactly one of 13 and 19. The former forces 79 and the
latter forces 31.

@parton69's earlier `OMA.UnitaryForest.forced257` proves the
theorem that a unitary-perfect n with sole repeated odd prime 257 and
binary exponent at least 24 has factors 3, 5, 7, 19, 31, and 223, and excludes 13.
https://github.com/parton69/open-math-agents/blob/86bee282fa3c169571575977f26d82a06a22b0fc/research/erdos1052/curiosai/Exceptional257.lean
Here `no_eight_257` and the exponent congruence give that threshold, so this
module records a weaker independent profile whose 13 alternative was already
excluded by that prior result. PR #46864 submits the narrower exclusion
of simultaneous 3, 5, 7, and 13 at threshold 24 for its registered H1.
https://github.com/lefttosolve2/open-math-agents/pull/46864
-/
namespace ExceptionalFermatStructure
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- When 13 is present in the exceptional branch, 79 is forced. -/
theorem seventy_nine_if_thirteen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (h5 : 5∣n)
    (ha : padicValNat 2 n%16=8) (h13 : 13∣n) : 79∣n := by
  by_contra h79
  have h8 := SmallDyadic.no_eight_257 hn hs h5
  obtain ⟨h7,_,_⟩ := core257_support hn hs h5 ha
  rw [← Nat.factorization_def n Nat.prime_two] at ha h8
  have h5m := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,hn.2.ne'⟩
  have he5 := ExceptionalFiveBranch.simple_of_unique_repeated hn hs h5m (by decide) (by decide)
  have h3m := ExceptionalFiveBranch.simple_successor_mem hn h5m he5 Nat.prime_three (by decide) (by decide)
  have he3 := ExceptionalFiveBranch.simple_of_unique_repeated hn hs h3m (by decide) (by decide)
  have he := ExceptionalFiveBranch.core257_four_le hn hs he3 he5
  obtain ⟨hzn,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by decide) hsimp
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({257}:Finset ℕ))
  have ins (p) (hp : p.Prime) (hd : p∣n) (h2 : p≠2) (hz : p≠257) : p∈P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩⟩,
      by simpa using hz⟩
  have info (p) (h : p∈P) : p∈n.primeFactors ∧ p≠2 ∧ p≠257 :=
    ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2,
      (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1,by simpa using (Finset.mem_filter.mp h).2⟩
  apply ExceptionalThirteen.exclude_thirteen_without79 hP E
    (fun h => (info 257 h).2.2 rfl)
    (ins 3 (by decide) (Nat.dvd_of_mem_primeFactors h3m) (by decide) (by decide))
    (ins 5 (by decide) h5 (by decide) (by decide)) (ins 7 (by decide) h7 (by decide) (by decide))
    (ins 13 (by decide) h13 (by decide) (by decide)) _ _ (by omega) he
  · intro p hp hd
    exact ExceptionalFiveBranch.core257_source5_ge1009 hn hs h5 h7 h13 h79 (info p hp).1 hd
  · intro p hp h3 h5'
    obtain ⟨hmem,h2,hz'⟩ := info p hp
    exact ExceptionalFiveBranch.simple_mod_three hn he3 he5 hmem (hsimp p hmem h2 hz') h3 h5'

/-- The remaining alternatives have factors 13 and 79, or 19 and 31.
Seven occurs and 37 is excluded in both alternatives. -/
theorem exceptional257_prime_alternatives {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) (h5 : 5∣n) (ha : padicValNat 2 n%16=8) :
    7∣n ∧ ¬37∣n ∧ ((13∣n ∧ 79∣n ∧ ¬19∣n) ∨ (19∣n ∧ 31∣n ∧ ¬13∣n)) := by
  obtain ⟨h7,h37,h⟩ := core257_support hn hs h5 ha
  refine ⟨h7,h37,?_⟩
  rcases h with ⟨h13,h19⟩|⟨h19,h13⟩
  · exact Or.inl ⟨h13,seventy_nine_if_thirteen hn hs h5 ha h13,h19⟩
  · have h31 : 31∣n := by
      by_contra h31
      have small := ExceptionalFiveBranch.NineteenNo31.with19_no31_padic_le23 hn hs h5 h7 h19 h31
      have h8 := SmallDyadic.no_eight_257 hn hs h5
      omega
    exact Or.inr ⟨h19,h31,h13⟩
end ExceptionalFermatStructure
