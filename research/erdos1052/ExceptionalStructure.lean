import ExceptionalSeven
import SmallExceptionalExponents
import Depleted257

/-! # Small prime divisors in the exceptional 257 branch

For a unitary perfect number with five as a divisor and 257 as its only
repeated odd prime, binary exponent eight modulo sixteen forces seven,
excludes thirty-seven, and forces exactly one of thirteen and nineteen.
The seven bound is from PR #44047. PR #43072 already excludes binary
exponent eight even without the factor five. SmallExceptionalExponents
gives a separate valuation and abundance proof under the present assumptions.
-/

namespace ExceptionalFermatStructure

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- The large-exponent no-seven estimate of PR #44047, applied to an
actual repeated Fermat prime and its simple support. -/
theorem seven_of_large {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hzF : z=17 ∨ z=257)
    (hs : ∀ p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z)
    (h5 : 5∣n) (ha : 17≤padicValNat 2 n) : 7∣n := by
  by_contra h7
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  obtain ⟨hzn,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz2 : z≠2 := by omega
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) hz2 hsimp
  have hK : ∀ c : ℕ, c.Prime → c∣z^n.factorization z → c∈({z}:Finset ℕ) := fun c pc cd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc hz).mp (pc.dvd_of_dvd_pow cd))
  obtain ⟨succ,_,unique,_,_,_,_,_⟩ := facts hP hK E
  have he := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs z).mpr rfl).2.2
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({z}:Finset ℕ))
  have h7P : 7∉P := fun h => h7 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2)
  have h5P : 5∈P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide,h5,hn.2.ne'⟩⟩,by simp;omega⟩
  apply ExceptionalSeven.kill_no7_5open_17_257 hz hzF he ha hP h7P E
  · intro p hp hd
    exact unique 3 (by decide) (by decide) (by simp;omega) p hp 5 h5P hd (by decide)
  · intro p hp hd
    exact h7P (succ 7 (by decide) (by decide) (by simp;omega) p hp hd)

private theorem base13_absent {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h13 : 13∣n)
    (hr : r=19 ∨ r=37) : ¬r∣n := by
  intro hd
  let A : Finset ℕ := {3,5,7,13,r}
  have inside (q) (hq : q∈A) : q ∈ n.primeFactors ∧ q≠2 ∧ q≠257 := by
    have pairs : q.Prime ∧ q∣n ∧ q≠2 ∧ q≠257 := by
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl
      · exact ⟨by decide,h3,by decide,by decide⟩
      · exact ⟨by decide,h5,by decide,by decide⟩
      · exact ⟨by decide,h7,by decide,by decide⟩
      · exact ⟨by decide,h13,by decide,by decide⟩
      · rcases hr with rfl|rfl <;> exact ⟨by decide,hd,by decide,by decide⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨pairs.1,pairs.2.1,hn.2.ne'⟩,pairs.2.2⟩
  have bound := ExceptionalFiveBranch.simple_subset_ratio_le_two hn A (fun q h => (inside q h).1)
    fun q h => ExceptionalFiveBranch.simple_of_unique_repeated hn hs
      (inside q h).1 (inside q h).2.1 (inside q h).2.2
  rcases hr with rfl|rfl <;> norm_num [A,Finset.prod_insert,Finset.prod_singleton] at bound

/-- In the exceptional class, seven is present, thirty-seven is absent,
and exactly one of thirteen and nineteen divides n. -/
theorem core257_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (h5 : 5∣n) (ha : padicValNat 2 n%16=8) :
    7∣n ∧ ¬37∣n ∧ ((13∣n ∧ ¬19∣n) ∨ (19∣n ∧ ¬13∣n)) := by
  have h8 := SmallDyadic.no_eight_257 hn hs h5
  have h7 := seven_of_large hn (by norm_num : Nat.Prime 257) (Or.inr rfl) hs h5 (by omega)
  have h5m := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),h5,hn.2.ne'⟩
  have he5 := ExceptionalFiveBranch.simple_of_unique_repeated hn hs h5m (by decide) (by decide)
  have h3 := Nat.dvd_of_mem_primeFactors (ExceptionalFiveBranch.simple_successor_mem hn h5m he5
    Nat.prime_three (by decide) (by decide))
  refine ⟨h7,?_⟩
  by_cases h13 : 13∣n
  · exact ⟨base13_absent hn hs h3 h5 h7 h13 (Or.inr rfl),
      Or.inl ⟨h13,base13_absent hn hs h3 h5 h7 h13 (Or.inl rfl)⟩⟩
  · have h19 : 19∣n := by
      by_contra hn19
      have h := ExceptionalFiveBranch.Depleted257.no13_no19_padic_le23 hn hs h5 h7 h13 hn19
      omega
    have alt := ExceptionalFiveBranch.exceptional257_dichotomy hn hs h5 h7
      (by simpa [Nat.factorization_def n Nat.prime_two] using ha)
    exact ⟨alt.resolve_left (by simpa using h19), Or.inr ⟨h19,h13⟩⟩
end ExceptionalFermatStructure
