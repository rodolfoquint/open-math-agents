import FiveSupplier
import SupplierCandidates

/-!
# Prime suppliers of five in a unitary perfect number

The normalization and the fixed six primes are from @studer (#35627) and
@npnelson (#40320). The weighted bound and the independent successor
certificate restrict the prime whose successor supplies 5 to 29 candidates.
-/

namespace Erdos1052FiveSupplier

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def supplierPrimes : Finset ℕ :=
  {19, 29, 59, 79, 89, 109, 179, 229, 239, 269, 359, 439, 479, 619, 659,
   709, 719, 809, 859, 919, 929, 1069, 1279, 1289, 1319, 1409, 1439, 1619, 1759}

theorem supplier_primes_card : supplierPrimes.card = 29 := by decide +kernel

theorem normalized_five_supplier {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ r ∈ Q,(r+1) = 2^(a+1)*6561*∏ r ∈ Q,r) :
    ∃ p ∈ Q, p ∈ supplierPrimes ∧ 5 ∣ p+1 ∧ (p+1).factorization 5 = 1 ∧
      ∀ r ∈ Q, 5 ∣ r+1 → r = p := by
  obtain ⟨p,hp,hlt,hd,hsq,huniq⟩ := bounded_five_supplier hQ E
  have hpos := Nat.prime_five.factorization_pos_of_dvd (by omega : p+1 ≠ 0) hd
  have hsmall : ¬ 2 ≤ (p+1).factorization 5 := fun h =>
    hsq ((Nat.prime_five.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr h)
  exact ⟨p,hp,Erdos1052SupplierFive.normalized_supplier_candidates_1876 hQ E hp hlt hd,
    hd,by omega,huniq⟩

/-- When 3 is the only repeated odd prime of a unitary perfect n and has
valuation eleven, exactly one prime divisor of n has successor divisible by
five. That divisor belongs to the explicit set above and supplies five once. -/
theorem physical_five_supplier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 11) :
    ∃ p ∈ supplierPrimes, p.Prime ∧ p ∣ n ∧ 5 ∣ p+1 ∧ (p+1).factorization 5 = 1 ∧
      ∀ r, r.Prime → r ∣ n → 5 ∣ r+1 → r = p := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have pos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun h => hr3 ((hS r).mp
      ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({3} : Finset ℕ))
  change ∀ r ∈ P, r.Prime ∧ r ≠ 2 at hP
  have h3P : 3 ∉ P := by simp [P]
  obtain ⟨step,_,_,_,_,_,from3,_⟩ := facts hP
    (prime_dvd_prime_pow (e:=11) (by decide : Nat.Prime 3)) E
  let F : Finset ℕ := {7,17,67,83,331,661}
  let Q := P \ F
  have E' := E1052Strip.strip_eleven (E1052Strip.forced_fixed step from3) E
  have hQ (r : ℕ) (hr : r ∈ Q) : r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 7 ∧ r ≠ 17 := by
    obtain ⟨h,hf⟩ := mem_sdiff.mp hr
    exact ⟨(hP r h).1,(hP r h).2,fun e => h3P (e ▸ h),
      fun e => hf (by simp [F,e]),fun e => hf (by simp [F,e])⟩
  obtain ⟨p,hp,hlist,hd,hv,huniq⟩ := normalized_five_supplier hQ E'
  have hpn := mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp hp).1).1
  refine ⟨p,hlist,(hQ p hp).1,Nat.dvd_of_mem_primeFactors hpn,hd,hv,?_⟩
  intro r hprime hdiv hr5
  have hr2 : r ≠ 2 := by rintro rfl; norm_num at hr5
  have hr3 : r ≠ 3 := by rintro rfl; norm_num at hr5
  have hnp : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime,hdiv,hn0⟩
  have hrP : r ∈ P := mem_filter.mpr ⟨mem_erase.mpr ⟨hr2,hnp⟩, by simpa using hr3⟩
  have hF : r ∉ F := by
    intro hr
    simp only [F,mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hr5
  exact huniq r (mem_sdiff.mpr ⟨hrP,hF⟩) hr5


/-- Exactly one of the 29 candidate primes divides the unitary perfect number. -/
theorem exactly_one_candidate_divides {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (he : n.factorization 3 = 11) :
    (supplierPrimes.filter (fun p => p ∣ n)).card = 1 := by
  obtain ⟨p,hlist,_,hd,_,_,hu⟩ := physical_five_supplier hn hS he
  have table : ∀ r ∈ supplierPrimes, r.Prime ∧ 5 ∣ r+1 := by decide +kernel
  have only : supplierPrimes.filter (fun r => r ∣ n) = {p} := by
    ext r
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hr,hrd⟩
      exact hu r (table r hr).1 hrd (table r hr).2
    · rintro rfl
      exact ⟨hlist,hd⟩
  simp [only]

end Erdos1052FiveSupplier
