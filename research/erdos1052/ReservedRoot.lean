import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3

/-!
The simple prime suppliers for 3 and 5 force a kernel prime in the lower-cost
residue class modulo 3. This uses the normalized balance facts and the
prime-factor lemma from the registered reduction.
-/
namespace Erdos1052KernelResidues
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

theorem reserved_root {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (hK : ∀ r : ℕ,r.Prime → r∣K → r∈N)
    (eq : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * K * (∏ p ∈ P, p))
    (mpos : 0 < m) (n3 : 3 ∉ N) (n5 : 5 ∉ N) (p5 : 5 ∈ P) (p19 : 19 ∈ P) :
    ∃ z∈N,z∣2^m+1 ∧ z%3=2 := by
  obtain ⟨_,top,unique,disjoint,_,_,_,_⟩ := facts hP hK eq
  have no3 (d : 3∣2^m+1) : False := disjoint 3 (by decide) (by decide) n3 d 5 p5 (by decide)
  have no5 (d : 5∣2^m+1) : False := disjoint 5 (by decide) (by decide) n5 d 19 p19 (by decide)
  have pow_even (k : ℕ) : 2^(2*k)%3=1 := by rw [pow_mul,Nat.pow_mod]; norm_num
  have meven : m%2=0 := by
    by_contra odd
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr (by omega : m%2=1))
    apply no3
    simpa using h
  have eqm : m=2*(m/2) := by omega
  have v : (2^m+1)%3=2 := by
    rw [Nat.add_mod]
    nth_rw 1 [eqm]
    rw [pow_even]
  obtain ⟨z,prime,d,rem⟩ := exists_prime_mod3 _ v
  refine ⟨z,?_,d,rem⟩
  by_contra out
  have ne2 : z≠2 := by
    rintro rfl
    have := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : m≠0))).mp d
    omega
  have inP := top z prime ne2 out d
  have dz : 3∣z+1 := by omega
  have e := unique 3 (by decide) (by decide) n3 z inP 5 p5 dz (by decide)
  exact no5 (e ▸ d)

theorem fewer_high_roots {N : Finset ℕ} (existsLow : ∃ z∈N,z%3=2) :
    (N.filter (fun z => z%3=1)).card < N.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩
  rintro eq
  obtain ⟨z,hz,rem⟩ := existsLow
  have h : z∈N.filter (fun t => t%3=1) := by rw [eq]; exact hz
  have := (mem_filter.mp h).2
  omega

end Erdos1052KernelResidues
