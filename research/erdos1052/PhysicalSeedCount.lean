import SupportCount
import SmoothLeafCount

/-!
# A two-exponent estimate for prime factors of both seeds

The binary and ternary component successors are disjoint outside 2 and 3.
Their combined number of remaining factors satisfies a cubic-scale packing
bound. The estimate retains the ternary valuation of the binary successor.
-/
namespace Erdos1052SmoothLeaves
open Finset ArithmeticFunction OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem normalized_root_size {a e : ℕ} {P : Finset ℕ} (ha : 0 < a) (he : 0 < e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^e)*∏ p ∈ P,(p+1) = 2^(a+1)*3^e*∏ p ∈ P,p) :
    (roots a e P).card = (cardFactors (2^a+1) - padicValNat 3 (2^a+1)) +
      (cardFactors (1+3^e) - padicValNat 2 (1+3^e)) := by
  classical
  have hk := prime_dvd_prime_pow (e:=e) Nat.prime_three
  obtain ⟨_,seed,_,_,_,_,core,_⟩ := facts hP hk E
  let U := (2^a+1).primeFactors.erase 3
  let V := (1+3^e).primeFactors.erase 2
  have h2s : ¬ 2 ∣ 2^a+1 := by have := dvd_pow_self 2 ha.ne'; omega
  have h3c : ¬ 3 ∣ 1+3^e := by have := dvd_pow_self 3 he.ne'; omega
  have rep : roots a e P = U ∪ V := by
    ext p
    constructor
    · intro hp
      obtain ⟨hm,hs | hc⟩ := mem_filter.mp hp
      · exact mem_union_left _ (mem_erase.mpr ⟨fun e => h3 (e ▸ hm),
          Nat.mem_primeFactors.mpr ⟨(hP p hm).1,hs,by positivity⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨(hP p hm).2,
          Nat.mem_primeFactors.mpr ⟨(hP p hm).1,hc,by positivity⟩⟩)
    · intro hm
      rcases mem_union.mp hm with h | h
      · obtain ⟨hn,mem⟩ := mem_erase.mp h
        have hd := Nat.dvd_of_mem_primeFactors mem
        have hp2 : p ≠ 2 := fun eq => h2s (eq ▸ hd)
        exact mem_filter.mpr ⟨seed p (Nat.prime_of_mem_primeFactors mem) hp2
          (by simpa using hn) hd,Or.inl hd⟩
      · obtain ⟨hn,mem⟩ := mem_erase.mp h
        have hd := Nat.dvd_of_mem_primeFactors mem
        have hp3 : p ≠ 3 := fun eq => h3c (eq ▸ hd)
        exact mem_filter.mpr ⟨core p (Nat.prime_of_mem_primeFactors mem) hn
          (by simpa using hp3) hd,Or.inr hd⟩
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro p hU hV
    obtain ⟨hn3,um⟩ := mem_erase.mp hU
    obtain ⟨hn2,vm⟩ := mem_erase.mp hV
    exact S_sq hP hk E (Nat.prime_of_mem_primeFactors um) hn2 (by simpa using hn3)
      ((mul_dvd_mul (Nat.dvd_of_mem_primeFactors um) (Nat.dvd_of_mem_primeFactors vm)).mul_right _)
  have core_count : cardFactors (1+3^e) - padicValNat 2 (1+3^e) = V.card := by
    apply Erdos1052SeedSupport.cardFactors_sub_padicVal_eq_card Nat.prime_two
    intro p hm
    obtain ⟨hn2,mem⟩ := mem_erase.mp hm
    have hp := Nat.prime_of_mem_primeFactors mem
    have hd := Nat.dvd_of_mem_primeFactors mem
    have hn3 : p ≠ 3 := fun eq => h3c (eq ▸ hd)
    have hpos := hp.factorization_pos_of_dvd (by positivity : 1+3^e ≠ 0) hd
    have hsmall : ¬ 2 ≤ (1+3^e).factorization p := by
      intro hv
      have hsq := (hp.pow_dvd_iff_le_factorization (by positivity : 1+3^e ≠ 0)).mpr hv
      apply S_sq hP hk E hp hn2 (by simpa using hn3)
      rw [← pow_two]
      exact (hsq.mul_left _).mul_right _
    omega
  rw [rep,card_union_of_disjoint dis,core_count,
    Erdos1052SeedSupport.normalized_seed_support_count ha hP E]

/-- Extract the normalized balance and its positivity conditions from n. -/
theorem physical_balance_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) :
    let a := padicValNat 2 n
    let e := n.factorization 3
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    0 < a ∧ 0 < e ∧ (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
      (2^a+1)*(1+3^e)*∏ p ∈ P,(p+1) = 2^(a+1)*3^e*∏ p ∈ P,p := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hmax : ¬ 2 ≤ n.factorization r := fun h => hr3 ((hS r).mp
      ⟨hpr,hr2,(hpr.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hd3 : 3 ∣ n := (by decide : 3 ∣ 3^2).trans ((hS 3).mpr rfl).2.2
  have h3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd3,hn0⟩
  have he := Nat.prime_three.factorization_pos_of_dvd hn0 hd3
  have ha := Nat.prime_two.factorization_pos_of_dvd hn0 (two_dvd_of_isUnitaryPerfect hn)
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E ha
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ)) := by simp
  exact ⟨ha,he,hP,h3P,E⟩

/-- Both seed counts, including the exact H3 expression, in the physical case
of a unitary perfect number with sole repeated odd prime 3. -/
theorem physical_joint_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) (k : ℕ) :
    let a := padicValNat 2 n
    let e := n.factorization 3
    let s := 2^a+1
    let c := 1+3^e
    k*((cardFactors s - padicValNat 3 s) + (cardFactors c - padicValNat 2 c)) +
      padicValNat 3 s ≤ a+e+(k+1).choose 3 := by
  obtain ⟨ha,he,hP,h3P,E⟩ := physical_balance_data hn hS
  have h := joint_seed_count hP h3P E k
  rw [normalized_root_size ha he hP h3P E,Nat.factorization_def _ Nat.prime_three] at h
  exact h

end Erdos1052SmoothLeaves
