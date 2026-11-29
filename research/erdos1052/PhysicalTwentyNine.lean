import WeightTail
import SmallExponents
import PhysicalFiveSupplier

/-!
# The physical exponent-eleven odd branch forces 19 or 29

The exact six-prime stripping is the registered @studer/#35627 and
@npnelson/#40320 normalization. The factorization calculation strengthens
@npnelson's residual budget8 by retaining the odd seed's factor3, as in
@DPS0340/#43040. The physical normalization follows the previously published
PhysicalFiveSupplier module; no hypothesis about the size of a is added.
-/

namespace Erdos1052NoNineteen
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem odd_residual_three_budget {a:ℕ} {Q:Finset ℕ}
    (ha:a%2=1) (hQ:∀q∈Q,q.Prime∧q≠3)
    (E:(2^a+1)*8192*∏p∈Q,(p+1)=2^(a+1)*6561*∏p∈Q,p) :
    (∑q∈Q,padicValNat 3 (q+1))≤7 := by
  have dn : (2^a+1)*(∏p∈Q,(p+1)) ∣ 2^(a+1)*6561*∏p∈Q,p := by
    refine ⟨8192,?_⟩
    rw [←E]
    ring
  have hnq:∀p∈Q,p≠0 := fun p hp=>(hQ p hp).1.ne_zero
  have hnp:(∏p∈Q,p)≠0 := prod_ne_zero_iff.mpr hnq
  have hd:∀p∈Q,p+1≠0 := fun p _=>Nat.succ_ne_zero p
  have v := (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr dn 3
  have hq0 (q:ℕ) (hq:q∈Q) : q.factorization 3=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h=>(hQ q hq).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hQ q hq).1).mp h).symm)
  have htwo:(2^(a+1)).factorization 3=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h=>(by decide:¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h))
  have hkernel:Nat.factorization 6561 3=8 := by decide +kernel
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hd),Finsupp.add_apply,
    Nat.factorization_prod_apply hd,Nat.factorization_mul (by positivity) hnp,
    Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply hnq,htwo,hkernel] at v
  have hz:∑q∈Q,q.factorization 3=0 := sum_eq_zero hq0
  have h3:3∣2^a+1 := by
    simpa only [one_pow] using (Nat.odd_iff.mpr ha).nat_add_dvd_pow_add_pow 2 1
  have hp := Nat.prime_three.factorization_pos_of_dvd (by positivity:2^a+1≠0) h3
  have hs:(∑q∈Q,(q+1).factorization 3)≤7 := by omega
  simpa only [Nat.factorization_def _ Nat.prime_three] using hs

theorem odd_normalized_forces_twenty_nine {a:ℕ} {Q:Finset ℕ}
    (ha:a%2=1)
    (hQ:∀q∈Q,q.Prime∧q≠2∧q≠3∧q≠7∧q≠17)
    (E:(2^a+1)*8192*∏p∈Q,(p+1)=2^(a+1)*6561*∏p∈Q,p)
    (h19:19∉Q) : 29∈Q :=
  normalized_forces_twenty_nine (Erdos1052FiveSupplier.exponent_at_least_twenty_four hQ E)
    hQ E (odd_residual_three_budget ha (fun p hp=>⟨(hQ p hp).1,(hQ p hp).2.2.1⟩) E) h19

/-- No size, prime-factor sieve, or 23-presence assumption on the odd exponent. -/
theorem physical_odd_nineteen_or_twenty_nine {n:ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hS:∀p,p.Prime∧p≠2∧p^2∣n ↔ p=3)
    (he:n.factorization 3=11) (ha:padicValNat 2 n %2=1) :
    19∣n ∨ 29∣n := by
  classical
  by_cases h19:19∣n
  · exact Or.inl h19
  right
  have hn0:n≠0 := hn.2.ne'
  have hs:∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have hrp:=Nat.prime_of_mem_primeFactors hr
    have pos:=hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small:¬2≤n.factorization r := fun h=>hr3 ((hS r).mp
      ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3:3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,E⟩:=kernel_balance_one hn h3 (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P:Finset ℕ := (n.primeFactors.erase 2).filter (fun r=>r∉({3}:Finset ℕ))
  let F:Finset ℕ := {7,17,67,83,331,661}
  let Q:=P\F
  change ∀r∈P,r.Prime∧r≠2 at hP
  obtain ⟨step,_,_,_,_,_,from3,_⟩:=facts hP
    (prime_dvd_prime_pow (e:=11) (by decide:Nat.Prime 3)) E
  have E':=E1052Strip.strip_eleven (E1052Strip.forced_fixed step from3) E
  have hQ (r:ℕ) (hr:r∈Q) : r.Prime∧r≠2∧r≠3∧r≠7∧r≠17 := by
    obtain ⟨hp,hf⟩:=mem_sdiff.mp hr
    exact ⟨(hP r hp).1,(hP r hp).2,
      fun e=>(mem_filter.mp hp).2 (by simp [e]),
      fun e=>hf (by simp [F,e]),fun e=>hf (by simp [F,e])⟩
  have h19Q:19∉Q := fun hp=>h19 (Nat.dvd_of_mem_primeFactors
    (mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp hp).1).1))
  have h29Q:=odd_normalized_forces_twenty_nine ha hQ E' h19Q
  exact Nat.dvd_of_mem_primeFactors
    (mem_of_mem_erase (mem_filter.mp (mem_sdiff.mp h29Q).1).1)

/-- Both candidate suppliers cannot supply the same simple prime five. -/
theorem physical_not_both_nineteen_twenty_nine {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3=11) :
    ¬ (19∣n ∧ 29∣n) := by
  obtain ⟨p,_,_,_,_,_,hu⟩ := Erdos1052FiveSupplier.physical_five_supplier hn hS he
  rintro ⟨h19,h29⟩
  have h1 := hu 19 (by decide) h19 (by decide)
  have h2 := hu 29 (by decide) h29 (by decide)
  omega

/-- Exactly one of nineteen and twenty-nine occurs in the physical odd branch. -/
theorem physical_odd_exclusive_nineteen_twenty_nine {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=11) (ha : padicValNat 2 n %2=1) :
    (19∣n ∧ ¬29∣n) ∨ (29∣n ∧ ¬19∣n) := by
  have no := physical_not_both_nineteen_twenty_nine hn hS he
  rcases physical_odd_nineteen_or_twenty_nine hn hS he ha with h19 | h29
  · exact Or.inl ⟨h19,fun h29 => no ⟨h19,h29⟩⟩
  · exact Or.inr ⟨h29,fun h19 => no ⟨h19,h29⟩⟩

end Erdos1052NoNineteen
