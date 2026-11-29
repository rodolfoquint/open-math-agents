import PhysicalFiveOrders

/-!
# The first five possible binary exponents

For a sole repeated odd prime 5 of odd exponent, 3 consumes the quinary
successor's unique factor 3. At a=2,6 the forced successors already exhaust
the available powers of two. At a=10,14,18 the binary seed produces a second
supplier of 3. This rules out all a<20 in the 2 mod 4 class of #44600.
-/
namespace Erdos1052FiveOrders
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem two_capacity {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p) :
    ∑ p ∈ P,(p+1).factorization 2 ≤ a := by
  have hp : ∀ p ∈ P, p ≠ 0 := fun p h => (hP p h).1.ne_zero
  have hs : ∀ p ∈ P, p+1 ≠ 0 := by intros; omega
  have h := congrArg (fun v : ℕ => v.factorization 2) E
  change ((2^a+1)*(1+5^e)*∏ p ∈ P,(p+1)).factorization 2 =
    (2^(a+1)*5^e*∏ p ∈ P,p).factorization 2 at h
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hs),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr hp),
    Nat.factorization_mul (by positivity) (by positivity)] at h
  simp only [Finsupp.add_apply,Nat.factorization_prod_apply hs,Nat.factorization_prod_apply hp,
    Nat.factorization_pow_self Nat.prime_two] at h
  have oddprod : ∑ p ∈ P,p.factorization 2 = 0 := by
    apply sum_eq_zero
    intro p hm
    exact Nat.factorization_eq_zero_of_not_dvd (fun hd => (hP p hm).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hm).1).mp hd).symm)
  have oddfive : (5^e : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => (by decide : ¬ 2 ∣ 5) (Nat.prime_two.dvd_of_dvd_pow hd))
  have ho : Odd (5^e : ℕ) := Odd.pow (by decide : Odd (5:ℕ))
  have hd : 2 ∣ 1+5^e := by obtain ⟨v,hv⟩ := ho; omega
  have hpos := Nat.prime_two.factorization_pos_of_dvd (by positivity : 1+5^e ≠ 0) hd
  omega

private theorem exhausted {P F : Finset ℕ} {a : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hs : F ⊆ P) (hcap : ∑ p ∈ P,(p+1).factorization 2 ≤ a)
    (hfull : ∑ p ∈ F,(p+1).factorization 2 = a) : P = F := by
  apply Subset.antisymm _ hs
  intro p hm
  by_contra hn
  have sub : insert p F ⊆ P := insert_subset hm hs
  have le := sum_le_sum_of_subset_of_nonneg (f:=fun q : ℕ => (q+1).factorization 2) sub
    (by intros; exact Nat.zero_le _)
  rw [sum_insert hn,hfull] at le
  have ho := (hP p hm).1.odd_of_ne_two (hP p hm).2
  have hd : 2 ∣ p+1 := by obtain ⟨i,hi⟩ := ho; omega
  have hpos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1 ≠ 0) hd
  omega

theorem five_small_dyadic {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (he : Odd e) (e2 : 2 ≤ e) (hmod : a % 4 = 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p) :
    20 ≤ a := by
  have hk := prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 5)
  obtain ⟨child,seed,_,_,_,_,core,used⟩ := facts hP hk E
  have threeC : 3 ∣ 1+5^e := by
    rw [add_comm 1]
    exact odd_multiple_lift (b:=5) (d:=1) he (one_dvd _) (by decide)
  have h3 : 3 ∈ P := core 3 (by decide) (by decide) (by decide) threeC
  have no3 (p : ℕ) (hp : p ∈ P) : ¬ 3 ∣ p+1 := used 3 (by decide) (by decide) (by decide) threeC p hp
  have cap := two_capacity hP E
  have h25 : 25 ≤ 5^e := pow_le_pow_right₀ (by decide : 1 ≤ (5:ℕ)) e2
  have value {x k : ℕ} (hx : x ≠ 0) (hd : 2^k ∣ x) (hn : ¬ 2^(k+1) ∣ x) :
      x.factorization 2 = k := by
    have hlo := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp hd
    have hhi : ¬ k+1 ≤ x.factorization 2 := fun h => hn ((Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr h)
    omega
  have v4 : (4:ℕ).factorization 2 = 2 := value (by decide) (by decide) (by decide)
  have v8 : (8:ℕ).factorization 2 = 3 := value (by decide) (by decide) (by decide)
  have v14 : (14:ℕ).factorization 2 = 1 := value (by decide) (by decide) (by decide)
  by_contra! small
  have cases : a=2 ∨ a=6 ∨ a=10 ∨ a=14 ∨ a=18 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · have eqP : P = {3} := exhausted hP (singleton_subset_iff.mpr h3) cap (by simpa using v4)
    rw [eqP] at E
    norm_num at E
    omega
  · have h13 : 13 ∈ P := seed _ (by decide) (by decide) (by decide) (by decide)
    have h7 : 7 ∈ P := child _ (by decide) (by decide) (by decide) _ h13 (by decide)
    have eqP : P = {3,7,13} := exhausted hP (insert_subset h3 (insert_subset h7 (singleton_subset_iff.mpr h13))) cap (by
      norm_num [Finset.sum_insert,v4,v8,v14])
    rw [eqP] at E
    norm_num at E
    omega
  · have h41 : 41 ∈ P := seed _ (by decide) (by decide) (by decide) (by decide)
    exact no3 _ h41 (by decide)
  · have h29 : 29 ∈ P := seed _ (by decide) (by decide) (by decide) (by decide)
    exact no3 _ h29 (by decide)
  · have h109 : 109 ∈ P := seed _ (by decide) (by decide) (by decide) (by decide)
    have h11 : 11 ∈ P := child _ (by decide) (by decide) (by decide) _ h109 (by decide)
    exact no3 _ h11 (by decide)

end Erdos1052FiveOrders
