import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2

/-!
# Exponent divisors excluded by forced suppliers of 19 and 31

The modular checks use @Mapika's binary addition-chain certificates (#40531).
The unique-parent lemma comes from the registered @adammcarter/@Dugongue
framework. In the odd-exponent case for five, #44600 forces 37 and 61,
whose successors already supply 19 and 31 respectively.
-/
namespace Erdos1052FiveOrders
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

theorem odd_multiple_lift {q b d t : ℕ} (ht : Odd t) (hd : d ∣ t) (hq : q ∣ b^d+1) :
    q ∣ b^t+1 := by
  obtain ⟨w,rfl⟩ := hd
  obtain ⟨m,hm,_⟩ := exists_quot_mod (z:=b^d) (Nat.odd_mul.mp ht).2
  rw [← pow_mul,add_comm 1] at hm
  exact hq.trans ⟨m,hm⟩

private theorem root3967 : 3967 ∣ 5^661+1 := by
  rw [add_comm]
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
    [true,false,true,false,false,true,false,true,false,true] (by decide) (by decide)

private theorem root126943 : 126943 ∣ 5^21157+1 := by
  rw [add_comm]
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
    [true,false,true,false,false,true,false,true,false,true,false,false,true,false,true] (by decide) (by decide)

private theorem root602143 : 602143 ∣ 5^100357+1 := by
  rw [add_comm]
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
    [true,true,false,false,false,true,false,false,false,false,false,false,false,false,true,false,true] (by decide) (by decide)

private theorem root724903 : 724903 ∣ 5^120817+1 := by
  rw [add_comm]
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
    [true,true,true,false,true,false,true,true,true,true,true,true,true,false,false,false,true] (by decide) (by decide)

private theorem root30949 : 30949 ∣ 4^2579+1 := by
  rw [add_comm]
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
    [true,false,true,false,false,false,false,true,false,false,true,true] (by decide) (by decide)

private theorem root49549 : 49549 ∣ 4^4129+1 := by
  rw [add_comm]
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
    [true,false,false,false,false,false,false,true,false,false,false,false,true] (by decide) (by decide)

private theorem root198349 : 198349 ∣ 4^16529+1 := by
  rw [add_comm]
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
    [true,false,false,false,false,false,false,true,false,false,true,false,false,false,true] (by decide) (by decide)

private theorem root1244953 : 1244953 ∣ 4^17291+1 := by
  rw [add_comm]
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
    [true,false,false,false,false,true,true,true,false,false,false,true,false,true,true] (by decide) (by decide)


theorem quinary_divisor_exclusions {a e : ℕ} {P : Finset ℕ} (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (h61 : 61 ∈ P) :
    ¬ (661 ∣ e ∨ 21157 ∣ e ∨ 100357 ∣ e ∨ 120817 ∣ e) := by
  obtain ⟨child,_,unique,_,_,_,core,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 5)) E
  have no31 (p : ℕ) (hm : p ∈ P) (hd : 31 ∣ p+1) (hne : p ≠ 61) : False :=
    hne (unique 31 (by norm_num) (by decide) (by decide) p hm 61 h61 hd (by decide))
  have root {q d : ℕ} (hp : q.Prime) (h2 : q ≠ 2) (h5 : q ∉ ({5} : Finset ℕ))
      (hd : d ∣ e) (hit : q ∣ 5^d+1) : q ∈ P := by
    apply core q hp h2 h5
    rw [add_comm 1]
    exact odd_multiple_lift he hd hit
  rintro (h | h | h | h)
  · exact no31 3967 (root (by norm_num) (by decide) (by decide) h root3967) (by decide) (by decide)
  · have hq : 126943 ∈ P := root (by norm_num) (by decide) (by decide) h root126943
    exact no31 3967 (child _ (by norm_num) (by decide) (by decide) _ hq (by decide))
      (by decide) (by decide)
  · exact no31 602143 (root (by norm_num) (by decide) (by decide) h root602143) (by decide) (by decide)
  · exact no31 724903 (root (by norm_num) (by decide) (by decide) h root724903) (by decide) (by decide)

theorem binary_divisor_exclusions {t e : ℕ} {P : Finset ℕ} (ht : Odd t)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^(2*t)+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(2*t+1)*5^e*∏ p ∈ P,p)
    (h37 : 37 ∈ P) (h61 : 61 ∈ P) :
    ¬ (2579 ∣ t ∨ 4129 ∣ t ∨ 16529 ∣ t ∨ 17291 ∣ t) := by
  obtain ⟨child,seed,unique,_,_,_,_,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 5)) E
  have no31 (p : ℕ) (hm : p ∈ P) (hd : 31 ∣ p+1) (hne : p ≠ 61) : False :=
    hne (unique 31 (by norm_num) (by decide) (by decide) p hm 61 h61 hd (by decide))
  have no19 (p : ℕ) (hm : p ∈ P) (hd : 19 ∣ p+1) (hne : p ≠ 37) : False :=
    hne (unique 19 (by norm_num) (by decide) (by decide) p hm 37 h37 hd (by decide))
  have hfour : 2^(2*t) = 4^t := by rw [pow_mul]; rfl
  have root {q d : ℕ} (hp : q.Prime) (h2 : q ≠ 2) (h5 : q ∉ ({5} : Finset ℕ))
      (hd : d ∣ t) (hit : q ∣ 4^d+1) : q ∈ P := by
    apply seed q hp h2 h5
    rw [hfour]
    exact odd_multiple_lift ht hd hit
  rintro (h | h | h | h)
  · have hq : 30949 ∈ P := root (by norm_num) (by decide) (by decide) h root30949
    exact no31 619 (child _ (by norm_num) (by decide) (by decide) _ hq (by decide))
      (by decide) (by decide)
  · have hq : 49549 ∈ P := root (by norm_num) (by decide) (by decide) h root49549
    exact no31 991 (child _ (by norm_num) (by decide) (by decide) _ hq (by decide))
      (by decide) (by decide)
  · have hq : 198349 ∈ P := root (by norm_num) (by decide) (by decide) h root198349
    exact no31 3967 (child _ (by norm_num) (by decide) (by decide) _ hq (by decide))
      (by decide) (by decide)
  · have hq : 1244953 ∈ P := root (by norm_num) (by decide) (by decide) h root1244953
    exact no19 622477 (child _ (by norm_num) (by decide) (by decide) _ hq (by decide))
      (by decide) (by decide)

end Erdos1052FiveOrders
