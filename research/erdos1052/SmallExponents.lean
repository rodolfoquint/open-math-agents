import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

/-! Short seed paths exclude small exponents from the stripped exponent-eleven balance. -/

namespace Erdos1052FiveSupplier

open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Each exponent from twelve through twenty-three either forces a forbidden
successor or violates the balance at 2. -/
theorem exponent_at_least_twenty_four {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    24 ≤ a := by
  classical
  have hpq : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q h => ⟨(hQ q h).1, (hQ q h).2.1⟩
  have ha := ElevenLeaves.twelve_after_strip hpq E
  have hk := prime_dvd_prime_pow (e := 8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at hk
  obtain ⟨succ,seed,_,consumed,_,_,_,_⟩ := facts hpq hk E
  have h7 : 7 ∉ Q := fun h => (hQ 7 h).2.2.2.1 rfl
  have h17 : 17 ∉ Q := fun h => (hQ 17 h).2.2.2.2 rfl
  have h83 : 83 ∉ Q := fun h => h7 (succ 7 (by decide) (by decide) (by decide) 83 h (by decide))
  have h331 : 331 ∉ Q := fun h => h83 (succ 83 (by decide) (by decide) (by decide) 331 h (by decide))
  have h43691 : 43691 ∉ Q := fun h => h331 (succ 331 (by decide) (by decide) (by decide) 43691 h (by decide))
  have h271 : 271 ∉ Q := fun h => h17 (succ 17 (by decide) (by decide) (by decide) 271 h (by decide))
  have h5419 : 5419 ∉ Q := fun h => h271 (succ 271 (by decide) (by decide) (by decide) 5419 h (by decide))
  have hseed {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc3 : c ≠ 3) (hd : c ∣ 2^a+1) : c ∈ Q :=
    seed c hc hc2 (by simpa using hc3) hd
  have h13 : a ≠ 13 := by
    rintro rfl
    have hp : 2731 ∈ Q := hseed (by norm_num) (by decide) (by decide) (by decide)
    have hd4 : 4 ∣ ∏ p ∈ Q, (p+1) :=
      (by decide : 4 ∣ 2731+1).trans (dvd_prod_of_mem (fun p => p+1) hp)
    have hd : 16384*2 ∣ 16384*(6561*∏ p ∈ Q,p) := by
      rw [← Nat.mul_assoc]
      change 32768 ∣ 2^(13+1)*6561*∏ p ∈ Q,p
      rw [← E]
      obtain ⟨k,hk⟩ := hd4
      rw [hk]
      exact ⟨(2^13+1)*k, by ring⟩
    have ht := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16384) hd
    rcases Nat.prime_two.dvd_mul.mp ht with ht | ht
    · exact (by decide : ¬ 2 ∣ 6561) ht
    · obtain ⟨q,hq,hdq⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp ht
      exact (hQ q hq).2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hq).1).mp hdq).symm
  by_contra! small
  interval_cases a
  · exact h17 (hseed (by norm_num) (by decide) (by decide) (by decide))
  · exact h13 rfl
  · have q29 : 29 ∈ Q := hseed (by decide) (by decide) (by decide) (by decide)
    exact consumed 5 (by decide) (by decide) (by decide) (by decide) 29 q29 (by decide)
  · exact h331 (hseed (by norm_num) (by decide) (by decide) (by decide))
  · have hn : 65537 ∈ Q := hseed (by norm_num) (by decide) (by decide) (by decide)
    exact h331 (succ 331 (by decide) (by decide) (by decide) 65537 hn (by decide))
  · exact h43691 (hseed (by norm_num) (by decide) (by decide) (by decide))
  · have q13 : 13 ∈ Q := hseed (by decide) (by decide) (by decide) (by decide)
    exact h7 (succ 7 (by decide) (by decide) (by decide) 13 q13 (by decide))
  · have hn : 174763 ∈ Q := hseed (by norm_num) (by decide) (by decide) (by decide)
    exact h43691 (succ 43691 (by norm_num) (by decide) (by decide) 174763 hn (by decide))
  · exact h17 (hseed (by norm_num) (by decide) (by decide) (by decide))
  · exact h5419 (hseed (by norm_num) (by decide) (by decide) (by decide))
  · have q2113 : 2113 ∈ Q := hseed (by norm_num) (by decide) (by decide) (by decide)
    exact h7 (succ 7 (by decide) (by decide) (by decide) 2113 q2113 (by decide))
  · have hn : 2796203 ∈ Q := hseed (by norm_num) (by decide) (by decide) (by decide)
    exact h5419 (succ 5419 (by norm_num) (by decide) (by decide) 2796203 hn (by decide))

end Erdos1052FiveSupplier
