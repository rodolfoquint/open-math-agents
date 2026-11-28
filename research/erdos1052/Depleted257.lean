import Exceptional257

/-! # The exceptional 257 branch with both 13 and 19 absent

Under these support restrictions the ten explicit least-child bounds
and the terminal product estimate force the binary exponent below 24.
-/

namespace ExceptionalFiveBranch.Depleted257
open scoped BigOperators

/- These finite least-child gaps are specific to the absence of13 and19.
The minimum-child premise must not be dropped: e.g.139 is an ordinary7-supplier
but5 also divides139+1. All certificates use ordinary kernel evaluation. -/
theorem gap_5 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 5∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 5≤q) :
    p = 79 ∨ 88 ≤ p := by
  have cert : ∀k : Fin 18, let p := 5*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3}:Finset ℕ),¬q∣p+1) → p = 79 := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<5 := by
      simp only [Finset.mem_singleton] at hq
      rcases hq with rfl ; norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_cases hb : 88≤p
  · exact Or.inr hb
  · left
    obtain ⟨k,hk⟩ := hd
    have hkb : k<18 := by omega
    have heq : p=5*k-1 := by omega
    have h := cert ⟨k,hkb⟩
    simpa only [←heq] using h (by simpa only [←heq] using htests)
      (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
      (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
      (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
      (by simpa only [←heq] using hsmall)

theorem gap_7 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 7∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 7≤q) :
    p = 223 ∨ 358 ≤ p := by
  have cert : ∀k : Fin 52, let p := 7*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3,5}:Finset ℕ),¬q∣p+1) → p = 223 := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3,5}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<7 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl <;> norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_cases hb : 358≤p
  · exact Or.inr hb
  · left
    obtain ⟨k,hk⟩ := hd
    have hkb : k<52 := by omega
    have heq : p=7*k-1 := by omega
    have h := cert ⟨k,hkb⟩
    simpa only [←heq] using h (by simpa only [←heq] using htests)
      (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
      (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
      (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
      (by simpa only [←heq] using hsmall)

theorem gap_79 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 79∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 79≤q) :
    p = 157 ∨ 194 ≤ p := by
  have cert : ∀k : Fin 3, let p := 79*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1) → p = 157 := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<79 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_cases hb : 194≤p
  · exact Or.inr hb
  · left
    obtain ⟨k,hk⟩ := hd
    have hkb : k<3 := by omega
    have heq : p=79*k-1 := by omega
    have h := cert ⟨k,hkb⟩
    simpa only [←heq] using h (by simpa only [←heq] using htests)
      (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
      (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
      (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
      (by simpa only [←heq] using hsmall)

theorem gap_157 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 157∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 157≤q) :
    p = 313 ∨ 502 ≤ p := by
  have cert : ∀k : Fin 4, let p := 157*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1) → p = 313 := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<157 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_cases hb : 502≤p
  · exact Or.inr hb
  · left
    obtain ⟨k,hk⟩ := hd
    have hkb : k<4 := by omega
    have heq : p=157*k-1 := by omega
    have h := cert ⟨k,hkb⟩
    simpa only [←heq] using h (by simpa only [←heq] using htests)
      (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
      (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
      (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
      (by simpa only [←heq] using hsmall)

theorem gap_313 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 313∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 313≤q) :
    2503 ≤ p := by
  have cert : ∀k : Fin 8, let p := 313*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1) → False := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<313 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_contra hb
  obtain ⟨k,hk⟩ := hd
  have hkb : k<8 := by omega
  have heq : p=313*k-1 := by omega
  have h := cert ⟨k,hkb⟩
  simpa only [←heq] using h (by simpa only [←heq] using htests)
    (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
    (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
    (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
    (by simpa only [←heq] using hsmall)

theorem gap_223 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 223∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 223≤q) :
    1783 ≤ p := by
  have cert : ∀k : Fin 8, let p := 223*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1) → False := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<223 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_contra hb
  obtain ⟨k,hk⟩ := hd
  have hkb : k<8 := by omega
  have heq : p=223*k-1 := by omega
  have h := cert ⟨k,hkb⟩
  simpa only [←heq] using h (by simpa only [←heq] using htests)
    (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
    (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
    (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
    (by simpa only [←heq] using hsmall)

theorem gap_31 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 31∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 31≤q) :
    p = 61 ∨ 109 ≤ p := by
  have cert : ∀k : Fin 4, let p := 31*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3,5,7,11,13,17,19,23,29}:Finset ℕ),¬q∣p+1) → p = 61 := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3,5,7,11,13,17,19,23,29}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<31 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_cases hb : 109≤p
  · exact Or.inr hb
  · left
    obtain ⟨k,hk⟩ := hd
    have hkb : k<4 := by omega
    have heq : p=31*k-1 := by omega
    have h := cert ⟨k,hkb⟩
    simpa only [←heq] using h (by simpa only [←heq] using htests)
      (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
      (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
      (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
      (by simpa only [←heq] using hsmall)

theorem gap_61 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 61∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 61≤q) :
    p = 487 ∨ 918 ≤ p := by
  have cert : ∀k : Fin 16, let p := 61*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1) → p = 487 := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<61 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_cases hb : 918≤p
  · exact Or.inr hb
  · left
    obtain ⟨k,hk⟩ := hd
    have hkb : k<16 := by omega
    have heq : p=61*k-1 := by omega
    have h := cert ⟨k,hkb⟩
    simpa only [←heq] using h (by simpa only [←heq] using htests)
      (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
      (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
      (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
      (by simpa only [←heq] using hsmall)

theorem gap_487 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 487∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 487≤q) :
    15583 ≤ p := by
  have cert : ∀k : Fin 32, let p := 487*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1) → False := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<487 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_contra hb
  obtain ⟨k,hk⟩ := hd
  have hkb : k<32 := by omega
  have heq : p=487*k-1 := by omega
  have h := cert ⟨k,hkb⟩
  simpa only [←heq] using h (by simpa only [←heq] using htests)
    (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
    (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
    (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
    (by simpa only [←heq] using hsmall)

theorem gap_127 {p : ℕ} (hp : p.Prime) (hm : p%3=1)
    (hd : 127∣p+1) (h13 : p≠13) (h19 : p≠19) (h49 : ¬49∣p+1)
    (h11d : ¬11∣p+1) (h13d : ¬13∣p+1)
    (hmin : ∀q,q.Prime → q≠2 → q≠257 → q∣p+1 → 127≤q) :
    1777 ≤ p := by
  have cert : ∀k : Fin 14, let p := 127*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p) →
      p%3=1 → p≠13 → p≠19 → ¬49∣p+1 → ¬11∣p+1 → ¬13∣p+1 →
      (∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1) → False := by
    decide +kernel
  have htests : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ), q=p ∨ ¬q∣p := by
    intro q hq
    have hqp : q.Prime := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Classical.or_iff_not_imp_left.mpr (fun hne hdq => hne
      ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdq))
  have hsmall : ∀q∈({3,5,7,11,13,17,19,23,29,31}:Finset ℕ),¬q∣p+1 := by
    intro q hq hdq
    have hprop : q.Prime ∧ q≠2 ∧ q≠257 ∧ q<127 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have h := hmin q hprop.1 hprop.2.1 hprop.2.2.1 hdq
    omega
  by_contra hb
  obtain ⟨k,hk⟩ := hd
  have hkb : k<14 := by omega
  have heq : p=127*k-1 := by omega
  have h := cert ⟨k,hkb⟩
  simpa only [←heq] using h (by simpa only [←heq] using htests)
    (by simpa only [←heq] using hm) (by simpa only [←heq] using h13)
    (by simpa only [←heq] using h19) (by simpa only [←heq] using h49)
    (by simpa only [←heq] using h11d) (by simpa only [←heq] using h13d)
    (by simpa only [←heq] using hsmall)

end ExceptionalFiveBranch.Depleted257

namespace ExceptionalFiveBranch.Depleted257
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- The no13/no19 table. All predecessor bounds below use the least eligible
odd child in Graham's path, not an unrestricted successor bound. -/
theorem table {m e : ℕ} (P : Finset ℕ) (hm : 24 ≤ m) (he : 4 ≤ e)
    (hP : ∀p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)*(∏p ∈ P,(p+1))=2^(m+1)*257^e*(∏p ∈ P,p))
    (h3source : ∀p ∈ P,3 ∣ p+1 → p=5)
    (h3res : ∀p ∈ P,p ≠ 3 → p ≠ 5 → p%3=1)
    (h13 : 13 ∉ P) (h19 : 19 ∉ P)
    (h49 : ∀p ∈ P,¬49 ∣ p+1)
    (h11d : ∀p ∈ P,¬11 ∣ p+1) (h13d : ∀p ∈ P,¬13 ∣ p+1) : False := by
  classical
  let b313 : ℚ := (314/313)*(2504/2502)
  let b157 : ℚ := (158/157)*b313
  let b79 : ℚ := (80/79)*b157
  let b5 : ℚ := (6/5)*b79
  let b3 : ℚ := (4/3)*b5
  let b223 : ℚ := (224/223)*(1784/1782)
  let b7 : ℚ := (8/7)*b223
  let b487 : ℚ := (488/487)*(15584/15582)
  let b61 : ℚ := (62/61)*b487
  let b31 : ℚ := (32/31)*b61
  let b127 : ℚ := (128/127)*(1778/1776)
  let β : ℕ → ℚ := fun x => if x=3 then b3 else if x=5 then b5 else if x=79 then b79 else if x=157 then b157 else if x=313 then b313 else if x=7 then b7 else if x=223 then b223 else if x=31 then b31 else if x=61 then b61 else if x=487 then b487 else if x=127 then b127 else ((x:ℚ)+1)/(x-1)
  have hB : ∀p ∈ P,1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1) := by
    intro p hp
    by_cases h3 : p=3; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h5 : p=5; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h79 : p=79; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h157 : p=157; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h313 : p=313; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h7 : p=7; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h223 : p=223; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h31 : p=31; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h61 : p=61; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h487 : p=487; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    by_cases h127 : p=127; · subst p; norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    simp only [β,if_neg h3,if_neg h5,if_neg h79,if_neg h157,if_neg h313,if_neg h7,if_neg h223,if_neg h31,if_neg h61,if_neg h487,if_neg h127]
    exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far {c p N : ℕ} {bc : ℚ} (hc : 0 ≤ 1+1/(c:ℚ)) (hN : 2 ≤ N)
      (hNp : N ≤ p) (hpb : β p ≤ ((p:ℚ)+1)/(p-1))
      (hnum : (1+1/(c:ℚ))*(((N:ℚ)+1)/(N-1)) ≤ bc) :
      (1+1/(c:ℚ))*β p ≤ bc :=
    (mul_le_mul_of_nonneg_left (hpb.trans (B_anti hN hNp)) hc).trans hnum
  have h4 : ∀p ∈ P,∀c ∈ P,c ∣ p+1 →
      (∀c',c'.Prime → c' ≠ 2 → c' ∉ ({257}:Finset ℕ) → c' ∣ p+1 → c ≤ c') →
      β c ≠ ((c:ℚ)+1)/(c-1) → (1+1/(c:ℚ))*β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hcases : c=3 ∨ c=5 ∨ c=79 ∨ c=157 ∨ c=313 ∨ c=7 ∨ c=223 ∨ c=31 ∨ c=61 ∨ c=487 ∨ c=127 := by
      by_contra h; push Not at h
      obtain ⟨h3,h5,h79,h157,h313,h7,h223,h31,h61,h487,h127⟩ := h
      exact hne (by simp only [β,if_neg h3,if_neg h5,if_neg h79,if_neg h157,if_neg h313,if_neg h7,if_neg h223,if_neg h31,if_neg h61,if_neg h487,if_neg h127])
    have hwp := (hB p hp).2
    have hpprime := (hP p hp).1
    have hpn13 : p ≠ 13 := by rintro rfl; exact h13 hp
    have hpn19 : p ≠ 19 := by rintro rfl; exact h19 hp
    have hm' : ∀q,q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p+1 → c ≤ q := by
      intro q hq hq2 hq257 hdq
      exact hmin q hq hq2 (by simpa using hq257) hdq
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h3source p hp hd]
      norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_5 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 5=b5 by simp [β]]
      rcases hgap with rfl|hgap
      · norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
      · exact far (by positivity) (by decide : 2 ≤ 88) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_79 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 79=b79 by simp [β]]
      rcases hgap with rfl|hgap
      · norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
      · exact far (by positivity) (by decide : 2 ≤ 194) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_157 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 157=b157 by simp [β]]
      rcases hgap with rfl|hgap
      · norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
      · exact far (by positivity) (by decide : 2 ≤ 502) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_313 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 313=b313 by simp [β]]
      exact far (by positivity) (by decide : 2 ≤ 2503) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_7 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 7=b7 by simp [β]]
      rcases hgap with rfl|hgap
      · norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
      · exact far (by positivity) (by decide : 2 ≤ 358) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_223 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 223=b223 by simp [β]]
      exact far (by positivity) (by decide : 2 ≤ 1783) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_31 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 31=b31 by simp [β]]
      rcases hgap with rfl|hgap
      · norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
      · exact far (by positivity) (by decide : 2 ≤ 109) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_61 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 61=b61 by simp [β]]
      rcases hgap with rfl|hgap
      · norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127]
      · exact far (by positivity) (by decide : 2 ≤ 918) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_487 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 487=b487 by simp [β]]
      exact far (by positivity) (by decide : 2 ≤ 15583) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
    · have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
      have hgap := gap_127 hpprime hmod hd hpn13 hpn19 (h49 p hp) (h11d p hp) (h13d p hp) hm'
      rw [show β 127=b127 by simp [β]]
      exact far (by positivity) (by decide : 2 ≤ 1777) hgap hwp (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
  obtain ⟨L,hLP,hLeaf,hmain⟩ := master_gen (m:=m) (K:=257^e) (K':=1+257^e)
    (N:={257}) hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 257))
    (by positivity : 0<257^e) E β hB h4
  have hpos : ∀p ∈ L,0<β p := fun p hp => lt_of_lt_of_le (by positivity) (hB p (hLP hp)).1
  have hzBound := Leaf257.terminal_leaf257_bound (L.filter (fun p=>257 ∣ p+1)) β
    (fun p hp => hP p (hLP (Finset.mem_filter.mp hp).1))
    (by intro p hp; obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hp
        exact h3res p (hLP hp) (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd))
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp q hq hq2 hd => Finset.mem_singleton.mp
      (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hd))
    (fun p hp => ⟨(hpos p (Finset.mem_filter.mp hp).1).le,(hB p (hLP (Finset.mem_filter.mp hp).1)).2⟩)
  have hmBound := mersenne_bound β (L.filter (fun p=>¬257 ∣ p+1))
    (fun p hp => (hP p (hLP (Finset.mem_filter.mp hp).1)).1)
    (fun p hp => two_pow_of_no_odd_prime (by
      intro q hq hq2 hd
      have heq := Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hd)
      exact (Finset.mem_filter.mp hp).2 (heq ▸ hd)))
    (fun p hp => ⟨hpos p (Finset.mem_filter.mp hp).1,(hB p (hLP (Finset.mem_filter.mp hp).1)).2⟩)
    (by norm_num [β,b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
  have hprod : (∏p ∈ L,β p) ≤ (b3*b7*b31*b127*(2048/2047))*((4112/4110)*(8224/8222)*((257:ℚ)^2/(257^2-3))) := by
    rw [←Finset.prod_filter_mul_prod_filter_not L (fun p=>257 ∣ p+1) β,mul_comm]
    have hmB : (∏p ∈ L.filter (fun p=>¬257 ∣ p+1),β p) ≤ b3*b7*b31*b127*(2048/2047) := by
      simpa [β] using hmBound
    exact mul_le_mul hmB hzBound
      (Finset.prod_nonneg fun p hp => (hpos p (Finset.mem_filter.mp hp).1).le)
      (by norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127])
  have htwo : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^24 := by gcongr; norm_num
  have hcore : ((1+257^e:ℕ):ℚ)/(257^e:ℕ) ≤ 1+1/(257:ℚ)^4 := by
    have hrat : ((1+257^e:ℕ):ℚ)/(257^e:ℕ)=1+1/(257:ℚ)^e := by
      push_cast; field_simp; ring
    rw [hrat]
    gcongr; norm_num
  have hfinal := hmain.trans (mul_le_mul
    (mul_le_mul htwo hcore (by positivity) (by positivity)) hprod
    (Finset.prod_nonneg fun p hp => (hpos p hp).le) (by positivity))
  norm_num [b313,b157,b79,b5,b3,b223,b7,b487,b61,b31,b127] at hfinal
end ExceptionalFiveBranch.Depleted257

namespace ExceptionalFiveBranch.Depleted257
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Physical no13/no19 subcase. It only assumes sole repeated257 and5,7 in the
support; the dyadic congruence is not needed for this upper bound. -/
theorem no13_no19_a_le23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : ¬13 ∣ n) (h19 : ¬19 ∣ n) :
    n.factorization 2 ≤ 23 := by
  classical
  by_contra ha
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h5,hn.2.ne'⟩
  have h7mem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h7,hn.2.ne'⟩
  have he5 := simple_of_unique_repeated hn hs h5mem (by decide) (by decide)
  have he7 := simple_of_unique_repeated hn hs h7mem (by decide) (by decide)
  have h3mem := simple_successor_mem hn h5mem he5 Nat.prime_three (by decide) (by decide)
  have he3 := simple_of_unique_repeated hn hs h3mem (by decide) (by decide)
  have he := core257_four_le hn hs he3 he5
  have hz : 257 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr
    (show n.factorization 257 ≠ 0 from by omega)
  have hsimp : ∀p ∈ n.primeFactors,p ≠ 2 → p ≠ 257 → n.factorization p=1 :=
    fun p hp hp2 hpz => simple_of_unique_repeated hn hs hp hp2 hpz
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ))
  have hpinfo {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 257 := by
    obtain ⟨hp,hpz⟩ := Finset.mem_filter.mp hp
    exact ⟨Finset.mem_of_mem_erase hp,Finset.ne_of_mem_erase hp,
      fun h => hpz (Finset.mem_singleton.mpr h)⟩
  have hPexp {p} (hp : p ∈ P) : n.factorization p=1 :=
    hsimp p (hpinfo hp).1 (hpinfo hp).2.1 (hpinfo hp).2.2
  obtain ⟨hP,E⟩ := kernel_balance_one hn hz (by decide) hsimp
  have h3source : ∀p ∈ P,3 ∣ p+1 → p=5 := by
    intro p hp hd
    exact simple_incoming_unique hn (hpinfo hp).1 h5mem (hPexp hp) he5
      Nat.prime_three (by decide) he3 hd (by decide)
  have h3res : ∀p ∈ P,p ≠ 3 → p ≠ 5 → p%3=1 :=
    fun p hp hp3 hp5 => simple_mod_three hn he3 he5 (hpinfo hp).1 (hPexp hp) hp3 hp5
  have h13P : 13 ∉ P := fun hp => h13 (Nat.dvd_of_mem_primeFactors (hpinfo hp).1)
  have h19P : 19 ∉ P := fun hp => h19 (Nat.dvd_of_mem_primeFactors (hpinfo hp).1)
  have h49 : ∀p ∈ P,¬49 ∣ p+1 := by
    intro p hp hd
    have hc : p+1 ∣ 2*n := by
      simpa [hPexp hp,Nat.add_comm] using component_dvd hn (hpinfo hp).1
    exact simple_square_not_dvd hn (by norm_num : Nat.Prime 7) (by decide) he7 (hd.trans hc)
  have h11d : ∀p ∈ P,¬11 ∣ p+1 := by
    intro p hp hd
    have hmem := simple_successor_mem hn (hpinfo hp).1 (hPexp hp)
      (by norm_num : Nat.Prime 11) (by decide) hd
    have he11 := hsimp 11 hmem (by decide) (by decide)
    have hmod := simple_mod_three hn he3 he5 hmem he11 (by decide) (by decide)
    norm_num at hmod
  have h13d : ∀p ∈ P,¬13 ∣ p+1 := by
    intro p hp hd
    have hmem := simple_successor_mem hn (hpinfo hp).1 (hPexp hp)
      (by norm_num : Nat.Prime 13) (by decide) hd
    exact h13 (Nat.dvd_of_mem_primeFactors hmem)
  exact table P (by omega) he hP E h3source h3res h13P h19P h49 h11d h13d

/-- The registered padicValNat form of the same actual bound. -/
theorem no13_no19_padic_le23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h13 : ¬13 ∣ n) (h19 : ¬19 ∣ n) :
    padicValNat 2 n ≤ 23 := by
  simpa only [Nat.factorization_def n Nat.prime_two] using
    no13_no19_a_le23 hn hs h5 h7 h13 h19
end ExceptionalFiveBranch.Depleted257
