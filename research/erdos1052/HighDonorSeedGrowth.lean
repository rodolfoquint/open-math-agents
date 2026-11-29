import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
/-! Large prime factors of the binary and ternary prime-power successors in the
sole-repeated-three branch of Erdős 1052. The normalized unitary product follows
the registered work of @adammcarter and @heavydawson. This continues @defvs's
three-adic ledger in note #274022 and @cole-dexter's odd branch in #47528.

If a simple donor's successor is divisible by 19683, either that donor divides
a seed and is at least 590489, or a subsequent simple prime is at least four
times the donor minus one, forcing a seed prime of at least 1259707. -/

namespace OddThreeDonors

set_option maxHeartbeats 3000000 in
/-- No prime below 314927 has a successor divisible by 3^9. -/
theorem high_donor_minimum {q : ℕ} (hq : q.Prime) (hd : 19683∣q+1) : 314927≤q := by
  have h2 : q≠2 := by rintro rfl; norm_num at hd
  have ho := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
  obtain ⟨k,hk⟩ := hd
  by_contra! hl
  have hk16 : k<16 := by omega
  have hk0 : 0<k := by omega
  have hke : k%2=0 := by omega
  interval_cases k <;> first | omega | skip
  · have hqv : q=39365 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=5) (by decide) (by decide) (by decide) hq
  · have hqv : q=78731 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=131) (by decide) (by decide) (by decide) hq
  · have hqv : q=118097 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=7) (by decide) (by decide) (by decide) hq
  · have hqv : q=157463 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=53) (by decide) (by decide) (by decide) hq
  · have hqv : q=196829 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=149) (by decide) (by decide) (by decide) hq
  · have hqv : q=236195 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=5) (by decide) (by decide) (by decide) hq
  · have hqv : q=275561 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=11) (by decide) (by decide) (by decide) hq

set_option maxRecDepth 12000 in
theorem high_donor_minimum_attained : Nat.Prime 314927 ∧ 19683∣314927+1 := by norm_num

end OddThreeDonors

namespace OddThreeDonors
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- The largest prime factor above 3 must divide one of the two prime-power successors. -/
theorem seed_at_least {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hq : q∈n.primeFactors) (h3 : 3<q) :
    ∃ p∈n.primeFactors, q≤p ∧ (p∣2^(padicValNat 2 n)+1 ∨ p∣3^(n.factorization 3)+1) := by
  classical
  let p := n.primeFactors.max' ⟨q,hq⟩
  have hp : p∈n.primeFactors := max'_mem _ _
  have hqp : q≤p := le_max' _ _ hq
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hd : p∣∏ r∈n.primeFactors, (1+r^(n.factorization r)) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _
  obtain ⟨r,hr,hd⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).mp hd
  refine ⟨p,hp,hqp,?_⟩
  by_cases h2 : r=2
  · subst r
    left
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hd
  by_cases hr3 : r=3
  · subst r
    exact Or.inr (by simpa only [Nat.add_comm] using hd)
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrpos := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  have hsmall : n.factorization r=1 := by
    by_contra! he
    apply hr3 ((hS r).mp ⟨hrp,h2,(hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [hsmall,pow_one] at hd
  have hle : r≤p := le_max' _ _ hr
  have hodd := Nat.odd_iff.mp (hrp.odd_of_ne_two h2)
  have hoddp := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
  have hlt : 1+r < 2*p := by omega
  have hnz : 0<1+r := by omega
  have hs := Nat.eq_of_dvd_of_lt_two_mul hnz.ne' hd hlt
  omega

end OddThreeDonors

namespace OddThreeDonors
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- A nonseed donor q≡2 mod 3 must receive its factor from a simple prime
at least 4q−1. The multiplier 2 would make that prime a multiple of 3. -/
theorem nonseed_donor_growth {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hq : q∈n.primeFactors)
    (h3 : 3<q) (hmod : q%3=2)
    (h2s : ¬q∣2^(padicValNat 2 n)+1) (h3s : ¬q∣3^(n.factorization 3)+1) :
    ∃ r∈n.primeFactors, 4*q≤r+1 ∧ n.factorization r=1 ∧ q∣r+1 := by
  have qp := Nat.prime_of_mem_primeFactors hq
  have dq : q∣∏ r∈n.primeFactors, (1+r^(n.factorization r)) := by
    rw [prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
  obtain ⟨r,hr,hd⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp dq
  have hr2 : r≠2 := by
    rintro rfl
    apply h2s
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm] using hd
  have hr3 : r≠3 := by
    rintro rfl
    exact h3s (by simpa only [Nat.add_comm] using hd)
  have rp := Nat.prime_of_mem_primeFactors hr
  have hpos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
  have hs : n.factorization r=1 := by
    by_contra! he
    apply hr3 ((hS r).mp ⟨rp,hr2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  rw [hs,pow_one, Nat.add_comm] at hd
  refine ⟨r,hr,?_,hs,hd⟩
  have hro := Nat.odd_iff.mp (rp.odd_of_ne_two hr2)
  have hqo := Nat.odd_iff.mp (qp.odd_of_ne_two (by omega))
  obtain ⟨k,hk⟩ := hd
  by_cases hk4 : 4 ≤ k
  · simpa only [Nat.mul_comm 4 q,←hk] using Nat.mul_le_mul_left q hk4
  have hk4' : k<4 := by omega
  interval_cases k <;> simp only [Nat.mul_zero,Nat.mul_succ] at hk
  · omega
  · omega
  · have hrd : 3∣r := by omega
    exact False.elim (hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rp).mp hrd).symm)
  · omega

end OddThreeDonors

namespace OddThreeDonors

set_option maxHeartbeats 3000000 in
/-- All primes below 590489 whose successors are multiples of 3^9. -/
theorem high_donor_classification {q : ℕ} (hp : q.Prime) (hd : 19683∣q+1) :
    590489≤q ∨ q=314927 ∨ q=472391 ∨ q=511757 := by
  have h2 : q≠2 := by rintro rfl; norm_num at hd
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  obtain ⟨k,hk⟩ := hd
  by_contra! h
  have hk30 : k<30 := by omega
  have hk0 : 0<k := by omega
  have hke : k%2=0 := by omega
  interval_cases k <;> first | omega | skip
  · have v : q=39365 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=5) (by decide) (by decide) (by decide) hp
  · have v : q=78731 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=131) (by decide) (by decide) (by decide) hp
  · have v : q=118097 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=7) (by decide) (by decide) (by decide) hp
  · have v : q=157463 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=53) (by decide) (by decide) (by decide) hp
  · have v : q=196829 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=149) (by decide) (by decide) (by decide) hp
  · have v : q=236195 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=5) (by decide) (by decide) (by decide) hp
  · have v : q=275561 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=11) (by decide) (by decide) (by decide) hp
  · have v : q=354293 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=19) (by decide) (by decide) (by decide) hp
  · have v : q=393659 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=7) (by decide) (by decide) (by decide) hp
  · have v : q=433025 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=5) (by decide) (by decide) (by decide) hp
  · have v : q=551123 := by omega
    subst q
    exact Nat.not_prime_of_dvd_of_lt (m:=17) (by decide) (by decide) (by decide) hp

end OddThreeDonors

namespace Erdos1052HighDonorSeeds

/-- An odd period with power one prevents any power from being minus one. -/
theorem not_dvd_pow_add_one_of_odd_period {q b t a : ℕ}
    (ht : Odd t) (hpow : (b : ZMod q)^t = 1) (hne : (-1 : ZMod q) ≠ 1) :
    ¬ q ∣ b^a+1 := by
  intro hd
  have hcast := (ZMod.natCast_eq_zero_iff (b^a+1) q).mpr hd
  push_cast at hcast
  have ha : (b : ZMod q)^a = -1 := add_eq_zero_iff_eq_neg.mp hcast
  have h := congrArg (fun z : ZMod q => z^t) ha
  rw [pow_right_comm, hpow, one_pow, ht.neg_one_pow] at h
  exact hne h.symm

/-- An even exponent giving minus one rules out minus one at every odd exponent. -/
theorem not_dvd_odd_pow_add_one_of_even_antiperiod {q b t a : ℕ}
    (ht : Even t) (hpow : (b : ZMod q)^t = -1)
    (ha : Odd a) (hne : (-1 : ZMod q) ≠ 1) : ¬ q ∣ b^a+1 := by
  intro hd
  have hcast := (ZMod.natCast_eq_zero_iff (b^a+1) q).mpr hd
  push_cast at hcast
  have hx : (b : ZMod q)^a = -1 := add_eq_zero_iff_eq_neg.mp hcast
  have h := pow_right_comm (b : ZMod q) a t
  rw [hx, hpow, ht.neg_one_pow, ha.neg_one_pow] at h
  exact hne h.symm

/-- A period consisting of d times an odd number excludes exponents divisible by d. -/
theorem not_dvd_pow_add_one_of_multiple_period {q b d t e : ℕ}
    (ht : Odd t) (hpow : (b : ZMod q)^(d*t) = 1)
    (he : d ∣ e) (hne : (-1 : ZMod q) ≠ 1) : ¬ q ∣ b^e+1 := by
  obtain ⟨k, rfl⟩ := he
  have hbase : ((b^d : ℕ) : ZMod q)^t = 1 := by
    simpa only [Nat.cast_pow, ← pow_mul] using hpow
  simpa only [← pow_mul] using
    (not_dvd_pow_add_one_of_odd_period (a := k) ht hbase hne)

private theorem two_314927 : (2 : ZMod 314927)^157463 = 1 := by reduce_mod_char
private theorem three_314927 : (3 : ZMod 314927)^157463 = 1 := by reduce_mod_char
private theorem two_472391 : (2 : ZMod 472391)^236195 = 1 := by reduce_mod_char
private theorem three_472391 : (3 : ZMod 472391)^236195 = 1 := by reduce_mod_char
private theorem two_511757 : (2 : ZMod 511757)^255878 = -1 := by reduce_mod_char
private theorem three_511757 : (3 : ZMod 511757)^(4*127939) = 1 := by reduce_mod_char

theorem exclude_314927 (a e : ℕ) : ¬314927 ∣ 2^a+1 ∧ ¬314927 ∣ 3^e+1 := by
  constructor
  · exact not_dvd_pow_add_one_of_odd_period (by decide : Odd 157463) two_314927 (by decide)
  · exact not_dvd_pow_add_one_of_odd_period (by decide : Odd 157463) three_314927 (by decide)

theorem exclude_472391 (a e : ℕ) : ¬472391 ∣ 2^a+1 ∧ ¬472391 ∣ 3^e+1 := by
  constructor
  · exact not_dvd_pow_add_one_of_odd_period (by decide : Odd 236195) two_472391 (by decide)
  · exact not_dvd_pow_add_one_of_odd_period (by decide : Odd 236195) three_472391 (by decide)

theorem exclude_511757 {a e : ℕ} (ha : Odd a) (he : 4 ∣ e) :
    ¬511757 ∣ 2^a+1 ∧ ¬511757 ∣ 3^e+1 := by
  constructor
  · exact not_dvd_odd_pow_add_one_of_even_antiperiod
      (by decide : Even 255878) two_511757 ha (by decide)
  · exact not_dvd_pow_add_one_of_multiple_period
      (by decide : Odd 127939) three_511757 he (by decide)

/-- Each listed candidate is absent from both exceptional components. -/
theorem high_donor_seed_exclusions {q a e : ℕ}
    (hq : q ∈ ({314927, 472391, 511757} : Finset ℕ))
    (ha : Odd a) (he : e % 8 = 4) : ¬q ∣ 2^a+1 ∧ ¬q ∣ 3^e+1 := by
  have he4 : 4 ∣ e := Nat.dvd_of_mod_eq_zero (by omega)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact exclude_314927 a e
  · exact exclude_472391 a e
  · exact exclude_511757 ha he4

end Erdos1052HighDonorSeeds

namespace OddThreeDonors

/-- A high-multiplicity donor that divides a seed is at least 590489. If it
divides neither seed, a prime divisor of a seed is at least 1259707. -/
theorem high_donor_seed_dichotomy {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hq : q∈n.primeFactors)
    (hd : 19683∣q+1) (ha : Odd (padicValNat 2 n)) (he : n.factorization 3%8=4) :
    (590489≤q ∧ (q∣2^(padicValNat 2 n)+1 ∨ q∣3^(n.factorization 3)+1)) ∨
    (∃ r∈n.primeFactors, 4*q≤r+1 ∧ n.factorization r=1 ∧ q∣r+1 ∧
       ∃ p∈n.primeFactors, r≤p ∧ 1259707≤p ∧
         (p∣2^(padicValNat 2 n)+1 ∨ p∣3^(n.factorization 3)+1)) := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hmin := high_donor_minimum hp hd
  by_cases hs : q∣2^(padicValNat 2 n)+1 ∨ q∣3^(n.factorization 3)+1
  · refine Or.inl ⟨?_,hs⟩
    by_contra! hsmall
    have hc := (high_donor_classification hp hd).resolve_left (by omega)
    have hm : q∈({314927,472391,511757}:Finset ℕ) := by simpa only [Finset.mem_insert,
      Finset.mem_singleton] using hc
    have hbad := Erdos1052HighDonorSeeds.high_donor_seed_exclusions hm ha he
    exact hs.elim hbad.1 hbad.2
  · have hs' := not_or.mp hs
    have mod : q%3=2 := by omega
    obtain ⟨r,hr,h4,hv,hdiv⟩ :=
      nonseed_donor_growth hn hS hq (by omega) mod hs'.1 hs'.2
    obtain ⟨p,hp,hle,hseed⟩ := seed_at_least hn hS hr (by omega)
    exact Or.inr ⟨r,hr,h4,hv,hdiv,p,hp,hle,by omega,hseed⟩

end OddThreeDonors

namespace EvenThreeDonors
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- When the ternary exponent is four modulo eight, the successor of 41
already supplies 7. This rules out 13 and every simple successor divisible by
13, including the prime 511757 in the high ternary progression. -/
theorem no_thirteen_successor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3%8=4) :
    13∉n.primeFactors ∧ ∀ q∈n.primeFactors, 3<q → ¬13∣q+1 := by
  classical
  have simple : ∀ q∈n.primeFactors, q≠2 → q≠3 → n.factorization q=1 := by
    intro q hq h2 h3
    have prime := Nat.prime_of_mem_primeFactors hq
    have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    by_contra! h
    apply h3 ((hS q).mp ⟨prime,h2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have d3 : 3∣n := (dvd_pow_self 3 (by decide : 2≠0)).trans ((hS 3).mpr rfl).2.2
  have m3 := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,d3,hn.2.ne'⟩
  let P := (n.primeFactors.erase 2).filter (fun r => r∉({3}:Finset ℕ))
  obtain ⟨hp,E⟩ := kernel_balance_one hn m3 (by decide) simple
  change ∀ q∈P, q.Prime ∧ q≠2 at hp
  obtain ⟨closure,_,uniq,_,_,_,core,_⟩ := facts hp
    (prime_dvd_prime_pow (e:=n.factorization 3) Nat.prime_three) E
  have h41 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.dvd_41_three_pow he
  have m41 := core 41 (by decide) (by decide) (by decide) h41
  have no13 : 13∉P := by
    intro h13
    have eq := uniq 7 (by decide) (by decide) (by decide) 13 h13 41 m41 (by decide) (by decide)
    omega
  have inP {q : ℕ} (hq : q∈n.primeFactors) (h3 : 3<q) : q∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,hq⟩,by simp; omega⟩
  exact ⟨fun h => no13 (inP h (by decide)),fun q hq h3 d =>
    no13 (closure 13 (by decide) (by decide) (by decide) q (inP hq h3) d)⟩

theorem no_high_511757 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (he : n.factorization 3%8=4) :
    511757∉n.primeFactors := fun h =>
  (no_thirteen_successor hn hS he).2 511757 h (by decide) (by decide)

end EvenThreeDonors

namespace EvenThreeDonors
open OddThreeDonors

/-- The first possible prime source of the prime 314927 is at least 1889561. -/
theorem first_source_lower_bound {r : ℕ} (hp : r.Prime) (lo : 4*314927≤r+1) (hd : 314927∣r+1) :
    1889561≤r := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hbad : r≠1259707 := by
    rintro rfl
    exact Nat.not_prime_of_dvd_of_lt (m:=241) (by decide) (by decide) (by decide) hp
  obtain ⟨j,hj⟩ := hd
  by_cases large : 6≤j
  · have h := Nat.mul_le_mul_left 314927 large
    rw [←hj] at h
    exact Nat.le_of_succ_le_succ h
  have small : j<6 := lt_of_not_ge large
  interval_cases j <;> norm_num at hj <;> omega

/-- The seed dichotomy for a high ternary donor holds for every binary
exponent. An off-seed donor forces a seed factor of at least 1889561. -/
theorem parity_free_high_seed {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) (hq : q∈n.primeFactors)
    (he : n.factorization 3%8=4) (hd : 19683∣q+1) :
    (590489≤q ∧ (q∣2^(padicValNat 2 n)+1 ∨ q∣3^(n.factorization 3)+1)) ∨
    (∃ r∈n.primeFactors, 1889561≤r ∧ n.factorization r=1 ∧ q∣r+1 ∧
      ∃ p∈n.primeFactors, r≤p ∧ (p∣2^(padicValNat 2 n)+1 ∨ p∣3^(n.factorization 3)+1)) := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hc := high_donor_classification hp hd
  have hmin := high_donor_minimum hp hd
  have hn511 : q≠511757 := by rintro rfl; exact no_high_511757 hn hS he hq
  by_cases hs : q∣2^(padicValNat 2 n)+1 ∨ q∣3^(n.factorization 3)+1
  · refine Or.inl ⟨?_,hs⟩
    rcases hc with h | h | h | h
    · exact h
    · subst q
      have bad := Erdos1052HighDonorSeeds.exclude_314927 (padicValNat 2 n) (n.factorization 3)
      exact False.elim (hs.elim bad.1 bad.2)
    · subst q
      have bad := Erdos1052HighDonorSeeds.exclude_472391 (padicValNat 2 n) (n.factorization 3)
      exact False.elim (hs.elim bad.1 bad.2)
    · contradiction
  · obtain ⟨r,hr,h4,hv,hdiv⟩ := nonseed_donor_growth hn hS hq (by omega) (by omega)
      (not_or.mp hs).1 (not_or.mp hs).2
    have large : 1889561≤r := by
      by_cases hqbig : 472391≤q
      · omega
      have hqsmall : q=314927 := by omega
      subst q
      exact first_source_lower_bound (Nat.prime_of_mem_primeFactors hr) h4 hdiv
    obtain ⟨p,hp,hpbig,seed⟩ := seed_at_least hn hS hr (by omega)
    exact Or.inr ⟨r,hr,large,hv,hdiv,p,hp,hpbig,seed⟩

end EvenThreeDonors
