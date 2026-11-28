import LowFermatSupport
import BaseFourLifting
import FiniteSeedCertificate
import RepeatedDonors
import SquarefreeExponent
import TwoNonseedPrimes

/-! # The ordinary low Fermat branch below 2100

For a = 2m with m odd, all prime factors of 4^m+1 other than five
are one modulo twelve. If the unique repeated odd prime z is two
modulo three, it cannot divide the seed. The seed is squarefree and
coprime to m. The simple components must then supply the full exponent
of z. If three does not divide the z-component sum, there are at
least three distinct odd prime factors outside the seed.
-/

namespace LowFermatSeed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private lemma four_pow_mod_three (m : ℕ) : (4^m+1)%3=2 := by
  have h : 4^m ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow m
  change 4^m % 3 = 1 % 3 at h
  omega

/-- When a=2m with m odd, no exceptional base below 2100 that is
two modulo three can occur in the dyadic seed. -/
theorem ordinary_core_not_seed {n z m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100) (hz3 : z%3=2)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : n.factorization 2 = 2*m) (hm : Odd m) : ¬ z ∣ 4^m+1 := by
  intro hzd
  obtain ⟨P,_,mem,_,res,no5,_,_,_,_,h25⟩ := ordinary_support hn hz h7 hs ha hm
  have hres (q) (hq : q.Prime) (hd : q ∣ 4^m+1) (hq3 : q%3=2) : q=5 ∨ q=z := by
    by_cases he : q=z
    · exact Or.inr he
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h4 : 2 ∣ 4^m :=
        dvd_pow (by decide : 2 ∣ 4) hm.pos.ne'
      exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right h4).mp hd)
    exact Or.inl (res q (mem q hq hq2 he hd) hq3)
  have hd5 : 5 ∣ 4^m+1 := by simpa using hm.nat_add_dvd_pow_add_pow 4 1
  have hsq := square_of_second_residue hz (by omega) (four_pow_mod_three m) hz3 hd5 hzd h25 hres
  have hzm := OrdinarySeedLifting.prime_dvd_exponent_lt2100 hz h7 hlt hz3 hsq
  exact LowFermatFinite.no_small_second_seed hz h7 hlt hz3 hm hzm hzd
    (all_divisors_class hm h25 hres) P mem res no5

/-- Five is the sole exception to the one-modulo-twelve condition on
the prime factors of the seed, regardless of the residue of z. -/
theorem ordinary_seed_primes {n z m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : n.factorization 2 = 2*m) (hm : Odd m)
    {q : ℕ} (hq : q.Prime) (hd : q ∣ 4^m+1) : q=5 ∨ q%12=1 := by
  obtain ⟨P,_,mem,_,res,_,_,_,_,_,_⟩ := ordinary_support hn hz h7 hs ha hm
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow (by decide : 2 ∣ 4) hm.pos.ne')).mp hd)
  have hfour := mod_four_of_dvd_one_add_pow_even (p:=2) (e:=2*m) hq hq2
    (by exact ⟨m,by omega⟩) (by simpa [pow_mul,add_comm] using hd)
  have hthree : q%3 ≠ 0 := by
    intro h
    have hd3 := (Nat.dvd_of_mod_eq_zero h).trans hd
    have := four_pow_mod_three m
    omega
  by_cases hq3 : q%3=2
  · by_cases he : q=z
    · subst q
      exact (ordinary_core_not_seed hn hz h7 hlt hq3 hs ha hm hd).elim
    exact Or.inl (res q (mem q hq hq2 he hd) hq3)
  · exact Or.inr (by omega)

/-- In the residue-two branch the entire dyadic seed is squarefree. -/
theorem ordinary_seed_squarefree {n z m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100) (hz3 : z%3=2)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : n.factorization 2 = 2*m) (hm : Odd m) : Squarefree (4^m+1) := by
  have hpos : 0 < n.factorization 2 := by rw [ha]; exact Nat.mul_pos (by decide) hm.pos
  have htwo : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos hpos.ne',hn.2.ne'⟩
  have hd : 2^(n.factorization 2)+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [Nat.add_comm 1] using Finset.dvd_prod_of_mem (fun p => 1+p ^ n.factorization p) htwo
  rw [ha,pow_mul] at hd
  have h4 : 2 ∣ 4^m := dvd_pow (by decide : 2 ∣ 4) hm.pos.ne'
  have hc : Nat.Coprime (4^m+1) 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  have hsn : 4^m+1 ∣ n := hc.dvd_of_dvd_mul_left hd
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hp2
  have hps : p ∣ 4^m+1 := (dvd_mul_right p p).trans hp2
  have hpne : p ≠ 2 := by rintro rfl; omega
  have he := (hs p).mp ⟨hp,hpne,by simpa [pow_two] using hp2.trans hsn⟩
  exact ordinary_core_not_seed hn hz h7 hlt hz3 hs ha hm (he ▸ hps)

/-- Either a single simple donor supplies a square of z, or two distinct
nonseed donors have successors divisible by 4z. In the latter case their
successors have sum at least 12z. -/
theorem ordinary_donor_alternative {n z m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100) (hz3 : z%3=2)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : n.factorization 2 = 2*m) (hm : Odd m) :
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ z^2 ∣ p+1 ∧ 2*z^2 ≤ p+1) ∨
    (∃ p ∈ n.primeFactors, ∃ r ∈ n.primeFactors, p < r ∧
      n.factorization p = 1 ∧ n.factorization r = 1 ∧
      ¬ p ∣ 4^m+1 ∧ ¬ r ∣ 4^m+1 ∧ 4*z ∣ p+1 ∧ 4*z ∣ r+1 ∧ 12*z ≤ (p+1)+(r+1)) := by
  obtain ⟨P,inside,_,succ,res,no5,_,_,hprim,_,_⟩ := ordinary_support hn hz h7 hs ha hm
  obtain ⟨_,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hrep := ((hs z).mpr rfl).2.2
  have hz2 : z ≠ 2 := by omega
  have allowed (p) (hp : p ∈ n.primeFactors) (hd : z ∣ p ^ n.factorization p + 1) :
      p ≠ 2 ∧ n.factorization p = 1 := by
    have h2 : p ≠ 2 := by
      rintro rfl
      rw [ha,pow_mul] at hd
      exact ordinary_core_not_seed hn hz h7 hlt hz3 hs ha hm hd
    have hne : p ≠ z := by
      intro heq
      subst p
      have hf := hz.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
      exact hz.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self z hf.ne')).mp hd)
    exact ⟨h2,hsimple p hp h2 hne⟩
  let square : Prop := ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ z^2 ∣ p+1
  by_cases hsquare : square
  · left
    obtain ⟨p,hp,h2,he,hd⟩ := hsquare
    have hodd := (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd.resolve_left h2
    have hc : Nat.Coprime 2 (z^2) := ((hz.odd_of_ne_two hz2).coprime_two_left).pow_right 2
    exact ⟨p,hp,h2,he,hd,Nat.le_of_dvd (Nat.succ_pos p)
      (hc.mul_dvd_of_dvd_of_dvd (by omega) hd)⟩
  · right
    obtain ⟨p,hp,r,hr,hpr,hp2,hr2,hpe,hre,hpd,hrd⟩ :=
      (QSimpleSources.square_or_two_sources hn hz hz2 hrep allowed).resolve_left hsquare
    have derive (q) (hq : q ∈ n.primeFactors) (hq2 : q≠2) (he : n.factorization q=1)
        (hd : z ∣ q+1) : (¬ q ∣ 4^m+1) ∧ 4*z ∣ q+1 := by
      have hqz : q ≠ z := by
        intro heq
        subst q
        exact hz.not_dvd_one ((Nat.dvd_add_right (dvd_refl z)).mp hd)
      have hqP := (inside q).mpr ⟨hq,hq2,hqz⟩
      have h4z := (donor_cut hz hz3 h7 hqP (hprim q hqP).1 hq2 res (no5 q hqP)
        (succ q hqP) hd).resolve_left (fun h => hsquare ⟨q,hq,hq2,he,h⟩)
      refine ⟨?_,h4z⟩
      intro hseed
      have h4 := mod_four_of_dvd_one_add_pow_even (p:=2) (e:=2*m)
        (hprim q hqP).1 hq2 (by exact ⟨m,by omega⟩)
        (by simpa [pow_mul,add_comm] using hseed)
      have h0 : 4 ∣ q+1 := (dvd_mul_right 4 z).trans h4z
      omega
    obtain ⟨hpns,hp4⟩ := derive p hp hp2 hpe hpd
    obtain ⟨hrns,hr4⟩ := derive r hr hr2 hre hrd
    have hpos : 0 < 4*z := by omega
    have hlow := Nat.le_of_dvd (Nat.succ_pos p) hp4
    have hdiff : 4*z ∣ (r+1)-(p+1) := Nat.dvd_sub hr4 hp4
    have hgap := Nat.le_of_dvd (by omega : 0 < (r+1)-(p+1)) hdiff
    exact ⟨p,hp,r,hr,hpr,hpe,hre,hpns,hrns,hp4,hr4,by omega⟩

end LowFermatSeed

namespace LowFermatSeed

/-- Under the residue-two restriction the odd exponent and the entire
dyadic seed are coprime. -/
theorem ordinary_exponent_coprime {n z m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100) (hz3 : z%3=2)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : n.factorization 2 = 2*m) (hm : Odd m) : Nat.Coprime m (4^m+1) :=
  OrdinarySeedLifting.coprime_exponent_of_squarefree_four_pow_add_one hm
    (ordinary_seed_squarefree hn hz h7 hlt hz3 hs ha hm)

/-- The successor of an ordinary seed prime cannot supply five a
second time, leaving three possibilities modulo sixty besides five. -/
theorem ordinary_seed_prime_mod_sixty {n z m q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100) (hz3 : z%3=2)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : n.factorization 2 = 2*m) (hm : Odd m) (hq : q.Prime) (hd : q ∣ 4^m+1) :
    q=5 ∨ q%60=1 ∨ q%60=13 ∨ q%60=37 := by
  rcases ordinary_seed_primes hn hz h7 hlt hs ha hm hq hd with h | h
  · exact Or.inl h
  right
  obtain ⟨P,_,mem,_,_,no5,_,_,_,_,_⟩ := ordinary_support hn hz h7 hs ha hm
  have hne : q ≠ z := by
    rintro rfl
    exact ordinary_core_not_seed hn hz h7 hlt hz3 hs ha hm hd
  have hp := mem q hq (by omega) hne hd
  have h5 := no5 q hp
  have hq5 : ¬5 ∣ q := by
    intro hdiv
    rcases (Nat.dvd_prime hq).mp hdiv with he | he <;> omega
  omega

end LowFermatSeed

namespace LowFermatSeed

open Erdos1052Supply
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- In the ordinary residue-two branch, the known nonseed primes three and z
cannot exhaust the complement of the dyadic seed. The missing factor of three
in z's successor makes its component charge one, leaving too little total charge. -/
theorem ordinary_three_nonseed_primes {n z m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hz3 : z % 3 = 2)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ha : n.factorization 2 = 2 * m) (hm : Odd m)
    (hnon : ¬z ∣ 4 ^ m + 1) (hthree : ¬3 ∣ 1 + z ^ n.factorization z) :
    3 ≤ (n.primeFactors.erase 2 \ seedPrimes n).card := by
  have haEven : Even (n.factorization 2) := ⟨m, by omega⟩
  have ha0 : 0 < n.factorization 2 := by have := hm.pos; omega
  have heven : Even (n.factorization z) := by
    by_contra he
    obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
    have hk' : n.factorization z = 2 * k + 1 := by omega
    have hmod : z ≡ 2 [MOD 3] := hz3
    have hsq : z ^ 2 ≡ 1 [MOD 3] :=
      (hmod.pow 2).trans (by decide : 2 ^ 2 ≡ 1 [MOD 3])
    have hv : z ^ n.factorization z ≡ 2 [MOD 3] := by
      simpa [hk', pow_add, pow_mul] using (hsq.pow k).mul hmod
    have hv' : z ^ n.factorization z % 3 = 2 := hv
    apply hthree
    apply Nat.dvd_of_mod_eq_zero
    omega
  obtain ⟨O, hO, hmem, hsucc, _⟩ := ordinary_support hn hz h7 hs ha hm
  have hd5 : 5 ∣ 4 ^ m + 1 := by simpa using hm.nat_add_dvd_pow_add_pow 4 1
  have h5O : 5 ∈ O := hmem 5 (by decide) (by decide) (by omega) hd5
  have h3O : 3 ∈ O := hsucc 5 h5O 3 (by decide) (by decide) (by omega) (by decide)
  have h5n : 5 ∈ n.primeFactors := ((hO 5).mp h5O).1
  have h3n : 3 ∈ n.primeFactors := ((hO 3).mp h3O).1
  have hzn : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hz, (dvd_pow_self z (by decide : 2 ≠ 0)).trans (((hs z).mpr rfl).2.2), hn.2.ne'⟩
  obtain ⟨_, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have he3 : n.factorization 3 = 1 := hsimple 3 h3n (by decide) (by omega)
  have h5P : 5 ∈ seedPrimes n := Finset.mem_filter.mpr
    ⟨h5n, by decide, by simpa [ha, pow_mul] using hd5⟩
  let Q := n.primeFactors.erase 2 \ seedPrimes n
  have h3Q : 3 ∈ Q := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_erase.mpr ⟨by decide, h3n⟩, ?_⟩
    intro h
    have := seed_prime_mod_four haEven h
    norm_num at this
  have hzQ : z ∈ Q := by
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_erase.mpr ⟨by omega, hzn⟩, ?_⟩
    intro h
    have hd := (Finset.mem_filter.mp h).2.2
    exact hnon (by simpa [ha, pow_mul] using hd)
  have hpair : ({3, z} : Finset ℕ) ⊆ Q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact h3Q
    · exact hzQ
  have hcz : ({3, z} : Finset ℕ).card = 2 := by simp [show 3 ≠ z by omega]
  by_contra hsmall
  change ¬3 ≤ Q.card at hsmall
  have hQeq : Q = {3, z} := (Finset.eq_of_subset_of_card_le hpair (by omega)).symm
  have hvz : padicValNat 2 (1 + z ^ n.factorization z) = 1 := by
    simpa [Nat.add_comm] using UnitaryParity.even_power_valuation (hz.odd_of_ne_two (by omega)) heven
  have hv3 : padicValNat 2 (1 + 3 ^ n.factorization 3) = 2 := by
    rw [he3]
    change padicValNat 2 (2 ^ 2) = 2
    exact padicValNat.prime_pow 2
  have hsum : (∑ q ∈ Q, padicValNat 2 (1 + q ^ n.factorization q)) = 3 := by
    rw [hQeq]
    simp [show 3 ≠ z by omega, hv3, hvz]
  have hb := seed_complement_balance hn haEven ha0
  change n.factorization 2 + 1 = (seedPrimes n).card + ∑ q ∈ Q, _ at hb
  rw [hsum] at hb
  have hbound := single_charge_large ha0 hb (seed_power_bound haEven)
  have hmod := Nat.odd_iff.mp hm
  have ha2 : n.factorization 2 = 2 := by omega
  have hpos := Finset.card_pos.mpr ⟨5, h5P⟩
  omega

end LowFermatSeed

namespace LowFermatSeed

/-- At least three odd prime factors lie outside the seed under the actual
ordinary-branch conditions and the exclusion of three from the core sum. -/
theorem ordinary_three_outside_seed {n z m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100) (hz3 : z%3=2)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : n.factorization 2 = 2*m) (hm : Odd m)
    (hthree : ¬3 ∣ 1 + z ^ n.factorization z) :
    3 ≤ (n.primeFactors.erase 2 \ Erdos1052Supply.seedPrimes n).card :=
  ordinary_three_nonseed_primes hn hz h7 hz3 hs ha hm
    (ordinary_core_not_seed hn hz h7 hlt hz3 hs ha hm) hthree

end LowFermatSeed
