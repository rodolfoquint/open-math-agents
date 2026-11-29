import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
# Prime-power layers for the residue-one branch of Erdős 1052

Take a prime p congruent to one modulo three, put d=p^(j+1), and write
L=(16^d+1)/(16^(p^j)+1). Each prime r dividing L is new at this index
and satisfies 16d | r−1. The exact p-adic valuation of L−1 is
j+v_p(2^(p−1)−1), including all possible Wieferich excess.

Assume a is the exponent of two in a unitary perfect number n, a is four
modulo eight, and d divides a. Suppose B bounds both the repeated odd prime
divisors of n in 2^a+1 and the prime divisors of 2^a+1 congruent to two
modulo three. For B ≤ 16d, L is squarefree. Every prime r of L satisfies
48d | r−1 and occurs once in n and 2^a+1. If p is ordinary, some r has
v_p(r−1)=j+1. If p is base-two Wieferich, either every r is one modulo
p^(j+2) or two distinct r have v_p(r−1)=j+1.

Let D be the product of (r+1)/2 over the primes of L. Then (2^a+1)D
divides the odd part of n, D is coprime to L, and D is one modulo 24d.
For any positive k with 2^k ≤ 48d, the k-th power of the odd part exceeds
(2^a+1)^k L^(k−1). Six explicit exponent divisors give concrete lower
bounds on B. A seventh test gives B ≥ 171102593 when 1093 divides a.
At this Wieferich index some r has 1093-adic depth either j+1 or j+2. Conversely, for a=4p at p=7,13,37, the only prime divisor
of the binary seed congruent to two modulo three is 17. These examples
concern arithmetic exponents and assert no existence of n. A uniform
bound on d in the registered branch remains open.

The multiplicative order of 16 at a layer prime is exactly 2d. Distinct
prime-power indices therefore have disjoint prime divisors. For any finite
family of distinct high indices d in a, the product of all the factors
48d divides Euler’s totient of n. The valuations of L−1 at 3 and 5 are
1+v_3(p−1) and 1+v_5(p−1), respectively, independently of j.

The order, quadratic-residue and binary lifting arguments build on
@AlfredMelson's #54264. The source product is inherited from @adammcarter.
The valuation transfer and square criterion were previously contributed by
@CataP97 (#52004) and @cbastean (#47405). The factors 148961 and 994769
occur in prior sieves by @adammcarter (#2786) and @Dugongue (#6856). Parent sources are
pinned at 26899e87b8e08bb4e20ecf773236f0fcd84cdf93.
-/

/- Valuation transfer for an odd prime dividing `2^a + 1`.
The proof applies Mathlib's odd-prime LTE to the common exponent
`(2*a)*(p-1)` in two ways, and then cancels the prime-to-p factors.
-/

namespace OddPrimeValuation

/-- The fixed Fermat seed is divisible by every odd prime. -/
theorem dvd_fermat_seed {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p ∣ 2^(p-1)-1 := by
  have hp2 : ¬p ∣ 2 := by
    intro h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  exact Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp
    (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr hp2)))

/-- The Fermat seed has positive p-adic valuation. -/
theorem fermat_seed_factorization_pos {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    0 < (2^(p-1)-1).factorization p := by
  have hpow : 1 < (2:ℕ)^(p-1) :=
    Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by norm_num)
  exact hp.factorization_pos_of_dvd (by omega) (dvd_fermat_seed hp hodd)

theorem odd_prime_pow_add_one_factorization {p a : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (ha : 0 < a) (hd : p ∣ 2^a+1) :
    (2^a+1).factorization p =
      (2^(p-1)-1).factorization p + a.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hodd
  have hp2 : ¬p ∣ 2 := by
    intro h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hpbase (b : ℕ) : ¬p ∣ 2^b := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpow : 1 < 2^a := Nat.one_lt_pow ha.ne' (by norm_num)
  have hpm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have h2a : 0 < 2*a := by omega
  have hdouble : 2^(2*a)-1 = (2^a-1)*(2^a+1) := by
    rw [Nat.mul_comm 2 a, pow_mul]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ 2^a),
      Nat.sub_add_cancel (by nlinarith : 1 ≤ (2^a)^2)]
  have hnotminus : ¬p ∣ 2^a-1 := by
    intro hm
    have hsub := Nat.dvd_sub hd hm
    have heq : (2^a+1)-(2^a-1) = 2 := by omega
    exact hp2 (heq ▸ hsub)
  have hdouble_dvd : p ∣ 2^(2*a)-1 := by
    rw [hdouble]
    exact dvd_mul_of_dvd_right hd _
  have hfermat := dvd_fermat_seed hp hodd
  have hpm_not : ¬p ∣ p-1 := by
    intro h
    have := Nat.le_of_dvd hpm h
    omega
  have hfirst := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow h2a.ne' (by norm_num) : 1 < 2^(2*a))
    hdouble_dvd (hpbase (2*a)) hpm.ne'
  have hsecond := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow hpm.ne' (by norm_num) : 1 < 2^(p-1))
    hfermat (hpbase (p-1)) h2a.ne'
  have hsame : (2^(2*a))^(p-1) = (2^(p-1))^(2*a) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (2*a)]
  have hvalbase : padicValNat p (2^(2*a)-1) = padicValNat p (2^a+1) := by
    rw [hdouble, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnotminus, zero_add]
  have hvalexp : padicValNat p (2*a) = padicValNat p a := by
    rw [padicValNat.mul (by norm_num) ha.ne', padicValNat.eq_zero_of_not_dvd hp2,
      zero_add]
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hpm_not, add_zero] at hfirst hsecond
  rw [hsame, hvalbase] at hfirst
  rw [hvalexp] at hsecond
  simpa only [Nat.factorization_def _ hp] using hfirst.symm.trans hsecond

/-- A square divisor comes either from the exponent or from the fixed Fermat seed. -/
theorem square_dvd_pow_add_one_iff {p a : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (ha : 0 < a) (hd : p ∣ 2^a+1) :
    p^2 ∣ 2^a+1 ↔ p ∣ a ∨ p^2 ∣ 2^(p-1)-1 := by
  have hpm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hseed : 2^(p-1)-1 ≠ 0 := by
    have := Nat.one_lt_pow hpm.ne' (by norm_num : 1 < (2:ℕ))
    omega
  have hseedpos := fermat_seed_factorization_pos hp hodd
  rw [hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (2^a)),
    hp.dvd_iff_one_le_factorization ha.ne', hp.pow_dvd_iff_le_factorization hseed,
    odd_prime_pow_add_one_factorization hp hodd ha hd]
  omega

end OddPrimeValuation

/-
Physical high binary-seed primes for the #54264 branch.

The source-product and two-source square argument are inherited from
@adammcarter's canonical three-ledger reduction.  The cutoff application follows
@AlfredMelson's `BinaryPairCutoff.pair_bound` in #54264.  The exponent/Fermat-seed
conclusion uses the separate Mathlib-LTE module `OddPrimeValuation`.
Only positivity of the binary exponent is needed; the final wrapper specializes
the actual branch condition `a % 8 = 4`.
-/

namespace BinaryHighPrime

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src two_src le_fact_of_sq)

/-- A binary-seed prime above the repeated-seed cutoff has valuation one in both
the source and the unitary perfect number.  It has no other component source. -/
theorem high_seed_prime {n a B p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : a = padicValNat 2 n)
    (ha0 : 0 < a)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (cap : ∀ q ∈ S, q ∣ 2 ^ a + 1 → q ≤ B)
    (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) (hlarge : B < p) :
    n.factorization p = 1 ∧ (2 ^ a + 1).factorization p = 1 ∧
      ¬ p ∣ a ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧
      (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ¬ p ∣ ∏ z ∈ n.primeFactors.erase 2, (1 + z ^ n.factorization z) := by
  have hna : n.factorization 2 = a := (fact2_eq n).trans ha.symm
  have h2 : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two, ?_, hn.2.ne'⟩
    exact (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega)
  have hp2 : p ≠ 2 := by
    intro heq
    subst p
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0.ne'
    have h := Nat.dvd_sub hd hpow
    norm_num at h
  have hsrc : p ∣ 1 + 2 ^ n.factorization 2 := by simpa [hna, add_comm] using hd
  have hpn : p ∣ n := dvd_of_dvd_two_mul (cop2 hp hp2)
    (dvd_two_mul_of_src hn h2 hsrc)
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hnotS : p ∉ S := fun h => (not_le_of_gt hlarge) (cap p h hd)
  have hnval : n.factorization p = 1 := by
    have hlo := fact_pos hmem
    have hhi : ¬ 2 ≤ n.factorization p := by
      intro h
      exact hnotS ((hS p).mpr ⟨hp, hp2,
        (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have hseedval : (2 ^ a + 1).factorization p = 1 := by
    have hlo := (hp.dvd_iff_one_le_factorization (by positivity : 2 ^ a + 1 ≠ 0)).mp hd
    have hhi : ¬ 2 ≤ (2 ^ a + 1).factorization p := by
      intro h
      have hsquare : p * p ∣ 1 + 2 ^ n.factorization 2 := by
        simpa [hna, sq, add_comm] using
          (hp.pow_dvd_iff_le_factorization (by positivity : 2 ^ a + 1 ≠ 0)).mpr h
      have hbad := le_fact_of_sq hn.2.ne' hp hp2 (dvd_two_mul_of_src hn h2 hsquare)
      omega
    omega
  have hlt := OddPrimeValuation.odd_prime_pow_add_one_factorization hp hp2 ha0 hd
  have hfermat := OddPrimeValuation.fermat_seed_factorization_pos hp hp2
  have hnotexp : ¬ p ∣ a := by
    intro h
    have := (hp.dvd_iff_one_le_factorization ha0.ne').mp h
    omega
  have hnotWieferich : ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
    intro h
    have hpos : 0 < 2 ^ (p - 1) - 1 := by
      have := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by norm_num : 1 < (2 : ℕ))
      omega
    have := (hp.pow_dvd_iff_le_factorization hpos.ne').mp h
    omega
  have hother : ∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z := by
    intro z hz hfeed
    obtain ⟨hz2, hzn⟩ := Finset.mem_erase.mp hz
    have hbad := le_fact_of_sq hn.2.ne' hp hp2
      (two_src hn h2 hzn hz2.symm hsrc hfeed)
    omega
  refine ⟨hnval, hseedval, hnotexp, hnotWieferich, hother, ?_⟩
  intro hprod
  obtain ⟨z, hz, hd⟩ := (hp.prime.dvd_finsetProd_iff _).mp hprod
  exact hother z hz hd

/-- The high-prime package in the literal congruence branch of #54264.H1. -/
theorem high_seed_prime_of_mod_eight {n a B p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : a = padicValNat 2 n)
    (ha8 : a % 8 = 4)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (cap : ∀ q ∈ S, q ∣ 2 ^ a + 1 → q ≤ B)
    (hp : p.Prime) (hd : p ∣ 2 ^ a + 1) (hlarge : B < p) :
    n.factorization p = 1 ∧ (2 ^ a + 1).factorization p = 1 ∧
      ¬ p ∣ a ∧ ¬ p ^ 2 ∣ 2 ^ (p - 1) - 1 ∧
      (∀ z ∈ n.primeFactors.erase 2, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ¬ p ∣ ∏ z ∈ n.primeFactors.erase 2, (1 + z ^ n.factorization z) :=
  high_seed_prime hn ha (by omega) hS cap hp hd hlarge

end BinaryHighPrime

/- Exact three-adic depth of the cubic shell in @AlfredMelson's #54264
three-power branch. The prior argument supplies divisibility; these lemmas
record the exact depth and extract a prime at that depth when every shell
prime satisfies the lower congruence. No physical cutoff is asserted. -/
namespace CubicShell
open Finset
open scoped Classical

/-- A nontrivial congruence of a number is detected at one of its prime factors. -/
theorem exists_prime_not_one_mod {N d : ℕ} (hN : N ≠ 0) (hnot : ¬d ∣ N-1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ¬d ∣ p-1 := by
  by_contra! h
  have hm : (N : ZMod d) = 1 := calc
    (N : ZMod d) = ((∏ p ∈ N.primeFactors, p^N.factorization p : ℕ) : ZMod d) :=
      congrArg (fun n : ℕ => (n : ZMod d)) (Nat.prod_primeFactors_pow_factorization hN)
    _ = ∏ p ∈ N.primeFactors, (p : ZMod d)^N.factorization p := by push_cast; rfl
    _ = 1 := by
      apply prod_eq_one
      intro p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      have he := (ZMod.natCast_eq_zero_iff (p-1) d).mpr
        (h p pr (Nat.dvd_of_mem_primeFactors hp))
      rw [Nat.cast_sub pr.one_le, Nat.cast_one] at he
      rw [sub_eq_zero.mp he,one_pow]
  apply hnot
  apply (ZMod.natCast_eq_zero_iff (N-1) d).mp
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hN),Nat.cast_one,hm,sub_self]

end CubicShell

/- Prime-power cyclotomic layers of base 16. The shell congruence, order
certificate, and strengthened dyadic divisibility are reused from @AlfredMelson's
canonical #54264. Frobenius excludes the old denominator at every prime other
than 17; hence every prime divisor of the layer is primitive at this depth. -/
namespace PrimitiveOrder54264

/-- Frobenius makes the old denominator congruent to 17 modulo p. -/
theorem index_not_dvd_old {p : ℕ} (hp : p.Prime) (hp17 : p ≠ 17) (j : ℕ) :
    ¬p ∣ 16^(p^j)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  intro hd
  have h := (ZMod.natCast_eq_zero_iff (16^(p^j)+1) p).mpr hd
  push_cast at h
  rw [ZMod.pow_card_pow] at h
  have h17 : p ∣ 17 := (ZMod.natCast_eq_zero_iff 17 p).mp (by norm_num at h ⊢; exact h)
  exact hp17 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h17)

/-- All layer primes are new, with the full prime-power and dyadic order bound. -/
theorem prime_layer_order {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp17 : p ≠ 17) (j : ℕ) (hr : r.Prime)
    (hd : r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1)) :
    16*p^(j+1) ∣ r-1 ∧ ¬r ∣ 16^(p^j)+1 := by
  have ho : Odd p := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  obtain ⟨Q,hQ,rule⟩ := CommonBinaryPrime.shell (x:=16^(p^j)) ho
  have hfull : 16^(p^(j+1))+1=(16^(p^j)+1)*Q := by
    simpa only [pow_succ, pow_mul] using hQ
  have heq : (16^(p^(j+1))+1)/(16^(p^j)+1)=Q := by
    rw [hfull]
    simp
  have hrQ : r ∣ Q := heq ▸ hd
  have hnew : ¬r ∣ 16^(p^j)+1 := by
    intro hold
    have hpr : r ∣ p := Nat.dvd_of_mod_eq_zero
      ((rule r hold).symm.trans (Nat.mod_eq_zero_of_dvd hrQ))
    have he : r=p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hpr
    exact index_not_dvd_old hp hp17 j (he ▸ hold)
  have hrfull : r ∣ 16^(p^(j+1))+1 := by
    rw [hfull]
    exact dvd_mul_of_dvd_right hrQ _
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    have hn : p^(j+1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hpow : 2 ∣ 16^(p^(j+1)) := dvd_pow (by decide) hn
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right hpow).mp hrfull)
  have hord := CommonBinaryPrime.order_certificate hp ho hr hrfull hnew
  have hbinary : r ∣ 2^(4*p^(j+1))+1 := by
    simpa only [pow_mul, show (2:ℕ)^4=16 by decide] using hrfull
  have hdyadic : 16 ∣ r-1 := by
    exact NinthGrowth.extra_two (k:=2) hr hr2 (by omega)
      (by exact dvd_mul_right 4 (p^(j+1))) hbinary
  have hcop : Nat.Coprime 16 (p^(j+1)) := by
    have h2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr hp2.symm
    exact h2p.pow_left 4 |>.pow_right (j+1)
  exact ⟨hcop.mul_dvd_of_dvd_of_dvd hdyadic hord,hnew⟩

/-- The residue-one hypothesis excludes both exceptional index primes. -/
theorem residue_one_prime_layer_order {p r : ℕ} (hp : p.Prime) (h3 : p%3=1)
    (j : ℕ) (hr : r.Prime)
    (hd : r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1)) :
    16*p^(j+1) ∣ r-1 ∧ ¬r ∣ 16^(p^j)+1 :=
  prime_layer_order hp (by omega) (by omega) j hr hd

end PrimitiveOrder54264

/- Exact valuation of a 16-based prime-power layer minus one.
This generalizes the cubic-shell calculation in the #54264 context. The exact
odd-prime LTE API and Fermat seed divisibility are reused from OddPrimeValuation;
the Frobenius denominator observation was independently checked by qa_a402459.
No unitary-perfect-number hypothesis or uniform cutoff is asserted. -/
namespace PrimeLayerValuation

/-- Frobenius reduces the denominator to17 modulo the tower prime. -/
theorem denominator_not_dvd {p : ℕ} (hp : p.Prime) (hp17 : p ≠ 17) (j : ℕ) :
    ¬p ∣ 16^(p^j)+1 :=
  PrimitiveOrder54264.index_not_dvd_old hp hp17 j

/-- Exact natural-number identity behind the valuation calculation. -/
theorem layer_sub_one_identity {X p : ℕ} (hX : 1 < X) (hp : Odd p) (hp1 : 1 < p) :
    (X+1)*((X^p+1)/(X+1)-1) = X*(X^(p-1)-1) := by
  have hd : X+1 ∣ X^p+1 := by simpa only [one_pow] using hp.nat_add_dvd_pow_add_pow X 1
  have hmul : (X+1)*((X^p+1)/(X+1)) = X^p+1 := Nat.mul_div_cancel' hd
  have hpow : X^p = X*X^(p-1) := by
    rw [←pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have he : 1 < X^(p-1) := Nat.one_lt_pow (by omega) hX
  have hlarge : X+1 ≤ X^p+1 := by rw [hpow]; nlinarith
  have hL : 1 ≤ (X^p+1)/(X+1) := Nat.div_pos hlarge (by omega)
  nlinarith [Nat.sub_add_cancel hL, Nat.sub_add_cancel (by omega : 1 ≤ X^(p-1))]

/-- The exact layer-minus-one valuation, including possible Wieferich excess
in the fixed Fermat seed. -/
theorem layer_sub_one_factorization {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp17 : p ≠ 17) (j : ℕ) :
    (((16^(p^j))^p+1)/(16^(p^j)+1)-1).factorization p =
      (2^(p-1)-1).factorization p+j := by
  have : Fact p.Prime := ⟨hp⟩
  let X : ℕ := 16^(p^j)
  have hpodd := hp.odd_of_ne_two hp2
  have hx : 1 < X := Nat.one_lt_pow (pow_ne_zero j hp.ne_zero) (by norm_num)
  have hpm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have hA : 1 < X^(p-1) := Nat.one_lt_pow hpm.ne' hx
  have hden : ¬p ∣ X+1 := denominator_not_dvd hp hp17 j
  have hpbase : ¬p ∣ 2 := by
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hXunit : ¬p ∣ X := by
    intro h
    have h16 := hp.dvd_of_dvd_pow h
    have htwo := hp.dvd_of_dvd_pow (show p ∣ 2^4 by simpa using h16)
    exact hpbase htwo
  have hid := layer_sub_one_identity hx hpodd hp.one_lt
  have hL : (X^p+1)/(X+1)-1 ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hid
    have : 0 < X*(X^(p-1)-1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hval := congrArg (padicValNat p) hid
  rw [padicValNat.mul (by omega) hL, padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd hden, padicValNat.eq_zero_of_not_dvd hXunit,
    zero_add, zero_add] at hval
  have hLTE := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow hpm.ne' (by norm_num : 1 < (2:ℕ)))
    (OddPrimeValuation.dvd_fermat_seed hp hp2)
    (fun h => hpbase (hp.dvd_of_dvd_pow h))
    (mul_ne_zero (by decide : (4:ℕ) ≠ 0) (pow_ne_zero j hp.ne_zero))
  have heq : X^(p-1) = (2^(p-1))^(4*p^j) := by
    dsimp [X]
    rw [show (16:ℕ)=2^4 by norm_num, ←pow_mul, ←pow_mul, ←pow_mul]
    congr 1
    ring
  have hfour : ¬p ∣ 4 := by
    intro h
    exact hpbase (hp.dvd_of_dvd_pow (show p ∣ 2^2 by simpa using h))
  have hexp : padicValNat p (4*p^j) = j := by
    rw [padicValNat.mul (by decide) (pow_ne_zero j hp.ne_zero),
      padicValNat.eq_zero_of_not_dvd hfour, padicValNat.prime_pow, zero_add]
  simp only [one_pow, hexp] at hLTE
  change (((X^p+1)/(X+1)-1).factorization p) = _
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, hval, heq, hLTE]

/-- The exact #54264.H2 congruence excludes the two exceptional primes. -/
theorem layer_sub_one_factorization_of_mod_three {p : ℕ} (hp : p.Prime)
    (hp3 : p%3 = 1) (j : ℕ) :
    (((16^(p^j))^p+1)/(16^(p^j)+1)-1).factorization p =
      (2^(p-1)-1).factorization p+j :=
  layer_sub_one_factorization hp (by omega) (by omega) j

/-- Equivalent consecutive-level form, matching the primitive-order interface. -/
theorem tower_layer_sub_one_factorization {p : ℕ} (hp : p.Prime)
    (hp3 : p%3 = 1) (j : ℕ) :
    ((16^(p^(j+1))+1)/(16^(p^j)+1)-1).factorization p =
      (2^(p-1)-1).factorization p+j := by
  simpa only [pow_succ, pow_mul] using layer_sub_one_factorization_of_mod_three hp hp3 j

end PrimeLayerValuation

/- A squarefree product congruent to one cannot have exactly one prime
factor failing that congruence.  This holds for every natural modulus. -/
namespace ResidueOneLayers
open Finset

theorem cast_one_iff {x m : ℕ} (hx : 1 ≤ x) :
    (x : ZMod m) = 1 ↔ m ∣ x-1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hx, Nat.cast_one, sub_eq_zero]

theorem squarefree_no_single_exception {L m : ℕ} (pos : 0 < L)
    (sq : Squarefree L) (deep : m ∣ L-1) :
    (∀ r ∈ L.primeFactors, m ∣ r-1) ∨
    ∃ r ∈ L.primeFactors, ∃ s ∈ L.primeFactors,
      r ≠ s ∧ ¬ m ∣ r-1 ∧ ¬ m ∣ s-1 := by
  classical
  by_cases all : ∀ r ∈ L.primeFactors, m ∣ r-1
  · exact Or.inl all
  push Not at all
  obtain ⟨r,hr,bad⟩ := all
  by_contra! no
  have rest : (∏ s ∈ L.primeFactors.erase r, (s : ZMod m)) = 1 := by
    apply prod_eq_one
    intro s hs
    obtain ⟨ne,mem⟩ := mem_erase.mp hs
    apply (cast_one_iff (Nat.prime_of_mem_primeFactors mem).one_le).mpr
    exact no.2 r hr s mem ne.symm bad
  have total : (L : ZMod m) = r := calc
    (L : ZMod m) = ((∏ s ∈ L.primeFactors, s : ℕ) : ZMod m) := by
      rw [Nat.prod_primeFactors_of_squarefree sq]
    _ = ∏ s ∈ L.primeFactors, (s : ZMod m) := by push_cast; rfl
    _ = r := by rw [← mul_prod_erase _ _ hr, rest, mul_one]
  exact bad ((cast_one_iff (Nat.prime_of_mem_primeFactors hr).one_le).mp
    (total.symm.trans ((cast_one_iff pos).mpr deep)))

end ResidueOneLayers

/- Ordinary versus Wieferich depth in the #54264 prime-power layers.
The exact valuation is supplied by PrimeLayerValuation, all-prime lower depth
by PrimitiveOrder54264 (using @AlfredMelson's canonical order helpers), and the
squarefree no-single-exception argument by ResidueOneLayers.SingleException.
The conclusion remains arithmetic; no physical cutoff is asserted. -/
namespace PrimeLayerDepthCases

/-- Every odd-prime layer at this base is greater than one. -/
theorem layer_gt_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    1 < (16^(p^(j+1))+1)/(16^(p^j)+1) := by
  let X : ℕ := 16^(p^j)
  have hx : 1 < X := Nat.one_lt_pow (pow_ne_zero j hp.ne_zero) (by norm_num)
  have hxp : 1 < X^(p-1) := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' hx
  have hid := PrimeLayerValuation.layer_sub_one_identity hx (hp.odd_of_ne_two hp2) hp.one_lt
  have hpos : 0 < (X+1)*((X^p+1)/(X+1)-1) := by
    rw [hid]
    exact Nat.mul_pos (by omega) (by omega)
  have hL : 1 < (X^p+1)/(X+1) := by
    by_contra hn
    have hz : (X^p+1)/(X+1)-1 = 0 := by omega
    simp [hz] at hpos
  simpa only [X, pow_succ, pow_mul] using hL

private theorem exact_layer_valuation {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp17 : p ≠ 17) (j : ℕ) :
    ((16^(p^(j+1))+1)/(16^(p^j)+1)-1).factorization p =
      (2^(p-1)-1).factorization p+j := by
  simpa only [pow_succ, pow_mul] using
    PrimeLayerValuation.layer_sub_one_factorization hp hp2 hp17 j

/-- An ordinary index prime forces a prime factor at exactly depth j+1. -/
theorem ordinary_layer_depth {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp17 : p ≠ 17) (j : ℕ) (ordinary : ¬p^2 ∣ 2^(p-1)-1) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1) ∧
      p^(j+1) ∣ r-1 ∧ ¬p^(j+2) ∣ r-1 ∧ (r-1).factorization p=j+1 := by
  let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
  have hL : 1 < L := layer_gt_one hp hp2 j
  have hF : 2^(p-1)-1 ≠ 0 := by
    have := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by norm_num : 1 < (2:ℕ))
    omega
  have hbasepos := OddPrimeValuation.fermat_seed_factorization_pos hp hp2
  have hbasehi : ¬2 ≤ (2^(p-1)-1).factorization p :=
    fun h => ordinary ((hp.pow_dvd_iff_le_factorization hF).mpr h)
  have hone : (2^(p-1)-1).factorization p=1 := by omega
  have hval : (L-1).factorization p=j+1 := by
    have h : (L-1).factorization p = (2^(p-1)-1).factorization p+j :=
      exact_layer_valuation hp hp2 hp17 j
    omega
  have hnot : ¬p^(j+2) ∣ L-1 := by
    intro h
    have := (hp.pow_dvd_iff_le_factorization (by omega : L-1 ≠ 0)).mp h
    omega
  obtain ⟨r,hr,hrL,hrnot⟩ := CubicShell.exists_prime_not_one_mod (by omega : L ≠ 0) hnot
  have hfull := (PrimitiveOrder54264.prime_layer_order hp hp2 hp17 j hr hrL).1
  have hlo : p^(j+1) ∣ r-1 := (dvd_mul_left (p^(j+1)) 16).trans hfull
  have hr0 : r-1 ≠ 0 := by have := hr.two_le; omega
  have hlow := (hp.pow_dvd_iff_le_factorization hr0).mp hlo
  have hhigh : ¬j+2 ≤ (r-1).factorization p :=
    fun h => hrnot ((hp.pow_dvd_iff_le_factorization hr0).mpr h)
  exact ⟨r,hr,hrL,hlo,hrnot,by omega⟩

/-- In a squarefree layer for a Wieferich index, shallow prime factors cannot
occur singly: either all factors are deeper, or two distinct ones have exact
minimal depth. -/
theorem wieferich_squarefree_layer_depth {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp17 : p ≠ 17) (j : ℕ) (wieferich : p^2 ∣ 2^(p-1)-1)
    (squarefree : Squarefree ((16^(p^(j+1))+1)/(16^(p^j)+1))) :
    (∀ r : ℕ, r.Prime → r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1) → p^(j+2) ∣ r-1) ∨
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧
      r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1) ∧
      s ∣ (16^(p^(j+1))+1)/(16^(p^j)+1) ∧ r ≠ s ∧
      (r-1).factorization p=j+1 ∧ (s-1).factorization p=j+1 := by
  let L : ℕ := (16^(p^(j+1))+1)/(16^(p^j)+1)
  have hL : 1 < L := layer_gt_one hp hp2 j
  have hF : 2^(p-1)-1 ≠ 0 := by
    have := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' (by norm_num : 1 < (2:ℕ))
    omega
  have hbase := (hp.pow_dvd_iff_le_factorization hF).mp wieferich
  have hval : (L-1).factorization p = (2^(p-1)-1).factorization p+j :=
    exact_layer_valuation hp hp2 hp17 j
  have hdeep : p^(j+2) ∣ L-1 :=
    (hp.pow_dvd_iff_le_factorization (by omega : L-1 ≠ 0)).mpr (by omega)
  rcases ResidueOneLayers.squarefree_no_single_exception (by omega : 0 < L)
    squarefree hdeep with hall | htwo
  · exact Or.inl fun r hr hd => hall r (Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩)
  · obtain ⟨r,hr,s,hs,hne,hrnot,hsnot⟩ := htwo
    have rdata := Nat.mem_primeFactors.mp hr
    have sdata := Nat.mem_primeFactors.mp hs
    have exact_depth (v : ℕ) (hv : v.Prime) (hd : v ∣ L)
        (hnot : ¬p^(j+2) ∣ v-1) : (v-1).factorization p=j+1 := by
      have hfull := (PrimitiveOrder54264.prime_layer_order hp hp2 hp17 j hv hd).1
      have hlo : p^(j+1) ∣ v-1 := (dvd_mul_left (p^(j+1)) 16).trans hfull
      have hv0 : v-1 ≠ 0 := by have := hv.two_le; omega
      have hlow := (hp.pow_dvd_iff_le_factorization hv0).mp hlo
      have hhigh : ¬j+2 ≤ (v-1).factorization p :=
        fun h => hnot ((hp.pow_dvd_iff_le_factorization hv0).mpr h)
      omega
    exact Or.inr ⟨r,s,rdata.1,sdata.1,rdata.2.1,sdata.2.1,hne,
      exact_depth r rdata.1 rdata.2.1 hrnot,exact_depth s sdata.1 sdata.2.1 hsnot⟩

end PrimeLayerDepthCases

/- Physical consequences for residue-one prime-power layers in #54264.H2.
The primitive order comes from the canonical @AlfredMelson helpers. The actual
source valuation and exclusivity use BinaryHighPrime, based on @adammcarter's
source-product argument and the #52004/#47405 valuation research. A terminal
residue-two bound excludes those prime divisors above the cutoff. -/
namespace ResidueOnePhysical
open scoped BigOperators

/-- Exact multiplication for the natural quotient defining a layer. -/
theorem layer_product {p : ℕ} (ho : Odd p) (j : ℕ) :
    ((16:ℕ)^(p^j)+1)*((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)) = ((16:ℕ)^(p^j))^p+1 := by
  apply Nat.mul_div_cancel'
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow ((16:ℕ)^(p^j)) 1

theorem layer_pos {p : ℕ} (ho : Odd p) (j : ℕ) :
    0 < (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1) := by
  apply Nat.pos_of_ne_zero
  intro hz
  have h := layer_product ho j
  rw [hz, mul_zero] at h
  exact (Nat.succ_ne_zero _) h.symm

/-- Coprimality removes the dyadic factor before the canonical odd lift. -/
theorem layer_dvd_source {a p j : ℕ} (ha : a%8=4) (hp : p.Prime)
    (h3 : p%3=1) (idx : p^(j+1) ∣ a) :
    (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1) ∣ 2^a+1 := by
  have hp2 : p ≠ 2 := by omega
  have ho : Odd p := hp.odd_of_ne_two hp2
  have h4 : 4 ∣ a := by omega
  have hcop : Nat.Coprime (p^(j+1)) 4 := by
    have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    exact h2.pow_left (j+1) |>.pow_right 2
  have hi : p^(j+1) ∣ a/4 := (Nat.dvd_div_iff_mul_dvd h4).mpr
    (by simpa only [Nat.mul_comm] using hcop.mul_dvd_of_dvd_of_dvd idx h4)
  have hnext : (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1) ∣ 2^(4*p^(j+1))+1 := by
    have hd : (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1) ∣ ((16:ℕ)^(p^j))^p+1 :=
      (dvd_mul_left _ ((16:ℕ)^(p^j)+1)).trans (layer_product ho j).dvd
    simpa only [pow_mul, show (2:ℕ)^4=16 by decide, pow_succ] using hd
  exact hnext.trans (BinaryPairCutoff.odd_lift ha hi)

/-- Above the cutoff every layer prime is simple, primitive, and has no other
component source; its order gains the terminal residue-one factor of three. -/
theorem high_prime_data {n a B p j r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (haeq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ t, t∈S ↔ t.Prime ∧ t≠2 ∧ t^2 ∣ n)
    (cap : ∀ t∈S, t ∣ 2^a+1 → t≤B)
    (term : ∀ t, t.Prime → t%3=2 → t ∣ 2^a+1 → t≤B)
    (hp : p.Prime) (h3 : p%3=1) (idx : p^(j+1) ∣ a)
    (high : B ≤ 16*p^(j+1)) (hr : r.Prime)
    (dl : r ∣ (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)) :
    B<r ∧ 48*p^(j+1) ∣ r-1 ∧ ¬r ∣ (16:ℕ)^(p^j)+1 ∧ r%12=1 ∧
      n.factorization r=1 ∧ (2^a+1).factorization r=1 ∧
      ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).factorization r=1 ∧
      ¬r ∣ a ∧ ¬r^2 ∣ 2^(r-1)-1 ∧
      (∀ z∈n.primeFactors.erase 2, ¬r ∣ 1+z^n.factorization z) ∧
      ¬r ∣ ∏ z∈n.primeFactors.erase 2, (1+z^n.factorization z) := by
  have dl' : r ∣ ((16:ℕ)^(p^(j+1))+1)/((16:ℕ)^(p^j)+1) := by
    simpa only [pow_succ, pow_mul] using dl
  obtain ⟨ord,old⟩ := PrimitiveOrder54264.residue_one_prime_layer_order hp h3 j hr dl'
  have lo := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) ord
  have big : B<r := lt_of_le_of_lt (high.trans lo) (Nat.sub_lt hr.pos (by decide))
  have ls := layer_dvd_source ha hp h3 idx
  have src : r ∣ 2^a+1 := dl.trans ls
  obtain ⟨nv,sv,ni,nw,other,prod⟩ := BinaryHighPrime.high_seed_prime_of_mod_eight
    hn haeq ha hs cap hr src big
  have d16 : 16 ∣ r-1 := (dvd_mul_right 16 _).trans ord
  have r3 : r%3=1 := by
    have nz : r%3 ≠ 0 := by
      intro hz
      have eq : 3=r := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
        (Nat.dvd_of_mod_eq_zero hz)
      omega
    have nt : r%3 ≠ 2 := fun h => (not_le_of_gt big) (term r hr h src)
    omega
  have c3 : Nat.Coprime 3 (16*p^(j+1)) := by
    have hcp : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
    exact (by decide : Nat.Coprime 3 16).mul_right (hcp.pow_right _)
  have ord48 : 48*p^(j+1) ∣ r-1 := by
    convert c3.mul_dvd_of_dvd_of_dvd (by omega : 3 ∣ r-1) ord using 1
    ring
  have r12 : r%12=1 := by
    have : (r-1)%16=0 := Nat.mod_eq_zero_of_dvd d16
    omega
  have lpos := layer_pos (hp.odd_of_ne_two (by omega : p≠2)) j
  have lv : ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).factorization r=1 := by
    have lower := (hr.dvd_iff_one_le_factorization lpos.ne').mp dl
    have upper := (Nat.factorization_le_iff_dvd lpos.ne' (Nat.succ_ne_zero _)).mpr ls r
    change ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).factorization r ≤ (2^a+1).factorization r at upper
    exact le_antisymm (upper.trans sv.le) lower
  exact ⟨big,ord48,old,r12,nv,sv,lv,ni,nw,other,prod⟩

/-- All prime multiplicities in a high layer are at most one. -/
theorem high_squarefree {n a B p j : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (haeq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ t, t∈S ↔ t.Prime ∧ t≠2 ∧ t^2 ∣ n)
    (cap : ∀ t∈S, t ∣ 2^a+1 → t≤B)
    (term : ∀ t, t.Prime → t%3=2 → t ∣ 2^a+1 → t≤B)
    (hp : p.Prime) (h3 : p%3=1) (idx : p^(j+1) ∣ a)
    (high : B ≤ 16*p^(j+1)) :
    Squarefree ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)) := by
  have lpos := layer_pos (hp.odd_of_ne_two (by omega : p≠2)) j
  apply (Nat.squarefree_iff_factorization_le_one lpos.ne').mpr
  intro r
  by_cases hm : r ∈ ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).primeFactors
  · obtain ⟨_,_,_,_,_,_,lv,_⟩ := high_prime_data hn haeq ha hs cap term hp h3 idx high
      (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm)
    exact lv.le
  · have hz : ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)).factorization r=0 :=
      Finsupp.notMem_support_iff.mp hm
    omega

end ResidueOnePhysical

/- For any finite set of simple primes congruent to one modulo four in
the binary seed, their odd successor factors occur jointly with the whole
binary seed in the odd part of the unitary perfect number. -/
namespace ResidueOneLayers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)

def successorProduct (T : Finset ℕ) : ℕ := ∏ r ∈ T, ((r+1)/2)

theorem successor_data {r d : ℕ} (hr : 1 < r) (con : 48*d ∣ r-1) :
    24*d ∣ (r+1)/2-1 ∧ Odd ((r+1)/2) ∧ (r+1)/2 < r := by
  obtain ⟨k,hk⟩ := con
  rw [Nat.mul_assoc] at hk
  have h : r = 1 + 48*(d*k) := by omega
  refine ⟨⟨k, ?_⟩, ⟨12*(d*k), ?_⟩, by omega⟩
  · rw [Nat.mul_assoc]
    omega
  · omega

theorem successor_product_mod {T : Finset ℕ} {d : ℕ}
    (h : ∀ r∈T, 1<r ∧ 48*d ∣ r-1) :
    (successorProduct T : ZMod (24*d)) = 1 := by
  unfold successorProduct
  push_cast
  apply prod_eq_one
  intro r hr
  obtain ⟨gt,con⟩ := h r hr
  have data := successor_data gt con
  exact (cast_one_iff (by omega : 1 ≤ (r+1)/2)).mpr data.1

theorem joint_odd_successors {n a : ℕ} {T : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : 0<a)
    (sub : T ⊆ n.primeFactors.erase 2)
    (simple : ∀ r∈T, n.factorization r = 1)
    (odd : ∀ r∈T, Odd ((r+1)/2)) :
    (2^a+1)*successorProduct T ∣ n / 2^a := by
  have two : n.factorization 2 = a := (fact2_eq n).trans eq.symm
  have dp : 2^a ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr two.ge
  have mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,(dvd_pow_self 2 ha.ne').trans dp,hn.2.ne'⟩
  let f := fun r : ℕ => 1+r^n.factorization r
  have half : successorProduct T ∣ ∏ r∈T, f r := by
    unfold successorProduct
    apply prod_dvd_prod_of_dvd
    intro r hr
    simp only [f,simple r hr,pow_one]
    rw [add_comm]
    apply Nat.div_dvd_of_dvd
    have pr := Nat.prime_of_mem_primeFactors (mem_erase.mp (sub hr)).2
    have ro := pr.odd_of_ne_two (mem_erase.mp (sub hr)).1
    exact Nat.dvd_iff_mod_eq_zero.mpr (by have := Nat.odd_iff.mp ro; omega)
  have whole : (2^a+1)*successorProduct T ∣ 2*n := by
    rw [← prod_eq_two_mul hn, ← mul_prod_erase _ _ mem]
    have e : f 2 = 2^a+1 := by simp [f,two,add_comm]
    change (2^a+1)*successorProduct T ∣ f 2 * ∏ r∈n.primeFactors.erase 2, f r
    rw [e]
    exact mul_dvd_mul_left _ (half.trans (prod_dvd_prod_of_subset _ _ f sub))
  have so : (2^a+1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by
    have := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 ha.ne')
    omega))
  have co := so.mul_left (Nat.coprime_prod_left_iff.mpr (fun r hr => (odd r hr).coprime_two_right))
  have parts := (co.pow_right a).mul_dvd_of_dvd_of_dvd (co.dvd_of_dvd_mul_left whole) dp
  apply (Nat.dvd_div_iff_mul_dvd dp).mpr
  rwa [mul_comm] at parts

end ResidueOneLayers

/- Common prime factors of a successor product and the binary seed are bounded. -/
namespace ResidueOneLayers
open Finset

/-- Every prime shared by the seed and the successor product is a repeated
seed divisor of the actual number, hence lies below the supplied cutoff. -/
theorem shared_successor_prime_bound {n a B t D : ℕ} {S : Finset ℕ}
    (ha : 0<a) (dt : 2^a ∣ n) (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (cap : ∀ p∈S, p∣2^a+1 → p≤B)
    (physical : (2^a+1)*D ∣ n/2^a) (pr : t.Prime) (hz : t∣2^a+1) (hd : t∣D) :
    t∈S ∧ t≤B := by
  have neq : t≠2 := by
    intro h
    subst t
    have := Nat.dvd_sub hz (dvd_pow_self 2 ha.ne')
    norm_num at this
  have square : t^2 ∣ n := by
    exact (by simpa only [sq] using mul_dvd_mul hz hd : t^2 ∣ (2^a+1)*D).trans
      (physical.trans (Nat.div_dvd_of_dvd dt))
  have mem := (hs t).mpr ⟨pr,neq,square⟩
  exact ⟨mem,cap t mem hz⟩

/-- A divisor supported entirely on large seed primes is coprime to the
successor product. -/
theorem coprime_successor_of_large {n a B L D : ℕ} {S : Finset ℕ}
    (ha : 0<a) (dt : 2^a ∣ n) (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (cap : ∀ p∈S, p∣2^a+1 → p≤B)
    (physical : (2^a+1)*D ∣ n/2^a) (seed : L ∣ 2^a+1)
    (large : ∀ r, r.Prime → r∣L → B<r) : L.Coprime D := by
  apply Nat.coprime_of_dvd
  intro r pr hL hD
  exact (not_le_of_gt (large r pr hL))
    (shared_successor_prime_bound ha dt hs cap physical pr (hL.trans seed) hD).2

end ResidueOneLayers

/- The entire high layer and its odd successors occupy coprime factors of
the odd part of n.  The successor product has a specified congruence and size. -/
namespace ResidueOneLayers
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq)

theorem successor_mass {L : ℕ} (sq : Squarefree L) (hL : 1<L)
    (ho : ∀ r∈L.primeFactors, Odd r) :
    L < 2^L.primeFactors.card * successorProduct L.primeFactors := by
  have ne : L.primeFactors.Nonempty := by
    obtain ⟨r,pr,d⟩ := Nat.exists_prime_and_dvd hL.ne'
    exact ⟨r,Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩⟩
  calc
    L = ∏ r ∈ L.primeFactors,r := (Nat.prod_primeFactors_of_squarefree sq).symm
    _ < ∏ r ∈ L.primeFactors,(2*((r+1)/2)) := by
      apply prod_lt_prod_of_nonempty (fun r hr => (Nat.prime_of_mem_primeFactors hr).pos) _ ne
      intro r hr
      have := Nat.odd_iff.mp (ho r hr)
      omega
    _ = 2^L.primeFactors.card * successorProduct L.primeFactors := by
      rw [prod_mul_distrib]
      simp [successorProduct]

/-- Simultaneous divisibility, congruence, support separation and size of the
odd successor product in an actual high layer. -/
theorem physical_layer_successors {n a B p j : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ t, t∈S ↔ t.Prime ∧ t≠2 ∧ t^2 ∣ n)
    (cap : ∀ t∈S, t ∣ 2^a+1 → t≤B)
    (term : ∀ t, t.Prime → t%3=2 → t ∣ 2^a+1 → t≤B)
    (hp : p.Prime) (h3 : p%3=1) (idx : p^(j+1)∣a) (high : B≤16*p^(j+1)) :
    let L := (((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1)
    let D := successorProduct L.primeFactors
    (2^a+1)*D ∣ n/2^a ∧ Nat.Coprime L D ∧ (D : ZMod (24*p^(j+1)))=1 ∧
      L < 2^L.primeFactors.card*D ∧
      (∀ r, r.Prime → r∣2^a+1 → r∣D → r∈S ∧ r≤B) := by
  let X : ℕ := 16^(p^j)
  let L := (X^p+1)/(X+1)
  let D := successorProduct L.primeFactors
  change (2^a+1)*D ∣ n/2^a ∧ Nat.Coprime L D ∧ _ ∧ _ ∧ _
  have sq := ResidueOnePhysical.high_squarefree hn eq ha hs cap term hp h3 idx high
  have seed := ResidueOnePhysical.layer_dvd_source ha hp h3 idx
  have data (r : ℕ) (pr : r.Prime) (d : r∣L) :=
    ResidueOnePhysical.high_prime_data hn eq ha hs cap term hp h3 idx high pr d
  have localData (r : ℕ) (hr : r∈L.primeFactors) :
      B<r ∧ 48*p^(j+1) ∣ r-1 ∧ n.factorization r=1 ∧ r≠2 := by
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
    obtain ⟨big,order,_,modt,val,_,_,_,_,_,_⟩ := data r pr d
    exact ⟨big,order,val,by omega⟩
  have sub : L.primeFactors ⊆ n.primeFactors.erase 2 := by
    intro r hr
    obtain ⟨_,_,val,ne⟩ := localData r hr
    have pr := Nat.prime_of_mem_primeFactors hr
    exact mem_erase.mpr ⟨ne,Nat.mem_primeFactors.mpr ⟨pr,
      (pr.dvd_iff_one_le_factorization hn.2.ne').mpr val.ge,hn.2.ne'⟩⟩
  have ds (r : ℕ) (hr : r∈L.primeFactors) :=
    successor_data (Nat.prime_of_mem_primeFactors hr).one_lt (localData r hr).2.1
  have joint : (2^a+1)*D ∣ n/2^a := joint_odd_successors hn eq (by omega) sub
    (fun r hr => (localData r hr).2.2.1) (fun r hr => (ds r hr).2.1)
  have dt : 2^a ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr
    ((fact2_eq n).trans eq.symm).ge
  have hodd := hp.odd_of_ne_two (by omega : p≠2)
  have prod : (X+1)*L = X^p+1 := ResidueOnePhysical.layer_product hodd j
  have hx : 1<X := Nat.one_lt_pow (pow_ne_zero j hp.ne_zero) (by decide)
  have growth : X<X^p := by simpa using (Nat.pow_lt_pow_right hx hp.one_lt)
  have greater : 1<L := by
    by_contra! le
    have le' := Nat.mul_le_mul_left (X+1) le
    omega
  exact ⟨joint,coprime_successor_of_large (by omega) dt hs cap joint seed
    (fun r pr d => (data r pr d).1),
    successor_product_mod (fun r hr => ⟨(Nat.prime_of_mem_primeFactors hr).one_lt,(localData r hr).2.1⟩),
    successor_mass sq greater (fun r hr => (Nat.prime_of_mem_primeFactors hr).odd_of_ne_two (localData r hr).2.2.2),
    fun _ pr hz hd => shared_successor_prime_bound (by omega) dt hs cap joint pr hz hd⟩

end ResidueOneLayers

/- Quantitative growth of the odd part coming from the odd successors.
As the minimum layer prime increases, the power comparison approaches
the exponent of the entire layer. -/
namespace ResidueOneLayers
open Finset

/-- The odd half-successor retains at least the indicated power of its prime. -/
theorem half_successor_power {r k : ℕ} (pos : 0<k) (odd : Odd r) (low : 2^k ≤ r) :
    r^(k-1) < ((r+1)/2)^k := by
  have hdouble : 2*((r+1)/2)=r+1 := by have := Nat.odd_iff.mp odd; omega
  have e : r^(k-1)*r = r^k := by rw [← pow_succ, Nat.sub_add_cancel pos]
  have power : (2^k)*r^(k-1) < (2^k)*((r+1)/2)^k := calc
    (2^k)*r^(k-1) ≤ r*r^(k-1) := Nat.mul_le_mul_right (r^(k-1)) low
    _ = r^(k-1)*r := Nat.mul_comm _ _
    _ = r^k := e
    _ < (r+1)^k := Nat.pow_lt_pow_left (by omega) pos.ne'
    _ = (2^k)*((r+1)/2)^k := by rw [←mul_pow,hdouble]
  exact Nat.lt_of_mul_lt_mul_left power

/-- A simultaneous estimate for the product, with no logarithms or rounding. -/
theorem layer_power_comparison {L k : ℕ} (gt : 1<L) (sq : Squarefree L) (pos : 0<k)
    (low : ∀ r∈L.primeFactors, Odd r ∧ 2^k≤r) :
    L^(k-1) < (successorProduct L.primeFactors)^k := by
  have ne : L.primeFactors.Nonempty := by
    obtain ⟨r,pr,d⟩ := Nat.exists_prime_and_dvd gt.ne'
    exact ⟨r,Nat.mem_primeFactors.mpr ⟨pr,d,by omega⟩⟩
  calc
    L^(k-1) = ∏ r∈L.primeFactors,r^(k-1) := by
      rw [Finset.prod_pow,Nat.prod_primeFactors_of_squarefree sq]
    _ < ∏ r∈L.primeFactors,((r+1)/2)^k := by
      apply prod_lt_prod_of_nonempty _ _ ne
      · intro r hr
        exact pow_pos (Nat.prime_of_mem_primeFactors hr).pos _
      · intro r hr
        exact half_successor_power pos (low r hr).1 (low r hr).2
    _ = (successorProduct L.primeFactors)^k := by rw [Finset.prod_pow, successorProduct]

/-- If the seed and all the odd successors divide the odd part jointly,
their power comparison gives a strict lower bound on that odd part. -/
theorem odd_part_power_bound {n a L k : ℕ} (oddpos : 0<n/2^a)
    (gt : 1<L) (sq : Squarefree L) (pos : 0<k)
    (low : ∀ r∈L.primeFactors, Odd r ∧ 2^k≤r)
    (joint : (2^a+1)*successorProduct L.primeFactors ∣ n/2^a) :
    (2^a+1)^k * L^(k-1) < (n/2^a)^k := calc
  _ < (2^a+1)^k * (successorProduct L.primeFactors)^k :=
    Nat.mul_lt_mul_of_pos_left (layer_power_comparison gt sq pos low) (by positivity)
  _ = ((2^a+1)*successorProduct L.primeFactors)^k := (mul_pow _ _ _).symm
  _ ≤ (n/2^a)^k := Nat.pow_le_pow_left (Nat.le_of_dvd oddpos joint) _

/-- At a high prime-power index d the bound holds simultaneously at every
positive power k with 2^k ≤ 48d. -/
theorem physical_power_bound {n a B p j k : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ t, t∈S ↔ t.Prime ∧ t≠2 ∧ t^2∣n)
    (cap : ∀ t∈S, t∣2^a+1 → t≤B)
    (term : ∀ t, t.Prime → t%3=2 → t∣2^a+1 → t≤B)
    (hp : p.Prime) (h3 : p%3=1) (idx : p^(j+1)∣a) (high : B≤16*p^(j+1))
    (pos : 0<k) (low : 2^k ≤ 48*p^(j+1)) :
    (2^a+1)^k * ((((16:ℕ)^(p^j))^p+1)/((16:ℕ)^(p^j)+1))^(k-1) < (n/2^a)^k := by
  have dt : 2^a ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr
    ((OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq n).trans eq.symm).ge
  have gt := PrimeLayerDepthCases.layer_gt_one hp (by omega : p≠2) j
  simp only [pow_succ, pow_mul] at gt
  apply odd_part_power_bound (Nat.div_pos (Nat.le_of_dvd hn.2 dt) (by positivity)) gt
    (ResidueOnePhysical.high_squarefree hn eq ha hs cap term hp h3 idx high) pos _
    (physical_layer_successors hn eq ha hs cap term hp h3 idx high).1
  intro r hr
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hr
  obtain ⟨_,order,_,res,_⟩ := ResidueOnePhysical.high_prime_data hn eq ha hs cap term hp h3 idx high pr d
  have he := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) order
  exact ⟨pr.odd_of_ne_two (by omega),by omega⟩

end ResidueOneLayers

/-
Explicit prime-index tests for the binary source in #54264.H2.
The physical large-seed interface and odd lifting are due to @AlfredMelson (#54264 and ancestors).
Numerical factors 148961 and 994769 already appear in the sole-3 sieves of
@adammcarter and @Dugongue respectively; no novelty is claimed for those factors.
This file checks the listed new-layer facts and specializes them to a terminal cutoff.
-/

namespace BinaryPrimeIndexTests

private theorem prime3770202641 : Nat.Prime 3770202641 := by
  refine lucas_primality 3770202641 (11 : ZMod 3770202641) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3770202641-1 = 2^4*5^1*31^1*139^1*10937^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h0|h1|h2|h3|h4
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
      (hr.dvd_of_dvd_pow h0)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp
      (hr.dvd_of_dvd_pow h1)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp
      (hr.dvd_of_dvd_pow h2)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 139)).mp
      (hr.dvd_of_dvd_pow h3)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 10937)).mp
      (hr.dvd_of_dvd_pow h4)
    subst r
    reduce_mod_char
    decide

private theorem prime455986337 : Nat.Prime 455986337 := by
  refine lucas_primality 455986337 (3 : ZMod 455986337) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 455986337-1 = 2^5*13^2*84317^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h0|h1|h2
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
      (hr.dvd_of_dvd_pow h0)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp
      (hr.dvd_of_dvd_pow h1)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 84317)).mp
      (hr.dvd_of_dvd_pow h2)
    subst r
    reduce_mod_char
    decide

private theorem prime25507121 : Nat.Prime 25507121 := by
  refine lucas_primality 25507121 (3 : ZMod 25507121) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 25507121-1 = 2^4*5^1*19^1*97^1*173^1 by decide] at hd
  simp only [hr.dvd_mul, or_assoc] at hd
  rcases hd with h0|h1|h2|h3|h4
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp
      (hr.dvd_of_dvd_pow h0)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp
      (hr.dvd_of_dvd_pow h1)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp
      (hr.dvd_of_dvd_pow h2)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 97)).mp
      (hr.dvd_of_dvd_pow h3)
    subst r
    reduce_mod_char
    decide
  · have h := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 173)).mp
      (hr.dvd_of_dvd_pow h4)
    subst r
    reduce_mod_char
    decide

theorem certificate_19_1 :
    Nat.Prime 148961 ∧ 148961 % 3 = 2 ∧
      148961 ∣ (16^19+1)/(16^1+1) ∧
      148961 ∣ 2^(4*19)+1 ∧ ¬ 148961 ∣ 16^1+1 := by
  refine ⟨by norm_num, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem certificate_31_1 :
    Nat.Prime 3770202641 ∧ 3770202641 % 3 = 2 ∧
      3770202641 ∣ (16^31+1)/(16^1+1) ∧
      3770202641 ∣ 2^(4*31)+1 ∧ ¬ 3770202641 ∣ 16^1+1 := by
  refine ⟨prime3770202641, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem certificate_7_2 :
    Nat.Prime 1007441 ∧ 1007441 % 3 = 2 ∧
      1007441 ∣ (16^49+1)/(16^7+1) ∧
      1007441 ∣ 2^(4*49)+1 ∧ ¬ 1007441 ∣ 16^7+1 := by
  refine ⟨by norm_num, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem certificate_79_1 :
    Nat.Prime 994769 ∧ 994769 % 3 = 2 ∧
      994769 ∣ (16^79+1)/(16^1+1) ∧
      994769 ∣ 2^(4*79)+1 ∧ ¬ 994769 ∣ 16^1+1 := by
  refine ⟨by norm_num, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem certificate_97_1 :
    Nat.Prime 25507121 ∧ 25507121 % 3 = 2 ∧
      25507121 ∣ (16^97+1)/(16^1+1) ∧
      25507121 ∣ 2^(4*97)+1 ∧ ¬ 25507121 ∣ 16^1+1 := by
  refine ⟨prime25507121, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem certificate_13_2 :
    Nat.Prime 455986337 ∧ 455986337 % 3 = 2 ∧
      455986337 ∣ (16^169+1)/(16^13+1) ∧
      455986337 ∣ 2^(4*169)+1 ∧ ¬ 455986337 ∣ 16^13+1 := by
  refine ⟨prime455986337, by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Any certified odd index lifts into the binary source under the exact
2-adic branch condition; only the terminal residue-two cutoff is used. -/
theorem index_bound {a B d r : ℕ} (ha : a % 8 = 4) (hodd : Odd d)
    (hindex : d ∣ a)
    (cut : ∀ r : ℕ, r.Prime → r % 3 = 2 → r ∣ 2^a+1 → r ≤ B)
    (hr : r.Prime) (hr3 : r % 3 = 2) (hd : r ∣ 2^(4*d)+1) : r ≤ B := by
  have h4 : 4 ∣ a := by omega
  have hc : Nat.Coprime 4 d := by
    simpa using hodd.coprime_two_left.pow_left 2
  have hm : 4 * d ∣ a := hc.mul_dvd_of_dvd_of_dvd h4 hindex
  have hda : d ∣ a/4 := Nat.dvd_div_of_mul_dvd hm
  exact cut r hr hr3 (hd.trans (BinaryPairCutoff.odd_lift ha hda))

/-- The finite cutoff tests require no unitary-perfect assumptions beyond a
terminal cutoff, so the numerical certificate has a reusable arithmetic API. -/
theorem selected_index_bounds {a B : ℕ} (ha : a % 8 = 4)
    (cut : ∀ r : ℕ, r.Prime → r % 3 = 2 → r ∣ 2^a+1 → r ≤ B) :
    (19 ∣ a → 148961 ≤ B) ∧
    (31 ∣ a → 3770202641 ≤ B) ∧
    (49 ∣ a → 1007441 ≤ B) ∧
    (79 ∣ a → 994769 ≤ B) ∧
    (97 ∣ a → 25507121 ≤ B) ∧
    (169 ∣ a → 455986337 ≤ B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact index_bound ha (by decide) h cut certificate_19_1.1
      certificate_19_1.2.1 certificate_19_1.2.2.2.1
  · intro h
    exact index_bound ha (by decide) h cut certificate_31_1.1
      certificate_31_1.2.1 certificate_31_1.2.2.2.1
  · intro h
    exact index_bound ha (by decide) h cut certificate_7_2.1
      certificate_7_2.2.1 certificate_7_2.2.2.2.1
  · intro h
    exact index_bound ha (by decide) h cut certificate_79_1.1
      certificate_79_1.2.1 certificate_79_1.2.2.2.1
  · intro h
    exact index_bound ha (by decide) h cut certificate_97_1.1
      certificate_97_1.2.1 certificate_97_1.2.2.2.1
  · intro h
    exact index_bound ha (by decide) h cut certificate_13_2.1
      certificate_13_2.2.1 certificate_13_2.2.2.2.1

/-- Physical specialization using the inherited large-seed-prime theorem.
The unique odd-valuation residue-two prime has exponent at least five. -/
theorem physical_index_bounds {n a q B : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : a = padicValNat 2 n)
    (ha8 : a % 8 = 4)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hq : 5 ≤ n.factorization q)
    (uniq : ∀ z ∈ n.primeFactors, z % 3 = 2 → n.factorization z % 2 = 1 → z = q)
    (cap : ∀ z ∈ S, z ∣ 2^a+1 → z ≤ B) :
    (19 ∣ a → 148961 ≤ B) ∧
    (31 ∣ a → 3770202641 ≤ B) ∧
    (49 ∣ a → 1007441 ≤ B) ∧
    (79 ∣ a → 994769 ≤ B) ∧
    (97 ∣ a → 25507121 ≤ B) ∧
    (169 ∣ a → 455986337 ≤ B) := by
  apply selected_index_bounds ha8
  intro r hr hr3 hd
  by_contra! hbig
  have mem : r ∈ (2^padicValNat 2 n+1).primeFactors := by
    apply Nat.mem_primeFactors.mpr
    exact ⟨hr, ha ▸ hd, by positivity⟩
  have cap' : ∀ z ∈ S, z ∣ 2^padicValNat 2 n+1 → z ≤ B := by
    simpa only [ha] using cap
  have hh := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.large_seed_prime
    hn hS (by omega) hq uniq cap' mem hbig
  have hres := hh.2.1
  omega

end BinaryPrimeIndexTests

/- At three explicit exponents the only prime congruent to two modulo three
dividing the whole binary seed is seventeen. These are arithmetic examples. -/
namespace TerminalSeedExamples

private theorem prime15790321 : Nat.Prime 15790321 := by
  refine lucas_primality 15790321 (19 : ZMod 15790321) (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 15790321-1=2^4*3^2*5^1*7^1*13^1*241^1 by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with h0|h1|h2|h3|h4|h5
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h0)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h1)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h2)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow h3)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow h4)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow h5)
    subst q
    reduce_mod_char
    decide

private theorem prime858001 : Nat.Prime 858001 := by
  refine lucas_primality 858001 (17 : ZMod 858001) (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 858001-1=2^4*3^1*5^3*11^1*13^1 by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with h0|h1|h2|h3|h4
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h0)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h1)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h2)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow h3)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow h4)
    subst q
    reduce_mod_char
    decide

private theorem prime308761441 : Nat.Prime 308761441 := by
  refine lucas_primality 308761441 (17 : ZMod 308761441) (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 308761441-1=2^5*3^1*5^1*13^1*49481^1 by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with h0|h1|h2|h3|h4
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h0)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h1)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h2)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow h3)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 49481)).mp (hq.dvd_of_dvd_pow h4)
    subst q
    reduce_mod_char
    decide

private theorem prime487824887233 : Nat.Prime 487824887233 := by
  refine lucas_primality 487824887233 (5 : ZMod 487824887233) (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 487824887233-1=2^6*3^5*1091^1*28751^1 by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with h0|h1|h2|h3
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h0)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h1)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1091)).mp (hq.dvd_of_dvd_pow h2)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 28751)).mp (hq.dvd_of_dvd_pow h3)
    subst q
    reduce_mod_char
    decide

private theorem prime20988936657440586486151264256610222593863921 : Nat.Prime 20988936657440586486151264256610222593863921 := by
  refine lucas_primality 20988936657440586486151264256610222593863921 (17 : ZMod 20988936657440586486151264256610222593863921) (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 20988936657440586486151264256610222593863921-1=2^4*3^3*5^1*7^1*13^1*19^1*37^1*73^1*97^1*109^1*241^1*257^1*433^1*577^1*673^1*38737^1*487824887233^1 by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h0)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h1)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow h2)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow h3)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp (hq.dvd_of_dvd_pow h4)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow h5)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)).mp (hq.dvd_of_dvd_pow h6)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)).mp (hq.dvd_of_dvd_pow h7)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 97)).mp (hq.dvd_of_dvd_pow h8)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 109)).mp (hq.dvd_of_dvd_pow h9)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow h10)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 257)).mp (hq.dvd_of_dvd_pow h11)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 433)).mp (hq.dvd_of_dvd_pow h12)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 577)).mp (hq.dvd_of_dvd_pow h13)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 673)).mp (hq.dvd_of_dvd_pow h14)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 38737)).mp (hq.dvd_of_dvd_pow h15)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq prime487824887233).mp (hq.dvd_of_dvd_pow h16)
    subst q
    reduce_mod_char
    decide

theorem seed_7 {r : ℕ} (hr : r.Prime) (h3 : r%3=2) (d : r∣2^(4*7)+1) : r=17 := by
  rw [show 2^(4*7)+1=17*15790321 by decide] at d
  simp only [hr.dvd_mul] at d
  rcases d with h0|h1
  · exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h0
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime15790321).mp h1
    subst r
    norm_num at h3

theorem seed_13 {r : ℕ} (hr : r.Prime) (h3 : r%3=2) (d : r∣2^(4*13)+1) : r=17 := by
  rw [show 2^(4*13)+1=17*858001*308761441 by decide] at d
  simp only [hr.dvd_mul,or_assoc] at d
  rcases d with h0|h1|h2
  · exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h0
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime858001).mp h1
    subst r
    norm_num at h3
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime308761441).mp h2
    subst r
    norm_num at h3

theorem seed_37 {r : ℕ} (hr : r.Prime) (h3 : r%3=2) (d : r∣2^(4*37)+1) : r=17 := by
  rw [show 2^(4*37)+1=17*20988936657440586486151264256610222593863921 by decide] at d
  simp only [hr.dvd_mul] at d
  rcases d with h0|h1
  · exact (Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h0
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime20988936657440586486151264256610222593863921).mp h1
    subst r
    norm_num at h3

end TerminalSeedExamples

/- An upper bound on the least depth at every layer and its specialization
to the exact base-two Wieferich prime 1093. -/
namespace ResidueOneLayers

/-- The p-adic valuation of some prime successor cannot exceed the valuation
of the layer minus one, including the full excess at a Wieferich index. -/
theorem exists_depth_between {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (j : ℕ) :
    let L := (16^(p^(j+1))+1)/(16^(p^j)+1)
    ∃ r : ℕ, r.Prime ∧ r∣L ∧ j+1 ≤ (r-1).factorization p ∧
      (r-1).factorization p ≤ j+(2^(p-1)-1).factorization p := by
  let L := (16^(p^(j+1))+1)/(16^(p^j)+1)
  let W := (2^(p-1)-1).factorization p
  have gt : 1<L := PrimeLayerDepthCases.layer_gt_one hp (by omega : p≠2) j
  have val : (L-1).factorization p = W+j :=
    PrimeLayerValuation.tower_layer_sub_one_factorization hp h3 j
  have bad : ¬p^(W+j+1) ∣ L-1 := by
    intro h
    have := (hp.pow_dvd_iff_le_factorization (by omega : L-1≠0)).mp h
    omega
  obtain ⟨r,pr,d,shallow⟩ := CubicShell.exists_prime_not_one_mod (by omega : L≠0) bad
  have order := (PrimitiveOrder54264.residue_one_prime_layer_order hp h3 j pr d).1
  have nz : r-1≠0 := by have := pr.one_lt; omega
  have lo := (hp.pow_dvd_iff_le_factorization nz).mp
    ((dvd_mul_left (p^(j+1)) 16).trans order)
  have hi : ¬W+j+1 ≤ (r-1).factorization p :=
    fun h => shallow ((hp.pow_dvd_iff_le_factorization nz).mpr h)
  exact ⟨r,pr,d,lo,by change (r-1).factorization p ≤ j+W; omega⟩

theorem exact_1093 : (2^(1093-1)-1).factorization 1093 = 2 := by
  have pr : Nat.Prime 1093 := by norm_num
  have nz : 2^(1093-1)-1 ≠ 0 := by decide +kernel
  have lo : 1093^2 ∣ 2^(1093-1)-1 := by decide +kernel
  have no : ¬1093^3 ∣ 2^(1093-1)-1 := by decide +kernel
  have le := (pr.pow_dvd_iff_le_factorization nz).mp lo
  have hi : ¬3 ≤ (2^(1093-1)-1).factorization 1093 :=
    fun h => no ((pr.pow_dvd_iff_le_factorization nz).mpr h)
  omega

theorem depth_1093 (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r∣(16^(1093^(j+1))+1)/(16^(1093^j)+1) ∧
      ((r-1).factorization 1093=j+1 ∨ (r-1).factorization 1093=j+2) := by
  obtain ⟨r,pr,d,lo,hi⟩ := exists_depth_between (by norm_num : Nat.Prime 1093) (by decide) j
  rw [exact_1093] at hi
  exact ⟨r,pr,d,by omega⟩

private theorem prime171102593 : Nat.Prime 171102593 := by
  refine lucas_primality 171102593 (3 : ZMod 171102593) (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 171102593-1=2^7*1093^1*1223^1 by decide] at hd
  simp only [hq.dvd_mul, or_assoc] at hd
  rcases hd with h0|h1|h2
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h0)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1093)).mp (hq.dvd_of_dvd_pow h1)
    subst q
    reduce_mod_char
    decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1223)).mp (hq.dvd_of_dvd_pow h2)
    subst q
    reduce_mod_char
    decide

theorem cutoff_1093 {a B : ℕ} (ha : a%8=4) (idx : 1093∣a)
    (term : ∀ r : ℕ, r.Prime → r%3=2 → r∣2^a+1 → r≤B) : 171102593≤B := by
  exact BinaryPrimeIndexTests.index_bound ha (by decide : Odd 1093) idx term
    prime171102593 (by decide) (by decide +kernel)

end ResidueOneLayers

/- Auxiliary-prime valuations of a prime-power layer, independent of its
height whenever the auxiliary prime divides neither the base exponent nor p. -/
namespace ResidueOneLayers

/-- At any odd prime dividing b−1 the numerator and denominator units cancel.
LTE gives a valuation in terms of the base and the two exponents. -/
theorem fixed_base_depth {b t h ell : ℕ} (base : 1<b) (ht : 0<t) (hh : 1<h)
    (oddh : Odd h) (pr : ell.Prime) (oddell : ell≠2) (div : ell∣b-1) :
    ((((b^t)^h+1)/(b^t+1)-1).factorization ell) =
      (b-1).factorization ell + t.factorization ell + (h-1).factorization ell := by
  let X := b^t
  have : Fact ell.Prime := ⟨pr⟩
  have one := (cast_one_iff base.le).mpr div
  have xone : (X : ZMod ell) = 1 := by simp [X,one]
  have neq : ¬ell∣2 := fun d => oddell ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp d)
  have den : ¬ell∣X+1 := by
    intro d
    have zero := (ZMod.natCast_eq_zero_iff _ ell).mpr d
    push_cast at zero
    rw [xone] at zero
    exact neq ((ZMod.natCast_eq_zero_iff 2 ell).mp (by simpa only [Nat.cast_ofNat, one_add_one_eq_two] using zero))
  have unit : ¬ell∣X := by
    intro d
    have zero := (ZMod.natCast_eq_zero_iff _ ell).mpr d
    exact one_ne_zero (xone.symm.trans zero)
  have bunit : ¬ell∣b := by
    intro d
    exact one_ne_zero (one.symm.trans ((ZMod.natCast_eq_zero_iff _ ell).mpr d))
  have hx : 1<X := Nat.one_lt_pow ht.ne' base
  have hyp : 1<X^(h-1) := Nat.one_lt_pow (by omega) hx
  have id := PrimeLayerValuation.layer_sub_one_identity hx oddh hh
  have hnz : (X^h+1)/(X+1)-1≠0 := by
    intro z
    rw [z,mul_zero] at id
    have : 0<X*(X^(h-1)-1) := Nat.mul_pos (by omega) (by omega)
    omega
  have hv := congrArg (padicValNat ell) id
  rw [padicValNat.mul (by omega) hnz,padicValNat.mul (by omega) (by omega),
    padicValNat.eq_zero_of_not_dvd den,padicValNat.eq_zero_of_not_dvd unit,
    zero_add,zero_add] at hv
  have e := padicValNat.pow_sub_pow (p:=ell) (x:=b) (y:=1)
    (pr.odd_of_ne_two oddell) base div bunit (mul_ne_zero ht.ne' (by omega : h-1≠0))
  simp only [one_pow,padicValNat.mul ht.ne' (by omega : h-1≠0)] at e
  change ((X^h+1)/(X+1)-1).factorization ell = _
  simp only [Nat.factorization_def _ pr]
  rw [hv,show X^(h-1)=b^(t*(h-1)) from (pow_mul _ _ _).symm,e]
  omega

/-- The ternary depth of L−1 is fixed by the residue-one index prime,
independently of the height j. -/
theorem ternary_depth {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (j : ℕ) :
    ((((16^(p^j))^p+1)/(16^(p^j)+1)-1).factorization 3) = 1+(p-1).factorization 3 := by
  have zero : ¬3∣p^j := fun d => (by omega : ¬3∣p) (Nat.prime_three.dvd_of_dvd_pow d)
  have e := fixed_base_depth (by decide : 1<(16:ℕ)) (pow_pos hp.pos j) hp.one_lt
    (hp.odd_of_ne_two (by omega)) Nat.prime_three (by decide) (by decide)
  have h15 : ((15:ℕ).factorization 3)=1 := by decide +kernel
  simpa only [show 16-1=15 from rfl,h15,Nat.factorization_eq_zero_of_not_dvd zero,add_zero] using e

theorem quinary_depth {p : ℕ} (hp : p.Prime) (h3 : p%3=1) (j : ℕ) :
    ((((16^(p^j))^p+1)/(16^(p^j)+1)-1).factorization 5) = 1+(p-1).factorization 5 := by
  have p5 : p≠5 := by omega
  have five : Nat.Prime 5 := by decide
  have zero : ¬5∣p^j := fun d => p5 ((Nat.prime_dvd_prime_iff_eq five hp).mp (five.dvd_of_dvd_pow d)).symm
  have e := fixed_base_depth (by decide : 1<(16:ℕ)) (pow_pos hp.pos j) hp.one_lt
    (hp.odd_of_ne_two (by omega)) five (by decide) (by decide)
  have h15 : ((15:ℕ).factorization 5)=1 := by decide +kernel
  simpa only [show 16-1=15 from rfl,h15,Nat.factorization_eq_zero_of_not_dvd zero,add_zero] using e

end ResidueOneLayers

/- Exact multiplicative order and disjointness of different prime-power layers.
The negated-base proof extracts the exact order already implicit in
@AlfredMelson's canonical #54264 `CommonBinaryPrime.order_certificate`.
Multiplication by -1 recovers the order of base16. -/
namespace PrimeLayerExactOrder

/-- Exact negative-base order underlying the canonical order-divisibility helper. -/
theorem negative_order_exact {p j z r : ℕ} (hp : p.Prime) (ho : Odd p)
    (hr : r.Prime) (hd : r ∣ z^(p^(j+1))+1) (hprev : ¬r ∣ z^(p^j)+1) :
    orderOf (-(z:ZMod r)) = p^(j+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact r.Prime := ⟨hr⟩
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at hz
  have hfull : (-(z:ZMod r))^(p^(j+1))=1 := by
    rw [(show Odd (p^(j+1)) from ho.pow).neg_pow]
    linear_combination -hz
  have hshort : (-(z:ZMod r))^(p^j)≠1 := by
    intro h
    rw [(show Odd (p^j) from ho.pow).neg_pow] at h
    apply hprev
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    linear_combination -h
  exact orderOf_eq_prime_pow hshort hfull

/-- Every prime factor of the exact layer has multiplicative order2p^(j+1). -/
theorem layer_order_exact {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp17 : p ≠ 17) (j : ℕ) (hr : r.Prime)
    (hd : r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1)) :
    orderOf (16:ZMod r) = 2*p^(j+1) := by
  let : Fact r.Prime := ⟨hr⟩
  have ho := hp.odd_of_ne_two hp2
  have hdata := PrimitiveOrder54264.prime_layer_order hp hp2 hp17 j hr hd
  have h16 : 16 ∣ r-1 := (dvd_mul_right 16 _).trans hdata.1
  have hr2 : r ≠ 2 := by intro he; rw [he] at h16; norm_num at h16
  have hden : 16^(p^j)+1 ∣ 16^(p^(j+1))+1 := by
    simpa only [one_pow,pow_succ,pow_mul] using
      ho.nat_add_dvd_pow_add_pow (16^(p^j)) 1
  have hfull := hd.trans (Nat.div_dvd_of_dvd hden)
  have hneg := negative_order_exact hp ho hr hfull hdata.2
  norm_num only [Nat.cast_ofNat] at hneg
  have hminus : orderOf (-1:ZMod r)=2 := by
    rw [orderOf_neg_one, ringChar.eq (ZMod r) r, if_neg hr2]
  have hcop : Nat.Coprime (orderOf (-1:ZMod r)) (orderOf (-(16:ZMod r))) := by
    rw [hminus,hneg]
    exact (show Odd (p^(j+1)) from ho.pow).coprime_two_left
  have hmul := (Commute.all (-1:ZMod r) (-(16:ZMod r))).orderOf_mul_eq_mul_orderOf_of_coprime hcop
  simpa only [neg_mul_neg,one_mul,hminus,hneg] using hmul

/-- A common layer prime forces equality of the full prime-power indices. -/
theorem common_prime_indices_eq {p q r j i : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq17 : q ≠ 17) (hr : r.Prime)
    (hdp : r ∣ (16^(p^(j+1))+1)/(16^(p^j)+1))
    (hdq : r ∣ (16^(q^(i+1))+1)/(16^(q^i)+1)) :
    p^(j+1)=q^(i+1) := by
  have h1 := layer_order_exact hp hp2 hp17 j hr hdp
  have h2 := layer_order_exact hq hq2 hq17 i hr hdq
  omega

/-- Distinct prime-power indices have disjoint sets of layer prime factors. -/
theorem layer_primeFactors_disjoint {p q j i : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp17 : p ≠ 17)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq17 : q ≠ 17)
    (hne : p^(j+1) ≠ q^(i+1)) :
    Disjoint ((16^(p^(j+1))+1)/(16^(p^j)+1)).primeFactors
      ((16^(q^(i+1))+1)/(16^(q^i)+1)).primeFactors := by
  apply Finset.disjoint_left.mpr
  intro r hrp hrq
  exact hne (common_prime_indices_eq hp hp2 hp17 hq hq2 hq17
    (Nat.prime_of_mem_primeFactors hrp)
    (Nat.dvd_of_mem_primeFactors hrp) (Nat.dvd_of_mem_primeFactors hrq))

end PrimeLayerExactOrder

/- Products of charges supplied by distinct prime divisors.
The totient-product transfer is extracted and generalized from the team's
`MixedFiveTotient.orders_dvd_totient` in LayerTotient.lean (prime-power layer
research following the #57679 reduction). No unitary-perfect-number hypothesis
or multiplicative-order assumption is needed for this finite arithmetic lemma.
-/
namespace PrimeChargeTotient
open Finset

/-- Distinct prime divisors supply a product of independently prescribed
charges dividing their predecessors. The ambient integer may be zero. -/
theorem injective_charges_dvd_totient {α : Type*} {n : ℕ}
    (I : Finset α) (f c : α → ℕ) (hinj : Set.InjOn f (I : Set α))
    (hprime : ∀ i ∈ I, (f i).Prime) (hdiv : ∀ i ∈ I, f i ∣ n)
    (hcharge : ∀ i ∈ I, c i ∣ f i-1) :
    (∏ i ∈ I, c i) ∣ n.totient := by
  classical
  by_cases hn : n = 0
  · simp [hn]
  have hsub : I.image f ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime i hi,hdiv i hi,hn⟩
  have hmap : (∏ p ∈ I.image f, (p-1)) = ∏ i ∈ I, (f i-1) :=
    prod_image hinj
  have htotal : (∏ i ∈ I, (f i-1)) ∣ n.totient := by
    rw [←hmap, Nat.totient_eq_div_primeFactors_mul n]
    exact (prod_dvd_prod_of_subset (I.image f) n.primeFactors
      (fun p => p-1) hsub).trans (dvd_mul_left _ _)
  exact (prod_dvd_prod_of_dvd _ _ hcharge).trans htotal

end PrimeChargeTotient

/- Finite totient accumulation for distinct high residue-one index layers.
Layer arithmetic uses @AlfredMelson's canonical #54264 order helpers, the
team's exact-order refinement, and the physical high-prime source argument.
Distinct full prime-power indices give distinct selected prime divisors; the
finite totient transfer is PrimeChargeTotient.injective_charges_dvd_totient.
No bound on the number or size of admissible indices is asserted. -/
namespace PrimeLayerFiniteTotient
open scoped BigOperators

/-- Each high layer supplies one simple prime, and distinct full indices allow
all predecessor charges to be multiplied inside the actual totient of n. -/
theorem high_layers_totient {α : Type*} {n a B : ℕ} {S : Finset ℕ}
    (I : Finset α) (p j : α → ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (haeq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ t, t∈S ↔ t.Prime ∧ t≠2 ∧ t^2 ∣ n)
    (cap : ∀ t∈S, t ∣ 2^a+1 → t≤B)
    (term : ∀ t, t.Prime → t%3=2 → t ∣ 2^a+1 → t≤B)
    (hp : ∀ i∈I, (p i).Prime) (h3 : ∀ i∈I, p i%3=1)
    (idx : ∀ i∈I, p i^(j i+1) ∣ a)
    (high : ∀ i∈I, B ≤ 16*p i^(j i+1))
    (different : Set.InjOn (fun i => p i^(j i+1)) (I : Set α)) :
    (∏ i∈I, 48*p i^(j i+1)) ∣ n.totient := by
  classical
  have hex : ∀ i : {i // i∈I}, ∃ r : ℕ, r.Prime ∧
      r ∣ (16^(p i^(j i+1))+1)/(16^(p i^j i)+1) ∧
      r ∣ n ∧ 48*p i^(j i+1) ∣ r-1 := by
    intro i
    have hp2 : p i≠2 := by have := h3 i i.property; omega
    have hlo := PrimeLayerDepthCases.layer_gt_one (hp i i.property) hp2 (j i)
    obtain ⟨r,hr,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hlo)
    have hd' : r ∣ (((16:ℕ)^(p i^j i))^(p i)+1)/((16:ℕ)^(p i^j i)+1) := by
      simpa only [pow_succ,pow_mul] using hd
    have data := ResidueOnePhysical.high_prime_data hn haeq ha hs cap term
      (hp i i.property) (h3 i i.property) (idx i i.property) (high i i.property) hr hd'
    have hmem : r∈n.primeFactors := by
      change r∈n.factorization.support
      apply Finsupp.mem_support_iff.mpr
      rw [data.2.2.2.2.1]
      decide
    exact ⟨r,hr,hd,Nat.dvd_of_mem_primeFactors hmem,data.2.1⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro u v he
    have hu' := hf u
    have hv' := hf v
    have h3u := h3 u u.property
    have h3v := h3 v v.property
    apply Subtype.ext
    apply different u.property v.property
    apply PrimeLayerExactOrder.common_prime_indices_eq (hp u u.property) (by omega)
      (by omega) (hp v v.property) (by omega) (by omega) hu'.1 hu'.2.1
    simpa only [he] using hv'.2.1
  have hout := PrimeChargeTotient.injective_charges_dvd_totient I.attach f
    (fun i => 48*p i^(j i+1)) hinj.injOn
    (fun i _ => (hf i).1) (fun i _ => (hf i).2.2.1)
    (fun i _ => (hf i).2.2.2)
  rw [← Finset.prod_attach I (fun i => 48*p i^(j i+1))]
  exact hout

end PrimeLayerFiniteTotient
