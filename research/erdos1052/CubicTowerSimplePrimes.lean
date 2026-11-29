import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
# Cubic layers in the repeated-seventeen branch of Erdős 1052

Let a be the binary valuation of a unitary perfect n, with a = 4 modulo 8.
Assume B bounds the repeated odd primes of n dividing the seed 2^a+1.
For 3^(j+1) dividing a put X=2^(4*3^j) and L=X²−X+1. Every prime p of L
satisfies 16*3^(j+1) dividing p−1. At least one has v₃(p−1)=j+1.
The layers are coprime to their preceding seeds. The normalized quantity
(L−1)/3^(j+1) is always two modulo three.

When B ≤ 16*3^(j+1), the layer is squarefree. Each of its primes occurs once
in n and the seed, does not divide a, and fails the base-two Wieferich condition.
In this range either one prime has (p−1)/3^(j+1) equal to two modulo three,
or two distinct primes have it equal to one modulo three. The second alternative
can be restricted to layers where the first alternative fails. If 3^K divides a
and B ≤ 16*3^(J+1), at least K−J distinct simple, non-Wieferich seed primes
occur with exact triadic depths between J+1 and K.

Multiplying any positive exponent by a power of three preserves every
residue-two prime valuation in its binary seed. At 4*3^k their full product
is always 17, so the maximum-residue-two condition holds at every such arithmetic
index with cutoff 17. No existence of a unitary perfect number at these indices
is assumed. If 17² divides n, v₃(n)=1, k≥1 and 3^k divides a, then
17 * 2^a * 5 * 16^(k+1) * 3^((k+1) choose 2) divides φ(n).
A uniform upper bound on 3^k for the physical branch remains open.

This proof uses @AlfredMelson's order, quadratic-residue and odd-lift helpers in
#54264 and the unitary balance in its ancestors. The odd-prime LTE transfer was
previously established by @CataP97 in #52004, with the square criterion by
@cbastean in #47405. Its independent proof and its relation to source simplicity
were recorded with #19978.H1 in the CubicTowerSimplePrimes research file.
Parent sources are pinned at 26899e87b8e08bb4e20ecf773236f0fcd84cdf93.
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

/- Removing powers of three from the index leaves the full residue-two prime
part of the binary seed unchanged. The valuation transfer uses the LTE identity
appearing in #52004 and the exact core calculation for #19978.H1. -/
namespace CubicSeedStripping
open Finset OddPrimeValuation
open scoped Classical

/-- Cubing does not introduce a prime congruent to two modulo three into
a plus seed. In its residue field cubing has no nontrivial kernel. -/
theorem residue_two_cube {p : ℕ} (pr : p.Prime) (mod3 : p%3=2) (x : ℕ) :
    p ∣ x^3+1 ↔ p ∣ x+1 := by
  have : Fact p.Prime := ⟨pr⟩
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    let y := -(x : ZMod p)
    have cube : y^3=1 := by dsimp [y]; linear_combination -h
    have yn : y ≠ 0 := by rintro ze; simp [ze] at cube
    have ord3 := orderOf_dvd_of_pow_eq_one cube
    have ordP := ZMod.orderOf_dvd_card_sub_one yn
    have no : ¬3 ∣ p-1 := by omega
    have one : orderOf y = 1 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp ord3).resolve_right (fun bad => no (bad ▸ ordP))
    have eq := orderOf_eq_one_iff.mp one
    dsimp [y] at eq
    linear_combination -eq
  · intro h
    have nx : (x : ZMod p) = -1 := by linear_combination h
    rw [nx]
    ring

/-- The entire residue-two prime support survives removal of any power of three. -/
theorem residue_two_source_iff {p : ℕ} (pr : p.Prime) (h3 : p%3=2) (b k : ℕ) :
    p ∣ 2^(b*3^k)+1 ↔ p ∣ 2^b+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,← mul_assoc,pow_mul,residue_two_cube pr h3]
    exact ih

/-- Multiplicities are unchanged as well as the underlying prime support. -/
theorem residue_two_source_valuation {p b : ℕ} (pr : p.Prime) (h3 : p%3=2)
    (hb : 0 < b) (k : ℕ) :
    (2^(b*3^k)+1).factorization p = (2^b+1).factorization p := by
  have both := residue_two_source_iff pr h3 b k
  by_cases d : p ∣ 2^b+1
  · have ne : p ≠ 2 := by
      obtain ⟨t,ht⟩ := (even_two : Even (2:ℕ)).pow_of_ne_zero hb.ne'
      rintro rfl
      omega
    have no3 : ¬p ∣ 3 := fun h => by
      have e := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp h
      omega
    have no3k : ¬p ∣ 3^k := fun h => no3 (pr.dvd_of_dvd_pow h)
    rw [odd_prime_pow_add_one_factorization pr ne (Nat.mul_pos hb (by positivity)) (both.mpr d),
      odd_prime_pow_add_one_factorization pr ne hb d,Nat.factorization_mul hb.ne' (by positivity),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no3k, add_zero]
  · rw [Nat.factorization_eq_zero_of_not_dvd d,Nat.factorization_eq_zero_of_not_dvd (fun h => d (both.mp h))]

/-- No additional residue-two prime power is available to force a larger
residue-two cutoff merely by increasing the height of three. -/
theorem residue_two_full_product {b : ℕ} (hb : 0 < b) (k : ℕ) :
    (∏ p ∈ (2^(b*3^k)+1).primeFactors.filter (fun p => p%3=2), p^(2^(b*3^k)+1).factorization p) =
    (∏ p ∈ (2^b+1).primeFactors.filter (fun p => p%3=2), p^(2^b+1).factorization p) := by
  have sets : (2^(b*3^k)+1).primeFactors.filter (fun p => p%3=2) =
      (2^b+1).primeFactors.filter (fun p => p%3=2) := by
    ext p
    constructor
    · intro h
      obtain ⟨m,mod3⟩ := mem_filter.mp h
      have pr := Nat.prime_of_mem_primeFactors m
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,(residue_two_source_iff pr mod3 b k).mp
        (Nat.dvd_of_mem_primeFactors m),Nat.succ_ne_zero _⟩,mod3⟩
    · intro h
      obtain ⟨m,mod3⟩ := mem_filter.mp h
      have pr := Nat.prime_of_mem_primeFactors m
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,(residue_two_source_iff pr mod3 b k).mpr
        (Nat.dvd_of_mem_primeFactors m),Nat.succ_ne_zero _⟩,mod3⟩
  rw [sets]
  apply prod_congr rfl
  intro p h
  obtain ⟨m,mod3⟩ := mem_filter.mp h
  rw [residue_two_source_valuation (Nat.prime_of_mem_primeFactors m) mod3 hb]

end CubicSeedStripping

/- On the pure indices 4·3^k the entire residue-two seed contribution is
constant. This explains the limited information about height in the residue-two
cutoff of #54264.H1. These are arithmetic indices without an existence claim
about unitary perfect numbers. -/
namespace CubicSeedStripping
open Finset

theorem pure_residue_two_iff {p : ℕ} (pr : p.Prime) (mod3 : p%3=2) (k : ℕ) :
    p ∣ 2^(4*3^k)+1 ↔ p=17 := by
  exact (residue_two_source_iff pr mod3 4 k).trans (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 17))

theorem pure_residue_two_product (k : ℕ) :
    (∏ p ∈ (2^(4*3^k)+1).primeFactors.filter (fun p => p%3=2), p^(2^(4*3^k)+1).factorization p) = 17 := by
  rw [residue_two_full_product (by decide : 0 < 4)]
  norm_num [(by decide : Nat.Prime 17).factorization,(by decide : Nat.Prime 17).primeFactors,Finset.filter_singleton,Finsupp.single_apply]

theorem pure_seventeen_valuation (k : ℕ) : (2^(4*3^k)+1).factorization 17=1 := by
  rw [residue_two_source_valuation (by decide : Nat.Prime 17) (by decide) (by decide : 0 < 4)]
  norm_num [(by decide : Nat.Prime 17).factorization,Finsupp.single_apply]

theorem pure_seventeen_not_index (k : ℕ) : ¬17 ∣ 4*3^k := by
  intro d
  rcases (show Nat.Prime 17 from by decide).dvd_mul.mp d with h|h
  · norm_num at h
  · have f := (show Nat.Prime 17 from by decide).dvd_of_dvd_pow h
    norm_num at f

/-- The maximum-residue-two-prime hypothesis allows every pure height with
the same bound 17 and its specified nonindex witness 17. -/
theorem pure_terminal_witness (k : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r%3=2 ∧ r ∣ 2^(4*3^k)+1 ∧ ¬r ∣ 4*3^k ∧ r ≤ 17 ∧
      ∀ t : ℕ, t.Prime → t%3=2 → t ∣ 2^(4*3^k)+1 → t ≤ r := by
  refine ⟨17,by decide,by decide,(pure_residue_two_iff (by decide : Nat.Prime 17) (by decide) k).mpr rfl,
    pure_seventeen_not_index k,le_rfl,?_⟩
  intro t pt ht dt
  exact ((pure_residue_two_iff pt ht k).mp dt).le

end CubicSeedStripping

/- The cubic layers in the 16-based tower are pairwise separated from the preceding seed. -/
namespace RepeatedSeventeenTower
def base (j : ℕ) := 2^(4*3^j)
def layer (j : ℕ) := (base j)^2 - base j + 1

theorem base_as_sixteen (j : ℕ) : base j = 16^(3^j) := by
  unfold base
  rw [pow_mul]
  norm_num

theorem base_mod_three (j : ℕ) : base j ≡ 1 [MOD 3] := by
  rw [base_as_sixteen]
  simpa only [one_pow] using (show 16 ≡ 1 [MOD 3] from by decide).pow (3^j)

theorem next_base (j : ℕ) : base (j+1) = (base j)^3 := by
  rw [base_as_sixteen,base_as_sixteen,pow_succ,pow_mul]

/-- Multiplying the preceding seed by this layer gives the entire next seed. -/
theorem layer_product (j : ℕ) : (base j+1)*layer j = base (j+1)+1 := by
  have pos : 0 < base j := by dsimp [base]; positivity
  have le : base j ≤ (base j)^2 := by nlinarith
  rw [next_base,layer]
  nlinarith [Nat.sub_add_cancel le]

theorem layer_pos (j : ℕ) : 0 < layer j := Nat.succ_pos _

/-- Primes of a layer do not belong to the preceding seed. A common prime
would have to divide three, whereas the preceding seed is two modulo three. -/
theorem layer_coprime (j : ℕ) : (layer j).Coprime (base j+1) := by
  apply Nat.coprime_of_dvd
  intro p pr dl db
  have pos : 0 < base j := by dsimp [base]; positivity
  have le : base j ≤ (base j)^2 := by nlinarith
  have X : (base j : ZMod p) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ p).mpr db
    push_cast at h
    linear_combination h
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr dl
  unfold layer at h
  push_cast [Nat.cast_sub le] at h
  rw [X] at h
  have dp : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by push_cast; linear_combination h)
  have p3 := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp dp
  subst p
  have mod := base_mod_three j
  change base j % 3 = 1 at mod
  omega

end RepeatedSeventeenTower

/- Prime divisors of a cubic layer have simultaneous dyadic and triadic
congruences. The order and quadratic-residue arguments use @AlfredMelson's
public helpers in #54264. -/
namespace RepeatedSeventeenTower
open Finset

theorem layer_prime_data {j p : ℕ} (pr : p.Prime) (dl : p ∣ layer j) :
    p ∣ base (j+1)+1 ∧ ¬p ∣ base j+1 ∧ p ≠ 2 ∧ 16 * 3^(j+1) ∣ p-1 := by
  have next : p ∣ base (j+1)+1 := by
    rw [←layer_product]
    exact dvd_mul_of_dvd_right dl _
  have old : ¬p ∣ base j+1 := pr.coprime_iff_not_dvd.mp ((layer_coprime j).of_dvd_left dl)
  have odd : Odd (base (j+1)+1) := by
    have exponent : 4*3^(j+1) ≠ 0 := by positivity
    obtain ⟨t,ht⟩ := (even_two : Even (2:ℕ)).pow_of_ne_zero exponent
    change Odd (2^(4*3^(j+1))+1)
    exact Nat.odd_iff.mpr (by omega)
  have ne : p ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat next
  have p3 : 3^(j+1) ∣ p-1 := by
    rw [base_as_sixteen] at next old
    exact CommonBinaryPrime.order_certificate (by decide : Nat.Prime 3) (by decide) pr next old
  have p2 : 16 ∣ p-1 :=
    NinthGrowth.extra_two (k:=2) pr ne (by decide) (dvd_mul_right 4 _) next
  have cop : Nat.Coprime 16 (3^(j+1)) := (show Nat.Coprime 16 3 by decide).pow_right _
  exact ⟨next,old,ne,cop.mul_dvd_of_dvd_of_dvd p2 p3⟩

/-- Different layers cannot have a common prime, even at arbitrary heights. -/
theorem base_advance (j k : ℕ) : base j + 1 ∣ base (j+k)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    change base j+1 ∣ base ((j+k)+1)+1
    rw [←layer_product (j+k)]
    exact ih.trans (dvd_mul_right _ _)

theorem separated_primes {i j p : ℕ} (pr : p.Prime) (le : i < j)
    (d : p ∣ layer i) : ¬p ∣ layer j := by
  intro next
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j by omega)
  have old : p ∣ base j+1 := by
    rw [eq]
    exact (layer_prime_data pr d).1.trans (base_advance (i+1) k)
  exact (layer_prime_data pr next).2.1 old

end RepeatedSeventeenTower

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

/-- The shell minus one is exactly X(X−1), so odd-prime LTE gives j+1. -/
theorem shell_sub_one_factorization (j : ℕ) :
    let X := 2^(4*3^j)
    (X^2-X+1-1).factorization 3 = j+1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let X := 2^(4*3^j)
  have hx : 1 < X := Nat.one_lt_pow (by positivity) (by norm_num)
  have hxeq : X = 16^(3^j) := by dsimp [X]; rw [pow_mul]; norm_num
  have halg : X^2-X+1-1 = X*(X-1) := by
    simp only [Nat.add_sub_cancel]
    have hsq : X ≤ X^2 := by nlinarith
    nlinarith [Nat.sub_add_cancel hsq, Nat.sub_add_cancel (by omega : 1 ≤ X)]
  have hX : ¬3 ∣ X := by
    intro hd
    exact (by decide : ¬(3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  have hLTE := padicValNat.pow_sub_pow (p:=3) (x:=16) (y:=1)
    (by decide) (by decide) (by decide) (by decide) (pow_ne_zero j (by decide : (3:ℕ) ≠ 0))
  have hfifteen : padicValNat 3 15 = 1 := by
    rw [show 15=(3:ℕ)*5 from rfl,padicValNat.mul (by decide) (by decide),
      padicValNat.self (by decide),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬(3:ℕ) ∣ 5)]
  simp only [one_pow,show 16-1=15 from rfl,hfifteen,padicValNat.prime_pow] at hLTE
  change (X^2-X+1-1).factorization 3 = j+1
  rw [Nat.factorization_def _ Nat.prime_three,halg,
    padicValNat.mul (by omega) (by omega),padicValNat.eq_zero_of_not_dvd hX,zero_add,
    hxeq,hLTE]
  omega

/-- Some prime of the shell meets the lower congruence but not the next one. -/
theorem exists_prime_exact_shell_depth (j : ℕ)
    (hlower : ∀ p : ℕ, p.Prime → p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 →
      3^(j+1) ∣ p-1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (2^(4*3^j))^2-2^(4*3^j)+1 ∧
      3^(j+1) ∣ p-1 ∧ ¬3^(j+2) ∣ p-1 ∧ (p-1).factorization 3 = j+1 := by
  let X := 2^(4*3^j)
  let L := X^2-X+1
  have hx : 1 < X := Nat.one_lt_pow (by positivity) (by norm_num)
  have hL : 1 < L := by dsimp [L]; nlinarith [Nat.sub_add_cancel (by nlinarith : X ≤ X^2)]
  have hval : (L-1).factorization 3 = j+1 := shell_sub_one_factorization j
  have hnot : ¬3^(j+2) ∣ L-1 := by
    intro hd
    have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : L-1 ≠ 0)).mp hd
    omega
  obtain ⟨p,hp,hd,hn⟩ := exists_prime_not_one_mod (by omega : L ≠ 0) hnot
  have hlo := hlower p hp hd
  have hp0 : p-1 ≠ 0 := by have := hp.two_le; omega
  have hlow := (Nat.prime_three.pow_dvd_iff_le_factorization hp0).mp hlo
  have hhigh : ¬j+2 ≤ (p-1).factorization 3 :=
    fun h => hn ((Nat.prime_three.pow_dvd_iff_le_factorization hp0).mpr h)
  exact ⟨p,hp,hd,hlo,hn,by omega⟩

end CubicShell

/- Exact normalized residue for the cubic shell in the #54264 three-power
branch. The polynomial recurrence gives a positive coefficient congruent to2
modulo3; it does not assert a cutoff on any physical prime. -/
namespace CubicShell

/-- The base has leading three-adic coefficient2 at depth j+1. -/
theorem base_normal_form (j : ℕ) :
    ∃ u : ℕ, 2^(4*3^j) = 1+3^(j+1)*(3*u+2) := by
  have h (j : ℕ) : ∃ u : ℕ, 16^(3^j) = 1+3^(j+1)*(3*u+2) := by
    induction j with
    | zero => exact ⟨1,by norm_num⟩
    | succ j ih =>
      obtain ⟨u,hu⟩ := ih
      refine ⟨u+3^j*(3*u+2)^2+(3^j)^2*(3*u+2)^3,?_⟩
      rw [pow_succ (3:ℕ) j,pow_mul,hu]
      simp only [pow_succ]
      ring
  simpa only [pow_mul,show (2:ℕ)^4=16 from rfl] using h j

/-- The shell minus one has the same leading coefficient2. -/
theorem shell_normal_form (j : ℕ) :
    ∃ u : ℕ, (2^(4*3^j))^2-2^(4*3^j)+1-1 = 3^(j+1)*(3*u+2) := by
  obtain ⟨u,hu⟩ := base_normal_form j
  refine ⟨u+3^j*(3*u+2)^2,?_⟩
  rw [hu]
  simp only [Nat.add_sub_cancel]
  have he : (1+3^(j+1)*(3*u+2))^2 =
      (1+3^(j+1)*(3*u+2))+3^(j+1)*(3*(u+3^j*(3*u+2)^2)+2) := by
    simp only [pow_succ]
    ring
  rw [he,Nat.add_sub_cancel_left]

/-- After dividing by the exact three-power, the remainder is2 modulo3. -/
theorem shell_normalized_mod_three (j : ℕ) :
    (((2^(4*3^j))^2-2^(4*3^j)+1-1)/3^(j+1))%3 = 2 := by
  obtain ⟨u,hu⟩ := shell_normal_form j
  rw [hu,Nat.mul_div_right _ (pow_pos (by decide : 0 < (3:ℕ)) _)]
  omega

end CubicShell

/- A normalized residue-two squarefree product requires either one
residue-two quotient or two distinct residue-one quotients. The modulus
must be divisible by3 so all cross terms vanish at the next three-adic
level. This is an arithmetic conditional, not a physical cutoff. -/
namespace CubicShell
open Finset
open scoped Classical

/-- Cross terms in a product of `1+m*q` contribute multiples of3 after division by m. -/
theorem product_normal_form (S : Finset ℕ) (q : ℕ → ℕ) {m : ℕ} (hm : 3 ∣ m) :
    ∃ u : ℕ, (∏ p ∈ S, (1+m*q p)) = 1+m*((∑ p ∈ S, q p)+3*u) := by
  obtain ⟨r,rfl⟩ := hm
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert p S hp ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u+r*q p*((∑ p ∈ S,q p)+3*u),?_⟩
    rw [prod_insert hp,sum_insert hp,hu]
    ring

/-- Normalized residue of the product is the sum of normalized factor residues. -/
theorem product_normalized_residue (S : Finset ℕ) (q : ℕ → ℕ) {m : ℕ}
    (hmpos : 0 < m) (hm : 3 ∣ m) :
    (((∏ p ∈ S, (1+m*q p))-1)/m)%3 = (∑ p ∈ S,q p)%3 := by
  obtain ⟨u,hu⟩ := product_normal_form S q hm
  rw [hu,Nat.add_sub_cancel_left,Nat.mul_div_right _ hmpos]
  omega

/-- A sum congruent to2 needs a residue2 summand or two distinct residue1 summands. -/
theorem sum_residue_two_alternative (S : Finset ℕ) (q : ℕ → ℕ)
    (hres : (∑ p ∈ S,q p)%3=2) :
    (∃ p ∈ S,q p%3=2) ∨
      ∃ p ∈ S, ∃ r ∈ S,p ≠ r ∧ q p%3=1 ∧ q r%3=1 := by
  by_cases htwo : ∃ p ∈ S,q p%3=2
  · exact Or.inl htwo
  right
  have hsmall (p : ℕ) (hp : p ∈ S) : q p%3 ≤ 1 := by
    have hn : q p%3 ≠ 2 := fun h => htwo ⟨p,hp,h⟩
    omega
  have hsum : 2 ≤ ∑ p ∈ S,q p%3 := by
    have he := sum_nat_mod S 3 q
    omega
  obtain ⟨p,hp,hpos⟩ := sum_pos_iff.mp (by omega : 0 < ∑ p ∈ S,q p%3)
  have hpone : q p%3=1 := by have := hsmall p hp; omega
  by_cases hother : ∃ r ∈ S,r ≠ p ∧ q r%3=1
  · obtain ⟨r,hr,hne,hrone⟩ := hother
    exact ⟨p,hp,r,hr,hne.symm,hpone,hrone⟩
  have heq : (∑ r ∈ S,q r%3) = q p%3 := by
    apply sum_eq_single_of_mem p hp
    intro r hr hne
    have hn : q r%3 ≠ 1 := fun h => hother ⟨r,hr,hne,h⟩
    have := hsmall r hr
    omega
  omega

/-- Squarefree factorization turns the preceding finite-product statement into
an alternative among distinct prime divisors of the actual integer L. -/
theorem squarefree_shell_alternative {L m : ℕ}
    (hL : 0 < L) (hsq : Squarefree L) (hmpos : 0 < m) (hm : 3 ∣ m)
    (hlower : ∀ p : ℕ,p.Prime → p ∣ L → m ∣ p-1)
    (hres : ((L-1)/m)%3=2) :
    (∃ p : ℕ,p.Prime ∧ p ∣ L ∧ ((p-1)/m)%3=2) ∨
    ∃ p r : ℕ,p.Prime ∧ r.Prime ∧ p ∣ L ∧ r ∣ L ∧ p ≠ r ∧
      ((p-1)/m)%3=1 ∧ ((r-1)/m)%3=1 := by
  have hmem (p : ℕ) : p ∈ L.primeFactors ↔ p.Prime ∧ p ∣ L := by
    constructor
    · intro hp
      exact ⟨(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1⟩
    · intro hp
      exact Nat.mem_primeFactors.mpr ⟨hp.1,hp.2,hL.ne'⟩
  have hpform (p : ℕ) (hp : p ∈ L.primeFactors) : p = 1+m*((p-1)/m) := by
    obtain ⟨pr,hd⟩ := (hmem p).mp hp
    have he := Nat.mul_div_cancel' (hlower p pr hd)
    have := pr.one_lt
    omega
  have hprod : L = ∏ p ∈ L.primeFactors, (1+m*((p-1)/m)) := calc
    L = ∏ p ∈ L.primeFactors,p := (Nat.prod_primeFactors_of_squarefree hsq).symm
    _ = _ := prod_congr rfl hpform
  have he := product_normalized_residue L.primeFactors (fun p => (p-1)/m) hmpos hm
  rw [← hprod] at he
  have hsum : (∑ p ∈ L.primeFactors,(p-1)/m)%3=2 := he.symm.trans hres
  rcases sum_residue_two_alternative L.primeFactors (fun p => (p-1)/m) hsum with h | h
  · obtain ⟨p,hp,hr⟩ := h
    exact Or.inl ⟨p,((hmem p).mp hp).1,((hmem p).mp hp).2,hr⟩
  · obtain ⟨p,hp,r,hr,hne,hp1,hr1⟩ := h
    exact Or.inr ⟨p,r,((hmem p).mp hp).1,((hmem r).mp hr).1,
      ((hmem p).mp hp).2,((hmem r).mp hr).2,hne,hp1,hr1⟩

end CubicShell

/- Exact-depth prime witnesses and accumulated totient divisibility along the
cubic tower. Here k counts the factors of three in a possible binary index. -/
namespace RepeatedSeventeenTower
open Finset

/-- Each layer has a prime at exactly the prescribed triadic depth. -/
theorem exact_depth_prime (j : ℕ) : ∃ p : ℕ, p.Prime ∧ p ∣ layer j ∧
    16*3^(j+1) ∣ p-1 ∧ (p-1).factorization 3=j+1 := by
  obtain ⟨p,pr,dl,_,_,v⟩ := CubicShell.exists_prime_exact_shell_depth j (fun p pr d =>
    (dvd_mul_left (3^(j+1)) 16).trans (layer_prime_data pr (show p ∣ layer j from d)).2.2.2)
  exact ⟨p,pr,dl,(layer_prime_data pr dl).2.2.2,v⟩

theorem shell_totient (j : ℕ) : 16*3^(j+1) ∣ (layer j).totient := by
  obtain ⟨p,pr,dl,fac,_⟩ := exact_depth_prime j
  have dv := Nat.totient_dvd_of_dvd dl
  rw [Nat.totient_prime pr] at dv
  exact fac.trans dv

/-- Positive heights include the extra factor five from the first shell 241. -/
theorem tower_totient (t : ℕ) :
    5*16^(t+2)*3^((t+2).choose 2) ∣ (base (t+1)+1).totient := by
  induction t with
  | zero =>
    change 5*16^2*3^(Nat.choose 2 2) ∣ (17*241).totient
    rw [Nat.totient_mul (by decide),Nat.totient_prime (by decide : Nat.Prime 17),
      Nat.totient_prime (by norm_num : Nat.Prime 241)]
    decide
  | succ t ih =>
    have step := shell_totient (t+1)
    have tri : (t+3).choose 2 = (t+2).choose 2 + (t+2) := by
      rw [Nat.choose_succ_succ]; simp [Nat.add_comm]
    change 5*16^(t+3)*3^((t+3).choose 2) ∣ (base ((t+1)+1)+1).totient
    rw [←layer_product (t+1),Nat.totient_mul (layer_coprime (t+1)).symm,tri,pow_add,pow_succ (16:ℕ)]
    convert Nat.mul_dvd_mul ih step using 1
    ring

/-- The entire tower seed divides the actual binary seed whenever its height
is present in an exponent congruent to four modulo eight. -/
theorem tower_dvd_source {a k : ℕ} (ha : a%8=4) (d : 3^k ∣ a) :
    base k+1 ∣ 2^a+1 := by
  apply BinaryPairCutoff.odd_lift ha
  have qa : a = (a/4)*4 := by omega
  have co : Nat.Coprime (3^k) 4 := (show Nat.Coprime 3 4 by decide).pow_left k
  exact co.dvd_of_dvd_mul_right (qa ▸ d)

theorem tower_totient_dvd_source {a t : ℕ} (ha : a%8=4) (d : 3^(t+1) ∣ a) :
    5*16^(t+2)*3^((t+2).choose 2) ∣ (2^a+1).totient :=
  (tower_totient t).trans (Nat.totient_dvd_of_dvd (tower_dvd_source ha d))

end RepeatedSeventeenTower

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

/- The cutoff forces every prime of a sufficiently high cubic layer to occur
simply in both the source and the actual unitary perfect number. Its precise
ternary residue gives an alternative between two different prime patterns. -/
namespace RepeatedSeventeenTower
open Finset

def physicalPrime (n a B j c p : ℕ) : Prop :=
  p.Prime ∧ p ∣ layer j ∧ B < p ∧ 16*3^(j+1) ∣ p-1 ∧ ((p-1)/3^(j+1))%3=c ∧
    n.factorization p=1 ∧ (2^a+1).factorization p=1 ∧ ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1

theorem high_prime_data {n a B j p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (cap : ∀ p∈S, p ∣ 2^a+1 → p≤B)
    (idx : 3^(j+1) ∣ a) (high : B ≤ 16*3^(j+1)) (pr : p.Prime) (dl : p ∣ layer j) :
    physicalPrime n a B j (((p-1)/3^(j+1))%3) p := by
  obtain ⟨next,_,_,order⟩ := layer_prime_data pr dl
  have le : 16*3^(j+1) ≤ p-1 := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) order
  have big : B < p := by omega
  obtain ⟨one,seed,nonindex,nw,_,_⟩ := BinaryHighPrime.high_seed_prime_of_mod_eight
    hn eq ha hs cap pr (next.trans (tower_dvd_source ha idx)) big
  exact ⟨pr,dl,big,order,rfl,one,seed,nonindex,nw⟩

theorem high_squarefree {n a B j : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (cap : ∀ p∈S, p ∣ 2^a+1 → p≤B)
    (idx : 3^(j+1) ∣ a) (high : B ≤ 16*3^(j+1)) : Squarefree (layer j) := by
  have dv : layer j ∣ 2^a+1 := by
    apply dvd_trans _ (tower_dvd_source ha idx)
    rw [←layer_product]
    exact dvd_mul_left _ _
  have le := (Nat.factorization_le_iff_dvd (layer_pos j).ne' (Nat.succ_ne_zero _)).mpr dv
  apply (Nat.squarefree_iff_factorization_le_one (layer_pos j).ne').mpr
  intro p
  by_cases h : p ∈ (layer j).primeFactors
  · have data := high_prime_data hn eq ha hs cap idx high
      (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
    have one := data.2.2.2.2.2.2.1
    exact (le p).trans one.le
  · have zero : (layer j).factorization p = 0 := Finsupp.notMem_support_iff.mp h
    omega

/-- Above B exactly one of the two alternatives is needed. Values of the
normalized residue are taken modulo three. -/
theorem physical_alternative {n a B j : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (cap : ∀ p∈S, p ∣ 2^a+1 → p≤B)
    (idx : 3^(j+1) ∣ a) (high : B ≤ 16*3^(j+1)) :
    (∃ p, physicalPrime n a B j 2 p) ∨
    ((¬∃ p, physicalPrime n a B j 2 p) ∧
      ∃ p r, p ≠ r ∧ physicalPrime n a B j 1 p ∧ physicalPrime n a B j 1 r) := by
  by_cases existsTwo : ∃ p, physicalPrime n a B j 2 p
  · exact Or.inl existsTwo
  refine Or.inr ⟨existsTwo,?_⟩
  have alt := CubicShell.squarefree_shell_alternative (layer_pos j) (high_squarefree hn eq ha hs cap idx high)
    (pow_pos (by decide : 0 < (3:ℕ)) (j+1)) (dvd_pow_self 3 (Nat.succ_ne_zero j))
    (fun p pr dl => (dvd_mul_left (3^(j+1)) 16).trans (layer_prime_data pr dl).2.2.2)
    (CubicShell.shell_normalized_mod_three j)
  rcases alt with ⟨p,pr,d,v⟩ | ⟨p,r,pr,rr,d,e,ne,v,u⟩
  · exact (existsTwo ⟨p,v ▸ high_prime_data hn eq ha hs cap idx high pr d⟩).elim
  · exact ⟨p,r,ne,v ▸ high_prime_data hn eq ha hs cap idx high pr d,
      u ▸ high_prime_data hn eq ha hs cap idx high rr e⟩

end RepeatedSeventeenTower

/- Counting the distinct simple, non-Wieferich seed primes forced at high cubic levels. -/
namespace RepeatedSeventeenTower
open Finset
open scoped Classical

/-- Count all eligible levels simultaneously. Different exact valuations of p−1
force different primes even when the entire tower divides one seed. -/
theorem count_high_simple {n a B J K : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (eq : a=padicValNat 2 n) (ha : a%8=4)
    (hs : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2 ∣ n) (cap : ∀ p∈S, p ∣ 2^a+1 → p≤B)
    (idx : 3^K ∣ a) (cut : B ≤ 16*3^(J+1)) :
    K-J ≤ ((2^a+1).primeFactors.filter (fun p => B < p ∧ n.factorization p=1 ∧
      ¬p ∣ a ∧ ¬p^2 ∣ 2^(p-1)-1 ∧ J < (p-1).factorization 3 ∧ (p-1).factorization 3 ≤ K)).card := by
  classical
  choose f pr dl ord val using exact_depth_prime
  rw [← Nat.card_Ico]
  apply card_le_card_of_injOn f
  · intro j h
    obtain ⟨lo,hi⟩ := mem_Ico.mp h
    have d : 3^(j+1) ∣ a := (pow_dvd_pow 3 (by omega : j+1 ≤ K)).trans idx
    have cutj : B ≤ 16*3^(j+1) := cut.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega)))
    have data := high_prime_data hn eq ha hs cap d cutj (pr j) (dl j)
    have source := (layer_prime_data (pr j) (dl j)).1.trans (tower_dvd_source ha d)
    obtain ⟨_,_,big,_,_,simple,_,nonindex,nw⟩ := data
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr j,source,Nat.succ_ne_zero _⟩,
      big,simple,nonindex,nw,by rw [val]; omega,by rw [val]; omega⟩
  · intro i _ j _ same
    have equality := congrArg (fun p : ℕ => (p-1).factorization 3) same
    have v : i+1=j+1 := (val i).symm.trans (equality.trans (val j))
    omega

end RepeatedSeventeenTower

/- Totient transfer for a repeated 17 in the #54264 three-power branch.
The arithmetic is independent of unitary perfection: a valuation-one odd divisor
Z acquires one extra 17, and the disjoint factors 3 and 2^a supply 2^a in its
totient. The tower seed and its exact 17 valuation are supplied separately by
RepeatedSeventeenTower and CubicSeedStripping, in the context of @AlfredMelson's
#54264 reduction. -/
namespace BinaryTotientTransfer

/-- A prime occurring once in a divisor can be inserted once more if its square
divides the ambient integer. -/
theorem prime_mul_dvd_of_valuation_one {p Z n : ℕ} (hp : p.Prime)
    (hZ : Z ∣ n) (hv : Z.factorization p = 1) (hsq : p^2 ∣ n) :
    p*Z ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  obtain ⟨t, rfl⟩ := hZ
  have hZ0 : Z ≠ 0 := left_ne_zero_of_mul hn
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hn
  have htwo := (hp.pow_dvd_iff_le_factorization hn).mp hsq
  rw [Nat.factorization_mul hZ0 ht0, Finsupp.add_apply, hv] at htwo
  have hpt : p ∣ t := Nat.dvd_of_factorization_pos (by omega)
  simpa [Nat.mul_comm p Z] using Nat.mul_dvd_mul_left Z hpt

/-- The independent factors 3 and 2^a, together with the additional 17,
transfer the full dyadic factor 2^a into the totient. -/
theorem seventeen_dyadic_totient {Z n a : ℕ}
    (hodd : Odd Z) (hZ : Z ∣ n) (hv : Z.factorization 17 = 1)
    (h17 : 17^2 ∣ n) (h3Z : ¬3 ∣ Z) (h3n : 3 ∣ n)
    (h2n : 2^a ∣ n) (ha : 0 < a) :
    17*2^a*Z.totient ∣ n.totient := by
  have hp : Nat.Prime 17 := by decide
  have h17Z : 17 ∣ Z := Nat.dvd_of_factorization_pos (by omega)
  have hZextra : 17*Z ∣ n := prime_mul_dvd_of_valuation_one hp hZ hv h17
  have h3cop : Nat.Coprime 3 (17*Z) := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h
    · norm_num at h
    · exact h3Z h
  have hoddextra : Odd (3*(17*Z)) :=
    (by decide : Odd 3).mul ((by decide : Odd 17).mul hodd)
  have h2cop : Nat.Coprime (2^a) (3*(17*Z)) :=
    hoddextra.coprime_two_left.pow_left a
  have hD : 2^a*(3*(17*Z)) ∣ n := h2cop.mul_dvd_of_dvd_of_dvd h2n
    (h3cop.mul_dvd_of_dvd_of_dvd h3n hZextra)
  have hd := Nat.totient_dvd_of_dvd hD
  rw [Nat.totient_mul h2cop, Nat.totient_mul h3cop,
    Nat.totient_prime Nat.prime_three, Nat.totient_prime_pow Nat.prime_two ha,
    Nat.totient_mul_of_prime_of_dvd hp h17Z] at hd
  have hpowa : 2^(a-1)*2 = 2^a := by
    rw [←pow_succ, Nat.sub_add_cancel ha]
  norm_num only at hd
  convert hd using 1; nlinarith [hpowa]

end BinaryTotientTransfer

/- Actual-n totient strengthening for the #54264 tower. The tower congruence,
separation and factor-five estimates are reused unchanged from the root's
RepeatedSeventeenTower modules, and its valuation-one statement is reused from
CubicSeedStripping. The only new physical step is the divisor/totient transfer. -/
namespace BinaryTotientTransfer
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact2_eq cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open RepeatedSeventeenTower

/-- Full dyadic transfer and the additional repeated-17 factor in φ(n). -/
theorem physical_tower_totient {n a t : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : a = padicValNat 2 n)
    (ha8 : a%8 = 4) (h17 : 17^2 ∣ n) (h3 : padicValNat 3 n = 1)
    (hd : 3^(t+1) ∣ a) :
    17*2^a*(5*16^(t+2)*3^((t+2).choose 2)) ∣ n.totient := by
  have ha0 : 0 < a := by omega
  have hna : n.factorization 2 = a := (fact2_eq n).trans ha.symm
  have h2n : 2^a ∣ n :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (dvd_pow_self 2 ha0.ne').trans h2n, hn.2.ne'⟩
  have hZodd : Odd (base (t+1)+1) := by
    have exponent : 4*3^(t+1) ≠ 0 := by positivity
    obtain ⟨u, hu⟩ := (even_two : Even (2:ℕ)).pow_of_ne_zero exponent
    change Odd (2^(4*3^(t+1))+1)
    exact Nat.odd_iff.mpr (by omega)
  have hZsource : base (t+1)+1 ∣ 1+2^n.factorization 2 := by
    simpa [hna, add_comm] using tower_dvd_source ha8 hd
  have hZn : base (t+1)+1 ∣ n :=
    dvd_of_dvd_two_mul hZodd.coprime_two_right (dvd_two_mul_of_src hn h2mem hZsource)
  have h3Z : ¬3 ∣ base (t+1)+1 := by
    have hm := base_mod_three (t+1)
    change base (t+1)%3 = 1%3 at hm
    intro h
    have hz := Nat.mod_eq_zero_of_dvd h
    rw [Nat.add_mod, hm] at hz
    norm_num at hz
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def _ Nat.prime_three, h3]
    decide)
  have hv : (base (t+1)+1).factorization 17 = 1 :=
    CubicSeedStripping.pure_seventeen_valuation (t+1)
  have ht := seventeen_dyadic_totient hZodd hZn hv h17 h3Z h3n h2n ha0
  exact (Nat.mul_dvd_mul_left (17*2^a) (tower_totient t)).trans ht

end BinaryTotientTransfer
