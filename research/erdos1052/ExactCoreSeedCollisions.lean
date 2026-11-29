import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3

/-!
# Exact common divisors of the repeated odd core and the binary seed for Erdős 1052

For a unitary perfect n, put a = v₂(n), z = 2^a+1, and let Q be the product of
1+q^v_q(n) over odd primes dividing n. Let c be the product of the full powers
of the repeated odd primes in n. For positive a, G = gcd(c,z) contains the full
z-power of exactly those primes whose seed valuation is at least two or which
divide Q. The quotient z/G is squarefree and is coprime to G, Q and a.
If a vanishes, G = 1.

Write H = gcd(a,z). The full repeated prime-power part of z equals H times
the product of p^v_p(2^(p-1)-1) on two disjoint sets: the primes of H, and the
seed primes p not dividing a for which p² divides 2^(p-1)-1. A uniform bound B
on H and on the size of each prime in the second set bounds the whole repeated
part by B times one fixed Fermat product over primes at most B. Conversely any
bound for the repeated part bounds H and these individual primes with the same
constant. The cutoffs themselves remain open.

The original registered bound on G in #19978.H1 is equivalent to the conjunction
of the two registered bounds in #42155. The exact product shows that a bound
on G bounds both registered factors. The zero exponent is treated separately.
The file also computes
the ordinary overlap at every prime-power index and the forced power of three
in the repeated core at a nontrivial three-power index. At 1093 the exceptional
prime occurs exactly for a = 182 modulo 364 and has valuation 2 + v₁₀₉₃(a);
3511 cannot divide the seed at any index.

Credits: @Rexarrior's #42155 provides the forward reduction, valuation-of-product
argument and one divisibility direction. @ayutaz recorded full absorption of
squared seed powers and the obstruction at a three-power index. @cbastean's
#47405 and @CataP97's #52004 already establish the square criterion and LTE
valuation. @Carson1903's #50192 gives a related upper estimate using overlapping
Fermat and index products. The exact disjoint formula and its converse refine
those calculations. The canonical imports are pinned at
dbeadcfdf58c2f8305ec243d55cdf587e868b02d.
-/

/- Exact valuations of the common part of the repeated odd core and an odd source. The valuation-of-a-prime-product helper follows @Rexarrior in #42155, where one direction of the collision product was established. -/
namespace RepeatedCoreCollision
open Finset
open scoped Classical

theorem prime_product_valuation (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q)
    (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  trans ∑ q ∈ s, if q = p then f p else 0
  · apply Finset.sum_congr rfl
    intro q hq
    rw [(hs q hq).factorization_pow]
    by_cases h : q = p <;> simp [h]
  · simp

/-- At an odd source prime the unitary product balance adds the valuations
of the source and of all remaining components. -/
theorem balance_valuation {n z Q p : ℕ} (hn : n ≠ 0) (hz : z ≠ 0) (hQ : Q ≠ 0)
    (E : z*Q = 2*n) (hp2 : p ≠ 2) :
    n.factorization p = z.factorization p + Q.factorization p := by
  have h := congrArg (fun a : ℕ => a.factorization p) E
  simpa [Nat.factorization_mul hz hQ,Nat.factorization_mul (by decide : 2 ≠ 0) hn,
    Nat.prime_two.factorization,Finsupp.single_apply,Ne.symm hp2] using h.symm

/-- The exact source prime power is retained if it occurs at least twice in the
source, or once there and at least once among the remaining components. -/
theorem core_gcd_valuation {n z Q p : ℕ} (hn : n ≠ 0) (hz : z ≠ 0) (oddZ : Odd z)
    (hQ : Q ≠ 0) (E : z*Q=2*n) (hp : p.Prime) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    (Nat.gcd c z).factorization p =
      if p ∣ z ∧ (2 ≤ z.factorization p ∨ p ∣ Q) then z.factorization p else 0 := by
  classical
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p^n.factorization p
  have primes : ∀ p ∈ R, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  have nz : c ≠ 0 := prod_ne_zero_iff.mpr fun p h => pow_ne_zero _ (primes p h).ne_zero
  change (Nat.gcd c z).factorization p = _
  rw [Nat.factorization_gcd nz hz]
  change min (c.factorization p) (z.factorization p) = _
  rw [show c.factorization p = _ from prime_product_valuation R primes n.factorization p]
  by_cases pd : p ∣ z
  · have p2 : p ≠ 2 := fun h => oddZ.not_two_dvd_nat (h ▸ pd)
    have zv := hp.factorization_pos_of_dvd hz pd
    have bv := balance_valuation hn hz hQ E p2
    have pn : p ∣ n := by
      have d := (pd.trans (dvd_mul_right z Q))
      rw [E] at d
      exact (hp.dvd_mul.mp d).resolve_left (fun h => p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
    have pm := Nat.mem_primeFactors.mpr ⟨hp,pn,hn⟩
    have posQ : 0 < Q.factorization p ↔ p ∣ Q := by
      constructor
      · intro h
        by_contra hd
        have := Nat.factorization_eq_zero_of_not_dvd hd
        omega
      · exact hp.factorization_pos_of_dvd hQ
    by_cases hit : 2 ≤ z.factorization p ∨ p ∣ Q
    · have two : 2 ≤ n.factorization p := by
        rcases hit with h | h
        · omega
        · have := posQ.mpr h; omega
      have member : p ∈ R := mem_filter.mpr ⟨pm,p2,by omega⟩
      simp only [if_pos member,if_pos (And.intro pd hit)]
      omega
    · have single : n.factorization p = 1 := by
        have hv : z.factorization p < 2 := by by_contra! h; exact hit (Or.inl h)
        have noQ : ¬ p ∣ Q := fun h => hit (Or.inr h)
        have := Nat.factorization_eq_zero_of_not_dvd noQ
        omega
      have outside : p ∉ R := fun h => (mem_filter.mp h).2.2 single
      simp [outside,pd,hit]
  · simp [pd,Nat.factorization_eq_zero_of_not_dvd pd]

/-- Equality for the entire canonical common divisor; every selected prime
occurs at its full source multiplicity. -/
theorem exact_core_gcd {n z Q : ℕ} (hn : n ≠ 0) (hz : z ≠ 0) (oddZ : Odd z)
    (hQ : Q ≠ 0) (E : z*Q=2*n) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    Nat.gcd c z = ∏ p ∈ z.primeFactors.filter (fun p => 2 ≤ z.factorization p ∨ p ∣ Q),
      p^z.factorization p := by
  classical
  let F := z.primeFactors.filter (fun p => 2 ≤ z.factorization p ∨ p ∣ Q)
  have pr : ∀ p ∈ F, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_right hz)
    (prod_ne_zero_iff.mpr (fun p h => pow_ne_zero _ (pr p h).ne_zero))
  intro p
  by_cases hp : p.Prime
  · rw [prime_product_valuation F pr z.factorization p]
    have val := core_gcd_valuation hn hz oddZ hQ E hp
    simpa [F,Nat.mem_primeFactors,hp,hz] using val
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end RepeatedCoreCollision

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

/- Exact collision factors for the actual unitary-perfect-number target #19978.H1.
The balance is the one used by @Rexarrior in #42155. -/
namespace RepeatedCoreCollision
open Finset
open scoped Classical

/-- The parity component and all odd components give the exact product balance. -/
theorem physical_seed_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (posA : 0 < n.factorization 2) :
    let z := 2^n.factorization 2+1
    let Q := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
    Odd z ∧ Q ≠ 0 ∧ z*Q=2*n := by
  have mem : 2 ∈ n.primeFactors := by
    apply Nat.mem_primeFactors.mpr
    refine ⟨Nat.prime_two,?_,hn.2.ne'⟩
    by_contra no
    have := Nat.factorization_eq_zero_of_not_dvd no
    omega
  have even := (even_two : Even (2:ℕ)).pow_of_ne_zero posA.ne'
  obtain ⟨j,hj⟩ := even
  have odd : Odd (2^n.factorization 2+1) := Nat.odd_iff.mpr (by omega)
  obtain ⟨hnpos,hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hsum
  refine ⟨odd,prod_ne_zero_iff.mpr (fun p _ => by positivity),?_⟩
  simpa only [add_comm (2^n.factorization 2) 1,
    Finset.mul_prod_erase _ (fun q => 1+q^n.factorization q) mem] using hsum

/-- Every retained factor of the odd seed enters the common divisor in full.
This is an equality, including when the source is divisible by a higher prime power. -/
theorem physical_core_gcd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (posA : 0 < n.factorization 2) :
    let z := 2^n.factorization 2+1
    let Q := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    c.gcd z = ∏ p ∈ z.primeFactors.filter (fun p => 2 ≤ z.factorization p ∨ p ∣ Q),
      p^z.factorization p := by
  obtain ⟨odd,qnz,bal⟩ := physical_seed_balance hn posA
  exact exact_core_gcd hn.2.ne' (by positivity) odd qnz bal

/-- When the binary exponent vanishes the odd core is coprime to the source 2. -/
theorem zero_exponent_gcd (n : ℕ) (zero : n.factorization 2 = 0) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    c.gcd (2^n.factorization 2+1) = 1 := by
  classical
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p^n.factorization p
  have each (p : ℕ) (h : p ∈ R) : Odd (p^n.factorization p) :=
    ((Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).odd_of_ne_two (mem_filter.mp h).2.1).pow
  have co : Odd c := by
    apply Nat.not_even_iff_odd.mp
    intro ec
    obtain ⟨p,hp,evenP⟩ := Nat.prime_two.prime.dvd_finsetProd_iff _ |>.mp (even_iff_two_dvd.mp ec : 2 ∣ c)
    exact (each p hp).not_two_dvd_nat evenP
  simpa [zero,c,R] using (Nat.coprime_two_right.mpr co : c.Coprime 2)

end RepeatedCoreCollision

/- Exact description of the complementary source factor. -/
namespace RepeatedCoreCollision
open Finset
open scoped Classical

/-- The part outside the repeated core consists exactly of simple source primes
that are absent from the remaining component product. -/
theorem quotient_valuation {n z Q p : ℕ} (hn : n ≠ 0) (hz : z ≠ 0) (oddZ : Odd z)
    (hQ : Q ≠ 0) (E : z*Q=2*n) (hp : p.Prime) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    (z / c.gcd z).factorization p =
      if z.factorization p = 1 ∧ ¬p ∣ Q then 1 else 0 := by
  classical
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p^n.factorization p
  have val := core_gcd_valuation hn hz oddZ hQ E hp
  change (c.gcd z).factorization p = _ at val
  change (z/c.gcd z).factorization p = _
  rw [Nat.factorization_div (Nat.gcd_dvd_right c z),Finsupp.tsub_apply,val]
  by_cases dp : p ∣ z
  · have zv := hp.factorization_pos_of_dvd hz dp
    by_cases hq : p ∣ Q
    · simp [dp,hq]
    · simp only [dp,hq,true_and,or_false,not_false_eq_true,and_true]
      split_ifs <;> omega
  · simp [dp,Nat.factorization_eq_zero_of_not_dvd dp]

/-- The complementary factor is squarefree, coprime to the common divisor,
and coprime to all the remaining source components. -/
theorem quotient_properties {n z Q : ℕ} (hn : n ≠ 0) (hz : z ≠ 0) (oddZ : Odd z)
    (hQ : Q ≠ 0) (E : z*Q=2*n) :
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    let G := c.gcd z
    let U := z/G
    Squarefree U ∧ U.Coprime G ∧ U.Coprime Q := by
  classical
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p^n.factorization p
  let G := c.gcd z
  let U := z/G
  have gnz : G ≠ 0 := Nat.gcd_ne_zero_right hz
  have unz : U ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hz.bot_lt (Nat.gcd_dvd_right c z)) gnz.bot_lt).ne'
  have val (p : ℕ) (hp : p.Prime) : U.factorization p = _ := quotient_valuation hn hz oddZ hQ E hp
  have single {p : ℕ} (hp : p.Prime) (d : p ∣ U) : z.factorization p = 1 ∧ ¬ p ∣ Q := by
    have pos := hp.factorization_pos_of_dvd unz d
    rw [val p hp] at pos
    split_ifs at pos with h
    · exact h
    · omega
  refine ⟨(Nat.squarefree_iff_factorization_le_one unz).mpr ?_,Nat.coprime_of_dvd ?_,
    Nat.coprime_of_dvd (fun _ hp d => (single hp d).2)⟩
  · intro p
    by_cases hp : p.Prime
    · rw [val p hp]; split_ifs <;> omega
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · intro p hp inU inG
    have ⟨one,notQ⟩ := single hp inU
    have pg := hp.factorization_pos_of_dvd gnz inG
    have cv : G.factorization p = _ := core_gcd_valuation hn hz oddZ hQ E hp
    rw [cv] at pg
    simp [one,notQ] at pg

end RepeatedCoreCollision

/- Actual repeated-core collisions in terms of the binary exponent, the
other unitary components, and the base-two Wieferich condition. -/
namespace RepeatedCoreCollision
open Finset OddPrimeValuation
open scoped Classical

/-- Eliminate both the factorization of the dyadic source and the repeated-core
membership test from the product formula. -/
theorem fermat_collision_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    let a := n.factorization 2
    let z := 2^a+1
    let Q := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    c.gcd z = ∏ p ∈ z.primeFactors.filter (fun p => p ∣ Q ∨ p ∣ a ∨ p^2 ∣ 2^(p-1)-1),
      p^((2^(p-1)-1).factorization p + a.factorization p) := by
  classical
  let a := n.factorization 2
  let z := 2^a+1
  let Q := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
  obtain ⟨odd,_,_⟩ := physical_seed_balance hn ha
  have info {p : ℕ} (h : p ∈ z.primeFactors) : p.Prime ∧ p ≠ 2 ∧ p ∣ z := by
    have d := Nat.dvd_of_mem_primeFactors h
    exact ⟨Nat.prime_of_mem_primeFactors h,(by rintro rfl; exact odd.not_two_dvd_nat d),d⟩
  have filters : z.primeFactors.filter (fun p => 2 ≤ z.factorization p ∨ p ∣ Q) =
      z.primeFactors.filter (fun p => p ∣ Q ∨ p ∣ a ∨ p^2 ∣ 2^(p-1)-1) := by
    ext p
    simp only [mem_filter]
    apply and_congr_right
    intro h
    obtain ⟨pr,ne,d⟩ := info h
    have iff : 2 ≤ z.factorization p ↔ p ∣ a ∨ p^2 ∣ 2^(p-1)-1 :=
      (pr.pow_dvd_iff_le_factorization (by dsimp [z]; positivity : z ≠ 0)).symm.trans
        (square_dvd_pow_add_one_iff pr ne ha d)
    tauto
  dsimp only
  rw [physical_core_gcd hn ha,filters]
  apply prod_congr rfl
  intro p hp
  obtain ⟨pr,ne,d⟩ := info (mem_filter.mp hp).1
  rw [odd_prime_pow_add_one_factorization pr ne ha d]

/-- After division by the common factor the remaining source is also coprime
to the exponent that generated it. -/
theorem quotient_coprime_index {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    let a := n.factorization 2
    let z := 2^a+1
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    (z/(c.gcd z)).Coprime a := by
  classical
  let a := n.factorization 2
  let z := 2^a+1
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p^n.factorization p
  let G := c.gcd z
  let U := z/G
  have nz : z ≠ 0 := by dsimp [z]; positivity
  have gz : G ≠ 0 := Nat.gcd_ne_zero_right nz
  have uz : U ≠ 0 := (Nat.div_pos (Nat.le_of_dvd nz.bot_lt (Nat.gcd_dvd_right c z)) gz.bot_lt).ne'
  obtain ⟨odd,qnz,bal⟩ := physical_seed_balance hn ha
  change U.Coprime a
  apply Nat.coprime_of_dvd
  intro p hp inU inA
  have pos := hp.factorization_pos_of_dvd uz inU
  have qv : U.factorization p = _ := quotient_valuation hn.2.ne' nz odd qnz bal hp
  rw [qv] at pos
  split_ifs at pos with h
  · have pz : p ∣ z := (hp.dvd_iff_one_le_factorization nz).mpr (by omega)
    have ne : p ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat pz
    have vv := odd_prime_pow_add_one_factorization hp ne ha pz
    have vp := hp.factorization_pos_of_dvd ha.ne' inA
    have fb := fermat_seed_factorization_pos hp ne
    change z.factorization p = _ at vv
    omega
  · omega

end RepeatedCoreCollision

/- Divisibility forced by primes shared by the binary exponent and its seed. -/
namespace RepeatedCoreCollision
open Finset OddPrimeValuation
open scoped Classical

/-- Every prime shared by the exponent and its seed contributes its entire
exponent valuation, plus its entire Fermat valuation, to the repeated core. -/
theorem index_seed_factor_dvd_gcd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    let a := n.factorization 2
    let z := 2^a+1
    let H := a.gcd z
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    H * (∏ p ∈ H.primeFactors, p^((2^(p-1)-1).factorization p)) ∣ c.gcd z := by
  classical
  let a := n.factorization 2
  let z := 2^a+1
  let H := a.gcd z
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p^n.factorization p
  let f := fun p : ℕ => (2^(p-1)-1).factorization p
  let P := ∏ p ∈ H.primeFactors, p^f p
  have nz : z ≠ 0 := Nat.succ_ne_zero _
  have hx : H ≠ 0 := Nat.gcd_ne_zero_right nz
  have gnz : c.gcd z ≠ 0 := Nat.gcd_ne_zero_right nz
  have primes : ∀ p ∈ H.primeFactors, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have px : P ≠ 0 := prod_ne_zero_iff.mpr (fun p h => pow_ne_zero _ (primes p h).ne_zero)
  obtain ⟨odd,qnz,bal⟩ := physical_seed_balance hn ha
  change H*P ∣ c.gcd z
  apply (Nat.factorization_le_iff_dvd (mul_ne_zero hx px) gnz).mp
  intro p
  rw [Nat.factorization_mul hx px,Finsupp.add_apply]
  change H.factorization p + (∏ q ∈ H.primeFactors, q^f q).factorization p ≤ _
  rw [prime_product_valuation _ primes f]
  by_cases mem : p ∈ H.primeFactors
  · have pr := primes p mem
    have dp := Nat.dvd_of_mem_primeFactors mem
    have da : p ∣ a := dp.trans (Nat.gcd_dvd_left a z)
    have dz : p ∣ z := dp.trans (Nat.gcd_dvd_right a z)
    have ne : p ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat dz
    have vv : z.factorization p = f p + a.factorization p :=
      odd_prime_pow_add_one_factorization pr ne ha dz
    have af : 0 < a.factorization p := pr.factorization_pos_of_dvd ha.ne' da
    have sf : 0 < f p := fermat_seed_factorization_pos pr ne
    have cv : (c.gcd z).factorization p = _ := core_gcd_valuation hn.2.ne' nz odd qnz bal pr
    have two : 2 ≤ z.factorization p := by omega
    rw [if_pos mem,cv,if_pos ⟨dz,Or.inl two⟩]
    have bound : H.factorization p ≤ a.factorization p :=
      (Nat.factorization_le_iff_dvd hx ha.ne').mpr (Nat.gcd_dvd_left a z) p
    omega
  · have zero : H.factorization p = 0 := by
      by_cases prime : p.Prime
      · exact Nat.factorization_eq_zero_of_not_dvd (fun d => mem (Nat.mem_primeFactors.mpr ⟨prime,d,hx⟩))
      · exact Nat.factorization_eq_zero_of_not_prime _ prime
    simp [mem,zero]

/-- In particular the gcd already contains an extra copy of each prime
dividing the common part of the exponent and the seed. -/
theorem index_radical_dvd_gcd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    let a := n.factorization 2
    let z := 2^a+1
    let H := a.gcd z
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    H * (∏ p ∈ H.primeFactors, p) ∣ c.gcd z := by
  classical
  let a := n.factorization 2
  let z := 2^a+1
  let H := a.gcd z
  apply dvd_trans _ (index_seed_factor_dvd_gcd hn ha)
  apply Nat.mul_dvd_mul_left
  apply Finset.prod_dvd_prod_of_dvd
  intro p mem
  have dp := Nat.dvd_of_mem_primeFactors mem
  have dz : p ∣ z := dp.trans (Nat.gcd_dvd_right a z)
  have odd := (physical_seed_balance hn ha).1
  have ne : p ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat dz
  exact dvd_pow_self p (fermat_seed_factorization_pos (Nat.prime_of_mem_primeFactors mem) ne).ne'

end RepeatedCoreCollision

/- The overlap from a prime-power binary exponent is supported only at three.
More generally a prime can be tested after stripping its own power from the index. -/
namespace RepeatedCoreCollision
open Finset OddPrimeValuation
open scoped Classical

/-- Removing an arbitrary power of p from the exponent preserves the test for
p dividing the seed, including when m itself is divisible by p. -/
theorem strip_index_prime {p : ℕ} (hp : p.Prime) (m k : ℕ) :
    p ∣ 2^(m*p^k)+1 ↔ p ∣ 2^m+1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_mul,ZMod.pow_card_pow]

/-- If the stripped seed is divisible by the odd prime, each removed index
power makes the source valuation increase by exactly one. -/
theorem stripped_seed_valuation {p m : ℕ} (hp : p.Prime) (ne : p ≠ 2)
    (hm : 0 < m) (divides : p ∣ 2^m+1) (k : ℕ) :
    (2^(m*p^k)+1).factorization p = (2^m+1).factorization p + k := by
  have bigpos : 0 < m*p^k := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [odd_prime_pow_add_one_factorization hp ne bigpos ((strip_index_prime hp m k).mpr divides),
    odd_prime_pow_add_one_factorization hp ne hm divides,Nat.factorization_mul hm.ne' (pow_ne_zero _ hp.ne_zero),
    Finsupp.add_apply,hp.factorization_pow,Finsupp.single_eq_same,add_assoc]

/-- A prime-power index q^k shares q with the seed precisely at q=3. -/
theorem prime_power_index_collision_iff {q : ℕ} (hq : q.Prime) (k : ℕ) :
    q ∣ 2^(q^k)+1 ↔ q = 3 := by
  simpa using (strip_index_prime hq 1 k).trans (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3))

/-- The gcd of a prime-power index and its seed is known exactly at all heights. -/
theorem prime_power_index_seed_gcd {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (q^k).gcd (2^(q^k)+1) = if q=3 then q^k else 1 := by
  by_cases h : q=3
  · subst q
    rw [if_pos rfl]
    apply Nat.gcd_eq_left
    have v := stripped_seed_valuation (by decide : Nat.Prime 3) (by decide) (m:=1)
      (by decide) (by decide) k
    have e : (2^(3^k)+1).factorization 3 = 1+k := by
      simpa [((by decide : Nat.Prime 3).factorization)] using v
    apply ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr
    change k ≤ (2^(3^k)+1).factorization 3
    rw [e]
    omega
  · rw [if_neg h]
    exact (hq.coprime_pow_of_not_dvd (fun d => h ((prime_power_index_collision_iff hq k).mp d))).symm

/-- At a nontrivial pure three-power index the actual repeated core contains
three times the whole index. -/
theorem three_power_core_obstruction {n k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : 0 < k) (index : n.factorization 2 = 3^k) :
    let z := 2^n.factorization 2+1
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    3^(k+1) ∣ c.gcd z := by
  have ha : 0 < n.factorization 2 := by rw [index]; positivity
  have d := index_radical_dvd_gcd hn ha
  have g : (3^k).gcd (2^(3^k)+1) = 3^k := by
    simpa using prime_power_index_seed_gcd (by decide : Nat.Prime 3) k
  dsimp only at d ⊢
  rw [index,g,Nat.primeFactors_prime_pow hk.ne' (by decide : Nat.Prime 3)] at d
  simpa [index,pow_succ] using d

end RepeatedCoreCollision

/- The index-supported product is a function of the ordinary gcd alone.
A bound on that gcd therefore bounds all Fermat multiplicities on this support. -/
namespace IndexSeedCutoff
open Finset OddPrimeValuation
open scoped Classical

/-- Exact formula for the contribution from primes dividing both the index and
the seed; the right-hand side depends only on their ordinary gcd. -/
theorem index_product_eq_gcd_weight {a : ℕ} (ha : 0 < a) :
    let z := 2^a+1
    let H := a.gcd z
    (∏ p ∈ z.primeFactors.filter (fun p => p ∣ a),
      p^((2^(p-1)-1).factorization p + a.factorization p)) =
    H * (∏ p ∈ H.primeFactors, p^((2^(p-1)-1).factorization p)) := by
  classical
  let z := 2^a+1
  let H := a.gcd z
  have nz : z ≠ 0 := Nat.succ_ne_zero _
  have nh : H ≠ 0 := Nat.gcd_ne_zero_right nz
  have hs : z.primeFactors.filter (fun p => p ∣ a) = H.primeFactors := by
    ext p
    constructor
    · intro h
      obtain ⟨hm,da⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hm,
        Nat.dvd_gcd da (Nat.dvd_of_mem_primeFactors hm),nh⟩
    · intro h
      have d := Nat.dvd_of_mem_primeFactors h
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
        d.trans (Nat.gcd_dvd_right a z),nz⟩,d.trans (Nat.gcd_dvd_left a z)⟩
  have odd : Odd z := by
    obtain ⟨j,h⟩ := (even_two : Even (2:ℕ)).pow_of_ne_zero ha.ne'
    apply Nat.odd_iff.mpr
    dsimp [z]
    omega
  have hv {p : ℕ} (pm : p ∈ H.primeFactors) : H.factorization p = a.factorization p := by
    have pr := Nat.prime_of_mem_primeFactors pm
    have dz : p ∣ z := (Nat.dvd_of_mem_primeFactors pm).trans (Nat.gcd_dvd_right a z)
    have ne : p ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat dz
    have v : z.factorization p = _ := odd_prime_pow_add_one_factorization pr ne ha dz
    change (a.gcd z).factorization p = a.factorization p
    rw [Nat.factorization_gcd ha.ne' nz,Finsupp.inf_apply,inf_eq_left]
    omega
  dsimp only
  rw [hs]
  calc
    _ = ∏ p ∈ H.primeFactors, (p^H.factorization p * p^((2^(p-1)-1).factorization p)) := by
      apply prod_congr rfl
      intro p hp
      rw [hv hp,pow_add,mul_comm]
    _ = _ := by
      rw [prod_mul_distrib]
      exact congrArg (fun t => t*(∏ p ∈ H.primeFactors, p^((2^(p-1)-1).factorization p)))
        (Nat.prod_primeFactors_pow_factorization nh).symm

/-- An explicit uniform bound for the index portion in terms of a bound on
the ordinary gcd, with no separate bound on any Fermat valuation. -/
theorem index_product_le_of_gcd_le {a B : ℕ} (ha : 0 < a) (bound : a.gcd (2^a+1) ≤ B) :
    (∏ p ∈ (2^a+1).primeFactors.filter (fun p => p ∣ a),
      p^((2^(p-1)-1).factorization p + a.factorization p)) ≤
    B * (∏ p ∈ (range (B+1)).filter Nat.Prime, p^((2^(p-1)-1).factorization p)) := by
  classical
  let H := a.gcd (2^a+1)
  let T := (range (B+1)).filter Nat.Prime
  let f := fun p : ℕ => p^((2^(p-1)-1).factorization p)
  have sub : H.primeFactors ⊆ T := by
    intro p mem
    have pb : p ≤ B := (Nat.le_of_mem_primeFactors mem).trans bound
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors mem⟩
  have pos : 0 < ∏ p ∈ T, f p := Finset.prod_pos (fun p h => pow_pos (mem_filter.mp h).2.pos _)
  rw [index_product_eq_gcd_weight ha]
  exact Nat.mul_le_mul bound (Nat.le_of_dvd pos (Finset.prod_dvd_prod_of_subset _ _ f sub))

end IndexSeedCutoff

/- The squareful portion of `2^a+1` splits into primes dividing the index
and the disjoint remaining Wieferich primes. Valuations use Mathlib LTE via
`OddPrimeValuation`; product valuations reuse `RepeatedCoreCollision`'s
helper, credited there to @Rexarrior's #42155 argument. No uniform bound
on either factor is asserted. The valuation viewpoint is already present
in #52004 and #47405; this file only separates its two disjoint channels. -/
namespace SeedSquarefulSplit
open Finset OddPrimeValuation
open scoped Classical

/-- Every seed prime is odd, and LTE decides membership in the squareful part. -/
theorem seed_prime_info {a p : ℕ} (ha : 0 < a) (hm : p ∈ (2^a+1).primeFactors) :
    p.Prime ∧ p ≠ 2 ∧ p ∣ 2^a+1 ∧
    ((2^a+1).factorization p ≠ 1 ↔ p ∣ a ∨ p^2 ∣ 2^(p-1)-1) := by
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  have he := (even_two : Even (2:ℕ)).pow_of_ne_zero ha.ne'
  have ho : Odd (2^a+1) := by obtain ⟨k,hk⟩ := he; exact Nat.odd_iff.mpr (by omega)
  have hne : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hd
  have hz : (2:ℕ)^a+1 ≠ 0 := Nat.succ_ne_zero _
  have hpos := hp.factorization_pos_of_dvd hz hd
  refine ⟨hp,hne,hd,?_⟩
  have hsq := (hp.pow_dvd_iff_le_factorization hz).symm.trans
    (square_dvd_pow_add_one_iff hp hne ha hd)
  omega

/-- The two supports are disjoint by the index-divisibility test. -/
theorem support_disjoint (a : ℕ) :
    Disjoint ((2^a+1).primeFactors.filter (fun p => p ∣ a))
      ((2^a+1).primeFactors.filter (fun p => ¬p ∣ a ∧ p^2 ∣ 2^(p-1)-1)) := by
  apply disjoint_left.mpr
  intro p hi hw
  exact (mem_filter.mp hw).2.1 (mem_filter.mp hi).2

/-- Exactly these two supports comprise the squareful seed part. -/
theorem support_union {a : ℕ} (ha : 0 < a) :
    (2^a+1).primeFactors.filter (fun p => (2^a+1).factorization p ≠ 1) =
      ((2^a+1).primeFactors.filter (fun p => p ∣ a)) ∪
      ((2^a+1).primeFactors.filter (fun p => ¬p ∣ a ∧ p^2 ∣ 2^(p-1)-1)) := by
  ext p
  simp only [mem_filter,mem_union]
  by_cases hm : p ∈ (2^a+1).primeFactors
  · have hiff := (seed_prime_info ha hm).2.2.2
    tauto
  · tauto

/-- Full prime powers, with their exact LTE valuations, split without overlap. -/
theorem squareful_product_split {a : ℕ} (ha : 0 < a) :
    (∏ p ∈ (2^a+1).primeFactors.filter (fun p => (2^a+1).factorization p ≠ 1),
      p^((2^a+1).factorization p)) =
    (∏ p ∈ (2^a+1).primeFactors.filter (fun p => p ∣ a),
      p^((2^(p-1)-1).factorization p + a.factorization p)) *
    (∏ p ∈ (2^a+1).primeFactors.filter (fun p => ¬p ∣ a ∧ p^2 ∣ 2^(p-1)-1),
      p^((2^(p-1)-1).factorization p)) := by
  rw [support_union ha, prod_union (support_disjoint a)]
  congr 1
  · apply prod_congr rfl
    intro p hp
    obtain ⟨pr,ne,hd,_⟩ := seed_prime_info ha (mem_filter.mp hp).1
    rw [odd_prime_pow_add_one_factorization pr ne ha hd]
  · apply prod_congr rfl
    intro p hp
    obtain ⟨pr,ne,hd,_⟩ := seed_prime_info ha (mem_filter.mp hp).1
    rw [odd_prime_pow_add_one_factorization pr ne ha hd,
      Nat.factorization_eq_zero_of_not_dvd (mem_filter.mp hp).2.1, add_zero]

/-- Exact valuation of the index-dividing factor, at any natural p. -/
theorem index_product_valuation (a p : ℕ) :
    (∏ q ∈ (2^a+1).primeFactors.filter (fun q => q ∣ a),
      q^((2^(q-1)-1).factorization q + a.factorization q)).factorization p =
    if p ∈ (2^a+1).primeFactors.filter (fun q => q ∣ a)
      then (2^(p-1)-1).factorization p + a.factorization p else 0 := by
  exact RepeatedCoreCollision.prime_product_valuation
    ((2^a+1).primeFactors.filter (fun q => q ∣ a))
    (fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)
    (fun q => (2^(q-1)-1).factorization q + a.factorization q) p

/-- Exact valuation of the primitive Wieferich factor, at any natural p. -/
theorem wieferich_product_valuation (a p : ℕ) :
    (∏ q ∈ (2^a+1).primeFactors.filter (fun q => ¬q ∣ a ∧ q^2 ∣ 2^(q-1)-1),
      q^((2^(q-1)-1).factorization q)).factorization p =
    if p ∈ (2^a+1).primeFactors.filter (fun q => ¬q ∣ a ∧ q^2 ∣ 2^(q-1)-1)
      then (2^(p-1)-1).factorization p else 0 := by
  exact RepeatedCoreCollision.prime_product_valuation
    ((2^a+1).primeFactors.filter (fun q => ¬q ∣ a ∧ q^2 ∣ 2^(q-1)-1))
    (fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)
    (fun q => (2^(q-1)-1).factorization q) p

end SeedSquarefulSplit

/- One finite prime cutoff gives a two-sided criterion for the exact squareful
product appearing in #42155.H1. The pointwise estimate uses one Fermat product
because the two prime sets are disjoint. -/
namespace SeedCutoffCriterion
open Finset OddPrimeValuation IndexSeedCutoff SeedSquarefulSplit
open scoped Classical

def squarePart (a : ℕ) : ℕ :=
  ∏ p ∈ (2^a+1).primeFactors.filter (fun p => (2^a+1).factorization p ≠ 1), p^((2^a+1).factorization p)

def extra (a : ℕ) : Finset ℕ :=
  (2^a+1).primeFactors.filter (fun p => ¬p ∣ a ∧ p^2 ∣ 2^(p-1)-1)

def weight (p : ℕ) : ℕ := p^((2^(p-1)-1).factorization p)

/-- The ordinary gcd supplies all index multiplicities. Each prime appearing in
either support then supplies precisely one fixed Fermat weight. -/
theorem exact_square_part {a : ℕ} (ha : 0 < a) :
    let H := a.gcd (2^a+1)
    squarePart a = H * (∏ p ∈ H.primeFactors ∪ extra a, weight p) := by
  let H := a.gcd (2^a+1)
  have dis : Disjoint H.primeFactors (extra a) := by
    apply disjoint_left.mpr
    intro p h e
    exact (mem_filter.mp e).2.1 ((Nat.dvd_of_mem_primeFactors h).trans (Nat.gcd_dvd_left a _))
  dsimp only
  rw [squarePart,squareful_product_split ha,index_product_eq_gcd_weight ha,prod_union dis,mul_assoc]
  rfl

/-- With ordinary gcd ≤ B and exceptional primes ≤ B, a single, fixed
finite product gives a pointwise bound for the full repeated seed part. -/
theorem square_part_le_cutoff {a B : ℕ} (ha : 0 < a) (hg : a.gcd (2^a+1) ≤ B)
    (he : ∀ p ∈ extra a, p ≤ B) :
    squarePart a ≤ B * (∏ p ∈ (range (B+1)).filter Nat.Prime, weight p) := by
  let H := a.gcd (2^a+1)
  let T := (range (B+1)).filter Nat.Prime
  have sub : H.primeFactors ∪ extra a ⊆ T := by
    intro p mem
    rcases mem_union.mp mem with h|h
    · have le : p ≤ B := (Nat.le_of_mem_primeFactors h).trans hg
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors h⟩
    · have le := he p h
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.prime_of_mem_primeFactors (mem_filter.mp h).1⟩
  have pos : 0 < ∏ p ∈ T, weight p := prod_pos (fun p h => pow_pos (mem_filter.mp h).2.pos _)
  rw [exact_square_part ha]
  exact Nat.mul_le_mul hg (Nat.le_of_dvd pos (prod_dvd_prod_of_subset _ _ weight sub))

/-- Any pointwise bound for the full repeated part bounds the ordinary gcd
and each exceptional prime individually with the identical constant. -/
theorem cutoff_of_square_part_le {a B : ℕ} (ha : 0 < a) (bound : squarePart a ≤ B) :
    a.gcd (2^a+1) ≤ B ∧ ∀ p ∈ extra a, p ≤ B := by
  have positive : 0 < squarePart a := prod_pos (fun p h => pow_pos
    (Nat.prime_of_mem_primeFactors (mem_filter.mp h).1).pos _)
  constructor
  · apply (Nat.le_of_dvd positive _).trans bound
    rw [exact_square_part ha]
    exact dvd_mul_right _ _
  · intro p h
    obtain ⟨mem,_,w⟩ := mem_filter.mp h
    have info := seed_prime_info ha mem
    have ps : p ∈ (2^a+1).primeFactors.filter (fun p => (2^a+1).factorization p ≠ 1) :=
      mem_filter.mpr ⟨mem,info.2.2.2.mpr (Or.inr w)⟩
    have pos := info.1.factorization_pos_of_dvd (Nat.succ_ne_zero _) info.2.2.1
    exact (Nat.le_of_dvd positive ((dvd_pow_self p pos.ne').trans
      (Finset.dvd_prod_of_mem (fun q => q^((2^a+1).factorization q)) ps))).trans bound

/-- The exact registered squareful-seed bound is equivalent to a uniform bound
on the ordinary gcd and on the size of each nonindex Wieferich seed prime. -/
theorem registered_iff_uniform_cutoff :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H1 ↔
      ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
        4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
        let a := n.factorization 2
        0 < a → a.gcd (2^a+1) ≤ B ∧ ∀ p ∈ extra a, p ≤ B := by
  constructor
  · rintro ⟨B,hB⟩
    exact ⟨B,fun n hn hs ha => cutoff_of_square_part_le ha (hB n hn hs)⟩
  · rintro ⟨B,hB⟩
    refine ⟨max 1 (B * (∏ p ∈ (range (B+1)).filter Nat.Prime, weight p)),fun n hn hs => ?_⟩
    by_cases e : n.factorization 2 = 0
    · norm_num [e,Nat.prime_two.factorization,Finset.filter_singleton,Finsupp.single_apply]
    · have pos := Nat.pos_of_ne_zero e
      obtain ⟨hg,he⟩ := hB n hn hs pos
      exact (square_part_le_cutoff pos hg he).trans (le_max_right _ _)

end SeedCutoffCriterion

/- Exact converse to the split in @Rexarrior's canonical reduction #42155.
Its parent is #19978.H1. The inherited reduction proves sufficiency using one
product-divisibility direction. Here the checked exact_core_gcd identity gives
an exact product for positive binary exponent and the reverse uniform bounds.
The zero-exponent seed2 is treated separately; equality is not claimed there.
-/
namespace RepeatedCoreReverse
open Finset
open scoped Classical

/-- Partition the retained source powers into squareful and simple-collision parts. -/
theorem selected_product_split (z Q : ℕ) :
    (∏ p ∈ z.primeFactors.filter (fun p => 2 ≤ z.factorization p ∨ p ∣ Q),
      p^z.factorization p) =
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1),
      p^z.factorization p) *
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q), p) := by
  let T := z.primeFactors.filter (fun p => z.factorization p ≠ 1)
  let U := z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q)
  have he : z.primeFactors.filter (fun p => 2 ≤ z.factorization p ∨ p ∣ Q) = T ∪ U := by
    ext p
    by_cases hp : p ∈ z.primeFactors
    · have hz := Nat.mem_primeFactors.mp hp
      have hv := hz.1.factorization_pos_of_dvd hz.2.2 hz.2.1
      simp only [T,U,mem_filter,mem_union,hp,true_and]
      omega
    · simp [T,U,hp]
  have hd : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (mem_filter.mp hp).2 (mem_filter.mp hq).2.1
  rw [he, Finset.prod_union hd]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2.1,pow_one]

/-- Exact canonical product identity for every actual positive binary exponent. -/
theorem physical_component_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) :
    let z := 2^n.factorization 2+1
    let Q := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    c.gcd z =
      (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1),
        p^z.factorization p) *
      (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q),p) := by
  exact (RepeatedCoreCollision.physical_core_gcd hn ha).trans (selected_product_split _ _)

/-- At the exceptional source2 the squareful part is1 and the collision part is≤2. -/
theorem source_two_components (Q : ℕ) :
    (∏ p ∈ (2:ℕ).primeFactors.filter (fun p => (2:ℕ).factorization p ≠ 1),
      p^(2:ℕ).factorization p) = 1 ∧
    (∏ p ∈ (2:ℕ).primeFactors.filter (fun p => (2:ℕ).factorization p = 1 ∧ p ∣ Q),p) ≤ 2 := by
  by_cases h : 2 ∣ Q <;>
    norm_num [Nat.prime_two.factorization, Finset.filter_singleton, Finsupp.single_apply, h]

/-- Both canonical components have an individual bound from the common divisor,
with the harmless source2 case included explicitly. -/
theorem component_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let z := 2^n.factorization 2+1
    let Q := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p^n.factorization p
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p ≠ 1),
      p^z.factorization p) ≤ max 2 (c.gcd z) ∧
    (∏ p ∈ z.primeFactors.filter (fun p => z.factorization p = 1 ∧ p ∣ Q),p)
      ≤ max 2 (c.gcd z) := by
  dsimp only
  by_cases ha : n.factorization 2 = 0
  · simp only [ha,pow_zero]
    have hs := source_two_components (∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p))
    constructor
    · rw [hs.1]
      exact (by decide : 1 ≤ 2).trans (Nat.le_max_left _ _)
    · exact hs.2.trans (Nat.le_max_left _ _)
  · have he := physical_component_product hn (Nat.pos_of_ne_zero ha)
    dsimp only at he
    have ht : 0 < ∏ p ∈ (2^n.factorization 2+1).primeFactors.filter
        (fun p => (2^n.factorization 2+1).factorization p ≠ 1),
        p^(2^n.factorization 2+1).factorization p := by
      apply Finset.prod_pos
      intro p hp
      exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
    have hu : 0 < ∏ p ∈ (2^n.factorization 2+1).primeFactors.filter
        (fun p => (2^n.factorization 2+1).factorization p = 1 ∧
          p ∣ ∏ q ∈ n.primeFactors.erase 2, (1+q^n.factorization q)),p := by
      apply Finset.prod_pos
      intro p hp
      exact (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    rw [he]
    exact ⟨(Nat.le_mul_of_pos_right _ hu).trans (Nat.le_max_right _ _),
      (Nat.le_mul_of_pos_left _ ht).trans (Nat.le_max_right _ _)⟩

/-- Sufficiency with constant max1(A*B), using equality instead of one-way divisibility. -/
theorem components_imply_parent
    (h1 : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H1)
    (h2 : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H2) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1.H1 := by
  obtain ⟨A,hA⟩ := h1
  obtain ⟨B,hB⟩ := h2
  refine ⟨max 1 (A*B),fun n hn hs => ?_⟩
  by_cases ha : n.factorization 2 = 0
  · rw [RepeatedCoreCollision.zero_exponent_gcd n ha]
    exact Nat.le_max_left _ _
  · rw [physical_component_product hn (Nat.pos_of_ne_zero ha)]
    exact (Nat.mul_le_mul (hA n hn hs) (hB n hn hs)).trans (Nat.le_max_right _ _)

/-- The canonical #42155 split is equivalent to the exact original #19978.H1. -/
theorem canonical_iff :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R1.H1 ↔
      OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H1 ∧
      OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H2 := by
  constructor
  · rintro ⟨A,hA⟩
    constructor
    · refine ⟨max 2 A,fun n hn hs => ?_⟩
      exact (component_bounds hn).1.trans (max_le_max le_rfl (hA n hn hs))
    · refine ⟨max 2 A,fun n hn hs => ?_⟩
      exact (component_bounds hn).2.trans (max_le_max le_rfl (hA n hn hs))
  · rintro ⟨h1,h2⟩
    exact components_imply_parent h1 h2

end RepeatedCoreReverse

/- Arithmetic examples for the two seed channels. The 1093 residue pattern
was already used in `exceptional-five/Seed1093.lean`; here small modular
certificates prove its exact order and both directions without the larger
fixed-five development. The valuation viewpoint is credited to #52004 and
#47405. No existence of a unitary-perfect number is asserted. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 65536

namespace ConcreteSeeds

private theorem dvd_pow_add_one_iff {p a : ℕ} :
    p ∣ 2^a+1 ↔ (2 : ZMod p)^a = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat,
    add_eq_zero_iff_eq_neg]

/-- The odd period 1755 prevents 3511 from dividing any plus seed. -/
theorem not_dvd_3511 (a : ℕ) : ¬3511 ∣ 2^a+1 := by
  intro hd
  have hs := dvd_pow_add_one_iff.mp hd
  have hperiod : (2 : ZMod 3511)^1755 = 1 := by decide
  have hcontra : (1 : ZMod 3511) = -1 := calc
    1 = ((2 : ZMod 3511)^1755)^a := by rw [hperiod,one_pow]
    _ = ((2 : ZMod 3511)^a)^1755 := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ = -1 := by rw [hs]; norm_num
  exact (by decide : (1 : ZMod 3511) ≠ -1) hcontra

/-- Small certificates at the prime divisors of 364 give the exact order. -/
theorem order_two_1093 : orderOf (2 : ZMod 1093) = 364 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · decide
  · intro p hp hd
    have cases : p=2 ∨ p=7 ∨ p=13 := by
      rw [show 364 = (2:ℕ)^2*7*13 from rfl] at hd
      rcases hp.dvd_mul.mp hd with h | h
      · rcases hp.dvd_mul.mp h with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow h))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h))
    rcases cases with rfl|rfl|rfl <;> decide

/-- Exactly the exponent class 182 modulo 364 contains the seed prime 1093. -/
theorem dvd_1093_iff (a : ℕ) : 1093 ∣ 2^a+1 ↔ a%364=182 := by
  have hf : IsOfFinOrder (2 : ZMod 1093) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨364,by decide,by decide⟩
  have hhalf : (2 : ZMod 1093)^182 = -1 := by decide
  rw [dvd_pow_add_one_iff,← hhalf,hf.pow_inj_mod,order_two_1093]

/-- The fixed Fermat seed has precisely two factors of 1093. -/
theorem fermat_1093_valuation : (2^(1093-1)-1).factorization 1093 = 2 := by
  have hp : Nat.Prime 1093 := by norm_num
  have hn : (2:ℕ)^(1093-1)-1 ≠ 0 := by norm_num
  have hs : (1093:ℕ)^2 ∣ 2^(1093-1)-1 := by norm_num
  have hc : ¬(1093:ℕ)^3 ∣ 2^(1093-1)-1 := by norm_num
  have hlow := (hp.pow_dvd_iff_le_factorization hn).mp hs
  have hhigh : ¬3 ≤ (2^(1093-1)-1).factorization 1093 :=
    fun h => hc ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  omega

/-- On the exact residue class, LTE adds only the valuation of the index. -/
theorem seed_1093_valuation {a : ℕ} (ha : a%364=182) :
    (2^a+1).factorization 1093 = 2 + a.factorization 1093 := by
  have hpos : 0 < a := by omega
  rw [OddPrimeValuation.odd_prime_pow_add_one_factorization
    (by norm_num : Nat.Prime 1093) (by decide) hpos ((dvd_1093_iff a).mpr ha),
    fermat_1093_valuation]

end ConcreteSeeds
