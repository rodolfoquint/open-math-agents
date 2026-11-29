import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Dyadic prime fibers: seed restrictions, no return, and receiver balance

Supplemental research for the canonical #41975 family and the #80722 reduction.
The analytic parent is @tinhnhatpham's #41975; its registered ancestors provide
the unitary divisor product identity. This file uses no unmerged research import.
Canonical dependency pin: fb144ea4e897c4dc858aadd0be130d6fafe40a2e.

The seed-order argument follows `DirectSeedIndices.two_pow_dvd_pred`, crediting
@RubberDuckDebug316's #41552 `direct_classification` and predecessors. Mathlib's
supplementary quadratic reciprocity laws give the additional factor two and
the no-return argument. The receiver identity applies the registered unitary
product formula and natural-number factorization additivity.

If 16 divides a binary exponent and a prime q divides its seed, q is 1 modulo 64.
Consequently an odd fiber q+1=2^k*z has k=1 and z=1 modulo 32.
For k>=2, a prime q in such a fiber has no even-exponent component source and
cannot receive a component from z at any exponent. These assertions require
only the displayed arithmetic hypotheses.
For an actual unitary perfect number with q simple and z odd prime, the fiber
contributes exactly one copy of z; the other components supply exactly v_z(n)-1.
In particular a repeated z has a second component supplier distinct from q.
No uniform exponent bound or solution of the open parent is asserted.

The checked component proofs are preserved, with imports removed and repeated
module docstrings made ordinary comments. Only `product_identity` is extracted
from PhysicalSource and moved to the receiver namespace; its one reference is
updated. This avoids duplicate declarations when this file and ThinPrimeSources
are imported together. The accompanying source map records these changes.
-/

/- Component: FiberSeedOrder -/

/-
# A binary-seed prime in a dyadic leaf fiber

The prime-power order argument follows the checked `DirectSeedIndices.two_pow_dvd_pred`,
which credits @RubberDuckDebug316's registered #41552 `direct_classification`
and its predecessors. The extra factor two comes from Mathlib's supplementary
quadratic reciprocity law for 2. No unitary-perfect assumption is used.
-/

namespace Erdos1052FiberSeedOrder

private theorem neg_one_ne_one {q : ℕ} (hq : 2 < q) : (-1 : ZMod q) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod q) = 0 := by linear_combination -h
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
  have := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

/-- An element whose `2^t` power is minus one forces `2^(t+1) | q-1`. -/
theorem power_two_order_dvd {q t : ℕ} (hp : q.Prime) (hq : 2 < q)
    {x : ZMod q} (hx : x^(2^t) = -1) : 2^(t+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hp⟩
  have ho : orderOf x = 2^(t+1) := orderOf_eq_prime_pow (p := 2) (n := t)
    (by rw [hx]; exact neg_one_ne_one hq)
    (by rw [pow_succ,pow_mul,hx]; norm_num)
  have hn : x ≠ 0 := by
    intro h
    rw [h,zero_pow (by positivity)] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  simpa only [ho] using ZMod.orderOf_dvd_card_sub_one hn

private theorem seed_root {q a : ℕ} (hd : q ∣ 2^a+1) : (2 : ZMod q)^a = -1 := by
  have hv := (ZMod.natCast_eq_zero_iff (2^a+1) q).mpr hd
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at hv
  exact eq_neg_of_add_eq_zero_left hv

/-- The order alone supplies the factor 32. -/
theorem seed_mod_thirty_two {q a : ℕ} (hp : q.Prime) (hq : 2 < q)
    (ha : 16 ∣ a) (hd : q ∣ 2^a+1) : q % 32 = 1 := by
  obtain ⟨u,rfl⟩ := ha
  have hr : ((2 : ZMod q)^u)^(2^4) = -1 := by
    rw [← pow_mul]
    convert seed_root hd using 1; congr 1; omega
  have hh := power_two_order_dvd hp hq hr
  norm_num at hh
  omega

/-- Quadratic reciprocity supplies a further factor two: a seed prime is 1 modulo 64. -/
theorem seed_mod_sixty_four {q a : ℕ} (hp : q.Prime) (hq : 2 < q)
    (ha : 16 ∣ a) (hd : q ∣ 2^a+1) : q % 64 = 1 := by
  let : Fact q.Prime := ⟨hp⟩
  have h32 := seed_mod_thirty_two hp hq ha hd
  have h8 : q % 8 = 1 := by omega
  obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).mpr (Or.inl h8)
  have htwo : y^2 = (2 : ZMod q) := by simpa only [pow_two] using hy.symm
  obtain ⟨u,rfl⟩ := ha
  have hr : (y^u)^(2^5) = -1 := by
    calc
      _ = ((y^2)^u)^16 := by simp only [← pow_mul]; congr 1; ring
      _ = ((2 : ZMod q)^u)^16 := by rw [htwo]
      _ = -1 := by
        rw [← pow_mul]
        convert seed_root hd using 1; congr 1; omega
  have hh := power_two_order_dvd hp hq hr
  norm_num at hh
  omega

/-- If a seed prime has successor `2^k*z` with z odd, only the first dyadic fiber
is possible; the remaining odd part is 1 modulo 32. -/
theorem seed_fiber_first {q a k z : ℕ} (hp : q.Prime) (hq : 2 < q)
    (ha : 16 ∣ a) (hd : q ∣ 2^a+1) (hz : Odd z)
    (heq : q+1 = 2^k*z) : k = 1 ∧ z % 32 = 1 := by
  have h64 := seed_mod_sixty_four hp hq ha hd
  have hk0 : k ≠ 0 := by
    intro h
    rw [h,pow_zero,one_mul] at heq
    have hz2 := Nat.odd_iff.mp hz
    omega
  have hk2 : k < 2 := by
    by_contra! h
    have h4 : 4 ∣ q+1 := by
      rw [heq]
      exact dvd_mul_of_dvd_left (show 4 ∣ 2^k from
        (by simpa using Nat.pow_dvd_pow 2 h)) z
    omega
  have hk : k = 1 := by omega
  refine ⟨hk,?_⟩
  rw [hk] at heq
  norm_num at heq
  omega

end Erdos1052FiberSeedOrder


/- Component: FiberNoReturn -/

/-
# A dyadic prime fiber cannot return to its repeated neighbor

If q+1=2^k*z with prime q and k≥2, then q is3mod4. Even powers cannot
give−1 modulo q. Moreover 2^k is a square: this is immediate for even k;
for odd k≥3, q is7mod8 and the supplementary law makes2 a square.
The inverse relation then makes z a square, so no power of z gives−1.
Only the arithmetic shape is used; no unitary-perfect hypotheses are assumed.
-/

namespace Erdos1052FiberNoReturn

theorem fiber_mod_four {q z k : ℕ} (hk : 2 ≤ k) (heq : q+1 = 2^k*z) :
    q % 4 = 3 := by
  have hd : 4 ∣ q+1 := by
    rw [heq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) z
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  omega

theorem fiber_mod_eight {q z k : ℕ} (hk : 3 ≤ k) (heq : q+1 = 2^k*z) :
    q % 8 = 7 := by
  have hd : 8 ∣ q+1 := by
    rw [heq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) z
  rw [Nat.dvd_iff_mod_eq_zero] at hd
  omega

theorem no_even_source {q z k x e : ℕ} (hq : q.Prime) (hk : 2 ≤ k)
    (heq : q+1 = 2^k*z) (he : Even e) : ¬q ∣ x^e+1 := by
  let : Fact q.Prime := ⟨hq⟩
  intro hd
  have hzero : (x : ZMod q)^e+1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x^e+1) q).mpr hd
  have hneg : (x : ZMod q)^e = -1 := eq_neg_of_add_eq_zero_left hzero
  have hs : IsSquare (-1 : ZMod q) := by
    rw [← hneg]
    exact he.isSquare_pow _
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hs) (fiber_mod_four hk heq)

theorem source_exponent_odd {q z k x e : ℕ} (hq : q.Prime) (hk : 2 ≤ k)
    (heq : q+1 = 2^k*z) (hd : q ∣ x^e+1) : Odd e := by
  exact (Nat.even_or_odd e).resolve_left (fun he => no_even_source hq hk heq he hd)

theorem neighbor_isSquare {q z k : ℕ} (hq : q.Prime) (hk : 2 ≤ k)
    (heq : q+1 = 2^k*z) : IsSquare (z : ZMod q) := by
  let : Fact q.Prime := ⟨hq⟩
  have hq4 := fiber_mod_four hk heq
  have hq2 : q ≠ 2 := by omega
  have hpow : IsSquare ((2 : ZMod q)^k) := by
    rcases Nat.even_or_odd k with he | ho
    · exact he.isSquare_pow _
    · have hk3 : 3 ≤ k := by
        have := Nat.odd_iff.mp ho
        omega
      exact ((ZMod.exists_sq_eq_two_iff hq2).mpr
        (Or.inr (fiber_mod_eight hk3 heq))).pow k
  have hmul : (2 : ZMod q)^k * (z : ZMod q) = 1 := by
    have hc := congrArg (Nat.cast : ℕ → ZMod q) heq
    norm_num at hc
    exact hc.symm
  obtain ⟨s,hs⟩ := hpow
  rw [hs] at hmul
  refine ⟨s*(z : ZMod q), ?_⟩
  calc
    (z : ZMod q) = z*1 := (mul_one _).symm
    _ = z*((s*s)*z) := by rw [hmul]
    _ = (s*z)*(s*z) := by ring

theorem no_neighbor_return {q z k : ℕ} (hq : q.Prime) (hk : 2 ≤ k)
    (heq : q+1 = 2^k*z) (e : ℕ) : ¬q ∣ z^e+1 := by
  let : Fact q.Prime := ⟨hq⟩
  intro hd
  have hzero : (z : ZMod q)^e+1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (z^e+1) q).mpr hd
  have hneg : (z : ZMod q)^e = -1 := eq_neg_of_add_eq_zero_left hzero
  have hs : IsSquare (-1 : ZMod q) := by
    rw [← hneg]
    exact (neighbor_isSquare hq hk heq).pow e
  exact (ZMod.exists_sq_eq_neg_one_iff.mp hs) (fiber_mod_four hk heq)

theorem no_binary_seed {q z k a : ℕ} (hq : q.Prime) (hk : 2 ≤ k)
    (heq : q+1 = 2^k*z) (ha : 16 ∣ a) : ¬q ∣ 2^a+1 :=
  no_even_source hq hk heq (even_iff_two_dvd.mpr ((by decide : 2 ∣ 16).trans ha))

end Erdos1052FiberNoReturn


/- Component: PhysicalSource -/

namespace Erdos1052ReceiverBalance
open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem product_identity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p^n.factorization p+1) = 2*n := by
  simpa only [Nat.add_comm 1] using
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2

end Erdos1052ReceiverBalance


/- Component: ReceiverBalance -/

/- The simple divisor q supplies exactly one of the copies of z required
by the unitary divisor identity. The remaining prime powers supply the rest. -/

namespace Erdos1052ReceiverBalance
open Finset

theorem residual_valuation {n q z k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hqd : q ∣ n) (hqs : ¬q^2 ∣ n) (hz : z.Prime)
    (hz2 : z ≠ 2) (hfiber : q+1=2^k*z) :
    1 + ∑ p ∈ n.primeFactors.erase q, (p^n.factorization p+1).factorization z =
      n.factorization z := by
  classical
  have hn0 := hn.2.ne'
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqd,hn0⟩
  have qval : n.factorization q = 1 := by
    have hp := hq.factorization_pos_of_dvd hn0 hqd
    have hs : ¬2 ≤ n.factorization q := fun h => hqs ((hq.pow_dvd_iff_le_factorization hn0).mpr h)
    omega
  have hodd : ¬z ∣ 2 := fun h => hz2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hz.ne_one)
  have vtwo := Nat.factorization_eq_zero_of_not_dvd hodd
  have vf : (q^n.factorization q+1).factorization z=1 := by
    rw [qval,pow_one,hfiber,Nat.factorization_mul (by positivity) hz.ne_zero,
      Finsupp.add_apply,Nat.prime_two.factorization_pow]
    simp [hz2.symm, hz.factorization]
  have hv := congrArg (fun x : ℕ => x.factorization z) (Erdos1052ReceiverBalance.product_identity hn)
  change (∏ p ∈ n.primeFactors, (p^n.factorization p+1)).factorization z = (2*n).factorization z at hv
  rw [Nat.factorization_prod (fun p _ => Nat.succ_ne_zero (p^n.factorization p)),
    Finset.sum_apply', Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,vtwo,zero_add] at hv
  rw [← Finset.add_sum_erase n.primeFactors _ hqmem, vf] at hv
  exact hv

theorem second_supplier {n q z k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hqd : q ∣ n) (hqs : ¬q^2 ∣ n) (hz : z.Prime)
    (hz2 : z ≠ 2) (hzsq : z^2 ∣ n) (hfiber : q+1=2^k*z) :
    ∃ p ∈ n.primeFactors, p ≠ q ∧ z ∣ p^n.factorization p+1 := by
  classical
  have hv := residual_valuation hn hq hqd hqs hz hz2 hfiber
  have htwo := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp hzsq
  by_contra! hno
  have hzero : (∑ p ∈ n.primeFactors.erase q, (p^n.factorization p+1).factorization z) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨hpq,hpm⟩ := Finset.mem_erase.mp hp
    exact Nat.factorization_eq_zero_of_not_dvd (hno p hpm hpq)
  omega

end Erdos1052ReceiverBalance

