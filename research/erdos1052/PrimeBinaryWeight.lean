import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2
import Mathlib

/-!
# The contribution of a binary prime-power block in a unitary perfect number

Suppose n is unitary perfect, 11 is its only odd prime whose square divides n,
and the exponent of 2 in n is 2r for a prime r>3. Among the prime divisors
of 2^(2r)+1, the exceptional prime 5 contributes a factor of 6/5 to the
product of (1+1/q). Each remaining prime q is 1 modulo 12r. For any k>0
with 2^k≤12r, their reciprocal sum is at most 1/(6k). Consequently the full
product is at most (6/5)*exp(1/(6k)).

The sharper harmonic estimate at the end bounds the reciprocal sum by
(1+log(2r))/(12r). It uses the previously proved reciprocal estimate for
distinct terms of an arithmetic progression from the work on PR #45717.

The order of 2 modulo q controls the arithmetic progression. The physical
restriction modulo 3 comes from the previously merged supplier lemmas
`facts`, `kernel_balance_one` and `setup5` in the canonical ancestry.
Related binary exponent sieves appear in PR #57031. The counting argument
bounds the product of distinct seed primes by the seed itself. This result
treats a prime half-exponent. The uniform exponent bound of @ChristFollower873461's
PR #59185 remains open.
-/

namespace PrimeBinaryOrder

private theorem binary_nonzero {r q : ℕ} (hr : 0 < r) (hq : q.Prime)
    (hd : q ∣ 2^(2*r)+1) : (2 : ZMod q) ≠ 0 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : (2 : ZMod q)^(2*r) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2*r)+1) q).mpr hd
  intro hz
  rw [hz,zero_pow (by omega : 2*r ≠ 0),zero_eq_neg] at hn
  exact one_ne_zero hn

theorem order_eq {r q : ℕ} (hr : r.Prime) (hr3 : 3 < r)
    (hq : q.Prime) (hq5 : q ≠ 5) (hd : q ∣ 2^(2*r)+1) :
    orderOf (2 : ZMod q) = 4*r := by
  let : Fact q.Prime := ⟨hq⟩
  have hr0 : 0 < r := by omega
  have hz := binary_nonzero hr0 hq hd
  have hn : (2 : ZMod q)^(2*r) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2*r)+1) q).mpr hd
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro he
    apply hz
    linear_combination -he
  have hhalf : (2 : ZMod q)^(2*r) ≠ 1 := by
    rw [hn]
    exact hne
  have hfull : (2 : ZMod q)^(4*r) = 1 := by
    rw [show 4*r=(2*r)*2 by omega,pow_mul,hn,neg_one_sq]
  have hfour : (2 : ZMod q)^4 ≠ 1 := by
    intro he
    have hs : ((2 : ZMod q)^2)^2=1 := by simpa only [←pow_mul] using he
    rcases sq_eq_one_iff.mp hs with hpos | hneg
    · apply hhalf
      rw [pow_mul,hpos,one_pow]
    · have hfive : ((5:ℕ) : ZMod q)=0 := by linear_combination hneg
      have hqdiv : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp hfive
      exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqdiv)
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) hfull
  intro p hp hpd
  rcases hp.dvd_mul.mp hpd with hp4 | hpr
  · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2^2 by norm_num; exact hp4)
    have heq : p=2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
    subst p
    simpa only [show 4*r/2=2*r by omega] using hhalf
  · have heq : p=r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    subst p
    simpa only [Nat.mul_div_cancel _ hr0] using hfour

theorem four_mul_dvd {r q : ℕ} (hr : r.Prime) (hr3 : 3 < r)
    (hq : q.Prime) (hq5 : q ≠ 5) (hd : q ∣ 2^(2*r)+1) :
    4*r ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  rw [←order_eq hr hr3 hq hq5 hd]
  exact ZMod.orderOf_dvd_card_sub_one (binary_nonzero (by omega) hq hd)

theorem twelve_mul_dvd {r q : ℕ} (hr : r.Prime) (hr3 : 3 < r)
    (hq : q.Prime) (hq5 : q ≠ 5) (hd : q ∣ 2^(2*r)+1) (h3 : 3 ∣ q-1) :
    12*r ∣ q-1 := by
  have hcr : Nat.Coprime 3 r := (Nat.coprime_primes (by norm_num) hr).mpr (by omega)
  have hc : Nat.Coprime 3 (4*r) := (Nat.coprime_mul_iff_right).mpr ⟨by decide,hcr⟩
  have h := hc.mul_dvd_of_dvd_of_dvd h3 (four_mul_dvd hr hr3 hq hq5 hd)
  simpa only [show 3*(4*r)=12*r by omega] using h

end PrimeBinaryOrder

namespace Erdos1052PhysicalBinarySeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

theorem forbidden_binary_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (ha : padicValNat 2 n%4=2) :
    ∀ p : ℕ, p.Prime → p≠2 → p≠5 → p≠11 → p∣2^(padicValNat 2 n)+1 →
        (3∣p+1 ∨ 5∣p+1) → False := by
  have hz : Nat.Prime 11 := by norm_num
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by norm_num) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_,root,_,_,_,_,_,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  obtain ⟨_,_,no5,only5⟩ := setup5 hP hz (by decide) E ha
  intro p hp h2 h5 h11 hit hbad
  have mem := root p hp h2 (by simpa only [Finset.mem_singleton] using h11) hit
  rcases hbad with h3 | h5'
  · exact h5 (only5 p mem h3)
  · exact no5 p mem h5'

end Erdos1052PhysicalBinarySeed

namespace Erdos1052BinarySeedMass
open Finset

/-- Distinct prime divisors of 2^a+1 which are at least 2^k spend at least
k binary digits per prime, including the endpoint case. -/
theorem card_budget {a k : ℕ} (ha : 0<a) (S : Finset ℕ)
    (hsub : S ⊆ (2^a+1).primeFactors) (hlow : ∀ q∈S, 2^k≤q) :
    k*S.card≤a := by
  have dv : (∏ q ∈ S, q) ∣ (2^a+1) :=
    (prod_dvd_prod_of_subset S _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have lower : (2:ℕ)^(k*S.card) ≤ ∏ q ∈ S,q := by
    calc
      _ = ∏ _ ∈ S,(2:ℕ)^k := by simp [pow_mul]
      _ ≤ _ := prod_le_prod' hlow
  have lt : 2^a+1 < (2:ℕ)^(a+1) := by
    have := Nat.one_lt_pow ha.ne' (by decide : 1<(2:ℕ))
    rw [pow_succ]
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (lower.trans_lt ((Nat.le_of_dvd (by positivity) dv).trans_lt lt))
  omega

theorem reciprocal_budget {r k : ℕ} (hr : 0<r) (hk : 0<k) (S : Finset ℕ)
    (hsub : S ⊆ (2^(2*r)+1).primeFactors) (hlarge : ∀ q∈S, 12*r≤q)
    (hkfit : 2^k ≤ 12*r) :
    (∑ q ∈ S, (1:ℝ)/q) ≤ 1/(6*(k:ℝ)) := by
  have budget := card_budget (by omega : 0<2*r) S hsub
    (fun q hq => hkfit.trans (hlarge q hq))
  have bound : (k:ℝ)*S.card ≤ 2*r := by exact_mod_cast budget
  have rpos : 0<(12:ℝ)*r := by positivity
  have kpos : 0<(6:ℝ)*k := by positivity
  calc
    _ ≤ ∑ _q ∈ S, (1:ℝ)/(12*r) := by
      apply sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le rpos (by exact_mod_cast hlarge q hq)
    _ = (S.card:ℝ)/(12*r) := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_div_iff₀ rpos kpos).mpr (by nlinarith only [bound])

theorem product_budget {r k : ℕ} (hr : 0<r) (hk : 0<k) (S : Finset ℕ)
    (hsub : S ⊆ (2^(2*r)+1).primeFactors) (hlarge : ∀ q∈S, 12*r≤q)
    (hkfit : 2^k ≤ 12*r) :
    (∏ q ∈ S, (1+(1:ℝ)/q)) ≤ Real.exp (1/(6*(k:ℝ))) :=
  (Real.prod_one_add_le_exp_sum _ (f:=fun q : ℕ => (1:ℝ)/q) (by intro q; positivity)).trans
    (Real.exp_le_exp.mpr (reciprocal_budget hr hk S hsub hlarge hkfit))

end Erdos1052BinarySeedMass

namespace Erdos1052BinaryMassTransfer
open Finset
open scoped Classical
open Erdos1052BinarySeedMass

def otherBinaryPrimes (r : ℕ) : Finset ℕ := (2^(2*r)+1).primeFactors.erase 5

theorem large_of_order {n r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hr : r.Prime) (hr3 : 3<r) (ha : padicValNat 2 n=2*r)
    (hq : q ∈ otherBinaryPrimes r) (hfour : 4*r∣q-1)
    (htwelve : 3∣q-1 → 12*r∣q-1) : 12*r≤q := by
  obtain ⟨hq5,hm⟩ := Finset.mem_erase.mp hq
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hm
  have q2 := prime.two_le
  have minq := Nat.le_of_dvd (by omega : 0<q-1) hfour
  obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by omega)
  have ban := Erdos1052PhysicalBinarySeed.forbidden_binary_prime hn hs
    (by omega) q prime (by omega) hq5 (by omega) (by simpa only [ha] using dv)
  have not3 : ¬3∣q := fun h => (by omega : q≠3)
    ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp h).symm
  have notnext : ¬3∣q+1 := fun h => ban (Or.inl h)
  have good : 3∣q-1 := by omega
  exact (Nat.le_of_dvd (by omega : 0<q-1) (htwelve good)).trans (Nat.sub_le _ _)

theorem bounds_of_large {r k : ℕ} (hr : 0<r) (hk : 0<k) (hfit : 2^k≤12*r)
    (large : ∀ q ∈ otherBinaryPrimes r, 12*r≤q) :
    (∑ q ∈ otherBinaryPrimes r, (1:ℝ)/q) ≤ 1/(6*(k:ℝ)) ∧
    (∏ q ∈ otherBinaryPrimes r, (1+(1:ℝ)/q)) ≤ Real.exp (1/(6*(k:ℝ))) := by
  have sub : otherBinaryPrimes r ⊆ (2^(2*r)+1).primeFactors := erase_subset _ _
  exact ⟨reciprocal_budget hr hk _ sub large hfit,product_budget hr hk _ sub large hfit⟩

end Erdos1052BinaryMassTransfer

namespace Erdos1052PrimeSeedWeight
open Finset
open scoped Classical
open Erdos1052BinaryMassTransfer

theorem prime_seed_bounds {n r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hr : r.Prime) (hr3 : 3<r) (ha : padicValNat 2 n=2*r)
    (hk : 0<k) (fit : 2^k≤12*r) :
    (∑ q ∈ otherBinaryPrimes r, (1:ℝ)/q) ≤ 1/(6*(k:ℝ)) ∧
    (∏ q ∈ otherBinaryPrimes r, (1+(1:ℝ)/q)) ≤ Real.exp (1/(6*(k:ℝ))) := by
  apply bounds_of_large (by omega) hk fit
  intro q hq
  obtain ⟨h5,hm⟩ := mem_erase.mp hq
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
  exact large_of_order hn hs hr hr3 ha hq (PrimeBinaryOrder.four_mul_dvd hr hr3 hp h5 hd)
    (PrimeBinaryOrder.twelve_mul_dvd hr hr3 hp h5 hd)

theorem full_product {n r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hr : r.Prime) (hr3 : 3<r) (ha : padicValNat 2 n=2*r)
    (hk : 0<k) (fit : 2^k≤12*r) :
    Finset.prod (2^(2*r)+1).primeFactors (fun q : ℕ => 1+(1:ℝ)/q) ≤ (6/5)*Real.exp (1/(6*(k:ℝ))) := by
  have odd := hr.odd_of_ne_two (by omega)
  have dvd : 5∣2^(2*r)+1 := by
    simpa only [show (2:ℕ)^2=4 by decide,pow_mul,one_pow] using
      odd.nat_add_dvd_pow_add_pow 4 1
  have mem : 5∈(2^(2*r)+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,dvd,by positivity⟩
  have split := Finset.mul_prod_erase (2^(2*r)+1).primeFactors
    (fun q : ℕ => 1+(1:ℝ)/q) mem
  rw [←split]
  change (1+(1:ℝ)/5)*(∏ q ∈ otherBinaryPrimes r, (1+(1:ℝ)/q)) ≤ _
  rw [show (1+(1:ℝ)/5) = 6/5 by norm_num]
  exact mul_le_mul_of_nonneg_left (prime_seed_bounds hn hs hr hr3 ha hk fit).2 (by norm_num)

end Erdos1052PrimeSeedWeight

namespace Erdos1052PrimeHarmonicResidues

open Finset

theorem sum_inv_le_harmonic_card (S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q) :
    (∑ q ∈ S, (q : ℚ)⁻¹) ≤ harmonic S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert a S hlt ih =>
    have ha : a ∉ S := fun h => (hlt a h).false
    have hpos : 0 < a := hS a (by simp)
    have hsub : S ⊆ Ico 1 a := by
      intro q hq
      exact mem_Ico.mpr ⟨hS q (by simp [hq]), hlt q hq⟩
    have hc : S.card + 1 ≤ a := by
      have := card_le_card hsub
      simp only [Nat.card_Ico] at this
      omega
    rw [sum_insert ha, card_insert_of_notMem ha, harmonic_succ]
    have hi := ih (fun q hq => hS q (by simp [hq]))
    have hinv : (a : ℚ)⁻¹ ≤ ((S.card + 1 : ℕ) : ℚ)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by positivity)).2
      exact_mod_cast hc
    linarith

theorem reciprocal_residue_bound (Q : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hQ : ∀ q ∈ Q, 1 < q ∧ q % (2 * d) = 1) :
    (∑ q ∈ Q, (q : ℚ)⁻¹) ≤ harmonic Q.card / (2 * d : ℚ) := by
  let T := Q.image (fun q => q / (2 * d))
  have hrel (q : ℕ) (hq : q ∈ Q) : 2 * d * (q / (2 * d)) + 1 = q := by
    have h := Nat.mod_add_div q (2 * d)
    rw [(hQ q hq).2] at h
    omega
  have hpos (q : ℕ) (hq : q ∈ Q) : 0 < q / (2 * d) := by
    have h := hrel q hq
    have hbig := (hQ q hq).1
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, mul_zero] at h
    omega
  have hinj : Set.InjOn (fun q => q / (2 * d)) (Q : Set ℕ) := by
    intro q hq r hr he
    change q / (2 * d) = r / (2 * d) at he
    have hq' := hrel q hq
    have hr' := hrel r hr
    rw [he] at hq'
    omega
  have htpos : ∀ j ∈ T, 0 < j := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hj
    exact hpos q hq
  calc
    (∑ q ∈ Q, (q : ℚ)⁻¹)
        ≤ ∑ q ∈ Q, (2 * d : ℚ)⁻¹ * ((q / (2 * d) : ℕ) : ℚ)⁻¹ := by
          apply sum_le_sum
          intro q hq
          have hj := hpos q hq
          have hq0 : 0 < q := lt_trans (by decide : 0 < 1) (hQ q hq).1
          have hqr := hrel q hq
          have hle : 2 * (d : ℚ) * ((q / (2 * d) : ℕ) : ℚ) ≤ q := by
            exact_mod_cast (Nat.le_of_lt (by omega : 2 * d * (q / (2 * d)) < q))
          rw [← mul_inv]
          exact (inv_le_inv₀ (by positivity) (by positivity)).2 hle
    _ = (2 * d : ℚ)⁻¹ * ∑ j ∈ T, (j : ℚ)⁻¹ := by
          rw [← mul_sum, Finset.sum_image hinj]
    _ ≤ (2 * d : ℚ)⁻¹ * harmonic T.card := by
          gcongr
          exact sum_inv_le_harmonic_card T htpos
    _ = harmonic Q.card / (2 * d : ℚ) := by
          rw [show T.card = Q.card from card_image_of_injOn hinj]
          ring

theorem harmonic_mono_nat {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  unfold harmonic
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

end Erdos1052PrimeHarmonicResidues

namespace Erdos1052PrimeBinaryHarmonic
open Finset
open scoped Classical
open Erdos1052BinaryMassTransfer Erdos1052BinarySeedMass

theorem prime_seed_residue {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hr : r.Prime) (hr3 : 3<r) (ha : padicValNat 2 n=2*r) :
    ∀ q ∈ otherBinaryPrimes r, 1<q ∧ q%(12*r)=1 := by
  intro q hq
  obtain ⟨hq5,hm⟩ := mem_erase.mp hq
  obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hm
  have q2 := prime.two_le
  have four := PrimeBinaryOrder.four_mul_dvd hr hr3 prime hq5 dv
  have low := Nat.le_of_dvd (by omega : 0<q-1) four
  obtain ⟨j,hj⟩ := hr.odd_of_ne_two (by omega)
  have ban := Erdos1052PhysicalBinarySeed.forbidden_binary_prime hn hs
    (by omega) q prime (by omega) hq5 (by omega) (by simpa only [ha] using dv)
  have not3 : ¬3∣q := fun h => (by omega : q≠3)
    ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp h).symm
  have notnext : ¬3∣q+1 := fun h => ban (Or.inl h)
  have good : 3∣q-1 := by omega
  obtain ⟨v,hv⟩ := PrimeBinaryOrder.twelve_mul_dvd hr hr3 prime hq5 dv good
  have form : q=12*r*v+1 := by omega
  refine ⟨prime.one_lt, ?_⟩
  rw [form, Nat.add_mod, Nat.mul_mod]
  simp [Nat.mod_eq_of_lt (by omega : 1<12*r)]

theorem prime_seed_harmonic_bounds {n r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hr : r.Prime) (hr3 : 3<r) (ha : padicValNat 2 n=2*r)
    (hk : 0<k) (fit : 2^k≤12*r) :
    (∑ q ∈ otherBinaryPrimes r, (1:ℝ)/q) ≤ (harmonic (2*r/k) : ℝ)/(12*r) ∧
    (∏ q ∈ otherBinaryPrimes r, (1+(1:ℝ)/q)) ≤
      Real.exp ((harmonic (2*r/k) : ℝ)/(12*r)) := by
  have res := prime_seed_residue hn hs hr hr3 ha
  have large (q : ℕ) (hq : q∈otherBinaryPrimes r) : 12*r≤q := by
    have h := res q hq
    by_contra! hh
    rw [Nat.mod_eq_of_lt hh] at h
    omega
  have budget := card_budget (by omega : 0<2*r) (otherBinaryPrimes r)
    (erase_subset _ _) (fun q hq => fit.trans (large q hq))
  have hc : (otherBinaryPrimes r).card ≤ 2*r/k :=
    (Nat.le_div_iff_mul_le hk).mpr (by simpa only [Nat.mul_comm] using budget)
  have rat := Erdos1052PrimeHarmonicResidues.reciprocal_residue_bound (otherBinaryPrimes r)
    (d := 6*r) (by omega) (fun q hq => ⟨(res q hq).1,
      by simpa only [show 2*(6*r)=12*r by omega] using (res q hq).2⟩)
  have harm := Erdos1052PrimeHarmonicResidues.harmonic_mono_nat hc
  have realbound : (∑ q ∈ otherBinaryPrimes r, (1:ℝ)/q) ≤
      (harmonic (2*r/k) : ℝ)/(12*r) := by
    have total : (∑ q ∈ otherBinaryPrimes r, (q:ℚ)⁻¹) ≤
        harmonic (2*r/k)/(12*r:ℚ) := by
      calc
        _ ≤ harmonic (otherBinaryPrimes r).card/(2*(6*r):ℚ) := by
          simpa only [Nat.cast_mul, Nat.cast_ofNat] using rat
        _ = harmonic (otherBinaryPrimes r).card/(12*r:ℚ) := by ring
        _ ≤ harmonic (2*r/k)/(12*r:ℚ) := div_le_div_of_nonneg_right harm (by positivity)
    have hreal : ((∑ q ∈ otherBinaryPrimes r, (q:ℚ)⁻¹) : ℝ) ≤
        ((harmonic (2*r/k)/(12*r:ℚ)) : ℝ) := by exact_mod_cast total
    push_cast at hreal
    simpa only [one_div] using hreal
  exact ⟨realbound, (Real.prod_one_add_le_exp_sum _ (f := fun q : ℕ => (1:ℝ)/q)
    (by intro q; positivity)).trans (Real.exp_le_exp.mpr realbound)⟩

theorem prime_seed_log_bounds {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hr : r.Prime) (hr3 : 3<r) (ha : padicValNat 2 n=2*r) :
    (∑ q ∈ otherBinaryPrimes r, (1:ℝ)/q) ≤ (1+Real.log (2*r))/(12*r) ∧
    (∏ q ∈ otherBinaryPrimes r, (1+(1:ℝ)/q)) ≤
      Real.exp ((1+Real.log (2*r))/(12*r)) := by
  obtain ⟨hsum,hprod⟩ := prime_seed_harmonic_bounds (k := 1) hn hs hr hr3 ha
    (by decide) (by simp; omega)
  simp only [Nat.div_one] at hsum hprod
  have hlog : (harmonic (2*r) : ℝ)/(12*r) ≤ (1+Real.log (2*r))/(12*r) := by
    have h := harmonic_le_one_add_log (2*r)
    push_cast at h
    exact div_le_div_of_nonneg_right h (by positivity)
  exact ⟨hsum.trans hlog, hprod.trans (Real.exp_le_exp.mpr hlog)⟩

theorem full_product_harmonic {n r k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hr : r.Prime) (hr3 : 3<r) (ha : padicValNat 2 n=2*r)
    (hk : 0<k) (fit : 2^k≤12*r) :
    Finset.prod (2^(2*r)+1).primeFactors (fun q : ℕ => 1+(1:ℝ)/q) ≤
      (6/5)*Real.exp ((harmonic (2*r/k) : ℝ)/(12*r)) := by
  have odd := hr.odd_of_ne_two (by omega)
  have dvd : 5∣2^(2*r)+1 := by
    simpa only [show (2:ℕ)^2=4 by decide,pow_mul,one_pow] using
      odd.nat_add_dvd_pow_add_pow 4 1
  have mem : 5∈(2^(2*r)+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,dvd,by positivity⟩
  have split := Finset.mul_prod_erase (2^(2*r)+1).primeFactors
    (fun q : ℕ => 1+(1:ℝ)/q) mem
  rw [←split]
  change (1+(1:ℝ)/5)*(∏ q ∈ otherBinaryPrimes r, (1+(1:ℝ)/q)) ≤ _
  rw [show (1+(1:ℝ)/5) = 6/5 by norm_num]
  exact mul_le_mul_of_nonneg_left
    (prime_seed_harmonic_bounds hn hs hr hr3 ha hk fit).2 (by norm_num)

end Erdos1052PrimeBinaryHarmonic
