import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1_H3_R1
import Mathlib

/-!
# Eight simple odd primes in the odd-exponent branch of Erdős 1052

Let n be unitary perfect, with odd v₂(n) at least 5 and even v₃(n) at
least 2. At least eight primes other than 2 and 3 occur to exponent one
in n. The theorem uses the Euler identity available in #63393.H2.

The factors for repeated primes are bounded by the product of 1+1/p².
For p below 101, the calculation uses the list of primes. Telescoping
bounds the remaining factors by 101/100. For up to seven simple primes,
the biggest possible correction comes from the seven smallest admissible
primes. Three comparisons suffice. First, even v₃(n) must be 2, since
v₃(n) at least 4 raises the required product beyond that upper bound.
Second, 5 must be simple. Finally 2^v₂(n)+1 and 5+1 already supply both
copies of 3, so every other simple odd prime is 1 mod 3. The resulting
upper bound is below the required 96/55.

The parent reduction and its Euler and factorization inputs were provided
by @scott-cmd11 and contributors to its ancestors. All finite arithmetic
and product comparisons are checked by Lean. The uniform upper bound
on v₂(n) remains open for this branch.
-/

section
/- A finite square-reciprocal product bound. The tail estimate applies to
arbitrary distinct natural numbers, so it needs no prime-distribution result.
Its induction is the telescoping comparison with g(m) = 1 + 1/(m-1).
The application separates the complete prime head below 101. -/

namespace PrimeSquareTail
open Finset

private theorem telescoping_step {x : ℚ} (hx : 1 < x) :
    (1 + 1 / x^2) * (1 + 1 / x) ≤ 1 + 1 / (x-1) := by
  have x0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx)
  have xm0 : x-1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx)
  have identity : (1 + 1 / (x-1)) - (1 + 1 / x^2) * (1 + 1 / x) =
      1 / (x^3 * (x-1)) := by
    field_simp
    ring
  have non : (0:ℚ) ≤ 1 / (x^3 * (x-1)) := by positivity
  linarith only [identity, non]

/-- A finite tail of the square-reciprocal product, with no primality premise. -/
theorem tail_bound (P : Finset ℕ) {k : ℕ} (hk : 2 ≤ k)
    (hfloor : ∀ p ∈ P, k ≤ p) :
    (∏ p ∈ P, (1 + (1:ℚ)/(p:ℚ)^2)) ≤ 1 + 1/((k:ℚ)-1) := by
  induction P using Finset.induction_on_min generalizing k with
  | empty =>
      simp only [prod_empty]
      have kq : (2:ℚ) ≤ k := by exact_mod_cast hk
      have non : (0:ℚ) ≤ 1/((k:ℚ)-1) := div_nonneg zero_le_one (by linarith)
      linarith
  | insert a P hmin ih =>
      have ha : k ≤ a := hfloor a (mem_insert_self _ _)
      have haq : (2:ℚ) ≤ a := by exact_mod_cast hk.trans ha
      have htail := ih (k:=a+1) (by omega)
        (fun p hp => Nat.succ_le_of_lt (hmin p hp))
      have hnot : a ∉ P := fun h => (hmin a h).false
      rw [prod_insert hnot]
      have cast : ((a+1:ℕ):ℚ)-1 = a := by push_cast;ring
      rw [cast] at htail
      have step := telescoping_step (x:=(a:ℚ)) (by linarith)
      have kq : (2:ℚ) ≤ k := by exact_mod_cast hk
      have kaq : (k:ℚ) ≤ a := by exact_mod_cast ha
      calc
        _ ≤ (1 + (1:ℚ)/(a:ℚ)^2) * (1 + 1/(a:ℚ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
        _ ≤ 1 + 1/((a:ℚ)-1) := step
        _ ≤ 1 + 1/((k:ℚ)-1) := by
          exact add_le_add le_rfl
            (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith))

/-- The exact finite prime head and a uniform rational tail. -/
theorem head_tail_bound {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) :
    (∏ p ∈ P, (1 + (1:ℚ)/(p:ℚ)^2)) ≤
      (∏ p ∈ ({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97} : Finset ℕ),
        (1 + (1:ℚ)/(p:ℚ)^2)) * (101/100) := by
  let H : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}
  have table : ∀ p : Fin 101, 5 ≤ p.val → p.val.Prime → p.val ∈ H := by decide +kernel
  have incl : P.filter (fun p => p<101) ⊆ H := by
    intro p pm
    obtain ⟨pP,plt⟩ := mem_filter.mp pm
    exact table ⟨p,plt⟩ (h5 p pP) (hp p pP)
  have head := Finset.prod_le_prod_of_subset_of_one_le
    (f:=fun p : ℕ => 1 + (1:ℚ)/(p:ℚ)^2) incl
    (fun _ _ => by positivity)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  have tail := tail_bound (P.filter (fun p => ¬p<101)) (k:=101) (by decide)
    (fun p pm => Nat.le_of_not_gt (mem_filter.mp pm).2)
  norm_num only at tail
  rw [←prod_filter_mul_prod_filter_not P (fun p => p<101)]
  exact mul_le_mul head tail (by positivity) (by positivity)

end PrimeSquareTail
end

section
/-
Rational interfaces for the odd binary exponent / even three-exponent branch
of Erdős 1052, exact child H2 of PR #63393. The lower bound is the elementary
Euler-factor estimate at a=5,e=2. The product comparison adapts the team's
previous SparseAbundance.large_ratio_bound, separating every simple prime's
exact gain from the square baseline. These statements are Mathlib-only and do
not assert a uniform bound on the dyadic exponent.
-/

namespace Erdos1052EvenThree

theorem inverse_power_antitone {p e f : ℕ} (hp : 1 ≤ p) (hef : e ≤ f) :
    1 + ((p : ℚ)^f)⁻¹ ≤ 1 + ((p : ℚ)^e)⁻¹ := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hz : (0 : ℚ) < p := lt_of_lt_of_le zero_lt_one hp'
  exact add_le_add_right (inv_anti₀ (pow_pos hz _) (pow_le_pow_right₀ hp' hef)) 1

/-- The tail after the 2- and 3-components must contribute at least 96/55. -/
theorem tail_ratio_lower {a e : ℕ} {T : ℚ} (ha : 5 ≤ a) (he : 2 ≤ e)
    (hT : 0 ≤ T)
    (hbalance : (1 + ((2 : ℚ)^a)⁻¹) * (1 + ((3 : ℚ)^e)⁻¹) * T = 2) :
    (96 : ℚ)/55 ≤ T := by
  have htwo := inverse_power_antitone (p:=2) (by decide) ha
  have hthree := inverse_power_antitone (p:=3) (by decide) he
  norm_num at htwo hthree
  have hprod : (1 + ((2 : ℚ)^a)⁻¹) * (1 + ((3 : ℚ)^e)⁻¹) ≤ 55/48 := by
    have h := mul_le_mul htwo hthree (by positivity) (by norm_num)
    norm_num at h
    exact h
  have h := mul_le_mul_of_nonneg_right hprod hT
  rw [hbalance] at h
  linarith

/-- A repeated exponent is bounded by its square factor; a simple exponent
contributes its exact ratio relative to that baseline. -/
theorem ratio_square_simple_bound (P : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ P, 1 ≤ p) (hf : ∀ p ∈ P, 1 ≤ f p) :
    (∏ p ∈ P, (1 + ((p : ℚ)^(f p))⁻¹)) ≤
      (∏ p ∈ P, (1 + ((p : ℚ)^2)⁻¹)) *
      ∏ p ∈ P.filter (fun p => f p=1),
        (1 + (p : ℚ)⁻¹) / (1 + ((p : ℚ)^2)⁻¹) := by
  have point (p : ℕ) (hpm : p ∈ P) :
      1 + ((p : ℚ)^(f p))⁻¹ ≤
      (1 + ((p : ℚ)^2)⁻¹) *
        (if f p=1 then (1 + (p : ℚ)⁻¹)/(1 + ((p : ℚ)^2)⁻¹) else 1) := by
    by_cases he : f p=1
    · rw [if_pos he, he, pow_one]
      have hpos : (0 : ℚ) < 1 + ((p : ℚ)^2)⁻¹ := by positivity
      rw [mul_div_cancel₀ _ hpos.ne']
    · rw [if_neg he, mul_one]
      exact inverse_power_antitone (hp p hpm) (by have := hf p hpm; omega)
  have h := Finset.prod_le_prod (fun p (_ : p ∈ P) =>
    show (0 : ℚ) ≤ 1 + ((p : ℚ)^(f p))⁻¹ by positivity) point
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter] at h
  exact h

/-- The exact tail set in #63393.H2 satisfies the generic comparison. -/
theorem physical_ratio_square_simple_bound (n : ℕ) :
    (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ)^n.factorization p)⁻¹)) ≤
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ)^2)⁻¹)) *
      ∏ p ∈ ((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1),
        (1 + (p : ℚ)⁻¹)/(1 + ((p : ℚ)^2)⁻¹) := by
  apply ratio_square_simple_bound
  · intro p hp
    have hm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    exact (Nat.prime_of_mem_primeFactors hm).one_lt.le
  · intro p hp
    have hm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)


/-- Lower bound in the literal tail-set notation of the registered target. -/
theorem physical_tail_ratio_lower {n : ℕ}
    (ha : 5 ≤ padicValNat 2 n) (he : 2 ≤ n.factorization 3)
    (hbalance : (1 + ((2 : ℚ)^padicValNat 2 n)⁻¹) *
      (1 + ((3 : ℚ)^n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3,
        (1 + ((p : ℚ)^n.factorization p)⁻¹)) = 2) :
    (96 : ℚ)/55 ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3,
      (1 + ((p : ℚ)^n.factorization p)⁻¹) := by
  exact tail_ratio_lower ha he (Finset.prod_nonneg (fun _ _ => by positivity)) hbalance

/-- Every prime in this tail is at least five and has a positive actual exponent. -/
theorem tail_prime_members (n : ℕ) :
    ∀ p ∈ (n.primeFactors.erase 2).erase 3,
      p.Prime ∧ 5 ≤ p ∧ 0 < n.factorization p := by
  intro p hp
  obtain ⟨hp3, hp'⟩ := Finset.mem_erase.mp hp
  obtain ⟨hp2, hm⟩ := Finset.mem_erase.mp hp'
  have hprime := Nat.prime_of_mem_primeFactors hm
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hprime
  have hge := hprime.two_le
  exact ⟨hprime, by omega, hpos⟩

end Erdos1052EvenThree
end

section
/-
# Exhausting the ternary component when its exponent is two

This uses the registered unitary product identity and the odd-binary-seed
congruence from the ancestry of @scott-cmd11's reduction #63393.
The argument counts three distinct unitary components, without assuming that
three is the only repeated odd prime. No uniform exponent bound is asserted.
-/

namespace Erdos1052EvenThreeCharge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2

/-- Once the binary seed and simple five occupy the two ternary charges,
any further odd component divisible by three is impossible. -/
theorem component_not_dvd_three {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (he : n.factorization 3 = 2)
    (hfive : 5 ∣ n) (hefive : n.factorization 5 = 1)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq5 : q ≠ 5) :
    ¬ 3 ∣ 1 + q ^ n.factorization q := by
  intro hthree
  have hn0 : n ≠ 0 := hn.2.ne'
  have htwo : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization hn0).mpr (by
        simpa [Nat.factorization_def n Nat.prime_two] using
          two_dvd_of_isUnitaryPerfect hn), hn0⟩
  have hfive' : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, hfive, hn0⟩
  let T : Finset ℕ := {2, 5, q}
  have hT : T ⊆ n.primeFactors := by
    intro p hp
    simp only [T, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact htwo
    · exact hfive'
    · exact hq
  have hd : ∀ p ∈ T, 3 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    simp only [T, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [Nat.factorization_def n Nat.prime_two, add_comm] using
        three_dvd_two_pow_odd_add_one ha
    · norm_num [hefive]
    · exact hthree
  have h27 : 3 ^ T.card ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← prod_const]
    exact (prod_dvd_prod_of_dvd _ _ hd).trans
      (prod_dvd_prod_of_subset _ _ _ hT)
  have hcard : T.card = 3 := by
    simp [T, hq2.symm, hq5.symm]
  rw [hcard] at h27
  have hval := (Nat.prime_three.pow_dvd_iff_le_factorization
    (by positivity : 2 * n ≠ 0)).mp h27
  rw [Nat.factorization_mul (by decide) hn0] at hval
  norm_num [Finsupp.add_apply, he] at hval

/-- In particular, five is the unique simple odd prime congruent to two
modulo three in the actual support. -/
theorem simple_residue_two_eq_five {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (he : n.factorization 3 = 2)
    (hfive : 5 ∣ n) (hefive : n.factorization 5 = 1)
    (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2)
    (heq : n.factorization q = 1) (hq3 : q % 3 = 2) : q = 5 := by
  by_contra hq5
  apply component_not_dvd_three hn ha he hfive hefive hq hq2 hq5
  rw [heq, pow_one]
  exact Nat.dvd_of_mod_eq_zero (by omega)

end Erdos1052EvenThreeCharge
end

section
/- At most five simple odd primes outside 3 contribute at most the
multiplicative correction from the five smallest eligible primes. -/
namespace FiveSimple
open Finset

def boost (p : ℕ) : ℚ := (1+1/(p:ℚ))/(1+1/(p:ℚ)^2)

private theorem formula {p : ℕ} (h : 5≤p) :
    boost p = ((p:ℚ)^2+p)/((p:ℚ)^2+1) := by
  have hp : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  unfold boost
  field_simp

private theorem tail {p : ℕ} (hp : 17≤p) : boost p ≤ boost 17 := by
  rw [formula (by omega : 5≤p)]
  norm_num [boost]
  have hq : (17:ℚ)≤p := by exact_mod_cast hp
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith [sq_nonneg ((p:ℚ)-17)]

theorem cap {T : Finset ℕ} (pr : ∀ p ∈ T, p.Prime ∧ 5≤p) (hc : T.card≤5) :
    (∏p∈T,boost p) ≤ ∏p∈({5,7,11,13,17}:Finset ℕ),boost p := by
  let Q : Finset ℕ := {5,7,11,13}
  let c := boost 17
  let f := fun p : ℕ => boost p/c
  have cp : 1≤c := by norm_num [c,boost]
  have cp0 : 0<c := zero_lt_one.trans_le cp
  have pos {p : ℕ} (hp : p∈T) : 0≤f p := by
    have b := (pr p hp).2
    dsimp [f,boost]
    positivity
  have small {p : ℕ} (hm : p∈Q) : 1≤f p := by
    simp only [Q,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> norm_num [c,f,boost]
  have outside {p : ℕ} (hp : p∈T) (hn : p∉Q) : f p≤1 := by
    have lo : 17≤p := by
      by_contra! lt
      have ⟨a,b⟩ := pr p hp
      interval_cases p <;> norm_num [Q] at *
    apply (div_le_one cp0).mpr (tail lo)
  have ia : T∩Q ⊆ T := inter_subset_left
  have lhs : (∏p∈T,f p) ≤ ∏p∈Q, f p := by
    rw [← prod_sdiff ia]
    have lp : 0≤∏p∈T∩Q,f p := prod_nonneg (fun _ h => pos (mem_inter.mp h).1)
    have rem : (∏p∈T\(T∩Q), f p) ≤ 1 :=
      prod_le_one (fun _ h => pos (mem_sdiff.mp h).1) (fun p h => by
        have ht := (mem_sdiff.mp h).1
        exact outside ht (fun hq => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨ht,hq⟩)))
    calc _ ≤ 1*(∏p∈T∩Q,f p) := mul_le_mul_of_nonneg_right rem lp
         _ ≤ _ := by
           rw [one_mul]
           exact prod_le_prod_of_subset_of_one_le inter_subset_right
             (fun _ h => pos (mem_inter.mp h).1) (fun _ h _ => small h)
  have fact : (∏p∈T,boost p)=(∏p∈T,f p)*c^T.card := by
    rw [show (∏p∈T,f p)=(∏p∈T,boost p)/c^T.card by
      simp only [f,prod_div_distrib,prod_const]]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ cp0.ne')).symm
  rw [fact]
  calc _ ≤ (∏p∈Q,f p)*c^5 :=
          mul_le_mul lhs (pow_le_pow_right₀ cp hc) (by positivity)
            (prod_nonneg (fun p hp => zero_le_one.trans (small hp)))
       _ = _ := by norm_num [Q,f,c,boost]

end FiveSimple
end

section
/- Bounds for at most seven simple odd prime divisors, with and without a residue restriction. -/
namespace FiveSimple
open Finset

private theorem boost_antitone {p r : ℕ} (hr : 5≤r) (hp : r≤p) : boost p≤boost r := by
  have hr' : (5:ℚ)≤r := by exact_mod_cast hr
  have hp' : (r:ℚ)≤p := by exact_mod_cast hp
  have hrp : (0:ℚ)<r := by linarith
  have hpp : (0:ℚ)<p := by linarith
  have eq (t : ℕ) (ht : (0:ℚ)<t) : boost t = ((t:ℚ)^2+t)/((t:ℚ)^2+1) := by
    unfold boost
    field_simp
  rw [eq _ hpp,eq _ hrp,div_le_div_iff₀ (by positivity) (by positivity)]
  have term : (0:ℚ)≤((r:ℚ)-1)*p-(r+1) := by
    nlinarith [mul_nonneg (show (0:ℚ)≤r-1 by linarith) (show (0:ℚ)≤p-5 by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp') term]

def baseline : ℚ :=
  (∏p∈({5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}:Finset ℕ),
     (1+(1:ℚ)/(p:ℚ)^2))*(101/100)

private theorem capped {T : Finset ℕ} (Q : Finset ℕ) (r : ℕ) (hr : 5≤r)
    (ic : 1≤boost r) (hc : T.card≤7)
    (allp : ∀p∈T, 0<p) (cover : ∀p∈T,p∈Q ∨ r≤p)
    (dom : ∀p∈Q,boost r≤boost p) :
    (∏p∈T,boost p) ≤ (∏p∈Q,boost p/boost r)*(boost r)^7 := by
  let c := boost r
  let f := fun p : ℕ => boost p/c
  have posc : 0<c := zero_lt_one.trans_le ic
  have pos {p : ℕ} (hp : p∈T) : 0≤f p := by
    have h:=allp p hp
    dsimp [f,boost]
    positivity
  have big {p : ℕ} (hp : p∈Q) : 1≤f p := (one_le_div posc).mpr (dom p hp)
  have ia : T∩Q⊆T := inter_subset_left
  have whole : (∏p∈T,f p)≤∏p∈Q,f p := by
    rw [←prod_sdiff ia]
    have l : 0≤∏p∈T∩Q,f p := prod_nonneg fun _ h => pos (mem_inter.mp h).1
    have tail : (∏p∈T\(T∩Q),f p)≤1 := by
      apply prod_le_one (fun p h => pos (mem_sdiff.mp h).1)
      intro p h
      have hp := (mem_sdiff.mp h).1
      have hq : p∉Q := fun mq => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨hp,mq⟩)
      exact (div_le_one posc).mpr (boost_antitone hr ((cover p hp).resolve_left hq))
    calc _ ≤ 1*(∏p∈T∩Q,f p) := mul_le_mul_of_nonneg_right tail l
         _ ≤ _ := by
           rw [one_mul]
           exact prod_le_prod_of_subset_of_one_le inter_subset_right
             (fun _ h => pos (mem_inter.mp h).1) (fun _ h _ => big h)
  have eq : (∏p∈T,boost p)=(∏p∈T,f p)*c^T.card := by
    rw [show (∏p∈T,f p)=(∏p∈T,boost p)/c^T.card by simp only [f,prod_div_distrib,prod_const]]
    exact (div_mul_cancel₀ _ (pow_ne_zero _ posc.ne')).symm
  rw [eq]
  exact mul_le_mul whole (pow_le_pow_right₀ ic hc) (by positivity)
    (prod_nonneg (fun _ hp => zero_le_one.trans (big hp)))



theorem seven_all {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 5≤p)
    (hc : T.card≤7)  : baseline*(∏p∈T,boost p)<(2:ℚ)*32/33*81/82 := by
  let Q : Finset ℕ := {5,7,11,13,17,19}
  have b := capped Q 23 (by decide) (by norm_num [boost]) hc
    (fun p hp => (by have t := (pr p hp).2; omega)) (by
      intro p hp
      by_cases h : 23≤p
      · exact Or.inr h
      · left
        have ⟨prime,lo⟩ := pr p hp
        interval_cases p <;> norm_num [Q] at *
    ) (by
      intro p hp
      simp only [Q,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [boost])
  have pos : 0≤baseline := by norm_num [baseline]
  exact (mul_le_mul_of_nonneg_left b pos).trans_lt (by norm_num [baseline,Q,boost])

theorem seven_without_five {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 5≤p)
    (hc : T.card≤7) (h5 : 5∉T) : baseline*(∏p∈T,boost p)<96/55 := by
  let Q : Finset ℕ := {7,11,13,17,19,23}
  have b := capped Q 29 (by decide) (by norm_num [boost]) hc
    (fun p hp => (by have t := (pr p hp).2; omega)) (by
      intro p hp
      by_cases h : 29≤p
      · exact Or.inr h
      · left
        have ⟨prime,lo⟩ := pr p hp
        interval_cases p <;> norm_num [Q] at *
        contradiction
    ) (by
      intro p hp
      simp only [Q,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [boost])
  have pos : 0≤baseline := by norm_num [baseline]
  exact (mul_le_mul_of_nonneg_left b pos).trans_lt (by norm_num [baseline,Q,boost])

theorem seven_residue {T : Finset ℕ} (pr : ∀p∈T,p.Prime ∧ 5≤p)
    (hc : T.card≤7) (res : ∀p∈T,p=5 ∨ p%3=1) : baseline*(∏p∈T,boost p)<96/55 := by
  let Q : Finset ℕ := {5,7,13,19,31,37}
  have b := capped Q 43 (by decide) (by norm_num [boost]) hc
    (fun p hp => (by have t := (pr p hp).2; omega)) (by
      intro p hp
      by_cases h : 43≤p
      · exact Or.inr h
      · left
        have ⟨prime,lo⟩ := pr p hp
        have z := res p hp
        interval_cases p <;> norm_num [Q] at *
    ) (by
      intro p hp
      simp only [Q,mem_insert,mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [boost])
  have pos : 0≤baseline := by norm_num [baseline]
  exact (mul_le_mul_of_nonneg_left b pos).trans_lt (by norm_num [baseline,Q,boost])

end FiveSimple
end

section
/- At least eight odd primes other than 3 must have exponent one. -/
namespace EightSimple
open Finset FiveSimple Erdos1052EvenThree

def tail (n : ℕ) := (n.primeFactors.erase 2).erase 3
def simple (n : ℕ) := (tail n).filter (fun p => n.factorization p=1)
def ratio (n : ℕ) := ∏p∈tail n,(1+((p:ℚ)^n.factorization p)⁻¹)

theorem upper (n : ℕ) : ratio n ≤ baseline*∏p∈simple n,boost p := by
  have pr := tail_prime_members n
  have b := PrimeSquareTail.head_tail_bound (P:=tail n)
    (fun p h => (pr p h).1) (fun p h => (pr p h).2.1)
  have sq : (∏p∈tail n,(1+((p:ℚ)^2)⁻¹))≤baseline := by
    simpa only [one_div,baseline] using b
  calc ratio n ≤ (∏p∈tail n,(1+((p:ℚ)^2)⁻¹))*∏p∈simple n,boost p := by
         simpa only [ratio,simple,tail,boost,one_div] using physical_ratio_square_simple_bound n
       _ ≤ _ := mul_le_mul_of_nonneg_right sq <| prod_nonneg fun _ _ => by unfold boost; positivity

theorem at_least_eight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (padicValNat 2 n)) (ha : 5≤padicValNat 2 n)
    (even : Even (n.factorization 3)) (he : 2≤n.factorization 3)
    (eqn : (1+((2:ℚ)^padicValNat 2 n)⁻¹)*(1+((3:ℚ)^n.factorization 3)⁻¹)*ratio n=2) :
    8≤(simple n).card := by
  by_contra! low
  have hc : (simple n).card≤7 := by omega
  have pr (p : ℕ) (h : p∈simple n) : p.Prime ∧ 5≤p := by
    have z := tail_prime_members n p (mem_filter.mp h).1
    exact ⟨z.1,z.2.1⟩
  have high := physical_tail_ratio_lower ha he eqn
  change (96:ℚ)/55≤ratio n at high
  have up := upper n
  have m5 : 5∈simple n := by
    by_contra absent
    exact (not_lt_of_ge high) (up.trans_lt (seven_without_five pr hc absent))
  have e2 : n.factorization 3=2 := by
    by_contra neq
    obtain ⟨k,hk⟩:=even
    have h4 : 4≤n.factorization 3 := by omega
    have b2 := inverse_power_antitone (p:=2) (by decide) ha
    have b3 := inverse_power_antitone (p:=3) (by decide) h4
    norm_num at b2 b3
    have prod := mul_le_mul b2 b3 (by positivity) (by positivity)
    have rat : 0≤ratio n := by unfold ratio; positivity
    have eq := mul_le_mul_of_nonneg_right prod rat
    rw [eqn] at eq
    norm_num at eq
    have q := up.trans_lt (seven_all pr hc)
    linarith only [eq,q]
  have pm5 := mem_filter.mp m5
  have base5 := mem_of_mem_erase (mem_of_mem_erase pm5.1)
  have r (p : ℕ) (h : p∈simple n) : p=5 ∨ p%3=1 := by
    have hm := mem_filter.mp h
    obtain ⟨ne3,hp'⟩:=mem_erase.mp hm.1
    obtain ⟨ne2,pm⟩:=mem_erase.mp hp'
    have v : p%3≠0 := by
      intro hz
      exact ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p h).1).mp (Nat.dvd_of_mod_eq_zero hz)).symm
    by_cases v2 : p%3=2
    · exact Or.inl (Erdos1052EvenThreeCharge.simple_residue_two_eq_five hn odd e2
        (Nat.dvd_of_mem_primeFactors base5) pm5.2 pm ne2 hm.2 v2)
    · right; omega
  exact (not_lt_of_ge high) (up.trans_lt (seven_residue pr hc r))

end EightSimple
end
