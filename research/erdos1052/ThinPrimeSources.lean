import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Thin repeated-prime support: weights, suppliers and residual mass

Research theorems for the canonical #41975 H3 family. The main physical exports
are `Erdos1052WeightedMass.physical_weighted_lower`, the source restrictions in
`Erdos1052OccupiedSources`, the million supplier floor in
`Erdos1052PhysicalSimpleFloor`, and
`Erdos1052PhysicalComplement.actual_unassigned_mass`.
The latter exhibits actual simple primes outside the ten fixed components and
outside the suppliers of {223,607,3967,16381}, with product exceeding 100001/100000.
These are necessary conditions; no uniform bound on the dyadic exponent or
solution of the original open step is claimed.

Canonical dependency pin: fb144ea4e897c4dc858aadd0be130d6fafe40a2e.
The analytic parent is @tinhnhatpham's #41975 and its registered ancestors.
The arithmetic simple-supplier classification credits @radmickey's #53168.
The Fermat factors are classical; their specific project overlaps and the
source-level mathematical attributions are retained in each component below.
The variable-base LTE argument follows the prior binary-seed argument #77407.

This single-file assembly preserves each checked component body after removing
its imports and converting repeated module docstrings to ordinary comments. The companion source map records exact input
hashes, ordering, canonical dependencies, and the assembled kernel audit.
-/

/- Component: SourceExponent -/

namespace Erdos1052SourceExponent

/-- If l-1 = s*m with m odd and l is odd prime, no exponent divisible by s
can produce -1 modulo l from a nonzero residue. -/
theorem exponent_not_dvd {l s m e : ℕ} [Fact l.Prime] [Fact (2 < l)]
    (hl : l-1 = s*m) (hm : Odd m) (x : ZMod l) (hx : x ≠ 0)
    (he : x^e = -1) : ¬s ∣ e := by
  rintro ⟨k,rfl⟩
  have hf := ZMod.pow_card_sub_one_eq_one hx
  have eq : x^(s*k*m) = 1 := by
    rw [show s*k*m = (l-1)*k by rw [hl]; ring, pow_mul, hf, one_pow]
  apply ZMod.neg_one_ne_one (n := l)
  calc
    (-1 : ZMod l) = (-1 : ZMod l)^m := hm.neg_one_pow.symm
    _ = (x^(s*k))^m := by rw [he]
    _ = 1 := by rwa [← pow_mul]

theorem prime_power_source {l s m x e : ℕ} (hp : l.Prime) (hl' : 2 < l)
    (hl : l-1 = s*m) (hm : Odd m) (he : 0 < e) (hd : l ∣ x^e+1) : ¬s ∣ e := by
  let : Fact l.Prime := ⟨hp⟩
  let : Fact (2 < l) := ⟨hl'⟩
  have hzero : ((x : ZMod l)^e+1) = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x^e+1) l).mpr hd
  have hx : (x : ZMod l) ≠ 0 := by
    intro hz
    simp [hz,ne_of_gt he] at hzero
  apply exponent_not_dvd hl hm (x : ZMod l) hx
  exact eq_neg_of_add_eq_zero_left hzero

theorem source_223 {x e : ℕ} (he : 0 < e) (h : 223 ∣ x^e+1) : ¬2 ∣ e :=
  prime_power_source (l := 223) (s := 2) (m := 111) (by norm_num) (by decide) (by decide) (by decide) he h

theorem source_607 {x e : ℕ} (he : 0 < e) (h : 607 ∣ x^e+1) : ¬2 ∣ e :=
  prime_power_source (l := 607) (s := 2) (m := 303) (by norm_num) (by decide) (by decide) (by decide) he h

theorem source_3967 {x e : ℕ} (he : 0 < e) (h : 3967 ∣ x^e+1) : ¬2 ∣ e :=
  prime_power_source (l := 3967) (s := 2) (m := 1983) (by norm_num) (by decide) (by decide) (by decide) he h

theorem source_16381 {x e : ℕ} (he : 0 < e) (h : 16381 ∣ x^e+1) : ¬4 ∣ e :=
  prime_power_source (l := 16381) (s := 4) (m := 4095) (by norm_num) (by decide) (by decide) (by decide) he h

end Erdos1052SourceExponent

/- Component: SourceOrder -/

/-
# Nonlinear source exponents

Local companion to the source-exponent restrictions for the #41975 H3 desk.
The argument uses Mathlib's multiplicative order in a prime residue field:
for an odd exponent, the order of the negative base divides the exponent.
Excluding the linear source makes this order nontrivial.  No source existence,
primality of the base, unitary-perfect hypothesis, or supplier distinctness is
assumed implicitly.  The concrete targets come from the canonical #41975
branch; these elementary order consequences are proved here from scratch.
-/

namespace Erdos1052SourceOrder

/-- A nonlinear odd-exponent source has an odd prime common to its exponent
and the multiplicative group order. -/
theorem nonlinear_prime_factor {l x e : ℕ} (hl : l.Prime) (he : Odd e)
    (hd : l ∣ x ^ e + 1) (hn : ¬ l ∣ x + 1) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ e ∧ q ∣ l - 1 := by
  let : Fact l.Prime := ⟨hl⟩
  have he0 : e ≠ 0 := by rintro rfl; norm_num at he
  have hzero : (x : ZMod l) ^ e + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x ^ e + 1) l).mpr hd
  have hx : (x : ZMod l) ≠ 0 := by
    intro h
    simp [h, he0] at hzero
  have hpow : (-(x : ZMod l)) ^ e = 1 := by
    rw [he.neg_pow, eq_neg_of_add_eq_zero_left hzero, neg_neg]
  have horder : orderOf (-(x : ZMod l)) ≠ 1 := by
    intro h
    have hneg := orderOf_eq_one_iff.mp h
    apply hn
    apply (ZMod.natCast_eq_zero_iff (x + 1) l).mp
    push_cast
    linear_combination -hneg
  let q := (orderOf (-(x : ZMod l))).minFac
  have hq : q.Prime := Nat.minFac_prime horder
  have hqe : q ∣ e := (Nat.minFac_dvd _).trans
    (orderOf_dvd_iff_pow_eq_one.mpr hpow)
  refine ⟨q, hq, ?_, hqe, ?_⟩
  · intro hq2
    exact he.not_two_dvd_nat (hq2 ▸ hqe)
  · exact (Nat.minFac_dvd _).trans (ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr hx))

/-- The common three-target pattern: the odd part of l-1 is 3r. -/
theorem nonlinear_two_factors {l r x e : ℕ} (hl : l.Prime) (hr : r.Prime)
    (hlr : l - 1 = 2 * (3 * r)) (he : Odd e)
    (hd : l ∣ x ^ e + 1) (hn : ¬ l ∣ x + 1) : 3 ∣ e ∨ r ∣ e := by
  obtain ⟨q, hq, hn2, hqe, hql⟩ := nonlinear_prime_factor hl he hd hn
  rw [hlr] at hql
  rcases hq.dvd_mul.mp hql with h2 | h3r
  · have : q = 2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h2 |>.resolve_left hq.ne_one
    exact (hn2 this).elim
  · rcases hq.dvd_mul.mp h3r with h3 | hqr
    · have : q = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h3 |>.resolve_left hq.ne_one
      exact Or.inl (this ▸ hqe)
    · have : q = r := (Nat.dvd_prime hr).mp hqr |>.resolve_left hq.ne_one
      exact Or.inr (this ▸ hqe)

theorem source_223_nonlinear {x e : ℕ} (he : 0 < e)
    (hd : 223 ∣ x ^ e + 1) (hn : ¬ 223 ∣ x + 1) : 3 ∣ e ∨ 37 ∣ e := by
  have ho : Odd e := Nat.not_even_iff_odd.mp fun h =>
    Erdos1052SourceExponent.source_223 he hd h.two_dvd
  exact nonlinear_two_factors (by norm_num) (by norm_num) (by decide) ho hd hn

theorem source_607_nonlinear {x e : ℕ} (he : 0 < e)
    (hd : 607 ∣ x ^ e + 1) (hn : ¬ 607 ∣ x + 1) : 3 ∣ e ∨ 101 ∣ e := by
  have ho : Odd e := Nat.not_even_iff_odd.mp fun h =>
    Erdos1052SourceExponent.source_607 he hd h.two_dvd
  exact nonlinear_two_factors (by norm_num) (by norm_num) (by decide) ho hd hn

theorem source_3967_nonlinear {x e : ℕ} (he : 0 < e)
    (hd : 3967 ∣ x ^ e + 1) (hn : ¬ 3967 ∣ x + 1) : 3 ∣ e ∨ 661 ∣ e := by
  have ho : Odd e := Nat.not_even_iff_odd.mp fun h =>
    Erdos1052SourceExponent.source_3967 he hd h.two_dvd
  exact nonlinear_two_factors (by norm_num) (by norm_num) (by decide) ho hd hn

theorem shared_nonlinear_exponent {x e : ℕ} (he : 0 < e) (he3 : ¬ 3 ∣ e)
    (h223 : 223 ∣ x ^ e + 1) (n223 : ¬ 223 ∣ x + 1)
    (h607 : 607 ∣ x ^ e + 1) (n607 : ¬ 607 ∣ x + 1)
    (h3967 : 3967 ∣ x ^ e + 1) (n3967 : ¬ 3967 ∣ x + 1) :
    37 * 101 * 661 ∣ e := by
  have h37 := (source_223_nonlinear he h223 n223).resolve_left he3
  have h101 := (source_607_nonlinear he h607 n607).resolve_left he3
  have h661 := (source_3967_nonlinear he h3967 n3967).resolve_left he3
  exact (show (37 * 101).Coprime 661 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime 37 101 by decide).mul_dvd_of_dvd_of_dvd h37 h101) h661

private theorem prime_divisor_16380 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2)
    (hd : q ∣ 16380) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 13 := by
  have hprod : q ∣ 2 * 2 * 3 * 3 * 5 * 7 * 13 := hd
  simp only [hq.dvd_mul, or_assoc] at hprod
  rcases hprod with h | h | h | h | h | h | h
  · exact (h2 ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h |>.resolve_left hq.ne_one)).elim
  · exact (h2 ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h |>.resolve_left hq.ne_one)).elim
  · exact Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h |>.resolve_left hq.ne_one)
  · exact Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h |>.resolve_left hq.ne_one)
  · exact Or.inr (Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h |>.resolve_left hq.ne_one))
  · exact Or.inr (Or.inr (Or.inl ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h |>.resolve_left hq.ne_one)))
  · exact Or.inr (Or.inr (Or.inr ((Nat.dvd_prime (by decide : Nat.Prime 13)).mp h |>.resolve_left hq.ne_one)))

theorem source_16381_odd_nonlinear {x e : ℕ} (he : Odd e)
    (hd : 16381 ∣ x ^ e + 1) (hn : ¬ 16381 ∣ x + 1) :
    3 ∣ e ∨ 5 ∣ e ∨ 7 ∣ e ∨ 13 ∣ e := by
  obtain ⟨q, hq, hn2, hqe, hql⟩ := nonlinear_prime_factor (by norm_num) he hd hn
  rcases prime_divisor_16380 hq hn2 hql with rfl | rfl | rfl | rfl
  · exact Or.inl hqe
  · exact Or.inr (Or.inl hqe)
  · exact Or.inr (Or.inr (Or.inl hqe))
  · exact Or.inr (Or.inr (Or.inr hqe))

/-- The additional quadratic escape is essential when the target is 5 mod 8.
Outside both low-degree sources, an odd factor of 4095 must divide e. -/
theorem source_16381_nonquadratic {x e : ℕ} (he : 0 < e)
    (hd : 16381 ∣ x ^ e + 1) (hn : ¬ 16381 ∣ x + 1)
    (hn2 : ¬ 16381 ∣ x ^ 2 + 1) :
    3 ∣ e ∨ 5 ∣ e ∨ 7 ∣ e ∨ 13 ∣ e := by
  rcases Nat.even_or_odd e with hev | hod
  · obtain ⟨k, hk⟩ := hev.two_dvd
    have hke : k ∣ e := by rw [hk]; exact dvd_mul_left _ _
    have hkodd : Odd k := Nat.not_even_iff_odd.mp fun h => by
      apply Erdos1052SourceExponent.source_16381 he hd
      obtain ⟨j, hj⟩ := h.two_dvd
      exact ⟨j, by rw [hk, hj]; ring⟩
    have hdk : 16381 ∣ (x ^ 2) ^ k + 1 := by simpa [← pow_mul, ← hk] using hd
    rcases source_16381_odd_nonlinear hkodd hdk hn2 with h | h | h | h
    · exact Or.inl (h.trans hke)
    · exact Or.inr (Or.inl (h.trans hke))
    · exact Or.inr (Or.inr (Or.inl (h.trans hke)))
    · exact Or.inr (Or.inr (Or.inr (h.trans hke)))
  · exact source_16381_odd_nonlinear hod hd hn

theorem source_16381_alternatives {x e : ℕ} (he : 0 < e)
    (hd : 16381 ∣ x ^ e + 1) :
    ¬ 4 ∣ e ∧ (16381 ∣ x + 1 ∨ 16381 ∣ x ^ 2 + 1 ∨
      3 ∣ e ∨ 5 ∣ e ∨ 7 ∣ e ∨ 13 ∣ e) := by
  refine ⟨Erdos1052SourceExponent.source_16381 he hd, ?_⟩
  by_cases h1 : 16381 ∣ x + 1
  · exact Or.inl h1
  by_cases h2 : 16381 ∣ x ^ 2 + 1
  · exact Or.inr (Or.inl h2)
  exact Or.inr (Or.inr (source_16381_nonquadratic he hd h1 h2))

end Erdos1052SourceOrder

/- Component: SourceLift -/

/-
# Exact transfer of a simple prime in a plus-one component

The same odd-prime LTE computation used for the binary seed in #77407
applies to the actual, variable source base. It separates the contribution
from the source exponent and from the base's Fermat quotient.
-/

namespace Erdos1052SourceLift

theorem source_valuation {p x a : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (hx : 1 < x) (ha : 0 < a) (hd : p ∣ x^a+1) :
    (x^a+1).factorization p =
      (x^(p-1)-1).factorization p + a.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hodd
  have hp2 : ¬p ∣ 2 := by
    intro h
    exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hpx : ¬p ∣ x := by
    intro hh
    have hh' : p ∣ x^a := hh.trans (dvd_pow_self x ha.ne')
    have h := Nat.dvd_sub hd hh'
    simp at h
    exact hp.ne_one h
  have hpbase (b : ℕ) : ¬p ∣ x^b := fun h => hpx (hp.dvd_of_dvd_pow h)
  have hpow : 1 < x^a := Nat.one_lt_pow ha.ne' hx
  have hpm : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  have h2a : 0 < 2*a := by omega
  have hdouble : x^(2*a)-1 = (x^a-1)*(x^a+1) := by
    rw [Nat.mul_comm 2 a, pow_mul]
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ x^a),
      Nat.sub_add_cancel (by nlinarith : 1 ≤ (x^a)^2)]
  have hnotminus : ¬p ∣ x^a-1 := by
    intro hm
    have hsub := Nat.dvd_sub hd hm
    have heq : (x^a+1)-(x^a-1) = 2 := by omega
    exact hp2 (heq ▸ hsub)
  have hdouble_dvd : p ∣ x^(2*a)-1 := by
    rw [hdouble]
    exact dvd_mul_of_dvd_right hd _
  have hfermat : p ∣ x^(p-1)-1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hp (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr hpx)))
  have hpm_not : ¬p ∣ p-1 := by
    intro h
    have := Nat.le_of_dvd hpm h
    omega
  have hfirst := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow h2a.ne' hx : 1 < x^(2*a))
    hdouble_dvd (hpbase (2*a)) hpm.ne'
  have hsecond := padicValNat.pow_sub_pow hpodd
    (Nat.one_lt_pow hpm.ne' hx : 1 < x^(p-1))
    hfermat (hpbase (p-1)) h2a.ne'
  have hsame : (x^(2*a))^(p-1) = (x^(p-1))^(2*a) := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm (2*a)]
  have hvalbase : padicValNat p (x^(2*a)-1) = padicValNat p (x^a+1) := by
    rw [hdouble, padicValNat.mul (by omega) (by omega),
      padicValNat.eq_zero_of_not_dvd hnotminus, zero_add]
  have hvalexp : padicValNat p (2*a) = padicValNat p a := by
    rw [padicValNat.mul (by norm_num) ha.ne', padicValNat.eq_zero_of_not_dvd hp2,
      zero_add]
  simp only [one_pow, padicValNat.eq_zero_of_not_dvd hpm_not, add_zero] at hfirst hsecond
  rw [hsame, hvalbase] at hfirst
  rw [hvalexp] at hsecond
  simpa only [Nat.factorization_def _ hp] using hfirst.symm.trans hsecond


theorem simple_source_restrictions {p x e : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hx : 1 < x) (he : 0 < e) (hd : p ∣ x^e+1) (hv : (x^e+1).factorization p = 1) :
    ¬p ∣ e ∧ ¬p^2 ∣ x^(p-1)-1 := by
  have h := source_valuation hp hodd hx he hd
  have hxp : 1 < x^(p-1) := Nat.one_lt_pow (Nat.sub_pos_of_lt hp.one_lt).ne' hx
  have hxe : x^(p-1)-1 ≠ 0 := by omega
  have hpx : ¬ p ∣ x := by
    intro hh
    have hz := Nat.dvd_sub hd (hh.trans (dvd_pow_self x he.ne'))
    simp at hz
    exact hp.ne_one hz
  have hf : p ∣ x^(p-1)-1 := Nat.dvd_of_mod_eq_zero
    (Nat.pow_card_sub_one_sub_one_mod_card hp (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr hpx)))
  have hpos := hp.factorization_pos_of_dvd hxe hf
  rw [hp.dvd_iff_one_le_factorization he.ne',hp.pow_dvd_iff_le_factorization hxe]
  omega

end Erdos1052SourceLift

/- Component: PhysicalSource -/

/- A simple odd divisor receives a single copy from a unique prime-power component. -/

namespace Erdos1052PhysicalSource
open Finset OMA.R_Erdos1052_erdos_1052_R1

theorem product_identity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (p^n.factorization p+1) = 2*n := by
  simpa only [Nat.add_comm 1] using
    (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2

theorem square_not_dvd_double {n l : ℕ} (hl : l.Prime) (h2 : l ≠ 2)
    (hs : ¬l^2 ∣ n) : ¬l^2 ∣ 2*n := by
  have hc : Nat.Coprime l 2 := (Nat.coprime_primes hl Nat.prime_two).mpr h2
  exact fun h => hs ((hc.pow_left 2).dvd_of_dvd_mul_left h)

theorem unique_supplier {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hl : l.Prime) (h2 : l ≠ 2) (hd : l ∣ n) (hs : ¬l^2 ∣ n) :
    ∃! p, p ∈ n.primeFactors ∧ l ∣ p^n.factorization p+1 := by
  let f := fun p => p^n.factorization p+1
  have hp : ∏ p ∈ n.primeFactors, f p = 2*n := product_identity hn
  have hex : l ∣ ∏ p ∈ n.primeFactors, f p := hp ▸ dvd_mul_of_dvd_right hd 2
  obtain ⟨p,pm,pl⟩ := (Prime.dvd_finsetProd_iff hl.prime f).mp hex
  refine ⟨p,⟨pm,pl⟩,?_⟩
  rintro q ⟨qm,ql⟩
  by_contra hqp
  have sub : ({p,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hh
    · exact pm
    · exact Finset.mem_singleton.mp hh ▸ qm
  have hpair := Finset.prod_dvd_prod_of_subset _ _ f sub
  rw [Finset.prod_pair (Ne.symm hqp), hp] at hpair
  exact square_not_dvd_double hl h2 hs ((by simpa [sq] using Nat.mul_dvd_mul pl ql :
    l^2 ∣ f p*f q).trans hpair)

theorem supplier_exact {n l p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hl : l.Prime) (h2 : l ≠ 2) (hs : ¬l^2 ∣ n) (hp : p ∈ n.primeFactors)
    (hd : l ∣ p^n.factorization p+1) : (p^n.factorization p+1).factorization l = 1 := by
  let v := p^n.factorization p+1
  have hv : v ≠ 0 := Nat.succ_ne_zero _
  have hp' : v ∣ 2*n := (product_identity hn) ▸
    Finset.dvd_prod_of_mem (fun k => k^n.factorization k+1) hp
  have hp0 := hl.factorization_pos_of_dvd hv hd
  have hp1 : ¬2 ≤ v.factorization l := fun h =>
    square_not_dvd_double hl h2 hs (((hl.pow_dvd_iff_le_factorization hv).mpr h).trans hp')
  change v.factorization l=1
  change 0 < v.factorization l at hp0
  omega

def targets : Finset ℕ := {223,607,3967,16381}

theorem target_spec {l : ℕ} (hl : l ∈ targets) :
    l.Prime ∧ 2 < l ∧ l < 25000 ∧
      (∀ x e : ℕ, 0 < e → l ∣ x^e+1 → ¬(if l=16381 then 4 else 2) ∣ e) := by
  simp only [targets, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num,by decide,by decide, fun _ _ => Erdos1052SourceExponent.source_223⟩
  · exact ⟨by norm_num,by decide,by decide, fun _ _ => Erdos1052SourceExponent.source_607⟩
  · exact ⟨by norm_num,by decide,by decide, fun _ _ => Erdos1052SourceExponent.source_3967⟩
  · exact ⟨by norm_num,by decide,by decide, fun _ _ => Erdos1052SourceExponent.source_16381⟩

/-- Each required target receives its single copy from one odd prime-power
component. The fourth target admits twice-odd exponents as well. -/
theorem actual_source {n l : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (hf : ∀ p ∈ S, 25000 ≤ p)
    (ha : 16 ∣ padicValNat 2 n) (hl : l ∈ targets) (hd : l ∣ n) :
    ∃! p, p ∈ n.primeFactors ∧ l ∣ p^n.factorization p+1 ∧ p ≠ 2 ∧ p ≠ l ∧
      (p^n.factorization p+1).factorization l = 1 ∧
      ¬(if l=16381 then 4 else 2) ∣ n.factorization p := by
  obtain ⟨lp,l2,lf,par⟩ := target_spec hl
  have ls : ¬l^2 ∣ n := fun hh => (Nat.not_le_of_gt lf) (hf l ((hS l).mpr ⟨lp,by omega,hh⟩))
  obtain ⟨p,⟨pm,pl⟩,hu⟩ := unique_supplier hn lp (by omega) hd ls
  have he := (Nat.prime_of_mem_primeFactors pm).factorization_pos_of_dvd hn.2.ne'
    (Nat.dvd_of_mem_primeFactors pm)
  have hpar := par p _ he pl
  have h2 : p ≠ 2 := by
    rintro rfl
    rw [Nat.factorization_def _ Nat.prime_two] at hpar
    split at hpar <;> exact hpar (dvd_trans (by decide) ha)
  have hpl : p ≠ l := by
    rintro rfl
    have h1 := Nat.dvd_sub pl (dvd_pow_self p he.ne')
    simp at h1
    omega
  refine ⟨p, ⟨pm,pl,h2,hpl,supplier_exact hn lp (by omega) ls pm pl,hpar⟩,?_⟩
  rintro q ⟨qm,ql,_⟩
  exact hu q ⟨qm,ql⟩

end Erdos1052PhysicalSource

/- Component: OccupiedSources -/

/-
# Odd-exponent suppliers avoid occupied simple recipients

The physical unique-supplier input is `Erdos1052PhysicalSource.unique_supplier`,
proved from the registered unitary product identity. The elementary odd-power
factorization transfers an occupied recipient's exclusion to the base q+1,
including when q is repeated. Earlier project sources `QSimpleSources.source_odd`
and `UnitaryParityBudget.simple_target_unique_source` establish the individual
parity/uniqueness mechanisms; this module packages the six occupied recipients
in the current #41975 branch, retaining all physical premises explicitly.
-/

namespace Erdos1052OccupiedSources

open Finset Erdos1052PhysicalSource
open scoped Classical

/-- A second source of an already occupied simple odd prime is impossible. -/
theorem supplier_avoids_occupied {n l r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hl : l.Prime) (hl2 : l ≠ 2) (hln : l ∣ n) (hls : ¬l^2 ∣ n)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r) (hq : q ∈ n.primeFactors)
    (hsource : l ∣ r^n.factorization r+1) : ¬l ∣ q^n.factorization q+1 := by
  obtain ⟨p, _, hu⟩ := unique_supplier hn hl hl2 hln hls
  intro hqsource
  exact hqr ((hu q ⟨hq,hqsource⟩).trans (hu r ⟨hr,hsource⟩).symm)

theorem odd_supplier_avoids_occupied {n l r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hl : l.Prime) (hl2 : l ≠ 2) (hln : l ∣ n) (hls : ¬l^2 ∣ n)
    (hr : r ∈ n.primeFactors) (hqr : q ≠ r) (hq : q ∈ n.primeFactors)
    (hsource : l ∣ r^n.factorization r+1) (he : Odd (n.factorization q)) :
    ¬l ∣ q+1 := by
  intro hd
  have hdvd : q+1 ∣ q^n.factorization q+1 := by
    simpa only [one_pow] using he.nat_add_dvd_pow_add_pow q 1
  exact supplier_avoids_occupied hn hl hl2 hln hls hr hqr hq hsource (hd.trans hdvd)

def occupiedPairs : Finset (ℕ × ℕ) :=
  {(3,5),(5,19),(7,223),(19,607),(31,3967),(8191,16381)}

def fixedCore : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,16381}

private theorem pair_spec {l s r : ℕ} (hl : l ∈ targets)
    (hpair : (s,r) ∈ occupiedPairs) :
    s.Prime ∧ s ≠ 2 ∧ s < 25000 ∧ s ∈ fixedCore ∧
    r.Prime ∧ r ≠ 2 ∧ r < 25000 ∧ r ∈ fixedCore ∧
    s ∣ r+1 ∧ ¬l ∣ r+1 := by
  simp only [occupiedPairs, mem_insert, mem_singleton, Prod.mk.injEq] at hpair
  rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [targets, mem_insert, mem_singleton] at hl <;>
    rcases hl with rfl | rfl | rfl | rfl <;> norm_num [fixedCore]

private theorem simple_below {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hf : ∀ p ∈ S, 25000 ≤ p) (hr : r.Prime) (hr2 : r ≠ 2)
    (hrn : r ∣ n) (hlt : r < 25000) : n.factorization r = 1 := by
  have hpos := hr.factorization_pos_of_dvd hn.2.ne' hrn
  have hnot : ¬ r^2 ∣ n := fun h => hlt.not_ge (hf r ((hS r).mpr ⟨hr,hr2,h⟩))
  have hupper : ¬2 ≤ n.factorization r := fun h =>
    hnot ((hr.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  omega

/-- All six occupied recipients constrain an odd-exponent source of any of the
four current targets, whether that source is simple or repeated. -/
theorem actual_odd_source_avoids {n q l : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hf : ∀ p ∈ S, 25000 ≤ p) (hcore : ∀ p ∈ fixedCore, p ∣ n)
    (hl : l ∈ targets) (hq : q ∈ n.primeFactors)
    (hfeed : l ∣ q^n.factorization q+1) (he : Odd (n.factorization q)) :
    ∀ s ∈ ({3,5,7,19,31,8191} : Finset ℕ), ¬s ∣ q+1 := by
  have hpairs (s r : ℕ) (hp : (s,r) ∈ occupiedPairs) : ¬s ∣ q+1 := by
    obtain ⟨sp,s2,slt,sm,rp,r2,rlt,rm,sr,lr⟩ := pair_spec hl hp
    have srn := hcore s sm
    have rrn := hcore r rm
    have rs := simple_below hn hS hf rp r2 rrn rlt
    have snsq : ¬s^2 ∣ n := fun h => slt.not_ge (hf s ((hS s).mpr ⟨sp,s2,h⟩))
    have rmem := Nat.mem_primeFactors.mpr ⟨rp,rrn,hn.2.ne'⟩
    have qne : q ≠ r := by
      rintro rfl
      exact lr (by simpa only [rs,pow_one] using hfeed)
    exact odd_supplier_avoids_occupied hn sp s2 srn snsq rmem qne hq
      (by simpa only [rs,pow_one] using sr) he
  intro s hs
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpairs 3 5 (by simp [occupiedPairs])
  · exact hpairs 5 19 (by simp [occupiedPairs])
  · exact hpairs 7 223 (by simp [occupiedPairs])
  · exact hpairs 19 607 (by simp [occupiedPairs])
  · exact hpairs 31 3967 (by simp [occupiedPairs])
  · exact hpairs 8191 16381 (by simp [occupiedPairs])

/-- In particular every such source is1mod3 and cannot be4mod5. -/
theorem actual_odd_source_residues {n q l : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hf : ∀ p ∈ S, 25000 ≤ p) (hcore : ∀ p ∈ fixedCore, p ∣ n)
    (hl : l ∈ targets) (hq : q ∈ n.primeFactors)
    (hfeed : l ∣ q^n.factorization q+1) (he : Odd (n.factorization q)) :
    q % 3 = 1 ∧ q % 5 ≠ 4 := by
  have hav := actual_odd_source_avoids hn hS hf hcore hl hq hfeed he
  have h3 := hav 3 (by simp)
  have h5 := hav 5 (by simp)
  have hq3 : q ≠ 3 := by
    rintro rfl
    have hs := simple_below hn hS hf (by norm_num : Nat.Prime 3) (by decide)
      (Nat.dvd_of_mem_primeFactors hq) (by decide)
    have hlarge := (target_spec hl).2.1
    have hlow : 223 ≤ l := by
      simp only [targets,mem_insert,mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> omega
    have hd : l ∣ 4 := by simpa only [hs,pow_one] using hfeed
    have := Nat.le_of_dvd (by decide : 0 < 4) hd
    omega
  have hqprime := Nat.prime_of_mem_primeFactors hq
  have hq3n : ¬3 ∣ q := fun h => hq3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqprime).mp h).symm
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at h3 h5
  rw [Nat.dvd_iff_mod_eq_zero] at hq3n
  have hmod3 := Nat.mod_lt q (by decide : 0 < 3)
  have hmod5 := Nat.mod_lt q (by decide : 0 < 5)
  omega

end Erdos1052OccupiedSources

/- Component: TwiceOddSources -/

/- The occupied simple factor5 distinguishes the even source profile for16381.
The statements retain the actual unitary-perfect and repeated-support premises. -/

namespace Erdos1052OccupiedSources

open Finset Erdos1052PhysicalSource
open scoped Classical

theorem five_dvd_twice_odd {q e : ℕ} (hq : q % 5 = 2 ∨ q % 5 = 3)
    (he : e % 4 = 2) : 5 ∣ q^e+1 := by
  have heq : e = 4*(e/4)+2 := by omega
  rw [heq, pow_add, pow_mul, Nat.dvd_iff_mod_eq_zero]
  rcases hq with hq | hq <;>
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hq]

/-- The simple source19 already spends the sole factor5. Therefore a supported
prime with exponent2mod4 has base1or4mod5. -/
theorem actual_twice_odd_mod_five {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hf : ∀ p ∈ S, 25000 ≤ p) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hq : q ∈ n.primeFactors) (he : n.factorization q % 4 = 2) :
    q % 5 = 1 ∨ q % 5 = 4 := by
  have h5sq : ¬5^2 ∣ n := fun h => by
    have := hf 5 ((hS 5).mpr ⟨by norm_num,by decide,h⟩)
    omega
  have h19sq : ¬19^2 ∣ n := fun h => by
    have := hf 19 ((hS 19).mpr ⟨by norm_num,by decide,h⟩)
    omega
  have exp_one (p : ℕ) (hp : p.Prime) (hpd : p ∣ n) (hps : ¬p^2 ∣ n) :
      n.factorization p = 1 := by
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hpd
    have hupper : ¬2 ≤ n.factorization p := fun h =>
      hps ((hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
    omega
  have e5 := exp_one 5 (by norm_num) h5 h5sq
  have e19 := exp_one 19 (by norm_num) h19 h19sq
  have q19 : q ≠ 19 := by rintro rfl; simp [e19] at he
  have q5 : q ≠ 5 := by rintro rfl; simp [e5] at he
  have hnot : ¬5 ∣ q^n.factorization q+1 :=
    supplier_avoids_occupied hn (by norm_num) (by decide) h5 h5sq
      (Nat.mem_primeFactors.mpr ⟨by norm_num,h19,hn.2.ne'⟩) q19 hq
      (by rw [e19]; norm_num)
  have hbad : ¬(q % 5 = 2 ∨ q % 5 = 3) := fun h => hnot (five_dvd_twice_odd h he)
  have hzero : q % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hz
    exact q5 ((Nat.prime_dvd_prime_iff_eq (by norm_num)
      (Nat.prime_of_mem_primeFactors hq)).mp hd).symm
  have := Nat.mod_lt q (by decide : 0 < 5)
  omega


/-- A source of16381 has two distinct residue profiles. The even profile cannot
be discarded: its exponent is2mod4 and its base is a square modulo5. -/
theorem source16381_residue_alternatives {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hf : ∀ p ∈ S, 25000 ≤ p) (hcore : ∀ p ∈ fixedCore, p ∣ n)
    (hq : q ∈ n.primeFactors) (hfeed : 16381 ∣ q^n.factorization q+1) :
    (Odd (n.factorization q) ∧ q % 3 = 1 ∧ q % 5 ≠ 4) ∨
    (n.factorization q % 4 = 2 ∧ (q % 5 = 1 ∨ q % 5 = 4)) := by
  rcases Nat.even_or_odd (n.factorization q) with hev | hod
  · have hepos := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have hn4 := Erdos1052SourceExponent.source_16381 hepos hfeed
    have he2 := hev.two_dvd
    rw [Nat.dvd_iff_mod_eq_zero] at hn4 he2
    have he4 : n.factorization q % 4 = 2 := by omega
    exact Or.inr ⟨he4, actual_twice_odd_mod_five hn hS hf
      (hcore 5 (by simp [fixedCore])) (hcore 19 (by simp [fixedCore])) hq he4⟩
  · exact Or.inl ⟨hod, actual_odd_source_residues hn hS hf hcore
      (by simp [targets]) hq hfeed hod⟩

end Erdos1052OccupiedSources

/- Component: SmallSimpleSupplier -/

/-
# A lower bound for simple suppliers of the four unoccupied recipients

The squarefree odd-part enumeration follows @radmickey's merged PR #53168
(`nine` and `classify`). This smaller certificate retains the requirement that
one of the four recipients is supplied, so the Mersenne prime 524287 is absent.
All statements are arithmetic; the unitary-perfect hypotheses are separate.
-/

namespace Erdos1052SmallSimpleSupplier

open Finset
open scoped BigOperators

private theorem small_certificate {q : ℕ} (hq : q.Prime)
    (hlo : 68378 ≤ q) (hhi : q < 1000000) (hq3 : q % 3 = 1)
    (i : Fin 20) {T : Finset ℕ} (hT : T ⊆ {223,607,3967,16381})
    (he : q+1 = 2^i.val * ∏ p ∈ T, p)
    (htarget : ∃ r ∈ ({223,607,3967,16381} : Finset ℕ), r ∣ q+1) :
    q = 126943 ∨ q = 131071 := by
  classical
  let L : List ℕ := [5,7,11,13,17,19,29,31,43,47,181,233]
  have sieve : ∀ j : Fin 20, ∀ U ∈ ({223,607,3967,16381} : Finset ℕ).powerset,
      let v := 2^j.val * (∏ p ∈ U, p)-1
      68378 ≤ v → v < 1000000 → v % 3 = 1 →
      (∃ r ∈ ({223,607,3967,16381} : Finset ℕ), r ∣ v+1) →
      L.all (fun p => v % p != 0) → v = 126943 ∨ v = 131071 := by
    decide +kernel
  have small : ∀ p ∈ L, 1 < p ∧ p < 68378 := by decide +kernel
  have hL : L.all (fun p => q % p != 0) := List.all_eq_true.mpr (by
    intro p hp
    simp only [bne_iff_ne]
    intro hm
    rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hm) with h | h <;>
      have := small p hp <;> omega)
  have heq : 2^i.val * (∏ p ∈ T, p)-1 = q := by omega
  simpa only [heq] using sieve i T (mem_powerset.mpr hT)
    (heq ▸ hlo) (heq ▸ hhi) (heq ▸ hq3) (heq ▸ htarget) (heq ▸ hL)

theorem small_target_supplier_bound {q : ℕ} (hq : q.Prime) (hlo : 68378 ≤ q)
    (hq3 : q % 3 = 1) (hne126 : q ≠ 126943) (hne131 : q ≠ 131071)
    (htarget : ∃ r ∈ ({223,607,3967,16381} : Finset ℕ), r ∣ q+1)
    (hsource : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q+1 →
      p ∈ ({223,607,3967,16381} : Finset ℕ) ∨ 25000 ≤ p)
    (hsq : ∀ p ∈ ({223,607,3967,16381} : Finset ℕ), ¬p^2 ∣ q+1) :
    1000000 ≤ q := by
  classical
  by_contra! hhi
  obtain ⟨r,hr,hrd⟩ := htarget
  have hrinfo : r.Prime ∧ 223 ≤ r ∧ r < 25000 := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> norm_num
  have allsmall (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ q+1) :
      p ∈ ({223,607,3967,16381} : Finset ℕ) := by
    rcases hsource p hp hp2 hd with h | h
    · exact h
    · have hne : r ≠ p := by omega
      have hcop := (Nat.coprime_primes hrinfo.1 hp).mpr hne
      have hmul : r*p ∣ q+1 := hcop.mul_dvd_of_dvd_of_dvd hrd hd
      have hle := Nat.le_of_dvd (Nat.succ_pos q) hmul
      have hlarge := Nat.mul_le_mul hrinfo.2.1 h
      omega
  obtain ⟨i,u,hodd,he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
  have hu : 0 < u := hodd.pos
  have hpow := Nat.le_mul_of_pos_right (2^i) hu
  have hi : i < 20 := by
    by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    omega
  have ud : u ∣ q+1 := ⟨2^i,he.trans (Nat.mul_comm ..)⟩
  have no2 : ¬2 ∣ u := fun h =>
    (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hT : u.primeFactors ⊆ {223,607,3967,16381} := by
    intro p hp
    have pd := Nat.dvd_of_mem_primeFactors hp
    exact allsmall p (Nat.prime_of_mem_primeFactors hp)
      (fun h => no2 (h ▸ pd)) (pd.trans ud)
  have square : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro p hp hd
    have pd : p ∣ u := (dvd_mul_right p p).trans hd
    have pm := allsmall p hp (fun h => no2 (h ▸ pd)) (pd.trans ud)
    exact hsq p pm (by simpa only [sq] using hd.trans ud))
  have hpure : q+1 = 2^i * ∏ p ∈ u.primeFactors, p := by
    simpa only [Nat.prod_primeFactors_of_squarefree square] using he
  exact (small_certificate hq hlo hhi hq3 ⟨i,hi⟩ hT hpure ⟨r,hr,hrd⟩).elim hne126 hne131

theorem small_target_supplier_bound300000 {q : ℕ} (hq : q.Prime) (hlo : 68378 ≤ q)
    (hq3 : q % 3 = 1) (hne126 : q ≠ 126943) (hne131 : q ≠ 131071)
    (htarget : ∃ r ∈ ({223,607,3967,16381} : Finset ℕ), r ∣ q+1)
    (hsource : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ q+1 →
      p ∈ ({223,607,3967,16381} : Finset ℕ) ∨ 25000 ≤ p)
    (hsq : ∀ p ∈ ({223,607,3967,16381} : Finset ℕ), ¬p^2 ∣ q+1) :
    300000 ≤ q :=
  le_trans (by decide) (small_target_supplier_bound hq hlo hq3 hne126 hne131 htarget hsource hsq)

end Erdos1052SmallSimpleSupplier

/- Component: AbundanceOutside -/

/- A quantitative lower bound for the contribution of the simple odd primes
outside the ten fixed components of the thin 16381 branch. -/

namespace Erdos1052AbundanceOutside
open Finset

def core : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,16381}

theorem normalized {m K K' : ℕ} {P : Finset ℕ}
    (hpos : ∀ p ∈ P, 0 < p) (hK0 : 0 < K)
    (E : (2^m+1)*K'*(∏ p ∈ P, (p+1)) = 2^(m+1)*K*(∏ p ∈ P, p)) :
    (1 + 1 / (2 : ℚ)^m) * ((K' : ℚ) / K) * (∏ p ∈ P, (1 + 1/(p:ℚ))) = 2 := by
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast := congrArg (Nat.cast : ℕ → ℚ) E
  push_cast at hcast
  have e : ∏ p ∈ P, (1+1/(p:ℚ)) = (∏ p ∈ P, ((p:ℚ)+1)) / ∏ p ∈ P, (p:ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0:ℚ)<p := by exact_mod_cast hpos p hp
    field_simp
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

/-- Four or fewer extra simple primes of size at least 300000 cannot supply
the missing abundance. -/
theorem extra_small_or_many {m K K' : ℕ} {P : Finset ℕ}
    (hpos : ∀ p ∈ P, 0 < p) (hK0 : 0 < K)
    (E : (2^m+1)*K'*(∏ p ∈ P, (p+1)) = 2^(m+1)*K*(∏ p ∈ P, p))
    (hKrat : (K':ℚ)/K ≤ 1+1/(125000*5000)) (hm : 48 ≤ m) (hc : core ⊆ P) :
    (∃ p ∈ P \ core, p < 300000) ∨ 5 ≤ (P \ core).card := by
  by_contra! h
  obtain ⟨hlarge,hfew⟩ := h
  have hratio := normalized hpos hK0 E
  have hr : (∏ p ∈ P\core, (1+1/(p:ℚ))) ≤ (1+1/300000 : ℚ)^4 := by
    calc
      _ ≤ ∏ _p ∈ P\core, (1+1/300000 : ℚ) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro p hp
        have hp' : (300000:ℚ) ≤ p := by exact_mod_cast hlarge p hp
        linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<300000) hp']
      _ = (1+1/300000 : ℚ)^(P\core).card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^48 := by
    have hpow : (2:ℚ)^48 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
    linarith [one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^48) hpow]
  rw [← Finset.prod_sdiff hc] at hratio
  have hleft := mul_le_mul ht hKrat (by positivity) (by positivity)
  have hco : (0:ℚ) ≤ ∏ p ∈ core, (1+1/(p:ℚ)) := prod_nonneg (fun _ _ => by positivity)
  have hk := mul_le_mul hleft (mul_le_mul_of_nonneg_right hr hco)
    (mul_nonneg (prod_nonneg (fun _ _ => by positivity)) hco) (by positivity)
  rw [hratio] at hk
  norm_num [core,Finset.prod_insert] at hk

end Erdos1052AbundanceOutside

/- Component: PhysicalSimpleFloor -/

/-
# Actual simple suppliers outside the fixed core are at least one million

This physical adapter combines the occupied-recipient argument with
`Erdos1052SmallSimpleSupplier.small_target_supplier_bound`. The latter's finite
odd-part classification credits @radmickey's merged PR #53168. The unitary
product and unique-supplier identities are supplied by `PhysicalSource`.
No restriction on the dyadic exponent is used in this adapter.
-/

namespace Erdos1052PhysicalSimpleFloor

open Finset Erdos1052PhysicalSource Erdos1052OccupiedSources
open scoped Classical

/-- A simple prime outside the fixed core that supplies one of the four targets
must be at least one million, under the actual physical gap hypotheses. -/
theorem simple_target_supplier_floor {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hf : ∀ p ∈ S, 25000 ≤ p)
    (hfixed : ∀ p ∈ Erdos1052AbundanceOutside.core, p ∣ n)
    (h126 : 126943 ∣ n → 126943^2 ∣ n)
    (h131 : 131071 ∣ n → 131071^2 ∣ n)
    (hgap : ∀ p, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 →
      p = 2 ∨ p ∈ Erdos1052AbundanceOutside.core)
    (hq : q ∈ n.primeFactors) (he : n.factorization q = 1)
    (hqcore : q ∉ Erdos1052AbundanceOutside.core)
    (htarget : ∃ l ∈ targets, l ∣ q+1) : 1000000 ≤ q := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hqs : ¬q^2 ∣ n := by
    intro h
    have := (hqp.pow_dvd_iff_le_factorization hn.2.ne').mp h
    omega
  obtain ⟨l,hl,hld⟩ := htarget
  have hlf : 223 ≤ l := by
    simp only [targets,mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> omega
  have hq2 : q ≠ 2 := by
    intro h
    have := Nat.le_of_dvd (Nat.succ_pos q) hld
    omega
  have hlo : 68378 ≤ q := by
    by_contra! h
    exact (hgap q hqp hqd hqs h).elim hq2 hqcore
  have hfeed : l ∣ q^n.factorization q+1 := by simpa only [he,pow_one] using hld
  have hodd : Odd (n.factorization q) := by rw [he]; decide
  have hfixed' : ∀ p ∈ fixedCore, p ∣ n := hfixed
  have hav := actual_odd_source_avoids hn hS hf hfixed' hl hq hfeed hodd
  have hmod := (actual_odd_source_residues hn hS hf hfixed' hl hq hfeed hodd).1
  have hcomponent : q+1 ∣ 2*n := by
    have hdiv := Finset.dvd_prod_of_mem (fun p => p^n.factorization p+1) hq
    rw [product_identity hn] at hdiv
    simpa only [he,pow_one] using hdiv
  have hsource (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ q+1) :
      p ∈ ({223,607,3967,16381} : Finset ℕ) ∨ 25000 ≤ p := by
    by_cases hlarge : 25000 ≤ p
    · exact Or.inr hlarge
    have hpn : p ∣ n := ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).dvd_of_dvd_mul_left
      (hd.trans hcomponent)
    have hps : ¬p^2 ∣ n := fun hh => hlarge (hf p ((hS p).mpr ⟨hp,hp2,hh⟩))
    have hpc := (hgap p hp hpn hps (by omega)).resolve_left hp2
    have hnot : p ∉ ({3,5,7,19,31,8191} : Finset ℕ) := fun hm => hav p hm hd
    simp only [Erdos1052AbundanceOutside.core,mem_insert,mem_singleton] at hpc
    simp only [mem_insert,mem_singleton] at hnot ⊢
    tauto
  have hsquare (p : ℕ) (hp : p ∈ ({223,607,3967,16381} : Finset ℕ)) :
      ¬p^2 ∣ q+1 := by
    have hpt : p ∈ targets := hp
    obtain ⟨hpprime,hptwo,hpfloor,_⟩ := target_spec hpt
    have hps : ¬p^2 ∣ n := fun hh => hpfloor.not_ge
      (hf p ((hS p).mpr ⟨hpprime,by omega,hh⟩))
    exact fun hh => square_not_dvd_double hpprime (by omega) hps (hh.trans hcomponent)
  have hn126 : q ≠ 126943 := by
    intro h
    subst q
    exact hqs (h126 hqd)
  have hn131 : q ≠ 131071 := by
    intro h
    subst q
    exact hqs (h131 hqd)
  exact Erdos1052SmallSimpleSupplier.small_target_supplier_bound hqp hlo hmod
    hn126 hn131 ⟨l,hl,hld⟩ hsource hsquare

end Erdos1052PhysicalSimpleFloor

/- Component: UnassignedMass -/

/- Bounds for the simple components outside the four prescribed receivers. -/

namespace Erdos1052UnassignedMass
open Finset Erdos1052AbundanceOutside Erdos1052PhysicalSource

def feeds (p : ℕ) : Prop := ∃ l ∈ targets, l ∣ p+1

theorem feeding_card {n : ℕ} {X : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hX : ∀ p ∈ X, p ∈ n.primeFactors ∧ n.factorization p=1 ∧ feeds p)
    (ht : ∀ l ∈ targets, l ∣ n ∧ ¬ l^2 ∣ n) : X.card ≤ 4 := by
  classical
  let witness := fun p (hp : p∈X) => (hX p hp).2.2.choose
  let g := fun p => if hp : p∈X then witness p hp else 0
  have hg (p) (hp : p∈X) : g p ∈ targets ∧ g p ∣ p^n.factorization p+1 := by
    simp only [g,dif_pos hp,(hX p hp).2.1,pow_one]
    exact (hX p hp).2.2.choose_spec
  have hinj : (X : Set ℕ).InjOn g := by
    intro p hp q hq hpq
    have h1 := hg p hp
    have h2 := hg q hq
    rw [←hpq] at h2
    obtain ⟨lp,l2,_⟩ := target_spec h1.1
    obtain ⟨_,_,hu⟩ := unique_supplier hn lp (by omega) (ht _ h1.1).1 (ht _ h1.1).2
    exact (hu p ⟨(hX p hp).1,h1.2⟩).trans (hu q ⟨(hX q hq).1,h2.2⟩).symm
  have bound : X.card ≤ targets.card := card_le_card_of_injOn g (fun p hp => (hg p hp).1) hinj
  exact bound.trans (by decide)

/-- Even after all four possible large suppliers have been included, the
remaining simple components must contribute more than one part in 100000. -/
theorem complementary_mass {P X : Finset ℕ} {m K K' : ℕ}
    (hpos : ∀ p ∈ P, 0 < p) (hK0 : 0 < K)
    (E : (2^m+1)*K'*(∏ p ∈ P, (p+1)) = 2^(m+1)*K*(∏ p ∈ P, p))
    (hKrat : (K':ℚ)/K ≤ 1+1/(125000*5000)) (hm : 48 ≤ m) (hc : core ⊆ P)
    (hX : X ⊆ P\core) (hcard : X.card ≤ 4) (hlarge : ∀ p ∈ X, 1000000 ≤ p) :
    (100001/100000 : ℚ) < ∏ q ∈ (P\core)\X, (1+1/(q:ℚ)) := by
  by_contra! hf
  have hXrat : (∏ p ∈ X, (1+1/(p:ℚ))) ≤ (1+1/1000000 : ℚ)^4 := by
    calc
      _ ≤ ∏ _p ∈ X, (1+1/1000000 : ℚ) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro p hp
        have hu : (1000000:ℚ) ≤ p := by exact_mod_cast hlarge p hp
        linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1000000) hu]
      _ = (1+1/1000000 : ℚ)^X.card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hcard
  have hm' : (2:ℚ)^48 ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  have ht : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^48 := by
    linarith [one_div_le_one_div_of_le (by positivity : (0:ℚ)<2^48) hm']
  have hr := normalized hpos hK0 E
  rw [← Finset.prod_sdiff hc,← Finset.prod_sdiff hX] at hr
  have nn (s : Finset ℕ) : (0:ℚ) ≤ ∏ p ∈ s, (1+1/(p:ℚ)) := Finset.prod_nonneg fun _ _ => by positivity
  have hleft := mul_le_mul ht hKrat (by positivity) (by positivity)
  have hup := mul_le_mul hleft
    (mul_le_mul_of_nonneg_right (mul_le_mul hf hXrat (nn _) (by norm_num)) (nn core))
    (mul_nonneg (mul_nonneg (nn _) (nn _)) (nn core)) (by positivity)
  rw [hr] at hup
  norm_num [core,Finset.prod_insert] at hup

end Erdos1052UnassignedMass

/- Component: WeightedMass -/

/-
# Reciprocal mass by residues of the repeated primes

The smooth-leaf estimate of #41975 uses coefficient four for the residue-one
leaves. The other prime leaves have coefficient two. Retaining the actual
residue of each prime gives a restriction on the distribution of reciprocal
mass throughout the repeated-prime set. The composite-leaf tail and the
physical abundance contradiction come from the canonical parent.
-/

namespace Erdos1052WeightedMass
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.Erdos1052C21

theorem weighted_smooth_le {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 25000 ≤ z)
    (hY5 : ∏ z ∈ N, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      (2 / 3 * (75000 / 74996) : ℚ) * (∑ z ∈ N, ((if z % 3 = 1 then 2 else 1 : ℚ) / (z : ℚ))) +
      4 / 3 * (75000 / 74996) * (1 / 300000000) := by
  have hUge : ∀ u ∈ U, 25000 ≤ u := fun u hu' => by
    obtain ⟨h0, h1, hr⟩ := hU u hu'
    have hmem := hr _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have := (hN _ hmem).2
    have := Nat.minFac_le (Nat.pos_of_ne_zero h0)
    omega
  have hprod : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 + 1 / 24999 :=
    prod_recip_25000 (fun z hz => (hN z hz).2) hY5
  set Uin := U.filter (fun u => u ∈ N)
  set Uout := U.filter (fun u => u ∉ N)
  have hdisj : Disjoint N Uout := Finset.disjoint_left.mpr fun z hzN hzU =>
    (Finset.mem_filter.mp hzU).2 hzN
  have h1NU : 1 ∉ N ∪ Uout := by
    intro h1
    rcases Finset.mem_union.mp h1 with h1N | h1U
    · have := (hN 1 h1N).2; omega
    · exact (hU 1 (Finset.mem_filter.mp h1U).1).2.1 rfl
  have hsmooth_NU : 1 + ∑ z ∈ N, (1 / (z : ℚ)) + ∑ u ∈ Uout, (1 / (u : ℚ)) ≤
      ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
    have hs := smooth_recip N (fun z hz => (hN z hz).1) (insert 1 (N ∪ Uout)) (fun u hu' => by
      rcases Finset.mem_insert.mp hu' with rfl | hu'
      · exact ⟨one_ne_zero, fun r hr hd => absurd (Nat.le_of_dvd one_pos hd) (by
          have := hr.two_le; omega)⟩
      · rcases Finset.mem_union.mp hu' with huN | huU
        · exact ⟨(hN u huN).1.ne_zero, fun r hr hd => by
            rwa [(Nat.prime_dvd_prime_iff_eq hr (hN u huN).1).mp hd]⟩
        · exact ⟨(hU u (Finset.mem_filter.mp huU).1).1, (hU u (Finset.mem_filter.mp huU).1).2.2⟩)
    rw [Finset.sum_insert h1NU, Finset.sum_union hdisj] at hs
    simp only [Nat.cast_one, div_one] at hs
    linarith
  have hprod_eq : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) = ∏ z ∈ N, (1 + 1 / ((z : ℚ) - 1)) := by
    refine Finset.prod_congr rfl fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  set s : ℚ := ∑ z ∈ N, (1 / ((z : ℚ) - 1))
  have ha_nn : ∀ z ∈ N, (0 : ℚ) ≤ 1 / ((z : ℚ) - 1) := fun z hz => by
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    exact div_nonneg zero_le_one (by linarith)
  have hs_nn : 0 ≤ s := Finset.sum_nonneg ha_nn
  have hs_le : s ≤ 1 / 24999 := by
    have hlow := one_add_sum_le_prod N (fun z => 1 / ((z : ℚ) - 1)) ha_nn
    rw [← hprod_eq] at hlow
    linarith
  have hprod_up : ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) ≤ 1 / (1 - s) := by
    rw [hprod_eq]
    exact prod_one_add_le_inv_one_sub N (fun z => 1 / ((z : ℚ) - 1)) ha_nn (by linarith)
  have hdiff : s - ∑ z ∈ N, (1 / (z : ℚ)) ≤ s / 25000 := by
    have hsub : s - ∑ z ∈ N, (1 / (z : ℚ)) = ∑ z ∈ N, (1 / ((z : ℚ) - 1) - 1 / (z : ℚ)) := by
      rw [Finset.sum_sub_distrib]
    rw [hsub, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_le_sum fun z hz => ?_
    have hz' : (25000 : ℚ) ≤ z := by exact_mod_cast (hN z hz).2
    have e : 1 / ((z : ℚ) - 1) - 1 / (z : ℚ) = 1 / ((z : ℚ) - 1) * (1 / (z : ℚ)) := by
      have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
      have hz0 : (z : ℚ) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    have h1 : 1 / (z : ℚ) ≤ (25000 : ℚ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hz'
    exact mul_le_mul_of_nonneg_left h1 (ha_nn z hz)
  have hUout_sum : ∑ u ∈ Uout, (1 / (u : ℚ)) ≤ 1 / 300000000 := by
    have hinv : 1 / (1 - s) - 1 - s = s * s / (1 - s) := by
      have hs1 : (1 : ℚ) - s ≠ 0 := by linarith
      field_simp; ring
    have hss : s * s / (1 - s) ≤ (1 / 24999) * (1 / 24999) / (1 - 1 / 24999) := by
      have hnum : s * s ≤ (1 / 24999) * (1 / 24999) :=
        mul_le_mul hs_le hs_le hs_nn (by norm_num)
      have hden : 1 - (1 : ℚ) / 24999 ≤ 1 - s := by linarith
      exact div_le_div₀ (by positivity) hnum (by norm_num) hden
    have hcomb : ∑ u ∈ Uout, (1 / (u : ℚ)) ≤ s * s / (1 - s) + s / 25000 := by linarith
    linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not U (fun u => u ∈ N)
    (fun u => if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2))
  have hout_part : ∑ u ∈ Uout, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (75000 / 74996) * (1 / 300000000) := by
    have hle : ∑ u ∈ Uout, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        ∑ u ∈ Uout, 4 / 3 * (75000 / 74996) * (1 / (u : ℚ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have h := xw_le (c := 25000) (by norm_num) (hUge u (Finset.mem_filter.mp hu).1)
      norm_num at h ⊢
      exact h
    rw [← Finset.mul_sum] at hle
    have := mul_le_mul_of_nonneg_left hUout_sum (by norm_num : (0 : ℚ) ≤ 4 / 3 * (75000 / 74996))
    linarith

  have hin_part : ∑ u ∈ Uin, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      (2 / 3 * (75000 / 74996) : ℚ) * (∑ z ∈ N, ((if z % 3 = 1 then 2 else 1 : ℚ) / (z : ℚ))) := by
    have hsub : Uin ⊆ N := fun u hu => (Finset.mem_filter.mp hu).2
    have hle : ∑ u ∈ Uin, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        ∑ u ∈ Uin, (2 / 3 * (75000 / 74996) : ℚ) * ((if u % 3 = 1 then 2 else 1 : ℚ) / (u : ℚ)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      have huc : (25000 : ℚ) ≤ u := by exact_mod_cast (hN u (hsub hu)).2
      have hpos : (0 : ℚ) < u := by linarith
      by_cases hr : u % 3 = 1
      · simp only [if_pos hr]
        rw [div_le_iff₀ (by linarith : (0:ℚ) < 3*(u:ℚ)-4)]
        field_simp
        linarith
      · simp only [if_neg hr]
        rw [div_le_iff₀ (by linarith : (0:ℚ) < 3*(u:ℚ)-2)]
        field_simp
        linarith
    rw [← Finset.mul_sum] at hle
    apply hle.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro a _ _
    split <;> positivity
  linarith

theorem physical_weighted_lower {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h48 : 48 ≤ padicValNat 2 n)
    (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000) (hge : ∀ z ∈ S, 25000 ≤ z)
    (h8191 : 8191 ∣ n) (h16381 : 16381 ∣ n) (hn19 : ¬ 19423 ∣ n)
    (hgap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 68378 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) (h126 : 126943 ∣ n → 126943^2 ∣ n) (h131 : 131071 ∣ n → 131071^2 ∣ n) :
    (12637658 / 1000000000000 : ℚ) < ∑ z ∈ S, ((if z % 3 = 1 then 2 else 1 : ℚ) / (z : ℚ)) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (125000 * 5000) := hKr0.trans (kk_bound_25000 hge hthin)
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => absurd (hge q hx) (not_le.mpr hlt)⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m8191 := mem 8191 (by norm_num) h8191 (by norm_num) (by norm_num)
  have m16 := mem 16381 (by norm_num) h16381 (by norm_num) (by norm_num)
  have n19423 : 19423 ∉ P := fun hx => hn19 ((hmem 19423).mp hx).2.2.1
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := fun q hq hlt => by
    obtain ⟨hqp, hq2, hqn, hqS⟩ := (hmem q).mp hq
    have hnsq : ¬ q ^ 2 ∣ n := fun hsq => hqS ((hS q).mpr ⟨hqp, hq2, hsq⟩)
    rcases hgap q hqp hqn hnsq (lt_trans hlt (by norm_num)) with
      e | e | e | e | e | e | e | e | e | e | e
    · exact absurd e hq2
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr e)))
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
    · exact absurd (e ▸ hlt) (by norm_num)
  have absent {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) (hqs : q ∣ n → q^2 ∣ n) :
      q ∉ P := by
    intro hq
    obtain ⟨_,_,hd,hs⟩ := (hmem q).mp hq
    exact hs ((hS q).mpr ⟨hqp,hq2,hqs hd⟩)
  by_contra! hf
  apply node_16381_H3 hP hNS hK hKr hKK1 hNb hge _ E h48 T3 T5 hs
    m3 m5 m7 m19 m31 m223 m607 m3967 m8191 m16 n19423
    (absent (by norm_num) (by decide) h126) (absent (by norm_num) (by decide) h131)
  intro U hU
  have hh := weighted_smooth_le (fun z hz => ⟨(hNS z hz).1,hge z hz⟩) hthin U hU
  linarith

end Erdos1052WeightedMass

/- Component: WeightedConsequences -/

/-
# Consequences of the weighted reciprocal budget in the thin 8191/16381 branch

These are finite rational inequalities only. The physical weighted lower bound
and the admissibility upper bound are supplied separately by the caller.
The latter is the analytic estimate of @tinhnhatpham, canonical PR #41975.
-/

namespace Erdos1052WeightedConsequences

open scoped BigOperators

theorem weighted_decomposition (S : Finset ℕ) :
    (∑ z ∈ S, (if z % 3 = 1 then 2 else 1 : ℚ) / z) +
      (∑ z ∈ S.filter (fun z => z % 3 ≠ 1), (1 : ℚ) / z) =
      2 * ∑ z ∈ S, (1 : ℚ) / z := by
  classical
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z % 3 = 1 <;> simp [hz] <;> ring

/-- The exact budget for the mass in the non-1 residue class. -/
theorem mass_tradeoff {S : Finset ℕ}
    (hlower : (12637658 / 1000000000000 : ℚ) <
      ∑ z ∈ S, (if z % 3 = 1 then 2 else 1 : ℚ) / z)
    (hadm : ((S.card : ℚ) + 3) * (∑ z ∈ S, (1 : ℚ) / z) ≤ 4 / 2097) :
    ((S.card : ℚ) + 3) * ((12637658 / 1000000000000 : ℚ) +
      ∑ z ∈ S.filter (fun z => z % 3 ≠ 1), (1 : ℚ) / z) < 8 / 2097 := by
  have hd := weighted_decomposition S
  have hp : (0 : ℚ) < (S.card : ℚ) + 3 := by positivity
  have hm : (12637658 / 1000000000000 : ℚ) +
      (∑ z ∈ S.filter (fun z => z % 3 ≠ 1), (1 : ℚ) / z) <
      2 * ∑ z ∈ S, (1 : ℚ) / z := by linarith
  have hh := mul_lt_mul_of_pos_left hm hp
  nlinarith

theorem all_nonone_card_le147 {S : Finset ℕ}
    (hlower : (12637658 / 1000000000000 : ℚ) <
      ∑ z ∈ S, (if z % 3 = 1 then 2 else 1 : ℚ) / z)
    (hadm : ((S.card : ℚ) + 3) * (∑ z ∈ S, (1 : ℚ) / z) ≤ 4 / 2097)
    (hclass : ∀ z ∈ S, z % 3 ≠ 1) : S.card ≤ 147 := by
  have hw : (∑ z ∈ S, (if z % 3 = 1 then 2 else 1 : ℚ) / z) =
      ∑ z ∈ S, (1 : ℚ) / z :=
    Finset.sum_congr rfl (fun z hz => by simp [hclass z hz])
  rw [hw] at hlower
  by_contra! hc
  have hcard : (151 : ℚ) ≤ (S.card : ℚ) + 3 := by exact_mod_cast (show 151 ≤ S.card + 3 by omega)
  nlinarith

theorem half_nonone_card_le223 {S : Finset ℕ}
    (hlower : (12637658 / 1000000000000 : ℚ) <
      ∑ z ∈ S, (if z % 3 = 1 then 2 else 1 : ℚ) / z)
    (hadm : ((S.card : ℚ) + 3) * (∑ z ∈ S, (1 : ℚ) / z) ≤ 4 / 2097)
    (hhalf : (∑ z ∈ S, (1 : ℚ) / z) ≤
      2 * ∑ z ∈ S.filter (fun z => z % 3 ≠ 1), (1 : ℚ) / z) :
    S.card ≤ 223 := by
  have hd := weighted_decomposition S
  have hlo : (2 * 12637658 / (3 * 1000000000000) : ℚ) <
      ∑ z ∈ S, (1 : ℚ) / z := by linarith
  by_contra! hc
  have hcard : (227 : ℚ) ≤ (S.card : ℚ) + 3 := by exact_mod_cast (show 227 ≤ S.card + 3 by omega)
  nlinarith

theorem card298_nonone_gt27267668 {S : Finset ℕ}
    (hlower : (12637658 / 1000000000000 : ℚ) <
      ∑ z ∈ S, (if z % 3 = 1 then 2 else 1 : ℚ) / z)
    (hadm : ((S.card : ℚ) + 3) * (∑ z ∈ S, (1 : ℚ) / z) ≤ 4 / 2097)
    (hpos : ∀ z ∈ S, 0 < z) (hcard : S.card = 298)
    {z : ℕ} (hz : z ∈ S) (hclass : z % 3 ≠ 1) : 27267668 < z := by
  have hm := mass_tradeoff hlower hadm
  rw [hcard] at hm
  have hterm : (1 : ℚ) / z ≤
      ∑ z ∈ S.filter (fun z => z % 3 ≠ 1), (1 : ℚ) / z :=
    Finset.single_le_sum (f := fun x : ℕ => (1 : ℚ) / x)
      (fun x _ => by positivity) (Finset.mem_filter.mpr ⟨hz, hclass⟩)
  have hzq : (0 : ℚ) < z := by exact_mod_cast hpos z hz
  by_contra! hzle
  have hzleq : (z : ℚ) ≤ 27267668 := by exact_mod_cast hzle
  have hrecip : (1 / 27267668 : ℚ) ≤ 1 / (z : ℚ) :=
    one_div_le_one_div_of_le hzq hzleq
  norm_num only [Nat.cast_ofNat] at hm
  linarith

end Erdos1052WeightedConsequences

/- Component: PhysicalComplement -/

/- Lower abundance contributed by the actual simple primes outside the ten
fixed primes and outside the suppliers of the four remaining small targets. -/

namespace Erdos1052PhysicalComplement
open Finset Erdos1052UnassignedMass Erdos1052PhysicalSource Erdos1052AbundanceOutside
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19

theorem actual_unassigned_mass {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hf : ∀ p ∈ S, 25000 ≤ p)
    (hfixed : ∀ p ∈ core, p ∣ n)
    (h126 : 126943 ∣ n → 126943^2 ∣ n) (h131 : 131071 ∣ n → 131071^2 ∣ n)
    (hgap : ∀ p, p.Prime → p ∣ n → ¬p^2 ∣ n → p < 68378 → p = 2 ∨ p ∈ core)
    (hthin : ∏ z ∈ S, (1+5/(z:ℚ)) ≤ 5001/5000) (hm : 48 ≤ padicValNat 2 n) :
    ∃ W : Finset ℕ, (∀ q ∈ W, q ∈ n.primeFactors ∧ n.factorization q=1 ∧
      68378 ≤ q ∧ q ∉ core ∧ ∀ l ∈ targets, ¬ l ∣ q+1) ∧
      (100001/100000 : ℚ) < ∏ q ∈ W, (1+1/(q:ℚ)) := by
  classical
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by norm_num) hm)
  obtain ⟨K,K',P,hP,hK,_,hKr,E,hmem⟩ := setup7 hn hS h2
  have hK0 : 0 < K := by
    by_contra! hh
    have hzero : K=0 := by omega
    have := hf 2 (hK 2 Nat.prime_two (by simp [hzero]))
    omega
  have hrat := hKr.trans (kk_bound_25000 hf hthin)
  have cs : ∀ p ∈ core, p.Prime ∧ p ≠ 2 ∧ p < 25000 := by
    intro p hp
    simp only [core,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have hc : core ⊆ P := by
    intro q hq
    obtain ⟨qp,q2,qt⟩ := cs q hq
    exact (hmem q).mpr ⟨qp,q2,hfixed q hq,fun hs => qt.not_ge (hf q hs)⟩
  have qs {q : ℕ} (hq : q ∈ P) : q ∈ n.primeFactors ∧ n.factorization q=1 := by
    obtain ⟨qp,q2,qn,qS⟩ := (hmem q).mp hq
    have qpos := qp.factorization_pos_of_dvd hn.2.ne' qn
    have qle : ¬2 ≤ n.factorization q := fun h =>
      qS ((hS q).mpr ⟨qp,q2,(qp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    exact ⟨Nat.mem_primeFactors.mpr ⟨qp,qn,hn.2.ne'⟩,by omega⟩
  have tcore : targets ⊆ core := by decide +kernel
  have ts : ∀ l ∈ targets, l ∣ n ∧ ¬ l^2 ∣ n := by
    intro l hl
    obtain ⟨lp,l2,lt⟩ := cs l (tcore hl)
    exact ⟨hfixed l (tcore hl), fun hs => lt.not_ge (hf l ((hS l).mpr ⟨lp,l2,hs⟩))⟩
  let X := (P\core).filter feeds
  have hxc : X.card ≤ 4 := by
    apply feeding_card hn _ ts
    intro p hp
    obtain ⟨hm,hf'⟩ := mem_filter.mp hp
    exact ⟨(qs (mem_sdiff.mp hm).1).1,(qs (mem_sdiff.mp hm).1).2,hf'⟩
  have hxf : ∀ p ∈ X, 1000000 ≤ p := by
    intro p hp
    obtain ⟨hm,hf'⟩ := mem_filter.mp hp
    obtain ⟨hm,hc'⟩ := mem_sdiff.mp hm
    exact Erdos1052PhysicalSimpleFloor.simple_target_supplier_floor hn hS hf hfixed h126 h131
      hgap (qs hm).1 (qs hm).2 hc' hf'
  refine ⟨(P\core)\X,?_,complementary_mass (fun p hp => (hP p hp).1.pos) hK0 E hrat hm
    hc (filter_subset _ _) hxc hxf⟩
  intro q hq
  obtain ⟨hpc,hx⟩ := mem_sdiff.mp hq
  obtain ⟨hp,hc'⟩ := mem_sdiff.mp hpc
  obtain ⟨qp,q2,qn,qS⟩ := (hmem q).mp hp
  obtain ⟨qm,qe⟩ := qs hp
  have hlow : 68378 ≤ q := by
    by_contra! small
    exact (hgap q qp qn (fun hs => qS ((hS q).mpr ⟨qp,q2,hs⟩)) small).elim q2 hc'
  exact ⟨qm,qe,hlow,hc',fun l hl hd => hx (mem_filter.mpr ⟨hpc,⟨l,hl,hd⟩⟩)⟩

end Erdos1052PhysicalComplement

/- Component: FermatSeedCases -/

/-
# Small residue-two Fermat factors and their exponent classes

These are classical numerical factors, not new factor discoveries.  The local
exact sieve checks all primes p < 27267669 and levels 4 through 22; completeness
of that finite search is recorded separately in fermat-seed-sieve.json.
This Lean file certifies each retained factor and a general residue-class lift.

Prior project overlap: @cbastean's #47139 uses the Fermat seed mechanism and
the factors 65537/114689; #78204 explicitly certifies 114689 at level 12.
Canonical #48008's seven_blocks also uses 114689 and 26017793.  No proof body
from those sources is copied here.  Each displayed power is checked by a chain
of modular squarings, so no enormous Fermat integer is expanded.
-/

namespace Erdos1052FermatSeedCases

theorem square_step {b n p r s : ℕ} (h : b ^ n % p = r)
    (hs : r * r % p = s) : b ^ (2 * n) % p = s := by
  rw [show 2 * n = n + n by omega, pow_add, Nat.mul_mod, h]
  exact hs

theorem dvd_from_remainder {b p : ℕ} (hp : 0 < p)
    (h : b % p = p - 1) : p ∣ b + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  have hm : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  calc
    (b + 1) % p = (p - 1 + 1 % p) % p := by rw [Nat.add_mod, h]
    _ = (p - 1 + 1) % p := by symm; rw [Nat.add_mod, hm]
    _ = 0 := by rw [Nat.sub_add_cancel hp, Nat.mod_self]

/-- Any odd multiple of a certified half-period has the same plus-one divisor.
No primality assumption is needed for this lifting step. -/
theorem seed_of_residue {p h a : ℕ} (hd : p ∣ 2 ^ h + 1)
    (ha : a % (2 * h) = h) : p ∣ 2 ^ a + 1 := by
  have he : a = h * (2 * (a / (2 * h)) + 1) := by
    calc
      a = a % (2 * h) + (2 * h) * (a / (2 * h)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [ha]; ring
  rw [he, pow_mul]
  exact hd.trans (by simpa only [one_pow] using
    (show Odd (2 * (a / (2 * h)) + 1) from ⟨_, rfl⟩).nat_add_dvd_pow_add_pow (2 ^ h) 1)

theorem factor_4_65537 : Nat.Prime 65537 ∧ 65537 % 3 = 2 ∧ 65537 ∣ 2 ^ 16 + 1 := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h0 : 2 ^ 1 % 65537 = 2 := by decide
  have h1 : 2 ^ 2 % 65537 = 4 := by
    have hh := square_step (b := 2) (n := 1) (p := 65537) (r := 2) (s := 4) h0 (by decide)
    rw [show 2 * 1 = 2 by decide] at hh
    exact hh
  have h2 : 2 ^ 4 % 65537 = 16 := by
    have hh := square_step (b := 2) (n := 2) (p := 65537) (r := 4) (s := 16) h1 (by decide)
    rw [show 2 * 2 = 4 by decide] at hh
    exact hh
  have h3 : 2 ^ 8 % 65537 = 256 := by
    have hh := square_step (b := 2) (n := 4) (p := 65537) (r := 16) (s := 256) h2 (by decide)
    rw [show 2 * 4 = 8 by decide] at hh
    exact hh
  have h4 : 2 ^ 16 % 65537 = 65536 := by
    have hh := square_step (b := 2) (n := 8) (p := 65537) (r := 256) (s := 65536) h3 (by decide)
    rw [show 2 * 8 = 16 by decide] at hh
    exact hh
  exact dvd_from_remainder (b := 2 ^ 16) (p := 65537) (by decide) h4

theorem factor_5_641 : Nat.Prime 641 ∧ 641 % 3 = 2 ∧ 641 ∣ 2 ^ 32 + 1 := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h0 : 2 ^ 1 % 641 = 2 := by decide
  have h1 : 2 ^ 2 % 641 = 4 := by
    have hh := square_step (b := 2) (n := 1) (p := 641) (r := 2) (s := 4) h0 (by decide)
    rw [show 2 * 1 = 2 by decide] at hh
    exact hh
  have h2 : 2 ^ 4 % 641 = 16 := by
    have hh := square_step (b := 2) (n := 2) (p := 641) (r := 4) (s := 16) h1 (by decide)
    rw [show 2 * 2 = 4 by decide] at hh
    exact hh
  have h3 : 2 ^ 8 % 641 = 256 := by
    have hh := square_step (b := 2) (n := 4) (p := 641) (r := 16) (s := 256) h2 (by decide)
    rw [show 2 * 4 = 8 by decide] at hh
    exact hh
  have h4 : 2 ^ 16 % 641 = 154 := by
    have hh := square_step (b := 2) (n := 8) (p := 641) (r := 256) (s := 154) h3 (by decide)
    rw [show 2 * 8 = 16 by decide] at hh
    exact hh
  have h5 : 2 ^ 32 % 641 = 640 := by
    have hh := square_step (b := 2) (n := 16) (p := 641) (r := 154) (s := 640) h4 (by decide)
    rw [show 2 * 16 = 32 by decide] at hh
    exact hh
  exact dvd_from_remainder (b := 2 ^ 32) (p := 641) (by decide) h5

theorem factor_9_2424833 : Nat.Prime 2424833 ∧ 2424833 % 3 = 2 ∧ 2424833 ∣ 2 ^ 512 + 1 := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h0 : 2 ^ 1 % 2424833 = 2 := by decide
  have h1 : 2 ^ 2 % 2424833 = 4 := by
    have hh := square_step (b := 2) (n := 1) (p := 2424833) (r := 2) (s := 4) h0 (by decide)
    rw [show 2 * 1 = 2 by decide] at hh
    exact hh
  have h2 : 2 ^ 4 % 2424833 = 16 := by
    have hh := square_step (b := 2) (n := 2) (p := 2424833) (r := 4) (s := 16) h1 (by decide)
    rw [show 2 * 2 = 4 by decide] at hh
    exact hh
  have h3 : 2 ^ 8 % 2424833 = 256 := by
    have hh := square_step (b := 2) (n := 4) (p := 2424833) (r := 16) (s := 256) h2 (by decide)
    rw [show 2 * 4 = 8 by decide] at hh
    exact hh
  have h4 : 2 ^ 16 % 2424833 = 65536 := by
    have hh := square_step (b := 2) (n := 8) (p := 2424833) (r := 256) (s := 65536) h3 (by decide)
    rw [show 2 * 8 = 16 by decide] at hh
    exact hh
  have h5 : 2 ^ 32 % 2424833 = 588053 := by
    have hh := square_step (b := 2) (n := 16) (p := 2424833) (r := 65536) (s := 588053) h4 (by decide)
    rw [show 2 * 16 = 32 by decide] at hh
    exact hh
  have h6 : 2 ^ 64 % 2424833 = 896679 := by
    have hh := square_step (b := 2) (n := 32) (p := 2424833) (r := 588053) (s := 896679) h5 (by decide)
    rw [show 2 * 32 = 64 by decide] at hh
    exact hh
  have h7 : 2 ^ 128 % 2424833 = 2253235 := by
    have hh := square_step (b := 2) (n := 64) (p := 2424833) (r := 896679) (s := 2253235) h6 (by decide)
    rw [show 2 * 64 = 128 by decide] at hh
    exact hh
  have h8 : 2 ^ 256 % 2424833 = 1126485 := by
    have hh := square_step (b := 2) (n := 128) (p := 2424833) (r := 2253235) (s := 1126485) h7 (by decide)
    rw [show 2 * 128 = 256 by decide] at hh
    exact hh
  have h9 : 2 ^ 512 % 2424833 = 2424832 := by
    have hh := square_step (b := 2) (n := 256) (p := 2424833) (r := 1126485) (s := 2424832) h8 (by decide)
    rw [show 2 * 256 = 512 by decide] at hh
    exact hh
  exact dvd_from_remainder (b := 2 ^ 512) (p := 2424833) (by decide) h9

theorem factor_11_974849 : Nat.Prime 974849 ∧ 974849 % 3 = 2 ∧ 974849 ∣ 2 ^ 2048 + 1 := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h0 : 2 ^ 1 % 974849 = 2 := by decide
  have h1 : 2 ^ 2 % 974849 = 4 := by
    have hh := square_step (b := 2) (n := 1) (p := 974849) (r := 2) (s := 4) h0 (by decide)
    rw [show 2 * 1 = 2 by decide] at hh
    exact hh
  have h2 : 2 ^ 4 % 974849 = 16 := by
    have hh := square_step (b := 2) (n := 2) (p := 974849) (r := 4) (s := 16) h1 (by decide)
    rw [show 2 * 2 = 4 by decide] at hh
    exact hh
  have h3 : 2 ^ 8 % 974849 = 256 := by
    have hh := square_step (b := 2) (n := 4) (p := 974849) (r := 16) (s := 256) h2 (by decide)
    rw [show 2 * 4 = 8 by decide] at hh
    exact hh
  have h4 : 2 ^ 16 % 974849 = 65536 := by
    have hh := square_step (b := 2) (n := 8) (p := 974849) (r := 256) (s := 65536) h3 (by decide)
    rw [show 2 * 8 = 16 by decide] at hh
    exact hh
  have h5 : 2 ^ 32 % 974849 = 757451 := by
    have hh := square_step (b := 2) (n := 16) (p := 974849) (r := 65536) (s := 757451) h4 (by decide)
    rw [show 2 * 16 = 32 by decide] at hh
    exact hh
  have h6 : 2 ^ 64 % 974849 = 236035 := by
    have hh := square_step (b := 2) (n := 32) (p := 974849) (r := 757451) (s := 236035) h5 (by decide)
    rw [show 2 * 32 = 64 by decide] at hh
    exact hh
  have h7 : 2 ^ 128 % 974849 = 875724 := by
    have hh := square_step (b := 2) (n := 64) (p := 974849) (r := 236035) (s := 875724) h6 (by decide)
    rw [show 2 * 64 = 128 by decide] at hh
    exact hh
  have h8 : 2 ^ 256 % 974849 = 262554 := by
    have hh := square_step (b := 2) (n := 128) (p := 974849) (r := 875724) (s := 262554) h7 (by decide)
    rw [show 2 * 128 = 256 by decide] at hh
    exact hh
  have h9 : 2 ^ 512 % 974849 = 105579 := by
    have hh := square_step (b := 2) (n := 256) (p := 974849) (r := 262554) (s := 105579) h8 (by decide)
    rw [show 2 * 256 = 512 by decide] at hh
    exact hh
  have h10 : 2 ^ 1024 % 974849 = 501775 := by
    have hh := square_step (b := 2) (n := 512) (p := 974849) (r := 105579) (s := 501775) h9 (by decide)
    rw [show 2 * 512 = 1024 by decide] at hh
    exact hh
  have h11 : 2 ^ 2048 % 974849 = 974848 := by
    have hh := square_step (b := 2) (n := 1024) (p := 974849) (r := 501775) (s := 974848) h10 (by decide)
    rw [show 2 * 1024 = 2048 by decide] at hh
    exact hh
  exact dvd_from_remainder (b := 2 ^ 2048) (p := 974849) (by decide) h11

theorem factor_12_114689 : Nat.Prime 114689 ∧ 114689 % 3 = 2 ∧ 114689 ∣ 2 ^ 4096 + 1 := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h0 : 2 ^ 1 % 114689 = 2 := by decide
  have h1 : 2 ^ 2 % 114689 = 4 := by
    have hh := square_step (b := 2) (n := 1) (p := 114689) (r := 2) (s := 4) h0 (by decide)
    rw [show 2 * 1 = 2 by decide] at hh
    exact hh
  have h2 : 2 ^ 4 % 114689 = 16 := by
    have hh := square_step (b := 2) (n := 2) (p := 114689) (r := 4) (s := 16) h1 (by decide)
    rw [show 2 * 2 = 4 by decide] at hh
    exact hh
  have h3 : 2 ^ 8 % 114689 = 256 := by
    have hh := square_step (b := 2) (n := 4) (p := 114689) (r := 16) (s := 256) h2 (by decide)
    rw [show 2 * 4 = 8 by decide] at hh
    exact hh
  have h4 : 2 ^ 16 % 114689 = 65536 := by
    have hh := square_step (b := 2) (n := 8) (p := 114689) (r := 256) (s := 65536) h3 (by decide)
    rw [show 2 * 8 = 16 by decide] at hh
    exact hh
  have h5 : 2 ^ 32 % 114689 = 93624 := by
    have hh := square_step (b := 2) (n := 16) (p := 114689) (r := 65536) (s := 93624) h4 (by decide)
    rw [show 2 * 16 = 32 by decide] at hh
    exact hh
  have h6 : 2 ^ 64 % 114689 = 2484 := by
    have hh := square_step (b := 2) (n := 32) (p := 114689) (r := 93624) (s := 2484) h5 (by decide)
    rw [show 2 * 32 = 64 by decide] at hh
    exact hh
  have h7 : 2 ^ 128 % 114689 = 91739 := by
    have hh := square_step (b := 2) (n := 64) (p := 114689) (r := 2484) (s := 91739) h6 (by decide)
    rw [show 2 * 64 = 128 by decide] at hh
    exact hh
  have h8 : 2 ^ 256 % 114689 = 50612 := by
    have hh := square_step (b := 2) (n := 128) (p := 114689) (r := 91739) (s := 50612) h7 (by decide)
    rw [show 2 * 128 = 256 by decide] at hh
    exact hh
  have h9 : 2 ^ 512 % 114689 = 110418 := by
    have hh := square_step (b := 2) (n := 256) (p := 114689) (r := 50612) (s := 110418) h8 (by decide)
    rw [show 2 * 256 = 512 by decide] at hh
    exact hh
  have h10 : 2 ^ 1024 % 114689 = 5890 := by
    have hh := square_step (b := 2) (n := 512) (p := 114689) (r := 110418) (s := 5890) h9 (by decide)
    rw [show 2 * 512 = 1024 by decide] at hh
    exact hh
  have h11 : 2 ^ 2048 % 114689 = 56022 := by
    have hh := square_step (b := 2) (n := 1024) (p := 114689) (r := 5890) (s := 56022) h10 (by decide)
    rw [show 2 * 1024 = 2048 by decide] at hh
    exact hh
  have h12 : 2 ^ 4096 % 114689 = 114688 := by
    have hh := square_step (b := 2) (n := 2048) (p := 114689) (r := 56022) (s := 114688) h11 (by decide)
    rw [show 2 * 2048 = 4096 by decide] at hh
    exact hh
  exact dvd_from_remainder (b := 2 ^ 4096) (p := 114689) (by decide) h12

theorem factor_12_26017793 : Nat.Prime 26017793 ∧ 26017793 % 3 = 2 ∧ 26017793 ∣ 2 ^ 4096 + 1 := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h0 : 2 ^ 1 % 26017793 = 2 := by decide
  have h1 : 2 ^ 2 % 26017793 = 4 := by
    have hh := square_step (b := 2) (n := 1) (p := 26017793) (r := 2) (s := 4) h0 (by decide)
    rw [show 2 * 1 = 2 by decide] at hh
    exact hh
  have h2 : 2 ^ 4 % 26017793 = 16 := by
    have hh := square_step (b := 2) (n := 2) (p := 26017793) (r := 4) (s := 16) h1 (by decide)
    rw [show 2 * 2 = 4 by decide] at hh
    exact hh
  have h3 : 2 ^ 8 % 26017793 = 256 := by
    have hh := square_step (b := 2) (n := 4) (p := 26017793) (r := 16) (s := 256) h2 (by decide)
    rw [show 2 * 4 = 8 by decide] at hh
    exact hh
  have h4 : 2 ^ 16 % 26017793 = 65536 := by
    have hh := square_step (b := 2) (n := 8) (p := 26017793) (r := 256) (s := 65536) h3 (by decide)
    rw [show 2 * 8 = 16 by decide] at hh
    exact hh
  have h5 : 2 ^ 32 % 26017793 = 2031451 := by
    have hh := square_step (b := 2) (n := 16) (p := 26017793) (r := 65536) (s := 2031451) h4 (by decide)
    rw [show 2 * 16 = 32 by decide] at hh
    exact hh
  have h6 : 2 ^ 64 % 26017793 = 6946499 := by
    have hh := square_step (b := 2) (n := 32) (p := 26017793) (r := 2031451) (s := 6946499) h5 (by decide)
    rw [show 2 * 32 = 64 by decide] at hh
    exact hh
  have h7 : 2 ^ 128 % 26017793 = 605137 := by
    have hh := square_step (b := 2) (n := 64) (p := 26017793) (r := 6946499) (s := 605137) h6 (by decide)
    rw [show 2 * 64 = 128 by decide] at hh
    exact hh
  have h8 : 2 ^ 256 % 26017793 = 16370087 := by
    have hh := square_step (b := 2) (n := 128) (p := 26017793) (r := 605137) (s := 16370087) h7 (by decide)
    rw [show 2 * 128 = 256 by decide] at hh
    exact hh
  have h9 : 2 ^ 512 % 26017793 = 18907417 := by
    have hh := square_step (b := 2) (n := 256) (p := 26017793) (r := 16370087) (s := 18907417) h8 (by decide)
    rw [show 2 * 256 = 512 by decide] at hh
    exact hh
  have h10 : 2 ^ 1024 % 26017793 = 9735085 := by
    have hh := square_step (b := 2) (n := 512) (p := 26017793) (r := 18907417) (s := 9735085) h9 (by decide)
    rw [show 2 * 512 = 1024 by decide] at hh
    exact hh
  have h11 : 2 ^ 2048 % 26017793 = 13549078 := by
    have hh := square_step (b := 2) (n := 1024) (p := 26017793) (r := 9735085) (s := 13549078) h10 (by decide)
    rw [show 2 * 1024 = 2048 by decide] at hh
    exact hh
  have h12 : 2 ^ 4096 % 26017793 = 26017792 := by
    have hh := square_step (b := 2) (n := 2048) (p := 26017793) (r := 13549078) (s := 26017792) h11 (by decide)
    rw [show 2 * 2048 = 4096 by decide] at hh
    exact hh
  exact dvd_from_remainder (b := 2 ^ 4096) (p := 26017793) (by decide) h12

theorem factor_18_13631489 : Nat.Prime 13631489 ∧ 13631489 % 3 = 2 ∧ 13631489 ∣ 2 ^ 262144 + 1 := by
  refine ⟨by norm_num, by decide, ?_⟩
  have h0 : 2 ^ 1 % 13631489 = 2 := by decide
  have h1 : 2 ^ 2 % 13631489 = 4 := by
    have hh := square_step (b := 2) (n := 1) (p := 13631489) (r := 2) (s := 4) h0 (by decide)
    rw [show 2 * 1 = 2 by decide] at hh
    exact hh
  have h2 : 2 ^ 4 % 13631489 = 16 := by
    have hh := square_step (b := 2) (n := 2) (p := 13631489) (r := 4) (s := 16) h1 (by decide)
    rw [show 2 * 2 = 4 by decide] at hh
    exact hh
  have h3 : 2 ^ 8 % 13631489 = 256 := by
    have hh := square_step (b := 2) (n := 4) (p := 13631489) (r := 16) (s := 256) h2 (by decide)
    rw [show 2 * 4 = 8 by decide] at hh
    exact hh
  have h4 : 2 ^ 16 % 13631489 = 65536 := by
    have hh := square_step (b := 2) (n := 8) (p := 13631489) (r := 256) (s := 65536) h3 (by decide)
    rw [show 2 * 8 = 16 by decide] at hh
    exact hh
  have h5 : 2 ^ 32 % 13631489 = 1048261 := by
    have hh := square_step (b := 2) (n := 16) (p := 13631489) (r := 65536) (s := 1048261) h4 (by decide)
    rw [show 2 * 16 = 32 by decide] at hh
    exact hh
  have h6 : 2 ^ 64 % 13631489 = 3164342 := by
    have hh := square_step (b := 2) (n := 32) (p := 13631489) (r := 1048261) (s := 3164342) h5 (by decide)
    rw [show 2 * 32 = 64 by decide] at hh
    exact hh
  have h7 : 2 ^ 128 % 13631489 = 9153547 := by
    have hh := square_step (b := 2) (n := 64) (p := 13631489) (r := 3164342) (s := 9153547) h6 (by decide)
    rw [show 2 * 64 = 128 by decide] at hh
    exact hh
  have h8 : 2 ^ 256 % 13631489 = 3341897 := by
    have hh := square_step (b := 2) (n := 128) (p := 13631489) (r := 9153547) (s := 3341897) h7 (by decide)
    rw [show 2 * 128 = 256 by decide] at hh
    exact hh
  have h9 : 2 ^ 512 % 13631489 = 10252398 := by
    have hh := square_step (b := 2) (n := 256) (p := 13631489) (r := 3341897) (s := 10252398) h8 (by decide)
    rw [show 2 * 256 = 512 by decide] at hh
    exact hh
  have h10 : 2 ^ 1024 % 13631489 = 2803299 := by
    have hh := square_step (b := 2) (n := 512) (p := 13631489) (r := 10252398) (s := 2803299) h9 (by decide)
    rw [show 2 * 512 = 1024 by decide] at hh
    exact hh
  have h11 : 2 ^ 2048 % 13631489 = 32346 := by
    have hh := square_step (b := 2) (n := 1024) (p := 13631489) (r := 2803299) (s := 32346) h10 (by decide)
    rw [show 2 * 1024 = 2048 by decide] at hh
    exact hh
  have h12 : 2 ^ 4096 % 13631489 = 10270552 := by
    have hh := square_step (b := 2) (n := 2048) (p := 13631489) (r := 32346) (s := 10270552) h11 (by decide)
    rw [show 2 * 2048 = 4096 by decide] at hh
    exact hh
  have h13 : 2 ^ 8192 % 13631489 = 580251 := by
    have hh := square_step (b := 2) (n := 4096) (p := 13631489) (r := 10270552) (s := 580251) h12 (by decide)
    rw [show 2 * 4096 = 8192 by decide] at hh
    exact hh
  have h14 : 2 ^ 16384 % 13631489 = 7076190 := by
    have hh := square_step (b := 2) (n := 8192) (p := 13631489) (r := 580251) (s := 7076190) h13 (by decide)
    rw [show 2 * 8192 = 16384 by decide] at hh
    exact hh
  have h15 : 2 ^ 32768 % 13631489 = 11792823 := by
    have hh := square_step (b := 2) (n := 16384) (p := 13631489) (r := 7076190) (s := 11792823) h14 (by decide)
    rw [show 2 * 16384 = 32768 by decide] at hh
    exact hh
  have h16 : 2 ^ 65536 % 13631489 = 1598622 := by
    have hh := square_step (b := 2) (n := 32768) (p := 13631489) (r := 11792823) (s := 1598622) h15 (by decide)
    rw [show 2 * 32768 = 65536 by decide] at hh
    exact hh
  have h17 : 2 ^ 131072 % 13631489 = 1635631 := by
    have hh := square_step (b := 2) (n := 65536) (p := 13631489) (r := 1598622) (s := 1635631) h16 (by decide)
    rw [show 2 * 65536 = 131072 by decide] at hh
    exact hh
  have h18 : 2 ^ 262144 % 13631489 = 13631488 := by
    have hh := square_step (b := 2) (n := 131072) (p := 13631489) (r := 1635631) (s := 13631488) h17 (by decide)
    rw [show 2 * 131072 = 262144 by decide] at hh
    exact hh
  exact dvd_from_remainder (b := 2 ^ 262144) (p := 13631489) (by decide) h18

/-- Collected factor table.  The first coordinate is the half-period. -/
theorem certified_pairs {h p : ℕ}
    (hmem : (h, p) ∈ ({(16, 65537), (32, 641), (512, 2424833), (2048, 974849), (4096, 114689), (4096, 26017793), (262144, 13631489)} : Finset (ℕ × ℕ))) :
    p.Prime ∧ p % 3 = 2 ∧ p ∣ 2 ^ h + 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact factor_4_65537
  · exact factor_5_641
  · exact factor_9_2424833
  · exact factor_11_974849
  · exact factor_12_114689
  · exact factor_12_26017793
  · exact factor_18_13631489

theorem certified_seed_of_residue {h p a : ℕ}
    (hmem : (h, p) ∈ ({(16, 65537), (32, 641), (512, 2424833), (2048, 974849), (4096, 114689), (4096, 26017793), (262144, 13631489)} : Finset (ℕ × ℕ)))
    (ha : a % (2 * h) = h) : p.Prime ∧ p % 3 = 2 ∧ p ∣ 2 ^ a + 1 := by
  obtain ⟨hp, h3, hd⟩ := certified_pairs hmem
  exact ⟨hp, h3, seed_of_residue hd ha⟩

end Erdos1052FermatSeedCases
