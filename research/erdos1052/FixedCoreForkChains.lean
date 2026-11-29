import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1
import Mathlib

/-!
# A modular obstruction at a fixed-core fork in Erdős 1052

In the normalized family of PR #50812, let t be an odd prime of the fixed
core that divides q+1 at the fork. Put x_i = 2^i (q-1)+1. These are the
terms of a Cunningham chain of the second kind while they remain prime.
Since x_i is congruent to 1-2^(i+1) modulo t and x_i > t, the chain
must leave the simple-prime support before the multiplicative order of
2 modulo t is reached. At its first missing term, either the preceding
term divides the binary seed or the fixed odd unitary sum, or it has an
actual supplier w with 4*x_i ≤ 1+w.

If the fixed odd unitary sum is smaller than q and 2^(ord_t(2)-1) divides
the binary exponent, the larger supplier is forced. More generally, fix D and write the binary
exponent a = 2^s m with m ≤ D. Either an early larger supplier occurs
above q, or min(p,r) is bounded by the maximum of the fixed odd unitary
sum and 2^(2^c D)+1. The registered H2 bound for arbitrary chains and
exponents remains open.

The unitary normalization and unique supplier lemma are from @heavydawson
in PR #50812. @Denyven's PR #79056 proves a terminal-growth and residual-core
reduction. An earlier terminal and broken-link analysis appears in @Rexarrior's PR
#41984. The binary-order argument builds on PR #41552. For modular
obstructions to long Cunningham chains, see Douglas S. Stones, On prime
chains, arXiv:0908.2166. The application here uses the prime t supplied by
the original fork. With t = 3 and q outside the seed and fixed component,
the first supplier already satisfies 4*q ≤ 1+w. https://arxiv.org/abs/0908.2166
-/


namespace Erdos1052ForkChain

theorem forbidden_term {q t e : ℕ} (hq : 1 ≤ q) (htq : t ∣ 1+q)
    (he : 1 ≤ e) (hperiod : (2 : ZMod t)^e=1) :
    t ∣ 2^(e-1)*(q-1)+1 := by
  apply (ZMod.natCast_eq_zero_iff _ t).mp
  have hmod := (ZMod.natCast_eq_zero_iff (1+q) t).mpr htq
  rw [Nat.cast_add,Nat.cast_one] at hmod
  have hqmod : (q : ZMod t) = -1 := by linear_combination hmod
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hq,
    Nat.cast_one,hqmod]
  have hpow : (2 : ZMod t)^(e-1)*2 = 1 := by
    rw [← pow_succ,Nat.sub_add_cancel he,hperiod]
  linear_combination -hpow

theorem before_period {q t d e : ℕ} (ht : t.Prime) (hlt : t < q)
    (htq : t ∣ 1+q) (he : 1 ≤ e) (hperiod : (2 : ZMod t)^e=1)
    (hchain : ∀ i ≤ d, (2^i*(q-1)+1).Prime) : d+1 < e := by
  by_contra! hh
  have he' : e-1 ≤ d := by omega
  have ht2 := ht.two_le
  have hf := forbidden_term (by omega : 1≤q) htq he hperiod
  have eq := (Nat.prime_dvd_prime_iff_eq ht (hchain (e-1) he')).mp hf
  have low : q-1 ≤ 2^(e-1)*(q-1) := Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem fork_chain_bound {q t d : ℕ} (ht : t.Prime) (ht2 : 2 < t)
    (hlt : t < q) (htq : t ∣ 1+q)
    (hchain : ∀ i ≤ d, (2^i*(q-1)+1).Prime) :
    d+1 < orderOf (2 : ZMod t) ∧ d+2 ≤ t-1 := by
  let : Fact t.Prime := ⟨ht⟩
  have hn : (2 : ZMod t) ≠ 0 := by
    intro h
    have hd : t ∣ 2 := (ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  have hd := ZMod.orderOf_dvd_card_sub_one hn
  have hpos : 0<t-1 := by omega
  have ho := before_period ht hlt htq (Nat.pos_of_dvd_of_pos hd hpos)
    (pow_orderOf_eq_one (2 : ZMod t)) hchain
  exact ⟨ho,ho.trans_le (Nat.le_of_dvd hpos hd)⟩

end Erdos1052ForkChain

namespace Erdos1052SeedTerminals

theorem seed_root {y a : ℕ} (hd : y ∣ 2^a+1) : (2 : ZMod y)^a = -1 := by
  have h := (ZMod.natCast_eq_zero_iff (2^a+1) y).mpr hd
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at h
  exact eq_neg_of_add_eq_zero_left h

theorem not_seven {y a : ℕ} (hy : y.Prime) (hd : y ∣ 2^a+1) : y % 8 ≠ 7 := by
  intro h7
  let : Fact y.Prime := ⟨hy⟩
  have hs := (ZMod.exists_sq_eq_two_iff (p := y) (by omega)).mpr (Or.inr h7)
  obtain ⟨v,hv⟩ := hs
  have hn : IsSquare (-1 : ZMod y) := by
    refine ⟨v^a, ?_⟩
    rw [← seed_root hd,hv,mul_pow]
  have := (ZMod.exists_sq_eq_neg_one_iff (p := y)).mp hn
  omega

theorem even_seed {y a : ℕ} (hy : y.Prime) (hd : y ∣ 2^a+1) (ha : Even a) :
    y % 4 ≠ 3 := by
  let : Fact y.Prime := ⟨hy⟩
  rcases ha with ⟨b,hb⟩
  apply (ZMod.exists_sq_eq_neg_one_iff (p := y)).mp
  exact ⟨2^b,by rw [← seed_root hd,hb,pow_add]⟩

theorem successor_exponent {y a : ℕ} (hy : y.Prime) (hy2 : y ≠ 2) (hd : y ∣ 2^a+1) :
    (y+1).factorization 2 = 1 ∨ ((y+1).factorization 2 = 2 ∧ y%8=3 ∧ Odd a) := by
  have ho := (hy.odd_of_ne_two hy2)
  have h8 := not_seven hy hd
  have hp := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero y)
    (show 2 ∣ y+1 by rcases ho with ⟨i,hi⟩; omega)
  change 0 < (y+1).factorization 2 at hp
  by_cases h : (y+1).factorization 2 = 1
  · exact Or.inl h
  right
  have h2 : 2 ≤ (y+1).factorization 2 := by omega
  have hd4 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero y)).mpr h2
  have h3 : ¬ 3 ≤ (y+1).factorization 2 := by
    intro h3
    have hd8 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero y)).mpr h3
    norm_num at hd8
    omega
  norm_num at hd4
  refine ⟨by omega, by omega, ?_⟩
  rcases Nat.even_or_odd a with he | he
  · have := even_seed hy hd he
    omega
  · exact he

end Erdos1052SeedTerminals

namespace Erdos1052ForkSeedOrder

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

end Erdos1052ForkSeedOrder

namespace Erdos1052ForkSeedDepth

theorem seed_order_divisibility {a s y : ℕ} (hy : y.Prime) (hlarge : 2 < y)
    (hseed : y ∣ 2^a+1) (ha : 2^s ∣ a) :
    2^(s+1) ∣ y-1 := by
  obtain ⟨v,hv⟩ := ha
  apply Erdos1052ForkSeedOrder.power_two_order_dvd (x := (2 : ZMod y)^v) hy hlarge
  rw [← pow_mul,mul_comm v,← hv]
  exact Erdos1052SeedTerminals.seed_root hseed

theorem fork_pred_valuation {q d : ℕ} (h4 : q%4=3) :
    (2^d*(q-1)).factorization 2 = d+1 := by
  have hpred : q-1 ≠ 0 := by omega
  have h2 : 2 ∣ q-1 := by omega
  have hlo := Nat.prime_two.factorization_pos_of_dvd hpred h2
  have hhi : ¬2 ≤ (q-1).factorization 2 := by
    intro hh
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization hpred).mpr hh
    norm_num at hd
    omega
  have hval : (q-1).factorization 2=1 := by omega
  rw [Nat.factorization_mul (by positivity) hpred,Finsupp.add_apply,
    Nat.prime_two.factorization_pow,Finsupp.single_eq_same,hval]

theorem seed_chain_depth {q t d a s : ℕ} (ht : t.Prime) (ht2 : 2 < t)
    (hlt : t < q) (htq : t ∣ 1+q) (h4 : q%4=3)
    (hchain : ∀ i ≤ d, (2^i*(q-1)+1).Prime)
    (hseed : 2^d*(q-1)+1 ∣ 2^a+1) (ha : 2^s ∣ a) :
    s ≤ d ∧ d+1 < orderOf (2 : ZMod t) ∧ d+2 ≤ t-1 := by
  let z := 2^d*(q-1)
  have hz : q-1 ≤ z := Nat.le_mul_of_pos_left _ (by positivity)
  have zpos : 0 < z := by omega
  have hh := seed_order_divisibility (hchain d le_rfl) (show 2 < z+1 by omega) hseed ha
  have hd : 2^(s+1) ∣ z := by simpa [z] using hh
  have le := (Nat.prime_two.pow_dvd_iff_le_factorization zpos.ne').mp hd
  change s+1 ≤ (2^d*(q-1)).factorization 2 at le
  rw [fork_pred_valuation h4] at le
  exact ⟨by omega,Erdos1052ForkChain.fork_chain_bound ht ht2 hlt htq hchain⟩

end Erdos1052ForkSeedDepth

namespace Erdos1052ForkBreak

theorem first_break {S : Finset ℕ} {q u t : ℕ} (hq : q ∈ S)
    (hS : ∀ p ∈ S, p.Prime ∧ Odd p)
    (hstep : ∀ p ∈ S, ¬p∣u → ∃ w ∈ S, p∣1+w)
    (ht : t.Prime) (ht2 : 2 < t) (hlt : t < q) (htq : t ∣ 1+q) :
    ∃ i : ℕ, (∀ j ≤ i, 2^j*(q-1)+1 ∈ S) ∧
      i+1 < orderOf (2 : ZMod t) ∧ i+2 ≤ t-1 ∧
      (2^i*(q-1)+1 ∣ u ∨ ∃ w ∈ S, (2^i*(q-1)+1) ∣ 1+w ∧
        4*(2^i*(q-1)+1) ≤ 1+w) := by
  classical
  let f := fun i : ℕ => 2^i*(q-1)+1
  have f0 : f 0=q := by simp [f]; omega
  have step (i : ℕ) : 1+f (i+1) = 2*f i := by
    dsimp [f]
    rw [pow_succ]
    ring
  have some_missing : ∃ j, f j ∉ S := by
    by_contra! hall
    have hb := (Erdos1052ForkChain.fork_chain_bound (d := t-2) ht ht2 hlt htq
      (fun i _ => (hS _ (hall i)).1)).2
    omega
  let m := Nat.find some_missing
  have hm : f m ∉ S := Nat.find_spec some_missing
  have hm0 : m ≠ 0 := by
    intro h
    rw [h,f0] at hm
    exact hm hq
  let i := m-1
  have him : i+1=m := by dsimp [i]; omega
  have prefix_mem : ∀ j ≤ i, f j ∈ S := by
    intro j hj
    by_contra hn
    have hmin : m ≤ j := Nat.find_min' some_missing hn
    omega
  obtain ⟨hb,hbt⟩ := Erdos1052ForkChain.fork_chain_bound ht ht2 hlt htq
    (fun j hj => (hS _ (prefix_mem j hj)).1)
  refine ⟨i,prefix_mem,hb,hbt,?_⟩
  change f i ∣ u ∨ ∃ w ∈ S, f i ∣ 1+w ∧ 4*f i ≤ 1+w
  by_cases hterm : f i ∣ u
  · exact Or.inl hterm
  right
  obtain ⟨w,hw,hdiv⟩ := hstep _ (prefix_mem i le_rfl) hterm
  refine ⟨w,hw,hdiv,?_⟩
  obtain ⟨v,hv⟩ := hdiv
  have hs := step i
  rw [him] at hs
  have hne : v ≠ 2 := by
    intro h
    rw [h,mul_comm] at hv
    have eq : w=f m := by omega
    exact hm (eq ▸ hw)
  have hwodd := (hS w hw).2
  have heven : Even (1+w) := by
    obtain ⟨v',hv'⟩ := hwodd
    exact ⟨v'+1, by omega⟩
  rw [hv] at heven
  have hfi : ¬ Even (f i) := by
    rcases (hS _ (prefix_mem i le_rfl)).2 with ⟨j,hj⟩
    rintro ⟨k,hk⟩
    omega
  have hvEven : Even v := (Nat.even_mul.mp heven).resolve_left hfi
  have hvpos : v ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at hv
    omega
  have h4 : 4 ≤ v := by obtain ⟨j,hj⟩ := hvEven; omega
  rw [hv,mul_comm (f i) v]
  exact Nat.mul_le_mul_right _ h4

end Erdos1052ForkBreak

namespace Erdos1052ForkBreakPhysical

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H2_R1

theorem first_break_normalized {a c q p r t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬s ∣ 2^a*c)
    (hbal : (∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) *
      (∏ s ∈ S, (1+s)) = (2*(2^a*c)) * ∏ s ∈ S, s)
    (hq : q ∈ S) (ht : t.Prime) (htc : t ∣ c)
    (hp : p.Prime) (hr : r.Prime) (hfork : 4*p*r*t ∣ 1+q) :
    ∃ i : ℕ, (∀ j ≤ i, 2^j*(q-1)+1 ∈ S) ∧
      i+1 < orderOf (2 : ZMod t) ∧ i+2 ≤ t-1 ∧
      ((2^i*(q-1)+1) ∣ ∏ l ∈ (2^a*c).primeFactors,
          (1+l^(2^a*c).factorization l) ∨
        ∃ w ∈ S, (2^i*(q-1)+1) ∣ 1+w ∧
          4*(2^i*(q-1)+1) ≤ 1+w) := by
  have htwo : 2 ∣ 2^a*c :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hodd : ∀ s ∈ S, s.Prime ∧ Odd s := by
    intro s hs
    refine ⟨(hS s hs).1, (hS s hs).1.odd_of_ne_two ?_⟩
    intro heq
    exact (hS s hs).2 (heq ▸ htwo)
  have ht2 : t ≠ 2 := by
    intro heq
    subst t
    have hcmod := Nat.odd_iff.mp hc
    have hczero := Nat.mod_eq_zero_of_dvd htc
    omega
  have htgt : 2 < t := lt_of_le_of_ne ht.two_le ht2.symm
  have hle : 4*p*r*t ≤ 1+q := Nat.le_of_dvd (by omega) hfork
  have hfac : 4 ≤ 4*p*r := by nlinarith [hp.two_le, hr.two_le]
  have hmult := Nat.mul_le_mul_right t hfac
  have hlt : t < q := by omega
  have htq : t ∣ 1+q := (dvd_mul_left t (4*p*r)).trans hfork
  apply Erdos1052ForkBreak.first_break hq hodd ?_ ht htgt hlt htq
  intro s hs hnot
  obtain ⟨w,hw,_,hd,_⟩ := unique_parent_of_not_dvd_u ha hS hbal hs hnot
  exact ⟨w,hw,hd⟩

theorem first_break_seed_or_core {a c q p r t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬s ∣ 2^a*c)
    (hbal : (∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) *
      (∏ s ∈ S, (1+s)) = (2*(2^a*c)) * ∏ s ∈ S, s)
    (hq : q ∈ S) (ht : t.Prime) (htc : t ∣ c)
    (hp : p.Prime) (hr : r.Prime) (hfork : 4*p*r*t ∣ 1+q) :
    ∃ i : ℕ, (∀ j ≤ i, 2^j*(q-1)+1 ∈ S) ∧
      i+1 < orderOf (2 : ZMod t) ∧ i+2 ≤ t-1 ∧
      ((2^i*(q-1)+1) ∣ 2^a+1 ∨
        (2^i*(q-1)+1) ∣ ∏ l ∈ c.primeFactors, (1+l^c.factorization l) ∨
        ∃ w ∈ S, (2^i*(q-1)+1) ∣ 1+w ∧
          4*(2^i*(q-1)+1) ≤ 1+w) := by
  obtain ⟨i,hprefix,horder,hbound,hend⟩ :=
    first_break_normalized hc ha hS hbal hq ht htc hp hr hfork
  refine ⟨i,hprefix,horder,hbound,?_⟩
  rcases hend with hterm | hnext
  · rw [u_split ha hc] at hterm
    rcases ((hS _ (hprefix i le_rfl)).1.dvd_mul.mp hterm) with hs | hc
    · exact Or.inl (by simpa [add_comm] using hs)
    · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hnext)

end Erdos1052ForkBreakPhysical

namespace Erdos1052EarlyLargeLink
open scoped BigOperators

theorem early_large_link {a c q p r t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬s ∣ 2^a*c)
    (hbal : (∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) *
      (∏ s ∈ S, (1+s)) = (2*(2^a*c)) * ∏ s ∈ S, s)
    (hq : q ∈ S) (ht : t.Prime) (htc : t ∣ c)
    (hp : p.Prime) (hr : r.Prime) (hfork : 4*p*r*t ∣ 1+q)
    (h4 : q%4=3) (hhigh : 2^(orderOf (2 : ZMod t)-1) ∣ a)
    (hlarge : (∏ l ∈ c.primeFactors, (1+l^c.factorization l)) < q) :
    ∃ i : ℕ, (∀ j ≤ i, 2^j*(q-1)+1 ∈ S) ∧ i+1 < orderOf (2 : ZMod t) ∧ i+2 ≤ t-1 ∧
      ∃ w ∈ S, (2^i*(q-1)+1) ∣ 1+w ∧ 4*(2^i*(q-1)+1) ≤ 1+w := by
  obtain ⟨i,pre,per,cap,cases⟩ :=
    Erdos1052ForkBreakPhysical.first_break_seed_or_core hc ha hS hbal hq ht htc hp hr hfork
  refine ⟨i,pre,per,cap,?_⟩
  let X := 2^i*(q-1)
  have hx : q-1 ≤ X := Nat.le_mul_of_pos_left _ (by positivity)
  rcases cases with seed | fixed | link
  · have h := Erdos1052ForkSeedDepth.seed_order_divisibility
      (hS _ (pre i le_rfl)).1 (show 2<X+1 by omega) seed hhigh
    have hd : 2^((orderOf (2 : ZMod t)-1)+1) ∣ X := by simpa [X] using h
    have hx0 : X ≠ 0 := by omega
    have hbound := (Nat.prime_two.pow_dvd_iff_le_factorization hx0).mp hd
    change (orderOf (2 : ZMod t)-1)+1 ≤ (2^i*(q-1)).factorization 2 at hbound
    rw [Erdos1052ForkSeedDepth.fork_pred_valuation h4] at hbound
    omega
  · have hpos : 0 < ∏ l ∈ c.primeFactors, (1+l^c.factorization l) :=
      Finset.prod_pos (fun _ _ => by positivity)
    have hh : X+1 ≤ ∏ l ∈ c.primeFactors, (1+l^c.factorization l) := Nat.le_of_dvd hpos fixed
    omega
  · exact link

end Erdos1052EarlyLargeLink

namespace Erdos1052ForkUniform
open scoped BigOperators

theorem bounded_factor_or_large_link {a c D m s q p r t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 1 ≤ a) (haeq : a = 2^s*m) (hmD : m ≤ D)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬x ∣ 2^a*c)
    (hbal : (∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) *
      (∏ x ∈ S, (1+x)) = (2*(2^a*c)) * ∏ x ∈ S, x)
    (hq : q ∈ S) (hq4 : q%4=3) (ht : t.Prime) (htc : t ∣ c)
    (hp : p.Prime) (hr : r.Prime) (hfork : 4*p*r*t ∣ 1+q) :
    min p r ≤ max (∏ l ∈ c.primeFactors, (1+l^c.factorization l))
      (2^(2^c*D)+1) ∨
    ∃ i : ℕ, (∀ j ≤ i, 2^j*(q-1)+1 ∈ S) ∧
      i+1 < orderOf (2 : ZMod t) ∧ i+2 ≤ t-1 ∧
      ∃ w ∈ S, (2^i*(q-1)+1) ∣ 1+w ∧ 4*(2^i*(q-1)+1) ≤ 1+w := by
  have hcpos : 0 < c := by obtain ⟨v,hv⟩ := hc; omega
  have htc_le : t ≤ c := Nat.le_of_dvd hcpos htc
  have ht2 : 2 < t := by
    have hne : t ≠ 2 := fun h => hc.not_two_dvd_nat (h ▸ htc)
    have := ht.two_le
    omega
  have hfac : 4*p*r*t ≤ 1+q := Nat.le_of_dvd (by omega) hfork
  have hpq : p ≤ q := by
    have hfour : 4*p ≤ 4*p*r*t := by
      calc
        4*p ≤ 4*p*r := Nat.le_mul_of_pos_right _ hr.pos
        _ ≤ 4*p*r*t := Nat.le_mul_of_pos_right _ ht.pos
    have := hp.two_le
    omega
  have htq : t < q := by
    have hfour : 4*t ≤ 4*p*r*t := by
      have hmul : 1 ≤ p*r := Nat.mul_pos hp.pos hr.pos
      nlinarith
    omega
  have htd : t ∣ 1+q := (dvd_mul_left t (4*p*r)).trans hfork
  obtain ⟨i,hprefix,horder,hindex,hend⟩ :=
    Erdos1052ForkBreakPhysical.first_break_seed_or_core hc ha hS hbal hq ht htc hp hr hfork
  have hqendpoint : q ≤ 2^i*(q-1)+1 := by
    have hbase : q-1 ≤ 2^i*(q-1) := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  rcases hend with hseed | hcore | hlarge
  · left
    have hsd := Erdos1052ForkSeedDepth.seed_chain_depth ht ht2 htq htd hq4
      (fun j hj => (hS _ (hprefix j hj)).1) hseed
      (show 2^s ∣ a by rw [haeq]; exact dvd_mul_right _ _)
    have hsc : s ≤ c := by omega
    have hacap : a ≤ 2^c*D := by
      rw [haeq]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsc) hmD
    have hep : 2^i*(q-1)+1 ≤ 2^a+1 := Nat.le_of_dvd (by positivity) hseed
    have hpow : 2^a ≤ 2^(2^c*D) := Nat.pow_le_pow_right (by decide) hacap
    exact (min_le_left p r).trans (hpq.trans (hqendpoint.trans
      (hep.trans ((Nat.add_le_add_right hpow 1).trans (le_max_right _ _)))))
  · left
    have hUpos : 0 < ∏ l ∈ c.primeFactors, (1+l^c.factorization l) :=
      Finset.prod_pos fun l _ => by positivity
    have hep := Nat.le_of_dvd hUpos hcore
    exact (min_le_left p r).trans (hpq.trans (hqendpoint.trans (hep.trans (le_max_left _ _))))
  · exact Or.inr ⟨i,hprefix,horder,hindex,hlarge⟩

/-- Removing the large-link alternative gives a bound depending only on c,D. -/
theorem uniform_without_large_links {a c D m s q p r t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 1 ≤ a) (haeq : a = 2^s*m) (hmD : m ≤ D)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬x ∣ 2^a*c)
    (hbal : (∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) *
      (∏ x ∈ S, (1+x)) = (2*(2^a*c)) * ∏ x ∈ S, x)
    (hq : q ∈ S) (hq4 : q%4=3) (ht : t.Prime) (htc : t ∣ c)
    (hp : p.Prime) (hr : r.Prime) (hfork : 4*p*r*t ∣ 1+q)
    (hsmall : ∀ i : ℕ, (∀ j ≤ i, 2^j*(q-1)+1 ∈ S) →
      i+1 < orderOf (2 : ZMod t) → i+2 ≤ t-1 → ∀ w ∈ S,
      (2^i*(q-1)+1) ∣ 1+w → 1+w < 4*(2^i*(q-1)+1)) :
    min p r ≤ max (∏ l ∈ c.primeFactors, (1+l^c.factorization l))
      (2^(2^c*D)+1) := by
  rcases bounded_factor_or_large_link hc ha haeq hmD hS hbal hq hq4 ht htc hp hr hfork with h | h
  · exact h
  · obtain ⟨i,hprefix,horder,hindex,w,hw,hdiv,hlarge⟩ := h
    exact ((not_lt_of_ge hlarge) (hsmall i hprefix horder hindex w hw hdiv)).elim

/-- A convenient product-form version of the same fixed-c,D bound. -/
theorem uniform_product_bound {a c D m s q p r t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 1 ≤ a) (haeq : a = 2^s*m) (hmD : m ≤ D)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬x ∣ 2^a*c)
    (hbal : (∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) *
      (∏ x ∈ S, (1+x)) = (2*(2^a*c)) * ∏ x ∈ S, x)
    (hq : q ∈ S) (hq4 : q%4=3) (ht : t.Prime) (htc : t ∣ c)
    (hp : p.Prime) (hr : r.Prime) (hfork : 4*p*r*t ∣ 1+q)
    (hsmall : ∀ i : ℕ, (∀ j ≤ i, 2^j*(q-1)+1 ∈ S) →
      i+1 < orderOf (2 : ZMod t) → i+2 ≤ t-1 → ∀ w ∈ S,
      (2^i*(q-1)+1) ∣ 1+w → 1+w < 4*(2^i*(q-1)+1)) :
    min p r ≤ (1+2^(2^c*D)) * ∏ l ∈ c.primeFactors, (1+l^c.factorization l) := by
  have h := uniform_without_large_links hc ha haeq hmD hS hbal hq hq4 ht htc hp hr hfork hsmall
  apply h.trans
  apply max_le
  · exact Nat.le_mul_of_pos_left _ (by positivity)
  · rw [Nat.add_comm 1]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun l _ => by positivity)

/-- Powers of two are the D=1 case of the uniform no-large-link theorem. -/
theorem power_two_without_large_links {a c s q p r t : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 1 ≤ a) (haeq : a = 2^s)
    (hS : ∀ x ∈ S, x.Prime ∧ ¬x ∣ 2^a*c)
    (hbal : (∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) *
      (∏ x ∈ S, (1+x)) = (2*(2^a*c)) * ∏ x ∈ S, x)
    (hq : q ∈ S) (hq4 : q%4=3) (ht : t.Prime) (htc : t ∣ c)
    (hp : p.Prime) (hr : r.Prime) (hfork : 4*p*r*t ∣ 1+q)
    (hsmall : ∀ i : ℕ, (∀ j ≤ i, 2^j*(q-1)+1 ∈ S) →
      i+1 < orderOf (2 : ZMod t) → i+2 ≤ t-1 → ∀ w ∈ S,
      (2^i*(q-1)+1) ∣ 1+w → 1+w < 4*(2^i*(q-1)+1)) :
    min p r ≤ (1+2^(2^c)) * ∏ l ∈ c.primeFactors, (1+l^c.factorization l) := by
  simpa only [mul_one] using uniform_product_bound (D := 1) (m := 1) hc ha
    (by simpa only [mul_one] using haeq) (le_refl 1) hS hbal hq hq4 ht htc hp hr hfork hsmall

end Erdos1052ForkUniform

namespace Erdos1052ChargeThree
open scoped BigOperators

theorem first_supplier {a c q p r : ℕ} {S : Finset ℕ}
    (hc : Odd c) (ha : 1 ≤ a)
    (hS : ∀ v ∈ S, v.Prime ∧ ¬v ∣ 2^a*c)
    (hbal : (∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) *
      (∏ v ∈ S, (1+v)) = (2*(2^a*c)) * ∏ v ∈ S, v)
    (hq : q ∈ S) (h3 : 3 ∣ c) (hp : p.Prime) (hr : r.Prime)
    (hfork : 4*p*r*3 ∣ 1+q)
    (hnot : ¬ q ∣ ∏ l ∈ (2^a*c).primeFactors, (1+l^(2^a*c).factorization l)) :
    ∃ w ∈ S, q ∣ 1+w ∧ 4*q ≤ 1+w := by
  obtain ⟨i,_,_,hi,cases⟩ := Erdos1052ForkBreakPhysical.first_break_normalized hc ha hS hbal
    hq (by decide : Nat.Prime 3) h3 hp hr hfork
  have hz : i=0 := by omega
  have hpos := (hS _ hq).1.one_lt
  subst i
  simpa only [pow_zero,one_mul,Nat.sub_add_cancel (by omega : 1 ≤ q),or_iff_right hnot] using cases

end Erdos1052ChargeThree
