import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1

/-!
# Common prime factors of an exponent and its binary seed

For a positive even exponent a, the sum of the multiplicities in a of the
odd primes p dividing both a and 2^a+1 with p≡2 modulo 3 is strictly less
than the number of distinct prime factors of 2^a+1 that are 2 modulo 3.

Take the shared prime factors one at a time in descending order, including
repetitions. Divisibility by each smaller prime persists upon removal of a
larger prime from the exponent. Each step back up creates a new residue-two
prime in the seed. The innermost even exponent already supplies one.

In the registered direct-source branch, every residue-two seed prime belongs
to the repeated odd support S. A support with at most seven primes therefore
permits total multiplicity at most six, or five if S contains a prime with
a different residue. For any positive cutoff B, removing every such shared
prime power with base at most B leaves a cofactor coprime to these primes.
Uniform boundedness of the cofactor is equivalent to the exact fixed-source
exponent bound requested in #57115.H1.

The shell and fresh-prime arguments come from @AlfredMelson (#54264).
The repetition of residue-two seed primes comes from @overhex (#70377).
The seven-prime cardinal bound for these physical assumptions is a separate
theorem by @AlfredMelson (#56972). The fixed-source equivalence below uses
the stated twenty-prime cap directly. The project parent is pinned at
04cfa28b9240bb3d31cfc5e3109303942b35686f.
-/

/- The shell and fresh-prime lemmas are taken from @AlfredMelson’s #54264. -/
namespace CommonSeedInput
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
/-- The odd shell is congruent to its exponent modulo every divisor of the old factor. -/
theorem shell {x d : ℕ} (hd : Odd d) :
    ∃ Q : ℕ, x^d+1=(x+1)*Q ∧ ∀ p, p ∣ x+1 → Q%p=d%p := by
  obtain ⟨Q,hQ⟩ := (show x+1∣x^d+1 by simpa only [one_pow] using hd.nat_add_dvd_pow_add_pow x 1)
  refine ⟨Q,hQ,?_⟩
  have hcast : (x:ℤ)^d+1=((x:ℤ)+1)*Q := by exact_mod_cast hQ
  have hgeo := geom_sum_mul_neg (-(x:ℤ)) d
  rw [hd.neg_pow] at hgeo
  have eq : (Q:ℤ)=∑ i∈Finset.range d, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show (x:ℤ)+1 ≠ 0 by positivity)
    linear_combination -hcast - hgeo
  intro p hp
  have hzero := (ZMod.natCast_eq_zero_iff (x+1) p).mpr hp
  push_cast at hzero
  have hneg : -(x:ZMod p)=1 := by linear_combination -hzero
  have hf := congrArg (Int.castRingHom (ZMod p)) eq
  exact (ZMod.natCast_eq_natCast_iff' Q d p).mp (by simpa [hneg] using hf)

theorem fresh {p x : ℕ} (hp : p.Prime) (h2 : p≠2) (h3 : p%3=2)
    (hx : x%3=1) (hdiv : p∣x+1) : ∃ w : ℕ, w.Prime ∧ w%3=2 ∧ w≠p ∧
    w∣x^p+1 ∧ ¬w∣x+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have odd := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left h2)
  obtain ⟨Q,hQ,rule⟩ := shell (x:=x) odd
  have hQ0 : Q≠0 := by rintro rfl; simp at hQ
  have hpQ := Nat.dvd_of_mod_eq_zero ((rule p hdiv).trans (Nat.mod_self p))
  obtain ⟨R,hR⟩ := hpQ
  have hR0 : R≠0 := by rintro rfl; simp_all
  have hxp : ¬p∣x := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp hdiv)
  have val := padicValNat.pow_add_pow (p:=p) (x:=x) (y:=1) (by omega) hdiv hxp odd
  rw [one_pow,hQ,padicValNat.mul (by omega) hQ0,padicValNat.self hp.one_lt] at val
  have hval : padicValNat p R=0 := by
    rw [hR,padicValNat.mul hp.ne_zero hR0,padicValNat.self hp.one_lt] at val
    omega
  have hno : ¬p∣R := fun h => (dvd_iff_padicValNat_ne_zero hR0).mp h hval
  have xp : x^p%3=1 := by
    have hx' : x ≡ 1 [MOD 3] := hx
    have hh := hx'.pow p
    rw [one_pow] at hh
    exact hh
  have r3 : R%3=2 := by
    have eq := congrArg (·%3) hQ
    rw [Nat.add_mod (x^p),xp,Nat.mul_mod (x+1),Nat.add_mod x,hx,hR,Nat.mul_mod p,h3] at eq
    rcases (show R%3=0 ∨ R%3=1 ∨ R%3=2 by omega) with hr|hr|hr
    · norm_num [hr] at eq
    · norm_num [hr] at eq
    · exact hr
  obtain ⟨w,hw,hd,hw3⟩ := exists_prime_mod3 R r3
  have hdQ : w∣Q := hR ▸ hd.trans (dvd_mul_left ..)
  have ne : w≠p := fun hh => hno (hh ▸ hd)
  refine ⟨w,hw,hw3,ne,hQ ▸ hdQ.trans (dvd_mul_left ..),?_⟩
  intro ho
  have hdw := Nat.dvd_of_mod_eq_zero ((rule w ho).symm.trans (Nat.mod_eq_zero_of_dvd hdQ))
  exact ne ((Nat.prime_dvd_prime_iff_eq hw hp).mp hdw)

end CommonSeedInput

/- Multiplying an even exponent by an odd prime common to exponent and
binary seed creates a fresh residue-two prime. Taking prime factors in
descending order makes this count persist across different primes. -/
namespace SharedSeedGrowth
open Finset

def support (a : ℕ) := (2^a+1).primeFactors.filter (fun q => q%3=2)

theorem mem_support {q a : ℕ} : q∈support a ↔ q.Prime ∧ q∣2^a+1 ∧ q%3=2 := by
  simp [support,Nat.mem_primeFactors, and_assoc]

theorem seed_mod {b : ℕ} (hb : Even b) : (2^b : ℕ)%3=1 := by
  obtain ⟨k,hk⟩ := hb
  have h := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
  rw [←pow_mul,one_pow,show 2*k=b by omega] at h
  exact h

theorem support_nonempty {b : ℕ} (hb : Even b) : (support b).Nonempty := by
  have mod := seed_mod hb
  obtain ⟨q,pr,d,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3
    (2^b+1) (by omega)
  exact ⟨q,mem_support.mpr ⟨pr,d,res⟩⟩

/-- A prime q≤p cannot disappear on removing a multiplier p: any order
dividing p and q−1 must be one. This also covers q=p. -/
theorem descend {q p b : ℕ} (pr : q.Prime) (pp : p.Prime) (odd : Odd p)
    (le : q≤p) (d : q∣2^(b*p)+1) : q∣2^b+1 := by
  let : Fact q.Prime := ⟨pr⟩
  let x : ZMod q := (2 : ZMod q)^b
  have z := (ZMod.natCast_eq_zero_iff _ q).mpr d
  push_cast at z
  rw [pow_mul] at z
  change x^p+1=0 at z
  have neg : (-x)^p=1 := by rw [odd.neg_pow]; linear_combination -z
  have h0 : -x ≠ 0 := by
    intro h
    rw [h,zero_pow pp.ne_zero] at neg
    exact zero_ne_one neg
  have left := orderOf_dvd_of_pow_eq_one neg
  have right := ZMod.orderOf_dvd_card_sub_one h0
  have h1 : orderOf (-x)=1 := by
    rcases (Nat.dvd_prime pp).mp left with h | h
    · exact h
    · rw [h] at right
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt pr.one_lt) right
      have := pr.one_lt
      omega
  have he := orderOf_eq_one_iff.mp h1
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  change x+1=0
  linear_combination -he

theorem support_step {p b : ℕ} (hp : p.Prime) (hp2 : p≠2) (hp3 : p%3=2)
    (even : Even b) (old : p∣2^b+1) : (support b).card+1 ≤ (support (b*p)).card := by
  obtain ⟨r,pr,res,_,hd,fresh⟩ := CommonSeedInput.fresh hp hp2 hp3 (seed_mod even) old
  have lift : 2^b+1 ∣ 2^(b*p)+1 := by
    simpa only [one_pow,pow_mul] using (hp.odd_of_ne_two hp2).nat_add_dvd_pow_add_pow (2^b) 1
  have sub : support b ⊆ support (b*p) := by
    intro q hq
    obtain ⟨prime,d,mod⟩ := mem_support.mp hq
    exact mem_support.mpr ⟨prime,d.trans lift,mod⟩
  have ru : r∈support (b*p) := mem_support.mpr ⟨pr,by simpa only [pow_mul] using hd,res⟩
  have rn : r∉support b := fun h => fresh (mem_support.mp h).2.1
  exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun h => rn (h ▸ ru)⟩)

theorem chain_bound (b : ℕ) (hb : Even b) (l : List ℕ)
    (desc : l.Pairwise (·≥·))
    (eligible : ∀ p∈l,p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣2^(b*l.prod)+1) :
    (support b).card+l.length ≤ (support (b*l.prod)).card := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨order,sorted⟩ := List.pairwise_cons.mp desc
    have same : b*(p::l).prod=(b*l.prod)*p := by simp; ring
    rw [same] at eligible ⊢
    obtain ⟨pp,p2,pm,pd⟩ := eligible p (by simp)
    have odd := pp.odd_of_ne_two p2
    have base := descend pp pp odd le_rfl pd
    have prev := ih sorted (by
      intro q hq
      obtain ⟨qp,q2,qm,qd⟩ := eligible q (by simp [hq])
      exact ⟨qp,q2,qm,descend qp pp odd (order q hq) qd⟩)
    have step := support_step pp p2 pm (hb.mul_right _) base
    simp only [List.length_cons]
    omega

end SharedSeedGrowth

/- An aggregate multiplicity bound for the common odd residue-two primes
in an exponent and its binary seed. Multiplicity in the exponent is counted
in the full prime factor list. -/
namespace SharedSeedGrowth

def selected (a : ℕ) : List ℕ :=
  a.primeFactorsList.filter fun p => decide (p≠2 ∧ p%3=2 ∧ p∣2^a+1)

theorem selected_mem {a p : ℕ} : p∈selected a ↔
    p∈a.primeFactorsList ∧ p≠2 ∧ p%3=2 ∧ p∣2^a+1 := by
  simp [selected]

theorem prime_power_count {a p : ℕ} (odd : p≠2) (res : p%3=2) (seed : p∣2^a+1) :
    (selected a).count p = a.factorization p := by
  rw [selected,List.count_filter (by simp [odd,res,seed]),Nat.primeFactorsList_count_eq]

theorem aggregate_bound {a : ℕ} (pos : 0<a) (even : Even a) :
    (selected a).length+1 ≤ (support a).card := by
  let l := (selected a).reverse
  have eligible (p : ℕ) (mem : p∈l) : p.Prime ∧ p≠2 ∧ p%3=2 ∧ p∣2^a+1 := by
    have m : p∈selected a := List.mem_reverse.mp mem
    have h := selected_mem.mp m
    exact ⟨Nat.prime_of_mem_primeFactorsList h.1,h.2⟩
  have factor : l.prod ∣ a := by
    dsimp [l,selected]
    rw [List.prod_reverse]
    have sub : List.Sublist (selected a) a.primeFactorsList := List.filter_sublist
    exact sub.prod_dvd_prod.trans (Nat.prod_primeFactorsList pos.ne').dvd
  obtain ⟨b,eq⟩ := factor
  have expr : b*l.prod=a := by rw [Nat.mul_comm]; exact eq.symm
  have odd : Odd l.prod := List.prod_induction Odd
    (fun _ _ ha hb => ha.mul hb) (by decide) (fun p hp =>
      (eligible p hp).1.odd_of_ne_two (eligible p hp).2.1)
  have be : Even b := by
    rcases Nat.even_mul.mp (expr.symm ▸ even) with h|h
    · exact h
    · exact (Nat.not_even_iff_odd.mpr odd h).elim
  have sorted : l.Pairwise (·≥·) := by
    apply List.pairwise_reverse.mpr
    exact (Nat.primeFactorsList_sorted a).pairwise.filter _
  have h := chain_bound b be l sorted (by
    intro p hp
    rw [expr]
    exact eligible p hp)
  rw [expr] at h
  have nz := Finset.card_pos.mpr (support_nonempty be)
  have len : l.length=(selected a).length := List.length_reverse
  omega

/-- A sum over distinct selected primes gives the usual valuation form of the bound. -/
theorem valuation_sum {a : ℕ} :
    ∑ p∈(selected a).toFinset, a.factorization p = (selected a).length := by
  classical
  have count : ∀ p∈(selected a).toFinset, a.factorization p=(selected a).count p := by
    intro p hp
    obtain ⟨_,ne,res,hd⟩ := selected_mem.mp (List.mem_toFinset.mp hp)
    exact (prime_power_count ne res hd).symm
  rw [Finset.sum_congr rfl count]
  simp

end SharedSeedGrowth

/- Removing all small shared residue-two prime powers leaves a quotient
whose uniform boundedness is equivalent to that of the original exponent. -/
namespace SharedSeedGrowth

def boundedPart (a B : ℕ) : ℕ := ((selected a).filter (·≤B)).prod

theorem part_dvd {a : ℕ} (pos : 0<a) (B : ℕ) : boundedPart a B ∣ a := by
  have h₁ : List.Sublist ((selected a).filter (·≤B)) (selected a) := List.filter_sublist
  have h₂ : List.Sublist (selected a) a.primeFactorsList := List.filter_sublist
  exact (h₁.trans h₂).prod_dvd_prod.trans (Nat.prod_primeFactorsList pos.ne').dvd

theorem part_le_power {a B K : ℕ} (bpos : 0<B) (budget : (selected a).length≤K) :
    boundedPart a B ≤ B^K := by
  let l := (selected a).filter (·≤B)
  have bound : ∀ xs : List ℕ, (∀ p∈xs, p≤B) → xs.prod ≤ B^xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons p xs ih =>
      intro h
      simp only [List.prod_cons,List.length_cons,pow_succ']
      exact Nat.mul_le_mul (h p (by simp)) (ih (fun r hr => h r (by simp [hr])))
  have le : l.length ≤ (selected a).length := List.Sublist.length_le List.filter_sublist
  exact (bound l (by intro p hp; exact of_decide_eq_true (List.mem_filter.mp hp).2)).trans
    (Nat.pow_le_pow_right bpos (le.trans budget))

theorem part_count {a B p : ℕ} (two : p≠2) (res : p%3=2)
    (seed : p∣2^a+1) (small : p≤B) :
    (boundedPart a B).factorization p = a.factorization p := by
  let l := (selected a).filter (·≤B)
  have allPrime : ∀ q∈l, q.Prime := by
    intro q hq
    exact Nat.prime_of_mem_primeFactorsList (selected_mem.mp (List.mem_filter.mp hq).1).1
  have factors : (boundedPart a B).primeFactorsList.Perm l :=
    Nat.primeFactorsList_unique rfl allPrime |>.symm
  rw [←Nat.primeFactorsList_count_eq]
  calc
    _ = l.count p := (List.perm_iff_count.mp factors) p
    _ = (selected a).count p := List.count_filter (by simpa using small)
    _ = a.factorization p := prime_power_count two res seed

theorem removed {a p B : ℕ} (pos : 0<a) (prime : p.Prime) (two : p≠2)
    (res : p%3=2) (seed : p∣2^a+1) (small : p≤B) : ¬p ∣ a/(boundedPart a B) := by
  have dv := part_dvd pos B
  have pn : boundedPart a B ≠ 0 := by intro h; rw [h] at dv; exact pos.ne' (zero_dvd_iff.mp dv)
  have qpos := Nat.div_pos (Nat.le_of_dvd pos dv) (Nat.pos_of_ne_zero pn)
  have h := congrArg (fun v : ℕ => v.factorization p) (Nat.div_mul_cancel dv)
  simp only [Nat.factorization_mul qpos.ne' pn,Finsupp.add_apply,part_count two res seed small] at h
  intro d
  have := (prime.dvd_iff_one_le_factorization qpos.ne').mp d
  omega

theorem exponent_le_of_cofactor {a B K M : ℕ} (pos : 0<a) (bpos : 0<B)
    (budget : (selected a).length≤K) (cofactor : a/(boundedPart a B)≤M) :
    a ≤ M*B^K := calc
  a = a/(boundedPart a B)*(boundedPart a B) := (Nat.div_mul_cancel (part_dvd pos B)).symm
  _ ≤ _ := Nat.mul_le_mul cofactor (part_le_power bpos budget)

end SharedSeedGrowth

/- The repetition of large residue-two seed primes was proved by @overhex in #70377. -/
namespace DirectSeedInput
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem seed_repeats {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2∣n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (floor : ∀z∈S,2100≤z) :
    ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^padicValNat 2 n+1 → p∈S := by
  intro p hpr h5p hmod hd
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS h2
  obtain ⟨_,seed,unique,_⟩ := facts hP hK E
  by_contra hpS
  have hm := seed p hpr (by omega) hpS hd
  have m5 : 5 ∈ P := (hmem _).mpr ⟨by norm_num, by decide, h5, big_notMem floor (by decide)⟩
  have h3 : 3 ∣ p+1 := by omega
  have he := unique 3 (by norm_num) (by decide) (big_notMem floor (by decide))
    p hm 5 m5 h3 (by decide)
  omega

end DirectSeedInput

/- The count of residue-two seed primes is limited by the actual repeated
odd prime support in the direct binary-source branch. -/
namespace SharedSeedGrowth
open Finset

theorem gt_five_of_frequency {p a : ℕ} (pos : 0<a) (ha : 4∣a) (mem : p∈support a) : 5<p := by
  obtain ⟨pr,hd,res⟩ := mem_support.mp mem
  have h2 : ¬2∣2^a+1 := by
    have e := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 pos.ne')
    omega
  have h5 : ¬5∣2^a+1 := by
    obtain ⟨k,eq⟩ := ha
    have mod := (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide).pow k
    rw [←pow_mul,←eq,one_pow] at mod
    change 2^a%5=1 at mod
    omega
  by_contra! hh
  rcases (by omega : p=2 ∨ p=5) with rfl | rfl
  · exact h2 hd
  · exact h5 hd

theorem subset_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (floor : ∀ z∈S,2100≤z) (h5 : 5∣n) (pos : 0<padicValNat 2 n)
    (dyadic : 4∣padicValNat 2 n) :
    support (padicValNat 2 n) ⊆ S.filter (fun r => r%3=2) := by
  have h2 : 2∣n := dvd_of_one_le_padicValNat pos
  intro p hp
  obtain ⟨pr,d,res⟩ := mem_support.mp hp
  exact mem_filter.mpr ⟨DirectSeedInput.seed_repeats hn hs h2 h5 floor p pr
    (gt_five_of_frequency pos dyadic hp) res d,res⟩

theorem actual_count {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (floor : ∀ z∈S,2100≤z) (h5 : 5∣n) (pos : 0<padicValNat 2 n)
    (dyadic : 4∣padicValNat 2 n) :
    (selected (padicValNat 2 n)).length+1 ≤ (S.filter (fun r => r%3=2)).card := by
  have even : Even (padicValNat 2 n) := even_iff_two_dvd.mpr ((by decide : 2∣4).trans dyadic)
  exact (aggregate_bound pos even).trans (card_le_card (subset_repeated hn hs floor h5 pos dyadic))

theorem actual_count_with_reserved {n z : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (floor : ∀ r∈S,2100≤r) (h5 : 5∣n) (pos : 0<padicValNat 2 n)
    (dyadic : 4∣padicValNat 2 n) (hz : z∈S) (other : z%3≠2) :
    (selected (padicValNat 2 n)).length+2 ≤ S.card := by
  have size := actual_count hn hs floor h5 pos dyadic
  have sub : S.filter (fun r => r%3=2) ⊂ S := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,?_⟩
    intro e
    have h : z∈S.filter (fun r => r%3=2) := by rwa [e]
    exact other (mem_filter.mp h).2
  have := card_lt_card sub
  omega

end SharedSeedGrowth

/- Bounds for the binary exponent after removing all shared residue-two
prime factors below a chosen cutoff, counted with multiplicity. -/
namespace SharedSeedGrowth

theorem physical_budget {n K : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (h5 : 5∣n) (pos : 0<padicValNat 2 n) (dyadic : 4∣padicValNat 2 n)
    (cap : S.card≤K+1) : (selected (padicValNat 2 n)).length≤K := by
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have actual := actual_count hn hS floor h5 pos dyadic
  have subset := Finset.card_le_card (Finset.filter_subset (fun r : ℕ => r%3=2) S)
  clear * - actual subset cap
  omega

/-- The fixed-source problem with the same admissibility and divisibility
conditions, measured on the remaining cofactor. -/
def CofactorBound (B : ℕ) : Prop :=
  ∀ r : Fin 280000, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r.val ∈ S →
    r.val < 250100 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    (¬2048 ∣ padicValNat 2 n) → (¬512 ∣ padicValNat 2 n) → padicValNat 2 n / boundedPart (padicValNat 2 n) B ≤ A

/-- For every positive cutoff, a uniform bound for the cofactor is equivalent
to the registered bound on the entire exponent. The stated twenty-prime cap
alone gives the exponent 19 in the quantitative converse. -/
theorem fixed_source_iff_cofactor (B : ℕ) (bpos : 0<B) :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 ↔ CofactorBound B := by
  constructor
  · intro h r
    obtain ⟨A,hA⟩ := h r
    refine ⟨A,?_⟩
    intro n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small h223 h991 h1783 ha thick cap hr hrlt pure d11 d9
    apply (Nat.div_le_self (padicValNat 2 n) (boundedPart (padicValNat 2 n) B)).trans
    exact hA n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small h223 h991 h1783 ha thick cap hr hrlt pure d11 d9
  · intro h r
    obtain ⟨A,hA⟩ := h r
    refine ⟨A*B^19,?_⟩
    intro n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small h223 h991 h1783 ha thick cap hr hrlt pure d11 d9
    have pos : 0<padicValNat 2 n := (by decide : 0<48).trans_le ha
    have budget := physical_budget (K:=19) hn hS adm fat h5 pos h4 cap
    exact exponent_le_of_cofactor pos bpos budget (hA n hn hsq S hS adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small h223 h991 h1783 ha thick cap hr hrlt pure d11 d9)

end SharedSeedGrowth
