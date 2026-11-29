import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-! Two primitive prime divisors at every positive prime-power level for p > 5
for the seeds 4^(p^j)+1. We use the paired transport of @IBaklanov (#48513),
@AlfredMelson's freshness and order lemmas (#47102), and the coprimality
argument for the two factors credited to @Progren. Both quotient factors
are strictly greater than one, including when p is 1 modulo 8.

On @CataP97's #52004 fixed-five branch, the seed-divisibility lemma from
@yuka30240 transfers these witnesses to the unitary perfect number. An
exceptional seed prime p>5 with fewer than two seed primes above 4p must
be at least 65537. If 1093 itself is repeated, the seed forces at least
eight repeated primes. In the residue class 5 modulo 8, counting only the
larger repeated seed primes yields the lower bound 65541. The finite
cutoff below 65536 is checked in Lean.
-/
namespace FixedFivePowerLayers

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R2 (paired_lift halves_prod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1

private lemma aurifeuillean_coprime (k : ℕ) :
    Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpg : (Nat.gcd L M).minFac ∣ Nat.gcd L M := Nat.minFac_dvd _
  have hpL : (Nat.gcd L M).minFac ∣ L := hpg.trans (Nat.gcd_dvd_left L M)
  have hpM : (Nat.gcd L M).minFac ∣ M := hpg.trans (Nat.gcd_dvd_right L M)
  have hsub : M - L = 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega
  have hp2 : (Nat.gcd L M).minFac ∣ 2 ^ (k + 2) := by
    rw [← hsub]
    exact Nat.dvd_sub hpM hpL
  have hq2 : (Nat.gcd L M).minFac = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
  rw [hq2] at hpL
  omega


private theorem nontrivial_quotients {l u L U F G : ℕ}
    (hl : l ∣ L) (hu : u ∣ U) (hlt : l<L) (hut : u<U) (hc : L.Coprime U)
    (hprod : L*U=G) (hold : l*u=F) :
    ∃ A B : ℕ, 1<A ∧ 1<B ∧ A.Coprime B ∧ G=F*(A*B) := by
  obtain ⟨A,hA⟩ := hl
  obtain ⟨B,hB⟩ := hu
  have lift {s o x : ℕ} (he : s=o*x) (ht : o<s) : 1<x := by
    by_contra! h
    have hl := Nat.mul_le_mul_left o h
    rw [←he,mul_one] at hl
    exact (not_lt_of_ge hl) ht
  have hcop := Nat.Coprime.of_dvd (show A ∣ L from hA ▸ dvd_mul_left _ _)
    (show B ∣ U from hB ▸ dvd_mul_left _ _) hc
  exact ⟨A,B,lift hA hlt,lift hB hut,hcop,by rw [←hprod,hA,hB,←hold]; ring⟩

/-- Each of the two transported factors has a nontrivial coprime quotient. -/
theorem split_large {D b : ℕ} (hD : Odd D) (hb : Odd b) (hb7 : 7≤b) :
    ∃ A B : ℕ, 1<A ∧ 1<B ∧ A.Coprime B ∧ 1+(4^D)^b=(4^D+1)*(A*B) := by
  let mid (d : ℕ) : ℕ := 2^((d+1)/2)
  let low (d : ℕ) : ℕ := 2^d+1-mid d
  let high (d : ℕ) : ℕ := 2^d+1+mid d
  have hbig : high D < low (D*b) := by
    have hDpos := hD.pos
    have hd7 : D*7 ≤ D*b := Nat.mul_le_mul_left D hb7
    have htop : (D*b+1)/2 ≤ D*b-1 := by omega
    have hmid : mid (D*b) ≤ 2^(D*b-1) := Nat.pow_le_pow_right (by decide) htop
    have he : 2^(D*b) = 2*2^(D*b-1) := by
      conv_lhs => rw [show D*b=D*b-1+1 by omega, pow_succ']
    have hg : 2^(D+2) ≤ 2^(D*b-1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmid0 : mid D ≤ 2^D := Nat.pow_le_pow_right (by decide) (by omega : (D+1)/2≤D)
    have hpow : 2^(D+2)=4*2^D := by ring
    have hx : 0<(2:ℕ)^D := by positivity
    dsimp only [high,low]
    omega
  have lehalves (d : ℕ) : low d ≤ high d := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have factor (d : ℕ) (ho : Odd d) : low d*high d=4^d+1 := by
    simpa only [low,high,mid,pow_mul,show (2:ℕ)^2=4 by decide] using halves_prod ho
  have cop (d : ℕ) (ho : Odd d) : (low d).Coprime (high d) := by
    obtain ⟨k,rfl⟩ := ho
    dsimp only [low,high,mid]
    rw [show (2*k+1+1)/2=k+1 by omega]
    exact aurifeuillean_coprime k
  have old := factor D hD
  have hd := hD.mul hb
  have fr : low (D*b)*high (D*b)=1+(4^D)^b := by rw [factor _ hd,pow_mul,add_comm]
  have c := cop _ hd
  have hble := lehalves (D*b)
  have hle := lehalves D
  have hodd := Nat.odd_iff.mp hb
  have pair : (low D ∣ low (D*b) ∧ high D ∣ high (D*b)) ∨
      (low D ∣ high (D*b) ∧ high D ∣ low (D*b)) :=
    paired_lift (j:=b/2) hD (by rw [show 2*(b/2)+1=b by omega])
  rcases pair with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact nontrivial_quotients h1 h2 (by omega) (by omega) c fr old
  · exact nontrivial_quotients h1 h2 (by omega) (by omega) c.symm ((mul_comm ..).trans fr) old

/-- At every positive prime-power level, two distinct primitive primes
have exact order 4*p^(j+1). No residue hypothesis on p is required. -/
theorem primitive_pair {p : ℕ} (hp : p.Prime) (hp5 : 5<p) (j : ℕ) :
    ∃ q r : ℕ, q ≠ r ∧
      (q.Prime ∧ q ∣ 2^(2*(p^j*p))+1 ∧ ¬q ∣ 2^(2*p^j)+1 ∧
        orderOf (2 : ZMod q)=4*p^(j+1) ∧ 4*p^(j+1) ∣ q-1) ∧
      (r.Prime ∧ r ∣ 2^(2*(p^j*p))+1 ∧ ¬r ∣ 2^(2*p^j)+1 ∧
        orderOf (2 : ZMod r)=4*p^(j+1) ∧ 4*p^(j+1) ∣ r-1) := by
  have ho := hp.odd_of_ne_two (by omega)
  have hp7 : 7≤p := by have := Nat.odd_iff.mp ho; omega
  obtain ⟨A,B,hA,hB,hcop,he⟩ := split_large (ho.pow (n:=j)) ho hp7
  let q := A.minFac
  let r := B.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hqa : q∣A := Nat.minFac_dvd _
  have hrb : r∣B := Nat.minFac_dvd _
  have hqr : q ≠ r := by
    intro e
    have hg := Nat.dvd_gcd hqa (e ▸ hrb)
    rw [hcop.gcd_eq_one] at hg
    exact hq.not_dvd_one hg
  have make {v : ℕ} (hv : v.Prime) (hvQ : v ∣ A*B) :
      v.Prime ∧ v ∣ 2^(2*(p^j*p))+1 ∧ ¬v ∣ 2^(2*p^j)+1 ∧
      orderOf (2 : ZMod v)=4*p^(j+1) ∧ 4*p^(j+1) ∣ v-1 := by
    have hn : v ∣ 2^(2*(p^j*p))+1 := by
      have h : v ∣ 1+(4^(p^j))^p := he ▸ hvQ.mul_left _
      rwa [add_comm,←pow_mul,←(by decide : 2^2=4),←pow_mul] at h
    have h5 : v ≠ 5 := fun h => SeventhFresh.not_five hp ho hp5 he (h ▸ hvQ)
    have hold : ¬ v ∣ 2^(2*p^j)+1 := by
      rw [pow_mul]; exact SeventhFresh.no_old hp ho hv h5 he hvQ
    have hv2 : v ≠ 2 := by
      rintro rfl
      have hz : 2 ∣ 2^(2*(p^j*p)) := dvd_pow_self 2 (by have := hp.pos; positivity)
      omega
    exact ⟨hv,hn,hold,AurifPrimitive.layer_order hp hv hv2 hn hold,
      AurifPrimitive.layer_modulus hp hv hv2 hn hold⟩
  exact ⟨q,r,hqr,make hq (hqa.mul_right B),make hr (hrb.mul_left A)⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1 (seed_dvd_number)

/-- Every selected prime-power level of the binary exponent forces a pair of
distinct prime factors of the unitary perfect number, of that exact order. -/
theorem physical_pair {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 4 = 2) (hp : p.Prime) (h5 : 5<p) (j : ℕ)
    (hd : p^(j+1) ∣ padicValNat 2 n) :
    ∃ q ∈ n.primeFactors, ∃ r ∈ n.primeFactors, q ≠ r ∧
      orderOf (2 : ZMod q)=4*p^(j+1) ∧ orderOf (2 : ZMod r)=4*p^(j+1) ∧
      4*p^(j+1)<q ∧ 4*p^(j+1)<r ∧
      q ∣ 2^padicValNat 2 n+1 ∧ r ∣ 2^padicValNat 2 n+1 := by
  have ho := (hp.odd_of_ne_two (by omega : p ≠ 2)).pow (n:=j+1)
  have hres := AllPrimeLayers.mod_of_dvd_two_mod_four hd (Nat.odd_iff.mp ho) ha
  have hseed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
    (z:=2) (e0:=2*p^(j+1)) hres
  rw [add_comm 1,add_comm 1,pow_succ] at hseed
  obtain ⟨q,r,hqr,⟨hq,hqn,_,hqord,hq4⟩,⟨hr,hrn,_,hrord,hr4⟩⟩ := primitive_pair hp h5 j
  have hqd := hqn.trans hseed
  have hrd := hrn.trans hseed
  have bound {v : ℕ} (h : v.Prime) (hv : 4*p^(j+1) ∣ v-1) : 4*p^(j+1)<v := by
    have := h.two_le
    have := Nat.le_of_dvd (by omega : 0 < v-1) hv
    omega
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqd.trans (seed_dvd_number hn),hn.2.ne'⟩,
    r,Nat.mem_primeFactors.mpr ⟨hr,hrd.trans (seed_dvd_number hn),hn.2.ne'⟩,
    hqr,hqord,hrord,bound hq hq4,bound hr hr4,hqd,hrd⟩

/-- Distinct level values give disjoint pairs, simultaneously, even for
different prime bases. All witnesses lie above 4K when all levels exceed K. -/
theorem support_count {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 4=2) (D : Finset ℕ)
    (hD : ∀ d ∈ D, K≤d ∧ d ∣ padicValNat 2 n ∧
      ∃ p j : ℕ, p.Prime ∧ 5<p ∧ d=p^(j+1)) :
    2*D.card ≤ (n.primeFactors.filter (fun q => 4*K<q ∧ q ∣ 2^padicValNat 2 n+1)).card := by
  classical
  let T := n.primeFactors.filter (fun q => 4*K<q ∧ q ∣ 2^padicValNat 2 n+1)
  have choose_pair (d : D) :
      ∃ q r : ℕ, q ≠ r ∧ (q ∈ T ∧ orderOf (2 : ZMod q)=4*d.val) ∧
        (r ∈ T ∧ orderOf (2 : ZMod r)=4*d.val) := by
    obtain ⟨hmin,hd,p,j,hp,h5,hpow⟩ := hD _ d.property
    obtain ⟨q,hq,r,hr,hqr,hord,hord',hlo,hrlo,hseed,hrseed⟩ :=
      physical_pair hn ha hp h5 j (hpow ▸ hd)
    rw [←hpow] at hord hord' hlo hrlo
    exact ⟨q,r,hqr,⟨Finset.mem_filter.mpr ⟨hq,by omega,hseed⟩,hord⟩,
      ⟨Finset.mem_filter.mpr ⟨hr,by omega,hrseed⟩,hord'⟩⟩
  choose l r h using choose_pair
  let f (i : D × Bool) : ℕ := if i.2 then r i.1 else l i.1
  have facts (i : D × Bool) : f i ∈ T ∧ orderOf (2 : ZMod (f i)) = 4*i.1.val := by
    obtain ⟨d,b⟩ := i
    cases b
    · simpa [f] using (h d).2.1
    · simpa [f] using (h d).2.2
  let pick (i : D × Bool) : T := ⟨f i,(facts i).1⟩
  have inj : Function.Injective pick := by
    rintro ⟨d,b⟩ ⟨e,c⟩ he
    have hv : f (d,b) = f (e,c) := congrArg Subtype.val he
    have same : d=e := by
      apply Subtype.ext
      have h1 := (facts (d,b)).2
      have h2 := (facts (e,c)).2
      rw [hv] at h1
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0<4) (h1.symm.trans h2)
    subst e
    cases b <;> cases c
    · rfl
    · exact ((h d).1 (by simpa [f] using hv)).elim
    · exact ((h d).1 (by simpa [f] using hv.symm)).elim
    · rfl
  simpa [T,Nat.mul_comm] using Fintype.card_le_of_injective pick inj

/-- In the exceptional branch of #52004.H1, a prime p>5 with fewer than two
larger seed primes above 4p must satisfy the base-two Wieferich congruence. -/
theorem sparse_tail_forces_wieferich {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n%4=2) (hp : p.Prime) (h5 : 5<p)
    (hex : p ∣ padicValNat 2 n ∨ p^2 ∣ 2^(p-1)-1)
    (htail : (n.primeFactors.filter (fun q => 4*p<q ∧ q ∣ 2^padicValNat 2 n+1)).card<2) :
    p^2 ∣ 2^(p-1)-1 := by
  apply hex.resolve_left
  intro hd
  have h := support_count (K:=p) hn ha {p} (by
    intro d hd'
    have heq : d=p := Finset.mem_singleton.mp hd'
    subst d
    exact ⟨le_rfl,hd,p,0,hp,h5,by simp⟩)
  simp at h
  omega

end FixedFivePowerLayers

set_option maxRecDepth 90000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 66000
namespace FixedFiveCutoff

/-- Exhaustive finite check over all integers congruent to one modulo four in the stated range. -/

private def test (k : ℕ) : Bool :=
  let p := 4*k+1
  decide (p ≤ 5) || decide (p = 1093) || decide (2^(p-1) % (p*p) ≠ 1)

private theorem table :
    (List.range 128).all (fun b => (List.range 128).all (fun i => test (128*b+i))) = true := by
  decide

theorem checked {p : ℕ} (hp : 5<p) (hmod : p%4=1) (hlt : p<65536)
    (hw : p^2 ∣ 2^(p-1)-1) : p=1093 := by
  have hj : p/4/128 ∈ List.range 128 := List.mem_range.mpr (by omega)
  have hi : p/4%128 ∈ List.range 128 := List.mem_range.mpr (by omega)
  have t := List.all_eq_true.mp (List.all_eq_true.mp table _ hj) _ hi
  have hk : 128*(p/4/128)+p/4%128 = p/4 := by omega
  rw [hk] at t
  have hrep : 4*(p/4)+1=p := by omega
  simp only [test,hrep,Bool.or_eq_true,decide_eq_true_eq] at t
  have hg : 1≤2^(p-1) := Nat.one_le_pow _ _ (by decide)
  have hmul : 1<p*p := by nlinarith
  have hm : 2^(p-1)% (p*p) =1 := by
    obtain ⟨k,hk⟩ := hw
    have he : 2^(p-1)=1+k*(p*p) := by rw [pow_two, Nat.mul_comm (p*p) k] at hk; omega
    rw [he, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmul]
  rcases t with (h | h) | h
  · omega
  · exact h
  · exact (h hm).elim

end FixedFiveCutoff

namespace FixedFivePowerLayers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1 (seed_dvd_number)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1 (dvd_pow_add_one_iff)

/-- A seed containing 1093 also contains the entire seed at exponent 182. -/
theorem seed_182_of_1093 {a : ℕ} (hd : 1093 ∣ 2^a+1) :
    a%364=182 ∧ 2^182+1 ∣ 2^a+1 := by
  have hperiod : (2 : ZMod 1093)^364=1 := by decide
  have sign := (dvd_pow_add_one_iff.mp hd)
  have hpow : (2 : ZMod 1093)^a = 2^(a%364) := by
    conv_lhs => rw [←Nat.mod_add_div a 364,pow_add,pow_mul,hperiod,one_pow,mul_one]
  have table : ∀ k : Fin 364, (2 : ZMod 1093)^k.val = -1 → k.val=182 := by decide
  have hres := table ⟨a%364,Nat.mod_lt _ (by decide)⟩ (hpow ▸ sign)
  exact ⟨hres,by simpa only [add_comm 1] using one_add_pow_dvd_of_odd_mul (z:=2) (e0:=182) hres⟩

/-- The cofactor is 2 modulo 3, and all of its prime divisors exceed 4733.
Only the indicated finite trial divisions are needed. -/
private theorem large_residue_divisor :
    ∃ q : ℕ, q.Prime ∧ q%3=2 ∧ 4733<q ∧ q ∣ 2^182+1 := by
  let M : ℕ := 556338525912325157
  have hfactor : M ∣ 2^182+1 := by decide
  obtain ⟨q,hq,hqM,hqr⟩ := exists_prime_mod3 M (by decide)
  have table : (List.range 4734).all (fun d => decide (d<2 ∨ ¬d∣M)) = true := by decide
  have hqbig : 4733<q := by
    by_contra! hsmall
    have h := List.all_eq_true.mp table q (List.mem_range.mpr (by omega))
    have h' : q<2 ∨ ¬q∣M := of_decide_eq_true h
    rcases h' with h | h
    · have := hq.two_le; omega
    · exact h hqM
  exact ⟨q,hq,hqr,hqbig,hqM.trans hfactor⟩

/-- Two of the forced seed primes are in residue class 2 modulo 3 and
larger than 4*1093. Five more concrete residue-2 primes also divide the seed. -/
theorem factors_of_1093 {a : ℕ} (hd : 1093 ∣ 2^a+1) :
    ∃ q : ℕ, q.Prime ∧ q%3=2 ∧ 4733<q ∧ q∣2^a+1 ∧
      ∀ t ∈ ({5,29,53,113,1613,4733} : Finset ℕ), t.Prime ∧ t%3=2 ∧ t∣2^a+1 := by
  have hseed := (seed_182_of_1093 hd).2
  obtain ⟨q,hq,h3,hlarge,hdiv⟩ := large_residue_divisor
  refine ⟨q,hq,h3,hlarge,hdiv.trans hseed,?_⟩
  have tab : ∀ t ∈ ({5,29,53,113,1613,4733} : Finset ℕ),
      t.Prime ∧ t%3=2 ∧ t∣2^182+1 := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with h|h|h|h|h|h <;> subst t <;> decide
  intro t ht
  exact ⟨(tab t ht).1,(tab t ht).2.1,(tab t ht).2.2.trans hseed⟩

theorem tail_of_1093 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : 1093 ∣ 2^padicValNat 2 n+1) :
    2 ≤ (n.primeFactors.filter (fun q => 4*1093<q ∧ q ∣ 2^padicValNat 2 n+1)).card := by
  obtain ⟨q,hq,_,hsize,hqd,hall⟩ := factors_of_1093 hd
  obtain ⟨hs,_,hsd⟩ := hall 4733 (by decide)
  have mem {r : ℕ} (hr : r.Prime) (hlarge : 4*1093<r) (hrd : r ∣ 2^padicValNat 2 n+1) :
      r ∈ n.primeFactors.filter (fun z => 4*1093<z ∧ z ∣ 2^padicValNat 2 n+1) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,hrd.trans (seed_dvd_number hn),hn.2.ne'⟩,
      hlarge,hrd⟩
  exact Finset.one_lt_card_iff.mpr ⟨4733,q,mem hs (by decide) hsd,mem hq (by omega) hqd,by omega⟩

/-- If 1093 itself is repeated in the original fixed-five branch, the seed
forces at least eight distinct repeated primes, two above 4*1093. -/
theorem eight_repeated_of_1093 {a : ℕ} {S : Finset ℕ} (hs : 1093 ∈ S) (hd : 1093 ∣ 2^a+1)
    (h5 : 5∈S) (hS : ∀ c, c.Prime → c%3=2 → c∣2^a+1 → c=5 ∨ c∈S) :
    8 ≤ S.card ∧ 2 ≤ (S.filter (fun q => 4*1093<q ∧ q%3=2 ∧ q∣2^a+1)).card := by
  obtain ⟨q,hq,hq3,hsize,hqd,hall⟩ := factors_of_1093 hd
  have hqs := (hS q hq hq3 hqd).resolve_left (by omega)
  let T : Finset ℕ := {5,29,53,113,1613,4733}
  have hsub : T ⊆ S := by
    intro t ht
    obtain ⟨hp,h3,hdiv⟩ := hall t ht
    exact (hS t hp h3 hdiv).elim (fun he => he ▸ h5) id
  have hcard : T.card=6 := by decide
  have h1093 : 1093 ∉ T := by decide
  have hnew : q ∉ insert 1093 T := by
    simp only [T, Finset.mem_insert,Finset.mem_singleton]
    omega
  have hcnt := Finset.card_le_card (show insert q (insert 1093 T) ⊆ S from
    Finset.insert_subset hqs (Finset.insert_subset hs hsub))
  rw [Finset.card_insert_of_notMem hnew, Finset.card_insert_of_notMem h1093, hcard] at hcnt
  refine ⟨by omega, Finset.one_lt_card_iff.mpr ⟨4733,q,?_,?_,by omega⟩⟩
  · exact Finset.mem_filter.mpr ⟨hsub (by decide),by decide,by decide,(hall _ (by decide)).2.2⟩
  · exact Finset.mem_filter.mpr ⟨hqs,by omega,hq3,hqd⟩
end FixedFivePowerLayers


namespace FixedFivePowerLayers

/-- A repeated seed prime in the exceptional branch of #52004.H1 can have
at most one other seed prime above four times its size only beyond 65535,
apart from the small prime 5. The conclusion uses the actual prime support
of the unitary perfect number. -/
theorem sparse_tail_cutoff {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 4=2) (hp : p.Prime) (h5 : 5<p)
    (hseed : p ∣ 2^padicValNat 2 n+1)
    (hex : p ∣ padicValNat 2 n ∨ p^2 ∣ 2^(p-1)-1)
    (htail : (n.primeFactors.filter (fun q => 4*p<q ∧ q ∣ 2^padicValNat 2 n+1)).card<2) :
    65537 ≤ p := by
  have hfour := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.seed_prime_mod_four
    (by omega : 0<padicValNat 2 n) (by omega : padicValNat 2 n%2=0) hp hseed
  by_contra! hsmall
  have hw := sparse_tail_forces_wieferich hn ha hp h5 hex htail
  obtain rfl : p=1093 := FixedFiveCutoff.checked h5 hfour (by omega) hw
  exact (not_lt_of_ge (tail_of_1093 hn hseed)) htail

end FixedFivePowerLayers

namespace FixedFivePowerLayers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

/-- For primes 5 modulo 8 dividing the binary exponent, both larger witnesses
lie in the repeated-prime set by the original fixed-five support condition. -/
theorem repeated_tail_of_dvd {a p : ℕ} {S : Finset ℕ}
    (ha : a%4=2) (hp : p.Prime) (h5 : 5<p) (hp8 : p%8=5) (hd : p∣a)
    (hS : ∀ q, q.Prime → q%3=2 → q∣2^a+1 → q=5 ∨ q∈S) :
    2 ≤ (S.filter (fun q => 4*p<q ∧ q%3=2 ∧ q∣2^a+1)).card := by
  have ho := hp.odd_of_ne_two (by omega)
  have split := AurifLift.lift_pair (D:=p^0) (by simp) (Or.inl hp8)
  obtain ⟨q,r,hqr,hq,hr⟩ := (AllPrimeLayers.extract hp ho split).2 h5
  have hres := AllPrimeLayers.mod_of_dvd_two_mod_four hd (Nat.odd_iff.mp ho) ha
  have hseed : 2^(2*(p^0*p))+1 ∣ 2^a+1 := by
    simpa only [pow_zero,one_mul,add_comm 1] using one_add_pow_dvd_of_odd_mul (z:=2) hres
  have mem {v : ℕ} (h : v.Prime ∧ v≠2 ∧ v≠5 ∧ v%3=2 ∧
      v∣2^(2*(p^0*p))+1 ∧ ¬v∣2^(2*p^0)+1) :
      v ∈ S.filter (fun q => 4*p<q ∧ q%3=2 ∧ q∣2^a+1) := by
    obtain ⟨hv,h2,hv5,h3,hn,hold⟩ := h
    have large : 4*p ∣ v-1 := by
      simpa using AurifPrimitive.layer_modulus (j:=0) hp hv h2 hn hold
    have hvlo := hv.two_le
    have := Nat.le_of_dvd (by omega : 0<v-1) large
    have hdv := hn.trans hseed
    exact Finset.mem_filter.mpr ⟨(hS v hv h3 hdv).resolve_left hv5,by omega,h3,hdv⟩
  exact Finset.one_lt_card_iff.mpr ⟨q,r,mem hq,mem hr,hqr⟩

/-- In residue class 5 modulo 8, counting only the larger repeated seed primes
already forces both the Wieferich condition and a lower bound of 65541. -/
theorem sparse_repeated_tail {a p : ℕ} {S : Finset ℕ} (ha : a%4=2)
    (hp : p.Prime) (h5 : 5<p) (hp8 : p%8=5) (hbase : p∈S) (hs5 : 5∈S)
    (hseed : p∣2^a+1) (hex : p∣a ∨ p^2∣2^(p-1)-1)
    (hS : ∀ q, q.Prime → q%3=2 → q∣2^a+1 → q=5 ∨ q∈S)
    (ht : (S.filter (fun q => 4*p<q ∧ q%3=2 ∧ q∣2^a+1)).card<2) :
    65541 ≤ p ∧ p^2∣2^(p-1)-1 := by
  have hw := hex.resolve_left (fun hd => (not_lt_of_ge (repeated_tail_of_dvd ha hp h5 hp8 hd hS)) ht)
  refine ⟨?_,hw⟩
  by_contra! hl
  have hp1093 : p=1093 := FixedFiveCutoff.checked h5 (by omega) (by omega) hw
  subst p
  exact (not_lt_of_ge (eight_repeated_of_1093 hbase hseed hs5 hS).2) ht

/-- With at most seven repeated primes, the finite Wieferich exception disappears
throughout the interval. Every exceptional prime there divides the binary exponent. -/
theorem small_exceptional_divides_exponent {a p : ℕ} {S : Finset ℕ} (ha : a%4=2)
    (hp : p.Prime) (h5 : 5<p) (hlt : p<65536) (hbase : p∈S) (hs5 : 5∈S)
    (hseed : p∣2^a+1) (hex : p∣a ∨ p^2∣2^(p-1)-1)
    (hS : ∀ q, q.Prime → q%3=2 → q∣2^a+1 → q=5 ∨ q∈S) (hcard : S.card ≤ 7) :
    p∣a ∧ ¬p^2∣2^(p-1)-1 := by
  have hfour := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.seed_prime_mod_four
    (by omega : 0<a) (by omega : a%2=0) hp hseed
  have hnw : ¬p^2∣2^(p-1)-1 := by
    intro hw
    have he := FixedFiveCutoff.checked h5 hfour hlt hw
    subst p
    have := (eight_repeated_of_1093 hbase hseed hs5 hS).1
    omega
  exact ⟨hex.resolve_right hnw,hnw⟩

end FixedFivePowerLayers
