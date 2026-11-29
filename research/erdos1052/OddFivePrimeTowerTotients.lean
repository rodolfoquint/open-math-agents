import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4

/-!
# Totient divisibility in prime-power towers for Erdős 1052

Suppose n is unitary perfect, 5 is its only repeated odd prime, e = v₅(n) ≥ 6,
and a = v₂(n) is odd. Assume every divisor of a is 1 modulo 6 and a is not
7 modulo 14. For a prime q and k ≥ 1 with qᵏ dividing a, put v = 8 when
q is 3 modulo 4, and v = 4 otherwise. The final theorem proves

  96 · v^(k−1) · q^(k(k+1)/2+1) divides φ(2^(qᵏ)+1).

At the first level, 3 and two distinct primes from reduction #57679 supply
96q². Each proper level has a squarefree cofactor L that is 1 modulo 4 and
coprime to the preceding source. Its totient contributes v times the new
prime-power index. When L is prime, L−1 is 2^(q^(k−1)) times an odd number.
When L is composite, each specified prime factor has a distinct companion of
the same order 2qᵏ. Their two orders both divide the totient as a product.

For every b dividing a, the product of the orders over its nontrivial divisors
divides φ(2ᵇ+1), with an extra factor 2d for every eligible squarefree divisor d.
The analogous product divides φ(n). The prime-specific counts in this file
make the latter divisibility simultaneous across the prime factors of a.

Reduction #57679 by @keithtyser supplies the balance, first-level pair,
proper-layer order and residue data. Reduction #45127 by @witeg4 credits
the mod-eight observation to @aroth01. The mixed squarefree witnesses and
their mod-five counting were developed in the proof linked from #65951 and
desk note #298785. The canonical imports are frozen at commit
461b48cbe33f81465a253e6bd0642c003d5c5522. The uniform height bound remains open.
-/

namespace OddSourceLayers

/-- If B^a+1 is squarefree and the exponent is odd, the index a is coprime
to the entire source. A shared prime would enter once at the lower index
and once more by lifting the exponent. -/
theorem index_coprime_source {B a : ℕ} (ha : Odd a) (hs : Squarefree (B^a+1)) :
    a.Coprime (B^a+1) := by
  by_contra h
  obtain ⟨p,hp,hpa,hpN⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := hp.odd_of_ne_two (by
    rintro rfl
    exact ha.not_two_dvd_nat hpa)
  obtain ⟨k,hk⟩ := hpa
  let x := B^k
  have heq : B^a=x^p := by rw [hk,Nat.mul_comm,pow_mul]
  have hbig : p ∣ x^p+1 := heq ▸ hpN
  have hcast := (ZMod.natCast_eq_zero_iff (x^p+1) p).mpr hbig
  simp only [Nat.cast_add,Nat.cast_pow,Nat.cast_one,ZMod.pow_card] at hcast
  have hsmall : p ∣ x+1 := (ZMod.natCast_eq_zero_iff (x+1) p).mp (by simpa using hcast)
  have hnond : ¬p ∣ x := by
    intro hpx
    exact hp.not_dvd_one ((Nat.dvd_add_right hpx).mp hsmall)
  have hval := padicValNat.pow_add_pow (x:=x) (y:=1) ho hsmall hnond ho
  simp only [one_pow] at hval
  have hone : 1 ≤ padicValNat p (x+1) := one_le_padicValNat_of_dvd (by omega) hsmall
  have hself := one_le_padicValNat_of_dvd hp.ne_zero (dvd_refl p)
  have hd : p^2 ∣ x^p+1 := (padicValNat_dvd_iff_le (by omega : x^p+1 ≠ 0)).mpr (by omega)
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by simpa only [heq,pow_two] using hd)

end OddSourceLayers

/- Residues of squarefree odd binary cyclotomic layers modulo five.
The proof uses Mathlib's cyclotomic expansion identity, simultaneously at
2 and its inverse3 in ZMod5. No unitary-perfect-number hypothesis is used. -/
namespace OddFiveMixedLayer
open Polynomial Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable def evalPair (d : ℕ) : ZMod 5 × ZMod 5 :=
  (eval 2 (cyclotomic (2*d) (ZMod 5)), eval 3 (cyclotomic (2*d) (ZMod 5)))

def residuePair (k : ℕ) : ZMod 5 × ZMod 5 :=
  if k=0 then (3,4) else if k=1 then (3,2) else if k=2 then (4,4) else (1,1)

lemma pow_five_reduce (x : ZMod 5) (hx : x ≠ 0) (p : ℕ) : x^p=x^(p%4) := by
  have h := ZMod.pow_card_sub_one_eq_one hx
  norm_num only at h
  conv_lhs => rw [← Nat.mod_add_div p 4, pow_add, pow_mul, h, one_pow, mul_one]

lemma evalPair_mul {d p : ℕ} (hp : p.Prime) (hodd : Odd p) (hnot : ¬p∣2*d)
    (hA : (evalPair d).1 ≠ 0) (hB : (evalPair d).2 ≠ 0) :
    evalPair (p*d) = if p%4=1 then (1,1) else
      ((evalPair d).2 / (evalPair d).1, (evalPair d).1 / (evalPair d).2) := by
  have hmod : p%4=1 ∨ p%4=3 := by have := Nat.odd_iff.mp hodd; omega
  have h2 := congrArg (eval (2 : ZMod 5))
    (cyclotomic_expand_eq_cyclotomic_mul hp hnot (ZMod 5))
  have h3 := congrArg (eval (3 : ZMod 5))
    (cyclotomic_expand_eq_cyclotomic_mul hp hnot (ZMod 5))
  rw [expand_eval, eval_mul, pow_five_reduce 2 (by decide)] at h2
  rw [expand_eval, eval_mul, pow_five_reduce 3 (by decide)] at h3
  have hind : 2*d*p = 2*(p*d) := by ring
  rw [hind] at h2 h3
  rcases hmod with hmod | hmod
  · rw [if_pos hmod]
    rw [hmod,pow_one] at h2 h3
    apply Prod.ext
    · apply mul_right_cancel₀ hA
      simpa [evalPair] using h2.symm
    · apply mul_right_cancel₀ hB
      simpa [evalPair] using h3.symm
  · rw [if_neg (by omega)]
    rw [hmod,show (2 : ZMod 5)^3=3 by decide] at h2
    rw [hmod,show (3 : ZMod 5)^3=2 by decide] at h3
    apply Prod.ext
    · exact (eq_div_iff hA).mpr (by simpa [evalPair] using h2.symm)
    · exact (eq_div_iff hB).mpr (by simpa [evalPair] using h3.symm)

/-- The full two-evaluation table for distinct odd prime indices. -/
theorem prime_set_evalPair (S : Finset ℕ)
    (hp : ∀ p∈S, p.Prime) (ho : ∀ p∈S, Odd p) :
    evalPair (∏ p∈S,p) =
      if ∃ p∈S,p%4=1 then (1,1) else residuePair S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num [evalPair,residuePair,cyclotomic_two]
  | @insert p S hnot ih =>
    have hpS : ∀q∈S,q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hoS : ∀q∈S,Odd q := fun q hq => ho q (mem_insert_of_mem hq)
    have hpp := hp p (mem_insert_self _ _)
    have hop := ho p (mem_insert_self _ _)
    have ih' := ih hpS hoS
    have hz : (∏q∈S,q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hpS q hq).ne_zero)
    have hn : ¬p∣2*(∏q∈S,q) := by
      intro h
      rcases hpp.dvd_mul.mp h with h2 | hprod
      · have he : p=2 := (Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hpp.ne_one
        subst p
        norm_num at hop
      · have hm := Nat.mem_primeFactors.mpr ⟨hpp,hprod,hz⟩
        rw [Nat.primeFactors_prod hpS] at hm
        exact hnot hm
    have hA : (evalPair (∏q∈S,q)).1 ≠ 0 := by
      rw [ih']; unfold residuePair; split_ifs <;> norm_num <;> decide
    have hB : (evalPair (∏q∈S,q)).2 ≠ 0 := by
      rw [ih']; unfold residuePair; split_ifs <;> norm_num <;> decide
    rw [prod_insert hnot,evalPair_mul hpp hop hn hA hB,ih',card_insert_of_notMem hnot]
    by_cases hex : ∃q∈S,q%4=1
    · simp [hex]
    · have hex' : (∃q∈insert p S,q%4=1) ↔ p%4=1 := by simp [hex]
      simp only [hex,if_false,hex']
      split_ifs with hmod
      · rfl
      · by_cases h0 : S.card=0
        · norm_num [residuePair,h0]
          constructor <;> apply (div_eq_iff (by decide)).mpr <;> decide
        · by_cases h1 : S.card=1
          · norm_num [residuePair,h1]
            constructor <;> apply (div_eq_iff (by decide)).mpr <;> decide
          · by_cases h2 : S.card=2
            · norm_num [residuePair,h2]
              decide
            · have hs : 3 ≤ S.card := by omega
              norm_num [residuePair,h0,h1,h2,show S.card+1≠0 by omega,
                show S.card+1≠1 by omega,show S.card+1≠2 by omega]

/-- A mixed layer stabilizes at residue one if it has three distinct prime
indices, or if one of its indices is one modulo four. -/
theorem prime_set_residue_one (S : Finset ℕ)
    (hp : ∀p∈S,p.Prime) (ho : ∀p∈S,Odd p)
    (h : 3≤S.card ∨ ∃p∈S,p%4=1) :
    eval 2 (cyclotomic (2*(∏p∈S,p)) (ZMod 5))=1 := by
  change (evalPair (∏p∈S,p)).1=1
  rw [prime_set_evalPair S hp ho]
  split_ifs with hex
  · rfl
  · have hc : 3≤S.card := h.resolve_right hex
    simp [residuePair,show S.card≠0 by omega,show S.card≠1 by omega,show S.card≠2 by omega]


/-- Squarefree-number form of the complete residue table. -/
theorem squarefree_evalPair {d : ℕ} (hs : Squarefree d) (ho : Odd d) :
    evalPair d = if ∃p∈d.primeFactors,p%4=1 then (1,1)
      else residuePair d.primeFactors.card := by
  have hp : ∀p∈d.primeFactors,p.Prime := fun p h => (Nat.mem_primeFactors.mp h).1
  have hpodd : ∀p∈d.primeFactors,Odd p := by
    intro p h
    exact ho.of_dvd_nat (Nat.mem_primeFactors.mp h).2.1
  simpa only [Nat.prod_primeFactors_of_squarefree hs] using
    prime_set_evalPair d.primeFactors hp hpodd

/-- At least three distinct prime factors, or one factor one modulo four,
force the binary cyclotomic layer to be one modulo five. -/
theorem squarefree_residue_one {d : ℕ} (hs : Squarefree d) (ho : Odd d)
    (h : 3≤d.primeFactors.card ∨ ∃p∈d.primeFactors,p%4=1) :
    eval 2 (cyclotomic (2*d) (ZMod 5))=1 := by
  have hp : ∀p∈d.primeFactors,p.Prime := fun p h => (Nat.mem_primeFactors.mp h).1
  have hpodd : ∀p∈d.primeFactors,Odd p := fun p h =>
    ho.of_dvd_nat (Nat.mem_primeFactors.mp h).2.1
  simpa only [Nat.prod_primeFactors_of_squarefree hs] using
    prime_set_residue_one d.primeFactors hp hpodd h

/-- The exceptional mixed case consists of two primes, both three modulo four. -/
theorem squarefree_two_residue_four {d : ℕ} (hs : Squarefree d) (ho : Odd d)
    (hc : d.primeFactors.card=2) (h : ∀p∈d.primeFactors,p%4=3) :
    eval 2 (cyclotomic (2*d) (ZMod 5))=4 := by
  change (evalPair d).1=4
  rw [squarefree_evalPair hs ho]
  have hn : ¬∃p∈d.primeFactors,p%4=1 := by
    rintro ⟨p,hp,h1⟩
    have := h p hp
    omega
  rw [if_neg hn]
  simp [residuePair,hc]


/-- Integer evaluation form, convenient for arithmetic layer products. -/
theorem squarefree_int_mod_five {d : ℕ} (hs : Squarefree d) (ho : Odd d)
    (h : 3≤d.primeFactors.card ∨ ∃p∈d.primeFactors,p%4=1) :
    eval (2 : ℤ) (cyclotomic (2*d) ℤ) % 5=1 := by
  have he := eval_intCast_map (Int.castRingHom (ZMod 5)) (cyclotomic (2*d) ℤ) 2
  simp only [map_cyclotomic,Int.coe_castRingHom,Int.cast_ofNat] at he
  have hz : (Int.castRingHom (ZMod 5)) (eval (2 : ℤ) (cyclotomic (2*d) ℤ))=1 := by
    simpa only [Int.coe_castRingHom] using he.symm.trans (squarefree_residue_one hs ho h)
  have hm := (ZMod.intCast_eq_intCast_iff' _ 1 5).mp hz
  simpa using hm

/-- Positive layer form. Absolute values introduce no sign ambiguity because
cyclotomic polynomials are positive at two. -/
theorem squarefree_natAbs_mod_five {d : ℕ} (hs : Squarefree d) (ho : Odd d)
    (h : 3≤d.primeFactors.card ∨ ∃p∈d.primeFactors,p%4=1) :
    (eval (2 : ℤ) (cyclotomic (2*d) ℤ)).natAbs % 5=1 := by
  have hpos := cyclotomic_pos' (2*d) (show (1 : ℤ)<2 by norm_num)
  have hm := squarefree_int_mod_five hs ho h
  have hn := Int.natCast_natAbs (eval (2 : ℤ) (cyclotomic (2*d) ℤ))
  rw [abs_of_pos hpos] at hn
  have hc : ((eval (2 : ℤ) (cyclotomic (2*d) ℤ)).natAbs : ℤ)%5=1 := by rw [hn]; exact hm
  exact_mod_cast hc

end OddFiveMixedLayer

/-
The mod-eight squarefree layer and its special prime are from reduction #45127
(@witeg4, crediting @aroth01). Reduction #57679 by @keithtyser supplies the
sole-five residue restrictions and the 200000 endpoint sieve. We distinguish
the order of each mixed divisor and retain both the residue and size information.
-/
namespace MixedFiveLayers
open Finset Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4

noncomputable def layer (d : ℕ) : ℕ := ((cyclotomic (2*d) ℤ).eval 2).toNat

theorem layer_cast (d : ℕ) : (layer d : ℤ) = (cyclotomic (2*d) ℤ).eval 2 :=
  Int.toNat_of_nonneg (cyclotomic_pos' _ (by decide : 1 < (2:ℤ))).le

theorem layer_pos (d : ℕ) : 0 < layer d := by
  have h := cyclotomic_pos' (2*d) (by decide : 1 < (2:ℤ))
  rw [← layer_cast] at h
  exact_mod_cast h

theorem dvd_layer_iff {p d : ℕ} : p ∣ layer d ↔ (p:ℤ) ∣ (cyclotomic (2*d) ℤ).eval 2 := by
  rw [← layer_cast]; exact_mod_cast Iff.rfl

theorem layer_hits {a d p : ℕ} (ha : Odd a) (hd : d ∣ a) (h : p ∣ layer d) :
    p ∣ 2^a+1 := UnitaryCyclo.reaches_seed ha hd (dvd_layer_iff.mp h)

theorem source_squarefree {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) : Squarefree (2^a+1) := by
  obtain ⟨_,_,_,_,sq,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) E
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp h
  have hd := (dvd_mul_right p p).trans h
  have htwo : p ≠ 2 := by
    rintro rfl
    have he := dvd_pow_self 2 ha.pos.ne'
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right he).mp hd)
  have hfive : p ≠ 5 := by
    rintro rfl
    have he := OddFiveCompanion.pow_two_odd_mod_five ha
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  exact sq p hp htwo (by simpa using hfive) h

/-- Squarefreeness eliminates the primes dividing the index, leaving exact order
in every cyclotomic layer. This is the general order argument used in #43535
and #45127, specialized to a squarefree dyadic source. -/
theorem layer_order {a d p : ℕ} (ha : Odd a) (hs : Squarefree (2^a+1))
    (hd : d ∣ a) (hp : p.Prime) (h : p ∣ layer d) : orderOf (2:ZMod p) = 2*d := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hdya := layer_hits ha hd h
  have cop := OddSourceLayers.index_coprime_source ha hs
  have hbad : ¬p ∣ 2*d := by
    intro dv
    rcases hp.dvd_mul.mp dv with D|D
    · have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp D
      subst p
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 ha.pos.ne')).mp hdya)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,D.trans hd,hdya⟩) cop
  let _ : NeZero ((2*d:ℕ):ZMod p) := ⟨fun z => hbad ((ZMod.natCast_eq_zero_iff _ _).mp z)⟩
  symm
  apply IsPrimitiveRoot.eq_orderOf
  apply Polynomial.isRoot_cyclotomic_iff.mp
  change (cyclotomic (2*d) (ZMod p)).eval 2=0
  have lift := Polynomial.eval_intCast_map (Int.castRingHom (ZMod p)) (cyclotomic (2*d) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at lift
  simpa using lift.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_layer_iff.mp h))

theorem layer_ne_three {d p : ℕ} (hd : 1 < d) (hord : orderOf (2:ZMod p)=2*d) : p ≠ 3 := by
  rintro rfl
  have h : orderOf (2:ZMod 3)=2 := orderOf_eq_prime (by decide) (by decide)
  omega

/-- The actual special prime has order indexed by the full mixed divisor,
even when the same index contains several distinct prime divisors. -/
theorem primary {P S : Finset ℕ} {a e : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) (hdiv : ∀ d, d ∣ a → d%6=1) (h14 : a%14≠7)
    (hS : ∀ q ∈ S, q.Prime ∧ q≠2) (hd : (∏ q ∈ S,q) ∣ a) (hbig : 1 < ∏ q ∈ S,q) :
    ∃ p ∈ P, p.Prime ∧ p ∣ layer (∏ q ∈ S,q) ∧
      orderOf (2:ZMod p)=2*(∏ q ∈ S,q) ∧ p%120=19 ∧ 200000 < p := by
  let d := ∏ q ∈ S,q
  have hdodd : Odd d := (Nat.odd_mul.mp (show Odd (d*(a/d)) by
    rwa [Nat.mul_div_cancel' hd])).1
  obtain ⟨p,hp,hc,h8⟩ := CyclotomicEight.special ha hd (CyclotomicEight.squarefree_residue S hS)
  have hit := dvd_layer_iff.mpr hc
  have ord := layer_order ha (source_squarefree hP E ha) hd hp hit
  have atd := layer_hits hdodd (dvd_refl d) hit
  have info := OddFiveEndpoint.endpoint_residue hP E ha hd hp atd (layer_ne_three hbig ord) h8
  have high := OddFiveEndpointSieve.endpoint_gt_200000 hP E ha hdiv h14 info.1 (layer_hits ha hd hit) info.2
  exact ⟨p,info.1,hp,hit,ord,info.2,high⟩

/-- If this layer avoids 4 mod 5 and is 3 mod 8, its factorization cannot be
contained in the two-element subgroup {1,19} modulo 40. A second prime
therefore has the same full order and a different residue profile. -/
theorem companion {P : Finset ℕ} {a e d : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) (hd : d ∣ a) (hbig : 1 < d)
    (h8 : layer d%8=3) (h5 : layer d%5≠4) :
    ∃ p ∈ P, p.Prime ∧ p ∣ layer d ∧ orderOf (2:ZMod p)=2*d ∧ p%8=1 ∧ p%5≠1 := by
  have hdodd : Odd d := (Nat.odd_mul.mp (show Odd (d*(a/d)) by
    rwa [Nat.mul_div_cancel' hd])).1
  by_contra! no
  have classes (p : ℕ) (hm : p ∈ (layer d).primeFactorsList) : p%40=1 ∨ p%40=19 := by
    have hp := Nat.prime_of_mem_primeFactorsList hm
    have hit := Nat.dvd_of_mem_primeFactorsList hm
    have ord := layer_order ha (source_squarefree hP E ha) hd hp hit
    have atd := layer_hits hdodd (dvd_refl d) hit
    have src := layer_hits ha hd hit
    obtain h1|h3 := OddFiveEndpoint.o25_prime_dvd_two_pow_odd_add_one hp hdodd atd
    · have h2 : p≠2 := by omega
      have h5' : p≠5 := by omega
      have mem := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
        hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) E).2.1
        p hp h2 (by simpa using h5') src
      have hp5 := no p mem hp hit ord h1
      omega
    · have info := OddFiveEndpoint.endpoint_residue hP E ha hd hp atd (layer_ne_three hbig ord) h3
      omega
  have limit := OddFiveCompanion.prod_mod_forty _ classes
  rw [Nat.prod_primeFactorsList (layer_pos d).ne'] at limit
  omega

end MixedFiveLayers

/- Prime witnesses and exact residue tests at mixed dyadic cyclotomic indices. -/
namespace MixedFiveLayers
open Finset Polynomial
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4
open scoped Classical

/-- Distinct indices cannot share a selected prime, since its order determines
the index. Each prime at this index also divides the dyadic source. -/
theorem prime_data {P : Finset ℕ} {a e d p : ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q≠2)
    (E : (2^a+1)*(1+5^e)*∏ q ∈ P,(q+1) = 2^(a+1)*5^e*∏ q ∈ P,q)
    (ha : Odd a) (hdiv : ∀ i, i ∣ a → i%6=1) (h14 : a%14≠7)
    (hd : d ∣ a) (hbig : 1 < d) (hp : p.Prime) (hit : p ∣ layer d) :
    p ∈ P ∧ orderOf (2:ZMod p)=2*d ∧
      p ∉ ({3,79,127,199,499}:Finset ℕ) := by
  have ho := ha.of_dvd_nat hd
  have atd := layer_hits ho (dvd_refl d) hit
  have atA := layer_hits ha hd hit
  have ord := layer_order ha (source_squarefree hP E ha) hd hp hit
  obtain h1|h3 := OddFiveEndpoint.o25_prime_dvd_two_pow_odd_add_one hp ho atd
  · have h2 : p ≠ 2 := by omega
    have h5 : p ≠ 5 := by omega
    have mem := (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
      hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) E).2.1
      p hp h2 (by simpa using h5) atA
    refine ⟨mem,ord,?_⟩
    simp only [mem_insert,mem_singleton]
    omega
  · have info := OddFiveEndpoint.endpoint_residue hP E ha hd hp atd (layer_ne_three hbig ord) h3
    have high := OddFiveEndpointSieve.endpoint_gt_200000 hP E ha hdiv h14 info.1 atA info.2
    refine ⟨info.1,ord,?_⟩
    simp only [mem_insert,mem_singleton]
    omega

theorem arbitrary_prime {P : Finset ℕ} {a e d : ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q≠2)
    (E : (2^a+1)*(1+5^e)*∏ q ∈ P,(q+1) = 2^(a+1)*5^e*∏ q ∈ P,q)
    (ha : Odd a) (hdiv : ∀ i, i ∣ a → i%6=1) (h14 : a%14≠7)
    (hd : d ∣ a) (hbig : 1 < d) :
    ∃ p ∈ P, p.Prime ∧ p ∣ layer d ∧ orderOf (2:ZMod p)=2*d ∧
      p ∉ ({3,79,127,199,499}:Finset ℕ) := by
  have pos := sub_one_lt_natAbs_cyclotomic_eval (q:=2) (by omega : 1 < 2*d) (by decide)
  have habs : ((cyclotomic (2*d) ℤ).eval 2).natAbs = layer d := by
    rw [←layer_cast]; simp
  change 1 < ((cyclotomic (2*d) ℤ).eval 2).natAbs at pos
  rw [habs] at pos
  obtain ⟨p,hp,hit⟩ := Nat.exists_prime_and_dvd (by omega : layer d ≠ 1)
  have info := prime_data hP E ha hdiv h14 hd hbig hp hit
  exact ⟨p,info.1,hp,hit,info.2.1,info.2.2⟩

theorem primeFactors_odd {d : ℕ} (ho : Odd d) : ∀p∈d.primeFactors, p.Prime ∧ p≠2 := by
  intro p h
  exact ⟨(Nat.mem_primeFactors.mp h).1,fun he => ho.not_two_dvd_nat (he ▸ (Nat.mem_primeFactors.mp h).2.1)⟩

theorem primary_at {P : Finset ℕ} {a e d : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) (hdiv : ∀ i, i ∣ a → i%6=1) (h14 : a%14≠7)
    (hd : d ∣ a) (hs : Squarefree d) (hbig : 1 < d) :
    ∃ p ∈ P, p.Prime ∧ p ∣ layer d ∧ orderOf (2:ZMod p)=2*d ∧ p%120=19 ∧ 200000 < p := by
  have prod := Nat.prod_primeFactors_of_squarefree hs
  simpa only [prod] using primary hP E ha hdiv h14 (primeFactors_odd (ha.of_dvd_nat hd))
    (by simpa only [prod] using hd) (by simpa only [prod] using hbig)

/-- A squarefree divisor has a guaranteed companion unless its support consists
of precisely two primes that are both three modulo four. -/
def eligible (d : ℕ) : Prop := d.primeFactors.card ≠ 2 ∨ ∃p∈d.primeFactors,p%4=1

theorem layer_mod_eight {d : ℕ} (hs : Squarefree d) (ho : Odd d) : layer d%8=3 := by
  have hz := CyclotomicEight.squarefree_residue d.primeFactors (primeFactors_odd ho)
  rw [Nat.prod_primeFactors_of_squarefree hs] at hz
  have hcast : (layer d : ZMod 8)=3 := by
    have h := (CyclotomicEight.value_cast d).trans hz
    simpa only [←layer_cast, Int.cast_natCast] using h
  exact (ZMod.natCast_eq_natCast_iff _ 3 8).mp hcast

theorem layer_mod_five {d : ℕ} (hs : Squarefree d) (ho : Odd d) (elig : eligible d) :
    layer d%5 ≠ 4 := by
  intro h
  have cast4 : (layer d : ZMod 5)=4 := (ZMod.natCast_eq_natCast_iff _ 4 5).mpr h
  have hm := Polynomial.eval_intCast_map (Int.castRingHom (ZMod 5)) (cyclotomic (2*d) ℤ) 2
  rw [Polynomial.map_cyclotomic_int] at hm
  have bridge : (cyclotomic (2*d) (ZMod 5)).eval 2 = (layer d:ZMod 5) := by
    simpa only [Int.cast_ofNat,Int.coe_castRingHom,←layer_cast,Int.cast_natCast] using hm
  have table := congrArg Prod.fst (OddFiveMixedLayer.squarefree_evalPair hs ho)
  change (cyclotomic (2*d) (ZMod 5)).eval 2 = _ at table
  rw [bridge,cast4] at table
  by_cases h1 : ∃ p∈d.primeFactors,p%4=1
  · rw [if_pos h1] at table
    exact (by decide : (4:ZMod 5)≠1) table
  · rw [if_neg h1] at table
    have h2 := elig.resolve_right h1
    unfold OddFiveMixedLayer.residuePair at table
    by_cases h0 : d.primeFactors.card=0
    · simp [h0] at table
      exact (by decide : (4:ZMod 5)≠3) table
    · by_cases hone : d.primeFactors.card=1
      · simp [hone] at table
        exact (by decide : (4:ZMod 5)≠3) table
      · simp [h0,hone,h2] at table
        exact (by decide : (4:ZMod 5)≠1) table

theorem companion_at {P : Finset ℕ} {a e d : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) (hd : d ∣ a) (hs : Squarefree d) (hbig : 1 < d) (elig : eligible d) :
    ∃ p ∈ P, p.Prime ∧ p ∣ layer d ∧ orderOf (2:ZMod p)=2*d ∧ p%8=1 ∧ p%5≠1 :=
  companion hP E ha hd hbig (layer_mod_eight hs (ha.of_dvd_nat hd))
    (layer_mod_five hs (ha.of_dvd_nat hd) elig)

end MixedFiveLayers

/- Physical input package for the sole-repeated-five, odd binary-exponent branch.
Uses @keithtyser's merged #57679 balance, exponent lower bound and forcedFour;
the underlying unitary product and simple-factor rules are from the credited
registered ancestors. No new finite sieve or analytic estimate is asserted. -/
namespace OddFivePhysical
open Finset

/-- The five component together with every simple odd component is a genuine
subproduct of the unitary-divisor sum. -/
theorem five_simple_product_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) :
    (1+5^n.factorization 5) *
      (∏p∈(n.primeFactors.erase 2).erase 5,(p+1)) ∣ 2*n := by
  classical
  let P := (n.primeFactors.erase 2).erase 5
  have h5sq : 5^2∣n := ((hs 5).mpr rfl).2.2
  have h5dvd : 5∣n := (dvd_pow_self 5 (by decide)).trans h5sq
  have h5mem : 5∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide,h5dvd,hn.2.ne'⟩
  have h5not : 5∉P := notMem_erase 5 _
  have simple :=
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hs).2
  have hsub : insert 5 P ⊆ n.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact h5mem
    · exact mem_of_mem_erase (mem_of_mem_erase hp)
  have hprod : (1+5^n.factorization 5) * (∏p∈P,(p+1)) =
      ∏p∈insert 5 P, (1+p^n.factorization p) := by
    rw [prod_insert h5not]
    congr 1
    apply prod_congr rfl
    intro p hp
    obtain ⟨hp5,hp'⟩ := mem_erase.mp hp
    have hpmem := mem_of_mem_erase hp'
    rw [simple p hpmem (ne_of_mem_erase hp') hp5,pow_one,add_comm]
  change (1+5^n.factorization 5)*(∏p∈P,(p+1))∣2*n
  rw [hprod,← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  exact prod_dvd_prod_of_subset _ _ _ hsub

/-- All physical hypotheses needed by the endpoint assignment/budget argument.
In particular the literal core and entire five-plus-simple component product
are established from actual unitary perfection, not assumed independently. -/
theorem endpoint_data {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (he : 6≤n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀d,d∣padicValNat 2 n → d%6=1) (h14 : padicValNat 2 n%14≠7) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    let P := (n.primeFactors.erase 2).erase 5
    (∀p∈P,p.Prime ∧ p≠2) ∧ 5∉P ∧ 13≤a ∧
      ((2^a+1)*(1+5^e)*(∏p∈P,(p+1))=2^(a+1)*5^e*(∏p∈P,p)) ∧
      ({3,79,127,199,499}:Finset ℕ)⊆P ∧
      (1+5^e)*(∏p∈P,(p+1))∣2*n := by
  classical
  dsimp only
  obtain ⟨hP,h5,E⟩ := OddFiveStructure.odd_balance hn hs
  have hlo := OddFiveStructure.exponent_at_least_thirteen hP E ha hd h14
  have h3 := (OddFiveStructure.three_budget hP E ha).1
  obtain ⟨h79,h127,h199,h499⟩ := OMA.OddFive.forcedFour hn hs he (by omega) ha
  have memP (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hp5 : p≠5) (hpn : p∣n) :
      p∈(n.primeFactors.erase 2).erase 5 :=
    mem_erase.mpr ⟨hp5,mem_erase.mpr ⟨hp2,Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩⟩⟩
  refine ⟨hP,h5,hlo,E,?_,five_simple_product_dvd hn hs⟩
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h3
  · exact memP 79 (by norm_num) (by decide) (by decide) h79
  · exact memP 127 (by norm_num) (by decide) (by decide) h127
  · exact memP 199 (by norm_num) (by decide) (by decide) h199
  · exact memP 499 (by norm_num) (by decide) (by decide) h499

end OddFivePhysical

/- Counts of squarefree index supports containing a specified prime.
The squarefree-index mechanism is credited to @witeg4, PR #45127;
this file is only its target-specific finite combinatorics. It does not
construct order witnesses or assert divisibility of a unitary-perfect number. -/

namespace TargetPrimeCount
open Finset

theorem card_subsets_containing {α : Type*} [DecidableEq α]
    (P : Finset α) {q : α} (hq : q ∈ P) :
    (P.powerset.filter (fun S => q ∈ S)).card = 2 ^ (P.card - 1) := by
  classical
  have he : P.powerset.filter (fun S => q ∈ S) =
      (P.erase q).powerset.image (insert q) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hS,hqS⟩
      exact ⟨S.erase q, erase_subset_erase q hS, insert_erase hqS⟩
    · rintro ⟨T,hT,rfl⟩
      exact ⟨insert_subset hq (hT.trans (erase_subset _ _)), mem_insert_self _ _⟩
  rw [he, card_image_of_injOn, card_powerset, card_erase_of_mem hq]
  intro S hS T hT h
  have hs : q ∉ S := fun hs => notMem_erase q P ((mem_powerset.mp hS) hs)
  have ht : q ∉ T := fun ht => notMem_erase q P ((mem_powerset.mp hT) ht)
  have e := congrArg (fun U : Finset α => U.erase q) h
  simpa [hs,ht] using e

theorem card_bad_pairs (P : Finset ℕ) {q : ℕ} (hq : q ∈ P) :
    (P.powerset.filter (fun S => q ∈ S ∧ S.card = 2 ∧ ∀ p ∈ S, p % 4 = 3)).card =
      if q % 4 = 3 then (P.filter (fun p => p % 4 = 3)).card - 1 else 0 := by
  classical
  let R := P.filter (fun p => p % 4 = 3)
  have he : P.powerset.filter (fun S => q ∈ S ∧ S.card = 2 ∧ ∀ p ∈ S, p % 4 = 3) =
      (R.powersetCard 2).filter (fun S => ({q} : Finset ℕ) ⊆ S) := by
    ext S
    simp only [mem_filter, mem_powerset, mem_powersetCard, singleton_subset_iff]
    constructor
    · rintro ⟨hS,hqS,hc,hm⟩
      exact ⟨⟨fun p hp => mem_filter.mpr ⟨hS hp,hm p hp⟩,hc⟩,hqS⟩
    · rintro ⟨⟨hS,hc⟩,hqS⟩
      exact ⟨fun p hp => (mem_filter.mp (hS hp)).1,hqS,hc,
        fun p hp => (mem_filter.mp (hS hp)).2⟩
  rw [he]
  by_cases h : q % 4 = 3
  · rw [if_pos h]
    have hsub : ({q} : Finset ℕ) ⊆ R := singleton_subset_iff.mpr (mem_filter.mpr ⟨hq,h⟩)
    simpa only [card_singleton, Nat.reduceSub, Nat.choose_one_right, R] using
      card_filter_powersetCard_subset ({q} : Finset ℕ) R 2 hsub (by simp)
  · rw [if_neg h]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hs,hqS⟩ := mem_filter.mp hS
    exact h (mem_filter.mp ((mem_powersetCard.mp hs).1 (hqS (by simp)))).2

theorem support_companion_card_add (P : Finset ℕ) {q : ℕ} (hq : q ∈ P)
    (hodd : ∀ p ∈ P, Odd p) :
    (P.powerset.filter (fun S => q ∈ S ∧
      (S.card ≠ 2 ∨ ∃ p ∈ S, p % 4 = 1))).card +
      (if q % 4 = 3 then (P.filter (fun p => p % 4 = 3)).card - 1 else 0) =
      2 ^ (P.card - 1) := by
  classical
  let T := P.powerset.filter (fun S => q ∈ S)
  let G := fun S : Finset ℕ => S.card ≠ 2 ∨ ∃ p ∈ S, p % 4 = 1
  have hbad : T.filter (fun S => ¬ G S) =
      P.powerset.filter (fun S => q ∈ S ∧ S.card = 2 ∧ ∀ p ∈ S, p % 4 = 3) := by
    ext S
    simp only [T, mem_filter]
    constructor
    · rintro ⟨⟨hS,hqS⟩,hn⟩
      have hn' : S.card = 2 ∧ ∀ p ∈ S, p % 4 ≠ 1 := by simpa [G] using hn
      refine ⟨hS,hqS,hn'.1,fun p hp => ?_⟩
      have ho := Nat.odd_iff.mp (hodd p ((mem_powerset.mp hS) hp))
      have hn1 := hn'.2 p hp
      omega
    · rintro ⟨hS,hqS,hc,hm⟩
      refine ⟨⟨hS,hqS⟩,?_⟩
      simp only [G, not_or, not_not, not_exists, not_and]
      exact ⟨hc,fun p hp => by have := hm p hp; omega⟩
  have h := card_filter_add_card_filter_not (s := T) G
  rw [hbad, card_bad_pairs P hq] at h
  simpa [T, G, filter_filter, and_assoc, card_subsets_containing P hq] using h

theorem card_squarefree_support_filter {a : ℕ} (ha : 0 < a)
    (F : Finset ℕ → Prop) [DecidablePred F] :
    ((a.divisors.filter Squarefree).filter (fun d => F d.primeFactors)).card =
      (a.primeFactors.powerset.filter F).card := by
  classical
  apply card_bij (fun d _ => d.primeFactors)
  · intro d hd
    obtain ⟨hd,Fd⟩ := mem_filter.mp hd
    obtain ⟨hdiv,hsq⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,Fd⟩
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.dvd_of_mem_primeFactors hp).trans (Nat.dvd_of_mem_divisors hdiv),ha.ne'⟩
  · intro d hd e he heq
    have ds := (mem_filter.mp (mem_filter.mp hd).1).2
    have es := (mem_filter.mp (mem_filter.mp he).1).2
    rw [← Nat.prod_primeFactors_of_squarefree ds,
      ← Nat.prod_primeFactors_of_squarefree es, heq]
  · intro S hS
    obtain ⟨hS,FS⟩ := mem_filter.mp hS
    have hsub := mem_powerset.mp hS
    have hp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hsub hp)
    have pf : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod hp
    have sq : Squarefree (∏ p ∈ S, p) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp' r hr hpr => ?_)
        (fun p hp' => (hp p hp').squarefree)
      change IsRelPrime p r
      rw [← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (hp p hp') (hp r hr)).mpr hpr
    have dvd : (∏ p ∈ S, p) ∣ a :=
      (prod_dvd_prod_of_subset S a.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd a)
    refine ⟨∏ p ∈ S,p,mem_filter.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd,ha.ne'⟩,sq⟩,?_⟩,pf⟩
    simpa only [pf] using FS

theorem target_filter_eq {a q : ℕ} (hq : q.Prime) :
    ((a.divisors.filter Squarefree).erase 1).filter (fun d => q ∣ d) =
      (a.divisors.filter Squarefree).filter (fun d => q ∈ d.primeFactors) := by
  classical
  ext d
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨hne,hd⟩,hqd⟩
    have hs := hd.2
    exact ⟨hd,Nat.mem_primeFactors.mpr ⟨hq,hqd,hs.ne_zero⟩⟩
  · rintro ⟨hd,hqd⟩
    refine ⟨⟨?_,hd⟩,Nat.dvd_of_mem_primeFactors hqd⟩
    intro h
    subst d
    simp at hqd

theorem target_primary_card {a q : ℕ} (ha : 0 < a) (hq : q.Prime) (hqa : q ∣ a) :
    (((a.divisors.filter Squarefree).erase 1).filter (fun d => q ∣ d)).card =
      2 ^ (a.primeFactors.card - 1) := by
  rw [target_filter_eq hq, card_squarefree_support_filter ha (fun S => q ∈ S)]
  exact card_subsets_containing _ (Nat.mem_primeFactors.mpr ⟨hq,hqa,ha.ne'⟩)

theorem target_companion_card_add {a q : ℕ} (ha : 0 < a) (ho : Odd a)
    (hq : q.Prime) (hqa : q ∣ a) :
    (((a.divisors.filter Squarefree).erase 1).filter (fun d => q ∣ d ∧
      (d.primeFactors.card ≠ 2 ∨ ∃ p ∈ d.primeFactors, p % 4 = 1))).card +
      (if q % 4 = 3 then (a.primeFactors.filter (fun p => p % 4 = 3)).card - 1 else 0) =
      2 ^ (a.primeFactors.card - 1) := by
  classical
  have he : ((a.divisors.filter Squarefree).erase 1).filter (fun d => q ∣ d ∧
      (d.primeFactors.card ≠ 2 ∨ ∃ p ∈ d.primeFactors, p % 4 = 1)) =
      (a.divisors.filter Squarefree).filter (fun d => q ∈ d.primeFactors ∧
      (d.primeFactors.card ≠ 2 ∨ ∃ p ∈ d.primeFactors, p % 4 = 1)) := by
    rw [← filter_filter, target_filter_eq hq, filter_filter]
  rw [he, card_squarefree_support_filter ha
    (fun S => q ∈ S ∧ (S.card ≠ 2 ∨ ∃ p ∈ S, p % 4 = 1))]
  exact support_companion_card_add _ (Nat.mem_primeFactors.mpr ⟨hq,hqa,ha.ne'⟩)
    (fun p hp => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))

theorem target_total_card {a q : ℕ} (ha : 0 < a) (ho : Odd a)
    (hq : q.Prime) (hqa : q ∣ a) :
    (((a.divisors.filter Squarefree).erase 1).filter (fun d => q ∣ d)).card +
    (((a.divisors.filter Squarefree).erase 1).filter (fun d => q ∣ d ∧
      (d.primeFactors.card ≠ 2 ∨ ∃ p ∈ d.primeFactors, p % 4 = 1))).card =
      2 ^ a.primeFactors.card -
      (if q % 4 = 3 then (a.primeFactors.filter (fun p => p % 4 = 3)).card - 1 else 0) := by
  have h := target_companion_card_add ha ho hq hqa
  have hpos : 0 < a.primeFactors.card := card_pos.mpr
    ⟨q,Nat.mem_primeFactors.mpr ⟨hq,hqa,ha.ne'⟩⟩
  have hp : 2 ^ a.primeFactors.card = 2 * 2 ^ (a.primeFactors.card - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  rw [target_primary_card ha hq hqa, hp]
  omega

end TargetPrimeCount

/- Each selected odd prime contributes its multiplicative order to Euler's totient.
The indices in the two families may coincide, while the witnessing primes are disjoint. -/

namespace MixedFiveTotient
open Finset MixedFiveLayers
open scoped Classical

/-- Distinct odd primes in the modulus can pay for a product of exact orders. -/
theorem orders_dvd_totient {n : ℕ} (U : Finset ℕ) (hU : U ⊆ n.primeFactors)
    (hodd : ∀ p ∈ U, p ≠ 2) :
    (∏ p ∈ U, orderOf (2 : ZMod p)) ∣ n.totient := by
  have atPrime (p : ℕ) (hp : p ∈ U) : orderOf (2 : ZMod p) ∣ p - 1 := by
    have hprime := Nat.prime_of_mem_primeFactors (hU hp)
    let _ : Fact (p.Prime) := ⟨hprime⟩
    apply ZMod.orderOf_dvd_card_sub_one
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hodd p hp ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h)
  rw [Nat.totient_eq_div_primeFactors_mul n]
  exact (prod_dvd_prod_of_dvd _ _ atPrime).trans
    ((prod_dvd_prod_of_subset U n.primeFactors (fun p => p - 1) hU).trans
      (dvd_mul_left _ _))

private theorem select_on (T : Finset ℕ) (F : ℕ → ℕ → Prop)
    (ex : ∀ d ∈ T, ∃ p, F d p) : ∃ f : ℕ → ℕ, ∀ d ∈ T, F d (f d) := by
  classical
  refine ⟨fun d => if h : d ∈ T then (ex d h).choose else 0, ?_⟩
  intro d h
  simpa only [dif_pos h] using (ex d h).choose_spec

private theorem injective_orders {T : Finset ℕ} {f : ℕ → ℕ}
    (ord : ∀ d ∈ T, orderOf (2 : ZMod (f d)) = 2 * d) : Set.InjOn f (T : Set ℕ) := by
  intro d hd i hi he
  have a := ord d hd
  have b := ord i hi
  rw [he] at a
  omega

/-- Every nontrivial divisor contributes its doubled index. Eligible squarefree
divisors contribute a second copy through a distinct prime of the same order. -/
theorem layer_product_dvd_totient {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (h14 : padicValNat 2 n % 14 ≠ 7) :
    let a := padicValNat 2 n
    let T := a.divisors.erase 1
    let C := T.filter (fun d => Squarefree d ∧ eligible d)
    (∏ d ∈ T, 2*d) * (∏ d ∈ C, 2*d) ∣ n.totient := by
  classical
  dsimp only
  let a := padicValNat 2 n
  let T := a.divisors.erase 1
  let C := T.filter (fun d => Squarefree d ∧ eligible d)
  let P := (n.primeFactors.erase 2).erase 5
  obtain ⟨hP,_,_,bal,_,_⟩ := OddFivePhysical.endpoint_data hn hs he ha hd h14
  have memT {d : ℕ} (hm : d ∈ T) : d ∣ a ∧ 1 < d := by
    obtain ⟨hne,hin⟩ := mem_erase.mp hm
    have dv := Nat.dvd_of_mem_divisors hin
    have pos := Nat.pos_of_dvd_of_pos dv ha.pos
    exact ⟨dv, by omega⟩
  obtain ⟨f,hf⟩ := select_on T (fun d p => p ∈ P ∧ orderOf (2 : ZMod p) = 2*d ∧
      (d ∈ C → p % 120 = 19)) (by
    intro d h
    obtain ⟨dv,lo⟩ := memT h
    by_cases hc : d ∈ C
    · obtain ⟨p,hm,_,_,ord,res,_⟩ := primary_at hP bal ha hd h14 dv (mem_filter.mp hc).2.1 lo
      exact ⟨p,hm,ord,fun _ => res⟩
    · obtain ⟨p,hm,_,_,ord,_⟩ := arbitrary_prime hP bal ha hd h14 dv lo
      exact ⟨p,hm,ord,fun h => (hc h).elim⟩)
  obtain ⟨g,hg⟩ := select_on C (fun d p => p ∈ P ∧ orderOf (2 : ZMod p) = 2*d ∧ p % 8 = 1) (by
    intro d h
    obtain ⟨ht,sq,elig⟩ := mem_filter.mp h
    obtain ⟨dv,lo⟩ := memT ht
    obtain ⟨p,hm,_,_,ord,res,_⟩ := companion_at hP bal ha dv sq lo elig
    exact ⟨p,hm,ord,res⟩)
  have fi := injective_orders (fun d h => (hf d h).2.1)
  have gi := injective_orders (fun d h => (hg d h).2.1)
  have dis : Disjoint (T.image f) (C.image g) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨d,dt,rfl⟩ := mem_image.mp h₁
    obtain ⟨i,ic,eq⟩ := mem_image.mp h₂
    have oi := (hg i ic).2.1
    rw [eq] at oi
    have od := (hf d dt).2.1
    have eid : i = d := by omega
    subst i
    have p19 := (hf d dt).2.2 ic
    have p8 := (hg d ic).2.2
    omega
  have inP : T.image f ∪ C.image g ⊆ P := by
    intro p h
    rcases mem_union.mp h with h | h
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (hf i hi).1
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (hg i hi).1
  have total := orders_dvd_totient (T.image f ∪ C.image g)
    (fun _ h => mem_of_mem_erase (mem_of_mem_erase (inP h))) (fun p h => (hP p (inP h)).2)
  rw [prod_union dis, prod_image fi, prod_image gi] at total
  have fe : (∏ d ∈ T, orderOf (2 : ZMod (f d))) = ∏ d ∈ T, 2*d :=
    prod_congr rfl (fun d h => (hf d h).2.1)
  have ge : (∏ d ∈ C, orderOf (2 : ZMod (g d))) = ∏ d ∈ C, 2*d :=
    prod_congr rfl (fun d h => (hg d h).2.1)
  rwa [fe,ge] at total

/-- Pairing every divisor with its complementary divisor identifies the square of
the product, also when the exponent is a square. -/
theorem divisor_product_sq (a : ℕ) :
    (∏ d ∈ a.divisors, d)^2 = a^a.divisors.card := by
  have complement : (∏ d ∈ a.divisors, a / d) = ∏ d ∈ a.divisors, d := by
    exact (Nat.prod_divisorsAntidiagonal (n := a) (fun _ j => j)).symm.trans
      (Nat.prod_divisorsAntidiagonal' (n := a) (fun _ j => j))
  calc
    (∏ d ∈ a.divisors, d)^2 =
        (∏ d ∈ a.divisors, d) * (∏ d ∈ a.divisors, a / d) := by rw [complement,pow_two]
    _ = ∏ d ∈ a.divisors, (d * (a / d)) := prod_mul_distrib.symm
    _ = ∏ _ ∈ a.divisors, a := prod_congr rfl (fun d h =>
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors h))
    _ = a ^ a.divisors.card := by simp

/-- A closed-form consequence of the product of all layer orders. -/
theorem exponent_power_dvd_totient_sq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (h14 : padicValNat 2 n % 14 ≠ 7) :
    let a := padicValNat 2 n
    a ^ a.divisors.card ∣ n.totient ^ 2 := by
  let a := padicValNat 2 n
  let T := a.divisors.erase 1
  have h := layer_product_dvd_totient hn hs he ha hd h14
  have all : (∏ d ∈ T, 2*d) ∣ n.totient := (dvd_mul_right _ _).trans h
  have er : (∏ d ∈ T, d) = ∏ d ∈ a.divisors, d := by
    simpa [T] using (mul_prod_erase a.divisors id (Nat.one_mem_divisors.mpr ha.pos.ne'))
  have per : (∏ d ∈ T, d) ∣ (∏ d ∈ T, 2*d) := prod_dvd_prod_of_dvd _ _ (fun _ _ => dvd_mul_left _ _)
  change a ^ a.divisors.card ∣ n.totient ^ 2
  rw [← divisor_product_sq a, ← er]
  exact pow_dvd_pow_of_dvd (per.trans all) 2

/-- Each selected index divisible by q contributes at least one copy of q. -/
theorem selected_power_dvd {U V : Finset ℕ} {q : ℕ} (hu : U ⊆ V)
    (hq : ∀ d ∈ U, q ∣ d) : q^U.card ∣ ∏ d ∈ V, 2*d := by
  have each := prod_dvd_prod_of_dvd (fun _ : ℕ => q) (fun d : ℕ => 2*d)
    (fun d h => (hq d h).trans (dvd_mul_left d 2))
  exact (by simpa using each : q^U.card ∣ ∏ d ∈ U, 2*d).trans
    (prod_dvd_prod_of_subset _ _ _ hu)

end MixedFiveTotient

/-
A divisor-local refinement of MixedFiveTotient.layer_product_dvd_totient.
The selection and disjointness argument follows that checked companion module;
only membership is sharpened to the prime support of 2^b+1 for an arbitrary b|a.
Layer witnesses are supplied by the mixed-divisor work in MixedFamilies, using
@witeg4 / @aroth01 (#45127) and @keithtyser (#57679) as credited there.
This source asserts a necessary condition on b, not existence of an admissible n.
-/

namespace MixedFiveDyadicTotient
open Finset MixedFiveLayers
open scoped Classical

private theorem select_on (T : Finset ℕ) (F : ℕ → ℕ → Prop)
    (ex : ∀ d ∈ T, ∃ p, F d p) : ∃ f : ℕ → ℕ, ∀ d ∈ T, F d (f d) := by
  classical
  refine ⟨fun d => if h : d ∈ T then (ex d h).choose else 0, ?_⟩
  intro d h
  simpa only [dif_pos h] using (ex d h).choose_spec

private theorem injective_orders {T : Finset ℕ} {f : ℕ → ℕ}
    (ord : ∀ d ∈ T, orderOf (2 : ZMod (f d)) = 2 * d) : Set.InjOn f (T : Set ℕ) := by
  intro d hd i hi he
  have a := ord d hd
  have b := ord i hi
  rw [he] at a
  omega

/-- Every layer index dividing b pays its order into the totient of the smaller
dyadic source. Eligible squarefree indices pay twice, via disjoint witnesses. -/
theorem layer_product_dvd_source_totient {P : Finset ℕ} {a e b : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) (hdiv : ∀ d, d ∣ a → d % 6 = 1) (h14 : a % 14 ≠ 7)
    (hba : b ∣ a) :
    let T := b.divisors.erase 1
    let C := T.filter (fun d => Squarefree d ∧ eligible d)
    (∏ d ∈ T, 2*d) * (∏ d ∈ C, 2*d) ∣ (2^b+1).totient := by
  classical
  dsimp only
  let T := b.divisors.erase 1
  let C := T.filter (fun d => Squarefree d ∧ eligible d)
  have hb := ha.of_dvd_nat hba
  have memT {d : ℕ} (hm : d ∈ T) : d ∣ b ∧ 1 < d := by
    obtain ⟨hne,hin⟩ := mem_erase.mp hm
    have dv := Nat.dvd_of_mem_divisors hin
    have pos := Nat.pos_of_dvd_of_pos dv hb.pos
    exact ⟨dv, by omega⟩
  obtain ⟨f,hf⟩ := select_on T (fun d p => p.Prime ∧ p ≠ 2 ∧ p ∣ layer d ∧
      orderOf (2 : ZMod p) = 2*d ∧ (d ∈ C → p % 120 = 19)) (by
    intro d h
    obtain ⟨dv,lo⟩ := memT h
    by_cases hc : d ∈ C
    · obtain ⟨p,hm,pr,hit,ord,res,_⟩ := primary_at hP E ha hdiv h14
        (dv.trans hba) (mem_filter.mp hc).2.1 lo
      exact ⟨p,pr,(hP p hm).2,hit,ord,fun _ => res⟩
    · obtain ⟨p,hm,pr,hit,ord,_⟩ := arbitrary_prime hP E ha hdiv h14 (dv.trans hba) lo
      exact ⟨p,pr,(hP p hm).2,hit,ord,fun h => (hc h).elim⟩)
  obtain ⟨g,hg⟩ := select_on C (fun d p => p.Prime ∧ p ≠ 2 ∧ p ∣ layer d ∧
      orderOf (2 : ZMod p) = 2*d ∧ p % 8 = 1) (by
    intro d h
    obtain ⟨ht,sq,elig⟩ := mem_filter.mp h
    obtain ⟨dv,lo⟩ := memT ht
    obtain ⟨p,hm,pr,hit,ord,res,_⟩ := companion_at hP E ha (dv.trans hba) sq lo elig
    exact ⟨p,pr,(hP p hm).2,hit,ord,res⟩)
  have fi := injective_orders (fun d h => (hf d h).2.2.2.1)
  have gi := injective_orders (fun d h => (hg d h).2.2.2.1)
  have dis : Disjoint (T.image f) (C.image g) := by
    apply disjoint_left.mpr
    intro p h₁ h₂
    obtain ⟨d,dt,rfl⟩ := mem_image.mp h₁
    obtain ⟨i,ic,eq⟩ := mem_image.mp h₂
    have oi := (hg i ic).2.2.2.1
    rw [eq] at oi
    have od := (hf d dt).2.2.2.1
    have eid : i = d := by omega
    subst i
    have p19 := (hf d dt).2.2.2.2 ic
    have p8 := (hg d ic).2.2.2.2
    omega
  have inSource : T.image f ∪ C.image g ⊆ (2^b+1).primeFactors := by
    intro p h
    rcases mem_union.mp h with h | h
    · obtain ⟨d,ht,rfl⟩ := mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨(hf d ht).1,
        layer_hits hb (memT ht).1 (hf d ht).2.2.1, by positivity⟩
    · obtain ⟨d,hc,rfl⟩ := mem_image.mp h
      exact Nat.mem_primeFactors.mpr ⟨(hg d hc).1,
        layer_hits hb (memT (mem_filter.mp hc).1).1 (hg d hc).2.2.1, by positivity⟩
  have oddWitness : ∀ p ∈ T.image f ∪ C.image g, p ≠ 2 := by
    intro p h
    rcases mem_union.mp h with h | h
    · obtain ⟨d,ht,rfl⟩ := mem_image.mp h
      exact (hf d ht).2.1
    · obtain ⟨d,hc,rfl⟩ := mem_image.mp h
      exact (hg d hc).2.1
  have total := MixedFiveTotient.orders_dvd_totient
    (T.image f ∪ C.image g) inSource oddWitness
  rw [prod_union dis, prod_image fi, prod_image gi] at total
  have fe : (∏ d ∈ T, orderOf (2 : ZMod (f d))) = ∏ d ∈ T, 2*d :=
    prod_congr rfl (fun d h => (hf d h).2.2.2.1)
  have ge : (∏ d ∈ C, orderOf (2 : ZMod (g d))) = ∏ d ∈ C, 2*d :=
    prod_congr rfl (fun d h => (hg d h).2.2.2.1)
  rwa [fe,ge] at total

/-- Physical version, with no assumption that the smaller exponent b itself
comes from a unitary perfect number. -/
theorem physical_divisor_source_totient {n b : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1)
    (h14 : padicValNat 2 n % 14 ≠ 7) (hb : b ∣ padicValNat 2 n) :
    let T := b.divisors.erase 1
    let C := T.filter (fun d => Squarefree d ∧ eligible d)
    (∏ d ∈ T, 2*d) * (∏ d ∈ C, 2*d) ∣ (2^b+1).totient := by
  obtain ⟨hP,_,_,bal,_,_⟩ := OddFivePhysical.endpoint_data hn hs he ha hd h14
  exact layer_product_dvd_source_totient hP bal ha hd h14 hb

/-- Full dyadic source, obtained by taking b to be the actual binary exponent. -/
theorem physical_source_totient {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1)
    (h14 : padicValNat 2 n % 14 ≠ 7) :
    let a := padicValNat 2 n
    let T := a.divisors.erase 1
    let C := T.filter (fun d => Squarefree d ∧ eligible d)
    (∏ d ∈ T, 2*d) * (∏ d ∈ C, 2*d) ∣ (2^a+1).totient :=
  physical_divisor_source_totient hn hs he ha hd h14 (dvd_refl _)

end MixedFiveDyadicTotient

/- Target-wise and simultaneous odd prime divisibility of Euler's totient. -/

namespace MixedFiveTotient
open Finset MixedFiveLayers
open scoped Classical

/-- Counting squarefree orders containing q gives an explicit power of q.
Only the two-prime indices whose two primes are both three modulo four
contribute to the correction. -/
theorem target_prime_power_dvd_totient {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (h14 : padicValNat 2 n % 14 ≠ 7)
    (hq : q.Prime) (hqa : q ∣ padicValNat 2 n) :
    let a := padicValNat 2 n
    let r := (a.primeFactors.filter (fun p => p % 4 = 3)).card
    q ^ (2 ^ a.primeFactors.card - (if q % 4 = 3 then r - 1 else 0)) ∣ n.totient := by
  classical
  let a := padicValNat 2 n
  let T := a.divisors.erase 1
  let D := (a.divisors.filter Squarefree).erase 1
  let C := T.filter (fun d => Squarefree d ∧ eligible d)
  let U := D.filter (fun d => q ∣ d)
  let V := D.filter (fun d => q ∣ d ∧ eligible d)
  have sub {d : ℕ} (hd : d ∈ D) : d ∈ T ∧ Squarefree d := by
    obtain ⟨hne,hi⟩ := mem_erase.mp hd
    obtain ⟨hdiv,sq⟩ := mem_filter.mp hi
    exact ⟨mem_erase.mpr ⟨hne,hdiv⟩,sq⟩
  have ut : U ⊆ T := fun _ h => (sub (mem_filter.mp h).1).1
  have vc : V ⊆ C := by
    intro d h
    obtain ⟨hD,_,elig⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(sub hD).1,(sub hD).2,elig⟩
  have pu := selected_power_dvd ut (fun _ h => (mem_filter.mp h).2)
  have pv := selected_power_dvd vc (fun _ h => (mem_filter.mp h).2.1)
  have joint : q^(U.card + V.card) ∣ n.totient := by
    rw [pow_add]
    exact (Nat.mul_dvd_mul pu pv).trans (layer_product_dvd_totient hn hs he ha hd h14)
  have card : U.card + V.card =
      2^a.primeFactors.card -
        (if q % 4 = 3 then (a.primeFactors.filter (fun p => p % 4 = 3)).card - 1 else 0) :=
    by
      have hv : V = D.filter (fun d => q ∣ d ∧ (d.primeFactors.card ≠ 2 ∨
          ∃ p ∈ d.primeFactors, p % 4 = 1)) := by
        ext d
        simp [V,eligible]
      rw [hv]
      exact TargetPrimeCount.target_total_card ha.pos ha hq hqa
  rwa [card] at joint

/-- Prime powers for different target primes divide the same totient simultaneously.
The order witnesses may be shared among targets. -/
theorem prime_support_product_dvd_totient {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (h14 : padicValNat 2 n % 14 ≠ 7) :
    let a := padicValNat 2 n
    let r := (a.primeFactors.filter (fun p => p % 4 = 3)).card
    (∏ q ∈ a.primeFactors, q ^ (2 ^ a.primeFactors.card -
      (if q % 4 = 3 then r - 1 else 0))) ∣ n.totient := by
  classical
  dsimp only
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    apply Nat.coprime_iff_isRelPrime.mp
    exact (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow_left _).pow_right _
  · intro q hq
    exact target_prime_power_dvd_totient hn hs he ha hd h14
      (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

end MixedFiveTotient

/- The exact product of mandatory orders along the tower q, q², …, qᵏ. -/
namespace MixedFiveTotient
open Finset MixedFiveLayers
open scoped Classical

theorem prime_tower_order_product {q k : ℕ} (hq : q.Prime) (hk : 0 < k) :
    let b := q^k
    let T := b.divisors.erase 1
    let C := T.filter (fun d => Squarefree d ∧ eligible d)
    (∏ d ∈ T, 2*d) * (∏ d ∈ C, 2*d) =
      2^(k+1) * q^((k+1)*k/2+1) := by
  classical
  let b := q^k
  let T := b.divisors.erase 1
  let C := T.filter (fun d => Squarefree d ∧ eligible d)
  have one : 1 ∈ b.divisors := Nat.one_mem_divisors.mpr (pow_ne_zero k hq.ne_zero)
  have Tcard : T.card = k := by
    rw [show T.card = b.divisors.card - 1 from card_erase_of_mem one]
    have all := Nat.prod_divisors_prime_pow (k := k) (f := fun _ => Multiplicative.ofAdd (1 : ℕ)) hq
    simpa [b] using congrArg (fun v : Multiplicative ℕ => v.toAdd - 1) all
  have ce : C = {q} := by
    ext d
    constructor
    · intro h
      obtain ⟨ht,sq,_⟩ := mem_filter.mp h
      obtain ⟨hne,hm⟩ := mem_erase.mp ht
      have hdq := (sq.dvd_pow_iff_dvd hk.ne').mp (Nat.dvd_of_mem_divisors hm)
      exact mem_singleton.mpr ((Nat.dvd_prime hq).mp hdq |>.resolve_left hne)
    · intro h
      have eq := mem_singleton.mp h
      subst d
      have qt : q ∈ T := mem_erase.mpr ⟨hq.ne_one,Nat.mem_divisors.mpr
        ⟨dvd_pow_self _ hk.ne',pow_ne_zero k hq.ne_zero⟩⟩
      exact mem_filter.mpr ⟨qt,hq.squarefree,Or.inl (by simp [hq.primeFactors])⟩
  have eprod : (∏ d ∈ T, d) = ∏ d ∈ b.divisors, d := by
    simpa [T] using (mul_prod_erase b.divisors id one)
  have dp : (∏ d ∈ T, d) = q^((k+1)*k/2) := by
    rw [eprod]
    change (∏ d ∈ (q^k).divisors, d) = _
    rw [Nat.prod_divisors_prime_pow (k := k) (f := fun x => x) hq]
    change (∏ i ∈ range (k+1), q^i) = _
    rw [prod_pow_eq_pow_sum,Finset.sum_range_id,Nat.add_sub_cancel]
  change (∏ d ∈ T, 2*d) * (∏ d ∈ C, 2*d) = _
  rw [ce,prod_singleton,prod_mul_distrib,prod_const,Tcard,dp,pow_succ 2,pow_succ q]
  ring

end MixedFiveTotient

/- The first prime index has three distinct contributors, including 3 itself. -/
namespace MixedFiveTotient
open Finset

/-- Any finite selection of different prime factors supplies all of its predecessor factors. -/
theorem predecessor_product_dvd_totient {m : ℕ} {S : Finset ℕ}
    (hin : S ⊆ m.primeFactors) : (∏ p ∈ S, (p-1)) ∣ m.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact (prod_dvd_prod_of_subset _ _ (fun p => p-1) hin).trans (dvd_mul_left _ _)

/-- The first layer and the factor three give a fixed factor 96 as well as two copies of q. -/
theorem first_layer_charge {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ha : Odd (padicValNat 2 n)) (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1)
    (h14 : padicValNat 2 n % 14 ≠ 7) (hq : q.Prime) (hqa : q ∣ padicValNat 2 n) :
    96*q^2 ∣ (2^q+1).totient := by
  have h6 := hd q hqa
  have qo := ha.of_dvd_nat hqa
  obtain ⟨p,r,hp,hr,hpr,hpN,hrN,p19,pBig,r8,_,op,orr⟩ :=
    OddFiveCompanion.prime_pair hn hs ha hd h14 hq h6 hqa
  have ordD (s : ℕ) (hsp : s.Prime) (hne : s ≠ 2)
      (o : orderOf (2 : ZMod s) = 2*q) : q ∣ s-1 := by
    let _ : Fact (s.Prime) := ⟨hsp⟩
    have nonz : (2 : ZMod s) ≠ 0 := by
      change ((2 : ℕ) : ZMod s) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp h)
    have h := ZMod.orderOf_dvd_card_sub_one nonz
    rw [o] at h
    exact (dvd_mul_left q 2).trans h
  have q6 : q.Coprime 6 := by
    rw [hq.coprime_iff_not_dvd]
    intro dq
    have le := Nat.le_of_dvd (by decide : 0 < 6) dq
    have lo := hq.one_lt
    omega
  have q8 : q.Coprime 8 := by
    change q.Coprime (2^3)
    exact (hq.coprime_iff_not_dvd.mpr (fun h =>
      qo.not_two_dvd_nat (by have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h; simp [this]))).pow_right 3
  have pp : 6*q ∣ p-1 := q6.symm.mul_dvd_of_dvd_of_dvd (by omega) (ordD p hp (by omega) op)
  have rr : 8*q ∣ r-1 := q8.symm.mul_dvd_of_dvd_of_dvd (by omega) (ordD r hr (by omega) orr)
  have d3 : 3 ∣ 2^q+1 := by simpa using qo.nat_add_dvd_pow_add_pow 2 1
  have S : ({3,p,r} : Finset ℕ) ⊆ (2^q+1).primeFactors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide,d3,by positivity⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp,hpN,by positivity⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr,hrN,by positivity⟩
  have p3 : 3 ≠ p := by omega
  have r3 : 3 ≠ r := by omega
  have U := predecessor_product_dvd_totient S
  simp only [mem_insert,mem_singleton,not_or,p3,r3,hpr,not_false_eq_true,and_self,
    prod_insert,prod_singleton] at U
  have joint := (Nat.mul_dvd_mul (dvd_refl 2) (Nat.mul_dvd_mul pp rr)).trans U
  have eq : 2 * (6*q * (8*q)) = 96*q^2 := by ring
  rwa [eq] at joint

/-- A prime-power tower must pass this test, which involves only q and k. -/
theorem tower_charge {n q k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (h14 : padicValNat 2 n % 14 ≠ 7)
    (hq : q.Prime) (hk : 0 < k) (hqa : q^k ∣ padicValNat 2 n) :
    2^(k+1) * q^((k+1)*k/2+1) ∣ (2^(q^k)+1).totient := by
  have h := MixedFiveDyadicTotient.physical_divisor_source_totient hn hs he ha hd h14 hqa
  exact (prime_tower_order_product hq hk) ▸ h

end MixedFiveTotient

/- A prime cofactor has a large dyadic divisor in its predecessor.
A composite squarefree cofactor has two distinct primes of the same exact order. -/
namespace MixedFiveTotient
open Finset MixedFiveLayers

/-- An odd quotient (x^q+1)/(x+1) has predecessor exactly x times an odd
number whenever x is positive even and q≥2. -/
theorem quotient_predecessor {x q C : ℕ} (hx : 0 < x) (he : Even x)
    (hq : 2 ≤ q) (hc : 1 < C) (hodd : Odd C) (h : x^q+1 = (x+1)*C) :
    ∃ u, Odd u ∧ C-1 = x*u := by
  have hq' : q = (q-1)+1 := by omega
  have eq : x*x^(q-1)+1 = x*C+C := by
    calc
      x*x^(q-1)+1 = x^((q-1)+1)+1 := by rw [pow_succ']
      _ = x^q+1 := by rw [← hq']
      _ = x*C+C := by rw [h,add_mul,one_mul]
  have le : C ≤ x^(q-1) := by
    by_contra! hh
    have hh' := Nat.mul_lt_mul_of_pos_left hh hx
    omega
  refine ⟨x^(q-1)-C,?_,?_⟩
  · have even := he.pow_of_ne_zero (show q-1 ≠ 0 by omega)
    obtain ⟨t,ht⟩ := even
    obtain ⟨s,hs⟩ := hodd
    exact Nat.odd_iff.mpr (by omega)
  · rw [Nat.mul_sub]
    omega

/-- A specified prime divisor of a composite squarefree integer has a different
prime alongside it. -/
theorem second_prime {C r : ℕ} (sq : Squarefree C) (_hc : 1 < C)
    (notPrime : ¬ C.Prime) (hr : r.Prime) (hrC : r ∣ C) :
    ∃ s, s.Prime ∧ s ∣ C ∧ r ≠ s := by
  obtain ⟨u,eq⟩ := hrC
  have hu : 1 < u := by
    by_contra! h
    interval_cases u <;> simp_all
  obtain ⟨s,hs,hsu⟩ := Nat.exists_prime_and_dvd hu.ne'
  refine ⟨s,hs,hsu.trans (eq ▸ dvd_mul_left u r),?_⟩
  rintro rfl
  have cp := Nat.coprime_of_squarefree_mul (eq ▸ sq)
  exact (hr.coprime_iff_not_dvd.mp cp) hsu

/-- Local information for the highest prime-power level of a physical dyadic source.
The quotient of successive sources is squarefree and coprime to the previous source. -/
theorem physical_top_data {n q j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (h14 : padicValNat 2 n % 14 ≠ 7)
    (hq : q.Prime) (hpow : q^(j+1) ∣ padicValNat 2 n) :
    let x := 2^(q^j)
    let Y := 2^(q^(j+1))+1
    let C := Y/(x+1)
    1 < C ∧ Y=(x+1)*C ∧ (x+1).Coprime C ∧ Squarefree C ∧
      (∃ u, Odd u ∧ C-1=x*u) ∧
      ∀ r, r.Prime → r∣C → orderOf (2 : ZMod r) = 2*q^(j+1) := by
  let x := 2^(q^j)
  let Y := 2^(q^(j+1))+1
  have qd := (dvd_pow_self q (show j+1 ≠ 0 by omega)).trans hpow
  have qo := ha.of_dvd_nat qd
  have q6 := hd q qd
  obtain ⟨C,hC,eq,all⟩ := FivePrimePower.layer_factors hq qo (by omega) j
  have factor : Y=(x+1)*C := eq
  have quotient : Y/(x+1)=C := by
    change (2^(q^(j+1))+1)/(2^(q^j)+1)=C
    rw [eq,Nat.mul_div_cancel_left _ (by positivity)]
  have divY : Y ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨t,ht⟩ := hpow
    have oddprod : Odd (q^(j+1)*t) := ht ▸ ha
    have ot := (Nat.odd_mul.mp oddprod).2
    rw [ht,pow_mul]
    simpa [Y] using ot.nat_add_dvd_pow_add_pow (2^(q^(j+1))) 1
  obtain ⟨hP,_,_,bal,_,_⟩ := OddFivePhysical.endpoint_data hn hs he ha hd h14
  have sy := (source_squarefree hP bal ha).squarefree_of_dvd divY
  have dec : Squarefree ((x+1)*C) := eq ▸ sy
  obtain ⟨cp,_,sc⟩ := Nat.squarefree_mul_iff.mp dec
  have hx : Even x := (even_two : Even (2:ℕ)).pow_of_ne_zero (pow_ne_zero _ hq.ne_zero)
  have hy : Odd Y := Nat.odd_iff.mpr (by
    have hy' : Even (2^(q^(j+1))) := (even_two : Even (2:ℕ)).pow_of_ne_zero (pow_ne_zero _ hq.ne_zero)
    obtain ⟨y,hy⟩ := hy'
    dsimp only [Y]
    omega)
  have oc := (Nat.odd_mul.mp (factor ▸ hy)).2
  have heq : x^q+1=(x+1)*C := by simpa only [x,pow_succ q j,pow_mul] using eq
  change 1 < Y/(x+1) ∧ Y=(x+1)*(Y/(x+1)) ∧ (x+1).Coprime (Y/(x+1)) ∧
    Squarefree (Y/(x+1)) ∧ (∃ u, Odd u ∧ Y/(x+1)-1=x*u) ∧ _
  rw [quotient]
  exact ⟨hC,eq,cp,sc,quotient_predecessor (by dsimp [x]; positivity) hx hq.two_le hC oc heq,
    fun r hr hrC => (all r hr hrC).2⟩

end MixedFiveTotient

/- Prime and composite alternatives for the last proper prime-power cofactor. -/
namespace MixedFiveTotient
open Finset

/-- The two exact orders at one composite level give the square of that order
as a divisor of the local totient. -/
theorem pair_order_charge {C r s v : ℕ} (hC : 0 < C) (oddC : Odd C)
    (hr : r.Prime) (hs : s.Prime) (hrC : r ∣ C) (hsC : s ∣ C) (hrs : r ≠ s)
    (orr : orderOf (2 : ZMod r) = v) (ors : orderOf (2 : ZMod s) = v) :
    v^2 ∣ C.totient := by
  have S : ({r,s} : Finset ℕ) ⊆ C.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact Nat.mem_primeFactors.mpr ⟨hr,hrC,hC.ne'⟩
    · obtain rfl := mem_singleton.mp h
      exact Nat.mem_primeFactors.mpr ⟨hs,hsC,hC.ne'⟩
  have t := orders_dvd_totient {r,s} S (fun p h he => oddC.not_two_dvd_nat
    (he ▸ Nat.dvd_of_mem_primeFactors (S h)))
  simpa [hrs,orr,ors,pow_two] using t

theorem proper_top_alternatives {n q j r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (h14 : padicValNat 2 n % 14 ≠ 7)
    (hq : q.Prime) (hj : 0 < j) (hpow : q^(j+1) ∣ padicValNat 2 n)
    (hr : r.Prime) (hrC : r ∣ (2^(q^(j+1))+1)/(2^(q^j)+1)) :
    let x := 2^(q^j)
    let Y := 2^(q^(j+1))+1
    let C := Y/(x+1)
    (C.Prime → (∃ u, Odd u ∧ C-1=x*u) ∧ x ∣ Y.totient) ∧
    (¬ C.Prime → ∃ s, s.Prime ∧ s ∣ C ∧ s ≠ r ∧ orderOf (2 : ZMod s) = 2*q^(j+1) ∧
      (2*q^(j+1))^2 ∣ C.totient ∧
      (2^(j+1) * q^((j+1)*j/2+1)) * (2*q^(j+1))^2 ∣ Y.totient) := by
  let x := 2^(q^j)
  let Y := 2^(q^(j+1))+1
  let C := Y/(x+1)
  obtain ⟨hc,eq,cp,sq,pre,orders⟩ := physical_top_data hn hs he ha hd h14 hq hpow
  change 1 < C at hc
  change Y = (x+1)*C at eq
  change (x+1).Coprime C at cp
  change Squarefree C at sq
  change ∃ u, Odd u ∧ C-1=x*u at pre
  change ∀ r, r.Prime → r ∣ C → orderOf (2 : ZMod r) = 2*q^(j+1) at orders
  change r ∣ C at hrC
  constructor
  · intro prime
    refine ⟨pre,?_⟩
    obtain ⟨u,_,pred⟩ := pre
    have dd : x ∣ C.totient := by rw [Nat.totient_prime prime]; exact ⟨u,pred⟩
    have dCY : C ∣ Y := by rw [eq]; exact dvd_mul_left _ _
    exact dd.trans (Nat.totient_dvd_of_dvd dCY)
  · intro comp
    obtain ⟨s,hsp,hsC,hrs⟩ := second_prime sq hc comp hr hrC
    have evenY : Even (2^(q^(j+1))) :=
      (even_two : Even (2 : ℕ)).pow_of_ne_zero (pow_ne_zero _ hq.ne_zero)
    have oddY : Odd Y := by
      obtain ⟨i,hi⟩ := evenY
      apply Nat.odd_iff.mpr
      dsimp only [Y]
      omega
    have oc := (Nat.odd_mul.mp (eq ▸ oddY)).2
    have last := pair_order_charge (by omega : 0 < C) oc hr hsp hrC hsC hrs
      (orders r hr hrC) (orders s hsp hsC)
    refine ⟨s,hsp,hsC,hrs.symm,orders s hsp hsC,last,?_⟩
    have hprev : q^j ∣ padicValNat 2 n := (pow_dvd_pow q (by omega : j ≤ j+1)).trans hpow
    have first := tower_charge hn hs he ha hd h14 hq hj hprev
    change (2^(j+1) * q^((j+1)*j/2+1)) * (2*q^(j+1))^2 ∣ Y.totient
    rw [eq,Nat.totient_mul cp]
    exact Nat.mul_dvd_mul first last

end MixedFiveTotient

/-
Proper prime-power layers in the dyadic source. The factor/order theorem and
mod-five witness are reused from FivePrimePower in @keithtyser's merged #57679,
which credits Kilian (823091b487), Progren/adammcarter, and Denyven (4c31c75d32).
The additional argument uses squarefreeness of the physical binary source,
Euler totient multiplicativity, and its established source residue classes.
-/

namespace MixedFiveProperLayer
open Finset MixedFiveLayers
open scoped Classical

/-- Squarefreeness is essential: 9 is a counterexample if it is omitted. -/
theorem four_dvd_totient {v : ℕ} (hs : Squarefree v) (hv : 1 < v)
    (hmod : v % 4 = 1) : 4 ∣ v.totient := by
  classical
  have oddprime (p : ℕ) (hp : p ∈ v.primeFactors) : 2 < p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have ne : p ≠ 2 := by rintro rfl; omega
    have := pr.two_le
    omega
  by_cases hc : 1 < v.primeFactors.card
  · obtain ⟨p,hp,r,hr,hne⟩ := one_lt_card.mp hc
    have pp := Nat.prime_of_mem_primeFactors hp
    have rp := Nat.prime_of_mem_primeFactors hr
    have cp := (Nat.coprime_primes pp rp).mpr hne
    have dv := cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hr)
    have twop := (even_iff_two_dvd.mp (Nat.totient_even (oddprime p hp)))
    have twor := (even_iff_two_dvd.mp (Nat.totient_even (oddprime r hr)))
    have four : 4 ∣ (p*r).totient := by
      rw [Nat.totient_mul cp]
      exact mul_dvd_mul twop twor
    exact four.trans (Nat.totient_dvd_of_dvd dv)
  · have card : v.primeFactors.card = 0 ∨ v.primeFactors.card = 1 := by omega
    rcases card with hc | hc
    · have empty := card_eq_zero.mp hc
      have := Nat.prod_primeFactors_of_squarefree hs
      simp only [empty,prod_empty] at this
      omega
    · obtain ⟨p,hp⟩ := card_eq_one.mp hc
      have pm : p ∈ v.primeFactors := by rw [hp]; simp
      have pp := Nat.prime_of_mem_primeFactors pm
      have eq : v = p := by simpa only [hp,prod_singleton] using
        (Nat.prod_primeFactors_of_squarefree hs).symm
      subst v
      rw [Nat.totient_prime pp]
      omega

/-- Normalized proper-layer factorization and its two-adic totient gain. -/
theorem proper_layer_data {P : Finset ℕ} {a e q j : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) (hq : q.Prime) (h6 : q % 6 = 1) (hj : 1 ≤ j)
    (hqa : q^(j+1) ∣ a) :
    let X := 2^(q^j)+1
    let Y := 2^(q^(j+1))+1
    let L := Y/X
    X.Coprime L ∧ Y = X*L ∧ Squarefree L ∧ 1 < L ∧ L % 4 = 1 ∧
      4*q^(j+1) ∣ L.totient ∧ (q % 4 = 3 → 8*q^(j+1) ∣ L.totient) := by
  classical
  dsimp only
  have qo : Odd q := Nat.odd_iff.mpr (by omega)
  obtain ⟨C,hC,heq,all⟩ := FivePrimePower.layer_factors hq qo (by omega) j
  have quotient : (2^(q^(j+1))+1)/(2^(q^j)+1) = C := by
    rw [heq,Nat.mul_div_cancel_left _ (by positivity)]
  rw [quotient]
  have dyad := OddFiveEndpoint.pow_add_one_dvd_of_dvd ha hqa
  have sqY := (source_squarefree hP E ha).squarefree_of_dvd dyad
  have sqProd : Squarefree ((2^(q^j)+1)*C) := heq ▸ sqY
  have sqC := sqProd.of_mul_right
  have cop := Nat.coprime_of_squarefree_mul sqProd
  have qbig : 2 ≤ q^j := hq.two_le.trans (Nat.le_self_pow (by omega) _)
  have qnext : 2 ≤ q^(j+1) := hq.two_le.trans (Nat.le_self_pow (by omega) _)
  have xm : (2^(q^j)+1)%4 = 1 := by
    have : 4 ∣ 2^(q^j) := Nat.pow_dvd_pow 2 qbig
    omega
  have ym : (2^(q^(j+1))+1)%4 = 1 := by
    have : 4 ∣ 2^(q^(j+1)) := Nat.pow_dvd_pow 2 qnext
    omega
  have cm : C%4 = 1 := by
    rw [heq,Nat.mul_mod,xm] at ym
    simpa using ym
  have four := four_dvd_totient sqC hC cm
  obtain ⟨r,rp,rC,rseed,ro,rmod⟩ := FivePrimePower.layer_witness ha hq h6 j hqa
  rw [quotient] at rC
  have r2 : r ≠ 2 := by
    intro hr
    subst r
    have : 2 ∣ C := rC
    omega
  have orderDvd : 2*q^(j+1) ∣ C.totient := by
    have mem : ({r} : Finset ℕ) ⊆ C.primeFactors := by
      intro p hp
      have pe : p = r := mem_singleton.mp hp
      subst p
      exact Nat.mem_primeFactors.mpr ⟨rp,rC,by omega⟩
    simpa only [prod_singleton,ro] using
      MixedFiveTotient.orders_dvd_totient {r} mem (by intro p hp; simpa only [mem_singleton.mp hp] using r2)
  have qDvd : q^(j+1) ∣ C.totient := (dvd_mul_left _ _).trans orderDvd
  have cop4 : Nat.Coprime 4 (q^(j+1)) := by
    simpa only [show (2:ℕ)^2=4 by decide] using
      ((qo.pow (n := j+1)).coprime_two_left.pow_left 2)
  refine ⟨cop,heq,sqC,hC,cm,cop4.mul_dvd_of_dvd_of_dvd four qDvd,?_⟩
  intro q3
  have residues := rmod q3
  have rLocal := (all r rp rC).1
  have rne3 : r ≠ 3 := layer_ne_three (by
    have := Nat.one_lt_pow (by omega : j+1 ≠ 0) hq.one_lt
    exact this) ro
  have r8 : r % 8 = 1 := by
    rcases OddFiveEndpoint.o25_prime_dvd_two_pow_odd_add_one rp (qo.pow (n:=j+1)) rLocal with h1 | h3
    · exact h1
    · have r120 := (OddFiveEndpoint.endpoint_residue hP E ha hqa rp rLocal rne3 h3).2
      omega
  have eight : 8 ∣ C.totient := by
    have er : 8 ∣ r-1 := by have := rp.two_le; omega
    have td := Nat.totient_dvd_of_dvd rC
    rw [Nat.totient_prime rp] at td
    exact er.trans td
  have cop8 : Nat.Coprime 8 (q^(j+1)) := by
    simpa only [show (2:ℕ)^3=8 by decide] using
      ((qo.pow (n := j+1)).coprime_two_left.pow_left 3)
  exact cop8.mul_dvd_of_dvd_of_dvd eight qDvd

/-- Physical form; no bound on a or e is introduced. -/
theorem physical_proper_layer {n q j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ha : Odd (padicValNat 2 n)) (hq : q.Prime) (h6 : q % 6 = 1)
    (hj : 1 ≤ j) (hqa : q^(j+1) ∣ padicValNat 2 n) :
    let X := 2^(q^j)+1
    let Y := 2^(q^(j+1))+1
    let L := Y/X
    X.Coprime L ∧ Y = X*L ∧ Squarefree L ∧ 1 < L ∧ L % 4 = 1 ∧
      4*q^(j+1) ∣ L.totient ∧ (q % 4 = 3 → 8*q^(j+1) ∣ L.totient) := by
  obtain ⟨hP,_,E⟩ := OddFiveStructure.odd_balance hn hs
  exact proper_layer_data hP E ha hq h6 hj hqa

end MixedFiveProperLayer

/- Quantitative accumulation across the first and all proper prime-power levels. -/
namespace MixedFiveTotient

theorem power_tower_growth {n q t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ha : Odd (padicValNat 2 n)) (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1)
    (h14 : padicValNat 2 n % 14 ≠ 7) (hq : q.Prime) (hpow : q^(t+1) ∣ padicValNat 2 n) :
    let v := if q % 4 = 3 then 8 else 4
    96 * v^t * q^((t+2).choose 2 + 1) ∣ (2^(q^(t+1))+1).totient := by
  let v : ℕ := if q % 4 = 3 then 8 else 4
  change 96 * v^t * q^((t+2).choose 2 + 1) ∣ (2^(q^(t+1))+1).totient
  induction t with
  | zero =>
    have hq' : q ∣ padicValNat 2 n := by simpa using hpow
    simpa using first_layer_charge hn hs ha hd h14 hq hq'
  | succ t ih =>
    let X := 2^(q^(t+1))+1
    let Y := 2^(q^(t+2))+1
    let L := Y/X
    have dq := (dvd_pow_self q (show t+1+1 ≠ 0 by omega)).trans hpow
    have prev := ih ((pow_dvd_pow q (by omega : t+1 ≤ t+1+1)).trans hpow)
    obtain ⟨cp,src,_,_,_,four,eight⟩ := MixedFiveProperLayer.physical_proper_layer
      hn hs ha hq (hd q dq) (by omega : 1 ≤ t+1) hpow
    have level : v*q^(t+2) ∣ L.totient := by
      by_cases h3 : q % 4 = 3
      · simpa only [v,if_pos h3] using eight h3
      · simpa only [v,if_neg h3] using four
    have split : Y.totient = X.totient * L.totient := by
      change Y = X*L at src
      change X.Coprime L at cp
      calc
        Y.totient = (X*L).totient := congrArg Nat.totient src
        _ = _ := Nat.totient_mul cp
    have choose : (t+3).choose 2 = (t+2).choose 2+(t+2) := by
      rw [Nat.choose_succ_succ]
      simp [Nat.add_comm]
    have exp : (t+3).choose 2+1 = ((t+2).choose 2+1)+(t+2) := by omega
    change 96*v^(t+1)*q^((t+3).choose 2+1) ∣ Y.totient
    rw [split,exp,pow_add,pow_succ v]
    convert Nat.mul_dvd_mul prev level using 1
    ring

end MixedFiveTotient
