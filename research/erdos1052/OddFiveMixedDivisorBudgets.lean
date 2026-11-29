import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4

/-!
# Mixed cyclotomic divisors in the odd-exponent branch of Erdős 1052

Let n be unitary perfect, with 5 the only repeated odd prime factor. Write
a = v₂(n) and e = v₅(n). Assume e ≥ 6, a is odd, each divisor of a is one
modulo six, and a is not seven modulo fourteen. Let w be the number of
distinct prime factors of a, r the number that are three modulo four, and
τ(a) the number of positive divisors. The final theorem proves

  τ(a) + 2 · 2^w + 15 ≤ a + binom(r,2),    2^w + 5 ≤ e.

For each squarefree divisor d > 1, one prime factor of Φ_(2d)(2) is 19
modulo 120, exceeds 200000, and has order 2d for the base 2. A second prime
with the same order is one modulo eight and different from one modulo five
when d has any prime factor one modulo four, or has a number of prime
factors different from two. The other nontrivial divisors each contribute
a prime with their own order. Counting the successor factors of all these
distinct primes gives the two inequalities. They constrain a hypothetical
solution. A uniform upper bound on a remains open.

The imported upstream reductions are #45127 (@witeg4, with the mod-eight
observation of @aroth01) and #57679 (@keithtyser). The squarefree-divisor
count and dyadic charges also build on #43535 and #46484. The new mod-five
classification accounts for mixed-index companions. This file imports the
merged reductions at open-math-agents commit
461b48cbe33f81465a253e6bd0642c003d5c5522 and uses Lean 4.33.1.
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

/- Finite budget forced by distinct assignments to numbers congruent to 19
modulo 120. Primality of the receiving set is not needed for this lower bound;
only distinctness, membership, and the congruence are used. -/

namespace SquarefreePrimeBudget

open Finset

/-- All nontrivial squarefree divisors, with the unit divisor removed. -/
def nontrivialSquarefreeDivisors (a : ℕ) : Finset ℕ :=
  (a.divisors.filter Squarefree).erase 1

theorem card_squarefree_divisors {a : ℕ} (ha : 0 < a) :
    (a.divisors.filter Squarefree).card = 2 ^ a.primeFactors.card := by
  have h := congrArg Multiset.card (Nat.divisors_filter_squarefree ha.ne')
  have hf : (UniqueFactorizationMonoid.normalizedFactors a).toFinset = a.primeFactors := by
    ext p
    simp [Nat.factors_eq]
  simpa only [Multiset.card_map, Finset.card_val, Finset.card_powerset, hf] using h

theorem card_nontrivial_squarefree_divisors {a : ℕ} (ha : 0 < a) :
    (nontrivialSquarefreeDivisors a).card = 2 ^ a.primeFactors.card - 1 := by
  have hone : 1 ∈ a.divisors.filter Squarefree := by simp [ha.ne']
  rw [nontrivialSquarefreeDivisors, card_erase_of_mem hone, card_squarefree_divisors ha]

theorem twenty_dvd_succ {q : ℕ} (hq : q % 120 = 19) : 20 ∣ q + 1 := by
  have h := Nat.mod_add_div q 120
  rw [hq] at h
  refine ⟨6 * (q / 120) + 1, ?_⟩
  omega

/-- Distinct assigned recipients contribute distinct factors to the product. -/
theorem assignment_budget (D P : Finset ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f (D : Set ℕ))
    (hmem : ∀ d ∈ D, f d ∈ P)
    (hmod : ∀ d ∈ D, f d % 120 = 19) :
    20 ^ D.card ∣ ∏ q ∈ P, (q + 1) := by
  have hfirst : (∏ d ∈ D, (20 : ℕ)) ∣ ∏ d ∈ D, (f d + 1) :=
    prod_dvd_prod_of_dvd _ _ (fun d hd => twenty_dvd_succ (hmod d hd))
  have hsub : D.image f ⊆ P := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hq
    exact hmem d hd
  have hbudget : 20 ^ D.card ∣ ∏ q ∈ D.image f, (q + 1) := by
    rw [prod_image hinj]
    simpa using hfirst
  exact hbudget.trans (prod_dvd_prod_of_subset _ _ _ hsub)

/-- Exponential squarefree-divisor budget under the distinct-assignment hypothesis. -/
theorem squarefree_assignment_budget {a : ℕ} (ha : 0 < a)
    (P : Finset ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f (nontrivialSquarefreeDivisors a : Set ℕ))
    (hmem : ∀ d ∈ nontrivialSquarefreeDivisors a, f d ∈ P)
    (hmod : ∀ d ∈ nontrivialSquarefreeDivisors a, f d % 120 = 19) :
    20 ^ (2 ^ a.primeFactors.card - 1) ∣ ∏ q ∈ P, (q + 1) := by
  rw [← card_nontrivial_squarefree_divisors ha]
  exact assignment_budget _ P f hinj hmem hmod

/-- If this product divides twice a positive n, the number of assigned factors
is bounded by both the 2-adic and 5-adic budgets of n. -/
theorem valuation_budget {k n : ℕ} (hn : 0 < n) (h : 20 ^ k ∣ 2 * n) :
    2 * k ≤ 1 + padicValNat 2 n ∧ k ≤ padicValNat 5 n := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have two : (2 : ℕ) ^ (2 * k) ∣ 20 ^ k := by
    rw [pow_mul]
    norm_num only [show (2 : ℕ) ^ 2 = 4 by decide]
    have he : (20 : ℕ) ^ k = 4 ^ k * 5 ^ k := by rw [← mul_pow]; norm_num
    rw [he]
    exact dvd_mul_right _ _
  have five : (5 : ℕ) ^ k ∣ 20 ^ k := by
    have he : (20 : ℕ) ^ k = 4 ^ k * 5 ^ k := by rw [← mul_pow]; norm_num
    rw [he]
    exact dvd_mul_left _ _
  have hn' : 2 * n ≠ 0 := by omega
  have htwo : 2 * k ≤ padicValNat 2 (2 * n) :=
    (padicValNat_dvd_iff_le hn').mp (two.trans h)
  have hfive : k ≤ padicValNat 5 (2 * n) :=
    (padicValNat_dvd_iff_le hn').mp (five.trans h)
  rw [padicValNat.mul (by decide : 2 ≠ 0) hn.ne'] at htwo hfive
  rw [padicValNat_self] at htwo
  rw [padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ 2), zero_add] at hfive
  exact ⟨htwo, hfive⟩

/-- Combined consequence when the recipient product divides 2*n. -/
theorem squarefree_assignment_valuation_budget {a n : ℕ} (ha : 0 < a) (hn : 0 < n)
    (P : Finset ℕ) (f : ℕ → ℕ)
    (hinj : Set.InjOn f (nontrivialSquarefreeDivisors a : Set ℕ))
    (hmem : ∀ d ∈ nontrivialSquarefreeDivisors a, f d ∈ P)
    (hmod : ∀ d ∈ nontrivialSquarefreeDivisors a, f d % 120 = 19)
    (hprod : (∏ q ∈ P, (q + 1)) ∣ 2 * n) :
    2 * (2 ^ a.primeFactors.card - 1) ≤ 1 + padicValNat 2 n ∧
      2 ^ a.primeFactors.card - 1 ≤ padicValNat 5 n :=
  valuation_budget hn ((squarefree_assignment_budget ha P f hinj hmem hmod).trans hprod)

end SquarefreePrimeBudget

/- Combined primary, companion, and fixed-prime budgets. This file is abstract:
it assumes the assignments and never asserts that the required primes exist. -/
namespace CombinedPrimeBudget

open Finset SquarefreePrimeBudget

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def fixed : Finset ℕ := {3, 79, 127, 199, 499}

/-- Distinct primary and companion assignments occupy disjoint factors. The
fixed five factors contribute exactly 2^18 * 5^6. -/
theorem combined_assignment_budget (D C P : Finset ℕ) (f g : ℕ → ℕ)
    (hfi : Set.InjOn f (D : Set ℕ)) (hgi : Set.InjOn g (C : Set ℕ))
    (hfm : ∀ d ∈ D, f d ∈ P) (hgm : ∀ c ∈ C, g c ∈ P)
    (hfb : ∀ d ∈ D, 200000 < f d)
    (hfr : ∀ d ∈ D, f d % 120 = 19)
    (hgr : ∀ c ∈ C, g c % 8 = 1)
    (hfixed : fixed ⊆ P) :
    2 ^ (18 + 2 * D.card + C.card) * 5 ^ (6 + D.card) ∣
      ∏ p ∈ P, (p + 1) := by
  let F := D.image f
  let G := C.image g
  have hfmem : ∀ p ∈ F, 200000 < p ∧ p % 120 = 19 := by
    intro p hp
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
    exact ⟨hfb d hd, hfr d hd⟩
  have hgmem : ∀ p ∈ G, p % 8 = 1 := by
    intro p hp
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
    exact hgr c hc
  have hKF : Disjoint fixed F := by
    apply disjoint_left.mpr
    intro p hk hf
    have big := (hfmem p hf).1
    simp only [fixed, mem_insert, mem_singleton] at hk
    omega
  have hKG : Disjoint fixed G := by
    apply disjoint_left.mpr
    intro p hk hg
    have res := hgmem p hg
    simp only [fixed, mem_insert, mem_singleton] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num at res
  have hFG : Disjoint F G := by
    apply disjoint_left.mpr
    intro p hf hg
    have hr := (hfmem p hf).2
    have hs := hgmem p hg
    omega
  have hU : fixed ∪ F ∪ G ⊆ P := by
    apply union_subset (union_subset hfixed ?_) ?_
    · intro p hp
      obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
      exact hfm d hd
    · intro p hp
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
      exact hgm c hc
  have primary : 20 ^ D.card ∣ ∏ p ∈ F, (p + 1) :=
    assignment_budget D F f hfi (fun d hd => mem_image_of_mem f hd) hfr
  have companion : 2 ^ C.card ∣ ∏ p ∈ G, (p + 1) := by
    change 2 ^ C.card ∣ ∏ p ∈ C.image g, (p + 1)
    rw [prod_image hgi, ← prod_const]
    apply prod_dvd_prod_of_dvd
    intro c hc
    have hr := hgr c hc
    omega
  have fixed_budget : 2 ^ 18 * 5 ^ 6 ∣ ∏ p ∈ fixed, (p + 1) := by
    norm_num [fixed]
  have all := mul_dvd_mul (mul_dvd_mul fixed_budget primary) companion
  have hpow : (2 ^ 18 * 5 ^ 6) * 20 ^ D.card * 2 ^ C.card =
      2 ^ (18 + 2 * D.card + C.card) * 5 ^ (6 + D.card) := by
    rw [show (20 : ℕ) = 2 ^ 2 * 5 by decide]
    simp only [mul_pow, pow_add, pow_mul]
    ring
  rw [hpow] at all
  have union_prod : (∏ p ∈ fixed ∪ F ∪ G, (p + 1)) =
      (∏ p ∈ fixed, (p + 1)) * (∏ p ∈ F, (p + 1)) * ∏ p ∈ G, (p + 1) := by
    rw [prod_union (disjoint_union_left.mpr ⟨hKG, hFG⟩), prod_union hKF]
  rw [← union_prod] at all
  exact all.trans (prod_dvd_prod_of_subset _ _ _ hU)

/-- The extra factor 1+5^e is even for every e, so cancellation against the
external factor 2 leaves the complete primary/companion dyadic budget in n. -/
theorem combined_valuation_budget {A B e T n : ℕ} (hn : 0 < n)
    (hbudget : 2 ^ A * 5 ^ B ∣ T)
    (hwhole : (1 + 5 ^ e) * T ∣ 2 * n) :
    A ≤ padicValNat 2 n ∧ B ≤ padicValNat 5 n := by
  have heven : 2 ∣ 1 + 5 ^ e := by
    apply Nat.dvd_of_mod_eq_zero
    simp [Nat.add_mod, Nat.pow_mod]
  have htwo : 2 ^ (A + 1) ∣ 2 * n := by
    rw [pow_succ']
    exact (mul_dvd_mul heven ((dvd_mul_right _ _).trans hbudget)).trans hwhole
  have hfive : 5 ^ B ∣ 2 * n :=
    ((dvd_mul_left _ _).trans hbudget).trans ((dvd_mul_left T (1 + 5 ^ e)).trans hwhole)
  have hn' : 2 * n ≠ 0 := by omega
  have b2 := (padicValNat_dvd_iff_le hn').mp htwo
  have b5 := (padicValNat_dvd_iff_le hn').mp hfive
  rw [padicValNat.mul (by decide : 2 ≠ 0) hn.ne', padicValNat_self] at b2
  rw [padicValNat.mul (by decide : 2 ≠ 0) hn.ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ 2), zero_add] at b5
  omega

/-- Combined numerical bound, ready to specialize D to the nontrivial
squarefree divisors of a and C to any chosen companion-eligible subfamily. -/
theorem combined_assignment_valuation_budget (D C P : Finset ℕ) (f g : ℕ → ℕ)
    (hfi : Set.InjOn f (D : Set ℕ)) (hgi : Set.InjOn g (C : Set ℕ))
    (hfm : ∀ d ∈ D, f d ∈ P) (hgm : ∀ c ∈ C, g c ∈ P)
    (hfb : ∀ d ∈ D, 200000 < f d)
    (hfr : ∀ d ∈ D, f d % 120 = 19)
    (hgr : ∀ c ∈ C, g c % 8 = 1) (hfixed : fixed ⊆ P)
    {e n : ℕ} (hn : 0 < n)
    (hwhole : (1 + 5 ^ e) * (∏ p ∈ P, (p + 1)) ∣ 2 * n) :
    18 + 2 * D.card + C.card ≤ padicValNat 2 n ∧
      6 + D.card ≤ padicValNat 5 n :=
  combined_valuation_budget hn
    (combined_assignment_budget D C P f g hfi hgi hfm hgm hfb hfr hgr hfixed) hwhole

/-- Every additional disjoint odd recipient contributes another factor 2. -/
theorem combined_extra_assignment_budget (D C P U : Finset ℕ) (f g : ℕ → ℕ)
    (hfi : Set.InjOn f (D : Set ℕ)) (hgi : Set.InjOn g (C : Set ℕ))
    (hfm : ∀ d ∈ D, f d ∈ P) (hgm : ∀ c ∈ C, g c ∈ P)
    (hfb : ∀ d ∈ D, 200000 < f d)
    (hfr : ∀ d ∈ D, f d % 120 = 19)
    (hgr : ∀ c ∈ C, g c % 8 = 1) (hfixed : fixed ⊆ P)
    (hUP : U ⊆ P) (hKU : Disjoint fixed U)
    (hFU : Disjoint (D.image f) U) (hGU : Disjoint (C.image g) U)
    (hodd : ∀ u ∈ U, Odd u) :
    2 ^ (18 + 2 * D.card + C.card + U.card) * 5 ^ (6 + D.card) ∣
      ∏ p ∈ P, (p + 1) := by
  have hfm' : ∀ d ∈ D, f d ∈ P \ U := by
    intro d hd
    exact mem_sdiff.mpr ⟨hfm d hd,
      fun hu => disjoint_left.mp hFU (mem_image_of_mem f hd) hu⟩
  have hgm' : ∀ c ∈ C, g c ∈ P \ U := by
    intro c hc
    exact mem_sdiff.mpr ⟨hgm c hc,
      fun hu => disjoint_left.mp hGU (mem_image_of_mem g hc) hu⟩
  have hfixed' : fixed ⊆ P \ U := by
    intro q hq
    exact mem_sdiff.mpr ⟨hfixed hq, fun hu => disjoint_left.mp hKU hq hu⟩
  have base := combined_assignment_budget D C (P \ U) f g hfi hgi hfm' hgm'
    hfb hfr hgr hfixed'
  have extra : 2 ^ U.card ∣ ∏ u ∈ U, (u + 1) := by
    rw [← prod_const]
    apply prod_dvd_prod_of_dvd
    intro u hu
    have h := Nat.odd_iff.mp (hodd u hu)
    omega
  have all := mul_dvd_mul base extra
  rw [prod_sdiff hUP] at all
  have hpow : (2 ^ (18 + 2 * D.card + C.card) * 5 ^ (6 + D.card)) * 2 ^ U.card =
      2 ^ (18 + 2 * D.card + C.card + U.card) * 5 ^ (6 + D.card) := by
    rw [pow_add]
    ring
  rwa [hpow] at all

/-- Valuation form including the disjoint remaining odd recipients. -/
theorem combined_extra_assignment_valuation_budget (D C P U : Finset ℕ) (f g : ℕ → ℕ)
    (hfi : Set.InjOn f (D : Set ℕ)) (hgi : Set.InjOn g (C : Set ℕ))
    (hfm : ∀ d ∈ D, f d ∈ P) (hgm : ∀ c ∈ C, g c ∈ P)
    (hfb : ∀ d ∈ D, 200000 < f d)
    (hfr : ∀ d ∈ D, f d % 120 = 19)
    (hgr : ∀ c ∈ C, g c % 8 = 1) (hfixed : fixed ⊆ P)
    (hUP : U ⊆ P) (hKU : Disjoint fixed U)
    (hFU : Disjoint (D.image f) U) (hGU : Disjoint (C.image g) U)
    (hodd : ∀ u ∈ U, Odd u) {e n : ℕ} (hn : 0 < n)
    (hwhole : (1 + 5 ^ e) * (∏ p ∈ P, (p + 1)) ∣ 2 * n) :
    18 + 2 * D.card + C.card + U.card ≤ padicValNat 2 n ∧
      6 + D.card ≤ padicValNat 5 n :=
  combined_valuation_budget hn
    (combined_extra_assignment_budget D C P U f g hfi hgi hfm hgm hfb hfr hgr hfixed
      hUP hKU hFU hGU hodd) hwhole

end CombinedPrimeBudget

/- Exact finite counting for squarefree cyclotomic indices.
The squarefree-divisor/powerset correspondence is supplied by Mathlib; the
total-cardinality proof follows the finite squarefree-divisor count in this file.
The exceptional two-prime classification and this counting specialization
support the squarefree-layer argument of @witeg4 (merged PR #45127).
No cyclotomic, unitary-perfect, or uniform-boundedness claim is made here. -/

namespace SquarefreeCompanionCount

open Finset

theorem exceptional_indices_image {a : ℕ} (ha : 0 < a) :
    (((a.divisors.filter Squarefree).erase 1).filter
      (fun d => d.primeFactors.card = 2 ∧ ∀ q ∈ d.primeFactors, q % 4 = 3)) =
    (((a.primeFactors.filter (fun q => q % 4 = 3)).powersetCard 2).image
      (fun S => ∏ q ∈ S, q)) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨hD, hc, hmod⟩ := mem_filter.mp hd
    obtain ⟨hdiv, hsq⟩ := mem_filter.mp (mem_erase.mp hD).2
    apply mem_image.mpr
    refine ⟨d.primeFactors, mem_powersetCard.mpr ⟨?_, hc⟩,
      Nat.prod_primeFactors_of_squarefree hsq⟩
    intro q hq
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans (Nat.dvd_of_mem_divisors hdiv), ha.ne'⟩, hmod q hq⟩
  · intro hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
    have hprime : ∀ q ∈ S, q.Prime := fun q hq =>
      Nat.prime_of_mem_primeFactors (mem_filter.mp (hsub hq)).1
    have hpf : (∏ q ∈ S, q).primeFactors = S := Nat.primeFactors_prod hprime
    have hsq : Squarefree (∏ q ∈ S, q) := by
      refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
        (fun p hp => (hprime p hp).squarefree)
      change IsRelPrime p q
      rw [← Nat.coprime_iff_isRelPrime]
      exact (Nat.coprime_primes (hprime p hp) (hprime q hq)).mpr hpq
    have hne : (∏ q ∈ S, q) ≠ 1 := by
      intro h
      rw [h] at hpf
      have : S = ∅ := by simpa using hpf.symm
      simp [this] at hcard
    have hdvd : (∏ q ∈ S, q) ∣ a := by
      exact (prod_dvd_prod_of_subset S a.primeFactors id
        (fun q hq => (mem_filter.mp (hsub hq)).1)).trans (Nat.prod_primeFactors_dvd a)
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨hne,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, ha.ne'⟩, hsq⟩⟩, ?_, ?_⟩
    · simpa only [hpf] using hcard
    · intro q hq
      rw [hpf] at hq
      exact (mem_filter.mp (hsub hq)).2

theorem exceptional_indices_card {a : ℕ} (ha : 0 < a) :
    (((a.divisors.filter Squarefree).erase 1).filter
      (fun d => d.primeFactors.card = 2 ∧ ∀ q ∈ d.primeFactors, q % 4 = 3)).card =
      (a.primeFactors.filter (fun q => q % 4 = 3)).card.choose 2 := by
  rw [exceptional_indices_image ha, card_image_of_injOn, card_powersetCard]
  intro S hS T hT heq
  have hp (U : Finset ℕ) (hU : U ∈
      (a.primeFactors.filter (fun q => q % 4 = 3)).powersetCard 2) :
      (∏ q ∈ U, q).primeFactors = U :=
    Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primeFactors
      (mem_filter.mp ((mem_powersetCard.mp hU).1 hq)).1)
  exact (hp S hS).symm.trans ((congrArg Nat.primeFactors heq).trans (hp T hT))

theorem companion_indices_card_add {a : ℕ} (ha : 0 < a) (hodd : Odd a) :
    (((a.divisors.filter Squarefree).erase 1).filter
      (fun d => d.primeFactors.card ≠ 2 ∨ ∃ q ∈ d.primeFactors, q % 4 = 1)).card +
      (a.primeFactors.filter (fun q => q % 4 = 3)).card.choose 2 =
      ((a.divisors.filter Squarefree).erase 1).card := by
  classical
  let D := (a.divisors.filter Squarefree).erase 1
  let good := fun d : ℕ => d.primeFactors.card ≠ 2 ∨ ∃ q ∈ d.primeFactors, q % 4 = 1
  have hnot : D.filter (fun d => ¬ good d) = D.filter
      (fun d => d.primeFactors.card = 2 ∧ ∀ q ∈ d.primeFactors, q % 4 = 3) := by
    ext d
    simp only [mem_filter]
    apply and_congr_right
    intro hd
    have hdiv : d ∣ a := Nat.dvd_of_mem_divisors (mem_filter.mp (mem_erase.mp hd).2).1
    have residues (q : ℕ) (hq : q ∈ d.primeFactors) : q % 4 = 1 ∨ q % 4 = 3 := by
      have ho := hodd.of_dvd_nat ((Nat.dvd_of_mem_primeFactors hq).trans hdiv)
      have := Nat.odd_iff.mp ho
      omega
    simp only [good, not_or, not_not, not_exists, not_and]
    exact and_congr_right fun _ => forall_congr' fun q =>
      forall_congr' fun hq => by have := residues q hq; omega
  have h := card_filter_add_card_filter_not (s := D) good
  rw [hnot] at h
  simpa only [D, good, exceptional_indices_card ha] using h

theorem companion_indices_card {a : ℕ} (ha : 0 < a) (hodd : Odd a) :
    (((a.divisors.filter Squarefree).erase 1).filter
      (fun d => d.primeFactors.card ≠ 2 ∨ ∃ q ∈ d.primeFactors, q % 4 = 1)).card =
      (2 ^ a.primeFactors.card - 1) -
        (a.primeFactors.filter (fun q => q % 4 = 3)).card.choose 2 := by
  have htotal : (a.divisors.filter Squarefree).card = 2 ^ a.primeFactors.card := by
    have h := congrArg Multiset.card (Nat.divisors_filter_squarefree ha.ne')
    have hf : (UniqueFactorizationMonoid.normalizedFactors a).toFinset = a.primeFactors := by
      ext p
      simp [Nat.factors_eq]
    simpa only [Multiset.card_map, Finset.card_val, Finset.card_powerset, hf] using h
  have hone : 1 ∈ a.divisors.filter Squarefree := by simp [ha.ne']
  have h := companion_indices_card_add ha hodd
  rw [card_erase_of_mem hone, htotal] at h
  omega

end SquarefreeCompanionCount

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

/- Count one distinct prime for each divisor, the extra dyadic cost of each
squarefree primary, and a second prime for each nonexceptional squarefree divisor. -/
namespace MixedFiveLayers
open Finset SquarefreePrimeBudget CombinedPrimeBudget
open scoped Classical

private theorem select_on (T : Finset ℕ) (F : ℕ → ℕ → Prop)
    (ex : ∀ d ∈ T, ∃ p, F d p) : ∃ f : ℕ → ℕ, ∀ d ∈ T, F d (f d) := by
  classical
  refine ⟨fun d => if h : d ∈ T then (ex d h).choose else 0, ?_⟩
  intro d h
  simpa only [dif_pos h] using (ex d h).choose_spec

private theorem inj_of_orders {T : Finset ℕ} {f : ℕ → ℕ}
    (order : ∀ d ∈ T, orderOf (2 : ZMod (f d))=2*d) : Set.InjOn f (T : Set ℕ) := by
  intro d hd i hi he
  have a := order d hd
  have b := order i hi
  rw [he] at a
  omega

/-- Under the actual balance and core conditions, both bounds count the entire
set of divisors of the odd binary exponent. The correction counts pairs of
prime factors that are both three modulo four. -/
theorem mixed_balance_budget {P : Finset ℕ} {n a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) (hdiv : ∀ i, i ∣ a → i%6=1) (h14 : a%14≠7)
    (hf : fixed ⊆ P) (hn : 0<n) (hwhole : (1+5^e)*∏ p ∈ P,(p+1) ∣ 2*n) :
    a.divisors.card + 2*(2^a.primeFactors.card) + 15 ≤
      padicValNat 2 n + (a.primeFactors.filter (fun q => q%4=3)).card.choose 2 ∧
    2^a.primeFactors.card + 5 ≤ padicValNat 5 n := by
  classical
  let T := a.divisors.erase 1
  let D := nontrivialSquarefreeDivisors a
  let C := D.filter (fun d => d.primeFactors.card ≠ 2 ∨ ∃ q ∈ d.primeFactors, q%4=1)
  let N := T \ D
  have tp {d : ℕ} (hd : d∈T) : d ∣ a ∧ 1 < d := by
    obtain ⟨hne,hin⟩ := mem_erase.mp hd
    have dv := Nat.dvd_of_mem_divisors hin
    have hp := Nat.pos_of_dvd_of_pos dv ha.pos
    exact ⟨dv,by omega⟩
  have DT : D ⊆ T := by
    intro d hd
    obtain ⟨hne,hin⟩ := mem_erase.mp hd
    exact mem_erase.mpr ⟨hne,(mem_filter.mp hin).1⟩
  have dsq {d : ℕ} (hd : d∈D) : Squarefree d := (mem_filter.mp (mem_erase.mp hd).2).2
  obtain ⟨f,fp⟩ := select_on D (fun d p => p∈P ∧ orderOf (2:ZMod p)=2*d ∧
    p%120=19 ∧ 200000<p) (by
      intro d hd
      have h := tp (DT hd)
      obtain ⟨p,hm,_,_,ord,modp,high⟩ := primary_at hP E ha hdiv h14 h.1 (dsq hd) h.2
      exact ⟨p,hm,ord,modp,high⟩)
  obtain ⟨g,gp⟩ := select_on C (fun d p => p∈P ∧ orderOf (2:ZMod p)=2*d ∧ p%8=1) (by
    intro d h
    obtain ⟨hd,elig⟩ := mem_filter.mp h
    have dt := tp (DT hd)
    obtain ⟨p,hm,_,_,ord,modp,_⟩ := companion_at hP E ha dt.1 (dsq hd) dt.2 elig
    exact ⟨p,hm,ord,modp⟩)
  obtain ⟨z,zp⟩ := select_on N (fun d p => p∈P ∧ orderOf (2:ZMod p)=2*d ∧ p∉fixed) (by
    intro d h
    have dt := tp (mem_sdiff.mp h).1
    obtain ⟨p,hm,_,_,ord,hcore⟩ := arbitrary_prime hP E ha hdiv h14 dt.1 dt.2
    exact ⟨p,hm,ord,hcore⟩)
  let U := N.image z
  have fi := inj_of_orders (fun d h => (fp d h).2.1)
  have gi := inj_of_orders (fun d h => (gp d h).2.1)
  have zi := inj_of_orders (fun d h => (zp d h).2.1)
  have um : U ⊆ P := by
    intro p hp
    obtain ⟨d,h,rfl⟩ := mem_image.mp hp
    exact (zp d h).1
  have ku : Disjoint fixed U := by
    apply disjoint_left.mpr
    intro p hp hU
    obtain ⟨d,h,rfl⟩ := mem_image.mp hU
    exact (zp d h).2.2 hp
  have bad_intersection {I : Finset ℕ} {b : ℕ → ℕ} (hi : I ⊆ D)
      (bo : ∀ d ∈ I, orderOf (2:ZMod (b d))=2*d) : Disjoint (I.image b) U := by
    apply disjoint_left.mpr
    intro p hb hu
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    obtain ⟨t,ht,he⟩ := mem_image.mp hu
    have hto := (zp t ht).2.1
    rw [he] at hto
    have hdo := bo d hd
    have eq : t=d := by omega
    exact (mem_sdiff.mp ht).2 (eq ▸ hi hd)
  have budgets := combined_extra_assignment_valuation_budget D C P U f g fi gi
    (fun d h => (fp d h).1) (fun d h => (gp d h).1) (fun d h => (fp d h).2.2.2)
    (fun d h => (fp d h).2.2.1) (fun d h => (gp d h).2.2) hf um ku
    (bad_intersection (Finset.Subset.refl _) (fun d h => (fp d h).2.1))
    (bad_intersection (filter_subset _ _) (fun d h => (gp d h).2.1))
    (fun p h => (hP p (um h)).1.odd_of_ne_two (hP p (um h)).2) hn hwhole
  have hU : U.card = T.card - D.card := by
    rw [show U.card=N.card from card_image_of_injOn zi, card_sdiff_of_subset DT]
  have hD : D.card = 2^a.primeFactors.card-1 := card_nontrivial_squarefree_divisors ha.pos
  have hC : C.card+(a.primeFactors.filter (fun q=>q%4=3)).card.choose 2=D.card :=
    SquarefreeCompanionCount.companion_indices_card_add ha.pos ha
  have hT : T.card = a.divisors.card - 1 :=
    card_erase_of_mem (Nat.one_mem_divisors.mpr ha.pos.ne')
  have hle := card_le_card DT
  have hpow : 0 < 2^a.primeFactors.card := by positivity
  have htpos := card_pos.mpr (show a.divisors.Nonempty from ⟨1,Nat.one_mem_divisors.mpr ha.pos.ne'⟩)
  omega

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

/- Mixed divisor and companion counts applied to the odd binary exponent in
the sole-repeated-five unitary-perfect branch. -/
namespace MixedFiveLayers
open Finset

/-- Here a is the exponent of two and e is the exponent of five. For each
nontrivial divisor of a there is a distinct dyadic-seed prime. A squarefree
index incurs an extra factor of two, and all squarefree indices except possible
products of two primes congruent to three modulo four force a companion. -/
theorem odd_sole_five_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ i, i ∣ padicValNat 2 n → i%6=1) (h14 : padicValNat 2 n%14≠7) :
    let a := padicValNat 2 n
    let e := n.factorization 5
    a.divisors.card + 2*(2^a.primeFactors.card) + 15 ≤
      a + (a.primeFactors.filter (fun q => q%4=3)).card.choose 2 ∧
      2^a.primeFactors.card + 5 ≤ e := by
  obtain ⟨hP,_,_,balance,core,product⟩ := OddFivePhysical.endpoint_data hn hs he ha hd h14
  have h := mixed_balance_budget hP balance ha hd h14 core hn.2 product
  dsimp only
  rw [Nat.factorization_def n (by decide : Nat.Prime 5)]
  exact h

end MixedFiveLayers
