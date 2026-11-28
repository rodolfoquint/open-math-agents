import ExceptionalPair

/-! # The two possible supports at 607 and 991

The six-prime core comes from CurioSAI Lab's `forced257` theorem. The
abundancy jump with 607 in the core excludes both 991 and 1783.

For the registered H2 in PR #42597, @RGerhardt-Pressmind had already obtained
these alternatives. Their dyadic-exponent bound of 360 follows from the residue
and factor-five assumptions of H2. Its multiple-of-32 hypothesis makes the
exponent at 257 even. The source-profile and four-family theorems then apply.
The proof here applies directly at dyadic exponent 24 with sole repeated 257.
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/ef6e2f8043d995be417efa156347e1829e8c22d2/research/Erdos1052/ExponentGap257.lean#L2128
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/1666eaf2a4755992932bf0059301f58806c972b6/research/Erdos1052/SupplierBranches257.lean#L5554
https://github.com/RGerhardt-Pressmind/open-math-agents/blob/fb7a0cddd07f08b146562f3b32df718c61e572a8/research/Erdos1052/SupplierFrontier257.lean#L987
-/
namespace ExceptionalPairCertificate
open OMA.UnitaryForest
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

theorem exclusive_607_991 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (hm : 24 ≤ padicValNat 2 n) :
    (607 ∣ n ∧ ¬991 ∣ n ∧ ¬1783 ∣ n) ∨ (991 ∣ n ∧ ¬607 ∣ n) := by
  obtain ⟨_,h3,h5,h7,h19,h31,h223⟩ := forced257 hn hs hm
  let P := simple n 257
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpz : p ≠ 257) :
      p ∈ P ↔ p ∣ n := by
    simp only [P,simple,Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨fun h => Nat.dvd_of_mem_primeFactors h.1.2,fun h => ⟨⟨hp2,Nat.mem_primeFactors.mpr
      ⟨hp,h,hn.2.ne'⟩⟩,hpz⟩⟩
  by_cases h607 : 607 ∣ n
  · left
    obtain ⟨C,_,hi⟩ := prepare hn hs hm
    let X : List ℕ := [3,5,7,19,31,223,607]
    have st : St P X 2 := by
      refine ⟨?_,by decide,?_⟩
      · have p3 := (memP (by decide +kernel : Nat.Prime 3) (by decide) (by decide)).2 h3
        have p5 := (memP (by decide +kernel : Nat.Prime 5) (by decide) (by decide)).2 h5
        have p7 := (memP (by decide +kernel : Nat.Prime 7) (by decide) (by decide)).2 h7
        have p19 := (memP (by decide +kernel : Nat.Prime 19) (by decide) (by decide)).2 h19
        have p31 := (memP (by decide +kernel : Nat.Prime 31) (by decide) (by decide)).2 h31
        have p223 := (memP (by decide +kernel : Nat.Prime 223) (by decide) (by decide)).2 h223
        have p607 := (memP (by decide +kernel : Nat.Prime 607) (by decide) (by decide)).2 h607
        simpa only [X,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
          (show 3∈P ∧ 5∈P ∧ 7∈P ∧ 19∈P ∧ 31∈P ∧ 223∈P ∧ 607∈P from ⟨p3,p5,p7,p19,p31,p223,p607⟩)
      · intro p hp hlt
        have := (C.primes p hp).1.two_le
        omega
    have gap : St P X 1800 := jump C hi st (by decide +kernel)
    refine ⟨h607,?_,?_⟩
    · intro hd
      exact (by decide : 991 ∉ X) (gap.complete 991 ((memP (by decide) (by decide) (by decide)).2 hd) (by decide))
    · intro hd
      exact (by decide : 1783 ∉ X) (gap.complete 1783 ((memP (by decide) (by decide) (by decide)).2 hd) (by decide))
  · exact Or.inr ⟨(has_607_or_991 hn hs hm).resolve_left h607,h607⟩

end ExceptionalPairCertificate
