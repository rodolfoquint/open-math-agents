import FiveExceptionalOrders

/-!
# Exact successor residues at the forced primes

In the odd-exponent five branch, 3 is supplied by the repeated component.
The registered support theorem #44600 forces 13, 37, 61 and 73, supplying
7, 19, 31 and 37 respectively. The normalized balance then gives an exact
gcd test for every ordinary prime and both seeds. Modular certificates can
use this test without factoring the rest of a candidate successor.
-/
namespace Erdos1052FiveOrders
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem coprime_four {x : ℕ} (h7 : ¬ 7 ∣ x) (h19 : ¬ 19 ∣ x)
    (h31 : ¬ 31 ∣ x) (h37 : ¬ 37 ∣ x) : Nat.Coprime 152551 x := by
  change Nat.Coprime (7*19*31*37) x
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨(by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7,
    (by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr h19⟩,
    (by decide : Nat.Prime 31).coprime_iff_not_dvd.mpr h31⟩,
    (by decide : Nat.Prime 37).coprime_iff_not_dvd.mpr h37⟩

private theorem coprime_five {x : ℕ} (h3 : ¬ 3 ∣ x) (hc : Nat.Coprime 152551 x) :
    Nat.Coprime 457653 x := by
  change Nat.Coprime (3*152551) x
  exact Nat.coprime_mul_iff_left.mpr ⟨Nat.prime_three.coprime_iff_not_dvd.mpr h3,hc⟩

def successorGcd (p : ℕ) :=
  if p = 13 then 7 else if p = 37 then 19 else if p = 61 then 31 else if p = 73 then 37 else 1

theorem normalized_supplier_gcd {a e : ℕ} {P : Finset ℕ} (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (hp13 : 13 ∈ P) (hp37 : 37 ∈ P) (hp61 : 61 ∈ P) (hp73 : 73 ∈ P) :
    Nat.Coprime 457653 (2^a+1) ∧ 3 ∣ 1+5^e ∧ Nat.Coprime 152551 (1+5^e) ∧
      ∀ p ∈ P, Nat.gcd 457653 (p+1) = successorGcd p := by
  have hk := prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 5)
  obtain ⟨_,_,unique,closedS,_,_,_,closedC⟩ := facts hP hk E
  have threeC : 3 ∣ 1+5^e := by
    rw [add_comm 1]
    exact odd_multiple_lift (b:=5) (d:=1) he (one_dvd _) (by decide)
  have noS3 : ¬ 3 ∣ 2^a+1 := by
    intro hs
    exact S_sq hP hk E Nat.prime_three (by decide) (by decide)
      ((mul_dvd_mul hs threeC).mul_right _)
  have reserved (q p : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ∉ ({5} : Finset ℕ))
      (hp : p ∈ P) (hd : q ∣ p+1) : (¬ q ∣ 2^a+1) ∧ (¬ q ∣ 1+5^e) :=
    ⟨fun hs => closedS q hq h2 h5 hs p hp hd,fun hc => closedC q hq h2 h5 hc p hp hd⟩
  have s7 := reserved 7 13 (by decide) (by decide) (by decide) hp13 (by decide)
  have s19 := reserved 19 37 (by decide) (by decide) (by decide) hp37 (by decide)
  have s31 := reserved 31 61 (by decide) (by decide) (by decide) hp61 (by decide)
  have s37 := reserved 37 73 (by decide) (by decide) (by decide) hp73 (by decide)
  refine ⟨coprime_five noS3 (coprime_four s7.1 s19.1 s31.1 s37.1),threeC,
    coprime_four s7.2 s19.2 s31.2 s37.2,?_⟩
  intro p hp
  by_cases h13 : p = 13
  · subst p; decide
  by_cases h37 : p = 37
  · subst p; decide
  by_cases h61 : p = 61
  · subst p; decide
  by_cases h73 : p = 73
  · subst p; decide
  have only (q k : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (h5 : q ∉ ({5} : Finset ℕ))
      (hmem : k ∈ P) (hd : q ∣ k+1) (hne : p ≠ k) : ¬ q ∣ p+1 :=
    fun h => hne (unique q hq h2 h5 p hp k hmem h hd)
  have h := coprime_five (closedC 3 Nat.prime_three (by decide) (by decide) threeC p hp)
    (coprime_four (only 7 13 (by decide) (by decide) (by decide) hp13 (by decide) h13)
      (only 19 37 (by decide) (by decide) (by decide) hp37 (by decide) h37)
      (only 31 61 (by decide) (by decide) (by decide) hp61 (by decide) h61)
      (only 37 73 (by decide) (by decide) (by decide) hp73 (by decide) h73))
  simpa [successorGcd,h13,h37,h61,h73] using h

end Erdos1052FiveOrders
