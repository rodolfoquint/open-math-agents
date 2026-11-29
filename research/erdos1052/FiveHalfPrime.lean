import FiveSmallDyadic
import FiveOddParameters

/-!
# Small prime divisors of the binary half-exponent

The small-divisor tests use the registered #40531 modular verifier. Several
of the single-prime rules occur in @DPS0340's #44600. The successor-gcd
identity combines direct tests and longer chains, including the chains
for 11, 19, 83 and 137. At divisors congruent to 5 or 7 modulo 8, the
Sophie Germain factor used by @leirosario97-debug, @MattGaiser and #48633
contains a forbidden prime. The finite certificate below covers the primes smaller than 211. The lower bound on the binary exponent uses the
separate finite argument eliminating a=2,6,10,14,18.
-/
namespace Erdos1052FiveOrders
open Finset SoleFiveForcing
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
theorem normalized_half_prime {t e : ℕ} {P : Finset ℕ} (ht : Odd t) (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^(2*t)+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(2*t+1)*5^e*∏ p ∈ P,p)
    (h13source : (∀ p ∈ P, ¬ 13 ∣ p+1) → False)
    (hp13 : 13 ∈ P) (hp37 : 37 ∈ P) (hp61 : 61 ∈ P) (hp73 : 73 ∈ P)
    {d : ℕ} (hd : d.Prime) (hdt : d ∣ t) : 211 ≤ d := by
  have hk := prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 5)
  obtain ⟨child,seed,_,closedS,_,_,_,_⟩ := facts hP hk E
  have prof := (normalized_supplier_gcd he hP E hp13 hp37 hp61 hp73).2.2.2
  have hfour : 2^(2*t) = 4^t := by rw [pow_mul]; rfl
  have root {q : ℕ} (prime : q.Prime) (h2 : q ≠ 2) (h5 : q ∉ ({5} : Finset ℕ))
      (hit : q ∣ 4^d+1) : q ∈ P := by
    apply seed q prime h2 h5
    rw [hfour]
    exact odd_multiple_lift ht hdt hit
  have blocked (q : ℕ) (hm : q ∈ P) (h : Nat.gcd 457653 (q+1) ≠ successorGcd q) : False :=
    h (prof q hm)
  have badDivisor (w : ℕ) (hw : w ∣ 4^d+1) (h3 : w % 3 = 2) (h5 : ¬ 5 ∣ w) : False := by
    obtain ⟨q,hq,hqw,hq3⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2.exists_prime_dvd_mod3_two w h3
    have hq2 : q ≠ 2 := by
      rintro rfl
      have hdpos := hd.pos
      have h2pow : 2 ∣ 4^d := dvd_pow (by decide : 2 ∣ 4) hdpos.ne'
      have h2succ := hqw.trans hw
      omega
    have hq5 : q ∉ ({5} : Finset ℕ) := by
      simpa only [mem_singleton] using (fun eq => h5 (eq ▸ hqw) : q ≠ 5)
    have hm := root hq hq2 hq5 (hqw.trans hw)
    have hcl := (facts hP hk E).2.2.2.2.2.2.2
    have hc : 3 ∣ 1+5^e := by
      rw [add_comm 1]
      exact odd_multiple_lift (b:=5) (d:=1) he (one_dvd _) (by decide)
    exact hcl 3 Nat.prime_three (by decide) (by decide) hc q hm (by omega)
  by_contra! small
  have table : ∀ k ∈ range 211, k.Prime → k ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199] : List ℕ) := by decide
  have member := table d (mem_range.mpr small) hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Nat.not_even_iff_odd.mpr ht) (even_iff_two_dvd.mpr hdt)
  · apply h13source
    have hit : 13 ∣ 2^(2*t)+1 := hfour ▸ odd_multiple_lift ht hdt (by decide : 13 ∣ 4^3+1)
    exact closedS 13 (by decide) (by decide) (by decide) hit
  · exact badDivisor (2^5+2^3+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^7-2^4+1) (by decide) (by decide) (by decide)
  · have hroot : 2113 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^13+2^7+1) (by decide) (by decide) (by decide)
  · have hroot : 137 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,false,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · have hroot : 229 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,true,true] (by decide) (by decide))
    have h1 : 23 ∈ P := child _ (by norm_num) (by decide) (by decide) _ hroot (by decide)
    exact blocked _ h1 (by decide)
  · exact badDivisor (2^23-2^12+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^29+2^15+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^31-2^16+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^37+2^19+1) (by decide) (by decide) (by decide)
  · have hroot : 10169 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,true,false,false,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · have hroot : 173 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,true,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^47-2^24+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^53+2^27+1) (by decide) (by decide) (by decide)
  · have hroot : 1181 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,true,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^61+2^31+1) (by decide) (by decide) (by decide)
  · have hroot : 269 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,false,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^71-2^36+1) (by decide) (by decide) (by decide)
  · have hroot : 293 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,true,false,false,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^79-2^40+1) (by decide) (by decide) (by decide)
  · have hroot : 13063537 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,true,false,false,true,true] (by decide) (by decide))
    have h1 : 6531769 ∈ P := child _ (by norm_num) (by decide) (by decide) _ hroot (by decide)
    exact blocked _ h1 (by decide)
  · have hroot : 1069 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,true,true,false,false,true] (by decide) (by decide))
    have h1 : 107 ∈ P := child _ (by norm_num) (by decide) (by decide) _ hroot (by decide)
    exact blocked _ h1 (by decide)
  · have hroot : 389 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,false,false,false,false,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^101+2^51+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^103-2^52+1) (by decide) (by decide) (by decide)
  · have hroot : 857 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,false,true,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^109+2^55+1) (by decide) (by decide) (by decide)
  · have hroot : 58309 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,true,false,false,false,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^127-2^64+1) (by decide) (by decide) (by decide)
  · have hroot : 269665073 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,false,false,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · have hroot : 189061 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,false,true,false,false,true] (by decide) (by decide))
    have h1 : 94531 ∈ P := child _ (by norm_num) (by decide) (by decide) _ hroot (by decide)
    have h2 : 23633 ∈ P := child _ (by norm_num) (by decide) (by decide) _ h1 (by decide)
    exact blocked _ h2 (by decide)
  · have hroot : 557 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,false,true,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^149+2^75+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^151-2^76+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^157+2^79+1) (by decide) (by decide) (by decide)
  · have hroot : 653 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,true,false,false,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^167-2^84+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^173+2^87+1) (by decide) (by decide) (by decide)
  · have hroot : 31815461 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,true,true,false,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^181+2^91+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^191-2^96+1) (by decide) (by decide) (by decide)
  · have hroot : 773 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,false,false,false,false,false,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^197+2^99+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^199-2^100+1) (by decide) (by decide) (by decide)

theorem physical_half_prime_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Odd (n.factorization 5)) :
    let a := padicValNat 2 n
    422 ≤ a ∧ ∀ d, d.Prime → d ∣ a/2 → 211 ≤ d := by
  obtain ⟨eb,am⟩ := SoleFiveParameters.parameters hn hS he
  have e2 : 2 ≤ n.factorization 5 := by omega
  obtain ⟨hP,_,E⟩ := setup hn hS
  have ab := five_small_dyadic hP he e2 am E
  obtain ⟨hs,_,_,p13,_,_,p37,p61,p73,_,_⟩ := forced_support hn hS he ab eb
  let t := padicValNat 2 n / 2
  have ha : padicValNat 2 n = 2*t := by dsimp [t]; omega
  have ht : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have hpos : 1 < t := by omega
  have E' := E
  rw [ha] at E'
  have hpr : ∀ d, d.Prime → d ∣ t → 211 ≤ d := fun _ hd hdt =>
    normalized_half_prime ht he hP E' hs p13 p37 p61 p73 hd hdt
  have hm := hpr t.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd t)
  have lower := Nat.le_of_dvd (by omega : 0<t) (Nat.minFac_dvd t)
  exact ⟨by omega,hpr⟩

end Erdos1052FiveOrders
