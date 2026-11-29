import ArothE11No19
import PhysicalFiveSupplier

/-!
# Physical specialization of the exponent-eleven no-nineteen certificate

This module exposes @aroth01's public `root_false` from PR #50432,
head de958085331fe29f52cf8384c2a4c2dee269b324. The normalized wrapper below
copies only the physical context assembly from that proof; it does not
reimplement or alter the finite search. The lower bound 262 is @adammcarter's
registered #9785 `lower`. The forced 5, 11, and 19-or-23 lemmas are @DPS0340's
registered #43040. The final uniqueness fact is the previously published
PhysicalFiveSupplier module. No unresolved reduction child is assumed.

The dependency is preserved byte-for-byte from
https://github.com/aroth01/open-math-agents/tree/de958085331fe29f52cf8384c2a4c2dee269b324.
Its upstream kernel acceptance is recorded in job 141172091778. Verification
of this physical specialization is separate from that upstream acceptance.
-/

namespace Erdos1052NineteenOnly

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow three_dvd_two_pow_add_one)
open OMA.P_Erdos1052_z3_e11_11h2

theorem normalized_no19_impossible {m : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2) (h3P : 3∉P)
    (E : (2^m+1)*(1+3^11)*∏p∈P,(p+1)=2^(m+1)*3^11*∏p∈P,p)
    (hcls : m % 2 = 1) (hm : 64 ≤ m)
    (h5P : 5∈P) (h11P : 11∈P) (h23P : 23∈P) (h19P : 19∉P) : False := by
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 11) (by norm_num)) E
  have hK67 : 67 ∣ 1 + 3 ^ 11 := by norm_num
  have h67P := S7 67 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK67
  have hK661 : 661 ∣ 1 + 3 ^ 11 := by norm_num
  have h661P := S7 661 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK661
  have h17P := S1 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) 67 h67P (by norm_num)
  have h331P := S1 331 (by norm_num) (by norm_num) (hn3 (by norm_num)) 661 h661P (by norm_num)
  have h83P := S1 83 (by norm_num) (by norm_num) (hn3 (by norm_num)) 331 h331P (by norm_num)
  have h7P := S1 7 (by norm_num) (by norm_num) (hn3 (by norm_num)) 83 h83P (by norm_num)
  have h3m : 3 ∣ 2 ^ m + 1 := three_dvd_two_pow_add_one hcls
  have hled : ¬ 3 ^ 11 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 11 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 3 ^ 11) * ∏ p ∈ P, (p + 1) =
          (∏ p ∈ P, (p + 1)) * (2 ^ m + 1) * (1 + 3 ^ 11) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul hd h3m).mul_right _
    rw [E] at h1
    have h2 : 3 ^ 11 * 3 ∣ 3 ^ 11 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 11 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 11 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 11 : ℕ) = 177148 := by norm_num
  have e2 : (3 ^ 11 : ℕ) = 177147 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      hz := h3P
      hx19 := h19P
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp
      hc67 := S8 67 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK67
      hc661 := S8 661 (by norm_num) (by norm_num) (hn3 (by norm_num)) hK661
      led := hled
      hm := hm }
  refine root_false C x0 (inv_root C (fun x hx => ?_) (by decide +kernel) (fun p hp hp3 => ?_) (by norm_num) (by norm_num))
  · simp only [x0, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

theorem physical_nineteen_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=11) (ha : padicValNat 2 n%2=1) : 19∣n := by
  by_contra h19
  have hn0 : n≠0 := hn.2.ne'
  have hs : ∀r∈n.primeFactors,r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have pos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2≤n.factorization r := fun h => hr3 ((hS r).mp
      ⟨hp,hr2,(hp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [he,Nat.factorization_def n Nat.prime_two] at E
  let P : Finset ℕ := (n.primeFactors.erase 2).filter (fun r => r∉({3}:Finset ℕ))
  change ∀r∈P,r.Prime∧r≠2 at hP
  have h3P : 3∉P := by simp [P]
  have h19P : 19∉P := fun hp => h19 (Nat.dvd_of_mem_primeFactors
    (mem_of_mem_erase (mem_filter.mp hp).1))
  have lower :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.lower hP h3P E
  have h5 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.five_mem_e11
      hP h3P E ha lower
  have h11 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.eleven_mem_e11
      hP h3P E ha lower
  have h23 :=
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.nineteen_or_twentythree_mem_e11
      hP h3P E ha lower).resolve_left h19P
  exact normalized_no19_impossible hP h3P E ha (by omega) h5 h11 h23 h19P

theorem physical_nineteen_not_twentyNine {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (he : n.factorization 3=11) (ha : padicValNat 2 n%2=1) : 19∣n ∧ ¬29∣n := by
  have h19 := physical_nineteen_dvd hn hS he ha
  refine ⟨h19,?_⟩
  intro h29
  obtain ⟨p,_,_,_,_,_,hu⟩ := Erdos1052FiveSupplier.physical_five_supplier hn hS he
  have hp19 := hu 19 (by decide) h19 (by decide)
  have hp29 := hu 29 (by decide) h29 (by decide)
  omega

end Erdos1052NineteenOnly
