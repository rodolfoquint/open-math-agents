import FiveOddParameters

/-!
Further physical projections of @adammcarter's registered exponent sieve
#12506 and its `odd_divisor_mod_six`. These are consequences of existing
registered results, not new exclusion mechanisms.
https://github.com/lefttosolve2/open-math-agents/pull/12506

Every prime divisor of the odd exponent at 5 exceeds 283 and is 1 modulo 6.
The only integers 1 modulo 6 strictly between 283 and 307 are 289, 295, 301;
they are composite. Thus every such prime is at least 307, and so is the exponent.
-/

namespace SoleFiveParameters

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (setup mod_of_dvd_odd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1
  (esieve odd_of_dvd_odd odd_divisor_mod_six)

theorem exponent_divisor_mod_six {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (heodd : Odd (n.factorization 5)) (hd : d ∣ n.factorization 5) :
    d % 6 = 1 := by
  obtain ⟨hP, _, E⟩ := setup hn hS
  have hemod := Nat.odd_iff.mp heodd
  exact odd_divisor_mod_six hP E (odd_of_dvd_odd hd hemod)
    (one_add_pow_dvd_of_odd_mul (mod_of_dvd_odd hd hemod))

theorem exponent_prime_divisor_ge307 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (heodd : Odd (n.factorization 5)) (hq : q.Prime)
    (hqe : q ∣ n.factorization 5) : 307 ≤ q := by
  obtain ⟨hP, _, E⟩ := setup hn hS
  have hemod := Nat.odd_iff.mp heodd
  have hqodd := odd_of_dvd_odd hqe hemod
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hq283 : 283 < q := by
    by_contra hle
    exact esieve hP E q hq3 (by omega) (by omega) (mod_of_dvd_odd hqe hemod)
  have hq6 := exponent_divisor_mod_six hn hS heodd hqe
  by_contra hlt
  have cases : q = 289 ∨ q = 295 ∨ q = 301 := by omega
  rcases cases with rfl | rfl | rfl <;> norm_num at hq

theorem exponent_ge307 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (heodd : Odd (n.factorization 5)) : 307 ≤ n.factorization 5 := by
  have he := exponent_gt_283 hn hS heodd
  have hp := Nat.minFac_prime (show n.factorization 5 ≠ 1 by omega)
  exact (exponent_prime_divisor_ge307 hn hS heodd hp (Nat.minFac_dvd _)).trans
    (Nat.le_of_dvd (by omega) (Nat.minFac_dvd _))

end SoleFiveParameters
