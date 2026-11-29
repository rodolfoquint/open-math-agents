import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2

/-!
Physical parameter constraints for a unitary-perfect number whose unique
repeated odd prime is 5 and whose exponent at 5 is odd.

The exponent sieve is @adammcarter's registered #12506, `esieve`:
https://github.com/lefttosolve2/open-math-agents/pull/12506 .
The Fermat-factor argument is @DPS0340's registered #44600, the `ha4` proof
inside `main`, using its public `exists_fermat_prime_ge9`:
https://github.com/lefttosolve2/open-math-agents/pull/44600 .
Here it is exposed without the original branch's lower bound a >= 20;
positivity of a follows from the existing evenness theorem for physical UPNs.
The normalized balance, parity collision and physical setup are inherited
from @adammcarter's ancestor reductions. No open child is assumed.
-/

namespace SoleFiveParameters

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts one_add_pow_dvd_of_odd_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1
  (esieve not_odd_odd tpd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2
  (exists_fermat_prime_ge9)

theorem exponent_gt_283 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (heodd : Odd (n.factorization 5)) :
    283 < n.factorization 5 := by
  obtain ⟨hP, _, E⟩ := setup hn hS
  have h52 : 5 ^ 2 ∣ n := ((hS 5).mpr rfl).2.2
  have he2 : 2 ≤ n.factorization 5 :=
    (Nat.prime_five.pow_dvd_iff_le_factorization hn.2.ne').mp h52
  have hemod := Nat.odd_iff.mp heodd
  by_contra hle
  exact esieve hP E (n.factorization 5) (by omega) (by omega)
    (by omega) (Nat.mod_eq_of_lt (by omega))

theorem binary_mod_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (heodd : Odd (n.factorization 5)) :
    padicValNat 2 n % 4 = 2 := by
  obtain ⟨hP, _, E⟩ := setup hn hS
  have hae : padicValNat 2 n % 2 = 0 := by
    by_contra hne
    exact not_odd_odd hP E (by omega) (Nat.odd_iff.mp heodd)
  have ha0 : padicValNat 2 n ≠ 0 := by
    have hp := Nat.prime_two.factorization_pos_of_dvd hn.2.ne'
      (two_dvd_of_isUnitaryPerfect hn)
    rw [Nat.factorization_def n Nat.prime_two] at hp
    omega
  obtain ⟨_, S2, _, _, _, _, _, S8⟩ := facts hP (hK5 (n.factorization 5)) E
  have h3K : 3 ∣ 1 + 5 ^ n.factorization 5 :=
    (by norm_num : 3 ∣ 1 + 5 ^ 1).trans
      (one_add_pow_dvd_of_odd_mul (z := 5) (e0 := 1)
        (e := n.factorization 5) (by rw [mul_one]; exact Nat.odd_iff.mp heodd))
  have h3cl := S8 3 (by norm_num) (by norm_num) (by decide) h3K
  by_contra hne
  have h4a : 4 ∣ padicValNat 2 n := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set a := padicValNat 2 n
  set k := padicValNat 2 a
  have hk2 : 2 ≤ k := (padicValNat_dvd_iff_le ha0).mp (by simpa using h4a)
  obtain ⟨u, hu⟩ : 2 ^ k ∣ a := pow_padicValNat_dvd
  have hu_odd : u % 2 = 1 := by
    by_contra h2
    have h2u : 2 ∣ u := by omega
    have hkp1 : 2 ^ (k + 1) ∣ a := by
      rw [hu, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) h2u
    have := (padicValNat_dvd_iff_le ha0).mp hkp1
    omega
  have hmod : a % (2 * 2 ^ k) = 2 ^ k := by
    have hpos : 0 < 2 ^ k := by positivity
    set q0 := u / 2
    have ha_eq : a = 2 ^ k + 2 * 2 ^ k * q0 := by
      have hu' : u = 2 * q0 + 1 := by omega
      calc a = 2 ^ k * u := hu
        _ = 2 ^ k * (2 * q0 + 1) := by rw [hu']
        _ = 2 ^ k + 2 * 2 ^ k * q0 := by ring
    rw [ha_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨q, hqp, hq2, hq5, hq3, hqd⟩ := exists_fermat_prime_ge9 hk2
  have hqP := S2 q hqp hq2 (by simp [hq5]) (hqd.trans (tpd hmod))
  exact h3cl q hqP hq3

theorem parameters {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (heodd : Odd (n.factorization 5)) :
    283 < n.factorization 5 ∧ padicValNat 2 n % 4 = 2 :=
  ⟨exponent_gt_283 hn hS heodd, binary_mod_four hn hS heodd⟩

end SoleFiveParameters
