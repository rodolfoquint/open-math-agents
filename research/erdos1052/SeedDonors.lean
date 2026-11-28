import ComponentBudgets
import Mathlib.NumberTheory.Multiplicity

/-! # Odd-valuation donors for a unitary-perfect seed

Here a component at a prime p is p^v_p(n) + 1. When 3 and 5 both occur
exactly once and four divides the exponent of 2, a repeated prime q = 2
modulo 3 receives odd valuation from the seed and a second, distinct
prime component. This strengthens the earlier repeated-prime witness in
Jacklarmer's sparse-Fermat helpers at commit d1f8bb72fd3da851b6e8b2d0822846e99c6fce29.
The five-source parity observation is credited at its use below.

The 65537 corollary uses the lifting-the-exponent lemma and classifies a
simple donor under the displayed hypotheses. If 65537 is the only repeated
odd prime, some prime divisor of n is at least 3014701. If the first donor
is 262147, its own donor is at least 13107349. The singleton theorem also
shows that the exponent a is sixteen times an odd t with even valuation at
65537. These are necessary conditions
for the exceptional family of Erdős problem 1052. The uniform exponent bound
in the registered problem remains open.

Import ComponentBudgets.lean from the same directory with Lean 4.33.1.
Its header gives the pinned formal-conjectures and registered-parent inputs.
-/

namespace SeedParity

/-- An integer equal to two modulo three has an odd-multiplicity prime factor
that is also two modulo three. -/
theorem exists_odd_seed_factor {d : ℕ} (hd : d % 3 = 2) :
    ∃ q ∈ d.primeFactors, q % 3 = 2 ∧ Odd (d.factorization q) := by
  by_contra h
  have hd0 : d ≠ 0 := by omega
  have hunit : ∀ p ∈ d.primeFactors, p ^ d.factorization p ≡ 1 [MOD 3] := by
    intro p hp
    have hp0 : p % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ d := (Nat.dvd_of_mod_eq_zero h0).trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    by_cases hp1 : p % 3 = 1
    · have hp1' : p ≡ 1 [MOD 3] := hp1
      simpa only [one_pow] using hp1'.pow (d.factorization p)
    · have hp2 : p % 3 = 2 := by omega
      have he : Even (d.factorization p) := Nat.not_odd_iff_even.mp
        (fun he => h ⟨p, hp, hp2, he⟩)
      obtain ⟨j, hj⟩ := he
      have hp2' : p ≡ 2 [MOD 3] := hp2
      have hsq : p ^ 2 ≡ 1 [MOD 3] := (hp2'.pow 2).trans (by decide)
      rw [hj, ← two_mul, pow_mul]
      simpa only [one_pow] using hsq.pow j
  have hprod : (∏ p ∈ d.primeFactors, p ^ d.factorization p) ≡ 1 [MOD 3] :=
    Finset.prod_induction _ (fun x : ℕ => x ≡ 1 [MOD 3])
      (fun _ _ h1 h2 => by simpa only [one_mul] using h1.mul h2) (by rfl) hunit
  rw [← Nat.prod_primeFactors_pow_factorization hd0] at hprod
  change d % 3 = 1 % 3 at hprod
  omega

end SeedParity

namespace SeedParity

/-- The factor from 5 consumes the unique factor of 3. This is the
five-source observation of E1052Residue.even_of_five_source, here derived
from the component valuation bound used in our preceding file. -/
theorem even_at_other_two_mod_three {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hq : q.Prime) (hq5 : q ≠ 5) (hqr : q % 3 = 2) :
    Even (n.factorization q) := by
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hq, Nat.dvd_of_factorization_pos (p := q) ho.pos.ne', hn.2.ne'⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨by decide, Nat.dvd_of_factorization_pos (p := 5) (by omega), hn.2.ne'⟩
  have hsub : ({5,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with hp | hp
    · simpa only [hp] using h5mem
    · simpa only [Finset.mem_singleton.mp hp] using hqmem
  have hc := UnitaryParityBudget.odd_charge_le hn Nat.prime_three (by decide) {5,q}
    hsub (fun _ => 1) (by
      intro p hp
      rcases Finset.mem_insert.mp hp with h | h
      · subst p
        rw [h5]
        decide
      · have hx : p = q := Finset.mem_singleton.mp h
        subst p
        have hd := ho.nat_add_dvd_pow_add_pow q 1
        simp only [one_pow] at hd
        simpa only [pow_one] using (show 3 ∣ q + 1 by omega).trans hd)
  simp [h3, Ne.symm hq5] at hc

/-- The exponent of 65537 in the seed is one plus its exponent in the
odd multiplier of 16. -/
theorem seed_65537_valuation (t : ℕ) (ht : Odd t) :
    (2 ^ (16 * t) + 1).factorization 65537 = 1 + t.factorization 65537 := by
  let _ : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have h := padicValNat.pow_add_pow (p := 65537) (x := 2^16) (y := 1)
    (by decide) (by decide) (by decide) ht
  rw [Nat.factorization_def _ (Fact.out : Nat.Prime 65537)]
  rw [Nat.factorization_def _ (Fact.out : Nat.Prime 65537)]
  simpa only [one_pow, ← pow_mul, show (2:ℕ)^16 + 1 = 65537 by decide, padicValNat_self] using h

end SeedParity

namespace SeedParity

theorem seed_65537_dvd_iff_mod (a : ℕ) :
    65537 ∣ 2 ^ a + 1 ↔ a % 32 = 16 := by
  have hperiod (k : ℕ) : 2 ^ (32 * k) % 65537 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have hreduce : (2 ^ a + 1) % 65537 = (2 ^ (a % 32) + 1) % 65537 := by
    calc
      (2 ^ a + 1) % 65537 =
          (2 ^ (a % 32 + 32 * (a / 32)) + 1) % 65537 := by
        rw [Nat.mod_add_div]
      _ = (2 ^ (a % 32) + 1) % 65537 := by
        rw [pow_add, Nat.add_mod, Nat.mul_mod, hperiod, mul_one, ← Nat.add_mod]
        exact Nat.mod_add_mod _ _ _
  have hcheck : ∀ r : Fin 32, (2 ^ r.val + 1) % 65537 = 0 ↔ r.val = 16 := by
    decide +kernel
  rw [Nat.dvd_iff_mod_eq_zero, hreduce]
  exact hcheck ⟨a % 32, Nat.mod_lt _ (by decide)⟩

theorem seed_65537_dvd_iff_odd_multiple (a : ℕ) :
    65537 ∣ 2 ^ a + 1 ↔ ∃ t : ℕ, a = 16 * t ∧ Odd t := by
  rw [seed_65537_dvd_iff_mod]
  constructor
  · intro h
    refine ⟨2 * (a / 32) + 1, ?_, ⟨a / 32, by omega⟩⟩
    omega
  · rintro ⟨t, ht, k, hk⟩
    omega

end SeedParity

namespace SeedParity

theorem seed_65537_odd_valuation {a : ℕ}
    (hodd : Odd ((2 ^ a + 1).factorization 65537)) :
    ∃ t : ℕ, a = 16 * t ∧ Odd t ∧ Even (t.factorization 65537) := by
  have hd : 65537 ∣ 2 ^ a + 1 := Nat.dvd_of_factorization_pos hodd.pos.ne'
  obtain ⟨t, ha, ht⟩ := (seed_65537_dvd_iff_odd_multiple a).mp hd
  refine ⟨t, ha, ht, ?_⟩
  rw [ha, seed_65537_valuation t ht] at hodd
  obtain ⟨k, hk⟩ := hodd
  exact ⟨k, by omega⟩

end SeedParity

namespace UnitaryParityBudget

theorem odd_donor_of_seed {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (h2 : 2 ∈ n.primeFactors)
    (htotal : Even (n.factorization q))
    (hseed : Odd ((2 ^ n.factorization 2 + 1).factorization q)) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ q ∧
      Odd ((p ^ n.factorization p + 1).factorization q) := by
  have hbalance : (∑ p ∈ n.primeFactors,
      (p ^ n.factorization p + 1).factorization q) = n.factorization q := by
    have h := congrArg (fun k : ℕ => k.factorization q)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod_apply (fun _ _ => by omega),
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply] at h
    simpa [hq2, Ne.symm hq2, Nat.add_comm] using h
  by_contra hnone
  push Not at hnone
  have hrest : Even (∑ p ∈ n.primeFactors.erase 2,
      (p ^ n.factorization p + 1).factorization q) := by
    apply Finset.even_sum
    intro p hp
    obtain ⟨hp2, hp⟩ := Finset.mem_erase.mp hp
    by_cases hpq : p = q
    · subst p
      have he : 0 < n.factorization q :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
      have hpow : q ∣ q ^ n.factorization q := dvd_pow_self q he.ne'
      have hz : (q ^ n.factorization q + 1).factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by
          intro hd
          exact hq.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr hd))
      simp [hz]
    · exact Nat.not_odd_iff_even.mp (hnone p hp hp2 hpq)
  have hsum := hrest.add_odd hseed
  rw [Finset.sum_erase_add _ _ h2, hbalance] at hsum
  exact (Nat.not_odd_iff_even.mpr htotal) hsum

end UnitaryParityBudget

namespace UnitaryParityBudget

theorem donor_coefficient {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 2) (hd : q ∣ p + 1) :
    ∃ k : ℕ, p + 1 = (6 * k + 4) * q := by
  obtain ⟨d, hd⟩ := hd
  have hp2 : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp; omega
  have hq2 : q % 2 = 1 := by obtain ⟨k, hk⟩ := hq; omega
  have hp6 : p % 6 = 1 := by omega
  have hq6 : q % 6 = 5 := by omega
  have he : (5 * (d % 6)) % 6 = 2 := by
    have h := congrArg (fun x : ℕ => x % 6) hd
    simpa [Nat.add_mod, Nat.mul_mod, hp6, hq6] using h.symm
  have hd6 : d % 6 = 4 := by
    have hlt : d % 6 < 6 := Nat.mod_lt _ (by decide)
    omega
  refine ⟨d / 6, ?_⟩
  have heq : d = 6 * (d / 6) + 4 := by omega
  calc
    p + 1 = q * d := hd
    _ = q * (6 * (d / 6) + 4) := congrArg (q * ·) heq
    _ = (6 * (d / 6) + 4) * q := Nat.mul_comm _ _

theorem donor_four_mul_le {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 2) (hd : q ∣ p + 1) :
    4 * q ≤ p + 1 := by
  obtain ⟨k, hk⟩ := donor_coefficient hp hq hp3 hq3 hd
  rw [hk]
  gcongr
  omega

set_option maxHeartbeats 2000000 in
theorem donor_65537_gap {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (hd : 65537 ∣ p + 1) : p = 262147 ∨ 3014701 ≤ p := by
  have hne : p ≠ 2 := by
    intro h
    subst p
    norm_num at hp3
  have hodd : Odd p := hp.odd_of_ne_two hne
  have hqodd : Odd 65537 := ⟨32768, by omega⟩
  obtain ⟨k, hk⟩ := donor_coefficient hodd hqodd hp3 (by omega) hd
  clear hodd hqodd hne hd hp3
  by_cases h : 7 ≤ k
  · right; nlinarith [hk]
  · have hlt : k < 7 := by omega
    interval_cases k
    · left; nlinarith [hk]
    all_goals exfalso
    all_goals obtain rfl : p = _ := Nat.eq_sub_of_add_eq hk
    all_goals norm_num at hp

end UnitaryParityBudget

namespace UnitaryParityBudget

theorem simple_target_unique_source {n p q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hp : p.Prime) (hp2 : p ≠ 2)
    (he : n.factorization p = 1)
    (hseed : ¬ p ∣ 2 ^ n.factorization 2 + 1)
    (hexception : ¬ p ∣ q ^ n.factorization q + 1) :
    ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ q ∧ r ≠ p ∧
      p ∣ r ^ n.factorization r + 1 ∧
      (r ^ n.factorization r + 1).factorization p = 1 ∧
      ∀ t ∈ n.primeFactors, p ∣ t ^ n.factorization t + 1 → t = r := by
  have hbalance : (∑ r ∈ n.primeFactors,
      (r ^ n.factorization r + 1).factorization p) = 1 := by
    have h := congrArg (fun k : ℕ => k.factorization p)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod_apply (fun _ _ => by omega),
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply] at h
    simpa [hp2, Ne.symm hp2, he, Nat.add_comm] using h
  obtain ⟨r, hr, hpos⟩ := Finset.sum_pos_iff.mp (show 0 <
      ∑ r ∈ n.primeFactors, (r ^ n.factorization r + 1).factorization p by omega)
  have hle := Finset.single_le_sum (fun t (_ : t ∈ n.primeFactors) =>
    Nat.zero_le ((t ^ n.factorization t + 1).factorization p)) hr
  have hone : (r ^ n.factorization r + 1).factorization p = 1 := by omega
  have hdvd := Nat.dvd_of_factorization_pos hpos.ne'
  have hr2 : r ≠ 2 := by rintro rfl; exact hseed hdvd
  have hrq : r ≠ q := by rintro rfl; exact hexception hdvd
  have hrp : r ≠ p := by
    intro hrp
    subst r
    have hpow : p ∣ p ^ n.factorization p := by simp [he]
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpow).mpr hdvd)
  refine ⟨r, hr, hr2, hrq, hrp, hdvd, hone, ?_⟩
  intro t ht htdvd
  by_contra htr
  have herase := Finset.sum_erase_add (n.primeFactors)
    (fun r => (r ^ n.factorization r + 1).factorization p) hr
  have hzero : (∑ u ∈ n.primeFactors.erase r,
      (u ^ n.factorization u + 1).factorization p) = 0 := by omega
  have htpos : 0 < (t ^ n.factorization t + 1).factorization p :=
    hp.factorization_pos_of_dvd (by omega) htdvd
  have htz := (Finset.sum_eq_zero_iff.mp hzero) t (Finset.mem_erase.mpr ⟨htr, ht⟩)
  omega

end UnitaryParityBudget

namespace UnitaryParityBudget

private theorem donor_262147_prime : Nat.Prime 262147 := by norm_num

/-- The first possible simple donor to 65537 cannot itself be supplied by
any component at 65537: that base is a square modulo 262147, while -1 is not. -/
theorem donor_262147_not_dvd_65537_pow_add_one (e : ℕ) :
    ¬ 262147 ∣ 65537 ^ e + 1 := by
  let : Fact (Nat.Prime 262147) := ⟨donor_262147_prime⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff (65537 ^ e + 1) 262147).mpr h
  push_cast at hz
  have he : (65537 : ZMod 262147) ^ e = -1 := eq_neg_of_add_eq_zero_left hz
  have hb : (131074 : ZMod 262147) ^ 2 = 65537 := by decide +kernel
  have hs : ((131074 : ZMod 262147) ^ e) ^ 2 = -1 := by
    rw [← pow_mul, Nat.mul_comm e 2, pow_mul, hb, he]
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs (by decide)

/-- At an even exponent the two-component is a square modulo 262147, so it
also cannot supply this possible simple donor. -/
theorem donor_262147_not_dvd_two_pow_add_one {a : ℕ} (ha : Even a) :
    ¬ 262147 ∣ 2 ^ a + 1 := by
  let : Fact (Nat.Prime 262147) := ⟨donor_262147_prime⟩
  intro h
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) 262147).mpr h
  push_cast at hz
  have he : (2 : ZMod 262147) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  obtain ⟨b, rfl⟩ := ha
  have hs : ((2 : ZMod 262147) ^ b) ^ 2 = -1 := by
    simpa [pow_add, pow_two] using he
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hs (by decide)

end UnitaryParityBudget

namespace UnitaryParityBudget

theorem donor_coefficient_one {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (hd : q ∣ p + 1) :
    ∃ k : ℕ, p + 1 = (6 * k + 2) * q := by
  obtain ⟨d, hd⟩ := hd
  have hp2 : p % 2 = 1 := by obtain ⟨k, hk⟩ := hp; omega
  have hq2 : q % 2 = 1 := by obtain ⟨k, hk⟩ := hq; omega
  have hp6 : p % 6 = 1 := by omega
  have hq6 : q % 6 = 1 := by omega
  have hd6 : d % 6 = 2 := by
    have h := congrArg (fun x : ℕ => x % 6) hd
    simpa [Nat.add_mod, Nat.mul_mod, hp6, hq6] using h.symm
  refine ⟨d / 6, ?_⟩
  have heq : d = 6 * (d / 6) + 2 := by omega
  calc
    p + 1 = q * d := hd
    _ = q * (6 * (d / 6) + 2) := congrArg (q * ·) heq
    _ = (6 * (d / 6) + 2) * q := Nat.mul_comm _ _

theorem donor_262147_bound {r : ℕ} (hr : r.Prime) (hr3 : r % 3 = 1)
    (hd : 262147 ∣ r + 1) : 13107349 ≤ r := by
  have hne : r ≠ 2 := by
    intro h
    subst r
    norm_num at hr3
  have hodd : Odd r := hr.odd_of_ne_two hne
  have hqodd : Odd 262147 := ⟨131073, by omega⟩
  obtain ⟨k, hk⟩ := donor_coefficient_one hodd hqodd hr3 (by omega) hd
  clear hodd hqodd hne hd hr3
  by_cases h : 8 ≤ k
  · nlinarith [hk]
  have hlt : k < 8 := by omega
  interval_cases k
  · have heq : r = 524293 := by omega
    subst r
    exact False.elim ((Nat.not_prime_of_dvd_of_lt
      (by norm_num : 7 ∣ 524293) (by norm_num) (by norm_num)) hr)
  · have heq : r = 2097175 := by omega
    subst r
    exact False.elim ((Nat.not_prime_of_dvd_of_lt
      (by norm_num : 5 ∣ 2097175) (by norm_num) (by norm_num)) hr)
  · have heq : r = 3670057 := by omega
    subst r
    exact False.elim ((Nat.not_prime_of_dvd_of_lt
      (by norm_num : 359 ∣ 3670057) (by norm_num) (by norm_num)) hr)
  · have heq : r = 5242939 := by omega
    subst r
    exact False.elim ((Nat.not_prime_of_dvd_of_lt
      (by norm_num : 13 ∣ 5242939) (by norm_num) (by norm_num)) hr)
  · have heq : r = 6815821 := by omega
    subst r
    exact False.elim ((Nat.not_prime_of_dvd_of_lt
      (by norm_num : 113 ∣ 6815821) (by norm_num) (by norm_num)) hr)
  · have heq : r = 8388703 := by omega
    subst r
    exact False.elim ((Nat.not_prime_of_dvd_of_lt
      (by norm_num : 2017 ∣ 8388703) (by norm_num) (by norm_num)) hr)
  · have heq : r = 9961585 := by omega
    subst r
    exact False.elim ((Nat.not_prime_of_dvd_of_lt
      (by norm_num : 5 ∣ 9961585) (by norm_num) (by norm_num)) hr)
  · have heq : r = 11534467 := by omega
    subst r
    exact False.elim ((Nat.not_prime_of_dvd_of_lt
      (by norm_num : 7 ∣ 11534467) (by norm_num) (by norm_num)) hr)

end UnitaryParityBudget

namespace SeedParity

private theorem fourth_seed_residues {a : ℕ} (h4 : 4 ∣ a) :
    (2^a + 1) % 3 = 2 ∧ ¬5 ∣ 2^a + 1 := by
  obtain ⟨j, rfl⟩ := h4
  have h {m : ℕ} (hm : (2^4 : ℕ) ≡ 1 [MOD m]) :
      (2^(4*j) + 1 : ℕ) ≡ 2 [MOD m] := by
    simpa [pow_mul] using (hm.pow j).add_right 1
  have h3 := h (m := 3) (by decide)
  have h5 := h (m := 5) (by decide)
  change _ % 5 = 2 % 5 at h5
  exact ⟨h3, by omega⟩

/-- In the five-chain family some prime appears to odd exponent both in
the seed and in a second, odd-prime component. Its total exponent is even. -/
theorem seed_and_odd_donor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (h3 : n.factorization 3 = 1)
    (h5 : n.factorization 5 = 1) (h4 : 4 ∣ n.factorization 2) :
    ∃ q ∈ (2 ^ n.factorization 2 + 1).primeFactors,
      q % 3 = 2 ∧ Odd ((2 ^ n.factorization 2 + 1).factorization q) ∧
      Even (n.factorization q) ∧ q^2 ∣ n ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ q ∧
        Odd ((p ^ n.factorization p + 1).factorization q) := by
  obtain ⟨hres, hnot5⟩ := fourth_seed_residues h4
  obtain ⟨q, hq, hq3, hodd⟩ := exists_odd_seed_factor hres
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have ha0 : n.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp h2
  have hq2 : q ≠ 2 := by
    rintro rfl
    have ht := dvd_pow_self 2 ha0
    omega
  have hev := even_at_other_two_mod_three hn h3 h5 hqp (fun h => hnot5 (h ▸ hqd)) hq3
  have hbal : 2 ^ n.factorization 2 + 1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, add_comm]
    exact Finset.dvd_prod_of_mem _ h2
  have hd : q ∣ n := (hqp.dvd_mul.mp (hqd.trans hbal)).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h))
  have hepos := hqp.factorization_pos_of_dvd hn.2.ne' hd
  have hsquare : q^2 ∣ n := (hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by
    obtain ⟨k, hk⟩ := hev
    omega)
  exact ⟨q,hq,hq3,hodd,hev,hsquare,
    UnitaryParityBudget.odd_donor_of_seed hn hqp hq2 h2 hev hodd⟩

private theorem one_of_simple {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (hs : ¬p^2 ∣ n) : n.factorization p = 1 := by
  have hl : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  have hu := mt ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn).mpr hs
  omega

private theorem large_donor {l p : ℕ} (hl : 6 < l) (hd : l ∣ p + 1) : 5 < p := by
  have := Nat.le_of_dvd (Nat.succ_pos p) hd
  omega

private theorem simple_mod_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) (h5 : n.factorization 5 = 1)
    (hp : p.Prime) (he : n.factorization p = 1) (hlarge : 5 < p) : p % 3 = 1 := by
  have h2 : p % 3 ≠ 2 := by
    intro h
    have hh := even_at_other_two_mod_three hn h3 h5 hp (Nat.ne_of_gt hlarge) h
    rw [he] at hh
    exact (by decide : ¬Even 1) hh
  have h0 : p % 3 ≠ 0 := by
    intro h
    have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  clear * - h0 h2
  omega

/-- If the odd multiplier of sixteen has even 65537-adic valuation, 65537
must receive an odd valuation from a different odd prime component. For a
simple donor this gives an explicit gap between its two smallest candidates. -/
theorem donor_to_65537 {n t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (h3 : n.factorization 3 = 1)
    (h5 : n.factorization 5 = 1) (ha : n.factorization 2 = 16*t)
    (ht : Odd t) (het : Even (t.factorization 65537)) :
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 65537 ∧
      Odd ((p ^ n.factorization p + 1).factorization 65537) ∧
      (p^2 ∣ n ∨ (n.factorization p = 1 ∧ (p = 262147 ∨ 3014701 ≤ p))) := by
  have hprime : Nat.Prime 65537 := by norm_num
  have hev := even_at_other_two_mod_three hn h3 h5 hprime (by decide) (by decide)
  have hodd : Odd ((2 ^ n.factorization 2 + 1).factorization 65537) := by
    rw [ha, seed_65537_valuation t ht]
    obtain ⟨k, hk⟩ := het
    exact ⟨k, by omega⟩
  obtain ⟨p,hpm,hp2,hpq,hs⟩ :=
    UnitaryParityBudget.odd_donor_of_seed hn hprime (by decide) h2 hev hodd
  refine ⟨p,hpm,hp2,hpq,hs,?_⟩
  have hpp := Nat.prime_of_mem_primeFactors hpm
  by_cases hsq : p^2 ∣ n
  · exact Or.inl hsq
  right
  have he := one_of_simple hn.2.ne' hpm hsq
  have hd : 65537 ∣ p+1 := by
    rw [he, pow_one] at hs
    exact Nat.dvd_of_factorization_pos hs.pos.ne'
  have hp3 := simple_mod_three hn h3 h5 hpp he (large_donor (by decide : 6 < 65537) hd)
  exact ⟨he, UnitaryParityBudget.donor_65537_gap hpp hp3 hd⟩

end SeedParity

namespace SeedParity

/-- With 65537 as the only repeated odd prime, the second odd donor is
simple. If it is the first candidate 262147, its own unique source is an
even larger simple prime. The divisibility statements record both edges. -/
theorem singleton_donor_chain {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (h3 : n.factorization 3 = 1)
    (h5 : n.factorization 5 = 1) (h4 : 4 ∣ n.factorization 2)
    (hsingle : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q = 65537) :
    Odd ((2 ^ n.factorization 2 + 1).factorization 65537) ∧
    ∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ 65537 ∣ p+1 ∧
      (3014701 ≤ p ∨ (p = 262147 ∧ ∃ r ∈ n.primeFactors, n.factorization r = 1 ∧
        262147 ∣ r+1 ∧ 13107349 ≤ r)) := by
  obtain ⟨q, hq, _, hodd, _, hsq, p, hpm, hp2, hpq, hs⟩ :=
    seed_and_odd_donor hn h2 h3 h5 h4
  have ha0 : n.factorization 2 ≠ 0 := Finsupp.mem_support_iff.mp h2
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := Nat.dvd_of_mem_primeFactors hq
    have ht := dvd_pow_self 2 ha0
    omega
  obtain rfl := hsingle q (Nat.prime_of_mem_primeFactors hq) hq2 hsq
  have simple {x : ℕ} (hx : x ∈ n.primeFactors) (hx2 : x ≠ 2) (hxe : x ≠ 65537) :
      n.factorization x = 1 :=
    one_of_simple hn.2.ne' hx (fun h => hxe (hsingle x (Nat.prime_of_mem_primeFactors hx) hx2 h))
  have hep := simple hpm hp2 hpq
  have hd : 65537 ∣ p+1 := by
    rw [hep,pow_one] at hs
    exact Nat.dvd_of_factorization_pos hs.pos.ne'
  have hpp := Nat.prime_of_mem_primeFactors hpm
  have hpr := simple_mod_three hn h3 h5 hpp hep (large_donor (by decide : 6 < 65537) hd)
  refine ⟨hodd,p,hpm,hep,hd,?_⟩
  rcases UnitaryParityBudget.donor_65537_gap hpp hpr hd with h | h
  · right
    refine ⟨h,?_⟩
    subst p
    have ha_even : Even (n.factorization 2) := by
      obtain ⟨k,hk⟩ := h4
      exact ⟨2*k, by omega⟩
    obtain ⟨r,hrm,hr2,hrq,_,hrd,_,_⟩ := UnitaryParityBudget.simple_target_unique_source
      hn hpp (by decide) hep
      (UnitaryParityBudget.donor_262147_not_dvd_two_pow_add_one ha_even)
      (UnitaryParityBudget.donor_262147_not_dvd_65537_pow_add_one _)
    have her := simple hrm hr2 hrq
    rw [her,pow_one] at hrd
    have hrp := Nat.prime_of_mem_primeFactors hrm
    have hrr := simple_mod_three hn h3 h5 hrp her (large_donor (by decide : 6 < 262147) hrd)
    exact ⟨r,hrm,her,hrd,UnitaryParityBudget.donor_262147_bound hrp hrr hrd⟩
  · exact Or.inl h

/-- A uniform lower bound for the largest prime factor in this singled-out
exceptional family. -/
theorem singleton_large_prime {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (h3 : n.factorization 3 = 1)
    (h5 : n.factorization 5 = 1) (h4 : 4 ∣ n.factorization 2)
    (hsingle : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q = 65537) :
    ∃ p ∈ n.primeFactors, 3014701 ≤ p := by
  obtain ⟨_,p,hp,_,_,h | h⟩ := singleton_donor_chain hn h2 h3 h5 h4 hsingle
  · exact ⟨p,hp,h⟩
  · obtain ⟨_,r,hr,_,_,hlarge⟩ := h
    exact ⟨r,hr,(by decide : 3014701 ≤ 13107349).trans hlarge⟩

/-- The seed restriction and large-prime bound hold simultaneously. -/
theorem singleton_frontier {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (h3 : n.factorization 3 = 1)
    (h5 : n.factorization 5 = 1) (h4 : 4 ∣ n.factorization 2)
    (hsingle : ∀ q : ℕ, q.Prime → q ≠ 2 → q^2 ∣ n → q = 65537) :
    (∃ t : ℕ, n.factorization 2 = 16*t ∧ Odd t ∧ Even (t.factorization 65537)) ∧
      ∃ p ∈ n.primeFactors, 3014701 ≤ p :=
  ⟨seed_65537_odd_valuation (singleton_donor_chain hn h2 h3 h5 h4 hsingle).1,
    singleton_large_prime hn h2 h3 h5 h4 hsingle⟩

end SeedParity
