import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-! # Multiplicity of simple component donors to a repeated odd prime

At a repeated prime, the exact component product supplies at least two
units of valuation. If all contributing components are simple, then one
carries a square or two distinct components contribute. -/

namespace QSimpleSources

theorem square_or_two_sources {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hrep : z ^ 2 ∣ n)
    (hsimple : ∀ p ∈ n.primeFactors, z ∣ p ^ n.factorization p + 1 →
      p ≠ 2 ∧ n.factorization p = 1) :
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ z ^ 2 ∣ p + 1) ∨
    (∃ p ∈ n.primeFactors, ∃ r ∈ n.primeFactors, p < r ∧ p ≠ 2 ∧ r ≠ 2 ∧
      n.factorization p = 1 ∧ n.factorization r = 1 ∧ z ∣ p + 1 ∧ z ∣ r + 1) := by
  let w (p : ℕ) := (p ^ n.factorization p + 1).factorization z
  have balance : ∑ p ∈ n.primeFactors, w p = n.factorization z := by
    have h := congrArg (fun k : ℕ => k.factorization z)
      (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
    rw [Nat.factorization_prod_apply (fun _ _ => by omega),
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply] at h
    simpa [w, hz2, Ne.symm hz2, Nat.add_comm] using h
  have ht := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp hrep
  have simple {p : ℕ} (hp : p ∈ n.primeFactors) (hw : 0 < w p) :
      p ≠ 2 ∧ n.factorization p = 1 ∧ z ∣ p + 1 := by
    have hd := Nat.dvd_of_factorization_pos (n := p ^ n.factorization p + 1) hw.ne'
    obtain ⟨h2, he⟩ := hsimple p hp hd
    exact ⟨h2, he, by simpa only [he, pow_one] using hd⟩
  obtain ⟨p, hp, hw⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ p ∈ n.primeFactors, w p by omega)
  obtain ⟨hp2, hep, hpd⟩ := simple hp hw
  by_cases hw2 : 2 ≤ w p
  · left
    have hd := (hz.pow_dvd_iff_le_factorization (show p ^ n.factorization p + 1 ≠ 0 by omega)).mpr hw2
    exact ⟨p, hp, hp2, hep, by simpa only [hep, pow_one] using hd⟩
  · right
    have herase := n.primeFactors.sum_erase_add w hp
    obtain ⟨r, hrest, hrw⟩ := Finset.sum_pos_iff.mp
      (show 0 < ∑ r ∈ n.primeFactors.erase p, w r by omega)
    obtain ⟨hne, hr⟩ := Finset.mem_erase.mp hrest
    obtain ⟨hr2, her, hrd⟩ := simple hr hrw
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨r, hr, p, hp, hlt, hr2, hp2, her, hep, hrd, hpd⟩
    · exact ⟨p, hp, r, hr, hgt, hp2, hr2, hep, her, hpd, hrd⟩

/-- A prime one below an even multiple of z cannot equal 2z-1 when
z is eleven modulo twelve. The next possible multipliers are four and six. -/
theorem simple_donor_gap {p z : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hz : z % 12 = 11) (hd : z ∣ p + 1) :
    p + 1 = 4 * z ∨ 6 * z ≤ p + 1 := by
  obtain ⟨k, hk⟩ := hd
  have ho : p % 2 = 1 := by obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2; omega
  have hzo : z % 2 = 1 := by omega
  have hk2 : k % 2 = 0 := by
    have h := congrArg (fun x : ℕ => x % 2) hk
    change (p + 1) % 2 = z * k % 2 at h
    rw [Nat.mul_mod, hzo, one_mul, Nat.mod_mod] at h
    omega
  by_cases hlarge : 6 ≤ k
  · right
    rw [hk, Nat.mul_comm z]
    exact Nat.mul_le_mul_right z hlarge
  · have hkne : k ≠ 2 := by
      rintro rfl
      have h3 : 3 ∣ p := by omega
      have := (Nat.dvd_prime hp).mp h3
      omega
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk
    have hk4 : k = 4 := by omega
    left
    simpa [hk4, Nat.mul_comm] using hk

theorem double_of_odd_dvd {d m : ℕ} (hd : Odd d) (hm : Odd m) (h : d ∣ m + 1) :
    2 * d ≤ m + 1 := by
  obtain ⟨k, hk⟩ := h
  have h0 : k ≠ 0 := by rintro rfl; simp at hk
  have h1 : k ≠ 1 := by
    rintro rfl
    simp at hk
    obtain ⟨i, hi⟩ := hd
    obtain ⟨j, hj⟩ := hm
    omega
  rw [hk, Nat.mul_comm d]
  exact Nat.mul_le_mul_right _ (by omega)

end QSimpleSources

namespace QSimpleSources

/-- A prime 3 modulo 4 cannot divide an even-power component. -/
theorem even_source_impossible {z b e : ℕ} (hz : z.Prime) (hz4 : z % 4 = 3)
    (he : Even e) : ¬ z ∣ b ^ e + 1 := by
  intro hd
  obtain ⟨k, rfl⟩ := he
  have hform : z ∣ (b ^ k) ^ (2 ^ 1) + 1 := by
    simpa [pow_two, pow_add] using hd
  obtain ⟨t, ht⟩ := Nat.pow_pow_add_primeFactors_one_lt hz (by omega) hform
  norm_num at ht
  omega

theorem source_odd {z b e : ℕ} (hz : z.Prime) (hz4 : z % 4 = 3)
    (hd : z ∣ b ^ e + 1) : Odd e := by
  apply Nat.not_even_iff_odd.mp
  exact fun he => even_source_impossible hz hz4 he hd

theorem seed_impossible {z a : ℕ} (hz : z.Prime) (hz12 : z % 12 = 11)
    (ha : a % 2 = 0) : ¬ z ∣ 2 ^ a + 1 :=
  even_source_impossible hz (by omega) (Nat.even_iff.mpr ha)

theorem other_two_mod_three_source_impossible {n q z p : ℕ} (hz : z.Prime)
    (hz12 : z % 12 = 11) (hp : p ∈ n.primeFactors) (hp3 : p % 3 = 2)
    (hpq : p ≠ q)
    (huniq : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q) :
    ¬ z ∣ p ^ n.factorization p + 1 := by
  intro hd
  have he := source_odd hz (by omega) hd
  exact hpq (huniq p hp hp3 (Nat.odd_iff.mp he))

theorem repeated_two_mod_three_source_impossible {n q z p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz12 : z % 12 = 11)
    (hqe : n.factorization q = 1) (hpp : p.Prime) (hpsq : p ^ 2 ∣ n)
    (hp3 : p % 3 = 2)
    (huniq : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q) :
    ¬ z ∣ p ^ n.factorization p + 1 := by
  have he : 2 ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization hn.2.ne').mp hpsq
  have hp : p ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization p ≠ 0)
  exact other_two_mod_three_source_impossible hz hz12 hp hp3 (by rintro rfl; omega) huniq

/-- Any repeated donor in this residue class is 1 modulo 3 and has odd exponent at least 3. -/
theorem repeated_donor_one_mod_three {n q z p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz12 : z % 12 = 11)
    (h3 : n.factorization 3 = 1) (hqe : n.factorization q = 1)
    (hpp : p.Prime) (hpsq : p ^ 2 ∣ n)
    (huniq : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q)
    (hd : z ∣ p ^ n.factorization p + 1) :
    p % 3 = 1 ∧ Odd (n.factorization p) ∧ 3 ≤ n.factorization p := by
  have he : 2 ≤ n.factorization p := (hpp.pow_dvd_iff_le_factorization hn.2.ne').mp hpsq
  have ho := source_odd hz (by omega) hd
  have hnot2 : p % 3 ≠ 2 := by
    intro hp3
    exact repeated_two_mod_three_source_impossible hn hz hz12 hqe hpp hpsq hp3 huniq hd
  have hnot0 : p % 3 ≠ 0 := by
    intro hp3
    have hpdiv : 3 ∣ p := Nat.dvd_of_mod_eq_zero hp3
    have hpEq : p = 3 := ((Nat.dvd_prime hpp).mp hpdiv).resolve_left (by decide) |>.symm
    subst p
    omega
  exact ⟨by omega, ho, by have := Nat.odd_iff.mp ho; omega⟩

end QSimpleSources

namespace QSimpleSources

/-- In the simple exceptional-prime branch, let z be the least repeated odd
prime. If z is eleven modulo twelve, its valuation must come from either
a larger repeated prime of odd exponent at least three, one simple donor
carrying z squared, or two distinct simple donors. Each simple alternative
forces the indicated lower bounds on the donor primes. -/
theorem least_eleven_mod_twelve_sources {n q z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz12 : z % 12 = 11) (hrep : z ^ 2 ∣ n)
    (hmin : ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ 2 ∣ n → z ≤ p)
    (ha : padicValNat 2 n % 2 = 0) (h3 : n.factorization 3 = 1)
    (hqe : n.factorization q = 1)
    (huniq : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 1 → r = q) :
    (∃ p ∈ n.primeFactors, z < p ∧ p % 3 = 1 ∧ Odd (n.factorization p) ∧
       3 ≤ n.factorization p ∧ z ∣ p ^ n.factorization p + 1) ∨
    (∃ p ∈ n.primeFactors, n.factorization p = 1 ∧ z ^ 2 ∣ p + 1 ∧
       2 * z ^ 2 ≤ p + 1) ∨
    (∃ p ∈ n.primeFactors, ∃ r ∈ n.primeFactors, p < r ∧
       n.factorization p = 1 ∧ n.factorization r = 1 ∧ z ∣ p + 1 ∧ z ∣ r + 1 ∧
       4 * z ≤ p + 1 ∧ 6 * z ≤ r + 1) := by
  by_cases hrepeated : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ^ 2 ∣ n ∧ z ∣ p ^ n.factorization p + 1
  · left
    obtain ⟨p, hp, hp2, hpsq, hd⟩ := hrepeated
    obtain ⟨hpm, hodd, he⟩ := repeated_donor_one_mod_three hn hz hz12 h3 hqe
      (Nat.prime_of_mem_primeFactors hp) hpsq huniq hd
    have hle := hmin p hp hp2 hpsq
    exact ⟨p, hp, by omega, hpm, hodd, he, hd⟩
  · right
    have hsimple (p : ℕ) (hp : p ∈ n.primeFactors) (hd : z ∣ p ^ n.factorization p + 1) :
        p ≠ 2 ∧ n.factorization p = 1 := by
      have hp2 : p ≠ 2 := by
        rintro rfl
        rw [Nat.factorization_def n Nat.prime_two] at hd
        exact seed_impossible hz hz12 ha hd
      have hne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      have hlt : ¬ 2 ≤ n.factorization p := by
        intro h
        exact hrepeated ⟨p, hp, hp2,
          ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hn.2.ne').mpr h, hd⟩
      exact ⟨hp2, by omega⟩
    rcases square_or_two_sources hn hz (by omega) hrep hsimple with hs | ht
    · left
      obtain ⟨p, hp, hp2, he, hd⟩ := hs
      have hzo : Odd z := hz.odd_of_ne_two (by omega)
      exact ⟨p, hp, he, hd, double_of_odd_dvd hzo.pow ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2) hd⟩
    · right
      obtain ⟨p, hp, r, hr, hlt, hp2, hr2, hep, her, hpd, hrd⟩ := ht
      have pg := simple_donor_gap (Nat.prime_of_mem_primeFactors hp) hp2 hz12 hpd
      have rg := simple_donor_gap (Nat.prime_of_mem_primeFactors hr) hr2 hz12 hrd
      exact ⟨p, hp, r, hr, hlt, hep, her, hpd, hrd, by omega, by omega⟩

end QSimpleSources
