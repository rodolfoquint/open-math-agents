import PhysicalNineteenOnly

/-!
# Prime-supplier and exponent filters in the odd exponent-eleven branch

This is a thin consequence of the checked `PhysicalNineteenOnly` module:
@aroth01's PR #50432, pinned de958085331fe29f52cf8384c2a4c2dee269b324,
provides the finite no-19 certificate. Its physical specialization uses
@adammcarter's #9785 lower bound and @DPS0340's #43040 forced-prime facts.
The unique supplier of 5 is from `PhysicalFiveSupplier`, preserving
@studer #35627 and @npnelson #40320 / #40666 attribution.

Historical context for the unitary product and successor-factor method:
S. W. Graham, "Unitary Perfect Numbers with Squarefree Odd Part",
The Fibonacci Quarterly 27(4) (1989), 317-322,
https://www.fq.math.ca/Scanned/27-4/graham.pdf . That paper's squarefree
classification is not a claim about the exponent-eleven family here.

The new reusable statements identify every prime supplier of 5 as 19 and
exclude any exponent divisor producing a different such seed prime.
The explicit 1409 exclusion removes a class still present in @mattdorman's
canonical 1450 survivor list, commit 0b356be896ea56217088055891b8a2986042c05e.
The older exclusions 29 and 1289 are not claimed as new.
-/

namespace Erdos1052NineteenOnly

/-- Every actual prime supplier of five is nineteen. -/
theorem prime_supplier_eq_nineteen {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2 = 1)
    (hp : p.Prime) (hpn : p ∣ n) (hfive : 5 ∣ p+1) : p = 19 := by
  obtain ⟨q, _, _, _, _, _, unique⟩ :=
    Erdos1052FiveSupplier.physical_five_supplier hn hS he
  exact (unique p hp hpn hfive).trans
    (unique 19 (by decide) (physical_nineteen_dvd hn hS he ha) (by decide)).symm

/-- The residue-class form of the full supplier conclusion. -/
theorem prime_residue_four_eq_nineteen {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2 = 1)
    (hp : p.Prime) (hpn : p ∣ n) (hmod : p % 5 = 4) : p = 19 := by
  apply prime_supplier_eq_nineteen hn hS he ha hp hpn
  exact Nat.dvd_of_mod_eq_zero (by omega)

/-- A prime other than two in the binary seed belongs to the actual number.
This only uses the actual unitary-divisor product, not the sole-prime branch. -/
theorem prime_seed_dvd_number {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hseed : p ∣ 2 ^ padicValNat 2 n + 1) : p ∣ n := by
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hn.2.ne'⟩
  have hterm := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) h2
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, hfac, Nat.add_comm 1] at hterm
  rcases hp.dvd_mul.mp (hseed.trans hterm) with h | h
  · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)).elim
  · exact h

/-- An odd exponent cannot contain a divisor whose binary seed has a prime
supplier of five different from nineteen. No minimal-order hypothesis is needed. -/
theorem seed_order_filter {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2 = 1)
    (hp : p.Prime) (hmod : p % 5 = 4) (hp19 : p ≠ 19)
    (hseed : p ∣ 2^d+1) : ¬ d ∣ padicValNat 2 n := by
  rintro ⟨k, hk⟩
  have oddk : Odd k := (Nat.odd_mul.mp (hk ▸ Nat.odd_iff.mpr ha)).2
  have lift : 2^d+1 ∣ 2^(d*k)+1 := by
    simpa only [one_pow, ← pow_mul] using Odd.nat_add_dvd_pow_add_pow (2^d) 1 oddk
  have hpseed : p ∣ 2 ^ padicValNat 2 n + 1 := by rw [hk]; exact hseed.trans lift
  have hpn := prime_seed_dvd_number hn (by omega) hp (by omega) hpseed
  exact hp19 (prime_residue_four_eq_nineteen hn hS he ha hp hpn hmod)

/-- Modular formulation suitable for an order or modular-power certificate. -/
theorem modular_order_filter {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2 = 1)
    (hp : p.Prime) (hmod : p % 5 = 4) (hp19 : p ≠ 19)
    (hpow : (2 : ZMod p)^d = -1) : ¬ d ∣ padicValNat 2 n := by
  apply seed_order_filter hn hS he ha hp hmod hp19
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, neg_add_cancel]

/-- Euler's criterion supplies an explicitly described family of
order-filter tests; the prime nineteen itself is the necessary exception. -/
theorem half_prime_not_dvd_of_mod_forty {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2 = 1)
    (hp : p.Prime) (hmod : p % 40 = 19) (hp19 : p ≠ 19) :
    ¬ (p-1)/2 ∣ padicValNat 2 n := by
  let : Fact p.Prime := ⟨hp⟩
  have h8 : p % 8 = 3 := by omega
  have h2 : p % 2 ≠ 0 := by omega
  have hleg : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h2, h8]
  have hpow : (2 : ZMod p)^(p/2) = -1 := by
    have h := legendreSym.eq_pow (p := p) 2
    rw [hleg] at h
    simpa using h.symm
  have hhalf : (p-1)/2 = p/2 := by omega
  rw [hhalf]
  exact modular_order_filter hn hS he ha hp (by omega) hp19 hpow

/-- An explicit additional class retained by the prior 1450 sieve.
Euler's criterion at the prime 2819 supplies the modular-power certificate. -/
theorem not_dvd_1409 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = 3)
    (he : n.factorization 3 = 11) (ha : padicValNat 2 n % 2 = 1) :
    ¬ 1409 ∣ padicValNat 2 n := by
  simpa using half_prime_not_dvd_of_mod_forty (p := 2819) hn hS he ha
    (by norm_num) (by decide) (by decide)

end Erdos1052NineteenOnly
