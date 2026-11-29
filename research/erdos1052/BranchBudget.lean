import SupportCount

/-! Exact conservation of factors other than two and three. The normalized
balance is the registered one-core equation; the counting argument is a direct
corollary of additivity of prime-factor multiplicities. -/

namespace Erdos1052BranchBudget

open Finset ArithmeticFunction Erdos1052SeedSupport

def ordinaryFactors (N : ℕ) : ℕ :=
  cardFactors N - padicValNat 2 N - padicValNat 3 N

theorem ordinaryFactors_eq_sum (N : ℕ) :
    ordinaryFactors N =
      ∑ p ∈ (N.primeFactors.erase 2).erase 3, N.factorization p := by
  have hsum : (∑ p ∈ N.primeFactors.erase 2, N.factorization p) =
      N.factorization 3 +
        ∑ p ∈ (N.primeFactors.erase 2).erase 3, N.factorization p := by
    by_cases h3 : 3 ∈ N.primeFactors.erase 2
    · exact (Finset.sum_erase_add _ _ h3).symm.trans (Nat.add_comm _ _)
    · have h3n : 3 ∉ N.primeFactors := fun h => h3 (mem_erase.mpr ⟨by decide,h⟩)
      have hz : N.factorization 3 = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa only [Nat.support_factorization] using h3n
      simp [Finset.erase_eq_of_notMem h3, hz]
  have h := cardFactors_eq_factorization_add_sum N 2
  rw [hsum, Nat.factorization_def N Nat.prime_two,
    Nat.factorization_def N Nat.prime_three] at h
  dsimp [ordinaryFactors]
  omega

/-- Vanishing ordinary factor count means that every prime factor is two or three. -/
theorem ordinaryFactors_eq_zero_iff (N : ℕ) :
    ordinaryFactors N = 0 ↔ ∀ p ∈ N.primeFactors, p = 2 ∨ p = 3 := by
  rw [ordinaryFactors_eq_sum, Finset.sum_eq_zero_iff]
  constructor
  · intro h p hp
    by_contra! hne
    have hp' : p ∈ (N.primeFactors.erase 2).erase 3 :=
      mem_erase.mpr ⟨hne.2,mem_erase.mpr ⟨hne.1,hp⟩⟩
    have hnz : N.factorization p ≠ 0 := by
      apply Finsupp.mem_support_iff.mp
      simpa only [Nat.support_factorization] using hp
    exact hnz (h p hp')
  · intro h p hp
    obtain ⟨hp3,hp'⟩ := mem_erase.mp hp
    obtain ⟨hp2,hpn⟩ := mem_erase.mp hp'
    exact (h p hpn).elim (fun he => (hp2 he).elim) (fun he => (hp3 he).elim)

theorem two_three_valuation_le_cardFactors (N : ℕ) :
    padicValNat 2 N + padicValNat 3 N ≤ cardFactors N := by
  rw [← Nat.factorization_def N Nat.prime_two,
    ← Nat.factorization_def N Nat.prime_three,
    cardFactors_eq_factorization_add_sum N 2]
  by_cases h3 : 3 ∈ N.primeFactors
  · have h3' : 3 ∈ N.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
    have h := single_le_sum (fun p _ => Nat.zero_le (N.factorization p)) h3'
    omega
  · have hz : N.factorization 3 = 0 := by
      apply Finsupp.notMem_support_iff.mp
      simpa only [Nat.support_factorization] using h3
    omega

theorem ordinaryFactors_mul {M N : ℕ} (hM : M ≠ 0) (hN : N ≠ 0) :
    ordinaryFactors (M*N) = ordinaryFactors M + ordinaryFactors N := by
  have hm := two_three_valuation_le_cardFactors M
  have hn := two_three_valuation_le_cardFactors N
  have h2 := padicValNat.mul (p := 2) hM hN
  have h3 := padicValNat.mul (p := 3) hM hN
  have hc := cardFactors_mul hM hN
  dsimp [ordinaryFactors]
  omega

theorem ordinaryFactors_prod {α : Type*} (P : Finset α) (g : α → ℕ)
    (hg : ∀ p ∈ P, g p ≠ 0) :
    ordinaryFactors (∏ p ∈ P, g p) = ∑ p ∈ P, ordinaryFactors (g p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [ordinaryFactors]
  | @insert p P hp ih =>
      have hp0 := hg p (mem_insert_self _ _)
      have hP0 : ∀ q ∈ P, g q ≠ 0 := fun q hq => hg q (mem_insert_of_mem hq)
      rw [prod_insert hp, ordinaryFactors_mul hp0 (prod_ne_zero_iff.mpr hP0),
        ih hP0, sum_insert hp]

theorem ordinaryFactors_pow {N : ℕ} (hN : N ≠ 0) (e : ℕ) :
    ordinaryFactors (N^e) = e * ordinaryFactors N := by
  induction e with
  | zero => simp [ordinaryFactors]
  | succ e ih =>
      rw [pow_succ, ordinaryFactors_mul (pow_ne_zero _ hN) hN, ih]
      ring

theorem ordinaryFactors_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    ordinaryFactors p = 1 := by
  have h2 : ¬ 2 ∣ p := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have h3 : ¬ 3 ∣ p := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  simp [ordinaryFactors, hp, padicValNat.eq_zero_of_not_dvd h2,
    padicValNat.eq_zero_of_not_dvd h3]

/-- Conservation counts factors with multiplicity. No source graph or
squarefreeness argument is needed once this exact normalized balance is given. -/
theorem normalized_conservation {a e : ℕ} {P : Finset ℕ}
    (ha : 0 < a) (he : 0 < e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) :
    (cardFactors (2^a+1) - padicValNat 3 (2^a+1)) +
      (cardFactors (1+3^e) - padicValNat 2 (1+3^e)) +
      (∑ p ∈ P, ordinaryFactors (p+1)) = P.card := by
  have h2 : ¬ 2 ∣ 2^a+1 := by
    intro h
    have hp : 2 ∣ 2^a := dvd_pow_self _ (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_iff_right hp).mpr h
    norm_num at this
  have h3 : ¬ 3 ∣ 1+3^e := by
    intro h
    have hp : 3 ∣ 3^e := dvd_pow_self _ (by omega)
    have : 3 ∣ 1 := (Nat.dvd_add_iff_left hp).mpr h
    norm_num at this
  have hP0 : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hS0 : ∀ p ∈ P, p+1 ≠ 0 := fun p _ => Nat.succ_ne_zero p
  have left : ordinaryFactors ((2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1))) =
      ordinaryFactors (2^a+1) + ordinaryFactors (1+3^e) +
        ∑ p ∈ P, ordinaryFactors (p+1) := by
    rw [ordinaryFactors_mul (by positivity) (prod_ne_zero_iff.mpr hS0),
      ordinaryFactors_mul (by positivity) (by positivity), ordinaryFactors_prod P _ hS0]
  have right : ordinaryFactors (2^(a+1)*3^e*(∏ p ∈ P, p)) = P.card := by
    rw [ordinaryFactors_mul (by positivity) (prod_ne_zero_iff.mpr hP0),
      ordinaryFactors_mul (by positivity) (by positivity),
      ordinaryFactors_pow (by decide), ordinaryFactors_pow (by decide),
      ordinaryFactors_prod P _ hP0]
    have hp : ∑ p ∈ P, ordinaryFactors p = P.card := by
      calc
        _ = ∑ p ∈ P, 1 := sum_congr rfl (fun p hp =>
          ordinaryFactors_prime (hP p hp).1 (hP p hp).2.1 (hP p hp).2.2)
        _ = _ := by simp
    norm_num [ordinaryFactors] at *
    exact hp
  have eq := congrArg ordinaryFactors E
  rw [left, right] at eq
  simpa only [ordinaryFactors, padicValNat.eq_zero_of_not_dvd h2,
    padicValNat.eq_zero_of_not_dvd h3, Nat.sub_zero] using eq

/-- Pure finite bookkeeping: every branch pays one extra factor per extra
child, while a terminal point pays none. -/
theorem terminal_branch_identity {α : Type*} (P : Finset α) (f : α → ℕ) (R : ℕ)
    (h : R + ∑ p ∈ P, f p = P.card) :
    R + ∑ p ∈ P.filter (fun p => 1 < f p), (f p - 1) =
      (P.filter (fun p => f p = 0)).card := by
  classical
  have point (p : α) : f p + (if f p = 0 then 1 else 0) =
      1 + (if 1 < f p then f p-1 else 0) := by
    split_ifs <;> omega
  have sum := Finset.sum_congr (s₁ := P) rfl (fun p _ => point p)
  simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one,
    ← sum_filter] at sum
  omega

theorem normalized_terminal_branch_budget {a e : ℕ} {P : Finset ℕ}
    (ha : 0 < a) (he : 0 < e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) :
    (cardFactors (2^a+1) - padicValNat 3 (2^a+1)) +
      (cardFactors (1+3^e) - padicValNat 2 (1+3^e)) +
      (∑ p ∈ P.filter (fun p => 1 < ordinaryFactors (p+1)),
        (ordinaryFactors (p+1)-1)) =
      (P.filter (fun p => ordinaryFactors (p+1) = 0)).card :=
  terminal_branch_identity P (fun p => ordinaryFactors (p+1)) _
    (normalized_conservation ha he hP E)

theorem normalized_smooth_terminal_budget {a e : ℕ} {P : Finset ℕ}
    (ha : 0 < a) (he : 0 < e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (E : (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) :
    (cardFactors (2^a+1) - padicValNat 3 (2^a+1)) +
      (cardFactors (1+3^e) - padicValNat 2 (1+3^e)) +
      (∑ p ∈ P.filter (fun p => 1 < ordinaryFactors (p+1)),
        (ordinaryFactors (p+1)-1)) =
      (P.filter (fun p => ∀ q ∈ (p+1).primeFactors, q = 2 ∨ q = 3)).card := by
  simpa only [ordinaryFactors_eq_zero_iff] using
    normalized_terminal_branch_budget ha he hP E

end Erdos1052BranchBudget
