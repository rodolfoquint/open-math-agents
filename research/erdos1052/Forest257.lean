import SupplyCuts
import PrimeSupply257
import ForestArithmetic

/-!
# An explicit exponent bound in the sole-repeated-257 case

Let n be unitary perfect with 257 its only repeated odd prime. Suppose
the exponent a of two is 8 modulo 16. Write e for the exponent of 257,
let Q consist of the odd prime divisors of n outside the seed 2^a+1,
and put k=|Q|. Let D consist of the primes in Q which have no path from
a seed prime using only simple suppliers, and set J to the sum of the
valuations of q+1 at two over q in D. With s=2^(k+1), we prove

  a+1 ≤ s*(2^s + J + 4*k + 2)
  a+1 ≤ s*(2^s + 4*k + 2) + 9*k*s*e.

The first inequality does not involve e. Both apply whether e is odd or
even. Obtaining a uniform bound on a for the registered problem still
requires control of parameters on the right.

The forest argument originates in @krezojh's desk note #206895 in the
related repeated-five case. The simple paths follow the reachability
observation in #208348 and its proof in SupplyCuts. The registered
product identity is due to @adammcarter. Prior PR #23976 by @ubuwaits
establishes qualitative finiteness with bounded nonseed count for a
fixed odd repeated core.

To check in the project's pinned Lean environment, build the sibling
modules SupplyCuts, TwoNonseedPrimes, PrimeSupply257, and ForestArithmetic
in that order, then check Forest257 with their directory on LEAN_PATH.
-/

namespace Erdos1052Supply

open scoped BigOperators

/-- The nonseed primes admitting a path whose suppliers are all simple. -/
noncomputable def reachableNonseed (n : ℕ) : Finset ℕ := by
  classical
  exact (n.primeFactors.erase 2 \ seedPrimes n).filter (HasSimpleSeedPath n 0)

/-- The remaining odd nonseed primes. -/
noncomputable def unreachableNonseed (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2 \ seedPrimes n) \ reachableNonseed n

theorem hasSimpleSeedPath_mono {n p B A : ℕ} (hBA : B ≤ A)
    (h : HasSimpleSeedPath n A p) : HasSimpleSeedPath n B p := by
  obtain ⟨s, hs, hs2, hsA, hseed, path⟩ := h
  refine ⟨s, hs, hs2, hBA.trans hsA, hseed, ?_⟩
  refine Relation.ReflTransGen.mono ?_ s p path
  intro r q hrq
  obtain ⟨hr, hr2, hre, hAr, hq, hq2, hAq, hd, hdouble⟩ := hrq
  exact ⟨hr, hr2, hre, hBA.trans hAr, hq, hq2, hBA.trans hAq, hd, hdouble⟩

/-- Every reachable nonseed vertex has a last edge from the seed or the
reachable nonseed set. Its parent is simple, so cannot be repeated 257. -/
theorem reachable_nonseed_parent {n q : ℕ} (h257 : 2 ≤ n.factorization 257)
    (hq : q ∈ reachableNonseed n) :
    ∃ r ∈ seedPrimes n ∪ reachableNonseed n,
      r ≠ 257 ∧ n.factorization r = 1 ∧ q ∣ r + 1 ∧ 2*q ≤ r+1 := by
  classical
  obtain ⟨hqQ, hpath⟩ := Finset.mem_filter.mp hq
  obtain ⟨s, hs, hs2, hs0, hseed, path⟩ := hpath
  rcases path.cases_tail with he | ⟨r, before, step⟩
  · have hqP : q ∈ seedPrimes n := by
      rw [he]
      exact Finset.mem_filter.mpr ⟨hs, hs2, hseed⟩
    exact ((Finset.mem_sdiff.mp hqQ).2 hqP).elim
  · obtain ⟨hr, hr2, hre, _, _, _, _, hd, hdouble⟩ := step
    have hrpath : HasSimpleSeedPath n 0 r := ⟨s, hs, hs2, hs0, hseed, before⟩
    have hrUnion : r ∈ seedPrimes n ∪ reachableNonseed n := by
      by_cases hp : r ∈ seedPrimes n
      · exact Finset.mem_union_left _ hp
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hr2, hr⟩, hp⟩, hrpath⟩
    exact ⟨r, hrUnion, by rintro rfl; omega, hre, hd, hdouble⟩

/-- The sole repeated odd component bounds every nonseed vertex not
reachable by simple suppliers. The cutoff in SupplyCuts is weakened to zero. -/
theorem unreachable_nonseed_bound {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (hq : q ∈ unreachableNonseed n) : 2*q ≤ 1+257^(n.factorization 257) := by
  classical
  obtain ⟨hqQ, hnot⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hqOdd, _hqP⟩ := Finset.mem_sdiff.mp hqQ
  obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hqOdd
  by_contra! hlarge
  have path : HasSimpleSeedPath n q q := by
    apply simple_seed_path_above_repeated hn hqn hq2
    intro r hr hr2 hre
    have heq : r = 257 := (hsingle r).mp
      ⟨Nat.prime_of_mem_primeFactors hr, hr2,
        ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hn.2.ne').mpr hre⟩
    simpa only [heq] using hlarge
  exact hnot (Finset.mem_filter.mpr ⟨hqQ, hasSimpleSeedPath_mono (Nat.zero_le q) path⟩)

/-- Removing distinct seed roots other than 257 leaves a factor of 257 in
the actual natural-number quotient. No squarefreeness of the seed is assumed. -/
theorem seed257_dvd_root_quotient {n : ℕ} (h257 : 257 ∈ seedPrimes n)
    (A : Finset ℕ) (hA : A ⊆ (seedPrimes n).erase 257) :
    257 ∣ (2^(n.factorization 2)+1) / ∏ p ∈ A, p := by
  have hprime (p) (hp : p ∈ seedPrimes n) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hdiv (p) (hp : p ∈ seedPrimes n) : p ∣ 2^(n.factorization 2)+1 :=
    (Finset.mem_filter.mp hp).2.2
  have hsub : A ⊆ seedPrimes n := fun p hp => (Finset.mem_erase.mp (hA hp)).2
  have hAd : (∏ p ∈ A, p) ∣ 2^(n.factorization 2)+1 := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact (hprime p (hsub hp)).prime
    · exact fun p hp => hdiv p (hsub hp)
  have hins : (∏ p ∈ insert 257 A, p) ∣ 2^(n.factorization 2)+1 := by
    apply Finset.prod_primes_dvd
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact (hprime 257 h257).prime
      · exact (hprime p (hsub hp)).prime
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact hdiv 257 h257
      · exact hdiv p (hsub hp)
  have hnot : 257 ∉ A := fun h => (Finset.mem_erase.mp (hA h)).1 rfl
  rw [Finset.prod_insert hnot] at hins
  exact (Nat.dvd_div_iff_mul_dvd hAd).mpr (by simpa only [Nat.mul_comm] using hins)

end Erdos1052Supply

namespace Erdos1052Supply

open scoped BigOperators

theorem seedPrimes_subset_seed (n : ℕ) :
    seedPrimes n ⊆ (2 ^ n.factorization 2 + 1).primeFactors := by
  intro p hp
  obtain ⟨hpn, _, hd⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpn, hd, by positivity⟩

theorem seed257_mem {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : n.factorization 2 % 16 = 8) : 257 ∈ seedPrimes n := by
  have h257 := (hsingle 257).mpr rfl
  have hmem : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h257.1, (dvd_pow_self 257 (by decide : 2 ≠ 0)).trans h257.2.2, hn.2.ne'⟩
  refine Finset.mem_filter.mpr ⟨hmem, by decide, ?_⟩
  have heq : n.factorization 2 = 8 * (2 * (n.factorization 2 / 16) + 1) := by omega
  have hodd : Odd (2 * (n.factorization 2 / 16) + 1) :=
    ⟨n.factorization 2 / 16, by omega⟩
  have hd := hodd.nat_add_dvd_pow_add_pow (2 ^ 8) 1
  simpa only [one_pow, ← pow_mul, ← heq, show (2 : ℕ) ^ 8 + 1 = 257 by norm_num] using hd

theorem nonseed257_simple {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : n.factorization 2 % 16 = 8)
    (hq : q ∈ n.primeFactors.erase 2 \ seedPrimes n) :
    n.factorization q = 1 := by
  obtain ⟨hqodd, hqseed⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hqodd
  have hqp := Nat.prime_of_mem_primeFactors hqn
  have hpos := hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqn)
  have hlt : n.factorization q < 2 := by
    by_contra! h
    have heq := (hsingle q).mp ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩
    exact hqseed (heq ▸ seed257_mem hn hsingle ha)
  omega

theorem nonseed257_charge_le {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : n.factorization 2 % 16 = 8)
    (hq : q ∈ n.primeFactors.erase 2 \ seedPrimes n) :
    padicValNat 2 (q + 1) ≤ n.factorization 2 := by
  have hqfacts := Finset.mem_sdiff.mp hq
  have hqn := (Finset.mem_erase.mp hqfacts.1).2
  have h257 := seed257_mem hn hsingle ha
  apply simple_charge_le_binary hn hqn (nonseed257_simple hn hsingle ha hq)
    (Finset.mem_filter.mp h257).1 (by decide : Odd 257)
  rintro rfl
  exact hqfacts.2 h257

/-- Arbitrary partition of the nonseed support; no reachability definition
is built into the balance. In the sole-257 branch every nonseed is simple. -/
theorem nonseed257_partition_inputs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : n.factorization 2 % 16 = 8) (C : Finset ℕ)
    (hC : C ⊆ n.primeFactors.erase 2 \ seedPrimes n) :
    seedPrimes n ⊆ (2 ^ n.factorization 2 + 1).primeFactors ∧
    n.factorization 2 + 1 = (seedPrimes n).card +
      (∑ q ∈ (n.primeFactors.erase 2 \ seedPrimes n) \ C, padicValNat 2 (q + 1)) +
      (∑ q ∈ C, padicValNat 2 (q + 1)) ∧
    (∀ q ∈ C, padicValNat 2 (q + 1) ≤ n.factorization 2) ∧
    C.card ≤ (n.primeFactors.erase 2 \ seedPrimes n).card ∧
    ((n.primeFactors.erase 2 \ seedPrimes n) \ C).card ≤
      (n.primeFactors.erase 2 \ seedPrimes n).card := by
  refine ⟨seedPrimes_subset_seed n, ?_,
    fun q hq => nonseed257_charge_le hn hsingle ha (hC hq),
    Finset.card_le_card hC, Finset.card_le_card Finset.sdiff_subset⟩
  have heven : Even (n.factorization 2) := ⟨n.factorization 2 / 2, by omega⟩
  have hpos : 0 < n.factorization 2 := by omega
  have hb := seed_complement_balance hn heven hpos
  have hsum : (∑ q ∈ n.primeFactors.erase 2 \ seedPrimes n,
      padicValNat 2 (1 + q ^ n.factorization q)) =
      ∑ q ∈ n.primeFactors.erase 2 \ seedPrimes n, padicValNat 2 (q + 1) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [nonseed257_simple hn hsingle ha hq, pow_one, Nat.add_comm]
  rw [hsum] at hb
  have hsplit := Finset.sum_sdiff (f := fun q => padicValNat 2 (q + 1)) hC
  omega

end Erdos1052Supply

namespace Erdos1052Supply

open scoped BigOperators

/-- The root quotient is a positive multiple of 257, since no root is 257. -/
theorem physical_seed_root_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (ha : n.factorization 2 % 16 = 8)
    (A : Finset ℕ) (hA : A ⊆ (seedPrimes n).erase 257) :
    ∃ t > 1, t * (∏ v ∈ A, v) = 2^(n.factorization 2)+1 := by
  have hsub : A ⊆ (2^(n.factorization 2)+1).primeFactors :=
    (hA.trans (Finset.erase_subset _ _)).trans (seedPrimes_subset_seed n)
  have hAd : (∏ v ∈ A, v) ∣ 2^(n.factorization 2)+1 :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  let t := (2^(n.factorization 2)+1) / ∏ v ∈ A, v
  have ht : t * (∏ v ∈ A, v) = 2^(n.factorization 2)+1 := Nat.div_mul_cancel hAd
  have htpos : 0 < t := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, zero_mul] at ht
    exact Nat.succ_ne_zero _ ht.symm)
  have hd : 257 ∣ t := seed257_dvd_root_quotient (seed257_mem hn hsingle ha) A hA
  have hlarge := Nat.le_of_dvd htpos hd
  exact ⟨t, by omega, ht⟩

/-- Actual prime-supply forest bound. Here k is the total odd nonseed count
and J is the dyadic charge of primes not reachable by simple suppliers. -/
theorem physical_forest_charge_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (ha : n.factorization 2 % 16 = 8) :
    let k := (n.primeFactors.erase 2 \ seedPrimes n).card
    let J := ∑ q ∈ unreachableNonseed n, padicValNat 2 (q+1)
    n.factorization 2 + 1 ≤ 2^k * ((seedPrimes n).card + J + 4*k + 1) := by
  classical
  dsimp only
  have hCsub : reachableNonseed n ⊆ n.primeFactors.erase 2 \ seedPrimes n :=
    Finset.filter_subset _ _
  obtain ⟨_, hbalance, hcharge, hk, _⟩ :=
    nonseed257_partition_inputs hn hsingle ha (reachableNonseed n) hCsub
  have h257 := (hsingle 257).mpr rfl
  have he257 : 2 ≤ n.factorization 257 :=
    (h257.1.pow_dvd_iff_le_factorization hn.2.ne').mp h257.2.2
  apply forest_charge_bound (C := reachableNonseed n)
  · intro p hp
    obtain ⟨hpn, hp2, _⟩ := Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hpn, hp2⟩
  · intro q hq
    have hqodd := (Finset.mem_sdiff.mp (hCsub hq)).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hqodd).2,
      (Finset.mem_erase.mp hqodd).1⟩
  · apply Finset.disjoint_left.mpr
    intro q hqP hqC
    exact (Finset.mem_sdiff.mp (hCsub hqC)).2 hqP
  · intro q hq
    obtain ⟨r, hr, hr257, _, hd, _⟩ := reachable_nonseed_parent he257 hq
    exact ⟨r, hr, hr257, hd⟩
  · exact physical_seed_root_factor hn hsingle ha
  · exact hcharge
  · exact hk
  · simpa only [unreachableNonseed] using hbalance

/-- Eliminate seed cardinality, leaving only k and the unreachable charge J. -/
theorem physical_forest_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (ha : n.factorization 2 % 16 = 8) :
    let k := (n.primeFactors.erase 2 \ seedPrimes n).card
    let J := ∑ q ∈ unreachableNonseed n, padicValNat 2 (q+1)
    n.factorization 2 + 1 ≤ 2^(k+1) * (2^(2^(k+1)) + J + 4*k + 2) := by
  exact forest_seed_bound (seedPrimes_subset_seed n)
    (physical_forest_charge_bound hn hsingle ha)

/-- At fixed nonseed count the bound is explicit and linear in the exponent
of 257. Evenness of that exponent is not an assumption. -/
theorem physical_forest_bound_linear {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (ha : n.factorization 2 % 16 = 8) :
    let k := (n.primeFactors.erase 2 \ seedPrimes n).card
    n.factorization 2 + 1 ≤
      2^(k+1) * (2^(2^(k+1)) + 4*k + 2) +
      (9*k*2^(k+1)) * n.factorization 257 := by
  dsimp only
  have h257 := (hsingle 257).mpr rfl
  have he : 1 ≤ n.factorization 257 := by
    have h := (h257.1.pow_dvd_iff_le_factorization hn.2.ne').mp h257.2.2
    omega
  have hDcard : (unreachableNonseed n).card ≤
      (n.primeFactors.erase 2 \ seedPrimes n).card :=
    Finset.card_le_card Finset.sdiff_subset
  have hJ := padic_charge257_sum_le he
    (fun q hq => unreachable_nonseed_bound hn hsingle hq) hDcard
  exact forest_seed_bound_linear (seedPrimes_subset_seed n) hJ
    (physical_forest_charge_bound hn hsingle ha)

end Erdos1052Supply
