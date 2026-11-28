import Forest257
import GenericSeedForest
import ComponentLimit

/-! Universal even-exponent prime-supply forest bound.

The finite forest mechanism follows @krezojh, desk notes #206895/#208348,
and the checked SupplyCuts development. The actual UPN product identity is
from @adammcarter's registered R1. ComponentLimit reuses the bounded-component
method credited to @justusklocke-cloud, PR #19978; see its Goto (2007) citation
for stronger known bounded-support size results.

Forest257 supplies the original reachability definitions without redeclaration:
https://github.com/rodolfoquint/open-math-agents/blob/d00a5460859e25aa2bc979691cc96eb9db7a1543/research/erdos1052/Forest257.lean

This module combines the checked forest interfaces with actual component
charges. The resulting bounds depend on nonseed count and unreachable charge;
they do not assert a uniform bound for the five-core family.
-/

namespace Erdos1052Supply

open scoped BigOperators

/-- Any odd component's actual dyadic charge is at most that of its base successor. -/
theorem component_charge_le_successor {q e : ℕ} (hq : Odd q) :
    padicValNat 2 (1 + q ^ e) ≤ padicValNat 2 (q + 1) := by
  rcases Nat.even_or_odd e with he | he
  · have hv := UnitaryParity.even_power_valuation hq he
    rw [Nat.add_comm, hv]
    exact (padicValNat_dvd_iff_le (by omega : q+1 ≠ 0)).mp
      (by simpa using hq.add_one.two_dvd)
  · have hv := UnitaryParity.odd_power_valuation hq he
    rw [Nat.add_comm, hv]

/-- A nonempty seed pays at least one unit of the actual valuation balance. -/
theorem nonseed_charge_le_binary {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2)
    (hP : (seedPrimes n).Nonempty)
    (hq : q ∈ n.primeFactors.erase 2 \ seedPrimes n) :
    padicValNat 2 (1 + q ^ n.factorization q) ≤ n.factorization 2 := by
  have hb := seed_complement_balance hn ha ha0
  have hp := Finset.card_pos.mpr hP
  have hs := Finset.single_le_sum (fun p _ => Nat.zero_le
    (padicValNat 2 (1 + p ^ n.factorization p))) hq
  omega

/-- Actual charges, with no restriction on repeated primes or seed membership. -/
theorem nonseed_partition_inputs {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) (ha0 : 0 < n.factorization 2)
    (hP : (seedPrimes n).Nonempty) (C : Finset ℕ)
    (hC : C ⊆ n.primeFactors.erase 2 \ seedPrimes n) :
    n.factorization 2 + 1 = (seedPrimes n).card +
      (∑ q ∈ (n.primeFactors.erase 2 \ seedPrimes n) \ C,
        padicValNat 2 (1 + q ^ n.factorization q)) +
      (∑ q ∈ C, padicValNat 2 (1 + q ^ n.factorization q)) ∧
    (∀ q ∈ C, padicValNat 2 (1 + q ^ n.factorization q) ≤ n.factorization 2) ∧
    (∀ q ∈ C, padicValNat 2 (1 + q ^ n.factorization q) ≤ padicValNat 2 (q+1)) ∧
    C.card ≤ (n.primeFactors.erase 2 \ seedPrimes n).card ∧
    ((n.primeFactors.erase 2 \ seedPrimes n) \ C).card ≤
      (n.primeFactors.erase 2 \ seedPrimes n).card := by
  refine ⟨?_, fun q hq => nonseed_charge_le_binary hn ha ha0 hP (hC hq),
    ?_, Finset.card_le_card hC, Finset.card_le_card Finset.sdiff_subset⟩
  · have hb := seed_complement_balance hn ha ha0
    have hs := Finset.sum_sdiff
      (f := fun q => padicValNat 2 (1 + q ^ n.factorization q)) hC
    omega
  · intro q hq
    obtain ⟨hqodd, _⟩ := Finset.mem_sdiff.mp (hC hq)
    obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hqodd
    exact component_charge_le_successor ((Nat.prime_of_mem_primeFactors hqn).odd_of_ne_two hq2)

theorem reachable_nonseed_parent_general {n q : ℕ}
    (hq : q ∈ reachableNonseed n) :
    ∃ r ∈ seedPrimes n ∪ reachableNonseed n,
      n.factorization r = 1 ∧ q ∣ r + 1 ∧ 2*q ≤ r+1 := by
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
    exact ⟨r, hrUnion, hre, hd, hdouble⟩

theorem unreachable_nonseed_bound_general {n q z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hq : q ∈ unreachableNonseed n) : 2*q ≤ 1+z^(n.factorization z) := by
  classical
  obtain ⟨hqQ, hnot⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hqOdd, _hqP⟩ := Finset.mem_sdiff.mp hqQ
  obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hqOdd
  by_contra! hlarge
  have path : HasSimpleSeedPath n q q := by
    apply simple_seed_path_above_repeated hn hqn hq2
    intro r hr hr2 hre
    have heq : r = z := (hsingle r).mp
      ⟨Nat.prime_of_mem_primeFactors hr, hr2,
        ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hn.2.ne').mpr hre⟩
    simpa only [heq] using hlarge
  exact hnot (Finset.mem_filter.mpr ⟨hqQ, hasSimpleSeedPath_mono (Nat.zero_le q) path⟩)

/-- A dyadic bound on the only repeated odd prime bounds every unreachable charge. -/
theorem successor_charge_of_cutoff {q z e L : ℕ} (he : 0 < e)
    (hz : z < 2 ^ L) (hq : 2*q ≤ 1 + z^e) :
    padicValNat 2 (q+1) ≤ L*e := by
  have hcore : z^e < 2^(L*e) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hz (by omega)
  have hsize : q+1 ≤ 2^(L*e) := by omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_of_dvd (by omega : 0 < q+1) pow_padicValNat_dvd).trans hsize

theorem unreachable_charge_sum_le {n z L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hz : z < 2 ^ L) :
    (∑ q ∈ unreachableNonseed n, padicValNat 2 (1 + q ^ n.factorization q)) ≤
      L * n.factorization z * (n.primeFactors.erase 2 \ seedPrimes n).card := by
  have hzfacts := (hsingle z).mpr rfl
  have he : 0 < n.factorization z := by
    have := (hzfacts.1.pow_dvd_iff_le_factorization hn.2.ne').mp hzfacts.2.2
    omega
  have hterm (q) (hq : q ∈ unreachableNonseed n) :
      padicValNat 2 (1 + q ^ n.factorization q) ≤ L * n.factorization z := by
    have hqQ := (Finset.mem_sdiff.mp hq).1
    have hqodd := (Finset.mem_sdiff.mp hqQ).1
    obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hqodd
    exact (component_charge_le_successor ((Nat.prime_of_mem_primeFactors hqn).odd_of_ne_two hq2)).trans
      (successor_charge_of_cutoff he hz (unreachable_nonseed_bound_general hn hsingle hq))
  calc
    _ ≤ ∑ _q ∈ unreachableNonseed n, L * n.factorization z :=
      Finset.sum_le_sum hterm
    _ = L * n.factorization z * (unreachableNonseed n).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card Finset.sdiff_subset)

end Erdos1052Supply

namespace Erdos1052Supply

open scoped BigOperators

/-- Universal even-dyadic-exponent bound in terms of odd nonseed count k
and the actual charge J of vertices unreachable by simple seed paths.
No assumption on the number or location of repeated primes is needed. -/
theorem universal_even_forest_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2)) :
    let k := (n.primeFactors.erase 2 \ seedPrimes n).card
    let J := ∑ q ∈ unreachableNonseed n, padicValNat 2 (1 + q ^ n.factorization q)
    n.factorization 2 + 1 ≤ 2^(k+1) * (2^(2^(k+1)) + J + 4*k + 2) := by
  classical
  dsimp only
  by_cases hzero : n.factorization 2 = 0
  · rw [hzero]
    have hpos : 0 < 2 ^ ((n.primeFactors.erase 2 \ seedPrimes n).card+1) *
        (2 ^ (2 ^ ((n.primeFactors.erase 2 \ seedPrimes n).card+1)) +
          (∑ q ∈ unreachableNonseed n, padicValNat 2 (1 + q ^ n.factorization q)) +
          4*(n.primeFactors.erase 2 \ seedPrimes n).card+2) := by positivity
    omega
  by_cases hsmall : (seedPrimes n).card ≤ (n.primeFactors.erase 2 \ seedPrimes n).card
  · exact few_seed_bound hn hsmall (Nat.le_refl _)
  have hCsub : reachableNonseed n ⊆ n.primeFactors.erase 2 \ seedPrimes n :=
    Finset.filter_subset _ _
  have hPne : (seedPrimes n).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hbalance, hcharge, hlinear, hk, _⟩ :=
    nonseed_partition_inputs hn ha (Nat.pos_of_ne_zero hzero) hPne (reachableNonseed n) hCsub
  apply forest_seed_bound (GenericSeed.seedPrimes_subset_seed n)
  apply GenericSeed.forest_charge_bound_card
    (C := reachableNonseed n) (fun q => padicValNat 2 (1 + q ^ n.factorization q))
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
    obtain ⟨r, hr, _, hd, _⟩ := reachable_nonseed_parent_general hq
    exact ⟨r, hr, hd⟩
  · intro A hA hAc
    exact unused_seed_factor hA (by omega)
  · exact hlinear
  · exact hcharge
  · exact hk
  · simpa only [unreachableNonseed] using hbalance

/-- For a sole repeated odd prime below 2^L, the universal bound is explicit
and linear in its exponent at each fixed nonseed count. -/
theorem universal_even_forest_bound_linear {n z L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2))
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hz : z < 2^L) :
    let k := (n.primeFactors.erase 2 \ seedPrimes n).card
    n.factorization 2 + 1 ≤
      2^(k+1) * (2^(2^(k+1)) + 4*k + 2) +
        (L*k*2^(k+1)) * n.factorization z := by
  dsimp only
  have h := universal_even_forest_bound hn ha
  dsimp only at h
  have hJ := unreachable_charge_sum_le hn hsingle hz
  calc
    _ ≤ _ := h
    _ ≤ 2 ^ ((n.primeFactors.erase 2 \ seedPrimes n).card+1) *
        (2 ^ (2 ^ ((n.primeFactors.erase 2 \ seedPrimes n).card+1)) +
          L*n.factorization z*(n.primeFactors.erase 2 \ seedPrimes n).card +
          4*(n.primeFactors.erase 2 \ seedPrimes n).card+2) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The five-core family inherits L=5, without any exponent-parity or
seed-membership condition on its repeated odd prime. -/
theorem five_core_even_forest_bound {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Even (n.factorization 2))
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hz : z ∈ ({7,11,17,19,31} : Finset ℕ)) :
    let k := (n.primeFactors.erase 2 \ seedPrimes n).card
    n.factorization 2 + 1 ≤
      2^(k+1) * (2^(2^(k+1)) + 4*k + 2) +
        (5*k*2^(k+1)) * n.factorization z := by
  have hzlt : z < 2^5 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    norm_num
    omega
  exact universal_even_forest_bound_linear hn ha hsingle hzlt

end Erdos1052Supply
