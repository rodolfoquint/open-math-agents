import SupplyCuts
import TwoNonseedPrimes
import ForestArithmetic

/-!
# Explicit dyadic exponent bound for a sole repeated seed prime

This generalizes the distinguished prime in Forest257. The finite-forest
argument is due to @krezojh (desk note #206895), the simple-supply reachability
observation to #208348 and its checked SupplyCuts development, and the
registered unitary-product identity to @adammcarter. The underlying marked
forest, finite budget and seed-count lemmas are reused unchanged.

Assume a unitary perfect number has a sole repeated odd prime z, that z divides
its dyadic seed, and its dyadic exponent a is even and positive. For k odd
nonseed primes and z < 2^L, putting s=2^(k+1) yields
  a+1 ≤ s*(2^s+4*k+2) + L*k*s*e,
where e is the exponent of z. No parity assumption on e is made.
This is an explicit conditional bound, not a uniform classification.
-/

open scoped BigOperators

namespace Erdos1052Forest

/-- Choose one linear supplier for every nonseed vertex. The numerical
construction only needs odd primes and the displayed divisibilities;
actual support and simplicity can be supplied by its application. -/
theorem exists_linear_forest_excluding (z : ℕ) (P C : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hC : ∀ q ∈ C, q.Prime ∧ q ≠ 2)
    (hdis : Disjoint P C)
    (hsupply : ∀ q ∈ C, ∃ r ∈ P ∪ C, r ≠ z ∧ q ∣ r + 1) :
    ∃ F : Forest, F.A ⊆ P.erase z ∧ F.V = F.A ∪ C ∧
      F.V.card ≤ 2 * C.card ∧ F.V ⊆ P ∪ C ∧
      (∀ v ∈ F.V, v.Prime ∧ v ≠ 2) ∧
      (∀ v ∈ F.V, 2 ^ padicValNat 2 (v + 1) ∣ F.d v) ∧ F.A.card ≤ C.card := by
  classical
  let parent (q : ℕ) := if h : q ∈ C then Classical.choose (hsupply q h) else 0
  have parent_spec (q : ℕ) (hq : q ∈ C) :
      parent q ∈ P ∪ C ∧ parent q ≠ z ∧ q ∣ parent q + 1 := by
    simpa only [parent, dif_pos hq] using Classical.choose_spec (hsupply q hq)
  let A := C.image parent \ C
  let V := A ∪ C
  let child (v : ℕ) := C.filter (fun w => parent w = v)
  let d (v : ℕ) := (v + 1) / ∏ w ∈ child v, w
  have hA : A ⊆ P.erase z := by
    intro v hv
    obtain ⟨hvi, hvC⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hvi
    have hs := parent_spec w hw
    exact Finset.mem_erase.mpr ⟨hs.2.1, (Finset.mem_union.mp hs.1).resolve_right hvC⟩
  have hV : V ⊆ P ∪ C := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_union_left _ (Finset.mem_erase.mp (hA hv)).2
    · exact Finset.mem_union_right _ hv
  have hprime (v : ℕ) (hv : v ∈ V) : v.Prime ∧ v ≠ 2 := by
    rcases Finset.mem_union.mp (hV hv) with hp | hc
    · exact hP v hp
    · exact hC v hc
  have hparent (w : ℕ) (hw : w ∈ C) : parent w ∈ V := by
    by_cases hpc : parent w ∈ C
    · exact Finset.mem_union_right _ hpc
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, hpc⟩)
  have hVA : V \ A = C := by
    ext v
    simp only [V, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hva | hvc, hvA⟩
      · exact (hvA hva).elim
      · exact hvc
    · intro hvC
      exact ⟨Or.inr hvC, fun hvA => Finset.disjoint_left.mp hdis
        (Finset.mem_erase.mp (hA hvA)).2 hvC⟩
  have hcard : V.card ≤ 2 * C.card := by
    calc
      V.card ≤ A.card + C.card := Finset.card_union_le _ _
      _ ≤ (C.image parent).card + C.card :=
        Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _
      _ ≤ C.card + C.card := Nat.add_le_add_right (Finset.card_image_le) _
      _ = _ := by omega
  have hchild (v w : ℕ) (hw : w ∈ child v) : w ∈ C ∧ parent w = v :=
    Finset.mem_filter.mp hw
  have hdiv (v : ℕ) : (∏ w ∈ child v, w) ∣ v + 1 := by
    apply Finset.prod_primes_dvd
    · intro w hw
      exact (hC w (hchild v w hw).1).1.prime
    · intro w hw
      obtain ⟨hwC, heq⟩ := hchild v w hw
      simpa only [heq] using (parent_spec w hwC).2.2
  have hstep (v : ℕ) : v + 1 = d v * ∏ w ∈ child v, w := by
    exact (Nat.div_mul_cancel (hdiv v)).symm
  have hcoprime (v : ℕ) : (∏ w ∈ child v, w).Coprime 2 := by
    apply Nat.Coprime.prod_left
    intro w hw
    obtain ⟨hp, hp2⟩ := hC w (hchild v w hw).1
    exact (hp.odd_of_ne_two hp2).coprime_two_right
  have hdown (v w : ℕ) (hw : w ∈ child v) : w < v := by
    obtain ⟨hwC, heq⟩ := hchild v w hw
    have hs := parent_spec w hwC
    have hvodd : Odd v := (hprime v (heq ▸ hparent w hwC)).1.odd_of_ne_two
      (hprime v (heq ▸ hparent w hwC)).2
    have hwodd := (hC w hwC).1.odd_of_ne_two (hC w hwC).2
    have hd : w ∣ v + 1 := by simpa only [heq] using hs.2.2
    have hd2 : 2 * w ∣ v + 1 :=
      hwodd.coprime_two_left.mul_dvd_of_dvd_of_dvd hvodd.add_one.two_dvd hd
    have hle := Nat.le_of_dvd (by omega : 0 < v + 1) hd2
    have hpos := (hC w hwC).1.two_le
    omega
  let F : Forest := {
    V := V
    A := A
    child := child
    d := d
    roots := Finset.subset_union_left
    contained := fun v _ w hw => Finset.mem_union_right _ (hchild v w hw).1
    down := hdown
    partition := fun f => by
      rw [hVA]
      exact Finset.prod_fiberwise_of_maps_to hparent f
    positive := fun v hv => (hprime v hv).1.pos
    step := fun v _ => hstep v }
  have hAcard : A.card ≤ C.card :=
    (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_image_le
  refine ⟨F, hA, rfl, hcard, hV, hprime, ?_, hAcard⟩
  intro v _hv
  have hc := ((hcoprime v).pow_right (padicValNat 2 (v + 1))).symm
  apply hc.dvd_of_dvd_mul_right
  rw [← hstep v]
  exact pow_padicValNat_dvd

end Erdos1052Forest

namespace Erdos1052Supply.GenericSeed

/-- The forest construction and its dyadic bound, before substituting
unitary-perfect support and the particular repeated prime. -/
theorem forest_charge_bound_excluding {z : ℕ} {P C : Finset ℕ} {a J k : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hC : ∀ q ∈ C, q.Prime ∧ q ≠ 2)
    (hdis : Disjoint P C)
    (hsupply : ∀ q ∈ C, ∃ r ∈ P ∪ C, r ≠ z ∧ q ∣ r + 1)
    (hroot : ∀ A ⊆ P.erase z, ∃ t > 1, t * (∏ v ∈ A, v) = 2^a+1)
    (hcharge : ∀ v ∈ C, padicValNat 2 (v+1) ≤ a) (hk : C.card ≤ k)
    (hbalance : a+1 = P.card + J + ∑ v ∈ C, padicValNat 2 (v+1)) :
    a+1 ≤ 2^k*(P.card+J+4*k+1) := by
  obtain ⟨F, hA, hV, hsize, _, _, hd, _⟩ :=
    Erdos1052Forest.exists_linear_forest_excluding z P C hP hC hdis hsupply
  obtain ⟨t, ht1, ht⟩ := hroot F.A hA
  have hCV : C ⊆ F.V := by rw [hV]; exact Finset.subset_union_right
  apply forest_budget_bound C (fun v => padicValNat 2 (v+1)) hk hbalance
  intro H hH hne
  have h := F.marked_subset_cost C hCV _ ht1 ht hcharge (fun v hv => hd v (hCV hv)) H hH hne
  omega

end Erdos1052Supply.GenericSeed

namespace Erdos1052Supply.GenericSeed

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- A simple odd component has charge at most `a` when another odd prime is
supported. This is a direct consequence of the actual UPN product identity. -/
theorem simple_charge_le_binary {n q r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hqe : n.factorization q = 1)
    (hr : r ∈ n.primeFactors) (hrOdd : Odd r) (hqr : q ≠ r) :
    padicValNat 2 (q + 1) ≤ n.factorization 2 := by
  have hb := congrArg (fun m : ℕ => m.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply] at hb
  have hlo : 1 ≤ (1 + r ^ n.factorization r).factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    exact (padicValNat_dvd_iff_le (by omega)).mp
      (by simpa [Nat.add_comm] using (show Odd (r ^ n.factorization r) from hrOdd.pow).add_one.two_dvd)
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => Nat.zero_le ((1 + p ^ n.factorization p).factorization 2))
  rw [Finset.sum_pair hqr, hqe, pow_one,
    Nat.factorization_def (1 + q) Nat.prime_two] at hs
  have htwo : Nat.factorization 2 2 = 1 := by norm_num [Nat.factorization_def _ Nat.prime_two]
  rw [htwo] at hb
  rw [Nat.add_comm 1 q] at hs
  omega

end Erdos1052Supply.GenericSeed


namespace Erdos1052Supply.GenericSeed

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
reachable nonseed set. Its parent is simple, so cannot be repeated z. -/
theorem reachable_nonseed_parent_excluding {n q z : ℕ} (hz : 2 ≤ n.factorization z)
    (hq : q ∈ reachableNonseed n) :
    ∃ r ∈ seedPrimes n ∪ reachableNonseed n,
      r ≠ z ∧ n.factorization r = 1 ∧ q ∣ r + 1 ∧ 2*q ≤ r+1 := by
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
theorem sole_seed_unreachable_bound {n q z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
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

/-- Removing distinct seed roots other than z leaves a factor of z in
the actual natural-number quotient. No squarefreeness of the seed is assumed. -/
theorem seed_dvd_root_quotient {n z : ℕ} (hz : z ∈ seedPrimes n)
    (A : Finset ℕ) (hA : A ⊆ (seedPrimes n).erase z) :
    z ∣ (2^(n.factorization 2)+1) / ∏ p ∈ A, p := by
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
  have hins : (∏ p ∈ insert z A, p) ∣ 2^(n.factorization 2)+1 := by
    apply Finset.prod_primes_dvd
    · intro p hp
      rcases Finset.mem_insert.mp hp with hpz | hp
      · simpa only [hpz] using (hprime z hz).prime
      · exact (hprime p (hsub hp)).prime
    · intro p hp
      rcases Finset.mem_insert.mp hp with hpz | hp
      · simpa only [hpz] using hdiv z hz
      · exact hdiv p (hsub hp)
  have hnot : z ∉ A := fun h => (Finset.mem_erase.mp (hA h)).1 rfl
  rw [Finset.prod_insert hnot] at hins
  exact (Nat.dvd_div_iff_mul_dvd hAd).mpr (by simpa only [Nat.mul_comm] using hins)

end Erdos1052Supply.GenericSeed


namespace Erdos1052Supply.GenericSeed

open scoped BigOperators

theorem seedPrimes_subset_seed (n : ℕ) :
    seedPrimes n ⊆ (2 ^ n.factorization 2 + 1).primeFactors := by
  intro p hp
  obtain ⟨hpn, _, hd⟩ := Finset.mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpn, hd, by positivity⟩

theorem sole_seed_nonseed_simple {n q z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hz : z ∈ seedPrimes n)
    (hq : q ∈ n.primeFactors.erase 2 \ seedPrimes n) :
    n.factorization q = 1 := by
  obtain ⟨hqodd, hqseed⟩ := Finset.mem_sdiff.mp hq
  obtain ⟨hq2, hqn⟩ := Finset.mem_erase.mp hqodd
  have hqp := Nat.prime_of_mem_primeFactors hqn
  have hpos := hqp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hqn)
  have hlt : n.factorization q < 2 := by
    by_contra! h
    have heq := (hsingle q).mp ⟨hqp, hq2, (hqp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩
    exact hqseed (heq ▸ hz)
  omega

theorem sole_seed_nonseed_charge_le {n q z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hz : z ∈ seedPrimes n)
    (hq : q ∈ n.primeFactors.erase 2 \ seedPrimes n) :
    padicValNat 2 (q + 1) ≤ n.factorization 2 := by
  have hqfacts := Finset.mem_sdiff.mp hq
  have hqn := (Finset.mem_erase.mp hqfacts.1).2
  have hzmem := hz
  apply simple_charge_le_binary hn hqn (sole_seed_nonseed_simple hn hsingle hz hq)
    (Finset.mem_filter.mp hzmem).1 ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hz).1).odd_of_ne_two (Finset.mem_filter.mp hz).2.1)
  rintro rfl
  exact hqfacts.2 hzmem

/-- Arbitrary partition of the nonseed support; no reachability definition
is built into the balance. In the sole-z branch every nonseed is simple. -/
theorem sole_seed_partition_inputs {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (hz : z ∈ seedPrimes n) (heven : Even (n.factorization 2))
    (hpos : 0 < n.factorization 2) (C : Finset ℕ)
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
    fun q hq => sole_seed_nonseed_charge_le hn hsingle hz (hC hq),
    Finset.card_le_card hC, Finset.card_le_card Finset.sdiff_subset⟩
  have hb := seed_complement_balance hn heven hpos
  have hsum : (∑ q ∈ n.primeFactors.erase 2 \ seedPrimes n,
      padicValNat 2 (1 + q ^ n.factorization q)) =
      ∑ q ∈ n.primeFactors.erase 2 \ seedPrimes n, padicValNat 2 (q + 1) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [sole_seed_nonseed_simple hn hsingle hz hq, pow_one, Nat.add_comm]
  rw [hsum] at hb
  have hsplit := Finset.sum_sdiff (f := fun q => padicValNat 2 (q + 1)) hC
  omega

end Erdos1052Supply.GenericSeed


namespace Erdos1052Supply.GenericSeed

theorem charge_of_core_le {p e z L : ℕ} (he : 1 ≤ e) (hzL : z < 2 ^ L)
    (hp : 2 * p ≤ 1 + z ^ e) : (p + 1).factorization 2 ≤ L * e := by
  have hcore : z ^ e < 2 ^ (L * e) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left hzL (by omega)
  have hpos : 0 < 2 ^ (L * e) := by positivity
  have hsize : p + 1 ≤ 2 ^ (L * e) := by omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_of_dvd (by omega : 0 < p + 1) (Nat.ordProj_dvd (p + 1) 2)).trans hsize

theorem charge_of_core_sum_le {D : Finset ℕ} {e k z L : ℕ} (he : 1 ≤ e) (hzL : z < 2 ^ L)
    (hD : ∀ p ∈ D, 2 * p ≤ 1 + z ^ e) (hcard : D.card ≤ k) :
    ∑ p ∈ D, (p + 1).factorization 2 ≤ L * e * k := by
  calc
    _ ≤ ∑ _p ∈ D, L * e := Finset.sum_le_sum fun p hp => charge_of_core_le he hzL (hD p hp)
    _ = L * e * D.card := by simp [Nat.mul_comm]
    _ ≤ L * e * k := Nat.mul_le_mul_left _ hcard

theorem padic_charge_of_core_sum_le {D : Finset ℕ} {e k z L : ℕ} (he : 1 ≤ e) (hzL : z < 2 ^ L)
    (hD : ∀ p ∈ D, 2 * p ≤ 1 + z ^ e) (hcard : D.card ≤ k) :
    ∑ p ∈ D, padicValNat 2 (p + 1) ≤ L * e * k := by
  simpa only [Nat.factorization_def _ Nat.prime_two] using charge_of_core_sum_le he hzL hD hcard

end Erdos1052Supply.GenericSeed


namespace Erdos1052Supply.GenericSeed

/-- Conditional on the forest bound, the exponent bound is linear in e
at each fixed nonseed count k. The forest bound remains an explicit input. -/
theorem forest_seed_bound_linear_multiplier {a e k J L : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors) (hJ : J ≤ L * e * k)
    (hforest : a + 1 ≤ 2 ^ k * (P.card + J + 4 * k + 1)) :
    a + 1 ≤ 2 ^ (k + 1) * (2 ^ (2 ^ (k + 1)) + 4 * k + 2) +
      (L * k * 2 ^ (k + 1)) * e := by
  calc
    a + 1 ≤ 2 ^ (k + 1) * (2 ^ (2 ^ (k + 1)) + J + 4 * k + 2) :=
      forest_seed_bound hP hforest
    _ ≤ 2 ^ (k + 1) * (2 ^ (2 ^ (k + 1)) + L * e * k + 4 * k + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end Erdos1052Supply.GenericSeed


namespace Erdos1052Supply.GenericSeed

open scoped BigOperators

/-- The root quotient is a positive multiple of z, since no root is z. -/
theorem sole_seed_root_factor {n z : ℕ} (hz : z ∈ seedPrimes n)
    (A : Finset ℕ) (hA : A ⊆ (seedPrimes n).erase z) :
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
  have hd : z ∣ t := seed_dvd_root_quotient hz A hA
  have hlarge := Nat.le_of_dvd htpos hd
  have hz2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hz).1).two_le
  exact ⟨t, by omega, ht⟩

/-- Actual prime-supply forest bound. Here k is the total odd nonseed count
and J is the dyadic charge of primes not reachable by simple suppliers. -/
theorem sole_seed_forest_charge_bound {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hz : z ∈ seedPrimes n)
    (heven : Even (n.factorization 2)) (hpos : 0 < n.factorization 2) :
    let k := (n.primeFactors.erase 2 \ seedPrimes n).card
    let J := ∑ q ∈ unreachableNonseed n, padicValNat 2 (q+1)
    n.factorization 2 + 1 ≤ 2^k * ((seedPrimes n).card + J + 4*k + 1) := by
  classical
  dsimp only
  have hCsub : reachableNonseed n ⊆ n.primeFactors.erase 2 \ seedPrimes n :=
    Finset.filter_subset _ _
  obtain ⟨_, hbalance, hcharge, hk, _⟩ :=
    sole_seed_partition_inputs hn hsingle hz heven hpos (reachableNonseed n) hCsub
  have hzfacts := (hsingle z).mpr rfl
  have hez : 2 ≤ n.factorization z :=
    (hzfacts.1.pow_dvd_iff_le_factorization hn.2.ne').mp hzfacts.2.2
  apply forest_charge_bound_excluding (z := z) (C := reachableNonseed n)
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
    obtain ⟨r, hr, hrz, _, hd, _⟩ := reachable_nonseed_parent_excluding hez hq
    exact ⟨r, hr, hrz, hd⟩
  · exact sole_seed_root_factor hz
  · exact hcharge
  · exact hk
  · simpa only [unreachableNonseed] using hbalance

/-- Eliminate seed cardinality, leaving only k and the unreachable charge J. -/
theorem sole_seed_forest_bound {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hz : z ∈ seedPrimes n)
    (heven : Even (n.factorization 2)) (hpos : 0 < n.factorization 2) :
    let k := (n.primeFactors.erase 2 \ seedPrimes n).card
    let J := ∑ q ∈ unreachableNonseed n, padicValNat 2 (q+1)
    n.factorization 2 + 1 ≤ 2^(k+1) * (2^(2^(k+1)) + J + 4*k + 2) := by
  exact forest_seed_bound (seedPrimes_subset_seed n)
    (sole_seed_forest_charge_bound hn hsingle hz heven hpos)

/-- At fixed nonseed count the bound is explicit and linear in the exponent
of z. Evenness of that exponent is not an assumption. -/
theorem sole_seed_forest_bound_linear {n z L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (hz : z ∈ seedPrimes n)
    (heven : Even (n.factorization 2)) (hpos : 0 < n.factorization 2) (hzL : z < 2 ^ L) :
    let k := (n.primeFactors.erase 2 \ seedPrimes n).card
    n.factorization 2 + 1 ≤
      2^(k+1) * (2^(2^(k+1)) + 4*k + 2) +
      (L*k*2^(k+1)) * n.factorization z := by
  dsimp only
  have hzfacts := (hsingle z).mpr rfl
  have he : 1 ≤ n.factorization z := by
    have h := (hzfacts.1.pow_dvd_iff_le_factorization hn.2.ne').mp hzfacts.2.2
    omega
  have hDcard : (unreachableNonseed n).card ≤
      (n.primeFactors.erase 2 \ seedPrimes n).card :=
    Finset.card_le_card Finset.sdiff_subset
  have hJ := padic_charge_of_core_sum_le he hzL
    (fun q hq => sole_seed_unreachable_bound hn hsingle hq) hDcard
  exact forest_seed_bound_linear_multiplier (seedPrimes_subset_seed n) hJ
    (sole_seed_forest_charge_bound hn hsingle hz heven hpos)

end Erdos1052Supply.GenericSeed

namespace Erdos1052Forest

/-- A supplier forest with at most one root for each nonseed vertex.
No distinguished seed prime is excluded in this interface. -/
theorem exists_linear_forest_card (P C : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hC : ∀ q ∈ C, q.Prime ∧ q ≠ 2)
    (hdis : Disjoint P C)
    (hsupply : ∀ q ∈ C, ∃ r ∈ P ∪ C, q ∣ r + 1) :
    ∃ F : Forest, F.A ⊆ P ∧ F.A.card ≤ C.card ∧ F.V = F.A ∪ C ∧
      F.V.card ≤ 2 * C.card ∧ F.V ⊆ P ∪ C ∧
      (∀ v ∈ F.V, v.Prime ∧ v ≠ 2) ∧
      (∀ v ∈ F.V, 2 ^ padicValNat 2 (v + 1) ∣ F.d v) := by
  have hsupply0 : ∀ q ∈ C, ∃ r ∈ P ∪ C, r ≠ 0 ∧ q ∣ r + 1 := by
    intro q hq
    obtain ⟨r, hr, hd⟩ := hsupply q hq
    have hrprime : r.Prime := by
      rcases Finset.mem_union.mp hr with h | h
      · exact (hP r h).1
      · exact (hC r h).1
    exact ⟨r, hr, hrprime.ne_zero, hd⟩
  obtain ⟨F, hA, hV, hsize, hsub, hp, hd, hcard⟩ :=
    exists_linear_forest_excluding 0 P C hP hC hdis hsupply0
  exact ⟨F, hA.trans (Finset.erase_subset _ _), hcard, hV, hsize, hsub, hp, hd⟩

end Erdos1052Forest

namespace Erdos1052Supply.GenericSeed

/-- Version of the forest budget whose root-factor hypothesis is needed only
for seed subsets having at most as many members as the reachable nonseeds. -/
theorem forest_charge_bound_card {P C : Finset ℕ} {a J k : ℕ} (b : ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hC : ∀ q ∈ C, q.Prime ∧ q ≠ 2)
    (hdis : Disjoint P C)
    (hsupply : ∀ q ∈ C, ∃ r ∈ P ∪ C, q ∣ r + 1)
    (hroot : ∀ A ⊆ P, A.card ≤ C.card → ∃ t > 1, t * (∏ v ∈ A, v) = 2^a+1)
    (hlinear : ∀ v ∈ C, b v ≤ padicValNat 2 (v+1))
    (hcharge : ∀ v ∈ C, b v ≤ a) (hk : C.card ≤ k)
    (hbalance : a+1 = P.card + J + ∑ v ∈ C, b v) :
    a+1 ≤ 2^k*(P.card+J+4*k+1) := by
  obtain ⟨F, hA, hcard, hV, hsize, _, _, hd⟩ :=
    Erdos1052Forest.exists_linear_forest_card P C hP hC hdis hsupply
  obtain ⟨t, ht1, ht⟩ := hroot F.A hA hcard
  have hCV : C ⊆ F.V := by rw [hV]; exact Finset.subset_union_right
  apply forest_budget_bound C b hk hbalance
  intro H hH hne
  have h := F.marked_subset_cost C hCV b ht1 ht hcharge
    (fun v hv => (pow_dvd_pow 2 (hlinear v hv)).trans (hd v (hCV hv))) H hH hne
  omega

end Erdos1052Supply.GenericSeed
