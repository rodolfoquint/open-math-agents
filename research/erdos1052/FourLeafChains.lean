import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import SeedDonors
import RepeatedDonors
import Mathlib

/-! # Two doubling links in the unitary-perfect branch with eleven forced simple primes

The main result, `LeafResidual.required_doubling_links`, concerns the
second case of the registered reduction in PR #24201. There must be two
distinct simple primes outside the compulsory tree such that each, when
increased by one, is twice another outside simple prime.

We strip the eleven compulsory components, use the unique valuation at
each of the four remaining leaves to limit their direct donors, and
bound the remaining abundance from below. We bound Mersenne primes,
primes whose odd successor divisors all belong to the repeated support,
and donors to outside simple primes through a multiplier greater than two.
The bounds use the registered unitary product identity of adammcarter and the smooth-number and Mersenne estimates of PR #24201.
-/

namespace LeafResidual

def spent : Finset ℕ := {3, 5, 7, 19, 31, 3967, 7933}
def leaves : Finset ℕ := {223, 607, 63463, 131071}
def tree : Finset ℕ := spent ∪ leaves

private theorem tree_primes : ∀ q ∈ tree, q.Prime ∧ q ≠ 2 := by
  intro q hq
  simp only [tree, spent, leaves, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with hq | hq
  · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · rcases hq with rfl | rfl | rfl | rfl <;> norm_num
private theorem spent_has_source : ∀ q ∈ spent, ∃ s ∈ tree, q ∣ s + 1 := by decide

theorem simple_tree_of_kernel_gap {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hdiv : ∀ p ∈ tree, p ∣ n)
    (hmin : ∀ p, p.Prime → p ≠ 2 → p ^ 2 ∣ n → 25000 ≤ p)
    (h63 : ¬ 63463 ^ 2 ∣ n) (h131 : ¬ 131071 ^ 2 ∣ n) :
    ∀ p ∈ tree, n.factorization p = 1 := by
  intro p hp
  obtain ⟨pp, hp2⟩ := tree_primes p hp
  have hpos := pp.factorization_pos_of_dvd hn.2.ne' (hdiv p hp)
  by_contra! hne
  have hsq := (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization p)
  have hm := hmin p pp hp2 hsq
  have big : ∀ r ∈ tree, 25000 ≤ r → r = 63463 ∨ r = 131071 := by decide
  rcases big p hp hm with rfl | rfl
  · exact h63 hsq
  · exact h131 hsq

theorem excludes_spent {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (hp : p ∈ n.primeFactors) (hout : p ∉ tree) (hq : q ∈ spent) :
    ¬ q ∣ p ^ n.factorization p + 1 := by
  intro hd
  obtain ⟨s, hst, hsd⟩ := spent_has_source q hq
  have hsp : s ≠ p := fun he => hout (he ▸ hst)
  have hsn : s ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by rw [hs s hst]; decide)
  have hqT : q ∈ tree := Finset.mem_union_left _ hq
  obtain ⟨hprime, h2⟩ := tree_primes q hqT
  have hsub : ({s,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> assumption
  have charge := UnitaryParityBudget.odd_charge_le hn hprime h2 {s,p} hsub (fun _ => 1) (by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · simpa only [hs _ hst, pow_one] using hsd
    · simpa only [pow_one] using hd)
  rw [hs q hqT] at charge
  simp [hsp] at charge

theorem leaf_capacity {n p l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1) (hp : p ∈ n.primeFactors) (hl : l ∈ leaves) :
    (p ^ n.factorization p + 1).factorization l ≤ 1 := by
  have hlT : l ∈ tree := Finset.mem_union_right _ hl
  obtain ⟨hprime, h2⟩ := tree_primes l hlT
  let x := p ^ n.factorization p + 1
  have := UnitaryParityBudget.odd_charge_le hn hprime h2 {p}
    (Finset.singleton_subset_iff.mpr hp)
    (fun _ => x.factorization l) (by
      intro r hr
      obtain rfl := Finset.mem_singleton.mp hr
      exact (hprime.pow_dvd_iff_le_factorization (show x ≠ 0 by dsimp [x]; omega)).mpr le_rfl)
  simpa only [Finset.sum_singleton, hs _ hlT] using this

theorem cofactor_split {x : ℕ} (hx : 0 < x) (heven : 2 ∣ x)
    (hcap : ∀ l ∈ leaves, x.factorization l ≤ 1)
    (hgap : ∀ q, q.Prime → q ∣ x → q ≠ 2 → q ∉ leaves → 20699 ≤ q) :
    ∃ u : ℕ, 0 < u ∧
      x = 2 ^ x.factorization 2 * (∏ l ∈ leaves.filter (· ∣ x), l) * u ∧
      (∀ q, q.Prime → q ∣ u → q ≠ 2 ∧ q ∉ leaves ∧ 20699 ≤ q) := by
  let A := x.primeFactors.erase 2
  let f (q : ℕ) := q ^ x.factorization q
  let R := A.filter fun q => q ∉ leaves
  let u := ∏ q ∈ R, f q
  have h2 : 2 ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hx.ne'⟩
  have hsplit := Finset.prod_filter_mul_prod_filter_not A (fun q => q ∈ leaves) f
  have hrest := x.primeFactors.prod_erase_mul f h2
  have hset : A.filter (· ∈ leaves) = leaves.filter (· ∣ x) := by
    ext q
    simp only [Finset.mem_filter, A, Finset.mem_erase]
    constructor
    · rintro ⟨⟨_, hq⟩, hl⟩
      exact ⟨hl, Nat.dvd_of_mem_primeFactors hq⟩
    · rintro ⟨hl, hd⟩
      obtain ⟨hprime, hne⟩ := tree_primes q (Finset.mem_union_right _ hl)
      exact ⟨⟨hne, Nat.mem_primeFactors.mpr ⟨hprime, hd, hx.ne'⟩⟩, hl⟩
  have hpowers : ∏ q ∈ leaves.filter (· ∣ x), f q = ∏ q ∈ leaves.filter (· ∣ x), q := by
    apply Finset.prod_congr rfl
    intro q hq
    obtain ⟨hl, hd⟩ := Finset.mem_filter.mp hq
    have hp := (tree_primes q (Finset.mem_union_right _ hl)).1
    have hpos := hp.factorization_pos_of_dvd hx.ne' hd
    have hc := hcap q hl
    show q ^ x.factorization q = q
    rw [show x.factorization q = 1 by omega, pow_one]
  have hwhole := Nat.prod_primeFactors_pow_factorization hx.ne'
  have hpos : 0 < u := Finset.prod_pos fun q hq => by
    have h := Finset.mem_erase.mp (Finset.mem_filter.mp hq).1
    exact pow_pos (Nat.prime_of_mem_primeFactors h.2).pos _
  refine ⟨u, hpos, ?_, ?_⟩
  · rw [hset, hpowers] at hsplit
    change (∏ q ∈ A, f q) * f 2 = _ at hrest
    rw [← hsplit] at hrest
    dsimp only [f] at hrest
    rw [← hwhole] at hrest
    change x = 2 ^ x.factorization 2 * _ * ∏ q ∈ R, f q
    simpa only [A, R, f, mul_assoc, mul_comm, mul_left_comm] using hrest.symm
  · intro q hprime hd
    obtain ⟨r, hr, hrd⟩ := (hprime.prime.dvd_finsetProd_iff f).mp hd
    obtain ⟨ha, hrl⟩ := Finset.mem_filter.mp hr
    obtain ⟨hr2, hrx⟩ := Finset.mem_erase.mp ha
    have hqr := hprime.dvd_of_dvd_pow hrd
    have hrp := Nat.prime_of_mem_primeFactors hrx
    have heq : q = r := (Nat.prime_dvd_prime_iff_eq hprime hrp).mp hqr
    subst r
    exact ⟨hr2, hrl, hgap q hprime (Nat.dvd_of_mem_primeFactors hrx) hr2 hrl⟩

end LeafResidual

namespace LeafResidual

theorem component_cofactor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (hgap : ∀ q, q.Prime → q ∣ n → q < 20699 → q = 2 ∨ q ∈ tree)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hout : p ∉ tree) :
    let x := p ^ n.factorization p + 1
    ∃ u : ℕ, 0 < u ∧ x = 2 ^ x.factorization 2 * (∏ l ∈ leaves.filter (· ∣ x), l) * u ∧
      (∀ q, q.Prime → q ∣ u → q ≠ 2 ∧ q ∉ tree ∧ 20699 ≤ q) ∧
      (u = 1 ∨ 20699 ≤ u) := by
  let x := p ^ n.factorization p + 1
  have hx : 0 < x := by dsimp [x]; omega
  have hxn : x ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [x, Nat.add_comm] using
      (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp)
  have ho := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2
  have heven : 2 ∣ x := by
    obtain ⟨k, hk⟩ := (ho.pow : Odd (p ^ n.factorization p))
    dsimp only [x]
    omega
  have hsmall (q : ℕ) (hq : q.Prime) (hd : q ∣ x) (hq2 : q ≠ 2) (hql : q ∉ leaves) :
      20699 ≤ q := by
    by_contra! hlt
    have hqn := (hq.dvd_mul.mp (hd.trans hxn)).resolve_left
      (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
    have ht := (hgap q hq hqn hlt).resolve_left hq2
    have hspent := (Finset.mem_union.mp ht).resolve_right hql
    exact excludes_spent hn hs hp hout hspent hd
  obtain ⟨u, hu, he, hres⟩ := cofactor_split hx heven (fun _ hl => leaf_capacity hn hs hp hl) hsmall
  have hux : u ∣ x := he ▸ dvd_mul_left _ _
  refine ⟨u, hu, he, ?_, ?_⟩
  · intro q hq hd
    obtain ⟨hq2, hnl, hlow⟩ := hres q hq hd
    refine ⟨hq2, ?_, hlow⟩
    intro ht
    have hsp := (Finset.mem_union.mp ht).resolve_right hnl
    exact excludes_spent hn hs hp hout hsp (hd.trans hux)
  · by_cases h1 : u = 1
    · exact Or.inl h1
    · obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h1
      exact Or.inr ((hres q hq hd).2.2.trans (Nat.le_of_dvd hu hd))

theorem outside_odd_source_mod_three {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (hp : p ∈ n.primeFactors) (hout : p ∉ tree) (ho : Odd (n.factorization p)) : p % 3 = 1 := by
  have h3 : (3 : ℕ) ∈ spent := by decide
  have hne : p ≠ 3 := by rintro rfl; exact hout (Finset.mem_union_left _ h3)
  have h0 : ¬ 3 ∣ p := fun hd =>
    hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (Nat.prime_of_mem_primeFactors hp)).mp hd).symm
  have h2 : p % 3 ≠ 2 := by
    intro hm
    have hd : 3 ∣ p + 1 := by omega
    exact excludes_spent hn hs hp hout h3
      (hd.trans (by simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow p 1))
  omega

/-- The unique outside donor to each leaf has odd exponent and is one
modulo three. A simple donor can serve several leaves. -/
theorem sources_for_all_leaves {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1) (ha : Even (n.factorization 2)) :
    ∃ source : ℕ → ℕ, ∀ l ∈ leaves,
      source l ∈ n.primeFactors ∧ source l ≠ 2 ∧ source l ∉ tree ∧ source l % 3 = 1 ∧
      Odd (n.factorization (source l)) ∧ l ∣ (source l) ^ n.factorization (source l) + 1 ∧
      (((source l) ^ n.factorization (source l) + 1).factorization l = 1) ∧
      ∀ p ∈ n.primeFactors, l ∣ p ^ n.factorization p + 1 → p = source l := by
  classical
  have hno : ∀ l ∈ leaves, ∀ t ∈ tree, ¬ l ∣ t + 1 := by decide
  have hmod : ∀ l ∈ leaves, l % 4 = 3 := by decide
  have one (l) (hl : l ∈ leaves) : ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ∉ tree ∧ p % 3 = 1 ∧
        Odd (n.factorization p) ∧ l ∣ p ^ n.factorization p + 1 ∧
        (p ^ n.factorization p + 1).factorization l = 1 ∧
        ∀ r ∈ n.primeFactors, l ∣ r ^ n.factorization r + 1 → r = p := by
    have hlT : l ∈ tree := Finset.mem_union_right _ hl
    obtain ⟨hlp, hl2⟩ := tree_primes l hlT
    have hseed := QSimpleSources.even_source_impossible (b := 2) hlp (hmod _ hl) ha
    obtain ⟨p, hp, hp2, _, _, hd, he, hu⟩ :=
      UnitaryParityBudget.simple_target_unique_source hn hlp hl2 (hs _ hlT) hseed hseed
    have hodd := QSimpleSources.source_odd hlp (hmod _ hl) hd
    have htree : p ∉ tree := fun h => hno _ hl _ h (by simpa only [hs _ h, pow_one] using hd)
    exact ⟨p, hp, hp2, htree, outside_odd_source_mod_three hn hs hp htree hodd, hodd, hd, he, hu⟩
  choose f hf using fun l : {l // l ∈ leaves} => one l l.property
  refine ⟨fun l => if hl : l ∈ leaves then f ⟨l, hl⟩ else 0, ?_⟩
  intro l hl
  simpa only [dif_pos hl] using hf ⟨l, hl⟩

end LeafResidual

namespace LeafResidual

open UnitaryParityBudget

def outside (n : ℕ) : Finset ℕ := n.primeFactors \ insert 2 tree
def outsideSimple (n : ℕ) : Finset ℕ := (outside n).filter (fun p => n.factorization p = 1)
def hitsLeaf (p : ℕ) : Prop := ∃ l ∈ leaves, l ∣ p + 1
instance (p : ℕ) : Decidable (hitsLeaf p) := by unfold hitsLeaf; infer_instance
def direct (n : ℕ) : Finset ℕ := (outsideSimple n).filter hitsLeaf
def otherSimple (n : ℕ) : Finset ℕ := (outsideSimple n).filter (fun p => ¬ hitsLeaf p)

theorem direct_card_le_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1) (ha : Even (n.factorization 2)) :
    (direct n).card ≤ 4 := by
  obtain ⟨s, hsource⟩ := sources_for_all_leaves hn hs ha
  have hsub : direct n ⊆ leaves.image s := by
    intro p hp
    obtain ⟨hps, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨ho, he⟩ := Finset.mem_filter.mp hps
    have hpn := (Finset.mem_sdiff.mp ho).1
    obtain ⟨l, hl, hd⟩ := hl
    obtain ⟨_, _, _, _, _, _, _, hu⟩ := hsource l hl
    exact Finset.mem_image.mpr ⟨l, hl, (hu p hpn (by simpa only [he,pow_one] using hd)).symm⟩
  calc
    (direct n).card ≤ (leaves.image s).card := Finset.card_le_card hsub
    _ ≤ leaves.card := Finset.card_image_le
    _ = 4 := by decide

/-- Even after allowing the full repeated-prime envelope and the maximum
contribution of all four direct simple donors, the simple primes that
supply none of the leaves have a product of ratios greater than 1+1/21200. -/
theorem other_simple_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (ha : 48 ≤ n.factorization 2) (heven : Even (n.factorization 2))
    (S : Finset ℕ) (hS : ∀ p, p.Prime → p ≠ 2 → p ^ 2 ∣ n → p ∈ S)
    (hbound : (∏ p ∈ S, (1 + 1 / (p : ℚ)^2)) ≤ 1 + 1 / 625000000)
    (hfloor : ∀ p ∈ direct n, 4000000 ≤ p) :
    1 + 1 / 21200 < ∏ p ∈ otherSimple n, (1 + (p : ℚ)⁻¹) := by
  let R := (outside n).filter (fun p => ¬ n.factorization p = 1)
  let F (p : ℕ) := ratio n p
  have fpos (p : ℕ) : 0 ≤ F p := by dsimp [F, ratio]; positivity
  have hbase : insert 2 tree ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | ht
    · exact Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
    · exact Finsupp.mem_support_iff.mpr (by rw [hs _ ht]; decide)
  have hRsub : R ⊆ S := by
    intro p hp
    obtain ⟨ho, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hpf⟩ := Finset.mem_sdiff.mp ho
    have hz : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpn
    have pp := Nat.prime_of_mem_primeFactors hpn
    have hp2 := fun h : p = 2 => hpf (Finset.mem_insert.mpr (Or.inl h))
    exact hS p pp hp2 ((pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega))
  have hrep : (∏ p ∈ R, F p) ≤ 1 + 1 / 625000000 := by
    calc
      (∏ p ∈ R, F p) ≤ ∏ p ∈ R, (1 + 1 / (p : ℚ)^2) := by
        apply Finset.prod_le_prod (fun p _ => fpos p)
        intro p hp
        obtain ⟨ho, he⟩ := Finset.mem_filter.mp hp
        have hpn := (Finset.mem_sdiff.mp ho).1
        have hz : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hpn
        simpa only [F, one_div] using ratio_exponent_le (Nat.prime_of_mem_primeFactors hpn).one_le
          (by omega : 2 ≤ n.factorization p)
      _ ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ)^2) := Finset.prod_le_prod_of_subset_of_one_le hRsub
        (fun p _ => by positivity) (fun p _ _ => le_add_of_nonneg_right (by positivity))
      _ ≤ _ := hbound
  have hdirect : (∏ p ∈ direct n, F p) ≤ (1 + 1 / 4000000 : ℚ)^4 := by
    calc
      (∏ p ∈ direct n, F p) ≤ ∏ _p ∈ direct n, (1 + 1 / 4000000 : ℚ) := by
        apply Finset.prod_le_prod (fun p _ => fpos p)
        intro p hp
        have hpn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        simpa only [F, one_div, Nat.cast_ofNat] using ratio_le_of_le_prime hpn (by decide : 0 < 4000000) (hfloor p hp)
      _ = (1 + 1 / 4000000 : ℚ)^(direct n).card := by simp
      _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 1 + 1/4000000) (direct_card_le_four hn hs heven)
  have h2 : F 2 ≤ 1 + ((2 : ℚ)^48)⁻¹ := ratio_exponent_le (by decide) ha
  have htree : (∏ p ∈ tree, F p) = ∏ p ∈ tree, (1 + (p : ℚ)⁻¹) := by
    exact Finset.prod_congr rfl (fun p hp => by simp only [F, ratio, hs _ hp, pow_one])
  have hother : (∏ p ∈ otherSimple n, F p) = ∏ p ∈ otherSimple n, (1 + (p : ℚ)⁻¹) := by
    apply Finset.prod_congr rfl
    intro p hp
    have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    simp only [F, ratio, he, pow_one]
  have hprod := Finset.prod_sdiff (f := F) hbase
  have hout := Finset.prod_filter_mul_prod_filter_not (outside n) (fun p => n.factorization p = 1) F
  have hsi := Finset.prod_filter_mul_prod_filter_not (outsideSimple n) hitsLeaf F
  change (∏ p ∈ outsideSimple n, F p) * (∏ p ∈ R, F p) = ∏ p ∈ outside n, F p at hout
  change (∏ p ∈ direct n, F p) * (∏ p ∈ otherSimple n, F p) = ∏ p ∈ outsideSimple n, F p at hsi
  change (∏ p ∈ outside n, F p) * (∏ p ∈ insert 2 tree, F p) = ∏ p ∈ n.primeFactors, ratio n p at hprod
  rw [← hout, ← hsi, Finset.prod_insert (by decide : 2 ∉ tree), htree, ratio_product hn] at hprod
  by_contra! h
  rw [← hother] at h
  have htn : 0 ≤ ∏ p ∈ tree, (1 + (p : ℚ)⁻¹) := Finset.prod_nonneg (fun p _ => by positivity)
  have hle := mul_le_mul (mul_le_mul (mul_le_mul hdirect h
    (Finset.prod_nonneg fun p _ => fpos p) (by positivity)) hrep
    (Finset.prod_nonneg fun p _ => fpos p) (by positivity))
    (mul_le_mul_of_nonneg_right h2 htn)
    (mul_nonneg (fpos 2) htn) (by positivity)
  rw [hprod] at hle
  rw [show tree = spent ∪ leaves from rfl, Finset.prod_union (by decide : Disjoint spent leaves)] at hle
  norm_num [spent, leaves, Finset.prod_insert] at hle

end LeafResidual

namespace SmallSources

private theorem product_odd (T : Finset ℕ)
    (hT : T ⊆ {223, 607, 63463, 131071}) : Odd (∏ t ∈ T, t) := by
  have cert : ∀ T ∈ ({223, 607, 63463, 131071} : Finset ℕ).powerset,
      Odd (∏ t ∈ T, t) := by decide +kernel
  exact cert T (Finset.mem_powerset.mpr hT)

theorem small_cofactor {p h u t : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hpmin : 20699 ≤ p)
    (hT : T ⊆ {223, 607, 63463, 131071}) (ht : t ∈ T)
    (hu : u = 1 ∨ Odd u ∧ 20699 ≤ u)
    (hfactor : p + 1 = 2^h * (∏ ℓ ∈ T, ℓ) * u)
    (hsmall : p < 2*t*20699-1) : u = 1 ∧ h < 16 := by
  have htpos : 0 < t := by
    have hm := hT ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> omega
  have htprod : t ≤ ∏ ℓ ∈ T, ℓ := Finset.single_le_prod' (f := fun ℓ : ℕ => ℓ) (by
    intro ℓ hℓ
    have hm := hT hℓ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> omega) ht
  have huone : u = 1 := by
    rcases hu with hu | ⟨huodd, hubig⟩
    · exact hu
    · have hpos : 0 < h := by
        by_contra hh
        have hh0 : h = 0 := by omega
        have hodd : Odd (p + 1) := by
          rw [hfactor, hh0, pow_zero, one_mul]
          exact (product_odd T hT).mul huodd
        have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have hbad := Nat.odd_iff.mp hodd
        omega
      have hpow : 2 ≤ 2^h := by
        simpa using (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos)
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul hpow htprod) hubig
      omega
  refine ⟨huone, ?_⟩
  rw [huone, mul_one] at hfactor
  by_contra hh
  have hpow : 65536 ≤ 2^h := by
    have hx := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 16 ≤ h)
    norm_num at hx
    exact hx
  have hmul := Nat.mul_le_mul hpow htprod
  omega

set_option maxRecDepth 8192 in
private theorem source223_finite : ∀ h : Fin 16,
    ∀ T ∈ ({223, 607, 63463, 131071} : Finset ℕ).powerset,
      223 ∈ T →
      20699 ≤ 2^h.val * (∏ ℓ ∈ T, ℓ) - 1 →
      2^h.val * (∏ ℓ ∈ T, ℓ) - 1 < 9231753 →
      (2^h.val * (∏ ℓ ∈ T, ℓ) - 1) % 3 = 1 →
      ∃ d ∈ ({5, 7, 11, 13, 17} : Finset ℕ),
        d ∣ 2^h.val * (∏ ℓ ∈ T, ℓ) - 1 ∧ d ≠ 1 ∧
        d ≠ 2^h.val * (∏ ℓ ∈ T, ℓ) - 1 := by decide +kernel

set_option maxRecDepth 8192 in
private theorem source607_finite : ∀ h : Fin 16,
    ∀ T ∈ ({223, 607, 63463, 131071} : Finset ℕ).powerset,
      607 ∈ T →
      20699 ≤ 2^h.val * (∏ ℓ ∈ T, ℓ) - 1 →
      2^h.val * (∏ ℓ ∈ T, ℓ) - 1 < 25128585 →
      (2^h.val * (∏ ℓ ∈ T, ℓ) - 1) % 3 = 1 →
      2^h.val * (∏ ℓ ∈ T, ℓ) - 1 = 17326207 ∨
      ∃ d ∈ ({5, 7, 11, 13, 29} : Finset ℕ),
        d ∣ 2^h.val * (∏ ℓ ∈ T, ℓ) - 1 ∧ d ≠ 1 ∧
        d ≠ 2^h.val * (∏ ℓ ∈ T, ℓ) - 1 := by decide +kernel

theorem source223_gap {p h u : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hpmin : 20699 ≤ p) (hp3 : p % 3 = 1)
    (hT : T ⊆ {223, 607, 63463, 131071}) (ht : 223 ∈ T)
    (hu : u = 1 ∨ Odd u ∧ 20699 ≤ u)
    (hfactor : p + 1 = 2^h * (∏ ℓ ∈ T, ℓ) * u) : 9231753 ≤ p := by
  by_contra hle
  have hs : p < 9231753 := by omega
  obtain ⟨huone, hbound⟩ := small_cofactor hp hpmin hT ht hu hfactor (by norm_num; omega)
  rw [huone, mul_one] at hfactor
  have heq : 2^h * (∏ ℓ ∈ T, ℓ) - 1 = p := by omega
  have hc := source223_finite ⟨h, hbound⟩ T (Finset.mem_powerset.mpr hT) ht
  simp only [heq] at hc
  obtain ⟨d, _, hd, hd1, hdp⟩ := hc hpmin hs hp3
  exact (hp.eq_one_or_self_of_dvd d hd).elim hd1 hdp

theorem source607_exception_or_gap {p h u : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hpmin : 20699 ≤ p) (hp3 : p % 3 = 1)
    (hT : T ⊆ {223, 607, 63463, 131071}) (ht : 607 ∈ T)
    (hu : u = 1 ∨ Odd u ∧ 20699 ≤ u)
    (hfactor : p + 1 = 2^h * (∏ ℓ ∈ T, ℓ) * u) :
    p = 17326207 ∨ 25128585 ≤ p := by
  by_cases hs : 25128585 ≤ p
  · exact Or.inr hs
  left
  obtain ⟨huone, hbound⟩ := small_cofactor hp hpmin hT ht hu hfactor (by norm_num; omega)
  rw [huone, mul_one] at hfactor
  have heq : 2^h * (∏ ℓ ∈ T, ℓ) - 1 = p := by omega
  have hc := source607_finite ⟨h, hbound⟩ T (Finset.mem_powerset.mpr hT) ht
  simp only [heq] at hc
  rcases hc hpmin (by omega) hp3 with h | ⟨d, _, hd, hd1, hdp⟩
  · exact h
  · exact False.elim ((hp.eq_one_or_self_of_dvd d hd).elim hd1 hdp)

end SmallSources

namespace SmallSources

set_option maxRecDepth 8192 in
private theorem large_leaf_finite : ∀ h : Fin 16,
    ∀ T ∈ ({223, 607, 63463, 131071} : Finset ℕ).powerset,
      (63463 ∈ T ∨ 131071 ∈ T) →
      20699 ≤ 2^h.val * (∏ ℓ ∈ T, ℓ) - 1 →
      2^h.val * (∏ ℓ ∈ T, ℓ) - 1 < 4000000 →
      (2^h.val * (∏ ℓ ∈ T, ℓ) - 1) % 3 = 1 →
      ∃ d ∈ ({5, 7, 11, 13} : Finset ℕ),
        d ∣ 2^h.val * (∏ ℓ ∈ T, ℓ) - 1 ∧ d ≠ 1 ∧
        d ≠ 2^h.val * (∏ ℓ ∈ T, ℓ) - 1 := by decide +kernel

theorem source_large_gap {p h u : ℕ} {T : Finset ℕ}
    (hp : p.Prime) (hpmin : 20699 ≤ p) (hp3 : p % 3 = 1)
    (hT : T ⊆ {223, 607, 63463, 131071}) (ht : 63463 ∈ T ∨ 131071 ∈ T)
    (hu : u = 1 ∨ Odd u ∧ 20699 ≤ u)
    (hfactor : p + 1 = 2^h * (∏ ℓ ∈ T, ℓ) * u) : 4000000 ≤ p := by
  by_contra hle
  have hs : p < 4000000 := by omega
  have hc : u = 1 ∧ h < 16 := by
    rcases ht with ht | ht
    · exact small_cofactor hp hpmin hT ht hu hfactor (by norm_num; omega)
    · exact small_cofactor hp hpmin hT ht hu hfactor (by norm_num; omega)
  obtain ⟨huone, hbound⟩ := hc
  rw [huone, mul_one] at hfactor
  have heq : 2^h * (∏ ℓ ∈ T, ℓ) - 1 = p := by omega
  have cert := large_leaf_finite ⟨h, hbound⟩ T (Finset.mem_powerset.mpr hT) ht
  simp only [heq] at cert
  obtain ⟨d, _, hd, hd1, hdp⟩ := cert hpmin hs hp3
  exact (hp.eq_one_or_self_of_dvd d hd).elim hd1 hdp

end SmallSources

namespace LeafResidual

/-- Scaling nonnegative increments by a factor in [0,1] scales the product's
excess over one by at most the same factor. -/
theorem prod_affine_le {ι : Type*} (S : Finset ι) (x : ι → ℚ) (c : ℚ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx : ∀ i ∈ S, 0 ≤ x i) :
    (∏ i ∈ S, (1 + c * x i)) ≤ 1 + c * ((∏ i ∈ S, (1 + x i)) - 1) := by
  classical
  revert hx
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    intro hx
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a S)
    have hxs : ∀ i ∈ S, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hp : 1 ≤ ∏ i ∈ S, (1 + x i) := by
      exact Finset.one_le_prod (fun i hi => by linarith [hxs i hi])
    simp only [Finset.prod_insert ha]
    calc
      (1 + c * x a) * (∏ i ∈ S, (1 + c * x i)) ≤
          (1 + c * x a) * (1 + c * ((∏ i ∈ S, (1 + x i)) - 1)) :=
        mul_le_mul_of_nonneg_left (ih hxs) (by positivity)
      _ ≤ 1 + c * ((1 + x a) * (∏ i ∈ S, (1 + x i)) - 1) := by
        have h := mul_nonneg (mul_nonneg hc0 (sub_nonneg.mpr hc1))
          (mul_nonneg hxa (sub_nonneg.mpr hp))
        nlinarith

theorem kernel_ratio_bound (S : Finset ℕ)
    (hlarge : ∀ r ∈ S, 25000 ≤ r)
    (hbudget : (∏ r ∈ S, (1 + 5 / (r : ℚ))) ≤ 5001 / 5000) :
    (∏ r ∈ S, (1 + 1 / (r : ℚ)^2)) ≤ 1 + 1 / 625000000 := by
  have hscaled : (∏ r ∈ S, (1 + 1 / (r : ℚ)^2)) ≤
      ∏ r ∈ S, (1 + (1 / 125000 : ℚ) * (5 / (r : ℚ))) := by
    apply Finset.prod_le_prod
    · intro r hr
      positivity
    · intro r hr
      have hrl : (25000 : ℚ) ≤ r := by exact_mod_cast hlarge r hr
      have hr0 : (0 : ℚ) < r := by linarith
      have hdiv : (1 : ℚ) / (r : ℚ)^2 ≤ (1 / 25000) / (r : ℚ) := by
        apply (div_le_div_iff₀ (sq_pos_of_pos hr0) hr0).mpr
        nlinarith [mul_nonneg (le_of_lt hr0) (sub_nonneg.mpr hrl)]
      calc
        (1 : ℚ) + 1 / (r : ℚ)^2 ≤ 1 + (1 / 25000) / (r : ℚ) := by linarith
        _ = 1 + (1 / 125000 : ℚ) * (5 / (r : ℚ)) := by ring
  calc
    (∏ r ∈ S, (1 + 1 / (r : ℚ)^2)) ≤
        ∏ r ∈ S, (1 + (1 / 125000 : ℚ) * (5 / (r : ℚ))) := hscaled
    _ ≤ 1 + (1 / 125000 : ℚ) * ((∏ r ∈ S, (1 + 5 / (r : ℚ))) - 1) :=
      prod_affine_le S (fun r => 5 / (r : ℚ)) (1 / 125000) (by norm_num) (by norm_num)
        (fun r hr => by positivity)
    _ ≤ 1 + (1 / 125000 : ℚ) * (5001 / 5000 - 1) := by
      gcongr
    _ = 1 + 1 / 625000000 := by norm_num

end LeafResidual

namespace LeafResidual

theorem direct_donor_floor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (hgap : ∀ q, q.Prime → q ∣ n → q < 20699 → q = 2 ∨ q ∈ tree)
    (hp : p ∈ direct n) : 4000000 ≤ p := by
  obtain ⟨hsimp, l, hl, hd⟩ := Finset.mem_filter.mp hp
  obtain ⟨ho, he⟩ := Finset.mem_filter.mp hsimp
  obtain ⟨hpn, hpt⟩ := Finset.mem_sdiff.mp ho
  have pp := Nat.prime_of_mem_primeFactors hpn
  have hp2 : p ≠ 2 := fun h => hpt (Finset.mem_insert.mpr (Or.inl h))
  have hout : p ∉ tree := fun h => hpt (Finset.mem_insert.mpr (Or.inr h))
  have hmin : 20699 ≤ p := by
    by_contra! h
    exact hpt (Finset.mem_insert.mpr (hgap p pp (Nat.dvd_of_mem_primeFactors hpn) h))
  have hmod := outside_odd_source_mod_three hn hs hpn hout (by simp only [he]; decide)
  have hc := component_cofactor hn hs hgap hpn hp2 hout
  dsimp only at hc
  rw [he, pow_one] at hc
  obtain ⟨u, _, hfactor, hres, hu⟩ := hc
  have huodd : Odd u := Nat.not_even_iff_odd.mp (by
    intro hv
    exact (hres 2 Nat.prime_two (even_iff_two_dvd.mp hv)).1 rfl)
  have hu' : u = 1 ∨ Odd u ∧ 20699 ≤ u := hu.imp_right (And.intro huodd)
  let T := leaves.filter (· ∣ p + 1)
  have ht : l ∈ T := Finset.mem_filter.mpr ⟨hl, hd⟩
  have hT : T ⊆ {223,607,63463,131071} := Finset.filter_subset _ _
  simp only [leaves, Finset.mem_insert, Finset.mem_singleton] at hl
  rcases hl with rfl | rfl | h
  · have h := SmallSources.source223_gap pp hmin hmod hT ht hu' hfactor
    omega
  · have h := SmallSources.source607_exception_or_gap pp hmin hmod hT ht hu' hfactor
    omega
  · apply SmallSources.source_large_gap pp hmin hmod hT _ hu' hfactor
    rcases h with rfl | rfl
    · exact Or.inl ht
    · exact Or.inr ht

/-- For the exact physical small-prime assumptions of the registered branch,
the non-donor simple primes have a quantitatively necessary abundance. -/
theorem necessary_other_simple_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 25000 ≤ p)
    (hbudget : (∏ p ∈ S, (1 + 5 / (p : ℚ))) ≤ 5001 / 5000)
    (hdiv : ∀ p ∈ tree, p ∣ n)
    (h63 : ¬ 63463 ^ 2 ∣ n) (h131 : ¬ 131071 ^ 2 ∣ n)
    (hgap : ∀ q, q.Prime → q ∣ n → q < 20699 → q = 2 ∨ q ∈ tree)
    (ha : 48 ≤ padicValNat 2 n) (hev : 4 ∣ padicValNat 2 n) :
    1 + 1 / 21200 < ∏ p ∈ otherSimple n, (1 + (p : ℚ)⁻¹) := by
  have hs := simple_tree_of_kernel_gap hn hdiv
    (fun p pp hp2 hd => hmin p ((hS p).mpr ⟨pp, hp2, hd⟩)) h63 h131
  rw [← Nat.factorization_def n Nat.prime_two] at ha hev
  apply other_simple_mass hn hs ha (Nat.even_iff.mpr (by omega)) S
    (fun p pp hp2 hd => (hS p).mpr ⟨pp, hp2, hd⟩)
    (kernel_ratio_bound S hmin hbudget)
  exact fun _ hp => direct_donor_floor hn hs hgap hp

end LeafResidual

namespace LeafResidual

open UnitaryParityBudget

private theorem ratio_nonneg (n p : ℕ) : 0 ≤ ratio n p := by dsimp [ratio]; positivity
private theorem one_le_ratio (n p : ℕ) : 1 ≤ ratio n p := by
  exact le_add_of_nonneg_right (by positivity)

/-- The compulsory eleven primes leave at most this much abundance for
all other simple odd primes. The seed can be omitted in this upper bound. -/
theorem outside_simple_upper {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p ∈ tree, n.factorization p = 1) :
    (∏ p ∈ outsideSimple n, (1 + (p : ℚ)⁻¹)) ≤ 1 + 1 / 20000 := by
  have hsub : tree ∪ outsideSimple n ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_union.mp hp with ht | he
    · exact Finsupp.mem_support_iff.mpr (by rw [hs p ht]; decide)
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
  have dis : Disjoint tree (outsideSimple n) := Finset.disjoint_left.mpr (by
    intro p htree he
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2 (Finset.mem_insert_of_mem htree))
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := ratio n) hsub
    (fun p _ => ratio_nonneg n p) (fun p _ _ => one_le_ratio n p)
  rw [Finset.prod_union dis, ratio_product hn] at h
  have ht := Finset.prod_congr (s₁ := tree) rfl (fun p (hp : p ∈ tree) =>
    show ratio n p = 1 + (p : ℚ)⁻¹ by simp only [ratio, hs p hp, pow_one])
  have ho := Finset.prod_congr (s₁ := outsideSimple n) rfl (fun p (hp : p ∈ outsideSimple n) =>
    show ratio n p = 1 + (p : ℚ)⁻¹ by simp only [ratio, (Finset.mem_filter.mp hp).2, pow_one])
  rw [ht, ho, show tree = spent ∪ leaves from rfl, Finset.prod_union (by decide : Disjoint spent leaves)] at h
  norm_num [spent, leaves, Finset.prod_insert] at h
  linarith

theorem distinct_donors_cannot_share {n p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ outsideSimple n) (hp : p ∈ outsideSimple n) (hr : r ∈ outsideSimple n)
    (hpd : q ∣ p + 1) (hrd : q ∣ r + 1) : p = r := by
  by_contra hne
  have sub (t) (ht : t ∈ outsideSimple n) := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ht).1).1
  have hpq := Nat.prime_of_mem_primeFactors (sub q hq)
  have hq2 : q ≠ 2 := fun e =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2 (Finset.mem_insert.mpr (Or.inl e))
  have hsub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact sub _ hp
    · exact sub _ hr
  have h := UnitaryParityBudget.odd_charge_le hn hpq hq2 {p,r} hsub (fun _ => 1) (by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · simpa only [(Finset.mem_filter.mp hp).2, pow_one] using hpd
    · simpa only [(Finset.mem_filter.mp hr).2, pow_one] using hrd)
  rw [(Finset.mem_filter.mp hq).2] at h
  simp [hne] at h

theorem large_coefficient {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (hd : q ∣ p + 1) (hne : p + 1 ≠ 2*q) :
    7 * q ≤ p := by
  obtain ⟨k, hk⟩ := hd
  have hpm := Nat.odd_iff.mp hp
  have hqm := Nat.odd_iff.mp hq
  have hke : k % 2 = 0 := by
    have h := congrArg (fun i : ℕ => i % 2) hk
    change (p + 1) % 2 = q * k % 2 at h
    rw [Nat.mul_mod, hqm, one_mul, Nat.mod_mod] at h
    omega
  have hk3 : k % 3 = 2 := by
    have h := congrArg (fun i : ℕ => i % 3) hk
    change (p + 1) % 3 = q * k % 3 at h
    rw [Nat.mul_mod, hq3, one_mul, Nat.mod_mod] at h
    omega
  have hkne : k ≠ 2 := by rintro rfl; exact hne (by simpa [Nat.mul_comm] using hk)
  have hl := Nat.mul_le_mul_left q (by omega : 8 ≤ k)
  rw [← hk] at hl
  have hpos := hq.pos
  omega

/-- A child prime is simple so its valuation permits at most one donor.
For a set of donors whose chosen child is at least seven times smaller,
injectivity and the total abundance outside the compulsory tree bound
their product of ratios. -/
theorem nondoubling_link_upper {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p ∈ tree, n.factorization p = 1) (B : Finset ℕ) (hB : B ⊆ outsideSimple n)
    (hchild : ∀ p ∈ B, ∃ q ∈ outsideSimple n, q ∣ p + 1 ∧ 7*q ≤ p) :
    (∏ p ∈ B, (1 + (p : ℚ)⁻¹)) ≤ 1 + 1 / 140000 := by
  classical
  choose f hf using fun p : {p // p ∈ B} => hchild p p.property
  let g (p : ℕ) := if hp : p ∈ B then f ⟨p, hp⟩ else 0
  have hmap (p) (hp : p ∈ B) : g p ∈ outsideSimple n ∧ g p ∣ p + 1 ∧ 7 * g p ≤ p := by
    simpa only [g, dif_pos hp] using hf ⟨p, hp⟩
  have hinj : Set.InjOn g (↑B : Set ℕ) := by
    intro p hp r hr heq
    exact distinct_donors_cannot_share hn (hmap p hp).1 (hB hp) (hB hr) (hmap p hp).2.1
      (heq ▸ (hmap r hr).2.1)
  have hsub : B.image g ⊆ outsideSimple n := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact (hmap p hp).1
  have hcompare : (∏ p ∈ B, (1 + (p : ℚ)⁻¹)) ≤
      ∏ q ∈ B.image g, (1 + (1/7 : ℚ) * (q : ℚ)⁻¹) := by
    rw [Finset.prod_image hinj]
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p hp
    have qpos : 0 < (g p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hmap p hp).1).1).1).pos
    have hrat : 7 * (g p : ℚ) ≤ p := by exact_mod_cast (hmap p hp).2.2
    have ppos : (0 : ℚ) < p := by linarith
    apply add_le_add_right
    calc
      (p : ℚ)⁻¹ ≤ (7 * (g p : ℚ))⁻¹ := inv_anti₀ (by positivity) hrat
      _ = (1/7 : ℚ) * (g p : ℚ)⁻¹ := by rw [mul_inv_rev]; ring
  have hclosure := prod_affine_le (B.image g) (fun q => (q : ℚ)⁻¹) (1/7)
    (by norm_num) (by norm_num) (fun q _ => by positivity)
  have hwhole := Finset.prod_le_prod_of_subset_of_one_le (f := fun q : ℕ => 1 + (q : ℚ)⁻¹) hsub
    (fun q _ => by positivity) (fun q _ _ => le_add_of_nonneg_right (by positivity))
  have hbig := outside_simple_upper hn hs
  linarith

end LeafResidual

namespace LeafResidual

def doublesFrom (n p : ℕ) : Prop := ∃ q ∈ outsideSimple n, p + 1 = 2*q
instance (n p : ℕ) : Decidable (doublesFrom n p) := by unfold doublesFrom; infer_instance

def doublingDonors (n : ℕ) := (otherSimple n).filter (doublesFrom n)

theorem two_doubling_links_of_mass {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (hfloor : ∀ q ∈ outsideSimple n, 49999 ≤ q)
    (hmass : 1 + 1 / 21200 < ∏ p ∈ otherSimple n, (1 + (p : ℚ)⁻¹))
    (hM : ∀ M ⊆ otherSimple n, (∀ p ∈ M, ∃ k : ℕ, p + 1 = 2^k) →
      (∏ p ∈ M, (1 + (p : ℚ)⁻¹)) ≤ 1 + 1 / 500000)
    (hT : ∀ T ⊆ otherSimple n, (∀ p ∈ T, ¬ ∃ k : ℕ, p + 1 = 2^k) →
      (∀ p ∈ T, ¬ ∃ q ∈ outsideSimple n, q ∣ p + 1) →
      (∏ p ∈ T, (1 + (p : ℚ)⁻¹)) ≤ 1 + 1 / 37000) :
    2 ≤ (doublingDonors n).card := by
  classical
  let F (p : ℕ) : ℚ := 1 + (p : ℚ)⁻¹
  let pure (p : ℕ) : Prop := ∃ k : ℕ, p + 1 = 2^k
  let link (p : ℕ) : Prop := ∃ q ∈ outsideSimple n, q ∣ p + 1
  let M := (otherSimple n).filter pure
  let I := (otherSimple n).filter fun p => ¬ pure p
  let C := I.filter link
  let T := I.filter fun p => ¬ link p
  let D := C.filter (doublesFrom n)
  let B := C.filter fun p => ¬ doublesFrom n p
  have hM' : (∏ p ∈ M, F p) ≤ 1 + 1 / 500000 :=
    hM M (Finset.filter_subset _ _) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have hT' : (∏ p ∈ T, F p) ≤ 1 + 1 / 37000 := by
    apply hT
    · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    · exact fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    · exact fun _ hp => (Finset.mem_filter.mp hp).2
  have hCsub : C ⊆ otherSimple n :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hBsub : B ⊆ outsideSimple n :=
    ((Finset.filter_subset _ _).trans hCsub).trans (Finset.filter_subset _ _)
  have data {p : ℕ} (hp : p ∈ outsideSimple n) : Odd p ∧ p % 3 = 1 := by
    obtain ⟨ho, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn,hpt⟩ := Finset.mem_sdiff.mp ho
    have hp2 : p ≠ 2 := fun h => hpt (Finset.mem_insert.mpr (Or.inl h))
    have hout : p ∉ tree := fun h => hpt (Finset.mem_insert.mpr (Or.inr h))
    exact ⟨(Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two hp2,
      outside_odd_source_mod_three hn hs hpn hout (by rw [he]; decide)⟩
  have hB' : (∏ p ∈ B, F p) ≤ 1 + 1 / 140000 := by
    apply nondoubling_link_upper hn hs B hBsub
    intro p hp
    obtain ⟨hc, hnot⟩ := Finset.mem_filter.mp hp
    obtain ⟨q, hq, hd⟩ := (Finset.mem_filter.mp hc).2
    have pd := data (hBsub hp)
    have qd := data hq
    exact ⟨q, hq, hd, large_coefficient pd.1 qd.1 pd.2 qd.2 hd (fun he => hnot ⟨q, hq, he⟩)⟩
  have hDsub : D ⊆ doublingDonors n := by
    intro p hp
    obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hCsub hp, hd⟩
  by_contra! hcount
  have hcard : D.card ≤ 1 := by
    have := Finset.card_le_card hDsub
    omega
  have hD' : (∏ p ∈ D, F p) ≤ 1 + 1 / 99997 := by
    calc
      (∏ p ∈ D, F p) ≤ ∏ _p ∈ D, (1 + 1/99997 : ℚ) := by
        apply Finset.prod_le_prod (fun p _ => by dsimp [F]; positivity)
        intro p hp
        obtain ⟨q,hq,he⟩ := (Finset.mem_filter.mp hp).2
        have hqmin := hfloor q hq
        have hpmin : 99997 ≤ p := by omega
        have h := inv_anti₀ (by norm_num : (0 : ℚ) < 99997) (by exact_mod_cast hpmin : (99997 : ℚ) ≤ p)
        simpa only [F, one_div] using add_le_add_right h 1
      _ = (1 + 1/99997 : ℚ)^D.card := by simp
      _ ≤ _ := by simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 1+1/99997) hcard
  have hbase := Finset.prod_filter_mul_prod_filter_not (otherSimple n) pure F
  have hint := Finset.prod_filter_mul_prod_filter_not I link F
  have hslow := Finset.prod_filter_mul_prod_filter_not C (doublesFrom n) F
  change (∏ p ∈ M, F p) * (∏ p ∈ I, F p) = _ at hbase
  change (∏ p ∈ C, F p) * (∏ p ∈ T, F p) = _ at hint
  change (∏ p ∈ D, F p) * (∏ p ∈ B, F p) = _ at hslow
  have pos (P : Finset ℕ) : 0 ≤ ∏ p ∈ P, F p := Finset.prod_nonneg fun p _ => by dsimp [F]; positivity
  have bound := mul_le_mul hM' (mul_le_mul (mul_le_mul hD' hB' (pos B) (by positivity)) hT'
    (pos T) (by positivity)) (mul_nonneg (mul_nonneg (pos D) (pos B)) (pos T)) (by positivity)
  change 1 + 1 / 21200 < ∏ p ∈ otherSimple n, F p at hmass
  rw [← hbase, ← hint, ← hslow] at hmass
  norm_num at bound
  linarith

end LeafResidual

namespace LeafResidual
open UnitaryParityBudget

theorem two_small_simple_impossible {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hep : n.factorization p = 1) (heq : n.factorization q = 1)
    (hpt : p ∉ tree) (hqt : q ∉ tree) (hne : p ≠ q)
    (hpbound : p ≤ 49999) (hqbound : q ≤ 25000) : False := by
  have hsub : insert p (insert q tree) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hp
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hq
    · exact Finsupp.mem_support_iff.mpr (by rw [hs _ ht]; decide)
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f := ratio n) hsub
    (fun r _ => by unfold ratio; positivity)
    (fun r _ _ => by unfold ratio; exact le_add_of_nonneg_right (by positivity))
  rw [ratio_product hn] at hprod
  rw [Finset.prod_insert (by simp [hne, hpt]), Finset.prod_insert hqt] at hprod
  have htree : (∏ r ∈ tree, ratio n r) = ∏ r ∈ tree, (1 + (r : ℚ)⁻¹) :=
    Finset.prod_congr rfl (fun r hr => by simp only [ratio, hs r hr, pow_one])
  rw [htree] at hprod
  have hplow : (1 + (49999 : ℚ)⁻¹) ≤ ratio n p := by
    simp only [ratio, hep, pow_one]
    exact add_le_add_right (inv_anti₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
      (by exact_mod_cast hpbound)) 1
  have hqlow : (1 + (25000 : ℚ)⁻¹) ≤ ratio n q := by
    simp only [ratio, heq, pow_one]
    exact add_le_add_right (inv_anti₀ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos)
      (by exact_mod_cast hqbound)) 1
  have htn : 0 ≤ ∏ r ∈ tree, (1 + (r : ℚ)⁻¹) := Finset.prod_nonneg (fun r _ => by positivity)
  have hle := (mul_le_mul hplow (mul_le_mul_of_nonneg_right hqlow htn)
    (mul_nonneg (by positivity) htn) (by unfold ratio; positivity)).trans hprod
  norm_num [tree, spent, leaves, Finset.prod_insert] at hle

theorem other_simple_nondyadic_floor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (hgap : ∀ q, q.Prime → q ∣ n → q < 20699 → q = 2 ∨ q ∈ tree)
    (hmin : ∀ q, q.Prime → q ≠ 2 → q ^ 2 ∣ n → 25000 ≤ q)
    (hp : p ∈ otherSimple n) (hnpow : ¬ ∃ h : ℕ, p + 1 = 2 ^ h) : 49999 ≤ p := by
  obtain ⟨hps, hnleaf⟩ := Finset.mem_filter.mp hp
  obtain ⟨hout, hep⟩ := Finset.mem_filter.mp hps
  obtain ⟨hpn, hpnot⟩ := Finset.mem_sdiff.mp hout
  have hp2 : p ≠ 2 := fun h => hpnot (Finset.mem_insert.mpr (Or.inl h))
  have hpt : p ∉ tree := fun h => hpnot (Finset.mem_insert.mpr (Or.inr h))
  have hprime := Nat.prime_of_mem_primeFactors hpn
  obtain ⟨u, hu, hfactor, hres, _⟩ := component_cofactor hn hs hgap hpn hp2 hpt
  simp only [hep, pow_one] at hfactor
  have hempty : leaves.filter (· ∣ p + 1) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    exact hnleaf ⟨l, (Finset.mem_filter.mp hl).1, (Finset.mem_filter.mp hl).2⟩
  rw [hempty, Finset.prod_empty, mul_one] at hfactor
  have hu1 : u ≠ 1 := by intro h; exact hnpow ⟨_, by simpa [h] using hfactor⟩
  obtain ⟨q, hqprime, hqu⟩ := Nat.exists_prime_and_dvd hu1
  obtain ⟨hq2, hqt, _⟩ := hres q hqprime hqu
  have hqp : q ∣ p + 1 := hqu.trans (hfactor ▸ dvd_mul_left _ _)
  have hcomponent : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [hep, pow_one, Nat.add_comm] using
      (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hpn)
  have hqn : q ∣ n := (hqprime.dvd_mul.mp (hqp.trans hcomponent)).resolve_left
    (fun hd => hq2 ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp hd))
  have hq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, hqn, hn.2.ne'⟩
  have hneq : p ≠ q := by
    intro he
    subst q
    have : p ∣ 1 := by simpa using (Nat.dvd_add_iff_right (dvd_refl p)).mpr hqp
    exact hprime.not_dvd_one this
  have htwo : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hp2
    omega
  have htwodvd : 2 * q ∣ p + 1 :=
    (hqprime.odd_of_ne_two hq2).coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hqp
  have htwobound := Nat.le_of_dvd (by omega : 0 < p + 1) htwodvd
  by_contra! hsmall
  have hqlow : q < 25000 := by omega
  have heq : n.factorization q = 1 := by
    have hpos := hqprime.factorization_pos_of_dvd hn.2.ne' hqn
    by_contra hne
    have hsq := (hqprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization q)
    have := hmin q hqprime hq2 hsq
    omega
  exact two_small_simple_impossible hn hs hpn hq hep heq hpt hqt hneq (by omega) (by omega)

end LeafResidual

namespace LeafResidual

/-- A nondirect simple component with no outside simple child has all
of its odd prime divisors in the repeated-prime support. -/
theorem other_simple_no_simple_child {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (S : Finset ℕ) (hS : ∀ q, q.Prime → q ≠ 2 → q ^ 2 ∣ n → q ∈ S)
    (hp : p ∈ otherSimple n)
    (hno : ¬ ∃ q ∈ outsideSimple n, q ∣ p + 1) :
    ∀ q, q.Prime → q ≠ 2 → q ∣ p + 1 → q ∈ S := by
  obtain ⟨hps, hnleaf⟩ := Finset.mem_filter.mp hp
  obtain ⟨hout, hep⟩ := Finset.mem_filter.mp hps
  obtain ⟨hpn, hpnot⟩ := Finset.mem_sdiff.mp hout
  have hpt : p ∉ tree := fun h => hpnot (Finset.mem_insert.mpr (Or.inr h))
  have hcomponent : p + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [hep, pow_one, Nat.add_comm] using
      (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hpn)
  intro q hqprime hq2 hd
  have hqn : q ∣ n := (hqprime.dvd_mul.mp (hd.trans hcomponent)).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hqprime Nat.prime_two).mp h))
  have hq : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, hqn, hn.2.ne'⟩
  have hqt : q ∉ tree := by
    intro ht
    rcases Finset.mem_union.mp ht with hsp | hl
    · exact excludes_spent hn hs hpn hpt hsp (by simpa only [hep, pow_one] using hd)
    · exact hnleaf ⟨q, hl, hd⟩
  have hqout : q ∈ outside n := Finset.mem_sdiff.mpr ⟨hq, by simp [hq2, hqt]⟩
  have hne : n.factorization q ≠ 1 := by
    intro h
    exact hno ⟨q, Finset.mem_filter.mpr ⟨hqout, h⟩, hd⟩
  have hpos := hqprime.factorization_pos_of_dvd hn.2.ne' hqn
  exact hS q hqprime hq2
    ((hqprime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega))

private theorem mersenne_small : ∀ h : Fin 16,
    20699 ≤ 2^h.val - 1 →
    7 ∣ 2^h.val - 1 ∧ 7 ≠ 2^h.val - 1 := by decide +kernel

theorem mersenne_floor {p : ℕ} (hp : p.Prime) (hmin : 20699 ≤ p)
    (hpow : ∃ h : ℕ, p + 1 = 2^h) : 49999 ≤ p := by
  obtain ⟨h, he⟩ := hpow
  by_contra! hlt
  have hh : h < 16 := by
    by_contra! hh
    have hpowle : 2^16 ≤ 2^h := Nat.pow_le_pow_right (by decide) hh
    norm_num at hpowle
    omega
  have heq : 2^h - 1 = p := by omega
  obtain ⟨hd, hne⟩ := mersenne_small ⟨h, hh⟩ (by simpa only [heq] using hmin)
  simp only [heq] at hd hne
  exact (hp.eq_one_or_self_of_dvd 7 hd).elim (by decide) hne

/-- Every simple prime outside the compulsory tree lies above the same
floor, using the supplied direct-donor estimate. -/
theorem outside_simple_floor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ t ∈ tree, n.factorization t = 1)
    (hgap : ∀ q, q.Prime → q ∣ n → q < 20699 → q = 2 ∨ q ∈ tree)
    (hmin : ∀ q, q.Prime → q ≠ 2 → q ^ 2 ∣ n → 25000 ≤ q)
    (hdirect : ∀ q ∈ direct n, 4000000 ≤ q)
    (hp : p ∈ outsideSimple n) : 49999 ≤ p := by
  by_cases hleaf : hitsLeaf p
  · have := hdirect p (Finset.mem_filter.mpr ⟨hp, hleaf⟩)
    omega
  have hother : p ∈ otherSimple n := Finset.mem_filter.mpr ⟨hp, hleaf⟩
  by_cases hpow : ∃ h : ℕ, p + 1 = 2^h
  · obtain ⟨hout, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hpf⟩ := Finset.mem_sdiff.mp hout
    have hprime := Nat.prime_of_mem_primeFactors hpn
    apply mersenne_floor hprime ?_ hpow
    by_contra! hsmall
    rcases hgap p hprime (Nat.dvd_of_mem_primeFactors hpn) hsmall with h | h
    · exact hpf (Finset.mem_insert.mpr (Or.inl h))
    · exact hpf (Finset.mem_insert.mpr (Or.inr h))
  · exact other_simple_nondyadic_floor hn hs hgap hmin hother hpow

end LeafResidual

/- A specialization of the registered Mersenne weight bound by @sanchan, PR #24201.
https://github.com/lefttosolve2/open-math-agents/pull/24201
The small-prime classification and tail estimate are reused without modification. -/
namespace LeafResidual

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18

theorem mersenne_residual_product_bound (S : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (hpower : ∀ p ∈ S, ∃ k : ℕ, p + 1 = 2 ^ k)
    (hlarge : ∀ p ∈ S, 20699 ≤ p)
    (hno131 : 131071 ∉ S) :
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) ≤ 1 + 1 / 500000 := by
  let β : ℕ → ℚ := fun q => if 20699 ≤ q ∧ q ≠ 131071 then 1 + 1 / (q : ℚ) else 1
  have hb (q : ℕ) (hq : q ∈ S) : β q = 1 + 1 / (q : ℚ) := by
    have hne : q ≠ 131071 := by rintro rfl; exact hno131 hq
    exact if_pos (And.intro (hlarge q hq) hne)
  have hβ : ∀ q ∈ S, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := by
    intro q hq
    rw [hb q hq]
    have hqbound : (20699 : ℚ) ≤ q := by exact_mod_cast hlarge q hq
    have hqpos : (0 : ℚ) < q := by linarith
    constructor
    · positivity
    · rw [le_div_iff₀ (by linarith)]
      have hinv : (1 / (q : ℚ)) * q = 1 := div_mul_cancel₀ 1 (ne_of_gt hqpos)
      have hnonneg : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      nlinarith
  have hM := mersenne_bound19 β S hprime hpower hβ
    (by norm_num [β]) (by norm_num [β]) (by norm_num [β]) (by norm_num [β])
  calc
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) = ∏ p ∈ S, β p :=
      Finset.prod_congr rfl (fun p hp => (hb p hp).symm)
    _ ≤ (β 3 * β 7 * β 31 * β 127) *
        (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := hM
    _ ≤ 1 + 1 / 500000 := by norm_num [β]

end LeafResidual

namespace LeafResidual

/-- Actual terminal ratios have at most half the first-order excess of the
descendant-paying weight used in the registered `nleaf3` theorem. -/
theorem actual_ratio_sq_le_weight {p : ℕ} (hp : 2 ≤ p) :
    (1 + 1 / (p : ℚ)) ^ 2 ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hpq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by linarith
  have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hid : ((p : ℚ) + 1) / ((p : ℚ) - 1) - (1 + 1 / (p : ℚ)) ^ 2 =
      ((p : ℚ) + 1) / (((p : ℚ) - 1) * (p : ℚ)^2) := by
    field_simp
    ring
  have hnonneg : (0 : ℚ) ≤ ((p : ℚ) + 1) / (((p : ℚ) - 1) * (p : ℚ)^2) :=
    div_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _))
  linarith

/-- Only the ratios of these terminal vertices are included, not their
descendants. The non-Mersenne and S-smooth hypotheses are explicit. -/
theorem terminal_actual_bound (S L : Finset ℕ)
    (hS : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hthin : (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ 5001 / 5000)
    (hmin : ∀ p ∈ L, 2 ≤ p)
    (hL : ∀ p ∈ L, 2 ∣ p + 1 ∧ (p + 1) % 3 = 2 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q ∈ S) :
    (∏ p ∈ L, (1 + 1 / (p : ℚ))) ≤ 1 + 1 / 37000 := by
  have hw :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11.nleaf3
      (fun z hz => ⟨(hS z hz).1, by have := (hS z hz).2; omega⟩)
      (4 / 3 * (75000 / 74996) * (1 / 24999) : ℚ) (by norm_num)
      (fun U hU =>
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.Erdos1052C18.sumD_thin25
          hS hthin U hU) L hL
  have hsquare : (∏ p ∈ L, (1 + 1 / (p : ℚ))) ^ 2 ≤
      ∏ p ∈ L, (((p : ℚ) + 1) / ((p : ℚ) - 1)) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_le_prod (fun _ _ => sq_nonneg _)
      (fun p hp => actual_ratio_sq_le_weight (hmin p hp))
  have hnum : (1 : ℚ) /
      (1 - (4 / 3 * (75000 / 74996) * (1 / 24999))) ≤ (1 + 1 / 37000)^2 := by norm_num
  have hsq := hsquare.trans (hw.trans hnum)
  have hpos : (0 : ℚ) ≤ ∏ p ∈ L, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  nlinarith

/-- A physical-set interface: each terminal is an odd prime, one modulo three,
is non-Mersenne, and all its odd successor divisors belong to S. -/
theorem terminal_prime_actual_bound (S L : Finset ℕ)
    (hS : ∀ z ∈ S, z.Prime ∧ 25000 ≤ z)
    (hthin : (∏ z ∈ S, (1 + 5 / (z : ℚ))) ≤ 5001 / 5000)
    (hL : ∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ p % 3 = 1 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q ∈ S) :
    (∏ p ∈ L, (1 + 1 / (p : ℚ))) ≤ 1 + 1 / 37000 := by
  apply terminal_actual_bound S L hS hthin (fun p hp => (hL p hp).1.two_le)
  intro p hp
  obtain ⟨hpp, hp2, hp3, hnm, hdiv⟩ := hL p hp
  have ho := Nat.odd_iff.mp (hpp.odd_of_ne_two hp2)
  exact ⟨by omega, by omega, hnm, hdiv⟩

end LeafResidual

namespace LeafResidual

/-- There must be at least two distinct simple component primes outside the
compulsory tree whose component is exactly twice another outside simple prime. -/
theorem required_doubling_links {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 25000 ≤ p)
    (hbudget : (∏ p ∈ S, (1 + 5 / (p : ℚ))) ≤ 5001 / 5000)
    (hdiv : ∀ p ∈ tree, p ∣ n)
    (h63 : ¬ 63463 ^ 2 ∣ n) (h131 : ¬ 131071 ^ 2 ∣ n)
    (hgap : ∀ q, q.Prime → q ∣ n → q < 20699 → q = 2 ∨ q ∈ tree)
    (ha : 48 ≤ padicValNat 2 n) (hev : 4 ∣ padicValNat 2 n) :
    2 ≤ (doublingDonors n).card := by
  have hmin' (p : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (hd : p^2 ∣ n) :=
    hmin p ((hS p).mpr ⟨pp,p2,hd⟩)
  have hs := simple_tree_of_kernel_gap hn hdiv hmin' h63 h131
  have fmin := fun q (hq : q ∈ outsideSimple n) =>
    outside_simple_floor hn hs hgap hmin' (fun _ hp => direct_donor_floor hn hs hgap hp) hq
  have data {p : ℕ} (hp : p ∈ otherSimple n) :
      p.Prime ∧ p ≠ 2 ∧ p ∉ tree ∧ p % 3 = 1 ∧ 20699 ≤ p := by
    have hsa := (Finset.mem_filter.mp hp).1
    obtain ⟨ho, he⟩ := Finset.mem_filter.mp hsa
    obtain ⟨hpn,hpt⟩ := Finset.mem_sdiff.mp ho
    have hp2 : p ≠ 2 := fun h => hpt (Finset.mem_insert.mpr (Or.inl h))
    have hout : p ∉ tree := fun h => hpt (Finset.mem_insert.mpr (Or.inr h))
    have hbig := fmin p hsa
    exact ⟨Nat.prime_of_mem_primeFactors hpn, hp2, hout,
      outside_odd_source_mod_three hn hs hpn hout (by rw [he]; decide), by omega⟩
  apply two_doubling_links_of_mass hn hs fmin
    (necessary_other_simple_mass hn S hS hmin hbudget hdiv h63 h131 hgap ha hev)
  · intro M hsub hpow
    have hno : 131071 ∉ M := fun hp =>
      (data (hsub hp)).2.2.1 (by decide : 131071 ∈ tree)
    simpa only [one_div] using mersenne_residual_product_bound M
      (fun _ hp => (data (hsub hp)).1) hpow (fun _ hp => (data (hsub hp)).2.2.2.2) hno
  · intro T hsub hnp hnc
    have hterminal (p : ℕ) (hp : p ∈ T) :
        p.Prime ∧ p ≠ 2 ∧ p % 3 = 1 ∧ (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
          ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q ∈ S := by
      obtain ⟨pp,p2,_,pm,_⟩ := data (hsub hp)
      have hnd : (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 := by
        intro h
        have hde := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
        change 2^(p+1).factorization 2 * ((p+1) / 2^(p+1).factorization 2) = p+1 at hde
        rw [h, mul_one] at hde
        exact hnp p hp ⟨_,hde.symm⟩
      exact ⟨pp,p2,pm,hnd,other_simple_no_simple_child hn hs S (fun q hq hq2 hd => (hS q).mpr ⟨hq,hq2,hd⟩) (hsub hp) (hnc p hp)⟩
    simpa only [one_div] using terminal_prime_actual_bound S T
      (fun z hz => ⟨((hS z).mp hz).1,hmin z hz⟩) hbudget hterminal

end LeafResidual

namespace LeafResidual

/-- Two distinct exact doubling edges either meet in a length-two chain,
or a chain does not exist and two of the edges have disjoint endpoints. -/
theorem double_edges_split (E : Finset (ℕ × ℕ))
    (hfloor : ∀ e ∈ E, 49999 ≤ e.2)
    (hedge : ∀ e ∈ E, e.1 + 1 = 2 * e.2)
    (hcard : 2 ≤ E.card) :
    (∃ a b c : ℕ, (a,b) ∈ E ∧ (b,c) ∈ E ∧
      49999 ≤ c ∧ c < b ∧ b < a ∧ a + 3 = 4 * c) ∨
    ((∀ a b c : ℕ, (a,b) ∈ E → (b,c) ∈ E → False) ∧
      ∃ a b c d : ℕ, (a,b) ∈ E ∧ (c,d) ∈ E ∧
        Disjoint ({a,b} : Finset ℕ) {c,d} ∧ 49999 ≤ b ∧ 49999 ≤ d) := by
  classical
  by_cases hchain : ∃ a b c : ℕ, (a,b) ∈ E ∧ (b,c) ∈ E
  · obtain ⟨a,b,c,hab,hbc⟩ := hchain
    have h1 := hedge (a,b) hab
    have h2 := hedge (b,c) hbc
    have hlow := hfloor (b,c) hbc
    exact Or.inl ⟨a,b,c,hab,hbc,hlow,by dsimp at *; omega,by dsimp at *; omega,
      by dsimp at *; omega⟩
  have hno : ∀ a b c : ℕ, (a,b) ∈ E → (b,c) ∈ E → False := by
    intro a b c hab hbc
    exact hchain ⟨a,b,c,hab,hbc⟩
  obtain ⟨⟨a,b⟩,hab,⟨c,d⟩,hcd,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < E.card)
  have h1 := hedge (a,b) hab
  have h2 := hedge (c,d) hcd
  dsimp only at h1 h2
  have hac : a ≠ c := by
    intro h
    apply hne
    apply Prod.ext h
    omega
  have hbd : b ≠ d := by
    intro h
    apply hne
    apply Prod.ext _ h
    omega
  have had : a ≠ d := by
    intro h
    exact hno c a b (by simpa only [h] using hcd) hab
  have hbc : b ≠ c := by
    intro h
    exact hno a b d hab (by simpa only [h] using hcd)
  exact Or.inr ⟨hno,a,b,c,d,hab,hcd,by simp [Finset.disjoint_left,hac,had,hbc,hbd],
    hfloor (a,b) hab,hfloor (c,d) hcd⟩

end LeafResidual

namespace LeafResidual

/-- The two pairs form a three-prime chain or have disjoint endpoints. -/
theorem required_chain_or_disjoint : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ p ∈ S, 25000 ≤ p) →
      (∏ p ∈ S, (1 + 5 / (p : ℚ))) ≤ 5001 / 5000 →
      (∀ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ), p ∣ n) →
      ¬ 63463 ^ 2 ∣ n → ¬ 131071 ^ 2 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 20699 → q = 2 ∨ q ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) →
      48 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
      (∃ r q p : ℕ,
      (r.Prime ∧ n.factorization r = 1 ∧ 49999 ≤ r ∧ r ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      (q.Prime ∧ n.factorization q = 1 ∧ 49999 ≤ q ∧ q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      (p.Prime ∧ n.factorization p = 1 ∧ 49999 ≤ p ∧ p ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      q + 1 = 2 * r ∧ p + 1 = 2 * q) ∨ (∃ r q s t : ℕ,
      (r.Prime ∧ n.factorization r = 1 ∧ 49999 ≤ r ∧ r ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      (q.Prime ∧ n.factorization q = 1 ∧ 49999 ≤ q ∧ q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      (s.Prime ∧ n.factorization s = 1 ∧ 49999 ≤ s ∧ s ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      (t.Prime ∧ n.factorization t = 1 ∧ 49999 ≤ t ∧ t ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 7933, 63463, 131071} : Finset ℕ)) ∧
      q + 1 = 2 * r ∧ t + 1 = 2 * s ∧ Disjoint ({r, q} : Finset ℕ) {s, t}) := by
  intro n hn S hS hmin hbud hdiv h63 h131 hgap ha hev
  let K : Finset ℕ := {3,5,7,19,31,223,607,3967,7933,63463,131071}
  have ht : tree = K := by decide
  have hd : ∀ p ∈ tree, p ∣ n := fun p hp => hdiv p (show p ∈ K by rw [← ht]; exact hp)
  have hg : ∀ q, q.Prime → q ∣ n → q < 20699 → q = 2 ∨ q ∈ tree := by simpa only [ht] using hgap
  have hcount := required_doubling_links hn S hS hmin hbud hd h63 h131 hg ha hev
  have hmin' (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hd' : q ^ 2 ∣ n) :=
    hmin q ((hS q).mpr ⟨hq,hq2,hd'⟩)
  have hs := simple_tree_of_kernel_gap hn hd hmin' h63 h131
  have hfloor (p : ℕ) (hp : p ∈ outsideSimple n) := outside_simple_floor hn hs hg hmin'
    (fun _ h => direct_donor_floor hn hs hg h) hp
  let g (p : ℕ) : ℕ × ℕ := (p,(p+1)/2)
  let E := (doublingDonors n).image g
  have card : 2 ≤ E.card := by
    have hi : Function.Injective g := fun _ _ h => congrArg Prod.fst h
    simpa only [E, Finset.card_image_of_injective _ hi] using hcount
  have ends (e : ℕ × ℕ) (he : e ∈ E) :
      e.1 ∈ outsideSimple n ∧ e.2 ∈ outsideSimple n ∧ e.1 + 1 = 2*e.2 := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨ho, q, hq, h⟩ := Finset.mem_filter.mp hp
    have heq : (p+1)/2 = q := by omega
    exact ⟨(Finset.mem_filter.mp ho).1, by change (p+1)/2 ∈ outsideSimple n; rw [heq]; exact hq, by dsimp [g]; omega⟩
  have fixed (p : ℕ) (hp : p ∈ outsideSimple n) :
      p.Prime ∧ n.factorization p = 1 ∧ 49999 ≤ p ∧ p ∉ K := by
    obtain ⟨ho, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpn, hpt⟩ := Finset.mem_sdiff.mp ho
    exact ⟨Nat.prime_of_mem_primeFactors hpn, he, hfloor p hp,
      fun h => hpt (Finset.mem_insert_of_mem (show p ∈ tree by rw [ht]; exact h))⟩
  rcases double_edges_split E (fun e h => hfloor _ (ends e h).2.1)
      (fun e h => (ends e h).2.2) card with chain | noChain
  · obtain ⟨p,q,r,hpq,hqr,_⟩ := chain
    obtain ⟨hp,hq,ep⟩ := ends _ hpq
    obtain ⟨_,hr,eq⟩ := ends _ hqr
    exact Or.inl ⟨r,q,p,fixed _ hr,fixed _ hq,fixed _ hp,eq,ep⟩
  · obtain ⟨_, q,r,t,s,hqr,hts,hdis,_⟩ := noChain
    obtain ⟨hq,hr,eq⟩ := ends _ hqr
    obtain ⟨ht',hs',et⟩ := ends _ hts
    exact Or.inr ⟨r,q,s,t,fixed _ hr,fixed _ hq,fixed _ hs',fixed _ ht',eq,et,
      by simpa only [Finset.pair_comm r q, Finset.pair_comm s t] using hdis⟩

end LeafResidual
