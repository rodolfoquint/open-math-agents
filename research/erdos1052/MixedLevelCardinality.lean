import MarkedSeedLevels

/-!
Mixed-level cardinal accounting, using the exact-order mechanism of @Denyven
(PR #45717) and the physical repetition lemmas of @Arokip (note #226287).
`MarkedSeedLevels` is reused from immutable publication
52402a138806a80f0037846f4a63d7a70ff2f3ee. A repeated prime is counted at most
once because attained orders are distinct. Each marked occupied level consumes
one additional repeated prime. No assertion that every level is occupied is made.
-/

namespace Erdos1052HigherLayers
open Finset

/-- Distinct attained orders make the entire prime-factor levels disjoint. -/
theorem attained_levels_pairwise_disjoint {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (p t : ι → ℕ)
    (hp : ∀ i ∈ I, (p i).Prime) (hp3 : ∀ i ∈ I, p i % 3 = 1)
    (hinj : Set.InjOn (fun i => p i ^ (t i + 1)) (I : Set ι))
    (hatt : ∀ i ∈ I, p i ^ (t i + 1) ∣ padicValNat 2 n) :
    (I : Set ι).PairwiseDisjoint (fun i => (level (p i) (t i)).primeFactors) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro q hqi hqj
  have hoi := (DenyvenLayerOrder.layer_prime hn ha (hp i hi) (hp3 i hi)
    (hatt i hi) hqi).2.2.2
  have hoj := (DenyvenLayerOrder.layer_prime hn ha (hp j hj) (hp3 j hj)
    (hatt j hj) hqj).2.2.2
  exact hij (hinj hi hj (hoi.symm.trans hoj))

/-- General finite-set accounting; the ambient set need not be repeated support. -/
theorem sum_inter_card_le_of_disjoint {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I : Finset ι) (S : Finset α) (L : ι → Finset α)
    (hdisj : (I : Set ι).PairwiseDisjoint L) :
    (∑ i ∈ I, (S ∩ L i).card) ≤ S.card := by
  have hd : (I : Set ι).PairwiseDisjoint (fun i => S ∩ L i) := by
    intro i hi j hj hij
    exact (hdisj hi hj hij).mono inter_subset_right inter_subset_right
  rw [← card_biUnion hd]
  apply card_le_card
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  exact (mem_inter.mp hxi).1

theorem sum_repeated_level_card_le {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {n : ℕ} (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (p t : ι → ℕ)
    (hp : ∀ i ∈ I, (p i).Prime) (hp3 : ∀ i ∈ I, p i % 3 = 1)
    (hinj : Set.InjOn (fun i => p i ^ (t i + 1)) (I : Set ι))
    (hatt : ∀ i ∈ I, p i ^ (t i + 1) ∣ padicValNat 2 n) :
    (∑ i ∈ I, (S ∩ (level (p i) (t i)).primeFactors).card) ≤ S.card := by
  exact sum_inter_card_le_of_disjoint I S _
    (attained_levels_pairwise_disjoint I hn ha p t hp hp3 hinj hatt)

/-- Occupied levels contribute one; each marked level contributes one extra. -/
theorem occupied_add_marked_card_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (I M : Finset ι) (S : Finset α) (L : ι → Finset α) (hM : M ⊆ I)
    (hdisj : (I : Set ι).PairwiseDisjoint L)
    (hmark : ∀ i ∈ M, 2 ≤ (S ∩ L i).card) :
    (I.filter (fun i => (S ∩ L i).Nonempty)).card + M.card ≤ S.card := by
  have hcount : (I.filter (fun i => (S ∩ L i).Nonempty)).card + M.card ≤
      ∑ i ∈ I, (S ∩ L i).card := by
    calc
      _ = (∑ i ∈ I, if (S ∩ L i).Nonempty then 1 else 0) +
          (∑ i ∈ I, if i ∈ M then 1 else 0) := by
            rw [← card_eq_sum_ite hM]
            simp
      _ = ∑ i ∈ I, ((if (S ∩ L i).Nonempty then 1 else 0) +
          (if i ∈ M then 1 else 0)) := (sum_add_distrib).symm
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        by_cases hm : i ∈ M
        · have hh := hmark i hm
          have ho : (S ∩ L i).Nonempty := card_pos.mp (by omega)
          simp [hm, ho, hh]
        · by_cases ho : (S ∩ L i).Nonempty
          · simp [hm, ho]
          · simp [hm, ho]
  exact hcount.trans (sum_inter_card_le_of_disjoint I S L hdisj)

theorem repeated_of_level_mod_three {n p t q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hp : p.Prime) (hp3 : p % 3 = 1) (hatt : p ^ (t+1) ∣ padicValNat 2 n)
    (hq : q ∈ (level p t).primeFactors) (hmod : q % 3 = 2) : q ∈ S := by
  obtain ⟨_, hroot, hprime, _⟩ := DenyvenLayerOrder.layer_prime hn ha hp hp3 hatt hq
  have h2 : q ≠ 2 := by
    obtain h | h := DenyvenLayerOrder.odd_seed_residues (Nat.prime_of_mem_primeFactors hroot)
      ha (Nat.dvd_of_mem_primeFactors hroot) <;> omega
  exact repeated_of_mod_three hn hS h3 ha hprime h2 hmod

theorem marked_level_inter_card_ge_two {n p t : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hp : p.Prime) (hp3 : p % 3 = 1) (hatt : p ^ (t+1) ∣ padicValNat 2 n)
    (hmark : ∃ r ∈ (level p t).primeFactors,
      r % 3 = 2 ∧ Odd ((level p t).factorization r)) :
    2 ≤ (S ∩ (level p t).primeFactors).card := by
  obtain ⟨r, hr, hrmod, hodd⟩ := hmark
  obtain ⟨s, hs, hne, hsmod⟩ := second_prime_of_odd_valuation (level_mod_three hp hp3 t)
    (Nat.prime_of_mem_primeFactors hr) hrmod hodd
  have hrS := repeated_of_level_mod_three hn hS h3 ha hp hp3 hatt hr hrmod
  have hsS := repeated_of_level_mod_three hn hS h3 ha hp hp3 hatt hs hsmod
  have hsub : {r, s} ⊆ S ∩ (level p t).primeFactors := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact mem_inter.mpr ⟨hrS, hr⟩
    · exact mem_inter.mpr ⟨hsS, hs⟩
  have hh := card_le_card hsub
  simpa [hne, hne.symm] using hh

theorem mixed_marked_level_card_le {ι : Type*} [DecidableEq ι]
    (I M : Finset ι) {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (p t : ι → ℕ) (hp : ∀ i ∈ I, (p i).Prime) (hp3 : ∀ i ∈ I, p i % 3 = 1)
    (hinj : Set.InjOn (fun i => p i ^ (t i + 1)) (I : Set ι))
    (hatt : ∀ i ∈ I, p i ^ (t i + 1) ∣ padicValNat 2 n)
    (hM : M ⊆ I)
    (hmark : ∀ i ∈ M, ∃ r ∈ (level (p i) (t i)).primeFactors,
      r % 3 = 2 ∧ Odd ((level (p i) (t i)).factorization r)) :
    (I.filter (fun i => (S ∩ (level (p i) (t i)).primeFactors).Nonempty)).card +
      M.card ≤ S.card := by
  apply occupied_add_marked_card_le I M S _ hM
    (attained_levels_pairwise_disjoint I hn ha p t hp hp3 hinj hatt)
  intro i hi
  exact marked_level_inter_card_ge_two hn hS h3 ha (hp i (hM hi)) (hp3 i (hM hi))
    (hatt i (hM hi)) (hmark i hi)

theorem occupied_and_marked_levels_card_le {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (p t : ι → ℕ) (hp : ∀ i ∈ I, (p i).Prime) (hp3 : ∀ i ∈ I, p i % 3 = 1)
    (hinj : Set.InjOn (fun i => p i ^ (t i + 1)) (I : Set ι))
    (hatt : ∀ i ∈ I, p i ^ (t i + 1) ∣ padicValNat 2 n) :
    (I.filter (fun i => (S ∩ (level (p i) (t i)).primeFactors).Nonempty)).card +
      (I.filter (fun i => ((level (p i) (t i)).primeFactors.filter
        (fun r => r % 3 = 2 ∧ (level (p i) (t i)).factorization r % 2 = 1)).Nonempty)).card
      ≤ S.card := by
  apply mixed_marked_level_card_le I _ hn hS h3 ha p t hp hp3 hinj hatt (filter_subset _ _)
  intro i hi
  obtain ⟨r, hr⟩ := (mem_filter.mp hi).2
  obtain ⟨hrmem, hrmod, hodd⟩ := mem_filter.mp hr
  exact ⟨r, hrmem, hrmod, Nat.odd_iff.mpr hodd⟩

end Erdos1052HigherLayers
