import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# Valuation capacity for distinct connected seed-layer primes

The first registered unitary-perfect product identity is by @adammcarter.
The private component-budget proof is reused from our previously published
ComponentBudgets.odd_charge_le. The new finite assignment argument charges
repeated seed witnesses to the seed itself, and distinct simple witnesses to
their own successor components. Thus no additional |S| term is needed.

This complements @Denyven's exact order-layer lemmas in PR45717 and notes
220998/221986, and @Arokip's concrete multi-prime certificate in note226317.
It bounds connected layers by total repeated multiplicity, not by the number
of distinct repeated primes. It does not establish the open uniform bound.
-/

namespace UnitaryLayerCapacity
open scoped BigOperators

private theorem odd_charge_le {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (P : Finset ℕ) (hP : P ⊆ n.primeFactors)
    (charge : ℕ → ℕ) (hcert : ∀ p ∈ P, q^charge p ∣ p^n.factorization p + 1) :
    ∑ p ∈ P, charge p ≤ n.factorization q := by
  have hdvd : q ^ (∑ p ∈ P, charge p) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.prod_pow_eq_pow_sum]
    apply (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)).trans
      (Finset.prod_dvd_prod_of_subset P n.primeFactors _ hP)
    simpa only [Nat.add_comm] using hcert p hp
  have h := (hq.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hdvd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply] at h
  simpa [Ne.symm hq2,hq2] using h

/-- The seed consumes capacity before any distinct simple suppliers are counted. -/
theorem seed_source_capacity {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (h2 : 2 ∈ n.primeFactors)
    (R : Finset ℕ) (hR : R ⊆ n.primeFactors.erase 2)
    (hsimple : ∀ r ∈ R, n.factorization r = 1)
    (hfeed : ∀ r ∈ R, q ∣ r+1) :
    (2^n.factorization 2+1).factorization q + R.card ≤ n.factorization q := by
  classical
  let c := fun r => if r = 2 then (2^n.factorization 2+1).factorization q else 1
  have hnot : 2 ∉ R := fun h => (Finset.mem_erase.mp (hR h)).1 rfl
  have hsub : insert 2 R ⊆ n.primeFactors := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact h2
    · exact (Finset.mem_erase.mp (hR hr)).2
  have hc := odd_charge_le hn hq hq2 (insert 2 R) hsub c (by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · simpa only [c, if_pos rfl] using
        (hq.pow_dvd_iff_le_factorization (by positivity : 2^n.factorization 2+1 ≠ 0)).mpr le_rfl
    · have hr2 := (Finset.mem_erase.mp (hR hr)).1
      simpa only [c, if_neg hr2, pow_one, hsimple r hr] using hfeed r hr)
  have hsum : ∑ r ∈ R, c r = R.card := by
    calc
      (∑ r ∈ R, c r) = ∑ r ∈ R, 1 := by
        apply Finset.sum_congr rfl
        intro r hr
        exact if_neg (Finset.mem_erase.mp (hR hr)).1
      _ = R.card := by simp
  rw [Finset.sum_insert hnot, hsum] at hc
  simpa only [c, if_pos rfl] using hc

/-- An assignment to odd receivers retains all seed valuation already consumed. -/
theorem assigned_seed_capacity {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (R S : Finset ℕ) (f : ℕ → ℕ)
    (hR : R ⊆ n.primeFactors.erase 2)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (hsimple : ∀ r ∈ R, n.factorization r = 1)
    (hmap : ∀ r ∈ R, f r ∈ S) (hfeed : ∀ r ∈ R, f r ∣ r+1) :
    R.card + (∑ q ∈ S, (2^n.factorization 2+1).factorization q) ≤
      ∑ q ∈ S, n.factorization q := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  calc
    R.card + (∑ q ∈ S, (2^n.factorization 2+1).factorization q) =
        ∑ q ∈ S, ((2^n.factorization 2+1).factorization q +
          (R.filter (fun r => f r = q)).card) := by
      rw [Finset.sum_add_distrib, ← hcard, Nat.add_comm]
    _ ≤ ∑ q ∈ S, n.factorization q := by
      apply Finset.sum_le_sum
      intro q hq
      apply seed_source_capacity hn (hS q hq).1 (hS q hq).2 h2 _
        (fun r hr => hR (Finset.mem_filter.mp hr).1)
        (fun r hr => hsimple r (Finset.mem_filter.mp hr).1)
      intro r hr
      obtain ⟨hr, heq⟩ := Finset.mem_filter.mp hr
      simpa only [heq] using hfeed r hr

/-- Each distinct connected seed witness spends at least one unit of repeated multiplicity. -/
theorem connected_seed_count_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (R S : Finset ℕ)
    (hR : R ⊆ n.primeFactors.erase 2)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (hseed : ∀ r ∈ R, r ∣ 2^n.factorization 2+1)
    (hconnect : ∀ r ∈ R, r ∉ S → n.factorization r = 1 ∧ ∃ q ∈ S, q ∣ r+1) :
    R.card ≤ ∑ q ∈ S, n.factorization q := by
  classical
  have hh : ∀ r ∈ R \ S, ∃ q ∈ S, q ∣ r+1 := by
    intro r hr
    exact (hconnect r (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).2
  choose f hf using hh
  let g : ℕ → ℕ := fun r => if h : r ∈ R \ S then f r h else 0
  have hc := assigned_seed_capacity hn h2 (R \ S) S g
    (fun r hr => hR (Finset.mem_sdiff.mp hr).1) hS
    (fun r hr => (hconnect r (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2).1)
    (fun r hr => by simpa only [g, dif_pos hr] using (hf r hr).1)
    (fun r hr => by simpa only [g, dif_pos hr] using (hf r hr).2)
  have hd : (R ∩ S).card ≤ ∑ q ∈ S, (2^n.factorization 2+1).factorization q := by
    exact calc
      (R ∩ S).card = ∑ q ∈ R ∩ S, 1 := by simp
      _ ≤ ∑ q ∈ R ∩ S, (2^n.factorization 2+1).factorization q := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hr, hs⟩ := Finset.mem_inter.mp hq
        exact (hS q hs).1.factorization_pos_of_dvd (by positivity) (hseed q hr)
      _ ≤ ∑ q ∈ S, (2^n.factorization 2+1).factorization q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; omega)
  have hsplit := Finset.card_sdiff_add_card_inter R S
  omega

/-- Once seed and known simple sources exhaust q's capacity, no new simple source can feed q. -/
theorem saturated_receiver_excludes {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (h2 : 2 ∈ n.primeFactors)
    (R : Finset ℕ) (hR : R ⊆ n.primeFactors.erase 2)
    (hsimple : ∀ s ∈ R, n.factorization s = 1)
    (hfeed : ∀ s ∈ R, q ∣ s+1)
    (hfull : (2^n.factorization 2+1).factorization q + R.card = n.factorization q)
    (hr : r ∈ n.primeFactors.erase 2) (he : n.factorization r = 1) (hnew : r ∉ R) :
    ¬ q ∣ r+1 := by
  intro hqr
  have hc := seed_source_capacity hn hq hq2 h2 (insert r R)
    (Finset.insert_subset hr hR)
    (by intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs; exact he; exact hsimple s hs)
    (by intro s hs; rcases Finset.mem_insert.mp hs with rfl | hs; exact hqr; exact hfeed s hs)
  simp only [Finset.card_insert_of_notMem hnew] at hc
  omega

/-- Different powers in the exact order formula supply distinct witnesses before charging. -/
theorem connected_order_levels_count_le {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∈ n.primeFactors) (hp : 2 ≤ p) (I S : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ i ∈ I, r i ∈ n.primeFactors.erase 2)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (hseed : ∀ i ∈ I, r i ∣ 2^n.factorization 2+1)
    (horder : ∀ i ∈ I, orderOf (-2 : ZMod (r i)) = p^(i+1))
    (hconnect : ∀ i ∈ I, r i ∉ S →
      n.factorization (r i) = 1 ∧ ∃ q ∈ S, q ∣ r i+1) :
    I.card ≤ ∑ q ∈ S, n.factorization q := by
  classical
  have hinj : Set.InjOn r I := by
    intro i hi j hj heq
    have he : p^(i+1) = p^(j+1) := by
      rw [← horder i hi, heq, horder j hj]
    exact Nat.add_right_cancel (Nat.pow_right_injective hp he)
  have hc := connected_seed_count_le hn h2 (I.image r) S
    (by intro q hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq; exact hr i hi) hS
    (by intro q hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq; exact hseed i hi)
    (by intro q hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq; exact hconnect i hi)
  rwa [Finset.card_image_of_injOn hinj] at hc

end UnitaryLayerCapacity
