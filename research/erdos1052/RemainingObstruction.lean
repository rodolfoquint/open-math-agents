import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1
import GeneralThickBranch

/-!
# Exact remaining obstruction for the analytic child of #48008

The left side is @AlfredMelson's canonical H1 from merged PR #48008,
head 70e8ce076da2573b934d1f97a59cb042000157d3, blob 3b05489610f6e45f260729e99fc8c014542c4bee.
The right side preserves its entire physical prefix and replaces its final
cardinality estimate by impossibility of the remaining sizes 8, 9, 10 with
7927, 8191, 16381 all simple. GeneralThickBranch supplies those necessary
conditions using the attributed #43421/#24494 path and Euler estimates.
This is a research equivalence, not a proof of H1 or a new reduction.
-/

namespace Erdos1052HighCardinality

theorem h1_iff_remaining :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.H1 ↔
  (∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n → 8 ≤ S.card → S.card ≤ 10 →
    (7927 ∣ n ∧ ¬7927^2 ∣ n) → (8191 ∣ n ∧ ¬8191^2 ∣ n) →
    (16381 ∣ n ∧ ¬16381^2 ∣ n) → False) := by
  constructor
  · intro h n hn S hS hadm1 hadm2 h3 h5 h7 h19 h31 hsmall h223 h991 h1783 h48
      h8 h10 _h7927 _h8191 _h16381
    have h7card := h n hn S hS hadm1 hadm2 h3 h5 h7 h19 h31 hsmall h223 h991 h1783 h48
      (h10.trans (by decide : 10 ≤ 20))
    clear * - h8 h7card
    omega
  · intro h n hn S hS hadm1 hadm2 h3 h5 h7 h19 h31 hsmall h223 h991 h1783 h48 _h20
    by_contra hnot
    have h8 : 8 ≤ S.card := Nat.lt_of_not_ge hnot
    have h10 := thick_card_ten hn hS hadm1 hadm2 h3 h5 h7 h19 h31 hsmall h223 h991 h1783 h48
    obtain ⟨h7927, h8191, h16381⟩ :=
      forced_simple_chain hn hS hadm1 hadm2 h3 h5 h7 h19 h31 hsmall h223 h991 h1783 h48 h8
    exact h n hn S hS hadm1 hadm2 h3 h5 h7 h19 h31 hsmall h223 h991 h1783 h48
      h8 h10 h7927 h8191 h16381

end Erdos1052HighCardinality
