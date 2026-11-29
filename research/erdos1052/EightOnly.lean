import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1
import CardinalityEight

/-! The analytic child of #48008 is equivalent to excluding precisely eight kernel primes. -/
namespace Erdos1052HighCardinality

theorem h1_iff_eight_only : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.H1 ↔ (
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n → S.card = 8 → False) := by
  constructor
  · intro h n hn S hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm eight
    have upper := h n hn S hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm (by rw [eight]; decide)
    clear * - upper eight
    omega
  · intro h n hn S hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm _
    have upper := thick_card_eight hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm
    by_contra bad
    have eight : S.card = 8 := by clear * - upper bad; omega
    exact h n hn S hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm eight

end Erdos1052HighCardinality
