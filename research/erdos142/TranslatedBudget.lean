import TranslatedCover
import TranslationAdapter

/-!
# Quantitative color budgets for the interval

Stopping the translated-extremizer iteration after floor(2N log N/r)+1
steps gives a cover with cost 2N log N+r. A cube comparison converts any
such budget into the three-fifths power bound used in reduction 51372.
-/
namespace Erdos142TranslatedFamily
open Finset Erdos142 Real

def CoverCost (N : ℕ) (budget : ℝ) : Prop :=
  ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
    (∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
    (t:ℝ)*(r 3 N : ℝ) ≤ budget

theorem floor_cover_cost {N : ℕ} (hN : 2≤N) :
    CoverCost N (2*(N:ℝ)*log N + r 3 N) := by
  apply extremal_cover_of_shifts hN
  intro A sub pos size
  rw [← size]
  exact TranslatedExtremizer.cover_sharp hN sub pos

theorem price_of_cube_bound {N q : ℕ} (hN : 1≤N) {budget : ℝ}
    (cover : CoverCost N budget)
    (large : budget^3 ≤ (q:ℝ)^5*(r 3 N : ℝ)^3) :
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t:ℝ)^(3/5:ℝ) ≤ q := by
  obtain ⟨t,B,contains,free,cost⟩ := cover
  have pos : (0:ℝ)<r 3 N := by exact_mod_cast three_extremizer_pos hN
  have power := (pow_le_pow_left₀ (show (0:ℝ) ≤ t*(r 3 N : ℝ) by positivity) cost 3).trans large
  rw [mul_pow] at power
  have base := le_of_mul_le_mul_right power (pow_pos pos 3)
  refine ⟨t,B,contains,free,?_⟩
  have raised : (((t:ℝ)^(3/5:ℝ))^5) ≤ (q:ℝ)^5 := by
    rw [← Real.rpow_natCast (n:=5),← Real.rpow_mul (Nat.cast_nonneg t)]
    norm_num
    exact base
  by_contra! greater
  exact (not_lt_of_ge raised) (pow_lt_pow_left₀ greater (Nat.cast_nonneg q) (by decide))

theorem floor_regime {N q : ℕ} (hN : 2≤N)
    (large : (2*(N:ℝ)*log N + r 3 N)^3 ≤ (q:ℝ)^5*(r 3 N : ℝ)^3) :
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t:ℝ)^(3/5:ℝ) ≤ q :=
  price_of_cube_bound (by omega) (floor_cover_cost hN) large

end Erdos142TranslatedFamily
