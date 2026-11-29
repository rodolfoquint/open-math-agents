import LengthCover
import TranslatedAlteration

/-!
# Bounds depending on the extremal set size

For r equal to the largest k-term-progression-free subset size on [1,N],
translate such a subset for ceil((2N/r) log r) steps, then cover every
point left over individually. Compare this cost with covering the interval
entirely by the floor-stopped shifts. Both constructions retain the same
set interpretation for all progression lengths k ≥ 2.
-/
namespace Erdos142TranslatedFamily
open Finset Erdos142 Real

theorem length_alteration_cost {N k : ℕ} (hN : 2≤N) (hk : 1<k) :
    LengthCost k N (2*(N:ℝ)*log (r k N : ℝ) + r k N + N) := by
  apply length_cost_of_shifts (by omega) hk
  intro A sub pos size
  obtain ⟨q,s,t,sharp,_,covers⟩ := TranslatedExtremizer.cover_alteration hN sub pos
  exact ⟨q,s,t,size ▸ sharp,covers⟩

theorem length_best_cost {N k : ℕ} (hN : 2≤N) (hk : 1<k) :
    LengthCost k N (min (2*(N:ℝ)*log N+r k N) (2*(N:ℝ)*log (r k N : ℝ)+r k N+N)) := by
  by_cases h : 2*(N:ℝ)*log N+r k N ≤ 2*(N:ℝ)*log (r k N : ℝ)+r k N+N
  · rw [min_eq_left h]
    exact length_floor_cost hN hk
  · rw [min_eq_right (le_of_not_ge h)]
    exact length_alteration_cost hN hk

theorem three_best_regime {N q : ℕ} (hN : 2≤N)
    (large : (min (2*(N:ℝ)*log N+r 3 N) (2*(N:ℝ)*log (r 3 N : ℝ)+r 3 N+N))^3
      ≤ (q:ℝ)^5*(r 3 N : ℝ)^3) :
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t:ℝ)^(3/5:ℝ) ≤ q :=
  price_of_cube_bound (by omega) (length_best_cost hN (by decide : 1<3)) large

end Erdos142TranslatedFamily
