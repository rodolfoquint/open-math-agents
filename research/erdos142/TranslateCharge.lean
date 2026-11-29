import TranslationIncidence
import HarmonicPrice
import LengthCover

/-!
# From the charge on a chosen set of translations to an interval cover

All possible clipped translations are enumerated once. Exact incidence
determines the sum of their sizes. The chosen shifts supply an ordinary
indexed cover by progression-free sets using the original extremizer.
-/
namespace Erdos142HarmonicCover
open Finset Erdos142 Erdos142TranslatedFamily Erdos142TranslationIncidence

theorem selected_shifts {N : ℕ} {A : Finset ℕ} {T : Finset (Fin (2*N-1))}
    (covers : Icc 1 N ⊆ T.biUnion (family N A)) :
    ∃ s z : ℕ → ℕ, ∀ x∈Icc 1 N, ∃ i<T.card, ∃ y∈A, x+s i=y+z i := by
  classical
  let e : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (by simp)
  let off (i : ℕ) := if hi : i<T.card then (e.symm ⟨i,hi⟩).val.val+1 else 0
  refine ⟨fun _ => N,off,?_⟩
  intro x hx
  obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp (covers hx)
  obtain ⟨y,hy,shift⟩ := (member_iff.mp hx').2
  let a : ↥T := ⟨i,hi⟩
  refine ⟨(e a).val,(e a).isLt,y,hy,?_⟩
  simpa [off,(e a).isLt,a] using shift

theorem midpoint_of_charged_shifts {N k : ℕ} (hN : 1 ≤ N) (hk : 1<k)
    (choose_shifts : ∀ A : Finset ℕ, A⊆Icc 1 N → 0<A.card →
      ∃ T : Finset (Fin (2*N-1)), Icc 1 N ⊆ T.biUnion (family N A) ∧
        (T.card:ℝ)*A.card ≤ ∑ i : Fin (2*N-1), (harmonic (family N A i).card : ℝ)) :
    LengthCost k N (midpointBudget N (r k N)) := by
  apply length_cost_of_shifts hN hk
  intro A sub pos size
  obtain ⟨T,contains,charge⟩ := choose_shifts A sub pos
  have price := price_at_midpoint univ (fun i => (family N A i).card) (by simp) (sum_card sub) charge
  obtain ⟨s,z,covers⟩ := selected_shifts contains
  exact ⟨T.card,s,z,size ▸ price,covers⟩

end Erdos142HarmonicCover
