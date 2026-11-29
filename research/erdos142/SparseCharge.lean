import SparseCutSelection
import SelectedSum

/-!
# Charging at the additional cuts required by a triple-free extremizer

Each interior rank occurs at a chosen cut. In every disjoint pair of ranks,
absence of three consecutive integers forces a second cut at one of those
two ranks. Only the remaining cuts receive the unconditioned maximum cost.
-/
namespace Erdos142SparseGaps
open Finset Erdos142TranslationIncidence Erdos142HarmonicCover

def pairWeight (r j : ℕ) : ℝ := (harmonic j : ℝ)+(harmonic (r-j):ℝ)

noncomputable def sparseBudget (N r : ℕ) : ℝ :=
  (harmonic r:ℝ) + (2 * ∑ i : Fin (r-1), (harmonic (i.val+1):ℝ)) +
    (∑ j : Fin ((r-1)/2), max (pairWeight r (2*j.val+1)) (pairWeight r (2*j.val+2))) +
    ((N-r-(r-1)/2 : ℕ):ℝ)*pairWeight r (r/2)

theorem sparse_charge {N : ℕ} {A : Finset ℕ} (sub : A⊆Icc 1 N)
    (hne : A.Nonempty) (free : (A : Set ℕ).IsAPOfLengthFree 3) :
    (∑ i : Fin (2*N-1), (harmonic (family N A i).card:ℝ)) ≤ sparseBudget N A.card := by
  let r := A.card
  let W := pairWeight r
  let F (c : Fin (N-1)) := W (rank A (c.val+1))
  let G : Fin (r-1) ⊕ Fin ((r-1)/2) → ℝ :=
    Sum.elim (fun i => W (i.val+1)) (fun j => max (W (2*j.val+1)) (W (2*j.val+2)))
  obtain ⟨e,inside,extra⟩ := select_sparse_cuts sub free
  have fixed (i) : F (e i) ≤ G i := by
    cases i with
    | inl i => exact le_of_eq (congrArg W (inside i))
    | inr j =>
      change W _ ≤ max (W _) (W _)
      rcases extra j with eq | eq
      · rw [eq]
        exact le_max_left ..
      · rw [eq]
        exact le_max_right ..
  have cap (c : Fin (N-1)) : F c ≤ W (r/2) := by
    exact balanced_pair (card_le_card (filter_subset _ _))
  have cuts := sum_selected_bound e F G (W (r/2)) fixed cap
  have pos := card_pos.mpr hne
  have within : A.card≤N := (card_le_card sub).trans_eq (Nat.card_Icc 1 N)
  have hN : 0<N := by omega
  have counts : Fintype.card (Fin (N-1))-Fintype.card (Fin (r-1) ⊕ Fin ((r-1)/2)) =
      N-r-(r-1)/2 := by
    simp only [Fintype.card_fin,Fintype.card_sum]
    dsimp [r]
    omega
  rw [counts,Fintype.sum_sum_type] at cuts
  have ranks : (∑ i : Fin (r-1), W (i.val+1)) = 2 * ∑ i : Fin (r-1),(harmonic (i.val+1):ℝ) :=
    complementary_rank_sum r (fun j => (harmonic j:ℝ))
  change (∑ c, F c) ≤ (∑ i : Fin (r-1),W (i.val+1)) +
    (∑ j : Fin ((r-1)/2),max (W (2*j.val+1)) (W (2*j.val+2))) +
    ((N-r-(r-1)/2:ℕ):ℝ)*W (r/2) at cuts
  rw [ranks] at cuts
  rw [sum_complement_pairs hN sub (fun j => (harmonic j:ℝ))]
  change (harmonic r:ℝ) + ∑ c, F c ≤ _
  unfold sparseBudget
  dsimp only [r,W] at cuts ⊢
  linarith

end Erdos142SparseGaps
