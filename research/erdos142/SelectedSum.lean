import Mathlib

/-! Separate distinguished entries of a finite sum before bounding the remainder. -/
namespace Erdos142SparseGaps
open Finset

theorem sum_selected_bound {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (f : β → ℝ) (g : α → ℝ) (C : ℝ)
    (selected : ∀ i,f (e i)≤g i) (other : ∀ j,f j≤C) :
    (∑ j, f j) ≤ ∑ i, g i + ((Fintype.card β-Fintype.card α : ℕ):ℝ)*C := by
  classical
  let J : Finset β := univ.map e
  have cardJ : J.card=Fintype.card α := by simp [J]
  have left : (∑ j∈J,f j) ≤ ∑ i,g i := by
    simpa [J] using sum_le_sum (s:=univ) (fun i _ => selected i)
  have right : (∑ j∈(univ \ J),f j) ≤ ((Fintype.card β-Fintype.card α : ℕ):ℝ)*C := calc
    _ ≤ ∑ _j∈(univ \ J),C := sum_le_sum (fun j _ => other j)
    _ = _ := by simp [card_sdiff_of_subset (subset_univ J),cardJ]
  have total := sum_sdiff (f:=f) (subset_univ J)
  linarith

end Erdos142SparseGaps
