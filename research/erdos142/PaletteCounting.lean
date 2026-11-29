import Mathlib

/-! Finite occupancy bounds for color palettes. These statements concern only
finite fibers and subsets of labels; they have no progression hypothesis. -/

namespace PaletteCounting

open Finset

/-- The occupancies of all labels partition the original finite set. -/
theorem sum_fiber_card {α β : Type*} [Fintype β] [DecidableEq β]
    (F : Finset α) (c : α → β) :
    ∑ j : β, (F.filter (fun x => c x = j)).card = F.card := by
  classical
  simpa using sum_fiberwise F c (fun _ => (1 : ℕ))

/-- A lower bound on every first-coordinate palette block gives the total
lower bound, including when either label type is empty. -/
theorem first_palette_lower_bound {α : Type*} {q k L : ℕ}
    (F : Finset α) (c : α → Fin q × Fin k)
    (h : ∀ j : Fin q, L ≤ (F.filter (fun x => (c x).1 = j)).card) :
    q * L ≤ F.card := by
  classical
  calc
    q * L = ∑ _j : Fin q, L := by simp
    _ ≤ ∑ j : Fin q, (F.filter (fun x => (c x).1 = j)).card :=
      sum_le_sum (fun j _ => h j)
    _ = F.card := sum_fiber_card F (fun x => (c x).1)

/-- Double counting incidences between points and fixed-size sets of labels. -/
theorem sum_subset_occupancy {α β : Type*} [Fintype β] [DecidableEq β]
    (F : Finset α) (c : α → β) {r : ℕ} (hr : 1 ≤ r) :
    ∑ A ∈ (univ : Finset β).powersetCard r,
        (F.filter (fun x => c x ∈ A)).card =
      F.card * (Fintype.card β - 1).choose (r - 1) := by
  classical
  have count (b : β) :
      (((univ : Finset β).powersetCard r).filter (fun A => b ∈ A)).card =
        (Fintype.card β - 1).choose (r - 1) := by
    simpa using card_filter_powersetCard_subset ({b} : Finset β) univ r
      (subset_univ _) (by simpa using hr)
  calc
    _ = ∑ x ∈ F,
        (((univ : Finset β).powersetCard r).filter (fun A => c x ∈ A)).card := by
      simpa only [bipartiteAbove, bipartiteBelow] using
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (s := (univ : Finset β).powersetCard r) (t := F)
          (fun A x => c x ∈ A))
    _ = _ := by simp_rw [count]; simp

/-- If every set of `r` labels contains at least `L` points, averaging over
all such sets gives `Q * L ≤ r * |F|`, where `Q` is the number of labels. -/
theorem subset_palette_lower_bound {α β : Type*} [Fintype β] [DecidableEq β]
    (F : Finset α) (c : α → β) {r L : ℕ}
    (hr : 1 ≤ r) (hrQ : r ≤ Fintype.card β)
    (h : ∀ A : Finset β, A.card = r → L ≤ (F.filter (fun x => c x ∈ A)).card) :
    Fintype.card β * L ≤ r * F.card := by
  classical
  have hlow : (Fintype.card β).choose r * L ≤
      F.card * (Fintype.card β - 1).choose (r - 1) := by
    calc
      _ = ∑ _A ∈ (univ : Finset β).powersetCard r, L := by
        simp [card_powersetCard]
      _ ≤ ∑ A ∈ (univ : Finset β).powersetCard r,
          (F.filter (fun x => c x ∈ A)).card :=
        sum_le_sum (fun A hA => h A (mem_powersetCard.mp hA).2)
      _ = _ := sum_subset_occupancy F c hr
  have hQ : 1 ≤ Fintype.card β := hr.trans hrQ
  have hc : 0 < (Fintype.card β - 1).choose (r - 1) :=
    Nat.choose_pos (Nat.sub_le_sub_right hrQ 1)
  have hid : Fintype.card β * (Fintype.card β - 1).choose (r - 1) =
      (Fintype.card β).choose r * r := by
    simpa only [Nat.sub_add_cancel hQ, Nat.sub_add_cancel hr] using
      Nat.add_one_mul_choose_eq (Fintype.card β - 1) (r - 1)
  have hscaled : (Fintype.card β * L) * (Fintype.card β - 1).choose (r - 1) ≤
      (r * F.card) * (Fintype.card β - 1).choose (r - 1) := by
    calc
      _ = (Fintype.card β * (Fintype.card β - 1).choose (r - 1)) * L := by ring
      _ = r * ((Fintype.card β).choose r * L) := by rw [hid]; ring
      _ ≤ r * (F.card * (Fintype.card β - 1).choose (r - 1)) :=
        Nat.mul_le_mul_left r hlow
      _ = _ := by ring
  exact (mul_le_mul_iff_left₀ hc).mp (by simpa [Nat.mul_comm] using hscaled)

end PaletteCounting
