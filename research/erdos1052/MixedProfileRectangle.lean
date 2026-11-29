import Mathlib

/-! A rectangular packing bound for distinct positive integral profiles.
The argument discards at most a quarter of the profiles for each coordinate,
then bounds the remaining injective profiles by the size of their rectangle.
No prime, path, or unitary-perfect-number hypothesis occurs here. -/

namespace Erdos1052MixedProfile

open Finset

/-- A coordinate exceeding four times the average occurs on fewer than a
quarter of a nonempty finite set. The budget may be zero. -/
theorem quarter_tail_card_lt {α : Type*} (F : Finset α) (i : α → ℕ) {A : ℕ}
    (hF : 0 < F.card) (hA : ∑ x ∈ F, i x ≤ A) :
    4 * (F.filter (fun x => 4*A/F.card < i x)).card < F.card := by
  classical
  let T := F.filter (fun x => 4*A/F.card < i x)
  have hlow : (4*A/F.card+1)*T.card ≤ ∑ x ∈ T, i x := by
    calc
      _ = ∑ _x ∈ T, (4*A/F.card+1) := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum (fun x hx => by
        have h := (mem_filter.mp hx).2
        omega)
  have hsum : (4*A/F.card+1)*T.card ≤ A := hlow.trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans hA)
  have hdiv : 4*A < (4*A/F.card+1)*F.card :=
    (Nat.div_lt_iff_lt_mul hF).mp (Nat.lt_succ_self _)
  change 4*T.card < F.card
  by_contra! h
  have hh := Nat.mul_le_mul_left (4*A/F.card+1) h
  nlinarith

/-- Distinct positive integer pairs with two total coordinate budgets satisfy
a cubic packing bound. -/
theorem mixed_profile_cube_le {α : Type*} (F : Finset α) (i j : α → ℕ)
    {A E : ℕ}
    (hi : ∀ x ∈ F, 1 ≤ i x) (hj : ∀ x ∈ F, 1 ≤ j x)
    (hinj : Set.InjOn (fun x => (i x, j x)) (F : Set α))
    (hA : ∑ x ∈ F, i x ≤ A) (hE : ∑ x ∈ F, j x ≤ E) :
    F.card^3 ≤ 32*A*E := by
  classical
  by_cases hempty : F.card = 0
  · simp [hempty]
  have hF : 0 < F.card := by omega
  let r := F.card
  let I := 4*A/r
  let J := 4*E/r
  let G := F.filter (fun x => i x ≤ I ∧ j x ≤ J)
  let T := F.filter (fun x => I < i x)
  let U := F.filter (fun x => J < j x)
  have hT : 4*T.card < r := quarter_tail_card_lt F i hF hA
  have hU : 4*U.card < r := quarter_tail_card_lt F j hF hE
  have hcover : F ⊆ (G ∪ T) ∪ U := by
    intro x hx
    by_cases hix : i x ≤ I
    · by_cases hjx : j x ≤ J
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,hix,hjx⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,by omega⟩))
  have hcount := card_le_card hcover
  have hct := card_union_le G T
  have hcu := card_union_le (G ∪ T) U
  have hgood : r ≤ 2*G.card := by dsimp [r] at *; omega
  have hrect : G.card ≤ I*J := by
    have hmap : Set.MapsTo (fun x => (i x,j x)) (G : Set α)
        ((Icc 1 I) ×ˢ (Icc 1 J) : Finset (ℕ × ℕ)) := by
      intro x hx
      obtain ⟨hxF,hix,hjx⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hi x hxF,hix⟩,
        mem_Icc.mpr ⟨hj x hxF,hjx⟩⟩
    have hgi : Set.InjOn (fun x => (i x,j x)) (G : Set α) :=
      fun x hx y hy hxy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
    have hc := card_le_card_of_injOn (fun x => (i x,j x)) hmap hgi
    simpa only [card_product, Nat.card_Icc, Nat.add_sub_cancel] using hc
  have hI : I*r ≤ 4*A := Nat.div_mul_le_self _ _
  have hJ : J*r ≤ 4*E := Nat.div_mul_le_self _ _
  have hprod : (I*r)*(J*r) ≤ (4*A)*(4*E) := Nat.mul_le_mul hI hJ
  have hmass : r^2*G.card ≤ 16*A*E := by
    calc
      _ ≤ r^2*(I*J) := Nat.mul_le_mul_left _ hrect
      _ = (I*r)*(J*r) := by ring
      _ ≤ (4*A)*(4*E) := hprod
      _ = _ := by ring
  have hgood' := Nat.mul_le_mul_left (r^2) hgood
  change r^3 ≤ 32*A*E
  calc
    _ ≤ 2*(r^2*G.card) := by nlinarith
    _ ≤ 2*(16*A*E) := Nat.mul_le_mul_left _ hmass
    _ = _ := by ring

end Erdos1052MixedProfile
