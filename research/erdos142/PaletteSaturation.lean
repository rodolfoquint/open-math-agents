import PaletteEquality
import RoundedReserve

/-! Equality in the reserve-size bound from the revised #46151 H2.
The recoloring argument is imported from `RoundedReserve`; this module
shows that equality forces uniform sizes in every reserved label and in
every proper coloring of each critical deletion. -/

namespace Erdos142Palette
open Finset

/-- A single deletion color class can replace any single reserved label. -/
theorem color_class_le_reserved_label {C D : Type*} [DecidableEq C] [DecidableEq D]
    {M S A : Finset ℕ} (dis : Disjoint M S) (sub : A ⊆ S)
    {c : ℕ → C} {g : ℕ → D} (hc : Proper M c) (hg : Proper A g)
    (fail : ¬ Augments C M S) (i : D) (b : C) :
    (A.filter (fun x => g x = i)).card ≤ (M.filter (fun x => c x = b)).card := by
  let E := A.filter (fun x => g x = i)
  have hE : Proper E (fun _ => ()) := by
    intro a d hd hsub _
    apply hg a d hd (fun v hv => (mem_filter.mp (hsub hv)).1)
    exact ⟨i, fun v hv => (mem_filter.mp (hsub hv)).2⟩
  have h := one_label_bound dis ((filter_subset _ _).trans sub) hc hE fail b
  simpa [E] using h

/-- Equality in `|M| ≥ q (|S| - 1)` forces an integer `d` such that every
reserved label has exactly `d` points and every color class of every proper
`k`-coloring of any one-point deletion also has exactly `d` points. -/
theorem critical_saturation {q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    {M S : Finset ℕ} (dis : Disjoint M S) (hs : S.Nonempty)
    {c : ℕ → Fin q × Fin k} (hc : Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (fail : ¬ Augments (Fin q × Fin k) M S)
    (sat : M.card = q * (S.card - 1)) :
    ∃ d : ℕ, S.card - 1 = k * d ∧
      (∀ b, (M.filter (fun y => c y = b)).card = d) ∧
      (∀ x ∈ S, ∀ g : ℕ → Fin k, Proper (S.erase x) g →
        ∀ i, ((S.erase x).filter (fun y => g y = i)).card = d) := by
  obtain ⟨x₀, hx₀⟩ := hs
  obtain ⟨g₀, hg₀⟩ := critical x₀ hx₀
  have hlower (b : Fin q × Fin k) :
      S.card - 1 ≤ k * (M.filter (fun y => c y = b)).card := by
    simpa only [card_erase_of_mem hx₀, Fintype.card_fin] using
      one_label_bound dis (erase_subset x₀ S) hc hg₀ fail b
  have heach := PaletteCounting.fiber_scaled_eq_of_total M c hlower
    (by rw [sat]; simp only [Fintype.card_prod, Fintype.card_fin]; ring)
  let b₀ : Fin q × Fin k := (⟨0, hq⟩, ⟨0, hk⟩)
  let d := (M.filter (fun y => c y = b₀)).card
  have hd : k * d = S.card - 1 := heach b₀
  have hM (b : Fin q × Fin k) : (M.filter (fun y => c y = b)).card = d :=
    Nat.eq_of_mul_eq_mul_left hk ((heach b).trans hd.symm)
  refine ⟨d, hd.symm, hM, ?_⟩
  intro x hx g hg
  apply PaletteCounting.fiber_eq_of_upper (S.erase x) g
  · intro i
    exact (color_class_le_reserved_label dis (erase_subset x S) hc hg fail i b₀).trans_eq
      (hM b₀)
  · simpa only [card_erase_of_mem hx, Fintype.card_fin] using hd.symm

end Erdos142Palette
