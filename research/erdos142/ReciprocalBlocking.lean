import RoundedReserve

/-!
# Arithmetic triples forced by a tied replacement

Suppose an independent subset A of the critical set has exactly the size of
one reserved color class. Replacing that class by A preserves the old total.
If global augmentation fails, every displaced point and every unused point
of the critical set must complete a triple with two points of A.
-/
namespace Erdos142Palette
open Finset

theorem tied_replacement_blocks {C : Type*} [DecidableEq C]
    {M S A : Finset ℕ} (dis : Disjoint M S) (sub : A ⊆ S)
    {c : ℕ → C} (hc : Proper M c) (b : C) (ind : Proper A (fun _ => ()))
    (tie : A.card = (M.filter (fun v => c v = b)).card)
    (fail : ¬ Augments C M S) {y : ℕ}
    (where_y : y ∈ M.filter (fun v => c v = b) ∪ S) (fresh : y ∉ A) :
    ∃ a d : ℕ, 0 < d ∧ y ∈ triple a d ∧ triple a d ⊆ insert y A := by
  classical
  by_contra noTriple
  have extended : Proper (insert y A) (fun _ => ()) := by
    intro a d hd inside mono
    by_cases hy : y ∈ triple a d
    · exact noTriple ⟨a,d,hd,hy,inside⟩
    · apply ind a d hd _ mono
      intro v hv
      exact (mem_insert.mp (inside hv)).resolve_left (fun heq => hy (heq ▸ hv))
  let keep := M.filter (fun v => c v ≠ b)
  have outer : y ∈ M ∪ S := by
    rcases mem_union.mp where_y with h | h
    · exact mem_union_left _ (mem_filter.mp h).1
    · exact mem_union_right _ h
  have sep : Disjoint keep (insert y A) := by
    apply disjoint_left.mpr
    intro v hv hit
    obtain ⟨hm,ne⟩ := mem_filter.mp hv
    rcases mem_insert.mp hit with rfl | ha
    · rcases mem_union.mp where_y with h | h
      · exact ne (mem_filter.mp h).2
      · exact disjoint_left.mp dis hm h
    · exact disjoint_left.mp dis hm (sub ha)
  let embed : Unit ↪ C := ⟨fun _ => b, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨f,hf⟩ := replace_labels hc extended {b} embed (fun _ => mem_singleton_self b)
  apply fail
  refine ⟨keep ∪ insert y A, union_subset ((filter_subset _ _).trans (subset_union_left ..))
      (insert_subset outer (sub.trans (subset_union_right ..))), ?_, f, ?_⟩
  · rw [card_union_of_disjoint sep,card_insert_of_notMem fresh]
    have total := card_filter_add_card_filter_not (s:=M) (fun v => c v=b)
    dsimp [keep]
    omega
  · simpa [keep] using hf

theorem uniform_tie_blocks_union {C : Type*} [Nonempty C] [DecidableEq C]
    {M S A : Finset ℕ} (dis : Disjoint M S) (sub : A ⊆ S)
    {c : ℕ → C} (hc : Proper M c) (ind : Proper A (fun _ => ()))
    (ties : ∀ b, A.card = (M.filter (fun v => c v=b)).card)
    (fail : ¬ Augments C M S) :
    ∀ y ∈ (M ∪ S) \ A, ∃ a d : ℕ, 0 < d ∧ y ∈ triple a d ∧ triple a d ⊆ insert y A := by
  intro y hy
  obtain ⟨inside,fresh⟩ := mem_sdiff.mp hy
  rcases mem_union.mp inside with hm | hs
  · exact tied_replacement_blocks dis sub hc (c y) ind (ties _) fail
      (mem_union_left _ (mem_filter.mpr ⟨hm,rfl⟩)) fresh
  · let b : C := Classical.choice inferInstance
    exact tied_replacement_blocks dis sub hc b ind (ties _) fail (mem_union_right _ hs) fresh

end Erdos142Palette
