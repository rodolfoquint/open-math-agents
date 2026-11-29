import Mathlib

/-!
# Replacing reserved colors in the revised Erdős 142 augmentation step

The reserved set and augmentation conclusion are due to the authors of
reduction #46151. Here a group of colors is removed from the reserved
coloring and assigned to a separately colored part of the critical set.
This gives a constraint on every group of labels in every reserved coloring.
For the obstruction using pairs of points in a single label see @pmcao's
desk notes #244973 and #245015.
-/
namespace Erdos142Palette
open Finset

def triple (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d}

def Proper {C : Type*} (U : Finset ℕ) (f : ℕ → C) : Prop :=
  ∀ a d : ℕ, 0<d → triple a d ⊆ U → ¬ ∃ i, ∀ v ∈ triple a d, f v=i

def Augments (C : Type*) (M S : Finset ℕ) : Prop :=
  ∃ U ⊆ M ∪ S, M.card < U.card ∧ ∃ f : ℕ → C, Proper U f

theorem replace_labels {C D : Type*} [DecidableEq C] {M A : Finset ℕ}
    {c : ℕ → C} {g : ℕ → D} (hc : Proper M c) (hg : Proper A g)
    (L : Finset C) (embed : D ↪ C) (images : ∀ i, embed i ∈ L) :
    ∃ f : ℕ → C, Proper (M.filter (fun x => c x ∉ L) ∪ A) f := by
  classical
  let f (v : ℕ) := if v ∈ A then embed (g v) else c v
  refine ⟨f,?_⟩
  rintro a d hd sub ⟨i,mono⟩
  have anchor : a ∈ triple a d := by simp [triple]
  by_cases hi : i ∈ L
  · have inside (v : ℕ) (hv : v ∈ triple a d) : v ∈ A := by
      by_contra hn
      have keep := (mem_union.mp (sub hv)).resolve_right hn
      have hv' : c v = i := by simpa [f,hn] using mono v hv
      exact (mem_filter.mp keep).2 (hv' ▸ hi)
    have first : embed (g a) = i := by simpa [f,inside a anchor] using mono a anchor
    apply hg a d hd (fun v hv => inside v hv)
    refine ⟨g a,?_⟩
    intro v hv
    apply embed.injective
    exact (by simpa [f,inside v hv] using mono v hv : embed (g v)=i).trans first.symm
  · have outside (v : ℕ) (hv : v ∈ triple a d) : v ∉ A := by
      intro ha
      have eq : embed (g v) = i := by simpa [f,ha] using mono v hv
      exact hi (eq ▸ images (g v))
    apply hc a d hd (fun v hv => (mem_filter.mp ((mem_union.mp (sub hv)).resolve_right (outside v hv))).1)
    exact ⟨i,fun v hv => by simpa [f,outside v hv] using mono v hv⟩

/-- In a counterexample every separately colorable subset must fit in the
chosen labels' old occupancy. -/
theorem occupancy_of_no_augmentation {C D : Type*} [DecidableEq C]
    {M S A : Finset ℕ} (dis : Disjoint M S) (sub : A ⊆ S)
    {c : ℕ → C} {g : ℕ → D} (hc : Proper M c) (hg : Proper A g)
    (L : Finset C) (embed : D ↪ C) (images : ∀ i, embed i ∈ L)
    (fail : ¬ Augments C M S) :
    A.card ≤ (M.filter (fun x => c x ∈ L)).card := by
  classical
  let K := M.filter (fun x => c x ∉ L)
  have keep : K ⊆ M := filter_subset _ _
  have sep : Disjoint K A := dis.mono keep sub
  have hnum := card_filter_add_card_filter_not (s:=M) (fun x => c x ∈ L)
  obtain ⟨f,hf⟩ := replace_labels hc hg L embed images
  by_contra! more
  apply fail
  refine ⟨K ∪ A,union_subset (keep.trans (subset_union_left ..)) (sub.trans (subset_union_right ..)),?_,f,hf⟩
  rw [card_union_of_disjoint sep]
  dsimp [K]
  omega

end Erdos142Palette
