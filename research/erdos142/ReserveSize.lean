import PaletteReplacement
import PaletteCounting

/-!
# Size of a reserve that resists recoloring

For every separately r-colorable subset A of the critical set, a failed
augmentation forces Q·|A|≤r·|M|, where Q is the number of available labels.
The critical deletion colorings in #46151 give |M|≥q(|S|−1). Hence below
that threshold the revised H2 conclusion holds independently of the
additional block and exchange hypotheses.
-/
namespace Erdos142Palette
open Finset

theorem reserve_bound {C : Type*} [Fintype C] [DecidableEq C]
    {M S A : Finset ℕ} (dis : Disjoint M S) (sub : A ⊆ S)
    {c : ℕ → C} (hc : Proper M c) {r : ℕ} (hr : 1 ≤ r) (hQ : r ≤ Fintype.card C)
    {g : ℕ → Fin r} (hg : Proper A g) (fail : ¬ Augments C M S) :
    Fintype.card C * A.card ≤ r * M.card := by
  classical
  apply PaletteCounting.subset_palette_lower_bound M c hr hQ
  intro L hL
  let iso : Fin r ≃ ↥L := Fintype.equivOfCardEq (by simpa using hL.symm)
  let emb : Fin r ↪ C := ⟨fun i => (iso i).val,fun i j e => iso.injective (Subtype.ext e)⟩
  exact occupancy_of_no_augmentation dis sub hc hg L emb (fun i => (iso i).property) fail

theorem block_bound {q k : ℕ} {M S A : Finset ℕ} (dis : Disjoint M S)
    (sub : A ⊆ S) {c : ℕ → Fin q × Fin k} (hc : Proper M c) {g : ℕ → Fin k}
    (hg : Proper A g) (fail : ¬ Augments (Fin q × Fin k) M S) :
    ∀ j : Fin q, A.card ≤ (M.filter (fun x => (c x).1=j)).card := by
  intro j
  let L := univ.filter (fun b : Fin q × Fin k => b.1=j)
  let emb : Fin k ↪ Fin q × Fin k := ⟨fun i => (j,i),fun _ _ e => congrArg Prod.snd e⟩
  have h := occupancy_of_no_augmentation dis sub hc hg L emb (fun i => mem_filter.mpr ⟨mem_univ _,rfl⟩) fail
  simpa [L] using h

theorem critical_deletion_bound {q k : ℕ} {M S : Finset ℕ} (dis : Disjoint M S)
    (hs : S.Nonempty) (colorM : ∃ c : ℕ → Fin q × Fin k, Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (fail : ¬ Augments (Fin q × Fin k) M S) : q*(S.card-1) ≤ M.card := by
  obtain ⟨c,hc⟩ := colorM
  obtain ⟨x,hx⟩ := hs
  obtain ⟨g,hg⟩ := critical x hx
  have h := PaletteCounting.first_palette_lower_bound M c
    (block_bound dis (erase_subset x S) hc hg fail)
  simpa [card_erase_of_mem hx] using h

theorem augment_below_deletion_threshold {q k : ℕ} {M S : Finset ℕ}
    (dis : Disjoint M S) (hs : S.Nonempty)
    (colorM : ∃ c : ℕ → Fin q × Fin k, Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (small : M.card < q*(S.card-1)) : Augments (Fin q × Fin k) M S := by
  by_contra fail
  exact (Nat.not_lt_of_ge (critical_deletion_bound dis hs colorM critical fail)) small

end Erdos142Palette
