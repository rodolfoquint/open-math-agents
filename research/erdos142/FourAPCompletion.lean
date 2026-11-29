import Mathlib

/-!
# Completing three points to a four-term arithmetic progression

This adapts the finite-completion counting mechanism of @pmcao's desk note
#244973 (three-term progressions) to four-term progressions. An increasing
triple with equal gaps has at most two endpoint completions; unequal gaps
allow at most one internal completion. Hence at most twice the number of
three-element subsets can be completed. This is a finite incidence bound,
with no coloring or augmentation assertion.
-/

open Finset
open scoped Classical

namespace FourAPCompletion

def triples (C : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (C ×ˢ (C ×ˢ C)).filter (fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2)

def extra (u v w : ℕ) : Finset ℕ :=
  if w-v = v-u then {2*u-v,2*w-v}
  else if w-v = 2*(v-u) then {2*v-u}
  else if v-u = 2*(w-v) then {2*v-w}
  else ∅

def completions (C : Finset ℕ) : Finset ℕ :=
  (triples C).biUnion (fun t => extra t.1 t.2.1 t.2.2)

theorem extra_card (u v w : ℕ) : (extra u v w).card ≤ 2 := by
  unfold extra
  split_ifs <;> simp_all [card_le_two]

theorem triples_card (C : Finset ℕ) : (triples C).card ≤ C.card.choose 3 := by
  have h : (triples C).card ≤ (C.powersetCard 3).card := by
    apply card_le_card_of_injOn (fun t : ℕ×ℕ×ℕ => ({t.1,t.2.1,t.2.2}:Finset ℕ))
    · rintro ⟨u,v,w⟩ ht
      obtain ⟨hc,huv,hvw⟩ := mem_filter.mp ht
      obtain ⟨hu,hv,hw⟩ := mem_product.mp hc |>.imp_right mem_product.mp
      refine mem_powersetCard.mpr ⟨?_,?_⟩
      · simp only [insert_subset_iff, singleton_subset_iff]
        exact ⟨hu,hv,hw⟩
      · dsimp at huv hvw ⊢
        simp [ne_of_lt huv,ne_of_lt hvw,ne_of_lt (huv.trans hvw)]
    · rintro ⟨u,v,w⟩ ht ⟨a,b,c⟩ ht' eq
      have h := (mem_filter.mp ht).2
      have h' := (mem_filter.mp ht').2
      change ({u,v,w}:Finset ℕ)=({a,b,c}:Finset ℕ) at eq
      have hu : u∈({a,b,c}:Finset ℕ) := eq ▸ (by simp)
      have hv : v∈({a,b,c}:Finset ℕ) := eq ▸ (by simp)
      have hw : w∈({a,b,c}:Finset ℕ) := eq ▸ (by simp)
      simp only [mem_insert,mem_singleton] at hu hv hw
      dsimp at h h'
      exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
  simpa only [card_powersetCard] using h

theorem completion_bound (C : Finset ℕ) :
    (completions C).card ≤ 2 * C.card.choose 3 := by
  calc (completions C).card
      ≤ ∑ t ∈ triples C, (extra t.1 t.2.1 t.2.2).card := card_biUnion_le
    _ ≤ ∑ _t ∈ triples C, 2 := sum_le_sum (fun t _ => extra_card _ _ _)
    _ = 2 * (triples C).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left 2 (triples_card C)

theorem completion_mem {C : Finset ℕ} {u v w y : ℕ}
    (hu : u∈C) (hv : v∈C) (hw : w∈C) (huv : u<v) (hvw : v<w)
    (hy : y∈extra u v w) : y∈completions C := by
  apply mem_biUnion.mpr
  exact ⟨(u,v,w),mem_filter.mpr ⟨mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,hw⟩⟩,
    huv,hvw⟩,hy⟩

theorem completion_mem_of_erase {C : Finset ℕ} {a d y : ℕ}
    (hd : 0<d) (hit : y∈({a,a+d,a+2*d,a+3*d}:Finset ℕ))
    (inside : ({a,a+d,a+2*d,a+3*d}:Finset ℕ).erase y ⊆ C) :
    y∈completions C := by
  have kept {v : ℕ} (hv : v∈({a,a+d,a+2*d,a+3*d}:Finset ℕ)) (hne : v≠y) :
      v∈C := inside (mem_erase.mpr ⟨hne,hv⟩)
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · apply completion_mem (u:=y+d) (v:=y+2*d) (w:=y+3*d)
      (kept (by simp) (by omega)) (kept (by simp) (by omega))
      (kept (by simp) (by omega)) (by omega) (by omega)
    unfold extra
    split_ifs <;> simp only [mem_insert,mem_singleton,notMem_empty] <;> omega
  · apply completion_mem (u:=a) (v:=a+2*d) (w:=a+3*d)
      (kept (by simp) (by omega)) (kept (by simp) (by omega))
      (kept (by simp) (by omega)) (by omega) (by omega)
    unfold extra
    split_ifs <;> simp only [mem_insert,mem_singleton,notMem_empty] <;> omega
  · apply completion_mem (u:=a) (v:=a+d) (w:=a+3*d)
      (kept (by simp) (by omega)) (kept (by simp) (by omega))
      (kept (by simp) (by omega)) (by omega) (by omega)
    unfold extra
    split_ifs <;> simp only [mem_insert,mem_singleton,notMem_empty] <;> omega
  · apply completion_mem (u:=a) (v:=a+d) (w:=a+2*d)
      (kept (by simp) (by omega)) (kept (by simp) (by omega))
      (kept (by simp) (by omega)) (by omega) (by omega)
    unfold extra
    split_ifs <;> simp only [mem_insert,mem_singleton,notMem_empty] <;> omega

theorem card_bound_of_blocks {Y C : Finset ℕ}
    (blocked : ∀ y∈Y, ∃ a d : ℕ, 0<d ∧ y∈({a,a+d,a+2*d,a+3*d}:Finset ℕ) ∧
      ({a,a+d,a+2*d,a+3*d}:Finset ℕ).erase y ⊆ C) :
    Y.card ≤ 2 * C.card.choose 3 := by
  apply (card_le_card (show Y⊆completions C from ?_)).trans (completion_bound C)
  intro y hy
  obtain ⟨a,d,hd,hit,inside⟩ := blocked y hy
  exact completion_mem_of_erase hd hit inside

end FourAPCompletion
