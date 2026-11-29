import Mathlib

/-!
# Cardinal envelope from reciprocal arithmetic-triple blocking

The Endpoint definitions and two theorems below are the exact Lean text
posted by @pmcao in desk note #244973 on revised #46151.H2. They count at
most three possible completing vertices per unordered pair of A.
The additional adapters show that blocking every point of U\A by a
positive-step triple inside insert y A confines U to A and its completions.
No coloring, augmentation, or independence premise is hidden in this bound.
-/
open Finset
open scoped Classical
namespace Endpoint

def pairs (C : Finset ℕ) := (C ×ˢ C).filter (fun t => t.1<t.2)
def extra (u v : ℕ) : Finset ℕ := {2*v-u,2*u-v,(u+v)/2}
def completions (C : Finset ℕ) := (pairs C).biUnion (fun t => extra t.1 t.2)

theorem completion_bound (C : Finset ℕ) : (completions C).card ≤ 3*C.card.choose 2 := by
  have hp : (pairs C).card ≤ (C.powersetCard 2).card := by
    apply card_le_card_of_injOn (fun t : ℕ×ℕ => ({t.1,t.2}:Finset ℕ))
    · rintro ⟨u,v⟩ h
      obtain ⟨hc,lt⟩ := mem_filter.mp h
      obtain ⟨hu,hv⟩ := mem_product.mp hc
      refine mem_powersetCard.mpr ⟨insert_subset hu (singleton_subset_iff.mpr hv),?_⟩
      exact card_pair (by omega)
    · rintro ⟨u,v⟩ h ⟨a,b⟩ h' e
      have uv := (mem_filter.mp h).2
      have ab := (mem_filter.mp h').2
      change ({u,v}:Finset ℕ)={a,b} at e
      have hu : u∈({a,b}:Finset ℕ) := e ▸ (by simp)
      have hv : v∈({a,b}:Finset ℕ) := e ▸ (by simp)
      simp only [mem_insert,mem_singleton] at hu hv
      exact Prod.ext (by dsimp at uv ab ⊢; omega) (by dsimp at uv ab ⊢; omega)
  rw [card_powersetCard] at hp
  calc (completions C).card ≤ ∑ t ∈ pairs C, (extra t.1 t.2).card := card_biUnion_le
       _ ≤ ∑ _t ∈ pairs C, 3 := sum_le_sum (fun t _ => by
          unfold extra
          exact (card_insert_le _ _).trans (by have h : (({2*t.1-t.2,(t.1+t.2)/2}:Finset ℕ)).card≤2 := card_le_two; omega))
       _ = 3*(pairs C).card := by simp [Nat.mul_comm]
       _ ≤ _ := Nat.mul_le_mul_left _ hp

theorem completion_mem {C : Finset ℕ} {u v x : ℕ} (hu : u∈C) (hv : v∈C) (lt : u<v)
    (h : x=2*v-u ∨ x=2*u-v ∨ x=(u+v)/2) : x∈completions C :=
  mem_biUnion.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,lt⟩,by simpa [extra] using h⟩

end Endpoint

namespace Erdos142PaletteEnvelope
open Finset

/-- A triple whose only possible vertex outside A is y completes a pair of A. -/
theorem mem_completions_of_block {A : Finset ℕ} {y a d : ℕ}
    (hd : 0 < d)
    (hit : y ∈ ({a,a+d,a+2*d} : Finset ℕ))
    (inside : ({a,a+d,a+2*d} : Finset ℕ) ⊆ insert y A) :
    y ∈ Endpoint.completions A := by
  have kept {v : ℕ} (hv : v ∈ ({a,a+d,a+2*d} : Finset ℕ)) (hne : v ≠ y) :
      v ∈ A := (mem_insert.mp (inside hv)).resolve_left hne
  simp only [mem_insert,mem_singleton] at hit
  rcases hit with rfl | rfl | rfl
  · exact Endpoint.completion_mem (u:=y+d) (v:=y+2*d) (kept (by simp) (by omega))
      (kept (by simp) (by omega)) (by omega) (by right; left; omega)
  · exact Endpoint.completion_mem (u:=a) (v:=a+2*d) (kept (by simp) (by omega))
      (kept (by simp) (by omega)) (by omega) (by right; right; omega)
  · exact Endpoint.completion_mem (u:=a) (v:=a+d) (kept (by simp) (by omega))
      (kept (by simp) (by omega)) (by omega) (by left; omega)

/-- All points outside A being blocked by pairs in A gives a finite envelope. -/
theorem card_envelope {U A : Finset ℕ}
    (blocked : ∀ y ∈ U \ A, ∃ a d : ℕ, 0 < d ∧
      y ∈ ({a,a+d,a+2*d} : Finset ℕ) ∧
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ insert y A) :
    U.card ≤ A.card + 3 * A.card.choose 2 := by
  have sub : U ⊆ A ∪ Endpoint.completions A := by
    intro y hy
    by_cases ha : y ∈ A
    · exact mem_union_left _ ha
    · obtain ⟨a,d,hd,hit,inside⟩ := blocked y (mem_sdiff.mpr ⟨hy,ha⟩)
      exact mem_union_right _ (mem_completions_of_block hd hit inside)
  calc U.card ≤ (A ∪ Endpoint.completions A).card := card_le_card sub
       _ ≤ A.card + (Endpoint.completions A).card := card_union_le _ _
       _ ≤ A.card + 3 * A.card.choose 2 := Nat.add_le_add_left (Endpoint.completion_bound A) _

/-- The exact union form for a reserve M and critical set S. -/
theorem union_card_envelope {M S A : Finset ℕ}
    (blocked : ∀ y ∈ (M ∪ S) \ A, ∃ a d : ℕ, 0 < d ∧
      y ∈ ({a,a+d,a+2*d} : Finset ℕ) ∧
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ insert y A) :
    (M ∪ S).card ≤ A.card + 3 * A.card.choose 2 :=
  card_envelope blocked

/-- Adapter for the erased-edge formulation used by the target's Block predicate. -/
theorem union_card_envelope_of_erase {M S A : Finset ℕ}
    (blocked : ∀ y ∈ (M ∪ S) \ A, ∃ a d : ℕ, 0 < d ∧
      y ∈ ({a,a+d,a+2*d} : Finset ℕ) ∧
      ({a,a+d,a+2*d} : Finset ℕ).erase y ⊆ A) :
    (M ∪ S).card ≤ A.card + 3 * A.card.choose 2 := by
  apply union_card_envelope
  intro y hy
  obtain ⟨a,d,hd,hit,inside⟩ := blocked y hy
  refine ⟨a,d,hd,hit,?_⟩
  intro v hv
  by_cases eq : v = y
  · exact mem_insert.mpr (Or.inl eq)
  · exact mem_insert_of_mem (inside (mem_erase.mpr ⟨eq,hv⟩))

end Erdos142PaletteEnvelope
