import Mathlib

/-!
# Span-aware incidence for noncyclic translations

Generalizes the checked `TranslationIncidence` module by the current project
team, using the translated-cover representation from @Pixelstorm44 and the
covering approach discussed in @pmcao's #51372. The source lies in [1,m] and
the target in [1,N]. Every x in the target has exactly |A| labels among the
N+m-1 possible offsets, via x+m=y+(i+1). Neither m≤N nor a cyclic wraparound
assumption is used. This module provides finite incidence only.
-/

namespace Erdos142SpanTranslation
open Finset
open scoped Classical

def family (N m : ℕ) (A : Finset ℕ) (i : Fin (N+m-1)) : Finset ℕ :=
  (Icc 1 N).filter (fun x => ∃ y∈A, x+m=y+(i.val+1))

theorem member_iff {N m : ℕ} {A : Finset ℕ} {i : Fin (N+m-1)} {x : ℕ} :
    x∈family N m A i ↔ x∈Icc 1 N ∧ ∃ y∈A, x+m=y+(i.val+1) :=
  mem_filter

theorem subset_interval (N m : ℕ) (A : Finset ℕ) (i : Fin (N+m-1)) :
    family N m A i ⊆ Icc 1 N := filter_subset ..

theorem card_le (N m : ℕ) (A : Finset ℕ) (i : Fin (N+m-1)) :
    (family N m A i).card≤A.card := by
  apply card_le_card_of_injOn (fun x : ℕ => x+m-(i.val+1))
  · intro x hx
    obtain ⟨_,y,hy,eq⟩ := member_iff.mp hx
    have h : x+m-(i.val+1)=y := by omega
    change x+m-(i.val+1)∈A
    rwa [h]
  · intro x hx y hy eq
    obtain ⟨_,u,_,hu⟩ := member_iff.mp hx
    obtain ⟨_,v,_,hv⟩ := member_iff.mp hy
    dsimp at eq
    omega

theorem incidence_eq {N m : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 m)
    {x : ℕ} (hx : x∈Icc 1 N) :
    ((univ : Finset (Fin (N+m-1))).filter (fun i => x∈family N m A i)).card=A.card := by
  have xb := mem_Icc.mp hx
  have index_bound (y : ℕ) (hy : y∈A) : x+m-y-1 < N+m-1 := by
    have yb := mem_Icc.mp (hA hy)
    omega
  let index (y : ℕ) (hy : y∈A) : Fin (N+m-1) := ⟨x+m-y-1,index_bound y hy⟩
  symm
  apply card_bij index
  · intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,member_iff.mpr ⟨hx,y,hy,?_⟩⟩
    have yb := mem_Icc.mp (hA hy)
    dsimp [index]
    omega
  · intro y hy z hz eq
    have yb := mem_Icc.mp (hA hy)
    have zb := mem_Icc.mp (hA hz)
    have val := congrArg (fun i : Fin (N+m-1) => i.val) eq
    dsimp [index] at val
    omega
  · intro i hi
    obtain ⟨_,y,hy,eq⟩ := member_iff.mp (mem_filter.mp hi).2
    refine ⟨y,hy,?_⟩
    apply Fin.ext
    dsimp [index]
    omega

theorem sum_card {N m : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 m) :
    (∑ i : Fin (N+m-1), (family N m A i).card)=N*A.card := by
  have same (i : Fin (N+m-1)) :
      (Icc 1 N).filter (fun x => x∈family N m A i)=family N m A i := by
    ext x
    simp only [mem_filter,member_iff,and_self_left]
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=(univ : Finset (Fin (N+m-1)))) (t:=Icc 1 N) (fun i x => x∈family N m A i)
  simp only [bipartiteAbove,bipartiteBelow,same] at count
  rw [count]
  calc (∑ x∈Icc 1 N, ((univ : Finset (Fin (N+m-1))).filter (fun i => x∈family N m A i)).card)
      = ∑ _x∈Icc 1 N, A.card := sum_congr rfl (fun _ hx => incidence_eq hA hx)
    _ = N*A.card := by simp [Nat.card_Icc]

theorem covers {N m : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 m) (hne : A.Nonempty) :
    Icc 1 N ⊆ univ.biUnion (family N m A) := by
  intro x hx
  have pos : 0<((univ : Finset (Fin (N+m-1))).filter (fun i => x∈family N m A i)).card := by
    rw [incidence_eq hA hx]
    exact card_pos.mpr hne
  obtain ⟨i,hi⟩ := card_pos.mp pos
  exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩

theorem finite_translation_family {N m : ℕ} {A : Finset ℕ}
    (hA : A⊆Icc 1 m) (hne : A.Nonempty) :
    ∃ K : Fin (N+m-1) → Finset ℕ,
      Icc 1 N ⊆ univ.biUnion K ∧
      (∀ i, K i⊆Icc 1 N ∧ (K i).card≤A.card) ∧
      (∀ x∈Icc 1 N, ((univ : Finset (Fin (N+m-1))).filter (fun i => x∈K i)).card=A.card) ∧
      (∑ i : Fin (N+m-1), (K i).card)=N*A.card ∧
      ∀ i x, x∈K i ↔ x∈Icc 1 N ∧ ∃ y∈A, x+m=y+(i.val+1) :=
  ⟨family N m A,covers hA hne,fun i => ⟨subset_interval N m A i,card_le N m A i⟩,
    fun _ hx => incidence_eq hA hx,sum_card hA,fun _ _ => member_iff⟩

end Erdos142SpanTranslation
