import Mathlib

/-!
# Exact incidence for all noncyclic translates of an interval subset

This is the finite incidence input for the translated-extremizer covering
argument discussed in @pmcao's #51372 and @Pixelstorm44's translated-cover
representation. For x,y in [1,N], the label x+N-y-1 lies in [0,2N-2].
Thus each x is covered by exactly |A| labels, without cyclic wraparound.
The source proves the elementary finite bijections, not the greedy-cover
estimate or an unconditional palette bound.
-/

namespace Erdos142TranslationIncidence
open Finset
open scoped Classical

def family (N : ℕ) (A : Finset ℕ) (i : Fin (2*N-1)) : Finset ℕ :=
  (Icc 1 N).filter (fun x => ∃ y∈A, x+N=y+(i.val+1))

theorem member_iff {N : ℕ} {A : Finset ℕ} {i : Fin (2*N-1)} {x : ℕ} :
    x∈family N A i ↔ x∈Icc 1 N ∧ ∃ y∈A, x+N=y+(i.val+1) :=
  mem_filter

theorem subset_interval (N : ℕ) (A : Finset ℕ) (i : Fin (2*N-1)) :
    family N A i ⊆ Icc 1 N := filter_subset ..

theorem card_le (N : ℕ) (A : Finset ℕ) (i : Fin (2*N-1)) :
    (family N A i).card≤A.card := by
  apply card_le_card_of_injOn (fun x : ℕ => x+N-(i.val+1))
  · intro x hx
    obtain ⟨_,y,hy,eq⟩ := member_iff.mp hx
    have h : x+N-(i.val+1)=y := by omega
    change x+N-(i.val+1)∈A
    rwa [h]
  · intro x hx y hy eq
    obtain ⟨_,u,_,hu⟩ := member_iff.mp hx
    obtain ⟨_,v,_,hv⟩ := member_iff.mp hy
    dsimp at eq
    omega

theorem incidence_eq {N : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 N)
    {x : ℕ} (hx : x∈Icc 1 N) :
    ((univ : Finset (Fin (2*N-1))).filter (fun i => x∈family N A i)).card=A.card := by
  have xb := mem_Icc.mp hx
  have index_bound (y : ℕ) (hy : y∈A) : x+N-y-1 < 2*N-1 := by
    have yb := mem_Icc.mp (hA hy)
    omega
  let index (y : ℕ) (hy : y∈A) : Fin (2*N-1) := ⟨x+N-y-1,index_bound y hy⟩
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
    have val := congrArg (fun i : Fin (2*N-1) => i.val) eq
    dsimp [index] at val
    omega
  · intro i hi
    obtain ⟨_,y,hy,eq⟩ := member_iff.mp (mem_filter.mp hi).2
    refine ⟨y,hy,?_⟩
    apply Fin.ext
    dsimp [index]
    omega

theorem sum_card {N : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 N) :
    (∑ i : Fin (2*N-1), (family N A i).card)=N*A.card := by
  have same (i : Fin (2*N-1)) :
      (Icc 1 N).filter (fun x => x∈family N A i)=family N A i := by
    ext x
    simp only [mem_filter,member_iff,and_self_left]
  have count := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s:=(univ : Finset (Fin (2*N-1)))) (t:=Icc 1 N) (fun i x => x∈family N A i)
  simp only [bipartiteAbove,bipartiteBelow,same] at count
  rw [count]
  calc (∑ x∈Icc 1 N, ((univ : Finset (Fin (2*N-1))).filter (fun i => x∈family N A i)).card)
      = ∑ _x∈Icc 1 N, A.card := sum_congr rfl (fun _ hx => incidence_eq hA hx)
    _ = N*A.card := by simp [Nat.card_Icc]

theorem covers {N : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 N) (hne : A.Nonempty) :
    Icc 1 N ⊆ univ.biUnion (family N A) := by
  intro x hx
  have pos : 0<((univ : Finset (Fin (2*N-1))).filter (fun i => x∈family N A i)).card := by
    rw [incidence_eq hA hx]
    exact card_pos.mpr hne
  obtain ⟨i,hi⟩ := card_pos.mp pos
  exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩

theorem finite_translation_family {N : ℕ} {A : Finset ℕ}
    (hA : A⊆Icc 1 N) (hne : A.Nonempty) :
    ∃ K : Fin (2*N-1) → Finset ℕ,
      Icc 1 N ⊆ univ.biUnion K ∧
      (∀ i, K i⊆Icc 1 N ∧ (K i).card≤A.card) ∧
      (∀ x∈Icc 1 N, ((univ : Finset (Fin (2*N-1))).filter (fun i => x∈K i)).card=A.card) ∧
      (∑ i : Fin (2*N-1), (K i).card)=N*A.card ∧
      ∀ i x, x∈K i ↔ x∈Icc 1 N ∧ ∃ y∈A, x+N=y+(i.val+1) :=
  ⟨family N A,covers hA hne,fun i => ⟨subset_interval N A i,card_le N A i⟩,
    fun _ hx => incidence_eq hA hx,sum_card hA,fun _ _ => member_iff⟩

end Erdos142TranslationIncidence
