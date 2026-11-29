import SparseProgressionGaps

/-! A disjoint selection of the required cuts, indexed by ranks and rank pairs. -/
namespace Erdos142SparseGaps
open Finset Erdos142TranslationIncidence

theorem internal_cut {N : ℕ} {A : Finset ℕ} (sub : A ⊆ Icc 1 N) (j : Fin (A.card-1)) :
    ∃ c : Fin (N-1), c.val+1 ∈ A ∧ rank A (c.val+1) = j.val+1 := by
  let a : Fin A.card := ⟨j.val,by have := j.isLt; omega⟩
  let b : Fin A.card := ⟨j.val+1,by have := j.isLt; omega⟩
  let e := A.orderEmbOfFin rfl
  have low : 1 ≤ e a := (mem_Icc.mp (sub (A.orderEmbOfFin_mem rfl a))).1
  have high : e b ≤ N := (mem_Icc.mp (sub (A.orderEmbOfFin_mem rfl b))).2
  have lt : e a < e b := e.strictMono (by change j.val<j.val+1; omega)
  refine ⟨⟨e a-1,by omega⟩,?_,?_⟩
  · change e a-1+1∈A
    rw [Nat.sub_add_cancel low]
    exact A.orderEmbOfFin_mem rfl a
  · change rank A (e a-1+1)=j.val+1
    rw [Nat.sub_add_cancel low]
    exact prefix_card_at_rank A a

theorem external_cut {N : ℕ} {A : Finset ℕ} (sub : A⊆Icc 1 N)
    (free : (A : Set ℕ).IsAPOfLengthFree 3) (j : Fin ((A.card-1)/2)) :
    ∃ c : Fin (N-1), c.val+1∉A ∧
      (rank A (c.val+1)=2*j.val+1 ∨ rank A (c.val+1)=2*j.val+2) := by
  obtain ⟨n,lo,hi,outside,position⟩ := extra_at sub free j
  refine ⟨⟨n-1,by omega⟩,?_⟩
  simpa only [Nat.sub_add_cancel lo] using And.intro outside position

theorem select_sparse_cuts {N : ℕ} {A : Finset ℕ} (sub : A ⊆ Icc 1 N)
    (free : (A : Set ℕ).IsAPOfLengthFree 3) :
    ∃ e : (Fin (A.card-1) ⊕ Fin ((A.card-1)/2)) ↪ Fin (N-1),
      (∀ i, rank A ((e (.inl i)).val+1)=i.val+1) ∧
      (∀ j, rank A ((e (.inr j)).val+1)=2*j.val+1 ∨
            rank A ((e (.inr j)).val+1)=2*j.val+2) := by
  classical
  choose x present xp using internal_cut sub
  choose y missing yp using external_cut sub free
  let e := Sum.elim x y
  have eqv {a b : Fin (N-1)} (h : a=b) : rank A (a.val+1)=rank A (b.val+1) := by rw [h]
  have inj : Function.Injective e := by
    intro a b he
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change x i=x j at he
        have same := eqv he
        rw [xp i,xp j] at same
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr j =>
        change x i=y j at he
        exact False.elim (missing j (he ▸ present i))
    | inr i =>
      cases b with
      | inl j =>
        change y i=x j at he
        exact False.elim (missing i (he.symm ▸ present j))
      | inr j =>
        change y i=y j at he
        have same := eqv he
        have hi := yp i
        have hj := yp j
        exact congrArg Sum.inr (Fin.ext (by omega))
  exact ⟨⟨e,inj⟩,xp,yp⟩

end Erdos142SparseGaps
