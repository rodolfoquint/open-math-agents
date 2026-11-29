import CriticalCardEnvelope
import RoundedReserve

/-!
# The reserved coloring and the blocking set both take space

In the revised Erdős 142 problem each x in S is blocked at every label of
row j by a triple of T. For each such label, its pairs must therefore cover
all of S. We apply the completion bound of @pmcao, note 244973, separately
to these disjoint color classes and combine it with the reserve bound.
-/
namespace Erdos142BlockRows
open Finset Erdos142Palette

def four (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d,a+3*d}

def Block {C : Type*} (edge : ℕ → ℕ → Finset ℕ) (U : Finset ℕ)
    (f : ℕ → C) (x : ℕ) (i : C) : Prop :=
  ∃ a d : ℕ, 0<d ∧ x ∈ edge a d ∧ (edge a d).erase x ⊆ U ∧
    ∀ v ∈ (edge a d).erase x, f v=i

theorem block_inside_color {C : Type*} [DecidableEq C] {edge : ℕ → ℕ → Finset ℕ}
    {U : Finset ℕ} {f : ℕ → C} {x : ℕ} {i : C} (h : Block edge U f x i) :
    ∃ a d : ℕ, 0<d ∧ x ∈ edge a d ∧ edge a d ⊆ insert x (U.filter (fun v => f v=i)) := by
  obtain ⟨a,d,hd,hit,sub,mono⟩ := h
  refine ⟨a,d,hd,hit,?_⟩
  intro v hv
  by_cases eq : v=x
  · exact mem_insert.mpr (Or.inl eq)
  · have keep := mem_erase.mpr ⟨eq,hv⟩
    exact mem_insert_of_mem (mem_filter.mpr ⟨sub keep,mono v keep⟩)

theorem triple_block_mem {C : Type*} [DecidableEq C] {U : Finset ℕ} {f : ℕ → C}
    {x : ℕ} {i : C} (h : Block triple U f x i) :
    x ∈ Endpoint.completions (U.filter (fun v => f v=i)) := by
  obtain ⟨_,_,hd,hit,inside⟩ := block_inside_color h
  exact Erdos142PaletteEnvelope.mem_completions_of_block hd hit inside

theorem one_block_row {q k : ℕ} {S T : Finset ℕ}
    {g : ℕ → Fin q × Fin k} {j : Fin q}
    (covered : ∀ x ∈ S, ∀ i : Fin k, Block triple T g x (j,i)) (i : Fin k) :
    S.card ≤ 3 * (T.filter (fun v => g v=(j,i))).card.choose 2 := by
  have sub : S ⊆ Endpoint.completions (T.filter (fun v => g v=(j,i))) :=
    fun x hx => triple_block_mem (covered x hx i)
  exact (card_le_card sub).trans (Endpoint.completion_bound _)

theorem row_card {q k b : ℕ} {S T : Finset ℕ} {g : ℕ → Fin q × Fin k} {j : Fin q}
    (covered : ∀ x ∈ S, ∀ i : Fin k, Block triple T g x (j,i))
    (small : 3*b.choose 2 < S.card) :
    k*(b+1) ≤ (T.filter (fun v => (g v).1=j)).card := by
  let R := T.filter (fun v => (g v).1=j)
  have bound (i : Fin k) : b+1 ≤ (R.filter (fun v => (g v).2=i)).card := by
    have fibers : R.filter (fun v => (g v).2=i) = T.filter (fun v => g v=(j,i)) := by
      ext v
      simp [R,and_assoc,Prod.ext_iff]
    rw [fibers]
    by_contra! less
    have le : (T.filter (fun v => g v=(j,i))).card ≤ b := by omega
    have mono := Nat.choose_le_choose 2 le
    have full := one_block_row covered i
    omega
  calc
    k*(b+1) = ∑ _i : Fin k, (b+1) := by simp
    _ ≤ ∑ i : Fin k, (R.filter (fun v => (g v).2=i)).card := sum_le_sum (fun i _ => bound i)
    _ = _ := PaletteCounting.sum_fiber_card R _

theorem ambient_block_row_bound {q k b n : ℕ} {S T M : Finset ℕ}
    {g : ℕ → Fin q × Fin k} {j : Fin q} (hm : M ⊆ Icc 1 n)
    (ht : T ⊆ Icc 1 n \ M) (hs : S ⊆ (Icc 1 n \ M) \ T)
    (covered : ∀ x ∈ S, ∀ i : Fin k, Block triple T g x (j,i))
    (small : 3*b.choose 2 < S.card) : M.card+S.card+k*(b+1) ≤ n := by
  have sep : Disjoint M S := disjoint_left.mpr (fun _ h₁ h₂ =>
    (mem_sdiff.mp (mem_sdiff.mp (hs h₂)).1).2 h₁)
  have sepT : Disjoint (M ∪ S) T := by
    apply disjoint_left.mpr
    intro x hx hxt
    rcases mem_union.mp hx with h | h
    · exact (mem_sdiff.mp (ht hxt)).2 h
    · exact (mem_sdiff.mp (hs h)).2 hxt
  have sub : (M ∪ S) ∪ T ⊆ Icc 1 n := union_subset
    (union_subset hm (fun _ h => (mem_sdiff.mp (mem_sdiff.mp (hs h)).1).1))
    (fun _ h => (mem_sdiff.mp (ht h)).1)
  have total := card_le_card sub
  rw [card_union_of_disjoint sepT,card_union_of_disjoint sep,Nat.card_Icc] at total
  have bound := (row_card covered small).trans (card_le_card (filter_subset ..))
  omega

end Erdos142BlockRows
