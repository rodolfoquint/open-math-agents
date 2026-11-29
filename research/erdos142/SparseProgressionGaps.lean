import HarmonicTranslationEnvelope
import TranslationAdapter

/-!
# Missing points between three successive elements of an extremizer

A triple-free subset of an interval cannot contain three consecutive
integers. Each disjoint pair of interior ranks therefore has an additional
cut at a point outside the set. The ranks of these cuts are controlled by
the order embedding that enumerates the original set.
-/
namespace Erdos142SparseGaps
open Finset Erdos142TranslationIncidence
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1 (no_positive_step)

def rank (A : Finset ℕ) (c : ℕ) := (A.filter (fun y => y≤c)).card

theorem prefix_mono (A : Finset ℕ) : Monotone (rank A) := by
  intro x y h
  exact card_le_card (fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans h⟩)

theorem rank_before {A : Finset ℕ} {c : ℕ} {i : Fin A.card}
    (less : c < A.orderEmbOfFin rfl i) : rank A c ≤ i.val := by
  let v := A.orderEmbOfFin rfl i
  have sub : insert v (A.filter (fun y => y≤c)) ⊆ A.filter (fun y => y≤v) :=
    insert_subset (mem_filter.mpr ⟨A.orderEmbOfFin_mem rfl i,le_rfl⟩)
      (fun _ hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans less.le⟩)
  have ne : v ∉ A.filter (fun y => y≤c) := fun hv => (not_le_of_gt less) (mem_filter.mp hv).2
  have ct := card_le_card sub
  rw [card_insert_of_notMem ne,prefix_card_at_rank] at ct
  exact Nat.le_of_succ_le_succ ct

theorem extra_at {N : ℕ} {A : Finset ℕ} (sub : A⊆Icc 1 N)
    (free : (A : Set ℕ).IsAPOfLengthFree 3) (j : Fin ((A.card-1)/2)) :
    ∃ c : ℕ, 1≤c ∧ c<N ∧ c∉A ∧ (rank A c=2*j.val+1 ∨ rank A c=2*j.val+2) := by
  let i : Fin A.card := ⟨2*j.val,by have := j.isLt; omega⟩
  let last : Fin A.card := ⟨2*j.val+2,by have := j.isLt; omega⟩
  let mid : Fin A.card := ⟨2*j.val+1,by have := j.isLt; omega⟩
  let e := A.orderEmbOfFin rfl
  have hlo : 1≤e i := (mem_Icc.mp (sub (A.orderEmbOfFin_mem rfl i))).1
  have hup : e last≤N := (mem_Icc.mp (sub (A.orderEmbOfFin_mem rfl last))).2
  have im : e i<e mid := e.strictMono (by change 2*j.val<2*j.val+1; omega)
  have ml : e mid<e last := e.strictMono (by change 2*j.val+1<2*j.val+2; omega)
  have gap : e i+1∉A ∨ e i+2∉A := by
    by_contra! all
    apply no_positive_step (by decide : 1<3) free
    refine ⟨e i,1,by decide,?_⟩
    intro t ht
    interval_cases t
    · change e i ∈ A
      exact A.orderEmbOfFin_mem rfl i
    · simpa using all.1
    · simpa using all.2
  have room : e i+2 < e last := by
    by_contra! tight
    have hm : e mid=e i+1 := by omega
    have he : e last=e i+2 := by omega
    rcases gap with x | x
    · exact x (hm ▸ A.orderEmbOfFin_mem rfl mid)
    · exact x (he ▸ A.orderEmbOfFin_mem rfl last)
  have finish (c : ℕ) (h₁ : e i≤c) (h₂ : c<e last) (hne : c∉A) :
      1≤c ∧ c<N ∧ c∉A ∧ (rank A c=2*j.val+1 ∨ rank A c=2*j.val+2) := by
    have lower := prefix_mono A h₁
    change (A.filter (fun y => y≤e i)).card≤rank A c at lower
    rw [prefix_card_at_rank] at lower
    have upper := rank_before h₂
    change 2*j.val+1≤rank A c at lower
    change rank A c≤2*j.val+2 at upper
    exact ⟨by omega,by omega,hne,by omega⟩
  rcases gap with h | h
  · exact ⟨_,finish (e i+1) (by omega) (by omega) h⟩
  · exact ⟨_,finish (e i+2) (by omega) room h⟩

end Erdos142SparseGaps
