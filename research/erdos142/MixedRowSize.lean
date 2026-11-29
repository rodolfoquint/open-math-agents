import RowOccupancy

/-! Combining the rows of the target's blocking disjunction. -/
namespace Erdos142BlockRows
open Finset Erdos142Palette

theorem mixed_row_size {q k u : ℕ} (hk : 0<k) {S T R : Finset ℕ}
    {f : ℕ → Fin q} {g : ℕ → Fin q × Fin k} (sub : T ⊆ R)
    (aligned : ∀ v∈T,(g v).1=f v) (l : Fin q)
    (four_bound : ∃ F : Finset ℕ, (∀ x∈S, Block four R f x l → x∈F) ∧
      F.card ≤ 2*(R.filter (fun v => f v=l)).card.choose 3)
    (blocking : ∀ x∈S, Block four R f x l ∨ ∀ i : Fin k, Block triple T g x (l,i))
    (small : 2*u.choose 3 + 3*(u/k).choose 2 < S.card) :
    u+1 ≤ (R.filter (fun v => f v=l)).card := by
  obtain ⟨i,thin⟩ := smallest_column hk sub aligned l
  obtain ⟨F,capture,cost⟩ := four_bound
  have cover := missing_row_or_triples capture blocking i
  by_contra! h
  have hr : (R.filter (fun v => f v=l)).card ≤ u := by omega
  have h4 := Nat.choose_le_choose 3 hr
  have h3 := Nat.choose_le_choose 2 (thin.trans (Nat.div_le_div_right hr))
  omega

theorem distinguished_size {q k b : ℕ} {S T R : Finset ℕ}
    {f : ℕ → Fin q} {g : ℕ → Fin q × Fin k} {j : Fin q}
    (hs : S ⊆ R \ T) (mono : ∀ x∈S, f x=j) (sub : T ⊆ R)
    (aligned : ∀ v∈T,(g v).1=f v)
    (block : ∀ x∈S, ∀ i : Fin k, Block triple T g x (j,i))
    (small : 3*b.choose 2 < S.card) :
    S.card+k*(b+1) ≤ (R.filter (fun v => f v=j)).card := by
  let V := T.filter (fun v => (g v).1=j)
  have sep : Disjoint S V := disjoint_left.mpr (fun _ a b =>
    (mem_sdiff.mp (hs a)).2 (mem_filter.mp b).1)
  have incl : S ∪ V ⊆ R.filter (fun v => f v=j) := by
    apply union_subset
    · exact fun x hx => mem_filter.mpr ⟨(mem_sdiff.mp (hs hx)).1,mono x hx⟩
    · intro v hv
      obtain ⟨h,eq⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨sub h,(aligned v h).symm.trans eq⟩
  have total := card_le_card incl
  rw [card_union_of_disjoint sep] at total
  exact (Nat.add_le_add_left (row_card block small) S.card).trans total

theorem all_rows_count {q k b u n : ℕ} (hk : 0<k) {S T R M : Finset ℕ}
    {f : ℕ → Fin q} {g : ℕ → Fin q × Fin k} {j : Fin q}
    (hs : S ⊆ R \ T) (mono : ∀ x∈S,f x=j) (sub : T ⊆ R)
    (aligned : ∀ v∈T,(g v).1=f v)
    (main : ∀ x∈S,∀ i : Fin k, Block triple T g x (j,i))
    (rest : ∀ x∈S,∀ l : Fin q, Block four R f x l ∨ ∀ i : Fin k, Block triple T g x (l,i))
    (four_bound : ∀ l : Fin q, l≠j → ∃ F : Finset ℕ,
      (∀ x∈S,Block four R f x l → x∈F) ∧ F.card ≤ 2*(R.filter (fun v => f v=l)).card.choose 3)
    (bsmall : 3*b.choose 2 < S.card) (usmall : 2*u.choose 3 + 3*(u/k).choose 2 < S.card)
    (size : M.card+R.card ≤ n) :
    M.card + (S.card+k*(b+1)) + (q-1)*(u+1) ≤ n := by
  apply count_initial_rows j (distinguished_size hs mono sub aligned main bsmall) _ size
  intro l hl
  exact mixed_row_size hk sub aligned l (four_bound l hl) (fun x hx => rest x hx l) usmall

end Erdos142BlockRows
