import BlockRows

/-! Counting the k columns of one initial color in the residual interval. -/
namespace Erdos142BlockRows
open Finset Erdos142Palette

theorem column_partition {q k : ℕ} {T : Finset ℕ} (g : ℕ → Fin q × Fin k) (l : Fin q) :
    (∑ i : Fin k, (T.filter (fun v => g v=(l,i))).card) = (T.filter (fun v => (g v).1=l)).card := by
  let V := T.filter (fun v => (g v).1=l)
  have fiber (i : Fin k) : T.filter (fun v => g v=(l,i)) = V.filter (fun v => (g v).2=i) := by
    ext v
    simp [V,and_assoc,Prod.ext_iff]
  simpa only [fiber] using PaletteCounting.sum_fiber_card V (fun v => (g v).2)

theorem smallest_column {q k : ℕ} (hk : 0<k) {T R : Finset ℕ} (sub : T ⊆ R)
    {g : ℕ → Fin q × Fin k} {f : ℕ → Fin q} (aligned : ∀ v∈T,(g v).1=f v) (l : Fin q) :
    ∃ i : Fin k, (T.filter (fun v => g v=(l,i))).card ≤ (R.filter (fun v => f v=l)).card/k := by
  let m := (R.filter (fun v => f v=l)).card
  have contains : T.filter (fun v => (g v).1=l) ⊆ R.filter (fun v => f v=l) := by
    intro v hv
    obtain ⟨h,eq⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨sub h,(aligned v h).symm.trans eq⟩
  by_contra! large
  have bound : k*(m/k+1) ≤ m := calc
    k*(m/k+1) = ∑ _i : Fin k, (m/k+1) := by simp
    _ ≤ ∑ i : Fin k, (T.filter (fun v => g v=(l,i))).card :=
      sum_le_sum (fun i _ => large i)
    _ = _ := column_partition g l
    _ ≤ m := card_le_card contains
  have lt := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (m/k))
  rw [mul_comm] at bound
  exact (Nat.not_lt_of_ge bound) lt

theorem missing_row_or_triples {q k : ℕ} {T R S F : Finset ℕ}
    {g : ℕ → Fin q × Fin k} {f : ℕ → Fin q} {l : Fin q}
    (capture : ∀ x∈S, Block four R f x l → x ∈ F)
    (blocking : ∀ x∈S, Block four R f x l ∨ ∀ i : Fin k, Block triple T g x (l,i))
    (i : Fin k) :
    S.card ≤ F.card + 3*(T.filter (fun v => g v=(l,i))).card.choose 2 := by
  have cover : S ⊆ F ∪ Endpoint.completions (T.filter (fun v => g v=(l,i))) := by
    intro x hx
    rcases blocking x hx with h | h
    · exact mem_union_left _ (capture x hx h)
    · exact mem_union_right _ (triple_block_mem (h i))
  exact (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left (Endpoint.completion_bound _) _))

theorem count_initial_rows {q n u v : ℕ} {R : Finset ℕ} {M : Finset ℕ}
    {f : ℕ → Fin q} (j : Fin q) (distinguished : v ≤ (R.filter (fun x => f x=j)).card)
    (others : ∀ l : Fin q, l≠j → u ≤ (R.filter (fun x => f x=l)).card)
    (size : M.card+R.card ≤ n) : M.card+v+(q-1)*u ≤ n := by
  let I : Finset (Fin q) := univ.erase j
  have fiberSum := PaletteCounting.sum_fiber_card R f
  have extra := sum_erase_add (s:=univ) (fun l => (R.filter (fun x => f x=l)).card) (mem_univ j)
  have num : I.card=q-1 := by simp [I,card_erase_of_mem]
  have total : (q-1)*u ≤ ∑ l ∈ I, (R.filter (fun x => f x=l)).card := calc
    (q-1)*u = ∑ _l ∈ I, u := by simp [num]
    _ ≤ _ := sum_le_sum (fun l hl => others l (mem_erase.mp hl).1)
  dsimp [I] at total
  omega

end Erdos142BlockRows
