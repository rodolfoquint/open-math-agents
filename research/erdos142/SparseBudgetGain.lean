import HarmonicPenalty
import SparseCharge
import RankedInterval

/-!
# Quantitative improvement of the sparse translation budget

The checked sparse-cut selection supplies the feasibility inequality.
Under that inequality, the difference between the rank budget and the
sparse budget is precisely the nonnegative pair penalty. For at least
six points the numerical module gives a gain of at least 1/12.
-/

namespace Erdos142SparseGaps
open Finset

theorem sparse_cut_feasible {N : ℕ} {A : Finset ℕ} (sub : A⊆Icc 1 N)
    (hne : A.Nonempty) (free : (A : Set ℕ).IsAPOfLengthFree 3) :
    A.card+(A.card-1)/2≤N := by
  obtain ⟨e,_,_⟩ := select_sparse_cuts sub free
  have count := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_sum,Fintype.card_fin] at count
  have pos := card_pos.mpr hne
  have inside : A.card≤N := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card sub
  omega

theorem sparse_budget_gain {N r : ℕ} (hr : 6≤r) (feasible : r+(r-1)/2≤N) :
    sparseBudget N r+(1/12:ℝ)≤rankBudget N r := by
  have gain := Erdos142HarmonicPenalty.penalty_ge_twelfth hr
  change (1/12:ℝ)≤∑ j : Fin ((r-1)/2),
    (pairWeight r (r/2)-max (pairWeight r (2*j.val+1)) (pairWeight r (2*j.val+2))) at gain
  rw [sum_sub_distrib] at gain
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at gain
  have count : (((N-r-(r-1)/2:ℕ):ℝ)+(((r-1)/2:ℕ):ℝ))=((N-r:ℕ):ℝ) := by
    exact_mod_cast (Nat.sub_add_cancel (show (r-1)/2≤N-r by omega))
  have product := congrArg (fun x : ℝ => x*pairWeight r (r/2)) count
  rw [add_mul] at product
  dsimp only [sparseBudget,rankBudget,pairWeight] at gain product ⊢
  linarith

theorem sparse_budget_gain_of_free {N : ℕ} {A : Finset ℕ} (sub : A⊆Icc 1 N)
    (free : (A : Set ℕ).IsAPOfLengthFree 3) (large : 6≤A.card) :
    sparseBudget N A.card+(1/12:ℝ)≤rankBudget N A.card :=
  sparse_budget_gain large (sparse_cut_feasible sub (card_pos.mp (by omega)) free)

end Erdos142SparseGaps
