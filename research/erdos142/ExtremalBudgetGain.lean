import SparseBudgetGain
import SixPointExtremizer
import SparseInterval

/-! The triple-free rank improvement holds throughout the registered interval range. -/
namespace Erdos142SparseGaps
open Finset Erdos142 Erdos142TranslatedFamily
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1 (extremizer)

theorem extremal_budget_gain {N : ℕ} (hN : 11≤N) :
    sparseBudget N (r 3 N)+(1/12:ℝ) ≤ rankBudget N (r 3 N) := by
  obtain ⟨A,sub,free,size⟩ := extremizer (by decide : 1<3) N
  have large := six_le_extremal hN
  rw [← size] at large ⊢
  exact sparse_budget_gain_of_free sub free large

theorem improved_rank_cover {N : ℕ} (hN : 11≤N) :
    LengthCost 3 N (rankBudget N (r 3 N)-1/12) := by
  obtain ⟨t,B,cover,free,cost⟩ := sparse_length_cost (N:=N) (by omega)
  exact ⟨t,B,cover,free,cost.trans (le_sub_iff_add_le.mpr (extremal_budget_gain hN))⟩

end Erdos142SparseGaps
