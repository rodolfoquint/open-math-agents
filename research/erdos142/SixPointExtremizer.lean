import LengthCover

/-! Six explicit progression-free points fit in every interval of length at least eleven. -/
namespace Erdos142SparseGaps
open Finset Erdos142

theorem six_le_extremal {N : ℕ} (hN : 11≤N) : 6≤r 3 N := by
  let A : Finset ℕ := {1,2,4,5,10,11}
  have sub : A⊆Icc 1 N := by
    intro x hx
    simp only [A,mem_insert,mem_singleton] at hx
    exact mem_Icc.mpr (by omega)
  have free : (A:Set ℕ).IsAPOfLengthFree 3 := by
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
    rintro ⟨a,d,hd,allmem⟩
    have lo := allmem 0 (by decide)
    have mi := allmem 1 (by decide)
    have hi := allmem 2 (by decide)
    simp only [A,mem_insert,mem_singleton,Nat.zero_mul,Nat.add_zero,Nat.one_mul] at lo mi hi
    omega
  have sz : A.card=6 := by decide
  exact sz ▸ OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard sub free

end Erdos142SparseGaps
