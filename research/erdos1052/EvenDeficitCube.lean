import Mathlib

/-! Elementary binomial bookkeeping for the even-profile deficit. -/

namespace Erdos1052EvenDeficit

open Finset

def evenSavings (k : ℕ) : ℕ :=
  ∑ t ∈ Finset.range k, (t / 2 + 1).choose 2

theorem evenSavings_two_succ (m : ℕ) :
    evenSavings (2*(m+1)) = evenSavings (2*m) + 2*(m+1).choose 2 := by
  have hi : 2*(m+1) = 2*m+1+1 := by omega
  have hd0 : (2*m)/2 = m := by omega
  have hd1 : (2*m+1)/2 = m := by omega
  unfold evenSavings
  rw [hi, sum_range_succ, sum_range_succ, hd0, hd1]
  omega

private theorem choose_three_two_step (m : ℕ) :
    (2*(m+1)+1).choose 3 =
      (2*m+1).choose 3 + 2*(2*m+1).choose 2 + (2*m+1) := by
  have hi : 2*(m+1)+1 = (2*m+1+1)+1 := by omega
  rw [hi, Nat.choose_succ_succ' (2*m+1+1) 2,
    Nat.choose_succ_succ' (2*m+1) 1, Nat.choose_succ_succ' (2*m+1) 2,
    Nat.choose_one_right]
  norm_num only
  omega

/-- The remaining triangle volume is exactly a cube. -/
theorem choose_three_eq_cube_add_savings (m : ℕ) :
    (2*m+1).choose 3 = m^3 + evenSavings (2*m) := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [choose_three_two_step, evenSavings_two_succ, ih]
      have hsmall := Nat.add_one_mul_choose_eq m 1
      have hlarge := Nat.add_one_mul_choose_eq (2*m) 1
      simp only [Nat.choose_one_right] at hsmall hlarge
      nlinarith

/-- Any nonnegative residual term may be retained in the even deficit bound. -/
theorem roots_le_square {m R v B : ℕ} (hm : 0 < m) (hB : B ≤ m^3)
    (hdef : 2*m*R + v + evenSavings (2*m) ≤ B + (2*m+1).choose 3) :
    R ≤ m^2 := by
  rw [choose_three_eq_cube_add_savings] at hdef
  have hmul : (2*m)*R ≤ (2*m)*(m^2) := by nlinarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

end Erdos1052EvenDeficit
