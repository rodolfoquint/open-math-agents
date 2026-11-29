import HarmonicTranslationEnvelope

/-!
# Strict gain from mandatory adjacent-rank cuts

This is a numerical comparison only. For r at least six, the first cut
pair already loses at least 1/12 relative to the balanced harmonic maximum;
all remaining penalty terms are nonnegative. Geometric hypotheses forcing
these additional cuts are separate and are not assumed proved here.
-/

namespace Erdos142HarmonicPenalty
open Finset

def pairWeight (r j : ℕ) : ℝ := (harmonic j : ℝ)+(harmonic (r-j) : ℝ)

theorem rank_one_le_two {r : ℕ} (hr : 6≤r) : pairWeight r 1≤pairWeight r 2 := by
  have eq : r-1=(r-2)+1 := by omega
  have step := congrArg (fun q : ℚ => (q:ℝ)) (harmonic_succ (r-2))
  simp only [←eq,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast] at step
  have denominator : (2:ℝ)≤((r-1:ℕ):ℝ) := by exact_mod_cast (show 2≤r-1 by omega)
  have inverse := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) denominator
  simp only [one_div] at inverse
  dsimp only [pairWeight]
  norm_num [harmonic_succ,harmonic_zero]
  linarith

theorem balanced_gap_ge_twelfth {r : ℕ} (hr : 6≤r) :
    (1/12:ℝ) ≤ pairWeight r (r/2)-pairWeight r 2 := by
  have balanced : pairWeight r 3≤pairWeight r (r/2) :=
    Erdos142HarmonicCover.balanced_pair (by omega : 3≤r)
  have eq : r-2=(r-3)+1 := by omega
  have step := congrArg (fun q : ℚ => (q:ℝ)) (harmonic_succ (r-3))
  simp only [←eq,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast] at step
  have denominator : (4:ℝ)≤((r-2:ℕ):ℝ) := by exact_mod_cast (show 4≤r-2 by omega)
  have inverse := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) denominator
  simp only [one_div] at inverse
  have gain : (1/12:ℝ)≤pairWeight r 3-pairWeight r 2 := by
    dsimp only [pairWeight]
    norm_num [harmonic_succ,harmonic_zero]
    linarith
  linarith

theorem penalty_ge_gap {r : ℕ} (hr : 6≤r) :
    pairWeight r (r/2)-pairWeight r 2 ≤
      ∑ j : Fin ((r-1)/2),
        (pairWeight r (r/2)-max (pairWeight r (2*j.val+1)) (pairWeight r (2*j.val+2))) := by
  have nonnegative (j : Fin ((r-1)/2)) :
      0≤pairWeight r (r/2)-max (pairWeight r (2*j.val+1)) (pairWeight r (2*j.val+2)) := by
    have hj := j.isLt
    apply sub_nonneg.mpr
    exact max_le (Erdos142HarmonicCover.balanced_pair (by omega : 2*j.val+1≤r))
      (Erdos142HarmonicCover.balanced_pair (by omega : 2*j.val+2≤r))
  let first : Fin ((r-1)/2) := ⟨0,by omega⟩
  have h := single_le_sum (s:=(univ : Finset (Fin ((r-1)/2))))
    (fun j _ => nonnegative j) (mem_univ first)
  simpa [first,max_eq_right (rank_one_le_two hr)] using h

theorem penalty_ge_twelfth {r : ℕ} (hr : 6≤r) :
    (1/12:ℝ) ≤ ∑ j : Fin ((r-1)/2),
      (pairWeight r (r/2)-max (pairWeight r (2*j.val+1)) (pairWeight r (2*j.val+2))) :=
  (balanced_gap_ge_twelfth hr).trans (penalty_ge_gap hr)

theorem penalty_pos {r : ℕ} (hr : 6≤r) :
    0 < ∑ j : Fin ((r-1)/2),
      (pairWeight r (r/2)-max (pairWeight r (2*j.val+1)) (pairWeight r (2*j.val+2))) :=
  lt_of_lt_of_le (by norm_num : (0:ℝ)<1/12) (penalty_ge_twelfth hr)

end Erdos142HarmonicPenalty
