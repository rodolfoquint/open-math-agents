import Mathlib

/-!
# Harmonic sums with a prescribed total incidence

For integer column sizes, the tangent line through the consecutive values
H_b and H_(b+1) dominates every H_s. In the sum of harmonic costs this
retains the total number of incidences instead of replacing every size by
the maximum. The argument uses Mathlib's rational harmonic numbers.
-/
namespace Erdos142HarmonicCover
open Finset

theorem tangent (s b : ℕ) :
    ((b:ℝ)+1)*(harmonic s : ℝ) ≤ ((b:ℝ)+1)*(harmonic b : ℝ)+(s:ℝ)-b := by
  let g (m : ℕ) := ((b:ℝ)+1)*(harmonic m : ℝ)-m
  have increment (j : ℕ) : g (j+1)-g j=((b:ℝ)+1)/((j:ℝ)+1)-1 := by
    simp only [g,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    ring
  suffices h : g s ≤ g b by dsimp [g] at h; linarith
  by_cases h : s ≤ b
  · have climb (j : ℕ) (hj : s≤j) : j≤b → g s≤g j := by
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih =>
        intro upper
        have cmp : (1:ℝ) ≤ ((b:ℝ)+1)/((j:ℝ)+1) :=
          (le_div_iff₀ (by positivity)).mpr (by
            simp only [one_mul]
            exact_mod_cast (show j+1≤b+1 by omega))
        have prev := ih (by omega)
        linarith [increment j]
    exact climb b h le_rfl
  · have hj : b ≤ s := by omega
    clear h
    induction s, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have cmp : ((b:ℝ)+1)/((j:ℝ)+1) ≤ 1 :=
        (div_le_iff₀ (by positivity)).mpr (by
          simp only [one_mul]
          exact_mod_cast (show b+1≤j+1 by omega))
      linarith [increment j]

theorem sum_tangent {ι : Type*} (I : Finset ι) (sizes : ι → ℕ) (b : ℕ) :
    ((b:ℝ)+1)*(∑ i ∈ I, (harmonic (sizes i) : ℝ)) ≤
      (I.card:ℝ)*(((b:ℝ)+1)*(harmonic b : ℝ)) + (∑ i∈I, sizes i : ℕ) - (I.card:ℝ)*b := by
  have le := sum_le_sum (s:=I) (fun i _ => tangent (sizes i) b)
  simpa [sum_mul,mul_sum,sum_sub_distrib,sum_add_distrib] using le

end Erdos142HarmonicCover
