import HarmonicTangent

/-!
# Translating the harmonic cost into a bound in terms of N and r alone

Let a covering algorithm charge each of 2N-1 possible translations its own
harmonic number, and let the column sizes have total Nr. Comparison with
any tangent at an integer b gives an explicit budget. The midpoint b=r/2
is natural because the average column size is Nr/(2N-1).
-/
namespace Erdos142HarmonicCover
open Finset

noncomputable def midpointBudget (N r : ℕ) : ℝ :=
  let b := r/2
  ((2*N-1:ℕ):ℝ)*(harmonic b : ℝ) +
    ((N:ℝ)*r-((2*N-1:ℕ):ℝ)*b)/((b:ℝ)+1)

theorem price_of_total {ι : Type*} (I : Finset ι) (sizes : ι → ℕ)
    {t r N : ℕ} (count : I.card=2*N-1) (total : ∑ i∈I, sizes i = N*r)
    (charge : (t:ℝ)*r ≤ ∑ i∈I, (harmonic (sizes i):ℝ)) (b : ℕ) :
    (t:ℝ)*r ≤ ((2*N-1:ℕ):ℝ)*(harmonic b : ℝ) +
      ((N:ℝ)*r-((2*N-1:ℕ):ℝ)*b)/((b:ℝ)+1) := by
  have bound := sum_tangent I sizes b
  rw [count,total,Nat.cast_mul] at bound
  have scaled := (mul_le_mul_of_nonneg_left charge (show 0≤(b:ℝ)+1 by positivity)).trans bound
  have pos : 0<(b:ℝ)+1 := by positivity
  rw [add_comm _ (_ / _),← sub_le_iff_le_add]
  apply (le_div_iff₀ pos).mpr
  nlinarith only [scaled]

theorem price_at_midpoint {ι : Type*} (I : Finset ι) (sizes : ι → ℕ)
    {t r N : ℕ} (count : I.card=2*N-1) (total : ∑ i∈I, sizes i=N*r)
    (charge : (t:ℝ)*r ≤ ∑ i∈I, (harmonic (sizes i):ℝ)) :
    (t:ℝ)*r ≤ midpointBudget N r :=
  price_of_total I sizes count total charge (r/2)

end Erdos142HarmonicCover
