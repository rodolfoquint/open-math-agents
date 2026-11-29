import HarmonicPrice

namespace Erdos142HarmonicCover

theorem even_price {N : ℕ} (hN : 0 < N) (b : ℕ) :
    midpointBudget N (2*b) =
    (2*(N:ℝ)-1)*(harmonic b : ℝ) + (b:ℝ)/((b:ℝ)+1) := by
  unfold midpointBudget
  have div : 2*b/2=b := by omega
  rw [div,Nat.cast_sub (by omega : 1≤2*N)]
  push_cast
  ring

theorem odd_price {N : ℕ} (hN : 0 < N) (b : ℕ) :
    midpointBudget N (2*b+1) =
    (2*(N:ℝ)-1)*(harmonic b : ℝ) + ((N:ℝ)+b)/((b:ℝ)+1) := by
  unfold midpointBudget
  have div : (2*b+1)/2=b := by omega
  rw [div,Nat.cast_sub (by omega : 1≤2*N)]
  push_cast
  ring

end Erdos142HarmonicCover
