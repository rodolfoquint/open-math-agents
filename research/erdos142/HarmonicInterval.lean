import HarmonicCover
import TranslateCharge
import CoverPalette

/-!
# Harmonic translated covers for progression-free extremizers

Use the classical greedy fractional-cover estimate of Lovász and Chvátal.
For the family of all 2N-1 clipped translates, exact point incidence gives
uniform fractional weights. Bounding the sum of the individual harmonic
numbers at the average translate size yields the midpoint budget.
-/
namespace Erdos142HarmonicCover
open Finset Erdos142 Erdos142TranslatedFamily Erdos142TranslationIncidence

theorem charged_selection {N : ℕ} {A : Finset ℕ}
    (sub : A ⊆ Icc 1 N) (pos : 0 < A.card) :
    ∃ T : Finset (Fin (2*N-1)), Icc 1 N ⊆ T.biUnion (family N A) ∧
      (T.card:ℝ)*A.card ≤ ∑ i : Fin (2*N-1), (harmonic (family N A i).card : ℝ) := by
  obtain ⟨T,_,cover,bound⟩ := HarmonicCover.regular_harmonic_cover (Icc 1 N)
    (univ : Finset (Fin (2*N-1))) (family N A) pos
    (fun _ hx => (incidence_eq sub hx).ge)
  have same (i : Fin (2*N-1)) : Icc 1 N ∩ family N A i = family N A i :=
    inter_eq_right.mpr (subset_interval ..)
  exact ⟨T,cover,by simpa only [same] using bound⟩

theorem harmonic_length_cost {N k : ℕ} (hN : 1≤N) (hk : 1<k) :
    LengthCost k N (midpointBudget N (r k N)) :=
  midpoint_of_charged_shifts hN hk (fun _ sub pos => charged_selection sub pos)

theorem harmonic_augmentation {N q k : ℕ} (hN : 1≤N)
    (capacity : midpointBudget N (r 3 N) ≤ ((q*k:ℕ):ℝ)*(r 3 N : ℝ))
    {M S : Finset ℕ} (hm : M⊆Icc 1 N) (hs : S⊆Icc 1 N \ M) (hne : S.Nonempty) :
    ∃ U ⊆ M∪S, M.card<U.card ∧ ∃ p : ℕ → Fin q × Fin k, ∀ a d : ℕ, 0<d →
      ({a,a+d,a+2*d}:Finset ℕ) ⊆ U →
      ¬∃ i, ∀ v∈({a,a+d,a+2*d}:Finset ℕ), p v=i := by
  obtain ⟨_,B,cover,free,price⟩ := harmonic_length_cost hN (by decide : 1<3)
  have pos : (0:ℝ)<r 3 N := by exact_mod_cast three_extremizer_pos hN
  exact Erdos142CoverPalette.augment_of_cover_cost hN B cover (fun i => (free i).2)
    pos price capacity hm hs hne

end Erdos142HarmonicCover
