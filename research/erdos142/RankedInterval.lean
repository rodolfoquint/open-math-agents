import HarmonicTranslationEnvelope
import HarmonicInterval

/-!
# A translated cover that accounts for every interior rank of an extremizer
-/
namespace Erdos142SparseGaps
open Finset Erdos142 Erdos142TranslatedFamily Erdos142TranslationIncidence Erdos142HarmonicCover

noncomputable def rankBudget (N r : ℕ) : ℝ :=
  (harmonic r : ℝ) + 2*(∑ j : Fin (r-1), (harmonic (j.val+1) : ℝ)) +
    ((N-r:ℕ):ℝ)*((harmonic (r/2) : ℝ)+(harmonic (r-r/2) : ℝ))

theorem ranked_length_cost {N k : ℕ} (hN : 1≤N) (hk : 1<k) :
    LengthCost k N (rankBudget N (r k N)) := by
  apply length_cost_of_shifts hN hk
  intro A sub pos size
  obtain ⟨T,cover,charge⟩ := charged_selection sub pos
  have price := charge.trans (harmonic_rank_envelope sub (card_pos.mp pos))
  obtain ⟨s,z,covers⟩ := selected_shifts cover
  exact ⟨T.card,s,z,size ▸ price,covers⟩

end Erdos142SparseGaps
