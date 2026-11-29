import SparseCharge
import HarmonicInterval

/-!
# Translated interval covers from three-term-progression-free extremizers

The rank accounting for a triple-free source applies directly to an extremizer.
The resulting color budget suffices for an augmentation on the registered desk.
-/
namespace Erdos142SparseGaps
open Finset Erdos142 Erdos142TranslatedFamily Erdos142HarmonicCover
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1 (extremizer)

theorem sparse_length_cost {N : ℕ} (hN : 1≤N) :
    LengthCost 3 N (sparseBudget N (r 3 N)) := by
  obtain ⟨A,sub,free,size⟩ := extremizer (by decide : 1<3) N
  have pos : 0<A.card := size.symm ▸ three_extremizer_pos hN
  obtain ⟨T,cover,charge⟩ := charged_selection sub pos
  have price := charge.trans (sparse_charge sub (card_pos.mp pos) free)
  obtain ⟨_,_,covers⟩ := selected_shifts cover
  obtain ⟨B,contains,proper⟩ := translated_sets (by decide : 1<3) free covers
  exact ⟨T.card,B,contains,proper,size ▸ price⟩

theorem sparse_augmentation {N q k : ℕ} (hN : 1≤N)
    (capacity : sparseBudget N (r 3 N) ≤ ((q*k:ℕ):ℝ)*(r 3 N : ℝ))
    {M S : Finset ℕ} (hm : M⊆Icc 1 N) (hs : S⊆Icc 1 N \ M) (hne : S.Nonempty) :
    ∃ U ⊆ M∪S, M.card<U.card ∧ ∃ p : ℕ → Fin q × Fin k, ∀ a d : ℕ, 0<d →
      ({a,a+d,a+2*d}:Finset ℕ) ⊆ U →
      ¬∃ i, ∀ v∈({a,a+d,a+2*d}:Finset ℕ), p v=i := by
  obtain ⟨_,B,cover,free,price⟩ := sparse_length_cost hN
  have pos : (0:ℝ)<r 3 N := by exact_mod_cast three_extremizer_pos hN
  exact Erdos142CoverPalette.augment_of_cover_cost hN B cover (fun i => (free i).2)
    pos price capacity hm hs hne

end Erdos142SparseGaps
