import SpanTranslationIncidence
import HarmonicCover
import HarmonicTangent
import LengthCover

/-!
# Harmonic covers with independent source and target spans

Apply classical Lovász–Stein / Chvátal harmonic greedy charging to the
N+m-1 clipped translates of an extremizer in [1,m], covering [1,N]. The
individual harmonic sizes have exact total incidence N*|A|. The affine
tangent at an arbitrary natural b therefore gives an explicit cover cost.
The original extremizer and progression transport are the credited project
APIs in `LengthCover` and `TranslationAdapter`; no new extremal theorem is
assumed or asserted. Source and target spans need not be ordered.
-/

namespace Erdos142SpanTranslation
open Finset Erdos142

noncomputable def harmonicBudget (N m r b : ℕ) : ℝ :=
  ((N+m-1 : ℕ) : ℝ) * (harmonic b : ℝ) +
    ((N : ℝ)*r - ((N+m-1 : ℕ) : ℝ)*b) / ((b : ℝ)+1)

theorem charged_selection {N m : ℕ} {A : Finset ℕ}
    (sub : A ⊆ Icc 1 m) (pos : 0 < A.card) :
    ∃ T : Finset (Fin (N+m-1)), Icc 1 N ⊆ T.biUnion (family N m A) ∧
      (T.card : ℝ)*A.card ≤
        ∑ i : Fin (N+m-1), (harmonic (family N m A i).card : ℝ) := by
  obtain ⟨T, _, cover, bound⟩ := HarmonicCover.regular_harmonic_cover (Icc 1 N)
    (univ : Finset (Fin (N+m-1))) (family N m A) pos
    (fun _ hx => (incidence_eq sub hx).ge)
  have same (i : Fin (N+m-1)) : Icc 1 N ∩ family N m A i = family N m A i :=
    inter_eq_right.mpr (subset_interval ..)
  exact ⟨T, cover, by simpa only [same] using bound⟩

theorem price_of_total {N m r t : ℕ} (sizes : Fin (N+m-1) → ℕ)
    (total : ∑ i, sizes i = N*r)
    (charge : (t : ℝ)*r ≤ ∑ i, (harmonic (sizes i) : ℝ)) (b : ℕ) :
    (t : ℝ)*r ≤ harmonicBudget N m r b := by
  have bound := Erdos142HarmonicCover.sum_tangent univ sizes b
  simp only [card_univ, Fintype.card_fin, total, Nat.cast_mul] at bound
  have scaled := (mul_le_mul_of_nonneg_left charge
    (show 0 ≤ (b : ℝ)+1 by positivity)).trans bound
  have pos : 0 < (b : ℝ)+1 := by positivity
  dsimp [harmonicBudget]
  rw [add_comm _ (_ / _), ← sub_le_iff_le_add]
  apply (le_div_iff₀ pos).mpr
  nlinarith only [scaled]

theorem selected_shifts {N m : ℕ} {A : Finset ℕ} {T : Finset (Fin (N+m-1))}
    (covers : Icc 1 N ⊆ T.biUnion (family N m A)) :
    ∃ s z : ℕ → ℕ, ∀ x ∈ Icc 1 N, ∃ i < T.card, ∃ y ∈ A, x+s i = y+z i := by
  classical
  let e : ↥T ≃ Fin T.card := Fintype.equivFinOfCardEq (by simp)
  let off (i : ℕ) := if hi : i < T.card then (e.symm ⟨i, hi⟩).val.val+1 else 0
  refine ⟨fun _ => m, off, ?_⟩
  intro x hx
  obtain ⟨i, hi, hx'⟩ := mem_biUnion.mp (covers hx)
  obtain ⟨y, hy, shift⟩ := (member_iff.mp hx').2
  let a : ↥T := ⟨i, hi⟩
  refine ⟨(e a).val, (e a).isLt, y, hy, ?_⟩
  simpa [off, (e a).isLt, a] using shift

/-- A nonempty progression-free source in its own interval covers an arbitrary
other interval with the stated harmonic cost. -/
theorem harmonic_cover {N m k : ℕ} (hk : 1 < k) {A : Finset ℕ}
    (sub : A ⊆ Icc 1 m) (pos : 0 < A.card)
    (free : (A : Set ℕ).IsAPOfLengthFree k) (b : ℕ) :
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 N ∧ (B i : Set ℕ).IsAPOfLengthFree k) ∧
      (t : ℝ)*A.card ≤ harmonicBudget N m A.card b := by
  obtain ⟨T, covers, charge⟩ := charged_selection (N := N) sub pos
  have price := price_of_total (fun i => (family N m A i).card) (sum_card sub) charge b
  obtain ⟨s, z, shifts⟩ := selected_shifts covers
  obtain ⟨B, coversB, freeB⟩ := Erdos142TranslatedFamily.translated_sets hk free shifts
  exact ⟨T.card, B, coversB, freeB, price⟩

/-- The source is an extremizer in [1,m]; there is no condition m≤N. -/
theorem harmonic_length_cost {N m k : ℕ} (hm : 1 ≤ m) (hk : 1 < k) (b : ℕ) :
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 N ∧ (B i : Set ℕ).IsAPOfLengthFree k) ∧
      (t : ℝ)*(r k m : ℝ) ≤ harmonicBudget N m (r k m) b := by
  obtain ⟨A, sub, free, size⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1.extremizer hk m
  have pos : 0 < A.card := size.symm ▸ Erdos142TranslatedFamily.extremizer_positive hm hk
  simpa only [size] using harmonic_cover (N := N) hk sub pos free b

/-- Choosing the tangent at the floor of the exact average translate size. -/
theorem harmonic_average_cost {N m k : ℕ} (hm : 1 ≤ m) (hk : 1 < k) :
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 N ∧ (B i : Set ℕ).IsAPOfLengthFree k) ∧
      (t : ℝ)*(r k m : ℝ) ≤ harmonicBudget N m (r k m) (N*(r k m)/(N+m-1)) :=
  harmonic_length_cost hm hk _

end Erdos142SpanTranslation
