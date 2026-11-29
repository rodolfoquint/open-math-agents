import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1
import Mathlib

/-!
# Counterexample to the pointwise hypothesis of reduction #51385

The canonical hypothesis asserts the displayed estimate for every natural j.
At j = 1 it would give r_3(4) ≤ 1, whereas the two-point set {1, 2}
contains no three-term progression and lies in [1, 4].

Credit: @zangetsu787 for the canonical #51385 reduction; the public
`card_le_maxCard` helper is reused unchanged from its registered R2 ancestor.
This theorem concerns the individual hypothesis of #51385. The project’s
registered-step checker currently accepts proofs of the stated proposition.
The negation is recorded here as a kernel-checked research result.
-/

open Erdos142

theorem OMA.disproof :
    ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1.H1 := by
  let S : Finset ℕ := {1, 2}
  have hfree : (S : Set ℕ).IsAPOfLengthFree 3 := by
    intro t ht hap
    have hcard := Set.encard_mono ht
    have hapcard := hap.card
    simp only [ENat.card_coe_set_eq] at hapcard
    rw [hapcard, Set.encard_coe_eq_coe_finsetCard] at hcard
    norm_num [S] at hcard
  have hlo : 2 ≤ r 3 4 := by
    have h := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard
      (k := 3) (N := 4) (S := S)
      (by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> decide) hfree
    simpa [S] using h
  intro h
  have h1 := h 1
  norm_num at h1
  have hreal : (2 : ℝ) ≤ (r 3 4 : ℝ) := by exact_mod_cast hlo
  nlinarith
