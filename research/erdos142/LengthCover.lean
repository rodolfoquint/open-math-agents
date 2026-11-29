import TranslatedBudget

/-!
# Translated covers for all progression lengths at least two

The same shifts used for the three-term covering problem work for a
k-term extremizer since translations preserve both the positive step and
the number of terms. This also gives a cost for four-term-free colorings.
-/
namespace Erdos142TranslatedFamily
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1 (extremizer)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

def LengthCost (k N : ℕ) (budget : ℝ) : Prop :=
  ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
    (∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree k) ∧
    (t:ℝ)*(r k N : ℝ) ≤ budget

theorem extremizer_positive {N k : ℕ} (hN : 1≤N) (hk : 1<k) : 0<r k N := by
  have sub : ({1}:Finset ℕ) ⊆ Icc 1 N := by simpa using hN
  have free : (({1}:Finset ℕ):Set ℕ).IsAPOfLengthFree k := by
    apply free_of_noAP hk
    rintro ⟨a,d,hd,terms⟩
    have ha := terms 0 (by omega)
    have hb := terms 1 hk
    simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul,mem_singleton] at ha hb
    omega
  change 1≤Set.IsAPOfLengthFree.maxCard k N
  simpa using OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard sub free

theorem length_cost_of_shifts {N k : ℕ} (hN : 1≤N) (hk : 1<k) {budget : ℝ}
    (shifts : ∀ A : Finset ℕ, A ⊆ Icc 1 N → 0<A.card → A.card=r k N →
      ∃ t : ℕ, ∃ s z : ℕ → ℕ, (t:ℝ)*A.card ≤ budget ∧
        ∀ x ∈ Icc 1 N, ∃ i<t, ∃ y∈A, x+s i=y+z i) :
    LengthCost k N budget := by
  obtain ⟨A,sub,free,size⟩ := extremizer hk N
  obtain ⟨t,_,_,cost,covers⟩ := shifts A sub (size.symm ▸ extremizer_positive hN hk) size
  obtain ⟨B,contains,proper⟩ := translated_sets hk free covers
  exact ⟨t,B,contains,proper,size ▸ cost⟩

theorem length_floor_cost {N k : ℕ} (hN : 2≤N) (hk : 1<k) :
    LengthCost k N (2*(N:ℝ)*Real.log N + r k N) := by
  apply length_cost_of_shifts (by omega) hk
  intro A sub pos size
  rw [← size]
  exact TranslatedExtremizer.cover_sharp hN sub pos

end Erdos142TranslatedFamily
