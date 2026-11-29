import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1

/-!
# From translated extremizers to an indexed cover by progression-free sets

Use @maz777's registered extremizer and @Pixelstorm44's translated-cover
representation. Each translated class is intersected with the actual interval.
Membership pulls a positive progression back to the original extremizer.
-/
namespace Erdos142TranslatedFamily
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)

theorem three_extremizer_pos {N : ℕ} (hN : 1 ≤ N) : 0 < r 3 N := by
  have sub : ({1}:Finset ℕ) ⊆ Icc 1 N := by simpa using hN
  have free : (({1}:Finset ℕ): Set ℕ).IsAPOfLengthFree 3 := by
    apply free_of_noAP (by decide)
    rintro ⟨a,d,hd,terms⟩
    have ha := terms 0 (by decide)
    have hb := terms 1 (by decide)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul,mem_singleton] at ha hb
    omega
  have le := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard sub free
  change 1 ≤ Set.IsAPOfLengthFree.maxCard 3 N
  simpa using le

theorem translated_sets {N k t : ℕ} (hk : 1 < k) {A : Finset ℕ}
    (free : (A : Set ℕ).IsAPOfLengthFree k)
    {s z : ℕ → ℕ} (coverage : ∀ x ∈ Icc 1 N, ∃ i < t, ∃ y ∈ A, x+s i = y+z i) :
    ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
      ∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  classical
  let B (i : Fin t) := (Icc 1 N).filter (fun x => ∃ y ∈ A, x+s i=y+z i)
  refine ⟨B,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,y,hy,eq⟩ := coverage x hx
    exact mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,mem_filter.mpr ⟨hx,y,hy,eq⟩⟩
  · intro i
    refine ⟨filter_subset ..,free_of_noAP hk ?_⟩
    rintro ⟨a,d,hd,points⟩
    have start : a ∈ B i := by simpa using points 0 (by omega)
    obtain ⟨b,hb,base⟩ := (mem_filter.mp start).2
    apply no_positive_step hk free
    refine ⟨b,d,hd,?_⟩
    intro m hm
    obtain ⟨v,hv,eq⟩ := (mem_filter.mp (points m hm)).2
    have same : b+m*d=v := by omega
    exact same ▸ hv

theorem extremal_cover_of_shifts {N : ℕ} (hN : 2≤N) {budget : ℝ}
    (shifts : ∀ A : Finset ℕ, A ⊆ Icc 1 N → 0<A.card → A.card=r 3 N →
      ∃ t : ℕ, ∃ s z : ℕ → ℕ, (t:ℝ)*A.card ≤ budget ∧
        ∀ x ∈ Icc 1 N, ∃ i<t, ∃ y∈A, x+s i=y+z i) :
    ∃ t : ℕ, ∃ B : Fin t → Finset ℕ, Icc 1 N ⊆ univ.biUnion B ∧
      (∀ i, B i ⊆ Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (t:ℝ)*(r 3 N : ℝ) ≤ budget := by
  obtain ⟨A,sub,free,size⟩ := extremizer (by decide : 1<3) N
  obtain ⟨t,s,z,cost,covers⟩ := shifts A sub (size.symm ▸ three_extremizer_pos (by omega)) size
  obtain ⟨B,contains,proper⟩ := translated_sets (by decide : 1<3) free covers
  exact ⟨t,B,contains,proper,size ▸ cost⟩

end Erdos142TranslatedFamily
