import Mathlib

/-! A finite fractional-cover rounding bound by harmonic greedy charging.
This is a formalization of the classical Lovász–Stein / Chvátal estimate,
not a new mathematical covering theorem.

References:
* L. Lovász, On the ratio of optimal integral and fractional covers,
  Discrete Mathematics 13 (1975), 383–390, doi:10.1016/0012-365X(75)90058-2.
* V. Chvátal, A Greedy Heuristic for the Set-Covering Problem,
  Mathematics of Operations Research 4 (1979), 233–235, doi:10.1287/moor.4.3.233.

The proof keeps the weighted harmonic potential for each remaining set,
rather than replacing all remaining set sizes by their maximum. -/

namespace HarmonicCover
open Finset

/-- Removing t points from a set of residual size at most m releases at
least t/m units of harmonic potential. -/
theorem harmonic_increment (b t m : ℕ) (hbm : b+t ≤ m) :
    (harmonic b : ℝ)+(t:ℝ)/m ≤ (harmonic (b+t):ℝ) := by
  induction t with
  | zero =>  simp
  | succ t ih =>
    have hprev := ih (by omega)
    have hinv : (1:ℝ)/m ≤ 1/(b+t+1:ℕ) := by
      apply one_div_le_one_div_of_le
      · positivity
      · exact_mod_cast hbm
    rw [← Nat.add_assoc, harmonic_succ]
    push_cast
    rw [add_div]
    push_cast at hinv
    simp only [one_div] at hinv ⊢
    linarith

/-- Weighted double counting of incidences with a finite set B. -/
theorem incidence_sum {α ι : Type*} [DecidableEq α]
    (B : Finset α) (I : Finset ι) (F : ι → Finset α) (w : ι → ℝ) :
    ∑ i ∈ I, w i*((B ∩ F i).card:ℝ) =
      ∑ x ∈ B, ∑ i ∈ I, if x ∈ F i then w i else 0 := by
  classical
  have each (i : ι) : w i*((B ∩ F i).card:ℝ) =
      ∑ x ∈ B, if x ∈ F i then w i else 0 := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter,mul_comm]
  simp_rw [each]
  exact sum_comm

/-- One maximum-residual greedy choice drops the harmonic potential by
at least one whenever the weights fractionally cover all remaining points. -/
theorem greedy_potential_drop {α ι : Type*} [DecidableEq α]
    (U : Finset α) (I : Finset ι) (F : ι → Finset α) (w : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (j : ι)
    (hm : 0  <  (U ∩ F j).card)
    (hmax : ∀ i ∈ I, (U ∩ F i).card ≤ (U ∩ F j).card)
    (cover : ∀ x ∈ U, 1 ≤ ∑ i ∈ I, if x ∈ F i then w i else 0) :
    1+(∑ i ∈ I,w i*(harmonic (((U\F j) ∩ F i).card):ℝ))  ≤
      ∑ i ∈ I,w i*(harmonic ((U ∩ F i).card):ℝ) := by
  classical
  let B := U ∩ F j
  let V := U\F j
  let m := B.card
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have count (i : ι) : (V ∩ F i).card+(B ∩ F i).card=(U ∩ F i).card := by
    have eq₁ : V ∩ F i = (U ∩ F i) \ F j := by
      ext x
      simp [V, and_assoc, and_left_comm, and_comm]
    have eq₂ : B ∩ F i = (U ∩ F i) ∩ F j := by
      ext x
      simp [B, and_comm]
    rw [eq₁, eq₂]
    exact card_sdiff_add_card_inter (U ∩ F i) (F j)
  have pointwise (i : ι) (hi : i ∈ I) :
      w i*(harmonic ((V ∩ F i).card):ℝ)+
        w i*((B ∩ F i).card:ℝ)/m ≤ w i*(harmonic ((U ∩ F i).card):ℝ) := by
    have h := harmonic_increment (V ∩ F i).card (B ∩ F i).card m
      (by rw [count]; exact hmax i hi)
    rw [count] at h
    have weighted := mul_le_mul_of_nonneg_left h (hw i hi)
    simpa only [mul_add,mul_div_assoc] using weighted
  have drop := sum_le_sum pointwise
  rw [sum_add_distrib,← sum_div] at drop
  have incidence : (m:ℝ) ≤ ∑ i ∈ I,w i*((B ∩ F i).card:ℝ) := by
    rw [incidence_sum]
    calc
      (m:ℝ)=∑ _x ∈ B,(1:ℝ) := by simp [m]
      _  ≤  _ := sum_le_sum (fun x hx =>  cover x (mem_inter.mp hx).1)
  have one : (1:ℝ) ≤ (∑ i ∈ I,w i*((B ∩ F i).card:ℝ))/m := by
    apply (le_div_iff₀ hmr).mpr
    simpa using incidence
  change 1+(∑ i ∈ I,w i*(harmonic ((V ∩ F i).card):ℝ)) ≤ _
  linarith

/-- Integral cover bounded by the exact weighted harmonic potential.
The selected family is a subset of the original finite index set. -/
theorem exists_cover_potential {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (I : Finset ι) (F : ι → Finset α) (w : ι → ℝ)
    (hw : ∀ i ∈ I,0 ≤ w i)
    (cover : ∀ x ∈ U,1 ≤ ∑ i ∈ I,if x ∈ F i then w i else 0) :
    ∃ J ⊆ I, U ⊆ J.biUnion F ∧
      (J.card:ℝ) ≤ ∑ i ∈ I,w i*(harmonic ((U ∩ F i).card):ℝ) := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases empty : U=∅
    · subst U
      exact ⟨∅,empty_subset _,by simp,by simp⟩
    have hits {x : α} (hx : x ∈ U) : ∃ i ∈ I,x ∈ F i := by
      by_contra! miss
      have zero : (∑ i ∈ I,if x ∈ F i then w i else 0)=0 :=
        sum_eq_zero (fun i hi =>  if_neg (miss i hi))
      have := cover x hx
      linarith
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
    obtain ⟨i₀,hi₀,hxi₀⟩ := hits hx
    obtain ⟨j,hj,hmax⟩ := exists_max_image I (fun i =>  (U ∩ F i).card) ⟨i₀,hi₀⟩
    have hm : 0  <  (U ∩ F j).card :=
      lt_of_lt_of_le (card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,hxi₀⟩⟩) (hmax i₀ hi₀)
    have smaller : U\F j ⊂ U := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
      intro eq
      obtain ⟨y,hy⟩ := card_pos.mp hm
      have hyV : y ∈ U\F j := by
        rw [eq]
        exact (mem_inter.mp hy).1
      exact (mem_sdiff.mp hyV).2 (mem_inter.mp hy).2
    obtain ⟨J,hJI,hJU,hsize⟩ := ih (U\F j) smaller
      (fun y hy =>  cover y (mem_sdiff.mp hy).1)
    refine ⟨insert j J,insert_subset hj hJI,?_,?_⟩
    · intro y hy
      by_cases hyj : y ∈ F j
      · exact mem_biUnion.mpr ⟨j,mem_insert_self _ _,hyj⟩
      · obtain ⟨i,hi,hyi⟩ := mem_biUnion.mp (hJU (mem_sdiff.mpr ⟨hy,hyj⟩))
        exact mem_biUnion.mpr ⟨i,mem_insert_of_mem hi,hyi⟩
    · have step := greedy_potential_drop U I F w hw j hm hmax cover
      have card : ((insert j J).card:ℝ) ≤ (J.card:ℝ)+1 := by
        exact_mod_cast card_insert_le j J
      linarith

/-- Uniform incidence gives the sum of the individual harmonic sizes, without
replacing them by a maximum. Empty target sets are allowed. -/
theorem regular_harmonic_cover {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (I : Finset ι) (F : ι → Finset α)
    {r : ℕ} (hr : 0 < r)
    (hinc : ∀ x ∈ U, r ≤ (I.filter (fun i => x ∈ F i)).card) :
    ∃ J ⊆ I, U ⊆ J.biUnion F ∧
      (J.card : ℝ) * r ≤ ∑ i ∈ I, (harmonic ((U ∩ F i).card) : ℝ) := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have cover (x : α) (hx : x ∈ U) :
      (1 : ℝ) ≤ ∑ i ∈ I, if x ∈ F i then 1 / (r : ℝ) else 0 := by
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul]
    rw [mul_one_div]
    apply (le_div_iff₀ hrR).mpr
    simpa using (show (r : ℝ) ≤ ((I.filter (fun i => x ∈ F i)).card : ℝ) by
      exact_mod_cast hinc x hx)
  obtain ⟨J, hJI, hJU, hj⟩ := exists_cover_potential U I F (fun _ => 1 / (r : ℝ))
    (fun _ _ => by positivity) cover
  refine ⟨J, hJI, hJU, ?_⟩
  have potential : (∑ i ∈ I, (1 / (r : ℝ)) * (harmonic ((U ∩ F i).card) : ℝ)) =
      (∑ i ∈ I, (harmonic ((U ∩ F i).card) : ℝ)) / r := by
    simp_rw [one_div_mul_eq_div]
    exact (sum_div _ _ _).symm
  rw [potential] at hj
  exact (le_div_iff₀ hrR).mp hj

/-- Monotonicity of the rational harmonic numbers after casting to the reals. -/
theorem harmonic_mono {a b : ℕ} (hab : a ≤ b) :
    (harmonic a : ℝ) ≤ (harmonic b : ℝ) := by
  have h := harmonic_increment a (b - a) b (by omega)
  rw [Nat.add_sub_of_le hab] at h
  have hn : (0 : ℝ) ≤ (b - a : ℕ) / (b : ℝ) := by positivity
  linarith

/-- The usual maximum-size specialization of harmonic greedy rounding. -/
theorem regular_harmonic_cover_max {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (U : Finset α) (I : Finset ι) (F : ι → Finset α)
    {r s : ℕ} (hr : 0 < r)
    (hinc : ∀ x ∈ U, r ≤ (I.filter (fun i => x ∈ F i)).card)
    (hsize : ∀ i ∈ I, (U ∩ F i).card ≤ s) :
    ∃ J ⊆ I, U ⊆ J.biUnion F ∧
      (J.card : ℝ) * r ≤ I.card * (harmonic s : ℝ) := by
  obtain ⟨J, hJI, hJU, hj⟩ := regular_harmonic_cover U I F hr hinc
  refine ⟨J, hJI, hJU, hj.trans ?_⟩
  calc
    _ ≤ ∑ _i ∈ I, (harmonic s : ℝ) :=
      sum_le_sum (fun i hi => harmonic_mono (hsize i hi))
    _ = _ := by simp

end HarmonicCover
