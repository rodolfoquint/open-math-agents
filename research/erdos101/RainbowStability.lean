import OMAReductions.R_Erdos101_erdos_101_R1
import Mathlib

/-!
# Stability of four rainbow classes at the pair-count bound

Desk note #217203 observed that the number of rainbow lines is bounded
by the product of any two class sizes. Here the exact number of missing
pairs is computed for each projection. A deficit in pair coverage, size
imbalance or unused points consumes the same global deficit n² − 16m,
where m is the number of rainbow lines. At equality all projections are
complete and all four class sizes agree.
-/

namespace RainbowStability

open EuclideanGeometry
open scoped Classical

lemma eq_of_single_on_line {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : (U.filter (fun p => p ∈ L)).card = 1)
    {x y : ℝ²} (hx : x ∈ U) (hy : y ∈ U) (hxL : x ∈ L) (hyL : y ∈ L) : x = y := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h
  have hx' : x ∈ U.filter (fun z => z ∈ L) := Finset.mem_filter.mpr ⟨hx,hxL⟩
  have hy' : y ∈ U.filter (fun z => z ∈ L) := Finset.mem_filter.mpr ⟨hy,hyL⟩
  rw [hp,Finset.mem_singleton] at hx' hy'
  exact hx'.trans hy'.symm

lemma covered_pairs {S U V : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hUV : Disjoint U V)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1) :
    ((U ×ˢ V).filter (fun pq => line[ℝ,pq.1,pq.2] ∈ B)).card = B.card := by
  classical
  let P := (U ×ˢ V).filter (fun e => line[ℝ,e.1,e.2] ∈ B)
  let ray (e : ℝ² × ℝ²) := line[ℝ,e.1,e.2]
  have him : P.image ray = B := by
    ext L
    constructor
    · rintro h
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp he).2
    · intro hL
      obtain ⟨hfour,hu,hv⟩ := hB L hL
      obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0 < (U.filter (fun p => p ∈ L)).card)
      obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0 < (V.filter (fun p => p ∈ L)).card)
      obtain ⟨hpU,hpL⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqV,hqL⟩ := Finset.mem_filter.mp hq
      have hpq : p ≠ q := fun he => Finset.disjoint_left.mp hUV hpU (he ▸ hqV)
      have he := OMA.R_Erdos101_erdos_101_R1.line_through hfour hpL hqL hpq
      exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hpU,hqV⟩,he.symm ▸ hL⟩,he⟩
  have hinj : Set.InjOn ray (P : Set _) := by
    intro e he f hf h
    obtain ⟨heUV,heB⟩ := Finset.mem_filter.mp he
    obtain ⟨hfUV,_⟩ := Finset.mem_filter.mp hf
    obtain ⟨heU,heV⟩ := Finset.mem_product.mp heUV
    obtain ⟨hfU,hfV⟩ := Finset.mem_product.mp hfUV
    obtain ⟨_,hU,hV⟩ := hB (ray e) heB
    apply Prod.ext
    · apply eq_of_single_on_line hU heU hfU (left_mem_affineSpan_pair ℝ e.1 e.2)
      rw [h]; exact left_mem_affineSpan_pair ℝ f.1 f.2
    · apply eq_of_single_on_line hV heV hfV (right_mem_affineSpan_pair ℝ e.1 e.2)
      rw [h]; exact right_mem_affineSpan_pair ℝ f.1 f.2
  change P.card = B.card
  rw [← him, Finset.card_image_of_injOn hinj]

theorem pair_deficit {n m a b c d : ℝ} (hn : a+b+c+d ≤ n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hac : m ≤ a*c) (had : m ≤ a*d)
    (hbc : m ≤ b*c) (hbd : m ≤ b*d) (hcd : m ≤ c*d) :
    (n-(a+b+c+d))^2 + (a-b)^2 + (c-d)^2 +
      4*((a*b-m)+(c*d-m)) + 2*((a*c-m)+(a*d-m)+(b*c-m)+(b*d-m)) ≤ n^2-16*m ∧
    (a-b)^2 + 4*(a*b-m) ≤ n^2-16*m := by
  have hnon : 0 ≤ a+b+c+d := by positivity
  have h := mul_nonneg (sub_nonneg.mpr hn) hnon
  constructor
  · nlinarith only [h]
  · nlinarith only [h, sq_nonneg (n-(a+b+c+d)), sq_nonneg (c-d),
      hac,had,hbc,hbd,hcd]

/-- For any choice of two colors, four times its number of missing pairs,
plus the square of its size imbalance, is bounded by n² − 16m. -/
theorem rainbow_stability {S U V W Z : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hsub : U ∪ V ∪ W ∪ Z ⊆ S)
    (huv : Disjoint U V) (huw : Disjoint U W) (huz : Disjoint U Z)
    (hvw : Disjoint V W) (hvz : Disjoint V Z) (hwz : Disjoint W Z)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1 ∧
      (W.filter (fun p => p ∈ L)).card = 1 ∧ (Z.filter (fun p => p ∈ L)).card = 1) :
    ((U.card : ℝ) - V.card)^2 +
      4*(((U ×ˢ V).filter (fun pq => line[ℝ,pq.1,pq.2] ∉ B)).card : ℝ) ≤
      (S.card : ℝ)^2 - 16*B.card := by
  classical
  have hsize : U.card + V.card + W.card + Z.card ≤ S.card := by
    have hdW : Disjoint (U ∪ V) W := Finset.disjoint_union_left.mpr ⟨huw,hvw⟩
    have hdZ : Disjoint (U ∪ V ∪ W) Z := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨huz,hvz⟩,hwz⟩
    have h := Finset.card_le_card hsub
    rwa [Finset.card_union_of_disjoint hdZ, Finset.card_union_of_disjoint hdW,
      Finset.card_union_of_disjoint huv] at h
  have sizes {X Y : Finset ℝ²} (hxy : Disjoint X Y)
      (hX : ∀ L ∈ B, (X.filter (fun p => p ∈ L)).card = 1)
      (hY : ∀ L ∈ B, (Y.filter (fun p => p ∈ L)).card = 1) :
      (B.card : ℝ) ≤ (X.card : ℝ)*Y.card := by
    have he := covered_pairs hxy (fun L hL => ⟨(hB L hL).1,hX L hL,hY L hL⟩)
    have le := Finset.card_le_card (Finset.filter_subset
      (fun pq : ℝ² × ℝ² => line[ℝ,pq.1,pq.2] ∈ B) (X ×ˢ Y))
    rw [he, Finset.card_product] at le
    exact_mod_cast le
  have u := fun L hL => (hB L hL).2.1
  have v := fun L hL => (hB L hL).2.2.1
  have w := fun L hL => (hB L hL).2.2.2.1
  have z := fun L hL => (hB L hL).2.2.2.2
  have he := covered_pairs huv (fun L hL => ⟨(hB L hL).1,u L hL,v L hL⟩)
  have h := Finset.card_filter_add_card_filter_not (s := U ×ˢ V)
    (fun pq => line[ℝ,pq.1,pq.2] ∈ B)
  rw [he,Finset.card_product] at h
  have h' : (B.card : ℝ) + ((U ×ˢ V).filter (fun pq => line[ℝ,pq.1,pq.2] ∉ B)).card =
      (U.card : ℝ)*V.card := by exact_mod_cast h
  have bound := (pair_deficit (by exact_mod_cast hsize : (U.card : ℝ)+V.card+W.card+Z.card ≤ S.card)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (sizes huw u w) (sizes huz u z) (sizes hvw v w)
    (sizes hvz v z) (sizes hwz w z)).2
  linarith only [bound,h']

/-- When n²=16m, each pair of colors has equal size and every pair
of differently colored points spans a rainbow line. -/
theorem equality_pair {S U V W Z : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hsub : U ∪ V ∪ W ∪ Z ⊆ S)
    (huv : Disjoint U V) (huw : Disjoint U W) (huz : Disjoint U Z)
    (hvw : Disjoint V W) (hvz : Disjoint V Z) (hwz : Disjoint W Z)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun p => p ∈ L)).card = 1 ∧ (V.filter (fun p => p ∈ L)).card = 1 ∧
      (W.filter (fun p => p ∈ L)).card = 1 ∧ (Z.filter (fun p => p ∈ L)).card = 1)
    (he : (S.card : ℝ)^2 = 16*B.card) :
    U.card = V.card ∧ ∀ x ∈ U, ∀ y ∈ V, line[ℝ,x,y] ∈ B := by
  classical
  let missing := (U ×ˢ V).filter (fun pq => line[ℝ,pq.1,pq.2] ∉ B)
  have h := rainbow_stability hsub huv huw huz hvw hvz hwz hB
  change ((U.card : ℝ)-V.card)^2 + 4*(missing.card : ℝ) ≤ (S.card : ℝ)^2-16*B.card at h
  have hn : 0 ≤ (missing.card : ℝ) := by positivity
  have hz : (missing.card : ℝ) = 0 := by nlinarith only [h,he,hn,sq_nonneg ((U.card : ℝ)-V.card)]
  have hempty := Finset.card_eq_zero.mp (show missing.card = 0 by exact_mod_cast hz)
  constructor
  · have hsq : ((U.card : ℝ)-V.card)^2 = 0 := by
      nlinarith only [h,he,hz,sq_nonneg ((U.card : ℝ)-V.card)]
    exact_mod_cast sub_eq_zero.mp ((sq_eq_zero_iff).mp hsq)
  · intro x hx y hy
    by_contra hab
    have hmem : (x,y) ∈ missing := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hab⟩
    simp [hempty] at hmem

end RainbowStability
