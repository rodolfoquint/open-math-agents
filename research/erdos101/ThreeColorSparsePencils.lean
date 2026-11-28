import SparsePencils

/-!
# Four dense color classes and a sparse family of rainbow lines

For any fixed r>0, choose r anchors of each of three colors and an
arbitrarily large class of centers. Each prescribed line meets each of
the four colors once. Each color occupies at least 1/(6r+2) of the
configuration, while a bounded-degree curve can capture an arbitrarily
small fraction of the configuration among its centers. The number of
rainbow lines grows linearly with the number of points. Desk notes
#205745, #205899 and #210641 give the underlying fixed-pencil example.
-/

namespace ThreeAnchorColors
open EuclideanGeometry
open scoped Classical

variable {α : Type*} [DecidableEq α]

def rotate (c : Fin 3) (j : Fin 2) : Fin 3 := c + if j = 0 then 1 else 2

noncomputable def group (X A : Finset α) (color : α → Fin 3)
    (f : (α × α) × Fin 2 → α) (i : Fin 3) : Finset α :=
  A.filter (fun a => color a = i) ∪
    ((((X ×ˢ A) ×ˢ (Finset.univ : Finset (Fin 2))).filter
      (fun e => rotate (color e.1.2) e.2 = i)).image f)

theorem group_subset (X A : Finset α) (color : α → Fin 3)
    (f : (α × α) × Fin 2 → α) (i : Fin 3) :
    group X A color f i ⊆ (X ∪ A) ∪ (((X ×ˢ A) ×ˢ Finset.univ).image f) := by
  intro x hx
  rcases Finset.mem_union.mp hx with ha | hf
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp ha).1)
  · exact Finset.mem_union_right _ (Finset.image_subset_image (Finset.filter_subset _ _) hf)

theorem anchor_mem_group (X A : Finset α) (color : α → Fin 3)
    (f : (α × α) × Fin 2 → α)
    (hfresh : Disjoint (X ∪ A) (((X ×ˢ A) ×ˢ Finset.univ).image f))
    {a : α} (ha : a ∈ A) (i : Fin 3) :
    a ∈ group X A color f i ↔ color a = i := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact False.elim (Finset.disjoint_left.mp hfresh (Finset.mem_union_right _ ha)
        (Finset.image_subset_image (Finset.filter_subset _ _) h))
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha,h⟩)

theorem filler_mem_group (X A : Finset α) (color : α → Fin 3)
    (f : (α × α) × Fin 2 → α)
    (hinj : Set.InjOn f (↑((X ×ˢ A) ×ˢ (Finset.univ : Finset (Fin 2)))))
    (hfresh : Disjoint (X ∪ A) (((X ×ˢ A) ×ˢ Finset.univ).image f))
    {e : (α × α) × Fin 2} (he : e ∈ (X ×ˢ A) ×ˢ Finset.univ) (i : Fin 3) :
    f e ∈ group X A color f i ↔ rotate (color e.1.2) e.2 = i := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact False.elim (Finset.disjoint_left.mp hfresh
        (Finset.mem_union_right _ (Finset.mem_filter.mp h).1) (Finset.mem_image.mpr ⟨e,he,rfl⟩))
    · obtain ⟨j,hj,hje⟩ := Finset.mem_image.mp h
      obtain ⟨hjI,hjc⟩ := Finset.mem_filter.mp hj
      have hje' := hinj hjI he hje
      simpa only [hje'] using hjc
  · intro h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,h⟩,rfl⟩)

theorem center_not_group (X A : Finset α) (hXA : Disjoint X A) (color : α → Fin 3)
    (f : (α × α) × Fin 2 → α)
    (hfresh : Disjoint (X ∪ A) (((X ×ˢ A) ×ˢ Finset.univ).image f))
    {x : α} (hx : x ∈ X) (i : Fin 3) : x ∉ group X A color f i := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact Finset.disjoint_left.mp hXA hx (Finset.mem_filter.mp h).1
  · exact Finset.disjoint_left.mp hfresh (Finset.mem_union_left _ hx)
      (Finset.image_subset_image (Finset.filter_subset _ _) h)

theorem groups_pairwise (X A : Finset α) (color : α → Fin 3)
    (f : (α × α) × Fin 2 → α)
    (hinj : Set.InjOn f (↑((X ×ˢ A) ×ˢ (Finset.univ : Finset (Fin 2)))))
    (hfresh : Disjoint (X ∪ A) (((X ×ˢ A) ×ˢ Finset.univ).image f)) :
    ∀ i j, i ≠ j → Disjoint (group X A color f i) (group X A color f j) := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro x hxi hxj
  rcases Finset.mem_union.mp hxi with hA | hf
  · have ha := (Finset.mem_filter.mp hA).1
    exact hij (((anchor_mem_group X A color f hfresh ha i).mp hxi).symm.trans
      ((anchor_mem_group X A color f hfresh ha j).mp hxj))
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    have heI := (Finset.mem_filter.mp he).1
    exact hij (((filler_mem_group X A color f hinj hfresh heI i).mp hxi).symm.trans
      ((filler_mem_group X A color f hinj hfresh heI j).mp hxj))

theorem groups_cover (X A : Finset α) (color : α → Fin 3)
    (f : (α × α) × Fin 2 → α) :
    X ∪ Finset.univ.biUnion (group X A color f) =
      (X ∪ A) ∪ (((X ×ˢ A) ×ˢ Finset.univ).image f) := by
  apply Finset.Subset.antisymm
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
      exact group_subset X A color f i hi
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact Finset.mem_union_left _ hx
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨color x,Finset.mem_univ _,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,rfl⟩)⟩)
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨rotate (color e.1.2) e.2,Finset.mem_univ _,Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨he,rfl⟩,rfl⟩)⟩)

end ThreeAnchorColors

namespace ThreeAnchorColors
open EuclideanGeometry
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- Any four-point fiber containing this edge and its two fillers is rainbow. -/
theorem rainbow_fiber (X A : Finset α) (hXA : Disjoint X A)
    (color : α → Fin 3) (f : (α × α) × Fin 2 → α)
    (hinj : Set.InjOn f (↑((X ×ˢ A) ×ˢ (Finset.univ : Finset (Fin 2)))))
    (hfresh : Disjoint (X ∪ A) (((X ×ˢ A) ×ˢ Finset.univ).image f))
    {x a : α} (hx : x ∈ X) (ha : a ∈ A)
    (K : Finset α) (hKcard : K.card = 4) (hxK : x ∈ K) (haK : a ∈ K)
    (hfK : ∀ j, f ((x,a),j) ∈ K) :
    (K.filter (fun y => y ∈ X)).card = 1 ∧
      ∀ i : Fin 3, (K.filter (fun y => y ∈ group X A color f i)).card = 1 := by
  classical
  have he (j : Fin 2) : ((x,a),j) ∈ (X ×ˢ A) ×ˢ Finset.univ := by simp [hx,ha]
  have hfb (j : Fin 2) : f ((x,a),j) ∉ X ∪ A := fun h =>
    Finset.disjoint_left.mp hfresh h (Finset.mem_image.mpr ⟨((x,a),j),he j,rfl⟩)
  have hxa : x ≠ a := fun h => Finset.disjoint_left.mp hXA hx (h ▸ ha)
  have hxf (j : Fin 2) : x ≠ f ((x,a),j) := fun h =>
    hfb j (h ▸ Finset.mem_union_left A hx)
  have haf (j : Fin 2) : a ≠ f ((x,a),j) := fun h =>
    hfb j (h ▸ Finset.mem_union_right X ha)
  have hff : f ((x,a),0) ≠ f ((x,a),1) := by
    intro h
    have hij := congrArg Prod.snd (hinj (he 0) (he 1) h)
    norm_num at hij
  have hfourcard : ({x,a,f ((x,a),0),f ((x,a),1)} : Finset α).card = 4 := by
    simp [hxa,hxf,haf,hff]
  have hsub : ({x,a,f ((x,a),0),f ((x,a),1)} : Finset α) ⊆ K := by
    intro y hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hxK
    · exact haK
    · exact hfK 0
    · exact hfK 1
  have hK : K = {x,a,f ((x,a),0),f ((x,a),1)} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  rw [hK]
  constructor
  · have haX : a ∉ X := fun h => Finset.disjoint_left.mp hXA h ha
    have hfX (j : Fin 2) : f ((x,a),j) ∉ X := fun h => hfb j (Finset.mem_union_left _ h)
    simp [Finset.filter_insert,Finset.filter_singleton,hx,haX,hfX]
  · intro i
    have hxg := center_not_group X A hXA color f hfresh hx i
    have hag := anchor_mem_group X A color f hfresh ha i
    have hfg (j : Fin 2) : f ((x,a),j) ∈ group X A color f i ↔ rotate (color a) j = i :=
      filler_mem_group X A color f hinj hfresh (he j) i
    simp only [Finset.filter_insert,Finset.filter_singleton,hxg,if_false,hag,hfg]
    generalize hc : color a = c
    fin_cases c <;> fin_cases i <;> simp [rotate,Fin.ext_iff,Fin.add_def]


/-- The fresh completion admits three rotating anchor/filler colors, in
addition to the center color, and every completed edge is rainbow. -/
theorem edge_lines_rainbow (X A : Finset ℝ²) (hXA : Disjoint X A)
    (color : ℝ² → Fin 3) (f : (ℝ² × ℝ²) × Fin 2 → ℝ²)
    (hinj : Set.InjOn f (↑((X ×ˢ A) ×ˢ (Finset.univ : Finset (Fin 2)))))
    (hfresh : Disjoint (X ∪ A) (((X ×ˢ A) ×ˢ Finset.univ).image f))
    (hon : ∀ e ∈ X ×ˢ A, ∀ j, f (e,j) ∈ line[ℝ,e.1,e.2])
    (hfour : ∀ e ∈ X ×ˢ A,
      (((X ∪ A) ∪ (((X ×ˢ A) ×ˢ Finset.univ).image f)).filter
        (fun y => y ∈ line[ℝ,e.1,e.2])).card = 4) :
    (∀ i : Fin 3, Disjoint X (group X A color f i)) ∧
    (∀ i j : Fin 3, i ≠ j → Disjoint (group X A color f i) (group X A color f j)) ∧
    (∀ e ∈ X ×ˢ A,
      (X.filter (fun y => y ∈ line[ℝ,e.1,e.2])).card = 1 ∧
      ∀ i : Fin 3, ((group X A color f i).filter (fun y => y ∈ line[ℝ,e.1,e.2])).card = 1) := by
  classical
  refine ⟨fun i => Finset.disjoint_left.mpr (fun _ hx => center_not_group X A hXA color f hfresh hx i),
    groups_pairwise X A color f hinj hfresh, ?_⟩
  intro e he
  let S := (X ∪ A) ∪ (((X ×ˢ A) ×ˢ Finset.univ).image f)
  let K := S.filter (fun y => y ∈ line[ℝ,e.1,e.2])
  obtain ⟨hx,ha⟩ := Finset.mem_product.mp he
  have hXsub : X ⊆ S := fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have hAsub : A ⊆ S := fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ h)
  have hxK : e.1 ∈ K := Finset.mem_filter.mpr ⟨hXsub hx,left_mem_affineSpan_pair ℝ _ _⟩
  have haK : e.2 ∈ K := Finset.mem_filter.mpr ⟨hAsub ha,right_mem_affineSpan_pair ℝ _ _⟩
  have hfK (j) : f ((e.1,e.2),j) ∈ K := Finset.mem_filter.mpr
    ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(e,j),by simp [he],rfl⟩),hon e he j⟩
  obtain ⟨hzero,hrest⟩ := rainbow_fiber X A hXA color f hinj hfresh hx ha K (hfour e he) hxK haK hfK
  have hfilter (W : Finset ℝ²) (hWS : W ⊆ S) :
      K.filter (fun y => y ∈ W) = W.filter (fun y => y ∈ line[ℝ,e.1,e.2]) := by
    ext y
    simp only [K,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hWS h.1,h.2⟩,h.1⟩⟩
  refine ⟨by simpa only [hfilter X hXsub] using hzero,?_⟩
  intro i
  simpa only [hfilter (group X A color f i) (group_subset X A color f i)] using hrest i

end ThreeAnchorColors

namespace ThreeAnchorColors
open scoped Classical
variable {α : Type*} [DecidableEq α]

theorem rotate_count (c i : Fin 3) :
    ((Finset.univ : Finset (Fin 2)).filter (fun j => rotate c j = i)).card =
      if c = i then 0 else 1 := by
  fin_cases c <;> fin_cases i <;> decide

/-- A color contains its own anchors and exactly one filler per edge whose
anchor has either of the other two colors. -/
theorem group_card (X A : Finset α) (color : α → Fin 3)
    (f : (α × α) × Fin 2 → α)
    (hinj : Set.InjOn f (↑((X ×ˢ A) ×ˢ (Finset.univ : Finset (Fin 2)))))
    (hfresh : Disjoint (X ∪ A) (((X ×ˢ A) ×ˢ Finset.univ).image f)) (i : Fin 3) :
    (group X A color f i).card =
      (A.filter (fun a => color a = i)).card +
        X.card * (A.filter (fun a => color a ≠ i)).card := by
  classical
  let I := (X ×ˢ A) ×ˢ (Finset.univ : Finset (Fin 2))
  let J := I.filter (fun e => rotate (color e.1.2) e.2 = i)
  have hJI : J ⊆ I := Finset.filter_subset _ _
  have hd : Disjoint (A.filter (fun a => color a = i)) (J.image f) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hfresh
      (Finset.mem_union_right _ (Finset.mem_filter.mp hx).1) (Finset.image_subset_image hJI hy)
  have hi : Set.InjOn f (J : Set _) := fun _ h₁ _ h₂ he => hinj (hJI h₁) (hJI h₂) he
  change ((A.filter (fun a => color a = i)) ∪ J.image f).card = _
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injOn hi]
  congr 1
  calc
    J.card = ∑ e ∈ X ×ˢ A, ((Finset.univ : Finset (Fin 2)).filter
        (fun j => rotate (color e.2) j = i)).card := by
      simp only [J,I,Finset.card_filter,Finset.sum_product]
    _ = ∑ x ∈ X, ∑ a ∈ A, if color a = i then 0 else 1 := by
      simp only [rotate_count,Finset.sum_product]
    _ = X.card * (A.filter (fun a => color a ≠ i)).card := by
      simp [Finset.card_filter]

end ThreeAnchorColors

namespace FocalCurve

/-- A finite set of size 3r admits three equally sized color classes. -/
theorem balanced_three_colors {α : Type*} (A : Finset α) (r : ℕ)
    (hA : A.card = 3 * r) :
    ∃ color : α → Fin 3, ∀ i : Fin 3, (A.filter (fun a => color a = i)).card = r := by
  classical
  let e : ↥A ≃ Fin 3 × Fin r := Fintype.equivOfCardEq (by simp [hA])
  let color : α → Fin 3 := fun a => if ha : a ∈ A then (e ⟨a,ha⟩).1 else 0
  have hcolor (a : ↥A) : color a = (e a).1 := by simp [color, a.property]
  refine ⟨color, ?_⟩
  intro i
  have hcard : (Finset.univ : Finset (Fin r)).card = (A.filter (fun a => color a = i)).card := by
    apply Finset.card_bij (fun k _ => (e.symm (i,k)).val)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨(e.symm (i,k)).property, by rw [hcolor]; simp⟩
    · intro k hk l hl h
      have h' : e.symm (i,k) = e.symm (i,l) := Subtype.ext h
      exact congrArg Prod.snd (e.symm.injective h')
    · intro a ha
      let aa : ↥A := ⟨a,(Finset.mem_filter.mp ha).1⟩
      have hi : (e aa).1 = i := by
        rw [← hcolor]
        exact (Finset.mem_filter.mp ha).2
      refine ⟨(e aa).2, Finset.mem_univ _, ?_⟩
      have he : (i, (e aa).2) = e aa := by rw [← hi]
      simp only [he, Equiv.symm_apply_apply]
      rfl
  simpa using hcard.symm

end FocalCurve

namespace FocalCurve

open EuclideanGeometry AffineSubspace
open scoped Classical

/-- A four-colored fixed-anchor obstruction in one actual ambient set.
There are r anchors of each of three colors. All four color classes have
positive density, but the target line family is linear in the set size. -/
theorem exists_three_group_sparse_completion (d r N : ℕ) (hr : 0 < r)
    (c : ℝ) (hc : 0 < c) :
    ∃ (S X A : Finset ℝ²) (color : ℝ² → Fin 3)
      (Y : Fin 3 → Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      X ⊆ S ∧ A ⊆ S ∧ Disjoint X A ∧ A.card = 3 * r ∧
      N ≤ X.card ∧ 3 * r ≤ X.card ∧ 0 < X.card ∧
      (∀ i, (A.filter (fun a => color a = i)).card = r ∧
        A.filter (fun a => color a = i) ⊆ Y i) ∧
      (∀ i, Y i ⊆ S) ∧ S = X ∪ Finset.univ.biUnion Y ∧
      (∀ i, Disjoint X (Y i)) ∧ (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) ∧
      S.card = 3 * r + (6 * r + 1) * X.card ∧
      (∀ i, (Y i).card = r + 2 * r * X.card) ∧
      (S.card : ℝ) / (6 * (r : ℝ) + 2) ≤ X.card ∧
      (∀ i, (S.card : ℝ) / (6 * (r : ℝ) + 2) ≤ (Y i).card) ∧
      NonCollinearFor 5 (S : Set ℝ²) ∧
      B = (X ×ˢ A).image (fun e => line[ℝ,e.1,e.2]) ∧
      B.card = 3 * r * X.card ∧
      2 * B.card ≤ S.card ∧ S.card ≤ 3 * B.card ∧
      (∀ L ∈ B, (S.filter (fun p => p ∈ L)).card = 4 ∧
        (X.filter (fun p => p ∈ L)).card = 1 ∧
        ∀ i, ((Y i).filter (fun p => p ∈ L)).card = 1) ∧
      (∀ u v : ℝ², line[ℝ,u,v] ∉ B → (S.filter (fun p => p ∈ line[ℝ,u,v])).card ≤ 2) ∧
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        ((X.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card : ℝ)
          < c * S.card := by
  classical
  obtain ⟨A, X, hAr, hN, hrX, hXpos, hAX, hcol, hsparse⟩ :=
    exists_sparse_partition d (3 * r) N c hc
  obtain ⟨color, hcolor⟩ := balanced_three_colors A r hAr
  have hXA : Disjoint X A := hAX.symm
  have hbase : NonCollinearFor 3 ((X ∪ A : Finset ℝ²) : Set ℝ²) := by
    rw [Finset.union_comm]
    exact noncollinear_three_of_card_bound hcol
  obtain ⟨f, hf, hfresh, hon, hfour, hother, hfive⟩ :=
    RainbowCompletion.complete_pairs (fun S I L hL => PencilCompletion.place_on_secants S I L hL)
      X A hXA hbase
  let E := X ×ˢ A
  let I := E ×ˢ (Finset.univ : Finset (Fin 2))
  let S := (X ∪ A) ∪ I.image f
  let Y := ThreeAnchorColors.group X A color f
  let B := E.image (fun e => line[ℝ,e.1,e.2])
  have hXS : X ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hAS : A ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hcard : S.card = 3 * r + (6 * r + 1) * X.card := by
    have h := RainbowCompletion.completion_card X A hXA f hf hfresh
    change S.card = _ at h
    rw [h, hAr]
    ring
  have hYcard (i : Fin 3) : (Y i).card = r + 2 * r * X.card := by
    have hnot : (A.filter (fun a => color a ≠ i)).card = 2 * r := by
      have h := Finset.card_filter_add_card_filter_not (s := A) (fun a => color a = i)
      rw [hcolor i, hAr] at h
      change r + (A.filter (fun a => color a ≠ i)).card = 3 * r at h
      omega
    rw [ThreeAnchorColors.group_card X A color f hf hfresh i, hcolor i, hnot]
    ring
  have hdensity : (S.card : ℝ) / (6 * (r : ℝ) + 2) ≤ X.card := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * r + 2)).mpr
    have hb : S.card ≤ (6 * r + 2) * X.card := by nlinarith
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_comm] using
      (show (S.card : ℝ) ≤ ((6 * r + 2) * X.card : ℕ) by exact_mod_cast hb)
  have hYdensity (i : Fin 3) : (S.card : ℝ) / (6 * (r : ℝ) + 2) ≤ (Y i).card := by
    apply hdensity.trans
    have hle : X.card ≤ (Y i).card := by
      rw [hYcard]
      have hm := Nat.mul_le_mul_right X.card (show 1 ≤ 2 * r by omega)
      nlinarith
    exact_mod_cast hle
  obtain ⟨hXY, hYY, hrainbow⟩ :=
    ThreeAnchorColors.edge_lines_rainbow X A hXA color f hf hfresh hon hfour
  have hcap (u v : ℝ²) : ((X ∪ A).filter (fun p => p ∈ line[ℝ,u,v])).card ≤ 2 :=
    Nat.le_of_lt_succ (RainbowCompletion.line_card_lt hbase u v)
  have hBcard : B.card = 3 * r * X.card := by
    rw [Finset.card_image_of_injOn (RainbowCompletion.secants_injective hXA hcap),
      Finset.card_product, hAr]
    ring
  have hlineUpper : 2 * B.card ≤ S.card := by nlinarith [hBcard, hcard]
  have hlineLower : S.card ≤ 3 * B.card := by
    have hscale := Nat.mul_le_mul_right X.card (show 1 ≤ r by omega)
    nlinarith [hBcard, hcard]
  refine ⟨S, X, A, color, Y, B, hXS, hAS, hXA, hAr, hN, hrX, hXpos,
    ?_, ?_, ?_, hXY, hYY, hcard, hYcard, hdensity, hYdensity, hfive, rfl, hBcard, hlineUpper, hlineLower,
    ?_, hother, sparse_after_completion hc.le hXS hsparse⟩
  · intro i
    exact ⟨hcolor i, Finset.subset_union_left⟩
  · exact ThreeAnchorColors.group_subset X A color f
  · exact (ThreeAnchorColors.groups_cover X A color f).symm
  · intro L hL
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨hfour e he, hrainbow e he⟩

end FocalCurve
