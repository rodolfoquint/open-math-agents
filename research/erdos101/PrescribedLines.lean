import FormalConjectures.ErdosProblems.«101»
import Mathlib

/-! Extend any prescribed finite family of real secants while preserving all other incidence counts, as in desk note #210641. -/


/- Standard finite avoidance on an affine line over the infinite field ℝ.
This independently formalizes the finite-avoidance step in the checker
example in Left to Solve Erdős101 note #210641. It is an auxiliary geometric
construction, not the dense rainbow-capture claim. -/

open scoped Classical Affine
open AffineSubspace

namespace FixedPencils

theorem pair_line_inter_subsingleton {V P : Type*} [AddCommGroup V]
    [Module ℝ V] [AffineSpace V P] {p q u v : P}
    (hne : line[ℝ, p, q] ≠ line[ℝ, u, v]) :
    ((line[ℝ, p, q] : Set P) ∩ (line[ℝ, u, v] : Set P)).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  exact hne ((affineSpan_pair_eq_of_mem_of_mem_of_ne hx.1 hy.1 hxy).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hx.2 hy.2 hxy))

theorem pair_line_infinite {V P : Type*} [AddCommGroup V]
    [Module ℝ V] [AffineSpace V P] {p q : P} (hpq : p ≠ q) :
    (line[ℝ, p, q] : Set P).Infinite := by
  apply (Set.infinite_range_of_injective (AffineMap.lineMap_injective ℝ hpq)).mono
  rintro x ⟨t, rfl⟩
  exact AffineMap.lineMap_mem_affineSpan_pair t p q

theorem exists_on_line_avoiding {V P : Type*} [AddCommGroup V]
    [Module ℝ V] [AffineSpace V P] (p q : P) (hpq : p ≠ q)
    (F : Finset P) (M : Finset (AffineSubspace ℝ P))
    (hpair : ∀ K ∈ M, ∃ u v : P, K = line[ℝ, u, v])
    (hdiff : ∀ K ∈ M, K ≠ line[ℝ, p, q]) :
    ∃ x : P, x ∈ line[ℝ, p, q] ∧ x ∉ F ∧ ∀ K ∈ M, x ∉ K := by
  classical
  have hfinite : (⋃ K ∈ M, (line[ℝ, p, q] : Set P) ∩ (K : Set P)).Finite := by
    apply M.finite_toSet.biUnion
    intro K hK
    obtain ⟨u, v, rfl⟩ := hpair K hK
    exact (pair_line_inter_subsingleton (hdiff _ hK).symm).finite
  obtain ⟨x, hxL, hxAvoid⟩ :=
    ((pair_line_infinite hpq).sdiff (F.finite_toSet.union hfinite)).nonempty
  refine ⟨x, hxL, ?_, ?_⟩
  · exact fun hxF => hxAvoid (Or.inl hxF)
  · intro K hK hxK
    exact hxAvoid (Or.inr (Set.mem_iUnion.mpr ⟨K,
      Set.mem_iUnion.mpr ⟨hK, ⟨hxL, hxK⟩⟩⟩))

end FixedPencils

namespace PencilCompletion

open EuclideanGeometry
open scoped Classical

/-- Add one new point on a specified line while keeping it off every
other line already determined by two points of T. -/
theorem clean_insertion (T : Finset ℝ²) (p q : ℝ²) (hpq : p ≠ q) :
    ∃ x ∈ line[ℝ,p,q], x ∉ T ∧ ∀ a b : ℝ²,
      line[ℝ,a,b] ≠ line[ℝ,p,q] →
      2 ≤ (T.filter (fun w => w ∈ line[ℝ,a,b])).card → x ∉ line[ℝ,a,b] := by
  classical
  let M := ((T ×ˢ T).image (fun uv => line[ℝ,uv.1,uv.2])).erase (line[ℝ,p,q])
  have hpair (L) (hL : L ∈ M) : ∃ u v : ℝ², L = line[ℝ,u,v] := by
    obtain ⟨uv,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hL).2
    exact ⟨uv.1, uv.2, rfl⟩
  obtain ⟨x,hx,hxT,hxM⟩ := FixedPencils.exists_on_line_avoiding p q hpq T M hpair
    (fun _ hL => (Finset.mem_erase.mp hL).1)
  refine ⟨x,hx,hxT,?_⟩
  intro a b hne hcard
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨huT,huL⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvT,hvL⟩ := Finset.mem_filter.mp hv
  exact hxM _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_image.mpr
    ⟨(u,v),Finset.mem_product.mpr ⟨huT,hvT⟩,
      affineSpan_pair_eq_of_mem_of_mem_of_ne huL hvL huv⟩⟩)

/-- Place any finite list of additional points on prescribed secants of
S. Every original secant receives exactly its prescribed multiplicity.
A line containing at most one original point finishes with at most two. -/
theorem place_on_secants {ι : Type*} (S : Finset ℝ²) (I : Finset ι)
    (L : ι → AffineSubspace ℝ ℝ²)
    (hL : ∀ i ∈ I, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L i = line[ℝ,p,q]) :
    ∃ f : ι → ℝ², Set.InjOn f (I : Set ι) ∧ Disjoint S (I.image f) ∧
      (∀ i ∈ I, f i ∈ L i) ∧
      ∀ a b : ℝ², let K := line[ℝ,a,b]
        let m := (S.filter (fun p => p ∈ K)).card
        let m' := ((S ∪ I.image f).filter (fun p => p ∈ K)).card
        (2 ≤ m → m' = m + (I.filter fun i => L i = K).card) ∧
        (m ≤ 1 → m' ≤ 2) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, by simp, by simp, by simp, ?_⟩
    intro a b
    simp
    omega
  | @insert i I hi ih =>
    obtain ⟨p,hp,q,hq,hpq,hLi⟩ := hL i (Finset.mem_insert_self ..)
    obtain ⟨f,hinj,hdis,hline,hcounts⟩ := ih (fun v hv => hL v (Finset.mem_insert_of_mem hv))
    let T := S ∪ I.image f
    obtain ⟨x,hx,hxT,hclean⟩ := clean_insertion T p q hpq
    let g := Function.update f i x
    have gx : g i = x := Function.update_self ..
    have gold {j : ι} (hj : j ∈ I) : g j = f j := by
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      exact Function.update_of_ne hji ..
    have hfg : I.image g = I.image f := Finset.image_congr fun j hj => gold hj
    have him : (insert i I).image g = insert x (I.image f) := by rw [Finset.image_insert,gx,hfg]
    have hT : S ∪ (insert i I).image g = insert x T := by rw [him, Finset.union_insert]
    have hxS : x ∉ S := fun hxS => hxT (Finset.mem_union_left _ hxS)
    have hxI : x ∉ I.image f := fun hxI => hxT (Finset.mem_union_right _ hxI)
    have hinjg : Set.InjOn g (insert i I : Finset ι) := by
      intro v hv w hw he
      by_cases hvi : v = i
      · subst v
        by_contra hwi
        have hwI := Finset.mem_of_mem_insert_of_ne hw (Ne.symm hwi)
        exact hxI (Finset.mem_image.mpr ⟨w, hwI, (gold hwI).symm.trans (he.symm.trans gx)⟩)
      · have hvI := Finset.mem_of_mem_insert_of_ne hv hvi
        by_cases hwi : w = i
        · subst w
          exact (hxI (Finset.mem_image.mpr ⟨v, hvI, (gold hvI).symm.trans (he.trans gx)⟩)).elim
        · have hwI := Finset.mem_of_mem_insert_of_ne hw hwi
          exact hinj hvI hwI ((gold hvI).symm.trans (he.trans (gold hwI)))
    refine ⟨g,hinjg,?_,?_,?_⟩
    · rw [him]
      exact Finset.disjoint_left.mpr fun v hvS hv =>
        (Finset.mem_insert.mp hv).elim (fun he => hxS (he ▸ hvS))
          (fun hvI => Finset.disjoint_left.mp hdis hvS hvI)
    · intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rw [gx,hLi]; exact hx
      · rw [gold hv]; exact hline v hv
    · intro a b
      let K := line[ℝ,a,b]
      let m := (S.filter (fun v => v ∈ K)).card
      let k := (T.filter (fun v => v ∈ K)).card
      have hold : (2 ≤ m → k = m + (I.filter fun j => L j = K).card) ∧ (m ≤ 1 → k ≤ 2) :=
        hcounts a b
      have hincr : ((insert x T).filter (fun v => v ∈ K)).card =
          k + (if x ∈ K then 1 else 0) := by
        by_cases h : x ∈ K <;> simp [Finset.filter_insert, h, hxT, k]
      have hiincr : ((insert i I).filter (fun j => L j = K)).card =
          (I.filter (fun j => L j = K)).card + (if L i = K then 1 else 0) := by
        by_cases h : L i = K <;> simp [Finset.filter_insert, h, hi]
      have hmle : m ≤ k := Finset.card_le_card
        (Finset.filter_subset_filter _ (show S ⊆ T from Finset.subset_union_left))
      have htarget : K = L i → 2 ≤ m := by
        intro he
        apply Finset.one_lt_card.mpr
        rw [he,hLi]
        exact ⟨p,Finset.mem_filter.mpr ⟨hp,left_mem_affineSpan_pair ℝ p q⟩,
          q,Finset.mem_filter.mpr ⟨hq,right_mem_affineSpan_pair ℝ p q⟩,hpq⟩
      dsimp only
      rw [hT]
      change (2 ≤ m → ((insert x T).filter (fun v => v ∈ K)).card =
        m + ((insert i I).filter (fun j => L j = K)).card) ∧
        (m ≤ 1 → ((insert x T).filter (fun v => v ∈ K)).card ≤ 2)
      rw [hincr,hiincr]
      by_cases he : L i = K
      · have hmk := htarget he.symm
        have hxK : x ∈ K := by rw [← he,hLi]; exact hx
        simp [he,hxK,hold.1 hmk]
        omega
      · have havoid (hk : 2 ≤ k) : x ∉ K :=
          hclean a b (by simpa only [← hLi] using Ne.symm he) hk
        simp only [if_neg he,add_zero]
        constructor
        · intro h
          rw [if_neg (havoid (h.trans hmle)),add_zero]
          exact hold.1 h
        · intro h
          have hle := hold.2 h
          by_cases hk : 2 ≤ k
          · rw [if_neg (havoid hk),add_zero]; exact hle
          · split <;> omega

end PencilCompletion
