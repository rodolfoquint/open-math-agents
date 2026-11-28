import PrescribedLines

/-!
# Sparse centers with prescribed four-point lines

This formalizes the fixed-pencil examples from desk notes #205745 and
#210641. The polynomial root count is preserved from note #205899.
The resulting point set can have arbitrarily many centers and any fixed
number of anchors. Every anchor sees every center, the centers occupy a
positive fraction of the full set, and each curve of any prescribed
bounded degree captures arbitrarily few of them as a proportion of the
full set.
-/



/- The line-cardinality argument in upstream PR #30234 extends from k=5 to arbitrary k. -/

open EuclideanGeometry AffineSubspace
open scoped Classical

namespace RainbowCompletion

theorem line_card_lt {S : Finset ℝ²} {k : ℕ}
    (h : NonCollinearFor k (S : Set ℝ²)) (p q : ℝ²) :
    (S.filter (fun x => x ∈ line[ℝ,p,q])).card < k := by
  by_contra! hcard
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq hcard
  apply h (U : Set ℝ²) (Finset.coe_subset.mpr (hU.trans (Finset.filter_subset ..)))
    U.finite_toSet (by simpa using hUc)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨p,q -ᵥ p,?_⟩
  intro x hx
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    (Finset.mem_filter.mp (hU hx)).2
  exact ⟨t, ht.symm⟩

theorem noncollinear_of_line_card {S : Finset ℝ²} {k : ℕ} (hk : 2 ≤ k)
    (h : ∀ p q : ℝ², (S.filter (fun x => x ∈ line[ℝ,p,q])).card < k) :
    NonCollinearFor k (S : Set ℝ²) := by
  intro U hUS hUf hUc hcol
  have hcU : hUf.toFinset.card = k := by rw [← Set.ncard_eq_toFinset_card U hUf,hUc]
  have hu : 1 < hUf.toFinset.card := by omega
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hu
  have hpU : p ∈ U := by simpa using hp
  have hqU : q ∈ U := by simpa using hq
  have hsub : hUf.toFinset ⊆ S.filter (fun x => x ∈ line[ℝ,p,q]) := by
    intro x hx
    have hxU : x ∈ U := by simpa using hx
    exact Finset.mem_filter.mpr ⟨hUS hxU,hcol.mem_affineSpan_of_mem_of_ne hpU hqU hxU hpq⟩
  have hc := Finset.card_le_card hsub
  have hc' : k ≤ (S.filter (fun x => x ∈ line[ℝ,p,q])).card := by simpa [hcU] using hc
  exact (not_lt_of_ge hc') (h p q)

theorem base_on_secant {X A : Finset ℝ²} (hdis : Disjoint X A)
    (hcap : ∀ u v : ℝ², ((X ∪ A).filter (fun x => x ∈ line[ℝ,u,v])).card ≤ 2)
    {p q : ℝ²} (hp : p ∈ X) (hq : q ∈ A) :
    (X ∪ A).filter (fun x => x ∈ line[ℝ,p,q]) = {p,q} := by
  have hpq : p ≠ q := fun he => Finset.disjoint_left.mp hdis hp (he ▸ hq)
  have hs : ({p,q} : Finset ℝ²) ⊆ (X ∪ A).filter (fun x => x ∈ line[ℝ,p,q]) := by
    intro x hx
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hx : x = p ∨ x = q) with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hp,left_mem_affineSpan_pair ℝ _ _⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hq,right_mem_affineSpan_pair ℝ _ _⟩
  exact (Finset.eq_of_subset_of_card_le hs (by simpa [hpq] using hcap p q)).symm

theorem secants_injective {X A : Finset ℝ²} (hdis : Disjoint X A)
    (hcap : ∀ u v : ℝ², ((X ∪ A).filter (fun x => x ∈ line[ℝ,u,v])).card ≤ 2) :
    Set.InjOn (fun e : ℝ² × ℝ² => line[ℝ,e.1,e.2]) (X ×ˢ A : Finset _) := by
  intro e he d hd hline
  change line[ℝ,e.1,e.2] = line[ℝ,d.1,d.2] at hline
  obtain ⟨heX,heA⟩ := Finset.mem_product.mp he
  obtain ⟨hdX,hdA⟩ := Finset.mem_product.mp hd
  have hd1 : d.1 ∈ ({e.1,e.2} : Finset ℝ²) := by
    rw [← base_on_secant hdis hcap heX heA]
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hdX,
      by rw [hline]; exact left_mem_affineSpan_pair ℝ d.1 d.2⟩
  have hd2 : d.2 ∈ ({e.1,e.2} : Finset ℝ²) := by
    rw [← base_on_secant hdis hcap heX heA]
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hdA,
      by rw [hline]; exact right_mem_affineSpan_pair ℝ d.1 d.2⟩
  have hd1' : d.1 = e.1 ∨ d.1 = e.2 := by simpa using hd1
  have hd2' : d.2 = e.1 ∨ d.2 = e.2 := by simpa using hd2
  have h1 : d.1 = e.1 := hd1'.resolve_right
    (fun heq => Finset.disjoint_left.mp hdis hdX (heq ▸ heA))
  have h2 : d.2 = e.2 := hd2'.resolve_left
    (fun heq => Finset.disjoint_left.mp hdis (heq ▸ heX) hdA)
  exact Prod.ext h1.symm h2.symm

theorem complete_pairs
    (place : ∀ {ι : Type} (S : Finset ℝ²) (I : Finset ι)
      (L : ι → AffineSubspace ℝ ℝ²),
      (∀ i ∈ I, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ L i = line[ℝ,p,q]) →
      ∃ f : ι → ℝ², Set.InjOn f (I : Set ι) ∧ Disjoint S (I.image f) ∧
        (∀ i ∈ I, f i ∈ L i) ∧
        ∀ a b : ℝ², let K := line[ℝ,a,b]
          let m := (S.filter (fun p => p ∈ K)).card
          let m' := ((S ∪ I.image f).filter (fun p => p ∈ K)).card
          (2 ≤ m → m' = m + (I.filter fun i => L i = K).card) ∧
          (m ≤ 1 → m' ≤ 2))
    (X A : Finset ℝ²) (hdis : Disjoint X A)
    (hbase : NonCollinearFor 3 ((X ∪ A : Finset ℝ²) : Set ℝ²)) :
    ∃ f : (ℝ² × ℝ²) × Fin 2 → ℝ²,
      let E := X ×ˢ A
      let I := E ×ˢ (Finset.univ : Finset (Fin 2))
      let S := (X ∪ A) ∪ I.image f
      Set.InjOn f (I : Set _) ∧ Disjoint (X ∪ A) (I.image f) ∧
      (∀ e ∈ E, ∀ j, f (e,j) ∈ line[ℝ,e.1,e.2]) ∧
      (∀ e ∈ E, (S.filter (fun x => x ∈ line[ℝ,e.1,e.2])).card = 4) ∧
      (∀ u v : ℝ², line[ℝ,u,v] ∉ E.image (fun e => line[ℝ,e.1,e.2]) →
        (S.filter (fun x => x ∈ line[ℝ,u,v])).card ≤ 2) ∧
      NonCollinearFor 5 (S : Set ℝ²) := by
  classical
  let E := X ×ˢ A
  let I := E ×ˢ (Finset.univ : Finset (Fin 2))
  let L : (ℝ² × ℝ²) × Fin 2 → AffineSubspace ℝ ℝ² := fun i => line[ℝ,i.1.1,i.1.2]
  have hcap (u v : ℝ²) : ((X ∪ A).filter (fun x => x ∈ line[ℝ,u,v])).card ≤ 2 :=
    Nat.le_of_lt_succ (line_card_lt hbase u v)
  have hLI : ∀ i ∈ I, ∃ p ∈ X ∪ A, ∃ q ∈ X ∪ A, p ≠ q ∧ L i = line[ℝ,p,q] := by
    intro i hi
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp (Finset.mem_product.mp hi).1
    exact ⟨i.1.1,Finset.mem_union_left _ hp,i.1.2,Finset.mem_union_right _ hq,
      (fun he => Finset.disjoint_left.mp hdis hp (he ▸ hq)),rfl⟩
  obtain ⟨f,hf,hfresh,hline,hcount⟩ := place (X ∪ A) I L hLI
  let S := (X ∪ A) ∪ I.image f
  have htargets (e) (he : e ∈ E) :
      (S.filter (fun x => x ∈ line[ℝ,e.1,e.2])).card = 4 := by
    have hb := base_on_secant hdis hcap (Finset.mem_product.mp he).1 (Finset.mem_product.mp he).2
    have hne : e.1 ≠ e.2 := fun heq => Finset.disjoint_left.mp hdis
      (Finset.mem_product.mp he).1 (heq ▸ (Finset.mem_product.mp he).2)
    have hm : ((X ∪ A).filter (fun x => x ∈ line[ℝ,e.1,e.2])).card = 2 := by simp [hb,hne]
    have hfilter : I.filter (fun i => L i = line[ℝ,e.1,e.2]) =
        {e} ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext i
      dsimp only [I]
      simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_univ,and_true,Finset.mem_singleton]
      constructor
      · intro hi
        exact secants_injective hdis hcap hi.1 he hi.2
      · rintro rfl
        exact ⟨he,rfl⟩
    have hh := (hcount e.1 e.2).1 (by omega)
    change (S.filter (fun x => x ∈ line[ℝ,e.1,e.2])).card =
      ((X ∪ A).filter (fun x => x ∈ line[ℝ,e.1,e.2])).card +
        (I.filter (fun i => L i = line[ℝ,e.1,e.2])).card at hh
    simpa [hm,hfilter] using hh
  have hother (u v : ℝ²) (hnot : line[ℝ,u,v] ∉ E.image (fun e => line[ℝ,e.1,e.2])) :
      (S.filter (fun x => x ∈ line[ℝ,u,v])).card ≤ 2 := by
    have hfilter : I.filter (fun i => L i = line[ℝ,u,v]) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi hLi
      exact hnot (Finset.mem_image.mpr ⟨i.1,(Finset.mem_product.mp hi).1,hLi⟩)
    have hh := hcount u v
    have hc := hcap u v
    by_cases hm : 2 ≤ ((X ∪ A).filter (fun x => x ∈ line[ℝ,u,v])).card
    · have he := hh.1 hm
      simp only [hfilter,Finset.card_empty,add_zero] at he
      exact he.trans_le hc
    · exact hh.2 (by omega)
  refine ⟨f,hf,hfresh,?_,htargets,hother,?_⟩
  · intro e he j
    exact hline (e,j) (Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩)
  · apply noncollinear_of_line_card (by omega)
    intro u v
    change (S.filter (fun x => x ∈ line[ℝ,u,v])).card < 5
    by_cases hk : line[ℝ,u,v] ∈ E.image (fun e => line[ℝ,e.1,e.2])
    · obtain ⟨e,he,hK⟩ := Finset.mem_image.mp hk
      rw [← hK,htargets e he]
      omega
    · have hh := hother u v hk
      omega

theorem completion_card (X A : Finset ℝ²) (hXA : Disjoint X A)
    (f : (ℝ² × ℝ²) × Fin 2 → ℝ²)
    (hf : Set.InjOn f ((X ×ˢ A) ×ˢ (Finset.univ : Finset (Fin 2)) : Finset _))
    (hfresh : Disjoint (X ∪ A) (((X ×ˢ A) ×ˢ Finset.univ).image f)) :
    ((X ∪ A) ∪ (((X ×ˢ A) ×ˢ Finset.univ).image f)).card =
      X.card + A.card + 2 * (X.card * A.card) := by
  rw [Finset.card_union_of_disjoint hfresh,Finset.card_union_of_disjoint hXA,
    Finset.card_image_of_injOn hf]
  simp only [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  omega

end RainbowCompletion

namespace RainbowCompletion

open EuclideanGeometry AffineSubspace
open scoped Classical

theorem four_color_counts (X A U V : Finset ℝ²)
    (hXA : Disjoint X A) (hXU : Disjoint X U) (hXV : Disjoint X V)
    (hAU : Disjoint A U) (hAV : Disjoint A V) (hUV : Disjoint U V)
    (K : AffineSubspace ℝ ℝ²)
    (hX : (X.filter (fun x => x ∈ K)).Nonempty)
    (hA : (A.filter (fun x => x ∈ K)).Nonempty)
    (hU : (U.filter (fun x => x ∈ K)).Nonempty)
    (hV : (V.filter (fun x => x ∈ K)).Nonempty)
    (hfour : ((X ∪ A ∪ U ∪ V).filter (fun x => x ∈ K)).card = 4) :
    (X.filter (fun x => x ∈ K)).card = 1 ∧
    (A.filter (fun x => x ∈ K)).card = 1 ∧
    (U.filter (fun x => x ∈ K)).card = 1 ∧
    (V.filter (fun x => x ∈ K)).card = 1 := by
  have hfilt {B C : Finset ℝ²} (hBC : Disjoint B C) :
      Disjoint (B.filter (fun x => x ∈ K)) (C.filter (fun x => x ∈ K)) :=
    hBC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hXA' := hfilt hXA
  have hXU' := hfilt hXU
  have hXV' := hfilt hXV
  have hAU' := hfilt hAU
  have hAV' := hfilt hAV
  have hUV' := hfilt hUV
  simp only [Finset.filter_union] at hfour
  rw [Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hXV',hAV'⟩,hUV'⟩),
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hXU',hAU'⟩),
    Finset.card_union_of_disjoint hXA'] at hfour
  have hx := hX.card_pos
  have ha := hA.card_pos
  have hu := hU.card_pos
  have hv := hV.card_pos
  omega

theorem filler_colors (X A : Finset ℝ²) (hXA : Disjoint X A)
    (f : (ℝ² × ℝ²) × Fin 2 → ℝ²)
    (hf : Set.InjOn f ((X ×ˢ A) ×ˢ (Finset.univ : Finset (Fin 2)) : Finset _))
    (hfresh : Disjoint (X ∪ A) (((X ×ˢ A) ×ˢ Finset.univ).image f))
    (hline : ∀ e ∈ X ×ˢ A, ∀ j, f (e,j) ∈ line[ℝ,e.1,e.2])
    (hfour : ∀ e ∈ X ×ˢ A,
      (((X ∪ A) ∪ (((X ×ˢ A) ×ˢ Finset.univ).image f)).filter
        (fun x => x ∈ line[ℝ,e.1,e.2])).card = 4) :
    let U := (X ×ˢ A).image (fun e => f (e,0))
    let V := (X ×ˢ A).image (fun e => f (e,1))
    (X ∪ A ∪ U ∪ V = (X ∪ A) ∪ (((X ×ˢ A) ×ˢ Finset.univ).image f)) ∧
    Disjoint X U ∧ Disjoint X V ∧ Disjoint A U ∧ Disjoint A V ∧ Disjoint U V ∧
    U.card = X.card * A.card ∧ V.card = X.card * A.card ∧
    ∀ e ∈ X ×ˢ A,
      (X.filter (fun x => x ∈ line[ℝ,e.1,e.2])).card = 1 ∧
      (A.filter (fun x => x ∈ line[ℝ,e.1,e.2])).card = 1 ∧
      (U.filter (fun x => x ∈ line[ℝ,e.1,e.2])).card = 1 ∧
      (V.filter (fun x => x ∈ line[ℝ,e.1,e.2])).card = 1 := by
  classical
  let E := X ×ˢ A
  let I := E ×ˢ (Finset.univ : Finset (Fin 2))
  let U := E.image (fun e => f (e,0))
  let V := E.image (fun e => f (e,1))
  have hsub (j : Fin 2) : E.image (fun e => f (e,j)) ⊆ I.image f := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨(e,j),Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩,rfl⟩
  have hXU : Disjoint X U := hfresh.mono Finset.subset_union_left (hsub 0)
  have hXV : Disjoint X V := hfresh.mono Finset.subset_union_left (hsub 1)
  have hAU : Disjoint A U := hfresh.mono Finset.subset_union_right (hsub 0)
  have hAV : Disjoint A V := hfresh.mono Finset.subset_union_right (hsub 1)
  have hUV : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxV
    obtain ⟨e,he,heq⟩ := Finset.mem_image.mp hxU
    obtain ⟨d,hd,hdq⟩ := Finset.mem_image.mp hxV
    have hh := hf (Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩)
      (Finset.mem_product.mpr ⟨hd,Finset.mem_univ _⟩) (heq.trans hdq.symm)
    have hh' := congrArg Prod.snd hh
    norm_num at hh'
  have hcard (j : Fin 2) : (E.image (fun e => f (e,j))).card = X.card * A.card := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_product _ _
    · intro e he d hd hfd
      exact congrArg Prod.fst (hf (Finset.mem_product.mpr ⟨he,Finset.mem_univ _⟩)
        (Finset.mem_product.mpr ⟨hd,Finset.mem_univ _⟩) hfd)
  have himage : I.image f = U ∪ V := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨e,j⟩,hi,rfl⟩ := Finset.mem_image.mp hx
      have he := (Finset.mem_product.mp hi).1
      fin_cases j
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e,he,rfl⟩)
    · intro hx
      exact (Finset.mem_union.mp hx).elim (fun hx => hsub 0 hx) (fun hx => hsub 1 hx)
  have hS : X ∪ A ∪ U ∪ V = (X ∪ A) ∪ I.image f := by rw [himage,Finset.union_assoc]
  refine ⟨hS,hXU,hXV,hAU,hAV,hUV,hcard 0,hcard 1,?_⟩
  intro e he
  apply four_color_counts X A U V hXA hXU hXV hAU hAV hUV (line[ℝ,e.1,e.2])
  · exact ⟨e.1,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp he).1,left_mem_affineSpan_pair ℝ _ _⟩⟩
  · exact ⟨e.2,Finset.mem_filter.mpr ⟨(Finset.mem_product.mp he).2,right_mem_affineSpan_pair ℝ _ _⟩⟩
  · exact ⟨f (e,0),Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,he,rfl⟩,hline e he 0⟩⟩
  · exact ⟨f (e,1),Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e,he,rfl⟩,hline e he 1⟩⟩
  · rw [hS]
    exact hfour e he

end RainbowCompletion

/- The proof of graph_bound below is copied from desk note #205899. -/

open MvPolynomial

namespace FocalCurve

/-- A fixed nonzero polynomial of degree at most d meets the graph y = x^(d+2)
in at most d*(d+2) distinct points, even on an arbitrary finite sample. -/
theorem graph_bound (d : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d) (A : Finset ℝ) :
    (A.filter (fun x => eval ![x, x ^ (d+2)] F = 0)).card ≤ d * (d+2) := by
  classical
  let E := fun v : Fin 2 →₀ ℕ => v 0 + (d+2) * v 1
  have sum_le (v) (hv : v ∈ F.support) : v 0 + v 1 ≤ d := by
    have h := (le_totalDegree hv).trans hd
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h
  have injective : Set.InjOn E (F.support : Set (Fin 2 →₀ ℕ)) := by
    intro u hu v hv he
    have hmod := congrArg (fun k => k % (d+2)) he
    have hu0 : u 0 < d+2 := by have := sum_le u hu; omega
    have hv0 : v 0 < d+2 := by have := sum_le v hv; omega
    have h0 : u 0 = v 0 := by
      simpa [E, Nat.add_mod, Nat.mod_eq_of_lt hu0, Nat.mod_eq_of_lt hv0] using hmod
    change u 0 + (d+2) * u 1 = v 0 + (d+2) * v 1 at he
    rw [h0] at he
    have h1 : u 1 = v 1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < d+2) (Nat.add_left_cancel he)
    ext i
    fin_cases i <;> assumption
  let P : Polynomial ℝ := ∑ v ∈ F.support, Polynomial.monomial (E v) (coeff v F)
  have nonzero : P ≠ 0 := by
    obtain ⟨v, hv⟩ := (MvPolynomial.support_nonempty.mpr hF)
    have hc : P.coeff (E v) = coeff v F := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single_of_mem v hv]
      · simp
      · intro u hu huv
        simp [show E u ≠ E v from fun h => huv (injective hu hv h)]
    intro h
    exact (mem_support_iff.mp hv) (by simpa [h] using hc.symm)
  have degree : P.natDegree ≤ d * (d+2) := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro v hv
    apply (Polynomial.natDegree_monomial_le (coeff v F)).trans
    dsimp [E]
    have hs := sum_le v hv
    calc
      v 0 + (d+2) * v 1 ≤ (d+2) * v 0 + (d+2) * v 1 := by nlinarith
      _ = (v 0 + v 1) * (d+2) := by ring
      _ ≤ d * (d+2) := Nat.mul_le_mul_right _ hs
  have evaluates (t : ℝ) : P.eval t = eval ![t, t ^ (d+2)] F := by
    simp [P, E, eval_eq', Polynomial.eval_finsetSum, Fin.prod_univ_two, pow_add, pow_mul]
  apply (Polynomial.card_le_degree_of_subset_roots (p := P) ?_).trans degree
  intro t ht
  exact (Polynomial.mem_roots nonzero).mpr ((evaluates t).trans (Finset.mem_filter.mp ht).2)

end FocalCurve


/- Strict convexity of powers rules out collinear triples on the positive branch. -/

namespace FocalCurve

noncomputable def point (d : ℕ) (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, x ^ (d + 2)]

@[simp] theorem point_zero (d : ℕ) (x : ℝ) : point d x 0 = x := rfl
@[simp] theorem point_one (d : ℕ) (x : ℝ) : point d x 1 = x ^ (d + 2) := rfl

theorem point_injective (d : ℕ) : Function.Injective (point d) := by
  intro x y h
  exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h

theorem ordered_not_collinear (d : ℕ) {x y z : ℝ} (hx : 0 ≤ x)
    (hxy : x < y) (hyz : y < z) :
    ¬ Collinear ℝ ({point d x, point d y, point d z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hc
  have hne : point d x ≠ point d z := fun h => (ne_of_lt (hxy.trans hyz)) (point_injective d h)
  have hmem := hc.mem_affineSpan_of_mem_of_ne (by simp : point d x ∈ _)
    (by simp : point d z ∈ _) (by simp : point d y ∈ _) hne
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hr
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hr
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    point_zero, point_one, smul_eq_mul] at h0 h1
  have hr0 : 0 < r := by nlinarith
  have hr1 : 0 < 1 - r := by nlinarith
  have hcv := (strictConvexOn_pow (show 2 ≤ d + 2 by omega)).2 hx
    (show 0 ≤ z by linarith) (ne_of_lt (hxy.trans hyz)) hr1 hr0
    (show 1-r+r = (1:ℝ) by ring)
  simp only [smul_eq_mul] at hcv
  rw [h0] at hcv
  linarith


theorem distinct_not_collinear (d : ℕ) {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ Collinear ℝ ({point d x, point d y, point d z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hc
  rcases lt_or_gt_of_ne hxy with hxy | hyx
  · rcases lt_or_gt_of_ne hyz with hyz | hzy
    · exact ordered_not_collinear d hx hxy hyz hc
    · rcases lt_or_gt_of_ne hxz with hxz | hzx
      · apply ordered_not_collinear d hx hxz hzy
        exact hc.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
      · apply ordered_not_collinear d hz hzx hxy
        exact hc.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
  · rcases lt_or_gt_of_ne hxz with hxz | hzx
    · apply ordered_not_collinear d hy hyx hxz
      exact hc.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
    · rcases lt_or_gt_of_ne hyz with hyz | hzy
      · apply ordered_not_collinear d hy hyz hzx
        exact hc.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)
      · apply ordered_not_collinear d hz hzy hyx
        exact hc.subset (by intro p hp; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto)

theorem collinear_subset_card_le (d : ℕ) (A : Finset ℝ)
    (hA : ∀x ∈ A, 0 ≤ x) (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hB : B ⊆ A.image (point d)) (hc : Collinear ℝ (B : Set (EuclideanSpace ℝ (Fin 2)))) : B.card ≤ 2 := by
  classical
  by_contra hn
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < B.card)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hB hp)
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hB hq)
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hB hr)
  apply distinct_not_collinear d (hA x hx) (hA y hy) (hA z hz)
    (fun h => hpq (congrArg (point d) h))
    (fun h => hpr (congrArg (point d) h))
    (fun h => hqr (congrArg (point d) h))
  exact hc.subset (by
    intro p hp
    rcases hp with rfl | rfl | rfl
    · exact ‹point d x ∈ B›
    · exact hq
    · exact hr)

end FocalCurve

namespace FocalCurve

/-- The existing parameter root bound transfers to points in the Euclidean plane. -/
theorem graph_image_bound (d : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d) (A : Finset ℝ) :
    ((A.image (point d)).filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card
      ≤ d * (d + 2) := by
  classical
  rw [Finset.filter_image, Finset.card_image_of_injective _ (point_injective d)]
  exact graph_bound d F hF hd A

/-- Explicit positive parameters 1,...,m on the power graph. -/
noncomputable def centers (d m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.range m).image (fun i : ℕ => point d ((i : ℝ) + 1))

theorem centers_card (d m : ℕ) : (centers d m).card = m := by
  classical
  rw [centers, Finset.card_image_of_injective]
  · exact Finset.card_range m
  · intro i j h
    have h' := point_injective d h
    exact_mod_cast (add_right_cancel h')

theorem centers_eq_image (d m : ℕ) :
    centers d m = ((Finset.range m).image (fun i : ℕ => (i : ℝ) + 1)).image (point d) := by
  classical
  simp [centers, Finset.image_image, Function.comp_def]

theorem centers_collinear_card_le (d m : ℕ) (B : Finset (EuclideanSpace ℝ (Fin 2)))
    (hB : B ⊆ centers d m) (hc : Collinear ℝ (B : Set (EuclideanSpace ℝ (Fin 2)))) :
    B.card ≤ 2 := by
  rw [centers_eq_image] at hB
  refine collinear_subset_card_le d _ ?_ B hB hc
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  positivity

theorem centers_curve_bound (d m : ℕ) (F : MvPolynomial (Fin 2) ℝ)
    (hF : F ≠ 0) (hd : F.totalDegree ≤ d) :
    ((centers d m).filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card
      ≤ d * (d + 2) := by
  rw [centers_eq_image]
  exact graph_image_bound d F hF hd _

/-- Arbitrarily large explicit samples have no collinear triple and have
vanishing density on every nonzero polynomial of a prescribed bounded degree.
This supplies centers only; no dense-pencil hypothesis is asserted. -/
theorem exists_sparse_centers (d : ℕ) (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ T.card ∧
      (∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B ⊆ T →
        Collinear ℝ (B : Set (EuclideanSpace ℝ (Fin 2))) → B.card ≤ 2) ∧
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        (((T.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card : ℕ) : ℝ)
          < c * T.card := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (N : ℝ) ((d * (d + 2) : ℕ) / c))
  refine ⟨centers d m, ?_, centers_collinear_card_le d m, ?_⟩
  · rw [centers_card]
    have hNm : (N : ℝ) < m := (le_max_left _ _).trans_lt hm
    exact_mod_cast hNm.le
  · intro F hF hd
    have hb := centers_curve_bound d m F hF hd
    have hmc : ((d * (d + 2) : ℕ) : ℝ) < c * m := by
      have h := (le_max_right _ _).trans_lt hm
      exact (div_lt_iff₀ hc).mp h |>.trans_eq (mul_comm _ _)
    rw [centers_card]
    exact (by exact_mod_cast hb :
      (((centers d m).filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card : ℝ)
        ≤ ((d * (d + 2) : ℕ) : ℝ)).trans_lt hmc

end FocalCurve

namespace FocalCurve

/-- Initial integer-parameter samples are nested. -/
theorem centers_mono (d : ℕ) {r s : ℕ} (hrs : r ≤ s) : centers d r ⊆ centers d s := by
  classical
  exact Finset.image_subset_image (Finset.range_mono hrs)

/-- Split a single positive power-graph sample into specified anchors and centers.
The curve bound is uniform over every polynomial of degree at most d. -/
theorem split_centers (d r m : ℕ) :
    ∃ A W : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = r ∧ W.card = m ∧ Disjoint A W ∧
      A ∪ W = centers d (r + m) ∧
      (∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B ⊆ A ∪ W →
        Collinear ℝ (B : Set (EuclideanSpace ℝ (Fin 2))) → B.card ≤ 2) ∧
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        (W.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card ≤ d * (d + 2) := by
  classical
  let A := centers d r
  let V := centers d (r + m)
  let W := V \ A
  have hAV : A ⊆ V := centers_mono d (by omega)
  have hW : W.card = m := by
    rw [Finset.card_sdiff_of_subset hAV]
    simp only [A, V, centers_card]
    omega
  have hU : A ∪ W = V := Finset.union_sdiff_of_subset hAV
  refine ⟨A, W, centers_card d r, hW, (Finset.disjoint_left.mpr (fun _ ha hw => (Finset.mem_sdiff.mp hw).2 ha)), hU, ?_, ?_⟩
  · intro B hB hc
    rw [hU] at hB
    exact centers_collinear_card_le d (r + m) B hB hc
  · intro F hF hd
    exact (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)).trans
      (centers_curve_bound d (r + m) F hF hd)

/-- Arbitrarily many centers can be placed after any prescribed number of anchors.
The two sets together have no collinear triple; every degree-d curve captures
less than c times the number of centers. -/
theorem exists_sparse_partition (d r N : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ A W : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = r ∧ N ≤ W.card ∧ r ≤ W.card ∧ 0 < W.card ∧ Disjoint A W ∧
      (∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B ⊆ A ∪ W →
        Collinear ℝ (B : Set (EuclideanSpace ℝ (Fin 2))) → B.card ≤ 2) ∧
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        ((W.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card : ℝ)
          < c * W.card := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max ((N + r + 1 : ℕ) : ℝ) ((d * (d + 2) : ℕ) / c))
  have hlarge : N + r + 1 < m := by
    exact_mod_cast ((le_max_left _ _).trans_lt hm)
  have hmc : ((d * (d + 2) : ℕ) : ℝ) < c * m := by
    exact ((div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hm)).trans_eq (mul_comm _ _)
  obtain ⟨A, W, hA, hW, hdisj, _, hcol, hcurve⟩ := split_centers d r m
  refine ⟨A, W, hA, by omega, by omega, by omega, hdisj, hcol, ?_⟩
  intro F hF hd
  have hbound : ((W.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card : ℝ)
      ≤ ((d * (d + 2) : ℕ) : ℝ) := by exact_mod_cast hcurve F hF hd
  rw [hW]
  exact hbound.trans_lt hmc

/-- Adding two fresh points on each of r*m anchor-center lines gives the
specified size. With m≥r, the centers retain density at least1/(2r+2). -/
theorem completion_card_bound {r m n : ℕ} (hrm : r ≤ m)
    (hn : n = r + (2 * r + 1) * m) : n ≤ (2 * r + 2) * m := by
  nlinarith

/-- Capture bounds relative to the centers remain valid relative to any
ambient completion containing them. -/
theorem sparse_after_completion {d : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {W S : Finset (EuclideanSpace ℝ (Fin 2))} (hWS : W ⊆ S)
    (hsparse : ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ((W.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card : ℝ)
        < c * W.card) :
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ((W.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card : ℝ)
        < c * S.card := by
  intro F hF hd
  exact (hsparse F hF hd).trans_le (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Finset.card_le_card hWS) hc)

end FocalCurve

namespace FocalCurve

/-- Convert the elementary finite-subset bound to the project's no-three predicate. -/
theorem noncollinear_three_of_card_bound
    {T : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : ∀ B : Finset (EuclideanSpace ℝ (Fin 2)), B ⊆ T →
      Collinear ℝ (B : Set (EuclideanSpace ℝ (Fin 2))) → B.card ≤ 2) :
    EuclideanGeometry.NonCollinearFor 3 (T : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro A hAT hfin hcard hc
  have hsub : hfin.toFinset ⊆ T := by
    intro x hx
    exact hAT (hfin.mem_toFinset.mp hx)
  have hbound := h hfin.toFinset hsub (by simpa only [hfin.coe_toFinset] using hc)
  rw [← Set.ncard_eq_toFinset_card A hfin, hcard] at hbound
  omega

end FocalCurve
namespace FocalCurve

open EuclideanGeometry AffineSubspace
open scoped Classical

/-- The finite anchor-only obstruction in one actual ambient point set.
All prescribed anchor-center lines contain exactly four points, all other
pair-lines contain at most two, and every bounded-degree curve captures an
arbitrarily small fraction of the centers relative to that same ambient set.
The centers are not claimed to have linearly many four-point lines. -/
theorem exists_sparse_pencil_completion (d r N : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ S X A : Finset ℝ²,
      X ⊆ S ∧ A ⊆ S ∧ Disjoint X A ∧ A.card = r ∧
      N ≤ X.card ∧ r ≤ X.card ∧ 0 < X.card ∧
      S.card = r + (2 * r + 1) * X.card ∧
      (S.card : ℝ) / (2 * (r : ℝ) + 2) ≤ X.card ∧
      NonCollinearFor 5 (S : Set ℝ²) ∧
      (∀ x ∈ X, ∀ a ∈ A, (S.filter (fun p => p ∈ line[ℝ,x,a])).card = 4) ∧
      (∀ u v : ℝ², line[ℝ,u,v] ∉ (X ×ˢ A).image (fun e => line[ℝ,e.1,e.2]) →
        (S.filter (fun p => p ∈ line[ℝ,u,v])).card ≤ 2) ∧
      (∀ a ∈ A, ∃ B : Finset (AffineSubspace ℝ ℝ²), B.card = X.card ∧
        ∀ L ∈ B, a ∈ L ∧ (S.filter (fun p => p ∈ L)).card = 4) ∧
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        ((X.filter (fun p => MvPolynomial.eval (fun i => p i) F = 0)).card : ℝ)
          < c * S.card := by
  classical
  obtain ⟨A, X, hAr, hN, hrX, hXpos, hAX, hcol, hsparse⟩ :=
    exists_sparse_partition d r N c hc
  have hXA : Disjoint X A := hAX.symm
  have hbase : NonCollinearFor 3 ((X ∪ A : Finset ℝ²) : Set ℝ²) := by
    rw [Finset.union_comm]
    exact noncollinear_three_of_card_bound hcol
  obtain ⟨f, hf, hfresh, hline, htarget, hother, hfive⟩ :=
    RainbowCompletion.complete_pairs (fun S I L hL => PencilCompletion.place_on_secants S I L hL)
      X A hXA hbase
  let E := X ×ˢ A
  let I := E ×ˢ (Finset.univ : Finset (Fin 2))
  let S := (X ∪ A) ∪ I.image f
  change Set.InjOn f (I : Set _) at hf
  change Disjoint (X ∪ A) (I.image f) at hfresh
  change NonCollinearFor 5 (S : Set ℝ²) at hfive
  have hXS : X ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hAS : A ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hcard : S.card = r + (2 * r + 1) * X.card := by
    rw [Finset.card_union_of_disjoint hfresh, Finset.card_union_of_disjoint hXA,
      Finset.card_image_of_injOn hf, Finset.card_product, Finset.card_product]
    simp only [Finset.card_univ, Fintype.card_fin, hAr]
    ring
  have hcap (u v : ℝ²) : ((X ∪ A).filter (fun p => p ∈ line[ℝ,u,v])).card ≤ 2 :=
    Nat.le_of_lt_succ (RainbowCompletion.line_card_lt hbase u v)
  refine ⟨S, X, A, hXS, hAS, hXA, hAr, hN, hrX, hXpos, hcard, ?_, hfive, ?_, hother, ?_, ?_⟩
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r + 2)).mpr
    have hb := completion_card_bound hrX hcard
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_comm] using
      (show (S.card : ℝ) ≤ ((2 * r + 2) * X.card : ℕ) by exact_mod_cast hb)
  · intro x hx a ha
    exact htarget (x,a) (Finset.mem_product.mpr ⟨hx,ha⟩)
  · intro a ha
    let B := X.image (fun x => line[ℝ,x,a])
    have hinj : Set.InjOn (fun x => line[ℝ,x,a]) (X : Set ℝ²) := by
      intro x hx y hy heq
      have he : (x,a) = (y,a) := RainbowCompletion.secants_injective hXA hcap
        (show (x,a) ∈ X ×ˢ A from Finset.mem_product.mpr ⟨hx,ha⟩)
        (show (y,a) ∈ X ×ˢ A from Finset.mem_product.mpr ⟨hy,ha⟩) heq
      exact congrArg Prod.fst he
    refine ⟨B, Finset.card_image_of_injOn hinj, ?_⟩
    intro L hL
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨right_mem_affineSpan_pair ℝ x a, htarget (x,a) (Finset.mem_product.mpr ⟨hx,ha⟩)⟩
  · exact sparse_after_completion hc.le hXS hsparse

end FocalCurve
