import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1

/-!
# Transferring secant incidences to a marked point set

The external-center theorem is the registered H2 proved in upstream PR #30234.
These lemmas take that theorem explicitly. The two-color deletion argument
uses the observation in desk note #213184. The rich-center count adapts the
pencil bound and the counting argument in the first registered reduction.
-/

namespace RainbowCurveTransfer

open EuclideanGeometry MvPolynomial
open scoped Classical

theorem rich_secants_capture
    (hsec : OMA.R_Erdos101_erdos_101_R1_H1_R1.H2)
    (d : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S →
        NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
        η * S.card ≤ T.card →
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²),
          η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
        ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
          c * S.card ≤ (T.filter (fun p => eval (fun i => p i) G = 0)).card := by
  obtain ⟨e,c,hc,N,hN⟩ := hsec d (η/2) (by positivity)
  refine ⟨max d e, min (η/2) c, lt_min (by positivity) hc, N, ?_⟩
  intro S T hsize hTS hcap F hF hdeg hT hlines
  let T0 := T.filter (fun p => eval (fun i => p i) F = 0)
  let T1 := T.filter (fun p => eval (fun i => p i) F ≠ 0)
  by_cases hzero : (η/2) * S.card ≤ T0.card
  · refine ⟨F,hF,hdeg.trans (le_max_left _ _),?_⟩
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hzero
  have hpart : T0.card + T1.card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have hT1 : (η/2) * S.card ≤ T1.card := by
    have hpartR : (T0.card : ℝ) + T1.card = T.card := by exact_mod_cast hpart
    linarith
  obtain ⟨G,hG,hGdeg,hGcard⟩ := hN S T1 hsize
    ((Finset.filter_subset _ _).trans hTS) hcap F hF hdeg
    (fun p hp => (Finset.mem_filter.mp hp).2) hT1 (by
      intro p hp
      obtain ⟨A,hA,hAL⟩ := hlines p (Finset.mem_filter.mp hp).1
      exact ⟨A, (mul_le_mul_of_nonneg_right (by linarith : η/2 ≤ η)
        (by positivity)).trans hA, hAL⟩)
  refine ⟨G,hG,hGdeg.trans (le_max_right _ _),?_⟩
  calc
    min (η/2) c * S.card ≤ c * S.card :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ _ := hGcard
    _ ≤ _ := by
      exact_mod_cast Finset.card_le_card
        (Finset.filter_subset_filter (fun p => eval (fun i => p i) G = 0)
          (Finset.filter_subset (fun p => eval (fun i => p i) F ≠ 0) T))

end RainbowCurveTransfer


namespace RainbowCurveTransfer
open EuclideanGeometry MvPolynomial
open scoped Classical

/-- The pencil deletion argument in desk note #213184.
each removed point can spoil at most one genuine line through the center. -/
theorem avoid_set_pencil {S E : Finset ℝ²} {p : ℝ²} (hp : p ∉ E)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    A.card ≤ (A.filter (fun L => ∀ q ∈ E, q ∉ L)).card + E.card := by
  classical
  let B := A.filter (fun L => ¬ ∀ q ∈ E, q ∉ L)
  have hex : ∀ L : B, ∃ q ∈ E, q ∈ L.val := by
    intro L
    have h := (Finset.mem_filter.mp L.property).2
    push Not at h
    exact h
  choose w hwE hwL using hex
  have hinj : Function.Injective (fun L : B => (⟨w L,hwE L⟩ : E)) := by
    intro L K he
    apply Subtype.ext
    have hL := hA L.val (Finset.mem_filter.mp L.property).1
    have hK := hA K.val (Finset.mem_filter.mp K.property).1
    have hw : w L = w K := congrArg Subtype.val he
    have hpw : p ≠ w L := fun h => hp (h ▸ hwE L)
    have hLK := OMA.R_Erdos101_erdos_101_R1.line_through hL.2 hL.1 (hwL L) hpw
    have hK' := OMA.R_Erdos101_erdos_101_R1.line_through hK.2 hK.1 (hwL K)
      (by simpa only [hw] using hpw)
    exact hLK.symm.trans (by simpa only [hw] using hK')
  have hcard : B.card ≤ E.card := by
    simpa using Fintype.card_le_of_injective _ hinj
  have hpart := Finset.card_filter_add_card_filter_not
    (s := A) (p := fun L => ∀ q ∈ E, q ∉ L)
  change (A.filter (fun L => ∀ q ∈ E, q ∉ L)).card + B.card = A.card at hpart
  omega

/-- Two disjoint color classes, each almost on a curve, supply two distinct
zeros of the product on every line avoiding their exceptional points. -/
theorem two_curves_good_pencil {S U V : Finset ℝ²} {p : ℝ²}
    (hUS : U ⊆ S) (hVS : V ⊆ S) (hUV : Disjoint U V)
    (hpU : p ∉ U) (hpV : p ∉ V)
    (F₁ F₂ : MvPolynomial (Fin 2) ℝ)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (U.filter (fun x => x ∈ L)).Nonempty ∧ (V.filter (fun x => x ∈ L)).Nonempty) :
    ∃ A' ⊆ A,
      A.card ≤ A'.card + (U.filter (fun x => eval (fun i => x i) F₁ ≠ 0)).card +
        (V.filter (fun x => eval (fun i => x i) F₂ ≠ 0)).card ∧
      ∀ L ∈ A', p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) (F₁ * F₂) = 0)).card := by
  classical
  let E₁ := U.filter (fun x => eval (fun i => x i) F₁ ≠ 0)
  let E₂ := V.filter (fun x => eval (fun i => x i) F₂ ≠ 0)
  let E := E₁ ∪ E₂
  let A' := A.filter (fun L => ∀ q ∈ E, q ∉ L)
  have hpE : p ∉ E := by
    simp only [E, Finset.mem_union, E₁, E₂, Finset.mem_filter]
    tauto
  have hcount := avoid_set_pencil hpE A (fun L hL => ⟨(hA L hL).1,(hA L hL).2.1⟩)
  have hE : E.card ≤ E₁.card + E₂.card := Finset.card_union_le _ _
  refine ⟨A', Finset.filter_subset _ _, by dsimp [A', E₁, E₂] at *; omega, ?_⟩
  intro L hL
  obtain ⟨hLA,havoid⟩ := Finset.mem_filter.mp hL
  obtain ⟨hpL,hfour,⟨u,hu⟩,⟨v,hv⟩⟩ := hA L hLA
  obtain ⟨huU,huL⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvV,hvL⟩ := Finset.mem_filter.mp hv
  have hu0 : eval (fun i => u i) F₁ = 0 := by
    by_contra hn
    exact havoid u (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨huU,hn⟩)) huL
  have hv0 : eval (fun i => v i) F₂ = 0 := by
    by_contra hn
    exact havoid v (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvV,hn⟩)) hvL
  have huv : u ≠ v := by
    intro he
    exact Finset.disjoint_left.mp hUV huU (he ▸ hvV)
  have hsub : {u,v} ⊆ S.filter (fun x => x ∈ L ∧ eval (fun i => x i) (F₁ * F₂) = 0) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hUS huU,huL,by simp [hu0]⟩
    · exact Finset.mem_filter.mpr ⟨hVS hvV,hvL,by simp [hv0]⟩
  refine ⟨hpL,hfour,?_⟩
  simpa [Finset.card_pair huv] using Finset.card_le_card hsub

end RainbowCurveTransfer

namespace RainbowCurveTransfer
open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Conditional transfer from two almost-covered color classes. The only
analytic input is the registered external-secant capture theorem; exceptional
points cost at most one incident line each. -/
theorem two_curves_capture
    (hsec : OMA.R_Erdos101_erdos_101_R1_H1_R1.H2)
    (d₁ d₂ : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ S T U V : Finset ℝ², N ≤ S.card → T ⊆ S → U ⊆ S → V ⊆ S →
        Disjoint T U → Disjoint T V → Disjoint U V →
        NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F₁ F₂ : MvPolynomial (Fin 2) ℝ,
        F₁ ≠ 0 → F₂ ≠ 0 → F₁.totalDegree ≤ d₁ → F₂.totalDegree ≤ d₂ →
        η * S.card ≤ T.card →
        (((U.filter (fun x => eval (fun i => x i) F₁ ≠ 0)).card +
          (V.filter (fun x => eval (fun i => x i) F₂ ≠ 0)).card : ℕ) : ℝ) ≤
          (η/2) * S.card →
        (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²),
          η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            (U.filter (fun x => x ∈ L)).Nonempty ∧
            (V.filter (fun x => x ∈ L)).Nonempty) →
        ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
          c * S.card ≤ (T.filter (fun p => eval (fun i => p i) G = 0)).card := by
  obtain ⟨e,c,hc,N,hN⟩ := rich_secants_capture hsec (d₁+d₂) (η/2) (by positivity)
  refine ⟨e,c,hc,N,?_⟩
  intro S T U V hsize hTS hUS hVS hTU hTV hUV hcap F₁ F₂ hF₁ hF₂ hd₁ hd₂ hT hbad hlines
  apply hN S T hsize hTS hcap (F₁*F₂) (mul_ne_zero hF₁ hF₂)
    ((totalDegree_mul _ _).trans (Nat.add_le_add hd₁ hd₂))
    ((mul_le_mul_of_nonneg_right (by linarith : η/2 ≤ η) (by positivity)).trans hT)
  intro p hp
  obtain ⟨A,hA,hAL⟩ := hlines p hp
  obtain ⟨A',_,hcount,hgood⟩ := two_curves_good_pencil hUS hVS hUV
    (fun h => Finset.disjoint_left.mp hTU hp h)
    (fun h => Finset.disjoint_left.mp hTV hp h) F₁ F₂ A hAL
  refine ⟨A',?_,hgood⟩
  have hcountR : (A.card : ℝ) ≤ A'.card +
      (U.filter (fun x => eval (fun i => x i) F₁ ≠ 0)).card +
      (V.filter (fun x => eval (fun i => x i) F₂ ≠ 0)).card := by
    exact_mod_cast hcount
  push_cast at hbad
  linarith

end RainbowCurveTransfer

namespace RainbowCurveTransfer

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Quadratically many four-point lines meeting W yield a linear subset
of W incident to linearly many of those lines. The pencil bound is the
one in the first registered reduction of problem 101. -/
theorem rich_centers {S W : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    {δ : ℝ} (hδ : 0 < δ) (hn : 0 < S.card) (hWS : W ⊆ S)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hmeet : ∀ L ∈ A, ∃ p ∈ W, p ∈ L)
    (hdense : δ * (S.card : ℝ)^2 ≤ A.card) :
    ∃ T ⊆ W, (δ/2)*S.card ≤ T.card ∧
      ∀ p ∈ T, (δ/2)*S.card ≤ (A.filter (fun L => p ∈ L)).card := by
  classical
  let n : ℝ := S.card
  let degree (p : ℝ²) : ℝ := (A.filter (fun L => p ∈ L)).card
  let T := W.filter (fun p => (δ/2)*n ≤ degree p)
  have hTW : T ⊆ W := Finset.filter_subset ..
  have hn' : 0 < n := by dsimp only [n]; exact_mod_cast hn
  have hsumNat : A.card ≤ ∑ p ∈ W, (A.filter (fun L => p ∈ L)).card := by
    calc
      _ = ∑ _L ∈ A, 1 := by simp
      _ ≤ ∑ L ∈ A, (W.filter (fun p => p ∈ L)).card := by
        apply Finset.sum_le_sum
        intro L hL
        obtain ⟨p,hp,hpL⟩ := hmeet L hL
        exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpL⟩⟩
      _ = _ := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hmass : (A.card : ℝ) ≤ ∑ p ∈ W, degree p := by
    dsimp only [degree]
    exact_mod_cast hsumNat
  have hhot : ∑ p ∈ T, degree p ≤ T.card * n := by
    calc
      _ ≤ ∑ _p ∈ T, n := by
        apply Finset.sum_le_sum
        intro p hp
        have hub := OMA.R_Erdos101_erdos_101_R1.pencil_bound hA (hWS (hTW hp))
        dsimp only [degree,n]
        exact_mod_cast (show (A.filter (fun L => p ∈ L)).card ≤ S.card by omega)
      _ = _ := by simp
  have hcold : ∑ p ∈ W \ T, degree p ≤ n * ((δ/2)*n) := by
    calc
      _ ≤ ∑ _p ∈ W \ T, (δ/2)*n := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpW,hpT⟩ := Finset.mem_sdiff.mp hp
        exact le_of_not_ge (fun h => hpT (Finset.mem_filter.mpr ⟨hpW,h⟩))
      _ = ((W \ T).card : ℝ) * ((δ/2)*n) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        dsimp only [n]
        exact_mod_cast Finset.card_le_card ((Finset.sdiff_subset (s := W) (t := T)).trans hWS)) (by positivity)
  refine ⟨T,hTW,?_,fun _ hp => (Finset.mem_filter.mp hp).2⟩
  change (δ/2)*n ≤ T.card
  change δ*n^2 ≤ (A.card : ℝ) at hdense
  have htotal := Finset.sum_sdiff hTW (f := degree)
  apply le_of_mul_le_mul_right (a := n) _ hn'
  nlinarith only [hmass, hhot, hcold, htotal, hdense]

/-- A single bounded-degree curve with two zeros on quadratically many
four-point lines meeting W suffices to capture a linear subset of W. -/
theorem dense_secants_capture (hsec : OMA.R_Erdos101_erdos_101_R1_H1_R1.H2)
    (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S →
        NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ)^2 ≤ A.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (∃ p ∈ W, p ∈ L) ∧
          2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →
        ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
          c*S.card ≤ (W.filter (fun p => eval (fun i => p i) G = 0)).card := by
  classical
  obtain ⟨e,c,hc,N,hN⟩ := rich_secants_capture hsec d (δ/2) (by positivity)
  refine ⟨e,c,hc,max N 1,?_⟩
  intro S W hn hWS hcap F hF hdeg A hdense hA
  obtain ⟨T,hTW,hT,hstars⟩ := rich_centers hδ (by omega) hWS
    (fun L hL => (hA L hL).1) (fun L hL => (hA L hL).2.1) hdense
  obtain ⟨G,hG,hGdeg,hmany⟩ := hN S T (by omega) (hTW.trans hWS) hcap F hF hdeg hT (by
    intro p hp
    refine ⟨A.filter (fun L => p ∈ L),hstars p hp,?_⟩
    intro L hL
    obtain ⟨hLA,hpL⟩ := Finset.mem_filter.mp hL
    exact ⟨hpL,(hA L hLA).1,(hA L hLA).2.2⟩)
  refine ⟨G,hG,hGdeg,hmany.trans ?_⟩
  exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter (fun p => eval (fun i => p i) G = 0) hTW)

end RainbowCurveTransfer

namespace RainbowCurveTransfer

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Four endpoints per line give a sharp bound on endpoint mass above
one per line, even when some lines miss the selected points entirely. -/
lemma sum_at_most_one_plus_triples {α : Type*} (A : Finset α) (k : α → ℕ)
    (hfour : ∀ L ∈ A, k L ≤ 4) :
    ∑ L ∈ A, k L ≤ A.card + 3*(A.filter (fun L => 2 ≤ k L)).card := by
  classical
  let B := A.filter (fun L => 2 ≤ k L)
  have hBA : B ⊆ A := Finset.filter_subset ..
  have hhot : ∑ L ∈ B, k L ≤ 4*B.card := by
    calc
      _ ≤ ∑ _L ∈ B, 4 := Finset.sum_le_sum fun L hL => hfour L (hBA hL)
      _ = _ := by simp [Nat.mul_comm]
  have hrest : ∑ L ∈ A \ B, k L ≤ (A \ B).card := by
    calc
      _ ≤ ∑ _L ∈ A \ B, 1 := by
        apply Finset.sum_le_sum
        intro L hL
        obtain ⟨hLA,hLB⟩ := Finset.mem_sdiff.mp hL
        have h : ¬ 2 ≤ k L := fun h => hLB (Finset.mem_filter.mpr ⟨hLA,h⟩)
        omega
      _ = _ := by simp
  change ∑ L ∈ A, k L ≤ A.card + 3*B.card
  have hsum := Finset.sum_sdiff hBA (f := k)
  have hcard := Finset.card_sdiff_add_card_eq_card hBA
  omega

/-- A positive quadratic excess above one curve incidence per line
already implies capture of marked centers. There is no restriction on
which colors contribute the incidences, or how they overlap. -/
theorem endpoint_surplus_capture (hsec : OMA.R_Erdos101_erdos_101_R1_H1_R1.H2)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ e : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
      ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S →
        NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧ ∃ p ∈ W, p ∈ L) →
        (A.card : ℝ) + ε*(S.card : ℝ)^2 ≤
          ∑ L ∈ A, ((S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card : ℝ) →
        ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
          c*S.card ≤ (W.filter (fun p => eval (fun i => p i) G = 0)).card := by
  classical
  obtain ⟨e,c,hc,N,hN⟩ := dense_secants_capture hsec d (ε/3) (by positivity)
  refine ⟨e,c,hc,N,?_⟩
  intro S W hn hWS hcap F hF hdeg A hA hsurplus
  let k (L : AffineSubspace ℝ ℝ²) := (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card
  let B := A.filter (fun L => 2 ≤ k L)
  have hfour (L) (hL : L ∈ A) : k L ≤ 4 := by
    rw [← OMA.R_Erdos101_erdos_101_R1.four_points (hA L hL).1]
    exact Finset.card_le_card (fun x hx => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2.1⟩)
  have hsum : (∑ L ∈ A, (k L : ℝ)) ≤ A.card + 3*(B.card : ℝ) := by
    dsimp only [B]
    exact_mod_cast sum_at_most_one_plus_triples A k hfour
  change (A.card : ℝ) + ε*(S.card : ℝ)^2 ≤ ∑ L ∈ A, (k L : ℝ) at hsurplus
  apply hN S W hn hWS hcap F hF hdeg B (by nlinarith only [hsum,hsurplus])
  intro L hL
  obtain ⟨hLA,hk⟩ := Finset.mem_filter.mp hL
  exact ⟨(hA L hLA).1,(hA L hLA).2,hk⟩

end RainbowCurveTransfer
