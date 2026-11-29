import TranslationIncidence
import HarmonicTangent

/-!
# Complementary-translate harmonic envelope

The noncyclic translation family is the checked finite-incidence input to
@pmcao's #51372 / @Pixelstorm44's translated-extremizer cover representation.
This module proves complementary prefix sizes, occurrence of every interior
rank, and the resulting arbitrary-set harmonic envelope. The balanced
maximum reuses the separately checked HarmonicTangent theorem. No AP-free
spacing property or unrestricted palette conclusion is asserted.
-/

/-
# Complementary sizes of noncyclic translates

The negative and positive shifts at each cut retain complementary parts
of A. These exact identities strengthen the first-moment information in
the translated-extremizer covering argument; no covering cost is assumed.
-/

namespace Erdos142TranslationIncidence
open Finset

theorem family_card_window (N : ℕ) (A : Finset ℕ) (i : Fin (2*N-1)) :
    (family N A i).card =
      (A.filter (fun y => N<y+(i.val+1) ∧ y+(i.val+1)≤2*N)).card := by
  classical
  apply card_bij (fun x _ => x+N-(i.val+1))
  · intro x hx
    obtain ⟨hb,y,hy,eq⟩ := member_iff.mp hx
    have xb := mem_Icc.mp hb
    have h : x+N-(i.val+1)=y := by omega
    rw [h]
    exact mem_filter.mpr ⟨hy,by omega,by omega⟩
  · intro x hx y hy eq
    obtain ⟨_,u,_,hu⟩ := member_iff.mp hx
    obtain ⟨_,v,_,hv⟩ := member_iff.mp hy
    omega
  · intro y hy
    obtain ⟨hy,lower,upper⟩ := mem_filter.mp hy
    refine ⟨y+(i.val+1)-N,member_iff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      y,hy,by omega⟩,?_⟩
    omega

theorem central_card {N : ℕ} {A : Finset ℕ} (hN : 0<N) (hA : A⊆Icc 1 N) :
    (family N A ⟨N-1,by omega⟩).card=A.card := by
  rw [family_card_window]
  congr 1
  ext y
  simp only [mem_filter,and_iff_left_iff_imp]
  intro hy
  have yb := mem_Icc.mp (hA hy)
  omega

theorem prefix_card {N c : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 N)
    (hc : 1≤c) (hcN : c<N) :
    (family N A ⟨2*N-c-1,by omega⟩).card=(A.filter (fun y => y≤c)).card := by
  rw [family_card_window]
  congr 1
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hy,lower,upper⟩
    exact ⟨hy,by omega⟩
  · rintro ⟨hy,le⟩
    have yb := mem_Icc.mp (hA hy)
    exact ⟨hy,by omega,by omega⟩

theorem suffix_card {N c : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 N)
    (hc : 1≤c) (hcN : c<N) :
    (family N A ⟨N-c-1,by omega⟩).card=A.card-(A.filter (fun y => y≤c)).card := by
  rw [family_card_window]
  have eq : A.filter (fun y => N<y+(N-c-1+1) ∧ y+(N-c-1+1)≤2*N) =
      A.filter (fun y => ¬y≤c) := by
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy,lower,upper⟩
      exact ⟨hy,by omega⟩
    · rintro ⟨hy,gt⟩
      have yb := mem_Icc.mp (hA hy)
      exact ⟨hy,by omega,by omega⟩
  rw [eq]
  have h := card_filter_add_card_filter_not (s:=A) (fun y => y≤c)
  omega

theorem sum_complement_pairs {N : ℕ} {A : Finset ℕ} (hN : 0<N)
    (hA : A⊆Icc 1 N) (φ : ℕ → ℝ) :
    (∑ i : Fin (2*N-1), φ (family N A i).card) = φ A.card +
      ∑ c : Fin (N-1),
        (φ (A.filter (fun y => y≤c.val+1)).card +
         φ (A.card-(A.filter (fun y => y≤c.val+1)).card)) := by
  let idx : Option (Fin (N-1) × Bool) → Fin (2*N-1)
    | none => ⟨N-1,by omega⟩
    | some (c,false) => ⟨N-(c.val+1)-1,by have := c.isLt; omega⟩
    | some (c,true) => ⟨2*N-(c.val+1)-1,by have := c.isLt; omega⟩
  have inj : Function.Injective idx := by
    intro x y eq
    have v := congrArg (fun i : Fin (2*N-1) => i.val) eq
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y =>
        obtain ⟨c,b⟩ := y
        have := c.isLt
        cases b <;> simp only [idx] at v <;> omega
    | some x =>
      obtain ⟨c,b⟩ := x
      have hc := c.isLt
      cases y with
      | none => cases b <;> simp only [idx] at v <;> omega
      | some y =>
        obtain ⟨d,e⟩ := y
        have hd := d.isLt
        cases b <;> cases e
        · have same : c=d := Fin.ext (by simpa only [idx] using (show c.val=d.val by
            simp only [idx] at v; omega))
          subst d
          rfl
        · simp only [idx] at v
          omega
        · simp only [idx] at v
          omega
        · have same : c=d := Fin.ext (by simpa only [idx] using (show c.val=d.val by
            simp only [idx] at v; omega))
          subst d
          rfl
  have bij : Function.Bijective idx := (Fintype.bijective_iff_injective_and_card idx).mpr
    ⟨inj,by simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]; omega⟩
  let e := Equiv.ofBijective idx bij
  have sum := Fintype.sum_equiv e (fun j => φ (family N A (idx j)).card)
    (fun i => φ (family N A i).card) (fun _ => rfl)
  rw [←sum,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have center : (family N A (idx none)).card=A.card := central_card hN hA
  rw [center]
  congr 1
  apply sum_congr rfl
  intro c _
  have hc : c.val+1<N := by have := c.isLt; omega
  have hp := prefix_card hA (by omega : 1≤c.val+1) hc
  have hs := suffix_card hA (by omega : 1≤c.val+1) hc
  simp only [idx,hp,hs]


end Erdos142TranslationIncidence

/- Each interior rank of a finite interval subset is attained by a cut. -/
namespace Erdos142TranslationIncidence
open Finset

theorem prefix_card_at_rank (A : Finset ℕ) (i : Fin A.card) :
    (A.filter (fun y => y≤A.orderEmbOfFin rfl i)).card=i.val+1 := by
  classical
  let e := A.orderEmbOfFin rfl
  have repr : A=univ.image e := by simp [e]
  have eq : A.filter (fun y => y≤e i) = (Iic i).image e := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,le⟩ := mem_filter.mp hx
      rw [repr] at hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨j,mem_Iic.mpr (e.le_iff_le.mp le),rfl⟩
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨by simp [e],e.monotone (mem_Iic.mp hj)⟩
  change (A.filter (fun y => y≤e i)).card=i.val+1
  rw [eq,card_image_of_injective _ e.injective,Fin.card_Iic]

theorem prefix_attains {N j : ℕ} {A : Finset ℕ} (hA : A⊆Icc 1 N)
    (hj : 1≤j) (hjr : j<A.card) :
    ∃ c : ℕ, 1≤c ∧ c<N ∧ (A.filter (fun y => y≤c)).card=j := by
  let i : Fin A.card := ⟨j-1,by omega⟩
  let next : Fin A.card := ⟨j,hjr⟩
  let e := A.orderEmbOfFin rfl
  have low := (mem_Icc.mp (hA (A.orderEmbOfFin_mem rfl i))).1
  have high := (mem_Icc.mp (hA (A.orderEmbOfFin_mem rfl next))).2
  change 1≤e i at low
  change e next≤N at high
  have lt : e i<e next := e.strictMono (by change j-1<j; omega)
  refine ⟨e i,low,by omega,?_⟩
  have card := prefix_card_at_rank A i
  change (A.filter (fun y => y≤e i)).card=j-1+1 at card
  simpa [Nat.sub_add_cancel hj] using card

end Erdos142TranslationIncidence

/- Balanced complementary harmonic sums, via the checked discrete tangent. -/
namespace Erdos142HarmonicCover

theorem balanced_pair {r x : ℕ} (hx : x≤r) :
    (harmonic x : ℝ)+(harmonic (r-x) : ℝ) ≤
      (harmonic (r/2) : ℝ)+(harmonic (r-r/2) : ℝ) := by
  have left := tangent x (r/2)
  have right := tangent (r-x) (r/2)
  have sum : (x:ℝ)+((r-x:ℕ):ℝ)=(r:ℝ) := by exact_mod_cast Nat.add_sub_of_le hx
  have positive : 0<((r/2:ℕ):ℝ)+1 := by positivity
  have parity : r-r/2=r/2 ∨ r-r/2=r/2+1 := by omega
  rcases parity with even | odd
  · have rform : r=2*(r/2) := by omega
    have rr : (r:ℝ)=2*((r/2:ℕ):ℝ) := by exact_mod_cast rform
    rw [even]
    nlinarith
  · have rform : r=2*(r/2)+1 := by omega
    have rr : (r:ℝ)=2*((r/2:ℕ):ℝ)+1 := by exact_mod_cast rform
    rw [odd,harmonic_succ]
    push_cast
    have inverse : (((r/2:ℕ):ℝ)+1)*(((r/2:ℕ):ℝ)+1)⁻¹=1 :=
      mul_inv_cancel₀ (ne_of_gt positive)
    nlinarith

end Erdos142HarmonicCover

/-
# Rank envelope for the harmonic cost of interval translations

Every interior rank occurs at a distinct cut. Keep its harmonic cost
exactly and bound the remaining cuts by the balanced complementary pair.
No progression-freeness assumption is used in this arbitrary-set bound.
-/

namespace Erdos142TranslationIncidence
open Finset

theorem complementary_rank_sum (r : ℕ) (φ : ℕ → ℝ) :
    (∑ j : Fin (r-1), (φ (j.val+1)+φ (r-(j.val+1)))) =
      2*∑ j : Fin (r-1), φ (j.val+1) := by
  have reverse : (∑ j : Fin (r-1), φ (r-(j.val+1))) = ∑ j : Fin (r-1), φ (j.val+1) := by
    apply Fintype.sum_equiv Fin.revPerm
    intro j
    congr 1
    change r-(j.val+1)=(r-1-(j.val+1))+1
    have := j.isLt
    omega
  rw [sum_add_distrib,reverse]
  ring

theorem harmonic_rank_envelope {N : ℕ} {A : Finset ℕ}
    (hA : A⊆Icc 1 N) (hne : A.Nonempty) :
    (∑ i : Fin (2*N-1), (harmonic (family N A i).card : ℝ)) ≤
      (harmonic A.card : ℝ) + 2*(∑ j : Fin (A.card-1), (harmonic (j.val+1) : ℝ)) +
      ((N-A.card:ℕ):ℝ)*((harmonic (A.card/2) : ℝ)+(harmonic (A.card-A.card/2) : ℝ)) := by
  classical
  have hr : 0<A.card := card_pos.mpr hne
  have hrN : A.card≤N := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using card_le_card hA
  have hN : 0<N := lt_of_lt_of_le hr hrN
  let P (c : Fin (N-1)) := (A.filter (fun y => y≤c.val+1)).card
  let F (c : Fin (N-1)) : ℝ := (harmonic (P c) : ℝ)+(harmonic (A.card-P c) : ℝ)
  let M : ℝ := (harmonic (A.card/2) : ℝ)+(harmonic (A.card-A.card/2) : ℝ)
  have bound (c : Fin (N-1)) : F c≤M :=
    Erdos142HarmonicCover.balanced_pair (card_le_card (filter_subset ..))
  have select (j : Fin (A.card-1)) : ∃ c : Fin (N-1), P c=j.val+1 := by
    obtain ⟨c,hc,hcN,eq⟩ := prefix_attains hA (by omega : 1≤j.val+1)
      (by have := j.isLt; omega : j.val+1<A.card)
    refine ⟨⟨c-1,by omega⟩,?_⟩
    simpa only [P,Nat.sub_add_cancel hc] using eq
  choose pick values using select
  have inj : Function.Injective pick := by
    intro j k eq
    have h := congrArg P eq
    rw [values,values] at h
    exact Fin.ext (by omega)
  let D : Finset (Fin (N-1)) := univ.image pick
  have dcard : D.card=A.card-1 := by simp [D,card_image_of_injective _ inj]
  have sumD : (∑ c∈D,F c) = 2*(∑ j : Fin (A.card-1), (harmonic (j.val+1) : ℝ)) := by
    dsimp only [D]
    rw [sum_image (fun j _ k _ eq => inj eq)]
    calc (∑ j : Fin (A.card-1), F (pick j)) =
        ∑ j : Fin (A.card-1), ((harmonic (j.val+1) : ℝ)+(harmonic (A.card-(j.val+1)) : ℝ)) := by
          apply sum_congr rfl
          intro j _
          simp only [F,values]
      _ = _ := complementary_rank_sum A.card (fun j => (harmonic j : ℝ))
  have ccard : ((univ : Finset (Fin (N-1))) \ D).card=N-A.card := by
    rw [card_sdiff_of_subset (subset_univ D),card_univ,Fintype.card_fin,dcard]
    omega
  have rest : (∑ c∈(univ : Finset (Fin (N-1))) \ D,F c) ≤ ((N-A.card:ℕ):ℝ)*M := by
    calc (∑ c∈(univ : Finset (Fin (N-1))) \ D,F c)
        ≤ ∑ _c∈(univ : Finset (Fin (N-1))) \ D,M := sum_le_sum (fun c _ => bound c)
      _ = _ := by simp only [sum_const,ccard,nsmul_eq_mul]
  have total := sum_sdiff (f:=F) (subset_univ D)
  rw [sumD] at total
  have paired := sum_complement_pairs hN hA (fun j => (harmonic j : ℝ))
  change (∑ i : Fin (2*N-1), (harmonic (family N A i).card : ℝ)) =
    (harmonic A.card : ℝ)+∑ c : Fin (N-1), F c at paired
  rw [paired]
  dsimp only [M] at rest
  linarith

end Erdos142TranslationIncidence
