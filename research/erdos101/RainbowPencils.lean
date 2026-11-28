import OMAReductions.R_Erdos101_erdos_101_R1
import Mathlib

/-!
# Simultaneous fixed pencils in a four-colored line configuration

Given a center color X and three other colors, every rainbow line through
a point of X determines exactly one neighbor in each other color. Assume
each center has degree at least eta*n, X has at least eta*n points, and
each other color has at most n points. For 6r ≤ eta*n there are r fixed
anchors of each color and at least eta*(eta/2)^(3r)*n centers joined to
all of them by 3r distinct lines.

The argument repeatedly averages over the next color. Each previous
selected line rules out at most one new neighbor of that color. It uses
the two-point line identity from the first registered reduction and refines
the two-part projection in desk note #217203. Note #216602 proposed a
related two-color biclique extraction. The construction in note #210641
explains the incidence information
still needed for a conclusion about bounded-degree curves.
-/

/-
Finite simultaneous anchor extraction by repeated averaging. At each step at most
the number of previously selected line labels is discarded from each neighborhood.
This is a standard finite double-counting argument, independently formalized here.
It is only a combinatorial input to the Erdős101 rainbow-curve-capture question;
it does not assert curve capture or solve that registered hypothesis.
-/

open scoped BigOperators Classical

namespace FixedPencils

theorem average_neighborhood {α β : Type*} (X : Finset α) (W : Finset β)
    (N : α → Finset β) (n : ℕ) (ρ : ℝ) (hX : X.Nonempty)
    (hn : 0 < n) (hρ : 0 < ρ) (hW : W.card ≤ n)
    (hsub : ∀ x ∈ X, N x ⊆ W)
    (hdeg : ∀ x ∈ X, ρ * n ≤ ((N x).card : ℝ)) :
    ∃ a ∈ W, ρ * X.card ≤ ((X.filter fun x => a ∈ N x).card : ℝ) := by
  classical
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨x, hx⟩ := hX
  have hNx : (N x).Nonempty := Finset.card_pos.mp (by
    have hh := (mul_pos hρ hn').trans_le (hdeg x hx)
    exact_mod_cast hh)
  have hWne : W.Nonempty := hNx.mono (hsub x hx)
  have hcount : (∑ a ∈ W, ((X.filter fun x => a ∈ N x).card : ℝ)) =
      ∑ x ∈ X, ((N x).card : ℝ) := by
    simp_rw [Finset.cast_card, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hf : W.filter (fun a => a ∈ N x) = N x := by
      ext a
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun ha => ⟨hsub x hx ha, ha⟩⟩
    rw [← Finset.sum_filter, hf]
  have htotal : (W.card : ℝ) * (ρ * X.card) ≤
      ∑ a ∈ W, ((X.filter fun x => a ∈ N x).card : ℝ) := by
    rw [hcount]
    calc
      (W.card : ℝ) * (ρ * X.card) ≤ (n : ℝ) * (ρ * X.card) := by
        gcongr
      _ = ∑ x ∈ X, (ρ * n) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum hdeg
  apply Finset.exists_le_of_sum_le hWne
  simpa using htotal

theorem fresh_card {β ι : Type*} (V : Finset β) (label : β → ι)
    (F : Finset ι) (hinj : Set.InjOn label (V : Set β)) :
    V.card ≤ (V.filter fun a => label a ∉ F).card + F.card := by
  classical
  have hb : (V.filter fun a => label a ∈ F).card ≤ F.card := by
    calc
      _ = ((V.filter fun a => label a ∈ F).image label).card :=
        (Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))).symm
      _ ≤ F.card := Finset.card_le_card (by
        intro b hb
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
        exact (Finset.mem_filter.mp ha).2)
  have heq := Finset.card_filter_add_card_filter_not (s := V) (p := fun a => label a ∈ F)
  omega

theorem simultaneous_pencils {α β ι : Type*}
    (X : Finset α) (W : Fin 3 → Finset β) (N : Fin 3 → α → Finset β)
    (label : α → β → ι) (n : ℕ) (η : ℝ)
    (hX : X.Nonempty) (hn : 0 < n) (hη : 0 < η)
    (hW : ∀ c, (W c).card ≤ n)
    (hsub : ∀ c x, x ∈ X → N c x ⊆ W c)
    (hinj : ∀ c x, x ∈ X → Set.InjOn (label x) (N c x : Set β))
    (hdeg : ∀ c x, x ∈ X → η * n ≤ ((N c x).card : ℝ))
    (t : ℕ) (σ : Fin t → Fin 3) (ht : 2 * (t : ℝ) ≤ η * n) :
    ∃ a : Fin t → β, (∀ i, a i ∈ W (σ i)) ∧
      ∃ Y : Finset α, Y ⊆ X ∧ (X.card : ℝ) * (η / 2) ^ t ≤ Y.card ∧
        ∀ x ∈ Y, (∀ i, a i ∈ N (σ i) x) ∧
          Function.Injective (fun i => label x (a i)) := by
  classical
  induction t with
  | zero =>
      refine ⟨Fin.elim0, (fun i => Fin.elim0 i), X, Finset.Subset.refl _, ?_, ?_⟩
      · simp
      · intro x hx
        exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ t ih =>
      obtain ⟨a, ha, Y, hYX, hYcard, hY⟩ :=
        ih (fun i => σ i.castSucc) (by push_cast at ht ⊢; linarith)
      have hη2 : 0 < η / 2 := by positivity
      have hYne : Y.Nonempty := Finset.card_pos.mp (by
        have hxpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
        have hh := (mul_pos hxpos (pow_pos hη2 t)).trans_le hYcard
        exact_mod_cast hh)
      let fresh : α → Finset β := fun x =>
        (N (σ (Fin.last t)) x).filter fun b =>
          label x b ∉ Finset.univ.image (fun i : Fin t => label x (a i))
      have hfsub : ∀ x ∈ Y, fresh x ⊆ W (σ (Fin.last t)) := by
        intro x hx b hb
        exact hsub _ _ (hYX hx) (Finset.mem_filter.mp hb).1
      have hfdeg : ∀ x ∈ Y, (η / 2) * n ≤ ((fresh x).card : ℝ) := by
        intro x hx
        have hc := fresh_card (N (σ (Fin.last t)) x) (label x)
          (Finset.univ.image (fun i : Fin t => label x (a i))) (hinj _ _ (hYX hx))
        have hi : (Finset.univ.image (fun i : Fin t => label x (a i))).card ≤ t := by
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin t)))
            (f := fun i => label x (a i))
        have hc' : ((N (σ (Fin.last t)) x).card : ℝ) ≤ (fresh x).card + t := by
          exact_mod_cast (hc.trans (Nat.add_le_add_left hi _))
        have hd := hdeg (σ (Fin.last t)) x (hYX hx)
        push_cast at ht
        nlinarith
      obtain ⟨b, hb, hcount⟩ := average_neighborhood Y (W (σ (Fin.last t))) fresh
        n (η / 2) hYne hn hη2 (hW _) hfsub hfdeg
      refine ⟨Fin.snoc a b, ?_, Y.filter (fun x => b ∈ fresh x),
        (Finset.filter_subset _ _).trans hYX, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using hb
        · simpa using ha j
      · calc
          (X.card : ℝ) * (η / 2) ^ (t + 1) =
              (η / 2) * ((X.card : ℝ) * (η / 2) ^ t) := by rw [pow_succ]; ring
          _ ≤ (η / 2) * Y.card := mul_le_mul_of_nonneg_left hYcard hη2.le
          _ ≤ _ := hcount
      · intro x hx
        obtain ⟨hxY, hxFresh⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxN, hxAvoid⟩ := Finset.mem_filter.mp hxFresh
        obtain ⟨hxOld, hxInj⟩ := hY x hxY
        constructor
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa using hxN
          · simpa using hxOld j
        · have heq : (fun i : Fin (t + 1) => label x ((Fin.snoc a b : Fin (t + 1) → β) i)) =
              (Fin.snoc (fun i => label x (a i)) (label x b) : Fin (t + 1) → ι) := by
            funext i
            refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
          rw [heq]
          apply Fin.snoc_injective_of_injective hxInj
          rintro ⟨i, hi⟩
          exact hxAvoid (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)

end FixedPencils

namespace RainbowPencils
open EuclideanGeometry
open scoped Classical

theorem neighbors_bijective {S W : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    {p : ℝ²} (hp : p ∉ W)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      (W.filter (fun q => q ∈ L)).card = 1) :
    let N := W.filter (fun q => line[ℝ,p,q] ∈ B)
    (N.image (fun q => line[ℝ,p,q]) = B.filter (fun L => p ∈ L)) ∧
    Set.InjOn (fun q => line[ℝ,p,q]) (N : Set ℝ²) ∧
    N.card = (B.filter (fun L => p ∈ L)).card := by
  classical
  let N := W.filter (fun q => line[ℝ,p,q] ∈ B)
  let ray (q : ℝ²) := line[ℝ,p,q]
  have hIm : N.image ray = B.filter (fun L => p ∈ L) := by
    ext L
    constructor
    · intro h
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).2, left_mem_affineSpan_pair ℝ p q⟩
    · intro h
      obtain ⟨hL,hpL⟩ := Finset.mem_filter.mp h
      obtain ⟨hfour,hcard⟩ := hB L hL
      obtain ⟨q,hq⟩ := Finset.card_pos.mp (by omega : 0 < (W.filter (fun q => q ∈ L)).card)
      obtain ⟨hqW,hqL⟩ := Finset.mem_filter.mp hq
      have hne : p ≠ q := fun he => hp (he ▸ hqW)
      have he : ray q = L := OMA.R_Erdos101_erdos_101_R1.line_through hfour hpL hqL hne
      exact Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hqW, (show ray q ∈ B by rw [he]; exact hL)⟩, he⟩
  have hinj : Set.InjOn ray (N : Set ℝ²) := by
    intro q hq r hr he
    obtain ⟨hqW,hqB⟩ := Finset.mem_filter.mp hq
    obtain ⟨hrW,_⟩ := Finset.mem_filter.mp hr
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (hB (ray q) hqB).2
    have hqL : q ∈ W.filter (fun v => v ∈ ray q) :=
      Finset.mem_filter.mpr ⟨hqW, right_mem_affineSpan_pair ℝ p q⟩
    have hrL : r ∈ W.filter (fun v => v ∈ ray q) :=
      Finset.mem_filter.mpr ⟨hrW, he ▸ right_mem_affineSpan_pair ℝ p r⟩
    rw [hu,Finset.mem_singleton] at hqL hrL
    exact hqL.trans hrL.symm
  refine ⟨hIm,hinj,?_⟩
  rw [← hIm, Finset.card_image_of_injOn hinj]

end RainbowPencils

namespace RainbowPencils

open EuclideanGeometry
open scoped Classical

/-- The geometric data for averaging anchors of any prescribed colors.
The exact pencil degree works for all three colors simultaneously. -/
theorem rainbow_neighbor_data {S X : Finset ℝ²} (W : Fin 3 → Finset ℝ²)
    {B : Finset (AffineSubspace ℝ ℝ²)} {η : ℝ}
    (hDis : ∀ c, Disjoint X (W c)) (hSub : ∀ c, W c ⊆ S)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ c, ((W c).filter (fun q => q ∈ L)).card = 1)
    (hDeg : ∀ p ∈ X, η*(S.card:ℝ) ≤ (B.filter (fun L => p ∈ L)).card) :
    let N (c : Fin 3) (p : ℝ²) := (W c).filter (fun q => line[ℝ,p,q] ∈ B)
    (∀ c, (W c).card ≤ S.card) ∧
    (∀ c p, N c p ⊆ W c) ∧
    (∀ c p, p ∈ X → Set.InjOn (fun q => line[ℝ,p,q]) (N c p : Set ℝ²)) ∧
    (∀ c p, p ∈ X → η*(S.card:ℝ) ≤ (N c p).card) := by
  dsimp only
  refine ⟨fun c => Finset.card_le_card (hSub c), fun _ _ => Finset.filter_subset _ _, ?_, ?_⟩
  · intro c p hp
    have hnot := Finset.disjoint_left.mp (hDis c) hp
    exact (neighbors_bijective hnot (fun L hL => ⟨(hB L hL).1,(hB L hL).2 c⟩)).2.1
  · intro c p hp
    have hnot := Finset.disjoint_left.mp (hDis c) hp
    rw [(neighbors_bijective hnot (fun L hL => ⟨(hB L hL).1,(hB L hL).2 c⟩)).2.2]
    exact hDeg p hp

end RainbowPencils

namespace RainbowPencils

open EuclideanGeometry
open scoped Classical

/-- Each of the three colors contributes exactly r fixed anchors. A positive
fraction of the centers see all 3r along distinct rainbow lines. -/
theorem fixed_three_color_pencils {S X : Finset ℝ²} (W : Fin 3 → Finset ℝ²)
    {B : Finset (AffineSubspace ℝ ℝ²)} {η : ℝ} (r : ℕ)
    (hη : 0 < η) (hn : 0 < S.card) (hX : η * (S.card : ℝ) ≤ X.card)
    (hr : 6 * (r : ℝ) ≤ η * S.card) (hDis : ∀ c, Disjoint X (W c))
    (hSub : ∀ c, W c ⊆ S)
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      ∀ c, ((W c).filter (fun q => q ∈ L)).card = 1)
    (hDeg : ∀ p ∈ X, η*(S.card : ℝ) ≤ (B.filter fun L => p ∈ L).card) :
    ∃ a : Fin 3 × Fin r → ℝ², (∀ i, a i ∈ W i.1) ∧ ∃ Y ⊆ X,
      (η * (η/2)^(3*r)) * S.card ≤ (Y.card : ℝ) ∧
      (∀ p ∈ Y, ∀ i, line[ℝ,p,a i] ∈ B) ∧
      (∀ p ∈ Y, Function.Injective (fun i => line[ℝ,p,a i])) := by
  classical
  let N (c : Fin 3) (p : ℝ²) := (W c).filter fun q => line[ℝ,p,q] ∈ B
  obtain ⟨hsizes,hsub,hinj,hdeg⟩ := rainbow_neighbor_data W hDis hSub hB hDeg
  have hXpos : 0 < X.card := by
    exact_mod_cast (lt_of_lt_of_le (mul_pos hη (by exact_mod_cast hn)) hX)
  let e : Fin 3 × Fin r ≃ Fin (3*r) := finProdFinEquiv
  have ht : 2 * ((3*r : ℕ) : ℝ) ≤ η * S.card := by
    push_cast
    linarith
  obtain ⟨a,ha,Y,hYX,hsize,hgood⟩ := FixedPencils.simultaneous_pencils
    X W N (fun p q => line[ℝ,p,q]) S.card η (Finset.card_pos.mp hXpos) hn hη
    hsizes (fun c p _ => hsub c p) hinj hdeg (3*r) (fun i => (e.symm i).1) ht
  refine ⟨a ∘ e,?_,Y,hYX,?_,?_,?_⟩
  · intro i
    simpa [Function.comp_def] using ha (e i)
  · calc
      (η*(η/2)^(3*r))*S.card = (η*S.card)*(η/2)^(3*r) := by ring
      _ ≤ X.card*(η/2)^(3*r) := mul_le_mul_of_nonneg_right hX (by positivity)
      _ ≤ _ := hsize
  · intro p hp i
    exact (Finset.mem_filter.mp ((hgood p hp).1 (e i))).2
  · intro p hp
    exact (hgood p hp).2.comp e.injective

end RainbowPencils
