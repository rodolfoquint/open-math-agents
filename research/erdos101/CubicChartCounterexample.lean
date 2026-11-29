import Mathlib
import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
# Counterexample to the chart hypothesis #59511.H4 for Erdős 101

The proposed chart excludes a certain triple in every affine subspace of the
real plane. Taking the full plane and two distinct abscissae in the open chart
interval contradicts this exclusion. @ChristFollower873461 observed this in
desk note #306867 and used the full-plane observation in #45453. To refute the full implication one must also exhibit
arbitrarily large configurations satisfying all of its hypotheses.

For m at least one take n=6m, S consisting of the integer points (t,t³) for
−3m ≤ t ≤ 2m, and the same irreducible cubic Y−X³ for all three curves. For
each integer x from 1 to m and y from m+1 to 2m, select the triple at
abscissae x, y and −x−y. There are exactly m²=n²/36 selected triples.
Their chord lines are all distinct: the three possible intersections of the
chord with the cubic have abscissae x, y and −x−y. The two ordered positive
abscissae recover the input pair. Each triple has all required coordinate
separations, the exact affine parameter and the signed determinant identity.

The theorem OMA.disproof negates the canonical H4 declaration of
@DPS0340's reduction #59511 directly. Two further theorems verify that the same
grid also refutes its earlier chart claims #48079.H2 and #41068.H1. The original Erdős 101 statement concerns lines through four
points with no five collinear. The graph-polynomial irreducibility argument
uses Mathlib's irreducible_mul_X_add. The canonical reduction imports are
frozen at 1e700f740ef8f81c60cfc4e7e387c3d681f5d3a8.
-/

/-
The irreducible cubic graph polynomial for the #59511.H4 diagnostic.
This uses Mathlib's `MvPolynomial.irreducible_mul_X_add`, whose proof treats
one distinguished variable as a univariate linear polynomial. No project
reduction or geometric counterexample is assumed here.
-/

namespace Erdos101CubicPolynomial

open MvPolynomial

theorem cubic_irreducible :
    Irreducible (X (1 : Fin 2) - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ) := by
  have hvars : (1 : Fin 2) ∉ (-(X 0 : MvPolynomial (Fin 2) ℝ) ^ 3).vars := by
    intro h
    have h' := vars_pow (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) 3
    simp only [vars_neg] at h
    have := h' h
    simp at this
  simpa [sub_eq_add_neg] using
    irreducible_mul_X_add (1 : MvPolynomial (Fin 2) ℝ) (-(X 0)^3) 1
      one_ne_zero (by simp) hvars isRelPrime_one_left

theorem cubic_totalDegree :
    (X (1 : Fin 2) - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ).totalDegree = 3 := by
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt]
  · simp
  · simp

theorem cubic_eval (x : ℝ) :
    eval (fun i : Fin 2 => ![x, x^3] i)
      (X (1 : Fin 2) - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ) = 0 := by
  simp

theorem cubic_eval_euclidean (x : ℝ) :
    eval (fun i : Fin 2 => (!₂[x, x^3] : EuclideanSpace ℝ (Fin 2)) i)
      (X (1 : Fin 2) - X 0 ^ 3 : MvPolynomial (Fin 2) ℝ) = 0 := by
  simp

theorem exists_irreducible_cubic :
    ∃ P : MvPolynomial (Fin 2) ℝ, Irreducible P ∧ P.totalDegree = 3 ∧
      ∀ x : ℝ, eval (fun i : Fin 2 => ![x, x^3] i) P = 0 :=
  ⟨X 1 - X 0 ^ 3, cubic_irreducible, cubic_totalDegree, cubic_eval⟩

end Erdos101CubicPolynomial

/- The all-affine-subspaces exclusion in @DPS0340's #59511 chart conclusion
fails at the top affine subspace, as already observed by @ChristFollower873461
in desk note #306867. This is an independent formalization of that observation. Two distinct first coordinates on one graph
and any point on a second graph already contradict it. This proves that the
conclusion is impossible; it does not assert that the full quantified H4 is
false without supplying its polynomial/incidence antecedents. -/
namespace ChartTopObstruction
open EuclideanGeometry MvPolynomial
open scoped EuclideanGeometry

/-- No positive-radius graphs satisfy an exclusion over all affine subspaces. -/
theorem no_graph_exclusion (r : ℝ) (α β γ : ℝ → ℝ) (hr : 0 < r) :
    ¬(∀ L : AffineSubspace ℝ ℝ², ∀ a b q : ℝ², a ≠ b → a ∈ L → b ∈ L → q ∈ L →
      ∀ u ∈ Set.Ioo (-r) r, ∀ v ∈ Set.Ioo (-r) r, ∀ y ∈ Set.Ioo (-r) r,
      ¬((a = !₂[u,α u] ∧ b = !₂[v,α v] ∧ (q = !₂[y,β y] ∨ q = !₂[y,γ y])) ∨
        (a = !₂[u,β u] ∧ b = !₂[v,β v] ∧ (q = !₂[y,α y] ∨ q = !₂[y,γ y])) ∨
        (a = !₂[u,γ u] ∧ b = !₂[v,γ v] ∧ (q = !₂[y,α y] ∨ q = !₂[y,β y])))) := by
  intro hex
  have hzero : (0:ℝ) ∈ Set.Ioo (-r) r := ⟨by linarith,hr⟩
  have hhalf : r/2 ∈ Set.Ioo (-r) r := ⟨by linarith,by linarith⟩
  have hne : (!₂[0,α 0] : ℝ²) ≠ !₂[r/2,α (r/2)] := by
    intro h
    have hc := congrArg (fun x : ℝ² => x 0) h
    change (0 : ℝ) = r / 2 at hc
    linarith
  have h := hex ⊤ !₂[0,α 0] !₂[r/2,α (r/2)] !₂[0,β 0]
    hne (by simp) (by simp) (by simp) 0 hzero (r/2) hhalf 0 hzero
  exact h (Or.inl ⟨rfl,rfl,Or.inl rfl⟩)

/-- The entire literal chart conclusion of #59511.H4 is impossible for all F,G,H. -/
theorem no_chart_conclusion (F G H : MvPolynomial (Fin 2) ℝ) :
    ¬(∃ (e : ℝ² ≃ᵃ[ℝ] ℝ²)(r : ℝ) (α β γ f₁ f₂ f₃ : ℝ → ℝ), 0 < r ∧
  let I := Set.Ioo (-r) r
  ContinuousOn α I ∧ ContinuousOn β I ∧ ContinuousOn γ I ∧
  ContinuousOn f₁ I ∧ ContinuousOn f₂ I ∧ ContinuousOn f₃ I ∧
  Set.InjOn f₁ I ∧ Set.InjOn f₂ I ∧ Set.InjOn f₃ I ∧ (∀ x ∈ I, α x < β x ∧ β x < γ x) ∧
  (∀ x ∈ I, eval (fun i => e.symm !₂[x, α x] i) F = 0 ∧
    eval (fun i => e.symm !₂[x, β x] i) G = 0 ∧ eval (fun i => e.symm !₂[x, γ x] i) H = 0) ∧
  (∀ L : AffineSubspace ℝ ℝ², ∀ a b q : ℝ², a ≠ b → a ∈ L → b ∈ L → q ∈ L →
    ∀ u ∈ I, ∀ v ∈ I, ∀ y ∈ I,
    ¬ ((a = !₂[u, α u] ∧ b = !₂[v, α v] ∧ (q = !₂[y, β y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, β u] ∧ b = !₂[v, β v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, γ y])) ∨
       (a = !₂[u, γ u] ∧ b = !₂[v, γ v] ∧ (q = !₂[y, α y] ∨ q = !₂[y, β y])))) ∧
  (∀ u ∈ I, ∀ v ∈ I, ∀ w ∈ I,
    Collinear ℝ ({!₂[u, α u], !₂[v, β v], !₂[w, γ w]} : Set ℝ²) ↔ f₁ u + f₂ v + f₃ w = 0)) := by
  rintro ⟨e,r,α,β,γ,f₁,f₂,f₃,hr,hchart⟩
  dsimp only at hchart
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hex,_⟩ := hchart
  exact no_graph_exclusion r α β γ hr hex

end ChartTopObstruction

/- A quadratic number of triples on a cubic graph using a linear number of points. -/
namespace DenseCubicGrid
open EuclideanGeometry Finset
open scoped Classical

noncomputable def point (x : ℝ) : ℝ² := !₂[x,x^3]

def leftIndex {m : ℕ} (i : Fin m) : ℤ := (i.val : ℤ)+1
def rightIndex {m : ℕ} (j : Fin m) : ℤ := (m : ℤ)+j.val+1

noncomputable def carrier (m : ℕ) : Finset ℝ² :=
  (Icc (-(3*(m:ℤ))) (2*m)).image fun t : ℤ => point (t:ℝ)

theorem carrier_card {m : ℕ} (hm : 0 < m) : (carrier m).card ≤ 6*m := by
  apply le_trans card_image_le
  rw [Int.card_Icc]
  omega

theorem point_mem {m : ℕ} {t : ℤ} (lo : -(3*(m:ℤ)) ≤ t) (hi : t ≤ 2*m) :
    point (t:ℝ) ∈ carrier m := mem_image.mpr ⟨t,mem_Icc.mpr ⟨lo,hi⟩,rfl⟩

theorem index_bounds {m : ℕ} (i j : Fin m) :
    0 < leftIndex i ∧ leftIndex i ≤ m ∧ (m:ℤ) < rightIndex j ∧ rightIndex j ≤ 2*m := by
  have := i.isLt
  have := j.isLt
  dsimp [leftIndex,rightIndex]
  omega

noncomputable def triple {m : ℕ} (u : Fin m × Fin m) :
    (carrier m) × (carrier m) × (carrier m) := by
  have a := (index_bounds u.1 u.2).1
  have b := (index_bounds u.1 u.2).2.1
  have c := (index_bounds u.1 u.2).2.2.1
  have d := (index_bounds u.1 u.2).2.2.2
  exact (⟨point (leftIndex u.1),point_mem (by omega) (by omega)⟩,
    ⟨point (rightIndex u.2),point_mem (by omega) (by omega)⟩,
    ⟨point ((-leftIndex u.1-rightIndex u.2:ℤ):ℝ),point_mem (by omega) (by omega)⟩)

theorem left_triple {m : ℕ} (u : Fin m × Fin m) : ((triple u).1 : ℝ²)=point (leftIndex u.1) := rfl

theorem right_triple {m : ℕ} (u : Fin m × Fin m) : ((triple u).2.1 : ℝ²)=point (rightIndex u.2) := rfl

theorem third_triple {m : ℕ} (u : Fin m × Fin m) :
    ((triple u).2.2 : ℝ²)=point ((-leftIndex u.1-rightIndex u.2:ℤ):ℝ) := rfl

theorem point_zero (x : ℝ) : point x 0 = x := rfl

theorem point_one (x : ℝ) : point x 1 = x^3 := rfl

theorem triple_injective (m : ℕ) : Function.Injective (@triple m) := by
  intro u v h
  have l := congrArg (fun t : (carrier m) × (carrier m) × (carrier m) => (t.1 : ℝ²) 0) h
  have r := congrArg (fun t : (carrier m) × (carrier m) × (carrier m) => (t.2.1 : ℝ²) 0) h
  change (leftIndex u.1 : ℝ) = (leftIndex v.1 : ℝ) at l
  change (rightIndex u.2 : ℝ) = (rightIndex v.2 : ℝ) at r
  have x : leftIndex u.1=leftIndex v.1 := by exact_mod_cast l
  have y : rightIndex u.2=rightIndex v.2 := by exact_mod_cast r
  dsimp [leftIndex,rightIndex] at x y
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

noncomputable def triples (m : ℕ) : Finset ((carrier m) × (carrier m) × (carrier m)) :=
  univ.image (@triple m)

theorem triples_card (m : ℕ) : (triples m).card=m^2 := by
  rw [triples,card_image_of_injective _ (triple_injective m)]
  simp [pow_two]

end DenseCubicGrid

/- Real cubic-graph chord identities for the dense-grid witness in #59511.H4.
The universal-affine-subspace issue was identified in @ChristFollower873461's
desk note #306867. These independent geometric lemmas supply the chord
injectivity needed for a dense configuration; they alone do not refute H4. -/
namespace CubicChords

noncomputable def graphPoint (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, x^3]

@[simp] theorem graphPoint_zero (x : ℝ) : graphPoint x 0 = x := rfl
@[simp] theorem graphPoint_one (x : ℝ) : graphPoint x 1 = x^3 := rfl

theorem graphPoint_injective : Function.Injective graphPoint := by
  intro x y h
  exact congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h

/-- A point of the cubic on a chord has one of the three specified abscissae. -/
theorem chord_root {x y t : ℝ}
    (ht : graphPoint t ∈ line[ℝ, graphPoint x, graphPoint y]) :
    (t-x)*(t-y)*(t+x+y) = 0 := by
  obtain ⟨r,hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ht
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hr
  have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hr
  simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    graphPoint_zero, graphPoint_one, smul_eq_mul] at h0 h1
  linear_combination -h1+(x^2+x*y+y^2)*h0

/-- The third root is negative, so a positive point on the chord is an endpoint. -/
theorem positive_chord_point {x y t : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 < t) (hmem : graphPoint t ∈ line[ℝ, graphPoint x, graphPoint y]) :
    t=x ∨ t=y := by
  have h := chord_root hmem
  have hn : t+x+y ≠ 0 := by linarith
  have hz := (mul_eq_zero.mp h).resolve_right hn
  simpa only [sub_eq_zero] using mul_eq_zero.mp hz

/-- Ordered positive endpoint pairs determine distinct cubic chords. -/
theorem positive_chord_eq {x y x' y' : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x < y)
    (hx' : 0 < x') (hy' : 0 < y') (hxy' : x' < y')
    (heq : line[ℝ, graphPoint x, graphPoint y] = line[ℝ, graphPoint x', graphPoint y']) :
    x=x' ∧ y=y' := by
  have hmx : graphPoint x' ∈ line[ℝ, graphPoint x, graphPoint y] := by
    rw [heq]
    exact left_mem_affineSpan_pair _ _ _
  have hmy : graphPoint y' ∈ line[ℝ, graphPoint x, graphPoint y] := by
    rw [heq]
    exact right_mem_affineSpan_pair _ _ _
  rcases positive_chord_point hx hy hx' hmx with h1 | h1 <;>
    rcases positive_chord_point hx hy hy' hmy with h2 | h2 <;>
    constructor <;> linarith

/-- The third root has the explicit affine parameter (-2x-y)/(y-x). -/
theorem third_affine {x y : ℝ} (hxy : x ≠ y) :
    graphPoint (-x-y) =
      (1-((-2*x-y)/(y-x))) • graphPoint x + ((-2*x-y)/(y-x)) • graphPoint y := by
  have hd : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
  ext i
  fin_cases i <;>
    simp [graphPoint, PiLp.add_apply, PiLp.smul_apply] <;>
    field_simp <;> ring

/-- Positive ordered endpoints and their negative third root are a nondegenerate
collinear triple, with the affine parameter explicitly supplied. -/
theorem positive_third_data {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧
      graphPoint (-x-y) = (1-r) • graphPoint x + r • graphPoint y) ∧
    Collinear ℝ ({graphPoint x, graphPoint y, graphPoint (-x-y)} :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  let r : ℝ := (-2*x-y)/(y-x)
  have hr : r < 0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hxy)
  have he := third_affine (ne_of_lt hxy)
  refine ⟨⟨r,ne_of_lt hr,by linarith,he⟩,?_⟩
  have hm : graphPoint (-x-y) ∈ line[ℝ,graphPoint x,graphPoint y] := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
    refine ⟨r,?_⟩
    rw [AffineMap.lineMap_apply_module]
    exact he.symm
  have hc := (collinear_insert_iff_of_mem_affineSpan hm).2 (collinear_pair ℝ (graphPoint x) (graphPoint y))
  convert hc using 1
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end CubicChords

/- The grid consists of nondegenerate collinear triples on distinct lines. -/
namespace DenseCubicGrid
open Finset EuclideanGeometry
open scoped Classical

theorem real_bounds {m : ℕ} (u : Fin m × Fin m) :
    (0:ℝ) < (leftIndex u.1:ℝ) ∧ (leftIndex u.1:ℝ) < (rightIndex u.2:ℝ) := by
  obtain ⟨x,l,r,_⟩ := index_bounds u.1 u.2
  exact ⟨by exact_mod_cast x,by exact_mod_cast l.trans_lt r⟩

theorem third_triple_real {m : ℕ} (u : Fin m × Fin m) :
    ((triple u).2.2 : ℝ²)=point (-(leftIndex u.1:ℝ) - (rightIndex u.2:ℝ)) := by
  rw [third_triple,Int.cast_sub,Int.cast_neg]

theorem chord_injective (m : ℕ) :
    (triples m : Set ((carrier m) × (carrier m) × (carrier m))).InjOn
      (fun t => line[ℝ,(t.1 : ℝ²),(t.2.1 : ℝ²)]) := by
  intro t ht s hs heq
  obtain ⟨u,_,rfl⟩ := mem_image.mp ht
  obtain ⟨v,_,rfl⟩ := mem_image.mp hs
  have hu := real_bounds u
  have hv := real_bounds v
  obtain ⟨l,r⟩ := CubicChords.positive_chord_eq hu.1 (hu.1.trans hu.2) hu.2
    hv.1 (hv.1.trans hv.2) hv.2 heq
  have x : leftIndex u.1=leftIndex v.1 := by exact_mod_cast l
  have y : rightIndex u.2=rightIndex v.2 := by exact_mod_cast r
  dsimp [leftIndex,rightIndex] at x y
  have e : u=v := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  exact congrArg triple e

theorem geometric_data {m : ℕ} {t : (carrier m) × (carrier m) × (carrier m)} (mem : t ∈ triples m) :
    let A : ℝ² := t.1
    let B : ℝ² := t.2.1
    let C : ℝ² := t.2.2
    (A 0 ≠ B 0 ∧ A 0 ≠ C 0 ∧ B 0 ≠ C 0 ∧ A 1 ≠ B 1 ∧ Collinear ℝ ({A,B,C} : Set ℝ²)) ∧
    (A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ (∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧ C=(1-r) • A+r • B) ∧
      (C 1-A 1)*(B 0-A 0)=(B 1-A 1)*(C 0-A 0)) := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp mem
  dsimp only
  rw [left_triple,right_triple,third_triple_real]
  let x : ℝ := leftIndex u.1
  let y : ℝ := rightIndex u.2
  have hx : 0 < x := (real_bounds u).1
  have hxy : x < y := (real_bounds u).2
  have hz : -x-y < x := by linarith
  have hyz : -x-y < y := by linarith
  have cu : x^3 < y^3 := pow_lt_pow_left₀ hxy hx.le (by decide)
  obtain ⟨rat,col⟩ := CubicChords.positive_third_data hx hxy
  refine ⟨⟨hxy.ne,hz.ne',hyz.ne',cu.ne,col⟩,⟨?_,?_,?_,rat,?_⟩⟩
  · exact fun e => hxy.ne (congrArg (fun p : ℝ² => p 0) e)
  · exact fun e => hz.ne' (congrArg (fun p : ℝ² => p 0) e)
  · exact fun e => hyz.ne' (congrArg (fun p : ℝ² => p 0) e)
  · simp only [point_zero,point_one]
    ring

end DenseCubicGrid

/- All three polynomial incidences for the canonical grid and its fixed density. -/
namespace DenseCubicGrid
open EuclideanGeometry MvPolynomial Finset
open Erdos101CubicPolynomial

theorem grid_incidence {m : ℕ} {t : (carrier m) × (carrier m) × (carrier m)} (mt : t ∈ triples m) :
    let P : MvPolynomial (Fin 2) ℝ := X 1 - X 0 ^ 3
    eval (fun i => (t.1 : ℝ²) i) P = 0 ∧ eval (fun i => (t.2.1 : ℝ²) i) P = 0 ∧
    eval (fun i => (t.2.2 : ℝ²) i) P = 0 ∧ (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 ∧
    (t.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧ (t.2.1 : ℝ²) 0 ≠ (t.2.2 : ℝ²) 0 ∧
    (t.1 : ℝ²) 1 ≠ (t.2.1 : ℝ²) 1 ∧ Collinear ℝ ({(t.1 : ℝ²),(t.2.1 : ℝ²),(t.2.2 : ℝ²)} : Set ℝ²) := by
  classical
  obtain ⟨u,_,rfl⟩ := mem_image.mp mt
  refine ⟨?_,?_,?_,(geometric_data mt).1⟩
  · exact cubic_eval_euclidean _
  · exact cubic_eval_euclidean _
  · exact cubic_eval_euclidean _

theorem grid_density (m : ℕ) : (1/36:ℝ)*((6*m:ℕ):ℝ)^2 ≤ (triples m).card := by
  rw [triples_card]
  push_cast
  ring_nf
  exact le_rfl

end DenseCubicGrid

/- The cubic-grid witnesses meet every premise of #59511.H4, at every
sufficiently large scale. Its universal affine-subspace conclusion is therefore
a false auxiliary step of the reduction. -/
open EuclideanGeometry MvPolynomial DenseCubicGrid Erdos101CubicPolynomial

theorem OMA.disproof : ¬ OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h
  obtain ⟨N,hN⟩ := h 3 (1/36 : ℝ) (by norm_num)
  let m := N+1
  let P : MvPolynomial (Fin 2) ℝ := X 1-X 0^3
  have hm : 0 < m := Nat.succ_pos _
  have large : N ≤ 6*m := by dsimp [m]; omega
  have irr : Irreducible P := cubic_irreducible
  have deg : P.totalDegree = 3 := cubic_totalDegree
  have lo : 2 ≤ P.totalDegree := by omega
  have conclusions := hN (6*m) large (carrier m) (carrier_card hm) P P P irr irr irr
    lo lo lo deg.le deg.le deg.le (triples m) (grid_density m) (chord_injective m)
    (fun _ mem => grid_incidence mem) (fun _ mem => (geometric_data mem).2)
  exact ChartTopObstruction.no_chart_conclusion P P P conclusions

/- The same grid satisfies the weaker incidence hypotheses in the two earlier chart conclusions. -/
namespace CubicChartAncestors
open EuclideanGeometry MvPolynomial DenseCubicGrid Erdos101CubicPolynomial

theorem previous_chart_false : ¬ OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h
  obtain ⟨N,hN⟩ := h 3 (1/36 : ℝ) (by norm_num)
  let m := N+1
  let P : MvPolynomial (Fin 2) ℝ := X 1-X 0^3
  have hm : 0 < m := Nat.succ_pos _
  have large : N ≤ 6*m := by dsimp [m]; omega
  have irr : Irreducible P := cubic_irreducible
  have deg : P.totalDegree = 3 := cubic_totalDegree
  have lo : 2 ≤ P.totalDegree := by omega
  have conclusions := hN (6*m) large (carrier m) (carrier_card hm) P P P irr irr irr
    lo lo lo deg.le deg.le deg.le (triples m) (grid_density m) (chord_injective m)
    (fun _ mem => grid_incidence mem)
  exact ChartTopObstruction.no_chart_conclusion P P P conclusions


theorem first_chart_false : ¬ OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1.H1 := by
  intro h
  obtain ⟨N,hN⟩ := h 3 (1/36 : ℝ) (by norm_num)
  let m := N+1
  let P : MvPolynomial (Fin 2) ℝ := X 1-X 0^3
  have hm : 0 < m := Nat.succ_pos _
  have large : N ≤ 6*m := by dsimp [m]; omega
  have irr : Irreducible P := cubic_irreducible
  have deg : P.totalDegree = 3 := cubic_totalDegree
  have lo : 2 ≤ P.totalDegree := by omega
  have conclusions := hN (6*m) large (carrier m) (carrier_card hm) P P P irr irr irr
    lo lo lo deg.le deg.le deg.le (triples m) (grid_density m) (chord_injective m)
    (by
      intro t mt
      obtain ⟨f,g,k,ab,ac,bc,_,col⟩ := grid_incidence mt
      exact ⟨f,g,k,ab,ac,bc,col⟩)
  exact ChartTopObstruction.no_chart_conclusion P P P conclusions


end CubicChartAncestors
