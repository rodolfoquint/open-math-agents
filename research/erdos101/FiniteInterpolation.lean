import Mathlib

/-!
# Bounded-degree curves from dependent evaluation tuples

Choose m distinct monomials of degree at most d and evaluate them on a finite
set of points. If at least a fraction ρ of the ordered m-tuples of evaluation
vectors are linearly dependent, some nonzero polynomial of degree at most d
vanishes on at least ρ/m of the points. Tuples may repeat a point.

In each dependent tuple, one entry lies in the span of the others.
Holding the other m−1 entries fixed gives a proper subspace. Counting these
events over the m possible entries yields the result. For the dense-line
problem, the remaining task is to derive frequent dependence for one fixed
choice of monomials from the geometric configurations.

See `Erdos101Interpolation.finite_set_polynomial` for the point-set form.
-/

/- BEGIN TupleFiber -/
/-!
# A union bound from coordinate fibers

This is ordinary finite counting. Split a tuple at one coordinate using
Mathlib's `Fin.insertNthEquiv`, sum the fiber bounds over the remaining
coordinates, then sum over the possible exceptional coordinates.
The small filter-reindexing proof follows the same finite bijection pattern
used in the project's BoxAmplification module; no geometric hypothesis occurs.
-/

namespace Erdos101TupleFiber

open Finset
open scoped Classical BigOperators

private theorem filter_card_equiv {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) (P : U → Prop) (Q : V → Prop) (h : ∀ x, P x ↔ Q (e x)) :
    (univ.filter P).card = (univ.filter Q).card := by
  apply card_bij (fun x _ => e x)
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and] using
      (h x).mp (by simpa only [mem_filter, mem_univ, true_and] using hx)
  · intro x _ y _ he
    exact e.injective he
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact (h (e.symm y)).mpr (by simpa using hy)

/-- An event with at most `H` choices at a fixed coordinate has at most
`H * |A|^(m-1)` tuples. The bound holds uniformly over all other coordinates. -/
theorem coordinate_card_le {A : Type*} [Fintype A] {m H : ℕ}
    (hm : 0 < m) (i : Fin m) (E : (Fin m → A) → Prop)
    (hbound : ∀ f, (univ.filter (fun x => E (Function.update f i x))).card ≤ H) :
    (univ.filter E).card ≤ H * Fintype.card A ^ (m - 1) := by
  classical
  cases m with
  | zero => omega
  | succ k =>
    cases isEmpty_or_nonempty A with
    | inl hempty =>
      have : IsEmpty A := hempty
      have : IsEmpty (Fin (k + 1) → A) := inferInstance
      simp
    | inr hnonempty =>
      let a0 : A := Classical.choice hnonempty
      let e : ((Fin k → A) × A) ≃ (Fin (k + 1) → A) :=
        (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ => A) i)
      have he : (univ.filter (fun t : (Fin k → A) × A =>
          E (i.insertNth t.2 t.1))).card = (univ.filter E).card :=
        filter_card_equiv e _ E (fun _ => Iff.rfl)
      calc
        (univ.filter E).card =
            ∑ g : Fin k → A, (univ.filter (fun x => E (i.insertNth x g))).card := by
          rw [← he]
          simp only [card_filter]
          rw [← univ_product_univ, sum_product]
        _ ≤ ∑ _g : Fin k → A, H := by
          apply sum_le_sum
          intro g _
          simpa only [Fin.update_insertNth] using hbound (i.insertNth a0 g)
        _ = H * Fintype.card A ^ ((k + 1) - 1) := by
          simp [Nat.mul_comm]

/-- Cover a bad tuple family by `m` coordinate events with uniform fiber bound
`H`. No disjointness of these events is required. -/
theorem bad_card_le {A : Type*} [Fintype A] {m H : ℕ}
    (hm : 0 < m) (B : Finset (Fin m → A))
    (E : Fin m → (Fin m → A) → Prop)
    (hcover : ∀ f ∈ B, ∃ i, E i f)
    (hbound : ∀ i f,
      (univ.filter (fun x => E i (Function.update f i x))).card ≤ H) :
    B.card ≤ m * H * Fintype.card A ^ (m - 1) := by
  classical
  have hsub : B ⊆ univ.biUnion (fun i : Fin m => univ.filter (E i)) := by
    intro f hf
    obtain ⟨i, hi⟩ := hcover f hf
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  calc
    B.card ≤ (univ.biUnion (fun i : Fin m => univ.filter (E i))).card := card_le_card hsub
    _ ≤ ∑ i : Fin m, (univ.filter (E i)).card := card_biUnion_le
    _ ≤ ∑ _i : Fin m, H * Fintype.card A ^ (m - 1) := by
      apply sum_le_sum
      intro i _
      exact coordinate_card_le hm i (E i) (hbound i)
    _ = m * H * Fintype.card A ^ (m - 1) := by simp [Nat.mul_assoc]

end Erdos101TupleFiber
/- END TupleFiber -/

/- BEGIN InterpolationSpans -/
/-!
# Proper spans associated to a dependent finite tuple

A dependent m-tuple has an entry in the span of its other m-1 entries.
If the ambient dimension is at least m, every such other-entry span is proper.
No injectivity or geometric assumption on the evaluation map is required.
-/

namespace Erdos101Interpolation

open Finset Submodule
open scoped Classical

variable {A V : Type*} [AddCommGroup V] [Module ℝ V]

noncomputable def otherSpan {m : ℕ} (v : A → V) (f : Fin m → A) (i : Fin m) :
    Submodule ℝ V := Submodule.span ℝ
      (((univ.erase i).image (fun j => v (f j))) : Set V)

theorem otherSpan_eq {m : ℕ} (v : A → V) (f : Fin m → A) (i : Fin m) :
    otherSpan v f i = Submodule.span ℝ
      ((fun j => v (f j)) '' (Set.univ \ {i})) := by
  ext x
  simp [otherSpan]

theorem dependent_has_otherSpan {m : ℕ} (v : A → V) (f : Fin m → A)
    (h : ¬ LinearIndependent ℝ (fun i => v (f i))) :
    ∃ i, v (f i) ∈ otherSpan v f i := by
  rw [linearIndependent_iff_notMem_span] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by simpa only [otherSpan_eq] using hi⟩

theorem otherSpan_lt_top [FiniteDimensional ℝ V] {m : ℕ}
    (hm : m ≤ Module.finrank ℝ V) (v : A → V) (f : Fin m → A) (i : Fin m) :
    otherSpan v f i < ⊤ := by
  apply Submodule.lt_top_of_finrank_lt_finrank
  have hcard : ((univ.erase i).image (fun j => v (f j))).card < m := by
    apply lt_of_le_of_lt card_image_le
    simp only [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    have hi := i.isLt
    omega
  exact lt_of_le_of_lt (finrank_span_finset_le_card _) (hcard.trans_le hm)

theorem otherSpan_update {m : ℕ} (v : A → V) (f : Fin m → A) (i : Fin m) (x : A) :
    otherSpan v (Function.update f i x) i = otherSpan v f i := by
  unfold otherSpan
  congr 1
  apply congrArg (fun s : Finset V => (s : Set V))
  apply Finset.image_congr
  intro j hj
  exact congrArg v (Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)

end Erdos101Interpolation
/- END InterpolationSpans -/

/- BEGIN InterpolationConcentration -/
/-!
# Concentration from dependent evaluation tuples

The quantitative input is a count of dependent labelled tuples, not a count of
geometric boxes. The conclusion produces a nonzero linear functional vanishing
on many evaluations. No injectivity of the evaluation map is required.
-/

namespace Erdos101Interpolation

open Finset Submodule
open scoped Classical

variable {A V : Type*} [Fintype A] [AddCommGroup V] [Module ℝ V]

noncomputable def intersectionCard (v : A → V) (W : Submodule ℝ V) : ℕ :=
  (univ.filter (fun x => v x ∈ W)).card

noncomputable def dependentTuples (v : A → V) (m : ℕ) : Finset (Fin m → A) :=
  univ.filter (fun f => ¬ LinearIndependent ℝ (fun i => v (f i)))

/-- A proper subspace of maximal intersection exists because the integer-valued
intersection cardinality lies between zero and the finite number of labels. -/
theorem exists_maximal_intersection [FiniteDimensional ℝ V]
    (hV : 0 < Module.finrank ℝ V) (v : A → V) :
    ∃ W : Submodule ℝ V, W < ⊤ ∧
      ∀ U : Submodule ℝ V, U < ⊤ → intersectionCard v U ≤ intersectionCard v W := by
  let : Nontrivial V := Module.nontrivial_of_finrank_pos hV
  let C : Set ℕ := {h | ∃ W : Submodule ℝ V, W < ⊤ ∧ intersectionCard v W = h}
  have hbounded : BddAbove C := by
    refine ⟨Fintype.card A, ?_⟩
    rintro h ⟨W, _, rfl⟩
    exact (card_filter_le _ _).trans_eq (card_univ)
  have hnonempty : C.Nonempty :=
    ⟨intersectionCard v ⊥, ⊥, bot_lt_top, rfl⟩
  obtain ⟨H, hH, hmax⟩ := hbounded.exists_isGreatest_of_nonempty hnonempty
  obtain ⟨W, hW, rfl⟩ := hH
  exact ⟨W, hW, fun U hU => hmax ⟨U, hU, rfl⟩⟩

/-- A nonzero linear functional has at least the concentration supplied by any
proper subspace. This can be applied to a polynomial evaluation embedding. -/
theorem exists_functional_of_subspace (v : A → V) (W : Submodule ℝ V) (hW : W < ⊤) :
    ∃ ell : V →ₗ[ℝ] ℝ, ell ≠ 0 ∧
      intersectionCard v W ≤ (univ.filter (fun x => ell (v x) = 0)).card := by
  obtain ⟨ell, hell, hker⟩ := W.exists_le_ker_of_lt_top hW
  refine ⟨ell, hell, card_le_card ?_⟩
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _, hker (mem_filter.mp hx).2⟩

/-- The arithmetic final step, isolated from the tuple counting argument. -/
theorem concentration_of_count_bound {m : ℕ} (hm : 0 < m) (v : A → V)
    (W : Submodule ℝ V) {ρ : ℝ}
    (hcount : (dependentTuples v m).card ≤
      m * intersectionCard v W * Fintype.card A ^ (m-1))
    (hdense : ρ * (Fintype.card A : ℝ)^m ≤ (dependentTuples v m).card) :
    ρ * Fintype.card A / m ≤ intersectionCard v W := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hA : Fintype.card A = 0
  · simp [hA]
  have hnR : (0 : ℝ) < Fintype.card A := by exact_mod_cast Nat.pos_of_ne_zero hA
  have hcountR : ((dependentTuples v m).card : ℝ) ≤
      (m : ℝ) * intersectionCard v W * (Fintype.card A : ℝ)^(m-1) := by
    exact_mod_cast hcount
  have hpow : (Fintype.card A : ℝ)^m =
      (Fintype.card A : ℝ)*(Fintype.card A : ℝ)^(m-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    ring
  have hsmall : ρ * (Fintype.card A : ℝ) ≤ (m : ℝ)*intersectionCard v W := by
    apply (mul_le_mul_iff_left₀ (pow_pos hnR (m-1))).mp
    calc
      _ = ρ * (Fintype.card A : ℝ)^m := by rw [hpow]; ring
      _ ≤ (dependentTuples v m).card := hdense
      _ ≤ (m : ℝ)*intersectionCard v W*(Fintype.card A : ℝ)^(m-1) := hcountR
  exact (div_le_iff₀ hmR).mpr (by simpa [mul_comm] using hsmall)

end Erdos101Interpolation
/- END InterpolationConcentration -/

/- BEGIN CoefficientFunctional -/
/-! A nonzero functional on finite coefficient vectors has a nonzero coefficient
vector. This is the algebraic interface used with a monomial evaluation vector. -/

namespace Erdos101Interpolation

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

theorem functional_coefficients (ell : (ι → ℝ) →ₗ[ℝ] ℝ) (hell : ell ≠ 0) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ ∀ x : ι → ℝ, ell x = ∑ i, c i * x i := by
  let c : ι → ℝ := fun i => ell ((Pi.basisFun ℝ ι) i)
  have heval (x : ι → ℝ) : ell x = ∑ i, c i * x i := by
    conv_lhs => rw [← (Pi.basisFun ℝ ι).sum_repr x]
    simp [c, mul_comm]
  refine ⟨c, ?_, heval⟩
  intro hc
  apply hell
  apply LinearMap.ext
  intro x
  simpa [hc] using heval x

end Erdos101Interpolation
/- END CoefficientFunctional -/

/- BEGIN PolynomialFunctional -/
/-! Distinct monomial coefficient vectors give nonzero polynomials, with the
expected evaluation and degree bound. This file asserts no density hypothesis. -/

namespace Erdos101Interpolation

open Finset MvPolynomial
open scoped Classical

variable {σ : Type*}

noncomputable def coefficientPolynomial (I : Finset (σ →₀ ℕ)) (c : I → ℝ) :
    MvPolynomial σ ℝ := ∑ i : I, monomial (i : σ →₀ ℕ) (c i)

theorem coefficientPolynomial_coeff (I : Finset (σ →₀ ℕ)) (c : I → ℝ) (i : I) :
    coeff (i : σ →₀ ℕ) (coefficientPolynomial I c) = c i := by
  simp only [coefficientPolynomial, coeff_sum, coeff_monomial]
  simpa only [Subtype.val_inj, mem_univ, if_true] using (Finset.sum_ite_eq' (s := univ) i c)

theorem coefficientPolynomial_ne_zero (I : Finset (σ →₀ ℕ)) (c : I → ℝ) (hc : c ≠ 0) :
    coefficientPolynomial I c ≠ 0 := by
  intro h
  apply hc
  funext i
  simpa [h] using (coefficientPolynomial_coeff I c i).symm

theorem coefficientPolynomial_eval (I : Finset (σ →₀ ℕ)) (c : I → ℝ) (x : σ → ℝ) :
    eval x (coefficientPolynomial I c) =
      ∑ i : I, c i * (i : σ →₀ ℕ).prod (fun s e => x s ^ e) := by
  simp [coefficientPolynomial, eval_monomial]

theorem coefficientPolynomial_degree (I : Finset (σ →₀ ℕ)) (c : I → ℝ) {d : ℕ}
    (hd : ∀ i ∈ I, (i : σ →₀ ℕ).sum (fun _ e => e) ≤ d) :
    (coefficientPolynomial I c).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_monomial_le _ _).trans (hd i i.property)

end Erdos101Interpolation
/- END PolynomialFunctional -/

/- BEGIN InterpolationFinal -/
/-!
# Finite interpolation concentration

The dependent tuple hypothesis is explicit and independent of any geometric
configuration count. Labels may be repeated in a tuple. The polynomial form
uses a finite set of distinct monomials, so a nonzero coefficient vector gives
a nonzero polynomial without any assumption on the sample points.
-/

namespace Erdos101Interpolation

open Finset Submodule
open scoped Classical

variable {A V : Type*} [Fintype A] [AddCommGroup V] [Module ℝ V]

/-- The union bound over an entry lying in the span of all other entries. -/
theorem dependent_card_le [FiniteDimensional ℝ V] {m H : ℕ}
    (hm : 0 < m) (hdim : m ≤ Module.finrank ℝ V) (v : A → V)
    (hcap : ∀ W : Submodule ℝ V, W < ⊤ → intersectionCard v W ≤ H) :
    (dependentTuples v m).card ≤ m * H * Fintype.card A ^ (m-1) := by
  let E : Fin m → (Fin m → A) → Prop := fun i f => v (f i) ∈ otherSpan v f i
  apply Erdos101TupleFiber.bad_card_le hm (dependentTuples v m) E
  · intro f hf
    exact dependent_has_otherSpan v f (mem_filter.mp hf).2
  · intro i f
    have h := hcap (otherSpan v f i) (otherSpan_lt_top hdim v f i)
    simpa only [E, Function.update_self, otherSpan_update, intersectionCard] using h

/-- Many dependent evaluation tuples force a proper subspace containing a
positive fraction of the labels. The ambient dimension may exceed m. -/
theorem exists_concentrated_subspace [FiniteDimensional ℝ V] {m : ℕ}
    (hm : 0 < m) (hdim : m ≤ Module.finrank ℝ V) (v : A → V) {ρ : ℝ}
    (hdense : ρ * (Fintype.card A : ℝ)^m ≤ (dependentTuples v m).card) :
    ∃ W : Submodule ℝ V, W < ⊤ ∧
      ρ * Fintype.card A / m ≤ intersectionCard v W := by
  obtain ⟨W, hW, hmax⟩ := exists_maximal_intersection (hm.trans_le hdim) v
  exact ⟨W, hW, concentration_of_count_bound hm v W
    (dependent_card_le hm hdim v hmax) hdense⟩

/-- A linear functional form suitable for Veronese evaluation vectors. -/
theorem exists_concentrated_functional [FiniteDimensional ℝ V] {m : ℕ}
    (hm : 0 < m) (hdim : m ≤ Module.finrank ℝ V) (v : A → V) {ρ : ℝ}
    (hdense : ρ * (Fintype.card A : ℝ)^m ≤ (dependentTuples v m).card) :
    ∃ ell : V →ₗ[ℝ] ℝ, ell ≠ 0 ∧
      ρ * Fintype.card A / m ≤ (univ.filter (fun x => ell (v x) = 0)).card := by
  obtain ⟨W, hW, hmass⟩ := exists_concentrated_subspace hm hdim v hdense
  obtain ⟨ell, hell, hcount⟩ := exists_functional_of_subspace v W hW
  refine ⟨ell, hell, hmass.trans ?_⟩
  exact_mod_cast hcount

/-- Actual polynomial concentration for an arbitrary finite set of monomials.
No box count or geometric dependence assertion is included in the hypothesis. -/
theorem exists_concentrated_polynomial {σ : Type*}
    (I : Finset (σ →₀ ℕ)) (hI : 0 < I.card) (points : A → σ → ℝ) {d : ℕ}
    (hdegree : ∀ i ∈ I, (i : σ →₀ ℕ).sum (fun _ e => e) ≤ d) {ρ : ℝ}
    (hdense : ρ * (Fintype.card A : ℝ)^I.card ≤
      (dependentTuples (fun x (i : I) =>
        (i : σ →₀ ℕ).prod (fun s e => points x s ^ e)) I.card).card) :
    ∃ F : MvPolynomial σ ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ρ * Fintype.card A / I.card ≤
        (univ.filter (fun x => MvPolynomial.eval (points x) F = 0)).card := by
  let v : A → I → ℝ := fun x i => (i : σ →₀ ℕ).prod (fun s e => points x s ^ e)
  have hdim : I.card ≤ Module.finrank ℝ (I → ℝ) := by simp
  obtain ⟨ell, hell, hmass⟩ := exists_concentrated_functional hI hdim v hdense
  obtain ⟨c, hc, heval⟩ := functional_coefficients ell hell
  refine ⟨coefficientPolynomial I c, coefficientPolynomial_ne_zero I c hc,
    coefficientPolynomial_degree I c hdegree, ?_⟩
  have hsets : univ.filter (fun x => ell (v x) = 0) =
      univ.filter (fun x => MvPolynomial.eval (points x) (coefficientPolynomial I c) = 0) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, heval, coefficientPolynomial_eval, v]
  simpa only [hsets] using hmass


/-- Point-set form: the conclusion counts distinct sample points rather than
arbitrary labels. The tuple family is still ordered and permits repetition. -/
theorem finite_set_polynomial {σ : Type*}
    (S : Finset (σ → ℝ)) (I : Finset (σ →₀ ℕ)) (hI : 0 < I.card) {d : ℕ}
    (hdegree : ∀ i ∈ I, (i : σ →₀ ℕ).sum (fun _ e => e) ≤ d) {ρ : ℝ}
    (hdense : ρ * (S.card : ℝ)^I.card ≤
      (dependentTuples (fun x : S => fun i : I =>
        (i : σ →₀ ℕ).prod (fun s e => x.val s ^ e)) I.card).card) :
    ∃ F : MvPolynomial σ ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      ρ * S.card / I.card ≤ (S.filter (fun x => MvPolynomial.eval x F = 0)).card := by
  obtain ⟨F, hF, hdeg, hmass⟩ := exists_concentrated_polynomial I hI
    (fun x : S => x.val) hdegree (by simpa only [Fintype.card_coe] using hdense)
  refine ⟨F, hF, hdeg, ?_⟩
  have hcard : (univ.filter (fun x : S => MvPolynomial.eval x.val F = 0)).card =
      (S.filter (fun x => MvPolynomial.eval x F = 0)).card := by
    apply card_bij (fun x _ => x.val)
    · intro x hx
      exact mem_filter.mpr ⟨x.property, (mem_filter.mp hx).2⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro x hx
      exact ⟨⟨x,(mem_filter.mp hx).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
  simpa only [Fintype.card_coe, hcard] using hmass

end Erdos101Interpolation
/- END InterpolationFinal -/

