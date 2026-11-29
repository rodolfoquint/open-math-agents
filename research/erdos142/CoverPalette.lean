import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1
import Mathlib

/-!
# An interval cover within the reserve palette gives augmentation

We select one containing cover set for each interval point and inject the
cover labels into Fin q × Fin k. Progression freeness is converted using
@maz777's public `no_positive_step` from registered reduction #41871.
The restriction-to-a-fresh-point argument is the one in the same author's
`augment_of_palette` in revised #46151. The final wrappers preserve that
target's complete native hypotheses. Additional cover or cost premises
are explicit: this module does not assert the unrestricted target.
-/

namespace Erdos142CoverPalette
open Finset
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1

theorem global_palette_of_cover {N t q k : ℕ} (hN : 0<N)
    (B : Fin t → Finset ℕ) (cover : Icc 1 N ⊆ univ.biUnion B)
    (free : ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3) (budget : t≤q*k) :
    ∃ h : ℕ → Fin q × Fin k, ∀ a d : ℕ, 0<d →
      ({a,a+d,a+2*d}:Finset ℕ) ⊆ Icc 1 N →
      ¬∃ i, ∀ v∈({a,a+d,a+2*d}:Finset ℕ), h v=i := by
  classical
  have covered (x : ℕ) (hx : x∈Icc 1 N) : ∃ i, x∈B i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (cover hx)
    exact ⟨i,hi⟩
  obtain ⟨i₀,_⟩ := covered 1 (mem_Icc.mpr ⟨le_rfl,hN⟩)
  let col (x : ℕ) : Fin t := if hx : x∈Icc 1 N then Classical.choose (covered x hx) else i₀
  have mem_col {x : ℕ} (hx : x∈Icc 1 N) : x∈B (col x) := by
    simpa only [col,dif_pos hx] using Classical.choose_spec (covered x hx)
  let e := Fintype.equivFinOfCardEq (α:=Fin q × Fin k) (n:=q*k) (by simp)
  let h (x : ℕ) : Fin q × Fin k := e.symm (Fin.castLE budget (col x))
  have labels {x y : ℕ} (eq : h x=h y) : col x=col y := by
    have ee := e.symm.injective eq
    exact Fin.ext (congrArg (fun z : Fin (q*k) => z.val) ee)
  refine ⟨h,?_⟩
  intro a d hd inside mono
  obtain ⟨i,hi⟩ := mono
  have hmem {v : ℕ} (hv : v∈({a,a+d,a+2*d}:Finset ℕ)) : v∈B (col a) := by
    have eq : col v=col a := labels ((hi v hv).trans (hi a (by simp)).symm)
    rw [←eq]
    exact mem_col (inside hv)
  apply no_positive_step (by decide : 1<3) (free (col a))
  refine ⟨a,d,hd,?_⟩
  intro j hj
  interval_cases j <;> simpa using hmem (by simp)

theorem palette_budget_of_cost {t q k : ℕ} {r cost : ℝ} (hr : 0<r)
    (hcost : (t:ℝ)*r≤cost) (hcap : cost≤((q*k:ℕ):ℝ)*r) : t≤q*k := by
  have bound : (t:ℝ)≤((q*k:ℕ):ℝ) := le_of_mul_le_mul_right (hcost.trans hcap) hr
  exact_mod_cast bound

theorem global_palette_of_cover_cost {N t q k : ℕ} {r cost : ℝ} (hN : 0<N)
    (B : Fin t → Finset ℕ) (cover : Icc 1 N ⊆ univ.biUnion B)
    (free : ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3) (hr : 0<r)
    (hcost : (t:ℝ)*r≤cost) (hcap : cost≤((q*k:ℕ):ℝ)*r) :
    ∃ h : ℕ → Fin q × Fin k, ∀ a d : ℕ, 0<d →
      ({a,a+d,a+2*d}:Finset ℕ) ⊆ Icc 1 N →
      ¬∃ i, ∀ v∈({a,a+d,a+2*d}:Finset ℕ), h v=i :=
  global_palette_of_cover hN B cover free (palette_budget_of_cost hr hcost hcap)

theorem augment_of_cover {N t q k : ℕ} (hN : 0<N)
    (B : Fin t → Finset ℕ) (cover : Icc 1 N ⊆ univ.biUnion B)
    (free : ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3) (budget : t≤q*k)
    {M S : Finset ℕ} (hm : M⊆Icc 1 N) (hs : S⊆Icc 1 N \ M) (hne : S.Nonempty) :
    ∃ U ⊆ M∪S, M.card<U.card ∧ ∃ p : ℕ → Fin q × Fin k, ∀ a d : ℕ, 0<d →
      ({a,a+d,a+2*d}:Finset ℕ) ⊆ U →
      ¬∃ i, ∀ v∈({a,a+d,a+2*d}:Finset ℕ), p v=i := by
  obtain ⟨h,proper⟩ := global_palette_of_cover hN B cover free budget
  obtain ⟨x,hx⟩ := hne
  obtain ⟨xn,xm⟩ := mem_sdiff.mp (hs hx)
  refine ⟨insert x M,insert_subset (mem_union_right _ hx) subset_union_left,?_,h,?_⟩
  · rw [card_insert_of_notMem xm]
    omega
  · intro a d hd sub
    exact proper a d hd (sub.trans (insert_subset xn hm))

theorem augment_of_cover_cost {N t q k : ℕ} {r cost : ℝ} (hN : 0<N)
    (B : Fin t → Finset ℕ) (cover : Icc 1 N ⊆ univ.biUnion B)
    (free : ∀ i, (B i : Set ℕ).IsAPOfLengthFree 3) (hr : 0<r)
    (hcost : (t:ℝ)*r≤cost) (hcap : cost≤((q*k:ℕ):ℝ)*r)
    {M S : Finset ℕ} (hm : M⊆Icc 1 N) (hs : S⊆Icc 1 N \ M) (hne : S.Nonempty) :
    ∃ U ⊆ M∪S, M.card<U.card ∧ ∃ p : ℕ → Fin q × Fin k, ∀ a d : ℕ, 0<d →
      ({a,a+d,a+2*d}:Finset ℕ) ⊆ U →
      ¬∃ i, ∀ v∈({a,a+d,a+2*d}:Finset ℕ), p v=i :=
  augment_of_cover hN B cover free (palette_budget_of_cost hr hcost hcap) hm hs hne

end Erdos142CoverPalette

namespace Erdos142PaletteTarget
open Finset

theorem native_h2_augment_of_cover :
  let triple (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d}
  let four (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d,a+3*d}
  let Proper {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C) : Prop :=
    ∀ a d : ℕ, 0 < d → edge a d ⊆ S → ¬ ∃ i, ∀ v ∈ edge a d, f v = i
  let Block {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C)
      (x : ℕ) (i : C) : Prop :=
    ∃ a d : ℕ, 0 < d ∧ x ∈ edge a d ∧ (edge a d).erase x ⊆ S ∧
      ∀ v ∈ (edge a d).erase x, f v = i
  let ExchangeStable {q k : ℕ} (N T : Finset ℕ) (f : ℕ → Fin q)
      (g : ℕ → Fin q × Fin k) : Prop :=
    ∀ (j : Fin q) (i : Fin k) (A B : Finset ℕ), A ⊆ N \ T → B ⊆ T →
      (∀ v ∈ A, f v = j) →
      (¬ ∃ a d : ℕ, 0 < d ∧ triple a d ⊆ A ∪ (T \ B).filter (fun x => g x = (j,i))) →
      A.card ≤ B.card
  ∀ n q : ℕ, 292 < n → 0 < q →
    let N := Icc 1 n
    let k := Nat.nthRoot 3 (q^2)
    ∀ initial : ℕ → Fin q, Proper four N initial →
    ∀ M ⊆ N, (∃ h : ℕ → Fin q × Fin k, Proper triple M h) →
    ∀ T ⊆ N \ M, ∀ (f : ℕ → Fin q) (g : ℕ → Fin q × Fin k),
      Proper four (N \ M) f → Proper triple T g →
      (∀ v ∈ T, (g v).1 = f v) → ExchangeStable (N \ M) T f g →
      ∀ j : Fin q, ∀ S ⊆ ((N \ M) \ T).filter (fun v => f v=j),
      S.Nonempty → (¬ ∃ c : ℕ → Fin k, Proper triple S c) →
      (∀ x ∈ S, ∃ c : ℕ → Fin k, Proper triple (S.erase x) c) →
      (∀ x ∈ S, (∀ i : Fin k, Block triple T g x (j,i)) ∧
        ∀ l : Fin q, Block four (N \ M) f x l ∨ ∀ i : Fin k, Block triple T g x (l,i)) →
      ∀ (t : ℕ) (B : Fin t → Finset ℕ), N ⊆ univ.biUnion B →
      (∀ i, (B i : Set ℕ).IsAPOfLengthFree 3) →
      t≤q*k →
      ∃ U ⊆ M ∪ S, M.card < U.card ∧ ∃ p : ℕ → Fin q × Fin k, Proper triple U p := by
  classical
  intro triple four Proper Block ExchangeStable n q hn hq N k initial hinit
    M hM colorM T hT f g hf hg agree stable j S hS nonempty resists
    deletions blockers t B cover free budget
  exact Erdos142CoverPalette.augment_of_cover (by omega) B cover free budget hM
    (fun x hx => (mem_sdiff.mp (mem_filter.mp (hS hx)).1).1) nonempty

theorem native_h2_augment_of_cover_cost :
  let triple (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d}
  let four (a d : ℕ) : Finset ℕ := {a,a+d,a+2*d,a+3*d}
  let Proper {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C) : Prop :=
    ∀ a d : ℕ, 0 < d → edge a d ⊆ S → ¬ ∃ i, ∀ v ∈ edge a d, f v = i
  let Block {C : Type} (edge : ℕ → ℕ → Finset ℕ) (S : Finset ℕ) (f : ℕ → C)
      (x : ℕ) (i : C) : Prop :=
    ∃ a d : ℕ, 0 < d ∧ x ∈ edge a d ∧ (edge a d).erase x ⊆ S ∧
      ∀ v ∈ (edge a d).erase x, f v = i
  let ExchangeStable {q k : ℕ} (N T : Finset ℕ) (f : ℕ → Fin q)
      (g : ℕ → Fin q × Fin k) : Prop :=
    ∀ (j : Fin q) (i : Fin k) (A B : Finset ℕ), A ⊆ N \ T → B ⊆ T →
      (∀ v ∈ A, f v = j) →
      (¬ ∃ a d : ℕ, 0 < d ∧ triple a d ⊆ A ∪ (T \ B).filter (fun x => g x = (j,i))) →
      A.card ≤ B.card
  ∀ n q : ℕ, 292 < n → 0 < q →
    let N := Icc 1 n
    let k := Nat.nthRoot 3 (q^2)
    ∀ initial : ℕ → Fin q, Proper four N initial →
    ∀ M ⊆ N, (∃ h : ℕ → Fin q × Fin k, Proper triple M h) →
    ∀ T ⊆ N \ M, ∀ (f : ℕ → Fin q) (g : ℕ → Fin q × Fin k),
      Proper four (N \ M) f → Proper triple T g →
      (∀ v ∈ T, (g v).1 = f v) → ExchangeStable (N \ M) T f g →
      ∀ j : Fin q, ∀ S ⊆ ((N \ M) \ T).filter (fun v => f v=j),
      S.Nonempty → (¬ ∃ c : ℕ → Fin k, Proper triple S c) →
      (∀ x ∈ S, ∃ c : ℕ → Fin k, Proper triple (S.erase x) c) →
      (∀ x ∈ S, (∀ i : Fin k, Block triple T g x (j,i)) ∧
        ∀ l : Fin q, Block four (N \ M) f x l ∨ ∀ i : Fin k, Block triple T g x (l,i)) →
      ∀ (t : ℕ) (B : Fin t → Finset ℕ), N ⊆ univ.biUnion B →
      (∀ i, (B i : Set ℕ).IsAPOfLengthFree 3) →
      ∀ r cost : ℝ, 0<r → (t:ℝ)*r≤cost → cost≤((q*k:ℕ):ℝ)*r →
      ∃ U ⊆ M ∪ S, M.card < U.card ∧ ∃ p : ℕ → Fin q × Fin k, Proper triple U p := by
  classical
  intro triple four Proper Block ExchangeStable n q hn hq N k initial hinit
    M hM colorM T hT f g hf hg agree stable j S hS nonempty resists
    deletions blockers t B cover free r cost hr hcost hcap
  exact Erdos142CoverPalette.augment_of_cover_cost (by omega) B cover free hr hcost hcap hM
    (fun x hx => (mem_sdiff.mp (mem_filter.mp (hS hx)).1).1) nonempty

end Erdos142PaletteTarget
