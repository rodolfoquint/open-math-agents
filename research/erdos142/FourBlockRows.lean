import FourAPCompletion
import MixedRowSize

/-!
# Full blocking-row cost in revised Erdős 142 #46151.H2

The native wrappers preserve every definition and hypothesis of @maz777's
revised target, head f5db997911b1da52b32eb2fd4c3c449c6dd8e581. The new
four-term completion count is combined with the checked mixed-row bounds,
which use @pmcao's note #244973 for triple completions. The resulting
strict numerical criterion is sufficient for augmentation; this does not
claim to solve the remaining unrestricted H2.
-/

namespace Erdos142BlockRows
open Finset Erdos142Palette

theorem four_block_mem {C : Type*} [DecidableEq C] {R : Finset ℕ}
    {f : ℕ → C} {x : ℕ} {l : C} (h : Block four R f x l) :
    x ∈ FourAPCompletion.completions (R.filter (fun v => f v=l)) := by
  obtain ⟨a,d,hd,hit,inside,mono⟩ := h
  apply FourAPCompletion.completion_mem_of_erase hd hit
  intro v hv
  exact mem_filter.mpr ⟨inside hv,mono v hv⟩

theorem all_rows_ambient {q k b u n : ℕ} (hk : 0<k) {S T M : Finset ℕ}
    {f : ℕ → Fin q} {g : ℕ → Fin q × Fin k} {j : Fin q}
    (hm : M ⊆ Icc 1 n) (ht : T ⊆ Icc 1 n \ M)
    (hs : S ⊆ (Icc 1 n \ M) \ T) (mono : ∀ x∈S,f x=j)
    (aligned : ∀ v∈T,(g v).1=f v)
    (main : ∀ x∈S,∀ i : Fin k,Block triple T g x (j,i))
    (rest : ∀ x∈S,∀ l : Fin q,Block four (Icc 1 n \ M) f x l ∨
      ∀ i : Fin k,Block triple T g x (l,i))
    (bsmall : 3*b.choose 2 < S.card)
    (usmall : 2*u.choose 3+3*(u/k).choose 2 < S.card) :
    M.card+S.card+k*(b+1)+(q-1)*(u+1) ≤ n := by
  have size : M.card+(Icc 1 n \ M).card ≤ n := by
    have h := card_sdiff_add_card_eq_card hm
    rw [Nat.card_Icc] at h
    omega
  have cost := all_rows_count hk hs mono ht aligned main rest
    (fun l _ => ⟨FourAPCompletion.completions ((Icc 1 n \ M).filter (fun v => f v=l)),
      fun _ _ h => four_block_mem h,FourAPCompletion.completion_bound _⟩)
    bsmall usmall size
  omega

end Erdos142BlockRows

namespace Erdos142PaletteTarget
open Finset

theorem native_h2_block_rows :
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
      ∀ b u : ℕ, 3*b.choose 2 < S.card →
      2*u.choose 3+3*(u/k).choose 2 < S.card →
      M.card+S.card+k*(b+1)+(q-1)*(u+1) ≤ n := by
  classical
  intro triple four Proper Block ExchangeStable n q hn hq N k initial hinit
    M hM colorM T hT f g hf hg agree stable j S hS nonempty resists
    deletions blockers b u bsmall usmall
  have hk : 0<k := by
    obtain ⟨c,_⟩ := colorM
    exact (Nat.zero_le _).trans_lt (c 0).2.isLt
  have rows := Erdos142BlockRows.all_rows_ambient hk hM hT
    (fun x hx => (mem_filter.mp (hS hx)).1)
    (fun x hx => (mem_filter.mp (hS hx)).2) agree
    (fun x hx => (blockers x hx).1) (fun x hx => (blockers x hx).2) bsmall usmall
  exact rows

theorem native_h2_rounded_with_rows :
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
      ∀ b u : ℕ, 3*b.choose 2 < S.card →
      2*u.choose 3+3*(u/k).choose 2 < S.card →
      (¬ (∃ U ⊆ M ∪ S, M.card < U.card ∧ ∃ p : ℕ → Fin q × Fin k, Proper triple U p)) →
      (q*k)*((S.card-1+(k-1))/k)+S.card+k*(b+1)+(q-1)*(u+1) ≤ n := by
  classical
  intro triple four Proper Block ExchangeStable n q hn hq N k initial hinit
    M hM colorM T hT f g hf hg agree stable j S hS nonempty resists
    deletions blockers b u bsmall usmall fail
  have hk : 0<k := by
    obtain ⟨c,_⟩ := colorM
    exact (Nat.zero_le _).trans_lt (c 0).2.isLt
  have rows := Erdos142BlockRows.all_rows_ambient hk hM hT
    (fun x hx => (mem_filter.mp (hS hx)).1)
    (fun x hx => (mem_filter.mp (hS hx)).2) agree
    (fun x hx => (blockers x hx).1) (fun x hx => (blockers x hx).2) bsmall usmall
  have dis : Disjoint M S := disjoint_left.mpr (by
    intro v hvM hvS
    have inside := (mem_sdiff.mp (mem_filter.mp (hS hvS)).1).1
    exact (mem_sdiff.mp inside).2 hvM)
  have reserve := Erdos142Palette.rounded_critical_bound hk dis nonempty colorM deletions fail
  omega

theorem native_h2_augment_above_ambient_cost :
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
      ∀ b u : ℕ, 3*b.choose 2 < S.card →
      2*u.choose 3+3*(u/k).choose 2 < S.card →
      n < (q*k)*((S.card-1+(k-1))/k)+S.card+k*(b+1)+(q-1)*(u+1) →
      ∃ U ⊆ M ∪ S, M.card < U.card ∧ ∃ p : ℕ → Fin q × Fin k, Proper triple U p := by
  classical
  intro triple four Proper Block ExchangeStable n q hn hq N k initial hinit
    M hM colorM T hT f g hf hg agree stable j S hS nonempty resists
    deletions blockers b u bsmall usmall large
  by_contra fail
  have hk : 0<k := by
    obtain ⟨c,_⟩ := colorM
    exact (Nat.zero_le _).trans_lt (c 0).2.isLt
  have rows := Erdos142BlockRows.all_rows_ambient hk hM hT
    (fun x hx => (mem_filter.mp (hS hx)).1)
    (fun x hx => (mem_filter.mp (hS hx)).2) agree
    (fun x hx => (blockers x hx).1) (fun x hx => (blockers x hx).2) bsmall usmall
  have dis : Disjoint M S := disjoint_left.mpr (by
    intro v hvM hvS
    have inside := (mem_sdiff.mp (mem_filter.mp (hS hvS)).1).1
    exact (mem_sdiff.mp inside).2 hvM)
  have reserve := Erdos142Palette.rounded_critical_bound hk dis nonempty colorM deletions fail
  omega

end Erdos142PaletteTarget
