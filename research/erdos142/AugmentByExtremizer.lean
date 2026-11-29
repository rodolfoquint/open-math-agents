import ExtremizerAlteration
import CoverPalette

/-!
# Augmentation from the translated extremizer budget

This is the native revised 46151 hypothesis list. The only additional
premise compares the verified whole-interval cover cost with qk times r,
where r is the maximum size of a three-term-progression-free subset.
-/
namespace Erdos142PaletteTarget
open Finset Erdos142 Real

theorem native_h2_augment_of_extremizer_cost :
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
      min (2*(n:ℝ)*log n + r 3 n)
        (2*(n:ℝ)*log (r 3 n : ℝ) + r 3 n + n) ≤ ((q*k:ℕ):ℝ)*(r 3 n : ℝ) →
      ∃ U ⊆ M ∪ S, M.card < U.card ∧ ∃ p : ℕ → Fin q × Fin k, Proper triple U p := by
  classical
  intro triple four Proper Block ExchangeStable n q hn hq N k initial hinit
    M hM colorM T hT f g hf hg agree stable j S hS nonempty resists deletions blockers enough
  obtain ⟨t,B,cover,free,price⟩ :=
    Erdos142TranslatedFamily.length_best_cost (N:=n) (by omega) (by decide : 1<3)
  have pos : (0:ℝ)<r 3 n := by
    exact_mod_cast Erdos142TranslatedFamily.three_extremizer_pos (N:=n) (by omega)
  exact Erdos142CoverPalette.augment_of_cover_cost (by omega) B cover (fun i => (free i).2)
    pos price enough hM (fun x hx => (mem_sdiff.mp (mem_filter.mp (hS hx)).1).1) nonempty

end Erdos142PaletteTarget
