import PaletteSaturation
import ReciprocalBlocking

/-!
# Covering the whole union at equality in the reserve bound

Every color class of every deletion must be able to complete every other
point of the union to a triple. The old reserved class may be selected
individually for the point that is to reenter the coloring.
-/
namespace Erdos142Palette
open Finset

theorem saturated_union_covered {q k : ℕ} (hq : 0 < q) (hk : 0 < k)
    {M S : Finset ℕ} (dis : Disjoint M S) (hs : S.Nonempty)
    {c : ℕ → Fin q × Fin k} (hc : Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (fail : ¬ Augments (Fin q × Fin k) M S) (sat : M.card=q*(S.card-1)) :
    ∃ d, S.card-1=k*d ∧ ∀ x ∈ S, ∀ g : ℕ → Fin k, Proper (S.erase x) g →
      ∀ i : Fin k, let A := (S.erase x).filter (fun y => g y=i)
        A.card=d ∧ ∀ y ∈ (M ∪ S) \ A,
          ∃ a r : ℕ, 0<r ∧ y ∈ triple a r ∧ triple a r ⊆ insert y A := by
  obtain ⟨d,hd,reserved,deletions⟩ := critical_saturation hq hk dis hs hc critical fail sat
  refine ⟨d,hd,?_⟩
  intro x hx g hg i
  let A := (S.erase x).filter (fun y => g y=i)
  have count := deletions x hx g hg i
  have sub : A ⊆ S := (filter_subset ..).trans (erase_subset ..)
  have independent : Proper A (fun _ => ()) := by
    intro a r hr inside _
    exact hg a r hr (fun v hv => (mem_filter.mp (inside hv)).1)
      ⟨i,fun v hv => (mem_filter.mp (inside hv)).2⟩
  let _ : Nonempty (Fin q × Fin k) := ⟨⟨0,hq⟩,⟨0,hk⟩⟩
  exact ⟨count,uniform_tie_blocks_union dis sub hc independent
    (fun b => count.trans (reserved b).symm) fail⟩

theorem lower_bound_of_completion_count {q k d : ℕ} (big :
    (q+1)*k*d+1 ≤ d + 3 * d.choose 2) : 2*(q+1)*k+2 ≤ 3*d := by
  have bound : 2*(d.choose 2) ≤ d*(d-1) := by
    rw [Nat.choose_two_right]
    simpa [Nat.mul_comm] using Nat.div_mul_le_self (d*(d-1)) 2
  cases d with
  | zero => simp at big
  | succ e =>
    simp only [Nat.add_one_sub_one] at bound
    by_contra! small
    have order : 3*(e+1) ≤ 2*(q+1)*k+1 := by omega
    have scaled := Nat.mul_le_mul_right (e+1) order
    nlinarith

end Erdos142Palette
