import ReserveSize

/-!
# Rounded occupancy for each reserved label

If adding more points is impossible, every individual reserved label must
hold at least as many points as the largest color class in a k-colorable
deletion. Summing this integer lower bound across the reserve retains the
rounding loss from splitting a critical deletion into k classes.
-/
namespace Erdos142Palette
open Finset

theorem one_label_bound {C D : Type*} [Fintype D] [DecidableEq C] [DecidableEq D]
    {M S A : Finset ℕ} (dis : Disjoint M S) (sub : A ⊆ S)
    {c : ℕ → C} {g : ℕ → D} (hc : Proper M c) (hg : Proper A g)
    (fail : ¬ Augments C M S) (b : C) :
    A.card ≤ Fintype.card D * (M.filter (fun x => c x=b)).card := by
  classical
  have each (i : D) : (A.filter (fun x => g x=i)).card ≤ (M.filter (fun x => c x=b)).card := by
    let E := A.filter (fun x => g x=i)
    have hi : Proper E (fun _ => ()) := by
      intro a d hd hsub _
      apply hg a d hd (fun v hv => (mem_filter.mp (hsub hv)).1)
      exact ⟨i,fun v hv => (mem_filter.mp (hsub hv)).2⟩
    let emb : Unit ↪ C := ⟨fun _ => b,fun _ _ _ => Subsingleton.elim _ _⟩
    have h := occupancy_of_no_augmentation dis ((filter_subset _ _).trans sub) hc hi {b}
      emb (fun _ => mem_singleton_self b) fail
    simpa [E] using h
  calc
    A.card = ∑ i : D, (A.filter (fun x => g x=i)).card := (PaletteCounting.sum_fiber_card A g).symm
    _ ≤ ∑ _i : D, (M.filter (fun x => c x=b)).card := sum_le_sum (fun i _ => each i)
    _ = _ := by simp

theorem rounded_critical_bound {q k : ℕ} {M S : Finset ℕ} (hk : 0<k)
    (dis : Disjoint M S) (hs : S.Nonempty) (colorM : ∃ c : ℕ → Fin q × Fin k, Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (fail : ¬ Augments (Fin q × Fin k) M S) :
    (q*k) * ((S.card-1+(k-1))/k) ≤ M.card := by
  obtain ⟨c,hc⟩ := colorM
  obtain ⟨x,hx⟩ := hs
  obtain ⟨g,hg⟩ := critical x hx
  let amount := (S.card-1+(k-1))/k
  have each (b : Fin q × Fin k) : amount ≤ (M.filter (fun y => c y=b)).card := by
    have raw := one_label_bound dis (erase_subset x S) hc hg fail b
    rw [card_erase_of_mem hx,Fintype.card_fin] at raw
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hk).mpr
    rw [Nat.succ_mul,mul_comm _ k]
    omega
  calc
    (q*k)*amount = ∑ _b : Fin q × Fin k, amount := by simp
    _ ≤ ∑ b : Fin q × Fin k, (M.filter (fun y => c y=b)).card := sum_le_sum (fun b _ => each b)
    _ = _ := PaletteCounting.sum_fiber_card M c

theorem augment_below_rounded_threshold {q k : ℕ} {M S : Finset ℕ} (hk : 0<k)
    (dis : Disjoint M S) (hs : S.Nonempty) (colorM : ∃ c : ℕ → Fin q × Fin k, Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (small : M.card < (q*k)*((S.card-1+(k-1))/k)) : Augments (Fin q × Fin k) M S := by
  by_contra fail
  exact (Nat.not_lt_of_ge (rounded_critical_bound hk dis hs colorM critical fail)) small

end Erdos142Palette
