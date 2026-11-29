import PaletteCounting

/-! Equality cases for finite palette occupancies. The first results concern
arbitrary finite arrays; the fiber corollaries do not assume any geometry. -/

namespace PaletteCounting
open Finset

/-- A lower bound at every entry and the matching upper bound on the total
force equality at every entry. No positivity or nonemptiness is needed. -/
theorem eq_of_scaled_sum_le {ι : Type*} (I : Finset ι) (w : ι → ℕ) {k D : ℕ}
    (hlower : ∀ i ∈ I, D ≤ k * w i)
    (htotal : k * ∑ i ∈ I, w i ≤ I.card * D) :
    ∀ i ∈ I, k * w i = D := by
  classical
  have heq : (∑ _i ∈ I, D) = ∑ i ∈ I, k * w i := by
    apply le_antisymm (sum_le_sum hlower)
    simpa only [← mul_sum, sum_const, smul_eq_mul] using htotal
  intro i hi
  exact ((sum_eq_sum_iff_of_le hlower).mp heq i hi).symm

/-- The natural-number quotient formulation also forces exact equality;
any divisibility needed by this conclusion follows from the assumptions. -/
theorem eq_of_sum_eq_div {ι : Type*} (I : Finset ι) (w : ι → ℕ) {k D : ℕ}
    (hlower : ∀ i ∈ I, D ≤ k * w i)
    (htotal : (∑ i ∈ I, w i) = I.card * D / k) :
    ∀ i ∈ I, k * w i = D := by
  apply eq_of_scaled_sum_le I w hlower
  rw [htotal, Nat.mul_comm k]
  exact Nat.div_mul_le_self _ _

/-- Equality in the scaled occupancy bound determines every label fiber. -/
theorem fiber_scaled_eq_of_total {α β : Type*} [Fintype β] [DecidableEq β]
    (F : Finset α) (c : α → β) {k D : ℕ}
    (hlower : ∀ b, D ≤ k * (F.filter (fun x => c x = b)).card)
    (htotal : k * F.card = Fintype.card β * D) :
    ∀ b, k * (F.filter (fun x => c x = b)).card = D := by
  classical
  have h := eq_of_scaled_sum_le univ (fun b => (F.filter (fun x => c x = b)).card)
    (fun b _ => hlower b) (by simpa only [sum_fiber_card, card_univ] using htotal.le)
  exact fun b => h b (mem_univ b)

/-- If no fiber exceeds `d` and the total equals the number of labels times
`d`, all fibers have size `d`. In particular this applies to a deletion. -/
theorem fiber_eq_of_upper {α β : Type*} [Fintype β] [DecidableEq β]
    (F : Finset α) (c : α → β) {d : ℕ}
    (hupper : ∀ b, (F.filter (fun x => c x = b)).card ≤ d)
    (htotal : F.card = Fintype.card β * d) :
    ∀ b, (F.filter (fun x => c x = b)).card = d := by
  classical
  have heq : (∑ b : β, (F.filter (fun x => c x = b)).card) = ∑ _b : β, d := by
    simpa only [sum_fiber_card, sum_const, card_univ, smul_eq_mul] using htotal
  exact fun b => (sum_eq_sum_iff_of_le (fun b _ => hupper b)).mp heq b (mem_univ b)

end PaletteCounting
