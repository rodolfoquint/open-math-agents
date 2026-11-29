import CriticalCardEnvelope
import SaturatedUnion

/-!
# Minimum class size at equality in the reserve inequality

If a failed augmentation has exactly q(|S|-1) reserved points, then every
deletion coloring splits into k classes of the same size d. The tied exchange
and the pair-completion bound of desk note 244973 force 3d ≥ 2(q+1)k+2.
-/
namespace Erdos142Palette
open Finset

theorem tight_reserve_envelope {q k : ℕ} (hq : 0<q) (hk : 0<k)
    {M S : Finset ℕ} (dis : Disjoint M S) (hs : S.Nonempty)
    {c : ℕ → Fin q × Fin k} (hc : Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (fail : ¬ Augments (Fin q × Fin k) M S) (sat : M.card=q*(S.card-1)) :
    ∃ d, S.card=k*d+1 ∧ (q+1)*k*d+1 ≤ d+3*d.choose 2 ∧ 2*(q+1)*k+2 ≤ 3*d := by
  obtain ⟨d,hd,coverage⟩ := saturated_union_covered hq hk dis hs hc critical fail sat
  obtain ⟨x,hx⟩ := hs
  obtain ⟨g,hg⟩ := critical x hx
  obtain ⟨ha,blocked⟩ := coverage x hx g hg ⟨0,hk⟩
  have total := Erdos142PaletteEnvelope.union_card_envelope blocked
  rw [card_union_of_disjoint dis,ha,sat,hd] at total
  have pos := card_pos.mpr ⟨x,hx⟩
  have size : S.card=k*d+1 := by omega
  rw [size] at total
  have eqn : (q+1)*k*d+1 = q*(k*d)+(k*d+1) := by ring
  have envelope := eqn.trans_le total
  exact ⟨d,size,envelope,lower_bound_of_completion_count envelope⟩

theorem augment_at_equality_for_small_critical_set {q k : ℕ} (hq : 0<q) (hk : 0<k)
    {M S : Finset ℕ} (dis : Disjoint M S) (hs : S.Nonempty)
    (reserved : ∃ c : ℕ → Fin q × Fin k, Proper M c)
    (critical : ∀ x ∈ S, ∃ g : ℕ → Fin k, Proper (S.erase x) g)
    (sat : M.card=q*(S.card-1)) (small : 3*(S.card-1)<k*(2*(q+1)*k+2)) :
    Augments (Fin q × Fin k) M S := by
  by_contra fail
  obtain ⟨c,hc⟩ := reserved
  obtain ⟨d,hd,_,lower⟩ := tight_reserve_envelope hq hk dis hs hc critical fail sat
  rw [hd,Nat.add_one_sub_one] at small
  have h := Nat.mul_le_mul_left k lower
  rw [mul_left_comm k 3 d] at h
  omega

end Erdos142Palette
