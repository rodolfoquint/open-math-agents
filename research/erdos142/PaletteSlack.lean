import PaletteSaturation
import ReciprocalBlocking

/-! Quantitative near-equality for the reserved-palette argument.
The deficit and tight-label conclusions use simultaneous replacement, while
the final cover invokes the tied replacement proved in ReciprocalBlocking.
This is distinct from the single-point barrier for the original reserved
color classes in @pmcao's notes #244973 and #245015. -/

namespace PaletteCounting
open Finset

/-- Each label above the common lower bound spends at least one unit of
excess; therefore at most `E` labels can be above that bound. -/
theorem tight_labels_of_excess {α β : Type*} [Fintype β] [DecidableEq β]
    (F : Finset α) (c : α → β) {d E : ℕ}
    (hlower : ∀ b, d ≤ (F.filter (fun x => c x = b)).card)
    (htotal : F.card = Fintype.card β * d + E) :
    (∑ b : β, ((F.filter (fun x => c x = b)).card - d)) = E ∧
      (univ.filter (fun b => d < (F.filter (fun x => c x = b)).card)).card ≤ E ∧
      Fintype.card β - E ≤
        (univ.filter (fun b => (F.filter (fun x => c x = b)).card = d)).card := by
  classical
  have hsum : (∑ b : β, ((F.filter (fun x => c x = b)).card - d)) = E := by
    have h : (∑ b : β, ((F.filter (fun x => c x = b)).card - d)) +
        Fintype.card β * d = F.card := by
      rw [← sum_fiber_card F c]
      calc
        _ = ∑ b : β, (((F.filter (fun x => c x = b)).card - d) + d) := by
          rw [sum_add_distrib]; simp
        _ = _ := sum_congr rfl (fun b _ => Nat.sub_add_cancel (hlower b))
    omega
  have hlarge : (univ.filter (fun b => d < (F.filter (fun x => c x = b)).card)).card ≤ E := by
    calc
      _ = ∑ b : β, if d < (F.filter (fun x => c x = b)).card then 1 else 0 := by simp
      _ ≤ ∑ b : β, ((F.filter (fun x => c x = b)).card - d) := by
        apply sum_le_sum
        intro b _
        split_ifs <;> omega
      _ = E := hsum
  refine ⟨hsum, hlarge, ?_⟩
  have part := card_filter_add_card_filter_not (s := (univ : Finset β))
    (fun b => (F.filter (fun x => c x = b)).card = d)
  have hpred (b : β) : ((F.filter (fun x => c x = b)).card ≠ d) ↔
      d < (F.filter (fun x => c x = b)).card := by have := hlower b; omega
  simp_rw [hpred] at part
  rw [card_univ] at part
  omega

/-- The excess over the average dominates the gap between the largest
class and the average. In particular, slack below `q` forces exact balance. -/
theorem scaled_max_deficit {q k D d h : ℕ} (hclass : D ≤ k * d)
    (hreserve : (q*k)*d ≤ q*D+h) :
    q * (k*d-D) ≤ h ∧ (h < q → k*d = D) := by
  have hid : q*(k*d-D) + q*D = (q*k)*d := by
    rw [← mul_add, Nat.sub_add_cancel hclass, mul_assoc]
  constructor
  · omega
  · intro small
    by_contra ne
    have pos : 1 ≤ k*d-D := by omega
    have bound := Nat.mul_le_mul_left q pos
    simp only [mul_one] at bound
    omega

/-- The union of all fibers of size `d` has exactly `d` times as many
points as there are such labels. -/
theorem tight_points_card {α β : Type*} [Fintype β] [DecidableEq β]
    (F : Finset α) (c : α → β) (d : ℕ) :
    (F.filter (fun x => (F.filter (fun y => c y=c x)).card=d)).card =
      (univ.filter (fun b => (F.filter (fun y => c y=b)).card=d)).card*d := by
  classical
  let T := univ.filter (fun b => (F.filter (fun y => c y=b)).card=d)
  have h := sum_card_fiberwise_eq_card_filter F T c
  simp only [T, mem_filter, mem_univ, true_and] at h
  rw [← h]
  exact sum_const_nat (fun b hb => (mem_filter.mp hb).2)

end PaletteCounting

namespace Erdos142Palette
open Finset

/-- A largest class of any deletion coloring yields tight reserved labels.
The union of those labels, together with S, is blocked by that class after
a tied replacement. The parameter h is exactly the reserve's excess size. -/
theorem slack_replacement_cover {q k h : ℕ} (hk : 0 < k)
    {M S : Finset ℕ} (dis : Disjoint M S) {c : ℕ → Fin q × Fin k}
    (hc : Proper M c) {x : ℕ} (hx : x ∈ S) {g : ℕ → Fin k}
    (hg : Proper (S.erase x) g) (fail : ¬ Augments (Fin q × Fin k) M S)
    (slack : M.card = q*(S.card-1)+h) :
    ∃ i : Fin k, let A := (S.erase x).filter (fun y => g y=i)
      let d := A.card
      let E := M.card-(q*k)*d
      (∀ j : Fin k, ((S.erase x).filter (fun y => g y=j)).card ≤ d) ∧
      S.card-1 ≤ k*d ∧ q*(k*d-(S.card-1)) ≤ h ∧
      (∀ b : Fin q × Fin k, d ≤ (M.filter (fun y => c y=b)).card) ∧
      M.card=(q*k)*d+E ∧ E≤h ∧
      (q*k)-E ≤ (univ.filter (fun b => (M.filter (fun y => c y=b)).card=d)).card ∧
      (∀ b : Fin q × Fin k, (M.filter (fun y => c y=b)).card=d →
        ∀ y ∈ (M.filter (fun v => c v=b) ∪ S) \ A,
          ∃ a r : ℕ, 0<r ∧ y∈triple a r ∧ triple a r⊆insert y A) := by
  classical
  obtain ⟨i, _, himax⟩ := exists_max_image (univ : Finset (Fin k))
    (fun i => ((S.erase x).filter (fun y => g y=i)).card)
    ⟨⟨0,hk⟩,mem_univ _⟩
  let A := (S.erase x).filter (fun y => g y=i)
  let d := A.card
  let E := M.card-(q*k)*d
  have hmax (j : Fin k) : ((S.erase x).filter (fun y => g y=j)).card ≤ d :=
    himax j (mem_univ j)
  have hD : S.card-1 ≤ k*d := by
    have bound := sum_le_sum (s := (univ : Finset (Fin k))) (fun j _ => hmax j)
    simpa only [PaletteCounting.sum_fiber_card, card_erase_of_mem hx,
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using bound
  have hM (b : Fin q × Fin k) : d ≤ (M.filter (fun y => c y=b)).card :=
    color_class_le_reserved_label dis (erase_subset x S) hc hg fail i b
  have htotal : (q*k)*d ≤ M.card := by
    have bound := sum_le_sum (s := (univ : Finset (Fin q × Fin k))) (fun b _ => hM b)
    simpa only [PaletteCounting.sum_fiber_card, sum_const, card_univ,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul] using bound
  have hmass : M.card=(q*k)*d+E := (Nat.add_sub_of_le htotal).symm
  have hdeficit := (PaletteCounting.scaled_max_deficit hD (by simpa [slack] using htotal)).1
  have hE : E≤h := by
    have scaled := Nat.mul_le_mul_left q hD
    rw [← mul_assoc] at scaled
    omega
  have tight := (PaletteCounting.tight_labels_of_excess M c hM
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using hmass)).2.2
  have independent : Proper A (fun _ => ()) := by
    intro a r hr inside _
    exact hg a r hr (fun v hv => (mem_filter.mp (inside hv)).1)
      ⟨i,fun v hv => (mem_filter.mp (inside hv)).2⟩
  refine ⟨i, hmax, hD, hdeficit, hM, hmass, hE, ?_, ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin] using tight
  · intro b hb y hy
    obtain ⟨where_y,fresh⟩ := mem_sdiff.mp hy
    exact tied_replacement_blocks dis ((filter_subset ..).trans (erase_subset ..)) hc b
      independent hb.symm fail where_y fresh

/-- Below one whole block of slack, every proper deletion coloring remains
perfectly balanced, even though some reserved labels may be larger. -/
theorem deletion_balanced_of_small_slack {q k h : ℕ} (hk : 0<k)
    {M S : Finset ℕ} (dis : Disjoint M S) {c : ℕ → Fin q × Fin k}
    (hc : Proper M c) {x : ℕ} (hx : x∈S) {g : ℕ → Fin k}
    (hg : Proper (S.erase x) g) (fail : ¬ Augments (Fin q × Fin k) M S)
    (slack : M.card=q*(S.card-1)+h) (small : h<q) :
    ∃ d, S.card-1=k*d ∧
      (∀ i : Fin k, ((S.erase x).filter (fun y => g y=i)).card=d) ∧
      (∀ b : Fin q × Fin k, d≤(M.filter (fun y => c y=b)).card) ∧
      (q*k)-h ≤ (univ.filter (fun b => (M.filter (fun y => c y=b)).card=d)).card := by
  obtain ⟨i, hmax, hD, hdeficit, hM, hmass, hE, tight, _⟩ :=
    slack_replacement_cover hk dis hc hx hg fail slack
  let d := ((S.erase x).filter (fun y => g y=i)).card
  change S.card-1≤k*d at hD
  change q*(k*d-(S.card-1))≤h at hdeficit
  change (q*k)-(M.card-(q*k)*d) ≤ (univ.filter (fun b => (M.filter (fun y => c y=b)).card=d)).card at tight
  have hd : k*d=S.card-1 := by
    by_contra ne
    have pos : 1 ≤ k*d-(S.card-1) := by omega
    have bound := Nat.mul_le_mul_left q pos
    simp only [mul_one] at bound
    omega
  have allEq := PaletteCounting.fiber_eq_of_upper (S.erase x) g hmax
    (by simpa only [card_erase_of_mem hx,Fintype.card_fin] using hd.symm)
  refine ⟨d,hd.symm,allEq,hM,?_⟩
  have eEq : M.card-(q*k)*d=h := by rw [slack, mul_assoc, hd]; omega
  simpa only [eEq] using tight

/-- In the small-slack regime every deletion class blocks all of S and
at least `(q*k-h)*d` reserved points. This is a reverse covering by a
replacement class, rather than the barrier from an old reserved class. -/
theorem small_slack_cover {q k h : ℕ} (hk : 0<k)
    {M S : Finset ℕ} (dis : Disjoint M S) {c : ℕ → Fin q × Fin k}
    (hc : Proper M c) {x : ℕ} (hx : x∈S) {g : ℕ → Fin k}
    (hg : Proper (S.erase x) g) (fail : ¬ Augments (Fin q × Fin k) M S)
    (slack : M.card=q*(S.card-1)+h) (small : h<q) :
    ∃ d, S.card-1=k*d ∧ ∀ i : Fin k,
      let A := (S.erase x).filter (fun y => g y=i)
      let G := M.filter (fun v => (M.filter (fun y => c y=c v)).card=d)
      A.card=d ∧ (q*k-h)*d≤G.card ∧
      ∀ y∈(G∪S)\A, ∃ a r : ℕ, 0<r ∧ y∈triple a r ∧ triple a r⊆insert y A := by
  classical
  obtain ⟨d,hd,allEq,lower,tight⟩ :=
    deletion_balanced_of_small_slack hk dis hc hx hg fail slack small
  let T := univ.filter (fun b => (M.filter (fun y => c y=b)).card=d)
  have hTk : q*k-h ≤ T.card := tight
  have hqk : q≤q*k := by simpa using Nat.mul_le_mul_left q hk
  have hT : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨b₀,hb₀⟩ := hT
  have hb₀size : (M.filter (fun y => c y=b₀)).card=d := (mem_filter.mp hb₀).2
  refine ⟨d,hd,?_⟩
  intro i
  let A := (S.erase x).filter (fun y => g y=i)
  let G := M.filter (fun v => (M.filter (fun y => c y=c v)).card=d)
  have independent : Proper A (fun _ => ()) := by
    intro a r hr inside _
    exact hg a r hr (fun v hv => (mem_filter.mp (inside hv)).1)
      ⟨i,fun v hv => (mem_filter.mp (inside hv)).2⟩
  refine ⟨allEq i,?_,?_⟩
  · have cardG : G.card=T.card*d := PaletteCounting.tight_points_card M c d
    rw [cardG]
    exact Nat.mul_le_mul_right d hTk
  · intro y hy
    obtain ⟨inside,fresh⟩ := mem_sdiff.mp hy
    have sub : A⊆S := (filter_subset ..).trans (erase_subset ..)
    rcases mem_union.mp inside with hm | hs
    · obtain ⟨hym,tie⟩ := mem_filter.mp hm
      exact tied_replacement_blocks dis sub hc (c y) independent
        ((allEq i).trans tie.symm) fail
        (mem_union_left _ (mem_filter.mpr ⟨hym,rfl⟩)) fresh
    · exact tied_replacement_blocks dis sub hc b₀ independent
        ((allEq i).trans hb₀size.symm) fail (mem_union_right _ hs) fresh

end Erdos142Palette
