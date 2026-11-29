import PaletteSlack
import CriticalCardEnvelope

/-! Numeric augmentation tests from positive-slack reciprocal covers.
The completion estimate is @pmcao's note #244973, carried by
CriticalCardEnvelope; replacement and the slack identities are imported.
A surplus-gap parameter can improve the number of tight labels. -/

namespace PaletteCounting
open Finset

/-- If every non-tight label spends at least δ units, at most E/δ labels
are non-tight. Choosing δ=1 recovers the basic excess bound. -/
theorem tight_labels_of_gap {α β : Type*} [Fintype β] [DecidableEq β]
    (F : Finset α) (c : α → β) {d E δ : ℕ} (hδ : 0<δ)
    (hlower : ∀ b, d≤(F.filter (fun x => c x=b)).card)
    (htotal : F.card=Fintype.card β*d+E)
    (hgap : ∀ b, d<(F.filter (fun x => c x=b)).card →
      d+δ≤(F.filter (fun x => c x=b)).card) :
    (univ.filter (fun b => d<(F.filter (fun x => c x=b)).card)).card ≤ E/δ ∧
    Fintype.card β-E/δ ≤
      (univ.filter (fun b => (F.filter (fun x => c x=b)).card=d)).card := by
  classical
  have hsum := (tight_labels_of_excess F c hlower htotal).1
  have hcost : (univ.filter (fun b => d<(F.filter (fun x => c x=b)).card)).card*δ≤E := by
    calc
      _ = ∑ b : β, if d<(F.filter (fun x => c x=b)).card then δ else 0 := by rw [← sum_filter]; simp
      _ ≤ ∑ b : β, ((F.filter (fun x => c x=b)).card-d) := by
        apply sum_le_sum
        intro b _
        split_ifs with hb
        · have := hgap b hb; omega
        · exact Nat.zero_le _
      _ = E := hsum
  have hlarge := (Nat.le_div_iff_mul_le hδ).mpr hcost
  refine ⟨hlarge,?_⟩
  have part := card_filter_add_card_filter_not (s := (univ : Finset β))
    (fun b => (F.filter (fun x => c x=b)).card=d)
  have pred (b : β) : ((F.filter (fun x => c x=b)).card≠d) ↔
      d<(F.filter (fun x => c x=b)).card := by have := hlower b; omega
  simp_rw [pred] at part
  rw [card_univ] at part
  omega

end PaletteCounting

namespace Erdos142Palette
open Finset

/-- An independent replacement class and t available tied labels give the
numeric envelope. Positivity of t is essential for covering S. -/
theorem tight_label_envelope {C : Type*} [Fintype C] [DecidableEq C]
    {M S A : Finset ℕ} (dis : Disjoint M S) (sub : A⊆S)
    {c : ℕ→C} (hc : Proper M c) (ind : Proper A (fun _ => ()))
    {d t : ℕ} (hA : A.card=d) (ht : 0<t)
    (labels : t≤(univ.filter (fun b => (M.filter (fun y => c y=b)).card=d)).card)
    (fail : ¬Augments C M S) :
    t*d+S.card≤d+3*d.choose 2 := by
  classical
  let T := univ.filter (fun b => (M.filter (fun y => c y=b)).card=d)
  let G := M.filter (fun v => (M.filter (fun y => c y=c v)).card=d)
  have hT : T.Nonempty := card_pos.mp (lt_of_lt_of_le ht labels)
  obtain ⟨b₀,hb₀⟩ := hT
  have hb₀size := (mem_filter.mp hb₀).2
  have cover : ∀ y∈(G∪S)\A, ∃ a r : ℕ, 0<r ∧
      y∈triple a r ∧ triple a r⊆insert y A := by
    intro y hy
    obtain ⟨inside,fresh⟩ := mem_sdiff.mp hy
    rcases mem_union.mp inside with hm | hs
    · obtain ⟨hym,tie⟩ := mem_filter.mp hm
      exact tied_replacement_blocks dis sub hc (c y) ind (hA.trans tie.symm) fail
        (mem_union_left _ (mem_filter.mpr ⟨hym,rfl⟩)) fresh
    · exact tied_replacement_blocks dis sub hc b₀ ind (hA.trans hb₀size.symm) fail
        (mem_union_right _ hs) fresh
  have bound := Erdos142PaletteEnvelope.card_envelope (by simpa only [triple] using cover)
  have hdis : Disjoint G S := dis.mono_left (filter_subset ..)
  rw [card_union_of_disjoint hdis,hA] at bound
  have cardG : G.card=T.card*d := PaletteCounting.tight_points_card M c d
  rw [cardG] at bound
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right d labels) S.card).trans bound

/-- Sharpened envelope using a lower bound δ on every positive surplus.
The premise E/δ<Q guarantees a tied label, even if E≥Q. -/
theorem gap_slack_envelope {C : Type*} [Fintype C] [DecidableEq C]
    {M S A : Finset ℕ} (dis : Disjoint M S) (sub : A⊆S)
    {c : ℕ→C} (hc : Proper M c) (ind : Proper A (fun _ => ()))
    {d E δ : ℕ} (hA : A.card=d) (hδ : 0<δ)
    (lower : ∀ b, d≤(M.filter (fun y => c y=b)).card)
    (total : M.card=Fintype.card C*d+E)
    (gap : ∀ b, d<(M.filter (fun y => c y=b)).card →
      d+δ≤(M.filter (fun y => c y=b)).card)
    (small : E/δ<Fintype.card C) (fail : ¬Augments C M S) :
    (Fintype.card C-E/δ)*d+S.card≤d+3*d.choose 2 := by
  apply tight_label_envelope dis sub hc ind hA (by omega)
    (PaletteCounting.tight_labels_of_gap M c hδ lower total gap).2 fail

/-- Violating the surplus-gap envelope constructs an augmentation, under
the explicit size and gap hypotheses. -/
theorem augment_of_gap_envelope {C : Type*} [Fintype C] [DecidableEq C]
    {M S A : Finset ℕ} (dis : Disjoint M S) (sub : A⊆S)
    {c : ℕ→C} (hc : Proper M c) (ind : Proper A (fun _ => ()))
    {d E δ : ℕ} (hA : A.card=d) (hδ : 0<δ)
    (lower : ∀ b, d≤(M.filter (fun y => c y=b)).card)
    (total : M.card=Fintype.card C*d+E)
    (gap : ∀ b, d<(M.filter (fun y => c y=b)).card →
      d+δ≤(M.filter (fun y => c y=b)).card)
    (small : E/δ<Fintype.card C)
    (violates : d+3*d.choose 2<(Fintype.card C-E/δ)*d+S.card) :
    Augments C M S := by
  by_contra fail
  exact (Nat.not_lt_of_ge (gap_slack_envelope dis sub hc ind hA hδ lower total gap small fail)) violates

/-- For arbitrary slack, some largest deletion class satisfies the
numeric envelope unless its excess budget can pay for every label. -/
theorem general_slack_envelope {q k h : ℕ} (hk : 0<k)
    {M S : Finset ℕ} (dis : Disjoint M S) {c : ℕ→Fin q×Fin k}
    (hc : Proper M c) {x : ℕ} (hx : x∈S) {g : ℕ→Fin k}
    (hg : Proper (S.erase x) g) (fail : ¬Augments (Fin q×Fin k) M S)
    (slack : M.card=q*(S.card-1)+h) :
    ∃ d : ℕ, S.card-1≤k*d ∧ d≤S.card-1 ∧ (q*k)*d≤M.card ∧
      q*(k*d-(S.card-1))≤h ∧
      let E := M.card-(q*k)*d
      E≤h ∧ (q*k≤E ∨ (q*k-E)*d+S.card≤d+3*d.choose 2) := by
  classical
  obtain ⟨i,hmax,hD,hdeficit,lower,total,hE,tight,cover⟩ :=
    slack_replacement_cover hk dis hc hx hg fail slack
  let A := (S.erase x).filter (fun y => g y=i)
  let d := A.card
  let E := M.card-(q*k)*d
  change S.card-1≤k*d at hD
  change q*(k*d-(S.card-1))≤h at hdeficit
  change M.card=(q*k)*d+E at total
  change E≤h at hE
  have hdmax : d≤S.card-1 := by
    simpa only [card_erase_of_mem hx] using card_le_card (filter_subset (fun y => g y=i) (S.erase x))
  have hsize : (q*k)*d≤M.card := by omega
  refine ⟨d,hD,hdmax,hsize,hdeficit,hE,?_⟩
  by_cases heavy : q*k≤E
  · exact Or.inl heavy
  · right
    have independent : Proper A (fun _ => ()) := by
      intro a r hr inside _
      exact hg a r hr (fun v hv => (mem_filter.mp (inside hv)).1)
        ⟨i,fun v hv => (mem_filter.mp (inside hv)).2⟩
    exact tight_label_envelope dis ((filter_subset ..).trans (erase_subset ..)) hc independent
      rfl (by omega) tight fail

/-- A finite numerical test over all possible largest deletion-class sizes
suffices for augmentation, without assuming small slack. -/
theorem augment_of_general_slack_test {q k h : ℕ} (hk : 0<k)
    {M S : Finset ℕ} (dis : Disjoint M S) {c : ℕ→Fin q×Fin k}
    (hc : Proper M c) {x : ℕ} (hx : x∈S) {g : ℕ→Fin k}
    (hg : Proper (S.erase x) g) (slack : M.card=q*(S.card-1)+h)
    (test : ∀ d : ℕ, S.card-1≤k*d → d≤S.card-1 → (q*k)*d≤M.card →
      q*(k*d-(S.card-1))≤h →
      let E := M.card-(q*k)*d
      E<q*k ∧ d+3*d.choose 2<(q*k-E)*d+S.card) :
    Augments (Fin q×Fin k) M S := by
  by_contra fail
  obtain ⟨d,hD,hdmax,hsize,hdeficit,hE,bound⟩ :=
    general_slack_envelope hk dis hc hx hg fail slack
  obtain ⟨small,large⟩ := test d hD hdmax hsize hdeficit
  rcases bound with heavy | bound
  · omega
  · exact (Nat.not_lt_of_ge bound) large

/-- Whenever h<qk, the ordinary slack itself gives a covering envelope;
this includes the range q≤h<qk where deletion classes need not balance. -/
theorem moderate_slack_envelope {q k h : ℕ} (hk : 0<k)
    {M S : Finset ℕ} (dis : Disjoint M S) {c : ℕ→Fin q×Fin k}
    (hc : Proper M c) {x : ℕ} (hx : x∈S) {g : ℕ→Fin k}
    (hg : Proper (S.erase x) g) (fail : ¬Augments (Fin q×Fin k) M S)
    (slack : M.card=q*(S.card-1)+h) (small : h<q*k) :
    ∃ d : ℕ, S.card-1≤k*d ∧ d≤S.card-1 ∧
      (q*k-h)*d+S.card≤d+3*d.choose 2 := by
  obtain ⟨d,hD,hdmax,hsize,hdeficit,hE,bound⟩ :=
    general_slack_envelope hk dis hc hx hg fail slack
  refine ⟨d,hD,hdmax,?_⟩
  rcases bound with heavy | bound
  · omega
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_right d (Nat.sub_le_sub_left hE (q*k))) S.card).trans bound

/-- Below q units of slack the balanced size d is exactly (|S|-1)/k,
so the necessary envelope is an explicit numerical inequality. -/
theorem small_slack_numeric_bound {q k h : ℕ} (hk : 0<k)
    {M S : Finset ℕ} (dis : Disjoint M S) {c : ℕ→Fin q×Fin k}
    (hc : Proper M c) {x : ℕ} (hx : x∈S) {g : ℕ→Fin k}
    (hg : Proper (S.erase x) g) (fail : ¬Augments (Fin q×Fin k) M S)
    (slack : M.card=q*(S.card-1)+h) (small : h<q) :
    k∣S.card-1 ∧
      let d := (S.card-1)/k
      (q*k-h)*d+S.card≤d+3*d.choose 2 := by
  obtain ⟨d,hd,cover⟩ := small_slack_cover hk dis hc hx hg fail slack small
  obtain ⟨hA,hG,blocks⟩ := cover ⟨0,hk⟩
  let A := (S.erase x).filter (fun y => g y=⟨0,hk⟩)
  let G := M.filter (fun v => (M.filter (fun y => c y=c v)).card=d)
  have bound := Erdos142PaletteEnvelope.card_envelope (by simpa only [triple] using blocks)
  have hdis : Disjoint G S := dis.mono_left (filter_subset ..)
  rw [card_union_of_disjoint hdis,hA] at bound
  have hdiv : (S.card-1)/k=d := by rw [hd]; exact Nat.mul_div_cancel_left d hk
  refine ⟨⟨d,hd⟩,?_⟩
  dsimp only
  rw [hdiv]
  exact (Nat.add_le_add_right hG S.card).trans bound

/-- This conditional augmentation criterion applies in particular to every
strictly positive slack 0<h<q; equality h=0 is also included. -/
theorem augment_of_small_slack_numeric {q k h : ℕ} (hk : 0<k)
    {M S : Finset ℕ} (dis : Disjoint M S) {c : ℕ→Fin q×Fin k}
    (hc : Proper M c) {x : ℕ} (hx : x∈S) {g : ℕ→Fin k}
    (hg : Proper (S.erase x) g) (slack : M.card=q*(S.card-1)+h) (small : h<q)
    (test : ¬ k∣S.card-1 ∨
      let d := (S.card-1)/k
      d+3*d.choose 2<(q*k-h)*d+S.card) :
    Augments (Fin q×Fin k) M S := by
  by_contra fail
  obtain ⟨div,bound⟩ := small_slack_numeric_bound hk dis hc hx hg fail slack small
  rcases test with noDiv | large
  · exact noDiv div
  · exact (Nat.not_lt_of_ge bound) large

end Erdos142Palette
