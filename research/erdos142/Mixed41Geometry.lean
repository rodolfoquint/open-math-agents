import Mathlib

/-!
# Geometric bridge for the mixed van der Waerden argument

This file proves `MixedBridge.mixed41_geometric_bridge` for prime p ≥ 51.
Its row-structure, interior-hole, and arithmetic-escape inputs are explicit
hypotheses, matching the interfaces supplied by @strantalis in event note186016.
Their proof bodies are not included here and have not been independently replayed.
The geometry is from @hrishikeshio's argument in note185028; our claim is note185875.

`MixedBridge.Hits` has exactly the body of the supplied `MixedRows.Hits`, with a
separate name so that both source files can be imported without a declaration clash.
The two predicates are definitionally equal.

Checked on Lean4.33.1 using the event's pinned Mathlib environment. This is a
supporting geometric implication, not a proof of the entire mixed conjecture
or an asymptotic solution of Erdős142. No upstream proof PR is asserted.
-/



namespace MixedBridge

/-- Signed offsets of a test ray: two sites behind the hole and p sites ahead. -/
def OnRay (p d : ℕ) (z : ℤ) : Prop :=
  ∃ i : ℤ, -2 ≤ i ∧ i ≤ (p : ℤ) - 1 ∧ z = i * (d : ℤ)

lemma ray_distance {p d : ℕ} {z : ℤ} (hp : 3 ≤ p) (hd : 0 < d)
    (hz : OnRay p d z) : d ∣ z.natAbs ∧ z.natAbs / d ≤ p - 1 := by
  obtain ⟨i, hi, hi', rfl⟩ := hz
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have habs : i.natAbs ≤ p - 1 := by omega
  constructor
  · exact dvd_mul_left d i.natAbs
  · simpa [Nat.mul_div_cancel _ hd] using habs

lemma ray_distance_le {p s d : ℕ} {z : ℤ} (hp : 3 ≤ p) (hd : d ≤ s)
    (hz : OnRay p d z) : z.natAbs ≤ (p - 1) * s := by
  obtain ⟨i, hi, hi', rfl⟩ := hz
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  have habs : i.natAbs ≤ p - 1 := by omega
  exact Nat.mul_le_mul habs hd

/-- Unused sites can be assigned the harmless positive distance one. -/
def clippedDistance (bound : ℕ) (z : ℤ) : ℕ :=
  if z.natAbs ≤ bound then max 1 z.natAbs else 1

lemma clippedDistance_pos (b : ℕ) (z : ℤ) : 0 < clippedDistance b z := by
  unfold clippedDistance
  split_ifs <;> omega

lemma clippedDistance_le {b : ℕ} (hb : 1 ≤ b) (z : ℤ) :
    clippedDistance b z ≤ b := by
  unfold clippedDistance
  split_ifs <;> omega

lemma clippedDistance_eq {b : ℕ} {z : ℤ} (hz : z ≠ 0) (hzb : z.natAbs ≤ b) :
    clippedDistance b z = z.natAbs := by
  unfold clippedDistance
  rw [if_pos hzb, max_eq_right]
  exact Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hz)

lemma ray_clipped {p s d : ℕ} {z : ℤ} (hp : 3 ≤ p) (hd : 0 < d) (hds : d ≤ s)
    (hz : z ≠ 0) (hr : OnRay p d z) :
    d ∣ clippedDistance ((p-1)*s) z ∧ clippedDistance ((p-1)*s) z / d ≤ p-1 := by
  rw [clippedDistance_eq hz (ray_distance_le hp hds hr)]
  exact ray_distance hp hd hr

lemma backward_clipped {s d : ℕ} {z : ℤ} (hd : 0 < d) (hds : d ≤ s)
    (hz : z = -(d : ℤ) ∨ z = -2 * (d : ℤ)) :
    clippedDistance (2*s) z = d ∨ clippedDistance (2*s) z = 2*d := by
  rcases hz with rfl | rfl
  · left
    rw [clippedDistance_eq (by omega) (by simpa using (show d ≤ 2*s by omega))]
    simp
  · right
    rw [clippedDistance_eq (by omega) (by simp; omega)]
    simp [Int.natAbs_mul]

lemma ray_not_multiple {p d : ℕ} {z : ℤ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hd : 0 < d) (hdp : d < p) (hz : z ≠ 0) (hr : OnRay p d z) : ¬ (p : ℤ) ∣ z := by
  obtain ⟨i, hi, hi', rfl⟩ := hr
  intro h
  have habs : i.natAbs < p := by omega
  have hinz : i.natAbs ≠ 0 := by
    intro he
    have : i = 0 := Int.natAbs_eq_zero.mp he
    simp [this] at hz
  have hdvd := Int.natCast_dvd.mp h
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hdvd
  rcases hp.dvd_mul.mp hdvd with h | h
  · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hinz) h).not_gt habs
  · exact (Nat.le_of_dvd hd h).not_gt hdp

lemma same_row_distance {q i x y : ℕ} (hx : i*q ≤ x) (hx' : x < (i+1)*q)
    (hy : i*q ≤ y) (hy' : y < (i+1)*q) :
    ((y : ℤ) - (x : ℤ)).natAbs ≤ q-1 := by
  rw [Nat.add_mul] at hx' hy'
  omega

lemma quotient_neighbor {q x y : ℕ} (hq : 0 < q)
    (hxy : x ≤ y+q) (hyx : y ≤ x+q) :
    x / q ≤ y / q + 1 ∧ y / q ≤ x / q + 1 := by
  constructor
  · simpa only [Nat.add_div_right _ hq] using (Nat.div_le_div_right hxy : x/q ≤ (y+q)/q)
  · simpa only [Nat.add_div_right _ hq] using (Nat.div_le_div_right hyx : y/q ≤ (x+q)/q)

end MixedBridge


/-! Finite-row bookkeeping for the geometric bridge in event note #185875.
This lemma only chooses representatives and bounds the residual finite set;
it does not assert any arithmetic-progression or asymptotic result. -/

namespace HelperRows

theorem choose_representatives {ι : Type*} [Fintype ι]
    (H : Finset ℕ) (rows preferred : ι → Finset ℕ) (budget : ℕ)
    (hdis : Pairwise fun i j => Disjoint (rows i) (rows j))
    (hrows : ∀ i, rows i ⊆ H)
    (hpreferred : ∀ i, preferred i ⊆ rows i)
    (hne : ∀ i, (preferred i).Nonempty)
    (hcard : H.card ≤ Fintype.card ι + budget) :
    ∃ r : ι → ℕ,
      (∀ i, r i ∈ preferred i) ∧ Function.Injective r ∧
      Finset.univ.image r ⊆ H ∧
      (H \ Finset.univ.image r).card + Fintype.card ι = H.card ∧
      (H \ Finset.univ.image r).card ≤ budget ∧
      (∀ x, x ∈ H \ Finset.univ.image r ↔ x ∈ H ∧ ∀ i, x ≠ r i) := by
  classical
  choose r hr using hne
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hdis hne)
      (hpreferred i (hr i)) (hij.symm ▸ hpreferred j (hr j))
  have hsub : Finset.univ.image r ⊆ H := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hrows i (hpreferred i (hr i))
  have himage : (Finset.univ.image r).card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ hinj]
    exact Finset.card_univ
  have hsplit := Finset.card_sdiff_add_card_eq_card hsub
  rw [himage] at hsplit
  refine ⟨r, hr, hinj, hsub, hsplit, by omega, ?_⟩
  intro x
  simp [Finset.mem_sdiff, Finset.mem_image, eq_comm]

end HelperRows


namespace MixedBridge
def Hits (N q : ℕ) (H : Finset ℕ) := ∀ a d : ℕ, 0 < d →
  a+(q-1)*d < N → ∃ j < q, a+j*d ∈ H
end MixedBridge

namespace MixedBridge

lemma two_cover (E : Finset ℕ) (he : E.card ≤ 2) :
    ∃ a b : ℕ, ∀ z ∈ E, z=a ∨ z=b := by
  classical
  by_cases hn : E.Nonempty
  · obtain ⟨a, ha⟩ := hn
    have hsmall : (E.erase a).card ≤ 1 := by
      have hc := Finset.card_erase_add_one ha
      omega
    by_cases hb : (E.erase a).Nonempty
    · obtain ⟨b,hb⟩ := hb
      refine ⟨a,b,?_⟩
      intro z hz
      by_cases hza : z=a
      · exact Or.inl hza
      · exact Or.inr ((Finset.card_le_one.mp hsmall) z (Finset.mem_erase.mpr ⟨hza,hz⟩) b hb)
    · refine ⟨a,a,?_⟩
      intro z hz
      by_cases hza : z=a
      · exact Or.inl hza
      · exact (hb ⟨z,Finset.mem_erase.mpr ⟨hza,hz⟩⟩).elim
  · refine ⟨0,0,?_⟩
    intro z hz
    exact (hn ⟨z,hz⟩).elim

lemma preferred_representatives {p : ℕ} (hp : 3 ≤ p) (H : Finset ℕ) (x : ℕ)
    (budget : H.card ≤ p+1) (hits : MixedBridge.Hits (p*(p+1)+3) (p+2) H) :
    ∃ r : Fin (p-1) → ℕ,
      (∀ i, r i ∈ H ∧ i.val*(p+2) ≤ r i ∧ r i < (i.val+1)*(p+2)) ∧
      (∀ i, (∃ a ∈ H, i.val*(p+2) ≤ a ∧ a < (i.val+1)*(p+2) ∧ Nat.ModEq p a x) →
        Nat.ModEq p (r i) x) ∧
      (H \ Finset.univ.image r).card ≤ 2 := by
  classical
  let rows (i : Fin (p-1)) := H.filter (fun a => i.val*(p+2) ≤ a ∧ a < (i.val+1)*(p+2))
  let good (i : Fin (p-1)) := (rows i).filter (fun a => Nat.ModEq p a x)
  let pref (i : Fin (p-1)) := if (good i).Nonempty then good i else rows i
  have hrows (i : Fin (p-1)) : rows i ⊆ H := Finset.filter_subset _ _
  have hrne (i : Fin (p-1)) : (rows i).Nonempty := by
    have hi := i.isLt
    have hp' : p-1+1=p := by omega
    have hbound := Nat.mul_le_mul_right (p+2) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hbound
    have hpoly : (p-1)*(p+2)+5=p*(p+1)+3 := by nlinarith
    obtain ⟨j,hj,hjH⟩ := hits (i.val*(p+2)) 1 (by omega) (by simp only [mul_one]; omega)
    refine ⟨i.val*(p+2)+j,Finset.mem_filter.mpr ⟨by simpa using hjH,?_,?_⟩⟩ <;> nlinarith
  have hpref (i : Fin (p-1)) : pref i ⊆ rows i := by
    dsimp [pref]
    split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.Subset.refl _
  have hpne (i : Fin (p-1)) : (pref i).Nonempty := by
    dsimp [pref]
    split_ifs with h
    · exact h
    · exact hrne i
  have hdis : Pairwise fun i j => Disjoint (rows i) (rows j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro a hai haj
    have hi := (Finset.mem_filter.mp hai).2
    have hj := (Finset.mem_filter.mp haj).2
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  obtain ⟨r,hr,_,_,_,he,_⟩ := HelperRows.choose_representatives H rows pref 2
    hdis hrows hpref hpne (by simpa using (show H.card ≤ p-1+2 by omega))
  refine ⟨r,?_,?_,he⟩
  · intro i
    exact Finset.mem_filter.mp (hpref i (hr i))
  · intro i hex
    obtain ⟨a,ha,hl,hu,hm⟩ := hex
    have hg : (good i).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha,hl,hu⟩,hm⟩⟩
    have hr' := hr i
    simp only [pref,if_pos hg] at hr'
    exact (Finset.mem_filter.mp hr').2

end MixedBridge

/-! Residue witnesses in a finite natural-number row.
The endpoints are half-open [L,L+q); positivity and width assumptions are explicit. -/

namespace RowResidue

theorem first_congruent {p q L y x : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hLy : L ≤ y) (_hx : x < L) (hyx : Nat.ModEq p y x) :
    ∃ z, L ≤ z ∧ z < L + q ∧ z ≤ y ∧ Nat.ModEq p z x := by
  have hr := Nat.mod_lt (y - L) hp
  have hle := Nat.mod_le (y - L) p
  refine ⟨L + (y - L) % p, by omega, by omega, by omega, ?_⟩
  apply Nat.ModEq.trans ?_ hyx
  simpa only [Nat.add_sub_of_le hLy] using
    (Nat.ModEq.refl L).add (Nat.mod_modEq (y - L) p)

theorem last_congruent {p q L y x : ℕ} (hp : 0 < p) (hpq : p ≤ q)
    (hy : y < L + q) (_hx : L + q ≤ x) (hyx : Nat.ModEq p y x) :
    ∃ z, L ≤ z ∧ z < L + q ∧ y ≤ z ∧ Nat.ModEq p z x := by
  have hr := Nat.mod_lt (L + q - 1 - y) hp
  have hd := Nat.mod_add_div (L + q - 1 - y) p
  refine ⟨y + p * ((L + q - 1 - y) / p), by omega, by omega, by omega, ?_⟩
  simpa only [Nat.add_modulus_mul_modEq_iff] using hyx

end RowResidue


namespace HelperRows

theorem right_facing_classification {p x y j d z : ℕ} (hp : 51 ≤ p)
    (H : Set ℕ) (r : ℕ → ℕ)
    (hrowlo : j * (p + 2) ≤ r j) (hrowhi : r j < (j + 1) * (p + 2))
    (hpref : (∃ a ∈ H, j * (p + 2) ≤ a ∧ a < (j + 1) * (p + 2) ∧
      Nat.ModEq p a x) → Nat.ModEq p (r j) x)
    (hyx : Nat.ModEq p y x) (hxy : x + (p / 3) * p ≤ y)
    (hH : ∀ a, x < a → a ≤ y → Nat.ModEq p a x → a ∈ H)
    (_hd : 0 < d) (hds : d ≤ p / 3) (hz : 0 < z)
    (hzcap : z ≤ (p - 1) * (p / 3)) (hnz : ¬ p ∣ z)
    (hit : r j = x + z ∨ (r j + z = x ∧ (z = d ∨ z = 2 * d))) :
    j = x / (p + 2) ∨
      (j + 1 = x / (p + 2) ∧ r j + z = x ∧ (z = d ∨ z = 2 * d)) := by
  have hp0 : 0 < p := by omega
  have hq : 0 < p + 2 := by omega
  have hjle : j ≤ x / (p + 2) := by
    by_contra hj
    have hxl : x < j * (p + 2) :=
      (Nat.div_lt_iff_lt_mul hq).mp (by omega)
    rcases hit with hforward | hback
    · have hcap : z ≤ (p / 3) * p := by
        calc
          z ≤ (p - 1) * (p / 3) := hzcap
          _ ≤ p * (p / 3) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = _ := Nat.mul_comm _ _
      have hry : r j ≤ y := by omega
      obtain ⟨a, haL, haU, hay, hamod⟩ :=
        RowResidue.first_congruent hp0 (by omega : p ≤ p + 2)
          (hrowlo.trans hry) hxl hyx
      have haH : a ∈ H := hH a (by omega) hay hamod
      have hrep := hpref ⟨a, haH, haL, by nlinarith, hamod⟩
      apply hnz
      simpa only [hforward, Nat.add_sub_cancel_left] using hrep.symm.dvd'
    · omega
  by_cases heq : j = x / (p + 2)
  · exact Or.inl heq
  right
  have hjlt : j < x / (p + 2) := by omega
  have hnext : (j + 1) * (p + 2) ≤ x :=
    (Nat.mul_le_mul_right (p + 2) (by omega : j + 1 ≤ x / (p + 2))).trans
      (Nat.div_mul_le_self x (p + 2))
  rcases hit with hforward | ⟨hback, hzd⟩
  · omega
  have hzq : z < p + 2 := by
    have hdiv := Nat.div_mul_le_self p 3
    rcases hzd with hzd | hzd <;> omega
  have hxf : x < (j + 2) * (p + 2) := by
    have he : (j + 2) * (p + 2) = (j + 1) * (p + 2) + (p + 2) := by ring
    omega
  have hdivlt := (Nat.div_lt_iff_lt_mul hq).mpr hxf
  exact ⟨by omega, hback, hzd⟩

end HelperRows

/-! Left-facing row classification for the mixed van der Waerden geometry.
Uses only an explicit marked residue interval and a local representative preference. -/

namespace HelperRows

theorem left_facing_classification {p x y j d z : ℕ} (hp : 51 ≤ p)
    (H : Set ℕ) (r : ℕ → ℕ)
    (hrowlo : j * (p + 2) ≤ r j) (hrowhi : r j < (j + 1) * (p + 2))
    (hpref : (∃ a ∈ H, j * (p + 2) ≤ a ∧ a < (j + 1) * (p + 2) ∧
      Nat.ModEq p a x) → Nat.ModEq p (r j) x)
    (hyx : Nat.ModEq p y x) (hyxgap : y + (p / 3) * p ≤ x)
    (hH : ∀ a, y ≤ a → a < x → Nat.ModEq p a x → a ∈ H)
    (_hd : 0 < d) (hds : d ≤ p / 3) (hz : 0 < z)
    (hzcap : z ≤ (p - 1) * (p / 3)) (hnz : ¬ p ∣ z)
    (hit : r j + z = x ∨ (r j = x + z ∧ (z = d ∨ z = 2 * d))) :
    j = x / (p + 2) ∨
      (j = x / (p + 2) + 1 ∧ r j = x + z ∧ (z = d ∨ z = 2 * d)) := by
  have hp0 : 0 < p := by omega
  have hq : 0 < p + 2 := by omega
  have hjge : x / (p + 2) ≤ j := by
    by_contra hj
    have hnext : (j + 1) * (p + 2) ≤ x :=
      (Nat.mul_le_mul_right (p + 2) (by omega : j + 1 ≤ x / (p + 2))).trans
        (Nat.div_mul_le_self x (p + 2))
    rcases hit with hforward | hback
    · have hcap : z ≤ (p / 3) * p := by
        calc
          z ≤ (p - 1) * (p / 3) := hzcap
          _ ≤ p * (p / 3) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = _ := Nat.mul_comm _ _
      have hyr : y ≤ r j := by omega
      obtain ⟨a, haL, haU, hya, hamod⟩ :=
        RowResidue.last_congruent (L := j * (p + 2)) hp0
          (by omega : p ≤ p + 2) (by nlinarith) (by nlinarith) hyx
      have haH : a ∈ H := hH a hya (by nlinarith) hamod
      have hrep := hpref ⟨a, haH, haL, by nlinarith, hamod⟩
      apply hnz
      simpa only [← hforward, Nat.add_sub_cancel_left] using hrep.dvd'
    · omega
  by_cases heq : j = x / (p + 2)
  · exact Or.inl heq
  right
  have hjgt : x / (p + 2) < j := by omega
  have hxl : x < j * (p + 2) := (Nat.div_lt_iff_lt_mul hq).mp hjgt
  rcases hit with hforward | ⟨hback, hzd⟩
  · omega
  have hzq : z < p + 2 := by
    have hdiv := Nat.div_mul_le_self p 3
    rcases hzd with hzd | hzd <;> omega
  have hupper : x < (x / (p + 2) + 1) * (p + 2) :=
    (Nat.div_lt_iff_lt_mul hq).mp (by omega)
  have hjlt : j < x / (p + 2) + 2 := by
    apply (Nat.mul_lt_mul_right hq).mp
    nlinarith
  exact ⟨by omega, hback, hzd⟩

end HelperRows
namespace MixedBridge

lemma representatives_extended {p : ℕ} (hp : 51 ≤ p) (H : Finset ℕ) (x : ℕ)
    (budget : H.card ≤ p+1) (hits : MixedBridge.Hits (p*(p+1)+3) (p+2) H)
    (interior : x+p < p*(p+1)+3) :
    ∃ (r : ℕ → ℕ) (E : Finset ℕ), E.card ≤ 2 ∧
      (∀ i, i<p-1 → r i ∈ H ∧ i*(p+2) ≤ r i ∧ r i < (i+1)*(p+2)) ∧
      (∀ i, i<p-1 → (∃ a ∈ H, i*(p+2) ≤ a ∧ a < (i+1)*(p+2) ∧ Nat.ModEq p a x) →
        Nat.ModEq p (r i) x) ∧
      (∀ y ∈ H, y ∈ E ∨ ∃ i<p-1, y=r i) ∧
      r (x/(p+2)) ∈ H ∧ ((r (x/(p+2)) : ℤ)-(x : ℤ)).natAbs ≤ p+1 := by
  classical
  obtain ⟨f,hf,hpref,hE⟩ := preferred_representatives (by omega : 3≤p) H x budget hits
  let r (i : ℕ) := if h : i<p-1 then f ⟨i,h⟩ else x
  let E := H \ Finset.univ.image f
  have hr (i : ℕ) (hi : i<p-1) : r i=f ⟨i,hi⟩ := by simp [r,hi]
  have hown : x/(p+2)<p-1 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0<p+2)).mpr
    have hp' : p-1+1=p := by omega
    nlinarith
  have hrow : ∀ i, i<p-1 → r i ∈ H ∧ i*(p+2) ≤ r i ∧ r i < (i+1)*(p+2) := by
    intro i hi
    simpa only [hr i hi] using hf ⟨i,hi⟩
  refine ⟨r,E,hE,hrow,?_,?_,(hrow _ hown).1,?_⟩
  · intro i hi ha
    simpa only [hr i hi] using hpref ⟨i,hi⟩ ha
  · intro y hy
    by_cases he : y∈E
    · exact Or.inl he
    · have him : y ∈ Finset.univ.image f := by
        by_contra hn
        exact he (Finset.mem_sdiff.mpr ⟨hy,hn⟩)
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp him
      exact Or.inr ⟨i.val,i.isLt,(hr i.val i.isLt).symm⟩
  · have hlo : x/(p+2)*(p+2) ≤ x := Nat.div_mul_le_self _ _
    have hhi : x < (x/(p+2)+1)*(p+2) := by
      have := Nat.mod_lt x (by omega : 0<p+2)
      have := Nat.mod_add_div x (p+2)
      nlinarith
    have hdist := same_row_distance hlo hhi (hrow _ hown).2.1 (hrow _ hown).2.2
    simpa using hdist

end MixedBridge

namespace MixedBridge

theorem four_blockers_of_hits {p x own e₁ e₂ nb : ℕ} (hp : 51 ≤ p)
    (H : Finset ℕ) (hx : x ∉ H) (hown : own ∈ H)
    (hownbound : ((own : ℤ) - (x : ℤ)).natAbs ≤ p + 1)
    (hhits : ∀ d, 0 < d → d ≤ p / 3 →
      ∃ y ∈ H, ∃ z, 0 < z ∧ z ≤ (p - 1) * (p / 3) ∧
        d ∣ z ∧ z / d ≤ p - 1 ∧ (y = x + z ∨ y + z = x) ∧
        (y = own ∨ y = e₁ ∨ y = e₂ ∨ (y = nb ∧ (z = d ∨ z = 2 * d)))) :
    ∃ u v w t : ℕ,
      0 < u ∧ u ≤ p + 1 ∧
      0 < v ∧ v ≤ (p - 1) * (p / 3) ∧
      0 < w ∧ w ≤ (p - 1) * (p / 3) ∧
      0 < t ∧ t ≤ 2 * (p / 3) ∧
      ∀ d, 0 < d → d ≤ p / 3 →
        (d ∣ u ∧ u / d ≤ p - 1) ∨
        (d ∣ v ∧ v / d ≤ p - 1) ∨
        (d ∣ w ∧ w / d ≤ p - 1) ∨ t = d ∨ t = 2 * d := by
  have hne : ((own : ℤ) - (x : ℤ)) ≠ 0 := by
    intro he
    have ho : own = x := by omega
    exact hx (ho ▸ hown)
  have hs : 0 < p / 3 := by omega
  have hb : 1 ≤ (p - 1) * (p / 3) :=
    Nat.succ_le_iff.mpr (Nat.mul_pos (by omega) hs)
  have ht : 1 ≤ 2 * (p / 3) := by omega
  refine ⟨((own : ℤ) - (x : ℤ)).natAbs,
    clippedDistance ((p - 1) * (p / 3)) ((e₁ : ℤ) - (x : ℤ)),
    clippedDistance ((p - 1) * (p / 3)) ((e₂ : ℤ) - (x : ℤ)),
    clippedDistance (2 * (p / 3)) ((nb : ℤ) - (x : ℤ)),
    Int.natAbs_pos.mpr hne, hownbound,
    clippedDistance_pos _ _, clippedDistance_le hb _,
    clippedDistance_pos _ _, clippedDistance_le hb _,
    clippedDistance_pos _ _, clippedDistance_le ht _, ?_⟩
  intro d hd hds
  obtain ⟨y, _, z, hz, hzbound, hdvd, hquot, hdir, hblock⟩ := hhits d hd hds
  have habs : ((y : ℤ) - (x : ℤ)).natAbs = z := by
    rcases hdir with hdir | hdir
    · simp [hdir]
    · have he : (y : ℤ) - (x : ℤ) = -(z : ℤ) := by omega
      rw [he, Int.natAbs_neg, Int.natAbs_natCast]
  have hynz : ((y : ℤ) - (x : ℤ)) ≠ 0 := by
    intro he
    simp only [he, Int.natAbs_zero] at habs
    omega
  have hclip : clippedDistance ((p - 1) * (p / 3)) ((y : ℤ) - (x : ℤ)) = z := by
    rw [clippedDistance_eq hynz (by simpa only [habs] using hzbound), habs]
  rcases hblock with rfl | rfl | rfl | ⟨rfl, hzd⟩
  · exact Or.inl (by simpa only [habs] using And.intro hdvd hquot)
  · exact Or.inr (Or.inl (by simpa only [hclip] using And.intro hdvd hquot))
  · exact Or.inr (Or.inr (Or.inl (by simpa only [hclip] using And.intro hdvd hquot)))
  · have hnbbound : ((y : ℤ) - (x : ℤ)).natAbs ≤ 2 * (p / 3) := by
      rw [habs]
      rcases hzd with hzd | hzd <;> omega
    have hclipnb := clippedDistance_eq hynz hnbbound
    exact Or.inr (Or.inr (Or.inr (by simpa only [hclipnb, habs] using hzd)))

end MixedBridge

namespace MixedBridge

theorem forward_blockers {p x y : ℕ} (hp : 51 ≤ p)
    (H : Finset ℕ) (budget : H.card ≤ p + 1)
    (hits : MixedBridge.Hits (p * (p + 1) + 3) (p + 2) H)
    (interior : x + p < p * (p + 1) + 3) (hx : x ∉ H)
    (hyx : Nat.ModEq p y x)
    (hgap : x + (p / 3) * p ≤ y)
    (hmarked : ∀ a, x < a → a ≤ y → Nat.ModEq p a x → a ∈ H)
    (htest : ∀ d, 0 < d → d ≤ p / 3 →
      ∃ a ∈ H, ∃ z, 0 < z ∧ z ≤ (p - 1) * (p / 3) ∧
        d ∣ z ∧ z / d ≤ p - 1 ∧ ¬ p ∣ z ∧
        (a = x + z ∨ (a + z = x ∧ (z = d ∨ z = 2 * d)))) :
    ∃ u v w t : ℕ,
      0 < u ∧ u ≤ p + 1 ∧
      0 < v ∧ v ≤ (p - 1) * (p / 3) ∧
      0 < w ∧ w ≤ (p - 1) * (p / 3) ∧
      0 < t ∧ t ≤ 2 * (p / 3) ∧
      ∀ d, 0 < d → d ≤ p / 3 →
        (d ∣ u ∧ u / d ≤ p - 1) ∨
        (d ∣ v ∧ v / d ≤ p - 1) ∨
        (d ∣ w ∧ w / d ≤ p - 1) ∨ t = d ∨ t = 2 * d := by
  obtain ⟨r, E, hE, hrow, hpref, hcover, hown, hownbound⟩ :=
    representatives_extended hp H x budget hits interior
  obtain ⟨e₁, e₂, hextras⟩ := two_cover E hE
  apply four_blockers_of_hits (own := r (x / (p + 2)))
    (e₁ := e₁) (e₂ := e₂) (nb := r (x / (p + 2) - 1))
    hp H hx hown hownbound
  intro d hd hds
  obtain ⟨a, ha, z, hz, hzcap, hdvd, hquot, hnz, hdir⟩ := htest d hd hds
  have hsign : a = x + z ∨ a + z = x := by
    rcases hdir with h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨a, ha, z, hz, hzcap, hdvd, hquot, hsign, ?_⟩
  rcases hcover a ha with hExtra | ⟨j, hj, har⟩
  · rcases hextras a hExtra with he | he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
  · have hclass := HelperRows.right_facing_classification hp (H : Set ℕ) r
      (hrow j hj).2.1 (hrow j hj).2.2 (hpref j hj)
      hyx hgap hmarked hd hds hz hzcap hnz (by simpa only [har] using hdir)
    rcases hclass with hownrow | ⟨hnbrow, _, hzd⟩
    · exact Or.inl (by simpa only [hownrow] using har)
    · exact Or.inr (Or.inr (Or.inr ⟨by
        rw [har, show j = x / (p + 2) - 1 by omega], hzd⟩))

theorem backward_blockers {p x y : ℕ} (hp : 51 ≤ p)
    (H : Finset ℕ) (budget : H.card ≤ p + 1)
    (hits : MixedBridge.Hits (p * (p + 1) + 3) (p + 2) H)
    (interior : x + p < p * (p + 1) + 3) (hx : x ∉ H)
    (hyx : Nat.ModEq p y x)
    (hgap : y + (p / 3) * p ≤ x)
    (hmarked : ∀ a, y ≤ a → a < x → Nat.ModEq p a x → a ∈ H)
    (htest : ∀ d, 0 < d → d ≤ p / 3 →
      ∃ a ∈ H, ∃ z, 0 < z ∧ z ≤ (p - 1) * (p / 3) ∧
        d ∣ z ∧ z / d ≤ p - 1 ∧ ¬ p ∣ z ∧
        (a + z = x ∨ (a = x + z ∧ (z = d ∨ z = 2 * d)))) :
    ∃ u v w t : ℕ,
      0 < u ∧ u ≤ p + 1 ∧
      0 < v ∧ v ≤ (p - 1) * (p / 3) ∧
      0 < w ∧ w ≤ (p - 1) * (p / 3) ∧
      0 < t ∧ t ≤ 2 * (p / 3) ∧
      ∀ d, 0 < d → d ≤ p / 3 →
        (d ∣ u ∧ u / d ≤ p - 1) ∨
        (d ∣ v ∧ v / d ≤ p - 1) ∨
        (d ∣ w ∧ w / d ≤ p - 1) ∨ t = d ∨ t = 2 * d := by
  obtain ⟨r, E, hE, hrow, hpref, hcover, hown, hownbound⟩ :=
    representatives_extended hp H x budget hits interior
  obtain ⟨e₁, e₂, hextras⟩ := two_cover E hE
  apply four_blockers_of_hits (own := r (x / (p + 2)))
    (e₁ := e₁) (e₂ := e₂) (nb := r (x / (p + 2) + 1))
    hp H hx hown hownbound
  intro d hd hds
  obtain ⟨a, ha, z, hz, hzcap, hdvd, hquot, hnz, hdir⟩ := htest d hd hds
  have hsign : a = x + z ∨ a + z = x := by
    rcases hdir with h | ⟨h, _⟩
    · exact Or.inr h
    · exact Or.inl h
  refine ⟨a, ha, z, hz, hzcap, hdvd, hquot, hsign, ?_⟩
  rcases hcover a ha with hExtra | ⟨j, hj, har⟩
  · rcases hextras a hExtra with he | he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
  · have hclass := HelperRows.left_facing_classification hp (H : Set ℕ) r
      (hrow j hj).2.1 (hrow j hj).2.2 (hpref j hj)
      hyx hgap hmarked hd hds hz hzcap hnz (by simpa only [har] using hdir)
    rcases hclass with hownrow | ⟨hnbrow, _, hzd⟩
    · exact Or.inl (by simpa only [hownrow] using har)
    · exact Or.inr (Or.inr (Or.inr ⟨by
        rw [har, show j = x / (p + 2) + 1 by omega], hzd⟩))

end MixedBridge

/-! Nearest missing residue-site lemma for the mixed van der Waerden geometry.
The informal argument is due to @hrishikeshio, event note185028. The proposed
seed and interior-hole inputs are from @strantalis, note185649. This file proves
only the geometric implication; it does not assume those inputs as axioms. -/

namespace MixedGeometry

lemma seed_interval_mem {H : Set ℕ} {p s a : ℕ} (hp : 0 < p) (hs : 2 ≤ s)
    (hseed : ∀ i < s, a + i * p ∈ H)
    {z : ℕ} (haz : a ≤ z) (hza : z ≤ a + (s - 1) * p)
    (hz : Nat.ModEq p z a) : z ∈ H := by
  obtain ⟨i, rfl⟩ := (Nat.modEq_iff_exists_eq_add haz).mp hz.symm
  have hi : i ≤ s - 1 := by
    exact le_of_mul_le_mul_left (a := p) (by nlinarith) hp
  simpa [Nat.mul_comm] using hseed i (by omega)

lemma nearest_hole {H : Set ℕ} {p s a N : ℕ}
    (hp : 0 < p) (hs : 2 ≤ s) (hb : a + (s - 1) * p < N)
    (hseed : ∀ i < s, a + i * p ∈ H)
    (hole : ∃ z, p ≤ z ∧ z + p < N ∧ Nat.ModEq p z a ∧ z ∉ H) :
    ∃ x y, p ≤ x ∧ x + p < N ∧ x ∉ H ∧ y < N ∧ Nat.ModEq p y x ∧
      ((x + s * p ≤ y ∧ ∀ z, x < z → z ≤ y → Nat.ModEq p z x → z ∈ H) ∨
       (y + s * p ≤ x ∧ ∀ z, y ≤ z → z < x → Nat.ModEq p z x → z ∈ H)) := by
  classical
  let L := a + (s - 1) * p
  have hL : L < N := hb
  have hap : a + p ≤ L := by
    have := Nat.mul_le_mul_right p (show 1 ≤ s - 1 by omega)
    dsimp [L]
    nlinarith
  have hLa : Nat.ModEq p L a := by simp [Nat.ModEq, L]
  have hsp : s * p = (s - 1) * p + p := by
    have h : s = (s - 1) + 1 := by omega
    conv_lhs => rw [h]
    ring
  let holes := (Finset.range N).filter fun z =>
    p ≤ z ∧ z + p < N ∧ Nat.ModEq p z a ∧ z ∉ H
  have holes_spec (z : ℕ) : z ∈ holes ↔
      p ≤ z ∧ z + p < N ∧ Nat.ModEq p z a ∧ z ∉ H := by
    simp only [holes, Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      have hzN := h.2.1
      exact ⟨by omega, h⟩
  have hne : holes.Nonempty := by
    obtain ⟨z, hz⟩ := hole
    exact ⟨z, (holes_spec z).mpr hz⟩
  by_cases hleft : ∃ z ∈ holes, z < a
  · let left := holes.filter (· < a)
    have hlne : left.Nonempty := by
      obtain ⟨z, hz, hza⟩ := hleft
      exact ⟨z, Finset.mem_filter.mpr ⟨hz, hza⟩⟩
    let x := left.max' hlne
    have hxleft : x ∈ left := left.max'_mem hlne
    have hxholes := (Finset.mem_filter.mp hxleft).1
    have hxa := (Finset.mem_filter.mp hxleft).2
    obtain ⟨hxp, hxN, hxmod, hxnot⟩ := (holes_spec x).mp hxholes
    have hgap := hxmod.add_le_of_lt hxa
    refine ⟨x, L, hxp, hxN, hxnot, hL, hLa.trans hxmod.symm, Or.inl ⟨?_, ?_⟩⟩
    · dsimp [L]
      omega
    · intro z hxz hzL hzmod
      have hza := hzmod.trans hxmod
      by_cases haz : a ≤ z
      · exact seed_interval_mem hp hs hseed haz hzL hza
      · by_contra hznot
        have hzleft : z ∈ left := Finset.mem_filter.mpr
          ⟨(holes_spec z).mpr ⟨by omega, by omega, hza, hznot⟩, by omega⟩
        have : z ≤ x := left.le_max' z hzleft
        omega
  · let x := holes.min' hne
    have hxholes : x ∈ holes := holes.min'_mem hne
    obtain ⟨hxp, hxN, hxmod, hxnot⟩ := (holes_spec x).mp hxholes
    have hax : a ≤ x := by
      by_contra h
      exact hleft ⟨x, hxholes, by omega⟩
    have hLx : L < x := by
      by_contra h
      exact hxnot (seed_interval_mem hp hs hseed hax (by omega) hxmod)
    have hgap := (hLa.trans hxmod.symm).add_le_of_lt hLx
    refine ⟨x, a, hxp, hxN, hxnot, by omega, hxmod.symm, Or.inr ⟨?_, ?_⟩⟩
    · dsimp [L] at hgap
      omega
    · intro z haz hzx hzmod
      have hza := hzmod.trans hxmod
      by_cases hzL : z ≤ L
      · exact seed_interval_mem hp hs hseed haz hzL hza
      · by_contra hznot
        have hzholes : z ∈ holes := (holes_spec z).mpr
          ⟨by omega, by omega, hza, hznot⟩
        have : x ≤ z := holes.min'_le z hzholes
        omega

end MixedGeometry


/-! Left-facing ray witness from the exact Hits predicate in @strantalis #186016.
The geometric ray construction is due to @hrishikeshio #185028. -/

namespace MixedBridge

lemma left_ray_hit {N p x s : ℕ} {H : Finset ℕ} (prime : p.Prime) (pl : 3 ≤ p)
    (sp : s < p) (back : 2 * s ≤ N - 1 - x) (forward : (p - 1) * s ≤ x)
    (hxN : x < N) (unmarked : x ∉ H) (hits : MixedBridge.Hits N (p + 2) H)
    {d : ℕ} (dp : 0 < d) (ds : d ≤ s) :
    ∃ y ∈ H, ∃ z, 0 < z ∧ z ≤ (p - 1) * s ∧ d ∣ z ∧ z / d ≤ p - 1 ∧
      ¬ p ∣ z ∧ (y + z = x ∨ (y = x + z ∧ (z = d ∨ z = 2 * d))) := by
  have hp1 : 1 ≤ p := by omega
  have hleft : (p - 1) * d ≤ x := (Nat.mul_le_mul_left _ ds).trans forward
  let a := x - (p - 1) * d
  have ha : a + (p - 1) * d = x := Nat.sub_add_cancel hleft
  have hright : x + 2 * d < N := by omega
  have hbound : a + ((p + 2) - 1) * d < N := by
    have hpstep : (p + 2) - 1 = (p - 1) + 2 := by omega
    rw [hpstep, Nat.add_mul]
    omega
  obtain ⟨j, hj, hyH⟩ := hits a d dp hbound
  let y := a + j * d
  have hyH' : y ∈ H := hyH
  have hyne : y ≠ x := by intro h; exact unmarked (h ▸ hyH')
  have hoff : (x : ℤ) - y = ((p : ℤ) - 1 - j) * d := by
    have haZ : (a : ℤ) + ((p - 1 : ℕ) : ℤ) * d = x := by exact_mod_cast ha
    rw [Nat.cast_sub hp1] at haZ
    norm_num at haZ
    dsimp [y]
    nlinarith
  have hr : OnRay p d ((x : ℤ) - y) := by
    refine ⟨(p : ℤ) - 1 - j, by omega, by omega, hoff⟩
  have hnonzero : (x : ℤ) - y ≠ 0 := by omega
  have hdist := ray_distance pl dp hr
  have hdistle := ray_distance_le pl ds hr
  have hnot := ray_not_multiple prime pl dp (ds.trans_lt sp) hnonzero hr
  refine ⟨y, hyH', ((x : ℤ) - y).natAbs, Int.natAbs_pos.mpr hnonzero,
    hdistle, hdist.1, hdist.2, ?_, ?_⟩
  · intro h
    exact hnot (Int.natCast_dvd.mpr h)
  · by_cases hyx : y ≤ x
    · left
      omega
    · right
      have hjlower : p ≤ j := by
        by_contra h
        have hm := Nat.mul_le_mul_right d (show j ≤ p - 1 by omega)
        dsimp [y] at hyx
        omega
      have hjcases : j = p ∨ j = p + 1 := by omega
      rcases hjcases with hjp | hjp
      · have he : y = x + d := by
          dsimp [y]
          rw [hjp]
          nlinarith [show p - 1 + 1 = p by omega]
        exact ⟨by omega, Or.inl (by omega)⟩
      · have he : y = x + 2 * d := by
          dsimp [y]
          rw [hjp]
          nlinarith [show p - 1 + 1 = p by omega]
        exact ⟨by omega, Or.inr (by omega)⟩

end MixedBridge

/-! Direct right-facing companion to @strantalis's rayPositions interface (#186016),
with the additional uniform distance bound needed for row extraction. -/

namespace MixedBridge

lemma right_ray_hit {N p x s : ℕ} {H : Finset ℕ} (prime : p.Prime) (pl : 3 ≤ p)
    (sp : s < p) (back : 2 * s ≤ x) (forward : x + (p - 1) * s < N)
    (unmarked : x ∉ H) (hits : MixedBridge.Hits N (p + 2) H)
    {d : ℕ} (dp : 0 < d) (ds : d ≤ s) :
    ∃ y ∈ H, ∃ z, 0 < z ∧ z ≤ (p - 1) * s ∧ d ∣ z ∧ z / d ≤ p - 1 ∧
      ¬ p ∣ z ∧ (y = x + z ∨ (y + z = x ∧ (z = d ∨ z = 2 * d))) := by
  have hp1 : 1 ≤ p := by omega
  have hleft : 2 * d ≤ x := by omega
  let a := x - 2 * d
  have ha : a + 2 * d = x := Nat.sub_add_cancel hleft
  have hright : x + (p - 1) * d < N :=
    lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left _ ds) _) forward
  have hbound : a + ((p + 2) - 1) * d < N := by
    have hpstep : (p + 2) - 1 = 2 + (p - 1) := by omega
    rw [hpstep, Nat.add_mul]
    omega
  obtain ⟨j, hj, hyH⟩ := hits a d dp hbound
  let y := a + j * d
  have hyH' : y ∈ H := hyH
  have hyne : y ≠ x := by intro h; exact unmarked (h ▸ hyH')
  have hoff : (y : ℤ) - x = ((j : ℤ) - 2) * d := by
    have haZ : (a : ℤ) + 2 * d = x := by exact_mod_cast ha
    dsimp [y]
    nlinarith
  have hr : OnRay p d ((y : ℤ) - x) := by
    refine ⟨(j : ℤ) - 2, by omega, by omega, hoff⟩
  have hnonzero : (y : ℤ) - x ≠ 0 := by omega
  have hdist := ray_distance pl dp hr
  have hdistle := ray_distance_le pl ds hr
  have hnot := ray_not_multiple prime pl dp (ds.trans_lt sp) hnonzero hr
  refine ⟨y, hyH', ((y : ℤ) - x).natAbs, Int.natAbs_pos.mpr hnonzero,
    hdistle, hdist.1, hdist.2, ?_, ?_⟩
  · intro h
    exact hnot (Int.natCast_dvd.mpr h)
  · by_cases hxy : x ≤ y
    · left
      omega
    · right
      have hjupper : j < 2 := by
        by_contra h
        have hm := Nat.mul_le_mul_right d (show 2 ≤ j by omega)
        dsimp [y] at hxy
        omega
      have hjcases : j = 0 ∨ j = 1 := by omega
      rcases hjcases with hjp | hjp
      · have he : y + 2 * d = x := by simpa [y, hjp] using ha
        exact ⟨by omega, Or.inr (by omega)⟩
      · have he : y + d = x := by
          dsimp [y]
          rw [hjp]
          omega
        exact ⟨by omega, Or.inl (by omega)⟩

end MixedBridge
namespace MixedBridge

/-- The remaining geometric implication. The three prior inputs are explicit hypotheses,
not axioms: the row structure, existence of an interior hole, and arithmetic ray escape.
The original argument is @hrishikeshio #185028; prior interfaces are @strantalis #186016. -/
theorem mixed41_geometric_bridge {p : ℕ} (prime : p.Prime) (large : 51 ≤ p)
    (H : Finset ℕ) (budget : H.card ≤ p+1)
    (hits : MixedBridge.Hits (p*(p+1)+3) (p+2) H)
    (hstructure : ∃ base C, (p+2) ∣ base ∧
      base+((p-1)/3)*(p+2) ≤ p*(p+1)+3 ∧ C < p+2 ∧
      (∀ i < (p-1)/3, ∀ v < p+2, base+i*(p+2)+v ∈ H ↔ v+2*i=C) ∧
      (∀ i < (p-1)/3, base+C+i*p ∈ H))
    (hole : ∀ c, c<p → ∃ x, x%p=c ∧ p≤x ∧ x+p<p*(p+1)+3 ∧ x∉H)
    (escape : ∀ u v w t : ℕ, 0<u → u≤p+1 → 0<v → 0<w → 0<t →
      v≤(p-1)*(p/3) → w≤(p-1)*(p/3) → t≤2*(p/3) →
      ∃ d, 0<d ∧ d≤p/3 ∧ ¬((d∣u ∧ u/d≤p-1) ∨
        (d∣v ∧ v/d≤p-1) ∨ (d∣w ∧ w/d≤p-1) ∨ t=d ∨ t=2*d)) : False := by
  have hp3 : 3 ≤ p := by omega
  have hpm : p%3 ≠ 0 := by
    intro h
    have hdiv : 3∣p := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.dvd_prime prime).mp hdiv with h | h <;> omega
  have hfloor : (p-1)/3 = p/3 := by omega
  have hs : 2 ≤ p/3 := by omega
  have hsp : p/3 < p := by omega
  have h2s : 2*(p/3) ≤ p := by omega
  have hp1 : p-1+1=p := by omega
  obtain ⟨base,C,_,hend,hC,_,hseed⟩ := hstructure
  rw [hfloor] at hend hseed
  have hsm : p/3-1+1=p/3 := by omega
  have hcap : base+C+(p/3-1)*p < p*(p+1)+3 := by nlinarith
  obtain ⟨z,hzmod,hzp,hzN,hznot⟩ := hole ((base+C)%p) (Nat.mod_lt _ prime.pos)
  have hhole : ∃ z, p≤z ∧ z+p<p*(p+1)+3 ∧ Nat.ModEq p z (base+C) ∧ z∉(H : Set ℕ) :=
    ⟨z,hzp,hzN,hzmod,hznot⟩
  obtain ⟨x,y,hxp,hxN,hxnot,hyN,hyx,hdir⟩ :=
    MixedGeometry.nearest_hole (H := (H : Set ℕ)) prime.pos hs hcap hseed hhole
  have hblocks : ∃ u v w t : ℕ,
      0<u ∧ u≤p+1 ∧ 0<v ∧ v≤(p-1)*(p/3) ∧
      0<w ∧ w≤(p-1)*(p/3) ∧ 0<t ∧ t≤2*(p/3) ∧
      ∀ d, 0<d → d≤p/3 → (d∣u ∧ u/d≤p-1) ∨
        (d∣v ∧ v/d≤p-1) ∨ (d∣w ∧ w/d≤p-1) ∨ t=d ∨ t=2*d := by
    rcases hdir with ⟨hgap,hmarked⟩ | ⟨hgap,hmarked⟩
    · apply forward_blockers large H budget hits hxN hxnot hyx hgap hmarked
      intro d hd hds
      apply right_ray_hit prime hp3 hsp (by omega) ?_ hxnot hits hd hds
      nlinarith
    · apply backward_blockers large H budget hits hxN hxnot hyx hgap hmarked
      intro d hd hds
      apply left_ray_hit prime hp3 hsp (by omega) ?_ (by omega) hxnot hits hd hds
      nlinarith
  obtain ⟨u,v,w,t,hu,hub,hv,hvb,hw,hwb,ht,htb,hcover⟩ := hblocks
  obtain ⟨d,hd,hds,he⟩ := escape u v w t hu hub hv hw ht hvb hwb htb
  exact he (hcover d hd hds)

end MixedBridge


/-! Adapter for exactly the three checked interfaces supplied by @strantalis in
note #186016. The predicate aliases have identical bodies and introduce no additional assumptions. The geometric
argument is due to @hrishikeshio (#185028), completed by the preceding bridge. -/

namespace MixedBridge
-- Verbatim arithmetic predicate from note #186016.
def ray (p z d : ℕ) : Prop := d ∣ z ∧ z / d ≤ p - 1
end MixedBridge

namespace MixedBridge

theorem mixed41_from_interfaces
    (mixed41Structure : ∀ {p : ℕ}, (prime : p.Prime) → (large : 47 ≤ p) →
      (composite : ¬ (p + 2).Prime) → {H : Finset ℕ} → (budget : H.card ≤ p + 1) →
      (hits : MixedBridge.Hits (p * (p + 1) + 3) (p + 2) H) →
      let q := p + 2
      let s := (p - 1) / 3
      ∃ base C, q ∣ base ∧ base + s * q ≤ p * (p + 1) + 3 ∧ C < q ∧
        (∀ i < s, ∀ v < q, base + i * q + v ∈ H ↔ v + 2 * i = C) ∧
        (∀ i < s, base + C + i * p ∈ H))
    (interiorHole : ∀ {p : ℕ}, (hp : 3 ≤ p) → {H : Finset ℕ} →
      (budget : H.card ≤ p + 1) →
      (hits : MixedBridge.Hits (p * (p + 1) + 3) (p + 2) H) →
      {c : ℕ} → (cp : c < p) →
      ∃ x, x % p = c ∧ p ≤ x ∧ x + p < p * (p + 1) + 3 ∧ x ∉ H)
    (rayEscape : ∀ {p u v w t : ℕ}, (big : 51 ≤ p) → (hu : 0 < u) →
      (ub : u ≤ p + 1) → (hv : 0 < v) → (hw : 0 < w) → (ht : 0 < t) →
      (vb : v ≤ (p - 1) * (p / 3)) → (wb : w ≤ (p - 1) * (p / 3)) →
      (tb : t ≤ 2 * (p / 3)) →
      ∃ d, 0 < d ∧ d ≤ p / 3 ∧
        ¬ (MixedBridge.ray p u d ∨ MixedBridge.ray p v d ∨ MixedBridge.ray p w d ∨
          t = d ∨ t = 2 * d))
    {p : ℕ} (prime : p.Prime) (large : 51 ≤ p) (composite : ¬ (p + 2).Prime)
    {H : Finset ℕ} (budget : H.card ≤ p + 1) :
    ¬ MixedBridge.Hits (p * (p + 1) + 3) (p + 2) H := by
  intro hits
  apply mixed41_geometric_bridge prime large H budget hits
  · exact mixed41Structure prime (by omega) composite budget hits
  · intro c hc
    exact interiorHole (by omega) budget hits hc
  · intro u v w t hu hub hv hw ht hvb hwb htb
    simpa only [MixedBridge.ray] using rayEscape large hu hub hv hw ht hvb hwb htb

end MixedBridge
