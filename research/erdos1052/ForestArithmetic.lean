import Mathlib

/-!
# Dyadic bounds for finite forests of prime suppliers

This formalizes the finite-forest argument proposed by @krezojh in
desk note #206895. Select a parent for each reachable odd prime. For a
nonempty subset of the vertices, set its coefficients to zero and
evaluate the resulting integer expressions from leaves to roots.
Congruence and size bounds for the modified roots give a simultaneous
valuation estimate. Iterating over subsets and counting seed divisors
gives an explicit bound depending on the nonseed count and the
valuation outside the forest.
-/

namespace Erdos1052Forest

/-- A forest of linear prime suppliers. Each nonroot occurs as a child
exactly once, as expressed by the product identity in partition. -/
structure Forest where
  V : Finset ℕ
  A : Finset ℕ
  child : ℕ → Finset ℕ
  d : ℕ → ℕ
  roots : A ⊆ V
  contained : ∀ v ∈ V, child v ⊆ V
  down : ∀ v w, w ∈ child v → w < v
  partition : ∀ f : ℕ → ℕ, (∏ v ∈ V, ∏ w ∈ child v, f w) = ∏ w ∈ V \ A, f w
  positive : ∀ v ∈ V, 0 < v
  step : ∀ v ∈ V, v+1 = d v * (∏ w ∈ child v, w)

end Erdos1052Forest

namespace Erdos1052Forest

namespace Forest

/-- Replace each marked supplier coefficient by zero and evaluate the
resulting integer expressions, starting at the smallest primes. -/
def patched (F : Forest) (H : Finset ℕ) (v : ℕ) : ℤ :=
  if v ∈ H then -1 else
    (F.d v : ℤ) * (∏ w : F.child v, F.patched H w.val) - 1
termination_by v
decreasing_by exact F.down v w.val w.property

theorem patched_rule (F : Forest) (H : Finset ℕ) (v : ℕ) :
    F.patched H v = if v ∈ H then -1 else
      (F.d v : ℤ) * (∏ w ∈ F.child v, F.patched H w) - 1 := by
  rw [patched]
  simp only [Finset.prod_coe_sort]

theorem patched_mod (F : Forest) (H : Finset ℕ) (m : ℕ)
    (hm : ∀ v ∈ H, m ∣ F.d v) :
    ∀ v ∈ F.V, F.patched H v ≡ (v : ℤ) [ZMOD (m : ℤ)] := by
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro hv
    have form : (v : ℤ) + 1 = (F.d v : ℤ) * ∏ w ∈ F.child v, (w : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_prod] using
        congrArg (fun z : ℕ => (z : ℤ)) (F.step v hv)
    have he : (v : ℤ) = (F.d v : ℤ) * (∏ w ∈ F.child v, (w : ℤ))-1 := by omega
    rw [F.patched_rule H v, he]
    by_cases hcut : v ∈ H
    · rw [if_pos hcut]
      have hd : (F.d v : ℤ) ≡ 0 [ZMOD (m : ℤ)] :=
        Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hm v hcut)
      have hzero := hd.mul_right (∏ w ∈ F.child v, (w : ℤ))
      simpa using (hzero.sub_right 1).symm
    · rw [if_neg hcut]
      apply Int.ModEq.sub_right
      apply Int.ModEq.mul_left
      exact Int.ModEq.prod fun w hw => ih w (F.down v w hw) (F.contained v hv hw)

/-- Multiplying local inequalities cancels every child weight once. -/
theorem root_product_le (F : Forest) (w c : ℕ → ℕ)
    (positive : ∀ v ∈ F.V, 0 < w v)
    (localBound : ∀ v ∈ F.V, w v ≤ c v * ∏ x ∈ F.child v, w x) :
    (∏ v ∈ F.A, w v) ≤ ∏ v ∈ F.V, c v := by
  have bound := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) localBound
  rw [Finset.prod_mul_distrib, F.partition w] at bound
  have split := Finset.prod_sdiff (f := w) F.roots
  rw [← split, Nat.mul_comm] at bound
  exact Nat.le_of_mul_le_mul_right bound
    (Finset.prod_pos fun v hv => positive v (Finset.mem_sdiff.mp hv).1)

theorem coefficients_le (F : Forest) :
    (∏ v ∈ F.V, F.d v) ≤ 2^F.V.card * ∏ v ∈ F.A, v := by
  have each (v) (hv : v ∈ F.V) : F.d v * (∏ w ∈ F.child v, w) ≤ 2*v := by
    rw [← F.step v hv]
    have := F.positive v hv
    omega
  have bound := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) each
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, F.partition (fun x => x),
      Finset.prod_const] at bound
  have split := Finset.prod_sdiff (f := id) F.roots
  change (∏ v ∈ F.V \ F.A, v)*(∏ v ∈ F.A, v)=(∏ v ∈ F.V, v) at split
  rw [← split, Nat.mul_comm (∏ v ∈ F.V \ F.A, v), ← Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_right bound
    (Finset.prod_pos fun v hv => F.positive v (Finset.mem_sdiff.mp hv).1)

end Forest
end Erdos1052Forest

namespace Erdos1052Forest.Forest

theorem coefficient_pos (F : Erdos1052Forest.Forest) (v : ℕ) (hv : v ∈ F.V) :
    0 < F.d v := by
  by_contra! h
  simpa [Nat.eq_zero_of_le_zero h] using F.step v hv

/-- Marked coefficients drop out of the absolute-value estimate. -/
theorem patched_weight_le (F : Erdos1052Forest.Forest) (H : Finset ℕ) :
    (∏ v ∈ F.A, max 1 (F.patched H v).natAbs) ≤
      2^F.V.card * ∏ v ∈ F.V, (if v ∈ H then 1 else F.d v) := by
  let w (v : ℕ) := max 1 (F.patched H v).natAbs
  let c (v : ℕ) := if v ∈ H then 1 else F.d v
  have hw (x : ℕ) : 0 < w x := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hb (v : ℕ) (hv : v ∈ F.V) : w v ≤ (2*c v) * ∏ x ∈ F.child v, w x := by
    have hprod : 0 < ∏ x ∈ F.child v, w x := Finset.prod_pos fun x _ => hw x
    by_cases hcut : v ∈ H
    · simp only [w, c, F.patched_rule H v, if_pos hcut]
      change max 1 1 ≤ 2*1*(∏ x ∈ F.child v, w x)
      omega
    · have habs : (∏ x ∈ F.child v, F.patched H x).natAbs ≤ ∏ x ∈ F.child v, w x := by
        change Int.natAbsHom (∏ x ∈ F.child v, F.patched H x) ≤ _
        rw [map_prod]
        exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun x _ => le_max_right _ _)
      have hnorm := Int.natAbs_sub_le ((F.d v : ℤ) * ∏ x ∈ F.child v, F.patched H x) 1
      rw [Int.natAbs_mul] at hnorm
      simp only [Int.natAbs_natCast, Int.natAbs_one] at hnorm
      have hp := Nat.mul_pos (F.coefficient_pos v hv) hprod
      have hmul := Nat.mul_le_mul_left (F.d v) habs
      change max 1 (F.patched H v).natAbs ≤ (2*c v) * (∏ x ∈ F.child v, w x)
      rw [F.patched_rule H v, if_neg hcut]
      simp only [c, if_neg hcut, Nat.mul_assoc]
      omega
  have hroot := F.root_product_le w (fun v => 2*c v) (fun v _ => hw v) hb
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using hroot

/-- The untouched coefficients retain the product of the marked powers as a factor. -/
theorem marked_coefficient_bound (F : Erdos1052Forest.Forest) (H : Finset ℕ) (hH : H ⊆ F.V)
    (b : ℕ → ℕ) (hb : ∀ v ∈ H, 2^(b v) ∣ F.d v) :
    2^(∑ v ∈ H, b v) * (∏ v ∈ F.V, (if v ∈ H then 1 else F.d v)) ≤ ∏ v ∈ F.V, F.d v := by
  let c (v : ℕ) := if v ∈ H then 1 else F.d v
  have hc : (∏ v ∈ H, c v) = 1 := Finset.prod_eq_one fun v hv => by simp [c, hv]
  have he : (∏ v ∈ F.V \ H, c v) = ∏ v ∈ F.V \ H, F.d v :=
    Finset.prod_congr rfl fun v hv => by simp [c, (Finset.mem_sdiff.mp hv).2]
  have hcV := Finset.prod_sdiff (f := c) hH
  rw [hc, mul_one, he] at hcV
  have hmarked : 2^(∑ v ∈ H, b v) ≤ ∏ v ∈ H, F.d v := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun v hv =>
      Nat.le_of_dvd (F.coefficient_pos v (hH hv)) (hb v hv))
  change 2^_ * (∏ v ∈ F.V, c v) ≤ _
  rw [← hcV, ← Finset.prod_sdiff (f := F.d) hH, Nat.mul_comm (∏ v ∈ F.V \ H, F.d v)]
  exact Nat.mul_le_mul_right _ hmarked

end Erdos1052Forest.Forest

namespace Erdos1052Forest.Forest

theorem marked_cost_le_of_lower (F : Erdos1052Forest.Forest) (H : Finset ℕ)
    (hH : H ⊆ F.V) (b : ℕ → ℕ) {a B t : ℕ}
    (ht : t * (∏ v ∈ F.A, v) = 2^a + 1)
    (hb : ∀ v ∈ H, 2^(b v) ∣ F.d v)
    (hlower : 2^B ≤ 2 * (t * ∏ v ∈ F.A, max 1 (F.patched H v).natAbs)) :
    B + ∑ v ∈ H, b v ≤ a + 2 + 2*F.V.card := by
  let S := ∑ v ∈ H, b v
  let W := ∏ v ∈ F.A, max 1 (F.patched H v).natAbs
  let D := ∏ v ∈ F.V, (if v ∈ H then 1 else F.d v)
  have hw : W ≤ 2^F.V.card * D := F.patched_weight_le H
  have hd : 2^S * D ≤ ∏ v ∈ F.V, F.d v := F.marked_coefficient_bound H hH b hb
  have hs : 2^a+1 ≤ 2*2^a := by have := Nat.one_le_two_pow (n := a); omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  change 2^(B+S) ≤ _
  calc
    2^(B+S) = 2^B * 2^S := pow_add _ _ _
    _ ≤ (2*(t*W))*2^S := Nat.mul_le_mul_right _ hlower
    _ ≤ (2*(t*(2^F.V.card * D)))*2^S :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hw))
    _ = (2*t*2^F.V.card)*(2^S*D) := by ring
    _ ≤ (2*t*2^F.V.card)*(2^F.V.card * ∏ v ∈ F.A, v) :=
      Nat.mul_le_mul_left _ (hd.trans F.coefficients_le)
    _ = (2*2^F.V.card*2^F.V.card)*(t*∏ v ∈ F.A, v) := by ring
    _ ≤ (2*2^F.V.card*2^F.V.card)*(2*2^a) := by
      rw [ht]
      exact Nat.mul_le_mul_left _ hs
    _ = 2^(a + 2 + 2*F.V.card) := by rw [pow_add, pow_add, two_mul F.V.card, pow_add]; ring

end Erdos1052Forest.Forest

namespace Erdos1052Forest.Forest

/-- A nontrivial integer multiple congruent to one has enough root weight
    to account for the common dyadic modulus. -/
theorem modulus_le_root_weight (F : Forest) (H : Finset ℕ) {a B t : ℕ}
    (ht1 : 1 < t) (ht : t * (∏ v ∈ F.A, v) = 2 ^ a + 1)
    (hBa : B ≤ a) (hdiv : ∀ v ∈ H, 2 ^ B ∣ F.d v) :
    2 ^ B ≤ 2 * (t * ∏ v ∈ F.A, max 1 (F.patched H v).natAbs) := by
  let Z : ℤ := (t : ℤ) * ∏ v ∈ F.A, F.patched H v
  let K : ℕ := t * ∏ v ∈ F.A, max 1 (F.patched H v).natAbs
  have hprod : Z ≡ ((2 : ℤ) ^ a + 1) [ZMOD (2 ^ B : ℕ)] := by
    have hh := (Int.ModEq.prod fun v hv => F.patched_mod H (2 ^ B) hdiv v
      (F.roots hv)).mul_left (t : ℤ)
    have ht' : (t : ℤ) * (∏ v ∈ F.A, (v : ℤ)) = (2 : ℤ) ^ a + 1 := by
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_one] using congrArg (fun z : ℕ => (z : ℤ)) ht
    simpa only [ht'] using hh
  have hpow : (2 : ℤ) ^ B ∣ (2 : ℤ) ^ a := pow_dvd_pow 2 hBa
  have hmod : Z ≡ 1 [ZMOD (2 ^ B : ℕ)] := hprod.trans (by
    simpa using (Int.modEq_zero_iff_dvd.mpr hpow).add_right 1)
  have hne : Z ≠ 1 := by
    intro hz
    have htd : (t : ℤ) ∣ Z := dvd_mul_right _ _
    rw [hz] at htd
    have hn : t ∣ 1 := Int.natCast_dvd_natCast.mp htd
    have := Nat.le_of_dvd (by decide : 0 < 1) hn
    omega
  have hmag : 2 ^ B ≤ (Z - 1).natAbs := by
    have hd : (2 ^ B : ℕ) ∣ (Z - 1).natAbs :=
      Int.natCast_dvd.mp hmod.symm.dvd
    exact Nat.le_of_dvd (Int.natAbs_sub_pos_iff.mpr hne) hd
  have habs : Z.natAbs ≤ K := by
    dsimp [Z, K]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    change t * Int.natAbsHom (∏ v ∈ F.A, F.patched H v) ≤ _
    rw [map_prod]
    exact Nat.mul_le_mul_left t
      (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => le_max_right _ _))
  have hK : 0 < K := Nat.mul_pos (by omega) (Finset.prod_pos fun _ _ => by omega)
  have htriangle := Int.natAbs_sub_le Z 1
  simp only [Int.natAbs_one] at htriangle
  change 2 ^ B ≤ 2 * K
  omega

end Erdos1052Forest.Forest

namespace Erdos1052Forest

/-- Choose one linear supplier for every nonseed vertex. The numerical
construction only needs odd primes and the displayed divisibilities;
actual support and simplicity can be supplied by its application. -/
theorem exists_linear_forest (P C : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hC : ∀ q ∈ C, q.Prime ∧ q ≠ 2)
    (hdis : Disjoint P C)
    (hsupply : ∀ q ∈ C, ∃ r ∈ P ∪ C, r ≠ 257 ∧ q ∣ r + 1) :
    ∃ F : Forest, F.A ⊆ P.erase 257 ∧ F.V = F.A ∪ C ∧
      F.V.card ≤ 2 * C.card ∧ F.V ⊆ P ∪ C ∧
      (∀ v ∈ F.V, v.Prime ∧ v ≠ 2) ∧
      (∀ v ∈ F.V, 2 ^ padicValNat 2 (v + 1) ∣ F.d v) := by
  classical
  let parent (q : ℕ) := if h : q ∈ C then Classical.choose (hsupply q h) else 0
  have parent_spec (q : ℕ) (hq : q ∈ C) :
      parent q ∈ P ∪ C ∧ parent q ≠ 257 ∧ q ∣ parent q + 1 := by
    simpa only [parent, dif_pos hq] using Classical.choose_spec (hsupply q hq)
  let A := C.image parent \ C
  let V := A ∪ C
  let child (v : ℕ) := C.filter (fun w => parent w = v)
  let d (v : ℕ) := (v + 1) / ∏ w ∈ child v, w
  have hA : A ⊆ P.erase 257 := by
    intro v hv
    obtain ⟨hvi, hvC⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hvi
    have hs := parent_spec w hw
    exact Finset.mem_erase.mpr ⟨hs.2.1, (Finset.mem_union.mp hs.1).resolve_right hvC⟩
  have hV : V ⊆ P ∪ C := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_union_left _ (Finset.mem_erase.mp (hA hv)).2
    · exact Finset.mem_union_right _ hv
  have hprime (v : ℕ) (hv : v ∈ V) : v.Prime ∧ v ≠ 2 := by
    rcases Finset.mem_union.mp (hV hv) with hp | hc
    · exact hP v hp
    · exact hC v hc
  have hparent (w : ℕ) (hw : w ∈ C) : parent w ∈ V := by
    by_cases hpc : parent w ∈ C
    · exact Finset.mem_union_right _ hpc
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩, hpc⟩)
  have hVA : V \ A = C := by
    ext v
    simp only [V, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hva | hvc, hvA⟩
      · exact (hvA hva).elim
      · exact hvc
    · intro hvC
      exact ⟨Or.inr hvC, fun hvA => Finset.disjoint_left.mp hdis
        (Finset.mem_erase.mp (hA hvA)).2 hvC⟩
  have hcard : V.card ≤ 2 * C.card := by
    calc
      V.card ≤ A.card + C.card := Finset.card_union_le _ _
      _ ≤ (C.image parent).card + C.card :=
        Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) _
      _ ≤ C.card + C.card := Nat.add_le_add_right (Finset.card_image_le) _
      _ = _ := by omega
  have hchild (v w : ℕ) (hw : w ∈ child v) : w ∈ C ∧ parent w = v :=
    Finset.mem_filter.mp hw
  have hdiv (v : ℕ) : (∏ w ∈ child v, w) ∣ v + 1 := by
    apply Finset.prod_primes_dvd
    · intro w hw
      exact (hC w (hchild v w hw).1).1.prime
    · intro w hw
      obtain ⟨hwC, heq⟩ := hchild v w hw
      simpa only [heq] using (parent_spec w hwC).2.2
  have hstep (v : ℕ) : v + 1 = d v * ∏ w ∈ child v, w := by
    exact (Nat.div_mul_cancel (hdiv v)).symm
  have hcoprime (v : ℕ) : (∏ w ∈ child v, w).Coprime 2 := by
    apply Nat.Coprime.prod_left
    intro w hw
    obtain ⟨hp, hp2⟩ := hC w (hchild v w hw).1
    exact (hp.odd_of_ne_two hp2).coprime_two_right
  have hdown (v w : ℕ) (hw : w ∈ child v) : w < v := by
    obtain ⟨hwC, heq⟩ := hchild v w hw
    have hs := parent_spec w hwC
    have hvodd : Odd v := (hprime v (heq ▸ hparent w hwC)).1.odd_of_ne_two
      (hprime v (heq ▸ hparent w hwC)).2
    have hwodd := (hC w hwC).1.odd_of_ne_two (hC w hwC).2
    have hd : w ∣ v + 1 := by simpa only [heq] using hs.2.2
    have hd2 : 2 * w ∣ v + 1 :=
      hwodd.coprime_two_left.mul_dvd_of_dvd_of_dvd hvodd.add_one.two_dvd hd
    have hle := Nat.le_of_dvd (by omega : 0 < v + 1) hd2
    have hpos := (hC w hwC).1.two_le
    omega
  let F : Forest := {
    V := V
    A := A
    child := child
    d := d
    roots := Finset.subset_union_left
    contained := fun v _ w hw => Finset.mem_union_right _ (hchild v w hw).1
    down := hdown
    partition := fun f => by
      rw [hVA]
      exact Finset.prod_fiberwise_of_maps_to hparent f
    positive := fun v hv => (hprime v hv).1.pos
    step := fun v _ => hstep v }
  refine ⟨F, hA, rfl, hcard, hV, hprime, ?_⟩
  intro v _hv
  have hc := ((hcoprime v).pow_right (padicValNat 2 (v + 1))).symm
  apply hc.dvd_of_dvd_mul_right
  rw [← hstep v]
  exact pow_padicValNat_dvd

end Erdos1052Forest

/-
Finite subset-budget recurrence for the forest argument proposed by
@krezojh in desk note #206895. The result is purely finite arithmetic:
it assumes the subset estimates explicitly and does not assert them for
unitary perfect numbers. Removing a permitted charge avoids any sorting.
-/

namespace Erdos1052Supply

theorem subset_budget_doubling {α : Type*} [DecidableEq α]
    (C : Finset α) (b : α → ℕ) (L : ℕ)
    (hbudget : ∀ H ⊆ C, H.Nonempty →
      ∃ x ∈ H, b x + ∑ y ∈ H, b y ≤ L) :
    L ≤ 2 ^ C.card * (L - ∑ x ∈ C, b x) := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases hne : C.Nonempty
    · obtain ⟨x, hx, hcost⟩ := hbudget C (Finset.Subset.refl _) hne
      have hinherit : ∀ H ⊆ C.erase x, H.Nonempty →
          ∃ y ∈ H, b y + ∑ z ∈ H, b z ≤ L := by
        intro H hH hHne
        exact hbudget H (hH.trans (Finset.erase_subset _ _)) hHne
      have hi := ih (C.erase x) (Finset.erase_ssubset hx) hinherit
      have hs : (∑ y ∈ C.erase x, b y) + b x = ∑ y ∈ C, b y :=
        Finset.sum_erase_add _ _ hx
      have hgap : L - ∑ y ∈ C.erase x, b y ≤ 2 * (L - ∑ y ∈ C, b y) := by
        omega
      calc
        L ≤ 2 ^ (C.erase x).card * (L - ∑ y ∈ C.erase x, b y) := hi
        _ ≤ 2 ^ (C.erase x).card * (2 * (L - ∑ y ∈ C, b y)) :=
          Nat.mul_le_mul_left _ hgap
        _ = 2 ^ C.card * (L - ∑ y ∈ C, b y) := by
          rw [← Finset.card_erase_add_one hx, pow_succ]
          ring
    · have hempty : C = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hempty]

/-- The minimum-charge version of the finite recurrence. -/
theorem subset_min_budget_doubling {α : Type*} [DecidableEq α]
    (C : Finset α) (b : α → ℕ) (L : ℕ)
    (hbudget : ∀ (H : Finset α), H ⊆ C → ∀ hne : H.Nonempty,
      (H.image b).min' (hne.image b) + ∑ y ∈ H, b y ≤ L) :
    L ≤ 2 ^ C.card * (L - ∑ x ∈ C, b x) := by
  apply subset_budget_doubling C b L
  intro H hH hne
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ((H.image b).min'_mem (hne.image b))
  exact ⟨x, hx, he ▸ hbudget H hH hne⟩

/-- Combining the recurrence with the seed, omitted-charge, and forest
decomposition. No graph or prime-number hypothesis is hidden in this lemma. -/
theorem forest_budget_bound_of_witness {α : Type*} [DecidableEq α]
    (C : Finset α) (b : α → ℕ) {a P J k : ℕ}
    (hcard : C.card ≤ k) (hbalance : a + 1 = P + J + ∑ x ∈ C, b x)
    (hbudget : ∀ H ⊆ C, H.Nonempty →
      ∃ x ∈ H, b x + ∑ y ∈ H, b y ≤ a + 2 + 4 * k) :
    a + 1 ≤ 2 ^ k * (P + J + 4 * k + 1) := by
  have h := subset_budget_doubling C b (a + 2 + 4 * k) hbudget
  have hgap : a + 2 + 4 * k - ∑ x ∈ C, b x = P + J + 4 * k + 1 := by omega
  rw [hgap] at h
  exact (by omega : a + 1 ≤ a + 2 + 4 * k).trans
    (h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hcard)))

theorem forest_budget_bound {α : Type*} [DecidableEq α]
    (C : Finset α) (b : α → ℕ) {a P J k : ℕ}
    (hcard : C.card ≤ k) (hbalance : a + 1 = P + J + ∑ x ∈ C, b x)
    (hbudget : ∀ (H : Finset α), H ⊆ C → ∀ hne : H.Nonempty,
      (H.image b).min' (hne.image b) + ∑ y ∈ H, b y ≤ a + 2 + 4 * k) :
    a + 1 ≤ 2 ^ k * (P + J + 4 * k + 1) := by
  apply forest_budget_bound_of_witness C b hcard hbalance
  intro H hH hne
  obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ((H.image b).min'_mem (hne.image b))
  exact ⟨x, hx, he ▸ hbudget H hH hne⟩

end Erdos1052Supply

namespace Erdos1052Forest.Forest

/-- For each subset, use its least dyadic charge as the patch modulus. -/
theorem marked_subset_cost (F : Erdos1052Forest.Forest) (C : Finset ℕ)
    (hC : C ⊆ F.V) (b : ℕ → ℕ) {a t : ℕ} (ht1 : 1 < t)
    (ht : t * (∏ v ∈ F.A, v) = 2^a + 1)
    (hba : ∀ v ∈ C, b v ≤ a) (hb : ∀ v ∈ C, 2^(b v) ∣ F.d v)
    (H : Finset ℕ) (hH : H ⊆ C) (hne : H.Nonempty) :
    (H.image b).min' (hne.image b) + ∑ v ∈ H, b v ≤ a + 2 + 2*F.V.card := by
  let B := (H.image b).min' (hne.image b)
  obtain ⟨v, hvH, hvB⟩ := Finset.mem_image.mp ((H.image b).min'_mem (hne.image b))
  have hBa : B ≤ a := by
    change (H.image b).min' (hne.image b) ≤ a
    rw [← hvB]
    exact hba v (hH hvH)
  have hdiv (v : ℕ) (hv : v ∈ H) : 2^B ∣ F.d v :=
    (pow_dvd_pow 2 ((H.image b).min'_le _ (Finset.mem_image_of_mem b hv))).trans (hb v (hH hv))
  exact F.marked_cost_le_of_lower H (hH.trans hC) b ht (fun v hv => hb v (hH hv))
    (F.modulus_le_root_weight H ht1 ht hBa hdiv)

end Erdos1052Forest.Forest

namespace Erdos1052Supply

/-- The forest construction and its dyadic bound, before substituting
unitary-perfect support and the particular repeated prime. -/
theorem forest_charge_bound {P C : Finset ℕ} {a J k : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hC : ∀ q ∈ C, q.Prime ∧ q ≠ 2)
    (hdis : Disjoint P C)
    (hsupply : ∀ q ∈ C, ∃ r ∈ P ∪ C, r ≠ 257 ∧ q ∣ r + 1)
    (hroot : ∀ A ⊆ P.erase 257, ∃ t > 1, t * (∏ v ∈ A, v) = 2^a+1)
    (hcharge : ∀ v ∈ C, padicValNat 2 (v+1) ≤ a) (hk : C.card ≤ k)
    (hbalance : a+1 = P.card + J + ∑ v ∈ C, padicValNat 2 (v+1)) :
    a+1 ≤ 2^k*(P.card+J+4*k+1) := by
  obtain ⟨F, hA, hV, hsize, _, _, hd⟩ :=
    Erdos1052Forest.exists_linear_forest P C hP hC hdis hsupply
  obtain ⟨t, ht1, ht⟩ := hroot F.A hA
  have hCV : C ⊆ F.V := by rw [hV]; exact Finset.subset_union_right
  apply forest_budget_bound C (fun v => padicValNat 2 (v+1)) hk hbalance
  intro H hH hne
  have h := F.marked_subset_cost C hCV _ ht1 ht hcharge (fun v hv => hd v (hCV hv)) H hH hne
  omega

end Erdos1052Supply

namespace Erdos1052Supply

theorem seed_prod_le {a : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors) :
    ∏ p ∈ P, p ≤ 2 ^ a + 1 := by
  apply Nat.le_of_dvd (by positivity)
  exact (Finset.prod_dvd_prod_of_subset _ _ _ hP).trans
    (Nat.prod_primeFactors_dvd _)

theorem large_seed_power_bound {a s : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors) :
    (2 ^ s) ^ (P.filter fun p => 2 ^ s < p).card ≤ 2 ^ a + 1 := by
  let L := P.filter fun p => 2 ^ s < p
  calc
    (2 ^ s) ^ L.card = ∏ _p ∈ L, 2 ^ s := by simp
    _ ≤ ∏ p ∈ L, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
      (Finset.mem_filter.mp hp).2.le
    _ ≤ 2 ^ a + 1 := seed_prod_le ((Finset.filter_subset _ _).trans hP)

theorem seed_card_bound {a s : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors) :
    s * P.card ≤ s * (2 ^ s + 1) + a + 1 := by
  have hlarge : s * (P.filter fun p => 2 ^ s < p).card ≤ a + 1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    refine (large_seed_power_bound hP).trans ?_
    have hpos : 0 < 2 ^ a := by positivity
    rw [pow_succ]
    omega
  have hsmall : (P.filter fun p => ¬ 2 ^ s < p).card ≤ 2 ^ s + 1 := by
    calc
      _ ≤ (Finset.range (2 ^ s + 1)).card := Finset.card_le_card (by
        intro p hp
        simp only [Finset.mem_filter] at hp
        simp only [Finset.mem_range]
        omega)
      _ = _ := Finset.card_range _
  have hsplit := P.card_filter_add_card_filter_not (fun p => 2 ^ s < p)
  have hmul := Nat.mul_le_mul_left s hsmall
  rw [← hsplit, Nat.mul_add]
  omega

theorem forest_seed_bound {a k J : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors)
    (hforest : a + 1 ≤ 2 ^ k * (P.card + J + 4 * k + 1)) :
    a + 1 ≤ 2 ^ (k + 1) * (2 ^ (2 ^ (k + 1)) + J + 4 * k + 2) := by
  have hcard := seed_card_bound (s := 2 ^ (k + 1)) hP
  have htwice := Nat.mul_le_mul_left 2 hforest
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
  nlinarith [hcard, htwice]

theorem forest_seed_bound_of_le {a k K J : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors) (hk : k ≤ K)
    (hforest : a + 1 ≤ 2 ^ k * (P.card + J + 4 * k + 1)) :
    a + 1 ≤ 2 ^ (K + 1) * (2 ^ (2 ^ (K + 1)) + J + 4 * K + 2) := by
  apply forest_seed_bound hP
  exact hforest.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk) (by omega))

end Erdos1052Supply

namespace Erdos1052Supply

theorem charge257_le {p e : ℕ} (he : 1 ≤ e)
    (hp : 2 * p ≤ 1 + 257 ^ e) : (p + 1).factorization 2 ≤ 9 * e := by
  have hcore : 257 ^ e < 2 ^ (9 * e) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have hpos : 0 < 2 ^ (9 * e) := by positivity
  have hsize : p + 1 ≤ 2 ^ (9 * e) := by omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_of_dvd (by omega : 0 < p + 1) (Nat.ordProj_dvd (p + 1) 2)).trans hsize

theorem charge257_sum_le {D : Finset ℕ} {e k : ℕ} (he : 1 ≤ e)
    (hD : ∀ p ∈ D, 2 * p ≤ 1 + 257 ^ e) (hcard : D.card ≤ k) :
    ∑ p ∈ D, (p + 1).factorization 2 ≤ 9 * e * k := by
  calc
    _ ≤ ∑ _p ∈ D, 9 * e := Finset.sum_le_sum fun p hp => charge257_le he (hD p hp)
    _ = 9 * e * D.card := by simp [Nat.mul_comm]
    _ ≤ 9 * e * k := Nat.mul_le_mul_left _ hcard

theorem padic_charge257_sum_le {D : Finset ℕ} {e k : ℕ} (he : 1 ≤ e)
    (hD : ∀ p ∈ D, 2 * p ≤ 1 + 257 ^ e) (hcard : D.card ≤ k) :
    ∑ p ∈ D, padicValNat 2 (p + 1) ≤ 9 * e * k := by
  simpa only [Nat.factorization_def _ Nat.prime_two] using charge257_sum_le he hD hcard

end Erdos1052Supply


namespace Erdos1052Supply

/-- Conditional on the forest bound, the exponent bound is linear in e
at each fixed nonseed count k. The forest bound remains an explicit input. -/
theorem forest_seed_bound_linear {a e k J : ℕ} {P : Finset ℕ}
    (hP : P ⊆ (2 ^ a + 1).primeFactors) (hJ : J ≤ 9 * e * k)
    (hforest : a + 1 ≤ 2 ^ k * (P.card + J + 4 * k + 1)) :
    a + 1 ≤ 2 ^ (k + 1) * (2 ^ (2 ^ (k + 1)) + 4 * k + 2) +
      (9 * k * 2 ^ (k + 1)) * e := by
  calc
    a + 1 ≤ 2 ^ (k + 1) * (2 ^ (2 ^ (k + 1)) + J + 4 * k + 2) :=
      forest_seed_bound hP hforest
    _ ≤ 2 ^ (k + 1) * (2 ^ (2 ^ (k + 1)) + 9 * e * k + 4 * k + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end Erdos1052Supply
