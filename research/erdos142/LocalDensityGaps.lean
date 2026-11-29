import TranslationAdapter

/-!
# Local density gaps in progression-free sets

Translate any half-open interval of length m to [1,m]. Its k-AP-free
subsets have cardinality at most the registered extremal number r k m.
Consequently, K+1 sorted points with K≥r k m have endpoint separation at
least m. This is an elementary extremal-density observation; the proof
uses the registered `card_le_maxCard`, `free_of_noAP` and `no_positive_step`
APIs, with the same @maz777 and prior-project provenance as TranslationAdapter.
No greedy covering or cut-counting assertion is part of this module.
-/

namespace Erdos142LocalDensity
open Finset Erdos142
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1 (free_of_noAP)
open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R1 (no_positive_step)

/-- Translation into the standard interval preserves the positive-step
progression prohibition, including a source interval starting at zero. -/
theorem interval_card_le {A : Finset ℕ} {k l m : ℕ} (hk : 1 < k)
    (free : (A : Set ℕ).IsAPOfLengthFree k)
    (lower : ∀ x ∈ A, l ≤ x) (upper : ∀ x ∈ A, x < l+m) :
    A.card ≤ r k m := by
  classical
  let V := A.image (fun x => x-l+1)
  have sub : V ⊆ Icc 1 m := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    have lo := lower x hx
    have hi := upper x hx
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have card : V.card = A.card := card_image_of_injOn (by
    intro x hx y hy eq
    have lx := lower x hx
    have ly := lower y hy
    dsimp at eq
    omega)
  have vfree : (V : Set ℕ).IsAPOfLengthFree k := by
    apply free_of_noAP hk
    rintro ⟨a, d, hd, terms⟩
    have start : a ∈ V := by simpa using terms 0 (by omega)
    have ha : 1 ≤ a := (mem_Icc.mp (sub start)).1
    apply no_positive_step hk free
    refine ⟨a-1+l, d, hd, ?_⟩
    intro j hj
    obtain ⟨x, hx, eq⟩ := mem_image.mp (terms j hj)
    have lo := lower x hx
    have same : a-1+l+j*d = x := by omega
    exact same ▸ hx
  have bound := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard sub vfree
  simpa only [card] using bound

theorem local_density_bound {A : Finset ℕ} {k l m : ℕ} (hk : 1 < k)
    (free : (A : Set ℕ).IsAPOfLengthFree k) :
    (A ∩ Ico l (l+m)).card ≤ r k m := by
  apply interval_card_le hk (fun T hT hAP => free T (fun x hx => (mem_inter.mp (hT hx)).1) hAP)
  · intro x hx
    exact (mem_Ico.mp (mem_inter.mp hx).2).1
  · intro x hx
    exact (mem_Ico.mp (mem_inter.mp hx).2).2

/-- Any two sorted positions separated by at least r_k(m) indices have
coordinate separation at least m. -/
theorem ordered_gap {A : Finset ℕ} {k m : ℕ} (hk : 1 < k)
    (free : (A : Set ℕ).IsAPOfLengthFree k) (i j : Fin A.card)
    (hindex : i.val + r k m ≤ j.val) :
    A.orderEmbOfFin rfl i + m ≤ A.orderEmbOfFin rfl j := by
  classical
  let e := A.orderEmbOfFin rfl
  let B := (Icc i j).image e
  have sub : B ⊆ A := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    exact A.orderEmbOfFin_mem rfl v
  have card : B.card = j.val+1-i.val := by
    rw [card_image_of_injective _ e.injective, Fin.card_Icc]
  by_contra! short
  have bound : B.card ≤ r k m := by
    apply interval_card_le hk (fun T hT hAP => free T (fun x hx => sub (hT hx)) hAP)
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact e.monotone (mem_Icc.mp hv).1
    · intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact (e.monotone (mem_Icc.mp hv).2).trans_lt short
  rw [card] at bound
  omega

/-- The requested K+1-consecutive-elements version. -/
theorem consecutive_gap {A : Finset ℕ} {k m K : ℕ} (hk : 1 < k)
    (free : (A : Set ℕ).IsAPOfLengthFree k) (i j : Fin A.card)
    (hK : r k m ≤ K) (hpositions : j.val = i.val+K) :
    m ≤ A.orderEmbOfFin rfl j - A.orderEmbOfFin rfl i := by
  have gap := ordered_gap (m := m) hk free i j (by omega)
  omega

end Erdos142LocalDensity
