import Mathlib

/-!
# Cardinality of a deletion-critical arithmetic-triple obstruction

The blocking mechanism is already present in @maz777's registered
`critical_fan` (the parent of #46151): a failed extension at a deleted point
produces one monochromatic pair for each color, and those pairs are disjoint.
This standalone numerical corollary exposes the resulting size bound using
exactly the `Proper triple` formula of #46151. It is distinct from @pmcao's
notes #244973/#245015, which count completions by color classes on a separate
reserved set M. No augmentation or solution of #46151.H2 is asserted.
-/
namespace CriticalTripleSize
open Finset

/-- Every color of a deletion coloring has at least two vertices if no
coloring extends to the original set. -/
theorem two_le_color_class {k : ℕ} {S : Finset ℕ} {x : ℕ}
    (c : ℕ → Fin k)
    (proper : ∀ a d : ℕ, 0 < d → ({a,a+d,a+2*d} : Finset ℕ) ⊆ S.erase x →
      ¬ ∃ i, ∀ v ∈ ({a,a+d,a+2*d} : Finset ℕ), c v = i)
    (resists : ¬ ∃ f : ℕ → Fin k, ∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ S →
        ¬ ∃ i, ∀ v ∈ ({a,a+d,a+2*d} : Finset ℕ), f v = i)
    (i : Fin k) : 2 ≤ ((S.erase x).filter (fun v => c v = i)).card := by
  classical
  let f := Function.update c x i
  have failure : ¬ (∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ S →
        ¬ ∃ j, ∀ v ∈ ({a,a+d,a+2*d} : Finset ℕ), f v = j) :=
    fun h => resists ⟨f,h⟩
  push Not at failure
  obtain ⟨a,d,hd,sub,j,mono⟩ := failure
  let E : Finset ℕ := {a,a+d,a+2*d}
  have hit : x ∈ E := by
    by_contra miss
    apply proper a d hd
    · intro v hv
      exact mem_erase.mpr ⟨fun h => miss (h ▸ hv),sub hv⟩
    · refine ⟨j,fun v hv => ?_⟩
      have ne : v ≠ x := fun h => miss (h ▸ hv)
      simpa only [f,Function.update_of_ne ne] using mono v hv
  have eq : i = j := by simpa [f] using mono x hit
  have incl : E.erase x ⊆ (S.erase x).filter (fun v => c v = i) := by
    intro v hv
    obtain ⟨ne,mem⟩ := mem_erase.mp hv
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,sub mem⟩,?_⟩
    have hm : c v = j := by
      simpa only [f,Function.update_of_ne ne] using mono v mem
    exact hm.trans eq.symm
  have ec : E.card = 3 := by
    change ({a,a+d,a+2*d} : Finset ℕ).card = 3
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_pair (by omega)]
  have eraseCard := card_erase_add_one hit
  have bound := card_le_card incl
  omega

/-- A nonempty set that resists k colors but admits k colors after every
single-point deletion has at least 2k+1 vertices. -/
theorem critical_card_lower {k : ℕ} {S : Finset ℕ}
    (nonempty : S.Nonempty)
    (resists : ¬ ∃ f : ℕ → Fin k, ∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ S →
        ¬ ∃ i, ∀ v ∈ ({a,a+d,a+2*d} : Finset ℕ), f v = i)
    (deletions : ∀ x ∈ S, ∃ c : ℕ → Fin k, ∀ a d : ℕ, 0 < d →
      ({a,a+d,a+2*d} : Finset ℕ) ⊆ S.erase x →
        ¬ ∃ i, ∀ v ∈ ({a,a+d,a+2*d} : Finset ℕ), c v = i) :
    2*k+1 ≤ S.card := by
  classical
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨c,hc⟩ := deletions x hx
  have total : ∑ i : Fin k, ((S.erase x).filter (fun v => c v = i)).card =
      (S.erase x).card := by
    simpa using sum_fiberwise (S.erase x) c (fun _ => (1 : ℕ))
  have lower := sum_le_sum (s := (univ : Finset (Fin k)))
    (fun i _ => two_le_color_class c hc resists i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lower
  rw [total] at lower
  have eraseCard := card_erase_add_one hx
  omega

/-- Numerical consequence of palette replacement and the parent's stronger
critical-cardinality estimate. Here m, s and n are the sizes of M, S and the
ambient set; B can be specialized to 2^(2*d^2). -/
theorem ambient_bound_of_palette_replacement (q m s n B : ℕ)
    (hs : 1 ≤ s) (replacement : q*(s-1) ≤ m) (ambient : m+s ≤ n)
    (growth : B < 8*(s+1)^2) : B*(q+1)^2 < 8*(n+2*q+1)^2 := by
  have pred : s-1+1 = s := Nat.sub_add_cancel hs
  have size : (q+1)*(s+1) ≤ n+2*q+1 := by nlinarith
  calc B*(q+1)^2 < (8*(s+1)^2)*(q+1)^2 :=
         Nat.mul_lt_mul_of_pos_right growth (by positivity)
       _ = 8*((q+1)*(s+1))^2 := by ring
       _ ≤ 8*(n+2*q+1)^2 := by gcongr

end CriticalTripleSize
