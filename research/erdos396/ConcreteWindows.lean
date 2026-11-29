import Mathlib

/-!
# A concrete eighteen-integer square-cut window

The interval was found by target_scan's exact segmented largest-prime-factor
experiment in `lpf-experiment`, and its factor lists independently checked by
Python trial division. This file certifies only this finite witness. It asserts
neither that the interval is the first such witness nor any density statement.
The generic product argument follows the same standard prime-divides-list-product
pattern as our earlier `ConcreteWindow.pays_of_factors`; no earlier theorem is
imported. Every displayed numerical fact is checked by ordinary Lean kernel
reduction or `norm_num`, with no native decision axiom.
-/

namespace Erdos396ConcreteWindows

/-- A factor list can certify the square-cut condition without requiring its
entries themselves to be prime. -/
theorem square_cut_of_factors {t : ℕ} (F : List ℕ) (hprod : F.prod = t)
    (hF : ∀ q ∈ F, 0 < q ∧ q ^ 2 ≤ 2 * t) :
    ∀ p : ℕ, p.Prime → p ∣ t → p ^ 2 ≤ 2 * t := by
  intro p hp hd
  rw [← hprod] at hd
  obtain ⟨q, hq, hpq⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain ⟨hqpos, hbound⟩ := hF q hq
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hqpos hpq) 2).trans hbound

/-- The eighteen exact factor lists, in increasing order of the integer. -/
def factors : Fin 18 → List ℕ := ![
    [3, 3, 11, 877, 7177],
    [2, 2, 2, 2, 2, 2161, 9011],
    [23, 23, 443, 2659],
    [2, 3, 7, 19, 277, 2819],
    [5, 5, 13, 31, 127, 487],
    [2, 2, 17, 67, 233, 587],
    [3, 59, 223, 15787],
    [2, 193, 409, 3947],
    [47, 97, 103, 1327],
    [2, 2, 2, 3, 3, 3, 5, 151, 3821],
    [7, 349, 379, 673],
    [2, 11, 2143, 13217],
    [3, 6793, 30577],
    [2, 2, 29, 331, 16229],
    [5, 53, 883, 2663],
    [2, 3, 5347, 19423],
    [239, 1459, 1787],
    [2, 2, 2, 2, 7, 7, 13, 13, 4703]]

/-- Each product and every factor bound is checked as finite arithmetic. -/
theorem factor_certificate : ∀ i : Fin 18,
    (factors i).prod = 623128671 + i.val ∧
    ∀ q ∈ factors i, 0 < q ∧ q ^ 2 ≤ 2 * (623128671 + i.val) := by
  decide +kernel

/-- All prime factors in the interval satisfy the genuine square-cut bound;
there are no excluded small or large primes. -/
theorem window : ∀ t ∈ Finset.Icc 623128671 623128688,
    ∀ p : ℕ, p.Prime → p ∣ t → p ^ 2 ≤ 2 * t := by
  intro t ht
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ht
  let i : Fin 18 := ⟨t - 623128671, by omega⟩
  have hi : 623128671 + i.val = t := by dsimp [i]; omega
  obtain ⟨hprod, hbounds⟩ := factor_certificate i
  rw [hi] at hprod hbounds
  exact square_cut_of_factors (factors i) hprod hbounds

/-- The factor 30577 in the thirteenth entry exceeds its square root. -/
theorem strict_obstruction :
    623128683 ∈ Finset.Icc 623128671 623128688 ∧
    Nat.Prime 30577 ∧ 30577 ∣ 623128683 ∧ 623128683 < 30577 ^ 2 := by
  refine ⟨by decide, ?_, by decide, by decide⟩
  norm_num

/-- This example does not satisfy the stricter square-root-smooth condition. -/
theorem not_strict : ¬ (∀ t ∈ Finset.Icc 623128671 623128688,
    ∀ p : ℕ, p.Prime → p ∣ t → p ^ 2 ≤ t) := by
  intro h
  obtain ⟨ht, hp, hd, hgt⟩ := strict_obstruction
  exact (Nat.not_le_of_lt hgt) (h _ ht _ hp hd)

end Erdos396ConcreteWindows
