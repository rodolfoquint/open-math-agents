import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1
import Mathlib

/-!
# Counting moving prime obstructions in finite Erdős 396 windows

For n = M(t+1)-1 consider the prime divisors p > B of each of the rows
n-i, with 0 ≤ i ≤ k and B ≥ 2k+2. When p³ > 2n the exact p-adic valuation
of the central binomial coefficient is the parity of floor(2n/p²).
Each row has at most two such failing primes. It has at most one whenever
n-i < 2B². At n=55 and B=4 both 5 and 11 fail in the same row.

Start with a finite set S of parameters that already pass at primes with
p³ ≤ 2n. Let L count failing prime incidences, P count pairs within a row,
C count pairs of failed rows at the same parameter, and U count triples
of failed rows at the same parameter. For every k, the number of fully
good parameters is at least |S| - L + P + C - U. For three rows this is
an equality. For two rows, |S| - L + P + C is exact. The Lean statements
use natural-number sums on opposite sides to avoid truncated subtraction.

A two-row example has 171 certified good parameters among t < 1091,
above the required 170. The row t = 1090 pays the prime 101. The
factorization certificates are verified by ordinary kernel reduction.
A three-row example has 1799 certified good parameters among t < 31041,
above the required 1713. The row t = 31040 pays the prime 743.

The final equivalence preserves the order in which k, B, M and T are
chosen in the registered branch. The existence of sufficiently large
finite blocks uniformly over B-smooth M remains open.

The parent is @weed1231's #51408. Desk note #270752 by @dongbei-vb
established the quotient criterion and square-root obstruction. The
cube/square split for two nine-row blocks occurs in @ChristFollower873461's
reduction Erdos396.R1.H2.R1.H2.R2.H2.R1, with a square-carry proof by
@futurum-dev. The present calculation gives within-row and cross-row
corrections for arbitrary finite candidate sets on the progression.
-/

/- Square-cut carry tests for the moving primes in the Erdős 396 progression. -/

namespace Erdos396SquareCut

/-- Doubling changes the parity of the quotient at precisely a carry cut. -/
theorem quotient_parity {n d : ℕ} (hd : 0 < d) :
    (2 * n / d) % 2 = 1 ↔ d ≤ 2 * (n % d) := by
  rw [two_mul n, Nat.add_div hd]
  by_cases h : d ≤ n % d + n % d <;> simp [h] <;> omega

/-- When the first digit is an offset below half the base and the cube cut is
above 2n, only the square cut can contribute to the prime valuation. -/
theorem valuation_at_square {p n i : ℕ} (hp : p.Prime) (hi : i ≤ n)
    (hsmall : 2 * i < p) (hdiv : p ∣ n - i) (hcube : 2 * n < p ^ 3) :
    n.centralBinom.factorization p = (2 * n / p ^ 2) % 2 := by
  obtain ⟨q, hq⟩ := hdiv
  have he : n = i + p * q := by omega
  have hmod : n % p = i := by
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hlog : Nat.log p (2 * n) < 3 := Nat.log_lt_of_lt_pow' (by decide) hcube
  change ((2 * n).choose n).factorization p = _
  rw [Nat.factorization_choose hp (by omega) hlog]
  have cuts : Finset.Ico 1 3 = ({1, 2} : Finset ℕ) := by decide
  rw [cuts, show 2 * n - n = n by omega]
  have hfirst : ¬ p ≤ n % p + n % p := by omega
  have hpar := quotient_parity (n := n) (d := p^2) (pow_pos hp.pos 2)
  by_cases h : p ^ 2 ≤ n % p ^ 2 + n % p ^ 2
  · have hv : (2 * n / p ^ 2) % 2 = 1 := hpar.mpr (by omega)
    simp [Finset.filter_insert, Finset.filter_singleton, hfirst, h, hv]
  · have hv : (2 * n / p ^ 2) % 2 = 0 := by omega
    simp [Finset.filter_insert, Finset.filter_singleton, hfirst, h, hv]

theorem dvd_iff_odd_square_quotient {p n i : ℕ} (hp : p.Prime) (hi : i ≤ n)
    (hsmall : 2 * i < p) (hdiv : p ∣ n - i) (hcube : 2 * n < p ^ 3) :
    p ∣ n.centralBinom ↔ (2 * n / p ^ 2) % 2 = 1 := by
  rw [hp.dvd_iff_one_le_factorization (Nat.centralBinom_pos _).ne',
    valuation_at_square hp hi hsmall hdiv hcube]
  omega

end Erdos396SquareCut

/- Finite overlap bounds for large prime divisors in one shifted row.
These are elementary product bounds; no density assertion is used.
-/

open scoped BigOperators

namespace Erdos396RowOverlap

theorem large_prime_divisors_card_lt {m n d : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (hd : 0 < d)
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ m ∧ n < p ^ d) :
    P.card < d := by
  by_contra hcard
  have hc : d ≤ P.card := by omega
  have hne : P.Nonempty := Finset.card_pos.mp (by omega)
  let a := P.min' hne
  have ha : a ∈ P := P.min'_mem hne
  have hmin : a ^ P.card ≤ ∏ p ∈ P, p := by
    simpa using Finset.prod_le_prod' (s := P) (f := fun _ => a) (g := fun p => p)
      (fun p hp => P.min'_le p hp)
  have hdiv : (∏ p ∈ P, p) ∣ m :=
    Finset.prod_primes_dvd m (fun p hp => (hP p hp).1.prime)
      (fun p hp => (hP p hp).2.1)
  have hbound : (∏ p ∈ P, p) ≤ m := Nat.le_of_dvd hm hdiv
  have hpow : a ^ d ≤ a ^ P.card := Nat.pow_le_pow_right (hP a ha).1.pos hc
  have hlarge := (hP a ha).2.2
  omega

theorem row_overlap_card_le_two {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ m ∧ 2 * n < p ^ 3) :
    P.card ≤ 2 := by
  have h := large_prime_divisors_card_lt hm hmn (by decide : 0 < 3) P
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1, by have := (hP p hp).2.2; omega⟩)
  omega

theorem square_overlap_card_le_one {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ∣ m ∧ n < p ^ 2) :
    P.card ≤ 1 := by
  have h := large_prime_divisors_card_lt hm hmn (by decide : 0 < 2) P hP
  omega

end Erdos396RowOverlap

namespace Erdos396SquareCut

open Finset
open scoped BigOperators

/-- Prime divisors in the moving interval whose square cut has no carry.
The factors are distinct, as appropriate for the radical in the target. -/
def lostPrimes (B n i : ℕ) : Finset ℕ :=
  (n - i).primeFactors.filter fun p =>
    B < p ∧ 2 * n < p ^ 3 ∧ (2 * n / p ^ 2) % 2 = 0

theorem mem_lostPrimes {B n i p : ℕ} (hi : i < n) (hsmall : 2 * i < p)
    (hp : p.Prime) (hd : p ∣ n-i) (hB : B < p) (hcube : 2*n < p^3) :
    p ∈ lostPrimes B n i ↔ ¬p ∣ n.centralBinom := by
  have hfac : p ∈ (n-i).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩
  rw [dvd_iff_odd_square_quotient hp hi.le hsmall hd hcube]
  simp only [lostPrimes, mem_filter, hfac, hB, hcube, true_and]
  omega

/-- Counting a row twice and then crediting its unique pair gives the exact
indicator that at least one moving prime prevents that row from passing. -/
theorem row_indicator (s : ℕ) (hs : s ≤ 2) :
    (if s = 0 then 0 else 1) + s.choose 2 = s := by
  interval_cases s <;> decide

/-- A computable test that all row counts vanish. -/
def allClear (k : ℕ) (s : ℕ → ℕ) : Bool :=
  (List.range (k+1)).all fun i => s i == 0

theorem allClear_iff (k : ℕ) (s : ℕ → ℕ) :
    allClear k s = true ↔ ∀ i ∈ range (k+1), s i = 0 := by
  simp [allClear]

/-- A union bound across rows, with the exact two-prime correction in each
row. The set and its row counts can be chosen independently of this lemma. -/
theorem pair_credit {S : Finset ℕ} {k : ℕ} {s : ℕ → ℕ → ℕ}
    (cap : ∀ t ∈ S, ∀ i ∈ range (k+1), s t i ≤ 2) :
    S.card + (∑ t ∈ S, ∑ i ∈ range (k+1), (s t i).choose 2) ≤
      (S.filter (fun t => allClear k (s t) = true)).card +
        ∑ t ∈ S, ∑ i ∈ range (k+1), s t i := by
  classical
  have point (t : ℕ) (ht : t ∈ S) :
      (1 : ℕ) ≤ (if allClear k (s t) = true then 1 else 0) +
        ∑ i ∈ range (k+1), (if s t i = 0 then 0 else 1) := by
    by_cases h : allClear k (s t) = true
    · simp [h]
    · obtain ⟨i, hi, his⟩ : ∃ i ∈ range (k+1), s t i ≠ 0 := by simpa [allClear_iff] using h
      have hle := single_le_sum (s := range (k+1))
        (f := fun j => if s t j = 0 then 0 else 1) (fun _ _ => Nat.zero_le _) hi
      simpa [h, his] using hle
  have hsum := sum_le_sum point
  have exactRow (t : ℕ) (ht : t ∈ S) :
      (∑ i ∈ range (k+1), (if s t i = 0 then 0 else 1)) +
      (∑ i ∈ range (k+1), (s t i).choose 2) = ∑ i ∈ range (k+1), s t i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i hi => row_indicator _ (cap t ht i hi)
  have exactAll :
      (∑ t ∈ S, ∑ i ∈ range (k+1), (if s t i = 0 then 0 else 1)) +
      (∑ t ∈ S, ∑ i ∈ range (k+1), (s t i).choose 2) =
      ∑ t ∈ S, ∑ i ∈ range (k+1), s t i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl exactRow
  rw [sum_add_distrib] at hsum
  simp only [sum_const, smul_eq_mul, mul_one] at hsum
  have ind : (∑ t ∈ S, (if allClear k (s t) = true then 1 else 0 : ℕ)) =
      (S.filter (fun t => allClear k (s t) = true)).card := by simp
  rw [ind] at hsum
  omega

/-- The progression n=4(t+1)-1 at t=13 gives an actual two-prime collision. -/
theorem two_prime_row : lostPrimes 4 55 0 = {5,11}  := by
  have hf : (55 : ℕ).primeFactors = {5,11} := by
    rw [show (55:ℕ) = 5*11 by decide, Nat.primeFactors_mul (by decide) (by decide),
      (show Nat.Prime 5 by decide).primeFactors, (show Nat.Prime 11 by decide).primeFactors]
    decide
  simp only [lostPrimes, Nat.sub_zero, hf]
  decide

end Erdos396SquareCut

namespace Erdos396SquareCut

open Finset
open scoped BigOperators

theorem lost_card_le_two {B n i : ℕ} (hi : i < n) :
    (lostPrimes B n i).card ≤ 2 := by
  apply Erdos396RowOverlap.row_overlap_card_le_two (m := n-i) (n := n) (by omega)
    (Nat.sub_le _ _) _
  intro p hp
  obtain ⟨hf, _,hc,_⟩ := mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hf, Nat.dvd_of_mem_primeFactors hf, hc⟩

/-- All offsets in the given progression have a positive shifted value. -/
theorem offset_lt {k M t i : ℕ} (hM : k+1 < M) (hi : i ≤ k) :
    i < M * (t+1) - 1 := by
  have h := Nat.mul_le_mul_left M (show 1 ≤ t+1 by omega)
  simp only [Nat.mul_one] at h
  omega

/-- The surviving filtered set satisfies the full prime-divisibility clause. -/
theorem filtered_pays {k B M : ℕ} {S : Finset ℕ} (hB : 2*k+2 ≤ B) (hM : k+1 < M)
    (small : ∀ t ∈ S, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
      p ∣ M*(t+1)-1-i → p^3 ≤ 2*(M*(t+1)-1) → p ∣ (M*(t+1)-1).centralBinom) :
    ∀ t ∈ S.filter (fun t =>
        allClear k (fun i => (lostPrimes B (M*(t+1)-1) i).card) = true),
      ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p ∣ (M*(t+1)-1).centralBinom := by
  intro t ht p hp hBp i hik hd
  obtain ⟨htS, hall⟩ := mem_filter.mp ht
  by_cases hc : p^3 ≤ 2*(M*(t+1)-1)
  · exact small t htS p hp hBp i hik hd hc
  · by_contra hnot
    have hmem := (mem_lostPrimes (offset_lt hM hik) (by omega) hp hd hBp (by omega)).mpr hnot
    have hpos := card_pos.mpr ⟨p,hmem⟩
    have hz := (allClear_iff _ _).mp hall i (mem_range.mpr (by omega))
    omega

/-- The first-order loss estimate with the within-row pair credit, valid for
any supplied candidate S that pays the smaller primes. -/
theorem select_with_pair_credit {k B M T threshold : ℕ} {S : Finset ℕ}
    (hB : 2*k+2 ≤ B) (hM : k+1 < M) (hS : S ⊆ range T)
    (small : ∀ t ∈ S, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
      p ∣ M*(t+1)-1-i → p^3 ≤ 2*(M*(t+1)-1) → p ∣ (M*(t+1)-1).centralBinom)
    (budget : threshold + (∑ t ∈ S, ∑ i ∈ range (k+1),
        (lostPrimes B (M*(t+1)-1) i).card) <
      S.card + ∑ t ∈ S, ∑ i ∈ range (k+1), ((lostPrimes B (M*(t+1)-1) i).card).choose 2) :
    ∃ G : Finset ℕ, G ⊆ range T ∧ threshold < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M*(t+1)-1-i → p ∣ (M*(t+1)-1).centralBinom := by
  let s (t i : ℕ) := (lostPrimes B (M*(t+1)-1) i).card
  let G := S.filter (fun t => allClear k (s t) = true)
  have cap (t : ℕ) (_ : t ∈ S) (i : ℕ) (hi : i ∈ range (k+1)) : s t i ≤ 2 :=
    lost_card_le_two (offset_lt hM (by simpa using hi))
  have credit := pair_credit cap
  change threshold + (∑ t ∈ S, ∑ i ∈ range (k+1), s t i) <
    S.card + (∑ t ∈ S, ∑ i ∈ range (k+1), (s t i).choose 2) at budget
  refine ⟨G, (filter_subset _ _).trans hS, ?_, filtered_pays hB hM small⟩
  change _ < (S.filter (fun t => allClear k (s t) = true)).card
  omega

end Erdos396SquareCut

/- Finite cross-row correction from the first two incidence moments.
The only premise is a bound on each multiplicity; no prime distribution or
density assumption is used. The two-row case is an exact identity. -/

namespace Erdos396SquareCut
open Finset

theorem second_moment_pointwise {r D : ℕ} (h : r ≤ D) :
    D + 2 * r.choose 2 ≤ (if r = 0 then D else 0) + D * r := by
  have pair : 2 * r.choose 2 = r * (r - 1) := by
    simpa [Nat.factorial_two, Nat.mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose r 2).symm
  cases r with
  | zero => simp
  | succ s =>
      simp only [Nat.succ_ne_zero, if_false, zero_add, Nat.succ_sub_one] at pair ⊢
      nlinarith [Nat.mul_le_mul_left s h]

/-- The zero rows, total incidence, and pair incidence satisfy a sharp
finite second-moment inequality. Positivity of D is not needed. -/
theorem cross_row_second_moment {D : ℕ} (S : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ t ∈ S, r t ≤ D) :
    D * S.card + 2 * (∑ t ∈ S, (r t).choose 2) ≤
      D * (S.filter (fun t => r t = 0)).card + D * (∑ t ∈ S, r t) := by
  have zero_count : (∑ t ∈ S, if r t = 0 then D else 0) =
      D * (S.filter (fun t => r t = 0)).card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  have h := Finset.sum_le_sum (s := S) (fun t ht => second_moment_pointwise (hr t ht))
  simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, ← Finset.mul_sum, zero_count, Nat.mul_comm S.card D] using h

theorem two_row_pointwise {r : ℕ} (h : r ≤ 2) :
    2 + 2 * r.choose 2 = (if r = 0 then 2 else 0) + 2 * r := by
  interval_cases r <;> norm_num

/-- With at most two incidences per point, the pair correction is exact. -/
theorem cross_row_two_exact (S : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ t ∈ S, r t ≤ 2) :
    2 * S.card + 2 * (∑ t ∈ S, (r t).choose 2) =
      2 * (S.filter (fun t => r t = 0)).card + 2 * (∑ t ∈ S, r t) := by
  have zero_count : (∑ t ∈ S, if r t = 0 then 2 else 0) =
      2 * (S.filter (fun t => r t = 0)).card := by
    rw [← Finset.sum_filter]
    simp [Nat.mul_comm]
  have h := Finset.sum_congr rfl (fun t ht => two_row_pointwise (hr t ht))
  simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, ← Finset.mul_sum, zero_count, Nat.mul_comm S.card 2] using h

end Erdos396SquareCut

namespace Erdos396SquareCut

open Finset
open scoped BigOperators

/-- Number of shifted rows having a failure, and finite incidence sums over S. -/
def failedRows (k : ℕ) (s : ℕ → ℕ) : ℕ :=
  ((range (k+1)).filter fun i => s i ≠ 0).card

def kept (S : Finset ℕ) (k : ℕ) (s : ℕ → ℕ → ℕ) : Finset ℕ :=
  S.filter fun t => failedRows k (s t) = 0

def singles (S : Finset ℕ) (k : ℕ) (s : ℕ → ℕ → ℕ) : ℕ :=
  ∑ t ∈ S, ∑ i ∈ range (k+1), s t i

def withinPairs (S : Finset ℕ) (k : ℕ) (s : ℕ → ℕ → ℕ) : ℕ :=
  ∑ t ∈ S, ∑ i ∈ range (k+1), (s t i).choose 2

def crossPairs (S : Finset ℕ) (k : ℕ) (s : ℕ → ℕ → ℕ) : ℕ :=
  ∑ t ∈ S, (failedRows k (s t)).choose 2

theorem failedRows_le (k : ℕ) (s : ℕ → ℕ) : failedRows k s ≤ k+1 := by
  simpa [failedRows] using (card_le_card (filter_subset (fun i => s i ≠ 0) (range (k+1))))

theorem failedRows_zero (k : ℕ) (s : ℕ → ℕ) :
    failedRows k s = 0 ↔ allClear k s = true := by
  simp [failedRows, allClear_iff, filter_eq_empty_iff]

theorem kept_eq (S : Finset ℕ) (k : ℕ) (s : ℕ → ℕ → ℕ) :
    kept S k s = S.filter (fun t => allClear k (s t) = true) := by
  exact filter_congr fun t _ => failedRows_zero k (s t)

theorem total_incidence {S : Finset ℕ} {k : ℕ} {s : ℕ → ℕ → ℕ}
    (cap : ∀ t ∈ S, ∀ i ∈ range (k+1), s t i ≤ 2) :
    (∑ t ∈ S, failedRows k (s t)) + withinPairs S k s = singles S k s := by
  unfold withinPairs singles
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have count : failedRows k (s t) =
      ∑ i ∈ range (k+1), (if s t i = 0 then 0 else 1) := by
    calc
      _ = ∑ i ∈ range (k+1), (if s t i ≠ 0 then 1 else 0) := by exact (Finset.sum_boole (R := ℕ) (fun i => s t i ≠ 0) (range (k+1))).symm
      _ = _ := by simp only [ite_not]
  rw [count, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => row_indicator _ (cap t ht i hi)

/-- A second-order lower bound on the number of parameters paying every row.
It credits both kinds of overlap. All terms are natural numbers. -/
theorem two_level_credit {S : Finset ℕ} {k : ℕ} {s : ℕ → ℕ → ℕ}
    (cap : ∀ t ∈ S, ∀ i ∈ range (k+1), s t i ≤ 2) :
    (k+1)*S.card + (k+1)*withinPairs S k s + 2*crossPairs S k s ≤
      (k+1)*(kept S k s).card + (k+1)*singles S k s := by
  have h := cross_row_second_moment S (fun t => failedRows k (s t))
    (fun t _ => failedRows_le k (s t))
  have e := congrArg (fun x => (k+1)*x) (total_incidence cap)
  simp only [Nat.mul_add] at e
  unfold crossPairs kept
  omega

/-- With exactly two shifted rows the corrected count is exact. -/
theorem two_level_exact_two {S : Finset ℕ} {s : ℕ → ℕ → ℕ}
    (cap : ∀ t ∈ S, ∀ i ∈ range 2, s t i ≤ 2) :
    S.card + withinPairs S 1 s + crossPairs S 1 s =
      (kept S 1 s).card + singles S 1 s := by
  have h := cross_row_two_exact S (fun t => failedRows 1 (s t))
    (fun t _ => failedRows_le 1 (s t))
  have e := total_incidence (k := 1) cap
  unfold crossPairs kept
  omega

end Erdos396SquareCut

namespace Erdos396SquareCut

open Finset
open scoped BigOperators

def pays (k B M t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
    p ∣ M*(t+1)-1-i → p ∣ (M*(t+1)-1).centralBinom

def paysBelowCube (k B M t : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
    p ∣ M*(t+1)-1-i → p^3 ≤ 2*(M*(t+1)-1) → p ∣ (M*(t+1)-1).centralBinom

def counts (B M t i : ℕ) : ℕ := (lostPrimes B (M*(t+1)-1) i).card

noncomputable def good (S : Finset ℕ) (k B M : ℕ) : Finset ℕ := by
  classical exact S.filter fun t => pays k B M t

theorem counts_cap {k B M : ℕ} (hM : k+1 < M) (S : Finset ℕ) :
    ∀ t ∈ S, ∀ i ∈ range (k+1), counts B M t i ≤ 2 := by
  intro t _ i hi
  exact lost_card_le_two (offset_lt hM (by simpa using hi))

/-- On any set passing the smaller primes, the moment calculation counts exactly
the parameters paying all the primes in the original target. -/
theorem kept_eq_good {S : Finset ℕ} {k B M : ℕ} (hB : 2*k+2 ≤ B) (hM : k+1 < M)
    (hS : ∀ t ∈ S, paysBelowCube k B M t) :
    kept S k (counts B M) = good S k B M := by
  classical
  rw [kept_eq]
  ext t
  constructor
  · intro ht
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1, filtered_pays hB hM hS t ht⟩
  · intro ht
    obtain ⟨htS, hpays⟩ := mem_filter.mp ht
    refine mem_filter.mpr ⟨htS,(allClear_iff _ _).mpr ?_⟩
    intro i hi
    have hik : i ≤ k := by simpa using hi
    change (lostPrimes B (M*(t+1)-1) i).card = 0
    by_contra hn
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
    obtain ⟨hf,hBp,hcube,_⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors hf
    have hd := Nat.dvd_of_mem_primeFactors hf
    have fail := (mem_lostPrimes (offset_lt hM hik) (by omega) pr hd hBp hcube).mp hp
    exact fail (hpays p pr hBp i hik hd)

/-- A sufficient bound on counts of singles and pairs for the actual
strict threshold. The bound is exact for two rows. -/
theorem witness_of_moments {S : Finset ℕ} {k B M T : ℕ} (hB : 2*k+2 ≤ B)
    (hM : k+1 < M) (sub : S ⊆ range T) (small : ∀ t ∈ S, paysBelowCube k B M t)
    (budget :
      (k+1)*((k+1)*(T/B + Nat.sqrt (M*T)+1)) + (k+1)*singles S k (counts B M) <
      (k+1)*S.card + (k+1)*withinPairs S k (counts B M) + 2*crossPairs S k (counts B M)) :
    ∃ G : Finset ℕ, G ⊆ range T ∧ (k+1)*(T/B + Nat.sqrt (M*T)+1) < G.card ∧
      ∀ t ∈ G, pays k B M t := by
  classical
  have bound := two_level_credit (counts_cap (B := B) hM S)
  rw [kept_eq_good hB hM small] at bound
  have h := budget.trans_le bound
  have smaller := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right h)
  refine ⟨good S k B M, (filter_subset _ _).trans sub, smaller, fun t ht => (mem_filter.mp ht).2⟩

/-- Exact two-shift count in an arbitrary finite block of the progression. -/
theorem progression_two_exact {S : Finset ℕ} {B M : ℕ} (hB : 4 ≤ B) (hM : 2 < M)
    (small : ∀ t ∈ S, paysBelowCube 1 B M t) :
    S.card + withinPairs S 1 (counts B M) + crossPairs S 1 (counts B M) =
      (good S 1 B M).card + singles S 1 (counts B M) := by
  rw [← kept_eq_good (k := 1) hB hM small]
  exact two_level_exact_two (counts_cap (k := 1) hM S)

end Erdos396SquareCut

/- Exact finite three-row incidence accounting. -/

namespace Erdos396SquareCut
open Finset

theorem three_row_pointwise {r : ℕ} (hr : r ≤ 3) :
    1 + r.choose 2 = (if r = 0 then 1 else 0) + r + r.choose 3 := by
  interval_cases r <;> decide

theorem cross_row_three_exact (S : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ t ∈ S, r t ≤ 3) :
    S.card + (∑ t ∈ S, (r t).choose 2) =
      (S.filter (fun t => r t = 0)).card + (∑ t ∈ S, r t) +
        ∑ t ∈ S, (r t).choose 3 := by
  have zero_count : (∑ t ∈ S, if r t = 0 then 1 else 0) =
      (S.filter (fun t => r t = 0)).card := by simp
  have h := Finset.sum_congr rfl (fun t ht => three_row_pointwise (hr t ht))
  simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Nat.cast_id, mul_one, zero_count] using h

end Erdos396SquareCut

namespace Erdos396SquareCut

open Finset
open scoped BigOperators

def crossTriples (S : Finset ℕ) (k : ℕ) (s : ℕ → ℕ → ℕ) : ℕ :=
  ∑ t ∈ S, (failedRows k (s t)).choose 3

/-- Third-order Bonferroni for the exact number of failed rows.
Pascal's identity gives a nonnegative remainder for every row count. -/
theorem third_moment_pointwise (r : ℕ) :
    1 + r.choose 2 ≤ (if r = 0 then 1 else 0) + r + r.choose 3 := by
  cases r with
  | zero => decide
  | succ u =>
      simp only [Nat.succ_ne_zero, if_false, zero_add]
      rw [Nat.choose_succ_succ u 1, Nat.choose_succ_succ u 2, Nat.choose_one_right]
      change 1 + (u + u.choose 2) ≤ (u+1) + (u.choose 2 + u.choose 3)
      omega

theorem cross_row_third_moment (S : Finset ℕ) (r : ℕ → ℕ) :
    S.card + (∑ t ∈ S, (r t).choose 2) ≤
      (S.filter (fun t => r t = 0)).card + (∑ t ∈ S, r t) +
        ∑ t ∈ S, (r t).choose 3 := by
  have zero_count : (∑ t ∈ S, if r t = 0 then 1 else 0) =
      (S.filter (fun t => r t = 0)).card := by simp
  have h := sum_le_sum (s := S) (fun t _ => third_moment_pointwise (r t))
  simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, zero_count] using h

/-- Counts of singles, within-row pairs and cross-row pairs and triples
give a lower bound for the full prime condition at any window length. -/
theorem progression_third_bound {S : Finset ℕ} {k B M : ℕ} (hB : 2*k+2 ≤ B)
    (hM : k+1 < M) (small : ∀ t ∈ S, paysBelowCube k B M t) :
    S.card + withinPairs S k (counts B M) + crossPairs S k (counts B M) ≤
      (good S k B M).card + singles S k (counts B M) + crossTriples S k (counts B M) := by
  rw [← kept_eq_good hB hM small]
  have h := cross_row_third_moment S (fun t => failedRows k (counts B M t))
  have e := total_incidence (counts_cap (B := B) hM S)
  unfold crossPairs crossTriples kept
  omega

/-- An exact formula for three shifted rows in any finite candidate set. -/
theorem progression_three_exact {S : Finset ℕ} {B M : ℕ} (hB : 6 ≤ B) (hM : 3 < M)
    (small : ∀ t ∈ S, paysBelowCube 2 B M t) :
    S.card + withinPairs S 2 (counts B M) + crossPairs S 2 (counts B M) =
      (good S 2 B M).card + singles S 2 (counts B M) + crossTriples S 2 (counts B M) := by
  rw [← kept_eq_good (k := 2) hB hM small]
  have h := cross_row_three_exact S (fun t => failedRows 2 (counts B M t))
    (fun t _ => failedRows_le 2 (counts B M t))
  have e := total_incidence (counts_cap (k := 2) (B := B) hM S)
  unfold crossPairs crossTriples kept
  omega

/-- A sufficient finite certificate for the threshold in the registered branch. -/
theorem witness_of_third_moment {S : Finset ℕ} {k B M T : ℕ} (hB : 2*k+2 ≤ B)
    (hM : k+1 < M) (sub : S ⊆ range T) (small : ∀ t ∈ S, paysBelowCube k B M t)
    (budget : (k+1)*(T/B + Nat.sqrt (M*T)+1) + singles S k (counts B M) +
      crossTriples S k (counts B M) < S.card + withinPairs S k (counts B M) +
      crossPairs S k (counts B M)) :
    ∃ G : Finset ℕ, G ⊆ range T ∧ (k+1)*(T/B + Nat.sqrt (M*T)+1) < G.card ∧
      ∀ t ∈ G, pays k B M t := by
  classical
  have h := budget.trans_le (progression_third_bound hB hM small)
  exact ⟨good S k B M, (filter_subset _ _).trans sub, by omega, fun t ht => (mem_filter.mp ht).2⟩

end Erdos396SquareCut

/- A row has at most one lost prime below the first doubled square band. -/

namespace Erdos396SquareCut
open Finset

theorem low_band_lostPrimes_card_le_one_of_sub {B n i : ℕ} (hi : i < n)
    (hsmall : 2 * i ≤ B) (hband : n - i < 2 * B ^ 2) :
    (lostPrimes B n i).card ≤ 1 := by
  by_contra hc
  obtain ⟨p, q, hp, hq, hne⟩ := Finset.one_lt_card_iff.mp (by omega :
    1 < (lostPrimes B n i).card)
  wlog hpq : p < q generalizing p q
  · exact this q p hq hp hne.symm (by omega)
  have pp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  have qp := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).1
  have pd := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
  have qd := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1).2.1
  have bp := (Finset.mem_filter.mp hp).2.1
  have bq := (Finset.mem_filter.mp hq).2.1
  have qlost := (Finset.mem_filter.mp hq).2.2.2
  have dpq : p * q ∣ n - i := pp.dvd_mul_of_dvd_ne hne qp pd qd
  have hp0 := pp.pos
  have hq0 := qp.pos
  have hprod : n - i < 2 * (p * q) := by nlinarith
  obtain ⟨v, hv⟩ := dpq
  have hvpos : 0 < v := by
    by_contra h
    have : v = 0 := by omega
    simp [this] at hv
    omega
  have hvone : v = 1 := by
    by_contra h
    have : 2 ≤ v := by omega
    have := Nat.mul_le_mul_left (p * q) this
    omega
  have hn : n = p * q + i := by simpa [hvone] using Nat.sub_add_cancel hi.le |>.symm.trans (by simp [hv, hvone])
  have hrow : p * q < 2 * B ^ 2 := by simpa [hv, hvone] using hband
  have hq2p : q < 2 * p := by nlinarith
  have hlo : q ^ 2 ≤ 2 * n := by nlinarith
  have hhi : 2 * n < 2 * q ^ 2 := by nlinarith
  have quotient : 2 * n / q ^ 2 = 1 := by
    apply Nat.div_eq_of_lt_le
    · simpa using hlo
    · simpa using hhi
  simp [quotient] at qlost

theorem low_band_lostPrimes_card_le_one {B n i : ℕ} (hi : i < n)
    (hsmall : 2 * i ≤ B) (hband : n < 2 * B ^ 2) :
    (lostPrimes B n i).card ≤ 1 :=
  low_band_lostPrimes_card_le_one_of_sub hi hsmall (by omega)

end Erdos396SquareCut

/- Equivalence of the finite count criterion and the registered progression problem. -/

namespace Erdos396SquareCut

open Finset
open scoped BigOperators

/-- Below the doubled-square cutoff all within-row pair credits vanish. -/
theorem withinPairs_zero_of_low_band {k B M : ℕ} {S : Finset ℕ}
    (hB : 2*k+2 ≤ B) (hM : k+1 < M) (band : ∀ t ∈ S, M*(t+1)-1 < 2*B^2) :
    withinPairs S k (counts B M) = 0 := by
  apply sum_eq_zero
  intro t ht
  apply sum_eq_zero
  intro i hi
  have hik : i ≤ k := by simpa using hi
  exact Nat.choose_eq_zero_of_lt (show counts B M t i < 2 from
    Nat.lt_succ_of_le (low_band_lostPrimes_card_le_one (offset_lt hM hik) (by omega) (band t ht)))

/-- A finite count criterion quantified in the order of the registered problem.
The candidate set S may contain parameters that fail at a large prime. -/
def momentCriterion : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2*k+2 ≤ B ∧ ∀ M : ℕ, k+1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ S : Finset ℕ, S ⊆ range T ∧ (∀ t ∈ S, paysBelowCube k B M t) ∧
      (k+1)*(T/B + Nat.sqrt (M*T)+1) + singles S k (counts B M) +
        crossTriples S k (counts B M) <
          S.card + withinPairs S k (counts B M) + crossPairs S k (counts B M)

theorem registered_of_momentCriterion (h : momentCriterion) :
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1.H2 := by
  intro k
  obtain ⟨B,hB,work⟩ := h k
  refine ⟨B,hB,?_⟩
  intro M hM smooth
  obtain ⟨T,S,sub,small,score⟩ := work M hM smooth
  exact ⟨T,witness_of_third_moment hB hM sub small score⟩

/-- The selectable-set criterion is equivalent to the original existence
statement. For necessity take S to be the successful set itself. -/
theorem momentCriterion_iff_registered : momentCriterion ↔
    OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1.H2 := by
  classical
  refine ⟨registered_of_momentCriterion,?_⟩
  intro h k
  obtain ⟨B,hB,work⟩ := h k
  refine ⟨B,hB,?_⟩
  intro M hM smooth
  obtain ⟨T,G,sub,card,full⟩ := work M hM smooth
  have small : ∀ t ∈ G, paysBelowCube k B M t :=
    fun t ht p hp hb i hi hd _ => full t ht p hp hb i hi hd
  have clean (t : ℕ) (ht : t ∈ G) : failedRows k (counts B M t) = 0 := by
    have hm : t ∈ good G k B M := mem_filter.mpr ⟨ht,full t ht⟩
    rw [← kept_eq_good hB hM small] at hm
    exact (mem_filter.mp hm).2
  have zeroAt (t : ℕ) (ht : t ∈ G) (i : ℕ) (hi : i ∈ range (k+1)) :
      counts B M t i = 0 := (allClear_iff _ _).mp ((failedRows_zero _ _).mp (clean t ht)) i hi
  have zs : singles G k (counts B M) = 0 :=
    sum_eq_zero fun t ht => sum_eq_zero fun i hi => zeroAt t ht i hi
  have zt : crossTriples G k (counts B M) = 0 := by
    apply sum_eq_zero
    intro t ht
    simp [clean t ht]
  exact ⟨T,G,sub,small,by omega⟩

end Erdos396SquareCut

/- Explicit finite progression witness with kernel-checked factor lists. -/

namespace Erdos396SquareCut
namespace ConcreteWindow

/-- Every displayed factor is either small or a prime that passes the
square-cut carry test. Primality is required only in the second case. -/
def factorOK (n B q : ℕ) : Prop :=
  0 < q ∧ (q ≤ B ∨ q.Prime ∧ 2*n < q^3 ∧ (2*n/q^2)%2 = 1)

instance (n B q : ℕ) : Decidable (factorOK n B q) :=
  inferInstanceAs (Decidable (0 < q ∧ (q ≤ B ∨ q.Prime ∧
    2*n < q^3 ∧ (2*n/q^2)%2 = 1)))

/-- A reusable factor-list checker for one shifted row. -/
theorem pays_of_factors {n i B : ℕ} (hi : i ≤ n) (hsmall : 2*i ≤ B)
    (F : List ℕ) (hprod : F.prod = n-i)
    (hf : ∀ q ∈ F, factorOK n B q) :
    ∀ p, p.Prime → B < p → p ∣ n-i → p ∣ n.centralBinom := by
  intro p hp hBp hd
  rw [← hprod] at hd
  obtain ⟨q, hqF, hpq⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain ⟨hqpos, hq⟩ := hf q hqF
  rcases hq with hqsmall | ⟨hqprime, hcube, hcarry⟩
  · have := Nat.le_of_dvd hqpos hpq
    omega
  · have heq : p = q := (Nat.dvd_prime_two_le hqprime hp.two_le).mp hpq
    subst q
    exact (dvd_iff_odd_square_quotient hp hi (by omega)
      (hprod ▸ hd) hcube).mpr hcarry

def rows : List (ℕ × List ℕ × List ℕ) := [
  (0, [2, 2], [3]),
  (1, [3, 3], [2, 2, 2]),
  (2, [2, 7], [13]),
  (3, [19], [2, 3, 3]),
  (4, [2, 2, 2, 3], [23]),
  (5, [29], [2, 2, 7]),
  (6, [2, 17], [3, 11]),
  (7, [3, 13], [2, 19]),
  (8, [2, 2, 11], [43]),
  (9, [7, 7], [2, 2, 2, 2, 3]),
  (10, [2, 3, 3, 3], [53]),
  (11, [59], [2, 29]),
  (12, [2, 2, 2, 2, 2, 2], [3, 3, 7]),
  (13, [3, 23], [2, 2, 17]),
  (14, [2, 37], [73]),
  (15, [79], [2, 3, 13]),
  (16, [2, 2, 3, 7], [83]),
  (17, [89], [2, 2, 2, 11]),
  (18, [2, 47], [3, 31]),
  (19, [3, 3, 11], [2, 7, 7]),
  (23, [7, 17], [2, 59]),
  (24, [2, 2, 31], [3, 41]),
  (25, [3, 43], [2, 2, 2, 2, 2, 2, 2]),
  (26, [2, 67], [7, 19]),
  (28, [2, 2, 2, 2, 3, 3], [11, 13]),
  (30, [2, 7, 11], [3, 3, 17]),
  (31, [3, 53], [2, 79]),
  (33, [13, 13], [2, 2, 2, 3, 7]),
  (36, [2, 2, 2, 23], [3, 61]),
  (37, [3, 3, 3, 7], [2, 2, 47]),
  (40, [2, 2, 3, 17], [7, 29]),
  (41, [11, 19], [2, 2, 2, 2, 13]),
  (48, [2, 2, 61], [3, 3, 3, 3, 3]),
  (49, [3, 83], [2, 2, 2, 31]),
  (51, [7, 37], [2, 3, 43]),
  (57, [17, 17], [2, 2, 2, 2, 2, 3, 3]),
  (63, [11, 29], [2, 3, 53]),
  (64, [2, 2, 3, 3, 3, 3], [17, 19]),
  (65, [7, 47], [2, 2, 2, 41]),
  (68, [2, 2, 2, 43], [7, 7, 7]),
  (72, [2, 2, 7, 13], [3, 11, 11]),
  (73, [3, 3, 41], [2, 2, 2, 2, 23]),
  (82, [2, 3, 3, 23], [7, 59]),
  (84, [2, 2, 2, 53], [3, 3, 47]),
  (93, [7, 67], [2, 2, 3, 3, 13]),
  (94, [2, 3, 79], [11, 43]),
  (96, [2, 2, 11, 11], [3, 7, 23]),
  (98, [2, 13, 19], [17, 29]),
  (105, [23, 23], [2, 2, 2, 2, 3, 11]),
  (106, [2, 3, 89], [13, 41]),
  (111, [13, 43], [2, 3, 3, 31]),
  (116, [2, 2, 2, 73], [11, 53]),
  (117, [19, 31], [2, 2, 3, 7, 7]),
  (121, [3, 7, 29], [2, 2, 2, 2, 2, 19]),
  (124, [2, 2, 2, 2, 3, 13], [7, 89]),
  (127, [3, 3, 71], [2, 11, 29]),
  (129, [11, 59], [2, 2, 2, 3, 3, 3, 3]),
  (132, [2, 2, 2, 83], [3, 13, 17]),
  (137, [13, 53], [2, 2, 2, 2, 43]),
  (140, [2, 2, 2, 2, 2, 2, 11], [19, 37]),
  (142, [2, 3, 7, 17], [23, 31]),
  (145, [3, 3, 3, 3, 3, 3], [2, 2, 2, 7, 13]),
  (156, [2, 2, 2, 2, 7, 7], [3, 3, 3, 29]),
  (159, [17, 47], [2, 3, 7, 19]),
  (160, [2, 2, 3, 67], [11, 73]),
  (173, [11, 79], [2, 2, 7, 31]),
  (174, [2, 19, 23], [3, 3, 97]),
  (184, [2, 2, 3, 7, 11], [13, 71]),
  (188, [2, 2, 2, 2, 59], [23, 41]),
  (189, [13, 73], [2, 2, 3, 79]),
  (193, [3, 17, 19], [2, 2, 2, 11, 11]),
  (197, [23, 43], [2, 2, 13, 19]),
  (204, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 11, 31]),
  (210, [2, 17, 31], [3, 3, 3, 3, 13]),
  (215, [13, 83], [2, 7, 7, 11]),
  (217, [3, 3, 11, 11], [2, 2, 2, 2, 2, 2, 17]),
  (236, [2, 2, 2, 2, 2, 37], [7, 13, 13]),
  (237, [29, 41], [2, 2, 3, 3, 3, 11]),
  (243, [23, 53], [2, 3, 7, 29]),
  (254, [2, 7, 7, 13], [19, 67]),
  (266, [2, 23, 29], [31, 43]),
  (268, [2, 2, 2, 2, 2, 2, 3, 7], [17, 79]),
  (272, [2, 2, 11, 31], [29, 47]),
  (273, [37, 37], [2, 2, 2, 3, 3, 19]),
  (280, [2, 2, 3, 3, 3, 13], [23, 61]),
  (288, [2, 2, 19, 19], [3, 13, 37]),
  (292, [2, 2, 2, 3, 61], [7, 11, 19]),
  (303, [7, 7, 31], [2, 3, 11, 23]),
  (306, [2, 13, 59], [3, 7, 73]),
  (319, [3, 13, 41], [2, 17, 47]),
  (326, [2, 19, 43], [23, 71]),
  (345, [7, 13, 19], [2, 2, 2, 2, 2, 2, 3, 3, 3]),
  (347, [37, 47], [2, 11, 79]),
  (349, [3, 11, 53], [2, 2, 19, 23]),
  (352, [2, 2, 3, 3, 7, 7], [41, 43]),
  (353, [29, 61], [2, 2, 2, 13, 17]),
  (369, [43, 43], [2, 2, 2, 3, 7, 11]),
  (381, [23, 83], [2, 2, 3, 3, 53]),
  (388, [2, 2, 2, 3, 3, 3, 3, 3], [29, 67]),
  (397, [3, 3, 13, 17], [2, 2, 7, 71]),
  (402, [2, 19, 53], [3, 11, 61]),
  (404, [2, 2, 2, 11, 23], [7, 17, 17]),
  (411, [29, 71], [2, 3, 7, 7, 7]),
  (421, [3, 19, 37], [2, 2, 17, 31]),
  (426, [2, 11, 97], [3, 3, 3, 79]),
  (436, [2, 2, 2, 3, 7, 13], [37, 59]),
  (441, [47, 47], [2, 2, 2, 2, 2, 3, 23]),
  (455, [43, 53], [2, 17, 67]),
  (460, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3], [7, 7, 47]),
  (475, [3, 13, 61], [2, 29, 41]),
  (481, [3, 11, 73], [2, 2, 2, 7, 43]),
  (483, [41, 59], [2, 3, 13, 31]),
  (489, [31, 79], [2, 2, 2, 2, 3, 3, 17]),
  (495, [37, 67], [2, 3, 7, 59]),
  (514, [2, 3, 3, 11, 13], [31, 83]),
  (516, [2, 2, 2, 17, 19], [3, 3, 7, 41]),
  (523, [3, 3, 3, 97], [2, 7, 11, 17]),
  (524, [2, 2, 2, 2, 2, 2, 41], [43, 61]),
  (540, [2, 2, 2, 2, 13, 13], [3, 17, 53]),
  (547, [3, 11, 83], [2, 37, 37]),
  (554, [2, 19, 73], [47, 59]),
  (556, [2, 2, 2, 2, 2, 3, 29], [11, 11, 23]),
  (561, [53, 53], [2, 2, 2, 3, 3, 3, 13]),
  (562, [2, 3, 7, 67], [29, 97]),
  (569, [7, 11, 37], [2, 2, 2, 2, 2, 89]),
  (584, [2, 2, 17, 43], [37, 79]),
  (597, [7, 7, 61], [2, 2, 3, 3, 83]),
  (601, [3, 17, 59], [2, 2, 2, 2, 2, 2, 47]),
  (613, [3, 3, 11, 31], [2, 2, 13, 59]),
  (646, [2, 3, 7, 7, 11], [53, 61]),
  (649, [3, 3, 19, 19], [2, 2, 2, 2, 7, 29]),
  (658, [2, 3, 3, 3, 61], [37, 89]),
  (672, [2, 2, 29, 29], [3, 19, 59]),
  (680, [2, 2, 23, 37], [41, 83]),
  (695, [7, 7, 71], [2, 37, 47]),
  (696, [2, 2, 13, 67], [3, 3, 3, 3, 43]),
  (717, [37, 97], [2, 2, 3, 13, 23]),
  (723, [7, 11, 47], [2, 3, 3, 3, 67]),
  (729, [41, 89], [2, 2, 2, 2, 2, 2, 3, 19]),
  (744, [2, 2, 7, 7, 19], [3, 17, 73]),
  (754, [2, 3, 17, 37], [7, 7, 7, 11]),
  (756, [2, 2, 2, 11, 43], [3, 13, 97]),
  (763, [3, 19, 67], [2, 23, 83]),
  (768, [2, 2, 31, 31], [3, 3, 7, 61]),
  (793, [3, 3, 3, 3, 7, 7], [2, 2, 2, 2, 2, 2, 2, 31]),
  (805, [3, 17, 79], [2, 2, 19, 53]),
  (817, [3, 29, 47], [2, 2, 2, 7, 73]),
  (846, [2, 29, 73], [3, 17, 83]),
  (852, [2, 2, 2, 13, 41], [3, 7, 7, 29]),
  (897, [67, 67], [2, 2, 2, 3, 11, 17]),
  (908, [2, 2, 2, 2, 2, 2, 71], [7, 11, 59]),
  (911, [47, 97], [2, 43, 53]),
  (919, [3, 3, 7, 73], [2, 11, 11, 19]),
  (924, [2, 2, 2, 2, 17, 17], [3, 23, 67]),
  (954, [2, 7, 11, 31], [3, 37, 43]),
  (963, [61, 79], [2, 3, 11, 73]),
  (964, [2, 2, 2, 3, 3, 67], [7, 13, 53]),
  (979, [3, 23, 71], [2, 31, 79]),
  (982, [2, 3, 3, 3, 7, 13], [17, 17, 17]),
  (985, [3, 31, 53], [2, 2, 2, 2, 2, 2, 7, 11]),
  (991, [3, 3, 19, 29], [2, 37, 67]),
  (1008, [2, 2, 13, 97], [3, 41, 41]),
  (1014, [2, 43, 59], [3, 19, 89]),
  (1016, [2, 2, 31, 41], [13, 17, 23]),
  (1020, [2, 2, 2, 2, 11, 29], [3, 3, 3, 3, 3, 3, 7]),
  (1036, [2, 2, 2, 2, 2, 2, 3, 3, 3, 3], [71, 73]),
  (1047, [13, 13, 31], [2, 3, 3, 3, 97]),
  (1065, [73, 73], [2, 2, 2, 2, 3, 3, 37]),
  (1073, [7, 13, 59], [2, 2, 2, 11, 61]),
  (1085, [61, 89], [2, 2, 23, 59]),
  (1090, [2, 3, 3, 3, 101], [7, 19, 41])
]

def rowOK (c : ℕ × List ℕ × List ℕ) : Prop :=
  c.1 < 1091 ∧
  c.2.1.prod = 5*(c.1+1)-1 ∧ c.2.2.prod = 5*(c.1+1)-1-1 ∧
  (∀ q ∈ c.2.1, factorOK (5*(c.1+1)-1) 99 q) ∧
  (∀ q ∈ c.2.2, factorOK (5*(c.1+1)-1) 99 q)

instance (c : ℕ × List ℕ × List ℕ) : Decidable (rowOK c) :=
  inferInstanceAs (Decidable (c.1 < 1091 ∧
    c.2.1.prod = 5*(c.1+1)-1 ∧ c.2.2.prod = 5*(c.1+1)-1-1 ∧
    (∀ q ∈ c.2.1, factorOK (5*(c.1+1)-1) 99 q) ∧
    (∀ q ∈ c.2.2, factorOK (5*(c.1+1)-1) 99 q)))

theorem rows_valid : ∀ c ∈ rows, rowOK c := by decide +kernel

def parameters : Finset ℕ := (rows.map Prod.fst).toFinset

theorem parameters_card : parameters.card = 171 := by decide +kernel

theorem parameters_pays : ∀ t ∈ parameters, ∀ p, p.Prime → 99 < p →
    ∀ i ≤ 1, p ∣ 5*(t+1)-1-i → p ∣ (5*(t+1)-1).centralBinom := by
  intro t ht p hp hBp i hi hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨_, h0, h1, f0, f1⟩ := rows_valid c hc
  interval_cases i
  · exact pays_of_factors (by omega) (by decide) c.2.1 (by simpa using h0)
      f0 p hp hBp hd
  · exact pays_of_factors (by omega) (by decide) c.2.2 h1 f1 p hp hBp hd

/-- A verified lower bound of 171 good parameters in the required finite
window. -/
theorem concrete_window :
    ∃ G : Finset ℕ, G ⊆ Finset.range 1091 ∧
      2*(1091/99 + Nat.sqrt (5*1091)+1) < G.card ∧
      ∀ t ∈ G, ∀ p, p.Prime → 99 < p → ∀ i ≤ 1,
        p ∣ 5*(t+1)-1-i → p ∣ (5*(t+1)-1).centralBinom := by
  refine ⟨parameters, ?_, ?_, parameters_pays⟩
  · intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact Finset.mem_range.mpr (rows_valid c hc).1
  · rw [parameters_card]
    decide +kernel

/-- The exhibited set includes a row using an actual prime above B. -/
theorem active_row : 1090 ∈ parameters ∧ 99 < 101 ∧
    Nat.Prime 101 ∧ 101 ∣ 5*(1090+1)-1 ∧
    101 ∣ (5*(1090+1)-1).centralBinom := by
  have ht : 1090 ∈ parameters := by decide +kernel
  have hp : Nat.Prime 101 := by decide +kernel
  have hd : 101 ∣ 5*(1090+1)-1 := by decide +kernel
  exact ⟨ht, by decide, hp, hd,
    parameters_pays 1090 ht 101 hp (by decide) 0 (by decide) (by decide)⟩

end ConcreteWindow
end Erdos396SquareCut

/- Linear chain certificates imply the exact cardinality of a finite list. -/

namespace Erdos396SquareCut

theorem increasing_toFinset_card (L : List ℕ) (hL : L.IsChain (· < ·)) :
    L.toFinset.card = L.length := by
  exact List.toFinset_card_of_nodup hL.sortedLT.nodup

end Erdos396SquareCut

/- Explicit finite progression witness with kernel-checked factor lists. -/

namespace Erdos396SquareCut
namespace ConcreteThree
open ConcreteWindow

abbrev Row := ℕ × List ℕ × List ℕ × List ℕ

def rowOK (c : Row) : Prop :=
  c.1 < 31041 ∧
  c.2.1.prod = 9*(c.1+1)-1 ∧
  c.2.2.1.prod = 9*(c.1+1)-1-1 ∧
  c.2.2.2.prod = 9*(c.1+1)-1-2 ∧
  (∀ q ∈ c.2.1, factorOK (9*(c.1+1)-1) 728 q) ∧
  (∀ q ∈ c.2.2.1, factorOK (9*(c.1+1)-1) 728 q) ∧
  (∀ q ∈ c.2.2.2, factorOK (9*(c.1+1)-1) 728 q)

instance (c : Row) : Decidable (rowOK c) :=
  inferInstanceAs (Decidable (c.1 < 31041 ∧
    c.2.1.prod = 9*(c.1+1)-1 ∧
    c.2.2.1.prod = 9*(c.1+1)-1-1 ∧
    c.2.2.2.prod = 9*(c.1+1)-1-2 ∧
    (∀ q ∈ c.2.1, factorOK (9*(c.1+1)-1) 728 q) ∧
    (∀ q ∈ c.2.2.1, factorOK (9*(c.1+1)-1) 728 q) ∧
    (∀ q ∈ c.2.2.2, factorOK (9*(c.1+1)-1) 728 q)))

def page0 : List Row := [
  (0, [2, 2, 2], [7], [2, 3]),
  (1, [17], [2, 2, 2, 2], [3, 5]),
  (2, [2, 13], [5, 5], [2, 2, 2, 3]),
  (3, [5, 7], [2, 17], [3, 11]),
  (4, [2, 2, 11], [43], [2, 3, 7]),
  (5, [53], [2, 2, 13], [3, 17]),
  (6, [2, 31], [61], [2, 2, 3, 5]),
  (7, [71], [2, 5, 7], [3, 23]),
  (8, [2, 2, 2, 2, 5], [79], [2, 3, 13]),
  (9, [89], [2, 2, 2, 11], [3, 29]),
  (10, [2, 7, 7], [97], [2, 2, 2, 2, 2, 3]),
  (11, [107], [2, 53], [3, 5, 7]),
  (12, [2, 2, 29], [5, 23], [2, 3, 19]),
  (13, [5, 5, 5], [2, 2, 31], [3, 41]),
  (14, [2, 67], [7, 19], [2, 2, 3, 11]),
  (15, [11, 13], [2, 71], [3, 47]),
  (16, [2, 2, 2, 19], [151], [2, 3, 5, 5]),
  (17, [7, 23], [2, 2, 2, 2, 2, 5], [3, 53]),
  (18, [2, 5, 17], [13, 13], [2, 2, 2, 3, 7]),
  (19, [179], [2, 89], [3, 59]),
  (20, [2, 2, 47], [11, 17], [2, 3, 31]),
  (21, [197], [2, 2, 7, 7], [3, 5, 13]),
  (22, [2, 103], [5, 41], [2, 2, 3, 17]),
  (23, [5, 43], [2, 107], [3, 71]),
  (24, [2, 2, 2, 2, 2, 7], [223], [2, 3, 37]),
  (25, [233], [2, 2, 2, 29], [3, 7, 11]),
  (26, [2, 11, 11], [241], [2, 2, 2, 2, 3, 5]),
  (27, [251], [2, 5, 5, 5], [3, 83]),
  (28, [2, 2, 5, 13], [7, 37], [2, 3, 43]),
  (29, [269], [2, 2, 67], [3, 89]),
  (30, [2, 139], [277], [2, 2, 3, 23]),
  (31, [7, 41], [2, 11, 13], [3, 5, 19]),
  (32, [2, 2, 2, 37], [5, 59], [2, 3, 7, 7]),
  (33, [5, 61], [2, 2, 2, 2, 19], [3, 101]),
  (34, [2, 157], [313], [2, 2, 2, 3, 13]),
  (35, [17, 19], [2, 7, 23], [3, 107]),
  (36, [2, 2, 83], [331], [2, 3, 5, 11]),
  (37, [11, 31], [2, 2, 5, 17], [3, 113]),
  (38, [2, 5, 5, 7], [349], [2, 2, 3, 29]),
  (39, [359], [2, 179], [3, 7, 17]),
  (40, [2, 2, 2, 2, 23], [367], [2, 3, 61]),
  (41, [13, 29], [2, 2, 2, 47], [3, 5, 5, 5]),
  (42, [2, 193], [5, 7, 11], [2, 2, 2, 2, 2, 2, 2, 3]),
  (43, [5, 79], [2, 197], [3, 131]),
  (44, [2, 2, 101], [13, 31], [2, 3, 67]),
  (45, [7, 59], [2, 2, 103], [3, 137]),
  (46, [2, 211], [421], [2, 2, 3, 5, 7]),
  (47, [431], [2, 5, 43], [3, 11, 13])
]

theorem page0_valid : ∀ c ∈ page0, rowOK c := by decide +kernel

def page1 : List Row := [
  (48, [2, 2, 2, 5, 11], [439], [2, 3, 73]),
  (49, [449], [2, 2, 2, 2, 2, 2, 7], [3, 149]),
  (50, [2, 229], [457], [2, 2, 2, 3, 19]),
  (51, [467], [2, 233], [3, 5, 31]),
  (52, [2, 2, 7, 17], [5, 5, 19], [2, 3, 79]),
  (53, [5, 97], [2, 2, 11, 11], [3, 7, 23]),
  (54, [2, 13, 19], [17, 29], [2, 2, 3, 41]),
  (55, [503], [2, 251], [3, 167]),
  (56, [2, 2, 2, 2, 2, 2, 2, 2, 2], [7, 73], [2, 3, 5, 17]),
  (57, [521], [2, 2, 2, 5, 13], [3, 173]),
  (58, [2, 5, 53], [23, 23], [2, 2, 2, 2, 3, 11]),
  (59, [7, 7, 11], [2, 269], [3, 179]),
  (60, [2, 2, 137], [547], [2, 3, 7, 13]),
  (61, [557], [2, 2, 139], [3, 5, 37]),
  (62, [2, 283], [5, 113], [2, 2, 3, 47]),
  (63, [5, 5, 23], [2, 7, 41], [3, 191]),
  (64, [2, 2, 2, 73], [11, 53], [2, 3, 97]),
  (65, [593], [2, 2, 2, 2, 37], [3, 197]),
  (66, [2, 7, 43], [601], [2, 2, 2, 3, 5, 5]),
  (67, [13, 47], [2, 5, 61], [3, 7, 29]),
  (68, [2, 2, 5, 31], [619], [2, 3, 103]),
  (69, [17, 37], [2, 2, 157], [3, 11, 19]),
  (70, [2, 11, 29], [7, 7, 13], [2, 2, 3, 53]),
  (71, [647], [2, 17, 19], [3, 5, 43]),
  (72, [2, 2, 2, 2, 41], [5, 131], [2, 3, 109]),
  (73, [5, 7, 19], [2, 2, 2, 83], [3, 13, 17]),
  (74, [2, 337], [673], [2, 2, 2, 2, 2, 3, 7]),
  (75, [683], [2, 11, 31], [3, 227]),
  (76, [2, 2, 173], [691], [2, 3, 5, 23]),
  (77, [701], [2, 2, 5, 5, 7], [3, 233]),
  (78, [2, 5, 71], [709], [2, 2, 3, 59]),
  (79, [719], [2, 359], [3, 239]),
  (80, [2, 2, 2, 7, 13], [727], [2, 3, 11, 11]),
  (81, [11, 67], [2, 2, 2, 2, 2, 23], [3, 5, 7, 7]),
  (82, [2, 373], [5, 149], [2, 2, 2, 3, 31]),
  (83, [5, 151], [2, 13, 29], [3, 251]),
  (84, [2, 2, 191], [7, 109], [2, 3, 127]),
  (86, [2, 17, 23], [11, 71], [2, 2, 3, 5, 13]),
  (87, [7, 113], [2, 5, 79], [3, 263]),
  (88, [2, 2, 2, 2, 2, 5, 5], [17, 47], [2, 3, 7, 19]),
  (90, [2, 409], [19, 43], [2, 2, 2, 2, 3, 17]),
  (92, [2, 2, 11, 19], [5, 167], [2, 3, 139]),
  (93, [5, 13, 13], [2, 2, 211], [3, 281]),
  (96, [2, 2, 2, 109], [13, 67], [2, 3, 5, 29]),
  (98, [2, 5, 89], [7, 127], [2, 2, 2, 3, 37]),
  (99, [29, 31], [2, 449], [3, 13, 23]),
  (101, [7, 131], [2, 2, 229], [3, 5, 61]),
  (102, [2, 463], [5, 5, 37], [2, 2, 3, 7, 11])
]

theorem page1_valid : ∀ c ∈ page1, rowOK c := by decide +kernel

def page2 : List Row := [
  (103, [5, 11, 17], [2, 467], [3, 311]),
  (104, [2, 2, 2, 2, 59], [23, 41], [2, 3, 157]),
  (106, [2, 13, 37], [31, 31], [2, 2, 2, 2, 2, 2, 3, 5]),
  (108, [2, 2, 5, 7, 7], [11, 89], [2, 3, 163]),
  (109, [23, 43], [2, 2, 13, 19], [3, 7, 47]),
  (111, [19, 53], [2, 503], [3, 5, 67]),
  (112, [2, 2, 2, 127], [5, 7, 29], [2, 3, 13, 13]),
  (113, [5, 5, 41], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [3, 11, 31]),
  (115, [7, 149], [2, 521], [3, 347]),
  (119, [13, 83], [2, 7, 7, 11], [3, 359]),
  (122, [2, 7, 79], [5, 13, 17], [2, 2, 2, 2, 3, 23]),
  (123, [5, 223], [2, 557], [3, 7, 53]),
  (125, [11, 103], [2, 2, 283], [3, 13, 29]),
  (126, [2, 571], [7, 163], [2, 2, 3, 5, 19]),
  (128, [2, 2, 2, 5, 29], [19, 61], [2, 3, 193]),
  (129, [7, 167], [2, 2, 2, 2, 73], [3, 389]),
  (130, [2, 19, 31], [11, 107], [2, 2, 2, 3, 7, 7]),
  (132, [2, 2, 13, 23], [5, 239], [2, 3, 199]),
  (133, [5, 241], [2, 2, 7, 43], [3, 401]),
  (137, [17, 73], [2, 2, 2, 5, 31], [3, 7, 59]),
  (140, [2, 2, 317], [7, 181], [2, 3, 211]),
  (142, [2, 643], [5, 257], [2, 2, 3, 107]),
  (143, [5, 7, 37], [2, 647], [3, 431]),
  (145, [13, 101], [2, 2, 2, 2, 2, 41], [3, 19, 23]),
  (147, [11, 11, 11], [2, 5, 7, 19], [3, 443]),
  (148, [2, 2, 5, 67], [13, 103], [2, 3, 223]),
  (149, [19, 71], [2, 2, 337], [3, 449]),
  (150, [2, 7, 97], [23, 59], [2, 2, 3, 113]),
  (152, [2, 2, 2, 2, 2, 43], [5, 5, 5, 11], [2, 3, 229]),
  (153, [5, 277], [2, 2, 2, 173], [3, 461]),
  (154, [2, 17, 41], [7, 199], [2, 2, 2, 2, 3, 29]),
  (155, [23, 61], [2, 701], [3, 467]),
  (156, [2, 2, 353], [17, 83], [2, 3, 5, 47]),
  (157, [7, 7, 29], [2, 2, 5, 71], [3, 11, 43]),
  (161, [31, 47], [2, 2, 2, 2, 7, 13], [3, 5, 97]),
  (163, [5, 5, 59], [2, 11, 67], [3, 491]),
  (168, [2, 2, 2, 2, 5, 19], [7, 7, 31], [2, 3, 11, 23]),
  (169, [11, 139], [2, 2, 2, 191], [3, 509]),
  (172, [2, 2, 389], [5, 311], [2, 3, 7, 37]),
  (173, [5, 313], [2, 2, 17, 23], [3, 521]),
  (176, [2, 2, 2, 199], [37, 43], [2, 3, 5, 53]),
  (185, [7, 239], [2, 2, 2, 11, 19], [3, 557]),
  (186, [2, 29, 29], [41, 41], [2, 2, 2, 2, 3, 5, 7]),
  (187, [19, 89], [2, 5, 13, 13], [3, 563]),
  (192, [2, 2, 2, 7, 31], [5, 347], [2, 3, 17, 17]),
  (193, [5, 349], [2, 2, 2, 2, 109], [3, 7, 83]),
  (196, [2, 2, 443], [7, 11, 23], [2, 3, 5, 59]),
  (197, [13, 137], [2, 2, 5, 89], [3, 593])
]

theorem page2_valid : ∀ c ∈ page2, rowOK c := by decide +kernel

def page3 : List Row := [
  (199, [7, 257], [2, 29, 31], [3, 599]),
  (200, [2, 2, 2, 2, 113], [13, 139], [2, 3, 7, 43]),
  (201, [23, 79], [2, 2, 2, 227], [3, 5, 11, 11]),
  (202, [2, 11, 83], [5, 5, 73], [2, 2, 2, 2, 2, 3, 19]),
  (203, [5, 367], [2, 7, 131], [3, 13, 47]),
  (204, [2, 2, 461], [19, 97], [2, 3, 307]),
  (205, [17, 109], [2, 2, 463], [3, 617]),
  (210, [2, 13, 73], [7, 271], [2, 2, 2, 3, 79]),
  (212, [2, 2, 479], [5, 383], [2, 3, 11, 29]),
  (213, [5, 5, 7, 11], [2, 2, 13, 37], [3, 641]),
  (217, [37, 53], [2, 2, 2, 5, 7, 7], [3, 653]),
  (218, [2, 5, 197], [11, 179], [2, 2, 2, 2, 3, 41]),
  (222, [2, 17, 59], [5, 401], [2, 2, 3, 167]),
  (223, [5, 13, 31], [2, 19, 53], [3, 11, 61]),
  (224, [2, 2, 2, 11, 23], [7, 17, 17], [2, 3, 337]),
  (225, [19, 107], [2, 2, 2, 2, 127], [3, 677]),
  (227, [7, 293], [2, 5, 5, 41], [3, 683]),
  (228, [2, 2, 5, 103], [29, 71], [2, 3, 7, 7, 7]),
  (232, [2, 2, 2, 2, 131], [5, 419], [2, 3, 349]),
  (233, [5, 421], [2, 2, 2, 263], [3, 701]),
  (238, [2, 5, 5, 43], [7, 307], [2, 2, 3, 179]),
  (239, [17, 127], [2, 13, 83], [3, 719]),
  (240, [2, 2, 2, 271], [11, 197], [2, 3, 19, 19]),
  (241, [7, 311], [2, 2, 2, 2, 2, 2, 2, 17], [3, 5, 5, 29]),
  (249, [13, 173], [2, 2, 2, 281], [3, 7, 107]),
  (252, [2, 2, 569], [5, 5, 7, 13], [2, 3, 379]),
  (258, [2, 5, 233], [17, 137], [2, 2, 2, 3, 97]),
  (262, [2, 7, 13, 13], [5, 11, 43], [2, 2, 3, 197]),
  (268, [2, 2, 5, 11, 11], [41, 59], [2, 3, 13, 31]),
  (272, [2, 2, 2, 307], [5, 491], [2, 3, 409]),
  (276, [2, 2, 7, 89], [47, 53], [2, 3, 5, 83]),
  (277, [41, 61], [2, 2, 5, 5, 5, 5], [3, 7, 7, 17]),
  (278, [2, 5, 251], [13, 193], [2, 2, 3, 11, 19]),
  (280, [2, 2, 2, 2, 2, 79], [7, 19, 19], [2, 3, 421]),
  (281, [43, 59], [2, 2, 2, 317], [3, 5, 13, 13]),
  (282, [2, 19, 67], [5, 509], [2, 2, 2, 2, 3, 53]),
  (284, [2, 2, 641], [11, 233], [2, 3, 7, 61]),
  (288, [2, 2, 2, 5, 5, 13], [23, 113], [2, 3, 433]),
  (291, [37, 71], [2, 13, 101], [3, 5, 5, 5, 7]),
  (292, [2, 2, 659], [5, 17, 31], [2, 3, 439]),
  (297, [7, 383], [2, 2, 2, 5, 67], [3, 19, 47]),
  (301, [11, 13, 19], [2, 2, 7, 97], [3, 5, 181]),
  (302, [2, 29, 47], [5, 5, 109], [2, 2, 3, 227]),
  (304, [2, 2, 2, 7, 7, 7], [13, 211], [2, 3, 457]),
  (307, [17, 163], [2, 5, 277], [3, 13, 71]),
  (308, [2, 2, 5, 139], [7, 397], [2, 3, 463]),
  (311, [7, 401], [2, 23, 61], [3, 5, 11, 17]),
  (312, [2, 2, 2, 2, 2, 2, 2, 2, 11], [5, 563], [2, 3, 7, 67])
]

theorem page3_valid : ∀ c ∈ page3, rowOK c := by decide +kernel

def page4 : List Row := [
  (318, [2, 5, 7, 41], [19, 151], [2, 2, 3, 239]),
  (324, [2, 2, 17, 43], [37, 79], [2, 3, 487]),
  (328, [2, 2, 2, 2, 5, 37], [11, 269], [2, 3, 17, 29]),
  (332, [2, 2, 7, 107], [5, 599], [2, 3, 499]),
  (334, [2, 11, 137], [23, 131], [2, 2, 3, 251]),
  (336, [2, 2, 2, 379], [7, 433], [2, 3, 5, 101]),
  (344, [2, 2, 2, 2, 2, 97], [29, 107], [2, 3, 11, 47]),
  (345, [11, 283], [2, 2, 2, 389], [3, 17, 61]),
  (347, [31, 101], [2, 5, 313], [3, 7, 149]),
  (348, [2, 2, 5, 157], [43, 73], [2, 3, 523]),
  (352, [2, 2, 2, 397], [5, 5, 127], [2, 3, 23, 23]),
  (356, [2, 2, 11, 73], [13, 13, 19], [2, 3, 5, 107]),
  (360, [2, 2, 2, 2, 7, 29], [17, 191], [2, 3, 541]),
  (362, [2, 23, 71], [5, 653], [2, 2, 2, 2, 2, 2, 3, 17]),
  (373, [5, 673], [2, 2, 29, 29], [3, 19, 59]),
  (375, [17, 199], [2, 19, 89], [3, 7, 7, 23]),
  (377, [19, 179], [2, 2, 2, 5, 5, 17], [3, 11, 103]),
  (378, [2, 5, 11, 31], [7, 487], [2, 2, 2, 2, 3, 71]),
  (385, [23, 151], [2, 2, 2, 2, 7, 31], [3, 13, 89]),
  (392, [2, 2, 2, 2, 13, 17], [5, 7, 101], [2, 3, 19, 31]),
  (398, [2, 5, 359], [37, 97], [2, 2, 3, 13, 23]),
  (399, [59, 61], [2, 7, 257], [3, 11, 109]),
  (402, [2, 7, 7, 37], [5, 5, 5, 29], [2, 2, 2, 3, 151]),
  (403, [5, 727], [2, 23, 79], [3, 7, 173]),
  (408, [2, 2, 2, 2, 2, 5, 23], [13, 283], [2, 3, 613]),
  (411, [11, 337], [2, 17, 109], [3, 5, 13, 19]),
  (413, [5, 5, 149], [2, 2, 7, 7, 19], [3, 17, 73]),
  (416, [2, 2, 2, 7, 67], [11, 11, 31], [2, 3, 5, 5, 5, 5]),
  (426, [2, 17, 113], [23, 167], [2, 2, 2, 2, 2, 2, 2, 2, 3, 5]),
  (428, [2, 2, 5, 193], [17, 227], [2, 3, 643]),
  (431, [13, 13, 23], [2, 29, 67], [3, 5, 7, 37]),
  (432, [2, 2, 2, 487], [5, 19, 41], [2, 3, 11, 59]),
  (434, [2, 19, 103], [7, 13, 43], [2, 2, 2, 3, 163]),
  (437, [7, 563], [2, 2, 5, 197], [3, 13, 101]),
  (438, [2, 5, 5, 79], [11, 359], [2, 2, 3, 7, 47]),
  (441, [41, 97], [2, 2, 2, 7, 71], [3, 5, 5, 53]),
  (447, [29, 139], [2, 5, 13, 31], [3, 17, 79]),
  (448, [2, 2, 2, 5, 101], [7, 577], [2, 3, 673]),
  (451, [7, 7, 83], [2, 19, 107], [3, 5, 271]),
  (460, [2, 2, 17, 61], [11, 13, 29], [2, 3, 691]),
  (464, [2, 2, 2, 523], [47, 89], [2, 3, 17, 41]),
  (465, [7, 599], [2, 2, 2, 2, 2, 131], [3, 11, 127]),
  (470, [2, 13, 163], [19, 223], [2, 2, 3, 353]),
  (471, [31, 137], [2, 11, 193], [3, 5, 283]),
  (472, [2, 2, 2, 2, 2, 7, 19], [5, 23, 37], [2, 3, 709]),
  (476, [2, 2, 29, 37], [7, 613], [2, 3, 5, 11, 13]),
  (478, [2, 5, 431], [31, 139], [2, 2, 3, 359]),
  (482, [2, 41, 53], [5, 11, 79], [2, 2, 2, 3, 181])
]

theorem page4_valid : ∀ c ∈ page4, rowOK c := by decide +kernel

def page5 : List Row := [
  (486, [2, 7, 313], [13, 337], [2, 2, 3, 5, 73]),
  (490, [2, 47, 47], [7, 631], [2, 2, 2, 2, 2, 2, 3, 23]),
  (494, [2, 17, 131], [61, 73], [2, 2, 3, 7, 53]),
  (496, [2, 2, 2, 13, 43], [17, 263], [2, 3, 5, 149]),
  (498, [2, 5, 449], [67, 67], [2, 2, 2, 3, 11, 17]),
  (502, [2, 31, 73], [5, 5, 181], [2, 2, 3, 13, 29]),
  (505, [29, 157], [2, 2, 2, 569], [3, 37, 41]),
  (508, [2, 2, 5, 229], [19, 241], [2, 3, 7, 109]),
  (509, [13, 353], [2, 2, 31, 37], [3, 11, 139]),
  (511, [17, 271], [2, 7, 7, 47], [3, 5, 307]),
  (513, [5, 5, 5, 37], [2, 2, 2, 2, 17, 17], [3, 23, 67]),
  (514, [2, 7, 331], [41, 113], [2, 2, 2, 3, 193]),
  (518, [2, 5, 467], [7, 23, 29], [2, 2, 3, 389]),
  (520, [2, 2, 2, 2, 293], [43, 109], [2, 3, 11, 71]),
  (521, [7, 11, 61], [2, 2, 2, 587], [3, 5, 313]),
  (529, [19, 251], [2, 2, 2, 2, 2, 149], [3, 7, 227]),
  (532, [2, 2, 11, 109], [5, 7, 137], [2, 3, 17, 47]),
  (538, [2, 5, 5, 97], [13, 373], [2, 2, 2, 2, 3, 101]),
  (546, [2, 23, 107], [7, 19, 37], [2, 2, 2, 3, 5, 41]),
  (558, [2, 5, 503], [47, 107], [2, 2, 3, 419]),
  (560, [2, 2, 2, 631], [7, 7, 103], [2, 3, 29, 29]),
  (561, [13, 389], [2, 2, 2, 2, 2, 2, 79], [3, 5, 337]),
  (563, [5, 5, 7, 29], [2, 43, 59], [3, 19, 89]),
  (564, [2, 2, 31, 41], [13, 17, 23], [2, 3, 7, 11, 11]),
  (567, [19, 269], [2, 5, 7, 73], [3, 13, 131]),
  (570, [2, 7, 367], [11, 467], [2, 2, 2, 2, 3, 107]),
  (576, [2, 2, 2, 11, 59], [29, 179], [2, 3, 5, 173]),
  (587, [11, 13, 37], [2, 5, 23, 23], [3, 41, 43]),
  (592, [2, 2, 2, 23, 29], [5, 11, 97], [2, 3, 7, 127]),
  (596, [2, 2, 17, 79], [41, 131], [2, 3, 5, 179]),
  (598, [2, 5, 7, 7, 11], [17, 317], [2, 2, 3, 449]),
  (605, [7, 19, 41], [2, 2, 29, 47], [3, 23, 79]),
  (609, [11, 499], [2, 2, 2, 2, 7, 7, 7], [3, 31, 59]),
  (616, [2, 2, 2, 2, 347], [7, 13, 61], [2, 3, 5, 5, 37]),
  (617, [67, 83], [2, 2, 2, 5, 139], [3, 17, 109]),
  (620, [2, 2, 11, 127], [37, 151], [2, 3, 7, 7, 19]),
  (632, [2, 2, 2, 2, 2, 2, 89], [5, 17, 67], [2, 3, 13, 73]),
  (640, [2, 2, 2, 7, 103], [73, 79], [2, 3, 31, 31]),
  (641, [53, 109], [2, 2, 2, 2, 19, 19], [3, 5, 5, 7, 11]),
  (642, [2, 11, 263], [5, 13, 89], [2, 2, 2, 3, 241]),
  (647, [7, 7, 7, 17], [2, 5, 11, 53], [3, 29, 67]),
  (652, [2, 2, 13, 113], [5, 5, 5, 47], [2, 3, 11, 89]),
  (654, [2, 7, 421], [71, 83], [2, 2, 3, 491]),
  (658, [2, 5, 593], [7, 7, 11, 11], [2, 2, 2, 3, 13, 19]),
  (663, [5, 5, 239], [2, 29, 103], [3, 11, 181]),
  (668, [2, 2, 5, 7, 43], [13, 463], [2, 3, 17, 59]),
  (678, [2, 5, 13, 47], [41, 149], [2, 2, 3, 509]),
  (681, [17, 19, 19], [2, 2, 2, 13, 59], [3, 5, 409])
]

theorem page5_valid : ∀ c ∈ page5, rowOK c := by decide +kernel

def page6 : List Row := [
  (691, [13, 479], [2, 11, 283], [3, 5, 5, 83]),
  (694, [2, 53, 59], [13, 13, 37], [2, 2, 3, 521]),
  (697, [11, 571], [2, 2, 2, 5, 157], [3, 7, 13, 23]),
  (698, [2, 5, 17, 37], [19, 331], [2, 2, 2, 2, 3, 131]),
  (707, [23, 277], [2, 5, 7, 7, 13], [3, 11, 193]),
  (719, [11, 19, 31], [2, 41, 79], [3, 17, 127]),
  (721, [73, 89], [2, 2, 2, 2, 2, 7, 29], [3, 5, 433]),
  (725, [47, 139], [2, 2, 23, 71], [3, 7, 311]),
  (738, [2, 5, 5, 7, 19], [61, 109], [2, 2, 2, 3, 277]),
  (749, [17, 397], [2, 2, 7, 241], [3, 13, 173]),
  (750, [2, 31, 109], [29, 233], [2, 2, 3, 563]),
  (751, [67, 101], [2, 17, 199], [3, 5, 11, 41]),
  (753, [5, 23, 59], [2, 2, 2, 2, 2, 2, 2, 53], [3, 7, 17, 19]),
  (756, [2, 2, 13, 131], [7, 7, 139], [2, 3, 5, 227]),
  (760, [2, 2, 2, 2, 2, 2, 107], [41, 167], [2, 3, 7, 163]),
  (763, [5, 5, 5, 5, 11], [2, 7, 491], [3, 29, 79]),
  (766, [2, 7, 17, 29], [67, 103], [2, 2, 3, 5, 5, 23]),
  (772, [2, 2, 37, 47], [5, 13, 107], [2, 3, 19, 61]),
  (774, [2, 11, 317], [19, 367], [2, 2, 3, 7, 83]),
  (778, [2, 5, 701], [43, 163], [2, 2, 2, 2, 2, 3, 73]),
  (788, [2, 2, 5, 5, 71], [31, 229], [2, 3, 7, 13, 13]),
  (794, [2, 7, 7, 73], [23, 311], [2, 2, 2, 2, 3, 149]),
  (796, [2, 2, 11, 163], [71, 101], [2, 3, 5, 239]),
  (798, [2, 5, 719], [7, 13, 79], [2, 2, 3, 599]),
  (812, [2, 2, 31, 59], [5, 7, 11, 19], [2, 3, 23, 53]),
  (817, [17, 433], [2, 2, 2, 2, 2, 2, 5, 23], [3, 11, 223]),
  (821, [13, 569], [2, 2, 43, 43], [3, 5, 17, 29]),
  (833, [5, 19, 79], [2, 2, 2, 2, 7, 67], [3, 41, 61]),
  (834, [2, 13, 17, 17], [11, 683], [2, 2, 2, 3, 313]),
  (836, [2, 2, 7, 269], [17, 443], [2, 3, 5, 251]),
  (840, [2, 2, 2, 2, 11, 43], [7, 23, 47], [2, 3, 13, 97]),
  (845, [23, 331], [2, 2, 11, 173], [3, 43, 59]),
  (850, [2, 7, 547], [13, 19, 31], [2, 2, 2, 3, 11, 29]),
  (853, [5, 29, 53], [2, 2, 17, 113], [3, 13, 197]),
  (856, [2, 2, 2, 2, 2, 241], [11, 701], [2, 3, 5, 257]),
  (866, [2, 47, 83], [29, 269], [2, 2, 2, 3, 5, 5, 13]),
  (867, [73, 107], [2, 5, 11, 71], [3, 19, 137]),
  (878, [2, 5, 7, 113], [11, 719], [2, 2, 3, 659]),
  (882, [2, 29, 137], [5, 7, 227], [2, 2, 2, 3, 331]),
  (883, [5, 37, 43], [2, 41, 97], [3, 11, 241]),
  (886, [2, 13, 307], [23, 347], [2, 2, 3, 5, 7, 19]),
  (888, [2, 2, 2, 2, 2, 2, 5, 5, 5], [19, 421], [2, 3, 31, 43]),
  (902, [2, 17, 239], [5, 5, 5, 5, 13], [2, 2, 3, 677]),
  (904, [2, 2, 2, 2, 509], [17, 479], [2, 3, 23, 59]),
  (911, [29, 283], [2, 11, 373], [3, 5, 547]),
  (912, [2, 2, 2, 13, 79], [5, 31, 53], [2, 3, 37, 37]),
  (926, [2, 43, 97], [19, 439], [2, 2, 3, 5, 139]),
  (928, [2, 2, 2, 5, 11, 19], [13, 643], [2, 3, 7, 199])
]

theorem page6_valid : ∀ c ∈ page6, rowOK c := by decide +kernel

def page7 : List Row := [
  (934, [2, 7, 601], [47, 179], [2, 2, 3, 701]),
  (937, [23, 367], [2, 2, 2, 5, 211], [3, 29, 97]),
  (938, [2, 5, 5, 13, 13], [7, 17, 71], [2, 2, 2, 2, 2, 2, 2, 2, 3, 11]),
  (941, [7, 7, 173], [2, 2, 13, 163], [3, 5, 5, 113]),
  (950, [2, 11, 389], [43, 199], [2, 2, 3, 23, 31]),
  (957, [37, 233], [2, 2, 5, 431], [3, 13, 13, 17]),
  (966, [2, 19, 229], [7, 11, 113], [2, 2, 3, 5, 5, 29]),
  (974, [2, 41, 107], [31, 283], [2, 2, 3, 17, 43]),
  (976, [2, 2, 2, 7, 157], [59, 149], [2, 3, 5, 293]),
  (977, [13, 677], [2, 2, 2, 2, 2, 5, 5, 11], [3, 7, 419]),
  (983, [5, 7, 11, 23], [2, 19, 233], [3, 13, 227]),
  (998, [2, 5, 29, 31], [89, 101], [2, 2, 3, 7, 107]),
  (1001, [71, 127], [2, 2, 2, 7, 7, 23], [3, 5, 601]),
  (1006, [2, 23, 197], [13, 17, 41], [2, 2, 3, 5, 151]),
  (1009, [61, 149], [2, 2, 2, 2, 2, 2, 2, 71], [3, 13, 233]),
  (1015, [41, 223], [2, 7, 653], [3, 11, 277]),
  (1018, [2, 5, 7, 131], [53, 173], [2, 2, 2, 2, 3, 191]),
  (1019, [67, 137], [2, 13, 353], [3, 7, 19, 23]),
  (1021, [17, 541], [2, 2, 11, 11, 19], [3, 5, 613]),
  (1023, [5, 19, 97], [2, 17, 271], [3, 37, 83]),
  (1065, [53, 181], [2, 2, 2, 11, 109], [3, 23, 139]),
  (1070, [2, 61, 79], [23, 419], [2, 2, 3, 11, 73]),
  (1074, [2, 7, 691], [17, 569], [2, 2, 2, 3, 13, 31]),
  (1075, [23, 421], [2, 47, 103], [3, 7, 461]),
  (1077, [89, 109], [2, 2, 5, 5, 97], [3, 53, 61]),
  (1088, [2, 2, 2, 5, 5, 7, 7], [41, 239], [2, 3, 23, 71]),
  (1089, [17, 577], [2, 2, 2, 2, 613], [3, 7, 467]),
  (1091, [31, 317], [2, 17, 17, 17], [3, 5, 5, 131]),
  (1093, [5, 11, 179], [2, 2, 23, 107], [3, 17, 193]),
  (1097, [41, 241], [2, 2, 2, 5, 13, 19], [3, 37, 89]),
  (1098, [2, 5, 23, 43], [11, 29, 31], [2, 2, 2, 2, 2, 3, 103]),
  (1101, [47, 211], [2, 2, 37, 67], [3, 5, 661]),
  (1105, [37, 269], [2, 2, 2, 2, 2, 311], [3, 31, 107]),
  (1113, [5, 5, 401], [2, 2, 2, 7, 179], [3, 13, 257]),
  (1114, [2, 29, 173], [79, 127], [2, 2, 2, 2, 3, 11, 19]),
  (1116, [2, 2, 7, 359], [19, 23, 23], [2, 3, 5, 5, 67]),
  (1120, [2, 2, 2, 13, 97], [7, 11, 131], [2, 3, 41, 41]),
  (1121, [23, 439], [2, 2, 2, 2, 631], [3, 5, 673]),
  (1122, [2, 31, 163], [5, 43, 47], [2, 2, 2, 3, 421]),
  (1131, [61, 167], [2, 11, 463], [3, 5, 7, 97]),
  (1138, [2, 5, 5, 5, 41], [37, 277], [2, 2, 2, 3, 7, 61]),
  (1141, [43, 239], [2, 2, 7, 367], [3, 5, 5, 137]),
  (1156, [2, 2, 19, 137], [29, 359], [2, 3, 5, 347]),
  (1157, [17, 613], [2, 2, 5, 521], [3, 23, 151]),
  (1159, [11, 13, 73], [2, 17, 307], [3, 7, 7, 71]),
  (1170, [2, 11, 479], [41, 257], [2, 2, 2, 3, 439]),
  (1176, [2, 2, 2, 2, 2, 331], [7, 17, 89], [2, 3, 5, 353]),
  (1191, [17, 631], [2, 31, 173], [3, 5, 5, 11, 13])
]

theorem page7_valid : ∀ c ∈ page7, rowOK c := by decide +kernel

def page8 : List Row := [
  (1201, [29, 373], [2, 2, 2, 2, 2, 2, 13, 13], [3, 5, 7, 103]),
  (1208, [2, 2, 2, 2, 2, 2, 2, 5, 17], [11, 23, 43], [2, 3, 7, 7, 37]),
  (1216, [2, 2, 2, 37, 37], [47, 233], [2, 3, 5, 5, 73]),
  (1217, [97, 113], [2, 2, 2, 2, 5, 137], [3, 13, 281]),
  (1224, [2, 2, 2, 2, 13, 53], [73, 151], [2, 3, 11, 167]),
  (1227, [43, 257], [2, 5, 5, 13, 17], [3, 29, 127]),
  (1230, [2, 29, 191], [11, 19, 53], [2, 2, 3, 13, 71]),
  (1232, [2, 2, 2, 19, 73], [5, 7, 317], [2, 3, 43, 43]),
  (1235, [7, 7, 227], [2, 67, 83], [3, 11, 337]),
  (1246, [2, 31, 181], [7, 7, 229], [2, 2, 3, 5, 11, 17]),
  (1263, [5, 5, 5, 7, 13], [2, 11, 11, 47], [3, 17, 223]),
  (1268, [2, 2, 5, 571], [19, 601], [2, 3, 11, 173]),
  (1272, [2, 2, 2, 2, 2, 2, 179], [5, 29, 79], [2, 3, 23, 83]),
  (1284, [2, 2, 7, 7, 59], [31, 373], [2, 3, 41, 47]),
  (1285, [71, 163], [2, 2, 11, 263], [3, 7, 19, 29]),
  (1295, [107, 109], [2, 7, 7, 7, 17], [3, 13, 13, 23]),
  (1312, [2, 2, 2, 7, 211], [5, 17, 139], [2, 3, 11, 179]),
  (1317, [29, 409], [2, 2, 5, 593], [3, 59, 67]),
  (1327, [17, 19, 37], [2, 5, 5, 239], [3, 7, 569]),
  (1330, [2, 53, 113], [7, 29, 59], [2, 2, 2, 3, 499]),
  (1336, [2, 2, 2, 2, 2, 2, 2, 2, 47], [53, 227], [2, 3, 5, 401]),
  (1346, [2, 11, 19, 29], [17, 23, 31], [2, 2, 2, 3, 5, 101]),
  (1348, [2, 2, 5, 607], [61, 199], [2, 3, 7, 17, 17]),
  (1354, [2, 7, 13, 67], [89, 137], [2, 2, 2, 2, 2, 3, 127]),
  (1361, [7, 17, 103], [2, 2, 2, 2, 2, 383], [3, 5, 19, 43]),
  (1364, [2, 2, 37, 83], [71, 173], [2, 3, 23, 89]),
  (1365, [19, 647], [2, 2, 7, 439], [3, 17, 241]),
  (1370, [2, 31, 199], [13, 13, 73], [2, 2, 2, 2, 3, 257]),
  (1380, [2, 2, 13, 239], [17, 17, 43], [2, 3, 19, 109]),
  (1382, [2, 7, 7, 127], [5, 19, 131], [2, 2, 3, 17, 61]),
  (1383, [5, 47, 53], [2, 13, 479], [3, 7, 593]),
  (1384, [2, 2, 2, 2, 19, 41], [11, 11, 103], [2, 3, 31, 67]),
  (1393, [5, 13, 193], [2, 2, 2, 2, 2, 2, 2, 2, 7, 7], [3, 37, 113]),
  (1397, [23, 547], [2, 2, 5, 17, 37], [3, 7, 599]),
  (1401, [11, 31, 37], [2, 2, 2, 19, 83], [3, 5, 29, 29]),
  (1402, [2, 59, 107], [5, 5, 5, 101], [2, 2, 2, 2, 3, 263]),
  (1404, [2, 2, 29, 109], [47, 269], [2, 3, 7, 7, 43]),
  (1422, [2, 19, 337], [5, 13, 197], [2, 2, 3, 11, 97]),
  (1425, [41, 313], [2, 2, 2, 2, 2, 401], [3, 7, 13, 47]),
  (1430, [2, 47, 137], [79, 163], [2, 2, 3, 29, 37]),
  (1434, [2, 11, 587], [37, 349], [2, 2, 2, 2, 3, 269]),
  (1436, [2, 2, 53, 61], [67, 193], [2, 3, 5, 431]),
  (1438, [2, 5, 5, 7, 37], [23, 563], [2, 2, 3, 13, 83]),
  (1442, [2, 43, 151], [5, 7, 7, 53], [2, 2, 2, 3, 541]),
  (1443, [5, 23, 113], [2, 73, 89], [3, 61, 71]),
  (1446, [2, 17, 383], [29, 449], [2, 2, 3, 5, 7, 31]),
  (1448, [2, 2, 2, 2, 5, 163], [13, 17, 59], [2, 3, 41, 53]),
  (1451, [73, 179], [2, 47, 139], [3, 5, 13, 67])
]

theorem page8_valid : ∀ c ∈ page8, rowOK c := by decide +kernel

def page9 : List Row := [
  (1458, [2, 5, 13, 101], [19, 691], [2, 2, 2, 3, 547]),
  (1466, [2, 7, 23, 41], [43, 307], [2, 2, 2, 2, 3, 5, 5, 11]),
  (1475, [37, 359], [2, 29, 229], [3, 19, 233]),
  (1477, [47, 283], [2, 2, 5, 5, 7, 19], [3, 11, 13, 31]),
  (1484, [2, 2, 13, 257], [7, 23, 83], [2, 3, 17, 131]),
  (1489, [11, 23, 53], [2, 2, 2, 2, 2, 419], [3, 41, 109]),
  (1491, [29, 463], [2, 7, 7, 137], [3, 5, 5, 179]),
  (1496, [2, 2, 2, 2, 2, 421], [19, 709], [2, 3, 5, 449]),
  (1498, [2, 5, 19, 71], [7, 41, 47], [2, 2, 2, 2, 3, 281]),
  (1508, [2, 2, 5, 7, 97], [37, 367], [2, 3, 31, 73]),
  (1509, [107, 127], [2, 2, 43, 79], [3, 7, 647]),
  (1513, [5, 5, 5, 109], [2, 2, 2, 13, 131], [3, 19, 239]),
  (1517, [19, 719], [2, 2, 5, 683], [3, 29, 157]),
  (1530, [2, 83, 83], [23, 599], [2, 2, 2, 2, 3, 7, 41]),
  (1533, [5, 11, 251], [2, 2, 7, 17, 29], [3, 43, 107]),
  (1548, [2, 2, 5, 17, 41], [53, 263], [2, 3, 23, 101]),
  (1562, [2, 13, 541], [5, 29, 97], [2, 2, 2, 2, 3, 293]),
  (1566, [2, 11, 641], [59, 239], [2, 2, 3, 5, 5, 47]),
  (1571, [7, 43, 47], [2, 11, 643], [3, 5, 23, 41]),
  (1589, [41, 349], [2, 2, 7, 7, 73], [3, 19, 251]),
  (1593, [5, 19, 151], [2, 2, 2, 11, 163], [3, 7, 683]),
  (1604, [2, 2, 23, 157], [11, 13, 101], [2, 3, 29, 83]),
  (1610, [2, 11, 659], [7, 19, 109], [2, 2, 2, 2, 2, 3, 151]),
  (1619, [61, 239], [2, 37, 197], [3, 43, 113]),
  (1620, [2, 2, 7, 521], [29, 503], [2, 3, 11, 13, 17]),
  (1627, [7, 7, 13, 23], [2, 5, 5, 293], [3, 19, 257]),
  (1649, [31, 479], [2, 2, 2, 2, 2, 2, 2, 2, 2, 29], [3, 7, 7, 101]),
  (1650, [2, 17, 19, 23], [83, 179], [2, 2, 2, 3, 619]),
  (1653, [5, 13, 229], [2, 2, 61, 61], [3, 11, 11, 41]),
  (1654, [2, 11, 677], [53, 281], [2, 2, 3, 17, 73]),
  (1656, [2, 2, 2, 2, 2, 2, 233], [13, 31, 37], [2, 3, 5, 7, 71]),
  (1684, [2, 2, 17, 223], [59, 257], [2, 3, 7, 19, 19]),
  (1697, [7, 37, 59], [2, 2, 2, 2, 5, 191], [3, 11, 463]),
  (1713, [5, 5, 617], [2, 2, 2, 2, 2, 2, 241], [3, 53, 97]),
  (1719, [23, 673], [2, 71, 109], [3, 7, 11, 67]),
  (1725, [7, 7, 317], [2, 2, 11, 353], [3, 31, 167]),
  (1752, [2, 2, 2, 2, 2, 17, 29], [5, 5, 631], [2, 3, 11, 239]),
  (1756, [2, 2, 59, 67], [97, 163], [2, 3, 5, 17, 31]),
  (1760, [2, 2, 2, 7, 283], [13, 23, 53], [2, 3, 19, 139]),
  (1773, [5, 31, 103], [2, 2, 13, 307], [3, 17, 313]),
  (1794, [2, 41, 197], [29, 557], [2, 2, 2, 3, 673]),
  (1796, [2, 2, 13, 311], [103, 157], [2, 3, 5, 7, 7, 11]),
  (1802, [2, 7, 19, 61], [5, 5, 11, 59], [2, 2, 2, 2, 2, 3, 13, 13]),
  (1806, [2, 47, 173], [7, 23, 101], [2, 2, 3, 5, 271]),
  (1809, [7, 13, 179], [2, 2, 2, 2, 2, 509], [3, 61, 89]),
  (1810, [2, 29, 281], [43, 379], [2, 2, 2, 3, 7, 97]),
  (1816, [2, 2, 2, 2, 2, 7, 73], [83, 197], [2, 3, 5, 5, 109]),
  (1829, [43, 383], [2, 2, 23, 179], [3, 11, 499])
]

theorem page9_valid : ∀ c ∈ page9, rowOK c := by decide +kernel

def page10 : List Row := [
  (1834, [2, 23, 359], [7, 7, 337], [2, 2, 2, 2, 2, 2, 2, 3, 43]),
  (1838, [2, 5, 5, 331], [13, 19, 67], [2, 2, 3, 7, 197]),
  (1841, [11, 11, 137], [2, 2, 2, 2, 2, 2, 7, 37], [3, 5, 5, 13, 17]),
  (1852, [2, 2, 11, 379], [5, 5, 23, 29], [2, 3, 7, 397]),
  (1853, [5, 47, 71], [2, 2, 43, 97], [3, 67, 83]),
  (1862, [2, 83, 101], [5, 7, 479], [2, 2, 3, 11, 127]),
  (1866, [2, 31, 271], [53, 317], [2, 2, 2, 2, 2, 3, 5, 5, 7]),
  (1874, [2, 11, 13, 59], [47, 359], [2, 2, 2, 3, 19, 37]),
  (1876, [2, 2, 41, 103], [7, 19, 127], [2, 3, 5, 563]),
  (1890, [2, 67, 127], [7, 11, 13, 17], [2, 2, 2, 3, 709]),
  (1895, [113, 151], [2, 19, 449], [3, 11, 11, 47]),
  (1896, [2, 2, 2, 2, 11, 97], [43, 397], [2, 3, 5, 569]),
  (1907, [7, 11, 223], [2, 5, 17, 101], [3, 59, 97]),
  (1912, [2, 2, 2, 2, 2, 2, 269], [5, 11, 313], [2, 3, 19, 151]),
  (1919, [37, 467], [2, 53, 163], [3, 13, 443]),
  (1939, [13, 17, 79], [2, 7, 29, 43], [3, 11, 23, 23]),
  (1945, [83, 211], [2, 2, 2, 11, 199], [3, 13, 449]),
  (1952, [2, 2, 2, 13, 13, 13], [5, 5, 19, 37], [2, 3, 29, 101]),
  (1958, [2, 5, 41, 43], [17, 17, 61], [2, 2, 3, 13, 113]),
  (1966, [2, 53, 167], [31, 571], [2, 2, 3, 5, 5, 59]),
  (1972, [2, 2, 23, 193], [5, 53, 67], [2, 3, 11, 269]),
  (1992, [2, 2, 2, 2, 19, 59], [5, 17, 211], [2, 3, 7, 7, 61]),
  (2008, [2, 2, 2, 2, 2, 5, 113], [101, 179], [2, 3, 23, 131]),
  (2019, [7, 7, 7, 53], [2, 61, 149], [3, 73, 83]),
  (2028, [2, 2, 5, 11, 83], [19, 31, 31], [2, 3, 17, 179]),
  (2038, [2, 5, 5, 367], [59, 311], [2, 2, 3, 11, 139]),
  (2046, [2, 61, 151], [13, 13, 109], [2, 2, 3, 5, 307]),
  (2056, [2, 2, 2, 2, 13, 89], [107, 173], [2, 3, 5, 617]),
  (2066, [2, 71, 131], [11, 19, 89], [2, 2, 2, 3, 5, 5, 31]),
  (2068, [2, 2, 5, 7, 7, 19], [43, 433], [2, 3, 29, 107]),
  (2082, [2, 7, 13, 103], [5, 23, 163], [2, 2, 2, 3, 11, 71]),
  (2090, [2, 97, 97], [31, 607], [2, 2, 2, 2, 2, 2, 2, 3, 7, 7]),
  (2096, [2, 2, 2, 7, 337], [113, 167], [2, 3, 5, 17, 37]),
  (2097, [79, 239], [2, 2, 2, 2, 2, 2, 5, 59], [3, 7, 29, 31]),
  (2100, [2, 2, 29, 163], [7, 37, 73], [2, 3, 23, 137]),
  (2106, [2, 19, 499], [67, 283], [2, 2, 2, 2, 3, 5, 79]),
  (2111, [83, 229], [2, 13, 17, 43], [3, 5, 7, 181]),
  (2121, [13, 13, 113], [2, 2, 2, 7, 11, 31], [3, 5, 19, 67]),
  (2128, [2, 2, 2, 5, 479], [7, 7, 17, 23], [2, 3, 31, 103]),
  (2130, [2, 43, 223], [127, 151], [2, 2, 2, 3, 17, 47]),
  (2137, [71, 271], [2, 2, 2, 5, 13, 37], [3, 11, 11, 53]),
  (2141, [37, 521], [2, 2, 61, 79], [3, 5, 5, 257]),
  (2145, [7, 31, 89], [2, 2, 2, 2, 17, 71], [3, 41, 157]),
  (2156, [2, 2, 23, 211], [7, 47, 59], [2, 3, 5, 647]),
  (2165, [101, 193], [2, 2, 11, 443], [3, 73, 89]),
  (2176, [2, 2, 2, 31, 79], [11, 13, 137], [2, 3, 5, 653]),
  (2197, [131, 151], [2, 2, 5, 23, 43], [3, 19, 347]),
  (2202, [2, 23, 431], [5, 5, 13, 61], [2, 2, 2, 2, 3, 7, 59])
]

theorem page10_valid : ∀ c ∈ page10, rowOK c := by decide +kernel

def page11 : List Row := [
  (2215, [7, 7, 11, 37], [2, 13, 13, 59], [3, 17, 17, 23]),
  (2216, [2, 2, 2, 2, 29, 43], [71, 281], [2, 3, 5, 5, 7, 19]),
  (2225, [13, 23, 67], [2, 2, 2, 2, 2, 2, 313], [3, 11, 607]),
  (2231, [53, 379], [2, 11, 11, 83], [3, 5, 13, 103]),
  (2236, [2, 2, 7, 719], [41, 491], [2, 3, 5, 11, 61]),
  (2243, [5, 7, 577], [2, 23, 439], [3, 53, 127]),
  (2254, [2, 73, 139], [7, 13, 223], [2, 2, 3, 19, 89]),
  (2258, [2, 5, 19, 107], [29, 701], [2, 2, 2, 3, 7, 11, 11]),
  (2264, [2, 2, 2, 2, 2, 7, 7, 13], [11, 17, 109], [2, 3, 43, 79]),
  (2276, [2, 2, 47, 109], [31, 661], [2, 3, 5, 683]),
  (2313, [5, 5, 7, 7, 17], [2, 2, 2, 19, 137], [3, 11, 631]),
  (2316, [2, 2, 13, 401], [29, 719], [2, 3, 5, 5, 139]),
  (2326, [2, 37, 283], [43, 487], [2, 2, 3, 5, 349]),
  (2345, [43, 491], [2, 2, 2, 7, 13, 29], [3, 31, 227]),
  (2351, [61, 347], [2, 19, 557], [3, 5, 17, 83]),
  (2353, [5, 19, 223], [2, 2, 2, 2, 2, 2, 331], [3, 23, 307]),
  (2358, [2, 5, 11, 193], [13, 23, 71], [2, 2, 3, 29, 61]),
  (2385, [109, 197], [2, 2, 2, 2, 2, 11, 61], [3, 17, 421]),
  (2389, [137, 157], [2, 2, 19, 283], [3, 67, 107]),
  (2391, [11, 19, 103], [2, 47, 229], [3, 5, 5, 7, 41]),
  (2392, [2, 2, 2, 2, 2, 673], [5, 59, 73], [2, 3, 37, 97]),
  (2400, [2, 2, 2, 37, 73], [17, 31, 41], [2, 3, 13, 277]),
  (2412, [2, 2, 61, 89], [5, 43, 101], [2, 3, 7, 11, 47]),
  (2432, [2, 2, 2, 7, 17, 23], [5, 29, 151], [2, 3, 41, 89]),
  (2433, [5, 13, 337], [2, 2, 2, 2, 37, 37], [3, 7, 7, 149]),
  (2438, [2, 5, 5, 439], [47, 467], [2, 2, 3, 31, 59]),
  (2446, [2, 7, 11, 11, 13], [19, 19, 61], [2, 2, 3, 5, 367]),
  (2455, [23, 31, 31], [2, 43, 257], [3, 53, 139]),
  (2466, [2, 17, 653], [149, 149], [2, 2, 2, 3, 5, 5, 37]),
  (2473, [5, 61, 73], [2, 2, 2, 11, 11, 23], [3, 41, 181]),
  (2500, [2, 2, 17, 331], [71, 317], [2, 3, 11, 11, 31]),
  (2501, [11, 23, 89], [2, 2, 13, 433], [3, 5, 19, 79]),
  (2506, [2, 29, 389], [7, 11, 293], [2, 2, 2, 2, 2, 3, 5, 47]),
  (2511, [13, 37, 47], [2, 89, 127], [3, 5, 11, 137]),
  (2517, [17, 31, 43], [2, 2, 5, 11, 103], [3, 7, 13, 83]),
  (2520, [2, 2, 2, 2, 2, 709], [7, 7, 463], [2, 3, 19, 199]),
  (2523, [5, 7, 11, 59], [2, 41, 277], [3, 67, 113]),
  (2532, [2, 2, 41, 139], [5, 47, 97], [2, 3, 29, 131]),
  (2537, [7, 13, 251], [2, 2, 2, 5, 571], [3, 23, 331]),
  (2538, [2, 5, 5, 457], [73, 313], [2, 2, 2, 2, 2, 2, 3, 7, 17]),
  (2544, [2, 2, 2, 7, 409], [37, 619], [2, 3, 11, 347]),
  (2562, [2, 19, 607], [5, 7, 659], [2, 2, 2, 3, 31, 31]),
  (2569, [101, 229], [2, 2, 2, 7, 7, 59], [3, 13, 593]),
  (2579, [7, 31, 107], [2, 13, 19, 47], [3, 71, 109]),
  (2600, [2, 2, 2, 2, 7, 11, 19], [89, 263], [2, 3, 47, 83]),
  (2608, [2, 2, 2, 5, 587], [53, 443], [2, 3, 7, 13, 43]),
  (2614, [2, 7, 41, 41], [101, 233], [2, 2, 3, 37, 53]),
  (2646, [2, 43, 277], [7, 41, 83], [2, 2, 3, 5, 397])
]

theorem page11_valid : ∀ c ∈ page11, rowOK c := by decide +kernel

def page12 : List Row := [
  (2652, [2, 2, 47, 127], [5, 5, 5, 191], [2, 3, 23, 173]),
  (2655, [11, 41, 53], [2, 17, 19, 37], [3, 31, 257]),
  (2672, [2, 2, 2, 31, 97], [5, 17, 283], [2, 3, 19, 211]),
  (2677, [7, 11, 313], [2, 2, 5, 5, 241], [3, 29, 277]),
  (2692, [2, 2, 73, 83], [5, 37, 131], [2, 3, 7, 577]),
  (2694, [2, 67, 181], [79, 307], [2, 2, 3, 43, 47]),
  (2698, [2, 5, 7, 347], [107, 227], [2, 2, 2, 2, 2, 3, 11, 23]),
  (2712, [2, 2, 2, 2, 2, 7, 109], [5, 19, 257], [2, 3, 13, 313]),
  (2714, [2, 19, 643], [53, 461], [2, 2, 2, 2, 3, 509]),
  (2729, [79, 311], [2, 2, 2, 37, 83], [3, 19, 431]),
  (2734, [2, 31, 397], [151, 163], [2, 2, 3, 7, 293]),
  (2737, [41, 601], [2, 2, 2, 2, 2, 2, 5, 7, 11], [3, 43, 191]),
  (2738, [2, 5, 5, 17, 29], [157, 157], [2, 2, 2, 3, 13, 79]),
  (2746, [2, 47, 263], [59, 419], [2, 2, 2, 2, 3, 5, 103]),
  (2776, [2, 2, 2, 2, 2, 11, 71], [67, 373], [2, 3, 5, 7, 7, 17]),
  (2778, [2, 5, 41, 61], [89, 281], [2, 2, 2, 2, 3, 521]),
  (2793, [5, 47, 107], [2, 2, 2, 7, 449], [3, 17, 17, 29]),
  (2799, [113, 223], [2, 43, 293], [3, 37, 227]),
  (2801, [151, 167], [2, 2, 2, 2, 2, 2, 2, 197], [3, 5, 41, 41]),
  (2803, [5, 7, 7, 103], [2, 11, 31, 37], [3, 13, 647]),
  (2810, [2, 7, 13, 139], [41, 617], [2, 2, 2, 2, 3, 17, 31]),
  (2823, [5, 13, 17, 23], [2, 97, 131], [3, 43, 197]),
  (2836, [2, 2, 13, 491], [11, 11, 211], [2, 3, 5, 23, 37]),
  (2852, [2, 2, 7, 7, 131], [5, 5, 13, 79], [2, 3, 11, 389]),
  (2861, [43, 599], [2, 2, 47, 137], [3, 5, 17, 101]),
  (2877, [59, 439], [2, 2, 5, 5, 7, 37], [3, 89, 97]),
  (2883, [5, 29, 179], [2, 19, 683], [3, 41, 211]),
  (2895, [67, 389], [2, 83, 157], [3, 7, 17, 73]),
  (2912, [2, 2, 2, 29, 113], [5, 7, 7, 107], [2, 3, 17, 257]),
  (2918, [2, 5, 37, 71], [109, 241], [2, 2, 3, 11, 199]),
  (2920, [2, 2, 2, 2, 31, 53], [97, 271], [2, 3, 13, 337]),
  (2923, [5, 19, 277], [2, 59, 223], [3, 7, 7, 179]),
  (2928, [2, 2, 2, 5, 659], [43, 613], [2, 3, 23, 191]),
  (2934, [2, 47, 281], [61, 433], [2, 2, 3, 31, 71]),
  (2940, [2, 2, 13, 509], [7, 19, 199], [2, 3, 11, 401]),
  (2947, [43, 617], [2, 5, 7, 379], [3, 37, 239]),
  (2968, [2, 2, 2, 2, 2, 5, 167], [7, 11, 347], [2, 3, 61, 73]),
  (2976, [2, 2, 2, 17, 197], [73, 367], [2, 3, 5, 19, 47]),
  (2980, [2, 2, 19, 353], [139, 193], [2, 3, 17, 263]),
  (2995, [59, 457], [2, 13, 17, 61], [3, 11, 19, 43]),
  (3000, [2, 2, 2, 2, 2, 2, 2, 211], [113, 239], [2, 3, 7, 643]),
  (3018, [2, 5, 11, 13, 19], [101, 269], [2, 2, 2, 2, 2, 3, 283]),
  (3025, [113, 241], [2, 2, 2, 2, 2, 23, 37], [3, 29, 313]),
  (3027, [7, 17, 229], [2, 5, 5, 5, 109], [3, 31, 293]),
  (3029, [11, 37, 67], [2, 2, 17, 401], [3, 61, 149]),
  (3056, [2, 2, 2, 19, 181], [11, 41, 61], [2, 3, 5, 7, 131]),
  (3112, [2, 2, 2, 2, 17, 103], [5, 13, 431], [2, 3, 7, 23, 29]),
  (3114, [2, 107, 131], [17, 17, 97], [2, 2, 2, 2, 2, 2, 2, 3, 73])
]

theorem page12_valid : ∀ c ∈ page12, rowOK c := by decide +kernel

def page13 : List Row := [
  (3119, [43, 653], [2, 101, 139], [3, 7, 7, 191]),
  (3135, [13, 13, 167], [2, 103, 137], [3, 23, 409]),
  (3138, [2, 5, 5, 5, 113], [13, 41, 53], [2, 2, 2, 3, 11, 107]),
  (3144, [2, 2, 2, 2, 29, 61], [11, 31, 83], [2, 3, 53, 89]),
  (3146, [2, 7, 7, 17, 17], [127, 223], [2, 2, 2, 2, 2, 3, 5, 59]),
  (3168, [2, 2, 2, 5, 23, 31], [19, 19, 79], [2, 3, 7, 7, 97]),
  (3185, [53, 541], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 7], [3, 19, 503]),
  (3211, [137, 211], [2, 97, 149], [3, 5, 41, 47]),
  (3216, [2, 2, 2, 7, 11, 47], [13, 17, 131], [2, 3, 5, 5, 193]),
  (3227, [11, 19, 139], [2, 5, 5, 7, 83], [3, 23, 421]),
  (3238, [2, 5, 5, 11, 53], [103, 283], [2, 2, 3, 7, 347]),
  (3241, [163, 179], [2, 2, 2, 7, 521], [3, 5, 5, 389]),
  (3244, [2, 2, 7, 7, 149], [19, 29, 53], [2, 3, 31, 157]),
  (3245, [131, 223], [2, 2, 67, 109], [3, 7, 13, 107]),
  (3258, [2, 5, 7, 419], [139, 211], [2, 2, 2, 2, 3, 13, 47]),
  (3265, [7, 13, 17, 19], [2, 2, 2, 2, 11, 167], [3, 97, 101]),
  (3273, [5, 71, 83], [2, 2, 2, 29, 127], [3, 7, 23, 61]),
  (3284, [2, 2, 19, 389], [17, 37, 47], [2, 3, 13, 379]),
  (3310, [2, 47, 317], [83, 359], [2, 2, 3, 13, 191]),
  (3318, [2, 5, 29, 103], [7, 17, 251], [2, 2, 3, 19, 131]),
  (3320, [2, 2, 2, 2, 2, 2, 467], [11, 11, 13, 19], [2, 3, 17, 293]),
  (3327, [61, 491], [2, 5, 5, 599], [3, 67, 149]),
  (3333, [5, 17, 353], [2, 2, 13, 577], [3, 73, 137]),
  (3338, [2, 5, 5, 601], [151, 199], [2, 2, 2, 2, 2, 3, 313]),
  (3342, [2, 7, 7, 307], [5, 11, 547], [2, 2, 3, 23, 109]),
  (3352, [2, 2, 2, 2, 2, 23, 41], [5, 5, 17, 71], [2, 3, 47, 107]),
  (3354, [2, 31, 487], [109, 277], [2, 2, 2, 2, 3, 17, 37]),
  (3360, [2, 2, 2, 19, 199], [7, 29, 149], [2, 3, 71, 71]),
  (3366, [2, 109, 139], [157, 193], [2, 2, 3, 5, 5, 101]),
  (3392, [2, 2, 2, 11, 347], [5, 31, 197], [2, 3, 7, 727]),
  (3405, [7, 29, 151], [2, 2, 79, 97], [3, 17, 601]),
  (3414, [2, 11, 11, 127], [73, 421], [2, 2, 3, 13, 197]),
  (3416, [2, 2, 2, 2, 2, 31, 31], [7, 23, 191], [2, 3, 5, 5, 5, 41]),
  (3422, [2, 73, 211], [5, 61, 101], [2, 2, 3, 17, 151]),
  (3439, [83, 373], [2, 23, 673], [3, 17, 607]),
  (3440, [2, 2, 2, 7, 7, 79], [173, 179], [2, 3, 13, 397]),
  (3451, [47, 661], [2, 7, 7, 317], [3, 5, 19, 109]),
  (3489, [7, 7, 641], [2, 2, 2, 2, 13, 151], [3, 19, 19, 29]),
  (3490, [2, 23, 683], [89, 353], [2, 2, 2, 3, 7, 11, 17]),
  (3507, [131, 241], [2, 5, 7, 11, 41], [3, 17, 619]),
  (3513, [5, 5, 5, 11, 23], [2, 2, 2, 59, 67], [3, 83, 127]),
  (3528, [2, 2, 2, 2, 5, 397], [7, 13, 349], [2, 3, 67, 79]),
  (3531, [7, 19, 239], [2, 23, 691], [3, 5, 13, 163]),
  (3541, [127, 251], [2, 2, 13, 613], [3, 5, 5, 5, 5, 17]),
  (3556, [2, 2, 53, 151], [7, 17, 269], [2, 3, 5, 11, 97]),
  (3559, [7, 23, 199], [2, 83, 193], [3, 59, 181]),
  (3565, [67, 479], [2, 2, 71, 113], [3, 19, 563]),
  (3567, [163, 197], [2, 5, 13, 13, 19], [3, 7, 11, 139])
]

theorem page13_valid : ∀ c ∈ page13, rowOK c := by decide +kernel

def page14 : List Row := [
  (3584, [2, 2, 2, 37, 109], [7, 11, 419], [2, 3, 19, 283]),
  (3592, [2, 2, 2, 2, 43, 47], [5, 29, 223], [2, 3, 17, 317]),
  (3605, [17, 23, 83], [2, 2, 7, 19, 61], [3, 29, 373]),
  (3609, [53, 613], [2, 2, 2, 31, 131], [3, 7, 7, 13, 17]),
  (3640, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], [7, 31, 151], [2, 3, 43, 127]),
  (3641, [73, 449], [2, 2, 2, 17, 241], [3, 5, 5, 19, 23]),
  (3642, [2, 13, 13, 97], [5, 79, 83], [2, 2, 2, 2, 3, 683]),
  (3658, [2, 5, 37, 89], [13, 17, 149], [2, 2, 2, 2, 2, 3, 7, 7, 7]),
  (3662, [2, 53, 311], [5, 19, 347], [2, 2, 3, 41, 67]),
  (3666, [2, 29, 569], [61, 541], [2, 2, 2, 3, 5, 5, 5, 11]),
  (3677, [79, 419], [2, 2, 5, 5, 331], [3, 11, 17, 59]),
  (3678, [2, 5, 7, 11, 43], [113, 293], [2, 2, 3, 31, 89]),
  (3683, [5, 19, 349], [2, 11, 11, 137], [3, 43, 257]),
  (3691, [149, 223], [2, 37, 449], [3, 5, 5, 443]),
  (3707, [13, 17, 151], [2, 5, 47, 71], [3, 7, 7, 227]),
  (3709, [173, 193], [2, 2, 17, 491], [3, 31, 359]),
  (3714, [2, 73, 229], [67, 499], [2, 2, 2, 3, 7, 199]),
  (3715, [53, 631], [2, 23, 727], [3, 71, 157]),
  (3721, [19, 41, 43], [2, 2, 2, 53, 79], [3, 5, 7, 11, 29]),
  (3733, [5, 11, 13, 47], [2, 2, 31, 271], [3, 23, 487]),
  (3738, [2, 5, 5, 673], [7, 11, 19, 23], [2, 2, 2, 2, 3, 701]),
  (3740, [2, 2, 19, 443], [131, 257], [2, 3, 31, 181]),
  (3754, [2, 61, 277], [47, 719], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11]),
  (3762, [2, 7, 41, 59], [5, 13, 521], [2, 2, 2, 3, 17, 83]),
  (3766, [2, 11, 23, 67], [7, 29, 167], [2, 2, 3, 5, 5, 113]),
  (3778, [2, 5, 19, 179], [71, 479], [2, 2, 2, 3, 13, 109]),
  (3795, [127, 269], [2, 19, 29, 31], [3, 59, 193]),
  (3798, [2, 5, 13, 263], [179, 191], [2, 2, 3, 7, 11, 37]),
  (3802, [2, 109, 157], [5, 5, 37, 37], [2, 2, 2, 2, 3, 23, 31]),
  (3833, [5, 67, 103], [2, 2, 2, 19, 227], [3, 7, 31, 53]),
  (3835, [19, 23, 79], [2, 41, 421], [3, 37, 311]),
  (3848, [2, 2, 2, 2, 5, 433], [11, 47, 67], [2, 3, 23, 251]),
  (3881, [7, 7, 23, 31], [2, 2, 2, 11, 397], [3, 5, 17, 137]),
  (3882, [2, 101, 173], [5, 29, 241], [2, 2, 2, 2, 2, 2, 2, 3, 7, 13]),
  (3909, [7, 11, 457], [2, 2, 19, 463], [3, 37, 317]),
  (3926, [2, 41, 431], [59, 599], [2, 2, 3, 5, 19, 31]),
  (3953, [5, 11, 647], [2, 2, 2, 2, 2, 2, 2, 2, 139], [3, 29, 409]),
  (3957, [179, 199], [2, 2, 5, 13, 137], [3, 31, 383]),
  (3974, [2, 31, 577], [83, 431], [2, 2, 3, 11, 271]),
  (3983, [5, 71, 101], [2, 7, 13, 197], [3, 17, 19, 37]),
  (3986, [2, 7, 11, 233], [53, 677], [2, 2, 2, 3, 5, 13, 23]),
  (4009, [151, 239], [2, 2, 2, 13, 347], [3, 23, 523]),
  (4022, [2, 43, 421], [5, 13, 557], [2, 2, 3, 7, 431]),
  (4032, [2, 2, 2, 13, 349], [5, 7, 17, 61], [2, 3, 23, 263]),
  (4038, [2, 5, 5, 727], [163, 223], [2, 2, 3, 13, 233]),
  (4042, [2, 7, 23, 113], [5, 19, 383], [2, 2, 2, 2, 2, 3, 379]),
  (4057, [59, 619], [2, 2, 2, 5, 11, 83], [3, 7, 37, 47]),
  (4062, [2, 47, 389], [5, 71, 103], [2, 2, 3, 11, 277])
]

theorem page14_valid : ∀ c ∈ page14, rowOK c := by decide +kernel

def page15 : List Row := [
  (4084, [2, 2, 7, 13, 101], [97, 379], [2, 3, 11, 557]),
  (4102, [2, 37, 499], [5, 5, 7, 211], [2, 2, 3, 17, 181]),
  (4112, [2, 2, 2, 7, 661], [5, 11, 673], [2, 3, 31, 199]),
  (4116, [2, 2, 59, 157], [7, 67, 79], [2, 3, 5, 5, 13, 19]),
  (4123, [5, 13, 571], [2, 7, 11, 241], [3, 89, 139]),
  (4138, [2, 5, 5, 5, 149], [193, 193], [2, 2, 2, 2, 2, 2, 2, 3, 97]),
  (4151, [11, 43, 79], [2, 7, 17, 157], [3, 5, 47, 53]),
  (4156, [2, 2, 47, 199], [11, 19, 179], [2, 3, 5, 29, 43]),
  (4162, [2, 11, 13, 131], [5, 59, 127], [2, 2, 2, 3, 7, 223]),
  (4172, [2, 2, 41, 229], [5, 7, 29, 37], [2, 3, 11, 569]),
  (4181, [61, 617], [2, 2, 97, 97], [3, 5, 13, 193]),
  (4183, [5, 17, 443], [2, 67, 281], [3, 7, 11, 163]),
  (4185, [101, 373], [2, 2, 2, 17, 277], [3, 29, 433]),
  (4230, [2, 79, 241], [13, 29, 101], [2, 2, 3, 19, 167]),
  (4235, [67, 569], [2, 7, 7, 389], [3, 97, 131]),
  (4245, [7, 53, 103], [2, 2, 41, 233], [3, 47, 271]),
  (4267, [71, 541], [2, 5, 23, 167], [3, 7, 31, 59]),
  (4268, [2, 2, 5, 17, 113], [103, 373], [2, 3, 19, 337]),
  (4283, [5, 11, 701], [2, 37, 521], [3, 71, 181]),
  (4287, [7, 37, 149], [2, 5, 17, 227], [3, 19, 677]),
  (4291, [19, 19, 107], [2, 7, 31, 89], [3, 5, 5, 5, 103]),
  (4304, [2, 2, 2, 29, 167], [17, 43, 53], [2, 3, 11, 587]),
  (4308, [2, 2, 5, 7, 277], [13, 19, 157], [2, 3, 23, 281]),
  (4339, [139, 281], [2, 59, 331], [3, 47, 277]),
  (4346, [2, 31, 631], [19, 29, 71], [2, 2, 2, 2, 3, 5, 163]),
  (4353, [5, 17, 461], [2, 2, 2, 2, 31, 79], [3, 37, 353]),
  (4370, [2, 13, 17, 89], [139, 283], [2, 2, 2, 3, 11, 149]),
  (4371, [7, 7, 11, 73], [2, 103, 191], [3, 5, 43, 61]),
  (4377, [31, 31, 41], [2, 2, 2, 5, 5, 197], [3, 23, 571]),
  (4382, [2, 11, 11, 163], [5, 7, 7, 7, 23], [2, 2, 3, 19, 173]),
  (4401, [173, 229], [2, 2, 2, 2, 2, 2, 619], [3, 5, 19, 139]),
  (4425, [61, 653], [2, 2, 2, 13, 383], [3, 11, 17, 71]),
  (4433, [5, 23, 347], [2, 2, 2, 2, 2, 29, 43], [3, 47, 283]),
  (4436, [2, 2, 67, 149], [73, 547], [2, 3, 5, 11, 11, 11]),
  (4444, [2, 2, 73, 137], [109, 367], [2, 3, 59, 113]),
  (4477, [191, 211], [2, 2, 5, 5, 13, 31], [3, 7, 19, 101]),
  (4529, [59, 691], [2, 2, 2, 2, 2, 2, 7, 7, 13], [3, 107, 127]),
  (4532, [2, 2, 7, 31, 47], [5, 41, 199], [2, 3, 13, 523]),
  (4546, [2, 7, 37, 79], [151, 271], [2, 2, 2, 3, 5, 11, 31]),
  (4555, [131, 313], [2, 13, 19, 83], [3, 79, 173]),
  (4557, [17, 19, 127], [2, 2, 5, 7, 293], [3, 11, 11, 113]),
  (4558, [2, 5, 11, 373], [89, 461], [2, 2, 3, 13, 263]),
  (4574, [2, 7, 17, 173], [11, 19, 197], [2, 2, 3, 47, 73]),
  (4578, [2, 5, 13, 317], [7, 7, 29, 29], [2, 2, 2, 3, 17, 101]),
  (4582, [2, 41, 503], [5, 73, 113], [2, 2, 3, 7, 491]),
  (4589, [101, 409], [2, 2, 23, 449], [3, 7, 7, 281]),
  (4590, [2, 73, 283], [79, 523], [2, 2, 3, 11, 313]),
  (4601, [83, 499], [2, 2, 2, 31, 167], [3, 5, 11, 251])
]

theorem page15_valid : ∀ c ∈ page15, rowOK c := by decide +kernel

def page16 : List Row := [
  (4607, [113, 367], [2, 5, 11, 13, 29], [3, 23, 601]),
  (4612, [2, 2, 97, 107], [5, 19, 19, 23], [2, 3, 11, 17, 37]),
  (4620, [2, 2, 37, 281], [7, 13, 457], [2, 3, 29, 239]),
  (4630, [2, 7, 13, 229], [71, 587], [2, 2, 3, 23, 151]),
  (4638, [2, 5, 5, 5, 167], [83, 503], [2, 2, 3, 7, 7, 71]),
  (4647, [59, 709], [2, 5, 47, 89], [3, 73, 191]),
  (4648, [2, 2, 2, 2, 5, 523], [7, 43, 139], [2, 3, 19, 367]),
  (4657, [11, 37, 103], [2, 2, 2, 2, 2, 2, 5, 131], [3, 89, 157]),
  (4694, [2, 37, 571], [29, 31, 47], [2, 2, 3, 7, 503]),
  (4728, [2, 2, 2, 2, 2, 2, 5, 7, 19], [11, 53, 73], [2, 3, 41, 173]),
  (4736, [2, 2, 2, 73, 73], [89, 479], [2, 3, 5, 7, 7, 29]),
  (4745, [11, 11, 353], [2, 2, 2, 19, 281], [3, 23, 619]),
  (4746, [2, 41, 521], [7, 17, 359], [2, 2, 2, 2, 2, 3, 5, 89]),
  (4763, [5, 5, 5, 7, 7, 7], [2, 13, 17, 97], [3, 31, 461]),
  (4768, [2, 2, 2, 5, 29, 37], [167, 257], [2, 3, 23, 311]),
  (4771, [67, 641], [2, 109, 197], [3, 5, 7, 409]),
  (4783, [5, 79, 109], [2, 11, 19, 103], [3, 113, 127]),
  (4788, [2, 2, 5, 5, 431], [7, 47, 131], [2, 3, 11, 653]),
  (4817, [131, 331], [2, 2, 2, 2, 2, 5, 271], [3, 97, 149]),
  (4823, [5, 19, 457], [2, 7, 7, 443], [3, 29, 499]),
  (4825, [13, 13, 257], [2, 2, 2, 61, 89], [3, 31, 467]),
  (4835, [71, 613], [2, 47, 463], [3, 89, 163]),
  (4838, [2, 5, 5, 13, 67], [11, 37, 107], [2, 2, 3, 19, 191]),
  (4842, [2, 19, 31, 37], [5, 23, 379], [2, 2, 2, 2, 2, 2, 3, 227]),
  (4850, [2, 83, 263], [149, 293], [2, 2, 2, 3, 17, 107]),
  (4893, [5, 23, 383], [2, 2, 7, 11, 11, 13], [3, 53, 277]),
  (4901, [157, 281], [2, 2, 41, 269], [3, 5, 17, 173]),
  (4906, [2, 71, 311], [13, 43, 79], [2, 2, 2, 2, 2, 2, 2, 3, 5, 23]),
  (4910, [2, 7, 7, 11, 41], [193, 229], [2, 2, 3, 29, 127]),
  (4916, [2, 2, 13, 23, 37], [17, 19, 137], [2, 3, 5, 5, 5, 59]),
  (4920, [2, 2, 2, 2, 2, 2, 2, 2, 173], [67, 661], [2, 3, 11, 11, 61]),
  (4933, [5, 83, 107], [2, 2, 17, 653], [3, 19, 19, 41]),
  (4942, [2, 13, 29, 59], [5, 7, 31, 41], [2, 2, 3, 11, 337]),
  (4946, [2, 113, 197], [211, 211], [2, 2, 2, 3, 5, 7, 53]),
  (4968, [2, 2, 2, 2, 5, 13, 43], [197, 227], [2, 3, 29, 257]),
  (4977, [71, 631], [2, 2, 2, 2, 2, 2, 2, 2, 5, 5, 7], [3, 109, 137]),
  (4993, [5, 89, 101], [2, 2, 2, 2, 53, 53], [3, 71, 211]),
  (5013, [5, 5, 5, 19, 19], [2, 2, 29, 389], [3, 13, 13, 89]),
  (5016, [2, 2, 2, 2, 2, 17, 83], [163, 277], [2, 3, 5, 5, 7, 43]),
  (5020, [2, 2, 11, 13, 79], [73, 619], [2, 3, 17, 443]),
  (5034, [2, 139, 163], [113, 401], [2, 2, 2, 2, 2, 2, 2, 2, 3, 59]),
  (5054, [2, 23, 23, 43], [7, 67, 97], [2, 2, 3, 17, 223]),
  (5064, [2, 2, 2, 2, 7, 11, 37], [79, 577], [2, 3, 71, 107]),
  (5065, [127, 359], [2, 2, 2, 41, 139], [3, 7, 13, 167]),
  (5069, [103, 443], [2, 2, 11, 17, 61], [3, 67, 227]),
  (5088, [2, 2, 2, 5, 5, 229], [13, 13, 271], [2, 3, 17, 449]),
  (5093, [5, 53, 173], [2, 2, 73, 157], [3, 7, 37, 59]),
  (5097, [11, 43, 97], [2, 2, 2, 5, 31, 37], [3, 41, 373])
]

theorem page16_valid : ∀ c ∈ page16, rowOK c := by decide +kernel

def page17 : List Row := [
  (5098, [2, 5, 13, 353], [109, 421], [2, 2, 2, 2, 2, 2, 3, 239]),
  (5106, [2, 7, 7, 7, 67], [19, 41, 59], [2, 2, 2, 3, 5, 383]),
  (5113, [5, 5, 7, 263], [2, 2, 2, 11, 523], [3, 23, 23, 29]),
  (5141, [7, 11, 601], [2, 2, 23, 503], [3, 5, 5, 617]),
  (5151, [199, 233], [2, 97, 239], [3, 5, 11, 281]),
  (5152, [2, 2, 2, 11, 17, 31], [5, 5, 5, 7, 53], [2, 3, 59, 131]),
  (5171, [89, 523], [2, 17, 37, 37], [3, 5, 29, 107]),
  (5182, [2, 83, 281], [5, 19, 491], [2, 2, 3, 13, 13, 23]),
  (5188, [2, 2, 5, 5, 467], [17, 41, 67], [2, 3, 43, 181]),
  (5190, [2, 7, 47, 71], [11, 31, 137], [2, 2, 3, 17, 229]),
  (5195, [101, 463], [2, 103, 227], [3, 11, 13, 109]),
  (5204, [2, 2, 7, 7, 239], [139, 337], [2, 3, 37, 211]),
  (5208, [2, 2, 2, 2, 2, 5, 293], [7, 37, 181], [2, 3, 13, 601]),
  (5229, [11, 11, 389], [2, 2, 7, 41, 41], [3, 29, 541]),
  (5260, [2, 2, 7, 19, 89], [113, 419], [2, 3, 13, 607]),
  (5266, [2, 137, 173], [107, 443], [2, 2, 2, 3, 5, 5, 79]),
  (5296, [2, 2, 2, 59, 101], [13, 19, 193], [2, 3, 5, 7, 227]),
  (5302, [2, 7, 7, 487], [5, 5, 23, 83], [2, 2, 3, 41, 97]),
  (5312, [2, 2, 2, 43, 139], [5, 73, 131], [2, 3, 13, 613]),
  (5332, [2, 2, 13, 13, 71], [5, 29, 331], [2, 3, 19, 421]),
  (5341, [131, 367], [2, 2, 7, 17, 101], [3, 5, 5, 641]),
  (5348, [2, 2, 5, 29, 83], [7, 13, 23, 23], [2, 3, 71, 113]),
  (5373, [5, 17, 569], [2, 2, 107, 113], [3, 7, 7, 7, 47]),
  (5374, [2, 19, 19, 67], [13, 61, 61], [2, 2, 3, 29, 139]),
  (5389, [179, 271], [2, 2, 67, 181], [3, 19, 23, 37]),
  (5432, [2, 2, 2, 2, 2, 2, 2, 2, 191], [5, 7, 11, 127], [2, 3, 29, 281]),
  (5435, [7, 29, 241], [2, 61, 401], [3, 23, 709]),
  (5446, [2, 127, 193], [7, 47, 149], [2, 2, 3, 5, 19, 43]),
  (5458, [2, 5, 17, 17, 17], [73, 673], [2, 2, 2, 3, 23, 89]),
  (5468, [2, 2, 5, 23, 107], [83, 593], [2, 3, 13, 631]),
  (5504, [2, 2, 2, 11, 563], [13, 37, 103], [2, 3, 23, 359]),
  (5519, [7, 47, 151], [2, 59, 421], [3, 29, 571]),
  (5523, [5, 61, 163], [2, 7, 53, 67], [3, 73, 227]),
  (5527, [13, 43, 89], [2, 5, 5, 5, 199], [3, 7, 23, 103]),
  (5532, [2, 2, 59, 211], [5, 23, 433], [2, 3, 43, 193]),
  (5537, [11, 23, 197], [2, 2, 2, 2, 5, 7, 89], [3, 37, 449]),
  (5545, [19, 37, 71], [2, 2, 2, 17, 367], [3, 127, 131]),
  (5564, [2, 2, 19, 659], [11, 29, 157], [2, 3, 17, 491]),
  (5588, [2, 2, 5, 5, 503], [179, 281], [2, 3, 83, 101]),
  (5599, [101, 499], [2, 113, 223], [3, 107, 157]),
  (5608, [2, 2, 2, 2, 5, 631], [11, 13, 353], [2, 3, 47, 179]),
  (5624, [2, 2, 2, 2, 2, 2, 7, 113], [23, 31, 71], [2, 3, 11, 13, 59]),
  (5652, [2, 2, 7, 23, 79], [5, 5, 5, 11, 37], [2, 3, 61, 139]),
  (5693, [5, 37, 277], [2, 2, 23, 557], [3, 19, 29, 31]),
  (5754, [2, 19, 29, 47], [7, 7, 7, 151], [2, 2, 2, 2, 3, 13, 83]),
  (5767, [23, 37, 61], [2, 5, 29, 179], [3, 11, 11, 11, 13]),
  (5790, [2, 11, 23, 103], [13, 19, 211], [2, 2, 3, 43, 101]),
  (5800, [2, 2, 2, 2, 13, 251], [17, 37, 83], [2, 3, 7, 11, 113])
]

theorem page17_valid : ∀ c ∈ page17, rowOK c := by decide +kernel

def page18 : List Row := [
  (5801, [11, 47, 101], [2, 2, 2, 61, 107], [3, 5, 59, 59]),
  (5813, [5, 5, 7, 13, 23], [2, 2, 103, 127], [3, 107, 163]),
  (5836, [2, 2, 23, 571], [131, 401], [2, 3, 5, 17, 103]),
  (5841, [7, 7, 29, 37], [2, 2, 2, 2, 2, 31, 53], [3, 5, 5, 701]),
  (5873, [5, 97, 109], [2, 2, 2, 2, 2, 2, 2, 7, 59], [3, 67, 263]),
  (5896, [2, 2, 2, 2, 31, 107], [73, 727], [2, 3, 5, 29, 61]),
  (5902, [2, 101, 263], [5, 5, 5, 5, 5, 17], [2, 2, 3, 19, 233]),
  (5925, [7, 19, 401], [2, 2, 67, 199], [3, 29, 613]),
  (5957, [29, 43, 43], [2, 2, 5, 7, 383], [3, 61, 293]),
  (5977, [11, 67, 73], [2, 2, 2, 5, 5, 269], [3, 79, 227]),
  (5982, [2, 13, 19, 109], [5, 11, 11, 89], [2, 2, 3, 7, 641]),
  (5994, [2, 53, 509], [163, 331], [2, 2, 2, 2, 2, 2, 3, 281]),
  (6012, [2, 2, 83, 163], [5, 79, 137], [2, 3, 29, 311]),
  (6042, [2, 71, 383], [5, 73, 149], [2, 2, 2, 2, 3, 11, 103]),
  (6053, [5, 17, 641], [2, 2, 53, 257], [3, 11, 13, 127]),
  (6067, [97, 563], [2, 5, 43, 127], [3, 109, 167]),
  (6081, [127, 431], [2, 2, 2, 2, 11, 311], [3, 5, 41, 89]),
  (6091, [109, 503], [2, 79, 347], [3, 5, 5, 17, 43]),
  (6122, [2, 59, 467], [5, 103, 107], [2, 2, 2, 2, 2, 2, 3, 7, 41]),
  (6131, [11, 29, 173], [2, 41, 673], [3, 5, 13, 283]),
  (6150, [2, 89, 311], [197, 281], [2, 2, 3, 7, 659]),
  (6157, [157, 353], [2, 2, 5, 17, 163], [3, 7, 7, 13, 29]),
  (6172, [2, 2, 17, 19, 43], [5, 41, 271], [2, 3, 47, 197]),
  (6177, [7, 13, 13, 47], [2, 2, 2, 2, 5, 5, 139], [3, 43, 431]),
  (6194, [2, 61, 457], [127, 439], [2, 2, 2, 3, 23, 101]),
  (6208, [2, 2, 2, 5, 11, 127], [17, 19, 173], [2, 3, 67, 139]),
  (6218, [2, 5, 29, 193], [97, 577], [2, 2, 2, 2, 2, 3, 11, 53]),
  (6222, [2, 41, 683], [5, 23, 487], [2, 2, 3, 13, 359]),
  (6261, [7, 83, 97], [2, 2, 73, 193], [3, 5, 13, 17, 17]),
  (6263, [5, 5, 5, 11, 41], [2, 71, 397], [3, 19, 23, 43]),
  (6282, [2, 7, 7, 577], [5, 43, 263], [2, 2, 2, 2, 2, 3, 19, 31]),
  (6304, [2, 2, 2, 41, 173], [179, 317], [2, 3, 7, 7, 193]),
  (6314, [2, 157, 181], [7, 23, 353], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 37]),
  (6316, [2, 2, 61, 233], [139, 409], [2, 3, 5, 5, 379]),
  (6318, [2, 5, 11, 11, 47], [29, 37, 53], [2, 2, 3, 7, 677]),
  (6320, [2, 2, 2, 13, 547], [163, 349], [2, 3, 19, 499]),
  (6342, [2, 17, 23, 73], [5, 7, 7, 233], [2, 2, 3, 67, 71]),
  (6346, [2, 13, 13, 13, 13], [239, 239], [2, 2, 2, 2, 2, 3, 5, 7, 17]),
  (6358, [2, 5, 59, 97], [151, 379], [2, 2, 3, 19, 251]),
  (6392, [2, 2, 2, 2, 2, 2, 29, 31], [5, 37, 311], [2, 3, 43, 223]),
  (6407, [101, 571], [2, 5, 73, 79], [3, 47, 409]),
  (6431, [107, 541], [2, 103, 281], [3, 5, 17, 227]),
  (6438, [2, 5, 5, 19, 61], [167, 347], [2, 2, 3, 11, 439]),
  (6455, [97, 599], [2, 11, 19, 139], [3, 107, 181]),
  (6472, [2, 2, 2, 2, 11, 331], [5, 61, 191], [2, 3, 7, 19, 73]),
  (6503, [5, 23, 509], [2, 7, 37, 113], [3, 109, 179]),
  (6506, [2, 7, 47, 89], [157, 373], [2, 2, 2, 2, 2, 2, 3, 5, 61]),
  (6516, [2, 2, 11, 31, 43], [89, 659], [2, 3, 5, 5, 17, 23])
]

theorem page18_valid : ∀ c ∈ page18, rowOK c := by decide +kernel

def page19 : List Row := [
  (6541, [7, 13, 647], [2, 2, 41, 359], [3, 5, 5, 5, 157]),
  (6550, [2, 41, 719], [19, 29, 107], [2, 2, 3, 17, 17, 17]),
  (6595, [23, 29, 89], [2, 67, 443], [3, 47, 421]),
  (6609, [19, 31, 101], [2, 2, 2, 2, 2, 11, 13, 13], [3, 79, 251]),
  (6624, [2, 2, 2, 29, 257], [109, 547], [2, 3, 19, 523]),
  (6634, [2, 73, 409], [211, 283], [2, 2, 2, 2, 2, 2, 3, 311]),
  (6636, [2, 2, 109, 137], [7, 7, 23, 53], [2, 3, 5, 11, 181]),
  (6638, [2, 5, 5, 5, 239], [149, 401], [2, 2, 3, 13, 383]),
  (6647, [19, 47, 67], [2, 5, 31, 193], [3, 7, 7, 11, 37]),
  (6650, [2, 173, 173], [7, 17, 503], [2, 2, 2, 2, 3, 29, 43]),
  (6682, [2, 17, 29, 61], [5, 23, 523], [2, 2, 2, 2, 3, 7, 179]),
  (6702, [2, 7, 31, 139], [5, 5, 19, 127], [2, 2, 3, 11, 457]),
  (6764, [2, 2, 31, 491], [107, 569], [2, 3, 73, 139]),
  (6804, [2, 2, 61, 251], [7, 13, 673], [2, 3, 59, 173]),
  (6809, [167, 367], [2, 2, 2, 47, 163], [3, 31, 659]),
  (6811, [101, 607], [2, 7, 29, 151], [3, 5, 61, 67]),
  (6824, [2, 2, 2, 2, 11, 349], [239, 257], [2, 3, 29, 353]),
  (6837, [19, 41, 79], [2, 2, 5, 17, 181], [3, 73, 281]),
  (6840, [2, 2, 2, 2, 2, 2, 2, 13, 37], [11, 29, 193], [2, 3, 31, 331]),
  (6843, [5, 97, 127], [2, 13, 23, 103], [3, 7, 7, 419]),
  (6854, [2, 109, 283], [17, 19, 191], [2, 2, 3, 53, 97]),
  (6856, [2, 2, 2, 2, 7, 19, 29], [13, 47, 101], [2, 3, 5, 11, 11, 17]),
  (6863, [5, 5, 7, 353], [2, 67, 461], [3, 59, 349]),
  (6877, [7, 37, 239], [2, 2, 5, 5, 619], [3, 47, 439]),
  (6903, [5, 17, 17, 43], [2, 47, 661], [3, 139, 149]),
  (6910, [2, 137, 227], [37, 41, 41], [2, 2, 3, 71, 73]),
  (6946, [2, 43, 727], [103, 607], [2, 2, 2, 3, 5, 521]),
  (6951, [19, 37, 89], [2, 7, 41, 109], [3, 5, 43, 97]),
  (6960, [2, 2, 2, 41, 191], [13, 61, 79], [2, 3, 53, 197]),
  (7013, [5, 5, 5, 5, 101], [2, 2, 43, 367], [3, 53, 397]),
  (7056, [2, 2, 2, 17, 467], [7, 43, 211], [2, 3, 5, 29, 73]),
  (7072, [2, 2, 2, 73, 109], [5, 29, 439], [2, 3, 103, 103]),
  (7083, [5, 41, 311], [2, 127, 251], [3, 79, 269]),
  (7116, [2, 2, 67, 239], [13, 13, 379], [2, 3, 5, 5, 7, 61]),
  (7119, [139, 461], [2, 7, 23, 199], [3, 13, 31, 53]),
  (7129, [7, 89, 103], [2, 2, 2, 13, 617], [3, 73, 293]),
  (7137, [227, 283], [2, 2, 2, 2, 5, 11, 73], [3, 7, 7, 19, 23]),
  (7160, [2, 2, 2, 2, 2, 2, 19, 53], [17, 17, 223], [2, 3, 23, 467]),
  (7165, [11, 11, 13, 41], [2, 2, 23, 701], [3, 7, 37, 83]),
  (7169, [173, 373], [2, 2, 2, 2, 37, 109], [3, 137, 157]),
  (7175, [17, 29, 131], [2, 7, 7, 659], [3, 11, 19, 103]),
  (7181, [109, 593], [2, 2, 11, 13, 113], [3, 5, 31, 139]),
  (7188, [2, 2, 5, 5, 647], [23, 29, 97], [2, 3, 41, 263]),
  (7217, [13, 19, 263], [2, 2, 2, 2, 2, 2, 5, 7, 29], [3, 59, 367]),
  (7219, [181, 359], [2, 53, 613], [3, 11, 11, 179]),
  (7232, [2, 2, 2, 79, 103], [5, 47, 277], [2, 3, 19, 571]),
  (7256, [2, 2, 2, 2, 2, 13, 157], [241, 271], [2, 3, 5, 7, 311]),
  (7291, [29, 31, 73], [2, 11, 19, 157], [3, 5, 5, 5, 5, 5, 7])
]

theorem page19_valid : ∀ c ∈ page19, rowOK c := by decide +kernel

def page20 : List Row := [
  (7333, [5, 43, 307], [2, 2, 29, 569], [3, 7, 7, 449]),
  (7399, [13, 47, 109], [2, 7, 67, 71], [3, 79, 281]),
  (7407, [11, 11, 19, 29], [2, 5, 59, 113], [3, 71, 313]),
  (7431, [211, 317], [2, 53, 631], [3, 5, 7, 7, 7, 13]),
  (7462, [2, 11, 43, 71], [5, 7, 19, 101], [2, 2, 3, 29, 193]),
  (7478, [2, 5, 53, 127], [11, 29, 211], [2, 2, 3, 71, 79]),
  (7481, [17, 17, 233], [2, 2, 2, 19, 443], [3, 5, 67, 67]),
  (7483, [5, 19, 709], [2, 7, 17, 283], [3, 11, 13, 157]),
  (7507, [7, 7, 7, 197], [2, 5, 29, 233], [3, 101, 223]),
  (7529, [13, 13, 401], [2, 2, 2, 43, 197], [3, 7, 7, 461]),
  (7533, [5, 71, 191], [2, 2, 11, 23, 67], [3, 97, 233]),
  (7541, [103, 659], [2, 2, 71, 239], [3, 5, 5, 5, 181]),
  (7543, [5, 37, 367], [2, 83, 409], [3, 7, 53, 61]),
  (7557, [251, 271], [2, 2, 5, 19, 179], [3, 7, 41, 79]),
  (7561, [11, 23, 269], [2, 2, 2, 47, 181], [3, 5, 13, 349]),
  (7584, [2, 2, 2, 7, 23, 53], [13, 59, 89], [2, 3, 31, 367]),
  (7608, [2, 2, 2, 2, 2, 2, 2, 5, 107], [31, 47, 47], [2, 3, 101, 113]),
  (7649, [11, 11, 569], [2, 2, 2, 2, 13, 331], [3, 53, 433]),
  (7658, [2, 5, 61, 113], [7, 43, 229], [2, 2, 2, 2, 2, 2, 3, 359]),
  (7706, [2, 79, 439], [139, 499], [2, 2, 2, 2, 3, 5, 17, 17]),
  (7714, [2, 149, 233], [7, 7, 13, 109], [2, 2, 2, 3, 11, 263]),
  (7716, [2, 2, 97, 179], [199, 349], [2, 3, 5, 5, 463]),
  (7726, [2, 11, 29, 109], [197, 353], [2, 2, 3, 5, 19, 61]),
  (7727, [157, 443], [2, 5, 5, 13, 107], [3, 97, 239]),
  (7736, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 17], [179, 389], [2, 3, 5, 11, 211]),
  (7746, [2, 71, 491], [113, 617], [2, 2, 2, 3, 5, 7, 83]),
  (7762, [2, 181, 193], [5, 89, 157], [2, 2, 2, 3, 41, 71]),
  (7770, [2, 11, 11, 17, 17], [7, 97, 103], [2, 2, 2, 2, 3, 31, 47]),
  (7774, [2, 59, 593], [167, 419], [2, 2, 3, 7, 7, 7, 17]),
  (7786, [2, 67, 523], [11, 23, 277], [2, 2, 2, 2, 2, 2, 3, 5, 73]),
  (7787, [7, 17, 19, 31], [2, 5, 43, 163], [3, 61, 383]),
  (7802, [2, 13, 37, 73], [5, 5, 53, 53], [2, 2, 2, 2, 3, 7, 11, 19]),
  (7859, [127, 557], [2, 113, 313], [3, 17, 19, 73]),
  (7861, [173, 409], [2, 2, 7, 7, 19, 19], [3, 5, 53, 89]),
  (7872, [2, 2, 2, 17, 521], [5, 37, 383], [2, 3, 7, 7, 241]),
  (7909, [257, 277], [2, 2, 13, 37, 37], [3, 61, 389]),
  (7935, [11, 43, 151], [2, 13, 41, 67], [3, 7, 19, 179]),
  (7947, [233, 307], [2, 5, 23, 311], [3, 113, 211]),
  (7952, [2, 2, 2, 23, 389], [5, 5, 7, 409], [2, 3, 79, 151]),
  (7961, [131, 547], [2, 2, 2, 13, 13, 53], [3, 5, 17, 281]),
  (7984, [2, 2, 2, 13, 691], [11, 47, 139], [2, 3, 7, 29, 59]),
  (8041, [157, 461], [2, 2, 2, 83, 109], [3, 5, 5, 5, 193]),
  (8061, [37, 37, 53], [2, 2, 11, 17, 97], [3, 5, 7, 691]),
  (8078, [2, 5, 11, 661], [7, 13, 17, 47], [2, 2, 3, 73, 83]),
  (8094, [2, 73, 499], [11, 37, 179], [2, 2, 3, 13, 467]),
  (8099, [269, 271], [2, 7, 41, 127], [3, 11, 47, 47]),
  (8113, [5, 5, 23, 127], [2, 2, 2, 2, 2, 2, 7, 163], [3, 101, 241]),
  (8114, [2, 13, 53, 53], [199, 367], [2, 2, 2, 3, 17, 179])
]

theorem page20_valid : ∀ c ∈ page20, rowOK c := by decide +kernel

def page21 : List Row := [
  (8127, [13, 17, 331], [2, 5, 5, 7, 11, 19], [3, 37, 659]),
  (8128, [2, 2, 2, 5, 31, 59], [149, 491], [2, 3, 89, 137]),
  (8131, [163, 449], [2, 23, 37, 43], [3, 5, 7, 17, 41]),
  (8146, [2, 61, 601], [17, 19, 227], [2, 2, 2, 3, 5, 13, 47]),
  (8159, [23, 31, 103], [2, 73, 503], [3, 7, 13, 269]),
  (8170, [2, 83, 443], [151, 487], [2, 2, 2, 2, 2, 2, 3, 383]),
  (8172, [2, 2, 7, 37, 71], [5, 47, 313], [2, 3, 13, 23, 41]),
  (8193, [5, 7, 7, 7, 43], [2, 2, 2, 2, 11, 419], [3, 47, 523]),
  (8198, [2, 5, 47, 157], [113, 653], [2, 2, 3, 11, 13, 43]),
  (8205, [13, 13, 19, 23], [2, 2, 37, 499], [3, 103, 239]),
  (8220, [2, 2, 53, 349], [241, 307], [2, 3, 11, 19, 59]),
  (8232, [2, 2, 2, 2, 11, 421], [5, 7, 29, 73], [2, 3, 53, 233]),
  (8275, [211, 353], [2, 167, 223], [3, 11, 37, 61]),
  (8313, [5, 5, 41, 73], [2, 2, 2, 47, 199], [3, 7, 7, 509]),
  (8336, [2, 2, 2, 83, 113], [11, 19, 359], [2, 3, 5, 41, 61]),
  (8338, [2, 5, 5, 19, 79], [13, 23, 251], [2, 2, 2, 3, 53, 59]),
  (8341, [193, 389], [2, 2, 137, 137], [3, 5, 5, 7, 11, 13]),
  (8386, [2, 11, 47, 73], [7, 41, 263], [2, 2, 2, 3, 5, 17, 37]),
  (8390, [2, 61, 619], [13, 37, 157], [2, 2, 3, 7, 29, 31]),
  (8393, [5, 29, 521], [2, 2, 2, 7, 19, 71], [3, 13, 13, 149]),
  (8432, [2, 2, 2, 53, 179], [5, 43, 353], [2, 3, 7, 13, 139]),
  (8451, [29, 43, 61], [2, 73, 521], [3, 5, 11, 461]),
  (8452, [2, 2, 7, 11, 13, 19], [5, 5, 17, 179], [2, 3, 31, 409]),
  (8456, [2, 2, 2, 2, 67, 71], [7, 83, 131], [2, 3, 5, 43, 59]),
  (8509, [19, 29, 139], [2, 2, 41, 467], [3, 7, 7, 521]),
  (8512, [2, 2, 2, 61, 157], [5, 7, 11, 199], [2, 3, 113, 113]),
  (8523, [5, 67, 229], [2, 11, 11, 317], [3, 7, 13, 281]),
  (8539, [151, 509], [2, 83, 463], [3, 11, 17, 137]),
  (8554, [2, 137, 281], [7, 17, 647], [2, 2, 2, 2, 2, 2, 3, 401]),
  (8561, [251, 307], [2, 2, 2, 2, 2, 2, 2, 2, 7, 43], [3, 5, 11, 467]),
  (8569, [13, 17, 349], [2, 2, 2, 31, 311], [3, 47, 547]),
  (8573, [5, 11, 23, 61], [2, 2, 101, 191], [3, 17, 17, 89]),
  (8600, [2, 2, 2, 2, 2, 41, 59], [11, 31, 227], [2, 3, 7, 19, 97]),
  (8617, [11, 11, 641], [2, 2, 2, 5, 7, 277], [3, 103, 251]),
  (8623, [5, 19, 19, 43], [2, 151, 257], [3, 41, 631]),
  (8632, [2, 2, 2, 2, 2, 2, 2, 607], [5, 41, 379], [2, 3, 23, 563]),
  (8638, [2, 5, 5, 5, 311], [7, 29, 383], [2, 2, 3, 11, 19, 31]),
  (8642, [2, 19, 23, 89], [5, 47, 331], [2, 2, 2, 3, 7, 463]),
  (8689, [197, 397], [2, 2, 2, 2, 2, 2, 2, 13, 47], [3, 131, 199]),
  (8697, [7, 53, 211], [2, 2, 2, 5, 19, 103], [3, 97, 269]),
  (8705, [11, 17, 419], [2, 2, 2, 2, 59, 83], [3, 7, 7, 13, 41]),
  (8707, [109, 719], [2, 5, 17, 461], [3, 151, 173]),
  (8718, [2, 5, 7, 19, 59], [131, 599], [2, 2, 3, 13, 503]),
  (8724, [2, 2, 67, 293], [17, 31, 149], [2, 3, 23, 569]),
  (8733, [5, 79, 199], [2, 2, 43, 457], [3, 7, 19, 197]),
  (8739, [7, 17, 661], [2, 67, 587], [3, 157, 167]),
  (8752, [2, 2, 2, 43, 229], [5, 5, 23, 137], [2, 3, 19, 691]),
  (8757, [23, 23, 149], [2, 2, 5, 7, 563], [3, 13, 43, 47])
]

theorem page21_valid : ∀ c ∈ page21, rowOK c := by decide +kernel

def page22 : List Row := [
  (8763, [5, 5, 5, 631], [2, 113, 349], [3, 61, 431]),
  (8787, [139, 569], [2, 5, 11, 719], [3, 41, 643]),
  (8803, [5, 13, 23, 53], [2, 173, 229], [3, 7, 7, 7, 7, 11]),
  (8809, [7, 47, 241], [2, 2, 2, 11, 17, 53], [3, 13, 19, 107]),
  (8828, [2, 2, 5, 29, 137], [181, 439], [2, 3, 17, 19, 41]),
  (8851, [7, 19, 599], [2, 61, 653], [3, 5, 47, 113]),
  (8880, [2, 2, 2, 97, 103], [257, 311], [2, 3, 7, 11, 173]),
  (8886, [2, 7, 29, 197], [11, 11, 661], [2, 2, 3, 5, 31, 43]),
  (8908, [2, 2, 5, 19, 211], [11, 37, 197], [2, 3, 7, 23, 83]),
  (8912, [2, 2, 2, 37, 271], [5, 61, 263], [2, 3, 29, 461]),
  (8928, [2, 2, 2, 5, 7, 7, 41], [17, 29, 163], [2, 3, 59, 227]),
  (8936, [2, 2, 2, 2, 11, 457], [13, 23, 269], [2, 3, 5, 7, 383]),
  (8980, [2, 2, 11, 11, 167], [131, 617], [2, 3, 19, 709]),
  (9002, [2, 11, 29, 127], [5, 5, 7, 463], [2, 2, 2, 2, 2, 2, 2, 3, 211]),
  (9009, [131, 619], [2, 2, 2, 2, 2, 2, 7, 181], [3, 151, 179]),
  (9034, [2, 109, 373], [31, 43, 61], [2, 2, 2, 2, 2, 3, 7, 11, 11]),
  (9058, [2, 5, 31, 263], [7, 19, 613], [2, 2, 2, 3, 43, 79]),
  (9074, [2, 97, 421], [23, 53, 67], [2, 2, 2, 3, 41, 83]),
  (9127, [113, 727], [2, 5, 5, 31, 53], [3, 139, 197]),
  (9138, [2, 5, 5, 5, 7, 47], [233, 353], [2, 2, 2, 3, 23, 149]),
  (9144, [2, 2, 2, 2, 2, 2, 2, 643], [13, 13, 487], [2, 3, 11, 29, 43]),
  (9166, [2, 7, 71, 83], [17, 23, 211], [2, 2, 3, 5, 5, 5, 5, 11]),
  (9190, [2, 59, 701], [181, 457], [2, 2, 3, 61, 113]),
  (9240, [2, 2, 2, 2, 2, 23, 113], [7, 109, 109], [2, 3, 83, 167]),
  (9286, [2, 23, 23, 79], [19, 53, 83], [2, 2, 3, 5, 7, 199]),
  (9292, [2, 2, 7, 29, 103], [5, 43, 389], [2, 3, 53, 263]),
  (9320, [2, 2, 2, 2, 7, 7, 107], [149, 563], [2, 3, 11, 31, 41]),
  (9373, [5, 47, 359], [2, 2, 7, 23, 131], [3, 61, 461]),
  (9394, [2, 67, 631], [7, 47, 257], [2, 2, 2, 3, 13, 271]),
  (9400, [2, 2, 2, 2, 2, 2, 2, 661], [19, 61, 73], [2, 3, 59, 239]),
  (9402, [2, 17, 19, 131], [5, 5, 5, 677], [2, 2, 2, 2, 3, 41, 43]),
  (9424, [2, 2, 2, 23, 461], [271, 313], [2, 3, 67, 211]),
  (9443, [5, 89, 191], [2, 7, 13, 467], [3, 41, 691]),
  (9444, [2, 2, 79, 269], [167, 509], [2, 3, 31, 457]),
  (9445, [151, 563], [2, 2, 53, 401], [3, 43, 659]),
  (9450, [2, 71, 599], [7, 29, 419], [2, 2, 2, 2, 2, 2, 3, 443]),
  (9453, [5, 7, 11, 13, 17], [2, 2, 89, 239], [3, 79, 359]),
  (9482, [2, 139, 307], [5, 13, 13, 101], [2, 2, 2, 2, 2, 3, 7, 127]),
  (9488, [2, 2, 2, 5, 5, 7, 61], [23, 47, 79], [2, 3, 43, 331]),
  (9489, [223, 383], [2, 2, 2, 2, 2, 17, 157], [3, 7, 7, 7, 83]),
  (9495, [7, 29, 421], [2, 13, 19, 173], [3, 61, 467]),
  (9504, [2, 2, 2, 17, 17, 37], [131, 653], [2, 3, 53, 269]),
  (9506, [2, 179, 239], [7, 17, 719], [2, 2, 2, 3, 5, 23, 31]),
  (9521, [17, 71, 71], [2, 2, 2, 2, 2, 2, 13, 103], [3, 5, 29, 197]),
  (9529, [199, 431], [2, 2, 2, 71, 151], [3, 11, 23, 113]),
  (9538, [2, 5, 5, 17, 101], [293, 293], [2, 2, 2, 3, 7, 7, 73]),
  (9557, [13, 13, 509], [2, 2, 5, 11, 17, 23], [3, 53, 541]),
  (9585, [11, 11, 23, 31], [2, 2, 2, 2, 2, 2, 2, 2, 337], [3, 149, 193])
]

theorem page22_valid : ∀ c ∈ page22, rowOK c := by decide +kernel

def page23 : List Row := [
  (9611, [19, 29, 157], [2, 7, 37, 167], [3, 5, 73, 79]),
  (9685, [179, 487], [2, 2, 19, 31, 37], [3, 7, 7, 593]),
  (9692, [2, 2, 113, 193], [5, 73, 239], [2, 3, 7, 31, 67]),
  (9706, [2, 11, 11, 19, 19], [199, 439], [2, 2, 2, 2, 2, 2, 3, 5, 7, 13]),
  (9713, [5, 5, 13, 269], [2, 2, 2, 2, 2, 2, 2, 683], [3, 7, 23, 181]),
  (9725, [17, 19, 271], [2, 2, 79, 277], [3, 163, 179]),
  (9744, [2, 2, 2, 19, 577], [7, 11, 17, 67], [2, 3, 47, 311]),
  (9778, [2, 5, 13, 677], [17, 31, 167], [2, 2, 2, 3, 19, 193]),
  (9810, [2, 7, 7, 17, 53], [11, 23, 349], [2, 2, 2, 3, 13, 283]),
  (9811, [233, 379], [2, 67, 659], [3, 5, 7, 29, 29]),
  (9846, [2, 73, 607], [13, 17, 401], [2, 2, 3, 5, 7, 211]),
  (9848, [2, 2, 2, 2, 2, 2, 5, 277], [137, 647], [2, 3, 11, 17, 79]),
  (9863, [5, 5, 53, 67], [2, 7, 17, 373], [3, 127, 233]),
  (9885, [193, 461], [2, 2, 13, 29, 59], [3, 47, 631]),
  (9898, [2, 5, 59, 151], [7, 11, 13, 89], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 29]),
  (9908, [2, 2, 5, 7, 7, 7, 13], [257, 347], [2, 3, 89, 167]),
  (9916, [2, 2, 53, 421], [149, 599], [2, 3, 5, 5, 5, 7, 17]),
  (9930, [2, 23, 29, 67], [139, 643], [2, 2, 2, 2, 2, 3, 7, 7, 19]),
  (9960, [2, 2, 2, 2, 13, 431], [157, 571], [2, 3, 67, 223]),
  (9962, [2, 107, 419], [5, 79, 227], [2, 2, 2, 2, 2, 2, 3, 467]),
  (9997, [17, 67, 79], [2, 2, 5, 11, 409], [3, 89, 337]),
  (10014, [2, 11, 17, 241], [173, 521], [2, 2, 3, 7, 29, 37]),
  (10057, [131, 691], [2, 2, 2, 5, 31, 73], [3, 11, 13, 211]),
  (10066, [2, 89, 509], [7, 7, 43, 43], [2, 2, 2, 3, 5, 5, 151]),
  (10088, [2, 2, 2, 2, 5, 5, 227], [29, 31, 101], [2, 3, 37, 409]),
  (10090, [2, 7, 13, 499], [197, 461], [2, 2, 2, 2, 2, 2, 3, 11, 43]),
  (10104, [2, 2, 2, 2, 2, 2, 7, 7, 29], [199, 457], [2, 3, 23, 659]),
  (10112, [2, 2, 2, 31, 367], [5, 109, 167], [2, 3, 7, 11, 197]),
  (10133, [5, 17, 29, 37], [2, 2, 151, 151], [3, 7, 43, 101]),
  (10158, [2, 5, 41, 223], [13, 13, 541], [2, 2, 3, 19, 401]),
  (10189, [293, 313], [2, 2, 101, 227], [3, 7, 11, 397]),
  (10193, [5, 59, 311], [2, 2, 2, 2, 2, 47, 61], [3, 53, 577]),
  (10239, [157, 587], [2, 11, 59, 71], [3, 13, 17, 139]),
  (10247, [149, 619], [2, 5, 23, 401], [3, 71, 433]),
  (10281, [37, 41, 61], [2, 2, 2, 43, 269], [3, 5, 31, 199]),
  (10288, [2, 2, 2, 5, 5, 463], [13, 17, 419], [2, 3, 11, 23, 61]),
  (10316, [2, 2, 139, 167], [11, 23, 367], [2, 3, 5, 5, 619]),
  (10343, [5, 43, 433], [2, 89, 523], [3, 7, 11, 13, 31]),
  (10346, [2, 101, 461], [7, 53, 251], [2, 2, 2, 2, 2, 2, 3, 5, 97]),
  (10391, [7, 31, 431], [2, 101, 463], [3, 5, 5, 29, 43]),
  (10402, [2, 13, 13, 277], [5, 5, 5, 7, 107], [2, 2, 2, 3, 47, 83]),
  (10462, [2, 197, 239], [5, 37, 509], [2, 2, 3, 7, 19, 59]),
  (10477, [181, 521], [2, 2, 5, 5, 23, 41], [3, 17, 43, 43]),
  (10496, [2, 2, 2, 7, 7, 241], [13, 13, 13, 43], [2, 3, 5, 47, 67]),
  (10521, [281, 337], [2, 2, 2, 7, 19, 89], [3, 5, 59, 107]),
  (10550, [2, 79, 601], [269, 353], [2, 2, 3, 41, 193]),
  (10586, [2, 11, 61, 71], [151, 631], [2, 2, 2, 2, 3, 5, 397]),
  (10594, [2, 7, 7, 7, 139], [17, 71, 79], [2, 2, 2, 3, 29, 137])
]

theorem page23_valid : ∀ c ∈ page23, rowOK c := by decide +kernel

def page24 : List Row := [
  (10596, [2, 2, 113, 211], [283, 337], [2, 3, 5, 11, 17, 17]),
  (10638, [2, 5, 5, 5, 383], [23, 23, 181], [2, 2, 3, 79, 101]),
  (10679, [277, 347], [2, 11, 17, 257], [3, 7, 23, 199]),
  (10710, [2, 157, 307], [7, 47, 293], [2, 2, 3, 29, 277]),
  (10723, [5, 97, 199], [2, 11, 41, 107], [3, 53, 607]),
  (10728, [2, 2, 2, 2, 5, 17, 71], [223, 433], [2, 3, 7, 11, 11, 19]),
  (10746, [2, 137, 353], [311, 311], [2, 2, 2, 2, 3, 5, 13, 31]),
  (10764, [2, 2, 53, 457], [17, 41, 139], [2, 3, 67, 241]),
  (10779, [13, 17, 439], [2, 179, 271], [3, 73, 443]),
  (10780, [2, 2, 127, 191], [7, 83, 167], [2, 3, 103, 157]),
  (10795, [11, 11, 11, 73], [2, 13, 37, 101], [3, 139, 233]),
  (10815, [311, 313], [2, 7, 17, 409], [3, 71, 457]),
  (10825, [7, 31, 449], [2, 2, 2, 19, 641], [3, 47, 691]),
  (10864, [2, 2, 2, 17, 719], [7, 61, 229], [2, 3, 43, 379]),
  (10866, [2, 79, 619], [11, 17, 523], [2, 2, 2, 3, 5, 5, 163]),
  (10870, [2, 13, 53, 71], [227, 431], [2, 2, 3, 31, 263]),
  (10883, [5, 11, 13, 137], [2, 17, 43, 67], [3, 103, 317]),
  (10887, [29, 31, 109], [2, 5, 41, 239], [3, 89, 367]),
  (10902, [2, 7, 43, 163], [5, 5, 5, 5, 157], [2, 2, 3, 13, 17, 37]),
  (10937, [7, 7, 7, 7, 41], [2, 2, 2, 5, 23, 107], [3, 11, 19, 157]),
  (10949, [11, 17, 17, 31], [2, 2, 71, 347], [3, 107, 307]),
  (10971, [11, 47, 191], [2, 97, 509], [3, 5, 29, 227]),
  (11000, [2, 2, 2, 2, 2, 2, 7, 13, 17], [181, 547], [2, 3, 29, 569]),
  (11020, [2, 2, 137, 181], [11, 71, 127], [2, 3, 61, 271]),
  (11042, [2, 7, 31, 229], [5, 11, 13, 139], [2, 2, 2, 3, 41, 101]),
  (11050, [2, 223, 223], [271, 367], [2, 2, 2, 2, 2, 2, 2, 3, 7, 37]),
  (11065, [13, 47, 163], [2, 2, 2, 59, 211], [3, 89, 373]),
  (11099, [283, 353], [2, 199, 251], [3, 7, 67, 71]),
  (11112, [2, 2, 2, 2, 7, 19, 47], [5, 83, 241], [2, 3, 79, 211]),
  (11133, [5, 7, 7, 409], [2, 2, 13, 41, 47], [3, 127, 263]),
  (11141, [149, 673], [2, 2, 11, 43, 53], [3, 5, 5, 7, 191]),
  (11161, [7, 113, 127], [2, 2, 2, 29, 433], [3, 5, 37, 181]),
  (11162, [2, 191, 263], [5, 71, 283], [2, 2, 2, 2, 3, 7, 13, 23]),
  (11206, [2, 29, 37, 47], [17, 17, 349], [2, 2, 3, 5, 41, 41]),
  (11208, [2, 2, 2, 2, 5, 13, 97], [281, 359], [2, 3, 17, 23, 43]),
  (11218, [2, 5, 23, 439], [11, 67, 137], [2, 2, 2, 3, 7, 601]),
  (11224, [2, 2, 2, 2, 2, 7, 11, 41], [13, 19, 409], [2, 3, 113, 149]),
  (11233, [5, 73, 277], [2, 2, 2, 2, 71, 89], [3, 67, 503]),
  (11272, [2, 2, 2, 2, 17, 373], [5, 103, 197], [2, 3, 37, 457]),
  (11274, [2, 113, 449], [17, 47, 127], [2, 2, 2, 2, 2, 3, 7, 151]),
  (11290, [2, 11, 31, 149], [307, 331], [2, 2, 2, 2, 3, 29, 73]),
  (11300, [2, 2, 47, 541], [19, 53, 101], [2, 3, 11, 23, 67]),
  (11306, [2, 17, 41, 73], [11, 11, 29, 29], [2, 2, 2, 2, 2, 2, 2, 3, 5, 53]),
  (11322, [2, 7, 29, 251], [5, 89, 229], [2, 2, 2, 2, 3, 11, 193]),
  (11361, [293, 349], [2, 2, 2, 2, 7, 11, 83], [3, 5, 17, 401]),
  (11373, [5, 59, 347], [2, 2, 157, 163], [3, 149, 229]),
  (11413, [5, 5, 7, 587], [2, 2, 61, 421], [3, 97, 353]),
  (11438, [2, 5, 5, 29, 71], [7, 7, 11, 191], [2, 2, 3, 23, 373])
]

theorem page24_valid : ∀ c ∈ page24, rowOK c := by decide +kernel

def page25 : List Row := [
  (11442, [2, 13, 17, 233], [5, 43, 479], [2, 2, 2, 3, 7, 613]),
  (11450, [2, 227, 227], [257, 401], [2, 2, 2, 2, 3, 19, 113]),
  (11452, [2, 2, 73, 353], [5, 5, 7, 19, 31], [2, 3, 41, 419]),
  (11475, [179, 577], [2, 113, 457], [3, 173, 199]),
  (11510, [2, 11, 17, 277], [13, 13, 613], [2, 2, 3, 89, 97]),
  (11596, [2, 2, 97, 269], [29, 59, 61], [2, 3, 5, 7, 7, 71]),
  (11629, [17, 47, 131], [2, 2, 137, 191], [3, 139, 251]),
  (11638, [2, 5, 5, 5, 419], [31, 31, 109], [2, 2, 3, 7, 29, 43]),
  (11650, [2, 13, 37, 109], [23, 47, 97], [2, 2, 2, 3, 17, 257]),
  (11665, [7, 53, 283], [2, 2, 2, 2, 2, 17, 193], [3, 79, 443]),
  (11674, [2, 107, 491], [179, 587], [2, 2, 2, 2, 3, 11, 199]),
  (11701, [19, 23, 241], [2, 2, 113, 233], [3, 5, 7, 17, 59]),
  (11718, [2, 5, 53, 199], [7, 13, 19, 61], [2, 2, 3, 11, 17, 47]),
  (11724, [2, 2, 23, 31, 37], [11, 53, 181], [2, 3, 43, 409]),
  (11728, [2, 2, 2, 5, 7, 13, 29], [283, 373], [2, 3, 73, 241]),
  (11744, [2, 2, 2, 73, 181], [13, 47, 173], [2, 3, 79, 223]),
  (11805, [7, 43, 353], [2, 2, 101, 263], [3, 107, 331]),
  (11809, [157, 677], [2, 2, 2, 2, 7, 13, 73], [3, 71, 499]),
  (11862, [2, 11, 23, 211], [5, 131, 163], [2, 2, 3, 7, 31, 41]),
  (11928, [2, 2, 2, 2, 2, 5, 11, 61], [7, 7, 7, 313], [2, 3, 29, 617]),
  (11942, [2, 223, 241], [5, 7, 37, 83], [2, 2, 3, 13, 13, 53]),
  (11988, [2, 2, 5, 5, 13, 83], [11, 17, 577], [2, 3, 7, 7, 367]),
  (12022, [2, 7, 59, 131], [5, 17, 19, 67], [2, 2, 3, 71, 127]),
  (12086, [2, 109, 499], [181, 601], [2, 2, 3, 5, 7, 7, 37]),
  (12096, [2, 2, 2, 31, 439], [7, 103, 151], [2, 3, 5, 19, 191]),
  (12116, [2, 2, 137, 199], [167, 653], [2, 3, 5, 5, 727]),
  (12131, [13, 37, 227], [2, 7, 11, 709], [3, 5, 29, 251]),
  (12134, [2, 7, 29, 269], [13, 31, 271], [2, 2, 3, 19, 479]),
  (12153, [5, 131, 167], [2, 2, 2, 11, 11, 113], [3, 19, 19, 101]),
  (12163, [5, 5, 29, 151], [2, 127, 431], [3, 7, 13, 401]),
  (12164, [2, 2, 101, 271], [11, 37, 269], [2, 3, 71, 257]),
  (12186, [2, 173, 317], [11, 13, 13, 59], [2, 2, 2, 2, 3, 5, 457]),
  (12191, [179, 613], [2, 83, 661], [3, 5, 5, 7, 11, 19]),
  (12193, [5, 47, 467], [2, 2, 2, 2, 19, 19, 19], [3, 157, 233]),
  (12202, [2, 89, 617], [5, 5, 23, 191], [2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 13]),
  (12290, [2, 19, 41, 71], [13, 67, 127], [2, 2, 2, 3, 11, 419]),
  (12382, [2, 103, 541], [5, 31, 719], [2, 2, 3, 37, 251]),
  (12413, [5, 5, 41, 109], [2, 2, 17, 31, 53], [3, 167, 223]),
  (12467, [11, 101, 101], [2, 5, 7, 7, 229], [3, 113, 331]),
  (12468, [2, 2, 5, 31, 181], [293, 383], [2, 3, 59, 317]),
  (12514, [2, 199, 283], [163, 691], [2, 2, 2, 3, 13, 19, 19]),
  (12518, [2, 5, 19, 593], [307, 367], [2, 2, 3, 41, 229]),
  (12577, [11, 41, 251], [2, 2, 2, 2, 5, 5, 283], [3, 97, 389]),
  (12611, [223, 509], [2, 19, 29, 103], [3, 5, 7, 23, 47]),
  (12613, [5, 5, 19, 239], [2, 2, 101, 281], [3, 79, 479]),
  (12618, [2, 5, 41, 277], [337, 337], [2, 2, 2, 2, 2, 3, 7, 13, 13]),
  (12649, [17, 37, 181], [2, 2, 2, 7, 19, 107], [3, 137, 277]),
  (12677, [13, 67, 131], [2, 2, 5, 5, 7, 163], [3, 73, 521])
]

theorem page25_valid : ∀ c ∈ page25, rowOK c := by decide +kernel

def page26 : List Row := [
  (12693, [5, 73, 313], [2, 2, 13, 13, 13, 13], [3, 113, 337]),
  (12761, [331, 347], [2, 2, 2, 7, 7, 293], [3, 5, 13, 19, 31]),
  (12823, [5, 41, 563], [2, 13, 23, 193], [3, 17, 31, 73]),
  (12840, [2, 2, 2, 2, 31, 233], [163, 709], [2, 3, 11, 17, 103]),
  (12851, [23, 47, 107], [2, 151, 383], [3, 5, 11, 701]),
  (12856, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 113], [251, 461], [2, 3, 5, 7, 19, 29]),
  (12863, [5, 5, 11, 421], [2, 107, 541], [3, 7, 37, 149]),
  (12923, [5, 43, 541], [2, 11, 17, 311], [3, 137, 283]),
  (12945, [37, 47, 67], [2, 2, 2, 2, 2, 11, 331], [3, 71, 547]),
  (12966, [2, 23, 43, 59], [13, 47, 191], [2, 2, 3, 5, 5, 389]),
  (13002, [2, 7, 13, 643], [5, 5, 31, 151], [2, 2, 2, 2, 2, 3, 23, 53]),
  (13012, [2, 2, 19, 23, 67], [5, 59, 397], [2, 3, 131, 149]),
  (13016, [2, 2, 2, 2, 2, 7, 523], [193, 607], [2, 3, 5, 5, 11, 71]),
  (13021, [163, 719], [2, 2, 83, 353], [3, 5, 13, 601]),
  (13023, [5, 7, 17, 197], [2, 103, 569], [3, 89, 439]),
  (13067, [13, 83, 109], [2, 5, 19, 619], [3, 197, 199]),
  (13128, [2, 2, 2, 2, 5, 7, 211], [173, 683], [2, 3, 47, 419]),
  (13143, [5, 59, 401], [2, 11, 19, 283], [3, 7, 43, 131]),
  (13145, [13, 19, 479], [2, 2, 2, 23, 643], [3, 113, 349]),
  (13166, [2, 193, 307], [163, 727], [2, 2, 3, 5, 5, 5, 79]),
  (13181, [31, 43, 89], [2, 2, 7, 19, 223], [3, 5, 11, 719]),
  (13248, [2, 2, 2, 5, 11, 271], [43, 47, 59], [2, 3, 7, 17, 167]),
  (13261, [7, 17, 17, 59], [2, 2, 53, 563], [3, 5, 73, 109]),
  (13278, [2, 5, 17, 19, 37], [13, 29, 317], [2, 2, 3, 23, 433]),
  (13288, [2, 2, 2, 2, 5, 5, 13, 23], [199, 601], [2, 3, 31, 643]),
  (13303, [5, 7, 11, 311], [2, 131, 457], [3, 107, 373]),
  (13306, [2, 233, 257], [23, 41, 127], [2, 2, 2, 2, 3, 5, 499]),
  (13353, [5, 13, 43, 43], [2, 2, 2, 83, 181], [3, 7, 59, 97]),
  (13386, [2, 107, 563], [211, 571], [2, 2, 2, 2, 2, 3, 5, 251]),
  (13426, [2, 23, 37, 71], [7, 61, 283], [2, 2, 2, 3, 5, 19, 53]),
  (13436, [2, 2, 7, 7, 617], [31, 47, 83], [2, 3, 5, 29, 139]),
  (13473, [5, 79, 307], [2, 2, 2, 2, 11, 13, 53], [3, 83, 487]),
  (13489, [167, 727], [2, 2, 2, 2, 2, 2, 7, 271], [3, 11, 13, 283]),
  (13513, [5, 5, 5, 7, 139], [2, 2, 2, 23, 661], [3, 71, 571]),
  (13522, [2, 13, 31, 151], [5, 101, 241], [2, 2, 2, 3, 11, 461]),
  (13539, [233, 523], [2, 11, 29, 191], [3, 151, 269]),
  (13552, [2, 2, 2, 79, 193], [5, 5, 7, 17, 41], [2, 3, 29, 701]),
  (13561, [13, 41, 229], [2, 2, 2, 11, 19, 73], [3, 5, 79, 103]),
  (13632, [2, 2, 2, 7, 7, 313], [5, 53, 463], [2, 3, 11, 11, 13, 13]),
  (13643, [5, 41, 599], [2, 7, 7, 7, 179], [3, 11, 61, 61]),
  (13646, [2, 7, 31, 283], [263, 467], [2, 2, 3, 5, 23, 89]),
  (13697, [43, 47, 61], [2, 2, 2, 2, 5, 23, 67], [3, 13, 29, 109]),
  (13730, [2, 7, 7, 13, 97], [191, 647], [2, 2, 2, 3, 19, 271]),
  (13735, [181, 683], [2, 113, 547], [3, 89, 463]),
  (13788, [2, 2, 5, 5, 17, 73], [193, 643], [2, 3, 13, 37, 43]),
  (13808, [2, 2, 2, 5, 13, 239], [19, 31, 211], [2, 3, 7, 11, 269]),
  (13824, [2, 2, 2, 103, 151], [13, 17, 563], [2, 3, 89, 233]),
  (13850, [2, 157, 397], [13, 43, 223], [2, 2, 2, 2, 3, 7, 7, 53])
]

theorem page26_valid : ∀ c ∈ page26, rowOK c := by decide +kernel

def page27 : List Row := [
  (13880, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 61], [11, 41, 277], [2, 3, 47, 443]),
  (13897, [11, 83, 137], [2, 2, 2, 5, 53, 59], [3, 173, 241]),
  (13912, [2, 2, 2, 2, 2, 7, 13, 43], [5, 79, 317], [2, 3, 41, 509]),
  (13916, [2, 2, 173, 181], [7, 29, 617], [2, 3, 5, 5, 5, 167]),
  (13941, [11, 11, 17, 61], [2, 2, 13, 19, 127], [3, 5, 5, 7, 239]),
  (13945, [313, 401], [2, 2, 2, 29, 541], [3, 17, 23, 107]),
  (13992, [2, 2, 2, 2, 17, 463], [5, 89, 283], [2, 3, 139, 151]),
  (14019, [19, 29, 229], [2, 13, 23, 211], [3, 137, 307]),
  (14030, [2, 103, 613], [197, 641], [2, 2, 3, 17, 619]),
  (14047, [23, 23, 239], [2, 5, 47, 269], [3, 17, 37, 67]),
  (14053, [5, 41, 617], [2, 2, 103, 307], [3, 7, 19, 317]),
  (14077, [17, 29, 257], [2, 2, 5, 5, 7, 181], [3, 157, 269]),
  (14084, [2, 2, 11, 43, 67], [7, 7, 13, 199], [2, 3, 37, 571]),
  (14126, [2, 151, 421], [7, 41, 443], [2, 2, 3, 5, 13, 163]),
  (14133, [5, 13, 19, 103], [2, 2, 7, 7, 11, 59], [3, 109, 389]),
  (14149, [347, 367], [2, 2, 13, 31, 79], [3, 11, 17, 227]),
  (14162, [2, 17, 23, 163], [5, 13, 37, 53], [2, 2, 2, 3, 47, 113]),
  (14249, [11, 89, 131], [2, 2, 2, 17, 23, 41], [3, 7, 31, 197]),
  (14266, [2, 19, 31, 109], [7, 13, 17, 83], [2, 2, 2, 2, 3, 5, 5, 107]),
  (14277, [23, 37, 151], [2, 2, 5, 5, 5, 257], [3, 7, 29, 211]),
  (14280, [2, 2, 2, 2, 29, 277], [7, 7, 43, 61], [2, 3, 31, 691]),
  (14386, [2, 101, 641], [11, 79, 149], [2, 2, 2, 3, 5, 13, 83]),
  (14402, [2, 7, 47, 197], [5, 5, 5, 17, 61], [2, 2, 2, 3, 11, 491]),
  (14409, [7, 97, 191], [2, 2, 2, 13, 29, 43], [3, 139, 311]),
  (14419, [13, 67, 149], [2, 11, 17, 347], [3, 181, 239]),
  (14486, [2, 7, 67, 139], [241, 541], [2, 2, 3, 5, 41, 53]),
  (14502, [2, 11, 17, 349], [5, 5, 23, 227], [2, 2, 3, 73, 149]),
  (14517, [193, 677], [2, 2, 5, 47, 139], [3, 97, 449]),
  (14528, [2, 2, 2, 5, 7, 467], [229, 571], [2, 3, 19, 31, 37]),
  (14568, [2, 2, 2, 2, 5, 11, 149], [19, 67, 103], [2, 3, 13, 41, 41]),
  (14581, [263, 499], [2, 2, 7, 43, 109], [3, 5, 13, 673]),
  (14585, [251, 523], [2, 2, 2, 61, 269], [3, 7, 7, 19, 47]),
  (14600, [2, 2, 2, 2, 43, 191], [331, 397], [2, 3, 11, 11, 181]),
  (14620, [2, 2, 67, 491], [181, 727], [2, 3, 7, 13, 241]),
  (14633, [5, 7, 53, 71], [2, 2, 2, 101, 163], [3, 11, 13, 307]),
  (14643, [5, 43, 613], [2, 13, 37, 137], [3, 197, 223]),
  (14658, [2, 5, 79, 167], [7, 47, 401], [2, 2, 2, 3, 23, 239]),
  (14717, [7, 127, 149], [2, 2, 5, 37, 179], [3, 67, 659]),
  (14791, [17, 41, 191], [2, 7, 37, 257], [3, 5, 5, 5, 5, 71]),
  (14795, [37, 59, 61], [2, 139, 479], [3, 7, 17, 373]),
  (14796, [2, 2, 13, 13, 197], [19, 43, 163], [2, 3, 5, 23, 193]),
  (14815, [7, 43, 443], [2, 11, 11, 19, 29], [3, 13, 13, 263]),
  (14841, [223, 599], [2, 2, 2, 59, 283], [3, 5, 5, 13, 137]),
  (14851, [349, 383], [2, 13, 53, 97], [3, 5, 7, 19, 67]),
  (14890, [2, 113, 593], [13, 13, 13, 61], [2, 2, 2, 2, 2, 2, 2, 3, 349]),
  (14893, [5, 17, 19, 83], [2, 2, 23, 31, 47], [3, 7, 13, 491]),
  (14931, [11, 19, 643], [2, 7, 29, 331], [3, 5, 17, 17, 31]),
  (14956, [2, 2, 73, 461], [227, 593], [2, 3, 5, 7, 641])
]

theorem page27_valid : ∀ c ∈ page27, rowOK c := by decide +kernel

def page28 : List Row := [
  (14961, [17, 89, 89], [2, 2, 2, 2, 2, 2, 2, 2, 2, 263], [3, 5, 47, 191]),
  (14982, [2, 191, 353], [5, 149, 181], [2, 2, 3, 17, 661]),
  (15002, [2, 181, 373], [5, 5, 11, 491], [2, 2, 2, 2, 3, 29, 97]),
  (15003, [5, 113, 239], [2, 107, 631], [3, 19, 23, 103]),
  (15013, [5, 5, 5, 23, 47], [2, 2, 11, 37, 83], [3, 73, 617]),
  (15075, [241, 563], [2, 179, 379], [3, 7, 7, 13, 71]),
  (15183, [5, 151, 181], [2, 7, 43, 227], [3, 11, 41, 101]),
  (15239, [11, 37, 337], [2, 7, 97, 101], [3, 131, 349]),
  (15267, [17, 59, 137], [2, 5, 7, 13, 151], [3, 163, 281]),
  (15312, [2, 2, 2, 7, 23, 107], [5, 43, 641], [2, 3, 103, 223]),
  (15394, [2, 13, 73, 73], [349, 397], [2, 2, 2, 3, 23, 251]),
  (15543, [5, 7, 7, 571], [2, 113, 619], [3, 13, 17, 211]),
  (15568, [2, 2, 2, 5, 31, 113], [7, 37, 541], [2, 3, 11, 11, 193]),
  (15588, [2, 2, 5, 5, 23, 61], [307, 457], [2, 3, 67, 349]),
  (15611, [23, 41, 149], [2, 163, 431], [3, 5, 17, 19, 29]),
  (15627, [7, 71, 283], [2, 5, 5, 29, 97], [3, 173, 271]),
  (15634, [2, 7, 19, 23, 23], [223, 631], [2, 2, 2, 3, 11, 13, 41]),
  (15657, [11, 23, 557], [2, 2, 2, 5, 13, 271], [3, 107, 439]),
  (15670, [2, 97, 727], [13, 19, 571], [2, 2, 3, 7, 23, 73]),
  (15791, [311, 457], [2, 179, 397], [3, 5, 5, 5, 379]),
  (15852, [2, 2, 53, 673], [5, 5, 13, 439], [2, 3, 7, 43, 79]),
  (15857, [41, 59, 59], [2, 2, 2, 2, 2, 2, 2, 5, 223], [3, 113, 421]),
  (15860, [2, 2, 127, 281], [11, 19, 683], [2, 3, 37, 643]),
  (15864, [2, 2, 2, 2, 2, 2, 23, 97], [17, 37, 227], [2, 3, 53, 449]),
  (15871, [211, 677], [2, 11, 43, 151], [3, 5, 89, 107]),
  (15875, [13, 29, 379], [2, 199, 359], [3, 97, 491]),
  (15876, [2, 2, 139, 257], [7, 137, 149], [2, 3, 5, 11, 433]),
  (15898, [2, 5, 41, 349], [17, 19, 443], [2, 2, 2, 2, 3, 11, 271]),
  (15953, [5, 13, 47, 47], [2, 2, 2, 2, 2, 7, 641], [3, 11, 19, 229]),
  (16033, [5, 7, 7, 19, 31], [2, 2, 2, 2, 29, 311], [3, 103, 467]),
  (16049, [17, 29, 293], [2, 2, 2, 2, 2, 2, 37, 61], [3, 89, 541]),
  (16061, [7, 107, 193], [2, 2, 71, 509], [3, 5, 23, 419]),
  (16076, [2, 2, 61, 593], [257, 563], [2, 3, 5, 7, 13, 53]),
  (16083, [5, 13, 17, 131], [2, 157, 461], [3, 7, 61, 113]),
  (16096, [2, 2, 2, 7, 13, 199], [277, 523], [2, 3, 5, 11, 439]),
  (16124, [2, 2, 7, 71, 73], [11, 79, 167], [2, 3, 19, 19, 67]),
  (16154, [2, 139, 523], [347, 419], [2, 2, 2, 2, 3, 13, 233]),
  (16204, [2, 2, 19, 19, 101], [17, 23, 373], [2, 3, 109, 223]),
  (16213, [5, 5, 13, 449], [2, 2, 191, 191], [3, 127, 383]),
  (16229, [7, 7, 11, 271], [2, 2, 13, 53, 53], [3, 181, 269]),
  (16276, [2, 2, 53, 691], [263, 557], [2, 3, 5, 19, 257]),
  (16278, [2, 5, 7, 7, 13, 23], [11, 19, 701], [2, 2, 3, 29, 421]),
  (16388, [2, 2, 5, 5, 5, 5, 59], [11, 11, 23, 53], [2, 3, 13, 31, 61]),
  (16394, [2, 11, 19, 353], [7, 107, 197], [2, 2, 2, 2, 2, 3, 29, 53]),
  (16408, [2, 2, 2, 2, 2, 5, 13, 71], [7, 17, 17, 73], [2, 3, 151, 163]),
  (16422, [2, 263, 281], [5, 7, 41, 103], [2, 2, 3, 109, 113]),
  (16447, [13, 59, 193], [2, 5, 113, 131], [3, 7, 7, 19, 53]),
  (16541, [53, 53, 53], [2, 2, 7, 13, 409], [3, 5, 5, 5, 397])
]

theorem page28_valid : ∀ c ∈ page28, rowOK c := by decide +kernel

def page29 : List Row := [
  (16554, [2, 23, 41, 79], [13, 73, 157], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 97]),
  (16700, [2, 2, 53, 709], [29, 71, 73], [2, 3, 13, 41, 47]),
  (16710, [2, 139, 541], [13, 23, 503], [2, 2, 3, 83, 151]),
  (16712, [2, 2, 2, 2, 7, 17, 79], [5, 67, 449], [2, 3, 11, 43, 53]),
  (16762, [2, 241, 313], [5, 11, 13, 211], [2, 2, 2, 2, 3, 7, 449]),
  (16801, [11, 59, 233], [2, 2, 2, 2, 13, 727], [3, 5, 17, 593]),
  (16848, [2, 2, 2, 5, 17, 223], [19, 23, 347], [2, 3, 127, 199]),
  (16899, [17, 23, 389], [2, 113, 673], [3, 11, 11, 419]),
  (16919, [29, 59, 89], [2, 7, 73, 149], [3, 193, 263]),
  (16922, [2, 7, 11, 23, 43], [5, 83, 367], [2, 2, 2, 2, 3, 19, 167]),
  (16952, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 149], [5, 5, 17, 359], [2, 3, 59, 431]),
  (16965, [43, 53, 67], [2, 2, 59, 647], [3, 7, 11, 661]),
  (16966, [2, 11, 11, 631], [311, 491], [2, 2, 3, 5, 5, 509]),
  (16977, [11, 29, 479], [2, 2, 2, 2, 2, 5, 5, 191], [3, 31, 31, 53]),
  (17012, [2, 2, 101, 379], [5, 113, 271], [2, 3, 13, 13, 151]),
  (17037, [23, 59, 113], [2, 2, 5, 11, 17, 41], [3, 79, 647]),
  (17048, [2, 2, 2, 2, 2, 5, 7, 137], [11, 13, 29, 37], [2, 3, 107, 239]),
  (17064, [2, 2, 2, 2, 29, 331], [383, 401], [2, 3, 11, 13, 179]),
  (17073, [5, 73, 421], [2, 2, 2, 2, 2, 2, 7, 7, 7, 7], [3, 17, 23, 131]),
  (17125, [7, 97, 227], [2, 2, 11, 31, 113], [3, 83, 619]),
  (17223, [5, 7, 43, 103], [2, 179, 433], [3, 163, 317]),
  (17233, [5, 67, 463], [2, 2, 2, 2, 2, 37, 131], [3, 13, 41, 97]),
  (17262, [2, 131, 593], [5, 7, 23, 193], [2, 2, 3, 11, 11, 107]),
  (17307, [7, 7, 11, 17, 17], [2, 5, 37, 421], [3, 137, 379]),
  (17328, [2, 2, 2, 5, 7, 557], [263, 593], [2, 3, 11, 17, 139]),
  (17335, [7, 31, 719], [2, 181, 431], [3, 131, 397]),
  (17357, [13, 61, 197], [2, 2, 5, 73, 107], [3, 7, 43, 173]),
  (17383, [5, 13, 29, 83], [2, 137, 571], [3, 11, 11, 431]),
  (17416, [2, 2, 2, 2, 97, 101], [7, 7, 7, 457], [2, 3, 5, 5, 5, 11, 19]),
  (17418, [2, 5, 61, 257], [19, 37, 223], [2, 2, 2, 2, 2, 3, 23, 71]),
  (17423, [5, 79, 397], [2, 7, 23, 487], [3, 167, 313]),
  (17452, [2, 2, 107, 367], [5, 5, 61, 103], [2, 3, 47, 557]),
  (17464, [2, 2, 2, 2, 2, 2, 2, 2, 2, 307], [13, 107, 113], [2, 3, 17, 23, 67]),
  (17496, [2, 2, 2, 2, 2, 7, 19, 37], [17, 59, 157], [2, 3, 5, 29, 181]),
  (17532, [2, 2, 103, 383], [5, 11, 19, 151], [2, 3, 7, 13, 17, 17]),
  (17552, [2, 2, 2, 7, 7, 13, 31], [5, 5, 71, 89], [2, 3, 113, 233]),
  (17554, [2, 197, 401], [11, 53, 271], [2, 2, 2, 3, 29, 227]),
  (17598, [2, 5, 47, 337], [7, 11, 11, 11, 17], [2, 2, 3, 67, 197]),
  (17608, [2, 2, 2, 2, 5, 7, 283], [19, 19, 439], [2, 3, 61, 433]),
  (17610, [2, 19, 43, 97], [353, 449], [2, 2, 2, 2, 2, 3, 13, 127]),
  (17677, [389, 409], [2, 2, 5, 5, 37, 43], [3, 181, 293]),
  (17686, [2, 19, 59, 71], [11, 29, 499], [2, 2, 3, 5, 7, 379]),
  (17737, [263, 607], [2, 2, 2, 5, 13, 307], [3, 127, 419]),
  (17818, [2, 5, 7, 29, 79], [11, 61, 239], [2, 2, 2, 2, 3, 13, 257]),
  (17866, [2, 37, 41, 53], [401, 401], [2, 2, 2, 2, 2, 3, 5, 5, 67]),
  (17876, [2, 2, 19, 29, 73], [251, 641], [2, 3, 5, 31, 173]),
  (17932, [2, 2, 157, 257], [5, 13, 13, 191], [2, 3, 37, 727]),
  (17948, [2, 2, 5, 41, 197], [7, 47, 491], [2, 3, 13, 19, 109])
]

theorem page29_valid : ∀ c ∈ page29, rowOK c := by decide +kernel

def page30 : List Row := [
  (17955, [13, 31, 401], [2, 7, 7, 17, 97], [3, 11, 59, 83]),
  (17992, [2, 2, 2, 2, 29, 349], [5, 139, 233], [2, 3, 137, 197]),
  (18057, [331, 491], [2, 2, 2, 5, 17, 239], [3, 7, 71, 109]),
  (18159, [353, 463], [2, 11, 17, 19, 23], [3, 157, 347]),
  (18186, [2, 223, 367], [7, 67, 349], [2, 2, 2, 2, 2, 3, 5, 11, 31]),
  (18203, [5, 7, 31, 151], [2, 11, 11, 677], [3, 97, 563]),
  (18213, [5, 5, 79, 83], [2, 2, 107, 383], [3, 101, 541]),
  (18241, [13, 73, 173], [2, 2, 2, 2, 31, 331], [3, 5, 5, 11, 199]),
  (18263, [5, 5, 5, 5, 263], [2, 7, 59, 199], [3, 11, 17, 293]),
  (18296, [2, 2, 2, 2, 2, 2, 31, 83], [13, 53, 239], [2, 3, 5, 11, 499]),
  (18343, [5, 7, 53, 89], [2, 23, 37, 97], [3, 113, 487]),
  (18397, [13, 47, 271], [2, 2, 5, 17, 487], [3, 97, 569]),
  (18440, [2, 2, 2, 2, 11, 23, 41], [29, 59, 97], [2, 3, 139, 199]),
  (18442, [2, 149, 557], [5, 89, 373], [2, 2, 2, 2, 2, 3, 7, 13, 19]),
  (18462, [2, 7, 11, 13, 83], [5, 167, 199], [2, 2, 3, 61, 227]),
  (18514, [2, 13, 13, 17, 29], [281, 593], [2, 2, 2, 3, 53, 131]),
  (18522, [2, 19, 41, 107], [5, 7, 11, 433], [2, 2, 2, 2, 3, 23, 151]),
  (18527, [13, 101, 127], [2, 5, 5, 5, 23, 29], [3, 11, 31, 163]),
  (18533, [5, 73, 457], [2, 2, 11, 17, 223], [3, 7, 13, 13, 47]),
  (18614, [2, 211, 397], [29, 53, 109], [2, 2, 3, 23, 607]),
  (18668, [2, 2, 5, 31, 271], [401, 419], [2, 3, 41, 683]),
  (18688, [2, 2, 2, 5, 5, 29, 29], [23, 71, 103], [2, 3, 17, 17, 97]),
  (18814, [2, 11, 43, 179], [313, 541], [2, 2, 3, 103, 137]),
  (18826, [2, 7, 7, 7, 13, 19], [23, 53, 139], [2, 2, 2, 2, 2, 3, 5, 353]),
  (18871, [17, 97, 103], [2, 163, 521], [3, 5, 13, 13, 67]),
  (18907, [379, 449], [2, 5, 7, 11, 13, 17], [3, 131, 433]),
  (18933, [5, 173, 197], [2, 2, 13, 29, 113], [3, 79, 719]),
  (18979, [11, 53, 293], [2, 223, 383], [3, 97, 587]),
  (19038, [2, 5, 5, 23, 149], [53, 53, 61], [2, 2, 3, 109, 131]),
  (19050, [2, 7, 37, 331], [11, 11, 13, 109], [2, 2, 2, 2, 2, 2, 3, 19, 47]),
  (19078, [2, 5, 7, 11, 223], [29, 31, 191], [2, 2, 3, 41, 349]),
  (19096, [2, 2, 2, 2, 2, 41, 131], [7, 43, 571], [2, 3, 5, 17, 337]),
  (19160, [2, 2, 2, 2, 2, 17, 317], [11, 61, 257], [2, 3, 41, 701]),
  (19169, [7, 7, 7, 503], [2, 2, 2, 2, 41, 263], [3, 131, 439]),
  (19188, [2, 2, 5, 5, 11, 157], [373, 463], [2, 3, 107, 269]),
  (19292, [2, 2, 83, 523], [5, 7, 11, 11, 41], [2, 3, 43, 673]),
  (19297, [29, 53, 113], [2, 2, 2, 2, 5, 13, 167], [3, 11, 19, 277]),
  (19301, [19, 41, 223], [2, 2, 137, 317], [3, 5, 37, 313]),
  (19306, [2, 283, 307], [7, 103, 241], [2, 2, 2, 2, 2, 2, 3, 5, 181]),
  (19388, [2, 2, 5, 5, 5, 349], [13, 31, 433], [2, 3, 127, 229]),
  (19413, [5, 5, 29, 241], [2, 2, 11, 11, 19, 19], [3, 139, 419]),
  (19425, [359, 487], [2, 2, 2, 2, 7, 7, 223], [3, 101, 577]),
  (19432, [2, 2, 2, 2, 17, 643], [5, 7, 19, 263], [2, 3, 103, 283]),
  (19442, [2, 7, 29, 431], [5, 79, 443], [2, 2, 2, 3, 23, 317]),
  (19474, [2, 11, 31, 257], [7, 7, 7, 7, 73], [2, 2, 2, 3, 67, 109]),
  (19547, [7, 41, 613], [2, 5, 73, 241], [3, 13, 13, 347]),
  (19579, [313, 563], [2, 7, 41, 307], [3, 151, 389]),
  (19638, [2, 5, 5, 5, 7, 101], [17, 37, 281], [2, 2, 3, 11, 13, 103])
]

theorem page30_valid : ∀ c ∈ page30, rowOK c := by decide +kernel

def page31 : List Row := [
  (19674, [2, 29, 43, 71], [13, 53, 257], [2, 2, 2, 2, 3, 7, 17, 31]),
  (19716, [2, 2, 11, 37, 109], [29, 29, 211], [2, 3, 5, 5, 7, 13, 13]),
  (19722, [2, 7, 31, 409], [5, 131, 271], [2, 2, 2, 2, 2, 3, 43, 43]),
  (19728, [2, 2, 2, 5, 23, 193], [353, 503], [2, 3, 101, 293]),
  (19784, [2, 2, 2, 2, 31, 359], [41, 43, 101], [2, 3, 59, 503]),
  (19793, [5, 11, 41, 79], [2, 2, 2, 2, 2, 19, 293], [3, 7, 17, 499]),
  (19798, [2, 5, 103, 173], [11, 97, 167], [2, 2, 3, 31, 479]),
  (19851, [373, 479], [2, 157, 569], [3, 5, 43, 277]),
  (19856, [2, 2, 2, 89, 251], [13, 59, 233], [2, 3, 5, 7, 23, 37]),
  (19858, [2, 5, 61, 293], [367, 487], [2, 2, 2, 3, 11, 677]),
  (19866, [2, 13, 13, 23, 23], [7, 7, 41, 89], [2, 2, 2, 2, 3, 5, 5, 149]),
  (19892, [2, 2, 11, 13, 313], [5, 61, 587], [2, 3, 53, 563]),
  (19912, [2, 2, 2, 2, 23, 487], [5, 73, 491], [2, 3, 7, 17, 251]),
  (19925, [7, 11, 17, 137], [2, 2, 107, 419], [3, 23, 23, 113]),
  (19995, [7, 47, 547], [2, 17, 67, 79], [3, 223, 269]),
  (20002, [2, 7, 7, 11, 167], [5, 5, 19, 379], [2, 2, 2, 3, 13, 577]),
  (20032, [2, 2, 2, 31, 727], [5, 107, 337], [2, 3, 151, 199]),
  (20048, [2, 2, 2, 5, 13, 347], [7, 149, 173], [2, 3, 17, 29, 61]),
  (20051, [7, 7, 29, 127], [2, 11, 13, 631], [3, 5, 53, 227]),
  (20062, [2, 137, 659], [5, 7, 7, 11, 67], [2, 2, 3, 41, 367]),
  (20076, [2, 2, 199, 227], [7, 83, 311], [2, 3, 5, 19, 317]),
  (20086, [2, 7, 37, 349], [293, 617], [2, 2, 3, 5, 23, 131]),
  (20114, [2, 7, 67, 193], [17, 23, 463], [2, 2, 2, 3, 19, 397]),
  (20128, [2, 2, 2, 5, 7, 647], [11, 43, 383], [2, 3, 109, 277]),
  (20131, [409, 443], [2, 17, 73, 73], [3, 5, 47, 257]),
  (20132, [2, 2, 97, 467], [5, 7, 31, 167], [2, 3, 13, 23, 101]),
  (20151, [293, 619], [2, 29, 53, 59], [3, 5, 107, 113]),
  (20197, [17, 17, 17, 37], [2, 2, 5, 61, 149], [3, 13, 59, 79]),
  (20218, [2, 5, 31, 587], [283, 643], [2, 2, 2, 2, 3, 17, 223]),
  (20232, [2, 2, 2, 2, 19, 599], [5, 79, 461], [2, 3, 11, 31, 89]),
  (20233, [5, 7, 11, 11, 43], [2, 2, 2, 13, 17, 103], [3, 101, 601]),
  (20234, [2, 23, 37, 107], [269, 677], [2, 2, 2, 2, 2, 3, 7, 271]),
  (20251, [19, 53, 181], [2, 7, 47, 277], [3, 5, 29, 419]),
  (20277, [11, 47, 353], [2, 2, 5, 5, 5, 5, 73], [3, 127, 479]),
  (20304, [2, 2, 2, 53, 431], [11, 37, 449], [2, 3, 7, 19, 229]),
  (20437, [419, 439], [2, 2, 5, 17, 541], [3, 7, 19, 461]),
  (20441, [19, 23, 421], [2, 2, 2, 13, 29, 61], [3, 5, 5, 11, 223]),
  (20479, [19, 89, 109], [2, 157, 587], [3, 7, 67, 131]),
  (20500, [2, 2, 193, 239], [307, 601], [2, 3, 7, 23, 191]),
  (20528, [2, 2, 2, 5, 31, 149], [23, 29, 277], [2, 3, 7, 53, 83]),
  (20542, [2, 13, 13, 547], [5, 103, 359], [2, 2, 3, 7, 31, 71]),
  (20637, [281, 661], [2, 2, 5, 37, 251], [3, 101, 613]),
  (20639, [7, 7, 17, 223], [2, 131, 709], [3, 11, 13, 433]),
  (20673, [5, 11, 17, 199], [2, 2, 2, 2, 29, 401], [3, 109, 569]),
  (20682, [2, 163, 571], [5, 59, 631], [2, 2, 2, 2, 2, 3, 7, 277]),
  (20703, [5, 83, 449], [2, 151, 617], [3, 7, 19, 467]),
  (20741, [17, 79, 139], [2, 2, 7, 59, 113], [3, 5, 5, 19, 131]),
  (20762, [2, 233, 401], [5, 7, 19, 281], [2, 2, 2, 2, 3, 17, 229])
]

theorem page31_valid : ∀ c ∈ page31, rowOK c := by decide +kernel

def page32 : List Row := [
  (20763, [5, 5, 5, 5, 13, 23], [2, 223, 419], [3, 167, 373]),
  (20794, [2, 11, 47, 181], [17, 101, 109], [2, 2, 2, 2, 3, 7, 557]),
  (20809, [17, 23, 479], [2, 2, 2, 41, 571], [3, 163, 383]),
  (20818, [2, 5, 41, 457], [7, 13, 29, 71], [2, 2, 2, 3, 37, 211]),
  (20886, [2, 193, 487], [317, 593], [2, 2, 3, 5, 13, 241]),
  (20952, [2, 2, 2, 2, 2, 71, 83], [5, 5, 19, 397], [2, 3, 53, 593]),
  (21066, [2, 7, 29, 467], [17, 19, 587], [2, 2, 2, 2, 2, 3, 5, 5, 79]),
  (21072, [2, 2, 2, 151, 157], [5, 83, 457], [2, 3, 73, 433]),
  (21080, [2, 2, 2, 2, 2, 7, 7, 11, 11], [23, 73, 113], [2, 3, 103, 307]),
  (21085, [23, 37, 223], [2, 2, 11, 19, 227], [3, 17, 61, 61]),
  (21102, [2, 11, 89, 97], [5, 5, 71, 107], [2, 2, 3, 7, 7, 17, 19]),
  (21118, [2, 5, 83, 229], [11, 37, 467], [2, 2, 3, 47, 337]),
  (21122, [2, 7, 37, 367], [5, 193, 197], [2, 2, 2, 3, 89, 89]),
  (21156, [2, 2, 181, 263], [13, 97, 151], [2, 3, 5, 11, 577]),
  (21163, [5, 5, 19, 401], [2, 131, 727], [3, 173, 367]),
  (21179, [11, 13, 31, 43], [2, 191, 499], [3, 7, 29, 313]),
  (21218, [2, 5, 13, 13, 113], [19, 19, 23, 23], [2, 2, 2, 3, 73, 109]),
  (21220, [2, 2, 7, 19, 359], [331, 577], [2, 3, 139, 229]),
  (21264, [2, 2, 2, 47, 509], [23, 53, 157], [2, 3, 167, 191]),
  (21297, [7, 139, 197], [2, 2, 2, 2, 2, 2, 5, 599], [3, 181, 353]),
  (21307, [37, 71, 73], [2, 5, 127, 151], [3, 97, 659]),
  (21351, [41, 43, 109], [2, 13, 19, 389], [3, 5, 23, 557]),
  (21389, [311, 619], [2, 2, 17, 19, 149], [3, 7, 89, 103]),
  (21476, [2, 2, 11, 23, 191], [7, 53, 521], [2, 3, 5, 17, 379]),
  (21494, [2, 197, 491], [13, 23, 647], [2, 2, 3, 7, 7, 7, 47]),
  (21567, [389, 499], [2, 5, 7, 47, 59], [3, 89, 727]),
  (21588, [2, 2, 5, 5, 29, 67], [7, 41, 677], [2, 3, 13, 47, 53]),
  (21678, [2, 5, 109, 179], [17, 23, 499], [2, 2, 3, 71, 229]),
  (21706, [2, 23, 31, 137], [347, 563], [2, 2, 2, 2, 2, 3, 5, 11, 37]),
  (21733, [5, 19, 29, 71], [2, 2, 79, 619], [3, 113, 577]),
  (21752, [2, 2, 2, 2, 2, 2, 7, 19, 23], [5, 5, 41, 191], [2, 3, 67, 487]),
  (21767, [409, 479], [2, 5, 11, 13, 137], [3, 7, 19, 491]),
  (21875, [47, 59, 71], [2, 7, 7, 7, 7, 41], [3, 29, 31, 73]),
  (21913, [5, 5, 7, 7, 7, 23], [2, 2, 2, 89, 277], [3, 13, 13, 389]),
  (21938, [2, 5, 5, 11, 359], [7, 67, 421], [2, 2, 2, 3, 19, 433]),
  (21978, [2, 5, 131, 151], [19, 29, 359], [2, 2, 2, 2, 3, 13, 317]),
  (21986, [2, 163, 607], [433, 457], [2, 2, 2, 3, 5, 17, 97]),
  (22069, [307, 647], [2, 2, 17, 23, 127], [3, 11, 13, 463]),
  (22072, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 97], [5, 67, 593], [2, 3, 113, 293]),
  (22213, [5, 5, 11, 727], [2, 2, 151, 331], [3, 103, 647]),
  (22240, [2, 2, 2, 131, 191], [11, 31, 587], [2, 3, 73, 457]),
  (22297, [13, 43, 359], [2, 2, 2, 5, 29, 173], [3, 151, 443]),
  (22323, [5, 11, 13, 281], [2, 7, 113, 127], [3, 193, 347]),
  (22326, [2, 7, 31, 463], [13, 13, 29, 41], [2, 2, 3, 5, 17, 197]),
  (22332, [2, 2, 109, 461], [5, 61, 659], [2, 3, 139, 241]),
  (22394, [2, 179, 563], [11, 73, 251], [2, 2, 2, 2, 3, 13, 17, 19]),
  (22417, [7, 19, 37, 41], [2, 2, 2, 2, 2, 5, 13, 97], [3, 109, 617]),
  (22419, [23, 31, 283], [2, 233, 433], [3, 103, 653])
]

theorem page32_valid : ∀ c ∈ page32, rowOK c := by decide +kernel

def page33 : List Row := [
  (22459, [7, 67, 431], [2, 211, 479], [3, 13, 71, 73]),
  (22495, [293, 691], [2, 13, 13, 599], [3, 7, 31, 311]),
  (22570, [2, 13, 13, 601], [11, 59, 313], [2, 2, 2, 2, 2, 2, 2, 3, 23, 23]),
  (22593, [5, 67, 607], [2, 2, 2, 2, 71, 179], [3, 7, 23, 421]),
  (22612, [2, 2, 83, 613], [5, 13, 31, 101], [2, 3, 107, 317]),
  (22641, [7, 43, 677], [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 199], [3, 5, 5, 11, 13, 19]),
  (22690, [2, 7, 29, 503], [13, 23, 683], [2, 2, 2, 3, 67, 127]),
  (22698, [2, 5, 31, 659], [17, 61, 197], [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 19]),
  (22767, [7, 73, 401], [2, 5, 31, 661], [3, 167, 409]),
  (22898, [2, 5, 37, 557], [13, 83, 191], [2, 2, 2, 3, 31, 277]),
  (22951, [17, 29, 419], [2, 179, 577], [3, 5, 47, 293]),
  (22956, [2, 2, 7, 47, 157], [307, 673], [2, 3, 5, 71, 97]),
  (22966, [2, 181, 571], [11, 19, 23, 43], [2, 2, 3, 5, 5, 13, 53]),
  (22968, [2, 2, 2, 2, 2, 2, 2, 5, 17, 19], [37, 37, 151], [2, 3, 131, 263]),
  (22971, [23, 89, 101], [2, 167, 619], [3, 5, 7, 11, 179]),
  (22986, [2, 13, 73, 109], [443, 467], [2, 2, 2, 2, 2, 3, 5, 431]),
  (22991, [7, 7, 41, 103], [2, 157, 659], [3, 5, 5, 31, 89]),
  (23071, [11, 43, 439], [2, 47, 47, 47], [3, 5, 109, 127]),
  (23072, [2, 2, 2, 101, 257], [5, 7, 17, 349], [2, 3, 53, 653]),
  (23076, [2, 2, 137, 379], [11, 79, 239], [2, 3, 5, 7, 23, 43]),
  (23092, [2, 2, 223, 233], [5, 197, 211], [2, 3, 11, 47, 67]),
  (23114, [2, 41, 43, 59], [7, 113, 263], [2, 2, 2, 2, 2, 3, 11, 197]),
  (23186, [2, 151, 691], [11, 61, 311], [2, 2, 2, 3, 5, 37, 47]),
  (23258, [2, 5, 11, 11, 173], [353, 593], [2, 2, 2, 2, 3, 7, 7, 89]),
  (23263, [5, 5, 5, 5, 5, 67], [2, 11, 31, 307], [3, 101, 691]),
  (23270, [2, 23, 29, 157], [19, 73, 151], [2, 2, 3, 31, 563]),
  (23278, [2, 5, 7, 41, 73], [53, 59, 67], [2, 2, 3, 13, 17, 79]),
  (23288, [2, 2, 2, 2, 2, 2, 5, 5, 131], [13, 23, 701], [2, 3, 181, 193]),
  (23291, [11, 17, 19, 59], [2, 281, 373], [3, 5, 5, 5, 13, 43]),
  (23335, [11, 61, 313], [2, 173, 607], [3, 7, 73, 137]),
  (23537, [7, 53, 571], [2, 2, 2, 2, 2, 2, 2, 5, 331], [3, 241, 293]),
  (23560, [2, 2, 2, 2, 29, 457], [11, 37, 521], [2, 3, 59, 599]),
  (23664, [2, 2, 2, 79, 337], [373, 571], [2, 3, 7, 11, 461]),
  (23667, [293, 727], [2, 5, 7, 17, 179], [3, 19, 37, 101]),
  (23678, [2, 5, 101, 211], [13, 13, 13, 97], [2, 2, 3, 7, 43, 59]),
  (23683, [5, 89, 479], [2, 197, 541], [3, 227, 313]),
  (23708, [2, 2, 5, 47, 227], [37, 73, 79], [2, 3, 11, 53, 61]),
  (23752, [2, 2, 2, 2, 31, 431], [5, 5, 17, 503], [2, 3, 11, 41, 79]),
  (23761, [7, 137, 223], [2, 2, 2, 2, 2, 41, 163], [3, 5, 53, 269]),
  (23786, [2, 11, 37, 263], [7, 7, 17, 257], [2, 2, 2, 2, 2, 2, 3, 5, 223]),
  (23792, [2, 2, 2, 13, 29, 71], [5, 113, 379], [2, 3, 89, 401]),
  (23808, [2, 2, 2, 5, 11, 487], [13, 53, 311], [2, 3, 71, 503]),
  (23818, [2, 5, 13, 17, 97], [463, 463], [2, 2, 2, 2, 2, 3, 7, 11, 29]),
  (23834, [2, 283, 379], [13, 29, 569], [2, 2, 2, 2, 3, 41, 109]),
  (23846, [2, 239, 449], [11, 109, 179], [2, 2, 3, 5, 7, 7, 73]),
  (23896, [2, 2, 2, 2, 2, 11, 13, 47], [449, 479], [2, 3, 5, 67, 107]),
  (24000, [2, 2, 2, 13, 31, 67], [11, 73, 269], [2, 3, 7, 37, 139]),
  (24058, [2, 5, 59, 367], [17, 47, 271], [2, 2, 2, 2, 3, 13, 347])
]

theorem page33_valid : ∀ c ∈ page33, rowOK c := by decide +kernel

def page34 : List Row := [
  (24076, [2, 2, 7, 71, 109], [337, 643], [2, 3, 5, 31, 233]),
  (24108, [2, 2, 5, 19, 571], [7, 139, 223], [2, 3, 29, 29, 43]),
  (24162, [2, 227, 479], [5, 23, 31, 61], [2, 2, 2, 3, 13, 17, 41]),
  (24193, [5, 11, 37, 107], [2, 2, 2, 2, 31, 439], [3, 181, 401]),
  (24226, [2, 11, 11, 17, 53], [37, 71, 83], [2, 2, 2, 3, 5, 23, 79]),
  (24253, [5, 149, 293], [2, 2, 11, 11, 11, 41], [3, 13, 29, 193]),
  (24296, [2, 2, 2, 2, 79, 173], [17, 19, 677], [2, 3, 5, 37, 197]),
  (24341, [31, 37, 191], [2, 2, 11, 13, 383], [3, 5, 5, 23, 127]),
  (24374, [2, 19, 23, 251], [7, 7, 11, 11, 37], [2, 2, 3, 101, 181]),
  (24403, [5, 13, 31, 109], [2, 193, 569], [3, 179, 409]),
  (24430, [2, 17, 29, 223], [7, 101, 311], [2, 2, 3, 73, 251]),
  (24468, [2, 2, 5, 7, 11, 11, 13], [349, 631], [2, 3, 17, 17, 127]),
  (24525, [307, 719], [2, 2, 139, 397], [3, 7, 23, 457]),
  (24576, [2, 2, 2, 43, 643], [23, 59, 163], [2, 3, 5, 73, 101]),
  (24662, [2, 29, 43, 89], [5, 103, 431], [2, 2, 3, 53, 349]),
  (24672, [2, 2, 2, 41, 677], [5, 89, 499], [2, 3, 7, 17, 311]),
  (24696, [2, 2, 2, 2, 2, 2, 23, 151], [7, 113, 281], [2, 3, 5, 31, 239]),
  (24721, [11, 113, 179], [2, 2, 2, 2, 2, 17, 409], [3, 5, 7, 13, 163]),
  (24806, [2, 13, 31, 277], [17, 23, 571], [2, 2, 3, 5, 61, 61]),
  (24809, [11, 53, 383], [2, 2, 2, 13, 19, 113], [3, 263, 283]),
  (24827, [439, 509], [2, 5, 5, 41, 109], [3, 211, 353]),
  (24849, [19, 79, 149], [2, 2, 2, 2, 2, 29, 241], [3, 127, 587]),
  (24868, [2, 2, 5, 19, 19, 31], [41, 53, 103], [2, 3, 7, 73, 73]),
  (24944, [2, 2, 2, 7, 19, 211], [23, 43, 227], [2, 3, 17, 31, 71]),
  (24968, [2, 2, 2, 2, 5, 53, 53], [11, 31, 659], [2, 3, 13, 43, 67]),
  (24982, [2, 19, 61, 97], [5, 193, 233], [2, 2, 3, 41, 457]),
  (25007, [7, 11, 37, 79], [2, 5, 71, 317], [3, 13, 29, 199]),
  (25045, [431, 523], [2, 2, 11, 47, 109], [3, 227, 331]),
  (25073, [5, 11, 11, 373], [2, 2, 2, 2, 2, 2, 2, 41, 43], [3, 19, 37, 107]),
  (25092, [2, 2, 13, 43, 101], [5, 31, 31, 47], [2, 3, 7, 19, 283]),
  (25105, [7, 13, 13, 191], [2, 2, 2, 2, 2, 23, 307], [3, 11, 41, 167]),
  (25176, [2, 2, 2, 2, 2, 73, 97], [347, 653], [2, 3, 5, 7, 13, 83]),
  (25192, [2, 2, 2, 2, 37, 383], [5, 137, 331], [2, 3, 23, 31, 53]),
  (25259, [7, 47, 691], [2, 197, 577], [3, 11, 83, 83]),
  (25360, [2, 2, 2, 103, 277], [19, 41, 293], [2, 3, 109, 349]),
  (25384, [2, 2, 2, 2, 109, 131], [17, 89, 151], [2, 3, 13, 29, 101]),
  (25446, [2, 307, 373], [13, 79, 223], [2, 2, 3, 5, 11, 347]),
  (25457, [19, 31, 389], [2, 2, 2, 2, 2, 2, 2, 2, 5, 179], [3, 11, 53, 131]),
  (25498, [2, 5, 53, 433], [13, 127, 139], [2, 2, 2, 2, 3, 7, 683]),
  (25541, [47, 67, 73], [2, 2, 101, 569], [3, 5, 5, 5, 613]),
  (25572, [2, 2, 163, 353], [5, 191, 241], [2, 3, 89, 431]),
  (25588, [2, 2, 5, 5, 7, 7, 47], [17, 19, 23, 31], [2, 3, 131, 293]),
  (25642, [2, 257, 449], [5, 101, 457], [2, 2, 2, 2, 2, 2, 2, 3, 601]),
  (25648, [2, 2, 2, 5, 29, 199], [7, 7, 7, 673], [2, 3, 79, 487]),
  (25656, [2, 2, 2, 2, 2, 2, 2, 2, 2, 11, 41], [17, 17, 17, 47], [2, 3, 5, 43, 179]),
  (25743, [5, 149, 311], [2, 31, 37, 101], [3, 7, 11, 17, 59]),
  (25788, [2, 2, 5, 5, 11, 211], [7, 71, 467], [2, 3, 101, 383]),
  (25898, [2, 5, 11, 13, 163], [31, 73, 103], [2, 2, 2, 2, 2, 2, 2, 3, 607])
]

theorem page34_valid : ∀ c ∈ page34, rowOK c := by decide +kernel

def page35 : List Row := [
  (25914, [2, 277, 421], [7, 11, 13, 233], [2, 2, 2, 2, 3, 43, 113]),
  (25947, [347, 673], [2, 5, 11, 11, 193], [3, 17, 19, 241]),
  (26023, [5, 139, 337], [2, 181, 647], [3, 7, 19, 587]),
  (26025, [29, 41, 197], [2, 2, 2, 19, 23, 67], [3, 163, 479]),
  (26026, [2, 173, 677], [7, 109, 307], [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 61]),
  (26043, [5, 7, 37, 181], [2, 163, 719], [3, 23, 43, 79]),
  (26148, [2, 2, 5, 7, 41, 41], [13, 43, 421], [2, 3, 61, 643]),
  (26222, [2, 197, 599], [5, 7, 11, 613], [2, 2, 3, 71, 277]),
  (26236, [2, 2, 13, 19, 239], [7, 7, 61, 79], [2, 3, 5, 17, 463]),
  (26301, [13, 131, 139], [2, 2, 23, 31, 83], [3, 5, 43, 367]),
  (26333, [5, 107, 443], [2, 2, 193, 307], [3, 13, 59, 103]),
  (26353, [5, 13, 41, 89], [2, 2, 2, 2, 2, 2, 2, 17, 109], [3, 173, 457]),
  (26382, [2, 11, 43, 251], [5, 13, 13, 281], [2, 2, 3, 47, 421]),
  (26387, [31, 47, 163], [2, 5, 11, 17, 127], [3, 7, 43, 263]),
  (26421, [7, 7, 23, 211], [2, 2, 13, 17, 269], [3, 5, 83, 191]),
  (26596, [2, 2, 7, 83, 103], [11, 47, 463], [2, 3, 5, 79, 101]),
  (26628, [2, 2, 5, 23, 521], [7, 7, 67, 73], [2, 3, 59, 677]),
  (26631, [7, 97, 353], [2, 37, 41, 79], [3, 5, 19, 29, 29]),
  (26640, [2, 2, 2, 17, 41, 43], [11, 71, 307], [2, 3, 89, 449]),
  (26641, [347, 691], [2, 2, 2, 2, 2, 59, 127], [3, 5, 5, 23, 139]),
  (26670, [2, 257, 467], [7, 53, 647], [2, 2, 3, 83, 241]),
  (26676, [2, 2, 193, 311], [17, 29, 487], [2, 3, 5, 53, 151]),
  (26777, [401, 601], [2, 2, 2, 5, 5, 5, 241], [3, 11, 67, 109]),
  (26782, [2, 13, 73, 127], [5, 7, 71, 97], [2, 2, 3, 53, 379]),
  (26863, [5, 5, 19, 509], [2, 13, 17, 547], [3, 7, 29, 397]),
  (26912, [2, 2, 2, 13, 17, 137], [5, 193, 251], [2, 3, 7, 73, 79]),
  (26994, [2, 331, 367], [19, 19, 673], [2, 2, 2, 3, 53, 191]),
  (27058, [2, 5, 7, 7, 7, 71], [11, 13, 13, 131], [2, 2, 2, 3, 73, 139]),
  (27066, [2, 349, 349], [47, 71, 73], [2, 2, 2, 2, 3, 5, 5, 7, 29]),
  (27069, [29, 31, 271], [2, 2, 7, 7, 11, 113], [3, 17, 17, 281]),
  (27135, [7, 139, 251], [2, 11, 17, 653], [3, 127, 641]),
  (27184, [2, 2, 2, 7, 17, 257], [19, 79, 163], [2, 3, 11, 11, 337]),
  (27298, [2, 5, 79, 311], [19, 67, 193], [2, 2, 2, 3, 29, 353]),
  (27352, [2, 2, 2, 2, 2, 7, 7, 157], [5, 5, 43, 229], [2, 3, 89, 461]),
  (27395, [19, 19, 683], [2, 43, 47, 61], [3, 7, 59, 199]),
  (27410, [2, 23, 31, 173], [11, 41, 547], [2, 2, 2, 3, 19, 541]),
  (27416, [2, 2, 2, 2, 2, 11, 701], [443, 557], [2, 3, 5, 5, 5, 7, 47]),
  (27441, [31, 31, 257], [2, 2, 2, 2, 2, 2, 17, 227], [3, 5, 5, 37, 89]),
  (27448, [2, 2, 2, 2, 2, 2, 2, 2, 5, 193], [13, 31, 613], [2, 3, 11, 19, 197]),
  (27471, [7, 11, 13, 13, 19], [2, 181, 683], [3, 5, 53, 311]),
  (27490, [2, 17, 19, 383], [401, 617], [2, 2, 2, 3, 13, 13, 61]),
  (27510, [2, 13, 89, 107], [7, 7, 31, 163], [2, 2, 3, 47, 439]),
  (27666, [2, 13, 61, 157], [499, 499], [2, 2, 2, 3, 5, 5, 5, 83]),
  (27752, [2, 2, 2, 2, 67, 233], [5, 5, 97, 103], [2, 3, 7, 19, 313]),
  (27777, [53, 53, 89], [2, 2, 2, 2, 5, 5, 5, 5, 5, 5], [3, 167, 499]),
  (27788, [2, 2, 5, 5, 41, 61], [383, 653], [2, 3, 73, 571]),
  (27796, [2, 2, 13, 17, 283], [23, 73, 149], [2, 3, 5, 31, 269]),
  (27832, [2, 2, 2, 2, 2, 2, 2, 19, 103], [5, 7, 17, 421], [2, 3, 83, 503])
]

theorem page35_valid : ∀ c ∈ page35, rowOK c := by decide +kernel

def page36 : List Row := [
  (27849, [7, 61, 587], [2, 2, 2, 17, 19, 97], [3, 29, 43, 67]),
  (28000, [2, 2, 2, 17, 17, 109], [7, 7, 37, 139], [2, 3, 97, 433]),
  (28098, [2, 5, 11, 11, 11, 19], [7, 7, 13, 397], [2, 2, 2, 3, 41, 257]),
  (28123, [5, 23, 31, 71], [2, 271, 467], [3, 7, 17, 709]),
  (28191, [487, 521], [2, 11, 19, 607], [3, 5, 5, 17, 199]),
  (28223, [5, 101, 503], [2, 17, 31, 241], [3, 227, 373]),
  (28307, [11, 19, 23, 53], [2, 5, 73, 349], [3, 163, 521]),
  (28352, [2, 2, 2, 167, 191], [5, 5, 59, 173], [2, 3, 71, 599]),
  (28433, [5, 13, 31, 127], [2, 2, 2, 2, 2, 11, 727], [3, 197, 433]),
  (28448, [2, 2, 2, 5, 37, 173], [7, 79, 463], [2, 3, 139, 307]),
  (28488, [2, 2, 2, 2, 5, 5, 641], [11, 11, 13, 163], [2, 3, 151, 283]),
  (28556, [2, 2, 7, 67, 137], [43, 43, 139], [2, 3, 5, 13, 659]),
  (28571, [11, 97, 241], [2, 19, 67, 101], [3, 5, 7, 31, 79]),
  (28588, [2, 2, 5, 5, 31, 83], [7, 7, 59, 89], [2, 3, 19, 37, 61]),
  (28664, [2, 2, 2, 2, 2, 2, 29, 139], [11, 47, 499], [2, 3, 19, 31, 73]),
  (28786, [2, 281, 461], [509, 509], [2, 2, 2, 3, 5, 17, 127]),
  (28803, [5, 139, 373], [2, 227, 571], [3, 13, 17, 17, 23]),
  (28818, [2, 5, 37, 701], [11, 17, 19, 73], [2, 2, 2, 3, 101, 107]),
  (28837, [53, 59, 83], [2, 2, 5, 19, 683], [3, 7, 17, 727]),
  (28839, [19, 19, 719], [2, 13, 67, 149], [3, 241, 359]),
  (28920, [2, 2, 2, 2, 2, 2, 7, 7, 83], [17, 61, 251], [2, 3, 13, 47, 71]),
  (28955, [7, 59, 631], [2, 229, 569], [3, 11, 53, 149]),
  (28967, [11, 137, 173], [2, 5, 29, 29, 31], [3, 43, 43, 47]),
  (28969, [7, 7, 17, 313], [2, 2, 2, 13, 23, 109], [3, 233, 373]),
  (28991, [19, 31, 443], [2, 283, 461], [3, 5, 5, 7, 7, 71]),
  (29005, [13, 43, 467], [2, 2, 11, 17, 349], [3, 7, 31, 401]),
  (29122, [2, 13, 17, 593], [5, 19, 31, 89], [2, 2, 2, 3, 67, 163]),
  (29143, [5, 11, 19, 251], [2, 313, 419], [3, 17, 37, 139]),
  (29160, [2, 2, 2, 2, 47, 349], [19, 19, 727], [2, 3, 17, 31, 83]),
  (29164, [2, 2, 211, 311], [13, 61, 331], [2, 3, 11, 41, 97]),
  (29177, [31, 43, 197], [2, 2, 2, 5, 5, 13, 101], [3, 17, 19, 271]),
  (29217, [439, 599], [2, 2, 2, 2, 5, 19, 173], [3, 23, 37, 103]),
  (29241, [17, 113, 137], [2, 2, 2, 67, 491], [3, 5, 5, 11, 11, 29]),
  (29435, [43, 61, 101], [2, 7, 127, 149], [3, 233, 379]),
  (29557, [7, 7, 61, 89], [2, 2, 5, 47, 283], [3, 13, 19, 359]),
  (29576, [2, 2, 2, 2, 127, 131], [29, 67, 137], [2, 3, 5, 19, 467]),
  (29642, [2, 13, 31, 331], [5, 229, 233], [2, 2, 2, 2, 2, 3, 7, 397]),
  (29668, [2, 2, 5, 13, 13, 79], [17, 113, 139], [2, 3, 191, 233]),
  (29732, [2, 2, 7, 19, 503], [5, 109, 491], [2, 3, 103, 433]),
  (29781, [7, 11, 59, 59], [2, 2, 113, 593], [3, 5, 107, 167]),
  (29792, [2, 2, 2, 11, 11, 277], [5, 7, 47, 163], [2, 3, 23, 29, 67]),
  (29844, [2, 2, 7, 53, 181], [19, 67, 211], [2, 3, 89, 503]),
  (29940, [2, 2, 23, 29, 101], [11, 11, 17, 131], [2, 3, 97, 463]),
  (29957, [11, 127, 193], [2, 2, 5, 13, 17, 61], [3, 7, 37, 347]),
  (29985, [401, 673], [2, 2, 2, 2, 101, 167], [3, 7, 71, 181]),
  (30082, [2, 7, 83, 233], [5, 173, 313], [2, 2, 2, 3, 29, 389]),
  (30100, [2, 2, 11, 47, 131], [7, 13, 13, 229], [2, 3, 163, 277]),
  (30127, [397, 683], [2, 5, 5, 11, 17, 29], [3, 19, 67, 71])
]

theorem page36_valid : ∀ c ∈ page36, rowOK c := by decide +kernel

def page37 : List Row := [
  (30142, [2, 17, 79, 101], [5, 7, 23, 337], [2, 2, 3, 13, 37, 47]),
  (30147, [23, 47, 251], [2, 5, 43, 631], [3, 149, 607]),
  (30193, [5, 17, 23, 139], [2, 2, 2, 2, 2, 2, 2, 11, 193], [3, 239, 379]),
  (30197, [463, 587], [2, 2, 5, 107, 127], [3, 17, 73, 73]),
  (30217, [431, 631], [2, 2, 2, 5, 13, 523], [3, 269, 337]),
  (30261, [17, 37, 433], [2, 2, 7, 71, 137], [3, 5, 67, 271]),
  (30298, [2, 5, 11, 37, 67], [389, 701], [2, 2, 2, 2, 3, 13, 19, 23]),
  (30321, [19, 53, 271], [2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 41], [3, 5, 7, 23, 113]),
  (30386, [2, 11, 31, 401], [13, 109, 193], [2, 2, 2, 3, 5, 43, 53]),
  (30518, [2, 5, 11, 11, 227], [17, 107, 151], [2, 2, 3, 47, 487]),
  (30533, [5, 17, 53, 61], [2, 2, 23, 29, 103], [3, 139, 659]),
  (30545, [421, 653], [2, 2, 2, 2, 2, 11, 11, 71], [3, 7, 13, 19, 53]),
  (30572, [2, 2, 7, 31, 317], [5, 113, 487], [2, 3, 11, 11, 379]),
  (30581, [449, 613], [2, 2, 13, 67, 79], [3, 5, 59, 311]),
  (30594, [2, 37, 61, 61], [13, 59, 359], [2, 2, 2, 3, 7, 11, 149]),
  (30649, [7, 157, 251], [2, 2, 2, 29, 29, 41], [3, 11, 13, 643]),
  (30660, [2, 2, 149, 463], [7, 79, 499], [2, 3, 11, 37, 113]),
  (30699, [23, 41, 293], [2, 11, 19, 661], [3, 7, 59, 223]),
  (30705, [7, 11, 37, 97], [2, 2, 2, 2, 2, 2, 2, 17, 127], [3, 251, 367]),
  (30716, [2, 2, 11, 61, 103], [7, 73, 541], [2, 3, 5, 5, 19, 97]),
  (30758, [2, 5, 19, 31, 47], [7, 71, 557], [2, 2, 3, 17, 23, 59]),
  (31024, [2, 2, 2, 11, 19, 167], [7, 113, 353], [2, 3, 173, 269]),
  (31040, [2, 2, 2, 47, 743], [11, 109, 233], [2, 3, 101, 461])
]

theorem page37_valid : ∀ c ∈ page37, rowOK c := by decide +kernel

def pages : List (List Row) := [page0, page1, page2, page3, page4, page5, page6, page7, page8, page9, page10, page11, page12, page13, page14, page15, page16, page17, page18, page19, page20, page21, page22, page23, page24, page25, page26, page27, page28, page29, page30, page31, page32, page33, page34, page35, page36, page37]

def rows : List Row := pages.flatten

theorem rows_valid : ∀ c ∈ rows, rowOK c := by
  intro c hc
  obtain ⟨page, hp, hc⟩ := List.mem_flatten.mp hc
  simp only [pages, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact page0_valid c hc
  · exact page1_valid c hc
  · exact page2_valid c hc
  · exact page3_valid c hc
  · exact page4_valid c hc
  · exact page5_valid c hc
  · exact page6_valid c hc
  · exact page7_valid c hc
  · exact page8_valid c hc
  · exact page9_valid c hc
  · exact page10_valid c hc
  · exact page11_valid c hc
  · exact page12_valid c hc
  · exact page13_valid c hc
  · exact page14_valid c hc
  · exact page15_valid c hc
  · exact page16_valid c hc
  · exact page17_valid c hc
  · exact page18_valid c hc
  · exact page19_valid c hc
  · exact page20_valid c hc
  · exact page21_valid c hc
  · exact page22_valid c hc
  · exact page23_valid c hc
  · exact page24_valid c hc
  · exact page25_valid c hc
  · exact page26_valid c hc
  · exact page27_valid c hc
  · exact page28_valid c hc
  · exact page29_valid c hc
  · exact page30_valid c hc
  · exact page31_valid c hc
  · exact page32_valid c hc
  · exact page33_valid c hc
  · exact page34_valid c hc
  · exact page35_valid c hc
  · exact page36_valid c hc
  · exact page37_valid c hc

def parameters : Finset ℕ := (rows.map Prod.fst).toFinset

set_option maxRecDepth 10000 in
theorem parameters_increasing : (rows.map Prod.fst).IsChain (· < ·) := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem parameters_card : parameters.card = 1799 := by
  change (rows.map Prod.fst).toFinset.card = 1799
  rw [increasing_toFinset_card _ parameters_increasing]
  decide +kernel

theorem parameters_pays : ∀ t ∈ parameters, ∀ p, p.Prime → 728 < p →
    ∀ i ≤ 2, p ∣ 9*(t+1)-1-i → p ∣ (9*(t+1)-1).centralBinom := by
  intro t ht p hp hBp i hi hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  obtain ⟨_, h0, h1, h2, f0, f1, f2⟩ := rows_valid c hc
  interval_cases i
  · exact pays_of_factors (by omega) (by decide) c.2.1 (by simpa using h0)
      f0 p hp hBp hd
  · exact pays_of_factors (by omega) (by decide) c.2.2.1 h1 f1 p hp hBp hd
  · exact pays_of_factors (by omega) (by decide) c.2.2.2 h2 f2 p hp hBp hd

/-- The exact fixed-window target, with 1799 exhibited good parameters
against the required strict threshold of 1713. -/
theorem concrete_three :
    ∃ G : Finset ℕ, G ⊆ Finset.range 31041 ∧
      3*(31041/728 + Nat.sqrt (9*31041)+1) < G.card ∧
      ∀ t ∈ G, ∀ p, p.Prime → 728 < p → ∀ i ≤ 2,
        p ∣ 9*(t+1)-1-i → p ∣ (9*(t+1)-1).centralBinom := by
  refine ⟨parameters, ?_, ?_, parameters_pays⟩
  · intro t ht
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact Finset.mem_range.mpr (rows_valid c hc).1
  · rw [parameters_card]
    decide +kernel

/- The final parameter needs an actual carry at a prime above B. -/
set_option maxRecDepth 10000 in
theorem active_row : 31040 ∈ parameters ∧ 728 < 743 ∧
    Nat.Prime 743 ∧ 743 ∣ 9*(31040+1)-1 ∧
    743 ∣ (9*(31040+1)-1).centralBinom := by
  have ht : 31040 ∈ parameters := by
    apply List.mem_toFinset.mpr
    decide +kernel
  have hp : Nat.Prime 743 := by decide +kernel
  have hd : 743 ∣ 9*(31040+1)-1 := by decide +kernel
  exact ⟨ht, by decide, hp, hd,
    parameters_pays 31040 ht 743 hp (by decide) 0 (by decide) (by decide)⟩

end ConcreteThree
end Erdos396SquareCut
