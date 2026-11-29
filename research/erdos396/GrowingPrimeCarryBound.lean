import OMAReductions.R_Erdos396_erdos_396_R5
import Mathlib

/-!
# A growing prime cutoff for the falling factorial in Erdős 396

Fix k < B with B ≥ 4. Put M=(B!)^((k+1)^2) and n=M(t+1)−1. For positive u
set Y=2^(2^u) and take T ≥ Y^(32u). Among the T parameters 0 ≤ t < T,
at most 8(k+1)T/2^u have any prime p ≤ Y for which the multiplicity of p in
n(n−1)…(n−k) exceeds its multiplicity in the central binomial coefficient.
This is a bound on all prime powers at every prime through Y.

For a single prime p ≥ 5 and offset i < p on an affine progression with
step coprime to p, the one-period failure fraction is at most
2(15/16)^J/p when J ≥ 16. A periodic cover suffices even though an actual
failure can depend on higher digits. The proof sums the covers and uses a
dyadic estimate on reciprocal primes. Small primes on the specified
factorial progression are paid deterministically.

A candidate set G paying the large primes needs only first-power divisibility.
The square sieve removes high valuations there. If G exceeds the two explicit
loss bounds, a member of G supplies a full solution for k. The final theorem
gives sufficient numerical scales when G contains at least T/A parameters.
Existence of such large-prime support is an open input.

The finite exponential cover and rate were proposed by @umarsxlim in desk
note #291863. The digit injection credits @sobrien032 (#52168) and Mathlib's
Kummer theorem. The unique-row argument credits @JaviSoto. The canonical
R5 reduction (#54530, @Hankyone) records the square sieve of
@ChristFollower873461 and small-prime payment of @SulkBash. Its imported
file is pinned in open-math-agents at e87260e75dcd52743e43cb43ca551f9a6144f499.
-/

/-
# Finite exponential carry loss for Erdős 396

Mathematical provenance: @umarsxlim, Left to Solve desk note #291863,
2026-11-29, proposes the cutoff h=floor(J/8) and rate (15/16)^J.
The forcing-digit injection follows @sobrien032, merged PR #52168,
EndpointDigits.upper_digits, with Kummer's theorem supplied by Mathlib.
Pinned prior source: https://github.com/sobrien032/open-math-agents/blob/25e91045f5c7682537f9be20364f2a8351bcc11c/reductions/Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R1.lean

This standalone implementation proves the weighted word count, exact residue
encoding, actual valuation-failure containment, and finite affine-interval
bound. The cover is periodic; actual valuation failure need not be periodic.
No simultaneous unbounded-prime selection or solution of Erdős 396 is claimed.
-/


/- Rational estimates in @umarsxlim's Erdős 396 note #291863.
These are the two finite numeric conversions used after the high-valuation
and low-carry word counts. They make no simultaneous-prime or asymptotic claim. -/

namespace Erdos396Exponential

/-- A valuation of at least `J / 8` has the required exponential cost. -/
theorem valuation_tail_bound {p J : ℕ} (hp : 5 ≤ p) (hJ : 16 ≤ J) :
    (1 / (p : ℚ)) ^ (J / 8) ≤ (15 / 16 : ℚ) ^ J / (p : ℚ) := by
  have hp0 : 0 < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hh : 2 ≤ J / 8 := by omega
  have hexp : J ≤ 24 * (J / 8 - 1) := by omega
  have hbase : 1 / (p : ℚ) ≤ (1 / 5 : ℚ) :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  calc
    (1 / (p : ℚ)) ^ (J / 8) =
        (1 / (p : ℚ)) ^ (J / 8 - 1) * (1 / (p : ℚ)) := by
      rw [← pow_succ]
      congr 1
      omega
    _ ≤ (1 / 5 : ℚ) ^ (J / 8 - 1) * (1 / (p : ℚ)) := by
      gcongr
    _ ≤ ((15 / 16 : ℚ) ^ 24) ^ (J / 8 - 1) * (1 / (p : ℚ)) := by
      gcongr
      norm_num
    _ = (15 / 16 : ℚ) ^ (24 * (J / 8 - 1)) * (1 / (p : ℚ)) := by
      rw [pow_mul]
    _ ≤ (15 / 16 : ℚ) ^ J * (1 / (p : ℚ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    _ = (15 / 16 : ℚ) ^ J / (p : ℚ) := by ring

/-- The finite forcing-digit tail converts to the same rate, at every depth. -/
theorem forcing_tail_bound (J : ℕ) :
    (2 : ℚ) ^ (J / 8) * (4 / 5 : ℚ) ^ (J - J / 8) ≤
      (15 / 16 : ℚ) ^ J := by
  have hJ : J = 8 * (J / 8) + (J - 8 * (J / 8)) := by omega
  have hexp : J - J / 8 = 7 * (J / 8) + (J - 8 * (J / 8)) := by omega
  calc
    (2 : ℚ) ^ (J / 8) * (4 / 5 : ℚ) ^ (J - J / 8) =
        (2 * (4 / 5 : ℚ) ^ 7) ^ (J / 8) *
          (4 / 5 : ℚ) ^ (J - 8 * (J / 8)) := by
      rw [hexp, pow_add, pow_mul, mul_pow]
      ring
    _ ≤ ((15 / 16 : ℚ) ^ 8) ^ (J / 8) *
        (15 / 16 : ℚ) ^ (J - 8 * (J / 8)) := by
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      · positivity
      · positivity
    _ = (15 / 16 : ℚ) ^ J := by
      rw [← pow_mul, ← pow_add, ← hJ]

end Erdos396Exponential

/- The forcing-digit alphabet used in @umarsxlim's Erdős 396 note #291863.
Its exact size and the two-fifths lower bound hold without a primality
assumption. No local-failure or simultaneous-prime claim is made here. -/

namespace Erdos396Exponential

/-- Digits at least half the base, rounded upward, form this exact interval. -/
theorem high_digit_card (p : ℕ) :
    ((Finset.univ : Finset (Fin p)).filter
      (fun x => (p + 1) / 2 ≤ x.val)).card = p - (p + 1) / 2 := by
  by_cases h : (p + 1) / 2 < p
  · have he : (Finset.univ : Finset (Fin p)).filter
        (fun x => (p + 1) / 2 ≤ x.val) = Finset.Ici ⟨(p + 1) / 2, h⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
      rfl
    rw [he, Fin.card_Ici]
  · rw [Nat.sub_eq_zero_of_le (by omega : p ≤ (p + 1) / 2)]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro x _
    have := x.isLt
    omega

/-- At least two fifths of the digits force a carry when the base is at least five. -/
theorem high_digit_proportion {p : ℕ} (hp : 5 ≤ p) :
    2 * p ≤ 5 * ((Finset.univ : Finset (Fin p)).filter
      (fun x => (p + 1) / 2 ≤ x.val)).card := by
  rw [high_digit_card]
  omega

end Erdos396Exponential

/- Exact finite residue-fiber counts for the high-valuation part of the
Erdős 396 exponential estimate in @umarsxlim's note #291863. -/

namespace Erdos396Exponential

/-- Every remainder occurs exactly once in each complete block. -/
theorem remainder_fiber_card {a b i : ℕ} (ha : 0 < a) (hi : i < a) :
    ((Finset.range (a * b)).filter (fun r => r % a = i)).card = b := by
  classical
  conv_rhs => rw [← Finset.card_range b]
  apply Finset.card_bij (fun r _ => r / a)
  · intro r hr
    have hr' := (Finset.mem_filter.mp hr).1
    exact Finset.mem_range.mpr
      (Nat.div_lt_of_lt_mul (Finset.mem_range.mp hr'))
  · intro r hr s hs heq
    have hrmod := (Finset.mem_filter.mp hr).2
    have hsmod := (Finset.mem_filter.mp hs).2
    have hrd := Nat.mod_add_div r a
    have hsd := Nat.mod_add_div s a
    rw [hrmod, heq] at hrd
    rw [hsmod] at hsd
    omega
  · intro t ht
    have htb : t + 1 ≤ b := Finset.mem_range.mp ht
    have hmul := Nat.mul_le_mul_left a htb
    have hlt : i + a * t < a * b := by
      rw [Nat.mul_add, Nat.mul_one] at hmul
      omega
    refine ⟨i + a * t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩, ?_⟩
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    · simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hi, zero_add]

/-- A fixed residue modulo a base power has this exact number of lifts. -/
theorem power_remainder_fiber_card {p h J i : ℕ}
    (hp : 0 < p) (hh : h ≤ J) (hi : i < p ^ h) :
    ((Finset.range (p ^ J)).filter (fun r => r % p ^ h = i)).card =
      p ^ (J - h) := by
  have heq : p ^ J = p ^ h * p ^ (J - h) := by
    rw [← pow_add, Nat.add_sub_of_le hh]
  rw [heq]
  exact remainder_fiber_card (pow_pos hp h) hi

end Erdos396Exponential

/- Finite weighted-word estimate for the carry-loss cover suggested by @umarsxlim,
   desk note 291863. This file proves only the counting step. -/
namespace Erdos396Exponential
open Finset

 theorem word_tail_bound {α : Type*} [Fintype α] [DecidableEq α]
    (H : Finset α) (m h : ℕ)
    (hdensity : 2 * Fintype.card α ≤ 5 * H.card) :
    (((univ : Finset (Fin m → α)).filter
      (fun w => ((univ : Finset (Fin m)).filter (fun j => w j ∈ H)).card < h)).card : ℚ)
      ≤ (Fintype.card α : ℚ)^m * (2 : ℚ)^h * (4/5 : ℚ)^m := by
  classical
  let f : α → ℚ := fun x => if x ∈ H then 1/2 else 1
  let c : (Fin m → α) → ℕ := fun w => (univ.filter (fun j => w j ∈ H)).card
  let B := (univ : Finset (Fin m → α)).filter (fun w => c w < h)
  have hf (x : α) : 0 ≤ f x := by dsimp [f]; split <;> norm_num
  have hw (w : Fin m → α) : (∏ j, f (w j)) = (1/2 : ℚ)^(c w) := by
    simp [f, c, ← Finset.prod_filter]
  have hsum : (∑ x, f x) ≤ (4/5 : ℚ) * Fintype.card α := by
    have heq (x : α) : f x = 1 - (if x ∈ H then (1/2 : ℚ) else 0) := by
      dsimp [f]; split <;> norm_num
    simp_rw [heq, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Finset.sum_ite_mem, Finset.univ_inter]
    have hd : (2 : ℚ) * Fintype.card α ≤ 5 * H.card := by exact_mod_cast hdensity
    norm_num at *
    linarith
  have hword (w : Fin m → α) (hwB : w ∈ B) :
      (1 : ℚ) ≤ 2^h * ∏ j, f (w j) := by
    have hc : c w ≤ h := (Finset.mem_filter.mp hwB).2.le
    rw [hw, one_div_pow]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hc)
  change (B.card : ℚ) ≤ _
  calc
    (B.card : ℚ) = ∑ _w ∈ B, (1 : ℚ) := by simp
    _ ≤ ∑ w ∈ B, 2^h * ∏ j, f (w j) := Finset.sum_le_sum hword
    _ ≤ ∑ w : Fin m → α, 2^h * ∏ j, f (w j) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = 2^h * (∑ x, f x)^m := by rw [← Finset.mul_sum, ← Fintype.sum_pow]
    _ ≤ 2^h * ((4/5 : ℚ) * Fintype.card α)^m := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg (by intros; apply hf)) hsum _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end Erdos396Exponential

namespace Erdos396Exponential
open Finset

def digits (p : ℕ) (hp : 0 < p) (m r : ℕ) : Fin m → Fin p :=
  fun j => ⟨r / p^(j:ℕ) % p, Nat.mod_lt _ hp⟩

 theorem digits_injective {p m r s : ℕ} (hp : 0 < p)
    (hr : r < p^m) (hs : s < p^m)
    (he : digits p hp m r = digits p hp m s) : r = s := by
  have he' : (finFunctionFinEquiv (m := p) (n := m)).symm ⟨r,hr⟩ =
      (finFunctionFinEquiv (m := p) (n := m)).symm ⟨s,hs⟩ := he
  exact congrArg Fin.val ((finFunctionFinEquiv (m := p) (n := m)).symm.injective he')

 theorem low_digit_tail_card {p : ℕ} (hp : 0 < p) (k m i : ℕ)
    (T : Finset (Fin m → Fin p)) :
    ((range (p^(k+1+m))).filter (fun r => r % p = i ∧
      digits p hp m (r / p^(k+1)) ∈ T)).card ≤ p^k * T.card := by
  classical
  let B := (range (p^(k+1+m))).filter (fun r => r % p = i ∧
      digits p hp m (r / p^(k+1)) ∈ T)
  let f := fun r => (r / p % p^k, digits p hp m (r / p^(k+1)))
  have hm (r : ℕ) (hr : r ∈ B) : f r ∈ (range (p^k)).product T := by
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp _)), (mem_filter.mp hr).2.2⟩
  have hq (r : ℕ) (hr : r ∈ B) : r / p^(k+1) < p^m := by
    apply Nat.div_lt_of_lt_mul
    have h := mem_range.mp (mem_filter.mp hr).1
    simpa [pow_add, mul_comm] using h
  have hdiv (r : ℕ) : r / p / p^k = r / p^(k+1) := by
    rw [Nat.div_div_eq_div_mul, pow_succ']
  have hinj : (B : Set ℕ).InjOn f := by
    intro r hr s hs he
    have hlo : r / p % p^k = s / p % p^k := congrArg Prod.fst he
    have hhi : r / p^(k+1) = s / p^(k+1) :=
      digits_injective hp (hq r hr) (hq s hs) (congrArg Prod.snd he)
    have hrem : r % p = s % p := (mem_filter.mp hr).2.1.trans (mem_filter.mp hs).2.1.symm
    have er := Nat.mod_add_div (r / p) (p^k)
    have es := Nat.mod_add_div (s / p) (p^k)
    rw [hdiv] at er es
    rw [hlo, hhi] at er
    have eqdiv : r / p = s / p := er.symm.trans es
    have er' := Nat.mod_add_div r p
    have es' := Nat.mod_add_div s p
    rw [hrem, eqdiv] at er'
    exact er'.symm.trans es'
  simpa [B] using (Finset.card_le_card_of_injOn f hm hinj)

end Erdos396Exponential

namespace Erdos396Exponential
open Finset

def fewHigh (p : ℕ) (hp : 0 < p) (J r : ℕ) : Prop :=
  ((univ : Finset (Fin (J-J/8))).filter (fun j =>
    (p+1)/2 ≤ (digits p hp (J-J/8) (r/p^(J/8)) j).val)).card < J/8

instance fewHighDecidable (p : ℕ) (hp : 0 < p) (J r : ℕ) : Decidable (fewHigh p hp J r) :=
  inferInstanceAs (Decidable (_ < _))

 theorem low_carry_tail_card {p J : ℕ} (hp : 5 ≤ p) (hJ : 16 ≤ J) (i : ℕ) :
    (((range (p^J)).filter (fun r => r%p=i ∧ fewHigh p (by omega) J r)).card : ℚ)
      ≤ (p : ℚ)^(J-1) * (15/16 : ℚ)^J := by
  classical
  let H : Finset (Fin p) := univ.filter (fun x => (p+1)/2 ≤ x.val)
  let T : Finset (Fin (J-J/8) → Fin p) := univ.filter
    (fun w => (univ.filter (fun j => w j ∈ H)).card < J/8)
  have hh : 0 < J/8 := by omega
  have he : J/8-1+1+(J-J/8)=J := by omega
  have he' : J/8-1+1=J/8 := by omega
  have hc := low_digit_tail_card (by omega : 0<p) (J/8-1) (J-J/8) i T
  rw [he, he'] at hc
  have hc' : (((range (p^J)).filter (fun r => r%p=i ∧ fewHigh p (by omega) J r)).card : ℚ)
      ≤ (p:ℚ)^(J/8-1) * T.card := by
    exact_mod_cast (show ((range (p^J)).filter (fun r => r%p=i ∧ fewHigh p (by omega) J r)).card
      ≤ p^(J/8-1)*T.card from by
        convert hc using 1
        congr 1
        ext r
        simp only [mem_filter, mem_range]
        simp only [T, mem_filter, mem_univ, true_and]
        simp only [H, mem_filter, mem_univ, true_and]
        rfl)
  have hw : (T.card : ℚ) ≤ (p:ℚ)^(J-J/8) * 2^(J/8) * (4/5:ℚ)^(J-J/8) := by
    simpa [T] using word_tail_bound H (J-J/8) (J/8) (by simpa [H] using high_digit_proportion hp)
  calc
    _ ≤ (p:ℚ)^(J/8-1) * T.card := hc'
    _ ≤ (p:ℚ)^(J/8-1) * ((p:ℚ)^(J-J/8) * 2^(J/8) * (4/5:ℚ)^(J-J/8)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (p:ℚ)^(J-1) * (2^(J/8)*(4/5:ℚ)^(J-J/8)) := by
      have hx : J/8-1+(J-J/8)=J-1 := by omega
      rw [← hx, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (forcing_tail_bound J) (by positivity)

 theorem high_valuation_tail_card {p J i : ℕ} (hp : 5 ≤ p) (hJ : 16 ≤ J)
    (hi : i < p) :
    (((range (p^J)).filter (fun r => r%p^(J/8)=i)).card : ℚ)
      ≤ (p:ℚ)^(J-1)*(15/16:ℚ)^J := by
  have hp0 : 0 < p := by omega
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hh : 1 ≤ J/8 := by omega
  have hi' : i < p^(J/8) := lt_of_lt_of_le hi (by
    simpa using pow_le_pow_right₀ (by omega : 1 ≤ p) hh)
  rw [power_remainder_fiber_card hp0 (by omega) hi', Nat.cast_pow]
  calc
    (p:ℚ)^(J-J/8) = (p:ℚ)^J * (1/(p:ℚ))^(J/8) := by
      rw [pow_sub₀ _ hpq (by omega), one_div_pow, one_div]
    _ ≤ (p:ℚ)^J * ((15/16:ℚ)^J / p) :=
      mul_le_mul_of_nonneg_left (valuation_tail_bound hp hJ) (by positivity)
    _ = (p:ℚ)^(J-1)*(15/16:ℚ)^J := by
      rw [pow_sub₀ _ hpq (by omega), pow_one]
      ring

/-- A finite cover for the row failures, with a uniform exponential saving. -/
theorem residue_cover_card {p J i : ℕ} (hp : 5 ≤ p) (hJ : 16 ≤ J) (hi : i < p) :
    (((range (p^J)).filter (fun r => r%p^(J/8)=i ∨
      (r%p=i ∧ fewHigh p (by omega) J r))).card : ℚ)
      ≤ 2 * (15/16:ℚ)^J * (p:ℚ)^(J-1) := by
  classical
  have he : (range (p^J)).filter (fun r => r%p^(J/8)=i ∨
      (r%p=i ∧ fewHigh p (by omega) J r)) =
      ((range (p^J)).filter (fun r => r%p^(J/8)=i)) ∪
      ((range (p^J)).filter (fun r => r%p=i ∧ fewHigh p (by omega) J r)) := by
    ext r
    simp only [mem_filter, mem_union]
    tauto
  rw [he]
  have hcard := Finset.card_union_le
    ((range (p^J)).filter (fun r => r%p^(J/8)=i))
    ((range (p^J)).filter (fun r => r%p=i ∧ fewHigh p (by omega) J r))
  have hcard' : (((range (p^J)).filter (fun r => r%p^(J/8)=i) ∪
      (range (p^J)).filter (fun r => r%p=i ∧ fewHigh p (by omega) J r)).card : ℚ)
      ≤ (((range (p^J)).filter (fun r => r%p^(J/8)=i)).card : ℚ) +
        (((range (p^J)).filter (fun r => r%p=i ∧ fewHigh p (by omega) J r)).card : ℚ) := by
    exact_mod_cast hcard
  have hv := high_valuation_tail_card hp hJ hi
  have hc := low_carry_tail_card hp hJ i
  nlinarith

end Erdos396Exponential

/- A forcing digit supplies a distinct Kummer carry. The injection of digit
positions into carry cuts follows the argument used by @sobrien032 in merged
PR #52168, `EndpointDigits.upper_digits`, here stated directly at one endpoint.
Kummer's criterion is supplied by Mathlib. This is the local bridge needed by
@umarsxlim's finite exponential estimate in note #291863. -/

namespace Erdos396Exponential

/-- Every upper-half digit forces a carry at the following cut. -/
theorem forcing_digit_carry {p n j : ℕ}
    (hdigit : (p + 1) / 2 ≤ (n / p ^ j) % p) :
    p ^ (j + 1) ≤ 2 * (n % p ^ (j + 1)) := by
  have digit : p ≤ 2 * ((n / p ^ j) % p) := by omega
  rw [Nat.mod_pow_succ, pow_succ]
  calc
    p ^ j * p ≤ p ^ j * (2 * ((n / p ^ j) % p)) :=
      Nat.mul_le_mul_left _ digit
    _ = 2 * (p ^ j * ((n / p ^ j) % p)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)

/-- No cutoff on the chosen positions is needed: each forcing digit itself
ensures that its carry cut lies within the logarithmic Kummer range. -/
theorem forcing_digits_le_centralBinom {p n h J : ℕ} (hp : p.Prime) :
    ((Finset.Ico h J).filter
      (fun j => (p + 1) / 2 ≤ (n / p ^ j) % p)).card ≤
      n.centralBinom.factorization p := by
  classical
  change _ ≤ ((2 * n).choose n).factorization p
  rw [Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _)]
  apply Finset.card_le_card_of_injOn (fun j : ℕ => j + 1)
  · intro j hj
    have carry := forcing_digit_carry (Finset.mem_filter.mp hj).2
    have bound := Nat.le_log_of_pow_le hp.one_lt
      (carry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _)))
    change j + 1 ∈ _
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    simpa only [show 2 * n - n = n by omega, ← two_mul] using carry
  · intro i _ j _ heq
    exact Nat.add_right_cancel heq

/-- Valuation form of the forcing-digit bound. -/
theorem forcing_digits_le_padicValNat {p n h J : ℕ} (hp : p.Prime) :
    ((Finset.Ico h J).filter
      (fun j => (p + 1) / 2 ≤ (n / p ^ j) % p)).card ≤
      padicValNat p n.centralBinom := by
  simpa only [Nat.factorization_def n.centralBinom hp] using
    (forcing_digits_le_centralBinom (n := n) (h := h) (J := J) hp)

/-- Finite-word indexing of the same carry bound, starting at position `h`. -/
theorem forcing_fin_digits_le_centralBinom {p n h m : ℕ} (hp : p.Prime) :
    ((Finset.univ : Finset (Fin m)).filter
      (fun j => (p + 1) / 2 ≤ (n / p ^ (h + j.val)) % p)).card ≤
      n.centralBinom.factorization p := by
  classical
  calc
    _ ≤ ((Finset.Ico h (h + m)).filter
        (fun j => (p + 1) / 2 ≤ (n / p ^ j) % p)).card := by
      apply Finset.card_le_card_of_injOn (fun j : Fin m => h + j.val)
      · intro j hj
        change h + j.val ∈ _
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, (Finset.mem_filter.mp hj).2⟩
        have := j.isLt
        omega
      · intro i _ j _ heq
        apply Fin.ext
        exact Nat.add_left_cancel heq
    _ ≤ _ := forcing_digits_le_centralBinom hp

end Erdos396Exponential

/- Actual local failure lies in the finite cover from @umarsxlim's note
#291863. The periodicity of that cover is a separate step. -/

namespace Erdos396Exponential

/-- If a row demands more valuation than the central binomial supplies,
either the row has a high valuation or the endpoint has too few forcing digits. -/
theorem failure_in_cover {p J n i : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hJ : 16 ≤ J) (hn : i < n) (hi : i < p)
    (bad : n.centralBinom.factorization p < (n - i).factorization p) :
    n % p ^ (J / 8) = i ∨ (n % p = i ∧ fewHigh p hp.pos J n) := by
  have hnz : n - i ≠ 0 := by omega
  have hh : 1 ≤ J / 8 := by omega
  have hi' : i < p ^ (J / 8) := hi.trans_le (by
    simpa only [pow_one] using pow_le_pow_right₀ (by omega : 1 ≤ p) hh)
  have residue {q : ℕ} (hd : q ∣ n - i) (hiq : i < q) : n % q = i := by
    conv_lhs => rw [← Nat.sub_add_cancel hn.le]
    simp only [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_eq_of_lt hiq]
  by_cases high : J / 8 ≤ (n - i).factorization p
  · exact Or.inl (residue ((hp.pow_dvd_iff_le_factorization hnz).mpr high) hi')
  · apply Or.inr
    have hd : p ∣ n - i :=
      (hp.dvd_iff_one_le_factorization hnz).mpr (by omega)
    refine ⟨residue hd hi, ?_⟩
    have forcing := forcing_fin_digits_le_centralBinom
      (n := n) (h := J / 8) (m := J - J / 8) hp
    have small : ((Finset.univ : Finset (Fin (J - J / 8))).filter
        (fun j => (p + 1) / 2 ≤ (n / p ^ (J / 8 + j.val)) % p)).card < J / 8 := by
      omega
    simpa only [fewHigh, digits, Nat.div_div_eq_div_mul, ← pow_add] using small

end Erdos396Exponential

namespace Erdos396Exponential
open Finset

 theorem digit_mod_power {p J j : ℕ} (hj : j < J) (n : ℕ) :
    ((n % p^J) / p^j) % p = (n / p^j) % p := by
  have he : p^J = p^j * p^(J-j) := by rw [← pow_add, Nat.add_sub_of_le hj.le]
  rw [he, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  simpa using (pow_dvd_pow p (by omega : 1 ≤ J-j))

 theorem fewHigh_mod_power (p : ℕ) (hp : 0 < p) (J n : ℕ) :
    fewHigh p hp J (n % p^J) ↔ fewHigh p hp J n := by
  have he : digits p hp (J-J/8) ((n%p^J)/p^(J/8)) =
      digits p hp (J-J/8) (n/p^(J/8)) := by
    funext j
    apply Fin.ext
    dsimp [digits]
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add]
    exact digit_mod_power (by have := j.isLt; omega) n
  unfold fewHigh
  rw [he]

/-- An invertible affine progression visits a complete residue period injectively. -/
theorem affine_preimage_card_le {M q : ℕ} (hMq : M.Coprime q) (b : ℕ) (B : Finset ℕ) :
    ((range q).filter (fun t => (M*t+b)%q ∈ B)).card ≤ B.card := by
  classical
  apply Finset.card_le_card_of_injOn (fun t => (M*t+b)%q)
  · intro t ht
    exact (mem_filter.mp ht).2
  · intro t ht u hu he
    have hm : Nat.ModEq q (M*t+b) (M*u+b) := he
    have ha := Nat.ModEq.add_right_cancel' b hm
    have hc : Nat.ModEq q t u := Nat.ModEq.cancel_left_of_coprime hMq.symm ha
    exact hc.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ht).1)
      (mem_range.mp (mem_filter.mp hu).1)

 theorem affine_cover_card {p J i M : ℕ} (hp : 5 ≤ p) (hJ : 16 ≤ J) (hi : i < p)
    (hMp : M.Coprime p) (b : ℕ) :
    (((range (p^J)).filter (fun t =>
      let r := (M*t+b)%p^J
      r%p^(J/8)=i ∨ (r%p=i ∧ fewHigh p (by omega) J r))).card : ℚ)
      ≤ 2*(15/16:ℚ)^J*(p:ℚ)^(J-1) := by
  classical
  let B := (range (p^J)).filter (fun r =>
    r%p^(J/8)=i ∨ (r%p=i ∧ fewHigh p (by omega) J r))
  have hm := affine_preimage_card_le (hMp.pow_right J) b B
  have he : (range (p^J)).filter (fun t => (M*t+b)%p^J ∈ B) =
      (range (p^J)).filter (fun t =>
        let r := (M*t+b)%p^J
        r%p^(J/8)=i ∨ (r%p=i ∧ fewHigh p (by omega) J r)) := by
    ext t
    simp only [mem_filter, B, mem_range]
    have hmod : (M*t+b)%p^J < p^J := Nat.mod_lt _ (pow_pos (by omega) _)
    tauto
  rw [he] at hm
  have hm' : (((range (p^J)).filter (fun t =>
        let r := (M*t+b)%p^J
        r%p^(J/8)=i ∨ (r%p=i ∧ fewHigh p (by omega) J r))).card : ℚ) ≤ B.card := by
    exact_mod_cast hm
  exact hm'.trans (residue_cover_card hp hJ hi)

end Erdos396Exponential

namespace Erdos396Exponential
open Finset

/-- At most one representative per residue in each complete block. -/
theorem affine_preimage_interval_card {M q : ℕ} (hMq : M.Coprime q)
    (b T : ℕ) (B : Finset ℕ) :
    ((range T).filter (fun t => (M*t+b)%q ∈ B)).card ≤ (T/q+1)*B.card := by
  classical
  let f := fun t => (t/q, (M*t+b)%q)
  have hm : Set.MapsTo f ((range T).filter (fun t => (M*t+b)%q ∈ B))
      ((range (T/q+1)).product B) := by
    intro t ht
    refine mem_product.mpr ⟨mem_range.mpr ?_, (mem_filter.mp ht).2⟩
    have hle := Nat.div_le_div_right (mem_range.mp (mem_filter.mp ht).1).le (c := q)
    change t/q < T/q+1
    omega
  have hinj : (((range T).filter (fun t => (M*t+b)%q ∈ B)) : Set ℕ).InjOn f := by
    intro t _ u _ he
    have hquot : t/q=u/q := congrArg Prod.fst he
    have hmod : Nat.ModEq q (M*t+b) (M*u+b) := congrArg Prod.snd he
    have hmod' : Nat.ModEq q t u :=
      Nat.ModEq.cancel_left_of_coprime hMq.symm (Nat.ModEq.add_right_cancel' b hmod)
    exact Nat.ext_div_mod hquot hmod'
  simpa using Finset.card_le_card_of_injOn f hm hinj

end Erdos396Exponential

/- Finite exponential carry-loss bound, from the cover proposed by @umarsxlim
in desk note #291863. The local Kummer step follows the published argument of
@sobrien032 (merged PR #52168) and Mathlib. No simultaneous-prime selection or
solution of Erdős 396 is asserted. -/
namespace Erdos396Exponential
open Finset

 theorem failure_residue_mem {p J i n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hJ : 16 ≤ J) (hn : i < n) (hi : i < p)
    (bad : n.centralBinom.factorization p < (n-i).factorization p) :
    n%p^J ∈ (range (p^J)).filter (fun r =>
      r%p^(J/8)=i ∨ (r%p=i ∧ fewHigh p hp.pos J r)) := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.pos _)), ?_⟩
  rw [Nat.mod_mod_of_dvd n (pow_dvd_pow p (by omega : J/8 ≤ J)),
    Nat.mod_mod_of_dvd n (dvd_pow_self p (by omega : J ≠ 0)), fewHigh_mod_power]
  exact failure_in_cover hp hp5 hJ hn hi bad

/-- For a complete affine period, actual central-binomial valuation failures
occupy at most the exponentially small finite cover. -/
theorem affine_failure_card {p J i M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hJ : 16 ≤ J) (hi : i < p) (hMp : M.Coprime p) (b : ℕ) :
    (((range (p^J)).filter (fun t => i < M*t+b ∧
      (M*t+b).centralBinom.factorization p < (M*t+b-i).factorization p)).card : ℚ)
      ≤ 2*(15/16:ℚ)^J*(p:ℚ)^(J-1) := by
  classical
  let B := (range (p^J)).filter (fun r =>
    r%p^(J/8)=i ∨ (r%p=i ∧ fewHigh p hp.pos J r))
  have hsub : (range (p^J)).filter (fun t => i < M*t+b ∧
      (M*t+b).centralBinom.factorization p < (M*t+b-i).factorization p) ⊆
      (range (p^J)).filter (fun t => (M*t+b)%p^J ∈ B) := by
    intro t ht
    rcases mem_filter.mp ht with ⟨ht,hn,hbad⟩
    exact mem_filter.mpr ⟨ht, failure_residue_mem hp hp5 hJ hn hi hbad⟩
  have hc := (Finset.card_le_card hsub).trans
    (affine_preimage_card_le (hMp.pow_right J) b B)
  have hc' : (((range (p^J)).filter (fun t => i < M*t+b ∧
      (M*t+b).centralBinom.factorization p < (M*t+b-i).factorization p)).card : ℚ)
      ≤ B.card := by exact_mod_cast hc
  exact hc'.trans (residue_cover_card hp5 hJ hi)

/-- A finite interval costs at most one additional residue block. -/
theorem affine_failure_interval_card {p J i M : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hJ : 16 ≤ J) (hi : i < p) (hMp : M.Coprime p) (b T : ℕ) :
    (((range T).filter (fun t => i < M*t+b ∧
      (M*t+b).centralBinom.factorization p < (M*t+b-i).factorization p)).card : ℚ)
      ≤ ((T/p^J+1 : ℕ):ℚ) * (2*(15/16:ℚ)^J*(p:ℚ)^(J-1)) := by
  classical
  let B := (range (p^J)).filter (fun r =>
    r%p^(J/8)=i ∨ (r%p=i ∧ fewHigh p hp.pos J r))
  have hsub : (range T).filter (fun t => i < M*t+b ∧
      (M*t+b).centralBinom.factorization p < (M*t+b-i).factorization p) ⊆
      (range T).filter (fun t => (M*t+b)%p^J ∈ B) := by
    intro t ht
    rcases mem_filter.mp ht with ⟨ht,hn,hbad⟩
    exact mem_filter.mpr ⟨ht, failure_residue_mem hp hp5 hJ hn hi hbad⟩
  have hc := (Finset.card_le_card hsub).trans
    (affine_preimage_interval_card (hMp.pow_right J) b T B)
  have hc' : (((range T).filter (fun t => i < M*t+b ∧
      (M*t+b).centralBinom.factorization p < (M*t+b-i).factorization p)).card : ℚ)
      ≤ ((T/p^J+1 : ℕ):ℚ) * B.card := by exact_mod_cast hc
  exact hc'.trans (mul_le_mul_of_nonneg_left (residue_cover_card hp5 hJ hi) (by positivity))

end Erdos396Exponential

/- Finite-band adapter for the full valuation-deficit estimate. The double
union over primes and offsets already appears in the canonical R5 `digit_step`
(merged PR #54530); the new input here is the affine exponential bound for full
valuation deficits. This adapter claims no unbounded-prime conclusion. -/
namespace Erdos396Exponential
open Finset
open scoped Classical

/-- Independent depths are allowed for each prime. The offsets share one
uniform range; no independence of the bad events is assumed. -/
theorem finite_band_failure_card (P : Finset ℕ) (J : ℕ → ℕ) (M b T k : ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hlarge : ∀ p ∈ P, 5 ≤ p)
    (hdepth : ∀ p ∈ P, 16 ≤ J p) (hcoprime : ∀ p ∈ P, M.Coprime p)
    (hoffset : ∀ p ∈ P, k < p) :
    (((range T).filter (fun t => ∃ p ∈ P, ∃ i ∈ range (k+1),
      i < M*t+b ∧ (M*t+b).centralBinom.factorization p <
        (M*t+b-i).factorization p)).card : ℚ) ≤
      (k+1 : ℚ) * ∑ p ∈ P, ((T/p^(J p)+1 : ℕ):ℚ) *
        (2*(15/16:ℚ)^(J p)*(p:ℚ)^(J p-1)) := by
  classical
  let F := fun p i => (range T).filter (fun t => i < M*t+b ∧
      (M*t+b).centralBinom.factorization p < (M*t+b-i).factorization p)
  let cost : ℕ → ℚ := fun p => ((T/p^(J p)+1 : ℕ):ℚ) *
      (2*(15/16:ℚ)^(J p)*(p:ℚ)^(J p-1))
  have he : (range T).filter (fun t => ∃ p ∈ P, ∃ i ∈ range (k+1),
      i < M*t+b ∧ (M*t+b).centralBinom.factorization p <
        (M*t+b-i).factorization p) = P.biUnion (fun p => (range (k+1)).biUnion (F p)) := by
    ext t
    simp only [mem_filter, mem_biUnion, F]
    aesop
  have hcard : (P.biUnion (fun p => (range (k+1)).biUnion (F p))).card ≤
      ∑ p ∈ P, ∑ i ∈ range (k+1), (F p i).card := by
    apply Finset.card_biUnion_le.trans
    exact Finset.sum_le_sum (by intro p _; exact Finset.card_biUnion_le)
  rw [he]
  calc
    _ ≤ ∑ p ∈ P, ∑ i ∈ range (k+1), ((F p i).card : ℚ) := by exact_mod_cast hcard
    _ ≤ ∑ p ∈ P, ∑ _i ∈ range (k+1), cost p := by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro i hi
      exact affine_failure_interval_card (hprime p hp) (hlarge p hp) (hdepth p hp)
        (by have := mem_range.mp hi; have := hoffset p hp; omega) (hcoprime p hp) b T
    _ = (k+1 : ℚ) * ∑ p ∈ P, cost p := by
      simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [mul_sum]
    _ = _ := rfl

end Erdos396Exponential

/-
A strict valuation deficit for a short descending factorial occurs in exactly
one row. The sum/unique-row argument follows @JaviSoto's `window` proof in
https://github.com/JaviSoto/open-math-agents/blob/4e1083441c0c6b6396c884cefb696aaadff9f3c0/Erdos396SkipWindows.lean.
The same difference-less-than-p argument occurs in the canonical R5 parent
(#54530), `prime_sq_not_dvd_descFactorial`. Here the threshold is arbitrary,
and only k<p is needed: primality itself is unnecessary for this bridge.
-/

namespace Erdos396DescendingLoss
open Finset

/-- Two divisible rows cannot be closer than their common positive divisor. -/
theorem row_divisor_unique {n k p i j : ℕ} (hkp : k < p) (hkn : k < n)
    (hi : i ∈ range (k+1)) (hj : j ∈ range (k+1))
    (hdi : p ∣ n-i) (hdj : p ∣ n-j) : i = j := by
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd := Nat.dvd_sub hdi hdj
    have lo := Nat.le_of_dvd (by omega : 0 < (n-i)-(n-j)) hd
    omega
  · have hd := Nat.dvd_sub hdj hdi
    have lo := Nat.le_of_dvd (by omega : 0 < (n-j)-(n-i)) hd
    omega

/-- All rows are nonzero when the endpoint is past the whole window. -/
theorem descending_factorization_sum {n k p : ℕ} (hkn : k < n) :
    (n.descFactorial (k+1)).factorization p =
      ∑ i ∈ range (k+1), (n-i).factorization p := by
  rw [Nat.descFactorial_eq_prod_range, Nat.factorization_prod_apply]
  intro i hi
  have := mem_range.mp hi
  omega

/-- Once a divisible row is specified, it carries the entire valuation. -/
theorem descending_factorization_eq_row {n k p i : ℕ}
    (hkp : k < p) (hkn : k < n) (hi : i ∈ range (k+1)) (hdi : p ∣ n-i) :
    (n.descFactorial (k+1)).factorization p = (n-i).factorization p := by
  rw [descending_factorization_sum hkn]
  apply sum_eq_single_of_mem i hi
  intro j hj hji
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdj
  exact hji (row_divisor_unique hkp hkn hj hi hdj hdi)

/-- A row deficit always gives a window deficit; when k<p the converse holds.
The statement works for every natural threshold v, not just a binomial valuation. -/
theorem deficit_iff_row {n k p v : ℕ} (hkp : k < p) (hkn : k < n) :
    v < (n.descFactorial (k+1)).factorization p ↔
      ∃ i ∈ range (k+1), i < n ∧ v < (n-i).factorization p := by
  constructor
  · intro h
    have hpos : 0 < ∑ i ∈ range (k+1), (n-i).factorization p := by
      rw [← descending_factorization_sum hkn]
      omega
    obtain ⟨i,hi,hval⟩ := sum_pos_iff.mp hpos
    have hdi : p ∣ n-i := by
      by_contra hd
      rw [Nat.factorization_eq_zero_of_not_dvd hd] at hval
      omega
    rw [descending_factorization_eq_row hkp hkn hi hdi] at h
    exact ⟨i,hi,by have := mem_range.mp hi; omega,h⟩
  · rintro ⟨i,hi,_,h⟩
    rw [descending_factorization_sum hkn]
    exact h.trans_le (single_le_sum (f := fun j => (n-j).factorization p)
      (fun _ _ => Nat.zero_le _) hi)

/-- The actual central-binomial failure is equivalent to a failure at one row. -/
theorem centralBinom_loss_iff {n k p : ℕ} (hkp : k < p) (hkn : k < n) :
    n.centralBinom.factorization p < (n.descFactorial (k+1)).factorization p ↔
      ∃ i ∈ range (k+1), i < n ∧
        n.centralBinom.factorization p < (n-i).factorization p :=
  deficit_iff_row hkp hkn

/-- Explicit witness form for direct application to a failed falling factorial. -/
theorem centralBinom_loss_row {n k p : ℕ} (hkp : k < p) (hkn : k < n)
    (hbad : n.centralBinom.factorization p < (n.descFactorial (k+1)).factorization p) :
    ∃ i ∈ range (k+1), i < n ∧
      n.centralBinom.factorization p < (n-i).factorization p :=
  (centralBinom_loss_iff hkp hkn).mp hbad

end Erdos396DescendingLoss

/- Quantitative estimates for valuation failures at a growing set of primes. -/
namespace Erdos396Exponential
open Finset

/-- Each dyadic block of positive integers adds at most one to the reciprocal sum. -/
theorem reciprocal_dyadic (m : ℕ) :
    ∑ p ∈ Ioc (0:ℕ) (2^m), (1:ℚ)/p ≤ m+1 := by
  induction m with
  | zero => norm_num [show Ioc (0:ℕ) 1 = {1} by decide]
  | succ m ih =>
    let a : ℕ := 2^m
    have ap : 0 < a := by dsimp [a]; positivity
    have sub : Ioc 0 (2^(m+1)) = Ioc 0 a ∪ Ioc a (2*a) := by
      rw [Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) (by omega : a ≤ 2*a)]
      rw [pow_succ']
    have dis : Disjoint (Ioc 0 a) (Ioc a (2*a)) := by
      apply disjoint_left.mpr
      intro p hp h
      exact (not_lt_of_ge (mem_Ioc.mp hp).2) (mem_Ioc.mp h).1
    have block : (∑ p ∈ Ioc a (2*a), (1:ℚ)/p) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ Ioc a (2*a), (1:ℚ)/a := by
          apply sum_le_sum
          intro p hp
          exact one_div_le_one_div_of_le (by exact_mod_cast ap) (by exact_mod_cast (mem_Ioc.mp hp).1.le)
        _ = 1 := by
          rw [sum_const,Nat.card_Ioc,show 2*a-a = a by omega,nsmul_eq_mul]
          have nz : (a : ℚ) ≠ 0 := by exact_mod_cast ap.ne'
          field_simp
    rw [sub,sum_union dis]
    change (∑ p ∈ Ioc 0 a, (1:ℚ)/p) ≤ (m:ℚ)+1 at ih
    push_cast
    linarith

/-- The one-prime finite-interval loss is at most its normalized cost once
a complete period fits into the interval. -/
theorem period_cost_le {p J T : ℕ} (hp : 0 < p) (hJ : 0 < J) (ht : p^J ≤ T) :
    ((T / p^J + 1 : ℕ) : ℚ) * (2*(15/16:ℚ)^J*(p:ℚ)^(J-1)) ≤
      (4*(T:ℚ)*(15/16:ℚ)^J) * (1/(p:ℚ)) := by
  have jp : J = (J-1)+1 := by omega
  have divle := Nat.div_mul_le_self T (p^J)
  have cnt : (T / p^J + 1) * p^J ≤ 2*T := by nlinarith
  have lift : (((T / p^J + 1 : ℕ) : ℚ) * (p:ℚ)^J) ≤ 2*(T:ℚ) := by exact_mod_cast cnt
  have pp : (0:ℚ) < p := by exact_mod_cast hp
  have ppow : (p:ℚ)^(J-1)*(p:ℚ) = (p:ℚ)^J := by rw [← pow_succ, ← jp]
  rw [mul_one_div]
  apply (le_div_iff₀ pp).mpr
  calc
    _ = (2*(15/16:ℚ)^J) * (((T / p^J + 1 : ℕ) : ℚ) * (p:ℚ)^J) := by rw [← ppow]; ring
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left lift (by positivity : 0 ≤ 2*(15/16:ℚ)^J)]

end Erdos396Exponential

/- The simultaneous valuation estimate on an explicit growing prime range. -/
namespace Erdos396Exponential
open Finset
open scoped Classical

theorem band_cost_le (P : Finset ℕ) {m J T : ℕ}
    (hP : P ⊆ Ioc 0 (2^m)) (hJ : 0 < J) (hT : (2^m)^J ≤ T) :
    ∑ p ∈ P, ((T / p^J+1 : ℕ) : ℚ) * (2*(15/16:ℚ)^J*(p:ℚ)^(J-1)) ≤
      (4*(T:ℚ)*(15/16:ℚ)^J)*((m:ℚ)+1) := by
  calc
    _ ≤ ∑ p ∈ P, (4*(T:ℚ)*(15/16:ℚ)^J) * (1/(p:ℚ)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨pp,hi⟩ := mem_Ioc.mp (hP hp)
      exact period_cost_le pp hJ ((Nat.pow_le_pow_left hi J).trans hT)
    _ = _ * ∑ p ∈ P, (1:ℚ)/p := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ => by positivity)).trans
        (reciprocal_dyadic m)

/-- The exponential factor absorbs the reciprocal sum over all primes in the band. -/
theorem moving_decay (u : ℕ) :
    (15/16:ℚ)^(32*u)*((2:ℚ)^u+1) ≤ 2/(2:ℚ)^u := by
  have high : 1 ≤ (2:ℚ)^u := one_le_pow₀ (by norm_num)
  have small : (15/16:ℚ)^(32*u)*(2:ℚ)^u*(2:ℚ)^u ≤ 1 := by
    rw [pow_mul, ← mul_pow, ← mul_pow]
    exact pow_le_one₀ (by positivity) (by norm_num)
  apply (le_div_iff₀ (by positivity : (0:ℚ) < 2^u)).mpr
  calc
    (15/16:ℚ)^(32*u)*(2^u+1)*2^u ≤ (15/16:ℚ)^(32*u)*(2*2^u)*2^u := by
      gcongr
      linarith
    _ = 2*((15/16:ℚ)^(32*u)*2^u*2^u) := by ring
    _ ≤ 2 := by linarith

/-- For all tested primes up to 2^(2^u) and every offset at most k, the fraction
of affine parameters exhibiting any positive-row valuation deficit is at most
8(k+1)/2^u, once the interval contains a period for its largest allowed prime.
No independence assumptions on primes or offsets are required. -/
theorem growing_band_failure_card (P : Finset ℕ) (M b T k u : ℕ)
    (hu : 0 < u) (hT : (2^(2^u))^(32*u) ≤ T)
    (hband : P ⊆ Ioc 0 (2^(2^u))) (hprime : ∀ p ∈ P, p.Prime)
    (hlarge : ∀ p ∈ P, 5 ≤ p) (hcoprime : ∀ p ∈ P, M.Coprime p)
    (hoffset : ∀ p ∈ P, k < p) :
    (((range T).filter (fun t => ∃ p ∈ P, ∃ i ∈ range (k+1),
      i < M*t+b ∧ (M*t+b).centralBinom.factorization p <
        (M*t+b-i).factorization p)).card : ℚ) ≤ 8*((k:ℚ)+1)*T/(2:ℚ)^u := by
  classical
  have h := finite_band_failure_card P (fun _ => 32*u) M b T k hprime hlarge
    (fun _ _ => by omega) hcoprime hoffset
  have cost := band_cost_le P hband (by omega : 0 < 32*u) hT
  have joint := h.trans (mul_le_mul_of_nonneg_left cost (by positivity))
  have den := moving_decay u
  push_cast at joint
  calc
    _ ≤ _ := joint
    _ = (4*((k:ℚ)+1)*T)*((15/16:ℚ)^(32*u)*(2^u+1)) := by ring
    _ ≤ (4*((k:ℚ)+1)*T)*(2/(2:ℚ)^u) := mul_le_mul_of_nonneg_left den (by positivity)
    _ = 8*((k:ℚ)+1)*T/(2:ℚ)^u := by ring

end Erdos396Exponential

/- Combine a full-valuation estimate for primes at most Y with the registered
large-prime square sieve. The square sieve and factorization assembly come from
the R2 reduction by @ChristFollower873461, reused by @Hankyone in #54530. -/
namespace Erdos396Exponential
open Finset
open OMA.R_Erdos396_erdos_396_R5
open scoped Classical

/-- A set with large-prime support produces an actual solution on the progression
as soon as its size exceeds the two finite exceptional-set bounds. -/
theorem select_large_prime_support {M T k Y : ℕ} {S G : Finset ℕ} {delta : ℚ}
    (hkY : k < Y) (hM : k+1 < M) (smooth : ∀ p, p.Prime → p ∣ M → p ≤ Y)
    (hS : (S.card:ℚ) ≤ delta)
    (paid : ∀ t < T, t ∉ S → ∀ p : ℕ, p.Prime → p ≤ Y →
      ((M*(t+1)-1).descFactorial (k+1)).factorization p ≤
        (M*(t+1)-1).centralBinom.factorization p)
    (hGT : G ⊆ range T)
    (hsize : delta + ((k+1)*(T/Y + Nat.sqrt (M*T)+1) : ℕ) < (G.card:ℚ))
    (tail : ∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
      p ∣ (M*(t+1)-1).descFactorial (k+1) → p ∣ (M*(t+1)-1).centralBinom) :
    ∃ t ∈ G, (M*(t+1)-1).descFactorial (k+1) ∣ (M*(t+1)-1).centralBinom := by
  classical
  obtain ⟨B,cardB,hitB⟩ := square_sieve (T := T) hkY hM smooth
  have notsub : ¬ G ⊆ S ∪ B := by
    intro sub
    have c : G.card ≤ S.card+B.card := (card_le_card sub).trans (card_union_le S B)
    have cr : (G.card:ℚ) ≤ (S.card:ℚ)+(B.card:ℚ) := by exact_mod_cast c
    have br : (B.card:ℚ) ≤ (((k+1)*(T/Y + Nat.sqrt (M*T)+1) : ℕ):ℚ) := by exact_mod_cast cardB
    linarith
  obtain ⟨t,ht,hout⟩ := not_subset.mp notsub
  have outS := fun h => hout (mem_union_left B h)
  have outB := fun h => hout (mem_union_right S h)
  have ltT := mem_range.mp (hGT ht)
  let n := M*(t+1)-1
  have klt : k < n := by
    have := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
    dsimp only [n]; omega
  have nonzero : n.descFactorial (k+1) ≠ 0 := by
    rw [Ne,Nat.descFactorial_eq_zero_iff_lt]
    omega
  refine ⟨t,ht,(Nat.factorization_le_iff_dvd nonzero (Nat.centralBinom_pos n).ne').mp ?_⟩
  intro p
  by_cases hp : p.Prime
  · by_cases py : p ≤ Y
    · exact paid t ltT outS p hp py
    · by_cases dvd : p ∣ n.descFactorial (k+1)
      · have noSq := prime_sq_not_dvd_descFactorial hp klt (by omega : k < p)
          (fun i hi h => outB (hitB t ltT i hi p hp (by omega) h))
        have low : (n.descFactorial (k+1)).factorization p < 2 :=
          Nat.lt_of_not_ge fun hh => noSq ((hp.pow_dvd_iff_le_factorization nonzero).mpr hh)
        have pos := hp.factorization_pos_of_dvd (Nat.centralBinom_pos n).ne'
          (tail t ht p hp (by omega) dvd)
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd dvd]
        exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Erdos396Exponential

/- Quantitative full prime-valuation coverage on the registered factorial progression. -/
namespace Erdos396Exponential
open Finset
open OMA.R_Erdos396_erdos_396_R5
open scoped Classical

/-- Count all failures of the falling-factorial valuation inequality through the
growing cutoff. The small-prime payment is the registered one from @SulkBash,
used by @Hankyone in reduction #54530. -/
theorem factorial_growing_failure_card {B k u T : ℕ} (hB : 4 ≤ B) (hk : k < B)
    (hu : 0 < u) (hT : (2^(2^u))^(32*u) ≤ T) :
    let M := B.factorial ^ ((k+1)^2)
    let Y := 2^(2^u)
    (((range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ p ≤ Y ∧
      (M*(t+1)-1).centralBinom.factorization p <
        ((M*(t+1)-1).descFactorial (k+1)).factorization p)).card : ℚ) ≤
      8*((k:ℚ)+1)*T/(2:ℚ)^u := by
  classical
  let M := B.factorial ^ ((k+1)^2)
  let Y := 2^(2^u)
  let P := (Ioc B Y).filter Nat.Prime
  obtain ⟨hM,sm,pay⟩ := small_primes k B (by omega)
  change k+1 < M at hM
  have aff (t : ℕ) : M*(t+1)-1 = M*t+(M-1) := by rw [Nat.mul_succ]; omega
  have band : P ⊆ Ioc 0 Y := by
    intro p hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    exact mem_Ioc.mpr ⟨by omega,hi⟩
  have large (p : ℕ) (h : p ∈ P) := (mem_Ioc.mp (mem_filter.mp h).1).1
  have cop (p : ℕ) (hp : p ∈ P) : M.Coprime p := by
    apply Nat.Coprime.symm
    apply (mem_filter.mp hp).2.coprime_iff_not_dvd.mpr
    intro d
    exact (not_le_of_gt (large p hp)) (sm p (mem_filter.mp hp).2 d)
  have bound := growing_band_failure_card P M (M-1) T k u hu hT band
    (fun _ h => (mem_filter.mp h).2) (fun p h => by have := large p h; omega)
    cop (fun p h => hk.trans (large p h))
  apply le_trans ?_ bound
  apply Nat.cast_le.mpr
  apply card_le_card
  intro t ht
  simp only [mem_filter] at ht ⊢
  obtain ⟨ht,p,hp,py,bad⟩ := ht
  have pb : B < p := by
    by_contra! small
    exact (not_lt_of_ge (pay t p hp small)) bad
  have kn : k < M*(t+1)-1 := by
    have := Nat.le_mul_of_pos_right M (by omega : 0 < t+1)
    omega
  obtain ⟨i,hi,hpos,deficit⟩ := Erdos396DescendingLoss.centralBinom_loss_row
    (hk.trans pb) kn bad
  rw [aff] at hpos deficit
  exact ⟨ht,p,show p ∈ P from mem_filter.mpr ⟨mem_Ioc.mpr ⟨pb,py⟩,hp⟩,i,hi,hpos,deficit⟩

/-- Large-prime support on more than the explicit combined loss produces
an integer solving the indicated instance. The support set remains an input. -/
theorem growing_cutoff_selection {B k u T : ℕ} (G : Finset ℕ) (hB : 4 ≤ B) (hk : k < B)
    (hu : 0 < u) (hT : (2^(2^u))^(32*u) ≤ T) (hBY : B ≤ 2^(2^u)) (hGT : G ⊆ range T) :
    let M := B.factorial ^ ((k+1)^2)
    let Y := 2^(2^u)
    8*((k:ℚ)+1)*T/(2:ℚ)^u + (((k+1)*(T/Y + Nat.sqrt (M*T)+1) : ℕ):ℚ) < G.card →
    (∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
      p ∣ (M*(t+1)-1).descFactorial (k+1) → p ∣ (M*(t+1)-1).centralBinom) →
    ∃ t ∈ G, (M*(t+1)-1).descFactorial (k+1) ∣ (M*(t+1)-1).centralBinom := by
  classical
  let M := B.factorial ^ ((k+1)^2)
  let Y := 2^(2^u)
  let S := (range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ p ≤ Y ∧
    (M*(t+1)-1).centralBinom.factorization p <
      ((M*(t+1)-1).descFactorial (k+1)).factorization p)
  have bound : (S.card:ℚ) ≤ 8*((k:ℚ)+1)*T/(2:ℚ)^u := factorial_growing_failure_card hB hk hu hT
  obtain ⟨hM,sm,_⟩ := small_primes k B (by omega)
  dsimp only
  intro size tail
  refine select_large_prime_support (hk.trans_le hBY) hM (fun p hp h => (sm p hp h).trans hBY)
    bound ?_ hGT size tail
  intro t ht h p hp py
  by_contra! deficit
  exact h (mem_filter.mpr ⟨mem_range.mpr ht,p,hp,py,deficit⟩)

end Erdos396Exponential

/- A positive-density large-prime condition with explicit parameter scales. -/
namespace Erdos396Exponential
open Finset
open scoped Classical

theorem density_budget {A K M T Y D : ℕ} (hA : 0 < A) (hT : 0 < T)
    (hd : 32*A*K ≤ D) (hD : 0 < D) (hy : 8*A*K ≤ Y) (ht : 8*A*K ≤ T)
    (hm : (8*A*K)^2*M ≤ T) :
    8*(K:ℚ)*T/D + ((K*(T/Y + Nat.sqrt (M*T)+1) : ℕ):ℚ) < (T:ℚ)/A := by
  let C := 8*A*K
  have div : C*(T/Y) ≤ T := calc
    _ ≤ Y*(T/Y) := Nat.mul_le_mul_right _ hy
    _ = (T/Y)*Y := Nat.mul_comm _ _
    _ ≤ T := Nat.div_mul_le_self _ _
  have sq : (C*Nat.sqrt (M*T))^2 ≤ T^2 := calc
    _ = C^2*(Nat.sqrt (M*T))^2 := mul_pow _ _ _
    _ ≤ C^2*(M*T) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = (C^2*M)*T := by ring
    _ ≤ T*T := Nat.mul_le_mul_right _ hm
    _ = T^2 := by ring
  have root : C*Nat.sqrt (M*T) ≤ T := by nlinarith
  have three : 8*A*(K*(T/Y+Nat.sqrt (M*T)+1)) ≤ 3*T := by
    change C ≤ T at ht
    calc
      _ = C*(T/Y) + C*Nat.sqrt (M*T) + C := by dsimp only [C]; ring
      _ ≤ T+T+T := by omega
      _ = 3*T := by ring
  have br : 8*(A:ℚ)*((K*(T/Y+Nat.sqrt (M*T)+1):ℕ):ℚ) ≤ 3*T := by exact_mod_cast three
  have dpos : (0:ℚ) < D := by exact_mod_cast hD
  have apos : (0:ℚ) < A := by exact_mod_cast hA
  have tpos : (0:ℚ) < T := by exact_mod_cast hT
  have first : (8*(K:ℚ)*T/D)*(4*A) ≤ T := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ dpos).mpr
    have dn : (32:ℚ)*A*K ≤ D := by exact_mod_cast hd
    nlinarith [mul_le_mul_of_nonneg_right dn tpos.le]
  apply (lt_div_iff₀ apos).mpr
  linarith [show (8*(K:ℚ)*T/D + ((K*(T/Y+Nat.sqrt (M*T)+1):ℕ):ℚ))*(A:ℚ) =
    (8*K*T/D)*(4*A)/4 + (8*A*((K*(T/Y+Nat.sqrt (M*T)+1):ℕ):ℚ))/8 by ring]

/-- Support at primes above Y on at least a 1/A proportion of the parameters
suffices under explicit numerical hypotheses on the period and the interval. -/
theorem positive_density_tail_selection {B k u T A : ℕ} (G : Finset ℕ)
    (hB : 4 ≤ B) (hk : k < B) (hu : 0 < u) (hT : (2^(2^u))^(32*u) ≤ T)
    (hBY : B ≤ 2^(2^u)) (hA : 0 < A) (scale : 32*A*(k+1) ≤ 2^u)
    (hGT : G ⊆ range T) (fraction : T ≤ A*G.card) :
    let M := B.factorial ^ ((k+1)^2)
    let Y := 2^(2^u)
    (8*A*(k+1))^2*M ≤ T →
    (∀ t ∈ G, ∀ p : ℕ, p.Prime → Y < p →
      p ∣ (M*(t+1)-1).descFactorial (k+1) → p ∣ (M*(t+1)-1).centralBinom) →
    ∃ t ∈ G, (M*(t+1)-1).descFactorial (k+1) ∣ (M*(t+1)-1).centralBinom := by
  dsimp only
  intro size support
  have dy : 2^u ≤ 2^(2^u) := Nat.lt_two_pow_self.le
  have dt : 2^(2^u) ≤ T :=
    (Nat.le_of_dvd (by positivity : 0 < (2^(2^u))^(32*u))
      (dvd_pow_self _ (by omega : 32*u ≠ 0))).trans hT
  have little : 8*A*(k+1) ≤ 2^u := by nlinarith
  have total := density_budget hA (lt_of_lt_of_le (by positivity) dt) scale
    (by positivity) (little.trans dy) ((little.trans dy).trans dt) size
  apply growing_cutoff_selection G hB hk hu hT hBY hGT _ support
  apply lt_of_lt_of_le (by simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using total)
  apply (div_le_iff₀ (by exact_mod_cast hA : (0:ℚ) < A)).mpr
  exact_mod_cast (Nat.mul_comm A G.card ▸ fraction : T ≤ G.card*A)

end Erdos396Exponential
