import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R3

/-!
# The cardinality-nine bound in the analytic branch of Erdős 1052

The physical hypotheses are those of @AlfredMelson's registered #48008 H1.
This component builds on @drdedge's registered Euler and path estimates
(#43421), @sanchan's path decomposition and refinement (#24494), and the
cardinality split by @CBaquero (#42046) and @596050 (#49708). The finite
period-105 calculation weakens the prime-path recurrence in @AlfredMelson's
desk notes #229823, #229827 and #229841. The theorem below rules out ten
kernel primes and leaves the cases of eight and nine open.
-/

/-
A simple prime above the Mersenne prime 131071 pays a smaller path weight
than the unrestricted bound. This excludes eleven or more repeated odd
primes in the indicated 7927-simple branch of Erdős 1052.

The cardinality split is @596050's #49708, from @CBaquero's #42046.
The Euler charge, Mersenne decomposition and kernel-gap helpers below are
from @drdedge's merged #43421 at df45965d1d6bdc6f0ebd7261426c595fa215410e.
The finite parent calculation adapts @sanchan's Erdos1052C19 work in
#24494 at 836a856d065c7015be78cb7fe730e33376464784.
For related prior work, @AlfredMelson reports a stronger bound of seven
in notes #229823, #229827 and #229841 using @sanchan's path decomposition
and a large finite coefficient certificate. The proof here only needs the
single 131071 path refinement and exact rational inequalities.
These arguments build on the registered unitary-balance and path estimates
cited by those authors. The public general theorem below has no dependence on the
pending cardinality split.
-/

/-
Supplier bound for 131071 and rational endpoint for the 7927-simple branch.
The four composite successors and odd-factor split are adapted from registered
Erdos1052C19.T131071_13215 (neighboring H2.R1.H1.R1). The new premise only
requires all odd successor factors at least 17, without a square exclusion.
The endpoint reuses @drdedge #43421 weights with this improved 131071 leaf.
This arithmetic file alone makes no claim about actual UPNs.
-/

namespace Erdos1052CardEleven

private theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)

private theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by rintro rfl; omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩

theorem supplier131071 {p : ℕ} (hp : p.Prime) (hd : 131071 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 17 ≤ r) :
    4194271 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 4 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 131071 * 2 ^ e - 1 := by omega
    clear hj hd hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 262141) (by decide) (by decide))
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 524283) (by decide) (by decide))
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 1048567) (by decide) (by decide))
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2097135) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 131071 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have h17 := hgap r hr hr2 hrp
    generalize 2 ^ e * (r * k) = t at hj hrk
    omega

theorem weight131071_bounds :
    (1 + 1 / 131071 : ℚ) ≤ 131072 / 131071 * (4194272 / 4194270) ∧
    (131072 / 131071 : ℚ) * (4194272 / 4194270) ≤ 131072 / 131070 := by
  norm_num

theorem endpoint_eleven :
    (1048577 / 1048576 : ℚ) *
      ((4 / 3 * (6 / 5 * (20 / 19 * (266000 / 265998)))) *
        (8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222)))) *
        (32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654)))) * 1) *
      ((8192 / 8191 * (16382 / 16381 * (1048384 / 1048382))) *
        (131072 / 131071 * (4194272 / 4194270)) * (524288 / 524286) *
        (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) *
        (1 / (1 - (4 / 3 * (7866 / 7862) * (4 / (2097 * 14)))))) < 2 := by
  norm_num

end Erdos1052CardEleven

/-
Refinement of @drdedge's merged #43421 `KernelRestriction.obstruct_in`.
Pinned source: https://github.com/lefttosolve2/open-math-agents/blob/df45965d1d6bdc6f0ebd7261426c595fa215410e/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.lean
All original normalized balance and path hypotheses are retained, with a fixed
kernel floor 7000. Only the 131071 Mersenne-leaf weight is improved, using the
credited finite successor argument in Parent131071. The permitted smooth
rate increases to 182/1000000, enough for the cardinality 11 Euler bound.
This node theorem is separate from the actual-UPN outer specialization.
-/

namespace Erdos1052HighCardinality
open KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

set_option maxHeartbeats 2000000 in
theorem obstruct_eleven {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (ker : ∀ r ∈ N, 7000 ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ 182/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (_m3 : 3 ∈ P) (_m5 : 5 ∈ P) (_m7 : 7 ∈ P) (_m19 : 19 ∈ P) (_m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ 7000 := by omega
  have lim : 7000 ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*7000-1) (by omega) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have hge := Erdos1052CardEleven.supplier131071 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · have hh := ker r hrN; omega
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := b131071
    have _m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,_m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end Erdos1052HighCardinality

namespace Erdos1052HighCardinality
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem card_le_ten {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (simple : 7927 ∣ n ∧ ¬7927^2 ∣ n) : S.card ≤ 10 := by
  by_contra! large
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have m : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have ker (z : ℕ) (hz : z ∈ S) : 7000 ≤ z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - large floor
    omega
  let c : ℚ := 4/3*(7866/7862)
  let rate : ℚ := c*((∏z ∈ S,(z:ℚ)/(z-1))-1)
  have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
  have compare : (4:ℚ)/(2097*((S.card:ℚ)+3)) ≤ 4/(2097*14) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have x : (11:ℚ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt large
    linarith only [x]
  have bound := mul_le_mul_of_nonneg_left (eu.trans compare) (by norm_num : (0:ℚ)≤4/3*(7866/7862))
  have cap : rate ≤ 182/1000000 := by
    change 4/3*(7866/7862)*_ ≤ _
    exact bound.trans (by norm_num)
  have hD := discounted_sum (S:=S) (B:=∅) (fun z hz => ⟨(hNS z hz).1,show 2622 ≤ z by
    have b := ker z hz
    exact (by decide : 2622≤7000).trans b⟩) (empty_subset _) (by simp)
  have fees : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
      (∑ u ∈ U, if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate := by
    intro U smooth
    simpa only [sum_empty,sub_zero,rate,c] using hD U smooth
  exact obstruct_eleven hP hNS hK hKr hKK1 hNb ker raw rate (lt_of_le_of_lt cap (by norm_num)) cap fees E
    (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs m3 m5 m7 m19 m31 m223 m991 m1783 m
    ((hmem _).mp m).2.2.2 n607

end Erdos1052HighCardinality

/-
Finite arithmetic for a periodic weakening of the prime-path coefficient
recurrence in @AlfredMelson's desk notes 229823/229827 (PR 48008.H1).
The arithmetic below is separate from the structural least-child/path argument.
It uses only residue exclusions modulo 3, 5 and 7; no primality test,
Miller--Rabin computation, or assertion about unitary perfect numbers is included.
-/

namespace PeriodicPrimeCoefficient

def scale : ℕ := 4194304
def period : ℕ := 105

def admissible (r : ℕ) : Bool :=
  r % 3 == 1 && r % 5 != 0 && r % 7 != 0 &&
  (r + 1) % 5 != 0 && (r + 1) % 7 != 0

def child (r b : ℕ) : ℕ := (b * r + period - 1) % period
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def parentDenominators : List ℕ := [2,4,8,16,32,64,128,256,512,1024]
def leafDenominators : List ℕ := [2,4,8,16,32,64,128,256,512,1024,2048,4096]

def coefficient : ℕ → ℕ → ℕ
  | 0, _ => 2 * scale
  | d + 1, r => scale + parentDenominators.foldl (fun best b =>
      if admissible (child r b) then max best (ceilDiv (coefficient d (child r b)) b)
      else best) (2 * scale / 2048)

def rootCoefficient (r : ℕ) : ℕ :=
  leafDenominators.foldl (fun total b =>
    if admissible (child r b) then total + ceilDiv (coefficient 3 (child r b)) b
    else total) (2 * scale / 4096)

abbrev residue_certificate : ∀ r : Fin 105,
    Nat.Coprime r.val period → rootCoefficient r.val ≤ 5251169 := by
  decide +kernel

theorem rootCoefficient_max (r : ℕ) (hr : r < period) (hc : Nat.Coprime r period) :
    rootCoefficient r ≤ 5251169 :=
  residue_certificate ⟨r, hr⟩ hc

theorem rootCoefficient_bound (r : ℕ) (hr : r < period) (hc : Nat.Coprime r period) :
    250 * rootCoefficient r ≤ 313 * scale := by
  have h := rootCoefficient_max r hr hc
  dsimp [scale]
  omega

abbrev coefficient_bounds_certificate : ∀ r : Fin 105,
    scale ≤ coefficient 3 r.val ∧ coefficient 3 r.val ≤ 2 * scale := by
  decide +kernel

abbrev coefficient_tail_certificate : ∀ r : Fin 105,
    2048 * scale + 2 * scale ≤ 2048 * coefficient 3 r.val := by
  decide +kernel

def StepBound (k : ℕ) : Prop := ∀ r : Fin 105,
  admissible (child r.val (2 ^ k)) = true →
  2 ^ k * scale + coefficient 3 (child r.val (2 ^ k)) ≤
    2 ^ k * coefficient 3 r.val

abbrev step1 : StepBound 1 := by unfold StepBound; decide +kernel
abbrev step2 : StepBound 2 := by unfold StepBound; decide +kernel
abbrev step3 : StepBound 3 := by unfold StepBound; decide +kernel
abbrev step4 : StepBound 4 := by unfold StepBound; decide +kernel
abbrev step5 : StepBound 5 := by unfold StepBound; decide +kernel
abbrev step6 : StepBound 6 := by unfold StepBound; decide +kernel
abbrev step7 : StepBound 7 := by unfold StepBound; decide +kernel
abbrev step8 : StepBound 8 := by unfold StepBound; decide +kernel
abbrev step9 : StepBound 9 := by unfold StepBound; decide +kernel
abbrev step10 : StepBound 10 := by unfold StepBound; decide +kernel

theorem step_certificate (k : Fin 10) : StepBound (k.val + 1) := by
  fin_cases k
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8
  · exact step9
  · exact step10

theorem coefficient_bounds (r : ℕ) (hr : r < period) :
    scale ≤ coefficient 3 r ∧ coefficient 3 r ≤ 2 * scale :=
  coefficient_bounds_certificate ⟨r, hr⟩

theorem coefficient_tail (r : ℕ) (hr : r < period) :
    2048 * scale + 2 * scale ≤ 2048 * coefficient 3 r :=
  coefficient_tail_certificate ⟨r, hr⟩

theorem coefficient_step (r k : ℕ) (hr : r < period) (hk : 1 ≤ k) (hk' : k ≤ 10)
    (ha : admissible (child r (2 ^ k)) = true) :
    2 ^ k * scale + coefficient 3 (child r (2 ^ k)) ≤ 2 ^ k * coefficient 3 r := by
  have heq : k - 1 + 1 = k := by omega
  have h := step_certificate ⟨k - 1, by omega⟩ ⟨r, hr⟩
  simpa only [heq] using h (by simpa only [heq] using ha)

/-- Rational endpoint for the cardinality-ten reciprocal budget; no physical
hypotheses are inferred here. -/
theorem card10_numeric :
    (6828 / 6827 : ℚ) * ((313 / 250) * (4 / (2097 * 13)) +
      (4 / 3) * (4 / (2097 * 13)) ^ 2 / (1 - 4 / (2097 * 13))) < 919 / 5000000 := by
  norm_num

def fee (r j : ℕ) : ℕ :=
  if admissible (child r (2 ^ j)) then
    ceilDiv (coefficient 3 (child r (2 ^ j))) (2 ^ j) else 0

abbrev price_certificate : ∀ r : Fin 105, Nat.Coprime r.val period →
    250 * ((∑ j ∈ Finset.Icc 1 12, fee r.val j) + 2 * scale / 4096) ≤ 313 * scale := by
  decide +kernel

theorem root_price_bound (r : ℕ) (hr : r < period) (hc : Nat.Coprime r period) :
    250 * ((∑ j ∈ Finset.Icc 1 12, fee r j) + 2 * scale / 4096) ≤ 313 * scale :=
  price_certificate ⟨r, hr⟩ hc

end PeriodicPrimeCoefficient

/-
# Small successor multipliers are dyadic

An elementary arithmetic adapter for the periodic prime-path recurrence of
@AlfredMelson, desk notes 229823/229827. This file does not assert the physical
least-child or unique-supplier hypotheses: it states them explicitly. No
square exclusion is needed for the multiplier dichotomy.
-/

namespace Erdos1052PeriodicMultiplier

/-- Below 2048, a positive even number with no smaller odd prime factor is
one of the ten positive powers of two 2 through 1024. -/
theorem small_even_multiplier {b : ℕ} (hb : 0 < b) (heven : Even b)
    (hsmall : b < 2048)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ b → 2048 ≤ r) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ b = 2^k := by
  have only_two : ∀ {r : ℕ}, r.Prime → r ∣ b → r = 2 := by
    intro r hr hrd
    by_contra hr2
    have lower := hodd r hr hr2 hrd
    have upper := Nat.le_of_dvd hb hrd
    omega
  have hp := Nat.eq_prime_pow_of_unique_prime_dvd hb.ne' only_two
  refine ⟨b.primeFactorsList.length, ?_, ?_, hp⟩
  · by_contra hk
    have zero : b.primeFactorsList.length = 0 := by omega
    simp only [zero, pow_zero] at hp
    subst b
    norm_num at heven
  · have bound : 2 ^ b.primeFactorsList.length < 2 ^ 11 := by
      simpa only [← hp, show (2 : ℕ)^11 = 2048 by norm_num] using hsmall
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound
    omega

/-- Every odd factor of a least-child successor multiplier is either a kernel
prime or at least the chosen child. Thus a multiplier below 2048 is dyadic. -/
theorem successor_multiplier_dichotomy {p c b : ℕ} {S : Finset ℕ}
    (hp : Odd p) (hc : Odd c) (hfactor : p+1 = b*c)
    (hcmin : 2048 ≤ c)
    (hkernel : ∀ r ∈ S, 2048 ≤ r)
    (hleast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S ∨ c ≤ r) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ b = 2^k) ∨ 2048 ≤ b := by
  by_cases hlarge : 2048 ≤ b
  · exact Or.inr hlarge
  apply Or.inl
  have hb : 0 < b := by
    have : 0 < b*c := hfactor ▸ Nat.succ_pos p
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at this)
  have heven : Even b :=
    (Nat.even_mul.mp (hfactor ▸ hp.add_one)).resolve_right (Nat.not_even_iff_odd.mpr hc)
  apply small_even_multiplier hb heven (by omega)
  intro r hr hr2 hrd
  have hd : r ∣ p+1 := by
    rw [hfactor]
    exact dvd_mul_of_dvd_left hrd c
  rcases hleast r hr hr2 hd with hs | hcr
  · exact hkernel r hs
  · exact hcmin.trans hcr

/-- The numerical minimums used in the ten-prime branch imply the generic
2048 cutoff. No assumption about the multiplicity of child factors is used. -/
theorem successor_multiplier_at_6828 {p c b : ℕ} {S : Finset ℕ}
    (hp : Odd p) (hc : Odd c) (hfactor : p+1 = b*c)
    (hcmin : 2*6828-1 ≤ c)
    (hkernel : ∀ r ∈ S, 6828 ≤ r)
    (hleast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S ∨ c ≤ r) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ b = 2^k) ∨ 2048 ≤ b := by
  exact successor_multiplier_dichotomy hp hc hfactor (by omega)
    (fun r hr => (by decide : 2048 ≤ 6828).trans (hkernel r hr)) hleast

end Erdos1052PeriodicMultiplier

/-
The large-multiplier tail and modular hypotheses for the periodic recurrence.
Unique-supplier inputs are explicit; no physical supply theorem is assumed.
-/

namespace Erdos1052PeriodicMultiplier

theorem successor_multiplier_two_le {p c b : ℕ}
    (hp : Odd p) (hc : Odd c) (hfactor : p+1 = b*c) : 2 ≤ b := by
  have hb : 0 < b := by
    have : 0 < b*c := hfactor ▸ Nat.succ_pos p
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at this)
  have heven : Even b :=
    (Nat.even_mul.mp (hfactor ▸ hp.add_one)).resolve_right (Nat.not_even_iff_odd.mpr hc)
  have hm := Nat.even_iff.mp heven
  omega

theorem large_multiplier_tail {b : ℕ} {w : ℚ}
    (hb : 2048 ≤ b) (hw : w ≤ 2) : w / (b : ℚ) ≤ 2 / 2048 := by
  have hbq : (2048 : ℚ) ≤ b := by exact_mod_cast hb
  calc
    w / (b : ℚ) ≤ 2 / (b : ℚ) := div_le_div_of_nonneg_right hw (by linarith)
    _ ≤ 2 / 2048 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbq

/-- A large prime already known to be 1 modulo 3 meets every residue exclusion
in the periodic recurrence once 19 and 223 uniquely occupy receivers 5 and 7. -/
theorem large_prime_residues {p : ℕ} (hp : p.Prime) (hlarge : 223 < p)
    (hthree : p % 3 = 1)
    (hfive : 5 ∣ p+1 → p = 19) (hseven : 7 ∣ p+1 → p = 223) :
    p % 3 = 1 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0 ∧
      (p+1) % 5 ≠ 0 ∧ (p+1) % 7 ≠ 0 := by
  have small_mod (q : ℕ) (hq : 1 < q) (hqp : q < p) : p % q ≠ 0 := by
    intro hz
    have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  refine ⟨hthree, small_mod 5 (by decide) (by omega),
    small_mod 7 (by decide) (by omega), small_mod 11 (by decide) (by omega),
    small_mod 13 (by decide) (by omega), ?_, ?_⟩
  · intro hz
    have := hfive (Nat.dvd_of_mod_eq_zero hz)
    omega
  · intro hz
    have := hseven (Nat.dvd_of_mod_eq_zero hz)
    omega

end Erdos1052PeriodicMultiplier

/-
Elementary path-weight interfaces for the finite periodic certificate.
These inequalities provide no primality or residue certificate themselves.
Taking the minimum preserves an already established special-weight bound.
-/
namespace Erdos1052PeriodicPaths

 theorem coefficient_step_real {x t A B : ℚ} (hx : 2 ≤ x) (ht : 2 ≤ t)
    (hB0 : 0 ≤ B) (hB2 : B ≤ 2) (hA : 1 + B / t ≤ A) :
    (1 + 1 / x) * (1 + B / (t * x - 2)) ≤ 1 + A / (x - 1) := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have hxm : 0 < x - 1 := by linarith
  have htx : 0 < t * x - 2 := by nlinarith
  have ha : 1 + (1 + B / t) / (x - 1) ≤ 1 + A / (x - 1) := by
    exact add_le_add_right (div_le_div_of_nonneg_right hA hxm.le) 1
  apply le_trans ?_ ha
  apply (le_of_sub_nonneg ?_)
  have he : 1 + (1 + B / t) / (x - 1) -
      (1 + 1 / x) * (1 + B / (t * x - 2)) =
      (t * (t * x - 2) + B * (t - 2 * x)) / (t * x * (x - 1) * (t * x - 2)) := by
    field_simp
    ring
  rw [he]
  apply div_nonneg ?_ (by positivity)
  have h1 := mul_nonneg (show 0 ≤ t - 2 by linarith) htx.le
  have h2 := mul_nonneg (show 0 ≤ t - 2 by linarith) hx0.le
  have h3 := mul_nonneg hB0 (show 0 ≤ t - 2 by linarith)
  have h4 := mul_nonneg (show 0 ≤ 2 - B by linarith) (show 0 ≤ 2 * x - 2 by linarith)
  nlinarith

 theorem coefficient_step {c p k : ℕ} {A B : ℚ} (hc : 2 ≤ c) (hk : 1 ≤ k)
    (hp : p + 1 = 2 ^ k * c) (hB0 : 0 ≤ B) (hB2 : B ≤ 2)
    (hA : 1 + B / (2 : ℚ) ^ k ≤ A) :
    (1 + 1 / (c : ℚ)) * (1 + B / ((p : ℚ) - 1)) ≤
      1 + A / ((c : ℚ) - 1) := by
  have ht : (2 : ℚ) ≤ 2 ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hk
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have he : (p : ℚ) - 1 = 2 ^ k * (c : ℚ) - 2 := by
    have hh := congrArg (Nat.cast : ℕ → ℚ) hp
    push_cast at hh
    linarith
  rw [he]
  exact coefficient_step_real hcq ht hB0 hB2 hA

 theorem min_weight_step {c p cut : ℕ} {r : ℚ} {base periodic : ℕ → ℚ}
    (hr : 0 ≤ r) (hcut : cut ≤ c → cut ≤ p)
    (hbase : r * base p ≤ base c)
    (hperiodic : cut ≤ c → r * periodic p ≤ periodic c) :
    r * (if cut ≤ p then min (base p) (periodic p) else base p) ≤
      (if cut ≤ c then min (base c) (periodic c) else base c) := by
  by_cases hc : cut ≤ c
  · rw [if_pos hc, if_pos (hcut hc)]
    exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hr).trans hbase)
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hr).trans (hperiodic hc))
  · rw [if_neg hc]
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hr).trans hbase
    · exact hbase

 theorem min_weight_bounds {p cut : ℕ} {base periodic : ℕ → ℚ} {lo hi : ℚ}
    (hbase : lo ≤ base p ∧ base p ≤ hi)
    (hperiodic : cut ≤ p → lo ≤ periodic p ∧ periodic p ≤ hi) :
    lo ≤ (if cut ≤ p then min (base p) (periodic p) else base p) ∧
      (if cut ≤ p then min (base p) (periodic p) else base p) ≤ hi := by
  split_ifs with h
  · exact ⟨le_min hbase.1 (hperiodic h).1, (min_le_left _ _).trans hbase.2⟩
  · exact hbase

end Erdos1052PeriodicPaths

namespace Erdos1052PeriodicPaths

theorem scaled_weight_bounds {s C p : ℕ} (hs : 0 < s) (hC : s ≤ C ∧ C ≤ 2*s)
    (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ 1 + ((C : ℚ) / s) / ((p : ℚ) - 1) ∧
    1 + ((C : ℚ) / s) / ((p : ℚ) - 1) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hClo : (1 : ℚ) ≤ (C : ℚ) / s := by
    rw [le_div_iff₀ hsQ]
    simpa only [one_mul] using (show (s : ℚ) ≤ C by exact_mod_cast hC.1)
  have hChi : (C : ℚ) / s ≤ 2 := by
    rw [div_le_iff₀ hsQ]
    exact_mod_cast hC.2
  constructor
  · apply add_le_add_right
    apply le_trans (one_div_le_one_div_of_le hp1 (by linarith : (p : ℚ)-1 ≤ p))
    exact div_le_div_of_nonneg_right hClo hp1.le
  · have hi := div_le_div_of_nonneg_right hChi hp1.le
    have he : ((p : ℚ) + 1) / ((p : ℚ) - 1) = 1 + 2 / ((p : ℚ) - 1) := by
      field_simp
      ring
    rw [he]
    linarith

theorem scaled_weight_step {s C D c p b : ℕ} (hs : 0 < s) (hc : 2 ≤ c) (hb : 2 ≤ b)
    (hp : p + 1 = b*c) (hD : D ≤ 2*s) (hstep : b*s+D ≤ b*C) :
    (1 + 1 / (c : ℚ)) * (1 + ((D : ℚ) / s) / ((p : ℚ) - 1)) ≤
      1 + ((C : ℚ) / s) / ((c : ℚ) - 1) := by
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have hbQ : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hcQ : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpQ : (p : ℚ) - 1 = b*(c : ℚ)-2 := by
    have hh := congrArg (Nat.cast : ℕ → ℚ) hp
    push_cast at hh
    linarith
  have hD2 : (D : ℚ)/s ≤ 2 := by
    rw [div_le_iff₀ hsQ]
    exact_mod_cast hD
  have hstepQ : 1 + ((D : ℚ)/s)/(b : ℚ) ≤ (C : ℚ)/s := by
    have hh : (b : ℚ)*s+D ≤ b*(C : ℚ) := by exact_mod_cast hstep
    have hb0 : (0 : ℚ) < b := by linarith
    apply (le_of_sub_nonneg ?_)
    have he : (C : ℚ)/s - (1 + ((D : ℚ)/s)/(b : ℚ)) =
        ((b : ℚ)*C-b*s-D)/(s*b) := by field_simp; ring
    rw [he]
    exact div_nonneg (by linarith) (by positivity)
  rw [hpQ]
  exact coefficient_step_real hcQ hbQ (by positivity) hD2 hstepQ

end Erdos1052PeriodicPaths

/-
The finite period105 Bellman certificate is converted here to actual
least-child prime paths. Unique suppliers of3,5,7 and the kernel floor are
explicit inputs. The recurrence is attributed to @AlfredMelson's notes
229823/229827; only the weakened finite-residue certificate is used.
-/
namespace Erdos1052PeriodicPaths
open PeriodicPrimeCoefficient Erdos1052PeriodicMultiplier

def periodicWeight (p : ℕ) : ℚ :=
  1 + ((coefficient 3 (p % period) : ℚ) / scale) / ((p : ℚ) - 1)

theorem periodicWeight_bounds (p : ℕ) (hp : 2048 ≤ p) :
    1 + 1 / (p : ℚ) ≤ periodicWeight p ∧
      periodicWeight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  exact scaled_weight_bounds (by decide : 0 < scale)
    (coefficient_bounds _ (Nat.mod_lt _ (by decide))) (by omega)

theorem child_residue {p c b : ℕ} (h : p + 1 = b*c) :
    child (c % period) b = p % period := by
  have he : p + 105 = b*c+104 := by omega
  have hm := congrArg (fun x : ℕ => x % 105) he
  have he' : b*(c % period)+period-1 = b*(c % period)+104 := by dsimp [period]
  rw [child, he']
  simpa [period, Nat.add_mod, Nat.mul_mod] using hm.symm

theorem actual_admissible {p : ℕ} (hp : p.Prime) (hlarge : 2048 ≤ p)
    (hthree : 3 ∣ p+1 → p = 5) (hfive : 5 ∣ p+1 → p = 19)
    (hseven : 7 ∣ p+1 → p = 223) : admissible (p % period) = true := by
  have hn3 : ¬3 ∣ p := by
    intro h
    have hh := (Nat.dvd_prime hp).mp h
    omega
  have hs3 : ¬3 ∣ p+1 := by intro h; have := hthree h; omega
  have hmod : p % 3 = 1 := by omega
  obtain ⟨h3,h5,h7,_h11,_h13,hs5,hs7⟩ := large_prime_residues hp (by omega) hmod hfive hseven
  have e3 : (p % period) % 3 = 1 := by dsimp [period]; omega
  have e5 : (p % period) % 5 ≠ 0 := by dsimp [period]; omega
  have e7 : (p % period) % 7 ≠ 0 := by dsimp [period]; omega
  have es5 : (p % period + 1) % 5 ≠ 0 := by dsimp [period]; omega
  have es7 : (p % period + 1) % 7 ≠ 0 := by dsimp [period]; omega
  simp [admissible, e3, e5, e7, es5, es7]

theorem periodicWeight_step {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ker : ∀ z ∈ N, 6828 ≤ z)
    (T3 : ∀ p ∈ P, 3 ∣ p+1 → p = 5)
    (T5 : ∀ p ∈ P, 5 ∣ p+1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223)
    (hp : p ∈ P) (hc : c ∈ P) (hcut : 2048 ≤ c) (hd : c ∣ p+1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p+1 → c ≤ r) :
    (1 + 1 / (c : ℚ)) * periodicWeight p ≤ periodicWeight c := by
  obtain ⟨b, hb⟩ := hd
  have hfactor : p+1 = b*c := by rw [hb]; ring
  have hpodd : Odd p := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have hcodd : Odd c := (hP c hc).1.odd_of_ne_two (hP c hc).2
  have hb2 := successor_multiplier_two_le hpodd hcodd hfactor
  have hpbig : 2048 ≤ p := by nlinarith
  have boundsP := coefficient_bounds (p % period) (Nat.mod_lt _ (by decide))
  have boundsC := coefficient_bounds (c % period) (Nat.mod_lt _ (by decide))
  have branch := successor_multiplier_dichotomy hpodd hcodd hfactor hcut
    (fun z hz => (by decide : 2048 ≤ 6828).trans (ker z hz)) (fun r hr hr2 hrd => by
      by_cases hN : r ∈ N
      · exact Or.inl hN
      · exact Or.inr (hmin r hr hr2 hN hrd))
  apply scaled_weight_step (by decide : 0 < scale) (by omega : 2 ≤ c) hb2 hfactor boundsP.2
  rcases branch with ⟨k,hk,hk',rfl⟩ | hlarge
  · have hadm := actual_admissible (hP p hp).1 hpbig (T3 p hp) (T5 p hp) (T7 p hp)
    have he := child_residue hfactor
    have step := PeriodicPrimeCoefficient.coefficient_step (c % period) k
      (Nat.mod_lt _ (by decide)) hk hk' (by rw [he]; exact hadm)
    simpa only [he] using step
  · have tail := coefficient_tail (c % period) (Nat.mod_lt _ (by decide))
    have hmul := Nat.mul_le_mul_left (b-2048) boundsC.1
    have he : b = 2048+(b-2048) := by omega
    nlinarith [boundsP.2]

end Erdos1052PeriodicPaths

/-
Actual-leaf-cost interface extracted from @drdedge #43421 master_refined.
The original path decomposition, normalized balance and Mersenne tail are
preserved. Instead of the coarse smooth-fiber callback, this version accepts
an explicit sum of the actual terminal path-weight excesses. It is a bridge,
not a proof of a periodic prime-fiber estimate.
-/
namespace Erdos1052PeriodicPaths
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem master_from_leaf_cost {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hleafCost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (β q - 1) ≤ D)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    let L := (P.filter (fun q => g q ∉ P)).filter
      (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1)
    have hLP' : L ⊆ P := fun q hq => hLP q (Finset.mem_filter.mp hq).1
    have non : ∀ q ∈ L, (0 : ℚ) ≤ β q - 1 := by
      intro q hq
      have hh := (hB q (hLP' hq)).1
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith
    have product := one_sub_sum_mul_prod_le L (fun q => β q - 1) non
    simp only [add_sub_cancel] at product
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, β q :=
      Finset.prod_nonneg fun q hq => (hβpos q (hLP' hq)).le
    have sigma : ∑ q ∈ L, (β q - 1) ≤ D := by
      apply hleafCost L hLP'
      intro q hq
      obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
      have hqP := hP q (hLP q hqL)
      have h2 : 2 ∣ q + 1 := by
        rcases hqP.1.eq_two_or_odd with h | h
        · exact absurd h hqP.2
        · omega
      have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
        have := T3 q (hLP q hqL) h3
        have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
        have := hNb 3 h3N
        omega
      have hq3 : ¬ 3 ∣ q := fun h3 => by
        have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
        apply hne
        subst hq3'
        have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
        have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
          Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
        have hle := Nat.le_of_dvd (by norm_num) hd
        generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
        interval_cases d <;> omega
      exact ⟨by omega, hne, hleaf q hqL⟩
    change (∏ q ∈ L, β q) ≤ 1 / (1 - D)
    rw [le_div_iff₀ (by linarith)]
    have cmp : 1 - D ≤ 1 - ∑ q ∈ L, (β q - 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right cmp hprod0]
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

end Erdos1052PeriodicPaths

/-
Minimum-splice interface: preserve the established special path weights while
using a stronger periodic weight on primes at least2048. All actual leaf costs
are delegated explicitly; this file contains no finite residue computation.
-/
namespace Erdos1052PeriodicPaths
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem master_with_periodic_cut {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (periodic_step : ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * periodic p ≤ periodic c)
    (hleafCost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (periodic q - 1) ≤ D)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  let γ : ℕ → ℚ := fun p => if 2048 ≤ p then min (β p) (periodic p) else β p
  have gle (p : ℕ) : γ p ≤ β p := by
    dsimp [γ]
    split_ifs
    · exact min_le_left _ _
    · rfl
  have gge (p : ℕ) (hb : 1 ≤ β p) : 1 ≤ γ p := by
    dsimp [γ]
    split_ifs with hp
    · apply le_min hb
      have h := (periodic_bounds p hp).1
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
    · exact hb
  have gb : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    exact min_weight_bounds (hB p hp) (periodic_bounds p)
  have gs : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * γ p ≤ γ c := by
    intro p hp c hc hd hmin
    apply min_weight_step (by positivity) ?_ (h4 p hp c hc hd hmin)
      (fun hcut => periodic_step p hp c hc hcut hd hmin)
    intro hcut
    have hh := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    omega
  have gcost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (γ q - 1) ≤ D := by
    intro L hLP hL
    apply le_trans (Finset.sum_le_sum ?_) (hleafCost L hLP hL)
    intro q hq
    have hq0 : q + 1 ≠ 0 := by omega
    let u := (q + 1) / 2 ^ (q + 1).factorization 2
    have hu0 : u ≠ 0 := (Nat.ordCompl_pos 2 hq0).ne'
    have hu1 : u ≠ 1 := (hL q hq).2.1
    have huodd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hq0
    have hr : u.minFac.Prime := Nat.minFac_prime hu1
    have hd : u.minFac ∣ q + 1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd (q + 1) 2)
    have hr2 : u.minFac ≠ 2 := fun h => huodd (h ▸ Nat.minFac_dvd u)
    have hrN := (hL q hq).2.2 u.minFac hr hr2 hd
    have hge := hNb u.minFac hrN
    have hle := Nat.le_of_dvd (by omega : 0 < q + 1) hd
    have hcut : 2048 ≤ q := by omega
    dsimp [γ]
    rw [if_pos hcut]
    exact sub_le_sub_right (min_le_right _ _) 1
  have g1 : 1 ≤ γ 3 ∧ 1 ≤ γ 7 ∧ 1 ≤ γ 31 ∧ 1 ≤ γ 127 :=
    ⟨gge 3 h1.1, gge 7 h1.2.1, gge 31 h1.2.2.1, gge 127 h1.2.2.2⟩
  have g8 := gge 8191 h8
  have g17 := gge 131071 h17
  have g19 := gge 524287 h19
  have g3n : (0 : ℚ) ≤ γ 3 := by linarith [g1.1]
  have g7n : (0 : ℚ) ≤ γ 7 := by linarith [g1.2.1]
  have g31n : (0 : ℚ) ≤ γ 31 := by linarith [g1.2.2.1]
  have g127n : (0 : ℚ) ≤ γ 127 := by linarith [g1.2.2.2]
  have g8n : (0 : ℚ) ≤ γ 8191 := by linarith
  have g17n : (0 : ℚ) ≤ γ 131071 := by linarith
  have g19n : (0 : ℚ) ≤ γ 524287 := by linarith
  have hden : (0 : ℚ) ≤ 1 / (1 - D) := by positivity
  have gfin : 1048577 / 1048576 * (γ 3 * γ 7 * γ 31 * γ 127) *
      (γ 8191 * γ 131071 * γ 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2 := by
    apply lt_of_le_of_lt ?_ hfin
    gcongr <;> exact gle _
  exact master_from_leaf_cost hP hN hK hKr hNb D hD1 E hm T3 γ gb gs gcost g1 g8 g17 g19 gfin

end Erdos1052PeriodicPaths

/-
The actual-prime periodic interface for the6828 kernel floor and183.8ppm node.
The old special weights from @drdedge43421 and the credited C19 refinement
are spliced with an independently supplied periodic path weight above2048.
No smooth-sum premise is silently strengthened: bounds, path inequality and
actual terminal excess sum for the periodic weight are all explicit inputs.
-/

namespace Erdos1052HighCardinality
open KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

set_option maxHeartbeats 2000000 in
theorem obstruct_periodic_6828 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (ker : ∀ r ∈ N, 6828 ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ 919/5000000)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (periodic_step : ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (periodic q - 1) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (_m3 : 3 ∈ P) (_m5 : 5 ∈ P) (_m7 : 7 ∈ P) (_m19 : 19 ∈ P) (_m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ 6828 := by omega
  have lim : 6828 ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine Erdos1052PeriodicPaths.master_with_periodic_cut hP hN hK hKr hNb rate rate_lt E hm T3 β hB ?_
    periodic periodic_bounds periodic_step periodic_cost ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*6828-1) (by omega) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have hge := Erdos1052CardEleven.supplier131071 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · have hh := ker r hrN; omega
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    rw [bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127]
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := b131071
    have _m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,_m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end Erdos1052HighCardinality

/-
# Reciprocal mass of the composite smooth parts of terminal primes

The reciprocal sum over a finite set of smooth integers other than one
is bounded by the registered Euler product, with the contribution of
one removed. For a composite integer, removing its least prime factor
leaves another nontrivial smooth integer. The pair determines the original
integer, so the composite contribution is bounded by the product of
these two reciprocal sums. This sharpens the geometric-series charge
in @AlfredMelson's note #229823 and uses the project's smooth_recip lemma.
-/
namespace Erdos1052SmoothParts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def eulerMass (N : Finset ℕ) : ℚ := (∏ z ∈ N, (z : ℚ)/(z-1))-1

theorem nontrivial_smooth_recip {N U : Finset ℕ} (pr : ∀ z∈N, z.Prime)
    (good : ∀ u∈U, 2≤u ∧ ∀ r : ℕ, r.Prime → r ∣ u → r∈N) :
    (∑ u∈U, 1/(u:ℚ)) ≤ eulerMass N := by
  have h1 : 1∉U := fun h => by have := (good 1 h).1; omega
  have hs := smooth_recip N pr (insert 1 U) (fun u hu => by
    rcases mem_insert.mp hu with rfl|h
    · exact ⟨one_ne_zero,fun r hr d => (hr.not_dvd_one d).elim⟩
    · exact ⟨(by have := (good u h).1; omega),
        (good u h).2⟩)
  rw [sum_insert h1] at hs
  simp only [Nat.cast_one,div_one] at hs
  unfold eulerMass
  linarith only [hs]

theorem composite_smooth_recip {N U : Finset ℕ} (pr : ∀ z∈N, z.Prime)
    (good : ∀ u∈U, 2≤u ∧ ¬u.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ u → r∈N) :
    (∑ u∈U, 1/(u:ℚ)) ≤ (∑ z∈N, 1/(z:ℚ))*eulerMass N := by
  classical
  let peel (u : ℕ) := u/u.minFac
  let Q := U.image peel
  let pair (u : ℕ) := (u.minFac,peel u)
  have rebuild (u : ℕ) : u.minFac*peel u = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have inj : Function.Injective pair := by
    intro u v h
    have e := congrArg (fun t : ℕ×ℕ => t.1*t.2) h
    simpa only [pair,rebuild] using e
  have triv (v : ℕ) (hv : v∈Q) : 2≤v ∧ ∀ r : ℕ, r.Prime → r ∣ v → r∈N := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨hu2,notprime,sm⟩ := good u hu
    have hp := Nat.minFac_prime (by omega : u≠1)
    have factor := rebuild u
    have hn0 : peel u ≠ 0 := by
      intro eq
      rw [eq,mul_zero] at factor
      omega
    have hn1 : peel u ≠ 1 := by
      intro eq
      rw [eq,mul_one] at factor
      exact notprime (factor ▸ hp)
    exact ⟨by omega,fun r hpr dvd => sm r hpr (dvd.trans (show peel u ∣ u from ⟨u.minFac,by simpa only [mul_comm] using factor.symm⟩))⟩
  have pairs : U.image pair ⊆ N ×ˢ Q := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    have h := good u hu
    exact mem_product.mpr ⟨h.2.2 _ (Nat.minFac_prime (by omega : u≠1)) (Nat.minFac_dvd u),
      mem_image_of_mem _ hu⟩
  let f (t : ℕ×ℕ) : ℚ := (1/(t.1:ℚ))*(1/(t.2:ℚ))
  have calc_f (u : ℕ) : f (pair u) = 1/(u:ℚ) := by
    dsimp only [f,pair]
    rw [one_div_mul_one_div,←Nat.cast_mul,rebuild]
  calc
    (∑ u∈U,1/(u:ℚ)) = ∑ t∈U.image pair,f t := by
      rw [sum_image (fun _ _ _ _ h => inj h)]
      exact sum_congr rfl (fun u _ => (calc_f u).symm)
    _ ≤ ∑ t∈N ×ˢ Q,f t := sum_le_sum_of_subset_of_nonneg pairs (fun x _ _ => by dsimp [f]; positivity)
    _ = (∑ z∈N,1/(z:ℚ))*(∑ v∈Q,1/(v:ℚ)) := by
      rw [sum_product, sum_mul]
      apply sum_congr rfl
      intro z _
      exact (mul_sum Q (fun v : ℕ => 1/(v:ℚ)) (1/(z:ℚ))).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (nontrivial_smooth_recip pr triv)
      (sum_nonneg (fun _ _ => by positivity))

end Erdos1052SmoothParts

/-
# Adding prime and composite contributions to the leaf budget

Group actual terminal primes by their odd parts. An independently supplied
estimate for each prime part and for each composite part gives a uniform
bound using the ordinary and composite smooth reciprocal inequalities.
-/
namespace Erdos1052SmoothParts
open Finset

theorem aggregate_parts {N U : Finset ℕ} {a b : ℚ} (f : ℕ → ℚ)
    (pr : ∀ z∈N, z.Prime) (good : ∀ u∈U, 2≤u ∧ ∀ r : ℕ, r.Prime → r∣u → r∈N)
    (ha : 0≤a) (hb : 0≤b)
    (pf : ∀ u∈U, u.Prime → f u ≤ a*(1/(u:ℚ)))
    (cf : ∀ u∈U, ¬u.Prime → f u ≤ b*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ a*eulerMass N + b*(eulerMass N)^2 := by
  classical
  let P := U.filter Nat.Prime
  let C := U.filter (fun u => ¬u.Prime)
  have pn : P⊆N := fun u hu => by
    obtain ⟨inside,prime⟩ := mem_filter.mp hu
    exact (good u inside).2 u prime dvd_rfl
  have posN : 0 ≤ ∑ z∈N,1/(z:ℚ) := sum_nonneg (fun _ _ => by positivity)
  have nr : (∑ z∈N,1/(z:ℚ)) ≤ eulerMass N :=
    nontrivial_smooth_recip pr (fun u hu => ⟨(pr u hu).two_le,fun r hr h => by
      rwa [(Nat.prime_dvd_prime_iff_eq hr (pr u hu)).mp h]⟩)
  have pa : (∑ u∈P,1/(u:ℚ)) ≤ eulerMass N :=
    (sum_le_sum_of_subset_of_nonneg pn (fun _ _ _ => by positivity)).trans nr
  have ca : (∑ u∈C,1/(u:ℚ)) ≤ (eulerMass N)^2 := by
    have h := composite_smooth_recip (N:=N) (U:=C) pr (fun u hu => by
      obtain ⟨inside,notprime⟩ := mem_filter.mp hu
      exact ⟨(good u inside).1,notprime,(good u inside).2⟩)
    exact h.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right nr (posN.trans nr))
  have pbound : (∑ u∈P,f u) ≤ a*eulerMass N := calc
    _ ≤ ∑ u∈P,a*(1/(u:ℚ)) := sum_le_sum (fun u hu => pf u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left pa ha
  have cbound : (∑ u∈C,f u) ≤ b*(eulerMass N)^2 := calc
    _ ≤ ∑ u∈C,b*(1/(u:ℚ)) := sum_le_sum (fun u hu => cf u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left ca hb
  rw [←sum_filter_add_sum_filter_not U Nat.Prime f]
  exact add_le_add pbound cbound

theorem ten_cost {N U : Finset ℕ} (f : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (good : ∀ u∈U, 2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097) (size : 10≤N.card)
    (pf : ∀ u∈U, u.Prime → f u ≤ (313/250)*(6828/6827)*(1/(u:ℚ)))
    (cf : ∀ u∈U, ¬u.Prime → f u ≤ (4/3)*(20484/20480)*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ 919/5000000 := by
  have h := aggregate_parts f pr good (by norm_num) (by norm_num) pf cf
  have eu := KernelRestriction.euler_bound adm fat
  have us : eulerMass N ≤ 4/(2097*13) := by
    apply eu.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have sz : (10:ℚ) ≤ N.card := by exact_mod_cast size
    linarith only [sz]
  have nn : 0 ≤ eulerMass N := by
    simpa using nontrivial_smooth_recip (U:=∅) pr (by simp)
  have sq := pow_le_pow_left₀ nn us 2
  exact h.trans (calc
    _ ≤ (313/250)*(6828/6827)*(4/(2097*13)) + (4/3)*(20484/20480)*(4/(2097*13))^2 :=
      add_le_add (mul_le_mul_of_nonneg_left us (by norm_num)) (mul_le_mul_of_nonneg_left sq (by norm_num))
    _ ≤ _ := by norm_num)

end Erdos1052SmoothParts

/-
# Composite odd-part fibers of the Graham path decomposition

The registered fiber3 bound controls the product at a fixed odd part.
Each path factor is at least one, so the sum of its excesses is bounded
by the excess of the product. This estimate is applied to composite
parts; the periodic prime-part estimate can be supplied independently.
-/
namespace Erdos1052SmoothParts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem excess_sum_le_product (Q : Finset ℕ) (β : ℕ → ℚ)
    (h : ∀ q∈Q,1≤β q) : (∑ q∈Q,(β q-1)) ≤ (∏ q∈Q,β q)-1 := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q Q out ih =>
    have hq := h q (mem_insert_self ..)
    have old (x) (hx : x∈Q) := h x (mem_insert_of_mem hx)
    have bound := ih old
    have acc : (0:ℚ) ≤ ∑ x∈Q,(β x-1) := sum_nonneg (fun x hx => sub_nonneg.mpr (old x hx))
    have mass : 1≤∏ x∈Q,β x := by linarith only [bound,acc]
    have pos := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr mass)
    rw [sum_insert out,prod_insert out]
    linarith only [bound,pos]

theorem composite_fiber {u : ℕ} (lo : 6828≤u) (mod3 : u%3≠0) (Q : Finset ℕ)
    (β : ℕ → ℚ) (bounds : ∀ q∈Q, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (dyadic : ∀ q∈Q, (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) :
    (∑ q∈Q,(β q-1)) ≤ (4/3)*(20484/20480)*(1/(u:ℚ)) := by
  have xs := excess_sum_le_product Q β (fun q h => (bounds q h).1)
  have dom := prod_le_prod (fun q h => (by norm_num : (0:ℚ)≤1).trans (bounds q h).1)
    (fun q h => (bounds q h).2)
  have estimate := fiber3 (by omega : 3≤u) mod3 Q dyadic
  have crude := xw_le (c:=6828) (by decide) lo
  have h : (∑ q∈Q,(β q-1)) ≤ (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) := by
    linarith only [xs,dom,estimate]
  apply h.trans
  norm_num at crude ⊢
  exact crude

end Erdos1052SmoothParts

/- Convert bounds for individual prime odd parts into a budget on the actual terminal primes. -/
namespace Erdos1052SmoothParts
open Finset

def oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

theorem leaf_budget {N L : Finset ℕ} (β : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6828≤z)
    (adm : ∀ z∈N,N.card+3≤z) (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097)
    (size : 10≤N.card) (odd : ∀ q∈L,2∣q+1)
    (bounds : ∀ q∈L, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (terminal : ∀ q∈L,(q+1)%3=2 ∧ oddPart q≠1 ∧
      ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N)
    (primeFiber : ∀ z∈N, ∀ Q⊆L, (∀ q∈Q, oddPart q=z) →
      (∑ q∈Q,(β q-1)) ≤ (313/250)*(6828/6827)*(1/(z:ℚ))) :
    (∑ q∈L,(β q-1)) ≤ 919/5000000 := by
  classical
  let U := L.image oddPart
  let Q (u : ℕ) := L.filter (fun q => oddPart q=u)
  let F (u : ℕ) := ∑ q∈Q u,(β q-1)
  have shape (u : ℕ) (hu : u∈U) : 2≤u ∧ ∀ r : ℕ, r.Prime → r∣u → r∈N := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    have nz := Nat.ordCompl_pos 2 (by omega : q+1≠0)
    change 0<oddPart q at nz
    have ne := (terminal q hq).2.1
    refine ⟨by omega,?_⟩
    intro r rp rd
    have oddpart := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)
    exact (terminal q hq).2.2 r rp (fun h => by subst r; exact oddpart rd)
      (rd.trans (Nat.ordCompl_dvd (q+1) 2))
  have prime (u : ℕ) (hu : u∈U) (hp : u.Prime) :
      F u ≤ (313/250)*(6828/6827)*(1/(u:ℚ)) :=
    primeFiber u ((shape u hu).2 u hp dvd_rfl) (Q u) (filter_subset ..)
      (fun q hq => (mem_filter.mp hq).2)
  have comp (u : ℕ) (hu : u∈U) (_ : ¬u.Prime) :
      F u ≤ (4/3)*(20484/20480)*(1/(u:ℚ)) := by
    have hs := shape u hu
    have rmem := hs.2 _ (Nat.minFac_prime (by omega : u≠1)) (Nat.minFac_dvd u)
    have small := Nat.minFac_le (by omega : 0<u)
    have ulo := (floor _ rmem).trans small
    have mod3 : u%3≠0 := fun hz => by
      have x := floor 3 (hs.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero hz))
      omega
    apply composite_fiber ulo mod3 (Q u) β (fun q hq => bounds q (mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hqL,he⟩ := mem_filter.mp hq
    refine ⟨(terminal q hqL).1,(q+1).factorization 2,
      Nat.prime_two.factorization_pos_of_dvd (by omega) (odd q hqL),?_⟩
    rw [←he]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have total := ten_cost F pr shape adm fat size prime comp
  have sumid := sum_fiberwise_of_maps_to (s:=L) (t:=U) (g:=oddPart)
    (fun q hq => mem_image_of_mem _ hq) (fun q => β q-1)
  exact sumid ▸ total

end Erdos1052SmoothParts

/-
# A finite dyadic estimate for terminal primes with fixed odd part

At a fixed z, a terminal prime is determined by its exponent in q+1=2^k z.
Charge the first K exponents individually. The remaining exponents contribute
at most twice the dyadic tail. All constants are rational.
-/
namespace Erdos1052PrimeFibers
open Finset

theorem dyadic_tail (I : Finset ℕ) {K : ℕ} (late : ∀ k∈I,K<k) :
    (∑ k∈I, (1/2:ℚ)^k) ≤ (1/2:ℚ)^K := by
  have sub : I ⊆ Ico (K+1) (I.sup id + 1) := by
    intro i hi
    exact mem_Ico.mpr ⟨late i hi, Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)⟩
  have sum := sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k)
    sub (fun _ _ _ => by positivity)
  exact sum.trans ((geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℚ)≤1/2)
    (by norm_num : (1/2:ℚ)<1)).trans_eq (by rw [pow_succ]; ring))

theorem clip_denominator {q b z L : ℕ} (lb : 2≤L) (hz : L≤z) (hb : 2≤b)
    (eq : q+1=b*z) :
    1/((q:ℚ)-1) ≤ ((L:ℚ)/(L-1))*(1/(z:ℚ))*(1/(b:ℚ)) := by
  have two : 2*L ≤ b*z := Nat.mul_le_mul hb hz
  have qlo : 1<q := by omega
  have qz : (q:ℚ)+1 = (b:ℚ)*z := by exact_mod_cast eq
  have twoq : 2*(L:ℚ) ≤ (b:ℚ)*z := by exact_mod_cast two
  have ql : (1:ℚ)<q := by exact_mod_cast qlo
  have ll : (2:ℚ)≤L := by exact_mod_cast lb
  have zl : (L:ℚ)≤z := by exact_mod_cast hz
  have bl : (2:ℚ)≤b := by exact_mod_cast hb
  have Lpos : 0 < (L:ℚ)-1 := by linarith
  have zpos : 0 < (z:ℚ) := by linarith
  have bpos : 0 < (b:ℚ) := by linarith
  rw [show (L:ℚ)/(L-1)*(1/(z:ℚ))*(1/(b:ℚ)) = (L:ℚ)/(((L:ℚ)-1)*((b:ℚ)*z)) by field_simp]
  rw [div_le_div_iff₀ (by linarith only [ql]) (by positivity)]
  rw [←qz] at twoq ⊢
  nlinarith only [twoq]

theorem weighted_fiber {K L z : ℕ} (lb : 2≤L) (hz : L≤z) (Q : Finset ℕ)
    (k : ℕ → ℕ) (f fee : ℕ → ℚ) (fee0 : ∀ j, 0≤fee j)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (early : ∀ q∈Q, k q≤K → f q ≤ (L:ℚ)/(L-1)*(1/(z:ℚ))*fee (k q))
    (late : ∀ q∈Q, K<k q → f q ≤ 2/((q:ℚ)-1)) :
    (∑ q∈Q,f q) ≤ (L:ℚ)/(L-1)*(1/(z:ℚ))*((∑ j∈Icc 1 K, fee j)+2*(1/2:ℚ)^K) := by
  classical
  let c : ℚ := (L:ℚ)/(L-1)*(1/(z:ℚ))
  have ll : (2:ℚ)≤L := by exact_mod_cast lb
  have Lpos : 0 < (L:ℚ)-1 := by linarith
  have c0 : 0≤c := by dsimp [c]; positivity
  let E := Q.filter (fun q => k q≤K)
  let T := Q.filter (fun q => ¬k q≤K)
  have injQ : Set.InjOn k (Q : Set ℕ) := by
    intro x hx y hy eq
    have lhs := (shape x hx).2
    have rhs := (shape y hy).2
    rw [eq] at lhs
    omega
  have early_sub : E.image k ⊆ Icc 1 K := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨(shape q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  have a : (∑ q∈E,f q) ≤ c*∑ j∈Icc 1 K,fee j := calc
    _ ≤ ∑ q∈E,c*fee (k q) := sum_le_sum (fun q hq => early q (mem_filter.mp hq).1 (mem_filter.mp hq).2)
    _ = c*∑ j∈E.image k,fee j := by
      rw [mul_sum,sum_image (fun x hx y hy eq => injQ (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg early_sub (fun j _ _ => fee0 j)) c0
  have late_bound (q : ℕ) (hq : q∈T) : f q ≤ (c*2)*(1/2:ℚ)^(k q) := by
    obtain ⟨hQ,hk⟩ := mem_filter.mp hq
    obtain ⟨lo,eq⟩ := shape q hQ
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    have clip := mul_le_mul_of_nonneg_left (clip_denominator lb hz hb eq) (by norm_num : (0:ℚ)≤2)
    have bud := late q hQ (by omega)
    rw [Nat.cast_pow,Nat.cast_ofNat] at clip
    dsimp only [c]
    rw [div_pow,one_pow]
    calc
      _ ≤ 2/((q:ℚ)-1) := bud
      _ = 2*(1/((q:ℚ)-1)) := by ring
      _ ≤ _ := clip
      _ = _ := by ring
  have after (j) (hj : j∈T.image k) : K<j := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact Nat.lt_of_not_ge (mem_filter.mp hq).2
  have b : (∑ q∈T,f q) ≤ (c*2)*(1/2:ℚ)^K := calc
    _ ≤ ∑ q∈T,(c*2)*(1/2:ℚ)^(k q) := sum_le_sum late_bound
    _ = (c*2)*∑ j∈T.image k,(1/2:ℚ)^j := by
      rw [mul_sum,sum_image (fun x hx y hy eq => injQ (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (dyadic_tail _ after) (by positivity)
  rw [← sum_filter_add_sum_filter_not Q (fun q => k q≤K) f]
  change (∑ q∈E,f q)+(∑ q∈T,f q) ≤ c*_
  linarith only [a,b]

end Erdos1052PrimeFibers

/- Relate actual prime fibers to the terminal prices in the periodic certificate. -/
namespace Erdos1052PrimeFibers
open Finset PeriodicPrimeCoefficient

theorem child_residue {q b z : ℕ} (h : q+1=b*z) :
    child (z%period) b=q%period := by
  unfold child
  rw [show b*(z%period)+period-1=b*(z%period)+(period-1) by dsimp [period]]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [←Nat.mul_mod, ←Nat.add_mod]
  have eq : b*z+(period-1)=q+period := by dsimp [period]; omega
  rw [eq,Nat.add_mod_right]

theorem ceil_cover (a b : ℕ) (hb : 0<b) : a ≤ ceilDiv a b * b := by
  have rem := Nat.mod_lt (a+b-1) hb
  have eq := Nat.div_add_mod (a+b-1) b
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

theorem ratio_credit {q b z L : ℕ} (lb : 2≤L) (hz : L≤z) (hb : 2≤b)
    (eq : q+1=b*z) {C H f : ℚ} (cn : 0≤C) (cap : f≤C/((q:ℚ)-1)) (cover : C/(b:ℚ)≤H) :
    f≤ (L:ℚ)/(L-1)*(1/(z:ℚ))*H := by
  have ll : (2:ℚ)≤L := by exact_mod_cast lb
  have pos : 0<(L:ℚ)-1 := by linarith
  have den := mul_le_mul_of_nonneg_left (clip_denominator lb hz hb eq) cn
  calc
    _ ≤ C/((q:ℚ)-1) := cap
    _ = C*(1/((q:ℚ)-1)) := by ring
    _ ≤ _ := den
    _ = (L:ℚ)/(L-1)*(1/(z:ℚ))*(C/b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cover (by positivity)

theorem actual_admissible {q : ℕ} (hp : q.Prime) (lo : 223<q) (mod3 : (q+1)%3=2)
    (five : 5∣q+1 → q=19) (seven : 7∣q+1 → q=223) :
    admissible (q%period)=true := by
  have nondiv (d : ℕ) (hd : 1<d) (hl : d<q) : q%d≠0 := fun h => by
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h5 := nondiv 5 (by decide) (by omega)
  have h7 := nondiv 7 (by decide) (by omega)
  have p5 : (q+1)%5≠0 := fun h => by have := five (Nat.dvd_of_mod_eq_zero h); omega
  have p7 : (q+1)%7≠0 := fun h => by have := seven (Nat.dvd_of_mod_eq_zero h); omega
  simp only [admissible, period, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  omega

end Erdos1052PrimeFibers

namespace Erdos1052PrimeFibers
open Finset PeriodicPrimeCoefficient

theorem root_credit (r : ℕ) (hr : r<period) (hc : Nat.Coprime r period) :
    (∑ j∈Icc 1 12, ((fee r j:ℕ):ℚ)/scale)+2*(1/2:ℚ)^12 ≤ 313/250 := by
  have bound := root_price_bound r hr hc
  change 250*((∑ j∈Icc 1 12,fee r j)+2048) ≤ 313*4194304 at bound
  have rat : 250*((∑ j∈Icc 1 12,((fee r j:ℕ):ℚ))+2048) ≤ 313*4194304 := by exact_mod_cast bound
  rw [←sum_div]
  unfold scale
  norm_num at rat ⊢
  linarith only [rat]

theorem residue_coprime {z : ℕ} (hp : z.Prime) (hz : 6828≤z) :
    Nat.Coprime (z%period) period := by
  have h : Nat.Coprime z period := hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0<period) d
    dsimp [period] at this
    omega)
  change Nat.gcd (z%period) period=1
  rw [←Nat.gcd_rec, Nat.gcd_comm]
  exact h

theorem periodic_prime_fiber {z : ℕ} (hp : z.Prime) (hz : 6828≤z)
    (Q : Finset ℕ) (k : ℕ → ℕ) (β : ℕ → ℚ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (elig : ∀ q∈Q,admissible (q%period)=true)
    (weight : ∀ q∈Q,β q-1≤((coefficient 3 (q%period):ℕ):ℚ)/scale/((q:ℚ)-1))
    (fallback : ∀ q∈Q,β q-1≤2/((q:ℚ)-1)) :
    (∑ q∈Q,(β q-1)) ≤ (313/250)*(6828/6827)*(1/(z:ℚ)) := by
  let r := z%period
  let H (j : ℕ) : ℚ := ((fee r j:ℕ):ℚ)/scale
  have early (q : ℕ) (hq : q∈Q) (_ : k q≤12) :
      β q-1 ≤ (6828:ℚ)/(6828-1)*(1/(z:ℚ))*H (k q) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    have cr : child r (2^(k q))=q%period := child_residue eq
    have ef : fee r (k q)=ceilDiv (coefficient 3 (q%period)) (2^(k q)) := by
      simp only [fee,cr,elig q hq,if_true]
    apply ratio_credit (L:=6828) (by decide) hz hb eq (by positivity) (weight q hq)
    have h := ceil_cover (coefficient 3 (q%period)) (2^(k q)) (by positivity)
    have rat : ((coefficient 3 (q%period):ℕ):ℚ) ≤
        (((ceilDiv (coefficient 3 (q%period)) (2^(k q))):ℕ):ℚ)*((2^(k q):ℕ):ℚ) := by exact_mod_cast h
    dsimp only [H]
    rw [ef]
    have pos : (0:ℚ)<((2^(k q):ℕ):ℚ) := by positivity
    rw [div_le_iff₀ pos]
    dsimp only [scale]
    push_cast
    push_cast at rat
    linarith only [rat]
  have b := weighted_fiber (K:=12) (L:=6828) (by decide) hz Q k (fun q => β q-1) H
    (fun j => by dsimp [H]; positivity) shape early (fun q hq _ => fallback q hq)
  have rc := root_credit r (Nat.mod_lt _ (by decide)) (residue_coprime hp hz)
  change (∑ j∈Icc 1 12,H j)+2*(1/2:ℚ)^12≤313/250 at rc
  have step := mul_le_mul_of_nonneg_left rc (by positivity : 0≤(6828:ℚ)/(6828-1)*(1/(z:ℚ)))
  exact b.trans (step.trans_eq (by ring))

end Erdos1052PrimeFibers

/- Terminal costs for the ten-prime obstruction from the actual kernel and leaf data. -/
namespace Erdos1052SmoothParts
open Finset Erdos1052PeriodicPaths PeriodicPrimeCoefficient

theorem ten_periodic_leaf_budget {N L : Finset ℕ}
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6828≤z) (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097) (size : 10≤N.card)
    (leafPr : ∀ q∈L,q.Prime ∧ q≠2)
    (five : ∀ q∈L,5∣q+1 → q=19) (seven : ∀ q∈L,7∣q+1 → q=223)
    (term : ∀ q∈L,(q+1)%3=2 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
      ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈N) :
    (∑ q∈L,(periodicWeight q-1)) ≤ 919/5000000 := by
  have even (q) (hq : q∈L) : 2∣q+1 := even_iff_two_dvd.mp (((leafPr q hq).1.odd_of_ne_two (leafPr q hq).2).add_one)
  have qlo (q) (hq : q∈L) : 2048≤q := by
    let u := oddPart q
    have ne : u≠1 := (term q hq).2.1
    have rp := Nat.minFac_prime ne
    have not2 := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)
    change ¬2∣u at not2
    have r2 : u.minFac≠2 := fun e => not2 (e ▸ Nat.minFac_dvd u)
    have d : u.minFac∣q+1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd (q+1) 2)
    have l := floor _ ((term q hq).2.2 _ rp r2 d)
    have uple := Nat.le_of_dvd (by omega : 0<q+1) d
    omega
  apply leaf_budget periodicWeight pr floor adm fat size even _ term
  · intro z hz Q hQ he
    apply Erdos1052PrimeFibers.periodic_prime_fiber (pr z hz) (floor z hz) Q (fun q => (q+1).factorization 2)
    · intro q hq
      refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (even q (hQ hq)),?_⟩
      rw [←he q hq]
      exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
    · intro q hq
      have l := qlo q (hQ hq)
      exact Erdos1052PrimeFibers.actual_admissible (leafPr q (hQ hq)).1 (by omega)
        (term q (hQ hq)).1 (five q (hQ hq)) (seven q (hQ hq))
    · intro q _
      dsimp only [periodicWeight]
      linarith
    · intro q hq
      have l := qlo q (hQ hq)
      have h := (periodicWeight_bounds q l).2
      have lo : (2:ℚ)≤q := by exact_mod_cast (show 2≤q by omega)
      have d : (q:ℚ)-1≠0 := by linarith
      have eq : ((q:ℚ)+1)/(q-1)-1=2/(q-1) := by field_simp; ring
      exact (sub_le_sub_right h 1).trans_eq eq
  · intro q hq
    have bounds := periodicWeight_bounds q (qlo q hq)
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans bounds.1,bounds.2⟩

end Erdos1052SmoothParts

/-
The empty-discount estimate of @drdedge #43421 forces 7927 to be simple at
cardinality eight or above. Consequently the cardinality-ten and simple
prime chain results apply before assuming simplicity of 7927. This
narrows the analytic hypothesis in @AlfredMelson #48008 to three sizes
in its single 7927,8191,16381-simple branch.
-/
namespace Erdos1052HighCardinality
open Finset KernelRestriction

theorem simple7927 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (hcard : 8≤S.card) : 7927 ∣ n ∧ ¬7927^2 ∣ n := by
  by_contra absent
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1,hadm1 z hz⟩
  have ker (r : ℕ) (hr : r ∈ S) : 2622 ≤ r := by
    have w := kernel_min_card hNS hadm2 r hr
    clear * - w hcard
    omega
  have lo := necessary (B := ∅) (L := 2622) h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm
    h223 h991 h1783 ha ((by decide : 2≤8).trans hcard) (Or.inl rfl) ker (empty_subset _) (by simp)
  have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
  have endrate : (4:ℚ)/(2097*((S.card:ℚ)+3)) ≤ 4/(2097*11) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have x : (8:ℚ) ≤ S.card := by exact_mod_cast hcard
    linarith only [x]
  have upper := mul_le_mul_of_nonneg_left (eu.trans endrate) (by norm_num : (0:ℚ)≤4/3*(7866/7862))
  clear * - lo upper absent
  simp only [sum_empty,sub_zero,if_neg absent] at lo
  split_ifs at lo <;> norm_num at lo upper <;> linarith only [lo,upper]

theorem thick_card_ten {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    : S.card ≤ 10 := by
  by_cases ge : 8 ≤ S.card
  · exact card_le_ten h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha (simple7927 h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha ge)
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge ge)).trans (by decide : 8≤10)
end Erdos1052HighCardinality

/-
Physical cardinality-ten adapter for the exact H1 context in @AlfredMelson's
merged #48008. The normalized support construction and supplier facts use
registered setup7/facts; the kernel floor and fat estimates use @drdedge's
#43421. The local 7927 simplicity argument is the reviewed GeneralThickBranch
argument. The periodic path inequality and terminal budget remain explicit
callbacks. This file alone does not exclude cardinality ten unconditionally.
-/

namespace Erdos1052HighCardinality
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem card_ten_impossible_of_periodic {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 10)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (periodic_step : ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ z ∈ S, 6828 ≤ z) →
      (∀ p ∈ P, 3 ∣ p+1 → p = 5) →
      (∀ p ∈ P, 5 ∣ p+1 → p = 19) →
      (∀ p ∈ P, 7 ∣ p+1 → p = 223) →
      ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → c ≤ r) →
      (1 + 1/(c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost :
      (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z) →
      (∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card)) ≤ 2101/2097 →
      10 ≤ S.card →
      ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ L, 5 ∣ q+1 → q = 19) →
      (∀ q ∈ L, 7 ∣ q+1 → q = 223) →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ 919/5000000) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have ker (z : ℕ) (hz : z ∈ S) : 6828 ≤ z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - hcard floor
    omega
  have simple := simple7927 h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha (by clear * - hcard; omega)
  have m7927 : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp
      223 m223 hd (by norm_num)
  have cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ (919:ℚ)/5000000 := by
    intro L hLP hterm
    exact periodic_cost hNS hadm2 (by rw [hcard]) L
      (fun q hq => hP q (hLP hq))
      (fun q hq => T5 q (hLP hq)) (fun q hq => T7 q (hLP hq)) hterm
  exact obstruct_periodic_6828 hP hNS hK hKr hKK1 hNb ker raw
    (919/5000000) (by norm_num) le_rfl periodic periodic_bounds
    (periodic_step P hP ker T3 T5 T7) cost E
    ((by decide : 20 ≤ 48).trans ha) T3 T5 hs m3 m5 m7 m19 m31
    m223 m991 m1783 m7927 ((hmem _).mp m7927).2.2.2 n607

end Erdos1052HighCardinality

namespace Erdos1052HighCardinality
open Finset KernelRestriction Erdos1052PeriodicPaths Erdos1052SmoothParts

/-- Under the analytic physical hypotheses in #48008 H1, at most nine odd
primes have exponent at least two. -/
theorem thick_card_nine {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) : S.card ≤ 9 := by
  have atMost := thick_card_ten h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha
  by_contra excess
  have ten : S.card = 10 := by clear * - atMost excess; omega
  apply card_ten_impossible_of_periodic h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha ten periodicWeight periodicWeight_bounds
  · intro P hP ker T3 T5 T7 p hp c hc cut dv least
    exact periodicWeight_step hP ker T3 T5 T7 hp hc cut dv least
  · intro hN fat size L hL T5 T7 terminals
    have lo (z) (hz : z∈S) : 6828≤z := by
      have bound := kernel_min_card hN fat z hz
      clear * - bound ten
      omega
    exact ten_periodic_leaf_budget (fun z hz => (hN z hz).1) lo (fun z hz => (hN z hz).2.2)
      fat size hL T5 T7 terminals

end Erdos1052HighCardinality
