import CardinalityNine
import ReservedRoot

/-!
# The cardinality-eight bound in the analytic branch of Erdős 1052

The hypotheses are the physical assumptions of @AlfredMelson's registered
#48008 H1. The proof rules out nine repeated odd primes. It uses the
cardinality-nine proof and the reserved-root lemma published together at
addd55f6de5457bec8bd0ed63a8ffc74c1b5b5fe. It leaves the case of eight.

The path recurrence is adapted from @AlfredMelson's desk notes #229823,
#229827 and #229841. The path decomposition and the small-Mersenne refinements
use work by @sanchan (#24494) and @drdedge (#43421). Here the exceptional
classes are checked by division by primes up to 499. The finite calculation,
its interpretation on actual prime paths and the terminal-cost budget are
included below.
-/

/-
Small dyadic-composite supplier refinements for the cardinality-nine branch.
The odd-factor split and earlier supplier bounds are credited to @sanchan's
C11/C19 work and @drdedge43421. Finite candidates follow the same mechanism
as @AlfredMelson's written coefficient certificate; no new primality oracle
or huge-prime certification is used here.
-/
namespace Erdos1052CardNine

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

theorem supplier_floor {p c L R K : ℕ} (hc4 : 4 ≤ c) (hc : Nat.Coprime 2 c)
    (hp : p.Prime) (hd : c ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → L ≤ r)
    (hmixed : R < 2*c*L) (hpower : R ≤ 2*c*2^K-1)
    (hbad : ∀ e : ℕ, e<K → ¬(2*c*2^e-1).Prime) : R ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have bound := Nat.le_of_dvd (by decide : 0<2+1) hd
    omega
  obtain ⟨e,m,hmo,hj⟩ := split_odd hp hp2 hc hd
  have he0 : 1 ≤ 2^e := Nat.one_le_two_pow
  by_cases hm1 : m=1
  · subst m
    rw [mul_one] at hj
    have he : e<K := by
      by_contra hn
      have pp := Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_right (by decide : 0<2) (show K≤e by omega))
      omega
    have peq : p=2*c*2^e-1 := by omega
    exact hbad e he (peq ▸ hp)
  · obtain ⟨r,k,hr,hr2,rfl,hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p+1 := ⟨2*c*2^e*k,by rw [hj];ring⟩
    have small := hgap r hr hr2 hrp
    have h1 : L ≤ 2^e*(r*k) := small.trans
      ((Nat.le_mul_of_pos_right r hk).trans (Nat.le_mul_of_pos_left _ he0))
    have bound := Nat.mul_le_mul_left (2*c) h1
    rw [←hj] at bound
    omega

theorem supplier7927 {p : ℕ} (hp : p.Prime) (hd : 7927 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 6302 ≤ r) : 99911907 ≤ p := by
  apply supplier_floor (c:=7927) (L:=6302) (K:=13) (by decide) (by decide) hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 83 ∣ 15853) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 31707) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 63415) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 126831) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 253663) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 507327) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1014655) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2029311) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 1367 ∣ 4058623) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8117247) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 16234495) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 32468991) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 64937983) (by decide) (by decide)

theorem supplier16381 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 6302 ≤ r) : 33548287 ≤ p := by
  apply supplier_floor (c:=16381) (L:=6302) (K:=10) (by decide) (by decide) hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 181 ∣ 32761) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 65523) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 131047) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 262095) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 524191) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048383) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 233 ∣ 2096767) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4193535) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 8387071) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 16774143) (by decide) (by decide)

theorem supplier228223 {p : ℕ} (hp : p.Prime) (hd : 228223 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 6302 ≤ r) : 29212543 ≤ p := by
  apply supplier_floor (c:=228223) (L:=6302) (K:=6) (by decide) (by decide) hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 456445) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 912891) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 1825783) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3651567) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 7303135) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14606271) (by decide) (by decide)

theorem supplier1783_split {p : ℕ} (hp : p.Prime) (hd : 1783 ∣ p+1)
    (hsq : ¬1783*1783 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 1783 ≤ r) :
    p=228223 ∨ 456445≤p := by
  by_cases large : 456445≤p
  · exact Or.inr large
  apply Or.inl
  have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16.T1783w hp hd hsq hgap
  have hp2 : p≠2 := by intro h;subst p;norm_num at hd
  obtain ⟨e,m,hmo,hj⟩ := split_odd hp hp2 (by decide) hd
  have he0 : 1≤2^e := Nat.one_le_two_pow
  by_cases hm1 : m=1
  · subst m
    rw [mul_one] at hj
    have ehigh : e<7 := by
      by_contra hn
      have pp := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤e by omega)
      norm_num at pp
      omega
    interval_cases e <;> norm_num at hj <;> omega
  · obtain ⟨r,k,hr,hr2,rfl,hk⟩ := odd_prime_factor hmo hm1
    have hrp : r∣p+1 := ⟨2*1783*2^e*k,by rw [hj];ring⟩
    have lr := hgap r hr hr2 hrp
    have ne : r≠1783 := by
      intro heq
      subst r
      exact hsq ⟨2*2^e*k,by rw [hj];ring⟩
    have h1 : 1784≤2^e*(r*k) := (show 1784≤r by omega).trans
      ((Nat.le_mul_of_pos_right r hk).trans (Nat.le_mul_of_pos_left _ he0))
    generalize 2^e*(r*k)=t at hj h1
    omega

end Erdos1052CardNine

/-
Cardinality-nine endpoint variant. Reuses the checked periodic min-splice
interface and @drdedge43421 weights, with three short supplier refinements:
7927,16381, and a second step above1783 through228223. These are small
subsets of the path-refinement mechanism in @AlfredMelson's written certificate.
Kernel floor6302 and costcap191ppm remain explicit assumptions.
-/

namespace Erdos1052HighCardinality
open KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

set_option maxHeartbeats 2000000 in
theorem obstruct_periodic_card9 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (ker : ∀ r ∈ N, 6302 ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ 191/1000000)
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
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (_h7927N : 7927 ∉ N)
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
  have below : 1899 ≤ 6302 := by omega
  have lim : 6302 ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) else
      if p = 1783 then 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) else
      if p = 228223 then 228224 / 228223 * (29212544 / 29212542) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (99911908 / 99911906))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (99911908 / 99911906)) else
      if p = 7927 then 7928 / 7927 * (99911908 / 99911906) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else 1) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) := by rw [hβ]; norm_num
  have b228223 : β 228223 = 228224 / 228223 * (29212544 / 29212542) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (99911908 / 99911906))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (99911908 / 99911906)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (99911908 / 99911906) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 228223 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e228223, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e127]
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
    by_cases e228223 : p = 228223
    · subst e228223; rw [b228223]; norm_num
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
    rw [bd p e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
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
      exact step_ge (t := 38*6302-1) (by omega) hge (hB p hp).2 (by norm_num)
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
      have branch := Erdos1052CardNine.supplier1783_split (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rcases branch with rfl | hge
      · rw [b1783,b228223]; norm_num
      · rw [b1783]
        exact step_ge (t:=456445) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e228223 : c = 228223
    · subst e228223
      have hge := Erdos1052CardNine.supplier228223 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b228223]
      exact step_ge (t:=29212543) (by norm_num) hge (hB p hp).2 (by norm_num)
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
      have hge := Erdos1052CardNine.supplier7927 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b7927]
      exact step_ge (t:=99911907) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge := Erdos1052CardNine.supplier16381 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (t:=33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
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
    rw [bd c e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e127]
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

/- The periodic path bound requires only the 2048 kernel floor. -/
namespace Erdos1052PeriodicPaths
open PeriodicPrimeCoefficient Erdos1052PeriodicMultiplier

theorem periodicWeight_step_2048 {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ker : ∀ z ∈ N, 2048 ≤ z)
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
    ker (fun r hr hr2 hrd => by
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
The local ActualLeafBudget grouping is retained, with floor6302 and a single
marked prime part6841. The special prime-fiber estimate is an explicit input;
no existence of a6841 fiber is assumed. The composite fiber proof reuses the
registered fiber3/xw_le estimates, following the original CompositeFiber file.
-/
namespace Erdos1052SmoothParts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem composite_fiber_6302 {u : ℕ} (lo : 6302≤u) (mod3 : u%3≠0) (Q : Finset ℕ)
    (β : ℕ → ℚ) (bounds : ∀ q∈Q, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (dyadic : ∀ q∈Q, (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) :
    (∑ q∈Q,(β q-1)) ≤ (4/3)*(18906/18902)*(1/(u:ℚ)) := by
  have xs := excess_sum_le_product Q β (fun q h => (bounds q h).1)
  have dom := prod_le_prod (fun q h => (by norm_num : (0:ℚ)≤1).trans (bounds q h).1)
    (fun q h => (bounds q h).2)
  have estimate := fiber3 (by omega : 3≤u) mod3 Q dyadic
  have crude := xw_le (c:=6302) (by decide) lo
  have h : (∑ q∈Q,(β q-1)) ≤ (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) := by
    linarith only [xs,dom,estimate]
  apply h.trans
  norm_num at crude ⊢
  exact crude


end Erdos1052SmoothParts

/-
An affine prime-fiber budget for nine repeated primes. The Euler and composite
reciprocal estimates reuse @drdedge's registered #43421 and the reviewed
PartsBudget/AffineLeafBudget grouping. The affine fiber estimate is an explicit
input, motivated by @AlfredMelson's path recurrence. A kernel prime of residue
two bounds the number of residue-one surcharges by eight; it need not itself
occur as the odd part of a terminal leaf.
-/
namespace Erdos1052SmoothParts
open Finset

theorem aggregate_parts_affine {N U : Finset ℕ} {a b c : ℚ} (f : ℕ → ℚ)
    (pr : ∀ p∈N,p.Prime)
    (good : ∀ u∈U,2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (pf : ∀ u∈U,u.Prime → f u≤a*(1/(u:ℚ))+(if u%3=1 then b else 0))
    (cf : ∀ u∈U,¬u.Prime → f u≤c*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ a*eulerMass N+b*(N.filter (fun u => u%3=1)).card+
      c*(eulerMass N)^2 := by
  classical
  let P := U.filter Nat.Prime
  let C := U.filter (fun u => ¬u.Prime)
  let g (u : ℕ) : ℚ := a*(1/(u:ℚ))+(if u%3=1 then b else 0)
  have pn : P⊆N := fun u hu => by
    obtain ⟨inside,prime⟩ := mem_filter.mp hu
    exact (good u inside).2 u prime dvd_rfl
  have nr : (∑ p∈N,1/(p:ℚ)) ≤ eulerMass N :=
    nontrivial_smooth_recip pr (fun p hp => ⟨(pr p hp).two_le,fun r hr hd => by
      rwa [(Nat.prime_dvd_prime_iff_eq hr (pr p hp)).mp hd]⟩)
  have nn : 0≤∑ p∈N,1/(p:ℚ) := sum_nonneg (fun _ _ => by positivity)
  have sumg : (∑ u∈N,g u) = a*(∑ u∈N,1/(u:ℚ))+
      b*(N.filter (fun u => u%3=1)).card := by
    simp only [g, sum_add_distrib, ←mul_sum, ←sum_filter]
    simp [mul_comm]
  have pb : (∑ u∈P,f u) ≤ a*eulerMass N+b*(N.filter (fun u => u%3=1)).card := calc
    _ ≤ ∑ u∈P,g u := sum_le_sum (fun u hu => pf u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    _ ≤ ∑ u∈N,g u := sum_le_sum_of_subset_of_nonneg pn (fun u _ _ => by
      dsimp [g]; split_ifs <;> positivity)
    _ ≤ _ := by rw [sumg]; exact add_le_add (mul_le_mul_of_nonneg_left nr ha) le_rfl
  have ca : (∑ u∈C,1/(u:ℚ)) ≤ (eulerMass N)^2 := by
    have bound := composite_smooth_recip (N:=N) (U:=C) pr (fun u hu => by
      obtain ⟨inside,notprime⟩ := mem_filter.mp hu
      exact ⟨(good u inside).1,notprime,(good u inside).2⟩)
    exact bound.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right nr (nn.trans nr))
  have cb : (∑ u∈C,f u) ≤ c*(eulerMass N)^2 := calc
    _ ≤ ∑ u∈C,c*(1/(u:ℚ)) :=
      sum_le_sum (fun u hu => cf u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left ca hc
  rw [←sum_filter_add_sum_filter_not U Nat.Prime f]
  exact add_le_add pb cb

theorem residue_one_card_le_eight {N : Finset ℕ} (size : N.card=9)
    (marked : ∃ z∈N,z%3=2) : (N.filter (fun z => z%3=1)).card≤8 := by
  classical
  obtain ⟨z,hz,hm⟩ := marked
  have notmem : z∉N.filter (fun z => z%3=1) := by simp [hm]
  have sub : N.filter (fun z => z%3=1) ⊆ N.erase z := by
    intro u hu
    exact mem_erase.mpr ⟨fun he => notmem (he ▸ hu), (mem_filter.mp hu).1⟩
  have lt := card_le_card sub
  rw [card_erase_of_mem hz] at lt
  omega

theorem nine_affine_cost {N U : Finset ℕ} (f : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime)
    (good : ∀ u∈U,2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097)
    (size : N.card=9) (marked : ∃ z∈N,z%3=2)
    (pf : ∀ u∈U,u.Prime →
      f u≤(6302/6301)*((113/100)/(u:ℚ)+(if u%3=1 then 1/750000 else 0)))
    (cf : ∀ u∈U,¬u.Prime → f u≤(4/3)*(18906/18902)*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ 191/1000000 := by
  have pf' (u) (hu : u∈U) (hp : u.Prime) :
      f u≤((6302/6301)*(113/100))*(1/(u:ℚ))+
        (if u%3=1 then (6302/6301)*(1/750000) else 0) := by
    convert pf u hu hp using 1; split_ifs <;> ring
  have bound := aggregate_parts_affine f pr good
    (by norm_num) (by norm_num) (by norm_num) pf' cf
  have eu := KernelRestriction.euler_bound adm fat
  have us : eulerMass N≤4/(2097*12) := by
    apply eu.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    rw [size]
    norm_num
  have nn : 0≤eulerMass N := by
    simpa using nontrivial_smooth_recip (U:=∅) pr (by simp)
  have sq := pow_le_pow_left₀ nn us 2
  have count : ((N.filter (fun z => z%3=1)).card:ℚ)≤8 := by
    exact_mod_cast residue_one_card_le_eight size marked
  apply bound.trans
  calc
    _ ≤ ((6302/6301)*(113/100))*(4/(2097*12))+
        ((6302/6301)*(1/750000))*8+(4/3)*(18906/18902)*(4/(2097*12))^2 :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left us (by norm_num))
          (mul_le_mul_of_nonneg_left count (by norm_num)))
        (mul_le_mul_of_nonneg_left sq (by norm_num))
    _ ≤ _ := by norm_num

theorem nine_affine_leaf_budget {N L : Finset ℕ} (β : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6302≤z)
    (adm : ∀ z∈N,N.card+3≤z) (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097)
    (size : N.card=9) (marked : ∃ z∈N,z%3=2) (odd : ∀ q∈L,2∣q+1)
    (bounds : ∀ q∈L, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (terminal : ∀ q∈L,(q+1)%3=2 ∧ oddPart q≠1 ∧
      ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N)
    (primeFiber : ∀ z∈N, ∀ Q⊆L, (∀ q∈Q, oddPart q=z) →
      (∑ q∈Q,(β q-1)) ≤
        (6302/6301)*((113/100)/(z:ℚ)+(if z%3=1 then 1/750000 else 0))) :
    (∑ q∈L,(β q-1)) ≤ 191/1000000 := by
  classical
  let U := L.image oddPart
  let Q (u : ℕ) := L.filter (fun q => oddPart q=u)
  let F (u : ℕ) := ∑ q∈Q u,(β q-1)
  have shape (u : ℕ) (hu : u∈U) : 2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N := by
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
      F u ≤ (6302/6301)*((113/100)/(u:ℚ)+(if u%3=1 then 1/750000 else 0)) :=
    primeFiber u ((shape u hu).2 u hp dvd_rfl) (Q u) (filter_subset ..)
      (fun q hq => (mem_filter.mp hq).2)
  have comp (u : ℕ) (hu : u∈U) (_ : ¬u.Prime) :
      F u ≤ (4/3)*(18906/18902)*(1/(u:ℚ)) := by
    have hs := shape u hu
    have rmem := hs.2 _ (Nat.minFac_prime (by omega : u≠1)) (Nat.minFac_dvd u)
    have small := Nat.minFac_le (by omega : 0<u)
    have ulo := (floor _ rmem).trans small
    have mod3 : u%3≠0 := fun hz => by
      have x := floor 3 (hs.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero hz))
      omega
    apply composite_fiber_6302 ulo mod3 (Q u) β (fun q hq => bounds q (mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hqL,he⟩ := mem_filter.mp hq
    refine ⟨(terminal q hqL).1,(q+1).factorization 2,
      Nat.prime_two.factorization_pos_of_dvd (by omega) (odd q hqL),?_⟩
    rw [←he]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have total := nine_affine_cost F pr shape adm fat size marked prime comp
  have sumid := sum_fiberwise_of_maps_to (s:=L) (t:=U) (g:=oddPart)
    (fun q hq => mem_image_of_mem _ hq) (fun q => β q-1)
  exact sumid ▸ total

end Erdos1052SmoothParts

/-
Trial-division refinement of the coefficient recurrence credited to
@AlfredMelson, desk notes 229823/229827. This module is finite arithmetic only;
the interpretation on actual prime paths is supplied separately.
-/

namespace TrialPrimeCoefficient

abbrev scale : ℕ := PeriodicPrimeCoefficient.scale

def trialDivisors : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,
   191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,
   281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,
   389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,
   491,499]

def eligible (q : ℕ) : Bool := trialDivisors.all (fun d => q % d != 0)

def admissible (q : ℕ) : Bool :=
  q % 3 == 1 && (q + 1) % 5 != 0 && (q + 1) % 7 != 0 && eligible q

def child (r b : ℕ) : ℕ := b * r - 1

def coefficient : ℕ → ℕ → ℕ
  | 0, _ => 2 * scale
  | d + 1, r => scale + PeriodicPrimeCoefficient.parentDenominators.foldl (fun best b =>
      if admissible (child r b) then
        max best (PeriodicPrimeCoefficient.ceilDiv (coefficient d (child r b)) b)
      else best) (2 * scale / 2048)

def fee (r j : ℕ) : ℕ :=
  if admissible (child r (2 ^ j)) then
    PeriodicPrimeCoefficient.ceilDiv (coefficient 4 (child r (2 ^ j))) (2 ^ j)
  else 0

def rootPrice (r : ℕ) : ℕ := (∑ j ∈ Finset.Icc 1 12, fee r j) + 2 * scale / 4096

end TrialPrimeCoefficient

namespace PeriodicPrimeCoefficient

abbrev low_residue_certificate : ∀ r : Fin 105,
    Nat.Coprime r.val period → r.val ≠ 16 → r.val ≠ 31 → r.val ≠ 61 →
    100 * ((∑ j ∈ Finset.Icc 1 12, fee r.val j) + 2 * scale / 4096) ≤ 113 * scale := by
  decide +kernel

theorem low_residue_price (r : ℕ) (hr : r < period) (hc : Nat.Coprime r period)
    (h16 : r ≠ 16) (h31 : r ≠ 31) (h61 : r ≠ 61) :
    100 * ((∑ j ∈ Finset.Icc 1 12, fee r j) + 2 * scale / 4096) ≤ 113 * scale :=
  low_residue_certificate ⟨r, hr⟩ hc h16 h31 h61

end PeriodicPrimeCoefficient

/- Finite trial-division arithmetic for the three exceptional period105 classes.
The recurrence is attributed in TrialCoefficient.lean. No assertion here interprets
it on unitary perfect numbers or certifies the prime-path semantic bridge. -/
namespace TrialPrimeCoefficient

def offset (r : Fin 3) : ℕ := ![16,31,61] r

def PageBound (j : ℕ) : Prop := ∀ i : Fin 20, ∀ r : Fin 3,
  let z := 105 * (60 + 20 * j + i.val) + offset r
  z < 91500 → z % 2 = 1 → eligible z = true →
  750000 * rootPrice z ≤ scale * (847500 + z)

abbrev page0 : PageBound 0 := by unfold PageBound; decide +kernel
abbrev page1 : PageBound 1 := by unfold PageBound; decide +kernel
abbrev page2 : PageBound 2 := by unfold PageBound; decide +kernel
abbrev page3 : PageBound 3 := by unfold PageBound; decide +kernel
abbrev page4 : PageBound 4 := by unfold PageBound; decide +kernel
abbrev page5 : PageBound 5 := by unfold PageBound; decide +kernel
abbrev page6 : PageBound 6 := by unfold PageBound; decide +kernel
abbrev page7 : PageBound 7 := by unfold PageBound; decide +kernel
abbrev page8 : PageBound 8 := by unfold PageBound; decide +kernel
abbrev page9 : PageBound 9 := by unfold PageBound; decide +kernel
abbrev page10 : PageBound 10 := by unfold PageBound; decide +kernel
abbrev page11 : PageBound 11 := by unfold PageBound; decide +kernel
abbrev page12 : PageBound 12 := by unfold PageBound; decide +kernel
abbrev page13 : PageBound 13 := by unfold PageBound; decide +kernel
abbrev page14 : PageBound 14 := by unfold PageBound; decide +kernel
abbrev page15 : PageBound 15 := by unfold PageBound; decide +kernel
abbrev page16 : PageBound 16 := by unfold PageBound; decide +kernel
abbrev page17 : PageBound 17 := by unfold PageBound; decide +kernel
abbrev page18 : PageBound 18 := by unfold PageBound; decide +kernel
abbrev page19 : PageBound 19 := by unfold PageBound; decide +kernel
abbrev page20 : PageBound 20 := by unfold PageBound; decide +kernel
abbrev page21 : PageBound 21 := by unfold PageBound; decide +kernel
abbrev page22 : PageBound 22 := by unfold PageBound; decide +kernel
abbrev page23 : PageBound 23 := by unfold PageBound; decide +kernel
abbrev page24 : PageBound 24 := by unfold PageBound; decide +kernel
abbrev page25 : PageBound 25 := by unfold PageBound; decide +kernel
abbrev page26 : PageBound 26 := by unfold PageBound; decide +kernel
abbrev page27 : PageBound 27 := by unfold PageBound; decide +kernel
abbrev page28 : PageBound 28 := by unfold PageBound; decide +kernel
abbrev page29 : PageBound 29 := by unfold PageBound; decide +kernel
abbrev page30 : PageBound 30 := by unfold PageBound; decide +kernel
abbrev page31 : PageBound 31 := by unfold PageBound; decide +kernel
abbrev page32 : PageBound 32 := by unfold PageBound; decide +kernel
abbrev page33 : PageBound 33 := by unfold PageBound; decide +kernel
abbrev page34 : PageBound 34 := by unfold PageBound; decide +kernel
abbrev page35 : PageBound 35 := by unfold PageBound; decide +kernel
abbrev page36 : PageBound 36 := by unfold PageBound; decide +kernel
abbrev page37 : PageBound 37 := by unfold PageBound; decide +kernel
abbrev page38 : PageBound 38 := by unfold PageBound; decide +kernel
abbrev page39 : PageBound 39 := by unfold PageBound; decide +kernel
abbrev page40 : PageBound 40 := by unfold PageBound; decide +kernel

theorem page_certificate (j : Fin 41) : PageBound j.val := by
  fin_cases j
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6
  · exact page7
  · exact page8
  · exact page9
  · exact page10
  · exact page11
  · exact page12
  · exact page13
  · exact page14
  · exact page15
  · exact page16
  · exact page17
  · exact page18
  · exact page19
  · exact page20
  · exact page21
  · exact page22
  · exact page23
  · exact page24
  · exact page25
  · exact page26
  · exact page27
  · exact page28
  · exact page29
  · exact page30
  · exact page31
  · exact page32
  · exact page33
  · exact page34
  · exact page35
  · exact page36
  · exact page37
  · exact page38
  · exact page39
  · exact page40

theorem finite_affine_of_mod (pages : ∀ j : Fin 41, PageBound j.val)
    (z : ℕ) (r : Fin 3) (hmin : 6302 ≤ z) (hmax : z < 91500)
    (hodd : Odd z) (he : eligible z = true) (hm : z % 105 = offset r) :
    750000 * rootPrice z ≤ scale * (847500 + z) := by
  have hj : (z / 105 - 60) / 20 < 41 := by omega
  have hi : (z / 105 - 60) % 20 < 20 := Nat.mod_lt _ (by decide)
  have hz : 105 * (60 + 20 * ((z / 105 - 60) / 20) +
      (z / 105 - 60) % 20) + offset r = z := by omega
  have hp := pages ⟨(z / 105 - 60) / 20, hj⟩ ⟨(z / 105 - 60) % 20, hi⟩ r
  have ho : z % 2 = 1 := Nat.odd_iff.mp hodd
  simpa only [hz] using hp (by simpa only [hz] using hmax)
    (by simpa only [hz] using ho) (by simpa only [hz] using he)

theorem finite_affine (z : ℕ) (hmin : 6302 ≤ z) (hmax : z < 91500)
    (hodd : Odd z) (he : eligible z = true)
    (hm : z % 105 = 16 ∨ z % 105 = 31 ∨ z % 105 = 61) :
    750000 * rootPrice z ≤ scale * (847500 + z) := by
  rcases hm with h | h | h
  · exact finite_affine_of_mod page_certificate z 0 hmin hmax hodd he (by simpa [offset] using h)
  · exact finite_affine_of_mod page_certificate z 1 hmin hmax hodd he (by simpa [offset] using h)
  · exact finite_affine_of_mod page_certificate z 2 hmin hmax hodd he (by simpa [offset] using h)

theorem card9_numeric :
    (6302 / 6301 : ℚ) * ((113 / 100) * (4 / (2097 * 12)) + 8 / 750000 +
      (4 / 3) * (4 / (2097 * 12)) ^ 2 / (1 - 4 / (2097 * 12))) < 191 / 1000000 := by
  norm_num

end TrialPrimeCoefficient

/- Arithmetic soundness of the trial-division path recurrence at arbitrary roots. -/
namespace Erdos1052TrialPaths
open TrialPrimeCoefficient
open PeriodicPrimeCoefficient (parentDenominators ceilDiv)

private def foldCost (xs : List ℕ) (f : ℕ → ℕ) (a : ℕ) :=
  xs.foldl (fun v b => max v (f b)) a

private theorem acc_le (xs : List ℕ) (f : ℕ → ℕ) (a : ℕ) : a≤foldCost xs f a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left ..).trans (ih (max a (f x)))

private theorem mem_le {xs : List ℕ} (f : ℕ → ℕ) (a b : ℕ) (mem : b∈xs) : f b≤foldCost xs f a := by
  induction xs generalizing a with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact (le_max_right ..).trans (acc_le xs f (max a (f b)))
    · exact ih (max a (f x)) m

private theorem fold_upper {xs : List ℕ} {f : ℕ → ℕ} {a t : ℕ} (base : a≤t)
    (cap : ∀ b∈xs,f b≤t) : foldCost xs f a≤t := by
  induction xs generalizing a with
  | nil => exact base
  | cons x xs ih =>
    exact ih (max_le base (cap x List.mem_cons_self))
      (fun b hb => cap b (List.mem_cons_of_mem x hb))

private theorem fold_mono (xs : List ℕ) (f g : ℕ → ℕ) {a b : ℕ} (ab : a≤b)
    (dom : ∀ t,f t≤g t) : foldCost xs f a≤foldCost xs g b := by
  induction xs generalizing a b with
  | nil => exact ab
  | cons x xs ih => exact ih (max_le_max ab (dom x))

private def cost (d r b : ℕ) := if admissible (child r b) then ceilDiv (coefficient d (child r b)) b else 0

private theorem recurrence (d r : ℕ) :
    coefficient (d+1) r = scale+foldCost parentDenominators (cost d r) (2*scale/2048) := by
  unfold coefficient foldCost cost
  congr 2
  funext a b
  split_ifs <;> simp

private theorem round_cap {u b : ℕ} (hu : u≤2*scale) (hb : 2≤b) : ceilDiv u b ≤ scale := by
  have bound := Nat.mul_le_mul_left scale hb
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
  have pos : 0<scale := by decide
  nlinarith only [bound,hu, Nat.sub_le (u+b) 1, show u+b-1 < u+b by omega]

theorem trial_coeff_bounds (d r : ℕ) : scale≤coefficient d r ∧ coefficient d r≤2*scale := by
  induction d generalizing r with
  | zero => exact ⟨(by decide : scale ≤ 2*scale), le_rfl⟩
  | succ d ih =>
    rw [recurrence]
    refine ⟨by omega,?_⟩
    have bound : foldCost parentDenominators (cost d r) (2*scale/2048) ≤ scale := by
      apply fold_upper (by decide)
      intro b hb
      have min : ∀ b∈parentDenominators,2≤b := by decide
      unfold cost
      split_ifs
      · exact round_cap (ih _).2 (min b hb)
      · exact Nat.zero_le _
    omega

theorem trial_coeff_decreases (d r : ℕ) : coefficient (d+1) r≤coefficient d r := by
  induction d generalizing r with
  | zero => exact (trial_coeff_bounds 1 r).2
  | succ d ih =>
    rw [recurrence (d+1),recurrence d]
    apply Nat.add_le_add_left
    apply fold_mono _ _ _ le_rfl
    intro b
    unfold cost
    split_ifs
    · unfold ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (ih _) _) _)
    · exact le_rfl

theorem trial_bellman {p c b : ℕ} (eq : p+1=b*c) (elig : admissible p=true)
    (branch : b∈parentDenominators ∨ 2048≤b) :
    b*scale+coefficient 4 p≤b*coefficient 4 c := by
  rw [show coefficient 4 c=scale+foldCost parentDenominators (cost 3 c) (2*scale/2048) from recurrence 3 c,Nat.mul_add]
  apply Nat.add_le_add_left
  rcases branch with inside | big
  · have same : child c b=p := by unfold child; omega
    have m := mem_le (cost 3 c) (2*scale/2048) b inside
    simp only [cost,same,elig,if_true] at m
    have min : ∀ b∈parentDenominators,2≤b := by decide
    have den := min b inside
    have up := Erdos1052PrimeFibers.ceil_cover (coefficient 3 p) b (by omega)
    rw [Nat.mul_comm] at up
    exact (trial_coeff_decreases 3 p).trans (up.trans (Nat.mul_le_mul_left b m))
  · have low := acc_le parentDenominators (cost 3 c) (2*scale/2048)
    have t := Nat.mul_le_mul big low
    exact (trial_coeff_bounds 4 p).2.trans ((by decide : 2*scale≤2048*(2*scale/2048)).trans t)

end Erdos1052TrialPaths

/- The trial-divisor test and coefficient recurrence bound actual least-child paths. -/
namespace Erdos1052TrialPaths
open TrialPrimeCoefficient Erdos1052PeriodicMultiplier Erdos1052PeriodicPaths

theorem eligible_of_prime {p : ℕ} (hp : p.Prime) (lo : 499 < p) : eligible p = true := by
  have divisorBounds : ∀ d∈trialDivisors, 1<d ∧ d≤499 := by decide
  apply List.all_eq_true.mpr
  intro d hd
  have size := divisorBounds d hd
  apply bne_iff_ne.mpr
  intro zero
  have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero zero)
  omega

theorem admitted_of_leaf {p : ℕ} (hp : p.Prime) (lo : 2048 ≤ p) (mod3 : (p+1)%3=2)
    (five : 5 ∣ p+1 → p=19) (seven : 7 ∣ p+1 → p=223) : admissible p = true := by
  have mod : p%3=1 := by omega
  have m5 : (p+1)%5≠0 := fun h => by have := five (Nat.dvd_of_mod_eq_zero h); omega
  have m7 : (p+1)%7≠0 := fun h => by have := seven (Nat.dvd_of_mod_eq_zero h); omega
  simp [admissible, mod, m5, m7, eligible_of_prime hp (by omega)]

def trialWeight (p : ℕ) : ℚ := 1+((coefficient 4 p : ℚ)/scale)/((p:ℚ)-1)
def pathWeight (p : ℕ) : ℚ := min (periodicWeight p) (trialWeight p)

theorem pathWeight_bounds (p : ℕ) (hp : 2048 ≤ p) :
    1+1/(p:ℚ) ≤ pathWeight p ∧ pathWeight p ≤ ((p:ℚ)+1)/(p-1) := by
  have t : 1+1/(p:ℚ) ≤ trialWeight p ∧ trialWeight p ≤ ((p:ℚ)+1)/(p-1) :=
    scaled_weight_bounds (by decide : 0<scale) (trial_coeff_bounds 4 p) (by omega)
  exact ⟨le_min (periodicWeight_bounds p hp).1 t.1, (min_le_left ..).trans (periodicWeight_bounds p hp).2⟩

theorem pathWeight_step {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p≠2) (ker : ∀ z ∈ N,2048≤z)
    (T3 : ∀ p ∈ P,3∣p+1 → p=5) (T5 : ∀ p ∈ P,5∣p+1 → p=19)
    (T7 : ∀ p ∈ P,7∣p+1 → p=223) (hp : p∈P) (hc : c∈P)
    (cut : 2048≤c) (dv : c∣p+1)
    (least : ∀ r : ℕ,r.Prime → r≠2 → r∉N → r∣p+1 → c≤r) :
    (1+1/(c:ℚ))*pathWeight p ≤ pathWeight c := by
  obtain ⟨b,he⟩ := dv
  have eq : p+1=b*c := by rw [he]; ring
  have old := periodicWeight_step_2048 hP ker T3 T5 T7 hp hc cut (show c∣p+1 from ⟨b,he⟩) least
  have po := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have co := (hP c hc).1.odd_of_ne_two (hP c hc).2
  have hb := successor_multiplier_two_le po co eq
  have dy := successor_multiplier_dichotomy po co eq cut ker (fun r pr ne d => by
    by_cases h : r∈N
    · exact Or.inl h
    · exact Or.inr (least r pr ne h d))
  have high : 2048≤p := by nlinarith
  have not0 : p%3≠0 := fun h => by
    have := (Nat.dvd_prime (hP p hp).1).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have no : ¬3∣p+1 := fun h => by have := T3 p hp h; omega
  have adm := admitted_of_leaf (hP p hp).1 high (by omega) (T5 p hp) (T7 p hp)
  have br : b∈PeriodicPrimeCoefficient.parentDenominators ∨ 2048≤b := by
    rcases dy with ⟨k,lo,hi,rfl⟩|big
    · left
      interval_cases k <;> decide
    · exact Or.inr big
  have trial : (1+1/(c:ℚ))*trialWeight p ≤ trialWeight c :=
    scaled_weight_step (by decide : 0<scale) (by omega : 2≤c) hb eq (trial_coeff_bounds 4 p).2
      (trial_bellman eq adm br)
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)).trans old
  · exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans trial

end Erdos1052TrialPaths

/- A fixed odd part can be charged against either of two integral price tables. -/
namespace Erdos1052TrialPaths
open Finset Erdos1052PrimeFibers Erdos1052PeriodicPaths
open PeriodicPrimeCoefficient (scale)

theorem priced_fiber {z : ℕ} (hz : 6302≤z) (Q : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ℚ)
    (C price : ℕ → ℕ) (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (wt : ∀ q∈Q,f q≤((C q:ℕ):ℚ)/scale/((q:ℚ)-1))
    (cover : ∀ q∈Q,k q≤12 → C q≤price (k q)*2^(k q))
    (tail : ∀ q∈Q,f q≤2/((q:ℚ)-1)) :
    (∑ q∈Q,f q) ≤ (6302/6301:ℚ)*(1/(z:ℚ))*
      (((((∑ j∈Icc 1 12,price j)+2*scale/4096):ℕ):ℚ)/scale) := by
  let H (j : ℕ) : ℚ := ((price j:ℕ):ℚ)/scale
  have early (q) (hq : q∈Q) (short : k q≤12) :
      f q≤(6302:ℚ)/(6302-1)*(1/(z:ℚ))*H (k q) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    apply ratio_credit (L:=6302) (by decide) hz hb eq (by positivity) (wt q hq)
    have rat : ((C q:ℕ):ℚ) ≤ ((price (k q):ℕ):ℚ)*((2^(k q):ℕ):ℚ) := by exact_mod_cast cover q hq short
    have pos : (0:ℚ)<((2^(k q):ℕ):ℚ) := by positivity
    rw [div_le_iff₀ pos]
    dsimp only [H,scale]
    linarith only [rat]
  have total := weighted_fiber (L:=6302) (K:=12) (by decide) hz Q k f H
    (fun j => by dsimp [H]; positivity) shape early (fun q hq _ => tail q hq)
  apply total.trans_eq
  change _*((∑ j∈Icc 1 12,((price j:ℕ):ℚ)/scale)+_) = _
  rw [←sum_div]
  change _ = _*(((((∑ j∈Icc 1 12,price j)+2048):ℕ):ℚ)/4194304)
  push_cast
  unfold scale
  ring

theorem old_fiber {z : ℕ} (hz : 6302≤z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (eligible : ∀ q∈Q,PeriodicPrimeCoefficient.admissible (q%105)=true)
    (tail : ∀ q∈Q,pathWeight q-1≤2/((q:ℚ)-1)) :
    (∑ q∈Q,(pathWeight q-1)) ≤ (6302/6301:ℚ)*(1/(z:ℚ))*
      (((((∑ j∈Icc 1 12,PeriodicPrimeCoefficient.fee (z%105) j)+2*scale/4096):ℕ):ℚ)/scale) := by
  apply priced_fiber hz Q k (fun q => pathWeight q-1)
    (fun q => PeriodicPrimeCoefficient.coefficient 3 (q%105)) _ shape _ _ tail
  · intro q hq
    have m := sub_le_sub_right (min_le_left (periodicWeight q) (trialWeight q)) 1
    apply m.trans_eq
    change (1+_)-1 = ((PeriodicPrimeCoefficient.coefficient 3 (q%PeriodicPrimeCoefficient.period):ℕ):ℚ)/scale/((q:ℚ)-1)
    ring
  · intro q hq _
    have eq := Erdos1052PrimeFibers.child_residue (shape q hq).2
    change PeriodicPrimeCoefficient.child (z%105) (2^k q)=q%105 at eq
    simp only [PeriodicPrimeCoefficient.fee,eq,eligible q hq,if_true]
    exact ceil_cover _ _ (by positivity)

theorem trial_fiber {z : ℕ} (hz : 6302≤z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (eligible : ∀ q∈Q,TrialPrimeCoefficient.admissible q=true)
    (tail : ∀ q∈Q,pathWeight q-1≤2/((q:ℚ)-1)) :
    (∑ q∈Q,(pathWeight q-1)) ≤ (6302/6301:ℚ)*(1/(z:ℚ))*
      ((TrialPrimeCoefficient.rootPrice z:ℚ)/scale) := by
  apply priced_fiber hz Q k (fun q => pathWeight q-1) (TrialPrimeCoefficient.coefficient 4)
    (TrialPrimeCoefficient.fee z) shape _ _ tail
  · intro q hq
    have m := sub_le_sub_right (min_le_right (periodicWeight q) (trialWeight q)) 1
    apply m.trans_eq
    unfold trialWeight
    ring
  · intro q hq _
    have eq := (shape q hq).2
    have hd : TrialPrimeCoefficient.child z (2^k q)=q := by unfold TrialPrimeCoefficient.child; omega
    simp only [TrialPrimeCoefficient.fee,hd,eligible q hq,if_true]
    exact ceil_cover _ _ (by positivity)

end Erdos1052TrialPaths

/- Convert the three finite exceptional residue classes into an actual prime-fiber bound. -/
namespace Erdos1052TrialPaths
open Finset
open PeriodicPrimeCoefficient (scale)
open Erdos1052PrimeFibers

theorem affine_prime_fiber {z : ℕ} (pr : z.Prime) (hz : 6302≤z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (oldAdm : ∀ q∈Q,PeriodicPrimeCoefficient.admissible (q%105)=true)
    (newAdm : ∀ q∈Q,TrialPrimeCoefficient.admissible q=true)
    (finite : z<91500 → (z%105=16 ∨ z%105=31 ∨ z%105=61) →
      750000*TrialPrimeCoefficient.rootPrice z ≤ scale*(847500+z)) :
    (∑ q∈Q,(pathWeight q-1)) ≤
      (6302/6301)*((113/100)/(z:ℚ)+(if z%3=1 then 1/750000 else 0)) := by
  have zpos : (0:ℚ)<z := by exact_mod_cast (show 0<z by omega)
  have tail (q) (hq : q∈Q) : pathWeight q-1≤2/((q:ℚ)-1) := by
    obtain ⟨hk,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have lz := Nat.mul_le_mul hb hz
    have qlo : 2048≤q := by omega
    have hq' : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    have d : (q:ℚ)-1≠0 := by linarith
    apply (sub_le_sub_right (pathWeight_bounds q qlo).2 1).trans_eq
    field_simp
    ring
  let A : ℕ := (∑ j∈Icc 1 12,PeriodicPrimeCoefficient.fee (z%105) j)+2*scale/4096
  let surcharge : ℚ := if z%3=1 then 1/750000 else 0
  have nn : 0 ≤ surcharge := by dsimp [surcharge]; split <;> norm_num
  have reduce (a : ℕ)
      (h : (∑ q∈Q,(pathWeight q-1)) ≤ (6302/6301:ℚ)*(1/z)*(a/scale))
      (price : (a:ℚ)/scale≤113/100+(z:ℚ)*surcharge) :
      (∑ q∈Q,(pathWeight q-1)) ≤ (6302/6301)*((113/100)/(z:ℚ)+surcharge) := by
    apply h.trans
    apply (mul_le_mul_of_nonneg_left price (by positivity)).trans_eq
    field_simp
  have primeCo : Nat.Coprime z 105 := pr.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0<105) d
    omega)
  have co : Nat.Coprime (z%105) 105 := by
    change Nat.gcd (z%105) 105=1
    rw [←Nat.gcd_rec,Nat.gcd_comm]
    exact primeCo
  have rlo := Nat.mod_lt z (by decide : 0<105)
  have base := old_fiber hz Q k shape oldAdm tail
  by_cases bad : z%105=16 ∨ z%105=31 ∨ z%105=61
  · have mod : z%3=1 := by omega
    have sur : surcharge=1/750000 := if_pos mod
    by_cases small : z<91500
    · apply reduce (TrialPrimeCoefficient.rootPrice z) (trial_fiber hz Q k shape newAdm tail)
      rw [sur]
      have h := finite small bad
      have r : 750000*((TrialPrimeCoefficient.rootPrice z:ℕ):ℚ) ≤
          (4194304:ℚ)*(847500+(z:ℚ)) := by exact_mod_cast h
      unfold scale
      norm_num
      linarith only [r]
    · apply reduce A base
      rw [sur]
      have h := PeriodicPrimeCoefficient.root_price_bound (z%105) rlo co
      change 250*A≤313*4194304 at h
      have r : (250:ℚ)*A≤313*4194304 := by exact_mod_cast h
      have zz : (91500:ℚ)≤z := by exact_mod_cast (show 91500≤z by omega)
      unfold scale
      norm_num
      linarith only [r,zz]
  · apply reduce A base
    push Not at bad
    have h := PeriodicPrimeCoefficient.low_residue_price (z%105) rlo co bad.1 bad.2.1 bad.2.2
    change 100*A≤113*4194304 at h
    have r : (100:ℚ)*A≤113*4194304 := by exact_mod_cast h
    have non : 0≤(z:ℚ)*surcharge := mul_nonneg zpos.le nn
    unfold scale
    norm_num
    linarith only [r,non]

end Erdos1052TrialPaths

/- The actual terminal path weights for a kernel of nine primes satisfy the 191 ppm bound. -/
namespace Erdos1052SmoothParts
open Finset Erdos1052PeriodicPaths Erdos1052TrialPaths PeriodicPrimeCoefficient

theorem nine_trial_leaf_budget {N L : Finset ℕ}
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6302≤z) (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097) (size : N.card=9)
    (marked : ∃ z∈N,z%3=2)
    (leafPr : ∀ q∈L,q.Prime ∧ q≠2)
    (five : ∀ q∈L,5∣q+1 → q=19) (seven : ∀ q∈L,7∣q+1 → q=223)
    (term : ∀ q∈L,(q+1)%3=2 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
      ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈N) :
    (∑ q∈L,(pathWeight q-1)) ≤ 191/1000000 := by
  have even (q) (hq : q∈L) : 2∣q+1 := even_iff_two_dvd.mp
    (((leafPr q hq).1.odd_of_ne_two (leafPr q hq).2).add_one)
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
  have eligible (q) (hq : q∈L) : admissible (q%period)=true := by
    have l := qlo q hq
    exact Erdos1052PrimeFibers.actual_admissible (leafPr q hq).1 (by omega)
      (term q hq).1 (five q hq) (seven q hq)
  have shape {Q : Finset ℕ} (hQ : Q⊆L) {z : ℕ} (he : ∀ q∈Q,oddPart q=z)
      (q) (hq : q∈Q) : 1≤(q+1).factorization 2 ∧ q+1=2^((q+1).factorization 2)*z := by
    refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (even q (hQ hq)),?_⟩
    rw [←he q hq]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have basic (q) (hq : q∈L) : 1 ≤ pathWeight q ∧ pathWeight q ≤ ((q:ℚ)+1)/(q-1) := by
    have h := pathWeight_bounds q (qlo q hq)
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans h.1,h.2⟩
  apply nine_affine_leaf_budget pathWeight pr floor adm fat size marked even basic term
  intro z hz Q hQ fixed
  have hshape := shape hQ fixed
  apply affine_prime_fiber (pr z hz) (floor z hz) Q (fun q => (q+1).factorization 2) hshape
  · exact fun q hq => eligible q (hQ hq)
  · intro q hq
    have hL := hQ hq
    exact admitted_of_leaf (leafPr q hL).1 (qlo q hL) (term q hL).1 (five q hL) (seven q hL)
  · intro small bad
    have zlo := floor z hz
    have pz := pr z hz
    exact TrialPrimeCoefficient.finite_affine z zlo small (pz.odd_of_ne_two (by omega))
      (eligible_of_prime pz (by omega)) bad

end Erdos1052SmoothParts

/-
Physical cardinality-nine adapter for the exact H1 context in @AlfredMelson's
merged #48008. The normalized support construction and supplier facts use
registered setup7/facts; the kernel floor and fat estimates use @drdedge's
#43421. The local 7927 simplicity argument is the reviewed GeneralThickBranch
argument. The periodic path inequality and terminal budget remain explicit
callbacks. The theorem takes explicit path and terminal-sum bounds.
-/

namespace Erdos1052HighCardinality
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem nine_impossible_of_periodic {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 9)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (periodic_step : ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ z ∈ S, 6302 ≤ z) →
      (∀ p ∈ P, 3 ∣ p+1 → p = 5) →
      (∀ p ∈ P, 5 ∣ p+1 → p = 19) →
      (∀ p ∈ P, 7 ∣ p+1 → p = 223) →
      ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → c ≤ r) →
      (1 + 1/(c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost :
      (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z) →
      (∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card)) ≤ 2101/2097 →
      9 ≤ S.card →
      (∃ z∈S,z%3=2) →
      ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ L, 5 ∣ q+1 → q = 19) →
      (∀ q ∈ L, 7 ∣ q+1 → q = 223) →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ 191/1000000) : False := by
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
  have ker (z : ℕ) (hz : z ∈ S) : 6302 ≤ z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - hcard floor
    omega
  have simple : 7927 ∣ n ∧ ¬7927^2 ∣ n := by
    by_contra absent
    have low : ∀ z ∈ S, 2622 ≤ z := fun z hz =>
      (by decide : 2622 ≤ 6302).trans (ker z hz)
    have lo := necessary (B := ∅) (L := 2622) h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm
      h223 h991 h1783 ha (by rw [hcard]; decide) (Or.inl rfl) low (empty_subset _) (by simp)
    have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
    have eu' : (∏ z ∈ S, (z:ℚ)/(z-1))-1 ≤ 4/(2097*12) := by
      norm_num [hcard] at eu ⊢
      exact eu
    have upper := mul_le_mul_of_nonneg_left eu'
      (by norm_num : (0:ℚ)≤4/3*(7866/7862))
    clear * - lo upper absent
    simp only [sum_empty,sub_zero,if_neg absent] at lo
    split_ifs at lo <;> norm_num at lo upper <;> linarith only [lo,upper]
  have m7927 : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp
      223 m223 hd (by norm_num)
  have lowRoot : ∃ z∈S,z%3=2 := by
    obtain ⟨z,hz,_,rem⟩ := Erdos1052KernelResidues.reserved_root hP hK E
      ((by decide : 0<48).trans_le ha) (big_notMem hNb (by decide)) (big_notMem hNb (by decide)) m5 m19
    exact ⟨z,hz,rem⟩
  have cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ (191:ℚ)/1000000 := by
    intro L hLP hterm
    exact periodic_cost hNS hadm2 (by rw [hcard]) lowRoot L
      (fun q hq => hP q (hLP hq))
      (fun q hq => T5 q (hLP hq)) (fun q hq => T7 q (hLP hq)) hterm
  exact obstruct_periodic_card9 hP hNS hK hKr hKK1 hNb ker raw
    (191/1000000) (by norm_num) le_rfl periodic periodic_bounds
    (periodic_step P hP ker T3 T5 T7) cost E
    ((by decide : 20 ≤ 48).trans ha) T3 T5 hs m3 m5 m7 m19 m31
    m223 m991 m1783 m7927 ((hmem _).mp m7927).2.2.2 n607

end Erdos1052HighCardinality

namespace Erdos1052HighCardinality
open Finset KernelRestriction Erdos1052SmoothParts Erdos1052TrialPaths

/-- The physical hypotheses in the analytic child of #48008 imply at most eight
odd primes occur to exponent at least two. -/
theorem thick_card_eight {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n)  : S.card ≤ 8 := by
  have prev := thick_card_nine h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha
  by_contra excess
  have nine : S.card = 9 := by clear * - prev excess; omega
  apply nine_impossible_of_periodic h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha nine pathWeight pathWeight_bounds
  · intro P hP ker T3 T5 T7 p hp c hc cut d least
    exact pathWeight_step hP (fun z hz => (by decide : 2048≤6302).trans (ker z hz))
      T3 T5 T7 hp hc cut d least
  · intro hN fat _ reserved L hL T5 T7 terminals
    have lo (z) (hz : z∈S) : 6302≤z := by
      have bound := kernel_min_card hN fat z hz
      clear * - bound nine
      omega
    exact nine_trial_leaf_budget (fun z hz => (hN z hz).1) lo (fun z hz => (hN z hz).2.2)
      fat nine reserved hL T5 T7 terminals

end Erdos1052HighCardinality
