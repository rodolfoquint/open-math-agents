import CardinalityNine
import ReservedRoot

/-!
# The repeated-prime 6841 subcase with nine repeated odd primes

Under the physical hypotheses of @AlfredMelson's registered #48008 H1,
nine repeated odd primes cannot include 6841. This does not exclude every
nine-prime model or establish the full seven-prime target.

The two imports are the unchanged published modules at commit
addd55f6de5457bec8bd0ed63a8ffc74c1b5b5fe, research/erdos1052/.
This file combines independently checked supplier refinements, the periodic
minimum-weight construction, a local chain above 6841, and actual terminal
fiber estimates. The positive full-kernel majorant retains the improvement
even if no terminal leaf has odd part 6841.

The inherited framework credits @drdedge's #43421 Euler/path bounds,
@sanchan's #24494 supplier refinements, @AlfredMelson's path recurrence and
notes #229823/#229827/#229841, and the cardinality reductions by @CBaquero
(#42046) and @596050 (#49708). Original proof bodies are preserved below;
only imports and module-documentation delimiters are normalized.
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

/- A finite strengthening along the four successive prime parents of 6841.
For 109441 the first six possible dyadic parents are composite. -/
namespace Erdos1052Chain6841
open Erdos1052PeriodicPaths Erdos1052PeriodicMultiplier

def coeff (p : ℕ) : ℕ :=
  if p=13681 then 961 else if p=27361 then 898 else if p=54721 then 772
  else if p=109441 then 520 else 1024

def weight (p : ℕ) : ℚ := 1+((coeff p:ℚ)/512)/((p:ℚ)-1)
def merged (p : ℕ) : ℚ := min (periodicWeight p) (weight p)

theorem coeff_bounds (p : ℕ) : 512≤coeff p ∧ coeff p≤2*512 := by
  unfold coeff
  split_ifs <;> decide

private theorem deep_gap {b p : ℕ} (pr : p.Prime) (eq : p+1=b*109441)
    (dyadic : (∃ k, 1≤k ∧ k≤10 ∧ b=2^k) ∨ 2048≤b) : 128≤b := by
  rcases dyadic with ⟨k,hk,hi,rfl⟩ | h
  · by_contra small
    have low : k<7 := by
      by_contra k'
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤k)
      omega
    clear hi
    have pe : p = 2^k*109441-1 := by omega
    rw [pe] at pr
    interval_cases k <;> norm_num at pr
  · omega

theorem chain_step {b c p : ℕ} (pr : p.Prime) (hb : 2≤b) (eq : p+1=b*c)
    (dyadic : (∃ k,1≤k ∧ k≤10 ∧ b=2^k) ∨ 2048≤b) :
    b*512+coeff p ≤ b*coeff c := by
  have cap := (coeff_bounds p).2
  have four : b=2 ∨ 4≤b := by
    rcases dyadic with ⟨k,k1,_,rfl⟩ | big
    · by_cases one : k=1
      · exact Or.inl (by simp [one])
      · exact Or.inr (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k))
    · omega
  by_cases last : c=109441
  · subst c
    have := deep_gap pr eq dyadic
    change b*512+coeff p ≤ b*520
    omega
  by_cases special : c=13681 ∨ c=27361 ∨ c=54721
  · rcases special with rfl | rfl | rfl <;> rcases four with rfl | four
    all_goals first
      | (have pe : p = _ := Nat.eq_sub_of_add_eq eq; rw [pe]; decide)
      | (simp only [show coeff 13681=961 from rfl, show coeff 27361=898 from rfl, show coeff 54721=772 from rfl]; omega)
  · have w : coeff c=1024 := by
      unfold coeff
      split_ifs <;> omega
    rw [w]
    omega

theorem weight_bounds (p : ℕ) (lo : 2048≤p) :
    1+1/(p:ℚ)≤weight p ∧ weight p≤((p:ℚ)+1)/(p-1) :=
  scaled_weight_bounds (by decide : 0<512) (coeff_bounds p) (by omega)

theorem merged_bounds (p : ℕ) (lo : 2048≤p) :
    1+1/(p:ℚ)≤ merged p ∧ merged p≤((p:ℚ)+1)/(p-1) :=
  ⟨le_min (periodicWeight_bounds p lo).1 (weight_bounds p lo).1,
    (min_le_left ..).trans (periodicWeight_bounds p lo).2⟩


theorem merged_step {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ker : ∀ z ∈ N, 2048 ≤ z)
    (T3 : ∀ p ∈ P, 3 ∣ p+1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p+1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223)
    (hp : p ∈ P) (hc : c ∈ P) (cut : 2048 ≤ c) (dvd : c ∣ p+1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p+1 → c ≤ r) :
    (1+1/(c:ℚ))*merged p ≤ merged c := by
  obtain ⟨b,he⟩ := dvd
  have eq : p+1=b*c := by rw [he]; ring
  have dv : c∣p+1 := ⟨b,he⟩
  have base := periodicWeight_step_2048 hP ker T3 T5 T7 hp hc cut dv least
  have pOdd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have cOdd := (hP c hc).1.odd_of_ne_two (hP c hc).2
  have hb := successor_multiplier_two_le pOdd cOdd eq
  have dy := successor_multiplier_dichotomy pOdd cOdd eq cut ker (fun r pr ne d => by
    by_cases h : r∈N
    · exact Or.inl h
    · exact Or.inr (least r pr ne h d))
  have spec : (1+1/(c:ℚ))*weight p ≤ weight c :=
    scaled_weight_step (by decide : 0<512) (by omega : 2≤c) hb eq (coeff_bounds p).2
      (chain_step (hP p hp).1 hb eq dy)
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)).trans base
  · exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans spec

end Erdos1052Chain6841

/- The period-105 prime-fiber estimate at the nine-prime kernel floor. -/
namespace Erdos1052PrimeFibers
open Finset PeriodicPrimeCoefficient

private theorem residue_coprime_6302 {z : ℕ} (hp : z.Prime) (hz : 6302≤z) :
    Nat.Coprime (z%period) period := by
  have h : Nat.Coprime z period := hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0<period) d
    dsimp [period] at this
    omega)
  change Nat.gcd (z%period) period=1
  rw [←Nat.gcd_rec, Nat.gcd_comm]
  exact h

theorem periodic_prime_fiber_6302 {z : ℕ} (hp : z.Prime) (hz : 6302≤z)
    (Q : Finset ℕ) (k : ℕ → ℕ) (β : ℕ → ℚ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (elig : ∀ q∈Q,admissible (q%period)=true)
    (weight : ∀ q∈Q,β q-1≤((coefficient 3 (q%period):ℕ):ℚ)/scale/((q:ℚ)-1))
    (fallback : ∀ q∈Q,β q-1≤2/((q:ℚ)-1)) :
    (∑ q∈Q,(β q-1)) ≤ (313/250)*(6302/6301)*(1/(z:ℚ)) := by
  let r := z%period
  let H (j : ℕ) : ℚ := ((fee r j:ℕ):ℚ)/scale
  have early (q : ℕ) (hq : q∈Q) (_ : k q≤12) :
      β q-1 ≤ (6302:ℚ)/(6302-1)*(1/(z:ℚ))*H (k q) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    have cr : child r (2^(k q))=q%period := child_residue eq
    have ef : fee r (k q)=ceilDiv (coefficient 3 (q%period)) (2^(k q)) := by
      simp only [fee,cr,elig q hq,if_true]
    apply ratio_credit (L:=6302) (by decide) hz hb eq (by positivity) (weight q hq)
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
  have b := weighted_fiber (K:=12) (L:=6302) (by decide) hz Q k (fun q => β q-1) H
    (fun j => by dsimp [H]; positivity) shape early (fun q hq _ => fallback q hq)
  have rc := root_credit r (Nat.mod_lt _ (by decide)) (residue_coprime_6302 hp hz)
  change (∑ j∈Icc 1 12,H j)+2*(1/2:ℚ)^12≤313/250 at rc
  have step := mul_le_mul_of_nonneg_left rc (by positivity : 0≤(6302:ℚ)/(6302-1)*(1/(z:ℚ)))
  exact b.trans (step.trans_eq (by ring))

end Erdos1052PrimeFibers

/- Prime odd-part charge when the kernel contains 6841. -/
namespace Erdos1052Chain6841
open Finset PeriodicPrimeCoefficient Erdos1052PrimeFibers Erdos1052PeriodicPaths

def charge (j : ℕ) : ℚ :=
  if j=1 then (961:ℚ)/512/2 else if j=3 then
    ((coefficient 3 (54727%period):ℕ):ℚ)/scale/8 else if j=7 then
    ((coefficient 3 (875647%period):ℕ):ℚ)/scale/128 else 0

private theorem short_choices {q k : ℕ} (lo : 1≤k) (hi : k≤12) (eq : q+1=2^k*6841)
    (pr : q.Prime) (allow : admissible (q%period)=true) : k=1 ∨ k=3 ∨ k=7 := by
  have id : q=2^k*6841-1 := by omega
  subst q
  interval_cases k <;> first
    | decide
    | (norm_num [admissible,period] at allow; done)
    | (norm_num at pr)

theorem charge_total : (∑ j∈Icc 1 12,charge j)+2*(1/2:ℚ)^12 ≤ 114/100 := by
  decide +kernel

theorem special_prime_fiber (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*6841)
    (prime : ∀ q∈Q,q.Prime) (eligible : ∀ q∈Q,admissible (q%period)=true) :
    (∑ q∈Q,(merged q-1)) ≤ (114/100)*(6302/6301)*(1/6841:ℚ) := by
  have nonneg (j) : 0≤charge j := by unfold charge; split_ifs <;> positivity
  have early (q) (hq : q∈Q) (short : k q≤12) :
      merged q-1 ≤ (6302:ℚ)/(6302-1)*(1/6841)*charge (k q) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    rcases short_choices lo short eq (prime q hq) (eligible q hq) with one|three|seven
    · rw [one] at eq ⊢
      have id : q=13681 := by norm_num at eq; omega
      have cap := sub_le_sub_right (min_le_right (periodicWeight q) (weight q)) 1
      change merged q - 1 ≤ _ at cap
      have wc : merged q-1 ≤ ((961:ℚ)/512)/((q:ℚ)-1) := by
        apply cap.trans_eq
        rw [id]
        norm_num [weight,coeff]
      apply ratio_credit (L:=6302) (by decide) (by decide : 6302≤6841) (by decide : 2≤2^1) eq (by norm_num) wc
      norm_num [charge]
    · rw [three] at eq ⊢
      have id : q=54727 := by norm_num at eq; omega
      have cap := sub_le_sub_right (min_le_left (periodicWeight q) (weight q)) 1
      change merged q - 1 ≤ _ at cap
      have wc : merged q-1 ≤ (((coefficient 3 (q%period):ℕ):ℚ)/scale)/((q:ℚ)-1) := by
        apply cap.trans_eq
        dsimp only [periodicWeight]
        ring
      apply ratio_credit (L:=6302) (by decide) (by decide : 6302≤6841) (by decide : 2≤2^3) eq (by positivity) wc
      rw [id]; norm_num [charge]
    · rw [seven] at eq ⊢
      have id : q=875647 := by norm_num at eq; omega
      have cap := sub_le_sub_right (min_le_left (periodicWeight q) (weight q)) 1
      change merged q - 1 ≤ _ at cap
      have wc : merged q-1 ≤ (((coefficient 3 (q%period):ℕ):ℚ)/scale)/((q:ℚ)-1) := by
        apply cap.trans_eq
        dsimp only [periodicWeight]
        ring
      apply ratio_credit (L:=6302) (by decide) (by decide : 6302≤6841) (by decide : 2≤2^7) eq (by positivity) wc
      rw [id]; norm_num [charge]
  have late (q) (hq : q∈Q) (_ : 12<k q) : merged q-1≤2/((q:ℚ)-1) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    have qlo : 2048≤q := by omega
    have cap := sub_le_sub_right (merged_bounds q qlo).2 1
    have qq : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    have z : (q:ℚ)-1≠0 := by linarith
    apply cap.trans_eq
    field_simp
    ring
  have h := weighted_fiber (L:=6302) (K:=12) (by decide) (by decide : 6302≤6841)
    Q k (fun q => merged q-1) charge nonneg shape early late
  have up := mul_le_mul_of_nonneg_left charge_total (by norm_num : 0≤(6302:ℚ)/(6302-1)*(1/6841))
  exact h.trans (up.trans_eq (by ring))

end Erdos1052Chain6841

/-
# A distinguished prime part saves a fixed amount of terminal mass

This extends the local PartsBudget grouping, built on @drdedge's #43421
Euler bound and the smooth reciprocal estimates. The distinguished prime
belongs to the kernel, not necessarily to the observed odd parts. Completing
the nonnegative prime-part majorant to the full kernel retains the saving
without postulating that any terminal leaf has that odd part.
-/
namespace Erdos1052SmoothParts
open Finset

theorem aggregate_parts_exception {N U : Finset ℕ} {z : ℕ} {a b c : ℚ}
    (f : ℕ → ℚ) (pr : ∀ p∈N,p.Prime) (hz : z∈N)
    (good : ∀ u∈U,2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (pf : ∀ u∈U,u.Prime → u≠z → f u≤a*(1/(u:ℚ)))
    (special : z∈U → f z≤b*(1/(z:ℚ)))
    (cf : ∀ u∈U,¬u.Prime → f u≤c*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ a*eulerMass N-(a-b)*(1/(z:ℚ))+c*(eulerMass N)^2 := by
  classical
  let P := U.filter Nat.Prime
  let C := U.filter (fun u => ¬u.Prime)
  let g (u : ℕ) : ℚ := if u=z then b*(1/(u:ℚ)) else a*(1/(u:ℚ))
  have pn : P⊆N := fun u hu => by
    obtain ⟨inside,prime⟩ := mem_filter.mp hu
    exact (good u inside).2 u prime dvd_rfl
  have nr : (∑ p∈N,1/(p:ℚ)) ≤ eulerMass N :=
    nontrivial_smooth_recip pr (fun p hp => ⟨(pr p hp).two_le,fun r hr hd => by
      rwa [(Nat.prime_dvd_prime_iff_eq hr (pr p hp)).mp hd]⟩)
  have non : 0≤∑ p∈N,1/(p:ℚ) := sum_nonneg (fun _ _ => by positivity)
  have gg (u : ℕ) : g u = a*(1/(u:ℚ)) +
      (if u=z then (b-a)*(1/(u:ℚ)) else 0) := by
    by_cases h : u=z <;> simp only [g, h, if_true, if_false] <;> ring
  have sumg : (∑ u∈N,g u) = a*(∑ u∈N,1/(u:ℚ))-(a-b)*(1/(z:ℚ)) := by
    simp_rw [gg]
    rw [sum_add_distrib,←mul_sum,sum_ite_eq',if_pos hz]
    ring
  have pb : (∑ u∈P,f u) ≤ a*eulerMass N-(a-b)*(1/(z:ℚ)) := calc
    _ ≤ ∑ u∈P,g u := sum_le_sum (fun u hu => by
      obtain ⟨inside,prime⟩ := mem_filter.mp hu
      by_cases he : u=z
      · subst u
        simpa only [g,if_pos rfl] using special inside
      · simpa only [g,if_neg he] using pf u inside prime he)
    _ ≤ ∑ u∈N,g u := sum_le_sum_of_subset_of_nonneg pn (fun u _ _ => by
      dsimp [g]
      split_ifs <;> positivity)
    _ ≤ _ := by rw [sumg]; exact sub_le_sub_right (mul_le_mul_of_nonneg_left nr ha) _
  have ca : (∑ u∈C,1/(u:ℚ)) ≤ (eulerMass N)^2 := by
    have bound := composite_smooth_recip (N:=N) (U:=C) pr (fun u hu => by
      obtain ⟨inside,notprime⟩ := mem_filter.mp hu
      exact ⟨(good u inside).1,notprime,(good u inside).2⟩)
    exact bound.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right nr (non.trans nr))
  have cb : (∑ u∈C,f u) ≤ c*(eulerMass N)^2 := calc
    _ ≤ ∑ u∈C,c*(1/(u:ℚ)) :=
      sum_le_sum (fun u hu => cf u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left ca hc
  rw [←sum_filter_add_sum_filter_not U Nat.Prime f]
  exact add_le_add pb cb

theorem nine_6841_cost {N U : Finset ℕ} (f : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (marked : 6841∈N)
    (good : ∀ u∈U,2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097) (size : 9≤N.card)
    (pf : ∀ u∈U,u.Prime → u≠6841 → f u≤(313/250)*(6302/6301)*(1/(u:ℚ)))
    (special : 6841∈U → f 6841≤(114/100)*(6302/6301)*(1/6841))
    (cf : ∀ u∈U,¬u.Prime → f u≤(4/3)*(18906/18902)*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ 916/5000000 := by
  have bound := aggregate_parts_exception f pr marked good
    (by norm_num) (by norm_num) (by norm_num) pf special cf
  have eu := KernelRestriction.euler_bound adm fat
  have us : eulerMass N≤4/(2097*12) := by
    apply eu.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have sz : (9:ℚ)≤N.card := by exact_mod_cast size
    linarith only [sz]
  have nn : 0≤eulerMass N := by
    simpa using nontrivial_smooth_recip (U:=∅) pr (by simp)
  have sq := pow_le_pow_left₀ nn us 2
  apply bound.trans
  calc
    _ ≤ (313/250)*(6302/6301)*(4/(2097*12)) -
        ((313/250)*(6302/6301)-(114/100)*(6302/6301))*(1/6841) +
        (4/3)*(18906/18902)*(4/(2097*12))^2 :=
      add_le_add
        (sub_le_sub_right (mul_le_mul_of_nonneg_left us (by norm_num)) _)
        (mul_le_mul_of_nonneg_left sq (by norm_num))
    _ ≤ _ := by norm_num

end Erdos1052SmoothParts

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


theorem nine_6841_leaf_budget {N L : Finset ℕ} (β : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6302≤z)
    (adm : ∀ z∈N,N.card+3≤z) (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097)
    (size : 9≤N.card) (marked : 6841∈N) (odd : ∀ q∈L,2∣q+1)
    (bounds : ∀ q∈L, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (terminal : ∀ q∈L,(q+1)%3=2 ∧ oddPart q≠1 ∧
      ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N)
    (primeFiber : ∀ z∈N, z≠6841 → ∀ Q⊆L, (∀ q∈Q, oddPart q=z) →
      (∑ q∈Q,(β q-1)) ≤ (313/250)*(6302/6301)*(1/(z:ℚ)))
    (specialFiber : ∀ Q⊆L, (∀ q∈Q,oddPart q=6841) →
      (∑ q∈Q,(β q-1)) ≤ (114/100)*(6302/6301)*(1/6841)) :
    (∑ q∈L,(β q-1)) ≤ 916/5000000 := by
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
  have prime (u : ℕ) (hu : u∈U) (hp : u.Prime) (hne : u≠6841) :
      F u ≤ (313/250)*(6302/6301)*(1/(u:ℚ)) :=
    primeFiber u ((shape u hu).2 u hp dvd_rfl) hne (Q u) (filter_subset ..)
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
  have special : 6841∈U → F 6841≤(114/100)*(6302/6301)*(1/6841) := by
    intro _
    exact specialFiber (Q 6841) (filter_subset ..) (fun q hq => (mem_filter.mp hq).2)
  have total := nine_6841_cost F pr marked shape adm fat size prime special comp
  have sumid := sum_fiberwise_of_maps_to (s:=L) (t:=U) (g:=oddPart)
    (fun q hq => mem_image_of_mem _ hq) (fun q => β q-1)
  exact sumid ▸ total


end Erdos1052SmoothParts

/-
Actual terminal bound for a nine-prime kernel containing 6841. The terminal
partition and ordinary period-105 estimates follow TenPeriodicLeaf; the
exceptional price uses the separately checked four-parent chain at 6841.
The affine kernel aggregation budgets the marked prime even if its fiber is empty.
-/
namespace Erdos1052SmoothParts
open Finset Erdos1052PeriodicPaths PeriodicPrimeCoefficient Erdos1052Chain6841

theorem nine_6841_actual_leaf_budget {N L : Finset ℕ}
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6302≤z) (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097) (size : 9≤N.card)
    (marked : 6841∈N)
    (leafPr : ∀ q∈L,q.Prime ∧ q≠2)
    (five : ∀ q∈L,5∣q+1 → q=19) (seven : ∀ q∈L,7∣q+1 → q=223)
    (term : ∀ q∈L,(q+1)%3=2 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
      ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈N) :
    (∑ q∈L,(merged q-1)) ≤ 916/5000000 := by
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
  have bounds (q) (hq : q∈L) : 1 ≤ merged q ∧ merged q ≤ ((q:ℚ)+1)/(q-1) := by
    have h := merged_bounds q (qlo q hq)
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans h.1,h.2⟩
  apply nine_6841_leaf_budget merged pr floor adm fat size marked even bounds term
  · intro z hz _ Q hQ he
    apply Erdos1052PrimeFibers.periodic_prime_fiber_6302 (pr z hz) (floor z hz)
      Q (fun q => (q+1).factorization 2) merged (shape hQ he)
      (fun q hq => eligible q (hQ hq))
    · intro q _
      have cap := sub_le_sub_right (min_le_left (periodicWeight q) (weight q)) 1
      change merged q-1≤_ at cap
      apply cap.trans_eq
      dsimp only [periodicWeight]
      ring
    · intro q hq
      have l := qlo q (hQ hq)
      have h := (merged_bounds q l).2
      have lo : (2:ℚ)≤q := by exact_mod_cast (show 2≤q by omega)
      have d : (q:ℚ)-1≠0 := by linarith
      have eq : ((q:ℚ)+1)/(q-1)-1=2/(q-1) := by field_simp; ring
      exact (sub_le_sub_right h 1).trans_eq eq
  · intro Q hQ he
    exact special_prime_fiber Q (fun q => (q+1).factorization 2) (shape hQ he)
      (fun q hq => (leafPr q (hQ hq)).1) (fun q hq => eligible q (hQ hq))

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
open Finset KernelRestriction Erdos1052SmoothParts
theorem nine_excludes_6841 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 9)
     (marked : 6841∈S) : False := by
  apply nine_impossible_of_periodic h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha hcard
    Erdos1052Chain6841.merged Erdos1052Chain6841.merged_bounds
  · intro P hP ker T3 T5 T7 p hp c hc cut d least
    exact Erdos1052Chain6841.merged_step hP (fun z hz => (by decide : 2048≤6302).trans (ker z hz))
      T3 T5 T7 hp hc cut d least
  · intro hN fat size _ L hL T5 T7 terminals
    have lo (z) (hz : z∈S) : 6302≤z := by
      have bound := kernel_min_card hN fat z hz
      clear * - bound hcard
      omega
    exact (nine_6841_actual_leaf_budget (fun z hz => (hN z hz).1) lo (fun z hz => (hN z hz).2.2)
      fat size marked hL T5 T7 terminals).trans (by norm_num)

end Erdos1052HighCardinality
