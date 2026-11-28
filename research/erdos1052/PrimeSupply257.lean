import TwoNonseedPrimes

/-!
# Dyadic valuations of simple prime suppliers

Let n be unitary perfect and suppose its dyadic exponent a is even and
at least three. For distinct simple supported primes q and r with a common
supplier p that is a proper divisor of the dyadic seed, write t and u for
the exponents of two in q+1 and r+1. If q and r are at least seven, then
t+u+min(t,u) ≤ a and 4(t+u) ≤ 3a+1. A separate theorem in the
sole-repeated-257 family finds another nonseed supplier whenever the
charge of q exceeds (a+1)/2.

The component product identity is due to @adammcarter. The seed
divisibility estimate for a single prime also appears in the proof of
PR #43763. The joint estimate uses both divisibilities simultaneously.
-/

/- For a linear shift of an actual divisor of the binary seed, a large
dyadic charge is incompatible with the size of the complementary cofactor.
The one-prime estimate extracts the quantitative inequality in PR #43763. -/

namespace Erdos1052Supply

theorem linear_seed_charge_sharp {a t p q : ℕ}
    (ha : 3 ≤ a) (htle : t ≤ a) (ht : 2^t ∣ q+1)
    (hp : 5 ≤ p) (hpodd : Odd p) (hpseed : p ∣ 2^a+1)
    (hfeeds : q ∣ p+1) (hq : 3 ≤ q) (hqodd : Odd q) : 2*t ≤ a+1 := by
  obtain ⟨R,hR⟩ := hpseed
  obtain ⟨S,hS⟩ := hfeeds
  have hRpos : 0 < R := Nat.pos_of_ne_zero (by rintro rfl; simp at hR)
  have hSpos : 0 < S := Nat.pos_of_ne_zero (by rintro rfl; simp at hS)
  have hS2 : 2 ≤ S := by
    by_contra! h
    have hs : S=1 := by omega
    rw [hs, mul_one] at hS
    obtain ⟨x,hx⟩ := hpodd
    obtain ⟨y,hy⟩ := hqodd
    omega
  have hbal : R*(S+1)+1+2^a = (q+1)*(R*S) := by
    calc
      _ = R*(S+1) + p*R := by omega
      _ = R*S + (p+1)*R := by ring
      _ = _ := by rw [hS]; ring
  have hd : 2^t ∣ R*(S+1)+1 := by
    have h := dvd_mul_of_dvd_left ht (R*S)
    rw [← hbal] at h
    exact (Nat.dvd_add_iff_left (pow_dvd_pow 2 htle)).mpr h
  have h1 := Nat.le_of_dvd (by omega : 0 < R*(S+1)+1) hd
  have h2 := Nat.le_of_dvd (by omega : 0 < q+1) ht
  have hbig := Nat.mul_le_mul_left R hS2
  have h3 : R*(S+1)+1 ≤ 2*(R*S) := by nlinarith
  have h4 : 3*(q+1) ≤ 4*q := by omega
  have h5 : 5*R ≤ 2^a+1 := by rw [hR]; exact Nat.mul_le_mul_right R hp
  have h6 : R*S*q = 2^a+1+R := by
    calc
      _ = (q*S)*R := by ring
      _ = _ := by rw [← hS, add_mul, one_mul, ← hR]
  have h7 : 8 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have h8 : 15*2^(2*t) ≤ 40*(R*S*q) := calc
    _ = 5*(2^t*(3*2^t)) := by rw [two_mul, pow_add]; ring
    _ ≤ 5*((2*(R*S))*(4*q)) := Nat.mul_le_mul_left 5 (Nat.mul_le_mul
      (h1.trans h3) ((Nat.mul_le_mul_left 3 h2).trans h4))
    _ = _ := by ring
  rw [h6] at h8
  have hstrict : 2^(2*t) < 2^(a+2) := by rw [pow_add]; norm_num; omega
  have hlt : 2*t < a+2 := by
    by_contra! h
    exact hstrict.not_ge (Nat.pow_le_pow_right (by decide) h)
  omega

end Erdos1052Supply

namespace Erdos1052Supply

theorem two_linear_seed_charge {a t u p q r R S : ℕ}
    (ha : 3 ≤ a) (hp : 5 ≤ p) (hq : 7 ≤ q) (hr : 7 ≤ r)
    (hR : 2 ≤ R) (hS : 2 ≤ S)
    (ht : 2 ^ t ∣ q + 1) (hu : 2 ^ u ∣ r + 1)
    (hta : t ≤ a) (hua : u ≤ a)
    (hseed : p * R = 2 ^ a + 1) (hshift : p + 1 = S * q * r) :
    t + u + min t u ≤ a := by
  let h := min t u
  have hht : h ≤ t := min_le_left _ _
  have hhu : h ≤ u := min_le_right _ _
  have hha : h ≤ a := by simpa using le_min (hht.trans hta) (hhu.trans hua)
  have hdq : 2 ^ h ∣ q + 1 := (pow_dvd_pow 2 hht).trans ht
  have hdr : 2 ^ h ∣ r + 1 := (pow_dvd_pow 2 hhu).trans hu
  have hdqI : (2 : ℤ) ^ h ∣ (q : ℤ) + 1 := by exact_mod_cast hdq
  have hdrI : (2 : ℤ) ^ h ∣ (r : ℤ) + 1 := by exact_mod_cast hdr
  have hqrI : (2 : ℤ) ^ h ∣ (q : ℤ) * r - 1 := by
    have heq : (q : ℤ) * r - 1 = ((q : ℤ) + 1) * ((r : ℤ) + 1) -
        (((q : ℤ) + 1) + ((r : ℤ) + 1)) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_left hdqI ((r : ℤ) + 1)) (dvd_add hdqI hdrI)
  have hbalance : R * S * q * r = 2 ^ a + 1 + R := by
    calc
      _ = (S * q * r) * R := by ring
      _ = (p + 1) * R := by rw [hshift]
      _ = _ := by rw [add_mul, hseed]; ring
  have hbalanceI : (R : ℤ) * S * q * r = (2 : ℤ) ^ a + 1 + R := by
    exact_mod_cast hbalance
  have hm : 2 ^ h < R * S := by
    have hdA : (2 : ℤ) ^ h ∣ (2 : ℤ) ^ a := pow_dvd_pow 2 hha
    have hD := dvd_sub hdA (dvd_mul_of_dvd_right hqrI ((R : ℤ) * S))
    have heq : (2 : ℤ) ^ a - (R : ℤ) * S * ((q : ℤ) * r - 1) =
        (R : ℤ) * S - R - 1 := by nlinarith [hbalanceI]
    rw [heq] at hD
    have hRI : (2 : ℤ) ≤ R := by exact_mod_cast hR
    have hSI : (2 : ℤ) ≤ S := by exact_mod_cast hS
    have hDpos : 0 < (R : ℤ) * S - R - 1 := by nlinarith
    have hle := Int.le_of_dvd hDpos hD
    have : (2 : ℤ) ^ h < (R : ℤ) * S := by linarith
    exact_mod_cast this
  have htbound : 2 ^ t ≤ q + 1 := Nat.le_of_dvd (by omega) ht
  have hubound : 2 ^ u ≤ r + 1 := Nat.le_of_dvd (by omega) hu
  have hpower : 2 ^ (t + u) ≤ (q + 1) * (r + 1) := by
    rw [pow_add]
    exact Nat.mul_le_mul htbound hubound
  have hlarge : 2 ^ (t + u + h) < R * S * ((q + 1) * (r + 1)) := by
    calc
      _ = 2 ^ (t + u) * 2 ^ h := pow_add _ _ _
      _ < 2 ^ (t + u) * (R * S) := Nat.mul_lt_mul_of_pos_left hm (by positivity)
      _ ≤ ((q + 1) * (r + 1)) * (R * S) := Nat.mul_le_mul_right _ hpower
      _ = _ := by ring
  have hqr : 49 * ((q + 1) * (r + 1)) ≤ 64 * (q * r) := by
    have hq' : 7 * (q + 1) ≤ 8 * q := by omega
    have hr' : 7 * (r + 1) ≤ 8 * r := by omega
    nlinarith [Nat.mul_le_mul hq' hr']
  have hscaled : 49 * 2 ^ (t + u + h) < 64 * (R * S * q * r) := by
    have h1 := Nat.mul_lt_mul_of_pos_left hlarge (by decide : 0 < 49)
    have h2 := Nat.mul_le_mul_left (R * S) hqr
    nlinarith
  have hRbound : 5 * R ≤ 2 ^ a + 1 := by
    rw [← hseed]
    exact Nat.mul_le_mul_right R hp
  rw [hbalance] at hscaled
  have h2a : 8 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hlast : 2 ^ (t + u + h) < 2 ^ (a + 1) := by
    rw [pow_succ]
    omega
  have hlt : t + u + h < a + 1 := by
    by_contra! hn
    exact hlast.not_ge (Nat.pow_le_pow_right (by decide) hn)
  dsimp [h] at hlt
  omega

end Erdos1052Supply

namespace Erdos1052Supply

/-- Two odd prime charges sharing a linear seed donor satisfy a joint
ceiling whenever the seed has a nontrivial complementary factor. -/
theorem paired_seed_charge_ceiling {a t u p q r R S : ℕ}
    (ha : 3 ≤ a) (hp : 5 ≤ p) (hpodd : Odd p)
    (hq : 7 ≤ q) (hqo : Odd q) (hr : 7 ≤ r) (hro : Odd r)
    (hR : 2 ≤ R) (hS : 2 ≤ S)
    (ht : 2^t ∣ q+1) (hu : 2^u ∣ r+1) (hta : t ≤ a) (hua : u ≤ a)
    (seed : p*R=2^a+1) (shift : p+1=S*q*r) :
    4*(t+u) ≤ 3*a+1 := by
  have joint := two_linear_seed_charge ha hp hq hr hR hS ht hu hta hua seed shift
  have ps : p ∣ 2^a+1 := ⟨R,seed.symm⟩
  have qs : q ∣ p+1 := ⟨S*r, by rw [shift]; ring⟩
  have rs : r ∣ p+1 := ⟨S*q, by rw [shift]; ring⟩
  have qt := linear_seed_charge_sharp ha hta ht hp hpodd ps qs (by omega) hqo
  have rt := linear_seed_charge_sharp ha hua hu hp hpodd ps rs (by omega) hro
  rcases le_total t u with h | h
  · rw [min_eq_left h] at joint
    omega
  · rw [min_eq_right h] at joint
    omega

end Erdos1052Supply

namespace Erdos1052Supply

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- A simple odd component has charge at most `a` when another odd prime is
supported. This is a direct consequence of the actual UPN product identity. -/
theorem simple_charge_le_binary {n q r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hqe : n.factorization q = 1)
    (hr : r ∈ n.primeFactors) (hrOdd : Odd r) (hqr : q ≠ r) :
    padicValNat 2 (q + 1) ≤ n.factorization 2 := by
  have hb := congrArg (fun m : ℕ => m.factorization 2) (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun _ _ => by omega),
    Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply] at hb
  have hlo : 1 ≤ (1 + r ^ n.factorization r).factorization 2 := by
    rw [Nat.factorization_def _ Nat.prime_two]
    exact (padicValNat_dvd_iff_le (by omega)).mp
      (by simpa [Nat.add_comm] using (show Odd (r ^ n.factorization r) from hrOdd.pow).add_one.two_dvd)
  have hsub : ({q, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => Nat.zero_le ((1 + p ^ n.factorization p).factorization 2))
  rw [Finset.sum_pair hqr, hqe, pow_one,
    Nat.factorization_def (1 + q) Nat.prime_two] at hs
  have htwo : Nat.factorization 2 2 = 1 := by norm_num [Nat.factorization_def _ Nat.prime_two]
  rw [htwo] at hb
  rw [Nat.add_comm 1 q] at hs
  omega

/-- An overlarge dyadic charge must receive an actual linear supply from a
simple prime outside the binary seed in the sole-repeated-257 family. -/
theorem high_charge_nonseed_supplier {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257)
    (ha : 3 ≤ n.factorization 2) (haEven : Even (n.factorization 2))
    (he257 : Even (n.factorization 257))
    (hqmem : q ∈ n.primeFactors) (hqlo : 7 ≤ q)
    (hqe : n.factorization q = 1)
    (hqseed : ¬ q ∣ 2 ^ n.factorization 2 + 1)
    (hhigh : n.factorization 2 + 1 < 2 * padicValNat 2 (q + 1)) :
    ∃ r ∈ n.primeFactors \ seedPrimes n,
      r ≠ 2 ∧ r ≠ 257 ∧ n.factorization r = 1 ∧
      q ∣ r + 1 ∧ 2 * q ≤ r + 1 := by
  have hqp := Nat.prime_of_mem_primeFactors hqmem
  have hqOdd := hqp.odd_of_ne_two (by omega : q ≠ 2)
  have h257 := (hsingle 257).mpr rfl
  have h257n : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h257.1, (dvd_pow_self 257 (by decide : 2 ≠ 0)).trans h257.2.2, hn.2.ne'⟩
  have hq257 : q ≠ 257 := by
    intro h
    have he := (h257.1.pow_dvd_iff_le_factorization hn.2.ne').mp h257.2.2
    rw [← h, hqe] at he
    omega
  have ht := simple_charge_le_binary hn hqmem hqe h257n (by decide) hq257
  have hq4 : q % 4 = 3 := by
    have ht2 : 2 ≤ padicValNat 2 (q + 1) := by omega
    have hd : 4 ∣ q + 1 := (pow_dvd_pow 2 ht2).trans pow_padicValNat_dvd
    omega
  have hd : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqmem) 2
  obtain ⟨r, hr, hfeed⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hd
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hqseed (by simpa only [Nat.add_comm] using hfeed)
  have hr257 : r ≠ 257 := by
    rintro rfl
    have hm := mod_four_of_dvd_one_add_pow_even hqp (by omega) he257 hfeed
    omega
  have hre : n.factorization r = 1 := by
    have hpos := hrp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hle : n.factorization r < 2 := by
      by_contra! h
      exact hr257 ((hsingle r).mp ⟨hrp, hr2,
        (hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
    omega
  have hfeed' : q ∣ r + 1 := by simpa [hre, Nat.add_comm] using hfeed
  have hrOdd := hrp.odd_of_ne_two hr2
  have hrseed : r ∉ seedPrimes n := by
    intro hm
    obtain ⟨_, _, hdseed⟩ := Finset.mem_filter.mp hm
    have hr4 := mod_four_of_dvd_one_add_pow_even hrp hr2 haEven
      (by simpa only [Nat.add_comm] using hdseed)
    have hrlo : 5 ≤ r := by have := hrp.two_le; omega
    have h := linear_seed_charge_sharp ha ht pow_padicValNat_dvd hrlo hrOdd
      hdseed hfeed' (by omega) hqOdd
    omega
  refine ⟨r, Finset.mem_sdiff.mpr ⟨hr, hrseed⟩, hr2, hr257, hre, hfeed', ?_⟩
  have htwo : 2 ∣ r + 1 := hrOdd.add_one.two_dvd
  exact Nat.le_of_dvd (by omega) (hqOdd.coprime_two_left.mul_dvd_of_dvd_of_dvd htwo hfeed')

end Erdos1052Supply

namespace Erdos1052Supply

/-- Two distinct simple primes with a common proper seed divisor as
supplier obey both joint charge bounds, independent of other suppliers. -/
theorem paired_supported_charges {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 3 ≤ n.factorization 2) (haEven : Even (n.factorization 2))
    (hp : p ∈ seedPrimes n) (hproper : p < 2^(n.factorization 2)+1)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hqr : q ≠ r)
    (hq7 : 7 ≤ q) (hr7 : 7 ≤ r) (hqe : n.factorization q = 1)
    (hre : n.factorization r = 1) (hfq : q ∣ p+1) (hfr : r ∣ p+1) :
    let a := n.factorization 2
    let t := padicValNat 2 (q+1)
    let u := padicValNat 2 (r+1)
    t+u+min t u ≤ a ∧ 4*(t+u) ≤ 3*a+1 := by
  obtain ⟨hpn, hp2, hpd⟩ := Finset.mem_filter.mp hp
  have hpP := Nat.prime_of_mem_primeFactors hpn
  have hpO := hpP.odd_of_ne_two hp2
  have hp5 : 5 ≤ p := by have := seed_prime_mod_four haEven hp; have := hpP.two_le; omega
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hrP := Nat.prime_of_mem_primeFactors hr
  have hqO := hqP.odd_of_ne_two (by omega : q ≠ 2)
  have hrO := hrP.odd_of_ne_two (by omega : r ≠ 2)
  have ht := simple_charge_le_binary hn hq hqe hr hrO hqr
  have hu := simple_charge_le_binary hn hr hre hq hqO hqr.symm
  obtain ⟨R, hR⟩ := hpd
  have hR2 : 2 ≤ R := by
    by_contra! h
    have : R = 0 ∨ R = 1 := by omega
    rcases this with h | h <;> simp_all
  have hprod := (Nat.coprime_primes hqP hrP).mpr hqr
  obtain ⟨S, hS⟩ := hprod.mul_dvd_of_dvd_of_dvd hfq hfr
  have hS2 : 2 ≤ S := by
    by_contra! h
    rcases (by omega : S = 0 ∨ S = 1) with h | h
    · simp [h] at hS
    · rw [h, mul_one] at hS
      have he := hpO.add_one.two_dvd
      have ho := (hqO.mul hrO).not_two_dvd_nat
      exact ho (hS ▸ he)
  have hs : p+1=S*q*r := by rw [hS]; ring
  exact ⟨two_linear_seed_charge ha hp5 hq7 hr7 hR2 hS2
    pow_padicValNat_dvd pow_padicValNat_dvd ht hu hR.symm hs,
    paired_seed_charge_ceiling ha hp5 hpO hq7 hqO hr7 hrO hR2 hS2
      pow_padicValNat_dvd pow_padicValNat_dvd ht hu hR.symm hs⟩

end Erdos1052Supply
