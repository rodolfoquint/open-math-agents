import SupplyCuts
import TwoNonseedPrimes

/-! Explicit bounds for bounded support, using the small-component argument
of @justusklocke-cloud (PR #19978).

For stronger known size bounds for unitary perfect numbers with a prescribed
number of distinct prime factors, see Takeshi Goto, "Upper Bounds for Unitary
Perfect Numbers and Unitary Harmonic Numbers", Rocky Mountain Journal of
Mathematics 37(5) (2007), 1557-1576,
https://doi.org/10.1216/rmjm/1194275935.
The elementary component estimate below is supporting formal infrastructure,
not a new claim of bounded-support finiteness or an improvement of Goto's bound.
-/

namespace Erdos1052SmallSupport
open scoped BigOperators

private theorem product_ratios {s : Finset ℕ} {f : ℕ → ℕ}
    (hf : ∀ i ∈ s, 0 < f i) :
    (∏ i ∈ s, (1 + (1 : ℚ) / f i)) =
    (∏ i ∈ s, (f i + 1 : ℕ) : ℕ) / ((∏ i ∈ s, f i : ℕ) : ℚ) := by
  push_cast
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hi0 : (f i : ℚ) ≠ 0 := by exact_mod_cast (hf i hi).ne'
  field_simp

private theorem one_add_pow_upper {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : 0 ≤ (2 : ℚ) ^ k - 1 := by
      exact sub_nonneg.mpr (one_le_pow₀ (by norm_num) (n := k))
    rw [pow_succ, pow_succ (2 : ℚ)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith [mul_nonneg hC (mul_nonneg hx0 (sub_nonneg.mpr hx1))]

private theorem exists_small_component {s : Finset ℕ} {f : ℕ → ℕ} {D m k : ℕ}
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 < f i) (hk : s.card ≤ k)
    (hm : 0 < m) (hmD : m ≤ D)
    (hdiv : (∏ i ∈ s, f i) ∣ m * ∏ i ∈ s, (f i + 1)) :
    ∃ i ∈ s, f i ≤ D * 2 ^ k := by
  classical
  by_contra! hlarge
  let T := D * 2 ^ k
  let x : ℚ := 1 / ((T : ℚ) + 1)
  have hT : (T : ℚ) + 1 > 0 := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by
    dsimp [x]
    rw [div_le_iff₀ hT]
    have : (0 : ℚ) ≤ T := by positivity
    linarith
  have hup : ∀ i ∈ s, (1 + (1 : ℚ) / f i) ≤ 1 + x := by
    intro i hi
    have h : T + 1 ≤ f i := by have := hlarge i hi; omega
    have hq : (T : ℚ) + 1 ≤ f i := by exact_mod_cast h
    exact add_le_add_right (one_div_le_one_div_of_le hT hq) 1
  have hprod := Finset.prod_le_prod
    (fun i _ => show 0 ≤ (1 + (1 : ℚ) / f i) by positivity) hup
  rw [Finset.prod_const] at hprod
  have hcard : (1 + x) ^ s.card ≤ (1 + x) ^ k :=
    pow_le_pow_right₀ (by linarith) hk
  have hlo : (1 : ℚ) < ∏ i ∈ s, (1 + (1 : ℚ) / f i) := by
    obtain ⟨i, hi⟩ := hs
    have hfi : (0 : ℚ) < f i := by exact_mod_cast hf i hi
    have hfactor : (1 : ℚ) < 1 + (1 : ℚ) / f i := by
      have : 0 < (1 : ℚ) / f i := by positivity
      linarith
    rw [← Finset.mul_prod_erase s (fun j => 1 + (1 : ℚ) / f j) hi]
    have hrest : (1 : ℚ) ≤ ∏ j ∈ s.erase i, (1 + (1 : ℚ) / f j) :=
      Finset.one_le_prod fun j _ => by
        have : 0 ≤ (1 : ℚ) / f j := by positivity
        linarith
    exact hfactor.trans_le (le_mul_of_one_le_right (by positivity) hrest)
  obtain ⟨w, hw⟩ := hdiv
  have hP : 0 < ∏ i ∈ s, f i := Finset.prod_pos hf
  have hwQ : (m : ℚ) * (∏ i ∈ s, (1 + (1 : ℚ) / f i)) = w := by
    rw [product_ratios hf, ← mul_div_assoc]
    have hPq : (0 : ℚ) < ((∏ i ∈ s, f i : ℕ) : ℚ) := by exact_mod_cast hP
    apply (div_eq_iff hPq.ne').mpr
    exact_mod_cast hw.trans (mul_comm _ _)
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm
  have hlower : m < w := by
    exact_mod_cast (show (m : ℚ) < w by
      rw [← hwQ]
      exact lt_mul_of_one_lt_right hmQ hlo)
  have hupper : (w : ℚ) < (m : ℚ) + 1 := by
    rw [← hwQ]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (hprod.trans (hcard.trans (one_add_pow_upper hx0 hx1 k))) hmQ.le)
    have hdQ : (m : ℚ) ≤ D := by exact_mod_cast hmD
    have hTd : (T : ℚ) = (D : ℚ) * (2 : ℚ) ^ k := by dsimp [T]; push_cast; rfl
    have hpow : (0 : ℚ) ≤ (2 : ℚ) ^ k := by positivity
    have hh : (m : ℚ) * ((2 : ℚ) ^ k - 1) < (T : ℚ) + 1 := by
      rw [hTd]
      nlinarith [mul_nonneg (sub_nonneg.mpr hdQ) hpow]
    dsimp [x]
    rw [mul_one_div, mul_add, mul_one, ← mul_div_assoc, add_lt_add_iff_left, div_lt_iff₀ hT]
    simpa using hh
  have : w < m + 1 := by exact_mod_cast hupper
  omega


end Erdos1052SmallSupport
namespace Erdos1052SmallSupport

/-- If at most j components remain and the external multiplier is at most
2^d, each component is bounded by an explicit power of two. -/
theorem component_bound {K j d m : ℕ} {s : Finset ℕ} {f : ℕ → ℕ}
    (hj : j ≤ K) (hc : s.card ≤ j) (hf : ∀ i ∈ s, 0 < f i)
    (hm : 0 < m) (hD : m ≤ 2^d)
    (hdiv : (∏ i ∈ s, f i) ∣ m * ∏ i ∈ s, (f i + 1)) :
    ∀ i ∈ s, f i ≤ 2^((d+K+1)*2^j) := by
  classical
  induction j generalizing s d m with
  | zero => simp [Finset.card_eq_zero.mp (Nat.le_zero.mp hc)]
  | succ j ih =>
    intro i hi
    obtain ⟨x, hx, hsmall⟩ := exists_small_component (show s.Nonempty from ⟨i, hi⟩)
      hf hc hm hD hdiv
    have hxpow : f x ≤ 2^(d+(j+1)) := by simpa only [pow_add] using hsmall
    have hJ : d+(j+1) ≤ (d+K+1)*2^(j+1) := calc
      _ ≤ d+K+1 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by positivity)
    by_cases he : i = x
    · exact he ▸ hxpow.trans (Nat.pow_le_pow_right (by decide) hJ)
    · have hplus : f x + 1 ≤ 2^(d+K+1) := by
        have hz := hxpow.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d+(j+1) ≤ d+K))
        have hpos : 0 < 2^(d+K) := by positivity
        rw [pow_succ]
        omega
      have hD' : m * (f x+1) ≤ 2^(2*d+K+1) := calc
        _ ≤ 2^d * 2^(d+K+1) := Nat.mul_le_mul hD hplus
        _ = _ := by rw [← pow_add]; congr 1; omega
      have hd' : (∏ i ∈ s.erase x, f i) ∣
          (m * (f x + 1)) * ∏ i ∈ s.erase x, (f i + 1) := by
        rw [mul_assoc, Finset.mul_prod_erase s (fun i => f i+1) hx]
        exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset x s)).trans hdiv
      have hc' : (s.erase x).card ≤ j := by have := Finset.card_erase_add_one hx; omega
      have h := ih (d := 2*d+K+1) (m := m*(f x+1)) (by omega) hc'
        (fun y hy => hf y (Finset.mem_of_mem_erase hy)) (Nat.mul_pos hm (by omega)) hD' hd'
        i (Finset.mem_erase.mpr ⟨he, hi⟩)
      convert h using 2
      rw [pow_succ]
      ring

/-- Any unitary perfect number with at most K distinct prime factors has
dyadic exponent at most (K+1)2^K. -/
theorem binary_exponent_of_card {n K : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hk : n.primeFactors.card ≤ K) : n.factorization 2 ≤ (K+1)*2^K := by
  by_cases hTwo : 2 ∈ n.primeFactors
  · let f (p : ℕ) := p^n.factorization p
    have hprod : (∏ i ∈ n.primeFactors, f i) = n := Nat.prod_factorization_pow_eq_self hn.2.ne'
    have hplus : (∏ i ∈ n.primeFactors, (f i+1))=2*n := by
      simpa only [f, Nat.add_comm] using OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hd : (∏ i ∈ n.primeFactors, f i) ∣ 1 * ∏ i ∈ n.primeFactors, (f i+1) := by
      rw [hprod, hplus, one_mul]
      exact dvd_mul_left _ _
    have h := component_bound (K := K) (j := K) (d := 0) (Nat.le_refl _) hk
      (fun i hi => pow_pos (Nat.prime_of_mem_primeFactors hi).pos _)
      (by decide : 0 < 1) (by decide : 1 ≤ 2^0) hd 2 hTwo
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    simpa [f] using h
  · have h0 : n.factorization 2 = 0 := by
      rw [Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hTwo)]
    omega

end Erdos1052SmallSupport


namespace Erdos1052Supply

/-- Few seed primes and few nonseed primes together bound the entire support. -/
theorem few_seed_bound {n k J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hP : (seedPrimes n).card ≤ k) (hQ : (n.primeFactors.erase 2 \ seedPrimes n).card ≤ k) :
    n.factorization 2 + 1 ≤ 2^(k+1)*(2^(2^(k+1))+J+4*k+2) := by
  have hpSub : seedPrimes n ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpn,hp2,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_erase.mpr ⟨hp2,hpn⟩
  have hs := Finset.card_sdiff_add_card_eq_card hpSub
  have hcard : n.primeFactors.card ≤ 2*k+1 := by
    by_cases ht : 2 ∈ n.primeFactors
    · have := Finset.card_erase_add_one ht
      omega
    · rw [Finset.erase_eq_of_notMem ht] at hs hQ
      omega
  have h := Erdos1052SmallSupport.binary_exponent_of_card hn hcard
  have hsk : 2*k+2 ≤ 2^(k+1) := by
    have haux : ∀ j : ℕ, 2*j+2 ≤ 2^(j+1) := by
      intro j
      induction j with
      | zero => decide
      | succ j ih =>
        rw [pow_succ 2 (j+1)]
        omega
    exact haux k
  have hs1 : 2*k+1 ≤ 2^(k+1) := by omega
  have hbound : n.factorization 2 ≤ 2^(k+1)*2^(2^(k+1)) := by
    apply h.trans
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hs1)
  have hpos : 0 < 2^(k+1) := by positivity
  have hadd := Nat.mul_le_mul_left (2^(k+1))
    (by omega : 2^(2^(k+1)) + 1 ≤ 2^(2^(k+1))+J+4*k+2)
  rw [Nat.mul_add, Nat.mul_one] at hadd
  omega

/-- A proper subset of the seed prime factors leaves a nontrivial cofactor. -/
theorem unused_seed_factor {n : ℕ} {A : Finset ℕ} (hA : A ⊆ seedPrimes n)
    (hlt : A.card < (seedPrimes n).card) :
    ∃ t > 1, t*(∏ v ∈ A, v) = 2^n.factorization 2+1 := by
  obtain ⟨p, hp, hpA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hP : seedPrimes n ⊆ (2^n.factorization 2+1).primeFactors := by
    intro v hv
    obtain ⟨hvn, _, hd⟩ := Finset.mem_filter.mp hv
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hvn,hd,by positivity⟩
  have hIns : insert p A ⊆ (2^n.factorization 2+1).primeFactors :=
    Finset.insert_subset (hP hp) (hA.trans hP)
  have hd := (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hIns).trans
    (Nat.prod_primeFactors_dvd (2^n.factorization 2+1))
  rw [Finset.prod_insert hpA] at hd
  obtain ⟨x, hx⟩ := hd
  change 2^n.factorization 2+1 = (p * ∏ v ∈ A, v)*x at hx
  have hxpos : 0 < x := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hx; exact Nat.succ_ne_zero _ hx)
  have hp2 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  refine ⟨p*x, by nlinarith, ?_⟩
  rw [hx]
  ring

end Erdos1052Supply
