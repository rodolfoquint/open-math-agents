import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# The dyadic seed in the ordinary low Fermat branch

Suppose n is unitary perfect with a unique repeated odd prime z ≥ 7,
and the exponent of two is a = 2m with m odd. Every divisor of m is one
or three modulo eight. When z is two modulo three, its exponent in the
seed 4^m+1 is even. An ordinary component supplying z must supply a
square of z or have a successor divisible by 4z.

The product balance and uniqueness of simple suppliers come from the
registered reductions of problem 1052. The Aurifeuillean factorization,
coprimality proof and residue calculations are adapted from the proof
of even_mod8 in upstream PR #34025. That argument concerns a repeated
five of exponent two. Here a simple five and a possible second
residue-two prime give the obstruction for every divisor of m.
-/

namespace LowFermatSeed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

lemma square_of_second_residue {s z : ℕ} (hz : z.Prime) (hne : z ≠ 5)
    (hs : s % 3 = 2) (hz3 : z % 3 = 2) (h5 : 5 ∣ s) (hzs : z ∣ s)
    (hn25 : ¬ 25 ∣ s)
    (hres : ∀ q, q.Prime → q ∣ s → q % 3 = 2 → q = 5 ∨ q = z) : z^2 ∣ s := by
  have hcop : Nat.Coprime 5 z := (Nat.coprime_primes (by decide) hz).mpr (Ne.symm hne)
  obtain ⟨v,hv⟩ := hcop.mul_dvd_of_dvd_of_dvd h5 hzs
  have hv3 : v % 3 = 2 := by
    rw [hv, Nat.mul_mod, Nat.mul_mod 5 z, hz3] at hs
    norm_num at hs
    omega
  obtain ⟨q,hq,hqv,hq3⟩ := exists_prime_mod3 v hv3
  rcases hres q hq (hqv.trans (hv ▸ dvd_mul_left v (5*z))) hq3 with rfl | rfl
  · obtain ⟨k,hk⟩ := hqv
    exact (hn25 ⟨z*k,by rw [hv,hk]; ring⟩).elim
  · obtain ⟨k,hk⟩ := hqv
    exact ⟨5*k,by rw [hv,hk]; ring⟩

/-- The unitary balance specialized to a = 2m, m odd. Every ordinary
seed prime and every ordinary prime in a simple successor is supported.
Five already supplies the unique three and the seed supplies five. -/
lemma ordinary_support {n z m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : n.factorization 2 = 2*m) (hm : Odd m) :
    ∃ P : Finset ℕ,
      (∀ q, q ∈ P ↔ q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ z) ∧
      (∀ q, q.Prime → q ≠ 2 → q ≠ z → q ∣ 4^m+1 → q ∈ P) ∧
      (∀ p ∈ P, ∀ q, q.Prime → q ≠ 2 → q ≠ z → q ∣ p+1 → q ∈ P) ∧
      (∀ q ∈ P, q % 3 = 2 → q = 5) ∧
      (∀ q ∈ P, ¬ 5 ∣ q+1) ∧
      (∀ p ∈ P, ∀ q, q.Prime → q ≠ 2 → q ≠ z → ¬ q*q ∣ p+1) ∧
      (∀ p ∈ P, ∀ r ∈ P, ∀ q, q.Prime → q ≠ 2 → q ≠ z → q ∣ p+1 → q ∣ r+1 → p = r) ∧
      (∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ z) ∧
      (∀ q, q.Prime → q ≠ 2 → q ≠ z → q ∣ 4^m+1 → ∀ p ∈ P, ¬q ∣ p+1) ∧
      ¬ 25 ∣ 4^m+1 := by
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩)
    (by omega) hsimple
  obtain ⟨succ,seed,unique,clash,seed_sq,succ_sq,_,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have he : 2 ^ n.factorization 2 + 1 = 4^m+1 := by rw [ha,pow_mul]; norm_num
  have hseed5 : 5 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [he]
    simpa using hm.nat_add_dvd_pow_add_pow 4 1
  have h5z : 5 ∉ ({z} : Finset ℕ) := by simp; omega
  have h3z : 3 ∉ ({z} : Finset ℕ) := by simp; omega
  have h5P : 5 ∈ P := seed 5 (by decide) (by decide) h5z hseed5
  refine ⟨P,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro q
    simp [P,and_assoc,and_left_comm,and_comm]
  · intro q hq h2 hne hd
    exact seed q hq h2 (by simpa using hne) (he ▸ hd)
  · intro p hp q hq h2 hne hd
    exact succ q hq h2 (by simpa using hne) p hp hd
  · intro q hq hq3
    exact unique 3 (by decide) (by decide) h3z q hq 5 h5P (by omega) (by decide)
  · intro q hq
    exact clash 5 (by decide) (by decide) h5z hseed5 q hq
  · intro p hp q hq h2 hne
    exact succ_sq q hq h2 (by simpa using hne) p hp
  · intro p hp r hr q hq h2 hne
    exact unique q hq h2 (by simpa using hne) p hp r hr
  · intro q hq
    have hne := (Finset.mem_filter.mp hq).2
    exact ⟨(hP q hq).1,(hP q hq).2,by simpa using hne⟩
  · intro q hq h2 hne hd
    exact clash q hq h2 (by simpa using hne) (he ▸ hd)
  · rw [← he]
    exact seed_sq 5 (by decide) (by decide) h5z

end LowFermatSeed

namespace LowFermatSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private lemma two_pow_mod3 (n : ℕ) : 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    split_ifs at ih ⊢ <;> omega

private lemma two_pow_mod5 (n : ℕ) :
    2 ^ n % 5 = match n % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, Nat.add_mod]

private lemma aurifeuillean_prod (k : ℕ) :
    (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) * (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) =
      2 ^ (2 * (2 * k + 1)) + 1 := by
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  zify [show 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) + 1 by omega]
  have hsq : ((2 : ℤ) ^ (k + 1)) ^ 2 = 2 * (2 : ℤ) ^ (2 * k + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have h2d : (2 : ℤ) ^ (2 * (2 * k + 1)) = ((2 : ℤ) ^ (2 * k + 1)) ^ 2 := by
    rw [mul_comm, pow_mul]
  linarith [hsq, h2d]

private lemma aurifeuillean_coprime (k : ℕ) :
    Nat.Coprime (2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)) (2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)) := by
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hp := Nat.minFac_prime hne
  have hpg : (Nat.gcd L M).minFac ∣ Nat.gcd L M := Nat.minFac_dvd _
  have hpL : (Nat.gcd L M).minFac ∣ L := hpg.trans (Nat.gcd_dvd_left L M)
  have hpM : (Nat.gcd L M).minFac ∣ M := hpg.trans (Nat.gcd_dvd_right L M)
  have hsub : M - L = 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega
  have hp2 : (Nat.gcd L M).minFac ∣ 2 ^ (k + 2) := by
    rw [← hsub]
    exact Nat.dvd_sub hpM hpL
  have hq2 : (Nat.gcd L M).minFac = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp2)
  rw [hq2] at hpL
  omega

/-- The two coprime Aurifeuillean factors rule out every divisor equal to
five or seven modulo eight, even with a second possible residue-two
prime z. The factorization and residue computations are adapted from
even_mod8 in the registered square-core-five sibling reduction. -/
theorem all_divisors_class {m z : ℕ} (hm : Odd m)
    (h25 : ¬25 ∣ 4^m+1)
    (hres : ∀ q, q.Prime → q ∣ 4^m+1 → q % 3 = 2 → q = 5 ∨ q = z)
    (d : ℕ) (hd : d ∣ m) : d%8=1 ∨ d%8=3 := by
  have hdo := Nat.odd_iff.mp (hm.of_dvd_nat hd)
  by_contra hnot
  have h8 : d%8=5 ∨ d%8=7 := by omega
  obtain ⟨v,hv⟩ := hd
  have hvodd : Odd v := hm.of_dvd_nat (hv ▸ dvd_mul_left v d)
  have hD : 2^(2*d)+1 ∣ 4^m+1 := by
    have h := hvodd.nat_add_dvd_pow_add_pow (4^d) 1
    simpa only [one_pow, ← pow_mul, ← hv, pow_mul 2 2 d, show (2:ℕ)^2=4 by rfl] using h
  have hnd25 : ¬25 ∣ 2^(2*d)+1 := fun hj => h25 (hj.trans hD)
  set k := d / 2
  have hdk : d = 2 * k + 1 := by omega
  set L := 2 ^ (2 * k + 1) + 1 - 2 ^ (k + 1)
  set M := 2 ^ (2 * k + 1) + 1 + 2 ^ (k + 1)
  have hLM : L * M = 2 ^ (2 * d) + 1 := by rw [hdk]; exact aurifeuillean_prod k
  have hcop : Nat.Coprime L M := aurifeuillean_coprime k
  have hle : 2 ^ (k + 1) ≤ 2 ^ (2 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLodd : L % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  have hModd : M % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    have h2 : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
    omega
  -- Construct coprime odd numbers A, B dividing 2^(2d)+1, neither divisible by 5, both ≡ 2 (mod 3).
  have hAB : ∃ A B : ℕ, A ∣ L ∧ B ∣ M ∧ A % 3 = 2 ∧ B % 3 = 2 ∧ ¬ 5 ∣ A ∧ ¬ 5 ∣ B := by
    have hm3d : 2 ^ (2 * k + 1) % 3 = 2 := by rw [two_pow_mod3]; simp
    rcases h8 with h8 | h8
    · -- d ≡ 5 (mod 8) => k ≡ 2 (mod 4), k + 1 ≡ 3 (mod 4)
      have hm3k : 2 ^ (k + 1) % 3 = 2 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 2 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 1 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 3 by omega]; rfl
      have hL5 : 5 ∣ L := by omega
      have hL3 : L % 3 = 1 := by omega
      have hM3 : M % 3 = 2 := by omega
      refine ⟨L / 5, M, Nat.div_dvd_of_dvd hL5, dvd_refl M, ?_, hM3, ?_, ?_⟩
      · have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
        omega
      · intro h5A
        apply hnd25
        rw [← hLM]
        have h25L : 25 ∣ L := by
          obtain ⟨t, ht⟩ := h5A
          refine ⟨t, ?_⟩
          have h5q : 5 * (L / 5) = L := Nat.mul_div_cancel' hL5
          omega
        exact h25L.mul_right M
      · intro h5M
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul hL5 h5M
    · -- d ≡ 7 (mod 8) => k ≡ 3 (mod 4), k + 1 ≡ 0 (mod 4)
      have hm3k : 2 ^ (k + 1) % 3 = 1 := by rw [two_pow_mod3]; split_ifs <;> omega
      have hm5d : 2 ^ (2 * k + 1) % 5 = 3 := by
        rw [two_pow_mod5, show (2 * k + 1) % 4 = 3 by omega]; rfl
      have hm5k : 2 ^ (k + 1) % 5 = 1 := by
        rw [two_pow_mod5, show (k + 1) % 4 = 0 by omega]; rfl
      have hM5 : 5 ∣ M := by omega
      have hL3 : L % 3 = 2 := by omega
      have hM3 : M % 3 = 1 := by omega
      refine ⟨L, M / 5, dvd_refl L, Nat.div_dvd_of_dvd hM5, hL3, ?_, ?_, ?_⟩
      · have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
        omega
      · intro h5L
        apply hnd25
        rw [← hLM]
        exact mul_dvd_mul h5L hM5
      · intro h5B
        apply hnd25
        rw [← hLM]
        have h25M : 25 ∣ M := by
          obtain ⟨t, ht⟩ := h5B
          refine ⟨t, ?_⟩
          have h5q : 5 * (M / 5) = M := Nat.mul_div_cancel' hM5
          omega
        exact h25M.mul_left L
  obtain ⟨A, B, hAL, hBM, hA3, hB3, hA5, hB5⟩ := hAB
  obtain ⟨p1, hp1, hp1A, hp13⟩ := exists_prime_mod3 A hA3
  obtain ⟨p2, hp2, hp2B, hp23⟩ := exists_prime_mod3 B hB3
  have hp1L : p1 ∣ L := hp1A.trans hAL
  have hp2M : p2 ∣ M := hp2B.trans hBM
  have hp1ne2 : p1 ≠ 2 := by rintro rfl; omega
  have hp2ne2 : p2 ≠ 2 := by rintro rfl; omega
  have hp1ne5 : p1 ≠ 5 := by rintro rfl; exact hA5 hp1A
  have hp2ne5 : p2 ≠ 5 := by rintro rfl; exact hB5 hp2B
  have hp1ne : p1 ≠ p2 := by
    rintro rfl
    have h1 : p1 ∣ Nat.gcd L M := Nat.dvd_gcd hp1L hp2M
    rw [hcop.gcd_eq_one] at h1
    exact hp1.not_dvd_one h1
  have hp1z := (hres p1 hp1 ((hp1L.mul_right M).trans (hLM ▸ hD)) hp13).resolve_left hp1ne5
  have hp2z := (hres p2 hp2 ((hp2M.mul_left L).trans (hLM ▸ hD)) hp23).resolve_left hp2ne5
  exact hp1ne (hp1z.trans hp2z.symm)

end LowFermatSeed

namespace LowFermatSeed

/-- If only two prime bases can be two modulo three, the residue of a
product records the parity of the sum of their multiplicities. -/
lemma residue_two_bases {s r z : ℕ} (hs0 : s ≠ 0) (hne : r ≠ z)
    (hr3 : r%3=2) (hz3 : z%3=2)
    (hothers : ∀ p ∈ s.primeFactors, p ≠ r → p ≠ z → p%3=1) :
    s ≡ 2^(s.factorization r+s.factorization z) [MOD 3] := by
  classical
  let w (a p : ℕ) := if a=p then s.factorization p else 0
  have hsum (a) : ∑ p ∈ s.primeFactors, w a p = s.factorization a := by
    by_cases h : a ∈ s.primeFactors
    · simp [w,Finset.sum_ite_eq,h]
    · have he : s.factorization a = 0 := by
        by_contra hp
        exact h (show a ∈ s.factorization.support from Finsupp.mem_support_iff.mpr hp)
      simp [w,Finset.sum_ite_eq,h,he]
  have hlocal (p) (hp : p ∈ s.primeFactors) :
      p^s.factorization p ≡ 2^(w r p + w z p) [MOD 3] := by
    by_cases hr : r=p
    · subst p
      simpa [w,hne,Ne.symm hne] using (show r ≡ 2 [MOD 3] from hr3).pow (s.factorization r)
    by_cases hz : z=p
    · subst p
      simpa [w,hne] using (show z ≡ 2 [MOD 3] from hz3).pow (s.factorization z)
    have h : p ≡ 1 [MOD 3] := hothers p hp (Ne.symm hr) (Ne.symm hz)
    simpa [w,hr,hz] using h.pow (s.factorization p)
  have h := Nat.ModEq.prod hlocal
  rw [← Nat.prod_primeFactors_pow_factorization hs0, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,hsum,hsum] at h
  exact h

theorem even_second_residue {s z : ℕ} (hne : z ≠ 5)
    (hs : s%3=2) (hz3 : z%3=2) (h5 : 5∣s) (h25 : ¬25∣s)
    (hres : ∀ q, q.Prime → q ∣ s → q%3=2 → q=5 ∨ q=z) :
    Even (s.factorization z) := by
  have h0 : s ≠ 0 := by omega
  have h5p : Nat.Prime 5 := by decide
  have h5e : s.factorization 5 = 1 := by
    have hp := h5p.factorization_pos_of_dvd h0 h5
    have hlt : ¬2 ≤ s.factorization 5 := fun h => h25 ((h5p.pow_dvd_iff_le_factorization h0).mpr h)
    omega
  have hothers (p) (hp : p ∈ s.primeFactors) (h5 : p ≠ 5) (hz : p ≠ z) : p%3=1 := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hnot : p%3 ≠ 0 := fun h => (show ¬ 3 ∣ s by omega) ((Nat.dvd_of_mod_eq_zero h).trans hd)
    have h2 := hres p (Nat.prime_of_mem_primeFactors hp) hd
    omega
  have hchar := residue_two_bases h0 (Ne.symm hne) (by decide) hz3 hothers
  rw [h5e] at hchar
  by_contra hneven
  obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp hneven
  have heq : 1 + s.factorization z = 2*(k+1) := by omega
  have he : 2^(1+s.factorization z) ≡ 1 [MOD 3] := by
    rw [heq,pow_mul]
    simpa using (show 2^2 ≡ 1 [MOD 3] by decide).pow (k+1)
  have hn := hchar.trans he
  change s%3=1%3 at hn
  omega

end LowFermatSeed

namespace LowFermatSeed

/-- Every divisor of the odd half of the binary exponent is one or
three modulo eight. The multiplicity of the second residue-two prime
in the seed is even. The latter conclusion includes multiplicity zero. -/
theorem ordinary_seed_constraints {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = z)
    (ha : padicValNat 2 n % 4 = 2) :
    ∃ m : ℕ, n.factorization 2 = 2*m ∧ Odd m ∧
      (∀ d, d∣m → d%8=1 ∨ d%8=3) ∧
      (z%3=2 → Even ((4^m+1).factorization z)) := by
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  let m := n.factorization 2 / 2
  have hem : n.factorization 2 = 2*m := by dsimp [m]; omega
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  obtain ⟨P,_,mem,_,res,_,_,_,_,_,h25⟩ := ordinary_support hn hz h7 hs hem hm
  have hres (q) (hq : q.Prime) (hd : q ∣ 4^m+1) (hq3 : q%3=2) : q=5 ∨ q=z := by
    by_cases he : q=z
    · exact Or.inr he
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h4 : 2 ∣ 4^m := dvd_pow (by decide : 2 ∣ 4) hm.pos.ne'
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right h4).mp hd)
    exact Or.inl (res q (mem q hq hq2 he hd) hq3)
  refine ⟨m,hem,hm,all_divisors_class hm h25 hres,?_⟩
  intro hz3
  have he : 4^m ≡ 1 [MOD 3] := by simpa using (show 4 ≡ 1 [MOD 3] by decide).pow m
  change 4^m % 3 = 1 % 3 at he
  exact even_second_residue (by omega) (by omega) hz3
    (by simpa using hm.nat_add_dvd_pow_add_pow 4 1) h25 hres

end LowFermatSeed

namespace LowFermatSeed

/-- A simple component supplying the repeated residue-two prime must
supply its square or contribute at least two factors of two. -/
theorem donor_cut {z p : ℕ} {P : Finset ℕ} (hz : z.Prime) (hz3 : z%3=2) (hz7 : 7 ≤ z)
    (hp : p ∈ P) (hprime : p.Prime) (h2 : p ≠ 2)
    (hres : ∀ q ∈ P, q%3=2 → q=5) (hn5 : ¬5 ∣ p+1)
    (hcl : ∀ q, q.Prime → q ≠ 2 → q ≠ z → q ∣ p+1 → q ∈ P)
    (hzd : z ∣ p+1) : z^2 ∣ p+1 ∨ 4*z ∣ p+1 := by
  have hlarge := Nat.le_of_dvd (Nat.succ_pos p) hzd
  have hp3non : p%3 ≠ 0 := by
    intro h0
    have hd := Nat.dvd_of_mod_eq_zero h0
    have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hprime).mp hd
    omega
  have hp3 : p%3=1 := by
    have h := hres p hp
    omega
  have hpodd := (hprime.eq_two_or_odd.resolve_left h2)
  have hc : Nat.Coprime 4 z := (hz.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd (by decide : 0<4) hd
    omega)).symm
  by_cases h4 : 4 ∣ p+1
  · exact Or.inr (hc.mul_dvd_of_dvd_of_dvd h4 hzd)
  left
  have htwo : 2 ∣ p+1 := by omega
  have h2z : Nat.Coprime 2 z := (hz.coprime_iff_not_dvd.mpr (by
    intro hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega)).symm
  obtain ⟨k,hk⟩ := h2z.mul_dvd_of_dvd_of_dvd htwo hzd
  have hkmod : k%3=2 := by
    have hab : (p+1)%3=2 := by omega
    rw [hk,Nat.mul_mod,Nat.mul_mod 2 z,hz3] at hab
    norm_num at hab
    omega
  obtain ⟨q,hq,hqk,hq3⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 k hkmod
  have hqdiv := hqk.trans (hk ▸ dvd_mul_left k (2*z))
  have hq2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨v,hv⟩ := hqk
    exact h4 ⟨z*v,by rw [hk,hv]; ring⟩
  have hqz : q = z := by
    by_contra hne
    have he := hres q (hcl q hq hq2 hne hqdiv) hq3
    exact hn5 (he ▸ hqdiv)
  subst q
  obtain ⟨v,hv⟩ := hqk
  exact ⟨2*v,by rw [hk,hv]; ring⟩

end LowFermatSeed
