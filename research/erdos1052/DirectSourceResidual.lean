import DirectSourceCases

/-!
# The remaining fixed-source exponent in Erdős 1052

This file accompanies DirectSourceCases.lean in the same directory. With the
pinned project module on the Lean search path, compile the companion first.

Write a for the exponent of two in n. The direct-source fixed-prime problem
is equivalent to bounding the odd cofactor v in a=496v under the remaining
physical hypotheses. The rate, admissibility and divisibility checks force
six specified primes into the repeated support. Each additional member is
at least 308343, so its indicated source prime below 250100 is 5953 or 65537.

The previous file eliminated the index-six and index-seven cases. At index
four an eight-prime menu controls the lower discounted reciprocal rate.
The new argument rules out divisibility of the odd part of a by
17, 41, 43, 73, 83, 95 and 109. If 229 divides that odd part, its four
forced repeated primes also require a different anchor. The only
remaining alternative in the menu is divisibility by 31. The proofs
also exclude 155, 667 and 745 independently. The uniform bound on v is open.

Credit: @overhex provides the four-index restrictions and the original
finite-menu approach in #70377. @AlfredMelson supplies the seven-prime
bound in #56972. @drdedge and @sanchan provide the path and reciprocal
estimates used by #57115. The 182 ppm bound here specializes the 131071
path refinement in #57115 to a discounted sum. The integer factors are
hints from the Cunningham Project and FactorDB. Their use is certified
by modular arithmetic, Lucas tests or finite exclusion in Lean.
-/

section

/- The forced Fermat prime 65537 cannot supply the required discounted
reciprocal rate if all other support primes are at least 48275. -/
namespace DirectFourCutoff
open Finset

theorem upper {S : Finset ℕ} (cap : S.card≤7) (base : 65537∈S)
    (other : ∀z∈S, z≠65537 → 48275≤z) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏z∈S,(z:ℚ)/(z-1))-1) - (c/65537-2/(3*65537-2)) ≤ 176/1000000 := by
  intro c
  let f := fun z : ℕ => (z:ℚ)/(z-1)
  have floor (z : ℕ) (hz : z∈S.erase 65537) : (48275:ℚ)≤z := by
    exact_mod_cast other z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)
  have each (z : ℕ) (hz : z∈S.erase 65537) : f z ≤ (48275:ℚ)/48274 := by
    have h := floor z hz
    dsimp [f]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have ker : (∏ z∈S.erase 65537, f z) ≤ (48275/48274:ℚ)^6 := by
    calc
      _ ≤ ∏ _z∈S.erase 65537,(48275:ℚ)/48274 := Finset.prod_le_prod
        (fun z hz => div_nonneg (by positivity) (by have := floor z hz; linarith)) each
      _ = (48275/48274:ℚ)^(S.erase 65537).card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by rw [Finset.card_erase_of_mem base]; omega)
  have prodBound : (∏z∈S,f z) ≤ (65537/65536:ℚ)*(48275/48274)^6 := by
    rw [←Finset.mul_prod_erase S f base]
    have bound := mul_le_mul_of_nonneg_left ker (by norm_num [f] : 0≤f 65537)
    simpa only [show f 65537=(65537/65536:ℚ) by norm_num [f]] using bound
  have rate := mul_le_mul_of_nonneg_left (sub_le_sub_right prodBound 1) (by norm_num [c] : 0≤c)
  have bound := sub_le_sub_right rate (c/65537-2/(3*65537-2))
  exact bound.trans (by norm_num [c])

theorem another {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏z∈S,(((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n) (thick : (2501:ℚ)/2500<∏z∈S,(1+5/(z:ℚ)))
    (cap : S.card≤7) (base : 65537∈S) : ∃ z∈S,z<48275 := by
  by_contra! all
  have floor (z : ℕ) (hz : z∈S) := all z hz
  have card := LowerDirect.two_of_floor (fun z hz => (by decide : 13313≤48275).trans (floor z hz)) thick
  have lo := KernelRestriction.necessary (B:={65537}) (L:=7000) hn hS adm fat h3 h5 h7 h19 h31 small
    h223 h991 h1783 ha card (Or.inr rfl) (fun z hz => (by decide : 7000≤48275).trans (floor z hz))
    (Finset.singleton_subset_iff.mpr base) (by intro x hx; simp only [Finset.mem_singleton] at hx; subst x; decide)
  have h := (LowerDirect.least_rate (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo
  simp only [Finset.sum_singleton,Nat.cast_ofNat] at h
  exact (not_lt_of_ge (upper cap base (fun z hz _ => floor z hz))) h

end DirectFourCutoff

end

section

/- Specialize the 131071 path refinement from #57115 to the discounted sum on any admissible support with floor 7000. The outer setup is adapted from its card_le_ten, founded on @drdedge and @sanchan. -/
namespace DirectRate182

open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem lower {n : ℕ} {S B : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (card : 2≤S.card) (ker : ∀z∈S,7000≤z) (incl : B⊆S) (bad : ∀z∈B,z%3=2) :
    let c : ℚ := 4/3*(7866/7862)
    let rate := c*((∏z∈S,(z:ℚ)/(z-1))-1)-(∑z∈B,(c/z-2/(3*(z:ℚ)-2)))
    182/1000000 < rate := by
  intro c rate
  by_cases simple : 7927∣n ∧ ¬7927^2∣n
  swap
  · have low := KernelRestriction.necessary (B:=B) (L:=7000) h hS hadm1 hadm2 h3 h5 h7 h19 h31
      sm h223 h991 h1783 ha card (Or.inr rfl) ker incl bad
    simp only [if_neg simple] at low
    by_cases h8191 : 8191∣n ∧ ¬8191^2∣n
    · simp only [if_pos h8191] at low
      exact (by norm_num : (182:ℚ)/1000000≤239/1000000).trans_lt low
    · simp only [if_neg h8191] at low
      exact (by norm_num : (182:ℚ)/1000000≤424/1000000).trans_lt low
  by_contra! cap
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
  have hD := discounted_sum (S:=S) (B:=B)
    (fun z hz => ⟨(hNS z hz).1,(by decide : 2622≤7000).trans (ker z hz)⟩) incl bad
  exact Erdos1052HighCardinality.obstruct_eleven hP hNS hK hKr hKK1 hNb ker raw rate
    (lt_of_le_of_lt cap (by norm_num)) cap hD E ((by decide : 20≤48).trans ha)
    T3 T5 hs m3 m5 m7 m19 m31 m223 m991 m1783 m ((hmem _).mp m).2.2.2 n607

end DirectRate182

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/
namespace DirectFourLucas

set_option maxRecDepth 5000

theorem prime_42689 : Nat.Prime 42689 := by
  refine lucas_primality 42689 (3 : ZMod 42689) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 42689-1=2^6*23*29 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 23)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_47681 : Nat.Prime 47681 := by
  refine lucas_primality 47681 (3 : ZMod 47681) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 47681-1=2^6*5*149 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 149)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_65537 : Nat.Prime 65537 := by
  refine lucas_primality 65537 (3 : ZMod 65537) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 65537-1=2^16 by decide +kernel] at hd
  have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
  subst r
  reduce_mod_char
  decide

theorem prime_251969 : Nat.Prime 251969 := by
  refine lucas_primality 251969 (3 : ZMod 251969) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 251969-1=2^6*31*127 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 127)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_414721 : Nat.Prime 414721 := by
  refine lucas_primality 414721 (13 : ZMod 414721) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 414721-1=2^10*3^4*5 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_3422401 : Nat.Prime 3422401 := by
  refine lucas_primality 3422401 (7 : ZMod 3422401) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3422401-1=2^6*3*5^2*23*31 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 23)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_748264961 : Nat.Prime 748264961 := by
  refine lucas_primality 748264961 (3 : ZMod 748264961) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 748264961-1=2^9*5*29*10079 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 10079)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_2245984577 : Nat.Prime 2245984577 := by
  refine lucas_primality 2245984577 (3 : ZMod 2245984577) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2245984577-1=2^6*11^2*29*73*137 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 73)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 137)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_46811 : Nat.Prime 46811 := by
  refine lucas_primality 46811 (2 : ZMod 46811) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 46811-1=2*5*31*151 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 151)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_7798338113 : Nat.Prime 7798338113 := by
  refine lucas_primality 7798338113 (3 : ZMod 7798338113) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 7798338113-1=2^6*19*137*46811 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 137)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_46811).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_19265685697 : Nat.Prime 19265685697 := by
  refine lucas_primality 19265685697 (5 : ZMod 19265685697) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 19265685697-1=2^6*3^2*37*149*6067 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 149)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 6067)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_36251 : Nat.Prime 36251 := by
  refine lucas_primality 36251 (2 : ZMod 36251) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 36251-1=2*5^4*29 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_39893500481 : Nat.Prime 39893500481 := by
  refine lucas_primality 39893500481 (3 : ZMod 39893500481) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 39893500481-1=2^6*5*19*181*36251 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 181)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_36251).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_66033700801 : Nat.Prime 66033700801 := by
  refine lucas_primality 66033700801 (11 : ZMod 66033700801) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 66033700801-1=2^6*3*5^2*127*149*727 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 127)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 149)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 727)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_22349 : Nat.Prime 22349 := by
  refine lucas_primality 22349 (2 : ZMod 22349) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 22349-1=2^2*37*151 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 151)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1985563828481 : Nat.Prime 1985563828481 := by
  refine lucas_primality 1985563828481 (3 : ZMod 1985563828481) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1985563828481-1=2^8*5*31*2239*22349 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2239)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_22349).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_4899880743937 : Nat.Prime 4899880743937 := by
  refine lucas_primality 4899880743937 (23 : ZMod 4899880743937) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4899880743937-1=2^10*3*149*857*12491 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 149)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 857)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 12491)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_13268316782081 : Nat.Prime 13268316782081 := by
  refine lucas_primality 13268316782081 (3 : ZMod 13268316782081) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 13268316782081-1=2^9*5*43*59*149*13711 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 59)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 149)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13711)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_6096383 : Nat.Prime 6096383 := by
  refine lucas_primality 6096383 (5 : ZMod 6096383) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 6096383-1=2*179*17029 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 179)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17029)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_44479210368001 : Nat.Prime 44479210368001 := by
  refine lucas_primality 44479210368001 (13 : ZMod 44479210368001) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 44479210368001-1=2^10*3*5^3*19*6096383 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_6096383).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_4362569 : Nat.Prime 4362569 := by
  refine lucas_primality 4362569 (3 : ZMod 4362569) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4362569-1=2^3*7^2*31*359 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 359)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_8725139 : Nat.Prime 8725139 := by
  refine lucas_primality 8725139 (2 : ZMod 8725139) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 8725139-1=2*4362569 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_4362569).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_51897126773 : Nat.Prime 51897126773 := by
  refine lucas_primality 51897126773 (2 : ZMod 51897126773) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 51897126773-1=2^2*1487*8725139 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1487)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_8725139).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_76392570609857 : Nat.Prime 76392570609857 := by
  refine lucas_primality 76392570609857 (3 : ZMod 76392570609857) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 76392570609857-1=2^6*23*51897126773 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 23)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_51897126773).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_2179153 : Nat.Prime 2179153 := by
  refine lucas_primality 2179153 (5 : ZMod 2179153) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2179153-1=2^4*3^2*37*409 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 409)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_3674051959 : Nat.Prime 3674051959 := by
  refine lucas_primality 3674051959 (3 : ZMod 3674051959) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3674051959-1=2*3*281*2179153 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 281)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2179153).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_84885296460737 : Nat.Prime 84885296460737 := by
  refine lucas_primality 84885296460737 (3 : ZMod 84885296460737) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 84885296460737-1=2^6*19^2*3674051959 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3674051959).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_21701 : Nat.Prime 21701 := by
  refine lucas_primality 21701 (2 : ZMod 21701) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 21701-1=2^2*5^2*7*31 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_162497089 : Nat.Prime 162497089 := by
  refine lucas_primality 162497089 (11 : ZMod 162497089) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 162497089-1=2^6*3^2*13*21701 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_21701).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_643966863870017 : Nat.Prime 643966863870017 := by
  refine lucas_primality 643966863870017 (3 : ZMod 643966863870017) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 643966863870017-1=2^6*19*3259*162497089 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3259)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_162497089).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_174149 : Nat.Prime 174149 := by
  refine lucas_primality 174149 (2 : ZMod 174149) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 174149-1=2^2*13*17*197 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 197)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_3134683 : Nat.Prime 3134683 := by
  refine lucas_primality 3134683 (2 : ZMod 3134683) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3134683-1=2*3^2*174149 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_174149).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_2523943 : Nat.Prime 2523943 := by
  refine lucas_primality 2523943 (3 : ZMod 2523943) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2523943-1=2*3^2*281*499 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 281)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 499)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_116101379 : Nat.Prime 116101379 := by
  refine lucas_primality 116101379 (2 : ZMod 116101379) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 116101379-1=2*23*2523943 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 23)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2523943).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_406651970332140893 : Nat.Prime 406651970332140893 := by
  refine lucas_primality 406651970332140893 (2 : ZMod 406651970332140893) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 406651970332140893-1=2^2*109*1607*4999*116101379 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 109)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1607)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 4999)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_116101379).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1305971077965644537955701718529 : Nat.Prime 1305971077965644537955701718529 := by
  refine lucas_primality 1305971077965644537955701718529 (17 : ZMod 1305971077965644537955701718529) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1305971077965644537955701718529-1=2^9*3*23*29*3134683*406651970332140893 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 23)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3134683).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_406651970332140893).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_492641 : Nat.Prime 492641 := by
  refine lucas_primality 492641 (6 : ZMod 492641) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 492641-1=2^5*5*3079 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3079)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_46681 : Nat.Prime 46681 := by
  refine lucas_primality 46681 (11 : ZMod 46681) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 46681-1=2^3*3*5*389 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 389)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_146391617 : Nat.Prime 146391617 := by
  refine lucas_primality 146391617 (3 : ZMod 146391617) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 146391617-1=2^6*7^2*46681 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_46681).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_2102108257 : Nat.Prime 2102108257 := by
  refine lucas_primality 2102108257 (5 : ZMod 2102108257) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2102108257-1=2^5*3^2*1283*5689 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1283)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5689)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_222823475243 : Nat.Prime 222823475243 := by
  refine lucas_primality 222823475243 (2 : ZMod 222823475243) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 222823475243-1=2*53*2102108257 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 53)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2102108257).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_17549284999353644006879 : Nat.Prime 17549284999353644006879 := by
  refine lucas_primality 17549284999353644006879 (13 : ZMod 17549284999353644006879) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 17549284999353644006879-1=2*269*146391617*222823475243 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 269)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_146391617).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_222823475243).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_140394279994829152055033 : Nat.Prime 140394279994829152055033 := by
  refine lucas_primality 140394279994829152055033 (3 : ZMod 140394279994829152055033) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 140394279994829152055033-1=2^3*17549284999353644006879 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_17549284999353644006879).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_6033312171721035031651315652130497 : Nat.Prime 6033312171721035031651315652130497 := by
  refine lucas_primality 6033312171721035031651315652130497 (3 : ZMod 6033312171721035031651315652130497) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 6033312171721035031651315652130497-1=2^6*29*47*492641*140394279994829152055033 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 47)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_492641).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_140394279994829152055033).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_478943 : Nat.Prime 478943 := by
  refine lucas_primality 478943 (5 : ZMod 478943) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 478943-1=2*101*2371 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 101)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2371)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_135607 : Nat.Prime 135607 := by
  refine lucas_primality 135607 (3 : ZMod 135607) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 135607-1=2*3*97*233 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 97)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 233)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_36613891 : Nat.Prime 36613891 := by
  refine lucas_primality 36613891 (2 : ZMod 36613891) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 36613891-1=2*3^3*5*135607 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_135607).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_243857 : Nat.Prime 243857 := by
  refine lucas_primality 243857 (3 : ZMod 243857) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 243857-1=2^4*15241 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 15241)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_2095707059 : Nat.Prime 2095707059 := by
  refine lucas_primality 2095707059 (2 : ZMod 2095707059) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2095707059-1=2*4297*243857 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 4297)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_243857).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_4191414119 : Nat.Prime 4191414119 := by
  refine lucas_primality 4191414119 (7 : ZMod 4191414119) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4191414119-1=2*2095707059 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2095707059).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1965527 : Nat.Prime 1965527 := by
  refine lucas_primality 1965527 (5 : ZMod 1965527) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1965527-1=2*59*16657 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 59)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 16657)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_7890863660011 : Nat.Prime 7890863660011 := by
  refine lucas_primality 7890863660011 (2 : ZMod 7890863660011) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 7890863660011-1=2*3^3*5*14869*1965527 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 14869)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1965527).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_18774318450142955120650303957350521748903233 : Nat.Prime 18774318450142955120650303957350521748903233 := by
  refine lucas_primality 18774318450142955120650303957350521748903233 (3 : ZMod 18774318450142955120650303957350521748903233) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 18774318450142955120650303957350521748903233-1=2^6*29*107*163*478943*36613891*4191414119*7890863660011 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 107)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 163)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_478943).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_36613891).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_4191414119).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_7890863660011).mp h
    subst r
    reduce_mod_char
    decide

end DirectFourLucas

end

section

/- Eight forced repeated primes exclude specific divisors of the odd cofactor at index four.
All numerical witnesses from FactorDB and the Cunningham tables are recomputed in Lean. -/
namespace DirectFourCardinal
open DirectSevenRules
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem occupied {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (floor : ∀z∈S,2100≤z)
    {p q b : ℕ} (hp : p.Prime) (p2 : p≠2) (seedDiv : p∣2^padicValNat 2 n+1)
    (hq : q.Prime) (q2 : q≠2) (qsmall : q<2100) (qb : q∣b+1)
    (hb : b.Prime) (b2 : b≠2) (bsmall : b<2100) (bn : b∣n) (ne : p≠b) (qp : q∣p+1) : p∈S := by
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS h2
  obtain ⟨_,seed,unique,_⟩ := facts hP hK E
  have out (k : ℕ) (small : k<2100) : k∉S := fun h => (not_le_of_gt small) (floor k h)
  by_contra outside
  have pm := seed p hp p2 outside seedDiv
  have bm := (hmem b).mpr ⟨hb,b2,bn,out b bsmall⟩
  exact ne (unique q hq q2 (out q qsmall) p pm b bm qp qb)

theorem lift_four {d u p : ℕ} (hd : d∣u) (hu : Odd u) (init : p∣2^(16*d)+1) :
    p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact init.trans hl

theorem exclude_95 {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (cap : S.card≤7) : ¬95∣u := by
  intro hd
  have absent := (forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*95)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ lift_four hd hu hp
  have m12161 : 12161∈S := rep 12161 (by norm_num) (by decide) (by decide) (lift 12161 (by decide +kernel))
  have m65537 : 65537∈S := rep 65537 DirectFourLucas.prime_65537 (by decide) (by decide) (lift 65537 (by decide +kernel))
  have m414721 : 414721∈S := absent 414721 11 DirectFourLucas.prime_414721 (by decide) (lift 414721 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m7798338113 : 7798338113∈S := rep 7798338113 DirectFourLucas.prime_7798338113 (by decide) (by decide) (lift 7798338113 (by decide +kernel))
  have m39893500481 : 39893500481∈S := rep 39893500481 DirectFourLucas.prime_39893500481 (by decide) (by decide) (lift 39893500481 (by decide +kernel))
  have m44479210368001 : 44479210368001∈S := absent 44479210368001 61 DirectFourLucas.prime_44479210368001 (by decide) (lift 44479210368001 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m84885296460737 : 84885296460737∈S := rep 84885296460737 DirectFourLucas.prime_84885296460737 (by decide) (by decide) (lift 84885296460737 (by decide +kernel))
  have m643966863870017 : 643966863870017∈S := rep 643966863870017 DirectFourLucas.prime_643966863870017 (by decide) (by decide) (lift 643966863870017 (by decide +kernel))
  have sub : ({12161,65537,414721,7798338113,39893500481,44479210368001,84885296460737,643966863870017} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card := Finset.card_le_card sub
  rw [show ({12161,65537,414721,7798338113,39893500481,44479210368001,84885296460737,643966863870017} : Finset ℕ).card=8 by decide +kernel] at card
  exact (by decide : ¬8≤7) (card.trans cap)

theorem exclude_155 {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (cap : S.card≤7) : ¬155∣u := by
  intro hd
  have absent := (forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*155)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ lift_four hd hu hp
  have m5953 : 5953∈S := absent 5953 13 (by norm_num) (by decide) (lift 5953 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m19841 : 19841∈S := rep 19841 (by norm_num) (by decide) (by decide) (lift 19841 (by decide +kernel))
  have m65537 : 65537∈S := rep 65537 DirectFourLucas.prime_65537 (by decide) (by decide) (lift 65537 (by decide +kernel))
  have m251969 : 251969∈S := rep 251969 DirectFourLucas.prime_251969 (by decide) (by decide) (lift 251969 (by decide +kernel))
  have m414721 : 414721∈S := absent 414721 11 DirectFourLucas.prime_414721 (by decide) (lift 414721 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m3422401 : 3422401∈S := absent 3422401 199 DirectFourLucas.prime_3422401 (by decide) (lift 3422401 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m1985563828481 : 1985563828481∈S := rep 1985563828481 DirectFourLucas.prime_1985563828481 (by decide) (by decide) (lift 1985563828481 (by decide +kernel))
  have m44479210368001 : 44479210368001∈S := absent 44479210368001 61 DirectFourLucas.prime_44479210368001 (by decide) (lift 44479210368001 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({5953,19841,65537,251969,414721,3422401,1985563828481,44479210368001} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card := Finset.card_le_card sub
  rw [show ({5953,19841,65537,251969,414721,3422401,1985563828481,44479210368001} : Finset ℕ).card=8 by decide +kernel] at card
  exact (by decide : ¬8≤7) (card.trans cap)

theorem exclude_667 {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (cap : S.card≤7) : ¬667∣u := by
  intro hd
  have absent := (forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*667)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ lift_four hd hu hp
  have m42689 : 42689∈S := rep 42689 DirectFourLucas.prime_42689 (by decide) (by decide) (lift 42689 (by decide +kernel))
  have m65537 : 65537∈S := rep 65537 DirectFourLucas.prime_65537 (by decide) (by decide) (lift 65537 (by decide +kernel))
  have m748264961 : 748264961∈S := rep 748264961 DirectFourLucas.prime_748264961 (by decide) (by decide) (lift 748264961 (by decide +kernel))
  have m2245984577 : 2245984577∈S := rep 2245984577 DirectFourLucas.prime_2245984577 (by decide) (by decide) (lift 2245984577 (by decide +kernel))
  have m76392570609857 : 76392570609857∈S := rep 76392570609857 DirectFourLucas.prime_76392570609857 (by decide) (by decide) (lift 76392570609857 (by decide +kernel))
  have m1305971077965644537955701718529 : 1305971077965644537955701718529∈S := occupied (q:=5) (b:=19) hn hS h2 floor DirectFourLucas.prime_1305971077965644537955701718529 (by decide) (lift 1305971077965644537955701718529 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) h19 (by decide) (by decide)
  have m6033312171721035031651315652130497 : 6033312171721035031651315652130497∈S := rep 6033312171721035031651315652130497 DirectFourLucas.prime_6033312171721035031651315652130497 (by decide) (by decide) (lift 6033312171721035031651315652130497 (by decide +kernel))
  have m18774318450142955120650303957350521748903233 : 18774318450142955120650303957350521748903233∈S := rep 18774318450142955120650303957350521748903233 DirectFourLucas.prime_18774318450142955120650303957350521748903233 (by decide) (by decide) (lift 18774318450142955120650303957350521748903233 (by decide +kernel))
  have sub : ({42689,65537,748264961,2245984577,76392570609857,1305971077965644537955701718529,6033312171721035031651315652130497,18774318450142955120650303957350521748903233} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card := Finset.card_le_card sub
  rw [show ({42689,65537,748264961,2245984577,76392570609857,1305971077965644537955701718529,6033312171721035031651315652130497,18774318450142955120650303957350521748903233} : Finset ℕ).card=8 by decide +kernel] at card
  exact (by decide : ¬8≤7) (card.trans cap)

theorem exclude_745 {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (h223 : 223∣n)
    (floor : ∀z∈S,2100≤z) (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (cap : S.card≤7) : ¬745∣u := by
  intro hd
  have absent := (forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*745)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ lift_four hd hu hp
  have m47681 : 47681∈S := rep 47681 DirectFourLucas.prime_47681 (by decide) (by decide) (lift 47681 (by decide +kernel))
  have m65537 : 65537∈S := rep 65537 DirectFourLucas.prime_65537 (by decide) (by decide) (lift 65537 (by decide +kernel))
  have m414721 : 414721∈S := absent 414721 11 DirectFourLucas.prime_414721 (by decide) (lift 414721 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m19265685697 : 19265685697∈S := occupied (q:=7) (b:=223) hn hS h2 floor DirectFourLucas.prime_19265685697 (by decide) (lift 19265685697 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) h223 (by decide) (by decide)
  have m66033700801 : 66033700801∈S := absent 66033700801 1759 DirectFourLucas.prime_66033700801 (by decide) (lift 66033700801 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m4899880743937 : 4899880743937∈S := absent 4899880743937 1327 DirectFourLucas.prime_4899880743937 (by decide) (lift 4899880743937 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m13268316782081 : 13268316782081∈S := rep 13268316782081 DirectFourLucas.prime_13268316782081 (by decide) (by decide) (lift 13268316782081 (by decide +kernel))
  have m44479210368001 : 44479210368001∈S := absent 44479210368001 61 DirectFourLucas.prime_44479210368001 (by decide) (lift 44479210368001 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have sub : ({47681,65537,414721,19265685697,66033700801,4899880743937,13268316782081,44479210368001} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card := Finset.card_le_card sub
  rw [show ({47681,65537,414721,19265685697,66033700801,4899880743937,13268316782081,44479210368001} : Finset ℕ).card=8 by decide +kernel] at card
  exact (by decide : ¬8≤7) (card.trans cap)

end DirectFourCardinal

end

section

/-
Excluding 43 from the odd cofactor in the dyadic-index-four branch.
The registered seed-repeat rule is reused through @overhex's public #70377,
pin 2a8379340c2cf55a90cdd785df4a0ed9d4ae9e9e; its residue-two prime divisor
lemma is from @adammcarter's ancestor. The partial admissibility comparison
is our previously checked DirectSixClosure.partial_product_le.
The new complementary-factor argument requires no off-seed kernel member,
no small-kernel purity assumption and no cardinality ceiling.
-/

namespace DirectFourClosure

theorem pair_card_le_two {S : Finset ℕ}
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (h2753 : 2753 ∈ S) (h65537 : 65537 ∈ S) : S.card ≤ 2 := by
  by_contra h
  have hh : 3 ≤ S.card := by omega
  have hQ : ({2753,65537} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hb := (DirectSixClosure.partial_product_le hQ hh hfloor).trans hfat
  norm_num at hb

private theorem odd_lift {c v : ℕ} (hv : Odd v) : 2^c+1 ∣ 2^(c*v)+1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (2^c : ℕ) 1 hv
  simpa only [one_pow, pow_mul] using h

/-- A complementary residue-two divisor gives a third distinct repeated prime. -/
theorem forty_three_three_members {S : Finset ℕ} {u : ℕ} (hu : Odd u) (h43 : 43 ∣ u)
    (rep : ∀ p : ℕ, p.Prime → 5<p → p%3=2 → p∣2^(16*u)+1 → p∈S) :
    2753 ∈ S ∧ 65537 ∈ S ∧ 3 ≤ S.card := by
  let R : ℕ := (2^688+1)/(65537*2753)
  obtain ⟨r,hpr,hr,hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 R (by decide +kernel)
  have hr5 : 5 < r := by
    have ne2 : r ≠ 2 := fun he => (by decide +kernel : ¬2 ∣ R) (he ▸ hr)
    have ne5 : r ≠ 5 := fun he => (by decide +kernel : ¬5 ∣ R) (he ▸ hr)
    have := hpr.two_le
    omega
  obtain ⟨v,hv⟩ := h43
  have hodd : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hD : 2^688+1 ∣ 2^(16*u)+1 := by
    rw [hv, ← Nat.mul_assoc]
    exact odd_lift hodd
  have h2753 : 2753 ∈ S := rep _ (by norm_num) (by decide) (by decide)
    ((by decide +kernel : 2753 ∣ 2^688+1).trans hD)
  have h65537 : 65537 ∈ S := rep _ (by norm_num) (by decide) (by decide)
    ((by decide +kernel : 65537 ∣ 2^16+1).trans (odd_lift hu))
  have hrS : r ∈ S := rep r hpr hr5 hr3
    (hr.trans ((by decide +kernel : R ∣ 2^688+1).trans hD))
  have hr2753 : r ≠ 2753 := by rintro rfl; exact (by decide +kernel : ¬2753 ∣ R) hr
  have hr65537 : r ≠ 65537 := by rintro rfl; exact (by decide +kernel : ¬65537 ∣ R) hr
  refine ⟨h2753,h65537,?_⟩
  have hsub : ({r,2753,65537} : Finset ℕ) ⊆ S := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc := Finset.card_le_card hsub
  simpa [hr2753,hr65537] using hc

/-- The physical index-four branch excludes 43, without any seven-slot or purity premise. -/
theorem not_forty_three {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hfat : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-S.card)) ≤ 2101/2097)
    (h5 : 5 ∣ n) (ha0 : 0 < padicValNat 2 n)
    (ha : padicValNat 2 n = 16*u) (hu : Odd u) : ¬43 ∣ u := by
  intro h43
  have floor : ∀ z ∈ S, 2100 ≤ z :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ha0
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  rw [ha] at rep
  obtain ⟨h2753,h65537,hthree⟩ := forty_three_three_members hu h43 rep
  have htwo := pair_card_le_two (fun z hz => (hadm z hz).2) hfat h2753 h65537
  omega

end DirectFourClosure

end

section

/-
Finite direct-seed menu for dyadic index four, after excluding 3,7,43 from
its odd cofactor. The odd-order descent is @overhex's #70377 public
LowerDirectOrder.neg_one_at_odd_part, credited there to #65535.
The 2344-row arithmetic certificate and the resulting menu are new;
all numerical decisions run through the ordinary Lean kernel.
-/
namespace DirectFourMenu

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem rows : (List.range 2344).all ((fun j : ℕ =>
    let p := 32*j+1
    let v := j / j.gcd (1806^12)
    decide (j ≠ 0 → v%2=1 ∧ p-1 ∣ 16*v*(2*(1806^12)) ∧
      (p ∣ 2^(16*v)+1 → p ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ))))) = true := by
  decide +kernel

theorem menu {p u : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hlt : p < 75000)
    (hu : Odd u) (h3 : ¬3 ∣ u) (h7 : ¬7 ∣ u) (h43 : ¬43 ∣ u)
    (hd : p ∣ 2^(16*u)+1) :
    p ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ) := by
  have hd' : p ∣ (2^u)^(2^4)+1 := by
    simpa [←pow_mul,Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by omega) hd'
  norm_num at hj
  have he : p=32*j+1 := by omega
  have hrow := List.all_eq_true.mp rows j (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hrow
  rw [←he] at hrow
  have hj0 : j ≠ 0 := by intro h;subst j;simp at he;omega
  obtain ⟨hv,hm,himp⟩ := hrow hj0
  have hc : u.Coprime (1806^12) := by
    apply Nat.Coprime.pow_right
    change u.Coprime (2*3*7*43)
    exact (((Nat.coprime_two_right.mpr hu).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm).mul_right
      (((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm)).mul_right
      (((by decide : Nat.Prime 43).coprime_iff_not_dvd.mpr h43).symm)
  exact himp (LowerDirectOrder.neg_one_at_odd_part hp hp2 hu
    ⟨(j/j.gcd (1806^12))/2,by omega⟩ hm hc hd)

end DirectFourMenu

end

section

/-
An eight-anchor alternative for the direct index-four branch with seven slots.
The finite menu is DirectFourMenu; the linear discounted-rate comparison and
slot-padding inequality are @overhex's public #70377 LowIndexRate helpers.
The physical lower rate is the canonical #57115 KernelRestriction.necessary.
The new fixed-slot envelope is strictly below176ppm (about166.002ppm).
-/
namespace DirectFourAnchors

set_option maxRecDepth 5000 in
theorem rate_without_anchors {S : Finset ℕ} (hc : S.card ≤ 7)
    (h65537 : 65537 ∈ S)
    (cover : ∀ z ∈ S, z < 75000 → z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ))
    (none : ∀ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ), z ∉ S) :
    let c : ℚ := 4/3*(7866/7862)
    c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-
      (∑ z ∈ S.filter (fun z => z%3=2),(c/z-2/(3*(z:ℚ)-2))) < 176/1000000 := by
  intro c
  let w := fun z : ℕ => (1001/1000)*c/((z:ℚ)-1)-
    (if z%3=2 then c/z-2/(3*(z:ℚ)-2) else 0)
  let Q : Finset ℕ := {19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65921,67073,67777,70529,74177}
  let m : ℚ := 1/54000
  have low : ∀ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ), z ∉ ({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ) → 16000 ≤ z := by decide +kernel
  have floor (z : ℕ) (hz : z ∈ S) : 16000 ≤ z := by
    by_cases hl : z < 75000
    · exact low z (cover z hz hl) (fun h => none z h hz)
    · exact (by decide : 16000≤75000).trans (Nat.le_of_not_gt hl)
  have upper := LowIndexRate.linear_rate S (hc.trans (by decide))
    (fun z hz => (by decide : 13313 ≤ 16000).trans (floor z hz))
  change c*((∏ z ∈ S,(z:ℚ)/(z-1))-1)-
    (∑ z ∈ S.filter (fun z => z%3=2),(c/z-2/(3*(z:ℚ)-2))) ≤ ∑ z ∈ S,w z at upper
  apply upper.trans_lt
  have count : (S.erase 65537).card ≤ 6 := by
    rw [Finset.card_erase_of_mem h65537]
    omega
  have classify : ∀ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ), z ∉ ({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ) → z≠65537 → z∈Q := by
    dsimp only [Q]
    decide +kernel
  have slot := LowIndexRate.slots (S.erase 65537) Q w m 6 count (by norm_num [m]) (by
    intro z hz hout
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hz
    by_cases hl : z < 75000
    · exact False.elim (hout (classify z (cover z hm hl) (fun h => none z h hm) hne))
    · have tail := LowIndexRate.tail_weight z 75000 (by decide) (Nat.le_of_not_gt hl)
      exact tail.trans (by norm_num [m,c]))
  have split : (∑ z ∈ S,w z) = (∑ z ∈ S.erase 65537,w z)+w 65537 := by
    exact (Finset.sum_erase_add S w h65537).symm
  rw [split]
  apply (add_le_add slot (le_refl (w 65537))).trans_lt
  dsimp only [Q,w,m,c]
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem exists_small_anchor {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    ∃ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ), z∈S := by
  have ha0 : 0<padicValNat 2 n := (by decide : 0<48).trans_le ha48
  have h2 : 2∣n := dvd_of_one_le_padicValNat ha0
  have floor : ∀z∈S,2100≤z :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
      (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  obtain ⟨h65537,hno3,hno7⟩ := LowerDirect.four_restrictions hn h2
    (DirectEight.seed_repeats hn hS h2 h5 floor) small ha hu
  have hno43 := DirectFourClosure.not_forty_three hn hS hadm hfat h5 ha0 ha hu
  have cover : ∀ z∈S,z<75000 → z∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ) := by
    intro z hz hl
    have hd := pure z hz (hl.trans (by decide))
    rw [ha] at hd
    exact DirectFourMenu.menu ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz))
      hl hu hno3 hno7 hno43 hd
  by_contra! none
  have low : ∀ z∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ), z∉({4673,5441,5953,6977,7873,12161,14657,15937} : Finset ℕ) → 16000≤z := by decide +kernel
  have high (z : ℕ) (hz : z∈S) : 16000≤z := by
    by_cases hl : z<75000
    · exact low z (cover z hz hl) (fun h => none z h hz)
    · exact (by decide : 16000≤75000).trans (Nat.le_of_not_gt hl)
  have htwo := LowerDirect.two_of_floor
    (fun z hz => (by decide : 13313≤16000).trans (high z hz)) hthick
  have hi := rate_without_anchors hc h65537 cover none
  have lo := KernelRestriction.necessary (B:=S.filter (fun z => z%3=2)) (L:=7000)
    hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 htwo
    (Or.inr rfl) (fun z hz => (by decide : 7000≤16000).trans (high z hz))
    (Finset.filter_subset _ _) (fun z hz => (Finset.mem_filter.mp hz).2)
  exact (not_lt_of_ge hi.le) ((LowerDirect.least_rate
    (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt lo)

end DirectFourAnchors

end

section

/- Odd-cofactor consequences of the eight finite anchors. The period reduction
is the elementary division algorithm, following #70377 DirectEight.period_dvd. -/
namespace DirectFourCofactors

private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^16)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^16)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(16*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^16)^(u%k))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k,Nat.mod_lt _ hk⟩ hr
  rw [←Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

/-- Each possible small anchor forces the corresponding odd cofactor divisor. -/
theorem cofactor_of_anchor {p u : ℕ}
    (hp : p∈({4673,5441,5953,6977,7873,12161,14657,15937}:Finset ℕ))
    (hd : p∣2^(16*u)+1) :
    ∃ d∈({73,17,31,109,41,95,229,83}:Finset ℕ),d∣u := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨73,by decide,?_⟩
    exact period_dvd (p:=4673) (k:=146) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨17,by decide,?_⟩
    exact period_dvd (p:=5441) (k:=34) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨31,by decide,?_⟩
    exact period_dvd (p:=5953) (k:=62) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨109,by decide,?_⟩
    exact period_dvd (p:=6977) (k:=218) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨41,by decide,?_⟩
    exact period_dvd (p:=7873) (k:=82) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨95,by decide,?_⟩
    exact period_dvd (p:=12161) (k:=190) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨229,by decide,?_⟩
    exact period_dvd (p:=14657) (k:=458) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨83,by decide,?_⟩
    exact period_dvd (p:=15937) (k:=166) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd

end DirectFourCofactors

end

section

/- Physical cofactor alternative from the checked eight-anchor envelope. -/
namespace DirectFourCases

theorem cofactor_cases {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    ∃ d ∈ ({73,17,31,109,41,95,229,83} : Finset ℕ), d∣u := by
  obtain ⟨z,hz,hzS⟩ := DirectFourAnchors.exists_small_anchor hn hS hadm hfat h3 h5 h7 h19 h31
    small h223 h991 h1783 ha48 hthick hc pure ha hu
  have hsmall : z < 280000 := by
    have : ∀ z ∈ ({4673,5441,5953,6977,7873,12161,14657,15937}:Finset ℕ), z<280000 := by decide
    exact this z hz
  have hd := pure z hzS hsmall
  rw [ha] at hd
  exact DirectFourCofactors.cofactor_of_anchor hz hd

end DirectFourCases

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/
namespace TwoTwentyNineLucas

set_option maxRecDepth 5000

theorem prime_65537 : Nat.Prime 65537 := by
  refine lucas_primality 65537 (3 : ZMod 65537) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 65537-1=2^16 by decide +kernel] at hd
  have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
  subst r
  reduce_mod_char
  decide

theorem prime_102593 : Nat.Prime 102593 := by
  refine lucas_primality 102593 (3 : ZMod 102593) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 102593-1=2^6*7*229 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 229)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1035409 : Nat.Prime 1035409 := by
  refine lucas_primality 1035409 (13 : ZMod 1035409) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1035409-1=2^4*3*11*37*53 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 53)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_5741893 : Nat.Prime 5741893 := by
  refine lucas_primality 5741893 (2 : ZMod 5741893) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 5741893-1=2^2*3^2*13*12269 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 12269)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_27917 : Nat.Prime 27917 := by
  refine lucas_primality 27917 (2 : ZMod 27917) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 27917-1=2^2*7*997 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 997)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_18313553 : Nat.Prime 18313553 := by
  refine lucas_primality 18313553 (3 : ZMod 18313553) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 18313553-1=2^4*41*27917 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_27917).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_474357649807 : Nat.Prime 474357649807 := by
  refine lucas_primality 474357649807 (3 : ZMod 474357649807) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 474357649807-1=2*3^2*1439*18313553 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1439)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_18313553).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_33148414754521377158661653339009 : Nat.Prime 33148414754521377158661653339009 := by
  refine lucas_primality 33148414754521377158661653339009 (3 : ZMod 33148414754521377158661653339009) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 33148414754521377158661653339009-1=2^7*229*401*1035409*5741893*474357649807 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 229)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 401)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1035409).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5741893).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_474357649807).mp h
    subst r
    reduce_mod_char
    decide

end TwoTwentyNineLucas

end

section

/- The 229 alternative entails one of the seven other small-anchor alternatives.
It supplies four repeated primes. Without another anchor, the three remaining
slots cannot achieve the strict discounted rate above 182 parts per million. -/
namespace Direct229
open Finset DirectSixRates

private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^16)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^16)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(16*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^16)^(u%k))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k,Nat.mod_lt _ hk⟩ hr
  rw [←Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

theorem other_divisor {p u : ℕ}
    (hp : p∈({4673,5441,5953,6977,7873,12161,15937}:Finset ℕ))
    (hd : p∣2^(16*u)+1) :
    ∃ d∈({73,17,31,109,41,95,83}:Finset ℕ),d∣u := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨73,by decide,?_⟩
    exact period_dvd (p:=4673) (k:=146) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨17,by decide,?_⟩
    exact period_dvd (p:=5441) (k:=34) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨31,by decide,?_⟩
    exact period_dvd (p:=5953) (k:=62) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨109,by decide,?_⟩
    exact period_dvd (p:=6977) (k:=218) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨41,by decide,?_⟩
    exact period_dvd (p:=7873) (k:=82) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨95,by decide,?_⟩
    exact period_dvd (p:=12161) (k:=190) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd
  · refine ⟨83,by decide,?_⟩
    exact period_dvd (p:=15937) (k:=166) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) hd

theorem alternatives {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    ∃ d ∈ ({73,17,31,109,41,95,83} : Finset ℕ), d∣u := by
  obtain ⟨d,hd,du⟩ := DirectFourCases.cofactor_cases hn hS hadm hfat h3 h5 h7 h19 h31 small
    h223 h991 h1783 ha48 hthick hc pure ha hu
  by_contra! noDiv
  have h229 : 229∣u := by
    have eq : d=229 := by
      by_contra ne
      have member := (by decide +kernel : ∀d∈({73,17,31,109,41,95,229,83} : Finset ℕ),d≠229 → d∈({73,17,31,109,41,95,83} : Finset ℕ)) d hd ne
      exact noDiv d member du
    exact eq ▸ du
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha48)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have rest := LowerDirect.four_restrictions hn h2 rep small ha hu
  have no43 := DirectFourClosure.not_forty_three hn hS hadm hfat h5 ((by decide : 0<48).trans_le ha48) ha hu
  have lift (p : ℕ) (h : p∣2^(16*229)+1) : p∣2^padicValNat 2 n+1 := ha ▸ DirectFourCardinal.lift_four h229 hu h
  let T : Finset ℕ := {14657,65537,102593,33148414754521377158661653339009}
  have forced : T⊆S := by
    intro p hp
    have pri : ∀x∈T,x.Prime := by
      intro x hx
      simp only [T,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · norm_num
      · exact TwoTwentyNineLucas.prime_65537
      · exact TwoTwentyNineLucas.prime_102593
      · exact TwoTwentyNineLucas.prime_33148414754521377158661653339009
    exact rep p (pri p hp) ((by decide +kernel : ∀x∈T,5<x) p hp)
      ((by decide +kernel : ∀x∈T,x%3=2) p hp) (lift p ((by decide +kernel : ∀x∈T,x∣2^(16*229)+1) p hp))
  let M : Finset ℕ := ({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ)
  let A : Finset ℕ := {4673,5441,5953,6977,7873,12161,15937}
  have cover (z : ℕ) (hz : z∈S) (hl : z<75000) : z∈M := by
    have h := pure z hz (hl.trans (by decide))
    rw [ha] at h
    exact DirectFourMenu.menu ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz))
      hl hu rest.2.1 rest.2.2 no43 h
  have out (z : ℕ) (hz : z∈S) : z∉A := by
    intro h
    have sm := (by decide +kernel : ∀x∈A,x<280000) z h
    have sd := pure z hz sm
    rw [ha] at sd
    obtain ⟨v,hv,dv⟩ := other_divisor h sd
    exact noDiv v hv dv
  have fl (z : ℕ) (hz : z∈S) : 7000≤z := by
    by_contra! low
    exact (out z hz) ((by decide +kernel : ∀x∈M,x<7000 → x∈A) z (cover z hz (low.trans (by decide))) low)
  have Tsize : T.card=4 := by decide +kernel
  have size := Finset.card_le_card forced
  have htwo : 2≤S.card := (by rw [Tsize];decide : 2≤T.card).trans size
  have lo := DirectRate182.lower (B:=S.filter (fun z => z%3=2)) hn hS hadm hfat
    h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 htwo fl (Finset.filter_subset _ _)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have wsmall : ∀z∈S\T,weight z≤39/1000000 := by
    intro z hz
    obtain ⟨zs,zt⟩ := Finset.mem_sdiff.mp hz
    by_cases low : z<75000
    · exact (by decide +kernel : ∀x∈M,x∉T → x∉A → weight x≤39/1000000) z (cover z zs low) zt (out z zs)
    · exact (tail_weight z 75000 (by decide) (Nat.le_of_not_gt low)).trans (by norm_num)
  have slotSum := Finset.sum_le_sum wsmall
  have slots3 : (S\T).card≤3 := by rw [Finset.card_sdiff_of_subset forced,Tsize]; exact Nat.sub_le_sub_right hc 4
  have upper : ∑z∈S,weight z ≤ 182/1000000 := by
    rw [←Finset.sum_sdiff forced]
    apply (add_le_add slotSum (le_refl _)).trans
    simp only [Finset.sum_const,nsmul_eq_mul]
    have q : ((S\T).card:ℚ)≤3 := by exact_mod_cast slots3
    have m := mul_le_mul_of_nonneg_right q (by norm_num : (0:ℚ)≤39/1000000)
    exact (add_le_add m (le_refl _)).trans (by decide +kernel)
  have lin := linear_rate S hc (fun z hz => (by decide : 3329≤7000).trans (fl z hz))
  exact (not_lt_of_ge (lin.trans upper)) lo

end Direct229

end

section

/- Prime certificates for selected divisors of the fixed exponent-1744 seed.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/
namespace DirectFour109Lucas

set_option maxRecDepth 5000

theorem prime_175418497 : Nat.Prime 175418497 := by
  refine lucas_primality 175418497 (5 : ZMod 175418497) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 175418497-1=2^7*3^2*11*109*127 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 109)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 127)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_154877 : Nat.Prime 154877 := by
  refine lucas_primality 154877 (2 : ZMod 154877) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 154877-1=2^2*31*1249 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1249)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_4116643 : Nat.Prime 4116643 := by
  refine lucas_primality 4116643 (3 : ZMod 4116643) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4116643-1=2*3*179*3833 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 179)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3833)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_42079838982127 : Nat.Prime 42079838982127 := by
  refine lucas_primality 42079838982127 (3 : ZMod 42079838982127) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 42079838982127-1=2*3*11*154877*4116643 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_154877).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_4116643).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_9081635623247840421845761 : Nat.Prime 9081635623247840421845761 := by
  refine lucas_primality 9081635623247840421845761 (35 : ZMod 9081635623247840421845761) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 9081635623247840421845761-1=2^8*3*5*31*109*16633*42079838982127 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 109)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 16633)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_42079838982127).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_50333 : Nat.Prime 50333 := by
  refine lucas_primality 50333 (2 : ZMod 50333) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 50333-1=2^2*12583 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 12583)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_301999 : Nat.Prime 301999 := by
  refine lucas_primality 301999 (3 : ZMod 301999) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 301999-1=2*3*50333 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_50333).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_37768598939 : Nat.Prime 37768598939 := by
  refine lucas_primality 37768598939 (2 : ZMod 37768598939) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 37768598939-1=2*7*8933*301999 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 8933)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_301999).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_18884299469501 : Nat.Prime 18884299469501 := by
  refine lucas_primality 18884299469501 (2 : ZMod 18884299469501) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 18884299469501-1=2^2*5^3*37768598939 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37768598939).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_37768598939003 : Nat.Prime 37768598939003 := by
  refine lucas_primality 37768598939003 (2 : ZMod 37768598939003) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 37768598939003-1=2*18884299469501 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_18884299469501).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_691139211252664387247610936257 : Nat.Prime 691139211252664387247610936257 := by
  refine lucas_primality 691139211252664387247610936257 (3 : ZMod 691139211252664387247610936257) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 691139211252664387247610936257-1=2^6*13*97*109*113*971*18959*37768598939003 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 97)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 109)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 113)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 971)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 18959)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37768598939003).mp h
    subst r
    reduce_mod_char
    decide

end DirectFour109Lucas

end

section

/- Fixed index-four source witnesses for the 109 divisor branch.
The integer factors are FactorDB hints; all primes and modular divisibilities
are checked in Lean. Seed and unique-supplier rules are @adammcarter's,
via @overhex's public #70377 and the DirectSevenRules wrapper. -/
namespace DirectFour109
open Finset

theorem seed_lift {u d p : ℕ} (hu : Odd u) (hd : d∣u)
    (seed : p∣2^(16*d)+1) : p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact seed.trans hl

theorem five_forced {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 109∣u) :
    ({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ) ⊆ S := by
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*109)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have a : 6977∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have b : 65537∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have c : 175418497∈S := absent _ 1291 DirectFour109Lucas.prime_175418497 (by decide)
    (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have d : 9081635623247840421845761∈S := absent _ 1193 DirectFour109Lucas.prime_9081635623247840421845761
    (by decide) (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have e : 691139211252664387247610936257∈S := rep _ DirectFour109Lucas.prime_691139211252664387247610936257
    (by decide) (by decide) (lift _ (by decide +kernel))
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption

end DirectFour109

end

section

/- A five-witness discounted envelope for the index-four 109 branch.
The Euler and discounted-rate inequalities are @drdedge/@overhex's registered
machinery; only the finite support allocation and rational endpoints are new. -/
namespace DirectFour109
open Finset DirectSixRates

private theorem residue_weight {z : ℕ} (hz : 18000≤z) (hr : z%3=2) :
    weight z ≤ 56/1000000 := by
  have hx : (18000:ℚ)≤z := by exact_mod_cast hz
  let c : ℚ := 4/3*(7866/7862)
  have he : (1003/1000)*c/((z:ℚ)-1)-c/z =
      (3/1000)*c/((z:ℚ)-1)+c/((z:ℚ)*((z:ℚ)-1)) := by
    field_simp [show (z:ℚ)≠0 by linarith, show (z:ℚ)-1≠0 by linarith]
    ring
  have h1 : (3/1000)*c/((z:ℚ)-1) ≤ (3/1000)*c/17999 :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by norm_num) (by linarith)
  have h2 : c/((z:ℚ)*((z:ℚ)-1)) ≤ c/(18000*17999) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by norm_num) (by nlinarith)
  have h3 : 2/(3*(z:ℚ)-2) ≤ 2/53998 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  rw [weight,if_pos hr]
  change (1003/1000)*c/((z:ℚ)-1)-(c/z-2/(3*(z:ℚ)-2)) ≤ _
  have hn : (3/1000)*c/17999+c/(18000*17999)+2/53998 < (56:ℚ)/1000000 := by norm_num [c]
  linarith

theorem outside_weight {z : ℕ} (h : 24000≤z ∨ (18000≤z ∧ z%3=2)) :
    weight z ≤ 56/1000000 := by
  rcases h with h | ⟨h,r⟩
  · exact (tail_weight z 24000 (by decide) h).trans (by norm_num)
  · exact residue_weight h r

theorem small_envelope {S : Finset ℕ} (hc : S.card≤6)
    (hT : ({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,3329≤z)
    (cover : ∀z∈S, z∉({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ) →
      24000≤z ∨ (18000≤z ∧ z%3=2)) : rate S < 164/1000000 := by
  let T : Finset ℕ := {6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257}
  have hTc : T.card=5 := by decide
  have hcard : (S\T).card≤1 := by rw [card_sdiff_of_subset hT,hTc];omega
  have bound : ∑z∈S\T, weight z ≤ 56/1000000 := by
    calc _ ≤ ∑_z∈S\T, (56/1000000:ℚ) := sum_le_sum (fun z hz =>
              outside_weight (cover z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2))
         _ = ((S\T).card:ℚ)*(56/1000000) := by simp
         _ ≤ _ := by have h : ((S\T).card:ℚ)≤1 := by exact_mod_cast hcard
                     linarith
  have endpoint : (56/1000000:ℚ)+∑z∈T,weight z < 164/1000000 := by norm_num [T,weight]
  have split : (∑z∈S,weight z)=(∑z∈S\T,weight z)+∑z∈T,weight z := (sum_sdiff hT).symm
  exact (linear (hc.trans (by decide)) floor).trans_lt (by rw [split];linarith)

theorem seven_envelope {S : Finset ℕ} (hc : S.card=7)
    (floor : ∀z∈S, S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (h6977 : 6977∈S) (h65537 : 65537∈S) : rate S < 164/1000000 := by
  have he := KernelRestriction.euler_bound floor fat
  rw [hc] at he
  norm_num at he
  have sub : ({6977,65537}:Finset ℕ) ⊆ S.filter (fun z => z%3=2) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [h6977,h65537]
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun z:ℕ =>
    (4/3*(7866/7862))/(z:ℚ)-2/(3*(z:ℚ)-2)) sub (by
      intro z hz _
      have h := floor z (mem_filter.mp hz).1
      rw [hc] at h
      have hx : (10:ℚ)≤z := by exact_mod_cast h
      apply sub_nonneg.mpr
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith)
  norm_num at hs
  norm_num [rate,prod_div_distrib,sum_sub_distrib]
  linarith

theorem outside_floor {S : Finset ℕ}
    (hT : ({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    {q : ℕ} (hq : q∈S)
    (hn : q∉({6977,65537,175418497,9081635623247840421845761,691139211252664387247610936257} : Finset ℕ)) :
    18000≤q := by
  have hcard : 6≤S.card := by
    have hh := card_le_card (insert_subset hq hT)
    rw [card_insert_of_notMem hn] at hh
    norm_num at hh
    exact hh
  have sub : ({6977,65537,q}:Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hT (by simp)
    · exact hT (by simp)
    · exact hq
  have hb := (DirectSixClosure.partial_product_le sub hcard floor).trans fat
  have neq : q≠6977 ∧ q≠65537 := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨hn.1,hn.2.1⟩
  norm_num [neq.1,neq.2,Ne.symm neq.1,Ne.symm neq.2] at hb
  have hq9 : (9:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  by_contra! small
  have hq18 : (q:ℚ)≤18000 := by exact_mod_cast small.le
  rw [div_le_iff₀ (show (0:ℚ)<6969*(65529*((q:ℚ)-2-6)) by nlinarith)] at hb
  nlinarith


end DirectFour109

end

section

/- The 109 divisor of the odd cofactor is impossible in the pure index-four
branch of @overhex's #70377. Seven slots, the inherited admissibility and the
actual discounted necessary rate are used explicitly. No uniform bound or
remaining index-four case is asserted. -/
namespace DirectFour109
open Finset DirectSixRates

private theorem menu_residue {q : ℕ}
    (hm : q∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ))
    (lo : 18000≤q) (hi : q<24000) : q%3=2 := by
  simp only [mem_insert,mem_singleton] at hm
  have : q=19841 := by omega
  subst q
  decide

theorem not_109 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n)
    (hc : S.card≤7) (eqn : padicValNat 2 n=16*u) (odd : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^padicValNat 2 n+1) : ¬109∣u := by
  intro hd
  have hpos := (by decide : 1≤48).trans ha
  have h2 : 2∣n := dvd_of_one_le_padicValNat hpos
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have sub := five_forced hn hS h2 h5 h19 floor small eqn odd hd
  have card : 5≤S.card := by have h := card_le_card sub;norm_num at h;exact h
  have fl (z : ℕ) (hz : z∈S) : 3329≤z := by
    have h := KernelRestriction.kernel_min_card (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat z hz
    clear * - h card
    omega
  have low := KernelRestriction.necessary (L:=2622) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    ((by decide : 2≤5).trans card) (Or.inl rfl)
    (fun z hz => (by decide : 2622≤3329).trans (fl z hz))
    (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have lo : (164:ℚ)/1000000 < rate S := by
    have hmin (p q : Prop) [Decidable p] [Decidable q] :
        (164:ℚ)/1000000 ≤ (if p then (if q then 164 else 349) else if q then 239 else 424)/1000000 := by
      split_ifs <;> norm_num
    exact (hmin (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt low
  by_cases six : S.card≤6
  · have rep := DirectEight.seed_repeats hn hS h2 h5 floor
    obtain ⟨_,no3,no7⟩ := LowerDirect.four_restrictions hn h2 rep small eqn odd
    have no43 := DirectFourClosure.not_forty_three hn hS adm fat h5 hpos eqn odd
    apply (not_lt_of_ge (small_envelope six sub fl ?_).le) lo
    intro z hz hout
    by_cases big : 24000≤z
    · exact Or.inl big
    · have hl : z<24000 := Nat.lt_of_not_ge big
      have above := outside_floor sub (fun z hz => (adm z hz).2) fat hz hout
      have pp : z∣2^(16*u)+1 := by simpa only [eqn] using pure z hz (hl.trans (by decide))
      have menu := DirectFourMenu.menu ((hS z).mp hz).1
        ((by decide : 2<2100).trans_le (floor z hz)) (hl.trans (by decide)) odd no3 no7 no43 pp
      exact Or.inr ⟨above,menu_residue menu above hl⟩
  · have seven : S.card=7 := by clear * - hc six;omega
    exact (not_lt_of_ge (seven_envelope seven (fun z hz => (adm z hz).2) fat
      (sub (by simp)) (sub (by simp))).le) lo

end DirectFour109

end

section

/- Prime certificates for selected divisors of the fixed exponent-1328 seed.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/
namespace DirectFour83Lucas

set_option maxRecDepth 5000

theorem prime_339430154689 : Nat.Prime 339430154689 := by
  refine lucas_primality 339430154689 (7 : ZMod 339430154689) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 339430154689-1=2^6*3^2*83*461*15401 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 83)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 461)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 15401)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_14973499 : Nat.Prime 14973499 := by
  refine lucas_primality 14973499 (3 : ZMod 14973499) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 14973499-1=2*3^4*17*5437 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5437)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_59893997 : Nat.Prime 59893997 := by
  refine lucas_primality 59893997 (2 : ZMod 59893997) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 59893997-1=2^2*14973499 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_14973499).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_838515959 : Nat.Prime 838515959 := by
  refine lucas_primality 838515959 (7 : ZMod 838515959) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 838515959-1=2*7*59893997 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_59893997).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1028919454842049 : Nat.Prime 1028919454842049 := by
  refine lucas_primality 1028919454842049 (17 : ZMod 1028919454842049) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1028919454842049-1=2^6*3*7*11*83*838515959 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 83)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_838515959).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_30013 : Nat.Prime 30013 := by
  refine lucas_primality 30013 (2 : ZMod 30013) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 30013-1=2^2*3*41*61 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 61)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_425519 : Nat.Prime 425519 := by
  refine lucas_primality 425519 (29 : ZMod 425519) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 425519-1=2*151*1409 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 151)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1409)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1048447 : Nat.Prime 1048447 := by
  refine lucas_primality 1048447 (5 : ZMod 1048447) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1048447-1=2*3^2*7*53*157 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 53)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 157)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_4193789 : Nat.Prime 4193789 := by
  refine lucas_primality 4193789 (2 : ZMod 4193789) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4193789-1=2^2*1048447 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1048447).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_100650937 : Nat.Prime 100650937 := by
  refine lucas_primality 100650937 (5 : ZMod 100650937) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 100650937-1=2^3*3*4193789 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_4193789).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1937933140999 : Nat.Prime 1937933140999 := by
  refine lucas_primality 1937933140999 (3 : ZMod 1937933140999) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1937933140999-1=2*3*3209*100650937 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3209)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_100650937).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_5659846138409757443 : Nat.Prime 5659846138409757443 := by
  refine lucas_primality 5659846138409757443 (2 : ZMod 5659846138409757443) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 5659846138409757443-1=2*37*61*647*1937933140999 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 61)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 647)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1937933140999).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_663490630862181023420758843785056257 : Nat.Prime 663490630862181023420758843785056257 := by
  refine lucas_primality 663490630862181023420758843785056257 (11 : ZMod 663490630862181023420758843785056257) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 663490630862181023420758843785056257-1=2^12*3^3*83*30013*425519*5659846138409757443 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 83)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_30013).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_425519).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5659846138409757443).mp h
    subst r
    reduce_mod_char
    decide

end DirectFour83Lucas

end

section

/- Fixed index-four source witnesses for the 83 divisor branch.
The integer factors come from the Cunningham tables; FactorDB supplied auxiliary
factorization hints. All primes and modular divisibilities
are checked in Lean. Seed and unique-supplier rules are @adammcarter's,
via @overhex's public #70377 and the DirectSevenRules wrapper. -/
namespace DirectFour83
open Finset

theorem seed_lift {u d p : ℕ} (hu : Odd u) (hd : d∣u)
    (seed : p∣2^(16*d)+1) : p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact seed.trans hl

theorem five_forced {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 83∣u) :
    ({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ) ⊆ S := by
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*83)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have a : 15937∈S := absent _ 13 (by norm_num) (by decide) (lift _ (by decide +kernel))
    (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have b : 65537∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have c : 339430154689∈S := absent _ 11 DirectFour83Lucas.prime_339430154689 (by decide)
    (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have d : 1028919454842049∈S := absent _ 29 DirectFour83Lucas.prime_1028919454842049
    (by decide) (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  have e : 663490630862181023420758843785056257∈S := absent _ 53 DirectFour83Lucas.prime_663490630862181023420758843785056257
    (by decide) (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption

/-- The period reduction is copied from target_scan's checked DirectFourCofactors,
which credits @overhex #70377's division-algorithm helper. -/
private theorem period_dvd {p d k u : ℕ} (hd : d ∣ k) (hk : 0 < k)
    (cycle : (2^16)^k ≡ 1 [MOD p])
    (tab : ∀ i : Fin k, p ∣ (2^16)^i.val+1 → d ∣ i.val)
    (root : p ∣ 2^(16*u)+1) : d ∣ u := by
  have hm := (cycle.pow (u/k)).mul_right ((2^16)^(u%k))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := tab ⟨u%k,Nat.mod_lt _ hk⟩ hr
  rw [←Nat.div_add_mod u k]
  exact dvd_add (hd.trans (dvd_mul_right k (u/k))) hmod

theorem seed_7873 {u : ℕ} (hd : 7873∣2^(16*u)+1) : 41∣u :=
  period_dvd (p:=7873) (k:=82) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hd

theorem seed_12161 {u : ℕ} (hd : 12161∣2^(16*u)+1) : 95∣u :=
  period_dvd (p:=12161) (k:=190) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) hd

end DirectFour83

end

section

/- Five forced index-four witnesses leave at most two discounted slots.
The Euler majorant is the checked DirectSixRates helper, based on @overhex's
#70377 and the registered @drdedge path/Euler estimates. -/
namespace DirectFour83
open Finset DirectSixRates

private theorem menu_weight {z : ℕ}
    (hm : z∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ))
    (lo : 7000≤z) (h41 : z≠7873) (h95 : z≠12161) (h83 : z≠15937) (h229 : z≠14657) :
    weight z≤40/1000000 := by
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [weight] at *

theorem weight_bound {z : ℕ} (lo : 7000≤z) (h41 : z≠7873) (h95 : z≠12161)
    (h83 : z≠15937) (h229 : z≠14657)
    (menu : z<75000 → z∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177} : Finset ℕ)) :
    weight z≤40/1000000 := by
  by_cases cut : z<75000
  · exact menu_weight (menu cut) lo h41 h95 h83 h229
  · exact (tail_weight z 75000 (by decide) (Nat.le_of_not_gt cut)).trans (by norm_num)

theorem envelope {S : Finset ℕ} (hc : S.card≤7)
    (hT : ({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,7000≤z)
    (cover : ∀z∈S, z∉({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ) → z≠14657 → weight z≤40/1000000) :
    rate S <182/1000000 := by
  let T : Finset ℕ := {15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257}
  have hTc : T.card=5 := by decide
  have hcard : (S\T).card≤2 := by rw [card_sdiff_of_subset hT,hTc];omega
  have h := slots (S\T) {14657} weight (40/1000000) 2 hcard (by norm_num) (by
    intro z hz hn
    apply cover z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
    simpa only [mem_singleton] using hn)
  have endpoint : (2*(40/1000000:ℚ)+∑z∈({14657}:Finset ℕ),max (weight z-40/1000000) 0)+
      ∑z∈T,weight z <182/1000000 := by norm_num [T,weight]
  have split : (∑z∈S,weight z)=(∑z∈S\T,weight z)+∑z∈T,weight z := (sum_sdiff hT).symm
  exact (linear hc (fun z hz => (by decide : 3329≤7000).trans (floor z hz))).trans_lt (by rw [split];linarith)

theorem outside_floor {S : Finset ℕ}
    (hT : ({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    {q : ℕ} (hq : q∈S)
    (hn : q∉({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257} : Finset ℕ)) :
    7000≤q := by
  have hcard : 6≤S.card := by
    have hh := card_le_card (insert_subset hq hT)
    rw [card_insert_of_notMem hn] at hh
    norm_num at hh
    exact hh
  have sub : ({15937,65537,q}:Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hT (by simp)
    · exact hT (by simp)
    · exact hq
  have hb := (DirectSixClosure.partial_product_le sub hcard floor).trans fat
  have neq : q≠15937 ∧ q≠65537 := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨hn.1,hn.2.1⟩
  norm_num [neq.1,neq.2,Ne.symm neq.1,Ne.symm neq.2] at hb
  have hq9 : (9:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  by_contra! small
  have hq18 : (q:ℚ)≤7000 := by exact_mod_cast small.le
  rw [div_le_iff₀ (show (0:ℚ)<15929*(65529*((q:ℚ)-2-6)) by nlinarith)] at hb
  nlinarith


end DirectFour83

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/
namespace FortyOneLucas

set_option maxRecDepth 5000

theorem prime_65537 : Nat.Prime 65537 := by
  refine lucas_primality 65537 (3 : ZMod 65537) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 65537-1=2^16 by decide +kernel] at hd
  have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
  subst r
  reduce_mod_char
  decide

theorem prime_47402561 : Nat.Prime 47402561 := by
  refine lucas_primality 47402561 (11 : ZMod 47402561) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 47402561-1=2^6*5*41*3613 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3613)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_92172833 : Nat.Prime 92172833 := by
  refine lucas_primality 92172833 (3 : ZMod 92172833) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 92172833-1=2^5*941*3061 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 941)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3061)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_553036999 : Nat.Prime 553036999 := by
  refine lucas_primality 553036999 (3 : ZMod 553036999) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 553036999-1=2*3*92172833 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_92172833).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_591100350038949953 : Nat.Prime 591100350038949953 := by
  refine lucas_primality 591100350038949953 (3 : ZMod 591100350038949953) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 591100350038949953-1=2^6*41*71*5737*553036999 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 71)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5737)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_553036999).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_13307461 : Nat.Prime 13307461 := by
  refine lucas_primality 13307461 (6 : ZMod 13307461) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 13307461-1=2^2*3*5*257*863 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 257)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 863)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1776230230835549 : Nat.Prime 1776230230835549 := by
  refine lucas_primality 1776230230835549 (2 : ZMod 1776230230835549) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1776230230835549-1=2^2*23*97*14957*13307461 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 23)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 97)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 14957)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_13307461).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1668576469005068046209 : Nat.Prime 1668576469005068046209 := by
  refine lucas_primality 1668576469005068046209 (3 : ZMod 1668576469005068046209) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1668576469005068046209-1=2^7*41*179*1776230230835549 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 179)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1776230230835549).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_84649 : Nat.Prime 84649 := by
  refine lucas_primality 84649 (13 : ZMod 84649) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 84649-1=2^3*3*3527 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3527)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_107813198851 : Nat.Prime 107813198851 := by
  refine lucas_primality 107813198851 (3 : ZMod 107813198851) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 107813198851-1=2*3*5^2*7*1213*84649 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1213)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_84649).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_281581 : Nat.Prime 281581 := by
  refine lucas_primality 281581 (2 : ZMod 281581) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 281581-1=2^2*3*5*13*19^2 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime_100511 : Nat.Prime 100511 := by
  refine lucas_primality 100511 (11 : ZMod 100511) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 100511-1=2*5*19*23^2 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 23)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide

theorem prime_37993159 : Nat.Prime 37993159 := by
  refine lucas_primality 37993159 (3 : ZMod 37993159) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 37993159-1=2*3^3*7*100511 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_100511).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_11808555662383313927 : Nat.Prime 11808555662383313927 := by
  refine lucas_primality 11808555662383313927 (5 : ZMod 11808555662383313927) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 11808555662383313927-1=2*317*1741*281581*37993159 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 317)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1741)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_281581).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37993159).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_506060190832207779694850270816882633281 : Nat.Prime 506060190832207779694850270816882633281 := by
  refine lucas_primality 506060190832207779694850270816882633281 (11 : ZMod 506060190832207779694850270816882633281) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 506060190832207779694850270816882633281-1=2^6*3*5*41*10099*107813198851*11808555662383313927 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 10099)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_107813198851).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_11808555662383313927).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_443731 : Nat.Prime 443731 := by
  refine lucas_primality 443731 (2 : ZMod 443731) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 443731-1=2*3*5*7*2113 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2113)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_4437311 : Nat.Prime 4437311 := by
  refine lucas_primality 4437311 (7 : ZMod 4437311) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4437311-1=2*5*443731 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_443731).mp h
    subst r
    reduce_mod_char
    decide

end FortyOneLucas

end

section

/- A finite trial-division certificate for the residual 104-digit factor of the 41 layer.
Only possible prime divisors congruent to 1 modulo 32 must be tested. -/
namespace DirectFortyOneFloor

def residual : ℕ := 24492833761041310536656873402834244095780303174333007510353720264021512839403520870136839288990440003841

private def clearRow (j : ℕ) : Bool := decide (j=0 ∨ ¬(32*j+1)∣residual)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page0 : (List.range 1024).all (fun j => clearRow (0+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page1 : (List.range 1024).all (fun j => clearRow (1024+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page2 : (List.range 1024).all (fun j => clearRow (2048+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page3 : (List.range 1024).all (fun j => clearRow (3072+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page4 : (List.range 1024).all (fun j => clearRow (4096+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page5 : (List.range 1024).all (fun j => clearRow (5120+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page6 : (List.range 1024).all (fun j => clearRow (6144+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page7 : (List.range 1024).all (fun j => clearRow (7168+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page8 : (List.range 1024).all (fun j => clearRow (8192+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page9 : (List.range 1024).all (fun j => clearRow (9216+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page10 : (List.range 1024).all (fun j => clearRow (10240+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page11 : (List.range 1024).all (fun j => clearRow (11264+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page12 : (List.range 1024).all (fun j => clearRow (12288+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page13 : (List.range 1024).all (fun j => clearRow (13312+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page14 : (List.range 1024).all (fun j => clearRow (14336+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page15 : (List.range 1024).all (fun j => clearRow (15360+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page16 : (List.range 1024).all (fun j => clearRow (16384+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page17 : (List.range 1024).all (fun j => clearRow (17408+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page18 : (List.range 1024).all (fun j => clearRow (18432+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page19 : (List.range 1024).all (fun j => clearRow (19456+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page20 : (List.range 1024).all (fun j => clearRow (20480+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page21 : (List.range 1024).all (fun j => clearRow (21504+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page22 : (List.range 1024).all (fun j => clearRow (22528+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page23 : (List.range 1024).all (fun j => clearRow (23552+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page24 : (List.range 1024).all (fun j => clearRow (24576+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page25 : (List.range 1024).all (fun j => clearRow (25600+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page26 : (List.range 1024).all (fun j => clearRow (26624+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page27 : (List.range 1024).all (fun j => clearRow (27648+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page28 : (List.range 1024).all (fun j => clearRow (28672+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page29 : (List.range 1024).all (fun j => clearRow (29696+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page30 : (List.range 1024).all (fun j => clearRow (30720+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private theorem page31 : (List.range 1024).all (fun j => clearRow (31744+j)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem lower {r : ℕ} (hp : r.Prime) (hr : r∣residual) : 1000000≤r := by
  by_contra! lt
  have odd : r≠2 := fun eq => (by decide +kernel : ¬2∣residual) (eq ▸ hr)
  have seed : r∣(2^41)^(2^4)+1 := hr.trans (by decide +kernel)
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hp (by have := hp.two_le; omega) seed
  norm_num at hj
  have eq : r=32*j+1 := by omega
  have jl : j<32768 := by omega
  have pg : j/1024<32 := by omega
  have rem : j%1024∈List.range 1024 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have clear : clearRow j = true := by
    interval_cases idx : j/1024
    · have found := List.all_eq_true.mp page0 (j%1024) rem
      rwa [show 0+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page1 (j%1024) rem
      rwa [show 1024+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page2 (j%1024) rem
      rwa [show 2048+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page3 (j%1024) rem
      rwa [show 3072+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page4 (j%1024) rem
      rwa [show 4096+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page5 (j%1024) rem
      rwa [show 5120+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page6 (j%1024) rem
      rwa [show 6144+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page7 (j%1024) rem
      rwa [show 7168+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page8 (j%1024) rem
      rwa [show 8192+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page9 (j%1024) rem
      rwa [show 9216+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page10 (j%1024) rem
      rwa [show 10240+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page11 (j%1024) rem
      rwa [show 11264+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page12 (j%1024) rem
      rwa [show 12288+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page13 (j%1024) rem
      rwa [show 13312+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page14 (j%1024) rem
      rwa [show 14336+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page15 (j%1024) rem
      rwa [show 15360+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page16 (j%1024) rem
      rwa [show 16384+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page17 (j%1024) rem
      rwa [show 17408+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page18 (j%1024) rem
      rwa [show 18432+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page19 (j%1024) rem
      rwa [show 19456+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page20 (j%1024) rem
      rwa [show 20480+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page21 (j%1024) rem
      rwa [show 21504+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page22 (j%1024) rem
      rwa [show 22528+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page23 (j%1024) rem
      rwa [show 23552+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page24 (j%1024) rem
      rwa [show 24576+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page25 (j%1024) rem
      rwa [show 25600+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page26 (j%1024) rem
      rwa [show 26624+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page27 (j%1024) rem
      rwa [show 27648+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page28 (j%1024) rem
      rwa [show 28672+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page29 (j%1024) rem
      rwa [show 29696+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page30 (j%1024) rem
      rwa [show 30720+(j%1024)=j by omega] at found
    · have found := List.all_eq_true.mp page31 (j%1024) rem
      rwa [show 31744+(j%1024)=j by omega] at found
  have d : j=0 ∨ ¬(32*j+1)∣residual := of_decide_eq_true clear
  rcases d with e | e
  · have := hp.two_le
    omega
  · exact e (eq ▸ hr)

end DirectFortyOneFloor

end

section

/- The seven slots forced at the 41 layer contradict the 182ppm bound. -/
namespace DirectFortyOne

theorem impossible {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n) (ha48 : 48≤padicValNat 2 n)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (cap : S.card≤7) : ¬41∣u := by
  intro hd
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha48)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*41)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ DirectFourCardinal.lift_four hd hu hp
  obtain ⟨r,hpr,hr,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3
    DirectFortyOneFloor.residual (by decide +kernel)
  have rlarge := DirectFortyOneFloor.lower hpr hr
  have memr := rep r hpr ((by decide : 5<1000000).trans_le rlarge) res
    (lift r (hr.trans (by decide +kernel : DirectFortyOneFloor.residual∣2^(16*41)+1)))
  have m7873 : 7873∈S := absent 7873 127 (by norm_num) (by decide) (lift 7873 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have m65537 : 65537∈S := rep 65537 FortyOneLucas.prime_65537 (by decide) (by decide) (lift 65537 (by decide +kernel))
  have m47402561 : 47402561∈S := rep 47402561 FortyOneLucas.prime_47402561 (by decide) (by decide) (lift 47402561 (by decide +kernel))
  have m591100350038949953 : 591100350038949953∈S := rep 591100350038949953 FortyOneLucas.prime_591100350038949953 (by decide) (by decide) (lift 591100350038949953 (by decide +kernel))
  have m1668576469005068046209 : 1668576469005068046209∈S := rep 1668576469005068046209 FortyOneLucas.prime_1668576469005068046209 (by decide) (by decide) (lift 1668576469005068046209 (by decide +kernel))
  have m506060190832207779694850270816882633281 : 506060190832207779694850270816882633281∈S := absent 506060190832207779694850270816882633281 17 FortyOneLucas.prime_506060190832207779694850270816882633281 (by decide) (lift 506060190832207779694850270816882633281 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  let Q : Finset ℕ := {7873,65537,47402561,591100350038949953,1668576469005068046209,506060190832207779694850270816882633281}
  have no : r∉Q := fun h => (by decide +kernel : ∀x∈Q,¬x∣DirectFortyOneFloor.residual) r h hr
  have inc : Q⊆S := by
    intro z hz
    simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have card : (insert r Q).card=7 := by rw [Finset.card_insert_of_notMem no]; decide +kernel
  have eqset := Finset.eq_of_subset_of_card_le (Finset.insert_subset memr inc) (cap.trans_eq card.symm)
  have seven : S.card=7 := eqset ▸ card
  have rl : ∀z∈S,7000≤z := by
    rw [←eqset]
    intro z hz
    rcases Finset.mem_insert.mp hz with e | e
    · exact e ▸ (by decide : 7000≤1000000).trans rlarge
    · exact (by decide +kernel : ∀x∈Q,7000≤x) z e
  have lo := DirectRate182.lower (B:={65537}) hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48
    (seven ▸ (by decide : 2≤7)) rl (Finset.singleton_subset_iff.mpr m65537)
    (by intro z hz; rw [Finset.mem_singleton.mp hz])
  simp only [Finset.sum_singleton,Nat.cast_ofNat] at lo
  rw [←eqset,Finset.prod_insert no] at lo
  let f := fun z : ℕ => (z:ℚ)/(z-1)
  let c : ℚ := 4/3*(7866/7862)
  have nonneg : 0≤∏z∈Q,f z := by decide +kernel
  have ur : f r ≤ (1000000:ℚ)/999999 := by
    have rq : (1000000:ℚ)≤r := by exact_mod_cast rlarge
    dsimp [f]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have rate := sub_le_sub_right (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_right ur nonneg) 1) (by norm_num [c] : 0≤c)) (c/65537-2/(3*65537-2))
  have capRate : c*(((1000000:ℚ)/999999)*(∏z∈Q,f z)-1)-(c/65537-2/(3*65537-2)) ≤ 182/1000000 := by decide +kernel
  exact (not_lt_of_ge (rate.trans capRate)) lo

end DirectFortyOne

end

section

/- The 83 divisor of the odd cofactor is impossible in the pure index-four
branch of @overhex's #70377. This uses the independently checked 41 and95
exclusions and the sharper inherited 182ppm bound. Other residual branches
remain separate. -/
namespace DirectFour83
open Finset DirectSixRates

theorem not_83 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n)
    (hc : S.card≤7) (eqn : padicValNat 2 n=16*u) (odd : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^padicValNat 2 n+1) : ¬83∣u := by
  intro hd
  have hpos := (by decide : 1≤48).trans ha
  have h2 : 2∣n := dvd_of_one_le_padicValNat hpos
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have sub := five_forced hn hS h2 h5 h19 floor small eqn odd hd
  have card : 5≤S.card := by have h := card_le_card sub;norm_num at h;exact h
  have fl (z : ℕ) (hz : z∈S) : 7000≤z := by
    by_cases inside : z∈({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257}:Finset ℕ)
    · exact (by decide : ∀q∈({15937,65537,339430154689,1028919454842049,663490630862181023420758843785056257}:Finset ℕ),7000≤q) z inside
    · exact outside_floor sub (fun q hq => (adm q hq).2) fat hz inside
  have lo : (182:ℚ)/1000000 < rate S :=
    DirectRate182.lower (B:=S.filter (fun z => z%3=2)) hn hS adm fat h3 h5 h7 h19 h31 small
      h223 h991 h1783 ha ((by decide : 2≤5).trans card) fl
      (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have no41 := DirectFortyOne.impossible hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha eqn odd hc
  have no95 := DirectFourCardinal.exclude_95 hn hS h2 h5 h19 floor small eqn odd hc
  have no7873 : 7873∉S := fun hz => no41 (seed_7873 (by simpa only [eqn] using pure 7873 hz (by decide)))
  have no12161 : 12161∉S := fun hz => no95 (seed_12161 (by simpa only [eqn] using pure 12161 hz (by decide)))
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  obtain ⟨_,no3,no7⟩ := LowerDirect.four_restrictions hn h2 rep small eqn odd
  have no43 := DirectFourClosure.not_forty_three hn hS adm fat h5 hpos eqn odd
  apply (not_lt_of_ge (envelope hc sub fl ?_).le) lo
  intro z hz hout h229
  apply weight_bound (fl z hz) (fun he => no7873 (he ▸ hz)) (fun he => no12161 (he ▸ hz))
    (fun he => hout (by simp [he])) h229
  intro cut
  have pp : z∣2^(16*u)+1 := by simpa only [eqn] using pure z hz (cut.trans (by decide))
  exact DirectFourMenu.menu ((hS z).mp hz).1 ((by decide : 2<2100).trans_le (floor z hz))
    cut odd no3 no7 no43 pp

end DirectFour83

end

section

/-
# Arithmetic for the 73 cofactor at binary index four

The candidate factors4673 and1137948235396559809 were located in the Cunningham
November2026 table for2^1168+1. This file checks their primality and seed
membership, then uses a complementary factor rather than assuming any complete
factorization or primality of the remaining huge cofactor. All finite rows
are ordinary kernel decisions.
-/
namespace DirectFour73Arithmetic
set_option maxRecDepth 6000

theorem prime_large : Nat.Prime 1137948235396559809 := by
  refine lucas_primality 1137948235396559809 (19 : ZMod 1137948235396559809)
    (by reduce_mod_char) ?_
  intro q hq hd
  rw [show 1137948235396559809-1=2^6*3*13*73*349*86783*206203 by decide +kernel] at hd
  simp only [hq.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 13)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 349)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 86783)).mp h
    subst q
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 206203)).mp h
    subst q
    reduce_mod_char
    decide

def remainder : ℕ := (2^1168+1)/(4673*65537*1137948235396559809)

private theorem page0 : ∀ i : Fin 500,
    let j := 500*0+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page1 : ∀ i : Fin 500,
    let j := 500*1+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page2 : ∀ i : Fin 500,
    let j := 500*2+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page3 : ∀ i : Fin 500,
    let j := 500*3+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page4 : ∀ i : Fin 500,
    let j := 500*4+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page5 : ∀ i : Fin 500,
    let j := 500*5+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page6 : ∀ i : Fin 500,
    let j := 500*6+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page7 : ∀ i : Fin 500,
    let j := 500*7+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page8 : ∀ i : Fin 500,
    let j := 500*8+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page9 : ∀ i : Fin 500,
    let j := 500*9+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page10 : ∀ i : Fin 500,
    let j := 500*10+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page11 : ∀ i : Fin 500,
    let j := 500*11+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page12 : ∀ i : Fin 500,
    let j := 500*12+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page13 : ∀ i : Fin 500,
    let j := 500*13+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page14 : ∀ i : Fin 500,
    let j := 500*14+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page15 : ∀ i : Fin 500,
    let j := 500*15+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page16 : ∀ i : Fin 500,
    let j := 500*16+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page17 : ∀ i : Fin 500,
    let j := 500*17+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page18 : ∀ i : Fin 500,
    let j := 500*18+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page19 : ∀ i : Fin 500,
    let j := 500*19+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page20 : ∀ i : Fin 500,
    let j := 500*20+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page21 : ∀ i : Fin 500,
    let j := 500*21+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page22 : ∀ i : Fin 500,
    let j := 500*22+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page23 : ∀ i : Fin 500,
    let j := 500*23+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page24 : ∀ i : Fin 500,
    let j := 500*24+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page25 : ∀ i : Fin 500,
    let j := 500*25+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page26 : ∀ i : Fin 500,
    let j := 500*26+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page27 : ∀ i : Fin 500,
    let j := 500*27+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page28 : ∀ i : Fin 500,
    let j := 500*28+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page29 : ∀ i : Fin 500,
    let j := 500*29+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page30 : ∀ i : Fin 500,
    let j := 500*30+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page31 : ∀ i : Fin 500,
    let j := 500*31+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page32 : ∀ i : Fin 500,
    let j := 500*32+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page33 : ∀ i : Fin 500,
    let j := 500*33+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page34 : ∀ i : Fin 500,
    let j := 500*34+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page35 : ∀ i : Fin 500,
    let j := 500*35+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page36 : ∀ i : Fin 500,
    let j := 500*36+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page37 : ∀ i : Fin 500,
    let j := 500*37+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page38 : ∀ i : Fin 500,
    let j := 500*38+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page39 : ∀ i : Fin 500,
    let j := 500*39+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page40 : ∀ i : Fin 500,
    let j := 500*40+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page41 : ∀ i : Fin 500,
    let j := 500*41+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page42 : ∀ i : Fin 500,
    let j := 500*42+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page43 : ∀ i : Fin 500,
    let j := 500*43+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page44 : ∀ i : Fin 500,
    let j := 500*44+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page45 : ∀ i : Fin 500,
    let j := 500*45+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page46 : ∀ i : Fin 500,
    let j := 500*46+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page47 : ∀ i : Fin 500,
    let j := 500*47+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page48 : ∀ i : Fin 500,
    let j := 500*48+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page49 : ∀ i : Fin 500,
    let j := 500*49+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page50 : ∀ i : Fin 500,
    let j := 500*50+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page51 : ∀ i : Fin 500,
    let j := 500*51+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page52 : ∀ i : Fin 500,
    let j := 500*52+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page53 : ∀ i : Fin 500,
    let j := 500*53+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page54 : ∀ i : Fin 500,
    let j := 500*54+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page55 : ∀ i : Fin 500,
    let j := 500*55+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page56 : ∀ i : Fin 500,
    let j := 500*56+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page57 : ∀ i : Fin 500,
    let j := 500*57+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page58 : ∀ i : Fin 500,
    let j := 500*58+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page59 : ∀ i : Fin 500,
    let j := 500*59+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page60 : ∀ i : Fin 500,
    let j := 500*60+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page61 : ∀ i : Fin 500,
    let j := 500*61+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem page62 : ∀ i : Fin 500,
    let j := 500*62+i.val
    j < 31250 → j ≠ 0 → ¬(32*j+1)∣remainder := by decide +kernel

private theorem remainder_not_small {j : ℕ} (hj : j < 31250) (hn : j ≠ 0) :
    ¬(32*j+1)∣remainder := by
  have hb : j/500<63 := by omega
  let i : Fin 500 := ⟨j%500,Nat.mod_lt _ (by decide)⟩
  interval_cases h : j/500
  · have ht := page0 i
    have he : 500*0+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page1 i
    have he : 500*1+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page2 i
    have he : 500*2+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page3 i
    have he : 500*3+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page4 i
    have he : 500*4+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page5 i
    have he : 500*5+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page6 i
    have he : 500*6+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page7 i
    have he : 500*7+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page8 i
    have he : 500*8+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page9 i
    have he : 500*9+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page10 i
    have he : 500*10+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page11 i
    have he : 500*11+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page12 i
    have he : 500*12+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page13 i
    have he : 500*13+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page14 i
    have he : 500*14+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page15 i
    have he : 500*15+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page16 i
    have he : 500*16+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page17 i
    have he : 500*17+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page18 i
    have he : 500*18+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page19 i
    have he : 500*19+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page20 i
    have he : 500*20+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page21 i
    have he : 500*21+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page22 i
    have he : 500*22+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page23 i
    have he : 500*23+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page24 i
    have he : 500*24+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page25 i
    have he : 500*25+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page26 i
    have he : 500*26+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page27 i
    have he : 500*27+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page28 i
    have he : 500*28+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page29 i
    have he : 500*29+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page30 i
    have he : 500*30+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page31 i
    have he : 500*31+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page32 i
    have he : 500*32+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page33 i
    have he : 500*33+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page34 i
    have he : 500*34+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page35 i
    have he : 500*35+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page36 i
    have he : 500*36+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page37 i
    have he : 500*37+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page38 i
    have he : 500*38+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page39 i
    have he : 500*39+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page40 i
    have he : 500*40+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page41 i
    have he : 500*41+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page42 i
    have he : 500*42+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page43 i
    have he : 500*43+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page44 i
    have he : 500*44+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page45 i
    have he : 500*45+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page46 i
    have he : 500*46+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page47 i
    have he : 500*47+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page48 i
    have he : 500*48+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page49 i
    have he : 500*49+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page50 i
    have he : 500*50+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page51 i
    have he : 500*51+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page52 i
    have he : 500*52+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page53 i
    have he : 500*53+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page54 i
    have he : 500*54+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page55 i
    have he : 500*55+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page56 i
    have he : 500*56+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page57 i
    have he : 500*57+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page58 i
    have he : 500*58+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page59 i
    have he : 500*59+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page60 i
    have he : 500*60+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page61 i
    have he : 500*61+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)
  · have ht := page62 i
    have he : 500*62+j%500=j := by omega
    simpa only [i,he] using ht (by simpa only [i,he] using hj) (by simpa only [i,he] using hn)

theorem remainder_large {q : ℕ} (hq : q.Prime) (hd : q∣remainder) : 1000000 ≤ q := by
  by_contra! hlt
  have hs : q∣2^1168+1 := hd.trans (by decide +kernel : remainder∣2^1168+1)
  have hp : q ∣ (2^73)^(2^4)+1 := by simpa only [←pow_mul, show 73*2^4=1168 by decide] using hs
  have hq2 : q ≠ 2 := fun he => (by decide +kernel : ¬2∣remainder) (he ▸ hd)
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hp
  norm_num at hj
  have he : q=32*j+1 := by omega
  have hj0 : j≠0 := by have := hq.two_le; omega
  exact remainder_not_small (by omega : j<31250) hj0 (he ▸ hd)

theorem remainder_mod_three : remainder%3=2 := by decide +kernel

theorem remainder_avoids : ¬4673∣remainder ∧ ¬65537∣remainder ∧
    ¬1137948235396559809∣remainder := by decide +kernel

end DirectFour73Arithmetic

end

section

/- Actual forced support for the 73 layer at index four. The unique-supplier
and seed-repeat principles are @adammcarter's, through @overhex #70377.
The new complementary residue-two divisor is used without certifying any
complete factorization of its numerator. -/
namespace DirectFour73
open Finset DirectFour73Arithmetic

private theorem seed_lift {u d p : ℕ} (hu : Odd u) (hd : d∣u)
    (seed : p∣2^(16*d)+1) : p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact seed.trans hl

theorem four_forced {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n) (floor : ∀z∈S,2100≤z)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 73∣u) :
    ∃r,1000000≤r ∧ r≠1137948235396559809 ∧ r%3=2 ∧
      ({4673,65537,1137948235396559809,r}:Finset ℕ)⊆S := by
  have occupied := (DirectSevenRules.forced hn hS h2 h19 floor small).2
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (hp : p∣2^(16*73)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have a : 4673∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have b : 65537∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have c : 1137948235396559809∈S := occupied _ prime_large (by decide) (by decide)
    (lift _ (by decide +kernel)) (by decide)
  obtain ⟨r,hpr,hr,hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 remainder remainder_mod_three
  have rb := remainder_large hpr hr
  have rd : r∣2^(16*73)+1 := hr.trans (by decide +kernel : remainder∣2^(16*73)+1)
  have rs : r∈S := rep r hpr ((by decide : 5<1000000).trans_le rb) hr3 (lift _ rd)
  have ne : r≠1137948235396559809 := fun he => remainder_avoids.2.2 (he ▸ hr)
  refine ⟨r,rb,ne,hr3,?_⟩
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> assumption

end DirectFour73

end

section

/- A four-member discounted envelope at index four and cofactor73.
The generic rate/partial-product machinery is credited to @overhex and the
canonical ancestor authors. The variable fourth member only needs the stated
residue and lower bound; no primality of a giant numerical factor is assumed. -/
namespace DirectFour73
open Finset DirectSixRates

private theorem residue_weight {z L : ℕ} (hL : 2≤L) (hz : L≤z) (hr : z%3=2) :
    weight z ≤ (3/1000)*(4/3*(7866/7862))/((L:ℚ)-1)+
      (4/3*(7866/7862))/((L:ℚ)*((L:ℚ)-1))+2/(3*(L:ℚ)-2) := by
  have hx : (L:ℚ)≤z := by exact_mod_cast hz
  have hy : (2:ℚ)≤L := by exact_mod_cast hL
  let c : ℚ := 4/3*(7866/7862)
  have he : (1003/1000)*c/((z:ℚ)-1)-c/z =
      (3/1000)*c/((z:ℚ)-1)+c/((z:ℚ)*((z:ℚ)-1)) := by
    field_simp [show (z:ℚ)≠0 by linarith, show (z:ℚ)-1≠0 by linarith]
    ring
  have h1 : (3/1000)*c/((z:ℚ)-1) ≤ (3/1000)*c/((L:ℚ)-1) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by linarith) (by linarith)
  have h2 : c/((z:ℚ)*((z:ℚ)-1)) ≤ c/((L:ℚ)*((L:ℚ)-1)) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by nlinarith) (by nlinarith)
  have h3 : 2/(3*(z:ℚ)-2) ≤ 2/(3*(L:ℚ)-2) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  rw [weight,if_pos hr]
  change (1003/1000)*c/((z:ℚ)-1)-(c/z-2/(3*(z:ℚ)-2)) ≤ _
  dsimp [c] at *
  linarith

theorem outside_weight {z : ℕ} (h : 144577≤z ∨ (113001≤z ∧ z%3=2)) :
    weight z ≤ 93/10000000 := by
  rcases h with h | ⟨h,r⟩
  · exact (tail_weight z 144577 (by decide) h).trans (by norm_num)
  · exact (residue_weight (by decide : 2≤113001) h r).trans (by norm_num)

theorem pair_cap {S : Finset ℕ}
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (h4673 : 4673∈S) (h65537 : 65537∈S) : S.card≤5 := by
  by_contra! hc
  have sub : ({4673,65537}:Finset ℕ)⊆S := by
    intro z hz; simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hb := (DirectSixClosure.partial_product_le sub hc floor).trans fat
  norm_num at hb

theorem outside_floor {S : Finset ℕ} {r q : ℕ}
    (hT : ({4673,65537,1137948235396559809,r} : Finset ℕ) ⊆ S)
    (hr : 1000000≤r) (hne : r≠1137948235396559809)
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (hq : q∈S) (hn : q∉({4673,65537,1137948235396559809,r} : Finset ℕ)) :
    113001≤q := by
  have rn1 : r≠4673 := by omega
  have rn2 : r≠65537 := by omega
  have hcard : 5≤S.card := by
    have hh := card_le_card (insert_subset hq hT)
    rw [card_insert_of_notMem hn] at hh
    simpa [rn1,rn2,hne,Ne.symm rn1,Ne.symm rn2,Ne.symm hne] using hh
  have sub : ({4673,65537,q}:Finset ℕ) ⊆ S := by
    intro z hz; simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hT (by simp)
    · exact hT (by simp)
    · exact hq
  have hb := (DirectSixClosure.partial_product_le sub hcard floor).trans fat
  have neq : q≠4673 ∧ q≠65537 := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨hn.1,hn.2.1⟩
  norm_num [neq.1,neq.2,Ne.symm neq.1,Ne.symm neq.2] at hb
  have hq8 : (8:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  by_contra! small
  have hnq : q≤113000 := by omega
  have hbound : (q:ℚ)≤113000 := by exact_mod_cast hnq
  rw [div_le_iff₀ (show (0:ℚ)<4666*(65530*((q:ℚ)-2-5)) by nlinarith)] at hb
  nlinarith

theorem envelope {S : Finset ℕ} {r : ℕ} (hc : S.card≤5)
    (hT : ({4673,65537,1137948235396559809,r} : Finset ℕ) ⊆ S)
    (hr : 1000000≤r) (hne : r≠1137948235396559809) (hr3 : r%3=2)
    (floor : ∀z∈S,3329≤z)
    (cover : ∀z∈S, z∉({4673,65537,1137948235396559809,r} : Finset ℕ) →
      144577≤z ∨ (113001≤z ∧ z%3=2)) : rate S < 164/1000000 := by
  let T : Finset ℕ := {4673,65537,1137948235396559809,r}
  have rn1 : r≠4673 := by omega
  have rn2 : r≠65537 := by omega
  have hTc : T.card=4 := by simp [T,Ne.symm rn1,Ne.symm rn2,Ne.symm hne]
  have hcard : (S\T).card≤1 := by rw [card_sdiff_of_subset hT,hTc];omega
  have bound : ∑z∈S\T, weight z ≤ 93/10000000 := by
    calc _ ≤ ∑_z∈S\T, (93/10000000:ℚ) := sum_le_sum (fun z hz =>
              outside_weight (cover z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2))
         _ = ((S\T).card:ℚ)*(93/10000000) := by simp
         _ ≤ _ := by have h : ((S\T).card:ℚ)≤1 := by exact_mod_cast hcard
                     linarith
  have rb : weight r ≤ 671/1000000000 :=
    (residue_weight (by decide : 2≤1000000) hr hr3).trans (by norm_num)
  have tb : (∑z∈T,weight z) ≤ weight 4673+weight 65537+weight 1137948235396559809+671/1000000000 := by
    simp [T,Ne.symm rn1,Ne.symm rn2,Ne.symm hne]
    linarith
  have endpoint : (93/10000000:ℚ)+weight 4673+weight 65537+weight 1137948235396559809+671/1000000000 < 164/1000000 := by norm_num [weight]
  have split : (∑z∈S,weight z)=(∑z∈S\T,weight z)+∑z∈T,weight z := (sum_sdiff hT).symm
  exact (linear (hc.trans (by decide)) floor).trans_lt (by rw [split];linarith)

end DirectFour73

end

section

/-
# Index-four direct-seed finite sieve

The general odd-part transfer is copied byte-for-byte from @overhex PR #70377,
head 2a8379340c2cf55a90cdd785df4a0ed9d4ae9e9e, with its prior #65535 order-method
credit retained. The new finite rows classify all prime seed divisors below
280000 when the odd cofactor avoids3 and7. No physical bound is assumed here.
All finite decisions use the Lean kernel, not native_decide.
-/
namespace DirectFourSieve

set_option maxRecDepth 6000

theorem neg_one_at_odd_part {p t v b mult : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (ht : Odd t) (hv : Odd v) (hmul : p - 1 ∣ b * v * (2*mult))
    (hcop : t.Coprime mult) (hd : p ∣ 2^(b*t)+1) : p ∣ 2^(b*v)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hn : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff _ _).mp hn)
    omega
  let x := (2 : ZMod p)^(b*v)
  have hneg : (2 : ZMod p)^(b*t) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hx : x^t = -1 := by
    dsimp [x]
    rw [← pow_mul, Nat.mul_right_comm, pow_mul, hneg, hv.neg_one_pow]
  have hxt : (x^2)^t = 1 := by rw [← pow_mul, Nat.mul_comm 2 t, pow_mul, hx, neg_one_sq]
  have hxp : (x^2)^mult = 1 := by
    dsimp [x]
    rw [← pow_mul, ← pow_mul]
    obtain ⟨k,hk⟩ := hmul
    rw [hk,pow_mul,ZMod.pow_card_sub_one_eq_one h2,one_pow]
  have ho := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hxt) (orderOf_dvd_of_pow_eq_one hxp)
  rw [hcop.gcd_eq_one] at ho
  have hx2 : x^2 = 1 := by simpa using (orderOf_dvd_iff_pow_eq_one.mp ho)
  obtain ⟨k,hk⟩ := ht
  rw [hk,pow_succ,pow_mul,hx2,one_pow,one_mul] at hx
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x + 1 = 0
  rw [hx, neg_add_cancel]


private theorem page0 : ∀ i : Fin 100,
    let j := 100*0+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page1 : ∀ i : Fin 100,
    let j := 100*1+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page2 : ∀ i : Fin 100,
    let j := 100*2+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page3 : ∀ i : Fin 100,
    let j := 100*3+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page4 : ∀ i : Fin 100,
    let j := 100*4+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page5 : ∀ i : Fin 100,
    let j := 100*5+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page6 : ∀ i : Fin 100,
    let j := 100*6+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page7 : ∀ i : Fin 100,
    let j := 100*7+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page8 : ∀ i : Fin 100,
    let j := 100*8+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page9 : ∀ i : Fin 100,
    let j := 100*9+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page10 : ∀ i : Fin 100,
    let j := 100*10+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page11 : ∀ i : Fin 100,
    let j := 100*11+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page12 : ∀ i : Fin 100,
    let j := 100*12+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page13 : ∀ i : Fin 100,
    let j := 100*13+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page14 : ∀ i : Fin 100,
    let j := 100*14+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page15 : ∀ i : Fin 100,
    let j := 100*15+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page16 : ∀ i : Fin 100,
    let j := 100*16+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page17 : ∀ i : Fin 100,
    let j := 100*17+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page18 : ∀ i : Fin 100,
    let j := 100*18+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page19 : ∀ i : Fin 100,
    let j := 100*19+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page20 : ∀ i : Fin 100,
    let j := 100*20+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page21 : ∀ i : Fin 100,
    let j := 100*21+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page22 : ∀ i : Fin 100,
    let j := 100*22+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page23 : ∀ i : Fin 100,
    let j := 100*23+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page24 : ∀ i : Fin 100,
    let j := 100*24+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page25 : ∀ i : Fin 100,
    let j := 100*25+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page26 : ∀ i : Fin 100,
    let j := 100*26+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page27 : ∀ i : Fin 100,
    let j := 100*27+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page28 : ∀ i : Fin 100,
    let j := 100*28+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page29 : ∀ i : Fin 100,
    let j := 100*29+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page30 : ∀ i : Fin 100,
    let j := 100*30+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page31 : ∀ i : Fin 100,
    let j := 100*31+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page32 : ∀ i : Fin 100,
    let j := 100*32+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page33 : ∀ i : Fin 100,
    let j := 100*33+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page34 : ∀ i : Fin 100,
    let j := 100*34+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page35 : ∀ i : Fin 100,
    let j := 100*35+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page36 : ∀ i : Fin 100,
    let j := 100*36+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page37 : ∀ i : Fin 100,
    let j := 100*37+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page38 : ∀ i : Fin 100,
    let j := 100*38+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page39 : ∀ i : Fin 100,
    let j := 100*39+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page40 : ∀ i : Fin 100,
    let j := 100*40+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page41 : ∀ i : Fin 100,
    let j := 100*41+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page42 : ∀ i : Fin 100,
    let j := 100*42+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page43 : ∀ i : Fin 100,
    let j := 100*43+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page44 : ∀ i : Fin 100,
    let j := 100*44+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page45 : ∀ i : Fin 100,
    let j := 100*45+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page46 : ∀ i : Fin 100,
    let j := 100*46+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page47 : ∀ i : Fin 100,
    let j := 100*47+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page48 : ∀ i : Fin 100,
    let j := 100*48+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page49 : ∀ i : Fin 100,
    let j := 100*49+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page50 : ∀ i : Fin 100,
    let j := 100*50+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page51 : ∀ i : Fin 100,
    let j := 100*51+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page52 : ∀ i : Fin 100,
    let j := 100*52+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page53 : ∀ i : Fin 100,
    let j := 100*53+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page54 : ∀ i : Fin 100,
    let j := 100*54+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page55 : ∀ i : Fin 100,
    let j := 100*55+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page56 : ∀ i : Fin 100,
    let j := 100*56+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page57 : ∀ i : Fin 100,
    let j := 100*57+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page58 : ∀ i : Fin 100,
    let j := 100*58+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page59 : ∀ i : Fin 100,
    let j := 100*59+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page60 : ∀ i : Fin 100,
    let j := 100*60+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page61 : ∀ i : Fin 100,
    let j := 100*61+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page62 : ∀ i : Fin 100,
    let j := 100*62+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page63 : ∀ i : Fin 100,
    let j := 100*63+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page64 : ∀ i : Fin 100,
    let j := 100*64+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page65 : ∀ i : Fin 100,
    let j := 100*65+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page66 : ∀ i : Fin 100,
    let j := 100*66+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page67 : ∀ i : Fin 100,
    let j := 100*67+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page68 : ∀ i : Fin 100,
    let j := 100*68+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page69 : ∀ i : Fin 100,
    let j := 100*69+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page70 : ∀ i : Fin 100,
    let j := 100*70+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page71 : ∀ i : Fin 100,
    let j := 100*71+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page72 : ∀ i : Fin 100,
    let j := 100*72+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page73 : ∀ i : Fin 100,
    let j := 100*73+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page74 : ∀ i : Fin 100,
    let j := 100*74+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page75 : ∀ i : Fin 100,
    let j := 100*75+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page76 : ∀ i : Fin 100,
    let j := 100*76+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page77 : ∀ i : Fin 100,
    let j := 100*77+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page78 : ∀ i : Fin 100,
    let j := 100*78+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page79 : ∀ i : Fin 100,
    let j := 100*79+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page80 : ∀ i : Fin 100,
    let j := 100*80+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page81 : ∀ i : Fin 100,
    let j := 100*81+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page82 : ∀ i : Fin 100,
    let j := 100*82+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page83 : ∀ i : Fin 100,
    let j := 100*83+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page84 : ∀ i : Fin 100,
    let j := 100*84+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page85 : ∀ i : Fin 100,
    let j := 100*85+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page86 : ∀ i : Fin 100,
    let j := 100*86+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem page87 : ∀ i : Fin 100,
    let j := 100*87+i.val
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by decide +kernel

private theorem table {j : ℕ} (hj : j < 8750) :
    let q := 32*j+1
    let v := j / j.gcd (42^14)
    j < 8750 → j ≠ 0 → v%2=1 ∧ q-1 ∣ 16*v*(2*(42^14)) ∧
      (q ∣ 2^(16*v)+1 → q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) := by
  have hpage : j/100 < 88 := by omega
  let i : Fin 100 := ⟨j%100,Nat.mod_lt _ (by decide)⟩
  interval_cases h : j/100
  · have ht := page0 i
    simpa only [i, show 100*0+j%100=j by omega] using ht
  · have ht := page1 i
    simpa only [i, show 100*1+j%100=j by omega] using ht
  · have ht := page2 i
    simpa only [i, show 100*2+j%100=j by omega] using ht
  · have ht := page3 i
    simpa only [i, show 100*3+j%100=j by omega] using ht
  · have ht := page4 i
    simpa only [i, show 100*4+j%100=j by omega] using ht
  · have ht := page5 i
    simpa only [i, show 100*5+j%100=j by omega] using ht
  · have ht := page6 i
    simpa only [i, show 100*6+j%100=j by omega] using ht
  · have ht := page7 i
    simpa only [i, show 100*7+j%100=j by omega] using ht
  · have ht := page8 i
    simpa only [i, show 100*8+j%100=j by omega] using ht
  · have ht := page9 i
    simpa only [i, show 100*9+j%100=j by omega] using ht
  · have ht := page10 i
    simpa only [i, show 100*10+j%100=j by omega] using ht
  · have ht := page11 i
    simpa only [i, show 100*11+j%100=j by omega] using ht
  · have ht := page12 i
    simpa only [i, show 100*12+j%100=j by omega] using ht
  · have ht := page13 i
    simpa only [i, show 100*13+j%100=j by omega] using ht
  · have ht := page14 i
    simpa only [i, show 100*14+j%100=j by omega] using ht
  · have ht := page15 i
    simpa only [i, show 100*15+j%100=j by omega] using ht
  · have ht := page16 i
    simpa only [i, show 100*16+j%100=j by omega] using ht
  · have ht := page17 i
    simpa only [i, show 100*17+j%100=j by omega] using ht
  · have ht := page18 i
    simpa only [i, show 100*18+j%100=j by omega] using ht
  · have ht := page19 i
    simpa only [i, show 100*19+j%100=j by omega] using ht
  · have ht := page20 i
    simpa only [i, show 100*20+j%100=j by omega] using ht
  · have ht := page21 i
    simpa only [i, show 100*21+j%100=j by omega] using ht
  · have ht := page22 i
    simpa only [i, show 100*22+j%100=j by omega] using ht
  · have ht := page23 i
    simpa only [i, show 100*23+j%100=j by omega] using ht
  · have ht := page24 i
    simpa only [i, show 100*24+j%100=j by omega] using ht
  · have ht := page25 i
    simpa only [i, show 100*25+j%100=j by omega] using ht
  · have ht := page26 i
    simpa only [i, show 100*26+j%100=j by omega] using ht
  · have ht := page27 i
    simpa only [i, show 100*27+j%100=j by omega] using ht
  · have ht := page28 i
    simpa only [i, show 100*28+j%100=j by omega] using ht
  · have ht := page29 i
    simpa only [i, show 100*29+j%100=j by omega] using ht
  · have ht := page30 i
    simpa only [i, show 100*30+j%100=j by omega] using ht
  · have ht := page31 i
    simpa only [i, show 100*31+j%100=j by omega] using ht
  · have ht := page32 i
    simpa only [i, show 100*32+j%100=j by omega] using ht
  · have ht := page33 i
    simpa only [i, show 100*33+j%100=j by omega] using ht
  · have ht := page34 i
    simpa only [i, show 100*34+j%100=j by omega] using ht
  · have ht := page35 i
    simpa only [i, show 100*35+j%100=j by omega] using ht
  · have ht := page36 i
    simpa only [i, show 100*36+j%100=j by omega] using ht
  · have ht := page37 i
    simpa only [i, show 100*37+j%100=j by omega] using ht
  · have ht := page38 i
    simpa only [i, show 100*38+j%100=j by omega] using ht
  · have ht := page39 i
    simpa only [i, show 100*39+j%100=j by omega] using ht
  · have ht := page40 i
    simpa only [i, show 100*40+j%100=j by omega] using ht
  · have ht := page41 i
    simpa only [i, show 100*41+j%100=j by omega] using ht
  · have ht := page42 i
    simpa only [i, show 100*42+j%100=j by omega] using ht
  · have ht := page43 i
    simpa only [i, show 100*43+j%100=j by omega] using ht
  · have ht := page44 i
    simpa only [i, show 100*44+j%100=j by omega] using ht
  · have ht := page45 i
    simpa only [i, show 100*45+j%100=j by omega] using ht
  · have ht := page46 i
    simpa only [i, show 100*46+j%100=j by omega] using ht
  · have ht := page47 i
    simpa only [i, show 100*47+j%100=j by omega] using ht
  · have ht := page48 i
    simpa only [i, show 100*48+j%100=j by omega] using ht
  · have ht := page49 i
    simpa only [i, show 100*49+j%100=j by omega] using ht
  · have ht := page50 i
    simpa only [i, show 100*50+j%100=j by omega] using ht
  · have ht := page51 i
    simpa only [i, show 100*51+j%100=j by omega] using ht
  · have ht := page52 i
    simpa only [i, show 100*52+j%100=j by omega] using ht
  · have ht := page53 i
    simpa only [i, show 100*53+j%100=j by omega] using ht
  · have ht := page54 i
    simpa only [i, show 100*54+j%100=j by omega] using ht
  · have ht := page55 i
    simpa only [i, show 100*55+j%100=j by omega] using ht
  · have ht := page56 i
    simpa only [i, show 100*56+j%100=j by omega] using ht
  · have ht := page57 i
    simpa only [i, show 100*57+j%100=j by omega] using ht
  · have ht := page58 i
    simpa only [i, show 100*58+j%100=j by omega] using ht
  · have ht := page59 i
    simpa only [i, show 100*59+j%100=j by omega] using ht
  · have ht := page60 i
    simpa only [i, show 100*60+j%100=j by omega] using ht
  · have ht := page61 i
    simpa only [i, show 100*61+j%100=j by omega] using ht
  · have ht := page62 i
    simpa only [i, show 100*62+j%100=j by omega] using ht
  · have ht := page63 i
    simpa only [i, show 100*63+j%100=j by omega] using ht
  · have ht := page64 i
    simpa only [i, show 100*64+j%100=j by omega] using ht
  · have ht := page65 i
    simpa only [i, show 100*65+j%100=j by omega] using ht
  · have ht := page66 i
    simpa only [i, show 100*66+j%100=j by omega] using ht
  · have ht := page67 i
    simpa only [i, show 100*67+j%100=j by omega] using ht
  · have ht := page68 i
    simpa only [i, show 100*68+j%100=j by omega] using ht
  · have ht := page69 i
    simpa only [i, show 100*69+j%100=j by omega] using ht
  · have ht := page70 i
    simpa only [i, show 100*70+j%100=j by omega] using ht
  · have ht := page71 i
    simpa only [i, show 100*71+j%100=j by omega] using ht
  · have ht := page72 i
    simpa only [i, show 100*72+j%100=j by omega] using ht
  · have ht := page73 i
    simpa only [i, show 100*73+j%100=j by omega] using ht
  · have ht := page74 i
    simpa only [i, show 100*74+j%100=j by omega] using ht
  · have ht := page75 i
    simpa only [i, show 100*75+j%100=j by omega] using ht
  · have ht := page76 i
    simpa only [i, show 100*76+j%100=j by omega] using ht
  · have ht := page77 i
    simpa only [i, show 100*77+j%100=j by omega] using ht
  · have ht := page78 i
    simpa only [i, show 100*78+j%100=j by omega] using ht
  · have ht := page79 i
    simpa only [i, show 100*79+j%100=j by omega] using ht
  · have ht := page80 i
    simpa only [i, show 100*80+j%100=j by omega] using ht
  · have ht := page81 i
    simpa only [i, show 100*81+j%100=j by omega] using ht
  · have ht := page82 i
    simpa only [i, show 100*82+j%100=j by omega] using ht
  · have ht := page83 i
    simpa only [i, show 100*83+j%100=j by omega] using ht
  · have ht := page84 i
    simpa only [i, show 100*84+j%100=j by omega] using ht
  · have ht := page85 i
    simpa only [i, show 100*85+j%100=j by omega] using ht
  · have ht := page86 i
    simpa only [i, show 100*86+j%100=j by omega] using ht
  · have ht := page87 i
    simpa only [i, show 100*87+j%100=j by omega] using ht

/-- All small prime seed divisors when the odd cofactor avoids3 and7. -/
theorem menu_four {q u : ℕ} (hq : q.Prime) (hgt : 2 < q) (hcut : q < 280000)
    (hu : Odd u) (h3 : ¬3∣u) (h7 : ¬7∣u) (hd : q∣2^(16*u)+1) :
    q ∈ ({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ) := by
  have hd' : q ∣ (2^u)^(2^4)+1 := by simpa [←pow_mul, Nat.mul_comm u] using hd
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt hq (by omega) hd'
  norm_num at hj
  have he : q=32*j+1 := by omega
  have hlt : j<8750 := by omega
  have hj0 : j≠0 := by omega
  have hr := table hlt hlt hj0
  rw [←he] at hr
  obtain ⟨hv,hm,hmem⟩ := hr
  have hc : u.Coprime (42^14) := by
    apply Nat.Coprime.pow_right
    change u.Coprime ((2*3)*7)
    exact ((Nat.coprime_two_right.mpr hu).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm).mul_right
      ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr h7).symm
  exact hmem (neg_one_at_odd_part hq hgt hu ⟨(j / j.gcd (42^14))/2,by omega⟩ hm hc hd)

end DirectFourSieve

end

section

/- The 73 divisor of the odd cofactor is impossible in the pure index-four
physical branch. The admissibility product itself supplies the five-slot
bound; no external seven-prime theorem or complete factorization is needed.
The necessary discounted bound is the registered ancestor's, and the new
source/menu allocation is separate from @overhex #70377's residual split. -/
namespace DirectFour73
set_option maxRecDepth 6000
open Finset DirectSixRates

private theorem menu_residue {q : ℕ}
    (hm : q∈({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ)) (lo : 113001≤q) :
    144577≤q ∨ q%3=2 := by
  have hd : ∀z∈({2753,4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177,77377,78017,78593,80833,82241,85313,88001,88897,93761,97729,98369,99137,100673,102593,103553,104513,106433,107201,110017,110273,113537,114113,119489,120641,129089,130241,131777,134081,136769,139457,142529,144577,144961,146369,147073,147137,149441,149953,150401,150721,152897,153281,155201,158657,159233,161921,162881,165569,171713,172097,177217,177473,179393,187073,188801,190529,192833,195137,197441,201281,201473,202817,203969,204353,207041,208577,208961,212801,213953,214849,215297,216641,217409,220673,225217,227393,230017,231041,231809,233921,236609,238529,239297,240257,246017,250049,251201,251969,252737,257857,258113,259009,263489,264577,265729,266177,267521,267713,269441,273473,273857,276673,276929,278849} : Finset ℕ), 113001≤z → 144577≤z ∨ z%3=2 := by decide +kernel
  exact hd q hm lo

theorem not_73 {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n) (eqn : padicValNat 2 n=16*u) (odd : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^padicValNat 2 n+1) : ¬73∣u := by
  intro hd
  have hpos := (by decide : 1≤48).trans ha
  have h2 : 2∣n := dvd_of_one_le_padicValNat hpos
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  obtain ⟨r,hr,hne,hr3,sub⟩ := four_forced hn hS h2 h5 h19 floor small eqn odd hd
  have rn1 : r≠4673 := ne_of_gt ((by decide : 4673<1000000).trans_le hr)
  have rn2 : r≠65537 := ne_of_gt ((by decide : 65537<1000000).trans_le hr)
  have card : 4≤S.card := by
    have h := card_le_card sub
    simpa [Ne.symm rn1,Ne.symm rn2,Ne.symm hne] using h
  have fl (z : ℕ) (hz : z∈S) : 3329≤z := by
    have h := KernelRestriction.kernel_min_card (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat z hz
    clear * - h card
    omega
  have cap := pair_cap (fun z hz => (adm z hz).2) fat (sub (by simp)) (sub (by simp))
  have low := KernelRestriction.necessary (L:=2622) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    ((by decide : 2≤4).trans card) (Or.inl rfl)
    (fun z hz => (by decide : 2622≤3329).trans (fl z hz))
    (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have lo : (164:ℚ)/1000000 < rate S := by
    have hmin (p q : Prop) [Decidable p] [Decidable q] :
        (164:ℚ)/1000000 ≤ (if p then (if q then 164 else 349) else if q then 239 else 424)/1000000 := by
      split_ifs <;> norm_num
    exact (hmin (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt low
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  obtain ⟨_,no3,no7⟩ := LowerDirect.four_restrictions hn h2 rep small eqn odd
  apply (not_lt_of_ge (envelope cap sub hr hne hr3 fl ?_).le) lo
  intro z hz hout
  by_cases big : 144577≤z
  · exact Or.inl big
  have hl : z<144577 := Nat.lt_of_not_ge big
  have above := outside_floor sub hr hne (fun z hz => (adm z hz).2) fat hz hout
  have pp : z∣2^(16*u)+1 := by simpa only [eqn] using pure z hz (hl.trans (by decide))
  have menu := DirectFourSieve.menu_four ((hS z).mp hz).1
    ((by decide : 2<2100).trans_le (floor z hz)) (hl.trans (by decide)) odd no3 no7 pp
  exact Or.inr ⟨above,(menu_residue menu above).resolve_left big⟩

end DirectFour73

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/
namespace DirectSeventeenLucas

set_option maxRecDepth 5000

theorem prime_109367 : Nat.Prime 109367 := by
  refine lucas_primality 109367 (5 : ZMod 109367) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 109367-1=2*149*367 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 149)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 367)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_317371 : Nat.Prime 317371 := by
  refine lucas_primality 317371 (12 : ZMod 317371) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 317371-1=2*3*5*71*149 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 71)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 149)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_33641327 : Nat.Prime 33641327 := by
  refine lucas_primality 33641327 (5 : ZMod 33641327) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 33641327-1=2*53*317371 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 53)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_317371).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_34061 : Nat.Prime 34061 := by
  refine lucas_primality 34061 (2 : ZMod 34061) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 34061-1=2^2*5*13*131 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 131)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_32843 : Nat.Prime 32843 := by
  refine lucas_primality 32843 (2 : ZMod 32843) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 32843-1=2*16421 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 16421)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_65687 : Nat.Prime 65687 := by
  refine lucas_primality 65687 (5 : ZMod 65687) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 65687-1=2*32843 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_32843).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_572765416193 : Nat.Prime 572765416193 := by
  refine lucas_primality 572765416193 (3 : ZMod 572765416193) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 572765416193-1=2^8*34061*65687 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_34061).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_65687).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_37802517468739 : Nat.Prime 37802517468739 := by
  refine lucas_primality 37802517468739 (2 : ZMod 37802517468739) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 37802517468739-1=2*3*11*572765416193 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_572765416193).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_335631827046798245410603730138717057 : Nat.Prime 335631827046798245410603730138717057 := by
  refine lucas_primality 335631827046798245410603730138717057 (3 : ZMod 335631827046798245410603730138717057) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 335631827046798245410603730138717057-1=2^7*17*569*1949*109367*33641327*37802517468739 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 569)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1949)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_109367).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_33641327).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_37802517468739).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_20249 : Nat.Prime 20249 := by
  refine lucas_primality 20249 (3 : ZMod 20249) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 20249-1=2^3*2531 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2531)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_66841 : Nat.Prime 66841 := by
  refine lucas_primality 66841 (7 : ZMod 66841) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 66841-1=2^3*3*5*557 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 557)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_38039 : Nat.Prime 38039 := by
  refine lucas_primality 38039 (7 : ZMod 38039) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 38039-1=2*7*11*13*19 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_76079 : Nat.Prime 76079 := by
  refine lucas_primality 76079 (11 : ZMod 76079) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 76079-1=2*38039 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_38039).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_608633 : Nat.Prime 608633 := by
  refine lucas_primality 608633 (3 : ZMod 608633) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 608633-1=2^3*76079 by decide +kernel] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_76079).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_5105341 : Nat.Prime 5105341 := by
  refine lucas_primality 5105341 (2 : ZMod 5105341) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 5105341-1=2^2*3^2*5*113*251 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 113)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 251)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_20528439005046674987321 : Nat.Prime 20528439005046674987321 := by
  refine lucas_primality 20528439005046674987321 (3 : ZMod 20528439005046674987321) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 20528439005046674987321-1=2^3*5*7*353*66841*608633*5105341 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 353)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_66841).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_608633).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5105341).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_347464358599420020835395247 : Nat.Prime 347464358599420020835395247 := by
  refine lucas_primality 347464358599420020835395247 (5 : ZMod 347464358599420020835395247) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 347464358599420020835395247-1=2*3*7*13*31*20528439005046674987321 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_20528439005046674987321).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_63406006407727721042109834220642811713 : Nat.Prime 63406006407727721042109834220642811713 := by
  refine lucas_primality 63406006407727721042109834220642811713 (7 : ZMod 63406006407727721042109834220642811713) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 63406006407727721042109834220642811713-1=2^6*3*11*17*251*20249*347464358599420020835395247 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 251)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_20249).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_347464358599420020835395247).mp h
    subst r
    reduce_mod_char
    decide

end DirectSeventeenLucas

end

section

/- Four forced repeated divisors of the fixed seed2^272+1.
FactorDB/Cunningham supply integer hints; all primality and divisibility claims
are kernel checked. The physical seed/successor rules are @adammcarter's,
through @overhex70377 and DirectSevenRules. -/
namespace DirectSeventeen
open Finset

private theorem seed_lift {u d p : ℕ} (hu : Odd u) (hd : d∣u)
    (seed : p∣2^(16*d)+1) : p∣2^(16*u)+1 := by
  obtain ⟨v,hv⟩ := hd
  have ho : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
  have hl := ho.nat_add_dvd_pow_add_pow (2^(16*d)) 1
  rw [one_pow,←pow_mul] at hl
  rw [hv,←Nat.mul_assoc]
  exact seed.trans hl

theorem four_forced {n u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n)
    (floor : ∀z∈S,2100≤z)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 17∣u) :
    ({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713}:Finset ℕ) ⊆ S := by
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p:ℕ) (hp:p∣2^(16*17)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu hd hp
  have a : 5441∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have b : 65537∈S := rep _ (by norm_num) (by decide) (by decide) (lift _ (by decide +kernel))
  have c : 335631827046798245410603730138717057∈S := rep _
    DirectSeventeenLucas.prime_335631827046798245410603730138717057
    (by decide) (by decide) (lift _ (by decide +kernel))
  have d : 63406006407727721042109834220642811713∈S := absent _ 839
    DirectSeventeenLucas.prime_63406006407727721042109834220642811713 (by decide)
    (lift _ (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide) (by decide)
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> assumption

private theorem period_five {u:ℕ} (root : 35521∣2^(16*u)+1) : 5∣u := by
  have cycle : (2^16)^370 ≡ 1 [MOD 35521] := by decide +kernel
  have table : ∀ i:Fin 370,35521∣(2^16)^i.val+1 → 5∣i.val := by decide +kernel
  have hm := (cycle.pow (u/370)).mul_right ((2^16)^(u%370))
  rw [one_pow,one_mul,←pow_mul,←pow_add,Nat.div_add_mod] at hm
  have hr := ((hm.add_right 1).dvd_iff dvd_rfl).mp (by simpa only [pow_mul] using root)
  have hmod := table ⟨u%370,Nat.mod_lt _ (by decide)⟩ hr
  rw [←Nat.div_add_mod u 370]
  exact dvd_add ((by decide : 5∣370).trans (dvd_mul_right 370 (u/370))) hmod

theorem companion_35521 {n u:ℕ} {S:Finset ℕ} (hn:Erdos1052.IsUnitaryPerfect n)
    (hS:∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h2:2∣n) (h19:19∣n)
    (floor:∀z∈S,2100≤z)
    (small:∀q:ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn:padicValNat 2 n=16*u) (hu:Odd u) (seed:35521∣2^padicValNat 2 n+1) :
    414721∈S := by
  have h5 : 5∣u := period_five (eqn ▸ seed)
  have hd : 414721∣2^padicValNat 2 n+1 := eqn ▸ seed_lift hu h5 (by decide +kernel)
  exact (DirectSevenRules.forced hn hS h2 h19 floor small).1 _ 11
    DirectFourLucas.prime_414721 (by decide) hd
    (by norm_num) (by decide) (by decide) (by decide) (by decide)

end DirectSeventeen

end

section

/- A four-witness discounted envelope for the index-four17 branch.
Adapted from our checked Four109Rate proof pattern, with new exact constants.
The Euler and discounted-rate inequalities are @drdedge/@overhex's registered
machinery; only the finite support allocation and rational endpoints are new. -/
namespace DirectSeventeen
open Finset DirectSixRates

private theorem residue_weight {z : ℕ} (hz : 24000≤z) (hr : z%3=2) :
    weight z ≤ 30/1000000 := by
  have hx : (24000:ℚ)≤z := by exact_mod_cast hz
  let c : ℚ := 4/3*(7866/7862)
  have he : (1003/1000)*c/((z:ℚ)-1)-c/z =
      (3/1000)*c/((z:ℚ)-1)+c/((z:ℚ)*((z:ℚ)-1)) := by
    field_simp [show (z:ℚ)≠0 by linarith, show (z:ℚ)-1≠0 by linarith]
    ring
  have h1 : (3/1000)*c/((z:ℚ)-1) ≤ (3/1000)*c/23999 :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by norm_num) (by linarith)
  have h2 : c/((z:ℚ)*((z:ℚ)-1)) ≤ c/(24000*23999) :=
    div_le_div_of_nonneg_left (by norm_num [c]) (by norm_num) (by nlinarith)
  have h3 : 2/(3*(z:ℚ)-2) ≤ 2/71998 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  rw [weight,if_pos hr]
  change (1003/1000)*c/((z:ℚ)-1)-(c/z-2/(3*(z:ℚ)-2)) ≤ _
  have hn : (3/1000)*c/23999+c/(24000*23999)+2/71998 < (30:ℚ)/1000000 := by norm_num [c]
  linarith

theorem outside_weight {z : ℕ} (h : 50000≤z ∨ (24000≤z ∧ z%3=2)) :
    weight z ≤ 30/1000000 := by
  rcases h with h | ⟨h,r⟩
  · exact (tail_weight z 50000 (by decide) h).trans (by norm_num)
  · exact residue_weight h r

theorem small_envelope {S : Finset ℕ} (hc : S.card≤5)
    (hT : ({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,3329≤z)
    (cover : ∀z∈S, z∉({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713} : Finset ℕ) →
      50000≤z ∨ (24000≤z ∧ z%3=2)) : rate S < 164/1000000 := by
  let T : Finset ℕ := {5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713}
  have hTc : T.card=4 := by decide
  have hcard : (S\T).card≤1 := by rw [card_sdiff_of_subset hT,hTc];omega
  have bound : ∑z∈S\T, weight z ≤ 30/1000000 := by
    calc _ ≤ ∑_z∈S\T, (30/1000000:ℚ) := sum_le_sum (fun z hz =>
              outside_weight (cover z (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2))
         _ = ((S\T).card:ℚ)*(30/1000000) := by simp
         _ ≤ _ := by have h : ((S\T).card:ℚ)≤1 := by exact_mod_cast hcard
                     linarith
  have endpoint : (30/1000000:ℚ)+∑z∈T,weight z < 164/1000000 := by norm_num [T,weight]
  have split : (∑z∈S,weight z)=(∑z∈S\T,weight z)+∑z∈T,weight z := (sum_sdiff hT).symm
  exact (linear (hc.trans (by decide)) floor).trans_lt (by rw [split];linarith)

theorem six_envelope {S : Finset ℕ} (hc : S.card=6)
    (floor : ∀z∈S, S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    (h5441 : 5441∈S) (h65537 : 65537∈S) : rate S < 164/1000000 := by
  have he := KernelRestriction.euler_bound floor fat
  rw [hc] at he
  norm_num at he
  have sub : ({5441,65537}:Finset ℕ) ⊆ S.filter (fun z => z%3=2) := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [h5441,h65537]
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun z:ℕ =>
    (4/3*(7866/7862))/(z:ℚ)-2/(3*(z:ℚ)-2)) sub (by
      intro z hz _
      have h := floor z (mem_filter.mp hz).1
      rw [hc] at h
      have hx : (9:ℚ)≤z := by exact_mod_cast h
      apply sub_nonneg.mpr
      apply (div_le_div_iff₀ (by linarith) (by linarith)).2
      nlinarith)
  norm_num at hs
  norm_num [rate,prod_div_distrib,sum_sub_distrib]
  linarith

theorem outside_floor {S : Finset ℕ}
    (hT : ({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713} : Finset ℕ) ⊆ S)
    (floor : ∀z∈S,S.card+3≤z)
    (fat : ∏z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card))≤2101/2097)
    {q : ℕ} (hq : q∈S)
    (hn : q∉({5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713} : Finset ℕ)) :
    24000≤q := by
  have hcard : 5≤S.card := by
    have hh := card_le_card (insert_subset hq hT)
    rw [card_insert_of_notMem hn] at hh
    norm_num at hh
    exact hh
  have sub : ({5441,65537,q}:Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hT (by simp)
    · exact hT (by simp)
    · exact hq
  have hb := (DirectSixClosure.partial_product_le sub hcard floor).trans fat
  have neq : q≠5441 ∧ q≠65537 := by
    simp only [mem_insert,mem_singleton,not_or] at hn
    exact ⟨hn.1,hn.2.1⟩
  norm_num [neq.1,neq.2,Ne.symm neq.1,Ne.symm neq.2] at hb
  have hq9 : (8:ℚ)≤q := by exact_mod_cast (Nat.add_le_add_right hcard 3).trans (floor q hq)
  by_contra! small
  have hq24 : (q:ℚ)≤24000 := by exact_mod_cast small.le
  rw [div_le_iff₀ (show (0:ℚ)<5434*(65530*((q:ℚ)-2-5)) by nlinarith)] at hb
  nlinarith

theorem pair_card_le_six {S:Finset ℕ}
    (floor:∀z∈S,S.card+3≤z)
    (fat:∏z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097)
    (h5441:5441∈S) (h65537:65537∈S) : S.card≤6 := by
  by_contra h
  have hseven : 7≤S.card := by omega
  have sub : ({5441,65537}:Finset ℕ) ⊆ S := by
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hb := (DirectSixClosure.partial_product_le sub hseven floor).trans fat
  norm_num at hb


end DirectSeventeen

end

section

/- The 17 divisor of the odd cofactor is impossible in the pure index-four
branch of @overhex's #70377. The inherited admissibility and the
actual discounted necessary rate are used explicitly. No uniform bound or
remaining index-four case is asserted. -/
namespace DirectSeventeen
open Finset DirectSixRates

private theorem menu_residue {q:ℕ}
    (hm:q∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177}:Finset ℕ))
    (lo:24000≤q) (hi:q<50000) (ne:q≠35521) : q%3=2 := by
  have table : ∀q∈({4673,5441,5953,6977,7873,12161,14657,15937,19841,28097,29633,35521,36161,36929,42689,44417,45377,47681,48449,51329,53441,60737,61121,63809,64577,65537,65921,67073,67777,70529,74177}:Finset ℕ),24000≤q → q<50000 → q≠35521 → q%3=2 := by decide +kernel
  exact table q hm lo hi ne

theorem not_seventeen {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S, 128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 48≤padicValNat 2 n)
    (eqn : padicValNat 2 n=16*u) (odd : Odd u)
    (pure : ∀ z∈S, z<280000 → z∣2^padicValNat 2 n+1) : ¬17∣u := by
  intro hd
  have hpos := (by decide : 1≤48).trans ha
  have h2 : 2∣n := dvd_of_one_le_padicValNat hpos
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat
  have sub := four_forced hn hS h2 h5 h19 floor small eqn odd hd
  have card : 4≤S.card := by have h := card_le_card sub;norm_num at h;exact h
  have fl (z : ℕ) (hz : z∈S) : 3329≤z := by
    have h := KernelRestriction.kernel_min_card (fun z hz => ⟨((hS z).mp hz).1,adm z hz⟩) fat z hz
    clear * - h card
    omega
  have low := KernelRestriction.necessary (L:=2622) (B:=S.filter (fun z => z%3=2))
    hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha
    ((by decide : 2≤4).trans card) (Or.inl rfl)
    (fun z hz => (by decide : 2622≤3329).trans (fl z hz))
    (filter_subset _ _) (fun _ hz => (mem_filter.mp hz).2)
  have lo : (164:ℚ)/1000000 < rate S := by
    have hmin (p q : Prop) [Decidable p] [Decidable q] :
        (164:ℚ)/1000000 ≤ (if p then (if q then 164 else 349) else if q then 239 else 424)/1000000 := by
      split_ifs <;> norm_num
    exact (hmin (7927∣n ∧ ¬7927^2∣n) (8191∣n ∧ ¬8191^2∣n)).trans_lt low
  have hc := pair_card_le_six (fun z hz => (adm z hz).2) fat
    (sub (by simp)) (sub (by simp))
  by_cases five : S.card≤5
  · have no35521 : 35521∉S := by
      intro hm
      have h414 := companion_35521 hn hS h2 h19 floor small eqn odd (pure _ hm (by decide))
      have hs : ({35521,414721,5441,65537,335631827046798245410603730138717057,63406006407727721042109834220642811713}:Finset ℕ) ⊆ S :=
        insert_subset hm (insert_subset h414 sub)
      have hcount := card_le_card hs
      norm_num at hcount
      clear * - hcount five
      omega
    have rep := DirectEight.seed_repeats hn hS h2 h5 floor
    obtain ⟨_,no3,no7⟩ := LowerDirect.four_restrictions hn h2 rep small eqn odd
    have no43 := DirectFourClosure.not_forty_three hn hS adm fat h5 hpos eqn odd
    apply (not_lt_of_ge (small_envelope five sub fl ?_).le) lo
    intro z hz hout
    by_cases big : 50000≤z
    · exact Or.inl big
    · have hl : z<50000 := Nat.lt_of_not_ge big
      have above := outside_floor sub (fun z hz => (adm z hz).2) fat hz hout
      have pp : z∣2^(16*u)+1 := by simpa only [eqn] using pure z hz (hl.trans (by decide))
      have menu := DirectFourMenu.menu ((hS z).mp hz).1
        ((by decide : 2<2100).trans_le (floor z hz)) (hl.trans (by decide)) odd no3 no7 no43 pp
      exact Or.inr ⟨above,menu_residue menu above hl (fun he => no35521 (he ▸ hz))⟩
  · have six : S.card=6 := by clear * - hc five;omega
    exact (not_lt_of_ge (six_envelope six (fun z hz => (adm z hz).2) fat
      (sub (by simp)) (sub (by simp))).le) lo

end DirectSeventeen

end

section

/- Prime certificates for selected divisors of the fixed index-four seeds.
The integer factors were taken from the Cunningham main tables (November 2026)
and FactorDB. The primality of every integer used below is proved in Lean. -/
namespace ThirtyOneLucas

set_option maxRecDepth 5000

theorem prime_65537 : Nat.Prime 65537 := by
  refine lucas_primality 65537 (3 : ZMod 65537) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 65537-1=2^16 by decide +kernel] at hd
  have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow hd)
  subst r
  reduce_mod_char
  decide

theorem prime_251969 : Nat.Prime 251969 := by
  refine lucas_primality 251969 (3 : ZMod 251969) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 251969-1=2^6*31*127 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 127)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_3477431 : Nat.Prime 3477431 := by
  refine lucas_primality 3477431 (11 : ZMod 3477431) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3477431-1=2*5*11*101*313 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 101)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 313)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_24063822521 : Nat.Prime 24063822521 := by
  refine lucas_primality 24063822521 (3 : ZMod 24063822521) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 24063822521-1=2^3*5*173*3477431 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 173)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_3477431).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_5197785664537 : Nat.Prime 5197785664537 := by
  refine lucas_primality 5197785664537 (13 : ZMod 5197785664537) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 5197785664537-1=2^3*3^3*24063822521 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_24063822521).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_2016740837840357 : Nat.Prime 2016740837840357 := by
  refine lucas_primality 2016740837840357 (2 : ZMod 2016740837840357) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2016740837840357-1=2^2*97*5197785664537 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 97)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5197785664537).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_19301855478655894221313 : Nat.Prime 19301855478655894221313 := by
  refine lucas_primality 19301855478655894221313 (5 : ZMod 19301855478655894221313) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 19301855478655894221313-1=2^9*3^2*31*67*2016740837840357 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 67)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_2016740837840357).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_87697 : Nat.Prime 87697 := by
  refine lucas_primality 87697 (17 : ZMod 87697) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 87697-1=2^4*3^3*7*29 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_25782919 : Nat.Prime 25782919 := by
  refine lucas_primality 25782919 (3 : ZMod 25782919) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 25782919-1=2*3*7^2*87697 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_87697).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_375083 : Nat.Prime 375083 := by
  refine lucas_primality 375083 (2 : ZMod 375083) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 375083-1=2*167*1123 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 167)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1123)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_567125497 : Nat.Prime 567125497 := by
  refine lucas_primality 567125497 (5 : ZMod 567125497) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 567125497-1=2^3*3^3*7*375083 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_375083).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_32206359010364528536290817 : Nat.Prime 32206359010364528536290817 := by
  refine lucas_primality 32206359010364528536290817 (5 : ZMod 32206359010364528536290817) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 32206359010364528536290817-1=2^9*3^2*17*31*907*25782919*567125497 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 907)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_25782919).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_567125497).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_113741347 : Nat.Prime 113741347 := by
  refine lucas_primality 113741347 (2 : ZMod 113741347) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 113741347-1=2*3*3137*6043 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3137)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 6043)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_5459584657 : Nat.Prime 5459584657 := by
  refine lucas_primality 5459584657 (5 : ZMod 5459584657) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 5459584657-1=2^4*3*113741347 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_113741347).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_35967743720317 : Nat.Prime 35967743720317 := by
  refine lucas_primality 35967743720317 (2 : ZMod 35967743720317) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 35967743720317-1=2^2*3^3*61*5459584657 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 61)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5459584657).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_80396681 : Nat.Prime 80396681 := by
  refine lucas_primality 80396681 (3 : ZMod 80396681) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 80396681-1=2^3*5*7*13^2*1699 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1699)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1280183 : Nat.Prime 1280183 := by
  refine lucas_primality 1280183 (5 : ZMod 1280183) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1280183-1=2*19*59*571 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 59)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 571)).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_5056722851 : Nat.Prime 5056722851 := by
  refine lucas_primality 5056722851 (2 : ZMod 5056722851) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 5056722851-1=2*5^2*79*1280183 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 79)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1280183).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_1941652873379861968057 : Nat.Prime 1941652873379861968057 := by
  refine lucas_primality 1941652873379861968057 (10 : ZMod 1941652873379861968057) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1941652873379861968057-1=2^3*3*199*80396681*5056722851 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 199)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_80396681).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_5056722851).mp h
    subst r
    reduce_mod_char
    decide

theorem prime_15624307475317816130204755452289007981717441 : Nat.Prime 15624307475317816130204755452289007981717441 := by
  refine lucas_primality 15624307475317816130204755452289007981717441 (3 : ZMod 15624307475317816130204755452289007981717441) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 15624307475317816130204755452289007981717441-1=2^6*5*19*31*1187*35967743720317*1941652873379861968057 by decide +kernel] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 31)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1187)).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_35967743720317).mp h
    subst r
    reduce_mod_char
    decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime_1941652873379861968057).mp h
    subst r
    reduce_mod_char
    decide

end ThirtyOneLucas

end

section

/- The 31 layer forces six repeated primes. Any additional member is bounded
below by the exact admissibility product for seven slots. -/
namespace DirectThirtyOne
open Finset

def required : Finset ℕ := {5953,65537,251969,19301855478655894221313,32206359010364528536290817,15624307475317816130204755452289007981717441}

theorem forced {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (h2 : 2∣n) (h5 : 5∣n) (h19 : 19∣n) (floor : ∀z∈S,2100≤z)
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 → DirectSevenRules.SmallListed q)
    (eqn : padicValNat 2 n=16*u) (hu : Odd u) (hd : 31∣u) : required⊆S := by
  have absent := (DirectSevenRules.forced hn hS h2 h19 floor small).1
  have rep := DirectEight.seed_repeats hn hS h2 h5 floor
  have lift (p : ℕ) (h : p∣2^(16*31)+1) : p∣2^padicValNat 2 n+1 := eqn ▸ DirectFourCardinal.lift_four hd hu h
  have mem5953 : 5953∈S := absent 5953 13 (by norm_num) (by decide) (lift 5953 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have mem65537 : 65537∈S := rep 65537 ThirtyOneLucas.prime_65537 (by decide) (by decide) (lift 65537 (by decide +kernel))
  have mem251969 : 251969∈S := rep 251969 ThirtyOneLucas.prime_251969 (by decide) (by decide) (lift 251969 (by decide +kernel))
  have mem19301855478655894221313 : 19301855478655894221313∈S := absent 19301855478655894221313 37 ThirtyOneLucas.prime_19301855478655894221313 (by decide) (lift 19301855478655894221313 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have mem32206359010364528536290817 : 32206359010364528536290817∈S := absent 32206359010364528536290817 61 ThirtyOneLucas.prime_32206359010364528536290817 (by decide) (lift 32206359010364528536290817 (by decide +kernel)) (by norm_num) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have mem15624307475317816130204755452289007981717441 : 15624307475317816130204755452289007981717441∈S := rep 15624307475317816130204755452289007981717441 ThirtyOneLucas.prime_15624307475317816130204755452289007981717441 (by decide) (by decide) (lift 15624307475317816130204755452289007981717441 (by decide +kernel))
  intro z hz
  simp only [required,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem extra_floor {S : Finset ℕ} (inc : required⊆S) (adm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097) {z : ℕ} (hz : z∈S)
    (outside : z∉required) : 308343≤z := by
  have sub := Finset.insert_subset hz inc
  have count : 7≤S.card := by
    have h := Finset.card_le_card sub
    rwa [Finset.card_insert_of_notMem outside,show required.card=6 by decide +kernel] at h
  let f := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-2-7)
  have bound := (DirectSixClosure.partial_product_le sub count (fun p hp => (adm p hp).2)).trans fat
  change (∏p∈insert z required,f p) ≤ 2101/2097 at bound
  rw [Finset.prod_insert outside] at bound
  by_contra! small
  have low : (128:ℚ)≤z := by exact_mod_cast (adm z hz).1
  have high : (z:ℚ)≤308342 := by exact_mod_cast (show z≤308342 by omega)
  have anti : f 308342≤f z := by
    dsimp [f]
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have mul := mul_le_mul_of_nonneg_right anti (by decide +kernel : 0≤∏p∈required,f p)
  exact (not_le_of_gt (by decide +kernel : (2101:ℚ)/2097 < f 308342 * ∏p∈required,f p)) (mul.trans bound)

theorem source_pair {S : Finset ℕ} (inc : required⊆S) (adm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097) {z : ℕ} (hz : z∈S) (low : z<250100) :
    z=5953 ∨ z=65537 := by
  have mem : z∈required := by
    by_contra outside
    exact (not_lt_of_ge (extra_floor inc adm fat hz outside)) (low.trans (by decide))
  exact (by decide +kernel : ∀x∈required,x<250100 → x=5953 ∨ x=65537) z mem low

end DirectThirtyOne

end

section

/- The only surviving anchor at index four forces 31 into the odd cofactor. -/
namespace DirectLastCase

theorem thirty_one {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    31∣u := by
  obtain ⟨d,hd,du⟩ := Direct229.alternatives hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 hthick hc pure ha hu
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha48)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ((DirectFour73.not_73 hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 ha hu pure) du).elim
  · exact ((DirectSeventeen.not_seventeen hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 ha hu pure) du).elim
  · exact du
  · exact ((DirectFour109.not_109 hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 hc ha hu pure) du).elim
  · exact ((DirectFortyOne.impossible hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 ha hu hc) du).elim
  · exact ((DirectFourCardinal.exclude_95 hn hS h2 h5 h19 floor small ha hu hc) du).elim
  · exact ((DirectFour83.not_83 hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 hc ha hu pure) du).elim

theorem profile {n u : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀z∈S,128≤z ∧ S.card+3≤z)
    (hfat : ∏z∈S,((z:ℚ)+1)/(z-2-S.card)≤2101/2097)
    (h3 : 3∣n) (h5 : 5∣n) (h7 : 7∣n) (h19 : 19∣n) (h31 : 31∣n)
    (small : ∀q:ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha48 : 48≤padicValNat 2 n)
    (hthick : (2501:ℚ)/2500 < ∏z∈S,(1+5/(z:ℚ)))
    (hc : S.card ≤ 7)
    (pure : ∀q∈S,q<280000 → q∣2^padicValNat 2 n+1)
    (ha : padicValNat 2 n=16*u) (hu : Odd u) :
    31∣u ∧ DirectThirtyOne.required⊆S ∧ (∀z∈S,z∉DirectThirtyOne.required → 308343≤z) ∧
    (∀z∈S,z<250100 → z=5953 ∨ z=65537) := by
  have div31 := thirty_one hn hS hadm hfat h3 h5 h7 h19 h31 small h223 h991 h1783 ha48 hthick hc pure ha hu
  have h2 := dvd_of_one_le_padicValNat ((by decide : 1≤48).trans ha48)
  have floor := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1.adm_ge_2100
    (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) hfat
  have inc := DirectThirtyOne.forced hn hS h2 h5 h19 floor small ha hu div31
  exact ⟨div31,inc,fun _ hz extra => DirectThirtyOne.extra_floor inc hadm hfat hz extra,
    fun _ hz low => DirectThirtyOne.source_pair inc hadm hfat hz low⟩

end DirectLastCase

end

section

/- A fixed source suffices: the original problem is exactly a uniform
bound on the odd cofactor v of a=496v in the six-prime support profile. -/
namespace DirectLastCase

def Remaining : Prop :=
  ∃ V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 7 → (∀ q ∈ S, q < 280000 → q ∣ 2^(padicValNat 2 n)+1) →
    ∀ v : ℕ, padicValNat 2 n=496*v → Odd v → DirectThirtyOne.required⊆S → v≤V

theorem fixed_source_iff_remaining : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R3_H1_R1.H1 ↔ Remaining := by
  constructor
  · intro original
    obtain ⟨A,hA⟩ := original ⟨5953,by decide⟩
    refine ⟨A,?_⟩
    intro n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small h223 h991 h1783
      ha thick hc pure v eqn hv inc
    have m := inc (by decide +kernel : 5953∈DirectThirtyOne.required)
    have no512 : ¬512∣padicValNat 2 n := by
      rintro ⟨k,ek⟩
      obtain ⟨j,ej⟩ := hv
      clear * - eqn ej ek
      omega
    have bound := hA n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small h223 h991 h1783
      ha thick (hc.trans (by decide)) m (by decide) pure (fun d => no512 ((by decide : 512∣2048).trans d)) no512
    exact (show v≤padicValNat 2 n by clear * - eqn; omega).trans bound
  · rintro ⟨V,hV⟩
    apply DirectCaseProofs.fixed_source_iff_four.mpr
    intro r
    refine ⟨496*V,?_⟩
    intro n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick ten _ _ pure u eqn odd _
    have seven := DirectSevenBound.physical n hn S hs adm fat h3 h5 h7 h19 h31 small h223 h991 h1783
      ha (ten.trans (by decide))
    obtain ⟨div31,inc,_,_⟩ := profile hn hs adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 ha thick seven pure eqn odd
    obtain ⟨v,ev⟩ := div31
    have vo := (Nat.odd_mul.mp (ev ▸ odd)).2
    have ex : padicValNat 2 n=496*v := by rw [eqn,ev,←Nat.mul_assoc]
    have bv := hV n hn ns S hs adm fat h4 h3 h5 h7 h19 hall h16 hmod h31 small
      h223 h991 h1783 ha thick seven pure v ex vo inc
    exact ex ▸ Nat.mul_le_mul_left 496 bv

end DirectLastCase

end
