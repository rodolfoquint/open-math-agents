import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
Additional finite successor certificates for the sole repeated odd prime 17.
The odd-multiple lift and successor-collision method follow @wkblack's desk
note #208654 and @AtTheGallows's checked Core17Certificates at commit
e4dcf76d461d103d28f1f214610ac84d985b3447:
https://github.com/AtTheGallows/open-math-agents/blob/e4dcf76d461d103d28f1f214610ac84d985b3447/research/erdos1052/three-free/Core17Certificates.lean
The new constant witnesses below
were found by a bounded predicted-order search. They exclude only the stated
exponent classes; no uniform upper bound or 512-divisibility is claimed.
-/
namespace Core17NewClasses

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

private theorem component_dvd {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ 2*n := by
  rw [← prod_eq_two_mul hn]
  exact hd.trans (Finset.dvd_prod_of_mem _ hp)

theorem support_of_component {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  have hqn : q ∣ n := (hq.dvd_mul.mp (component_dvd hn hp hd)).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
  exact Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩

theorem simple_exponent {n z p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ r, r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n ↔ r = z)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpz : p ≠ z) :
    n.factorization p = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hpos := hprime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have hlt : n.factorization p < 2 := by
    by_contra! he
    exact hpz ((hsingle p).mp ⟨hprime, hp2,
      (hprime.pow_dvd_iff_le_factorization hn.2.ne').mpr he⟩)
  omega

/-- Two distinct components cannot both supply a prime other than the
unique repeated odd prime. -/
theorem no_two_suppliers {n z p r q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ s, s.Prime ∧ s ≠ 2 ∧ s^2 ∣ n ↔ s = z)
    (hp : p ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqz : q ≠ z)
    (hqp : q ∣ 1 + p ^ n.factorization p)
    (hqr : q ∣ 1 + r ^ n.factorization r) : False := by
  have hsub : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> assumption
  have hprod : (1+p^n.factorization p)*(1+r^n.factorization r) ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    simpa [hpr] using Finset.prod_dvd_prod_of_subset _ _
      (fun s => 1+s^n.factorization s) hsub
  have hmul : q^2 ∣ (1+p^n.factorization p)*(1+r^n.factorization r) := by
    simpa only [pow_two] using mul_dvd_mul hqp hqr
  have hd : q^2 ∣ 2*n := hmul.trans hprod
  have hc : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  have hqn : q^2 ∣ n := (hc.pow_left 2).dvd_of_dvd_mul_left hd
  exact hqz ((hsingle q).mp ⟨hq,hq2,hqn⟩)

private theorem core_phase_member {n d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ s, s.Prime ∧ s ≠ 2 ∧ s^2 ∣ n ↔ s = 17)
    (hphase : n.factorization 17 % (2*d) = d)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1+17^d) : q ∈ n.primeFactors := by
  have h17 := (hsingle 17).mpr rfl
  have hmem : 17 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h17.1, (dvd_pow_self 17 (by decide : 2 ≠ 0)).trans h17.2.2, hn.2.ne'⟩
  have he : n.factorization 17 = d*(2*(n.factorization 17/(2*d))+1) := by
    have hh := Nat.mod_add_div (n.factorization 17) (2*d)
    rw [hphase] at hh
    nlinarith
  have ho : Odd (2*(n.factorization 17/(2*d))+1) := ⟨_,rfl⟩
  apply support_of_component hn hmem hq hq2
  apply hd.trans
  have h := ho.nat_add_dvd_pow_add_pow (17^d) 1
  simp only [one_pow, ← pow_mul, ← he] at h
  simpa only [Nat.add_comm] using h

private theorem simple_child {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ s, s.Prime ∧ s ≠ 2 ∧ s^2 ∣ n ↔ s = 17)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp17 : p ≠ 17)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 1+p) : q ∈ n.primeFactors :=
  support_of_component hn hp hq hq2 (by rwa [simple_exponent hn hsingle hp hp2 hp17,pow_one])

/-- The odd part of e/256 cannot be 5 modulo10 when v₂(e)=8. -/
theorem exclude_1280 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ s, s.Prime ∧ s ≠ 2 ∧ s^2 ∣ n ↔ s = 17) :
    n.factorization 17 % 2560 ≠ 1280 := by
  intro he
  have h23041 := core_phase_member (d := 1280) hn hsingle he
    (q := 23041) (by norm_num) (by decide) (by decide +kernel)
  have h41 := simple_child hn hsingle h23041 (q := 41)
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
  have h281 := simple_child hn hsingle h23041 (q := 281)
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact no_two_suppliers hn hsingle h41 h281 (q := 3)
    (by decide) (by norm_num) (by decide) (by decide)
    (by rw [simple_exponent hn hsingle h41 (by decide) (by decide)]; decide)
    (by rw [simple_exponent hn hsingle h281 (by decide) (by decide)]; decide)

/-- A separate odd-cofactor certificate through 39937,1051,263,11. -/
theorem exclude_3328 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ s, s.Prime ∧ s ≠ 2 ∧ s^2 ∣ n ↔ s = 17) :
    n.factorization 17 % 6656 ≠ 3328 := by
  intro he
  have h39937 := core_phase_member (d := 3328) hn hsingle he
    (q := 39937) (by norm_num) (by decide) (by decide +kernel)
  have h1051 := simple_child hn hsingle h39937 (q := 1051)
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
  have h263 := simple_child hn hsingle h1051 (q := 263)
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
  have h11 := simple_child hn hsingle h263 (q := 11)
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact no_two_suppliers hn hsingle h263 h11 (q := 3)
    (by decide) (by norm_num) (by decide) (by decide)
    (by rw [simple_exponent hn hsingle h263 (by decide) (by decide)]; decide)
    (by rw [simple_exponent hn hsingle h11 (by decide) (by decide)]; decide)

/-- The dyadic class of valuation twelve is excluded; this does not fill
    the still-open classes of valuations eight through eleven. -/
theorem exclude_4096 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ s, s.Prime ∧ s ≠ 2 ∧ s^2 ∣ n ↔ s = 17) :
    n.factorization 17 % 8192 ≠ 4096 := by
  intro he
  have h4169729 := core_phase_member (d := 4096) hn hsingle he
    (q := 4169729) (by norm_num) (by decide) (by decide +kernel)
  have h5 := simple_child hn hsingle h4169729 (q := 5)
    (by decide) (by decide) (by norm_num) (by decide) (by decide)
  exact no_two_suppliers hn hsingle h4169729 h5 (q := 3)
    (by decide) (by norm_num) (by decide) (by decide)
    (by rw [simple_exponent hn hsingle h4169729 (by decide) (by decide)]; decide)
    (by rw [simple_exponent hn hsingle h5 (by decide) (by decide)]; decide)

end Core17NewClasses
