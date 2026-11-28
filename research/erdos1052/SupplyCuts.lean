import OMAReductions.R_Erdos1052_erdos_1052_R1
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1
import Mathlib

/-!
# Prime suppliers in a unitary perfect number

For any subset U of the odd prime factors, X is the product of its full
prime powers, and B is the product of the component sums outside U. The
greatest common divisor of X and B describes the external supply to U.
We prove bounds for this gcd and recover an incoming edge for every
nonempty U. Consequently every odd prime is reachable from a divisor of
the dyadic seed. Above half the greatest repeated odd component sum, a
path exists on which every supplier after the seed is simple.

In the absence of three, the square of the gcd is at least
2*4^|U|/(|U|+2). For repeated components the gcd itself is at least
(500/549)*2^|U|. If the outgoing edges of a collection of components with
bounded product are removed, the product of the components cut off from
two is uniformly bounded.

The unformalized reachability observation is due to @krezojh in desk note
#208348 following #206895. This proof uses @adammcarter's first registered
product identity and @justusklocke-cloud's bounded-external-factor theorem
from PR #19978. The numerical estimate for repeated primes is the one
checked in PR #41835 and published in NineSimple.lean.
-/

/-
Subset supply for actual unitary perfect numbers. The unitary product formula
and prime-power support facts are reused from the first registered reduction
of Erdos1052; no unmerged reduction or hypothetical product identity is used.
-/

namespace Erdos1052Supply

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1

def mass (n : ℕ) (U : Finset ℕ) : ℕ := ∏ p ∈ U, p ^ n.factorization p

def outside (n : ℕ) (U : Finset ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors \ U, (1 + p ^ n.factorization p)

def inside (n : ℕ) (U : Finset ℕ) : ℕ :=
  ∏ p ∈ U, ((1 + p ^ n.factorization p) / 2)

theorem mass_pos {n : ℕ} {U : Finset ℕ} (hU : U ⊆ n.primeFactors) :
    0 < mass n U := Nat.pos_of_ne_zero (ppart_ne_zero hU)

theorem mass_dvd {n : ℕ} {U : Finset ℕ} (hn : n ≠ 0)
    (hU : U ⊆ n.primeFactors) : mass n U ∣ n :=
  (mem_udiv.mp (ppart_mem_udiv hn hU)).1

theorem mass_coprime_two {n : ℕ} {U : Finset ℕ}
    (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) : (mass n U).Coprime 2 := by
  apply Nat.Coprime.prod_left
  intro p hp
  exact ((Nat.prime_of_mem_primeFactors (hU hp)).odd_of_ne_two
    (by rintro rfl; exact h2 hp)).pow.coprime_two_right

theorem selected_product {n : ℕ} {U : Finset ℕ}
    (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) :
    (∏ p ∈ U, (1 + p ^ n.factorization p)) = 2 ^ U.card * inside n U := by
  calc
    (∏ p ∈ U, (1 + p ^ n.factorization p)) =
        ∏ p ∈ U, 2 * ((1 + p ^ n.factorization p) / 2) := by
      apply Finset.prod_congr rfl
      intro p hp
      apply (Nat.mul_div_cancel' ?_).symm
      have ho : Odd p := (Nat.prime_of_mem_primeFactors (hU hp)).odd_of_ne_two
        (by rintro rfl; exact h2 hp)
      rw [add_comm, ← even_iff_two_dvd]
      exact ho.pow.add_one
    _ = 2 ^ U.card * inside n U := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      rfl

theorem divided_balance {n : ℕ} {U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) :
    2 ^ U.card * (outside n U * inside n U) = 2 * n := by
  have hb := Finset.prod_sdiff (f := fun p => 1 + p ^ n.factorization p) hU
  rw [selected_product hU h2, prod_eq_two_mul hn] at hb
  simpa only [outside, mul_assoc, mul_left_comm] using hb

theorem mass_dvd_outside_mul_inside {n : ℕ} {U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) :
    mass n U ∣ outside n U * inside n U := by
  have hd : mass n U ∣ 2 * n := dvd_mul_of_dvd_right (mass_dvd hn.2.ne' hU) 2
  rw [← divided_balance hn hU h2] at hd
  exact ((mass_coprime_two hU h2).pow_right U.card).dvd_of_dvd_mul_left hd

theorem gcd_gt_one_source {n : ℕ} {U : Finset ℕ} (hU : U ⊆ n.primeFactors)
    (hgcd : 1 < Nat.gcd (mass n U) (outside n U)) :
    ∃ q ∈ U, ∃ r ∈ n.primeFactors \ U, q ∣ 1 + r ^ n.factorization r := by
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hgcd)
  have hqm : q ∣ mass n U := hqg.trans (Nat.gcd_dvd_left _ _)
  have hqb : q ∣ outside n U := hqg.trans (Nat.gcd_dvd_right _ _)
  have hqU : q ∈ U := by
    rw [← primeFactors_ppart hU]
    exact Nat.mem_primeFactors.mpr ⟨hq, hqm, (mass_pos hU).ne'⟩
  obtain ⟨r, hr, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqb
  exact ⟨q, hqU, r, hr, hqr⟩

end Erdos1052Supply

namespace Erdos1052Supply

/-- The external supply accounts for the part of a set of odd components
that its own half-successors cannot supply. This refines the fixed base
3/2 estimate in the proof of Left to Solve PR #19978. -/
theorem cut_growth {U : Finset ℕ} {f : ℕ → ℕ} {B d : ℕ}
    (hd : 1 ≤ d) (hmin : ∀ p ∈ U, d ≤ f p)
    (hB : 0 < B)
    (hdiv : (∏ p ∈ U, f p) ∣ B * ∏ p ∈ U, ((1+f p)/2)) :
    (2*d)^U.card ≤ (d+1)^U.card * Nat.gcd (∏ p ∈ U, f p) B := by
  let X := ∏ p ∈ U, f p
  let I := ∏ p ∈ U, ((1+f p)/2)
  let g := Nat.gcd X B
  have hI : 0 < I := Finset.prod_pos fun p hp => by have := hmin p hp; omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_right X hB
  have hpaid : X ∣ g*I := dvd_gcd_mul_of_dvd_mul hdiv
  have hX := Nat.le_of_dvd (Nat.mul_pos hg hI) hpaid
  have hprod : (2*d)^U.card * I ≤ (d+1)^U.card * X := by
    dsimp only [I, X]
    rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hhalf : 2*((1+f p)/2) ≤ 1+f p := by omega
    calc
      2*d*((1+f p)/2) = d*(2*((1+f p)/2)) := by ring
      _ ≤ d*(1+f p) := Nat.mul_le_mul_left _ hhalf
      _ ≤ (d+1)*f p := by have := hmin p hp; nlinarith
  have hfinal := hprod.trans (Nat.mul_le_mul_left ((d+1)^U.card) hX)
  rw [← Nat.mul_assoc] at hfinal
  exact Nat.le_of_mul_le_mul_right hfinal hI

end Erdos1052Supply

namespace Erdos1052Supply

/-- Follow an odd prime divisor of a component sum, keeping each vertex in
the actual support. The vertices in D have their outgoing edges removed. -/
def Edge (n : ℕ) (D : Finset ℕ) (r p : ℕ) : Prop :=
  r ∈ n.primeFactors ∧ r ∉ D ∧ p ∈ n.primeFactors ∧ p ≠ 2 ∧
    p ∣ 1 + r^(n.factorization r)

/-- Odd prime factors that lose every path from two after deleting the
outgoing edges of D. -/
noncomputable def separated (n : ℕ) (D : Finset ℕ) : Finset ℕ := by
  classical
  exact n.primeFactors.filter (fun p => p ≠ 2 ∧ ¬ Relation.ReflTransGen (Edge n D) 2 p)

theorem mem_separated {n p : ℕ} {D : Finset ℕ} :
    p ∈ separated n D ↔ p ∈ n.primeFactors ∧ p ≠ 2 ∧
      ¬ Relation.ReflTransGen (Edge n D) 2 p := by
  classical
  simp only [separated, Finset.mem_filter]

theorem separated_no_other_source {n p r : ℕ} {D : Finset ℕ}
    (hp : p ∈ separated n D) (hr : r ∈ n.primeFactors \ separated n D) (hrD : r ∉ D) :
    ¬ p ∣ 1+r^(n.factorization r) := by
  intro hd
  obtain ⟨hpin, hp2, hnot⟩ := mem_separated.mp hp
  obtain ⟨hrn, hrnot⟩ := Finset.mem_sdiff.mp hr
  have before : Relation.ReflTransGen (Edge n D) 2 r := by
    by_cases hr2 : r=2
    · exact hr2 ▸ Relation.ReflTransGen.refl
    · by_contra hn
      exact hrnot (mem_separated.mpr ⟨hrn, hr2, hn⟩)
  exact hnot (before.tail ⟨hrn, hrD, hpin, hp2, hd⟩)

/-- An incoming edge for every nonempty set of odd primes suffices to
recover an actual seed divisor and a path from it to the chosen prime. -/
theorem path_of_incoming {n : ℕ}
    (incoming : ∀ U ⊆ n.primeFactors, 2 ∉ U → U.Nonempty →
      ∃ p ∈ U, ∃ r ∈ n.primeFactors \ U, p ∣ 1+r^(n.factorization r))
    {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∣ 2^(n.factorization 2)+1 ∧
      Relation.ReflTransGen (Edge n ∅) q p := by
  let U := separated n ∅
  have hU : U ⊆ n.primeFactors := fun _ hx => (mem_separated.mp hx).1
  have h2 : 2 ∉ U := fun h => (mem_separated.mp h).2.1 rfl
  have reach : Relation.ReflTransGen (Edge n ∅) 2 p := by
    by_contra hh
    obtain ⟨s, hs, r, hr, hd⟩ := incoming U hU h2 ⟨p, mem_separated.mpr ⟨hp,hp2,hh⟩⟩
    exact separated_no_other_source hs hr (Finset.notMem_empty r) hd
  rcases reach.cases_head with he | ⟨q, hq, tail⟩
  · exact (hp2 he.symm).elim
  · exact ⟨q, hq.2.2.1, hq.2.2.2.1, (Nat.add_comm 1 _ ▸ hq.2.2.2.2), tail⟩

end Erdos1052Supply

namespace Erdos1052Supply

theorem prime_le_component {n p : ℕ} (hp : p ∈ n.primeFactors) :
    p ≤ p^(n.factorization p) := by
  obtain ⟨hprime, hdiv, hn⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.le_self_pow (hprime.factorization_pos_of_dvd hn hdiv).ne' p

theorem physical_cut_growth {n d : ℕ} {U : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) (hd : 1 ≤ d)
    (hmin : ∀ p ∈ U, d ≤ p^(n.factorization p)) :
    (2*d)^U.card ≤ (d+1)^U.card * Nat.gcd (mass n U) (outside n U) := by
  have hB : 0 < outside n U := Finset.prod_pos fun _ _ => by omega
  exact cut_growth hd hmin hB (mass_dvd_outside_mul_inside hn hU h2)

/-- Any nonempty subset of odd components receives a prime from outside. -/
theorem incoming_source {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (U : Finset ℕ) (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) (hne : U.Nonempty) :
    ∃ p ∈ U, ∃ r ∈ n.primeFactors \ U, p ∣ 1+r^(n.factorization r) := by
  have large (p) (hp : p ∈ U) : 2 ≤ p^(n.factorization p) :=
    (Nat.prime_of_mem_primeFactors (hU hp)).two_le.trans (prime_le_component (hU hp))
  have cut := physical_cut_growth hn hU h2 (by decide : 1 ≤ 2) large
  have hcard := Finset.card_pos.mpr hne
  have gap : 3^U.card < 4^U.card := Nat.pow_lt_pow_left (by decide) (by omega)
  apply gcd_gt_one_source hU
  by_contra! hsmall
  have hle := cut.trans (Nat.mul_le_mul_left (3^U.card) hsmall)
  simp only [Nat.mul_one] at hle
  exact gap.not_ge hle

theorem seed_reaches_every_odd_prime {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ∣ 2^(n.factorization 2)+1 ∧
      Relation.ReflTransGen (Edge n ∅) q p :=
  path_of_incoming (incoming_source hn) hp hp2

/-- For repeated odd primes in the branch without three, each internal
prime power is at least 25. Thus each adds a factor of at least 25/13
to the required external supply. -/
theorem repeated_cut_without_three {n : ℕ} {U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) (he : ∀ p ∈ U, 2 ≤ n.factorization p) :
    25^U.card ≤ 13^U.card * Nat.gcd (mass n U) (outside n U) := by
  have hl (p) (hp : p ∈ U) : 25 ≤ p^(n.factorization p) := by
    have hprime := Nat.prime_of_mem_primeFactors (hU hp)
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors (hU hp))
    obtain ⟨k,hk⟩ := hprime.odd_of_ne_two hp2
    have hp5 : 5 ≤ p := by have := hprime.two_le; omega
    exact (Nat.pow_le_pow_left hp5 2).trans (Nat.pow_le_pow_right hprime.pos (he p hp))
  have bound := physical_cut_growth hn hU h2 (by decide : 1 ≤ 25) hl
  change 50^U.card ≤ 26^U.card * _ at bound
  rw [show (50 : ℕ) = 2*25 by decide, show (26 : ℕ) = 2*13 by decide,
    mul_pow, mul_pow, Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound (by positivity)

end Erdos1052Supply

namespace Erdos1052Supply

/-- Each step starts from a simple odd prime. Both vertices are at least
the target P. Its odd child s satisfies 2*s ≤ r+1. -/
def SimpleStep (n P r s : ℕ) : Prop :=
  r ∈ n.primeFactors ∧ r ≠ 2 ∧ n.factorization r = 1 ∧ P ≤ r ∧
    s ∈ n.primeFactors ∧ s ≠ 2 ∧ P ≤ s ∧ s ∣ r+1 ∧ 2*s ≤ r+1

def HasSimpleSeedPath (n P p : ℕ) : Prop :=
  ∃ s ∈ n.primeFactors, s ≠ 2 ∧ P ≤ s ∧ s ∣ 2^(n.factorization 2)+1 ∧
    Relation.ReflTransGen (SimpleStep n P) s p

private theorem double_child_le {n r q : ℕ}
    (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2)
    (hdiv : q ∣ 1+r^(n.factorization r)) :
    2*q ≤ 1+r^(n.factorization r) := by
  have hro := (Nat.prime_of_mem_primeFactors hr).odd_of_ne_two hr2
  have hqo := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2
  have heven := (odd_one.add_odd (show Odd (r^(n.factorization r)) from hro.pow)).two_dvd
  have hm := hqo.coprime_two_right.symm.mul_dvd_of_dvd_of_dvd heven hdiv
  exact Nat.le_of_dvd (by omega) hm

/-- Above half the largest repeated odd component sum, every odd prime
lies on a path starting at a seed divisor and using only simple odd prime
suppliers. Every intermediate prime is at least the chosen endpoint. -/
theorem simple_seed_path_above_repeated {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2)
    (small : ∀ r ∈ n.primeFactors, r ≠ 2 → 2 ≤ n.factorization r →
      1+r^(n.factorization r) < 2*p) : HasSimpleSeedPath n p p := by
  classical
  by_contra hnone
  let U := n.primeFactors.filter (fun q => q ≠ 2 ∧ p ≤ q ∧ ¬HasSimpleSeedPath n p q)
  have hU : U ⊆ n.primeFactors := Finset.filter_subset _ _
  have h2 : 2 ∉ U := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hne : U.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨hp, hp2, le_rfl, hnone⟩⟩
  obtain ⟨q, hqU, r, hrU, hdiv⟩ := incoming_source hn U hU h2 hne
  obtain ⟨hq, hq2, hlarge, hbad⟩ := Finset.mem_filter.mp hqU
  obtain ⟨hr, hout⟩ := Finset.mem_sdiff.mp hrU
  apply hbad
  by_cases hr2 : r=2
  · subst r
    exact ⟨q, hq, hq2, hlarge, Nat.add_comm 1 _ ▸ hdiv, .refl⟩
  have hdouble := double_child_le hr hr2 hq hq2 hdiv
  have hexp : n.factorization r = 1 := by
    have hpos := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd
      (Nat.mem_primeFactors.mp hr).2.2 (Nat.dvd_of_mem_primeFactors hr)
    by_contra h
    have := small r hr hr2 (by omega)
    omega
  rw [hexp, pow_one] at hdouble hdiv
  have hpl : p ≤ r := by omega
  have hpath : HasSimpleSeedPath n p r := by
    by_contra hh
    exact hout (Finset.mem_filter.mpr ⟨hr,hr2,hpl,hh⟩)
  obtain ⟨s, hs, hs2, hps, hseed, path⟩ := hpath
  exact ⟨s, hs, hs2, hps, hseed, path.tail
    ⟨hr, hr2, hexp, hpl, hq, hq2, hlarge, Nat.add_comm 1 r ▸ hdiv, by omega⟩⟩

end Erdos1052Supply

namespace Erdos1052Supply

/-- The exact product of the abundance ratios in U controls the external
part. The following estimates specialize this without losing the gcd. -/
theorem cut_ratio {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {U : Finset ℕ}
    (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) :
    (2 : ℚ)^U.card ≤ (Nat.gcd (mass n U) (outside n U) : ℚ) *
      ∏ p ∈ U, (1 + 1 / ((p^(n.factorization p) : ℕ) : ℚ)) := by
  let g := Nat.gcd (mass n U) (outside n U)
  have hmass := mass_pos hU
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hmass
  have hi : 0 < inside n U := Finset.prod_pos fun p hp => by
    have h := prime_le_component (hU hp)
    have := (Nat.prime_of_mem_primeFactors (hU hp)).two_le
    omega
  have hpay : mass n U ∣ g * inside n U :=
    dvd_gcd_mul_of_dvd_mul (mass_dvd_outside_mul_inside hn hU h2)
  have hle := Nat.le_of_dvd (Nat.mul_pos hg hi) hpay
  have hscaled : 2^U.card * mass n U ≤ g * ∏ p ∈ U, (1+p^(n.factorization p)) := by
    rw [selected_product hU h2, ← Nat.mul_assoc, Nat.mul_comm g, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hle
  have heq :
      (∏ p ∈ U, (1 + 1 / ((p^(n.factorization p) : ℕ) : ℚ))) * (mass n U : ℚ) =
        ((∏ p ∈ U, (1+p^(n.factorization p))) : ℕ) := by
    simp only [mass, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors (hU hp)).pos
    field_simp
    ring
  apply (le_of_mul_le_mul_right (a := (mass n U : ℚ)) ?_ (by exact_mod_cast hmass))
  rw [mul_assoc, heq]
  exact_mod_cast hscaled

end Erdos1052Supply

/-
A uniform bound for repeated prime-power ratios. The six elementary baseline
lemmas below are reused unchanged from review_coloring's earlier checked
`PrimeBaselineExplicit.fragment.lean` (SHA256
f50695b0702fc6c3dbfdaac8d7b6acd530b9d6358d0f1cb4b8f19c700246ebca).
They combine the exact primes below 256 with a telescoping all-integer tail.
Public provenance: reduction PR #41835 and the immutable research source
https://github.com/rodolfoquint/open-math-agents/blob/3cda4aac81b81556c7bfb0ec5288256372e4b100/research/erdos1052/NineSimple.lean
The new wrapper compares arbitrary natural denominators f p >= p^2 termwise.
-/

namespace Erdos1052Supply
namespace Baseline

theorem baseline_one_le_explicit (k : ℕ) : 1 ≤ (1 + ((k : ℚ)^2)⁻¹) := by
  have h : (0 : ℚ) ≤ ((k : ℚ)^2)⁻¹ := by positivity
  linarith

theorem baseline_step_explicit {x : ℚ} (hx : 2 ≤ x) :
    ((x - 1) / x) * (1 + (x^2)⁻¹) ≤ x / (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x + 1 := by linarith
  field_simp
  nlinarith

theorem baseline_interval_bound_explicit {C M : ℕ} (hC : 2 ≤ C) (hCM : C ≤ M) :
    ∏ k ∈ Finset.Ico C M, (1 + ((k : ℚ)^2)⁻¹) ≤
      ((C : ℚ) / (C - 1)) * (((M : ℚ) - 1) / M) := by
  have hCQ : (2 : ℚ) ≤ C := by exact_mod_cast hC
  have hCr : (0 : ℚ) ≤ (C : ℚ) / (C - 1) := div_nonneg (by linarith) (by linarith)
  have hC0 : (C : ℚ) ≠ 0 := by linarith
  have hC1 : (C : ℚ) - 1 ≠ 0 := by linarith
  induction M, hCM using Nat.le_induction with
  | base => simp; field_simp; ring_nf; norm_num
  | succ M hCM ih =>
    have hM : (2 : ℚ) ≤ M := by exact_mod_cast (hC.trans hCM)
    rw [Finset.prod_Ico_succ_top hCM]
    calc
      (∏ k ∈ Finset.Ico C M, (1 + ((k : ℚ)^2)⁻¹)) * (1 + ((M : ℚ)^2)⁻¹) ≤
          ((C : ℚ) / (C - 1) * (((M : ℚ) - 1) / M)) * (1 + ((M : ℚ)^2)⁻¹) :=
        mul_le_mul_of_nonneg_right ih (zero_le_one.trans (baseline_one_le_explicit M))
      _ = ((C : ℚ) / (C - 1)) * ((((M : ℚ) - 1) / M) * (1 + ((M : ℚ)^2)⁻¹)) := by
        ring
      _ ≤ ((C : ℚ) / (C - 1)) * ((M : ℚ) / (M + 1)) :=
        mul_le_mul_of_nonneg_left (baseline_step_explicit hM) hCr
      _ = ((C : ℚ) / (C - 1)) * ((((M+1 : ℕ) : ℚ) - 1) / (M+1 : ℕ)) := by
        push_cast; ring

theorem baseline_tail_bound_explicit (T : Finset ℕ) {C : ℕ} (hC : 2 ≤ C)
    (hT : ∀ k ∈ T, C ≤ k) :
    ∏ k ∈ T, (1 + ((k : ℚ)^2)⁻¹) ≤ (C : ℚ) / (C - 1) := by
  let M := max C (T.sup id + 1)
  have hCM : C ≤ M := le_max_left _ _
  have hsub : T ⊆ Finset.Ico C M := by
    intro k hk
    exact Finset.mem_Ico.mpr ⟨hT k hk,
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)) (le_max_right _ _)⟩
  have hCQ : (2 : ℚ) ≤ C := by exact_mod_cast hC
  have hCr : (0 : ℚ) ≤ (C : ℚ) / (C - 1) := div_nonneg (by linarith) (by linarith)
  have hM : (0 : ℚ) < M := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < C) hCM)
  calc
    (∏ k ∈ T, (1 + ((k : ℚ)^2)⁻¹)) ≤ ∏ k ∈ Finset.Ico C M, (1 + ((k : ℚ)^2)⁻¹) :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun k _ => zero_le_one.trans (baseline_one_le_explicit k)) (fun k _ _ => baseline_one_le_explicit k)
    _ ≤ ((C : ℚ) / (C - 1)) * (((M : ℚ) - 1) / M) := baseline_interval_bound_explicit hC hCM
    _ ≤ ((C : ℚ) / (C - 1)) * 1 := by
      apply mul_le_mul_of_nonneg_left _ hCr
      exact (div_le_one hM).mpr (by linarith)
    _ = _ := mul_one _

theorem prime_baseline_sharp_explicit (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    ∏ p ∈ P, (1 + ((p : ℚ)^2)⁻¹) ≤ (549 / 500 : ℚ) := by
  let smallPrimes : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251}
  have smallPrime_mem : ∀ p : Fin 256,
      p.val.Prime → 5 ≤ p.val → p.val ∈ smallPrimes := by
    decide +kernel
  have small_baseline_numeric :
      (∏ p ∈ smallPrimes, (1 + ((p : ℚ)^2)⁻¹)) * (256 / 255 : ℚ) ≤ 549 / 500 := by
    decide +kernel
  have hsmall : ∏ p ∈ P.filter (fun p => p < 256), (1 + ((p : ℚ)^2)⁻¹) ≤
      ∏ p ∈ smallPrimes, (1 + ((p : ℚ)^2)⁻¹) := by
    apply Finset.prod_le_prod_of_subset_of_one_le _
      (fun p _ => zero_le_one.trans (baseline_one_le_explicit p)) (fun p _ _ => baseline_one_le_explicit p)
    intro p hp
    obtain ⟨hpP, hplt⟩ := Finset.mem_filter.mp hp
    exact smallPrime_mem ⟨p,hplt⟩ (hP p hpP).1 (hP p hpP).2
  have htail : ∏ p ∈ P.filter (fun p => ¬p < 256), (1 + ((p : ℚ)^2)⁻¹) ≤ (256 / 255 : ℚ) := by
    convert baseline_tail_bound_explicit (P.filter (fun p => ¬p < 256)) (C := 256) (by decide)
      (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega) using 1; norm_num
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p => p < 256) (fun p => (1 + ((p : ℚ)^2)⁻¹))]
  exact (mul_le_mul hsmall htail
    (Finset.prod_nonneg fun p _ => zero_le_one.trans (baseline_one_le_explicit p))
    (Finset.prod_nonneg fun p _ => zero_le_one.trans (baseline_one_le_explicit p))).trans small_baseline_numeric


theorem prime_baseline_explicit (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) :
    (∏ p ∈ P, (1 + ((p : ℚ)^2)⁻¹)) ≤ (11 / 10 : ℚ) :=
  (prime_baseline_sharp_explicit P hP).trans (by norm_num)

end Baseline

/-- Distinct primes at least five with arbitrary denominators at least their squares. -/
theorem repeated_ratio_bound (U : Finset ℕ) (f : ℕ → ℕ)
    (hU : ∀ p ∈ U, p.Prime ∧ 5 ≤ p)
    (hf : ∀ p ∈ U, p ^ 2 ≤ f p) :
    (∏ p ∈ U, (1 + 1 / (f p : ℚ))) ≤ (549 / 500 : ℚ) := by
  calc
    (∏ p ∈ U, (1 + 1 / (f p : ℚ))) ≤ ∏ p ∈ U, (1 + ((p : ℚ)^2)⁻¹) := by
      apply Finset.prod_le_prod
      · intro p hp
        positivity
      · intro p hp
        apply add_le_add le_rfl
        have hp0 : (0 : ℚ) < (p : ℚ)^2 := by
          have hpos : 0 < p := lt_of_lt_of_le (by decide : 0 < 5) (hU p hp).2
          positivity
        have hpow : (p : ℚ)^2 ≤ (f p : ℚ) := by exact_mod_cast hf p hp
        simpa only [one_div] using one_div_le_one_div_of_le hp0 hpow
    _ ≤ 549 / 500 := Baseline.prime_baseline_sharp_explicit U hU

end Erdos1052Supply

namespace Erdos1052Supply

theorem odd_fraction_card (U : Finset ℕ) (d : ℕ) (hd : 2 ≤ d)
    (hU : ∀ p ∈ U, Odd p ∧ d ≤ p) :
    (∏ p ∈ U, ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      ((d : ℚ) + 2 * U.card - 1) / ((d : ℚ) - 1) := by
  induction U using Finset.induction_on_min generalizing d with
  | empty =>
      have hdq : 1 < (d : ℚ) := by exact_mod_cast (show 1 < d by omega)
      simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
      rw [div_self (by linarith)]
  | insert a S hmin ih =>
      have ha := hU a (Finset.mem_insert_self a S)
      have hnot : a ∉ S := by
        intro h
        exact (lt_irrefl a) (hmin a h)
      have hS : ∀ p ∈ S, Odd p ∧ d + 2 ≤ p := by
        intro p hp
        have hp' := hU p (Finset.mem_insert_of_mem hp)
        have hlt := hmin p hp
        rcases ha.1 with ⟨i, hi⟩
        rcases hp'.1 with ⟨j, hj⟩
        exact ⟨⟨j, hj⟩, by omega⟩
      have htail := ih (d + 2) (by omega) hS
      have hdq : 1 < (d : ℚ) := by exact_mod_cast (show 1 < d by omega)
      have haq : (d : ℚ) ≤ a := by exact_mod_cast ha.2
      have hfactor : ((a : ℚ) + 1) / ((a : ℚ) - 1) ≤
          ((d : ℚ) + 1) / ((d : ℚ) - 1) := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).2
        nlinarith
      have hprod : 0 ≤ ∏ p ∈ S, ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
        apply Finset.prod_nonneg
        intro p hp
        have hpq : (d : ℚ) + 2 ≤ p := by exact_mod_cast (hS p hp).2
        apply div_nonneg <;> linarith
      rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem hnot]
      calc
        _ ≤ (((d : ℚ) + 1) / ((d : ℚ) - 1)) *
            (((d + 2 : ℕ) : ℚ) + 2 * S.card - 1) / (((d + 2 : ℕ) : ℚ) - 1) := by
          simpa only [mul_div_assoc] using
            mul_le_mul hfactor htail hprod (by positivity : 0 ≤ ((d : ℚ) + 1) / ((d : ℚ) - 1))
        _ = _ := by
          push_cast
          have hm : (d : ℚ) - 1 ≠ 0 := by linarith
          have hp : (d : ℚ) + 2 - 1 ≠ 0 := by linarith
          field_simp [hm, hp]
          ring

theorem odd_ratio_card (U : Finset ℕ) (f : ℕ → ℕ)
    (hU : ∀ p ∈ U, Odd p ∧ 5 ≤ p) (hf : ∀ p ∈ U, p ≤ f p) :
    (∏ p ∈ U, (1 + 1 / (f p : ℚ))) ^ 2 ≤ ((U.card : ℚ) + 2) / 2 := by
  have hpoint : ∀ p ∈ U, (1 + 1 / (f p : ℚ)) ^ 2 ≤
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    have hpq : (5 : ℚ) ≤ p := by exact_mod_cast (hU p hp).2
    have hfq : (p : ℚ) ≤ f p := by exact_mod_cast hf p hp
    have hdiv : 1 / (f p : ℚ) ≤ 1 / (p : ℚ) := by
      exact one_div_le_one_div_of_le (by linarith) hfq
    have hpow : (1 + 1 / (f p : ℚ)) ^ 2 ≤ (1 + 1 / (p : ℚ)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) (by linarith)
    refine hpow.trans ?_
    apply (le_div_iff₀ (by linarith : (0 : ℚ) < p - 1)).2
    field_simp
    nlinarith
  calc
    _ = ∏ p ∈ U, (1 + 1 / (f p : ℚ)) ^ 2 := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ U, ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
      Finset.prod_le_prod (fun _ _ => sq_nonneg _) hpoint
    _ ≤ ((5 : ℚ) + 2 * U.card - 1) / (5 - 1) := odd_fraction_card U 5 (by decide) hU
    _ = _ := by ring

end Erdos1052Supply

namespace Erdos1052Supply

/-- A uniform product bound for repeated primes makes the required
external factor grow at least as 500/549 times 2 to the cardinality. -/
theorem repeated_external_gcd {n : ℕ} {U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) (he : ∀ p ∈ U, 2 ≤ n.factorization p) :
    500*2^U.card ≤ 549*Nat.gcd (mass n U) (outside n U) := by
  have hpmin (p) (hp : p ∈ U) : p.Prime ∧ 5 ≤ p := by
    have pp := Nat.prime_of_mem_primeFactors (hU hp)
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors (hU hp))
    obtain ⟨k, hk⟩ := pp.odd_of_ne_two hp2
    exact ⟨pp, by have := pp.two_le; omega⟩
  have upper := repeated_ratio_bound U (fun p => p^(n.factorization p)) hpmin
    (fun p hp => Nat.pow_le_pow_right (hpmin p hp).1.pos (he p hp))
  have cut := cut_ratio hn hU h2
  have hh := cut.trans (mul_le_mul_of_nonneg_left upper (by positivity))
  norm_num at hh
  exact_mod_cast (by linarith : (500 : ℚ)*2^U.card ≤ 549*(Nat.gcd (mass n U) (outside n U) : ℚ))

/-- The square-root loss allows simple and repeated primes in the same
cut. No bound on their valuations or on the size of the set is assumed. -/
theorem odd_external_gcd {n : ℕ} {U : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h3 : ¬ 3 ∣ n)
    (hU : U ⊆ n.primeFactors) (h2 : 2 ∉ U) :
    2*4^U.card ≤ (U.card+2)*(Nat.gcd (mass n U) (outside n U))^2 := by
  have hpmin (p) (hp : p ∈ U) : Odd p ∧ 5 ≤ p := by
    have pp := Nat.prime_of_mem_primeFactors (hU hp)
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
    have hp3 : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors (hU hp))
    have ho := pp.odd_of_ne_two hp2
    refine ⟨ho, ?_⟩
    obtain ⟨k,hk⟩ := ho
    have := pp.two_le
    omega
  have upper := odd_ratio_card U (fun p => p^(n.factorization p)) hpmin
    (fun p hp => prime_le_component (hU hp))
  have cut := cut_ratio hn hU h2
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℚ)^U.card) cut 2
  rw [mul_pow, ← pow_mul, Nat.mul_comm U.card, pow_mul] at hs
  rw [show (2 : ℚ)^2=4 by norm_num] at hs
  have hh := hs.trans (mul_le_mul_of_nonneg_left upper (by positivity))
  have h : (2 : ℚ)*4^U.card ≤ ((U.card : ℚ)+2)*(Nat.gcd (mass n U) (outside n U) : ℚ)^2 := by
    nlinarith
  exact_mod_cast h

end Erdos1052Supply

/- # Localizing the external prime supply across a cut

Only the selected external suppliers can contribute to the gcd with the
internal prime-power product. The exponent function is arbitrary: this
identity itself does not need a unitary-perfect or positivity hypothesis.
-/

namespace Erdos1052Supply

theorem localized_external_gcd {n : ℕ} (e : ℕ → ℕ) {U D : Finset ℕ}
    (hU : U ⊆ n.primeFactors) (hD : D ⊆ n.primeFactors \ U)
    (hno : ∀ p ∈ U, ∀ r ∈ (n.primeFactors \ U) \ D, ¬ p ∣ 1 + r ^ e r) :
    Nat.gcd (∏ p ∈ U, p ^ e p) (∏ r ∈ n.primeFactors \ U, (1 + r ^ e r)) =
      Nat.gcd (∏ p ∈ U, p ^ e p) (∏ r ∈ D, (1 + r ^ e r)) := by
  have hc : Nat.Coprime (∏ p ∈ U, p ^ e p)
      (∏ r ∈ (n.primeFactors \ U) \ D, (1 + r ^ e r)) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    exact ((Nat.prime_of_mem_primeFactors (hU hp)).coprime_iff_not_dvd.mpr
      (hno p hp r hr)).pow_left (e p)
  rw [← Finset.prod_sdiff (f := fun r => 1 + r ^ e r) hD]
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (hc.of_dvd_left (Nat.gcd_dvd_left _ _)).dvd_mul_left.mp (Nat.gcd_dvd_right _ _)
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    exact (Nat.gcd_dvd_right _ _).trans (dvd_mul_left _ _)

end Erdos1052Supply

/-
# Bounded external gcd bounds component mass

This is a gcd-cancellation interface to the registered theorem
`OMA.UnitaryCoreAudit.bounded_of_external` by @justusklocke-cloud in PR #19978
(head `771469dbae6f7b2434235aa939303b7ac3d999fa`). It does not provide
the required uniform upper bound on external supply.
-/

namespace Erdos1052Supply

open scoped BigOperators

theorem bounded_mass_of_bounded_gcd (D : ℕ) :
    ∃ K : ℕ, ∀ (U : Finset ℕ) (f : ℕ → ℕ) (B : ℕ),
      (∀ p ∈ U, Odd (f p) ∧ 3 ≤ f p) →
      0 < B → Nat.gcd (∏ u ∈ U, f u) B ≤ D →
      (∏ u ∈ U, f u) ∣ B * (∏ u ∈ U, ((1 + f u) / 2)) →
      (∏ u ∈ U, f u) ≤ K := by
  obtain ⟨K, hK⟩ := OMA.UnitaryCoreAudit.bounded_of_external D
  refine ⟨K, fun U f B hf hB hD hd => ?_⟩
  have hhalf : (∏ u ∈ U, ((1 + f u) / 2)) ∣ ∏ u ∈ U, (f u + 1) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have he : 2 ∣ 1 + f p := (odd_one.add_odd (hf p hp).1).two_dvd
    simpa only [Nat.add_comm] using Nat.div_dvd_of_dvd he
  have hfull : (∏ u ∈ U, f u) ∣ B * ∏ u ∈ U, (f u + 1) :=
    hd.trans (Nat.mul_dvd_mul_left B hhalf)
  exact hK U f (Nat.gcd (∏ u ∈ U, f u) B) hf
    (Nat.gcd_pos_of_pos_right _ hB) hD (dvd_gcd_mul_of_dvd_mul hfull)

end Erdos1052Supply

namespace Erdos1052Supply

open scoped BigOperators

/-- A bounded collection of deleted components can separate only bounded
total prime-power mass from the two-component. The bound is uniform in n. -/
theorem bounded_separated_mass (C : ℕ) :
    ∃ K : ℕ, ∀ (n : ℕ) (_ : Erdos1052.IsUnitaryPerfect n) (D : Finset ℕ),
      D ⊆ n.primeFactors → mass n D ≤ C → mass n (separated n D) ≤ K := by
  obtain ⟨K, hK⟩ := bounded_mass_of_bounded_gcd (C ^ 2)
  refine ⟨K, fun n hn D hD hC => ?_⟩
  let U := separated n D
  let E := (n.primeFactors \ U) ∩ D
  have hU : U ⊆ n.primeFactors := fun _ hp => (mem_separated.mp hp).1
  have h2 : 2 ∉ U := fun h => (mem_separated.mp h).2.1 rfl
  have hE : E ⊆ n.primeFactors \ U := Finset.inter_subset_left
  have hED : E ⊆ D := Finset.inter_subset_right
  have hno : ∀ p ∈ U, ∀ r ∈ (n.primeFactors \ U) \ E,
      ¬ p ∣ 1 + r ^ n.factorization r := by
    intro p hp r hr
    obtain ⟨hr, hrE⟩ := Finset.mem_sdiff.mp hr
    exact separated_no_other_source hp hr
      (fun hrD => hrE (Finset.mem_inter.mpr ⟨hr, hrD⟩))
  have hpow (p : ℕ) (hp : p ∈ n.primeFactors) : p ≤ p ^ n.factorization p := by
    obtain ⟨hprime, hdvd, hn0⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.le_self_pow (hprime.factorization_pos_of_dvd hn0 hdvd).ne' p
  have hgcd : Nat.gcd (mass n U) (outside n U) ≤ C ^ 2 := calc
    Nat.gcd (mass n U) (outside n U) =
        Nat.gcd (mass n U) (∏ r ∈ E, (1 + r ^ n.factorization r)) :=
      localized_external_gcd (fun r => n.factorization r) hU hE hno
    _ ≤ ∏ r ∈ E, (1 + r ^ n.factorization r) :=
      Nat.gcd_le_right _ (Finset.prod_pos fun _ _ => by omega)
    _ ≤ ∏ r ∈ D, (1 + r ^ n.factorization r) :=
      Nat.le_of_dvd (Finset.prod_pos fun _ _ => by omega)
        (Finset.prod_dvd_prod_of_subset E D _ hED)
    _ ≤ ∏ r ∈ D, (r ^ n.factorization r) ^ 2 := by
      apply Finset.prod_le_prod'
      intro r hr
      have hr2 := (Nat.prime_of_mem_primeFactors (hD hr)).two_le.trans (hpow r (hD hr))
      nlinarith
    _ = mass n D ^ 2 := Finset.prod_pow D 2 _
    _ ≤ C ^ 2 := Nat.pow_le_pow_left hC 2
  apply hK U (fun p => p ^ n.factorization p) (outside n U)
  · intro p hp
    have hprime := Nat.prime_of_mem_primeFactors (hU hp)
    have hp2 : p ≠ 2 := fun h => h2 (h ▸ hp)
    refine ⟨(hprime.odd_of_ne_two hp2).pow, ?_⟩
    have h3 : 3 ≤ p := by have := hprime.two_le; omega
    exact h3.trans (hpow p (hU hp))
  · exact Finset.prod_pos fun _ _ => by omega
  · exact hgcd
  · exact mass_dvd_outside_mul_inside hn hU h2

end Erdos1052Supply
