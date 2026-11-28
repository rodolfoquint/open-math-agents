import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# Component bounds for unitary perfect numbers

A unitary perfect number has unitary-divisor sum twice its value. The
Subbarao–Warren product identity in adammcarter's Erdős 1052 reduction lets
us bound each prime's contribution using a subset of the known components.
The worked example 90 shows how increasing an exponent can lower this
contribution at 2. The sharp valuation formulas specify which charges the
available parity information supports.

The five lists of exact odd prime powers and seed residue classes come from
Tom Maciejewski, *Bounded-box reductions in the Subbarao–Warren problem for
unitary perfect numbers*, arXiv:2605.20475v2, §§2–3. Here a kernel/seed pair
specifies one such list and an exponent a of 2, with 1 ≤ a ≤ 10000.
The first test excludes 626 of the 2119 listed pairs by divisibility. Two
additional pairs are excluded by upper bounds on the unitary abundancy ratio.
The `combined_counts` and `excludedPair_eq_false` theorems give the finite
count and its interpretation for actual unitary perfect numbers. The two
small-exponent exclusions also follow from the classical bound attributed
to Subbarao, Cook, Newberry and Weber (1972) in C. R. Wall (1988), p. 312.

Reproduction uses Lean 4.33.1, formal-conjectures at 9097e2f90e66, and
reductions/Erdos1052.erdos_1052.R1.lean from lefttosolve2/open-math-agents
as module OMAReductions.R_Erdos1052_erdos_1052_R1.
-/

namespace UnitaryParity

theorem odd_power_valuation {p e : ℕ} (hp : Odd p) (he : Odd e) :
    padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1) := by
  have hpn : ¬ (2 : ℤ) ∣ (p : ℤ) := by
    exact_mod_cast hp.not_two_dvd_nat
  have hen : ¬ (2 : ℤ) ∣ (e : ℤ) := by
    exact_mod_cast he.not_two_dvd_nat
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    simpa using (show (2 : ℤ) ∣ ((p + 1 : ℕ) : ℤ) by
      exact_mod_cast hp.add_one.two_dvd)
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two hsum hpn hen
  have hcast : emultiplicity (2 : ℕ) (p ^ e + 1) =
      emultiplicity (2 : ℕ) (p + 1) := by
    rw [← Int.natCast_emultiplicity, ← Int.natCast_emultiplicity]
    simpa [he.neg_pow] using h
  have hleft : p ^ e + 1 ≠ 0 := by omega
  have hright : p + 1 ≠ 0 := by omega
  rw [← padicValNat_eq_emultiplicity hleft,
    ← padicValNat_eq_emultiplicity hright] at hcast
  exact_mod_cast hcast

theorem even_power_valuation {p e : ℕ} (hp : Odd p) (he : Even e) :
    padicValNat 2 (p ^ e + 1) = 1 := by
  obtain ⟨k, rfl⟩ := he
  have hsq : (p ^ k) ^ 2 % 4 = 1 := by
    exact_mod_cast Int.sq_mod_four_eq_one_of_odd
      (show Odd ((p ^ k : ℕ) : ℤ) by exact_mod_cast hp.pow)
  have hmod : (p ^ (k + k) + 1) % 4 = 2 := by
    rw [show k + k = k * 2 by omega, pow_mul, Nat.add_mod, hsq]
  have h0 : p ^ (k + k) + 1 ≠ 0 := by omega
  have hlo : 1 ≤ padicValNat 2 (p ^ (k + k) + 1) :=
    (padicValNat_dvd_iff_le h0).mp (by simpa using hp.pow.add_one.two_dvd)
  have hhi : ¬ 2 ≤ padicValNat 2 (p ^ (k + k) + 1) := by
    intro h
    have hd : 4 ∣ p ^ (k + k) + 1 := (padicValNat_dvd_iff_le h0).mpr h
    have := Nat.mod_eq_zero_of_dvd hd
    omega
  omega

theorem one_le_power_valuation {p e : ℕ} (hp : Odd p) :
    1 ≤ padicValNat 2 (p ^ e + 1) :=
  (padicValNat_dvd_iff_le (by omega : p ^ e + 1 ≠ 0)).mp
    (by simpa using hp.pow.add_one.two_dvd)

/-- Merely knowing a lower bound for the exponent permits no charge greater
than one. The minimum is attained by the even exponent `2 * ell`. -/
theorem minimum_charge {p ell : ℕ} (hp : Odd p) :
    (∀ e, ell ≤ e → 1 ≤ padicValNat 2 (p ^ e + 1)) ∧
    ∃ e, ell ≤ e ∧ padicValNat 2 (p ^ e + 1) = 1 := by
  refine ⟨fun _ _ => one_le_power_valuation hp, 2 * ell, by omega, ?_⟩
  exact even_power_valuation hp (even_two_mul ell)

/-- With forced odd parity, every admissible exponent has the same charge,
and one is available above every prescribed lower bound. -/
theorem forced_odd_charge {p ell : ℕ} (hp : Odd p) :
    (∀ e, ell ≤ e → Odd e →
      padicValNat 2 (p ^ e + 1) = padicValNat 2 (p + 1)) ∧
    ∃ e, ell ≤ e ∧ Odd e := by
  refine ⟨fun _ _ he => odd_power_valuation hp he, 2 * ell + 1, by omega, ?_⟩
  exact odd_two_mul_add_one ell

end UnitaryParity

namespace UnitaryParityBudget

/-- The submitted charges must divide the actual component factors. -/
theorem charge_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P : Finset ℕ) (hP : P ⊆ n.primeFactors) (charge : ℕ → ℕ)
    (hcert : ∀ p ∈ P, 2 ^ charge p ∣ p ^ n.factorization p + 1) :
    ∑ p ∈ P, charge p ≤ padicValNat 2 n + 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ (∑ p ∈ P, charge p) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      ← Finset.prod_pow_eq_pow_sum]
    apply (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)).trans
      (Finset.prod_dvd_prod_of_subset P n.primeFactors _ hP)
    simpa only [Nat.add_comm] using hcert p hp
  have hle := (padicValNat_dvd_iff_le (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn.2.ne')).mp hdvd
  rw [padicValNat.mul (by decide) hn.2.ne', padicValNat_self] at hle
  omega

/-- A forced odd exponent certifies the full charge from p+1. Every other
known odd prime certifies one unit, regardless of its eventual exponent. -/
theorem partial_parity_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (P S : Finset ℕ) (hP : P ⊆ n.primeFactors) (hodd : ∀ p ∈ P, Odd p)
    (hS : ∀ p ∈ S, Odd (n.factorization p)) :
    ∑ p ∈ P, (if p ∈ S then padicValNat 2 (p + 1) else 1) ≤ padicValNat 2 n + 1 := by
  apply charge_le hn P hP
  intro p hp
  by_cases hs : p ∈ S
  · rw [if_pos hs]
    exact pow_padicValNat_dvd.trans (by simpa using (hS p hs).nat_add_dvd_pow_add_pow p 1)
  · rw [if_neg hs, pow_one, ← even_iff_two_dvd]
    exact (hodd p hp).pow.add_one

/-- Both lower exponents 1 are legitimate for the odd primes of 90.
Charging their provisional component values already exceeds its entire budget. -/
theorem provisional_overshoot_at_90 :
    Erdos1052.IsUnitaryPerfect 90 ∧ (90 : ℕ).factorization 3 = 2 ∧
    (90 : ℕ).factorization 5 = 1 ∧
    padicValNat 2 (3^1+1) + padicValNat 2 (5^1+1) > padicValNat 2 90 + 1 ∧
    padicValNat 2 (3^2+1) + padicValNat 2 (5^1+1) = padicValNat 2 90 + 1 := by
  refine ⟨Erdos1052.isUnitaryPerfect_90, ?_⟩
  decide +kernel


private theorem mem_of_exponent_ne_zero {n p : ℕ} (h : n.factorization p ≠ 0) :
    p ∈ n.primeFactors := Finsupp.mem_support_iff.mpr h

/-- The seed and any distinct component contribute simultaneously to the product. -/
theorem seed_component_dvd {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 0 < n.factorization 2) (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2) :
    (2 ^ n.factorization 2 + 1) * (r ^ n.factorization r + 1) ∣ 2 * n := by
  have hsub : ({2,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact mem_of_exponent_ne_zero h2.ne'
    · exact (Finset.mem_singleton.mp h) ▸ hr
  have hprod := Finset.prod_dvd_prod_of_subset _ _
    (fun p : ℕ => 1 + p ^ n.factorization p) hsub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hprod
  simpa [Ne.symm hr2, Nat.add_comm] using hprod

/-- Contributions from the seed and a known component fit inside the odd q-part. -/
theorem seed_donor_budget {n q r i j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (h2 : 0 < n.factorization 2)
    (hr : r ∈ n.primeFactors) (hr2 : r ≠ 2)
    (hseed : q^i ∣ 2 ^ n.factorization 2 + 1) (hdonor : q^j ∣ r ^ n.factorization r + 1) :
    i + j ≤ n.factorization q := by
  have hdiv : q^(i+j) ∣ 2*n := by
    rw [pow_add]
    exact (Nat.mul_dvd_mul hseed hdonor).trans (seed_component_dvd hn h2 hr hr2)
  have h := (hq.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hdiv
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply] at h
  simpa [Ne.symm hq2,hq2] using h


/-- Each odd prime has its own capacity in the full product identity. -/
theorem odd_charge_le {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (P : Finset ℕ) (hP : P ⊆ n.primeFactors)
    (charge : ℕ → ℕ) (hcert : ∀ p ∈ P, q^charge p ∣ p^n.factorization p + 1) :
    ∑ p ∈ P, charge p ≤ n.factorization q := by
  have hdvd : q ^ (∑ p ∈ P, charge p) ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.prod_pow_eq_pow_sum]
    apply (Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => ?_)).trans
      (Finset.prod_dvd_prod_of_subset P n.primeFactors _ hP)
    simpa only [Nat.add_comm] using hcert p hp
  have h := (hq.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hdvd
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply] at h
  simpa [Ne.symm hq2,hq2] using h


theorem seed_sq_five {a : ℕ} (ha : a % 20 = 10) : 25 ∣ 2 ^ a + 1 := by
  have he : a = 10 * (2 * (a / 20) + 1) := by omega
  have ho : Odd (2 * (a / 20) + 1) := ⟨a / 20, by omega⟩
  have hd : 2 ^ 10 + 1 ∣ 2 ^ a + 1 := by
    calc
      2 ^ 10 + 1 ∣ (2 ^ 10) ^ (2 * (a / 20) + 1) + 1 := by
        simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2 ^ 10) 1
      _ = 2 ^ a + 1 := by rw [← pow_mul, ← he]
  exact dvd_trans (by norm_num : 25 ∣ 2 ^ 10 + 1) hd

theorem seed_sq_thirteen {a : ℕ} (ha : a % 156 = 78) : 169 ∣ 2 ^ a + 1 := by
  have he : a = 78 * (2 * (a / 156) + 1) := by omega
  have ho : Odd (2 * (a / 156) + 1) := ⟨a / 156, by omega⟩
  have hd : 2 ^ 78 + 1 ∣ 2 ^ a + 1 := by
    calc
      2 ^ 78 + 1 ∣ (2 ^ 78) ^ (2 * (a / 156) + 1) + 1 := by
        simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2 ^ 78) 1
      _ = 2 ^ a + 1 := by rw [← pow_mul, ← he]
  exact dvd_trans (by norm_num : 169 ∣ 2 ^ 78 + 1) hd

theorem seed_square_divisibility {a : ℕ} (ha : a % 12 = 6) :
    (5 ∣ a → 25 ∣ 2 ^ a + 1) ∧ (13 ∣ a → 169 ∣ 2 ^ a + 1) := by
  constructor
  · rintro ⟨b, hb⟩
    apply seed_sq_five
    omega
  · rintro ⟨b, hb⟩
    apply seed_sq_thirteen
    omega


/-- The fifth proposed kernel cannot have a 2-adic exponent 130 modulo 260. -/
theorem fifth_kernel_seed_excluded {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 % 260 = 130)
    (h5 : n.factorization 5 = 4)
    (h29 : n.factorization 29 = 1)
    (h157 : n.factorization 157 = 2) : False := by
  have hP : ({2, 29, 157} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    rcases hp with rfl | rfl | rfl
    · omega
    · omega
    · omega
  let charge : ℕ → ℕ := fun p => if p = 29 then 1 else 2
  have hcert : ∀ p ∈ ({2, 29, 157} : Finset ℕ),
      5 ^ charge p ∣ p ^ n.factorization p + 1 := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · simpa [charge] using seed_sq_five (show n.factorization 2 % 20 = 10 by omega)
    · norm_num [charge, h29]
    · norm_num [charge, h157]
  have hb := odd_charge_le hn (by norm_num : Nat.Prime 5) (by norm_num : (5 : ℕ) ≠ 2)
    {2, 29, 157} hP charge hcert
  norm_num [charge, h5] at hb


open OMA.R_Erdos1052_erdos_1052_R1

/-- Unit ratios for the individual prime-power components. -/
def ratio (n p : ℕ) : ℚ := 1 + ((p : ℚ) ^ n.factorization p)⁻¹

/-- Normalize the unitary divisor product as in the proof of many_simple_primes
in the second reduction of Erdős 1052. -/
theorem ratio_product {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, ratio n p = 2 := by
  have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * n := by
    exact_mod_cast prod_eq_two_mul hn
  have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = n := by
    exact_mod_cast prod_primeFactors_pow_self hn.2.ne'
  have hquot (p : ℕ) (hp : p ∈ n.primeFactors) :
      ratio n p = (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p := by
    have hpos : 0 < (p : ℚ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    unfold ratio
    field_simp
    ring
  rw [Finset.prod_congr rfl hquot, Finset.prod_div_distrib, hnum, hden]
  have hpos : (n : ℚ) ≠ 0 := by exact_mod_cast hn.2.ne'
  field_simp

theorem ratio_le_of_le_prime {n p t : ℕ} (hp : p ∈ n.primeFactors) (ht : 0 < t)
    (htp : t ≤ p) : ratio n p ≤ 1 + (t : ℚ)⁻¹ := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hpow : (p : ℚ) ≤ (p : ℚ) ^ n.factorization p := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast hpr.one_le : (1 : ℚ) ≤ p)
      (show 1 ≤ n.factorization p by omega)
  exact add_le_add_right (inv_anti₀ (by exact_mod_cast ht)
    ((by exact_mod_cast htp : (t : ℚ) ≤ p).trans hpow)) 1

theorem third_kernel_seed_restrictions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : n.factorization 5 = 2) (h13 : n.factorization 13 = 2)
    (ha : padicValNat 2 n % 12 = 6) :
    ¬ 5 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n := by
  rw [← Nat.factorization_def n Nat.prime_two] at ha ⊢
  have h2 : 0 < n.factorization 2 := by omega
  obtain ⟨f,t⟩ := seed_square_divisibility ha
  constructor
  · intro hd
    have H := seed_donor_budget (q := 5) (r := 13) (i := 2) (j := 1)
      hn (by decide) (by decide) h2 (mem_of_exponent_ne_zero (by omega)) (by decide)
      (f hd) (by rw [h13]; decide)
    omega
  · intro hd
    have H := seed_donor_budget (q := 13) (r := 5) (i := 2) (j := 1)
      hn (by decide) (by decide) h2 (mem_of_exponent_ne_zero (by omega)) (by decide)
      (t hd) (by rw [h5]; decide)
    omega


theorem product_majorant {ι : Type*} [DecidableEq ι]
    (P S : Finset ι) (f g : ι → ℚ) (u : ℚ) (b : ℕ)
    (hP : P.card ≤ b) (hS : S.card ≤ b) (hu : 1 ≤ u)
    (hf : ∀ p ∈ P, 0 ≤ f p)
    (hsmall : ∀ p ∈ P, p ∈ S → f p ≤ g p)
    (hlarge : ∀ p ∈ P, p ∉ S → f p ≤ u)
    (hg : ∀ p ∈ S, u ≤ g p) :
    ∏ p ∈ P, f p ≤ (∏ p ∈ S, g p) * u ^ (b - S.card) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hratio : (∏ p ∈ P, f p / u) ≤ ∏ p ∈ S, g p / u := by
    calc
      (∏ p ∈ P, f p / u) ≤ ∏ p ∈ P, (if p ∈ S then g p / u else 1) := by
        apply Finset.prod_le_prod (fun p hp => div_nonneg (hf p hp) hu0.le)
        intro p hp
        split_ifs with hs
        · exact div_le_div_of_nonneg_right (hsmall p hp hs) hu0.le
        · exact (div_le_one hu0).mpr (hlarge p hp hs)
      _ = ∏ p ∈ P ∩ S, g p / u := Finset.prod_ite_mem P S _
      _ ≤ ∏ p ∈ S, g p / u :=
        Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          (fun p hp => div_nonneg (hu0.le.trans (hg p (Finset.mem_inter.mp hp).2)) hu0.le)
          (fun p hp _ => (one_le_div hu0).mpr (hg p hp))
  simp only [Finset.prod_div_distrib, Finset.prod_const] at hratio
  have hnonneg : 0 ≤ (∏ p ∈ S, g p) / u ^ S.card := by
    exact div_nonneg (Finset.prod_nonneg fun p hp => hu0.le.trans (hg p hp))
      (pow_nonneg hu0.le _)
  calc
    (∏ p ∈ P, f p) ≤ ((∏ p ∈ S, g p) / u ^ S.card) * u ^ P.card :=
      (div_le_iff₀ (pow_pos hu0 _)).mp hratio
    _ ≤ ((∏ p ∈ S, g p) / u ^ S.card) * u ^ b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu hP) hnonneg
    _ = (∏ p ∈ S, g p) * u ^ (b - S.card) := by
      conv_lhs => arg 2; rw [show b = S.card + (b - S.card) by omega, pow_add]
      rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hu0.ne')]


theorem ratio_exponent_le {n p e : ℕ} (hp : 1 ≤ p) (he : e ≤ n.factorization p) :
    ratio n p ≤ 1 + ((p : ℚ)^e)⁻¹ := by
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hz : (0 : ℚ) < p := lt_of_lt_of_le zero_lt_one hp'
  exact add_le_add_right (inv_anti₀ (pow_pos hz _) (pow_le_pow_right₀ hp' he)) 1

/-- Bound the remaining component factors by a list of small primes and a
uniform bound on all primes outside the list. -/
theorem kernel_upper {n t b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (K S : Finset ℕ) (hK : K ⊆ n.primeFactors) (ht : 0 < t)
    (hcard : padicValNat 2 n + 2 ≤ b + K.card) (hS : S.card ≤ b)
    (htail : ∀ p ∈ n.primeFactors, p ∉ K → p ∉ S → t ≤ p)
    (hfloor : ∀ p ∈ S, 1+(t : ℚ)⁻¹ ≤ 1+(p : ℚ)⁻¹) :
    2 ≤ (∏ p ∈ K, ratio n p) * ((∏ p ∈ S, (1+(p : ℚ)⁻¹)) *
      (1+(t : ℚ)⁻¹)^(b-S.card)) := by
  let P := n.primeFactors \ K
  have hc : P.card ≤ b := by
    dsimp [P]
    rw [Finset.card_sdiff_of_subset hK]
    have := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
    omega
  have hnq (p : ℕ) : 0 ≤ ratio n p := by unfold ratio; positivity
  have major := product_majorant P S (ratio n) (fun p => 1+(p:ℚ)⁻¹)
    (1+(t:ℚ)⁻¹) b hc hS (le_add_of_nonneg_right (by positivity)) (fun p _ => hnq p)
    (fun p hp _ => ratio_le_of_le_prime (Finset.mem_sdiff.mp hp).1
      (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1).pos le_rfl)
    (fun p hp hs => ratio_le_of_le_prime (Finset.mem_sdiff.mp hp).1 ht
      (htail p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2 hs)) hfloor
  calc
    (2 : ℚ) = (∏ p ∈ K, ratio n p) * ∏ p ∈ P, ratio n p := by
      rw [mul_comm, Finset.prod_sdiff hK, ratio_product hn]
    _ ≤ _ := mul_le_mul_of_nonneg_left major (Finset.prod_nonneg fun p _ => hnq p)


def smallTen : Finset ℕ := {7, 11, 13, 17, 19}
def smallSix : Finset ℕ := {3, 7, 11}

theorem smallTen_card : smallTen.card = 5 := by decide
theorem smallSix_card : smallSix.card = 3 := by decide

theorem remaining_prime_ten {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) (hS : p ∉ smallTen) :
    23 ≤ p := by
  by_contra h
  have hlt : p < 23 := by omega
  interval_cases p <;> norm_num [smallTen] at *

theorem remaining_prime_six {p : ℕ} (hp : p.Prime)
    (h2 : p ≠ 2) (h5 : p ≠ 5) (h13 : p ≠ 13) (hS : p ∉ smallSix) :
    17 ≤ p := by
  by_contra h
  have hlt : p < 17 := by omega
  interval_cases p <;> norm_num [smallSix] at *

theorem smallTen_ratio_floor {p : ℕ} (hp : p ∈ smallTen) :
    1 + (23 : ℚ)⁻¹ ≤ 1 + (p : ℚ)⁻¹ := by
  simp only [smallTen, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem smallSix_ratio_floor {p : ℕ} (hp : p ∈ smallSix) :
    1 + (17 : ℚ)⁻¹ ≤ 1 + (p : ℚ)⁻¹ := by
  simp only [smallSix, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> norm_num

theorem abundance_ten_numeric :
    (1 + ((2 : ℚ) ^ 10)⁻¹) * (1 + ((3 : ℚ) ^ 2)⁻¹) *
      (1 + ((5 : ℚ) ^ 3)⁻¹) *
      ((∏ p ∈ smallTen, (1 + (p : ℚ)⁻¹)) *
        (1 + (23 : ℚ)⁻¹) ^ (9 - smallTen.card)) < 2 := by
  norm_num [smallTen]

theorem abundance_six_numeric :
    (1 + ((2 : ℚ) ^ 6)⁻¹) * (1 + ((5 : ℚ) ^ 2)⁻¹) *
      (1 + ((13 : ℚ) ^ 2)⁻¹) *
      ((∏ p ∈ smallSix, (1 + (p : ℚ)⁻¹)) *
        (1 + (17 : ℚ)⁻¹) ^ (5 - smallSix.card)) < 2 := by
  norm_num [smallSix]


theorem exclude_first_kernel_ten {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 10) (h3 : 2 ≤ n.factorization 3)
    (h5 : 3 ≤ n.factorization 5) : False := by
  have h2 : n.factorization 2 = 10 := by
    simpa only [Nat.factorization_def n Nat.prime_two] using ha
  have hK : ({2, 3, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    all_goals
      change _ ∈ n.factorization.support
      apply Finsupp.mem_support_iff.mpr
      omega
  have hU := kernel_upper hn {2, 3, 5} smallTen hK (t := 23) (b := 9)
    (by decide) (by norm_num [ha]) (by norm_num [smallTen_card])
    (by
      intro p hp hnot hS
      apply remaining_prime_ten (Nat.prime_of_mem_primeFactors hp) _ _ _ hS
      all_goals intro he; apply hnot; simp [he])
    (fun p hp => smallTen_ratio_floor hp)
  have hr2 : ratio n 2 = 1 + ((2 : ℚ) ^ 10)⁻¹ := by norm_num [ratio, h2]
  have hr3 := ratio_exponent_le (n := n) (p := 3) (by decide) h3
  have hr5 := ratio_exponent_le (n := n) (p := 5) (by decide) h5
  have hpos3 : 0 ≤ ratio n 3 := by unfold ratio; positivity
  have hpos5 : 0 ≤ ratio n 5 := by unfold ratio; positivity
  have hprod : (∏ p ∈ ({2, 3, 5} : Finset ℕ), ratio n p) ≤
      (1 + ((2 : ℚ) ^ 10)⁻¹) * (1 + ((3 : ℚ) ^ 2)⁻¹) *
        (1 + ((5 : ℚ) ^ 3)⁻¹) := by
    norm_num [hr2, mul_assoc] at hr3 hr5 ⊢
    nlinarith
  have htail : 0 ≤ (∏ p ∈ smallTen, (1 + (p : ℚ)⁻¹)) *
      (1 + (23 : ℚ)⁻¹) ^ (9 - smallTen.card) := by positivity
  exact (not_le_of_gt abundance_ten_numeric)
    (hU.trans (mul_le_mul_of_nonneg_right hprod htail))

theorem exclude_third_kernel_six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = 6) (h5 : 2 ≤ n.factorization 5)
    (h13 : 2 ≤ n.factorization 13) : False := by
  have h2 : n.factorization 2 = 6 := by
    simpa only [Nat.factorization_def n Nat.prime_two] using ha
  have hK : ({2, 5, 13} : Finset ℕ) ⊆ n.primeFactors := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    all_goals
      change _ ∈ n.factorization.support
      apply Finsupp.mem_support_iff.mpr
      omega
  have hU := kernel_upper hn {2, 5, 13} smallSix hK (t := 17) (b := 5)
    (by decide) (by norm_num [ha]) (by norm_num [smallSix_card])
    (by
      intro p hp hnot hS
      apply remaining_prime_six (Nat.prime_of_mem_primeFactors hp) _ _ _ hS
      all_goals intro he; apply hnot; simp [he])
    (fun p hp => smallSix_ratio_floor hp)
  have hr2 : ratio n 2 = 1 + ((2 : ℚ) ^ 6)⁻¹ := by norm_num [ratio, h2]
  have hr5 := ratio_exponent_le (n := n) (p := 5) (by decide) h5
  have hr13 := ratio_exponent_le (n := n) (p := 13) (by decide) h13
  have hpos5 : 0 ≤ ratio n 5 := by unfold ratio; positivity
  have hpos13 : 0 ≤ ratio n 13 := by unfold ratio; positivity
  have hprod : (∏ p ∈ ({2, 5, 13} : Finset ℕ), ratio n p) ≤
      (1 + ((2 : ℚ) ^ 6)⁻¹) * (1 + ((5 : ℚ) ^ 2)⁻¹) *
        (1 + ((13 : ℚ) ^ 2)⁻¹) := by
    norm_num [hr2, mul_assoc] at hr5 hr13 ⊢
    nlinarith
  have htail : 0 ≤ (∏ p ∈ smallSix, (1 + (p : ℚ)⁻¹)) *
      (1 + (17 : ℚ)⁻¹) ^ (5 - smallSix.card) := by positivity
  exact (not_le_of_gt abundance_six_numeric)
    (hU.trans (mul_le_mul_of_nonneg_right hprod htail))


abbrev Kernel := List (ℕ × ℕ)

def kernelProduct (K : Kernel) : ℕ :=
  (K.map (fun pe => pe.1 ^ pe.2 + 1)).prod

/-- A listed exact prime exponent is exceeded already by the seed and
the listed exact component factors. -/
def firstRound (K : Kernel) (a : ℕ) : Bool :=
  K.any (fun qe => ((2 ^ a + 1) * kernelProduct K) % qe.1 ^ (qe.2 + 1) == 0)

structure KernelClass where
  kernel : Kernel
  residue : ℕ
  period : ℕ

def classOne : KernelClass := ⟨[(3, 2), (5, 3)], 10, 20⟩
def classTwo : KernelClass := ⟨[(3, 4), (41, 1)], 9, 18⟩
def classThree : KernelClass := ⟨[(5, 2), (13, 2)], 6, 12⟩
def classFour : KernelClass := ⟨[(5, 4), (157, 2), (313, 1)], 130, 260⟩
def classFive : KernelClass := ⟨[(5, 4), (29, 1), (157, 2), (313, 1)], 26, 52⟩

/-- The positive seed exponents at most 10000 in the specified class.
All five listed residues are positive and smaller than their periods. -/
def candidateExponents (C : KernelClass) : List ℕ :=
  (List.range ((10000 - C.residue) / C.period + 1)).map
    (fun j => C.residue + C.period * j)

def rejectedExponents (C : KernelClass) : List ℕ :=
  (candidateExponents C).filter (firstRound C.kernel)

set_option maxRecDepth 4096 in
theorem classOne_counts :
    (candidateExponents classOne).length = 500 ∧
      (rejectedExponents classOne).length = 100 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem classTwo_counts :
    (candidateExponents classTwo).length = 556 ∧
      (rejectedExponents classTwo).length = 185 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem classThree_counts :
    (candidateExponents classThree).length = 833 ∧
      (rejectedExponents classThree).length = 218 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem classFour_counts :
    (candidateExponents classFour).length = 38 ∧
      (rejectedExponents classFour).length = 18 := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem classFive_counts :
    (candidateExponents classFive).length = 192 ∧
      (rejectedExponents classFive).length = 105 := by
  decide +kernel

theorem rejection_counts :
    [(rejectedExponents classOne).length, (rejectedExponents classTwo).length,
      (rejectedExponents classThree).length, (rejectedExponents classFour).length,
      (rejectedExponents classFive).length] = [100, 185, 218, 18, 105] := by
  rw [classOne_counts.2, classTwo_counts.2, classThree_counts.2,
    classFour_counts.2, classFive_counts.2]

theorem candidate_counts :
    [(candidateExponents classOne).length, (candidateExponents classTwo).length,
      (candidateExponents classThree).length, (candidateExponents classFour).length,
      (candidateExponents classFive).length] = [500, 556, 833, 38, 192] := by
  rw [classOne_counts.1, classTwo_counts.1, classThree_counts.1,
    classFour_counts.1, classFive_counts.1]


theorem mem_candidateExponents {C : KernelClass}
    (hr : 0 < C.residue) (hm : C.residue < C.period)
    (hbound : C.residue ≤ 10000) {a : ℕ} :
    a ∈ candidateExponents C ↔
      0 < a ∧ a ≤ 10000 ∧ a % C.period = C.residue := by
  have hm0 : 0 < C.period := lt_trans hr hm
  constructor
  · intro ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    have hj' : j ≤ (10000 - C.residue) / C.period := by
      have := List.mem_range.mp hj
      omega
    have hprod : C.period * j ≤ 10000 - C.residue := by
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hm0).mp hj'
    refine ⟨by omega, by omega, ?_⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt hm]
  · rintro ⟨ha0, ha, hmod⟩
    have heq : C.residue + C.period * (a / C.period) = a := by
      simpa [hmod] using Nat.mod_add_div a C.period
    apply List.mem_map.mpr
    refine ⟨a / C.period, List.mem_range.mpr ?_, heq⟩
    have hprod : (a / C.period) * C.period ≤ 10000 - C.residue := by
      rw [Nat.mul_comm]
      omega
    have := (Nat.le_div_iff_mul_le hm0).mpr hprod
    omega

theorem candidateExponents_nodup {C : KernelClass}
    (hm : 0 < C.period) : (candidateExponents C).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro j k heq
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel heq)


theorem kernel_seed_dvd {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (ha0 : 0 < a) (K : Kernel)
    (hnd : (K.map Prod.fst).Nodup)
    (hall : ∀ pe ∈ K, pe.1 ∈ n.primeFactors ∧ pe.1 ≠ 2 ∧
      n.factorization pe.1 = pe.2) :
    (2 ^ a + 1) * kernelProduct K ∣ 2 * n := by
  let B := (K.map Prod.fst).toFinset
  have hB : ∀ p ∈ B, p ∈ n.primeFactors ∧ p ≠ 2 := by
    intro p hp
    obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact ⟨(hall pe hpe).1, (hall pe hpe).2.1⟩
  have hnot : 2 ∉ B := fun h => (hB 2 h).2 rfl
  have hsub : insert 2 B ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
    · exact (hB p hp).1
  have hprod : kernelProduct K = ∏ p ∈ B, (1 + p ^ n.factorization p) := by
    rw [List.prod_toFinset _ hnd]
    unfold kernelProduct
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro pe hpe
    simp only [Function.comp_apply, (hall pe hpe).2.2, Nat.add_comm]
  have hd := Finset.prod_dvd_prod_of_subset _ _
    (fun p : ℕ => 1 + p ^ n.factorization p) hsub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd
  simpa [Finset.prod_insert hnot, ha, ← hprod, Nat.add_comm] using hd

theorem firstRound_eq_false {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (ha0 : 0 < a) (K : Kernel)
    (hnd : (K.map Prod.fst).Nodup)
    (hall : ∀ pe ∈ K, pe.1 ∈ n.primeFactors ∧ pe.1 ≠ 2 ∧
      n.factorization pe.1 = pe.2) :
    firstRound K a = false := by
  have hd := kernel_seed_dvd hn ha ha0 K hnd hall
  rw [firstRound, List.any_eq_false]
  intro pe hpe ht
  have hp := Nat.prime_of_mem_primeFactors (hall pe hpe).1
  have hmod : ((2 ^ a + 1) * kernelProduct K) % pe.1 ^ (pe.2 + 1) = 0 := by
    simpa using ht
  have hdiv : pe.1 ^ (pe.2 + 1) ∣ 2 * n := (Nat.dvd_of_mod_eq_zero hmod).trans hd
  have hle := (hp.pow_dvd_iff_le_factorization
    (mul_ne_zero (by decide : (2 : ℕ) ≠ 0) hn.2.ne')).mp hdiv
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply] at hle
  have hne := (hall pe hpe).2.1
  simp only [Ne.symm hne, if_false, zero_add, (hall pe hpe).2.2] at hle
  omega


/-- Combine the divisibility check with the two abundancy exclusions. -/
def excludedPair (C : KernelClass) (a : ℕ) : Bool :=
  firstRound C.kernel a ||
    (C.kernel == classOne.kernel && a == 10) ||
    (C.kernel == classThree.kernel && a == 6)

theorem excludedPair_eq_false {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : n.factorization 2 = a) (hpos : 0 < a) (C : KernelClass)
    (hnd : (C.kernel.map Prod.fst).Nodup)
    (hall : ∀ pe ∈ C.kernel, pe.1 ∈ n.primeFactors ∧ pe.1 ≠ 2 ∧
      n.factorization pe.1 = pe.2) : excludedPair C a = false := by
  have ha' : padicValNat 2 n = a := (Nat.factorization_def n Nat.prime_two).symm.trans ha
  have hex1 : ¬ (C.kernel = classOne.kernel ∧ a = 10) := by
    rintro ⟨h,e⟩
    have hh := fun pe (hm : pe ∈ classOne.kernel) => (hall pe (h ▸ hm)).2.2
    exact exclude_first_kernel_ten hn (ha'.trans e)
      (hh (3,2) (by decide)).ge (hh (5,3) (by decide)).ge
  have hex3 : ¬ (C.kernel = classThree.kernel ∧ a = 6) := by
    rintro ⟨h,e⟩
    have hh := fun pe (hm : pe ∈ classThree.kernel) => (hall pe (h ▸ hm)).2.2
    exact exclude_third_kernel_six hn (ha'.trans e)
      (hh (5,2) (by decide)).ge (hh (13,2) (by decide)).ge
  simp [excludedPair, firstRound_eq_false hn ha hpos C.kernel hnd hall]
  exact ⟨fun h e => hex1 ⟨h,e⟩, fun h e => hex3 ⟨h,e⟩⟩

def publishedClasses : List KernelClass :=
  [classOne, classTwo, classThree, classFour, classFive]

set_option maxRecDepth 4096 in
theorem combined_counts :
    (publishedClasses.map (fun C => (candidateExponents C).length)).sum = 2119 ∧
    (publishedClasses.map (fun C =>
      ((candidateExponents C).filter (excludedPair C)).length)).sum = 628 := by
  decide +kernel

end UnitaryParityBudget
