import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R2
import Mathlib

/-!
# The odd prime factors of the exceptional eleven-power seed

Suppose n is unitary perfect with 11 its sole repeated odd prime and 5
divides n. If the exponent of 11 is e=2^v with v≥1, every odd prime
factor q of 11^e+1 satisfies 6e | q-1. Given k>0 with 2^k≤6e, their
reciprocal sum is at most 2/(3k) and their product of (1+1/q) is at most
exp(2/(3k)). A sharper count in the progression bounds the reciprocal
sum by (1+log(4e))/(6e), using the earlier estimates from the work on
PR #45717. The order of 11 supplies the modulus 2e, and the unique
supplier of 3 gives the extra factor of 3. Related supplier and exponent
restrictions are due to PRs #57031, #65837 and #67413. The uniform bound
on the binary exponent in PR #59185 remains open.
-/

namespace ElevenSeedOrder

private theorem seed_neg_one {v q : ℕ} (hq : q.Prime)
    (hd : q ∣ 11^(2^v)+1) : (11 : ZMod q)^(2^v) = -1 := by
  let : Fact q.Prime := ⟨hq⟩
  rw [eq_neg_iff_add_eq_zero]
  exact_mod_cast (ZMod.natCast_eq_zero_iff (11^(2^v)+1) q).mpr hd

theorem order_eq {v q : ℕ} (hv : 1 ≤ v) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 11^(2^v)+1) : orderOf (11 : ZMod q)=2*(2^v) := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2 < q) := ⟨lt_of_le_of_ne hq.two_le hq2.symm⟩
  have hepos : 0 < 2^v := by
    have h := Nat.le_self_pow (by omega : v ≠ 0) 2
    omega
  have hn := seed_neg_one hq hd
  have hnot : ¬ (11 : ZMod q)^(2^v)=1 := by
    rw [hn]
    exact ZMod.neg_one_ne_one
  have hfin : (11 : ZMod q)^(2^(v+1))=1 := by
    rw [pow_succ,pow_mul,hn,neg_one_sq]
  have h := orderOf_eq_prime_pow hnot hfin
  simpa only [pow_succ,Nat.mul_comm] using h

theorem two_mul_dvd {v q : ℕ} (hv : 1 ≤ v) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 11^(2^v)+1) : 2*(2^v) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (11 : ZMod q) ≠ 0 := by
    intro he
    have hn := seed_neg_one hq hd
    rw [he,zero_pow (by positivity : 2^v ≠ 0),zero_eq_neg] at hn
    exact one_ne_zero hn
  rw [←order_eq hv hq hq2 hd]
  exact ZMod.orderOf_dvd_card_sub_one hz

theorem six_mul_dvd {v q : ℕ} (hv : 1 ≤ v) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 11^(2^v)+1) (h3 : 3 ∣ q-1) : 6*(2^v) ∣ q-1 := by
  have hc32 : Nat.Coprime 3 2 := by decide
  have hc : Nat.Coprime 3 (2*2^v) :=
    Nat.coprime_mul_iff_right.mpr ⟨hc32,hc32.pow_right v⟩
  have h := hc.mul_dvd_of_dvd_of_dvd h3 (two_mul_dvd hv hq hq2 hd)
  simpa only [show 3*(2*2^v)=6*2^v by omega] using h

end ElevenSeedOrder

namespace Erdos1052ElevenSeedMass
open Finset

theorem seed_le_binary {e : ℕ} (he : 0 < e) :
    11^e + 1 ≤ (2:ℕ)^(4*e) := by
  have h : (11:ℕ)^e < 16^e := Nat.pow_lt_pow_left (by decide) he.ne'
  simpa only [show (16:ℕ) = 2^4 by norm_num, ←pow_mul] using Nat.succ_le_of_lt h

/-- Each distinct prime at least `2^k` consumes at least `k` of the seed's
`4*e` binary digits. Repeated seed valuations only strengthen this estimate. -/
theorem card_budget {e k : ℕ} (he : 0 < e) (S : Finset ℕ)
    (hsub : S ⊆ (11^e+1).primeFactors) (hlow : ∀ q∈S, 2^k≤q) :
    k*S.card ≤ 4*e := by
  have hd : (∏ q∈S,q) ∣ 11^e+1 :=
    (prod_dvd_prod_of_subset S _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have hl : (2:ℕ)^(k*S.card) ≤ ∏ q∈S,q := by
    calc
      _ = ∏ _q∈S,(2:ℕ)^k := by simp [pow_mul]
      _ ≤ _ := prod_le_prod' hlow
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (hl.trans ((Nat.le_of_dvd (by positivity) hd).trans (seed_le_binary he)))

theorem reciprocal_budget {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    (S : Finset ℕ) (hsub : S ⊆ (11^e+1).primeFactors)
    (hlarge : ∀ q∈S, 6*e≤q) (hfit : 2^k≤6*e) :
    (∑ q∈S,(1:ℝ)/q) ≤ 2/(3*(k:ℝ)) := by
  have hb := card_budget he S hsub (fun q hq => hfit.trans (hlarge q hq))
  have bound : (k:ℝ)*S.card ≤ 4*e := by exact_mod_cast hb
  have ep : 0 < (6:ℝ)*e := by positivity
  have kp : 0 < (3:ℝ)*k := by positivity
  calc
    _ ≤ ∑ _q∈S,(1:ℝ)/(6*e) := by
      apply sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le ep (by exact_mod_cast hlarge q hq)
    _ = (S.card:ℝ)/(6*e) := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_div_iff₀ ep kp).mpr (by nlinarith only [bound])

theorem product_budget {e k : ℕ} (he : 0 < e) (hk : 0 < k)
    (S : Finset ℕ) (hsub : S ⊆ (11^e+1).primeFactors)
    (hlarge : ∀ q∈S, 6*e≤q) (hfit : 2^k≤6*e) :
    (∏ q∈S,(1+(1:ℝ)/q)) ≤ Real.exp (2/(3*(k:ℝ))) :=
  (Real.prod_one_add_le_exp_sum _ (f := fun q : ℕ => (1:ℝ)/q)
    (by intro q; positivity)).trans
    (Real.exp_le_exp.mpr (reciprocal_budget he hk S hsub hlarge hfit))

end Erdos1052ElevenSeedMass

namespace Erdos1052PhysicalElevenSeed
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

theorem prime_mod_three {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hq : q.Prime) (hq2 : q≠2)
    (hd : q∣11^n.factorization 11+1) : q%3=1 := by
  have hz : Nat.Prime 11 := by norm_num
  obtain ⟨hzn,simple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by norm_num) simple
  obtain ⟨_,_,unique,_,_,_,core,reserve⟩ := facts hP (prime_dvd_prime_pow hz) E
  have five_mem : 5 ∈ (n.primeFactors.erase 2).filter
      (fun r => ¬r∈({11}:Finset ℕ)) := by
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton]
    exact ⟨⟨by decide,Nat.mem_primeFactors.mpr ⟨by norm_num,hfive,hn.2.ne'⟩⟩,by decide⟩
  have he : 0 < n.factorization 11 := hz.factorization_pos_of_dvd hn.2.ne' hzn
  have hq11 : q≠11 := by
    intro h
    subst q
    have h1 := (Nat.dvd_add_right (dvd_pow_self 11 he.ne')).mp hd
    norm_num at h1
  have hq5 : q≠5 := by
    intro h
    subst q
    have h0 := Nat.mod_eq_zero_of_dvd hd
    norm_num [Nat.add_mod,Nat.pow_mod] at h0
  have hthree : ¬3∣1+11^n.factorization 11 := by
    intro hit
    exact reserve 3 Nat.prime_three (by decide) (by simp) hit 5 five_mem (by decide)
  have hq3 : q≠3 := by
    intro h
    subst q
    exact hthree (by simpa only [Nat.add_comm] using hd)
  have hmem := core q hq hq2 (by simpa only [Finset.mem_singleton] using hq11)
    (by simpa only [Nat.add_comm] using hd)
  have hnot : ¬3∣q+1 := by
    intro hit
    exact hq5 (unique 3 Nat.prime_three (by decide) (by simp)
      q hmem 5 five_mem hit (by decide))
  have hzero : q%3≠0 := by
    intro h
    exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have htwo : q%3≠2 := by
    intro h
    apply hnot
    omega
  omega

theorem three_dvd_pred {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hq : q.Prime) (hq2 : q≠2)
    (hd : q∣11^n.factorization 11+1) : 3∣q-1 := by
  have hm := prime_mod_three hn hs hfive hq hq2 hd
  omega

end Erdos1052PhysicalElevenSeed

namespace Erdos1052PhysicalElevenSeed

theorem order_and_divisibility {n v q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hv : 1≤v) (heq : n.factorization 11=2^v)
    (hq : q.Prime) (hq2 : q≠2) (hd : q∣11^n.factorization 11+1) :
    orderOf (11:ZMod q)=2*n.factorization 11 ∧
      6*n.factorization 11∣q-1 := by
  have hit : q∣11^(2^v)+1 := by simpa only [heq] using hd
  have h3 := three_dvd_pred hn hs hfive hq hq2 hd
  simpa only [heq] using
    And.intro (ElevenSeedOrder.order_eq hv hq hq2 hit)
      (ElevenSeedOrder.six_mul_dvd hv hq hq2 hit h3)

theorem seed_prime_floor {n v q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hv : 1≤v) (heq : n.factorization 11=2^v)
    (hq : q.Prime) (hq2 : q≠2) (hd : q∣11^n.factorization 11+1) :
    6*n.factorization 11 < q := by
  have hdiv := (order_and_divisibility hn hs hfive hv heq hq hq2 hd).2
  have hpos : 0<q-1 := by have h := hq.two_le; omega
  have hle := Nat.le_of_dvd hpos hdiv
  omega

theorem physical_card_budget {n v k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hv : 1≤v) (heq : n.factorization 11=2^v)
    (hfit : 2^k≤6*n.factorization 11) :
    k*((11^n.factorization 11+1).primeFactors.erase 2).card ≤
      4*n.factorization 11 := by
  apply Erdos1052ElevenSeedMass.card_budget (by rw [heq]; positivity)
    _ (Finset.erase_subset _ _)
  intro q hq
  have hm := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)
  exact hfit.trans (seed_prime_floor hn hs hfive hv heq hm.1
    (Finset.ne_of_mem_erase hq) hm.2.1).le

theorem physical_reciprocal_budget {n v k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hv : 1≤v) (heq : n.factorization 11=2^v)
    (hk : 0<k) (hfit : 2^k≤6*n.factorization 11) :
    Finset.sum ((11^n.factorization 11+1).primeFactors.erase 2) (fun q : ℕ => (1:ℝ)/q) ≤
      2/(3*(k:ℝ)) := by
  apply Erdos1052ElevenSeedMass.reciprocal_budget (by rw [heq]; positivity)
    hk _ (Finset.erase_subset _ _) _ hfit
  intro q hq
  have hm := Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hq)
  exact (seed_prime_floor hn hs hfive hv heq hm.1
    (Finset.ne_of_mem_erase hq) hm.2.1).le

/-- Choosing the largest possible integer `k` here, namely `v+2`, removes
the auxiliary cutoff parameter from the physical bound. -/
theorem dyadic_reciprocal_budget {n v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hv : 1≤v) (heq : n.factorization 11=2^v) :
    Finset.sum ((11^n.factorization 11+1).primeFactors.erase 2) (fun q : ℕ => (1:ℝ)/q) ≤
      2/(3*((v:ℝ)+2)) := by
  have fit : 2^(v+2)≤6*n.factorization 11 := by
    rw [heq,pow_add]
    norm_num
    omega
  simpa only [Nat.cast_add,Nat.cast_ofNat] using
    physical_reciprocal_budget hn hs hfive hv heq (by omega : 0<v+2) fit

theorem dyadic_product_budget {n v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hv : 1≤v) (heq : n.factorization 11=2^v) :
    Finset.prod ((11^n.factorization 11+1).primeFactors.erase 2) (fun q : ℕ => 1+(1:ℝ)/q) ≤
      Real.exp (2/(3*((v:ℝ)+2))) :=
  (Real.prod_one_add_le_exp_sum _ (f := fun q : ℕ => (1:ℝ)/(q:ℝ))
    (by intro q; positivity)).trans
    (Real.exp_le_exp.mpr (dyadic_reciprocal_budget hn hs hfive hv heq))

end Erdos1052PhysicalElevenSeed

namespace Erdos1052ElevenHarmonicResidues

open Finset

theorem sum_inv_le_harmonic_card (S : Finset ℕ) (hS : ∀ q ∈ S, 0 < q) :
    (∑ q ∈ S, (q : ℚ)⁻¹) ≤ harmonic S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | @insert a S hlt ih =>
    have ha : a ∉ S := fun h => (hlt a h).false
    have hpos : 0 < a := hS a (by simp)
    have hsub : S ⊆ Ico 1 a := by
      intro q hq
      exact mem_Ico.mpr ⟨hS q (by simp [hq]), hlt q hq⟩
    have hc : S.card + 1 ≤ a := by
      have := card_le_card hsub
      simp only [Nat.card_Ico] at this
      omega
    rw [sum_insert ha, card_insert_of_notMem ha, harmonic_succ]
    have hi := ih (fun q hq => hS q (by simp [hq]))
    have hinv : (a : ℚ)⁻¹ ≤ ((S.card + 1 : ℕ) : ℚ)⁻¹ := by
      apply (inv_le_inv₀ (by positivity) (by positivity)).2
      exact_mod_cast hc
    linarith

theorem reciprocal_residue_bound (Q : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hQ : ∀ q ∈ Q, 1 < q ∧ q % (2 * d) = 1) :
    (∑ q ∈ Q, (q : ℚ)⁻¹) ≤ harmonic Q.card / (2 * d : ℚ) := by
  let T := Q.image (fun q => q / (2 * d))
  have hrel (q : ℕ) (hq : q ∈ Q) : 2 * d * (q / (2 * d)) + 1 = q := by
    have h := Nat.mod_add_div q (2 * d)
    rw [(hQ q hq).2] at h
    omega
  have hpos (q : ℕ) (hq : q ∈ Q) : 0 < q / (2 * d) := by
    have h := hrel q hq
    have hbig := (hQ q hq).1
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh, mul_zero] at h
    omega
  have hinj : Set.InjOn (fun q => q / (2 * d)) (Q : Set ℕ) := by
    intro q hq r hr he
    change q / (2 * d) = r / (2 * d) at he
    have hq' := hrel q hq
    have hr' := hrel r hr
    rw [he] at hq'
    omega
  have htpos : ∀ j ∈ T, 0 < j := by
    intro j hj
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hj
    exact hpos q hq
  calc
    (∑ q ∈ Q, (q : ℚ)⁻¹)
        ≤ ∑ q ∈ Q, (2 * d : ℚ)⁻¹ * ((q / (2 * d) : ℕ) : ℚ)⁻¹ := by
          apply sum_le_sum
          intro q hq
          have hj := hpos q hq
          have hq0 : 0 < q := lt_trans (by decide : 0 < 1) (hQ q hq).1
          have hqr := hrel q hq
          have hle : 2 * (d : ℚ) * ((q / (2 * d) : ℕ) : ℚ) ≤ q := by
            exact_mod_cast (Nat.le_of_lt (by omega : 2 * d * (q / (2 * d)) < q))
          rw [← mul_inv]
          exact (inv_le_inv₀ (by positivity) (by positivity)).2 hle
    _ = (2 * d : ℚ)⁻¹ * ∑ j ∈ T, (j : ℚ)⁻¹ := by
          rw [← mul_sum, Finset.sum_image hinj]
    _ ≤ (2 * d : ℚ)⁻¹ * harmonic T.card := by
          gcongr
          exact sum_inv_le_harmonic_card T htpos
    _ = harmonic Q.card / (2 * d : ℚ) := by
          rw [show T.card = Q.card from card_image_of_injOn hinj]
          ring

theorem harmonic_mono_nat {m n : ℕ} (h : m ≤ n) : harmonic m ≤ harmonic n := by
  unfold harmonic
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => by positivity)

end Erdos1052ElevenHarmonicResidues

namespace Erdos1052ElevenSeedHarmonic
open Finset
open Erdos1052PhysicalElevenSeed

theorem seed_residue {n v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hv : 1≤v) (heq : n.factorization 11=2^v) :
    ∀ q∈(11^n.factorization 11+1).primeFactors.erase 2,
      1<q ∧ q%(6*n.factorization 11)=1 := by
  intro q hq
  have hm := Nat.mem_primeFactors.mp (mem_of_mem_erase hq)
  have hd := (order_and_divisibility hn hs hfive hv heq hm.1
    (ne_of_mem_erase hq) hm.2.1).2
  obtain ⟨j,hj⟩ := hd
  have form : q=6*n.factorization 11*j+1 := by have h := hm.1.two_le; omega
  have hlarge : 1<6*n.factorization 11 := by
    rw [heq]
    have h : 0<2^v := by positivity
    omega
  refine ⟨hm.1.one_lt,?_⟩
  rw [form,Nat.add_mod,Nat.mul_mod]
  simp [Nat.mod_eq_of_lt hlarge]

theorem harmonic_bounds {n v k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hv : 1≤v) (heq : n.factorization 11=2^v)
    (hk : 0<k) (hfit : 2^k≤6*n.factorization 11) :
    Finset.sum ((11^n.factorization 11+1).primeFactors.erase 2)
      (fun q : ℕ => (1:ℝ)/q) ≤
        (harmonic (4*n.factorization 11/k) : ℝ)/(6*n.factorization 11) ∧
    Finset.prod ((11^n.factorization 11+1).primeFactors.erase 2)
      (fun q : ℕ => 1+(1:ℝ)/q) ≤
        Real.exp ((harmonic (4*n.factorization 11/k) : ℝ)/(6*n.factorization 11)) := by
  let S := (11^n.factorization 11+1).primeFactors.erase 2
  have res := seed_residue hn hs hfive hv heq
  have budget := physical_card_budget hn hs hfive hv heq hfit
  have hc : S.card≤4*n.factorization 11/k :=
    (Nat.le_div_iff_mul_le hk).mpr (by simpa only [Nat.mul_comm] using budget)
  have rat := Erdos1052ElevenHarmonicResidues.reciprocal_residue_bound S
    (d:=3*n.factorization 11) (by rw [heq]; positivity)
    (fun q hq => ⟨(res q hq).1,by
      simpa only [show 2*(3*n.factorization 11)=6*n.factorization 11 by omega]
        using (res q hq).2⟩)
  have harm := Erdos1052ElevenHarmonicResidues.harmonic_mono_nat hc
  have realbound : (∑ q∈S,(1:ℝ)/q) ≤
      (harmonic (4*n.factorization 11/k) : ℝ)/(6*n.factorization 11) := by
    have total : (∑ q∈S,(q:ℚ)⁻¹) ≤
        harmonic (4*n.factorization 11/k)/(6*n.factorization 11:ℚ) := by
      calc
        _ ≤ harmonic S.card/(2*(3*n.factorization 11):ℚ) := by
          simpa only [Nat.cast_mul,Nat.cast_ofNat] using rat
        _ = harmonic S.card/(6*n.factorization 11:ℚ) := by ring
        _ ≤ _ := div_le_div_of_nonneg_right harm (by positivity)
    have casted : ((∑ q∈S,(q:ℚ)⁻¹) : ℝ) ≤
        ((harmonic (4*n.factorization 11/k)/(6*n.factorization 11:ℚ)) : ℝ) := by
      exact_mod_cast total
    push_cast at casted
    simpa only [one_div] using casted
  exact ⟨realbound,(Real.prod_one_add_le_exp_sum _ (f:=fun q : ℕ => (1:ℝ)/q)
    (by intro q; positivity)).trans (Real.exp_le_exp.mpr realbound)⟩

theorem log_bounds {n v : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (hfive : 5∣n) (hv : 1≤v) (heq : n.factorization 11=2^v) :
    Finset.sum ((11^n.factorization 11+1).primeFactors.erase 2)
      (fun q : ℕ => (1:ℝ)/q) ≤
        (1+Real.log (4*n.factorization 11))/(6*n.factorization 11) ∧
    Finset.prod ((11^n.factorization 11+1).primeFactors.erase 2)
      (fun q : ℕ => 1+(1:ℝ)/q) ≤
        Real.exp ((1+Real.log (4*n.factorization 11))/(6*n.factorization 11)) := by
  have fit : 2^1≤6*n.factorization 11 := by
    rw [heq]
    have h : 0<2^v := by positivity
    norm_num
    omega
  obtain ⟨hsum,hprod⟩ := harmonic_bounds hn hs hfive hv heq (by decide : 0<1) fit
  simp only [Nat.div_one] at hsum hprod
  have hlog : (harmonic (4*n.factorization 11) : ℝ)/(6*n.factorization 11) ≤
      (1+Real.log (4*n.factorization 11))/(6*n.factorization 11) := by
    have h := harmonic_le_one_add_log (4*n.factorization 11)
    push_cast at h
    exact div_le_div_of_nonneg_right h (by positivity)
  exact ⟨hsum.trans hlog,hprod.trans (Real.exp_le_exp.mpr hlog)⟩

end Erdos1052ElevenSeedHarmonic
