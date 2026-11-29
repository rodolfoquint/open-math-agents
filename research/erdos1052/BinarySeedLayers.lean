import Mathlib

/-!
# Uniform estimates for the prime factors of a binary seed

For every positive u, each non-5 prime divisor q of 2^(2u)+1 has order
ord_q(2)=4d for some divisor d>1 of u. In particular 4d divides q-1.
Counting these progressions gives an explicit sum over divisors of u.

For u=p^s with p prime, the reciprocal sum over the non-5 prime factors is
at most (1+2 log p)/p for every s, including s=0. The product of (1+1/q)
over those primes is at most exp((1+2 log p)/p). The bound is uniform in s.

The harmonic progression estimate and geometric-tail summation are reused
from the earlier ReciprocalLayers formalization motivated by @Denyven's
PR #45717. We apply them to the complete set of prime divisors of the
binary seed by proving the order decomposition and covering every layer.
No assumption on a unitary perfect number is needed.
-/

namespace OddBinaryOrder

theorem exists_exact_order {u q : ℕ} (hu : 0 < u) (hq : q.Prime)
    (hq5 : q ≠ 5) (hd : q ∣ 2^(2*u)+1) :
    ∃ d : ℕ, d ∣ u ∧ 1 < d ∧ orderOf (2 : ZMod q)=4*d ∧
      4*d ∣ q-1 ∧ q ∣ 2^(2*d)+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hn : (2 : ZMod q)^(2*u) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^(2*u)+1) q).mpr hd
  have hz : (2 : ZMod q) ≠ 0 := by
    intro he
    rw [he,zero_pow (by omega : 2*u ≠ 0),zero_eq_neg] at hn
    exact one_ne_zero hn
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro he
    apply hz
    linear_combination -he
  have hhalf : (2 : ZMod q)^(2*u) ≠ 1 := by
    rw [hn]
    exact hne
  have hfull : (2 : ZMod q)^(4*u) = 1 := by
    rw [show 4*u=(2*u)*2 by omega,pow_mul,hn,neg_one_sq]
  have hfour : (2 : ZMod q)^4 ≠ 1 := by
    intro he
    have hs : ((2 : ZMod q)^2)^2=1 := by simpa only [←pow_mul] using he
    rcases sq_eq_one_iff.mp hs with hpos | hneg
    · apply hhalf
      rw [pow_mul,hpos,one_pow]
    · have hfive : ((5:ℕ) : ZMod q)=0 := by linear_combination hneg
      have hqdiv : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp hfive
      exact hq5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hqdiv)
  obtain ⟨c,d,hc,hdu,ho⟩ := exists_dvd_and_dvd_of_dvd_mul
    (orderOf_dvd_of_pow_eq_one hfull)
  have hnc2 : ¬ c ∣ 2 := by
    intro hc2
    apply hhalf
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ho]
    exact Nat.mul_dvd_mul hc2 hdu
  have hc4 : c=4 := by
    have hcle := Nat.le_of_dvd (by decide : 0<4) hc
    interval_cases c <;> simp_all
  subst c
  have hd0 : 0 < d := by
    by_contra! hh
    have hdz : d=0 := by omega
    rw [hdz] at hdu
    have := zero_dvd_iff.mp hdu
    omega
  have hd1 : 1 < d := by
    by_contra! hh
    have hdone : d=1 := by omega
    have heq : orderOf (2 : ZMod q)=4 := by simpa only [hdone,Nat.mul_one] using ho
    apply hfour
    rw [←heq]
    exact pow_orderOf_eq_one _
  have hdiv : 4*d ∣ q-1 := by
    rw [←ho]
    exact ZMod.orderOf_dvd_card_sub_one hz
  have hpow : ((2 : ZMod q)^(2*d))^2=1 := by
    rw [←pow_mul,show 2*d*2=4*d by omega,←ho]
    exact pow_orderOf_eq_one _
  have hnot : (2 : ZMod q)^(2*d) ≠ 1 := by
    intro he
    have ho2 := orderOf_dvd_of_pow_eq_one he
    rw [ho] at ho2
    have hle := Nat.le_of_dvd (by omega : 0<2*d) ho2
    omega
  have hdneg := (sq_eq_one_iff.mp hpow).resolve_left hnot
  refine ⟨d,hdu,hd1,ho,hdiv,?_⟩
  apply (ZMod.natCast_eq_zero_iff (2^(2*d)+1) q).mp
  push_cast
  rw [hdneg]
  ring

theorem exists_layer {u q : ℕ} (hu : Odd u) (hq : q.Prime)
    (hq5 : q ≠ 5) (hd : q ∣ 2^(2*u)+1) :
    ∃ d : ℕ, d ∣ u ∧ 1 < d ∧ 4*d ∣ q-1 ∧ q ∣ 2^(2*d)+1 := by
  have hu0 : 0 < u := by obtain ⟨k,hk⟩ := hu; omega
  obtain ⟨d,hdu,hd1,_,hdiv,hseed⟩ := exists_exact_order hu0 hq hq5 hd
  exact ⟨d,hdu,hd1,hdiv,hseed⟩

end OddBinaryOrder

namespace Erdos1052EarlierLayerEstimates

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

theorem two_pow_add_one_le_three_pow {d : ℕ} (hd : 0 < d) : 2 ^ d + 1 ≤ 3 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases d.eq_zero_or_pos with rfl | hp
    · norm_num
    · have h := ih hp
      rw [pow_succ, pow_succ]
      omega

theorem residue_product_card_le (Q : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hQ : ∀ q ∈ Q, 1 < q ∧ q % (2 * d) = 1)
    (hprod : ∏ q ∈ Q, q ≤ 2 ^ d + 1) : Q.card ≤ d := by
  have hlarge (q : ℕ) (hq : q ∈ Q) : 3 ≤ q := by
    obtain ⟨hbig, hmod⟩ := hQ q hq
    by_contra! hsmall
    have hq2 : q = 2 := by omega
    subst q
    by_cases hd1 : d = 1
    · simp [hd1] at hmod
    · rw [Nat.mod_eq_of_lt (by omega : 2 < 2 * d)] at hmod
      omega
  have hlow : 3 ^ Q.card ≤ ∏ q ∈ Q, q := by
    calc
      _ = ∏ _q ∈ Q, 3 := by simp
      _ ≤ ∏ q ∈ Q, q := prod_le_prod (fun _ _ => by omega) hlarge
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).1
    (hlow.trans (hprod.trans (two_pow_add_one_le_three_pow hd)))

theorem reciprocal_layer_bound (Q : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hQ : ∀ q ∈ Q, 1 < q ∧ q % (2 * d) = 1)
    (hprod : ∏ q ∈ Q, q ≤ 2 ^ d + 1) :
    (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ (1 + Real.log d) / (2 * d) := by
  have hrat := reciprocal_residue_bound Q hd hQ
  have hc := residue_product_card_le Q hd hQ hprod
  have hm := harmonic_mono_nat hc
  have hreal : (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ (harmonic Q.card : ℝ) / (2 * d) := by
    have hh : ((∑ q ∈ Q, (q : ℚ)⁻¹) : ℝ) ≤
        ((harmonic Q.card / (2 * d : ℚ)) : ℝ) := by exact_mod_cast hrat
    push_cast at hh
    exact hh
  calc
    _ ≤ (harmonic Q.card : ℝ) / (2 * d) := hreal
    _ ≤ (harmonic d : ℝ) / (2 * d) := by exact_mod_cast (div_le_div_of_nonneg_right hm (by positivity : (0 : ℚ) ≤ 2 * d))
    _ ≤ (1 + Real.log d) / (2 * d) := by
      gcongr
      exact harmonic_le_one_add_log d

theorem logarithmic_geometric_tail (I : Finset ℕ) {p : ℝ} (hp : 1 < p)
    {K : ℕ} (hK : ∀ j ∈ I, K ≤ j) :
    (∑ j ∈ I, (1 + (j : ℝ) * Real.log p) / (2 * p ^ j)) ≤
      p / (2 * (p - 1)) * (1 + (K + 1 / (p - 1)) * Real.log p) / p ^ K := by
  let F : ℕ → ℝ := fun j =>
    p / (2 * (p - 1)) * (1 + (j + 1 / (p - 1)) * Real.log p) / p ^ j
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hm : 0 < p - 1 := sub_pos.mpr hp
  have hl : 0 ≤ Real.log p := Real.log_nonneg hp.le
  have hF (j : ℕ) : 0 ≤ F j := by dsimp [F]; positivity
  have hstep (j : ℕ) :
      (1 + (j : ℝ) * Real.log p) / (2 * p ^ j) = F j - F (j + 1) := by
    dsimp [F]
    rw [pow_succ]
    push_cast
    field_simp
    ring
  let N := max K (I.sup id + 1)
  have hKN : K ≤ N := le_max_left _ _
  have hsub : I ⊆ Ico K N := by
    intro j hj
    apply mem_Ico.mpr
    refine ⟨hK j hj, ?_⟩
    have hjle : j ≤ I.sup id := le_sup (f := id) hj
    exact lt_of_lt_of_le (by omega : j < I.sup id + 1) (le_max_right _ _)
  calc
    _ ≤ ∑ j ∈ Ico K N, (1 + (j : ℝ) * Real.log p) / (2 * p ^ j) := by
      exact sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by positivity)
    _ = F K - F N := by
      simp_rw [hstep]
      rw [sum_Ico_eq_sub _ hKN, sum_range_sub', sum_range_sub']
      ring
    _ ≤ F K := sub_le_self _ (hF N)


end Erdos1052EarlierLayerEstimates

namespace Erdos1052LayerCardinality
open Finset

/-- Distinct prime divisors of 2^a+1 which are at least 2^k spend at least
k binary digits per prime, including the endpoint case. -/
theorem card_budget {a k : ℕ} (ha : 0<a) (S : Finset ℕ)
    (hsub : S ⊆ (2^a+1).primeFactors) (hlow : ∀ q∈S, 2^k≤q) :
    k*S.card≤a := by
  have dv : (∏ q ∈ S, q) ∣ (2^a+1) :=
    (prod_dvd_prod_of_subset S _ id hsub).trans (Nat.prod_primeFactors_dvd _)
  have lower : (2:ℕ)^(k*S.card) ≤ ∏ q ∈ S,q := by
    calc
      _ = ∏ _ ∈ S,(2:ℕ)^k := by simp [pow_mul]
      _ ≤ _ := prod_le_prod' hlow
  have lt : 2^a+1 < (2:ℕ)^(a+1) := by
    have := Nat.one_lt_pow ha.ne' (by decide : 1<(2:ℕ))
    rw [pow_succ]
    omega
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (lower.trans_lt ((Nat.le_of_dvd (by positivity) dv).trans_lt lt))
  omega

end Erdos1052LayerCardinality

namespace Erdos1052BinaryLayerBudget
open Finset
open scoped Classical

noncomputable def rate (d : ℕ) : ℝ := 1/(2*(Nat.log 2 (4*d) : ℝ))

theorem layer_bound {d : ℕ} (hd : 0<d) (S : Finset ℕ)
    (sub : S⊆(2^(2*d)+1).primeFactors) (large : ∀q∈S,4*d≤q) :
    (∑ q ∈ S, (1:ℝ)/q) ≤ rate d := by
  let k := Nat.log 2 (4*d)
  have hk : 0<k := Nat.log_pos (by decide) (by omega)
  have fit : 2^k ≤ 4*d := Nat.pow_log_le_self 2 (by omega)
  have budget := Erdos1052LayerCardinality.card_budget (by omega : 0<2*d) S sub
    (fun q hq => fit.trans (large q hq))
  have bound : (k:ℝ)*S.card≤2*d := by exact_mod_cast budget
  have dp : 0<(4:ℝ)*d := by positivity
  have kp : 0<(2:ℝ)*k := by positivity
  calc
    _ ≤ ∑ _q ∈ S, (1:ℝ)/(4*d) := by
      apply sum_le_sum
      intro q hq
      exact one_div_le_one_div_of_le dp (by exact_mod_cast large q hq)
    _ = (S.card:ℝ)/(4*d) := by simp [div_eq_mul_inv]
    _ ≤ _ := (div_le_div_iff₀ dp kp).mpr (by nlinarith only [bound])

theorem cover_budget (S D : Finset ℕ) (hpr : ∀q∈S, Nat.Prime q)
    (pos : ∀ d∈D, 0<d)
    (cover : ∀ q∈S, ∃ d∈D, q∣2^(2*d)+1 ∧ 4*d≤q) :
    (∑ q∈S, (1:ℝ)/q) ≤ ∑ d∈D, rate d := by
  classical
  let hit (q d : ℕ) := q∣2^(2*d)+1 ∧ 4*d≤q
  let w (q d : ℕ) : ℝ := if hit q d then (1:ℝ)/q else 0
  have nonneg (q d : ℕ) : 0≤w q d := by
    dsimp [w]
    split <;> positivity
  calc
    _ ≤ ∑ q∈S, ∑ d∈D, w q d := by
      apply sum_le_sum
      intro q hq
      obtain ⟨d,hd,hh⟩ := cover q hq
      have single := Finset.single_le_sum (s:=D) (f:=w q) (fun b _ => nonneg q b) hd
      simpa only [w,show hit q d from hh,if_true] using single
    _ = ∑ d∈D, ∑ q∈S, w q d := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro d hd
      have b := layer_bound (pos d hd) (S.filter (fun q => hit q d))
        (fun q hq => Nat.mem_primeFactors.mpr
          ⟨hpr q (mem_filter.mp hq).1,(mem_filter.mp hq).2.1,by positivity⟩)
        (fun q hq => (mem_filter.mp hq).2.2)
      simpa only [sum_filter,w] using b

end Erdos1052BinaryLayerBudget

namespace Erdos1052CompositeSeedWeight
open Finset
open scoped Classical
open Erdos1052BinaryLayerBudget

theorem reciprocal_divisor_sum (u : ℕ) (hu : 0<u) :
    (∑ q ∈ (2^(2*u)+1).primeFactors.erase 5, (1:ℝ)/(q:ℕ)) ≤
      ∑ d ∈ u.divisors.erase 1, rate d := by
  apply cover_budget
  · intro q hq
    exact (Nat.mem_primeFactors.mp (mem_of_mem_erase hq)).1
  · intro d hd
    have h := (Nat.mem_divisors.mp (mem_of_mem_erase hd)).1
    exact Nat.pos_of_dvd_of_pos h hu
  · intro q hq
    obtain ⟨h5,hm⟩ := mem_erase.mp hq
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨d,du,hd1,_,dq,hit⟩ := OddBinaryOrder.exists_exact_order hu hp h5 hd
    have q2 := hp.two_le
    have low := Nat.le_of_dvd (by omega : 0<q-1) dq
    exact ⟨d,mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨du,hu.ne'⟩⟩,hit,by omega⟩

theorem product_divisor_sum (u : ℕ) (hu : 0<u) :
    Finset.prod ((2^(2*u)+1).primeFactors.erase 5) (fun q : ℕ => 1+(1:ℝ)/q) ≤
      Real.exp (∑ d ∈ u.divisors.erase 1, rate d) :=
  (Real.prod_one_add_le_exp_sum _ (f:=fun q : ℕ => (1:ℝ)/q) (by intro q; positivity)).trans
    (Real.exp_le_exp.mpr (reciprocal_divisor_sum u hu))

end Erdos1052CompositeSeedWeight

namespace Erdos1052PrimePowerBinaryLayers
open Finset
open scoped Classical
open Erdos1052EarlierLayerEstimates

theorem prime_power_reciprocals {p : ℕ} (hp : p.Prime) (s : ℕ) :
    (∑ q ∈ (2^(2*p^s)+1).primeFactors.erase 5, (1:ℝ)/(q:ℕ)) ≤
      (p:ℝ)/(2*(p-1)) * (1+(1+1/((p:ℝ)-1))*Real.log p) / p := by
  classical
  let S := (2^(2*p^s)+1).primeFactors.erase 5
  let I := Icc 1 s
  let test (q j : ℕ) := q∣2^(2*p^j)+1 ∧ 4*p^j∣q-1
  let L (j : ℕ) := S.filter (fun q => test q j)
  have pbig : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have cover {q : ℕ} (hq : q ∈ S) : ∃j∈I, test q j := by
    obtain ⟨h5,hm⟩ := mem_erase.mp hq
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨d,du,d1,_,dq,hit⟩ :=
      OddBinaryOrder.exists_exact_order (pow_pos hp.pos _) pr h5 dv
    obtain ⟨j,js,rfl⟩ := (Nat.dvd_prime_pow hp).mp du
    have jpos : 0<j := by
      by_contra! hz
      have : j=0 := by omega
      simp [this] at d1
    exact ⟨j,mem_Icc.mpr ⟨jpos,js⟩,hit,dq⟩
  have layer (j : ℕ) :
      (∑ q ∈ L j, (1:ℝ)/q) ≤ (1+(j:ℝ)*Real.log p)/(2*(p:ℝ)^j) := by
    have dp : 0 < p^j := pow_pos hp.pos _
    have sub : L j ⊆ (2^(2*p^j)+1).primeFactors := by
      intro q hq
      obtain ⟨hm,hit,_⟩ := mem_filter.mp hq
      have pr := (Nat.mem_primeFactors.mp (mem_of_mem_erase hm)).1
      exact Nat.mem_primeFactors.mpr ⟨pr,hit,by positivity⟩
    have prod := (Finset.prod_dvd_prod_of_subset (L j) _ id sub).trans
      (Nat.prod_primeFactors_dvd (2^(2*p^j)+1))
    have hmod (q : ℕ) (hq : q∈L j) : 1<q ∧ q%(2*(2*p^j))=1 := by
      obtain ⟨hm,_,hdiv⟩ := mem_filter.mp hq
      have qr := (Nat.mem_primeFactors.mp (mem_of_mem_erase hm)).1.one_lt
      refine ⟨qr,?_⟩
      have eq : 2*(2*p^j)=4*p^j := by ring
      have one : 1%(4*p^j)=1 := Nat.mod_eq_of_lt (by omega)
      calc
        _ = ((q-1)+1)%(4*p^j) := by rw [eq, Nat.sub_add_cancel (by omega)]
        _ = 1 := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv,zero_add,one,one]
    have raw := reciprocal_layer_bound (L j) (d:=2*p^j) (by omega) hmod
      (Nat.le_of_dvd (by positivity) prod)
    have pp : 0<(p:ℝ)^j := by positivity
    have log2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have lp : 0 ≤ (j:ℝ)*Real.log p := mul_nonneg (by positivity) (Real.log_nonneg pbig.le)
    push_cast at raw
    rw [Real.log_mul (by norm_num) pp.ne', Real.log_pow] at raw
    simp only [one_div]
    apply raw.trans
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (show 0≤(1+(j:ℝ)*Real.log p)-Real.log 2 by linarith) pp.le]
  let w (q j : ℕ) : ℝ := if test q j then 1/q else 0
  have nonneg (q j : ℕ) : 0≤w q j := by dsimp [w]; split <;> positivity
  calc
    _ ≤ ∑q ∈ S, ∑j ∈ I, w q j := by
      apply sum_le_sum
      intro q hq
      obtain ⟨j,hj,hit⟩ := cover hq
      simpa only [w,hit,if_true] using
        (Finset.single_le_sum (s:=I) (f:=w q) (fun i _ => nonneg q i) hj)
    _ = ∑j ∈ I, ∑q ∈ S, w q j := sum_comm
    _ ≤ ∑j ∈ I, (1+(j:ℝ)*Real.log p)/(2*(p:ℝ)^j) := by
      apply sum_le_sum
      intro j _
      simpa only [L,sum_filter,w] using layer j
    _ ≤ _ := by
      simpa only [Nat.cast_one,pow_one] using
        logarithmic_geometric_tail I pbig (K:=1) (fun j hj => (mem_Icc.mp hj).1)

/-- A simpler uniform upper bound, with no dependence on the exponent s. -/
theorem prime_power_log_bound {p : ℕ} (hp : p.Prime) (s : ℕ) :
    (∑ q ∈ (2^(2*p^s)+1).primeFactors.erase 5, (1:ℝ)/(q:ℕ)) ≤
      (1+2*Real.log p)/p := by
  have p2 : 2≤(p:ℝ) := by exact_mod_cast hp.two_le
  have pp : 0<(p:ℝ) := by linarith
  have logpos : 0≤Real.log p := Real.log_nonneg (by linarith)
  have gap : 0<(p:ℝ)-1 := by linarith
  have fr : (p:ℝ)/(2*(p-1))≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have inv : 1/((p:ℝ)-1)≤1 := (div_le_iff₀ gap).mpr (by linarith)
  have lhs : 0≤1+(1+1/((p:ℝ)-1))*Real.log p := by positivity
  apply (prime_power_reciprocals hp s).trans
  apply div_le_div_of_nonneg_right _ pp.le
  calc
    _ ≤ 1*(1+2*Real.log p) := mul_le_mul fr
      (by linarith only [mul_le_mul_of_nonneg_right (by linarith : 1+1/((p:ℝ)-1)≤2) logpos]) lhs zero_le_one
    _ = _ := one_mul _

theorem prime_power_product {p : ℕ} (hp : p.Prime) (s : ℕ) :
    Finset.prod ((2^(2*p^s)+1).primeFactors.erase 5) (fun q : ℕ => 1+(1:ℝ)/q) ≤
      Real.exp ((1+2*Real.log p)/p) :=
  (Real.prod_one_add_le_exp_sum _ (f:=fun q : ℕ => (1:ℝ)/q) (by intro q; positivity)).trans
    (Real.exp_le_exp.mpr (prime_power_log_bound hp s))

end Erdos1052PrimePowerBinaryLayers
