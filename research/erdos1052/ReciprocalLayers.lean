import Mathlib

/-!
Uniform reciprocal estimates motivated by Denyven's prime-power layer reduction
(project PR #45717). Exact multiplicative order places the distinct primes in a
sparse arithmetic progression. The reciprocal and abundance estimates below
are elementary bounds; they do not assert a uniform upper bound on the attained
order or on the number of clean layers of a unitary perfect number.
-/

namespace OddLayerBounds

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

theorem abundance_layer_bound (Q : Finset ℕ) {d : ℕ} (hd : 0 < d)
    (hQ : ∀ q ∈ Q, 1 < q ∧ q % (2 * d) = 1)
    (hprod : ∏ q ∈ Q, q ≤ 2 ^ d + 1) :
    (∏ q ∈ Q, (1 + (q : ℝ)⁻¹)) ≤ Real.exp ((1 + Real.log d) / (2 * d)) := by
  exact (Real.prod_one_add_le_exp_sum Q (fun q => by positivity)).trans
    (Real.exp_le_exp.mpr (reciprocal_layer_bound Q hd hQ hprod))

theorem odd_order_prime_residue {q d : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : Odd d) (horder : orderOf (-2 : ZMod q) = d) :
    1 < q ∧ q % (2 * d) = 1 ∧ q ∣ 2 ^ d + 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  have htwo : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hdiv : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hz)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hdiv)
  have hord : d ∣ q - 1 := by
    rw [← horder]
    exact ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr htwo)
  have hqodd := hq.odd_of_ne_two hq2
  have h2 : 2 ∣ q - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by
    have := Nat.odd_iff.mp hqodd
    have := hq.two_le
    omega)
  have hboth : 2 * d ∣ q - 1 := hd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2 hord
  have hdpos : 0 < d := hd.pos
  have hqbound := hq.two_le
  obtain ⟨v, hv⟩ := hboth
  have hqform : q = 2 * d * v + 1 := by omega
  have hmod : q % (2 * d) = 1 := by
    rw [hqform, Nat.add_mod, Nat.mul_mod]
    simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * d)]
  have hpow := pow_orderOf_eq_one (-2 : ZMod q)
  rw [horder, hd.neg_pow] at hpow
  have hzero : ((2 ^ d + 1 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination -hpow
  exact ⟨hq.one_lt, hmod, (ZMod.natCast_eq_zero_iff _ q).mp hzero⟩

theorem prime_order_product_bound (Q : Finset ℕ) {d : ℕ} (hd : Odd d)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ orderOf (-2 : ZMod q) = d) :
    (∀ q ∈ Q, 1 < q ∧ q % (2 * d) = 1) ∧ (∏ q ∈ Q, q) ≤ 2 ^ d + 1 := by
  have hh (q : ℕ) (hq : q ∈ Q) :=
    odd_order_prime_residue (hQ q hq).1 (hQ q hq).2.1 hd (hQ q hq).2.2
  refine ⟨fun q hq => ⟨(hh q hq).1, (hh q hq).2.1⟩, ?_⟩
  exact Nat.le_of_dvd (by positivity)
    (Finset.prod_primes_dvd _ (fun q hq => (hQ q hq).1.prime)
      (fun q hq => (hh q hq).2.2))

theorem prime_order_reciprocal_bound (Q : Finset ℕ) {d : ℕ} (hd : Odd d)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ orderOf (-2 : ZMod q) = d) :
    (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ (1 + Real.log d) / (2 * d) := by
  obtain ⟨hres, hprod⟩ := prime_order_product_bound Q hd hQ
  exact reciprocal_layer_bound Q hd.pos hres hprod

theorem prime_order_abundance_bound (Q : Finset ℕ) {d : ℕ} (hd : Odd d)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ orderOf (-2 : ZMod q) = d) :
    (∏ q ∈ Q, (1 + (q : ℝ)⁻¹)) ≤ Real.exp ((1 + Real.log d) / (2 * d)) := by
  obtain ⟨hres, hprod⟩ := prime_order_product_bound Q hd hQ
  exact abundance_layer_bound Q hd.pos hres hprod

theorem order_layer_family_abundance (I : Finset ℕ) (Q : ℕ → Finset ℕ)
    {p : ℕ} (hp : Odd p)
    (hQ : ∀ j ∈ I, ∀ q ∈ Q j,
      q.Prime ∧ q ≠ 2 ∧ orderOf (-2 : ZMod q) = p ^ j) :
    (∏ j ∈ I, ∏ q ∈ Q j, (1 + (q : ℝ)⁻¹)) ≤
      Real.exp (∑ j ∈ I, (1 + (j : ℝ) * Real.log p) / (2 * (p : ℝ) ^ j)) := by
  calc
    _ ≤ ∏ j ∈ I, Real.exp ((1 + Real.log (p ^ j : ℕ)) / (2 * (p ^ j : ℕ))) := by
      apply prod_le_prod
      · intro j hj
        exact prod_nonneg (fun q hq => by positivity)
      · intro j hj
        exact prime_order_abundance_bound (Q j) hp.pow (hQ j hj)
    _ = _ := by
      rw [← Real.exp_sum]
      congr 1
      apply sum_congr rfl
      intro j hj
      simp [Nat.cast_pow, Real.log_pow]

/-- A finite family of layers above `K` has a bound independent of its last layer. -/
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

theorem order_layer_tail_abundance (I : Finset ℕ) (Q : ℕ → Finset ℕ)
    {p K : ℕ} (hp : Odd p) (hp1 : 1 < p) (hK : ∀ j ∈ I, K ≤ j)
    (hQ : ∀ j ∈ I, ∀ q ∈ Q j,
      q.Prime ∧ q ≠ 2 ∧ orderOf (-2 : ZMod q) = p ^ j) :
    (∏ j ∈ I, ∏ q ∈ Q j, (1 + (q : ℝ)⁻¹)) ≤
      Real.exp ((p : ℝ) / (2 * (p - 1)) *
        (1 + (K + 1 / ((p : ℝ) - 1)) * Real.log p) / (p : ℝ) ^ K) := by
  exact (order_layer_family_abundance I Q hp hQ).trans
    (Real.exp_le_exp.mpr (logarithmic_geometric_tail I (by exact_mod_cast hp1) hK))

end OddLayerBounds
