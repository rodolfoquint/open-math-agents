import MarkedSeedLevels

/-!
# Five repeated odd primes when the odd binary exponent is divisible by 13^4

@Arokip's desk note #226317 supplies the two concrete seed primes 35153 and
2342003 and the alternative 2731 or 683. The new strengthening verifies odd
valuation in their respective exact levels, uses the two-per-marked-level
count from MarkedSeedLevels, and keeps the first-level alternative disjoint.
The level order theorem is @Denyven's PR #45717, credited in the dependency.
No uniform bound on the binary exponent is asserted.
-/

namespace Erdos1052HigherLayers

private theorem valuation_one_of_dvd_not_square {N r : ℕ} (hN : N ≠ 0)
    (hr : r.Prime) (hd : r ∣ N) (hsq : ¬ r^2 ∣ N) : N.factorization r = 1 := by
  have hpos := hr.factorization_pos_of_dvd hN hd
  have hlt : N.factorization r < 2 := by
    by_contra! h
    exact hsq ((hr.pow_dvd_iff_le_factorization hN).mpr h)
  omega

private theorem mark_13_2 : ∃ r ∈ (level 13 2).primeFactors,
    r % 3 = 2 ∧ Odd ((level 13 2).factorization r) := by
  have hN : level 13 2 ≠ 0 := by
    have h := level_mod_three (by norm_num : Nat.Prime 13) (by decide) 2
    omega
  have hp : Nat.Prime 35153 := by norm_num
  have hd : 35153 ∣ level 13 2 := by decide +kernel
  have hsq : ¬ 35153^2 ∣ level 13 2 := by decide +kernel
  refine ⟨35153, Nat.mem_primeFactors.mpr ⟨hp,hd,hN⟩, by decide, ?_⟩
  rw [valuation_one_of_dvd_not_square hN hp hd hsq]
  decide

private theorem mark_13_3 : ∃ r ∈ (level 13 3).primeFactors,
    r % 3 = 2 ∧ Odd ((level 13 3).factorization r) := by
  have hN : level 13 3 ≠ 0 := by
    have h := level_mod_three (by norm_num : Nat.Prime 13) (by decide) 3
    omega
  have hp : Nat.Prime 2342003 := by norm_num
  have hd : 2342003 ∣ level 13 3 := by decide +kernel
  have hsq : ¬ 2342003^2 ∣ level 13 3 := by decide +kernel
  refine ⟨2342003, Nat.mem_primeFactors.mpr ⟨hp,hd,hN⟩, by decide, ?_⟩
  rw [valuation_one_of_dvd_not_square hN hp hd hsq]
  decide

/-- The first-level alternative from @Arokip's note #226317. -/
private theorem first_13_alternative {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hd : 13 ∣ padicValNat 2 n) : 2731 ∈ S ∨ 683 ∈ S := by
  have ht : 2731 ∈ n.primeFactors := seed_mem hn ha (by norm_num) (by decide) hd
    (by norm_num)
  by_cases hts : 2731 ∈ S
  · exact Or.inl hts
  have hsimple := simple_factorization hn hS ht (by decide) hts
  have hsrc : 683 ∣ 1 + 2731 ^ n.factorization 2731 := by rw [hsimple]; norm_num
  have hdiv := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_of_dvd_two_mul
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.cop2
      (by norm_num : Nat.Prime 683) (by decide))
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn ht hsrc)
  have hu := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 683),hdiv,hn.2.ne'⟩
  exact Or.inr (repeated_of_mod_three hn hS h3 ha hu (by decide) (by decide))

/-- The order of -2 modulo 683 cannot be a positive power of 13. -/
private theorem order_683_ne_13_power (j : ℕ) (hj : 0 < j) :
    orderOf (-2 : ZMod 683) ≠ 13^j := by
  have hpow : (-2 : ZMod 683)^682 = 1 := by decide +kernel
  have hd := orderOf_dvd_of_pow_eq_one hpow
  intro heq
  rw [heq] at hd
  have h13 : 13 ∣ 682 := (dvd_pow_self 13 (by omega : j ≠ 0)).trans hd
  norm_num at h13

/-- A concrete strengthening of the three-prime certificate in note #226317. -/
theorem five_repeated_of_13_pow_four {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hd : 13^4 ∣ padicValNat 2 n) : 5 ≤ S.card := by
  classical
  let t : Fin 2 → ℕ := fun i => i.val + 2
  have hinj : Function.Injective t := by
    intro i j h
    apply Fin.ext
    dsimp [t] at h
    omega
  have hatt : ∀ i, 13^(t i+1) ∣ padicValNat 2 n := by
    intro i
    apply (pow_dvd_pow 13 ?_).trans hd
    have hi := i.isLt
    dsimp [t]
    omega
  have hmark : ∀ i, ∃ r ∈ (level 13 (t i)).primeFactors,
      r % 3 = 2 ∧ Odd ((level 13 (t i)).factorization r) := by
    intro i
    fin_cases i
    · exact mark_13_2
    · exact mark_13_3
  have hd1 : 13 ∣ padicValNat 2 n := (dvd_pow_self 13 (by decide : 4 ≠ 0)).trans hd
  obtain ⟨x, hx, hxalt⟩ : ∃ x ∈ S, x = 2731 ∨ x = 683 := by
    rcases first_13_alternative hn hS h3 ha hd1 with h | h
    · exact ⟨2731,h,Or.inl rfl⟩
    · exact ⟨683,h,Or.inr rfl⟩
  have hb := two_per_marked_level_avoiding hn hS h3 ha (by norm_num : Nat.Prime 13)
    (by decide) t hinj hatt hmark {x} (by
      intro i y hy hy3
      have hyx : y = x := Finset.mem_singleton.mp hy
      subst y
      rcases hxalt with rfl | rfl
      · norm_num at hy3
      · exact order_683_ne_13_power (t i+1) (by omega))
  have hs := Finset.card_sdiff_add_card_inter S {x}
  have hi : (S ∩ {x}).card = 1 := by simp [hx]
  rw [hi] at hs
  norm_num at hb
  omega

end Erdos1052HigherLayers
