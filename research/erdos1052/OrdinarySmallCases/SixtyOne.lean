import OrdinarySmallCases.Common

/-!
# Ordinary repeated prime 61

For an actual unitary perfect number whose only repeated odd prime is 61,
the ordinary residue a % 4 = 2 implies a <= 21. There is no divisibility or
parity assumption on the repeated-prime exponent beyond the physical exponent
being at least two.

@aroth01's PR #45160, commit 71d3be9bd262373af82f548bde621c0ccc6600a5,
already reports a native exact search closing this case. This module supplies
an attributed compact kernel certificate, not a new mathematical discovery.
The three-regime argument follows @aroth01 and @jerryttuyan; the common weight
helpers and their upstream sources are documented in Common.lean.
The terminal exceptions are 487 and 1951, with cutoffs 8 and 8. The parent of the retained terminal 487 is at least 15583.
-/

namespace SixtyOne
open OrdinarySmallCases
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxHeartbeats 2000000 in

theorem amod4_z61 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 61 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 61 ^ e * ∏ p ∈ P, p)
    (hzP : 61 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 2 ≤ e) : False := by
  classical
  have hz : Nat.Prime 61 := by norm_num
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 61 ^ e → c ∈ ({61} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have hfar487 : ∀ i j : ℕ, (487 * (2 ^ i * 61 ^ j) - 1).Prime →
      15583 ≤ 487 * (2 ^ i * 61 ^ j) - 1 :=
    far_of_small (i0 := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun i hi => by interval_cases i <;> norm_num)
  have hfin : ∀ C : ℚ, 0 ≤ C → C ≤ (67108864 / 33683385 : ℚ) →
      (∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 61) ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 61 ^ e : ℕ) : ℚ) / ((61 ^ e : ℕ) : ℚ)) *
          (C * ((7808 / 7791) * ∏ x ∈ (L.filter (fun x => 61 ∣ x + 1)).filter (fun x => ¬ x = 487),
            (((x : ℚ) + 1) / ((x : ℚ) - 1))))) → False := by
    rintro C hC0 hC ⟨L, hLP, hleaf, hmain⟩
    have hZ := zleaves_two_exceptions (s := 8) (s2 := 8) (q0 := 487) (q1 := 1951) hz (by norm_num) (by norm_num)
      (fun k hk1 hk8 hp => by
        interval_cases k <;> first | (norm_num at hp; done) | norm_num)
      (fun k hk1 hk8 => by interval_cases k <;> norm_num)
      (fun x hx => hP x (hLP hx)) hleaf
    apply table_close hm hmain (by positivity) (kk_le (by norm_num) (le_refl 61) he) hC0
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 7808 / 7791)
        (Finset.prod_nonneg fun x hx =>
          B_nonneg (hP x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le))
      (mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℚ) ≤ 7808 / 7791))
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by norm_num)) (by norm_num)) (by norm_num)
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    by_cases h31 : 31 ∈ P
    · exact kill_7_13_31 hP hz E h3P h5P h7 h13 h31
    · by_cases h103 : 103 ∈ P
      · by_cases h127 : 127 ∈ P
        · exact kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127
        · exact hfin _ (by norm_num) (by norm_num)
            (table_master_q823 hP hz (by norm_num) E hzP h5P h5c
              (8 / 7 * (14 / 13 * (3328 / 3291))) (14 / 13 * (3328 / 3291)) 1
              (31 / 30) (3328 / 3291) 1 (3296 / 3291)
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, by norm_num⟩))⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h103, by norm_num⟩))⟩⟩
              ⟨le_refl _, fun h => absurd h h31⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (by norm_num))⟩⟩
              ⟨le_refl _, fun h => absurd h h127⟩
              (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              (q0 := 487) (Nq := 15583) (by norm_num) (by norm_num) (7808 / 7791)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar487 (by norm_num))
      · exact hfin _ (by norm_num) (by norm_num)
          (table_master_q823 hP hz (by norm_num) E hzP h5P h5c
            (8 / 7 * (14 / 13 * (884 / 882))) (14 / 13 * (884 / 882)) 1
            (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062)) (3296 / 3291)
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, le_refl _⟩))⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h103, le_refl _⟩))⟩⟩
            ⟨le_refl _, fun h => absurd h h31⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
            (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (q0 := 487) (Nq := 15583) (by norm_num) (by norm_num) (7808 / 7791)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar487 (by norm_num))
  · exact hfin _ (by norm_num) (by norm_num)
      (table_master_q823 hP hz (by norm_num) E hzP h5P h5c
        (8 / 7 * (182 / 180)) 1 (16 / 15)
        (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062)) (3296 / 3291)
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
        ⟨le_refl _, fun h => absurd h h13⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (q0 := 487) (Nq := 15583) (by norm_num) (by norm_num) (7808 / 7791)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar487 (by norm_num))

theorem ordinary_sixty_one_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 61)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 61 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 61 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 61 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 61).mpr rfl).2.2
  have hzP : 61 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({61} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 61)
  exact amod4_z61 hP E hzP hm4 (by omega) he2


end SixtyOne
