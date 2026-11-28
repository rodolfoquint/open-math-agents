import OrdinarySmallCases.Common

/-!
# Ordinary repeated prime 71

For an actual unitary perfect number whose only repeated odd prime is 71,
the ordinary residue a % 4 = 2 implies a <= 21. There is no divisibility or
parity assumption on the repeated-prime exponent beyond the physical exponent
being at least two.

@aroth01's PR #45160, commit 71d3be9bd262373af82f548bde621c0ccc6600a5,
already reports a native exact search closing this case. This module supplies
an attributed compact kernel certificate, not a new mathematical discovery.
The three-regime argument follows @aroth01 and @jerryttuyan; the common weight
helpers and their upstream sources are documented in Common.lean.
The terminal exception is 283, with cutoffs 13 and 4. Its retained parent is at least 36223.
-/

namespace SeventyOne
open OrdinarySmallCases
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxHeartbeats 2000000 in

theorem amod4_z71 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 71 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 71 ^ e * ∏ p ∈ P, p)
    (hzP : 71 ∉ P) (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 2 ≤ e) : False := by
  classical
  have hz : Nat.Prime 71 := by norm_num
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by norm_num) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 71 ^ e → c ∈ ({71} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have hfar283 : ∀ i j : ℕ, (283 * (2 ^ i * 71 ^ j) - 1).Prime →
      36223 ≤ 283 * (2 ^ i * 71 ^ j) - 1 :=
    far_of_small (i0 := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (fun i hi => by interval_cases i <;> norm_num)
  have hfin : ∀ C : ℚ, 0 ≤ C → C ≤ (67108864 / 33683385 : ℚ) →
      (∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 71) ∧
        (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + 71 ^ e : ℕ) : ℚ) / ((71 ^ e : ℕ) : ℚ)) *
          (C * ((18176 / 18111) * ∏ x ∈ (L.filter (fun x => 71 ∣ x + 1)).filter (fun x => ¬ x = 283),
            (((x : ℚ) + 1) / ((x : ℚ) - 1))))) → False := by
    rintro C hC0 hC ⟨L, hLP, hleaf, hmain⟩
    have hZ := zleaves_except2 (s := 13) (s2 := 4) (q0 := 283) hz (by norm_num)
      (fun k hk1 hk13 hp => by
        by_cases hk : k = 2
        · subst hk; norm_num
        · exfalso; interval_cases k <;> first | omega | (norm_num at hp))
      (fun k hk1 hk4 => by interval_cases k <;> norm_num)
      (fun x hx => hP x (hLP hx)) hleaf
    apply table_close hm hmain (by positivity) (kk_le (by norm_num) (le_refl 71) he) hC0
      (mul_nonneg (by norm_num : (0 : ℚ) ≤ 18176 / 18111)
        (Finset.prod_nonneg fun x hx =>
          B_nonneg (hP x (hLP (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1)).1.one_lt.le))
      (mul_le_mul_of_nonneg_left hZ (by norm_num : (0 : ℚ) ≤ 18176 / 18111))
    have hn : (1 + 1 / (2 : ℚ) ^ 22) * (((1 + 71 ^ 2 : ℕ) : ℚ) / ((71 ^ 2 : ℕ) : ℚ)) *
        ((67108864 / 33683385) * ((18176 / 18111) *
          (((71 : ℚ) ^ 3 / ((71 : ℚ) ^ 3 - 3)) *
            ((((2 ^ 4 * 71 ^ 2 : ℕ) : ℚ) / (((2 ^ 4 * 71 ^ 2 : ℕ) : ℚ) - 2)) *
              (((2 ^ 13 * 71 : ℕ) : ℚ) / (((2 ^ 13 * 71 : ℕ) : ℚ) - 2)))))) < 2 := by norm_num
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (by norm_num)) (by norm_num)) hn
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
              (q0 := 283) (Nq := 36223) (by norm_num) (by norm_num) (18176 / 18111)
              (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar283 (by norm_num))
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
            (q0 := 283) (Nq := 36223) (by norm_num) (by norm_num) (18176 / 18111)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar283 (by norm_num))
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
        (q0 := 283) (Nq := 36223) (by norm_num) (by norm_num) (18176 / 18111)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hfar283 (by norm_num))

theorem ordinary_seventy_one_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 71)
    (hm4 : padicValNat 2 n % 4 = 2) : padicValNat 2 n ≤ 21 := by
  by_contra hgt
  have hz : Nat.Prime 71 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 71 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 : 2 ≤ n.factorization 71 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 71).mpr rfl).2.2
  have hzP : 71 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({71} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (Finset.mem_singleton_self 71)
  exact amod4_z71 hP E hzP hm4 (by omega) he2


end SeventyOne
