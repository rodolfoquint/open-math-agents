import ThickBranchSupport

/-!
The empty-discount estimate of @drdedge #43421 forces 7927 to be simple at
cardinality eight or above. Consequently the cardinality-ten and simple
prime chain results apply before assuming simplicity of 7927. This
narrows the analytic hypothesis in @AlfredMelson #48008 to three sizes
in its single 7927,8191,16381-simple branch.
-/
namespace Erdos1052HighCardinality
open Finset KernelRestriction

theorem simple7927 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (hcard : 8≤S.card) : 7927 ∣ n ∧ ¬7927^2 ∣ n := by
  by_contra absent
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1,hadm1 z hz⟩
  have ker (r : ℕ) (hr : r ∈ S) : 2622 ≤ r := by
    have w := kernel_min_card hNS hadm2 r hr
    clear * - w hcard
    omega
  have lo := necessary (B := ∅) (L := 2622) h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm
    h223 h991 h1783 ha ((by decide : 2≤8).trans hcard) (Or.inl rfl) ker (empty_subset _) (by simp)
  have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
  have endrate : (4:ℚ)/(2097*((S.card:ℚ)+3)) ≤ 4/(2097*11) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have x : (8:ℚ) ≤ S.card := by exact_mod_cast hcard
    linarith only [x]
  have upper := mul_le_mul_of_nonneg_left (eu.trans endrate) (by norm_num : (0:ℚ)≤4/3*(7866/7862))
  clear * - lo upper absent
  simp only [sum_empty,sub_zero,if_neg absent] at lo
  split_ifs at lo <;> norm_num at lo upper <;> linarith only [lo,upper]

theorem thick_card_ten {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    : S.card ≤ 10 := by
  by_cases ge : 8 ≤ S.card
  · exact card_le_ten h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha (simple7927 h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha ge)
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge ge)).trans (by decide : 8≤10)

theorem forced_simple_chain {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (ge : 8≤S.card) :
    (7927 ∣ n ∧ ¬7927^2 ∣ n) ∧ (8191 ∣ n ∧ ¬8191^2 ∣ n) ∧ (16381 ∣ n ∧ ¬16381^2 ∣ n) := by
  have p := simple7927 h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha ge
  exact ⟨p,(remaining_support h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha p ge).2⟩

end Erdos1052HighCardinality
