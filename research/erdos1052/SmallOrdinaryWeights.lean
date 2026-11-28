import OrdinaryWeightTable

/-! # Excluding initial terminal primes for the ordinary weight table

These explicit bounds use the registered balance and the weight table
of @jflee88's PR #44660. For each listed base the first s candidate
terminal factors are composite, and an exact rational bound suffices.
-/

namespace OrdinaryWeightTable

private theorem block0 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n % 4 = 2)
    (hcase : z ∈ ({43, 59, 67, 73, 101, 107} : Finset ℕ)) : padicValNat 2 n ≤ 21 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcase
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · apply ordinary_skip_bound (s:=6) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=5) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=4) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=4) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=3) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=3) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
private theorem block1 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n % 4 = 2)
    (hcase : z ∈ ({109, 113, 127, 149, 151, 167} : Finset ℕ)) : padicValNat 2 n ≤ 21 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcase
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · apply ordinary_skip_bound (s:=3) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=3) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=3) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=3) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=3) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=3) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
private theorem block2 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n % 4 = 2)
    (hcase : z ∈ ({179, 181, 191, 193, 223, 233} : Finset ℕ)) : padicValNat 2 n ≤ 21 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcase
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
private theorem block3 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n % 4 = 2)
    (hcase : z ∈ ({239, 241, 251, 257, 277, 283} : Finset ℕ)) : padicValNat 2 n ≤ 21 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcase
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
private theorem block4 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n % 4 = 2)
    (hcase : z ∈ ({313, 349, 373, 397, 409, 421} : Finset ℕ)) : padicValNat 2 n ≤ 21 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcase
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
  · apply ordinary_skip_bound (s:=2) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k <;> norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=1) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k
      norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=1) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k
      norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=1) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k
      norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=1) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k
      norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=1) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k
      norm_num
    · norm_num [weightCap]
private theorem block5 {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n % 4 = 2)
    (hcase : z ∈ ({433, 457, 463, 487} : Finset ℕ)) : padicValNat 2 n ≤ 21 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcase
  rcases hcase with rfl | rfl | rfl | rfl
  · apply ordinary_skip_bound (s:=1) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k
      norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=1) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k
      norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=1) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k
      norm_num
    · norm_num [weightCap]
  · apply ordinary_skip_bound (s:=1) hn (by norm_num) (by decide) hs ha
    · intro k hk hle
      interval_cases k
      norm_num
    · norm_num [weightCap]

/-- These repeated primes all force a binary exponent at most 21 in
the ordinary class a ≡ 2 mod 4. -/
theorem bounded_ordinary_cores {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n % 4 = 2)
    (hcase : z ∈ ({43, 59, 67, 73, 101, 107, 109, 113, 127, 149, 151, 167, 179, 181, 191, 193, 223, 233, 239, 241, 251, 257, 277, 283, 313, 349, 373, 397, 409, 421, 433, 457, 463, 487} : Finset ℕ)) : padicValNat 2 n ≤ 21 := by
  by_cases h0 : z ∈ ({43, 59, 67, 73, 101, 107} : Finset ℕ)
  · exact block0 hn hs ha h0
  by_cases h1 : z ∈ ({109, 113, 127, 149, 151, 167} : Finset ℕ)
  · exact block1 hn hs ha h1
  by_cases h2 : z ∈ ({179, 181, 191, 193, 223, 233} : Finset ℕ)
  · exact block2 hn hs ha h2
  by_cases h3 : z ∈ ({239, 241, 251, 257, 277, 283} : Finset ℕ)
  · exact block3 hn hs ha h3
  by_cases h4 : z ∈ ({313, 349, 373, 397, 409, 421} : Finset ℕ)
  · exact block4 hn hs ha h4
  apply block5 hn hs ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at *
  tauto

/-- Combining the weight bound with the small-exponent exhaustion excludes
the listed repeated prime bases from the entire ordinary branch. -/
theorem excluded_ordinary_cores {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n % 4 = 2)
    (hcase : z ∈ ({43, 59, 67, 73, 101, 107, 109, 113, 127, 149, 151, 167, 179, 181, 191, 193, 223, 233, 239, 241, 251, 257, 277, 283, 313, 349, 373, 397, 409, 421, 433, 457, 463, 487} : Finset ℕ)) : False := by
  have hz := ((hs z).mpr rfl).1
  have hlow : 17 ≤ z := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcase
    omega
  exact ordinary_small_exponent_impossible hn hz (by omega) (by omega) (by omega) hs ha
    (bounded_ordinary_cores hn hs ha hcase)

end OrdinaryWeightTable
