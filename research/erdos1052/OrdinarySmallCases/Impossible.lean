import OrdinarySmallCases.All
import OrdinaryWeightTable

/-!
# Complete ordinary-branch exclusions for repeated primes 61 and 71

The large-exponent certificates are in SixtyOne and SeventyOne, with credit to
@aroth01's search reported in #45160 and the upstream weight-table authors.
The remaining exponents are excluded by
`OrdinaryWeightTable.ordinary_small_exponent_impossible` from the published
research module at commit 2e96b7b050eef9b3e046cad5ad8fdd9f4cfe2760.
That lemma uses the ordinary seed/divisor-class argument in LowFermatSupport,
which credits the Aurifeuillean proof in #34025 and the registered balance
lemmas of @adammcarter.

The final two theorems reproduce the pending #46738 H2 and H3 propositions
verbatim. They do not declare a registered target namespace: that reduction
is still pending and shares its proposed R1 label with #45160.
-/

namespace SixtyOne

theorem ordinary_sixty_one_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 61)
    (ha : padicValNat 2 n % 4 = 2) : False := by
  exact OrdinaryWeightTable.ordinary_small_exponent_impossible hn
    (by norm_num : Nat.Prime 61) (by norm_num) (by norm_num) (by norm_num)
    hs ha (ordinary_sixty_one_bound hn hs ha)

end SixtyOne

namespace SeventyOne

theorem ordinary_seventy_one_impossible {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 71)
    (ha : padicValNat 2 n % 4 = 2) : False := by
  exact OrdinaryWeightTable.ordinary_small_exponent_impossible hn
    (by norm_num : Nat.Prime 71) (by norm_num) (by norm_num) (by norm_num)
    hs ha (ordinary_seventy_one_bound hn hs ha)

end SeventyOne

namespace OrdinarySmallCases

theorem pending46738_H2 :
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → z = 61 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → False := by
  intro n hn z _ hz hs _ _ _ ha
  subst z
  exact SixtyOne.ordinary_sixty_one_impossible hn hs ha

theorem pending46738_H3 :
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → z = 71 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 → False := by
  intro n hn z _ hz hs _ _ _ ha
  subst z
  exact SeventyOne.ordinary_seventy_one_impossible hn hs ha

end OrdinarySmallCases
