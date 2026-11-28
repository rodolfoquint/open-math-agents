import CurioSAIExceptional257

/-! The H2 type below is copied from @albertmorenos’s pending PR #47647 at
e57ff5c69be649d5f3b31dcfdfa4149f989614a6. The six-prime theorem is by @parton69 (CurioSAI Lab). -/
namespace PendingNo223

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    n.factorization 257 % 32 = 0 →
    padicValNat 2 n % 16 = 8 →
    24 ≤ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n → 19 ∣ n → 31 ∣ n →
    ¬ 37 ∣ n → ¬ 61 ∣ n → ¬ 127 ∣ n → ¬ 151 ∣ n → ¬ 223 ∣ n →
    padicValNat 2 n ≤ A

theorem bound : H2 := by
  refine ⟨0, ?_⟩
  intro n hn hs _ _ ha _ _ _ _ _ _ _ _ _ _ h223
  obtain ⟨_,_,_,_,_,_,h⟩ := OMA.UnitaryForest.forced257 hn hs ha
  exact (h223 h).elim

end PendingNo223
