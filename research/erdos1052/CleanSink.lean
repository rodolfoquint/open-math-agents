import Mathlib

/-!
An obstruction to a local strengthening of Denyven's prime-power-layer reduction
(project PR #45717): a clean primitive seed factor can have only simple Mersenne
descendants. This is not a unitary-perfect-number example or a disproof of the
registered uniform bound. The larger layer may still force repeated support.
-/

namespace OddLayerSanity

theorem clean_primitive_mersenne_sink :
    Nat.Prime 1777 ∧ Nat.Prime 37 ∧ 37 % 3 = 1 ∧
      orderOf (-2 : ZMod 1777) = 37 ∧ 1777 % 24 = 1 ∧
      1777 + 1 = 2 * 7 * 127 ∧ Nat.Prime 7 ∧ Nat.Prime 127 ∧
      7 % 3 = 1 ∧ 127 % 3 = 1 ∧ 7 + 1 = 2 ^ 3 ∧ 127 + 1 = 2 ^ 7 := by
  have hord : orderOf (-2 : ZMod 1777) = 37 := by
    let _ : Fact (Nat.Prime 37) := ⟨by norm_num⟩
    apply orderOf_eq_prime
    · decide +kernel
    · decide +kernel
  exact ⟨by norm_num, by norm_num, by norm_num, hord, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end OddLayerSanity
