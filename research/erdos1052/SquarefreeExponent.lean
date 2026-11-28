import Mathlib

/-! # Coprimality of an odd exponent with a squarefree power-plus-one

A common prime divisor descends through Fermat's theorem and then lifts to a square divisor
by the odd-prime lifting-the-exponent theorem. No unitary-perfect-number hypotheses are used.
-/
namespace OrdinarySeedLifting

theorem coprime_exponent_of_squarefree_pow_add_one {b m : ℕ} (hm : Odd m)
    (hs : Squarefree (b ^ m + 1)) : Nat.Coprime m (b ^ m + 1) := by
  apply Nat.coprime_of_dvd
  intro p hp hpm hpn
  let : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hm.of_dvd_nat hpm
  obtain ⟨k, hk⟩ := hpm
  have hk' : m = k * p := by simpa [Nat.mul_comm] using hk
  have hlow : p ∣ b ^ k + 1 := by
    apply (ZMod.natCast_eq_zero_iff (b ^ k + 1) p).mp
    have h := (ZMod.natCast_eq_zero_iff (b ^ m + 1) p).mpr hpn
    have hx : ((b : ZMod p) ^ k) ^ p + 1 = 0 := by
      simpa [hk', pow_mul] using h
    simpa only [ZMod.pow_card, Nat.cast_add, Nat.cast_pow, Nat.cast_one] using hx
  have hnot : ¬p ∣ b ^ k := by
    intro hd
    have hp1 : p ∣ 1 := by simpa using Nat.dvd_sub hlow hd
    exact hp.not_dvd_one hp1
  have hv := padicValNat.pow_add_pow (x := b ^ k) (y := 1) hpodd
    (by simpa using hlow) hnot hpodd
  have hbase : 1 ≤ padicValNat p (b ^ k + 1) :=
    one_le_padicValNat_of_dvd (by omega) hlow
  have hvalue : padicValNat p (b ^ m + 1) = padicValNat p (b ^ k + 1) + 1 := by
    simpa [← pow_mul, ← hk', padicValNat_self] using hv
  have hsquare : p ^ 2 ∣ b ^ m + 1 := by
    apply (padicValNat_dvd_iff_le (by omega)).mpr
    omega
  exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by simpa [pow_two] using hsquare)

theorem coprime_exponent_of_squarefree_four_pow_add_one {m : ℕ} (hm : Odd m)
    (hs : Squarefree (4 ^ m + 1)) : Nat.Coprime m (4 ^ m + 1) :=
  coprime_exponent_of_squarefree_pow_add_one hm hs

end OrdinarySeedLifting
