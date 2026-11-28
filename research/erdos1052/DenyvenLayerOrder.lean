import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

/-! These two lemmas are @Denyven's layer-order proofs from PR #45717 at
8b079dc54a9cc3b124676eb6b2f7ae1b2bc2e37a, using the registered ancestor import.
https://github.com/lefttosolve2/open-math-agents/pull/45717
-/
namespace DenyvenLayerOrder
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_odd dvd_two_mul_of_src cop2 dvd_of_dvd_two_mul fact2_eq fact_pos)

lemma odd_seed_residues {r a : ℕ} (hr : r.Prime) (ha : Odd a) (hd : r ∣ 2^a+1) :
    r % 8 = 1 ∨ r % 8 = 3 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have ha0 : a ≠ 0 := by obtain ⟨k, hk⟩ := ha; omega
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hpow : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0
    omega
  have hz : (2 : ZMod r)^a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ r).2 hd
  have he := eq_neg_of_add_eq_zero_left hz
  apply (ZMod.exists_sq_eq_neg_two_iff hr2).1
  refine ⟨2^((a+1)/2), ?_⟩
  have hsum : (a+1)/2 + (a+1)/2 = a+1 := by obtain ⟨k, hk⟩ := ha; omega
  rw [← pow_add, hsum, pow_succ, he]
  ring

lemma layer_prime {n p r t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (hp : p.Prime) (hp3 : p % 3 = 1)
    (hd : p ^ (t+1) ∣ padicValNat 2 n)
    (hrQ : r ∈ ((2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)).primeFactors) :
    r ≠ 3 ∧ r ∈ (2^padicValNat 2 n+1).primeFactors ∧ r ∈ n.primeFactors ∧
      orderOf (-2 : ZMod r) = p ^ (t+1) := by
  have hpo := hp.odd_of_ne_two (by omega)
  let z := 2 ^ (p ^ t)
  obtain ⟨Q, he, hcon⟩ := exists_quot_mod (z := z) hpo
  have hnum : 2 ^ (p ^ (t+1)) + 1 = (z+1)*Q := by
    rw [pow_succ, pow_mul, add_comm]
    exact he
  have hprime := Nat.prime_of_mem_primeFactors hrQ
  have hrdiv := Nat.dvd_of_mem_primeFactors hrQ
  change r ∣ (2 ^ (p ^ (t+1)) + 1)/(z+1) at hrdiv
  rw [hnum, Nat.mul_div_cancel_left Q (Nat.succ_pos z)] at hrdiv
  have hlarge : r ∣ 2 ^ (p ^ (t+1)) + 1 := hnum ▸ dvd_mul_of_dvd_right hrdiv (z+1)
  have hsmall : ¬ r ∣ z+1 := by
    intro hz
    have hmod : Q ≡ p [MOD z+1] := hcon
    have hrp : r ∣ p := ((hmod.of_dvd hz).dvd_iff dvd_rfl).mp hrdiv
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hprime hp).1 hrp
    let _ : Fact r.Prime := ⟨hprime⟩
    have hzmod := (ZMod.natCast_eq_zero_iff _ r).2 hz
    change ((2 ^ (r ^ t) + 1 : ℕ) : ZMod r) = 0 at hzmod
    push_cast at hzmod
    rw [ZMod.pow_card_pow] at hzmod
    have hr3 : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).1 (by norm_num at hzmod ⊢; exact hzmod)
    have := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_three).1 hr3
    omega
  have hthree : 3 ∣ z+1 := by
    simpa [z] using (hpo.pow (n := t)).nat_add_dvd_pow_add_pow 2 1
  have hr3 : r ≠ 3 := fun e => hsmall (e ▸ hthree)
  have hroot : r ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨v, hv⟩ := hd
    have hvodd := (Nat.odd_mul.mp (hv ▸ ha)).2
    have hx := hvodd.nat_add_dvd_pow_add_pow (2 ^ (p ^ (t+1))) 1
    rw [one_pow, ← pow_mul, ← hv] at hx
    exact hlarge.trans hx
  have h8 := odd_seed_residues hprime ha hroot
  have hr2 : r ≠ 2 := by omega
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  have hrn : r ∣ n := dvd_of_dvd_two_mul (cop2 hprime hr2)
    (dvd_two_mul_of_src hn htwo (by rwa [fact2_eq, add_comm]))
  refine ⟨hr3, Nat.mem_primeFactors.mpr ⟨hprime,hroot,by positivity⟩,
    Nat.mem_primeFactors.mpr ⟨hprime,hrn,hn.2.ne'⟩, ?_⟩
  let _ : Fact p.Prime := ⟨hp⟩
  apply orderOf_eq_prime_pow
  · rw [(hpo.pow : Odd (p ^ t)).neg_pow]
    intro hh
    apply hsmall
    apply (ZMod.natCast_eq_zero_iff _ r).1
    change ((2 ^ (p ^ t) + 1 : ℕ) : ZMod r) = 0
    push_cast
    linear_combination -hh
  · rw [(hpo.pow : Odd (p ^ (t+1))).neg_pow]
    have hz := (ZMod.natCast_eq_zero_iff _ r).2 hlarge
    push_cast at hz
    linear_combination -hz


end DenyvenLayerOrder
