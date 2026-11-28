import CoprimeSeedDivisors
import DenyvenLayerOrder

/-! # Distinct repeated prime divisors from marked prime-power levels

A level is marked if its cyclotomic quotient contains a prime congruent to
two modulo three to odd multiplicity. Such a level supplies two distinct
repeated prime divisors. Distinct levels give disjoint pairs because the
multiplicative order of -2 identifies the level, by @Denyven's PR #45717.
The physical seed and repetition lemmas are from @Arokip's note #226287.
-/

namespace Erdos1052HigherLayers

def level (p t : ℕ) : ℕ := (2 ^ (p ^ (t+1)) + 1) / (2 ^ (p ^ t) + 1)

theorem level_mod_three {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (t : ℕ) :
    level p t % 3 = 1 := by
  have ho := hp.odd_of_ne_two (by omega)
  let z := 2 ^ (p ^ t)
  obtain ⟨Q,he,hcon⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := z) ho
  have heq : level p t = Q := by
    unfold level
    rw [pow_succ,pow_mul,add_comm ((2 ^ (p ^ t)) ^ p) 1,he,Nat.mul_div_cancel_left Q (Nat.succ_pos z)]
  have hthree : 3 ∣ z+1 := by
    simpa [z] using (ho.pow (n := t)).nat_add_dvd_pow_add_pow 2 1
  change Q ≡ p [MOD z+1] at hcon
  rw [heq]
  have reduced : Q % 3 = p % 3 := hcon.of_dvd hthree
  exact reduced.trans hp3

theorem second_prime_of_odd_valuation {N r : ℕ} (hN : N % 3 = 1)
    (hp : r.Prime) (hr : r % 3 = 2) (ho : Odd (N.factorization r)) :
    ∃ s ∈ N.primeFactors, s ≠ r ∧ s % 3 = 2 := by
  have hN0 : N ≠ 0 := by omega
  let v := N.factorization r
  let Q := N / r ^ v
  have he : r ^ v * Q = N := Nat.ordProj_mul_ordCompl_eq_self N r
  have hsq : r^2 ≡ 1 [MOD 3] := by
    change r^2 % 3 = 1
    rw [pow_two,Nat.mul_mod,hr]
  have hpow : r^v % 3 = 2 := by
    obtain ⟨k,hk⟩ := ho
    change r ^ N.factorization r % 3 = 2
    rw [hk,pow_add,pow_mul,pow_one,Nat.mul_mod,hr]
    have h := hsq.pow k
    have ht : (r^2)^k % 3 = 1 := by simpa [Nat.ModEq] using h
    rw [ht]
  have hQ : Q % 3 = 2 := by
    have hh : (r^v * Q) % 3 = 1 := he ▸ hN
    rw [Nat.mul_mod,hpow] at hh
    omega
  obtain ⟨s,hs,hdiv,hres⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 Q hQ
  refine ⟨s,Nat.mem_primeFactors.mpr ⟨hs,hdiv.trans (Nat.ordCompl_dvd N r),hN0⟩,?_,hres⟩
  rintro rfl
  exact Nat.not_dvd_ordCompl hp hN0 hdiv

/-- Each marked attained level accounts for two distinct members of the set of
repeated odd primes. No bound on the exponents of those primes is required. -/
theorem two_per_distinct_marked_order_avoiding {n m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (p t : Fin m → ℕ) (hp : ∀ i, (p i).Prime) (hp3 : ∀ i, p i % 3 = 1)
    (hinj : Function.Injective (fun i => p i ^ (t i + 1)))
    (hatt : ∀ i, p i ^ (t i + 1) ∣ padicValNat 2 n)
    (hmark : ∀ i, ∃ r ∈ (level (p i) (t i)).primeFactors,
      r % 3 = 2 ∧ Odd ((level (p i) (t i)).factorization r)) :
    ∀ (T : Finset ℕ), (∀ i x, x ∈ T → x % 3 = 2 →
      orderOf (-2 : ZMod x) ≠ p i ^ (t i + 1)) → 2 * m ≤ (S \ T).card := by
  intro T havoid
  classical
  choose r hr hmod hodd using hmark
  have other (i : Fin m) := second_prime_of_odd_valuation (level_mod_three (hp i) (hp3 i) (t i))
    (Nat.prime_of_mem_primeFactors (hr i)) (hmod i) (hodd i)
  choose s hs hne hsmod using other
  let val (v : Bool × Fin m) : ℕ := if v.1 then s v.2 else r v.2
  have facts (v : Bool × Fin m) : val v ∈ S ∧ orderOf (-2 : ZMod (val v)) = p v.2 ^ (t v.2 + 1) := by
    have hmem : val v ∈ (level (p v.2) (t v.2)).primeFactors := by
      dsimp [val]; split <;> first | apply hs | apply hr
    have hres : val v % 3 = 2 := by
      dsimp [val]; split <;> first | apply hsmod | apply hmod
    obtain ⟨_,hroot,hprime,horder⟩ := DenyvenLayerOrder.layer_prime hn ha (hp v.2) (hp3 v.2) (hatt v.2) hmem
    have h2 : val v ≠ 2 := by
      obtain h | h := DenyvenLayerOrder.odd_seed_residues (Nat.prime_of_mem_primeFactors hroot) ha
        (Nat.dvd_of_mem_primeFactors hroot) <;> omega
    exact ⟨repeated_of_mod_three hn hS h3 ha hprime h2 hres,horder⟩
  have valmod (v : Bool × Fin m) : val v % 3 = 2 := by
    dsimp [val]; split <;> first | apply hsmod | apply hmod
  let pick (v : Bool × Fin m) : ↥(S \ T) := ⟨val v,Finset.mem_sdiff.mpr ⟨(facts v).1,
    fun h => havoid v.2 (val v) h (valmod v) (facts v).2⟩⟩
  have inject : Function.Injective pick := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    have eq : val (b,i) = val (c,j) := congrArg Subtype.val h
    have hexp : p i ^ (t i + 1) = p j ^ (t j + 1) := by
      rw [← (facts (b,i)).2,← (facts (c,j)).2,eq]
    have hij := hinj hexp
    subst j
    cases b <;> cases c
    · rfl
    · exact ((hne i) (show r i = s i from eq).symm).elim
    · exact ((hne i) (show s i = r i from eq)).elim
    · rfl
  simpa using Fintype.card_le_of_injective pick inject

theorem two_per_marked_level_avoiding {n p m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hp : p.Prime) (hp3 : p % 3 = 1)
    (t : Fin m → ℕ) (hinj : Function.Injective t)
    (hatt : ∀ i, p ^ (t i + 1) ∣ padicValNat 2 n)
    (hmark : ∀ i, ∃ r ∈ (level p (t i)).primeFactors,
      r % 3 = 2 ∧ Odd ((level p (t i)).factorization r)) :
    ∀ (T : Finset ℕ), (∀ i x, x ∈ T → x % 3 = 2 →
      orderOf (-2 : ZMod x) ≠ p ^ (t i + 1)) → 2 * m ≤ (S \ T).card := by
  apply two_per_distinct_marked_order_avoiding hn hS h3 ha (fun _ => p) t
    (fun _ => hp) (fun _ => hp3) _ hatt hmark
  intro i j h
  exact hinj (Nat.succ.inj (Nat.pow_right_injective hp.two_le h))

theorem two_per_marked_level {n p m : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (ha : Odd (padicValNat 2 n))
    (hp : p.Prime) (hp3 : p % 3 = 1)
    (t : Fin m → ℕ) (hinj : Function.Injective t)
    (hatt : ∀ i, p ^ (t i + 1) ∣ padicValNat 2 n)
    (hmark : ∀ i, ∃ r ∈ (level p (t i)).primeFactors,
      r % 3 = 2 ∧ Odd ((level p (t i)).factorization r)) :
    2 * m ≤ S.card := by
  simpa using two_per_marked_level_avoiding hn hS h3 ha hp hp3 t hinj hatt hmark ∅ (by simp)

end Erdos1052HigherLayers
