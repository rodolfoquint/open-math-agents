import Exceptional257

/-! # Bounds from a small binary exponent

Each remaining simple odd prime uses at least one unit of binary valuation.
A repeated odd Fermat seed must also have a simple supplier. The abundance
bound combines these constraints with lower bounds on the remaining primes.
The rational product identity is from @jflee88's PR #44660. The valuation
argument uses the exhaustion lemma from @RubberDuckDebug316's PR #45724.
-/

namespace SmallDyadic

theorem balance {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith


theorem budget {a e z k : ℕ} {P A : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (hz : z.Prime) (hz2 : z≠2)
    (E : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p))
    (hA : A⊆P) (hk : 2^k ∣ ∏ p∈A,(p+1)) : k+(P \ A).card ≤ a := by
  by_contra h
  apply ExceptionalFiveBranch.exhausted_core hP hz hz2 (A:=P) (by rfl) _ E
  have he : 2^(P \ A).card ∣ ∏ p∈P \ A,(p+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd (s:=P \ A) _ _ fun p hp =>
      ((hP p (Finset.mem_sdiff.mp hp).1).1.odd_of_ne_two
        (hP p (Finset.mem_sdiff.mp hp).1).2).add_one.two_dvd
  have hd := mul_dvd_mul he hk
  rw [Finset.prod_sdiff hA (f:=fun p : ℕ => p+1)] at hd
  exact (pow_dvd_pow 2 (by omega : a+1≤(P \ A).card+k)).trans (by rwa [pow_add])

theorem upper {a e z L c : ℕ} {P A : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (hz : z.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p))
    (he : 2≤e) (hA : A⊆P) (hL : 0<L) (hmin : ∀p∈P \ A,L≤p)
    (hcard : (P \ A).card≤c) :
    (2:ℚ)≤(1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^2)*(∏p∈A,(1+1/(p:ℚ)))*(1+1/(L:ℚ))^c := by
  have pos : (0:ℚ)<z := by exact_mod_cast hz.pos
  have z1 : (1:ℚ)≤z := by exact_mod_cast hz.one_le
  have pK : ((1+z^e : ℕ):ℚ) / ((z^e : ℕ):ℚ) ≤ 1+1/(z:ℚ)^2 := by
    push_cast
    rw [add_div,div_self (pow_ne_zero _ pos.ne')]
    linarith [one_div_le_one_div_of_le (by positivity : (0:ℚ)<(z:ℚ)^2) (pow_le_pow_right₀ z1 he)]
  have rest : (∏ p∈P \ A, (1 + 1/(p:ℚ))) ≤ (1+1/(L:ℚ))^c := by
    calc
      _ ≤ ∏ _p∈P \ A, (1+1/(L:ℚ)) := Finset.prod_le_prod (fun _ _ => by positivity) (fun p hp =>
        add_le_add_right (one_div_le_one_div_of_le (show (0:ℚ)<L by exact_mod_cast hL) (show (L:ℚ)≤p by exact_mod_cast hmin p hp)) 1)
      _ = (1+1/(L:ℚ))^(P \ A).card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hcard
  calc
    (2:ℚ) = _ := (balance hP (pow_pos hz.pos e) E).symm
    _ ≤ (1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^2)*(∏p∈P,(1+1/(p:ℚ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pK (by positivity)) (by positivity)
    _ = ((1+1/(2:ℚ)^a)*(1+1/(z:ℚ)^2)*(∏p∈A,(1+1/(p:ℚ)))) *
        ∏p∈P \ A,(1+1/(p:ℚ)) := by
      rw [← Finset.prod_sdiff hA (f:= fun p : ℕ => 1+1/(p:ℚ))]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left rest (by positivity)

theorem seed_only_once {a e z : ℕ} {P : Finset ℕ} (_hP : ∀ p∈P, p.Prime ∧ p≠2)
    (hz : z.Prime)
    (E : (2^a+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(a+1)*z^e*(∏ p∈P,p))
    (he : 2≤e) (hseed : 2^a+1=z) : ∃r∈P,z∣r+1 := by
  have hd : z^2 ∣ (2^a+1)*(1+z^e)*(∏ p∈P,(p+1)) := by
    rw [E]
    exact ((pow_dvd_pow z he).mul_left _).mul_right _
  rw [hseed,pow_two,mul_assoc] at hd
  have h := Nat.dvd_of_mul_dvd_mul_left hz.pos hd
  rcases hz.dvd_mul.mp h with hk | hp
  · exact (hz.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self z (by omega : e≠0))).mp hk)).elim
  · exact (Prime.dvd_finsetProd_iff hz.prime _).mp hp

end SmallDyadic
