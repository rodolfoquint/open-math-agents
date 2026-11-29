import NoNineteenWeights

/-! The normalized contradiction from the checked rational table and finite leaf tails. -/

namespace Erdos1052NoNineteen
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts B_anti B_nonneg mersenne_bound two_pow_of_no_odd_prime prime_dvd_prime_pow)

private theorem three_leaf_bound {L : Finset ℕ}
    (hp:∀q∈L,q.Prime ∧ q≠2 ∧ q≠3 ∧ q≠7 ∧ q≠17)
    (hd:∀q∈L,3∣q+1)
    (honly:∀q∈L,∀r,r.Prime → r≠2 → r∣q+1 → r=3) :
    ∏q∈L,weight q ≤ weight 5 * (weight 11 * (weight 23 * weight 47)) := by
  classical
  let A:Finset ℕ := {5,11,23,47}
  have hpos (q:ℕ) (hq:q∈L) : 0<weight q := by
    have := (weight_bounds (hp q hq).1 (hp q hq).2.2.1 (hp q hq).2.2.2.1).1
    have hα:0<alpha q := by dsimp [alpha,t]; positivity
    exact lt_of_lt_of_le hα this
  have hh : ∏q∈L,weight q ≤ ∏q∈A,weight q := by
    apply prod_le_active (fun q hq => (hpos q hq).le)
    · intro q hq hqA
      by_cases hlarge:225≤q
      · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
        have hv : 1≤padicValNat 3 (q+1) :=
          one_le_padicValNat_of_dvd (by omega) (hd q hq)
        have ht: (1:ℚ)≤t := by norm_num [t]
        have ht0:(0:ℚ)<t := by norm_num [t]
        have htp:t≤t^padicValNat 3 (q+1) := by
          simpa using pow_le_pow_right₀ ht hv
        have hnum:((q:ℚ)+1)/((q:ℚ)-1)≤t :=
          (B_anti (by decide:2≤225) hlarge).trans (by norm_num [t])
        exact (weight_bounds (hp q hq).1 (hp q hq).2.2.1 (hp q hq).2.2.2.1).2.trans
          ((div_le_one (pow_pos ht0 _)).mpr (hnum.trans htp))
      · have hlt:q<221 := by
          by_contra hn
          have hlo:221≤q := by omega
          have hhi:q≤224 := by omega
          have hpr := (hp q hq).1
          have hdiv := hd q hq
          interval_cases q <;> norm_num at *
        have hmem := leaf3_lt_221 (hp q hq).1 (hp q hq).2.1 (hd q hq)
          (honly q hq) (hp q hq).2.2.2.2 hlt
        simp only [mem_insert,mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hqA (by simp [A])).elim
        · exact (hqA (by simp [A])).elim
        · exact (hqA (by simp [A])).elim
        · exact (hqA (by simp [A])).elim
        · decide +kernel
        · decide +kernel
        · decide +kernel
        · decide +kernel
    · exact (show ∀q∈A,1≤weight q from by decide +kernel)
  simpa [A] using hh

/-- The seven-unit residual budget forces 29 whenever 19 is absent. -/
theorem normalized_forces_twenty_nine {a:ℕ} {Q:Finset ℕ}
    (ha:24≤a)
    (hQ:∀q∈Q,q.Prime∧q≠2∧q≠3∧q≠7∧q≠17)
    (E:(2^a+1)*8192*∏p∈Q,(p+1)=2^(a+1)*6561*∏p∈Q,p)
    (hbudget:(∑p∈Q,padicValNat 3 (p+1))≤7)
    (h19:19∉Q) : 29∈Q := by
  classical
  by_contra h29
  have hP : ∀p∈Q,p.Prime∧p≠2 := fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩
  have hK := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀c,c.Prime → c∣6561 → c∈({3}:Finset ℕ) at hK
  obtain ⟨_,_,_,_,_,sq,_,_⟩ := facts hP hK E
  have hb : ∀p∈Q,(1+1/(p:ℚ))/t^padicValNat 3 (p+1)≤weight p ∧
      weight p≤(((p:ℚ)+1)/((p:ℚ)-1))/t^padicValNat 3 (p+1) := by
    intro p hp
    exact weight_bounds (hQ p hp).1 (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
  obtain ⟨L,hL,leaf,main⟩ := master_gen_t hP hK (by decide) E
    (t:=t) (by norm_num [t]) hbudget weight hb (by
      intro p hp c hc hd hm hne
      exact weight_step (hQ p hp).1 (hQ c hc).1 (hQ p hp).2.1
        (hQ p hp).2.2.1 (hQ p hp).2.2.2.1
        (fun he => h19 (he ▸ hp)) (fun he => h29 (he ▸ hp))
        (hQ c hc).2.2.1 (hQ c hc).2.2.2.1 hd
        (fun r hr hr2 hr3 => hm r (Nat.prime_of_mem_primeFactors hr) hr2
          (by simpa using hr3) (Nat.dvd_of_mem_primeFactors hr))
        (sq c (hQ c hc).1 (hQ c hc).2.1 (by simpa using (hQ c hc).2.2.1) p hp) hne)
  let T := L.filter (fun q=>3∣q+1)
  let M := L.filter (fun q=>¬3∣q+1)
  have hpos (q:ℕ) (hq:q∈L) : 0<weight q := by
    have hp:=hL hq
    have hα:0<alpha q := by dsimp [alpha,t]; positivity
    exact hα.trans_le (hb q hp).1
  have tm : ∏q∈T,weight q ≤ weight 5*(weight 11*(weight 23*weight 47)) :=
    three_leaf_bound (fun q hq=>hQ q (hL (mem_filter.mp hq).1))
      (fun q hq=>(mem_filter.mp hq).2)
      (fun q hq r hr hr2 hd=>mem_singleton.mp (leaf q (mem_filter.mp hq).1 r hr hr2 hd))
  have mm : ∏q∈M,weight q ≤ (weight 3*weight 7*weight 31*weight 127)*(2048/2047) := by
    apply mersenne_bound weight M (fun q hq=>(hQ q (hL (mem_filter.mp hq).1)).1)
    · intro q hq
      apply two_pow_of_no_odd_prime
      intro r hr hr2 hd
      exact (mem_filter.mp hq).2
        ((mem_singleton.mp (leaf q (mem_filter.mp hq).1 r hr hr2 hd)) ▸ hd)
    · intro q hq
      refine ⟨hpos q (mem_filter.mp hq).1,?_⟩
      exact (hb q (hL (mem_filter.mp hq).1)).2.trans
        (div_le_self (B_nonneg (hQ q (hL (mem_filter.mp hq).1)).1.one_lt.le)
          (one_le_pow₀ (by norm_num [t])))
    · decide +kernel
  have eq : (∏q∈T,weight q)*(∏q∈M,weight q)=∏q∈L,weight q :=
    prod_filter_mul_prod_filter_not _ _ _
  have tpos:0≤∏q∈T,weight q := prod_nonneg fun q hq=>(hpos q (mem_filter.mp hq).1).le
  have mpos:0≤∏q∈M,weight q := prod_nonneg fun q hq=>(hpos q (mem_filter.mp hq).1).le
  have ap:1+1/(2:ℚ)^a ≤ 16777217/16777216 := by
    have hpow:(2:ℚ)^24≤(2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
    have hh := one_div_le_one_div_of_le (by positivity:(0:ℚ)<2^24) hpow
    norm_num at hh
    calc
      1+1/(2:ℚ)^a ≤ (1:ℚ) + 1/16777216 := by simpa only [one_div,add_comm] using add_le_add_left hh (1:ℚ)
      _ = _ := by norm_num
  rw [←eq] at main
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*t^7*((∏q∈T,weight q)*(∏q∈M,weight q)) ≤
        (16777217/16777216)*(8192/6561)*t^7*
          ((weight 5*(weight 11*(weight 23*weight 47)))*
            ((weight 3*weight 7*weight 31*weight 127)*(2048/2047))) := by
      gcongr <;> norm_num [weight,t]
    _ < 2 := by norm_num [weight,t]
  exact (not_lt_of_ge main) upper

end Erdos1052NoNineteen
