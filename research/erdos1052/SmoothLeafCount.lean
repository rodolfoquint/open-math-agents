import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-!
# Counting seed primes by the two valuations of terminal successors

The simple-prime closure, unique-source lemmas and child selection are due
to @Dugongue and @adammcarter in the registered Graham path proof. For
one-dimensional Mersenne counts see @intellicoins1 (#49834) and @drdedge
(#49716), and for direct ternary leaves see desk notes #201637–201744.
Here distinct terminal primes give
distinct pairs of valuations of their successor at 2 and at 3.
-/

namespace Erdos1052SmoothLeaves
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Simple primes dividing either nonsimple component's successor. -/
def roots (a e : ℕ) (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun p => p ∣ 2^a+1 ∨ p ∣ 1+3^e)

/-- A prime is terminal if the only odd prime allowed in its successor is 3. -/
def terminal (P : Finset ℕ) : Finset ℕ :=
  P.filter (fun q => (q+1).primeFactors ⊆ {2,3})

theorem roots_card_le_terminal {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+3^e)*∏ p ∈ P,(p+1) = 2^(a+1)*3^e*∏ p ∈ P,p) :
    (roots a e P).card ≤ (terminal P).card := by
  classical
  obtain ⟨step,_,unique,seedUsed,_,_,_,coreUsed⟩ := facts hP
    (prime_dvd_prime_pow (e:=e) Nat.prime_three) E
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset ℕ)
  have hgood (p : ℕ) (hm : p ∈ P \ terminal P) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ ({3} : Finset ℕ) := by
    apply (hg p).2.2.1
    intro one
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hm
    apply hn
    refine mem_filter.mpr ⟨hp,?_⟩
    intro q hq
    by_cases hq2 : q = 2
    · simp [hq2]
    · have h := (hg p).2.1 one q (Nat.prime_of_mem_primeFactors hq) hq2
          (Nat.dvd_of_mem_primeFactors hq)
      simp only [mem_singleton] at h
      simp [h]
  have lower : (P \ terminal P).card ≤ (P \ roots a e P).card := by
    apply card_le_card_of_injOn g
    · intro p hp
      obtain ⟨prime,h2,h3⟩ := hgood p hp
      have hm := (mem_sdiff.mp hp).1
      have hd := (hg p).1
      refine mem_sdiff.mpr ⟨step _ prime h2 h3 p hm hd, ?_⟩
      intro hr
      rcases (mem_filter.mp hr).2 with hs | hc
      · exact seedUsed _ prime h2 h3 hs p hm hd
      · exact coreUsed _ prime h2 h3 hc p hm hd
    · intro p hp q hq eq
      obtain ⟨prime,h2,h3⟩ := hgood p hp
      exact unique _ prime h2 h3 p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1
        (hg p).1 (eq ▸ (hg q).1)
  have ht : terminal P ⊆ P := filter_subset _ _
  have hr : roots a e P ⊆ P := filter_subset _ _
  have et := card_sdiff_add_card_eq_card ht
  have er := card_sdiff_add_card_eq_card hr
  omega

def two (q : ℕ) := (q+1).factorization 2
def three (q : ℕ) := (q+1).factorization 3
def cost (q : ℕ) := two q + three q

theorem complete_profile {P : Finset ℕ} {q : ℕ} (hq : q ∈ terminal P) :
    q+1 = 2^(two q) * 3^(three q) := by
  obtain ⟨i,j,h⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=3) (M:=q+1) (by omega)
    (fun c hc hc2 hd => by
      have hm := (mem_filter.mp hq).2 (Nat.mem_primeFactors.mpr ⟨hc,hd,by omega⟩)
      simpa [hc2] using hm)
  have vt := congrArg (fun t : ℕ => t.factorization 2) h
  have vu := congrArg (fun t : ℕ => t.factorization 3) h
  have h32 : (3^j : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd))
  have h23 : (2^i : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
  change (q+1).factorization 2 = (2^i*3^j : ℕ).factorization 2 at vt
  change (q+1).factorization 3 = (2^i*3^j : ℕ).factorization 3 at vu
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,h32,add_zero] at vt
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_three,h23,zero_add] at vu
  simpa [two,three,vt,vu] using h

/-- Encode a terminal successor by the ordered endpoints j and i+j. -/
def profileTag (q : ℕ) : Finset ℕ := {three q,cost q}

theorem three_lt_cost {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    {q : ℕ} (hq : q ∈ terminal P) : three q < cost q := by
  have h := hP q (mem_filter.mp hq).1
  have odd := Nat.Prime.odd_of_ne_two h.1 h.2
  have hd : 2 ∣ q+1 := by obtain ⟨v,hv⟩ := odd; omega
  have pos := Nat.prime_two.factorization_pos_of_dvd (by omega : q+1 ≠ 0) hd
  change three q < (q+1).factorization 2 + three q
  omega

theorem profileTag_mem_pairs {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    {k q : ℕ} (hq : q ∈ (terminal P).filter (fun q => cost q ≤ k)) :
    profileTag q ∈ (range (k+1)).powersetCard 2 := by
  obtain ⟨hm,hle⟩ := mem_filter.mp hq
  have hlt := three_lt_cost hP hm
  refine mem_powersetCard.mpr ⟨?_,card_pair (by omega)⟩
  intro r hr
  rcases mem_insert.mp hr with eq | eq
  · rw [eq]; exact mem_range.mpr (by omega)
  · rw [mem_singleton.mp eq]; exact mem_range.mpr (by omega)

theorem profileTag_injOn {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (k : ℕ) :
    Set.InjOn profileTag ((terminal P).filter (fun q => cost q ≤ k) : Finset ℕ) := by
  intro p hp q hq eq
  have hp' := (mem_filter.mp hp).1
  have hq' := (mem_filter.mp hq).1
  have sep := three_lt_cost hP hp'
  have seq := three_lt_cost hP hq'
  have h1 : three p ∈ profileTag q := eq ▸ (by simp [profileTag] : three p ∈ profileTag p)
  have h2 : cost p ∈ profileTag q := eq ▸ (by simp [profileTag] : cost p ∈ profileTag p)
  simp only [profileTag,mem_insert,mem_singleton] at h1 h2
  have ej : three p = three q := by omega
  have ew : cost p = cost q := by omega
  have ei : two p = two q := by unfold cost at ew; omega
  have a := complete_profile hp'
  have b := complete_profile hq'
  rw [ei,ej] at a
  omega

/-- At most choose(k+1,2) different terminal primes can have cost at most k. -/
theorem cheap_terminal_count {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (k : ℕ) :
    ((terminal P).filter (fun q => cost q ≤ k)).card ≤ (k+1).choose 2 := by
  rw [← card_range (k+1), ← card_powersetCard]
  exact card_le_card_of_injOn profileTag (fun _ h => profileTag_mem_pairs hP h)
    (profileTag_injOn hP k)

theorem total_deficit {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (k : ℕ) :
    ∑ q ∈ terminal P,(k-cost q) ≤ (k+1).choose 3 := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      ∑ q ∈ terminal P,(k+1-cost q)
          = ∑ q ∈ terminal P, ((k-cost q) + if cost q ≤ k then 1 else 0) := by
            apply sum_congr rfl
            intro q _
            split <;> omega
      _ = (∑ q ∈ terminal P,(k-cost q)) + ((terminal P).filter (fun q => cost q ≤ k)).card := by
            simp [sum_add_distrib]
      _ ≤ (k+1).choose 3 + (k+1).choose 2 := Nat.add_le_add ih (cheap_terminal_count hP k)
      _ = (k+2).choose 3 := by rw [Nat.choose_succ_succ (k+1) 2]; exact Nat.add_comm _ _

/-- The exact valuation balances, before discarding the charges at nonterminal primes. -/
theorem valuation_accounts {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^e)*∏ p ∈ P,(p+1) = 2^(a+1)*3^e*∏ p ∈ P,p) :
    (2^a+1).factorization 2 + (1+3^e).factorization 2 + ∑ p ∈ P,two p = a+1 ∧
    (2^a+1).factorization 3 + (1+3^e).factorization 3 + ∑ p ∈ P,three p = e := by
  have hz : ∀ p ∈ P, p ≠ 0 := fun p hp => (hP p hp).1.ne_zero
  have hprod := prod_ne_zero_iff.mpr hz
  have hsucc : ∀ p ∈ P, p+1 ≠ 0 := by intros; omega
  have hp1 := prod_ne_zero_iff.mpr hsucc
  have z (c : ℕ) (hc : c.Prime) (hn : c ∉ P) :
      (∏ p ∈ P,p).factorization c = 0 := by
    rw [Nat.factorization_prod_apply hz]
    apply sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hd => hn (((Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hd).symm ▸ hp)
  have zr2 := z 2 Nat.prime_two (fun h => (hP 2 h).2 rfl)
  have zr3 := z 3 Nat.prime_three h3
  have u : (3^e : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => (by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow hd))
  have v : (2^(a+1) : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
    (fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd))
  have both (c : ℕ) := congrArg (fun n : ℕ => n.factorization c) E
  have val (c : ℕ) :
      (2^a+1).factorization c + (1+3^e).factorization c + (∑ p ∈ P,(p+1).factorization c) =
      (2^(a+1)).factorization c + (3^e).factorization c + (∏ p ∈ P,p).factorization c := by
    have h := both c
    change ((2^a+1)*(1+3^e)*∏ p ∈ P,(p+1)).factorization c =
      (2^(a+1)*3^e*∏ p ∈ P,p).factorization c at h
    rw [Nat.factorization_mul (by positivity) hp1,Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) hprod,Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_prod_apply hsucc] at h
    exact h
  exact ⟨by simpa only [two,Nat.factorization_pow_self Nat.prime_two,u,zr2,add_zero] using val 2,
    by simpa only [three,Nat.factorization_pow_self Nat.prime_three,v,zr3,zero_add,add_zero] using val 3⟩

/-- The valuation budget charges every terminal prime its profile cost. -/
theorem terminal_budget {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^e)*∏ p ∈ P,(p+1) = 2^(a+1)*3^e*∏ p ∈ P,p) (k : ℕ) :
    k*(terminal P).card + (2^a+1).factorization 3 ≤
      a+e+∑ q ∈ terminal P,(k-cost q) := by
  classical
  obtain ⟨b2,b3⟩ := valuation_accounts hP h3 E
  have ho : Odd (3^e : ℕ) := Odd.pow (by decide : Odd (3:ℕ))
  have hd : 2 ∣ 1+3^e := by obtain ⟨v,hv⟩ := ho; omega
  have evenCore := Nat.prime_two.factorization_pos_of_dvd (by positivity : 1+3^e ≠ 0) hd
  have budget : (∑ p ∈ P,cost p) + (2^a+1).factorization 3 ≤ a+e := by
    simp only [cost,sum_add_distrib]
    omega
  have sub : terminal P ⊆ P := filter_subset _ _
  have leaves := sum_le_sum_of_subset_of_nonneg (f:=cost) sub (fun _ _ _ => Nat.zero_le _)
  have need : k*(terminal P).card ≤
      (∑ q ∈ terminal P,cost q) + ∑ q ∈ terminal P,(k-cost q) := by
    rw [← sum_add_distrib]
    calc k*(terminal P).card = ∑ _q ∈ terminal P,k := by simp [Nat.mul_comm]
         _ ≤ _ := sum_le_sum (by intro q _; omega)
  omega

/-- The two seed components together use at most the number of smooth terminal
successors that the exponent budgets can pay for. The binomial coefficient is
the full deficit for all pairs of coordinates i≥1, j≥0 of cost below k. -/
theorem joint_seed_count {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^e)*∏ p ∈ P,(p+1) = 2^(a+1)*3^e*∏ p ∈ P,p) (k : ℕ) :
    k*(roots a e P).card + (2^a+1).factorization 3 ≤ a+e+(k+1).choose 3 := by
  have budget := terminal_budget hP h3 E k
  have roots_le := Nat.mul_le_mul_left k (roots_card_le_terminal hP E)
  have deficit := total_deficit hP k
  omega

end Erdos1052SmoothLeaves
