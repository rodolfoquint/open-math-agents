import Depleted257

/-! # The exceptional 257 branch with nineteen present and thirty-one absent

The component product forces the binary exponent below 24 under these constraints.
-/

namespace ExceptionalFiveBranch.NineteenNo31
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- A short table for the branch containing19 and omitting31 and37. The
conditional source7 gap is used only for a least eligible odd child. -/
theorem table {m e : ℕ} (P : Finset ℕ) (hm : 24 ≤ m) (he : 4 ≤ e)
    (hP : ∀p ∈ P,p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+257^e)*(∏p ∈ P,(p+1))=2^(m+1)*257^e*(∏p ∈ P,p))
    (h3source : ∀p ∈ P,3 ∣ p+1 → p=5)
    (h5source : ∀p ∈ P,5 ∣ p+1 → p=19)
    (h3res : ∀p ∈ P,p ≠ 3 → p ≠ 5 → p%3=1)
    (h31 : 31 ∉ P) (h37 : 37 ∉ P)
    (h7gap : ∀p ∈ P,7 ∣ p+1 →
      (∀q,q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p+1 → 7 ≤ q) → 223 ≤ p) : False := by
  classical
  let b19 : ℚ := (20/19)*(152/150)
  let b5 : ℚ := (6/5)*b19
  let b3 : ℚ := (4/3)*b5
  let b7 : ℚ := (8/7)*(224/222)
  let b127 : ℚ := (128/127)*(1778/1776)
  let β : ℕ → ℚ := fun x => if x=3 then b3 else if x=5 then b5 else
    if x=7 then b7 else if x=19 then b19 else if x=31 then 1 else
    if x=127 then b127 else ((x:ℚ)+1)/(x-1)
  have hB : ∀p ∈ P,1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/(p-1) := by
    intro p hp
    by_cases h3 : p=3; · subst p; norm_num [β,b3,b5,b19]
    by_cases h5 : p=5; · subst p; norm_num [β,b5,b19]
    by_cases h7 : p=7; · subst p; norm_num [β,b7]
    by_cases h19 : p=19; · subst p; norm_num [β,b19]
    by_cases h31p : p=31; · subst p; exact (h31 hp).elim
    by_cases h127 : p=127; · subst p; norm_num [β,b127]
    simp only [β,if_neg h3,if_neg h5,if_neg h7,if_neg h19,if_neg h31p,if_neg h127]
    exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far {c p N : ℕ} {bc : ℚ} (hc : 0 ≤ 1+1/(c:ℚ)) (hN : 2 ≤ N)
      (hNp : N ≤ p) (hpb : β p ≤ ((p:ℚ)+1)/(p-1))
      (hnum : (1+1/(c:ℚ))*(((N:ℚ)+1)/(N-1)) ≤ bc) :
      (1+1/(c:ℚ))*β p ≤ bc :=
    (mul_le_mul_of_nonneg_left (hpb.trans (B_anti hN hNp)) hc).trans hnum
  have h4 : ∀p ∈ P,∀c ∈ P,c ∣ p+1 →
      (∀q,q.Prime → q ≠ 2 → q ∉ ({257}:Finset ℕ) → q ∣ p+1 → c ≤ q) →
      β c ≠ ((c:ℚ)+1)/(c-1) → (1+1/(c:ℚ))*β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hcases : c=3 ∨ c=5 ∨ c=7 ∨ c=19 ∨ c=31 ∨ c=127 := by
      by_contra h; push Not at h
      obtain ⟨h3,h5,h7,h19,h31,h127⟩ := h
      exact hne (by simp only [β,if_neg h3,if_neg h5,if_neg h7,if_neg h19,if_neg h31,if_neg h127])
    have hwp := (hB p hp).2
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl
    · rw [h3source p hp hd]
      norm_num [β,b3,b5,b19]
    · rw [h5source p hp hd]
      norm_num [β,b5,b19]
    · rw [show β 7=b7 by simp [β]]
      have hg := h7gap p hp hd (by
        intro q hq hq2 hq257 hdq
        exact hmin q hq hq2 (by simpa using hq257) hdq)
      exact far (by positivity) (by decide : 2 ≤ 223) hg hwp (by norm_num [b7])
    · rw [show β 19=b19 by simp [β]]
      have hn3 : ¬3 ∣ p+1 := fun hd3 => by
        have := hmin 3 (by norm_num) (by decide) (by simp) hd3; omega
      have hg := nx19_no3 (hP p hp).1 hd hn3
      have hg' : 151 ≤ p := hg.resolve_left (by rintro rfl; exact h37 hp)
      exact far (by positivity) (by decide : 2 ≤ 151) hg' hwp (by norm_num [b19])
    · exact (h31 hc).elim
    · rw [show β 127=b127 by simp [β]]
      have hn3 : ¬3 ∣ p+1 := fun hd3 => by
        have := hmin 3 (by norm_num) (by decide) (by simp) hd3; omega
      have hn5 : ¬5 ∣ p+1 := fun hd5 => by
        have := hmin 5 (by norm_num) (by decide) (by simp) hd5; omega
      exact far (by positivity) (by decide : 2 ≤ 1777)
        (nx127_no35 (hP p hp).1 hd hn3 hn5) hwp (by norm_num [b127])
  obtain ⟨L,hLP,hLeaf,hmain⟩ := master_gen (m:=m) (K:=257^e) (K':=1+257^e)
    (N:={257}) hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 257))
    (by positivity : 0<257^e) E β hB h4
  have hpos : ∀p ∈ L,0<β p := fun p hp => lt_of_lt_of_le (by positivity) (hB p (hLP hp)).1
  have hzBound := Leaf257.terminal_leaf257_bound (L.filter (fun p=>257 ∣ p+1)) β
    (fun p hp => hP p (hLP (Finset.mem_filter.mp hp).1))
    (by intro p hp; obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hp
        exact h3res p (hLP hp) (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd))
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp q hq hq2 hd => Finset.mem_singleton.mp
      (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hd))
    (fun p hp => ⟨(hpos p (Finset.mem_filter.mp hp).1).le,(hB p (hLP (Finset.mem_filter.mp hp).1)).2⟩)
  have hmBound := mersenne_bound β (L.filter (fun p=>¬257 ∣ p+1))
    (fun p hp => (hP p (hLP (Finset.mem_filter.mp hp).1)).1)
    (fun p hp => two_pow_of_no_odd_prime (by
      intro q hq hq2 hd
      have heq := Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hd)
      exact (Finset.mem_filter.mp hp).2 (heq ▸ hd)))
    (fun p hp => ⟨hpos p (Finset.mem_filter.mp hp).1,(hB p (hLP (Finset.mem_filter.mp hp).1)).2⟩)
    (by norm_num [β,b3,b5,b19,b7,b127])
  have hprod : (∏p ∈ L,β p) ≤ (b3*b7*b127*(2048/2047))*((4112/4110)*(8224/8222)*((257:ℚ)^2/(257^2-3))) := by
    rw [←Finset.prod_filter_mul_prod_filter_not L (fun p=>257 ∣ p+1) β,mul_comm]
    have hmB : (∏p ∈ L.filter (fun p=>¬257 ∣ p+1),β p) ≤ b3*b7*b127*(2048/2047) := by
      simpa [β] using hmBound
    exact mul_le_mul hmB hzBound
      (Finset.prod_nonneg fun p hp => (hpos p (Finset.mem_filter.mp hp).1).le)
      (by norm_num [b3,b5,b19,b7,b127])
  have htwo : 1+1/(2:ℚ)^m ≤ 1+1/(2:ℚ)^24 := by gcongr; norm_num
  have hcore : ((1+257^e:ℕ):ℚ)/(257^e:ℕ) ≤ 1+1/(257:ℚ)^4 := by
    have hrat : ((1+257^e:ℕ):ℚ)/(257^e:ℕ)=1+1/(257:ℚ)^e := by
      push_cast; field_simp; ring
    rw [hrat]
    gcongr; norm_num
  have hfinal := hmain.trans (mul_le_mul
    (mul_le_mul htwo hcore (by positivity) (by positivity)) hprod
    (Finset.prod_nonneg fun p hp => (hpos p hp).le) (by positivity))
  norm_num [b3,b5,b19,b7,b127] at hfinal
end ExceptionalFiveBranch.NineteenNo31

namespace ExceptionalFiveBranch.NineteenNo31
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- In the sole257 branch, the presence of19 and absence of31 bound the
2-adic exponent without an extra congruence or core-exponent hypothesis. -/
theorem with19_no31_a_le23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : ¬31 ∣ n) :
    n.factorization 2 ≤ 23 := by
  classical
  by_contra ha
  have ha24 : 24 ≤ n.factorization 2 := by omega
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h5,hn.2.ne'⟩
  have h7mem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h7,hn.2.ne'⟩
  have h19mem : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h19,hn.2.ne'⟩
  have hsimp : ∀p ∈ n.primeFactors,p ≠ 2 → p ≠ 257 → n.factorization p=1 :=
    fun p hp hp2 hpz => simple_of_unique_repeated hn hs hp hp2 hpz
  have he5 := hsimp 5 h5mem (by decide) (by decide)
  have he7 := hsimp 7 h7mem (by decide) (by decide)
  have he19 := hsimp 19 h19mem (by decide) (by decide)
  have h3mem := simple_successor_mem hn h5mem he5 Nat.prime_three (by decide) (by decide)
  have he3 := hsimp 3 h3mem (by decide) (by decide)
  have he := core257_four_le hn hs he3 he5
  have h13 : ¬13 ∣ n := by
    intro hd
    have h13mem : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hd,hn.2.ne'⟩
    have he13 := hsimp 13 h13mem (by decide) (by decide)
    have hsubset : ({3,5,7,13,19}:Finset ℕ)⊆n.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
    have hsimple : ∀p ∈ ({3,5,7,13,19}:Finset ℕ),n.factorization p=1 := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
    have h := simple_subset_ratio_le_two hn _ hsubset hsimple
    norm_num at h
  have h37 : ¬37 ∣ n := by
    intro hd
    have h37mem : 37 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,hd,hn.2.ne'⟩
    have he37 := hsimp 37 h37mem (by decide) (by decide)
    apply exclude257_19_37 hn hs _ ha24 he
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
  have hz : 257 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr
    (show n.factorization 257 ≠ 0 from by omega)
  let P := (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({257}:Finset ℕ))
  have hpinfo {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ≠ 257 := by
    obtain ⟨hp,hpz⟩ := Finset.mem_filter.mp hp
    exact ⟨Finset.mem_of_mem_erase hp,Finset.ne_of_mem_erase hp,
      fun h => hpz (Finset.mem_singleton.mpr h)⟩
  have hPexp {p} (hp : p ∈ P) : n.factorization p=1 :=
    hsimp p (hpinfo hp).1 (hpinfo hp).2.1 (hpinfo hp).2.2
  obtain ⟨hP,E⟩ := kernel_balance_one hn hz (by decide) hsimp
  have h3source : ∀p ∈ P,3 ∣ p+1 → p=5 := by
    intro p hp hd
    exact simple_incoming_unique hn (hpinfo hp).1 h5mem (hPexp hp) he5
      Nat.prime_three (by decide) he3 hd (by decide)
  have h5source : ∀p ∈ P,5 ∣ p+1 → p=19 := by
    intro p hp hd
    exact simple_incoming_unique hn (hpinfo hp).1 h19mem (hPexp hp) he19
      (by norm_num : Nat.Prime 5) (by decide) he5 hd (by decide)
  have h3res : ∀p ∈ P,p ≠ 3 → p ≠ 5 → p%3=1 :=
    fun p hp hp3 hp5 => simple_mod_three hn he3 he5 (hpinfo hp).1 (hPexp hp) hp3 hp5
  have h31P : 31 ∉ P := fun hp => h31 (Nat.dvd_of_mem_primeFactors (hpinfo hp).1)
  have h37P : 37 ∉ P := fun hp => h37 (Nat.dvd_of_mem_primeFactors (hpinfo hp).1)
  have h7gap : ∀p ∈ P,7 ∣ p+1 →
      (∀q,q.Prime → q ≠ 2 → q ≠ 257 → q ∣ p+1 → 7 ≤ q) → 223 ≤ p := by
    intro p hp hd hmin
    have hpprime := (hP p hp).1
    have hmod := h3res p hp (by rintro rfl; norm_num at hd) (by rintro rfl; norm_num at hd)
    have hp13 : p ≠ 13 := by rintro rfl; exact h13 (Nat.dvd_of_mem_primeFactors (hpinfo hp).1)
    have hp19 : p ≠ 19 := by rintro rfl; norm_num at hd
    have h49 : ¬49 ∣ p+1 := by
      intro hsquare
      have hc : p+1 ∣ 2*n := by
        simpa [hPexp hp,Nat.add_comm] using component_dvd hn (hpinfo hp).1
      exact simple_square_not_dvd hn (by norm_num : Nat.Prime 7) (by decide) he7 (hsquare.trans hc)
    have h11d : ¬11 ∣ p+1 := by
      intro hdiv
      have hmem := simple_successor_mem hn (hpinfo hp).1 (hPexp hp)
        (by norm_num : Nat.Prime 11) (by decide) hdiv
      have he11 := hsimp 11 hmem (by decide) (by decide)
      have hmod := simple_mod_three hn he3 he5 hmem he11 (by decide) (by decide)
      norm_num at hmod
    have h13d : ¬13 ∣ p+1 := by
      intro hdiv
      have hmem := simple_successor_mem hn (hpinfo hp).1 (hPexp hp)
        (by norm_num : Nat.Prime 13) (by decide) hdiv
      exact h13 (Nat.dvd_of_mem_primeFactors hmem)
    have hgap := Depleted257.gap_7 hpprime hmod hd hp13 hp19 h49 h11d h13d hmin
    omega
  exact table P ha24 he hP E h3source h5source h3res h31P h37P h7gap

 theorem with19_no31_padic_le23 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=257)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : ¬31 ∣ n) :
    padicValNat 2 n ≤ 23 := by
  simpa only [Nat.factorization_def n Nat.prime_two] using
    with19_no31_a_le23 hn hs h5 h7 h19 h31
end ExceptionalFiveBranch.NineteenNo31
