import OrdinaryWeightTable
import Exceptional257

/-! # The exceptional 257 branch with thirteen present and seventy-nine absent

The first possible simple supplier of five is at least 1009. Allowing it
the corresponding weight in the ordinary table of PR #44660 leaves the
total abundancy below two when the binary exponent is at least 24.
-/
namespace ExceptionalFiveBranch

/-- A fifth simple prime outside3,5,7,13 is at least65 by the exact subset ratio. -/
theorem extra_prime_ge65 {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hbase : ∀r∈({3,5,7,13}:Finset ℕ),n.factorization r=1)
    (hq : q∈n.primeFactors) (heq : n.factorization q=1)
    (hnot : q∉({3,5,7,13}:Finset ℕ)) : 65≤q := by
  classical
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hqpos : (0:ℚ)<q := by exact_mod_cast hprime.pos
  have hU : insert q ({3,5,7,13}:Finset ℕ)⊆n.primeFactors := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact hq
    · exact Finsupp.mem_support_iff.mpr (by rw [hbase r hr]; decide)
  have hsimple : ∀r∈insert q ({3,5,7,13}:Finset ℕ),n.factorization r=1 := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · exact heq
    · exact hbase r hr
  have hu := simple_subset_ratio_le_two hn _ hU hsimple
  rw [Finset.prod_insert hnot] at hu
  norm_num at hu
  have hq64 : 64≤q := by
    have hmul := mul_le_mul_of_nonneg_right hu hqpos.le
    have hcancel : (q:ℚ)*(q:ℚ)⁻¹=1 := mul_inv_cancel₀ hqpos.ne'
    have hbound : (64:ℚ)≤q := by nlinarith
    exact_mod_cast hbound
  have hne : q≠64 := by intro h; rw [h] at hprime; norm_num at hprime
  omega

/-- Finite multiplier certificate below1009. The hypotheses retain all forbidden
successor factors; this is not a bound for arbitrary primes in residue4mod5. -/
theorem source5_below1009 {p : ℕ} (hp : p.Prime) (hlo : 65≤p)
    (h5 : 5∣p+1) (h79 : p≠79) (h3 : ¬3∣p+1) (h7 : ¬7∣p+1)
    (h25 : ¬25∣p+1)
    (hsmall : ∀q∈({11,17,19,23,29,31,37,41,43,47,53,59,61}:Finset ℕ),¬q∣p+1) :
    p=709 ∨ p=829 ∨ 1009≤p := by
  have cert : ∀k:Fin 202, let p:=5*k.val-1
      (∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ),q=p∨¬q∣p) →
      65≤p → p≠79 → ¬3∣p+1 → ¬7∣p+1 → ¬25∣p+1 →
      (∀q∈({11,17,19,23,29,31,37,41,43,47,53,59,61}:Finset ℕ),¬q∣p+1) →
      p=709∨p=829 := by decide +kernel
  by_cases hb : 1009≤p
  · exact Or.inr (Or.inr hb)
  · obtain ⟨k,hk⟩ := h5
    have hkb : k<202 := by omega
    have heq : p=5*k-1 := by omega
    have ht : ∀q∈({2,3,5,7,11,13,17,19,23,29,31}:Finset ℕ),q=p∨¬q∣p := by
      intro q hq
      have hqp : q.Prime := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hq
        rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
      exact Classical.or_iff_not_imp_left.mpr (fun hne hd => hne
        ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hd))
    have h := cert ⟨k,hkb⟩
    rw [←heq] at h
    rcases h ht hlo h79 h3 h7 h25 hsmall with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Actual simple5 suppliers in the sole257 branch with simple7,13 and no79.
The two surviving small candidates force respectively3² and a second7 supplier. -/
theorem core257_source5_ge1009 {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q.Prime∧q≠2∧q^2∣n↔q=257)
    (h5 : 5∣n) (h7 : 7∣n) (h13 : 13∣n) (h79 : ¬79∣n)
    (hp : p∈n.primeFactors) (hd : 5∣p+1) : 1009≤p := by
  classical
  have h5mem : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h5,hn.2.ne'⟩
  have he5 := simple_of_unique_repeated hn hs h5mem (by decide) (by decide)
  have h3mem := simple_successor_mem hn h5mem he5 Nat.prime_three (by decide) (by decide)
  have he3 := simple_of_unique_repeated hn hs h3mem (by decide) (by decide)
  have h7mem : 7∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h7,hn.2.ne'⟩
  have he7 := simple_of_unique_repeated hn hs h7mem (by decide) (by decide)
  have h13mem : 13∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num,h13,hn.2.ne'⟩
  have he13 := simple_of_unique_repeated hn hs h13mem (by decide) (by decide)
  have hbase : ∀q∈({3,5,7,13}:Finset ℕ),n.factorization q=1 := by
    intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> assumption
  have hp2 : p≠2 := by intro h; subst p; norm_num at hd
  have hp257 : p≠257 := by intro h; subst p; norm_num at hd
  have hep := simple_of_unique_repeated hn hs hp hp2 hp257
  have hpbase : p∉({3,5,7,13}:Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> norm_num at hd
  have hlo := extra_prime_ge65 hn hbase hp hep hpbase
  have hp79 : p≠79 := by intro h; subst p; exact h79 (Nat.dvd_of_mem_primeFactors hp)
  have hn3 : ¬3∣p+1 := by
    intro h
    have heq := simple_incoming_unique hn hp h5mem hep he5 Nat.prime_three (by decide) he3 h (by decide)
    subst p
    norm_num at hd
  have hn7 : ¬7∣p+1 := by
    intro h
    have heq := simple_incoming_unique hn hp h13mem hep he13 (by norm_num : Nat.Prime 7)
      (by decide) he7 h (by decide)
    subst p
    norm_num at hd
  have hn25 : ¬25∣p+1 := by
    intro h
    have hc : p+1∣2*n := by simpa [hep,Nat.add_comm] using component_dvd hn hp
    exact simple_square_not_dvd hn (by norm_num : Nat.Prime 5) (by decide) he5 (h.trans hc)
  have hsmall : ∀q∈({11,17,19,23,29,31,37,41,43,47,53,59,61}:Finset ℕ),¬q∣p+1 := by
    intro q hq hqd
    have hc : q.Prime∧q≠2∧q≠257∧q∉({3,5,7,13}:Finset ℕ)∧q<65 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    have hqmem := simple_successor_mem hn hp hep hc.1 hc.2.1 hqd
    have heq := simple_of_unique_repeated hn hs hqmem hc.2.1 hc.2.2.1
    have hb := extra_prime_ge65 hn hbase hqmem heq hc.2.2.2.1
    omega
  rcases source5_below1009 (Nat.prime_of_mem_primeFactors hp) hlo hd hp79 hn3 hn7 hn25 hsmall with rfl|rfl|hb
  · have h71 := simple_successor_mem hn hp hep (by norm_num : Nat.Prime 71) (by decide) (by decide)
    have he71 := simple_of_unique_repeated hn hs h71 (by decide) (by decide)
    have hc : 72∣2*n := by simpa [he71] using component_dvd hn h71
    exact (simple_square_not_dvd hn Nat.prime_three (by decide) he3 ((by decide : 3^2∣72).trans hc)).elim
  · have h83 := simple_successor_mem hn hp hep (by norm_num : Nat.Prime 83) (by decide) (by decide)
    have he83 := simple_of_unique_repeated hn hs h83 (by decide) (by decide)
    have heq := simple_incoming_unique hn h83 h13mem he83 he13 (by norm_num : Nat.Prime 7)
      (by decide) he7 (by decide) (by decide)
    norm_num at heq
  · exact hb
end ExceptionalFiveBranch

namespace ExceptionalThirteen
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OrdinaryWeightTable

private theorem close {m e : ℕ} {P : Finset ℕ} {C : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hm : 24 ≤ m) (he : 4 ≤ e)
    (hres : ∀p∈P,p≠3→p≠5→p%3=1) (hC : 0≤C)
    (hex : envelope m e 257 P C)
    (hnum : (1+1/(2:ℚ)^24) * (((1+257^4:ℕ):ℚ)/((257^4:ℕ):ℚ)) *
       (C*((4112/4110:ℚ)*(8224/8222)*(257^2/(257^2-3)))) < 2) : False := by
  obtain ⟨L,hLP,leaf,hmain⟩ := hex
  let T := L.filter (fun p => 257∣p+1)
  have prime {q} (hq : q∈T) := hP q (hLP (Finset.mem_filter.mp hq).1)
  have hz {q} (hq : q∈T) : 257∣q+1 := (Finset.mem_filter.mp hq).2
  have mass := Leaf257.terminal_leaf257_bound T (fun q:ℕ => ((q:ℚ)+1)/((q:ℚ)-1))
    (fun _ h => prime h)
    (fun q h => hres q (hLP (Finset.mem_filter.mp h).1)
      (fun heq => by subst q; exact (by decide : ¬257∣3+1) (hz h))
      (fun heq => by subst q; exact (by decide : ¬257∣5+1) (hz h)))
    (fun _ h => hz h) (fun q h => leaf q (Finset.mem_filter.mp h).1)
    (fun q h => ⟨B_nonneg (prime h).1.one_le,le_refl _⟩)
  exact table_close hm hmain (by positivity) (kk_le (by decide) (le_refl 257) he) hC
    (Finset.prod_nonneg fun q h => B_nonneg (prime h).1.one_le) mass hnum

theorem exclude_thirteen_without79 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P, p.Prime ∧ p≠2)
    (E : (2^m+1)*(1+257^e)*(∏ p∈P,(p+1))=2^(m+1)*257^e*(∏p∈P,p))
    (hzP : 257∉P) (h3 : 3∈P) (h5 : 5∈P) (h7 : 7∈P) (h13 : 13∈P)
    (hgap : ∀p∈P,5∣p+1 → 1009≤p) (hres : ∀p∈P,p≠3→p≠5→p%3=1)
    (hm : 24 ≤ m) (he : 4 ≤ e) : False := by
  have hp257 : Nat.Prime 257 := by norm_num
  have h31 : 31∉P := fun h => kill_7_13_31 hP hp257 E h3 h5 h7 h13 h
  have high (p) (hp : p∈P) (hd : 5∣p+1) : ((p:ℚ)+1)/((p:ℚ)-1) ≤ 1010/1008 :=
    (B_anti (by decide : 2≤1009) (hgap p hp hd)).trans (by norm_num)
  have table := table_with_five_weight hP hp257 (by decide) E hzP h5 (1010/1008)
    (by norm_num) (by norm_num) high
  by_cases h103 : 103∈P
  · have h127 : 127∉P := fun h => kill_7_13_103_127 hP hp257 E h3 h5 h7 h13 h103 h
    exact close hP hm he hres (by norm_num)
      (table (8/7*(14/13*(104/103*(824/822)))) (14/13*(104/103*(824/822))) 1
        (31/30) (104/103*(824/822)) 1
        ⟨by norm_num,fun _ => ⟨by norm_num,by norm_num,Or.inr (Or.inr (Or.inl ⟨h13,le_refl _⟩))⟩⟩
        ⟨by norm_num,fun _ => ⟨by norm_num,by norm_num,Or.inr (Or.inr (Or.inl ⟨h103,le_refl _⟩))⟩⟩
        ⟨le_refl _,fun h => absurd h h31⟩
        ⟨by norm_num,fun _ => ⟨by norm_num,le_refl _,Or.inl rfl⟩⟩
        ⟨by norm_num,fun _ => ⟨by norm_num,by norm_num,Or.inr (Or.inr (le_refl _))⟩⟩
        ⟨le_refl _,fun h => absurd h h127⟩) (by norm_num)
  · exact close hP hm he hres (by norm_num)
      (table (8/7*(14/13*(884/882))) (14/13*(884/882)) 1 (31/30) (52/51)
        (128/127*(4064/4062))
        ⟨by norm_num,fun _ => ⟨by norm_num,by norm_num,Or.inr (Or.inr (Or.inl ⟨h13,le_refl _⟩))⟩⟩
        ⟨by norm_num,fun _ => ⟨by norm_num,by norm_num,Or.inr (Or.inr (Or.inr ⟨h103,le_refl _⟩))⟩⟩
        ⟨le_refl _,fun h => absurd h h31⟩
        ⟨by norm_num,fun _ => ⟨by norm_num,le_refl _,Or.inl rfl⟩⟩
        ⟨by norm_num,fun _ => ⟨by norm_num,le_refl _,Or.inl rfl⟩⟩
        ⟨by norm_num,fun _ => ⟨by norm_num,by norm_num,Or.inr (Or.inr (le_refl _))⟩⟩) (by norm_num)

end ExceptionalThirteen
