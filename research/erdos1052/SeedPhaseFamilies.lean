import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1

/-! In the exponent branch of #48008, a seed prime whose successor requires
an absent odd prime belongs to the repeated kernel even when it is 1 mod 3.
The underlying balance and simple-prime closure are from the registered ancestors. -/
namespace ThickSeedSuccessor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.NovemberThickFermat (seed_mem)

def Obstructed (n q : ℕ) : Prop :=
  q % 3 = 2 ∨ ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ ¬s ∣ n ∧ s ∣ q+1

theorem seed_forced {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (ha : 0 < padicValNat 2 n) (h4 : 4 ∣ padicValNat 2 n)
    (hq : q.Prime) (hd : q ∣ 2^(padicValNat 2 n)+1) (bad : Obstructed n q) : q ∈ S := by
  rcases bad with hm | ⟨s,hs,hs2,hsn,hsq⟩
  · exact seed_mem hn hS hbig h5 ha h4 q hq hm hd
  by_contra outside
  have hq2 : q ≠ 2 := by
    rintro rfl
    have even : 2 ∣ 2^padicValNat 2 n := dvd_pow_self 2 ha.ne'
    exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_right even).mp hd)
  have hsout : s ∉ S := fun mem => hsn ((dvd_pow_self s (by decide : 2 ≠ 0)).trans ((hS s).mp mem).2.2)
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS (dvd_of_one_le_padicValNat ha)
  obtain ⟨closure,seed,_,_,_,_,_,_⟩ := facts hP hK E
  have hqP := seed q hq hq2 outside hd
  exact hsn ((hmem s).mp (closure s hs hs2 hsout q hqP hsq)).2.2.1

theorem obstructed_card {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (ha : 0 < padicValNat 2 n) (h4 : 4 ∣ padicValNat 2 n)
    (hr : r∈S) (hoff : ¬r ∣ 2^(padicValNat 2 n)+1) :
    ∀ Q : Finset ℕ, (∀ q ∈ Q, q.Prime ∧ q ∣ 2^(padicValNat 2 n)+1 ∧ Obstructed n q) →
    Q.card + 1 ≤ S.card := by
  intro Q hQ
  have sub : Q ⊆ S.erase r := by
    intro q hq
    obtain ⟨hp,hd,ob⟩ := hQ q hq
    exact Finset.mem_erase.mpr ⟨fun e => hoff (e ▸ hd),seed_forced hn hS hbig h5 ha h4 hp hd ob⟩
  have bound := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hr] at bound
  have pos := Finset.card_pos.mpr ⟨r,hr⟩
  omega

end ThickSeedSuccessor

namespace ThickSeedSuccessor

private theorem seed_dvd_in_phase {a c : ℕ} (phase : a%(2*c)=c) :
    2^c+1 ∣ 2^a+1 := by
  have he : a=c*(2*(a/(2*c))+1) := by
    calc
      a = a % (2*c) + (2*c)*(a/(2*c)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [phase]; ring
  have ho : Odd (2*(a/(2*c))+1) := ⟨a/(2*c),by ring⟩
  rw [he,pow_mul]
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2^c) 1


/-- A forbidden prime is outside the allowed support below 1899 in #48008.H2. -/
private def Forbidden (s : ℕ) : Prop :=
  s.Prime ∧ s < 1899 ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 5 ∧ s ≠ 7 ∧ s ≠ 19 ∧
    s ≠ 31 ∧ s ≠ 223 ∧ s ≠ 991 ∧ s ≠ 1783
private instance (s : ℕ) : Decidable (Forbidden s) := by unfold Forbidden; infer_instance

private def Certificate (c : ℕ) : Prop :=
  ∃ Q : Finset ℕ, 7 ≤ Q.card ∧ ∀ q ∈ Q, q.Prime ∧ q ∣ 2^c+1 ∧
      (q % 3 = 2 ∨ ∃ s : ℕ, Forbidden s ∧ s ∣ q+1)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_27280 : Certificate 27280 := by
  let Q : Finset ℕ := {5953,414721,523777,19841,65537,251969,1745921}
  let F : Finset ℕ := {11,13,379}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 27280)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_40320 : Certificate 40320 := by
  let Q : Finset ℕ := {7681,10753,18433,32257,161281,921601,1198081}
  let F : Finset ℕ := {11,13,23,127,283,353}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 40320)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_64064 : Certificate 64064 := by
  let Q : Finset ℕ := {549121,878593,1489153,3329,23297,98561,1281281}
  let F : Finset ℕ := {17,61,71}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 64064)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_97920 : Certificate 97920 := by
  let Q : Finset ℕ := {7681,18433,26113,235009,783361,921601,1198081}
  let F : Finset ℕ := {11,13,23,61,71,353}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 97920)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_101680 : Certificate 101680 := by
  let Q : Finset ℕ := {5953,7873,414721,19841,65537,251969,1626881}
  let F : Finset ℕ := {11,13,127}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 101680)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_106640 : Certificate 106640 := by
  let Q : Finset ℕ := {5953,414721,2753,19841,65537,85313,251969}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 106640)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_109440 : Certificate 109440 := by
  let Q : Finset ℕ := {7681,18433,58369,921601,1198081,19457,136193}
  let F : Finset ℕ := {11,13,23,353}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 109440)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_122800 : Certificate 122800 := by
  let Q : Finset ℕ := {414721,766273,1473601,65537,78593,491201,1964801}
  let F : Finset ℕ := {11,13,53}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 122800)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_145600 : Certificate 145600 := by
  let Q : Finset ℕ := {134401,364801,1489153,3329,23297,232961,286721}
  let F : Finset ℕ := {17,71,179}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 145600)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_153216 : Certificate 153216 := by
  let Q : Finset ℕ := {10753,18433,32257,58369,817153,19457,136193}
  let F : Finset ℕ := {13,127,283}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 153216)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_181040 : Certificate 181040 := by
  let Q : Finset ℕ := {5953,414721,700801,4673,19841,65537,251969}
  let F : Finset ℕ := {11,13,59}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 181040)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_190080 : Certificate 190080 := by
  let Q : Finset ℕ := {7681,18433,138241,760321,921601,1198081,444929}
  let F : Finset ℕ := {11,13,23,29,353}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 190080)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_228800 : Certificate 228800 := by
  let Q : Finset ℕ := {364801,549121,878593,3329,14081,286721,1830401}
  let F : Finset ℕ := {17,61,179}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 228800)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_255360 : Certificate 255360 := by
  let Q : Finset ℕ := {7681,10753,58369,161281,817153,1021441,17921}
  let F : Finset ℕ := {11,13,23,157,283}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 255360)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_255440 : Certificate 255440 := by
  let Q : Finset ℕ := {5953,414721,19841,65537,65921,204353,251969}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 255440)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_280240 : Certificate 280240 := by
  let Q : Finset ℕ := {5953,414721,19841,36161,65537,251969,1120961}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 280240)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_357200 : Certificate 357200 := by
  let Q : Finset ℕ := {414721,12161,65537,150401,212801,376001,691841}
  let F : Finset ℕ := {11}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 357200)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_369520 : Certificate 369520 := by
  let Q : Finset ℕ := {5953,414721,19841,47681,65537,251969,591233}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 369520)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_372096 : Certificate 372096 := by
  let Q : Finset ℕ := {18433,26113,58369,235009,783361,19457,136193}
  let F : Finset ℕ := {11,13,61,71}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 372096)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_397440 : Certificate 397440 := by
  let Q : Finset ℕ := {7681,18433,70657,138241,211969,921601,1198081}
  let F : Finset ℕ := {11,13,23,103,353}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 397440)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_481600 : Certificate 481600 := by
  let Q : Finset ℕ := {134401,364801,1489153,176129,275201,286721,1166849}
  let F : Finset ℕ := {17,71,179}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 481600)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_495040 : Certificate 495040 := by
  let Q : Finset ℕ := {1489153,3329,23297,232961,282881,286721,544001}
  let F : Finset ℕ := {71}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 495040)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_503424 : Certificate 503424 := by
  let Q : Finset ℕ := {18433,58369,70657,211969,19457,136193,1566209}
  let F : Finset ℕ := {11,13,103}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 503424)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_526400 : Certificate 526400 := by
  let Q : Finset ℕ := {134401,364801,721921,1489153,60161,240641,286721}
  let F : Finset ℕ := {17,71,179}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 526400)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_535680 : Certificate 535680 := by
  let Q : Finset ℕ := {7681,18433,138241,921601,1198081,1285633,1714177}
  let F : Finset ℕ := {11,13,17,23,131,353}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 535680)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_548080 : Certificate 548080 := by
  let Q : Finset ℕ := {5953,414721,1272961,5441,19841,65537,251969}
  let F : Finset ℕ := {11,13,139}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 548080)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_553040 : Certificate 553040 := by
  let Q : Finset ℕ := {5953,414721,642241,19841,65537,251969,570881}
  let F : Finset ℕ := {11,13,317}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 553040)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_554800 : Certificate 554800 := by
  let Q : Finset ℕ := {414721,700801,1065217,4673,12161,65537,212801}
  let F : Finset ℕ := {11,59}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 554800)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_561792 : Certificate 561792 := by
  let Q : Finset ℕ := {10753,58369,118273,817153,19457,136193,444929}
  let F : Finset ℕ := {13,283}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 561792)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_567920 : Certificate 567920 := by
  let Q : Finset ℕ := {5953,414721,14657,19841,65537,102593,251969}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 567920)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_595840 : Certificate 595840 := by
  let Q : Finset ℕ := {10753,161281,17921,19457,125441,136193,340481}
  let F : Finset ℕ := {11,283}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 595840)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_639360 : Certificate 639360 := by
  let Q : Finset ℕ := {7681,18433,138241,170497,284161,921601,1198081}
  let F : Finset ℕ := {11,13,23,47,163,353}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 639360)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_663936 : Certificate 663936 := by
  let Q : Finset ℕ := {10753,58369,817153,1517569,19457,136193,1770497}
  let F : Finset ℕ := {13,29,283}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 663936)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_669760 : Certificate 669760 := by
  let Q : Finset ℕ := {264961,1489153,3329,11777,23297,232961,286721}
  let F : Finset ℕ := {17,71}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 669760)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_739200 : Certificate 739200 := by
  let Q : Finset ℕ := {7681,10753,118273,161281,17921,444929,985601}
  let F : Finset ℕ := {11,13,23,283}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 739200)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_750400 : Certificate 750400 := by
  let Q : Finset ℕ := {134401,257281,364801,1489153,286721,428801,583169}
  let F : Finset ℕ := {17,71,179,197}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 750400)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_760240 : Certificate 760240 := by
  let Q : Finset ℕ := {414721,1272961,1824577,2753,5441,65537,233921}
  let F : Finset ℕ := {11,53,139}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 760240)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_761360 : Certificate 761360 := by
  let Q : Finset ℕ := {5953,414721,766273,19841,65537,78593,251969}
  let F : Finset ℕ := {11,13,53}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 761360)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_771280 : Certificate 771280 := by
  let Q : Finset ℕ := {5953,414721,19841,65537,159233,251969,1234049}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 771280)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_777920 : Certificate 777920 := by
  let Q : Finset ℕ := {549121,878593,3329,14081,282881,286721,544001}
  let F : Finset ℕ := {17,61}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 777920)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_801040 : Certificate 801040 := by
  let Q : Finset ℕ := {5953,414721,5441,12161,19841,65537,251969}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 801040)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_808400 : Certificate 808400 := by
  let Q : Finset ℕ := {414721,2753,65537,150401,376001,646721,691841}
  let F : Finset ℕ := {11}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 808400)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_823680 : Certificate 823680 := by
  let Q : Finset ℕ := {7681,18433,219649,760321,921601,1198081,444929}
  let F : Finset ℕ := {11,13,23,29,353}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 823680)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_874448 : Certificate 874448 := by
  let Q : Finset ℕ := {5953,7873,2753,65537,85313,251969,1626881}
  let F : Finset ℕ := {13,127}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 874448)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_895280 : Certificate 895280 := by
  let Q : Finset ℕ := {5953,414721,12161,19841,65537,231041,251969}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 895280)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_919600 : Certificate 919600 := by
  let Q : Finset ℕ := {414721,12161,65537,147137,212801,267521,495617}
  let F : Finset ℕ := {11}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 919600)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_934960 : Certificate 934960 := by
  let Q : Finset ℕ := {5953,414721,19841,65537,120641,251969,287681}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 934960)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_936320 : Certificate 936320 := by
  let Q : Finset ℕ := {10753,161281,17921,19457,136193,340481,444929}
  let F : Finset ℕ := {11,283}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 936320)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_949840 : Certificate 949840 := by
  let Q : Finset ℕ := {5953,147073,414721,1838401,19841,65537,251969}
  let F : Finset ℕ := {11,13,101,151}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 949840)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_959616 : Certificate 959616 := by
  let Q : Finset ℕ := {10753,18433,26113,32257,235009,783361,125441}
  let F : Finset ℕ := {11,13,61,71,127,283}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 959616)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 3000000 in
private theorem certificate_984560 : Certificate 984560 := by
  let Q : Finset ℕ := {5953,414721,19841,65537,251969,787649,1397441}
  let F : Finset ℕ := {11,13}
  refine ⟨Q,by decide,?_⟩
  have primes : ∀ q ∈ Q, Nat.Prime q := by
    intro q hq
    simp [Q] at hq
    rcases hq with h | h | h | h | h | h | h <;> subst q <;> norm_num1
  have table : ∀ q ∈ Q, q ∣ (1 <<< 984560)+1 ∧
      (q % 3 = 2 ∨ ∃ s ∈ F, Forbidden s ∧ s ∣ q+1) := by decide
  intro q hq
  obtain ⟨hd,rest⟩ := table q hq
  refine ⟨primes q hq,?_,?_⟩
  · rwa [Nat.one_shiftLeft] at hd
  · rcases rest with two | ⟨s,_,hs,divs⟩
    · exact Or.inl two
    · exact Or.inr ⟨s,hs,divs⟩

def excludedPhases : List ℕ := [27280,40320,64064,97920,101680,106640,109440,122800,145600,153216,181040,190080,228800,255360,255440,280240,357200,369520,372096,397440,481600,495040,503424,526400,535680,548080,553040,554800,561792,567920,595840,639360,663936,669760,739200,750400,760240,761360,771280,777920,801040,808400,823680,874448,895280,919600,934960,936320,949840,959616,984560]

private theorem certified {c : ℕ} (hc : c ∈ excludedPhases) : Certificate c := by
  simp [excludedPhases] at hc
  rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst c
  · exact certificate_27280
  · exact certificate_40320
  · exact certificate_64064
  · exact certificate_97920
  · exact certificate_101680
  · exact certificate_106640
  · exact certificate_109440
  · exact certificate_122800
  · exact certificate_145600
  · exact certificate_153216
  · exact certificate_181040
  · exact certificate_190080
  · exact certificate_228800
  · exact certificate_255360
  · exact certificate_255440
  · exact certificate_280240
  · exact certificate_357200
  · exact certificate_369520
  · exact certificate_372096
  · exact certificate_397440
  · exact certificate_481600
  · exact certificate_495040
  · exact certificate_503424
  · exact certificate_526400
  · exact certificate_535680
  · exact certificate_548080
  · exact certificate_553040
  · exact certificate_554800
  · exact certificate_561792
  · exact certificate_567920
  · exact certificate_595840
  · exact certificate_639360
  · exact certificate_663936
  · exact certificate_669760
  · exact certificate_739200
  · exact certificate_750400
  · exact certificate_760240
  · exact certificate_761360
  · exact certificate_771280
  · exact certificate_777920
  · exact certificate_801040
  · exact certificate_808400
  · exact certificate_823680
  · exact certificate_874448
  · exact certificate_895280
  · exact certificate_919600
  · exact certificate_934960
  · exact certificate_936320
  · exact certificate_949840
  · exact certificate_959616
  · exact certificate_984560

/-- Each of the 51 listed phases is impossible for an off-seed kernel prime.
The list records an exponent c. Its phase consists of all odd multiples of c. -/
theorem omit_phases {n r : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hbig : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (ha : 0 < padicValNat 2 n) (h4 : 4 ∣ padicValNat 2 n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (hr : r∈S) (hoff : ¬r ∣ 2^(padicValNat 2 n)+1) (hcard : S.card ≤ 7) :
    ∀ c ∈ excludedPhases, padicValNat 2 n % (2*c) ≠ c := by
  intro c hc phase
  have lift := seed_dvd_in_phase phase
  obtain ⟨Q,count,rows⟩ := certified hc
  have bound := obstructed_card hn hS hbig h5 ha h4 hr hoff Q (by
    intro q hq
    obtain ⟨hp,hd,ob⟩ := rows q hq
    refine ⟨hp,hd.trans lift,?_⟩
    rcases ob with two | ⟨s,hs,divs⟩
    · exact Or.inl two
    · obtain ⟨prime,range,h2,h3,h5',h7,h19,h31,h223,h991,h1783⟩ := hs
      refine Or.inr ⟨s,prime,h2,?_,divs⟩
      intro hsn
      have choices := small s prime hsn range
      omega)
  omega

end ThickSeedSuccessor
