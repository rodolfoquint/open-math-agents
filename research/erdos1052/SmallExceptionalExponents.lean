import SmallDyadicTools
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1

/-! # Excluding binary exponent eight for the repeated prime 257

PR #43072 by @CBaquero already rules out exponent eight without assuming five divides n.
The argument here uses a common short valuation budget for the exceptional bases 17 and 257.
When 7 belongs to the simple support, the shifts of 3, 5 and 7 consume
six units of binary valuation. A separate simple supplier of 257 must
occur because the seed supplies 257 just once. There is room for at
most one more ordinary prime, giving total abundance less than two.

When 7 is absent, 13 is absent as well. Splitting on 19 gives the same
contradiction from the number and minimum size of the remaining primes.
-/
namespace SmallDyadic

private theorem eight_kernel {e : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^8+1)*(1+257^e)*(∏p∈P,(p+1))=2^(8+1)*257^e*(∏p∈P,p))
    (he : 2≤e) (h3 : 3∈P) (h5 : 5∈P) (hlink : 13∈P → 7∈P)
    (hres : ∀p∈P, p%3=2 → p=5) : False := by
  have hz : Nat.Prime 257 := by norm_num
  have minimum (p) (hp : p∈P) (h3' : p≠3) (h5' : p≠5) (h7' : p≠7) :
      13≤p ∧ (p≠13 → 19≤p) ∧ (p≠13 → p≠19 → 23≤p) := by
    have hprime := (hP p hp).1
    have h2 := (hP p hp).2
    have hm : p%3 ≠ 2 := fun h => h5' (hres p hp h)
    by_cases h23 : 23≤p
    · omega
    have hu : p≤22 := by omega
    interval_cases p <;> first | omega | norm_num at hprime
  by_cases h7 : 7∈P
  · obtain ⟨r,hr,hdr⟩ := seed_only_once hP hz E he (by decide)
    have hr256 : 256≤r := by have := Nat.le_of_dvd (Nat.succ_pos r) hdr; omega
    let A : Finset ℕ := {r,3,5,7}
    have hA : A⊆P := by
      intro p hp
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    have hnmem : r∉({3,5,7} : Finset ℕ) := by simp;omega
    have hk : 2^7 ∣ ∏p∈A,(p+1) := by
      obtain ⟨v,hv⟩ := ((hP r hr).1.odd_of_ne_two (hP r hr).2).add_one.two_dvd
      rw [show A=insert r ({3,5,7}:Finset ℕ) by rfl,Finset.prod_insert hnmem,hv]
      norm_num [Finset.prod_insert,Finset.prod_singleton]
      exact ⟨3*v,by ring⟩
    have hbudget := budget hP hz (by decide) E hA hk
    have hl (p) (hp : p∈P \ A) : 13≤p := by
      obtain ⟨hpn,hpa⟩ := Finset.mem_sdiff.mp hp
      simp only [A,Finset.mem_insert,Finset.mem_singleton,not_or] at hpa
      exact (minimum p hpn hpa.2.1 hpa.2.2.1 hpa.2.2.2).1
    have hu := upper (L:=13) (c:=1) hP hz E he hA (by decide) hl (by omega)
    rw [show A=insert r ({3,5,7}:Finset ℕ) by rfl,Finset.prod_insert hnmem] at hu
    have hrq : (1:ℚ)/r≤1/256 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr256)
    norm_num [Finset.prod_insert,Finset.prod_singleton] at hu
    norm_num at hrq
    linarith only [hu, hrq]
  · have h13 : 13∉P := fun h => h7 (hlink h)
    by_cases h19 : 19∈P
    · let A : Finset ℕ := {3,5,19}
      have hA : A⊆P := by
        intro p hp
        simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl|rfl <;> assumption
      have hbudget := budget (k:=5) hP hz (by decide) E hA (by decide)
      have hl (p) (hp : p∈P \ A) : 19≤p := by
        obtain ⟨hpn,hpa⟩ := Finset.mem_sdiff.mp hp
        simp only [A,Finset.mem_insert,Finset.mem_singleton,not_or] at hpa
        exact (minimum p hpn hpa.1 hpa.2.1 (fun h => h7 (h ▸ hpn))).2.1 (fun h => h13 (h ▸ hpn))
      have hu := upper (L:=19) (c:=3) hP hz E he hA (by decide) hl (by omega)
      norm_num [A,Finset.prod_insert,Finset.prod_singleton] at hu
    · let A : Finset ℕ := {3,5}
      have hA : A⊆P := by
        intro p hp
        simp only [A,Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl <;> assumption
      have hbudget := budget (k:=3) hP hz (by decide) E hA (by decide)
      have hl (p) (hp : p∈P \ A) : 23≤p := by
        obtain ⟨hpn,hpa⟩ := Finset.mem_sdiff.mp hp
        simp only [A,Finset.mem_insert,Finset.mem_singleton,not_or] at hpa
        exact (minimum p hpn hpa.1 hpa.2 (fun h => h7 (h ▸ hpn))).2.2
          (fun h => h13 (h ▸ hpn)) (fun h => h19 (h ▸ hpn))
      have hu := upper (L:=23) (c:=5) hP hz E he hA (by decide) hl (by omega)
      norm_num [A,Finset.prod_insert,Finset.prod_singleton] at hu

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Binary exponent eight is impossible for a unitary perfect number
having five as a divisor and 257 as its only repeated odd prime. -/
theorem no_eight_257 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (hf : 5∣n) : padicValNat 2 n ≠ 8 := by
  intro ha
  rw [← Nat.factorization_def n Nat.prime_two] at ha
  obtain ⟨hzn,hsimp⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : Nat.Prime 257 := by norm_num
  have hzmem := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzmem (by decide) hsimp
  have he := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 257).mpr rfl).2.2
  have h5mem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5),hf,hn.2.ne'⟩
  have h5 : 5∈(n.primeFactors.erase 2).filter (fun r => ¬r∈({257}:Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,h5mem⟩,by decide⟩
  have hK : ∀ c : ℕ, c.Prime → c∣257^n.factorization 257 → c∈({257}:Finset ℕ) := fun c pc cd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc hz).mp (pc.dvd_of_dvd_pow cd))
  obtain ⟨succ,_,unique,_,_,_,_,_⟩ := facts hP hK E
  have h3 := succ 3 Nat.prime_three (by decide) (by decide) 5 h5 (by decide)
  rw [ha] at E
  apply eight_kernel hP E he h3 h5
  · intro h13
    exact succ 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
  · intro p hp hp3
    exact unique 3 Nat.prime_three (by decide) (by decide) p hp 5 h5 (by omega) (by decide)
end SmallDyadic

namespace SmallExceptional
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- At binary exponent4, the simple3,5 components leave at most one more simple
odd prime. The repeated17 component forces this prime to supply17, hence to be
at least16. The resulting abundancy product is strictly below2. -/
theorem balance17_four_impossible {e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime∧p≠2)
    (E : (2^4+1)*(1+17^e)*(∏p∈P,(p+1))=2^(4+1)*17^e*(∏p∈P,p))
    (he : 2≤e) (h5 : 5∈P) : False := by
  classical
  have hz : Nat.Prime 17 := by norm_num
  have hK : ∀c:ℕ,c.Prime→c∣17^e→c∈({17}:Finset ℕ) := prime_dvd_prime_pow hz
  obtain ⟨F1,-,-,-,-,-,-,-⟩ := facts hP hK E
  have h3 : 3∈P := F1 3 Nat.prime_three (by decide) (by simp) 5 h5 (by decide)
  have hA : ({3,5}:Finset ℕ)⊆P := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl <;> assumption
  have hb := SmallDyadic.budget hP hz (by decide) E hA (k:=3) (by decide)
  have hcard : (P\{3,5}).card≤1 := by omega
  obtain ⟨r,hr,hdr⟩ := SmallDyadic.seed_only_once hP hz E he (by decide)
  have hrA : r∉({3,5}:Finset ℕ) := by
    intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> norm_num at hdr
  have hrlow : 16≤r := by
    have := Nat.le_of_dvd (by omega : 0<r+1) hdr
    omega
  have hmin : ∀p∈P\({3,5}:Finset ℕ),16≤p := by
    intro p hp
    have heq := Finset.card_le_one.mp hcard p hp r (Finset.mem_sdiff.mpr ⟨hr,hrA⟩)
    simpa only [heq] using hrlow
  have hu := SmallDyadic.upper hP hz E he hA (L:=16) (c:=1) (by decide) hmin hcard
  norm_num at hu

/-- Physical exclusion with no hypothesis about7 or3 dividing n. -/
theorem core17_binary_ne_four {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime∧p≠2∧p^2∣n↔p=17) (h5 : 5∣n) :
    padicValNat 2 n≠4 := by
  intro ha
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have hz : Nat.Prime 17 := by norm_num
  have hzmem := Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one hn hzmem (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two,ha] at E
  have he := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hs 17).mpr rfl).2.2
  apply balance17_four_impossible hP E he
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by norm_num,h5,hn.2.ne'⟩⟩,by simp⟩
end SmallExceptional
