import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import LowFermatSupport
import Mathlib

/-! # Weight bounds for the ordinary low Fermat branch

The private weight table, terminal bounds and the three support cases
are from @jflee88's upstream PR #44660 (revision 962282457209).
They use the registered master product inequality. We expose a
common rational upper bound for the three ordinary tables so that
different finite sets of terminal factors can be checked for each z.
-/

namespace OrdinaryWeightTable


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (S_sq facts kernel_balance_one
  master_gen mersenne_bound zleaf_bound fiber_bound two_pow_of_no_odd_prime
  two_pow_mul_pow_of_odd_primes_eq one_add_le_B B_anti B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
theorem kk_le {z e a b : ℕ} (ha : 1 ≤ a) (hz : a ≤ z) (he : b ≤ e) :
    (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) ≤ ((1 + a ^ b : ℕ) : ℚ) / ((a ^ b : ℕ) : ℚ) := by
  have hab : a ^ b ≤ z ^ e :=
    (Nat.pow_le_pow_left hz b).trans (Nat.pow_le_pow_right (by omega) he)
  have ha0 : 0 < a ^ b := pow_pos (by omega) b
  have hab' : ((a ^ b : ℕ) : ℚ) ≤ ((z ^ e : ℕ) : ℚ) := by exact_mod_cast hab
  have ha0' : (0 : ℚ) < ((a ^ b : ℕ) : ℚ) := by exact_mod_cast ha0
  rw [div_le_div_iff₀ (lt_of_lt_of_le ha0' hab') ha0', Nat.cast_add, Nat.cast_add, Nat.cast_one]
  linarith

private theorem balance_q {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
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

private theorem lower_kill {m e z : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h2 : (2 : ℚ) ≤ ∏ p ∈ S, (1 + 1 / (p : ℚ))) : False := by
  have hb := balance_q hP (pow_pos hz.pos e) E
  have hle : ∏ p ∈ S, (1 + 1 / (p : ℚ)) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hS (fun p _ => by positivity) (fun p _ _ => by
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith)
  have ht : (0 : ℚ) < 1 / (2 : ℚ) ^ m := by positivity
  have hzq : (0 : ℚ) < ((z ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hz.pos e
  have hK : (1 : ℚ) ≤ ((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ) := by
    rw [le_div_iff₀ hzq, Nat.cast_add, Nat.cast_one]
    linarith
  have hP2 : (2 : ℚ) ≤ ∏ p ∈ P, (1 + 1 / (p : ℚ)) := h2.trans hle
  have h3 : (1 + 1 / (2 : ℚ) ^ m) * 1 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have h4 : (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) * 2 ≤
      (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ∏ p ∈ P, (1 + 1 / (p : ℚ)) :=
    mul_le_mul_of_nonneg_left hP2 (by positivity)
  linarith

private theorem five_dvd_two_pow_add_one {m : ℕ} (hm : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have h : (2 ^ (4 * j + 2) + 1) % 5 = 0 := by
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  exact Nat.dvd_of_mod_eq_zero h

private theorem setup5 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hz7 : 7 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) :
    3 ∈ P ∧ 5 ∈ P ∧ (∀ p ∈ P, ¬ 5 ∣ p + 1) ∧ (∀ p ∈ P, 3 ∣ p + 1 → p = 5) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, F2, F3, F4, -, -, -, -⟩ := facts hP hK E
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5 : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one hm
  have h5P : 5 ∈ P := F2 5 (by norm_num) (by norm_num) h5z h5
  have h3P : 3 ∈ P := F1 3 Nat.prime_three (by norm_num) h3z 5 h5P (by norm_num)
  exact ⟨h3P, h5P, F4 5 (by norm_num) (by norm_num) h5z h5,
    fun p hp h3 => F3 3 Nat.prime_three (by norm_num) h3z p hp 5 h5P h3 (by norm_num)⟩

private theorem nx7 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 7 ∣ p + 1) (hsq : ¬ 7 * 7 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 7 ≤ c') :
    p = 13 ∨ 181 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 26 := by omega
  obtain rfl : p = 7 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 5 (by norm_num) (by norm_num) h5z (by decide); omega)

private theorem nx13 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 13 ∣ p + 1) (hsq : ¬ 13 * 13 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 13 ≤ c') :
    p = 103 ∨ 883 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h11z : (11 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 68 := by omega
  obtain rfl : p = 13 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) h7z (by decide); omega)
    | (have := hl 11 (by norm_num) (by norm_num) h11z (by decide); omega)

private theorem nx31 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c') :
    p = 61 ∨ 991 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 32 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 5 (by norm_num) (by norm_num) h5z (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) h7z (by decide); omega)

private theorem nx61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;> first | omega | (norm_num at hp)

private theorem nx103 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 103 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 103 ≤ c') :
    823 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 103 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)

private theorem nx127 {z p : ℕ} (hz : 17 ≤ z) (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    4063 ≤ p := by
  have h3z : (3 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h5z : (5 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  have h13z : (13 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 32 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) h3z (by decide); omega)
    | (have := hl 5 (by norm_num) (by norm_num) h5z (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) h7z (by decide); omega)
    | (have := hl 13 (by norm_num) (by norm_num) h13z (by decide); omega)

private theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hw : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hw

/-- A version of the table of PR #44660 allowing the simple prime five
to have a supplier. The factor u bounds the weight of every such supplier. -/
theorem table_with_five_weight {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h5P : 5 ∈ P) (u : ℚ) (hu1 : 1 ≤ u) (hu2 : u ≤ 5/4)
    (h5c : ∀ p ∈ P, 5 ∣ p+1 → ((p:ℚ)+1)/((p:ℚ)-1) ≤ u) (b7 b13 b31 b61 b103 b127 : ℚ)
    (h7 : 1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 ≤ 4 / 3 ∧ (b7 = 4 / 3 ∨ (∀ p ∈ P, ¬ 7 ∣ p + 1) ∨
      (13 ∈ P ∧ 8 / 7 * b13 ≤ b7) ∨ (13 ∉ P ∧ 8 / 7 * (182 / 180) ≤ b7))))
    (h13 : 1 ≤ b13 ∧ (13 ∈ P → 14 / 13 ≤ b13 ∧ b13 ≤ 7 / 6 ∧ (b13 = 7 / 6 ∨
      (∀ p ∈ P, ¬ 13 ∣ p + 1) ∨ (103 ∈ P ∧ 14 / 13 * b103 ≤ b13) ∨
      (103 ∉ P ∧ 14 / 13 * (884 / 882) ≤ b13))))
    (h31 : 1 ≤ b31 ∧ (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (b31 = 16 / 15 ∨
      (∀ p ∈ P, ¬ 31 ∣ p + 1) ∨ (61 ∈ P ∧ 32 / 31 * b61 ≤ b31) ∨
      (61 ∉ P ∧ 32 / 31 * (992 / 990) ≤ b31))))
    (h61 : 1 ≤ b61 ∧ (61 ∈ P → 62 / 61 ≤ b61 ∧ b61 ≤ 31 / 30 ∧ (b61 = 31 / 30 ∨
      (∀ p ∈ P, ¬ 61 ∣ p + 1) ∨ 62 / 61 * (488 / 486) ≤ b61)))
    (h103 : 1 ≤ b103 ∧ (103 ∈ P → 104 / 103 ≤ b103 ∧ b103 ≤ 52 / 51 ∧ (b103 = 52 / 51 ∨
      (∀ p ∈ P, ¬ 103 ∣ p + 1) ∨ 104 / 103 * (824 / 822) ≤ b103)))
    (h127 : 1 ≤ b127 ∧ (127 ∈ P → 128 / 127 ≤ b127 ∧ b127 ≤ 64 / 63 ∧ (b127 = 64 / 63 ∨
      (∀ p ∈ P, ¬ 127 ∣ p + 1) ∨ 128 / 127 * (4064 / 4062) ≤ b127))) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        (((8 / 5 * u) * b7 * b31 * b127 * (2048 / 2047)) *
          ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
  classical
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP hK E
  have hcz : ∀ c ∈ P, c ∉ ({z} : Finset ℕ) := fun c hc => by
    rw [Finset.mem_singleton]
    rintro rfl
    exact hzP hc
  obtain ⟨β, hβ3, hβ5, hβ7, hβ13, hβ31, hβ61, hβ103, hβ127, hβ⟩ : ∃ β : ℕ → ℚ, β 3 = (8 / 5 * u) ∧
      β 5 = (6 / 5 * u) ∧ β 7 = b7 ∧ β 13 = b13 ∧ β 31 = b31 ∧ β 61 = b61 ∧ β 103 = b103 ∧ β 127 = b127 ∧
      ∀ x : ℕ, x ≠ 3 → x ≠ 5 → x ≠ 7 → x ≠ 13 → x ≠ 31 → x ≠ 61 → x ≠ 103 → x ≠ 127 →
        β x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
    ⟨fun x => if x = 3 then (8 / 5 * u) else if x = 5 then (6 / 5 * u) else if x = 7 then b7
      else if x = 13 then b13 else if x = 31 then b31 else if x = 61 then b61
      else if x = 103 then b103 else if x = 127 then b127 else ((x : ℚ) + 1) / ((x : ℚ) - 1),
      by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      fun x h1 h2 h3 h4 h5 h6 h7 h8 => by simp [h1, h2, h3, h4, h5, h6, h7, h8]⟩
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [hβ3]; norm_num; constructor <;> linarith
    by_cases e5 : p = 5
    · subst e5; rw [hβ5]; norm_num; constructor <;> linarith
    by_cases e7 : p = 7
    · subst e7; obtain ⟨hlo, hhi, -⟩ := h7.2 hp; rw [hβ7]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e13 : p = 13
    · subst e13; obtain ⟨hlo, hhi, -⟩ := h13.2 hp; rw [hβ13]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e31 : p = 31
    · subst e31; obtain ⟨hlo, hhi, -⟩ := h31.2 hp; rw [hβ31]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e61 : p = 61
    · subst e61; obtain ⟨hlo, hhi, -⟩ := h61.2 hp; rw [hβ61]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e103 : p = 103
    · subst e103; obtain ⟨hlo, hhi, -⟩ := h103.2 hp; rw [hβ103]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    by_cases e127 : p = 127
    · subst e127; obtain ⟨hlo, hhi, -⟩ := h127.2 hp; rw [hβ127]
      exact ⟨le_trans (by norm_num) hlo, le_trans hhi (by norm_num)⟩
    rw [hβ p e3 e5 e7 e13 e31 e61 e103 e127]
    exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hsp : ∀ c : ℕ, β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) →
      c = 3 ∨ c = 5 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 103 ∨ c = 127 := by
    intro c hc
    by_contra hcon
    push Not at hcon
    exact hc (hβ c hcon.1 hcon.2.1 hcon.2.2.1 hcon.2.2.2.1 hcon.2.2.2.2.1 hcon.2.2.2.2.2.1
      hcon.2.2.2.2.2.2.1 hcon.2.2.2.2.2.2.2)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({z} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hl hne
    have hpp := (hP p hp).1
    have hwp := (hBd p hp).2
    rcases hsp c hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hp5 : p = 5 :=
        F3 3 Nat.prime_three (by norm_num) (hcz 3 hc) p hp 5 h5P hd (by norm_num)
      rw [hp5, hβ5, hβ3]; norm_num; ring_nf; rfl
    · rw [hβ5]
      exact (mul_le_mul_of_nonneg_left (hwp.trans (h5c p hp hd)) (by positivity : (0:ℚ) ≤ 1+1/5)).trans (by ring_nf; rfl)
    · obtain ⟨-, -, hmenu⟩ := h7.2 hc
      rw [hβ7]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ7, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · have hpn : p = 13 :=
          F3 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp 13 hnP hd (by norm_num)
        rw [hpn, hβ13]
        refine le_trans (le_of_eq ?_) hw; norm_num
      · rcases nx7 hz17 hpp hd (F6 7 (by norm_num) (by norm_num) (hcz 7 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 7) (N := 181) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h13.2 hc
      rw [hβ13]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ13, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · have hpn : p = 103 :=
          F3 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp 103 hnP hd (by norm_num)
        rw [hpn, hβ103]
        refine le_trans (le_of_eq ?_) hw; norm_num
      · rcases nx13 hz17 hpp hd (F6 13 (by norm_num) (by norm_num) (hcz 13 hc) p hp) hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 13) (N := 883) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h31.2 hc
      rw [hβ31]
      rcases hmenu with heq | hcl | ⟨hnP, hw⟩ | ⟨hnn, hw⟩
      · exact absurd (by rw [hβ31, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · have hpn : p = 61 :=
          F3 31 (by norm_num) (by norm_num) (hcz 31 hc) p hp 61 hnP hd (by norm_num)
        rw [hpn, hβ61]
        refine le_trans (le_of_eq ?_) hw; norm_num
      · rcases nx31 hz17 hpp hd hl with rfl | hfar
        · exact absurd hp hnn
        · exact far_step (c := 31) (N := 991) (by norm_num) hfar hwp
            (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h61.2 hc
      rw [hβ61]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ61, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 61) (N := 487) (by norm_num) (nx61 hpp hd) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h103.2 hc
      rw [hβ103]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ103, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 103) (N := 823) (by norm_num) (nx103 hz17 hpp hd hl) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
    · obtain ⟨-, -, hmenu⟩ := h127.2 hc
      rw [hβ127]
      rcases hmenu with heq | hcl | hw
      · exact absurd (by rw [hβ127, heq]; norm_num) hne
      · exact absurd hd (hcl p hp)
      · exact far_step (c := 127) (N := 4063) (by norm_num) (nx127 hz17 hpp hd hl) hwp
          (le_trans (le_of_eq (by norm_num)) hw)
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E β hBd h4
  have hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z := fun x hx c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  refine ⟨L, hLP, hleaf, ?_⟩
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx =>
    lt_of_lt_of_le (by positivity) (hBd x (hLP hx)).1
  have hBq : ∀ x ∈ L, β x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx => (hBd x (hLP hx)).2
  have hM : ∏ x ∈ L.filter (fun x => ¬ z ∣ x + 1), β x ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro x hx; exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hxz (hleaf x hxL c hc h2 hd ▸ hd))
    · intro x hx; have hxL := (Finset.mem_filter.mp hx).1; exact ⟨hpos x hxL, hBq x hxL⟩
    · rw [hβ3, hβ7, hβ31, hβ127]; exact ⟨by linarith, h7.1, h31.1, h127.1⟩
  rw [hβ3, hβ7, hβ31, hβ127] at hM
  have hZ : ∏ x ∈ L.filter (fun x => z ∣ x + 1), β x ≤
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod (fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (fun x hx => hBq x (Finset.mem_filter.mp hx).1)
  have hX : ∏ x ∈ L, β x ≤ ((8 / 5 * u) * b7 * b31 * b127 * (2048 / 2047)) *
      ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => z ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx => (hpos x (Finset.mem_filter.mp hx).1).le)
      (by
        have := h7.1
        have := h31.1
        have := h127.1
        have hu : 0 ≤ u := by linarith
        positivity)
  exact hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))

private theorem table_master {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (h5P : 5 ∈ P) (h5c : ∀ p ∈ P, ¬ 5 ∣ p + 1) (b7 b13 b31 b61 b103 b127 : ℚ)
    (h7 : 1 ≤ b7 ∧ (7 ∈ P → 8 / 7 ≤ b7 ∧ b7 ≤ 4 / 3 ∧ (b7 = 4 / 3 ∨ (∀ p ∈ P, ¬ 7 ∣ p + 1) ∨
      (13 ∈ P ∧ 8 / 7 * b13 ≤ b7) ∨ (13 ∉ P ∧ 8 / 7 * (182 / 180) ≤ b7))))
    (h13 : 1 ≤ b13 ∧ (13 ∈ P → 14 / 13 ≤ b13 ∧ b13 ≤ 7 / 6 ∧ (b13 = 7 / 6 ∨
      (∀ p ∈ P, ¬ 13 ∣ p + 1) ∨ (103 ∈ P ∧ 14 / 13 * b103 ≤ b13) ∨
      (103 ∉ P ∧ 14 / 13 * (884 / 882) ≤ b13))))
    (h31 : 1 ≤ b31 ∧ (31 ∈ P → 32 / 31 ≤ b31 ∧ b31 ≤ 16 / 15 ∧ (b31 = 16 / 15 ∨
      (∀ p ∈ P, ¬ 31 ∣ p + 1) ∨ (61 ∈ P ∧ 32 / 31 * b61 ≤ b31) ∨
      (61 ∉ P ∧ 32 / 31 * (992 / 990) ≤ b31))))
    (h61 : 1 ≤ b61 ∧ (61 ∈ P → 62 / 61 ≤ b61 ∧ b61 ≤ 31 / 30 ∧ (b61 = 31 / 30 ∨
      (∀ p ∈ P, ¬ 61 ∣ p + 1) ∨ 62 / 61 * (488 / 486) ≤ b61)))
    (h103 : 1 ≤ b103 ∧ (103 ∈ P → 104 / 103 ≤ b103 ∧ b103 ≤ 52 / 51 ∧ (b103 = 52 / 51 ∨
      (∀ p ∈ P, ¬ 103 ∣ p + 1) ∨ 104 / 103 * (824 / 822) ≤ b103)))
    (h127 : 1 ≤ b127 ∧ (127 ∈ P → 128 / 127 ≤ b127 ∧ b127 ≤ 64 / 63 ∧ (b127 = 64 / 63 ∨
      (∀ p ∈ P, ¬ 127 ∣ p + 1) ∨ 128 / 127 * (4064 / 4062) ≤ b127))) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        ((8 / 5 * b7 * b31 * b127 * (2048 / 2047)) *
          ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))) := by
  simpa only [mul_one] using table_with_five_weight hP hz hz17 E hzP h5P 1 (by norm_num) (by norm_num)
    (fun p hp hd => (h5c p hp hd).elim) b7 b13 b31 b61 b103 b127 h7 h13 h31 h61 h103 h127

theorem table_close {m a0 : ℕ} {KK C Z KKb Zb : ℚ} (hm : a0 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * (C * Z))
    (hKK0 : 0 ≤ KK) (hKK : KK ≤ KKb) (hC : 0 ≤ C) (hZ0 : 0 ≤ Z) (hZ : Z ≤ Zb)
    (hnum : (1 + 1 / (2 : ℚ) ^ a0) * KKb * (C * Zb) < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ a0 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * (C * Z) ≤ (1 + 1 / (2 : ℚ) ^ a0) * KKb * (C * Zb) := by
    apply mul_le_mul _ (mul_le_mul_of_nonneg_left hZ hC) (mul_nonneg hC hZ0) _
    · exact mul_le_mul (by linarith) hKK hKK0 (by positivity)
    · exact mul_nonneg (by positivity) (hKK0.trans hKK)
  linarith

theorem kill_7_13_31 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h31 : 31 ∈ P) : False := by
  refine lower_kill hP hz E (S := {3, 5, 7, 13, 31}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

theorem kill_7_13_103_127 {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (h103 : 103 ∈ P) (h127 : 127 ∈ P) :
    False := by
  refine lower_kill hP hz E (S := {3, 5, 7, 13, 103, 127}) ?_ ?_
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num

private theorem zleaves_skip {z s : ℕ} (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → ¬ (2 ^ k * z - 1).Prime) {L : Finset ℕ}
    (hLp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hleaf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) :
    ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
      ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) *
        (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2)) := by
  classical
  have hzpow : ∀ k : ℕ, ¬ z ∣ 2 ^ k := fun k h => by
    have := (Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp (hz.dvd_of_dvd_pow h)
    omega
  have hform : ∀ x ∈ L.filter (fun x => z ∣ x + 1),
      ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ x + 1 = 2 ^ k * z ^ j := by
    intro x hx
    obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := x + 1) (z := z) (by omega)
      (hleaf x hxL)
    refine ⟨k, j, ?_, ?_, hkj⟩
    · by_contra hk
      have hk0 : k = 0 := by omega
      subst hk0
      have hodd : Odd x := (hLp x hxL).1.odd_of_ne_two (hLp x hxL).2
      have hzo : Odd (z ^ j) := Odd.pow (hz.odd_of_ne_two (by omega))
      rw [pow_zero, one_mul] at hkj; rw [← hkj] at hzo
      rcases hodd with ⟨u, hu⟩; rcases hzo with ⟨v, hv⟩; omega
    · by_contra hj
      have hj0 : j = 0 := by omega
      subst hj0; rw [pow_zero, mul_one] at hkj; rw [hkj] at hxz; exact hzpow k hxz
  have hB0 : ∀ x ∈ L, (0 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := fun x hx =>
    B_nonneg (hLp x hx).1.one_lt.le
  have hA : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => z ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) :=
    zleaf_bound (z := z) (by omega) 2 (by norm_num) _ (fun x hx => by
      obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
      obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
      refine ⟨k, j, hk, ?_, hkj⟩
      by_contra hj2
      have hj1 : j = 1 := by omega
      subst hj1; rw [hkj, pow_one, pow_two] at hzz
      exact hzpow k (Nat.dvd_of_mul_dvd_mul_right hz.pos hzz))
  have hB' : ∏ x ∈ (L.filter (fun x => z ∣ x + 1)).filter (fun x => ¬ z ^ 2 ∣ x + 1),
      (((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤
        ((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2) :=
    fiber_bound (u := 2 ^ s * z)
      (le_trans (by omega : 3 ≤ z) (Nat.le_mul_of_pos_left z (pow_pos (by norm_num) s))) _
      (fun x hx => by
        obtain ⟨hx1, hzz⟩ := Finset.mem_filter.mp hx
        obtain ⟨k, j, hk, hj, hkj⟩ := hform x hx1
        have hj1 : j = 1 := by
          by_contra hne; apply hzz; rw [hkj]
          exact Dvd.dvd.mul_left (pow_dvd_pow z (by omega)) _
        rw [hj1, pow_one] at hkj
        have hxL : x ∈ L := (Finset.mem_filter.mp hx1).1
        have hks : s < k := by
          by_contra hle
          have hx' : x = 2 ^ k * z - 1 := by omega
          exact hs k hk (by omega) (hx' ▸ (hLp x hxL).1)
        refine ⟨k - s, by omega, ?_⟩
        rw [hkj, ← mul_assoc, ← pow_add]; congr 2; omega)
  rw [← Finset.prod_filter_mul_prod_filter_not (L.filter (fun x => z ∣ x + 1))
    (fun x => z ^ 2 ∣ x + 1)]
  refine mul_le_mul hA hB' (Finset.prod_nonneg fun x hx => ?_) ?_
  · exact hB0 x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  · have h5 : (5 : ℚ) ≤ z := by exact_mod_cast hz5
    exact div_nonneg (by positivity) (by nlinarith)

private theorem table_finish_skip {m e z a0 e0 s : ℕ} {P : Finset ℕ} {C : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz5 : 5 ≤ z)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → ¬ (2 ^ k * z - 1).Prime)
    (hm : a0 ≤ m) (he : e0 ≤ e) (hC : 0 ≤ C)
    (hex : ∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        (C * ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))))
    (hnum : (1 + 1 / (2 : ℚ) ^ a0) * (((1 + z ^ e0 : ℕ) : ℚ) / ((z ^ e0 : ℕ) : ℚ)) *
      (C * (((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) *
        (((2 ^ s * z : ℕ) : ℚ) / (((2 ^ s * z : ℕ) : ℚ) - 2)))) < 2) : False := by
  obtain ⟨L, hLP, hleaf, hmain⟩ := hex
  have hZ := zleaves_skip hz hz5 hs (fun x hx => hP x (hLP hx)) hleaf
  exact table_close hm hmain (by positivity) (kk_le (by omega) (le_refl z) he) hC
    (Finset.prod_nonneg fun x hx =>
      B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le) hZ hnum


def weightCap : ℚ := 8388608 / 4206585

def envelope (m e z : ℕ) (P : Finset ℕ) (C : ℚ) : Prop :=
  (∃ L : Finset ℕ, L ⊆ P ∧ (∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = z) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * (((1 + z ^ e : ℕ) : ℚ) / ((z ^ e : ℕ) : ℚ)) *
        (C * ∏ x ∈ L.filter (fun x => z ∣ x + 1), (((x : ℚ) + 1) / ((x : ℚ) - 1))))

private theorem enlarge {m e z : ℕ} {P : Finset ℕ} {C : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h : envelope m e z P C)
    (hle : C ≤ weightCap) : envelope m e z P weightCap := by
  obtain ⟨L,hLP,leaf,h⟩ := h
  refine ⟨L,hLP,leaf,h.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle
    (Finset.prod_nonneg fun x hx => B_nonneg (hP x (hLP (Finset.mem_filter.mp hx).1)).1.one_lt.le)) (by positivity)

theorem ordinary_weight_envelope {m e z : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hz : z.Prime) (hz17 : 17 ≤ z)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (hzP : z ∉ P) (hm4 : m % 4 = 2) : envelope m e z P weightCap := by
  classical
  obtain ⟨h3P, h5P, h5c, -⟩ := setup5 hP hz (by omega) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) := fun c hc hcd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hcd))
  obtain ⟨F1, -, -, -, -, -, -, -⟩ := facts hP hK E
  have h7z : (7 : ℕ) ∉ ({z} : Finset ℕ) := by rw [Finset.mem_singleton]; omega
  by_cases h13 : 13 ∈ P
  · have h7 : 7 ∈ P := F1 7 (by norm_num) (by norm_num) h7z 13 h13 (by norm_num)
    by_cases h31 : 31 ∈ P
    · exact (kill_7_13_31 hP hz E h3P h5P h7 h13 h31).elim
    · by_cases h103 : 103 ∈ P
      · by_cases h127 : 127 ∈ P
        · exact (kill_7_13_103_127 hP hz E h3P h5P h7 h13 h103 h127).elim
        · exact enlarge hP
            (table_master hP hz (by omega) E hzP h5P h5c
              (8 / 7 * (14 / 13 * (104 / 103 * (824 / 822))))
              (14 / 13 * (104 / 103 * (824 / 822))) 1 (31 / 30) (104 / 103 * (824 / 822)) 1
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, le_refl _⟩))⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h103, le_refl _⟩))⟩⟩
              ⟨le_refl _, fun h => absurd h h31⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
              ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩
              ⟨le_refl _, fun h => absurd h h127⟩)
            (by norm_num [weightCap])
      · exact enlarge hP
          (table_master hP hz (by omega) E hzP h5P h5c
            (8 / 7 * (14 / 13 * (884 / 882))) (14 / 13 * (884 / 882)) 1
            (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inl ⟨h13, le_refl _⟩))⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h103, le_refl _⟩))⟩⟩
            ⟨le_refl _, fun h => absurd h h31⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
            ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩)
          (by norm_num [weightCap])
  · exact enlarge hP
      (table_master hP hz (by omega) E hzP h5P h5c
        (8 / 7 * (182 / 180)) 1 (16 / 15)
        (31 / 30) (52 / 51) (128 / 127 * (4064 / 4062))
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (Or.inr ⟨h13, le_refl _⟩))⟩⟩
        ⟨le_refl _, fun h => absurd h h13⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, le_refl _, Or.inl rfl⟩⟩
        ⟨by norm_num, fun _ => ⟨by norm_num, by norm_num, Or.inr (Or.inr (le_refl _))⟩⟩)
      (by norm_num [weightCap])


/-- The first s candidate linear terminal factors are all composite.
The exact rational test is sufficient for a binary exponent below 22. -/
theorem ordinary_skip_bound {n z s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz17 : 17 ≤ z)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (hm4 : padicValNat 2 n % 4 = 2)
    (hs : ∀ k : ℕ, 1 ≤ k → k ≤ s → ¬ (2^k*z-1).Prime)
    (hnum : (1 + 1 / (2 : ℚ)^22) * (((1+z^2 : ℕ) : ℚ) / ((z^2 : ℕ) : ℚ)) *
      (weightCap * (((z : ℚ)^2 / ((z : ℚ)^2 - 3)) *
        (((2^s*z : ℕ) : ℚ) / (((2^s*z : ℕ) : ℚ)-2)))) < 2) :
    padicValNat 2 n ≤ 21 := by
  by_contra hcontra
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hsingle
  have hz2 : z ≠ 2 := by omega
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hzpf hz2 hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have he2 := (hz.pow_dvd_iff_le_factorization hn.2.ne').mp ((hsingle z).mpr rfl).2.2
  have hzP : z ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)) :=
    fun hmem => (Finset.mem_filter.mp hmem).2 (by simp)
  exact table_finish_skip (a0:=22) (e0:=2) hP hz (by omega) hs (by omega) he2
    (by norm_num [weightCap]) (ordinary_weight_envelope hP hz hz17 E hzP hm4) hnum

/- The following binary valuation exhaustion is from @RubberDuckDebug316's PR #45724. -/
private theorem exhausted {m z e : ℕ} {P A : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (zp : z.Prime) (z2 : z≠2) (Ain : A⊆P) (full : 2^(m+1)∣∏ p∈A,(p+1))
    (E : (2^m+1)*(1+z^e)*(∏ p∈P,(p+1))=2^(m+1)*z^e*(∏ p∈P,p)) : False := by
  have even : 2∣1+z^e := by
    have odd := (zp.odd_of_ne_two z2).pow (n:=e)
    rw [add_comm]
    exact even_iff_two_dvd.mp odd.add_one
  have lower := full.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) Ain)
  have dv := (mul_dvd_mul even lower).mul_left (2^m+1)
  rw [←mul_assoc,E,Nat.mul_comm 2 (2^(m+1)),Nat.mul_assoc (2^(m+1))] at dv
  have h := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(m+1)) dv
  rcases Nat.prime_two.dvd_mul.mp h with dz|dp
  · exact z2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two zp).mp (Nat.prime_two.dvd_of_dvd_pow dz)).symm
  · obtain ⟨p,hp,h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp dp
    exact (hP p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP p hp).1).mp h2p).symm

/-- In the ordinary branch, the easy exponents 2 and 6 already exhaust
the binary valuation. At exponent 18, 109 would consume a second five
unless it were the repeated prime. In that case 3,5,7,13,37 already
give an excess in the unitary product. -/
theorem ordinary_small_exponent_impossible {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hne7 : z ≠ 7) (hne13 : z ≠ 13)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (ha : padicValNat 2 n % 4 = 2) (hsmall : padicValNat 2 n ≤ 21) : False := by
  obtain ⟨m,hm,oddm,dclass,_⟩ := LowFermatSeed.ordinary_seed_constraints hn hz h7 hs ha
  rw [← Nat.factorization_def n Nat.prime_two] at hsmall
  have hmclass := dclass m (dvd_refl m)
  have hm3 : m=1 ∨ m=3 ∨ m=9 := by omega
  obtain ⟨hzN,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have z2 : z≠2 := by omega
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzN,hn.2.ne'⟩) z2 hsimple
  let P := (n.primeFactors.erase 2).filter (fun p => ¬p∈({z} : Finset ℕ))
  change ∀ q ∈ P, _ at hP
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c pc cd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq pc hz).mp (pc.dvd_of_dvd_pow cd))
  obtain ⟨succ,seed,_,clash,_,_,_,_⟩ := facts hP hK E
  have hd5 : 5 ∣ 2^n.factorization 2+1 := by rw [hm,pow_mul]; simpa using oddm.nat_add_dvd_pow_add_pow 4 1
  have h5 := seed 5 (by decide) (by decide) (by simp;omega) hd5
  have h3 := succ 3 (by decide) (by decide) (by simp;omega) 5 h5 (by decide)
  rcases hm3 with h | h | h
  · have h2 : n.factorization 2=2 := by omega
    apply exhausted hP hz z2 (A:={3,5}) ?_ ?_ E
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl <;> assumption
    · rw [h2]; decide
  · have h6 : n.factorization 2=6 := by omega
    have h13 := seed 13 (by decide) (by decide) (by simpa using (Ne.symm hne13)) (by rw [h6];decide)
    have h7p := succ 7 (by decide) (by decide) (by simpa using (Ne.symm hne7)) 13 h13 (by decide)
    apply exhausted hP hz z2 (A:={3,5,7,13}) ?_ ?_ E
    · intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl <;> assumption
    · rw [h6]; decide
  · have h18 : n.factorization 2=18 := by omega
    by_cases he : z=109
    · subst z
      have h13 := seed 13 (by decide) (by decide) (by decide) (by rw [h18];decide)
      have h37 := seed 37 (by decide) (by decide) (by decide) (by rw [h18];decide)
      have h7p := succ 7 (by decide) (by decide) (by decide) 13 h13 (by decide)
      apply lower_kill hP hz E (S:={3,5,7,13,37}) ?_ ?_
      · intro p hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl|rfl|rfl|rfl|rfl <;> assumption
      · rw [Finset.prod_insert (by decide),Finset.prod_insert (by decide),
          Finset.prod_insert (by decide),Finset.prod_insert (by decide),Finset.prod_singleton]
        norm_num
    · have h109 := seed 109 (by decide) (by decide) (by simpa using (Ne.symm he)) (by rw [h18];decide)
      exact clash 5 (by decide) (by decide) (by simp;omega) hd5 109 h109 (by decide)

end OrdinaryWeightTable
