import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1

/-!
# A sharper exponent-eleven residual weight certificate

The generic t-weighted compression and leaf classification below are copied
from @DPS0340's merged reduction #43040, commit
61ceba4b041c76d37550a5c8138ea90a64b436b7. They build on @adammcarter's
Graham path/factor-balance machinery and @studer/@npnelson's exponent-eleven
normalization (#35627/#40320). The new rational weights exclude simultaneous
absence of 19 and 29 under the seven-unit 3-budget; no asymptotic claim or
unconditional contradiction for the full problem is asserted.
-/
namespace Erdos1052NoNineteen
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_child two_mul_le B_step B_anti
  B_nonneg mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one)

theorem path_bound_w (g : ℕ  →  ℕ) (α β : ℕ  →  ℚ) : ∀ (n : ℕ) (P : Finset ℕ), P.card = n  →
    (∀ p ∈ P, 0 < α p)  →
    (∀ p ∈ P, g p ∈ P  →  g p < p)  →
    (∀ p ∈ P, ∀ p' ∈ P, g p ∈ P  →  g p = g p'  →  p = p')  →
    (∀ p ∈ P, α p ≤ β p)  →
    (∀ p ∈ P, g p ∈ P  →  α (g p) * β p ≤ β (g p))  →
    ∏ p ∈ P, α p ≤ ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
  intro n
  induction n with
  | zero =>
    intro P hP _ _ _ _ _
    rw [Finset.card_eq_zero.mp hP]
    simp
  | succ n ih =>
    intro P hcard hαpos hlt hinj hβ hstep
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqP, hqmin⟩ : ∃ q ∈ P, ∀ p ∈ P, q ≤ p :=
      ⟨P.min' hne, Finset.min'_mem P hne, fun p hp => Finset.min'_le P p hp⟩
    have hgq : g q ∉ P := fun h => absurd (hqmin _ h) (not_le.mpr (hlt q hqP h))
    have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => lt_of_lt_of_le (hαpos p hp) (hβ p hp)
    have hmem : ∀ x, x ∈ P.erase q  →  x ∈ P := fun x hx => Finset.mem_of_mem_erase hx
    have ih' := ih (P.erase q) (by rw [Finset.card_erase_of_mem hqP, hcard]; rfl)
      (fun p hp => hαpos p (hmem p hp))
      (fun p hp hg => hlt p (hmem p hp) (hmem _ hg))
      (fun p hp p' hp' hg he => hinj p (hmem p hp) p' (hmem p' hp') (hmem _ hg) he)
      (fun p hp => hβ p (hmem p hp))
      (fun p hp hg => hstep p (hmem p hp) (hmem _ hg))
    have hqL : q ∈ P.filter (fun q => g q ∉ P) := Finset.mem_filter.mpr ⟨hqP, hgq⟩
    have hrest0 : 0 ≤ ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x :=
      Finset.prod_nonneg fun x hx =>
        (hβpos x (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1).le
    have hq0 : 0 ≤ α q := (hαpos q hqP).le
    have key : α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x ≤
        β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := by
      by_cases hpar : ∃ p ∈ P, g p = q
      · obtain ⟨p, hpP, hpq⟩ := hpar
        have hpne : p ≠ q := by
          intro h
          have := hlt p hpP (hpq ▸ hqP)
          omega
        have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            insert p ((P.filter (fun q => g q ∉ P)).erase q) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            by_cases hgx : g x = q
            · left
              exact (hinj p hpP x hxP (hpq ▸ hqP) (hpq.trans hgx.symm)).symm
            · right
              exact ⟨hxq, hxP, fun h => hx hgx h⟩
          · rintro (rfl | ⟨hxq, hxP, hx⟩)
            · exact ⟨⟨hpne, hpP⟩, fun h => absurd hpq h⟩
            · exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        have hnotin : p ∉ (P.filter (fun q => g q ∉ P)).erase q := by
          intro h
          exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).2 (hpq ▸ hqP)
        rw [hset, Finset.prod_insert hnotin, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hrest0
        have := hstep p hpP (hpq ▸ hqP)
        rwa [hpq] at this
      · have hset : (P.erase q).filter (fun x => g x ∉ P.erase q) =
            (P.filter (fun q => g q ∉ P)).erase q := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, not_and]
          constructor
          · rintro ⟨⟨hxq, hxP⟩, hx⟩
            exact ⟨hxq, hxP, fun h => hx (fun hgx => hpar ⟨x, hxP, hgx⟩) h⟩
          · rintro ⟨hxq, hxP, hx⟩
            exact ⟨⟨hxq, hxP⟩, fun _ h => hx h⟩
        rw [hset]
        exact mul_le_mul_of_nonneg_right (hβ q hqP) hrest0
    calc ∏ p ∈ P, α p
        = α q * ∏ p ∈ P.erase q, α p := (Finset.mul_prod_erase P α hqP).symm
      _ ≤ α q * ∏ x ∈ (P.erase q).filter (fun x => g x ∉ P.erase q), β x :=
          mul_le_mul_of_nonneg_left ih' hq0
      _ ≤ β q * ∏ x ∈ (P.filter (fun q => g q ∉ P)).erase q, β x := key
      _ = ∏ q ∈ P.filter (fun q => g q ∉ P), β q :=
          Finset.mul_prod_erase (P.filter (fun q => g q ∉ P)) β hqL

/-- `t`-weighted `master_gen` with penalty `t ^ padicValNat 3 (p + 1)` at every prime `p ∈ P`. -/
theorem master_gen_t {m K K' r : ℕ} {N P : Finset ℕ} {t : ℚ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime  →  c ∣ K  →  c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (ht : 1 ≤ t) (hrem : ∑ p ∈ P, padicValNat 3 (p + 1) ≤ r)
    (β : ℕ  →  ℚ)
    (hB : ∀ p ∈ P, (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1) ≤ β p ∧
      β p ≤ (((p : ℚ) + 1) / ((p : ℚ) - 1)) / t ^ padicValNat 3 (p + 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1  →
      (∀ c' : ℕ, c'.Prime  →  c' ≠ 2  →  c' ∉ N  →  c' ∣ p + 1  →  c ≤ c')  →
      β c ≠ (((c : ℚ) + 1) / ((c : ℚ) - 1)) / t ^ padicValNat 3 (c + 1)  →
      ((1 + 1 / (c : ℚ)) / t ^ padicValNat 3 (c + 1)) * β p ≤ β c) :
    ∃ L : Finset ℕ, L ⊆ P ∧ (∀ q ∈ L, ∀ c : ℕ, c.Prime  →  c ≠ 2  →  c ∣ q + 1  →  c ∈ N) ∧
      (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ L, β q := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have htpos : (0 : ℚ) < t := lt_of_lt_of_le (by norm_num) ht
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hg1 : ∀ p ∈ P, g p ∈ P  →  g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1  →  g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  let α : ℕ  →  ℚ := fun p => (1 + 1 / (p : ℚ)) / t ^ padicValNat 3 (p + 1)
  have hαpos : ∀ p ∈ P, 0 < α p := fun p hp => by
    have hp0 : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    exact div_pos (by positivity) (pow_pos htpos _)
  have hpath := path_bound_w g α β P.card P rfl hαpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) =
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ padicValNat 3 (g p + 1)
      · rw [hsp]
        have htp : (1 : ℚ) ≤ t ^ padicValNat 3 (p + 1) := one_le_pow₀ ht
        have hbp : β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
          (hB p hp).2.trans (div_le_self (B_nonneg (hP p hp).1.one_lt.le) htp)
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        have hstep := (mul_le_mul_of_nonneg_left hbp h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
        have hd0 : (0 : ℚ) < t ^ padicValNat 3 (g p + 1) := pow_pos htpos _
        show ((1 + 1 / ((g p : ℕ) : ℚ)) / t ^ padicValNat 3 (g p + 1)) * β p ≤
          ((((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)) / t ^ padicValNat 3 (g p + 1)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hstep hd0.le
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime  →  c ≠ 2  →  c ∣ q + 1  →  c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ  →  ℚ) E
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
  have hprod_t : ∏ p ∈ P, (1 + 1 / (p : ℚ)) =
      t ^ (∑ p ∈ P, padicValNat 3 (p + 1)) * ∏ p ∈ P, α p := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hne : t ^ padicValNat 3 (p + 1) ≠ 0 := (pow_pos htpos _).ne'
    simp only [α]
    field_simp
  have htr : t ^ (∑ p ∈ P, padicValNat 3 (p + 1)) ≤ t ^ r := pow_le_pow_right₀ ht hrem
  have hαprod0 : 0 ≤ ∏ p ∈ P, α p := Finset.prod_nonneg fun p hp => (hαpos p hp).le
  have hmain_prod : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
    rw [hprod_t]
    exact mul_le_mul htr hpath hαprod0 (pow_nonneg htpos.le _)
  refine ⟨P.filter (fun q => g q ∉ P), Finset.filter_subset _ _, hleaf, ?_⟩
  have hfac : (0 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) :=
    mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) hKq.le)
  calc (2 : ℚ) = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) := hEq.symm
    _ ≤ (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * (t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q) :=
        mul_le_mul_of_nonneg_left hmain_prod hfac
    _ = (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * t ^ r * ∏ q ∈ P.filter (fun q => g q ∉ P), β q := by
        ring


/-- Product of `β` over `S` is at most the product over `A` whenever `β q ≤ 1` outside `A`
and `1 ≤ β q` on `A`. -/
theorem prod_le_active {S A : Finset ℕ} {β : ℕ  →  ℚ}
    (hpos : ∀ q ∈ S, 0 ≤ β q)
    (hout : ∀ q ∈ S, q ∉ A  →  β q ≤ 1)
    (hge1 : ∀ q ∈ A, 1 ≤ β q) :
    ∏ q ∈ S, β q ≤ ∏ q ∈ A, β q := by
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => q ∈ A) β]
  have h1 : ∏ q ∈ S.filter (fun q => q ∉ A), β q ≤ 1 :=
    Finset.prod_le_one (fun q hq => hpos q (Finset.mem_filter.mp hq).1)
      (fun q hq => hout q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2)
  have h2 : ∏ q ∈ S.filter (fun q => q ∈ A), β q ≤ ∏ q ∈ A, β q := by
    have hsub : S.filter (fun q => q ∈ A) ⊆ A := fun q hq => (Finset.mem_filter.mp hq).2
    rw [← Finset.prod_sdiff hsub]
    have hsdiff : 1 ≤ ∏ q ∈ A \ S.filter (fun q => q ∈ A), β q :=
      Finset.one_le_prod fun q hq => hge1 q (Finset.mem_sdiff.mp hq).1
    have h0 : 0 ≤ ∏ q ∈ S.filter (fun q => q ∈ A), β q :=
      Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1
    nlinarith
  have h3 : 0 ≤ ∏ q ∈ S.filter (fun q => q ∈ A), β q :=
    Finset.prod_nonneg fun q hq => hpos q (Finset.mem_filter.mp hq).1
  nlinarith

/-- Every `3`-leaf prime `q < 221` (with `q ≠ 17`) lies in `{5, 11, 23, 47, 53, 71, 107, 191}`. -/
theorem leaf3_lt_221 {q : ℕ} (hqp : q.Prime) (hq2 : q ≠ 2) (h3 : 3 ∣ q + 1)
    (honly : ∀ c : ℕ, c.Prime  →  c ≠ 2  →  c ∣ q + 1  →  c = 3)
    (hq17 : q ≠ 17) (hlt : q < 221) :
    q ∈ ({5, 11, 23, 47, 53, 71, 107, 191} : Finset ℕ) := by
  obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 3) (by omega) honly
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hodd : Odd q := hqp.odd_of_ne_two hq2
    have h3o : Odd (3 ^ j) := Odd.pow (by decide)
    rw [hk0, pow_zero, one_mul] at hkj
    rw [← hkj] at h3o
    rcases hodd with ⟨u, hu⟩; rcases h3o with ⟨v, hv⟩; omega
  have hj1 : 1 ≤ j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, pow_zero, mul_one] at hkj
    rw [hkj] at h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)
    omega
  have hk8 : k < 8 := by
    by_contra hge
    have h2 : 256 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 8 ≤ k))
    have h3p : 3 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj1)
    nlinarith
  have hj5 : j < 5 := by
    by_contra hge
    have h2 : 2 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
    have h3p : 243 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 5 ≤ j))
    nlinarith
  have hqeq : q = 2 ^ k * 3 ^ j - 1 := by omega
  rw [hqeq] at hqp hq17 hlt ⊢
  interval_cases k <;> interval_cases j <;>
    first | decide | (norm_num at hqp; done) | (norm_num at hq17; done) | omega


def t : ℚ := 1009/1000
def alpha (p : ℕ) : ℚ := (1+1/(p:ℚ))/t^padicValNat 3 (p+1)
def weight (p : ℕ) : ℚ :=
  if p=3 ∨ p=7 then 1
  else if p=5 then (512000/420753:ℚ)
  else if p=11 then (1024000/925253:ℚ)
  else if p=23 then (3840768/3697985:ℚ)
  else if p=31 then (4097/3896:ℚ)
  else if p=43 then (2816/2751:ℚ)
  else if p=47 then (1024000/1010009:ℚ)
  else if p=53 then (432210937500/432469609909:ℚ)
  else if p=59 then (11250/11099:ℚ)
  else if p=61 then (127007/124672:ℚ)
  else if p=71 then (288096000/288116923:ℚ)
  else if p=79 then (1280/1251:ℚ)
  else if p=127 then (8193/8128:ℚ)
  else if p=137 then (92000/91819:ℚ)
  else if p=157 then (1264/1251:ℚ)
  else if p=191 then (128000/128143:ℚ)
  else if p=211 then (108597/107776:ℚ)
  else if p=283 then (213071/212250:ℚ)
  else if p=313 then (1256/1251:ℚ)
  else if p=367 then (460092/458125:ℚ)
  else if p=421 then (432339/431104:ℚ)
  else if p=487 then (249917/249344:ℚ)
  else if p=733 then (1835367/1832500:ℚ)
  else if p=751 then (3008/3003:ℚ)
  else (((p:ℚ)+1)/((p:ℚ)-1))/t^padicValNat 3 (p+1)

def exceptional : Finset ℕ := {5,11,23,31,43,47,53,59,61,71,79,127,137,157,191,211,283,313,367,421,487,733,751}

private theorem finite_bounds : ∀p∈exceptional, alpha p ≤ weight p ∧
    weight p ≤ (((p:ℚ)+1)/((p:ℚ)-1))/t^padicValNat 3 (p+1) := by decide +kernel

set_option maxRecDepth 4096 in
private theorem cert_5 : ∀k:Fin 8,
    let p := 10*(k.val+1)-1
    p < 88  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  5≤r)  →
    ¬ 5*5∣p+1  →  alpha 5 * weight p ≤ weight 5 := by
  intro k
  fin_cases k
  · change 9 < 88  →  Nat.Prime 9  →  9≠19  →  9≠29  →  (∀r∈(9+1).primeFactors,r≠2 → r≠3 → 5≤r)  →  ¬5*5∣9+1  →  alpha 5*weight 9≤weight 5
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 9 by decide +kernel) hp |>.elim
  · change 19 < 88  →  Nat.Prime 19  →  19≠19  →  19≠29  →  (∀r∈(19+1).primeFactors,r≠2 → r≠3 → 5≤r)  →  ¬5*5∣19+1  →  alpha 5*weight 19≤weight 5
    intro hlt hp h19 h29 hm hs
    exact (h19 rfl).elim
  · change 29 < 88  →  Nat.Prime 29  →  29≠19  →  29≠29  →  (∀r∈(29+1).primeFactors,r≠2 → r≠3 → 5≤r)  →  ¬5*5∣29+1  →  alpha 5*weight 29≤weight 5
    intro hlt hp h19 h29 hm hs
    exact (h29 rfl).elim
  · change 39 < 88  →  Nat.Prime 39  →  39≠19  →  39≠29  →  (∀r∈(39+1).primeFactors,r≠2 → r≠3 → 5≤r)  →  ¬5*5∣39+1  →  alpha 5*weight 39≤weight 5
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 39 by decide +kernel) hp |>.elim
  · change 49 < 88  →  Nat.Prime 49  →  49≠19  →  49≠29  →  (∀r∈(49+1).primeFactors,r≠2 → r≠3 → 5≤r)  →  ¬5*5∣49+1  →  alpha 5*weight 49≤weight 5
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 49 by decide +kernel) hp |>.elim
  · change 59 < 88  →  Nat.Prime 59  →  59≠19  →  59≠29  →  (∀r∈(59+1).primeFactors,r≠2 → r≠3 → 5≤r)  →  ¬5*5∣59+1  →  alpha 5*weight 59≤weight 5
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 69 < 88  →  Nat.Prime 69  →  69≠19  →  69≠29  →  (∀r∈(69+1).primeFactors,r≠2 → r≠3 → 5≤r)  →  ¬5*5∣69+1  →  alpha 5*weight 69≤weight 5
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 69 by decide +kernel) hp |>.elim
  · change 79 < 88  →  Nat.Prime 79  →  79≠19  →  79≠29  →  (∀r∈(79+1).primeFactors,r≠2 → r≠3 → 5≤r)  →  ¬5*5∣79+1  →  alpha 5*weight 79≤weight 5
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert_11 : ∀k:Fin 3,
    let p := 22*(k.val+1)-1
    p < 86  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  11≤r)  →
    ¬ 11*11∣p+1  →  alpha 11 * weight p ≤ weight 11 := by
  intro k
  fin_cases k
  · change 21 < 86  →  Nat.Prime 21  →  21≠19  →  21≠29  →  (∀r∈(21+1).primeFactors,r≠2 → r≠3 → 11≤r)  →  ¬11*11∣21+1  →  alpha 11*weight 21≤weight 11
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 21 by decide +kernel) hp |>.elim
  · change 43 < 86  →  Nat.Prime 43  →  43≠19  →  43≠29  →  (∀r∈(43+1).primeFactors,r≠2 → r≠3 → 11≤r)  →  ¬11*11∣43+1  →  alpha 11*weight 43≤weight 11
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 65 < 86  →  Nat.Prime 65  →  65≠19  →  65≠29  →  (∀r∈(65+1).primeFactors,r≠2 → r≠3 → 11≤r)  →  ¬11*11∣65+1  →  alpha 11*weight 65≤weight 11
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 65 by decide +kernel) hp |>.elim

set_option maxRecDepth 4096 in
private theorem cert_23 : ∀k:Fin 10,
    let p := 46*(k.val+1)-1
    p < 467  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  23≤r)  →
    ¬ 23*23∣p+1  →  alpha 23 * weight p ≤ weight 23 := by
  intro k
  fin_cases k
  · change 45 < 467  →  Nat.Prime 45  →  45≠19  →  45≠29  →  (∀r∈(45+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣45+1  →  alpha 23*weight 45≤weight 23
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 45 by decide +kernel) hp |>.elim
  · change 91 < 467  →  Nat.Prime 91  →  91≠19  →  91≠29  →  (∀r∈(91+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣91+1  →  alpha 23*weight 91≤weight 23
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 91 by decide +kernel) hp |>.elim
  · change 137 < 467  →  Nat.Prime 137  →  137≠19  →  137≠29  →  (∀r∈(137+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣137+1  →  alpha 23*weight 137≤weight 23
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 183 < 467  →  Nat.Prime 183  →  183≠19  →  183≠29  →  (∀r∈(183+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣183+1  →  alpha 23*weight 183≤weight 23
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 183 by decide +kernel) hp |>.elim
  · change 229 < 467  →  Nat.Prime 229  →  229≠19  →  229≠29  →  (∀r∈(229+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣229+1  →  alpha 23*weight 229≤weight 23
    intro hlt hp h19 h29 hm hs
    have hh := hm 5 (by decide +kernel) (by decide) (by decide)
    omega
  · change 275 < 467  →  Nat.Prime 275  →  275≠19  →  275≠29  →  (∀r∈(275+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣275+1  →  alpha 23*weight 275≤weight 23
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 275 by decide +kernel) hp |>.elim
  · change 321 < 467  →  Nat.Prime 321  →  321≠19  →  321≠29  →  (∀r∈(321+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣321+1  →  alpha 23*weight 321≤weight 23
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 321 by decide +kernel) hp |>.elim
  · change 367 < 467  →  Nat.Prime 367  →  367≠19  →  367≠29  →  (∀r∈(367+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣367+1  →  alpha 23*weight 367≤weight 23
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 413 < 467  →  Nat.Prime 413  →  413≠19  →  413≠29  →  (∀r∈(413+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣413+1  →  alpha 23*weight 413≤weight 23
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 413 by decide +kernel) hp |>.elim
  · change 459 < 467  →  Nat.Prime 459  →  459≠19  →  459≠29  →  (∀r∈(459+1).primeFactors,r≠2 → r≠3 → 23≤r)  →  ¬23*23∣459+1  →  alpha 23*weight 459≤weight 23
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 459 by decide +kernel) hp |>.elim

set_option maxRecDepth 4096 in
private theorem cert_31 : ∀k:Fin 1,
    let p := 62*(k.val+1)-1
    p < 108  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  31≤r)  →
    ¬ 31*31∣p+1  →  alpha 31 * weight p ≤ weight 31 := by
  intro k
  fin_cases k
  · change 61 < 108  →  Nat.Prime 61  →  61≠19  →  61≠29  →  (∀r∈(61+1).primeFactors,r≠2 → r≠3 → 31≤r)  →  ¬31*31∣61+1  →  alpha 31*weight 61≤weight 31
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert_43 : ∀k:Fin 64,
    let p := 86*(k.val+1)-1
    p < 5503  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  43≤r)  →
    ¬ 43*43∣p+1  →  alpha 43 * weight p ≤ weight 43 := by
  intro k
  fin_cases k
  · change 85 < 5503  →  Nat.Prime 85  →  85≠19  →  85≠29  →  (∀r∈(85+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣85+1  →  alpha 43*weight 85≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 85 by decide +kernel) hp |>.elim
  · change 171 < 5503  →  Nat.Prime 171  →  171≠19  →  171≠29  →  (∀r∈(171+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣171+1  →  alpha 43*weight 171≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 171 by decide +kernel) hp |>.elim
  · change 257 < 5503  →  Nat.Prime 257  →  257≠19  →  257≠29  →  (∀r∈(257+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣257+1  →  alpha 43*weight 257≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 343 < 5503  →  Nat.Prime 343  →  343≠19  →  343≠29  →  (∀r∈(343+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣343+1  →  alpha 43*weight 343≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 343 by decide +kernel) hp |>.elim
  · change 429 < 5503  →  Nat.Prime 429  →  429≠19  →  429≠29  →  (∀r∈(429+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣429+1  →  alpha 43*weight 429≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 429 by decide +kernel) hp |>.elim
  · change 515 < 5503  →  Nat.Prime 515  →  515≠19  →  515≠29  →  (∀r∈(515+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣515+1  →  alpha 43*weight 515≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 515 by decide +kernel) hp |>.elim
  · change 601 < 5503  →  Nat.Prime 601  →  601≠19  →  601≠29  →  (∀r∈(601+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣601+1  →  alpha 43*weight 601≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 7 (by decide +kernel) (by decide) (by decide)
    omega
  · change 687 < 5503  →  Nat.Prime 687  →  687≠19  →  687≠29  →  (∀r∈(687+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣687+1  →  alpha 43*weight 687≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 687 by decide +kernel) hp |>.elim
  · change 773 < 5503  →  Nat.Prime 773  →  773≠19  →  773≠29  →  (∀r∈(773+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣773+1  →  alpha 43*weight 773≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 859 < 5503  →  Nat.Prime 859  →  859≠19  →  859≠29  →  (∀r∈(859+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣859+1  →  alpha 43*weight 859≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 5 (by decide +kernel) (by decide) (by decide)
    omega
  · change 945 < 5503  →  Nat.Prime 945  →  945≠19  →  945≠29  →  (∀r∈(945+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣945+1  →  alpha 43*weight 945≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 945 by decide +kernel) hp |>.elim
  · change 1031 < 5503  →  Nat.Prime 1031  →  1031≠19  →  1031≠29  →  (∀r∈(1031+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1031+1  →  alpha 43*weight 1031≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 1117 < 5503  →  Nat.Prime 1117  →  1117≠19  →  1117≠29  →  (∀r∈(1117+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1117+1  →  alpha 43*weight 1117≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 13 (by decide +kernel) (by decide) (by decide)
    omega
  · change 1203 < 5503  →  Nat.Prime 1203  →  1203≠19  →  1203≠29  →  (∀r∈(1203+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1203+1  →  alpha 43*weight 1203≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1203 by decide +kernel) hp |>.elim
  · change 1289 < 5503  →  Nat.Prime 1289  →  1289≠19  →  1289≠29  →  (∀r∈(1289+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1289+1  →  alpha 43*weight 1289≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 5 (by decide +kernel) (by decide) (by decide)
    omega
  · change 1375 < 5503  →  Nat.Prime 1375  →  1375≠19  →  1375≠29  →  (∀r∈(1375+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1375+1  →  alpha 43*weight 1375≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1375 by decide +kernel) hp |>.elim
  · change 1461 < 5503  →  Nat.Prime 1461  →  1461≠19  →  1461≠29  →  (∀r∈(1461+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1461+1  →  alpha 43*weight 1461≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1461 by decide +kernel) hp |>.elim
  · change 1547 < 5503  →  Nat.Prime 1547  →  1547≠19  →  1547≠29  →  (∀r∈(1547+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1547+1  →  alpha 43*weight 1547≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1547 by decide +kernel) hp |>.elim
  · change 1633 < 5503  →  Nat.Prime 1633  →  1633≠19  →  1633≠29  →  (∀r∈(1633+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1633+1  →  alpha 43*weight 1633≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1633 by decide +kernel) hp |>.elim
  · change 1719 < 5503  →  Nat.Prime 1719  →  1719≠19  →  1719≠29  →  (∀r∈(1719+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1719+1  →  alpha 43*weight 1719≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1719 by decide +kernel) hp |>.elim
  · change 1805 < 5503  →  Nat.Prime 1805  →  1805≠19  →  1805≠29  →  (∀r∈(1805+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1805+1  →  alpha 43*weight 1805≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1805 by decide +kernel) hp |>.elim
  · change 1891 < 5503  →  Nat.Prime 1891  →  1891≠19  →  1891≠29  →  (∀r∈(1891+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1891+1  →  alpha 43*weight 1891≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1891 by decide +kernel) hp |>.elim
  · change 1977 < 5503  →  Nat.Prime 1977  →  1977≠19  →  1977≠29  →  (∀r∈(1977+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣1977+1  →  alpha 43*weight 1977≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1977 by decide +kernel) hp |>.elim
  · change 2063 < 5503  →  Nat.Prime 2063  →  2063≠19  →  2063≠29  →  (∀r∈(2063+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2063+1  →  alpha 43*weight 2063≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 2149 < 5503  →  Nat.Prime 2149  →  2149≠19  →  2149≠29  →  (∀r∈(2149+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2149+1  →  alpha 43*weight 2149≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2149 by decide +kernel) hp |>.elim
  · change 2235 < 5503  →  Nat.Prime 2235  →  2235≠19  →  2235≠29  →  (∀r∈(2235+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2235+1  →  alpha 43*weight 2235≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2235 by decide +kernel) hp |>.elim
  · change 2321 < 5503  →  Nat.Prime 2321  →  2321≠19  →  2321≠29  →  (∀r∈(2321+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2321+1  →  alpha 43*weight 2321≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2321 by decide +kernel) hp |>.elim
  · change 2407 < 5503  →  Nat.Prime 2407  →  2407≠19  →  2407≠29  →  (∀r∈(2407+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2407+1  →  alpha 43*weight 2407≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2407 by decide +kernel) hp |>.elim
  · change 2493 < 5503  →  Nat.Prime 2493  →  2493≠19  →  2493≠29  →  (∀r∈(2493+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2493+1  →  alpha 43*weight 2493≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2493 by decide +kernel) hp |>.elim
  · change 2579 < 5503  →  Nat.Prime 2579  →  2579≠19  →  2579≠29  →  (∀r∈(2579+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2579+1  →  alpha 43*weight 2579≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 5 (by decide +kernel) (by decide) (by decide)
    omega
  · change 2665 < 5503  →  Nat.Prime 2665  →  2665≠19  →  2665≠29  →  (∀r∈(2665+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2665+1  →  alpha 43*weight 2665≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2665 by decide +kernel) hp |>.elim
  · change 2751 < 5503  →  Nat.Prime 2751  →  2751≠19  →  2751≠29  →  (∀r∈(2751+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2751+1  →  alpha 43*weight 2751≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2751 by decide +kernel) hp |>.elim
  · change 2837 < 5503  →  Nat.Prime 2837  →  2837≠19  →  2837≠29  →  (∀r∈(2837+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2837+1  →  alpha 43*weight 2837≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 11 (by decide +kernel) (by decide) (by decide)
    omega
  · change 2923 < 5503  →  Nat.Prime 2923  →  2923≠19  →  2923≠29  →  (∀r∈(2923+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣2923+1  →  alpha 43*weight 2923≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2923 by decide +kernel) hp |>.elim
  · change 3009 < 5503  →  Nat.Prime 3009  →  3009≠19  →  3009≠29  →  (∀r∈(3009+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3009+1  →  alpha 43*weight 3009≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3009 by decide +kernel) hp |>.elim
  · change 3095 < 5503  →  Nat.Prime 3095  →  3095≠19  →  3095≠29  →  (∀r∈(3095+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3095+1  →  alpha 43*weight 3095≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3095 by decide +kernel) hp |>.elim
  · change 3181 < 5503  →  Nat.Prime 3181  →  3181≠19  →  3181≠29  →  (∀r∈(3181+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3181+1  →  alpha 43*weight 3181≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 37 (by decide +kernel) (by decide) (by decide)
    omega
  · change 3267 < 5503  →  Nat.Prime 3267  →  3267≠19  →  3267≠29  →  (∀r∈(3267+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3267+1  →  alpha 43*weight 3267≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3267 by decide +kernel) hp |>.elim
  · change 3353 < 5503  →  Nat.Prime 3353  →  3353≠19  →  3353≠29  →  (∀r∈(3353+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3353+1  →  alpha 43*weight 3353≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3353 by decide +kernel) hp |>.elim
  · change 3439 < 5503  →  Nat.Prime 3439  →  3439≠19  →  3439≠29  →  (∀r∈(3439+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3439+1  →  alpha 43*weight 3439≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3439 by decide +kernel) hp |>.elim
  · change 3525 < 5503  →  Nat.Prime 3525  →  3525≠19  →  3525≠29  →  (∀r∈(3525+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3525+1  →  alpha 43*weight 3525≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3525 by decide +kernel) hp |>.elim
  · change 3611 < 5503  →  Nat.Prime 3611  →  3611≠19  →  3611≠29  →  (∀r∈(3611+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3611+1  →  alpha 43*weight 3611≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3611 by decide +kernel) hp |>.elim
  · change 3697 < 5503  →  Nat.Prime 3697  →  3697≠19  →  3697≠29  →  (∀r∈(3697+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3697+1  →  alpha 43*weight 3697≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (hs (by decide +kernel)).elim
  · change 3783 < 5503  →  Nat.Prime 3783  →  3783≠19  →  3783≠29  →  (∀r∈(3783+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3783+1  →  alpha 43*weight 3783≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3783 by decide +kernel) hp |>.elim
  · change 3869 < 5503  →  Nat.Prime 3869  →  3869≠19  →  3869≠29  →  (∀r∈(3869+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3869+1  →  alpha 43*weight 3869≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3869 by decide +kernel) hp |>.elim
  · change 3955 < 5503  →  Nat.Prime 3955  →  3955≠19  →  3955≠29  →  (∀r∈(3955+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣3955+1  →  alpha 43*weight 3955≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3955 by decide +kernel) hp |>.elim
  · change 4041 < 5503  →  Nat.Prime 4041  →  4041≠19  →  4041≠29  →  (∀r∈(4041+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4041+1  →  alpha 43*weight 4041≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4041 by decide +kernel) hp |>.elim
  · change 4127 < 5503  →  Nat.Prime 4127  →  4127≠19  →  4127≠29  →  (∀r∈(4127+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4127+1  →  alpha 43*weight 4127≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 4213 < 5503  →  Nat.Prime 4213  →  4213≠19  →  4213≠29  →  (∀r∈(4213+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4213+1  →  alpha 43*weight 4213≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4213 by decide +kernel) hp |>.elim
  · change 4299 < 5503  →  Nat.Prime 4299  →  4299≠19  →  4299≠29  →  (∀r∈(4299+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4299+1  →  alpha 43*weight 4299≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4299 by decide +kernel) hp |>.elim
  · change 4385 < 5503  →  Nat.Prime 4385  →  4385≠19  →  4385≠29  →  (∀r∈(4385+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4385+1  →  alpha 43*weight 4385≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4385 by decide +kernel) hp |>.elim
  · change 4471 < 5503  →  Nat.Prime 4471  →  4471≠19  →  4471≠29  →  (∀r∈(4471+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4471+1  →  alpha 43*weight 4471≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4471 by decide +kernel) hp |>.elim
  · change 4557 < 5503  →  Nat.Prime 4557  →  4557≠19  →  4557≠29  →  (∀r∈(4557+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4557+1  →  alpha 43*weight 4557≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4557 by decide +kernel) hp |>.elim
  · change 4643 < 5503  →  Nat.Prime 4643  →  4643≠19  →  4643≠29  →  (∀r∈(4643+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4643+1  →  alpha 43*weight 4643≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 4729 < 5503  →  Nat.Prime 4729  →  4729≠19  →  4729≠29  →  (∀r∈(4729+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4729+1  →  alpha 43*weight 4729≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 5 (by decide +kernel) (by decide) (by decide)
    omega
  · change 4815 < 5503  →  Nat.Prime 4815  →  4815≠19  →  4815≠29  →  (∀r∈(4815+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4815+1  →  alpha 43*weight 4815≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4815 by decide +kernel) hp |>.elim
  · change 4901 < 5503  →  Nat.Prime 4901  →  4901≠19  →  4901≠29  →  (∀r∈(4901+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4901+1  →  alpha 43*weight 4901≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4901 by decide +kernel) hp |>.elim
  · change 4987 < 5503  →  Nat.Prime 4987  →  4987≠19  →  4987≠29  →  (∀r∈(4987+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣4987+1  →  alpha 43*weight 4987≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 29 (by decide +kernel) (by decide) (by decide)
    omega
  · change 5073 < 5503  →  Nat.Prime 5073  →  5073≠19  →  5073≠29  →  (∀r∈(5073+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣5073+1  →  alpha 43*weight 5073≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 5073 by decide +kernel) hp |>.elim
  · change 5159 < 5503  →  Nat.Prime 5159  →  5159≠19  →  5159≠29  →  (∀r∈(5159+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣5159+1  →  alpha 43*weight 5159≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 5159 by decide +kernel) hp |>.elim
  · change 5245 < 5503  →  Nat.Prime 5245  →  5245≠19  →  5245≠29  →  (∀r∈(5245+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣5245+1  →  alpha 43*weight 5245≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 5245 by decide +kernel) hp |>.elim
  · change 5331 < 5503  →  Nat.Prime 5331  →  5331≠19  →  5331≠29  →  (∀r∈(5331+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣5331+1  →  alpha 43*weight 5331≤weight 43
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 5331 by decide +kernel) hp |>.elim
  · change 5417 < 5503  →  Nat.Prime 5417  →  5417≠19  →  5417≠29  →  (∀r∈(5417+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣5417+1  →  alpha 43*weight 5417≤weight 43
    intro hlt hp h19 h29 hm hs
    have hh := hm 7 (by decide +kernel) (by decide) (by decide)
    omega
  · change 5503 < 5503  →  Nat.Prime 5503  →  5503≠19  →  5503≠29  →  (∀r∈(5503+1).primeFactors,r≠2 → r≠3 → 43≤r)  →  ¬43*43∣5503+1  →  alpha 43*weight 5503≤weight 43
    intro hlt hp h19 h29 hm hs
    omega

set_option maxRecDepth 4096 in
private theorem cert_47 : ∀k:Fin 12,
    let p := 94*(k.val+1)-1
    p < 1203  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  47≤r)  →
    ¬ 47*47∣p+1  →  alpha 47 * weight p ≤ weight 47 := by
  intro k
  fin_cases k
  · change 93 < 1203  →  Nat.Prime 93  →  93≠19  →  93≠29  →  (∀r∈(93+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣93+1  →  alpha 47*weight 93≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 93 by decide +kernel) hp |>.elim
  · change 187 < 1203  →  Nat.Prime 187  →  187≠19  →  187≠29  →  (∀r∈(187+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣187+1  →  alpha 47*weight 187≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 187 by decide +kernel) hp |>.elim
  · change 281 < 1203  →  Nat.Prime 281  →  281≠19  →  281≠29  →  (∀r∈(281+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣281+1  →  alpha 47*weight 281≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 375 < 1203  →  Nat.Prime 375  →  375≠19  →  375≠29  →  (∀r∈(375+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣375+1  →  alpha 47*weight 375≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 375 by decide +kernel) hp |>.elim
  · change 469 < 1203  →  Nat.Prime 469  →  469≠19  →  469≠29  →  (∀r∈(469+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣469+1  →  alpha 47*weight 469≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 469 by decide +kernel) hp |>.elim
  · change 563 < 1203  →  Nat.Prime 563  →  563≠19  →  563≠29  →  (∀r∈(563+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣563+1  →  alpha 47*weight 563≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 657 < 1203  →  Nat.Prime 657  →  657≠19  →  657≠29  →  (∀r∈(657+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣657+1  →  alpha 47*weight 657≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 657 by decide +kernel) hp |>.elim
  · change 751 < 1203  →  Nat.Prime 751  →  751≠19  →  751≠29  →  (∀r∈(751+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣751+1  →  alpha 47*weight 751≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 845 < 1203  →  Nat.Prime 845  →  845≠19  →  845≠29  →  (∀r∈(845+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣845+1  →  alpha 47*weight 845≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 845 by decide +kernel) hp |>.elim
  · change 939 < 1203  →  Nat.Prime 939  →  939≠19  →  939≠29  →  (∀r∈(939+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣939+1  →  alpha 47*weight 939≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 939 by decide +kernel) hp |>.elim
  · change 1033 < 1203  →  Nat.Prime 1033  →  1033≠19  →  1033≠29  →  (∀r∈(1033+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣1033+1  →  alpha 47*weight 1033≤weight 47
    intro hlt hp h19 h29 hm hs
    have hh := hm 11 (by decide +kernel) (by decide) (by decide)
    omega
  · change 1127 < 1203  →  Nat.Prime 1127  →  1127≠19  →  1127≠29  →  (∀r∈(1127+1).primeFactors,r≠2 → r≠3 → 47≤r)  →  ¬47*47∣1127+1  →  alpha 47*weight 1127≤weight 47
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1127 by decide +kernel) hp |>.elim

set_option maxRecDepth 4096 in
private theorem cert_53 : ∀k:Fin 2,
    let p := 106*(k.val+1)-1
    p < 264  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  53≤r)  →
    ¬ 53*53∣p+1  →  alpha 53 * weight p ≤ weight 53 := by
  intro k
  fin_cases k
  · change 105 < 264  →  Nat.Prime 105  →  105≠19  →  105≠29  →  (∀r∈(105+1).primeFactors,r≠2 → r≠3 → 53≤r)  →  ¬53*53∣105+1  →  alpha 53*weight 105≤weight 53
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 105 by decide +kernel) hp |>.elim
  · change 211 < 264  →  Nat.Prime 211  →  211≠19  →  211≠29  →  (∀r∈(211+1).primeFactors,r≠2 → r≠3 → 53≤r)  →  ¬53*53∣211+1  →  alpha 53*weight 211≤weight 53
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert_59 : ∀k:Fin 3,
    let p := 118*(k.val+1)-1
    p < 353  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  59≤r)  →
    ¬ 59*59∣p+1  →  alpha 59 * weight p ≤ weight 59 := by
  intro k
  fin_cases k
  · change 117 < 353  →  Nat.Prime 117  →  117≠19  →  117≠29  →  (∀r∈(117+1).primeFactors,r≠2 → r≠3 → 59≤r)  →  ¬59*59∣117+1  →  alpha 59*weight 117≤weight 59
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 117 by decide +kernel) hp |>.elim
  · change 235 < 353  →  Nat.Prime 235  →  235≠19  →  235≠29  →  (∀r∈(235+1).primeFactors,r≠2 → r≠3 → 59≤r)  →  ¬59*59∣235+1  →  alpha 59*weight 235≤weight 59
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 235 by decide +kernel) hp |>.elim
  · change 353 < 353  →  Nat.Prime 353  →  353≠19  →  353≠29  →  (∀r∈(353+1).primeFactors,r≠2 → r≠3 → 59≤r)  →  ¬59*59∣353+1  →  alpha 59*weight 353≤weight 59
    intro hlt hp h19 h29 hm hs
    omega

set_option maxRecDepth 4096 in
private theorem cert_61 : ∀k:Fin 7,
    let p := 122*(k.val+1)-1
    p < 872  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  61≤r)  →
    ¬ 61*61∣p+1  →  alpha 61 * weight p ≤ weight 61 := by
  intro k
  fin_cases k
  · change 121 < 872  →  Nat.Prime 121  →  121≠19  →  121≠29  →  (∀r∈(121+1).primeFactors,r≠2 → r≠3 → 61≤r)  →  ¬61*61∣121+1  →  alpha 61*weight 121≤weight 61
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 121 by decide +kernel) hp |>.elim
  · change 243 < 872  →  Nat.Prime 243  →  243≠19  →  243≠29  →  (∀r∈(243+1).primeFactors,r≠2 → r≠3 → 61≤r)  →  ¬61*61∣243+1  →  alpha 61*weight 243≤weight 61
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 243 by decide +kernel) hp |>.elim
  · change 365 < 872  →  Nat.Prime 365  →  365≠19  →  365≠29  →  (∀r∈(365+1).primeFactors,r≠2 → r≠3 → 61≤r)  →  ¬61*61∣365+1  →  alpha 61*weight 365≤weight 61
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 365 by decide +kernel) hp |>.elim
  · change 487 < 872  →  Nat.Prime 487  →  487≠19  →  487≠29  →  (∀r∈(487+1).primeFactors,r≠2 → r≠3 → 61≤r)  →  ¬61*61∣487+1  →  alpha 61*weight 487≤weight 61
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 609 < 872  →  Nat.Prime 609  →  609≠19  →  609≠29  →  (∀r∈(609+1).primeFactors,r≠2 → r≠3 → 61≤r)  →  ¬61*61∣609+1  →  alpha 61*weight 609≤weight 61
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 609 by decide +kernel) hp |>.elim
  · change 731 < 872  →  Nat.Prime 731  →  731≠19  →  731≠29  →  (∀r∈(731+1).primeFactors,r≠2 → r≠3 → 61≤r)  →  ¬61*61∣731+1  →  alpha 61*weight 731≤weight 61
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 731 by decide +kernel) hp |>.elim
  · change 853 < 872  →  Nat.Prime 853  →  853≠19  →  853≠29  →  (∀r∈(853+1).primeFactors,r≠2 → r≠3 → 61≤r)  →  ¬61*61∣853+1  →  alpha 61*weight 853≤weight 61
    intro hlt hp h19 h29 hm hs
    have hh := hm 7 (by decide +kernel) (by decide) (by decide)
    omega

set_option maxRecDepth 4096 in
private theorem cert_71 : ∀k:Fin 3,
    let p := 142*(k.val+1)-1
    p < 519  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  71≤r)  →
    ¬ 71*71∣p+1  →  alpha 71 * weight p ≤ weight 71 := by
  intro k
  fin_cases k
  · change 141 < 519  →  Nat.Prime 141  →  141≠19  →  141≠29  →  (∀r∈(141+1).primeFactors,r≠2 → r≠3 → 71≤r)  →  ¬71*71∣141+1  →  alpha 71*weight 141≤weight 71
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 141 by decide +kernel) hp |>.elim
  · change 283 < 519  →  Nat.Prime 283  →  283≠19  →  283≠29  →  (∀r∈(283+1).primeFactors,r≠2 → r≠3 → 71≤r)  →  ¬71*71∣283+1  →  alpha 71*weight 283≤weight 71
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 425 < 519  →  Nat.Prime 425  →  425≠19  →  425≠29  →  (∀r∈(425+1).primeFactors,r≠2 → r≠3 → 71≤r)  →  ¬71*71∣425+1  →  alpha 71*weight 425≤weight 71
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 425 by decide +kernel) hp |>.elim

set_option maxRecDepth 4096 in
private theorem cert_79 : ∀k:Fin 1,
    let p := 158*(k.val+1)-1
    p < 194  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  79≤r)  →
    ¬ 79*79∣p+1  →  alpha 79 * weight p ≤ weight 79 := by
  intro k
  fin_cases k
  · change 157 < 194  →  Nat.Prime 157  →  157≠19  →  157≠29  →  (∀r∈(157+1).primeFactors,r≠2 → r≠3 → 79≤r)  →  ¬79*79∣157+1  →  alpha 79*weight 157≤weight 79
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert_127 : ∀k:Fin 64,
    let p := 254*(k.val+1)-1
    p < 16385  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  127≤r)  →
    ¬ 127*127∣p+1  →  alpha 127 * weight p ≤ weight 127 := by
  intro k
  fin_cases k
  · change 253 < 16385  →  Nat.Prime 253  →  253≠19  →  253≠29  →  (∀r∈(253+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣253+1  →  alpha 127*weight 253≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 253 by decide +kernel) hp |>.elim
  · change 507 < 16385  →  Nat.Prime 507  →  507≠19  →  507≠29  →  (∀r∈(507+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣507+1  →  alpha 127*weight 507≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 507 by decide +kernel) hp |>.elim
  · change 761 < 16385  →  Nat.Prime 761  →  761≠19  →  761≠29  →  (∀r∈(761+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣761+1  →  alpha 127*weight 761≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 1015 < 16385  →  Nat.Prime 1015  →  1015≠19  →  1015≠29  →  (∀r∈(1015+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣1015+1  →  alpha 127*weight 1015≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1015 by decide +kernel) hp |>.elim
  · change 1269 < 16385  →  Nat.Prime 1269  →  1269≠19  →  1269≠29  →  (∀r∈(1269+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣1269+1  →  alpha 127*weight 1269≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1269 by decide +kernel) hp |>.elim
  · change 1523 < 16385  →  Nat.Prime 1523  →  1523≠19  →  1523≠29  →  (∀r∈(1523+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣1523+1  →  alpha 127*weight 1523≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 1777 < 16385  →  Nat.Prime 1777  →  1777≠19  →  1777≠29  →  (∀r∈(1777+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣1777+1  →  alpha 127*weight 1777≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 7 (by decide +kernel) (by decide) (by decide)
    omega
  · change 2031 < 16385  →  Nat.Prime 2031  →  2031≠19  →  2031≠29  →  (∀r∈(2031+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣2031+1  →  alpha 127*weight 2031≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2031 by decide +kernel) hp |>.elim
  · change 2285 < 16385  →  Nat.Prime 2285  →  2285≠19  →  2285≠29  →  (∀r∈(2285+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣2285+1  →  alpha 127*weight 2285≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2285 by decide +kernel) hp |>.elim
  · change 2539 < 16385  →  Nat.Prime 2539  →  2539≠19  →  2539≠29  →  (∀r∈(2539+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣2539+1  →  alpha 127*weight 2539≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 5 (by decide +kernel) (by decide) (by decide)
    omega
  · change 2793 < 16385  →  Nat.Prime 2793  →  2793≠19  →  2793≠29  →  (∀r∈(2793+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣2793+1  →  alpha 127*weight 2793≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2793 by decide +kernel) hp |>.elim
  · change 3047 < 16385  →  Nat.Prime 3047  →  3047≠19  →  3047≠29  →  (∀r∈(3047+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣3047+1  →  alpha 127*weight 3047≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3047 by decide +kernel) hp |>.elim
  · change 3301 < 16385  →  Nat.Prime 3301  →  3301≠19  →  3301≠29  →  (∀r∈(3301+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣3301+1  →  alpha 127*weight 3301≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 13 (by decide +kernel) (by decide) (by decide)
    omega
  · change 3555 < 16385  →  Nat.Prime 3555  →  3555≠19  →  3555≠29  →  (∀r∈(3555+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣3555+1  →  alpha 127*weight 3555≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3555 by decide +kernel) hp |>.elim
  · change 3809 < 16385  →  Nat.Prime 3809  →  3809≠19  →  3809≠29  →  (∀r∈(3809+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣3809+1  →  alpha 127*weight 3809≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3809 by decide +kernel) hp |>.elim
  · change 4063 < 16385  →  Nat.Prime 4063  →  4063≠19  →  4063≠29  →  (∀r∈(4063+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣4063+1  →  alpha 127*weight 4063≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4063 by decide +kernel) hp |>.elim
  · change 4317 < 16385  →  Nat.Prime 4317  →  4317≠19  →  4317≠29  →  (∀r∈(4317+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣4317+1  →  alpha 127*weight 4317≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4317 by decide +kernel) hp |>.elim
  · change 4571 < 16385  →  Nat.Prime 4571  →  4571≠19  →  4571≠29  →  (∀r∈(4571+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣4571+1  →  alpha 127*weight 4571≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4571 by decide +kernel) hp |>.elim
  · change 4825 < 16385  →  Nat.Prime 4825  →  4825≠19  →  4825≠29  →  (∀r∈(4825+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣4825+1  →  alpha 127*weight 4825≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4825 by decide +kernel) hp |>.elim
  · change 5079 < 16385  →  Nat.Prime 5079  →  5079≠19  →  5079≠29  →  (∀r∈(5079+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣5079+1  →  alpha 127*weight 5079≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 5079 by decide +kernel) hp |>.elim
  · change 5333 < 16385  →  Nat.Prime 5333  →  5333≠19  →  5333≠29  →  (∀r∈(5333+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣5333+1  →  alpha 127*weight 5333≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 7 (by decide +kernel) (by decide) (by decide)
    omega
  · change 5587 < 16385  →  Nat.Prime 5587  →  5587≠19  →  5587≠29  →  (∀r∈(5587+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣5587+1  →  alpha 127*weight 5587≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 5587 by decide +kernel) hp |>.elim
  · change 5841 < 16385  →  Nat.Prime 5841  →  5841≠19  →  5841≠29  →  (∀r∈(5841+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣5841+1  →  alpha 127*weight 5841≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 5841 by decide +kernel) hp |>.elim
  · change 6095 < 16385  →  Nat.Prime 6095  →  6095≠19  →  6095≠29  →  (∀r∈(6095+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣6095+1  →  alpha 127*weight 6095≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 6095 by decide +kernel) hp |>.elim
  · change 6349 < 16385  →  Nat.Prime 6349  →  6349≠19  →  6349≠29  →  (∀r∈(6349+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣6349+1  →  alpha 127*weight 6349≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 6349 by decide +kernel) hp |>.elim
  · change 6603 < 16385  →  Nat.Prime 6603  →  6603≠19  →  6603≠29  →  (∀r∈(6603+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣6603+1  →  alpha 127*weight 6603≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 6603 by decide +kernel) hp |>.elim
  · change 6857 < 16385  →  Nat.Prime 6857  →  6857≠19  →  6857≠29  →  (∀r∈(6857+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣6857+1  →  alpha 127*weight 6857≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 7111 < 16385  →  Nat.Prime 7111  →  7111≠19  →  7111≠29  →  (∀r∈(7111+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣7111+1  →  alpha 127*weight 7111≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 7111 by decide +kernel) hp |>.elim
  · change 7365 < 16385  →  Nat.Prime 7365  →  7365≠19  →  7365≠29  →  (∀r∈(7365+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣7365+1  →  alpha 127*weight 7365≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 7365 by decide +kernel) hp |>.elim
  · change 7619 < 16385  →  Nat.Prime 7619  →  7619≠19  →  7619≠29  →  (∀r∈(7619+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣7619+1  →  alpha 127*weight 7619≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 7619 by decide +kernel) hp |>.elim
  · change 7873 < 16385  →  Nat.Prime 7873  →  7873≠19  →  7873≠29  →  (∀r∈(7873+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣7873+1  →  alpha 127*weight 7873≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 31 (by decide +kernel) (by decide) (by decide)
    omega
  · change 8127 < 16385  →  Nat.Prime 8127  →  8127≠19  →  8127≠29  →  (∀r∈(8127+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣8127+1  →  alpha 127*weight 8127≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 8127 by decide +kernel) hp |>.elim
  · change 8381 < 16385  →  Nat.Prime 8381  →  8381≠19  →  8381≠29  →  (∀r∈(8381+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣8381+1  →  alpha 127*weight 8381≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 8381 by decide +kernel) hp |>.elim
  · change 8635 < 16385  →  Nat.Prime 8635  →  8635≠19  →  8635≠29  →  (∀r∈(8635+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣8635+1  →  alpha 127*weight 8635≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 8635 by decide +kernel) hp |>.elim
  · change 8889 < 16385  →  Nat.Prime 8889  →  8889≠19  →  8889≠29  →  (∀r∈(8889+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣8889+1  →  alpha 127*weight 8889≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 8889 by decide +kernel) hp |>.elim
  · change 9143 < 16385  →  Nat.Prime 9143  →  9143≠19  →  9143≠29  →  (∀r∈(9143+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣9143+1  →  alpha 127*weight 9143≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 9143 by decide +kernel) hp |>.elim
  · change 9397 < 16385  →  Nat.Prime 9397  →  9397≠19  →  9397≠29  →  (∀r∈(9397+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣9397+1  →  alpha 127*weight 9397≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 37 (by decide +kernel) (by decide) (by decide)
    omega
  · change 9651 < 16385  →  Nat.Prime 9651  →  9651≠19  →  9651≠29  →  (∀r∈(9651+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣9651+1  →  alpha 127*weight 9651≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 9651 by decide +kernel) hp |>.elim
  · change 9905 < 16385  →  Nat.Prime 9905  →  9905≠19  →  9905≠29  →  (∀r∈(9905+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣9905+1  →  alpha 127*weight 9905≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 9905 by decide +kernel) hp |>.elim
  · change 10159 < 16385  →  Nat.Prime 10159  →  10159≠19  →  10159≠29  →  (∀r∈(10159+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣10159+1  →  alpha 127*weight 10159≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 5 (by decide +kernel) (by decide) (by decide)
    omega
  · change 10413 < 16385  →  Nat.Prime 10413  →  10413≠19  →  10413≠29  →  (∀r∈(10413+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣10413+1  →  alpha 127*weight 10413≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 10413 by decide +kernel) hp |>.elim
  · change 10667 < 16385  →  Nat.Prime 10667  →  10667≠19  →  10667≠29  →  (∀r∈(10667+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣10667+1  →  alpha 127*weight 10667≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 7 (by decide +kernel) (by decide) (by decide)
    omega
  · change 10921 < 16385  →  Nat.Prime 10921  →  10921≠19  →  10921≠29  →  (∀r∈(10921+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣10921+1  →  alpha 127*weight 10921≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 10921 by decide +kernel) hp |>.elim
  · change 11175 < 16385  →  Nat.Prime 11175  →  11175≠19  →  11175≠29  →  (∀r∈(11175+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣11175+1  →  alpha 127*weight 11175≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 11175 by decide +kernel) hp |>.elim
  · change 11429 < 16385  →  Nat.Prime 11429  →  11429≠19  →  11429≠29  →  (∀r∈(11429+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣11429+1  →  alpha 127*weight 11429≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 11429 by decide +kernel) hp |>.elim
  · change 11683 < 16385  →  Nat.Prime 11683  →  11683≠19  →  11683≠29  →  (∀r∈(11683+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣11683+1  →  alpha 127*weight 11683≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 11683 by decide +kernel) hp |>.elim
  · change 11937 < 16385  →  Nat.Prime 11937  →  11937≠19  →  11937≠29  →  (∀r∈(11937+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣11937+1  →  alpha 127*weight 11937≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 11937 by decide +kernel) hp |>.elim
  · change 12191 < 16385  →  Nat.Prime 12191  →  12191≠19  →  12191≠29  →  (∀r∈(12191+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣12191+1  →  alpha 127*weight 12191≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 12191 by decide +kernel) hp |>.elim
  · change 12445 < 16385  →  Nat.Prime 12445  →  12445≠19  →  12445≠29  →  (∀r∈(12445+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣12445+1  →  alpha 127*weight 12445≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 12445 by decide +kernel) hp |>.elim
  · change 12699 < 16385  →  Nat.Prime 12699  →  12699≠19  →  12699≠29  →  (∀r∈(12699+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣12699+1  →  alpha 127*weight 12699≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 12699 by decide +kernel) hp |>.elim
  · change 12953 < 16385  →  Nat.Prime 12953  →  12953≠19  →  12953≠29  →  (∀r∈(12953+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣12953+1  →  alpha 127*weight 12953≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 17 (by decide +kernel) (by decide) (by decide)
    omega
  · change 13207 < 16385  →  Nat.Prime 13207  →  13207≠19  →  13207≠29  →  (∀r∈(13207+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣13207+1  →  alpha 127*weight 13207≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 13207 by decide +kernel) hp |>.elim
  · change 13461 < 16385  →  Nat.Prime 13461  →  13461≠19  →  13461≠29  →  (∀r∈(13461+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣13461+1  →  alpha 127*weight 13461≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 13461 by decide +kernel) hp |>.elim
  · change 13715 < 16385  →  Nat.Prime 13715  →  13715≠19  →  13715≠29  →  (∀r∈(13715+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣13715+1  →  alpha 127*weight 13715≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 13715 by decide +kernel) hp |>.elim
  · change 13969 < 16385  →  Nat.Prime 13969  →  13969≠19  →  13969≠29  →  (∀r∈(13969+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣13969+1  →  alpha 127*weight 13969≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 13969 by decide +kernel) hp |>.elim
  · change 14223 < 16385  →  Nat.Prime 14223  →  14223≠19  →  14223≠29  →  (∀r∈(14223+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣14223+1  →  alpha 127*weight 14223≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 14223 by decide +kernel) hp |>.elim
  · change 14477 < 16385  →  Nat.Prime 14477  →  14477≠19  →  14477≠29  →  (∀r∈(14477+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣14477+1  →  alpha 127*weight 14477≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 14477 by decide +kernel) hp |>.elim
  · change 14731 < 16385  →  Nat.Prime 14731  →  14731≠19  →  14731≠29  →  (∀r∈(14731+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣14731+1  →  alpha 127*weight 14731≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 29 (by decide +kernel) (by decide) (by decide)
    omega
  · change 14985 < 16385  →  Nat.Prime 14985  →  14985≠19  →  14985≠29  →  (∀r∈(14985+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣14985+1  →  alpha 127*weight 14985≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 14985 by decide +kernel) hp |>.elim
  · change 15239 < 16385  →  Nat.Prime 15239  →  15239≠19  →  15239≠29  →  (∀r∈(15239+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣15239+1  →  alpha 127*weight 15239≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 15239 by decide +kernel) hp |>.elim
  · change 15493 < 16385  →  Nat.Prime 15493  →  15493≠19  →  15493≠29  →  (∀r∈(15493+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣15493+1  →  alpha 127*weight 15493≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 61 (by decide +kernel) (by decide) (by decide)
    omega
  · change 15747 < 16385  →  Nat.Prime 15747  →  15747≠19  →  15747≠29  →  (∀r∈(15747+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣15747+1  →  alpha 127*weight 15747≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 15747 by decide +kernel) hp |>.elim
  · change 16001 < 16385  →  Nat.Prime 16001  →  16001≠19  →  16001≠29  →  (∀r∈(16001+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣16001+1  →  alpha 127*weight 16001≤weight 127
    intro hlt hp h19 h29 hm hs
    have hh := hm 7 (by decide +kernel) (by decide) (by decide)
    omega
  · change 16255 < 16385  →  Nat.Prime 16255  →  16255≠19  →  16255≠29  →  (∀r∈(16255+1).primeFactors,r≠2 → r≠3 → 127≤r)  →  ¬127*127∣16255+1  →  alpha 127*weight 16255≤weight 127
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 16255 by decide +kernel) hp |>.elim

set_option maxRecDepth 4096 in
private theorem cert_137 : ∀k:Fin 2,
    let p := 274*(k.val+1)-1
    p < 547  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  137≤r)  →
    ¬ 137*137∣p+1  →  alpha 137 * weight p ≤ weight 137 := by
  intro k
  fin_cases k
  · change 273 < 547  →  Nat.Prime 273  →  273≠19  →  273≠29  →  (∀r∈(273+1).primeFactors,r≠2 → r≠3 → 137≤r)  →  ¬137*137∣273+1  →  alpha 137*weight 273≤weight 137
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 273 by decide +kernel) hp |>.elim
  · change 547 < 547  →  Nat.Prime 547  →  547≠19  →  547≠29  →  (∀r∈(547+1).primeFactors,r≠2 → r≠3 → 137≤r)  →  ¬137*137∣547+1  →  alpha 137*weight 547≤weight 137
    intro hlt hp h19 h29 hm hs
    omega

set_option maxRecDepth 4096 in
private theorem cert_157 : ∀k:Fin 1,
    let p := 314*(k.val+1)-1
    p < 502  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  157≤r)  →
    ¬ 157*157∣p+1  →  alpha 157 * weight p ≤ weight 157 := by
  intro k
  fin_cases k
  · change 313 < 502  →  Nat.Prime 313  →  313≠19  →  313≠29  →  (∀r∈(313+1).primeFactors,r≠2 → r≠3 → 157≤r)  →  ¬157*157∣313+1  →  alpha 157*weight 313≤weight 157
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert_191 : ∀k:Fin 2,
    let p := 382*(k.val+1)-1
    p < 763  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  191≤r)  →
    ¬ 191*191∣p+1  →  alpha 191 * weight p ≤ weight 191 := by
  intro k
  fin_cases k
  · change 381 < 763  →  Nat.Prime 381  →  381≠19  →  381≠29  →  (∀r∈(381+1).primeFactors,r≠2 → r≠3 → 191≤r)  →  ¬191*191∣381+1  →  alpha 191*weight 381≤weight 191
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 381 by decide +kernel) hp |>.elim
  · change 763 < 763  →  Nat.Prime 763  →  763≠19  →  763≠29  →  (∀r∈(763+1).primeFactors,r≠2 → r≠3 → 191≤r)  →  ¬191*191∣763+1  →  alpha 191*weight 763≤weight 191
    intro hlt hp h19 h29 hm hs
    omega

set_option maxRecDepth 4096 in
private theorem cert_211 : ∀k:Fin 1,
    let p := 422*(k.val+1)-1
    p < 700  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  211≤r)  →
    ¬ 211*211∣p+1  →  alpha 211 * weight p ≤ weight 211 := by
  intro k
  fin_cases k
  · change 421 < 700  →  Nat.Prime 421  →  421≠19  →  421≠29  →  (∀r∈(421+1).primeFactors,r≠2 → r≠3 → 211≤r)  →  ¬211*211∣421+1  →  alpha 211*weight 421≤weight 211
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert_283 : ∀k:Fin 10,
    let p := 566*(k.val+1)-1
    p < 6001  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  283≤r)  →
    ¬ 283*283∣p+1  →  alpha 283 * weight p ≤ weight 283 := by
  intro k
  fin_cases k
  · change 565 < 6001  →  Nat.Prime 565  →  565≠19  →  565≠29  →  (∀r∈(565+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣565+1  →  alpha 283*weight 565≤weight 283
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 565 by decide +kernel) hp |>.elim
  · change 1131 < 6001  →  Nat.Prime 1131  →  1131≠19  →  1131≠29  →  (∀r∈(1131+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣1131+1  →  alpha 283*weight 1131≤weight 283
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1131 by decide +kernel) hp |>.elim
  · change 1697 < 6001  →  Nat.Prime 1697  →  1697≠19  →  1697≠29  →  (∀r∈(1697+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣1697+1  →  alpha 283*weight 1697≤weight 283
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 2263 < 6001  →  Nat.Prime 2263  →  2263≠19  →  2263≠29  →  (∀r∈(2263+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣2263+1  →  alpha 283*weight 2263≤weight 283
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2263 by decide +kernel) hp |>.elim
  · change 2829 < 6001  →  Nat.Prime 2829  →  2829≠19  →  2829≠29  →  (∀r∈(2829+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣2829+1  →  alpha 283*weight 2829≤weight 283
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2829 by decide +kernel) hp |>.elim
  · change 3395 < 6001  →  Nat.Prime 3395  →  3395≠19  →  3395≠29  →  (∀r∈(3395+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣3395+1  →  alpha 283*weight 3395≤weight 283
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3395 by decide +kernel) hp |>.elim
  · change 3961 < 6001  →  Nat.Prime 3961  →  3961≠19  →  3961≠29  →  (∀r∈(3961+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣3961+1  →  alpha 283*weight 3961≤weight 283
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3961 by decide +kernel) hp |>.elim
  · change 4527 < 6001  →  Nat.Prime 4527  →  4527≠19  →  4527≠29  →  (∀r∈(4527+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣4527+1  →  alpha 283*weight 4527≤weight 283
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4527 by decide +kernel) hp |>.elim
  · change 5093 < 6001  →  Nat.Prime 5093  →  5093≠19  →  5093≠29  →  (∀r∈(5093+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣5093+1  →  alpha 283*weight 5093≤weight 283
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 5093 by decide +kernel) hp |>.elim
  · change 5659 < 6001  →  Nat.Prime 5659  →  5659≠19  →  5659≠29  →  (∀r∈(5659+1).primeFactors,r≠2 → r≠3 → 283≤r)  →  ¬283*283∣5659+1  →  alpha 283*weight 5659≤weight 283
    intro hlt hp h19 h29 hm hs
    have hh := hm 5 (by decide +kernel) (by decide) (by decide)
    omega

set_option maxRecDepth 4096 in
private theorem cert_313 : ∀k:Fin 4,
    let p := 626*(k.val+1)-1
    p < 2503  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  313≤r)  →
    ¬ 313*313∣p+1  →  alpha 313 * weight p ≤ weight 313 := by
  intro k
  fin_cases k
  · change 625 < 2503  →  Nat.Prime 625  →  625≠19  →  625≠29  →  (∀r∈(625+1).primeFactors,r≠2 → r≠3 → 313≤r)  →  ¬313*313∣625+1  →  alpha 313*weight 625≤weight 313
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 625 by decide +kernel) hp |>.elim
  · change 1251 < 2503  →  Nat.Prime 1251  →  1251≠19  →  1251≠29  →  (∀r∈(1251+1).primeFactors,r≠2 → r≠3 → 313≤r)  →  ¬313*313∣1251+1  →  alpha 313*weight 1251≤weight 313
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1251 by decide +kernel) hp |>.elim
  · change 1877 < 2503  →  Nat.Prime 1877  →  1877≠19  →  1877≠29  →  (∀r∈(1877+1).primeFactors,r≠2 → r≠3 → 313≤r)  →  ¬313*313∣1877+1  →  alpha 313*weight 1877≤weight 313
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 2503 < 2503  →  Nat.Prime 2503  →  2503≠19  →  2503≠29  →  (∀r∈(2503+1).primeFactors,r≠2 → r≠3 → 313≤r)  →  ¬313*313∣2503+1  →  alpha 313*weight 2503≤weight 313
    intro hlt hp h19 h29 hm hs
    omega

set_option maxRecDepth 4096 in
private theorem cert_367 : ∀k:Fin 1,
    let p := 734*(k.val+1)-1
    p < 1280  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  367≤r)  →
    ¬ 367*367∣p+1  →  alpha 367 * weight p ≤ weight 367 := by
  intro k
  fin_cases k
  · change 733 < 1280  →  Nat.Prime 733  →  733≠19  →  733≠29  →  (∀r∈(733+1).primeFactors,r≠2 → r≠3 → 367≤r)  →  ¬367*367∣733+1  →  alpha 367*weight 733≤weight 367
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem cert_421 : ∀k:Fin 4,
    let p := 842*(k.val+1)-1
    p < 4097  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  421≤r)  →
    ¬ 421*421∣p+1  →  alpha 421 * weight p ≤ weight 421 := by
  intro k
  fin_cases k
  · change 841 < 4097  →  Nat.Prime 841  →  841≠19  →  841≠29  →  (∀r∈(841+1).primeFactors,r≠2 → r≠3 → 421≤r)  →  ¬421*421∣841+1  →  alpha 421*weight 841≤weight 421
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 841 by decide +kernel) hp |>.elim
  · change 1683 < 4097  →  Nat.Prime 1683  →  1683≠19  →  1683≠29  →  (∀r∈(1683+1).primeFactors,r≠2 → r≠3 → 421≤r)  →  ¬421*421∣1683+1  →  alpha 421*weight 1683≤weight 421
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1683 by decide +kernel) hp |>.elim
  · change 2525 < 4097  →  Nat.Prime 2525  →  2525≠19  →  2525≠29  →  (∀r∈(2525+1).primeFactors,r≠2 → r≠3 → 421≤r)  →  ¬421*421∣2525+1  →  alpha 421*weight 2525≤weight 421
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2525 by decide +kernel) hp |>.elim
  · change 3367 < 4097  →  Nat.Prime 3367  →  3367≠19  →  3367≠29  →  (∀r∈(3367+1).primeFactors,r≠2 → r≠3 → 421≤r)  →  ¬421*421∣3367+1  →  alpha 421*weight 3367≤weight 421
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3367 by decide +kernel) hp |>.elim

set_option maxRecDepth 4096 in
private theorem cert_487 : ∀k:Fin 8,
    let p := 974*(k.val+1)-1
    p < 8193  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  487≤r)  →
    ¬ 487*487∣p+1  →  alpha 487 * weight p ≤ weight 487 := by
  intro k
  fin_cases k
  · change 973 < 8193  →  Nat.Prime 973  →  973≠19  →  973≠29  →  (∀r∈(973+1).primeFactors,r≠2 → r≠3 → 487≤r)  →  ¬487*487∣973+1  →  alpha 487*weight 973≤weight 487
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 973 by decide +kernel) hp |>.elim
  · change 1947 < 8193  →  Nat.Prime 1947  →  1947≠19  →  1947≠29  →  (∀r∈(1947+1).primeFactors,r≠2 → r≠3 → 487≤r)  →  ¬487*487∣1947+1  →  alpha 487*weight 1947≤weight 487
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1947 by decide +kernel) hp |>.elim
  · change 2921 < 8193  →  Nat.Prime 2921  →  2921≠19  →  2921≠29  →  (∀r∈(2921+1).primeFactors,r≠2 → r≠3 → 487≤r)  →  ¬487*487∣2921+1  →  alpha 487*weight 2921≤weight 487
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2921 by decide +kernel) hp |>.elim
  · change 3895 < 8193  →  Nat.Prime 3895  →  3895≠19  →  3895≠29  →  (∀r∈(3895+1).primeFactors,r≠2 → r≠3 → 487≤r)  →  ¬487*487∣3895+1  →  alpha 487*weight 3895≤weight 487
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3895 by decide +kernel) hp |>.elim
  · change 4869 < 8193  →  Nat.Prime 4869  →  4869≠19  →  4869≠29  →  (∀r∈(4869+1).primeFactors,r≠2 → r≠3 → 487≤r)  →  ¬487*487∣4869+1  →  alpha 487*weight 4869≤weight 487
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4869 by decide +kernel) hp |>.elim
  · change 5843 < 8193  →  Nat.Prime 5843  →  5843≠19  →  5843≠29  →  (∀r∈(5843+1).primeFactors,r≠2 → r≠3 → 487≤r)  →  ¬487*487∣5843+1  →  alpha 487*weight 5843≤weight 487
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 6817 < 8193  →  Nat.Prime 6817  →  6817≠19  →  6817≠29  →  (∀r∈(6817+1).primeFactors,r≠2 → r≠3 → 487≤r)  →  ¬487*487∣6817+1  →  alpha 487*weight 6817≤weight 487
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 6817 by decide +kernel) hp |>.elim
  · change 7791 < 8193  →  Nat.Prime 7791  →  7791≠19  →  7791≠29  →  (∀r∈(7791+1).primeFactors,r≠2 → r≠3 → 487≤r)  →  ¬487*487∣7791+1  →  alpha 487*weight 7791≤weight 487
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 7791 by decide +kernel) hp |>.elim

set_option maxRecDepth 4096 in
private theorem cert_733 : ∀k:Fin 6,
    let p := 1466*(k.val+1)-1
    p < 10001  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  733≤r)  →
    ¬ 733*733∣p+1  →  alpha 733 * weight p ≤ weight 733 := by
  intro k
  fin_cases k
  · change 1465 < 10001  →  Nat.Prime 1465  →  1465≠19  →  1465≠29  →  (∀r∈(1465+1).primeFactors,r≠2 → r≠3 → 733≤r)  →  ¬733*733∣1465+1  →  alpha 733*weight 1465≤weight 733
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1465 by decide +kernel) hp |>.elim
  · change 2931 < 10001  →  Nat.Prime 2931  →  2931≠19  →  2931≠29  →  (∀r∈(2931+1).primeFactors,r≠2 → r≠3 → 733≤r)  →  ¬733*733∣2931+1  →  alpha 733*weight 2931≤weight 733
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 2931 by decide +kernel) hp |>.elim
  · change 4397 < 10001  →  Nat.Prime 4397  →  4397≠19  →  4397≠29  →  (∀r∈(4397+1).primeFactors,r≠2 → r≠3 → 733≤r)  →  ¬733*733∣4397+1  →  alpha 733*weight 4397≤weight 733
    intro hlt hp h19 h29 hm hs
    exact (by decide +kernel)
  · change 5863 < 10001  →  Nat.Prime 5863  →  5863≠19  →  5863≠29  →  (∀r∈(5863+1).primeFactors,r≠2 → r≠3 → 733≤r)  →  ¬733*733∣5863+1  →  alpha 733*weight 5863≤weight 733
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 5863 by decide +kernel) hp |>.elim
  · change 7329 < 10001  →  Nat.Prime 7329  →  7329≠19  →  7329≠29  →  (∀r∈(7329+1).primeFactors,r≠2 → r≠3 → 733≤r)  →  ¬733*733∣7329+1  →  alpha 733*weight 7329≤weight 733
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 7329 by decide +kernel) hp |>.elim
  · change 8795 < 10001  →  Nat.Prime 8795  →  8795≠19  →  8795≠29  →  (∀r∈(8795+1).primeFactors,r≠2 → r≠3 → 733≤r)  →  ¬733*733∣8795+1  →  alpha 733*weight 8795≤weight 733
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 8795 by decide +kernel) hp |>.elim

set_option maxRecDepth 4096 in
private theorem cert_751 : ∀k:Fin 4,
    let p := 1502*(k.val+1)-1
    p < 6007  →  p.Prime  →  p≠19  →  p≠29  →
    (∀r∈(p+1).primeFactors, r≠2  →  r≠3  →  751≤r)  →
    ¬ 751*751∣p+1  →  alpha 751 * weight p ≤ weight 751 := by
  intro k
  fin_cases k
  · change 1501 < 6007  →  Nat.Prime 1501  →  1501≠19  →  1501≠29  →  (∀r∈(1501+1).primeFactors,r≠2 → r≠3 → 751≤r)  →  ¬751*751∣1501+1  →  alpha 751*weight 1501≤weight 751
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 1501 by decide +kernel) hp |>.elim
  · change 3003 < 6007  →  Nat.Prime 3003  →  3003≠19  →  3003≠29  →  (∀r∈(3003+1).primeFactors,r≠2 → r≠3 → 751≤r)  →  ¬751*751∣3003+1  →  alpha 751*weight 3003≤weight 751
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 3003 by decide +kernel) hp |>.elim
  · change 4505 < 6007  →  Nat.Prime 4505  →  4505≠19  →  4505≠29  →  (∀r∈(4505+1).primeFactors,r≠2 → r≠3 → 751≤r)  →  ¬751*751∣4505+1  →  alpha 751*weight 4505≤weight 751
    intro hlt hp h19 h29 hm hs
    exact (show ¬ Nat.Prime 4505 by decide +kernel) hp |>.elim
  · change 6007 < 6007  →  Nat.Prime 6007  →  6007≠19  →  6007≠29  →  (∀r∈(6007+1).primeFactors,r≠2 → r≠3 → 751≤r)  →  ¬751*751∣6007+1  →  alpha 751*weight 6007≤weight 751
    intro hlt hp h19 h29 hm hs
    omega

theorem weight_default {p : ℕ} (h : p∉exceptional) (h3:p≠3) (h7:p≠7) :
    weight p = (((p:ℚ)+1)/((p:ℚ)-1))/t^padicValNat 3 (p+1) := by
  simp only [exceptional,mem_insert,mem_singleton,not_or] at h
  simp_all [weight]

theorem weight_bounds {p : ℕ} (hp:p.Prime) (h3:p≠3) (h7:p≠7) :
    alpha p ≤ weight p ∧ weight p ≤ (((p:ℚ)+1)/((p:ℚ)-1))/t^padicValNat 3 (p+1) := by
  by_cases h : p∈exceptional
  · exact finite_bounds p h
  rw [weight_default h h3 h7]
  refine ⟨?_,le_rfl⟩
  exact div_le_div_of_nonneg_right
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B hp.two_le)
    (pow_nonneg (by norm_num [t]) _)

theorem far_step {p c N : ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hN:2≤N) (hle:N≤p)
    (hbound:alpha c * (((N:ℚ)+1)/((N:ℚ)-1)) ≤ weight c) :
    alpha c * weight p ≤ weight c := by
  have hb := (weight_bounds hp hp3 hp7).2
  have hpow : (1:ℚ)≤t^padicValNat 3 (p+1) := one_le_pow₀ (by norm_num [t])
  have hw : weight p ≤ ((p:ℚ)+1)/((p:ℚ)-1) :=
    hb.trans (div_le_self (B_nonneg hp.one_lt.le) hpow)
  exact (mul_le_mul_of_nonneg_left (hw.trans (B_anti hN hle))
    (by dsimp [alpha,t]; positivity)).trans hbound

set_option maxHeartbeats 400000 in
private theorem row_step_5 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:5∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 5≤r) (hsq:¬5*5∣p+1) :
    alpha 5 * weight p ≤ weight 5 := by
  by_cases h : 88≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 10∣p+1 := (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 8 := by omega
    have he : p = 10*((u-1)+1)-1 := by omega
    have ht := cert_5 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_11 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:11∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 11≤r) (hsq:¬11*11∣p+1) :
    alpha 11 * weight p ≤ weight 11 := by
  by_cases h : 86≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 22∣p+1 := (show Nat.Coprime 2 11 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 3 := by omega
    have he : p = 22*((u-1)+1)-1 := by omega
    have ht := cert_11 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_23 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:23∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 23≤r) (hsq:¬23*23∣p+1) :
    alpha 23 * weight p ≤ weight 23 := by
  by_cases h : 467≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 46∣p+1 := (show Nat.Coprime 2 23 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 10 := by omega
    have he : p = 46*((u-1)+1)-1 := by omega
    have ht := cert_23 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_31 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:31∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 31≤r) (hsq:¬31*31∣p+1) :
    alpha 31 * weight p ≤ weight 31 := by
  by_cases h : 108≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 62∣p+1 := (show Nat.Coprime 2 31 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 1 := by omega
    have he : p = 62*((u-1)+1)-1 := by omega
    have ht := cert_31 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_43 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:43∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 43≤r) (hsq:¬43*43∣p+1) :
    alpha 43 * weight p ≤ weight 43 := by
  by_cases h : 5503≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 86∣p+1 := (show Nat.Coprime 2 43 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 64 := by omega
    have he : p = 86*((u-1)+1)-1 := by omega
    have ht := cert_43 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_47 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:47∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 47≤r) (hsq:¬47*47∣p+1) :
    alpha 47 * weight p ≤ weight 47 := by
  by_cases h : 1203≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 94∣p+1 := (show Nat.Coprime 2 47 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 12 := by omega
    have he : p = 94*((u-1)+1)-1 := by omega
    have ht := cert_47 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_53 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:53∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 53≤r) (hsq:¬53*53∣p+1) :
    alpha 53 * weight p ≤ weight 53 := by
  by_cases h : 264≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 106∣p+1 := (show Nat.Coprime 2 53 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 2 := by omega
    have he : p = 106*((u-1)+1)-1 := by omega
    have ht := cert_53 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_59 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:59∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 59≤r) (hsq:¬59*59∣p+1) :
    alpha 59 * weight p ≤ weight 59 := by
  by_cases h : 353≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 118∣p+1 := (show Nat.Coprime 2 59 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 3 := by omega
    have he : p = 118*((u-1)+1)-1 := by omega
    have ht := cert_59 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_61 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:61∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 61≤r) (hsq:¬61*61∣p+1) :
    alpha 61 * weight p ≤ weight 61 := by
  by_cases h : 872≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 122∣p+1 := (show Nat.Coprime 2 61 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 7 := by omega
    have he : p = 122*((u-1)+1)-1 := by omega
    have ht := cert_61 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_71 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:71∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 71≤r) (hsq:¬71*71∣p+1) :
    alpha 71 * weight p ≤ weight 71 := by
  by_cases h : 519≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 142∣p+1 := (show Nat.Coprime 2 71 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 3 := by omega
    have he : p = 142*((u-1)+1)-1 := by omega
    have ht := cert_71 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_79 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:79∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 79≤r) (hsq:¬79*79∣p+1) :
    alpha 79 * weight p ≤ weight 79 := by
  by_cases h : 194≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 158∣p+1 := (show Nat.Coprime 2 79 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 1 := by omega
    have he : p = 158*((u-1)+1)-1 := by omega
    have ht := cert_79 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_127 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:127∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 127≤r) (hsq:¬127*127∣p+1) :
    alpha 127 * weight p ≤ weight 127 := by
  by_cases h : 16385≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 254∣p+1 := (show Nat.Coprime 2 127 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 64 := by omega
    have he : p = 254*((u-1)+1)-1 := by omega
    have ht := cert_127 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_137 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:137∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 137≤r) (hsq:¬137*137∣p+1) :
    alpha 137 * weight p ≤ weight 137 := by
  by_cases h : 547≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 274∣p+1 := (show Nat.Coprime 2 137 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 2 := by omega
    have he : p = 274*((u-1)+1)-1 := by omega
    have ht := cert_137 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_157 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:157∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 157≤r) (hsq:¬157*157∣p+1) :
    alpha 157 * weight p ≤ weight 157 := by
  by_cases h : 502≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 314∣p+1 := (show Nat.Coprime 2 157 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 1 := by omega
    have he : p = 314*((u-1)+1)-1 := by omega
    have ht := cert_157 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_191 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:191∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 191≤r) (hsq:¬191*191∣p+1) :
    alpha 191 * weight p ≤ weight 191 := by
  by_cases h : 763≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 382∣p+1 := (show Nat.Coprime 2 191 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 2 := by omega
    have he : p = 382*((u-1)+1)-1 := by omega
    have ht := cert_191 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_211 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:211∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 211≤r) (hsq:¬211*211∣p+1) :
    alpha 211 * weight p ≤ weight 211 := by
  by_cases h : 700≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 422∣p+1 := (show Nat.Coprime 2 211 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 1 := by omega
    have he : p = 422*((u-1)+1)-1 := by omega
    have ht := cert_211 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_283 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:283∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 283≤r) (hsq:¬283*283∣p+1) :
    alpha 283 * weight p ≤ weight 283 := by
  by_cases h : 6001≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 566∣p+1 := (show Nat.Coprime 2 283 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 10 := by omega
    have he : p = 566*((u-1)+1)-1 := by omega
    have ht := cert_283 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_313 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:313∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 313≤r) (hsq:¬313*313∣p+1) :
    alpha 313 * weight p ≤ weight 313 := by
  by_cases h : 2503≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 626∣p+1 := (show Nat.Coprime 2 313 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 4 := by omega
    have he : p = 626*((u-1)+1)-1 := by omega
    have ht := cert_313 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_367 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:367∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 367≤r) (hsq:¬367*367∣p+1) :
    alpha 367 * weight p ≤ weight 367 := by
  by_cases h : 1280≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 734∣p+1 := (show Nat.Coprime 2 367 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 1 := by omega
    have he : p = 734*((u-1)+1)-1 := by omega
    have ht := cert_367 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_421 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:421∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 421≤r) (hsq:¬421*421∣p+1) :
    alpha 421 * weight p ≤ weight 421 := by
  by_cases h : 4097≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 842∣p+1 := (show Nat.Coprime 2 421 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 4 := by omega
    have he : p = 842*((u-1)+1)-1 := by omega
    have ht := cert_421 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_487 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:487∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 487≤r) (hsq:¬487*487∣p+1) :
    alpha 487 * weight p ≤ weight 487 := by
  by_cases h : 8193≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 974∣p+1 := (show Nat.Coprime 2 487 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 8 := by omega
    have he : p = 974*((u-1)+1)-1 := by omega
    have ht := cert_487 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_733 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:733∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 733≤r) (hsq:¬733*733∣p+1) :
    alpha 733 * weight p ≤ weight 733 := by
  by_cases h : 10001≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 1466∣p+1 := (show Nat.Coprime 2 733 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 6 := by omega
    have he : p = 1466*((u-1)+1)-1 := by omega
    have ht := cert_733 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

set_option maxHeartbeats 400000 in
private theorem row_step_751 {p:ℕ} (hp:p.Prime) (hp3:p≠3) (hp7:p≠7)
    (hp19:p≠19) (hp29:p≠29) (h2:2∣p+1) (hd:751∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → 751≤r) (hsq:¬751*751∣p+1) :
    alpha 751 * weight p ≤ weight 751 := by
  by_cases h : 6007≤p
  · exact far_step hp hp3 hp7 (by decide) h (by decide +kernel)
  · have hmul : 1502∣p+1 := (show Nat.Coprime 2 751 by decide).mul_dvd_of_dvd_of_dvd h2 hd
    obtain ⟨u,hu⟩ := hmul
    have hu0 : 1≤u := by omega
    have huk : u-1 < 4 := by omega
    have he : p = 1502*((u-1)+1)-1 := by omega
    have ht := cert_751 ⟨u-1,huk⟩
    dsimp only at ht
    rw [←he] at ht
    exact ht (by omega) hp hp19 hp29 hmin hsq

theorem weight_step {p c : ℕ} (hp:p.Prime) (hc:c.Prime)
    (hp2:p≠2) (hp3:p≠3) (hp7:p≠7) (hp19:p≠19) (hp29:p≠29)
    (hc3:c≠3) (hc7:c≠7) (hd:c∣p+1)
    (hmin:∀r∈(p+1).primeFactors,r≠2 → r≠3 → c≤r)
    (hsq:¬c*c∣p+1)
    (hne:weight c ≠ (((c:ℚ)+1)/((c:ℚ)-1))/t^padicValNat 3 (c+1)) :
    alpha c * weight p ≤ weight c := by
  have hm:c∈exceptional := by
    by_contra h
    exact hne (weight_default h hc3 hc7)
  have h2 : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2); omega)
  simp only [exceptional,mem_insert,mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row_step_5 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_11 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_23 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_31 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_43 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_47 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_53 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_59 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_61 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_71 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_79 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_127 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_137 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_157 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_191 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_211 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_283 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_313 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_367 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_421 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_487 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_733 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq
  · exact row_step_751 hp hp3 hp7 hp19 hp29 h2 hd hmin hsq

end Erdos1052NoNineteen
