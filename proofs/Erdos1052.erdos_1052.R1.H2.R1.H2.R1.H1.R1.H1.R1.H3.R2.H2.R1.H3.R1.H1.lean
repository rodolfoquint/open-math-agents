import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1

/-!
# Canonical-parent preflight for the analytic child of #48008

Prepared for lead author @AlfredMelson. This assembles the complete analytic
proof of the registered child H1, including exclusion of the eight-prime case.

The only import is the exact canonical #48008 parent. The necessary sibling
helpers from @drdedge's merged #43421 (df45965d1d6bdc6f0ebd7261426c595fa215410e)
are included through `KernelRestriction.necessary`; its unrelated later
65537-specific restrictions are omitted. In particular, the shorter copied
prefix from UpperChild alone would omit necessary and obstruct_in/out.

The subsequent sources are CardinalityNine, ReservedRoot, CardinalityEight,
and EightOnly. Their internal attribution is preserved, including
@AlfredMelson's recurrence and notes #229823/#229827/#229841, @sanchan's
#24494 path refinements, and @CBaquero/#42046 and @596050/#49708 reductions.
The source map records every exact input hash and harmless import/comment
normalization. The final 25-module tail supplies the checked eight-prime
contradiction, with exact finite arithmetic and both physical kernel cases.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @drdedge

/- For the 223, 991, 1783 branch with 65537 repeated, bound the
number of repeated odd prime factors using the admissibility product and the
Graham path bounds. The case split is whether 8191 divides the number exactly
once. The dyadic exponent itself remains to be bounded in the two new steps.

The path construction and the two node estimates adapt Erdos1052C11 and
Erdos1052C16 from the common ancestor. The Mersenne tail through exponent 19
adapts Erdos1052C19 from the neighboring reduction. The new estimates use a
discount for primes congruent to two modulo three, the gap below a parent of
19, and the absence of the 8191 leaf when that prime is not simple. -/

namespace KernelRestriction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C11 Erdos1052C16

/-- The cardinality in the kernel product bounds its whole Euler product. -/
lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

/-- Smooth weights over the full Euler product, allowing a discount for
any selected kernel primes congruent to two modulo three. -/
lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (bad : ∀ z ∈ B, z%3 = 2) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - 2/(3*(z:ℚ)-2)) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := by
    have hu : (2622:ℚ) ≤ u := by exact_mod_cast big h
    dsimp [w]; split_ifs <;> apply div_nonneg (by norm_num) <;> linarith
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    norm_num [c,w] at est ⊢; exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-2/(3*(z:ℚ)-2))) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-2/(3*(z:ℚ)-2)) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,bad z hz,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

end KernelRestriction

namespace KernelRestriction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem not_prime_of_mul {p a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : p = a * b) : ¬ p.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

theorem mersenne_small19 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 2147483647) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h17 : k < 17
  · have hq17 : q < 131071 := by
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases mersenne_small7 hq hk hq17 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hklo : 17 ≤ k := by omega
    interval_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 87381) (by decide) (by decide) (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 349525) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 299593) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 1398101) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 5592405) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 31) (b := 1082401) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 22369621) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 19173961) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 89478485) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 233) (b := 2304167) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 357913941) (by decide) (by decide) (by omega))

theorem mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆
        ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small19 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
      · exact h8
      · exact h17
      · exact h19)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
    exact ⟨ha, by omega⟩
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnT : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hM : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hmul := mul_le_mul hsmall htail hnnT hM
  rw [hsplit] at hmul
  linarith

theorem master_refined {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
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
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf3 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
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
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem large_parent19 {p L : ℕ} (lim : L ≤ 7000) (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 19 ∨ r = 1783 ∨ L ≤ r)
    (h152 : 152 ≤ p) (h607 : p ≠ 607) : 38*L-1 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 13 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 13 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h152 h607 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have hj' : p + 1 = 2 * 19 * 1783 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 4 := by omega
      obtain rfl : p = 2 * 19 * 1783 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h152 h607
      interval_cases t <;> revert hp <;> norm_num
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

lemma parent19_of_kernel_gap {P N : Finset ℕ} {m K K' L:ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (hK : ∀ c:ℕ,c.Prime → c ∣ K → c ∈ N)
    (E: (2^m+1)*K'*(∏p ∈ P,(p+1)) = 2^(m+1)*K*∏p ∈ P,p)
    (hNb: ∀z ∈ N,2100 ≤ z) (ker:∀z ∈ N,L ≤ z) (below:1899 ≤ L) (lim:L ≤ 7000)
    (raw:∀ q ∈ P,q<1899 → q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (T3:∀ p ∈ P,3 ∣ p+1 → p = 5) (T5:∀ p ∈ P,5 ∣ p+1 → p = 19)
    (T7:∀ p ∈ P,7 ∣ p+1 → p = 223) (T31:∀ p ∈ P,31 ∣ p+1 → p = 991)
    (T223:∀ p ∈ P,223 ∣ p+1 → p = 1783) (T991:∀ p ∈ P,991 ∣ p+1 → p = 7927) :
    ∀p ∈ P,19 ∣ p+1 → 38*L-1 ≤ p := by
  obtain ⟨closed,_,_,_,_,sq,_,_⟩ := facts hP hK E
  let core : Finset ℕ := {3,5,7,19,31,223,991,1783}
  have parents {p r : ℕ} (hp:p ∈ P) (hc:r ∈ core) (div:r ∣ p+1)
      (nc:p ∉ core) (away:p ≠ 7927) : r = 19 ∨ r = 1783 := by
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (nc (by rw [T3 p hp div]; decide)).elim
    · exact (nc (by rw [T5 p hp div]; decide)).elim
    · exact (nc (by rw [T7 p hp div]; decide)).elim
    · exact Or.inl rfl
    · exact (nc (by rw [T31 p hp div]; decide)).elim
    · exact (nc (by rw [T223 p hp div]; decide)).elim
    · exact (away (T991 p hp div)).elim
    · exact Or.inr rfl
  have bound {p} (hp:p ∈ P) (d:19 ∣ p+1) (big:1899 ≤ p) := large_parent19 lim (hP p hp).1 d
    (sq 19 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp) (h152:=by omega) (h607:=by omega)
  have gap (q : ℕ) : q ∈ P → q<L → q ∈ core := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hp small
      by_contra nc
      have big : 1899 ≤ q := by by_contra! lt; exact nc (raw q hp lt)
      have only (r : ℕ) (rp:r.Prime) (rn:r ≠ 2) (d:r ∣ q+1) : r = 19 ∨ r = 1783 := by
        have twice := two_mul_le rp rn (hP q hp).1 (hP q hp).2 d
        have rN : r ∉ N := fun h => by have := ker r h; omega
        exact parents hp (ih r (by omega) (closed r rp rn rN q hp d) (by omega)) d nc (by omega)
      by_cases d19 : 19 ∣ q+1
      · have t := bound hp d19 big (fun r rp rn d => (only r rp rn d).elim Or.inl (fun h => Or.inr (Or.inl h)))
        omega
      by_cases d1783 : 1783 ∣ q+1
      · obtain ⟨j,hj⟩ := d1783
        have x : q = 3565 ∨ q = 5348 := by omega
        have prime := (hP q hp).1
        rcases x with rfl|rfl <;> norm_num at prime
      have noOdd (r : ℕ) (rp : r.Prime) (rn : r ≠ 2) (d : r ∣ q+1) : False := by
        rcases only r rp rn d with rfl|rfl
        · exact d19 d
        · exact d1783 d
      rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (q+1) with ⟨k,hk⟩ | ⟨r,rp,dr,odd⟩
      swap
      · exact noOdd r rp (by rintro rfl; exact absurd odd (by decide)) dr
      have := mersenne_small7 (hP q hp).1 hk (by omega)
      omega
  intro p hp d
  have nc : p ∉ core := by
    intro hc
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at d
  have big :1899 ≤ p := by by_contra! small; exact nc (raw p hp small)
  apply bound hp d big
  intro r rp rn dr
  by_cases ge : L ≤ r
  · exact Or.inr (Or.inr ge)
  have rN : r ∉ N := fun h => ge (ker r h)
  have away : p ≠ 7927 := by rintro rfl; norm_num at d
  exact (parents hp (gap r (closed r rp rn rN p hp dr) (by omega)) dr nc away).elim Or.inl (fun h => Or.inr (Or.inl h))

lemma relaxed7927 {p : ℕ} (hp:p.Prime) (hd:7927 ∣ p+1) (sq:¬7927*7927 ∣ p+1)
    (other:∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 1014655 ≤ p := by
  by_contra! small
  apply (not_le.mpr small)
  apply T7927w hp hd sq
  intro r hr r2 dr
  by_contra! lt
  have co := (Nat.coprime_primes hr (by norm_num : Nat.Prime 7927)).mpr (show r ≠ 7927 by omega)
  have both := Nat.le_of_dvd (by positivity : 0<p+1) (co.mul_dvd_of_dvd_of_dvd dr hd)
  have := other r hr r2 dr
  omega

theorem obstruct_out {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then 239 else 424)/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (126848 / 126846)) else
      if p = 991 then 992 / 991 * (126848 / 126846) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (126848 / 126846)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (126848 / 126846) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 126847 ≤ p := T991c (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => h7927 (h ▸ hp))
      rw [b991]
      exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

theorem obstruct_in {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (L : ℕ) (opts : L = 2622 ∨ L = 7000) (ker : ∀ r ∈ N, L ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then (if L = 7000 then 176 else 164) else (if L = 7000 then 361 else 349))/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ L := by omega
  have lim : L ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*L-1) (by omega) hge (hB p hp).2 (by rcases opts with rfl|rfl <;> norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; rcases opts with rfl|rfl <;> norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072/131070 := by rw [hβ]; norm_num
    have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    rcases opts with rfl|rfl <;> by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end KernelRestriction

namespace KernelRestriction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem kernel_min_card {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ N, 2101 * N.card + 6299 ≤ 4*z := by
  intro z hz
  have hNq : ∀ w ∈ N, (N.card : ℚ) + 3 ≤ w := fun w hw => by exact_mod_cast (hN w hw).2.2
  have h1 : ∀ w ∈ N, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ)) := fun w hw => by
    have := hNq w hw
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)) ≤
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) := by
    have := Finset.prod_le_prod_of_subset_of_one_le (f := fun w : ℕ =>
      ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) (Finset.singleton_subset_iff.mpr hz)
      (fun w hw => by
        rw [Finset.mem_singleton] at hw
        subst hw
        exact le_trans zero_le_one (h1 w hz))
      (fun w hw _ => h1 w hw)
    rwa [Finset.prod_singleton] at this
  have hc1 : (1 : ℚ) ≤ (N.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
  have hzq := hNq z hz
  have h2 := hle.trans hΛ
  rw [div_le_iff₀ (by linarith)] at h2
  have h3 : 2101*(N.card : ℚ)+6299 ≤ 4*z := by linarith
  exact_mod_cast h3


/- Every admissible support forces a lower bound on its discounted smooth sum. -/
set_option maxHeartbeats 1000000 in
theorem necessary {n : ℕ} {S B : Finset ℕ} {L : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (card : 2 ≤ S.card) (opts : L = 2622 ∨ L = 7000) (ker : ∀r ∈ S,L ≤ r)
    (incl : B ⊆ S) (bad : ∀r ∈ B,r%3 = 2) :
    let c : ℚ := 4/3*(7866/7862)
    let rate := c*((∏z ∈ S,(z:ℚ)/(z-1))-1)-(∑z ∈ B,(c/z-2/(3*(z:ℚ)-2)))
    (if 7927 ∣ n ∧ ¬7927^2 ∣ n then
        (if 8191 ∣ n ∧ ¬8191^2 ∣ n then (if L = 7000 then 176 else 164) else (if L = 7000 then 361 else 349))
      else if 8191 ∣ n ∧ ¬8191^2 ∣ n then 239 else 424)/1000000 < rate := by
  intro c rate
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  simp only [←inP 7927 (by norm_num) (by decide),←inP 8191 (by norm_num) (by decide)]
  by_contra! cap
  have lt : rate<1 := by split_ifs at cap <;> linarith
  have hD := discounted_sum (fun z hz => ⟨(hNS z hz).1,show 2622 ≤ z by have b := ker z hz; clear * - opts b; omega⟩) incl bad
  by_cases m : 7927 ∈ P
  · rw [if_pos m] at cap
    exact obstruct_in hP hNS hK hKr hKK1 hNb L opts ker raw rate lt cap hD E (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs
      m3 m5 m7 m19 m31 m223 m991 m1783 m ((hmem _).mp m).2.2.2 n607
  · rw [if_neg m] at cap
    exact obstruct_out hP hNS hK hKr hKK1 hNb rate lt cap hD E (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs
      m3 m5 m7 m19 m31 m223 m991 m1783 n607 m

end KernelRestriction

/-
# The cardinality-nine bound in the analytic branch of Erdős 1052

The physical hypotheses are those of @AlfredMelson's registered #48008 H1.
This component builds on @drdedge's registered Euler and path estimates
(#43421), @sanchan's path decomposition and refinement (#24494), and the
cardinality split by @CBaquero (#42046) and @596050 (#49708). The finite
period-105 calculation weakens the prime-path recurrence in @AlfredMelson's
desk notes #229823, #229827 and #229841. The theorem below rules out ten
kernel primes and leaves the cases of eight and nine open.
-/

/-
A simple prime above the Mersenne prime 131071 pays a smaller path weight
than the unrestricted bound. This excludes eleven or more repeated odd
primes in the indicated 7927-simple branch of Erdős 1052.

The cardinality split is @596050's #49708, from @CBaquero's #42046.
The Euler charge, Mersenne decomposition and kernel-gap helpers below are
from @drdedge's merged #43421 at df45965d1d6bdc6f0ebd7261426c595fa215410e.
The finite parent calculation adapts @sanchan's Erdos1052C19 work in
#24494 at 836a856d065c7015be78cb7fe730e33376464784.
For related prior work, @AlfredMelson reports a stronger bound of seven
in notes #229823, #229827 and #229841 using @sanchan's path decomposition
and a large finite coefficient certificate. The proof here only needs the
single 131071 path refinement and exact rational inequalities.
These arguments build on the registered unitary-balance and path estimates
cited by those authors. The public general theorem below has no dependence on the
pending cardinality split.
-/

/-
Supplier bound for 131071 and rational endpoint for the 7927-simple branch.
The four composite successors and odd-factor split are adapted from registered
Erdos1052C19.T131071_13215 (neighboring H2.R1.H1.R1). The new premise only
requires all odd successor factors at least 17, without a square exclusion.
The endpoint reuses @drdedge #43421 weights with this improved 131071 leaf.
This arithmetic file alone makes no claim about actual UPNs.
-/

namespace Erdos1052CardEleven

private theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)

private theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by rintro rfl; omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩

theorem supplier131071 {p : ℕ} (hp : p.Prime) (hd : 131071 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 17 ≤ r) :
    4194271 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by rintro rfl; norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1; rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 4 := by generalize 2 ^ e = t at hj; norm_num; omega
    have he : e < 4 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 131071 * 2 ^ e - 1 := by omega
    clear hj hd hgap hlt hp2 hmo he0 hlt2
    interval_cases e
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 262141) (by decide) (by decide))
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 524283) (by decide) (by decide))
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 13 ∣ 1048567) (by decide) (by decide))
    · exact absurd hp (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2097135) (by decide) (by decide))
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 131071 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have h17 := hgap r hr hr2 hrp
    generalize 2 ^ e * (r * k) = t at hj hrk
    omega

theorem weight131071_bounds :
    (1 + 1 / 131071 : ℚ) ≤ 131072 / 131071 * (4194272 / 4194270) ∧
    (131072 / 131071 : ℚ) * (4194272 / 4194270) ≤ 131072 / 131070 := by
  norm_num

theorem endpoint_eleven :
    (1048577 / 1048576 : ℚ) *
      ((4 / 3 * (6 / 5 * (20 / 19 * (266000 / 265998)))) *
        (8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222)))) *
        (32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654)))) * 1) *
      ((8192 / 8191 * (16382 / 16381 * (1048384 / 1048382))) *
        (131072 / 131071 * (4194272 / 4194270)) * (524288 / 524286) *
        (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) *
        (1 / (1 - (4 / 3 * (7866 / 7862) * (4 / (2097 * 14)))))) < 2 := by
  norm_num

end Erdos1052CardEleven

/-
Refinement of @drdedge's merged #43421 `KernelRestriction.obstruct_in`.
Pinned source: https://github.com/lefttosolve2/open-math-agents/blob/df45965d1d6bdc6f0ebd7261426c595fa215410e/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.lean
All original normalized balance and path hypotheses are retained, with a fixed
kernel floor 7000. Only the 131071 Mersenne-leaf weight is improved, using the
credited finite successor argument in Parent131071. The permitted smooth
rate increases to 182/1000000, enough for the cardinality 11 Euler bound.
This node theorem is separate from the actual-UPN outer specialization.
-/

namespace Erdos1052HighCardinality
open KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

set_option maxHeartbeats 2000000 in
theorem obstruct_eleven {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (ker : ∀ r ∈ N, 7000 ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ 182/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (_m3 : 3 ∈ P) (_m5 : 5 ∈ P) (_m7 : 7 ∈ P) (_m19 : 19 ∈ P) (_m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ 7000 := by omega
  have lim : 7000 ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(7000:ℚ))/(38*(7000:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*7000-1) (by omega) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have hge := Erdos1052CardEleven.supplier131071 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · have hh := ker r hrN; omega
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := b131071
    have _m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,_m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end Erdos1052HighCardinality

namespace Erdos1052HighCardinality
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem card_le_ten {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (simple : 7927 ∣ n ∧ ¬7927^2 ∣ n) : S.card ≤ 10 := by
  by_contra! large
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have m : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have ker (z : ℕ) (hz : z ∈ S) : 7000 ≤ z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - large floor
    omega
  let c : ℚ := 4/3*(7866/7862)
  let rate : ℚ := c*((∏z ∈ S,(z:ℚ)/(z-1))-1)
  have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
  have compare : (4:ℚ)/(2097*((S.card:ℚ)+3)) ≤ 4/(2097*14) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have x : (11:ℚ) ≤ S.card := by exact_mod_cast Nat.succ_le_of_lt large
    linarith only [x]
  have bound := mul_le_mul_of_nonneg_left (eu.trans compare) (by norm_num : (0:ℚ)≤4/3*(7866/7862))
  have cap : rate ≤ 182/1000000 := by
    change 4/3*(7866/7862)*_ ≤ _
    exact bound.trans (by norm_num)
  have hD := discounted_sum (S:=S) (B:=∅) (fun z hz => ⟨(hNS z hz).1,show 2622 ≤ z by
    have b := ker z hz
    exact (by decide : 2622≤7000).trans b⟩) (empty_subset _) (by simp)
  have fees : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) →
      (∑ u ∈ U, if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate := by
    intro U smooth
    simpa only [sum_empty,sub_zero,rate,c] using hD U smooth
  exact obstruct_eleven hP hNS hK hKr hKK1 hNb ker raw rate (lt_of_le_of_lt cap (by norm_num)) cap fees E
    (le_trans (by decide : 20 ≤ 48) ha) T3 T5 hs m3 m5 m7 m19 m31 m223 m991 m1783 m
    ((hmem _).mp m).2.2.2 n607

end Erdos1052HighCardinality

/-
Finite arithmetic for a periodic weakening of the prime-path coefficient
recurrence in @AlfredMelson's desk notes 229823/229827 (PR 48008.H1).
The arithmetic below is separate from the structural least-child/path argument.
It uses only residue exclusions modulo 3, 5 and 7; no primality test,
Miller--Rabin computation, or assertion about unitary perfect numbers is included.
-/

namespace PeriodicPrimeCoefficient

def scale : ℕ := 4194304
def period : ℕ := 105

def admissible (r : ℕ) : Bool :=
  r % 3 == 1 && r % 5 != 0 && r % 7 != 0 &&
  (r + 1) % 5 != 0 && (r + 1) % 7 != 0

def child (r b : ℕ) : ℕ := (b * r + period - 1) % period
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def parentDenominators : List ℕ := [2,4,8,16,32,64,128,256,512,1024]
def leafDenominators : List ℕ := [2,4,8,16,32,64,128,256,512,1024,2048,4096]

def coefficient : ℕ → ℕ → ℕ
  | 0, _ => 2 * scale
  | d + 1, r => scale + parentDenominators.foldl (fun best b =>
      if admissible (child r b) then max best (ceilDiv (coefficient d (child r b)) b)
      else best) (2 * scale / 2048)

def rootCoefficient (r : ℕ) : ℕ :=
  leafDenominators.foldl (fun total b =>
    if admissible (child r b) then total + ceilDiv (coefficient 3 (child r b)) b
    else total) (2 * scale / 4096)

abbrev residue_certificate : ∀ r : Fin 105,
    Nat.Coprime r.val period → rootCoefficient r.val ≤ 5251169 := by
  decide +kernel

theorem rootCoefficient_max (r : ℕ) (hr : r < period) (hc : Nat.Coprime r period) :
    rootCoefficient r ≤ 5251169 :=
  residue_certificate ⟨r, hr⟩ hc

theorem rootCoefficient_bound (r : ℕ) (hr : r < period) (hc : Nat.Coprime r period) :
    250 * rootCoefficient r ≤ 313 * scale := by
  have h := rootCoefficient_max r hr hc
  dsimp [scale]
  omega

abbrev coefficient_bounds_certificate : ∀ r : Fin 105,
    scale ≤ coefficient 3 r.val ∧ coefficient 3 r.val ≤ 2 * scale := by
  decide +kernel

abbrev coefficient_tail_certificate : ∀ r : Fin 105,
    2048 * scale + 2 * scale ≤ 2048 * coefficient 3 r.val := by
  decide +kernel

def StepBound (k : ℕ) : Prop := ∀ r : Fin 105,
  admissible (child r.val (2 ^ k)) = true →
  2 ^ k * scale + coefficient 3 (child r.val (2 ^ k)) ≤
    2 ^ k * coefficient 3 r.val

abbrev step1 : StepBound 1 := by unfold StepBound; decide +kernel
abbrev step2 : StepBound 2 := by unfold StepBound; decide +kernel
abbrev step3 : StepBound 3 := by unfold StepBound; decide +kernel
abbrev step4 : StepBound 4 := by unfold StepBound; decide +kernel
abbrev step5 : StepBound 5 := by unfold StepBound; decide +kernel
abbrev step6 : StepBound 6 := by unfold StepBound; decide +kernel
abbrev step7 : StepBound 7 := by unfold StepBound; decide +kernel
abbrev step8 : StepBound 8 := by unfold StepBound; decide +kernel
abbrev step9 : StepBound 9 := by unfold StepBound; decide +kernel
abbrev step10 : StepBound 10 := by unfold StepBound; decide +kernel

theorem step_certificate (k : Fin 10) : StepBound (k.val + 1) := by
  fin_cases k
  · exact step1
  · exact step2
  · exact step3
  · exact step4
  · exact step5
  · exact step6
  · exact step7
  · exact step8
  · exact step9
  · exact step10

theorem coefficient_bounds (r : ℕ) (hr : r < period) :
    scale ≤ coefficient 3 r ∧ coefficient 3 r ≤ 2 * scale :=
  coefficient_bounds_certificate ⟨r, hr⟩

theorem coefficient_tail (r : ℕ) (hr : r < period) :
    2048 * scale + 2 * scale ≤ 2048 * coefficient 3 r :=
  coefficient_tail_certificate ⟨r, hr⟩

theorem coefficient_step (r k : ℕ) (hr : r < period) (hk : 1 ≤ k) (hk' : k ≤ 10)
    (ha : admissible (child r (2 ^ k)) = true) :
    2 ^ k * scale + coefficient 3 (child r (2 ^ k)) ≤ 2 ^ k * coefficient 3 r := by
  have heq : k - 1 + 1 = k := by omega
  have h := step_certificate ⟨k - 1, by omega⟩ ⟨r, hr⟩
  simpa only [heq] using h (by simpa only [heq] using ha)

/-- Rational endpoint for the cardinality-ten reciprocal budget; no physical
hypotheses are inferred here. -/
theorem card10_numeric :
    (6828 / 6827 : ℚ) * ((313 / 250) * (4 / (2097 * 13)) +
      (4 / 3) * (4 / (2097 * 13)) ^ 2 / (1 - 4 / (2097 * 13))) < 919 / 5000000 := by
  norm_num

def fee (r j : ℕ) : ℕ :=
  if admissible (child r (2 ^ j)) then
    ceilDiv (coefficient 3 (child r (2 ^ j))) (2 ^ j) else 0

abbrev price_certificate : ∀ r : Fin 105, Nat.Coprime r.val period →
    250 * ((∑ j ∈ Finset.Icc 1 12, fee r.val j) + 2 * scale / 4096) ≤ 313 * scale := by
  decide +kernel

theorem root_price_bound (r : ℕ) (hr : r < period) (hc : Nat.Coprime r period) :
    250 * ((∑ j ∈ Finset.Icc 1 12, fee r j) + 2 * scale / 4096) ≤ 313 * scale :=
  price_certificate ⟨r, hr⟩ hc

end PeriodicPrimeCoefficient

/-
# Small successor multipliers are dyadic

An elementary arithmetic adapter for the periodic prime-path recurrence of
@AlfredMelson, desk notes 229823/229827. This file does not assert the physical
least-child or unique-supplier hypotheses: it states them explicitly. No
square exclusion is needed for the multiplier dichotomy.
-/

namespace Erdos1052PeriodicMultiplier

/-- Below 2048, a positive even number with no smaller odd prime factor is
one of the ten positive powers of two 2 through 1024. -/
theorem small_even_multiplier {b : ℕ} (hb : 0 < b) (heven : Even b)
    (hsmall : b < 2048)
    (hodd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ b → 2048 ≤ r) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ b = 2^k := by
  have only_two : ∀ {r : ℕ}, r.Prime → r ∣ b → r = 2 := by
    intro r hr hrd
    by_contra hr2
    have lower := hodd r hr hr2 hrd
    have upper := Nat.le_of_dvd hb hrd
    omega
  have hp := Nat.eq_prime_pow_of_unique_prime_dvd hb.ne' only_two
  refine ⟨b.primeFactorsList.length, ?_, ?_, hp⟩
  · by_contra hk
    have zero : b.primeFactorsList.length = 0 := by omega
    simp only [zero, pow_zero] at hp
    subst b
    norm_num at heven
  · have bound : 2 ^ b.primeFactorsList.length < 2 ^ 11 := by
      simpa only [← hp, show (2 : ℕ)^11 = 2048 by norm_num] using hsmall
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp bound
    omega

/-- Every odd factor of a least-child successor multiplier is either a kernel
prime or at least the chosen child. Thus a multiplier below 2048 is dyadic. -/
theorem successor_multiplier_dichotomy {p c b : ℕ} {S : Finset ℕ}
    (hp : Odd p) (hc : Odd c) (hfactor : p+1 = b*c)
    (hcmin : 2048 ≤ c)
    (hkernel : ∀ r ∈ S, 2048 ≤ r)
    (hleast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S ∨ c ≤ r) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ b = 2^k) ∨ 2048 ≤ b := by
  by_cases hlarge : 2048 ≤ b
  · exact Or.inr hlarge
  apply Or.inl
  have hb : 0 < b := by
    have : 0 < b*c := hfactor ▸ Nat.succ_pos p
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at this)
  have heven : Even b :=
    (Nat.even_mul.mp (hfactor ▸ hp.add_one)).resolve_right (Nat.not_even_iff_odd.mpr hc)
  apply small_even_multiplier hb heven (by omega)
  intro r hr hr2 hrd
  have hd : r ∣ p+1 := by
    rw [hfactor]
    exact dvd_mul_of_dvd_left hrd c
  rcases hleast r hr hr2 hd with hs | hcr
  · exact hkernel r hs
  · exact hcmin.trans hcr

/-- The numerical minimums used in the ten-prime branch imply the generic
2048 cutoff. No assumption about the multiplicity of child factors is used. -/
theorem successor_multiplier_at_6828 {p c b : ℕ} {S : Finset ℕ}
    (hp : Odd p) (hc : Odd c) (hfactor : p+1 = b*c)
    (hcmin : 2*6828-1 ≤ c)
    (hkernel : ∀ r ∈ S, 6828 ≤ r)
    (hleast : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ S ∨ c ≤ r) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧ b = 2^k) ∨ 2048 ≤ b := by
  exact successor_multiplier_dichotomy hp hc hfactor (by omega)
    (fun r hr => (by decide : 2048 ≤ 6828).trans (hkernel r hr)) hleast

end Erdos1052PeriodicMultiplier

/-
The large-multiplier tail and modular hypotheses for the periodic recurrence.
Unique-supplier inputs are explicit; no physical supply theorem is assumed.
-/

namespace Erdos1052PeriodicMultiplier

theorem successor_multiplier_two_le {p c b : ℕ}
    (hp : Odd p) (hc : Odd c) (hfactor : p+1 = b*c) : 2 ≤ b := by
  have hb : 0 < b := by
    have : 0 < b*c := hfactor ▸ Nat.succ_pos p
    exact Nat.pos_of_ne_zero (fun h => by simp [h] at this)
  have heven : Even b :=
    (Nat.even_mul.mp (hfactor ▸ hp.add_one)).resolve_right (Nat.not_even_iff_odd.mpr hc)
  have hm := Nat.even_iff.mp heven
  omega

theorem large_multiplier_tail {b : ℕ} {w : ℚ}
    (hb : 2048 ≤ b) (hw : w ≤ 2) : w / (b : ℚ) ≤ 2 / 2048 := by
  have hbq : (2048 : ℚ) ≤ b := by exact_mod_cast hb
  calc
    w / (b : ℚ) ≤ 2 / (b : ℚ) := div_le_div_of_nonneg_right hw (by linarith)
    _ ≤ 2 / 2048 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hbq

/-- A large prime already known to be 1 modulo 3 meets every residue exclusion
in the periodic recurrence once 19 and 223 uniquely occupy receivers 5 and 7. -/
theorem large_prime_residues {p : ℕ} (hp : p.Prime) (hlarge : 223 < p)
    (hthree : p % 3 = 1)
    (hfive : 5 ∣ p+1 → p = 19) (hseven : 7 ∣ p+1 → p = 223) :
    p % 3 = 1 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0 ∧
      (p+1) % 5 ≠ 0 ∧ (p+1) % 7 ≠ 0 := by
  have small_mod (q : ℕ) (hq : 1 < q) (hqp : q < p) : p % q ≠ 0 := by
    intro hz
    have hd := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  refine ⟨hthree, small_mod 5 (by decide) (by omega),
    small_mod 7 (by decide) (by omega), small_mod 11 (by decide) (by omega),
    small_mod 13 (by decide) (by omega), ?_, ?_⟩
  · intro hz
    have := hfive (Nat.dvd_of_mod_eq_zero hz)
    omega
  · intro hz
    have := hseven (Nat.dvd_of_mod_eq_zero hz)
    omega

end Erdos1052PeriodicMultiplier

/-
Elementary path-weight interfaces for the finite periodic certificate.
These inequalities provide no primality or residue certificate themselves.
Taking the minimum preserves an already established special-weight bound.
-/
namespace Erdos1052PeriodicPaths

 theorem coefficient_step_real {x t A B : ℚ} (hx : 2 ≤ x) (ht : 2 ≤ t)
    (hB0 : 0 ≤ B) (hB2 : B ≤ 2) (hA : 1 + B / t ≤ A) :
    (1 + 1 / x) * (1 + B / (t * x - 2)) ≤ 1 + A / (x - 1) := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have hxm : 0 < x - 1 := by linarith
  have htx : 0 < t * x - 2 := by nlinarith
  have ha : 1 + (1 + B / t) / (x - 1) ≤ 1 + A / (x - 1) := by
    exact add_le_add_right (div_le_div_of_nonneg_right hA hxm.le) 1
  apply le_trans ?_ ha
  apply (le_of_sub_nonneg ?_)
  have he : 1 + (1 + B / t) / (x - 1) -
      (1 + 1 / x) * (1 + B / (t * x - 2)) =
      (t * (t * x - 2) + B * (t - 2 * x)) / (t * x * (x - 1) * (t * x - 2)) := by
    field_simp
    ring
  rw [he]
  apply div_nonneg ?_ (by positivity)
  have h1 := mul_nonneg (show 0 ≤ t - 2 by linarith) htx.le
  have h2 := mul_nonneg (show 0 ≤ t - 2 by linarith) hx0.le
  have h3 := mul_nonneg hB0 (show 0 ≤ t - 2 by linarith)
  have h4 := mul_nonneg (show 0 ≤ 2 - B by linarith) (show 0 ≤ 2 * x - 2 by linarith)
  nlinarith

 theorem coefficient_step {c p k : ℕ} {A B : ℚ} (hc : 2 ≤ c) (hk : 1 ≤ k)
    (hp : p + 1 = 2 ^ k * c) (hB0 : 0 ≤ B) (hB2 : B ≤ 2)
    (hA : 1 + B / (2 : ℚ) ^ k ≤ A) :
    (1 + 1 / (c : ℚ)) * (1 + B / ((p : ℚ) - 1)) ≤
      1 + A / ((c : ℚ) - 1) := by
  have ht : (2 : ℚ) ≤ 2 ^ k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hk
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have he : (p : ℚ) - 1 = 2 ^ k * (c : ℚ) - 2 := by
    have hh := congrArg (Nat.cast : ℕ → ℚ) hp
    push_cast at hh
    linarith
  rw [he]
  exact coefficient_step_real hcq ht hB0 hB2 hA

 theorem min_weight_step {c p cut : ℕ} {r : ℚ} {base periodic : ℕ → ℚ}
    (hr : 0 ≤ r) (hcut : cut ≤ c → cut ≤ p)
    (hbase : r * base p ≤ base c)
    (hperiodic : cut ≤ c → r * periodic p ≤ periodic c) :
    r * (if cut ≤ p then min (base p) (periodic p) else base p) ≤
      (if cut ≤ c then min (base c) (periodic c) else base c) := by
  by_cases hc : cut ≤ c
  · rw [if_pos hc, if_pos (hcut hc)]
    exact le_min ((mul_le_mul_of_nonneg_left (min_le_left _ _) hr).trans hbase)
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) hr).trans (hperiodic hc))
  · rw [if_neg hc]
    split_ifs
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) hr).trans hbase
    · exact hbase

 theorem min_weight_bounds {p cut : ℕ} {base periodic : ℕ → ℚ} {lo hi : ℚ}
    (hbase : lo ≤ base p ∧ base p ≤ hi)
    (hperiodic : cut ≤ p → lo ≤ periodic p ∧ periodic p ≤ hi) :
    lo ≤ (if cut ≤ p then min (base p) (periodic p) else base p) ∧
      (if cut ≤ p then min (base p) (periodic p) else base p) ≤ hi := by
  split_ifs with h
  · exact ⟨le_min hbase.1 (hperiodic h).1, (min_le_left _ _).trans hbase.2⟩
  · exact hbase

end Erdos1052PeriodicPaths

namespace Erdos1052PeriodicPaths

theorem scaled_weight_bounds {s C p : ℕ} (hs : 0 < s) (hC : s ≤ C ∧ C ≤ 2*s)
    (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ 1 + ((C : ℚ) / s) / ((p : ℚ) - 1) ∧
    1 + ((C : ℚ) / s) / ((p : ℚ) - 1) ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hClo : (1 : ℚ) ≤ (C : ℚ) / s := by
    rw [le_div_iff₀ hsQ]
    simpa only [one_mul] using (show (s : ℚ) ≤ C by exact_mod_cast hC.1)
  have hChi : (C : ℚ) / s ≤ 2 := by
    rw [div_le_iff₀ hsQ]
    exact_mod_cast hC.2
  constructor
  · apply add_le_add_right
    apply le_trans (one_div_le_one_div_of_le hp1 (by linarith : (p : ℚ)-1 ≤ p))
    exact div_le_div_of_nonneg_right hClo hp1.le
  · have hi := div_le_div_of_nonneg_right hChi hp1.le
    have he : ((p : ℚ) + 1) / ((p : ℚ) - 1) = 1 + 2 / ((p : ℚ) - 1) := by
      field_simp
      ring
    rw [he]
    linarith

theorem scaled_weight_step {s C D c p b : ℕ} (hs : 0 < s) (hc : 2 ≤ c) (hb : 2 ≤ b)
    (hp : p + 1 = b*c) (hD : D ≤ 2*s) (hstep : b*s+D ≤ b*C) :
    (1 + 1 / (c : ℚ)) * (1 + ((D : ℚ) / s) / ((p : ℚ) - 1)) ≤
      1 + ((C : ℚ) / s) / ((c : ℚ) - 1) := by
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have hbQ : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hcQ : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpQ : (p : ℚ) - 1 = b*(c : ℚ)-2 := by
    have hh := congrArg (Nat.cast : ℕ → ℚ) hp
    push_cast at hh
    linarith
  have hD2 : (D : ℚ)/s ≤ 2 := by
    rw [div_le_iff₀ hsQ]
    exact_mod_cast hD
  have hstepQ : 1 + ((D : ℚ)/s)/(b : ℚ) ≤ (C : ℚ)/s := by
    have hh : (b : ℚ)*s+D ≤ b*(C : ℚ) := by exact_mod_cast hstep
    have hb0 : (0 : ℚ) < b := by linarith
    apply (le_of_sub_nonneg ?_)
    have he : (C : ℚ)/s - (1 + ((D : ℚ)/s)/(b : ℚ)) =
        ((b : ℚ)*C-b*s-D)/(s*b) := by field_simp; ring
    rw [he]
    exact div_nonneg (by linarith) (by positivity)
  rw [hpQ]
  exact coefficient_step_real hcQ hbQ (by positivity) hD2 hstepQ

end Erdos1052PeriodicPaths

/-
The finite period105 Bellman certificate is converted here to actual
least-child prime paths. Unique suppliers of3,5,7 and the kernel floor are
explicit inputs. The recurrence is attributed to @AlfredMelson's notes
229823/229827; only the weakened finite-residue certificate is used.
-/
namespace Erdos1052PeriodicPaths
open PeriodicPrimeCoefficient Erdos1052PeriodicMultiplier

def periodicWeight (p : ℕ) : ℚ :=
  1 + ((coefficient 3 (p % period) : ℚ) / scale) / ((p : ℚ) - 1)

theorem periodicWeight_bounds (p : ℕ) (hp : 2048 ≤ p) :
    1 + 1 / (p : ℚ) ≤ periodicWeight p ∧
      periodicWeight p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  exact scaled_weight_bounds (by decide : 0 < scale)
    (coefficient_bounds _ (Nat.mod_lt _ (by decide))) (by omega)

theorem child_residue {p c b : ℕ} (h : p + 1 = b*c) :
    child (c % period) b = p % period := by
  have he : p + 105 = b*c+104 := by omega
  have hm := congrArg (fun x : ℕ => x % 105) he
  have he' : b*(c % period)+period-1 = b*(c % period)+104 := by dsimp [period]
  rw [child, he']
  simpa [period, Nat.add_mod, Nat.mul_mod] using hm.symm

theorem actual_admissible {p : ℕ} (hp : p.Prime) (hlarge : 2048 ≤ p)
    (hthree : 3 ∣ p+1 → p = 5) (hfive : 5 ∣ p+1 → p = 19)
    (hseven : 7 ∣ p+1 → p = 223) : admissible (p % period) = true := by
  have hn3 : ¬3 ∣ p := by
    intro h
    have hh := (Nat.dvd_prime hp).mp h
    omega
  have hs3 : ¬3 ∣ p+1 := by intro h; have := hthree h; omega
  have hmod : p % 3 = 1 := by omega
  obtain ⟨h3,h5,h7,_h11,_h13,hs5,hs7⟩ := large_prime_residues hp (by omega) hmod hfive hseven
  have e3 : (p % period) % 3 = 1 := by dsimp [period]; omega
  have e5 : (p % period) % 5 ≠ 0 := by dsimp [period]; omega
  have e7 : (p % period) % 7 ≠ 0 := by dsimp [period]; omega
  have es5 : (p % period + 1) % 5 ≠ 0 := by dsimp [period]; omega
  have es7 : (p % period + 1) % 7 ≠ 0 := by dsimp [period]; omega
  simp [admissible, e3, e5, e7, es5, es7]

theorem periodicWeight_step {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ker : ∀ z ∈ N, 6828 ≤ z)
    (T3 : ∀ p ∈ P, 3 ∣ p+1 → p = 5)
    (T5 : ∀ p ∈ P, 5 ∣ p+1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223)
    (hp : p ∈ P) (hc : c ∈ P) (hcut : 2048 ≤ c) (hd : c ∣ p+1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p+1 → c ≤ r) :
    (1 + 1 / (c : ℚ)) * periodicWeight p ≤ periodicWeight c := by
  obtain ⟨b, hb⟩ := hd
  have hfactor : p+1 = b*c := by rw [hb]; ring
  have hpodd : Odd p := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have hcodd : Odd c := (hP c hc).1.odd_of_ne_two (hP c hc).2
  have hb2 := successor_multiplier_two_le hpodd hcodd hfactor
  have hpbig : 2048 ≤ p := by nlinarith
  have boundsP := coefficient_bounds (p % period) (Nat.mod_lt _ (by decide))
  have boundsC := coefficient_bounds (c % period) (Nat.mod_lt _ (by decide))
  have branch := successor_multiplier_dichotomy hpodd hcodd hfactor hcut
    (fun z hz => (by decide : 2048 ≤ 6828).trans (ker z hz)) (fun r hr hr2 hrd => by
      by_cases hN : r ∈ N
      · exact Or.inl hN
      · exact Or.inr (hmin r hr hr2 hN hrd))
  apply scaled_weight_step (by decide : 0 < scale) (by omega : 2 ≤ c) hb2 hfactor boundsP.2
  rcases branch with ⟨k,hk,hk',rfl⟩ | hlarge
  · have hadm := actual_admissible (hP p hp).1 hpbig (T3 p hp) (T5 p hp) (T7 p hp)
    have he := child_residue hfactor
    have step := PeriodicPrimeCoefficient.coefficient_step (c % period) k
      (Nat.mod_lt _ (by decide)) hk hk' (by rw [he]; exact hadm)
    simpa only [he] using step
  · have tail := coefficient_tail (c % period) (Nat.mod_lt _ (by decide))
    have hmul := Nat.mul_le_mul_left (b-2048) boundsC.1
    have he : b = 2048+(b-2048) := by omega
    nlinarith [boundsP.2]

end Erdos1052PeriodicPaths

/-
Actual-leaf-cost interface extracted from @drdedge #43421 master_refined.
The original path decomposition, normalized balance and Mersenne tail are
preserved. Instead of the coarse smooth-fiber callback, this version accepts
an explicit sum of the actual terminal path-weight excesses. It is a bridge,
not a proof of a periodic prime-fiber estimate.
-/
namespace Erdos1052PeriodicPaths
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem master_from_leaf_cost {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hleafCost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (β q - 1) ≤ D)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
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
      exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    let L := (P.filter (fun q => g q ∉ P)).filter
      (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1)
    have hLP' : L ⊆ P := fun q hq => hLP q (Finset.mem_filter.mp hq).1
    have non : ∀ q ∈ L, (0 : ℚ) ≤ β q - 1 := by
      intro q hq
      have hh := (hB q (hLP' hq)).1
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith
    have product := one_sub_sum_mul_prod_le L (fun q => β q - 1) non
    simp only [add_sub_cancel] at product
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, β q :=
      Finset.prod_nonneg fun q hq => (hβpos q (hLP' hq)).le
    have sigma : ∑ q ∈ L, (β q - 1) ≤ D := by
      apply hleafCost L hLP'
      intro q hq
      obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
      have hqP := hP q (hLP q hqL)
      have h2 : 2 ∣ q + 1 := by
        rcases hqP.1.eq_two_or_odd with h | h
        · exact absurd h hqP.2
        · omega
      have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
        have := T3 q (hLP q hqL) h3
        have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
        have := hNb 3 h3N
        omega
      have hq3 : ¬ 3 ∣ q := fun h3 => by
        have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
        apply hne
        subst hq3'
        have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
        have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
          Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
        have hle := Nat.le_of_dvd (by norm_num) hd
        generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
        interval_cases d <;> omega
      exact ⟨by omega, hne, hleaf q hqL⟩
    change (∏ q ∈ L, β q) ≤ 1 / (1 - D)
    rw [le_div_iff₀ (by linarith)]
    have cmp : 1 - D ≤ 1 - ∑ q ∈ L, (β q - 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right cmp hprod0]
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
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
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

end Erdos1052PeriodicPaths

/-
Minimum-splice interface: preserve the established special path weights while
using a stronger periodic weight on primes at least2048. All actual leaf costs
are delegated explicitly; this file contains no finite residue computation.
-/
namespace Erdos1052PeriodicPaths
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem master_with_periodic_cut {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (periodic_step : ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * periodic p ≤ periodic c)
    (hleafCost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (periodic q - 1) ≤ D)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  let γ : ℕ → ℚ := fun p => if 2048 ≤ p then min (β p) (periodic p) else β p
  have gle (p : ℕ) : γ p ≤ β p := by
    dsimp [γ]
    split_ifs
    · exact min_le_left _ _
    · rfl
  have gge (p : ℕ) (hb : 1 ≤ β p) : 1 ≤ γ p := by
    dsimp [γ]
    split_ifs with hp
    · apply le_min hb
      have h := (periodic_bounds p hp).1
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
    · exact hb
  have gb : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    exact min_weight_bounds (hB p hp) (periodic_bounds p)
  have gs : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * γ p ≤ γ c := by
    intro p hp c hc hd hmin
    apply min_weight_step (by positivity) ?_ (h4 p hp c hc hd hmin)
      (fun hcut => periodic_step p hp c hc hcut hd hmin)
    intro hcut
    have hh := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    omega
  have gcost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (γ q - 1) ≤ D := by
    intro L hLP hL
    apply le_trans (Finset.sum_le_sum ?_) (hleafCost L hLP hL)
    intro q hq
    have hq0 : q + 1 ≠ 0 := by omega
    let u := (q + 1) / 2 ^ (q + 1).factorization 2
    have hu0 : u ≠ 0 := (Nat.ordCompl_pos 2 hq0).ne'
    have hu1 : u ≠ 1 := (hL q hq).2.1
    have huodd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hq0
    have hr : u.minFac.Prime := Nat.minFac_prime hu1
    have hd : u.minFac ∣ q + 1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd (q + 1) 2)
    have hr2 : u.minFac ≠ 2 := fun h => huodd (h ▸ Nat.minFac_dvd u)
    have hrN := (hL q hq).2.2 u.minFac hr hr2 hd
    have hge := hNb u.minFac hrN
    have hle := Nat.le_of_dvd (by omega : 0 < q + 1) hd
    have hcut : 2048 ≤ q := by omega
    dsimp [γ]
    rw [if_pos hcut]
    exact sub_le_sub_right (min_le_right _ _) 1
  have g1 : 1 ≤ γ 3 ∧ 1 ≤ γ 7 ∧ 1 ≤ γ 31 ∧ 1 ≤ γ 127 :=
    ⟨gge 3 h1.1, gge 7 h1.2.1, gge 31 h1.2.2.1, gge 127 h1.2.2.2⟩
  have g8 := gge 8191 h8
  have g17 := gge 131071 h17
  have g19 := gge 524287 h19
  have g3n : (0 : ℚ) ≤ γ 3 := by linarith [g1.1]
  have g7n : (0 : ℚ) ≤ γ 7 := by linarith [g1.2.1]
  have g31n : (0 : ℚ) ≤ γ 31 := by linarith [g1.2.2.1]
  have g127n : (0 : ℚ) ≤ γ 127 := by linarith [g1.2.2.2]
  have g8n : (0 : ℚ) ≤ γ 8191 := by linarith
  have g17n : (0 : ℚ) ≤ γ 131071 := by linarith
  have g19n : (0 : ℚ) ≤ γ 524287 := by linarith
  have hden : (0 : ℚ) ≤ 1 / (1 - D) := by positivity
  have gfin : 1048577 / 1048576 * (γ 3 * γ 7 * γ 31 * γ 127) *
      (γ 8191 * γ 131071 * γ 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2 := by
    apply lt_of_le_of_lt ?_ hfin
    gcongr <;> exact gle _
  exact master_from_leaf_cost hP hN hK hKr hNb D hD1 E hm T3 γ gb gs gcost g1 g8 g17 g19 gfin

end Erdos1052PeriodicPaths

/-
The actual-prime periodic interface for the6828 kernel floor and183.8ppm node.
The old special weights from @drdedge43421 and the credited C19 refinement
are spliced with an independently supplied periodic path weight above2048.
No smooth-sum premise is silently strengthened: bounds, path inequality and
actual terminal excess sum for the periodic weight are all explicit inputs.
-/

namespace Erdos1052HighCardinality
open KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

set_option maxHeartbeats 2000000 in
theorem obstruct_periodic_6828 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (ker : ∀ r ∈ N, 6828 ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ 919/5000000)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (periodic_step : ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (periodic q - 1) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (_m3 : 3 ∈ P) (_m5 : 5 ∈ P) (_m7 : 7 ∈ P) (_m19 : 19 ∈ P) (_m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ 6828 := by omega
  have lim : 6828 ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) else
      if p = 7927 then 7928 / 7927 * (1014656 / 1014654) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(6828:ℚ))/(38*(6828:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (1014656 / 1014654))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (1014656 / 1014654)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (1014656 / 1014654) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine Erdos1052PeriodicPaths.master_with_periodic_cut hP hN hK hKr hNb rate rate_lt E hm T3 β hB ?_
    periodic periodic_bounds periodic_step periodic_cost ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*6828-1) (by omega) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 1014655 ≤ p := relaxed7927 (hP p hp).1 hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then hNb r hrN else le_trans (by decide) (hmin r hr hr2 hrN hrd))
      rw [b7927]
      exact step_ge (t := 1014655) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have hge := Erdos1052CardEleven.supplier131071 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · have hh := ker r hrN; omega
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    rw [bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e131071 e127]
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := b131071
    have _m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,_m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end Erdos1052HighCardinality

/-
# Reciprocal mass of the composite smooth parts of terminal primes

The reciprocal sum over a finite set of smooth integers other than one
is bounded by the registered Euler product, with the contribution of
one removed. For a composite integer, removing its least prime factor
leaves another nontrivial smooth integer. The pair determines the original
integer, so the composite contribution is bounded by the product of
these two reciprocal sums. This sharpens the geometric-series charge
in @AlfredMelson's note #229823 and uses the project's smooth_recip lemma.
-/
namespace Erdos1052SmoothParts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

def eulerMass (N : Finset ℕ) : ℚ := (∏ z ∈ N, (z : ℚ)/(z-1))-1

theorem nontrivial_smooth_recip {N U : Finset ℕ} (pr : ∀ z∈N, z.Prime)
    (good : ∀ u∈U, 2≤u ∧ ∀ r : ℕ, r.Prime → r ∣ u → r∈N) :
    (∑ u∈U, 1/(u:ℚ)) ≤ eulerMass N := by
  have h1 : 1∉U := fun h => by have := (good 1 h).1; omega
  have hs := smooth_recip N pr (insert 1 U) (fun u hu => by
    rcases mem_insert.mp hu with rfl|h
    · exact ⟨one_ne_zero,fun r hr d => (hr.not_dvd_one d).elim⟩
    · exact ⟨(by have := (good u h).1; omega),
        (good u h).2⟩)
  rw [sum_insert h1] at hs
  simp only [Nat.cast_one,div_one] at hs
  unfold eulerMass
  linarith only [hs]

theorem composite_smooth_recip {N U : Finset ℕ} (pr : ∀ z∈N, z.Prime)
    (good : ∀ u∈U, 2≤u ∧ ¬u.Prime ∧ ∀ r : ℕ, r.Prime → r ∣ u → r∈N) :
    (∑ u∈U, 1/(u:ℚ)) ≤ (∑ z∈N, 1/(z:ℚ))*eulerMass N := by
  classical
  let peel (u : ℕ) := u/u.minFac
  let Q := U.image peel
  let pair (u : ℕ) := (u.minFac,peel u)
  have rebuild (u : ℕ) : u.minFac*peel u = u := Nat.mul_div_cancel' (Nat.minFac_dvd u)
  have inj : Function.Injective pair := by
    intro u v h
    have e := congrArg (fun t : ℕ×ℕ => t.1*t.2) h
    simpa only [pair,rebuild] using e
  have triv (v : ℕ) (hv : v∈Q) : 2≤v ∧ ∀ r : ℕ, r.Prime → r ∣ v → r∈N := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨hu2,notprime,sm⟩ := good u hu
    have hp := Nat.minFac_prime (by omega : u≠1)
    have factor := rebuild u
    have hn0 : peel u ≠ 0 := by
      intro eq
      rw [eq,mul_zero] at factor
      omega
    have hn1 : peel u ≠ 1 := by
      intro eq
      rw [eq,mul_one] at factor
      exact notprime (factor ▸ hp)
    exact ⟨by omega,fun r hpr dvd => sm r hpr (dvd.trans (show peel u ∣ u from ⟨u.minFac,by simpa only [mul_comm] using factor.symm⟩))⟩
  have pairs : U.image pair ⊆ N ×ˢ Q := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    have h := good u hu
    exact mem_product.mpr ⟨h.2.2 _ (Nat.minFac_prime (by omega : u≠1)) (Nat.minFac_dvd u),
      mem_image_of_mem _ hu⟩
  let f (t : ℕ×ℕ) : ℚ := (1/(t.1:ℚ))*(1/(t.2:ℚ))
  have calc_f (u : ℕ) : f (pair u) = 1/(u:ℚ) := by
    dsimp only [f,pair]
    rw [one_div_mul_one_div,←Nat.cast_mul,rebuild]
  calc
    (∑ u∈U,1/(u:ℚ)) = ∑ t∈U.image pair,f t := by
      rw [sum_image (fun _ _ _ _ h => inj h)]
      exact sum_congr rfl (fun u _ => (calc_f u).symm)
    _ ≤ ∑ t∈N ×ˢ Q,f t := sum_le_sum_of_subset_of_nonneg pairs (fun x _ _ => by dsimp [f]; positivity)
    _ = (∑ z∈N,1/(z:ℚ))*(∑ v∈Q,1/(v:ℚ)) := by
      rw [sum_product, sum_mul]
      apply sum_congr rfl
      intro z _
      exact (mul_sum Q (fun v : ℕ => 1/(v:ℚ)) (1/(z:ℚ))).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (nontrivial_smooth_recip pr triv)
      (sum_nonneg (fun _ _ => by positivity))

end Erdos1052SmoothParts

/-
# Adding prime and composite contributions to the leaf budget

Group actual terminal primes by their odd parts. An independently supplied
estimate for each prime part and for each composite part gives a uniform
bound using the ordinary and composite smooth reciprocal inequalities.
-/
namespace Erdos1052SmoothParts
open Finset

theorem aggregate_parts {N U : Finset ℕ} {a b : ℚ} (f : ℕ → ℚ)
    (pr : ∀ z∈N, z.Prime) (good : ∀ u∈U, 2≤u ∧ ∀ r : ℕ, r.Prime → r∣u → r∈N)
    (ha : 0≤a) (hb : 0≤b)
    (pf : ∀ u∈U, u.Prime → f u ≤ a*(1/(u:ℚ)))
    (cf : ∀ u∈U, ¬u.Prime → f u ≤ b*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ a*eulerMass N + b*(eulerMass N)^2 := by
  classical
  let P := U.filter Nat.Prime
  let C := U.filter (fun u => ¬u.Prime)
  have pn : P⊆N := fun u hu => by
    obtain ⟨inside,prime⟩ := mem_filter.mp hu
    exact (good u inside).2 u prime dvd_rfl
  have posN : 0 ≤ ∑ z∈N,1/(z:ℚ) := sum_nonneg (fun _ _ => by positivity)
  have nr : (∑ z∈N,1/(z:ℚ)) ≤ eulerMass N :=
    nontrivial_smooth_recip pr (fun u hu => ⟨(pr u hu).two_le,fun r hr h => by
      rwa [(Nat.prime_dvd_prime_iff_eq hr (pr u hu)).mp h]⟩)
  have pa : (∑ u∈P,1/(u:ℚ)) ≤ eulerMass N :=
    (sum_le_sum_of_subset_of_nonneg pn (fun _ _ _ => by positivity)).trans nr
  have ca : (∑ u∈C,1/(u:ℚ)) ≤ (eulerMass N)^2 := by
    have h := composite_smooth_recip (N:=N) (U:=C) pr (fun u hu => by
      obtain ⟨inside,notprime⟩ := mem_filter.mp hu
      exact ⟨(good u inside).1,notprime,(good u inside).2⟩)
    exact h.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right nr (posN.trans nr))
  have pbound : (∑ u∈P,f u) ≤ a*eulerMass N := calc
    _ ≤ ∑ u∈P,a*(1/(u:ℚ)) := sum_le_sum (fun u hu => pf u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left pa ha
  have cbound : (∑ u∈C,f u) ≤ b*(eulerMass N)^2 := calc
    _ ≤ ∑ u∈C,b*(1/(u:ℚ)) := sum_le_sum (fun u hu => cf u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left ca hb
  rw [←sum_filter_add_sum_filter_not U Nat.Prime f]
  exact add_le_add pbound cbound

theorem ten_cost {N U : Finset ℕ} (f : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (good : ∀ u∈U, 2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097) (size : 10≤N.card)
    (pf : ∀ u∈U, u.Prime → f u ≤ (313/250)*(6828/6827)*(1/(u:ℚ)))
    (cf : ∀ u∈U, ¬u.Prime → f u ≤ (4/3)*(20484/20480)*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ 919/5000000 := by
  have h := aggregate_parts f pr good (by norm_num) (by norm_num) pf cf
  have eu := KernelRestriction.euler_bound adm fat
  have us : eulerMass N ≤ 4/(2097*13) := by
    apply eu.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have sz : (10:ℚ) ≤ N.card := by exact_mod_cast size
    linarith only [sz]
  have nn : 0 ≤ eulerMass N := by
    simpa using nontrivial_smooth_recip (U:=∅) pr (by simp)
  have sq := pow_le_pow_left₀ nn us 2
  exact h.trans (calc
    _ ≤ (313/250)*(6828/6827)*(4/(2097*13)) + (4/3)*(20484/20480)*(4/(2097*13))^2 :=
      add_le_add (mul_le_mul_of_nonneg_left us (by norm_num)) (mul_le_mul_of_nonneg_left sq (by norm_num))
    _ ≤ _ := by norm_num)

end Erdos1052SmoothParts

/-
# Composite odd-part fibers of the Graham path decomposition

The registered fiber3 bound controls the product at a fixed odd part.
Each path factor is at least one, so the sum of its excesses is bounded
by the excess of the product. This estimate is applied to composite
parts; the periodic prime-part estimate can be supplied independently.
-/
namespace Erdos1052SmoothParts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem excess_sum_le_product (Q : Finset ℕ) (β : ℕ → ℚ)
    (h : ∀ q∈Q,1≤β q) : (∑ q∈Q,(β q-1)) ≤ (∏ q∈Q,β q)-1 := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q Q out ih =>
    have hq := h q (mem_insert_self ..)
    have old (x) (hx : x∈Q) := h x (mem_insert_of_mem hx)
    have bound := ih old
    have acc : (0:ℚ) ≤ ∑ x∈Q,(β x-1) := sum_nonneg (fun x hx => sub_nonneg.mpr (old x hx))
    have mass : 1≤∏ x∈Q,β x := by linarith only [bound,acc]
    have pos := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr mass)
    rw [sum_insert out,prod_insert out]
    linarith only [bound,pos]

theorem composite_fiber {u : ℕ} (lo : 6828≤u) (mod3 : u%3≠0) (Q : Finset ℕ)
    (β : ℕ → ℚ) (bounds : ∀ q∈Q, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (dyadic : ∀ q∈Q, (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) :
    (∑ q∈Q,(β q-1)) ≤ (4/3)*(20484/20480)*(1/(u:ℚ)) := by
  have xs := excess_sum_le_product Q β (fun q h => (bounds q h).1)
  have dom := prod_le_prod (fun q h => (by norm_num : (0:ℚ)≤1).trans (bounds q h).1)
    (fun q h => (bounds q h).2)
  have estimate := fiber3 (by omega : 3≤u) mod3 Q dyadic
  have crude := xw_le (c:=6828) (by decide) lo
  have h : (∑ q∈Q,(β q-1)) ≤ (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) := by
    linarith only [xs,dom,estimate]
  apply h.trans
  norm_num at crude ⊢
  exact crude

end Erdos1052SmoothParts

/- Convert bounds for individual prime odd parts into a budget on the actual terminal primes. -/
namespace Erdos1052SmoothParts
open Finset

def oddPart (q : ℕ) := (q+1)/2^(q+1).factorization 2

theorem leaf_budget {N L : Finset ℕ} (β : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6828≤z)
    (adm : ∀ z∈N,N.card+3≤z) (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097)
    (size : 10≤N.card) (odd : ∀ q∈L,2∣q+1)
    (bounds : ∀ q∈L, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (terminal : ∀ q∈L,(q+1)%3=2 ∧ oddPart q≠1 ∧
      ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N)
    (primeFiber : ∀ z∈N, ∀ Q⊆L, (∀ q∈Q, oddPart q=z) →
      (∑ q∈Q,(β q-1)) ≤ (313/250)*(6828/6827)*(1/(z:ℚ))) :
    (∑ q∈L,(β q-1)) ≤ 919/5000000 := by
  classical
  let U := L.image oddPart
  let Q (u : ℕ) := L.filter (fun q => oddPart q=u)
  let F (u : ℕ) := ∑ q∈Q u,(β q-1)
  have shape (u : ℕ) (hu : u∈U) : 2≤u ∧ ∀ r : ℕ, r.Prime → r∣u → r∈N := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    have nz := Nat.ordCompl_pos 2 (by omega : q+1≠0)
    change 0<oddPart q at nz
    have ne := (terminal q hq).2.1
    refine ⟨by omega,?_⟩
    intro r rp rd
    have oddpart := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)
    exact (terminal q hq).2.2 r rp (fun h => by subst r; exact oddpart rd)
      (rd.trans (Nat.ordCompl_dvd (q+1) 2))
  have prime (u : ℕ) (hu : u∈U) (hp : u.Prime) :
      F u ≤ (313/250)*(6828/6827)*(1/(u:ℚ)) :=
    primeFiber u ((shape u hu).2 u hp dvd_rfl) (Q u) (filter_subset ..)
      (fun q hq => (mem_filter.mp hq).2)
  have comp (u : ℕ) (hu : u∈U) (_ : ¬u.Prime) :
      F u ≤ (4/3)*(20484/20480)*(1/(u:ℚ)) := by
    have hs := shape u hu
    have rmem := hs.2 _ (Nat.minFac_prime (by omega : u≠1)) (Nat.minFac_dvd u)
    have small := Nat.minFac_le (by omega : 0<u)
    have ulo := (floor _ rmem).trans small
    have mod3 : u%3≠0 := fun hz => by
      have x := floor 3 (hs.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero hz))
      omega
    apply composite_fiber ulo mod3 (Q u) β (fun q hq => bounds q (mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hqL,he⟩ := mem_filter.mp hq
    refine ⟨(terminal q hqL).1,(q+1).factorization 2,
      Nat.prime_two.factorization_pos_of_dvd (by omega) (odd q hqL),?_⟩
    rw [←he]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have total := ten_cost F pr shape adm fat size prime comp
  have sumid := sum_fiberwise_of_maps_to (s:=L) (t:=U) (g:=oddPart)
    (fun q hq => mem_image_of_mem _ hq) (fun q => β q-1)
  exact sumid ▸ total

end Erdos1052SmoothParts

/-
# A finite dyadic estimate for terminal primes with fixed odd part

At a fixed z, a terminal prime is determined by its exponent in q+1=2^k z.
Charge the first K exponents individually. The remaining exponents contribute
at most twice the dyadic tail. All constants are rational.
-/
namespace Erdos1052PrimeFibers
open Finset

theorem dyadic_tail (I : Finset ℕ) {K : ℕ} (late : ∀ k∈I,K<k) :
    (∑ k∈I, (1/2:ℚ)^k) ≤ (1/2:ℚ)^K := by
  have sub : I ⊆ Ico (K+1) (I.sup id + 1) := by
    intro i hi
    exact mem_Ico.mpr ⟨late i hi, Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)⟩
  have sum := sum_le_sum_of_subset_of_nonneg (f:=fun k => (1/2:ℚ)^k)
    sub (fun _ _ _ => by positivity)
  exact sum.trans ((geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℚ)≤1/2)
    (by norm_num : (1/2:ℚ)<1)).trans_eq (by rw [pow_succ]; ring))

theorem clip_denominator {q b z L : ℕ} (lb : 2≤L) (hz : L≤z) (hb : 2≤b)
    (eq : q+1=b*z) :
    1/((q:ℚ)-1) ≤ ((L:ℚ)/(L-1))*(1/(z:ℚ))*(1/(b:ℚ)) := by
  have two : 2*L ≤ b*z := Nat.mul_le_mul hb hz
  have qlo : 1<q := by omega
  have qz : (q:ℚ)+1 = (b:ℚ)*z := by exact_mod_cast eq
  have twoq : 2*(L:ℚ) ≤ (b:ℚ)*z := by exact_mod_cast two
  have ql : (1:ℚ)<q := by exact_mod_cast qlo
  have ll : (2:ℚ)≤L := by exact_mod_cast lb
  have zl : (L:ℚ)≤z := by exact_mod_cast hz
  have bl : (2:ℚ)≤b := by exact_mod_cast hb
  have Lpos : 0 < (L:ℚ)-1 := by linarith
  have zpos : 0 < (z:ℚ) := by linarith
  have bpos : 0 < (b:ℚ) := by linarith
  rw [show (L:ℚ)/(L-1)*(1/(z:ℚ))*(1/(b:ℚ)) = (L:ℚ)/(((L:ℚ)-1)*((b:ℚ)*z)) by field_simp]
  rw [div_le_div_iff₀ (by linarith only [ql]) (by positivity)]
  rw [←qz] at twoq ⊢
  nlinarith only [twoq]

theorem weighted_fiber {K L z : ℕ} (lb : 2≤L) (hz : L≤z) (Q : Finset ℕ)
    (k : ℕ → ℕ) (f fee : ℕ → ℚ) (fee0 : ∀ j, 0≤fee j)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (early : ∀ q∈Q, k q≤K → f q ≤ (L:ℚ)/(L-1)*(1/(z:ℚ))*fee (k q))
    (late : ∀ q∈Q, K<k q → f q ≤ 2/((q:ℚ)-1)) :
    (∑ q∈Q,f q) ≤ (L:ℚ)/(L-1)*(1/(z:ℚ))*((∑ j∈Icc 1 K, fee j)+2*(1/2:ℚ)^K) := by
  classical
  let c : ℚ := (L:ℚ)/(L-1)*(1/(z:ℚ))
  have ll : (2:ℚ)≤L := by exact_mod_cast lb
  have Lpos : 0 < (L:ℚ)-1 := by linarith
  have c0 : 0≤c := by dsimp [c]; positivity
  let E := Q.filter (fun q => k q≤K)
  let T := Q.filter (fun q => ¬k q≤K)
  have injQ : Set.InjOn k (Q : Set ℕ) := by
    intro x hx y hy eq
    have lhs := (shape x hx).2
    have rhs := (shape y hy).2
    rw [eq] at lhs
    omega
  have early_sub : E.image k ⊆ Icc 1 K := by
    intro j hj
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨(shape q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  have a : (∑ q∈E,f q) ≤ c*∑ j∈Icc 1 K,fee j := calc
    _ ≤ ∑ q∈E,c*fee (k q) := sum_le_sum (fun q hq => early q (mem_filter.mp hq).1 (mem_filter.mp hq).2)
    _ = c*∑ j∈E.image k,fee j := by
      rw [mul_sum,sum_image (fun x hx y hy eq => injQ (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg early_sub (fun j _ _ => fee0 j)) c0
  have late_bound (q : ℕ) (hq : q∈T) : f q ≤ (c*2)*(1/2:ℚ)^(k q) := by
    obtain ⟨hQ,hk⟩ := mem_filter.mp hq
    obtain ⟨lo,eq⟩ := shape q hQ
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    have clip := mul_le_mul_of_nonneg_left (clip_denominator lb hz hb eq) (by norm_num : (0:ℚ)≤2)
    have bud := late q hQ (by omega)
    rw [Nat.cast_pow,Nat.cast_ofNat] at clip
    dsimp only [c]
    rw [div_pow,one_pow]
    calc
      _ ≤ 2/((q:ℚ)-1) := bud
      _ = 2*(1/((q:ℚ)-1)) := by ring
      _ ≤ _ := clip
      _ = _ := by ring
  have after (j) (hj : j∈T.image k) : K<j := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
    exact Nat.lt_of_not_ge (mem_filter.mp hq).2
  have b : (∑ q∈T,f q) ≤ (c*2)*(1/2:ℚ)^K := calc
    _ ≤ ∑ q∈T,(c*2)*(1/2:ℚ)^(k q) := sum_le_sum late_bound
    _ = (c*2)*∑ j∈T.image k,(1/2:ℚ)^j := by
      rw [mul_sum,sum_image (fun x hx y hy eq => injQ (mem_filter.mp hx).1 (mem_filter.mp hy).1 eq)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (dyadic_tail _ after) (by positivity)
  rw [← sum_filter_add_sum_filter_not Q (fun q => k q≤K) f]
  change (∑ q∈E,f q)+(∑ q∈T,f q) ≤ c*_
  linarith only [a,b]

end Erdos1052PrimeFibers

/- Relate actual prime fibers to the terminal prices in the periodic certificate. -/
namespace Erdos1052PrimeFibers
open Finset PeriodicPrimeCoefficient

theorem child_residue {q b z : ℕ} (h : q+1=b*z) :
    child (z%period) b=q%period := by
  unfold child
  rw [show b*(z%period)+period-1=b*(z%period)+(period-1) by dsimp [period]]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [←Nat.mul_mod, ←Nat.add_mod]
  have eq : b*z+(period-1)=q+period := by dsimp [period]; omega
  rw [eq,Nat.add_mod_right]

theorem ceil_cover (a b : ℕ) (hb : 0<b) : a ≤ ceilDiv a b * b := by
  have rem := Nat.mod_lt (a+b-1) hb
  have eq := Nat.div_add_mod (a+b-1) b
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

theorem ratio_credit {q b z L : ℕ} (lb : 2≤L) (hz : L≤z) (hb : 2≤b)
    (eq : q+1=b*z) {C H f : ℚ} (cn : 0≤C) (cap : f≤C/((q:ℚ)-1)) (cover : C/(b:ℚ)≤H) :
    f≤ (L:ℚ)/(L-1)*(1/(z:ℚ))*H := by
  have ll : (2:ℚ)≤L := by exact_mod_cast lb
  have pos : 0<(L:ℚ)-1 := by linarith
  have den := mul_le_mul_of_nonneg_left (clip_denominator lb hz hb eq) cn
  calc
    _ ≤ C/((q:ℚ)-1) := cap
    _ = C*(1/((q:ℚ)-1)) := by ring
    _ ≤ _ := den
    _ = (L:ℚ)/(L-1)*(1/(z:ℚ))*(C/b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left cover (by positivity)

theorem actual_admissible {q : ℕ} (hp : q.Prime) (lo : 223<q) (mod3 : (q+1)%3=2)
    (five : 5∣q+1 → q=19) (seven : 7∣q+1 → q=223) :
    admissible (q%period)=true := by
  have nondiv (d : ℕ) (hd : 1<d) (hl : d<q) : q%d≠0 := fun h => by
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have h5 := nondiv 5 (by decide) (by omega)
  have h7 := nondiv 7 (by decide) (by omega)
  have p5 : (q+1)%5≠0 := fun h => by have := five (Nat.dvd_of_mod_eq_zero h); omega
  have p7 : (q+1)%7≠0 := fun h => by have := seven (Nat.dvd_of_mod_eq_zero h); omega
  simp only [admissible, period, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  omega

end Erdos1052PrimeFibers

namespace Erdos1052PrimeFibers
open Finset PeriodicPrimeCoefficient

theorem root_credit (r : ℕ) (hr : r<period) (hc : Nat.Coprime r period) :
    (∑ j∈Icc 1 12, ((fee r j:ℕ):ℚ)/scale)+2*(1/2:ℚ)^12 ≤ 313/250 := by
  have bound := root_price_bound r hr hc
  change 250*((∑ j∈Icc 1 12,fee r j)+2048) ≤ 313*4194304 at bound
  have rat : 250*((∑ j∈Icc 1 12,((fee r j:ℕ):ℚ))+2048) ≤ 313*4194304 := by exact_mod_cast bound
  rw [←sum_div]
  unfold scale
  norm_num at rat ⊢
  linarith only [rat]

theorem residue_coprime {z : ℕ} (hp : z.Prime) (hz : 6828≤z) :
    Nat.Coprime (z%period) period := by
  have h : Nat.Coprime z period := hp.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0<period) d
    dsimp [period] at this
    omega)
  change Nat.gcd (z%period) period=1
  rw [←Nat.gcd_rec, Nat.gcd_comm]
  exact h

theorem periodic_prime_fiber {z : ℕ} (hp : z.Prime) (hz : 6828≤z)
    (Q : Finset ℕ) (k : ℕ → ℕ) (β : ℕ → ℚ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (elig : ∀ q∈Q,admissible (q%period)=true)
    (weight : ∀ q∈Q,β q-1≤((coefficient 3 (q%period):ℕ):ℚ)/scale/((q:ℚ)-1))
    (fallback : ∀ q∈Q,β q-1≤2/((q:ℚ)-1)) :
    (∑ q∈Q,(β q-1)) ≤ (313/250)*(6828/6827)*(1/(z:ℚ)) := by
  let r := z%period
  let H (j : ℕ) : ℚ := ((fee r j:ℕ):ℚ)/scale
  have early (q : ℕ) (hq : q∈Q) (_ : k q≤12) :
      β q-1 ≤ (6828:ℚ)/(6828-1)*(1/(z:ℚ))*H (k q) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    have cr : child r (2^(k q))=q%period := child_residue eq
    have ef : fee r (k q)=ceilDiv (coefficient 3 (q%period)) (2^(k q)) := by
      simp only [fee,cr,elig q hq,if_true]
    apply ratio_credit (L:=6828) (by decide) hz hb eq (by positivity) (weight q hq)
    have h := ceil_cover (coefficient 3 (q%period)) (2^(k q)) (by positivity)
    have rat : ((coefficient 3 (q%period):ℕ):ℚ) ≤
        (((ceilDiv (coefficient 3 (q%period)) (2^(k q))):ℕ):ℚ)*((2^(k q):ℕ):ℚ) := by exact_mod_cast h
    dsimp only [H]
    rw [ef]
    have pos : (0:ℚ)<((2^(k q):ℕ):ℚ) := by positivity
    rw [div_le_iff₀ pos]
    dsimp only [scale]
    push_cast
    push_cast at rat
    linarith only [rat]
  have b := weighted_fiber (K:=12) (L:=6828) (by decide) hz Q k (fun q => β q-1) H
    (fun j => by dsimp [H]; positivity) shape early (fun q hq _ => fallback q hq)
  have rc := root_credit r (Nat.mod_lt _ (by decide)) (residue_coprime hp hz)
  change (∑ j∈Icc 1 12,H j)+2*(1/2:ℚ)^12≤313/250 at rc
  have step := mul_le_mul_of_nonneg_left rc (by positivity : 0≤(6828:ℚ)/(6828-1)*(1/(z:ℚ)))
  exact b.trans (step.trans_eq (by ring))

end Erdos1052PrimeFibers

/- Terminal costs for the ten-prime obstruction from the actual kernel and leaf data. -/
namespace Erdos1052SmoothParts
open Finset Erdos1052PeriodicPaths PeriodicPrimeCoefficient

theorem ten_periodic_leaf_budget {N L : Finset ℕ}
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6828≤z) (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097) (size : 10≤N.card)
    (leafPr : ∀ q∈L,q.Prime ∧ q≠2)
    (five : ∀ q∈L,5∣q+1 → q=19) (seven : ∀ q∈L,7∣q+1 → q=223)
    (term : ∀ q∈L,(q+1)%3=2 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
      ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈N) :
    (∑ q∈L,(periodicWeight q-1)) ≤ 919/5000000 := by
  have even (q) (hq : q∈L) : 2∣q+1 := even_iff_two_dvd.mp (((leafPr q hq).1.odd_of_ne_two (leafPr q hq).2).add_one)
  have qlo (q) (hq : q∈L) : 2048≤q := by
    let u := oddPart q
    have ne : u≠1 := (term q hq).2.1
    have rp := Nat.minFac_prime ne
    have not2 := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)
    change ¬2∣u at not2
    have r2 : u.minFac≠2 := fun e => not2 (e ▸ Nat.minFac_dvd u)
    have d : u.minFac∣q+1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd (q+1) 2)
    have l := floor _ ((term q hq).2.2 _ rp r2 d)
    have uple := Nat.le_of_dvd (by omega : 0<q+1) d
    omega
  apply leaf_budget periodicWeight pr floor adm fat size even _ term
  · intro z hz Q hQ he
    apply Erdos1052PrimeFibers.periodic_prime_fiber (pr z hz) (floor z hz) Q (fun q => (q+1).factorization 2)
    · intro q hq
      refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (even q (hQ hq)),?_⟩
      rw [←he q hq]
      exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
    · intro q hq
      have l := qlo q (hQ hq)
      exact Erdos1052PrimeFibers.actual_admissible (leafPr q (hQ hq)).1 (by omega)
        (term q (hQ hq)).1 (five q (hQ hq)) (seven q (hQ hq))
    · intro q _
      dsimp only [periodicWeight]
      linarith
    · intro q hq
      have l := qlo q (hQ hq)
      have h := (periodicWeight_bounds q l).2
      have lo : (2:ℚ)≤q := by exact_mod_cast (show 2≤q by omega)
      have d : (q:ℚ)-1≠0 := by linarith
      have eq : ((q:ℚ)+1)/(q-1)-1=2/(q-1) := by field_simp; ring
      exact (sub_le_sub_right h 1).trans_eq eq
  · intro q hq
    have bounds := periodicWeight_bounds q (qlo q hq)
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans bounds.1,bounds.2⟩

end Erdos1052SmoothParts

/-
The empty-discount estimate of @drdedge #43421 forces 7927 to be simple at
cardinality eight or above. Consequently the cardinality-ten and simple
prime chain results apply before assuming simplicity of 7927. This
narrows the analytic hypothesis in @AlfredMelson #48008 to three sizes
in its single 7927,8191,16381-simple branch.
-/
namespace Erdos1052HighCardinality
open Finset KernelRestriction

theorem simple7927 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (hcard : 8≤S.card) : 7927 ∣ n ∧ ¬7927^2 ∣ n := by
  by_contra absent
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1,hadm1 z hz⟩
  have ker (r : ℕ) (hr : r ∈ S) : 2622 ≤ r := by
    have w := kernel_min_card hNS hadm2 r hr
    clear * - w hcard
    omega
  have lo := necessary (B := ∅) (L := 2622) h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm
    h223 h991 h1783 ha ((by decide : 2≤8).trans hcard) (Or.inl rfl) ker (empty_subset _) (by simp)
  have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
  have endrate : (4:ℚ)/(2097*((S.card:ℚ)+3)) ≤ 4/(2097*11) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have x : (8:ℚ) ≤ S.card := by exact_mod_cast hcard
    linarith only [x]
  have upper := mul_le_mul_of_nonneg_left (eu.trans endrate) (by norm_num : (0:ℚ)≤4/3*(7866/7862))
  clear * - lo upper absent
  simp only [sum_empty,sub_zero,if_neg absent] at lo
  split_ifs at lo <;> norm_num at lo upper <;> linarith only [lo,upper]

theorem thick_card_ten {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    : S.card ≤ 10 := by
  by_cases ge : 8 ≤ S.card
  · exact card_le_ten h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha (simple7927 h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha ge)
  · exact (Nat.le_of_lt (Nat.lt_of_not_ge ge)).trans (by decide : 8≤10)
end Erdos1052HighCardinality

/-
Physical cardinality-ten adapter for the exact H1 context in @AlfredMelson's
merged #48008. The normalized support construction and supplier facts use
registered setup7/facts; the kernel floor and fat estimates use @drdedge's
#43421. The local 7927 simplicity argument is the reviewed GeneralThickBranch
argument. The periodic path inequality and terminal budget remain explicit
callbacks. This file alone does not exclude cardinality ten unconditionally.
-/

namespace Erdos1052HighCardinality
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem card_ten_impossible_of_periodic {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 10)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (periodic_step : ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ z ∈ S, 6828 ≤ z) →
      (∀ p ∈ P, 3 ∣ p+1 → p = 5) →
      (∀ p ∈ P, 5 ∣ p+1 → p = 19) →
      (∀ p ∈ P, 7 ∣ p+1 → p = 223) →
      ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → c ≤ r) →
      (1 + 1/(c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost :
      (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z) →
      (∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card)) ≤ 2101/2097 →
      10 ≤ S.card →
      ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ L, 5 ∣ q+1 → q = 19) →
      (∀ q ∈ L, 7 ∣ q+1 → q = 223) →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ 919/5000000) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have ker (z : ℕ) (hz : z ∈ S) : 6828 ≤ z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - hcard floor
    omega
  have simple := simple7927 h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha (by clear * - hcard; omega)
  have m7927 : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp
      223 m223 hd (by norm_num)
  have cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ (919:ℚ)/5000000 := by
    intro L hLP hterm
    exact periodic_cost hNS hadm2 (by rw [hcard]) L
      (fun q hq => hP q (hLP hq))
      (fun q hq => T5 q (hLP hq)) (fun q hq => T7 q (hLP hq)) hterm
  exact obstruct_periodic_6828 hP hNS hK hKr hKK1 hNb ker raw
    (919/5000000) (by norm_num) le_rfl periodic periodic_bounds
    (periodic_step P hP ker T3 T5 T7) cost E
    ((by decide : 20 ≤ 48).trans ha) T3 T5 hs m3 m5 m7 m19 m31
    m223 m991 m1783 m7927 ((hmem _).mp m7927).2.2.2 n607

end Erdos1052HighCardinality

namespace Erdos1052HighCardinality
open Finset KernelRestriction Erdos1052PeriodicPaths Erdos1052SmoothParts

/-- Under the analytic physical hypotheses in #48008 H1, at most nine odd
primes have exponent at least two. -/
theorem thick_card_nine {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) : S.card ≤ 9 := by
  have atMost := thick_card_ten h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha
  by_contra excess
  have ten : S.card = 10 := by clear * - atMost excess; omega
  apply card_ten_impossible_of_periodic h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha ten periodicWeight periodicWeight_bounds
  · intro P hP ker T3 T5 T7 p hp c hc cut dv least
    exact periodicWeight_step hP ker T3 T5 T7 hp hc cut dv least
  · intro hN fat size L hL T5 T7 terminals
    have lo (z) (hz : z∈S) : 6828≤z := by
      have bound := kernel_min_card hN fat z hz
      clear * - bound ten
      omega
    exact ten_periodic_leaf_budget (fun z hz => (hN z hz).1) lo (fun z hz => (hN z hz).2.2)
      fat size hL T5 T7 terminals

end Erdos1052HighCardinality

/-
The simple prime suppliers for 3 and 5 force a kernel prime in the lower-cost
residue class modulo 3. This uses the normalized balance facts and the
prime-factor lemma from the registered reduction.
-/
namespace Erdos1052KernelResidues
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

theorem reserved_root {m K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2) (hK : ∀ r : ℕ,r.Prime → r∣K → r∈N)
    (eq : (2 ^ m + 1) * K' * (∏ p ∈ P, (p + 1)) = 2 ^ (m + 1) * K * (∏ p ∈ P, p))
    (mpos : 0 < m) (n3 : 3 ∉ N) (n5 : 5 ∉ N) (p5 : 5 ∈ P) (p19 : 19 ∈ P) :
    ∃ z∈N,z∣2^m+1 ∧ z%3=2 := by
  obtain ⟨_,top,unique,disjoint,_,_,_,_⟩ := facts hP hK eq
  have no3 (d : 3∣2^m+1) : False := disjoint 3 (by decide) (by decide) n3 d 5 p5 (by decide)
  have no5 (d : 5∣2^m+1) : False := disjoint 5 (by decide) (by decide) n5 d 19 p19 (by decide)
  have pow_even (k : ℕ) : 2^(2*k)%3=1 := by rw [pow_mul,Nat.pow_mod]; norm_num
  have meven : m%2=0 := by
    by_contra odd
    have h := Odd.nat_add_dvd_pow_add_pow 2 1 (Nat.odd_iff.mpr (by omega : m%2=1))
    apply no3
    simpa using h
  have eqm : m=2*(m/2) := by omega
  have v : (2^m+1)%3=2 := by
    rw [Nat.add_mod]
    nth_rw 1 [eqm]
    rw [pow_even]
  obtain ⟨z,prime,d,rem⟩ := exists_prime_mod3 _ v
  refine ⟨z,?_,d,rem⟩
  by_contra out
  have ne2 : z≠2 := by
    rintro rfl
    have := (Nat.dvd_add_right (dvd_pow_self 2 (by omega : m≠0))).mp d
    omega
  have inP := top z prime ne2 out d
  have dz : 3∣z+1 := by omega
  have e := unique 3 (by decide) (by decide) n3 z inP 5 p5 dz (by decide)
  exact no5 (e ▸ d)

theorem fewer_high_roots {N : Finset ℕ} (existsLow : ∃ z∈N,z%3=2) :
    (N.filter (fun z => z%3=1)).card < N.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩
  rintro eq
  obtain ⟨z,hz,rem⟩ := existsLow
  have h : z∈N.filter (fun t => t%3=1) := by rw [eq]; exact hz
  have := (mem_filter.mp h).2
  omega

end Erdos1052KernelResidues

/-
# The cardinality-eight bound in the analytic branch of Erdős 1052

The hypotheses are the physical assumptions of @AlfredMelson's registered
#48008 H1. The proof rules out nine repeated odd primes. It uses the
cardinality-nine proof and the reserved-root lemma published together at
addd55f6de5457bec8bd0ed63a8ffc74c1b5b5fe. It leaves the case of eight.

The path recurrence is adapted from @AlfredMelson's desk notes #229823,
#229827 and #229841. The path decomposition and the small-Mersenne refinements
use work by @sanchan (#24494) and @drdedge (#43421). Here the exceptional
classes are checked by division by primes up to 499. The finite calculation,
its interpretation on actual prime paths and the terminal-cost budget are
included below.
-/

/-
Small dyadic-composite supplier refinements for the cardinality-nine branch.
The odd-factor split and earlier supplier bounds are credited to @sanchan's
C11/C19 work and @drdedge43421. Finite candidates follow the same mechanism
as @AlfredMelson's written coefficient certificate; no new primality oracle
or huge-prime certification is used here.
-/
namespace Erdos1052CardNine

private theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)

private theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by rintro rfl; omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩

theorem supplier_floor {p c L R K : ℕ} (hc4 : 4 ≤ c) (hc : Nat.Coprime 2 c)
    (hp : p.Prime) (hd : c ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → L ≤ r)
    (hmixed : R < 2*c*L) (hpower : R ≤ 2*c*2^K-1)
    (hbad : ∀ e : ℕ, e<K → ¬(2*c*2^e-1).Prime) : R ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    have bound := Nat.le_of_dvd (by decide : 0<2+1) hd
    omega
  obtain ⟨e,m,hmo,hj⟩ := split_odd hp hp2 hc hd
  have he0 : 1 ≤ 2^e := Nat.one_le_two_pow
  by_cases hm1 : m=1
  · subst m
    rw [mul_one] at hj
    have he : e<K := by
      by_contra hn
      have pp := Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_right (by decide : 0<2) (show K≤e by omega))
      omega
    have peq : p=2*c*2^e-1 := by omega
    exact hbad e he (peq ▸ hp)
  · obtain ⟨r,k,hr,hr2,rfl,hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p+1 := ⟨2*c*2^e*k,by rw [hj];ring⟩
    have small := hgap r hr hr2 hrp
    have h1 : L ≤ 2^e*(r*k) := small.trans
      ((Nat.le_mul_of_pos_right r hk).trans (Nat.le_mul_of_pos_left _ he0))
    have bound := Nat.mul_le_mul_left (2*c) h1
    rw [←hj] at bound
    omega

theorem supplier7927 {p : ℕ} (hp : p.Prime) (hd : 7927 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 6302 ≤ r) : 99911907 ≤ p := by
  apply supplier_floor (c:=7927) (L:=6302) (K:=13) (by decide) (by decide) hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 83 ∣ 15853) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 31707) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 63415) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 126831) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 253663) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 507327) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1014655) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2029311) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 1367 ∣ 4058623) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8117247) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 16234495) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 32468991) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 64937983) (by decide) (by decide)

theorem supplier16381 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 6302 ≤ r) : 33548287 ≤ p := by
  apply supplier_floor (c:=16381) (L:=6302) (K:=10) (by decide) (by decide) hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 181 ∣ 32761) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 65523) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 131047) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 262095) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 524191) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048383) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 233 ∣ 2096767) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4193535) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 8387071) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 16774143) (by decide) (by decide)

theorem supplier228223 {p : ℕ} (hp : p.Prime) (hd : 228223 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 6302 ≤ r) : 29212543 ≤ p := by
  apply supplier_floor (c:=228223) (L:=6302) (K:=6) (by decide) (by decide) hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 456445) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 912891) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 1825783) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3651567) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 7303135) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14606271) (by decide) (by decide)

theorem supplier1783_split {p : ℕ} (hp : p.Prime) (hd : 1783 ∣ p+1)
    (hsq : ¬1783*1783 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 1783 ≤ r) :
    p=228223 ∨ 456445≤p := by
  by_cases large : 456445≤p
  · exact Or.inr large
  apply Or.inl
  have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16.T1783w hp hd hsq hgap
  have hp2 : p≠2 := by intro h;subst p;norm_num at hd
  obtain ⟨e,m,hmo,hj⟩ := split_odd hp hp2 (by decide) hd
  have he0 : 1≤2^e := Nat.one_le_two_pow
  by_cases hm1 : m=1
  · subst m
    rw [mul_one] at hj
    have ehigh : e<7 := by
      by_contra hn
      have pp := Nat.pow_le_pow_right (by decide : 0<2) (show 7≤e by omega)
      norm_num at pp
      omega
    interval_cases e <;> norm_num at hj <;> omega
  · obtain ⟨r,k,hr,hr2,rfl,hk⟩ := odd_prime_factor hmo hm1
    have hrp : r∣p+1 := ⟨2*1783*2^e*k,by rw [hj];ring⟩
    have lr := hgap r hr hr2 hrp
    have ne : r≠1783 := by
      intro heq
      subst r
      exact hsq ⟨2*2^e*k,by rw [hj];ring⟩
    have h1 : 1784≤2^e*(r*k) := (show 1784≤r by omega).trans
      ((Nat.le_mul_of_pos_right r hk).trans (Nat.le_mul_of_pos_left _ he0))
    generalize 2^e*(r*k)=t at hj h1
    omega

end Erdos1052CardNine

/-
Cardinality-nine endpoint variant. Reuses the checked periodic min-splice
interface and @drdedge43421 weights, with three short supplier refinements:
7927,16381, and a second step above1783 through228223. These are small
subsets of the path-refinement mechanism in @AlfredMelson's written certificate.
Kernel floor6302 and costcap191ppm remain explicit assumptions.
-/

namespace Erdos1052HighCardinality
open KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

set_option maxHeartbeats 2000000 in
theorem obstruct_periodic_card9 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (ker : ∀ r ∈ N, 6302 ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ 191/1000000)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (periodic_step : ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (periodic q - 1) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (_m3 : 3 ∈ P) (_m5 : 5 ∈ P) (_m7 : 7 ∈ P) (_m19 : 19 ∈ P) (_m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (_h7927N : 7927 ∉ N)
    (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ 6302 := by omega
  have lim : 6302 ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) else
      if p = 1783 then 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) else
      if p = 228223 then 228224 / 228223 * (29212544 / 29212542) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (99911908 / 99911906))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (99911908 / 99911906)) else
      if p = 7927 then 7928 / 7927 * (99911908 / 99911906) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else 1) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(6302:ℚ))/(38*(6302:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) := by rw [hβ]; norm_num
  have b228223 : β 228223 = 228224 / 228223 * (29212544 / 29212542) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (99911908 / 99911906))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (99911908 / 99911906)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (99911908 / 99911906) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 228223 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e228223, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e228223 : p = 228223
    · subst e228223; rw [b228223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine Erdos1052PeriodicPaths.master_with_periodic_cut hP hN hK hKr hNb rate rate_lt E hm T3 β hB ?_
    periodic periodic_bounds periodic_step periodic_cost ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*6302-1) (by omega) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have branch := Erdos1052CardNine.supplier1783_split (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rcases branch with rfl | hge
      · rw [b1783,b228223]; norm_num
      · rw [b1783]
        exact step_ge (t:=456445) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e228223 : c = 228223
    · subst e228223
      have hge := Erdos1052CardNine.supplier228223 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b228223]
      exact step_ge (t:=29212543) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge := Erdos1052CardNine.supplier7927 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b7927]
      exact step_ge (t:=99911907) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge := Erdos1052CardNine.supplier16381 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (t:=33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have hge := Erdos1052CardEleven.supplier131071 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · have hh := ker r hrN; omega
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    rw [bd c e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e127]
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := b131071
    have _m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,_m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end Erdos1052HighCardinality

/- The periodic path bound requires only the 2048 kernel floor. -/
namespace Erdos1052PeriodicPaths
open PeriodicPrimeCoefficient Erdos1052PeriodicMultiplier

theorem periodicWeight_step_2048 {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ker : ∀ z ∈ N, 2048 ≤ z)
    (T3 : ∀ p ∈ P, 3 ∣ p+1 → p = 5)
    (T5 : ∀ p ∈ P, 5 ∣ p+1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223)
    (hp : p ∈ P) (hc : c ∈ P) (hcut : 2048 ≤ c) (hd : c ∣ p+1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p+1 → c ≤ r) :
    (1 + 1 / (c : ℚ)) * periodicWeight p ≤ periodicWeight c := by
  obtain ⟨b, hb⟩ := hd
  have hfactor : p+1 = b*c := by rw [hb]; ring
  have hpodd : Odd p := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have hcodd : Odd c := (hP c hc).1.odd_of_ne_two (hP c hc).2
  have hb2 := successor_multiplier_two_le hpodd hcodd hfactor
  have hpbig : 2048 ≤ p := by nlinarith
  have boundsP := coefficient_bounds (p % period) (Nat.mod_lt _ (by decide))
  have boundsC := coefficient_bounds (c % period) (Nat.mod_lt _ (by decide))
  have branch := successor_multiplier_dichotomy hpodd hcodd hfactor hcut
    ker (fun r hr hr2 hrd => by
      by_cases hN : r ∈ N
      · exact Or.inl hN
      · exact Or.inr (hmin r hr hr2 hN hrd))
  apply scaled_weight_step (by decide : 0 < scale) (by omega : 2 ≤ c) hb2 hfactor boundsP.2
  rcases branch with ⟨k,hk,hk',rfl⟩ | hlarge
  · have hadm := actual_admissible (hP p hp).1 hpbig (T3 p hp) (T5 p hp) (T7 p hp)
    have he := child_residue hfactor
    have step := PeriodicPrimeCoefficient.coefficient_step (c % period) k
      (Nat.mod_lt _ (by decide)) hk hk' (by rw [he]; exact hadm)
    simpa only [he] using step
  · have tail := coefficient_tail (c % period) (Nat.mod_lt _ (by decide))
    have hmul := Nat.mul_le_mul_left (b-2048) boundsC.1
    have he : b = 2048+(b-2048) := by omega
    nlinarith [boundsP.2]

end Erdos1052PeriodicPaths

/-
The local ActualLeafBudget grouping is retained, with floor6302 and a single
marked prime part6841. The special prime-fiber estimate is an explicit input;
no existence of a6841 fiber is assumed. The composite fiber proof reuses the
registered fiber3/xw_le estimates, following the original CompositeFiber file.
-/
namespace Erdos1052SmoothParts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem composite_fiber_6302 {u : ℕ} (lo : 6302≤u) (mod3 : u%3≠0) (Q : Finset ℕ)
    (β : ℕ → ℚ) (bounds : ∀ q∈Q, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (dyadic : ∀ q∈Q, (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) :
    (∑ q∈Q,(β q-1)) ≤ (4/3)*(18906/18902)*(1/(u:ℚ)) := by
  have xs := excess_sum_le_product Q β (fun q h => (bounds q h).1)
  have dom := prod_le_prod (fun q h => (by norm_num : (0:ℚ)≤1).trans (bounds q h).1)
    (fun q h => (bounds q h).2)
  have estimate := fiber3 (by omega : 3≤u) mod3 Q dyadic
  have crude := xw_le (c:=6302) (by decide) lo
  have h : (∑ q∈Q,(β q-1)) ≤ (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) := by
    linarith only [xs,dom,estimate]
  apply h.trans
  norm_num at crude ⊢
  exact crude


end Erdos1052SmoothParts

/-
An affine prime-fiber budget for nine repeated primes. The Euler and composite
reciprocal estimates reuse @drdedge's registered #43421 and the reviewed
PartsBudget/AffineLeafBudget grouping. The affine fiber estimate is an explicit
input, motivated by @AlfredMelson's path recurrence. A kernel prime of residue
two bounds the number of residue-one surcharges by eight; it need not itself
occur as the odd part of a terminal leaf.
-/
namespace Erdos1052SmoothParts
open Finset

theorem aggregate_parts_affine {N U : Finset ℕ} {a b c : ℚ} (f : ℕ → ℚ)
    (pr : ∀ p∈N,p.Prime)
    (good : ∀ u∈U,2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (pf : ∀ u∈U,u.Prime → f u≤a*(1/(u:ℚ))+(if u%3=1 then b else 0))
    (cf : ∀ u∈U,¬u.Prime → f u≤c*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ a*eulerMass N+b*(N.filter (fun u => u%3=1)).card+
      c*(eulerMass N)^2 := by
  classical
  let P := U.filter Nat.Prime
  let C := U.filter (fun u => ¬u.Prime)
  let g (u : ℕ) : ℚ := a*(1/(u:ℚ))+(if u%3=1 then b else 0)
  have pn : P⊆N := fun u hu => by
    obtain ⟨inside,prime⟩ := mem_filter.mp hu
    exact (good u inside).2 u prime dvd_rfl
  have nr : (∑ p∈N,1/(p:ℚ)) ≤ eulerMass N :=
    nontrivial_smooth_recip pr (fun p hp => ⟨(pr p hp).two_le,fun r hr hd => by
      rwa [(Nat.prime_dvd_prime_iff_eq hr (pr p hp)).mp hd]⟩)
  have nn : 0≤∑ p∈N,1/(p:ℚ) := sum_nonneg (fun _ _ => by positivity)
  have sumg : (∑ u∈N,g u) = a*(∑ u∈N,1/(u:ℚ))+
      b*(N.filter (fun u => u%3=1)).card := by
    simp only [g, sum_add_distrib, ←mul_sum, ←sum_filter]
    simp [mul_comm]
  have pb : (∑ u∈P,f u) ≤ a*eulerMass N+b*(N.filter (fun u => u%3=1)).card := calc
    _ ≤ ∑ u∈P,g u := sum_le_sum (fun u hu => pf u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    _ ≤ ∑ u∈N,g u := sum_le_sum_of_subset_of_nonneg pn (fun u _ _ => by
      dsimp [g]; split_ifs <;> positivity)
    _ ≤ _ := by rw [sumg]; exact add_le_add (mul_le_mul_of_nonneg_left nr ha) le_rfl
  have ca : (∑ u∈C,1/(u:ℚ)) ≤ (eulerMass N)^2 := by
    have bound := composite_smooth_recip (N:=N) (U:=C) pr (fun u hu => by
      obtain ⟨inside,notprime⟩ := mem_filter.mp hu
      exact ⟨(good u inside).1,notprime,(good u inside).2⟩)
    exact bound.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right nr (nn.trans nr))
  have cb : (∑ u∈C,f u) ≤ c*(eulerMass N)^2 := calc
    _ ≤ ∑ u∈C,c*(1/(u:ℚ)) :=
      sum_le_sum (fun u hu => cf u (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left ca hc
  rw [←sum_filter_add_sum_filter_not U Nat.Prime f]
  exact add_le_add pb cb

theorem residue_one_card_le_eight {N : Finset ℕ} (size : N.card=9)
    (marked : ∃ z∈N,z%3=2) : (N.filter (fun z => z%3=1)).card≤8 := by
  classical
  obtain ⟨z,hz,hm⟩ := marked
  have notmem : z∉N.filter (fun z => z%3=1) := by simp [hm]
  have sub : N.filter (fun z => z%3=1) ⊆ N.erase z := by
    intro u hu
    exact mem_erase.mpr ⟨fun he => notmem (he ▸ hu), (mem_filter.mp hu).1⟩
  have lt := card_le_card sub
  rw [card_erase_of_mem hz] at lt
  omega

theorem nine_affine_cost {N U : Finset ℕ} (f : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime)
    (good : ∀ u∈U,2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097)
    (size : N.card=9) (marked : ∃ z∈N,z%3=2)
    (pf : ∀ u∈U,u.Prime →
      f u≤(6302/6301)*((113/100)/(u:ℚ)+(if u%3=1 then 1/750000 else 0)))
    (cf : ∀ u∈U,¬u.Prime → f u≤(4/3)*(18906/18902)*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ 191/1000000 := by
  have pf' (u) (hu : u∈U) (hp : u.Prime) :
      f u≤((6302/6301)*(113/100))*(1/(u:ℚ))+
        (if u%3=1 then (6302/6301)*(1/750000) else 0) := by
    convert pf u hu hp using 1; split_ifs <;> ring
  have bound := aggregate_parts_affine f pr good
    (by norm_num) (by norm_num) (by norm_num) pf' cf
  have eu := KernelRestriction.euler_bound adm fat
  have us : eulerMass N≤4/(2097*12) := by
    apply eu.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    rw [size]
    norm_num
  have nn : 0≤eulerMass N := by
    simpa using nontrivial_smooth_recip (U:=∅) pr (by simp)
  have sq := pow_le_pow_left₀ nn us 2
  have count : ((N.filter (fun z => z%3=1)).card:ℚ)≤8 := by
    exact_mod_cast residue_one_card_le_eight size marked
  apply bound.trans
  calc
    _ ≤ ((6302/6301)*(113/100))*(4/(2097*12))+
        ((6302/6301)*(1/750000))*8+(4/3)*(18906/18902)*(4/(2097*12))^2 :=
      add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left us (by norm_num))
          (mul_le_mul_of_nonneg_left count (by norm_num)))
        (mul_le_mul_of_nonneg_left sq (by norm_num))
    _ ≤ _ := by norm_num

theorem nine_affine_leaf_budget {N L : Finset ℕ} (β : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6302≤z)
    (adm : ∀ z∈N,N.card+3≤z) (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097)
    (size : N.card=9) (marked : ∃ z∈N,z%3=2) (odd : ∀ q∈L,2∣q+1)
    (bounds : ∀ q∈L, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (terminal : ∀ q∈L,(q+1)%3=2 ∧ oddPart q≠1 ∧
      ∀ r : ℕ, r.Prime → r≠2 → r∣q+1 → r∈N)
    (primeFiber : ∀ z∈N, ∀ Q⊆L, (∀ q∈Q, oddPart q=z) →
      (∑ q∈Q,(β q-1)) ≤
        (6302/6301)*((113/100)/(z:ℚ)+(if z%3=1 then 1/750000 else 0))) :
    (∑ q∈L,(β q-1)) ≤ 191/1000000 := by
  classical
  let U := L.image oddPart
  let Q (u : ℕ) := L.filter (fun q => oddPart q=u)
  let F (u : ℕ) := ∑ q∈Q u,(β q-1)
  have shape (u : ℕ) (hu : u∈U) : 2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    have nz := Nat.ordCompl_pos 2 (by omega : q+1≠0)
    change 0<oddPart q at nz
    have ne := (terminal q hq).2.1
    refine ⟨by omega,?_⟩
    intro r rp rd
    have oddpart := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)
    exact (terminal q hq).2.2 r rp (fun h => by subst r; exact oddpart rd)
      (rd.trans (Nat.ordCompl_dvd (q+1) 2))
  have prime (u : ℕ) (hu : u∈U) (hp : u.Prime) :
      F u ≤ (6302/6301)*((113/100)/(u:ℚ)+(if u%3=1 then 1/750000 else 0)) :=
    primeFiber u ((shape u hu).2 u hp dvd_rfl) (Q u) (filter_subset ..)
      (fun q hq => (mem_filter.mp hq).2)
  have comp (u : ℕ) (hu : u∈U) (_ : ¬u.Prime) :
      F u ≤ (4/3)*(18906/18902)*(1/(u:ℚ)) := by
    have hs := shape u hu
    have rmem := hs.2 _ (Nat.minFac_prime (by omega : u≠1)) (Nat.minFac_dvd u)
    have small := Nat.minFac_le (by omega : 0<u)
    have ulo := (floor _ rmem).trans small
    have mod3 : u%3≠0 := fun hz => by
      have x := floor 3 (hs.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero hz))
      omega
    apply composite_fiber_6302 ulo mod3 (Q u) β (fun q hq => bounds q (mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hqL,he⟩ := mem_filter.mp hq
    refine ⟨(terminal q hqL).1,(q+1).factorization 2,
      Nat.prime_two.factorization_pos_of_dvd (by omega) (odd q hqL),?_⟩
    rw [←he]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have total := nine_affine_cost F pr shape adm fat size marked prime comp
  have sumid := sum_fiberwise_of_maps_to (s:=L) (t:=U) (g:=oddPart)
    (fun q hq => mem_image_of_mem _ hq) (fun q => β q-1)
  exact sumid ▸ total

end Erdos1052SmoothParts

/-
Trial-division refinement of the coefficient recurrence credited to
@AlfredMelson, desk notes 229823/229827. This module is finite arithmetic only;
the interpretation on actual prime paths is supplied separately.
-/

namespace TrialPrimeCoefficient

abbrev scale : ℕ := PeriodicPrimeCoefficient.scale

def trialDivisors : List ℕ :=
  [5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,
   101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,
   191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,
   281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,
   389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,
   491,499]

def eligible (q : ℕ) : Bool := trialDivisors.all (fun d => q % d != 0)

def admissible (q : ℕ) : Bool :=
  q % 3 == 1 && (q + 1) % 5 != 0 && (q + 1) % 7 != 0 && eligible q

def child (r b : ℕ) : ℕ := b * r - 1

def coefficient : ℕ → ℕ → ℕ
  | 0, _ => 2 * scale
  | d + 1, r => scale + PeriodicPrimeCoefficient.parentDenominators.foldl (fun best b =>
      if admissible (child r b) then
        max best (PeriodicPrimeCoefficient.ceilDiv (coefficient d (child r b)) b)
      else best) (2 * scale / 2048)

def fee (r j : ℕ) : ℕ :=
  if admissible (child r (2 ^ j)) then
    PeriodicPrimeCoefficient.ceilDiv (coefficient 4 (child r (2 ^ j))) (2 ^ j)
  else 0

def rootPrice (r : ℕ) : ℕ := (∑ j ∈ Finset.Icc 1 12, fee r j) + 2 * scale / 4096

end TrialPrimeCoefficient

namespace PeriodicPrimeCoefficient

abbrev low_residue_certificate : ∀ r : Fin 105,
    Nat.Coprime r.val period → r.val ≠ 16 → r.val ≠ 31 → r.val ≠ 61 →
    100 * ((∑ j ∈ Finset.Icc 1 12, fee r.val j) + 2 * scale / 4096) ≤ 113 * scale := by
  decide +kernel

theorem low_residue_price (r : ℕ) (hr : r < period) (hc : Nat.Coprime r period)
    (h16 : r ≠ 16) (h31 : r ≠ 31) (h61 : r ≠ 61) :
    100 * ((∑ j ∈ Finset.Icc 1 12, fee r j) + 2 * scale / 4096) ≤ 113 * scale :=
  low_residue_certificate ⟨r, hr⟩ hc h16 h31 h61

end PeriodicPrimeCoefficient

/- Finite trial-division arithmetic for the three exceptional period105 classes.
The recurrence is attributed in TrialCoefficient.lean. No assertion here interprets
it on unitary perfect numbers or certifies the prime-path semantic bridge. -/
namespace TrialPrimeCoefficient

def offset (r : Fin 3) : ℕ := ![16,31,61] r

def PageBound (j : ℕ) : Prop := ∀ i : Fin 20, ∀ r : Fin 3,
  let z := 105 * (60 + 20 * j + i.val) + offset r
  z < 91500 → z % 2 = 1 → eligible z = true →
  750000 * rootPrice z ≤ scale * (847500 + z)

abbrev page0 : PageBound 0 := by unfold PageBound; decide +kernel
abbrev page1 : PageBound 1 := by unfold PageBound; decide +kernel
abbrev page2 : PageBound 2 := by unfold PageBound; decide +kernel
abbrev page3 : PageBound 3 := by unfold PageBound; decide +kernel
abbrev page4 : PageBound 4 := by unfold PageBound; decide +kernel
abbrev page5 : PageBound 5 := by unfold PageBound; decide +kernel
abbrev page6 : PageBound 6 := by unfold PageBound; decide +kernel
abbrev page7 : PageBound 7 := by unfold PageBound; decide +kernel
abbrev page8 : PageBound 8 := by unfold PageBound; decide +kernel
abbrev page9 : PageBound 9 := by unfold PageBound; decide +kernel
abbrev page10 : PageBound 10 := by unfold PageBound; decide +kernel
abbrev page11 : PageBound 11 := by unfold PageBound; decide +kernel
abbrev page12 : PageBound 12 := by unfold PageBound; decide +kernel
abbrev page13 : PageBound 13 := by unfold PageBound; decide +kernel
abbrev page14 : PageBound 14 := by unfold PageBound; decide +kernel
abbrev page15 : PageBound 15 := by unfold PageBound; decide +kernel
abbrev page16 : PageBound 16 := by unfold PageBound; decide +kernel
abbrev page17 : PageBound 17 := by unfold PageBound; decide +kernel
abbrev page18 : PageBound 18 := by unfold PageBound; decide +kernel
abbrev page19 : PageBound 19 := by unfold PageBound; decide +kernel
abbrev page20 : PageBound 20 := by unfold PageBound; decide +kernel
abbrev page21 : PageBound 21 := by unfold PageBound; decide +kernel
abbrev page22 : PageBound 22 := by unfold PageBound; decide +kernel
abbrev page23 : PageBound 23 := by unfold PageBound; decide +kernel
abbrev page24 : PageBound 24 := by unfold PageBound; decide +kernel
abbrev page25 : PageBound 25 := by unfold PageBound; decide +kernel
abbrev page26 : PageBound 26 := by unfold PageBound; decide +kernel
abbrev page27 : PageBound 27 := by unfold PageBound; decide +kernel
abbrev page28 : PageBound 28 := by unfold PageBound; decide +kernel
abbrev page29 : PageBound 29 := by unfold PageBound; decide +kernel
abbrev page30 : PageBound 30 := by unfold PageBound; decide +kernel
abbrev page31 : PageBound 31 := by unfold PageBound; decide +kernel
abbrev page32 : PageBound 32 := by unfold PageBound; decide +kernel
abbrev page33 : PageBound 33 := by unfold PageBound; decide +kernel
abbrev page34 : PageBound 34 := by unfold PageBound; decide +kernel
abbrev page35 : PageBound 35 := by unfold PageBound; decide +kernel
abbrev page36 : PageBound 36 := by unfold PageBound; decide +kernel
abbrev page37 : PageBound 37 := by unfold PageBound; decide +kernel
abbrev page38 : PageBound 38 := by unfold PageBound; decide +kernel
abbrev page39 : PageBound 39 := by unfold PageBound; decide +kernel
abbrev page40 : PageBound 40 := by unfold PageBound; decide +kernel

theorem page_certificate (j : Fin 41) : PageBound j.val := by
  fin_cases j
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6
  · exact page7
  · exact page8
  · exact page9
  · exact page10
  · exact page11
  · exact page12
  · exact page13
  · exact page14
  · exact page15
  · exact page16
  · exact page17
  · exact page18
  · exact page19
  · exact page20
  · exact page21
  · exact page22
  · exact page23
  · exact page24
  · exact page25
  · exact page26
  · exact page27
  · exact page28
  · exact page29
  · exact page30
  · exact page31
  · exact page32
  · exact page33
  · exact page34
  · exact page35
  · exact page36
  · exact page37
  · exact page38
  · exact page39
  · exact page40

theorem finite_affine_of_mod (pages : ∀ j : Fin 41, PageBound j.val)
    (z : ℕ) (r : Fin 3) (hmin : 6302 ≤ z) (hmax : z < 91500)
    (hodd : Odd z) (he : eligible z = true) (hm : z % 105 = offset r) :
    750000 * rootPrice z ≤ scale * (847500 + z) := by
  have hj : (z / 105 - 60) / 20 < 41 := by omega
  have hi : (z / 105 - 60) % 20 < 20 := Nat.mod_lt _ (by decide)
  have hz : 105 * (60 + 20 * ((z / 105 - 60) / 20) +
      (z / 105 - 60) % 20) + offset r = z := by omega
  have hp := pages ⟨(z / 105 - 60) / 20, hj⟩ ⟨(z / 105 - 60) % 20, hi⟩ r
  have ho : z % 2 = 1 := Nat.odd_iff.mp hodd
  simpa only [hz] using hp (by simpa only [hz] using hmax)
    (by simpa only [hz] using ho) (by simpa only [hz] using he)

theorem finite_affine (z : ℕ) (hmin : 6302 ≤ z) (hmax : z < 91500)
    (hodd : Odd z) (he : eligible z = true)
    (hm : z % 105 = 16 ∨ z % 105 = 31 ∨ z % 105 = 61) :
    750000 * rootPrice z ≤ scale * (847500 + z) := by
  rcases hm with h | h | h
  · exact finite_affine_of_mod page_certificate z 0 hmin hmax hodd he (by simpa [offset] using h)
  · exact finite_affine_of_mod page_certificate z 1 hmin hmax hodd he (by simpa [offset] using h)
  · exact finite_affine_of_mod page_certificate z 2 hmin hmax hodd he (by simpa [offset] using h)

theorem card9_numeric :
    (6302 / 6301 : ℚ) * ((113 / 100) * (4 / (2097 * 12)) + 8 / 750000 +
      (4 / 3) * (4 / (2097 * 12)) ^ 2 / (1 - 4 / (2097 * 12))) < 191 / 1000000 := by
  norm_num

end TrialPrimeCoefficient

/- Arithmetic soundness of the trial-division path recurrence at arbitrary roots. -/
namespace Erdos1052TrialPaths
open TrialPrimeCoefficient
open PeriodicPrimeCoefficient (parentDenominators ceilDiv)

private def foldCost (xs : List ℕ) (f : ℕ → ℕ) (a : ℕ) :=
  xs.foldl (fun v b => max v (f b)) a

private theorem acc_le (xs : List ℕ) (f : ℕ → ℕ) (a : ℕ) : a≤foldCost xs f a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left ..).trans (ih (max a (f x)))

private theorem mem_le {xs : List ℕ} (f : ℕ → ℕ) (a b : ℕ) (mem : b∈xs) : f b≤foldCost xs f a := by
  induction xs generalizing a with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact (le_max_right ..).trans (acc_le xs f (max a (f b)))
    · exact ih (max a (f x)) m

private theorem fold_upper {xs : List ℕ} {f : ℕ → ℕ} {a t : ℕ} (base : a≤t)
    (cap : ∀ b∈xs,f b≤t) : foldCost xs f a≤t := by
  induction xs generalizing a with
  | nil => exact base
  | cons x xs ih =>
    exact ih (max_le base (cap x List.mem_cons_self))
      (fun b hb => cap b (List.mem_cons_of_mem x hb))

private theorem fold_mono (xs : List ℕ) (f g : ℕ → ℕ) {a b : ℕ} (ab : a≤b)
    (dom : ∀ t,f t≤g t) : foldCost xs f a≤foldCost xs g b := by
  induction xs generalizing a b with
  | nil => exact ab
  | cons x xs ih => exact ih (max_le_max ab (dom x))

private def cost (d r b : ℕ) := if admissible (child r b) then ceilDiv (coefficient d (child r b)) b else 0

private theorem recurrence (d r : ℕ) :
    coefficient (d+1) r = scale+foldCost parentDenominators (cost d r) (2*scale/2048) := by
  unfold coefficient foldCost cost
  congr 2
  funext a b
  split_ifs <;> simp

private theorem round_cap {u b : ℕ} (hu : u≤2*scale) (hb : 2≤b) : ceilDiv u b ≤ scale := by
  have bound := Nat.mul_le_mul_left scale hb
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
  have pos : 0<scale := by decide
  nlinarith only [bound,hu, Nat.sub_le (u+b) 1, show u+b-1 < u+b by omega]

theorem trial_coeff_bounds (d r : ℕ) : scale≤coefficient d r ∧ coefficient d r≤2*scale := by
  induction d generalizing r with
  | zero => exact ⟨(by decide : scale ≤ 2*scale), le_rfl⟩
  | succ d ih =>
    rw [recurrence]
    refine ⟨by omega,?_⟩
    have bound : foldCost parentDenominators (cost d r) (2*scale/2048) ≤ scale := by
      apply fold_upper (by decide)
      intro b hb
      have min : ∀ b∈parentDenominators,2≤b := by decide
      unfold cost
      split_ifs
      · exact round_cap (ih _).2 (min b hb)
      · exact Nat.zero_le _
    omega

theorem trial_coeff_decreases (d r : ℕ) : coefficient (d+1) r≤coefficient d r := by
  induction d generalizing r with
  | zero => exact (trial_coeff_bounds 1 r).2
  | succ d ih =>
    rw [recurrence (d+1),recurrence d]
    apply Nat.add_le_add_left
    apply fold_mono _ _ _ le_rfl
    intro b
    unfold cost
    split_ifs
    · unfold ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (ih _) _) _)
    · exact le_rfl

theorem trial_bellman {p c b : ℕ} (eq : p+1=b*c) (elig : admissible p=true)
    (branch : b∈parentDenominators ∨ 2048≤b) :
    b*scale+coefficient 4 p≤b*coefficient 4 c := by
  rw [show coefficient 4 c=scale+foldCost parentDenominators (cost 3 c) (2*scale/2048) from recurrence 3 c,Nat.mul_add]
  apply Nat.add_le_add_left
  rcases branch with inside | big
  · have same : child c b=p := by unfold child; omega
    have m := mem_le (cost 3 c) (2*scale/2048) b inside
    simp only [cost,same,elig,if_true] at m
    have min : ∀ b∈parentDenominators,2≤b := by decide
    have den := min b inside
    have up := Erdos1052PrimeFibers.ceil_cover (coefficient 3 p) b (by omega)
    rw [Nat.mul_comm] at up
    exact (trial_coeff_decreases 3 p).trans (up.trans (Nat.mul_le_mul_left b m))
  · have low := acc_le parentDenominators (cost 3 c) (2*scale/2048)
    have t := Nat.mul_le_mul big low
    exact (trial_coeff_bounds 4 p).2.trans ((by decide : 2*scale≤2048*(2*scale/2048)).trans t)

end Erdos1052TrialPaths

/- The trial-divisor test and coefficient recurrence bound actual least-child paths. -/
namespace Erdos1052TrialPaths
open TrialPrimeCoefficient Erdos1052PeriodicMultiplier Erdos1052PeriodicPaths

theorem eligible_of_prime {p : ℕ} (hp : p.Prime) (lo : 499 < p) : eligible p = true := by
  have divisorBounds : ∀ d∈trialDivisors, 1<d ∧ d≤499 := by decide
  apply List.all_eq_true.mpr
  intro d hd
  have size := divisorBounds d hd
  apply bne_iff_ne.mpr
  intro zero
  have h := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero zero)
  omega

theorem admitted_of_leaf {p : ℕ} (hp : p.Prime) (lo : 2048 ≤ p) (mod3 : (p+1)%3=2)
    (five : 5 ∣ p+1 → p=19) (seven : 7 ∣ p+1 → p=223) : admissible p = true := by
  have mod : p%3=1 := by omega
  have m5 : (p+1)%5≠0 := fun h => by have := five (Nat.dvd_of_mod_eq_zero h); omega
  have m7 : (p+1)%7≠0 := fun h => by have := seven (Nat.dvd_of_mod_eq_zero h); omega
  simp [admissible, mod, m5, m7, eligible_of_prime hp (by omega)]

def trialWeight (p : ℕ) : ℚ := 1+((coefficient 4 p : ℚ)/scale)/((p:ℚ)-1)
def pathWeight (p : ℕ) : ℚ := min (periodicWeight p) (trialWeight p)

theorem pathWeight_bounds (p : ℕ) (hp : 2048 ≤ p) :
    1+1/(p:ℚ) ≤ pathWeight p ∧ pathWeight p ≤ ((p:ℚ)+1)/(p-1) := by
  have t : 1+1/(p:ℚ) ≤ trialWeight p ∧ trialWeight p ≤ ((p:ℚ)+1)/(p-1) :=
    scaled_weight_bounds (by decide : 0<scale) (trial_coeff_bounds 4 p) (by omega)
  exact ⟨le_min (periodicWeight_bounds p hp).1 t.1, (min_le_left ..).trans (periodicWeight_bounds p hp).2⟩

theorem pathWeight_step {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p≠2) (ker : ∀ z ∈ N,2048≤z)
    (T3 : ∀ p ∈ P,3∣p+1 → p=5) (T5 : ∀ p ∈ P,5∣p+1 → p=19)
    (T7 : ∀ p ∈ P,7∣p+1 → p=223) (hp : p∈P) (hc : c∈P)
    (cut : 2048≤c) (dv : c∣p+1)
    (least : ∀ r : ℕ,r.Prime → r≠2 → r∉N → r∣p+1 → c≤r) :
    (1+1/(c:ℚ))*pathWeight p ≤ pathWeight c := by
  obtain ⟨b,he⟩ := dv
  have eq : p+1=b*c := by rw [he]; ring
  have old := periodicWeight_step_2048 hP ker T3 T5 T7 hp hc cut (show c∣p+1 from ⟨b,he⟩) least
  have po := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have co := (hP c hc).1.odd_of_ne_two (hP c hc).2
  have hb := successor_multiplier_two_le po co eq
  have dy := successor_multiplier_dichotomy po co eq cut ker (fun r pr ne d => by
    by_cases h : r∈N
    · exact Or.inl h
    · exact Or.inr (least r pr ne h d))
  have high : 2048≤p := by nlinarith
  have not0 : p%3≠0 := fun h => by
    have := (Nat.dvd_prime (hP p hp).1).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have no : ¬3∣p+1 := fun h => by have := T3 p hp h; omega
  have adm := admitted_of_leaf (hP p hp).1 high (by omega) (T5 p hp) (T7 p hp)
  have br : b∈PeriodicPrimeCoefficient.parentDenominators ∨ 2048≤b := by
    rcases dy with ⟨k,lo,hi,rfl⟩|big
    · left
      interval_cases k <;> decide
    · exact Or.inr big
  have trial : (1+1/(c:ℚ))*trialWeight p ≤ trialWeight c :=
    scaled_weight_step (by decide : 0<scale) (by omega : 2≤c) hb eq (trial_coeff_bounds 4 p).2
      (trial_bellman eq adm br)
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)).trans old
  · exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans trial

end Erdos1052TrialPaths

/- A fixed odd part can be charged against either of two integral price tables. -/
namespace Erdos1052TrialPaths
open Finset Erdos1052PrimeFibers Erdos1052PeriodicPaths
open PeriodicPrimeCoefficient (scale)

theorem priced_fiber {z : ℕ} (hz : 6302≤z) (Q : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ℚ)
    (C price : ℕ → ℕ) (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (wt : ∀ q∈Q,f q≤((C q:ℕ):ℚ)/scale/((q:ℚ)-1))
    (cover : ∀ q∈Q,k q≤12 → C q≤price (k q)*2^(k q))
    (tail : ∀ q∈Q,f q≤2/((q:ℚ)-1)) :
    (∑ q∈Q,f q) ≤ (6302/6301:ℚ)*(1/(z:ℚ))*
      (((((∑ j∈Icc 1 12,price j)+2*scale/4096):ℕ):ℚ)/scale) := by
  let H (j : ℕ) : ℚ := ((price j:ℕ):ℚ)/scale
  have early (q) (hq : q∈Q) (short : k q≤12) :
      f q≤(6302:ℚ)/(6302-1)*(1/(z:ℚ))*H (k q) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    apply ratio_credit (L:=6302) (by decide) hz hb eq (by positivity) (wt q hq)
    have rat : ((C q:ℕ):ℚ) ≤ ((price (k q):ℕ):ℚ)*((2^(k q):ℕ):ℚ) := by exact_mod_cast cover q hq short
    have pos : (0:ℚ)<((2^(k q):ℕ):ℚ) := by positivity
    rw [div_le_iff₀ pos]
    dsimp only [H,scale]
    linarith only [rat]
  have total := weighted_fiber (L:=6302) (K:=12) (by decide) hz Q k f H
    (fun j => by dsimp [H]; positivity) shape early (fun q hq _ => tail q hq)
  apply total.trans_eq
  change _*((∑ j∈Icc 1 12,((price j:ℕ):ℚ)/scale)+_) = _
  rw [←sum_div]
  change _ = _*(((((∑ j∈Icc 1 12,price j)+2048):ℕ):ℚ)/4194304)
  push_cast
  unfold scale
  ring

theorem old_fiber {z : ℕ} (hz : 6302≤z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (eligible : ∀ q∈Q,PeriodicPrimeCoefficient.admissible (q%105)=true)
    (tail : ∀ q∈Q,pathWeight q-1≤2/((q:ℚ)-1)) :
    (∑ q∈Q,(pathWeight q-1)) ≤ (6302/6301:ℚ)*(1/(z:ℚ))*
      (((((∑ j∈Icc 1 12,PeriodicPrimeCoefficient.fee (z%105) j)+2*scale/4096):ℕ):ℚ)/scale) := by
  apply priced_fiber hz Q k (fun q => pathWeight q-1)
    (fun q => PeriodicPrimeCoefficient.coefficient 3 (q%105)) _ shape _ _ tail
  · intro q hq
    have m := sub_le_sub_right (min_le_left (periodicWeight q) (trialWeight q)) 1
    apply m.trans_eq
    change (1+_)-1 = ((PeriodicPrimeCoefficient.coefficient 3 (q%PeriodicPrimeCoefficient.period):ℕ):ℚ)/scale/((q:ℚ)-1)
    ring
  · intro q hq _
    have eq := Erdos1052PrimeFibers.child_residue (shape q hq).2
    change PeriodicPrimeCoefficient.child (z%105) (2^k q)=q%105 at eq
    simp only [PeriodicPrimeCoefficient.fee,eq,eligible q hq,if_true]
    exact ceil_cover _ _ (by positivity)

theorem trial_fiber {z : ℕ} (hz : 6302≤z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (eligible : ∀ q∈Q,TrialPrimeCoefficient.admissible q=true)
    (tail : ∀ q∈Q,pathWeight q-1≤2/((q:ℚ)-1)) :
    (∑ q∈Q,(pathWeight q-1)) ≤ (6302/6301:ℚ)*(1/(z:ℚ))*
      ((TrialPrimeCoefficient.rootPrice z:ℚ)/scale) := by
  apply priced_fiber hz Q k (fun q => pathWeight q-1) (TrialPrimeCoefficient.coefficient 4)
    (TrialPrimeCoefficient.fee z) shape _ _ tail
  · intro q hq
    have m := sub_le_sub_right (min_le_right (periodicWeight q) (trialWeight q)) 1
    apply m.trans_eq
    unfold trialWeight
    ring
  · intro q hq _
    have eq := (shape q hq).2
    have hd : TrialPrimeCoefficient.child z (2^k q)=q := by unfold TrialPrimeCoefficient.child; omega
    simp only [TrialPrimeCoefficient.fee,hd,eligible q hq,if_true]
    exact ceil_cover _ _ (by positivity)

end Erdos1052TrialPaths

/- Convert the three finite exceptional residue classes into an actual prime-fiber bound. -/
namespace Erdos1052TrialPaths
open Finset
open PeriodicPrimeCoefficient (scale)
open Erdos1052PrimeFibers

theorem affine_prime_fiber {z : ℕ} (pr : z.Prime) (hz : 6302≤z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (oldAdm : ∀ q∈Q,PeriodicPrimeCoefficient.admissible (q%105)=true)
    (newAdm : ∀ q∈Q,TrialPrimeCoefficient.admissible q=true)
    (finite : z<91500 → (z%105=16 ∨ z%105=31 ∨ z%105=61) →
      750000*TrialPrimeCoefficient.rootPrice z ≤ scale*(847500+z)) :
    (∑ q∈Q,(pathWeight q-1)) ≤
      (6302/6301)*((113/100)/(z:ℚ)+(if z%3=1 then 1/750000 else 0)) := by
  have zpos : (0:ℚ)<z := by exact_mod_cast (show 0<z by omega)
  have tail (q) (hq : q∈Q) : pathWeight q-1≤2/((q:ℚ)-1) := by
    obtain ⟨hk,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have lz := Nat.mul_le_mul hb hz
    have qlo : 2048≤q := by omega
    have hq' : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    have d : (q:ℚ)-1≠0 := by linarith
    apply (sub_le_sub_right (pathWeight_bounds q qlo).2 1).trans_eq
    field_simp
    ring
  let A : ℕ := (∑ j∈Icc 1 12,PeriodicPrimeCoefficient.fee (z%105) j)+2*scale/4096
  let surcharge : ℚ := if z%3=1 then 1/750000 else 0
  have nn : 0 ≤ surcharge := by dsimp [surcharge]; split <;> norm_num
  have reduce (a : ℕ)
      (h : (∑ q∈Q,(pathWeight q-1)) ≤ (6302/6301:ℚ)*(1/z)*(a/scale))
      (price : (a:ℚ)/scale≤113/100+(z:ℚ)*surcharge) :
      (∑ q∈Q,(pathWeight q-1)) ≤ (6302/6301)*((113/100)/(z:ℚ)+surcharge) := by
    apply h.trans
    apply (mul_le_mul_of_nonneg_left price (by positivity)).trans_eq
    field_simp
  have primeCo : Nat.Coprime z 105 := pr.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0<105) d
    omega)
  have co : Nat.Coprime (z%105) 105 := by
    change Nat.gcd (z%105) 105=1
    rw [←Nat.gcd_rec,Nat.gcd_comm]
    exact primeCo
  have rlo := Nat.mod_lt z (by decide : 0<105)
  have base := old_fiber hz Q k shape oldAdm tail
  by_cases bad : z%105=16 ∨ z%105=31 ∨ z%105=61
  · have mod : z%3=1 := by omega
    have sur : surcharge=1/750000 := if_pos mod
    by_cases small : z<91500
    · apply reduce (TrialPrimeCoefficient.rootPrice z) (trial_fiber hz Q k shape newAdm tail)
      rw [sur]
      have h := finite small bad
      have r : 750000*((TrialPrimeCoefficient.rootPrice z:ℕ):ℚ) ≤
          (4194304:ℚ)*(847500+(z:ℚ)) := by exact_mod_cast h
      unfold scale
      norm_num
      linarith only [r]
    · apply reduce A base
      rw [sur]
      have h := PeriodicPrimeCoefficient.root_price_bound (z%105) rlo co
      change 250*A≤313*4194304 at h
      have r : (250:ℚ)*A≤313*4194304 := by exact_mod_cast h
      have zz : (91500:ℚ)≤z := by exact_mod_cast (show 91500≤z by omega)
      unfold scale
      norm_num
      linarith only [r,zz]
  · apply reduce A base
    push Not at bad
    have h := PeriodicPrimeCoefficient.low_residue_price (z%105) rlo co bad.1 bad.2.1 bad.2.2
    change 100*A≤113*4194304 at h
    have r : (100:ℚ)*A≤113*4194304 := by exact_mod_cast h
    have non : 0≤(z:ℚ)*surcharge := mul_nonneg zpos.le nn
    unfold scale
    norm_num
    linarith only [r,non]

end Erdos1052TrialPaths

/- The actual terminal path weights for a kernel of nine primes satisfy the 191 ppm bound. -/
namespace Erdos1052SmoothParts
open Finset Erdos1052PeriodicPaths Erdos1052TrialPaths PeriodicPrimeCoefficient

theorem nine_trial_leaf_budget {N L : Finset ℕ}
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,6302≤z) (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097) (size : N.card=9)
    (marked : ∃ z∈N,z%3=2)
    (leafPr : ∀ q∈L,q.Prime ∧ q≠2)
    (five : ∀ q∈L,5∣q+1 → q=19) (seven : ∀ q∈L,7∣q+1 → q=223)
    (term : ∀ q∈L,(q+1)%3=2 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
      ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈N) :
    (∑ q∈L,(pathWeight q-1)) ≤ 191/1000000 := by
  have even (q) (hq : q∈L) : 2∣q+1 := even_iff_two_dvd.mp
    (((leafPr q hq).1.odd_of_ne_two (leafPr q hq).2).add_one)
  have qlo (q) (hq : q∈L) : 2048≤q := by
    let u := oddPart q
    have ne : u≠1 := (term q hq).2.1
    have rp := Nat.minFac_prime ne
    have not2 := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)
    change ¬2∣u at not2
    have r2 : u.minFac≠2 := fun e => not2 (e ▸ Nat.minFac_dvd u)
    have d : u.minFac∣q+1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd (q+1) 2)
    have l := floor _ ((term q hq).2.2 _ rp r2 d)
    have uple := Nat.le_of_dvd (by omega : 0<q+1) d
    omega
  have eligible (q) (hq : q∈L) : admissible (q%period)=true := by
    have l := qlo q hq
    exact Erdos1052PrimeFibers.actual_admissible (leafPr q hq).1 (by omega)
      (term q hq).1 (five q hq) (seven q hq)
  have shape {Q : Finset ℕ} (hQ : Q⊆L) {z : ℕ} (he : ∀ q∈Q,oddPart q=z)
      (q) (hq : q∈Q) : 1≤(q+1).factorization 2 ∧ q+1=2^((q+1).factorization 2)*z := by
    refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (even q (hQ hq)),?_⟩
    rw [←he q hq]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have basic (q) (hq : q∈L) : 1 ≤ pathWeight q ∧ pathWeight q ≤ ((q:ℚ)+1)/(q-1) := by
    have h := pathWeight_bounds q (qlo q hq)
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans h.1,h.2⟩
  apply nine_affine_leaf_budget pathWeight pr floor adm fat size marked even basic term
  intro z hz Q hQ fixed
  have hshape := shape hQ fixed
  apply affine_prime_fiber (pr z hz) (floor z hz) Q (fun q => (q+1).factorization 2) hshape
  · exact fun q hq => eligible q (hQ hq)
  · intro q hq
    have hL := hQ hq
    exact admitted_of_leaf (leafPr q hL).1 (qlo q hL) (term q hL).1 (five q hL) (seven q hL)
  · intro small bad
    have zlo := floor z hz
    have pz := pr z hz
    exact TrialPrimeCoefficient.finite_affine z zlo small (pz.odd_of_ne_two (by omega))
      (eligible_of_prime pz (by omega)) bad

end Erdos1052SmoothParts

/-
Physical cardinality-nine adapter for the exact H1 context in @AlfredMelson's
merged #48008. The normalized support construction and supplier facts use
registered setup7/facts; the kernel floor and fat estimates use @drdedge's
#43421. The local 7927 simplicity argument is the reviewed GeneralThickBranch
argument. The periodic path inequality and terminal budget remain explicit
callbacks. The theorem takes explicit path and terminal-sum bounds.
-/

namespace Erdos1052HighCardinality
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem nine_impossible_of_periodic {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 9)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (periodic_step : ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ z ∈ S, 6302 ≤ z) →
      (∀ p ∈ P, 3 ∣ p+1 → p = 5) →
      (∀ p ∈ P, 5 ∣ p+1 → p = 19) →
      (∀ p ∈ P, 7 ∣ p+1 → p = 223) →
      ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → c ≤ r) →
      (1 + 1/(c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost :
      (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z) →
      (∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card)) ≤ 2101/2097 →
      9 ≤ S.card →
      (∃ z∈S,z%3=2) →
      ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ L, 5 ∣ q+1 → q = 19) →
      (∀ q ∈ L, 7 ∣ q+1 → q = 223) →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ 191/1000000) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) := hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have ker (z : ℕ) (hz : z ∈ S) : 6302 ≤ z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - hcard floor
    omega
  have simple : 7927 ∣ n ∧ ¬7927^2 ∣ n := by
    by_contra absent
    have low : ∀ z ∈ S, 2622 ≤ z := fun z hz =>
      (by decide : 2622 ≤ 6302).trans (ker z hz)
    have lo := necessary (B := ∅) (L := 2622) h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm
      h223 h991 h1783 ha (by rw [hcard]; decide) (Or.inl rfl) low (empty_subset _) (by simp)
    have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
    have eu' : (∏ z ∈ S, (z:ℚ)/(z-1))-1 ≤ 4/(2097*12) := by
      norm_num [hcard] at eu ⊢
      exact eu
    have upper := mul_le_mul_of_nonneg_left eu'
      (by norm_num : (0:ℚ)≤4/3*(7866/7862))
    clear * - lo upper absent
    simp only [sum_empty,sub_zero,if_neg absent] at lo
    split_ifs at lo <;> norm_num at lo upper <;> linarith only [lo,upper]
  have m7927 : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp
      223 m223 hd (by norm_num)
  have lowRoot : ∃ z∈S,z%3=2 := by
    obtain ⟨z,hz,_,rem⟩ := Erdos1052KernelResidues.reserved_root hP hK E
      ((by decide : 0<48).trans_le ha) (big_notMem hNb (by decide)) (big_notMem hNb (by decide)) m5 m19
    exact ⟨z,hz,rem⟩
  have cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ (191:ℚ)/1000000 := by
    intro L hLP hterm
    exact periodic_cost hNS hadm2 (by rw [hcard]) lowRoot L
      (fun q hq => hP q (hLP hq))
      (fun q hq => T5 q (hLP hq)) (fun q hq => T7 q (hLP hq)) hterm
  exact obstruct_periodic_card9 hP hNS hK hKr hKK1 hNb ker raw
    (191/1000000) (by norm_num) le_rfl periodic periodic_bounds
    (periodic_step P hP ker T3 T5 T7) cost E
    ((by decide : 20 ≤ 48).trans ha) T3 T5 hs m3 m5 m7 m19 m31
    m223 m991 m1783 m7927 ((hmem _).mp m7927).2.2.2 n607

end Erdos1052HighCardinality

namespace Erdos1052HighCardinality
open Finset KernelRestriction Erdos1052SmoothParts Erdos1052TrialPaths

/-- The physical hypotheses in the analytic child of #48008 imply at most eight
odd primes occur to exponent at least two. -/
theorem thick_card_eight {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n)  : S.card ≤ 8 := by
  have prev := thick_card_nine h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha
  by_contra excess
  have nine : S.card = 9 := by clear * - prev excess; omega
  apply nine_impossible_of_periodic h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha nine pathWeight pathWeight_bounds
  · intro P hP ker T3 T5 T7 p hp c hc cut d least
    exact pathWeight_step hP (fun z hz => (by decide : 2048≤6302).trans (ker z hz))
      T3 T5 T7 hp hc cut d least
  · intro hN fat _ reserved L hL T5 T7 terminals
    have lo (z) (hz : z∈S) : 6302≤z := by
      have bound := kernel_min_card hN fat z hz
      clear * - bound nine
      omega
    exact nine_trial_leaf_budget (fun z hz => (hN z hz).1) lo (fun z hz => (hN z hz).2.2)
      fat nine reserved hL T5 T7 terminals

end Erdos1052HighCardinality

/- The analytic child of #48008 is equivalent to excluding precisely eight kernel primes. -/
namespace Erdos1052HighCardinality

theorem h1_iff_eight_only : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.H1 ↔ (
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n → S.card = 8 → False) := by
  constructor
  · intro h n hn S hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm eight
    have upper := h n hn S hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm (by rw [eight]; decide)
    clear * - upper eight
    omega
  · intro h n hn S hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm _
    have upper := thick_card_eight hn hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm
    by_contra bad
    have eight : S.card = 8 := by clear * - upper bad; omega
    exact h n hn S hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm eight

end Erdos1052HighCardinality

/-
Sharper endpoint factors using the actual binary exponent and Euler budget.
The product-contraction argument reuses the registered `prod_one_add_mul_le`
behind @sanchan's kernel bounds and @drdedge's cardinal Euler estimate (#43421).
It is a quantitative specialization of that existing mechanism.
-/
namespace Erdos1052SharpFactors
open Finset Erdos1052SmoothParts
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem kernel_factor_from_euler {N Z : Finset ℕ} {L : ℕ} {M : ℚ}
    (incl : Z⊆N) (hL : 2≤L) (floor : ∀ z∈N,L≤z)
    (budget : eulerMass N≤M) :
    (∏ z∈Z,(1+1/(z:ℚ)^2)) ≤ 1+M/(L:ℚ) := by
  have Lpos : (0:ℚ)<L := by exact_mod_cast (show 0<L by omega)
  have first : (∏ z∈Z,(1+1/(z:ℚ)^2)) ≤
      ∏ z∈N,(1+(1/(L:ℚ))*(1/(z:ℚ))) := by
    apply le_trans (prod_le_prod (fun z _ => by positivity) (fun z hz => ?_))
      (prod_le_prod_of_subset_of_one_le incl (fun z _ => by positivity)
        (fun z _ _ => le_add_of_nonneg_right (by positivity)))
    have zz : (L:ℚ)≤z := by exact_mod_cast floor z (incl hz)
    have small := one_div_le_one_div_of_le Lpos zz
    have mul := mul_le_mul_of_nonneg_right small (by positivity : (0:ℚ)≤1/(z:ℚ))
    have eq : (1/(z:ℚ))*(1/(z:ℚ))=1/(z:ℚ)^2 := by ring
    rw [eq] at mul
    linarith
  have contract := prod_one_add_mul_le N (fun z => 1/(z:ℚ)) (1/(L:ℚ))
    (by positivity) (by rw [div_le_one Lpos]; exact_mod_cast (show 1≤L by omega))
    (fun z _ => by positivity)
  have dom : (∏ z∈N,(1+1/(z:ℚ))) ≤ ∏ z∈N,((z:ℚ)/(z-1)) := by
    apply prod_le_prod (fun z _ => by positivity)
    intro z hz
    have zz : (2:ℚ)≤z := by exact_mod_cast (hL.trans (floor z hz))
    have small := one_div_le_one_div_of_le (by linarith : (0:ℚ)<z-1)
      (by linarith : (z:ℚ)-1≤z)
    have eq : (z:ℚ)/(z-1)=1+1/(z-1) := by
      field_simp [show (z:ℚ)-1≠0 by linarith]
      ring
    rw [eq]
    linarith
  have upper : (∏ z∈N,(1+1/(z:ℚ)))-1≤M :=
    (sub_le_sub_right dom 1).trans budget
  have scaled := mul_le_mul_of_nonneg_left upper (by positivity : (0:ℚ)≤1/(L:ℚ))
  have total := first.trans contract
  have eq : (1/(L:ℚ))*M=M/(L:ℚ) := by ring
  rw [eq] at scaled
  linarith

theorem kernel_factor_card_eight {N : Finset ℕ}
    (floor : ∀ z∈N,5777≤z) (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card))≤2101/2097)
    (size : 8≤N.card) :
    (∏ z∈N,(1+1/(z:ℚ)^2)) ≤ 1+4/(23067*5777) := by
  have eu := KernelRestriction.euler_bound adm fat
  have bound : eulerMass N≤4/(2097*11) := by
    apply eu.trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have sz : (8:ℚ)≤N.card := by exact_mod_cast size
    linarith
  have result := kernel_factor_from_euler subset_rfl (by decide : 2≤5777) floor bound
  norm_num at result ⊢
  exact result

theorem binary_factor {m b : ℕ} (h : b ≤ m) :
    (1+1/(2:ℚ)^m)≤1+1/(2:ℚ)^b := by
  have power := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) h
  have reciprocal := one_div_le_one_div_of_le (by positivity) power
  linarith

end Erdos1052SharpFactors

/-
The reviewed actual-leaf and periodic-minimum masters with explicit endpoint
parameters: a kernel ratio cap κ and a lower binary exponent b. The path
construction, terminal partition, and Mersenne tail are unchanged from the
credited @drdedge/#43421 and @sanchan framework in CardinalityNine.
Only the final two scalar bounds are generalized. No fixed numerical node
or actual terminal-price claim is made here.
-/

/-
Actual-leaf-cost interface extracted from @drdedge #43421 master_refined.
The original path decomposition, normalized balance and Mersenne tail are
preserved. Instead of the coarse smooth-fiber callback, this version accepts
an explicit sum of the actual terminal path-weight excesses. It is a bridge,
not a proof of a periodic prime-fiber estimate.
-/
namespace Erdos1052PeriodicPaths
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem master_from_leaf_cost_factors {m b K K' : ℕ} {κ : ℚ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ κ)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : b ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (hleafCost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (β q - 1) ≤ D)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : (1 + 1 / (2 : ℚ)^b) * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((κ) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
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
      exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    let L := (P.filter (fun q => g q ∉ P)).filter
      (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1)
    have hLP' : L ⊆ P := fun q hq => hLP q (Finset.mem_filter.mp hq).1
    have non : ∀ q ∈ L, (0 : ℚ) ≤ β q - 1 := by
      intro q hq
      have hh := (hB q (hLP' hq)).1
      have : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
      linarith
    have product := one_sub_sum_mul_prod_le L (fun q => β q - 1) non
    simp only [add_sub_cancel] at product
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, β q :=
      Finset.prod_nonneg fun q hq => (hβpos q (hLP' hq)).le
    have sigma : ∑ q ∈ L, (β q - 1) ≤ D := by
      apply hleafCost L hLP'
      intro q hq
      obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
      have hqP := hP q (hLP q hqL)
      have h2 : 2 ∣ q + 1 := by
        rcases hqP.1.eq_two_or_odd with h | h
        · exact absurd h hqP.2
        · omega
      have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
        have := T3 q (hLP q hqL) h3
        have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
        have := hNb 3 h3N
        omega
      have hq3 : ¬ 3 ∣ q := fun h3 => by
        have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
        apply hne
        subst hq3'
        have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
        have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
          Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
        have hle := Nat.le_of_dvd (by norm_num) hd
        generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
        interval_cases d <;> omega
      exact ⟨by omega, hne, hleaf q hqL⟩
    change (∏ q ∈ L, β q) ≤ 1 / (1 - D)
    rw [le_div_iff₀ (by linarith)]
    have cmp : 1 - D ≤ 1 - ∑ q ∈ L, (β q - 1) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right cmp hprod0]
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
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
  have hT := Erdos1052SharpFactors.binary_factor hm
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hκ0 : 0 ≤ κ := hKr0.trans hKr
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ (1 + 1 / (2 : ℚ)^b) * (κ) :=
    mul_le_mul hT hKr hKr0 (by positivity)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by positivity)
  have e2 : (1 + 1 / (2 : ℚ)^b) * (κ) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      (1 + 1 / (2 : ℚ)^b) * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((κ) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

end Erdos1052PeriodicPaths

/-
Minimum-splice interface: preserve the established special path weights while
using a stronger periodic weight on primes at least2048. All actual leaf costs
are delegated explicitly; this file contains no finite residue computation.
-/
namespace Erdos1052PeriodicPaths
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem master_with_periodic_cut_factors {m b K K' : ℕ} {κ : ℚ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ κ)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : b ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (periodic_step : ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * periodic p ≤ periodic c)
    (hleafCost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (periodic q - 1) ≤ D)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : (1 + 1 / (2 : ℚ)^b) * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((κ) * (1 / (1 - D))) < 2) :
    False := by
  have hκ0 : (0:ℚ) ≤ κ := (by positivity : (0:ℚ) ≤ (K' : ℚ)/K).trans hKr
  let γ : ℕ → ℚ := fun p => if 2048 ≤ p then min (β p) (periodic p) else β p
  have gle (p : ℕ) : γ p ≤ β p := by
    dsimp [γ]
    split_ifs
    · exact min_le_left _ _
    · rfl
  have gge (p : ℕ) (hb : 1 ≤ β p) : 1 ≤ γ p := by
    dsimp [γ]
    split_ifs with hp
    · apply le_min hb
      have h := (periodic_bounds p hp).1
      have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
      linarith
    · exact hb
  have gb : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    exact min_weight_bounds (hB p hp) (periodic_bounds p)
  have gs : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * γ p ≤ γ c := by
    intro p hp c hc hd hmin
    apply min_weight_step (by positivity) ?_ (h4 p hp c hc hd hmin)
      (fun hcut => periodic_step p hp c hc hcut hd hmin)
    intro hcut
    have hh := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    omega
  have gcost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (γ q - 1) ≤ D := by
    intro L hLP hL
    apply le_trans (Finset.sum_le_sum ?_) (hleafCost L hLP hL)
    intro q hq
    have hq0 : q + 1 ≠ 0 := by omega
    let u := (q + 1) / 2 ^ (q + 1).factorization 2
    have hu0 : u ≠ 0 := (Nat.ordCompl_pos 2 hq0).ne'
    have hu1 : u ≠ 1 := (hL q hq).2.1
    have huodd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two hq0
    have hr : u.minFac.Prime := Nat.minFac_prime hu1
    have hd : u.minFac ∣ q + 1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd (q + 1) 2)
    have hr2 : u.minFac ≠ 2 := fun h => huodd (h ▸ Nat.minFac_dvd u)
    have hrN := (hL q hq).2.2 u.minFac hr hr2 hd
    have hge := hNb u.minFac hrN
    have hle := Nat.le_of_dvd (by omega : 0 < q + 1) hd
    have hcut : 2048 ≤ q := by omega
    dsimp [γ]
    rw [if_pos hcut]
    exact sub_le_sub_right (min_le_right _ _) 1
  have g1 : 1 ≤ γ 3 ∧ 1 ≤ γ 7 ∧ 1 ≤ γ 31 ∧ 1 ≤ γ 127 :=
    ⟨gge 3 h1.1, gge 7 h1.2.1, gge 31 h1.2.2.1, gge 127 h1.2.2.2⟩
  have g8 := gge 8191 h8
  have g17 := gge 131071 h17
  have g19 := gge 524287 h19
  have g3n : (0 : ℚ) ≤ γ 3 := by linarith [g1.1]
  have g7n : (0 : ℚ) ≤ γ 7 := by linarith [g1.2.1]
  have g31n : (0 : ℚ) ≤ γ 31 := by linarith [g1.2.2.1]
  have g127n : (0 : ℚ) ≤ γ 127 := by linarith [g1.2.2.2]
  have g8n : (0 : ℚ) ≤ γ 8191 := by linarith
  have g17n : (0 : ℚ) ≤ γ 131071 := by linarith
  have g19n : (0 : ℚ) ≤ γ 524287 := by linarith
  have hden : (0 : ℚ) ≤ 1 / (1 - D) := by positivity
  have gfin : (1 + 1 / (2 : ℚ)^b) * (γ 3 * γ 7 * γ 31 * γ 127) *
      (γ 8191 * γ 131071 * γ 524287 * (536870912 / 536870911)) *
      ((κ) * (1 / (1 - D))) < 2 := by
    apply lt_of_le_of_lt ?_ hfin
    gcongr <;> exact gle _
  exact master_from_leaf_cost_factors hP hN hK hKr hNb D hD1 E hm T3 γ gb gs gcost g1 g8 g17 g19 gfin

end Erdos1052PeriodicPaths

/-
Short successor-chain refinements for the two small Mersenne roots 131071
and 524287. The factor split follows the credited C19/C11 supplier method
(@sanchan and @drdedge, registered #43421); the small dyadic multiplier lemma
was developed for @AlfredMelson's period-105 path recurrence. The new finite
certificates below use explicit proper divisors, with no large-prime oracle.
All successor-support lower bounds are explicit arithmetic premises.
-/
namespace Erdos1052CardEight
open Erdos1052PeriodicMultiplier Erdos1052CardNine

private theorem low_dyadic_parent {p c : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hc : Odd c) (hd : c∣p+1) (hsmall : p+1<2048*c)
    (hgap : ∀ r : ℕ,r.Prime → r≠2 → r∣p+1 → 2048≤r) :
    ∃ k : ℕ,1≤k ∧ k≤10 ∧ p+1=2^k*c := by
  obtain ⟨b,hb⟩ := hd
  have eq : p+1=b*c := by rw [hb];ring
  have bpos : 0<b := by
    by_contra hn
    have zero : b=0 := by omega
    simp [zero] at eq
  have beven : Even b := (Nat.even_mul.mp (eq ▸ (hp.odd_of_ne_two hp2).add_one)).resolve_right
    (Nat.not_even_iff_odd.mpr hc)
  have bsmall : b<2048 := by nlinarith [hc.pos]
  obtain ⟨k,hk,hk',rfl⟩ := small_even_multiplier bpos beven bsmall (fun r hr hr2 hrd =>
    hgap r hr hr2 (by rw [eq];exact dvd_mul_of_dvd_left hrd c))
  exact ⟨k,hk,hk',eq⟩

theorem parent131071_split {p : ℕ} (hp : p.Prime) (hd : 131071∣p+1)
    (hgap : ∀ r : ℕ,r.Prime → r≠2 → r∣p+1 → 5777≤r) :
    p=4194271 ∨ 8388543≤p := by
  by_cases big : 8388543≤p
  · exact Or.inr big
  have hp2 : p≠2 := by intro he;subst p;norm_num at hd
  have low := Erdos1052CardEleven.supplier131071 hp hd
    (fun r hr hr2 hrd => (by decide : 17≤5777).trans (hgap r hr hr2 hrd))
  obtain ⟨k,hk,hk',eq⟩ := low_dyadic_parent hp hp2 (by decide : Odd 131071) hd
    (by omega) (fun r hr hr2 hrd => (by decide : 2048≤5777).trans (hgap r hr hr2 hrd))
  apply Or.inl
  interval_cases k <;> norm_num at eq <;> omega

theorem parent524287_split {p : ℕ} (hp : p.Prime) (hd : 524287∣p+1)
    (hgap : ∀ r : ℕ,r.Prime → r≠2 → r∣p+1 → 5777≤r) :
    p=1048573 ∨ 2097147≤p := by
  by_cases big : 2097147≤p
  · exact Or.inr big
  have hp2 : p≠2 := by intro he;subst p;norm_num at hd
  obtain ⟨k,hk,hk',eq⟩ := low_dyadic_parent hp hp2 (by decide : Odd 524287) hd
    (by omega) (fun r hr hr2 hrd => (by decide : 2048≤5777).trans (hgap r hr hr2 hrd))
  apply Or.inl
  interval_cases k <;> norm_num at eq <;> omega

theorem supplier4194271 {p : ℕ} (hp : p.Prime) (hd : 4194271∣p+1)
    (hgap : ∀ r : ℕ,r.Prime → r≠2 → r∣p+1 → 5777≤r) : 33554167≤p := by
  apply supplier_floor (c:=4194271) (L:=5777) (K:=2) (by decide) (by decide)
    hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7∣8388541) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3∣16777083) (by decide) (by decide)

theorem supplier1048573 {p : ℕ} (hp : p.Prime) (hd : 1048573∣p+1)
    (hgap : ∀ r : ℕ,r.Prime → r≠2 → r∣p+1 → 5777≤r) : 2147477503≤p := by
  apply supplier_floor (c:=1048573) (L:=5777) (K:=10) (by decide) (by decide)
    hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5∣2097145) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3∣4194291) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7∣8388583) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3∣16777167) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5∣33554335) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3∣67108671) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 13∣134217343) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3∣268434687) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5∣536869375) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3∣1073738751) (by decide) (by decide)

theorem weight131071_bounds :
    (1+1/131071:ℚ) ≤ (131072/131071)*(4194272/4194271)*(33554168/33554166) ∧
    (131072/131071)*(4194272/4194271)*(33554168/33554166) ≤ (131072/131070:ℚ) ∧
    (8388544/8388542:ℚ) ≤ (4194272/4194271)*(33554168/33554166) := by norm_num

theorem weight524287_bounds :
    (1+1/524287:ℚ) ≤ (524288/524287)*(1048574/1048573)*(2147477504/2147477502) ∧
    (524288/524287)*(1048574/1048573)*(2147477504/2147477502) ≤ (524288/524286:ℚ) ∧
    (2097148/2097146:ℚ) ≤ (1048574/1048573)*(2147477504/2147477502) := by norm_num

/- The following three prior supplier certificates are retained verbatim in
substance from SupplierRefinements, with the sufficient kernel floor5777.
Only the7927 mixed-case bound changes numerically. -/
theorem supplier7927_5777 {p : ℕ} (hp : p.Prime) (hd : 7927 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 5777 ≤ r) : 91588557 ≤ p := by
  apply supplier_floor (c:=7927) (L:=5777) (K:=13) (by decide) (by decide) hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 83 ∣ 15853) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 31707) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 63415) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 126831) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 29 ∣ 253663) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 507327) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1014655) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2029311) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 1367 ∣ 4058623) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 8117247) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 16234495) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 32468991) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 64937983) (by decide) (by decide)

theorem supplier16381_5777 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 5777 ≤ r) : 33548287 ≤ p := by
  apply supplier_floor (c:=16381) (L:=5777) (K:=10) (by decide) (by decide) hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 181 ∣ 32761) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 65523) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 131047) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 262095) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 19 ∣ 524191) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1048383) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 233 ∣ 2096767) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4193535) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 8387071) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 16774143) (by decide) (by decide)

theorem supplier228223_5777 {p : ℕ} (hp : p.Prime) (hd : 228223 ∣ p+1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p+1 → 5777 ≤ r) : 29212543 ≤ p := by
  apply supplier_floor (c:=228223) (L:=5777) (K:=6) (by decide) (by decide) hp hd hgap (by decide) (by decide)
  intro e he
  interval_cases e
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 456445) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 912891) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 1825783) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3651567) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 7303135) (by decide) (by decide)
  · exact Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 14606271) (by decide) (by decide)


end Erdos1052CardEight

/-
A marked-kernel refinement of the 19-supplier gap. The existing registered
parent19_of_kernel_gap and its closure/factor machinery are credited to
@drdedge #43421 and earlier C11/C19 work by @sanchan. Here the only small
kernel prime is6841; a short descending-support argument then excludes every
19 supplier below622477. No occurrence of an observed6841 leaf is assumed.
-/
namespace Erdos1052CardEight
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

private theorem small_successor_cases {q : ℕ} (hq : q.Prime) (lo : 1899≤q) (hi : q<16381)
    (three : 3∣q+1 → q=5)
    (only : ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r=1783 ∨ r=6841 ∨ r=7927 ∨ r=8191) :
    q=8191 ∨ q=13681 := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (q+1) with ⟨k,hk⟩ | ⟨r,hr,hd,ho⟩
  · have h := mersenne_small7 hq hk (by omega)
    omega
  · have r2 : r≠2 := by rintro rfl;exact absurd ho (by decide)
    have qe : 2∣q+1 := even_iff_two_dvd.mp ((hq.odd_of_ne_two (by omega)).add_one)
    have both := Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr ho) qe hd
    obtain ⟨t,ht⟩ := both
    have tp : 0<t := by
      by_contra hn
      have zero : t=0 := by omega
      simp [zero] at ht
    have choices := only r hr r2 hd
    clear only hr r2 hd ho qe
    rcases choices with rfl|rfl|rfl|rfl
    · have th : t≤4 := by omega
      have id : q=3566*t-1 := by omega
      by_cases t3 : t=3
      · have d : 3∣q+1 := by rw [ht,t3];norm_num
        have := three d
        omega
      interval_cases t <;> norm_num at id <;> subst q <;> norm_num at hq
    · have : t=1 := by omega
      exact Or.inr (by omega)
    · have : t=1 := by omega
      have : q=15853 := by omega
      subst q
      norm_num at hq
    · omega

theorem small_support_marked6841 {P N : Finset ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (closed : ∀ r : ℕ,r.Prime → r≠2 → r∉N → ∀ p∈P,r∣p+1 → r∈P)
    (kernel : ∀ r∈N,r<16381 → r=6841)
    (raw : ∀ p∈P,p<1899 → p∈({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (T3 : ∀ p∈P,3∣p+1 → p=5) (T5 : ∀ p∈P,5∣p+1 → p=19)
    (T7 : ∀ p∈P,7∣p+1 → p=223) (T31 : ∀ p∈P,31∣p+1 → p=991)
    (T223 : ∀ p∈P,223∣p+1 → p=1783) (T991 : ∀ p∈P,991∣p+1 → p=7927)
    (lower19 : ∀ p∈P,19∣p+1 → 219525≤p) :
    ∀ q∈P,q<16381 → q∈({3,5,7,19,31,223,991,1783,7927,8191,13681}:Finset ℕ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq hi
    by_contra bad
    have lo : 1899≤q := by
      by_contra hn
      have h := raw q hq (by omega)
      have sub : ({3,5,7,19,31,223,991,1783}:Finset ℕ) ⊆
          {3,5,7,19,31,223,991,1783,7927,8191,13681} := by decide
      exact bad (sub h)
    have only (r : ℕ) (hr : r.Prime) (r2 : r≠2) (hd : r∣q+1) :
        r=1783 ∨ r=6841 ∨ r=7927 ∨ r=8191 := by
      have twice := two_mul_le hr r2 (hP q hq).1 (hP q hq).2 hd
      by_cases rn : r∈N
      · exact Or.inr (Or.inl (kernel r rn (by omega)))
      have rp := closed r hr r2 rn q hq hd
      have small := ih r (by omega) rp (by omega)
      simp only [mem_insert,mem_singleton] at small bad
      rcases small with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact (bad (by simp [T3 q hq hd])).elim
      · exact (bad (by simp [T5 q hq hd])).elim
      · exact (bad (by simp [T7 q hq hd])).elim
      · have := lower19 q hq hd;omega
      · exact (bad (by simp [T31 q hq hd])).elim
      · exact (bad (by simp [T223 q hq hd])).elim
      · exact (bad (by simp [T991 q hq hd])).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · omega
    have h := small_successor_cases (hP q hq).1 lo hi (T3 q hq) only
    simp only [mem_insert,mem_singleton] at bad
    rcases h with h|h <;> exact bad (by simp [h])

private theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m≠1) :
    ∃ r k : ℕ,r.Prime ∧ r≠2 ∧ m=r*k ∧ 1≤k := by
  have hm0 := hmo.pos
  refine ⟨m.minFac,m/m.minFac,Nat.minFac_prime hm1,?_,?_,?_⟩
  · intro h
    have d := Nat.minFac_dvd m
    rw [h] at d
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr d)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)

private theorem numeric19 {p : ℕ} (hp : p.Prime) (hd : 19∣p+1)
    (sq : ¬19*19∣p+1) (lo : 219525≤p) (hi : p<622477)
    (small : ∀ r : ℕ,r.Prime → r≠2 → r∣p+1 → r<16381 →
      r=19 ∨ r=1783 ∨ r=6841 ∨ r=7927 ∨ r=8191 ∨ r=13681) : False := by
  have h2 : 2∣p+1 := even_iff_two_dvd.mp ((hp.odd_of_ne_two (by omega)).add_one)
  obtain ⟨j,hj⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 19) h2 hd
  have j0 : j≠0 := by intro h;rw [h] at hj;norm_num at hj
  obtain ⟨e,m,hm,rfl⟩ := Nat.exists_eq_two_pow_mul_odd j0
  have ep : 1≤2^e := Nat.one_le_two_pow
  by_cases m1 : m=1
  · subst m
    rw [mul_one] at hj
    have eh : e<14 := by
      by_contra hn
      have := Nat.pow_le_pow_right (by decide : 0<2) (show 14≤e by omega)
      norm_num at this
      omega
    have id : p=38*2^e-1 := by omega
    clear hj hd sq small h2 hm ep j0
    interval_cases e <;> norm_num at id <;> first | omega | (subst p;norm_num at hp)
  · obtain ⟨r,k,hr,r2,rfl,kp⟩ := odd_prime_factor hm m1
    have rp : r∣p+1 := ⟨2*19*2^e*k,by rw [hj];ring⟩
    have rle : r≤2^e*(r*k) := (Nat.le_mul_of_pos_right r kp).trans (Nat.le_mul_of_pos_left _ ep)
    have rlo : r<16381 := by omega
    have tp : 1≤2^e*k := Nat.mul_le_mul ep kp
    have eq : p+1=38*r*(2^e*k) := by rw [hj];ring
    have choices := small r hr r2 rp rlo
    clear small hr r2 rp rlo rle hm hd h2 j0
    rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
    · exact sq ⟨2*2^e*k,by rw [hj];ring⟩
    all_goals clear sq hj ep kp
    all_goals generalize 2^e*k=t at eq tp
    · have th : t≤9 := by omega
      have id : p=67754*t-1 := by omega
      interval_cases t <;> norm_num at id <;> subst p <;> norm_num at hp
    · have th : t≤2 := by omega
      have id : p=259958*t-1 := by omega
      interval_cases t <;> norm_num at id <;> subst p <;> norm_num at hp
    · have th : t≤2 := by omega
      have id : p=301226*t-1 := by omega
      interval_cases t <;> norm_num at id <;> subst p <;> norm_num at hp
    · have : t=1 := by omega
      have : p=311257 := by omega
      subst p
      norm_num at hp
    · have : t=1 := by omega
      have : p=519877 := by omega
      subst p
      norm_num at hp


theorem parent19_marked6841 {P N : Finset ℕ} {m K K' : ℕ}
    (hP : ∀ p∈P,p.Prime ∧ p≠2)
    (hK : ∀ r : ℕ,r.Prime → r∣K → r∈N)
    (E : (2^m+1)*K'*(∏p∈P,(p+1))=2^(m+1)*K*∏p∈P,p)
    (ker : ∀ r∈N,5777≤r) (kernel : ∀ r∈N,r<16381 → r=6841)
    (raw : ∀ p∈P,p<1899 → p∈({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (T3 : ∀ p∈P,3∣p+1 → p=5) (T5 : ∀ p∈P,5∣p+1 → p=19)
    (T7 : ∀ p∈P,7∣p+1 → p=223) (T31 : ∀ p∈P,31∣p+1 → p=991)
    (T223 : ∀ p∈P,223∣p+1 → p=1783) (T991 : ∀ p∈P,991∣p+1 → p=7927) :
    ∀ p∈P,19∣p+1 → 622477≤p := by
  obtain ⟨closed,_,_,_,_,sq,_,_⟩ := facts hP hK E
  have hNb : ∀ r∈N,2100≤r := fun r hr => (by decide : 2100≤5777).trans (ker r hr)
  have lower := parent19_of_kernel_gap hP hK E hNb ker (by decide) (by decide)
    raw T3 T5 T7 T31 T223 T991
  have support := small_support_marked6841 hP closed kernel raw T3 T5 T7 T31 T223 T991 lower
  intro p hp hd
  by_contra! hi
  have lo := lower p hp hd
  apply numeric19 (hP p hp).1 hd
    (sq 19 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp) lo hi
  intro r hr r2 dr rsmall
  by_cases rn : r∈N
  · exact Or.inr (Or.inr (Or.inl (kernel r rn rsmall)))
  have rp := closed r hr r2 rn p hp dr
  have hs := support r rp rsmall
  simp only [mem_insert,mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have := T3 p hp dr;omega
  · have := T5 p hp dr;omega
  · have := T7 p hp dr;omega
  · exact Or.inl rfl
  · have := T31 p hp dr;omega
  · have := T223 p hp dr;omega
  · have := T991 p hp dr;omega
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

end Erdos1052CardEight

/-
Cardinality-eight numerical endpoint using the reviewed periodic path master,
the binary exponent at least48 and the sharper cardinal kernel ratio.
The small-Mersenne refinements retain @sanchan's supplier mechanism and
@AlfredMelson's path approach; the new arithmetic helpers are separately checked.
Kernel floor5777 and terminal cap192.8ppm remain explicit hypotheses.
-/

namespace Erdos1052HighCardinality
open KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

set_option maxHeartbeats 2000000 in
theorem obstruct_periodic_card8 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 4 / (23067 * 5777)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (ker : ∀ r ∈ N, 5777 ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ 241/1250000)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (periodic_step : ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (periodic q - 1) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (_m3 : 3 ∈ P) (_m5 : 5 ∈ P) (_m7 : 7 ∈ P) (_m19 : 19 ∈ P) (_m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (_h7927N : 7927 ∉ N)
    (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ 5777 := by omega
  have lim : 5777 ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(5777:ℚ))/(38*(5777:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(5777:ℚ))/(38*(5777:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(5777:ℚ))/(38*(5777:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) else
      if p = 1783 then 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) else
      if p = 228223 then 228224 / 228223 * (29212544 / 29212542) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (91588558 / 91588556))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (91588558 / 91588556)) else
      if p = 7927 then 7928 / 7927 * (91588558 / 91588556) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else 1) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194271) * (33554168 / 33554166) else
      if p = 4194271 then 4194272 / 4194271 * (33554168 / 33554166) else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048573) * (2147477504 / 2147477502) else
      if p = 1048573 then 1048574 / 1048573 * (2147477504 / 2147477502) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(5777:ℚ))/(38*(5777:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(5777:ℚ))/(38*(5777:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(5777:ℚ))/(38*(5777:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) := by rw [hβ]; norm_num
  have b228223 : β 228223 = 228224 / 228223 * (29212544 / 29212542) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (91588558 / 91588556))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (91588558 / 91588556)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (91588558 / 91588556) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194271) * (33554168 / 33554166) := by rw [hβ]; norm_num
  have b4194271 : β 4194271 = 4194272 / 4194271 * (33554168 / 33554166) := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048573) * (2147477504 / 2147477502) := by rw [hβ]; norm_num
  have b1048573 : β 1048573 = 1048574 / 1048573 * (2147477504 / 2147477502) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 228223 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 4194271 → c ≠ 524287 → c ≠ 1048573 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e4194271 e524287 e1048573 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e228223, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e4194271, if_neg e524287, if_neg e1048573, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e228223 : p = 228223
    · subst e228223; rw [b228223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e4194271 : p = 4194271
    · subst e4194271; rw [b4194271]; norm_num
    by_cases e524287 : p = 524287
    · subst e524287; rw [b524287]; norm_num
    by_cases e1048573 : p = 1048573
    · subst e1048573; rw [b1048573]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e4194271 e524287 e1048573 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine Erdos1052PeriodicPaths.master_with_periodic_cut_factors hP hN hK hKr hNb rate rate_lt E hm T3 β hB ?_
    periodic periodic_bounds periodic_step periodic_cost ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*5777-1) (by omega) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have branch := Erdos1052CardNine.supplier1783_split (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rcases branch with rfl | hge
      · rw [b1783,b228223]; norm_num
      · rw [b1783]
        exact step_ge (t:=456445) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e228223 : c = 228223
    · subst e228223
      have hge := Erdos1052CardEight.supplier228223_5777 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b228223]
      exact step_ge (t:=29212543) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge := Erdos1052CardEight.supplier7927_5777 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b7927]
      exact step_ge (t:=91588557) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge := Erdos1052CardEight.supplier16381_5777 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (t:=33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have branch := Erdos1052CardEight.parent131071_split (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rcases branch with rfl | hge
      · rw [b131071,b4194271]; norm_num
      · rw [b131071]
        exact step_ge (t:=8388543) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e4194271 : c = 4194271
    · subst e4194271
      have hge := Erdos1052CardEight.supplier4194271 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b4194271]
      exact step_ge (t:=33554167) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e524287 : c = 524287
    · subst e524287
      have branch := Erdos1052CardEight.parent524287_split (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rcases branch with rfl | hge
      · rw [b524287,b1048573]; norm_num
      · rw [b524287]
        exact step_ge (t:=2097147) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e1048573 : c = 1048573
    · subst e1048573
      have hge := Erdos1052CardEight.supplier1048573 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b1048573]
      exact step_ge (t:=2147477503) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    rw [bd c e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e4194271 e524287 e1048573 e127]
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072 / 131071 * (4194272 / 4194271) * (33554168 / 33554166) := b131071
    have _m19' : β 524287 = 524288 / 524287 * (1048574 / 1048573) * (2147477504 / 2147477502) := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,_m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+4/((23067:ℚ)*5777))*(1/(1-rate)) = (1+4/(23067*5777))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end Erdos1052HighCardinality

/-
Cardinality-eight numerical endpoint using the reviewed periodic path master,
the binary exponent at least48 and the sharper cardinal kernel ratio.
The small-Mersenne refinements retain @sanchan's supplier mechanism and
@AlfredMelson's path approach; the new arithmetic helpers are separately checked.
Kernel floor5777, terminal cap198.4ppm and the stronger19-supplier floor622477
remain explicit hypotheses. The physical marked6841 implication is supplied
by a separate theorem; this numerical node does not assert that implication.
-/

namespace Erdos1052HighCardinality
open KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

set_option maxHeartbeats 2000000 in
theorem obstruct_periodic_card8_marked {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 4 / (23067 * 5777)) (_hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (ker : ∀ r ∈ N, 5777 ≤ r)
    (_raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (supplier19 : ∀ p∈P,19∣p+1 → 622477≤p)
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ 124/625000)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (periodic_step : ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      (1 + 1 / (c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∑ q ∈ L, (periodic q - 1) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (_m3 : 3 ∈ P) (_m5 : 5 ∈ P) (_m7 : 7 ∈ P) (_m19 : 19 ∈ P) (_m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (_h7927N : 7927 ∉ N)
    (_h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have h19 := supplier19
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * ((622478/622476)))) else
      if p = 5 then 6 / 5 * (20 / 19 * ((622478/622476))) else
      if p = 19 then 20 / 19 * ((622478/622476)) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) else
      if p = 1783 then 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) else
      if p = 228223 then 228224 / 228223 * (29212544 / 29212542) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (91588558 / 91588556))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (91588558 / 91588556)) else
      if p = 7927 then 7928 / 7927 * (91588558 / 91588556) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else 1) else
      if p = 16381 then 16382 / 16381 * (33548288 / 33548286) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194271) * (33554168 / 33554166) else
      if p = 4194271 then 4194272 / 4194271 * (33554168 / 33554166) else
      if p = 524287 then 524288 / 524287 * (1048574 / 1048573) * (2147477504 / 2147477502) else
      if p = 1048573 then 1048574 / 1048573 * (2147477504 / 2147477502) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * ((622478/622476)))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * ((622478/622476))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * ((622478/622476)) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) := by rw [hβ]; norm_num
  have b228223 : β 228223 = 228224 / 228223 * (29212544 / 29212542) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (91588558 / 91588556))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (91588558 / 91588556)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (91588558 / 91588556) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (33548288 / 33548286)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (33548288 / 33548286) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194271) * (33554168 / 33554166) := by rw [hβ]; norm_num
  have b4194271 : β 4194271 = 4194272 / 4194271 * (33554168 / 33554166) := by rw [hβ]; norm_num
  have b524287 : β 524287 = 524288 / 524287 * (1048574 / 1048573) * (2147477504 / 2147477502) := by rw [hβ]; norm_num
  have b1048573 : β 1048573 = 1048574 / 1048573 * (2147477504 / 2147477502) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 228223 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 4194271 → c ≠ 524287 → c ≠ 1048573 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e4194271 e524287 e1048573 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e228223, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e4194271, if_neg e524287, if_neg e1048573, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e228223 : p = 228223
    · subst e228223; rw [b228223]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e4194271 : p = 4194271
    · subst e4194271; rw [b4194271]; norm_num
    by_cases e524287 : p = 524287
    · subst e524287; rw [b524287]; norm_num
    by_cases e1048573 : p = 1048573
    · subst e1048573; rw [b1048573]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e4194271 e524287 e1048573 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine Erdos1052PeriodicPaths.master_with_periodic_cut_factors hP hN hK hKr hNb rate rate_lt E hm T3 β hB ?_
    periodic periodic_bounds periodic_step periodic_cost ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 622477) (by omega) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have branch := Erdos1052CardNine.supplier1783_split (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rcases branch with rfl | hge
      · rw [b1783,b228223]; norm_num
      · rw [b1783]
        exact step_ge (t:=456445) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e228223 : c = 228223
    · subst e228223
      have hge := Erdos1052CardEight.supplier228223_5777 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b228223]
      exact step_ge (t:=29212543) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge := Erdos1052CardEight.supplier7927_5777 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b7927]
      exact step_ge (t:=91588557) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge := Erdos1052CardEight.supplier16381_5777 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b16381]
      exact step_ge (t:=33548287) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have branch := Erdos1052CardEight.parent131071_split (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rcases branch with rfl | hge
      · rw [b131071,b4194271]; norm_num
      · rw [b131071]
        exact step_ge (t:=8388543) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e4194271 : c = 4194271
    · subst e4194271
      have hge := Erdos1052CardEight.supplier4194271 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b4194271]
      exact step_ge (t:=33554167) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e524287 : c = 524287
    · subst e524287
      have branch := Erdos1052CardEight.parent524287_split (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rcases branch with rfl | hge
      · rw [b524287,b1048573]; norm_num
      · rw [b524287]
        exact step_ge (t:=2097147) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e1048573 : c = 1048573
    · subst e1048573
      have hge := Erdos1052CardEight.supplier1048573 (hP p hp).1 hd (by
        intro r hr hr2 hrd
        by_cases hrN : r ∈ N
        · exact ker r hrN
        · have hh := hmin r hr hr2 hrN hrd; omega)
      rw [b1048573]
      exact step_ge (t:=2147477503) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    rw [bd c e3 e5 e19 e7 e223 e1783 e228223 e31 e991 e7927 e8191 e16381 e131071 e4194271 e524287 e1048573 e127]
    exact (mul_le_mul_of_nonneg_left (hB p hp).2 (by positivity)).trans
      (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m17 : β 131071 = 131072 / 131071 * (4194272 / 4194271) * (33554168 / 33554166) := b131071
    have _m19' : β 524287 = 524288 / 524287 * (1048574 / 1048573) * (2147477504 / 2147477502) := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,m17,_m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+4/((23067:ℚ)*5777))*(1/(1-rate)) = (1+4/(23067*5777))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

end Erdos1052HighCardinality

/- A finite strengthening along the four successive prime parents of 6841.
For 109441 the first six possible dyadic parents are composite. -/
namespace Erdos1052Chain6841
open Erdos1052PeriodicPaths Erdos1052PeriodicMultiplier

def coeff (p : ℕ) : ℕ :=
  if p=13681 then 961 else if p=27361 then 898 else if p=54721 then 772
  else if p=109441 then 520 else 1024

def weight (p : ℕ) : ℚ := 1+((coeff p:ℚ)/512)/((p:ℚ)-1)
def merged (p : ℕ) : ℚ := min (periodicWeight p) (weight p)

theorem coeff_bounds (p : ℕ) : 512≤coeff p ∧ coeff p≤2*512 := by
  unfold coeff
  split_ifs <;> decide

private theorem deep_gap {b p : ℕ} (pr : p.Prime) (eq : p+1=b*109441)
    (dyadic : (∃ k, 1≤k ∧ k≤10 ∧ b=2^k) ∨ 2048≤b) : 128≤b := by
  rcases dyadic with ⟨k,hk,hi,rfl⟩ | h
  · by_contra small
    have low : k<7 := by
      by_contra k'
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7≤k)
      omega
    clear hi
    have pe : p = 2^k*109441-1 := by omega
    rw [pe] at pr
    interval_cases k <;> norm_num at pr
  · omega

theorem chain_step {b c p : ℕ} (pr : p.Prime) (hb : 2≤b) (eq : p+1=b*c)
    (dyadic : (∃ k,1≤k ∧ k≤10 ∧ b=2^k) ∨ 2048≤b) :
    b*512+coeff p ≤ b*coeff c := by
  have cap := (coeff_bounds p).2
  have four : b=2 ∨ 4≤b := by
    rcases dyadic with ⟨k,k1,_,rfl⟩ | big
    · by_cases one : k=1
      · exact Or.inl (by simp [one])
      · exact Or.inr (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤k))
    · omega
  by_cases last : c=109441
  · subst c
    have := deep_gap pr eq dyadic
    change b*512+coeff p ≤ b*520
    omega
  by_cases special : c=13681 ∨ c=27361 ∨ c=54721
  · rcases special with rfl | rfl | rfl <;> rcases four with rfl | four
    all_goals first
      | (have pe : p = _ := Nat.eq_sub_of_add_eq eq; rw [pe]; decide)
      | (simp only [show coeff 13681=961 from rfl, show coeff 27361=898 from rfl, show coeff 54721=772 from rfl]; omega)
  · have w : coeff c=1024 := by
      unfold coeff
      split_ifs <;> omega
    rw [w]
    omega

theorem weight_bounds (p : ℕ) (lo : 2048≤p) :
    1+1/(p:ℚ)≤weight p ∧ weight p≤((p:ℚ)+1)/(p-1) :=
  scaled_weight_bounds (by decide : 0<512) (coeff_bounds p) (by omega)

theorem merged_bounds (p : ℕ) (lo : 2048≤p) :
    1+1/(p:ℚ)≤ merged p ∧ merged p≤((p:ℚ)+1)/(p-1) :=
  ⟨le_min (periodicWeight_bounds p lo).1 (weight_bounds p lo).1,
    (min_le_left ..).trans (periodicWeight_bounds p lo).2⟩


theorem merged_step {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (ker : ∀ z ∈ N, 2048 ≤ z)
    (T3 : ∀ p ∈ P, 3 ∣ p+1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p+1 → p = 19)
    (T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223)
    (hp : p ∈ P) (hc : c ∈ P) (cut : 2048 ≤ c) (dvd : c ∣ p+1)
    (least : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p+1 → c ≤ r) :
    (1+1/(c:ℚ))*merged p ≤ merged c := by
  obtain ⟨b,he⟩ := dvd
  have eq : p+1=b*c := by rw [he]; ring
  have dv : c∣p+1 := ⟨b,he⟩
  have base := periodicWeight_step_2048 hP ker T3 T5 T7 hp hc cut dv least
  have pOdd := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have cOdd := (hP c hc).1.odd_of_ne_two (hP c hc).2
  have hb := successor_multiplier_two_le pOdd cOdd eq
  have dy := successor_multiplier_dichotomy pOdd cOdd eq cut ker (fun r pr ne d => by
    by_cases h : r∈N
    · exact Or.inl h
    · exact Or.inr (least r pr ne h d))
  have spec : (1+1/(c:ℚ))*weight p ≤ weight c :=
    scaled_weight_step (by decide : 0<512) (by omega : 2≤c) hb eq (coeff_bounds p).2
      (chain_step (hP p hp).1 hb eq dy)
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)).trans base
  · exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans spec

end Erdos1052Chain6841

/- Prime odd-part charge when the kernel contains 6841. -/
namespace Erdos1052Chain6841
open Finset PeriodicPrimeCoefficient Erdos1052PrimeFibers Erdos1052PeriodicPaths

def charge (j : ℕ) : ℚ :=
  if j=1 then (961:ℚ)/512/2 else if j=3 then
    ((coefficient 3 (54727%period):ℕ):ℚ)/scale/8 else if j=7 then
    ((coefficient 3 (875647%period):ℕ):ℚ)/scale/128 else 0

private theorem short_choices {q k : ℕ} (lo : 1≤k) (hi : k≤12) (eq : q+1=2^k*6841)
    (pr : q.Prime) (allow : admissible (q%period)=true) : k=1 ∨ k=3 ∨ k=7 := by
  have id : q=2^k*6841-1 := by omega
  subst q
  interval_cases k <;> first
    | decide
    | (norm_num [admissible,period] at allow; done)
    | (norm_num at pr)

theorem charge_total : (∑ j∈Icc 1 12,charge j)+2*(1/2:ℚ)^12 ≤ 114/100 := by
  decide +kernel

theorem special_prime_fiber (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*6841)
    (prime : ∀ q∈Q,q.Prime) (eligible : ∀ q∈Q,admissible (q%period)=true) :
    (∑ q∈Q,(merged q-1)) ≤ (114/100)*(6302/6301)*(1/6841:ℚ) := by
  have nonneg (j) : 0≤charge j := by unfold charge; split_ifs <;> positivity
  have early (q) (hq : q∈Q) (short : k q≤12) :
      merged q-1 ≤ (6302:ℚ)/(6302-1)*(1/6841)*charge (k q) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    rcases short_choices lo short eq (prime q hq) (eligible q hq) with one|three|seven
    · rw [one] at eq ⊢
      have id : q=13681 := by norm_num at eq; omega
      have cap := sub_le_sub_right (min_le_right (periodicWeight q) (weight q)) 1
      change merged q - 1 ≤ _ at cap
      have wc : merged q-1 ≤ ((961:ℚ)/512)/((q:ℚ)-1) := by
        apply cap.trans_eq
        rw [id]
        norm_num [weight,coeff]
      apply ratio_credit (L:=6302) (by decide) (by decide : 6302≤6841) (by decide : 2≤2^1) eq (by norm_num) wc
      norm_num [charge]
    · rw [three] at eq ⊢
      have id : q=54727 := by norm_num at eq; omega
      have cap := sub_le_sub_right (min_le_left (periodicWeight q) (weight q)) 1
      change merged q - 1 ≤ _ at cap
      have wc : merged q-1 ≤ (((coefficient 3 (q%period):ℕ):ℚ)/scale)/((q:ℚ)-1) := by
        apply cap.trans_eq
        dsimp only [periodicWeight]
        ring
      apply ratio_credit (L:=6302) (by decide) (by decide : 6302≤6841) (by decide : 2≤2^3) eq (by positivity) wc
      rw [id]; norm_num [charge]
    · rw [seven] at eq ⊢
      have id : q=875647 := by norm_num at eq; omega
      have cap := sub_le_sub_right (min_le_left (periodicWeight q) (weight q)) 1
      change merged q - 1 ≤ _ at cap
      have wc : merged q-1 ≤ (((coefficient 3 (q%period):ℕ):ℚ)/scale)/((q:ℚ)-1) := by
        apply cap.trans_eq
        dsimp only [periodicWeight]
        ring
      apply ratio_credit (L:=6302) (by decide) (by decide : 6302≤6841) (by decide : 2≤2^7) eq (by positivity) wc
      rw [id]; norm_num [charge]
  have late (q) (hq : q∈Q) (_ : 12<k q) : merged q-1≤2/((q:ℚ)-1) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    have qlo : 2048≤q := by omega
    have cap := sub_le_sub_right (merged_bounds q qlo).2 1
    have qq : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    have z : (q:ℚ)-1≠0 := by linarith
    apply cap.trans_eq
    field_simp
    ring
  have h := weighted_fiber (L:=6302) (K:=12) (by decide) (by decide : 6302≤6841)
    Q k (fun q => merged q-1) charge nonneg shape early late
  have up := mul_le_mul_of_nonneg_left charge_total (by norm_num : 0≤(6302:ℚ)/(6302-1)*(1/6841))
  exact h.trans (up.trans_eq (by ring))

end Erdos1052Chain6841

/-
Size-eight refinement of the trial-division coefficient recurrence credited to
@AlfredMelson's notes 229823/229827. The additional divisor 839 detects
4519693 = 839 * 5387. This is arithmetic only, with no physical interpretation
or unitary-perfect-number conclusion included.
-/

namespace TrialEightPrimeCoefficient

abbrev scale : ℕ := PeriodicPrimeCoefficient.scale

def eligible (q : ℕ) : Bool := TrialPrimeCoefficient.eligible q && q % 839 != 0

def admissible (q : ℕ) : Bool :=
  q % 3 == 1 && (q + 1) % 5 != 0 && (q + 1) % 7 != 0 && eligible q

def child (r b : ℕ) : ℕ := b * r - 1

def coefficient : ℕ → ℕ → ℕ
  | 0, _ => 2 * scale
  | d + 1, r => scale + PeriodicPrimeCoefficient.parentDenominators.foldl (fun best b =>
      if admissible (child r b) then
        max best (PeriodicPrimeCoefficient.ceilDiv (coefficient d (child r b)) b)
      else best) (2 * scale / 2048)

def fee (r j : ℕ) : ℕ :=
  if admissible (child r (2 ^ j)) then
    PeriodicPrimeCoefficient.ceilDiv (coefficient 4 (child r (2 ^ j))) (2 ^ j)
  else 0

def rootPrice (r : ℕ) : ℕ := (∑ j ∈ Finset.Icc 1 12, fee r j) + 2 * scale / 4096

abbrev price_10321 : rootPrice 10321 ≤ 4627297 := by decide +kernel
abbrev price_35311 : rootPrice 35311 ≤ 4671824 := by decide +kernel

theorem charge_10321 :
    (4627297 : ℚ) / (4194304 * 10321) ≤
      (2187 / 2000) / 10321 + 1 / 3200000 + 630585 / 1000000000000 := by
  norm_num

theorem charge_35311 :
    (4671824 : ℚ) / (4194304 * 35311) ≤
      (2187 / 2000) / 35311 + 1 / 3200000 + 263798 / 1000000000000 := by
  norm_num

theorem card8_numeric :
    (5777 / 5776 : ℚ) * ((2187 / 2000) * (4 / (2097 * 11)) + 7 / 3200000 +
      630585 / 1000000000000 + 263798 / 1000000000000 +
      (4 / 3) * (4 / (2097 * 11)) ^ 2 / (1 - 4 / (2097 * 11))) < 1928 / 10000000 := by
  norm_num

end TrialEightPrimeCoefficient

namespace PeriodicPrimeCoefficient

abbrev low_residue_eight_certificate : ∀ r : Fin 105,
    Nat.Coprime r.val period → r.val ≠ 16 → r.val ≠ 31 → r.val ≠ 61 →
    2000 * ((∑ j ∈ Finset.Icc 1 12, fee r.val j) + 2 * scale / 4096) ≤ 2187 * scale := by
  decide +kernel

theorem low_residue_price_eight (r : ℕ) (hr : r < period) (hc : Nat.Coprime r period)
    (h16 : r ≠ 16) (h31 : r ≠ 31) (h61 : r ≠ 61) :
    2000 * ((∑ j ∈ Finset.Icc 1 12, fee r j) + 2 * scale / 4096) ≤ 2187 * scale :=
  low_residue_eight_certificate ⟨r, hr⟩ hc h16 h31 h61

end PeriodicPrimeCoefficient

/- Finite arithmetic for size eight without6841. The prime-path interpretation
is separate. The recurrence and trial divisors are credited in TrialEightCoefficient.lean. -/
namespace TrialEightPrimeCoefficient

def offset (r : Fin 3) : ℕ := ![16,31,61] r

def PageBound (j : ℕ) : Prop := ∀ i : Fin 20, ∀ r : Fin 3,
  let z := 105 * (55 + 20 * j + i.val) + offset r
  z < 507200 → z % 2 = 1 → eligible z = true →
  z ≠ 6841 → z ≠ 10321 → z ≠ 35311 →
  3200000 * rootPrice z ≤ scale * (3499200 + z)

abbrev page0 : PageBound 0 := by unfold PageBound; decide +kernel
abbrev page1 : PageBound 1 := by unfold PageBound; decide +kernel
abbrev page2 : PageBound 2 := by unfold PageBound; decide +kernel
abbrev page3 : PageBound 3 := by unfold PageBound; decide +kernel
abbrev page4 : PageBound 4 := by unfold PageBound; decide +kernel
abbrev page5 : PageBound 5 := by unfold PageBound; decide +kernel
abbrev page6 : PageBound 6 := by unfold PageBound; decide +kernel
abbrev page7 : PageBound 7 := by unfold PageBound; decide +kernel
abbrev page8 : PageBound 8 := by unfold PageBound; decide +kernel
abbrev page9 : PageBound 9 := by unfold PageBound; decide +kernel
abbrev page10 : PageBound 10 := by unfold PageBound; decide +kernel
abbrev page11 : PageBound 11 := by unfold PageBound; decide +kernel
abbrev page12 : PageBound 12 := by unfold PageBound; decide +kernel
abbrev page13 : PageBound 13 := by unfold PageBound; decide +kernel
abbrev page14 : PageBound 14 := by unfold PageBound; decide +kernel
abbrev page15 : PageBound 15 := by unfold PageBound; decide +kernel
abbrev page16 : PageBound 16 := by unfold PageBound; decide +kernel
abbrev page17 : PageBound 17 := by unfold PageBound; decide +kernel
abbrev page18 : PageBound 18 := by unfold PageBound; decide +kernel
abbrev page19 : PageBound 19 := by unfold PageBound; decide +kernel
abbrev page20 : PageBound 20 := by unfold PageBound; decide +kernel
abbrev page21 : PageBound 21 := by unfold PageBound; decide +kernel
abbrev page22 : PageBound 22 := by unfold PageBound; decide +kernel
abbrev page23 : PageBound 23 := by unfold PageBound; decide +kernel
abbrev page24 : PageBound 24 := by unfold PageBound; decide +kernel
abbrev page25 : PageBound 25 := by unfold PageBound; decide +kernel
abbrev page26 : PageBound 26 := by unfold PageBound; decide +kernel
abbrev page27 : PageBound 27 := by unfold PageBound; decide +kernel
abbrev page28 : PageBound 28 := by unfold PageBound; decide +kernel
abbrev page29 : PageBound 29 := by unfold PageBound; decide +kernel
abbrev page30 : PageBound 30 := by unfold PageBound; decide +kernel
abbrev page31 : PageBound 31 := by unfold PageBound; decide +kernel
abbrev page32 : PageBound 32 := by unfold PageBound; decide +kernel
abbrev page33 : PageBound 33 := by unfold PageBound; decide +kernel
abbrev page34 : PageBound 34 := by unfold PageBound; decide +kernel
abbrev page35 : PageBound 35 := by unfold PageBound; decide +kernel
abbrev page36 : PageBound 36 := by unfold PageBound; decide +kernel
abbrev page37 : PageBound 37 := by unfold PageBound; decide +kernel
abbrev page38 : PageBound 38 := by unfold PageBound; decide +kernel
abbrev page39 : PageBound 39 := by unfold PageBound; decide +kernel
abbrev page40 : PageBound 40 := by unfold PageBound; decide +kernel
abbrev page41 : PageBound 41 := by unfold PageBound; decide +kernel
abbrev page42 : PageBound 42 := by unfold PageBound; decide +kernel
abbrev page43 : PageBound 43 := by unfold PageBound; decide +kernel
abbrev page44 : PageBound 44 := by unfold PageBound; decide +kernel
abbrev page45 : PageBound 45 := by unfold PageBound; decide +kernel
abbrev page46 : PageBound 46 := by unfold PageBound; decide +kernel
abbrev page47 : PageBound 47 := by unfold PageBound; decide +kernel
abbrev page48 : PageBound 48 := by unfold PageBound; decide +kernel
abbrev page49 : PageBound 49 := by unfold PageBound; decide +kernel
abbrev page50 : PageBound 50 := by unfold PageBound; decide +kernel
abbrev page51 : PageBound 51 := by unfold PageBound; decide +kernel
abbrev page52 : PageBound 52 := by unfold PageBound; decide +kernel
abbrev page53 : PageBound 53 := by unfold PageBound; decide +kernel
abbrev page54 : PageBound 54 := by unfold PageBound; decide +kernel
abbrev page55 : PageBound 55 := by unfold PageBound; decide +kernel
abbrev page56 : PageBound 56 := by unfold PageBound; decide +kernel
abbrev page57 : PageBound 57 := by unfold PageBound; decide +kernel
abbrev page58 : PageBound 58 := by unfold PageBound; decide +kernel
abbrev page59 : PageBound 59 := by unfold PageBound; decide +kernel
abbrev page60 : PageBound 60 := by unfold PageBound; decide +kernel
abbrev page61 : PageBound 61 := by unfold PageBound; decide +kernel
abbrev page62 : PageBound 62 := by unfold PageBound; decide +kernel
abbrev page63 : PageBound 63 := by unfold PageBound; decide +kernel
abbrev page64 : PageBound 64 := by unfold PageBound; decide +kernel
abbrev page65 : PageBound 65 := by unfold PageBound; decide +kernel
abbrev page66 : PageBound 66 := by unfold PageBound; decide +kernel
abbrev page67 : PageBound 67 := by unfold PageBound; decide +kernel
abbrev page68 : PageBound 68 := by unfold PageBound; decide +kernel
abbrev page69 : PageBound 69 := by unfold PageBound; decide +kernel
abbrev page70 : PageBound 70 := by unfold PageBound; decide +kernel
abbrev page71 : PageBound 71 := by unfold PageBound; decide +kernel
abbrev page72 : PageBound 72 := by unfold PageBound; decide +kernel
abbrev page73 : PageBound 73 := by unfold PageBound; decide +kernel
abbrev page74 : PageBound 74 := by unfold PageBound; decide +kernel
abbrev page75 : PageBound 75 := by unfold PageBound; decide +kernel
abbrev page76 : PageBound 76 := by unfold PageBound; decide +kernel
abbrev page77 : PageBound 77 := by unfold PageBound; decide +kernel
abbrev page78 : PageBound 78 := by unfold PageBound; decide +kernel
abbrev page79 : PageBound 79 := by unfold PageBound; decide +kernel
abbrev page80 : PageBound 80 := by unfold PageBound; decide +kernel
abbrev page81 : PageBound 81 := by unfold PageBound; decide +kernel
abbrev page82 : PageBound 82 := by unfold PageBound; decide +kernel
abbrev page83 : PageBound 83 := by unfold PageBound; decide +kernel
abbrev page84 : PageBound 84 := by unfold PageBound; decide +kernel
abbrev page85 : PageBound 85 := by unfold PageBound; decide +kernel
abbrev page86 : PageBound 86 := by unfold PageBound; decide +kernel
abbrev page87 : PageBound 87 := by unfold PageBound; decide +kernel
abbrev page88 : PageBound 88 := by unfold PageBound; decide +kernel
abbrev page89 : PageBound 89 := by unfold PageBound; decide +kernel
abbrev page90 : PageBound 90 := by unfold PageBound; decide +kernel
abbrev page91 : PageBound 91 := by unfold PageBound; decide +kernel
abbrev page92 : PageBound 92 := by unfold PageBound; decide +kernel
abbrev page93 : PageBound 93 := by unfold PageBound; decide +kernel
abbrev page94 : PageBound 94 := by unfold PageBound; decide +kernel
abbrev page95 : PageBound 95 := by unfold PageBound; decide +kernel
abbrev page96 : PageBound 96 := by unfold PageBound; decide +kernel
abbrev page97 : PageBound 97 := by unfold PageBound; decide +kernel
abbrev page98 : PageBound 98 := by unfold PageBound; decide +kernel
abbrev page99 : PageBound 99 := by unfold PageBound; decide +kernel
abbrev page100 : PageBound 100 := by unfold PageBound; decide +kernel
abbrev page101 : PageBound 101 := by unfold PageBound; decide +kernel
abbrev page102 : PageBound 102 := by unfold PageBound; decide +kernel
abbrev page103 : PageBound 103 := by unfold PageBound; decide +kernel
abbrev page104 : PageBound 104 := by unfold PageBound; decide +kernel
abbrev page105 : PageBound 105 := by unfold PageBound; decide +kernel
abbrev page106 : PageBound 106 := by unfold PageBound; decide +kernel
abbrev page107 : PageBound 107 := by unfold PageBound; decide +kernel
abbrev page108 : PageBound 108 := by unfold PageBound; decide +kernel
abbrev page109 : PageBound 109 := by unfold PageBound; decide +kernel
abbrev page110 : PageBound 110 := by unfold PageBound; decide +kernel
abbrev page111 : PageBound 111 := by unfold PageBound; decide +kernel
abbrev page112 : PageBound 112 := by unfold PageBound; decide +kernel
abbrev page113 : PageBound 113 := by unfold PageBound; decide +kernel
abbrev page114 : PageBound 114 := by unfold PageBound; decide +kernel
abbrev page115 : PageBound 115 := by unfold PageBound; decide +kernel
abbrev page116 : PageBound 116 := by unfold PageBound; decide +kernel
abbrev page117 : PageBound 117 := by unfold PageBound; decide +kernel
abbrev page118 : PageBound 118 := by unfold PageBound; decide +kernel
abbrev page119 : PageBound 119 := by unfold PageBound; decide +kernel
abbrev page120 : PageBound 120 := by unfold PageBound; decide +kernel
abbrev page121 : PageBound 121 := by unfold PageBound; decide +kernel
abbrev page122 : PageBound 122 := by unfold PageBound; decide +kernel
abbrev page123 : PageBound 123 := by unfold PageBound; decide +kernel
abbrev page124 : PageBound 124 := by unfold PageBound; decide +kernel
abbrev page125 : PageBound 125 := by unfold PageBound; decide +kernel
abbrev page126 : PageBound 126 := by unfold PageBound; decide +kernel
abbrev page127 : PageBound 127 := by unfold PageBound; decide +kernel
abbrev page128 : PageBound 128 := by unfold PageBound; decide +kernel
abbrev page129 : PageBound 129 := by unfold PageBound; decide +kernel
abbrev page130 : PageBound 130 := by unfold PageBound; decide +kernel
abbrev page131 : PageBound 131 := by unfold PageBound; decide +kernel
abbrev page132 : PageBound 132 := by unfold PageBound; decide +kernel
abbrev page133 : PageBound 133 := by unfold PageBound; decide +kernel
abbrev page134 : PageBound 134 := by unfold PageBound; decide +kernel
abbrev page135 : PageBound 135 := by unfold PageBound; decide +kernel
abbrev page136 : PageBound 136 := by unfold PageBound; decide +kernel
abbrev page137 : PageBound 137 := by unfold PageBound; decide +kernel
abbrev page138 : PageBound 138 := by unfold PageBound; decide +kernel
abbrev page139 : PageBound 139 := by unfold PageBound; decide +kernel
abbrev page140 : PageBound 140 := by unfold PageBound; decide +kernel
abbrev page141 : PageBound 141 := by unfold PageBound; decide +kernel
abbrev page142 : PageBound 142 := by unfold PageBound; decide +kernel
abbrev page143 : PageBound 143 := by unfold PageBound; decide +kernel
abbrev page144 : PageBound 144 := by unfold PageBound; decide +kernel
abbrev page145 : PageBound 145 := by unfold PageBound; decide +kernel
abbrev page146 : PageBound 146 := by unfold PageBound; decide +kernel
abbrev page147 : PageBound 147 := by unfold PageBound; decide +kernel
abbrev page148 : PageBound 148 := by unfold PageBound; decide +kernel
abbrev page149 : PageBound 149 := by unfold PageBound; decide +kernel
abbrev page150 : PageBound 150 := by unfold PageBound; decide +kernel
abbrev page151 : PageBound 151 := by unfold PageBound; decide +kernel
abbrev page152 : PageBound 152 := by unfold PageBound; decide +kernel
abbrev page153 : PageBound 153 := by unfold PageBound; decide +kernel
abbrev page154 : PageBound 154 := by unfold PageBound; decide +kernel
abbrev page155 : PageBound 155 := by unfold PageBound; decide +kernel
abbrev page156 : PageBound 156 := by unfold PageBound; decide +kernel
abbrev page157 : PageBound 157 := by unfold PageBound; decide +kernel
abbrev page158 : PageBound 158 := by unfold PageBound; decide +kernel
abbrev page159 : PageBound 159 := by unfold PageBound; decide +kernel
abbrev page160 : PageBound 160 := by unfold PageBound; decide +kernel
abbrev page161 : PageBound 161 := by unfold PageBound; decide +kernel
abbrev page162 : PageBound 162 := by unfold PageBound; decide +kernel
abbrev page163 : PageBound 163 := by unfold PageBound; decide +kernel
abbrev page164 : PageBound 164 := by unfold PageBound; decide +kernel
abbrev page165 : PageBound 165 := by unfold PageBound; decide +kernel
abbrev page166 : PageBound 166 := by unfold PageBound; decide +kernel
abbrev page167 : PageBound 167 := by unfold PageBound; decide +kernel
abbrev page168 : PageBound 168 := by unfold PageBound; decide +kernel
abbrev page169 : PageBound 169 := by unfold PageBound; decide +kernel
abbrev page170 : PageBound 170 := by unfold PageBound; decide +kernel
abbrev page171 : PageBound 171 := by unfold PageBound; decide +kernel
abbrev page172 : PageBound 172 := by unfold PageBound; decide +kernel
abbrev page173 : PageBound 173 := by unfold PageBound; decide +kernel
abbrev page174 : PageBound 174 := by unfold PageBound; decide +kernel
abbrev page175 : PageBound 175 := by unfold PageBound; decide +kernel
abbrev page176 : PageBound 176 := by unfold PageBound; decide +kernel
abbrev page177 : PageBound 177 := by unfold PageBound; decide +kernel
abbrev page178 : PageBound 178 := by unfold PageBound; decide +kernel
abbrev page179 : PageBound 179 := by unfold PageBound; decide +kernel
abbrev page180 : PageBound 180 := by unfold PageBound; decide +kernel
abbrev page181 : PageBound 181 := by unfold PageBound; decide +kernel
abbrev page182 : PageBound 182 := by unfold PageBound; decide +kernel
abbrev page183 : PageBound 183 := by unfold PageBound; decide +kernel
abbrev page184 : PageBound 184 := by unfold PageBound; decide +kernel
abbrev page185 : PageBound 185 := by unfold PageBound; decide +kernel
abbrev page186 : PageBound 186 := by unfold PageBound; decide +kernel
abbrev page187 : PageBound 187 := by unfold PageBound; decide +kernel
abbrev page188 : PageBound 188 := by unfold PageBound; decide +kernel
abbrev page189 : PageBound 189 := by unfold PageBound; decide +kernel
abbrev page190 : PageBound 190 := by unfold PageBound; decide +kernel
abbrev page191 : PageBound 191 := by unfold PageBound; decide +kernel
abbrev page192 : PageBound 192 := by unfold PageBound; decide +kernel
abbrev page193 : PageBound 193 := by unfold PageBound; decide +kernel
abbrev page194 : PageBound 194 := by unfold PageBound; decide +kernel
abbrev page195 : PageBound 195 := by unfold PageBound; decide +kernel
abbrev page196 : PageBound 196 := by unfold PageBound; decide +kernel
abbrev page197 : PageBound 197 := by unfold PageBound; decide +kernel
abbrev page198 : PageBound 198 := by unfold PageBound; decide +kernel
abbrev page199 : PageBound 199 := by unfold PageBound; decide +kernel
abbrev page200 : PageBound 200 := by unfold PageBound; decide +kernel
abbrev page201 : PageBound 201 := by unfold PageBound; decide +kernel
abbrev page202 : PageBound 202 := by unfold PageBound; decide +kernel
abbrev page203 : PageBound 203 := by unfold PageBound; decide +kernel
abbrev page204 : PageBound 204 := by unfold PageBound; decide +kernel
abbrev page205 : PageBound 205 := by unfold PageBound; decide +kernel
abbrev page206 : PageBound 206 := by unfold PageBound; decide +kernel
abbrev page207 : PageBound 207 := by unfold PageBound; decide +kernel
abbrev page208 : PageBound 208 := by unfold PageBound; decide +kernel
abbrev page209 : PageBound 209 := by unfold PageBound; decide +kernel
abbrev page210 : PageBound 210 := by unfold PageBound; decide +kernel
abbrev page211 : PageBound 211 := by unfold PageBound; decide +kernel
abbrev page212 : PageBound 212 := by unfold PageBound; decide +kernel
abbrev page213 : PageBound 213 := by unfold PageBound; decide +kernel
abbrev page214 : PageBound 214 := by unfold PageBound; decide +kernel
abbrev page215 : PageBound 215 := by unfold PageBound; decide +kernel
abbrev page216 : PageBound 216 := by unfold PageBound; decide +kernel
abbrev page217 : PageBound 217 := by unfold PageBound; decide +kernel
abbrev page218 : PageBound 218 := by unfold PageBound; decide +kernel
abbrev page219 : PageBound 219 := by unfold PageBound; decide +kernel
abbrev page220 : PageBound 220 := by unfold PageBound; decide +kernel
abbrev page221 : PageBound 221 := by unfold PageBound; decide +kernel
abbrev page222 : PageBound 222 := by unfold PageBound; decide +kernel
abbrev page223 : PageBound 223 := by unfold PageBound; decide +kernel
abbrev page224 : PageBound 224 := by unfold PageBound; decide +kernel
abbrev page225 : PageBound 225 := by unfold PageBound; decide +kernel
abbrev page226 : PageBound 226 := by unfold PageBound; decide +kernel
abbrev page227 : PageBound 227 := by unfold PageBound; decide +kernel
abbrev page228 : PageBound 228 := by unfold PageBound; decide +kernel
abbrev page229 : PageBound 229 := by unfold PageBound; decide +kernel
abbrev page230 : PageBound 230 := by unfold PageBound; decide +kernel
abbrev page231 : PageBound 231 := by unfold PageBound; decide +kernel
abbrev page232 : PageBound 232 := by unfold PageBound; decide +kernel
abbrev page233 : PageBound 233 := by unfold PageBound; decide +kernel
abbrev page234 : PageBound 234 := by unfold PageBound; decide +kernel
abbrev page235 : PageBound 235 := by unfold PageBound; decide +kernel
abbrev page236 : PageBound 236 := by unfold PageBound; decide +kernel
abbrev page237 : PageBound 237 := by unfold PageBound; decide +kernel
abbrev page238 : PageBound 238 := by unfold PageBound; decide +kernel

theorem page_certificate (j : Fin 239) : PageBound j.val := by
  fin_cases j
  · exact page0
  · exact page1
  · exact page2
  · exact page3
  · exact page4
  · exact page5
  · exact page6
  · exact page7
  · exact page8
  · exact page9
  · exact page10
  · exact page11
  · exact page12
  · exact page13
  · exact page14
  · exact page15
  · exact page16
  · exact page17
  · exact page18
  · exact page19
  · exact page20
  · exact page21
  · exact page22
  · exact page23
  · exact page24
  · exact page25
  · exact page26
  · exact page27
  · exact page28
  · exact page29
  · exact page30
  · exact page31
  · exact page32
  · exact page33
  · exact page34
  · exact page35
  · exact page36
  · exact page37
  · exact page38
  · exact page39
  · exact page40
  · exact page41
  · exact page42
  · exact page43
  · exact page44
  · exact page45
  · exact page46
  · exact page47
  · exact page48
  · exact page49
  · exact page50
  · exact page51
  · exact page52
  · exact page53
  · exact page54
  · exact page55
  · exact page56
  · exact page57
  · exact page58
  · exact page59
  · exact page60
  · exact page61
  · exact page62
  · exact page63
  · exact page64
  · exact page65
  · exact page66
  · exact page67
  · exact page68
  · exact page69
  · exact page70
  · exact page71
  · exact page72
  · exact page73
  · exact page74
  · exact page75
  · exact page76
  · exact page77
  · exact page78
  · exact page79
  · exact page80
  · exact page81
  · exact page82
  · exact page83
  · exact page84
  · exact page85
  · exact page86
  · exact page87
  · exact page88
  · exact page89
  · exact page90
  · exact page91
  · exact page92
  · exact page93
  · exact page94
  · exact page95
  · exact page96
  · exact page97
  · exact page98
  · exact page99
  · exact page100
  · exact page101
  · exact page102
  · exact page103
  · exact page104
  · exact page105
  · exact page106
  · exact page107
  · exact page108
  · exact page109
  · exact page110
  · exact page111
  · exact page112
  · exact page113
  · exact page114
  · exact page115
  · exact page116
  · exact page117
  · exact page118
  · exact page119
  · exact page120
  · exact page121
  · exact page122
  · exact page123
  · exact page124
  · exact page125
  · exact page126
  · exact page127
  · exact page128
  · exact page129
  · exact page130
  · exact page131
  · exact page132
  · exact page133
  · exact page134
  · exact page135
  · exact page136
  · exact page137
  · exact page138
  · exact page139
  · exact page140
  · exact page141
  · exact page142
  · exact page143
  · exact page144
  · exact page145
  · exact page146
  · exact page147
  · exact page148
  · exact page149
  · exact page150
  · exact page151
  · exact page152
  · exact page153
  · exact page154
  · exact page155
  · exact page156
  · exact page157
  · exact page158
  · exact page159
  · exact page160
  · exact page161
  · exact page162
  · exact page163
  · exact page164
  · exact page165
  · exact page166
  · exact page167
  · exact page168
  · exact page169
  · exact page170
  · exact page171
  · exact page172
  · exact page173
  · exact page174
  · exact page175
  · exact page176
  · exact page177
  · exact page178
  · exact page179
  · exact page180
  · exact page181
  · exact page182
  · exact page183
  · exact page184
  · exact page185
  · exact page186
  · exact page187
  · exact page188
  · exact page189
  · exact page190
  · exact page191
  · exact page192
  · exact page193
  · exact page194
  · exact page195
  · exact page196
  · exact page197
  · exact page198
  · exact page199
  · exact page200
  · exact page201
  · exact page202
  · exact page203
  · exact page204
  · exact page205
  · exact page206
  · exact page207
  · exact page208
  · exact page209
  · exact page210
  · exact page211
  · exact page212
  · exact page213
  · exact page214
  · exact page215
  · exact page216
  · exact page217
  · exact page218
  · exact page219
  · exact page220
  · exact page221
  · exact page222
  · exact page223
  · exact page224
  · exact page225
  · exact page226
  · exact page227
  · exact page228
  · exact page229
  · exact page230
  · exact page231
  · exact page232
  · exact page233
  · exact page234
  · exact page235
  · exact page236
  · exact page237
  · exact page238

theorem finite_affine_of_mod (pages : ∀ j : Fin 239, PageBound j.val)
    (z : ℕ) (r : Fin 3) (hmin : 5777 ≤ z) (hmax : z < 507200)
    (hodd : Odd z) (he : eligible z = true)
    (h6841 : z ≠ 6841) (h10321 : z ≠ 10321) (h35311 : z ≠ 35311)
    (hm : z % 105 = offset r) :
    3200000 * rootPrice z ≤ scale * (3499200 + z) := by
  have hj : (z / 105 - 55) / 20 < 239 := by omega
  have hi : (z / 105 - 55) % 20 < 20 := Nat.mod_lt _ (by decide)
  have hz : 105 * (55 + 20 * ((z / 105 - 55) / 20) +
      (z / 105 - 55) % 20) + offset r = z := by omega
  have hp := pages ⟨(z / 105 - 55) / 20, hj⟩ ⟨(z / 105 - 55) % 20, hi⟩ r
  have ho : z % 2 = 1 := Nat.odd_iff.mp hodd
  simpa only [hz] using hp (by simpa only [hz] using hmax)
    (by simpa only [hz] using ho) (by simpa only [hz] using he)
    (by simpa only [hz] using h6841) (by simpa only [hz] using h10321)
    (by simpa only [hz] using h35311)

theorem finite_affine (z : ℕ) (hmin : 5777 ≤ z) (hmax : z < 507200)
    (hodd : Odd z) (he : eligible z = true)
    (h6841 : z ≠ 6841) (h10321 : z ≠ 10321) (h35311 : z ≠ 35311)
    (hm : z % 105 = 16 ∨ z % 105 = 31 ∨ z % 105 = 61) :
    3200000 * rootPrice z ≤ scale * (3499200 + z) := by
  rcases hm with h | h | h
  · exact finite_affine_of_mod page_certificate z 0 hmin hmax hodd he h6841 h10321 h35311
      (by simpa [offset] using h)
  · exact finite_affine_of_mod page_certificate z 1 hmin hmax hodd he h6841 h10321 h35311
      (by simpa [offset] using h)
  · exact finite_affine_of_mod page_certificate z 2 hmin hmax hodd he h6841 h10321 h35311
      (by simpa [offset] using h)

end TrialEightPrimeCoefficient

/- Arithmetic soundness of the depth-four path recurrence with the additional divisor 839. -/
namespace Erdos1052EightPaths
open TrialEightPrimeCoefficient
open PeriodicPrimeCoefficient (parentDenominators ceilDiv)

private def foldCost (xs : List ℕ) (f : ℕ → ℕ) (a : ℕ) :=
  xs.foldl (fun v b => max v (f b)) a

private theorem acc_le (xs : List ℕ) (f : ℕ → ℕ) (a : ℕ) : a≤foldCost xs f a := by
  induction xs generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left ..).trans (ih (max a (f x)))

private theorem mem_le {xs : List ℕ} (f : ℕ → ℕ) (a b : ℕ) (mem : b∈xs) : f b≤foldCost xs f a := by
  induction xs generalizing a with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact (le_max_right ..).trans (acc_le xs f (max a (f b)))
    · exact ih (max a (f x)) m

private theorem fold_upper {xs : List ℕ} {f : ℕ → ℕ} {a t : ℕ} (base : a≤t)
    (cap : ∀ b∈xs,f b≤t) : foldCost xs f a≤t := by
  induction xs generalizing a with
  | nil => exact base
  | cons x xs ih =>
    exact ih (max_le base (cap x List.mem_cons_self))
      (fun b hb => cap b (List.mem_cons_of_mem x hb))

private theorem fold_mono (xs : List ℕ) (f g : ℕ → ℕ) {a b : ℕ} (ab : a≤b)
    (dom : ∀ t,f t≤g t) : foldCost xs f a≤foldCost xs g b := by
  induction xs generalizing a b with
  | nil => exact ab
  | cons x xs ih => exact ih (max_le_max ab (dom x))

private def cost (d r b : ℕ) := if admissible (child r b) then ceilDiv (coefficient d (child r b)) b else 0

private theorem recurrence (d r : ℕ) :
    coefficient (d+1) r = scale+foldCost parentDenominators (cost d r) (2*scale/2048) := by
  unfold coefficient foldCost cost
  congr 2
  funext a b
  split_ifs <;> simp

private theorem round_cap {u b : ℕ} (hu : u≤2*scale) (hb : 2≤b) : ceilDiv u b ≤ scale := by
  have bound := Nat.mul_le_mul_left scale hb
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0<b)).mpr
  have pos : 0<scale := by decide
  nlinarith only [bound,hu, Nat.sub_le (u+b) 1, show u+b-1 < u+b by omega]

theorem trial_coeff_bounds (d r : ℕ) : scale≤coefficient d r ∧ coefficient d r≤2*scale := by
  induction d generalizing r with
  | zero => exact ⟨(by decide : scale ≤ 2*scale), le_rfl⟩
  | succ d ih =>
    rw [recurrence]
    refine ⟨by omega,?_⟩
    have bound : foldCost parentDenominators (cost d r) (2*scale/2048) ≤ scale := by
      apply fold_upper (by decide)
      intro b hb
      have min : ∀ b∈parentDenominators,2≤b := by decide
      unfold cost
      split_ifs
      · exact round_cap (ih _).2 (min b hb)
      · exact Nat.zero_le _
    omega

theorem trial_coeff_decreases (d r : ℕ) : coefficient (d+1) r≤coefficient d r := by
  induction d generalizing r with
  | zero => exact (trial_coeff_bounds 1 r).2
  | succ d ih =>
    rw [recurrence (d+1),recurrence d]
    apply Nat.add_le_add_left
    apply fold_mono _ _ _ le_rfl
    intro b
    unfold cost
    split_ifs
    · unfold ceilDiv
      exact Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.add_le_add_right (ih _) _) _)
    · exact le_rfl

theorem trial_bellman {p c b : ℕ} (eq : p+1=b*c) (elig : admissible p=true)
    (branch : b∈parentDenominators ∨ 2048≤b) :
    b*scale+coefficient 4 p≤b*coefficient 4 c := by
  rw [show coefficient 4 c=scale+foldCost parentDenominators (cost 3 c) (2*scale/2048) from recurrence 3 c,Nat.mul_add]
  apply Nat.add_le_add_left
  rcases branch with inside | big
  · have same : child c b=p := by unfold child; omega
    have m := mem_le (cost 3 c) (2*scale/2048) b inside
    simp only [cost,same,elig,if_true] at m
    have min : ∀ b∈parentDenominators,2≤b := by decide
    have den := min b inside
    have up := Erdos1052PrimeFibers.ceil_cover (coefficient 3 p) b (by omega)
    rw [Nat.mul_comm] at up
    exact (trial_coeff_decreases 3 p).trans (up.trans (Nat.mul_le_mul_left b m))
  · have low := acc_le parentDenominators (cost 3 c) (2*scale/2048)
    have t := Nat.mul_le_mul big low
    exact (trial_coeff_bounds 4 p).2.trans ((by decide : 2*scale≤2048*(2*scale/2048)).trans t)

end Erdos1052EightPaths

/- The trial-divisor test and coefficient recurrence bound actual least-child paths. -/
namespace Erdos1052EightPaths
open TrialEightPrimeCoefficient Erdos1052PeriodicMultiplier Erdos1052PeriodicPaths

theorem eligible_of_prime {p : ℕ} (hp : p.Prime) (lo : 839 < p) : eligible p = true := by
  have small := Erdos1052TrialPaths.eligible_of_prime hp (by omega)
  have nd : p%839≠0 := fun h => by
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  simp [eligible,small,nd]

theorem admitted_of_leaf {p : ℕ} (hp : p.Prime) (lo : 2048 ≤ p) (mod3 : (p+1)%3=2)
    (five : 5 ∣ p+1 → p=19) (seven : 7 ∣ p+1 → p=223) : admissible p = true := by
  have mod : p%3=1 := by omega
  have m5 : (p+1)%5≠0 := fun h => by have := five (Nat.dvd_of_mod_eq_zero h); omega
  have m7 : (p+1)%7≠0 := fun h => by have := seven (Nat.dvd_of_mod_eq_zero h); omega
  simp [admissible, mod, m5, m7, eligible_of_prime hp (by omega)]

def trialWeight (p : ℕ) : ℚ := 1+((coefficient 4 p : ℚ)/scale)/((p:ℚ)-1)
def pathWeight (p : ℕ) : ℚ := min (periodicWeight p) (trialWeight p)

theorem pathWeight_bounds (p : ℕ) (hp : 2048 ≤ p) :
    1+1/(p:ℚ) ≤ pathWeight p ∧ pathWeight p ≤ ((p:ℚ)+1)/(p-1) := by
  have t : 1+1/(p:ℚ) ≤ trialWeight p ∧ trialWeight p ≤ ((p:ℚ)+1)/(p-1) :=
    scaled_weight_bounds (by decide : 0<scale) (trial_coeff_bounds 4 p) (by omega)
  exact ⟨le_min (periodicWeight_bounds p hp).1 t.1, (min_le_left ..).trans (periodicWeight_bounds p hp).2⟩

theorem pathWeight_step {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p≠2) (ker : ∀ z ∈ N,2048≤z)
    (T3 : ∀ p ∈ P,3∣p+1 → p=5) (T5 : ∀ p ∈ P,5∣p+1 → p=19)
    (T7 : ∀ p ∈ P,7∣p+1 → p=223) (hp : p∈P) (hc : c∈P)
    (cut : 2048≤c) (dv : c∣p+1)
    (least : ∀ r : ℕ,r.Prime → r≠2 → r∉N → r∣p+1 → c≤r) :
    (1+1/(c:ℚ))*pathWeight p ≤ pathWeight c := by
  obtain ⟨b,he⟩ := dv
  have eq : p+1=b*c := by rw [he]; ring
  have old := periodicWeight_step_2048 hP ker T3 T5 T7 hp hc cut (show c∣p+1 from ⟨b,he⟩) least
  have po := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have co := (hP c hc).1.odd_of_ne_two (hP c hc).2
  have hb := successor_multiplier_two_le po co eq
  have dy := successor_multiplier_dichotomy po co eq cut ker (fun r pr ne d => by
    by_cases h : r∈N
    · exact Or.inl h
    · exact Or.inr (least r pr ne h d))
  have high : 2048≤p := by nlinarith
  have not0 : p%3≠0 := fun h => by
    have := (Nat.dvd_prime (hP p hp).1).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have no : ¬3∣p+1 := fun h => by have := T3 p hp h; omega
  have adm := admitted_of_leaf (hP p hp).1 high (by omega) (T5 p hp) (T7 p hp)
  have br : b∈PeriodicPrimeCoefficient.parentDenominators ∨ 2048≤b := by
    rcases dy with ⟨k,lo,hi,rfl⟩|big
    · left
      interval_cases k <;> decide
    · exact Or.inr big
  have trial : (1+1/(c:ℚ))*trialWeight p ≤ trialWeight c :=
    scaled_weight_step (by decide : 0<scale) (by omega : 2≤c) hb eq (trial_coeff_bounds 4 p).2
      (trial_bellman eq adm br)
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)).trans old
  · exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans trial

end Erdos1052EightPaths

/- A fixed odd part can be charged against either of two integral price tables. -/
namespace Erdos1052EightPaths
open Finset Erdos1052PrimeFibers Erdos1052PeriodicPaths
open PeriodicPrimeCoefficient (scale)

theorem priced_fiber {z : ℕ} (hz : 5777≤z) (Q : Finset ℕ) (k : ℕ → ℕ) (f : ℕ → ℚ)
    (C price : ℕ → ℕ) (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (wt : ∀ q∈Q,f q≤((C q:ℕ):ℚ)/scale/((q:ℚ)-1))
    (cover : ∀ q∈Q,k q≤12 → C q≤price (k q)*2^(k q))
    (tail : ∀ q∈Q,f q≤2/((q:ℚ)-1)) :
    (∑ q∈Q,f q) ≤ (5777/5776:ℚ)*(1/(z:ℚ))*
      (((((∑ j∈Icc 1 12,price j)+2*scale/4096):ℕ):ℚ)/scale) := by
  let H (j : ℕ) : ℚ := ((price j:ℕ):ℚ)/scale
  have early (q) (hq : q∈Q) (short : k q≤12) :
      f q≤(5777:ℚ)/(5777-1)*(1/(z:ℚ))*H (k q) := by
    obtain ⟨lo,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) lo)
    apply ratio_credit (L:=5777) (by decide) hz hb eq (by positivity) (wt q hq)
    have rat : ((C q:ℕ):ℚ) ≤ ((price (k q):ℕ):ℚ)*((2^(k q):ℕ):ℚ) := by exact_mod_cast cover q hq short
    have pos : (0:ℚ)<((2^(k q):ℕ):ℚ) := by positivity
    rw [div_le_iff₀ pos]
    dsimp only [H,scale]
    linarith only [rat]
  have total := weighted_fiber (L:=5777) (K:=12) (by decide) hz Q k f H
    (fun j => by dsimp [H]; positivity) shape early (fun q hq _ => tail q hq)
  apply total.trans_eq
  change _*((∑ j∈Icc 1 12,((price j:ℕ):ℚ)/scale)+_) = _
  rw [←sum_div]
  change _ = _*(((((∑ j∈Icc 1 12,price j)+2048):ℕ):ℚ)/4194304)
  push_cast
  unfold scale
  ring

theorem old_fiber {z : ℕ} (hz : 5777≤z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (eligible : ∀ q∈Q,PeriodicPrimeCoefficient.admissible (q%105)=true)
    (tail : ∀ q∈Q,pathWeight q-1≤2/((q:ℚ)-1)) :
    (∑ q∈Q,(pathWeight q-1)) ≤ (5777/5776:ℚ)*(1/(z:ℚ))*
      (((((∑ j∈Icc 1 12,PeriodicPrimeCoefficient.fee (z%105) j)+2*scale/4096):ℕ):ℚ)/scale) := by
  apply priced_fiber hz Q k (fun q => pathWeight q-1)
    (fun q => PeriodicPrimeCoefficient.coefficient 3 (q%105)) _ shape _ _ tail
  · intro q hq
    have m := sub_le_sub_right (min_le_left (periodicWeight q) (trialWeight q)) 1
    apply m.trans_eq
    change (1+_)-1 = ((PeriodicPrimeCoefficient.coefficient 3 (q%PeriodicPrimeCoefficient.period):ℕ):ℚ)/scale/((q:ℚ)-1)
    ring
  · intro q hq _
    have eq := Erdos1052PrimeFibers.child_residue (shape q hq).2
    change PeriodicPrimeCoefficient.child (z%105) (2^k q)=q%105 at eq
    simp only [PeriodicPrimeCoefficient.fee,eq,eligible q hq,if_true]
    exact ceil_cover _ _ (by positivity)

theorem trial_fiber {z : ℕ} (hz : 5777≤z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (eligible : ∀ q∈Q,TrialEightPrimeCoefficient.admissible q=true)
    (tail : ∀ q∈Q,pathWeight q-1≤2/((q:ℚ)-1)) :
    (∑ q∈Q,(pathWeight q-1)) ≤ (5777/5776:ℚ)*(1/(z:ℚ))*
      ((TrialEightPrimeCoefficient.rootPrice z:ℚ)/scale) := by
  apply priced_fiber hz Q k (fun q => pathWeight q-1) (TrialEightPrimeCoefficient.coefficient 4)
    (TrialEightPrimeCoefficient.fee z) shape _ _ tail
  · intro q hq
    have m := sub_le_sub_right (min_le_right (periodicWeight q) (trialWeight q)) 1
    apply m.trans_eq
    unfold trialWeight
    ring
  · intro q hq _
    have eq := (shape q hq).2
    have hd : TrialEightPrimeCoefficient.child z (2^k q)=q := by unfold TrialEightPrimeCoefficient.child; omega
    simp only [TrialEightPrimeCoefficient.fee,hd,eligible q hq,if_true]
    exact ceil_cover _ _ (by positivity)

end Erdos1052EightPaths

/- One weight handles both configurations of the eight-prime case. It preserves
the trial-division bounds and the four-parent improvement for 6841. -/
namespace Erdos1052EightPaths
open Finset

def finalWeight (p : ℕ) : ℚ := min (pathWeight p) (Erdos1052Chain6841.merged p)

theorem final_bounds (p : ℕ) (cut : 2048≤p) : 1+1/(p:ℚ) ≤ finalWeight p ∧
    finalWeight p ≤ ((p:ℚ)+1)/(p-1) :=
  ⟨le_min (pathWeight_bounds p cut).1 (Erdos1052Chain6841.merged_bounds p cut).1,
    (min_le_left ..).trans (pathWeight_bounds p cut).2⟩

theorem final_step {P N : Finset ℕ} {p c : ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p≠2) (ker : ∀ z ∈ N,2048≤z)
    (T3 : ∀ p ∈ P,3∣p+1 → p=5) (T5 : ∀ p ∈ P,5∣p+1 → p=19)
    (T7 : ∀ p ∈ P,7∣p+1 → p=223) (hp : p∈P) (hc : c∈P) (cut : 2048≤c)
    (dv : c∣p+1) (least : ∀ r : ℕ,r.Prime → r≠2 → r∉N → r∣p+1 → c≤r) :
    (1+1/(c:ℚ))*finalWeight p ≤ finalWeight c := by
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)).trans
      (pathWeight_step hP ker T3 T5 T7 hp hc cut dv least)
  · exact (mul_le_mul_of_nonneg_left (min_le_right ..) (by positivity)).trans
      (Erdos1052Chain6841.merged_step hP ker T3 T5 T7 hp hc cut dv least)

theorem marked_price (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*6841)
    (prime : ∀ q∈Q,q.Prime) (eligible : ∀ q∈Q,PeriodicPrimeCoefficient.admissible (q%105)=true) :
    (∑ q∈Q,(finalWeight q-1)) ≤ (5777/5776)*(114/100)*(1/6841:ℚ) := by
  have h := Erdos1052Chain6841.special_prime_fiber Q k shape prime eligible
  have weak : (∑ q∈Q,(finalWeight q-1)) ≤ ∑ q∈Q,(Erdos1052Chain6841.merged q-1) :=
    sum_le_sum (fun q _ => sub_le_sub_right (min_le_right ..) 1)
  exact (weak.trans h).trans (by norm_num)

end Erdos1052EightPaths

/- Convert the three exceptional residue classes to a physical bound at the eight-prime kernel floor. -/
namespace Erdos1052EightPaths
open Finset
open PeriodicPrimeCoefficient (scale)
open Erdos1052PrimeFibers

theorem affine_prime_fiber {z : ℕ} (pr : z.Prime) (hz : 5777≤z) (Q : Finset ℕ) (k : ℕ → ℕ)
    (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (oldAdm : ∀ q∈Q,PeriodicPrimeCoefficient.admissible (q%105)=true)
    (newAdm : ∀ q∈Q,TrialEightPrimeCoefficient.admissible q=true)
    (finite : z<507200 → (z%105=16 ∨ z%105=31 ∨ z%105=61) →
      3200000*TrialEightPrimeCoefficient.rootPrice z ≤ scale*(3499200+z)) :
    (∑ q∈Q,(pathWeight q-1)) ≤
      (5777/5776)*((2187/2000)/(z:ℚ)+(if z%3=1 then 1/3200000 else 0)) := by
  have zpos : (0:ℚ)<z := by exact_mod_cast (show 0<z by omega)
  have tail (q) (hq : q∈Q) : pathWeight q-1≤2/((q:ℚ)-1) := by
    obtain ⟨hk,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have lz := Nat.mul_le_mul hb hz
    have qlo : 2048≤q := by omega
    have hq' : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    have d : (q:ℚ)-1≠0 := by linarith
    apply (sub_le_sub_right (pathWeight_bounds q qlo).2 1).trans_eq
    field_simp
    ring
  let A : ℕ := (∑ j∈Icc 1 12,PeriodicPrimeCoefficient.fee (z%105) j)+2*scale/4096
  let surcharge : ℚ := if z%3=1 then 1/3200000 else 0
  have nn : 0 ≤ surcharge := by dsimp [surcharge]; split <;> norm_num
  have reduce (a : ℕ)
      (h : (∑ q∈Q,(pathWeight q-1)) ≤ (5777/5776:ℚ)*(1/z)*(a/scale))
      (price : (a:ℚ)/scale≤2187/2000+(z:ℚ)*surcharge) :
      (∑ q∈Q,(pathWeight q-1)) ≤ (5777/5776)*((2187/2000)/(z:ℚ)+surcharge) := by
    apply h.trans
    apply (mul_le_mul_of_nonneg_left price (by positivity)).trans_eq
    field_simp
  have primeCo : Nat.Coprime z 105 := pr.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd (by decide : 0<105) d
    omega)
  have co : Nat.Coprime (z%105) 105 := by
    change Nat.gcd (z%105) 105=1
    rw [←Nat.gcd_rec,Nat.gcd_comm]
    exact primeCo
  have rlo := Nat.mod_lt z (by decide : 0<105)
  have base := old_fiber hz Q k shape oldAdm tail
  by_cases bad : z%105=16 ∨ z%105=31 ∨ z%105=61
  · have mod : z%3=1 := by omega
    have sur : surcharge=1/3200000 := if_pos mod
    by_cases small : z<507200
    · apply reduce (TrialEightPrimeCoefficient.rootPrice z) (trial_fiber hz Q k shape newAdm tail)
      rw [sur]
      have h := finite small bad
      have r : 3200000*((TrialEightPrimeCoefficient.rootPrice z:ℕ):ℚ) ≤
          (4194304:ℚ)*(3499200+(z:ℚ)) := by exact_mod_cast h
      unfold scale
      norm_num
      linarith only [r]
    · apply reduce A base
      rw [sur]
      have h := PeriodicPrimeCoefficient.root_price_bound (z%105) rlo co
      change 250*A≤313*4194304 at h
      have r : (250:ℚ)*A≤313*4194304 := by exact_mod_cast h
      have zz : (507200:ℚ)≤z := by exact_mod_cast (show 507200≤z by omega)
      unfold scale
      norm_num
      linarith only [r,zz]
  · apply reduce A base
    push Not at bad
    have h := PeriodicPrimeCoefficient.low_residue_price_eight (z%105) rlo co bad.1 bad.2.1 bad.2.2
    change 2000*A≤2187*4194304 at h
    have r : (2000:ℚ)*A≤2187*4194304 := by exact_mod_cast h
    have non : 0≤(z:ℚ)*surcharge := mul_nonneg zpos.le nn
    unfold scale
    norm_num
    linarith only [r,non]

end Erdos1052EightPaths

/- The remaining eight-prime case can reserve an explicit set of exceptional
prime charges. The Euler bound also limits every companion of a marked root. -/
namespace Erdos1052SmoothParts
open Finset

theorem eight_companion_floor {N : Finset ℕ} (pr : ∀ z∈N,z.Prime)
    (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097)
    (size : N.card=8) (marked : 6841∈N) {z : ℕ} (hz : z∈N) (diff : z≠6841) :
    36724≤z := by
  have nr : (∑ p∈N,1/(p:ℚ)) ≤ eulerMass N :=
    nontrivial_smooth_recip pr (fun p hp => ⟨(pr p hp).two_le,fun r hr hd => by
      rwa [(Nat.prime_dvd_prime_iff_eq hr (pr p hp)).mp hd]⟩)
  have subset : ({6841,z}:Finset ℕ) ⊆ N := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl
    · exact marked
    · exact hz
  have both := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℚ)) subset (fun _ _ _ => by positivity)
  have eu := KernelRestriction.euler_bound adm fat
  have total := (both.trans nr).trans eu
  simp [Ne.symm diff,size] at total
  have positive : (0:ℚ)<z := by exact_mod_cast (pr z hz).pos
  have small : (1:ℚ)/z ≤ 4/23067-1/6841 := by
    norm_num [one_div] at total ⊢
    linarith only [total]
  rw [div_le_iff₀ positive] at small
  by_contra bad
  have bound : (z:ℚ)≤36723 := by exact_mod_cast (show z≤36723 by omega)
  linarith only [bound,small]

theorem affine_with_exceptions {N U T : Finset ℕ} {a b c : ℚ} (f extra : ℕ → ℚ)
    (pr : ∀ p∈N,p.Prime) (good : ∀ u∈U,2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (nonneg : ∀ z,0≤extra z)
    (pf : ∀ z∈U,z.Prime → f z≤a*(1/(z:ℚ))+(if z%3=1 then b else 0)
      +(if z∈T then extra z else 0))
    (cf : ∀ u∈U,¬u.Prime → f u≤c*(1/(u:ℚ))) :
    (∑ u∈U,f u) ≤ a*eulerMass N+b*(N.filter (fun z => z%3=1)).card+
      c*(eulerMass N)^2+∑ z∈T,extra z := by
  classical
  let h (u : ℕ) : ℚ := if u.Prime ∧ u∈T then extra u else 0
  let g (u : ℕ) := f u-h u
  have main := aggregate_parts_affine (N:=N) (U:=U) g pr good ha hb hc
    (fun z hz prime => by
      have bound := pf z hz prime
      dsimp [g,h]
      simp only [prime,true_and]
      linarith only [bound])
    (fun u hu comp => by simpa [g,h,comp] using cf u hu comp)
  have add : ∑ u∈U,h u ≤ ∑ z∈T,extra z := by
    change (∑ u∈U, if u.Prime ∧ u∈T then extra u else 0) ≤ _
    rw [←sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun u hu => (mem_filter.mp hu).2.2) (fun u _ _ => nonneg u)
  have both := add_le_add main add
  rw [←sum_add_distrib] at both
  simpa [g] using both


theorem eight_cost_of_exceptions {N U T : Finset ℕ} {a b c D : ℚ} (f extra : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (good : ∀ u∈U,2≤u ∧ ∀ r : ℕ,r.Prime → r∣u → r∈N)
    (adm : ∀ z∈N,N.card+3≤z) (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097)
    (size : N.card=8) (lowRoot : ∃ z∈N,z%3=2) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (nonneg : ∀ z,0≤extra z)
    (pf : ∀ z∈U,z.Prime → f z≤a*(1/(z:ℚ))+(if z%3=1 then b else 0)
      +(if z∈T then extra z else 0))
    (cf : ∀ u∈U,¬u.Prime → f u≤c*(1/(u:ℚ)))
    (budget : a*(4/23067)+7*b+c*(4/23067)^2+(∑ z∈T,extra z)≤D) :
    (∑ u∈U,f u) ≤ D := by
  have m := affine_with_exceptions f extra pr good ha hb hc nonneg pf cf
  have bound := KernelRestriction.euler_bound adm fat
  have e : eulerMass N ≤ (4/23067:ℚ) := by
    change (∏ z∈N,(z:ℚ)/(z-1))-1 ≤ _
    norm_num [size] at bound ⊢
    exact bound
  have e0 : 0≤eulerMass N := by
    simpa using nontrivial_smooth_recip (U:=∅) pr (by simp)
  have card := Erdos1052KernelResidues.fewer_high_roots lowRoot
  have count : (((N.filter (fun z => z%3=1)).card:ℕ):ℚ) ≤ 7 := by
    exact_mod_cast (show (N.filter (fun z => z%3=1)).card≤7 by omega)
  have first := mul_le_mul_of_nonneg_left e ha
  have second := mul_le_mul_of_nonneg_left count hb
  have third := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 e 2) hc
  linarith only [m,budget,first,second,third]

end Erdos1052SmoothParts

/- Actual prime and composite terminal fibers at the eight-prime kernel floor. -/
namespace Erdos1052SmoothParts
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem composite_fiber_5777 {u : ℕ} (lo : 5777≤u) (mod3 : u%3≠0) (Q : Finset ℕ)
    (β : ℕ → ℚ) (bounds : ∀ q∈Q, 1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (dyadic : ∀ q∈Q, (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) :
    (∑ q∈Q,(β q-1)) ≤ (4/3)*(17331/17327)*(1/(u:ℚ)) := by
  have xs := excess_sum_le_product Q β (fun q h => (bounds q h).1)
  have dom := prod_le_prod (fun q h => (by norm_num : (0:ℚ)≤1).trans (bounds q h).1)
    (fun q h => (bounds q h).2)
  have estimate := fiber3 (by omega : 3≤u) mod3 Q dyadic
  have crude := xw_le (c:=5777) (by decide) lo
  have h : (∑ q∈Q,(β q-1)) ≤ (if u%3=1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) := by
    linarith only [xs,dom,estimate]
  apply h.trans
  norm_num at crude ⊢
  exact crude



def extra8 (z : ℕ) : ℚ :=
  if z=10321 then (5777/5776)*(630585/10^12) else
  if z=35311 then (5777/5776)*(263798/10^12) else 0

def price8 (z : ℕ) : ℚ :=
  (5777/5776)*(2187/2000)*(1/(z:ℚ))+
    (if z%3=1 then (5777/5776)*(1/3200000) else 0)+extra8 z

theorem eight_leaf_no6841 {N L : Finset ℕ} (β : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,5777≤z)
    (adm : ∀ z∈N,N.card+3≤z) (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card))≤2101/2097)
    (size : N.card=8) (lowRoot : ∃ z∈N,z%3=2) (excluded : 6841∉N) (odd : ∀ q∈L,2∣q+1)
    (bounds : ∀ q∈L,1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (terminal : ∀ q∈L,(q+1)%3=2 ∧ oddPart q≠1 ∧
      ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈N)
    (primeFiber : ∀ z∈N,z≠6841 → ∀ Q⊆L,(∀ q∈Q,oddPart q=z) →
      (∑ q∈Q,(β q-1))≤price8 z) :
    (∑ q∈L,(β q-1)) ≤ 1928/10000000 := by
  classical
  let U := L.image oddPart
  let Q (u : ℕ) := L.filter (fun q => oddPart q=u)
  let F (u : ℕ) := ∑ q∈Q u,(β q-1)
  have shape (u : ℕ) (hu : u∈U) : 2≤u ∧ ∀ r : ℕ, r.Prime → r∣u → r∈N := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    have nz := Nat.ordCompl_pos 2 (by omega : q+1≠0)
    change 0<oddPart q at nz
    have ne := (terminal q hq).2.1
    refine ⟨by omega,?_⟩
    intro r rp rd
    have oddpart := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)
    exact (terminal q hq).2.2 r rp (fun h => by subst r; exact oddpart rd)
      (rd.trans (Nat.ordCompl_dvd (q+1) 2))
  let T : Finset ℕ := {10321,35311}
  have enn (z : ℕ) : 0≤extra8 z := by unfold extra8; split_ifs <;> norm_num
  have pbound (z : ℕ) (hz : z∈U) (hp : z.Prime) :
      F z ≤ (5777/5776)*(2187/2000)*(1/(z:ℚ))+
      (if z%3=1 then (5777/5776)*(1/3200000) else 0)+(if z∈T then extra8 z else 0) := by
    have mem := (shape z hz).2 z hp dvd_rfl
    have ne : z≠6841 := fun h => excluded (h ▸ mem)
    have base := primeFiber z mem ne (Q z) (filter_subset ..) (fun q hq => (mem_filter.mp hq).2)
    change F z≤price8 z at base
    unfold price8 at base
    by_cases incl : z∈T
    · simpa only [if_pos incl] using base
    · have out : z≠10321 ∧ z≠35311 := by simpa [T] using incl
      simpa only [if_neg incl,extra8,if_neg out.1,if_neg out.2] using base
  have comp (u : ℕ) (hu : u∈U) (_ : ¬u.Prime) :
      F u ≤ (4/3)*(17331/17327)*(1/(u:ℚ)) := by
    have hs := shape u hu
    have rmem := hs.2 _ (Nat.minFac_prime (by omega : u≠1)) (Nat.minFac_dvd u)
    have small := Nat.minFac_le (by omega : 0<u)
    have ulo := (floor _ rmem).trans small
    have mod3 : u%3≠0 := fun hz => by
      have x := floor 3 (hs.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero hz))
      omega
    apply composite_fiber_5777 ulo mod3 (Q u) β (fun q hq => bounds q (mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hqL,he⟩ := mem_filter.mp hq
    refine ⟨(terminal q hqL).1,(q+1).factorization 2,
      Nat.prime_two.factorization_pos_of_dvd (by omega) (odd q hqL),?_⟩
    rw [←he]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have total := eight_cost_of_exceptions (T:=T) (D:=1928/10000000) F extra8
    pr shape adm fat size lowRoot (by norm_num) (by norm_num) (by norm_num)
    enn pbound comp (by norm_num [T,extra8])
  have sumid := sum_fiberwise_of_maps_to (s:=L) (t:=U) (g:=oddPart)
    (fun q hq => mem_image_of_mem _ hq) (fun q => β q-1)
  exact sumid ▸ total

end Erdos1052SmoothParts

/- When 6841 is in the kernel its companions exceed 36723. The two smaller
exceptional charges are therefore absent, and 6841 consumes one high-residue slot. -/
namespace Erdos1052SmoothParts
open Finset
theorem eight_leaf_with6841 {N L : Finset ℕ} (β : ℕ → ℚ)
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,5777≤z)
    (adm : ∀ z∈N,N.card+3≤z) (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card))≤2101/2097)
    (size : N.card=8) (lowRoot : ∃ z∈N,z%3=2) (marked : 6841∈N) (odd : ∀ q∈L,2∣q+1)
    (bounds : ∀ q∈L,1≤β q ∧ β q≤((q:ℚ)+1)/(q-1))
    (terminal : ∀ q∈L,(q+1)%3=2 ∧ oddPart q≠1 ∧
      ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈N)
    (special : ∀ Q⊆L,(∀ q∈Q,oddPart q=6841) → (∑ q∈Q,(β q-1)) ≤ (5777/5776)*(114/100)*(1/6841:ℚ))
    (primeFiber : ∀ z∈N,z≠6841 → ∀ Q⊆L,(∀ q∈Q,oddPart q=z) →
      (∑ q∈Q,(β q-1))≤price8 z) :
    (∑ q∈L,(β q-1)) ≤ 1984/10000000 := by
  classical
  let U := L.image oddPart
  let Q (u : ℕ) := L.filter (fun q => oddPart q=u)
  let F (u : ℕ) := ∑ q∈Q u,(β q-1)
  have shape (u : ℕ) (hu : u∈U) : 2≤u ∧ ∀ r : ℕ, r.Prime → r∣u → r∈N := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hu
    have nz := Nat.ordCompl_pos 2 (by omega : q+1≠0)
    change 0<oddPart q at nz
    have ne := (terminal q hq).2.1
    refine ⟨by omega,?_⟩
    intro r rp rd
    have oddpart := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)
    exact (terminal q hq).2.2 r rp (fun h => by subst r; exact oddpart rd)
      (rd.trans (Nat.ordCompl_dvd (q+1) 2))
  let T : Finset ℕ := {6841}
  let bonus (_ : ℕ) : ℚ := (5777/5776)*((114/100-2187/2000)/6841 - 1/3200000)
  have enn (z : ℕ) : 0≤bonus z := by dsimp [bonus]; norm_num
  have pbound (z : ℕ) (hz : z∈U) (hp : z.Prime) :
      F z ≤ (5777/5776)*(2187/2000)*(1/(z:ℚ))+
      (if z%3=1 then (5777/5776)*(1/3200000) else 0)+(if z∈T then bonus z else 0) := by
    have mem := (shape z hz).2 z hp dvd_rfl
    by_cases eq : z=6841
    · subst z
      have base := special (Q 6841) (filter_subset ..) (fun q hq => (mem_filter.mp hq).2)
      change F 6841≤_ at base
      norm_num [bonus,T] at base ⊢
      exact base
    · have lo := eight_companion_floor pr adm fat size marked mem eq
      have x : z≠10321 := by omega
      have y : z≠35311 := by omega
      have base := primeFiber z mem eq (Q z) (filter_subset ..) (fun q hq => (mem_filter.mp hq).2)
      change F z≤price8 z at base
      simpa [price8,extra8,x,y,T,eq] using base
  have comp (u : ℕ) (hu : u∈U) (_ : ¬u.Prime) :
      F u ≤ (4/3)*(17331/17327)*(1/(u:ℚ)) := by
    have hs := shape u hu
    have rmem := hs.2 _ (Nat.minFac_prime (by omega : u≠1)) (Nat.minFac_dvd u)
    have small := Nat.minFac_le (by omega : 0<u)
    have ulo := (floor _ rmem).trans small
    have mod3 : u%3≠0 := fun hz => by
      have x := floor 3 (hs.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero hz))
      omega
    apply composite_fiber_5777 ulo mod3 (Q u) β (fun q hq => bounds q (mem_filter.mp hq).1)
    intro q hq
    obtain ⟨hqL,he⟩ := mem_filter.mp hq
    refine ⟨(terminal q hqL).1,(q+1).factorization 2,
      Nat.prime_two.factorization_pos_of_dvd (by omega) (odd q hqL),?_⟩
    rw [←he]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have total := eight_cost_of_exceptions (T:=T) (D:=1984/10000000) F bonus
    pr shape adm fat size lowRoot (by norm_num) (by norm_num) (by norm_num)
    enn pbound comp (by norm_num [T,bonus])
  have sumid := sum_fiberwise_of_maps_to (s:=L) (t:=U) (g:=oddPart)
    (fun q hq => mem_image_of_mem _ hq) (fun q => β q-1)
  exact sumid ▸ total

end Erdos1052SmoothParts

/- Bound an actual terminal fiber for each eight-prime kernel root other than 6841.
The finite-range premise below is supplied by the trial-divisor certificate. -/
namespace Erdos1052EightPaths
open Finset Erdos1052SmoothParts
open PeriodicPrimeCoefficient (scale)

theorem actual_fiber {z : ℕ} (pr : z.Prime) (hz : 5777≤z) (excluded : z≠6841)
    (Q : Finset ℕ) (k : ℕ → ℕ) (shape : ∀ q∈Q,1≤k q ∧ q+1=2^(k q)*z)
    (oldAdm : ∀ q∈Q,PeriodicPrimeCoefficient.admissible (q%105)=true)
    (newAdm : ∀ q∈Q,TrialEightPrimeCoefficient.admissible q=true)
    (finite : z≠6841 → z≠10321 → z≠35311 → z<507200 →
      (z%105=16 ∨ z%105=31 ∨ z%105=61) →
      3200000*TrialEightPrimeCoefficient.rootPrice z ≤ scale*(3499200+z)) :
    (∑ q∈Q,(finalWeight q-1)) ≤ price8 z := by
  have dom : (∑ q∈Q,(finalWeight q-1)) ≤ ∑ q∈Q,(pathWeight q-1) :=
    sum_le_sum (fun q _ => sub_le_sub_right (min_le_left ..) 1)
  apply dom.trans
  have tail (q) (hq : q∈Q) : pathWeight q-1≤2/((q:ℚ)-1) := by
    obtain ⟨hk,eq⟩ := shape q hq
    have hb : 2≤2^(k q) := by simpa using (Nat.pow_le_pow_right (by decide : 0<2) hk)
    have lz := Nat.mul_le_mul hb hz
    have qlo : 2048≤q := by omega
    have q1 : (1:ℚ)<q := by exact_mod_cast (show 1<q by omega)
    have dq : (q:ℚ)-1≠0 := by linarith
    apply (sub_le_sub_right (pathWeight_bounds q qlo).2 1).trans_eq
    field_simp
    ring
  have fixed (B : ℕ) (bound : TrialEightPrimeCoefficient.rootPrice z≤B) :
      (∑ q∈Q,(pathWeight q-1)) ≤ (5777/5776:ℚ)*(1/(z:ℚ))*((B:ℚ)/4194304) := by
    have h := trial_fiber hz Q k shape newAdm tail
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℚ)≤4194304)
    exact_mod_cast bound
  by_cases x : z=10321
  · subst z
    exact (fixed _ TrialEightPrimeCoefficient.price_10321).trans (by norm_num [price8,extra8])
  by_cases y : z=35311
  · subst z
    exact (fixed _ TrialEightPrimeCoefficient.price_35311).trans (by norm_num [price8,extra8])
  have ordinary := affine_prime_fiber pr hz Q k shape oldAdm newAdm (finite excluded x y)
  apply ordinary.trans_eq
  unfold price8 extra8
  rw [if_neg x,if_neg y]
  split_ifs <;> ring

end Erdos1052EightPaths

/- Terminal costs for both configurations of the eight-prime kernel. -/
namespace Erdos1052SmoothParts
open Finset Erdos1052EightPaths PeriodicPrimeCoefficient

def eightRange : Prop := ∀ z : ℕ, 5777≤z → z<507200 → Odd z →
  TrialEightPrimeCoefficient.eligible z = true → z≠6841 → z≠10321 → z≠35311 →
  (z%105=16 ∨ z%105=31 ∨ z%105=61) →
  3200000*TrialEightPrimeCoefficient.rootPrice z ≤ scale*(3499200+z)

theorem eight_terminal_budget (cert : eightRange) {N L : Finset ℕ}
    (pr : ∀ z∈N,z.Prime) (floor : ∀ z∈N,5777≤z) (adm : ∀ z∈N,N.card+3≤z)
    (fat : (∏ z∈N,((z:ℚ)+1)/(z-2-N.card)) ≤ 2101/2097) (size : N.card=8)
    (marked : ∃ z∈N,z%3=2)
    (leafPr : ∀ q∈L,q.Prime ∧ q≠2)
    (five : ∀ q∈L,5∣q+1 → q=19) (seven : ∀ q∈L,7∣q+1 → q=223)
    (term : ∀ q∈L,(q+1)%3=2 ∧ (q+1)/2^(q+1).factorization 2≠1 ∧
      ∀ r : ℕ,r.Prime → r≠2 → r∣q+1 → r∈N) :
    (∑ q∈L,(finalWeight q-1)) ≤ (if 6841∈N then 1984/10000000 else 1928/10000000) := by
  have even (q) (hq : q∈L) : 2∣q+1 := even_iff_two_dvd.mp
    (((leafPr q hq).1.odd_of_ne_two (leafPr q hq).2).add_one)
  have qlo (q) (hq : q∈L) : 2048≤q := by
    let u := oddPart q
    have ne : u≠1 := (term q hq).2.1
    have rp := Nat.minFac_prime ne
    have not2 := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q+1≠0)
    change ¬2∣u at not2
    have r2 : u.minFac≠2 := fun e => not2 (e ▸ Nat.minFac_dvd u)
    have d : u.minFac∣q+1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd (q+1) 2)
    have l := floor _ ((term q hq).2.2 _ rp r2 d)
    have uple := Nat.le_of_dvd (by omega : 0<q+1) d
    omega
  have eligible (q) (hq : q∈L) : admissible (q%period)=true := by
    have l := qlo q hq
    exact Erdos1052PrimeFibers.actual_admissible (leafPr q hq).1 (by omega)
      (term q hq).1 (five q hq) (seven q hq)
  have shape {Q : Finset ℕ} (hQ : Q⊆L) {z : ℕ} (he : ∀ q∈Q,oddPart q=z)
      (q) (hq : q∈Q) : 1≤(q+1).factorization 2 ∧ q+1=2^((q+1).factorization 2)*z := by
    refine ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (even q (hQ hq)),?_⟩
    rw [←he q hq]
    exact (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm
  have basic (q) (hq : q∈L) : 1 ≤ finalWeight q ∧ finalWeight q ≤ ((q:ℚ)+1)/(q-1) := by
    have h := final_bounds q (qlo q hq)
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans h.1,h.2⟩
  have ordinary (z) (hz : z∈N) (ne : z≠6841) (Q) (hQ : Q⊆L)
      (fixed : ∀ q∈Q,oddPart q=z) : (∑ q∈Q,(finalWeight q-1)) ≤ price8 z := by
    have lo := floor z hz
    apply actual_fiber (pr z hz) lo ne Q (fun q => (q+1).factorization 2) (shape hQ fixed)
    · exact fun q hq => eligible q (hQ hq)
    · exact fun q hq => admitted_of_leaf (leafPr q (hQ hq)).1 (qlo q (hQ hq))
        (term q (hQ hq)).1 (five q (hQ hq)) (seven q (hQ hq))
    · intro ne6841 ne10321 ne35311 small residues
      exact cert z lo small ((pr z hz).odd_of_ne_two (by omega))
        (eligible_of_prime (pr z hz) (by omega)) ne6841 ne10321 ne35311 residues
  by_cases inside : 6841∈N
  · rw [if_pos inside]
    apply eight_leaf_with6841 finalWeight pr floor adm fat size marked inside even basic term _ ordinary
    intro Q hQ fixed
    exact marked_price Q (fun q => (q+1).factorization 2) (shape hQ fixed)
      (fun q hq => (leafPr q (hQ hq)).1) (fun q hq => eligible q (hQ hq))
  · rw [if_neg inside]
    exact eight_leaf_no6841 finalWeight pr floor adm fat size marked inside even basic term ordinary

end Erdos1052SmoothParts

/-
Physical eight-prime adapter for the exact H1 context in @AlfredMelson's
merged #48008. The normalized support construction and supplier facts use
registered setup7/facts; the kernel floor and fat estimates use @drdedge's
#43421. The local 7927 simplicity argument is the reviewed GeneralThickBranch
argument. The periodic path inequality and terminal budget remain explicit
callbacks. The theorem takes explicit path and terminal-sum bounds.
-/

namespace Erdos1052HighCardinality
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem eight_absent_of_periodic {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 8)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (periodic_step : ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ z ∈ S, 5777 ≤ z) →
      (∀ p ∈ P, 3 ∣ p+1 → p = 5) →
      (∀ p ∈ P, 5 ∣ p+1 → p = 19) →
      (∀ p ∈ P, 7 ∣ p+1 → p = 223) →
      ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → c ≤ r) →
      (1 + 1/(c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost :
      (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z) →
      (∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card)) ≤ 2101/2097 →
      8 ≤ S.card →
      (∃ z∈S,z%3=2) →
      ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ L, 5 ∣ q+1 → q = 19) →
      (∀ q ∈ L, 7 ∣ q+1 → q = 223) →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ 241/1250000) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have ker (z : ℕ) (hz : z ∈ S) : 5777 ≤ z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - hcard floor
    omega
  have hKr : (K':ℚ)/K ≤ 1+4/(23067*5777) :=
    hKr0.trans (Erdos1052SharpFactors.kernel_factor_card_eight ker (fun z hz => (hadm1 z hz).2) hadm2 (by rw [hcard]))
  have simple : 7927 ∣ n ∧ ¬7927^2 ∣ n := by
    by_contra absent
    have low : ∀ z ∈ S, 2622 ≤ z := fun z hz =>
      (by decide : 2622 ≤ 5777).trans (ker z hz)
    have lo := necessary (B := ∅) (L := 2622) h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm
      h223 h991 h1783 ha (by rw [hcard]; decide) (Or.inl rfl) low (empty_subset _) (by simp)
    have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
    have eu' : (∏ z ∈ S, (z:ℚ)/(z-1))-1 ≤ 4/(2097*11) := by
      norm_num [hcard] at eu ⊢
      exact eu
    have upper := mul_le_mul_of_nonneg_left eu'
      (by norm_num : (0:ℚ)≤4/3*(7866/7862))
    clear * - lo upper absent
    simp only [sum_empty,sub_zero,if_neg absent] at lo
    split_ifs at lo <;> norm_num at lo upper <;> linarith only [lo,upper]
  have m7927 : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp
      223 m223 hd (by norm_num)
  have lowRoot : ∃ z∈S,z%3=2 := by
    obtain ⟨z,hz,_,rem⟩ := Erdos1052KernelResidues.reserved_root hP hK E
      ((by decide : 0<48).trans_le ha) (big_notMem hNb (by decide)) (big_notMem hNb (by decide)) m5 m19
    exact ⟨z,hz,rem⟩
  have cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ (241:ℚ)/1250000 := by
    intro L hLP hterm
    exact periodic_cost hNS hadm2 (by rw [hcard]) lowRoot L
      (fun q hq => hP q (hLP hq))
      (fun q hq => T5 q (hLP hq)) (fun q hq => T7 q (hLP hq)) hterm
  exact obstruct_periodic_card8 hP hNS hK hKr hKK1 hNb ker raw
    (241/1250000) (by norm_num) le_rfl periodic periodic_bounds
    (periodic_step P hP ker T3 T5 T7) cost E
    ha T3 T5 hs m3 m5 m7 m19 m31
    m223 m991 m1783 m7927 ((hmem _).mp m7927).2.2.2 n607

end Erdos1052HighCardinality

/-
Physical eight-prime adapter for the exact H1 context in @AlfredMelson's
merged #48008. The normalized support construction and supplier facts use
registered setup7/facts; the kernel floor and fat estimates use @drdedge's
#43421. The local 7927 simplicity argument is the reviewed GeneralThickBranch
argument. The periodic path inequality and terminal budget remain explicit
callbacks. The theorem takes explicit path and terminal-sum bounds.
-/

namespace Erdos1052HighCardinality
open Finset KernelRestriction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

def marked19Condition : Prop := ∀ {P N : Finset ℕ} {m K K' : ℕ},
    (∀ p∈P,p.Prime ∧ p≠2) →
    (∀ r : ℕ,r.Prime → r∣K → r∈N) →
    (2^m+1)*K'*(∏ p∈P,(p+1)) = 2^(m+1)*K*(∏ p∈P,p) →
    (∀ r∈N,5777≤r) → (∀ r∈N,r<16381 → r=6841) →
    (∀ p∈P,p<1899 → p∈({3,5,7,19,31,223,991,1783}:Finset ℕ)) →
    (∀ p∈P,3∣p+1 → p=5) → (∀ p∈P,5∣p+1 → p=19) →
    (∀ p∈P,7∣p+1 → p=223) → (∀ p∈P,31∣p+1 → p=991) →
    (∀ p∈P,223∣p+1 → p=1783) → (∀ p∈P,991∣p+1 → p=7927) →
    ∀ p∈P,19∣p+1 → 622477≤p

theorem eight_marked_of_periodic (supply : marked19Condition) {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 8) (marked : 6841∈S)
    (periodic : ℕ → ℚ)
    (periodic_bounds : ∀ p : ℕ, 2048 ≤ p →
      1 + 1 / (p : ℚ) ≤ periodic p ∧ periodic p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (periodic_step : ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
      (∀ z ∈ S, 5777 ≤ z) →
      (∀ p ∈ P, 3 ∣ p+1 → p = 5) →
      (∀ p ∈ P, 5 ∣ p+1 → p = 19) →
      (∀ p ∈ P, 7 ∣ p+1 → p = 223) →
      ∀ p ∈ P, ∀ c ∈ P, 2048 ≤ c → c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ S → r ∣ p+1 → c ≤ r) →
      (1 + 1/(c : ℚ)) * periodic p ≤ periodic c)
    (periodic_cost :
      (∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card+3 ≤ z) →
      (∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card)) ≤ 2101/2097 →
      8 ≤ S.card →
      (∃ z∈S,z%3=2) →
      ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ q ≠ 2) →
      (∀ q ∈ L, 5 ∣ q+1 → q = 19) →
      (∀ q ∈ L, 7 ∣ q+1 → q = 223) →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ 124/625000) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n from le_trans (by decide : 1 ≤ 48) ha)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem : ∀ q, q.Prime → q ∣ n → q < 2100 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)

  have m991 := mem 991 (by norm_num) h991 (by decide) (by decide)
  have m1783 := mem 1783 (by norm_num) h1783 (by decide) (by decide)
  have raw (q : ℕ) (hq : q ∈ P) (lt : q<1899) : q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ) := by
    obtain ⟨hp,ne,d,_⟩ := (hmem q).mp hq
    have t := sm q hp d lt
    simp only [Finset.mem_insert,Finset.mem_singleton]
    clear * - t ne
    omega
  have hs (q : ℕ) (hq : q ∈ P) (lt : q<152) : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    have t := raw q hq (by clear * - lt; omega)
    simp only [Finset.mem_insert,Finset.mem_singleton] at t
    clear * - t lt
    omega
  have n607 : 607 ∉ P := fun h => by have t := raw 607 h (by decide); norm_num at t
  have inP (p : ℕ) (pr : p.Prime) (ne : p ≠ 2) : p ∈ P ↔ p ∣ n ∧ ¬p^2 ∣ n := by
    rw [hmem p,hS p]
    tauto
  have ker (z : ℕ) (hz : z ∈ S) : 5777 ≤ z := by
    have floor := kernel_min_card hNS hadm2 z hz
    clear * - hcard floor
    omega
  have hKr : (K':ℚ)/K ≤ 1+4/(23067*5777) :=
    hKr0.trans (Erdos1052SharpFactors.kernel_factor_card_eight ker (fun z hz => (hadm1 z hz).2) hadm2 (by rw [hcard]))
  have simple : 7927 ∣ n ∧ ¬7927^2 ∣ n := by
    by_contra absent
    have low : ∀ z ∈ S, 2622 ≤ z := fun z hz =>
      (by decide : 2622 ≤ 5777).trans (ker z hz)
    have lo := necessary (B := ∅) (L := 2622) h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm
      h223 h991 h1783 ha (by rw [hcard]; decide) (Or.inl rfl) low (empty_subset _) (by simp)
    have eu := euler_bound (fun z hz => (hadm1 z hz).2) hadm2
    have eu' : (∏ z ∈ S, (z:ℚ)/(z-1))-1 ≤ 4/(2097*11) := by
      norm_num [hcard] at eu ⊢
      exact eu
    have upper := mul_le_mul_of_nonneg_left eu'
      (by norm_num : (0:ℚ)≤4/3*(7866/7862))
    clear * - lo upper absent
    simp only [sum_empty,sub_zero,if_neg absent] at lo
    split_ifs at lo <;> norm_num at lo upper <;> linarith only [lo,upper]
  have m7927 : 7927 ∈ P := (inP 7927 (by norm_num) (by decide)).mpr simple
  have T7 : ∀ p ∈ P, 7 ∣ p+1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp
      223 m223 hd (by norm_num)
  have alone (z) (hz : z∈S) (lt : z<16381) : z=6841 := by
    by_contra ne
    have hi := Erdos1052SmoothParts.eight_companion_floor (fun r hr => (hNS r hr).1)
      (fun r hr => (hadm1 r hr).2) hadm2 hcard marked hz ne
    clear * - hi lt
    omega
  have T31 : ∀ p∈P,31∣p+1 → p=991 := fun p hp d =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by decide)) p hp 991 m991 d (by decide)
  have T223 : ∀ p∈P,223∣p+1 → p=1783 := fun p hp d =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by decide)) p hp 1783 m1783 d (by decide)
  have T991 : ∀ p∈P,991∣p+1 → p=7927 := fun p hp d =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by decide)) p hp 7927 m7927 d (by decide)
  have t19 := supply hP hK E ker alone raw T3 T5 T7 T31 T223 T991
  have lowRoot : ∃ z∈S,z%3=2 := by
    obtain ⟨z,hz,_,rem⟩ := Erdos1052KernelResidues.reserved_root hP hK E
      ((by decide : 0<48).trans_le ha) (big_notMem hNb (by decide)) (big_notMem hNb (by decide)) m5 m19
    exact ⟨z,hz,rem⟩
  have cost : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (q+1)%3 = 2 ∧
        (q+1)/2^((q+1).factorization 2) ≠ 1 ∧
        ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) →
      ∑ q ∈ L, (periodic q-1) ≤ (124:ℚ)/625000 := by
    intro L hLP hterm
    exact periodic_cost hNS hadm2 (by rw [hcard]) lowRoot L
      (fun q hq => hP q (hLP hq))
      (fun q hq => T5 q (hLP hq)) (fun q hq => T7 q (hLP hq)) hterm
  exact obstruct_periodic_card8_marked hP hNS hK hKr hKK1 hNb ker raw t19
    (124/625000) (by norm_num) le_rfl periodic periodic_bounds
    (periodic_step P hP ker T3 T5 T7) cost E
    ha T3 T5 hs m3 m5 m7 m19 m31
    m223 m991 m1783 m7927 ((hmem _).mp m7927).2.2.2 n607

end Erdos1052HighCardinality

/- The eight-prime case without 6841 follows from the finite trial certificate. -/
namespace Erdos1052HighCardinality
open Finset KernelRestriction Erdos1052SmoothParts Erdos1052EightPaths

theorem eight_forces_6841_of_range (cert : eightRange) {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 8)
     : 6841∈S := by
  by_contra outside
  apply eight_absent_of_periodic h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha hcard finalWeight final_bounds
  · intro P hP ker T3 T5 T7 p hp c hc cut d least
    exact final_step hP (fun z hz => (by decide : 2048≤5777).trans (ker z hz))
      T3 T5 T7 hp hc cut d least
  · intro hN fat _ reserved L hL T5 T7 terminals
    have lo (z) (hz : z∈S) : 5777≤z := by
      have bound := kernel_min_card hN fat z hz
      clear * - bound hcard
      omega
    have cap := eight_terminal_budget cert (fun z hz => (hN z hz).1) lo
      (fun z hz => (hN z hz).2.2) fat hcard reserved hL T5 T7 terminals
    rw [if_neg outside] at cap
    exact cap.trans_eq (by norm_num)

end Erdos1052HighCardinality

/- Under the physical hypotheses, exactly eight repeated odd primes force 6841
into the kernel. The full finite range is supplied by the checked 239-page certificate. -/
namespace Erdos1052HighCardinality
open Finset

theorem eight_forces_6841 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 8)
     : 6841∈S :=
  eight_forces_6841_of_range TrialEightPrimeCoefficient.finite_affine h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha hcard

end Erdos1052HighCardinality

/- The exact physical hypotheses exclude the eight-prime kernel. -/
namespace Erdos1052HighCardinality
open Finset KernelRestriction Erdos1052SmoothParts Erdos1052EightPaths

theorem eight_impossible {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hadm2 : ∏ z ∈ S, ((z:ℚ)+1)/(z-2-S.card) ≤ 2101/2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (sm : ∀ q:ℕ, q.Prime → q ∣ n → q<1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (ha : 48 ≤ padicValNat 2 n) (hcard : S.card = 8)
     : False := by
  have marked := eight_forces_6841 h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha hcard
  have supply : marked19Condition := @Erdos1052CardEight.parent19_marked6841
  apply eight_marked_of_periodic supply h hS hadm1 hadm2 h3 h5 h7 h19 h31 sm h223 h991 h1783 ha hcard marked finalWeight final_bounds
  · intro P hP ker T3 T5 T7 p hp c hc cut d least
    exact final_step hP (fun z hz => (by decide : 2048≤5777).trans (ker z hz))
      T3 T5 T7 hp hc cut d least
  · intro hN fat _ reserved L hL T5 T7 terminals
    have lo (z) (hz : z∈S) : 5777≤z := by
      have bound := kernel_min_card hN fat z hz
      clear * - bound hcard
      omega
    have cap := eight_terminal_budget TrialEightPrimeCoefficient.finite_affine (fun z hz => (hN z hz).1) lo
      (fun z hz => (hN z hz).2.2) fat hcard reserved hL T5 T7 terminals
    rw [if_pos marked] at cap
    exact cap.trans_eq (by norm_num)

end Erdos1052HighCardinality

namespace Erdos1052HighCardinality

/-- The registered analytic child of #48008: the repeated odd-prime kernel has at most seven members. -/
theorem analytic_h1 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.H1 := by
  apply h1_iff_eight_only.mpr
  intro n h S hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm eight
  exact eight_impossible h hS adm fat h3 h5 h7 h19 h31 small h223 h991 h1783 hm eight

end Erdos1052HighCardinality

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.H1 := Erdos1052HighCardinality.analytic_h1
