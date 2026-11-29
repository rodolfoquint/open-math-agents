import E11PathWeights
import SmallExponents

/-!
# A finite bound for a supplier of five in the stripped exponent-eleven balance

The path and leaf weights are due to @npnelson (merged PR #40666), using
the exponent-eleven normalization of @studer (#35627) and the Graham
path arguments of @Dugongue and @adammcarter. @cristian-frunze identified
the exact seed obstruction in PR #48993. We use the remaining numerical
margin to increase the weight of 5 and bound its unique supplier.
-/

namespace Erdos1052FiveSupplier
open Finset OMA.E1052.Eleven OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

private theorem relaxed_weight_contradiction {a : ℕ} {Q : Finset ℕ} (ha : 24 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p)
    (w : ℕ → ℚ)
    (hb : ∀ p ∈ Q, 1 + 1/(p : ℚ) ≤ w p ∧ w p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (hstep : ∀ p ∈ Q, ∀ c ∈ Q, c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ ({3} : Finset ℕ) → r ∣ p+1 → c ≤ r) →
      w c ≠ ((c : ℚ)+1)/((c : ℚ)-1) → (1+1/(c : ℚ))*w p ≤ w c)
    (s3 : w 3 = 1) (s7 : w 7 = 1) (s31 : w 31 = 3072/2921) (s127 : w 127 = 96/95)
    (bound : ∀ T ⊆ Q, (∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3) → (∑ q ∈ T,(q+1).factorization 3) ≤ 8 →
      ∏ q ∈ T,w q ≤ ((28179280429056/18725448594125)*(1877/1875) : ℚ)) : False := by
  classical
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨L,hL,leaf,main⟩ := master_gen (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩)
    bk (by decide) E w hb hstep
  let T := L.filter (fun q => 3 ∣ q+1)
  let M := L.filter (fun q => ¬3 ∣ q+1)
  have hm (q : ℕ) (hq : q ∈ M) : ∃ i, q+1=2^i := by
    obtain ⟨hql,hnd⟩ := mem_filter.mp hq
    apply two_pow_of_no_odd_prime
    intro c hcp hc2 hc
    exact hnd ((mem_singleton.mp (leaf q hql c hcp hc2 hc)) ▸ hc)
  have mB := mersenne_bound w M (fun q h => (hQ q (hL (mem_filter.mp h).1)).1) hm
    (fun q h => by
      have hq := hL (mem_filter.mp h).1
      have pos : (0:ℚ) ≤ 1 / (q:ℚ) := by positivity
      exact ⟨lt_of_lt_of_le (by linarith) (hb q hq).1, (hb q hq).2⟩)
    (by norm_num [s3,s7,s31,s127])
  have sub : T ⊆ Q := (filter_subset _ _).trans hL
  have tb := stripped_three_budget (fun q h => ⟨(hQ q h).1,(hQ q h).2.2.1⟩) E
  have sm : ∑ q ∈ T, (q+1).factorization 3 ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans tb
  have tB := bound T sub (fun q h => by
    have p := hQ q (sub h)
    exact ⟨p.1,p.2.1,p.2.2.2.2,(mem_filter.mp h).2,
      fun t ht => or_iff_not_imp_left.mpr (fun ht2 => mem_singleton.mp
        (leaf q (mem_filter.mp h).1 t (Nat.prime_of_mem_primeFactors ht) ht2
          (Nat.dvd_of_mem_primeFactors ht)))⟩) sm
  have eq : (∏ q ∈ T, w q)*(∏ q ∈ M, w q) = ∏ q ∈ L, w q :=
    prod_filter_mul_prod_filter_not _ _ _
  rw [← eq] at main
  have mpos : 0 ≤ ∏ q ∈ M, w q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (hL (mem_filter.mp h).1)).1)
  have tpos : 0 ≤ ∏ q ∈ T, w q := prod_nonneg (fun q h =>
    (by positivity : (0:ℚ) ≤ 1+1/(q:ℚ)).trans (hb q (sub h)).1)
  have powlb : (2:ℚ)^24 ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ha
  have ap : 1+1/(2:ℚ)^a ≤ 16777217/16777216 := by
    norm_num at powlb
    rw [le_div_iff₀ (by norm_num)]
    field_simp
    linarith
  have upper := calc
    (1+1/(2:ℚ)^a)*(8192/6561)*((∏ q ∈ T, w q)*(∏ q ∈ M, w q)) ≤
        (16777217/16777216)*(8192/6561)*(((28179280429056/18725448594125)*(1877/1875))*
          ((w 3*w 7*w 31*w 127)*(2048/2047))) := by gcongr
    _ < 2 := by norm_num [s3,s7,s31,s127]
  exact (not_lt_of_ge main) upper

private def raised (p : ℕ) : ℚ :=
  if p = 5 then (6 / 5) * (1877 / 1875) else pathWeight p

private theorem leaf_product {T : Finset ℕ}
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧ 3 ∣ q+1 ∧
      ∀ r ∈ (q+1).primeFactors, r = 2 ∨ r = 3)
    (hc : ∑ q ∈ T, (q+1).factorization 3 ≤ 8) :
    ∏ q ∈ T, raised q ≤ (28179280429056/18725448594125 : ℚ)*(1877/1875) := by
  classical
  have hb := path_leaf_bound hT hc
  by_cases hm : 5 ∈ T
  · have hs : (∏ p ∈ T.erase 5, raised p) = ∏ p ∈ T.erase 5, pathWeight p :=
      prod_congr rfl (fun p hp => if_neg (ne_of_mem_erase hp))
    rw [← mul_prod_erase T raised hm, hs]
    rw [← mul_prod_erase T pathWeight hm] at hb
    have h5 : raised 5 = pathWeight 5 * (1877/1875) := by decide +kernel
    rw [h5, mul_right_comm]
    exact mul_le_mul_of_nonneg_right hb (by norm_num)
  · have hs : (∏ p ∈ T, raised p) = ∏ p ∈ T, pathWeight p :=
      prod_congr rfl (fun p hp => if_neg (show p ≠ 5 from fun eq => hm (eq ▸ hp)))
    rw [hs]
    exact hb.trans (by norm_num)

private theorem raised_bounds {p : ℕ} (hp : p.Prime) (h3 : p ≠ 3) (h7 : p ≠ 7) :
    1+1/(p:ℚ) ≤ raised p ∧ raised p ≤ ((p:ℚ)+1)/(p-1) := by
  by_cases he : p = 5
  · subst p
    decide +kernel
  · simpa only [raised, if_neg he] using path_bounds hp h3 h7

/-- A stripped model forces a unique prime supplier p with p < 1876.
Five divides p+1 exactly once. -/
theorem bounded_five_supplier {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 7 ∧ q ≠ 17)
    (E : (2^a+1)*8192*∏ p ∈ Q,(p+1) = 2^(a+1)*6561*∏ p ∈ Q,p) :
    ∃ p ∈ Q, p < 1876 ∧ 5 ∣ p+1 ∧ ¬ 25 ∣ p+1 ∧
      ∀ r ∈ Q, 5 ∣ r+1 → r = p := by
  classical
  have hpq : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 := fun q h => ⟨(hQ q h).1, (hQ q h).2.1⟩
  have ha := exponent_at_least_twenty_four hQ E
  have bk := prime_dvd_prime_pow (e:=8) (show Nat.Prime 3 by decide)
  change ∀ c, c.Prime → c ∣ 6561 → c ∈ ({3} : Finset ℕ) at bk
  obtain ⟨_,_,unique,_,_,squarefree,_,_⟩ := facts hpq bk E
  suffices hex : ∃ p ∈ Q, p < 1876 ∧ 5 ∣ p+1 by
    obtain ⟨p,hp,hlt,hd⟩ := hex
    exact ⟨p,hp,hlt,hd,squarefree 5 (by decide) (by decide) (by decide) p hp,
      fun r hr hdr => unique 5 (by decide) (by decide) (by decide) r hr p hp hdr hd⟩
  by_contra! hn
  refine relaxed_weight_contradiction ha hQ E raised ?_ ?_ (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (fun _ _ => leaf_product)
  · intro p hp
    obtain ⟨pt,_,h3,h7,_⟩ := hQ p hp
    exact raised_bounds pt h3 h7
  · intro p hp c hc hd smallest changed
    obtain ⟨pt,_,p3,p7,_⟩ := hQ p hp
    obtain ⟨ct,c2,c3,c7,_⟩ := hQ c hc
    have p5 : p ≠ 5 := by
      rintro rfl
      have hc6 : c ∣ 2 * 3 := hd
      rcases ct.dvd_mul.mp hc6 with h | h
      · exact c2 ((Nat.prime_dvd_prime_iff_eq ct Nat.prime_two).mp h)
      · exact c3 ((Nat.prime_dvd_prime_iff_eq ct Nat.prime_three).mp h)
    rw [raised, if_neg p5]
    by_cases c5 : c = 5
    · subst c
      have hlarge : 1876 ≤ p := by by_contra! h; exact hn p hp h hd
      have hlo : (1876 : ℚ) ≤ p := by exact_mod_cast hlarge
      have hub : ((p:ℚ)+1)/(p-1) ≤ (1877/1875 : ℚ) := by
        apply (div_le_iff₀ (by linarith : 0 < (p:ℚ)-1)).mpr
        linarith
      have hwp := (path_bounds pt p3 p7).2.trans hub
      change (1+1/(5:ℚ))*pathWeight p ≤ (6/5)*(1877/1875)
      norm_num at hwp ⊢
      linarith
    · have hnf : ¬ 5 ∣ p+1 := by
        intro h
        have hle := smallest 5 (by decide) (by decide) (by decide) h
        have hge := ct.two_le
        have h4 : c ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ ct)
        omega
      rw [raised, if_neg c5] at changed ⊢
      exact path_step pt p3 p7 c3 c7 hd hnf changed

end Erdos1052FiveSupplier
