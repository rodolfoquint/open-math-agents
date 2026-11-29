import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1
import Mathlib

/-!
# Counting smooth windows by bounded factorizations

For each positive integer t, count ordered triples of positive factors whose
product is t and whose entries are at most the integer square root of 2t.
The count is positive exactly when every prime divisor p of t satisfies
p² ≤ 2t. The product of the eighteen counts detects the same condition
at all shifts. A lower bound for its first moment together with an upper
bound for its second moment would imply the positive upper density asked
for in @scott-cmd11's merged reduction #64602. These analytic estimates
remain open.

This file also formalizes @bioneye’s strict-smoothness equivalence from
the project desk note #344552. At cutoff N, removing the original prime
restrictions costs at most 18*(289+3π(N)) centers. Moving from p² ≤ 2t to
p² ≤ t then costs at most 18*S*π(S), where S is the integer square root
of 2N. Both errors are sublinear. The prime-counting estimate uses
Mathlib’s Chebyshev bound. Related endpoint estimates for the sibling
hypothesis were formalized in PRs #73038 and #73042.

A separate divisor lemma shows how two distinct primes above the cube root
of N can certify a row in the upper half of [1,N). It also gives uniqueness
of the ordered medium-prime pair used in such a certificate.
-/

namespace Erdos396WindowMoments
open Finset

theorem positive_fraction {G : Finset ℕ} {N A K : ℕ} (w : ℕ → ℕ)
    (hN : 0 < N) (hA : 0 < A)
    (hm : N*A ≤ ∑ x ∈ G, w x) (hv : (∑ x ∈ G, (w x)^2) ≤ K*N*A^2) :
    N ≤ K*G.card := by
  have hs := sq_sum_le_card_mul_sum_sq (s := G) (f := w)
  have h := (Nat.pow_le_pow_left hm 2).trans (hs.trans (Nat.mul_le_mul_left G.card hv))
  have cancel : (N*A^2)*N ≤ (N*A^2)*(K*G.card) := by
    simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using h
  exact Nat.le_of_mul_le_mul_left cancel (by positivity)

theorem strict_window_target {G : Finset ℕ} {N A K : ℕ} (w : ℕ → ℕ)
    (hN : 0<N) (hA : 0<A) (hm : N*A ≤ ∑ x ∈ G, w x)
    (hv : (∑ x ∈ G,(w x)^2) ≤ K*N*A^2) :
    2*N < (2*K+1)*G.card := by
  have bound := positive_fraction w hN hA hm hv
  have hp : 0<G.card := by
    by_contra! hh
    have hz : G.card=0 := by omega
    rw [hz,mul_zero] at bound
    omega
  rw [add_mul,one_mul,mul_assoc]
  omega

end Erdos396WindowMoments

namespace Erdos396WindowCriterion
open Finset
open scoped Classical

noncomputable def centers (N : ℕ) : Finset ℕ := (range N).filter (fun m => 9 ≤ m ∧ m+9<N ∧
  ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → 17<p → 4*p≤N → p∣t → p^2≤2*t)

theorem frequent_centers (K : ℕ) (h : ∀ L : ℕ, ∃ N ≥ max L 1, ∃ A : ℕ, 0<A ∧
    ∃ w : ℕ → ℕ, N*A ≤ ∑ m ∈ centers N, w m ∧
      (∑ m ∈ centers N, (w m)^2) ≤ K*N*A^2) :
    ∃ C : ℕ, 2≤C ∧ ∀ L : ℕ, ∃ N ≥ L, 2*N < C*(centers N).card := by
  refine ⟨2*K+2,by omega,?_⟩
  intro L
  obtain ⟨N,hN,A,hA,w,hm,hv⟩ := h L
  have hn := (le_max_right L 1).trans hN
  have hs := Erdos396WindowMoments.strict_window_target w hn hA hm hv
  refine ⟨N,(le_max_left L 1).trans hN,?_⟩
  exact hs.trans_le (Nat.mul_le_mul_right _ (by omega))


theorem registered_from_moments (K : ℕ) (h : ∀ L : ℕ, ∃ N ≥ max L 1, ∃ A : ℕ, 0<A ∧
    ∃ w : ℕ → ℕ, N*A ≤ ∑ m ∈ centers N, w m ∧
      (∑ m ∈ centers N, (w m)^2) ≤ K*N*A^2) : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1.H1 := frequent_centers K h

end Erdos396WindowCriterion

namespace Erdos396WindowFactors
open Finset
open scoped Classical

def triples (t : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  let I := Icc 1 (Nat.sqrt (2*t))
  (I ×ˢ (I ×ˢ I)).filter fun v => v.1*v.2.1*v.2.2=t

def weight (m : ℕ) : ℕ := ∏ t ∈ Icc (m-8) (m+9), (triples t).card

def interior (N : ℕ) : Finset ℕ := (range N).filter fun m => 9 ≤ m ∧ m+9<N

theorem support {N m : ℕ} (hm : m ∈ interior N) (hw : weight m ≠ 0) :
    m ∈ Erdos396WindowCriterion.centers N := by
  obtain ⟨hmN,lo,hi⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨hmN,lo,hi,?_⟩
  intro t ht p hp _ _ hd
  have hn := (Finset.prod_ne_zero_iff.mp hw) t ht
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨hmul,he⟩ := Finset.mem_filter.mp hv
  obtain ⟨hx0,hyz⟩ := Finset.mem_product.mp hmul
  have hx := Finset.mem_Icc.mp hx0
  obtain ⟨hy,hz⟩ := Finset.mem_product.mp hyz
  rw [← he] at hd
  have bound : p ≤ Nat.sqrt (2*t) := by
    rcases hp.dvd_mul.mp hd with hxy | hzz
    · rcases hp.dvd_mul.mp hxy with hxx | hyy
      · exact (Nat.le_of_dvd hx.1 hxx).trans hx.2
      · have h := Finset.mem_Icc.mp hy
        exact (Nat.le_of_dvd h.1 hyy).trans h.2
    · have h := Finset.mem_Icc.mp hz
      exact (Nat.le_of_dvd h.1 hzz).trans h.2
  simpa only [pow_two] using Nat.le_sqrt.mp bound

theorem density_of_factor_moments (K : ℕ)
    (h : ∀ L : ℕ, ∃ N ≥ max L 1, ∃ A : ℕ, 0<A ∧
      N*A ≤ ∑ m ∈ interior N, weight m ∧
      (∑ m ∈ interior N, (weight m)^2) ≤ K*N*A^2) : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1.H1 := by
  apply Erdos396WindowCriterion.registered_from_moments K
  intro L
  obtain ⟨N,hn,A,ha,h1,h2⟩ := h L
  have sub : Erdos396WindowCriterion.centers N ⊆ interior N := by
    intro m hm
    obtain ⟨hmN,hl,hh,_⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hmN,hl,hh⟩
  have eq : (∑ m ∈ Erdos396WindowCriterion.centers N, weight m) = ∑ m ∈ interior N, weight m := by
    apply Finset.sum_subset sub
    intro m hm hnot
    by_contra hnonzero
    exact hnot (support hm hnonzero)
  refine ⟨N,hn,A,ha,weight,eq.symm ▸ h1,?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans h2

end Erdos396WindowFactors

namespace Erdos396TernarySmooth

/-- The integer packing bound also works strictly below (Y+1)^2. -/
theorem three_slots_of_list {Y : ℕ} (hY : 1 ≤ Y) (L : List ℕ)
    (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ Y) (hprod : L.prod < (Y+1)^2) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ Y ∧ 1 ≤ y ∧ y ≤ Y ∧
      1 ≤ z ∧ z ≤ Y ∧ L.prod = x*y*z := by
  have aux : ∀ k : ℕ, ∀ l : List ℕ, l.length = k →
      (∀ x ∈ l, 1 ≤ x ∧ x ≤ Y) → l.prod < (Y+1)^2 →
      ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ Y ∧ 1 ≤ y ∧ y ≤ Y ∧
        1 ≤ z ∧ z ≤ Y ∧ l.prod = x*y*z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro l hlen hb hn
      cases l with
      | nil => exact ⟨1,1,1,le_rfl,hY,le_rfl,hY,le_rfl,hY,by simp⟩
      | cons a l =>
        have ha := hb a (by simp)
        cases l with
        | nil => exact ⟨a,1,1,ha.1,ha.2,le_rfl,hY,le_rfl,hY,by simp⟩
        | cons b l =>
          have hbb := hb b (by simp)
          cases l with
          | nil => exact ⟨a,b,1,ha.1,ha.2,hbb.1,hbb.2,le_rfl,hY,by simp⟩
          | cons c l =>
            have hc := hb c (by simp)
            cases l with
            | nil => exact ⟨a,b,c,ha.1,ha.2,hbb.1,hbb.2,hc.1,hc.2,by simp [mul_assoc]⟩
            | cons d rest =>
              have hd := hb d (by simp)
              by_cases hab : a*b ≤ Y
              · have hshort : (a*b::c::d::rest).length < k := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have hbounds : ∀ x ∈ (a*b::c::d::rest), 1 ≤ x ∧ x ≤ Y := by
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hx
                  · exact ⟨Nat.mul_pos ha.1 hbb.1,hab⟩
                  · exact hb x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
                have heq : (a*b::c::d::rest).prod = (a::b::c::d::rest).prod := by
                  simp [List.prod_cons,mul_assoc]
                obtain ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,hxyz⟩ :=
                  ih _ hshort (a*b::c::d::rest) rfl hbounds (heq.trans_lt hn)
                exact ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,heq.symm.trans hxyz⟩
              · have hcd : c*d ≤ Y := by
                  by_contra hbad
                  have hrest : 1 ≤ rest.prod := List.one_le_prod fun x hx =>
                    (hb x (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr hx))))).1
                  have hfour : (a*b)*(c*d) ≤ (a::b::c::d::rest).prod := by
                    simpa [List.prod_cons,mul_assoc] using
                      (Nat.le_mul_of_pos_right ((a*b)*(c*d)) hrest)
                  have hpair : (Y+1)*(Y+1) ≤ (a*b)*(c*d) :=
                    Nat.mul_le_mul (by omega) (by omega)
                  nlinarith
                have hshort : (a::b::c*d::rest).length < k := by
                  simp only [List.length_cons] at hlen ⊢
                  omega
                have hbounds : ∀ x ∈ (a::b::c*d::rest), 1 ≤ x ∧ x ≤ Y := by
                  intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | rfl | rfl | hx
                  · exact ha
                  · exact hbb
                  · exact ⟨Nat.mul_pos hc.1 hd.1,hcd⟩
                  · exact hb x (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inr (Or.inr hx))))
                have heq : (a::b::c*d::rest).prod = (a::b::c::d::rest).prod := by
                  simp [List.prod_cons,mul_assoc]
                obtain ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,hxyz⟩ :=
                  ih _ hshort (a::b::c*d::rest) rfl hbounds (heq.trans_lt hn)
                exact ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,heq.symm.trans hxyz⟩
  exact aux L.length L rfl hL hprod

/-- The converse needs no square bound on n. -/
theorem prime_divisor_le_of_three_slots {n Y x y z : ℕ}
    (hx : 1 ≤ x) (hxY : x ≤ Y) (hy : 1 ≤ y) (hyY : y ≤ Y)
    (hz : 1 ≤ z) (hzY : z ≤ Y) (heq : n=x*y*z) :
    ∀ p : ℕ, p.Prime → p ∣ n → p ≤ Y := by
  intro p hp hd
  rw [heq] at hd
  rcases hp.dvd_mul.mp hd with hxy | hpz
  · rcases hp.dvd_mul.mp hxy with hpx | hpy
    · exact (Nat.le_of_dvd hx hpx).trans hxY
    · exact (Nat.le_of_dvd hy hpy).trans hyY
  · exact (Nat.le_of_dvd hz hpz).trans hzY

/-- Inclusive factor cutoff, with the stronger integer threshold n<(Y+1)^2. -/
theorem smooth_iff_three_slots_lt {n Y : ℕ} (hn : 1 ≤ n) (hbound : n < (Y+1)^2) :
    (∀ p : ℕ, p.Prime → p ∣ n → p ≤ Y) ↔
    ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ Y ∧ 1 ≤ y ∧ y ≤ Y ∧
      1 ≤ z ∧ z ≤ Y ∧ n=x*y*z := by
  constructor
  · intro hsmooth
    have hY : 1 ≤ Y := by nlinarith
    have hprod := Nat.prod_primeFactorsList (by omega : n ≠ 0)
    have hf : ∀ p ∈ n.primeFactorsList, 1 ≤ p ∧ p ≤ Y := by
      intro p hp
      exact ⟨Nat.pos_of_mem_primeFactorsList hp,
        hsmooth p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)⟩
    obtain ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,heq⟩ :=
      three_slots_of_list hY n.primeFactorsList hf (hprod.trans_lt hbound)
    exact ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,hprod.symm.trans heq⟩
  · rintro ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,heq⟩
    exact prime_divisor_le_of_three_slots hx hxY hy hyY hz hzY heq

/-- Inclusive prime-factor cutoff and inclusive square threshold, including n=1,Y=1. -/
theorem smooth_iff_three_slots {n Y : ℕ} (hn : 1 ≤ n) (hbound : n ≤ Y^2) :
    (∀ p : ℕ, p.Prime → p ∣ n → p ≤ Y) ↔
    ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ Y ∧ 1 ≤ y ∧ y ≤ Y ∧
      1 ≤ z ∧ z ≤ Y ∧ n=x*y*z :=
  smooth_iff_three_slots_lt (n := n) (Y := Y) hn
    (hbound.trans_lt (by simpa only [pow_two] using
      (Nat.mul_self_lt_mul_self_iff.mpr (Nat.lt_succ_self Y))))

/-- The same equivalence using the canonical finite prime support. -/
theorem primeFactors_iff_three_slots {n Y : ℕ} (hn : 1 ≤ n) (hbound : n ≤ Y^2) :
    (∀ p ∈ n.primeFactors, p ≤ Y) ↔
    ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ Y ∧ 1 ≤ y ∧ y ≤ Y ∧
      1 ≤ z ∧ z ≤ Y ∧ n=x*y*z := by
  rw [← smooth_iff_three_slots hn hbound]
  constructor
  · intro h p hp hd
    exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)
  · intro h p hp
    exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

/-- At the natural square-root cutoff no additional size premise is needed. -/
theorem sqrt_smooth_iff_three_slots {n : ℕ} (hn : 1 ≤ n) :
    (∀ p : ℕ, p.Prime → p ∣ n → p ≤ Nat.sqrt n) ↔
    ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ Nat.sqrt n ∧ 1 ≤ y ∧ y ≤ Nat.sqrt n ∧
      1 ≤ z ∧ z ≤ Nat.sqrt n ∧ n=x*y*z :=
  smooth_iff_three_slots_lt (Y := Nat.sqrt n) hn
    (by simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' n)

/-- For a strict prime/factor cutoff, the safe square threshold is also strict. -/
theorem strict_smooth_iff_three_slots {n Y : ℕ} (hn : 1 ≤ n) (hbound : n < Y^2) :
    (∀ p : ℕ, p.Prime → p ∣ n → p < Y) ↔
    ∃ x y z : ℕ, 1 ≤ x ∧ x < Y ∧ 1 ≤ y ∧ y < Y ∧
      1 ≤ z ∧ z < Y ∧ n=x*y*z := by
  have hY : 1 ≤ Y := by nlinarith
  have hi := smooth_iff_three_slots_lt (Y := Y-1) hn
    (show n < (Y-1+1)^2 by simpa only [Nat.sub_add_cancel hY] using hbound)
  constructor
  · intro hs
    obtain ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,heq⟩ := hi.mp
      (fun p hp hd => by have := hs p hp hd; omega)
    exact ⟨x,y,z,hx,by omega,hy,by omega,hz,by omega,heq⟩
  · rintro ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,heq⟩
    have hs := hi.mpr ⟨x,y,z,hx,by omega,hy,by omega,hz,by omega,heq⟩
    intro p hp hd
    have := hs p hp hd
    omega

end Erdos396TernarySmooth

namespace Erdos396WindowFactors
open Finset
open scoped Classical

/-- A positive row has a bounded ternary factorization exactly when every
prime divisor lies below its square-root-of-twice cutoff. -/
theorem triples_card_ne_zero_iff {t : ℕ} (ht : 0 < t) :
    (triples t).card ≠ 0 ↔
      ∀ p : ℕ, p.Prime → p ∣ t → p^2 ≤ 2*t := by
  classical
  have hbound : t < (Nat.sqrt (2*t)+1)^2 :=
    (show t ≤ 2*t by omega).trans_lt (by
      simpa only [Nat.succ_eq_add_one] using Nat.lt_succ_sqrt' (2*t))
  constructor
  · intro hn
    obtain ⟨⟨x,y,z⟩,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
    simp only [triples,mem_filter,mem_product,mem_Icc] at hv
    obtain ⟨⟨⟨hx,hxY⟩,⟨⟨hy,hyY⟩,⟨hz,hzY⟩⟩⟩,heq⟩ := hv
    intro p hp hd
    have hle := Erdos396TernarySmooth.prime_divisor_le_of_three_slots
      hx hxY hy hyY hz hzY heq.symm p hp hd
    simpa only [pow_two] using Nat.le_sqrt.mp hle
  · intro hs
    obtain ⟨x,y,z,hx,hxY,hy,hyY,hz,hzY,heq⟩ :=
      (Erdos396TernarySmooth.smooth_iff_three_slots_lt ht hbound).mp
      (fun p hp hd => Nat.le_sqrt.mpr (by simpa only [pow_two] using hs p hp hd))
    apply Nat.ne_of_gt
    apply Finset.card_pos.mpr
    refine ⟨(x,y,z),?_⟩
    simp only [triples,mem_filter,mem_product,mem_Icc]
    exact ⟨⟨⟨hx,hxY⟩,⟨⟨hy,hyY⟩,⟨hz,hzY⟩⟩⟩,heq.symm⟩

/-- The full eighteen-row product detects the genuine smooth-window predicate. -/
theorem weight_ne_zero_iff {m : ℕ} (hm : 9 ≤ m) :
    weight m ≠ 0 ↔
      ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → p^2 ≤ 2*t := by
  classical
  change (∏ t ∈ Icc (m-8) (m+9), (triples t).card) ≠ 0 ↔ _
  rw [Finset.prod_ne_zero_iff]
  apply forall₂_congr
  intro t ht
  have hpos : 0 < t := by have := (Finset.mem_Icc.mp ht).1; omega
  exact triples_card_ne_zero_iff hpos

/-- An exact finite support identity, with no prime cutoff or density limit. -/
theorem support_filter_eq (N : ℕ) :
    (interior N).filter (fun m => weight m ≠ 0) =
      (range N).filter (fun m => 9 ≤ m ∧ m+9<N ∧
        ∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ t → p^2 ≤ 2*t) := by
  classical
  ext m
  simp only [mem_filter,interior]
  constructor
  · rintro ⟨⟨hmN,hm,hhi⟩,hw⟩
    exact ⟨hmN,hm,hhi,(weight_ne_zero_iff hm).mp hw⟩
  · rintro ⟨hmN,hm,hhi,hw⟩
    exact ⟨⟨hmN,hm,hhi⟩,(weight_ne_zero_iff hm).mpr hw⟩

end Erdos396WindowFactors

namespace Erdos396MediumPrimePair

theorem cofactor_small {N t p q : ℕ} (ht : 0 < t) (htN : t < N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hmedium : N < p^3)
    (hpt : p ∣ t) (hqt : q ∣ t) :
    ∃ r : ℕ, 1 ≤ r ∧ r < p ∧ r^3 < N ∧ t=p*q*r := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
  obtain ⟨r,heq⟩ := hcop.mul_dvd_of_dvd_of_dvd hpt hqt
  have hr : 1 ≤ r := by
    by_contra! h
    have : r=0 := by omega
    rw [this,mul_zero] at heq
    omega
  have hrp : r < p := by
    by_contra! hpr
    have hmul : p*p*p ≤ p*q*r :=
      Nat.mul_le_mul (Nat.mul_le_mul_left p hpq.le) hpr
    have hpow : p^3 ≤ t := by
      calc
        p^3 = p*p*p := by ring
        _ ≤ p*q*r := hmul
        _ = t := heq.symm
    omega
  have hrq : r ≤ q := hrp.le.trans hpq.le
  have hmul : r*r*r ≤ p*q*r := Nat.mul_le_mul_right r (Nat.mul_le_mul hrp.le hrq)
  have hcube : r^3 ≤ t := by
    calc
      r^3 = r*r*r := by ring
      _ ≤ p*q*r := hmul
      _ = t := heq.symm
  exact ⟨r,hr,hrp,hcube.trans_lt htN,heq⟩

/-- The given primes are exactly the prime divisors above the cube-root cutoff. -/
theorem medium_divisors_exact {N t p q : ℕ} (ht : 0 < t) (htN : t < N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hmedium : N < p^3)
    (hpt : p ∣ t) (hqt : q ∣ t) :
    ∀ l : ℕ, l.Prime ∧ l ∣ t ∧ N < l^3 ↔ l=p ∨ l=q := by
  obtain ⟨r,hr,_,hrcube,heq⟩ := cofactor_small ht htN hp hq hpq hmedium hpt hqt
  intro l
  constructor
  · rintro ⟨hl,hlt,hlmedium⟩
    rw [heq] at hlt
    rcases hl.dvd_mul.mp hlt with hlpq | hlr
    · rcases hl.dvd_mul.mp hlpq with hlp | hlq
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl hp).mp hlp)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl hq).mp hlq)
    · have hle : l ≤ r := Nat.le_of_dvd hr hlr
      have hcube : l^3 ≤ r^3 := Nat.pow_le_pow_left hle 3
      omega
  · rintro (rfl | rfl)
    · exact ⟨hp,hpt,hmedium⟩
    · exact ⟨hq,hqt,hmedium.trans_le (Nat.pow_le_pow_left hpq.le 3)⟩

/-- Any increasing pair of such medium prime divisors is the same pair. -/
theorem unique_medium_pair {N t p q p' q' : ℕ} (ht : 0 < t) (htN : t < N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hmedium : N < p^3)
    (hpt : p ∣ t) (hqt : q ∣ t)
    (hp' : p'.Prime) (hq' : q'.Prime) (hpq' : p' < q') (hmedium' : N < p'^3)
    (hp't : p' ∣ t) (hq't : q' ∣ t) : p'=p ∧ q'=q := by
  have hclass := medium_divisors_exact ht htN hp hq hpq hmedium hpt hqt
  have h1 := (hclass p').mp ⟨hp',hp't,hmedium'⟩
  have h2 := (hclass q').mp ⟨hq',hq't,hmedium'.trans_le (Nat.pow_le_pow_left hpq'.le 3)⟩
  omega

/-- The two medium primes occur simply, even if the small cofactor is not squarefree. -/
theorem medium_valuations_one {N t p q : ℕ} (ht : 0 < t) (htN : t < N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hmedium : N < p^3)
    (hpt : p ∣ t) (hqt : q ∣ t) :
    t.factorization p=1 ∧ t.factorization q=1 := by
  obtain ⟨r,hr,hrp,_,heq⟩ := cofactor_small ht htN hp hq hpq hmedium hpt hqt
  have hr0 : r ≠ 0 := by omega
  have hqp : q.factorization p=0 := by
    rw [hq.factorization]
    exact Finsupp.single_eq_of_ne hpq.ne
  have hpq0 : p.factorization q=0 := Nat.factorization_eq_zero_of_lt hpq
  have hrp0 : r.factorization p=0 := Nat.factorization_eq_zero_of_lt hrp
  have hrq0 : r.factorization q=0 := Nat.factorization_eq_zero_of_lt (hrp.trans hpq)
  rw [heq,Nat.factorization_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr0,
    Nat.factorization_mul hp.ne_zero hq.ne_zero]
  have hpp1 : p.factorization p=1 := by simp [hp.factorization]
  have hqq1 : q.factorization q=1 := by simp [hq.factorization]
  simp only [Finsupp.add_apply,hqp,hpq0,hrp0,hrq0,hpp1,hqq1,zero_add,add_zero,and_self]

/-- Every prime divisor is no larger than the larger member of the medium pair. -/
theorem prime_divisor_le_upper {N t p q : ℕ} (ht : 0 < t) (htN : t < N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hmedium : N < p^3)
    (hpt : p ∣ t) (hqt : q ∣ t) :
    ∀ l : ℕ, l.Prime → l ∣ t → l ≤ q := by
  obtain ⟨r,hr,hrp,_,heq⟩ := cofactor_small ht htN hp hq hpq hmedium hpt hqt
  intro l hl hd
  rw [heq] at hd
  rcases hl.dvd_mul.mp hd with hpqdiv | hrdiv
  · rcases hl.dvd_mul.mp hpqdiv with hpdiv | hqdiv
    · exact ((Nat.le_of_dvd hp.pos hpdiv).trans hpq.le)
    · exact Nat.le_of_dvd hq.pos hqdiv
  · exact (Nat.le_of_dvd hr hrdiv).trans (hrp.le.trans hpq.le)

/-- A row in the upper half interval has the required square bound at every prime divisor. -/
theorem all_prime_squares_le_two_mul {N t p q : ℕ} (ht : 0 < t) (htN : t < N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hmedium : N < p^3)
    (hpt : p ∣ t) (hqt : q ∣ t) (hupper : q^2 ≤ N) (hhalf : N ≤ 2*t) :
    ∀ l : ℕ, l.Prime → l ∣ t → l^2 ≤ 2*t := by
  intro l hl hd
  have hlo := prime_divisor_le_upper ht htN hp hq hpq hmedium hpt hqt l hl hd
  exact (Nat.pow_le_pow_left hlo 2).trans (hupper.trans hhalf)

end Erdos396MediumPrimePair

namespace Erdos396CensoredDensity
open Filter
open scoped Topology

/-- The explicit finite censorship error is sublinear, in a division-free form. -/
theorem prime_counting_error_small (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C*(18*(289+3*Nat.primeCounting N)) ≤ N := by
  let K : ℝ := Real.log 4+1
  have hK : 0 < K := by
    have : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
    dsimp [K]
    linarith
  have hpi : ∀ᶠ N : ℕ in atTop,
      (Nat.primeCounting N : ℝ) ≤ K*(N:ℝ)/Real.log (N:ℝ) := by
    have hc := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))
    simpa [K] using hc
  have hl : ∀ᶠ N : ℕ in atTop,
      max 1 (108*(C:ℝ)*K) ≤ Real.log (N:ℝ) :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop _)
  have he : ∀ᶠ N : ℕ in atTop,
      C*(18*(289+3*Nat.primeCounting N)) ≤ N := by
    filter_upwards [hpi,hl,eventually_ge_atTop (10404*C)] with N hp hl hN
    have hlog : 0 < Real.log (N:ℝ) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hl)
    have hpi' := (le_div_iff₀ hlog).mp hp
    have hlog' : 108*(C:ℝ)*K ≤ Real.log (N:ℝ) := (le_max_right _ _).trans hl
    have hm := mul_le_mul_of_nonneg_left hlog' (show (0:ℝ) ≤ Nat.primeCounting N by positivity)
    have hprod : K*(108*(C:ℝ)*(Nat.primeCounting N:ℝ)) ≤ K*(N:ℝ) := by
      nlinarith only [hpi',hm]
    have hsmall : 108*(C:ℝ)*(Nat.primeCounting N:ℝ) ≤ (N:ℝ) :=
      le_of_mul_le_mul_left hprod hK
    have hbig : (10404:ℝ)*(C:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have hr : (C:ℝ)*(18*(289+3*(Nat.primeCounting N:ℝ))) ≤ (N:ℝ) := by
      nlinarith only [hsmall,hbig]
    exact_mod_cast hr
  exact eventually_atTop.mp he

/-- A sublinear finite error does not change positive upper density. -/
theorem positive_upper_density_iff {F G E : ℕ → ℕ}
    (hsub : ∀ N, F N ≤ G N) (hgap : ∀ N, G N ≤ F N+E N)
    (herror : ∀ C : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C*E N ≤ N) :
    (∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L, 2*N < C*G N) ↔
    (∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L, 2*N < C*F N) := by
  constructor
  · rintro ⟨C,hC,hd⟩
    obtain ⟨N₀,hE⟩ := herror C
    refine ⟨2*C,by omega,?_⟩
    intro L
    obtain ⟨N,hN,hcount⟩ := hd (max L N₀)
    have herr := hE N ((le_max_right _ _).trans hN)
    have hmul := Nat.mul_le_mul_left C (hgap N)
    refine ⟨N,(le_max_left _ _).trans hN,?_⟩
    nlinarith only [hcount,herr,hmul]
  · rintro ⟨C,hC,hd⟩
    refine ⟨C,hC,?_⟩
    intro L
    obtain ⟨N,hN,hm⟩ := hd L
    exact ⟨N,hN,hm.trans_le (Nat.mul_le_mul_left C (hsub N))⟩

end Erdos396CensoredDensity

namespace Erdos396CensoredSupport
set_option maxRecDepth 3000
open Finset
open scoped Classical
open Erdos396WindowFactors Erdos396WindowCriterion

@[irreducible] def censoredRows (N : ℕ) : Finset ℕ :=
  range 289 ∪ ((Icc 1 3) ×ˢ Nat.primesLE N).image (fun v => v.1*v.2)

theorem censoredRows_card_le (N : ℕ) :
    (censoredRows N).card ≤ 289+3*Nat.primeCounting N := by
  unfold censoredRows
  calc
    (range 289 ∪ ((Icc 1 3) ×ˢ Nat.primesLE N).image (fun v => v.1*v.2)).card ≤ (range 289).card +
        (((Icc 1 3) ×ˢ Nat.primesLE N).image (fun v => v.1*v.2)).card :=
      card_union_le _ _
    _ ≤ (range 289).card + ((Icc 1 3) ×ˢ Nat.primesLE N).card :=
      Nat.add_le_add_left (card_image_le) _
    _ = 289+3*Nat.primeCounting N := by simp

theorem lost_row_mem {N m t p : ℕ} (hm : m ∈ centers N)
    (ht : t ∈ Icc (m-8) (m+9)) (hp : p.Prime) (hd : p ∣ t)
    (hbad : 2*t < p^2) : t ∈ censoredRows N := by
  unfold censoredRows
  obtain ⟨_,hlo,hhi,hgood⟩ := mem_filter.mp hm
  obtain ⟨htlo,hthi⟩ := mem_Icc.mp ht
  have ht0 : 0 < t := by omega
  have htN : t < N := by omega
  by_cases hp17 : p ≤ 17
  · apply mem_union_left
    apply mem_range.mpr
    have hs := Nat.pow_le_pow_left hp17 2
    norm_num at hs
    omega
  · have h17 : 17 < p := by omega
    have h4 : N < 4*p := by
      by_contra! hh
      exact (not_le_of_gt hbad) (hgood t (mem_Icc.mpr ⟨htlo,hthi⟩) p hp h17 hh hd)
    obtain ⟨k,hk⟩ := hd
    have hk0 : 1 ≤ k := by
      by_contra! hh
      have hkz : k=0 := by omega
      rw [hkz,Nat.mul_zero] at hk
      omega
    have hk3 : k ≤ 3 := by
      by_contra! hh
      have hm := Nat.mul_le_mul_left p (show 4 ≤ k by omega)
      nlinarith
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨(k,p),mem_product.mpr ⟨mem_Icc.mpr ⟨hk0,hk3⟩,?_⟩,?_⟩
    · exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ht0 ⟨k,hk⟩).trans htN.le,hp⟩
    · simpa only [Nat.mul_comm] using hk.symm

theorem support_subset_centers (N : ℕ) :
    (interior N).filter (fun m => weight m ≠ 0) ⊆ centers N := by
  intro m hm
  obtain ⟨hi,hw⟩ := mem_filter.mp hm
  exact support hi hw

/-- Each failed row can contaminate at most eighteen possible centers. -/
theorem bad_centers_subset (N : ℕ) :
    centers N \ ((interior N).filter (fun m => weight m ≠ 0)) ⊆
      (censoredRows N).biUnion (fun t => Icc (t-9) (t+8)) := by
  intro m hm
  have hpair : m ∈ centers N ∧ m ∉ (interior N).filter (fun m => weight m ≠ 0) :=
    Finset.mem_sdiff.mp hm
  have hcenter := hpair.1
  have hnot := hpair.2
  have hmN : m ∈ range N := (mem_filter.mp hcenter).1
  have hlo : 9 ≤ m := (mem_filter.mp hcenter).2.1
  have hhi : m+9<N := (mem_filter.mp hcenter).2.2.1
  have hbad : ¬ (∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
      p.Prime → p ∣ t → p^2 ≤ 2*t) := by
    intro hs
    apply hnot
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hmN,hlo,hhi⟩,
      (weight_ne_zero_iff hlo).mpr hs⟩
  push Not at hbad
  let t := hbad.choose
  have ht : t ∈ Icc (m-8) (m+9) := hbad.choose_spec.1
  let p := hbad.choose_spec.2.choose
  have hp : p.Prime := hbad.choose_spec.2.choose_spec.1
  have hd : p ∣ t := hbad.choose_spec.2.choose_spec.2.1
  have hlost : 2*t < p^2 := hbad.choose_spec.2.choose_spec.2.2
  have htlo := (mem_Icc.mp ht).1
  have hthi := (mem_Icc.mp ht).2
  have hmi : m ∈ Icc (t-9) (t+8) := mem_Icc.mpr (by omega)
  exact (Finset.mem_biUnion (s := censoredRows N)
    (t := fun t => Icc (t-9) (t+8)) (b := m)).mpr
      ⟨t,lost_row_mem hcenter ht hp hd hlost,hmi⟩

theorem centers_card_le (N : ℕ) :
    (centers N).card ≤
      ((interior N).filter (fun m => weight m ≠ 0)).card +
        18*(289+3*Nat.primeCounting N) := by
  have hc : ((censoredRows N).biUnion (fun t => Icc (t-9) (t+8))).card ≤
      (censoredRows N).card*18 := by
    apply card_biUnion_le_card_mul
    intro t _
    rw [Nat.card_Icc]
    omega
  have hb := (card_le_card (bad_centers_subset N)).trans hc
  have hr := censoredRows_card_le N
  have ht := card_le_card_sdiff_add_card (s := centers N)
    (t := (interior N).filter (fun m => weight m ≠ 0))
  nlinarith

end Erdos396CensoredSupport

namespace Erdos396CensoredDensity
open Finset
open scoped Classical
open Erdos396WindowFactors Erdos396WindowCriterion

/-- The finite censored discrepancy is o(N), expressed with natural multipliers. -/
theorem support_error_small (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C*((centers N).card-
        ((interior N).filter (fun m => weight m ≠ 0)).card) ≤ N := by
  obtain ⟨N₀,hN⟩ := prime_counting_error_small C
  refine ⟨N₀,?_⟩
  intro N hn
  have hf := Erdos396CensoredSupport.centers_card_le N
  have he : (centers N).card-((interior N).filter (fun m => weight m ≠ 0)).card ≤
      18*(289+3*Nat.primeCounting N) := by omega
  exact (Nat.mul_le_mul_left C he).trans (hN N hn)

/-- Positive upper density for the registered windows is equivalent to
positive upper density of the actual nonzero factorization support. -/
theorem centers_iff_support :
    (∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L, 2*N < C*(centers N).card) ↔
    (∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L,
      2*N < C*((interior N).filter (fun m => weight m ≠ 0)).card) := by
  apply positive_upper_density_iff
    (E := fun N => 18*(289+3*Nat.primeCounting N))
  · intro N
    exact card_le_card (Erdos396CensoredSupport.support_subset_centers N)
  · exact Erdos396CensoredSupport.centers_card_le
  · exact prime_counting_error_small

/-- The native #64602.H1 is precisely the same positive-support problem. -/
theorem registered_iff_support :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1.H1 ↔
    (∃ C : ℕ, 2 ≤ C ∧ ∀ L : ℕ, ∃ N ≥ L,
      2*N < C*((interior N).filter (fun m => weight m ≠ 0)).card) :=
  centers_iff_support

end Erdos396CensoredDensity

namespace Erdos396StrictSupport
open Finset
open scoped Classical
open Erdos396WindowFactors

noncomputable def strictCenters (N : ℕ) : Finset ℕ :=
  (range N).filter (fun m => 9 ≤ m ∧ m+9<N ∧
    ∀ j ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ j → p^2 ≤ j)

noncomputable def looseCenters (N : ℕ) := (interior N).filter (fun m => weight m ≠ 0)

theorem strict_subset (N : ℕ) : strictCenters N ⊆ looseCenters N := by
  intro m hm
  obtain ⟨hr,hl,hu,hs⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hl,hu⟩,(weight_ne_zero_iff hl).mpr ?_⟩
  intro t ht p hp hd
  exact (hs t ht p hp hd).trans (by omega)

theorem relaxed_count (N : ℕ) :
    (looseCenters N).card ≤ (strictCenters N).card +
      18*(2*N).sqrt*Nat.primeCounting (2*N).sqrt := by
  classical
  let Y := (2*N).sqrt
  let P := Nat.primesLE Y
  let D := P ×ˢ (range Y ×ˢ range 18)
  let f (v : ℕ × ℕ × ℕ) := v.1*v.2.1+8-v.2.2
  have cover : looseCenters N ⊆ strictCenters N ∪ D.image f := by
    intro m hm
    by_cases good : m ∈ strictCenters N
    · exact mem_union_left _ good
    apply mem_union_right
    obtain ⟨hint,hw⟩ := mem_filter.mp hm
    obtain ⟨hmN,hm9,hend⟩ := mem_filter.mp hint
    have hbad : ¬ (∀ t ∈ Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p∣t → p^2≤t) :=
      fun hs => good (mem_filter.mpr ⟨hmN,hm9,hend,hs⟩)
    push Not at hbad
    obtain ⟨t,ht,p,hp,hd,large⟩ := hbad
    have cap := (weight_ne_zero_iff hm9).mp hw t ht p hp hd
    obtain ⟨lower,upper⟩ := mem_Icc.mp ht
    obtain ⟨k,hk⟩ := hd
    have kle : k<p := by
      apply Nat.lt_of_mul_lt_mul_left (a:=p)
      simpa only [←hk,pow_two] using large
    have py : p≤Y := Nat.le_sqrt.mpr (by rw [←pow_two]; omega)
    apply mem_image.mpr
    refine ⟨(p,k,t+8-m), mem_product.mpr ⟨?_,mem_product.mpr
      ⟨mem_range.mpr (kle.trans_le py),mem_range.mpr (show t+8-m < 18 by omega)⟩⟩,?_⟩
    · exact Nat.mem_primesLE.mpr ⟨py,hp⟩
    · change p*k+8-(t+8-m)=m
      omega
  calc
    _ ≤ (strictCenters N ∪ D.image f).card := card_le_card cover
    _ ≤ (strictCenters N).card + (D.image f).card := card_union_le _ _
    _ ≤ (strictCenters N).card + D.card := Nat.add_le_add_left card_image_le _
    _ = _ := by
      simp only [D,P,card_product,card_range,Nat.primesLE_card_eq_primeCounting]
      dsimp [Y]
      ring

/-- The square-root band costs o(N) centers, quantitatively for every multiplier. -/
theorem relaxation_error_small (C : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, C*(18*(2*N).sqrt*Nat.primeCounting (2*N).sqrt) ≤ N := by
  obtain ⟨T,ht⟩ := Erdos396CensoredDensity.prime_counting_error_small (2*C)
  refine ⟨T^2,?_⟩
  intro N hN
  let Y := (2*N).sqrt
  have hY : T≤Y := Nat.le_sqrt.mpr (by rw [←pow_two]; omega)
  have prime := ht Y hY
  have b : (2*C)*(18*Nat.primeCounting Y) ≤ Y :=
    (Nat.mul_le_mul_left (2*C) (Nat.mul_le_mul_left 18 (by omega :
      Nat.primeCounting Y ≤ 289+3*Nat.primeCounting Y))).trans prime
  have sq : Y*Y≤2*N := Nat.sqrt_le (2*N)
  have enough := (Nat.mul_le_mul_left Y b).trans sq
  have eq : Y*((2*C)*(18*Nat.primeCounting Y)) = 2*(C*(18*Y*Nat.primeCounting Y)) := by ring
  rw [eq] at enough
  change C*(18*Y*Nat.primeCounting Y) ≤ N
  omega

theorem positive_density_iff :
    (∃ C : ℕ, 2≤C ∧ ∀ L, ∃ N ≥ L, 2*N < C*(looseCenters N).card) ↔
    (∃ C : ℕ, 2≤C ∧ ∀ L, ∃ N ≥ L, 2*N < C*(strictCenters N).card) :=
  Erdos396CensoredDensity.positive_upper_density_iff
    (fun N => card_le_card (strict_subset N)) relaxed_count relaxation_error_small

end Erdos396StrictSupport

namespace Erdos396StrictSupport

theorem registered_iff_strict :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R2_H1_R2_H1_R1.H1 ↔
    ∃ C : ℕ, 2≤C ∧ ∀ L, ∃ N ≥ L, 2*N < C*(strictCenters N).card :=
  Erdos396CensoredDensity.registered_iff_support.trans positive_density_iff

end Erdos396StrictSupport
