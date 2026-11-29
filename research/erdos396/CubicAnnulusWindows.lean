import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Counting eighteen consecutive smooth numbers in cubic annuli

Fix positive integers G and K supplied by the theorem. Whenever
K*(Q+1)^G ≤ Y³, there are at least Q distinct centers m between Y³+9
and 2*Y³-9 for which every prime divisor p of every integer in [m-8,m+9]
satisfies 2*p³ ≤ Y.

The aligned monomial family is @sobrien032's Lean proof in merged
Left to Solve PR #52168, following Antal Balog and Trevor D. Wooley,
On strings of consecutive integers with no large prime factors,
https://doi.org/10.1017/S1446788700001750. We use that family at exponent
12, count consecutive parameters inside each annulus, and map them
injectively to the eighteen-term centers. The statement is the second
hypothesis of @betaww's proposed reduction in PR #80789. The positive
upper natural density in the separate PR #64602 remains open.
-/

namespace Erdos396CubicSeedWindows

/-- Arbitrary fixed power smoothness after removing the small-prime cutoff. -/
theorem power_family (L u : ℕ) (hL : 1 ≤ L) :
    ∃ A R : ℕ, 0 < A ∧ 0 < R ∧
    ∀ t : ℕ, L^u+L ≤ t →
      L^u+L ≤ A*t^R ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ L → ∀ p : ℕ,
        p.Prime → p ∣ A*t^R-d → p^u ≤ A*t^R-d := by
  obtain ⟨A,R,hA,hR,family⟩ :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.aligned_primary_windows L u
  refine ⟨A,R,hA,hR,?_⟩
  intro t ht
  have htX : t ≤ A*t^R :=
    (Nat.le_self_pow hR.ne' t).trans (Nat.le_mul_of_pos_left _ hA)
  have hX : L^u+L ≤ A*t^R := ht.trans htX
  refine ⟨hX,?_⟩
  intro d hd hdL p hp hdiv
  have hLsq : 1 ≤ L^u := Nat.one_le_pow _ _ hL
  have hn : A*t^R-d ≠ 0 := by omega
  by_cases hpl : L < p
  · have hval := (hp.dvd_iff_one_le_factorization hn).mp hdiv
    have hcap := (family t (by omega)).2.2 d hd hdL p hp hpl hdiv
    have hlog : u ≤ Nat.log p (A*t^R-d) :=
      (Nat.le_mul_of_pos_right u hval).trans hcap
    exact (Nat.le_log_iff_pow_le hp.one_lt hn).mp hlog
  · have hpL : p ≤ L := by omega
    have hsq := Nat.pow_le_pow_left hpL u
    omega

theorem cubic_family :
    ∃ A R : ℕ, 0 < A ∧ 0 < R ∧ ∃ T : ℕ, 18 ≤ T ∧
    ∀ t : ℕ, T ≤ t →
      T ≤ A*t^R ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ 18 → ∀ p : ℕ,
        p.Prime → p ∣ A*t^R-d → p^12 ≤ A*t^R-d := by
  obtain ⟨A,R,hA,hR,hf⟩ := power_family 18 12 (by decide)
  exact ⟨A,R,hA,hR,18^12+18,by omega,hf⟩

/-- No primality hypothesis is needed for the cutoff conversion. -/
theorem small_cutoff {p Y : ℕ} (hY : 32 ≤ Y) (h : p^12 ≤ 2*Y^3) :
    2*p^3 ≤ Y := by
  by_contra hnot
  have hbad : Y < 2*p^3 := by omega
  have hpow : Y^4 < (2*p^3)^4 := Nat.pow_lt_pow_left hbad (by decide)
  have hmul := Nat.mul_le_mul_right (Y^3) hY
  have heq : (2*p^3)^4 = 16*p^12 := by ring
  have htop : Y*Y^3 = Y^4 := by ring
  rw [heq] at hpow
  rw [htop] at hmul
  omega

end Erdos396CubicSeedWindows

namespace Erdos396AnnulusCount

theorem increment (x b r : ℕ) :
    (x+b)^(r+1) ≤ x^(r+1)+(r+1)*b*(x+b)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hpow := Nat.pow_le_pow_left (Nat.le_add_right x b) (r+1)
    calc
      (x+b)^(r+1+1) = (x+b)^(r+1)*(x+b) := by rw [pow_succ]
      _ ≤ (x^(r+1)+(r+1)*b*(x+b)^r)*(x+b) := Nat.mul_le_mul_right _ ih
      _ = x^(r+1+1)+b*x^(r+1)+(r+1)*b*(x+b)^(r+1) := by ring
      _ ≤ x^(r+1+1)+b*(x+b)^(r+1)+(r+1)*b*(x+b)^(r+1) := by gcongr
      _ = x^(r+1+1)+(r+1+1)*b*(x+b)^(r+1) := by ring

theorem at_most_double {x b r : ℕ} (hx : (r+1)*2^r*b ≤ x) :
    (x+b)^(r+1) ≤ 2*x^(r+1) := by
  have hpos : 0<(r+1)*2^r := by positivity
  have hb : b ≤ x := (Nat.le_mul_of_pos_left b hpos).trans hx
  have ht := Nat.pow_le_pow_left (show x+b ≤ 2*x by omega) r
  rw [mul_pow] at ht
  calc
    (x+b)^(r+1) ≤ x^(r+1)+(r+1)*b*(x+b)^r := increment x b r
    _ ≤ x^(r+1)+(r+1)*b*(2^r*x^r) := by gcongr
    _ = x^(r+1)+((r+1)*2^r*b)*x^r := by ring
    _ ≤ x^(r+1)+x*x^r := by gcongr
    _ = 2*x^(r+1) := by ring

theorem strict_gap {f : ℕ → ℕ} (hf : StrictMono f) (x d : ℕ) :
    f x+d ≤ f (x+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have := hf (show x+d < x+(d+1) by omega)
    omega

theorem annular_parameters {A R : ℕ} (hA : 0 < A) (hR : 0 < R) (T : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ Q X : ℕ, K*(Q+1)^R ≤ X →
      ∃ start : ℕ, T ≤ start ∧ ∀ i < Q,
        X+19 ≤ A*(start+i)^R ∧ A*(start+i)^R ≤ 2*X := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  let B := (r+1)*2^r
  let D := T+20*B+2
  let K := (A+1)*D^(r+1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro Q X hX
  let f := fun x : ℕ => A*x^(r+1)
  have mono : StrictMono f := fun _ _ h =>
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by omega)) hA
  have base : f (D*(Q+1)) < X := by
    calc
      _ < (A+1)*(D*(Q+1))^(r+1) := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = K*(Q+1)^(r+1) := by dsimp [K]; rw [mul_pow]; ring
      _ ≤ _ := hX
  have hit : ∃ j, X ≤ f j :=
    ⟨X,(Nat.le_self_pow (by omega : r+1 ≠ 0) X).trans (Nat.le_mul_of_pos_left _ hA)⟩
  let j := Nat.find hit
  have hj : X ≤ f j := Nat.find_spec hit
  have hjbig : D*(Q+1) < j := by
    by_contra! hh
    exact base.not_ge (hj.trans (mono.monotone hh))
  let z := j-1
  have zj : z+1=j := by dsimp [z]; omega
  have hzD : D*(Q+1) ≤ z := by omega
  have below : f z < X := lt_of_not_ge (Nat.find_min hit (show z<j by omega))
  have bbudget : B*(Q+20) ≤ z := by
    calc
      _ ≤ B*(20*(Q+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 20*B*(Q+1) := by ring
      _ ≤ D*(Q+1) := Nat.mul_le_mul_right _ (by dsimp [D]; omega)
      _ ≤ _ := hzD
  have hzT : T ≤ z := by
    have ld : T ≤ D := by dsimp [D]; omega
    exact ld.trans ((Nat.le_mul_of_pos_right _ (by omega : 0<Q+1)).trans hzD)
  refine ⟨z+20, by omega, ?_⟩
  intro i hi
  have lower := strict_gap mono (z+1) (19+i)
  rw [zj] at lower
  have idx : j+(19+i)=z+20+i := by omega
  rw [idx] at lower
  have high := Nat.mul_le_mul_left A (at_most_double (r := r) bbudget)
  have fit : f (z+20+i) ≤ f (z+(Q+20)) := mono.monotone (by omega)
  change f (z+(Q+20)) ≤ A*(2*z^(r+1)) at high
  have endcap : A*(2*z^(r+1)) ≤ 2*X := by
    change A*z^(r+1) < X at below
    calc
      _ = 2*(A*z^(r+1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ below.le
  change X+19 ≤ f (z+20+i) ∧ f (z+20+i) ≤ 2*X
  exact ⟨by omega,fit.trans (high.trans endcap)⟩

end Erdos396AnnulusCount

namespace Erdos396CubicAnnulus
open Finset
open scoped Classical

theorem from_family {A R T : ℕ} (hA : 0<A) (hR : 0<R)
    (family : ∀ t ≥ T, ∀ d : ℕ, 1≤d → d≤18 → ∀ p : ℕ,
      p.Prime → p ∣ A*t^R-d → p^12 ≤ A*t^R-d)
    (cut : ∀ {p Y : ℕ}, 32≤Y → p^12≤2*Y^3 → 2*p^3≤Y) :
    ∃ G K : ℕ, 0<G ∧ 0<K ∧ ∀ Q Y : ℕ, K*(Q+1)^G ≤ Y^3 →
      let P (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → 2*p^3 ≤ Y
      Q ≤ (((Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∀ i < 9, P (m-i))).filter
            (fun m => ∀ i < 9, P (m+9-i))).card := by
  obtain ⟨K,hK,grid⟩ := Erdos396AnnulusCount.annular_parameters hA hR T
  refine ⟨R,K+32^3,hR,by positivity,?_⟩
  intro Q Y h
  have w : 0<(Q+1)^R := by positivity
  have hK' := Nat.le_mul_of_pos_right (K+32^3) w
  have y : 32≤Y := by
    by_contra! hy
    have smaller := Nat.pow_lt_pow_left hy (by decide : 3 ≠ 0)
    omega
  have available : K*(Q+1)^R ≤ Y^3 :=
    (Nat.mul_le_mul_right _ (Nat.le_add_right K (32^3))).trans h
  obtain ⟨s,hs,coords⟩ := grid Q (Y^3) available
  let e (i : ℕ) := A*(s+i)^R
  let f (i : ℕ) := e i-10
  rw [← card_range Q]
  apply card_le_card_of_injOn f
  · intro i hi
    have hq := mem_range.mp hi
    obtain ⟨lower,upper⟩ := coords i hq
    change Y^3+19 ≤ e i at lower
    change e i ≤ 2*Y^3 at upper
    have smooth (d : ℕ) (hd : 1≤d) (hd' : d≤18) (p : ℕ)
        (hp : p.Prime) (hv : p∣e i-d) : 2*p^3 ≤ Y :=
      cut y ((family (s+i) (by omega) d hd hd' p hp hv).trans
        ((Nat.sub_le (e i) d).trans upper))
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩,?_⟩
    · change Y^3+9 ≤ e i-10
      omega
    · change e i-10 ≤ 2*Y^3-9
      omega
    · intro j hj p hp hv
      have eq : f i-j=e i-(10+j) := by dsimp [f]; omega
      exact smooth (10+j) (by omega) (by omega) p hp (eq ▸ hv)
    · intro j hj p hp hv
      have eq : f i+9-j=e i-(1+j) := by dsimp [f]; omega
      exact smooth (1+j) (by omega) (by omega) p hp (eq ▸ hv)
  · intro i hi j hj eq
    have li := (coords i (mem_range.mp hi)).1
    have lj := (coords j (mem_range.mp hj)).1
    change A*(s+i)^R-10=A*(s+j)^R-10 at eq
    have eq' : A*(s+i)^R=A*(s+j)^R := by omega
    have := (Nat.pow_left_inj hR.ne').mp (Nat.mul_left_cancel hA eq')
    omega

end Erdos396CubicAnnulus

open Finset
open scoped Classical

theorem Erdos396CubicAnnulus.polynomially_many_windows :
    ∃ G K : ℕ, 0<G ∧ 0<K ∧ ∀ Q Y : ℕ, K*(Q+1)^G ≤ Y^3 →
    let P (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → 2*p^3 ≤ Y
    Q ≤ (((Icc (Y^3+9) (2*Y^3-9)).filter (fun m => ∀ i < 9, P (m-i))).filter
          (fun m => ∀ i < 9, P (m+9-i))).card := by
  obtain ⟨A,R,hA,hR,T,_,family⟩ := Erdos396CubicSeedWindows.cubic_family
  exact Erdos396CubicAnnulus.from_family hA hR
    (fun t ht => (family t ht).2) Erdos396CubicSeedWindows.small_cutoff
