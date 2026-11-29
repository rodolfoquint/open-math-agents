import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Disjoint blocks of consecutive square-root-smooth windows

A center m is counted when every prime divisor p of each integer t from
m-8 through m+9 satisfies p² ≤ t. For every fixed block length h, there
are constants C, R > 0 such that each sufficiently large initial segment
of length N contains B pairwise disjoint blocks of h centers with N < C B^R.
The blocks can be chosen so that even their expanded eighteen-term window
supports are disjoint. For fixed positive k and h, every sufficiently large interval [N,N+N/k]
also contains such a block. The original question about positive upper
natural density remains open.

The polynomial family comes from @sobrien032's proof in merged PR #52168,
following Antal Balog and Trevor D. Wooley, On strings of consecutive
integers with no large prime factors, https://doi.org/10.1017/S1446788700001750.
The counting and relative-interval estimates are derived below.
-/

namespace Erdos396PolynomialWindows

/-- For every fixed window length, all shifts are genuinely square-root smooth. -/
theorem endpoint_family_general (L : ℕ) (hL : 1 ≤ L) :
    ∃ A R : ℕ, 0 < A ∧ 0 < R ∧
    ∀ t : ℕ, L^2+L ≤ t →
      L^2+L ≤ A*t^R ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ L → ∀ p : ℕ,
        p.Prime → p ∣ A*t^R-d → p^2 ≤ A*t^R-d := by
  obtain ⟨A,R,hA,hR,family⟩ :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1.aligned_primary_windows L 2
  refine ⟨A,R,hA,hR,?_⟩
  intro t ht
  have htX : t ≤ A*t^R :=
    (Nat.le_self_pow hR.ne' t).trans (Nat.le_mul_of_pos_left _ hA)
  have hX : L^2+L ≤ A*t^R := ht.trans htX
  refine ⟨hX,?_⟩
  intro d hd hdL p hp hdiv
  have hLsq : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hn : A*t^R-d ≠ 0 := by omega
  by_cases hpl : L < p
  · have hval := (hp.dvd_iff_one_le_factorization hn).mp hdiv
    have hcap := (family t (by omega)).2.2 d hd hdL p hp hpl hdiv
    have hlog : 2 ≤ Nat.log p (A*t^R-d) := by omega
    exact (Nat.le_log_iff_pow_le hp.one_lt hn).mp hlog
  · have hpL : p ≤ L := by omega
    have hsq := Nat.pow_le_pow_left hpL 2
    omega

/-- The eighteen-shift specialization uses the absolute parameter threshold 342. -/
theorem endpoint_family : ∃ A R : ℕ, 0 < A ∧ 0 < R ∧
    ∀ t : ℕ, 342 ≤ t →
      342 ≤ A*t^R ∧
      ∀ d : ℕ, 1 ≤ d → d ≤ 18 → ∀ p : ℕ,
        p.Prime → p ∣ A*t^R-d → p^2 ≤ A*t^R-d := by
  simpa only [show (18:ℕ)^2+18=342 by norm_num] using
    endpoint_family_general 18 (by decide)

/-- The centre convention is exactly [m-8,m+9], hence eighteen consecutive integers. -/
theorem exists_family : ∃ A R : ℕ, 0 < A ∧ 0 < R ∧
    ∀ t : ℕ, 342 ≤ t → let m := A*t^R-10
      9 ≤ m ∧ ∀ j ∈ Finset.Icc (m-8) (m+9), ∀ p : ℕ,
        p.Prime → p ∣ j → p^2 ≤ j := by
  obtain ⟨A,R,hA,hR,family⟩ := endpoint_family
  refine ⟨A,R,hA,hR,?_⟩
  intro t ht
  obtain ⟨hX,hf⟩ := family t ht
  dsimp only
  refine ⟨by omega,?_⟩
  intro j hj p hp hdiv
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
  have hd : 1 ≤ A*t^R-j := by omega
  have hd18 : A*t^R-j ≤ 18 := by omega
  have heq : A*t^R-(A*t^R-j)=j := by omega
  simpa only [heq] using hf (A*t^R-j) hd hd18 p hp (heq.symm ▸ hdiv)

end Erdos396PolynomialWindows

namespace Erdos396WindowGrowth
open Finset
open scoped Classical

noncomputable def strictCenters (N : ℕ) : Finset ℕ :=
  (range N).filter (fun m => 9 ≤ m ∧ m+9<N ∧
    ∀ j ∈ Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ j → p^2 ≤ j)

theorem monomial_large {A R t : ℕ} (hA : 0<A) (hR : 0<R) : t ≤ A*t^R := by
  exact (Nat.le_self_pow hR.ne' t).trans (Nat.le_mul_of_pos_left _ hA)

theorem monomial_injection {A R : ℕ} (hA : 0<A) (hR : 0<R) {i j : ℕ}
    (h : A*(342+i)^R-10 = A*(342+j)^R-10) : i=j := by
  have hl := monomial_large (t := 342+i) hA hR
  have hr := monomial_large (t := 342+j) hA hR
  have he : A*(342+i)^R = A*(342+j)^R := by omega
  have := (Nat.pow_left_inj hR.ne').mp (Nat.mul_left_cancel hA he)
  omega

theorem family_count {A R : ℕ} (hA : 0<A) (hR : 0<R)
    (hf : ∀ t : ℕ, 342 ≤ t → let m := A*t^R-10
      9 ≤ m ∧ ∀ j∈Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ j → p^2 ≤ j)
    {k N : ℕ} (hend : A*(342+k)^R ≤ N) :
    k ≤ (strictCenters N).card := by
  rw [← card_range k]
  apply card_le_card_of_injOn (fun i : ℕ => A*(342+i)^R-10)
  · intro i hi
    change A*(342+i)^R-10 ∈ strictCenters N
    have hik := mem_range.mp hi
    have hpow := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (show 342+i ≤ 342+k by omega) R)
    have hsize := monomial_large (t := 342+i) hA hR
    obtain ⟨hm,hs⟩ := hf (342+i) (by omega)
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hm,by omega,hs⟩
  · intro i _ j _ hij
    exact monomial_injection hA hR hij

theorem all_scales {A R : ℕ} (hA : 0<A) (hR : 0<R)
    (hf : ∀ t : ℕ, 342 ≤ t → let m := A*t^R-10
      9 ≤ m ∧ ∀ j∈Icc (m-8) (m+9), ∀ p : ℕ, p.Prime → p ∣ j → p^2 ≤ j)
    {N : ℕ} (hN : A*(342+343)^R ≤ N) :
    N ≤ (A*2^R)*(strictCenters N).card^R := by
  let g := (strictCenters N).card
  have hg : 343 ≤ g := family_count hA hR hf hN
  have hcap : N < A*(342+(g+1))^R := by
    by_contra! h
    have hbad : g+1 ≤ g := family_count hA hR hf h
    omega
  have hbase : 342+(g+1) ≤ 2*g := by omega
  have htop := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hbase R)
  rw [mul_pow,← mul_assoc] at htop
  exact hcap.le.trans htop

end Erdos396WindowGrowth

namespace Erdos396WindowPacking
open Finset
open scoped Classical
open Erdos396WindowGrowth

noncomputable def blockStarts (N h : ℕ) : Finset ℕ :=
  (range N).filter (fun m => ∀ i < h, m+i ∈ strictCenters N)

theorem block_of_endpoint {h X N : ℕ} (hh : 0 < h) (hX : h+20 ≤ X) (hN : X ≤ N)
    (hs : ∀ d : ℕ, 1 ≤ d → d ≤ h+17 → ∀ p : ℕ,
      p.Prime → p∣X-d → p^2 ≤ X-d) : X-(h+9) ∈ blockStarts N h := by
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega), ?_⟩
  intro i hi
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),by omega,by omega,?_⟩
  intro j hj p hp hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  have h1 : 1 ≤ X-j := by omega
  have h2 : X-j ≤ h+17 := by omega
  have eq : X-(X-j)=j := by omega
  simpa only [eq] using hs (X-j) h1 h2 p hp (eq.symm ▸ hd)

theorem monotone_gap {f : ℕ → ℕ} (hf : StrictMono f) (x k : ℕ) :
    f x+k ≤ f (x+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hf (show x+k < x+(k+1) by omega)
    omega

theorem monomial_packing {A R T h : ℕ} (hA : 0<A) (hR : 0<R) (hh : 0<h)
    (hT : h+20 ≤ T)
    (hs : ∀ t ≥ T, ∀ d : ℕ, 1 ≤ d → d ≤ h+17 → ∀ p : ℕ,
      p.Prime → p ∣ A*t^R-d → p^2 ≤ A*t^R-d)
    {N : ℕ} (hN : A*T^R ≤ N) :
    ∃ B : Finset ℕ, B ⊆ blockStarts N h ∧
      (∀ x ∈ B, ∀ y ∈ B, x < y → x+h ≤ y) ∧
      N < (A*(T+h)^R)*B.card^R := by
  classical
  let f := fun t : ℕ => A*t^R
  have hmono : StrictMono f := fun _ _ h => Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h hR.ne') hA
  have grow (i : ℕ) : T+h*i ≤ f (T+h*i) := monomial_large hA hR
  have hit : ∃ j : ℕ, N < f (T+h*j) := by
    refine ⟨N+1,?_⟩
    have g := grow (N+1)
    have aux : N+1 ≤ h*(N+1) := Nat.le_mul_of_pos_left _ hh
    omega
  let k := Nat.find hit
  have hk : N < f (T+h*k) := Nat.find_spec hit
  have hk0 : 0<k := by
    by_contra! hz
    have eq : k=0 := by omega
    rw [eq] at hk
    simp [f,not_lt_of_ge hN] at hk
  let start := fun i : ℕ => f (T+h*i)-(h+9)
  have gap {i j : ℕ} (hij : i<j) : start i+h ≤ start j := by
    have scale := Nat.mul_le_mul_left h (show i+1 ≤ j by omega)
    rw [Nat.mul_add,mul_one] at scale
    have leq : T+h*i+h ≤ T+h*j := by omega
    have p := (monotone_gap hmono (T+h*i) h).trans (hmono.monotone leq)
    have hi := grow i
    have hj := grow j
    dsimp [start]
    omega
  have strict : StrictMono start := by
    intro i j hij
    have := gap hij
    omega
  let B := (range k).image start
  have cb : B.card=k := (card_image_of_injective _ strict.injective).trans (card_range k)
  refine ⟨B,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hin : f (T+h*i) ≤ N := le_of_not_gt (Nat.find_min hit (mem_range.mp hi))
    exact block_of_endpoint hh (hT.trans (by have := grow i; omega)) hin
      (hs (T+h*i) (by omega))
  · intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact gap (strict.lt_iff_lt.mp hxy)
  · rw [cb]
    have base : T+h*k ≤ (T+h)*k := by
      rw [Nat.add_mul]
      have := Nat.le_mul_of_pos_right T hk0
      omega
    have bound := Nat.mul_le_mul_left A (Nat.pow_le_pow_left base R)
    rw [mul_pow,←mul_assoc] at bound
    exact hk.trans_le bound

end Erdos396WindowPacking

namespace Erdos396PolynomialGaps

/-- An elementary discrete derivative bound, including the degree-one case. -/
theorem successor_power_le (x r : ℕ) :
    (x+1)^(r+1) ≤ x^(r+1)+(r+1)*(x+1)^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul := Nat.mul_le_mul_right x ih
    have hbase : (x+1)^r*x ≤ (x+1)^(r+1) := by
      rw [pow_succ]
      exact Nat.mul_le_mul_left _ (Nat.le_succ x)
    have hbase' := Nat.mul_le_mul_left (r+1) hbase
    simp only [pow_succ] at hmul hbase' ⊢
    nlinarith only [hmul,hbase']

/-- A convenient coefficient for the discrete derivative once x is positive. -/
theorem successor_power_coarse {x : ℕ} (hx : 1 ≤ x) (r : ℕ) :
    (x+1)^(r+1) ≤ x^(r+1)+((r+1)*2^r)*x^r := by
  have h := successor_power_le x r
  have hp := Nat.pow_le_pow_left (show x+1 ≤ 2*x by omega) r
  rw [mul_pow] at hp
  have hm := Nat.mul_le_mul_left (r+1) hp
  nlinarith

/-- Every integer lies below some member of a positive monomial family. -/
theorem monomial_unbounded {A R : ℕ} (hA : 0 < A) (hR : 0 < R) (n : ℕ) :
    ∃ t : ℕ, n ≤ A*t^R := by
  exact ⟨n, (Nat.le_self_pow hR.ne' n).trans (Nat.le_mul_of_pos_left _ hA)⟩

/-- Above an explicit threshold, a whole block of length h fits in a
relative interval of width N/k, with its parameter at least T. -/
theorem next_block_explicit {A r h T k N : ℕ} (hA : 0 < A) (hk : 0 < k)
    (hN : A*(T+1+k*((r+1)*2^r)+(k+1)*(h+9))^(r+1) ≤ N) :
    ∃ t : ℕ, T ≤ t ∧ N ≤ A*t^(r+1)-(h+9) ∧
      k*((A*t^(r+1)-(h+9)+h)-N) ≤ N := by
  let L := T+1+k*((r+1)*2^r)+(k+1)*(h+9)
  let C := (r+1)*2^r
  have hex := monomial_unbounded hA (show 0 < r+1 by omega) (N+(h+9))
  let t := Nat.find hex
  have ht : N+(h+9) ≤ A*t^(r+1) := Nat.find_spec hex
  have htL : L < t := by
    by_contra! hh
    have hpow := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hh (r+1))
    change A*L^(r+1) ≤ N at hN
    omega
  have ht0 : 0 < t := by omega
  let x := t-1
  have hxt : x+1=t := by dsimp [x]; omega
  have hx : L ≤ x := by omega
  have hx1 : 1 ≤ x := by dsimp [L] at hx; omega
  have hxlt : x<t := by omega
  have hprev : A*x^(r+1) < N+(h+9) := Nat.lt_of_not_ge (Nat.find_min hex hxlt)
  have hnext := Nat.mul_le_mul_left A (successor_power_coarse hx1 r)
  rw [hxt] at hnext
  let W := A*x^r
  have hW : 1 ≤ W := Nat.mul_pos hA (pow_pos (by omega) _)
  have hbudget : k*C*W+(k+1)*(h+9) ≤ A*x^(r+1) := by
    have hbase : k*C+(k+1)*(h+9) ≤ x := by dsimp [L,C] at *; omega
    have hm := Nat.mul_le_mul_left W hbase
    have hc := Nat.mul_le_mul_left ((k+1)*(h+9)) hW
    dsimp [W] at hm hc ⊢
    rw [pow_succ]
    nlinarith
  have hstart : N ≤ A*t^(r+1)-(h+9) := by omega
  have hsub : A*t^(r+1)-(h+9)+(h+9)=A*t^(r+1) := Nat.sub_add_cancel (by omega)
  have hdelta : (A*t^(r+1)-(h+9)+h)-N+N = A*t^(r+1)-(h+9)+h :=
    Nat.sub_add_cancel (by omega)
  refine ⟨t, by dsimp [L] at htL; omega, hstart, ?_⟩
  have hn := Nat.mul_le_mul_left k hnext
  have hp := Nat.mul_le_mul_left (k+1) hprev.le
  dsimp [C,W] at hbudget
  nlinarith

/-- Every sufficiently large starting point admits the prescribed block. -/
theorem eventually_next_block {A R : ℕ} (hA : 0 < A) (hR : 0 < R)
    (h T : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ t : ℕ, T ≤ t ∧ N ≤ A*t^R-(h+9) ∧
        k*((A*t^R-(h+9)+h)-N) ≤ N := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  exact ⟨_, fun _ hN => next_block_explicit hA hk hN⟩

end Erdos396PolynomialGaps

namespace Erdos396PhysicalSmoothBlocks
open Finset
open scoped Classical

/-- The actual endpoint construction in the format used by both adapters. -/
theorem family_for_blocks (h : ℕ) :
    ∃ A R T : ℕ, 0 < A ∧ 0 < R ∧ h+20 ≤ T ∧
      ∀ t : ℕ, T ≤ t → h+20 ≤ A*t^R ∧
        ∀ d : ℕ, 1 ≤ d → d ≤ h+17 → ∀ p : ℕ,
          p.Prime → p ∣ A*t^R-d → p^2 ≤ A*t^R-d := by
  obtain ⟨A,R,hA,hR,hfamily⟩ :=
    Erdos396PolynomialWindows.endpoint_family_general (h+17) (by omega)
  have hT : h+20 ≤ (h+17)^2+(h+17) := by nlinarith
  refine ⟨A,R,(h+17)^2+(h+17),hA,hR,hT,?_⟩
  intro t ht
  obtain ⟨hlarge,hf⟩ := hfamily t ht
  exact ⟨hT.trans hlarge,hf⟩

/-- Every large initial segment contains a power-law number of disjoint
blocks of h consecutive eighteen-term smooth-window centers. -/
theorem many_disjoint_blocks (h : ℕ) (hh : 0 < h) :
    ∃ C R N₀ : ℕ, 0 < C ∧ 0 < R ∧
      ∀ N : ℕ, N₀ ≤ N → ∃ B : Finset ℕ,
        B ⊆ Erdos396WindowPacking.blockStarts N h ∧
        (∀ x ∈ B, ∀ y ∈ B, x < y → x+h ≤ y) ∧
        N < C*B.card^R := by
  obtain ⟨A,R,T,hA,hR,hT,hfamily⟩ := family_for_blocks h
  refine ⟨A*(T+h)^R,R,A*T^R,?_,hR,?_⟩
  · exact Nat.mul_pos hA (pow_pos (by omega) _)
  · intro N hN
    exact Erdos396WindowPacking.monomial_packing hA hR hh hT
      (fun t ht => (hfamily t ht).2) hN

/-- For each fixed positive relative denominator, every sufficiently large
starting point is followed by a genuine smooth block inside the indicated interval. -/
theorem relative_blocks (h : ℕ) (hh : 0 < h) (k : ℕ) (hk : 0 < k) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ m : ℕ, N ≤ m ∧ m+h ≤ N+N/k ∧
        m ∈ Erdos396WindowPacking.blockStarts (N+N/k+10) h ∧
        ∀ j ∈ Icc m (m+h), ∀ p : ℕ,
          p.Prime → p ∣ j → p^2 ≤ j := by
  obtain ⟨A,R,T,hA,hR,hT,hfamily⟩ := family_for_blocks h
  obtain ⟨N₀,hgap⟩ := Erdos396PolynomialGaps.eventually_next_block hA hR h T hk
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨t,ht,hstart,hend⟩ := hgap N hN
  obtain ⟨hX,hs⟩ := hfamily t ht
  let m := A*t^R-(h+9)
  have hm : N ≤ m := hstart
  have hsub : m+(h+9)=A*t^R := Nat.sub_add_cancel (by omega)
  have hwidth : m+h-N ≤ N/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [m,mul_comm] using hend)
  have hfinish : m+h ≤ N+N/k := by omega
  refine ⟨m,hm,hfinish,?_,?_⟩
  · exact Erdos396WindowPacking.block_of_endpoint hh hX (by omega) hs
  · intro j hj p hp hd
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
    have hd1 : 1 ≤ A*t^R-j := by omega
    have hdL : A*t^R-j ≤ h+17 := by omega
    have heq : A*t^R-(A*t^R-j)=j := by omega
    simpa only [heq] using hs (A*t^R-j) hd1 hdL p hp (heq.symm ▸ hd)

end Erdos396PhysicalSmoothBlocks

namespace Erdos396SeparatedSupports
open Finset
open scoped Classical
open Erdos396WindowGrowth Erdos396WindowPacking

/-- The integer intervals covered by the eighteen-term windows in different
blocks are disjoint, including their eight- and nine-term margins. -/
theorem many_disjoint_supports (h : ℕ) (hh : 0<h) :
    ∃ C R N₀ : ℕ, 0<C ∧ 0<R ∧ ∀ N : ℕ, N₀≤N →
      ∃ B : Finset ℕ, B ⊆ blockStarts N h ∧
        (∀ x ∈ B, ∀ y ∈ B, x<y → x+h+8<y-8) ∧
        (∀ x ∈ B, ∀ t ∈ Icc (x-8) (x+h+8), ∀ p : ℕ,
          p.Prime → p∣t → p^2≤t) ∧ N<C*B.card^R := by
  obtain ⟨C,R,N₀,hC,hR,many⟩ :=
    Erdos396PhysicalSmoothBlocks.many_disjoint_blocks (h+17) (by omega)
  refine ⟨C,R,N₀,hC,hR,?_⟩
  intro N hN
  obtain ⟨B,inside,separate,count⟩ := many N hN
  have centers {x : ℕ} (hx : x∈B) {i : ℕ} (hi : i<h+17) :
      x+i ∈ strictCenters N := (mem_filter.mp (inside hx)).2 i hi
  refine ⟨B,?_,?_,?_,count⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp (inside hx)).1,fun i hi => centers hx (by omega)⟩
  · intro x hx y hy hxy
    have := separate x hx y hy hxy
    omega
  · intro x hx t ht p hp hd
    obtain ⟨lo,up⟩ := mem_Icc.mp ht
    by_cases ht' : t≤x+9
    · have hc := centers hx (i:=0) (by omega)
      simp only [Nat.add_zero] at hc
      exact (mem_filter.mp hc).2.2.2 t (mem_Icc.mpr ⟨lo,ht'⟩) p hp hd
    · let i := t-(x+9)
      have hi : i<h := by dsimp [i]; omega
      have hc := centers hx (i:=i) (by omega)
      apply (mem_filter.mp hc).2.2.2 t _ p hp hd
      apply mem_Icc.mpr
      dsimp [i]
      omega

end Erdos396SeparatedSupports
