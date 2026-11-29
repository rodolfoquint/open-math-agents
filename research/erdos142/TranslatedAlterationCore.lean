import Mathlib

/-! An alteration of the finite translated-cover argument from
@Pixelstorm44's source6a62abd9, exposed in canonical reduction #41871.
Run the existing exponential-decay iterator for ceil(log|A|/p) steps and
cover each remaining vertex with an additional translate through one fixed
point of A. The core below takes the exact iterator statement as a premise. -/

namespace TranslatedExtremizer
open Finset Real

/-- Enumerating the residual points extends a partial translation cover
by exactly |U| additional shifts. -/
theorem complete_residual {N m : ℕ} {A U : Finset ℕ}
    (ha : A.Nonempty) (s t : ℕ→ℕ)
    (covered : ∀ x∈Icc 1 N, x∉U → ∃ i < m, ∃ y∈A, x+s i=y+t i) :
    ∃ s' t' : ℕ→ℕ, ∀ x∈Icc 1 N,
      ∃ i < m+U.card, ∃ y∈A, x+s' i=y+t' i := by
  classical
  obtain ⟨y₀,hy₀⟩ := ha
  let enum : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq (by simp)).symm
  let fill (j : ℕ) : ℕ := if hj : j < U.card then (enum ⟨j,hj⟩).val else 0
  have exists_fill {x : ℕ} (hx : x∈U) : ∃ j < U.card, fill j=x := by
    let j := enum.symm ⟨x,hx⟩
    refine ⟨j.val,j.isLt,?_⟩
    dsimp only [fill]
    rw [dif_pos j.isLt]
    exact congrArg Subtype.val (enum.apply_symm_apply ⟨x,hx⟩)
  let s' (i : ℕ) := if i < m then s i else y₀
  let t' (i : ℕ) := if i < m then t i else fill (i-m)
  refine ⟨s',t',?_⟩
  intro x hx
  by_cases hit : x∈U
  · obtain ⟨j,hj,hfill⟩ := exists_fill hit
    have hi : ¬m+j < m := by omega
    refine ⟨m+j,by omega,y₀,hy₀,?_⟩
    simp only [s',t',if_neg hi,Nat.add_sub_cancel_left,hfill]
    omega
  · obtain ⟨i,hi,y,hy,eq⟩ := covered x hx hit
    refine ⟨i,by omega,y,hy,?_⟩
    simpa only [s',t',if_pos hi] using eq

/-- Exponential partial coverage yields a full cover whose cost depends
on log|A| rather than log N. The first displayed bound retains rounding. -/
theorem cover_alteration_of_iterate {N : ℕ} (hN : 2≤N) {A : Finset ℕ}
    (hA : A⊆Icc 1 N) (ha : 0 < A.card)
    (iterate : ∀ m : ℕ, ∃ U⊆Icc 1 N, ∃ s t : ℕ→ℕ,
      (U.card : ℝ)≤N*exp (-((A.card : ℝ)/(2*N))*m) ∧
      ∀ x∈Icc 1 N, x∉U → ∃ i < m, ∃ y∈A, x+s i=y+t i) :
    ∃ q : ℕ, ∃ s t : ℕ→ℕ,
      (q : ℝ)*A.card≤2*N*log (A.card : ℝ)+A.card+N ∧
      (q : ℝ)*A.card≤2*N*(1+log (A.card : ℝ)) ∧
      ∀ x∈Icc 1 N, ∃ i < q, ∃ y∈A, x+s i=y+t i := by
  have hNr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hAr : (0:ℝ) < A.card := by exact_mod_cast ha
  have hAN : (A.card : ℝ)≤N := by
    exact_mod_cast (card_le_card hA).trans_eq (Nat.card_Icc 1 N)
  have hlog : 0≤log (A.card : ℝ) := log_nonneg (by exact_mod_cast ha)
  let p : ℝ := A.card/(2*(N:ℝ))
  have hp : 0 < p := by dsimp [p]; positivity
  let z : ℝ := log (A.card : ℝ)/p
  let m := ⌈z⌉₊
  have hz : 0≤z := by dsimp [z]; positivity
  have hlo : log (A.card : ℝ)≤(m:ℝ)*p := (div_le_iff₀ hp).mp (Nat.le_ceil z)
  have hhi : (m:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  obtain ⟨U,hU,s,t,hcnt,hcovered⟩ := iterate m
  have hleft : (U.card : ℝ)≤N/(A.card:ℝ) := by
    calc
      (U.card : ℝ)≤N*exp (-p*m) := hcnt
      _ ≤ N*exp (-log (A.card:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hNr.le
        apply exp_le_exp.mpr
        linarith [mul_comm (m:ℝ) p]
      _ = N/(A.card:ℝ) := by rw [exp_neg,exp_log hAr,div_eq_mul_inv]
  have hleftCost : (U.card:ℝ)*A.card≤N := (le_div_iff₀ hAr).mp hleft
  have heq : z*(A.card:ℝ)=2*N*log (A.card:ℝ) := by
    dsimp [z,p]
    field_simp
  have hmain := mul_le_mul_of_nonneg_right hhi.le hAr.le
  rw [add_mul,heq,one_mul] at hmain
  have hcost : ((m+U.card:ℕ):ℝ)*A.card≤2*N*log (A.card:ℝ)+A.card+N := by
    rw [Nat.cast_add,add_mul]
    linarith
  obtain ⟨s',t',hcomplete⟩ := complete_residual (card_pos.mp ha) s t hcovered
  refine ⟨m+U.card,s',t',hcost,?_,hcomplete⟩
  nlinarith

end TranslatedExtremizer
