import OMAReductions.R_Erdos1052_erdos_1052_R1
import Mathlib

/-!
# Branching below a prime divisor of the dyadic seed

A simple prime divisor `p` forces divisors of `p+1` into the prime support
of a unitary perfect number. On a path that only halves successors, the
candidate primes take the form `2^j*b+1`. If these are prime for eighteen
consecutive indices and `b ≥ 20`, then `3*5*11*13*19` divides `b`.
For a supported root `2^18*b+1` with positive `b` divisible by six,
failure of the divisibility condition forces a supported parent with two
distinct prime children. Each is at most a fifth of the composite half.

When `2^18` divides the exponent of two, a prime seed divisor `q > 3`
therefore satisfies one of three conclusions. Three divides `q+1`,
`2^19*40755` divides `q-1`, or a branching point exists at an index below
eighteen. The modulus follows from Mathlib's order formula for a prime
divisor of `x^(2^j)+1`.

The path argument extends @i-kacba's four-step obstruction in Left to Solve
desk notes #199532 and #199890 on the exponent-eleven branch of Erdős 1052
(PLAN #198425). The residue argument adapts @Genbox's method for Erdős 1142
in PR #1133. The unitary product identity comes from @adammcarter's registered
first reduction of Erdős 1052. The exponent-eleven residual formulation in
PR #40235 motivates a second version with the two children in the smaller
support.
-/

/-
# Finite residue obstructions to a prime doubling chain

The finite-residue covering mechanism follows `criticalPrime_dvd` in the
registered proof `Erdos1142.variants.mientka_weitzenkamp.lean` by @Genbox,
merged PR #1133, head `73ee26ba82d06fae3aca60f1bf639b4517441a42`.
The present lemmas apply that mechanism to the different expressions
`2^j * b + 1`. The residue covers below are checked by the Lean kernel;
no primitive-root assumption or primality search is used.
-/

namespace PrimeDoublingWheel

theorem prime_dvd_of_cover {b ell L : ℕ} (hb : 20 ≤ b)
    (hell : ell.Prime) (hell_bound : ell ≤ 19)
    (hprime : ∀ j < L, (2 ^ j * b + 1).Prime)
    (hcover : ∀ x : Fin ell, x.val ≠ 0 →
      ∃ j : Fin L, (2 ^ j.val * x.val + 1) % ell = 0) : ell ∣ b := by
  by_contra hnot
  have hrem : b % ell ≠ 0 := fun h => hnot (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨j, hj⟩ := hcover ⟨b % ell, Nat.mod_lt b hell.pos⟩ hrem
  have hd : ell ∣ 2 ^ j.val * b + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hj
  have hpow : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ _ (by decide)
  have hb' : b ≤ 2 ^ j.val * b := by simpa using Nat.mul_le_mul_right b hpow
  rcases (hprime j.val j.isLt).eq_one_or_self_of_dvd ell hd with h | h
  · exact hell.ne_one h
  · omega

theorem cover_three : ∀ x : Fin 3, x.val ≠ 0 →
    ∃ j : Fin 2, (2 ^ j.val * x.val + 1) % 3 = 0 := by decide +kernel

theorem cover_five : ∀ x : Fin 5, x.val ≠ 0 →
    ∃ j : Fin 4, (2 ^ j.val * x.val + 1) % 5 = 0 := by decide +kernel

theorem cover_eleven : ∀ x : Fin 11, x.val ≠ 0 →
    ∃ j : Fin 10, (2 ^ j.val * x.val + 1) % 11 = 0 := by decide +kernel

theorem cover_thirteen : ∀ x : Fin 13, x.val ≠ 0 →
    ∃ j : Fin 12, (2 ^ j.val * x.val + 1) % 13 = 0 := by decide +kernel

theorem cover_nineteen : ∀ x : Fin 19, x.val ≠ 0 →
    ∃ j : Fin 18, (2 ^ j.val * x.val + 1) % 19 = 0 := by decide +kernel

theorem fifteen_dvd {b : ℕ} (hb : 20 ≤ b)
    (hprime : ∀ j < 4, (2 ^ j * b + 1).Prime) : 15 ∣ b := by
  have h3 : 3 ∣ b := prime_dvd_of_cover hb (by decide) (by decide)
    (fun j hj => hprime j (by omega)) cover_three
  have h5 : 5 ∣ b := prime_dvd_of_cover hb (by decide) (by decide) hprime cover_five
  exact (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5

theorem one_sixty_five_dvd {b : ℕ} (hb : 20 ≤ b)
    (hprime : ∀ j < 10, (2 ^ j * b + 1).Prime) : 165 ∣ b := by
  have h15 : 15 ∣ b := fifteen_dvd hb (fun j hj => hprime j (by omega))
  have h11 : 11 ∣ b := prime_dvd_of_cover hb (by decide) (by decide) hprime cover_eleven
  exact (by decide : Nat.Coprime 15 11).mul_dvd_of_dvd_of_dvd h15 h11

theorem two_thousand_one_forty_five_dvd {b : ℕ} (hb : 20 ≤ b)
    (hprime : ∀ j < 12, (2 ^ j * b + 1).Prime) : 2145 ∣ b := by
  have h165 : 165 ∣ b := one_sixty_five_dvd hb (fun j hj => hprime j (by omega))
  have h13 : 13 ∣ b := prime_dvd_of_cover hb (by decide) (by decide) hprime cover_thirteen
  exact (by decide : Nat.Coprime 165 13).mul_dvd_of_dvd_of_dvd h165 h13

theorem forty_thousand_seven_fifty_five_dvd {b : ℕ} (hb : 20 ≤ b)
    (hprime : ∀ j < 18, (2 ^ j * b + 1).Prime) : 40755 ∣ b := by
  have h2145 : 2145 ∣ b := two_thousand_one_forty_five_dvd hb
    (fun j hj => hprime j (by omega))
  have h19 : 19 ∣ b := prime_dvd_of_cover hb (by decide) (by decide) hprime cover_nineteen
  exact (by decide : Nat.Coprime 2145 19).mul_dvd_of_dvd_of_dvd h2145 h19

end PrimeDoublingWheel

namespace Erdos1052Root

private theorem residual_support_mem {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 3 < p) {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hd : p ∣ 2 ^ (a + 1) * 6561 * (∏ c ∈ Q, c)) : p ∈ Q := by
  rcases hp.dvd_mul.mp hd with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have := hp.dvd_of_dvd_pow h
      exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega) this).elim
    · change p ∣ 3 ^ 8 at h
      exact (Nat.not_dvd_of_pos_of_lt (by decide) hp3 (hp.dvd_of_dvd_pow h)).elim
  · obtain ⟨c, hc, hpc⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact ((Nat.prime_dvd_prime_iff_eq hp (hQ c hc).1).mp hpc) ▸ hc

/-- Every prime greater than three in a supported successor is also in the
residual support. This is the closure extracted in @i-kacba's note #199890. -/
theorem residual_successor_closed {a : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ 3 < q)
    (bal : (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 6561 * (∏ q ∈ Q, q)) :
    ∀ p ∈ Q, ∀ r : ℕ, r.Prime → 3 < r → r ∣ p + 1 → r ∈ Q := by
  intro p hp r hr hr3 hd
  apply residual_support_mem hQ hr hr3
  rw [← bal]
  exact hd.trans ((Finset.dvd_prod_of_mem (fun i => i + 1) hp).trans
    (dvd_mul_left _ _))

/-- A prime greater than three in the dyadic seed belongs to the residual
support, as in @i-kacba's note #199230. -/
theorem residual_seed_mem {a r : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ 3 < q)
    (bal : (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 6561 * (∏ q ∈ Q, q))
    (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ 2 ^ a + 1) : r ∈ Q := by
  apply residual_support_mem hQ hr hr3
  rw [← bal]
  exact (hd.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)

/-- A composite odd half-successor coprime to three has two distinct residual
prime children. The stronger bound `19 < u` used by the path argument is not
needed for this local extraction. -/
theorem composite_half_successor_children {a p u : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ 3 < q)
    (bal : (2 ^ a + 1) * 8192 * (∏ q ∈ Q, (q + 1)) =
      2 ^ (a + 1) * 6561 * (∏ q ∈ Q, q))
    (hp : p ∈ Q) (he : p + 1 = 2 * u) (hu : 2 ≤ u)
    (hu2 : u % 2 = 1) (hu3 : u % 3 = 1) (hcomp : ¬ u.Prime) :
    ∃ r ∈ Q, ∃ s ∈ Q, r.Prime ∧ s.Prime ∧ 3 < r ∧ 3 < s ∧
      r ≠ s ∧ r * s ∣ p + 1 := by
  have part : p + 1 ∣ 2 ^ (a + 1) * 6561 * (∏ c ∈ Q, c) :=
    bal ▸ ((Finset.dvd_prod_of_mem (fun i => i + 1) hp).trans (dvd_mul_left _ _))
  obtain ⟨v, w, hv, hw, hvw⟩ := (Nat.not_prime_iff_exists_mul_eq hu).mp hcomp
  obtain ⟨r, hr, hrv⟩ := Nat.exists_prime_and_dvd (by rintro rfl; simp_all : v ≠ 1)
  obtain ⟨s, hs, hsw⟩ := Nat.exists_prime_and_dvd (by rintro rfl; simp_all : w ≠ 1)
  have hrs : r * s ∣ p + 1 :=
    he ▸ (hvw ▸ (Nat.mul_dvd_mul hrv hsw)).trans (dvd_mul_left _ _)
  have large {b : ℕ} (hb : b.Prime) (hbu : b ∣ u) : 3 < b := by
    have := hb.two_le
    by_contra! h
    have : b = 2 ∨ b = 3 := by omega
    rcases this with rfl | rfl <;> omega
  have hru : r ∣ u := hvw ▸ (hrv.trans (dvd_mul_right _ _))
  have hsu : s ∣ u := hvw ▸ (hsw.trans (dvd_mul_left _ _))
  have hr3 := large hr hru
  have hs3 := large hs hsu
  have sf : Squarefree (∏ y ∈ Q, y) := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun x hx y hy hxy => Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hQ x hx).1 (hQ y hy).1).mpr hxy))
    (fun x hx => (hQ x hx).1.prime.squarefree)
  have hne : r ≠ s := by
    rintro rfl
    have cop : Nat.Coprime (r * r) (2 ^ (a + 1) * 6561) := by
      rw [← sq, show (6561 : ℕ) = 3 ^ 8 by decide]
      exact Nat.Coprime.mul_right
        (((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).pow _ _)
        (((Nat.coprime_primes hr Nat.prime_three).mpr (by omega)).pow _ _)
    exact Nat.squarefree_iff_prime_squarefree.mp sf r hr
      (cop.dvd_mul_left.mp (hrs.trans part))
  exact ⟨r, residual_support_mem hQ hr hr3
      (((dvd_mul_right _ _).trans hrs).trans part),
    s, residual_support_mem hQ hs hs3
      (((dvd_mul_left _ _).trans hrs).trans part),
    hr, hs, hr3, hs3, hne, hrs⟩

end Erdos1052Root

/- # A supported composite half along a residual prime path

Write the successive candidate primes from bottom to top as 2^j b + 1.
Until a candidate fails primality, closure of the support forces each
candidate into the support. This proof locates a failure on the actual
path and retains its supported parent. -/

namespace Erdos1052Path

theorem supported_composite_half {Q : Finset ℕ} {b L : ℕ} (hb : 0 < b)
    (hb2 : 2 ∣ b) (hb3 : 3 ∣ b)
    (root : 2^L*b+1 ∈ Q)
    (closed : ∀ p ∈ Q, ∀ r : ℕ, r.Prime → 3 < r → r ∣ p+1 → r ∈ Q)
    (blocked : ¬ ∀ j < L, (2^j*b+1).Prime) :
    ∃ j < L, 2^(j+1)*b+1 ∈ Q ∧
      (2^(j+1)*b+1)+1 = 2*(2^j*b+1) ∧
      19 < 2^j*b+1 ∧ (2^j*b+1)%2=1 ∧ (2^j*b+1)%3=1 ∧ ¬ (2^j*b+1).Prime := by
  let node (j : ℕ) := 2^j*b+1
  have link (j) : node (j+1)+1 = 2*node j := by dsimp [node]; rw [pow_succ]; ring
  have divs (j) : node j % 2 = 1 ∧ node j % 3 = 1 := by
    have h2 : 2 ∣ 2^j*b := dvd_mul_of_dvd_right hb2 _
    have h3 : 3 ∣ 2^j*b := dvd_mul_of_dvd_right hb3 _
    dsimp only [node]
    omega
  have big (j) : 3 < node j := by
    have hp : 0 < 2^j*b := Nat.mul_pos (by positivity) hb
    have h2 : 2 ∣ 2^j*b := dvd_mul_of_dvd_right hb2 _
    have h3 : 3 ∣ 2^j*b := dvd_mul_of_dvd_right hb3 _
    dsimp only [node]
    omega
  have composite_big (j) (hc : ¬ (node j).Prime) : 19 < node j := by
    have hfin : ∀ x : Fin 20, 3 < x.val → x.val % 2 = 1 → x.val % 3 = 1 → x.val.Prime := by decide
    by_contra! hsmall
    exact hc (hfin ⟨node j, by omega⟩ (big j) (divs j).1 (divs j).2)
  by_contra hnone
  have step {j} (hj : j<L) (hpar : node (j+1) ∈ Q) : (node j).Prime ∧ node j ∈ Q := by
    have hp : (node j).Prime := by
      by_contra hc
      exact hnone ⟨j,hj,hpar,link j,composite_big j hc,(divs j).1,(divs j).2,hc⟩
    exact ⟨hp, closed _ hpar _ hp (big j) (by rw [link]; exact dvd_mul_left _ _)⟩
  have back : ∀ d, d ≤ L → node (L-d) ∈ Q := by
    intro d
    induction d with
    | zero => intro _; simpa only [Nat.sub_zero] using root
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have he : L-d = (L-(d+1))+1 := by omega
      rw [he] at hprev
      exact (step (by omega) hprev).2
  apply blocked
  intro j hj
  have hp := back (L-(j+1)) (by omega)
  rw [show L - (L-(j+1)) = j+1 by omega] at hp
  exact (step hj hp).1

theorem wheel_for_small_b {b : ℕ} (hb : 0 < b) (hsize : b < 20)
    (hb2 : 2 ∣ b) (hb3 : 3 ∣ b) : ¬ ∀ j < 18, (2^j*b+1).Prime := by
  intro h
  have cases : b=6 ∨ b=12 ∨ b=18 := by omega
  rcases cases with rfl | rfl | rfl
  · exact (by decide : ¬ Nat.Prime (2^2*6+1)) (h 2 (by decide))
  · exact (by decide : ¬ Nat.Prime (2^1*12+1)) (h 1 (by decide))
  · exact (by decide : ¬ Nat.Prime (2^3*18+1)) (h 3 (by decide))

end Erdos1052Path

namespace Erdos1052Path

/-- A branching point on a chain descending from an actual supported root.
Both children divide the same half, and neither exceeds one fifth of it. -/
def HasBranch (Q : Finset ℕ) (b : ℕ) : Prop :=
  ∃ j < 18, ∃ r ∈ Q, ∃ s ∈ Q,
    let u := 2^j*b+1
    2^(j+1)*b+1 ∈ Q ∧ ¬ u.Prime ∧ 19 < u ∧ r.Prime ∧ s.Prime ∧
      3 < r ∧ 3 < s ∧ r ≠ s ∧ r*s ∣ u ∧ 5*r ≤ u ∧ 5*s ≤ u

theorem branch_of_support {Q : Finset ℕ} {b : ℕ} (hb : 0 < b)
    (hb2 : 2 ∣ b) (hb3 : 3 ∣ b) (hmiss : ¬40755 ∣ b) (root : 2^18*b+1 ∈ Q)
    (closed : ∀ p ∈ Q, ∀ r : ℕ, r.Prime → 3 < r → r ∣ p+1 → r ∈ Q)
    (split : ∀ {p u : ℕ}, p ∈ Q → p+1=2*u → 2 ≤ u →
      u%2=1 → u%3=1 → ¬u.Prime →
      ∃ r ∈ Q, ∃ s ∈ Q, r.Prime ∧ s.Prime ∧ 3 < r ∧ 3 < s ∧ r ≠ s ∧ r*s ∣ p+1) :
    HasBranch Q b := by
  have blocked : ¬ ∀ j < 18, (2^j*b+1).Prime := by
    by_cases h : 20 ≤ b
    · exact fun hp => hmiss (PrimeDoublingWheel.forty_thousand_seven_fifty_five_dvd h hp)
    · exact wheel_for_small_b hb (by omega) hb2 hb3
  obtain ⟨j, hj, hp, he, hbig, hodd, hmod, hc⟩ :=
    supported_composite_half hb hb2 hb3 root closed blocked
  obtain ⟨r, hrQ, s, hsQ, hr, hs, hr3, hs3, hne, hrs⟩ :=
    split hp he (by omega) hodd hmod hc
  have cop : Nat.Coprime (r*s) 2 := Nat.coprime_two_right.mpr
    ((hr.odd_of_ne_two (by omega)).mul (hs.odd_of_ne_two (by omega)))
  have hd := cop.dvd_mul_left.mp (he ▸ hrs)
  have hle := Nat.le_of_dvd (by omega : 0 < 2^j*b+1) hd
  have hr5 : 5 ≤ r := by have := hr.odd_of_ne_two (by omega); obtain ⟨t, ht⟩ := this; omega
  have hs5 : 5 ≤ s := by have := hs.odd_of_ne_two (by omega); obtain ⟨t, ht⟩ := this; omega
  exact ⟨j, hj, r, hrQ, s, hsQ, hp, hc, hbig, hr, hs, hr3, hs3, hne, hd,
    (Nat.mul_le_mul_right r hs5).trans (Nat.mul_comm s r ▸ hle),
    (Nat.mul_le_mul_right s hr5).trans hle⟩

/-- The exponent-eleven residual balance puts the two children in the
support left after removing the fixed factors. -/
theorem residual_seed_branch {Q : Finset ℕ} {a b : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ 3 < q)
    (bal : (2^a+1)*8192*(∏ q ∈ Q, (q+1)) = 2^(a+1)*6561*(∏ q ∈ Q, q))
    (hb : 0 < b) (hb2 : 2 ∣ b) (hb3 : 3 ∣ b) (hmiss : ¬40755 ∣ b)
    (hprime : (2^18*b+1).Prime) (hseed : 2^18*b+1 ∣ 2^a+1) : HasBranch Q b := by
  have hb' : 3 < 2^18*b+1 := by norm_num; omega
  exact branch_of_support hb hb2 hb3 hmiss
    (Erdos1052Root.residual_seed_mem hQ bal hprime hb' hseed)
    (Erdos1052Root.residual_successor_closed hQ bal)
    (Erdos1052Root.composite_half_successor_children hQ bal)

end Erdos1052Path

namespace Erdos1052Path

private theorem three_dvd_predecessor {z : ℕ} (hz : ¬ 3 ∣ z) (hn : ¬ 3 ∣ z+1) :
    3 ∣ z-1 := by
  have hzero : z%3 ≠ 0 := fun h => hz (Nat.dvd_of_mod_eq_zero h)
  have htwo : z%3 ≠ 2 := by
    intro h
    apply hn
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, h]
  have hres := Nat.mod_lt z (by decide : 0 < 3)
  have h := Nat.mod_add_div z 3
  exact ⟨z/3, by omega⟩

/-- A high dyadic seed prime pays a factor of three in its successor, lies
in one narrow residue class, or has an actual branching point below it. -/
theorem high_seed_cases {Q : Finset ℕ} {a q : ℕ} (ha : 2^18 ∣ a)
    (hq : q.Prime) (hq3 : 3 < q) (hseed : q ∣ 2^a+1)
    (route : ∀ {b : ℕ}, 0 < b → 2 ∣ b → 3 ∣ b → ¬40755 ∣ b →
      q = 2^18*b+1 → HasBranch Q b) :
    3 ∣ q+1 ∨ 2^19*40755 ∣ q-1 ∨ HasBranch Q ((q-1)/2^18) := by
  obtain ⟨m, hm⟩ := ha
  have hd : q ∣ (2^m)^(2^18)+1 := by rwa [← pow_mul, Nat.mul_comm m, ← hm]
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq (by omega) hd
  norm_num1 at hk ⊢
  have hn3 : ¬ 3 ∣ q := fun h => (by omega : 3 ≠ q)
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h)
  by_cases hcharge : 3 ∣ q+1
  · exact Or.inl hcharge
  by_cases hcong : 40755 ∣ 2*k
  · obtain ⟨t, ht⟩ := (by decide : Nat.Coprime 40755 2).dvd_mul_left.mp hcong
    refine Or.inr (Or.inl ⟨t, ?_⟩)
    rw [hk, ht, Nat.add_sub_cancel]
    ring
  · right; right
    have heq : q-1 = 262144*(2*k) := by rw [hk, Nat.add_sub_cancel]; ring
    have hthree := three_dvd_predecessor hn3 hcharge
    have hb3 := (by decide : Nat.Coprime 3 262144).dvd_mul_left.mp (heq ▸ hthree)
    have hb : (q-1)/262144 = 2*k := by rw [heq, Nat.mul_div_cancel_left]; decide
    rw [hb]
    apply route (by omega) (dvd_mul_right _ _) hb3 hcong
    norm_num1
    omega

theorem residual_high_seed_cases {Q : Finset ℕ} {a q : ℕ}
    (hQ : ∀ p ∈ Q, p.Prime ∧ 3 < p)
    (bal : (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p))
    (ha : 2^18 ∣ a) (hq : q.Prime) (hq3 : 3 < q) (hseed : q ∣ 2^a+1) :
    3 ∣ q+1 ∨ 2^19*40755 ∣ q-1 ∨ HasBranch Q ((q-1)/2^18) := by
  apply high_seed_cases ha hq hq3 hseed
  rintro b hb hb2 hb3 hmiss rfl
  exact residual_seed_branch hQ bal hb hb2 hb3 hmiss hq hseed

end Erdos1052Path

namespace Erdos1052Root

/-- The literal physical support consists of primes greater than three. -/
theorem upn_support_primes (n : ℕ) :
    ∀ p ∈ n.primeFactors.filter (fun q => 3 < q), p.Prime ∧ 3 < p := by
  intro p hp
  obtain ⟨hpn, hp3⟩ := Finset.mem_filter.mp hp
  exact ⟨Nat.prime_of_mem_primeFactors hpn, hp3⟩

private theorem upn_mem_of_dvd_two_mul {n r : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hr : r.Prime) (hr3 : 3 < r)
    (hd : r ∣ 2 * n) : r ∈ n.primeFactors.filter (fun q => 3 < q) := by
  have hdn : r ∣ n := (hr.dvd_mul.mp hd).resolve_left
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hdn, hn.2.ne'⟩, hr3⟩

/-- Every prime greater than three in the support has exponent one. -/
theorem upn_extra_simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3)
    (hp : p ∈ n.primeFactors.filter (fun q => 3 < q)) : n.factorization p = 1 := by
  obtain ⟨hpn, hp3⟩ := Finset.mem_filter.mp hp
  have pp := Nat.prime_of_mem_primeFactors hpn
  have hpos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hpn)
  by_contra hne
  have hsq := (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr
    (by omega : 2 ≤ n.factorization p)
  have := (hsingle p).mp ⟨pp, by omega, hsq⟩
  omega

/-- A simple supported component divides the exact unitary divisor product. -/
theorem upn_successor_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3)
    (hp : p ∈ n.primeFactors.filter (fun q => 3 < q)) : p + 1 ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
  simpa only [upn_extra_simple hn hsingle hp, pow_one, Nat.add_comm] using
    (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) (Finset.mem_filter.mp hp).1)

/-- All prime successor divisors greater than three stay in the physical
support, independently of any chosen residual identity. -/
theorem upn_successor_closed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3) :
    ∀ p ∈ n.primeFactors.filter (fun q => 3 < q),
      ∀ r : ℕ, r.Prime → 3 < r → r ∣ p + 1 →
        r ∈ n.primeFactors.filter (fun q => 3 < q) := by
  intro p hp r hr hr3 hd
  exact upn_mem_of_dvd_two_mul hn hr hr3 (hd.trans (upn_successor_dvd hn hsingle hp))

/-- Every prime greater than three in the actual dyadic seed belongs to the
physical support. This does not require a singleton repeated-prime assumption. -/
theorem upn_seed_mem {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < n.factorization 2) (hr : r.Prime) (hr3 : 3 < r)
    (hd : r ∣ 2 ^ n.factorization 2 + 1) :
    r ∈ n.primeFactors.filter (fun q => 3 < q) := by
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ha.ne'
  have hseed : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa only [Nat.add_comm] using
      (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2)
  exact upn_mem_of_dvd_two_mul hn hr hr3 (hd.trans hseed)

/-- A composite odd half-successor coprime to three has two distinct physical
prime children. Repetition would force an odd prime square other than three. -/
theorem upn_composite_half_successor_children {n p u : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = 3)
    (hp : p ∈ n.primeFactors.filter (fun q => 3 < q))
    (he : p + 1 = 2 * u) (hu : 2 ≤ u)
    (hu2 : u % 2 = 1) (hu3 : u % 3 = 1) (hcomp : ¬ u.Prime) :
    ∃ r ∈ n.primeFactors.filter (fun q => 3 < q),
      ∃ s ∈ n.primeFactors.filter (fun q => 3 < q),
        r.Prime ∧ s.Prime ∧ 3 < r ∧ 3 < s ∧ r ≠ s ∧ r * s ∣ p + 1 := by
  obtain ⟨v, w, hv, hw, hvw⟩ := (Nat.not_prime_iff_exists_mul_eq hu).mp hcomp
  obtain ⟨r, hr, hrv⟩ := Nat.exists_prime_and_dvd (by rintro rfl; simp_all : v ≠ 1)
  obtain ⟨s, hs, hsw⟩ := Nat.exists_prime_and_dvd (by rintro rfl; simp_all : w ≠ 1)
  have hrs : r * s ∣ p + 1 :=
    he ▸ (hvw ▸ (Nat.mul_dvd_mul hrv hsw)).trans (dvd_mul_left _ _)
  have large {b : ℕ} (hb : b.Prime) (hbu : b ∣ u) : 3 < b := by
    have := hb.two_le
    by_contra! h
    have : b = 2 ∨ b = 3 := by omega
    rcases this with rfl | rfl <;> omega
  have hr3 := large hr (hvw ▸ (hrv.trans (dvd_mul_right _ _)))
  have hs3 := large hs (hvw ▸ (hsw.trans (dvd_mul_left _ _)))
  have hne : r ≠ s := by
    rintro rfl
    have cop : Nat.Coprime (r * r) 2 :=
      ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega)).mul_left
        ((Nat.coprime_primes hr Nat.prime_two).mpr (by omega))
    have hsq : r ^ 2 ∣ n := by
      simpa only [pow_two] using
        cop.dvd_mul_left.mp (hrs.trans (upn_successor_dvd hn hsingle hp))
    have := (hsingle r).mp ⟨hr, by omega, hsq⟩
    omega
  exact ⟨r, upn_successor_closed hn hsingle p hp r hr hr3 ((dvd_mul_right _ _).trans hrs),
    s, upn_successor_closed hn hsingle p hp s hs hs3 ((dvd_mul_left _ _).trans hrs),
    hr, hs, hr3, hs3, hne, hrs⟩

end Erdos1052Root

namespace Erdos1052Path

/-- In the full prime support the branching assertion holds whenever three
is the sole repeated odd prime, for every exponent at three. -/
theorem unitary_perfect_seed_branch {n b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=3)
    (ha : 0 < n.factorization 2)
    (hb : 0 < b) (hb2 : 2 ∣ b) (hb3 : 3 ∣ b) (hmiss : ¬40755 ∣ b)
    (hq : (2^18*b+1).Prime) (hseed : 2^18*b+1 ∣ 2^(n.factorization 2)+1) :
    HasBranch (n.primeFactors.filter (fun q => 3 < q)) b := by
  have hq3 : 3 < 2^18*b+1 := by norm_num; omega
  exact branch_of_support hb hb2 hb3 hmiss
    (Erdos1052Root.upn_seed_mem hn ha hq hq3 hseed)
    (Erdos1052Root.upn_successor_closed hn hsingle)
    (Erdos1052Root.upn_composite_half_successor_children hn hsingle)

theorem unitary_perfect_high_seed_cases {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsingle : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (ha : 2^18 ∣ n.factorization 2) (hq : q.Prime) (hq3 : 3 < q)
    (hseed : q ∣ 2^(n.factorization 2)+1) :
    3 ∣ q+1 ∨ 2^19*40755 ∣ q-1 ∨
      HasBranch (n.primeFactors.filter (fun p => 3 < p)) ((q-1)/2^18) := by
  have hpos : 0 < n.factorization 2 := by
    by_contra! hz
    rw [show n.factorization 2 = 0 by omega] at hseed
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < q)) hseed
  apply high_seed_cases ha hq hq3 hseed
  rintro b hb hb2 hb3 hmiss rfl
  exact unitary_perfect_seed_branch hn hsingle hpos hb hb2 hb3 hmiss hq hseed

end Erdos1052Path
