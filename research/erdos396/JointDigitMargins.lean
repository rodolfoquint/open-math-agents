import Mathlib

/-!
# Counting safe residue classes for Erdős 396

For a prime p, length L, and eligible endpoint n ≥ L, write M for the exponent
of p in the central binomial coefficient minus its exponent in the product of
the L consecutive integers ending at n. The original problem asks whether
every length admits an endpoint with M ≥ 0 at every prime.

The digit recursion simultaneously doubles n and subtracts L. Its score is
the number of outgoing carries minus the number of outgoing borrows.
Subtracting the exponent in L! gives M. For L < p^m, the finite recursion
counts the residue classes modulo p^m for which *every* eligible lift pays p.
The representative p^m − 1 attains the maximum possible margin,
m minus the exponent of p in L!. Finite sets of safe choices glue by the
Chinese remainder theorem, and their exact class counts multiply. For an odd
prime, even a further coprime constraint on the high digits preserves the
local safety criterion because arbitrarily far lifts attain the same minimum
margin. At 2, a finite binary digit-weight test handles general progressions.
For length 19, exactly 384 classes modulo 3^8 * 5^3 pay both 3 and 5 at
every eligible lift.

In the opposite direction, any arithmetic progression of starting points
contains arbitrarily distant runs of L failing endpoints. One prime above any
chosen cutoff witnesses arbitrarily deep deficits throughout these runs.
For example, the three endpoints 17 * 61^k + j for 0 ≤ j < 3 and k ≥ 1
each have zero central-binomial supply at 61 and window demand k. The start
is 17 modulo 60. A finite set of paid primes and this obstruction can hold
simultaneously. Existence of an endpoint that pays all primes remains open.

Research contribution by @rodolfoquint for the Left to Solve project.
The interval recurrence below credits the earlier large-prime special case.
-/

/-! Joint base-prime carry and borrow accounting for a descending-factorial window
in Erdős problem 396. The signed score counts carries in doubling the endpoint
minus borrows in subtracting the length. -/
namespace Erdos396JointDigits

def carry (p digit incoming : ℕ) : ℕ := (2*digit+incoming)/p
def borrow (digit lengthDigit incoming : ℕ) : ℕ := if digit < lengthDigit+incoming then 1 else 0

/-- Read precisely m low digits of n and L, least significant first. -/
def score (p : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 0
  | m+1,n,L,c,b =>
    let u := carry p (n%p) c
    let v := borrow (n%p) (L%p) b
    (u:ℤ)-v + score p m (n/p) (L/p) u v

theorem factorial_block {p : ℕ} (hp : p.Prime) (t r : ℕ) (hr : r<p) :
    (p*t+r).factorial.factorization p = t.factorial.factorization p+t := by
  induction r with
  | zero => simpa using Nat.factorization_factorial_mul (n:=t) hp
  | succ r ih =>
    have hd : ¬p∣p*t+(r+1) := by
      intro d
      have dv : p∣r+1 := (Nat.dvd_add_right (dvd_mul_right p t)).mp d
      have le := Nat.le_of_dvd (by omega : 0<r+1) dv
      omega
    rw [Nat.add_succ,Nat.factorial_succ,Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
    simp only [Finsupp.add_apply]
    have hz := Nat.factorization_eq_zero_of_not_dvd hd
    rw [Nat.add_succ] at hz
    rw [hz,zero_add,ih (by omega)]

theorem factorial_step {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n.factorial.factorization p = (n/p).factorial.factorization p + n/p := by
  have h := factorial_block hp (n/p) (n%p) (Nat.mod_lt _ hp.pos)
  rwa [Nat.div_add_mod] at h

theorem double_step {p : ℕ} (hp : 0<p) (n c : ℕ) :
    (2*n+c)/p = 2*(n/p)+carry p (n%p) c := by
  have h : 2*n+c=p*(2*(n/p))+(2*(n%p)+c) := by
    nlinarith only [Nat.mod_add_div n p]
  rw [h,Nat.mul_add_div hp]
  rfl

theorem borrow_step {p n L b : ℕ} (hp : 0<p) (hb : b≤1) (hn : L+b≤n) :
    n/p = (n-L-b)/p + L/p + borrow (n%p) (L%p) b := by
  let z := n-L-b
  let low := z%p + L%p+b
  have balance : z+L+b=n := by dsimp [z]; omega
  have split : n = p*(z/p+L/p)+low := by
    dsimp only [low]
    nlinarith only [balance,Nat.mod_add_div z p,Nat.mod_add_div L p]
  have quot : n/p=z/p+L/p+low/p := by
    conv_lhs => rw [split,Nat.mul_add_div hp]
  have rem : n%p=low%p := by
    conv_lhs => rw [split,Nat.mul_add_mod]
  have zlt := Nat.mod_lt z hp
  have llt := Nat.mod_lt L hp
  have lim : low<2*p := by dsimp only [low]; omega
  change n/p=z/p+L/p+borrow (n%p) (L%p) b
  by_cases h : low<p
  · rw [Nat.div_eq_of_lt h] at quot
    rw [Nat.mod_eq_of_lt h] at rem
    have ok : ¬n%p<L%p+b := by dsimp only [low] at rem; omega
    simpa [borrow,ok] using quot
  · have h1 : low/p=1 := Nat.div_eq_of_lt_le (by simpa using le_of_not_gt h) (by simpa using lim)
    have decomp := Nat.mod_add_div low p
    rw [h1,Nat.mul_one,←rem] at decomp
    have yes : n%p<L%p+b := by dsimp only [low] at decomp; omega
    simpa [borrow,yes,h1] using quot

def factorialVal (p n : ℕ) : ℤ := n.factorial.factorization p

/-- The accumulator for a suffix with one incoming carry and one incoming
borrow. Keeping the valuation of L! here removes the fixed row demand. -/
def potential (p n L c b : ℕ) : ℤ :=
  factorialVal p (2*n+c)+factorialVal p (n-L-b)+factorialVal p L-3*factorialVal p n

theorem factorialVal_step {p : ℕ} (hp : p.Prime) (n : ℕ) :
    factorialVal p n = factorialVal p (n/p)+(n/p:ℕ) := by
  unfold factorialVal
  exact_mod_cast factorial_step hp n

theorem potential_step {p n L c b : ℕ} (hp : p.Prime) (hb : b≤1) (hL : L+b≤n) :
    potential p n L c b = (carry p (n%p) c:ℤ) - borrow (n%p) (L%p) b +
      potential p (n/p) (L/p) (carry p (n%p) c) (borrow (n%p) (L%p) b) := by
  have hc := double_step hp.pos n c
  have hv := borrow_step hp.pos hb hL
  have hd : (n-L-b)/p = n/p - L/p - borrow (n%p) (L%p) b := by
    calc
      _ = n/p - (L/p+borrow (n%p) (L%p) b) := by
        rw [hv,Nat.add_assoc,Nat.add_sub_cancel]
      _ = _ := (Nat.sub_sub _ _ _).symm
  unfold potential
  conv_lhs =>
    rw [factorialVal_step hp (2*n+c),factorialVal_step hp (n-L-b),factorialVal_step hp L,
      factorialVal_step hp n]
  rw [hc,hd]
  omega

theorem carry_le_one {p x c : ℕ} (hp : 0 < p) (hx : x<p) (hc : c≤1) :
    carry p x c≤1 := by
  have h : (2*x+c)/p<2 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  exact Nat.le_of_lt_succ h

theorem borrow_le_one (x y b : ℕ) : borrow x y b≤1 := by unfold borrow; split <;> decide

/-- For an eligible endpoint, processing every digit computes the complete
signed factorial balance, including the incoming-state generalization. -/
theorem score_eq_potential {p : ℕ} (hp : p.Prime) (m n L c b : ℕ)
    (hn : n<p^m) (hL : L+b≤n) (hc : c≤1) (hb : b≤1) :
    score p m n L c b = potential p n L c b := by
  induction m generalizing n L c b with
  | zero =>
    simp only [pow_zero] at hn
    have en : n=0 := by omega
    have el : L=0 := by omega
    have eb : b=0 := by omega
    subst n L b
    interval_cases c <;> simp [score,potential,factorialVal]
  | succ m ih =>
    have hn' : n/p < p^m := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hn)
    have hv := borrow_step hp.pos hb hL
    have hL' : L/p + borrow (n%p) (L%p) b ≤ n/p := by
      rw [hv,Nat.add_assoc]
      exact Nat.le_add_left _ _
    rw [score,potential_step hp hb hL]
    rw [ih _ _ _ _ hn' hL' (carry_le_one hp.pos (Nat.mod_lt _ hp.pos) hc) (borrow_le_one _ _ _)]

/-- Exact local supply minus demand for the whole descending factorial. -/
theorem score_margin {p : ℕ} (hp : p.Prime) (m n L : ℕ) (hn : n<p^m) (hL : L≤n) :
    score p m n L 0 0 - factorialVal p L =
      ((Nat.centralBinom n).factorization p : ℤ) - (n.descFactorial L).factorization p := by
  have es : Nat.centralBinom n * n.factorial * n.factorial = (2*n).factorial := by
    simpa only [Nat.centralBinom,two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have ec := congrArg (fun z : ℕ => z.factorization p) es
  have ed := congrArg (fun z : ℕ => z.factorization p) (Nat.factorial_mul_descFactorial hL)
  have dpos : 0<n.descFactorial L := Nat.descFactorial_pos.mpr hL
  rw [Nat.factorization_mul (Nat.mul_ne_zero (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero _))
        (Nat.factorial_ne_zero _),
      Nat.factorization_mul (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero _)] at ec
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) dpos.ne'] at ed
  simp only [Finsupp.add_apply] at ec ed
  rw [score_eq_potential hp m n L 0 0 hn (by omega) (by decide) (by decide)]
  simp only [potential,factorialVal,add_zero,Nat.sub_zero]
  omega

/-- Extending an eligible low-digit prefix preserves all of its low-digit
score. What remains is exactly the factorial contribution of the high part,
with the carry out of the prefix passed into the doubling computation. -/
theorem potential_lift {p : ℕ} (hp : p.Prime) (m x u L c b : ℕ)
    (hx : x<p^m) (hl : L+b≤x) (hc : c≤1) (hb : b≤1) :
    potential p (x+u*p^m) L c b = potential p x L c b +
      (factorialVal p (2*u+(2*x+c)/p^m) - 2*factorialVal p u) := by
  induction m generalizing x L c b with
  | zero =>
    simp only [pow_zero] at hx
    have h0 : x=0 := by omega
    have h1 : L=0 := by omega
    have h2 : b=0 := by omega
    subst x L b
    interval_cases c <;> simp [potential,factorialVal] <;> ring
  | succ m ih =>
    have low : (x+u*p^(m+1))%p=x%p := by rw [pow_succ,←Nat.mul_assoc,Nat.add_mul_mod_self_right]
    have high : (x+u*p^(m+1))/p=x/p+u*p^m := by rw [pow_succ,←Nat.mul_assoc,Nat.add_mul_div_right _ _ hp.pos]
    have hx' : x/p<p^m := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using hx)
    have hborrow := borrow_step hp.pos hb hl
    have hl' : L/p+borrow (x%p) (L%p) b≤x/p := by
      rw [hborrow,Nat.add_assoc]; exact Nat.le_add_left _ _
    have out : (2*(x/p)+carry p (x%p) c)/p^m = (2*x+c)/p^(m+1) := by
      rw [←double_step hp.pos,Nat.div_div_eq_div_mul,pow_succ']
    have lhs := potential_step (n:=x+u*p^(m+1)) (c:=c) hp hb (by omega : L+b≤x+u*p^(m+1))
    rw [low,high] at lhs
    rw [lhs,potential_step (n:=x) (c:=c) hp hb hl]
    rw [ih _ _ _ _ hx' hl' (carry_le_one hp.pos (Nat.mod_lt _ hp.pos) hc) (borrow_le_one _ _ _),out]
    ring

/-- Local supply minus local demand in the original divisibility problem. -/
def margin (p n L : ℕ) : ℤ :=
  ((Nat.centralBinom n).factorization p : ℤ) - (n.descFactorial L).factorization p

theorem margin_eq_potential {p n L : ℕ} (hp : p.Prime) (hl : L≤n) :
    margin p n L = potential p n L 0 0 - factorialVal p L := by
  let m := Nat.log p n+1
  have hn : n<p^m := Nat.lt_pow_of_log_lt hp.one_lt (by dsimp [m]; omega)
  have h := score_margin hp m n L hn hl
  rw [score_eq_potential hp m n L 0 0 hn (by omega) (by decide) (by decide)] at h
  exact h.symm

theorem factorialVal_double {p : ℕ} (hp : p.Prime) (u : ℕ) :
    factorialVal p (2*u)-2*factorialVal p u=((Nat.centralBinom u).factorization p:ℤ) := by
  have h := margin_eq_potential (n:=u) (L:=0) hp (Nat.zero_le u)
  simp [margin,potential,factorialVal] at h ⊢
  omega

theorem factorialVal_succ {p : ℕ} (n : ℕ) :
    factorialVal p (n+1)=factorialVal p n+((n+1).factorization p:ℤ) := by
  simp only [factorialVal,Nat.factorial_succ,Nat.factorization_mul (by omega : n+1≠0)
    (Nat.factorial_ne_zero _),Finsupp.add_apply,Nat.cast_add]
  ring

/-- Exact change in local surplus upon attaching arbitrary high digits. -/
theorem margin_lift {p : ℕ} (hp : p.Prime) (m x u L : ℕ)
    (hx : x<p^m) (hl : L≤x) :
    margin p (x+u*p^m) L = margin p x L + ((Nat.centralBinom u).factorization p:ℤ) +
      (if p^m≤2*x then ((2*u+1).factorization p:ℤ) else 0) := by
  rw [margin_eq_potential hp (by omega),margin_eq_potential hp hl,
    potential_lift hp m x u L 0 0 hx (by omega) (by decide) (by decide)]
  have pos : 0<p^m := pow_pos hp.pos _
  have bound : 2*x<2*p^m := by omega
  simp only [Nat.add_zero]
  by_cases h : p^m≤2*x
  · have div : 2*x/p^m=1 := Nat.div_eq_of_lt_le (by simpa using h) (by simpa using bound)
    rw [div,if_pos h,factorialVal_succ]
    linarith only [factorialVal_double hp u]
  · rw [Nat.div_eq_of_lt (by omega : 2*x<p^m),Nat.add_zero,if_neg h]
    linarith only [factorialVal_double hp u]

theorem paid_prefix {p : ℕ} (hp : p.Prime) (m x L : ℕ) (hx : x<p^m) (hl : L≤x) :
    (∀ u : ℕ, 0 ≤ margin p (x+u*p^m) L) ↔ 0 ≤ margin p x L := by
  constructor
  · intro h; simpa using h 0
  · intro h u
    rw [margin_lift hp m x u L hx hl]
    split <;> positivity

/-- If the low representative lies inside the excluded initial window, the
class contains arbitrarily large endpoints with arbitrarily large shortfalls.
A high isolated digit keeps the central-binomial valuation bounded while
placing a large prime power inside the window. -/
theorem short_prefix_deficit {p : ℕ} (hp : p.Prime) (m x L bound deficit : ℕ)
    (hx : x < L) (hl : L < p^m) :
    ∃ u : ℕ, bound ≤ x + u*p^m ∧ L ≤ x + u*p^m ∧
      margin p (x + u*p^m) L < -(deficit : ℤ) := by
  let t := (Nat.centralBinom x).factorization p + (Nat.centralBinom 1).factorization p +
    bound + deficit + 2
  let k := m + t
  have hmk : m+1 ≤ k := by dsimp [k,t]; omega
  have hpow : p^(m+1) ≤ p^k := Nat.pow_le_pow_right hp.pos hmk
  have hdouble : 2*x < p^k := calc
    2*x < 2*p^m := by omega
    _ ≤ p*p^m := Nat.mul_le_mul_right (p^m) hp.two_le
    _ = p^(m+1) := (pow_succ' p m).symm
    _ ≤ p^k := hpow
  have hlarge : bound ≤ p^k := by
    have h := Nat.lt_pow_self hp.one_lt (n := k)
    dsimp [k,t] at h ⊢
    omega
  have hw : L ≤ x+p^k := by
    have h := Nat.pow_le_pow_right hp.pos (show m ≤ k by omega)
    omega
  have central := margin_lift hp k x 1 0 (by omega) (Nat.zero_le x)
  rw [if_neg (by omega : ¬p^k ≤ 2*x)] at central
  simp only [margin, Nat.descFactorial_zero, Nat.factorization_one,
    Finsupp.zero_apply, Nat.cast_zero, sub_zero, add_zero, one_mul] at central
  have divisor : p^k ∣ (x+p^k).descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    have h := Finset.dvd_prod_of_mem (fun i => x+p^k-i) (Finset.mem_range.mpr hx)
    simpa using h
  have demand := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr hw).ne').mp divisor
  refine ⟨p^t, ?_⟩
  rw [←pow_add, Nat.add_comm t m]
  change bound ≤ x + p^k ∧ L ≤ x + p^k ∧ margin p (x + p^k) L < -(deficit : ℤ)
  refine ⟨by omega, hw, ?_⟩
  unfold margin
  have hgap : (Nat.centralBinom x).factorization p + (Nat.centralBinom 1).factorization p +
      deficit < k := by dsimp [k,t]; omega
  omega

/-- Characterization of residue classes that pay this prime at every eligible
endpoint, including classes whose least representative is too short. -/
theorem safe_residue_iff {p : ℕ} (hp : p.Prime) (m x L : ℕ) (hx : x < p^m) (hl : L < p^m) :
    (∀ u : ℕ, L ≤ x+u*p^m → 0 ≤ margin p (x+u*p^m) L) ↔
      L ≤ x ∧ 0 ≤ margin p x L := by
  constructor
  · intro all
    by_cases elig : L ≤ x
    · exact ⟨elig, by simpa using all 0 (by simpa using elig)⟩
    · obtain ⟨u, _, hlen, hbad⟩ := short_prefix_deficit hp m x L 0 0 (by omega) hl
      have hgood := all u hlen
      omega
  · rintro ⟨elig, paid⟩ u _
    exact (paid_prefix hp m x L hx elig).mpr paid u

end Erdos396JointDigits

/-!
Finite weighted digit distributions for the simultaneous-carry investigation of
Erdős 396. The transition is supplied by the caller. This file proves counting
identities only; no valuation interpretation or existence of universal witnesses
is assumed. Carry/borrow specialization follows the transition specified by the
project team: double the current endpoint digit, subtract the current length
digit, and assign new-carry minus new-borrow as the integer reward.
-/

namespace Erdos396DigitDistribution

open Finset

def run {σ : Type*} (p : ℕ) (step : σ → ℕ → σ) (reward : σ → ℕ → ℤ) :
    ℕ → ℕ → σ → σ × ℤ
  | 0, _, s => (s, 0)
  | m + 1, n, s =>
      let out := run p step reward m (n / p) (step s (n % p))
      (out.1, reward s (n % p) + out.2)

def distribution {σ : Type*} (p : ℕ) (step : σ → ℕ → σ)
    (reward : σ → ℕ → ℤ) (accept : σ → Bool) : ℕ → σ → ℤ → ℕ
  | 0, s, z => if accept s = true ∧ z = 0 then 1 else 0
  | m + 1, s, z => ∑ x ∈ range p,
      distribution p step reward accept m (step s x) (z - reward s x)

theorem distribution_succ_grouped {σ : Type*} [DecidableEq σ]
    (p : ℕ) (step : σ → ℕ → σ) (reward : σ → ℕ → ℤ)
    (accept : σ → Bool) (m : ℕ) (s : σ) (z : ℤ) :
    distribution p step reward accept (m + 1) s z =
      ∑ t ∈ (range p).image (fun x => (step s x, reward s x)),
        ((range p).filter (fun x => (step s x, reward s x) = t)).card *
          distribution p step reward accept m t.1 (z - t.2) := by
  rw [distribution]
  have h := sum_fiberwise_of_maps_to'
    (s := range p) (t := (range p).image (fun x => (step s x, reward s x)))
    (g := fun x => (step s x, reward s x))
    (fun x hx => mem_image_of_mem (fun x => (step s x, reward s x)) hx)
    (fun t => distribution p step reward accept m t.1 (z - t.2))
  simpa only [sum_const, Nat.nsmul_eq_mul] using h.symm

theorem sum_range_digits {β : Type*} [AddCommMonoid β] {p : ℕ}
    (hp : 0 < p) (m : ℕ) (f : ℕ → β) :
    (∑ n ∈ range (p ^ (m + 1)), f n) =
      ∑ x ∈ range p, ∑ q ∈ range (p ^ m), f (p * q + x) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun a _ => p * a.2 + a.1)
  · intro a ha
    obtain ⟨hx, hq⟩ := mem_product.mp ha
    simp only [mem_range] at hx hq ⊢
    rw [pow_succ]
    nlinarith
  · intro a ha b hb hab
    obtain ⟨hax, haq⟩ := mem_product.mp ha
    obtain ⟨hbx, hbq⟩ := mem_product.mp hb
    simp only [mem_range] at hax haq hbx hbq
    have hx : a.1 = b.1 := by
      have := congrArg (fun n => n % p) hab
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hax, Nat.mod_eq_of_lt hbx] using this
    have hq : a.2 = b.2 := by nlinarith
    exact Prod.ext hx hq
  · intro n hn
    have hn' : n < p ^ m * p := by simpa [pow_succ] using hn
    refine ⟨(n % p, n / p), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact mem_range.mpr (Nat.mod_lt _ hp)
    · exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).mpr hn')
    · exact Nat.div_add_mod n p
  · intro a ha
    rfl

theorem distribution_eq_sum {σ : Type*} {p : ℕ} (hp : 0 < p)
    (step : σ → ℕ → σ) (reward : σ → ℕ → ℤ) (accept : σ → Bool)
    (m : ℕ) (s : σ) (z : ℤ) :
    distribution p step reward accept m s z =
      ∑ n ∈ range (p ^ m),
        if accept (run p step reward m n s).1 = true ∧
          (run p step reward m n s).2 = z then 1 else 0 := by
  induction m generalizing s z with
  | zero =>
      simp only [distribution, run, pow_zero, sum_range_one]
      congr 1
      exact propext (and_congr Iff.rfl eq_comm)
  | succ m ih =>
      rw [distribution, sum_range_digits hp]
      apply sum_congr rfl
      intro x hx
      rw [ih]
      apply sum_congr rfl
      intro q hq
      have hx' : x < p := mem_range.mp hx
      have hd : (p * q + x) / p = q := by
        rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hx', Nat.add_zero]
      have hm : (p * q + x) % p = x := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
      change (if accept (run p step reward m q (step s x)).1 = true ∧
          (run p step reward m q (step s x)).2 = z - reward s x then 1 else 0) = _
      rw [run, hd, hm]
      congr 1
      exact propext (and_congr Iff.rfl (by omega))

theorem distribution_eq_card {σ : Type*} {p : ℕ} (hp : 0 < p)
    (step : σ → ℕ → σ) (reward : σ → ℕ → ℤ) (accept : σ → Bool)
    (m : ℕ) (s : σ) (z : ℤ) :
    distribution p step reward accept m s z =
      ((range (p ^ m)).filter fun n =>
        accept (run p step reward m n s).1 = true ∧
        (run p step reward m n s).2 = z).card := by
  rw [distribution_eq_sum hp, card_filter]

def carryBorrowStep (p : ℕ) (s : ℕ × ℕ × ℕ) (x : ℕ) : ℕ × ℕ × ℕ :=
  (s.1 / p, (2 * x + s.2.1) / p, if x < s.1 % p + s.2.2 then 1 else 0)

def carryBorrowReward (p : ℕ) (s : ℕ × ℕ × ℕ) (x : ℕ) : ℤ :=
  (((carryBorrowStep p s x).2.1 : ℕ) : ℤ) - (carryBorrowStep p s x).2.2

def carryBorrowAccept (s : ℕ × ℕ × ℕ) : Bool := decide (s.2.2 = 0)

theorem carry_borrow_distribution {p : ℕ} (hp : 0 < p)
    (m L c b : ℕ) (z : ℤ) :
    distribution p (carryBorrowStep p) (carryBorrowReward p) carryBorrowAccept
      m (L, c, b) z =
      ((range (p ^ m)).filter fun n =>
        (run p (carryBorrowStep p) (carryBorrowReward p) m n (L, c, b)).1.2.2 = 0 ∧
        (run p (carryBorrowStep p) (carryBorrowReward p) m n (L, c, b)).2 = z).card := by
  simpa only [carryBorrowAccept, decide_eq_true_eq] using
    distribution_eq_card hp (carryBorrowStep p) (carryBorrowReward p)
      carryBorrowAccept m (L, c, b) z

theorem carry_borrow_step_bits {p x L c b : ℕ} (hp : 2 ≤ p)
    (hx : x < p) (hc : c ≤ 1) :
    (carryBorrowStep p (L, c, b) x).2.1 ≤ 1 ∧
      (carryBorrowStep p (L, c, b) x).2.2 ≤ 1 := by
  simp only [carryBorrowStep]
  constructor
  · have h : (2 * x + c) / p < 2 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by omega)
    exact Nat.le_of_lt_succ h
  · split <;> omega

end Erdos396DigitDistribution

/-! Exact subtraction acceptance for the team's carry-borrow digit machine.
No primality or carry-bit assumption is needed. -/

namespace Erdos396DigitDistribution

/-- One subtraction digit transports the outstanding borrow exactly. -/
theorem borrow_digit_iff {p n L b : ℕ} (hp : 0 < p) (hb : b ≤ 1) :
    L + b ≤ n ↔ L / p + (if n % p < L % p + b then 1 else 0) ≤ n / p := by
  have hn := Nat.div_add_mod n p
  have hL := Nat.div_add_mod L p
  have hnr := Nat.mod_lt n hp
  have hLr := Nat.mod_lt L hp
  rcases lt_trichotomy (L / p) (n / p) with hlt | heq | hgt
  · have hmul := Nat.mul_le_mul_left p (show L / p + 1 ≤ n / p from hlt)
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    have hle : L + b ≤ n := by omega
    split_ifs <;> omega
  · rw [heq] at hL
    split_ifs with hborrow <;> omega
  · have hmul := Nat.mul_le_mul_left p (show n / p + 1 ≤ L / p from hgt)
    simp only [Nat.mul_add, Nat.mul_one] at hmul
    have hnot : ¬ L + b ≤ n := by omega
    split_ifs <;> omega

/-- After all m digits of n and L have been read, zero borrow means n >= L+b.
The initial carry c is unrestricted, since it does not affect subtraction. -/
theorem run_borrow_zero_iff {p m n L c b : ℕ} (hp : 0 < p)
    (hn : n < p ^ m) (hL : L < p ^ m) (hb : b ≤ 1) :
    (run p (carryBorrowStep p) (carryBorrowReward p) m n (L, c, b)).1.2.2 = 0 ↔
      L + b ≤ n := by
  induction m generalizing n L c b with
  | zero =>
      have hn0 : n = 0 := by simpa using hn
      have hL0 : L = 0 := by simpa using hL
      simp [run, hn0, hL0]
  | succ m ih =>
      have hnq : n / p < p ^ m := (Nat.div_lt_iff_lt_mul hp).mpr (by
        simpa only [pow_succ] using hn)
      have hLq : L / p < p ^ m := (Nat.div_lt_iff_lt_mul hp).mpr (by
        simpa only [pow_succ] using hL)
      change (run p (carryBorrowStep p) (carryBorrowReward p) m (n / p)
        (L / p, (2 * (n % p) + c) / p,
          if n % p < L % p + b then 1 else 0)).1.2.2 = 0 ↔ _
      rw [ih hnq hLq (by split_ifs <;> omega)]
      exact (borrow_digit_iff hp hb).symm

end Erdos396DigitDistribution

/-! Compatibility of the finite counting recursion with the separately proved
signed valuation semantics. No arithmetic interpretation is copied or assumed. -/

namespace Erdos396DigitDistribution

theorem run_score_eq (p m n L c b : ℕ) :
    (run p (carryBorrowStep p) (carryBorrowReward p) m n (L, c, b)).2 =
      Erdos396JointDigits.score p m n L c b := by
  induction m generalizing n L c b with
  | zero => rfl
  | succ m ih =>
      simp only [run, carryBorrowStep, carryBorrowReward,
        Erdos396JointDigits.score, Erdos396JointDigits.carry,
        Erdos396JointDigits.borrow, ih]

theorem distribution_eq_score_card {p : ℕ} (hp : 0 < p)
    (m L c b : ℕ) (z : ℤ) :
    distribution p (carryBorrowStep p) (carryBorrowReward p) carryBorrowAccept
      m (L, c, b) z =
      ((Finset.range (p ^ m)).filter fun n =>
        (run p (carryBorrowStep p) (carryBorrowReward p) m n (L, c, b)).1.2.2 = 0 ∧
        Erdos396JointDigits.score p m n L c b = z).card := by
  simpa only [run_score_eq] using carry_borrow_distribution hp m L c b z

end Erdos396DigitDistribution

/-! Exact cardinalities of eligible endpoints with prescribed local surplus.
The length bound includes all digits of L; dropping it would make final-borrow
acceptance different from the condition L+b <= n. -/

namespace Erdos396DigitDistribution

theorem distribution_eq_eligible_score_card {p : ℕ} (hp : 0 < p)
    (m L c b : ℕ) (z : ℤ) (hL : L < p ^ m) (hb : b ≤ 1) :
    distribution p (carryBorrowStep p) (carryBorrowReward p) carryBorrowAccept
      m (L, c, b) z =
      ((Finset.range (p ^ m)).filter fun n =>
        L + b ≤ n ∧ Erdos396JointDigits.score p m n L c b = z).card := by
  rw [distribution_eq_score_card hp]
  congr 1
  apply Finset.filter_congr
  intro n hn
  rw [run_borrow_zero_iff hp (Finset.mem_range.mp hn) hL hb]

theorem distribution_eq_margin_card {p : ℕ} (hp : p.Prime)
    (m L : ℕ) (z : ℤ) (hL : L < p ^ m) :
    distribution p (carryBorrowStep p) (carryBorrowReward p) carryBorrowAccept
      m (L, 0, 0) (z + Erdos396JointDigits.factorialVal p L) =
      ((Finset.range (p ^ m)).filter fun n =>
        L ≤ n ∧ ((Nat.centralBinom n).factorization p : ℤ) -
          (n.descFactorial L).factorization p = z).card := by
  rw [distribution_eq_eligible_score_card hp.pos m L 0 0 _ hL (by decide)]
  congr 1
  apply Finset.filter_congr
  intro n hn
  simp only [Nat.add_zero]
  apply and_congr_right
  intro hLn
  have hs := Erdos396JointDigits.score_margin hp m n L (Finset.mem_range.mp hn) hLn
  omega

theorem distribution_pos_iff_margin {p : ℕ} (hp : p.Prime)
    (m L : ℕ) (z : ℤ) (hL : L < p ^ m) :
    0 < distribution p (carryBorrowStep p) (carryBorrowReward p) carryBorrowAccept
      m (L, 0, 0) (z + Erdos396JointDigits.factorialVal p L) ↔
      ∃ n, n < p ^ m ∧ L ≤ n ∧ ((Nat.centralBinom n).factorization p : ℤ) -
        (n.descFactorial L).factorization p = z := by
  rw [distribution_eq_margin_card hp m L z hL, Finset.card_pos]
  simp only [Finset.nonempty_def, Finset.mem_filter, Finset.mem_range]

end Erdos396DigitDistribution

namespace Erdos396JointDigits

theorem score_le_digits {p : ℕ} (hp : 0 < p) (m n L c b : ℕ) (hc : c ≤ 1) :
    score p m n L c b ≤ (m : ℤ) := by
  induction m generalizing n L c b with
  | zero => simp [score]
  | succ m ih =>
    have hout := carry_le_one hp (Nat.mod_lt n hp) hc
    have hsub := ih (n/p) (L/p) (carry p (n%p) c) (borrow (n%p) (L%p) b) hout
    rw [score]
    omega

theorem margin_le_digits {p : ℕ} (hp : p.Prime) (m n L : ℕ) (hn : n < p^m) (hl : L ≤ n) :
    margin p n L ≤ (m : ℤ) := by
  have h := score_margin hp m n L hn hl
  have hscore := score_le_digits hp.pos m n L 0 0 (by decide)
  have hval : 0 ≤ factorialVal p L := Nat.cast_nonneg _
  unfold margin
  omega

end Erdos396JointDigits

namespace Erdos396DigitDistribution

open Finset Erdos396JointDigits
open scoped Classical

/-- Add the nonnegative surplus fibers to count precisely the residue classes
whose every eligible lift pays p. The finite score range is certified. -/
theorem count_safe_classes {p : ℕ} (hp : p.Prime) (m L : ℕ) (hL : L < p^m) :
    (∑ z ∈ Icc (0:ℤ) (m:ℤ), distribution p (carryBorrowStep p) (carryBorrowReward p)
      carryBorrowAccept m (L,0,0) (z + factorialVal p L)) =
    ((range (p^m)).filter fun x => ∀ u : ℕ, L ≤ x+u*p^m → 0 ≤ margin p (x+u*p^m) L).card := by
  classical
  let endpoints := (range (p^m)).filter fun x => L ≤ x
  calc
    _ = ∑ z ∈ Icc (0:ℤ) (m:ℤ), (endpoints.filter (fun x => margin p x L = z)).card := by
        apply sum_congr rfl
        intro z _
        rw [distribution_eq_margin_card hp m L z hL]
        congr 1
        ext x
        constructor
        · intro hx
          obtain ⟨hr,hl,hz⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hl⟩,hz⟩
        · intro hx
          obtain ⟨he,hz⟩ := mem_filter.mp hx
          obtain ⟨hr,hl⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨hr,hl,hz⟩
    _ = (endpoints.filter (fun x => margin p x L ∈ Icc (0:ℤ) (m:ℤ))).card :=
        sum_card_fiberwise_eq_card_filter endpoints _ _
    _ = _ := by
        simp only [endpoints,filter_filter,mem_Icc]
        congr 1
        apply filter_congr
        intro x hx
        rw [safe_residue_iff hp m x L (mem_range.mp hx) hL]
        exact ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,margin_le_digits hp m x L (mem_range.mp hx) h.1⟩⟩

end Erdos396DigitDistribution

namespace Erdos396JointDigits

theorem central_factorization_zero {p d : ℕ} (hp : p.Prime) (hd : 2*d < p) :
    (Nat.centralBinom d).factorization p = 0 := by
  have hd' : d < p := by omega
  have h := score_margin hp 1 d 0 (by simpa using hd') (Nat.zero_le _)
  simpa [score, carry, borrow, factorialVal, Nat.mod_eq_of_lt hd',
    Nat.div_eq_of_lt hd] using h.symm

/-- Every arithmetic progression of starting positions contains arbitrarily far
runs of L successive failing windows. One prime, chosen above any prescribed
cutoff before the distance and shortfall, witnesses every failure in the run. -/
theorem deficient_runs_in_progression (M a L cutoff : ℕ) (hM : 0 < M) :
    ∃ p : ℕ, p.Prime ∧ cutoff < p ∧
      ∀ bound deficit : ℕ, ∃ N : ℕ, N ≡ a [MOD M] ∧ bound ≤ N ∧ L ≤ N ∧
        ∀ j < L, margin p (N+j) L < -(deficit : ℤ) := by
  let c := a+M
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (2*c+2*L+cutoff+1)
  have hcx : 2*c < p := by omega
  have hcp : M < p := by dsimp [c] at hpge; omega
  have cop := hp.coprime_iff_not_dvd.mpr (show ¬p ∣ M by
    intro h
    have := Nat.le_of_dvd hM h
    omega)
  refine ⟨p,hp,by omega,?_⟩
  intro bound deficit
  let s := bound+deficit+L+2
  let k := M.totient*s
  have hsk : s ≤ k := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hM)
  have hkpos : 1 ≤ k := by dsimp [s] at hsk; omega
  have hpk : p ≤ p^k := by simpa using Nat.pow_le_pow_right hp.pos hkpos
  have hkp := Nat.lt_pow_self (n:=k) hp.one_lt
  have hN := Nat.le_mul_of_pos_left (p^k) (by dsimp [c]; omega : 0 < c)
  have hu : p^k ≡ 1 [MOD M] := by
    simpa [k,pow_mul] using (Nat.ModEq.pow_totient cop).pow s
  have hcmod : c ≡ a [MOD M] := Nat.add_mod_right a M
  have hstart : c*p^k ≡ c [MOD M] := by simpa using hu.mul_left c
  refine ⟨c*p^k, hstart.trans hcmod, ?_, ?_, ?_⟩
  · dsimp [s] at hsk; omega
  · dsimp [s] at hsk; omega
  intro j hj
  have hjp : 2*j < p := by omega
  have hjk : 2*j < p^k := by omega
  have central := margin_lift hp k j c 0 (by omega) (Nat.zero_le _)
  rw [if_neg (by omega : ¬p^k ≤ 2*j)] at central
  simp only [margin,Nat.descFactorial_zero,Nat.factorization_one,Finsupp.zero_apply,
    Nat.cast_zero,sub_zero,add_zero,central_factorization_zero hp hcx,
    central_factorization_zero hp hjp] at central
  have elig : L ≤ j+c*p^k := by dsimp [s] at hsk; omega
  have divisor : p^k ∣ (j+c*p^k).descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    have hd := Finset.dvd_prod_of_mem (fun i => j+c*p^k-i) (Finset.mem_range.mpr hj)
    exact (Nat.dvd_mul_left _ c).trans (by simpa using hd)
  have demand := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr elig).ne').mp divisor
  unfold margin
  rw [Nat.add_comm (c*p^k) j]
  dsimp [s] at hsk
  omega

/-- In particular no positive-modulus progression of starting positions can
guarantee even one success among the next L consecutive window endpoints. -/
theorem failing_runs_in_progression (M a L bound : ℕ) (hM : 0 < M) :
    ∃ N : ℕ, N ≡ a [MOD M] ∧ bound ≤ N ∧ L ≤ N ∧
      ∀ j < L, ¬(N+j).descFactorial L ∣ (N+j).centralBinom := by
  obtain ⟨p, _, _, bad⟩ := deficient_runs_in_progression M a L 0 hM
  obtain ⟨N,hmod,hsize,hlen,hbad⟩ := bad bound 0
  refine ⟨N,hmod,hsize,hlen,?_⟩
  intro j hj hdiv
  have hle := (Nat.factorization_le_iff_dvd
    (Nat.descFactorial_pos.mpr (by omega : L ≤ N+j)).ne' (Nat.centralBinom_ne_zero _)).mpr hdiv p
  have h := hbad j hj
  unfold margin at h
  omega

end Erdos396JointDigits

namespace Erdos396JointDigits

/-- A low block with no final doubling carry contributes independently. -/
theorem central_lift_no_carry {p : ℕ} (hp : p.Prime) (m x u : ℕ) (h : 2*x < p^m) :
    (Nat.centralBinom (x+u*p^m)).factorization p =
      (Nat.centralBinom x).factorization p + (Nat.centralBinom u).factorization p := by
  have eqn := margin_lift hp m x u 0 (by omega) (Nat.zero_le x)
  rw [if_neg (by omega : ¬p^m ≤ 2*x)] at eqn
  simp [margin] at eqn
  exact_mod_cast eqn

/-- An integer with t isolated digits equal to one in radix Q. -/
def sparseOnes (Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => 1+sparseOnes Q t*Q

theorem sparseOnes_modEq {Q M : ℕ} (hmod : Q ≡ 1 [MOD M]) (t : ℕ) :
    sparseOnes Q t ≡ t [MOD M] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := (ih.mul hmod).add_left 1
    simpa [sparseOnes,Nat.add_comm] using h

theorem sparseOnes_ge {Q : ℕ} (hQ : 0 < Q) (t : ℕ) : t ≤ sparseOnes Q t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := Nat.le_mul_of_pos_right (sparseOnes Q t) hQ
    rw [sparseOnes]
    omega

theorem sparseOnes_central {p : ℕ} (hp : p.Prime) (hodd : 2 < p) (d t : ℕ) (hd : 0 < d) :
    (Nat.centralBinom (sparseOnes (p^d) t)).factorization p = 0 := by
  have hq : p ≤ p^d := by simpa using Nat.pow_le_pow_right hp.pos hd
  induction t with
  | zero => simp [sparseOnes]
  | succ t ih =>
    rw [sparseOnes,central_lift_no_carry hp d 1 _ (by omega),
      central_factorization_zero hp (d:=1) (by omega),ih,Nat.add_zero]

/-- At every odd prime the minimum margin of an eligible low block is attained
arbitrarily far out, even after prescribing any residue of the high part
modulo an integer coprime to p. -/
theorem odd_minimum_in_coprime_class {p M : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hM : 0 < M) (hcop : p.Coprime M) (m x L a bound : ℕ) (hx : x < p^m) (hL : L ≤ x) :
    ∃ u : ℕ, u ≡ a [MOD M] ∧ bound ≤ u ∧ margin p (x+u*p^m) L = margin p x L := by
  let Q := p^M.totient
  have hd := Nat.totient_pos.mpr hM
  have hQ : 0 < Q := pow_pos hp.pos _
  have hmod : Q ≡ 1 [MOD M] := Nat.ModEq.pow_totient hcop
  let t := a + bound*M
  let v := sparseOnes Q t
  let u := v*Q
  have ht : t ≡ a [MOD M] := Nat.add_mul_mod_self_right a bound M
  have hv : v ≡ t [MOD M] := sparseOnes_modEq hmod t
  have hstart : u ≡ a [MOD M] := by simpa [u] using (hv.trans ht).mul hmod
  have hsize : bound ≤ u := calc
    bound ≤ bound*M := Nat.le_mul_of_pos_right _ hM
    _ ≤ t := Nat.le_add_left _ _
    _ ≤ v := sparseOnes_ge hQ t
    _ ≤ u := Nat.le_mul_of_pos_right _ hQ
  have hprimeQ : p ∣ Q := dvd_pow_self _ hd.ne'
  have hu : p ∣ u := dvd_mul_of_dvd_right hprimeQ v
  have hu' : ¬p ∣ 2*u+1 := fun h => hp.not_dvd_one
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right hu 2)).mp h)
  have hcent := central_lift_no_carry hp M.totient 0 v (by simpa using hQ)
  have hz : (Nat.centralBinom u).factorization p = 0 := by
    simpa [u,Q,sparseOnes_central hp hodd _ t hd,v] using hcent
  refine ⟨u,hstart,hsize,?_⟩
  rw [margin_lift hp m x u L hx hL,hz,Nat.factorization_eq_zero_of_not_dvd hu']
  simp

end Erdos396JointDigits

/-! Short low-digit prefixes have arbitrarily deep deficits even when the high
parameter is restricted to an auxiliary progression coprime to the base prime.
This extends `Erdos396JointDigits.short_prefix_deficit`, using the Euler-period
construction from the team's `deficient_runs_in_progression`. The underlying
carry-free prime-power obstruction is classical; see Carl Pomerance, "Divisors
of the Middle Binomial Coefficient", Amer. Math. Monthly 122 (2015), Theorem 1.
No new simultaneous-success or density assertion is made. -/

namespace Erdos396JointDigits

/-- The residue restriction is on the high parameter `u`. Any short low prefix
`x < L` remains obstructed on every auxiliary progression coprime to `p`. -/
theorem short_prefix_deficit_in_progression {p : ℕ} (hp : p.Prime)
    (M a m x L bound deficit : ℕ) (hM : 0 < M) (hcop : p.Coprime M)
    (hx : x < L) (hL : L < p^m) :
    ∃ u : ℕ, u ≡ a [MOD M] ∧ bound ≤ u ∧ L ≤ x+u*p^m ∧
      margin p (x+u*p^m) L < -(deficit : ℤ) := by
  let c := a+M
  let s := bound+deficit+L+(Nat.centralBinom x).factorization p+
    (Nat.centralBinom c).factorization p+2
  let k := M.totient*s
  have hc : 0 < c := by dsimp [c]; omega
  have hsk : s ≤ k := Nat.le_mul_of_pos_left _ (Nat.totient_pos.mpr hM)
  have hk : 1 ≤ k := by dsimp [s] at hsk; omega
  have hpow : p^(m+1) ≤ p^(m+k) := Nat.pow_le_pow_right hp.pos (by omega)
  have hdouble : 2*x < p^(m+k) := calc
    2*x < 2*p^m := by omega
    _ ≤ p*p^m := Nat.mul_le_mul_right (p^m) hp.two_le
    _ = p^(m+1) := (pow_succ' p m).symm
    _ ≤ p^(m+k) := hpow
  have hpk : k < p^k := Nat.lt_pow_self hp.one_lt
  have hsize : p^k ≤ c*p^k := Nat.le_mul_of_pos_left _ hc
  have hlarge : bound ≤ c*p^k := by dsimp [s] at hsk; omega
  have hstart : c*p^k ≡ a [MOD M] := by
    have hpowmod : p^k ≡ 1 [MOD M] := by
      simpa [k,pow_mul] using (Nat.ModEq.pow_totient hcop).pow s
    have hmul : c*p^k ≡ c [MOD M] := by simpa using hpowmod.mul_left c
    exact hmul.trans (Nat.add_mod_right a M)
  have heq : x+(c*p^k)*p^m = x+c*p^(m+k) := by rw [pow_add]; ring
  have hbase : p^m ≤ p^(m+k) := Nat.pow_le_pow_right hp.pos (by omega)
  have hscale : p^(m+k) ≤ c*p^(m+k) := Nat.le_mul_of_pos_left _ hc
  have helig : L ≤ x+c*p^(m+k) := by omega
  have central := margin_lift hp (m+k) x c 0 (by omega) (Nat.zero_le x)
  rw [if_neg (by omega : ¬p^(m+k) ≤ 2*x)] at central
  simp only [margin, Nat.descFactorial_zero, Nat.factorization_one,
    Finsupp.zero_apply, Nat.cast_zero, sub_zero, add_zero] at central
  have divisor : p^(m+k) ∣ (x+c*p^(m+k)).descFactorial L := by
    rw [Nat.descFactorial_eq_prod_range]
    have h := Finset.dvd_prod_of_mem (fun i => x+c*p^(m+k)-i) (Finset.mem_range.mpr hx)
    exact (Nat.dvd_mul_left _ c).trans (by simpa using h)
  have demand := (hp.pow_dvd_iff_le_factorization (Nat.descFactorial_pos.mpr helig).ne').mp divisor
  refine ⟨c*p^k,hstart,hlarge,?_,?_⟩
  · simpa only [heq] using helig
  · rw [heq]
    unfold margin
    dsimp [s] at hsk
    omega

end Erdos396JointDigits

namespace Erdos396JointDigits

/-- For an odd prime, restricting the high digits to an auxiliary coprime
class preserves the exact local criterion even for eventual safety. -/
theorem eventual_safe_odd_coprime_iff {p M : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hM : 0 < M) (hcop : p.Coprime M) (m x L a : ℕ) (hx : x < p^m) (hl : L < p^m) :
    (∃ bound : ℕ, ∀ u : ℕ, u ≡ a [MOD M] → bound ≤ u → L ≤ x+u*p^m →
      0 ≤ margin p (x+u*p^m) L) ↔ L ≤ x ∧ 0 ≤ margin p x L := by
  constructor
  · rintro ⟨bound,all⟩
    by_cases elig : L ≤ x
    · obtain ⟨u,ha,hs,heq⟩ := odd_minimum_in_coprime_class hp hodd hM hcop m x L a bound hx elig
      exact ⟨elig, heq ▸ all u ha hs (by omega)⟩
    · obtain ⟨u,ha,hs,hlen,hbad⟩ := short_prefix_deficit_in_progression hp M a m x L
        bound 0 hM hcop (by omega) hl
      have := all u ha hs hlen
      omega
  · rintro ⟨elig,hpaid⟩
    exact ⟨0,fun u _ _ _ => (paid_prefix hp m x L hx elig).mpr hpaid u⟩

/-- Exact odd-prime safety criterion along the progression of high parts
a+t*M, including a starting offset beyond the least residue. -/
theorem safe_odd_progression_iff {p M : ℕ} (hp : p.Prime) (hodd : 2 < p)
    (hM : 0 < M) (hcop : p.Coprime M) (m x L a : ℕ) (hx : x < p^m) (hl : L < p^m) :
    (∀ t : ℕ, L ≤ x+(a+t*M)*p^m → 0 ≤ margin p (x+(a+t*M)*p^m) L) ↔
      L ≤ x ∧ 0 ≤ margin p x L := by
  constructor
  · intro all
    apply (eventual_safe_odd_coprime_iff hp hodd hM hcop m x L a hx hl).mp
    refine ⟨a,?_⟩
    intro u ha hsize hlen
    obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hsize).mp ha.symm
    have hrepr : u=a+t*M := by rw [Nat.mul_comm] at ht; omega
    simpa only [←hrepr] using all t (by simpa only [←hrepr] using hlen)
  · rintro ⟨elig,hpaid⟩ t _
    exact (paid_prefix hp m x L hx elig).mpr hpaid _

/-- For a general arithmetic progression, use the full p-power dividing its
period. When that power exceeds L and p is odd, local safety depends only on
the least residue modulo that power. -/
theorem odd_progression_local_iff {p Q : ℕ} (hp : p.Prime) (hodd : 2 < p) (hQ : 0 < Q)
    (m r L : ℕ) (hd : p^m ∣ Q) (hcop : p.Coprime (Q/p^m)) (hl : L < p^m) :
    (∀ t : ℕ, L ≤ r+t*Q → 0 ≤ margin p (r+t*Q) L) ↔
      L ≤ r%p^m ∧ 0 ≤ margin p (r%p^m) L := by
  have hP : 0 < p^m := pow_pos hp.pos _
  have hmul := Nat.div_mul_cancel hd
  have hM : 0 < Q/p^m := by by_contra! h; rw [Nat.le_zero.mp h,zero_mul] at hmul; omega
  have hn := Nat.mod_add_div r (p^m)
  have repr (t : ℕ) : r%p^m+(r/p^m+t*(Q/p^m))*p^m = r+t*Q := by
    rw [Nat.add_mul,Nat.mul_assoc,hmul,←Nat.add_assoc,Nat.mul_comm (r/p^m)]; rw [hn]
  simpa only [repr] using safe_odd_progression_iff hp hodd hM hcop m (r%p^m) L (r/p^m)
    (Nat.mod_lt _ hP) hl

end Erdos396JointDigits

namespace Erdos396JointDigits

/-- The odd-prime qualification matters. The local binary prefix 6 modulo 8
fails for length three, while the progression 14 modulo 24 pays 2 throughout. -/
theorem binary_progression_exception :
    margin 2 6 3 = -1 ∧ ∀ t : ℕ, 0 ≤ margin 2 (14+24*t) 3 := by
  have base : margin 2 6 3 = -1 := by
    have hs := score_margin Nat.prime_two 3 6 3 (by decide) (by decide)
    have hn : score 2 3 6 3 0 0 = 0 := by decide
    have hf := factorialVal_step Nat.prime_two 3
    have hf1 : factorialVal 2 1 = 0 := by simp [factorialVal]
    rw [show 3/2 = (1 : ℕ) by decide,hf1] at hf
    unfold margin
    omega
  refine ⟨base,?_⟩
  intro t
  let u := 1+3*t
  have hu : 0 < u := by dsimp [u]; omega
  have hval := Nat.prime_two.factorization_pos_of_dvd (Nat.centralBinom_ne_zero u)
    (Nat.two_dvd_centralBinom_of_one_le hu)
  have eqn := margin_lift Nat.prime_two 3 6 u 3 (by decide) (by decide)
  have hr : 6+u*2^3 = 14+24*t := by dsimp [u]; ring
  rw [hr,base] at eqn
  have hnonneg : (0 : ℤ) ≤ (if 2^3 ≤ 2*6 then ((2*u+1).factorization 2 : ℤ) else 0) := by
    split <;> positivity
  omega

end Erdos396JointDigits

/-! Constructive finite gluing of safe prime-power prefixes for Erdős 396.
The chosen safe prefixes are hypotheses: this file makes no assertion that they
exist for every prime or that controlling a finite set controls all primes. -/

namespace Erdos396SafePrefixCRT

open Finset Erdos396JointDigits

/-- A finite compatible residue choice determines a whole progression, with
positive period equal to the product of its pairwise coprime moduli. -/
theorem finite_crt_progression {ι : Type*} (S : Finset ι) (r q : ι → ℕ)
    (hq : ∀ i ∈ S, 0 < q i)
    (hcop : Set.Pairwise (S : Set ι) (fun i j => (q i).Coprime (q j))) :
    ∃ a : ℕ, a < ∏ i ∈ S, q i ∧
      ∀ u : ℕ, ∀ i ∈ S, Nat.ModEq (q i) (a + u * ∏ j ∈ S, q j) (r i) := by
  let a := Nat.chineseRemainderOfFinset r q S
    (fun i hi => (hq i hi).ne') hcop
  refine ⟨a, Nat.chineseRemainderOfFinset_lt_prod r q _ _, ?_⟩
  intro u i hi
  have hd : q i ∣ ∏ j ∈ S, q j := dvd_prod_of_mem q hi
  have hm : Nat.ModEq (q i) (a + u * ∏ j ∈ S, q j) a := by
    apply (Nat.left_modEq_add_iff.mpr (dvd_mul_of_dvd_right hd u)).symm
  exact hm.trans (a.property i hi)

/-- Every member of a residue class belonging to a safe prefix pays its prime. -/
theorem paid_of_modEq {p : ℕ} (hp : p.Prime) (m x L n : ℕ)
    (hx : x < p ^ m) (hL : L ≤ x) (hpaid : 0 ≤ margin p x L)
    (hmod : Nat.ModEq (p ^ m) n x) :
    L ≤ n ∧ 0 ≤ margin p n L := by
  have hr : n % p ^ m = x :=
    (show n % p ^ m = x % p ^ m from hmod).trans (Nat.mod_eq_of_lt hx)
  have hn : n = x + (n / p ^ m) * p ^ m := by
    calc
      n = n % p ^ m + p ^ m * (n / p ^ m) := (Nat.mod_add_div n (p ^ m)).symm
      _ = x + (n / p ^ m) * p ^ m := by rw [hr, Nat.mul_comm]
  constructor
  · rw [hn]
    omega
  · rw [hn]
    exact (paid_prefix hp m x L hx hL).mpr hpaid (n / p ^ m)

/-- Chosen safe prime-power prefixes glue to a progression on which all chosen
primes are paid simultaneously. No lower bound on the exponents is needed. -/
theorem safe_prefix_progression (S : Finset ℕ) (m x : ℕ → ℕ) (L : ℕ)
    (hp : ∀ p ∈ S, p.Prime)
    (hx : ∀ p ∈ S, x p < p ^ m p)
    (hL : ∀ p ∈ S, L ≤ x p)
    (hpaid : ∀ p ∈ S, 0 ≤ margin p (x p) L) :
    ∃ a : ℕ, a < ∏ p ∈ S, p ^ m p ∧
      ∀ u : ℕ, ∀ p ∈ S,
        Nat.ModEq (p ^ m p) (a + u * ∏ q ∈ S, q ^ m q) (x p) ∧
        L ≤ a + u * ∏ q ∈ S, q ^ m q ∧
        0 ≤ margin p (a + u * ∏ q ∈ S, q ^ m q) L := by
  have hpos : ∀ p ∈ S, 0 < p ^ m p := fun p h => pow_pos (hp p h).pos _
  have hcop : Set.Pairwise (S : Set ℕ) (fun p q => (p ^ m p).Coprime (q ^ m q)) := by
    intro p hps q hqs hpq
    exact Nat.coprime_pow_primes _ _ (hp p hps) (hp q hqs) hpq
  obtain ⟨a, ha, hc⟩ := finite_crt_progression S x (fun p => p ^ m p) hpos hcop
  refine ⟨a, ha, ?_⟩
  intro u p hps
  exact ⟨hc u p hps, paid_of_modEq (hp p hps) (m p) (x p) L _
    (hx p hps) (hL p hps) (hpaid p hps) (hc u p hps)⟩

/-- In particular, any finite collection of chosen safe prefixes has arbitrarily
large simultaneous paid endpoints, including an empty collection. -/
theorem arbitrarily_large_paid (S : Finset ℕ) (m x : ℕ → ℕ) (L : ℕ)
    (hp : ∀ p ∈ S, p.Prime)
    (hx : ∀ p ∈ S, x p < p ^ m p)
    (hL : ∀ p ∈ S, L ≤ x p)
    (hpaid : ∀ p ∈ S, 0 ≤ margin p (x p) L) :
    ∀ B : ℕ, ∃ n : ℕ, B ≤ n ∧ L ≤ n ∧
      ∀ p ∈ S, Nat.ModEq (p ^ m p) n (x p) ∧ 0 ≤ margin p n L := by
  intro B
  obtain ⟨a, ha, hc⟩ := safe_prefix_progression S m x L hp hx hL hpaid
  let M := ∏ p ∈ S, p ^ m p
  have hM : 0 < M := prod_pos (fun p h => pow_pos (hp p h).pos _)
  refine ⟨a + (B + L) * M, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_left (B + L) (show 1 ≤ M by omega)
    omega
  · have := Nat.mul_le_mul_left (B + L) (show 1 ≤ M by omega)
    omega
  · intro p hps
    exact ⟨(hc (B + L) p hps).1, (hc (B + L) p hps).2.2⟩

end Erdos396SafePrefixCRT

namespace Erdos396SafePrefixCRT

open Finset Erdos396JointDigits

/-- Even on an entire CRT family paying prescribed finite primes, a single
fresh prime can cause arbitrarily large deficits. The failing endpoints may
be taken in runs of the window length; the initial point realizes every
prescribed congruence. -/
theorem fixed_primes_paid_with_fresh_deficits (S : Finset ℕ) (m x : ℕ → ℕ) (L cutoff : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hx : ∀ p ∈ S, x p < p^m p)
    (hL : ∀ p ∈ S, L ≤ x p) (hpaid : ∀ p ∈ S, 0 ≤ margin p (x p) L) :
    ∃ q : ℕ, q.Prime ∧ cutoff < q ∧ q ∉ S ∧
      ∀ bound deficit : ℕ, ∃ N : ℕ, bound ≤ N ∧ L ≤ N ∧
        (∀ p ∈ S, N ≡ x p [MOD p^m p] ∧ 0 ≤ margin p N L) ∧
        ∀ j < L, margin q (N+j) L < -(deficit : ℤ) := by
  let M := ∏ p ∈ S, p^m p
  have hM : 0 < M := prod_pos (fun p h => pow_pos (hp p h).pos _)
  obtain ⟨a, _, lift⟩ := safe_prefix_progression S m x L hp hx hL hpaid
  obtain ⟨q, hq, hbig, bad⟩ := deficient_runs_in_progression M a L (cutoff+S.sup id) hM
  refine ⟨q,hq,by omega,?_,?_⟩
  · intro hqS
    have h := Finset.le_sup (f:=id) hqS
    change q ≤ S.sup id at h
    omega
  intro bound deficit
  obtain ⟨N,hmod,hs,hl,hruns⟩ := bad bound deficit
  refine ⟨N,hs,hl,?_,hruns⟩
  intro p hps
  have hd : p^m p ∣ M := dvd_prod_of_mem (fun p => p^m p) hps
  have ha : a ≡ x p [MOD p^m p] := by simpa using (lift 0 p hps).1
  have hlocal := (hmod.of_dvd hd).trans ha
  exact ⟨hlocal,(paid_of_modEq (hp p hps) (m p) (x p) L N (hx p hps) (hL p hps)
    (hpaid p hps) hlocal).2⟩

end Erdos396SafePrefixCRT

/-!
Signed p-adic supply minus the whole descending-window demand for Erdős 396.
Credit: JaviSoto's `Erdos396SkipWindows.lean`, public commit
4e1083441c0c6b6396c884cefb696aaadff9f3c0, uses the central-binomial
successor identity for the stable large-prime special case p>2*length.
Here the same identity is combined with the exact descending-factorial ratio.
The results allow every prime and every window length, and only certify local
monotonicity/pruning. They make no simultaneous-prime existence claim.
-/

namespace Erdos396JointDigits


/-- Exact single-step recurrence; h<=n ensures all window factors are positive. -/
theorem surplus_succ {p n h : ℕ} (hhn : h ≤ n) :
    margin p (n + 1) h - margin p n h =
      (Nat.factorization 2 p : ℤ) + (2 * n + 1).factorization p +
        (n + 1 - h).factorization p - 2 * (n + 1).factorization p := by
  have hc := congrArg (fun x : ℕ => x.factorization p)
    (Nat.succ_mul_centralBinom_succ n)
  rw [Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (by positivity : 2 * (2 * n + 1) ≠ 0)
      (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by positivity)] at hc
  simp only [Finsupp.add_apply, Nat.succ_eq_add_one] at hc
  have hd := congrArg (fun x : ℕ => x.factorization p) (Nat.succ_descFactorial n h)
  rw [Nat.factorization_mul (by omega : n + 1 - h ≠ 0)
      (Nat.descFactorial_pos.mpr (by omega : h ≤ n + 1)).ne',
    Nat.factorization_mul (Nat.succ_ne_zero n) (Nat.descFactorial_pos.mpr hhn).ne'] at hd
  simp only [Finsupp.add_apply, Nat.succ_eq_add_one] at hd
  dsimp [margin]
  omega

/-- An increasing step can decrease the margin only at a multiple of p. -/
theorem surplus_le_succ {p n h : ℕ} (hhn : h ≤ n) (hunit : ¬ p ∣ n + 1) :
    margin p n h ≤ margin p (n + 1) h := by
  have heq := surplus_succ (p := p) hhn
  rw [Nat.factorization_eq_zero_of_not_dvd hunit] at heq
  have h2 : (0 : ℤ) ≤ Nat.factorization 2 p := Nat.cast_nonneg _
  have ho : (0 : ℤ) ≤ (2 * n + 1).factorization p := Nat.cast_nonneg _
  have hh : (0 : ℤ) ≤ (n + 1 - h).factorization p := Nat.cast_nonneg _
  omega

/-- Surplus is nondecreasing throughout one quotient block modulo p. -/
theorem surplus_mono_in_block {p n N h : ℕ} (hhn : h ≤ n) (hnN : n ≤ N)
    (hblock : n / p = N / p) : margin p n h ≤ margin p N h := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnN
  induction d with
  | zero => simp
  | succ d ih =>
      have hleft := Nat.div_le_div_right (c := p) (show n ≤ n + d by omega : n ≤ n + d)
      have hright := Nat.div_le_div_right (c := p) (show n + d ≤ n + (d + 1) by omega)
      have hmiddle : n / p = (n + d) / p := by omega
      have hunit : ¬ p ∣ n + d + 1 := by
        intro hd
        have hcancel := Nat.div_mul_cancel hd
        have hbound := Nat.div_mul_le_self (n + d) p
        have heq : (n + d + 1) / p = (n + d) / p := by
          simpa only [Nat.add_assoc] using hblock.symm.trans hmiddle
        rw [heq] at hcancel
        omega
      exact (ih (by omega) hmiddle).trans (by
        simpa only [Nat.add_assoc] using surplus_le_succ (p := p) (by omega : h ≤ n + d) hunit)

/-- One negative right endpoint excludes every point in the same block interval. -/
theorem reject_interval {p L U h : ℕ} (hhL : h ≤ L) (_hLU : L ≤ U)
    (hblock : L / p = U / p) (hfail : margin p U h < 0) :
    ∀ n ∈ Finset.Icc L U, ¬ n.descFactorial h ∣ n.centralBinom := by
  intro n hn hdiv
  obtain ⟨hLn, hnU⟩ := Finset.mem_Icc.mp hn
  have hleft := Nat.div_le_div_right (c := p) hLn
  have hright := Nat.div_le_div_right (c := p) hnU
  have hm := surplus_mono_in_block (hhn := hhL.trans hLn) hnU
    (show n / p = U / p by omega)
  have hf := (Nat.factorization_le_iff_dvd
    (Nat.descFactorial_pos.mpr (hhL.trans hLn)).ne' (Nat.centralBinom_ne_zero n)).mpr hdiv p
  dsimp [margin] at hm hfail
  omega

end Erdos396JointDigits

/-! The all-(p-1) endpoint attains the largest possible carry-minus-borrow
score. This is a single-prime local statement, not a simultaneous witness. -/

namespace Erdos396JointDigits

theorem top_endpoint_score {p : ℕ} (hp : 2 ≤ p) (m L c : ℕ)
    (hL : L < p ^ m) (hc : c ≤ 1) :
    score p m (p ^ m - 1) L c 0 = (m : ℤ) := by
  induction m generalizing L c with
  | zero => rfl
  | succ m ih =>
      have hp0 : 0 < p := by omega
      have hpow : 0 < p ^ m := pow_pos hp0 _
      have hprem : p - 1 < p := by omega
      have heq : p ^ (m + 1) - 1 = p * (p ^ m - 1) + (p - 1) := by
        rw [pow_succ']
        have hs : p ^ m - 1 + 1 = p ^ m := by omega
        have ht : p - 1 + 1 = p := by omega
        have hmul := congrArg (fun z => p * z) hs
        simp only [Nat.mul_add, Nat.mul_one] at hmul
        have hpos : 0 < p * p ^ m := Nat.mul_pos hp0 hpow
        omega
      have hdiv : (p ^ (m + 1) - 1) / p = p ^ m - 1 := by
        rw [heq, Nat.mul_add_div hp0, Nat.div_eq_of_lt hprem, Nat.add_zero]
      have hmod : (p ^ (m + 1) - 1) % p = p - 1 := by
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hprem]
      have hcarry : carry p (p - 1) c = 1 := by
        unfold carry
        apply Nat.div_eq_of_lt_le <;> omega
      have hborrow : borrow (p - 1) (L % p) 0 = 0 := by
        have hrem := Nat.mod_lt L hp0
        simp only [borrow, Nat.add_zero]
        rw [if_neg (by omega)]
      have hLq : L / p < p ^ m :=
        (Nat.div_lt_iff_lt_mul hp0).mpr (by simpa only [pow_succ] using hL)
      rw [score, hmod, hdiv, hcarry, hborrow, ih _ 1 hLq (by decide)]
      simp [add_comm]

theorem top_endpoint_margin {p : ℕ} (hp : p.Prime) (m L : ℕ)
    (hL : L < p ^ m) :
    margin p (p ^ m - 1) L = (m : ℤ) - factorialVal p L := by
  have hpow : 0 < p ^ m := pow_pos hp.pos _
  have htop : p ^ m - 1 < p ^ m := by omega
  have hLt : L ≤ p ^ m - 1 := by omega
  have h := score_margin hp m (p ^ m - 1) L htop hLt
  rw [top_endpoint_score hp.two_le m L 0 hL (by decide)] at h
  exact h.symm

theorem top_class_safe_iff {p : ℕ} (hp : p.Prime) (m L : ℕ)
    (hL : L < p ^ m) :
    (∀ u : ℕ, L ≤ p ^ m - 1 + u * p ^ m →
      0 ≤ margin p (p ^ m - 1 + u * p ^ m) L) ↔
      factorialVal p L ≤ (m : ℤ) := by
  have hpow : 0 < p ^ m := pow_pos hp.pos _
  rw [safe_residue_iff hp m (p ^ m - 1) L (by omega) hL,
    top_endpoint_margin hp m L hL]
  omega

end Erdos396JointDigits

/-! Exact finite-depth criterion for a universally paid single-prime prefix.
The criterion assumes that all digits of the fixed window length are read. -/

namespace Erdos396JointDigits

theorem margin_le_top_endpoint {p : ℕ} (hp : p.Prime) (m n L : ℕ)
    (hn : n < p ^ m) (hL : L ≤ n) :
    margin p n L ≤ margin p (p ^ m - 1) L := by
  have hlength : L < p ^ m := lt_of_le_of_lt hL hn
  rw [top_endpoint_margin hp m L hlength]
  have hs := score_margin hp m n L hn hL
  have hu := score_le_digits hp.pos m n L 0 0 (by decide)
  unfold margin
  omega

theorem exists_safe_class_iff {p : ℕ} (hp : p.Prime) (m L : ℕ)
    (hL : L < p ^ m) :
    (∃ x : ℕ, x < p ^ m ∧ ∀ u : ℕ, L ≤ x + u * p ^ m →
      0 ≤ margin p (x + u * p ^ m) L) ↔
      factorialVal p L ≤ (m : ℤ) := by
  constructor
  · rintro ⟨x, hx, hsafe⟩
    obtain ⟨helig, hpaid⟩ := (safe_residue_iff hp m x L hx hL).mp hsafe
    have hu := margin_le_top_endpoint hp m x L hx helig
    rw [top_endpoint_margin hp m L hL] at hu
    omega
  · intro hdepth
    have hpow : 0 < p ^ m := pow_pos hp.pos _
    exact ⟨p ^ m - 1, by omega, (top_class_safe_iff hp m L hL).mpr hdepth⟩

theorem exists_safe_class_iff_nat {p : ℕ} (hp : p.Prime) (m L : ℕ)
    (hL : L < p ^ m) :
    (∃ x : ℕ, x < p ^ m ∧ ∀ u : ℕ, L ≤ x + u * p ^ m →
      0 ≤ margin p (x + u * p ^ m) L) ↔
      L.factorial.factorization p ≤ m := by
  rw [exists_safe_class_iff hp m L hL]
  simp only [factorialVal, Nat.cast_le]

end Erdos396JointDigits

/-! Exact finite CRT product counts. Any chosen sets of local residue classes
are allowed; applications to safe prefixes must supply the corresponding local
sets and their arithmetic interpretation. -/

namespace Erdos396CRTProductCount

open Finset
open scoped Classical

/-- The number of residues below the product satisfying independent local class
constraints is exactly the product of the numbers of allowed local classes. -/
theorem residue_class_count {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (A : ∀ i, Finset (ZMod (q i))) :
    ((range (∏ i, q i)).filter fun n => ∀ i, (n : ZMod (q i)) ∈ A i).card =
      ∏ i, (A i).card := by
  let M := ∏ i, q i
  have hM : 0 < M := prod_pos (fun i _ => hq i)
  let : NeZero M := ⟨hM.ne'⟩
  let e : ZMod M ≃+* ∀ i, ZMod (q i) := ZMod.prodEquivPi q hcop
  have he (n : ℕ) (i : ι) : e (n : ZMod M) i = (n : ZMod (q i)) := by
    simp only [map_natCast, Pi.natCast_apply]
  calc
    _ = (Fintype.piFinset A).card := by
      apply card_bij (fun (n : ℕ) _ => e (n : ZMod M))
      · intro n hn
        exact Fintype.mem_piFinset.mpr (fun i => by
          rw [he]
          exact (mem_filter.mp hn).2 i)
      · intro n hn k hk hnk
        have hc := e.injective hnk
        have hv := congrArg ZMod.val hc
        simpa only [ZMod.val_cast_of_lt (mem_range.mp (mem_filter.mp hn).1),
          ZMod.val_cast_of_lt (mem_range.mp (mem_filter.mp hk).1)] using hv
      · intro f hf
        let z := e.symm f
        refine ⟨z.val, mem_filter.mpr ⟨mem_range.mpr z.val_lt, ?_⟩, ?_⟩
        · intro i
          have hz : e (z.val : ZMod M) = f := by
            simp only [ZMod.natCast_zmod_val, z, RingEquiv.apply_symm_apply]
          rw [← he, hz]
          exact Fintype.mem_piFinset.mp hf i
        · simp only [ZMod.natCast_zmod_val, z, RingEquiv.apply_symm_apply]
    _ = ∏ i, (A i).card := Fintype.card_piFinset A

/-- Equivalent exact product count using natural least representatives. -/
theorem remainder_predicate_count {ι : Type*} [Fintype ι]
    (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j)))
    (P : ι → ℕ → Prop) :
    ((range (∏ i, q i)).filter fun n => ∀ i, P i (n % q i)).card =
      ∏ i, ((range (q i)).filter (P i)).card := by
  let inst : ∀ i, NeZero (q i) := fun i => ⟨(hq i).ne'⟩
  let A (i : ι) : Finset (ZMod (q i)) := univ.filter (fun z => P i z.val)
  have hcard (i : ι) : (A i).card = ((range (q i)).filter (P i)).card := by
    apply card_bij (fun (z : ZMod (q i)) _ => z.val)
    · intro z hz
      exact mem_filter.mpr ⟨mem_range.mpr z.val_lt, (mem_filter.mp hz).2⟩
    · intro z hz w hw hzw
      exact ZMod.val_injective _ hzw
    · intro n hn
      have hlt := mem_range.mp (mem_filter.mp hn).1
      refine ⟨(n : ZMod (q i)), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · simpa only [ZMod.val_cast_of_lt hlt] using (mem_filter.mp hn).2
      · exact ZMod.val_cast_of_lt hlt
  calc
    _ = ((range (∏ i, q i)).filter fun n => ∀ i, (n : ZMod (q i)) ∈ A i).card := by
      congr 1
      ext n
      simp only [A, mem_filter, mem_univ, true_and, ZMod.val_natCast]
    _ = ∏ i, (A i).card := residue_class_count q hq hcop A
    _ = ∏ i, ((range (q i)).filter (P i)).card := prod_congr rfl (fun i _ => hcard i)

/-- Exact number of joint residue classes whose least representative at every
chosen prime is already eligible and pays that prime. It is the product of the
individual safe-prefix counts; zero factors and the empty prime set are allowed. -/
theorem safe_prime_power_count (S : Finset ℕ) (m : ℕ → ℕ) (L : ℕ)
    (hp : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p ^ m p)).filter fun n =>
      ∀ p ∈ S, L ≤ n % (p ^ m p) ∧
        0 ≤ Erdos396JointDigits.margin p (n % (p ^ m p)) L).card =
      ∏ p ∈ S, ((range (p ^ m p)).filter fun x =>
        L ≤ x ∧ 0 ≤ Erdos396JointDigits.margin p x L).card := by
  have hcop : Pairwise (fun p q : S =>
      ((p : ℕ) ^ m p).Coprime ((q : ℕ) ^ m q)) := by
    intro p q hpq
    exact Nat.coprime_pow_primes _ _ (hp p p.property) (hp q q.property)
      (fun h => hpq (Subtype.ext h))
  have h := remainder_predicate_count (fun p : S => (p : ℕ) ^ m p)
    (fun p => pow_pos (hp p p.property).pos _) hcop
    (fun p x => L ≤ x ∧ 0 ≤ Erdos396JointDigits.margin p x L)
  rw [show (∏ p : S, (p : ℕ) ^ m p) = ∏ p ∈ S, p ^ m p from
    prod_coe_sort S (fun p => p ^ m p)] at h
  calc
    _ = ∏ p : S, ((range ((p : ℕ) ^ m p)).filter fun x =>
        L ≤ x ∧ 0 ≤ Erdos396JointDigits.margin p x L).card := by
      simp only [Subtype.forall] at h
      convert h using 1
      congr 1
      funext p
      congr 1
      ext x
      simp
    _ = _ := prod_coe_sort S (fun p => ((range (p ^ m p)).filter fun x =>
      L ≤ x ∧ 0 ≤ Erdos396JointDigits.margin p x L).card)

end Erdos396CRTProductCount

/-! Exact counts of progression classes that pay every prime in a finite odd
set at every eligible lift. The bound L < p^(m p) is explicit for each prime.
No claim of simultaneous payment at all primes is made. -/

namespace Erdos396OddSafeLiftCount

open Finset Erdos396JointDigits Erdos396DigitDistribution
open scoped Classical

/-- Dividing the product period by its designated p-power leaves exactly the
product over the other primes, which is coprime to p. -/
theorem coprime_product_quotient (S : Finset ℕ) (m : ℕ → ℕ)
    (hp : ∀ p ∈ S, p.Prime) {p : ℕ} (hps : p ∈ S) :
    p.Coprime ((∏ q ∈ S, q ^ m q) / p ^ m p) := by
  rw [← mul_prod_erase S (fun q => q ^ m q) hps,
    Nat.mul_div_cancel_left _ (pow_pos (hp p hps).pos _)]
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hqp, hqs⟩ := mem_erase.mp hq
  exact ((Nat.coprime_primes (hp p hps) (hp q hqs)).mpr hqp.symm).pow_right _

/-- Exact count of wholly safe progression classes as a product of local
safe-prefix counts. Oddness is needed for the converse local classification. -/
theorem wholly_safe_count (S : Finset ℕ) (m : ℕ → ℕ) (L : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hodd : ∀ p ∈ S, 2 < p)
    (hL : ∀ p ∈ S, L < p ^ m p) :
    ((range (∏ p ∈ S, p ^ m p)).filter fun r =>
      ∀ p ∈ S, ∀ t : ℕ, L ≤ r + t * ∏ q ∈ S, q ^ m q →
        0 ≤ margin p (r + t * ∏ q ∈ S, q ^ m q) L).card =
      ∏ p ∈ S, ((range (p ^ m p)).filter fun x =>
        L ≤ x ∧ 0 ≤ margin p x L).card := by
  have hQ : 0 < ∏ p ∈ S, p ^ m p := prod_pos (fun p h => pow_pos (hp p h).pos _)
  have local_iff (r p : ℕ) (hps : p ∈ S) :
      (∀ t : ℕ, L ≤ r + t * ∏ q ∈ S, q ^ m q →
        0 ≤ margin p (r + t * ∏ q ∈ S, q ^ m q) L) ↔
      L ≤ r % (p ^ m p) ∧ 0 ≤ margin p (r % (p ^ m p)) L :=
    odd_progression_local_iff (hp p hps) (hodd p hps) hQ (m p) r L
      (dvd_prod_of_mem (fun q => q ^ m q) hps)
      (coprime_product_quotient S m hp hps) (hL p hps)
  calc
    _ = ((range (∏ p ∈ S, p ^ m p)).filter fun r =>
        ∀ p ∈ S, L ≤ r % (p ^ m p) ∧ 0 ≤ margin p (r % (p ^ m p)) L).card := by
      congr 1
      apply filter_congr
      intro r _
      constructor
      · intro h p hps
        exact (local_iff r p hps).mp (h p hps)
      · intro h p hps
        exact (local_iff r p hps).mpr (h p hps)
    _ = _ := Erdos396CRTProductCount.safe_prime_power_count S m L hp

/-- The actual wholly safe class count is exactly a product of finite digit-DP
sums, with the factorial row demand included in every target shift. -/
theorem wholly_safe_count_dp (S : Finset ℕ) (m : ℕ → ℕ) (L : ℕ)
    (hp : ∀ p ∈ S, p.Prime) (hodd : ∀ p ∈ S, 2 < p)
    (hL : ∀ p ∈ S, L < p ^ m p) :
    ((range (∏ p ∈ S, p ^ m p)).filter fun r =>
      ∀ p ∈ S, ∀ t : ℕ, L ≤ r + t * ∏ q ∈ S, q ^ m q →
        0 ≤ margin p (r + t * ∏ q ∈ S, q ^ m q) L).card =
      ∏ p ∈ S, ∑ z ∈ Icc (0 : ℤ) (m p : ℤ),
        distribution p (carryBorrowStep p) (carryBorrowReward p) carryBorrowAccept
          (m p) (L, 0, 0) (z + factorialVal p L) := by
  rw [wholly_safe_count S m L hp hodd hL]
  apply prod_congr rfl
  intro p hps
  rw [count_safe_classes (hp p hps) (m p) L (hL p hps)]
  congr 1
  apply filter_congr
  intro x hx
  exact (safe_residue_iff (hp p hps) (m p) x L (mem_range.mp hx) (hL p hps)).symm

end Erdos396OddSafeLiftCount

/-! Binary folding modulo an odd modulus. The valuation of the central
binomial coefficient is the binary digit sum. Folding radix-2^d blocks preserves
the residue when 2^d = 1 modulo M and cannot increase this valuation. -/

namespace Erdos396BinaryFold

def weight (n : ℕ) : ℕ := (Nat.centralBinom n).factorization 2

theorem weight_add_factorial (n : ℕ) : weight n + n.factorial.factorization 2 = n := by
  have hmul : Nat.centralBinom n * n.factorial * n.factorial = (2 * n).factorial := by
    simpa only [Nat.centralBinom, two_mul] using Nat.add_choose_mul_factorial_mul_factorial n n
  have h := congrArg (fun z : ℕ => z.factorization 2) hmul
  rw [Nat.factorization_mul
      (Nat.mul_ne_zero (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.centralBinom_pos n).ne' (Nat.factorial_ne_zero _)] at h
  simp only [Finsupp.add_apply] at h
  have hf := Nat.factorization_factorial_mul (n := n) Nat.prime_two
  unfold weight
  omega

theorem weight_eq_digit_sum (n : ℕ) : weight n = (Nat.digits 2 n).sum := by
  have hf := Nat.sub_one_mul_factorization_factorial (n := n) Nat.prime_two
  norm_num only at hf
  have hs := Nat.digit_sum_le 2 n
  have hw := weight_add_factorial n
  omega

theorem weight_add_le (a b : ℕ) : weight (a + b) ≤ weight a + weight b := by
  have h := congrArg (fun z : ℕ => z.factorization 2)
    (Nat.add_choose_mul_factorial_mul_factorial a b)
  have hc : (a + b).choose b ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [Nat.factorization_mul (Nat.mul_ne_zero hc (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul hc (Nat.factorial_ne_zero _)] at h
  simp only [Finsupp.add_apply] at h
  have ha := weight_add_factorial a
  have hb := weight_add_factorial b
  have hab := weight_add_factorial (a + b)
  omega

theorem weight_split (d n : ℕ) :
    weight (n % 2 ^ d) + weight (n / 2 ^ d) = weight n := by
  rw [weight_eq_digit_sum, weight_eq_digit_sum, weight_eq_digit_sum,
    Nat.self_mod_pow_eq_ofDigits_take d n (by decide : 2 ≤ 2),
    Nat.self_div_pow_eq_ofDigits_drop d n (by decide : 2 ≤ 2)]
  have hlo := Nat.sum_digits_ofDigits_eq_sum (by decide : 1 < 2)
    (L := (Nat.digits 2 n).take d) ⟨rfl, fun x hx =>
      Nat.digits_lt_base (by decide) (List.mem_of_mem_take hx)⟩
  have hhi := Nat.sum_digits_ofDigits_eq_sum (by decide : 1 < 2)
    (L := (Nat.digits 2 n).drop d) ⟨rfl, fun x hx =>
      Nat.digits_lt_base (by decide) (List.mem_of_mem_drop hx)⟩
  rw [hlo, hhi, ← List.sum_append, List.take_append_drop]

theorem fold_weight_le (d n : ℕ) : weight (n % 2 ^ d + n / 2 ^ d) ≤ weight n := by
  exact (weight_add_le _ _).trans_eq (weight_split d n)

theorem fold_modEq {M d : ℕ} (hperiod : Nat.ModEq M (2 ^ d) 1) (n : ℕ) :
    Nat.ModEq M n (n % 2 ^ d + n / 2 ^ d) := by
  have h := (hperiod.mul_left (n / 2 ^ d)).add_right (n % 2 ^ d)
  simpa only [Nat.mul_one, Nat.one_mul, Nat.mul_comm (n / 2 ^ d), Nat.div_add_mod,
    Nat.add_comm (n / 2 ^ d)] using h

theorem exists_small_weight_with_pos {M d : ℕ} (hd : 0 < d)
    (hperiod : Nat.ModEq M (2 ^ d) 1) (n : ℕ) :
    ∃ v : ℕ, v < 2 ^ d ∧ Nat.ModEq M v n ∧ weight v ≤ weight n ∧
      (0 < n → 0 < v) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 2 ^ d
      · exact ⟨n, hn, Nat.ModEq.refl _, le_rfl, fun h => h⟩
      · have hbase : 2 ≤ 2 ^ d := by
          simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hd
        have hq : 0 < n / 2 ^ d := Nat.div_pos (by omega) (by positivity)
        have heq := Nat.mod_add_div n (2 ^ d)
        have hmul := Nat.mul_le_mul_right (n / 2 ^ d) hbase
        have hlt : n % 2 ^ d + n / 2 ^ d < n := by omega
        obtain ⟨v, hv, hmod, hw, hpos⟩ := ih _ hlt
        exact ⟨v, hv, hmod.trans (fold_modEq hperiod n).symm,
          hw.trans (fold_weight_le d n), fun _ => hpos (by omega)⟩

theorem exists_small_weight {M d : ℕ} (hd : 0 < d)
    (hperiod : Nat.ModEq M (2 ^ d) 1) (n : ℕ) :
    ∃ v : ℕ, v < 2 ^ d ∧ Nat.ModEq M v n ∧ weight v ≤ weight n := by
  obtain ⟨v, hv, hmod, hw, _⟩ := exists_small_weight_with_pos hd hperiod n
  exact ⟨v, hv, hmod, hw⟩

theorem exists_small_minimizer {M d : ℕ} (hd : 0 < d)
    (hperiod : Nat.ModEq M (2 ^ d) 1) (a : ℕ) :
    ∃ v : ℕ, v < 2 ^ d ∧ Nat.ModEq M v a ∧
      ∀ n : ℕ, Nat.ModEq M n a → weight v ≤ weight n := by
  classical
  let S := (Finset.range (2 ^ d)).filter (fun v => Nat.ModEq M v a)
  obtain ⟨v, hv, hmod, _⟩ := exists_small_weight hd hperiod a
  have hnon : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hmod⟩⟩
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image S weight hnon
  obtain ⟨hwr, hwa⟩ := Finset.mem_filter.mp hw
  refine ⟨w, Finset.mem_range.mp hwr, hwa, ?_⟩
  intro n hna
  obtain ⟨v, hv, hmod, hweight⟩ := exists_small_weight hd hperiod n
  exact (hmin v (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv, hmod.trans hna⟩)).trans hweight

theorem odd_modulus_minimizer {M : ℕ} (hM : Odd M) (a : ℕ) :
    ∃ v : ℕ, v < 2 ^ M.totient ∧ Nat.ModEq M v a ∧
      ∀ n : ℕ, Nat.ModEq M n a →
        (Nat.centralBinom v).factorization 2 ≤ (Nat.centralBinom n).factorization 2 := by
  have hpos : 0 < M := by obtain ⟨k, hk⟩ := hM; omega
  exact exists_small_minimizer (Nat.totient_pos.mpr hpos)
    (Nat.ModEq.pow_totient hM.coprime_two_left) a

theorem odd_modulus_finite_test {M : ℕ} (hM : Odd M) (a budget : ℕ) :
    (∀ n : ℕ, Nat.ModEq M n a → budget ≤ (Nat.centralBinom n).factorization 2) ↔
      ∀ n : ℕ, n < 2 ^ M.totient → Nat.ModEq M n a →
        budget ≤ (Nat.centralBinom n).factorization 2 := by
  constructor
  · intro h n _ hn
    exact h n hn
  · intro h
    obtain ⟨v, hv, hmod, hmin⟩ := odd_modulus_minimizer hM a
    intro n hn
    exact (h v hv hmod).trans (hmin n hn)

theorem positive_minimizer {M d : ℕ} (hM : 0 < M) (hd : 0 < d)
    (hperiod : Nat.ModEq M (2 ^ d) 1) (a : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v < 2 ^ d ∧ Nat.ModEq M v a ∧
      ∀ n : ℕ, 0 < n → Nat.ModEq M n a → weight v ≤ weight n := by
  classical
  let S := (Finset.range (2 ^ d)).filter (fun v => 0 < v ∧ Nat.ModEq M v a)
  obtain ⟨v, hv, hmod, _, hpos⟩ := exists_small_weight_with_pos hd hperiod (a + M)
  have hna : Nat.ModEq M (a + M) a := by exact Nat.add_mod_right a M
  have hvpos : 0 < v := hpos (by omega)
  have hnon : S.Nonempty := ⟨v, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hv, hvpos, hmod.trans hna⟩⟩
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image S weight hnon
  obtain ⟨hwr, hwpos, hwa⟩ := Finset.mem_filter.mp hw
  refine ⟨w, hwpos, Finset.mem_range.mp hwr, hwa, ?_⟩
  intro n hn hna
  obtain ⟨v, hv, hmod, hweight, hpos⟩ := exists_small_weight_with_pos hd hperiod n
  exact (hmin v (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hv, hpos hn, hmod.trans hna⟩)).trans hweight

theorem weight_two_pow_mul (d n : ℕ) : weight (2 ^ d * n) = weight n := by
  have h := weight_split d (2 ^ d * n)
  simpa [weight, Nat.mul_mod, Nat.mul_div_right, pow_ne_zero] using h.symm

theorem positive_weight_repeats {M d v : ℕ} (hd : 0 < d)
    (hperiod : Nat.ModEq M (2 ^ d) 1) (hv : 0 < v) (bound : ℕ) :
    ∃ n : ℕ, bound ≤ n ∧ 0 < n ∧ Nat.ModEq M n v ∧ weight n = weight v := by
  let n := 2 ^ (d * bound) * v
  have hbase : 1 < 2 ^ d := by
    simpa using hd.ne'
  have hpow : bound < 2 ^ (d * bound) := by
    rw [pow_mul]
    exact Nat.lt_pow_self hbase
  have hmul : 2 ^ (d * bound) ≤ n := Nat.le_mul_of_pos_right _ hv
  refine ⟨n, by omega, by dsimp [n]; positivity, ?_, ?_⟩
  · have h := (hperiod.pow bound).mul_right v
    simpa only [← pow_mul, Nat.one_pow, Nat.one_mul, n] using h
  · exact weight_two_pow_mul (d * bound) v

theorem odd_modulus_positive_minimizer {M : ℕ} (hM : Odd M) (a : ℕ) :
    ∃ v : ℕ, 0 < v ∧ v < 2 ^ M.totient ∧ Nat.ModEq M v a ∧
      (∀ n : ℕ, 0 < n → Nat.ModEq M n a → weight v ≤ weight n) ∧
      ∀ bound : ℕ, ∃ n : ℕ, bound ≤ n ∧ 0 < n ∧ Nat.ModEq M n a ∧
        weight n = weight v := by
  have hm : 0 < M := hM.pos
  have hd := Nat.totient_pos.mpr hm
  have hperiod := Nat.ModEq.pow_totient hM.coprime_two_left
  obtain ⟨v, hv, hsmall, hva, hmin⟩ := positive_minimizer hm hd hperiod a
  refine ⟨v, hv, hsmall, hva, hmin, ?_⟩
  intro bound
  obtain ⟨n, hn, hpos, hmod, hw⟩ := positive_weight_repeats hd hperiod hv bound
  exact ⟨n, hn, hpos, hmod.trans hva, hw⟩

theorem odd_modulus_positive_finite_test {M : ℕ} (hM : Odd M) (a budget : ℕ) :
    (∀ n : ℕ, 0 < n → Nat.ModEq M n a → budget ≤ weight n) ↔
      ∀ n : ℕ, 0 < n → n < 2 ^ M.totient → Nat.ModEq M n a → budget ≤ weight n := by
  constructor
  · intro h n hn _ hmod
    exact h n hn hmod
  · intro h
    obtain ⟨v, hv, hsmall, hmod, hmin, _⟩ := odd_modulus_positive_minimizer hM a
    intro n hn hna
    exact (h v hv hsmall hmod).trans (hmin n hn hna)

end Erdos396BinaryFold

namespace Erdos396JointDigits

open Erdos396BinaryFold

/-- The binary high-part correction is exactly its binary digit sum. -/
theorem binary_margin_lift (m x u L : ℕ) (hx : x < 2^m) (hl : L ≤ x) :
    margin 2 (x+u*2^m) L = margin 2 x L + (weight u : ℤ) := by
  rw [margin_lift Nat.prime_two m x u L hx hl,
    Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ 2*u+1)]
  simp [weight]

theorem exists_progression_parameter {u a M : ℕ} (hmod : u ≡ a [MOD M]) (hsize : a ≤ u) :
    ∃ t : ℕ, u = a+t*M := by
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hsize).mp hmod.symm
  rw [Nat.mul_comm] at ht
  exact ⟨t,by omega⟩

/-- Full binary progression test. Positive high parts require only a finite
weight test below 2^φ(M); zero is tested exactly when the progression starts
there. This covers the exceptional binary behavior illustrated above. -/
theorem safe_binary_progression_iff {M : ℕ} (hM : Odd M) (m x L a : ℕ)
    (hx : x < 2^m) (hl : L < 2^m) :
    (∀ t : ℕ, L ≤ x+(a+t*M)*2^m → 0 ≤ margin 2 (x+(a+t*M)*2^m) L) ↔
      L ≤ x ∧ (a=0 → 0 ≤ margin 2 x L) ∧
        ∀ v : ℕ, 0 < v → v < 2^M.totient → v ≡ a [MOD M] →
          0 ≤ margin 2 x L + (weight v : ℤ) := by
  have hd := Nat.totient_pos.mpr hM.pos
  have period := Nat.ModEq.pow_totient hM.coprime_two_left
  constructor
  · intro all
    have elig : L ≤ x := by
      by_contra! short
      obtain ⟨u,hm,hs,hLn,hbad⟩ := short_prefix_deficit_in_progression Nat.prime_two M a m x L
        a 0 hM.pos hM.coprime_two_left short hl
      obtain ⟨t,rt⟩ := exists_progression_parameter hm hs
      have good := all t (rt ▸ hLn)
      rw [←rt] at good
      omega
    refine ⟨elig,?_,?_⟩
    · rintro rfl
      simpa using all 0 (by simpa using elig)
    · intro v hv _ hva
      obtain ⟨u,hs,_,huv,hw⟩ := positive_weight_repeats hd period hv a
      obtain ⟨t,rt⟩ := exists_progression_parameter (huv.trans hva) hs
      have good := all t (by omega)
      rwa [←rt,binary_margin_lift m x u L hx elig,hw] at good
  · rintro ⟨elig,hzero,test⟩ t _
    let u := a+t*M
    change 0 ≤ margin 2 (x+u*2^m) L
    rw [binary_margin_lift m x u L hx elig]
    by_cases h : u=0
    · have ha : a=0 := by dsimp [u] at h; omega
      simpa [h,weight] using hzero ha
    · obtain ⟨v,hv,hmod,hw,hpos⟩ := exists_small_weight_with_pos hd period u
      have hu : u ≡ a [MOD M] := Nat.add_mul_mod_self_right a t M
      have hvpaid := test v (hpos (by omega)) hv (hmod.trans hu)
      omega

/-- Binary counterpart of the odd-prime progression classification, with the
finite weight condition accounting for the odd part of the period. -/
theorem binary_progression_local_iff {Q : ℕ} (m r L : ℕ) (hd : 2^m ∣ Q)
    (hodd : Odd (Q/2^m)) (hl : L < 2^m) :
    (∀ t : ℕ, L ≤ r+t*Q → 0 ≤ margin 2 (r+t*Q) L) ↔
      L ≤ r%2^m ∧ (r/2^m=0 → 0 ≤ margin 2 (r%2^m) L) ∧
        ∀ v : ℕ, 0 < v → v < 2^(Q/2^m).totient → v ≡ r/2^m [MOD Q/2^m] →
          0 ≤ margin 2 (r%2^m) L + (weight v : ℤ) := by
  have hP : 0 < 2^m := by positivity
  have hmul := Nat.div_mul_cancel hd
  have hn := Nat.mod_add_div r (2^m)
  have repr (t : ℕ) : r%2^m+(r/2^m+t*(Q/2^m))*2^m = r+t*Q := by
    rw [Nat.add_mul,Nat.mul_assoc,hmul,←Nat.add_assoc,Nat.mul_comm (r/2^m)]; rw [hn]
  simpa only [repr] using safe_binary_progression_iff hodd m (r%2^m) L (r/2^m) (Nat.mod_lt _ hP) hl

end Erdos396JointDigits

/-! Exact maximal-score digit recursion. The critical-depth safe-class count is
an elementary finite product; no simultaneous-prime existence is asserted. -/
namespace Erdos396JointDigits
open Finset
open scoped Classical

/-- Attaining the maximal score forces one carry and no borrow at every step. -/
theorem score_max_step_iff {p : ℕ} (hp : 0 < p) (m n L c : ℕ) (hc : c ≤ 1) :
    score p (m+1) n L c 0 = (m+1 : ℕ) ↔
      carry p (n%p) c = 1 ∧ borrow (n%p) (L%p) 0 = 0 ∧
        score p m (n/p) (L/p) 1 0 = (m : ℤ) := by
  have hout := carry_le_one hp (Nat.mod_lt n hp) hc
  have htail := score_le_digits hp m (n/p) (L/p)
    (carry p (n%p) c) (borrow (n%p) (L%p) 0) hout
  rw [score]
  constructor
  · intro h
    have hcarry : carry p (n%p) c = 1 := by omega
    have hborrow : borrow (n%p) (L%p) 0 = 0 := by omega
    rw [hcarry,hborrow] at h
    exact ⟨hcarry,hborrow,by omega⟩
  · rintro ⟨hcarry,hborrow,htail⟩
    rw [hcarry,hborrow,htail]
    push_cast
    ring

/-- The allowed low digits form one interval. -/
theorem maximal_digit_iff {p x L c : ℕ} (hp : 0 < p) (hx : x < p) (hc : c ≤ 1) :
    (carry p x c = 1 ∧ borrow x (L%p) 0 = 0) ↔
      max (L%p) ((p+1-c)/2) ≤ x := by
  have hout := carry_le_one hp hx hc
  have hcarry : carry p x c = 1 ↔ p ≤ 2*x+c := by
    unfold carry at *
    have hi : 1 ≤ (2*x+c)/p ↔ 1*p ≤ 2*x+c := Nat.le_div_iff_mul_le hp
    simp only [Nat.one_mul] at hi
    omega
  have hborrow : borrow x (L%p) 0 = 0 ↔ L%p ≤ x := by
    simp only [borrow,Nat.add_zero]
    split <;> omega
  rw [hcarry,hborrow,max_le_iff]
  omega

def maximalScoreCount (p m L c : ℕ) : ℕ :=
  ((range (p^m)).filter fun n => score p m n L c 0 = (m:ℤ)).card

theorem maximalScoreCount_zero (p L c : ℕ) : maximalScoreCount p 0 L c = 1 := by
  simp [maximalScoreCount,score]

/-- At all later positions the incoming carry is one. -/
theorem maximalScoreCount_succ {p : ℕ} (hp : 0 < p) (m L c : ℕ) (hc : c ≤ 1) :
    maximalScoreCount p (m+1) L c =
      (p-max (L%p) ((p+1-c)/2)) * maximalScoreCount p m (L/p) 1 := by
  classical
  let t := max (L%p) ((p+1-c)/2)
  have hcard : ((range p).filter fun x => t ≤ x).card = p-t := by
    have heq : (range p).filter (fun x => t ≤ x) = Ico t p := by
      ext x; simp; omega
    rw [heq,Nat.card_Ico]
  unfold maximalScoreCount
  rw [card_filter,Erdos396DigitDistribution.sum_range_digits hp]
  calc
    _ = ∑ x ∈ range p, if t ≤ x then
        ((range (p^m)).filter fun q => score p m q (L/p) 1 0 = (m:ℤ)).card else 0 := by
      apply sum_congr rfl
      intro x hx
      have hx' := mem_range.mp hx
      rw [card_filter]
      have hd (q : ℕ) : (p*q+x)/p=q := by
        rw [Nat.mul_add_div hp,Nat.div_eq_of_lt hx',Nat.add_zero]
      have hm (q : ℕ) : (p*q+x)%p=x := by
        rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hx']
      by_cases htx : t ≤ x
      · rw [if_pos htx]
        apply sum_congr rfl
        intro q hq
        congr 1
        rw [score_max_step_iff hp _ _ _ _ hc,hd,hm]
        have hgood := (maximal_digit_iff (L:=L) hp hx' hc).mpr htx
        simp only [hgood.1,hgood.2,true_and]
      · rw [if_neg htx]
        apply sum_eq_zero
        intro q hq
        rw [if_neg]
        rw [score_max_step_iff hp _ _ _ _ hc,hd,hm]
        intro h
        exact htx ((maximal_digit_iff (L:=L) hp hx' hc).mp ⟨h.1,h.2.1⟩)
    _ = ((range p).filter fun x => t ≤ x).card *
        ((range (p^m)).filter fun q => score p m q (L/p) 1 0 = (m:ℤ)).card := by
      rw [←sum_filter]
      simp
    _ = _ := by rw [hcard]

/-- Exact product over the independent allowed digit intervals. -/
theorem maximalScoreCount_product {p : ℕ} (hp : 0 < p) (m L c : ℕ) (hc : c ≤ 1) :
    maximalScoreCount p m L c = ∏ j ∈ range m,
      (p-max ((L/p^j)%p) ((p+1-(if j=0 then c else 1))/2)) := by
  induction m generalizing L c with
  | zero => simp [maximalScoreCount_zero]
  | succ m ih =>
    rw [maximalScoreCount_succ hp m L c hc,ih _ 1 (by decide),prod_range_succ']
    simp only [pow_zero,Nat.div_one,ite_true]
    rw [Nat.mul_comm]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp only [ite_self,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,
      Nat.div_div_eq_div_mul,pow_succ']

/-- A maximal score cannot conceal an initial-window borrow. -/
theorem score_max_eligible {p : ℕ} (hp : 0 < p) (m n L c : ℕ)
    (hL : L < p^m) (hc : c ≤ 1) (hs : score p m n L c 0 = (m:ℤ)) : L ≤ n := by
  induction m generalizing n L c with
  | zero => simp only [pow_zero] at hL; omega
  | succ m ih =>
    obtain ⟨hcarry,hborrow,htail⟩ := (score_max_step_iff hp m n L c hc).mp hs
    have hLq : L/p < p^m :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_succ] using hL)
    have hhigh := ih (n/p) (L/p) 1 hLq (by decide) htail
    have hlow : L%p ≤ n%p := by
      simp only [borrow,Nat.add_zero] at hborrow
      split at hborrow <;> omega
    have hm := Nat.mul_le_mul_left p hhigh
    have hn := Nat.mod_add_div n p
    have hl := Nat.mod_add_div L p
    omega

/-- At critical depth, a safe residue is exactly a maximal-score word. -/
theorem critical_safe_iff {p : ℕ} (hp : p.Prime) (m L x : ℕ)
    (hL : L<p^m) (hx : x<p^m) (hcrit : L.factorial.factorization p=m) :
    (∀ u : ℕ, L ≤ x+u*p^m → 0 ≤ margin p (x+u*p^m) L) ↔
      score p m x L 0 0 = (m:ℤ) := by
  rw [safe_residue_iff hp m x L hx hL]
  constructor
  · rintro ⟨helig,hpaid⟩
    have heq := score_margin hp m x L hx helig
    have hbound := score_le_digits hp.pos m x L 0 0 (by decide)
    simp only [factorialVal,hcrit] at heq
    unfold margin at hpaid
    omega
  · intro hs
    have helig := score_max_eligible hp.pos m x L 0 hL (by decide) hs
    refine ⟨helig,?_⟩
    have heq := score_margin hp m x L hx helig
    simp only [factorialVal,hcrit] at heq
    unfold margin
    omega

/-- Exact number of universally safe residue classes at critical digit depth. -/
theorem critical_safe_count {p : ℕ} (hp : p.Prime) (m L : ℕ)
    (hL : L<p^m) (hcrit : L.factorial.factorization p=m) :
    ((range (p^m)).filter fun x => ∀ u : ℕ, L ≤ x+u*p^m →
      0 ≤ margin p (x+u*p^m) L).card = ∏ j ∈ range m,
        (p-max ((L/p^j)%p) ((p+1-(if j=0 then 0 else 1))/2)) := by
  classical
  rw [←maximalScoreCount_product hp.pos m L 0 (by decide)]
  unfold maximalScoreCount
  congr 1
  apply filter_congr
  intro x hx
  exact critical_safe_iff hp m L x hL (mem_range.mp hx) hcrit

/-- Checked critical-depth count for length nineteen in base 2. -/
theorem critical_nineteen_base_2 :
    ((range (2^16)).filter fun x => ∀ u : ℕ, 19 ≤ x+u*2^16 →
      0 ≤ margin 2 (x+u*2^16) 19).card = 1 := by
  have hcrit : (19).factorial.factorization 2 = 16 := by
    rw [Nat.factorization_factorial (by decide : Nat.Prime 2)
      (show Nat.log 2 19 < 5 by decide)]
    decide +kernel
  rw [critical_safe_count (by decide : Nat.Prime 2) 16 19 (by decide) hcrit]
  decide +kernel

/-- Checked critical-depth count for length nineteen in base 3. -/
theorem critical_nineteen_base_3 :
    ((range (3^8)).filter fun x => ∀ u : ℕ, 19 ≤ x+u*3^8 →
      0 ≤ margin 3 (x+u*3^8) 19).card = 64 := by
  have hcrit : (19).factorial.factorization 3 = 8 := by
    rw [Nat.factorization_factorial (by decide : Nat.Prime 3)
      (show Nat.log 3 19 < 3 by decide)]
    decide +kernel
  rw [critical_safe_count (by decide : Nat.Prime 3) 8 19 (by decide) hcrit]
  decide +kernel

/-- Checked critical-depth count for length nineteen in base 5. -/
theorem critical_nineteen_base_5 :
    ((range (5^3)).filter fun x => ∀ u : ℕ, 19 ≤ x+u*5^3 →
      0 ≤ margin 5 (x+u*5^3) 19).card = 6 := by
  have hcrit : (19).factorial.factorization 5 = 3 := by
    rw [Nat.factorization_factorial (by decide : Nat.Prime 5)
      (show Nat.log 5 19 < 2 by decide)]
    decide +kernel
  rw [critical_safe_count (by decide : Nat.Prime 5) 3 19 (by decide) hcrit]
  decide +kernel

end Erdos396JointDigits

namespace Erdos396SafePrefixCRT

open Finset Erdos396JointDigits

/-- For any finite set of primes, the initial endpoint can pay all their full
demands while every endpoint in the ensuing length-L run suffers an arbitrarily
deep deficit at the same fresh prime. -/
theorem finite_primes_paid_with_failing_run (S : Finset ℕ) (L cutoff : ℕ)
    (hp : ∀ p ∈ S, p.Prime) :
    ∃ q : ℕ, q.Prime ∧ cutoff < q ∧ q ∉ S ∧
      ∀ bound deficit : ℕ, ∃ N : ℕ, bound ≤ N ∧ L ≤ N ∧
        (∀ p ∈ S, 0 ≤ margin p N L) ∧ ∀ j < L, margin q (N+j) L < -(deficit : ℤ) := by
  let d := fun p : ℕ => L + L.factorial.factorization p + 1
  let x := fun p : ℕ => p^d p-1
  have hL : ∀ p ∈ S, L < p^d p := by
    intro p h
    have hpow := Nat.lt_pow_self (n:=d p) (hp p h).one_lt
    dsimp [d] at hpow ⊢
    omega
  have hpos : ∀ p ∈ S, x p < p^d p := by
    intro p h
    have := hL p h
    dsimp [x]
    omega
  have hlen : ∀ p ∈ S, L ≤ x p := fun p h => Nat.le_pred_of_lt (hL p h)
  have hpaid : ∀ p ∈ S, 0 ≤ margin p (x p) L := by
    intro p h
    dsimp only [x]
    rw [top_endpoint_margin (hp p h) (d p) L (hL p h)]
    simp only [d, factorialVal, Nat.cast_add, Nat.cast_one]
    omega
  obtain ⟨q,hq,hcut,hfresh,all⟩ := fixed_primes_paid_with_fresh_deficits
    S d x L cutoff hp hpos hlen hpaid
  refine ⟨q,hq,hcut,hfresh,?_⟩
  intro bound deficit
  obtain ⟨N,hs,hl,hgood,hbad⟩ := all bound deficit
  exact ⟨N,hs,hl,fun p h => (hgood p h).2,hbad⟩

end Erdos396SafePrefixCRT

namespace Erdos396OddSafeLiftCount

open Finset Erdos396JointDigits Erdos396DigitDistribution
open scoped Classical

/-- Of the 820125 classes modulo 3^8 * 5^3, exactly 384 pay both 3 and 5
at every eligible length-19 window. -/
theorem nineteen_three_five :
    ((range 820125).filter fun r =>
      ∀ p ∈ ({3,5} : Finset ℕ), ∀ t : ℕ, 19 ≤ r+t*820125 →
        0 ≤ margin p (r+t*820125) 19).card = 384 := by
  let S : Finset ℕ := {3,5}
  let d := fun p : ℕ => if p=3 then 8 else 3
  have hp : ∀ p ∈ S, p.Prime := by
    intro p h
    simp only [S,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl <;> decide
  have ho : ∀ p ∈ S, 2 < p := by
    intro p h
    simp only [S,mem_insert,mem_singleton] at h
    omega
  have hl : ∀ p ∈ S, 19 < p^d p := by
    intro p h
    simp only [S,mem_insert,mem_singleton] at h
    rcases h with rfl | rfl <;> decide
  have hc := wholly_safe_count_dp S d 19 hp ho hl
  simp only [S,prod_insert (by decide : 3 ∉ ({5} : Finset ℕ)),prod_singleton,d,
    ite_true,if_neg (by decide : (5:ℕ)≠3)] at hc
  rw [count_safe_classes (by decide : Nat.Prime 3) 8 19 (by decide),
    count_safe_classes (by decide : Nat.Prime 5) 3 19 (by decide),
    critical_nineteen_base_3, critical_nineteen_base_5] at hc
  rw [show (3:ℕ)^8*5^3 = 820125 by decide,show (64:ℕ)*6=384 by decide] at hc
  refine Eq.trans ?_ hc
  apply congrArg Finset.card
  have same (P : ℕ → Prop) (i j : DecidablePred P) :
      @Finset.filter ℕ P i (range 820125) = @Finset.filter ℕ P j (range 820125) := by
    rw [Subsingleton.elim i j]
  exact same _ _ _

end Erdos396OddSafeLiftCount
