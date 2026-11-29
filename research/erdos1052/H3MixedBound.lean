import MixedProfileRectangle
import SmoothLeafCount
import PhysicalSeedCount

/-!
Physical mixed-profile counting for a sole repeated odd prime three.
The terminal-collision and Graham child-selection argument is due to
@Dugongue and @adammcarter in the registered framework. We use the published
SmoothLeafCount and PhysicalSeedCount interfaces unchanged. The separate
one-dimensional Mersenne count is the classical distinct-exponent estimate;
see @intellicoins1's registered #49834 and @drdedge's #49716 for related counts.
The mixed rectangle estimate is an elementary two-coordinate packing bound.
None of these statements supplies a uniform bound on both exponents.
-/

namespace Erdos1052H3Mixed

open Finset ArithmeticFunction Erdos1052SmoothLeaves Erdos1052MixedProfile

def mixedTerminal (P : Finset ℕ) : Finset ℕ :=
  (terminal P).filter (fun q => 0 < three q)

def mersenneTerminal (P : Finset ℕ) : Finset ℕ :=
  (terminal P).filter (fun q => three q = 0)

theorem terminal_card_partition (P : Finset ℕ) :
    (terminal P).card = (mersenneTerminal P).card + (mixedTerminal P).card := by
  symm
  simpa only [mersenneTerminal, mixedTerminal, Nat.pos_iff_ne_zero] using
    (card_filter_add_card_filter_not (s := terminal P) (fun q => three q = 0))

theorem profile_pair_injOn (P : Finset ℕ) :
    Set.InjOn (fun q => (two q, three q)) (terminal P : Set ℕ) := by
  intro p hp q hq heq
  have hi := congrArg Prod.fst heq
  have hj := congrArg Prod.snd heq
  have ep := complete_profile hp
  have eq := complete_profile hq
  change two p = two q at hi
  change three p = three q at hj
  rw [hi,hj] at ep
  omega

theorem terminal_coordinate_budgets {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) :
    (∑ q ∈ terminal P, two q) ≤ a ∧ (∑ q ∈ terminal P, three q) ≤ e := by
  obtain ⟨b2,b3⟩ := valuation_accounts hP h3 E
  have ho : Odd (3^e : ℕ) := Odd.pow (by decide : Odd (3:ℕ))
  have hd : 2 ∣ 1+3^e := by obtain ⟨v,hv⟩ := ho; omega
  have hcore := Nat.prime_two.factorization_pos_of_dvd (by positivity : 1+3^e ≠ 0) hd
  have ht : terminal P ⊆ P := filter_subset _ _
  have htwo := sum_le_sum_of_subset_of_nonneg (f := two) ht (fun _ _ _ => Nat.zero_le _)
  have hthree := sum_le_sum_of_subset_of_nonneg (f := three) ht (fun _ _ _ => Nat.zero_le _)
  omega

theorem normalized_mixed_count {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) :
    (mixedTerminal P).card^3 ≤ 32*a*e := by
  obtain ⟨hA,hE⟩ := terminal_coordinate_budgets hP h3 E
  have sub : mixedTerminal P ⊆ terminal P := filter_subset _ _
  apply mixed_profile_cube_le (mixedTerminal P) two three
  · intro q hq
    have h := three_lt_cost hP (sub hq)
    dsimp [cost] at h
    omega
  · intro q hq
    have h := (mem_filter.mp hq).2
    omega
  · exact (profile_pair_injOn P).mono sub
  · exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans hA
  · exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans hE

private theorem positive_range_sum (k : ℕ) :
    (∑ j ∈ range k, (1+j)) = (k+1).choose 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ' (k+1) 1, Nat.choose_one_right]
      norm_num only
      omega

/-- Distinct positive integral coordinates have at least the triangular sum. -/
theorem distinct_positive_sum_lower {α : Type*} (F : Finset α) (i : α → ℕ)
    (hi : ∀ x ∈ F, 1 ≤ i x) (hinj : Set.InjOn i (F : Set α)) :
    (F.card+1).choose 2 ≤ ∑ x ∈ F, i x := by
  classical
  let T := F.image (fun x => (i x : ℤ))
  have hcast : Set.InjOn (fun x => (i x : ℤ)) (F : Set α) := by
    intro x hx y hy hxy
    change (i x : ℤ) = (i y : ℤ) at hxy
    exact hinj hx hy (by exact_mod_cast hxy)
  have hc : T.card = F.card := card_image_of_injOn hcast
  have hpos : ∀ x ∈ T, (1 : ℤ) ≤ x := by
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    exact_mod_cast hi q hq
  have bound := Finset.sum_range_le_sum hpos
  rw [hc] at bound
  have hs : (∑ x ∈ T, x) = ∑ q ∈ F, (i q : ℤ) := by
    exact sum_image (fun x hx y hy hxy => hcast hx hy hxy)
  rw [hs] at bound
  have hn : (∑ j ∈ range F.card, (1+j)) ≤ ∑ q ∈ F, i q := by
    exact_mod_cast bound
  rwa [positive_range_sum] at hn

theorem normalized_mersenne_count {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) :
    ((mersenneTerminal P).card+1).choose 2 ≤ a := by
  have sub : mersenneTerminal P ⊆ terminal P := filter_subset _ _
  have hi : ∀ q ∈ mersenneTerminal P, 1 ≤ two q := by
    intro q hq
    have h := three_lt_cost hP (sub hq)
    dsimp [cost] at h
    omega
  have hinj : Set.InjOn two (mersenneTerminal P : Set ℕ) := by
    intro p hp q hq heq
    apply profile_pair_injOn P (sub hp) (sub hq)
    exact Prod.ext heq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  exact (distinct_positive_sum_lower (mersenneTerminal P) two hi hinj).trans
    ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans
      (terminal_coordinate_budgets hP h3 E).1)

theorem normalized_root_partition_bound {a e : ℕ} {P : Finset ℕ}
    (ha : 0 < a) (he : 0 < e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^a+1)*(1+3^e)*(∏ p ∈ P, (p+1)) =
      2^(a+1)*3^e*(∏ p ∈ P, p)) :
    (cardFactors (2^a+1) - padicValNat 3 (2^a+1)) +
      (cardFactors (1+3^e) - padicValNat 2 (1+3^e)) ≤
        (mersenneTerminal P).card + (mixedTerminal P).card := by
  rw [← normalized_root_size ha he hP h3 E, ← terminal_card_partition]
  exact roots_card_le_terminal hP E

/-- Simultaneous bounds for mixed terminals, pure Mersenne terminals, and the
combined seed support of a physical unitary perfect number. -/
theorem physical_mixed_bounds {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) :
    let a := padicValNat 2 n
    let e := n.factorization 3
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({3} : Finset ℕ))
    (mixedTerminal P).card^3 ≤ 32*a*e ∧
    ((mersenneTerminal P).card+1).choose 2 ≤ a ∧
    (cardFactors (2^a+1) - padicValNat 3 (2^a+1)) +
      (cardFactors (1+3^e) - padicValNat 2 (1+3^e)) ≤
        (mersenneTerminal P).card + (mixedTerminal P).card := by
  obtain ⟨ha,he,hP,h3,E⟩ := physical_balance_data hn hS
  exact ⟨normalized_mixed_count hP h3 E, normalized_mersenne_count hP h3 E,
    normalized_root_partition_bound ha he hP h3 E⟩

end Erdos1052H3Mixed
