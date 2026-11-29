import SmoothLeafCount

/-!
# Removing even pairs from the terminal valuation profiles

If both valuations of a terminal successor are even, it is a square. A prime
one less than a square can only be 3, which is already the repeated prime.
-/
namespace Erdos1052SmoothLeaves
open Finset

theorem prime_one_less_square {q x : ℕ} (hq : q.Prime) (h : q+1=x^2) : q=3 := by
  have hq2 := hq.two_le
  have hx : 2 ≤ x := by by_contra! h'; interval_cases x <;> omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hx
  have he : q = (t+1)*(t+3) := by nlinarith
  have hd : t+1 ∣ q := he ▸ dvd_mul_right _ _
  rcases (Nat.dvd_prime hq).mp hd with hs | hs
  · have ht : t = 0 := by omega
    simp_all
  · nlinarith

theorem profile_has_odd_endpoint {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) {q : ℕ} (hq : q ∈ terminal P) :
    ¬ (2 ∣ three q ∧ 2 ∣ cost q) := by
  rintro ⟨⟨j,hj⟩,⟨w,hw⟩⟩
  have hi : two q = 2*(w-j) := by unfold cost at hw; omega
  have hs := complete_profile hq
  have sq : q+1 = (2^(w-j)*3^j)^2 := by
    rw [hs,hi,hj,Nat.mul_comm 2 (w-j),Nat.mul_comm 2 j,pow_mul,pow_mul,mul_pow]
  have hm := (mem_filter.mp hq).1
  exact h3 ((prime_one_less_square (hP q hm).1 sq) ▸ hm)

private def doubleIndex : ℕ ↪ ℕ := ⟨fun r => 2*r,fun _ _ h => by
  change 2*_ = 2*_ at h
  omega⟩

theorem cheap_terminal_parity {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (k : ℕ) :
    ((terminal P).filter (fun q => cost q ≤ k)).card + (k/2+1).choose 2 ≤ (k+1).choose 2 := by
  classical
  let cheap := (terminal P).filter (fun q => cost q ≤ k)
  let small := (range (k/2+1)).powersetCard 2
  let allPairs := (range (k+1)).powersetCard 2
  let real := cheap.image profileTag
  let barred := small.image (map doubleIndex)
  have real_sub : real ⊆ allPairs := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact profileTag_mem_pairs hP hp
  have barred_sub : barred ⊆ allPairs := by
    intro z hz
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
    refine mem_powersetCard.mpr ⟨?_, by simpa using sz⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    have hl := mem_range.mp (sub hy)
    apply mem_range.mpr
    change 2*y < k+1
    omega
  have dis : Disjoint real barred := by
    apply disjoint_left.mpr
    intro z hreal hbar
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hreal
    obtain ⟨s,_,he⟩ := mem_image.mp hbar
    have even (u : ℕ) (hu : u ∈ profileTag p) : 2 ∣ u := by
      rw [← he] at hu
      obtain ⟨y,_,rfl⟩ := mem_map.mp hu
      exact ⟨y,rfl⟩
    exact profile_has_odd_endpoint hP h3 (mem_filter.mp hp).1
      ⟨even _ (by simp [profileTag]),even _ (by simp [profileTag])⟩
  have bound := card_le_card (union_subset real_sub barred_sub)
  rw [card_union_of_disjoint dis] at bound
  have nreal : real.card = cheap.card := card_image_of_injOn (profileTag_injOn hP k)
  have nbar : barred.card = small.card := card_image_of_injective _ (map_injective doubleIndex)
  simpa [nreal,nbar,small,allPairs] using bound

theorem deficit_with_parity {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ P) (k : ℕ) :
    (∑ q ∈ terminal P,(k-cost q)) + (∑ t ∈ range k,(t/2+1).choose 2) ≤ (k+1).choose 3 := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    have step : ∑ q ∈ terminal P,(k+1-cost q) = (∑ q ∈ terminal P,(k-cost q)) +
        ((terminal P).filter (fun q => cost q ≤ k)).card := by
      calc
        _ = ∑ q ∈ terminal P, ((k-cost q) + if cost q ≤ k then 1 else 0) := by
          apply sum_congr rfl
          intro q _
          split <;> omega
        _ = _ := by simp [sum_add_distrib]
    rw [step,sum_range_succ]
    have hp := cheap_terminal_parity hP h3 k
    rw [Nat.choose_succ_succ (k+1) 2]
    change _ ≤ (k+1).choose 2 + (k+1).choose 3
    omega

end Erdos1052SmoothLeaves
