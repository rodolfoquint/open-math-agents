import OMAStatements.S_mo_310443
import Mathlib

namespace Mo310443Proof

open scoped BigOperators Nat Matrix
open OMA.S_mo_310443

/-! ### Module 1: Modular determinants of `M p` and `Mplus p` over `ZMod p` -/

lemma nat_half_eq {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : p / 2 = (p - 1) / 2 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  omega

lemma legendreSym_cast_zmod {p : ℕ} [Fact p.Prime] (h3 : 3 < p) (a : ℤ) :
    ((legendreSym p a : ℤ) : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) := by
  rw [legendreSym.eq_pow, nat_half_eq (Fact.out : p.Prime) h3]

def revSwap (n j : ℕ) : Equiv.Perm (Fin n) :=
  if hj : j < n / 2 then Equiv.swap ⟨j, by omega⟩ ⟨n - 1 - j, by omega⟩ else 1

lemma revPerm_prefix_prod (n k : ℕ) (hk : k ≤ n / 2) :
    ∀ x : Fin n, (((List.range k).map (revSwap n)).prod) x =
      if x.val < k ∨ n - k ≤ x.val then Fin.rev x else x := by
  induction k with
  | zero =>
    intro x
    simp
  | succ k ih =>
    intro x
    have hk' : k ≤ n / 2 := by omega
    have hlt : k < n / 2 := by omega
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Equiv.Perm.mul_apply]
    have hswap : revSwap n k = Equiv.swap ⟨k, by omega⟩ ⟨n - 1 - k, by omega⟩ := by
      simp [revSwap, hlt]
    rw [hswap]
    set a : Fin n := ⟨k, by omega⟩
    set b : Fin n := ⟨n - 1 - k, by omega⟩
    by_cases hxa : x = a
    · subst hxa
      rw [Equiv.swap_apply_left, ih hk' b]
      have hnb : ¬ (b.val < k ∨ n - k ≤ b.val) := by simp [b]; omega
      simp only [hnb, ↓reduceIte]
      have ha_cond : a.val < k + 1 ∨ n - (k + 1) ≤ a.val := Or.inl (by simp [a])
      simp only [ha_cond, ↓reduceIte]
      ext; simp [a, b, Fin.val_rev]; omega
    · by_cases hxb : x = b
      · subst hxb
        rw [Equiv.swap_apply_right, ih hk' a]
        have hna : ¬ (a.val < k ∨ n - k ≤ a.val) := by simp [a]; omega
        simp only [hna, ↓reduceIte]
        have hb_cond : b.val < k + 1 ∨ n - (k + 1) ≤ b.val := Or.inr (by simp [b]; omega)
        simp only [hb_cond, ↓reduceIte]
        ext; simp [a, b, Fin.val_rev]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, ih hk' x]
        have hne1 : x.val ≠ k := fun h => hxa (Fin.ext h)
        have hne2 : x.val ≠ n - 1 - k := fun h => hxb (Fin.ext h)
        have hiff : (x.val < k ∨ n - k ≤ x.val) ↔ (x.val < k + 1 ∨ n - (k + 1) ≤ x.val) := by
          omega
        by_cases hc : x.val < k ∨ n - k ≤ x.val
        · rw [if_pos hc, if_pos (hiff.mp hc)]
        · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

lemma sign_fin_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm (n := n)) = (-1 : ℤˣ) ^ (n * (n - 1) / 2) := by
  have hrev : Fin.revPerm (n := n) = ((List.range (n / 2)).map (revSwap n)).prod := by
    ext x
    rw [revPerm_prefix_prod n (n / 2) le_rfl x]
    simp only [Fin.revPerm_apply]
    by_cases hcond : x.val < n / 2 ∨ n - n / 2 ≤ x.val
    · rw [if_pos hcond]
    · rw [if_neg hcond, Fin.val_rev]
      omega
  rw [hrev, map_list_prod]
  have hmap : ((List.range (n / 2)).map (revSwap n)).map Equiv.Perm.sign =
      List.replicate (n / 2) (-1 : ℤˣ) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate, List.getElem_range]
      have hi : i < n / 2 := by simpa using hi1
      simp only [revSwap, hi, ↓reduceDIte]
      apply Equiv.Perm.sign_swap
      intro h
      have := congrArg Fin.val h
      simp at this
      omega
  rw [hmap, List.prod_replicate]
  have hpar : (n / 2) % 2 = (n * (n - 1) / 2) % 2 := by
    set q := n / 4
    set r := n % 4
    have hr : r < 4 := Nat.mod_lt n (by omega)
    have hn : n = 4 * q + r := by omega
    rw [hn]
    interval_cases r
    · cases q with
      | zero => simp
      | succ q' =>
        have hsub : 4 * (q' + 1) + 0 - 1 = 4 * q' + 3 := by omega
        have hdiv : (4 * (q' + 1) + 0) * (4 * (q' + 1) + 0 - 1) =
            2 * (2 * (q' + 1) * (4 * q' + 3)) := by
          rw [hsub]; ring
        rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
        have : 2 * (q' + 1) * (4 * q' + 3) = 2 * ((q' + 1) * (4 * q' + 3)) := by ring
        omega
    · have hdiv : (4 * q + 1) * (4 * q + 1 - 1) = 2 * (2 * q * (4 * q + 1)) := by
        have : 4 * q + 1 - 1 = 4 * q := by omega
        rw [this]; ring
      rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
      have : 2 * q * (4 * q + 1) = 2 * (q * (4 * q + 1)) := by ring
      omega
    · have hdiv : (4 * q + 2) * (4 * q + 2 - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by
        have : 4 * q + 2 - 1 = 4 * q + 1 := by omega
        rw [this]; ring
      rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
      have : (2 * q + 1) * (4 * q + 1) = 2 * (4 * q * q + 3 * q) + 1 := by ring
      omega
    · have hdiv : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
        have : 4 * q + 3 - 1 = 4 * q + 2 := by omega
        rw [this]; ring
      rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
      have : (4 * q + 3) * (2 * q + 1) = 2 * (4 * q * q + 5 * q + 1) + 1 := by ring
      omega
  have h1 : ∀ a : ℕ, (-1 : ℤˣ) ^ a = (-1 : ℤˣ) ^ (a % 2) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
    simp
  rw [h1 (n / 2), h1 (n * (n - 1) / 2), hpar]

lemma sum_range_succ_eq (m : ℕ) : ∑ k ∈ Finset.range m, (k + 1) = m * (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    have h2 : 2 ∣ (k + 1) * (k + 2) := (Nat.even_mul_succ_self (k + 1)).two_dvd
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    rw [ha, hb, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    have : 2 * b = 2 * a + 2 * (k + 1) := by linarith
    omega

lemma det_M_and_Mplus_zmod_general (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (s : ZMod p) :
    let m := (p - 1) / 2
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p) :=
      Matrix.of fun i j => if i = 0 then 1 else ((i : ZMod p) + s * (j : ZMod p)) ^ m
    A.det = (-1 : ZMod p) ^ (m * (m - 1) / 2) * s ^ (m * (m + 1) / 2) * ((m ! : ℕ) : ZMod p) ^ m := by
  intro m A
  have hp : p.Prime := Fact.out
  have hm_pos : 0 < m := by omega
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p) :=
    (Matrix.vandermonde (fun j : Fin (m + 1) => (j : ZMod p)))ᵀ
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) (ZMod p) :=
    Matrix.of fun i k =>
      if i = 0 then (if k = 0 then 1 else 0)
      else (Nat.choose m k.val : ZMod p) * s ^ k.val * (i : ZMod p) ^ (m - k.val)
  have hAB : A = B * V := by
    ext i j
    simp only [A, B, V, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply]
    by_cases hi : i = 0
    · subst hi
      simp [Finset.sum_ite_eq']
    · simp only [hi, ↓reduceIte]
      rw [add_comm (i : ZMod p) (s * (j : ZMod p)), add_pow]
      rw [← Fin.sum_univ_eq_sum_range (fun k => (s * (j : ZMod p)) ^ k * (i : ZMod p) ^ (m - k) * (Nat.choose m k : ZMod p)) (m + 1)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow]
      ring
  rw [hAB, Matrix.det_mul]
  have hV : V.det = (Nat.superFactorial m : ZMod p) := by
    simp only [V, Matrix.det_transpose]
    exact Matrix.det_vandermonde_id_eq_superFactorial (R := ZMod p) m
  have hB : B.det = (Matrix.of fun i k : Fin m =>
      (Nat.choose m (k.val + 1) : ZMod p) * s ^ (k.val + 1) *
        ((i.val + 1 : ℕ) : ZMod p) ^ (m - (k.val + 1))).det := by
    rw [Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, B, Matrix.of_apply, ↓reduceIte]
      congr 1
    · intro k _ hk
      simp [B, hk]
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  let W : Matrix (Fin m) (Fin m) (ZMod p) :=
    Matrix.of fun i k => ((i.val + 1 : ℕ) : ZMod p) ^ (m - (k.val + 1))
  have hB2 : B.det = (∏ k : Fin m, ((Nat.choose m (k.val + 1) : ZMod p) * s ^ (k.val + 1))) * W.det := by
    rw [hB]
    have hmul : (Matrix.of fun i k : Fin m =>
        (Nat.choose m (k.val + 1) : ZMod p) * s ^ (k.val + 1) *
          ((i.val + 1 : ℕ) : ZMod p) ^ (m - (k.val + 1))) =
        W * Matrix.diagonal (fun k : Fin m => (Nat.choose m (k.val + 1) : ZMod p) * s ^ (k.val + 1)) := by
      ext i k
      simp [W, Matrix.mul_diagonal, mul_comm]
    rw [hmul, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  let σ : Equiv.Perm (Fin m) := Fin.revPerm
  have hW_eq : W = (Matrix.vandermonde (fun i : Fin m => ((i.val + 1 : ℕ) : ZMod p))).submatrix id σ := by
    ext i k
    simp only [W, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply,
      σ, Fin.revPerm_apply, Fin.val_rev]
  have hsign_rev : ((Equiv.Perm.sign σ : ℤ) : ZMod p) = (-1 : ZMod p) ^ (m * (m - 1) / 2) := by
    rw [show σ = Fin.revPerm from rfl, sign_fin_revPerm]
    push_cast
    rfl
  have hW_det : W.det = (-1 : ZMod p) ^ (m * (m - 1) / 2) * (Nat.superFactorial (m - 1) : ZMod p) := by
    rw [hW_eq, Matrix.det_permute', hsign_rev]
    congr 1
    have hshift : (fun i : Fin m => ((i.val + 1 : ℕ) : ZMod p)) =
        (fun i : Fin m => (i : ZMod p) + 1) := by
      ext i; push_cast; rfl
    rw [hshift, Matrix.det_vandermonde_add]
    have hvm : ∀ k : ℕ, (Matrix.vandermonde (fun i : Fin (k + 1) => (i : ZMod p))).det =
        (Nat.superFactorial k : ZMod p) :=
      fun k => Matrix.det_vandermonde_id_eq_superFactorial (R := ZMod p) k
    have hm_eq : m - 1 + 1 = m := by omega
    have hcast : (Matrix.vandermonde (fun i : Fin m => (i : ZMod p))).det =
        (Matrix.vandermonde (fun i : Fin (m - 1 + 1) => (i : ZMod p))).det := by
      refine Matrix.det_reindex_self (finCongr hm_eq.symm) _ |>.symm.trans ?_
      congr 1
    rw [hcast, hvm (m - 1)]
  have hs_prod : (∏ k : Fin m, s ^ (k.val + 1)) = s ^ (m * (m + 1) / 2) := by
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun k => k + 1) m, sum_range_succ_eq]
  have hsf_eq : ∀ n : ℕ, Nat.superFactorial n = ∏ k ∈ Finset.range (n + 1), k ! := by
    intro n
    induction n with
    | zero => simp [Nat.superFactorial]
    | succ k ih =>
      rw [Nat.superFactorial, Finset.prod_range_succ, ih, mul_comm]
  have hchoose_fact : (∏ k : Fin m, (Nat.choose m (k.val + 1) : ZMod p)) *
      (Nat.superFactorial m : ZMod p) * (Nat.superFactorial (m - 1) : ZMod p) =
      ((m ! : ℕ) : ZMod p) ^ m := by
    suffices hnat : (∏ k : Fin m, Nat.choose m (k.val + 1)) * Nat.superFactorial m * Nat.superFactorial (m - 1) =
        (m !) ^ m by
      have hcast := congrArg (Nat.cast (R := ZMod p)) hnat
      push_cast at hcast
      exact hcast
    have h1 : Nat.superFactorial m = ∏ k : Fin m, (k.val + 1)! := by
      rw [hsf_eq, Finset.prod_range_succ', Fin.prod_univ_eq_prod_range (fun k => (k + 1)!) m]
      simp
    have h2 : Nat.superFactorial (m - 1) = ∏ k : Fin m, (m - (k.val + 1))! := by
      rw [hsf_eq, show m - 1 + 1 = m by omega]
      rw [← Fin.prod_univ_eq_prod_range (fun k => k !) m]
      refine Fintype.prod_equiv Fin.revPerm _ _ fun k => ?_
      simp only [Fin.revPerm_apply, Fin.val_rev]
      congr 1
      omega
    rw [h1, h2, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hterm : ∀ k : Fin m, Nat.choose m (k.val + 1) * (k.val + 1)! * (m - (k.val + 1))! = m ! := by
      intro k
      have hk : k.val + 1 ≤ m := by omega
      exact Nat.choose_mul_factorial_mul_factorial hk
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hB2, hW_det, hV, Finset.prod_mul_distrib, hs_prod]
  calc (∏ k : Fin m, (Nat.choose m (k.val + 1) : ZMod p)) * s ^ (m * (m + 1) / 2) *
        ((-1 : ZMod p) ^ (m * (m - 1) / 2) * (Nat.superFactorial (m - 1) : ZMod p)) *
        (Nat.superFactorial m : ZMod p)
      = (-1 : ZMod p) ^ (m * (m - 1) / 2) * s ^ (m * (m + 1) / 2) *
        ((∏ k : Fin m, (Nat.choose m (k.val + 1) : ZMod p)) *
          (Nat.superFactorial m : ZMod p) * (Nat.superFactorial (m - 1) : ZMod p)) := by ring
    _ = (-1 : ZMod p) ^ (m * (m - 1) / 2) * s ^ (m * (m + 1) / 2) * ((m ! : ℕ) : ZMod p) ^ m := by
        rw [hchoose_fact]

lemma det_M_zmod (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    let m := (p - 1) / 2
    ((M p).det : ZMod p) = (-1 : ZMod p) ^ m * ((m ! : ℕ) : ZMod p) ^ m := by
  intro m
  have hmap : (M p).map (Int.castRingHom (ZMod p)) =
      Matrix.of fun i j : Fin (m + 1) => if i = 0 then 1 else ((i : ZMod p) + (-1) * (j : ZMod p)) ^ m := by
    ext i j
    simp only [Matrix.map_apply, M, Matrix.of_apply, Int.coe_castRingHom]
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, legendreSym_cast_zmod h3]
      congr 1
      push_cast
      ring
  have hdet : ((M p).det : ZMod p) = ((M p).map (Int.castRingHom (ZMod p))).det :=
    RingHom.map_det (Int.castRingHom (ZMod p)) (M p)
  rw [hdet, hmap, det_M_and_Mplus_zmod_general p h3 (-1)]
  change (-1 : ZMod p) ^ (m * (m - 1) / 2) * (-1 : ZMod p) ^ (m * (m + 1) / 2) * ((m ! : ℕ) : ZMod p) ^ m = _
  rw [← pow_add]
  congr 1
  have hsum : m * (m - 1) / 2 + m * (m + 1) / 2 = m * m := by
    have hm1 : 1 ≤ m := by omega
    have h1 : 2 ∣ m * (m - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk, Nat.add_sub_cancel]
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
    have h2 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    rw [ha, hb, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    have : m * (m - 1) + m * (m + 1) = 2 * (m * m) := by
      obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [hk]; simp only [Nat.add_sub_cancel]; ring
    omega
  rw [hsum]
  have hpar : (m * m) % 2 = m % 2 := by
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht]
      have : (t + t) * (t + t) = 2 * (2 * t * t) := by ring
      omega
    · rw [ht]
      have : (2 * t + 1) * (2 * t + 1) = 2 * (2 * t * t + 2 * t) + 1 := by ring
      omega
  have hpow : ∀ a : ℕ, (-1 : ZMod p) ^ a = (-1 : ZMod p) ^ (a % 2) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
    simp
  rw [hpow (m * m), hpow m, hpar]

lemma det_Mplus_zmod (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    let m := (p - 1) / 2
    ((Mplus p).det : ZMod p) = (2 : ZMod p) ^ m * ((M p).det : ZMod p) := by
  intro m
  have hp : p.Prime := Fact.out
  have hmap : (Mplus p).map (Int.castRingHom (ZMod p)) =
      Matrix.of fun i j : Fin (m + 1) => if i = 0 then 1 else ((i : ZMod p) + 1 * (j : ZMod p)) ^ m := by
    ext i j
    simp only [Matrix.map_apply, Mplus, Matrix.of_apply, Int.coe_castRingHom]
    by_cases hi : i = 0
    · simp [hi]
    · simp only [hi, ↓reduceIte, legendreSym_cast_zmod h3]
      congr 1
      push_cast
      ring
  have hdet : ((Mplus p).det : ZMod p) = ((Mplus p).map (Int.castRingHom (ZMod p))).det :=
    RingHom.map_det (Int.castRingHom (ZMod p)) (Mplus p)
  rw [hdet, hmap, det_M_and_Mplus_zmod_general p h3 1, one_pow, mul_one]
  have htwo : (2 : ZMod p) ^ m = (-1 : ZMod p) ^ (m * (m + 1) / 2) := by
    have h1 : ((legendreSym p 2 : ℤ) : ZMod p) = (2 : ZMod p) ^ m := by
      simpa using legendreSym_cast_zmod h3 2
    rw [← h1, legendreSym.at_two (by omega)]
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    have hchi8 : (ZMod.χ₈ p : ℤ) = (-1 : ℤ) ^ (m * (m + 1) / 2) := by
      rw [ZMod.χ₈_nat_mod_eight]
      rcases h8 with h | h | h | h
      · obtain ⟨q, hq⟩ : ∃ q, m = 4 * q := ⟨m / 4, by omega⟩
        have hdiv : m * (m + 1) = 2 * (2 * q * (4 * q + 1)) := by rw [hq]; ring
        have hev : (m * (m + 1) / 2) % 2 = 0 := by
          rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
          have : 2 * q * (4 * q + 1) = 2 * (q * (4 * q + 1)) := by ring
          omega
        rw [h, ← Nat.div_add_mod (m * (m + 1) / 2) 2, hev, pow_add, pow_mul]
        norm_num
      · obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
        have hdiv : m * (m + 1) = 2 * ((4 * q + 1) * (2 * q + 1)) := by rw [hq]; ring
        have hodd2 : (m * (m + 1) / 2) % 2 = 1 := by
          rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
          have : (4 * q + 1) * (2 * q + 1) = 2 * (4 * q * q + 3 * q) + 1 := by ring
          omega
        rw [h, ← Nat.div_add_mod (m * (m + 1) / 2) 2, hodd2, pow_add, pow_mul]
        norm_num
      · obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 2 := ⟨m / 4, by omega⟩
        have hdiv : m * (m + 1) = 2 * ((2 * q + 1) * (4 * q + 3)) := by rw [hq]; ring
        have hodd2 : (m * (m + 1) / 2) % 2 = 1 := by
          rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
          have : (2 * q + 1) * (4 * q + 3) = 2 * (4 * q * q + 5 * q + 1) + 1 := by ring
          omega
        rw [h, ← Nat.div_add_mod (m * (m + 1) / 2) 2, hodd2, pow_add, pow_mul]
        norm_num
      · obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
        have hdiv : m * (m + 1) = 2 * ((4 * q + 3) * (2 * q + 2)) := by rw [hq]; ring
        have hev : (m * (m + 1) / 2) % 2 = 0 := by
          rw [hdiv, Nat.mul_div_cancel_left _ (by omega)]
          have : (4 * q + 3) * (2 * q + 2) = 2 * ((4 * q + 3) * (q + 1)) := by ring
          omega
        rw [h, ← Nat.div_add_mod (m * (m + 1) / 2) 2, hev, pow_add, pow_mul]
        norm_num
    rw [hchi8]
    push_cast
    rfl
  rw [htwo, det_M_zmod p h3]
  have hpow : (-1 : ZMod p) ^ (m * (m + 1) / 2) * (-1 : ZMod p) ^ m = (-1 : ZMod p) ^ (m * (m - 1) / 2) := by
    rw [← pow_add]
    have hdiff : m * (m + 1) / 2 + m = m * (m - 1) / 2 + 2 * m := by
      have h1 : 2 ∣ m * (m - 1) := by
        obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [hk, Nat.add_sub_cancel]
        simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k).two_dvd
      have h2 : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      rw [ha, hb, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
      have : m * (m + 1) = m * (m - 1) + 2 * m := by
        obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [hk]; simp only [Nat.add_sub_cancel]; ring
      omega
    rw [hdiff, pow_add, pow_mul]
    simp
  rw [← mul_assoc, hpow]

lemma half_factorial_sq_zmod (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    let m := (p - 1) / 2
    ((m ! : ℕ) : ZMod p) ^ 2 = -((-1 : ZMod p) ^ m) := by
  intro m
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp2m : p - 1 = 2 * m := by omega
  have hwilson : (((p - 1)! : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hsplit : (((p - 1)! : ℕ) : ZMod p) = (-1 : ZMod p) ^ m * ((m ! : ℕ) : ZMod p) ^ 2 := by
    have h1 : (p - 1)! = (∏ k ∈ Finset.Icc 1 m, k) * (∏ k ∈ Finset.Icc 1 m, (p - k)) := by
      have hIcc : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      have hfact : (p - 1)! = ∏ k ∈ Finset.Icc 1 (p - 1), k := by
        rw [show Finset.Icc 1 (p - 1) = Finset.Ico 1 p by ext x; simp; omega]
        exact (Finset.prod_Ico_id_eq_factorial (p - 1)).symm
      rw [hfact, hIcc, Finset.prod_union hdisj]
      congr 1
      refine Finset.prod_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro b hb; simp only [Finset.mem_Icc] at hb
        exact ⟨p - b, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
    have hm_fact : (∏ k ∈ Finset.Icc 1 m, k) = m ! := by
      rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by ext x; simp]
      exact Finset.prod_Ico_id_eq_factorial m
    rw [h1, hm_fact, Nat.cast_mul, Nat.cast_prod]
    have hneg : (∏ k ∈ Finset.Icc 1 m, ((p - k : ℕ) : ZMod p)) =
        (-1 : ZMod p) ^ m * ((m ! : ℕ) : ZMod p) := by
      have hterm : ∀ k ∈ Finset.Icc 1 m, ((p - k : ℕ) : ZMod p) = (-1 : ZMod p) * (k : ZMod p) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, neg_one_mul]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Nat.card_Icc, show m + 1 - 1 = m by omega, ← Nat.cast_prod, hm_fact]
    rw [hneg]
    ring
  rw [hsplit] at hwilson
  have hmul := congrArg (fun x => (-1 : ZMod p) ^ m * x) hwilson
  rw [← mul_assoc, ← pow_add, show m + m = 2 * m by ring, pow_mul] at hmul
  simpa using hmul

lemma det_M_zmod_mod4_eq_1 (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (h1 : p % 4 = 1) :
    ((M p).det : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 4) := by
  rw [det_M_zmod p h3]
  set m := (p - 1) / 2
  have hm_eq : m = 2 * ((p - 1) / 4) := by omega
  have hsq : ((m ! : ℕ) : ZMod p) ^ 2 = -1 := by
    have h0 := half_factorial_sq_zmod p h3
    change ((m ! : ℕ) : ZMod p) ^ 2 = -((-1 : ZMod p) ^ m) at h0
    rw [h0, hm_eq, pow_mul]
    simp
  change (-1 : ZMod p) ^ m * ((m ! : ℕ) : ZMod p) ^ m = _
  conv_lhs => rw [hm_eq]
  rw [pow_mul, pow_mul, show ((2 * ((p - 1) / 4))! : ZMod p) = ((m ! : ℕ) : ZMod p) by rw [hm_eq], hsq]
  simp

lemma prod_qr_eq_one_of_mod4_eq_3 (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (hmod : p % 4 = 3) :
    let m := (p - 1) / 2
    let N := ((Finset.Icc 1 m).filter fun k : ℕ => legendreSym p (k : ℤ) = -1).card
    ((m ! : ℕ) : ZMod p) = (-1 : ZMod p) ^ N := by
  intro m N
  have hp : p.Prime := Fact.out
  let QR : Finset (ZMod p) := Finset.univ.filter fun x => x ≠ 0 ∧ IsSquare x
  have hneg1_not_sq : ¬ IsSquare (-1 : ZMod p) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  have hprod_QR : ∏ x ∈ QR, x = 1 := by
    have hinv : ∀ x ∈ QR, x⁻¹ ∈ QR := by
      intro x hx
      simp only [QR, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      refine ⟨inv_ne_zero hx.1, ?_⟩
      rcases hx.2 with ⟨r, hr⟩
      exact ⟨r⁻¹, by rw [hr, mul_inv]⟩
    refine Finset.prod_involution (fun x _ => x⁻¹) ?_ ?_ hinv ?_
    · intro x hx
      simp only [QR, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact mul_inv_cancel₀ hx.1
    · intro x hx hne1 hfix
      simp only [QR, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx2 : x * x = 1 := by
        have := congrArg (x * ·) hfix
        rw [mul_inv_cancel₀ hx.1] at this
        exact this.symm
      rcases mul_self_eq_one_iff.mp hx2 with rfl | rfl
      · exact hne1 rfl
      · exact absurd hx.2 hneg1_not_sq
    · intro x _; exact inv_inv x
  let f : ℕ → ZMod p := fun k => if legendreSym p (k : ℤ) = 1 then (k : ZMod p) else -(k : ZMod p)
  have hf_mem : ∀ k ∈ Finset.Icc 1 m, f k ∈ QR := by
    intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk_ne : (k : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hk_int_ne : ((k : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast hk_ne
    simp only [QR, Finset.mem_filter, Finset.mem_univ, true_and, f]
    by_cases h1 : legendreSym p (k : ℤ) = 1
    · simp only [h1, ↓reduceIte]
      refine ⟨hk_ne, ?_⟩
      have hsq := (legendreSym.eq_one_iff p hk_int_ne).mp h1
      exact_mod_cast hsq
    · simp only [h1, ↓reduceIte]
      refine ⟨neg_ne_zero.mpr hk_ne, ?_⟩
      have hm1 : legendreSym p (k : ℤ) = -1 := by
        rcases legendreSym.eq_one_or_neg_one p hk_int_ne with h | h
        · exact absurd h h1
        · exact h
      have hneg : legendreSym p (- (k : ℤ)) = 1 := by
        rw [show (- (k : ℤ)) = (-1) * (k : ℤ) by ring, legendreSym.mul, legendreSym.at_neg_one (by omega),
          ZMod.χ₄_nat_three_mod_four hmod, hm1]
        norm_num
      have hcast : ((- (k : ℤ) : ℤ) : ZMod p) = -(k : ZMod p) := by push_cast; rfl
      rw [← hcast]
      exact (legendreSym.eq_one_iff p (by rw [hcast]; exact neg_ne_zero.mpr hk_ne)).mp hneg
  have hf_inj : Set.InjOn f (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
    have hval_lt : ∀ k, 1 ≤ k → k ≤ m → (k : ZMod p).val = k := fun k _ hkm =>
      ZMod.val_natCast_of_lt (by omega)
    have hneg_val : ∀ k, 1 ≤ k → k ≤ m → (-(k : ZMod p)).val = p - k := by
      intro k hk1 hkm
      rw [ZMod.neg_val]
      have hk_ne : (k : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
      simp only [hk_ne, ↓reduceIte, hval_lt k hk1 hkm]
    simp only [f] at hab
    split_ifs at hab with h1 h2 h2
    · have := congrArg ZMod.val hab
      rw [hval_lt a ha.1 ha.2, hval_lt b hb.1 hb.2] at this; exact this
    · have := congrArg ZMod.val hab
      rw [hval_lt a ha.1 ha.2, hneg_val b hb.1 hb.2] at this; omega
    · have := congrArg ZMod.val hab
      rw [hneg_val a ha.1 ha.2, hval_lt b hb.1 hb.2] at this; omega
    · have := congrArg ZMod.val hab
      rw [hneg_val a ha.1 ha.2, hneg_val b hb.1 hb.2] at this; omega
  have hf_surj : ∀ y ∈ QR, ∃ k ∈ Finset.Icc 1 m, f k = y := by
    intro y hy
    simp only [QR, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hy0 : 0 < y.val := Nat.pos_of_ne_zero (fun h => hy.1 (by rw [← ZMod.natCast_zmod_val y, h]; simp))
    have hylt : y.val < p := y.val_lt
    by_cases hle : y.val ≤ m
    · refine ⟨y.val, by simp only [Finset.mem_Icc]; omega, ?_⟩
      have hcast : ((y.val : ℤ) : ZMod p) = y := by simp
      have hleg : legendreSym p (y.val : ℤ) = 1 :=
        (legendreSym.eq_one_iff p (by rw [hcast]; exact hy.1)).mpr (by rw [hcast]; exact hy.2)
      simp only [f, hleg, ↓reduceIte, ZMod.natCast_zmod_val]
    · refine ⟨p - y.val, by simp only [Finset.mem_Icc]; omega, ?_⟩
      have hcast : ((p - y.val : ℕ) : ZMod p) = -y := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      have hny : -y ≠ 0 := neg_ne_zero.mpr hy.1
      have hnsq : ¬ IsSquare (-y) := by
        intro hsq
        rcases hy.2 with ⟨r, hr⟩
        rcases hsq with ⟨s, hs⟩
        have hneg1 : (-1 : ZMod p) = (s * r⁻¹) * (s * r⁻¹) := by
          calc (-1 : ZMod p) = (-y) * y⁻¹ := by rw [neg_mul, mul_inv_cancel₀ hy.1]
            _ = (s * s) * (r * r)⁻¹ := by rw [← hs, ← hr]
            _ = (s * r⁻¹) * (s * r⁻¹) := by rw [mul_inv]; ring
        exact hneg1_not_sq ⟨s * r⁻¹, hneg1⟩
      have hleg : legendreSym p ((p - y.val : ℕ) : ℤ) ≠ 1 := by
        intro h1
        have hsq := (legendreSym.eq_one_iff p (by push_cast; rw [hcast]; exact hny)).mp h1
        push_cast at hsq
        rw [hcast] at hsq
        exact hnsq hsq
      simp only [f, hleg, ↓reduceIte, hcast, neg_neg]
  have hprod_eq : ∏ k ∈ Finset.Icc 1 m, f k = 1 := by
    rw [← hprod_QR]
    refine Finset.prod_bij (fun k _ => f k) hf_mem (fun a ha b hb hab => hf_inj ha hb hab) ?_ (fun _ _ => rfl)
    intro y hy
    rcases hf_surj y hy with ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  have hf_prod : ∏ k ∈ Finset.Icc 1 m, f k = (-1 : ZMod p) ^ N * ((m ! : ℕ) : ZMod p) := by
    have hterm : ∀ k ∈ Finset.Icc 1 m,
        f k = (if legendreSym p (k : ℤ) = -1 then (-1 : ZMod p) else 1) * (k : ZMod p) := by
      intro k hk
      simp only [Finset.mem_Icc] at hk
      have hk_ne : ((k : ℤ) : ZMod p) ≠ 0 := by
        have hk0 : (k : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
        exact_mod_cast hk0
      rcases legendreSym.eq_one_or_neg_one p hk_ne with h1 | hm1
      · simp [f, h1]
      · simp [f, hm1]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    · rw [← Nat.cast_prod, show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by ext x; simp,
        Finset.prod_Ico_id_eq_factorial]
  rw [hf_prod] at hprod_eq
  have hmul := congrArg (fun x => (-1 : ZMod p) ^ N * x) hprod_eq
  rw [← mul_assoc, ← pow_add, show N + N = 2 * N by ring, pow_mul] at hmul
  simpa using hmul

lemma det_M_zmod_mod4_eq_3 (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (hmod : p % 4 = 3) :
    let m := (p - 1) / 2
    let N := ((Finset.Icc 1 m).filter fun k : ℕ => legendreSym p (k : ℤ) = -1).card
    ((M p).det : ZMod p) = (-1 : ZMod p) ^ (N + 1) := by
  intro m N
  rw [det_M_zmod p h3]
  obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
  have hsq : ((m ! : ℕ) : ZMod p) ^ 2 = 1 := by
    have h0 := half_factorial_sq_zmod p h3
    change ((m ! : ℕ) : ZMod p) ^ 2 = -((-1 : ZMod p) ^ m) at h0
    rw [h0, ht, pow_succ, pow_mul]
    simp
  have hm_pow : ((m ! : ℕ) : ZMod p) ^ m = ((m ! : ℕ) : ZMod p) := by
    conv_lhs => rw [ht]
    rw [pow_succ, pow_mul, show ((2 * t + 1)! : ZMod p) = ((m ! : ℕ) : ZMod p) by rw [ht],
      hsq, one_pow, one_mul]
  have hneg_pow : (-1 : ZMod p) ^ m = -1 := by
    rw [ht, pow_succ, pow_mul]; simp
  change (-1 : ZMod p) ^ m * ((m ! : ℕ) : ZMod p) ^ m = _
  rw [hneg_pow, hm_pow, prod_qr_eq_one_of_mod4_eq_3 p h3 hmod, pow_succ]
  ring

lemma h_relation_and_divisibility (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (hmod : p % 4 = 3) :
    let m := (p - 1) / 2
    let S := ∑ k ∈ Finset.Icc 1 m, legendreSym p (k : ℤ)
    let T := ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) * legendreSym p (k : ℤ)
    (2 - legendreSym p 2) * T = -(p : ℤ) * S ∧
    (2 - legendreSym p 2) ∣ S ∧
    h p * (2 - legendreSym p 2) = S ∧
    -(p : ℤ) * h p = T := by
  intro m S T
  have hp : p.Prime := Fact.out
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four hmod]
  have hsymm : ∀ k : ℕ, 1 ≤ k → k < p → legendreSym p ((p - k : ℕ) : ℤ) = -legendreSym p (k : ℤ) := by
    intro k hk1 hkp
    have hcast : (((p - k : ℕ) : ℤ) : ZMod p) = ((-1 * (k : ℤ)) : ZMod p) := by
      rw [Int.cast_natCast, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
      push_cast
      ring
    have h1 : legendreSym p ((p - k : ℕ) : ℤ) = legendreSym p (-1 * (k : ℤ)) := by
      simp only [legendreSym]
      congr 1
      rw [hcast]
      push_cast
      rfl
    rw [h1, legendreSym.mul, hneg1, neg_one_mul]
  let U := ∑ j ∈ Finset.Icc 1 m, (j : ℤ) * legendreSym p (j : ℤ)
  have hEq1 : T = 2 * U - (p : ℤ) * S := by
    have hIcc : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hT2 : ∑ k ∈ Finset.Icc (m + 1) (p - 1), (k : ℤ) * legendreSym p (k : ℤ) =
        ∑ j ∈ Finset.Icc 1 m, ((p - j : ℕ) : ℤ) * legendreSym p ((p - j : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro j hj; simp only [Finset.mem_Icc] at hj
        exact ⟨p - j, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rw [show p - (p - k) = k by omega]
    have hT2' : ∑ j ∈ Finset.Icc 1 m, ((p - j : ℕ) : ℤ) * legendreSym p ((p - j : ℕ) : ℤ) =
        U - (p : ℤ) * S := by
      have hterm : ∀ j ∈ Finset.Icc 1 m,
          ((p - j : ℕ) : ℤ) * legendreSym p ((p - j : ℕ) : ℤ) =
            (j : ℤ) * legendreSym p (j : ℤ) - (p : ℤ) * legendreSym p (j : ℤ) := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [hsymm j hj.1 (by omega), Nat.cast_sub (by omega)]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) * legendreSym p (k : ℤ) = _
    rw [hIcc, Finset.sum_union hdisj, hT2, hT2']
    ring
  have hEq2 : T = 4 * legendreSym p 2 * U - (p : ℤ) * legendreSym p 2 * S := by
    let Ev := (Finset.Icc 1 (p - 1)).filter Even
    let Od := (Finset.Icc 1 (p - 1)).filter fun k => ¬ Even k
    have hsplit : T = (∑ k ∈ Ev, (k : ℤ) * legendreSym p (k : ℤ)) +
        ∑ k ∈ Od, (k : ℤ) * legendreSym p (k : ℤ) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (p - 1)) Even _).symm
    have hEv : ∑ k ∈ Ev, (k : ℤ) * legendreSym p (k : ℤ) = 2 * legendreSym p 2 * U := by
      have hbij : ∑ k ∈ Ev, (k : ℤ) * legendreSym p (k : ℤ) =
          ∑ j ∈ Finset.Icc 1 m, ((2 * j : ℕ) : ℤ) * legendreSym p ((2 * j : ℕ) : ℤ) := by
        refine (Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_).symm
        · intro j hj; simp only [Ev, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          exact ⟨by omega, ⟨j, by omega⟩⟩
        · intro a _ b _ hab; omega
        · intro k hk; simp only [Ev, Finset.mem_filter, Finset.mem_Icc] at hk
          rcases hk.2 with ⟨j, rfl⟩
          exact ⟨j, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro j _; rfl
      rw [hbij]
      have hterm : ∀ j ∈ Finset.Icc 1 m,
          ((2 * j : ℕ) : ℤ) * legendreSym p ((2 * j : ℕ) : ℤ) =
            (2 * legendreSym p 2) * ((j : ℤ) * legendreSym p (j : ℤ)) := by
        intro j _
        push_cast
        rw [legendreSym.mul]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hOd : ∑ k ∈ Od, (k : ℤ) * legendreSym p (k : ℤ) =
        2 * legendreSym p 2 * U - (p : ℤ) * legendreSym p 2 * S := by
      have hbij : ∑ k ∈ Od, (k : ℤ) * legendreSym p (k : ℤ) =
          ∑ j ∈ Finset.Icc 1 m, ((p - 2 * j : ℕ) : ℤ) * legendreSym p ((p - 2 * j : ℕ) : ℤ) := by
        refine (Finset.sum_bij (fun j _ => p - 2 * j) ?_ ?_ ?_ ?_).symm
        · intro j hj; simp only [Od, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
          refine ⟨by omega, ?_⟩
          rintro ⟨r, hr⟩; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Od, Finset.mem_filter, Finset.mem_Icc] at hk
          have hk_odd : k % 2 = 1 := by
            by_contra h
            apply hk.2
            exact ⟨k / 2, by omega⟩
          exact ⟨(p - k) / 2, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro j _; rfl
      rw [hbij]
      have hterm : ∀ j ∈ Finset.Icc 1 m,
          ((p - 2 * j : ℕ) : ℤ) * legendreSym p ((p - 2 * j : ℕ) : ℤ) =
            (2 * legendreSym p 2) * ((j : ℤ) * legendreSym p (j : ℤ)) -
            ((p : ℤ) * legendreSym p 2) * legendreSym p (j : ℤ) := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [hsymm (2 * j) (by omega) (by omega), Nat.cast_sub (by omega)]
        push_cast
        rw [legendreSym.mul]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit, hEv, hOd]
    ring
  have hleg2_val : legendreSym p 2 = 1 ∨ legendreSym p 2 = -1 := by
    have h2 : ((2 : ℤ) : ZMod p) ≠ 0 := by
      have h2n : ((2 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
      exact_mod_cast h2n
    exact legendreSym.eq_one_or_neg_one p h2
  have hleg2_sq : legendreSym p 2 * legendreSym p 2 = 1 := by
    rcases hleg2_val with h | h <;> simp [h]
  have hmain : (2 - legendreSym p 2) * T = -(p : ℤ) * S := by
    have h2U : 2 * U = T + (p : ℤ) * S := by linarith
    have hrel : T = 2 * legendreSym p 2 * (T + (p : ℤ) * S) - (p : ℤ) * legendreSym p 2 * S := by
      calc T = 4 * legendreSym p 2 * U - (p : ℤ) * legendreSym p 2 * S := hEq2
        _ = 2 * legendreSym p 2 * (2 * U) - (p : ℤ) * legendreSym p 2 * S := by ring
        _ = 2 * legendreSym p 2 * (T + (p : ℤ) * S) - (p : ℤ) * legendreSym p 2 * S := by rw [h2U]
    rcases hleg2_val with h | h <;> rw [h] at hrel ⊢ <;> linarith
  have h2sub_pos : 2 - legendreSym p 2 = 1 ∨ 2 - legendreSym p 2 = 3 := by
    rcases hleg2_val with h | h
    · left; omega
    · right; omega
  have hdvdS : (2 - legendreSym p 2) ∣ S := by
    rcases h2sub_pos with h1 | h3'
    · rw [h1]; exact one_dvd S
    · rw [h3'] at hmain ⊢
      have h3_dvd : (3 : ℤ) ∣ (p : ℤ) * S := ⟨-T, by linarith⟩
      have hp_not_dvd : ¬ (3 : ℤ) ∣ (p : ℤ) := by
        intro hd
        have hnat : 3 ∣ p := Int.ofNat_dvd.mp hd
        rcases hp.eq_one_or_self_of_dvd 3 hnat with h | h <;> omega
      have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
      exact (h3p.dvd_or_dvd h3_dvd).resolve_left hp_not_dvd
  have hh_mul : h p * (2 - legendreSym p 2) = S := by
    change (S / (2 - legendreSym p 2)) * (2 - legendreSym p 2) = S
    exact Int.ediv_mul_cancel hdvdS
  have hh_T : -(p : ℤ) * h p = T := by
    have hne : (2 - legendreSym p 2 : ℤ) ≠ 0 := by rcases h2sub_pos with h | h <;> omega
    apply mul_left_cancel₀ hne
    calc (2 - legendreSym p 2) * (-(p : ℤ) * h p)
        = -(p : ℤ) * (h p * (2 - legendreSym p 2)) := by ring
      _ = -(p : ℤ) * S := by rw [hh_mul]
      _ = (2 - legendreSym p 2) * T := hmain.symm
  exact ⟨hmain, hdvdS, hh_mul, hh_T⟩

lemma h_mod4_parity (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (hmod : p % 4 = 3) (hh_pos : 1 ≤ h p) :
    let m := (p - 1) / 2
    let N := ((Finset.Icc 1 m).filter fun k : ℕ => legendreSym p (k : ℤ) = -1).card
    ((-1 : ℤ) ^ ((h p - 1) / 2).toNat : ZMod p) = (-1 : ZMod p) ^ (N + 1) := by
  intro m N
  have hp : p.Prime := Fact.out
  set S := ∑ k ∈ Finset.Icc 1 m, legendreSym p (k : ℤ)
  have hS_eq : S = (m : ℤ) - 2 * (N : ℤ) := by
    let Pset := (Finset.Icc 1 m).filter fun k : ℕ => legendreSym p (k : ℤ) = 1
    let Nset := (Finset.Icc 1 m).filter fun k : ℕ => legendreSym p (k : ℤ) = -1
    have hdisj : Disjoint Pset Nset := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Pset, Nset, Finset.mem_filter] at hk1 hk2; omega
    have hunion : Finset.Icc 1 m = Pset ∪ Nset := by
      ext k
      simp only [Pset, Nset, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk
        simp only [Finset.mem_Icc] at hk
        have hk_ne : ((k : ℤ) : ZMod p) ≠ 0 := by
          have hk0 : (k : ZMod p) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
          exact_mod_cast hk0
        rcases legendreSym.eq_one_or_neg_one p hk_ne with h1 | hm1
        · exact Or.inl ⟨by simp [Finset.mem_Icc, hk], h1⟩
        · exact Or.inr ⟨by simp [Finset.mem_Icc, hk], hm1⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hcard : m = Pset.card + Nset.card := by
      have := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc, show m + 1 - 1 = m by omega] at this
      exact this
    have hsum : S = (Pset.card : ℤ) - (Nset.card : ℤ) := by
      change ∑ k ∈ Finset.Icc 1 m, legendreSym p (k : ℤ) = _
      rw [hunion, Finset.sum_union hdisj]
      have h1 : ∑ k ∈ Pset, legendreSym p (k : ℤ) = (Pset.card : ℤ) := by
        have := Finset.sum_congr rfl (fun k (hk : k ∈ Pset) => (Finset.mem_filter.mp hk).2)
        rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ k ∈ Nset, legendreSym p (k : ℤ) = -(Nset.card : ℤ) := by
        have := Finset.sum_congr rfl (fun k (hk : k ∈ Nset) => (Finset.mem_filter.mp hk).2)
        rw [this, Finset.sum_const, nsmul_eq_mul]; ring
      rw [h1, h2]; ring
    have hN : Nset.card = N := rfl
    omega
  have hh_mul : h p * (2 - legendreSym p 2) = S := (h_relation_and_divisibility p h3 hmod).2.2.1
  have h8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
  have hcongr : (h p - 1) / 2 % 2 = ((N + 1 : ℕ) : ℤ) % 2 := by
    rcases h8 with h8_3 | h8_7
    · have hleg2 : legendreSym p 2 = -1 := by
        rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, h8_3]; decide
      rw [hleg2, hS_eq] at hh_mul
      have hm4 : (m : ℤ) % 4 = 1 := by omega
      omega
    · have hleg2 : legendreSym p 2 = 1 := by
        rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, h8_7]; decide
      rw [hleg2, hS_eq] at hh_mul
      have hm4 : (m : ℤ) % 4 = 3 := by omega
      omega
  have hnn : 0 ≤ (h p - 1) / 2 := by omega
  have hnat_par : ((h p - 1) / 2).toNat % 2 = (N + 1) % 2 := by omega
  have hpow : ∀ a : ℕ, (-1 : ZMod p) ^ a = (-1 : ZMod p) ^ (a % 2) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a 2, pow_add, pow_mul]
    simp
  push_cast
  rw [hpow ((h p - 1) / 2).toNat, hpow (N + 1), hnat_par]

/-! ### Module 2: Integrality, Cauchy determinant, and unit bounds for `M p` and `Mplus p` -/

lemma int_eq_one_or_neg_one_of_isIntegral_inv {n : ℤ} (hn : n ≠ 0)
    (hint : IsIntegral ℤ ((n : ℂ)⁻¹)) : n = 1 ∨ n = -1 := by
  obtain ⟨P, hP_monic, hP_eval⟩ := hint
  set d := P.natDegree
  have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have h0 : ∑ i ∈ Finset.range (d + 1), (P.coeff i : ℂ) * ((n : ℂ)⁻¹) ^ i = 0 := by
    have h1 : P.eval₂ (Int.castRingHom ℂ) ((n : ℂ)⁻¹) = 0 := by
      simpa [Polynomial.aeval_def] using hP_eval
    rw [Polynomial.eval₂_eq_sum_range] at h1
    simpa [d] using h1
  have hmul : (∑ i ∈ Finset.range (d + 1), (P.coeff i : ℂ) * ((n : ℂ)⁻¹) ^ i) * (n : ℂ) ^ d = 0 := by
    rw [h0, zero_mul]
  rw [Finset.sum_mul] at hmul
  have hterm : ∀ i ∈ Finset.range (d + 1),
      (P.coeff i : ℂ) * ((n : ℂ)⁻¹) ^ i * (n : ℂ) ^ d =
        ((P.coeff i * n ^ (d - i) : ℤ) : ℂ) := by
    intro i hi
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    push_cast
    rw [mul_assoc]
    congr 1
    rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero i hnC), ← pow_add, Nat.sub_add_cancel hid]
  rw [Finset.sum_congr rfl hterm] at hmul
  have hmul' : ((∑ i ∈ Finset.range (d + 1), P.coeff i * n ^ (d - i) : ℤ) : ℂ) = 0 := by
    simpa [Int.cast_sum] using hmul
  have hZ : ∑ i ∈ Finset.range (d + 1), P.coeff i * n ^ (d - i) = 0 := by
    exact_mod_cast hmul'
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
    show P.coeff d = 1 from hP_monic.coeff_natDegree] at hZ
  have hdvd : n ∣ ∑ i ∈ Finset.range d, P.coeff i * n ^ (d - i) := by
    refine Finset.dvd_sum fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    have hpow : n ∣ n ^ (d - i) := dvd_pow_self n (by omega)
    exact dvd_mul_of_dvd_right hpow _
  have hdvd1 : n ∣ 1 := by
    rcases hdvd with ⟨k, hk⟩
    exact ⟨-k, by linarith⟩
  exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1)

noncomputable def zetaC (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))

noncomputable def xiC (p : ℕ) : ℂ := (zetaC p) ^ ((p + 1) / 2)

lemma zetaC_isPrimitiveRoot {p : ℕ} (hp : p.Prime) : IsPrimitiveRoot (zetaC p) p := by
  simpa [zetaC] using Complex.isPrimitiveRoot_exp p hp.ne_zero

lemma xiC_sq {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : (xiC p) ^ 2 = zetaC p := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h2 : (p + 1) / 2 * 2 = p + 1 := by omega
  rw [xiC, ← pow_mul, h2, pow_succ, (zetaC_isPrimitiveRoot hp).pow_eq_one, one_mul]

lemma xiC_isPrimitiveRoot {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : IsPrimitiveRoot (xiC p) p := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hcop : Nat.Coprime ((p + 1) / 2) p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd (by omega) hd
      omega
  exact (zetaC_isPrimitiveRoot hp).pow_of_coprime _ hcop

lemma zetaC_pow_half_succ {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    (zetaC p) ^ ((p - 1) / 2 + 1) = xiC p := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [xiC]
  congr 1
  omega

lemma root_zpow_mod {p : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p) (a : ℤ) :
    ω ^ a = ω ^ (a % (p : ℤ)).toNat := by
  have hp0 : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
  have hmod_nn : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (ne_of_gt hp0)
  have hdiv : a = (p : ℤ) * (a / (p : ℤ)) + a % (p : ℤ) := (Int.mul_ediv_add_emod a (p : ℤ)).symm
  conv_lhs => rw [hdiv, zpow_add₀ (hω.ne_zero hp.ne_zero),
    zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow, one_mul]
  rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn]

lemma isIntegral_root_zpow {p : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p) (a : ℤ) :
    IsIntegral ℤ (ω ^ a) := by
  refine ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_C 1 hp.ne_zero, ?_⟩
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one]
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow, sub_self]

lemma root_zpow_ne_one {p : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) : ω ^ a ≠ 1 := by
  rw [root_zpow_mod hp hω a]
  set r := (a % (p : ℤ)).toNat
  have hnn : 0 ≤ a % (p : ℤ) := Int.emod_nonneg a (by exact_mod_cast hp.ne_zero)
  have hne : a % (p : ℤ) ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
  have hlt : a % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos a (Nat.cast_pos.mpr hp.pos)
  have hr_ne : r ≠ 0 := by omega
  have hr_lt : r < p := by omega
  exact hω.pow_ne_one_of_pos_of_lt hr_ne hr_lt

lemma isIntegral_one_sub_zpow_div {p : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p) (a : ℤ) :
    IsIntegral ℤ ((1 - ω ^ a) / (1 - ω)) := by
  have h1 : 1 - ω ≠ 0 := sub_ne_zero.mpr (hω.ne_one hp.one_lt).symm
  rw [root_zpow_mod hp hω a]
  set r := (a % (p : ℤ)).toNat
  have hgeom : (1 - ω ^ r) / (1 - ω) = ∑ j ∈ Finset.range r, ω ^ j := by
    rw [div_eq_iff h1]
    have hgs := geom_sum_mul ω r
    linear_combination hgs
  rw [hgeom]
  exact IsIntegral.sum _ fun j _ => by
    simpa [zpow_natCast] using isIntegral_root_zpow hp hω (j : ℤ)

lemma isIntegral_div_one_sub_zpow {p : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) : IsIntegral ℤ ((1 - ω) / (1 - ω ^ a)) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha_ne : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ha
  set b : ℕ := ((a : ZMod p)⁻¹).val
  have hab : ((a * (b : ℤ) : ℤ) : ZMod p) = 1 := by
    push_cast
    simp [b, mul_inv_cancel₀ ha_ne]
  have hdvd : (p : ℤ) ∣ (a * (b : ℤ) - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show (a : ZMod p) * (b : ZMod p) = 1 from by simpa using hab, sub_self]
  have hpow : (ω ^ a) ^ b = ω := by
    obtain ⟨k, hk⟩ := hdvd
    have h1 : a * (b : ℤ) = 1 + (p : ℤ) * k := by linarith
    rw [← zpow_natCast, ← zpow_mul, h1, zpow_add₀ (hω.ne_zero hp.ne_zero),
      zpow_one, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow, mul_one]
  have hwa : 1 - ω ^ a ≠ 0 := sub_ne_zero.mpr (root_zpow_ne_one hp hω ha).symm
  have hgeom : (1 - ω) / (1 - ω ^ a) = ∑ j ∈ Finset.range b, (ω ^ a) ^ j := by
    rw [div_eq_iff hwa]
    have hgs := geom_sum_mul (ω ^ a) b
    rw [hpow] at hgs
    linear_combination hgs
  rw [hgeom]
  exact IsIntegral.sum _ fun j _ => (isIntegral_root_zpow hp hω a).pow j

lemma isIntegral_one_add_zpow_inv {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {ω : ℂ}
    (hω : IsPrimitiveRoot ω p) {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) :
    IsIntegral ℤ ((1 + ω ^ a)⁻¹) := by
  have h2a : ¬ ((p : ℤ) ∣ (2 * a)) := by
    intro hd
    have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    rcases hpZ.dvd_or_dvd hd with h2 | ha'
    · have : p ∣ 2 := Int.ofNat_dvd.mp h2
      have := Nat.le_of_dvd (by omega) this
      omega
    · exact ha ha'
  have h1 : 1 - ω ≠ 0 := sub_ne_zero.mpr (hω.ne_one hp.one_lt).symm
  have hwa : 1 - ω ^ a ≠ 0 := sub_ne_zero.mpr (root_zpow_ne_one hp hω ha).symm
  have hw2a : 1 - ω ^ (2 * a) ≠ 0 := sub_ne_zero.mpr (root_zpow_ne_one hp hω h2a).symm
  have hsq : ω ^ (2 * a) = (ω ^ a) ^ 2 := by rw [two_mul, zpow_add₀ (hω.ne_zero hp.ne_zero), sq]
  have hinv : (1 + ω ^ a)⁻¹ = ((1 - ω ^ a) / (1 - ω)) * ((1 - ω) / (1 - ω ^ (2 * a))) := by
    have hfac : (1 + ω ^ a) * (1 - ω ^ a) = 1 - ω ^ (2 * a) := by rw [hsq]; ring
    have h1add : 1 + ω ^ a ≠ 0 := fun h => hw2a (by rw [← hfac, h, zero_mul])
    field_simp [h1, hwa, hw2a, h1add]
    linear_combination hfac.symm
  rw [hinv]
  exact (isIntegral_one_sub_zpow_div hp hω a).mul (isIntegral_div_one_sub_zpow hp hω h2a)

lemma isIntegral_div_sub_zpow {p : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p)
    {a b : ℤ} (hab : ¬ ((p : ℤ) ∣ (a - b))) : IsIntegral ℤ ((1 - ω) / (ω ^ a - ω ^ b)) := by
  have hω0 : ω ≠ 0 := hω.ne_zero hp.ne_zero
  have hdiff : ω ^ a - ω ^ b = -(ω ^ b) * (1 - ω ^ (a - b)) := by
    rw [zpow_sub₀ hω0]
    field_simp [zpow_ne_zero b hω0]
    ring
  have hrew : (1 - ω) / (ω ^ a - ω ^ b) = -(ω ^ (-b)) * ((1 - ω) / (1 - ω ^ (a - b))) := by
    rw [hdiff, zpow_neg]
    have h1 : 1 - ω ^ (a - b) ≠ 0 := sub_ne_zero.mpr (root_zpow_ne_one hp hω hab).symm
    have h2 : ω ^ b ≠ 0 := zpow_ne_zero b hω0
    field_simp [h1, h2]
  rw [hrew]
  exact (isIntegral_root_zpow hp hω (-b)).neg.mul (isIntegral_div_one_sub_zpow hp hω hab)

lemma prod_one_sub_root_eq_p {p : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p) :
    ∏ k ∈ Finset.Icc 1 (p - 1), (1 - ω ^ k) = (p : ℂ) := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  have hω' : IsPrimitiveRoot ω (p - 1 + 1) := by rwa [hp1]
  have hprod := hω'.prod_one_sub_pow_eq_order
  have hcast : ((p - 1 : ℕ) : ℂ) + 1 = (p : ℂ) := by exact_mod_cast hp1
  rw [hcast] at hprod
  rw [← hprod]
  refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
  · intro r hr; simp only [Finset.mem_range] at hr
    exact ⟨r + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
  · intro k hk; simp only [Finset.mem_Icc] at hk
    congr 2; omega

lemma isIntegral_p_div_one_sub_pow {p : ℕ} (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p) :
    IsIntegral ℤ ((p : ℂ) / (1 - ω) ^ (p - 1)) := by
  rw [← prod_one_sub_root_eq_p hp hω]
  have hcard : (Finset.Icc 1 (p - 1)).card = p - 1 := by simp [Nat.card_Icc]
  have hdiv : (∏ k ∈ Finset.Icc 1 (p - 1), (1 - ω ^ k)) / (1 - ω) ^ (p - 1) =
      ∏ k ∈ Finset.Icc 1 (p - 1), ((1 - ω ^ (k : ℤ)) / (1 - ω)) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, hcard]
    simp_rw [zpow_natCast]
  rw [hdiv]
  exact IsIntegral.prod _ fun k _ => isIntegral_one_sub_zpow_div hp hω (k : ℤ)

/-! #### Quadratic Gauss sum `tauC` -/

lemma sum_legendreSym_Icc_eq_zero (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    ∑ t ∈ Finset.Icc 1 (p - 1), legendreSym p (t : ℤ) = 0 := by
  have hp : p.Prime := Fact.out
  have hne1 : quadraticChar (ZMod p) ≠ 1 := by
    intro h1
    have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
    have ha0 : a ≠ 0 := fun h => ha (by rw [h]; exact ⟨0, by simp⟩)
    have hq : quadraticChar (ZMod p) a = -1 := by
      have ha_eq : ((a.val : ℤ) : ZMod p) = a := by simp
      have hleg : legendreSym p (a.val : ℤ) = -1 := by
        rw [legendreSym.eq_neg_one_iff, ha_eq]; exact ha
      simpa [legendreSym, ha_eq] using hleg
    have hone : quadraticChar (ZMod p) a = 1 := by
      rw [h1, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)]
    omega
  have h1 : ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 :=
    MulChar.sum_eq_zero_of_ne_one hne1
  have hbij : ∑ x : ZMod p, quadraticChar (ZMod p) x =
      quadraticChar (ZMod p) 0 + ∑ t ∈ Finset.Icc 1 (p - 1), legendreSym p (t : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    congr 1
    refine Finset.sum_bij (fun x _ => x.val) ?_ ?_ ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      have hv0 : 0 < x.val := Nat.pos_of_ne_zero fun h => hx0 (by rw [← ZMod.natCast_zmod_val x, h]; simp)
      simp only [Finset.mem_Icc]; have := x.val_lt; omega
    · intro a _ b _ hab
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, hab]
    · intro t ht
      simp only [Finset.mem_Icc] at ht
      refine ⟨(t : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ZMod.val_natCast_of_lt (by omega)⟩
      rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    · intro x _
      simp only [legendreSym, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hbij, MulChar.map_zero, zero_add] at h1
  exact h1

noncomputable def tauC (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ t ∈ Finset.Icc 1 (p - 1), (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ t

def Qset (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (Finset.Icc 1 (p - 1)).filter fun t : ℕ => legendreSym p (t : ℤ) = 1

lemma card_Qset (p : ℕ) [Fact p.Prime] (h3 : 3 < p) : (Qset p).card = (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hsum0 : ∑ t ∈ Finset.Icc 1 (p - 1), legendreSym p (t : ℤ) = 0 :=
    sum_legendreSym_Icc_eq_zero p h3
  let Nset := (Finset.Icc 1 (p - 1)).filter fun t : ℕ => legendreSym p (t : ℤ) = -1
  have hdisj : Disjoint (Qset p) Nset := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Qset, Nset, Finset.mem_filter] at h1 h2; omega
  have hunion : Finset.Icc 1 (p - 1) = Qset p ∪ Nset := by
    ext k
    simp only [Qset, Nset, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      simp only [Finset.mem_Icc] at hk
      have hk_ne : ((k : ℤ) : ZMod p) ≠ 0 := by
        have hk0 : (k : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        exact_mod_cast hk0
      rcases legendreSym.eq_one_or_neg_one p hk_ne with h1 | hm1
      · exact Or.inl ⟨by simp [Finset.mem_Icc, hk], h1⟩
      · exact Or.inr ⟨by simp [Finset.mem_Icc, hk], hm1⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hcard : p - 1 = (Qset p).card + Nset.card := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc, show p - 1 + 1 - 1 = p - 1 by omega] at this
    exact this
  have hsum : ∑ t ∈ Finset.Icc 1 (p - 1), legendreSym p (t : ℤ) = ((Qset p).card : ℤ) - (Nset.card : ℤ) := by
    rw [hunion, Finset.sum_union hdisj]
    have h1 : ∑ k ∈ Qset p, legendreSym p (k : ℤ) = ((Qset p).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun k (hk : k ∈ Qset p) => (Finset.mem_filter.mp hk).2),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ∑ k ∈ Nset, legendreSym p (k : ℤ) = -(Nset.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun k (hk : k ∈ Nset) => (Finset.mem_filter.mp hk).2),
        Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1, h2]; ring
  omega

lemma gaussSum_mul_shift (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (a : ℤ) :
    ∑ t ∈ Finset.Icc 1 (p - 1), (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ (a * (t : ℤ)) =
      (legendreSym p a : ℂ) * tauC p := by
  have hp : p.Prime := Fact.out
  have hζ := zetaC_isPrimitiveRoot hp
  by_cases ha : (p : ℤ) ∣ a
  · have hleg0 : legendreSym p a = 0 := by
      rw [legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ha
    rw [hleg0, Int.cast_zero, zero_mul]
    have hpow1 : ∀ t ∈ Finset.Icc 1 (p - 1), (zetaC p) ^ (a * (t : ℤ)) = 1 := by
      intro t _
      rcases ha with ⟨k, rfl⟩
      rw [mul_assoc, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [Finset.sum_congr rfl fun t ht => by rw [hpow1 t ht, mul_one], ← Int.cast_sum,
      sum_legendreSym_Icc_eq_zero p h3, Int.cast_zero]
  · have ha_ne : (a : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ha
    have hlega_sq : (legendreSym p a : ℂ) * (legendreSym p a : ℂ) = 1 := by
      rcases legendreSym.eq_one_or_neg_one p ha_ne with h | h <;> simp [h]
    rw [tauC, Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => ((a : ZMod p) * (t : ZMod p)).val) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_Icc] at ht ⊢
      have ht_ne : (t : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      have hmul_ne : (a : ZMod p) * (t : ZMod p) ≠ 0 := mul_ne_zero ha_ne ht_ne
      have hv0 : 0 < ((a : ZMod p) * (t : ZMod p)).val :=
        Nat.pos_of_ne_zero fun h => hmul_ne (by rw [← ZMod.natCast_zmod_val ((a : ZMod p) * (t : ZMod p)), h]; simp)
      have hvlt := ((a : ZMod p) * (t : ZMod p)).val_lt
      omega
    · intro t₁ ht₁ t₂ ht₂ hEq
      simp only [Finset.mem_Icc] at ht₁ ht₂
      have hEqZ : (a : ZMod p) * (t₁ : ZMod p) = (a : ZMod p) * (t₂ : ZMod p) := by
        rw [← ZMod.natCast_zmod_val ((a : ZMod p) * (t₁ : ZMod p)),
          ← ZMod.natCast_zmod_val ((a : ZMod p) * (t₂ : ZMod p)), hEq]
      have htZ : (t₁ : ZMod p) = (t₂ : ZMod p) := mul_left_cancel₀ ha_ne hEqZ
      have := congrArg ZMod.val htZ
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
      exact this
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      set t := ((a : ZMod p)⁻¹ * (u : ZMod p)).val
      have hu_ne : (u : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      have hmul_ne : (a : ZMod p)⁻¹ * (u : ZMod p) ≠ 0 := mul_ne_zero (inv_ne_zero ha_ne) hu_ne
      have ht0 : 0 < t := Nat.pos_of_ne_zero fun h => hmul_ne (by
        have hz : ((a : ZMod p)⁻¹ * (u : ZMod p)).val = 0 := h
        rw [← ZMod.natCast_zmod_val ((a : ZMod p)⁻¹ * (u : ZMod p)), hz]; simp)
      have htlt : t < p := ((a : ZMod p)⁻¹ * (u : ZMod p)).val_lt
      refine ⟨t, by simp only [Finset.mem_Icc]; omega, ?_⟩
      have hcast : (t : ZMod p) = (a : ZMod p)⁻¹ * (u : ZMod p) := ZMod.natCast_zmod_val _
      rw [hcast, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul, ZMod.val_natCast_of_lt (by omega)]
    · intro t ht
      set u := ((a : ZMod p) * (t : ZMod p)).val
      have hu_eq : (u : ZMod p) = (a : ZMod p) * (t : ZMod p) := ZMod.natCast_zmod_val _
      have hdvd : (p : ℤ) ∣ (a * (t : ℤ) - (u : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hu_eq, sub_self]
      have hpow_eq : (zetaC p) ^ (a * (t : ℤ)) = (zetaC p) ^ u := by
        obtain ⟨k, hk⟩ := hdvd
        have h1 : a * (t : ℤ) = (u : ℤ) + (p : ℤ) * k := by linarith
        rw [h1, zpow_add₀ (hζ.ne_zero hp.ne_zero), zpow_natCast, zpow_mul, zpow_natCast,
          hζ.pow_eq_one, one_zpow, mul_one]
      have hleg_eq : legendreSym p (u : ℤ) = legendreSym p a * legendreSym p (t : ℤ) := by
        rw [← legendreSym.mul]
        simp only [legendreSym]
        congr 1
        push_cast
        exact hu_eq
      rw [hpow_eq, hleg_eq, Int.cast_mul]
      calc (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ u
          = ((legendreSym p a : ℂ) * (legendreSym p a : ℂ)) * (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ u := by
              rw [hlega_sq, one_mul]
        _ = (legendreSym p a : ℂ) * ((legendreSym p a : ℂ) * (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ u) := by
              ring

lemma geom_sum_root_Icc (p : ℕ) (hp : p.Prime) {ω : ℂ} (hω : IsPrimitiveRoot ω p) (a : ℤ) :
    ∑ t ∈ Finset.Icc 1 (p - 1), ω ^ (a * (t : ℤ)) =
      if (p : ℤ) ∣ a then (p : ℂ) - 1 else -1 := by
  by_cases ha : (p : ℤ) ∣ a
  · rw [if_pos ha]
    have hterm : ∀ t ∈ Finset.Icc 1 (p - 1), ω ^ (a * (t : ℤ)) = 1 := by
      intro t _
      rcases ha with ⟨k, rfl⟩
      rw [mul_assoc, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc,
      show p - 1 + 1 - 1 = p - 1 by omega, nsmul_eq_mul, mul_one, Nat.cast_sub hp.pos, Nat.cast_one]
  · rw [if_neg ha]
    have hwa : ω ^ a ≠ 1 := root_zpow_ne_one hp hω ha
    have hfull : ∑ t ∈ Finset.range p, (ω ^ a) ^ t = 0 := by
      have h1 := geom_sum_mul (ω ^ a) p
      have h2 : (ω ^ a) ^ p = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hω.pow_eq_one, one_zpow]
      rw [h2, sub_self] at h1
      exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hwa)
    have hsplit : ∑ t ∈ Finset.range p, (ω ^ a) ^ t =
        1 + ∑ t ∈ Finset.Icc 1 (p - 1), ω ^ (a * (t : ℤ)) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
      conv_lhs => rw [hp1, Finset.sum_range_succ']
      rw [pow_zero, add_comm]
      congr 1
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega
      · intro x _ y _ hxy; omega
      · intro t ht; simp only [Finset.mem_Icc] at ht
        exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rw [← zpow_natCast, ← zpow_mul]
    linear_combination hfull - hsplit

lemma gaussSum_sq (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    (tauC p) ^ 2 = (-1 : ℂ) ^ ((p - 1) / 2) * (p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hζ := zetaC_isPrimitiveRoot hp
  have hneg1 : (legendreSym p (-1) : ℂ) = (-1 : ℂ) ^ ((p - 1) / 2) := by
    rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))),
      nat_half_eq hp h3]
    push_cast
    rfl
  -- Compute tauC p * tauC p using gaussSum_mul_shift
  have h1 : (tauC p) ^ 2 = ∑ a ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (a : ℤ) : ℂ) * (zetaC p) ^ a * tauC p := by
    rw [sq, tauC, Finset.sum_mul]
  have h2 : ∀ a ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (a : ℤ) : ℂ) * (zetaC p) ^ a * tauC p =
      (zetaC p) ^ a * ∑ t ∈ Finset.Icc 1 (p - 1), (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ ((a : ℤ) * (t : ℤ)) := by
    intro a _
    rw [gaussSum_mul_shift p h3 (a : ℤ)]
    ring
  rw [h1, Finset.sum_congr rfl h2]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ t ∈ Finset.Icc 1 (p - 1),
      ∑ a ∈ Finset.Icc 1 (p - 1), (zetaC p) ^ a * ((legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ ((a : ℤ) * (t : ℤ))) =
      (legendreSym p (t : ℤ) : ℂ) * (if (p : ℤ) ∣ ((t : ℤ) + 1) then (p : ℂ) - 1 else -1) := by
    intro t _
    rw [← geom_sum_root_Icc p hp hζ ((t : ℤ) + 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hpow : (zetaC p) ^ a * (zetaC p) ^ ((a : ℤ) * (t : ℤ)) = (zetaC p) ^ (((t : ℤ) + 1) * (a : ℤ)) := by
      rw [← zpow_natCast, ← zpow_add₀ (hζ.ne_zero hp.ne_zero)]
      congr 1; ring
    calc (zetaC p) ^ a * ((legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ ((a : ℤ) * (t : ℤ)))
        = (legendreSym p (t : ℤ) : ℂ) * ((zetaC p) ^ a * (zetaC p) ^ ((a : ℤ) * (t : ℤ))) := by ring
      _ = (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ (((t : ℤ) + 1) * (a : ℤ)) := by rw [hpow]
  rw [Finset.sum_congr rfl hinner]
  have hdvd_iff : ∀ t ∈ Finset.Icc 1 (p - 1), ((p : ℤ) ∣ ((t : ℤ) + 1)) ↔ t = p - 1 := by
    intro t ht
    simp only [Finset.mem_Icc] at ht
    constructor
    · rintro ⟨k, hk⟩
      have ht_le : (t : ℤ) + 1 ≤ (p : ℤ) := by omega
      have ht_pos : (0 : ℤ) < (t : ℤ) + 1 := by omega
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have hk1 : k ≤ 1 := by nlinarith
      have hk0 : 1 ≤ k := by nlinarith
      have hkeq : k = 1 := by omega
      subst hkeq
      omega
    · rintro rfl; exact ⟨1, by omega⟩
  have hterm2 : ∀ t ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (t : ℤ) : ℂ) * (if (p : ℤ) ∣ ((t : ℤ) + 1) then (p : ℂ) - 1 else -1) =
      (if t = p - 1 then (legendreSym p ((p - 1 : ℕ) : ℤ) : ℂ) * (p : ℂ) else 0) -
        (legendreSym p (t : ℤ) : ℂ) := by
    intro t ht
    rw [if_congr (hdvd_iff t ht) rfl rfl]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl hterm2, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  have hmem : p - 1 ∈ Finset.Icc 1 (p - 1) := by simp only [Finset.mem_Icc]; omega
  rw [if_pos hmem]
  have hsum0 : ∑ t ∈ Finset.Icc 1 (p - 1), (legendreSym p (t : ℤ) : ℂ) = 0 := by
    rw [← Int.cast_sum, sum_legendreSym_Icc_eq_zero p h3, Int.cast_zero]
  rw [hsum0, sub_zero]
  have hleg_pm1 : legendreSym p ((p - 1 : ℕ) : ℤ) = legendreSym p (-1) := by
    simp only [legendreSym]
    congr 1
    rw [Int.cast_natCast, Nat.cast_sub hp.pos, ZMod.natCast_self, Nat.cast_one, zero_sub]
    simp
  rw [hleg_pm1, hneg1]

lemma tauC_mul_legendreSym (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (a : ℤ) :
    tauC p * (legendreSym p a : ℂ) =
      1 + 2 * ∑ t ∈ Qset p, (zetaC p) ^ (a * (t : ℤ)) -
        (if (p : ℤ) ∣ a then (p : ℂ) else 0) := by
  have hp : p.Prime := Fact.out
  have hζ := zetaC_isPrimitiveRoot hp
  let Nset := (Finset.Icc 1 (p - 1)).filter fun t : ℕ => legendreSym p (t : ℤ) = -1
  have hdisj : Disjoint (Qset p) Nset := by
    rw [Finset.disjoint_left]; intro k h1 h2
    simp only [Qset, Nset, Finset.mem_filter] at h1 h2; omega
  have hunion : Finset.Icc 1 (p - 1) = Qset p ∪ Nset := by
    ext k
    simp only [Qset, Nset, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      simp only [Finset.mem_Icc] at hk
      have hk_ne : ((k : ℤ) : ZMod p) ≠ 0 := by
        have hk0 : (k : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        exact_mod_cast hk0
      rcases legendreSym.eq_one_or_neg_one p hk_ne with h1 | hm1
      · exact Or.inl ⟨by simp [Finset.mem_Icc, hk], h1⟩
      · exact Or.inr ⟨by simp [Finset.mem_Icc, hk], hm1⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hdiff : tauC p * (legendreSym p a : ℂ) =
      (∑ t ∈ Qset p, (zetaC p) ^ (a * (t : ℤ))) - ∑ t ∈ Nset, (zetaC p) ^ (a * (t : ℤ)) := by
    rw [mul_comm, ← gaussSum_mul_shift p h3 a, hunion, Finset.sum_union hdisj]
    have hQ : ∑ t ∈ Qset p, (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ (a * (t : ℤ)) =
        ∑ t ∈ Qset p, (zetaC p) ^ (a * (t : ℤ)) :=
      Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]; simp
    have hN : ∑ t ∈ Nset, (legendreSym p (t : ℤ) : ℂ) * (zetaC p) ^ (a * (t : ℤ)) =
        - ∑ t ∈ Nset, (zetaC p) ^ (a * (t : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]; simp
    rw [hQ, hN, sub_eq_add_neg]
  have hadd : (∑ t ∈ Qset p, (zetaC p) ^ (a * (t : ℤ))) + ∑ t ∈ Nset, (zetaC p) ^ (a * (t : ℤ)) =
      if (p : ℤ) ∣ a then (p : ℂ) - 1 else -1 := by
    rw [← Finset.sum_union hdisj, ← hunion]
    exact geom_sum_root_Icc p hp hζ a
  rw [hdiff]
  split_ifs at hadd ⊢ <;> linear_combination -hadd

/-! #### Cauchy determinant formula -/

lemma det_cauchy_one_add : ∀ (n : ℕ) (u v : Fin n → ℂ),
    (∀ i j, 1 + u i * v j ≠ 0) →
    (Matrix.of fun i j => (1 + u i * v j)⁻¹).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u i - u j) * (v j - v i)) /
        ∏ i : Fin n, ∏ j : Fin n, (1 + u i * v j)
  | 0, u, v, _ => by simp
  | n + 1, u, v, hne => by
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i j => (1 + u i * v j)⁻¹
    let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i k =>
        if i = k then 1
        else if k = 0 then -(1 + u 0 * v 0) / (1 + u i * v 0)
        else 0
    have hE_tri : E.IsLowerTriangular := by
      intro i k hik
      have hne_ik : i ≠ k := ne_of_lt hik
      have hk0 : k ≠ 0 := by
        intro h; subst h; exact absurd hik (Fin.not_lt_zero _)
      simp [E, hne_ik, hk0]
    have hE_det : E.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular E hE_tri]
      simp [E]
    have hEC : (E * C).det = C.det := by rw [Matrix.det_mul, hE_det, one_mul]
    rw [← hEC]
    -- Expand E * C along column 0
    have hcol0 : ∀ i : Fin n, (E * C) i.succ 0 = 0 := by
      intro i
      simp only [Matrix.mul_apply, E, C, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      have hrest : ∑ x : Fin n,
          (if i.succ = x.succ then (1 : ℂ) else if x.succ = 0 then -(1 + u 0 * v 0) / (1 + u i.succ * v 0) else 0) *
            (1 + u x.succ * v 0)⁻¹ = (1 + u i.succ * v 0)⁻¹ := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi
          have h1 : i.succ ≠ x.succ := fun h => hxi (Fin.succ_injective _ h.symm)
          simp [h1, Fin.succ_ne_zero]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      rw [hrest]
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      have h00 : 1 + u 0 * v 0 ≠ 0 := hne 0 0
      have hi0 : 1 + u i.succ * v 0 ≠ 0 := hne i.succ 0
      field_simp [h00, hi0]
      ring
    have hEC00 : (E * C) 0 0 = (1 + u 0 * v 0)⁻¹ := by
      simp only [Matrix.mul_apply, E, C, Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      simp [Fin.succ_ne_zero, eq_comm]
    have hdet_exp : (E * C).det = (1 + u 0 * v 0)⁻¹ * ((E * C).submatrix Fin.succ Fin.succ).det := by
      rw [Matrix.det_succ_column_zero]
      rw [Fin.sum_univ_succ]
      have hrest : ∑ i : Fin n, (-1 : ℂ) ^ (i.succ : ℕ) * (E * C) i.succ 0 *
          ((E * C).submatrix i.succ.succAbove Fin.succ).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hcol0 i, mul_zero, zero_mul]
      rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, hEC00]
      rfl
    rw [hdet_exp]
    -- Compute the n x n submatrix (E * C).submatrix Fin.succ Fin.succ
    let u' : Fin n → ℂ := fun i => u i.succ
    let v' : Fin n → ℂ := fun j => v j.succ
    let C' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => (1 + u' i * v' j)⁻¹
    let r : Fin n → ℂ := fun i => (u 0 - u' i) / (1 + u' i * v 0)
    let c : Fin n → ℂ := fun j => (v' j - v 0) / (1 + u 0 * v' j)
    have hsub : (E * C).submatrix Fin.succ Fin.succ =
        Matrix.diagonal r * C' * Matrix.diagonal c := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [E, C, C', r, c, u', v', Matrix.of_apply]
      rw [Fin.sum_univ_succ]
      have hrest : ∑ x : Fin n,
          (if i.succ = x.succ then (1 : ℂ) else if x.succ = 0 then -(1 + u 0 * v 0) / (1 + u i.succ * v 0) else 0) *
            (1 + u x.succ * v j.succ)⁻¹ = (1 + u i.succ * v j.succ)⁻¹ := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro x _ hxi
          have h1 : i.succ ≠ x.succ := fun h => hxi (Fin.succ_injective _ h.symm)
          simp [h1, Fin.succ_ne_zero]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      rw [hrest]
      simp only [Fin.succ_ne_zero, ↓reduceIte]
      have h1 : 1 + u i.succ * v 0 ≠ 0 := hne i.succ 0
      have h1' : 1 + v 0 * u i.succ ≠ 0 := by rwa [mul_comm]
      have h2 : 1 + u 0 * v j.succ ≠ 0 := hne 0 j.succ
      have h3 : 1 + u i.succ * v j.succ ≠ 0 := hne i.succ j.succ
      field_simp [h1, h1', h2, h3]
      ring
    rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    rw [det_cauchy_one_add n u' v' (fun i j => hne i.succ j.succ)]
    -- Assemble products for Fin (n + 1)
    have hnum : (∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i, (u i - u j) * (v j - v i)) =
        (∏ i : Fin n, (u 0 - u' i)) * (∏ j : Fin n, (v' j - v 0)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (u' i - u' j) * (v' j - v' i)) := by
      rw [Fin.prod_univ_succ]
      have hIoi0 : ∏ j ∈ Finset.Ioi (0 : Fin (n + 1)), (u 0 - u j) * (v j - v 0) =
          (∏ i : Fin n, (u 0 - u' i)) * (∏ j : Fin n, (v' j - v 0)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_bij (fun j _ => j.pred (ne_of_gt (Finset.mem_Ioi.mp ‹_›))) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro a ha b hb hab
          have ha' : a ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp ha)
          have hb' : b ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp hb)
          rw [← Fin.succ_pred a ha', ← Fin.succ_pred b hb', hab]
        · intro i _
          exact ⟨i.succ, Finset.mem_Ioi.mpr (Fin.succ_pos i), Fin.pred_succ i⟩
        · intro j hj
          have hj' : j ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp hj)
          simp [u', v', Fin.succ_pred j hj']
      have hIoip : ∀ i : Fin n,
          ∏ j ∈ Finset.Ioi i.succ, (u i.succ - u j) * (v j - v i.succ) =
          ∏ j ∈ Finset.Ioi i, (u' i - u' j) * (v' j - v' i) := by
        intro i
        refine (Finset.prod_bij (fun j _ => j.succ) ?_ ?_ ?_ ?_).symm
        · intro j hj; exact Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hj))
        · intro a _ b _ hab; exact Fin.succ_injective _ hab
        · intro j hj
          have hjlt : i.succ < j := Finset.mem_Ioi.mp hj
          have hj0 : j ≠ 0 := by intro h; subst h; exact absurd hjlt (Fin.not_lt_zero _)
          refine ⟨j.pred hj0, Finset.mem_Ioi.mpr ?_, Fin.succ_pred j hj0⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hj0]; exact hjlt
        · intro j _; rfl
      rw [hIoi0, Finset.prod_congr rfl fun i _ => hIoip i]
    have hden : (∏ i : Fin (n + 1), ∏ j : Fin (n + 1), (1 + u i * v j)) =
        (1 + u 0 * v 0) * (∏ j : Fin n, (1 + u 0 * v' j)) *
        (∏ i : Fin n, (1 + u' i * v 0)) *
        (∏ i : Fin n, ∏ j : Fin n, (1 + u' i * v' j)) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      simp_rw [Fin.prod_univ_succ]
      rw [Finset.prod_mul_distrib]
      ring
    rw [hnum, hden]
    simp only [r, c, Finset.prod_div_distrib]
    have hd1 : 1 + u 0 * v 0 ≠ 0 := hne 0 0
    have hd2 : (∏ i : Fin n, (1 + u' i * v 0)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => hne i.succ 0
    have hd3 : (∏ j : Fin n, (1 + u 0 * v' j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hne 0 j.succ
    have hd4 : (∏ i : Fin n, ∏ j : Fin n, (1 + u' i * v' j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => hne i.succ j.succ
    field_simp [hd1, hd2, hd3, hd4]

/-! #### Matrix helpers and unit bounds for `M p` and `Mplus p` -/

lemma not_dvd_two_mul {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) :
    ¬ ((p : ℤ) ∣ (2 * a)) := by
  intro hd
  have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rcases hpZ.dvd_or_dvd hd with h2 | ha'
  · have hnat : p ∣ 2 := Int.ofNat_dvd.mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hnat
    omega
  · exact ha ha'

lemma det_sub_col_zero {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (hrow0 : ∀ j, A 0 j = 1) :
    A.det = (Matrix.of fun i j : Fin n => A i.succ j.succ - A i.succ 0).det := by
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun k j => if k = j then 1 else if k = 0 then -1 else 0
  have hU_tri : U.IsUpperTriangular := by
    intro k j hjk
    have hne : k ≠ j := ne_of_gt hjk
    have hk0 : k ≠ 0 := by intro h; subst h; exact absurd hjk (Fin.not_lt_zero _)
    simp [U, hne, hk0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [U]
  have hAU : (A * U).det = A.det := by rw [Matrix.det_mul, hU_det, mul_one]
  rw [← hAU, Matrix.det_succ_row_zero]
  have hrow0_AU : ∀ j : Fin (n + 1), (A * U) 0 j = if j = 0 then 1 else 0 := by
    intro j
    simp only [Matrix.mul_apply, U, Matrix.of_apply, hrow0, one_mul]
    rw [Fin.sum_univ_succ]
    by_cases hj : j = 0
    · subst hj
      simp [Fin.succ_ne_zero]
    · simp only [hj, ↓reduceIte]
      have hj' : ∃ j' : Fin n, j = j'.succ := ⟨j.pred hj, (Fin.succ_pred j hj).symm⟩
      rcases hj' with ⟨j', rfl⟩
      have h0ne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [h0ne, ↓reduceIte]
      rw [Finset.sum_eq_single j']
      · simp
      · intro k _ hk
        have : k.succ ≠ j'.succ := fun h => hk (Fin.succ_injective _ h)
        simp [this, Fin.succ_ne_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, hrow0_AU, ↓reduceIte]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, U, Matrix.of_apply, Fin.succAbove_zero]
    rw [Fin.sum_univ_succ]
    have h0ne : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp only [h0ne, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro k _ hk
      have : k.succ ≠ j.succ := fun h => hk (Fin.succ_injective _ h)
      simp [this, Fin.succ_ne_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    rw [hrow0_AU j, if_neg hj, mul_zero, zero_mul]
  · intro h0; exact absurd (Finset.mem_univ _) h0

lemma det_mul_comm_sub_scalar {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (hc : c ≠ 0) :
    (A * B - c • (1 : Matrix (Fin n) (Fin n) ℂ)).det =
      (B * A - c • (1 : Matrix (Fin n) (Fin n) ℂ)).det := by
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc
  have h1 : A * B - c • (1 : Matrix (Fin n) (Fin n) ℂ) =
      (-c) • (1 + ((-c)⁻¹ • A) * B) := by
    rw [smul_add, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hnc, one_smul, neg_smul]
    abel
  have h2 : B * A - c • (1 : Matrix (Fin n) (Fin n) ℂ) =
      (-c) • (1 + B * ((-c)⁻¹ • A)) := by
    rw [smul_add, mul_smul_comm, smul_smul, mul_inv_cancel₀ hnc, one_smul, neg_smul]
    abel
  rw [h1, h2, Matrix.det_smul, Matrix.det_smul, Matrix.det_one_add_mul_comm]

lemma geom_sum_zetaC_half {p : ℕ} (hp : p.Prime) (h3 : 3 < p) {a : ℤ} (ha : ¬ ((p : ℤ) ∣ a)) :
    ∑ j ∈ Finset.range ((p - 1) / 2 + 1), (zetaC p) ^ (a * (j : ℤ)) = (1 + (xiC p) ^ a)⁻¹ := by
  have hζ := zetaC_isPrimitiveRoot hp
  have hξ := xiC_isPrimitiveRoot hp h3
  have hξ_ne : (xiC p) ^ a ≠ 1 := root_zpow_ne_one hp hξ ha
  have hζ_eq : (zetaC p) ^ a = ((xiC p) ^ a) ^ 2 := by
    rw [← xiC_sq hp h3, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have h1add_ne : 1 + (xiC p) ^ a ≠ 0 := by
    have h2a := not_dvd_two_mul hp h3 ha
    have hsq_ne : (xiC p) ^ (2 * a) ≠ 1 := root_zpow_ne_one hp hξ h2a
    intro h0
    have hneg : (xiC p) ^ a = -1 := by linear_combination h0
    have : (xiC p) ^ (2 * a) = 1 := by
      rw [two_mul, zpow_add₀ (hξ.ne_zero hp.ne_zero), hneg]; norm_num
    exact hsq_ne this
  have hterm : ∀ j ∈ Finset.range ((p - 1) / 2 + 1),
      (zetaC p) ^ (a * (j : ℤ)) = ((zetaC p) ^ a) ^ j := by
    intro j _; rw [zpow_mul, zpow_natCast]
  rw [Finset.sum_congr rfl hterm]
  have hgs := geom_sum_mul ((zetaC p) ^ a) ((p - 1) / 2 + 1)
  have hpow : ((zetaC p) ^ a) ^ ((p - 1) / 2 + 1) = (xiC p) ^ a := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zetaC_pow_half_succ hp h3]
  have hgs2 : (∑ j ∈ Finset.range ((p - 1) / 2 + 1), ((zetaC p) ^ a) ^ j) *
      (((xiC p) ^ a - 1) * (1 + (xiC p) ^ a)) = (xiC p) ^ a - 1 := by
    have hfac : (zetaC p) ^ a - 1 = ((xiC p) ^ a - 1) * (1 + (xiC p) ^ a) := by rw [hζ_eq]; ring
    rw [← hfac, hgs, hpow]
  have hsub_ne : (xiC p) ^ a - 1 ≠ 0 := sub_ne_zero.mpr hξ_ne
  apply mul_right_cancel₀ (mul_ne_zero hsub_ne h1add_ne)
  rw [hgs2, inv_mul_eq_div, mul_div_cancel_right₀ _ h1add_ne]

lemma card_Ioi_double_sum (m : ℕ) (hm : 0 < m) :
    2 * (∑ r : Fin m, (Finset.Ioi r).card) = m * (m - 1) := by
  have hIoi : ∀ r : Fin m, (Finset.Ioi r).card = m - 1 - r.val := fun r => Fin.card_Ioi r
  simp_rw [hIoi]
  rw [Fin.sum_univ_eq_sum_range (fun r => m - 1 - r) m]
  obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [ht, Nat.add_sub_cancel]
  have hrev : ∑ r ∈ Finset.range (t + 1), (t - r) = ∑ r ∈ Finset.range t, (r + 1) := by
    rw [Finset.sum_range_succ, Nat.sub_self, add_zero]
    refine Finset.sum_bij (fun r _ => t - 1 - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
    · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
    · intro b hb; simp only [Finset.mem_range] at hb
      exact ⟨t - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r hr; simp only [Finset.mem_range] at hr; omega
  rw [hrev, sum_range_succ_eq t]
  obtain ⟨c, hc⟩ := (Nat.even_mul_succ_self t).two_dvd
  rw [hc, Nat.mul_div_cancel_left _ (by omega)]
  nlinarith

lemma det_M_ne_zero (p : ℕ) [Fact p.Prime] (h3 : 3 < p) : (M p).det ≠ 0 := by
  intro h0
  have hcast : ((M p).det : ZMod p) = 0 := by rw [h0]; simp
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h1 | h3'
  · rw [det_M_zmod_mod4_eq_1 p h3 h1] at hcast
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hcast
  · rw [det_M_zmod_mod4_eq_3 p h3 h3'] at hcast
    exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hcast

lemma det_M_eq_pm_one (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    (M p).det = 1 ∨ (M p).det = -1 := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  have hm_pos : 0 < m := by omega
  have hp2m : p - 1 = 2 * m := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have hζ := zetaC_isPrimitiveRoot hp
  have hξ := xiC_isPrimitiveRoot hp h3
  have hξ0 : xiC p ≠ 0 := hξ.ne_zero hp.ne_zero
  let eQ : Fin m ≃ Qset p := (Fintype.equivFinOfCardEq (by simp [card_Qset p h3, m])).symm
  let q : Fin m → ℕ := fun r => (eQ r).val
  have hq_mem : ∀ r : Fin m, q r ∈ Qset p := fun r => (eQ r).property
  have hq_bounds : ∀ r : Fin m, 1 ≤ q r ∧ q r ≤ p - 1 := fun r =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp (hq_mem r)).1
  have hq_inj : Function.Injective q := fun a b hab => eQ.injective (Subtype.ext hab)
  have hq_not_dvd : ∀ r : Fin m, ¬ ((p : ℤ) ∣ (q r : ℤ)) := by
    intro r hd
    have := Nat.le_of_dvd (by have := hq_bounds r; omega) (Int.ofNat_dvd.mp hd)
    have := hq_bounds r; omega
  have hq_diff_not_dvd : ∀ {r s : Fin m}, r ≠ s → ¬ ((p : ℤ) ∣ ((q s : ℤ) - (q r : ℤ))) := by
    intro r s hrs hd
    have hne : q s ≠ q r := fun h => hrs (hq_inj h.symm)
    have hr := hq_bounds r; have hs := hq_bounds s
    rcases hd with ⟨k, hk⟩
    have hk0 : k ≠ 0 := fun h => hne (by rw [h, mul_zero] at hk; omega)
    have h1 : (q s : ℤ) - (q r : ℤ) < (p : ℤ) := by omega
    have h2 : -(p : ℤ) < (q s : ℤ) - (q r : ℤ) := by omega
    have : k = 0 := by nlinarith
    exact hk0 this
  have hsumQ : ∀ f : ℕ → ℂ, ∑ t ∈ Qset p, f t = ∑ r : Fin m, f (q r) := fun f => by
    rw [← Finset.sum_coe_sort (Qset p) f]
    exact (Fintype.sum_equiv eQ (fun r => f (q r)) (fun t => f t.val) (fun _ => rfl)).symm
  -- Step 1: Reduce M p to m x m via det_sub_col_zero
  let M' : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i j =>
      (legendreSym p (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) : ℂ) -
        (legendreSym p ((i.val + 1 : ℕ) : ℤ) : ℂ)
  have hdetM' : ((M p).det : ℂ) = M'.det := by
    have hmap : ((M p).det : ℂ) = ((M p).map (Int.castRingHom ℂ)).det :=
      RingHom.map_det (Int.castRingHom ℂ) (M p)
    rw [hmap, det_sub_col_zero _ (fun j => by simp [M])]
    congr 1
  -- Step 2: Express tauC p • M' = (2 • A) * B - p • 1
  let A : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i r => (zetaC p) ^ (((i.val + 1 : ℕ) : ℤ) * (q r : ℤ))
  let B : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun r j => (zetaC p) ^ (-((j.val + 1 : ℕ) : ℤ) * (q r : ℤ)) - 1
  have htauM' : tauC p • M' = ((2 : ℂ) • A) * B - (p : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply,
      smul_eq_mul, M', A, B, Matrix.of_apply]
    rw [mul_sub, tauC_mul_legendreSym p h3, tauC_mul_legendreSym p h3]
    have hi_not_dvd : ¬ ((p : ℤ) ∣ ((i.val + 1 : ℕ) : ℤ)) := by
      intro hd
      have := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hd)
      omega
    have hij_dvd : ((p : ℤ) ∣ (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ))) ↔ i = j := by
      constructor
      · rintro ⟨k, hk⟩
        have h1 : (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) < (p : ℤ) := by omega
        have h2 : -(p : ℤ) < (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) := by omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        exact Fin.ext (by omega)
      · rintro rfl; simp
    rw [if_neg hi_not_dvd, if_congr hij_dvd rfl rfl]
    rw [hsumQ, hsumQ]
    have hsum_eq : 2 * (∑ r : Fin m, (zetaC p) ^ ((((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) * (q r : ℤ))) -
        2 * (∑ r : Fin m, (zetaC p) ^ (((i.val + 1 : ℕ) : ℤ) * (q r : ℤ))) =
        ∑ r : Fin m,
          (2 * (zetaC p) ^ (((i.val + 1 : ℕ) : ℤ) * (q r : ℤ))) *
            ((zetaC p) ^ (-((j.val + 1 : ℕ) : ℤ) * (q r : ℤ)) - 1) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hpow : (zetaC p) ^ (((i.val + 1 : ℕ) : ℤ) * (q r : ℤ)) *
          (zetaC p) ^ (-((j.val + 1 : ℕ) : ℤ) * (q r : ℤ)) =
          (zetaC p) ^ ((((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) * (q r : ℤ)) := by
        rw [← zpow_add₀ (hζ.ne_zero hp.ne_zero)]
        congr 1; ring
      linear_combination -2 * hpow
    split_ifs <;> linear_combination hsum_eq
  -- Step 3: Sylvester's determinant identity
  let K : Matrix (Fin m) (Fin m) ℂ := B * ((2 : ℂ) • A) - (p : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)
  have htau_det : (tauC p) ^ m * ((M p).det : ℂ) = K.det := by
    have hsm : (tauC p • M').det = (tauC p) ^ m * M'.det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [hdetM', ← hsm, htauM',
      det_mul_comm_sub_scalar ((2 : ℂ) • A) B (p : ℂ) (Nat.cast_ne_zero.mpr hp.ne_zero)]
  -- Step 4: Express K as a scaled Cauchy matrix
  let u : Fin m → ℂ := fun r => (xiC p) ^ (-(q r : ℤ))
  let v : Fin m → ℂ := fun s => (xiC p) ^ (q s : ℤ)
  have h1add_uv_ne : ∀ r s : Fin m, 1 + u r * v s ≠ 0 := by
    intro r s
    have huv : u r * v s = (xiC p) ^ ((q s : ℤ) - (q r : ℤ)) := by
      simp only [u, v, ← zpow_add₀ hξ0]; congr 1; ring
    rw [huv]
    by_cases hrs : r = s
    · subst hrs; simp
    · have h2nd := not_dvd_two_mul hp h3 (hq_diff_not_dvd hrs)
      intro h0
      have hneg : (xiC p) ^ ((q s : ℤ) - (q r : ℤ)) = -1 := by linear_combination h0
      have : (xiC p) ^ (2 * ((q s : ℤ) - (q r : ℤ))) = 1 := by
        rw [two_mul, zpow_add₀ hξ0, hneg]; norm_num
      exact root_zpow_ne_one hp hξ h2nd this
  have h1add_v_ne : ∀ s : Fin m, 1 + v s ≠ 0 := by
    intro s
    have h2nd := not_dvd_two_mul hp h3 (hq_not_dvd s)
    intro h0
    have hneg : (xiC p) ^ (q s : ℤ) = -1 := by linear_combination h0
    have : (xiC p) ^ (2 * (q s : ℤ)) = 1 := by
      rw [two_mul, zpow_add₀ hξ0, hneg]; norm_num
    exact root_zpow_ne_one hp hξ h2nd this
  let rowD : Fin m → ℂ := fun r => 1 - u r
  let colD : Fin m → ℂ := fun s => 2 * v s / (1 + v s)
  have hK_eq : K = Matrix.diagonal rowD * (Matrix.of fun r s => (1 + u r * v s)⁻¹) * Matrix.diagonal colD := by
    ext r s
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [K, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, B, A, Matrix.of_apply, rowD, colD]
    have hsum_step : ∑ j : Fin m,
        ((zetaC p) ^ (-((j.val + 1 : ℕ) : ℤ) * (q r : ℤ)) - 1) *
          (2 * (zetaC p) ^ (((j.val + 1 : ℕ) : ℤ) * (q s : ℤ))) =
        2 * (∑ j ∈ Finset.range (m + 1), (zetaC p) ^ (((q s : ℤ) - (q r : ℤ)) * (j : ℤ))) -
          2 * (∑ j ∈ Finset.range (m + 1), (zetaC p) ^ ((q s : ℤ) * (j : ℤ))) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zpow_zero]
      rw [← Fin.sum_univ_eq_sum_range _ m, ← Fin.sum_univ_eq_sum_range _ m]
      have hsub : (∑ j : Fin m, (zetaC p) ^ (((q s : ℤ) - (q r : ℤ)) * ((j.val + 1 : ℕ) : ℤ)) + 1) -
          (∑ j : Fin m, (zetaC p) ^ ((q s : ℤ) * ((j.val + 1 : ℕ) : ℤ)) + 1) =
          ∑ j : Fin m, ((zetaC p) ^ (((q s : ℤ) - (q r : ℤ)) * ((j.val + 1 : ℕ) : ℤ)) -
            (zetaC p) ^ ((q s : ℤ) * ((j.val + 1 : ℕ) : ℤ))) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [← mul_sub, hsub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpow : (zetaC p) ^ (-((j.val + 1 : ℕ) : ℤ) * (q r : ℤ)) *
          (zetaC p) ^ (((j.val + 1 : ℕ) : ℤ) * (q s : ℤ)) =
          (zetaC p) ^ (((q s : ℤ) - (q r : ℤ)) * ((j.val + 1 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ (hζ.ne_zero hp.ne_zero)]; congr 1; ring
      have hpow2 : (zetaC p) ^ (((j.val + 1 : ℕ) : ℤ) * (q s : ℤ)) =
          (zetaC p) ^ ((q s : ℤ) * ((j.val + 1 : ℕ) : ℤ)) := by congr 1; ring
      rw [← hpow2]
      linear_combination 2 * hpow
    rw [hsum_step, geom_sum_zetaC_half hp h3 (hq_not_dvd s)]
    have huv : u r * v s = (xiC p) ^ ((q s : ℤ) - (q r : ℤ)) := by
      simp only [u, v, ← zpow_add₀ hξ0]; congr 1; ring
    by_cases hrs : r = s
    · subst hrs
      simp only [↓reduceIte, mul_one, sub_self, zero_mul, zpow_zero, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      have hp_eq : (p : ℂ) = 2 * (m : ℂ) + 1 := by exact_mod_cast (show p = 2 * m + 1 by omega)
      have huv1 : u r * v r = 1 := by rw [huv, sub_self, zpow_zero]
      rw [huv1]
      have h1v : 1 + v r ≠ 0 := h1add_v_ne r
      have hvr_ne : v r ≠ 0 := zpow_ne_zero _ hξ0
      have hur : u r = (v r)⁻¹ := by simp [u, v, zpow_neg]
      rw [hp_eq, hur]
      have hm1_cast : ((m + 1 : ℕ) : ℂ) = (m : ℂ) + 1 := by push_cast; rfl
      rw [hm1_cast]
      change 2 * ((m : ℂ) + 1) - 2 * (1 + v r)⁻¹ - (2 * (m : ℂ) + 1) =
        (1 - (v r)⁻¹) * (1 + 1)⁻¹ * (2 * v r / (1 + v r))
      field_simp [h1v, hvr_ne]
      ring
    · simp only [hrs, ↓reduceIte, mul_zero, sub_zero]
      rw [geom_sum_zetaC_half hp h3 (hq_diff_not_dvd hrs)]
      have h1 : 1 + u r * v s ≠ 0 := h1add_uv_ne r s
      have h2 : 1 + v s ≠ 0 := h1add_v_ne s
      rw [← huv]
      change 2 * (1 + u r * v s)⁻¹ - 2 * (1 + v s)⁻¹ =
        (1 - u r) * (1 + u r * v s)⁻¹ * (2 * v s / (1 + v s))
      field_simp [h1, h2]
      ring
  -- Step 5: Compute K.det via Cauchy determinant
  set P1 : ℂ := ∏ r : Fin m, (1 - u r)
  set P2 : ℂ := ∏ s : Fin m, v s
  set P3 : ℂ := ∏ s : Fin m, (1 + v s)
  set P4 : ℂ := ∏ r : Fin m, ∏ s ∈ Finset.Ioi r, (u r - u s)
  set P5 : ℂ := ∏ r : Fin m, ∏ s ∈ Finset.Ioi r, (v s - v r)
  set P6 : ℂ := ∏ r : Fin m, ∏ s ∈ Finset.univ.erase r, (1 + u r * v s)
  have hP1 : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ =>
    sub_ne_zero.mpr (root_zpow_ne_one hp hξ (fun hd => hq_not_dvd r (dvd_neg.mp hd))).symm
  have hP2 : P2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => zpow_ne_zero _ hξ0
  have hP3 : P3 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => h1add_v_ne s
  have hP4 : P4 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ => Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    have hrs : r ≠ s := ne_of_lt (Finset.mem_Ioi.mp hs)
    intro h0
    have heq : (xiC p) ^ ((q s : ℤ) - (q r : ℤ)) = 1 := by
      have : (xiC p) ^ (-(q r : ℤ)) = (xiC p) ^ (-(q s : ℤ)) := sub_eq_zero.mp h0
      calc (xiC p) ^ ((q s : ℤ) - (q r : ℤ))
          = (xiC p) ^ (-(q r : ℤ)) * (xiC p) ^ (q s : ℤ) := by rw [← zpow_add₀ hξ0]; congr 1; ring
        _ = (xiC p) ^ (-(q s : ℤ)) * (xiC p) ^ (q s : ℤ) := by rw [this]
        _ = 1 := by rw [← zpow_add₀ hξ0, neg_add_cancel, zpow_zero]
    exact root_zpow_ne_one hp hξ (hq_diff_not_dvd hrs) heq
  have hP5 : P5 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ => Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    have hrs : r ≠ s := ne_of_lt (Finset.mem_Ioi.mp hs)
    intro h0
    have heq : (xiC p) ^ ((q s : ℤ) - (q r : ℤ)) = 1 := by
      have : (xiC p) ^ (q s : ℤ) = (xiC p) ^ (q r : ℤ) := sub_eq_zero.mp h0
      rw [zpow_sub₀ hξ0, this, div_self (zpow_ne_zero _ hξ0)]
    exact root_zpow_ne_one hp hξ (hq_diff_not_dvd hrs) heq
  have hP6 : P6 ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ => Finset.prod_ne_zero_iff.mpr fun s _ => h1add_uv_ne r s
  have hK_det : K.det = P1 * (P2 / P3) * (P4 * P5) / P6 := by
    rw [hK_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      det_cauchy_one_add m u v h1add_uv_ne]
    have hden_split : ∏ r : Fin m, ∏ s : Fin m, (1 + u r * v s) = (2 : ℂ) ^ m * P6 := by
      have hinner : ∀ r : Fin m, ∏ s : Fin m, (1 + u r * v s) =
          2 * ∏ s ∈ Finset.univ.erase r, (1 + u r * v s) := by
        intro r
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
        congr 1
        have huv1 : u r * v r = 1 := by simp only [u, v, ← zpow_add₀ hξ0]; simp
        rw [huv1]; norm_num
      simp_rw [hinner]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcol_split : ∏ s : Fin m, colD s = (2 : ℂ) ^ m * (P2 / P3) := by
      have hterm : ∀ s : Fin m, colD s = 2 * (v s / (1 + v s)) := fun s => by simp [colD, mul_div_assoc]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_div_distrib]
    have hnum_split : (∏ r : Fin m, ∏ s ∈ Finset.Ioi r, (u r - u s) * (v s - v r)) = P4 * P5 := by
      simp_rw [Finset.prod_mul_distrib]
      rfl
    have hrow_eq : ∏ r : Fin m, rowD r = P1 := rfl
    rw [hden_split, hcol_split, hnum_split, hrow_eq]
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [h2m, hP3, hP6]
  -- Step 6: Show (1 - xiC p)^(m * m) / K.det is integral over ℤ!
  have h1xi_ne : 1 - xiC p ≠ 0 := sub_ne_zero.mpr (hξ.ne_one hp.one_lt).symm
  have hK_ne : K.det ≠ 0 := by
    rw [hK_det]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hP1 (div_ne_zero hP2 hP3)) (mul_ne_zero hP4 hP5)) hP6
  have hint_invK : IsIntegral ℤ ((1 - xiC p) ^ (m * m) / K.det) := by
    set E1 : ℂ := ∏ _r : Fin m, (1 - xiC p)
    set E2 : ℂ := ∏ r : Fin m, ∏ _s ∈ Finset.Ioi r, (1 - xiC p)
    have hE_pow : (1 - xiC p) ^ (m * m) = E1 * (E2 * E2) := by
      have hE1 : E1 = (1 - xiC p) ^ m := by
        simp only [E1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hE2 : E2 * E2 = (1 - xiC p) ^ (2 * ∑ r : Fin m, (Finset.Ioi r).card) := by
        have h1 : E2 = (1 - xiC p) ^ (∑ r : Fin m, (Finset.Ioi r).card) := by
          simp only [E2, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
        rw [h1, ← sq, ← pow_mul, mul_comm _ 2]
      rw [hE1, hE2, card_Ioi_double_sum m hm_pos, ← pow_add]
      congr 1
      obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      rw [ht, Nat.add_sub_cancel]; ring
    have hexpr : (1 - xiC p) ^ (m * m) / K.det =
        (E1 / P1) * (P2⁻¹ * P3) * ((E2 / P4) * (E2 / P5)) * P6 := by
      rw [hK_det, hE_pow]
      field_simp [hP1, hP2, hP3, hP4, hP5, hP6]
    rw [hexpr]
    have hi1 : IsIntegral ℤ (E1 / P1) := by
      have : E1 / P1 = ∏ r : Fin m, ((1 - xiC p) / (1 - u r)) := (Finset.prod_div_distrib ..).symm
      rw [this]
      exact IsIntegral.prod _ fun r _ =>
        isIntegral_div_one_sub_zpow hp hξ (fun hd => hq_not_dvd r (dvd_neg.mp hd))
    have hi2 : IsIntegral ℤ (P2⁻¹ * P3) := by
      have h1 : P2⁻¹ = ∏ s : Fin m, (xiC p) ^ (-(q s : ℤ)) := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun s _ => (zpow_neg (xiC p) (q s : ℤ)).symm
      refine (h1 ▸ IsIntegral.prod _ fun s _ => isIntegral_root_zpow hp hξ (-(q s : ℤ))).mul ?_
      exact IsIntegral.prod _ fun s _ => isIntegral_one.add (isIntegral_root_zpow hp hξ (q s : ℤ))
    have hi4 : IsIntegral ℤ (E2 / P4) := by
      have : E2 / P4 = ∏ r : Fin m, ∏ s ∈ Finset.Ioi r, ((1 - xiC p) / (u r - u s)) := by
        simp only [E2, P4, Finset.prod_div_distrib]
      rw [this]
      refine IsIntegral.prod _ fun r _ => IsIntegral.prod _ fun s hs => ?_
      have hrs : r ≠ s := ne_of_lt (Finset.mem_Ioi.mp hs)
      refine isIntegral_div_sub_zpow hp hξ ?_
      intro hd
      have : (p : ℤ) ∣ ((q s : ℤ) - (q r : ℤ)) := by
        simpa [sub_neg_eq_add, add_comm, sub_eq_add_neg] using hd
      exact hq_diff_not_dvd hrs this
    have hi5 : IsIntegral ℤ (E2 / P5) := by
      have : E2 / P5 = ∏ r : Fin m, ∏ s ∈ Finset.Ioi r, ((1 - xiC p) / (v s - v r)) := by
        simp only [E2, P5, Finset.prod_div_distrib]
      rw [this]
      exact IsIntegral.prod _ fun r _ => IsIntegral.prod _ fun s hs =>
        isIntegral_div_sub_zpow hp hξ (hq_diff_not_dvd (ne_of_lt (Finset.mem_Ioi.mp hs)))
    have hi6 : IsIntegral ℤ P6 :=
      IsIntegral.prod _ fun r _ => IsIntegral.prod _ fun s _ =>
        isIntegral_one.add ((isIntegral_root_zpow hp hξ (-(q r : ℤ))).mul (isIntegral_root_zpow hp hξ (q s : ℤ)))
    exact ((hi1.mul hi2).mul (hi4.mul hi5)).mul hi6
  -- Step 7: Square and conclude (M p).det = ±1!
  have hint_sq_inv : IsIntegral ℤ ((((M p).det ^ 2 : ℤ) : ℂ)⁻¹) := by
    have hsq_eq : (((M p).det ^ 2 : ℤ) : ℂ)⁻¹ =
        ((-1 : ℂ) ^ m * ((p : ℂ) / (1 - xiC p) ^ (p - 1))) ^ m *
          ((1 - xiC p) ^ (m * m) / K.det) ^ 2 := by
      have htau2m : (tauC p) ^ (2 * m) = ((-1 : ℂ) ^ m * (p : ℂ)) ^ m := by
        rw [pow_mul, gaussSum_sq p h3]
      have htau_sq : (tauC p) ^ (2 * m) * (((M p).det : ℂ) ^ 2) = K.det ^ 2 := by
        rw [mul_comm 2 m, pow_mul, ← mul_pow, htau_det]
      have hM_ne : ((M p).det : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (det_M_ne_zero p h3)
      have h1xi_pow : ((1 - xiC p) ^ (p - 1)) ^ m = ((1 - xiC p) ^ (m * m)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, hp2m]; congr 1; ring
      rw [Int.cast_pow, mul_pow, div_pow, div_pow, h1xi_pow]
      have hdenom : ((1 - xiC p) ^ (m * m)) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ h1xi_ne)
      rw [mul_pow] at htau2m
      field_simp [hM_ne, hK_ne, hdenom]
      linear_combination -htau_sq + ((M p).det : ℂ) ^ 2 * htau2m
    rw [hsq_eq]
    refine (((isIntegral_one.neg.pow m).mul (isIntegral_p_div_one_sub_pow hp hξ)).pow m).mul
      (hint_invK.pow 2)
  have hsq_pm : (M p).det ^ 2 = 1 ∨ (M p).det ^ 2 = -1 :=
    int_eq_one_or_neg_one_of_isIntegral_inv (pow_ne_zero 2 (det_M_ne_zero p h3)) hint_sq_inv
  have hsq_one : (M p).det ^ 2 = 1 := by
    rcases hsq_pm with h1 | hm1
    · exact h1
    · nlinarith [sq_nonneg ((M p).det)]
  exact sq_eq_one_iff.mp hsq_one

lemma det_Mplus_eq_two_pow_mul_pm_one (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    ∃ k : ℤ, (Mplus p).det = 2 ^ ((p - 1) / 2) * k ∧ (k = 1 ∨ k = -1) := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  have hm_pos : 0 < m := by omega
  have hp2m : p - 1 = 2 * m := by
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  -- Part A: 2^m ∣ (Mplus p).det in ℤ
  have hdvd2m : ∃ k : ℤ, (Mplus p).det = 2 ^ m * k := by
    rw [det_sub_col_zero (Mplus p) (fun j => by simp [Mplus])]
    have heven : ∀ i j : Fin m,
        Even (Mplus p i.succ j.succ - Mplus p i.succ 0) := by
      intro i j
      simp only [Mplus, Matrix.of_apply, Fin.succ_ne_zero, ↓reduceIte, Fin.val_zero, Nat.cast_zero,
        add_zero]
      have h1 : (((((i.val + 1 : ℕ) : ℤ) + ((j.val + 1 : ℕ) : ℤ)) : ℤ) : ZMod p) ≠ 0 := by
        have hnat : ((i.val + 1 + (j.val + 1) : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        exact_mod_cast hnat
      have h2 : (((i.val + 1 : ℕ) : ℤ) : ZMod p) ≠ 0 := by
        have hnat : ((i.val + 1 : ℕ) : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
        exact_mod_cast hnat
      simp only [Fin.val_succ]
      push_cast
      rcases legendreSym.eq_one_or_neg_one p h1 with ha | ha <;>
        rcases legendreSym.eq_one_or_neg_one p h2 with hb | hb
      · push_cast at ha hb; rw [ha, hb]; exact ⟨0, by ring⟩
      · push_cast at ha hb; rw [ha, hb]; exact ⟨1, by ring⟩
      · push_cast at ha hb; rw [ha, hb]; exact ⟨-1, by ring⟩
      · push_cast at ha hb; rw [ha, hb]; exact ⟨0, by ring⟩
    let H : Matrix (Fin m) (Fin m) ℤ :=
      Matrix.of fun i j => (Mplus p i.succ j.succ - Mplus p i.succ 0) / 2
    have h2H : (Matrix.of fun i j : Fin m => Mplus p i.succ j.succ - Mplus p i.succ 0) = (2 : ℤ) • H := by
      ext i j
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, H]
      rcases heven i j with ⟨c, hc⟩
      omega
    refine ⟨H.det, ?_⟩
    rw [h2H, Matrix.det_smul, Fintype.card_fin]
  rcases hdvd2m with ⟨k, hk_eq⟩
  have hk_ne : k ≠ 0 := by
    intro h0
    have hMp0 : ((Mplus p).det : ZMod p) = 0 := by rw [hk_eq, h0, mul_zero]; simp
    rw [det_Mplus_zmod p h3] at hMp0
    have h2ne : (2 : ZMod p) ≠ 0 := by
      have h2n : ((2 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      exact_mod_cast h2n
    have hM0 : ((M p).det : ZMod p) = 0 := (mul_eq_zero.mp hMp0).resolve_left (pow_ne_zero m h2ne)
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3'
    · rw [det_M_zmod_mod4_eq_1 p h3 h1] at hM0
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hM0
    · rw [det_M_zmod_mod4_eq_3 p h3 h3'] at hM0
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero) hM0
  -- Part B: Exact Vandermonde factorization of diag(1, tauC p, ..., tauC p) * Mplus p
  have hζ := zetaC_isPrimitiveRoot hp
  have hζ0 : zetaC p ≠ 0 := hζ.ne_zero hp.ne_zero
  let eQ : Fin m ≃ Qset p := (Fintype.equivFinOfCardEq (by simp [card_Qset p h3, m])).symm
  let q : Fin m → ℕ := fun r => (eQ r).val
  have hq_mem : ∀ r : Fin m, q r ∈ Qset p := fun r => (eQ r).property
  have hq_bounds : ∀ r : Fin m, 1 ≤ q r ∧ q r ≤ p - 1 := fun r =>
    Finset.mem_Icc.mp (Finset.mem_filter.mp (hq_mem r)).1
  have hq_inj : Function.Injective q := fun a b hab => eQ.injective (Subtype.ext hab)
  have hq_not_dvd : ∀ r : Fin m, ¬ ((p : ℤ) ∣ (q r : ℤ)) := by
    intro r hd
    have := Nat.le_of_dvd (by have := hq_bounds r; omega) (Int.ofNat_dvd.mp hd)
    have := hq_bounds r; omega
  have hq_diff_not_dvd : ∀ {r s : Fin m}, r ≠ s → ¬ ((p : ℤ) ∣ ((q s : ℤ) - (q r : ℤ))) := by
    intro r s hrs hd
    have hne : q s ≠ q r := fun h => hrs (hq_inj h.symm)
    have hr := hq_bounds r; have hs := hq_bounds s
    rcases hd with ⟨c, hc⟩
    have h1 : (q s : ℤ) - (q r : ℤ) < (p : ℤ) := by omega
    have h2 : -(p : ℤ) < (q s : ℤ) - (q r : ℤ) := by omega
    have : c = 0 := by nlinarith
    rw [this, mul_zero] at hc; exact hne (by omega)
  have hsumQ : ∀ f : ℕ → ℂ, ∑ t ∈ Qset p, f t = ∑ r : Fin m, f (q r) := fun f => by
    rw [← Finset.sum_coe_sort (Qset p) f]
    exact (Fintype.sum_equiv eQ (fun r => f (q r)) (fun t => f t.val) (fun _ => rfl)).symm
  let Dtau : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.diagonal fun i => if i = 0 then 1 else tauC p
  let D2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.diagonal fun t => if t = 0 then 1 else 2
  let X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i t =>
      if ht : t = 0 then 1
      else if i = 0 then 0
      else (zetaC p) ^ (i.val * q (t.pred ht))
  let wVec : Fin (m + 1) → ℂ := fun t =>
    if ht : t = 0 then 1 else (zetaC p) ^ (q (t.pred ht))
  let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.vandermonde wVec
  have hfac : Dtau * (Mplus p).map (Int.castRingHom ℂ) = X * D2 * W := by
    ext i j
    change (Matrix.diagonal (fun i : Fin (m + 1) => if i = 0 then (1 : ℂ) else tauC p) *
      (Mplus p).map (Int.castRingHom ℂ)) i j = ((X * D2) * W) i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    simp only [D2, Matrix.mul_diagonal, Matrix.map_apply, Int.coe_castRingHom, Mplus, X, W,
      Matrix.vandermonde_apply, Matrix.of_apply]
    rw [Fin.sum_univ_succ]
    simp only [↓reduceDIte, ↓reduceIte, mul_one, wVec, one_pow, Fin.succ_ne_zero, Fin.pred_succ]
    by_cases hi : i = 0
    · subst hi; simp
    · simp only [hi, ↓reduceIte]
      have hnd : ¬ ((p : ℤ) ∣ ((i : ℤ) + (j : ℤ))) := by
        intro hd
        have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
        have hnat : p ∣ (i.val + j.val) := by
          have : ((i.val + j.val : ℕ) : ℤ) = (i : ℤ) + (j : ℤ) := by push_cast; rfl
          exact Int.ofNat_dvd.mp (this ▸ hd)
        have := Nat.le_of_dvd (by omega) hnat
        omega
      rw [tauC_mul_legendreSym p h3, if_neg hnd, sub_zero, hsumQ, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hpow : (zetaC p) ^ (i.val * q r) * ((zetaC p) ^ (q r)) ^ j.val =
          (zetaC p) ^ (((i : ℤ) + (j : ℤ)) * (q r : ℤ)) := by
        rw [← pow_mul, ← pow_add, ← zpow_natCast]
        congr 1; push_cast; ring
      linear_combination -2 * hpow
  have hDtau_det : Dtau.det = (tauC p) ^ m := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  have hD2_det : D2.det = (2 : ℂ) ^ m := by
    rw [Matrix.det_diagonal, Fin.prod_univ_succ]
    simp [Fin.succ_ne_zero]
  set Q1 : ℂ := ∏ r : Fin m, (zetaC p) ^ (q r)
  set Q2 : ℂ := ∏ r : Fin m, ((zetaC p) ^ (q r) - 1)
  set Q3 : ℂ := ∏ r : Fin m, ∏ s ∈ Finset.Ioi r, ((zetaC p) ^ (q s) - (zetaC p) ^ (q r))
  have hQ1 : Q1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ hζ0
  have hQ2 : Q2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ =>
    sub_ne_zero.mpr (by simpa [zpow_natCast] using root_zpow_ne_one hp hζ (hq_not_dvd r))
  have hQ3 : Q3 ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun r _ => Finset.prod_ne_zero_iff.mpr fun s hs => ?_
    have hrs : r ≠ s := ne_of_lt (Finset.mem_Ioi.mp hs)
    intro h0
    have heq : (zetaC p) ^ ((q s : ℤ) - (q r : ℤ)) = 1 := by
      rw [zpow_sub₀ hζ0, zpow_natCast, zpow_natCast, sub_eq_zero.mp h0, div_self (pow_ne_zero _ hζ0)]
    exact root_zpow_ne_one hp hζ (hq_diff_not_dvd hrs) heq
  have hX_det : X.det = Q1 * Q3 := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, X, Matrix.of_apply, ↓reduceDIte]
      have hsub : X.submatrix Fin.succ (Fin.succAbove 0) =
          (Matrix.vandermonde (fun r : Fin m => (zetaC p) ^ (q r)))ᵀ *
            Matrix.diagonal (fun r : Fin m => (zetaC p) ^ (q r)) := by
        ext i r
        simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
          Matrix.vandermonde_apply, X, Matrix.of_apply, Fin.succAbove_zero, Fin.succ_ne_zero,
          ↓reduceDIte, ↓reduceIte, Fin.pred_succ, Fin.val_succ]
        rw [← pow_mul, ← pow_add]
        congr 1; ring
      rw [hsub, Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal,
        mul_comm]
    · intro j _ hj
      simp [X, hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hW_det : W.det = Q2 * Q3 := by
    rw [Matrix.det_vandermonde, Fin.prod_univ_succ]
    congr 1
    · refine (Finset.prod_bij (fun r _ => r.succ) ?_ ?_ ?_ ?_).symm
      · intro r _; exact Finset.mem_Ioi.mpr (Fin.succ_pos r)
      · intro a _ b _ hab; exact Fin.succ_injective _ hab
      · intro j hj
        have hj0 : j ≠ 0 := ne_of_gt (Finset.mem_Ioi.mp hj)
        exact ⟨j.pred hj0, Finset.mem_univ _, Fin.succ_pred j hj0⟩
      · intro r _; simp [wVec, Fin.succ_ne_zero]
    · refine Finset.prod_congr rfl fun r _ => ?_
      refine (Finset.prod_bij (fun s _ => s.succ) ?_ ?_ ?_ ?_).symm
      · intro s hs; exact Finset.mem_Ioi.mpr (Fin.succ_lt_succ_iff.mpr (Finset.mem_Ioi.mp hs))
      · intro a _ b _ hab; exact Fin.succ_injective _ hab
      · intro j hj
        have hjlt : r.succ < j := Finset.mem_Ioi.mp hj
        have hj0 : j ≠ 0 := by intro h; subst h; exact absurd hjlt (Fin.not_lt_zero _)
        refine ⟨j.pred hj0, Finset.mem_Ioi.mpr ?_, Fin.succ_pred j hj0⟩
        rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hj0]; exact hjlt
      · intro s _; simp [wVec, Fin.succ_ne_zero]
  have hdet_eq : (tauC p) ^ m * (k : ℂ) = X.det * W.det := by
    have hdet := congrArg Matrix.det hfac
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hDtau_det, hD2_det] at hdet
    have hmap : ((Mplus p).map (Int.castRingHom ℂ)).det = ((Mplus p).det : ℂ) :=
      (RingHom.map_det (Int.castRingHom ℂ) (Mplus p)).symm
    rw [hmap, hk_eq] at hdet
    push_cast at hdet
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    apply mul_left_cancel₀ h2m
    linear_combination hdet
  have h1ζ_ne : 1 - zetaC p ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt).symm
  have hint_invXW : IsIntegral ℤ ((1 - zetaC p) ^ (m * m) / (X.det * W.det)) := by
    set E1 : ℂ := ∏ _r : Fin m, (1 - zetaC p)
    set E2 : ℂ := ∏ r : Fin m, ∏ _s ∈ Finset.Ioi r, (1 - zetaC p)
    have hE_pow : (1 - zetaC p) ^ (m * m) = E1 * (E2 * E2) := by
      have hE1 : E1 = (1 - zetaC p) ^ m := by
        simp only [E1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hE2 : E2 * E2 = (1 - zetaC p) ^ (2 * ∑ r : Fin m, (Finset.Ioi r).card) := by
        have h1 : E2 = (1 - zetaC p) ^ (∑ r : Fin m, (Finset.Ioi r).card) := by
          simp only [E2, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
        rw [h1, ← sq, ← pow_mul, mul_comm _ 2]
      rw [hE1, hE2, card_Ioi_double_sum m hm_pos, ← pow_add]
      congr 1
      obtain ⟨t, ht⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      rw [ht, Nat.add_sub_cancel]; ring
    have hexpr : (1 - zetaC p) ^ (m * m) / (X.det * W.det) =
        Q1⁻¹ * (E1 / Q2) * (E2 / Q3) ^ 2 := by
      rw [hX_det, hW_det, hE_pow]
      field_simp [hQ1, hQ2, hQ3]
    rw [hexpr]
    have hi1 : IsIntegral ℤ Q1⁻¹ := by
      have : Q1⁻¹ = ∏ r : Fin m, (zetaC p) ^ (-(q r : ℤ)) := by
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl fun r _ => by rw [zpow_neg, zpow_natCast]
      rw [this]
      exact IsIntegral.prod _ fun r _ => isIntegral_root_zpow hp hζ (-(q r : ℤ))
    have hi2 : IsIntegral ℤ (E1 / Q2) := by
      have : E1 / Q2 = ∏ r : Fin m, (-((1 - zetaC p) / (1 - (zetaC p) ^ (q r : ℤ)))) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [zpow_natCast, ← div_neg, neg_sub]
      rw [this]
      exact IsIntegral.prod _ fun r _ => (isIntegral_div_one_sub_zpow hp hζ (hq_not_dvd r)).neg
    have hi3 : IsIntegral ℤ (E2 / Q3) := by
      have : E2 / Q3 = ∏ r : Fin m, ∏ s ∈ Finset.Ioi r,
          ((1 - zetaC p) / ((zetaC p) ^ (q s : ℤ) - (zetaC p) ^ (q r : ℤ))) := by
        simp only [E2, Q3, zpow_natCast, Finset.prod_div_distrib]
      rw [this]
      exact IsIntegral.prod _ fun r _ => IsIntegral.prod _ fun s hs =>
        isIntegral_div_sub_zpow hp hζ (hq_diff_not_dvd (ne_of_lt (Finset.mem_Ioi.mp hs)))
    exact (hi1.mul hi2).mul (hi3.pow 2)
  have hint_k_sq_inv : IsIntegral ℤ (((k ^ 2 : ℤ) : ℂ)⁻¹) := by
    have hXW_ne : X.det * W.det ≠ 0 := by
      rw [hX_det, hW_det]
      exact mul_ne_zero (mul_ne_zero hQ1 hQ3) (mul_ne_zero hQ2 hQ3)
    have hsq_eq : (((k ^ 2 : ℤ) : ℂ)⁻¹) =
        ((-1 : ℂ) ^ m * ((p : ℂ) / (1 - zetaC p) ^ (p - 1))) ^ m *
          ((1 - zetaC p) ^ (m * m) / (X.det * W.det)) ^ 2 := by
      have htau2m : (tauC p) ^ (2 * m) = ((-1 : ℂ) ^ m * (p : ℂ)) ^ m := by
        rw [pow_mul, gaussSum_sq p h3]
      have htau_sq : (tauC p) ^ (2 * m) * ((k : ℂ) ^ 2) = (X.det * W.det) ^ 2 := by
        rw [mul_comm 2 m, pow_mul, ← mul_pow, hdet_eq]
      have hkC : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
      have h1ζ_pow : ((1 - zetaC p) ^ (p - 1)) ^ m = ((1 - zetaC p) ^ (m * m)) ^ 2 := by
        rw [← pow_mul, ← pow_mul, hp2m]; congr 1; ring
      rw [Int.cast_pow, mul_pow, div_pow, div_pow, h1ζ_pow]
      have hdenom : ((1 - zetaC p) ^ (m * m)) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ h1ζ_ne)
      have hX_ne : X.det ≠ 0 := by rw [hX_det]; exact mul_ne_zero hQ1 hQ3
      have hW_ne : W.det ≠ 0 := by rw [hW_det]; exact mul_ne_zero hQ2 hQ3
      rw [mul_pow] at htau2m
      field_simp [hkC, hX_ne, hW_ne, hdenom]
      linear_combination -htau_sq + (k : ℂ) ^ 2 * htau2m
    rw [hsq_eq]
    refine (((isIntegral_one.neg.pow m).mul (isIntegral_p_div_one_sub_pow hp hζ)).pow m).mul
      (hint_invXW.pow 2)
  have hk_sq_pm : k ^ 2 = 1 ∨ k ^ 2 = -1 :=
    int_eq_one_or_neg_one_of_isIntegral_inv (pow_ne_zero 2 hk_ne) hint_k_sq_inv
  have hk_sq_one : k ^ 2 = 1 := by
    rcases hk_sq_pm with h1 | hm1
    · exact h1
    · nlinarith [sq_nonneg k]
  exact ⟨k, hk_eq, sq_eq_one_iff.mp hk_sq_one⟩

/-! ### Module 3: Schur's sign of the quadratic Gauss sum (`tauC p = I * √p` for `p ≡ 3 (mod 4)`) -/

lemma sum_Ioi_add_fin (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    ∑ a : Fin p, ∑ b ∈ Finset.Ioi a, (a.val + b.val) = p * (2 * ((p - 1) / 2) * ((p - 1) / 2)) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  set m := (p - 1) / 2
  have hp2m : p - 1 = 2 * m := by omega
  have hdouble : 2 * (∑ a : Fin p, ∑ b ∈ Finset.Ioi a, (a.val + b.val)) =
      ∑ a : Fin p, ∑ b ∈ Finset.univ.erase a, (a.val + b.val) := by
    have hsplit : ∀ a : Fin p, Finset.univ.erase a = Finset.Ioi a ∪ Finset.Iio a := by
      intro a; ext b
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio]
      exact ne_iff_gt_or_lt
    have hdisj : ∀ a : Fin p, Disjoint (Finset.Ioi a) (Finset.Iio a) := by
      intro a; rw [Finset.disjoint_left]; intro b h1 h2
      exact absurd (Finset.mem_Ioi.mp h1) (not_lt_of_gt (Finset.mem_Iio.mp h2))
    simp_rw [hsplit]
    have hunion : ∀ a : Fin p, ∑ b ∈ Finset.Ioi a ∪ Finset.Iio a, (a.val + b.val) =
        (∑ b ∈ Finset.Ioi a, (a.val + b.val)) + ∑ b ∈ Finset.Iio a, (a.val + b.val) :=
      fun a => Finset.sum_union (hdisj a)
    simp_rw [hunion]
    rw [Finset.sum_add_distrib]
    have hswap : ∑ a : Fin p, ∑ b ∈ Finset.Iio a, (a.val + b.val) =
        ∑ a : Fin p, ∑ b ∈ Finset.Ioi a, (a.val + b.val) := by
      have h1 : ∑ a : Fin p, ∑ b ∈ Finset.Iio a, (a.val + b.val) =
          ∑ x ∈ (Finset.univ.filter fun x : Fin p × Fin p => x.2 < x.1), (x.1.val + x.2.val) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext b; simp [Finset.mem_Iio]
      have h2 : ∑ a : Fin p, ∑ b ∈ Finset.Ioi a, (a.val + b.val) =
          ∑ x ∈ (Finset.univ.filter fun x : Fin p × Fin p => x.1 < x.2), (x.1.val + x.2.val) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext b; simp [Finset.mem_Ioi]
      rw [h1, h2]
      refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx
      · intro x _ y _ hxy; exact Prod.ext (congrArg Prod.snd hxy) (congrArg Prod.fst hxy)
      · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact ⟨(y.2, y.1), by simp [hy], rfl⟩
      · intro x _; ring
    rw [hswap, two_mul]
  have hrhs : ∑ a : Fin p, ∑ b ∈ Finset.univ.erase a, (a.val + b.val) =
      2 * (p - 1) * (∑ a : Fin p, a.val) := by
    set S := ∑ b : Fin p, b.val
    have hinner : ∀ a : Fin p, ∑ b ∈ Finset.univ.erase a, (a.val + b.val) =
        (p - 1) * a.val + (S - a.val) := by
      intro a
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      congr 1
      have hadd := Finset.add_sum_erase Finset.univ (fun b : Fin p => b.val) (Finset.mem_univ a)
      omega
    have hsum_le : ∀ a : Fin p, a.val ≤ S := fun a =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
    have htot : ∑ a : Fin p, (∑ b ∈ Finset.univ.erase a, (a.val + b.val) + a.val) =
        ∑ a : Fin p, ((p - 1) * a.val + S) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hinner a]; have := hsum_le a; omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at htot
    have h1 : (p - 1) * S + p * S = 2 * (p - 1) * S + S := by
      have hp1 : p = (p - 1) + 1 := by omega
      conv_lhs => arg 2; rw [hp1]
      ring
    change (∑ a : Fin p, ∑ b ∈ Finset.univ.erase a, (a.val + b.val)) + S = (p - 1) * S + p * S at htot
    omega
  have hsum_id : ∑ a : Fin p, a.val = p * m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) p]
    have hp1 : p = (p - 1) + 1 := by omega
    rw [show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range hp1, Finset.sum_range_succ']
    simp only [add_zero]
    rw [sum_range_succ_eq (p - 1), ← hp1, hp2m]
    have : 2 * m * p = 2 * (p * m) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by omega)]
  rw [hrhs, hsum_id, hp2m] at hdouble
  have : 2 * (2 * m) * (p * m) = 2 * (p * (2 * m * m)) := by ring
  omega

lemma charpoly_prod_neg_eq_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.charpoly * ((-1 : Polynomial ℂ) ^ n * A.charpoly.comp (-Polynomial.X)) =
      (A * A).charpoly.comp (Polynomial.X ^ 2) := by
  have h1 : A.charpoly.comp (-Polynomial.X) =
      (Matrix.scalar (Fin n) (-Polynomial.X) - A.map Polynomial.C).det := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    have hcomp := RingHom.map_det (Polynomial.compRingHom (-Polynomial.X))
      (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix A)
    have hcomp' : (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix A).det.comp (-Polynomial.X) =
        ((Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix A).map
          (Polynomial.compRingHom (-Polynomial.X))).det := hcomp
    rw [hcomp']
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Polynomial.coe_compRingHom_apply]
    split_ifs <;> simp
  have h2 : (-1 : Polynomial ℂ) ^ n * A.charpoly.comp (-Polynomial.X) =
      (Matrix.scalar (Fin n) Polynomial.X + A.map Polynomial.C).det := by
    rw [h1]
    have hsm : ((-1 : Polynomial ℂ) • (Matrix.scalar (Fin n) (-Polynomial.X) - A.map Polynomial.C)).det =
        (-1 : Polynomial ℂ) ^ n * (Matrix.scalar (Fin n) (-Polynomial.X) - A.map Polynomial.C).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [← hsm]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.map_apply, smul_eq_mul]
    split_ifs <;> ring
  have h3 : (A * A).charpoly.comp (Polynomial.X ^ 2) =
      (Matrix.scalar (Fin n) (Polynomial.X ^ 2) - (A * A).map Polynomial.C).det := by
    rw [Matrix.charpoly, Matrix.charmatrix]
    have hcomp := RingHom.map_det (Polynomial.compRingHom (Polynomial.X ^ 2))
      (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (A * A))
    have hcomp' : (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (A * A)).det.comp (Polynomial.X ^ 2) =
        ((Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (A * A)).map
          (Polynomial.compRingHom (Polynomial.X ^ 2))).det := hcomp
    rw [hcomp']
    congr 1
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Polynomial.coe_compRingHom_apply]
    split_ifs <;> simp
  rw [h2, h3, Matrix.charpoly, Matrix.charmatrix, ← Matrix.det_mul]
  congr 1
  have hmapA : Polynomial.C.mapMatrix A = A.map Polynomial.C := rfl
  rw [hmapA, sub_mul, mul_add, mul_add]
  have hcomm : Matrix.scalar (Fin n) Polynomial.X * A.map Polynomial.C =
      A.map Polynomial.C * Matrix.scalar (Fin n) Polynomial.X := by
    ext i j
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    ring
  have hsqX : Matrix.scalar (Fin n) (Polynomial.X : Polynomial ℂ) * Matrix.scalar (Fin n) (Polynomial.X : Polynomial ℂ) =
      Matrix.scalar (Fin n) ((Polynomial.X : Polynomial ℂ) ^ 2) := by
    rw [Matrix.scalar_apply, Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact (sq (Polynomial.X : Polynomial ℂ)).symm
  have hsqA : A.map Polynomial.C * A.map Polynomial.C = (A * A).map Polynomial.C := by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hcomm, hsqX, hsqA]
  abel

lemma root_of_charpoly_pow_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {k : ℕ}
    (hpow : A ^ k = 1) {z : ℂ} (hz : z ∈ A.charpoly.roots) : z ^ k = 1 := by
  have heval : A.charpoly.eval z = 0 := (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hz
  have hdet0 : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).det = 0 := by
    have h1 : Matrix.scalar (Fin n) z = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
    rw [← h1]
    exact (Matrix.eval_charpoly A z).symm.trans heval
  have hker : ∃ v : Fin n → ℂ, v ≠ 0 ∧ (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A).mulVec v = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  rcases hker with ⟨v, hv0, hv⟩
  have hAv : A.mulVec v = z • v := by
    have : z • v - A.mulVec v = 0 := by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv
    exact (sub_eq_zero.mp this).symm
  have hApow : ∀ r : ℕ, (A ^ r).mulVec v = z ^ r • v := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAv, smul_smul, pow_succ', mul_comm]
  have hk := hApow k
  rw [hpow, Matrix.one_mulVec] at hk
  have hsub : (z ^ k - 1) • v = 0 := by
    rw [sub_smul, one_smul, ← hk, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)

lemma multiset_eq_of_subset_four {S : Multiset ℂ}
    (hsub : ∀ z ∈ S, z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I) :
    S = Multiset.replicate (S.count 1) 1 +
        Multiset.replicate (S.count (-1)) (-1) +
        Multiset.replicate (S.count Complex.I) Complex.I +
        Multiset.replicate (S.count (-Complex.I)) (-Complex.I) := by
  have h1m1 : (1 : ℂ) ≠ -1 := by norm_num
  have h1i : (1 : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.re h; simp at this
  have h1mi : (1 : ℂ) ≠ -Complex.I := fun h => by have := congrArg Complex.re h; simp at this
  have hm1i : (-1 : ℂ) ≠ Complex.I := fun h => by have := congrArg Complex.re h; simp at this
  have hm1mi : (-1 : ℂ) ≠ -Complex.I := fun h => by have := congrArg Complex.re h; simp at this
  have himi : Complex.I ≠ -Complex.I := fun h => by have := congrArg Complex.im h; norm_num at this
  ext z
  simp only [Multiset.count_add, Multiset.count_replicate]
  by_cases h1 : z = 1
  · subst h1; simp [h1m1.symm, h1i.symm, h1mi.symm]
  · by_cases hm1 : z = -1
    · subst hm1; simp [h1m1, hm1i.symm, hm1mi.symm]
    · by_cases hi : z = Complex.I
      · subst hi; simp [h1i, hm1i, himi.symm]
      · by_cases hmi : z = -Complex.I
        · subst hmi; simp [h1mi, hm1mi, himi]
        · have hnot : z ∉ S := fun hz => by
            rcases hsub z hz with rfl | rfl | rfl | rfl <;> contradiction
          simp [Multiset.count_eq_zero.mpr hnot, Ne.symm h1, Ne.symm hm1, Ne.symm hi, Ne.symm hmi]

lemma schur_gaussSum_sign (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (hmod : p % 4 = 3) :
    tauC p = Complex.I * ((p : ℝ).sqrt : ℂ) := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  have hp2m : p = 2 * m + 1 := by omega
  have hζ := zetaC_isPrimitiveRoot hp
  have hζ0 : zetaC p ≠ 0 := hζ.ne_zero hp.ne_zero
  -- Step 1: tauC p = ε * I * √p with ε ∈ {1, -1}
  have htau_sq : (tauC p) ^ 2 = -(p : ℂ) := by
    rw [gaussSum_sq p h3]
    obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    change (-1 : ℂ) ^ m * (p : ℂ) = _
    rw [ht, pow_succ, pow_mul]; norm_num
  have hsqrt_sq : (((p : ℝ).sqrt : ℂ)) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hsqrt_pos : 0 < (p : ℝ).sqrt := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)
  have hsqrt_ne : ((p : ℝ).sqrt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hsqrt_pos)
  have htau_pm : tauC p = Complex.I * ((p : ℝ).sqrt : ℂ) ∨ tauC p = -(Complex.I * ((p : ℝ).sqrt : ℂ)) := by
    have hsq_eq : (tauC p) ^ 2 = (Complex.I * ((p : ℝ).sqrt : ℂ)) ^ 2 := by
      rw [mul_pow, Complex.I_sq, hsqrt_sq, htau_sq]; ring
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq
  rcases htau_pm with hpos | hneg
  · exact hpos
  · -- Derive a contradiction from tauC p = - I * √p using Schur's DFT matrix F!
    exfalso
    let F : Matrix (Fin p) (Fin p) ℂ := Matrix.vandermonde (fun j : Fin p => (zetaC p) ^ j.val)
    let A : Matrix (Fin p) (Fin p) ℂ := (((p : ℝ).sqrt : ℂ)⁻¹) • F
    let P : Matrix (Fin p) (Fin p) ℂ :=
      Matrix.of fun j k => if (j.val + k.val) % p = 0 then 1 else 0
    -- 1. F.trace = tauC p
    have hF_trace : F.trace = tauC p := by
      have htr : F.trace = ∑ j : Fin p, (zetaC p) ^ (j.val * j.val) := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.diag_apply, F, Matrix.vandermonde_apply, ← pow_mul]
      rw [htr, Fin.sum_univ_eq_sum_range (fun k => (zetaC p) ^ (k * k)) p]
      have hp1 : p = (p - 1) + 1 := by omega
      rw [show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range hp1, Finset.sum_range_succ']
      simp only [zero_mul, pow_zero, add_comm _ (1 : ℂ)]
      have hsum_Icc : ∑ x ∈ Finset.range (p - 1), (zetaC p) ^ ((x + 1) * (x + 1)) =
          ∑ k ∈ Finset.Icc 1 (p - 1), (zetaC p) ^ (k * k) := by
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
        · intro a _ b _ hab; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro x _; rfl
      have hhalf : ∑ k ∈ Finset.Icc 1 (p - 1), (zetaC p) ^ (k * k) =
          2 * ∑ k ∈ Finset.Icc 1 m, (zetaC p) ^ (k * k) := by
        have hIcc : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
          rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hIcc, Finset.sum_union hdisj, two_mul]
        congr 1
        refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨p - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have hdvd : (p : ℤ) ∣ (((p - k : ℕ) * (p - k : ℕ) : ℕ) : ℤ) - ((k * k : ℕ) : ℤ) := by
            have : (((p - k : ℕ) * (p - k : ℕ) : ℕ) : ℤ) - ((k * k : ℕ) : ℤ) =
                (p : ℤ) * ((p : ℤ) - 2 * (k : ℤ)) := by
              push_cast [Nat.cast_sub (by omega : k ≤ p)]; ring
            exact ⟨(p : ℤ) - 2 * (k : ℤ), this⟩
          rcases hdvd with ⟨c, hc⟩
          have heq : (((p - k) * (p - k) : ℕ) : ℤ) = ((k * k : ℕ) : ℤ) + (p : ℤ) * c := by linarith
          rw [← zpow_natCast (zetaC p) ((p - k) * (p - k)), ← zpow_natCast (zetaC p) (k * k),
            heq, zpow_add₀ hζ0, zpow_mul, zpow_natCast (zetaC p) p, hζ.pow_eq_one, one_zpow, mul_one]
      have hbijQ : ∑ k ∈ Finset.Icc 1 m, (zetaC p) ^ (k * k) = ∑ t ∈ Qset p, (zetaC p) ^ t := by
        have hmem : ∀ k ∈ Finset.Icc 1 m, (k * k) % p ∈ Qset p := by
          intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk_ne : (k : ZMod p) ≠ 0 := by
            rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
          have hkk_ne : ((k * k : ℕ) : ZMod p) ≠ 0 := by
            push_cast; exact mul_ne_zero hk_ne hk_ne
          have hmod_pos : 0 < (k * k) % p := by
            by_contra h0
            have hd : p ∣ k * k := Nat.dvd_of_mod_eq_zero (by omega)
            exact hkk_ne ((ZMod.natCast_eq_zero_iff (k * k) p).mpr hd)
          have hmod_lt : (k * k) % p < p := Nat.mod_lt _ hp.pos
          simp only [Qset, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have hcast : ((((k * k) % p : ℕ) : ℤ) : ZMod p) = (k : ZMod p) * (k : ZMod p) := by
            rw [Int.cast_natCast, ZMod.natCast_mod]; push_cast; rfl
          exact (legendreSym.eq_one_iff p (by rw [hcast]; exact mul_ne_zero hk_ne hk_ne)).mpr
            ⟨(k : ZMod p), hcast⟩
        have hinj : Set.InjOn (fun k => (k * k) % p) (Finset.Icc 1 m : Set ℕ) := by
          intro a ha b hb hab
          simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
          have hZ : (a : ZMod p) * (a : ZMod p) = (b : ZMod p) * (b : ZMod p) := by
            have h1 : (((a * a) % p : ℕ) : ZMod p) = (a : ZMod p) * (a : ZMod p) := by
              rw [ZMod.natCast_mod]; push_cast; rfl
            have h2 : (((b * b) % p : ℕ) : ZMod p) = (b : ZMod p) * (b : ZMod p) := by
              rw [ZMod.natCast_mod]; push_cast; rfl
            dsimp only at hab
            rw [← h1, ← h2, hab]
          have hfac : ((a : ZMod p) - (b : ZMod p)) * ((a : ZMod p) + (b : ZMod p)) = 0 := by
            linear_combination hZ
          rcases mul_eq_zero.mp hfac with hsub | hadd
          · have heq : (a : ZMod p) = (b : ZMod p) := sub_eq_zero.mp hsub
            have := congrArg ZMod.val heq
            rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this
          · have hnat : ((a + b : ℕ) : ZMod p) = 0 := by push_cast; exact hadd
            have hd : p ∣ (a + b) := (ZMod.natCast_eq_zero_iff (a + b) p).mp hnat
            have := Nat.le_of_dvd (by omega) hd; omega
        have himg : (Finset.Icc 1 m).image (fun k => (k * k) % p) = Qset p := by
          refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hmem) ?_
          rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, show m + 1 - 1 = m by omega, card_Qset p h3]
        rw [← himg, Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hmod_eq : (zetaC p) ^ (k * k) = (zetaC p) ^ ((k * k) % p) := by
          have hz := root_zpow_mod hp hζ ((k * k : ℕ) : ℤ)
          have htoNat : (((k * k : ℕ) : ℤ) % (p : ℤ)).toNat = (k * k) % p := by omega
          rw [htoNat, zpow_natCast] at hz
          exact hz
        exact hmod_eq
      have htau1 := tauC_mul_legendreSym p h3 1
      have h1_not_dvd : ¬ ((p : ℤ) ∣ 1) := by
        intro hd
        have hnat : p ∣ 1 := Int.ofNat_dvd.mp hd
        have hle : p ≤ 1 := Nat.le_of_dvd (by omega) hnat
        omega
      simp only [legendreSym.at_one, Int.cast_one, mul_one, one_mul, zpow_natCast,
        if_neg h1_not_dvd, sub_zero] at htau1
      rw [hsum_Icc, hhalf, hbijQ, ← htau1]
    -- 2. F * F = p • P, A * A = P, P * P = 1, A ^ 4 = 1, traces of A and P
    have hFF : F * F = (p : ℂ) • P := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, F, P, Matrix.vandermonde_apply,
        Matrix.of_apply]
      have hsum : ∑ r : Fin p, ((zetaC p) ^ j.val) ^ r.val * ((zetaC p) ^ r.val) ^ k.val =
          1 + ∑ t ∈ Finset.Icc 1 (p - 1), (zetaC p) ^ ((((j.val + k.val : ℕ) : ℤ)) * (t : ℤ)) := by
        rw [Fin.sum_univ_eq_sum_range (fun r => ((zetaC p) ^ j.val) ^ r * ((zetaC p) ^ r) ^ k.val) p]
        have hp1 : p = (p - 1) + 1 := by omega
        rw [show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range hp1, Finset.sum_range_succ']
        simp only [pow_zero, one_pow, mul_one, add_comm _ (1 : ℂ)]
        congr 1
        refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
        · intro a _ b _ hab; omega
        · intro t ht; simp only [Finset.mem_Icc] at ht
          exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro x _
          rw [← pow_mul, ← pow_mul, ← pow_add, ← zpow_natCast]
          congr 1; push_cast; ring
      rw [hsum, geom_sum_root_Icc p hp hζ ((j.val + k.val : ℕ) : ℤ)]
      have hdvd_iff : ((p : ℤ) ∣ ((j.val + k.val : ℕ) : ℤ)) ↔ (j.val + k.val) % p = 0 := by
        rw [Int.ofNat_dvd, Nat.dvd_iff_mod_eq_zero]
      rw [if_congr hdvd_iff rfl rfl]
      split_ifs <;> ring
    have hAA : A * A = P := by
      rw [show A = (((p : ℝ).sqrt : ℂ)⁻¹) • F from rfl, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hFF, smul_smul, ← mul_inv_rev, ← sq, hsqrt_sq, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero),
        one_smul]
    have hPP : P * P = 1 := by
      ext j k
      simp only [Matrix.mul_apply, Matrix.one_apply, P, Matrix.of_apply]
      let r0 : Fin p := ⟨(p - j.val) % p, Nat.mod_lt _ hp.pos⟩
      have hr0_mod : (j.val + r0.val) % p = 0 := by
        simp only [r0]
        by_cases hj : j.val = 0
        · simp [hj]
        · have hlt : p - j.val < p := by omega
          rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' (le_of_lt j.isLt), Nat.mod_self]
      rw [Finset.sum_eq_single r0]
      · rw [if_pos hr0_mod, one_mul]
        have hiff : (r0.val + k.val) % p = 0 ↔ j = k := by
          constructor
          · intro hmod0
            have h1 : ((r0.val + k.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hmod0)
            have h2 : ((j.val + r0.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hr0_mod)
            push_cast at h1 h2
            have heq : (j.val : ZMod p) = (k.val : ZMod p) := by linear_combination h2 - h1
            have := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast_of_lt k.isLt] at this
            exact Fin.ext this
          · rintro rfl; rw [add_comm]; exact hr0_mod
        rw [if_congr hiff rfl rfl]
      · intro r _ hr
        have hne0 : (j.val + r.val) % p ≠ 0 := by
          intro hmod0
          apply hr
          have h1 : ((j.val + r.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hmod0)
          have h2 : ((j.val + r0.val : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero hr0_mod)
          push_cast at h1 h2
          have heq : (r.val : ZMod p) = (r0.val : ZMod p) := by linear_combination h1 - h2
          have := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt r.isLt, ZMod.val_natCast_of_lt r0.isLt] at this
          exact Fin.ext this
        rw [if_neg hne0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA4 : A ^ 4 = 1 := by
      calc A ^ 4 = (A * A) * (A * A) := by simp [pow_succ, Matrix.mul_assoc]
        _ = P * P := by rw [hAA]
        _ = 1 := hPP
    have hP_trace : P.trace = 1 := by
      rw [Matrix.trace]
      rw [Finset.sum_eq_single (0 : Fin p)]
      · simp [P]
      · intro j _ hj
        simp only [Matrix.diag_apply, P, Matrix.of_apply]
        have hne : (j.val + j.val) % p ≠ 0 := by
          intro h0
          have hd : p ∣ (2 * j.val) := by
            rw [show 2 * j.val = j.val + j.val by ring]; exact Nat.dvd_of_mod_eq_zero h0
          rcases hp.dvd_mul.mp hd with h2 | hj'
          · have := Nat.le_of_dvd (by omega) h2; omega
          · have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
            have := Nat.le_of_dvd hjpos hj'; omega
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA_trace : A.trace = -Complex.I := by
      rw [show A = (((p : ℝ).sqrt : ℂ)⁻¹) • F from rfl, Matrix.trace_smul, smul_eq_mul,
        hF_trace, hneg]
      field_simp [hsqrt_ne]
    -- 3. Charpoly of P = (X - 1)^(m + 1) * (X + 1)^m
    have hP_roots_sub : ∀ z ∈ P.charpoly.roots, z = 1 ∨ z = -1 := by
      intro z hz
      have hz2 : z ^ 2 = 1 := root_of_charpoly_pow_eq_one (by rw [sq, hPP]) hz
      exact sq_eq_one_iff.mp hz2
    set r1 := P.charpoly.roots.count (1 : ℂ)
    set rm1 := P.charpoly.roots.count (-1 : ℂ)
    have hP_roots_eq : P.charpoly.roots = Multiset.replicate r1 1 + Multiset.replicate rm1 (-1) := by
      have h4 := multiset_eq_of_subset_four (S := P.charpoly.roots) (fun z hz => by
        rcases hP_roots_sub z hz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
      have hi0 : P.charpoly.roots.count Complex.I = 0 := Multiset.count_eq_zero.mpr fun h => by
        rcases hP_roots_sub _ h with h1 | hm1
        · have := congrArg Complex.re h1; simp at this
        · have := congrArg Complex.re hm1; simp at this
      have hmi0 : P.charpoly.roots.count (-Complex.I) = 0 := Multiset.count_eq_zero.mpr fun h => by
        rcases hP_roots_sub _ h with h1 | hm1
        · have := congrArg Complex.re h1; simp at this
        · have := congrArg Complex.re hm1; simp at this
      rw [hi0, hmi0] at h4
      simpa [r1, rm1] using h4
    have hP_card : r1 + rm1 = p := by
      have hc := congrArg Multiset.card hP_roots_eq
      rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
        Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits P.charpoly) |>.symm,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hc
      exact hc.symm
    have hP_tr_roots : (r1 : ℂ) - (rm1 : ℂ) = 1 := by
      have htr := Matrix.trace_eq_sum_roots_charpoly P
      rw [hP_trace, hP_roots_eq, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate] at htr
      simp only [nsmul_eq_mul, mul_one, mul_neg] at htr
      linear_combination -htr
    have hr1_eq : r1 = m + 1 := by
      have hre := congrArg Complex.re hP_tr_roots
      simp only [Complex.sub_re, Complex.natCast_re, Complex.one_re] at hre
      have hZ : (r1 : ℤ) - (rm1 : ℤ) = 1 := by exact_mod_cast hre
      omega
    have hrm1_eq : rm1 = m := by omega
    have hP_charpoly : P.charpoly = (Polynomial.X - Polynomial.C 1) ^ (m + 1) * (Polynomial.X - Polynomial.C (-1)) ^ m := by
      have hsp := (IsAlgClosed.splits P.charpoly).eq_prod_roots_of_monic P.charpoly_monic
      rw [hP_roots_eq, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.map_replicate, Multiset.prod_replicate, Multiset.prod_replicate, hr1_eq, hrm1_eq] at hsp
      exact hsp
    -- 4. Charpoly of A and its root multiplicities!
    have hA_roots_sub : ∀ z ∈ A.charpoly.roots, z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
      intro z hz
      have hz4 : z ^ 4 = 1 := root_of_charpoly_pow_eq_one hA4 hz
      have hfac : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination hz4
      rcases mul_eq_zero.mp hfac with h1 | h2
      · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h1) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hsq : z ^ 2 = Complex.I ^ 2 := by rw [Complex.I_sq]; linear_combination h2
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    set m1 := A.charpoly.roots.count (1 : ℂ)
    set mm1 := A.charpoly.roots.count (-1 : ℂ)
    set mi := A.charpoly.roots.count Complex.I
    set mmi := A.charpoly.roots.count (-Complex.I)
    have hA_roots_eq : A.charpoly.roots =
        Multiset.replicate m1 1 + Multiset.replicate mm1 (-1) +
        Multiset.replicate mi Complex.I + Multiset.replicate mmi (-Complex.I) :=
      multiset_eq_of_subset_four hA_roots_sub
    have hA_charpoly : A.charpoly =
        (Polynomial.X - Polynomial.C 1) ^ m1 * (Polynomial.X - Polynomial.C (-1)) ^ mm1 *
        (Polynomial.X - Polynomial.C Complex.I) ^ mi * (Polynomial.X - Polynomial.C (-Complex.I)) ^ mmi := by
      have hsp := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
      rw [hA_roots_eq] at hsp
      simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.prod_replicate] at hsp
      exact hsp
    have hA_card : m1 + mm1 + mi + mmi = p := by
      have hc := congrArg Multiset.card hA_roots_eq
      rw [Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits A.charpoly) |>.symm,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hc
      simp only [Multiset.card_add, Multiset.card_replicate] at hc
      omega
    -- Compare root multiplicities of 1 in charpoly_prod_neg_eq_sq A!
    have hpoly_eq := charpoly_prod_neg_eq_sq A
    rw [hAA, hP_charpoly] at hpoly_eq
    have hcomp_neg : (-1 : Polynomial ℂ) ^ p * A.charpoly.comp (-Polynomial.X) =
        (Polynomial.X - Polynomial.C (-1)) ^ m1 * (Polynomial.X - Polynomial.C 1) ^ mm1 *
        (Polynomial.X - Polynomial.C (-Complex.I)) ^ mi * (Polynomial.X - Polynomial.C Complex.I) ^ mmi := by
      rw [hA_charpoly]
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp]
      have hfac : ∀ c : ℂ, (-Polynomial.X - Polynomial.C c) = (-1 : Polynomial ℂ) * (Polynomial.X - Polynomial.C (-c)) := by
        intro c; simp [map_neg]; ring
      rw [hfac 1, hfac (-1), hfac Complex.I, hfac (-Complex.I)]
      simp only [neg_neg, mul_pow]
      have hsign : (-1 : Polynomial ℂ) ^ p * ((-1 : Polynomial ℂ) ^ m1 * (-1 : Polynomial ℂ) ^ mm1 *
          (-1 : Polynomial ℂ) ^ mi * (-1 : Polynomial ℂ) ^ mmi) = 1 := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add,
          show p + (m1 + mm1 + mi + mmi) = 2 * p by omega, pow_mul]
        norm_num
      calc (-1 : Polynomial ℂ) ^ p *
            ((-1) ^ m1 * (Polynomial.X - Polynomial.C (-1)) ^ m1 *
              ((-1) ^ mm1 * (Polynomial.X - Polynomial.C 1) ^ mm1) *
              ((-1) ^ mi * (Polynomial.X - Polynomial.C (-Complex.I)) ^ mi) *
              ((-1) ^ mmi * (Polynomial.X - Polynomial.C Complex.I) ^ mmi))
          = ((-1 : Polynomial ℂ) ^ p * ((-1) ^ m1 * (-1) ^ mm1 * (-1) ^ mi * (-1) ^ mmi)) *
            ((Polynomial.X - Polynomial.C (-1)) ^ m1 * (Polynomial.X - Polynomial.C 1) ^ mm1 *
              (Polynomial.X - Polynomial.C (-Complex.I)) ^ mi * (Polynomial.X - Polynomial.C Complex.I) ^ mmi) := by ring
        _ = _ := by rw [hsign, one_mul]
    have hcomp_sq : ((Polynomial.X - Polynomial.C (1 : ℂ)) ^ (m + 1) * (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ m).comp (Polynomial.X ^ 2) =
        (Polynomial.X - Polynomial.C 1) ^ (m + 1) * (Polynomial.X - Polynomial.C (-1)) ^ (m + 1) *
        (Polynomial.X - Polynomial.C Complex.I) ^ m * (Polynomial.X - Polynomial.C (-Complex.I)) ^ m := by
      simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp,
        Polynomial.C_comp]
      have h1 : Polynomial.X ^ 2 - Polynomial.C (1 : ℂ) =
          (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
        simp [map_neg]; ring
      have h2 : Polynomial.X ^ 2 - Polynomial.C (-1 : ℂ) =
          (Polynomial.X - Polynomial.C Complex.I) * (Polynomial.X - Polynomial.C (-Complex.I)) := by
        have hI2 : Polynomial.C Complex.I * Polynomial.C Complex.I = Polynomial.C (-1 : ℂ) := by
          rw [← map_mul, ← sq, Complex.I_sq]
        have hCneg : Polynomial.C (-Complex.I) = -Polynomial.C Complex.I := map_neg _ _
        rw [hCneg]
        linear_combination hI2
      rw [h1, h2, mul_pow, mul_pow]; ring
    rw [hcomp_neg, hcomp_sq, hA_charpoly] at hpoly_eq
    have hlhs_simp :
        ((Polynomial.X - Polynomial.C 1) ^ m1 * (Polynomial.X - Polynomial.C (-1)) ^ mm1 *
          (Polynomial.X - Polynomial.C Complex.I) ^ mi * (Polynomial.X - Polynomial.C (-Complex.I)) ^ mmi) *
        ((Polynomial.X - Polynomial.C (-1)) ^ m1 * (Polynomial.X - Polynomial.C 1) ^ mm1 *
          (Polynomial.X - Polynomial.C (-Complex.I)) ^ mi * (Polynomial.X - Polynomial.C Complex.I) ^ mmi) =
        (Polynomial.X - Polynomial.C 1) ^ (m1 + mm1) * (Polynomial.X - Polynomial.C (-1)) ^ (m1 + mm1) *
        (Polynomial.X - Polynomial.C Complex.I) ^ (mi + mmi) * (Polynomial.X - Polynomial.C (-Complex.I)) ^ (mi + mmi) := by
      simp only [pow_add]; ring
    rw [hlhs_simp] at hpoly_eq
    -- Count rootMultiplicity of 1 on both sides!
    have hm1_add : m1 + mm1 = m + 1 := by
      have hrm := congrArg (fun Q : Polynomial ℂ => Q.rootMultiplicity (1 : ℂ)) hpoly_eq
      have hne_fac : ∀ c : ℂ, Polynomial.X - Polynomial.C c ≠ 0 := Polynomial.X_sub_C_ne_zero
      have hrm_prod : ∀ a b c d : ℕ,
          ((Polynomial.X - Polynomial.C (1 : ℂ)) ^ a * (Polynomial.X - Polynomial.C (-1)) ^ b *
            (Polynomial.X - Polynomial.C Complex.I) ^ c * (Polynomial.X - Polynomial.C (-Complex.I)) ^ d).rootMultiplicity 1 = a := by
        intro a b c d
        have h10 : (Polynomial.X - Polynomial.C (1 : ℂ)) ^ a ≠ 0 := pow_ne_zero _ (hne_fac 1)
        have h20 : (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ b ≠ 0 := pow_ne_zero _ (hne_fac (-1))
        have h30 : (Polynomial.X - Polynomial.C Complex.I) ^ c ≠ 0 := pow_ne_zero _ (hne_fac Complex.I)
        have h40 : (Polynomial.X - Polynomial.C (-Complex.I)) ^ d ≠ 0 := pow_ne_zero _ (hne_fac (-Complex.I))
        rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h10 h20) h30) h40),
          Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h10 h20) h30),
          Polynomial.rootMultiplicity_mul (mul_ne_zero h10 h20),
          Polynomial.rootMultiplicity_X_sub_C_pow,
          Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot]),
          Polynomial.rootMultiplicity_eq_zero (by
            simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            exact pow_ne_zero _ (sub_ne_zero.mpr fun h => by have := congrArg Complex.re h; simp at this)),
          Polynomial.rootMultiplicity_eq_zero (by
            simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]
            exact pow_ne_zero _ (sub_ne_zero.mpr fun h => by have := congrArg Complex.re h; simp at this))]
        simp
      rw [hrm_prod, hrm_prod] at hrm
      exact hrm
    have hmi_add : mi + mmi = m := by omega
    -- Use A.trace = -I to solve for m1, mm1, mi, mmi!
    have hA_tr_roots : ((m1 : ℂ) - (mm1 : ℂ)) + ((mi : ℂ) - (mmi : ℂ)) * Complex.I = -Complex.I := by
      have htr := Matrix.trace_eq_sum_roots_charpoly A
      rw [hA_trace, hA_roots_eq] at htr
      simp only [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, mul_one, mul_neg] at htr
      linear_combination -htr
    have hm1_eq_mm1 : m1 = mm1 := by
      have hre := congrArg Complex.re hA_tr_roots
      simp at hre
      have hZ : (m1 : ℤ) = (mm1 : ℤ) := by exact_mod_cast (sub_eq_zero.mp hre)
      omega
    have hmi_sub : (mi : ℤ) - (mmi : ℤ) = -1 := by
      have him := congrArg Complex.im hA_tr_roots
      simp at him
      exact_mod_cast him
    have hmm1_val : mm1 = (m + 1) / 2 := by omega
    have hmi_val : mi = (m - 1) / 2 := by omega
    have hmmi_val : mmi = mi + 1 := by omega
    -- Compute A.det via det_eq_prod_roots_charpoly!
    have hA_det : A.det = (-1 : ℂ) ^ ((m + 1) / 2) * (-Complex.I) := by
      rw [Matrix.det_eq_prod_roots_charpoly, hA_roots_eq]
      simp only [Multiset.prod_add, Multiset.prod_replicate, one_pow, one_mul]
      rw [hmm1_val, hmmi_val, pow_succ, ← mul_assoc, mul_assoc ((-1 : ℂ) ^ ((m + 1) / 2)),
        ← mul_pow]
      have hI_negI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, ← sq, Complex.I_sq, neg_neg]
      rw [hI_negI, one_pow, mul_one]
    -- 5. Compute F.det via Vandermonde and derive contradiction!
    have hF_det_from_A : F.det = (((p : ℝ).sqrt : ℂ) ^ p) * (-1 : ℂ) ^ ((m + 1) / 2) * (-Complex.I) := by
      have hFA : F = ((p : ℝ).sqrt : ℂ) • A := by
        rw [show A = (((p : ℝ).sqrt : ℂ)⁻¹) • F from rfl, smul_smul, mul_inv_cancel₀ hsqrt_ne, one_smul]
      rw [hFA, Matrix.det_smul, Fintype.card_fin, hA_det]
      ring
    -- Compute F.det = (R : ℂ) * I^(p * m) with R > 0!
    let R : ℝ := ∏ a : Fin p, ∏ b ∈ Finset.Ioi a,
      (2 * Real.sin (Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (p : ℝ)))
    have hR_pos : 0 < R := by
      refine Finset.prod_pos fun a _ => Finset.prod_pos fun b hb => ?_
      have hab : a.val < b.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hb)
      have harg_pos : 0 < Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (p : ℝ) := by
        apply div_pos (mul_pos Real.pi_pos _) (Nat.cast_pos.mpr hp.pos)
        have : (a.val : ℝ) < (b.val : ℝ) := Nat.cast_lt.mpr hab
        linarith
      have harg_lt : Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (p : ℝ) < Real.pi := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
        have hba : (b.val : ℝ) - (a.val : ℝ) < (p : ℝ) := by
          have hb_lt : (b.val : ℝ) < (p : ℝ) := Nat.cast_lt.mpr b.isLt
          have ha_nn : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg a.val
          linarith
        nlinarith [Real.pi_pos]
      exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt)
    have hF_det_vand : F.det = (R : ℂ) * Complex.I ^ (p * m) := by
      rw [show F = Matrix.vandermonde (fun j : Fin p => (zetaC p) ^ j.val) from rfl, Matrix.det_vandermonde]
      have hterm : ∀ a : Fin p, ∀ b ∈ Finset.Ioi a,
          (zetaC p) ^ b.val - (zetaC p) ^ a.val =
            ((2 * Real.sin (Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (p : ℝ)) : ℝ) : ℂ) *
              Complex.I * Complex.exp (Complex.I * (Real.pi : ℂ) * (((a.val + b.val : ℕ) : ℂ)) / (p : ℂ)) := by
        intro a b _
        have hzb : (zetaC p) ^ b.val = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ)) := by
          rw [zetaC, ← Complex.exp_nat_mul]; congr 1; ring
        have hza : (zetaC p) ^ a.val = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ)) := by
          rw [zetaC, ← Complex.exp_nat_mul]; congr 1; ring
        rw [hzb, hza]
        set theta : ℂ := (Real.pi : ℂ) * ((b.val : ℂ) - (a.val : ℂ)) / (p : ℂ)
        set phi : ℂ := Complex.I * (Real.pi : ℂ) * (((a.val + b.val : ℕ) : ℂ)) / (p : ℂ)
        have hsin : ((Real.sin (Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (p : ℝ)) : ℝ) : ℂ) =
            Complex.sin theta := by
          rw [Complex.ofReal_sin]; congr 1; simp only [theta]; push_cast; rfl
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hsin, Complex.sin]
        have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (b.val : ℂ) / (p : ℂ)) =
            Complex.exp (phi + theta * Complex.I) := by
          congr 1; simp only [phi, theta]; push_cast; ring
        have hexp2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / (p : ℂ)) =
            Complex.exp (phi + (-theta) * Complex.I) := by
          congr 1; simp only [phi, theta]; push_cast; ring
        rw [hexp1, hexp2, Complex.exp_add, Complex.exp_add]
        have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
        linear_combination -(Complex.exp phi * (Complex.exp (-theta * Complex.I) - Complex.exp (theta * Complex.I))) * hI2
      have hprod_eq : ∏ a : Fin p, ∏ b ∈ Finset.Ioi a, ((zetaC p) ^ b.val - (zetaC p) ^ a.val) =
          (R : ℂ) * (∏ a : Fin p, ∏ _b ∈ Finset.Ioi a, Complex.I) *
          (∏ a : Fin p, ∏ b ∈ Finset.Ioi a, Complex.exp (Complex.I * (Real.pi : ℂ) * (((a.val + b.val : ℕ) : ℂ)) / (p : ℂ))) := by
        have h1 : ∀ a : Fin p, ∏ b ∈ Finset.Ioi a, ((zetaC p) ^ b.val - (zetaC p) ^ a.val) =
            (∏ b ∈ Finset.Ioi a, ((2 * Real.sin (Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (p : ℝ)) : ℝ) : ℂ)) *
            (∏ _b ∈ Finset.Ioi a, Complex.I) *
            (∏ b ∈ Finset.Ioi a, Complex.exp (Complex.I * (Real.pi : ℂ) * (((a.val + b.val : ℕ) : ℂ)) / (p : ℂ))) := by
          intro a
          rw [Finset.prod_congr rfl (hterm a), Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        rw [Finset.prod_congr rfl fun a _ => h1 a, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
        congr 2
        simp [R, Complex.ofReal_prod]
      rw [hprod_eq]
      have hI_prod : (∏ a : Fin p, ∏ _b ∈ Finset.Ioi a, Complex.I) = Complex.I ^ (p * m) := by
        simp_rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
        congr 1
        have hc := card_Ioi_double_sum p hp.pos
        have hp2m' : p - 1 = 2 * m := by omega
        rw [hp2m'] at hc
        have : p * (2 * m) = 2 * (p * m) := by ring
        omega
      have hexp_prod : (∏ a : Fin p, ∏ b ∈ Finset.Ioi a,
          Complex.exp (Complex.I * (Real.pi : ℂ) * (((a.val + b.val : ℕ) : ℂ)) / (p : ℂ))) = 1 := by
        simp_rw [← Complex.exp_sum]
        have hsum_arg : (∑ a : Fin p, ∑ b ∈ Finset.Ioi a,
            Complex.I * (Real.pi : ℂ) * (((a.val + b.val : ℕ) : ℂ)) / (p : ℂ)) =
            Complex.I * (Real.pi : ℂ) * (((∑ a : Fin p, ∑ b ∈ Finset.Ioi a, (a.val + b.val) : ℕ) : ℂ)) / (p : ℂ) := by
          simp only [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
        rw [hsum_arg, sum_Ioi_add_fin p hp h3]
        push_cast
        have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have harg : Complex.I * (Real.pi : ℂ) * ((p : ℂ) * (2 * (m : ℂ) * (m : ℂ))) / (p : ℂ) =
            ((m * m : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
          push_cast; field_simp [hpC]
        rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
      rw [hI_prod, hexp_prod, mul_one]
    have hI_pm : Complex.I ^ (p * m) = (-1 : ℂ) ^ ((m + 1) / 2) * Complex.I := by
      obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
      have hm_k : m = 2 * k + 1 := by omega
      have hpm : p * m = 4 * (2 * k * k + 2 * k) + 2 * k + 3 := by rw [hk, hm_k]; ring
      have hhalf : (m + 1) / 2 = k + 1 := by omega
      rw [hpm, hhalf, pow_add, pow_add, pow_mul, pow_mul]
      have hI4 : Complex.I ^ 4 = 1 := by
        calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = 1 := by rw [Complex.I_sq]; norm_num
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -Complex.I := by rw [Complex.I_sq]; ring
      rw [hI4, one_pow, one_mul, Complex.I_sq, hI3, pow_succ]
      ring
    rw [hI_pm] at hF_det_vand
    have heq_det : (R : ℂ) * ((-1 : ℂ) ^ ((m + 1) / 2) * Complex.I) =
        -((((p : ℝ).sqrt : ℂ) ^ p)) * ((-1 : ℂ) ^ ((m + 1) / 2) * Complex.I) := by
      calc (R : ℂ) * ((-1 : ℂ) ^ ((m + 1) / 2) * Complex.I) = F.det := hF_det_vand.symm
        _ = (((p : ℝ).sqrt : ℂ) ^ p) * (-1 : ℂ) ^ ((m + 1) / 2) * (-Complex.I) := hF_det_from_A
        _ = -((((p : ℝ).sqrt : ℂ) ^ p)) * ((-1 : ℂ) ^ ((m + 1) / 2) * Complex.I) := by ring
    have hphase_ne : (-1 : ℂ) ^ ((m + 1) / 2) * Complex.I ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) Complex.I_ne_zero
    have hR_eq : (R : ℂ) = -(((p : ℝ).sqrt : ℂ) ^ p) := mul_right_cancel₀ hphase_ne heq_det
    have hR_real : R = -((p : ℝ).sqrt ^ p) := by
      have hre := congrArg Complex.re hR_eq
      rw [Complex.ofReal_re, ← Complex.ofReal_pow, Complex.neg_re, Complex.ofReal_re] at hre
      exact hre
    have hsqrt_pow_pos : 0 < (p : ℝ).sqrt ^ p := pow_pos hsqrt_pos p
    linarith

/-! ### Module 4: Positivity of `h p` for primes `p ≡ 3 (mod 4)`, `p > 3` -/

noncomputable def legendreCharC (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

lemma legendreCharC_apply_nat (p : ℕ) [Fact p.Prime] (n : ℕ) :
    legendreCharC p (n : ZMod p) = (legendreSym p (n : ℤ) : ℂ) := by
  simp [legendreCharC, MulChar.ringHomComp, legendreSym]

lemma legendreCharC_ne_one (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    legendreCharC p ≠ 1 := by
  intro h1
  have hp : p.Prime := Fact.out
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
  have ha0 : a ≠ 0 := fun h => ha (by rw [h]; exact ⟨0, by simp⟩)
  have ha_eq : ((a.val : ℤ) : ZMod p) = a := by simp
  have hleg : legendreSym p (a.val : ℤ) = -1 := by
    rw [legendreSym.eq_neg_one_iff, ha_eq]; exact ha
  have hval : legendreCharC p a = -1 := by
    rw [← ZMod.natCast_zmod_val a, legendreCharC_apply_nat, hleg]; norm_num
  have hone : legendreCharC p a = 1 := by
    rw [h1, MulChar.one_apply (isUnit_iff_ne_zero.mpr ha0)]
  have : (-1 : ℂ) = 1 := hval.symm.trans hone
  norm_num at this

lemma legendreCharC_sq_eq_one (p : ℕ) [Fact p.Prime] :
    legendreCharC p ^ 2 = 1 := by
  ext x
  rw [sq, MulChar.mul_apply, MulChar.one_apply x.isUnit]
  have hx0 : (x : ZMod p) ≠ 0 := x.isUnit.ne_zero
  set k : ℕ := (x : ZMod p).val
  have hk : (k : ZMod p) = (x : ZMod p) := ZMod.natCast_zmod_val (x : ZMod p)
  have hval : legendreCharC p (x : ZMod p) = (legendreSym p (k : ℤ) : ℂ) := by
    rw [← hk, legendreCharC_apply_nat]
  rw [hval]
  rcases legendreSym.eq_one_or_neg_one p (by rw [Int.cast_natCast, hk]; exact hx0) with h | h <;>
    rw [h] <;> norm_num

section ComplexOrderSec
open scoped ComplexOrder

lemma LFunction_legendreCharC_one_pos (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    0 < (DirichletCharacter.LFunction (legendreCharC p) 1).re ∧
    (DirichletCharacter.LFunction (legendreCharC p) 1).im = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set χ := legendreCharC p
  have hχ_ne : χ ≠ 1 := legendreCharC_ne_one p h3
  have hχ_sq : χ ^ 2 = 1 := legendreCharC_sq_eq_one p
  -- For any real x > 1, LFunction χ x is positive real!
  have hreal_pos : ∀ x : ℝ, 1 < x →
      0 < (DirichletCharacter.LFunction χ (x : ℂ)).re ∧
      (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
    intro x hx
    have hre : 1 < (x : ℂ).re := by simpa using hx
    -- 1. riemannZeta x * LFunction χ x = LSeries χ.zetaMul x
    have hprod : riemannZeta (x : ℂ) * DirichletCharacter.LFunction χ (x : ℂ) =
        LSeries (fun n => χ.zetaMul n) (x : ℂ) := by
      rw [DirichletCharacter.zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution']
      · rw [χ.LFunction_eq_LSeries hre]
        congr 1
        · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hre, ← ArithmeticFunction.natCoe_apply]
        · exact LSeries_congr χ.apply_eq_toArithmeticFunction_apply (x : ℂ)
      · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hre
      · exact (LSeriesSummable_congr _ fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
          ZMod.LSeriesSummable_of_one_lt_re χ hre
    -- 2. Every term of LSeries χ.zetaMul x has im = 0 and re ≥ 0, with term 1 equal to 1!
    have hterm_nonneg : ∀ n : ℕ,
        0 ≤ (LSeries.term (fun k => χ.zetaMul k) (x : ℂ) n).re ∧
        (LSeries.term (fun k => χ.zetaMul k) (x : ℂ) n).im = 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte]
        have hnn : 0 ≤ χ.zetaMul n := DirichletCharacter.zetaMul_nonneg hχ_sq n
        have hnn_re : 0 ≤ (χ.zetaMul n).re := (Complex.le_def.mp hnn).1
        have hnn_im : (χ.zetaMul n).im = 0 := (Complex.le_def.mp hnn).2.symm
        have hcpow : ((n : ℂ) ^ (x : ℂ)) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        have hpow_pos : 0 < (n : ℝ) ^ x := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) x
        rw [hcpow, show χ.zetaMul n = ((χ.zetaMul n).re : ℂ) from Complex.ext rfl (by simp [hnn_im]),
          ← Complex.ofReal_div]
        exact ⟨div_nonneg hnn_re (le_of_lt hpow_pos), Complex.ofReal_im _⟩
    have hsum_zm : Summable (LSeries.term (fun k => χ.zetaMul k) (x : ℂ)) :=
      DirichletCharacter.LSeriesSummable_zetaMul χ hre
    have hzm_im : (LSeries (fun k => χ.zetaMul k) (x : ℂ)).im = 0 := by
      rw [LSeries, Complex.im_tsum hsum_zm]
      simp_rw [(hterm_nonneg _).2]
      simp
    have hzm_re : 0 < (LSeries (fun k => χ.zetaMul k) (x : ℂ)).re := by
      rw [LSeries, Complex.re_tsum hsum_zm]
      have h1 : (LSeries.term (fun k => χ.zetaMul k) (x : ℂ) 1).re = 1 := by
        simp [LSeries.term, (DirichletCharacter.isMultiplicative_zetaMul χ).map_one]
      have hle : (LSeries.term (fun k => χ.zetaMul k) (x : ℂ) 1).re ≤
          ∑' n, (LSeries.term (fun k => χ.zetaMul k) (x : ℂ) n).re :=
        Summable.le_tsum (Complex.reCLM.summable hsum_zm) 1 (fun n _ => (hterm_nonneg n).1)
      linarith
    -- 3. riemannZeta x is positive real
    have hzeta_eq : riemannZeta (x : ℂ) = LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) (x : ℂ) :=
      (ArithmeticFunction.LSeries_zeta_eq_riemannZeta hre).symm
    have hsum_z : Summable (LSeries.term (fun n => (ArithmeticFunction.zeta n : ℂ)) (x : ℂ)) :=
      ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hre
    have hzt_nn : ∀ n : ℕ,
        0 ≤ (LSeries.term (fun k => (ArithmeticFunction.zeta k : ℂ)) (x : ℂ) n).re ∧
        (LSeries.term (fun k => (ArithmeticFunction.zeta k : ℂ)) (x : ℂ) n).im = 0 := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · simp only [LSeries.term, hn, ↓reduceIte, ArithmeticFunction.zeta_apply, Nat.cast_one]
        have hcpow : ((n : ℂ) ^ (x : ℂ)) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]
        have hpow_pos : 0 < (n : ℝ) ^ x := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) x
        rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div]
        exact ⟨div_nonneg zero_le_one (le_of_lt hpow_pos), Complex.ofReal_im _⟩
    have hz_im : (riemannZeta (x : ℂ)).im = 0 := by
      rw [hzeta_eq, LSeries, Complex.im_tsum hsum_z]
      simp_rw [(hzt_nn _).2]
      simp
    have hz_re : 0 < (riemannZeta (x : ℂ)).re := by
      rw [hzeta_eq, LSeries, Complex.re_tsum hsum_z]
      have h1 : (LSeries.term (fun k => (ArithmeticFunction.zeta k : ℂ)) (x : ℂ) 1).re = 1 := by
        simp [LSeries.term]
      have hle : (LSeries.term (fun k => (ArithmeticFunction.zeta k : ℂ)) (x : ℂ) 1).re ≤
          ∑' n, (LSeries.term (fun k => (ArithmeticFunction.zeta k : ℂ)) (x : ℂ) n).re :=
        Summable.le_tsum (Complex.reCLM.summable hsum_z) 1 (fun n _ => (hzt_nn n).1)
      linarith
    -- 4. Deduce LFunction χ x has re > 0 and im = 0!
    have hre_prod := congrArg Complex.re hprod
    have him_prod := congrArg Complex.im hprod
    simp only [Complex.mul_re, Complex.mul_im, hz_im, zero_mul, sub_zero, add_zero, hzm_im] at hre_prod him_prod
    have hL_im : (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 :=
      (mul_eq_zero.mp him_prod).resolve_left (ne_of_gt hz_re)
    have hL_re : 0 < (DirichletCharacter.LFunction χ (x : ℂ)).re := by
      nlinarith
    exact ⟨hL_re, hL_im⟩
  -- Take limit along x_n = 1 + 1 / (n + 1) -> 1!
  let seq : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have hseq_gt : ∀ n : ℕ, 1 < seq n := fun n => by
    simp only [seq]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hseq_tendsto : Filter.Tendsto (fun n : ℕ => (seq n : ℂ)) Filter.atTop (nhds (1 : ℂ)) := by
    have hR : Filter.Tendsto seq Filter.atTop (nhds (1 : ℝ)) := by
      simpa [seq, one_div] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (Complex.continuous_ofReal.tendsto 1).comp hR
  have hL_tendsto : Filter.Tendsto (fun n : ℕ => DirichletCharacter.LFunction χ (seq n : ℂ))
      Filter.atTop (nhds (DirichletCharacter.LFunction χ 1)) :=
    ((DirichletCharacter.differentiable_LFunction hχ_ne).continuous.tendsto 1).comp hseq_tendsto
  have hL1_im : (DirichletCharacter.LFunction χ 1).im = 0 := by
    have him_t : Filter.Tendsto (fun n : ℕ => (DirichletCharacter.LFunction χ (seq n : ℂ)).im)
        Filter.atTop (nhds (DirichletCharacter.LFunction χ 1).im) :=
      (Complex.continuous_im.tendsto _).comp hL_tendsto
    have hconst : (fun n : ℕ => (DirichletCharacter.LFunction χ (seq n : ℂ)).im) = fun _ => 0 :=
      funext fun n => (hreal_pos (seq n) (hseq_gt n)).2
    rw [hconst] at him_t
    exact tendsto_nhds_unique him_t tendsto_const_nhds
  have hL1_re_nn : 0 ≤ (DirichletCharacter.LFunction χ 1).re := by
    have hre_t : Filter.Tendsto (fun n : ℕ => (DirichletCharacter.LFunction χ (seq n : ℂ)).re)
        Filter.atTop (nhds (DirichletCharacter.LFunction χ 1).re) :=
      (Complex.continuous_re.tendsto _).comp hL_tendsto
    exact ge_of_tendsto' hre_t fun n => le_of_lt (hreal_pos (seq n) (hseq_gt n)).1
  have hL1_ne : DirichletCharacter.LFunction χ 1 ≠ 0 :=
    DirichletCharacter.LFunction_apply_one_ne_zero hχ_ne
  have hL1_re_pos : 0 < (DirichletCharacter.LFunction χ 1).re := by
    refine lt_of_le_of_ne hL1_re_nn fun h0 => hL1_ne ?_
    exact Complex.ext (by simp [h0.symm]) (by simp [hL1_im])
  exact ⟨hL1_re_pos, hL1_im⟩

end ComplexOrderSec

/-! #### Summation by parts: `LFunction χ 1 = lim_{N → ∞} ∑_{k=1}^{Np} (k/p) / k` -/

lemma sum_legendreSym_period (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (n : ℕ) :
    ∑ k ∈ Finset.Icc (n + 1) (n + p), (legendreSym p (k : ℤ) : ℂ) = 0 := by
  have hp : p.Prime := Fact.out
  have hsum0 : ∑ r ∈ Finset.range p, (legendreSym p (r : ℤ) : ℂ) = 0 := by
    have hp1 : p = (p - 1) + 1 := by omega
    rw [show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range hp1,
      Finset.sum_range_succ']
    simp only [Nat.cast_zero, legendreSym.at_zero, Int.cast_zero, add_zero]
    have hbij : ∑ x ∈ Finset.range (p - 1), (legendreSym p (((x + 1 : ℕ) : ℤ)) : ℂ) =
        ∑ t ∈ Finset.Icc 1 (p - 1), (legendreSym p (t : ℤ) : ℂ) := by
      refine Finset.sum_bij (fun x _ => x + 1) ?_ ?_ ?_ ?_
      · intro x hx; simp only [Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega
      · intro a _ b _ hab; omega
      · intro t ht; simp only [Finset.mem_Icc] at ht
        exact ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro x _; rfl
    rw [hbij, ← Int.cast_sum, sum_legendreSym_Icc_eq_zero p h3, Int.cast_zero]
  rw [← hsum0]
  refine Finset.sum_bij (fun k _ => k % p) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt k hp.pos)
  · intro a ha b hb hab
    simp only [Finset.mem_Icc] at ha hb
    have hdiva := Nat.div_add_mod a p
    have hdivb := Nat.div_add_mod b p
    have hdif : a = b := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt2 : b - a < p := by omega
        have hd : p ∣ (b - a) := by
          have : a % p = b % p := hab
          have : b - a = p * (b / p - a / p) := by
            have hle : a / p ≤ b / p := Nat.div_le_div_right (le_of_lt hlt)
            rw [Nat.mul_sub]; omega
          exact ⟨b / p - a / p, this⟩
        have := Nat.le_of_dvd (by omega) hd; omega
      · have hlt2 : a - b < p := by omega
        have hd : p ∣ (a - b) := by
          have : a % p = b % p := hab
          have : a - b = p * (a / p - b / p) := by
            have hle : b / p ≤ a / p := Nat.div_le_div_right (le_of_lt hgt)
            rw [Nat.mul_sub]; omega
          exact ⟨a / p - b / p, this⟩
        have := Nat.le_of_dvd (by omega) hd; omega
    exact hdif
  · intro r hr
    have hrlt : r < p := Finset.mem_range.mp hr
    set q := (n + 1) / p
    let k := if r < (n + 1) % p then p * q + p + r else p * q + r
    have hdiv : p * q + (n + 1) % p = n + 1 := Nat.div_add_mod (n + 1) p
    have hmodlt : (n + 1) % p < p := Nat.mod_lt (n + 1) hp.pos
    have hk_mem : k ∈ Finset.Icc (n + 1) (n + p) := by
      simp only [Finset.mem_Icc, k]
      split_ifs with hlt <;> omega
    have hk_mod : k % p = r := by
      simp only [k]
      split_ifs
      · rw [show p * q + p + r = r + p * (q + 1) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
      · rw [show p * q + r = r + p * q by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
    exact ⟨k, hk_mem, hk_mod⟩
  · intro k _
    congr 1
    simp only [legendreSym, Int.cast_natCast, ZMod.natCast_mod]

lemma rpow_sub_bound {x : ℝ} (hx1 : 1 ≤ x) (hx2 : x ≤ 2) (k : ℕ) :
    0 ≤ (k + 1 : ℝ) ^ (-x) - (k + 2 : ℝ) ^ (-x) ∧
    (k + 1 : ℝ) ^ (-x) - (k + 2 : ℝ) ^ (-x) ≤ 2 / ((k + 1 : ℝ) ^ 2) := by
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hle : (k + 1 : ℝ) ≤ (k + 2 : ℝ) := by linarith
  have hge0 : 0 ≤ (k + 1 : ℝ) ^ (-x) - (k + 2 : ℝ) ^ (-x) := by
    rw [sub_nonneg]
    rw [Real.rpow_neg (le_of_lt hk1), Real.rpow_neg (le_of_lt hk2)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hk1 x) (Real.rpow_le_rpow (le_of_lt hk1) hle (by linarith))
  refine ⟨hge0, ?_⟩
  -- MVT on f(t) = t^(-x) over [k+1, k+2]
  have hderiv : ∀ t ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
      HasDerivAt (fun s : ℝ => s ^ (-x)) ((-x) * t ^ (-x - 1)) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hk1 ht.1
    simpa using Real.hasDerivAt_rpow_const (p := -x) (Or.inl (ne_of_gt ht0))
  have hbound : ∀ t ∈ Set.Icc ((k : ℝ) + 1) ((k : ℝ) + 2),
      ‖(-x) * t ^ (-x - 1)‖ ≤ 2 / ((k + 1 : ℝ) ^ 2) := by
    intro t ht
    have ht1 : (1 : ℝ) ≤ t := by linarith [ht.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < x),
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have h1 : t ^ (-x - 1) ≤ (k + 1 : ℝ) ^ (-x - 1) := by
      rw [show -x - 1 = -(x + 1) by ring, Real.rpow_neg (le_of_lt ht0), Real.rpow_neg (le_of_lt hk1)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk1 _) (Real.rpow_le_rpow (le_of_lt hk1) ht.1 (by linarith))
    have h2 : (k + 1 : ℝ) ^ (-x - 1) ≤ (k + 1 : ℝ) ^ (-2 : ℝ) := by
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    have h3 : (k + 1 : ℝ) ^ (-2 : ℝ) = ((k + 1 : ℝ) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hk1), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc x * t ^ (-x - 1) ≤ 2 * (k + 1 : ℝ) ^ (-x - 1) :=
          mul_le_mul hx2 h1 (le_of_lt (Real.rpow_pos_of_pos ht0 _)) (by norm_num)
      _ ≤ 2 * (k + 1 : ℝ) ^ (-2 : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 2 / ((k + 1 : ℝ) ^ 2) := by rw [h3, div_eq_mul_inv]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => s ^ (-x)) (f' := fun t => (-x) * t ^ (-x - 1))
    (fun t ht => (hderiv t ht).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
  have hnorm_sub : ‖(k + 2 : ℝ) ^ (-x) - (k + 1 : ℝ) ^ (-x)‖ = (k + 1 : ℝ) ^ (-x) - (k + 2 : ℝ) ^ (-x) := by
    rw [Real.norm_eq_abs, ← abs_neg, neg_sub, abs_of_nonneg hge0]
  have hdist : ‖((k : ℝ) + 2) - ((k : ℝ) + 1)‖ = 1 := by
    rw [show ((k : ℝ) + 2) - ((k : ℝ) + 1) = 1 by ring]; simp
  rw [hnorm_sub, hdist, mul_one] at hmvt
  exact hmvt

lemma tendsto_partial_sum_LFunction_one (p : ℕ) [Fact p.Prime] (h3 : 3 < p) :
    Filter.Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N * p), (legendreSym p ((k + 1 : ℕ) : ℤ) : ℂ) / ((k + 1 : ℕ) : ℂ))
      Filter.atTop (nhds (DirichletCharacter.LFunction (legendreCharC p) 1)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  set χ := legendreCharC p
  have hχ_ne : χ ≠ 1 := legendreCharC_ne_one p h3
  -- Partial sums A n = ∑ k ∈ Icc 1 n, (k/p)
  let A : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, (legendreSym p (k : ℤ) : ℂ)
  have hA_zero : A 0 = 0 := by simp [A]
  have hA_succ : ∀ n : ℕ, A (n + 1) - A n = (legendreSym p ((n + 1 : ℕ) : ℤ) : ℂ) := by
    intro n
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    simp only [A, hIcc, Finset.sum_insert hnot]
    ring
  have hA_period : ∀ n : ℕ, A (n + p) = A n := by
    intro n
    have hIcc : Finset.Icc 1 (n + p) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (n + p) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (n + p)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    simp only [A, hIcc, Finset.sum_union hdisj, sum_legendreSym_period p h3 n, add_zero]
  have hA_mul_p : ∀ N : ℕ, A (N * p) = 0 := by
    intro N
    induction N with
    | zero => simpa using hA_zero
    | succ N ih => rw [Nat.succ_mul, hA_period, ih]
  have hA_mod : ∀ n : ℕ, A n = A (n % p) := by
    intro n
    have hdiv := Nat.div_add_mod n p
    have hshift : ∀ q r : ℕ, A (p * q + r) = A r := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show p * (q + 1) + r = (p * q + r) + p by ring, hA_period, ih]
    conv_lhs => rw [← hdiv]
    exact hshift (n / p) (n % p)
  have hA_norm : ∀ n : ℕ, ‖A n‖ ≤ (p : ℝ) := by
    intro n
    rw [hA_mod n]
    have hle := norm_sum_le (Finset.Icc 1 (n % p)) (fun k => (legendreSym p (k : ℤ) : ℂ))
    have hterm : ∀ k ∈ Finset.Icc 1 (n % p), ‖(legendreSym p (k : ℤ) : ℂ)‖ ≤ 1 := by
      intro k _
      by_cases hk0 : ((k : ℤ) : ZMod p) = 0
      · rw [(legendreSym.eq_zero_iff p (k : ℤ)).mpr hk0]; simp
      · rcases legendreSym.eq_one_or_neg_one p hk0 with h | h <;> simp [h]
    have hsum_le : ∑ k ∈ Finset.Icc 1 (n % p), ‖(legendreSym p (k : ℤ) : ℂ)‖ ≤ ((n % p : ℕ) : ℝ) := by
      calc ∑ k ∈ Finset.Icc 1 (n % p), ‖(legendreSym p (k : ℤ) : ℂ)‖
          ≤ ∑ _k ∈ Finset.Icc 1 (n % p), (1 : ℝ) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc 1 (n % p)).card : ℝ) := by simp
        _ = ((n % p : ℕ) : ℝ) := by rw [Nat.card_Icc]; simp
    have hmod_lt : ((n % p : ℕ) : ℝ) < (p : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt n hp.pos)
    linarith
  -- Finite summation by parts identity!
  let g : ℝ → ℕ → ℂ := fun x k => (((k + 1 : ℝ) ^ (-x) - (k + 2 : ℝ) ^ (-x) : ℝ) : ℂ)
  have hsbp : ∀ (x : ℝ) (M : ℕ),
      ∑ k ∈ Finset.range M, (legendreSym p ((k + 1 : ℕ) : ℤ) : ℂ) * (((k + 1 : ℝ) ^ (-x) : ℝ) : ℂ) =
      A M * (((M + 1 : ℝ) ^ (-x) : ℝ) : ℂ) + ∑ k ∈ Finset.range M, A (k + 1) * g x k := by
    intro x M
    induction M with
    | zero => simp [hA_zero]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hdiff := hA_succ M
      simp only [g, Complex.ofReal_sub, Nat.cast_add, Nat.cast_one] at hdiff ⊢
      have hcast : ((M : ℝ) + 1 + 1) ^ (-x) = ((M : ℝ) + 2) ^ (-x) := by
        congr 1; ring
      rw [hcast]
      linear_combination -((((M : ℝ) + 1) ^ (-x) : ℝ) : ℂ) * hdiff
  -- Dominating summable bound for A (k + 1) * g x k on [1, 2]!
  let bound : ℕ → ℝ := fun k => (2 * (p : ℝ)) / ((k + 1 : ℝ) ^ 2)
  have hbound_sum : Summable bound := by
    have hsq : Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 2)⁻¹) := by
      have h : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
      have h1 : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) := (summable_nat_add_iff 1).mpr h
      simpa only [Nat.cast_add, Nat.cast_one] using h1
    have hmul : Summable (fun k : ℕ => (2 * (p : ℝ)) * ((k + 1 : ℝ) ^ 2)⁻¹) := hsq.mul_left (2 * (p : ℝ))
    simpa only [bound, div_eq_mul_inv] using hmul
  have hdom : ∀ (x : ℝ), 1 ≤ x → x ≤ 2 → ∀ k : ℕ, ‖A (k + 1) * g x k‖ ≤ bound k := by
    intro x hx1 hx2 k
    rw [norm_mul, show ‖g x k‖ = (k + 1 : ℝ) ^ (-x) - (k + 2 : ℝ) ^ (-x) by
      simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (rpow_sub_bound hx1 hx2 k).1]]
    have h1 := hA_norm (k + 1)
    have h2 := (rpow_sub_bound hx1 hx2 k).2
    have h3 := (rpow_sub_bound hx1 hx2 k).1
    calc ‖A (k + 1)‖ * ((k + 1 : ℝ) ^ (-x) - (k + 2 : ℝ) ^ (-x))
        ≤ (p : ℝ) * (2 / ((k + 1 : ℝ) ^ 2)) := mul_le_mul h1 h2 h3 (Nat.cast_nonneg p)
      _ = bound k := by simp [bound]; ring
  -- For x ∈ (1, 2], LFunction χ x = ∑' k, A (k + 1) * g x k!
  have hL_eq_tsum : ∀ x : ℝ, 1 < x → x ≤ 2 →
      DirichletCharacter.LFunction χ (x : ℂ) = ∑' k : ℕ, A (k + 1) * g x k := by
    intro x hx1 hx2
    have hre : 1 < (x : ℂ).re := by simpa using hx1
    rw [χ.LFunction_eq_LSeries hre, LSeries]
    have hsum_L : Summable (LSeries.term (fun n => χ n) (x : ℂ)) :=
      ZMod.LSeriesSummable_of_one_lt_re χ hre
    have hsum_Ag : Summable (fun k : ℕ => A (k + 1) * g x k) :=
      Summable.of_norm_bounded hbound_sum (hdom x (le_of_lt hx1) hx2)
    have ht1 : Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.range (M + 1), LSeries.term (fun n => χ n) (x : ℂ) k)
        Filter.atTop (nhds (∑' n, LSeries.term (fun n => χ n) (x : ℂ) n)) :=
      (hsum_L.hasSum.tendsto_sum_nat).comp (Filter.tendsto_add_atTop_nat 1)
    have hEq_part : ∀ M : ℕ,
        ∑ k ∈ Finset.range (M + 1), LSeries.term (fun n => χ n) (x : ℂ) k =
        ∑ k ∈ Finset.range M, (legendreSym p ((k + 1 : ℕ) : ℤ) : ℂ) * (((k + 1 : ℝ) ^ (-x) : ℝ) : ℂ) := by
      intro M
      rw [Finset.sum_range_succ']
      simp only [LSeries.term, ↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk0 : k + 1 ≠ 0 := Nat.succ_ne_zero k
      simp only [hk0, ↓reduceIte, χ, legendreCharC_apply_nat]
      rw [div_eq_mul_inv]
      congr 1
      have hcpow : (((k + 1 : ℕ) : ℂ) ^ (x : ℂ)) = (((k + 1 : ℝ) ^ x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
        push_cast; rfl
      rw [hcpow, ← Complex.ofReal_inv, ← Real.rpow_neg (by positivity)]
    simp_rw [hEq_part, hsbp] at ht1
    -- Show A M * (M + 1)^(-x) → 0
    have hrem_zero : Filter.Tendsto (fun M : ℕ => A M * (((M + 1 : ℝ) ^ (-x) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun M => norm_nonneg _) (fun M => ?_)
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (p : ℝ))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (M : ℝ) + 1) (-x))]
      have hpow_le : ((M : ℝ) + 1) ^ (-x) ≤ ((M : ℝ) + 1)⁻¹ := by
        rw [Real.rpow_neg (by positivity)]
        have hge1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        exact inv_anti₀ (by positivity) (by
          calc (M : ℝ) + 1 = ((M : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ ((M : ℝ) + 1) ^ x := Real.rpow_le_rpow_of_exponent_le hge1 (le_of_lt hx1))
      exact mul_le_mul (hA_norm M) hpow_le (le_of_lt (Real.rpow_pos_of_pos (by positivity) _)) (Nat.cast_nonneg p)
    have ht2 : Filter.Tendsto (fun M : ℕ => A M * (((M + 1 : ℝ) ^ (-x) : ℝ) : ℂ) +
        ∑ k ∈ Finset.range M, A (k + 1) * g x k) Filter.atTop (nhds (0 + ∑' k : ℕ, A (k + 1) * g x k)) :=
      hrem_zero.add hsum_Ag.hasSum.tendsto_sum_nat
    rw [zero_add] at ht2
    exact tendsto_nhds_unique ht1 ht2
  -- Take limit x_n = 1 + 1 / (n + 1) → 1 using tendsto_tsum_of_dominated_convergence!
  let seq : ℕ → ℝ := fun n => 1 + 1 / ((n : ℝ) + 1)
  have hseq_gt : ∀ n : ℕ, 1 < seq n := fun n => by
    simp only [seq]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hseq_le : ∀ n : ℕ, seq n ≤ 2 := fun n => by
    simp only [seq]
    have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith
  have hseq_R : Filter.Tendsto seq Filter.atTop (nhds (1 : ℝ)) := by
    simpa [seq, one_div] using
      (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hL_lim : Filter.Tendsto (fun n : ℕ => DirichletCharacter.LFunction χ (seq n : ℂ))
      Filter.atTop (nhds (DirichletCharacter.LFunction χ 1)) :=
    ((DirichletCharacter.differentiable_LFunction hχ_ne).continuous.tendsto 1).comp
      ((Complex.continuous_ofReal.tendsto 1).comp hseq_R)
  have htsum_lim : Filter.Tendsto (fun n : ℕ => ∑' k : ℕ, A (k + 1) * g (seq n) k)
      Filter.atTop (nhds (∑' k : ℕ, A (k + 1) * g 1 k)) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun k => ?_)
      (Filter.Eventually.of_forall fun n k => hdom (seq n) (le_of_lt (hseq_gt n)) (hseq_le n) k)
    have hcont : Continuous (fun x : ℝ => A (k + 1) * g x k) := by
      refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
      exact (Continuous.rpow continuous_const continuous_neg (fun _ => Or.inl (by positivity))).sub
        (Continuous.rpow continuous_const continuous_neg (fun _ => Or.inl (by positivity)))
    exact (hcont.tendsto 1).comp hseq_R
  have hL1_tsum : DirichletCharacter.LFunction χ 1 = ∑' k : ℕ, A (k + 1) * g 1 k := by
    have hEq : (fun n : ℕ => DirichletCharacter.LFunction χ (seq n : ℂ)) =
        (fun n : ℕ => ∑' k : ℕ, A (k + 1) * g (seq n) k) :=
      funext fun n => hL_eq_tsum (seq n) (hseq_gt n) (hseq_le n)
    rw [hEq] at hL_lim
    exact tendsto_nhds_unique hL_lim htsum_lim
  -- Evaluate partial sums up to N * p at x = 1!
  have hsum_Ag1 : Summable (fun k : ℕ => A (k + 1) * g 1 k) :=
    Summable.of_norm_bounded hbound_sum (hdom 1 le_rfl (by norm_num))
  have hsub_tendsto : Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N * p), A (k + 1) * g 1 k)
      Filter.atTop (nhds (∑' k : ℕ, A (k + 1) * g 1 k)) := by
    refine (hsum_Ag1.hasSum.tendsto_sum_nat).comp ?_
    exact Filter.tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_right N hp.pos) Filter.tendsto_id
  rw [← hL1_tsum] at hsub_tendsto
  refine hsub_tendsto.congr fun N => ?_
  have hs := hsbp 1 (N * p)
  rw [hA_mul_p N, zero_mul, zero_add] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_eq_mul_inv]
  congr 1
  rw [Real.rpow_neg_one, Complex.ofReal_inv]
  push_cast
  rfl

/-! #### Integral evaluation and positivity of `h p` -/

lemma zetaC_pow_sub_real_im_ne_zero {p : ℕ} (hp : p.Prime) (h3 : 3 < p)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 (p - 1)) (t : ℝ) :
    ((zetaC p) ^ k - (t : ℂ)).im ≠ 0 := by
  simp only [Finset.mem_Icc] at hk
  have hpow : (zetaC p) ^ k = Complex.exp ((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) * Complex.I) := by
    rw [zetaC, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hpow, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.exp_ofReal_mul_I_im]
  set m := (p - 1) / 2
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  by_cases hkm : k ≤ m
  · have hpos : 0 < 2 * Real.pi * (k : ℝ) / (p : ℝ) := by
      apply div_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (by omega)))
        (Nat.cast_pos.mpr hp.pos)
    have hlt : 2 * Real.pi * (k : ℝ) / (p : ℝ) < Real.pi := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
      have h2k : 2 * (k : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 * k < p by omega)
      nlinarith [Real.pi_pos]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt)
  · have hgt : m < k := by omega
    have hshift : Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) =
        -Real.sin (2 * Real.pi * ((p - k : ℕ) : ℝ) / (p : ℝ)) := by
      have heq : 2 * Real.pi * (k : ℝ) / (p : ℝ) =
          2 * Real.pi - 2 * Real.pi * ((p - k : ℕ) : ℝ) / (p : ℝ) := by
        rw [Nat.cast_sub (by omega : k ≤ p)]
        have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp [hpR]; ring
      rw [heq, Real.sin_two_pi_sub]
    rw [hshift]
    have hpos : 0 < 2 * Real.pi * ((p - k : ℕ) : ℝ) / (p : ℝ) := by
      apply div_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (by omega)))
        (Nat.cast_pos.mpr hp.pos)
    have hlt : 2 * Real.pi * ((p - k : ℕ) : ℝ) / (p : ℝ) < Real.pi := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
      have h2pk : 2 * ((p - k : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 * (p - k) < p by omega)
      nlinarith [Real.pi_pos]
    exact neg_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos hlt))

lemma h_pos_of_mod4_eq_3 (p : ℕ) [Fact p.Prime] (h3 : 3 < p) (hmod : p % 4 = 3) :
    1 ≤ h p := by
  have hp : p.Prime := Fact.out
  set m := (p - 1) / 2
  have hp2m : p = 2 * m + 1 := by omega
  have hζ := zetaC_isPrimitiveRoot hp
  have hζ0 : zetaC p ≠ 0 := hζ.ne_zero hp.ne_zero
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  -- Define the partial-fraction integrand f : ℝ → ℂ
  let f : ℝ → ℂ := fun t =>
    (tauC p / (p : ℂ)) * ∑ k ∈ Finset.Icc 1 (p - 1),
      (legendreSym p (k : ℤ) : ℂ) * ((zetaC p) ^ k - (t : ℂ))⁻¹
  have hdenom_ne : ∀ k ∈ Finset.Icc 1 (p - 1), ∀ t : ℝ, (zetaC p) ^ k - (t : ℂ) ≠ 0 := by
    intro k hk t h0
    exact zetaC_pow_sub_real_im_ne_zero hp h3 hk t (by rw [h0]; simp)
  have hdenom_slit : ∀ k ∈ Finset.Icc 1 (p - 1), ∀ t : ℝ, (zetaC p) ^ k - (t : ℂ) ∈ Complex.slitPlane := by
    intro k hk t
    exact Or.inr (zetaC_pow_sub_real_im_ne_zero hp h3 hk t)
  have hf_cont : Continuous f := by
    refine continuous_const.mul (continuous_finsetSum _ fun k hk => continuous_const.mul ?_)
    exact (continuous_const.sub Complex.continuous_ofReal).inv₀ (hdenom_ne k hk)
  -- Step 1: Partial fraction identity (1 - t^p) * f t = P(t)
  have hpf : ∀ t : ℝ, (1 - (t : ℂ) ^ p) * f t =
      ∑ r ∈ Finset.Icc 1 (p - 1), (legendreSym p (r : ℤ) : ℂ) * (t : ℂ) ^ (r - 1) := by
    intro t
    simp only [f]
    rw [mul_left_comm, Finset.mul_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 (p - 1),
        (1 - (t : ℂ) ^ p) * ((legendreSym p (k : ℤ) : ℂ) * ((zetaC p) ^ k - (t : ℂ))⁻¹) =
        (legendreSym p (k : ℤ) : ℂ) * ∑ r ∈ Finset.range p, (zetaC p) ^ (-(k : ℤ) * ((r + 1 : ℕ) : ℤ)) * (t : ℂ) ^ r := by
      intro k hk
      have hne := hdenom_ne k hk t
      have hgeom : (1 - (t : ℂ) ^ p) =
          ((zetaC p) ^ k - (t : ℂ)) * ∑ r ∈ Finset.range p, (zetaC p) ^ (-(k : ℤ) * ((r + 1 : ℕ) : ℤ)) * (t : ℂ) ^ r := by
        have hzk : ((zetaC p) ^ k) ^ p = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
        have hsub_pow := geom_sum₂_mul ((zetaC p) ^ k) (t : ℂ) p
        rw [hzk] at hsub_pow
        have hsum_eq : ∑ r ∈ Finset.range p, ((zetaC p) ^ k) ^ r * (t : ℂ) ^ (p - 1 - r) =
            ∑ r ∈ Finset.range p, (zetaC p) ^ (-(k : ℤ) * ((r + 1 : ℕ) : ℤ)) * (t : ℂ) ^ r := by
          refine Finset.sum_bij (fun r _ => p - 1 - r) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_range] at ha hb; omega
          · intro r hr; simp only [Finset.mem_range] at hr
            exact ⟨p - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
          · intro r hr
            simp only [Finset.mem_range] at hr
            congr 1
            have hexp : (k : ℤ) * (r : ℤ) = -(k : ℤ) * (((p - 1 - r + 1 : ℕ) : ℤ)) + (p : ℤ) * (k : ℤ) := by
              have : p - 1 - r + 1 = p - r := by omega
              rw [this, Nat.cast_sub (by omega : r ≤ p)]; ring
            have hpk1 : (zetaC p) ^ ((p : ℤ) * (k : ℤ)) = 1 := by
              rw [zpow_mul, zpow_natCast, zpow_natCast, hζ.pow_eq_one, one_pow]
            rw [← pow_mul, ← zpow_natCast, show ((k * r : ℕ) : ℤ) = (k : ℤ) * (r : ℤ) by push_cast; rfl,
              hexp, zpow_add₀ hζ0, hpk1, mul_one]
        rw [← hsum_eq, mul_comm, hsub_pow]
      rw [hgeom]
      field_simp [hne]
    rw [Finset.sum_congr rfl hterm]
    have hswap : ∑ k ∈ Finset.Icc 1 (p - 1),
        (legendreSym p (k : ℤ) : ℂ) * ∑ r ∈ Finset.range p, (zetaC p) ^ (-(k : ℤ) * ((r + 1 : ℕ) : ℤ)) * (t : ℂ) ^ r =
        ∑ r ∈ Finset.range p, ∑ k ∈ Finset.Icc 1 (p - 1),
          (legendreSym p (k : ℤ) : ℂ) * ((zetaC p) ^ (-(k : ℤ) * ((r + 1 : ℕ) : ℤ)) * (t : ℂ) ^ r) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ r ∈ Finset.range p,
        ∑ k ∈ Finset.Icc 1 (p - 1), (legendreSym p (k : ℤ) : ℂ) *
          ((zetaC p) ^ (-(k : ℤ) * ((r + 1 : ℕ) : ℤ)) * (t : ℂ) ^ r) =
        (-(legendreSym p ((r + 1 : ℕ) : ℤ) : ℂ) * tauC p) * (t : ℂ) ^ r := by
      intro r _
      have hpull : ∑ k ∈ Finset.Icc 1 (p - 1), (legendreSym p (k : ℤ) : ℂ) *
            ((zetaC p) ^ (-(k : ℤ) * ((r + 1 : ℕ) : ℤ)) * (t : ℂ) ^ r) =
          (∑ k ∈ Finset.Icc 1 (p - 1), (legendreSym p (k : ℤ) : ℂ) *
            (zetaC p) ^ ((-((r + 1 : ℕ) : ℤ)) * (k : ℤ))) * (t : ℂ) ^ r := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have : -(k : ℤ) * ((r + 1 : ℕ) : ℤ) = (-((r + 1 : ℕ) : ℤ)) * (k : ℤ) := by ring
        rw [this]; ring
      rw [hpull, gaussSum_mul_shift p h3 (-((r + 1 : ℕ) : ℤ))]
      have hneg1 : legendreSym p (-1) = -1 := by
        rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four hmod]
      have hleg_neg : legendreSym p (-((r + 1 : ℕ) : ℤ)) = -legendreSym p ((r + 1 : ℕ) : ℤ) := by
        rw [show (-((r + 1 : ℕ) : ℤ)) = (-1) * ((r + 1 : ℕ) : ℤ) by ring, legendreSym.mul, hneg1]; ring
      rw [hleg_neg, Int.cast_neg]
    rw [Finset.sum_congr rfl hinner, Finset.mul_sum]
    have htau_sq : (tauC p) ^ 2 = -(p : ℂ) := by
      rw [gaussSum_sq p h3]
      obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
      change (-1 : ℂ) ^ m * (p : ℂ) = _
      rw [hq, pow_succ, pow_mul]; norm_num
    have hsimp : ∀ r ∈ Finset.range p,
        (tauC p / (p : ℂ)) * ((-(legendreSym p ((r + 1 : ℕ) : ℤ) : ℂ) * tauC p) * (t : ℂ) ^ r) =
        (legendreSym p ((r + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ) ^ r := by
      intro r _
      have h1 : (tauC p / (p : ℂ)) * (-(legendreSym p ((r + 1 : ℕ) : ℤ) : ℂ) * tauC p) =
          (legendreSym p ((r + 1 : ℕ) : ℤ) : ℂ) := by
        have : tauC p * tauC p = -(p : ℂ) := by rw [← sq, htau_sq]
        field_simp [hpC]
        linear_combination -(legendreSym p ((r + 1 : ℕ) : ℤ) : ℂ) * this
      rw [← mul_assoc, h1]
    rw [Finset.sum_congr rfl hsimp]
    have hp1 : p = (p - 1) + 1 := by omega
    rw [show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range hp1,
      Finset.sum_range_succ]
    have hlast : legendreSym p (((p - 1 + 1 : ℕ) : ℤ)) = 0 := by
      rw [← hp1, legendreSym.eq_zero_iff]; simp
    rw [hlast, Int.cast_zero, zero_mul, add_zero]
    refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
    · intro r hr; simp only [Finset.mem_range, Finset.mem_Icc] at hr ⊢; omega
    · intro a _ b _ hab; omega
    · intro r hr; simp only [Finset.mem_Icc] at hr
      exact ⟨r - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro r _; simp
  -- Step 2: For every N, ∫_0^1 (1 - t^(Np)) * f t = ∑_{k < Np} ((k+1)/p) / (k+1)!
  have hint_N : ∀ N : ℕ,
      ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ (N * p)) * f t =
      ∑ k ∈ Finset.range (N * p), (legendreSym p ((k + 1 : ℕ) : ℤ) : ℂ) / ((k + 1 : ℕ) : ℂ) := by
    intro N
    have hpoly : ∀ t : ℝ, (1 - (t : ℂ) ^ (N * p)) * f t =
        ∑ k ∈ Finset.range (N * p), (legendreSym p ((k + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ) ^ k := by
      intro t
      have hgeom : (1 - (t : ℂ) ^ (N * p)) = (1 - (t : ℂ) ^ p) * ∑ q ∈ Finset.range N, ((t : ℂ) ^ p) ^ q := by
        rw [pow_mul', mul_comm (1 - (t : ℂ) ^ p)]
        have hgs := geom_sum_mul ((t : ℂ) ^ p) N
        linear_combination hgs
      rw [hgeom, mul_assoc, mul_comm (∑ q ∈ Finset.range N, ((t : ℂ) ^ p) ^ q), ← mul_assoc, hpf t,
        Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      -- Expand ∑_{q < N} ∑_{r=1}^{p-1} χ(r) t^{qp + r - 1} = ∑_{k < Np} χ(k+1) t^k
      have hsplit_k : ∑ k ∈ Finset.range (N * p), (legendreSym p ((k + 1 : ℕ) : ℤ) : ℂ) * (t : ℂ) ^ k =
          ∑ q ∈ Finset.range N, ∑ r ∈ Finset.range p,
            (legendreSym p (((q * p + r + 1 : ℕ) : ℤ)) : ℂ) * (t : ℂ) ^ (q * p + r) := by
        rw [← Finset.sum_product']
        refine (Finset.sum_bij (fun x _ => x.1 * p + x.2) ?_ ?_ ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_product, Finset.mem_range] at hx ⊢
          nlinarith
        · intro a ha b hb hab
          simp only [Finset.mem_product, Finset.mem_range] at ha hb
          have hq : a.1 = b.1 := by
            have := congrArg (· / p) hab
            rw [mul_comm a.1 p, mul_comm b.1 p, Nat.mul_add_div hp.pos, Nat.mul_add_div hp.pos,
              Nat.div_eq_of_lt ha.2, Nat.div_eq_of_lt hb.2] at this
            omega
          have hr : a.2 = b.2 := by rw [hq] at hab; omega
          exact Prod.ext hq hr
        · intro k hk
          simp only [Finset.mem_range] at hk
          refine ⟨(k / p, k % p), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_range]
            exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt k hp.pos⟩
          · rw [mul_comm]; exact Nat.div_add_mod k p
        · intro x _; rfl
      rw [hsplit_k]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hp1 : p = (p - 1) + 1 := by omega
      rw [show Finset.range p = Finset.range ((p - 1) + 1) from congrArg Finset.range hp1,
        Finset.sum_range_succ]
      have hlast : legendreSym p (((q * p + (p - 1) + 1 : ℕ) : ℤ)) = 0 := by
        rw [legendreSym.eq_zero_iff]
        have : q * p + (p - 1) + 1 = (q + 1) * p := by rw [add_mul, one_mul]; omega
        rw [this]; simp
      rw [hlast, Int.cast_zero, zero_mul, add_zero]
      refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc, Finset.mem_range] at hr ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨r + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro r hr
        simp only [Finset.mem_Icc] at hr
        have hleg_eq : legendreSym p (r : ℤ) = legendreSym p (((q * p + (r - 1) + 1 : ℕ) : ℤ)) := by
          simp only [legendreSym]
          congr 1
          have : q * p + (r - 1) + 1 = q * p + r := by omega
          rw [this]; push_cast; simp
        rw [hleg_eq, ← pow_mul, mul_assoc, ← pow_add]
        congr 2; ring
    simp_rw [hpoly]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
      congr 1
      have hpow_int : ∫ t in (0 : ℝ)..1, (t : ℂ) ^ k = ((∫ t in (0 : ℝ)..1, t ^ k : ℝ) : ℂ) := by
        have := intervalIntegral.integral_ofReal (a := (0 : ℝ)) (b := 1) (μ := MeasureTheory.volume)
          (f := fun t : ℝ => t ^ k)
        simpa using this
      rw [hpow_int, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      push_cast; simp
    · intro k _
      exact (continuous_const.mul (Complex.continuous_ofReal.pow k)).intervalIntegrable 0 1
  -- Step 3: Dominated convergence as N → ∞ gives LFunction (legendreCharC p) 1 = ∫_0^1 f t!
  have hL_eq_int : DirichletCharacter.LFunction (legendreCharC p) 1 = ∫ t in (0 : ℝ)..1, f t := by
    have hcomp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf_cont.continuousOn
    have hint_lim : Filter.Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..1, (1 - (t : ℂ) ^ (N * p)) * f t)
        Filter.atTop (nhds (∫ t in (0 : ℝ)..1, f t)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => 2 * max C 0) ?_ ?_ (intervalIntegrable_const) ?_
      · exact Filter.Eventually.of_forall fun N =>
          ((continuous_const.sub (Complex.continuous_ofReal.pow (N * p))).mul hf_cont).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun N => ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
        have hft : ‖f t‖ ≤ max C 0 := le_trans (hC t ht_mem) (le_max_left C 0)
        have h1t : ‖(1 : ℂ) - (t : ℂ) ^ (N * p)‖ ≤ 2 := by
          calc ‖(1 : ℂ) - (t : ℂ) ^ (N * p)‖ ≤ ‖(1 : ℂ)‖ + ‖(t : ℂ) ^ (N * p)‖ := norm_sub_le _ _
            _ = 1 + |t| ^ (N * p) := by simp [Complex.norm_real]
            _ ≤ 1 + 1 ^ (N * p) := by
              gcongr
              rw [abs_of_nonneg ht_mem.1]; exact ht_mem.2
            _ = 2 := by norm_num
        rw [norm_mul]
        exact mul_le_mul h1t hft (norm_nonneg _) (by norm_num)
      · have hne1 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) := by
          rw [MeasureTheory.ae_iff]
          simp
        filter_upwards [hne1] with t ht1 ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht_lt : t < 1 := lt_of_le_of_ne ht.2 ht1
        have htnn : 0 ≤ t := le_of_lt ht.1
        have ht_pow : Filter.Tendsto (fun N : ℕ => (t : ℂ) ^ (N * p)) Filter.atTop (nhds 0) := by
          have hR : Filter.Tendsto (fun N : ℕ => t ^ (N * p)) Filter.atTop (nhds (0 : ℝ)) := by
            have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one htnn ht_lt
            exact h1.comp (Filter.tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_right N hp.pos) Filter.tendsto_id)
          have hC : Filter.Tendsto (fun N : ℕ => ((t ^ (N * p) : ℝ) : ℂ)) Filter.atTop (nhds 0) :=
            (Complex.continuous_ofReal.tendsto 0).comp hR
          exact hC.congr fun N => by rw [Complex.ofReal_pow]
        simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub ht_pow).mul_const (f t)
    simp_rw [hint_N] at hint_lim
    exact tendsto_nhds_unique (tendsto_partial_sum_LFunction_one p h3) hint_lim
  -- Step 4: Evaluate ∫_0^1 f t via FTC + Complex.log_conj + Schur!
  have hint_eval : ∫ t in (0 : ℝ)..1, f t =
      ((Real.pi / (p : ℝ).sqrt : ℝ) : ℂ) * (h p : ℂ) := by
    simp only [f]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have hterm_int : ∀ k ∈ Finset.Icc 1 (p - 1),
          ∫ t in (0 : ℝ)..1, (legendreSym p (k : ℤ) : ℂ) * ((zetaC p) ^ k - (t : ℂ))⁻¹ =
          (legendreSym p (k : ℤ) : ℂ) * (Complex.log ((zetaC p) ^ k) - Complex.log ((zetaC p) ^ k - 1)) := by
        intro k hk
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => -Complex.log ((zetaC p) ^ k - (s : ℂ))) (((zetaC p) ^ k - (t : ℂ))⁻¹) t := by
          intro t _
          have hsub : HasDerivAt (fun s : ℝ => (zetaC p) ^ k - (s : ℂ)) (-1 : ℂ) t := by
            have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt (x := t)
            simpa using! h1.const_sub ((zetaC p) ^ k)
          have hlog : HasDerivAt (fun s : ℝ => Complex.log ((zetaC p) ^ k - (s : ℂ)))
              ((-1 : ℂ) / ((zetaC p) ^ k - (t : ℂ))) t :=
            hsub.clog_real (hdenom_slit k hk t)
          simpa [neg_div, div_eq_mul_inv] using! hlog.neg
        have hint_cont : IntervalIntegrable (fun t : ℝ => ((zetaC p) ^ k - (t : ℂ))⁻¹) MeasureTheory.volume 0 1 :=
          ((continuous_const.sub Complex.continuous_ofReal).inv₀ (hdenom_ne k hk)).intervalIntegrable 0 1
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cont]
        simp [sub_neg_eq_add]
        ring
      rw [Finset.sum_congr rfl hterm_int]
      -- Pair k and p - k for k ∈ Icc 1 m!
      let L : ℕ → ℂ := fun k => Complex.log ((zetaC p) ^ k) - Complex.log ((zetaC p) ^ k - 1)
      have hIcc_split : Finset.Icc 1 (p - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (p - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (p - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have hL_im : ∀ k ∈ Finset.Icc 1 m,
          (L k).im = Real.pi * (k : ℝ) / (p : ℝ) - Real.pi / 2 ∧
          L (p - k) = starRingEnd ℂ (L k) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hzk : (zetaC p) ^ k = Complex.exp (((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
          rw [zetaC, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have h2pk_pos : 0 < 2 * Real.pi * (k : ℝ) / (p : ℝ) := by
          apply div_pos (mul_pos (mul_pos two_pos Real.pi_pos) (Nat.cast_pos.mpr (by omega)))
            (Nat.cast_pos.mpr hp.pos)
        have h2pk_lt : 2 * Real.pi * (k : ℝ) / (p : ℝ) < Real.pi := by
          rw [div_lt_iff₀ (Nat.cast_pos.mpr hp.pos)]
          have : 2 * (k : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 * k < p by omega)
          nlinarith [Real.pi_pos]
        have hlog1 : Complex.log ((zetaC p) ^ k) = ((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
          rw [hzk, Complex.log_exp]
          · simp; linarith [Real.pi_pos]
          · simp; linarith
        -- Compute Complex.log ((zetaC p)^k - 1) via polar form!
        set alpha : ℝ := Real.pi * (k : ℝ) / (p : ℝ)
        have h2a : 2 * alpha = 2 * Real.pi * (k : ℝ) / (p : ℝ) := by simp only [alpha]; ring
        have halpha_pos : 0 < alpha := by linarith
        have halpha_lt : alpha < Real.pi / 2 := by linarith
        have hsin_pos : 0 < 2 * Real.sin alpha :=
          mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi halpha_pos (by linarith [Real.pi_pos]))
        have hpolar : (zetaC p) ^ k - 1 =
            Complex.exp ((Real.log (2 * Real.sin alpha) : ℂ) + ((Real.pi / 2 + alpha : ℝ) : ℂ) * Complex.I) := by
          rw [hzk, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hsin_pos]
          have hexp_half : Complex.exp (((Real.pi / 2 + alpha : ℝ) : ℂ) * Complex.I) =
              Complex.I * Complex.exp ((alpha : ℂ) * Complex.I) := by
            rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_div, Complex.ofReal_ofNat,
              Complex.exp_pi_div_two_mul_I]
          rw [hexp_half]
          have hsinC : ((Real.sin alpha : ℝ) : ℂ) = Complex.sin (alpha : ℂ) := Complex.ofReal_sin alpha
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat, hsinC, Complex.sin]
          have hexp2 : Complex.exp (((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) =
              Complex.exp ((alpha : ℂ) * Complex.I) * Complex.exp ((alpha : ℂ) * Complex.I) := by
            rw [← Complex.exp_add]; congr 1; simp only [alpha]; push_cast; ring
          have hexp0 : Complex.exp (-(alpha : ℂ) * Complex.I) * Complex.exp ((alpha : ℂ) * Complex.I) = 1 := by
            rw [← Complex.exp_add]; simp
          rw [hexp2]
          have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
          linear_combination -(Complex.exp ((alpha : ℂ) * Complex.I) * Complex.exp (-(alpha : ℂ) * Complex.I) -
            Complex.exp ((alpha : ℂ) * Complex.I) * Complex.exp ((alpha : ℂ) * Complex.I)) * hI2 +
            (by rw [mul_comm]; exact hexp0 : Complex.exp ((alpha : ℂ) * Complex.I) * Complex.exp (-(alpha : ℂ) * Complex.I) = 1)
        have hlog2 : Complex.log ((zetaC p) ^ k - 1) =
            (Real.log (2 * Real.sin alpha) : ℂ) + ((Real.pi / 2 + alpha : ℝ) : ℂ) * Complex.I := by
          rw [hpolar, Complex.log_exp]
          · simp; linarith [Real.pi_pos]
          · simp; linarith
        have him_eq : (L k).im = Real.pi * (k : ℝ) / (p : ℝ) - Real.pi / 2 := by
          simp only [L, hlog1, hlog2, Complex.sub_im, Complex.add_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, alpha]
          ring
        refine ⟨him_eq, ?_⟩
        -- Prove L (p - k) = starRingEnd ℂ (L k) via Complex.log_conj!
        have hconj_z : (zetaC p) ^ (p - k) = starRingEnd ℂ ((zetaC p) ^ k) := by
          rw [hzk, ← Complex.exp_conj, zetaC, ← Complex.exp_nat_mul]
          have h2pi : ((p - k : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) =
              2 * (Real.pi : ℂ) * Complex.I +
                starRingEnd ℂ (((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I) := by
            rw [map_mul, Complex.conj_ofReal, Complex.conj_I, Nat.cast_sub (by omega : k ≤ p)]
            push_cast; field_simp [hpC]; ring
          rw [h2pi, Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
        have harg1 : ((zetaC p) ^ k).arg ≠ Real.pi := by
          intro hpi
          have him0 : ((zetaC p) ^ k).im = 0 := by
            rw [← Complex.norm_mul_sin_arg, hpi, Real.sin_pi, mul_zero]
          have him_pos : 0 < ((zetaC p) ^ k).im := by
            rw [hzk, Complex.exp_ofReal_mul_I_im]
            exact Real.sin_pos_of_pos_of_lt_pi h2pk_pos h2pk_lt
          linarith
        have harg2 : ((zetaC p) ^ k - 1).arg ≠ Real.pi := by
          intro hpi
          have him0 : ((zetaC p) ^ k - 1).im = 0 := by
            rw [← Complex.norm_mul_sin_arg, hpi, Real.sin_pi, mul_zero]
          have him_pos : 0 < ((zetaC p) ^ k - 1).im := by
            rw [Complex.sub_im, Complex.one_im, sub_zero, hzk, Complex.exp_ofReal_mul_I_im]
            exact Real.sin_pos_of_pos_of_lt_pi h2pk_pos h2pk_lt
          linarith
        simp only [L, hconj_z, map_sub, ← Complex.log_conj _ harg1,
          show starRingEnd ℂ ((zetaC p) ^ k) - 1 = starRingEnd ℂ ((zetaC p) ^ k - 1) by simp,
          ← Complex.log_conj _ harg2]
      have hneg1 : legendreSym p (-1) = -1 := by
        rw [legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_three_mod_four hmod]
      have hsymm : ∀ k ∈ Finset.Icc 1 m, legendreSym p ((p - k : ℕ) : ℤ) = -legendreSym p (k : ℤ) := by
        intro k hk
        simp only [Finset.mem_Icc] at hk
        have hcast : (((p - k : ℕ) : ℤ) : ZMod p) = ((-1 * (k : ℤ)) : ZMod p) := by
          rw [Int.cast_natCast, Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]; push_cast; ring
        have h1 : legendreSym p ((p - k : ℕ) : ℤ) = legendreSym p (-1 * (k : ℤ)) := by
          simp only [legendreSym]; congr 1; rw [hcast]; push_cast; rfl
        rw [h1, legendreSym.mul, hneg1, neg_one_mul]
      change (tauC p / (p : ℂ)) * ∑ k ∈ Finset.Icc 1 (p - 1), (legendreSym p (k : ℤ) : ℂ) * L k = _
      rw [hIcc_split, Finset.sum_union hdisj]
      have hsum2 : ∑ k ∈ Finset.Icc (m + 1) (p - 1), (legendreSym p (k : ℤ) : ℂ) * L k =
          ∑ k ∈ Finset.Icc 1 m, -(legendreSym p (k : ℤ) : ℂ) * starRingEnd ℂ (L k) := by
        refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          exact ⟨p - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have hk' : p - k ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
          have hpk : p - (p - k) = k := by omega
          have hs := hsymm (p - k) hk'
          have hL' := (hL_im (p - k) hk').2
          rw [hpk] at hs hL'
          rw [hs, hL', Int.cast_neg]
      rw [hsum2, ← Finset.sum_add_distrib]
      have hpair : ∀ k ∈ Finset.Icc 1 m,
          (legendreSym p (k : ℤ) : ℂ) * L k + -(legendreSym p (k : ℤ) : ℂ) * starRingEnd ℂ (L k) =
          (Complex.I * (Real.pi : ℂ) / (p : ℂ)) *
            (((2 * (k : ℤ) - (p : ℤ)) * legendreSym p (k : ℤ) : ℤ) : ℂ) := by
        intro k hk
        have hsub : L k - starRingEnd ℂ (L k) = 2 * ((L k).im : ℂ) * Complex.I := by
          rw [Complex.sub_conj]; push_cast; rfl
        have h1 : (legendreSym p (k : ℤ) : ℂ) * L k + -(legendreSym p (k : ℤ) : ℂ) * starRingEnd ℂ (L k) =
            (legendreSym p (k : ℤ) : ℂ) * (2 * ((L k).im : ℂ) * Complex.I) := by
          linear_combination (legendreSym p (k : ℤ) : ℂ) * hsub
        rw [h1, (hL_im k hk).1]
        push_cast
        field_simp [hpC]
      rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, ← Int.cast_sum]
      -- Relate ∑_{k=1}^m (2k - p) * χ(k) to T = -(p : ℤ) * h p!
      have hT_eq : ∑ k ∈ Finset.Icc 1 m, (2 * (k : ℤ) - (p : ℤ)) * legendreSym p (k : ℤ) =
          -(p : ℤ) * h p := by
        have hrel := (h_relation_and_divisibility p h3 hmod).2.2.2
        rw [hrel]
        change _ = ∑ k ∈ Finset.Icc 1 (p - 1), (k : ℤ) * legendreSym p (k : ℤ)
        rw [hIcc_split, Finset.sum_union hdisj]
        have hT2 : ∑ k ∈ Finset.Icc (m + 1) (p - 1), (k : ℤ) * legendreSym p (k : ℤ) =
            ∑ k ∈ Finset.Icc 1 m, ((k : ℤ) - (p : ℤ)) * legendreSym p (k : ℤ) := by
          refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
          · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
          · intro k hk; simp only [Finset.mem_Icc] at hk
            exact ⟨p - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            have hk' : p - k ∈ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
            have hpk : p - (p - k) = k := by omega
            have hs := hsymm (p - k) hk'
            rw [hpk] at hs
            rw [hs, show ((k : ℤ)) = (p : ℤ) - ((p - k : ℕ) : ℤ) by rw [Nat.cast_sub (by omega)]; ring]
            ring
        rw [hT2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hT_eq, schur_gaussSum_sign p h3 hmod]
      push_cast
      have hsqrt_ne : ((p : ℝ).sqrt : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)))
      have hsqrt_sq : ((p : ℝ).sqrt : ℂ) ^ 2 = (p : ℂ) := by
        rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
      rw [← hsqrt_sq]
      have hnum : Complex.I * ((p : ℝ).sqrt : ℂ) * (Complex.I * (Real.pi : ℂ)) *
          (-((p : ℝ).sqrt : ℂ) ^ 2 * (h p : ℂ)) =
          (Real.pi : ℂ) * (h p : ℂ) * ((p : ℝ).sqrt : ℂ) ^ 3 := by
        calc Complex.I * ((p : ℝ).sqrt : ℂ) * (Complex.I * (Real.pi : ℂ)) *
              (-((p : ℝ).sqrt : ℂ) ^ 2 * (h p : ℂ))
            = -(Complex.I ^ 2) * (Real.pi : ℂ) * (h p : ℂ) * ((p : ℝ).sqrt : ℂ) ^ 3 := by ring
          _ = (Real.pi : ℂ) * (h p : ℂ) * ((p : ℝ).sqrt : ℂ) ^ 3 := by rw [Complex.I_sq]; ring
      calc (Complex.I * ((p : ℝ).sqrt : ℂ) / ((p : ℝ).sqrt : ℂ) ^ 2) *
              ((Complex.I * (Real.pi : ℂ) / ((p : ℝ).sqrt : ℂ) ^ 2) *
                (-((p : ℝ).sqrt : ℂ) ^ 2 * (h p : ℂ)))
          = (Complex.I * ((p : ℝ).sqrt : ℂ) * (Complex.I * (Real.pi : ℂ)) *
              (-((p : ℝ).sqrt : ℂ) ^ 2 * (h p : ℂ))) / ((p : ℝ).sqrt : ℂ) ^ 4 := by ring
        _ = ((Real.pi : ℂ) * (h p : ℂ) * ((p : ℝ).sqrt : ℂ) ^ 3) / ((p : ℝ).sqrt : ℂ) ^ 4 := by rw [hnum]
        _ = (Real.pi : ℂ) / ((p : ℝ).sqrt : ℂ) * (h p : ℂ) := by field_simp [hsqrt_ne]
    · intro k hk
      exact (continuous_const.mul ((continuous_const.sub Complex.continuous_ofReal).inv₀ (hdenom_ne k hk))).intervalIntegrable 0 1
  -- Step 5: Conclude 1 ≤ h p!
  have hL_pos := (LFunction_legendreCharC_one_pos p h3).1
  rw [hL_eq_int, hint_eval] at hL_pos
  have hre : (((Real.pi / (p : ℝ).sqrt : ℝ) : ℂ) * (h p : ℂ)).re =
      (Real.pi / (p : ℝ).sqrt) * (h p : ℝ) := by
    rw [show (h p : ℂ) = (((h p : ℝ) : ℂ)) from by simp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre] at hL_pos
  have hcoeff_pos : 0 < Real.pi / (p : ℝ).sqrt :=
    div_pos Real.pi_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos))
  have hh_real_pos : (0 : ℝ) < (h p : ℝ) := pos_of_mul_pos_right hL_pos (le_of_lt hcoeff_pos)
  have hh_int_pos : (0 : ℤ) < h p := by exact_mod_cast hh_real_pos
  omega

/-! ### Final Assembly: Full proof of the determinant formulas -/

lemma int_eq_of_pm_one_of_zmod_eq {p : ℕ} [Fact p.Prime] (h3 : 3 < p) {a b : ℤ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hmod : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hne : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination h
      simpa [one_add_one_eq_two] using this
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have := Nat.le_of_dvd (by omega) hd
    omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · rfl
  · exact absurd (by simpa using hmod) hne
  · exact absurd (by simpa using hmod.symm) hne
  · rfl

theorem main_proof : ∀ p : ℕ, (hp : p.Prime) → 3 < p →
    haveI := Fact.mk hp
    (M p).det = (if p % 4 = 1 then (-1) ^ ((p - 1) / 4) else (-1) ^ ((h p - 1) / 2).toNat) ∧
    (Mplus p).det = 2 ^ ((p - 1) / 2) * (M p).det := by
  intro p hp h3
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hM_pm : (M p).det = 1 ∨ (M p).det = -1 := det_M_eq_pm_one p h3
  have hpart1 : (M p).det = if p % 4 = 1 then (-1) ^ ((p - 1) / 4) else (-1) ^ ((h p - 1) / 2).toNat := by
    by_cases h1 : p % 4 = 1
    · rw [if_pos h1]
      have hrhs_pm : ((-1 : ℤ) ^ ((p - 1) / 4)) = 1 ∨ ((-1 : ℤ) ^ ((p - 1) / 4)) = -1 :=
        neg_one_pow_eq_or ℤ ((p - 1) / 4)
      refine int_eq_of_pm_one_of_zmod_eq h3 hM_pm hrhs_pm ?_
      rw [det_M_zmod_mod4_eq_1 p h3 h1]
      push_cast; rfl
    · have hmod3 : p % 4 = 3 := by omega
      rw [if_neg h1]
      have hrhs_pm : ((-1 : ℤ) ^ ((h p - 1) / 2).toNat) = 1 ∨ ((-1 : ℤ) ^ ((h p - 1) / 2).toNat) = -1 :=
        neg_one_pow_eq_or ℤ ((h p - 1) / 2).toNat
      refine int_eq_of_pm_one_of_zmod_eq h3 hM_pm hrhs_pm ?_
      rw [det_M_zmod_mod4_eq_3 p h3 hmod3]
      have hpar := h_mod4_parity p h3 hmod3 (h_pos_of_mod4_eq_3 p h3 hmod3)
      push_cast at hpar ⊢
      exact hpar.symm
  have hpart2 : (Mplus p).det = 2 ^ ((p - 1) / 2) * (M p).det := by
    obtain ⟨k, hk_eq, hk_pm⟩ := det_Mplus_eq_two_pow_mul_pm_one p h3
    rw [hk_eq]
    congr 1
    refine int_eq_of_pm_one_of_zmod_eq h3 hk_pm hM_pm ?_
    have hmod : (2 : ZMod p) ^ ((p - 1) / 2) * (k : ZMod p) =
        (2 : ZMod p) ^ ((p - 1) / 2) * ((M p).det : ZMod p) := by
      have h := det_Mplus_zmod p h3
      rw [hk_eq, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] at h
      exact h
    have h2ne : (2 : ZMod p) ≠ 0 := by
      have h2n : ((2 : ℕ) : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; intro hd; have := Nat.le_of_dvd (by omega) hd; omega
      exact_mod_cast h2n
    exact mul_left_cancel₀ (pow_ne_zero _ h2ne) hmod
  exact ⟨hpart1, hpart2⟩

end Mo310443Proof

theorem OMA.solution : type_of% @OMA.S_mo_310443.main :=
  Mo310443Proof.main_proof

