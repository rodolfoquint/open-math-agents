import Mathlib

/-!
# A base-four prime-square lifting obstruction

The proof uses the Fermat-Euler theorem and multiplicative order modulo z².
There are no unitary-perfect-number assumptions in this arithmetic module.
-/

namespace OrdinarySeedLifting

theorem prime_dvd_exponent_of_square_dvd_four_pow_add_one {z m : ℕ}
    (hz : z.Prime) (hzodd : Odd z) (hsq : z ^ 2 ∣ 4 ^ m + 1)
    (hnw : ¬ Nat.ModEq (z ^ 2) (4 ^ (z - 1)) 1) : z ∣ m := by
  let x : ZMod (z ^ 2) := 4
  have hcop : Nat.Coprime 4 (z ^ 2) := by
    simpa using (hzodd.coprime_two_left.pow_left 2).pow_right 2
  have heuler : x ^ (z * (z - 1)) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient hcop)
    simpa [Nat.totient_prime_pow hz (show 0 < 2 by decide), x] using h
  have hnopow : x ^ (z - 1) ≠ 1 := by
    intro h
    apply hnw
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa [x] using h
  have hzorder : z ∣ orderOf x := by
    by_contra h
    have hco : Nat.Coprime (orderOf x) z := (hz.coprime_iff_not_dvd.mpr h).symm
    have hd := hco.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one heuler)
    exact hnopow (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hzero : x ^ m + 1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (4 ^ m + 1) (z ^ 2)).mpr hsq
    simpa [x] using h
  have hminus : x ^ m = -1 := eq_neg_of_add_eq_zero_left hzero
  have hperiod : x ^ (2 * m) = 1 := by
    rw [Nat.mul_comm 2 m, pow_mul, hminus]
    norm_num
  exact hzodd.coprime_two_right.dvd_of_dvd_mul_left
    (hzorder.trans (orderOf_dvd_of_pow_eq_one hperiod))

end OrdinarySeedLifting

namespace OrdinarySeedLifting

private theorem sieve_condition {z p : ℕ} (hz : z.Prime) (hp : 2 ≤ p) :
    z = p ∨ z % p ≠ 0 := by
  by_cases hd : p ∣ z
  · exact Or.inl (((Nat.dvd_prime hz).mp hd).resolve_left (by omega)).symm
  · exact Or.inr (by simpa [Nat.dvd_iff_mod_eq_zero] using hd)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList0 :
    ∀ i : Fin 100, let z := 0 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89] : List ℕ) := by
  decide

private theorem chunk0 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 0 ≤ z) (hhi : z < 100) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 0 + (z - 0) = z := by omega
  have hm := primeList0 ⟨z - 0, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList1 :
    ∀ i : Fin 100, let z := 100 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197] : List ℕ) := by
  decide

private theorem chunk1 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 100 ≤ z) (hhi : z < 200) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 100 + (z - 100) = z := by omega
  have hm := primeList1 ⟨z - 100, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList2 :
    ∀ i : Fin 100, let z := 200 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([227, 233, 239, 251, 257, 263, 269, 281, 293] : List ℕ) := by
  decide

private theorem chunk2 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 200 ≤ z) (hhi : z < 300) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 200 + (z - 200) = z := by omega
  have hm := primeList2 ⟨z - 200, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList3 :
    ∀ i : Fin 100, let z := 300 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([311, 317, 347, 353, 359, 383, 389] : List ℕ) := by
  decide

private theorem chunk3 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 300 ≤ z) (hhi : z < 400) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 300 + (z - 300) = z := by omega
  have hm := primeList3 ⟨z - 300, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList4 :
    ∀ i : Fin 100, let z := 400 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([401, 419, 431, 443, 449, 461, 467, 479, 491] : List ℕ) := by
  decide

private theorem chunk4 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 400 ≤ z) (hhi : z < 500) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 400 + (z - 400) = z := by omega
  have hm := primeList4 ⟨z - 400, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList5 :
    ∀ i : Fin 100, let z := 500 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([503, 509, 521, 557, 563, 569, 587, 593, 599] : List ℕ) := by
  decide

private theorem chunk5 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 500 ≤ z) (hhi : z < 600) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 500 + (z - 500) = z := by omega
  have hm := primeList5 ⟨z - 500, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList6 :
    ∀ i : Fin 100, let z := 600 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([617, 641, 647, 653, 659, 677, 683] : List ℕ) := by
  decide

private theorem chunk6 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 600 ≤ z) (hhi : z < 700) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 600 + (z - 600) = z := by omega
  have hm := primeList6 ⟨z - 600, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList7 :
    ∀ i : Fin 100, let z := 700 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([701, 719, 743, 761, 773, 797] : List ℕ) := by
  decide

private theorem chunk7 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 700 ≤ z) (hhi : z < 800) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 700 + (z - 700) = z := by omega
  have hm := primeList7 ⟨z - 700, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList8 :
    ∀ i : Fin 100, let z := 800 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([809, 821, 827, 839, 857, 863, 881, 887] : List ℕ) := by
  decide

private theorem chunk8 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 800 ≤ z) (hhi : z < 900) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 800 + (z - 800) = z := by omega
  have hm := primeList8 ⟨z - 800, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList9 :
    ∀ i : Fin 100, let z := 900 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([911, 929, 941, 947, 953, 971, 977, 983] : List ℕ) := by
  decide

private theorem chunk9 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 900 ≤ z) (hhi : z < 1000) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 900 + (z - 900) = z := by omega
  have hm := primeList9 ⟨z - 900, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList10 :
    ∀ i : Fin 100, let z := 1000 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1013, 1019, 1031, 1049, 1061, 1091, 1097] : List ℕ) := by
  decide

private theorem chunk10 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1000 ≤ z) (hhi : z < 1100) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1000 + (z - 1000) = z := by omega
  have hm := primeList10 ⟨z - 1000, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList11 :
    ∀ i : Fin 100, let z := 1100 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1103, 1109, 1151, 1163, 1181, 1187, 1193] : List ℕ) := by
  decide

private theorem chunk11 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1100 ≤ z) (hhi : z < 1200) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1100 + (z - 1100) = z := by omega
  have hm := primeList11 ⟨z - 1100, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList12 :
    ∀ i : Fin 100, let z := 1200 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1217, 1223, 1229, 1259, 1277, 1283, 1289] : List ℕ) := by
  decide

private theorem chunk12 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1200 ≤ z) (hhi : z < 1300) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1200 + (z - 1200) = z := by omega
  have hm := primeList12 ⟨z - 1200, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList13 :
    ∀ i : Fin 100, let z := 1300 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1301, 1307, 1319, 1361, 1367, 1373] : List ℕ) := by
  decide

private theorem chunk13 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1300 ≤ z) (hhi : z < 1400) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1300 + (z - 1300) = z := by omega
  have hm := primeList13 ⟨z - 1300, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList14 :
    ∀ i : Fin 100, let z := 1400 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1409, 1427, 1433, 1439, 1451, 1481, 1487, 1493, 1499] : List ℕ) := by
  decide

private theorem chunk14 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1400 ≤ z) (hhi : z < 1500) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1400 + (z - 1400) = z := by omega
  have hm := primeList14 ⟨z - 1400, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList15 :
    ∀ i : Fin 100, let z := 1500 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1511, 1523, 1553, 1559, 1571, 1583] : List ℕ) := by
  decide

private theorem chunk15 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1500 ≤ z) (hhi : z < 1600) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1500 + (z - 1500) = z := by omega
  have hm := primeList15 ⟨z - 1500, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList16 :
    ∀ i : Fin 100, let z := 1600 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1601, 1607, 1613, 1619, 1637, 1667, 1697] : List ℕ) := by
  decide

private theorem chunk16 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1600 ≤ z) (hhi : z < 1700) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1600 + (z - 1600) = z := by omega
  have hm := primeList16 ⟨z - 1600, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList17 :
    ∀ i : Fin 100, let z := 1700 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1709, 1721, 1733, 1787] : List ℕ) := by
  decide

private theorem chunk17 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1700 ≤ z) (hhi : z < 1800) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1700 + (z - 1700) = z := by omega
  have hm := primeList17 ⟨z - 1700, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList18 :
    ∀ i : Fin 100, let z := 1800 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1811, 1823, 1847, 1871, 1877, 1889] : List ℕ) := by
  decide

private theorem chunk18 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1800 ≤ z) (hhi : z < 1900) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1800 + (z - 1800) = z := by omega
  have hm := primeList18 ⟨z - 1800, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList19 :
    ∀ i : Fin 100, let z := 1900 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([1901, 1907, 1913, 1931, 1949, 1973, 1979, 1997] : List ℕ) := by
  decide

private theorem chunk19 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 1900 ≤ z) (hhi : z < 2000) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 1900 + (z - 1900) = z := by omega
  have hm := primeList19 ⟨z - 1900, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private abbrev primeList20 :
    ∀ i : Fin 100, let z := 2000 + i.val
      7 ≤ z → z % 3 = 2 →
      ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43].all (fun q => decide (z = q ∨ z % q ≠ 0))) = true →
      z ∈ ([2003, 2027, 2039, 2063, 2069, 2081, 2087, 2099] : List ℕ) := by
  decide

private theorem chunk20 {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlo : 2000 ≤ z) (hhi : z < 2100) (hres : z % 3 = 2) :
    (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
  have he : 2000 + (z - 2000) = z := by omega
  have hm := primeList20 ⟨z - 2000, by omega⟩
  dsimp only at hm
  rw [he] at hm
  have hs : ([2, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q => decide (z = q ∨ z % q ≠ 0)) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply decide_eq_true
    apply sieve_condition hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    omega
  have hc := hm h7 hres hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (reduce_mod_char; decide)
theorem four_nonWieferich_lt2100 {z : ℕ} (hz : z.Prime)
    (h7 : 7 ≤ z) (hlt : z < 2100) (hres : z % 3 = 2) :
    ¬ Nat.ModEq (z ^ 2) (4 ^ (z - 1)) 1 := by
  have hpow : (4 : ZMod (z ^ 2)) ^ (z - 1) ≠ 1 := by
    have hquot : z / 100 < 21 := by omega
    interval_cases hq : z / 100
    · exact chunk0 hz h7 (by omega) (by omega) hres
    · exact chunk1 hz h7 (by omega) (by omega) hres
    · exact chunk2 hz h7 (by omega) (by omega) hres
    · exact chunk3 hz h7 (by omega) (by omega) hres
    · exact chunk4 hz h7 (by omega) (by omega) hres
    · exact chunk5 hz h7 (by omega) (by omega) hres
    · exact chunk6 hz h7 (by omega) (by omega) hres
    · exact chunk7 hz h7 (by omega) (by omega) hres
    · exact chunk8 hz h7 (by omega) (by omega) hres
    · exact chunk9 hz h7 (by omega) (by omega) hres
    · exact chunk10 hz h7 (by omega) (by omega) hres
    · exact chunk11 hz h7 (by omega) (by omega) hres
    · exact chunk12 hz h7 (by omega) (by omega) hres
    · exact chunk13 hz h7 (by omega) (by omega) hres
    · exact chunk14 hz h7 (by omega) (by omega) hres
    · exact chunk15 hz h7 (by omega) (by omega) hres
    · exact chunk16 hz h7 (by omega) (by omega) hres
    · exact chunk17 hz h7 (by omega) (by omega) hres
    · exact chunk18 hz h7 (by omega) (by omega) hres
    · exact chunk19 hz h7 (by omega) (by omega) hres
    · exact chunk20 hz h7 (by omega) (by omega) hres
  intro he
  apply hpow
  have hcast := (ZMod.natCast_eq_natCast_iff (4 ^ (z - 1)) 1 (z ^ 2)).mpr he
  simpa using hcast

theorem prime_dvd_exponent_lt2100 {z m : ℕ} (hz : z.Prime)
    (h7 : 7 ≤ z) (hlt : z < 2100) (hres : z % 3 = 2)
    (hsq : z ^ 2 ∣ 4 ^ m + 1) : z ∣ m :=
  prime_dvd_exponent_of_square_dvd_four_pow_add_one hz
    (hz.odd_of_ne_two (by omega)) hsq (four_nonWieferich_lt2100 hz h7 hlt hres)
end OrdinarySeedLifting
