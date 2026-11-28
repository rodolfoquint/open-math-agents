import Mathlib
namespace LowFermatFinite

theorem order_cert {z o : ℕ} (ho : 0 < o)
    (hpow : (4 : ZMod z)^o = 1)
    (hproper : ∀ p ∈ o.primeFactors, (4 : ZMod z)^(o/p) ≠ 1) :
    orderOf (4 : ZMod z) = o :=
  orderOf_eq_of_pow_and_pow_div_prime ho hpow fun p hp hd =>
    hproper p (Nat.mem_primeFactors.mpr ⟨hp,hd,ho.ne'⟩)


theorem order_cert_nat {z o : ℕ} (ho : 0 < o)
    (hpow : 4^o % z = 1 % z)
    (hproper : ∀ p ∈ o.primeFactors, 4^(o/p) % z ≠ 1 % z) :
    orderOf (4 : ZMod z) = o := by
  apply order_cert ho
  · have h := (ZMod.natCast_eq_natCast_iff' (4^o) 1 z).mpr hpow
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h
  · intro p hp he
    apply hproper p hp
    apply (ZMod.natCast_eq_natCast_iff' (4^(o/p)) 1 z).mp
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using he

theorem seed_cast {z m : ℕ} (hd : z ∣ 4^m+1) : (4 : ZMod z)^m = -1 := by
  have h : ((4^m+1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h
  exact eq_neg_of_add_eq_zero_left h

theorem seed_order {z m : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hd : z ∣ 4^m+1) :
    orderOf (4 : ZMod z) ∣ 2*m ∧ ¬ orderOf (4 : ZMod z) ∣ m := by
  let : Fact z.Prime := ⟨hz⟩
  have h := seed_cast hd
  constructor
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm 2 m,pow_mul,h]
    norm_num
  · intro hdvd
    have heq := orderOf_dvd_iff_pow_eq_one.mp hdvd
    rw [h] at heq
    have htwo : (2 : ZMod z) = 0 := by linear_combination -heq
    have : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp htwo
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega

theorem seed_mod_four {z m : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hd : z ∣ 4^m+1) :
    z % 4 = 1 := by
  let : Fact z.Prime := ⟨hz⟩
  have h := seed_cast hd
  have hs : ((2 : ZMod z)^m)^2 = -(1 : ZMod z)^2 := by
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num only [show (2:ZMod z)^2=4 by ring,one_pow]
    exact h
  have hn := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (by norm_num : (1:ZMod z) ≠ 0) hs
  have ho := hz.odd_of_ne_two (by omega)
  have ho2 := Nat.odd_iff.mp ho
  omega

theorem odd_multiple_factor {m d q : ℕ} (hm : Odd m) (hd : d ∣ m)
    (hq : q ∣ 4^d+1) : q ∣ 4^m+1 := by
  obtain ⟨k,rfl⟩ := hd
  have hk : Odd k := (Nat.odd_mul.mp hm).2
  have h := hk.nat_add_dvd_pow_add_pow (4^d) 1
  simp only [one_pow, ← pow_mul] at h
  exact hq.trans h

set_option maxHeartbeats 2000000 in
abbrev prime_cases {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100)
    (hz24 : z % 24 = 17) : z ∈ ({17,41,89,113,137,233,257,281,353,401,449,521,569,593,617,641,761,809,857,881,929,953,977,1049,1097,1193,1217,1289,1361,1409,1433,1481,1553,1601,1697,1721,1889,1913,2081} : Finset ℕ) := by
  let k := z / 24
  have heq : z = 24*k+17 := by dsimp [k]; omega
  have hk : k < 87 := by dsimp [k]; omega
  rw [heq] at hz ⊢
  interval_cases k <;> (first | (norm_num; done) | norm_num at hz)

private abbrev order_17 : orderOf (4 : ZMod 17) = 4 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_41 : orderOf (4 : ZMod 41) = 10 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_89 : orderOf (4 : ZMod 89) = 11 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_113 : orderOf (4 : ZMod 113) = 14 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_137 : orderOf (4 : ZMod 137) = 34 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_233 : orderOf (4 : ZMod 233) = 29 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_257 : orderOf (4 : ZMod 257) = 8 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_281 : orderOf (4 : ZMod 281) = 35 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_353 : orderOf (4 : ZMod 353) = 44 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_401 : orderOf (4 : ZMod 401) = 100 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_449 : orderOf (4 : ZMod 449) = 112 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_521 : orderOf (4 : ZMod 521) = 130 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_569 : orderOf (4 : ZMod 569) = 142 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_593 : orderOf (4 : ZMod 593) = 74 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_617 : orderOf (4 : ZMod 617) = 77 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_641 : orderOf (4 : ZMod 641) = 32 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_761 : orderOf (4 : ZMod 761) = 190 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_809 : orderOf (4 : ZMod 809) = 202 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_857 : orderOf (4 : ZMod 857) = 214 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_881 : orderOf (4 : ZMod 881) = 55 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_929 : orderOf (4 : ZMod 929) = 232 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_953 : orderOf (4 : ZMod 953) = 34 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_977 : orderOf (4 : ZMod 977) = 244 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1049 : orderOf (4 : ZMod 1049) = 131 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1097 : orderOf (4 : ZMod 1097) = 137 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1193 : orderOf (4 : ZMod 1193) = 149 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1217 : orderOf (4 : ZMod 1217) = 76 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1289 : orderOf (4 : ZMod 1289) = 161 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1361 : orderOf (4 : ZMod 1361) = 340 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1409 : orderOf (4 : ZMod 1409) = 352 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1433 : orderOf (4 : ZMod 1433) = 179 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1481 : orderOf (4 : ZMod 1481) = 185 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1553 : orderOf (4 : ZMod 1553) = 97 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1601 : orderOf (4 : ZMod 1601) = 200 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1697 : orderOf (4 : ZMod 1697) = 424 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1721 : orderOf (4 : ZMod 1721) = 215 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1889 : orderOf (4 : ZMod 1889) = 236 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_1913 : orderOf (4 : ZMod 1913) = 239 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

private abbrev order_2081 : orderOf (4 : ZMod 2081) = 520 :=
  order_cert_nat (by decide) (by decide +kernel) (by decide +kernel)

/- This finite certificate has no unitary-perfect premise. The seed constraints
are supplied by the component balance; the divisor-class premise is a separate
Aurifeuillean argument. All finite facts are kernel checked. -/
set_option maxHeartbeats 2000000 in
theorem no_small_second_seed {z m : ℕ} (hz : z.Prime) (h7 : 7 ≤ z)
    (hlt : z < 2100) (hz3 : z % 3 = 2) (hm : Odd m)
    (hzm : z ∣ m) (hzseed : z ∣ 4^m+1)
    (hclass : ∀ d, d ∣ m → d % 8 = 1 ∨ d % 8 = 3)
    (P : Finset ℕ)
    (hmem : ∀ q, q.Prime → q ≠ 2 → q ≠ z → q ∣ 4^m+1 → q ∈ P)
    (hres : ∀ q ∈ P, q % 3 = 2 → q = 5)
    (hfive : ∀ q ∈ P, ¬ 5 ∣ q+1) : False := by
  have hz4 := seed_mod_four hz h7 hzseed
  have hz8 := hclass z hzm
  have hz24 : z % 24 = 17 := by omega
  have hord := seed_order hz h7 hzseed
  have hm2 := Nat.odd_iff.mp hm
  have hcases := prime_cases hz h7 hlt hz24
  simp only [Finset.mem_insert,Finset.mem_singleton] at hcases
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [order_17] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 4).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_41] at hord
    have hh : 5 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hc := hclass 5 hh
    norm_num at hc
  · rw [order_89] at hord
    exact hord.2 ((by decide : Nat.Coprime 11 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_113] at hord
    have hh : 7 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hc := hclass 7 hh
    norm_num at hc
  · rw [order_137] at hord
    have hh : 17 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hq : 953 ∈ P := hmem 953 (by norm_num) (by decide) (by decide)
      (odd_multiple_factor hm hh (by norm_num : 953 ∣ 4^17+1))
    have hc := hres 953 hq (by decide)
    omega
  · rw [order_233] at hord
    exact hord.2 ((by decide : Nat.Coprime 29 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_257] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 8).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_281] at hord
    exact hord.2 ((by decide : Nat.Coprime 35 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_353] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 44).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_401] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 100).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_449] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 112).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_521] at hord
    have hh : 65 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hc := hclass 5 ((by decide : 5 ∣ 65).trans hh)
    norm_num at hc
  · rw [order_569] at hord
    have hh : 71 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hc := hclass 71 hh
    norm_num at hc
  · rw [order_593] at hord
    have hh : 37 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hc := hclass 37 hh
    norm_num at hc
  · rw [order_617] at hord
    exact hord.2 ((by decide : Nat.Coprime 77 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_641] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 32).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_761] at hord
    have hh : 95 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hc := hclass 95 hh
    norm_num at hc
  · rw [order_809] at hord
    have hh : 101 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hc := hclass 101 hh
    norm_num at hc
  · rw [order_857] at hord
    have hh : 107 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hq : 843589 ∈ P := hmem 843589 (by norm_num) (by decide) (by decide)
      (odd_multiple_factor hm hh (by norm_num : 843589 ∣ 4^107+1))
    exact hfive 843589 hq (by norm_num)
  · rw [order_881] at hord
    exact hord.2 ((by decide : Nat.Coprime 55 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_929] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 232).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_953] at hord
    have hh : 17 ∣ m := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hord.1
    have hq : 137 ∈ P := hmem 137 (by norm_num) (by decide) (by decide)
      (odd_multiple_factor hm hh (by norm_num : 137 ∣ 4^17+1))
    have hc := hres 137 hq (by decide)
    omega
  · rw [order_977] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 244).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_1049] at hord
    exact hord.2 ((by decide : Nat.Coprime 131 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_1097] at hord
    exact hord.2 ((by decide : Nat.Coprime 137 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_1193] at hord
    exact hord.2 ((by decide : Nat.Coprime 149 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_1217] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 76).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_1289] at hord
    exact hord.2 ((by decide : Nat.Coprime 161 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_1361] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 340).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_1409] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 352).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_1433] at hord
    exact hord.2 ((by decide : Nat.Coprime 179 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_1481] at hord
    exact hord.2 ((by decide : Nat.Coprime 185 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_1553] at hord
    exact hord.2 ((by decide : Nat.Coprime 97 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_1601] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 200).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_1697] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 424).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_1721] at hord
    exact hord.2 ((by decide : Nat.Coprime 215 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_1889] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 236).trans hord.1
    clear * - hfour hm2
    omega
  · rw [order_1913] at hord
    exact hord.2 ((by decide : Nat.Coprime 239 2).dvd_of_dvd_mul_left hord.1)
  · rw [order_2081] at hord
    have hfour : 4 ∣ 2*m := (by decide : 4 ∣ 520).trans hord.1
    clear * - hfour hm2
    omega
end LowFermatFinite
