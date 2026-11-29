import FiveHalfPrime
import PhysicalFiveOrders

/-!
# Prime factors of the binary half-exponent on the odd sole-five branch

This extends FiveHalfPrime's bound through the primes below 307. The successor
paths and the five Lucas certificates are reused from @adammcarter's registered
reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1 (the exponent-four
branch). The certificate theorem bodies below are copied unchanged. The present
application has odd exponent of 5, and uses its already-proved supplier-gcd
restrictions instead of the exponent-four branch's budget.

The Sophie Germain obstruction is the mechanism used by @leirosario97-debug,
@MattGaiser and #48633; the normalization and supplier restrictions retain the
credits in FiveHalfPrime and PhysicalFiveOrders. All computations are checked
by Lean's kernel; no native decision procedure is used.
-/
namespace FiveHigherHalfCertificates
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

theorem prime_165768537521 : Nat.Prime 165768537521 := by
  refine lucas_primality 165768537521 (3 : ZMod 165768537521) ?_ (fun q hq hd => ?_)
  · rw [show 165768537521 - 1 = 165768537520 from by norm_num]
    reduce_mod_char
  · have e : 165768537521 - 1 = [2 ^ 4, 5 ^ 1, 47 ^ 1, 2887 ^ 1, 15271 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 2 = 82884268760 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 82884268760 = ((165768537520 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 5 = 33153707504 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 33153707504 = ((68616265392 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 47 = 3526990160 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 3526990160 = ((165734983089 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 2887 = 57418960 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 57418960 = ((6910349427 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (165768537521 - 1) / 15271 = 10855120 from by norm_num]
      have h2 : (3 : ZMod 165768537521) ^ 10855120 = ((78255376458 : ℕ) : ZMod 165768537521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_111349165273 : Nat.Prime 111349165273 := by
  refine lucas_primality 111349165273 (5 : ZMod 111349165273) ?_ (fun q hq hd => ?_)
  · rw [show 111349165273 - 1 = 111349165272 from by norm_num]
    reduce_mod_char
  · have e : 111349165273 - 1 = [2 ^ 3, 3 ^ 1, 47 ^ 1, 61 ^ 1, 331 ^ 1, 4889 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 2 = 55674582636 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 55674582636 = ((111349165272 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 3 = 37116388424 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 37116388424 = ((7856549744 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 47 = 2369131176 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 2369131176 = ((38427371436 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 61 = 1825396152 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 1825396152 = ((49501409043 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 331 = 336402312 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 336402312 = ((59967842494 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (111349165273 - 1) / 4889 = 22775448 from by norm_num]
      have h2 : (5 : ZMod 111349165273) ^ 22775448 = ((99894084218 : ℕ) : ZMod 111349165273) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_35273039401 : Nat.Prime 35273039401 := by
  refine lucas_primality 35273039401 (7 : ZMod 35273039401) ?_ (fun q hq hd => ?_)
  · rw [show 35273039401 - 1 = 35273039400 from by norm_num]
    reduce_mod_char
  · have e : 35273039401 - 1 = [2 ^ 3, 3 ^ 2, 5 ^ 2, 47 ^ 1, 293 ^ 1, 1423 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 2 = 17636519700 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 17636519700 = ((35273039400 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 3 = 11757679800 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 11757679800 = ((1938854662 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 5 = 7054607880 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 7054607880 = ((16501366997 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 47 = 750490200 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 750490200 = ((32947296022 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 293 = 120385800 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 120385800 = ((30389128695 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (35273039401 - 1) / 1423 = 24787800 from by norm_num]
      have h2 : (7 : ZMod 35273039401) ^ 24787800 = ((23232391361 : ℕ) : ZMod 35273039401) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_47392381 : Nat.Prime 47392381 := by
  refine lucas_primality 47392381 (6 : ZMod 47392381) ?_ (fun q hq hd => ?_)
  · rw [show 47392381 - 1 = 47392380 from by norm_num]
    reduce_mod_char
  · have e : 47392381 - 1 = [2 ^ 2, 3 ^ 2, 5 ^ 1, 7 ^ 1, 29 ^ 1, 1297 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 2 = 23696190 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 23696190 = ((47392380 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 3 = 15797460 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 15797460 = ((38384718 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 5 = 9478476 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 9478476 = ((2097136 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 7 = 6770340 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 6770340 = ((33554176 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 29 = 1634220 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 1634220 = ((5715218 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (47392381 - 1) / 1297 = 36540 from by norm_num]
      have h2 : (6 : ZMod 47392381) ^ 36540 = ((20910961 : ℕ) : ZMod 47392381) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 : Nat.Prime 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 := by
  refine lucas_primality 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ?_ (fun q hq hd => ?_)
  · rw [show 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1 = 3108270227561166513471139050917630250627849827446163307471742778796333223910258298060 from by norm_num]
    reduce_mod_char
  · have e : 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1 = [2 ^ 2, 3 ^ 3, 5 ^ 1, 11 ^ 1, 29 ^ 1, 31 ^ 1, 41 ^ 1, 43 ^ 1, 71 ^ 1, 113 ^ 1, 127 ^ 1, 281 ^ 1, 283 ^ 1, 86171 ^ 1, 122921 ^ 1, 1681003 ^ 1, 7416361 ^ 1, 47392381 ^ 1, 35273039401 ^ 1, 111349165273 ^ 1, 165768537521 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 2 = 1554135113780583256735569525458815125313924913723081653735871389398166611955129149030 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 1554135113780583256735569525458815125313924913723081653735871389398166611955129149030 = ((3108270227561166513471139050917630250627849827446163307471742778796333223910258298060 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 3 = 1036090075853722171157046350305876750209283275815387769157247592932111074636752766020 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 1036090075853722171157046350305876750209283275815387769157247592932111074636752766020 = ((1624295524397438571025077178355624354533850035686145030260033517028515186367929177728 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 5 = 621654045512233302694227810183526050125569965489232661494348555759266644782051659612 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 621654045512233302694227810183526050125569965489232661494348555759266644782051659612 = ((355263815384500737043037120554460572994367294553603465379477927536216340780870184812 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 11 = 282570020687378773951921731901602750057077257040560300679249343526939383991841663460 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 282570020687378773951921731901602750057077257040560300679249343526939383991841663460 = ((1455976479777143154163911357064331242899381228710736320554868536687744121017727286987 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 29 = 107181731984867810809349622445435525883718959567109079567991130303321835307250286140 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 107181731984867810809349622445435525883718959567109079567991130303321835307250286140 = ((2355454157590972419038028462352658561968470222414610509029671607537255439999609695368 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 31 = 100266781534231177853907711319923556471866123466005267982959444477301071739040590260 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 100266781534231177853907711319923556471866123466005267982959444477301071739040590260 = ((1942485816217599674589917280191030882738231027933524555643834203715927992881869450268 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 41 = 75811468964906500328564367095551957332386581157223495304188848263325200583177031660 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 75811468964906500328564367095551957332386581157223495304188848263325200583177031660 = ((3091022279103325077104154889648416831819434584881391632912097775929543921764439612463 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 43 = 72285354129329453801654396532968145363438368080143332731900994855728679625819960420 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 72285354129329453801654396532968145363438368080143332731900994855728679625819960420 = ((2821905211872529760147298395190241162770353924882902457839261308979883033757501183720 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 71 = 43778453909312204415086465505882116206026053907692440950306236321075115829721947860 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 43778453909312204415086465505882116206026053907692440950306236321075115829721947860 = ((1961946002776350008396003929748440405313659656919421332373818355980752928036519693909 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 113 = 27506816173107668260806540273607347350688936526072241659041971493772860388586356620 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 27506816173107668260806540273607347350688936526072241659041971493772860388586356620 = ((397849994001403940266928261163794960799257558427878132282697081117358118312770256429 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 127 = 24474568720954067035205819298564017721479132499576089035210573061388450581970537780 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 24474568720954067035205819298564017721479132499576089035210573061388450581970537780 = ((801500478584483985962039620577319066272940101006184229390349080947243096692424504635 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 281 = 11061459884559311435840352494368790927501244937530830275700152237709370903595225260 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 11061459884559311435840352494368790927501244937530830275700152237709370903595225260 = ((1953505115993934431062456738288735591580440801587320320521315720671774620371948197758 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 283 = 10983287023184333969862682158719541521653179602283262570571529253697290543852502820 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 10983287023184333969862682158719541521653179602283262570571529253697290543852502820 = ((13803492693581127574869511724554050904902212992580615968803948851101696 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 86171 = 36070954585198808340058013147319054561602509283241035934035148469860315232621860 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 36070954585198808340058013147319054561602509283241035934035148469860315232621860 = ((1963940984112146566317692075822464749889420664720590685522316493922513673646660928103 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 122921 = 25286730725922881472418374817302415784348075816550168868393055529944706143866860 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 25286730725922881472418374817302415784348075816550168868393055529944706143866860 = ((1499236324644780901446889108923263918629550579091605368920872583940849824244475967198 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 1681003 = 1849056918733141174329337336648197683542414753243250194956072522652448106226020 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 1849056918733141174329337336648197683542414753243250194956072522652448106226020 = ((682977388302713690273557954217138355638403291580365626765324313836596246973047284682 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 7416361 = 419109887930369963580675084575525685794940379445682769146720713675660236052460 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 419109887930369963580675084575525685794940379445682769146720713675660236052460 = ((1792288446590269228231932813821105715777270557345179609756424360735486063603454752258 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_47392381).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 47392381 = 65585863423092553916443637869083434542523825241997512373808414031705501859260 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 65585863423092553916443637869083434542523825241997512373808414031705501859260 = ((1701846883194901050544194396792679985062858396969335498234263051459623769585001898752 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_35273039401).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 35273039401 = 88120283376346814901774306299667953885714251025400693325178608948316334060 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 88120283376346814901774306299667953885714251025400693325178608948316334060 = ((2820640605379935365240639091781822494861035778042851928411456526971282570059960614724 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_111349165273).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 111349165273 = 27914625313449578206530818623873082176327935582710807875314486901051106220 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 27914625313449578206530818623873082176327935582710807875314486901051106220 = ((3034600809441094655453898181227006986447462106752176441768678731510720644796545097050 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_165768537521).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 - 1) / 165768537521 = 18750664474960470466218411145281676968266276772289020739256225526342430860 from by norm_num]
      have h2 : (7 : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) ^ 18750664474960470466218411145281676968266276772289020739256225526342430860 = ((1110787607507755195258444811761485688573916043954421340154106035510245438456205088607 : ℕ) : ZMod 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

end FiveHigherHalfCertificates

namespace Erdos1052FiveOrders
open Finset SoleFiveForcing
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
set_option exponentiation.threshold 1024 in
theorem normalized_higher_half_prime {t e : ℕ} {P : Finset ℕ} (ht : Odd t) (he : Odd e)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^(2*t)+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(2*t+1)*5^e*∏ p ∈ P,p)
    (h13source : (∀ p ∈ P, ¬ 13 ∣ p+1) → False)
    (hp13 : 13 ∈ P) (hp37 : 37 ∈ P) (hp61 : 61 ∈ P) (hp73 : 73 ∈ P)
    {d : ℕ} (hd : d.Prime) (hdt : d ∣ t) : 307 ≤ d := by
  have hk := prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 5)
  obtain ⟨child,seed,_,closedS,_,_,_,_⟩ := facts hP hk E
  have prof := (normalized_supplier_gcd he hP E hp13 hp37 hp61 hp73).2.2.2
  have hfour : 2^(2*t) = 4^t := by rw [pow_mul]; rfl
  have root {q : ℕ} (prime : q.Prime) (h2 : q ≠ 2) (h5 : q ∉ ({5} : Finset ℕ))
      (hit : q ∣ 4^d+1) : q ∈ P := by
    apply seed q prime h2 h5
    rw [hfour]
    exact odd_multiple_lift ht hdt hit
  have blocked (q : ℕ) (hm : q ∈ P) (h : Nat.gcd 457653 (q+1) ≠ successorGcd q) : False :=
    h (prof q hm)
  have badDivisor (w : ℕ) (hw : w ∣ 4^d+1) (h3 : w % 3 = 2) (h5 : ¬ 5 ∣ w) : False := by
    obtain ⟨q,hq,hqw,hq3⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R2.exists_prime_dvd_mod3_two w h3
    have hq2 : q ≠ 2 := by
      rintro rfl
      have hdpos := hd.pos
      have h2pow : 2 ∣ 4^d := dvd_pow (by decide : 2 ∣ 4) hdpos.ne'
      have h2succ := hqw.trans hw
      omega
    have hq5 : q ∉ ({5} : Finset ℕ) := by
      simpa only [mem_singleton] using (fun eq => h5 (eq ▸ hqw) : q ≠ 5)
    have hm := root hq hq2 hq5 (hqw.trans hw)
    have hcl := (facts hP hk E).2.2.2.2.2.2.2
    have hc : 3 ∣ 1+5^e := by
      rw [add_comm 1]
      exact odd_multiple_lift (b:=5) (d:=1) he (one_dvd _) (by decide)
    exact hcl 3 Nat.prime_three (by decide) (by decide) hc q hm (by omega)
  have previous : 211 ≤ d := normalized_half_prime ht he hP E h13source hp13 hp37 hp61 hp73 hd hdt
  by_contra! small
  have table : ∀ k ∈ Ico 211 307, k.Prime → k ∈ ([211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293] : List ℕ) := by decide
  have member := table d (mem_Ico.mpr ⟨previous, small⟩) hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hroot : 95110361 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,false,true,false,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^223-2^112+1) (by decide) (by decide) (by decide)
  · have hroot : 5449 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,true,false,false,false,true,true] (by decide) (by decide))
    have h1 : 109 ∈ P := child _ (by norm_num) (by decide) (by decide) _ hroot (by decide)
    have h2 : 11 ∈ P := child _ (by norm_num) (by decide) (by decide) _ h1 (by decide)
    exact blocked _ h2 (by decide)
  · exact badDivisor (2^229+2^115+1) (by decide) (by decide) (by decide)
  · have hroot : 30757 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,true,false,true,false,false,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · exact badDivisor (2^239-2^120+1) (by decide) (by decide) (by decide)
  · have hroot : 15594629 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,true,true,false,false,false,true] (by decide) (by decide))
    have h1 : 251 ∈ P := child _ (by norm_num) (by decide) (by decide) _ hroot (by decide)
    exact blocked _ h1 (by decide)
  · have hroot : 5021 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,true,true,true,true,false,true,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · have hroot : 28564009 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,false,false,false,false,false,true] (by decide) (by decide))
    have h1 : 71 ∈ P := child _ (by norm_num) (by decide) (by decide) _ hroot (by decide)
    exact blocked _ h1 (by decide)
  · exact badDivisor (2^263-2^132+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^269+2^135+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^271-2^136+1) (by decide) (by decide) (by decide)
  · exact badDivisor (2^277+2^139+1) (by decide) (by decide) (by decide)
  · have hroot : 3373 ∈ P := root (by norm_num) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,false,true,true,false,false,true] (by decide) (by decide))
    exact blocked _ hroot (by decide)
  · have hroot : 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 ∈ P := root (FiveHigherHalfCertificates.prime_3108270227561166513471139050917630250627849827446163307471742778796333223910258298061) (by decide) (by decide) (by
      rw [add_comm]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R2.binary_certificate
        [true,false,false,false,true,true,false,true,true] (by decide) (by decide))
    have h1 : 449 ∈ P := child _ (by norm_num) (by decide) (by decide) _ hroot (by decide)
    exact blocked _ h1 (by decide)
  · exact badDivisor (2^293+2^147+1) (by decide) (by decide) (by decide)

theorem physical_higher_half_prime_bound {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=5) (he : Odd (n.factorization 5)) :
    let a := padicValNat 2 n
    614 ≤ a ∧ ∀ d, d.Prime → d ∣ a/2 → 307 ≤ d := by
  obtain ⟨eb,am⟩ := SoleFiveParameters.parameters hn hS he
  have e2 : 2 ≤ n.factorization 5 := by omega
  obtain ⟨hP,_,E⟩ := setup hn hS
  have ab := five_small_dyadic hP he e2 am E
  obtain ⟨hs,_,_,p13,_,_,p37,p61,p73,_,_⟩ := forced_support hn hS he ab eb
  let t := padicValNat 2 n / 2
  have ha : padicValNat 2 n = 2*t := by dsimp [t]; omega
  have ht : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have hpos : 1 < t := by omega
  have E' := E
  rw [ha] at E'
  have hpr : ∀ d, d.Prime → d ∣ t → 307 ≤ d := fun _ hd hdt =>
    normalized_higher_half_prime ht he hP E' hs p13 p37 p61 p73 hd hdt
  have hm := hpr t.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd t)
  have lower := Nat.le_of_dvd (by omega : 0<t) (Nat.minFac_dvd t)
  exact ⟨by omega,hpr⟩

end Erdos1052FiveOrders
