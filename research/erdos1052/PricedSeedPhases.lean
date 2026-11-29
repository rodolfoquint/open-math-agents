import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1

/-!
# Excluding exponent progressions in the thick off-seed branch

For each of the 237 listed half-periods c, the exponent of 2 cannot be an
odd multiple of c under the hypotheses in omit_record. For 212 entries,
the admissibility product prevents a specified group of two to six seed
primes from being repeated together with the off-seed prime r. The other
25 entries already require seven distinct repeated seed primes besides r.

The balance and simple-donor rules are from @adammcarter's registered
ancestors, and residue-two forcing is from @AlfredMelson's #48008.
The threshold and all numerical comparisons are exact rational or integer
inequalities. All witnesses and their primality proofs are present below.
-/

/-
# Occupied donors and square-successor obstructions for seed primes

The balance, unique-donor and square-exclusion facts are @adammcarter's
registered ancestor machinery. The admissible-kernel floor is the registered
`adm_ge_2100`, and residue-two seed forcing is @AlfredMelson's #48008
`NovemberThickFermat.seed_mem`. The forbidden-prime branch follows the
previous SeedSuccessorSupport argument. All criteria below share one finite
seed-prime budget; they are not counted as separate allowances.

Only the canonical #48008 parent is imported. These are necessary conditions
under the displayed physical hypotheses, not a uniform exponent bound.
-/
namespace ThickSeedCapacity

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H3_R1.NovemberThickFermat (seed_mem)

private theorem seed_ne_two {a q : ℕ} (ha : 0<a) (hd : q∣2^a+1) : q≠2 := by
  intro eq
  subst q
  have hpow : 2∣2^a := dvd_pow_self 2 ha.ne'
  exact (by decide : ¬2∣1) ((Nat.dvd_add_right hpow).mp hd)

/-- A simple odd receiver cannot have two distinct simple donors. -/
theorem seed_mem_of_simple_donor {n q c d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ha : 0<padicValNat 2 n) (hq : q.Prime) (hseed : q∣2^(padicValNat 2 n)+1)
    (hc : c.Prime) (hc2 : c≠2) (hcS : c∉S)
    (hd : d.Prime) (hd2 : d≠2) (hdn : d∣n) (hdS : d∉S)
    (hne : q≠d) (hcd : c∣d+1) (hcq : c∣q+1) : q∈S := by
  by_contra outside
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS (dvd_of_one_le_padicValNat ha)
  obtain ⟨_,seed,unique,_,_,_,_,_⟩ := facts hP hK E
  have qP := seed q hq (seed_ne_two ha hseed) outside hseed
  have dP := (hmem d).mpr ⟨hd,hd2,hdn,hdS⟩
  exact hne (unique c hc hc2 hcS q qP d dP hcq hcd)

/-- A simple seed prime cannot spend a square of an odd prime outside the kernel. -/
theorem seed_mem_of_square_successor {n q c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ha : 0<padicValNat 2 n) (hq : q.Prime) (hseed : q∣2^(padicValNat 2 n)+1)
    (hc : c.Prime) (hc2 : c≠2) (hcS : c∉S) (hsquare : c^2∣q+1) : q∈S := by
  by_contra outside
  obtain ⟨K,K',P,hP,hK,_,_,E,_⟩ := setup7 hn hS (dvd_of_one_le_padicValNat ha)
  obtain ⟨_,seed,_,_,_,square,_,_⟩ := facts hP hK E
  have qP := seed q hq (seed_ne_two ha hseed) outside hseed
  exact square c hc hc2 hcS q qP (by simpa only [pow_two] using hsquare)

/-- This includes forbidden successor primes regardless of their size. -/
theorem seed_mem_of_absent_successor {n q c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ha : 0<padicValNat 2 n) (hq : q.Prime) (hseed : q∣2^(padicValNat 2 n)+1)
    (hc : c.Prime) (hc2 : c≠2) (hcn : ¬c∣n) (hcq : c∣q+1) : q∈S := by
  by_contra outside
  have hcS : c∉S := fun hm => hcn ((dvd_pow_self c (by decide : 2≠0)).trans ((hS c).mp hm).2.2)
  obtain ⟨K,K',P,hP,hK,_,_,E,hmem⟩ := setup7 hn hS (dvd_of_one_le_padicValNat ha)
  obtain ⟨closed,seed,_,_,_,_,_,_⟩ := facts hP hK E
  have qP := seed q hq (seed_ne_two ha hseed) outside hseed
  exact hcn ((hmem c).mp (closed c hc hc2 hcS q qP hcq)).2.2.1

/-- The canonical admissibility hypotheses, without extra physical assumptions, imply this floor. -/
theorem kernel_floor {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097) :
    ∀ z∈S,2100≤z :=
  adm_ge_2100 (fun z hz => ⟨((hS z).mp hz).1,hadm z hz⟩) fat

/-- The donors of 5,7,31,223 are already occupied by 19,223,991,1783. -/
theorem seed_mem_of_occupied_small {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ker : ∀ z∈S,2100≤z)
    (h19 : 19∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 0<padicValNat 2 n) (hq : q.Prime) (hseed : q∣2^(padicValNat 2 n)+1)
    (hlarge : 1899<q) (occupied : 5∣q+1 ∨ 7∣q+1 ∨ 31∣q+1 ∨ 223∣q+1) : q∈S := by
  have out {c : ℕ} (hc : c<2100) : c∉S := fun hm => (not_le_of_gt hc) (ker c hm)
  have neq {d : ℕ} (hd : d<1899) : q≠d := ne_of_gt (lt_trans hd hlarge)
  rcases occupied with h|h|h|h
  · exact seed_mem_of_simple_donor hn hS ha hq hseed (by norm_num : Nat.Prime 5)
      (by decide) (out (by decide)) (by norm_num : Nat.Prime 19) (by decide) h19
      (out (by decide)) (neq (by decide)) (by decide) h
  · exact seed_mem_of_simple_donor hn hS ha hq hseed (by norm_num : Nat.Prime 7)
      (by decide) (out (by decide)) (by norm_num : Nat.Prime 223) (by decide) h223
      (out (by decide)) (neq (by decide)) (by decide) h
  · exact seed_mem_of_simple_donor hn hS ha hq hseed (by norm_num : Nat.Prime 31)
      (by decide) (out (by decide)) (by norm_num : Nat.Prime 991) (by decide) h991
      (out (by decide)) (neq (by decide)) (by decide) h
  · exact seed_mem_of_simple_donor hn hS ha hq hseed (by norm_num : Nat.Prime 223)
      (by decide) (out (by decide)) (by norm_num : Nat.Prime 1783) (by decide) h1783
      (out (by decide)) (neq (by decide)) (by decide) h

/-- Squares below the admissible-kernel floor need no explicit nonmembership premise. -/
theorem seed_mem_of_small_square {n q c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ker : ∀ z∈S,2100≤z)
    (ha : 0<padicValNat 2 n) (hq : q.Prime) (hseed : q∣2^(padicValNat 2 n)+1)
    (hc : c.Prime) (hc2 : c≠2) (hsmall : c<2100) (hsquare : c^2∣q+1) : q∈S :=
  seed_mem_of_square_successor hn hS ha hq hseed hc hc2
    (fun hm => (not_le_of_gt hsmall) (ker c hm)) hsquare

/-- All four obstruction types force membership in the same repeated-prime set. -/
theorem seed_mem_of_combined {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097)
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 0<padicValNat 2 n) (h4 : 4∣padicValNat 2 n)
    (hq : q.Prime) (hseed : q∣2^(padicValNat 2 n)+1)
    (ob : q%3=2 ∨
      (∃ c : ℕ,c.Prime ∧ c≠2 ∧ ¬c∣n ∧ c∣q+1) ∨
      (1899<q ∧ (5∣q+1 ∨ 7∣q+1 ∨ 31∣q+1 ∨ 223∣q+1)) ∨
      (∃ c : ℕ,c.Prime ∧ c≠2 ∧ c∉S ∧ c^2∣q+1)) : q∈S := by
  rcases ob with hm|⟨c,hc,hc2,hcn,hcq⟩|⟨hlarge,hocc⟩|⟨c,hc,hc2,hcout,hcsq⟩
  · exact seed_mem hn hS (fun z hz => (hadm z hz).1) h5 ha h4 q hq hm hseed
  · exact seed_mem_of_absent_successor hn hS ha hq hseed hc hc2 hcn hcq
  · exact seed_mem_of_occupied_small hn hS (kernel_floor hS hadm fat)
      h19 h223 h991 h1783 ha hq hseed hlarge hocc
  · exact seed_mem_of_square_successor hn hS ha hq hseed hc hc2 hcout hcsq

/-- A single off-seed kernel member reserves one slot across the union of all criteria. -/
theorem combined_card {n r : ℕ} {S Q : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097)
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 0<padicValNat 2 n) (h4 : 4∣padicValNat 2 n)
    (hr : r∈S) (hoff : ¬r∣2^(padicValNat 2 n)+1)
    (hQ : ∀ q∈Q,q.Prime ∧ q∣2^(padicValNat 2 n)+1 ∧
      (q%3=2 ∨ (∃ c : ℕ,c.Prime ∧ c≠2 ∧ ¬c∣n ∧ c∣q+1) ∨
       (1899<q ∧ (5∣q+1 ∨ 7∣q+1 ∨ 31∣q+1 ∨ 223∣q+1)) ∨
       (∃ c : ℕ,c.Prime ∧ c≠2 ∧ c∉S ∧ c^2∣q+1))) : Q.card+1≤S.card := by
  have sub : Q⊆S.erase r := by
    intro q hq
    obtain ⟨qp,qd,qob⟩ := hQ q hq
    exact Finset.mem_erase.mpr ⟨fun eq => hoff (eq ▸ qd),
      seed_mem_of_combined hn hS hadm fat h5 h19 h223 h991 h1783 ha h4 qp qd qob⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hr] at count
  have pos := Finset.card_pos.mpr ⟨r,hr⟩
  clear * - count pos
  omega

/-- In the seven-prime branch there are at most six distinct obstructed seed primes in total. -/
theorem combined_card_le_six {n r : ℕ} {S Q : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (hadm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097)
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 0<padicValNat 2 n) (h4 : 4∣padicValNat 2 n)
    (hr : r∈S) (hoff : ¬r∣2^(padicValNat 2 n)+1) (hcard : S.card≤7)
    (hQ : ∀ q∈Q,q.Prime ∧ q∣2^(padicValNat 2 n)+1 ∧
      (q%3=2 ∨ (∃ c : ℕ,c.Prime ∧ c≠2 ∧ ¬c∣n ∧ c∣q+1) ∨
       (1899<q ∧ (5∣q+1 ∨ 7∣q+1 ∨ 31∣q+1 ∨ 223∣q+1)) ∨
       (∃ c : ℕ,c.Prime ∧ c≠2 ∧ c∉S ∧ c^2∣q+1))) : Q.card≤6 := by
  have count := combined_card hn hS hadm fat h5 h19 h223 h991 h1783 ha h4 hr hoff hQ
  clear * - count hcard
  omega

end ThickSeedCapacity

/-
Quantitative partial products for the admissibility condition of PR #48008.

The monotonicity and omitted-factor comparison follow the public ancestor
`OMA.R_Erdos1052_erdos_1052_R1_H2_R1.admissible_of_subset`.  The additional
reserved factor records a known member r outside the selected subset Q, using
only an upper bound R on r.  In particular, R need not be prime or belong to S.
No unitary-perfect-number or prime hypothesis is used by these inequalities.
-/

namespace Erdos1052PartialProduct

theorem partial_product_le {S Q : Finset ℕ} {h : ℕ}
    (hQ : Q ⊆ S) (hh : h ≤ S.card)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z) :
    (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ)))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
  have hc : (h : ℚ) ≤ S.card := by exact_mod_cast hh
  calc
    (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ))))
        ≤ ∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
      refine Finset.prod_le_prod (fun z hz => ?_) (fun z hz => ?_)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQ hz)
        exact div_nonneg (by positivity) (by linarith)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQ hz)
        exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
    _ ≤ ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
      refine Finset.prod_le_prod_of_subset_of_one_le hQ (fun z hz => ?_) (fun z hz _ => ?_)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQ hz)
        exact div_nonneg (by positivity) (by linarith)
      · have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z hz
        rw [le_div_iff₀ (by linarith)]
        have : (0 : ℚ) ≤ S.card := by positivity
        linarith

theorem partial_with_reserved_le {S Q : Finset ℕ} {r R h : ℕ}
    (hQ : Q ⊆ S.erase r) (hr : r ∈ S) (hrR : r ≤ R) (hh : h ≤ S.card)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z) :
    (((R : ℚ) + 1) / ((R : ℚ) - 2 - (h : ℚ))) *
        (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ)))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
  have hrQ : r ∉ Q := fun h => (Finset.mem_erase.mp (hQ h)).1 rfl
  have hQS : Q ⊆ S := fun z hz => Finset.mem_of_mem_erase (hQ hz)
  have hiS : insert r Q ⊆ S := Finset.insert_subset hr hQS
  have hc : (h : ℚ) ≤ S.card := by exact_mod_cast hh
  have hrf : (S.card : ℚ) + 3 ≤ r := by exact_mod_cast hfloor r hr
  have hR : (r : ℚ) ≤ R := by exact_mod_cast hrR
  have hrden : 0 < (r : ℚ) - 2 - h := by linarith
  have hRden : 0 < (R : ℚ) - 2 - h := by linarith
  have hfactor : ((R : ℚ) + 1) / ((R : ℚ) - 2 - h) ≤
      ((r : ℚ) + 1) / ((r : ℚ) - 2 - h) := by
    apply (div_le_div_iff₀ hRden hrden).2
    have : (0 : ℚ) ≤ h := by positivity
    nlinarith
  have hprod : 0 ≤ ∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ))) := by
    refine Finset.prod_nonneg fun z hz => ?_
    have hzq : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hfloor z (hQS hz)
    exact div_nonneg (by positivity) (by linarith)
  calc
    _ ≤ (((r : ℚ) + 1) / ((r : ℚ) - 2 - (h : ℚ))) *
        (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ)))) :=
      mul_le_mul_of_nonneg_right hfactor hprod
    _ = ∏ z ∈ insert r Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ))) := by
      rw [Finset.prod_insert hrQ]
    _ ≤ _ := partial_product_le hiS hh hfloor

theorem partial_with_reserved_admissible {S Q : Finset ℕ} {r R h : ℕ}
    (hQ : Q ⊆ S.erase r) (hr : r ∈ S) (hrR : r ≤ R) (hh : h ≤ S.card)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤
      2101 / 2097) :
    (((R : ℚ) + 1) / ((R : ℚ) - 2 - (h : ℚ))) *
        (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (h : ℚ)))) ≤
      2101 / 2097 :=
  (partial_with_reserved_le hQ hr hrR hh hfloor).trans hfat

theorem cardinal_partial_with_reserved_admissible {S Q : Finset ℕ} {r R : ℕ}
    (hQ : Q ⊆ S.erase r) (hr : r ∈ S) (hrR : r ≤ R)
    (hfloor : ∀ z ∈ S, S.card + 3 ≤ z)
    (hfat : (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤
      2101 / 2097) :
    (((R : ℚ) + 1) / ((R : ℚ) - 2 - ((Q.card + 1 : ℕ) : ℚ))) *
        (∏ z ∈ Q, (((z : ℚ) + 1) / ((z : ℚ) - 2 - ((Q.card + 1 : ℕ) : ℚ)))) ≤
      2101 / 2097 := by
  have hc := Finset.card_le_card hQ
  rw [Finset.card_erase_of_mem hr] at hc
  have hs := Finset.card_pos.mpr ⟨r, hr⟩
  exact partial_with_reserved_admissible hQ hr hrR (by omega) hfloor hfat

end Erdos1052PartialProduct

/-
Natural-number certificates for the partial admissibility product at R=250100.
The integer inequality is only a checked certificate premise: this theorem
transports it to the exact rational expression, with all denominators positive.
No cardinality identity is needed; applications may set k=Q.card+1.
-/

namespace Erdos1052PartialProduct

theorem rational_obstruction_of_nat {Q : Finset ℕ} {k : ℕ}
    (hk : k ≤ 8) (hpos : ∀ q ∈ Q, k + 2 < q)
    (hcert : 2101 * (250100 - 2 - k) * (∏ q ∈ Q, (q - 2 - k)) <
      2097 * 250101 * (∏ q ∈ Q, (q + 1))) :
    (2101 : ℚ) / 2097 < ((250101 : ℚ) / (250100 - 2 - (k : ℚ))) *
      ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (k : ℚ))) := by
  have hRcast : ((250100 - 2 - k : ℕ) : ℚ) = 250100 - 2 - (k : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hDcast : ((∏ q ∈ Q, (q - 2 - k) : ℕ) : ℚ) =
      ∏ q ∈ Q, ((q : ℚ) - 2 - (k : ℚ)) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hq := hpos q hq
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    norm_num
  have hcast : ((2101 * (250100 - 2 - k) * (∏ q ∈ Q, (q - 2 - k)) : ℕ) : ℚ) <
      ((2097 * 250101 * (∏ q ∈ Q, (q + 1)) : ℕ) : ℚ) := by
    exact_mod_cast hcert
  simp only [Nat.cast_mul, Nat.cast_ofNat, hRcast, hDcast, Nat.cast_prod,
    Nat.cast_add, Nat.cast_one] at hcast
  have hkq : (k : ℚ) ≤ 8 := by exact_mod_cast hk
  have hRpos : (0 : ℚ) < 250100 - 2 - (k : ℚ) := by linarith
  have hDpos : (0 : ℚ) < ∏ q ∈ Q, ((q : ℚ) - 2 - (k : ℚ)) := by
    refine Finset.prod_pos fun q hq => ?_
    have hq : (k : ℚ) + 2 < q := by exact_mod_cast hpos q hq
    linarith
  rw [Finset.prod_div_distrib, div_mul_div_comm]
  apply (div_lt_div_iff₀ (by norm_num) (mul_pos hRpos hDpos)).2
  nlinarith only [hcast]

end Erdos1052PartialProduct

/- Finite seed-prime certificates for the exponent in the thick branch of Erdős 1052.
Each entry gives a half-period and a list of prime divisors of its binary seed.
A positive second field gives the forbidden small prime dividing its successor. -/

namespace ThickPricedPhases

abbrev Row := ℕ × List (ℕ × ℕ)

def primes (row : Row) : Finset ℕ := (row.2.map Prod.fst).toFinset

def Forbidden (s : ℕ) : Prop :=
  s.Prime ∧ s < 1899 ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ≠ 5 ∧ s ≠ 7 ∧ s ≠ 19 ∧
    s ≠ 31 ∧ s ≠ 223 ∧ s ≠ 991 ∧ s ≠ 1783

instance (s : ℕ) : Decidable (Forbidden s) := by unfold Forbidden; infer_instance

def Witness (c : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 ∣ (1 <<< c)+1 ∧
  (z.1 % 3 = 2 ∨ (1899 < z.1 ∧ (5 ∣ z.1+1 ∨ 7 ∣ z.1+1 ∨ 31 ∣ z.1+1 ∨ 223 ∣ z.1+1)) ∨
    (Forbidden z.2 ∧ z.2 ∣ z.1+1) ∨
    (z.2.Prime ∧ z.2 ≠ 2 ∧ z.2 < 2100 ∧ z.2^2 ∣ z.1+1))

instance (c : ℕ) (z : ℕ × ℕ) : Decidable (Witness c z) := by unfold Witness; infer_instance

private def primes0 : List ℕ := [2753,3329,4673,5441,5953,6977,7681,7873,7937,10753,11777,12161,13313,14657,15937,17921]
set_option maxHeartbeats 4000000 in
private theorem primes0_prime {q : ℕ} (h : q ∈ primes0) : Nat.Prime q := by
  simp [primes0] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes1 : List ℕ := [18433,19457,19841,23297,26113,28097,29633,32257,36161,36353,36929,37889,39937,40193,42689,44417]
set_option maxHeartbeats 4000000 in
private theorem primes1_prime {q : ℕ} (h : q ∈ primes1) : Nat.Prime q := by
  simp [primes1] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes2 : List ℕ := [45569,46337,47681,48449,51713,53441,57089,58369,60161,60737,61121,61441,65537,65921,67073,70529]
set_option maxHeartbeats 4000000 in
private theorem primes2_prime {q : ℕ} (h : q ∈ primes2) : Nat.Prime q := by
  simp [primes2] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes3 : List ℕ := [70657,75521,76289,77377,78593,80833,80897,82241,88001,93761,97729,100609,100673,101377,102593,104513]
set_option maxHeartbeats 4000000 in
private theorem primes3_prime {q : ℕ} (h : q ∈ primes3) : Nat.Prime q := by
  simp [primes3] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes4 : List ℕ := [107201,112129,113921,118273,119297,119809,120641,125441,128257,129281,130241,130817,133633,134401,136193,138241]
set_option maxHeartbeats 4000000 in
private theorem primes4_prime {q : ℕ} (h : q ∈ primes4) : Nat.Prime q := by
  simp [primes4] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes5 : List ℕ := [142529,143873,147073,147137,149441,149953,150401,150721,151553,153281,155201,158209,161281,161921,162881,168193]
set_option maxHeartbeats 4000000 in
private theorem primes5_prime {q : ℕ} (h : q ∈ primes5) : Nat.Prime q := by
  simp [primes5] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes6 : List ℕ := [170497,174337,176129,177473,184577,188801,192833,201281,211457,211969,212801,215297,216641,219649,222977,225217]
set_option maxHeartbeats 4000000 in
private theorem primes6_prime {q : ℕ} (h : q ∈ primes6) : Nat.Prime q := by
  simp [primes6] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes7 : List ℕ := [227393,231041,235009,240641,242689,244481,246017,251201,251969,254977,257857,259009,263489,264577,264961,265729]
set_option maxHeartbeats 4000000 in
private theorem primes7_prime {q : ℕ} (h : q ∈ primes7) : Nat.Prime q := by
  simp [primes7] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes8 : List ℕ := [267521,269441,270337,273857,281153,282881,284161,285953,286721,287873,299521,315521,328961,344321,364801,366593]
set_option maxHeartbeats 4000000 in
private theorem primes8_prime {q : ℕ} (h : q ∈ primes8) : Nat.Prime q := by
  simp [primes8] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes9 : List ℕ := [376001,391873,404161,414721,419329,422657,423233,424961,430081,438017,438401,444929,449153,449921,473089,495617]
set_option maxHeartbeats 4000000 in
private theorem primes9_prime {q : ℕ} (h : q ∈ primes9) : Nat.Prime q := by
  simp [primes9] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes10 : List ℕ := [505601,506113,507137,508097,509441,521153,523777,534529,537281,544001,549121,552001,572161,576001,581377,583169]
set_option maxHeartbeats 4000000 in
private theorem primes10_prime {q : ℕ} (h : q ∈ primes10) : Nat.Prime q := by
  simp [primes10] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes11 : List ℕ := [584897,617473,632321,649921,658753,677441,686593,691841,695809,700801,721921,732673,736577,760321,766273,775681]
set_option maxHeartbeats 4000000 in
private theorem primes11_prime {q : ℕ} (h : q ∈ primes11) : Nat.Prime q := by
  simp [primes11] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes12 : List ℕ := [783361,795649,797569,808961,817153,827009,831617,870977,878593,898561,921601,926977,934721,963841,996161,1032193]
set_option maxHeartbeats 4000000 in
private theorem primes12_prime {q : ℕ} (h : q ∈ primes12) : Nat.Prime q := by
  simp [primes12] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes13 : List ℕ := [1046657,1051649,1054721,1056641,1065217,1075201,1124993,1161217,1166849,1185601,1198081,1211393,1230529,1236481,1251841,1262081]
set_option maxHeartbeats 4000000 in
private theorem primes13_prime {q : ℕ} (h : q ∈ primes13) : Nat.Prime q := by
  simp [primes13] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes14 : List ℕ := [1272961,1274113,1295809,1303553,1394177,1397441,1437697,1465729,1489153,1496321,1514497,1517569,1518337,1528321,1539521,1546241]
set_option maxHeartbeats 4000000 in
private theorem primes14_prime {q : ℕ} (h : q ∈ primes14) : Nat.Prime q := by
  simp [primes14] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes15 : List ℕ := [1630721,1651201,1658561,1664833,1687489,1704961,1707521,1715713,1735361,1768001,1838401,1878977,1909121,1920001,1931009,1959361]
set_option maxHeartbeats 4000000 in
private theorem primes15_prime {q : ℕ} (h : q ∈ primes15) : Nat.Prime q := by
  simp [primes15] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes16 : List ℕ := [2045441,2060801,2078081,2154881,2159681,2235841,2249281,2331649,2377729,2380801,2386177,2401409,2424833,2464769,2499521,2519681]
set_option maxHeartbeats 4000000 in
private theorem primes16_prime {q : ℕ} (h : q ∈ primes16) : Nat.Prime q := by
  simp [primes16] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes17 : List ℕ := [2678209,2768897,2839553,2856961,2932481,2993153,3032321,3073537,3114497,3115009,3138881,3171521,3187841,3265601,3266881,3278081]
set_option maxHeartbeats 4000000 in
private theorem primes17_prime {q : ℕ} (h : q ∈ primes17) : Nat.Prime q := by
  simp [primes17] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

private def primes18 : List ℕ := [3322369,3356161,3485441,3594881,3677441,3775553,3786241,3793921,3896449,3919873,3942401,3948353,3963649]
set_option maxHeartbeats 4000000 in
private theorem primes18_prime {q : ℕ} (h : q ∈ primes18) : Nat.Prime q := by
  simp [primes18] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst q <;> norm_num1

def primeBank : List ℕ := primes0 ++ (primes1 ++ (primes2 ++ (primes3 ++ (primes4 ++ (primes5 ++ (primes6 ++ (primes7 ++ (primes8 ++ (primes9 ++ (primes10 ++ (primes11 ++ (primes12 ++ (primes13 ++ (primes14 ++ (primes15 ++ (primes16 ++ (primes17 ++ (primes18))))))))))))))))))
set_option maxHeartbeats 4000000 in
theorem bank_prime {q : ℕ} (h : q ∈ primeBank) : Nat.Prime q := by
  simp only [primeBank,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact primes0_prime h
  · exact primes1_prime h
  · exact primes2_prime h
  · exact primes3_prime h
  · exact primes4_prime h
  · exact primes5_prime h
  · exact primes6_prime h
  · exact primes7_prime h
  · exact primes8_prime h
  · exact primes9_prime h
  · exact primes10_prime h
  · exact primes11_prime h
  · exact primes12_prime h
  · exact primes13_prime h
  · exact primes14_prime h
  · exact primes15_prime h
  · exact primes16_prime h
  · exact primes17_prime h
  · exact primes18_prime h

def Valid (row : Row) : Prop :=
  (∀ z ∈ row.2, z.1 ∈ primeBank ∧ Witness row.1 z) ∧
   (row.2.map Prod.fst).Nodup ∧
   (7 ≤ (row.2.map Prod.fst).length ∨
    (let k : ℕ := (row.2.map Prod.fst).length+1
     (∀ q ∈ row.2.map Prod.fst, k+2<q) ∧
     2101*(250100-2-k)*((row.2.map Prod.fst).map (fun (q:ℕ) => q-2-k)).prod <
       2097*250101*((row.2.map Prod.fst).map (fun (q:ℕ) => q+1)).prod))

instance (row : Row) : Decidable (Valid row) := by unfold Valid; infer_instance

private def page0 : List Row := [
  (688,[(2753,0),(65537,0)]),
  (2480,[(5953,13),(19841,0),(65537,0),(251969,0)]),
  (5824,[(3329,0),(23297,0)]),
  (8432,[(5441,0),(5953,13)]),
  (9152,[(3329,0),(549121,61),(878593,17)]),
  (11152,[(5441,0),(7873,127),(65537,0)]),
  (13440,[(7681,23),(10753,283),(17921,0)]),
  (14144,[(3329,0),(282881,0),(544001,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page0_valid : ∀ row ∈ page0, Valid row := by decide

private def page1 : List Row := [
  (19136,[(3329,0),(11777,0)]),
  (19856,[(4673,0),(5441,0)]),
  (20336,[(5953,13),(7873,127),(65537,0)]),
  (20800,[(3329,0),(286721,0),(364801,179)]),
  (25792,[(3329,0),(7937,0)]),
  (25840,[(5441,0),(12161,0),(65537,0)]),
  (29648,[(5441,0),(6977,0)]),
  (35776,[(3329,0),(176129,0),(1166849,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page1_valid : ∀ row ∈ page1, Valid row := by decide

private def page2 : List Row := [
  (36208,[(4673,0),(5953,13)]),
  (41168,[(5953,13),(15937,13),(65537,0),(251969,0)]),
  (47888,[(4673,0),(7873,127)]),
  (49088,[(3329,0),(75521,0)]),
  (54064,[(5953,13),(6977,0),(65537,0)]),
  (55744,[(3329,0),(222977,0),(583169,0)]),
  (60736,[(3329,0),(112129,0),(168193,13)]),
  (62288,[(5441,0),(14657,0),(65537,0),(102593,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page2_valid : ∀ row ∈ page2, Valid row := by decide

private def page3 : List Row := [
  (63360,[(7681,23),(18433,13),(444929,0),(760321,29),(921601,11),(1198081,353)]),
  (71504,[(6977,0),(7873,127),(65537,0)]),
  (75920,[(4673,0),(60737,0),(65537,0),(414721,11)]),
  (85120,[(10753,283),(17921,0),(19457,0),(136193,0),(161281,11)]),
  (85696,[(3329,0),(158209,13),(184577,0)]),
  (96944,[(4673,0),(15937,13),(65537,0)]),
  (110960,[(4673,0),(12161,0),(65537,0)]),
  (112880,[(5441,0),(15937,13),(65537,0),(414721,11)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page3_valid : ∀ row ∈ page3, Valid row := by decide

private def page4 : List Row := [
  (113584,[(5953,13),(14657,0),(65537,0),(102593,0)]),
  (127312,[(4673,0),(6977,0)]),
  (130624,[(3329,0),(40193,0)]),
  (132480,[(7681,23),(18433,13),(70657,103),(211969,11),(921601,11),(1198081,353)]),
  (134320,[(4673,0),(65537,0),(414721,11),(537281,0),(700801,59)]),
  (137088,[(10753,283),(18433,13),(26113,11),(32257,127),(235009,71)]),
  (138944,[(3329,0),(128257,13),(1496321,0)]),
  (140080,[(5441,0),(65537,0),(65921,0),(414721,11),(1054721,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page4_valid : ∀ row ∈ page4, Valid row := by decide

private def page5 : List Row := [
  (140624,[(5441,0),(65537,0),(227393,0),(1124993,0),(1687489,0),(2045441,0)]),
  (150592,[(3329,0),(46337,0)]),
  (156400,[(5441,0),(65537,0),(225217,0),(414721,11),(552001,11)]),
  (164560,[(5441,0),(65537,0),(227393,0),(414721,11),(495617,0)]),
  (165680,[(6977,0),(12161,0),(65537,0),(414721,11)]),
  (167040,[(7681,23),(18433,13),(133633,109),(534529,0),(921601,11),(1198081,353)]),
  (169360,[(4673,0),(65537,0),(414721,11),(677441,0),(700801,59)]),
  (178160,[(5441,0),(65537,0),(67073,0),(142529,0),(414721,11)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page5_valid : ∀ row ∈ page5, Valid row := by decide

private def page6 : List Row := [
  (185472,[(10753,283),(18433,13),(32257,127),(70657,103),(211969,11),(1236481,13)]),
  (185536,[(3329,0),(57089,0)]),
  (195520,[(3329,0),(60161,0)]),
  (212432,[(5441,0),(65537,0),(149953,0),(227393,0),(926977,13)]),
  (213120,[(7681,23),(18433,13),(170497,163),(284161,47),(921601,11),(1198081,353)]),
  (213520,[(5441,0),(65537,0),(150721,11),(414721,11),(1878977,0)]),
  (217744,[(5953,13),(28097,0),(65537,0),(251969,0),(870977,0)]),
  (224640,[(7681,23),(18433,13),(138241,13),(299521,0),(898561,53),(921601,11)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page6_valid : ∀ row ∈ page6, Valid row := by decide

private def page7 : List Row := [
  (233856,[(10753,283),(18433,13),(32257,127),(133633,109),(534529,0),(3919873,0)]),
  (236368,[(5441,0),(65537,0),(227393,0),(257857,0),(3114497,0)]),
  (247680,[(7681,23),(18433,13),(921601,11),(1198081,353),(1651201,29),(2377729,47)]),
  (248336,[(5441,0),(15937,13),(65537,0),(227393,0)]),
  (259760,[(5441,0),(61121,0),(65537,0),(414721,11),(2078081,0)]),
  (267472,[(4673,0),(14657,0),(65537,0)]),
  (272240,[(7873,127),(15937,13),(65537,0),(414721,11),(3266881,43)]),
  (274480,[(4673,0),(65537,0),(414721,11),(658753,227),(691841,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page7_valid : ∀ row ∈ page7, Valid row := by decide

private def page8 : List Row := [
  (288496,[(4673,0),(60737,0),(65537,0),(1065217,11)]),
  (293488,[(5441,0),(15937,13),(65537,0),(1272961,139)]),
  (300176,[(4673,0),(65537,0),(82241,0),(2401409,0)]),
  (311600,[(7873,127),(12161,0),(65537,0),(212801,0),(414721,11)]),
  (319600,[(5441,0),(65537,0),(150401,0),(376001,0),(414721,11)]),
  (328640,[(3329,0),(286721,0),(1051649,0)]),
  (330304,[(3329,0),(1931009,0),(3963649,0)]),
  (344080,[(5441,0),(65537,0),(161921,0),(225217,0),(227393,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page8_valid : ∀ row ∈ page8, Valid row := by decide

private def page9 : List Row := [
  (345280,[(3329,0),(286721,0),(2464769,0)]),
  (349232,[(4673,0),(60737,0),(65537,0),(1664833,47)]),
  (358576,[(4673,0),(65537,0),(78593,0),(766273,53)]),
  (365552,[(5953,13),(65537,0),(107201,0),(251969,0),(523777,379),(797569,0)]),
  (370240,[(3329,0),(113921,0),(286721,0)]),
  (374000,[(5441,0),(65537,0),(88001,0),(227393,0),(414721,11)]),
  (375472,[(5953,13),(48449,0),(65537,0),(251969,0),(581377,131)]),
  (385920,[(7681,23),(18433,13),(617473,11),(921601,11),(1198081,353),(1303553,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page9_valid : ∀ row ∈ page9, Valid row := by decide

private def page10 : List Row := [
  (387376,[(5953,13),(65537,0),(149953,0),(251969,0),(523777,379),(2249281,0)]),
  (391280,[(4673,0),(65537,0),(107201,0),(414721,11)]),
  (391952,[(5441,0),(65537,0),(67073,0),(142529,0),(227393,0)]),
  (398480,[(5441,0),(65537,0),(93761,0),(414721,11),(3187841,0)]),
  (399376,[(6977,0),(14657,0),(65537,0),(102593,0)]),
  (401280,[(7681,23),(19457,0),(58369,13),(136193,0),(444929,0)]),
  (406640,[(5441,0),(65537,0),(225217,0),(414721,11),(1272961,139),(1664833,47)]),
  (408960,[(7681,23),(18433,13),(36353,0),(921601,11),(1198081,353)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page10_valid : ∀ row ∈ page10, Valid row := by decide

private def page11 : List Row := [
  (414640,[(4673,0),(65537,0),(414721,11),(700801,59),(1658561,0)]),
  (417520,[(5441,0),(65537,0),(78593,0),(414721,11),(766273,53)]),
  (420160,[(3329,0),(129281,0),(286721,0)]),
  (427856,[(5441,0),(65537,0),(100673,0),(227393,0),(495617,0)]),
  (432000,[(7681,23),(18433,13),(138241,13),(576001,0),(921601,11),(1198081,353)]),
  (432016,[(5953,13),(65537,0),(77377,0),(107201,0),(251969,0)]),
  (433840,[(5441,0),(65537,0),(227393,0),(315521,0),(414721,11)]),
  (440336,[(4673,0),(60737,0),(65537,0),(2678209,107)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page11_valid : ∀ row ∈ page11, Valid row := by decide

private def page12 : List Row := [
  (444176,[(5441,0),(65537,0),(104513,0),(225217,0),(926977,13)]),
  (463216,[(5441,0),(65537,0),(67073,0),(142529,0),(1272961,139)]),
  (474240,[(7681,23),(19457,0),(58369,13),(136193,0),(632321,0),(1517569,29)]),
  (478080,[(7681,23),(18433,13),(254977,23),(424961,0),(921601,11),(1198081,353)]),
  (491728,[(4673,0),(65537,0),(80833,13),(404161,11)]),
  (512640,[(7681,23),(18433,13),(45569,0),(921601,11),(1198081,353)]),
  (512720,[(5441,0),(65537,0),(120641,0),(315521,0),(414721,11)]),
  (515200,[(10753,283),(17921,0),(70657,103),(161281,11),(1236481,13),(2060801,0),(3356161,107)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page12_valid : ∀ row ∈ page12, Valid row := by decide

private def page13 : List Row := [
  (519248,[(5441,0),(15937,13),(65537,0),(225217,0)]),
  (519760,[(4673,0),(65537,0),(414721,11),(700801,59),(831617,0)]),
  (520880,[(5441,0),(65537,0),(147073,151),(414721,11),(1838401,101)]),
  (528320,[(3329,0),(286721,0),(422657,0)]),
  (529040,[(5441,0),(65537,0),(414721,11),(423233,0),(1394177,0),(3485441,0)]),
  (539920,[(5441,0),(65537,0),(414721,11),(1295809,0),(1397441,0),(2159681,0)]),
  (544960,[(3329,0),(100609,0),(286721,0)]),
  (548288,[(3329,0),(506113,0),(1518337,17)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page13_valid : ∀ row ∈ page13, Valid row := by decide

private def page14 : List Row := [
  (553520,[(5441,0),(65537,0),(130241,0),(201281,0),(227393,0)]),
  (566480,[(4673,0),(65537,0),(155201,0),(414721,11)]),
  (567936,[(18433,13),(26113,11),(133633,109),(235009,71),(534529,0),(783361,61),(1514497,457)]),
  (571472,[(5441,0),(61121,0),(65537,0),(227393,0),(2078081,0)]),
  (572560,[(5441,0),(65537,0),(80833,13),(269441,0),(404161,11)]),
  (573040,[(12161,0),(65537,0),(70529,0),(120641,0),(414721,11),(2678209,107),(3793921,11)]),
  (581760,[(7681,23),(18433,13),(51713,0),(775681,0),(921601,11),(1198081,353)]),
  (591360,[(61441,0),(270337,29),(430081,359),(473089,0),(1075201,613),(2424833,0),(3942401,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page14_valid : ∀ row ∈ page14, Valid row := by decide

private def page15 : List Row := [
  (597040,[(5441,0),(28097,0),(65537,0),(414721,11)]),
  (601520,[(4673,0),(65537,0),(65921,0),(414721,11)]),
  (619840,[(3329,0),(286721,0),(572161,523)]),
  (620160,[(7681,23),(19457,0),(26113,11),(58369,13)]),
  (620928,[(10753,283),(18433,13),(32257,127),(118273,13),(125441,0),(444929,0)]),
  (624880,[(4673,0),(65537,0),(414721,11),(700801,59),(2499521,0)]),
  (625328,[(5441,0),(65537,0),(147137,0),(227393,0),(495617,0)]),
  (629680,[(5441,0),(29633,0),(65537,0),(414721,11)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page15_valid : ∀ row ∈ page15, Valid row := by decide

private def page16 : List Row := [
  (634752,[(18433,13),(19457,0),(58369,13),(133633,109),(136193,0),(534529,0),(3919873,0)]),
  (635120,[(5441,0),(65537,0),(149441,0),(414721,11),(508097,0)]),
  (643568,[(4673,0),(65537,0),(70529,0),(1065217,11)]),
  (651440,[(5441,0),(65537,0),(153281,0),(414721,11),(521153,0)]),
  (654160,[(5441,0),(65537,0),(201281,0),(414721,11),(1046657,0),(1272961,139)]),
  (659920,[(4673,0),(36161,0),(65537,0),(414721,11)]),
  (675376,[(5441,0),(61121,0),(65537,0),(1272961,139),(2078081,0)]),
  (678080,[(3329,0),(286721,0),(1251841,61)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page16_valid : ∀ row ∈ page16, Valid row := by decide

private def page17 : List Row := [
  (685520,[(7873,127),(12161,0),(65537,0),(267521,0),(414721,11)]),
  (692240,[(5441,0),(65537,0),(97729,29),(162881,0),(414721,11)]),
  (706640,[(4673,0),(65537,0),(414721,11),(495617,0),(700801,59)]),
  (713648,[(4673,0),(60737,0),(65537,0),(658753,227)]),
  (720000,[(7681,23),(18433,13),(576001,0),(921601,11),(1198081,353),(1920001,0)]),
  (721280,[(10753,283),(17921,0),(70657,103),(125441,0),(161281,11),(1236481,13),(3356161,107)]),
  (731120,[(12161,0),(65537,0),(414721,11),(449921,0),(584897,0),(2154881,0),(3793921,11)]),
  (733824,[(10753,283),(18433,13),(32257,127),(125441,0),(419329,0),(1630721,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page17_valid : ∀ row ∈ page17, Valid row := by decide

private def page18 : List Row := [
  (741680,[(4673,0),(65537,0),(414721,11),(700801,59),(934721,0)]),
  (748288,[(37889,0),(80897,0),(151553,0),(242689,0),(808961,0),(1704961,193),(2993153,0)]),
  (751120,[(7873,127),(14657,0),(65537,0),(102593,0),(414721,11)]),
  (756976,[(5441,0),(65537,0),(225217,0),(227393,0),(495617,0)]),
  (758080,[(11777,0),(158209,13),(184577,0),(264961,17),(286721,0),(3032321,0),(3322369,89)]),
  (765040,[(4673,0),(65537,0),(67073,0),(414721,11)]),
  (768384,[(18433,13),(70657,103),(133633,109),(211969,11),(534529,0),(1707521,0),(3073537,13)]),
  (780208,[(5953,13),(65537,0),(77377,0),(100673,0),(251969,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page18_valid : ∀ row ∈ page18, Valid row := by decide

private def page19 : List Row := [
  (784720,[(5441,0),(36929,0),(65537,0),(414721,11),(3138881,0)]),
  (794560,[(3329,0),(244481,0),(286721,0)]),
  (800080,[(4673,0),(65537,0),(414721,11),(700801,59),(3594881,0)]),
  (804752,[(4673,0),(60737,0),(65537,0),(264577,263)]),
  (810160,[(7873,127),(12161,0),(65537,0),(414721,11),(3793921,11)]),
  (811760,[(4673,0),(65537,0),(414721,11),(700801,59),(3896449,0)]),
  (816400,[(65537,0),(150721,11),(251201,0),(391873,23),(414721,11),(1959361,197),(3265601,0)]),
  (817600,[(112129,0),(130817,0),(134401,17),(168193,13),(286721,0),(364801,179),(1489153,71)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page19_valid : ∀ row ∈ page19, Valid row := by decide

private def page20 : List Row := [
  (818896,[(5953,13),(65537,0),(77377,0),(251969,0),(1056641,0),(2519681,0)]),
  (819520,[(3329,0),(286721,0),(3278081,0)]),
  (819536,[(5441,0),(65537,0),(67073,0),(142529,0),(192833,0)]),
  (830960,[(5441,0),(65537,0),(414721,11),(691841,0),(1272961,139),(2045441,0)]),
  (839040,[(7681,23),(19457,0),(58369,13),(70657,103),(136193,0)]),
  (844688,[(5953,13),(65537,0),(67073,0),(77377,0),(251969,0)]),
  (846736,[(5441,0),(65537,0),(227393,0),(507137,0),(996161,0),(1539521,0)]),
  (858240,[(7681,23),(18433,13),(76289,0),(686593,211),(921601,11),(1198081,353)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page20_valid : ∀ row ∈ page20, Valid row := by decide

private def page21 : List Row := [
  (868224,[(10753,283),(19457,0),(26113,11),(58369,13),(136193,0),(817153,13)]),
  (869760,[(7681,23),(18433,13),(695809,17),(921601,11),(1198081,353),(1546241,0)]),
  (870160,[(4673,0),(47681,0),(65537,0),(414721,11)]),
  (884176,[(4673,0),(48449,0),(65537,0),(581377,131)]),
  (884800,[(134401,17),(286721,0),(364801,179),(505601,0),(1274113,677),(1489153,71),(2932481,0)]),
  (887360,[(60161,0),(75521,0),(240641,0),(286721,0),(438017,0),(721921,17),(2839553,0)]),
  (892800,[(7681,23),(18433,13),(921601,11),(1198081,353),(2380801,37),(2856961,41)]),
  (894608,[(5441,0),(65537,0),(225217,0),(227393,0),(1272961,139)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page21_valid : ∀ row ∈ page21, Valid row := by decide

private def page22 : List Row := [
  (907120,[(5441,0),(42689,0),(65537,0),(225217,0),(315521,0)]),
  (912000,[(7681,23),(19457,0),(58369,13),(136193,0),(576001,0)]),
  (912208,[(4673,0),(65537,0),(149953,0),(2249281,0)]),
  (915840,[(7681,23),(18433,13),(138241,13),(732673,37),(921601,11),(1198081,353)]),
  (916880,[(4673,0),(65537,0),(150721,11),(414721,11)]),
  (918544,[(5441,0),(65537,0),(78593,0),(227393,0),(766273,53)]),
  (920720,[(5441,0),(65537,0),(216641,0),(414721,11),(649921,13),(736577,0)]),
  (929344,[(3329,0),(285953,0),(1715713,11)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page22_valid : ∀ row ∈ page22, Valid row := by decide

private def page23 : List Row := [
  (931600,[(5441,0),(65537,0),(414721,11),(438401,0),(2235841,29),(3594881,0)]),
  (937040,[(5441,0),(65537,0),(264577,263),(414721,11),(1272961,139),(3171521,0)]),
  (943888,[(5953,13),(65537,0),(251969,0),(265729,0),(523777,379),(3775553,0)]),
  (944320,[(3329,0),(174337,61),(286721,0)]),
  (946560,[(7681,23),(26113,11),(534529,0),(1262081,0),(1514497,457),(3786241,401),(3919873,0)]),
  (954448,[(5441,0),(65537,0),(227393,0),(449153,0),(495617,0)]),
  (969280,[(3329,0),(119297,0),(286721,0)]),
  (972400,[(5441,0),(65537,0),(227393,0),(414721,11),(1272961,139),(1768001,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page23_valid : ∀ row ∈ page23, Valid row := by decide

private def page24 : List Row := [
  (973440,[(7681,23),(18433,13),(299521,0),(921601,11),(1198081,353),(3115009,181)]),
  (975280,[(4673,0),(53441,0),(65537,0),(414721,11)]),
  (987088,[(5441,0),(61121,0),(65537,0),(2078081,0),(3948353,0)]),
  (994240,[(3329,0),(286721,0),(2386177,29)]),
  (1002320,[(5441,0),(65537,0),(107201,0),(227393,0),(414721,11)]),
  (1010320,[(4673,0),(65537,0),(265729,0),(414721,11)]),
  (1017328,[(4673,0),(60737,0),(65537,0),(107201,0)]),
  (1019520,[(7681,23),(18433,13),(138241,13),(211457,0),(921601,11),(1198081,353)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page24_valid : ∀ row ∈ page24, Valid row := by decide

private def page25 : List Row := [
  (1029520,[(5441,0),(48449,0),(65537,0),(414721,11),(581377,131)]),
  (1030192,[(5953,13),(65537,0),(107201,0),(246017,0),(251969,0),(797569,0)]),
  (1038224,[(5441,0),(44417,0),(65537,0),(227393,0),(1465729,0)]),
  (1044160,[(3329,0),(286721,0),(963841,11)]),
  (1045360,[(4673,0),(65537,0),(366593,0),(414721,11)]),
  (1057920,[(7681,23),(19457,0),(58369,13),(136193,0),(534529,0)]),
  (1061072,[(5441,0),(15937,13),(65537,0),(2045441,0)]),
  (1064448,[(270337,29),(430081,359),(473089,0),(1032193,23),(1161217,29),(2424833,0),(3942401,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page25_valid : ∀ row ∈ page25, Valid row := by decide

private def page26 : List Row := [
  (1069120,[(3329,0),(286721,0),(328961,0)]),
  (1078064,[(4673,0),(60737,0),(65537,0),(827009,0)]),
  (1085552,[(5441,0),(65537,0),(78593,0),(766273,53),(1272961,139)]),
  (1086800,[(12161,0),(65537,0),(212801,0),(267521,0),(414721,11),(1185601,11),(3793921,11)]),
  (1108224,[(13313,0),(37889,0),(39937,1051),(101377,173),(119809,0),(151553,0),(795649,0)]),
  (1109200,[(65537,0),(150401,0),(177473,0),(188801,0),(376001,0),(414721,11),(691841,0)]),
  (1115440,[(4673,0),(61121,0),(65537,0),(414721,11)]),
  (1115504,[(5953,13),(65537,0),(77377,0),(251969,0),(265729,0),(287873,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page26_valid : ∀ row ∈ page26, Valid row := by decide

private def page27 : List Row := [
  (1119040,[(3329,0),(286721,0),(344321,0)]),
  (1119824,[(5441,0),(65537,0),(225217,0),(263489,0),(366593,0)]),
  (1127984,[(5441,0),(65537,0),(227393,0),(1230529,0),(1272961,139),(1735361,0)]),
  (1133440,[(10753,283),(17921,0),(70657,103),(161281,11),(444929,0),(1236481,13),(2331649,0)]),
  (1140304,[(5953,13),(65537,0),(147137,0),(251969,0),(495617,0),(523777,379)]),
  (1140800,[(7937,0),(11777,0),(264961,17),(286721,0),(364801,179)]),
  (1143760,[(5441,0),(65537,0),(215297,0),(315521,0),(414721,11)]),
  (1146240,[(7681,23),(18433,13),(509441,0),(921601,11),(1198081,353),(1528321,37)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page27_valid : ∀ row ∈ page27, Valid row := by decide

private def page28 : List Row := [
  (1149200,[(5441,0),(65537,0),(414721,11),(1272961,139),(1768001,0),(3677441,0)]),
  (1153152,[(10753,283),(18433,13),(32257,127),(118273,13),(219649,23),(419329,0)]),
  (1153600,[(134401,17),(158209,13),(184577,0),(286721,0),(364801,179),(1489153,71),(3322369,89)]),
  (1157360,[(5441,0),(65537,0),(201281,0),(225217,0),(414721,11)]),
  (1163888,[(5441,0),(65537,0),(227393,0),(273857,0),(423233,0)]),
  (1168128,[(13313,0),(39937,1051),(101377,173),(119809,0),(1211393,0),(1437697,449),(2768897,0)]),
  (1168960,[(3329,0),(143873,0),(286721,0)]),
  (1174656,[(10753,283),(19457,0),(58369,13),(70657,103),(136193,0),(817153,13),(1236481,13)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page28_valid : ∀ row ∈ page28, Valid row := by decide

private def page29 : List Row := [
  (1184080,[(7873,127),(12161,0),(65537,0),(231041,0),(414721,11)]),
  (1184560,[(5441,0),(65537,0),(107201,0),(414721,11),(1272961,139)]),
  (1187120,[(12161,0),(65537,0),(149953,0),(259009,59),(267521,0),(414721,11),(2249281,0)]),
  (1193200,[(12161,0),(65537,0),(150721,11),(212801,0),(251201,0),(414721,11),(1909121,0)]),
  (1194896,[(5441,0),(61121,0),(65537,0),(225217,0),(281153,0)])]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 12000000 in
private theorem page29_valid : ∀ row ∈ page29, Valid row := by decide

def records : List Row := page0 ++ (page1 ++ (page2 ++ (page3 ++ (page4 ++ (page5 ++ (page6 ++ (page7 ++ (page8 ++ (page9 ++ (page10 ++ (page11 ++ (page12 ++ (page13 ++ (page14 ++ (page15 ++ (page16 ++ (page17 ++ (page18 ++ (page19 ++ (page20 ++ (page21 ++ (page22 ++ (page23 ++ (page24 ++ (page25 ++ (page26 ++ (page27 ++ (page28 ++ (page29)))))))))))))))))))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem records_valid {row : Row} (h : row ∈ records) : Valid row := by
  simp only [records,List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact page0_valid row h
  · exact page1_valid row h
  · exact page2_valid row h
  · exact page3_valid row h
  · exact page4_valid row h
  · exact page5_valid row h
  · exact page6_valid row h
  · exact page7_valid row h
  · exact page8_valid row h
  · exact page9_valid row h
  · exact page10_valid row h
  · exact page11_valid row h
  · exact page12_valid row h
  · exact page13_valid row h
  · exact page14_valid row h
  · exact page15_valid row h
  · exact page16_valid row h
  · exact page17_valid row h
  · exact page18_valid row h
  · exact page19_valid row h
  · exact page20_valid row h
  · exact page21_valid row h
  · exact page22_valid row h
  · exact page23_valid row h
  · exact page24_valid row h
  · exact page25_valid row h
  · exact page26_valid row h
  · exact page27_valid row h
  · exact page28_valid row h
  · exact page29_valid row h

end ThickPricedPhases

namespace ThickPricedPhases

private theorem lift_phase {a c : ℕ} (phase : a%(2*c)=c) : 2^c+1 ∣ 2^a+1 := by
  have he : a=c*(2*(a/(2*c))+1) := by
    calc
      a = a % (2*c) + (2*c)*(a/(2*c)) := (Nat.mod_add_div ..).symm
      _ = _ := by rw [phase]; ring
  have ho : Odd (2*(a/(2*c))+1) := ⟨a/(2*c),by ring⟩
  rw [he,pow_mul]
  simpa only [one_pow] using ho.nat_add_dvd_pow_add_pow (2^c) 1

set_option maxHeartbeats 1500000 in
theorem omit_record {n r : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (adm : ∀ z∈S,128≤z ∧ S.card+3≤z)
    (fat : ∏ z∈S,((z:ℚ)+1)/((z:ℚ)-2-S.card)≤2101/2097)
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h991 : 991∣n) (h1783 : 1783∣n)
    (ha : 0<padicValNat 2 n) (h4 : 4∣padicValNat 2 n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
       q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (hr : r∈S) (hoff : ¬r∣2^(padicValNat 2 n)+1)
    (hrR : r ≤ 250100) (hcard : S.card≤7) {row : Row} (member : row∈records) :
    padicValNat 2 n % (2*row.1) ≠ row.1 := by
  intro phase
  obtain ⟨entries,distinct,charges⟩ := records_valid member
  have sub : primes row ⊆ S.erase r := by
    intro q hq
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    obtain ⟨hp,hd,block⟩ := entries w hw
    have prime := bank_prime hp
    have seed : w.1 ∣ 2^(padicValNat 2 n)+1 :=
      (by simpa only [Nat.one_shiftLeft] using hd : w.1 ∣ 2^row.1+1).trans (lift_phase phase)
    refine Finset.mem_erase.mpr ⟨fun eq => hoff (eq ▸ seed),?_⟩
    apply ThickSeedCapacity.seed_mem_of_combined hn hS adm fat h5 h19 h223 h991 h1783 ha h4 prime seed
    rcases block with two | spent | ⟨forbidden,dvd⟩ | ⟨primeS,oddS,upper,divs⟩
    · exact Or.inl two
    · exact Or.inr (Or.inr (Or.inl spent))
    · obtain ⟨ps,range,ne2,ne3,ne5,ne7,ne19,ne31,ne223,ne991,ne1783⟩ := forbidden
      refine Or.inr (Or.inl ⟨w.2,ps,ne2,?_,dvd⟩)
      intro hsn
      have allowed := small w.2 ps hsn range
      clear * - allowed ne2 ne3 ne5 ne7 ne19 ne31 ne223 ne991 ne1783
      omega
    · refine Or.inr (Or.inr (Or.inr ⟨w.2,primeS,oddS,?_,divs⟩))
      exact fun ms => (not_le_of_gt upper) (ThickSeedCapacity.kernel_floor hS adm fat w.2 ms)
  have count : (primes row).card = (row.2.map Prod.fst).length := List.toFinset_card_of_nodup distinct
  have bnd := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hr] at bnd
  have pos := Finset.card_pos.mpr ⟨r,hr⟩
  rcases charges with many | ⟨domain,charge⟩
  · clear * - count bnd pos hcard many
    omega
  · let k := (primes row).card+1
    have hk : k≤8 := by dsimp [k]; clear * - bnd pos hcard; omega
    have hl : ∀ q ∈ primes row, k+2<q := by
      intro q hq
      simpa only [k,count] using domain q (List.mem_toFinset.mp hq)
    have hcert : 2101*(250100-2-k)*(∏ q∈primes row, (q-2-k)) <
        2097*250101*(∏ q∈primes row, (q+1)) := by
      dsimp only [k]
      rw [count]
      change _ * ((row.2.map Prod.fst).toFinset.prod _) < _ * ((row.2.map Prod.fst).toFinset.prod _)
      simpa only [List.prod_toFinset _ distinct] using (show
        2101*(250100-2-((row.2.map Prod.fst).length+1))*
          (((row.2.map Prod.fst).map (fun q => q-2-((row.2.map Prod.fst).length+1))).prod) <
        2097*250101*((row.2.map Prod.fst).map (·+1)).prod from charge)
    have bad := Erdos1052PartialProduct.rational_obstruction_of_nat hk hl hcert
    have upper := Erdos1052PartialProduct.cardinal_partial_with_reserved_admissible sub hr hrR
      (fun z hz => (adm z hz).2) fat
    simp only [Nat.cast_ofNat] at upper
    rw [show (250100:ℚ)+1=250101 by norm_num] at upper
    exact (not_lt_of_ge upper) bad

/-- In the dyadic-index-four case, the odd part of the exponent has no factor
43. The certified phase uses only the seed primes 2753 and 65537. -/
theorem no_forty_three_when_t_four {a u : ℕ} (hu : Odd u) (ha : a = 2^4*u)
    (excluded : ∀ row ∈ records, a%(2*row.1) ≠ row.1) : ¬43∣u := by
  intro divides
  obtain ⟨m,hm⟩ := divides
  obtain ⟨k,hk⟩ := (Nat.odd_mul.mp (hm ▸ hu)).2
  have absent : a % 1376 ≠ 688 := excluded (688,[(2753,0),(65537,0)]) (by decide)
  change a = 16*u at ha
  clear * - absent hm hk ha
  omega

end ThickPricedPhases
