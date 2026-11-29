import OMAStatements.S_oeis_a186564

/-!
# Proof for OEIS A186564

We prove both the order-7 linear recurrence for `n ≥ 14` and the rational generating function for
`A186564(n)`, the count of `(n + 2) X 7` arrays over `0..2` whose adjacent `3 X 3` subblocks
commute.

Strategy:
1. Decouple column 1 of `A B = B A` for overlapping `3 X 3` blocks in a `3 X 4` strip to certify
   the exact 721 valid `3 X 4` strips (`adj34Tree` and row-indexed `byTop2Tree`).
2. Compute `a 1 = 12122` by 4-step DP on `adj34Tree`.
3. Join `byTop2Tree` with itself and check vertical commutativity (via transpose) to certify the
   exact 173 valid `4 X 4` blocks (`adj44Tree`).
4. Chain `adj44Tree` across 4 horizontal steps to certify all 2617 valid `4 X 7` transitions,
   supported on 585 active `3 X 7` top strips (`activeTree`), with the remaining 11537 strips
   having out-degree 0.
5. Verify a 32-class equitable partition (31 active classes plus 1 dead-end class) with sparse
   transition matrix `tRow`, prove `Walks n s = wNat n (clsOf s)` by induction on `n ≥ 1`, and
   deduce `a n = ∑ c < 32, cntCls c * wNat n c` for all `n ≥ 1`.
6. The recurrence residual `err k c` satisfies `err (k + 1) c = (tRow c) · err k` and vanishes
   identically at `k = 7`, hence for all `k ≥ 7` by induction, establishing both the recurrence
   for `n ≥ 14` and the power-series identity over `ℚ`.
-/

namespace OEISA186564Proof

open OMA.S_oeis_a186564

-- ============================================================================
-- Section 1: Generic BST and sorted-list library
-- ============================================================================

inductive BST (α : Type) where
  | leaf : BST α
  | node : BST α → ℕ → α → BST α → BST α

abbrev L {α : Type} : BST α := BST.leaf
abbrev N {α : Type} : BST α → ℕ → α → BST α → BST α := BST.node

def BST.lookup {α : Type} : BST α → ℕ → Option α
  | .leaf, _ => none
  | .node l k v r, x =>
    if x < k then l.lookup x
    else if k < x then r.lookup x
    else some v

def BST.lookupL (t : BST (List ℕ)) (x : ℕ) : List ℕ :=
  match t.lookup x with
  | some xs => xs
  | none => []

def BST.lookup0 (t : BST ℕ) (x : ℕ) : ℕ :=
  match t.lookup x with
  | some v => v
  | none => 0

def BST.toList {α : Type} : BST α → List (ℕ × α)
  | .leaf => []
  | .node l k v r => l.toList ++ (k, v) :: r.toList

def BST.inRange {α : Type} (lo hi : Option ℕ) : BST α → Bool
  | .leaf => true
  | .node l k _ r =>
    (match lo with | none => true | some a => a < k) &&
    (match hi with | none => true | some b => k < b) &&
    l.inRange lo (some k) && r.inRange (some k) hi

def BST.all {α : Type} (p : ℕ → α → Bool) : BST α → Bool
  | .leaf => true
  | .node l k v r => p k v && l.all p && r.all p

def BST.map {α β : Type} (f : ℕ → α → β) : BST α → BST β
  | .leaf => .leaf
  | .node l k v r => .node (l.map f) k (f k v) (r.map f)

def BST.sum {α : Type} (f : ℕ → α → ℕ) : BST α → ℕ
  | .leaf => 0
  | .node l k v r => l.sum f + f k v + r.sum f

def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a < b) && isStrictInc (b :: rest)

def memSorted (x : ℕ) : List ℕ → Bool
  | [] => false
  | a :: rest => if x == a then true else if x < a then false else memSorted x rest

def memBSTList (t : BST (List ℕ)) (k v : ℕ) : Bool :=
  memSorted v (t.lookupL k)

private lemma BST.mem_toList_bounds {α : Type} {t : BST α} {lo hi : Option ℕ}
    (hr : t.inRange lo hi = true) {k : ℕ} {v : α} (hm : (k, v) ∈ t.toList) :
    (∀ a, lo = some a → a < k) ∧ (∀ b, hi = some b → k < b) := by
  induction t generalizing lo hi with
  | leaf => cases hm
  | node l k0 v0 r ihl ihr =>
    simp only [BST.inRange, Bool.and_eq_true] at hr
    rcases hr with ⟨⟨⟨hlo, hhi⟩, hrl⟩, hrr⟩
    simp only [BST.toList, List.mem_append, List.mem_cons] at hm
    rcases hm with hml | heq | hmr
    · have ⟨h1, h2⟩ := ihl hrl hml
      refine ⟨h1, fun b hb => ?_⟩
      have hkk0 : k < k0 := h2 k0 rfl
      rw [hb] at hhi
      simp only [decide_eq_true_eq] at hhi
      omega
    · cases heq
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · rw [ha] at hlo; simpa using hlo
      · rw [hb] at hhi; simpa using hhi
    · have ⟨h1, h2⟩ := ihr hrr hmr
      refine ⟨fun a ha => ?_, h2⟩
      have hk0k : k0 < k := h1 k0 rfl
      rw [ha] at hlo
      simp only [decide_eq_true_eq] at hlo
      omega

private lemma BST.lookup_eq_some_iff {α : Type} {t : BST α} {lo hi : Option ℕ}
    (hr : t.inRange lo hi = true) (x : ℕ) (v : α) :
    t.lookup x = some v ↔ (x, v) ∈ t.toList := by
  induction t generalizing lo hi with
  | leaf => simp [BST.lookup, BST.toList]
  | node l k0 v0 r ihl ihr =>
    simp only [BST.inRange, Bool.and_eq_true] at hr
    rcases hr with ⟨⟨⟨_, _⟩, hrl⟩, hrr⟩
    simp only [BST.lookup, BST.toList, List.mem_append, List.mem_cons]
    split_ifs with h1 h2
    · rw [ihl hrl]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | h | h)
        · exact h
        · cases h; omega
        · have := (BST.mem_toList_bounds hrr h).1 k0 rfl; omega
    · rw [ihr hrr]
      constructor
      · intro h; exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · have := (BST.mem_toList_bounds hrl h).2 k0 rfl; omega
        · cases h; omega
        · exact h
    · have hxk : x = k0 := by omega
      subst hxk
      constructor
      · intro h; cases h; exact Or.inr (Or.inl rfl)
      · rintro (h | h | h)
        · have := (BST.mem_toList_bounds hrl h).2 x rfl; omega
        · cases h; rfl
        · have := (BST.mem_toList_bounds hrr h).1 x rfl; omega

private lemma BST.nodup_keys {α : Type} {t : BST α} {lo hi : Option ℕ}
    (hr : t.inRange lo hi = true) : (t.toList.map Prod.fst).Nodup := by
  induction t generalizing lo hi with
  | leaf => simp [BST.toList]
  | node l k0 v0 r ihl ihr =>
    simp only [BST.inRange, Bool.and_eq_true] at hr
    rcases hr with ⟨⟨⟨_, _⟩, hrl⟩, hrr⟩
    simp only [BST.toList, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
    refine ⟨ihl hrl, ⟨?_, ihr hrr⟩, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨⟨k, v⟩, hkv, hk⟩
      have := (BST.mem_toList_bounds hrr hkv).1 k0 rfl
      dsimp at hk; omega
    · intro a ha b hb hab
      subst hab
      rcases List.mem_map.mp ha with ⟨⟨k, v⟩, hkv, rfl⟩
      have hlt := (BST.mem_toList_bounds hrl hkv).2 k0 rfl
      simp only [List.mem_cons, List.mem_map] at hb
      rcases hb with rfl | ⟨⟨k', v'⟩, hkv', hk'⟩
      · omega
      · have hgt := (BST.mem_toList_bounds hrr hkv').1 k0 rfl
        omega

private lemma BST.all_iff {α : Type} (p : ℕ → α → Bool) (t : BST α) :
    t.all p = true ↔ ∀ kv ∈ t.toList, p kv.1 kv.2 = true := by
  induction t with
  | leaf => simp [BST.all, BST.toList]
  | node l k v r ihl ihr =>
    simp only [BST.all, Bool.and_eq_true, BST.toList, List.mem_append, List.mem_cons]
    rw [ihl, ihr]
    constructor
    · rintro ⟨⟨hp, hl⟩, hr⟩ kv (h | rfl | h)
      · exact hl kv h
      · exact hp
      · exact hr kv h
    · intro h
      exact ⟨⟨h (k, v) (Or.inr (Or.inl rfl)),
        fun kv hkv => h kv (Or.inl hkv)⟩,
        fun kv hkv => h kv (Or.inr (Or.inr hkv))⟩

private lemma BST.sum_eq {α : Type} (f : ℕ → α → ℕ) (t : BST α) :
    t.sum f = (t.toList.map fun kv => f kv.1 kv.2).sum := by
  induction t with
  | leaf => simp [BST.sum, BST.toList]
  | node l k v r ihl ihr =>
    simp only [BST.sum, BST.toList, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    rw [ihl, ihr]
    omega

private lemma BST.lookup_map {α β : Type} (f : ℕ → α → β) (t : BST α) (x : ℕ) :
    (t.map f).lookup x = (t.lookup x).map (f x) := by
  induction t with
  | leaf => rfl
  | node l k v r ihl ihr =>
    simp only [BST.map, BST.lookup]
    split_ifs with h1 h2
    · exact ihl
    · exact ihr
    · have hxk : x = k := by omega
      subst hxk; rfl

private lemma isStrictInc_pairwise {xs : List ℕ} (h : isStrictInc xs = true) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons b tail =>
      simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine List.Pairwise.cons (fun y hy => ?_) hpw
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hyt
      · exact h.1
      · exact lt_trans h.1 ((List.pairwise_cons.mp hpw).1 y hyt)

private lemma isStrictInc_nodup {xs : List ℕ} (h : isStrictInc xs = true) : xs.Nodup :=
  (isStrictInc_pairwise h).imp fun hlt => ne_of_lt hlt

private lemma memSorted_iff {xs : List ℕ} (h : isStrictInc xs = true) (x : ℕ) :
    memSorted x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memSorted]
  | cons a rest ih =>
    have hpw := isStrictInc_pairwise h
    have hrest : isStrictInc rest = true := by
      cases rest with
      | nil => rfl
      | cons b tail => simp only [isStrictInc, Bool.and_eq_true] at h; exact h.2
    simp only [memSorted, List.mem_cons]
    split_ifs with h1 h2
    · simp only [beq_iff_eq] at h1; subst h1; simp
    · simp only [beq_iff_eq] at h1
      constructor
      · intro hc; cases hc
      · rintro (rfl | hmem)
        · exact absurd rfl h1
        · have := (List.pairwise_cons.mp hpw).1 x hmem; omega
    · simp only [beq_iff_eq] at h1
      rw [ih hrest]
      constructor
      · intro hm; exact Or.inr hm
      · rintro (rfl | hm)
        · exact absurd rfl h1
        · exact hm

private lemma memBSTList_iff {t : BST (List ℕ)}
    (hr : t.inRange none none = true)
    (hi : t.all (fun _ vs => isStrictInc vs) = true) (k v : ℕ) :
    memBSTList t k v = true ↔ v ∈ t.lookupL k := by
  unfold memBSTList BST.lookupL
  cases hlk : t.lookup k with
  | none => simp [memSorted]
  | some xs =>
    have hmem := (BST.lookup_eq_some_iff hr k xs).mp hlk
    have hinc := (BST.all_iff _ t).mp hi (k, xs) hmem
    exact memSorted_iff hinc v

private lemma lookupL_nodup {t : BST (List ℕ)}
    (hr : t.inRange none none = true)
    (hi : t.all (fun _ vs => isStrictInc vs) = true) (k : ℕ) :
    (t.lookupL k).Nodup := by
  unfold BST.lookupL
  cases hlk : t.lookup k with
  | none => simp
  | some xs =>
    have hmem := (BST.lookup_eq_some_iff hr k xs).mp hlk
    exact isStrictInc_nodup ((BST.all_iff _ t).mp hi (k, xs) hmem)

private lemma sum_subtype_mem_nodup {N : ℕ} {xs : List ℕ}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < N) (f : ℕ → ℕ) :
    (∑ x : {y : Fin N // y.val ∈ xs}, f x.1.val) = (xs.map f).sum := by
  classical
  have h1 : (∑ x : {y : Fin N // y.val ∈ xs}, f x.1.val) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin N => y.val ∈ xs), f y.val := by
    simpa using (Finset.sum_subtype (Finset.univ.filter fun y : Fin N => y.val ∈ xs)
      (p := fun y : Fin N => y.val ∈ xs) (fun _ => by simp) (fun y => f y.val)).symm
  rw [h1]
  have hmap : (Finset.univ.filter (fun y : Fin N => y.val ∈ xs)).image Fin.val = xs.toFinset := by
    ext n
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hn; exact ⟨⟨n, hlt n hn⟩, hn, rfl⟩
  have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin N => y.val ∈ xs), f y.val =
      ∑ n ∈ xs.toFinset, f n := by
    rw [← hmap, Finset.sum_image (fun a _ b _ hab => Fin.ext hab)]
  rw [h2, List.sum_toFinset f hnd]

private lemma card_subtype_mem_nodup {N : ℕ} {xs : List ℕ}
    (hnd : xs.Nodup) (hlt : ∀ x ∈ xs, x < N) :
    Fintype.card {y : Fin N // y.val ∈ xs} = xs.length := by
  have h := sum_subtype_mem_nodup hnd hlt (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_one] at h
  exact h

private lemma sum_fin_eq_bst_sum {α : Type} {N : ℕ} {t : BST α}
    (hr : t.inRange none none = true)
    (hlt : t.all (fun k _ => decide (k < N)) = true)
    (g : ℕ → ℕ)
    (hzero : ∀ k < N, t.lookup k = none → g k = 0) :
    (∑ k : Fin N, g k.val) = t.sum (fun k _ => g k) := by
  classical
  let ks := t.toList.map Prod.fst
  have hnd : ks.Nodup := BST.nodup_keys hr
  have hklt : ∀ k ∈ ks, k < N := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨⟨k', v⟩, hkv, rfl⟩
    have := (BST.all_iff _ t).mp hlt (k', v) hkv
    simpa using this
  have hsplit : (∑ k : Fin N, g k.val) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val ∈ ks), g k.val := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro k _ hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    apply hzero k.val k.isLt
    cases hlk : t.lookup k.val with
    | none => rfl
    | some v =>
      exfalso
      apply hk
      exact List.mem_map.mpr ⟨(k.val, v), (BST.lookup_eq_some_iff hr k.val v).mp hlk, rfl⟩
  rw [hsplit]
  have hsub : (∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val ∈ ks), g k.val) =
      ∑ x : {y : Fin N // y.val ∈ ks}, g x.1.val := by
    simpa using Finset.sum_subtype (Finset.univ.filter fun y : Fin N => y.val ∈ ks)
      (p := fun y : Fin N => y.val ∈ ks) (fun _ => by simp) (fun y => g y.val)
  rw [hsub, sum_subtype_mem_nodup hnd hklt g, BST.sum_eq]
  simp [ks, List.map_map, Function.comp_def]

-- ============================================================================
-- Section 2: Concrete certified BSTs and kernel verification
-- ============================================================================

def adj34Tree : BST (List ℕ) :=
(N (N (N (N (N (N (N (N (N L 0 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] L) 1 [0,3,6,9,12,15,18,21,24] (N L 2 [0,3,6,9,12,15,18,21,24] L)) 3 [0,3,6,9,12,15,18,21,24] (N (N L 4 [0,3,6,9,12,15,18,21,24] L) 5 [0,3,6,9,12,15,18,21,24] L)) 6 [0,3,6,9,12,15,18,21,24] (N (N (N L 7 [0,3,6,9,12,15,18,21,24] L) 8 [0,3,6,9,12,15,18,21,24] (N L 9 [0] L)) 10 [0] (N (N L 11 [0] L) 12 [0] L))) 13 [0] (N (N (N (N L 14 [0] L) 15 [0] (N L 16 [0] L)) 17 [0] (N (N L 18 [0] L) 19 [0] L)) 20 [0] (N (N (N L 21 [0] L) 22 [0] L) 23 [0] (N (N L 24 [0] L) 25 [0] L)))) 26 [0] (N (N (N (N (N L 82 [0,9,18] L) 85 [0,9,18] (N L 88 [0,9,18] L)) 91 [0] (N (N L 94 [0] L) 97 [0] L)) 100 [0] (N (N (N L 103 [0] L) 106 [0] (N L 164 [0,9,18] L)) 167 [0,9,18] (N (N L 170 [0,9,18] L) 173 [0] L))) 176 [0] (N (N (N (N L 179 [0] L) 182 [0] (N L 185 [0] L)) 188 [0] (N (N L 243 [0] L) 246 [0] L)) 249 [0] (N (N (N L 252 [0] L) 255 [0] L) 258 [0] (N (N L 261 [0] L) 264 [0] L))))) 267 [0] (N (N (N (N (N (N L 325 [0] L) 328 [0] (N L 331 [0] L)) 334 [0] (N (N L 337 [0] L) 340 [0] L)) 343 [0] (N (N (N L 346 [0] L) 349 [0] (N L 407 [0] L)) 410 [0] (N (N L 413 [0] L) 416 [0] L))) 419 [0] (N (N (N (N L 422 [0] L) 425 [0] (N L 428 [0] L)) 431 [0] (N (N L 486 [0] L) 489 [0] L)) 492 [0] (N (N (N L 495 [0] L) 498 [0] L) 501 [0] (N (N L 504 [0] L) 507 [0] L)))) 510 [0] (N (N (N (N (N L 568 [0] L) 571 [0] (N L 574 [0] L)) 577 [0] (N (N L 580 [0] L) 583 [0] L)) 586 [0] (N (N (N L 589 [0] L) 592 [0] (N L 650 [0] L)) 653 [0] (N (N L 656 [0] L) 659 [0] L))) 662 [0] (N (N (N (N L 665 [0] L) 668 [0] (N L 671 [0] L)) 674 [0] (N (N L 729 [0,1,2,3,4,5,6,7,8] L) 757 [1,3,9] L)) 811 [3] (N (N (N L 842 [3] L) 893 [3] L) 975 [3] (N (N L 1012 [3] L) 1057 [3] L)))))) 1097 [3] (N (N (N (N (N (N (N L 1139 [3] L) 1221 [3] (N L 1267 [3] L)) 1303 [3] (N (N L 1385 [3] L) 1458 [0,1,2,3,4,5,6,7,8] L)) 1514 [2,4,6,10,12,18] (N (N (N L 1540 [6] L) 1622 [6] (N L 1704 [6] L)) 1769 [6] (N (N L 1786 [6] L) 1868 [6] L))) 1950 [6] (N (N (N (N L 2024 [6] L) 2032 [6] (N L 2114 [6] L)) 2187 [9,10,11,12,13,14,15,16,17] (N (N L 2188 [9,12,15] L) 2189 [9,12,15] L)) 2214 [9,10,11] (N (N (N L 2215 [9] L) 2216 [9] L) 2217 [1,9] (N (N L 2218 [9] L) 2219 [9] L)))) 2220 [9] (N (N (N (N (N L 2221 [9] L) 2222 [9] (N L 2223 [9] L)) 2224 [9] (N (N L 2225 [9] L) 2226 [9] L)) 2227 [9] (N (N (N L 2228 [9] L) 2229 [9] (N L 2230 [9] L)) 2231 [9] (N (N L 2232 [9] L) 2233 [9] L))) 2234 [9] (N (N (N (N L 2235 [9] L) 2236 [9] (N L 2237 [9] L)) 2238 [9] (N (N L 2239 [9] L) 2240 [9] L)) 2269 [3,9] (N (N (N L 2271 [1,3,9] L) 2277 [3] L) 2351 [9] (N (N L 2356 [9] L) 2433 [9] L))))) 2515 [9] (N (N (N (N (N (N L 2526 [9] L) 2597 [9] (N L 2679 [9] L)) 2761 [9] (N (N L 2843 [9] L) 2916 [9,10,11,12,13,14,15,16,17] L)) 2943 [12,13,14] (N (N (N L 2972 [10,12] L) 2998 [7,12] (N L 3028 [2,4,6,10,12,18] L)) 3080 [12] (N (N L 3113 [12] L) 3162 [12] L))) 3198 [12] (N (N (N (N L 3236 [12] L) 3244 [12] (N L 3283 [12] L)) 3326 [12] (N (N L 3408 [12] L) 3453 [12] L)) 3490 [12] (N (N (N L 3572 [12] L) 3645 [9,10,11,12,13,14,15,16,17] L) 3672 [15,16,17] (N (N L 3700 [14,15] L) 3727 [15] L)))) 3785 [5,7,11,13,15,19,21] (N (N (N (N (N L 3809 [15] L) 3839 [7,15] (N L 3891 [15] L)) 3955 [15] (N (N L 3973 [15] L) 4040 [15] L)) 4055 [15] (N (N (N L 4137 [15] L) 4173 [15] L) 4210 [15] (N (N L 4219 [15] L) 4301 [15] L))) 4374 [18,19,20,21,22,23,24,25,26] (N (N (N (N L 4375 [18,21,24] L) 4376 [18,21,24] (N L 4428 [18,19,20] L)) 4429 [18] (N (N L 4430 [18] L) 4431 [11,18] L)) 4432 [18] (N (N (N L 4433 [18] L) 4434 [2,10,18] L) 4435 [18] (N (N L 4436 [18] L) 4437 [18] L))))))) 4438 [18] (N (N (N (N (N (N (N (N L 4439 [18] L) 4440 [18] (N L 4441 [18] L)) 4442 [18] (N (N L 4443 [18] L) 4444 [18] L)) 4445 [18] (N (N (N L 4446 [18] L) 4447 [18] (N L 4448 [18] L)) 4449 [18] (N (N L 4450 [18] L) 4451 [18] L))) 4452 [18] (N (N (N (N L 4453 [18] L) 4454 [18] (N L 4456 [15,18] L)) 4538 [6,12,18] (N (N L 4540 [6,12,18] L) 4542 [2,4,6,10,12,18] L)) 4546 [6] (N (N (N L 4548 [6] L) 4554 [6] L) 4620 [18] (N (N L 4650 [10] L) 4702 [18] L)))) 4784 [18] (N (N (N (N (N L 4866 [18] L) 4948 [18] (N L 5030 [18] L)) 5103 [18,19,20,21,22,23,24,25,26] (N (N L 5157 [21,22,23] L) 5185 [21] L)) 5214 [16,21] (N (N (N L 5245 [5,13,21] L) 5267 [21] (N L 5299 [5,7,11,13,15,19,21] L)) 5349 [21] (N (N L 5421 [21] L) 5431 [21] L))) 5461 [13] (N (N (N (N L 5469 [21] L) 5513 [21] (N L 5595 [21] L)) 5677 [21] (N (N L 5759 [21] L) 5832 [18,19,20,21,22,23,24,25,26] L)) 5886 [24,25,26] (N (N (N L 5914 [24] L) 5971 [17,24] L) 5996 [24] (N (N L 6056 [8,14,16,20,22,24] L) 6078 [24] L))))) 6141 [24] (N (N (N (N (N (N L 6160 [24] L) 6226 [24] (N L 6242 [24] L)) 6272 [16] (N (N L 6324 [24] L) 6396 [24] L)) 6406 [24] (N (N (N L 6488 [24] L) 6643 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] (N L 6651 [3] L)) 6652 [0] (N (N L 6661 [0] L) 6805 [9] L))) 6807 [9] (N (N (N (N L 6813 [9] L) 6889 [0] (N L 6898 [0] L)) 6907 [0] (N (N L 7135 [0] L) 7144 [0] L)) 7153 [0] (N (N (N L 7462 [6] L) 7536 [13] L) 7570 [10] (N (N L 7618 [4] L) 7655 [1] L)))) 8265 [17] (N (N (N (N (N L 8327 [11] L) 8347 [8] (N L 8593 [7] L)) 8865 [13] (N (N L 8866 [10] L) 8868 [4] L)) 8869 [1] (N (N (N L 8994 [21] L) 9074 [12] (N L 9076 [12] L)) 9078 [12] (N (N L 9082 [12] L) 9084 [12] L))) 9090 [12] (N (N (N (N L 9158 [3] L) 9169 [3] (N L 9679 [7] L)) 9723 [25] (N (N L 9756 [22] L) 9805 [16] L)) 9841 [13] (N (N (N L 9887 [7] L) 9895 [15] L) 9926 [4] (N (N L 10513 [23] L) 10598 [14] L)))))) 10816 [16] (N (N (N (N (N (N (N L 11079 [23] L) 11080 [20] (N L 11082 [14] L)) 11083 [11] (N (N L 11085 [5] L) 11086 [2] L)) 11089 [19] (N (N (N L 11095 [10] L) 11263 [24] (N L 11301 [13] L)) 11345 [15] (N (N L 11347 [15] L) 11351 [15] L))) 11353 [15] (N (N (N (N L 11355 [15] L) 11359 [15] (N L 11361 [15] L)) 11509 [21] (N (N L 11517 [21] L) 11896 [8] L)) 12027 [25] (N (N (N L 12064 [22] L) 12112 [16] L) 12328 [24] (N (N L 12784 [26] L) 12869 [17] L)))) 13039 [25] (N (N (N (N (N L 13286 [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] L) 13294 [6] (N L 13295 [0] L)) 13302 [6] (N (N L 13303 [3] L) 13304 [0] L)) 13450 [18] (N (N (N L 13456 [18] L) 13532 [0] (N L 13541 [0] L)) 13550 [0] (N (N L 13610 [18] L) 13612 [18] L))) 13614 [18] (N (N (N (N L 13618 [18] L) 13620 [18] (N L 13626 [18] L)) 13696 [9] (N (N L 13711 [9] L) 13778 [0] L)) 13787 [0] (N (N (N L 13796 [0] L) 14179 [23] L) 14261 [5] (N (N L 14343 [22] L) 14383 [19] L))))) 14425 [13] (N (N (N (N (N (N L 14468 [10] L) 14507 [4] (N L 15072 [26] L)) 15140 [20] (N (N L 15154 [17] L) 15236 [8] L)) 15508 [17] (N (N (N L 15509 [11] L) 15516 [16] (N L 15517 [13] L)) 15518 [10] (N (N L 15519 [7] L) 15520 [4] L))) 15521 [1] (N (N (N (N L 15719 [15] L) 15727 [15] (N L 15735 [15] L)) 15881 [21] (N (N L 15883 [21] L) 15887 [21] L)) 15889 [21] (N (N (N L 15891 [21] L) 15895 [21] L) 15897 [21] (N (N L 15965 [12] L) 15982 [12] L)))) 16484 [14] (N (N (N (N (N L 16612 [25] L) 16654 [22] (N L 16694 [16] L)) 16739 [13] (N (N L 17411 [23] L) 17459 [17] L)) 17730 [26] (N (N (N L 17731 [23] L) 17732 [20] L) 17733 [17] (N (N L 17734 [14] L) 17735 [11] L))) 17736 [8] (N (N (N (N L 17737 [5] L) 17738 [2] (N L 17952 [16] L)) 18152 [24] (N (N L 18158 [24] L) 18160 [24] L)) 18164 [24] (N (N (N L 18166 [24] L) 18168 [24] L) 18707 [23] (N (N L 18925 [25] L) 19682 [26] L))))))))

def byTop2Tree : BST (List ℕ) :=
(N (N (N (N (N (N (N (N (N L 0 [0,1,2,3,4,5,6,7,8,27,40,54,80] L) 1 [0,1,2,27,39,54,79] (N L 2 [0,1,2,27,54,78] L)) 9 [0] (N (N L 13 [27] L) 18 [0] L)) 26 [54] (N (N (N L 27 [0,27,54] L) 36 [0] (N L 40 [0,40,80] L)) 45 [0] (N (N L 53 [27] L) 54 [0,27,54] L))) 63 [0] (N (N (N (N L 72 [0] L) 80 [0,40,80] (N L 81 [0,1,2,3,4,5,6,7,8,27,39,54,79] L)) 82 [0,1,2,27,54,78] (N (N L 83 [0,1,2,27,54] L) 162 [0,1,2,3,4,5,6,7,8,27,54,78] L)) 163 [0,1,2,27,54] (N (N (N L 164 [0,1,2,27,54] L) 244 [0,1,2,3,4,5,6,7,8,9,10,11,27,36,54,63,76] L) 271 [9,36,63] (N (N L 298 [9,36,63] L) 325 [0,1,2,3,4,5,6,7,8,12,13,14,27,53,54,75] L)))) 365 [13,53] (N (N (N (N (N L 406 [0,1,2,3,4,5,6,7,8,15,16,17,27,51,54] L) 488 [0,1,2,3,4,5,6,7,8,18,19,20,27,45,54,72] (N L 515 [18,45,72] L)) 542 [18,45,72] (N (N L 569 [0,1,2,3,4,5,6,7,8,21,22,23,27,54] L) 650 [0,1,2,3,4,5,6,7,8,24,25,26,27,54] L)) 729 [27] (N (N (N L 730 [27] L) 731 [27] L) 732 [27,28,29] (N (N L 733 [27,28,29] L) 734 [27,28,29] L))) 738 [27] (N (N (N (N L 747 [27] L) 756 [27] (N L 759 [27] L)) 765 [27] (N (N L 773 [27] L) 774 [27] L)) 783 [27] (N (N (N L 786 [27] L) 792 [27] L) 801 [27] (N (N L 810 [30] L) 813 [27,28,29] L))))) 814 [27,28,29] (N (N (N (N (N (N L 815 [27,28,29] L) 840 [0] (N L 891 [33] L)) 894 [27,28,29] (N (N L 895 [27,28,29] L) 896 [27,28,29] L)) 973 [27] (N (N (N L 1003 [37] L) 1053 [27] L) 1054 [30] (N (N L 1066 [54] L) 1080 [0] L))) 1084 [10] (N (N (N (N L 1093 [27] L) 1106 [54] (N L 1120 [0] L)) 1133 [27] (N (N L 1134 [31] L) 1135 [33] L)) 1217 [27] (N (N (N L 1247 [47] L) 1274 [46] L) 1298 [30] (N (N L 1328 [20] L) 1378 [27] L)))) 1379 [33] (N (N (N (N (N L 1458 [54] L) 1459 [54] (N L 1460 [54] L)) 1464 [54,55,56] (N (N L 1465 [54,55,56] L) 1466 [54,55,56] L)) 1467 [54] (N (N (N L 1476 [54] L) 1485 [54] L) 1491 [54] (N (N L 1494 [54] L) 1503 [54] L))) 1512 [54] (N (N (N (N L 1518 [54] L) 1521 [54] (N L 1530 [54] L)) 1539 [57] (N (N L 1545 [54,55,56] L) 1546 [54,55,56] L)) 1547 [54,55,56] (N (N (N L 1599 [27] L) 1620 [60] L) 1626 [54,55,56] (N (N L 1627 [54,55,56] L) 1628 [54,55,56] L)))))) 1650 [30] (N (N (N (N (N (N (N L 1653 [27] L) 1680 [0] (N L 1702 [54] L)) 1735 [65] (N (N L 1762 [64] L) 1783 [57] L)) 1843 [37] (N (N (N L 1864 [60] L) 1897 [38] (N L 1924 [10] L)) 1946 [54] (N (N L 2006 [74] L) 2026 [54] L))) 2027 [57] (N (N (N (N L 2087 [47] L) 2106 [54] (N L 2108 [60] L)) 2133 [27] (N (N L 2146 [54] L) 2160 [0] L)) 2168 [20] (N (N (N L 2173 [27] L) 2186 [54] L) 2187 [0,27,54] (N (N L 2188 [0,27,54] L) 2189 [0,27,54] L)))) 2196 [0] (N (N (N (N (N L 2200 [0] L) 2205 [0] (N L 2213 [27] L)) 2214 [0,27,54] (N (N L 2223 [0] L) 2232 [0] L)) 2240 [0] (N (N (N L 2241 [0,27,54] L) 2250 [0] L) 2259 [0] (N (N L 2268 [0,27,54] L) 2269 [0,27,54] L))) 2270 [0,27,54] (N (N (N (N L 2277 [3] L) 2281 [4] (N L 2304 [39] L)) 2349 [0,27,54] (N (N L 2350 [0,27,54] L) 2351 [0,27,54] L)) 2358 [6] (N (N (N L 2362 [8] L) 2385 [78] L) 2430 [10] (N (N L 2431 [9,36,63] L) 2440 [0] L))))) 2458 [9,36,63] (N (N (N (N (N (N L 2485 [9,36,63] L) 2521 [3] (N L 2525 [0] L)) 2548 [12] (N (N L 2575 [75] L) 2602 [6] L)) 2606 [4] (N (N (N L 2629 [51] L) 2674 [20] L) 2675 [18,45,72] (N (N L 2684 [0] L) 2702 [18,45,72] L))) 2729 [18,45,72] (N (N (N (N L 2765 [3] L) 2819 [21] (N L 2846 [6] L)) 2873 [24] (N (N L 2916 [27] L) 2917 [27] L)) 2918 [27] (N (N (N L 2925 [27] L) 2928 [27] L) 2933 [27] (N (N L 2934 [27] L) 2943 [27] L)))) 2952 [27] (N (N (N (N (N L 2955 [27,67] L) 2961 [27] (N L 2970 [27] L)) 2979 [27] (N (N L 2982 [27] L) 2988 [27] L)) 2995 [27,67] (N (N (N L 2997 [66] L) 3006 [30] L) 3009 [31] (N (N L 3014 [32] L) 3087 [33] L))) 3090 [35] (N (N (N (N L 3159 [1,41] L) 3160 [0,40,80] (N L 3161 [39,79] L)) 3169 [27] (N (N L 3189 [37] L) 3240 [0,40,80] L)) 3241 [39,79] (N (N (N L 3242 [78] L) 3250 [30] L) 3253 [27] (N (N L 3266 [54] L) 3270 [10] L))))))) 3280 [0,40,80] (N (N (N (N (N (N (N (N L 3293 [27] L) 3320 [0,40,80] (N L 3321 [39,79] L)) 3322 [78] (N (N L 3331 [33] L) 3334 [31] L)) 3413 [27] (N (N (N L 3433 [47] L) 3485 [12] (N L 3494 [30] L)) 3514 [20] (N (N L 3551 [49] L) 3565 [13,53] L))) 3566 [51] (N (N (N (N L 3575 [33] L) 3578 [27] (N L 3605 [13,53] L)) 3645 [54] (N (N L 3646 [54] L) 3647 [54] L)) 3654 [54] (N (N (N L 3660 [54] L) 3663 [54] L) 3672 [54] (N (N L 3681 [54] L) 3687 [54] L)))) 3690 [54] (N (N (N (N (N L 3699 [54] L) 3708 [54] (N L 3714 [54] L)) 3717 [54] (N (N L 3735 [57] L) 3741 [59] L)) 3816 [60] (N (N (N L 3898 [54] L) 3948 [64] L) 3979 [57] (N (N L 3981 [54] L) 4012 [68] L))) 4029 [37] (N (N (N (N L 4050 [70] L) 4051 [69] (N L 4060 [60] L)) 4062 [58] (N (N L 4066 [54] L) 4080 [40] L)) 4090 [30] (N (N (N L 4093 [27] L) 4110 [10] L) 4120 [0] (N (N L 4133 [27] L) 4142 [54] L))))) 4192 [74] (N (N (N (N (N (N L 4213 [27] L) 4223 [57] (N L 4273 [47] L)) 4283 [77] (N (N L 4293 [27] L) 4304 [60] L)) 4306 [54] (N (N (N L 4320 [0] L) 4333 [27] L) 4346 [54] (N (N L 4354 [20] L) 4360 [0] L))) 4373 [27] (N (N (N (N L 4374 [0,27,54] L) 4375 [0,27,54] (N L 4376 [0,27,54] L)) 4383 [0] (N (N L 4392 [0] L) 4400 [0] L)) 4401 [0,27,54] (N (N (N L 4410 [0] L) 4419 [0] L) 4428 [0,27,54] (N (N L 4437 [0] L) 4446 [0] L)))) 4455 [0,27,54] (N (N (N (N (N L 4456 [0,27,54] L) 4457 [0,27,54] (N L 4473 [3] L)) 4481 [4] (N (N L 4527 [39] L) 4536 [0,27,54] L)) 4537 [0,27,54] (N (N (N L 4538 [0,27,54] L) 4554 [6] L) 4562 [8] (N (N L 4608 [78] L) 4618 [9,36,63] L))) 4636 [0] (N (N (N (N L 4645 [9,36,63] L) 4672 [9,36,63] (N L 4717 [3] L)) 4771 [12] (N (N L 4798 [6] L) 4825 [15] L)) 4852 [51] (N (N (N L 4860 [20] L) 4861 [19] L) 4862 [18,45,72] (N (N L 4870 [10] L) 4880 [0] L)))))) 4889 [18,45,72] (N (N (N (N (N (N (N L 4916 [18,45,72] L) 4961 [3] (N L 5042 [6] L)) 5096 [24] (N (N L 5103 [27] L) 5104 [27] L)) 5105 [27] (N (N (N L 5112 [27] L) 5121 [27] (N L 5124 [27] L)) 5128 [27] (N (N L 5130 [27] L) 5139 [27] L))) 5148 [27] (N (N (N (N L 5151 [27] L) 5157 [27] (N L 5166 [27] L)) 5175 [27] (N (N L 5178 [27] L) 5202 [30] L)) 5209 [31] (N (N (N L 5220 [66] L) 5283 [33] L) 5286 [34] (N (N L 5290 [35] L) 5365 [27] L)))) 5383 [0] (N (N (N (N (N L 5440 [0] L) 5446 [30] (N L 5453 [27] L)) 5464 [39] (N (N L 5480 [0] L) 5527 [33] L)) 5534 [31] (N (N (N L 5545 [78] L) 5557 [43] L) 5609 [27] (N (N L 5619 [47] L) 5647 [46] L))) 5670 [50] (N (N (N (N L 5671 [49] L) 5672 [48] (N L 5680 [40] L)) 5690 [30] (N (N L 5693 [27] L) 5700 [20] L)) 5708 [12] (N (N (N L 5710 [10] L) 5720 [0] L) 5771 [33] (N (N L 5789 [51] L) 5828 [52] L))))) 5832 [54] (N (N (N (N (N (N L 5833 [54] L) 5834 [54] (N L 5841 [54] L)) 5850 [54] (N (N L 5856 [54] L) 5859 [54] L)) 5868 [54] (N (N (N L 5877 [54] L) 5883 [54] L) 5886 [54] (N (N L 5895 [54] L) 5904 [54] L))) 5910 [54] (N (N (N (N L 5931 [57] L) 5937 [58] (N L 6012 [60] L)) 6018 [62] (N (N L 6076 [27] L) 6094 [54] L)) 6157 [66] (N (N (N L 6175 [57] L) 6181 [54] L) 6195 [27,67] (N (N L 6235 [27,67] L) 6256 [60] L)))) 6262 [58] (N (N (N (N (N L 6289 [71] L) 6318 [2] (N L 6319 [1,41] L)) 6320 [0,40,80] (N (N L 6338 [54] L) 6378 [74] L)) 6399 [1,41] (N (N (N L 6400 [0,40,80] L) 6401 [39,79] L) 6419 [57] (N (N L 6459 [47] L) 6480 [0,40,80] L))) 6481 [39,79] (N (N (N (N L 6482 [78] L) 6490 [70] (N L 6493 [27] L)) 6500 [60] (N (N L 6506 [54] L) 6510 [50] L)) 6520 [0,40,80] (N (N (N L 6530 [30] L) 6533 [27] L) 6540 [20] (N (N L 6550 [10] L) 6560 [0,40,80] L))))))))

def adj44Tree : BST (List ℕ) :=
(N (N (N (N (N (N (N L 0 [0,1,2,3,4,5,6,7,8,27,40,54,80] L) 1 [0,3,6,27,54] (N L 2 [0,3,6,27,54] L)) 9 [0,27,54] (N (N L 18 [0,27,54] L) 27 [0,1,2] L)) 36 [0] (N (N (N L 40 [0] L) 45 [0] L) 54 [0,1,2] (N (N L 63 [0] L) 72 [0] L))) 80 [0] (N (N (N (N L 2187 [0] L) 2188 [0] (N L 2189 [0] L)) 2196 [0] (N (N L 2205 [0] L) 2214 [0] L)) 2223 [0] (N (N (N L 2232 [0] L) 2241 [0] L) 2250 [0] (N (N L 2259 [0] L) 4374 [0] L)))) 4375 [0] (N (N (N (N (N L 4376 [0] L) 4383 [0] (N L 4392 [0] L)) 4401 [0] (N (N L 4410 [0] L) 4419 [0] L)) 4428 [0] (N (N (N L 4437 [0] L) 4446 [0] L) 6561 [0,1,2,3,4,5,6,7,8,27,54] (N (N L 6643 [1] L) 13122 [0,1,2,3,4,5,6,7,8,27,54] L))) 13286 [2] (N (N (N (N L 19764 [9,10,11] L) 21960 [9] L) 24156 [9] (N (N L 26325 [12,13,14] L) 32886 [15,16,17] L)) 39528 [18,19,20] (N (N (N L 41724 [18] L) 43920 [18] L) 46089 [21,22,23] (N (N L 52650 [24,25,26] L) 59293 [27,28,29] L))))) 59320 [27,28,29] (N (N (N (N (N (N L 59347 [27,28,29] L) 81280 [37] (N L 103240 [46] L)) 118586 [54,55,56] (N (N L 118613 [54,55,56] L) 118640 [54,55,56] L)) 140600 [65] (N (N (N L 162560 [74] L) 177879 [0] L) 177906 [0] (N (N L 177933 [0] L) 179361 [27] L))) 180075 [0] (N (N (N (N L 180102 [0] L) 180129 [0] (N L 182271 [0] L)) 182298 [0] (N (N L 182325 [0] L) 184440 [3] L)) 191001 [6] (N (N (N L 206400 [12] L) 228360 [21] L) 232725 [24] (N (N L 243760 [31] L) 265720 [40] L)))) 287680 [49] (N (N (N (N (N L 303080 [59] L) 325040 [68] (N L 347000 [77] L)) 355758 [0] (N (N L 355785 [0] L) 355812 [0] L)) 357954 [0] (N (N (N L 357981 [0] L) 358008 [0] L) 358722 [54] (N (N L 360150 [0] L) 360177 [0] L))) 360204 [0] (N (N (N (N L 362319 [3] L) 368880 [6] L) 386475 [12] (N (N L 390840 [15] L) 412800 [24] L)) 428200 [34] (N (N (N L 450160 [43] L) 472120 [52] L) 487520 [62] (N (N L 509480 [71] L) 531440 [80] L))))))

def activeTree : BST (ℕ × List ℕ) :=
(N (N (N (N (N (N (N (N (N (N L 0 (0,[0,1,2,3,4,5,6,7,8,729,730,731,732,733,734,735,736,737,1093,1458,1459,1460,1461,1462,1463,1464,1465,1466,2186]) L) 1 (1,[0,3,6,729,732,735,1458,1461,1464]) L) 2 (1,[0,3,6,729,732,735,1458,1461,1464]) (N L 243 (2,[0,1,2,3,4,5,6,7,8,729,730,731,732,733,734,735,736,737,1458,1459,1460,1461,1462,1463,1464,1465,1466]) L)) 244 (1,[0,3,6,729,732,735,1458,1461,1464]) (N (N (N L 245 (1,[0,3,6,729,732,735,1458,1461,1464]) L) 486 (2,[0,1,2,3,4,5,6,7,8,729,730,731,732,733,734,735,736,737,1458,1459,1460,1461,1462,1463,1464,1465,1466]) L) 487 (1,[0,3,6,729,732,735,1458,1461,1464]) (N L 488 (1,[0,3,6,729,732,735,1458,1461,1464]) L))) 729 (3,[0,1,2,3,4,5,6,7,8]) (N (N (N (N L 730 (4,[0,3,6]) L) 731 (4,[0,3,6]) L) 972 (3,[0,1,2,3,4,5,6,7,8]) (N L 973 (4,[0,3,6]) L)) 974 (4,[0,3,6]) (N (N L 1093 (5,[0]) L) 1215 (3,[0,1,2,3,4,5,6,7,8]) (N L 1216 (4,[0,3,6]) L)))) 1217 (4,[0,3,6]) (N (N (N (N (N L 1458 (3,[0,1,2,3,4,5,6,7,8]) L) 1459 (4,[0,3,6]) L) 1460 (4,[0,3,6]) (N L 1701 (3,[0,1,2,3,4,5,6,7,8]) L)) 1702 (4,[0,3,6]) (N (N L 1703 (4,[0,3,6]) L) 1944 (3,[0,1,2,3,4,5,6,7,8]) (N L 1945 (4,[0,3,6]) L))) 1946 (4,[0,3,6]) (N (N (N (N L 2186 (5,[0]) L) 1594323 (6,[0,1,2,3,4,5,6,7,8]) L) 1594324 (7,[0,3,6]) (N L 1594325 (7,[0,3,6]) L)) 1594566 (6,[0,1,2,3,4,5,6,7,8]) (N (N L 1594567 (7,[0,3,6]) L) 1594568 (7,[0,3,6]) (N L 1594809 (6,[0,1,2,3,4,5,6,7,8]) L))))) 1594810 (7,[0,3,6]) (N (N (N (N (N (N L 1594811 (7,[0,3,6]) L) 1595052 (6,[0,1,2,3,4,5,6,7,8]) L) 1595053 (7,[0,3,6]) (N L 1595054 (7,[0,3,6]) L)) 1595295 (6,[0,1,2,3,4,5,6,7,8]) (N (N (N L 1595296 (7,[0,3,6]) L) 1595297 (7,[0,3,6]) L) 1595538 (6,[0,1,2,3,4,5,6,7,8]) (N L 1595539 (7,[0,3,6]) L))) 1595540 (7,[0,3,6]) (N (N (N (N L 1595781 (6,[0,1,2,3,4,5,6,7,8]) L) 1595782 (7,[0,3,6]) L) 1595783 (7,[0,3,6]) (N L 1596024 (6,[0,1,2,3,4,5,6,7,8]) L)) 1596025 (7,[0,3,6]) (N (N L 1596026 (7,[0,3,6]) L) 1596267 (6,[0,1,2,3,4,5,6,7,8]) (N L 1596268 (7,[0,3,6]) L)))) 1596269 (7,[0,3,6]) (N (N (N (N (N L 3188646 (6,[0,1,2,3,4,5,6,7,8]) L) 3188647 (7,[0,3,6]) L) 3188648 (7,[0,3,6]) (N L 3188889 (6,[0,1,2,3,4,5,6,7,8]) L)) 3188890 (7,[0,3,6]) (N (N L 3188891 (7,[0,3,6]) L) 3189132 (6,[0,1,2,3,4,5,6,7,8]) (N L 3189133 (7,[0,3,6]) L))) 3189134 (7,[0,3,6]) (N (N (N (N L 3189375 (6,[0,1,2,3,4,5,6,7,8]) L) 3189376 (7,[0,3,6]) L) 3189377 (7,[0,3,6]) (N L 3189618 (6,[0,1,2,3,4,5,6,7,8]) L)) 3189619 (7,[0,3,6]) (N (N L 3189620 (7,[0,3,6]) L) 3189861 (6,[0,1,2,3,4,5,6,7,8]) (N L 3189862 (7,[0,3,6]) L)))))) 3189863 (7,[0,3,6]) (N (N (N (N (N (N (N L 3190104 (6,[0,1,2,3,4,5,6,7,8]) L) 3190105 (7,[0,3,6]) L) 3190106 (7,[0,3,6]) (N L 3190347 (6,[0,1,2,3,4,5,6,7,8]) L)) 3190348 (7,[0,3,6]) (N (N (N L 3190349 (7,[0,3,6]) L) 3190590 (6,[0,1,2,3,4,5,6,7,8]) L) 3190591 (7,[0,3,6]) (N L 3190592 (7,[0,3,6]) L))) 4782969 (8,[0,1,2,3,4,5,6,7,8,729,730,731,732,733,734,735,736,737,1458,1459,1460,1461,1462,1463,1464,1465,1466]) (N (N (N (N L 4783212 (8,[0,1,2,3,4,5,6,7,8,729,730,731,732,733,734,735,736,737,1458,1459,1460,1461,1462,1463,1464,1465,1466]) L) 4783455 (8,[0,1,2,3,4,5,6,7,8,729,730,731,732,733,734,735,736,737,1458,1459,1460,1461,1462,1463,1464,1465,1466]) L) 4783698 (9,[0,1,2,3,4,5,6,7,8]) (N L 4783941 (9,[0,1,2,3,4,5,6,7,8]) L)) 4784184 (9,[0,1,2,3,4,5,6,7,8]) (N (N L 4784427 (9,[0,1,2,3,4,5,6,7,8]) L) 4784670 (9,[0,1,2,3,4,5,6,7,8]) (N L 4784913 (9,[0,1,2,3,4,5,6,7,8]) L)))) 4785157 (10,[1,730,1459]) (N (N (N (N (N L 4785400 (10,[1,730,1459]) L) 4785643 (10,[1,730,1459]) L) 4785886 (11,[1]) (N L 4786129 (11,[1]) L)) 4786372 (11,[1]) (N (N L 4786615 (11,[1]) L) 4786858 (11,[1]) (N L 4787101 (11,[1]) L))) 6377292 (12,[0,1,2,3,4,5,6,7,8]) (N (N (N (N L 6377535 (12,[0,1,2,3,4,5,6,7,8]) L) 6377778 (12,[0,1,2,3,4,5,6,7,8]) L) 6378021 (12,[0,1,2,3,4,5,6,7,8]) (N L 6378264 (12,[0,1,2,3,4,5,6,7,8]) L)) 6378507 (12,[0,1,2,3,4,5,6,7,8]) (N (N L 6378750 (12,[0,1,2,3,4,5,6,7,8]) L) 6378993 (12,[0,1,2,3,4,5,6,7,8]) (N L 6379236 (12,[0,1,2,3,4,5,6,7,8]) L))))) 6379480 (13,[1]) (N (N (N (N (N (N L 6379723 (13,[1]) L) 6379966 (13,[1]) L) 6380209 (13,[1]) (N L 6380452 (13,[1]) L)) 6380695 (13,[1]) (N (N L 6380938 (13,[1]) L) 6381181 (13,[1]) (N L 6381424 (13,[1]) L))) 7971615 (12,[0,1,2,3,4,5,6,7,8]) (N (N (N (N L 7971858 (12,[0,1,2,3,4,5,6,7,8]) L) 7972101 (12,[0,1,2,3,4,5,6,7,8]) L) 7972344 (12,[0,1,2,3,4,5,6,7,8]) (N L 7972587 (12,[0,1,2,3,4,5,6,7,8]) L)) 7972830 (12,[0,1,2,3,4,5,6,7,8]) (N (N L 7973073 (12,[0,1,2,3,4,5,6,7,8]) L) 7973316 (12,[0,1,2,3,4,5,6,7,8]) (N L 7973559 (12,[0,1,2,3,4,5,6,7,8]) L)))) 7973803 (13,[1]) (N (N (N (N (N L 7974046 (13,[1]) L) 7974289 (13,[1]) L) 7974532 (13,[1]) (N L 7974775 (13,[1]) L)) 7975018 (13,[1]) (N (N L 7975261 (13,[1]) L) 7975504 (13,[1]) (N L 7975747 (13,[1]) L))) 9565938 (8,[0,1,2,3,4,5,6,7,8,729,730,731,732,733,734,735,736,737,1458,1459,1460,1461,1462,1463,1464,1465,1466]) (N (N (N (N L 9566181 (8,[0,1,2,3,4,5,6,7,8,729,730,731,732,733,734,735,736,737,1458,1459,1460,1461,1462,1463,1464,1465,1466]) L) 9566424 (8,[0,1,2,3,4,5,6,7,8,729,730,731,732,733,734,735,736,737,1458,1459,1460,1461,1462,1463,1464,1465,1466]) L) 9566667 (9,[0,1,2,3,4,5,6,7,8]) (N L 9566910 (9,[0,1,2,3,4,5,6,7,8]) L)) 9567153 (9,[0,1,2,3,4,5,6,7,8]) (N (N L 9567396 (9,[0,1,2,3,4,5,6,7,8]) L) 9567639 (9,[0,1,2,3,4,5,6,7,8]) (N L 9567882 (9,[0,1,2,3,4,5,6,7,8]) L))))))) 9570314 (10,[2,731,1460]) (N (N (N (N (N (N (N (N L 9570557 (10,[2,731,1460]) L) 9570800 (10,[2,731,1460]) L) 9571043 (11,[2]) (N L 9571286 (11,[2]) L)) 9571529 (11,[2]) (N (N (N L 9571772 (11,[2]) L) 9572015 (11,[2]) L) 9572258 (11,[2]) (N L 11160261 (12,[0,1,2,3,4,5,6,7,8]) L))) 11160504 (12,[0,1,2,3,4,5,6,7,8]) (N (N (N (N L 11160747 (12,[0,1,2,3,4,5,6,7,8]) L) 11160990 (12,[0,1,2,3,4,5,6,7,8]) L) 11161233 (12,[0,1,2,3,4,5,6,7,8]) (N L 11161476 (12,[0,1,2,3,4,5,6,7,8]) L)) 11161719 (12,[0,1,2,3,4,5,6,7,8]) (N (N L 11161962 (12,[0,1,2,3,4,5,6,7,8]) L) 11162205 (12,[0,1,2,3,4,5,6,7,8]) (N L 11164637 (13,[2]) L)))) 11164880 (13,[2]) (N (N (N (N (N L 11165123 (13,[2]) L) 11165366 (13,[2]) L) 11165609 (13,[2]) (N L 11165852 (13,[2]) L)) 11166095 (13,[2]) (N (N L 11166338 (13,[2]) L) 11166581 (13,[2]) (N L 12754584 (12,[0,1,2,3,4,5,6,7,8]) L))) 12754827 (12,[0,1,2,3,4,5,6,7,8]) (N (N (N (N L 12755070 (12,[0,1,2,3,4,5,6,7,8]) L) 12755313 (12,[0,1,2,3,4,5,6,7,8]) L) 12755556 (12,[0,1,2,3,4,5,6,7,8]) (N L 12755799 (12,[0,1,2,3,4,5,6,7,8]) L)) 12756042 (12,[0,1,2,3,4,5,6,7,8]) (N (N L 12756285 (12,[0,1,2,3,4,5,6,7,8]) L) 12756528 (12,[0,1,2,3,4,5,6,7,8]) (N L 12758960 (13,[2]) L))))) 12759203 (13,[2]) (N (N (N (N (N (N L 12759446 (13,[2]) L) 12759689 (13,[2]) L) 12759932 (13,[2]) (N L 12760175 (13,[2]) L)) 12760418 (13,[2]) (N (N L 12760661 (13,[2]) L) 12760904 (13,[2]) (N L 14351094 (14,[9,10,11,738,739,740,1467,1468,1469]) L))) 14351337 (14,[9,10,11,738,739,740,1467,1468,1469]) (N (N (N (N L 14351580 (14,[9,10,11,738,739,740,1467,1468,1469]) L) 14351823 (15,[9,10,11]) L) 14352066 (15,[9,10,11]) (N L 14352309 (15,[9,10,11]) L)) 14352552 (15,[9,10,11]) (N (N L 14352795 (15,[9,10,11]) L) 14353038 (15,[9,10,11]) (N L 15945417 (15,[9,10,11]) L)))) 15945660 (15,[9,10,11]) (N (N (N (N (N L 15945903 (15,[9,10,11]) L) 15946146 (15,[9,10,11]) L) 15946389 (15,[9,10,11]) (N L 15946632 (15,[9,10,11]) L)) 15946875 (15,[9,10,11]) (N (N L 15947118 (15,[9,10,11]) L) 15947361 (15,[9,10,11]) (N L 17539740 (15,[9,10,11]) L))) 17539983 (15,[9,10,11]) (N (N (N (N L 17540226 (15,[9,10,11]) L) 17540469 (15,[9,10,11]) L) 17540712 (15,[9,10,11]) (N L 17540955 (15,[9,10,11]) L)) 17541198 (15,[9,10,11]) (N (N L 17541441 (15,[9,10,11]) L) 17541684 (15,[9,10,11]) (N L 19134063 (16,[12,13,14,741,742,743,1470,1471,1472]) L)))))) 19134306 (16,[12,13,14,741,742,743,1470,1471,1472]) (N (N (N (N (N (N (N L 19134549 (16,[12,13,14,741,742,743,1470,1471,1472]) L) 19134792 (17,[12,13,14]) L) 19135035 (17,[12,13,14]) (N L 19135278 (17,[12,13,14]) L)) 19135521 (17,[12,13,14]) (N (N (N L 19135764 (17,[12,13,14]) L) 19136007 (17,[12,13,14]) L) 20728386 (17,[12,13,14]) (N L 20728629 (17,[12,13,14]) L))) 20728872 (17,[12,13,14]) (N (N (N (N L 20729115 (17,[12,13,14]) L) 20729358 (17,[12,13,14]) L) 20729601 (17,[12,13,14]) (N L 20729844 (17,[12,13,14]) L)) 20730087 (17,[12,13,14]) (N (N L 20730330 (17,[12,13,14]) L) 22322709 (17,[12,13,14]) (N L 22322952 (17,[12,13,14]) L)))) 22323195 (17,[12,13,14]) (N (N (N (N (N L 22323438 (17,[12,13,14]) L) 22323681 (17,[12,13,14]) L) 22323924 (17,[12,13,14]) (N L 22324167 (17,[12,13,14]) L)) 22324410 (17,[12,13,14]) (N (N L 22324653 (17,[12,13,14]) L) 23917032 (16,[15,16,17,744,745,746,1473,1474,1475]) (N L 23917275 (16,[15,16,17,744,745,746,1473,1474,1475]) L))) 23917518 (16,[15,16,17,744,745,746,1473,1474,1475]) (N (N (N (N L 23917761 (17,[15,16,17]) L) 23918004 (17,[15,16,17]) L) 23918247 (17,[15,16,17]) (N L 23918490 (17,[15,16,17]) L)) 23918733 (17,[15,16,17]) (N (N L 23918976 (17,[15,16,17]) L) 25511355 (17,[15,16,17]) (N L 25511598 (17,[15,16,17]) L))))) 25511841 (17,[15,16,17]) (N (N (N (N (N (N L 25512084 (17,[15,16,17]) L) 25512327 (17,[15,16,17]) L) 25512570 (17,[15,16,17]) (N L 25512813 (17,[15,16,17]) L)) 25513056 (17,[15,16,17]) (N (N L 25513299 (17,[15,16,17]) L) 27105678 (17,[15,16,17]) (N L 27105921 (17,[15,16,17]) L))) 27106164 (17,[15,16,17]) (N (N (N (N L 27106407 (17,[15,16,17]) L) 27106650 (17,[15,16,17]) L) 27106893 (17,[15,16,17]) (N L 27107136 (17,[15,16,17]) L)) 27107379 (17,[15,16,17]) (N (N L 27107622 (17,[15,16,17]) L) 28702188 (14,[18,19,20,747,748,749,1476,1477,1478]) (N L 28702431 (14,[18,19,20,747,748,749,1476,1477,1478]) L)))) 28702674 (14,[18,19,20,747,748,749,1476,1477,1478]) (N (N (N (N (N L 28702917 (15,[18,19,20]) L) 28703160 (15,[18,19,20]) L) 28703403 (15,[18,19,20]) (N L 28703646 (15,[18,19,20]) L)) 28703889 (15,[18,19,20]) (N (N L 28704132 (15,[18,19,20]) L) 30296511 (15,[18,19,20]) (N L 30296754 (15,[18,19,20]) L))) 30296997 (15,[18,19,20]) (N (N (N (N L 30297240 (15,[18,19,20]) L) 30297483 (15,[18,19,20]) L) 30297726 (15,[18,19,20]) (N L 30297969 (15,[18,19,20]) L)) 30298212 (15,[18,19,20]) (N (N L 30298455 (15,[18,19,20]) L) 31890834 (15,[18,19,20]) (N L 31891077 (15,[18,19,20]) L)))))))) 31891320 (15,[18,19,20]) (N (N (N (N (N (N (N (N (N L 31891563 (15,[18,19,20]) L) 31891806 (15,[18,19,20]) L) 31892049 (15,[18,19,20]) (N L 31892292 (15,[18,19,20]) L)) 31892535 (15,[18,19,20]) (N (N (N L 31892778 (15,[18,19,20]) L) 33485157 (16,[21,22,23,750,751,752,1479,1480,1481]) L) 33485400 (16,[21,22,23,750,751,752,1479,1480,1481]) (N L 33485643 (16,[21,22,23,750,751,752,1479,1480,1481]) L))) 33485886 (17,[21,22,23]) (N (N (N (N L 33486129 (17,[21,22,23]) L) 33486372 (17,[21,22,23]) L) 33486615 (17,[21,22,23]) (N L 33486858 (17,[21,22,23]) L)) 33487101 (17,[21,22,23]) (N (N L 35079480 (17,[21,22,23]) L) 35079723 (17,[21,22,23]) (N L 35079966 (17,[21,22,23]) L)))) 35080209 (17,[21,22,23]) (N (N (N (N (N L 35080452 (17,[21,22,23]) L) 35080695 (17,[21,22,23]) L) 35080938 (17,[21,22,23]) (N L 35081181 (17,[21,22,23]) L)) 35081424 (17,[21,22,23]) (N (N L 36673803 (17,[21,22,23]) L) 36674046 (17,[21,22,23]) (N L 36674289 (17,[21,22,23]) L))) 36674532 (17,[21,22,23]) (N (N (N (N L 36674775 (17,[21,22,23]) L) 36675018 (17,[21,22,23]) L) 36675261 (17,[21,22,23]) (N L 36675504 (17,[21,22,23]) L)) 36675747 (17,[21,22,23]) (N (N L 38268126 (16,[24,25,26,753,754,755,1482,1483,1484]) L) 38268369 (16,[24,25,26,753,754,755,1482,1483,1484]) (N L 38268612 (16,[24,25,26,753,754,755,1482,1483,1484]) L))))) 38268855 (17,[24,25,26]) (N (N (N (N (N (N L 38269098 (17,[24,25,26]) L) 38269341 (17,[24,25,26]) L) 38269584 (17,[24,25,26]) (N L 38269827 (17,[24,25,26]) L)) 38270070 (17,[24,25,26]) (N (N (N L 39862449 (17,[24,25,26]) L) 39862692 (17,[24,25,26]) L) 39862935 (17,[24,25,26]) (N L 39863178 (17,[24,25,26]) L))) 39863421 (17,[24,25,26]) (N (N (N (N L 39863664 (17,[24,25,26]) L) 39863907 (17,[24,25,26]) L) 39864150 (17,[24,25,26]) (N L 39864393 (17,[24,25,26]) L)) 41456772 (17,[24,25,26]) (N (N L 41457015 (17,[24,25,26]) L) 41457258 (17,[24,25,26]) (N L 41457501 (17,[24,25,26]) L)))) 41457744 (17,[24,25,26]) (N (N (N (N (N L 41457987 (17,[24,25,26]) L) 41458230 (17,[24,25,26]) L) 41458473 (17,[24,25,26]) (N L 41458716 (17,[24,25,26]) L)) 43053283 (18,[27,28,29]) (N (N L 43054012 (18,[27,28,29]) L) 43054741 (18,[27,28,29]) (N L 86106566 (18,[54,55,56]) L))) 86107295 (18,[54,55,56]) (N (N (N (N L 86108024 (18,[54,55,56]) L) 129159849 (19,[81]) L) 133942818 (20,[84]) (N L 138725787 (20,[87]) L)) 258319698 (19,[162]) (N (N L 263102667 (20,[165]) L) 267885636 (20,[168]) (N L 387479547 (21,[243]) L)))))) 389074113 (21,[243]) (N (N (N (N (N (N (N L 390668679 (21,[243]) L) 401830641 (22,[252]) L) 403425207 (22,[252]) (N L 405019773 (22,[252]) L)) 416181735 (22,[261]) (N (N (N L 417776301 (22,[261]) L) 419370867 (22,[261]) L) 774959094 (21,[486]) (N L 776553660 (21,[486]) L))) 778148226 (21,[486]) (N (N (N (N L 789310188 (22,[495]) L) 790904754 (22,[495]) L) 792499320 (22,[495]) (N L 803661282 (22,[504]) L)) 805255848 (22,[504]) (N (N L 806850414 (22,[504]) L) 1162438641 (23,[729,730,731]) (N L 1162439370 (23,[729,730,731]) L)))) 1162440099 (23,[729,730,731]) (N (N (N (N (N L 1205491924 (18,[756,757,758]) L) 1205492653 (18,[756,757,758]) L) 1205493382 (18,[756,757,758]) (N L 1248545207 (18,[783,784,785]) L)) 1248545936 (18,[783,784,785]) (N (N L 1248546665 (18,[783,784,785]) L) 1608917860 (24,[1009]) (N L 2012343067 (24,[1261]) L))) 2324877282 (23,[1458,1459,1460]) (N (N (N (N L 2324878011 (23,[1458,1459,1460]) L) 2324878740 (23,[1458,1459,1460]) L) 2367930565 (18,[1485,1486,1487]) (N L 2367931294 (18,[1485,1486,1487]) L)) 2367932023 (18,[1485,1486,1487]) (N (N L 2410983848 (18,[1512,1513,1514]) L) 2410984577 (18,[1512,1513,1514]) (N L 2410985306 (18,[1512,1513,1514]) L))))) 2814410513 (24,[1766]) (N (N (N (N (N (N L 3217835720 (24,[2018]) L) 3487315923 (25,[0,1,2,3,4,5,6,7,8]) L) 3487315924 (26,[0,3,6]) (N L 3487315925 (26,[0,3,6]) L)) 3487316652 (25,[0,1,2,3,4,5,6,7,8]) (N (N L 3487316653 (26,[0,3,6]) L) 3487316654 (26,[0,3,6]) (N L 3487317381 (25,[0,1,2,3,4,5,6,7,8]) L))) 3487317382 (26,[0,3,6]) (N (N (N (N L 3487317383 (26,[0,3,6]) L) 3488379453 (27,[729,730,731,732,733,734,735,736,737]) L) 3488379454 (28,[729,732,735]) (N L 3488379455 (28,[729,732,735]) L)) 3488910489 (25,[0,1,2,3,4,5,6,7,8]) (N (N L 3488910490 (26,[0,3,6]) L) 3488910491 (26,[0,3,6]) (N L 3488911218 (25,[0,1,2,3,4,5,6,7,8]) L)))) 3488911219 (26,[0,3,6]) (N (N (N (N (N L 3488911220 (26,[0,3,6]) L) 3488911947 (25,[0,1,2,3,4,5,6,7,8]) L) 3488911948 (26,[0,3,6]) (N L 3488911949 (26,[0,3,6]) L)) 3490505055 (25,[0,1,2,3,4,5,6,7,8]) (N (N L 3490505056 (26,[0,3,6]) L) 3490505057 (26,[0,3,6]) (N L 3490505784 (25,[0,1,2,3,4,5,6,7,8]) L))) 3490505785 (26,[0,3,6]) (N (N (N (N L 3490505786 (26,[0,3,6]) L) 3490506513 (25,[0,1,2,3,4,5,6,7,8]) L) 3490506514 (26,[0,3,6]) (N L 3490506515 (26,[0,3,6]) L)) 3492098892 (12,[0,1,2,3,4,5,6,7,8]) (N (N L 3492099621 (12,[0,1,2,3,4,5,6,7,8]) L) 3492100350 (12,[0,1,2,3,4,5,6,7,8]) (N L 3492101080 (29,[1]) L))))))) 3492101809 (29,[1]) (N (N (N (N (N (N (N (N L 3492102538 (29,[1]) L) 3493162422 (30,[729,730,731,732,733,734,735,736,737]) L) 3493164610 (24,[730]) (N L 3493693458 (12,[0,1,2,3,4,5,6,7,8]) L)) 3493694187 (12,[0,1,2,3,4,5,6,7,8]) (N (N (N L 3493694916 (12,[0,1,2,3,4,5,6,7,8]) L) 3493695646 (29,[1]) L) 3493696375 (29,[1]) (N L 3493697104 (29,[1]) L))) 3495288024 (12,[0,1,2,3,4,5,6,7,8]) (N (N (N (N L 3495288753 (12,[0,1,2,3,4,5,6,7,8]) L) 3495289482 (12,[0,1,2,3,4,5,6,7,8]) L) 3495290212 (29,[1]) (N L 3495290941 (29,[1]) L)) 3495291670 (29,[1]) (N (N L 3496881861 (12,[0,1,2,3,4,5,6,7,8]) L) 3496882590 (12,[0,1,2,3,4,5,6,7,8]) (N L 3496883319 (12,[0,1,2,3,4,5,6,7,8]) L)))) 3496886237 (29,[2]) (N (N (N (N (N L 3496886966 (29,[2]) L) 3496887695 (29,[2]) L) 3497945391 (30,[729,730,731,732,733,734,735,736,737]) (N L 3497949767 (24,[731]) L)) 3498476427 (12,[0,1,2,3,4,5,6,7,8]) (N (N L 3498477156 (12,[0,1,2,3,4,5,6,7,8]) L) 3498477885 (12,[0,1,2,3,4,5,6,7,8]) (N L 3498480803 (29,[2]) L))) 3498481532 (29,[2]) (N (N (N (N L 3498482261 (29,[2]) L) 3500070993 (12,[0,1,2,3,4,5,6,7,8]) L) 3500071722 (12,[0,1,2,3,4,5,6,7,8]) (N L 3500072451 (12,[0,1,2,3,4,5,6,7,8]) L)) 3500075369 (29,[2]) (N (N L 3500076098 (29,[2]) L) 3500076827 (29,[2]) (N L 3502730547 (17,[738,739,740]) L))))) 3507513516 (17,[741,742,743]) (N (N (N (N (N (N L 3512296485 (17,[744,745,746]) L) 3517081641 (17,[747,748,749]) L) 3521864610 (17,[750,751,752]) (N L 3526647579 (17,[753,754,755]) L)) 3616475772 (19,[81]) (N (N L 3621258741 (20,[84]) L) 3626041710 (20,[87]) (N L 3745635621 (19,[162]) L))) 3750418590 (20,[165]) (N (N (N (N L 3755201559 (20,[168]) L) 4024683948 (24,[336]) L) 4428109155 (24,[588]) (N L 4826751394 (24,[841]) L)) 5230176601 (24,[1093]) (N (N L 5633601808 (24,[1345]) L) 6032244047 (24,[1598]) (N L 6435669254 (24,[1850]) L)))) 6839094461 (24,[2102]) (N (N (N (N (N L 6974631846 (25,[0,1,2,3,4,5,6,7,8]) L) 6974631847 (26,[0,3,6]) L) 6974631848 (26,[0,3,6]) (N L 6974632575 (25,[0,1,2,3,4,5,6,7,8]) L)) 6974632576 (26,[0,3,6]) (N (N L 6974632577 (26,[0,3,6]) L) 6974633304 (25,[0,1,2,3,4,5,6,7,8]) (N L 6974633305 (26,[0,3,6]) L))) 6974633306 (26,[0,3,6]) (N (N (N (N L 6976226412 (25,[0,1,2,3,4,5,6,7,8]) L) 6976226413 (26,[0,3,6]) L) 6976226414 (26,[0,3,6]) (N L 6976227141 (25,[0,1,2,3,4,5,6,7,8]) L)) 6976227142 (26,[0,3,6]) (N (N L 6976227143 (26,[0,3,6]) L) 6976227870 (25,[0,1,2,3,4,5,6,7,8]) (N L 6976227871 (26,[0,3,6]) L)))))) 6976227872 (26,[0,3,6]) (N (N (N (N (N (N (N L 6976758906 (27,[1458,1459,1460,1461,1462,1463,1464,1465,1466]) L) 6976758907 (28,[1458,1461,1464]) L) 6976758908 (28,[1458,1461,1464]) (N L 6977820978 (25,[0,1,2,3,4,5,6,7,8]) L)) 6977820979 (26,[0,3,6]) (N (N (N L 6977820980 (26,[0,3,6]) L) 6977821707 (25,[0,1,2,3,4,5,6,7,8]) L) 6977821708 (26,[0,3,6]) (N L 6977821709 (26,[0,3,6]) L))) 6977822436 (25,[0,1,2,3,4,5,6,7,8]) (N (N (N (N L 6977822437 (26,[0,3,6]) L) 6977822438 (26,[0,3,6]) L) 6979414815 (12,[0,1,2,3,4,5,6,7,8]) (N L 6979415544 (12,[0,1,2,3,4,5,6,7,8]) L)) 6979416273 (12,[0,1,2,3,4,5,6,7,8]) (N (N L 6979417003 (29,[1]) L) 6979417732 (29,[1]) (N L 6979418461 (29,[1]) L)))) 6981009381 (12,[0,1,2,3,4,5,6,7,8]) (N (N (N (N (N L 6981010110 (12,[0,1,2,3,4,5,6,7,8]) L) 6981010839 (12,[0,1,2,3,4,5,6,7,8]) L) 6981011569 (29,[1]) (N L 6981012298 (29,[1]) L)) 6981013027 (29,[1]) (N (N L 6981541875 (30,[1458,1459,1460,1461,1462,1463,1464,1465,1466]) L) 6981544063 (24,[1459]) (N L 6982603947 (12,[0,1,2,3,4,5,6,7,8]) L))) 6982604676 (12,[0,1,2,3,4,5,6,7,8]) (N (N (N (N L 6982605405 (12,[0,1,2,3,4,5,6,7,8]) L) 6982606135 (29,[1]) L) 6982606864 (29,[1]) (N L 6982607593 (29,[1]) L)) 6984197784 (12,[0,1,2,3,4,5,6,7,8]) (N (N L 6984198513 (12,[0,1,2,3,4,5,6,7,8]) L) 6984199242 (12,[0,1,2,3,4,5,6,7,8]) (N L 6984202160 (29,[2]) L))))) 6984202889 (29,[2]) (N (N (N (N (N (N L 6984203618 (29,[2]) L) 6985792350 (12,[0,1,2,3,4,5,6,7,8]) L) 6985793079 (12,[0,1,2,3,4,5,6,7,8]) (N L 6985793808 (12,[0,1,2,3,4,5,6,7,8]) L)) 6985796726 (29,[2]) (N (N L 6985797455 (29,[2]) L) 6985798184 (29,[2]) (N L 6986324844 (30,[1458,1459,1460,1461,1462,1463,1464,1465,1466]) L))) 6986329220 (24,[1460]) (N (N (N (N L 6987386916 (12,[0,1,2,3,4,5,6,7,8]) L) 6987387645 (12,[0,1,2,3,4,5,6,7,8]) L) 6987388374 (12,[0,1,2,3,4,5,6,7,8]) (N L 6987391292 (29,[2]) L)) 6987392021 (29,[2]) (N (N L 6987392750 (29,[2]) L) 6991110000 (17,[1467,1468,1469]) (N L 6995892969 (17,[1470,1471,1472]) L)))) 7000675938 (17,[1473,1474,1475]) (N (N (N (N (N L 7005461094 (17,[1476,1477,1478]) L) 7010244063 (17,[1479,1480,1481]) L) 7015027032 (17,[1482,1483,1484]) (N L 7103791695 (19,[81]) L)) 7108574664 (20,[84]) (N (N L 7113357633 (20,[87]) L) 7232951544 (19,[162]) (N L 7237734513 (20,[165]) L))) 7242517482 (20,[168]) (N (N (N (N L 7645942689 (24,[420]) L) 8049367896 (24,[672]) L) 8448010135 (24,[925]) (N L 8851435342 (24,[1177]) L)) 9254860549 (24,[1429]) (N (N L 9653502788 (24,[1682]) L) 10056927995 (24,[1934]) (N L 10460353202 (24,[2186]) L)))))))))

def comm34 (a0 b0 d0 a1 b1 d1 a2 b2 d2 a3 b3 d3 : ℕ) : Bool :=
  (a1 * b1 + a2 * d1 == a2 * b0 + a3 * d0) &&
  (a0 * a2 + a1 * b2 + a2 * d2 == a1 * a1 + a2 * b1 + a3 * d1) &&
  (a0 * a3 + a1 * b3 + a2 * d3 == a1 * a2 + a2 * b2 + a3 * d2) &&
  (a1 * b0 + b1 * b1 + b2 * d1 == a0 * b1 + b0 * b2 + b3 * d0) &&
  (a2 * b0 + b2 * d2 == a1 * b1 + b3 * d1) &&
  (a3 * b0 + b1 * b3 + b2 * d3 == a2 * b1 + b2 * b2 + b3 * d2) &&
  (a1 * d0 + b1 * d1 + d1 * d2 == a0 * d1 + b0 * d2 + d0 * d3) &&
  (a2 * d0 + b2 * d1 + d2 * d2 == a1 * d1 + b1 * d2 + d1 * d3) &&
  (a3 * d0 + b3 * d1 == a2 * d1 + b2 * d2)

def comm34Cols (k c3 : ℕ) : Bool :=
  let c0 := k % 27
  let k1 := k / 27
  let c1 := k1 % 27
  let c2 := k1 / 27
  comm34 (c0 % 3) ((c0 / 3) % 3) (c0 / 9)
         (c1 % 3) ((c1 / 3) % 3) (c1 / 9)
         (c2 % 3) ((c2 / 3) % 3) (c2 / 9)
         (c3 % 3) ((c3 / 3) % 3) (c3 / 9)

def pairs3 : List (ℕ × ℕ) :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

def r0List (a1 b1 d1 a2 b2 d2 : ℕ) : List (ℕ × ℕ) :=
  let rhs := a1 * a1 + a2 * b1
  let lhs := a1 * b2 + a2 * d2
  pairs3.filter fun p => p.1 * a2 + lhs == rhs + p.2 * d1

def r1List (a1 b1 d1 a2 b2 d2 : ℕ) : List (ℕ × ℕ) :=
  let rhs := b1 * a1
  let lhs := b2 * d2
  pairs3.filter fun p => p.1 * a2 + lhs == rhs + p.2 * d1

def r2List (a1 b1 d1 a2 b2 d2 : ℕ) : List (ℕ × ℕ) :=
  let rhs := d1 * a1 + b1 * d2
  let lhs := b2 * d1 + d2 * d2
  pairs3.filter fun p => p.1 * a2 + lhs == rhs + p.2 * d1

def checkMid (a1 b1 d1 a2 b2 d2 : ℕ) : Bool :=
  let l0 := r0List a1 b1 d1 a2 b2 d2
  if l0.isEmpty then true else
  let l1 := r1List a1 b1 d1 a2 b2 d2
  if l1.isEmpty then true else
  let l2 := r2List a1 b1 d1 a2 b2 d2
  if l2.isEmpty then true else
  let c1 := a1 + 3 * b1 + 9 * d1
  let c2 := a2 + 3 * b2 + 9 * d2
  let c12 := 27 * (c1 + 27 * c2)
  let t00 := a1 * b1 + a2 * d1
  let t22 := a2 * d1 + b2 * d2
  let t10 := b1 * b1 + b2 * d1
  let t20 := b1 * d1 + d1 * d2
  let t02 := a1 * a2 + a2 * b2
  let t12 := a2 * b1 + b2 * b2
  l0.all fun p0 =>
    l1.all fun p1 =>
      l2.all fun p2 =>
        if (t00 == a2 * p1.1 + p0.2 * p2.1) &&
           (p0.2 * p2.1 + p1.2 * d1 == t22) &&
           (a1 * p1.1 + t10 == p0.1 * b1 + p1.1 * b2 + p1.2 * p2.1) &&
           (a1 * p2.1 + t20 == p0.1 * d1 + p1.1 * d2 + p2.1 * p2.2) &&
           (p0.1 * p0.2 + a1 * p1.2 + a2 * p2.2 == t02 + p0.2 * d2) &&
           (p0.2 * p1.1 + b1 * p1.2 + b2 * p2.2 == t12 + p1.2 * d2) then
          memBSTList adj34Tree (p0.1 + 3 * p1.1 + 9 * p2.1 + c12) (p0.2 + 3 * p1.2 + 9 * p2.2)
        else true

def all3 (p : ℕ → Bool) : Bool := p 0 && p 1 && p 2

def checkAll34Fwd : Bool :=
  all3 fun a1 => all3 fun b1 => all3 fun d1 =>
  all3 fun a2 => all3 fun b2 => all3 fun d2 =>
    checkMid a1 b1 d1 a2 b2 d2

private theorem c1_range : adj34Tree.inRange none none = true := by rfl
private theorem c1_inc :
    adj34Tree.all (fun k vs => decide (k < 19683) && isStrictInc vs && vs.all (fun v => decide (v < 27))) = true := by rfl
private theorem c1_bwd :
    adj34Tree.all (fun k vs => vs.all (fun c3 => comm34Cols k c3)) = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c1_fwd : checkAll34Fwd = true := by rfl

def shift33 (k c3 : ℕ) : ℕ := k / 27 + 729 * c3
def w1Tree : BST ℕ := adj34Tree.map fun _ vs => vs.length
def w2Tree : BST ℕ := adj34Tree.map fun k vs => (vs.map fun c3 => w1Tree.lookup0 (shift33 k c3)).sum
def w3Tree : BST ℕ := adj34Tree.map fun k vs => (vs.map fun c3 => w2Tree.lookup0 (shift33 k c3)).sum
def w4Sum : ℕ := adj34Tree.sum fun k vs => (vs.map fun c3 => w3Tree.lookup0 (shift33 k c3)).sum
private theorem c2_a1 : w4Sum = 12122 := by rfl

def colsToRows34 (k c3 : ℕ) : ℕ × ℕ :=
  let c0 := k % 27; let k1 := k / 27; let c1 := k1 % 27; let c2 := k1 / 27
  let r0 := (c0 % 3) + 3 * ((c1 % 3) + 3 * ((c2 % 3) + 3 * (c3 % 3)))
  let r1 := ((c0 / 3) % 3) + 3 * (((c1 / 3) % 3) + 3 * (((c2 / 3) % 3) + 3 * ((c3 / 3) % 3)))
  let r2 := (c0 / 9) + 3 * ((c1 / 9) + 3 * ((c2 / 9) + 3 * (c3 / 9)))
  (r0 + 81 * r1, r2)

def rowsToCols34 (k r2 : ℕ) : ℕ × ℕ :=
  let r0 := k % 81; let r1 := k / 81
  let c0 := (r0 % 3) + 3 * ((r1 % 3) + 3 * (r2 % 3))
  let c1 := ((r0 / 3) % 3) + 3 * (((r1 / 3) % 3) + 3 * ((r2 / 3) % 3))
  let c2 := ((r0 / 9) % 3) + 3 * (((r1 / 9) % 3) + 3 * ((r2 / 9) % 3))
  let c3 := (r0 / 27) + 3 * ((r1 / 27) + 3 * (r2 / 27))
  (c0 + 27 * (c1 + 27 * c2), c3)

private theorem c3_range : byTop2Tree.inRange none none = true := by rfl
private theorem c3_inc :
    byTop2Tree.all (fun k vs => decide (k < 6561) && isStrictInc vs && vs.all (fun v => decide (v < 81))) = true := by rfl
private theorem c3_fwd : adj34Tree.all (fun k vs => vs.all fun c3 =>
    let p := colsToRows34 k c3; memBSTList byTop2Tree p.1 p.2) = true := by rfl
private theorem c3_bwd : byTop2Tree.all (fun k vs => vs.all fun r2 =>
    let p := rowsToCols34 k r2; memBSTList adj34Tree p.1 p.2) = true := by rfl

def vertComm44 (r0 r1 r2 r3 : ℕ) : Bool :=
  let a0 := r0 % 3; let a1 := (r0 / 3) % 3; let a2 := (r0 / 9) % 3; let a3 := r0 / 27
  let b0 := r1 % 3; let b1 := (r1 / 3) % 3; let b2 := (r1 / 9) % 3; let b3 := r1 / 27
  let d0 := r2 % 3; let d1 := (r2 / 3) % 3; let d2 := (r2 / 9) % 3; let d3 := r2 / 27
  let e0 := r3 % 3; let e1 := (r3 / 3) % 3; let e2 := (r3 / 9) % 3; let e3 := r3 / 27
  comm34 a0 a1 a2 b0 b1 b2 d0 d1 d2 e0 e1 e2 &&
  comm34 a1 a2 a3 b1 b2 b3 d1 d2 d3 e1 e2 e3

def rowsToCols44 (r0 r1 r2 r3 : ℕ) : ℕ × ℕ :=
  let c0 := (r0 % 3) + 3 * ((r1 % 3) + 3 * ((r2 % 3) + 3 * (r3 % 3)))
  let c1 := ((r0 / 3) % 3) + 3 * (((r1 / 3) % 3) + 3 * (((r2 / 3) % 3) + 3 * ((r3 / 3) % 3)))
  let c2 := ((r0 / 9) % 3) + 3 * (((r1 / 9) % 3) + 3 * (((r2 / 9) % 3) + 3 * ((r3 / 9) % 3)))
  let c3 := (r0 / 27) + 3 * ((r1 / 27) + 3 * ((r2 / 27) + 3 * (r3 / 27)))
  (c0 + 81 * (c1 + 81 * c2), c3)

def valid44Cols (k c3 : ℕ) : Bool :=
  let c0 := k % 81; let k1 := k / 81; let c1 := k1 % 81; let c2 := k1 / 81
  let r0 := (c0 % 3) + 3 * ((c1 % 3) + 3 * ((c2 % 3) + 3 * (c3 % 3)))
  let r1 := ((c0 / 3) % 3) + 3 * (((c1 / 3) % 3) + 3 * (((c2 / 3) % 3) + 3 * ((c3 / 3) % 3)))
  let r2 := ((c0 / 9) % 3) + 3 * (((c1 / 9) % 3) + 3 * (((c2 / 9) % 3) + 3 * ((c3 / 9) % 3)))
  let r3 := (c0 / 27) + 3 * ((c1 / 27) + 3 * ((c2 / 27) + 3 * (c3 / 27)))
  memBSTList byTop2Tree (r0 + 81 * r1) r2 &&
  memBSTList byTop2Tree (r1 + 81 * r2) r3 &&
  vertComm44 r0 r1 r2 r3

private theorem c4_range : adj44Tree.inRange none none = true := by rfl
private theorem c4_inc :
    adj44Tree.all (fun k vs => decide (k < 531441) && isStrictInc vs && vs.all (fun v => decide (v < 81))) = true := by rfl
private theorem c4_bwd :
    adj44Tree.all (fun k vs => vs.all fun c3 => valid44Cols k c3) = true := by rfl
private theorem c4_fwd : byTop2Tree.all (fun k r2s =>
    let r0 := k % 81; let r1 := k / 81
    r2s.all fun r2 =>
      (byTop2Tree.lookupL (r1 + 81 * r2)).all fun r3 =>
        if vertComm44 r0 r1 r2 r3 then
          let p := rowsToCols44 r0 r1 r2 r3
          memBSTList adj44Tree p.1 p.2
        else true) = true := by rfl

def memActive (u r3 : ℕ) : Bool :=
  match activeTree.lookup u with
  | some (_, r3s) => memSorted r3 r3s
  | none => false

def cols7ToTop3Row3 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : ℕ × ℕ :=
  let r0 := (c0%3) + 3*((c1%3) + 3*((c2%3) + 3*((c3%3) + 3*((c4%3) + 3*((c5%3) + 3*(c6%3))))))
  let r1 := ((c0/3)%3) + 3*(((c1/3)%3) + 3*(((c2/3)%3) + 3*(((c3/3)%3) + 3*(((c4/3)%3) + 3*(((c5/3)%3) + 3*((c6/3)%3))))))
  let r2 := ((c0/9)%3) + 3*(((c1/9)%3) + 3*(((c2/9)%3) + 3*(((c3/9)%3) + 3*(((c4/9)%3) + 3*(((c5/9)%3) + 3*((c6/9)%3))))))
  let r3 := (c0/27) + 3*((c1/27) + 3*((c2/27) + 3*((c3/27) + 3*((c4/27) + 3*((c5/27) + 3*(c6/27))))))
  (r0 + 2187 * (r1 + 2187 * r2), r3)

def valid47UR (u r3 : ℕ) : Bool :=
  let r0 := u % 2187
  let u1 := u / 2187
  let r1 := u1 % 2187
  let r2 := u1 / 2187
  let col (d : ℕ) : ℕ :=
    ((r0 / d) % 3) + 3 * (((r1 / d) % 3) + 3 * (((r2 / d) % 3) + 3 * ((r3 / d) % 3)))
  let c0 := col 1
  let c1 := col 3
  let c2 := col 9
  let c3 := col 27
  let c4 := col 81
  let c5 := col 243
  let c6 := col 729
  memBSTList adj44Tree (c0 + 81 * (c1 + 81 * c2)) c3 &&
  memBSTList adj44Tree (c1 + 81 * (c2 + 81 * c3)) c4 &&
  memBSTList adj44Tree (c2 + 81 * (c3 + 81 * c4)) c5 &&
  memBSTList adj44Tree (c3 + 81 * (c4 + 81 * c5)) c6

private theorem c5_range : activeTree.inRange none none = true := by rfl
private theorem c5_inc :
    activeTree.all (fun u p =>
      decide (u < 10460353203) && decide (p.1 < 31) && !p.2.isEmpty &&
      isStrictInc p.2 && p.2.all (fun v => decide (v < 2187))) = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c5_bwd :
    activeTree.all (fun u p => p.2.all fun r3 => valid47UR u r3) = true := by rfl
set_option maxHeartbeats 2000000 in
private theorem c5_fwd : adj44Tree.all (fun k012 c3s =>
    let c0 := k012 % 81; let k12 := k012 / 81; let c1 := k12 % 81; let c2 := k12 / 81
    c3s.all fun c3 =>
      let k123 := c1 + 81 * (c2 + 81 * c3)
      (adj44Tree.lookupL k123).all fun c4 =>
        let k234 := c2 + 81 * (c3 + 81 * c4)
        (adj44Tree.lookupL k234).all fun c5 =>
          let k345 := c3 + 81 * (c4 + 81 * c5)
          (adj44Tree.lookupL k345).all fun c6 =>
            let ur := cols7ToTop3Row3 c0 c1 c2 c3 c4 c5 c6
            memActive ur.1 ur.2) = true := by rfl

def clsOf (u : ℕ) : ℕ :=
  match activeTree.lookup u with
  | some (c, _) => c
  | none => 31

def shiftDown (u r3 : ℕ) : ℕ := u / 2187 + 4782969 * r3

def tRow : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 1), (8, 2), (31, 26)]
  | 1 => [(0, 1), (31, 8)]
  | 2 => [(0, 1), (8, 2), (31, 24)]
  | 3 => [(0, 1), (8, 2), (31, 6)]
  | 4 => [(0, 1), (31, 2)]
  | 5 => [(0, 1)]
  | 6 => [(3, 1), (9, 2), (31, 6)]
  | 7 => [(3, 1), (31, 2)]
  | 8 => [(14, 1), (16, 2), (31, 24)]
  | 9 => [(14, 1), (16, 2), (31, 6)]
  | 10 => [(10, 1), (31, 2)]
  | 11 => [(10, 1)]
  | 12 => [(15, 1), (17, 2), (31, 6)]
  | 13 => [(11, 1)]
  | 14 => [(18, 1), (31, 8)]
  | 15 => [(18, 1), (31, 2)]
  | 16 => [(31, 9)]
  | 17 => [(31, 3)]
  | 18 => [(19, 1), (20, 2)]
  | 19 => [(21, 1)]
  | 20 => [(22, 1)]
  | 21 => [(23, 1)]
  | 22 => [(18, 1)]
  | 23 => [(12, 2), (25, 1)]
  | 24 => [(24, 1)]
  | 25 => [(6, 1), (12, 2), (31, 6)]
  | 26 => [(6, 1), (31, 2)]
  | 27 => [(27, 1), (30, 2), (31, 6)]
  | 28 => [(27, 1), (31, 2)]
  | 29 => [(13, 1)]
  | 30 => [(17, 3), (31, 6)]
  | 31 => []
  | _ => []

def cntCls : ℕ → ℕ
  | 0 => 1
  | 1 => 6
  | 2 => 2
  | 3 => 6
  | 4 => 12
  | 5 => 2
  | 6 => 18
  | 7 => 36
  | 8 => 6
  | 9 => 12
  | 10 => 6
  | 11 => 12
  | 12 => 72
  | 13 => 36
  | 14 => 6
  | 15 => 48
  | 16 => 12
  | 17 => 108
  | 18 => 18
  | 19 => 6
  | 20 => 12
  | 21 => 6
  | 22 => 12
  | 23 => 6
  | 24 => 24
  | 25 => 18
  | 26 => 36
  | 27 => 2
  | 28 => 4
  | 29 => 36
  | 30 => 4
  | 31 => 11537
  | _ => 0

def countEq (x : ℕ) (xs : List ℕ) : ℕ :=
  xs.foldl (fun acc y => if y == x then acc + 1 else acc) 0

def checkEquitable : Bool :=
  activeTree.all fun u p =>
    let nbrs := p.2.map fun r3 => clsOf (shiftDown u r3)
    let row := tRow p.1
    (row.map Prod.snd).sum == nbrs.length &&
    row.all fun q => countEq q.1 nbrs == q.2

set_option maxHeartbeats 2000000 in
private theorem c6_equit : checkEquitable = true := by rfl

private theorem c6_cnts : (List.range 31).all (fun c =>
    activeTree.sum (fun _ p => if p.1 == c then 1 else 0) == cntCls c) = true := by rfl

private theorem c6_trow : (List.range 32).all (fun c =>
    isStrictInc ((tRow c).map Prod.fst) && (tRow c).all (fun p => decide (p.1 < 32))) = true := by rfl

-- ============================================================================
-- Section 3: Matrix commutativity <-> comm34 and base-3 encodings
-- ============================================================================

def matL (f : Fin 3 → Fin 4 → Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => ((f r ⟨c.val, by omega⟩ : ℕ) : ℤ)

def matR (f : Fin 3 → Fin 4 → Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => ((f r ⟨c.val + 1, by omega⟩ : ℕ) : ℤ)

def matT (g : Fin 4 → Fin 3 → Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => ((g ⟨r.val, by omega⟩ c : ℕ) : ℤ)

def matB (g : Fin 4 → Fin 3 → Fin 3) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => ((g ⟨r.val + 1, by omega⟩ c : ℕ) : ℤ)

private lemma matLR_comm_iff (f : Fin 3 → Fin 4 → Fin 3) :
    matL f * matR f = matR f * matL f ↔
      comm34 (f 0 0).val (f 1 0).val (f 2 0).val
             (f 0 1).val (f 1 1).val (f 2 1).val
             (f 0 2).val (f 1 2).val (f 2 2).val
             (f 0 3).val (f 1 3).val (f 2 3).val = true := by
  have h3 : ∀ (P : Fin 3 → Prop), (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := fun P =>
    ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by fin_cases i <;> assumption⟩
  rw [← Matrix.ext_iff]
  simp only [h3, Matrix.mul_apply, Fin.sum_univ_three,
    matL, matR, Matrix.of_apply, comm34, Bool.and_eq_true, beq_iff_eq]
  set a0 := (f 0 0).val; set b0 := (f 1 0).val; set d0 := (f 2 0).val
  set a1 := (f 0 1).val; set b1 := (f 1 1).val; set d1 := (f 2 1).val
  set a2 := (f 0 2).val; set b2 := (f 1 2).val; set d2 := (f 2 2).val
  set a3 := (f 0 3).val; set b3 := (f 1 3).val; set d3 := (f 2 3).val
  have h00 : ((a0 : ℤ) * a1 + a1 * b1 + a2 * d1 = a1 * a0 + a2 * b0 + a3 * d0) ↔
      (a1 * b1 + a2 * d1 = a2 * b0 + a3 * d0) := by
    rw [show (a0 : ℤ) * a1 + a1 * b1 + a2 * d1 = (a0 : ℤ) * a1 + (a1 * b1 + a2 * d1) by ring,
        show (a1 : ℤ) * a0 + a2 * b0 + a3 * d0 = (a0 : ℤ) * a1 + (a2 * b0 + a3 * d0) by ring,
        add_right_inj]
    norm_cast
  have h01 : ((a0 : ℤ) * a2 + a1 * b2 + a2 * d2 = a1 * a1 + a2 * b1 + a3 * d1) ↔
      (a0 * a2 + a1 * b2 + a2 * d2 = a1 * a1 + a2 * b1 + a3 * d1) := by norm_cast
  have h02 : ((a0 : ℤ) * a3 + a1 * b3 + a2 * d3 = a1 * a2 + a2 * b2 + a3 * d2) ↔
      (a0 * a3 + a1 * b3 + a2 * d3 = a1 * a2 + a2 * b2 + a3 * d2) := by norm_cast
  have h10 : ((b0 : ℤ) * a1 + b1 * b1 + b2 * d1 = b1 * a0 + b2 * b0 + b3 * d0) ↔
      (a1 * b0 + b1 * b1 + b2 * d1 = a0 * b1 + b0 * b2 + b3 * d0) := by
    rw [mul_comm (b0 : ℤ) a1, mul_comm (b1 : ℤ) a0, mul_comm (b2 : ℤ) b0]; norm_cast
  have h11 : ((b0 : ℤ) * a2 + b1 * b2 + b2 * d2 = b1 * a1 + b2 * b1 + b3 * d1) ↔
      (a2 * b0 + b2 * d2 = a1 * b1 + b3 * d1) := by
    rw [show (b0 : ℤ) * a2 + b1 * b2 + b2 * d2 = (b1 : ℤ) * b2 + (a2 * b0 + b2 * d2) by ring,
        show (b1 : ℤ) * a1 + b2 * b1 + b3 * d1 = (b1 : ℤ) * b2 + (a1 * b1 + b3 * d1) by ring,
        add_right_inj]
    norm_cast
  have h12 : ((b0 : ℤ) * a3 + b1 * b3 + b2 * d3 = b1 * a2 + b2 * b2 + b3 * d2) ↔
      (a3 * b0 + b1 * b3 + b2 * d3 = a2 * b1 + b2 * b2 + b3 * d2) := by
    rw [mul_comm (b0 : ℤ) a3, mul_comm (b1 : ℤ) a2]; norm_cast
  have h20 : ((d0 : ℤ) * a1 + d1 * b1 + d2 * d1 = d1 * a0 + d2 * b0 + d3 * d0) ↔
      (a1 * d0 + b1 * d1 + d1 * d2 = a0 * d1 + b0 * d2 + d0 * d3) := by
    rw [mul_comm (d0 : ℤ) a1, mul_comm (d1 : ℤ) b1, mul_comm (d2 : ℤ) d1,
        mul_comm (d1 : ℤ) a0, mul_comm (d2 : ℤ) b0, mul_comm (d3 : ℤ) d0]; norm_cast
  have h21 : ((d0 : ℤ) * a2 + d1 * b2 + d2 * d2 = d1 * a1 + d2 * b1 + d3 * d1) ↔
      (a2 * d0 + b2 * d1 + d2 * d2 = a1 * d1 + b1 * d2 + d1 * d3) := by
    rw [mul_comm (d0 : ℤ) a2, mul_comm (d1 : ℤ) b2,
        mul_comm (d1 : ℤ) a1, mul_comm (d2 : ℤ) b1, mul_comm (d3 : ℤ) d1]; norm_cast
  have h22 : ((d0 : ℤ) * a3 + d1 * b3 + d2 * d3 = d1 * a2 + d2 * b2 + d3 * d2) ↔
      (a3 * d0 + b3 * d1 = a2 * d1 + b2 * d2) := by
    rw [show (d0 : ℤ) * a3 + d1 * b3 + d2 * d3 = (d2 : ℤ) * d3 + (a3 * d0 + b3 * d1) by ring,
        show (d1 : ℤ) * a2 + d2 * b2 + d3 * d2 = (d2 : ℤ) * d3 + (a2 * d1 + b2 * d2) by ring,
        add_right_inj]
    norm_cast
  constructor
  · rintro ⟨⟨e00, e01, e02⟩, ⟨e10, e11, e12⟩, ⟨e20, e21, e22⟩⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h00.mp e00, h01.mp e01⟩, h02.mp e02⟩, h10.mp e10⟩,
      h11.mp e11⟩, h12.mp e12⟩, h20.mp e20⟩, h21.mp e21⟩, h22.mp e22⟩
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨e00, e01⟩, e02⟩, e10⟩, e11⟩, e12⟩, e20⟩, e21⟩, e22⟩
    exact ⟨⟨h00.mpr e00, h01.mpr e01, h02.mpr e02⟩,
      ⟨h10.mpr e10, h11.mpr e11, h12.mpr e12⟩,
      ⟨h20.mpr e20, h21.mpr e21, h22.mpr e22⟩⟩

private lemma matTB_comm_iff (g : Fin 4 → Fin 3 → Fin 3) :
    matT g * matB g = matB g * matT g ↔
      comm34 (g 0 0).val (g 0 1).val (g 0 2).val
             (g 1 0).val (g 1 1).val (g 1 2).val
             (g 2 0).val (g 2 1).val (g 2 2).val
             (g 3 0).val (g 3 1).val (g 3 2).val = true := by
  have htr : matT g * matB g = matB g * matT g ↔
      Matrix.transpose (matT g) * Matrix.transpose (matB g) =
        Matrix.transpose (matB g) * Matrix.transpose (matT g) := by
    constructor
    · intro h
      have := congrArg Matrix.transpose h
      simp only [Matrix.transpose_mul] at this
      exact this.symm
    · intro h
      have := congrArg Matrix.transpose h
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose] at this
      exact this.symm
  rw [htr]
  let f : Fin 3 → Fin 4 → Fin 3 := fun r c => g c r
  have hL : Matrix.transpose (matT g) = matL f := by
    ext r c; rfl
  have hR : Matrix.transpose (matB g) = matR f := by
    ext r c; rfl
  rw [hL, hR]
  exact matLR_comm_iff f

-- Base-3 column/row/strip encoding helpers
def col3Val (c : Fin 3 → Fin 3) : ℕ :=
  (c 0).val + 3 * (c 1).val + 9 * (c 2).val

def col4Val (c : Fin 4 → Fin 3) : ℕ :=
  (c 0).val + 3 * ((c 1).val + 3 * ((c 2).val + 3 * (c 3).val))

def row4Val (r : Fin 4 → Fin 3) : ℕ :=
  (r 0).val + 3 * ((r 1).val + 3 * ((r 2).val + 3 * (r 3).val))

def row7Val (r : Fin 7 → Fin 3) : ℕ :=
  (r 0).val + 3 * ((r 1).val + 3 * ((r 2).val + 3 * ((r 3).val +
    3 * ((r 4).val + 3 * ((r 5).val + 3 * (r 6).val)))))

def stripVal (s : Fin 3 → Fin 7 → Fin 3) : ℕ :=
  row7Val (s 0) + 2187 * (row7Val (s 1) + 2187 * row7Val (s 2))

private lemma col3Val_lt (c : Fin 3 → Fin 3) : col3Val c < 27 := by
  unfold col3Val; have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; omega

private lemma col4Val_lt (c : Fin 4 → Fin 3) : col4Val c < 81 := by
  unfold col4Val
  have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt; omega

private lemma row4Val_lt (r : Fin 4 → Fin 3) : row4Val r < 81 := by
  unfold row4Val
  have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt; have := (r 3).isLt; omega

private lemma row7Val_lt (r : Fin 7 → Fin 3) : row7Val r < 2187 := by
  unfold row7Val
  have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt; have := (r 3).isLt
  have := (r 4).isLt; have := (r 5).isLt; have := (r 6).isLt; omega

private lemma stripVal_lt (s : Fin 3 → Fin 7 → Fin 3) : stripVal s < 10460353203 := by
  unfold stripVal
  have := row7Val_lt (s 0); have := row7Val_lt (s 1); have := row7Val_lt (s 2); omega

def equivCol3 : (Fin 3 → Fin 3) ≃ Fin 27 where
  toFun c := ⟨col3Val c, col3Val_lt c⟩
  invFun x r := match r with
    | ⟨0, _⟩ => ⟨x.val % 3, by omega⟩
    | ⟨1, _⟩ => ⟨(x.val / 3) % 3, by omega⟩
    | ⟨2, _⟩ => ⟨x.val / 9, by have := x.isLt; omega⟩
  left_inv c := by
    funext r
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
    fin_cases r <;> apply Fin.ext <;> dsimp [col3Val] <;> omega
  right_inv x := by
    apply Fin.ext; dsimp [col3Val]; have := x.isLt; omega

def equivRow7 : (Fin 7 → Fin 3) ≃ Fin 2187 where
  toFun r := ⟨row7Val r, row7Val_lt r⟩
  invFun x j := match j with
    | ⟨0, _⟩ => ⟨x.val % 3, by omega⟩
    | ⟨1, _⟩ => ⟨(x.val / 3) % 3, by omega⟩
    | ⟨2, _⟩ => ⟨(x.val / 9) % 3, by omega⟩
    | ⟨3, _⟩ => ⟨(x.val / 27) % 3, by omega⟩
    | ⟨4, _⟩ => ⟨(x.val / 81) % 3, by omega⟩
    | ⟨5, _⟩ => ⟨(x.val / 243) % 3, by omega⟩
    | ⟨6, _⟩ => ⟨x.val / 729, by have := x.isLt; omega⟩
  left_inv r := by
    funext j
    have := (r 0).isLt; have := (r 1).isLt; have := (r 2).isLt; have := (r 3).isLt
    have := (r 4).isLt; have := (r 5).isLt; have := (r 6).isLt
    fin_cases j <;> apply Fin.ext <;> dsimp [row7Val] <;> omega
  right_inv x := by
    apply Fin.ext; dsimp [row7Val]; have := x.isLt; omega

def equivStrip : (Fin 3 → Fin 7 → Fin 3) ≃ Fin 10460353203 where
  toFun s := ⟨stripVal s, stripVal_lt s⟩
  invFun x r := match r with
    | ⟨0, _⟩ => equivRow7.symm ⟨x.val % 2187, by omega⟩
    | ⟨1, _⟩ => equivRow7.symm ⟨(x.val / 2187) % 2187, by omega⟩
    | ⟨2, _⟩ => equivRow7.symm ⟨x.val / 4782969, by have := x.isLt; omega⟩
  left_inv s := by
    funext r
    have h0 := row7Val_lt (s 0); have h1 := row7Val_lt (s 1); have h2 := row7Val_lt (s 2)
    fin_cases r <;> dsimp [stripVal]
    · have h : (⟨(row7Val (s 0) + 2187 * (row7Val (s 1) + 2187 * row7Val (s 2))) % 2187, by omega⟩ : Fin 2187) =
          equivRow7 (s 0) := Fin.ext (by dsimp [equivRow7]; omega)
      rw [h]; exact equivRow7.left_inv (s 0)
    · have h : (⟨(row7Val (s 0) + 2187 * (row7Val (s 1) + 2187 * row7Val (s 2))) / 2187 % 2187, by omega⟩ : Fin 2187) =
          equivRow7 (s 1) := Fin.ext (by dsimp [equivRow7]; omega)
      rw [h]; exact equivRow7.left_inv (s 1)
    · have h : (⟨(row7Val (s 0) + 2187 * (row7Val (s 1) + 2187 * row7Val (s 2))) / 4782969, by omega⟩ : Fin 2187) =
          equivRow7 (s 2) := Fin.ext (by dsimp [equivRow7]; omega)
      rw [h]; exact equivRow7.left_inv (s 2)
  right_inv x := by
    apply Fin.ext
    dsimp [stripVal]
    have h0 : row7Val (equivRow7.symm ⟨x.val % 2187, by omega⟩) = x.val % 2187 :=
      congrArg Fin.val (equivRow7.right_inv ⟨x.val % 2187, by omega⟩)
    have h1 : row7Val (equivRow7.symm ⟨(x.val / 2187) % 2187, by omega⟩) = (x.val / 2187) % 2187 :=
      congrArg Fin.val (equivRow7.right_inv ⟨(x.val / 2187) % 2187, by omega⟩)
    have h2 : row7Val (equivRow7.symm ⟨x.val / 4782969, by have := x.isLt; omega⟩) = x.val / 4782969 :=
      congrArg Fin.val (equivRow7.right_inv ⟨x.val / 4782969, by have := x.isLt; omega⟩)
    rw [h0, h1, h2]
    have := x.isLt; omega

-- ============================================================================
-- Section 4: Characterizations of adj34Tree, byTop2Tree, adj44Tree, activeTree
-- ============================================================================

private lemma all3_elim {p : ℕ → Bool} (h : all3 p = true) {x : ℕ} (hx : x < 3) :
    p x = true := by
  simp only [all3, Bool.and_eq_true] at h
  interval_cases x
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private lemma mem_pairs3 {x y : ℕ} (hx : x < 3) (hy : y < 3) : (x, y) ∈ pairs3 := by
  interval_cases x <;> interval_cases y <;> decide

private lemma adj34_inc_only : adj34Tree.all (fun _ vs => isStrictInc vs) = true := by
  rw [BST.all_iff]; intro kv hkv
  have h := (BST.all_iff _ adj34Tree).mp c1_inc kv hkv
  simp only [Bool.and_eq_true] at h; exact h.1.2

private lemma byTop2_inc_only : byTop2Tree.all (fun _ vs => isStrictInc vs) = true := by
  rw [BST.all_iff]; intro kv hkv
  have h := (BST.all_iff _ byTop2Tree).mp c3_inc kv hkv
  simp only [Bool.and_eq_true] at h; exact h.1.2

private lemma adj44_inc_only : adj44Tree.all (fun _ vs => isStrictInc vs) = true := by
  rw [BST.all_iff]; intro kv hkv
  have h := (BST.all_iff _ adj44Tree).mp c4_inc kv hkv
  simp only [Bool.and_eq_true] at h; exact h.1.2

private lemma comm34_iff_adj34 (f : Fin 3 → Fin 4 → Fin 3) :
    matL f * matR f = matR f * matL f ↔
      col3Val (fun r => f r 3) ∈ adj34Tree.lookupL
        (col3Val (fun r => f r 0) + 27 * (col3Val (fun r => f r 1) + 27 * col3Val (fun r => f r 2))) := by
  rw [matLR_comm_iff, ← memBSTList_iff c1_range adj34_inc_only]
  set a0 := (f 0 0).val; set b0 := (f 1 0).val; set d0 := (f 2 0).val
  set a1 := (f 0 1).val; set b1 := (f 1 1).val; set d1 := (f 2 1).val
  set a2 := (f 0 2).val; set b2 := (f 1 2).val; set d2 := (f 2 2).val
  set a3 := (f 0 3).val; set b3 := (f 1 3).val; set d3 := (f 2 3).val
  have ha0 : a0 < 3 := (f 0 0).isLt; have hb0 : b0 < 3 := (f 1 0).isLt; have hd0 : d0 < 3 := (f 2 0).isLt
  have ha1 : a1 < 3 := (f 0 1).isLt; have hb1 : b1 < 3 := (f 1 1).isLt; have hd1 : d1 < 3 := (f 2 1).isLt
  have ha2 : a2 < 3 := (f 0 2).isLt; have hb2 : b2 < 3 := (f 1 2).isLt; have hd2 : d2 < 3 := (f 2 2).isLt
  have ha3 : a3 < 3 := (f 0 3).isLt; have hb3 : b3 < 3 := (f 1 3).isLt; have hd3 : d3 < 3 := (f 2 3).isLt
  set c0 := col3Val (fun r => f r 0)
  set c1 := col3Val (fun r => f r 1)
  set c2 := col3Val (fun r => f r 2)
  set c3 := col3Val (fun r => f r 3)
  have hc0 : c0 = a0 + 3 * b0 + 9 * d0 := rfl
  have hc1 : c1 = a1 + 3 * b1 + 9 * d1 := rfl
  have hc2 : c2 = a2 + 3 * b2 + 9 * d2 := rfl
  have hc3 : c3 = a3 + 3 * b3 + 9 * d3 := rfl
  constructor
  · intro hcomm
    have hmid : checkMid a1 b1 d1 a2 b2 d2 = true :=
      all3_elim (all3_elim (all3_elim (all3_elim (all3_elim (all3_elim c1_fwd ha1) hb1) hd1) ha2) hb2) hd2
    simp only [comm34, Bool.and_eq_true, beq_iff_eq] at hcomm
    rcases hcomm with ⟨⟨⟨⟨⟨⟨⟨⟨e00, e01⟩, e02⟩, e10⟩, e11⟩, e12⟩, e20⟩, e21⟩, e22⟩
    have hm0 : (a0, a3) ∈ r0List a1 b1 d1 a2 b2 d2 := by
      simp only [r0List, List.mem_filter, beq_iff_eq]
      exact ⟨mem_pairs3 ha0 ha3, by linarith⟩
    have hm1 : (b0, b3) ∈ r1List a1 b1 d1 a2 b2 d2 := by
      simp only [r1List, List.mem_filter, beq_iff_eq]
      exact ⟨mem_pairs3 hb0 hb3, by linarith⟩
    have hm2 : (d0, d3) ∈ r2List a1 b1 d1 a2 b2 d2 := by
      simp only [r2List, List.mem_filter, beq_iff_eq]
      exact ⟨mem_pairs3 hd0 hd3, by linarith⟩
    have hne0 : (r0List a1 b1 d1 a2 b2 d2).isEmpty = false := by
      cases hr0 : r0List a1 b1 d1 a2 b2 d2 with
      | nil => rw [hr0] at hm0; cases hm0
      | cons _ _ => rfl
    have hne1 : (r1List a1 b1 d1 a2 b2 d2).isEmpty = false := by
      cases hr1 : r1List a1 b1 d1 a2 b2 d2 with
      | nil => rw [hr1] at hm1; cases hm1
      | cons _ _ => rfl
    have hne2 : (r2List a1 b1 d1 a2 b2 d2).isEmpty = false := by
      cases hr2 : r2List a1 b1 d1 a2 b2 d2 with
      | nil => rw [hr2] at hm2; cases hm2
      | cons _ _ => rfl
    simp only [checkMid, hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte,
      List.all_eq_true] at hmid
    have hres := hmid (a0, a3) hm0 (b0, b3) hm1 (d0, d3) hm2
    have hcond : ((a1 * b1 + a2 * d1 == a2 * b0 + a3 * d0) &&
        (a3 * d0 + b3 * d1 == a2 * d1 + b2 * d2) &&
        (a1 * b0 + (b1 * b1 + b2 * d1) == a0 * b1 + b0 * b2 + b3 * d0) &&
        (a1 * d0 + (b1 * d1 + d1 * d2) == a0 * d1 + b0 * d2 + d0 * d3) &&
        (a0 * a3 + a1 * b3 + a2 * d3 == a1 * a2 + a2 * b2 + a3 * d2) &&
        (a3 * b0 + b1 * b3 + b2 * d3 == a2 * b1 + b2 * b2 + b3 * d2)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> linarith
    simp only [hcond, ↓reduceIte] at hres
    simpa only [hc0, hc1, hc2, hc3] using hres
  · intro hmem
    rw [memBSTList_iff c1_range adj34_inc_only] at hmem
    unfold BST.lookupL at hmem
    cases hlk : adj34Tree.lookup (c0 + 27 * (c1 + 27 * c2)) with
    | none => rw [hlk] at hmem; cases hmem
    | some vs =>
      rw [hlk] at hmem
      have hkv := (BST.lookup_eq_some_iff c1_range _ vs).mp hlk
      have hall := (BST.all_iff _ adj34Tree).mp c1_bwd _ hkv
      have hc := (List.all_eq_true.mp hall) c3 hmem
      have hdec : comm34Cols (c0 + 27 * (c1 + 27 * c2)) c3 =
          comm34 a0 b0 d0 a1 b1 d1 a2 b2 d2 a3 b3 d3 := by
        unfold comm34Cols
        have h1 : (c0 + 27 * (c1 + 27 * c2)) % 27 = c0 := by omega
        have h2 : (c0 + 27 * (c1 + 27 * c2)) / 27 % 27 = c1 := by omega
        have h3 : (c0 + 27 * (c1 + 27 * c2)) / 27 / 27 = c2 := by omega
        have h4 : c0 % 3 = a0 ∧ c0 / 3 % 3 = b0 ∧ c0 / 9 = d0 := by omega
        have h5 : c1 % 3 = a1 ∧ c1 / 3 % 3 = b1 ∧ c1 / 9 = d1 := by omega
        have h6 : c2 % 3 = a2 ∧ c2 / 3 % 3 = b2 ∧ c2 / 9 = d2 := by omega
        have h7 : c3 % 3 = a3 ∧ c3 / 3 % 3 = b3 ∧ c3 / 9 = d3 := by omega
        simp only [h1, h2, h3, h4.1, h4.2.1, h4.2.2, h5.1, h5.2.1, h5.2.2,
          h6.1, h6.2.1, h6.2.2, h7.1, h7.2.1, h7.2.2]
      rw [← hdec]; exact hc

private lemma hgood34_iff_byTop2 (f : Fin 3 → Fin 4 → Fin 3) :
    matL f * matR f = matR f * matL f ↔
      row4Val (f 2) ∈ byTop2Tree.lookupL (row4Val (f 0) + 81 * row4Val (f 1)) := by
  rw [comm34_iff_adj34]
  set k := col3Val (fun r => f r 0) + 27 * (col3Val (fun r => f r 1) + 27 * col3Val (fun r => f r 2))
  set c3 := col3Val (fun r => f r 3)
  set rk := row4Val (f 0) + 81 * row4Val (f 1)
  set r2 := row4Val (f 2)
  have ha0 := (f 0 0).isLt; have hb0 := (f 1 0).isLt; have hd0 := (f 2 0).isLt
  have ha1 := (f 0 1).isLt; have hb1 := (f 1 1).isLt; have hd1 := (f 2 1).isLt
  have ha2 := (f 0 2).isLt; have hb2 := (f 1 2).isLt; have hd2 := (f 2 2).isLt
  have ha3 := (f 0 3).isLt; have hb3 := (f 1 3).isLt; have hd3 := (f 2 3).isLt
  have hcr : colsToRows34 k c3 = (rk, r2) := by
    ext <;> dsimp [colsToRows34, k, c3, rk, r2, col3Val, row4Val] <;> omega
  have hrc : rowsToCols34 rk r2 = (k, c3) := by
    ext <;> dsimp [rowsToCols34, k, c3, rk, r2, col3Val, row4Val] <;> omega
  constructor
  · intro hmem
    unfold BST.lookupL at hmem
    cases hlk : adj34Tree.lookup k with
    | none => rw [hlk] at hmem; cases hmem
    | some vs =>
      rw [hlk] at hmem
      have hkv := (BST.lookup_eq_some_iff c1_range k vs).mp hlk
      have hall := (BST.all_iff _ adj34Tree).mp c3_fwd (k, vs) hkv
      have hres := List.all_eq_true.mp hall c3 hmem
      simp only [hcr] at hres
      exact (memBSTList_iff c3_range byTop2_inc_only rk r2).mp hres
  · intro hmem
    unfold BST.lookupL at hmem
    cases hlk : byTop2Tree.lookup rk with
    | none => rw [hlk] at hmem; cases hmem
    | some vs =>
      rw [hlk] at hmem
      have hkv := (BST.lookup_eq_some_iff c3_range rk vs).mp hlk
      have hall := (BST.all_iff _ byTop2Tree).mp c3_bwd (rk, vs) hkv
      have hres := List.all_eq_true.mp hall r2 hmem
      simp only [hrc] at hres
      exact (memBSTList_iff c1_range adj34_inc_only k c3).mp hres

def Good44 (g : Fin 4 → Fin 4 → Fin 3) : Prop :=
  (matL (fun r c => g ⟨r.val, by omega⟩ c) * matR (fun r c => g ⟨r.val, by omega⟩ c) =
    matR (fun r c => g ⟨r.val, by omega⟩ c) * matL (fun r c => g ⟨r.val, by omega⟩ c)) ∧
  (matL (fun r c => g ⟨r.val + 1, by omega⟩ c) * matR (fun r c => g ⟨r.val + 1, by omega⟩ c) =
    matR (fun r c => g ⟨r.val + 1, by omega⟩ c) * matL (fun r c => g ⟨r.val + 1, by omega⟩ c)) ∧
  (matT (fun r c => g r ⟨c.val, by omega⟩) * matB (fun r c => g r ⟨c.val, by omega⟩) =
    matB (fun r c => g r ⟨c.val, by omega⟩) * matT (fun r c => g r ⟨c.val, by omega⟩)) ∧
  (matT (fun r c => g r ⟨c.val + 1, by omega⟩) * matB (fun r c => g r ⟨c.val + 1, by omega⟩) =
    matB (fun r c => g r ⟨c.val + 1, by omega⟩) * matT (fun r c => g r ⟨c.val + 1, by omega⟩))

private lemma good44_iff_adj44 (g : Fin 4 → Fin 4 → Fin 3) :
    Good44 g ↔
      col4Val (fun r => g r 3) ∈ adj44Tree.lookupL
        (col4Val (fun r => g r 0) + 81 * (col4Val (fun r => g r 1) + 81 * col4Val (fun r => g r 2))) := by
  unfold Good44
  rw [hgood34_iff_byTop2, hgood34_iff_byTop2, matTB_comm_iff, matTB_comm_iff]
  set r0 := row4Val (g 0); set r1 := row4Val (g 1); set r2 := row4Val (g 2); set r3 := row4Val (g 3)
  set c0 := col4Val (fun r => g r 0); set c1 := col4Val (fun r => g r 1)
  set c2 := col4Val (fun r => g r 2); set c3 := col4Val (fun r => g r 3)
  set ck := c0 + 81 * (c1 + 81 * c2)
  have h00 := (g 0 0).isLt; have h01 := (g 0 1).isLt; have h02 := (g 0 2).isLt; have h03 := (g 0 3).isLt
  have h10 := (g 1 0).isLt; have h11 := (g 1 1).isLt; have h12 := (g 1 2).isLt; have h13 := (g 1 3).isLt
  have h20 := (g 2 0).isLt; have h21 := (g 2 1).isLt; have h22 := (g 2 2).isLt; have h23 := (g 2 3).isLt
  have h30 := (g 3 0).isLt; have h31 := (g 3 1).isLt; have h32 := (g 3 2).isLt; have h33 := (g 3 3).isLt
  have hvc : vertComm44 r0 r1 r2 r3 =
      (comm34 (g 0 0).val (g 0 1).val (g 0 2).val (g 1 0).val (g 1 1).val (g 1 2).val
              (g 2 0).val (g 2 1).val (g 2 2).val (g 3 0).val (g 3 1).val (g 3 2).val &&
       comm34 (g 0 1).val (g 0 2).val (g 0 3).val (g 1 1).val (g 1 2).val (g 1 3).val
              (g 2 1).val (g 2 2).val (g 2 3).val (g 3 1).val (g 3 2).val (g 3 3).val) := by
    unfold vertComm44
    have hr0 : r0 % 3 = (g 0 0).val ∧ r0 / 3 % 3 = (g 0 1).val ∧ r0 / 9 % 3 = (g 0 2).val ∧ r0 / 27 = (g 0 3).val := by
      dsimp [r0, row4Val]; omega
    have hr1 : r1 % 3 = (g 1 0).val ∧ r1 / 3 % 3 = (g 1 1).val ∧ r1 / 9 % 3 = (g 1 2).val ∧ r1 / 27 = (g 1 3).val := by
      dsimp [r1, row4Val]; omega
    have hr2 : r2 % 3 = (g 2 0).val ∧ r2 / 3 % 3 = (g 2 1).val ∧ r2 / 9 % 3 = (g 2 2).val ∧ r2 / 27 = (g 2 3).val := by
      dsimp [r2, row4Val]; omega
    have hr3 : r3 % 3 = (g 3 0).val ∧ r3 / 3 % 3 = (g 3 1).val ∧ r3 / 9 % 3 = (g 3 2).val ∧ r3 / 27 = (g 3 3).val := by
      dsimp [r3, row4Val]; omega
    simp only [hr0.1, hr0.2.1, hr0.2.2.1, hr0.2.2.2, hr1.1, hr1.2.1, hr1.2.2.1, hr1.2.2.2,
      hr2.1, hr2.2.1, hr2.2.2.1, hr2.2.2.2, hr3.1, hr3.2.1, hr3.2.2.1, hr3.2.2.2]
  have hrc44 : rowsToCols44 r0 r1 r2 r3 = (ck, c3) := by
    ext <;> dsimp [rowsToCols44, ck, c0, c1, c2, c3, r0, r1, r2, r3, col4Val, row4Val] <;> omega
  have hv44 : valid44Cols ck c3 =
      (memBSTList byTop2Tree (r0 + 81 * r1) r2 &&
       memBSTList byTop2Tree (r1 + 81 * r2) r3 &&
       vertComm44 r0 r1 r2 r3) := by
    unfold valid44Cols
    have hc : ck % 81 = c0 ∧ ck / 81 % 81 = c1 ∧ ck / 81 / 81 = c2 := by
      dsimp [ck, c0, c1, c2, col4Val]; omega
    have hr0' : (c0 % 3) + 3 * ((c1 % 3) + 3 * ((c2 % 3) + 3 * (c3 % 3))) = r0 := by
      dsimp [c0, c1, c2, c3, r0, col4Val, row4Val]; omega
    have hr1' : (c0 / 3 % 3) + 3 * ((c1 / 3 % 3) + 3 * ((c2 / 3 % 3) + 3 * (c3 / 3 % 3))) = r1 := by
      dsimp [c0, c1, c2, c3, r1, col4Val, row4Val]; omega
    have hr2' : (c0 / 9 % 3) + 3 * ((c1 / 9 % 3) + 3 * ((c2 / 9 % 3) + 3 * (c3 / 9 % 3))) = r2 := by
      dsimp [c0, c1, c2, c3, r2, col4Val, row4Val]; omega
    have hr3' : (c0 / 27) + 3 * ((c1 / 27) + 3 * ((c2 / 27) + 3 * (c3 / 27))) = r3 := by
      dsimp [c0, c1, c2, c3, r3, col4Val, row4Val]; omega
    simp only [hc.1, hc.2.1, hc.2.2, hr0', hr1', hr2', hr3']
  constructor
  · rintro ⟨hm1, hm2, hv1, hv2⟩
    have hm1' : r2 ∈ byTop2Tree.lookupL (r0 + 81 * r1) := hm1
    have hm2' : r3 ∈ byTop2Tree.lookupL (r1 + 81 * r2) := hm2
    unfold BST.lookupL at hm1'
    cases hlk : byTop2Tree.lookup (r0 + 81 * r1) with
    | none => rw [hlk] at hm1'; cases hm1'
    | some r2s =>
      rw [hlk] at hm1'
      have hkv := (BST.lookup_eq_some_iff c3_range (r0 + 81 * r1) r2s).mp hlk
      have hall := (BST.all_iff _ byTop2Tree).mp c4_fwd (r0 + 81 * r1, r2s) hkv
      have hr01 : (r0 + 81 * r1) % 81 = r0 ∧ (r0 + 81 * r1) / 81 = r1 := by
        have := row4Val_lt (g 0); omega
      simp only [hr01.1, hr01.2, List.all_eq_true] at hall
      have hres := hall r2 hm1' r3 hm2'
      have hvcT : vertComm44 r0 r1 r2 r3 = true := by
        rw [hvc]; exact Bool.and_eq_true_iff.mpr ⟨hv1, hv2⟩
      simp only [hvcT, ↓reduceIte, hrc44] at hres
      exact (memBSTList_iff c4_range adj44_inc_only ck c3).mp hres
  · intro hmem
    unfold BST.lookupL at hmem
    cases hlk : adj44Tree.lookup ck with
    | none => rw [hlk] at hmem; cases hmem
    | some vs =>
      rw [hlk] at hmem
      have hkv := (BST.lookup_eq_some_iff c4_range ck vs).mp hlk
      have hall := (BST.all_iff _ adj44Tree).mp c4_bwd (ck, vs) hkv
      have hres := List.all_eq_true.mp hall c3 hmem
      rw [hv44, hvc] at hres
      simp only [Bool.and_eq_true] at hres
      rcases hres with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      exact ⟨(memBSTList_iff c3_range byTop2_inc_only _ _).mp h1,
             (memBSTList_iff c3_range byTop2_inc_only _ _).mp h2, h3, h4⟩

-- Bridge from OMA.S_oeis_a186564.blk to matL/matR/matT/matB
private lemma blk_eq_matL {n : ℕ} (v : Fin (n + 2) → Fin 7 → Fin 3) (i : Fin n) (j : Fin 4) :
    blk v i j = matL (fun r c => v ⟨i.val + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
  ext r c
  simp only [blk, matL, Matrix.of_apply, ent]
  have h1 : i.val + r.val < n + 2 := by omega
  have h2 : j.val + c.val < 7 := by omega
  simp [h1, h2]

private lemma blk_eq_matR {n : ℕ} (v : Fin (n + 2) → Fin 7 → Fin 3) (i : Fin n) (j : Fin 4) :
    blk v i (j.val + 1) = matR (fun r c => v ⟨i.val + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
  ext r c
  simp only [blk, matR, Matrix.of_apply, ent]
  have h1 : i.val + r.val < n + 2 := by omega
  have h2 : j.val + 1 + c.val < 7 := by omega
  simp only [h1, h2, and_self, ↓reduceDIte]
  have hfin : (⟨j.val + 1 + c.val, h2⟩ : Fin 7) = ⟨j.val + (c.val + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hfin]

private lemma blk_eq_matT {n : ℕ} (v : Fin (n + 2) → Fin 7 → Fin 3) (i : Fin (n - 1)) (j : Fin 5) :
    blk v i j = matT (fun r c => v ⟨i.val + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
  ext r c
  simp only [blk, matT, Matrix.of_apply, ent]
  have h1 : i.val + r.val < n + 2 := by omega
  have h2 : j.val + c.val < 7 := by omega
  simp [h1, h2]

private lemma blk_eq_matB {n : ℕ} (v : Fin (n + 2) → Fin 7 → Fin 3) (i : Fin (n - 1)) (j : Fin 5) :
    blk v (i.val + 1) j = matB (fun r c => v ⟨i.val + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
  ext r c
  simp only [blk, matB, Matrix.of_apply, ent]
  have h1 : i.val + 1 + r.val < n + 2 := by omega
  have h2 : j.val + c.val < 7 := by omega
  simp only [h1, h2, and_self, ↓reduceDIte]
  have hfin : (⟨i.val + 1 + r.val, h1⟩ : Fin (n + 2)) = ⟨i.val + (r.val + 1), by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hfin]

private lemma good2_iff_windows (e : Fin 4 → Fin 7 → Fin 3) :
    Good (n := 2) e ↔ ∀ j : Fin 4, Good44 (fun r c => e r ⟨j.val + c.val, by omega⟩) := by
  unfold Good Good44
  constructor
  · rintro ⟨hh, hv⟩ j
    have hh0 := hh ⟨0, by omega⟩ j
    have hh1 := hh ⟨1, by omega⟩ j
    have hv0 := hv ⟨0, by omega⟩ ⟨j.val, by omega⟩
    have hv1 := hv ⟨0, by omega⟩ ⟨j.val + 1, by omega⟩
    rw [blk_eq_matL, blk_eq_matR] at hh0 hh1
    rw [blk_eq_matT, blk_eq_matB] at hv0 hv1
    have eL0 : matL (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
        matL (fun r c => e ⟨r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
      ext r c; simp [matL]
    have eR0 : matR (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
        matR (fun r c => e ⟨r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
      ext r c; simp [matR]
    have eL1 : matL (fun r c => e ⟨1 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
        matL (fun r c => e ⟨r.val + 1, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
      ext r c; simp only [matL, Matrix.of_apply]
      rw [show (⟨1 + r.val, by omega⟩ : Fin 4) = ⟨r.val + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    have eR1 : matR (fun r c => e ⟨1 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
        matR (fun r c => e ⟨r.val + 1, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
      ext r c; simp only [matR, Matrix.of_apply]
      rw [show (⟨1 + r.val, by omega⟩ : Fin 4) = ⟨r.val + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
    have eT0 : matT (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
        matT (fun r c => e r ⟨j.val + c.val, by omega⟩) := by
      ext r c; simp [matT]
    have eB0 : matB (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
        matB (fun r c => e r ⟨j.val + c.val, by omega⟩) := by
      ext r c; simp [matB]
    have eT1 : matT (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + 1 + c.val, by omega⟩) =
        matT (fun r c => e r ⟨j.val + (c.val + 1), by omega⟩) := by
      ext r c; simp only [matT, Matrix.of_apply]
      rw [show (⟨0 + r.val, by omega⟩ : Fin 4) = ⟨r.val, by omega⟩ from Fin.ext (by dsimp; omega),
          show (⟨j.val + 1 + c.val, by omega⟩ : Fin 7) = ⟨j.val + (c.val + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
    have eB1 : matB (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + 1 + c.val, by omega⟩) =
        matB (fun r c => e r ⟨j.val + (c.val + 1), by omega⟩) := by
      ext r c; simp only [matB, Matrix.of_apply]
      rw [show (⟨0 + (r.val + 1), by omega⟩ : Fin 4) = ⟨r.val + 1, by omega⟩ from Fin.ext (by dsimp; omega),
          show (⟨j.val + 1 + c.val, by omega⟩ : Fin 7) = ⟨j.val + (c.val + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [eL0, eR0] using hh0
    · simpa only [eL1, eR1] using hh1
    · simpa only [eT0, eB0] using hv0
    · simpa only [eT1, eB1] using hv1
  · intro hall
    constructor
    · intro i j
      rw [blk_eq_matL, blk_eq_matR]
      fin_cases i
      · have h := (hall j).1
        have eL : matL (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
            matL (fun r c => e ⟨r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) := by ext r c; simp [matL]
        have eR : matR (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
            matR (fun r c => e ⟨r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) := by ext r c; simp [matR]
        simpa only [eL, eR] using h
      · have h := (hall j).2.1
        have eL : matL (fun r c => e ⟨1 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
            matL (fun r c => e ⟨r.val + 1, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
          ext r c; simp only [matL, Matrix.of_apply]
          rw [show (⟨1 + r.val, by omega⟩ : Fin 4) = ⟨r.val + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        have eR : matR (fun r c => e ⟨1 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
            matR (fun r c => e ⟨r.val + 1, by omega⟩ ⟨j.val + c.val, by omega⟩) := by
          ext r c; simp only [matR, Matrix.of_apply]
          rw [show (⟨1 + r.val, by omega⟩ : Fin 4) = ⟨r.val + 1, by omega⟩ from Fin.ext (by dsimp; omega)]
        simpa only [eL, eR] using h
    · intro i j
      rw [blk_eq_matT, blk_eq_matB]
      fin_cases i
      by_cases hj : j.val < 4
      · have h := (hall ⟨j.val, hj⟩).2.2.1
        have eT : matT (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
            matT (fun r c => e r ⟨j.val + c.val, by omega⟩) := by ext r c; simp [matT]
        have eB : matB (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
            matB (fun r c => e r ⟨j.val + c.val, by omega⟩) := by ext r c; simp [matB]
        simpa only [eT, eB] using h
      · have hj4 : j.val = 4 := by omega
        have h := (hall ⟨3, by omega⟩).2.2.2
        have eT : matT (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
            matT (fun r c => e r ⟨3 + (c.val + 1), by omega⟩) := by
          ext r c; simp only [matT, Matrix.of_apply]
          rw [show (⟨0 + r.val, by omega⟩ : Fin 4) = ⟨r.val, by omega⟩ from Fin.ext (by dsimp; omega),
              show (⟨j.val + c.val, by omega⟩ : Fin 7) = ⟨3 + (c.val + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
        have eB : matB (fun r c => e ⟨0 + r.val, by omega⟩ ⟨j.val + c.val, by omega⟩) =
            matB (fun r c => e r ⟨3 + (c.val + 1), by omega⟩) := by
          ext r c; simp only [matB, Matrix.of_apply]
          rw [show (⟨0 + (r.val + 1), by omega⟩ : Fin 4) = ⟨r.val + 1, by omega⟩ from Fin.ext (by dsimp; omega),
              show (⟨j.val + c.val, by omega⟩ : Fin 7) = ⟨3 + (c.val + 1), by omega⟩ from Fin.ext (by dsimp; omega)]
        simpa only [eT, eB] using h

def top3_4 (e : Fin 4 → Fin 7 → Fin 3) : Fin 3 → Fin 7 → Fin 3 :=
  fun r c => e ⟨r.val, by omega⟩ c

def bot3_4 (e : Fin 4 → Fin 7 → Fin 3) : Fin 3 → Fin 7 → Fin 3 :=
  fun r c => e ⟨r.val + 1, by omega⟩ c

private lemma active_inc_only :
    activeTree.all (fun _ p => isStrictInc p.2) = true := by
  rw [BST.all_iff]; intro kv hkv
  have h := (BST.all_iff _ activeTree).mp c5_inc kv hkv
  simp only [Bool.and_eq_true] at h; exact h.1.2

private lemma memActive_iff (u r3 : ℕ) :
    memActive u r3 = true ↔ ∃ c r3s, activeTree.lookup u = some (c, r3s) ∧ r3 ∈ r3s := by
  unfold memActive
  cases hlk : activeTree.lookup u with
  | none => simp
  | some p =>
    rcases p with ⟨c, r3s⟩
    have hkv := (BST.lookup_eq_some_iff c5_range u (c, r3s)).mp hlk
    have hinc := (BST.all_iff _ activeTree).mp active_inc_only (u, (c, r3s)) hkv
    rw [memSorted_iff hinc r3]
    simp

private lemma good2_iff_active (e : Fin 4 → Fin 7 → Fin 3) :
    Good (n := 2) e ↔ memActive (stripVal (top3_4 e)) (row7Val (e 3)) = true := by
  rw [good2_iff_windows]
  simp only [good44_iff_adj44]
  set c0 := col4Val (fun r => e r 0)
  set c1 := col4Val (fun r => e r 1)
  set c2 := col4Val (fun r => e r 2)
  set c3 := col4Val (fun r => e r 3)
  set c4 := col4Val (fun r => e r 4)
  set c5 := col4Val (fun r => e r 5)
  set c6 := col4Val (fun r => e r 6)
  have hcol_lt : c0 < 81 ∧ c1 < 81 ∧ c2 < 81 ∧ c3 < 81 ∧ c4 < 81 ∧ c5 < 81 ∧ c6 < 81 :=
    ⟨col4Val_lt _, col4Val_lt _, col4Val_lt _, col4Val_lt _, col4Val_lt _, col4Val_lt _, col4Val_lt _⟩
  have hcols : cols7ToTop3Row3 c0 c1 c2 c3 c4 c5 c6 = (stripVal (top3_4 e), row7Val (e 3)) := by
    have hrow : ∀ (j : Fin 7),
        col4Val (fun r => e r j) % 3 = (e 0 j).val ∧
        col4Val (fun r => e r j) / 3 % 3 = (e 1 j).val ∧
        col4Val (fun r => e r j) / 9 % 3 = (e 2 j).val ∧
        col4Val (fun r => e r j) / 27 = (e 3 j).val := by
      intro j
      have := (e 0 j).isLt; have := (e 1 j).isLt; have := (e 2 j).isLt; have := (e 3 j).isLt
      dsimp [col4Val]; omega
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; have h3 := hrow 3
    have h4 := hrow 4; have h5 := hrow 5; have h6 := hrow 6
    ext <;> dsimp [cols7ToTop3Row3, stripVal, top3_4, row7Val, c0, c1, c2, c3, c4, c5, c6]
    · simp only [h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1,
                 h0.2.1, h1.2.1, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1,
                 h0.2.2.1, h1.2.2.1, h2.2.2.1, h3.2.2.1, h4.2.2.1, h5.2.2.1, h6.2.2.1]
    · simp only [h0.2.2.2, h1.2.2.2, h2.2.2.2, h3.2.2.2, h4.2.2.2, h5.2.2.2, h6.2.2.2]
  have hdec : valid47UR (stripVal (top3_4 e)) (row7Val (e 3)) =
      (memBSTList adj44Tree (c0 + 81 * (c1 + 81 * c2)) c3 &&
       memBSTList adj44Tree (c1 + 81 * (c2 + 81 * c3)) c4 &&
       memBSTList adj44Tree (c2 + 81 * (c3 + 81 * c4)) c5 &&
       memBSTList adj44Tree (c3 + 81 * (c4 + 81 * c5)) c6) := by
    unfold valid47UR
    have hr0lt := row7Val_lt (e 0); have hr1lt := row7Val_lt (e 1)
    have hr2lt := row7Val_lt (e 2); have hr3lt := row7Val_lt (e 3)
    have hs : stripVal (top3_4 e) = row7Val (e 0) + 2187 * (row7Val (e 1) + 2187 * row7Val (e 2)) := rfl
    have hu : stripVal (top3_4 e) % 2187 = row7Val (e 0) ∧
              stripVal (top3_4 e) / 2187 % 2187 = row7Val (e 1) ∧
              stripVal (top3_4 e) / 2187 / 2187 = row7Val (e 2) := by
      rw [hs]; omega
    have hdiv : ∀ (r : Fin 4),
        row7Val (e r) / 1 % 3 = (e r 0).val ∧
        row7Val (e r) / 3 % 3 = (e r 1).val ∧
        row7Val (e r) / 9 % 3 = (e r 2).val ∧
        row7Val (e r) / 27 % 3 = (e r 3).val ∧
        row7Val (e r) / 81 % 3 = (e r 4).val ∧
        row7Val (e r) / 243 % 3 = (e r 5).val ∧
        row7Val (e r) / 729 % 3 = (e r 6).val := by
      intro r
      have := (e r 0).isLt; have := (e r 1).isLt; have := (e r 2).isLt; have := (e r 3).isLt
      have := (e r 4).isLt; have := (e r 5).isLt; have := (e r 6).isLt
      dsimp [row7Val]; omega
    have d0 := hdiv 0; have d1 := hdiv 1; have d2 := hdiv 2; have d3 := hdiv 3
    simp only [hu.1, hu.2.1, hu.2.2,
      d0.1, d0.2.1, d0.2.2.1, d0.2.2.2.1, d0.2.2.2.2.1, d0.2.2.2.2.2.1, d0.2.2.2.2.2.2,
      d1.1, d1.2.1, d1.2.2.1, d1.2.2.2.1, d1.2.2.2.2.1, d1.2.2.2.2.2.1, d1.2.2.2.2.2.2,
      d2.1, d2.2.1, d2.2.2.1, d2.2.2.2.1, d2.2.2.2.2.1, d2.2.2.2.2.2.1, d2.2.2.2.2.2.2,
      d3.1, d3.2.1, d3.2.2.1, d3.2.2.2.1, d3.2.2.2.2.1, d3.2.2.2.2.2.1, d3.2.2.2.2.2.2]
    rfl
  constructor
  · intro hall
    have h0 : c3 ∈ adj44Tree.lookupL (c0 + 81 * (c1 + 81 * c2)) := hall ⟨0, by omega⟩
    have h1 : c4 ∈ adj44Tree.lookupL (c1 + 81 * (c2 + 81 * c3)) := hall ⟨1, by omega⟩
    have h2 : c5 ∈ adj44Tree.lookupL (c2 + 81 * (c3 + 81 * c4)) := hall ⟨2, by omega⟩
    have h3 : c6 ∈ adj44Tree.lookupL (c3 + 81 * (c4 + 81 * c5)) := hall ⟨3, by omega⟩
    unfold BST.lookupL at h0
    cases hlk : adj44Tree.lookup (c0 + 81 * (c1 + 81 * c2)) with
    | none => rw [hlk] at h0; cases h0
    | some c3s =>
      rw [hlk] at h0
      have hkv := (BST.lookup_eq_some_iff c4_range _ c3s).mp hlk
      have hf := (BST.all_iff _ adj44Tree).mp c5_fwd _ hkv
      have hk : (c0 + 81 * (c1 + 81 * c2)) % 81 = c0 ∧
                (c0 + 81 * (c1 + 81 * c2)) / 81 % 81 = c1 ∧
                (c0 + 81 * (c1 + 81 * c2)) / 81 / 81 = c2 := by omega
      simp only [hk.1, hk.2.1, hk.2.2, List.all_eq_true] at hf
      have hres := hf c3 h0 c4 h1 c5 h2 c6 h3
      simpa only [hcols] using hres
  · intro hmem
    rcases (memActive_iff _ _).mp hmem with ⟨c, r3s, hlk, hr3⟩
    have hkv := (BST.lookup_eq_some_iff c5_range _ (c, r3s)).mp hlk
    have hb := (BST.all_iff _ activeTree).mp c5_bwd _ hkv
    have hres := List.all_eq_true.mp hb (row7Val (e 3)) hr3
    rw [hdec] at hres
    simp only [Bool.and_eq_true] at hres
    rcases hres with ⟨⟨⟨m0, m1⟩, m2⟩, m3⟩
    intro j
    fin_cases j
    · exact (memBSTList_iff c4_range adj44_inc_only _ _).mp m0
    · exact (memBSTList_iff c4_range adj44_inc_only _ _).mp m1
    · exact (memBSTList_iff c4_range adj44_inc_only _ _).mp m2
    · exact (memBSTList_iff c4_range adj44_inc_only _ _).mp m3

-- ============================================================================
-- Section 5: Computing a 1 = 12122 via 4-step DP on adj34Tree
-- ============================================================================

private lemma adj34_val_lt {k v : ℕ} (hv : v ∈ adj34Tree.lookupL k) : v < 27 := by
  unfold BST.lookupL at hv
  cases hlk : adj34Tree.lookup k with
  | none => rw [hlk] at hv; cases hv
  | some vs =>
    rw [hlk] at hv
    have hkv := (BST.lookup_eq_some_iff c1_range k vs).mp hlk
    have hall := (BST.all_iff _ adj34Tree).mp c1_inc (k, vs) hkv
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hall
    exact hall.2 v hv

private lemma adj34_key_lt : adj34Tree.all (fun k _ => decide (k < 19683)) = true := by
  rw [BST.all_iff]; intro kv hkv
  have h := (BST.all_iff _ adj34Tree).mp c1_inc kv hkv
  simp only [Bool.and_eq_true] at h; exact h.1.1

abbrev Ext1 (k : ℕ) := {c3 : Fin 27 // c3.val ∈ adj34Tree.lookupL k}
abbrev Ext2 (k : ℕ) := Σ (c3 : Ext1 k), Ext1 (shift33 k c3.1.val)
abbrev Ext3 (k : ℕ) := Σ (c3 : Ext1 k), Ext2 (shift33 k c3.1.val)
abbrev Ext4 := Σ (k : Fin 19683), Σ (c3 : Ext1 k.val), Ext3 (shift33 k.val c3.1.val)

private lemma card_Ext1 (k : ℕ) : Fintype.card (Ext1 k) = w1Tree.lookup0 k := by
  unfold Ext1 w1Tree BST.lookup0
  rw [card_subtype_mem_nodup (lookupL_nodup c1_range adj34_inc_only k) (fun _ h => adj34_val_lt h)]
  rw [BST.lookup_map]
  unfold BST.lookupL
  cases adj34Tree.lookup k <;> rfl

private lemma card_Ext2 (k : ℕ) : Fintype.card (Ext2 k) = w2Tree.lookup0 k := by
  unfold Ext2 w2Tree BST.lookup0
  rw [Fintype.card_sigma]
  simp only [card_Ext1]
  rw [sum_subtype_mem_nodup (lookupL_nodup c1_range adj34_inc_only k) (fun _ h => adj34_val_lt h)
    (fun c3 => w1Tree.lookup0 (shift33 k c3))]
  rw [BST.lookup_map]
  unfold BST.lookupL
  cases adj34Tree.lookup k <;> rfl

private lemma card_Ext3 (k : ℕ) : Fintype.card (Ext3 k) = w3Tree.lookup0 k := by
  unfold Ext3 w3Tree BST.lookup0
  rw [Fintype.card_sigma]
  simp only [card_Ext2]
  rw [sum_subtype_mem_nodup (lookupL_nodup c1_range adj34_inc_only k) (fun _ h => adj34_val_lt h)
    (fun c3 => w2Tree.lookup0 (shift33 k c3))]
  rw [BST.lookup_map]
  unfold BST.lookupL
  cases adj34Tree.lookup k <;> rfl

private lemma card_Ext4 : Fintype.card Ext4 = 12122 := by
  unfold Ext4
  rw [Fintype.card_sigma]
  have hinner : ∀ k : Fin 19683,
      Fintype.card (Σ (c3 : Ext1 k.val), Ext3 (shift33 k.val c3.1.val)) =
        ((adj34Tree.lookupL k.val).map fun c3 => w3Tree.lookup0 (shift33 k.val c3)).sum := by
    intro k
    rw [Fintype.card_sigma]
    simp only [card_Ext3]
    exact sum_subtype_mem_nodup (lookupL_nodup c1_range adj34_inc_only k.val)
      (fun _ h => adj34_val_lt h) (fun c3 => w3Tree.lookup0 (shift33 k.val c3))
  simp only [hinner]
  rw [sum_fin_eq_bst_sum c1_range adj34_key_lt
    (fun k => ((adj34Tree.lookupL k).map fun c3 => w3Tree.lookup0 (shift33 k c3)).sum)
    (fun k _ hnone => by simp [BST.lookupL, hnone])]
  have hsum : adj34Tree.sum (fun k _ => ((adj34Tree.lookupL k).map fun c3 => w3Tree.lookup0 (shift33 k c3)).sum) =
      w4Sum := by
    unfold w4Sum
    rw [BST.sum_eq, BST.sum_eq]
    apply congrArg List.sum
    apply List.map_congr_left
    intro kv hkv
    have hlk : adj34Tree.lookup kv.1 = some kv.2 := (BST.lookup_eq_some_iff c1_range kv.1 kv.2).mpr hkv
    simp [BST.lookupL, hlk]
  rw [hsum, c2_a1]

private lemma good1_iff_adj34 (v : Fin 3 → Fin 7 → Fin 3) :
    Good (n := 1) v ↔
      (col3Val (fun r => v r 3) ∈ adj34Tree.lookupL
        (col3Val (fun r => v r 0) + 27 * (col3Val (fun r => v r 1) + 27 * col3Val (fun r => v r 2)))) ∧
      (col3Val (fun r => v r 4) ∈ adj34Tree.lookupL
        (col3Val (fun r => v r 1) + 27 * (col3Val (fun r => v r 2) + 27 * col3Val (fun r => v r 3)))) ∧
      (col3Val (fun r => v r 5) ∈ adj34Tree.lookupL
        (col3Val (fun r => v r 2) + 27 * (col3Val (fun r => v r 3) + 27 * col3Val (fun r => v r 4)))) ∧
      (col3Val (fun r => v r 6) ∈ adj34Tree.lookupL
        (col3Val (fun r => v r 3) + 27 * (col3Val (fun r => v r 4) + 27 * col3Val (fun r => v r 5)))) := by
  unfold Good
  have hv_triv : (∀ i : Fin (1 - 1), ∀ j : Fin 5,
      blk v i j * blk v ((i : ℕ) + 1) j = blk v ((i : ℕ) + 1) j * blk v i j) := by
    intro i; exact Fin.elim0 i
  have h4 : ∀ (P : Fin 4 → Prop), (∀ j : Fin 4, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := fun P =>
    ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j => by fin_cases j <;> assumption⟩
  rw [and_iff_left hv_triv]
  simp only [Fin.forall_fin_one, h4]
  have hcol0 : ∀ (c : ℕ) (hc : c < 7),
      col3Val (fun r : Fin 3 => v ⟨0 + r.val, by omega⟩ ⟨c, hc⟩) = col3Val (fun r => v r ⟨c, hc⟩) := by
    intro c hc; congr 1; funext r; congr 1; exact Fin.ext (by dsimp; omega)
  have step : ∀ (j : Fin 4),
      (blk v (0 : Fin 1) j * blk v (0 : Fin 1) (j.val + 1) =
       blk v (0 : Fin 1) (j.val + 1) * blk v (0 : Fin 1) j) ↔
      col3Val (fun r => v r ⟨j.val + 3, by omega⟩) ∈ adj34Tree.lookupL
        (col3Val (fun r => v r ⟨j.val, by omega⟩) +
          27 * (col3Val (fun r => v r ⟨j.val + 1, by omega⟩) +
            27 * col3Val (fun r => v r ⟨j.val + 2, by omega⟩))) := by
    intro j
    rw [blk_eq_matL, blk_eq_matR, comm34_iff_adj34]
    simp only [Fin.val_zero, hcol0]
    rfl
  rw [step 0, step 1, step 2, step 3]
  rfl

private lemma subtype_heq {α : Type*} {P Q : α → Prop} {a b : α}
    (hPQ : P = Q) (hab : a = b) (ha : P a) (hb : Q b) :
    HEq (⟨a, ha⟩ : {x // P x}) (⟨b, hb⟩ : {x // Q x}) := by
  subst hPQ; subst hab; rfl

private theorem a_one : a 1 = 12122 := by
  rw [a, ← Fintype.card_subtype, ← card_Ext4]
  apply Fintype.card_congr
  let toCols : (Fin 3 → Fin 7 → Fin 3) ≃ (Fin 7 → Fin 27) :=
    { toFun := fun v j => equivCol3 (fun r => v r j)
      invFun := fun c r j => equivCol3.symm (c j) r
      left_inv := fun v => by funext r j; exact congrFun (equivCol3.left_inv (fun r => v r j)) r
      right_inv := fun c => by funext j; exact equivCol3.right_inv (c j) }
  let pack : {v : Fin 3 → Fin 7 → Fin 3 // Good (n := 1) v} → Ext4 := fun v =>
    let c := toCols v.1
    let k0 : Fin 19683 := ⟨(c 0).val + 27 * ((c 1).val + 27 * (c 2).val), by
      have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; omega⟩
    have hg := (good1_iff_adj34 v.1).mp v.2
    have sh1 : shift33 k0.val (c 3).val = (c 1).val + 27 * ((c 2).val + 27 * (c 3).val) := by
      dsimp [shift33, k0]; have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; omega
    have sh2 : shift33 (shift33 k0.val (c 3).val) (c 4).val = (c 2).val + 27 * ((c 3).val + 27 * (c 4).val) := by
      rw [sh1]; dsimp [shift33]; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt; omega
    have sh3 : shift33 (shift33 (shift33 k0.val (c 3).val) (c 4).val) (c 5).val =
        (c 3).val + 27 * ((c 4).val + 27 * (c 5).val) := by
      rw [sh2]; dsimp [shift33]; have := (c 2).isLt; have := (c 3).isLt; have := (c 4).isLt; omega
    ⟨k0, ⟨⟨c 3, hg.1⟩, ⟨⟨c 4, by rw [sh1]; exact hg.2.1⟩,
      ⟨⟨c 5, by rw [sh2]; exact hg.2.2.1⟩, ⟨c 6, by rw [sh3]; exact hg.2.2.2⟩⟩⟩⟩⟩
  let unpack : Ext4 → {v : Fin 3 → Fin 7 → Fin 3 // Good (n := 1) v} := fun x =>
    let k0 := x.1
    let c0 : Fin 27 := ⟨k0.val % 27, by omega⟩
    let c1 : Fin 27 := ⟨(k0.val / 27) % 27, by omega⟩
    let c2 : Fin 27 := ⟨k0.val / 729, by have := k0.isLt; omega⟩
    let c3 := x.2.1.1
    let c4 := x.2.2.1.1
    let c5 := x.2.2.2.1.1
    let c6 := x.2.2.2.2.1
    let cols : Fin 7 → Fin 27 := fun j => match j with
      | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3
      | ⟨4, _⟩ => c4 | ⟨5, _⟩ => c5 | ⟨6, _⟩ => c6
    let v := toCols.symm cols
    have hvc : ∀ j : Fin 7, col3Val (fun r => v r j) = (cols j).val := fun j =>
      congrArg Fin.val (congrFun (toCols.apply_symm_apply cols) j)
    have hk0 : c0.val + 27 * (c1.val + 27 * c2.val) = k0.val := by
      dsimp [c0, c1, c2]; have := k0.isLt; omega
    have sh1 : c1.val + 27 * (c2.val + 27 * c3.val) = shift33 k0.val c3.val := by
      dsimp [shift33, c1, c2]; have := k0.isLt; omega
    have sh2 : c2.val + 27 * (c3.val + 27 * c4.val) = shift33 (shift33 k0.val c3.val) c4.val := by
      rw [← sh1]; dsimp [shift33]; have := c1.isLt; have := c2.isLt; have := c3.isLt; omega
    have sh3 : c3.val + 27 * (c4.val + 27 * c5.val) =
        shift33 (shift33 (shift33 k0.val c3.val) c4.val) c5.val := by
      rw [← sh2]; dsimp [shift33]; have := c2.isLt; have := c3.isLt; have := c4.isLt; omega
    ⟨v, (good1_iff_adj34 v).mpr ⟨by rw [hvc 0, hvc 1, hvc 2, hvc 3, hk0]; exact x.2.1.2,
      by rw [hvc 1, hvc 2, hvc 3, hvc 4, sh1]; exact x.2.2.1.2,
      by rw [hvc 2, hvc 3, hvc 4, hvc 5, sh2]; exact x.2.2.2.1.2,
      by rw [hvc 3, hvc 4, hvc 5, hvc 6, sh3]; exact x.2.2.2.2.2⟩⟩
  have ext4_inj : ∀ a b : Ext4,
      a.1 = b.1 → a.2.1.1 = b.2.1.1 → a.2.2.1.1 = b.2.2.1.1 →
      a.2.2.2.1.1 = b.2.2.2.1.1 → a.2.2.2.2.1 = b.2.2.2.2.1 → a = b := by
    rintro ⟨k, ⟨a3, h3⟩, ⟨a4, h4⟩, ⟨a5, h5⟩, ⟨a6, h6⟩⟩ ⟨k', ⟨b3, h3'⟩, ⟨b4, h4'⟩, ⟨b5, h5'⟩, ⟨b6, h6'⟩⟩
    rintro rfl rfl rfl rfl rfl; rfl
  refine
    { toFun := pack
      invFun := unpack
      left_inv := fun v => by
        apply Subtype.ext
        apply toCols.injective
        rw [Equiv.apply_symm_apply]
        funext j
        have h0 := (toCols v.1 0).isLt; have h1 := (toCols v.1 1).isLt; have h2 := (toCols v.1 2).isLt
        fin_cases j <;> apply Fin.ext <;> dsimp [pack, unpack] <;> omega
      right_inv := fun x => by
        rcases x with ⟨k0, ⟨c3, ⟨c4, ⟨c5, c6⟩⟩⟩⟩
        let cols : Fin 7 → Fin 27 := fun j => match j with
          | ⟨0, _⟩ => ⟨k0.val % 27, by omega⟩
          | ⟨1, _⟩ => ⟨(k0.val / 27) % 27, by omega⟩
          | ⟨2, _⟩ => ⟨k0.val / 729, by have := k0.isLt; omega⟩
          | ⟨3, _⟩ => c3.1 | ⟨4, _⟩ => c4.1 | ⟨5, _⟩ => c5.1 | ⟨6, _⟩ => c6.1
        have hcol : ∀ j : Fin 7, toCols (toCols.symm cols) j = cols j :=
          fun j => congrFun (toCols.apply_symm_apply cols) j
        apply ext4_inj
        · apply Fin.ext; dsimp [pack, unpack]; rw [hcol 0, hcol 1, hcol 2]
          dsimp [cols]; have := k0.isLt; omega
        · exact hcol 3
        · exact hcol 4
        · exact hcol 5
        · exact hcol 6 }

-- ============================================================================
-- Section 6: Walk counts, equitable partition, and exact formula for a n
-- ============================================================================

def top3 {n : ℕ} (v : Fin (n + 2) → Fin 7 → Fin 3) (hn : 1 ≤ n) : Fin 3 → Fin 7 → Fin 3 :=
  fun r c => v ⟨r.val, by omega⟩ c

def top4 {n : ℕ} (v : Fin (n + 3) → Fin 7 → Fin 3) (hn : 1 ≤ n) : Fin 4 → Fin 7 → Fin 3 :=
  fun r c => v ⟨r.val, by omega⟩ c

def tailRows {n : ℕ} (v : Fin (n + 3) → Fin 7 → Fin 3) : Fin (n + 2) → Fin 7 → Fin 3 :=
  fun r c => v ⟨r.val + 1, by omega⟩ c

private lemma good_succ_iff {n : ℕ} (hn : 1 ≤ n) (v : Fin (n + 3) → Fin 7 → Fin 3) :
    Good (n := n + 1) v ↔ Good (n := 2) (top4 v hn) ∧ Good (n := n) (tailRows v) := by
  unfold Good
  have hblk_top4 : ∀ (i : Fin 2) (j : ℕ), j + 2 < 7 →
      blk (top4 v hn) i.val j = blk v i.val j := by
    intro i j hj; ext r c
    simp only [blk, Matrix.of_apply, ent, top4]
    have h1 : i.val + r.val < 4 := by omega
    have h2 : i.val + r.val < n + 3 := by omega
    have h3 : j + c.val < 7 := by omega
    simp [h1, h2, h3]
  have hblk_tail : ∀ (i : ℕ) (j : ℕ), i + 2 < n + 2 → j + 2 < 7 →
      blk (tailRows v) i j = blk v (i + 1) j := by
    intro i j hi hj; ext r c
    simp only [blk, Matrix.of_apply, ent, tailRows]
    have h1 : i + r.val < n + 2 := by omega
    have h2 : i + 1 + r.val < n + 3 := by omega
    have h3 : j + c.val < 7 := by omega
    simp only [h1, h2, h3, and_self, ↓reduceDIte]
    rw [show (⟨i + r.val + 1, by omega⟩ : Fin (n + 3)) = ⟨i + 1 + r.val, h2⟩ from Fin.ext (by dsimp; omega)]
  constructor
  · rintro ⟨hh, hv⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro i j
      rw [hblk_top4 i j.val (by omega), hblk_top4 i (j.val + 1) (by omega)]
      exact hh ⟨i.val, by omega⟩ j
    · intro i j
      fin_cases i
      rw [hblk_top4 ⟨0, by omega⟩ j.val (by omega), hblk_top4 ⟨1, by omega⟩ j.val (by omega)]
      exact hv ⟨0, by omega⟩ j
    · intro i j
      rw [hblk_tail i.val j.val (by omega) (by omega), hblk_tail i.val (j.val + 1) (by omega) (by omega)]
      exact hh ⟨i.val + 1, by omega⟩ j
    · intro i j
      rw [hblk_tail i.val j.val (by omega) (by omega), hblk_tail (i.val + 1) j.val (by omega) (by omega)]
      exact hv ⟨i.val + 1, by omega⟩ j
  · rintro ⟨⟨ht_h, ht_v⟩, ⟨tl_h, tl_v⟩⟩
    refine ⟨?_, ?_⟩
    · intro i j
      cases hi : i.val with
      | zero =>
        have h := ht_h ⟨0, by omega⟩ j
        rw [hblk_top4 ⟨0, by omega⟩ j.val (by omega), hblk_top4 ⟨0, by omega⟩ (j.val + 1) (by omega)] at h
        simpa [hi] using h
      | succ k =>
        have h := tl_h ⟨k, by omega⟩ j
        rw [hblk_tail k j.val (by omega) (by omega), hblk_tail k (j.val + 1) (by omega) (by omega)] at h
        simpa [hi] using h
    · intro i j
      cases hi : i.val with
      | zero =>
        have h := ht_v ⟨0, by omega⟩ j
        rw [hblk_top4 ⟨0, by omega⟩ j.val (by omega), hblk_top4 ⟨1, by omega⟩ j.val (by omega)] at h
        simpa [hi] using h
      | succ k =>
        have h := tl_v ⟨k, by omega⟩ j
        rw [hblk_tail k j.val (by omega) (by omega), hblk_tail (k + 1) j.val (by omega) (by omega)] at h
        simpa [hi] using h

private lemma good2_top3_good1 {e : Fin 4 → Fin 7 → Fin 3} (he : Good (n := 2) e) :
    Good (n := 1) (top3_4 e) := by
  refine ⟨fun i j => ?_, fun i => Fin.elim0 i⟩
  fin_cases i
  have h := he.1 ⟨0, by omega⟩ j
  have hb : ∀ (k : ℕ), k + 2 < 7 → blk (top3_4 e) 0 k = blk e 0 k := by
    intro k hk; ext r c; simp only [blk, Matrix.of_apply, ent, top3_4]
    have h1 : 0 + r.val < 3 := by omega
    have h2 : 0 + r.val < 4 := by omega
    have h3 : k + c.val < 7 := by omega
    simp only [h1, h2, h3, and_self, ↓reduceDIte]
  rw [hb j.val (by omega), hb (j.val + 1) (by omega)]
  exact h

private lemma good2_bot3_good1 {e : Fin 4 → Fin 7 → Fin 3} (he : Good (n := 2) e) :
    Good (n := 1) (bot3_4 e) := by
  refine ⟨fun i j => ?_, fun i => Fin.elim0 i⟩
  fin_cases i
  have h := he.1 ⟨1, by omega⟩ j
  have hb : ∀ (k : ℕ), k + 2 < 7 → blk (bot3_4 e) 0 k = blk e 1 k := by
    intro k hk; ext r c; simp only [blk, Matrix.of_apply, ent, bot3_4]
    have h1 : 0 + r.val < 3 := by omega
    have h2 : 1 + r.val < 4 := by omega
    have h3 : k + c.val < 7 := by omega
    simp only [h1, h2, h3, and_self, ↓reduceDIte]
    rw [show (⟨0 + r.val + 1, by omega⟩ : Fin 4) = ⟨1 + r.val, h2⟩ from Fin.ext (by dsimp; omega)]
  rw [hb j.val (by omega), hb (j.val + 1) (by omega)]
  exact h

def Walks (n : ℕ) (hn : 1 ≤ n) (s : Fin 3 → Fin 7 → Fin 3) : ℕ :=
  Fintype.card {v : Fin (n + 2) → Fin 7 → Fin 3 // Good v ∧ top3 v hn = s}

private lemma a_eq_sum_walks (n : ℕ) (hn : 1 ≤ n) :
    a n = ∑ s : Fin 3 → Fin 7 → Fin 3, Walks n hn s := by
  rw [a, ← Fintype.card_subtype]
  unfold Walks
  rw [← Fintype.card_sigma]
  apply Fintype.card_congr
  exact
    { toFun := fun v => ⟨top3 v.1 hn, ⟨v.1, v.2, rfl⟩⟩
      invFun := fun x => ⟨x.2.1, x.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨s, ⟨v, hv, hs⟩⟩ => by subst hs; rfl }

private lemma walks_one (s : Fin 3 → Fin 7 → Fin 3) (hs : Good (n := 1) s) :
    Walks 1 (le_refl 1) s = 1 := by
  unfold Walks
  have huniq : Unique {v : Fin 3 → Fin 7 → Fin 3 // Good (n := 1) v ∧ top3 v (le_refl 1) = s} :=
    { default := ⟨s, hs, by funext r c; rfl⟩
      uniq := fun ⟨v, _, hv⟩ => by
        apply Subtype.ext; funext r c
        have := congrFun (congrFun hv r) c
        exact this }
  exact Fintype.card_unique

private lemma walks_succ (n : ℕ) (hn : 1 ≤ n) (s : Fin 3 → Fin 7 → Fin 3) :
    Walks (n + 1) (by omega) s =
      ∑ e : {e : Fin 4 → Fin 7 → Fin 3 // Good (n := 2) e ∧ top3_4 e = s},
        Walks n hn (bot3_4 e.1) := by
  unfold Walks
  rw [← Fintype.card_sigma]
  apply Fintype.card_congr
  refine
    { toFun := fun v =>
        have hg := (good_succ_iff hn v.1).mp v.2.1
        ⟨⟨top4 v.1 hn, hg.1, by funext r c; exact congrFun (congrFun v.2.2 r) c⟩,
         ⟨tailRows v.1, hg.2, by funext r c; rfl⟩⟩
      invFun := fun x =>
        let e := x.1.1
        let v' := x.2.1
        let v : Fin (n + 3) → Fin 7 → Fin 3 := fun r c =>
          if h : r.val = 0 then e 0 c else v' ⟨r.val - 1, by omega⟩ c
        have htop4 : top4 v hn = e := by
          funext r c
          fin_cases r
          · simp [top4, v]
          · have := congrFun (congrFun x.2.2.2 0) c; simpa [top4, v, top3, bot3_4] using this
          · have := congrFun (congrFun x.2.2.2 1) c; simpa [top4, v, top3, bot3_4] using this
          · have := congrFun (congrFun x.2.2.2 2) c; simpa [top4, v, top3, bot3_4] using this
        have htail : tailRows v = v' := by
          funext r c; simp [tailRows, v]
        ⟨v, (good_succ_iff hn v).mpr ⟨htop4 ▸ x.1.2.1, htail ▸ x.2.2.1⟩, by
          funext r c
          have h1 : top3 v (by omega) r c = top3_4 (top4 v hn) r c := rfl
          rw [h1, htop4, x.1.2.2]⟩
      left_inv := fun v => by
        apply Subtype.ext; funext r c
        rcases r with ⟨rv, rlt⟩
        cases rv with
        | zero => simp [top4]
        | succ k => simp [tailRows]
      right_inv := fun ⟨⟨e, he, hes⟩, ⟨v', hv', hbot⟩⟩ => by
        let v : Fin (n + 3) → Fin 7 → Fin 3 := fun r c =>
          if h : r.val = 0 then e 0 c else v' ⟨r.val - 1, by omega⟩ c
        have htop4 : top4 v hn = e := by
          funext r c
          fin_cases r
          · simp [top4, v]
          · have := congrFun (congrFun hbot 0) c; simpa [top4, v, top3, bot3_4] using this
          · have := congrFun (congrFun hbot 1) c; simpa [top4, v, top3, bot3_4] using this
          · have := congrFun (congrFun hbot 2) c; simpa [top4, v, top3, bot3_4] using this
        have htail : tailRows v = v' := by
          funext r c; simp [tailRows, v]
        refine Sigma.ext (Subtype.ext htop4) ?_
        exact subtype_heq
          (by funext w; exact congrArg (fun z => Good w ∧ top3 w hn = bot3_4 z) htop4)
          htail _ _ }

def wNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, c => ((tRow c).map fun p => p.2 * wNat (n + 1) p.1).sum

-- Tally lemma: if row describes exact multiplicities of nbrs, weighted sums match!
private lemma countEq_eq_count (x : ℕ) (xs : List ℕ) : countEq x xs = xs.count x := by
  unfold countEq
  have h : ∀ (acc : ℕ), xs.foldl (fun a y => if y == x then a + 1 else a) acc = acc + xs.count x := by
    induction xs with
    | nil => intro acc; simp
    | cons y rest ih =>
      intro acc
      simp only [List.foldl_cons, List.count_cons]
      rw [ih]
      by_cases hyx : y = x
      · subst hyx; simp; omega
      · have hbeq : (y == x) = false := beq_false_of_ne hyx
        have hbeq' : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
        simp [hbeq]
  simpa using h 0

private lemma sum_map_eq_sum_toFinset_count (xs : List ℕ) (f : ℕ → ℕ) :
    (xs.map f).sum = ∑ d ∈ xs.toFinset, xs.count d * f d := by
  classical
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [ih]
    by_cases ha : a ∈ rest.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit := Finset.add_sum_erase rest.toFinset (fun d => (a :: rest).count d * f d) ha
      have hsplit2 := Finset.add_sum_erase rest.toFinset (fun d => rest.count d * f d) ha
      rw [← hsplit, ← hsplit2]
      have hrest_eq : ∑ d ∈ rest.toFinset.erase a, (a :: rest).count d * f d =
          ∑ d ∈ rest.toFinset.erase a, rest.count d * f d := by
        apply Finset.sum_congr rfl
        intro d hd
        have hne : d ≠ a := (Finset.mem_erase.mp hd).1
        simp [List.count_cons, beq_false_of_ne (Ne.symm hne)]
      rw [hrest_eq]
      simp only [List.count_cons_self]
      ring
    · rw [Finset.sum_insert ha]
      have ha_not : a ∉ rest := by simpa using ha
      have hcnt0 : rest.count a = 0 := List.count_eq_zero.mpr ha_not
      have hrest_eq : ∑ d ∈ rest.toFinset, (a :: rest).count d * f d =
          ∑ d ∈ rest.toFinset, rest.count d * f d := by
        apply Finset.sum_congr rfl
        intro d hd
        have hne : d ≠ a := fun h => ha (h ▸ hd)
        simp [List.count_cons, beq_false_of_ne (Ne.symm hne)]
      rw [hrest_eq, List.count_cons_self, hcnt0]
      ring

private lemma sum_map_eq_row_sum {nbrs : List ℕ} {row : List (ℕ × ℕ)}
    (hnd : (row.map Prod.fst).Nodup)
    (hlen : (row.map Prod.snd).sum = nbrs.length)
    (hcnt : ∀ p ∈ row, nbrs.count p.1 = p.2)
    (f : ℕ → ℕ) :
    (nbrs.map f).sum = (row.map fun p => p.2 * f p.1).sum := by
  classical
  have hrow_sum : ∀ (g : ℕ → ℕ),
      (row.map fun p => p.2 * g p.1).sum = ∑ d ∈ (row.map Prod.fst).toFinset, nbrs.count d * g d := by
    intro g
    clear hlen
    induction row with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons] at hnd ⊢
      have hp_not : p.1 ∉ (rest.map Prod.fst).toFinset := by
        simpa using (List.nodup_cons.mp hnd).1
      rw [Finset.sum_insert hp_not, ih (List.nodup_cons.mp hnd).2 (fun q hq => hcnt q (List.mem_cons_of_mem p hq))]
      rw [hcnt p (List.mem_cons_self)]
  rw [sum_map_eq_sum_toFinset_count nbrs f, hrow_sum f]
  have hcard_eq : ∑ d ∈ (row.map Prod.fst).toFinset, nbrs.count d =
      ∑ d ∈ nbrs.toFinset, nbrs.count d := by
    have h1 := hrow_sum (fun _ => 1)
    simp only [mul_one] at h1
    have h1' : (row.map Prod.snd).sum = ∑ d ∈ (row.map Prod.fst).toFinset, nbrs.count d := h1
    have h2 := sum_map_eq_sum_toFinset_count nbrs (fun _ => 1)
    simp only [mul_one, List.map_const', List.sum_replicate, smul_eq_mul] at h2
    omega
  have hsub : nbrs.toFinset ⊆ (row.map Prod.fst).toFinset := by
    intro x hx
    by_contra hxnot
    have hpos : 0 < nbrs.count x := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
    have hle : ∑ d ∈ (row.map Prod.fst).toFinset, nbrs.count d ≤
        ∑ d ∈ nbrs.toFinset.erase x, nbrs.count d := by
      have h1 : ∑ d ∈ (row.map Prod.fst).toFinset, nbrs.count d =
          ∑ d ∈ (row.map Prod.fst).toFinset ∩ nbrs.toFinset, nbrs.count d := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro d _ hd
        have : d ∉ nbrs := by
          intro hm; exact hd (Finset.mem_inter.mpr ⟨‹_›, List.mem_toFinset.mpr hm⟩)
        exact List.count_eq_zero.mpr this
      rw [h1]
      apply Finset.sum_le_sum_of_subset
      intro d hd
      rcases Finset.mem_inter.mp hd with ⟨hd1, hd2⟩
      exact Finset.mem_erase.mpr ⟨fun hdx => hxnot (hdx ▸ hd1), hd2⟩
    have htot := Finset.add_sum_erase nbrs.toFinset (fun d => nbrs.count d) hx
    omega
  apply Finset.sum_subset hsub
  intro d _ hd
  have : d ∉ nbrs := by simpa using hd
  simp [List.count_eq_zero.mpr this]

private lemma shiftDown_eq (e : Fin 4 → Fin 7 → Fin 3) :
    shiftDown (stripVal (top3_4 e)) (row7Val (e 3)) = stripVal (bot3_4 e) := by
  have hs1 : stripVal (top3_4 e) = row7Val (e 0) + 2187 * (row7Val (e 1) + 2187 * row7Val (e 2)) := rfl
  have hs2 : stripVal (bot3_4 e) = row7Val (e 1) + 2187 * (row7Val (e 2) + 2187 * row7Val (e 3)) := rfl
  unfold shiftDown
  rw [hs1, hs2]
  have h0 := row7Val_lt (e 0); have h1 := row7Val_lt (e 1); have h2 := row7Val_lt (e 2)
  omega

private lemma active_r3_lt {u c : ℕ} {r3s : List ℕ}
    (hlk : activeTree.lookup u = some (c, r3s)) {r3 : ℕ} (hr3 : r3 ∈ r3s) : r3 < 2187 := by
  have hkv := (BST.lookup_eq_some_iff c5_range u (c, r3s)).mp hlk
  have hall := (BST.all_iff _ activeTree).mp c5_inc (u, (c, r3s)) hkv
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hall
  exact hall.2 r3 hr3

private lemma active_c_lt {u c : ℕ} {r3s : List ℕ}
    (hlk : activeTree.lookup u = some (c, r3s)) : c < 31 := by
  have hkv := (BST.lookup_eq_some_iff c5_range u (c, r3s)).mp hlk
  have hall := (BST.all_iff _ activeTree).mp c5_inc (u, (c, r3s)) hkv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  exact hall.1.1.1.2

private lemma active_r3s_nodup {u c : ℕ} {r3s : List ℕ}
    (hlk : activeTree.lookup u = some (c, r3s)) : r3s.Nodup := by
  have hkv := (BST.lookup_eq_some_iff c5_range u (c, r3s)).mp hlk
  have hall := (BST.all_iff _ activeTree).mp active_inc_only (u, (c, r3s)) hkv
  exact isStrictInc_nodup hall

private lemma walks_eq_wNat :
    ∀ (n : ℕ) (hn : 1 ≤ n) (s : Fin 3 → Fin 7 → Fin 3),
      Good (n := 1) s → Walks n hn s = wNat n (clsOf (stripVal s)) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ s hs
      rw [walks_one s hs]; rfl
    | succ k =>
      intro _ s _
      rw [walks_succ (k + 1) (by omega) s]
      unfold clsOf
      cases hlk : activeTree.lookup (stripVal s) with
      | none =>
        have hempty : IsEmpty {e : Fin 4 → Fin 7 → Fin 3 // Good (n := 2) e ∧ top3_4 e = s} := by
          refine ⟨fun ⟨e, he, htop⟩ => ?_⟩
          have ha := (good2_iff_active e).mp he
          rw [htop] at ha
          rcases (memActive_iff _ _).mp ha with ⟨c, r3s, hlk', _⟩
          rw [hlk] at hlk'; cases hlk'
        rw [Finset.sum_eq_zero (fun x _ => hempty.elim x)]
        rfl
      | some p =>
        rcases p with ⟨c, r3s⟩
        -- Biject valid 4x7 extensions of s with {r3 : Fin 2187 // r3.val ∈ r3s}
        let eOf (r3 : Fin 2187) : Fin 4 → Fin 7 → Fin 3 := fun r col =>
          match r with
          | ⟨0, _⟩ => s 0 col
          | ⟨1, _⟩ => s 1 col
          | ⟨2, _⟩ => s 2 col
          | ⟨3, _⟩ => equivRow7.symm r3 col
        have heOf_top : ∀ r3, top3_4 (eOf r3) = s := fun r3 => by
          funext r col; fin_cases r <;> rfl
        have heOf_r3 : ∀ r3, row7Val (eOf r3 3) = r3.val := fun r3 =>
          congrArg Fin.val (equivRow7.right_inv r3)
        let equivExt : {e : Fin 4 → Fin 7 → Fin 3 // Good (n := 2) e ∧ top3_4 e = s} ≃
            {r3 : Fin 2187 // r3.val ∈ r3s} :=
          { toFun := fun ⟨e, he, htop⟩ =>
              ⟨equivRow7 (e 3), by
                have hm := (good2_iff_active e).mp he
                rw [htop] at hm
                rcases (memActive_iff _ _).mp hm with ⟨c', r3s', hlk', hr3'⟩
                rw [hlk] at hlk'; cases hlk'
                exact hr3'⟩
            invFun := fun ⟨r3, hr3⟩ =>
              ⟨eOf r3,
               (good2_iff_active (eOf r3)).mpr
                 ((memActive_iff _ _).mpr ⟨c, r3s, by rw [heOf_top]; exact hlk,
                   by rw [heOf_r3]; exact hr3⟩),
               heOf_top r3⟩
            left_inv := fun ⟨e, _, htop⟩ => by
              apply Subtype.ext; funext r col
              fin_cases r
              · exact (congrFun (congrFun htop 0) col).symm
              · exact (congrFun (congrFun htop 1) col).symm
              · exact (congrFun (congrFun htop 2) col).symm
              · exact congrFun (equivRow7.left_inv (e 3)) col
            right_inv := fun ⟨r3, _⟩ => by
              apply Subtype.ext; exact equivRow7.right_inv r3 }
        rw [Fintype.sum_equiv equivExt _ (fun r3 => wNat (k + 1) (clsOf (shiftDown (stripVal s) r3.1.val))) ?_]
        · rw [sum_subtype_mem_nodup (active_r3s_nodup hlk) (fun _ h => active_r3_lt hlk h)
            (fun r3 => wNat (k + 1) (clsOf (shiftDown (stripVal s) r3)))]
          have hcomp : (r3s.map fun r3 => wNat (k + 1) (clsOf (shiftDown (stripVal s) r3))) =
              ((r3s.map fun r3 => clsOf (shiftDown (stripVal s) r3)).map fun d => wNat (k + 1) d) := by
            rw [List.map_map]; rfl
          rw [hcomp]
          have hkv := (BST.lookup_eq_some_iff c5_range (stripVal s) (c, r3s)).mp hlk
          have heq := (BST.all_iff _ activeTree).mp c6_equit (stripVal s, (c, r3s)) hkv
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at heq
          have hc32 : c < 32 := by have := active_c_lt hlk; omega
          have htr := List.all_eq_true.mp c6_trow c (List.mem_range.mpr hc32)
          simp only [Bool.and_eq_true] at htr
          rw [sum_map_eq_row_sum (isStrictInc_nodup htr.1) heq.1
            (fun q hq => by rw [← countEq_eq_count]; exact heq.2 q hq) (fun d => wNat (k + 1) d)]
          rfl
        · intro ⟨e, he, htop⟩
          rw [ih (by omega) (bot3_4 e) (good2_bot3_good1 he)]
          have hsd : stripVal (bot3_4 e) = shiftDown (stripVal s) (row7Val (e 3)) := by
            rw [← shiftDown_eq e, htop]
          exact congrArg (wNat (k + 1)) (congrArg clsOf hsd)

private lemma walks_zero_of_lookup_none {n : ℕ} (hn : 2 ≤ n) (s : Fin 3 → Fin 7 → Fin 3)
    (hnone : activeTree.lookup (stripVal s) = none) :
    Walks n (by omega) s = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [walks_succ m (by omega) s]
  apply Finset.sum_eq_zero
  intro ⟨e, he, htop⟩ _
  exfalso
  have hm := (good2_iff_active e).mp he
  rw [htop] at hm
  rcases (memActive_iff _ _).mp hm with ⟨c, r3s, hlk, _⟩
  rw [hnone] at hlk; cases hlk

private lemma active_good1 {s : Fin 3 → Fin 7 → Fin 3} {c : ℕ} {r3s : List ℕ}
    (hlk : activeTree.lookup (stripVal s) = some (c, r3s)) :
    Good (n := 1) s := by
  have hkv := (BST.lookup_eq_some_iff c5_range (stripVal s) (c, r3s)).mp hlk
  have hinc := (BST.all_iff _ activeTree).mp c5_inc (stripVal s, (c, r3s)) hkv
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at hinc
  rcases hinc.1.1.2 with ⟨r3, hr3⟩
  have hr3lt : r3 < 2187 := active_r3_lt hlk hr3
  let e : Fin 4 → Fin 7 → Fin 3 := fun r col =>
    match r with
    | ⟨0, _⟩ => s 0 col | ⟨1, _⟩ => s 1 col | ⟨2, _⟩ => s 2 col
    | ⟨3, _⟩ => equivRow7.symm ⟨r3, hr3lt⟩ col
  have htop : top3_4 e = s := by funext r col; fin_cases r <;> rfl
  have hr3eq : row7Val (e 3) = r3 := congrArg Fin.val (equivRow7.right_inv ⟨r3, hr3lt⟩)
  have he : Good (n := 2) e := (good2_iff_active e).mpr
    ((memActive_iff _ _).mpr ⟨c, r3s, by rw [htop]; exact hlk, by rw [hr3eq]; exact hr3⟩)
  rw [← htop]
  exact good2_top3_good1 he

private lemma active_key_lt : activeTree.all (fun u _ => decide (u < 10460353203)) = true := by
  rw [BST.all_iff]; intro kv hkv
  have h := (BST.all_iff _ activeTree).mp c5_inc kv hkv
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1

private lemma active_sum_by_class (f : ℕ → ℕ) :
    activeTree.sum (fun _ p => f p.1) = ((List.range 31).map fun c => cntCls c * f c).sum := by
  have hcnt : ∀ c < 31, activeTree.sum (fun _ p => if p.1 == c then 1 else 0) = cntCls c := by
    intro c hc
    have h := List.all_eq_true.mp c6_cnts c (List.mem_range.mpr hc)
    simpa [beq_iff_eq] using h
  have hgen : ∀ (xs : List (ℕ × (ℕ × List ℕ))),
      (∀ kv ∈ xs, kv.2.1 < 31) →
      (xs.map fun kv => f kv.2.1).sum =
        ((List.range 31).map fun c => (xs.map fun kv => if kv.2.1 == c then 1 else 0).sum * f c).sum := by
    intro xs hlt
    induction xs with
    | nil => simp
    | cons kv rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih (fun x hx => hlt x (List.mem_cons_of_mem kv hx))]
      have hkv31 : kv.2.1 < 31 := hlt kv (List.mem_cons_self)
      have hstep : ∀ (cs : List ℕ), cs.Nodup →
          (cs.map fun c => ((if kv.2.1 == c then 1 else 0) +
              (rest.map fun x => if x.2.1 == c then 1 else 0).sum) * f c).sum =
          (if kv.2.1 ∈ cs then f kv.2.1 else 0) +
          (cs.map fun c => (rest.map fun x => if x.2.1 == c then 1 else 0).sum * f c).sum := by
        intro cs hnd
        induction cs with
        | nil => simp
        | cons c tail ihc =>
          simp only [List.map_cons, List.sum_cons, List.mem_cons]
          rw [ihc (List.nodup_cons.mp hnd).2]
          by_cases hceq : kv.2.1 = c
          · subst hceq
            have hnot : kv.2.1 ∉ tail := (List.nodup_cons.mp hnd).1
            simp [hnot]; ring
          · have hbeq : (kv.2.1 == c) = false := beq_false_of_ne hceq
            simp [hbeq, hceq]; ring
      have hres := hstep (List.range 31) List.nodup_range
      simp only [List.mem_range, hkv31, ↓reduceIte] at hres
      omega
  rw [BST.sum_eq]
  rw [hgen activeTree.toList (fun kv hkv => by
    have h := (BST.all_iff _ activeTree).mp c5_inc kv hkv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.2)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  have hc31 : c < 31 := List.mem_range.mp hc
  rw [← BST.sum_eq (fun _ p => if p.1 == c then 1 else 0) activeTree, hcnt c hc31]

private lemma stripVal_symm (x : Fin 10460353203) : stripVal (equivStrip.symm x) = x.val :=
  congrArg Fin.val (equivStrip.apply_symm_apply x)

private theorem a_eq_sum_wNat (n : ℕ) (hn : 1 ≤ n) :
    a n = ((List.range 32).map fun c => cntCls c * wNat n c).sum := by
  by_cases h1 : n = 1
  · subst h1
    rw [a_one]
    rfl
  · have hn2 : 2 ≤ n := by omega
    rw [a_eq_sum_walks n hn]
    rw [Fintype.sum_equiv equivStrip _ (fun x => Walks n hn (equivStrip.symm x))
      (fun s => by rw [equivStrip.symm_apply_apply])]
    have hsum_dite : (∑ x : Fin 10460353203, Walks n hn (equivStrip.symm x)) =
        ∑ x : Fin 10460353203, (if h : x.val < 10460353203 then Walks n hn (equivStrip.symm ⟨x.val, h⟩) else 0) :=
      Finset.sum_congr rfl fun x _ => by simp
    rw [hsum_dite, sum_fin_eq_bst_sum c5_range active_key_lt
      (fun x => if h : x < 10460353203 then Walks n hn (equivStrip.symm ⟨x, h⟩) else 0)
      (fun k hk hnone => by
        simp only [hk, ↓reduceDIte]
        apply walks_zero_of_lookup_none hn2
        rw [stripVal_symm]; exact hnone)]
    have hsum_eq : activeTree.sum
        (fun x _ => if h : x < 10460353203 then Walks n hn (equivStrip.symm ⟨x, h⟩) else 0) =
        activeTree.sum (fun _ p => wNat n p.1) := by
      rw [BST.sum_eq, BST.sum_eq]
      apply congrArg List.sum
      apply List.map_congr_left
      intro kv hkv
      have hlt : kv.1 < 10460353203 := by
        have h := (BST.all_iff _ activeTree).mp active_key_lt kv hkv
        simpa using h
      simp only [hlt, ↓reduceDIte]
      have hlk : activeTree.lookup (stripVal (equivStrip.symm ⟨kv.1, hlt⟩)) = some kv.2 := by
        rw [stripVal_symm]
        exact (BST.lookup_eq_some_iff c5_range kv.1 kv.2).mpr hkv
      rw [walks_eq_wNat n hn _ (active_good1 hlk)]
      unfold clsOf
      rw [hlk]
    rw [hsum_eq, active_sum_by_class (wNat n)]
    have hr32 : List.range 32 = List.range 31 ++ [31] := List.range_succ
    rw [hr32, List.map_append, List.sum_append]
    have hw31 : wNat n 31 = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rfl
    simp [hw31]

-- ============================================================================
-- Section 7: Recurrence for n ≥ 14 and PowerSeries identity over ℚ
-- ============================================================================

def wInt (n c : ℕ) : ℤ := (wNat n c : ℤ)

def err (k c : ℕ) : ℤ :=
  wInt (k + 7) c - 2 * wInt (k + 6) c + wInt (k + 5) c - 2 * wInt (k + 4) c +
    4 * wInt (k + 3) c - 2 * wInt (k + 2) c - 2 * wInt (k + 1) c + 2 * wInt k c

private lemma wInt_succ (n : ℕ) (hn : 1 ≤ n) (c : ℕ) :
    wInt (n + 1) c = ((tRow c).map fun p => (p.2 : ℤ) * wInt n p.1).sum := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hw : wNat (m + 2) c = ((tRow c).map fun p => p.2 * wNat (m + 1) p.1).sum := rfl
  change (wNat (m + 2) c : ℤ) = _
  rw [hw]
  generalize tRow c = l
  induction l with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    rw [ih]
    rfl

private lemma err_succ (k : ℕ) (hk : 1 ≤ k) (c : ℕ) :
    err (k + 1) c = ((tRow c).map fun p => (p.2 : ℤ) * err k p.1).sum := by
  unfold err
  rw [wInt_succ (k + 7) (by omega), wInt_succ (k + 6) (by omega),
      wInt_succ (k + 5) (by omega), wInt_succ (k + 4) (by omega),
      wInt_succ (k + 3) (by omega), wInt_succ (k + 2) (by omega),
      wInt_succ (k + 1) (by omega), wInt_succ k hk]
  induction (tRow c) with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem err_seven : (List.range 32).all (fun c => decide (err 7 c = 0)) = true := by decide

private lemma err_eq_zero : ∀ k : ℕ, 7 ≤ k → ∀ c : ℕ, c < 32 → err k c = 0 := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro c hc
    have h := List.all_eq_true.mp err_seven c (List.mem_range.mpr hc)
    simpa using h
  | succ m hm ih =>
    intro c hc
    rw [err_succ m (by omega) c]
    have htr := List.all_eq_true.mp c6_trow c (List.mem_range.mpr hc)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at htr
    have hall : ∀ p ∈ tRow c, (p.2 : ℤ) * err m p.1 = 0 := by
      intro p hp
      rw [ih p.1 (htr.2 p hp), mul_zero]
    have hmap : ((tRow c).map fun p => (p.2 : ℤ) * err m p.1) =
        ((tRow c).map fun _ => (0 : ℤ)) := List.map_congr_left hall
    rw [hmap]
    simp

private theorem recurrence (n : ℕ) (hn : 14 ≤ n) :
    (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) - 4 * a (n - 4) +
      2 * a (n - 5) + 2 * a (n - 6) - 2 * a (n - 7) := by
  set k := n - 7
  have hk : 7 ≤ k := by omega
  have h0 : n = k + 7 := by omega
  have h1 : n - 1 = k + 6 := by omega
  have h2 : n - 2 = k + 5 := by omega
  have h3 : n - 3 = k + 4 := by omega
  have h4 : n - 4 = k + 3 := by omega
  have h5 : n - 5 = k + 2 := by omega
  have h6 : n - 6 = k + 1 := by omega
  rw [h1, h2, h3, h4, h5, h6, h0]
  have ha : ∀ m : ℕ, 1 ≤ m → (a m : ℤ) = ((List.range 32).map fun c => (cntCls c : ℤ) * wInt m c).sum := by
    intro m hm
    rw [a_eq_sum_wNat m hm]
    unfold wInt
    induction (List.range 32) with
    | nil => simp
    | cons c rest ih => simp [ih]
  have hlin : (a (k + 7) : ℤ) - 2 * a (k + 6) + a (k + 5) - 2 * a (k + 4) +
      4 * a (k + 3) - 2 * a (k + 2) - 2 * a (k + 1) + 2 * a k =
      ((List.range 32).map fun c => (cntCls c : ℤ) * err k c).sum := by
    rw [ha (k + 7) (by omega), ha (k + 6) (by omega), ha (k + 5) (by omega),
        ha (k + 4) (by omega), ha (k + 3) (by omega), ha (k + 2) (by omega),
        ha (k + 1) (by omega), ha k (by omega)]
    unfold err
    induction (List.range 32) with
    | nil => simp
    | cons c rest ih => simp only [List.map_cons, List.sum_cons]; linarith
  have hzero : ((List.range 32).map fun c => (cntCls c : ℤ) * err k c).sum = 0 := by
    have hmap : ((List.range 32).map fun c => (cntCls c : ℤ) * err k c) =
        ((List.range 32).map fun _ => (0 : ℤ)) :=
      List.map_congr_left fun c hc => by rw [err_eq_zero k hk c (List.mem_range.mp hc), mul_zero]
    rw [hmap]; simp
  linarith

private lemma a_val_1 : a 1 = 12122 := by rw [a_eq_sum_wNat 1 (by omega)]; rfl
private lemma a_val_2 : a 2 = 2617 := by rw [a_eq_sum_wNat 2 (by omega)]; rfl
private lemma a_val_3 : a 3 = 4807 := by rw [a_eq_sum_wNat 3 (by omega)]; rfl
private lemma a_val_4 : a 4 = 11557 := by rw [a_eq_sum_wNat 4 (by omega)]; rfl
private lemma a_val_5 : a 5 = 21007 := by rw [a_eq_sum_wNat 5 (by omega)]; rfl
private lemma a_val_6 : a 6 = 23389 := by rw [a_eq_sum_wNat 6 (by omega)]; rfl
private lemma a_val_7 : a 7 = 27391 := by rw [a_eq_sum_wNat 7 (by omega)]; rfl
private lemma a_val_8 : a 8 = 33445 := by rw [a_eq_sum_wNat 8 (by omega)]; rfl
private lemma a_val_9 : a 9 = 44263 := by rw [a_eq_sum_wNat 9 (by omega)]; rfl
private lemma a_val_10 : a 10 = 68269 := by rw [a_eq_sum_wNat 10 (by omega)]; rfl
private lemma a_val_11 : a 11 = 104335 := by rw [a_eq_sum_wNat 11 (by omega)]; rfl
private lemma a_val_12 : a 12 = 154693 := by rw [a_eq_sum_wNat 12 (by omega)]; rfl
private lemma a_val_13 : a 13 = 256359 := by rw [a_eq_sum_wNat 13 (by omega)]; rfl

open PowerSeries in
private theorem gf_identity :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 - X - 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 6)) =
      X * (12122 - 21627 * X + 11695 * X ^ 2 - 19684 * X ^ 3 + 45954 * X ^ 4 - 30458 * X ^ 5 -
        31744 * X ^ 6 + 15662 * X ^ 7 + 14520 * X ^ 8 - 3552 * X ^ 9 - 10944 * X ^ 10 +
        16928 * X ^ 12) := by
  set F : PowerSeries ℚ := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)
  have hQ : ((1 - X) * (1 - X - 2 * X ^ 3 + 2 * X ^ 4 - 2 * X ^ 6) : PowerSeries ℚ) =
      1 - 2 * X + X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7 := by ring
  rw [hQ]
  have hLHS : F * (1 - 2 * X + X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 - 2 * X ^ 5 - 2 * X ^ 6 + 2 * X ^ 7) =
      F - (2 : ℚ) • (X ^ 1 * F) + X ^ 2 * F - (2 : ℚ) • (X ^ 3 * F) + (4 : ℚ) • (X ^ 4 * F) -
      (2 : ℚ) • (X ^ 5 * F) - (2 : ℚ) • (X ^ 6 * F) + (2 : ℚ) • (X ^ 7 * F) := by
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  have hRHS : X * (12122 - 21627 * X + 11695 * X ^ 2 - 19684 * X ^ 3 + 45954 * X ^ 4 -
      30458 * X ^ 5 - 31744 * X ^ 6 + 15662 * X ^ 7 + 14520 * X ^ 8 - 3552 * X ^ 9 -
      10944 * X ^ 10 + 16928 * X ^ 12 : PowerSeries ℚ) =
      (12122 : ℚ) • X ^ 1 - (21627 : ℚ) • X ^ 2 + (11695 : ℚ) • X ^ 3 - (19684 : ℚ) • X ^ 4 +
      (45954 : ℚ) • X ^ 5 - (30458 : ℚ) • X ^ 6 - (31744 : ℚ) • X ^ 7 + (15662 : ℚ) • X ^ 8 +
      (14520 : ℚ) • X ^ 9 - (3552 : ℚ) • X ^ 10 - (10944 : ℚ) • X ^ 11 + (16928 : ℚ) • X ^ 13 := by
    simp only [smul_eq_C_mul, map_ofNat]
    ring
  rw [hLHS, hRHS]
  ext n
  have hcoeff_mul : ∀ (k : ℕ), PowerSeries.coeff n (X ^ k * F) =
      if k ≤ n then PowerSeries.coeff (n - k) F else 0 := fun k => by
    rw [PowerSeries.coeff_X_pow_mul']
  have hcoeff_F : ∀ (m : ℕ), PowerSeries.coeff m F = if m = 0 then (0 : ℚ) else (a m : ℚ) := fun m => by
    simp [F]
  simp only [map_add, map_sub, map_smul, smul_eq_mul, PowerSeries.coeff_X_pow,
    hcoeff_mul, hcoeff_F]
  by_cases hn : n < 14
  · interval_cases n <;>
      simp [a_val_1, a_val_2, a_val_3, a_val_4, a_val_5, a_val_6, a_val_7,
            a_val_8, a_val_9, a_val_10, a_val_11, a_val_12, a_val_13] <;>
      norm_num
  · have hn14 : 14 ≤ n := by omega
    have hrec_int := recurrence n hn14
    have hrec_q : (a n : ℚ) = 2 * a (n - 1) - a (n - 2) + 2 * a (n - 3) - 4 * a (n - 4) +
        2 * a (n - 5) + 2 * a (n - 6) - 2 * a (n - 7) := by
      exact_mod_cast hrec_int
    have hne : n ≠ 0 ∧ n - 1 ≠ 0 ∧ n - 2 ≠ 0 ∧ n - 3 ≠ 0 ∧ n - 4 ≠ 0 ∧ n - 5 ≠ 0 ∧ n - 6 ≠ 0 ∧ n - 7 ≠ 0 := by omega
    have hle : 1 ≤ n ∧ 2 ≤ n ∧ 3 ≤ n ∧ 4 ≤ n ∧ 5 ≤ n ∧ 6 ≤ n ∧ 7 ≤ n := by omega
    have hne_rhs : n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 7 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 10 ∧ n ≠ 11 ∧ n ≠ 13 := by omega
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2,
      hle.1, hle.2.1, hle.2.2.1, hle.2.2.2.1, hle.2.2.2.2.1, hle.2.2.2.2.2.1, hle.2.2.2.2.2.2,
      hne_rhs.1, hne_rhs.2.1, hne_rhs.2.2.1, hne_rhs.2.2.2.1, hne_rhs.2.2.2.2.1,
      hne_rhs.2.2.2.2.2.1, hne_rhs.2.2.2.2.2.2.1, hne_rhs.2.2.2.2.2.2.2.1,
      hne_rhs.2.2.2.2.2.2.2.2.1, hne_rhs.2.2.2.2.2.2.2.2.2.1, hne_rhs.2.2.2.2.2.2.2.2.2.2.1,
      hne_rhs.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte]
    linarith

end OEISA186564Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a186564.main :=
  ⟨OEISA186564Proof.recurrence, OEISA186564Proof.gf_identity⟩
