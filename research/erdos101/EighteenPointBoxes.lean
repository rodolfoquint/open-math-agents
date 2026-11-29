import research.erdos101.DenseShadowBoxes

/-!
# Eighteen-point configurations for Erdős 101

For a positive fraction of the ordered six-center choices, all twelve
cross-color lines can be completed by twelve different selected points,
each outside the six centers. Thus every configuration uses eighteen
distinct points of the original planar set. The counted objects remain
the ordered choices of centers.

Two endpoints of a selected triple determine its third endpoint uniquely. For
each possible repeated completion on opposite corners this leaves at most
five free center coordinates. Six possible opposite-corner collisions and
three repeated central coordinates together exclude at most 9 n⁵ choices.

See `Erdos101BoxEighteen.abundant_eighteen_boxes` for the density statement.
-/

namespace Erdos101BoxCompletionCollisions

open Finset Erdos101BoxNondegeneracy
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

def diagonalCollision (R : α → β → γ → Prop) (b : Box α β γ) : Prop :=
  ∃ c, R b.1.1 b.2.1.1 c ∧ R b.1.2 b.2.1.2 c

def swapFirst : Box α β γ ≃ Box α β γ where
  toFun b := ((b.1.2, b.1.1), b.2)
  invFun b := ((b.1.2, b.1.1), b.2)
  left_inv _ := rfl
  right_inv _ := rfl

def rotate : Box α β γ ≃ Box β γ α where
  toFun b := (b.2.1, b.2.2, b.1)
  invFun b := (b.2.2, b.1, b.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def oppositeCollision (R : α → β → γ → Prop) (b : Box α β γ) : Prop :=
  diagonalCollision R b ∨ diagonalCollision R (swapFirst b)

def completionCollision (R : α → β → γ → Prop) (b : Box α β γ) : Prop :=
  oppositeCollision R b ∨
  oppositeCollision (fun b c a => R a b c) (rotate b) ∨
  oppositeCollision (fun c a b => R a b c) (rotate (rotate b))

private theorem card_filter_equiv {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (P : B → Prop) :
    (univ.filter (fun a => P (e a))).card = (univ.filter P).card := by
  apply card_bijective e e.bijective
  intro a
  simp

theorem diagonal_collision_card_le (R : α → β → γ → Prop)
    (inj₁ : ∀ ⦃a b c b'⦄, R a b c → R a b' c → b = b')
    (inj₂ : ∀ ⦃a b c c'⦄, R a b c → R a b c' → c = c')
    {n : ℕ} (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n)
    (hc : Fintype.card γ ≤ n) :
    (univ.filter (diagonalCollision R)).card ≤ n^5 := by
  have hcard : (univ.filter (diagonalCollision R)).card ≤
      (univ : Finset ((α × α) × β × (γ × γ))).card := by
    apply card_le_card_of_injOn (fun b : Box α β γ => (b.1, b.2.1.1, b.2.2))
    · intro b _
      exact mem_univ _
    · rintro ⟨⟨a0,a1⟩,⟨b0,b1⟩,⟨c0,c1⟩⟩ he
        ⟨⟨a0',a1'⟩,⟨b0',b1'⟩,⟨c0',c1'⟩⟩ hf eq
      simp only [Prod.mk.injEq] at eq
      rcases eq with ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩
      obtain ⟨z,hz0,hz1⟩ := (mem_filter.mp he).2
      obtain ⟨z',hz0',hz1'⟩ := (mem_filter.mp hf).2
      have zz : z = z' := inj₂ hz0 hz0'
      subst z'
      have bb : b1 = b1' := inj₁ hz1 hz1'
      subst b1'
      rfl
  apply hcard.trans
  simp only [card_univ, Fintype.card_prod]
  calc
    _ ≤ (n*n) * (n*(n*n)) := by gcongr
    _ = n^5 := by ring

theorem opposite_collision_card_le (R : α → β → γ → Prop)
    (inj₁ : ∀ ⦃a b c b'⦄, R a b c → R a b' c → b = b')
    (inj₂ : ∀ ⦃a b c c'⦄, R a b c → R a b c' → c = c')
    {n : ℕ} (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n)
    (hc : Fintype.card γ ≤ n) :
    (univ.filter (oppositeCollision R)).card ≤ 2*n^5 := by
  have h0 := diagonal_collision_card_le R inj₁ inj₂ ha hb hc
  have h1 : (univ.filter (fun b => diagonalCollision R (swapFirst b))).card ≤ n^5 := by
    rw [card_filter_equiv swapFirst (diagonalCollision R)]
    exact h0
  have hs : univ.filter (oppositeCollision R) ⊆
      univ.filter (diagonalCollision R) ∪
        univ.filter (fun b => diagonalCollision R (swapFirst b)) := by
    intro b hb
    rcases (mem_filter.mp hb).2 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    ((Nat.add_le_add h0 h1).trans (by omega)))

theorem completion_collision_card_le (R : α → β → γ → Prop)
    (inj₀ : ∀ ⦃a b c a'⦄, R a b c → R a' b c → a = a')
    (inj₁ : ∀ ⦃a b c b'⦄, R a b c → R a b' c → b = b')
    (inj₂ : ∀ ⦃a b c c'⦄, R a b c → R a b c' → c = c')
    {n : ℕ} (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n)
    (hc : Fintype.card γ ≤ n) :
    (univ.filter (completionCollision R)).card ≤ 6*n^5 := by
  have h0 := opposite_collision_card_le R inj₁ inj₂ ha hb hc
  have h1 : (univ.filter (fun b : Box α β γ =>
      oppositeCollision (fun b c a => R a b c) (rotate b))).card ≤ 2*n^5 := by
    rw [card_filter_equiv rotate]
    exact opposite_collision_card_le (fun b c a => R a b c)
      (fun _ _ _ _ h h' => inj₂ h h') (fun _ _ _ _ h h' => inj₀ h h') hb hc ha
  have h2 : (univ.filter (fun b : Box α β γ =>
      oppositeCollision (fun c a b => R a b c) (rotate (rotate b)))).card ≤ 2*n^5 := by
    change (univ.filter (fun b => oppositeCollision (fun c a b => R a b c)
      ((rotate.trans rotate) b))).card ≤ _
    rw [card_filter_equiv (rotate.trans rotate)]
    exact opposite_collision_card_le (fun c a b => R a b c)
      (fun _ _ _ _ h h' => inj₀ h h') (fun _ _ _ _ h h' => inj₁ h h') hc ha hb
  have hs : univ.filter (completionCollision R) ⊆
      univ.filter (oppositeCollision R) ∪
        (univ.filter (fun b => oppositeCollision (fun b c a => R a b c) (rotate b)) ∪
          univ.filter (fun b => oppositeCollision (fun c a b => R a b c) (rotate (rotate b)))) := by
    intro b hb
    rcases (mem_filter.mp hb).2 with h | h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩))
  apply (card_le_card hs).trans
  exact (card_union_le _ _).trans
    ((Nat.add_le_add h0 ((card_union_le _ _).trans (Nat.add_le_add h1 h2))).trans
      (by omega))

theorem completion_collision_subfamily_card_le (C : Finset (Box α β γ))
    (R : α → β → γ → Prop)
    (inj₀ : ∀ ⦃a b c a'⦄, R a b c → R a' b c → a = a')
    (inj₁ : ∀ ⦃a b c b'⦄, R a b c → R a b' c → b = b')
    (inj₂ : ∀ ⦃a b c c'⦄, R a b c → R a b c' → c = c')
    {n : ℕ} (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n)
    (hc : Fintype.card γ ≤ n) :
    (C.filter (completionCollision R)).card ≤ 6*n^5 := by
  apply (card_le_card (filter_subset_filter _ (subset_univ C))).trans
  exact completion_collision_card_le R inj₀ inj₁ inj₂ ha hb hc

end Erdos101BoxCompletionCollisions

namespace Erdos101BoxProper

open Finset Erdos101BoxNondegeneracy Erdos101BoxCompletionCollisions
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

theorem card_distinct_noncollision_lower_bound (C : Finset (Box α β γ))
    (R : α → β → γ → Prop)
    (inj₀ : ∀ ⦃a b c a'⦄, R a b c → R a' b c → a = a')
    (inj₁ : ∀ ⦃a b c b'⦄, R a b c → R a b' c → b = b')
    (inj₂ : ∀ ⦃a b c c'⦄, R a b c → R a b c' → c = c')
    {n : ℕ} (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n)
    (hc : Fintype.card γ ≤ n) :
    C.card - 9*n^5 ≤ (C.filter (fun b =>
      (b.1.1 ≠ b.1.2 ∧ b.2.1.1 ≠ b.2.1.2 ∧ b.2.2.1 ≠ b.2.2.2) ∧
        ¬ completionCollision R b)).card := by
  let D := C.filter (fun b =>
    b.1.1 ≠ b.1.2 ∧ b.2.1.1 ≠ b.2.1.2 ∧ b.2.2.1 ≠ b.2.2.2)
  have hD : C.card ≤ D.card + 3*n^5 := card_le_distinct_add C ha hb hc
  have hbad := completion_collision_subfamily_card_le D R inj₀ inj₁ inj₂ ha hb hc
  have hpart := card_filter_add_card_filter_not (s := D) (completionCollision R)
  have he : D.filter (fun b => ¬ completionCollision R b) = C.filter (fun b =>
      (b.1.1 ≠ b.1.2 ∧ b.2.1.1 ≠ b.2.1.2 ∧ b.2.2.1 ≠ b.2.2.2) ∧
        ¬ completionCollision R b) := by
    ext b
    simp [D, and_assoc]
  rw [he] at hpart
  omega


omit [Fintype α] [Fintype β] [Fintype γ] in
/-- In a two-by-two rectangle, the same-row and same-column equalities are
excluded by the partial Latin conditions, and the other two by hypothesis. -/
theorem four_completions_card (R : α → β → γ → Prop)
    (inj₀ : ∀ ⦃a b c a'⦄, R a b c → R a' b c → a = a')
    (inj₁ : ∀ ⦃a b c b'⦄, R a b c → R a b' c → b = b')
    {a0 a1 : α} {b0 b1 : β} {c00 c01 c10 c11 : γ}
    (ha : a0 ≠ a1) (hb : b0 ≠ b1)
    (h00 : R a0 b0 c00) (h01 : R a0 b1 c01)
    (h10 : R a1 b0 c10) (h11 : R a1 b1 c11)
    (hdiag : ¬ ∃ c, R a0 b0 c ∧ R a1 b1 c)
    (hanti : ¬ ∃ c, R a1 b0 c ∧ R a0 b1 c) :
    ({c00,c01,c10,c11} : Finset γ).card = 4 := by
  have h01' : c00 ≠ c01 := by
    intro e
    exact hb (inj₁ h00 (by simpa only [← e] using h01))
  have h02' : c00 ≠ c10 := by
    intro e
    exact ha (inj₀ h00 (by simpa only [← e] using h10))
  have h03' : c00 ≠ c11 := by
    intro e
    exact hdiag ⟨c00,h00,by simpa only [← e] using h11⟩
  have h12' : c01 ≠ c10 := by
    intro e
    exact hanti ⟨c01,by simpa only [← e] using h10,h01⟩
  have h13' : c01 ≠ c11 := by
    intro e
    exact ha (inj₀ h01 (by simpa only [← e] using h11))
  have h23' : c10 ≠ c11 := by
    intro e
    exact hb (inj₁ h10 (by simpa only [← e] using h11))
  simp [h01',h02',h03',h12',h13',h23']

omit [Fintype α] [Fintype β] [Fintype γ] in
/-- Collision exclusion is preserved by cyclic permutation of the colors. -/
theorem not_completionCollision_rotate (R : α → β → γ → Prop)
    (b : Box α β γ) (h : ¬ completionCollision R b) :
    ¬ completionCollision (fun b c a => R a b c) (rotate b) := by
  intro h'
  rcases h' with h' | h' | h'
  · exact h (Or.inr (Or.inl h'))
  · exact h (Or.inr (Or.inr h'))
  · exact h (Or.inl h')

omit [Fintype α] [Fintype β] [Fintype γ] in
/-- The first color-pair array of a proper box has four distinct completions.
Cyclic permutations give the other two color-pair arrays. -/
theorem box_four_completions_card (R : α → β → γ → Prop)
    (inj₀ : ∀ ⦃a b c a'⦄, R a b c → R a' b c → a = a')
    (inj₁ : ∀ ⦃a b c b'⦄, R a b c → R a b' c → b = b')
    (b : Box α β γ) (ha : b.1.1 ≠ b.1.2) (hb : b.2.1.1 ≠ b.2.1.2)
    (hgood : ¬ completionCollision R b)
    {c00 c01 c10 c11 : γ}
    (h00 : R b.1.1 b.2.1.1 c00) (h01 : R b.1.1 b.2.1.2 c01)
    (h10 : R b.1.2 b.2.1.1 c10) (h11 : R b.1.2 b.2.1.2 c11) :
    ({c00,c01,c10,c11} : Finset γ).card = 4 := by
  apply four_completions_card R inj₀ inj₁ ha hb h00 h01 h10 h11
  · intro h
    exact hgood (Or.inl (Or.inl h))
  · intro h
    exact hgood (Or.inl (Or.inr h))

end Erdos101BoxProper

namespace Erdos101BoxEighteen

open Finset EuclideanGeometry SimpleGraph Erdos101BoxNondegeneracy
open Erdos101BoxCompletionCollisions Erdos101BoxProper Erdos101BoxAmplification
open Erdos101RichShadows Erdos101DenseCenters Erdos101BoxGeometry
open scoped Classical
local notation "P" => EuclideanSpace ℝ (Fin 2)

private theorem side_completions {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (R : α → β → γ → Prop)
    (inj₀ : ∀ ⦃a b c a'⦄, R a b c → R a' b c → a = a')
    (inj₁ : ∀ ⦃a b c b'⦄, R a b c → R a b' c → b = b')
    (q : Box α β γ) (ha : q.1.1 ≠ q.1.2) (hb : q.2.1.1 ≠ q.2.1.2)
    (hgood : ¬ completionCollision R q)
    (hp : ∀ a ∈ ({q.1.1,q.1.2} : Finset α),
      ∀ b ∈ ({q.2.1.1,q.2.1.2} : Finset β), ∃ c, R a b c)
    (hn : ∀ a ∈ ({q.1.1,q.1.2} : Finset α),
      ∀ b ∈ ({q.2.1.1,q.2.1.2} : Finset β),
      ∀ c ∈ ({q.2.2.1,q.2.2.2} : Finset γ), ¬ R a b c) :
    ∃ E : Finset γ, E.card = 4 ∧ Disjoint {q.2.2.1,q.2.2.2} E ∧
      (∀ a ∈ ({q.1.1,q.1.2} : Finset α),
        ∀ b ∈ ({q.2.1.1,q.2.1.2} : Finset β), ∃ c ∈ E, R a b c) ∧
      (∀ c ∈ E, ∃ a ∈ ({q.1.1,q.1.2} : Finset α),
        ∃ b ∈ ({q.2.1.1,q.2.1.2} : Finset β), R a b c) := by
  obtain ⟨c00,h00⟩ := hp q.1.1 (by simp) q.2.1.1 (by simp)
  obtain ⟨c01,h01⟩ := hp q.1.1 (by simp) q.2.1.2 (by simp)
  obtain ⟨c10,h10⟩ := hp q.1.2 (by simp) q.2.1.1 (by simp)
  obtain ⟨c11,h11⟩ := hp q.1.2 (by simp) q.2.1.2 (by simp)
  have hcard : ({c00,c01,c10,c11} : Finset γ).card = 4 := by
    convert! box_four_completions_card R inj₀ inj₁ q ha hb hgood h00 h01 h10 h11 using 1
    congr 1
    ext c
    simp
  refine ⟨{c00,c01,c10,c11},hcard,?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro c hc he
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact hn _ (by simp) _ (by simp) _ hc h00
    · exact hn _ (by simp) _ (by simp) _ hc h01
    · exact hn _ (by simp) _ (by simp) _ hc h10
    · exact hn _ (by simp) _ (by simp) _ hc h11
  · intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ⟨c00,by simp,h00⟩
    · exact ⟨c01,by simp,h01⟩
    · exact ⟨c10,by simp,h10⟩
    · exact ⟨c11,by simp,h11⟩
  · intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨q.1.1,by simp,q.2.1.1,by simp,h00⟩
    · exact ⟨q.1.1,by simp,q.2.1.2,by simp,h01⟩
    · exact ⟨q.1.2,by simp,q.2.1.1,by simp,h10⟩
    · exact ⟨q.1.2,by simp,q.2.1.2,by simp,h11⟩

noncomputable def outer {W : Finset P} (s : W × W) (E : Finset W) : Finset P :=
  ({s.1,s.2} ∪ E).image (fun x : W => x.val)

theorem outer_subset {W : Finset P} (s : W × W) (E : Finset W) : outer s E ⊆ W := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hx
  exact y.property

theorem outer_card {W : Finset P} (s : W × W) (E : Finset W)
    (hs : s.1 ≠ s.2) (hE : E.card = 4) (hd : Disjoint {s.1,s.2} E) :
    (outer s E).card = 6 := by
  rw [outer, card_image_of_injective _ Subtype.val_injective,
    card_union_of_disjoint hd, hE]
  simp [hs]

def EighteenBox (A B C : Finset P) (T : Finset (P × P × P))
    (q : Box A B C) : Prop :=
  GoodCenters A B C (centers q.1) (centers q.2.1) (centers q.2.2) ∧
  ∃ (E1 : Finset A) (E2 : Finset B) (E3 : Finset C),
    E1.card = 4 ∧ E2.card = 4 ∧ E3.card = 4 ∧
    Disjoint {q.1.1,q.1.2} E1 ∧ Disjoint {q.2.1.1,q.2.1.2} E2 ∧
      Disjoint {q.2.2.1,q.2.2.2} E3 ∧
    (outer q.1 E1 ∪ outer q.2.1 E2 ∪ outer q.2.2 E3).card = 18 ∧
    (∀ a ∈ ({q.1.1,q.1.2} : Finset A), ∀ b ∈ ({q.2.1.1,q.2.1.2} : Finset B),
      ∃ c ∈ E3, ((a:P),(b:P),(c:P)) ∈ T) ∧
    (∀ b ∈ ({q.2.1.1,q.2.1.2} : Finset B), ∀ c ∈ ({q.2.2.1,q.2.2.2} : Finset C),
      ∃ a ∈ E1, ((a:P),(b:P),(c:P)) ∈ T) ∧
    (∀ c ∈ ({q.2.2.1,q.2.2.2} : Finset C), ∀ a ∈ ({q.1.1,q.1.2} : Finset A),
      ∃ b ∈ E2, ((a:P),(b:P),(c:P)) ∈ T) ∧
    (∀ c ∈ E3, ∃ a ∈ ({q.1.1,q.1.2} : Finset A),
      ∃ b ∈ ({q.2.1.1,q.2.1.2} : Finset B), ((a:P),(b:P),(c:P)) ∈ T) ∧
    (∀ a ∈ E1, ∃ b ∈ ({q.2.1.1,q.2.1.2} : Finset B),
      ∃ c ∈ ({q.2.2.1,q.2.2.2} : Finset C), ((a:P),(b:P),(c:P)) ∈ T) ∧
    (∀ b ∈ E2, ∃ c ∈ ({q.2.2.1,q.2.2.2} : Finset C),
      ∃ a ∈ ({q.1.1,q.1.2} : Finset A), ((a:P),(b:P),(c:P)) ∈ T)

private theorem typed_unique {A B C : Finset P} {T : Finset (P × P × P)}
    (h13 : Disjoint A C) (h23 : Disjoint B C)
    (hT : ∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1])
    (hinj : (T : Set (P × P × P)).InjOn (fun e => line[ℝ,e.1,e.2.1])) :
    (∀ ⦃a b c a'⦄, (a,b,c) ∈ typed A B C T → (a',b,c) ∈ typed A B C T → a=a') ∧
    (∀ ⦃a b c b'⦄, (a,b,c) ∈ typed A B C T → (a,b',c) ∈ typed A B C T → b=b') ∧
    (∀ ⦃a b c c'⦄, (a,b,c) ∈ typed A B C T → (a,b,c') ∈ typed A B C T → c=c') := by
  obtain ⟨p12,p13,p23⟩ := Erdos101ShadowGeometry.pair_projections_injective h13 h23 hT hinj
  refine ⟨?_,?_,?_⟩
  · intro a b c a' ha ha'
    exact Subtype.ext (congrArg Prod.fst (p23 (mem_typed.mp ha) (mem_typed.mp ha') rfl))
  · intro a b c b' hb hb'
    exact Subtype.ext (congrArg (fun e : P × P × P => e.2.1)
      (p13 (mem_typed.mp hb) (mem_typed.mp hb') rfl))
  · intro a b c c' hc hc'
    exact Subtype.ext (congrArg (fun e : P × P × P => e.2.2)
      (p12 (mem_typed.mp hc) (mem_typed.mp hc') rfl))

theorem eighteen_of_proper {A B C : Finset P} {T : Finset (P × P × P)}
    (h12 : Disjoint A B) (h13 : Disjoint A C) (h23 : Disjoint B C)
    (hT : ∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1])
    (hinj : (T : Set (P × P × P)).InjOn (fun e => line[ℝ,e.1,e.2.1]))
    (q : Box A B C) (hq : q ∈ boxes (genuine A B C T))
    (h : q.1.1 ≠ q.1.2 ∧ q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2)
    (hgood : ¬ completionCollision (fun a b c => (a,b,c) ∈ typed A B C T) q) :
    EighteenBox A B C T q := by
  have hcenters := (mem_filter.mp (good_of_proper h12 h13 h23 hT hinj q hq h)).2
  obtain ⟨inj₀,inj₁,inj₂⟩ := typed_unique h13 h23 hT hinj
  let R := fun (a : A) (b : B) (c : C) => (a,b,c) ∈ typed A B C T
  have hall : ∀ a ∈ ({q.1.1,q.1.2} : Finset A),
      ∀ b ∈ ({q.2.1.1,q.2.1.2} : Finset B),
      ∀ c ∈ ({q.2.2.1,q.2.2.2} : Finset C), (a,b,c) ∈ genuine A B C T := by
    obtain ⟨⟨h000,h100⟩,⟨h010,h110⟩,⟨h001,h101⟩,h011,h111⟩ := mem_boxes.mp hq
    intro a ha b hb c hc
    simp only [mem_insert, mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      first | exact h000 | exact h001 | exact h010 | exact h011 |
        exact h100 | exact h101 | exact h110 | exact h111
  have hn : ∀ a ∈ ({q.1.1,q.1.2} : Finset A),
      ∀ b ∈ ({q.2.1.1,q.2.1.2} : Finset B),
      ∀ c ∈ ({q.2.2.1,q.2.2.2} : Finset C), ¬ R a b c := by
    intro a ha b hb c hc
    exact (mem_sdiff.mp (hall a ha b hb c hc)).2
  have hp3 : ∀ a ∈ ({q.1.1,q.1.2} : Finset A),
      ∀ b ∈ ({q.2.1.1,q.2.1.2} : Finset B), ∃ c, R a b c := by
    intro a ha b hb
    exact (Erdos101TriangleAmplification.mem_completedTriples.mp
      (mem_sdiff.mp (hall a ha b hb q.2.2.1 (by simp))).1).1
  obtain ⟨E3,hE3,dE3,hcov3,hrev3⟩ := side_completions R inj₀ inj₁ q h.1 h.2.1 hgood hp3 hn
  have rotgood := not_completionCollision_rotate R q hgood
  have hp1 : ∀ b ∈ ({q.2.1.1,q.2.1.2} : Finset B),
      ∀ c ∈ ({q.2.2.1,q.2.2.2} : Finset C), ∃ a, R a b c := by
    intro b hb c hc
    exact (Erdos101TriangleAmplification.mem_completedTriples.mp
      (mem_sdiff.mp (hall q.1.1 (by simp) b hb c hc)).1).2.2
  obtain ⟨E1,hE1,dE1,hcov1,hrev1⟩ := side_completions (fun b c a => R a b c)
    (fun _ _ _ _ h h' => inj₁ h h') (fun _ _ _ _ h h' => inj₂ h h')
    (rotate q) h.2.1 h.2.2 rotgood hp1 (fun b hb c hc a ha => hn a ha b hb c hc)
  have rotgood2 := not_completionCollision_rotate (fun b c a => R a b c) (rotate q) rotgood
  have hp2 : ∀ c ∈ ({q.2.2.1,q.2.2.2} : Finset C),
      ∀ a ∈ ({q.1.1,q.1.2} : Finset A), ∃ b, R a b c := by
    intro c hc a ha
    exact (Erdos101TriangleAmplification.mem_completedTriples.mp
      (mem_sdiff.mp (hall a ha q.2.1.1 (by simp) c hc)).1).2.1
  obtain ⟨E2,hE2,dE2,hcov2,hrev2⟩ := side_completions (fun c a b => R a b c)
    (fun _ _ _ _ h h' => inj₂ h h') (fun _ _ _ _ h h' => inj₀ h h')
    (rotate (rotate q)) h.2.2 h.1 rotgood2 hp2 (fun c hc a ha b hb => hn a ha b hb c hc)
  refine ⟨hcenters,E1,E2,E3,hE1,hE2,hE3,dE1,dE2,dE3,?_,?_,?_,?_,?_,?_,?_⟩
  · have d12 := disjoint_of_subset_left (outer_subset q.1 E1)
      (disjoint_of_subset_right (outer_subset q.2.1 E2) h12)
    have d13 := disjoint_of_subset_left (outer_subset q.1 E1)
      (disjoint_of_subset_right (outer_subset q.2.2 E3) h13)
    have d23 := disjoint_of_subset_left (outer_subset q.2.1 E2)
      (disjoint_of_subset_right (outer_subset q.2.2 E3) h23)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d13,d23⟩),
      card_union_of_disjoint d12, outer_card q.1 E1 h.1 hE1 dE1,
      outer_card q.2.1 E2 h.2.1 hE2 dE2, outer_card q.2.2 E3 h.2.2 hE3 dE3]
  · intro a ha b hb
    obtain ⟨c,hc,ht⟩ := hcov3 a ha b hb
    exact ⟨c,hc,mem_typed.mp ht⟩
  · intro b hb c hc
    obtain ⟨a,ha,ht⟩ := hcov1 b hb c hc
    exact ⟨a,ha,mem_typed.mp ht⟩
  · intro c hc a ha
    obtain ⟨b,hb,ht⟩ := hcov2 c hc a ha
    exact ⟨b,hb,mem_typed.mp ht⟩
  · intro c hc
    obtain ⟨a,ha,b,hb,ht⟩ := hrev3 c hc
    exact ⟨a,ha,b,hb,mem_typed.mp ht⟩
  · intro a ha
    obtain ⟨b,hb,c,hc,ht⟩ := hrev1 a ha
    exact ⟨b,hb,c,hc,mem_typed.mp ht⟩
  · intro b hb
    obtain ⟨c,hc,a,ha,ht⟩ := hrev2 b hb
    exact ⟨c,hc,a,ha,mem_typed.mp ht⟩

noncomputable def eighteenBoxes (A B C : Finset P) (T : Finset (P × P × P)) :
    Finset (Box A B C) := univ.filter (EighteenBox A B C T)

set_option maxHeartbeats 900000 in
/-- Dense line-injective rainbow triples force positively many ordered boxes
with eighteen distinct actual points and twelve distinct cross-color lines. -/
theorem abundant_eighteen_boxes (η : ℝ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ A B C : Finset P,
    Disjoint A B → Disjoint A C → Disjoint B C → N ≤ (A ∪ B ∪ C).card →
    ∀ T : Finset (P × P × P), η * ((A ∪ B ∪ C).card : ℝ)^2 ≤ T.card →
    (∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C ∧ e.2.2 ∈ line[ℝ,e.1,e.2.1]) →
    (T : Set (P × P × P)).InjOn (fun e => line[ℝ,e.1,e.2.1]) →
    κ * ((A ∪ B ∪ C).card : ℝ)^6 ≤ (eighteenBoxes A B C T).card := by
  classical
  let δ := triangleRemovalBound η
  have hp : 0 < δ := triangleRemovalBound_pos hη
  let β := (δ/2)^8
  have hb : 0 < β := by dsimp [β]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (max (2/δ) (18/β))
  refine ⟨β/2,by positivity,N,?_⟩
  intro A B C d12 d13 d23 hn T hd hT hi
  let n := (A ∪ B ∪ C).card
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hl₁ := (div_le_iff₀ hp).mp ((le_max_left _ _).trans (hN.trans hn'))
  have hl₂ := (div_le_iff₀ hb).mp ((le_max_right _ _).trans (hN.trans hn'))
  have hsum : n = A.card+B.card+C.card := by
    dsimp [n]
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d13,d23⟩), card_union_of_disjoint d12]
  have ha' : Fintype.card A ≤ n := by rw [Fintype.card_coe]; omega
  have hb' : Fintype.card B ≤ n := by rw [Fintype.card_coe]; omega
  have hc' : Fintype.card C ≤ n := by rw [Fintype.card_coe]; omega
  let R := genuine A B C T
  let R0 := fun (a : A) (b : B) (c : C) => (a,b,c) ∈ typed A B C T
  obtain ⟨inj₀,inj₁,inj₂⟩ := typed_unique d13 d23 hT hi
  have hR : δ/2*(n:ℝ)^3 ≤ R.card :=
    abundant_genuine d12 d13 d23 hT hi hd (by change 2 ≤ δ*n; linarith)
  have hboxes : β*(n:ℝ)^6 ≤ (boxes R).card :=
    box_density_lower_bound R (by positivity) ha' hb' hc' hR
  have hrem := card_distinct_noncollision_lower_bound
    (boxes R) R0 inj₀ inj₁ inj₂ ha' hb' hc'
  have hsub : ((boxes R).filter (fun q =>
      (q.1.1 ≠ q.1.2 ∧ q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2) ∧
        ¬ completionCollision R0 q)) ⊆ eighteenBoxes A B C T := by
    intro q hq
    obtain ⟨hq,hprop,hcoll⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _,eighteen_of_proper d12 d13 d23 hT hi q hq hprop hcoll⟩
  have hproper := card_le_card hsub
  have hrem' : (boxes R).card - 9*n^5 ≤ ((boxes R).filter (fun q =>
      (q.1.1 ≠ q.1.2 ∧ q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2) ∧
        ¬ completionCollision R0 q)).card := by
    convert! hrem using 1
    congr 1
    ext q
    simp
  have hcard : (boxes R).card ≤ (eighteenBoxes A B C T).card + 9*n^5 := by omega
  have hreal : ((boxes R).card : ℝ) ≤ (eighteenBoxes A B C T).card + 9*(n:ℝ)^5 :=
    by exact_mod_cast hcard
  have hscale := mul_le_mul_of_nonneg_right hl₂ (show (0:ℝ) ≤ (n:ℝ)^5 by positivity)
  change β/2*(n:ℝ)^6 ≤ _
  nlinarith only [hboxes,hreal,hscale]

end Erdos101BoxEighteen
