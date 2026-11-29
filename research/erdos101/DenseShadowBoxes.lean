import Mathlib

/-!
# Six centers and twelve lines from dense rainbow collinear triples

For each positive η, a line-distinct family of at least η n² rainbow triples
forces at least κ n⁶ ordered choices of two centers in each of the three
colors, for sufficiently large n. The twelve cross-color lines are distinct,
and each carries a point of the missing color outside the six centers.
The choices along each color are ordered. The external points may coincide.
See `Erdos101DenseCenters.density_of_six_centers` for the full statement.

The first step is the classical triangle-removal argument of Ruzsa and
Szemerédi, as used for collinear triples by J. Solymosi, arXiv:2206.00889,
§2.1. The graph counting uses Mathlib's tripartite construction and triangle
removal lemma. Three applications of finite Cauchy–Schwarz count the eight
corner triples simultaneously. Removing choices with repeated coordinates
costs at most 3 n⁵.

This proves the counting component of the Erdős 101 reduction of #60367.H2.
Producing one bounded-degree curve through a positive proportion of the
ambient points remains open in this argument.
-/

namespace Erdos101TriangleAmplification

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- Complete the three pair shadows of a finite triple system. -/
noncomputable def completedTriples (T : Finset (α × β × γ)) : Finset (α × β × γ) :=
  by classical
     exact univ.filter (fun e => (∃ c, (e.1, e.2.1, c) ∈ T) ∧
       (∃ b, (e.1, b, e.2.2) ∈ T) ∧ (∃ a, (a, e.2.1, e.2.2) ∈ T))

theorem mem_completedTriples {T : Finset (α × β × γ)} {a : α} {b : β} {c : γ} :
    (a, b, c) ∈ completedTriples T ↔
      (∃ c', (a, b, c') ∈ T) ∧ (∃ b', (a, b', c) ∈ T) ∧
        (∃ a', (a', b, c) ∈ T) := by
  classical
  simp [completedTriples]

theorem subset_completedTriples (T : Finset (α × β × γ)) : T ⊆ completedTriples T := by
  rintro ⟨a,b,c⟩ h
  exact mem_completedTriples.mpr ⟨⟨c,h⟩,⟨b,h⟩,⟨a,h⟩⟩

/-- One shadow-completed triple corresponds to one unordered graph triangle. -/
theorem cliqueFinset_eq_completed (T : Finset (α × β × γ)) :
    (graph T).cliqueFinset 3 = (completedTriples T).map toTriangle := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ :=
      SimpleGraph.is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    obtain ⟨a,b,c,he,hab,hac,hbc⟩ := graph_triple hxy hxz hyz
    apply mem_map.mpr
    refine ⟨(a,b,c), ?_, he⟩
    exact mem_completedTriples.mpr
      ⟨Graph.in₀₁_iff.mp hab, Graph.in₀₂_iff.mp hac, Graph.in₁₂_iff.mp hbc⟩
  · rintro hs
    obtain ⟨⟨a,b,c⟩,he,rfl⟩ := mem_map.mp hs
    obtain ⟨hab,hac,hbc⟩ := mem_completedTriples.mp he
    apply mem_cliqueFinset_iff.mpr
    simpa only [toTriangle_apply, is3Clique_triple_iff,
      Graph.in₀₁_iff, Graph.in₀₂_iff, Graph.in₁₂_iff] using And.intro hab (And.intro hac hbc)

theorem completed_card_eq_triangle_card (T : Finset (α × β × γ)) :
    (completedTriples T).card = ((graph T).cliqueFinset 3).card := by
  classical
  rw [cliqueFinset_eq_completed, card_map]

/-- A dense triple system with unique pair projections has cubically many
completed shadow triples. The vertex count is the sum of the three type sizes. -/
theorem completed_card_lower_bound (T : Finset (α × β × γ)) {η : ℝ}
    (inj₀ : ∀ ⦃a b c a'⦄, (a,b,c) ∈ T → (a',b,c) ∈ T → a=a')
    (inj₁ : ∀ ⦃a b c b'⦄, (a,b,c) ∈ T → (a,b',c) ∈ T → b=b')
    (inj₂ : ∀ ⦃a b c c'⦄, (a,b,c) ∈ T → (a,b,c') ∈ T → c=c')
    (hdense : η * ((Fintype.card α + Fintype.card β + Fintype.card γ : ℕ) : ℝ)^2 ≤ T.card) :
    triangleRemovalBound η *
      ((Fintype.card α + Fintype.card β + Fintype.card γ : ℕ) : ℝ)^3 ≤
        (completedTriples T).card := by
  classical
  let : ExplicitDisjoint T := ⟨inj₀,inj₁,inj₂⟩
  have hfar : (graph T).FarFromTriangleFree η :=
    TripartiteFromTriangles.farFromTriangleFree T (by exact_mod_cast hdense)
  have h := hfar.le_card_cliqueFinset
  rw [← completed_card_eq_triangle_card] at h
  simpa only [Fintype.card_sum, Nat.cast_add, add_assoc] using h

end Erdos101TriangleAmplification

namespace Erdos101TriangleScale

/-- Removing at most `n^2` original triangles loses at most half the supplied
cubic triangle lower bound when `2 ≤ δ*n`. -/
theorem remainder_lower {δ : ℝ} {n total old fresh : ℕ}
    (hlarge : 2 ≤ δ * n) (htotal : δ * (n : ℝ) ^ 3 ≤ total)
    (hold : old ≤ n ^ 2) (hcover : total ≤ old + fresh) :
    δ / 2 * (n : ℝ) ^ 3 ≤ fresh := by
  have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hscale := mul_le_mul_of_nonneg_right hlarge hsq
  have hold' : (old : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hold
  have hcover' : (total : ℝ) ≤ (old : ℝ) + fresh := by exact_mod_cast hcover
  nlinarith

/-- The same transfer under the more conventional threshold `n ≥ 2/δ`. -/
theorem remainder_lower_of_div {δ : ℝ} {n total old fresh : ℕ}
    (hδ : 0 < δ) (hlarge : 2 / δ ≤ (n : ℝ))
    (htotal : δ * (n : ℝ) ^ 3 ≤ total) (hold : old ≤ n ^ 2)
    (hcover : total ≤ old + fresh) : δ / 2 * (n : ℝ) ^ 3 ≤ fresh := by
  apply remainder_lower (δ := δ) (n := n) _ htotal hold hcover
  nlinarith [(div_le_iff₀ hδ).mp hlarge]

/-- For a selected triangle family, removing any forbidden/original subfamily
of size at most `n^2` preserves the cubic lower bound. -/
theorem sdiff_lower {α : Type*} [DecidableEq α] (triangles original : Finset α)
    {δ : ℝ} {n : ℕ} (hlarge : 2 ≤ δ * n)
    (htotal : δ * (n : ℝ) ^ 3 ≤ triangles.card)
    (hold : original.card ≤ n ^ 2) :
    δ / 2 * (n : ℝ) ^ 3 ≤ (triangles \ original).card := by
  apply remainder_lower hlarge htotal hold
  have h := Finset.card_sdiff_add_card_inter triangles original
  have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := triangles)
    (s₂ := original))
  omega

/-- A real-valued average for fibers, with an explicit upper bound on the
number of labels. No configuration interpretation of the map is assumed. -/
theorem exists_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (configurations : Finset α) (labels : Finset β) (f : α → β)
    (hmaps : ∀ x ∈ configurations, f x ∈ labels) (hne : labels.Nonempty)
    {μ : ℝ} {N : ℕ} (hμ : 0 ≤ μ) (hlabels : labels.card ≤ N)
    (htotal : (N : ℝ) * μ ≤ configurations.card) :
    ∃ y ∈ labels, μ ≤ (configurations.filter (fun x => f x = y)).card := by
  apply Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne
  simpa only [nsmul_eq_mul] using
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hlabels) hμ).trans htotal

/-- Assigning each surviving configuration to one of at most `n` vertices
gives a vertex with at least `δ*n^2/2` assigned completions. -/
theorem exists_vertex_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (configurations : Finset α) (vertices : Finset β) (f : α → β)
    (hmaps : ∀ x ∈ configurations, f x ∈ vertices) (hne : vertices.Nonempty)
    {δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ) (hvertices : vertices.card ≤ n)
    (htotal : δ / 2 * (n : ℝ) ^ 3 ≤ configurations.card) :
    ∃ y ∈ vertices, δ / 2 * (n : ℝ) ^ 2 ≤
      (configurations.filter (fun x => f x = y)).card := by
  apply exists_fiber configurations vertices f hmaps hne
    (mul_nonneg (by positivity) (sq_nonneg _)) hvertices
  nlinarith

/-- Assigning each surviving configuration to one of at most `n^2` pairs
gives a pair with at least `δ*n/2` assigned completions. -/
theorem exists_pair_fiber {α β : Type*} [DecidableEq α] [DecidableEq β]
    (configurations : Finset α) (pairs : Finset β) (f : α → β)
    (hmaps : ∀ x ∈ configurations, f x ∈ pairs) (hne : pairs.Nonempty)
    {δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ) (hpairs : pairs.card ≤ n ^ 2)
    (htotal : δ / 2 * (n : ℝ) ^ 3 ≤ configurations.card) :
    ∃ y ∈ pairs, δ / 2 * (n : ℝ) ≤
      (configurations.filter (fun x => f x = y)).card := by
  apply exists_fiber configurations pairs f hmaps hne
    (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hpairs
  push_cast
  nlinarith

end Erdos101TriangleScale

namespace Erdos101ShadowGeometry

open EuclideanGeometry
open scoped Classical
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

variable {W1 W2 W3 : Finset ℝ²} {T : Finset (ℝ² × ℝ² × ℝ²)}

private lemma colors_ne {A B : Finset ℝ²} (h : Disjoint A B)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ B) : a ≠ b := by
  intro e
  exact Finset.disjoint_left.mp h ha (e ▸ hb)

theorem pair_projections_injective
    (h13 : Disjoint W1 W3) (h23 : Disjoint W2 W3)
    (hT : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1])) :
    (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.1)) ∧
    (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.2)) ∧
    (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.2.1, e.2.2)) := by
  have eq13 (e) (he : e ∈ T) : line[ℝ, e.1, e.2.2] = line[ℝ, e.1, e.2.1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _)
      (hT e he).2.2.2 (colors_ne h13 (hT e he).1 (hT e he).2.2.1)
  have eq23 (e) (he : e ∈ T) : line[ℝ, e.2.1, e.2.2] = line[ℝ, e.1, e.2.1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _)
      (hT e he).2.2.2 (colors_ne h23 (hT e he).2.1 (hT e he).2.2.1)
  refine ⟨?_, ?_, ?_⟩
  · intro e he f hf hp
    exact hinj he hf (congrArg (fun q : ℝ² × ℝ² => line[ℝ, q.1, q.2]) hp)
  · intro e he f hf hp
    apply hinj he hf
    change line[ℝ, e.1, e.2.1] = line[ℝ, f.1, f.2.1]
    rw [← eq13 e he, ← eq13 f hf]
    exact congrArg (fun q : ℝ² × ℝ² => line[ℝ, q.1, q.2]) hp
  · intro e he f hf hp
    apply hinj he hf
    change line[ℝ, e.1, e.2.1] = line[ℝ, f.1, f.2.1]
    rw [← eq23 e he, ← eq23 f hf]
    exact congrArg (fun q : ℝ² × ℝ² => line[ℝ, q.1, q.2]) hp

/-- Two incident pair shadows already suffice for the collinear conclusion. -/
theorem mem_of_shadow_collinear
    (h13 : Disjoint W1 W3)
    (hT : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    {x y z : ℝ²}
    (hxy : ∃ z', (x, y, z') ∈ T) (hxz : ∃ y', (x, y', z) ∈ T)
    (hcol : z ∈ line[ℝ, x, y]) : (x, y, z) ∈ T := by
  obtain ⟨z', hz'⟩ := hxy
  obtain ⟨y', hy'⟩ := hxz
  have hxz' : x ≠ z := colors_ne h13 (hT _ hy').1 (hT _ hy').2.2.1
  have h1 : line[ℝ, x, z] = line[ℝ, x, y] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hcol hxz'
  have h2 : line[ℝ, x, z] = line[ℝ, x, y'] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _)
      (hT _ hy').2.2.2 hxz'
  have e := hinj hz' hy' (h1.symm.trans h2)
  have ez : z' = z := congrArg (fun q : ℝ² × ℝ² × ℝ² => q.2.2) e
  simpa only [ez] using hz'

theorem shadow_noncollinear_configuration
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3) (h23 : Disjoint W2 W3)
    (hT : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    {x y z : ℝ²}
    (hxy : ∃ z', (x, y, z') ∈ T) (hxz : ∃ y', (x, y', z) ∈ T)
    (hyz : ∃ x', (x', y, z) ∈ T) (hnot : z ∉ line[ℝ, x, y]) :
    ∃ x' y' z', (x, y, z') ∈ T ∧ (x, y', z) ∈ T ∧ (x', y, z) ∈ T ∧
      ({x, x'} ∪ {y, y'} ∪ {z, z'} : Finset ℝ²).card = 6 ∧
      line[ℝ, x, y] ≠ line[ℝ, x, y'] ∧
      line[ℝ, x, y] ≠ line[ℝ, x', y] ∧
      line[ℝ, x, y'] ≠ line[ℝ, x', y] := by
  obtain ⟨z', hz'⟩ := hxy
  obtain ⟨y', hy'⟩ := hxz
  obtain ⟨x', hx'⟩ := hyz
  have hxx : x ≠ x' := by
    intro e
    exact hnot (by simpa only [← e] using (hT _ hx').2.2.2)
  have hyy : y ≠ y' := by
    intro e
    exact hnot (by simpa only [← e] using (hT _ hy').2.2.2)
  have hzz : z ≠ z' := by
    intro e
    exact hnot (by simpa only [← e] using (hT _ hz').2.2.2)
  have sub1 : ({x, x'} : Finset ℝ²) ⊆ W1 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact (hT _ hz').1
    · exact (hT _ hx').1
  have sub2 : ({y, y'} : Finset ℝ²) ⊆ W2 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact (hT _ hz').2.1
    · exact (hT _ hy').2.1
  have sub3 : ({z, z'} : Finset ℝ²) ⊆ W3 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact (hT _ hy').2.2.1
    · exact (hT _ hz').2.2.1
  have d12 := Finset.disjoint_of_subset_left sub1 (Finset.disjoint_of_subset_right sub2 h12)
  have d13 := Finset.disjoint_of_subset_left sub1 (Finset.disjoint_of_subset_right sub3 h13)
  have d23 := Finset.disjoint_of_subset_left sub2 (Finset.disjoint_of_subset_right sub3 h23)
  refine ⟨x', y', z', hz', hy', hx', ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩),
      Finset.card_union_of_disjoint d12]
    simp [hxx, hyy, hzz]
  · intro e
    have he := hinj hz' hy' e
    exact hzz (congrArg (fun q : ℝ² × ℝ² × ℝ² => q.2.2) he).symm
  · intro e
    have he := hinj hz' hx' e
    exact hxx (congrArg (fun q : ℝ² × ℝ² × ℝ² => q.1) he)
  · intro e
    have he := hinj hy' hx' e
    exact hxx (congrArg (fun q : ℝ² × ℝ² × ℝ² => q.1) he)

end Erdos101ShadowGeometry

namespace Erdos101RichShadows

open Finset EuclideanGeometry SimpleGraph Erdos101TriangleAmplification
open scoped Classical
local notation "P" => EuclideanSpace ℝ (Fin 2)

def forget (A B C : Finset P) : (A × B × C) ↪ (P × P × P) where
  toFun t := (t.1.val, t.2.1.val, t.2.2.val)
  inj' := by
    rintro ⟨a,b,c⟩ ⟨a',b',c'⟩ h
    simpa only [Prod.mk.injEq, Subtype.val_inj] using h

noncomputable def typed (A B C : Finset P) (T : Finset (P × P × P)) : Finset (A × B × C) :=
  by classical exact univ.filter (fun t => forget A B C t ∈ T)

theorem mem_typed {A B C : Finset P} {T : Finset (P × P × P)} {e : A × B × C} :
    e ∈ typed A B C T ↔ forget A B C e ∈ T := by
  classical simp [typed]

theorem map_typed {A B C : Finset P} {T : Finset (P × P × P)}
    (hs : ∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C) :
    (typed A B C T).map (forget A B C) = T := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    exact mem_typed.mp hf
  · rcases e with ⟨a,b,c⟩
    intro he
    obtain ⟨ha,hb,hc⟩ := hs _ he
    let f : A × B × C := (⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩)
    exact mem_map.mpr ⟨f,mem_typed.mpr he,rfl⟩

noncomputable def genuine (A B C : Finset P) (T : Finset (P × P × P)) : Finset (A × B × C) :=
  by classical exact completedTriples (typed A B C T) \ typed A B C T

variable {A B C : Finset P} {T : Finset (P × P × P)}

theorem abundant_genuine {η : ℝ}
    (h12 : Disjoint A B) (h13 : Disjoint A C) (h23 : Disjoint B C)
    (hT : ∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (P × P × P)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    (hd : η * ((A ∪ B ∪ C).card : ℝ)^2 ≤ T.card)
    (hn : 2 ≤ triangleRemovalBound η * ((A ∪ B ∪ C).card : ℝ)) :
    triangleRemovalBound η / 2 * ((A ∪ B ∪ C).card : ℝ)^3 ≤ (genuine A B C T).card := by
  classical
  obtain ⟨p12,p13,p23⟩ := Erdos101ShadowGeometry.pair_projections_injective h13 h23 hT hinj
  have hc : (typed A B C T).card = T.card := by
    rw [← card_map (f := forget A B C), map_typed (fun e he =>
      ⟨(hT e he).1,(hT e he).2.1,(hT e he).2.2.1⟩)]
  have hn' : (A ∪ B ∪ C).card = Fintype.card A + Fintype.card B + Fintype.card C := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13,h23⟩), card_union_of_disjoint h12]
    simp
  have ht := completed_card_lower_bound (typed A B C T) (η := η)
    (fun ⦃_ _ _ _⦄ ha ha' => Subtype.ext (congrArg Prod.fst (p23 (mem_typed.mp ha) (mem_typed.mp ha') rfl)))
    (fun ⦃_ _ _ _⦄ hb hb' => Subtype.ext (congrArg (fun e : P × P × P => e.2.1)
      (p13 (mem_typed.mp hb) (mem_typed.mp hb') rfl)))
    (fun ⦃_ _ _ _⦄ hc hc' => Subtype.ext (congrArg (fun e : P × P × P => e.2.2)
      (p12 (mem_typed.mp hc) (mem_typed.mp hc') rfl)))
    (by rwa [← hn', hc])
  rw [← hn'] at ht
  apply Erdos101TriangleScale.sdiff_lower _ _ hn ht
  rw [hc, hn']
  have hp : T.card ≤ (A ×ˢ B).card :=
    card_le_card_of_injOn (fun e : P × P × P => (e.1, e.2.1))
      (fun e he => mem_product.mpr ⟨(hT e he).1,(hT e he).2.1⟩) p12
  rw [card_product] at hp
  simp only [Fintype.card_coe, sq]
  exact hp.trans (Nat.mul_le_mul (by omega) (by omega))

theorem genuine_witnesses {x : A} {y : B} {z : C} (hg : (x,y,z) ∈ genuine A B C T) :
    (∃ z' : P, (↑x,↑y,z') ∈ T) ∧ (∃ y' : P, (↑x,y',↑z) ∈ T) ∧
    (∃ x' : P, (x',↑y,↑z) ∈ T) ∧ ((↑x,↑y,↑z) : P × P × P) ∉ T := by
  classical
  obtain ⟨hc,ho⟩ := mem_sdiff.mp hg
  obtain ⟨⟨z',hz⟩,⟨y',hy⟩,⟨x',hx⟩⟩ := mem_completedTriples.mp hc
  exact ⟨⟨z',mem_typed.mp hz⟩,⟨y',mem_typed.mp hy⟩,⟨x',mem_typed.mp hx⟩,
    fun h => ho (mem_typed.mpr h)⟩

theorem genuine_geometry
    (h12 : Disjoint A B) (h13 : Disjoint A C) (h23 : Disjoint B C)
    (hT : ∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (P × P × P)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    {a : A} {b : B} {c : C} (hg : (a,b,c) ∈ genuine A B C T) :
    (c : P) ∉ line[ℝ, (a : P), (b : P)] ∧
    ∃ a' b' c' : P, ((a : P),(b : P),c') ∈ T ∧ ((a : P),b',(c : P)) ∈ T ∧
      (a',(b : P),(c : P)) ∈ T ∧
      ({(a : P),a'} ∪ {(b : P),b'} ∪ {(c : P),c'} : Finset P).card = 6 ∧
      line[ℝ,(a : P),(b : P)] ≠ line[ℝ,(a : P),b'] ∧
      line[ℝ,(a : P),(b : P)] ≠ line[ℝ,a',(b : P)] ∧
      line[ℝ,(a : P),b'] ≠ line[ℝ,a',(b : P)] := by
  obtain ⟨hxy,hxz,hyz,hnot⟩ := genuine_witnesses hg
  have h := fun hc => hnot (Erdos101ShadowGeometry.mem_of_shadow_collinear h13 hT hinj hxy hxz hc)
  exact ⟨h,Erdos101ShadowGeometry.shadow_noncollinear_configuration h12 h13 h23 hT hinj
    hxy hxz hyz h⟩

end Erdos101RichShadows

namespace Erdos101BoxAmplification

open Finset
open scoped BigOperators Classical

variable {I X : Type*} [Fintype I] [Fintype X]

theorem card_relation_eq_sum (P : I → X → Prop) :
    (univ.filter (fun ix : I × X => P ix.1 ix.2)).card =
      ∑ i : I, (univ.filter (P i)).card := by
  simp only [card_filter]
  rw [← univ_product_univ, sum_product]

theorem card_duplicate_eq_sum_sq (P : I → X → Prop) :
    (univ.filter (fun t : I × X × X => P t.1 t.2.1 ∧ P t.1 t.2.2)).card =
      ∑ i : I, (univ.filter (P i)).card ^ 2 := by
  simp only [card_filter]
  rw [← univ_product_univ, sum_product]
  apply sum_congr rfl
  intro i _
  rw [← univ_product_univ, sum_product, pow_two, sum_mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hx : P i x <;> by_cases hy : P i y <;> simp [hx, hy]

theorem card_relation_sq_le (P : I → X → Prop) :
    (univ.filter (fun ix : I × X => P ix.1 ix.2)).card ^ 2 ≤
      Fintype.card I *
        (univ.filter (fun t : I × X × X => P t.1 t.2.1 ∧ P t.1 t.2.2)).card := by
  rw [card_relation_eq_sum, card_duplicate_eq_sum_sq]
  simpa using
    (sq_sum_le_card_mul_sum_sq (s := (univ : Finset I))
      (f := fun i => (univ.filter (P i)).card))

end Erdos101BoxAmplification

namespace Erdos101BoxAmplification

open Finset
open scoped Classical

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

/-- All eight corners of a labelled box lie in the relation. -/
def IsBox (R : Finset (α × β × γ))
    (a : α × α) (b : β × β) (c : γ × γ) : Prop :=
  ((a.1,b.1,c.1) ∈ R ∧ (a.2,b.1,c.1) ∈ R) ∧
  ((a.1,b.2,c.1) ∈ R ∧ (a.2,b.2,c.1) ∈ R) ∧
  ((a.1,b.1,c.2) ∈ R ∧ (a.2,b.1,c.2) ∈ R) ∧
  ((a.1,b.2,c.2) ∈ R ∧ (a.2,b.2,c.2) ∈ R)

noncomputable def boxes (R : Finset (α × β × γ)) :
    Finset ((α × α) × (β × β) × (γ × γ)) :=
  univ.filter (fun t => IsBox R t.1 t.2.1 t.2.2)

theorem mem_boxes {R : Finset (α × β × γ)} {a : α × α} {b : β × β} {c : γ × γ} :
    (a,b,c) ∈ boxes R ↔ IsBox R a b c := by simp [boxes]

private theorem filter_card_equiv {U V : Type*} [Fintype U] [Fintype V]
    (e : U ≃ V) (P : U → Prop) (Q : V → Prop) (h : ∀ x, P x ↔ Q (e x)) :
    (univ.filter P).card = (univ.filter Q).card := by
  apply card_bij (fun x _ => e x)
  · intro x hx
    simpa only [mem_filter, mem_univ, true_and] using
      (h x).mp (by simpa only [mem_filter, mem_univ, true_and] using hx)
  · intro x _ y _ he
    exact e.injective he
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact (h (e.symm y)).mpr (by simpa using hy)

/-- The box count has the sharp homogeneous Cauchy--Schwarz lower bound. -/
theorem box_card_bound (R : Finset (α × β × γ)) :
    R.card ^ 8 ≤ (Fintype.card α * Fintype.card β * Fintype.card γ) ^ 6 *
      (boxes R).card := by
  classical
  let P0 : (β × γ) → α → Prop := fun i a => (a,i.1,i.2) ∈ R
  let P1 : ((α × α) × γ) → β → Prop := fun i b =>
    (i.1.1,b,i.2) ∈ R ∧ (i.1.2,b,i.2) ∈ R
  let P2 : ((α × α) × (β × β)) → γ → Prop := fun i c =>
    ((i.1.1,i.2.1,c) ∈ R ∧ (i.1.2,i.2.1,c) ∈ R) ∧
    ((i.1.1,i.2.2,c) ∈ R ∧ (i.1.2,i.2.2,c) ∈ R)
  let X := (univ.filter (fun t : ((α × α) × γ) × β => P1 t.1 t.2)).card
  let Y := (univ.filter (fun t : ((α × α) × (β × β)) × γ => P2 t.1 t.2)).card
  have hR : (univ.filter (fun t : (β × γ) × α => P0 t.1 t.2)).card = R.card := by
    let e : (β × γ) × α ≃ α × β × γ :=
      ⟨fun t => (t.2,t.1.1,t.1.2), fun t => ((t.2.1,t.2.2),t.1),
        by intro t; rfl, by intro t; rfl⟩
    calc
      _ = (univ.filter (fun t : α × β × γ => t ∈ R)).card := by
        convert! filter_card_equiv e (fun t => P0 t.1 t.2) (fun t => t ∈ R)
          (fun _ => Iff.rfl) using 1 <;> congr 1 <;> ext t <;> simp
      _ = R.card := by simp
  have hX : (univ.filter (fun t : (β × γ) × α × α =>
      P0 t.1 t.2.1 ∧ P0 t.1 t.2.2)).card = X := by
    let e : (β × γ) × α × α ≃ ((α × α) × γ) × β :=
      ⟨fun t => ((t.2,t.1.2),t.1.1), fun t => ((t.2,t.1.2),t.1.1),
        by intro t; rfl, by intro t; rfl⟩
    convert! filter_card_equiv e (fun t => P0 t.1 t.2.1 ∧ P0 t.1 t.2.2)
      (fun t => P1 t.1 t.2) (fun _ => Iff.rfl) using 1 <;> try dsimp only [X]
    all_goals
      congr 1
      ext t
      simp
  have hY : (univ.filter (fun t : ((α × α) × γ) × β × β =>
      P1 t.1 t.2.1 ∧ P1 t.1 t.2.2)).card = Y := by
    let e : ((α × α) × γ) × β × β ≃ ((α × α) × (β × β)) × γ :=
      ⟨fun t => ((t.1.1,t.2),t.1.2), fun t => ((t.1.1,t.2),t.1.2),
        by intro t; rfl, by intro t; rfl⟩
    convert! filter_card_equiv e (fun t => P1 t.1 t.2.1 ∧ P1 t.1 t.2.2)
      (fun t => P2 t.1 t.2) (fun _ => Iff.rfl) using 1 <;> try dsimp only [Y]
    all_goals
      congr 1
      ext t
      simp
  have hB : (univ.filter (fun t : ((α × α) × (β × β)) × γ × γ =>
      P2 t.1 t.2.1 ∧ P2 t.1 t.2.2)).card = (boxes R).card := by
    apply filter_card_equiv (Equiv.prodAssoc (α × α) (β × β) (γ × γ))
    intro t
    simp only [P2, IsBox, Equiv.prodAssoc_apply]
    tauto
  have h0 : (univ.filter (fun t : (β × γ) × α => P0 t.1 t.2)).card^2 ≤
      Fintype.card (β × γ) * (univ.filter (fun t : (β × γ) × α × α =>
        P0 t.1 t.2.1 ∧ P0 t.1 t.2.2)).card := by
    convert! card_relation_sq_le P0 using 1 <;> congr 2 <;> ext t <;> simp
  have h1 : (univ.filter (fun t : ((α × α) × γ) × β => P1 t.1 t.2)).card^2 ≤
      Fintype.card ((α × α) × γ) * (univ.filter (fun t : ((α × α) × γ) × β × β =>
        P1 t.1 t.2.1 ∧ P1 t.1 t.2.2)).card := by
    convert! card_relation_sq_le P1 using 1 <;> congr 2 <;> ext t <;> simp
  have h2 : (univ.filter (fun t : ((α × α) × (β × β)) × γ => P2 t.1 t.2)).card^2 ≤
      Fintype.card ((α × α) × (β × β)) *
        (univ.filter (fun t : ((α × α) × (β × β)) × γ × γ =>
          P2 t.1 t.2.1 ∧ P2 t.1 t.2.2)).card := by
    convert! card_relation_sq_le P2 using 1 <;> congr 2 <;> ext t <;> simp
  rw [hR,hX] at h0
  rw [hY] at h1
  rw [hB] at h2
  change X^2 ≤ _ at h1
  change Y^2 ≤ _ at h2
  simp only [Fintype.card_prod] at h0 h1 h2
  calc
    R.card^8 = (R.card^2)^4 := by ring
    _ ≤ ((Fintype.card β * Fintype.card γ)*X)^4 := by gcongr
    _ = (Fintype.card β * Fintype.card γ)^4 * (X^2)^2 := by ring
    _ ≤ (Fintype.card β * Fintype.card γ)^4 *
        ((Fintype.card α * Fintype.card α * Fintype.card γ)*Y)^2 := by gcongr
    _ = ((Fintype.card β * Fintype.card γ)^4 *
        (Fintype.card α * Fintype.card α * Fintype.card γ)^2) * Y^2 := by ring
    _ ≤ ((Fintype.card β * Fintype.card γ)^4 *
        (Fintype.card α * Fintype.card α * Fintype.card γ)^2) *
        ((Fintype.card α * Fintype.card α)*(Fintype.card β * Fintype.card β)*(boxes R).card) :=
      Nat.mul_le_mul_left _ h2
    _ = _ := by ring

/-- A common upper bound on the three type sizes gives the customary density
form, with no assumption that coordinates of a box are distinct. -/
theorem box_density_lower_bound (R : Finset (α × β × γ)) {n : ℕ} {δ : ℝ}
    (hδ : 0 ≤ δ) (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n)
    (hc : Fintype.card γ ≤ n) (hdense : δ * (n : ℝ)^3 ≤ R.card) :
    δ^8 * (n : ℝ)^6 ≤ (boxes R).card := by
  by_cases hn : n=0
  · simp [hn]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ha' : (Fintype.card α : ℝ) ≤ n := by exact_mod_cast ha
  have hb' : (Fintype.card β : ℝ) ≤ n := by exact_mod_cast hb
  have hc' : (Fintype.card γ : ℝ) ≤ n := by exact_mod_cast hc
  have hsize : (Fintype.card α : ℝ) * Fintype.card β * Fintype.card γ ≤ (n:ℝ)^3 := by
    calc
      _ ≤ (n:ℝ)*n*n := by gcongr
      _ = _ := by ring
  have hcount : (R.card : ℝ)^8 ≤
      ((Fintype.card α : ℝ)*Fintype.card β*Fintype.card γ)^6*(boxes R).card := by
    exact_mod_cast box_card_bound R
  have hlarge : (δ*(n:ℝ)^3)^8 ≤ (R.card:ℝ)^8 := by gcongr
  have hupper : ((Fintype.card α : ℝ)*Fintype.card β*Fintype.card γ)^6*(boxes R).card ≤
      (n:ℝ)^18*(boxes R).card := by
    calc
      _ ≤ ((n:ℝ)^3)^6*(boxes R).card := by gcongr
      _ = _ := by ring
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<(n:ℝ)^18 by positivity)).mp
  calc
    (n:ℝ)^18*(δ^8*(n:ℝ)^6) = (δ*(n:ℝ)^3)^8 := by ring
    _ ≤ (R.card:ℝ)^8 := hlarge
    _ ≤ ((Fintype.card α : ℝ)*Fintype.card β*Fintype.card γ)^6*(boxes R).card := hcount
    _ ≤ (n:ℝ)^18*(boxes R).card := hupper

end Erdos101BoxAmplification

namespace Erdos101BoxNondegeneracy

open Finset
open scoped Classical

abbrev Box (α β γ : Type*) := (α × α) × (β × β) × (γ × γ)

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]

private theorem diagonal_card (X : Type*) [Fintype X] :
    (univ.filter (fun xx : X × X => xx.1 = xx.2)).card = Fintype.card X := by
  have e : (univ.filter (fun xx : X × X => xx.1 = xx.2)) =
      (univ : Finset X).diag := by
    ext xx
    simp [Finset.mem_diag]
  rw [e, diag_card, card_univ]

theorem repeated_axis_card_le {n : ℕ}
    (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n) (hc : Fintype.card γ ≤ n) :
    (univ.filter (fun b : Box α β γ =>
      b.1.1 = b.1.2 ∨ b.2.1.1 = b.2.1.2 ∨ b.2.2.1 = b.2.2.2)).card ≤ 3 * n^5 := by
  have h0 : (univ.filter (fun b : Box α β γ => b.1.1 = b.1.2)).card ≤ n^5 := by
    have e : (univ.filter (fun b : Box α β γ => b.1.1 = b.1.2)) =
        (univ.filter (fun aa : α × α => aa.1 = aa.2)) ×ˢ
          (univ : Finset ((β × β) × (γ × γ))) := by ext b; simp
    rw [e, card_product, diagonal_card, card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod]
    calc
      _ ≤ n * (n*n*(n*n)) := by gcongr
      _ = n^5 := by ring
  have h1 : (univ.filter (fun b : Box α β γ => b.2.1.1 = b.2.1.2)).card ≤ n^5 := by
    have e : (univ.filter (fun b : Box α β γ => b.2.1.1 = b.2.1.2)) =
        (univ : Finset (α × α)) ×ˢ
          ((univ.filter (fun bb : β × β => bb.1 = bb.2)) ×ˢ
            (univ : Finset (γ × γ))) := by ext b; simp
    rw [e, card_product, card_product, diagonal_card, card_univ, card_univ,
      Fintype.card_prod, Fintype.card_prod]
    calc
      _ ≤ (n*n) * (n*(n*n)) := by gcongr
      _ = n^5 := by ring
  have h2 : (univ.filter (fun b : Box α β γ => b.2.2.1 = b.2.2.2)).card ≤ n^5 := by
    have e : (univ.filter (fun b : Box α β γ => b.2.2.1 = b.2.2.2)) =
        (univ : Finset (α × α)) ×ˢ
          ((univ : Finset (β × β)) ×ˢ
            (univ.filter (fun cc : γ × γ => cc.1 = cc.2))) := by ext b; simp
    rw [e, card_product, card_product, diagonal_card, card_univ, card_univ,
      Fintype.card_prod, Fintype.card_prod]
    calc
      _ ≤ (n*n) * (n*n*n) := by gcongr
      _ = n^5 := by ring
  rw [filter_or, filter_or]
  exact (card_union_le _ _).trans
    ((Nat.add_le_add h0 ((card_union_le _ _).trans (Nat.add_le_add h1 h2))).trans
      (by omega))

theorem repeated_axis_subfamily_card_le (C : Finset (Box α β γ)) {n : ℕ}
    (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n) (hc : Fintype.card γ ≤ n) :
    (C.filter (fun b =>
      b.1.1 = b.1.2 ∨ b.2.1.1 = b.2.1.2 ∨ b.2.2.1 = b.2.2.2)).card ≤ 3*n^5 := by
  apply (card_le_card (filter_subset_filter _ (subset_univ C))).trans
  exact repeated_axis_card_le ha hb hc

theorem card_le_distinct_add (C : Finset (Box α β γ)) {n : ℕ}
    (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n) (hc : Fintype.card γ ≤ n) :
    C.card ≤ (C.filter (fun b =>
      b.1.1 ≠ b.1.2 ∧ b.2.1.1 ≠ b.2.1.2 ∧ b.2.2.1 ≠ b.2.2.2)).card + 3*n^5 := by
  have h := card_filter_add_card_filter_not (s := C)
    (fun b => b.1.1 = b.1.2 ∨ b.2.1.1 = b.2.1.2 ∨ b.2.2.1 = b.2.2.2)
  simp only [not_or] at h
  have hb' := repeated_axis_subfamily_card_le C ha hb hc
  simp only [ne_eq]
  omega

theorem card_distinct_lower_bound (C : Finset (Box α β γ)) {n : ℕ}
    (ha : Fintype.card α ≤ n) (hb : Fintype.card β ≤ n) (hc : Fintype.card γ ≤ n) :
    C.card - 3*n^5 ≤ (C.filter (fun b =>
      b.1.1 ≠ b.1.2 ∧ b.2.1.1 ≠ b.2.1.2 ∧ b.2.2.1 ≠ b.2.2.2)).card := by
  have h := card_le_distinct_add C ha hb hc
  omega

end Erdos101BoxNondegeneracy

namespace Erdos101BoxGeometry

open EuclideanGeometry Finset
open scoped Classical
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private theorem card_preimage {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (U : Finset β) (f : α → β)
    (hi : (T : Set α).InjOn f) (hc : ∀ y ∈ U, ∃ x ∈ T, f x = y) :
    (T.filter (fun x => f x ∈ U)).card = U.card := by
  have he : (T.filter (fun x => f x ∈ U)).image f = U := by
    ext y
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hc y hy
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hif : ((T.filter (fun x => f x ∈ U)) : Set α).InjOn f :=
    hi.mono (by intro x hx; exact (mem_filter.mp hx).1)
  exact (card_image_of_injOn hif).symm.trans (congrArg Finset.card he)

/-- A nondegenerate finite box gives six centers, eight noncollinear corners,
and exactly twelve distinct original supporting lines. Each cross-color pair
has one selected completion, outside all six centers. -/
theorem box_geometry
    {W1 W2 W3 : Finset ℝ²} {T : Finset (ℝ² × ℝ² × ℝ²)}
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3) (h23 : Disjoint W2 W3)
    (hT : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    (A B C : Finset ℝ²) (hA : A ⊆ W1) (hB : B ⊆ W2) (hC : C ⊆ W3)
    (ha : A.card = 2) (hb : B.card = 2) (hc : C.card = 2)
    (hbox : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C,
      (∃ z', (x, y, z') ∈ T) ∧ (∃ y', (x, y', z) ∈ T) ∧
      (∃ x', (x', y, z) ∈ T) ∧ (x, y, z) ∉ T) :
    (A ∪ B ∪ C).card = 6 ∧ (A ×ˢ (B ×ˢ C)).card = 8 ∧
    (∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, z ∉ line[ℝ, x, y]) ∧
    (((A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])) ∪
      ((A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])) ∪
      ((B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]))).card = 12 ∧
    (∀ x ∈ A, ∀ y ∈ B, ∃! z, (x, y, z) ∈ T ∧ z ∉ A ∪ B ∪ C) ∧
    (∀ x ∈ A, ∀ z ∈ C, ∃! y, (x, y, z) ∈ T ∧ y ∉ A ∪ B ∪ C) ∧
    (∀ y ∈ B, ∀ z ∈ C, ∃! x, (x, y, z) ∈ T ∧ x ∉ A ∪ B ∪ C) := by
  classical
  have d12 : Disjoint A B := h12.mono hA hB
  have d13 : Disjoint A C := h13.mono hA hC
  have d23 : Disjoint B C := h23.mono hB hC
  obtain ⟨a0, ha0⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b0, hb0⟩ := card_pos.mp (by omega : 0 < B.card)
  obtain ⟨c0, hc0⟩ := card_pos.mp (by omega : 0 < C.card)
  obtain ⟨p12, p13, p23⟩ :=
    Erdos101ShadowGeometry.pair_projections_injective h13 h23 hT hinj
  have pair12 : ∀ x ∈ A, ∀ y ∈ B, ∃ z, (x, y, z) ∈ T :=
    fun x hx y hy => (hbox x hx y hy c0 hc0).1
  have pair13 : ∀ x ∈ A, ∀ z ∈ C, ∃ y, (x, y, z) ∈ T :=
    fun x hx z hz => (hbox x hx b0 hb0 z hz).2.1
  have pair23 : ∀ y ∈ B, ∀ z ∈ C, ∃ x, (x, y, z) ∈ T :=
    fun y hy z hz => (hbox a0 ha0 y hy z hz).2.2.1
  have outside3 {x y z : ℝ²} (hx : x ∈ A) (hy : y ∈ B)
      (he : (x, y, z) ∈ T) : z ∉ A ∪ B ∪ C := by
    intro hz
    rcases mem_union.mp hz with hab | hcc
    · rcases mem_union.mp hab with haa | hbb
      · exact disjoint_left.mp h13 (hA haa) (hT _ he).2.2.1
      · exact disjoint_left.mp h23 (hB hbb) (hT _ he).2.2.1
    · exact (hbox x hx y hy z hcc).2.2.2 he
  have outside2 {x y z : ℝ²} (hx : x ∈ A) (hz : z ∈ C)
      (he : (x, y, z) ∈ T) : y ∉ A ∪ B ∪ C := by
    intro hy
    rcases mem_union.mp hy with hab | hcc
    · rcases mem_union.mp hab with haa | hbb
      · exact disjoint_left.mp h12 (hA haa) (hT _ he).2.1
      · exact (hbox x hx y hbb z hz).2.2.2 he
    · exact disjoint_left.mp h23 (hT _ he).2.1 (hC hcc)
  have outside1 {x y z : ℝ²} (hy : y ∈ B) (hz : z ∈ C)
      (he : (x, y, z) ∈ T) : x ∉ A ∪ B ∪ C := by
    intro hx
    rcases mem_union.mp hx with hab | hcc
    · rcases mem_union.mp hab with haa | hbb
      · exact (hbox x haa y hy z hz).2.2.2 he
      · exact disjoint_left.mp h12 (hT _ he).1 (hB hbb)
    · exact disjoint_left.mp h13 (hT _ he).1 (hC hcc)
  let E12 := T.filter (fun e => (e.1, e.2.1) ∈ A ×ˢ B)
  let E13 := T.filter (fun e => (e.1, e.2.2) ∈ A ×ˢ C)
  let E23 := T.filter (fun e => (e.2.1, e.2.2) ∈ B ×ˢ C)
  have card12 : E12.card = 4 := by
    change (T.filter (fun e => (e.1, e.2.1) ∈ A ×ˢ B)).card = 4
    rw [card_preimage T (A ×ˢ B) _ p12]
    · simp [ha, hb]
    · rintro ⟨x, y⟩ hxy
      obtain ⟨z, hz⟩ := pair12 x (mem_product.mp hxy).1 y (mem_product.mp hxy).2
      exact ⟨(x, y, z), hz, rfl⟩
  have card13 : E13.card = 4 := by
    change (T.filter (fun e => (e.1, e.2.2) ∈ A ×ˢ C)).card = 4
    rw [card_preimage T (A ×ˢ C) _ p13]
    · simp [ha, hc]
    · rintro ⟨x, z⟩ hxz
      obtain ⟨y, hy⟩ := pair13 x (mem_product.mp hxz).1 z (mem_product.mp hxz).2
      exact ⟨(x, y, z), hy, rfl⟩
  have card23 : E23.card = 4 := by
    change (T.filter (fun e => (e.2.1, e.2.2) ∈ B ×ˢ C)).card = 4
    rw [card_preimage T (B ×ˢ C) _ p23]
    · simp [hb, hc]
    · rintro ⟨y, z⟩ hyz
      obtain ⟨x, hx⟩ := pair23 y (mem_product.mp hyz).1 z (mem_product.mp hyz).2
      exact ⟨(x, y, z), hx, rfl⟩
  have de1 : Disjoint E12 E13 := by
    apply disjoint_left.mpr
    rintro ⟨x, y, z⟩ h1 h2
    simp only [E12, E13, mem_filter, mem_product] at h1 h2
    exact (hbox x h1.2.1 y h1.2.2 z h2.2.2).2.2.2 h1.1
  have de2 : Disjoint E12 E23 := by
    apply disjoint_left.mpr
    rintro ⟨x, y, z⟩ h1 h2
    simp only [E12, E23, mem_filter, mem_product] at h1 h2
    exact (hbox x h1.2.1 y h1.2.2 z h2.2.2).2.2.2 h1.1
  have de3 : Disjoint E13 E23 := by
    apply disjoint_left.mpr
    rintro ⟨x, y, z⟩ h1 h2
    simp only [E13, E23, mem_filter, mem_product] at h1 h2
    exact (hbox x h1.2.1 y h2.2.1 z h1.2.2).2.2.2 h1.1
  have eq13 (e) (he : e ∈ T) : line[ℝ, e.1, e.2.2] = line[ℝ, e.1, e.2.1] := by
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _)
      (hT e he).2.2.2
    intro hz
    exact disjoint_left.mp h13 (hT e he).1 (hz ▸ (hT e he).2.2.1)
  have eq23 (e) (he : e ∈ T) : line[ℝ, e.2.1, e.2.2] = line[ℝ, e.1, e.2.1] := by
    apply affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _)
      (hT e he).2.2.2
    intro hz
    exact disjoint_left.mp h23 (hT e he).2.1 (hz ▸ (hT e he).2.2.1)
  have image12 : E12.image (fun e => line[ℝ, e.1, e.2.1]) =
      (A ×ˢ B).image (fun e => line[ℝ, e.1, e.2]) := by
    ext l
    simp only [mem_image, E12, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨x, y, z⟩, ⟨_, hx, hy⟩, rfl⟩
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      obtain ⟨z, hz⟩ := pair12 x hx y hy
      exact ⟨(x, y, z), ⟨hz, hx, hy⟩, rfl⟩
  have image13 : E13.image (fun e => line[ℝ, e.1, e.2.1]) =
      (A ×ˢ C).image (fun e => line[ℝ, e.1, e.2]) := by
    ext l
    simp only [mem_image, E13, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨x, y, z⟩, ⟨he, hx, hz⟩, rfl⟩
      exact ⟨(x, z), ⟨hx, hz⟩, eq13 _ he⟩
    · rintro ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
      obtain ⟨y, hy⟩ := pair13 x hx z hz
      exact ⟨(x, y, z), ⟨hy, hx, hz⟩, (eq13 _ hy).symm⟩
  have image23 : E23.image (fun e => line[ℝ, e.1, e.2.1]) =
      (B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]) := by
    ext l
    simp only [mem_image, E23, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨x, y, z⟩, ⟨he, hy, hz⟩, rfl⟩
      exact ⟨(y, z), ⟨hy, hz⟩, eq23 _ he⟩
    · rintro ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩
      obtain ⟨x, hx⟩ := pair23 y hy z hz
      exact ⟨(x, y, z), ⟨hx, hy, hz⟩, (eq23 _ hx).symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d13, d23⟩),
      card_union_of_disjoint d12, ha, hb, hc]
  · simp [ha, hb, hc]
  · intro x hx y hy z hz hcol
    exact (hbox x hx y hy z hz).2.2.2
      (Erdos101ShadowGeometry.mem_of_shadow_collinear h13 hT hinj
        (pair12 x hx y hy) (pair13 x hx z hz) hcol)
  · rw [← image12, ← image13, ← image23, ← image_union, ← image_union,
      card_image_of_injOn]
    · rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨de2, de3⟩),
        card_union_of_disjoint de1, card12, card13, card23]
    · apply hinj.mono
      intro e he
      rcases mem_union.mp he with hab | hc'
      · rcases mem_union.mp hab with h1 | h2
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp h2).1
      · exact (mem_filter.mp hc').1
  · intro x hx y hy
    obtain ⟨z, hz⟩ := pair12 x hx y hy
    refine ⟨z, ⟨hz, outside3 hx hy hz⟩, ?_⟩
    intro z' hz'
    exact congrArg (fun e : ℝ² × ℝ² × ℝ² => e.2.2) (p12 hz'.1 hz rfl)
  · intro x hx z hz
    obtain ⟨y, hy⟩ := pair13 x hx z hz
    refine ⟨y, ⟨hy, outside2 hx hz hy⟩, ?_⟩
    intro y' hy'
    exact congrArg (fun e : ℝ² × ℝ² × ℝ² => e.2.1) (p13 hy'.1 hy rfl)
  · intro y hy z hz
    obtain ⟨x, hx⟩ := pair23 y hy z hz
    refine ⟨x, ⟨hx, outside1 hy hz hx⟩, ?_⟩
    intro x' hx'
    exact congrArg (fun e : ℝ² × ℝ² × ℝ² => e.1) (p23 hx'.1 hx rfl)

/-- A geometric six-center configuration. This predicate mentions neither a
selected triple family nor injectivity of such a family. Completion points on
different lines are permitted to coincide. -/
def GoodCenters (W1 W2 W3 A B C : Finset ℝ²) : Prop :=
  A ⊆ W1 ∧ B ⊆ W2 ∧ C ⊆ W3 ∧ A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧
  (((A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])) ∪
    ((A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])) ∪
    ((B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]))).card = 12 ∧
  (∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ W3, z ∉ A ∪ B ∪ C ∧ z ∈ line[ℝ, x, y]) ∧
  (∀ x ∈ A, ∀ z ∈ C, ∃ y ∈ W2, y ∉ A ∪ B ∪ C ∧ y ∈ line[ℝ, x, z]) ∧
  (∀ y ∈ B, ∀ z ∈ C, ∃ x ∈ W1, x ∉ A ∪ B ∪ C ∧ x ∈ line[ℝ, y, z])

/-- Forget the selected-family witnesses and retain only the geometric box. -/
theorem good_centers_of_box
    {W1 W2 W3 : Finset ℝ²} {T : Finset (ℝ² × ℝ² × ℝ²)}
    (h12 : Disjoint W1 W2) (h13 : Disjoint W1 W3) (h23 : Disjoint W2 W3)
    (hT : ∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧
      e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    (A B C : Finset ℝ²) (hA : A ⊆ W1) (hB : B ⊆ W2) (hC : C ⊆ W3)
    (ha : A.card = 2) (hb : B.card = 2) (hc : C.card = 2)
    (hbox : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C,
      (∃ z', (x, y, z') ∈ T) ∧ (∃ y', (x, y', z) ∈ T) ∧
      (∃ x', (x', y, z) ∈ T) ∧ (x, y, z) ∉ T) :
    GoodCenters W1 W2 W3 A B C ∧
      (∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, z ∉ line[ℝ, x, y]) := by
  obtain ⟨_, _, hnoncol, hlines, hxy, hxz, hyz⟩ :=
    box_geometry h12 h13 h23 hT hinj A B C hA hB hC ha hb hc hbox
  refine ⟨⟨hA, hB, hC, ha, hb, hc, hlines, ?_, ?_, ?_⟩, hnoncol⟩
  · intro x hx y hy
    obtain ⟨z, ⟨hz, hout⟩, _⟩ := hxy x hx y hy
    exact ⟨z, (hT _ hz).2.2.1, hout, (hT _ hz).2.2.2⟩
  · intro x hx z hz
    obtain ⟨y, ⟨hy, hout⟩, _⟩ := hxz x hx z hz
    refine ⟨y, (hT _ hy).2.1, hout, ?_⟩
    have hne : x ≠ z := by
      intro e
      exact disjoint_left.mp h13 (hA hx) (e ▸ hC hz)
    have heq : line[ℝ, x, z] = line[ℝ, x, y] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _)
        (hT _ hy).2.2.2 hne
    rw [heq]
    exact right_mem_affineSpan_pair ℝ _ _
  · intro y hy z hz
    obtain ⟨x, ⟨hx, hout⟩, _⟩ := hyz y hy z hz
    refine ⟨x, (hT _ hx).1, hout, ?_⟩
    have hne : y ≠ z := by
      intro e
      exact disjoint_left.mp h23 (hB hy) (e ▸ hC hz)
    have heq : line[ℝ, y, z] = line[ℝ, x, y] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _)
        (hT _ hx).2.2.2 hne
    rw [heq]
    exact left_mem_affineSpan_pair ℝ _ _

end Erdos101BoxGeometry

namespace Erdos101DenseCenters

open Finset EuclideanGeometry SimpleGraph Erdos101BoxAmplification Erdos101BoxGeometry
open scoped Classical
local notation "P" => EuclideanSpace ℝ (Fin 2)

noncomputable def centers {W : Finset P} (s : W × W) : Finset P := {s.1.val, s.2.val}

theorem mem_centers {W : Finset P} {s : W × W} {x : P} :
    x ∈ centers s ↔ x = s.1.val ∨ x = s.2.val := by simp [centers]

theorem centers_subset {W : Finset P} (s : W × W) : centers s ⊆ W := by
  intro x hx
  rcases mem_centers.mp hx with rfl | rfl
  · exact s.1.property
  · exact s.2.property

theorem card_centers {W : Finset P} {s : W × W} (h : s.1 ≠ s.2) :
    (centers s).card = 2 := by
  have hn : s.1.val ≠ s.2.val := fun he => h (Subtype.ext he)
  simp [centers,hn]

noncomputable def goodBoxes (A B C : Finset P) : Finset ((A × A) × (B × B) × (C × C)) :=
  univ.filter (fun q => GoodCenters A B C (centers q.1) (centers q.2.1) (centers q.2.2))

theorem good_of_proper {A B C : Finset P} {T : Finset (P × P × P)}
    (h12 : Disjoint A B) (h13 : Disjoint A C) (h23 : Disjoint B C)
    (hT : ∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1])
    (hinj : (T : Set (P × P × P)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    (q : (A × A) × (B × B) × (C × C)) (hq : q ∈ boxes (Erdos101RichShadows.genuine A B C T))
    (h : q.1.1 ≠ q.1.2 ∧ q.2.1.1 ≠ q.2.1.2 ∧ q.2.2.1 ≠ q.2.2.2) :
    q ∈ goodBoxes A B C := by
  obtain ⟨⟨a0,a1⟩,⟨b0,b1⟩,⟨c0,c1⟩⟩ := q
  obtain ⟨⟨h000,h100⟩,⟨h010,h110⟩,⟨h001,h101⟩,h011,h111⟩ := mem_boxes.mp hq
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  apply (good_centers_of_box h12 h13 h23 hT hinj
    (centers (a0,a1)) (centers (b0,b1)) (centers (c0,c1))
    (centers_subset _) (centers_subset _) (centers_subset _)
    (card_centers h.1) (card_centers h.2.1) (card_centers h.2.2) ?_).1
  intro x hx y hy z hz
  rcases mem_centers.mp hx with rfl | rfl <;> rcases mem_centers.mp hy with rfl | rfl <;>
    rcases mem_centers.mp hz with rfl | rfl <;> first
    | exact Erdos101RichShadows.genuine_witnesses h000
    | exact Erdos101RichShadows.genuine_witnesses h001
    | exact Erdos101RichShadows.genuine_witnesses h010
    | exact Erdos101RichShadows.genuine_witnesses h011
    | exact Erdos101RichShadows.genuine_witnesses h100
    | exact Erdos101RichShadows.genuine_witnesses h101
    | exact Erdos101RichShadows.genuine_witnesses h110
    | exact Erdos101RichShadows.genuine_witnesses h111

set_option maxHeartbeats 900000 in
/-- Every fixed positive density of line-distinct rainbow triples forces a positive density
of ordered six-center configurations with twelve distinct cross-color lines. -/
theorem abundant_boxes (η : ℝ) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ A B C : Finset P,
    Disjoint A B → Disjoint A C → Disjoint B C → N ≤ (A ∪ B ∪ C).card →
    ∀ T : Finset (P × P × P), η * ((A ∪ B ∪ C).card : ℝ)^2 ≤ T.card →
    (∀ e ∈ T, e.1 ∈ A ∧ e.2.1 ∈ B ∧ e.2.2 ∈ C ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
    (T : Set (P × P × P)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
    κ * ((A ∪ B ∪ C).card : ℝ)^6 ≤ (goodBoxes A B C).card := by
  classical
  let δ := triangleRemovalBound η
  have hp : 0 < δ := triangleRemovalBound_pos hη
  let β := (δ/2)^8
  have hb : 0 < β := by dsimp [β]; positivity
  obtain ⟨N,hN⟩ := exists_nat_ge (max (2/δ) (6/β))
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
  let R := Erdos101RichShadows.genuine A B C T
  have hR : δ / 2 * (n:ℝ)^3 ≤ R.card :=
    Erdos101RichShadows.abundant_genuine d12 d13 d23 hT hi hd (by change 2 ≤ δ*n; linarith)
  have hboxes : β * (n:ℝ)^6 ≤ (boxes R).card :=
    box_density_lower_bound R (by positivity) ha' hb' hc' hR
  have hrem := Erdos101BoxNondegeneracy.card_le_distinct_add (boxes R) ha' hb' hc'
  have hcard : (boxes R).card ≤ (goodBoxes A B C).card + 3*n^5 := by
    apply hrem.trans
    apply Nat.add_le_add_right
    apply card_le_card
    intro q hq
    simp only [mem_filter] at hq
    exact good_of_proper d12 d13 d23 hT hi q hq.1 hq.2
  have hreal : ((boxes R).card : ℝ) ≤ (goodBoxes A B C).card + 3*(n:ℝ)^5 := by exact_mod_cast hcard
  have hscale := mul_le_mul_of_nonneg_right hl₂ (show (0:ℝ) ≤ (n:ℝ)^5 by positivity)
  change β/2*(n:ℝ)^6 ≤ _
  nlinarith only [hboxes,hreal,hscale]

end Erdos101DenseCenters

namespace Erdos101DenseCenters

open EuclideanGeometry Finset
open scoped Classical
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The complete counting statement in the coordinates of the original problem. -/
theorem density_of_six_centers :
  ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ W1 W2 W3 : Finset ℝ²,
  Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
  let n := (W1 ∪ W2 ∪ W3).card
  N ≤ n → ∀ T : Finset (ℝ² × ℝ² × ℝ²), η * (n : ℝ)^2 ≤ T.card →
  (∀ e ∈ T, e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1]) →
  (T : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
  κ * (n : ℝ)^6 ≤ (univ.filter (fun q : (W1 × W1) × (W2 × W2) × (W3 × W3) =>
      let A : Finset ℝ² := {q.1.1.val, q.1.2.val}
      let B : Finset ℝ² := {q.2.1.1.val, q.2.1.2.val}
      let C : Finset ℝ² := {q.2.2.1.val, q.2.2.2.val}
      A.card = 2 ∧ B.card = 2 ∧ C.card = 2 ∧
  (((A ×ˢ B).image (fun e => line[ℝ, e.1, e.2])) ∪
    ((A ×ˢ C).image (fun e => line[ℝ, e.1, e.2])) ∪
    ((B ×ˢ C).image (fun e => line[ℝ, e.1, e.2]))).card = 12 ∧
  (∀ x ∈ A, ∀ y ∈ B, ∃ z ∈ W3, z ∉ A ∪ B ∪ C ∧ z ∈ line[ℝ, x, y]) ∧
  (∀ x ∈ A, ∀ z ∈ C, ∃ y ∈ W2, y ∉ A ∪ B ∪ C ∧ y ∈ line[ℝ, x, z]) ∧
  (∀ y ∈ B, ∀ z ∈ C, ∃ x ∈ W1, x ∉ A ∪ B ∪ C ∧ x ∈ line[ℝ, y, z]))).card := by
  intro η hη
  obtain ⟨κ,hκ,N,h⟩ := abundant_boxes η hη
  refine ⟨κ,hκ,N,?_⟩
  intro A B C h12 h13 h23 n hn T hd hT hi
  have hc := h A B C h12 h13 h23 hn T hd hT hi
  simp only [goodBoxes, Erdos101BoxGeometry.GoodCenters, centers_subset, true_and] at hc
  exact hc

end Erdos101DenseCenters
