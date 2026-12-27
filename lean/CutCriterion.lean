import Mathlib

/-!
# A counting criterion against spanning paths

`no_spanning_path_of_cut`: a finite graph with disjoint vertex sets `I₀`, `I j` whose neighbours lie
in small sets `K₀`, `K₀ ∪ K j` has no Hamiltonian path. `isolated_of_cut` applies it to the graph of
the segments allowed by a plane perfect matching, which is then an isolated vertex of the disjoint
compatibility graph of the plane spanning paths.
-/

namespace GG16

open SimpleGraph Finset

section Defs

variable {V : Type*} (X : V → V → V → V → Prop)

/-- No two edges of `G` cross. -/
def Plane (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj c d → ¬ X a b c d

/-- `M` is a perfect matching: every vertex has exactly one neighbour. -/
def IsPM (M : SimpleGraph V) : Prop := ∀ v, ∃! w, M.Adj v w

/-- `H` shares no edge with `M` and crosses no edge of `M`. -/
def DisjComp (H M : SimpleGraph V) : Prop :=
  (∀ a b, H.Adj a b → ¬ M.Adj a b) ∧ ∀ a b c d, H.Adj a b → M.Adj c d → ¬ X a b c d

/-- `G` is a spanning path: `G` is isomorphic to a path. -/
def IsSpanningPath (G : SimpleGraph V) : Prop := ∃ m, Nonempty (pathGraph m ≃g G)

/-- The plane perfect matchings. -/
abbrev Matching : Type _ := {M : SimpleGraph V // IsPM M ∧ Plane X M}

/-- The disjoint compatibility graph of the family `F`: two different plane perfect matchings are
adjacent when some plane member of `F` is disjoint compatible to both. -/
def DCG (F : SimpleGraph V → Prop) : SimpleGraph (Matching X) where
  Adj M N := M ≠ N ∧ ∃ H, F H ∧ Plane X H ∧ DisjComp X H M.1 ∧ DisjComp X H N.1
  symm := ⟨fun _ _ ⟨h, H, h1, h2, h3, h4⟩ => ⟨h.symm, H, h1, h2, h4, h3⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The graph of the pairs that are not in `M` and cross no edge of `M`. -/
def allowedGraph (M : SimpleGraph V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ¬ M.Adj a b ∧ ∀ c d, M.Adj c d → ¬ X a b c d ∧ ¬ X b a c d
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2.1 h'.symm, fun c d hcd => (h.2.2 c d hcd).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Defs

section Count

variable {V : Type*} [DecidableEq V]

/-- The count, for a sequence `g 0, ..., g N` that visits every vertex once. -/
lemma count_core (G : SimpleGraph V) {b : ℕ} (K₀ I₀ : Finset V) (I K : Fin b → Finset V)
    (hKI₀ : Disjoint K₀ I₀) (hKI : ∀ j, Disjoint K₀ (I j)) (hIK₀ : ∀ j, Disjoint I₀ (K j))
    (hIK : ∀ i j, Disjoint (I i) (K j)) (hI₀ : ∀ j, Disjoint I₀ (I j))
    (hI : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hne : ∀ j, (I j).Nonempty)
    (h₀ : ∀ x ∈ I₀, ∀ y, G.Adj x y → y ∈ K₀)
    (h : ∀ j, ∀ x ∈ I j, ∀ y, G.Adj x y → y ∈ K₀ ∪ K j)
    (hV : (3 : ℤ) ≤ 2 * #I₀ - 2 * #K₀ + ∑ j, ((#(I j) : ℤ) - #(K j) + 1))
    (N : ℕ) (g : ℕ → V) (hinj : ∀ i ≤ N, ∀ j ≤ N, g i = g j → i = j)
    (hsurj : ∀ v, ∃ i ≤ N, g i = v) (hadj : ∀ i < N, G.Adj (g i) (g (i + 1))) : False := by
  set J : Finset V := I₀ ∪ univ.biUnion I with hJ
  have memJ : ∀ v, v ∈ J ↔ v ∈ I₀ ∨ ∃ j, v ∈ I j := by simp [hJ]
  have cardJ : #J = #I₀ + ∑ j, #(I j) := by
    rw [hJ, card_union_of_disjoint, card_biUnion]
    · intro i _ j _ hij; exact hI i j hij
    · rw [disjoint_biUnion_right]; intro j _; exact hI₀ j
  -- no vertex of `J` is in a `K` set
  have hJK₀ : ∀ v ∈ J, v ∉ K₀ := by
    intro v hv hv'
    rcases (memJ v).mp hv with h1 | ⟨j, h1⟩
    · exact disjoint_left.mp hKI₀ hv' h1
    · exact disjoint_left.mp (hKI j) hv' h1
  have hJK : ∀ v ∈ J, ∀ j, v ∉ K j := by
    intro v hv j hv'
    rcases (memJ v).mp hv with h1 | ⟨i, h1⟩
    · exact disjoint_left.mp (hIK₀ j) h1 hv'
    · exact disjoint_left.mp (hIK i j) h1 hv'
  -- an edge at `J` goes to `K₀` or stays in one block
  have hedge : ∀ v ∈ J, ∀ w, G.Adj v w → w ∈ K₀ ∨ ∃ j, v ∈ I j ∧ w ∈ K j := by
    intro v hv w hvw
    rcases (memJ v).mp hv with h1 | ⟨j, h1⟩
    · exact Or.inl (h₀ v h1 w hvw)
    · rcases mem_union.mp (h j v h1 w hvw) with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨j, h1, h2⟩
  have hindep : ∀ v ∈ J, ∀ w ∈ J, ¬ G.Adj v w := by
    intro v hv w hw hvw
    rcases hedge v hv w hvw with h1 | ⟨j, -, h1⟩
    · exact hJK₀ w hw h1
    · exact hJK w hw j h1
  let E₁ := (range N).filter fun e => g e ∈ J
  let E₂ := (range N).filter fun e => g (e + 1) ∈ J
  have c1 : #J ≤ #E₁ + 1 := by
    have : J ⊆ (insert N E₁).image g := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := hsurj v
      refine mem_image_of_mem g ?_
      rcases Nat.lt_or_ge i N with h1 | h1
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr h1, hv⟩)
      · rw [le_antisymm hi h1]; exact mem_insert_self _ _
    exact (card_le_card this).trans (card_image_le.trans (card_insert_le _ _))
  have c2 : #J ≤ #E₂ + 1 := by
    have : J ⊆ (insert 0 (E₂.image (· + 1))).image g := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := hsurj v
      refine mem_image_of_mem g ?_
      cases i with
      | zero => exact mem_insert_self _ _
      | succ i =>
        exact mem_insert_of_mem (mem_image.mpr
          ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hv⟩, rfl⟩)
    refine (card_le_card this).trans (card_image_le.trans ((card_insert_le _ _).trans ?_))
    exact Nat.add_le_add_right card_image_le 1
  have c3 : #(E₁ ∪ E₂) = #E₁ + #E₂ := by
    apply card_union_of_disjoint
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨h1, h1'⟩ := mem_filter.mp h1
    exact hindep _ h1' _ (mem_filter.mp h2).2 (hadj e (mem_range.mp h1))
  let F₁ := (range N).filter fun e => g e ∈ K₀
  let F₂ := (range N).filter fun e => g (e + 1) ∈ K₀
  let B : Fin b → Finset ℕ := fun j =>
    (range N).filter fun e => g e ∈ I j ∪ K j ∧ g (e + 1) ∈ I j ∪ K j
  have c4 : #F₁ ≤ #K₀ := by
    refine card_le_card_of_injOn g (fun e he => (mem_filter.mp he).2) ?_
    intro e he e' he' hee
    have h1 := mem_range.mp (mem_filter.mp he).1
    have h2 := mem_range.mp (mem_filter.mp he').1
    exact hinj e (by omega) e' (by omega) hee
  have c5 : #F₂ ≤ #K₀ := by
    refine card_le_card_of_injOn (fun e => g (e + 1)) (fun e he => (mem_filter.mp he).2) ?_
    intro e he e' he' hee
    have h1 := mem_range.mp (mem_filter.mp he).1
    have h2 := mem_range.mp (mem_filter.mp he').1
    have := hinj (e + 1) (by omega) (e' + 1) (by omega) hee
    omega
  -- the edges of a path inside a set are fewer than the vertices of the set
  have c6 : ∀ j, #(B j) + 1 ≤ #(I j) + #(K j) := by
    intro j
    rw [← card_union_of_disjoint (hIK j j)]
    rcases (B j).eq_empty_or_nonempty with h1 | h1
    · rw [h1, card_empty, zero_add, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, card_pos]
      exact (hne j).mono subset_union_left
    · set m := (B j).min' h1 with hm
      have hmB : m ∈ B j := min'_mem _ _
      have h2 : m ∉ (B j).image (· + 1) := by
        intro h3
        obtain ⟨e, he, h4⟩ := mem_image.mp h3
        have := min'_le (B j) e he
        have h5 : e + 1 = m := h4
        omega
      have h3 : #(insert m ((B j).image (· + 1))) = #(B j) + 1 := by
        rw [card_insert_of_notMem h2, card_image_of_injective _ (add_left_injective 1)]
      rw [← h3]
      have hle : ∀ e ∈ insert m ((B j).image (· + 1)), e ≤ N ∧ g e ∈ I j ∪ K j := by
        intro e he
        rcases mem_insert.mp he with rfl | he
        · have h4 := mem_filter.mp hmB
          exact ⟨(mem_range.mp h4.1).le, h4.2.1⟩
        · obtain ⟨e', he', rfl⟩ := mem_image.mp he
          have h4 := mem_filter.mp he'
          exact ⟨mem_range.mp h4.1, h4.2.2⟩
      exact card_le_card_of_injOn g (fun e he => (hle e he).2)
        fun e he e' he' hee => hinj e (hle e he).1 e' (hle e' he').1 hee
  have c7 : E₁ ∪ E₂ ⊆ (F₁ ∪ F₂) ∪ univ.biUnion B := by
    intro e he
    rcases mem_union.mp he with he | he
    · obtain ⟨h1, h2⟩ := mem_filter.mp he
      rcases hedge _ h2 _ (hadj e (mem_range.mp h1)) with h3 | ⟨j, h3, h4⟩
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h1, h3⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr
          ⟨h1, mem_union_left _ h3, mem_union_right _ h4⟩⟩)
    · obtain ⟨h1, h2⟩ := mem_filter.mp he
      rcases hedge _ h2 _ (hadj e (mem_range.mp h1)).symm with h3 | ⟨j, h3, h4⟩
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h1, h3⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr
          ⟨h1, mem_union_right _ h4, mem_union_left _ h3⟩⟩)
  have c8 : #(E₁ ∪ E₂) ≤ #F₁ + #F₂ + ∑ j, #(B j) :=
    (card_le_card c7).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
  have c9 : ∑ j, (#(B j) : ℤ) ≤ ∑ j, ((#(I j) : ℤ) + #(K j) - 1) :=
    sum_le_sum fun j _ => by have := c6 j; omega
  have c10 : ∑ j, ((#(I j) : ℤ) - #(K j) + 1) + ∑ j, ((#(I j) : ℤ) + #(K j) - 1) =
      2 * ∑ j, (#(I j) : ℤ) := by
    rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  zify at cardJ c1 c2 c3 c4 c5 c8
  linarith

/-- **Counting criterion.** Let `I₀`, `I j` (`I j` not empty) be pairwise disjoint sets of vertices
that are disjoint from `K₀` and all `K j`. If all neighbours of `I₀` are in `K₀`, all neighbours of
`I j` in `K₀ ∪ K j`, and `2|I₀| - 2|K₀| + ∑ (|I j| - |K j| + 1) ≥ 3`, then the graph has no
Hamiltonian path. -/
theorem no_spanning_path_of_cut [Fintype V] (G : SimpleGraph V) {b : ℕ}
    (K₀ I₀ : Finset V) (I K : Fin b → Finset V)
    (hKI₀ : Disjoint K₀ I₀) (hKI : ∀ j, Disjoint K₀ (I j)) (hIK₀ : ∀ j, Disjoint I₀ (K j))
    (hIK : ∀ i j, Disjoint (I i) (K j)) (hI₀ : ∀ j, Disjoint I₀ (I j))
    (hI : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hne : ∀ j, (I j).Nonempty)
    (h₀ : ∀ x ∈ I₀, ∀ y, G.Adj x y → y ∈ K₀)
    (h : ∀ j, ∀ x ∈ I j, ∀ y, G.Adj x y → y ∈ K₀ ∪ K j)
    (hV : (3 : ℤ) ≤ 2 * #I₀ - 2 * #K₀ + ∑ j, ((#(I j) : ℤ) - #(K j) + 1)) :
    ¬ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  rintro ⟨u, v, p, hp⟩
  refine count_core G K₀ I₀ I K hKI₀ hKI hIK₀ hIK hI₀ hI hne h₀ h hV p.length p.getVert ?_ ?_ ?_
  · intro i hi j hj hij
    exact hp.isPath.getVert_injOn hi hj hij
  · intro w
    obtain ⟨i, h1, h2⟩ := Walk.mem_support_iff_exists_getVert.mp (hp.mem_support w)
    exact ⟨i, h2, h1⟩
  · intro i hi
    exact p.adj_getVert_succ hi

/-- Three blocks `{x j, y j}` with all neighbours in `{a j, b j}` exclude a Hamiltonian path. -/
theorem three_caps_no_spanning_path [Fintype V] (G : SimpleGraph V) (x y a b : Fin 3 → V)
    (hxy : ∀ i j, x i ≠ y j) (hx : Function.Injective x) (hy : Function.Injective y)
    (hxab : ∀ i j, x i ≠ a j ∧ x i ≠ b j) (hyab : ∀ i j, y i ≠ a j ∧ y i ≠ b j)
    (h1 : ∀ j w, G.Adj (x j) w → w = a j ∨ w = b j)
    (h2 : ∀ j w, G.Adj (y j) w → w = a j ∨ w = b j) :
    ¬ ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  refine no_spanning_path_of_cut G ∅ ∅ (fun j => {x j, y j}) (fun j => {a j, b j}) (by simp)
    (by simp) (by simp) ?_ (by simp) ?_ (by simp) (by simp) ?_ ?_
  · intro i j
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [mem_insert, mem_singleton] at hv hv'
    rcases hv with rfl | rfl
    · exact hv'.elim (hxab i j).1 (hxab i j).2
    · exact hv'.elim (hyab i j).1 (hyab i j).2
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hv hv'
    simp only [mem_insert, mem_singleton] at hv hv'
    rcases hv with rfl | rfl
    · exact hv'.elim (fun h => hij (hx h)) (hxy i j)
    · exact hv'.elim (fun h => hxy j i h.symm) (fun h => hij (hy h))
  · intro j v hv w hvw
    simp only [mem_insert, mem_singleton] at hv
    simp only [empty_union, mem_insert, mem_singleton]
    rcases hv with rfl | rfl
    · exact h1 j w hvw
    · exact h2 j w hvw
  · have h3 : ∀ j, #({x j, y j} : Finset V) = 2 := fun j => card_pair (hxy j j)
    have h4 : ∀ j, #({a j, b j} : Finset V) ≤ 2 := fun j => card_le_two
    simp only [card_empty, Fin.sum_univ_three, h3]
    have := h4 0
    have := h4 1
    have := h4 2
    push_cast
    omega

/-- A spanning path inside `G` gives a Hamiltonian walk of `G`. -/
lemma hamiltonian_of_isSpanningPath {H G : SimpleGraph V} [Nonempty V]
    (hH : IsSpanningPath H) (hle : H ≤ G) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  obtain ⟨m, ⟨φ⟩⟩ := hH
  have hm : 0 < m := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact (φ.symm v).pos
  -- the walk along the path up to the vertex number `k`
  have key : ∀ k (hk : k < m), ∃ p : G.Walk (φ ⟨0, hm⟩) (φ ⟨k, hk⟩), p.IsPath ∧
      ∀ i : Fin m, φ i ∈ p.support ↔ i.val ≤ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨Walk.nil, by simp, fun i => ?_⟩
      simp only [Walk.support_nil, List.mem_singleton, φ.injective.eq_iff, Fin.ext_iff]
      omega
    | succ k ih =>
      intro hk
      obtain ⟨p, hp, hs⟩ := ih (by omega)
      have hA : G.Adj (φ ⟨k, by omega⟩) (φ ⟨k + 1, hk⟩) :=
        hle (φ.map_adj_iff.mpr (pathGraph_adj.mpr (Or.inl rfl)))
      refine ⟨p.concat hA, hp.concat ?_ hA, fun i => ?_⟩
      · rw [hs]; simp
      · rw [Walk.support_concat, List.mem_append, List.mem_singleton, hs,
          φ.injective.eq_iff, Fin.ext_iff]
        simp only
        omega
  obtain ⟨p, hp, hs⟩ := key (m - 1) (by omega)
  refine ⟨_, _, p, hp.isHamiltonian_of_mem fun v => ?_⟩
  obtain ⟨i, rfl⟩ := φ.surjective v
  exact (hs i).mpr (by have := i.isLt; omega)

/-- If the graph of the pairs allowed by the plane perfect matching `M` satisfies the counting
criterion, `M` is an isolated vertex of the disjoint compatibility graph of the spanning paths. -/
theorem isolated_of_cut [Fintype V] (X : V → V → V → V → Prop) (M : Matching X) {b : ℕ}
    (K₀ I₀ : Finset V) (I K : Fin b → Finset V)
    (hKI₀ : Disjoint K₀ I₀) (hKI : ∀ j, Disjoint K₀ (I j)) (hIK₀ : ∀ j, Disjoint I₀ (K j))
    (hIK : ∀ i j, Disjoint (I i) (K j)) (hI₀ : ∀ j, Disjoint I₀ (I j))
    (hI : ∀ i j, i ≠ j → Disjoint (I i) (I j)) (hne : ∀ j, (I j).Nonempty)
    (h₀ : ∀ x ∈ I₀, ∀ y, (allowedGraph X M.1).Adj x y → y ∈ K₀)
    (h : ∀ j, ∀ x ∈ I j, ∀ y, (allowedGraph X M.1).Adj x y → y ∈ K₀ ∪ K j)
    (hV : (3 : ℤ) ≤ 2 * #I₀ - 2 * #K₀ + ∑ j, ((#(I j) : ℤ) - #(K j) + 1)) :
    ∀ N, ¬ (DCG X IsSpanningPath).Adj M N := by
  rintro N ⟨hMN, H, hH, -, hM, -⟩
  have hle : H ≤ allowedGraph X M.1 := fun a b hab =>
    ⟨hab.ne, hM.1 a b hab, fun c d hcd => ⟨hM.2 a b c d hab hcd, hM.2 b a c d hab.symm hcd⟩⟩
  rcases isEmpty_or_nonempty V with hV' | hV'
  · exact hMN (Subtype.ext (by ext a; exact isEmptyElim a))
  · exact no_spanning_path_of_cut _ K₀ I₀ I K hKI₀ hKI hIK₀ hIK hI₀ hI hne h₀ h hV
      (hamiltonian_of_isSpanningPath hH hle)

end Count

end GG16

#print axioms GG16.no_spanning_path_of_cut
#print axioms GG16.three_caps_no_spanning_path
#print axioms GG16.isolated_of_cut
