import Mathlib

/-!
# Two matchings of the double circle at distance at least 3

The label model of the double circle on `2n` points: the points are `0, ..., 2n - 1` in cyclic
order, the even labels are the hull points and the odd labels the inner points. Two pairs cross iff
neither is a hull edge (a pair of cyclically consecutive even labels) and their ends interleave.
The last sections prove that this is the crossing relation of every double circle in the plane, and
that double circles exist.
-/

namespace GG16

open SimpleGraph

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

end Defs

/-! ## The label model -/

/-- `a` and `b` are cyclically consecutive even labels. -/
def HullEdge (n : ℕ) (a b : Fin (2 * n)) : Prop :=
  a.val % 2 = 0 ∧ b.val % 2 = 0 ∧
    ((b.val = a.val + 2 ∨ (a.val + 2 = 2 * n ∧ b.val = 0)) ∨
      (a.val = b.val + 2 ∨ (b.val + 2 = 2 * n ∧ a.val = 0)))

/-- `c` is strictly between `a` and `b`, and `d` is strictly outside. -/
def Sep (a b c d : ℕ) : Prop :=
  ((a < c ∧ c < b) ∨ (b < c ∧ c < a)) ∧ ((d < a ∧ d < b) ∨ (a < d ∧ b < d))

/-- Two pairs cross in the label model of the double circle. -/
def labelX (n : ℕ) (a b c d : Fin (2 * n)) : Prop :=
  ¬ HullEdge n a b ∧ ¬ HullEdge n c d ∧ (Sep a.val b.val c.val d.val ∨ Sep a.val b.val d.val c.val)

/-- The edges of `U`, one direction: `{4i, 4i+3}`, `{4i+1, 4i+2}` for `i < k`, and sides. -/
def uE (k a b : ℕ) : Prop :=
  (a < 4 * k ∧ a % 4 = 0 ∧ b = a + 3) ∨ (a < 4 * k ∧ a % 4 = 1 ∧ b = a + 1) ∨
    (4 * k ≤ a ∧ a % 2 = 0 ∧ b = a + 1)

/-- The edges of `V`, one direction: `{4i+1, 4i+4}`, `{4i+2, 4i+3}` for `i < k`, and sides;
the label `2n` is the label `0`. -/
def vE (n k a b : ℕ) : Prop :=
  (a < 4 * k ∧ a % 4 = 1 ∧ (b = a + 3 ∨ (a + 3 = 2 * n ∧ b = 0))) ∨
    (a < 4 * k ∧ a % 4 = 2 ∧ b = a + 1) ∨
    (4 * k < a ∧ a % 2 = 1 ∧ (b = a + 1 ∨ (a + 1 = 2 * n ∧ b = 0)))

/-- The matching `U`. -/
def U (n k : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj a b := uE k a.val b.val ∨ uE k b.val a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by simp only [uE] at h; omega⟩

/-- The matching `V`. -/
def V (n k : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj a b := vE n k a.val b.val ∨ vE n k b.val a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by simp only [vE] at h; omega⟩

lemma U_isPM {n k : ℕ} (hk : 2 * k ≤ n) : IsPM (U n k) := by
  intro v
  have hv := v.isLt
  have hex : ∃ w : Fin (2 * n), (U n k).Adj v w := by
    have : ∃ w < 2 * n, uE k v.val w ∨ uE k w v.val := by
      by_cases h : v.val < 4 * k
      · obtain ⟨i, r, hr, hi⟩ : ∃ i r, r < 4 ∧ v.val = 4 * i + r :=
          ⟨v.val / 4, v.val % 4, by omega, by omega⟩
        rw [hi]
        have h4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases h4 with rfl | rfl | rfl | rfl
        · exact ⟨4 * i + 3, by omega, by unfold uE; omega⟩
        · exact ⟨4 * i + 2, by omega, by unfold uE; omega⟩
        · exact ⟨4 * i + 1, by omega, by unfold uE; omega⟩
        · exact ⟨4 * i, by omega, by unfold uE; omega⟩
      · obtain ⟨i, r, hr, hi⟩ : ∃ i r, r < 2 ∧ v.val = 2 * i + r :=
          ⟨v.val / 2, v.val % 2, by omega, by omega⟩
        rw [hi]
        have h4 : r = 0 ∨ r = 1 := by omega
        rcases h4 with rfl | rfl
        · exact ⟨2 * i + 1, by omega, by unfold uE; omega⟩
        · exact ⟨2 * i, by omega, by unfold uE; omega⟩
    obtain ⟨w, hw, h⟩ := this
    exact ⟨⟨w, hw⟩, h⟩
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, hw, fun u hu => ?_⟩
  simp only [U, uE] at hw hu
  apply Fin.ext
  omega

lemma V_partner {n k : ℕ} (hk : 2 * k ≤ n) (v : Fin (2 * n)) : ∃ w, (V n k).Adj v w := by
  have hv := v.isLt
  have : ∃ w < 2 * n, vE n k v.val w ∨ vE n k w v.val := by
    by_cases h0 : v.val = 0
    · rw [h0]
      by_cases h : 4 * k = 2 * n
      · obtain ⟨i, hi⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        exact ⟨4 * i + 1, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
      · obtain ⟨i, hi⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
        exact ⟨2 * i + 1, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
    by_cases h : v.val ≤ 4 * k
    · obtain ⟨i, r, hr, hr', hi⟩ : ∃ i r, 1 ≤ r ∧ r ≤ 4 ∧ v.val = 4 * i + r := by
        obtain ⟨u, hu⟩ : ∃ u, v.val = u + 1 := ⟨v.val - 1, by omega⟩
        exact ⟨u / 4, u % 4 + 1, by omega, by omega, by omega⟩
      rw [hi]
      have h4 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases h4 with rfl | rfl | rfl | rfl
      · by_cases h5 : 4 * i + 4 = 2 * n
        · exact ⟨0, by omega, Or.inl (Or.inl ⟨by omega, by omega, by omega⟩)⟩
        · exact ⟨4 * i + 4, by omega, Or.inl (Or.inl ⟨by omega, by omega, by omega⟩)⟩
      · exact ⟨4 * i + 3, by omega, Or.inl (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
      · exact ⟨4 * i + 2, by omega, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩
      · exact ⟨4 * i + 1, by omega, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
    · obtain ⟨i, r, hr, hr', hi⟩ : ∃ i r, 1 ≤ r ∧ r ≤ 2 ∧ v.val = 2 * i + r := by
        obtain ⟨u, hu⟩ : ∃ u, v.val = u + 1 := ⟨v.val - 1, by omega⟩
        exact ⟨u / 2, u % 2 + 1, by omega, by omega, by omega⟩
      rw [hi]
      have h4 : r = 1 ∨ r = 2 := by omega
      rcases h4 with rfl | rfl
      · by_cases h5 : 2 * i + 2 = 2 * n
        · exact ⟨0, by omega, Or.inl (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
        · exact ⟨2 * i + 2, by omega, Or.inl (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
      · exact ⟨2 * i + 1, by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
  obtain ⟨w, hw, h⟩ := this
  exact ⟨⟨w, hw⟩, h⟩

lemma V_isPM {n k : ℕ} (hk : 2 * k ≤ n) : IsPM (V n k) := by
  intro v
  have hv := v.isLt
  have hex := V_partner hk v
  obtain ⟨w, hw⟩ := hex
  refine ⟨w, hw, fun u hu => ?_⟩
  simp only [V, vE] at hw hu
  apply Fin.ext
  have := w.isLt
  have := u.isLt
  rcases hw with hw | hw <;> rcases hu with hu | hu <;> omega

lemma U_plane {n k : ℕ} : Plane (labelX n) (U n k) := by
  rintro a b c d h1 h2 ⟨-, -, h3⟩
  simp only [U, uE, Sep] at h1 h2 h3
  rcases h1 with (h1 | h1 | h1) | (h1 | h1 | h1) <;>
    rcases h2 with (h2 | h2 | h2) | (h2 | h2 | h2) <;> omega

lemma V_plane {n k : ℕ} : Plane (labelX n) (V n k) := by
  rintro a b c d h1 h2 ⟨-, -, h3⟩
  have := a.isLt
  have := b.isLt
  have := c.isLt
  have := d.isLt
  simp only [V, vE, Sep] at h1 h2 h3
  rcases h1 with (⟨h1, h1', h | h⟩ | h | ⟨h1, h1', h | h⟩) |
      (⟨h1, h1', h | h⟩ | h | ⟨h1, h1', h | h⟩) <;>
    rcases h2 with (⟨h2, h2', g | g⟩ | g | ⟨h2, h2', g | g⟩) |
      (⟨h2, h2', g | g⟩ | g | ⟨h2, h2', g | g⟩) <;> omega

/-- `U` as a vertex of the graph of matchings. -/
def UM (n k : ℕ) (hk : 2 * k ≤ n) : Matching (labelX n) := ⟨U n k, U_isPM hk, U_plane⟩

/-- `V` as a vertex of the graph of matchings. -/
def VM (n k : ℕ) (hk : 2 * k ≤ n) : Matching (labelX n) := ⟨V n k, V_isPM hk, V_plane⟩

/-! ## What is used of a spanning path -/

lemma path_facts {W : Type*} [Nonempty W] {H : SimpleGraph W} (h : IsSpanningPath H) :
    ∃ e₁ e₂ : W, (∀ v, v ≠ e₁ → v ≠ e₂ → ∃ x y, x ≠ y ∧ H.Adj v x ∧ H.Adj v y) ∧
      (∀ v x y z, H.Adj v x → H.Adj v y → H.Adj v z → x = y ∨ x = z ∨ y = z) ∧
      ∀ a b c d, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → a = c ∨ b = d := by
  obtain ⟨m, ⟨φ⟩⟩ := h
  have hm : 0 < m := by
    obtain ⟨v⟩ := ‹Nonempty W›
    exact (φ.symm v).pos
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hadj : ∀ v w, H.Adj v w ↔
      (φ.symm v).val + 1 = (φ.symm w).val ∨ (φ.symm w).val + 1 = (φ.symm v).val := by
    intro v w
    rw [← pathGraph_adj, φ.symm.map_adj_iff]
  have hinj : ∀ v w, (φ.symm v).val = (φ.symm w).val → v = w := fun v w h =>
    φ.symm.injective (Fin.ext h)
  refine ⟨φ ⟨0, hm⟩, φ ⟨m, by omega⟩, ?_, ?_, ?_⟩
  · intro v h1 h2
    have h1' : (φ.symm v).val ≠ 0 := fun h => h1 (by
      apply hinj; simpa using h)
    have h2' : (φ.symm v).val ≠ m := fun h => h2 (by
      apply hinj; simpa using h)
    have hlt := (φ.symm v).isLt
    obtain ⟨u, hu⟩ : ∃ u, (φ.symm v).val = u + 1 := ⟨(φ.symm v).val - 1, by omega⟩
    refine ⟨φ ⟨u, by omega⟩, φ ⟨u + 2, by omega⟩, ?_, ?_, ?_⟩
    · intro h
      have := congrArg Fin.val (φ.injective h)
      simp only at this
      omega
    · rw [hadj]; simp only [RelIso.symm_apply_apply]; omega
    · rw [hadj]; simp only [RelIso.symm_apply_apply]; omega
  · intro v x y z h1 h2 h3
    rw [hadj] at h1 h2 h3
    have : (φ.symm x).val = (φ.symm y).val ∨ (φ.symm x).val = (φ.symm z).val ∨
        (φ.symm y).val = (φ.symm z).val := by omega
    exact this.imp (hinj _ _) (Or.imp (hinj _ _) (hinj _ _))
  · intro a b c d h1 h2 h3 h4
    rw [hadj] at h1 h2 h3 h4
    have : (φ.symm a).val = (φ.symm c).val ∨ (φ.symm b).val = (φ.symm d).val := by omega
    exact this.imp (hinj _ _) (hinj _ _)

/-! ## One block -/

/-- The labels `4i, ..., 4i+4` of the block `i`, the last one modulo `2n`. -/
structure Block (n k i : ℕ) (a : Fin 5 → Fin (2 * n)) : Prop where
  lt : i < k
  h0 : (a 0).val = 4 * i
  h1 : (a 1).val = 4 * i + 1
  h2 : (a 2).val = 4 * i + 2
  h3 : (a 3).val = 4 * i + 3
  h4 : (a 4).val = 4 * i + 4 ∨ (4 * i + 4 = 2 * n ∧ (a 4).val = 0)

lemma exists_block {n k i : ℕ} (hk : 2 * k ≤ n) (hi : i < k) : ∃ a, Block n k i a := by
  by_cases h : 4 * i + 4 = 2 * n
  · exact ⟨![⟨4 * i, by omega⟩, ⟨4 * i + 1, by omega⟩, ⟨4 * i + 2, by omega⟩,
      ⟨4 * i + 3, by omega⟩, ⟨0, by omega⟩], hi, rfl, rfl, rfl, rfl, Or.inr ⟨h, rfl⟩⟩
  · exact ⟨![⟨4 * i, by omega⟩, ⟨4 * i + 1, by omega⟩, ⟨4 * i + 2, by omega⟩,
      ⟨4 * i + 3, by omega⟩, ⟨4 * i + 4, by omega⟩], hi, rfl, rfl, rfl, rfl, Or.inl rfl⟩

section Block

variable {n k i : ℕ} {a : Fin 5 → Fin (2 * n)} {H : SimpleGraph (Fin (2 * n))}

/-- Neighbours of `4i+1` in a graph disjoint compatible to `U`. -/
lemma nbr_U1 (B : Block n k i a) (hH : DisjComp (labelX n) H (U n k)) {w : Fin (2 * n)}
    (hw : H.Adj (a 1) w) : w = a 0 ∨ w = a 3 := by
  obtain ⟨hi, h0, h1, h2, h3, -⟩ := B
  have e1 : (U n k).Adj (a 0) (a 3) := Or.inl (Or.inl ⟨by omega, by omega, by omega⟩)
  have e2 : (U n k).Adj (a 1) (a 2) := Or.inl (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  have n1 := hH.2 _ _ _ _ hw e1
  have n2 : w ≠ a 2 := fun h => hH.1 _ _ hw (h ▸ e2)
  have n3 := hw.ne
  by_contra hc
  simp only [not_or, ne_eq, Fin.ext_iff] at n2 n3 hc
  have hwl := w.isLt
  refine n1 ⟨fun h => ?_, fun h => ?_, ?_⟩
  · simp only [HullEdge] at h
    omega
  · simp only [HullEdge] at h
    omega
  · simp only [Sep]
    omega

/-- Neighbours of `4i+2` in a graph disjoint compatible to `U`. -/
lemma nbr_U2 (B : Block n k i a) (hH : DisjComp (labelX n) H (U n k)) {w : Fin (2 * n)}
    (hw : H.Adj (a 2) w) : w = a 0 ∨ w = a 3 ∨ w = a 4 := by
  obtain ⟨hi, h0, h1, h2, h3, h4⟩ := B
  have e1 : (U n k).Adj (a 0) (a 3) := Or.inl (Or.inl ⟨by omega, by omega, by omega⟩)
  have e2 : (U n k).Adj (a 2) (a 1) := Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  have n1 := hH.2 _ _ _ _ hw e1
  have n2 : w ≠ a 1 := fun h => hH.1 _ _ hw (h ▸ e2)
  have n3 := hw.ne
  by_contra hc
  simp only [not_or, ne_eq, Fin.ext_iff] at n2 n3 hc
  have hwl := w.isLt
  refine n1 ⟨fun h => ?_, fun h => ?_, ?_⟩
  · simp only [HullEdge] at h
    omega
  · simp only [HullEdge] at h
    omega
  · simp only [Sep]
    omega

/-- Neighbours of `4i+3` in a graph disjoint compatible to `V`. -/
lemma nbr_V3 (B : Block n k i a) (hH : DisjComp (labelX n) H (V n k)) {w : Fin (2 * n)}
    (hw : H.Adj (a 3) w) : w = a 1 ∨ w = a 4 := by
  obtain ⟨hi, h0, h1, h2, h3, h4⟩ := B
  have e1 : (V n k).Adj (a 1) (a 4) := Or.inl (Or.inl ⟨by omega, by omega, by omega⟩)
  have e2 : (V n k).Adj (a 3) (a 2) := Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  have n1 := hH.2 _ _ _ _ hw e1
  have n2 : w ≠ a 2 := fun h => hH.1 _ _ hw (h ▸ e2)
  have n3 := hw.ne
  by_contra hc
  simp only [not_or, ne_eq, Fin.ext_iff] at n2 n3 hc
  have hwl := w.isLt
  refine n1 ⟨fun h => ?_, fun h => ?_, ?_⟩
  · simp only [HullEdge] at h
    omega
  · simp only [HullEdge] at h
    omega
  · simp only [Sep]
    omega

/-- Neighbours of `4i+2` in a graph disjoint compatible to `V`. -/
lemma nbr_V2 (B : Block n k i a) (hH : DisjComp (labelX n) H (V n k)) {w : Fin (2 * n)}
    (hw : H.Adj (a 2) w) : w = a 1 ∨ w = a 4 ∨ w = a 0 := by
  obtain ⟨hi, h0, h1, h2, h3, h4⟩ := B
  have e1 : (V n k).Adj (a 1) (a 4) := Or.inl (Or.inl ⟨by omega, by omega, by omega⟩)
  have e2 : (V n k).Adj (a 2) (a 3) := Or.inl (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  have n1 := hH.2 _ _ _ _ hw e1
  have n2 : w ≠ a 3 := fun h => hH.1 _ _ hw (h ▸ e2)
  have n3 := hw.ne
  by_contra hc
  simp only [not_or, ne_eq, Fin.ext_iff] at n2 n3 hc
  have hwl := w.isLt
  refine n1 ⟨fun h => ?_, fun h => ?_, ?_⟩
  · simp only [HullEdge] at h
    omega
  · simp only [HullEdge] at h
    omega
  · simp only [Sep]
    omega

/-- A vertex with two neighbours, all in `{x, y}`, has both. -/
lemma both_of_two {W : Type*} {G : SimpleGraph W} {v x y : W}
    (h : ∃ s t, s ≠ t ∧ G.Adj v s ∧ G.Adj v t) (hn : ∀ w, G.Adj v w → w = x ∨ w = y) :
    G.Adj v x ∧ G.Adj v y := by
  obtain ⟨s, t, hst, hs, ht⟩ := h
  rcases hn s hs with rfl | rfl <;> rcases hn t ht with rfl | rfl
  · exact absurd rfl hst
  · exact ⟨hs, ht⟩
  · exact ⟨ht, hs⟩
  · exact absurd rfl hst

/-- The path at a block without ends at `4i+1`, `4i+2`, on the side of `U`. -/
lemma block_U (B : Block n k i a) (hH : DisjComp (labelX n) H (U n k))
    (hC : ∀ a b c d, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → a = c ∨ b = d)
    (h1 : ∃ s t, s ≠ t ∧ H.Adj (a 1) s ∧ H.Adj (a 1) t)
    (h2 : ∃ s t, s ≠ t ∧ H.Adj (a 2) s ∧ H.Adj (a 2) t) :
    H.Adj (a 0) (a 1) ∧ H.Adj (a 1) (a 3) ∧ H.Adj (a 2) (a 4) := by
  obtain ⟨g1, g2⟩ := both_of_two h1 fun w => nbr_U1 B hH
  refine ⟨g1.symm, g2, ?_⟩
  by_contra hno
  obtain ⟨g3, g4⟩ := both_of_two h2 (x := a 0) (y := a 3) fun w hw => by
    rcases nbr_U2 B hH hw with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hw) hno
  obtain ⟨-, e0, e1, e2, e3, -⟩ := B
  rcases hC _ _ _ _ g1.symm g2 g4.symm g3 with h | h <;> rw [Fin.ext_iff] at h <;> omega

/-- The path at a block without ends at `4i+2`, `4i+3`, on the side of `V`. -/
lemma block_V (B : Block n k i a) (hH : DisjComp (labelX n) H (V n k))
    (hC : ∀ a b c d, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a → a = c ∨ b = d)
    (h3 : ∃ s t, s ≠ t ∧ H.Adj (a 3) s ∧ H.Adj (a 3) t)
    (h2 : ∃ s t, s ≠ t ∧ H.Adj (a 2) s ∧ H.Adj (a 2) t) :
    H.Adj (a 1) (a 3) ∧ H.Adj (a 3) (a 4) ∧ H.Adj (a 0) (a 2) := by
  obtain ⟨g1, g2⟩ := both_of_two h3 fun w => nbr_V3 B hH
  refine ⟨g1.symm, g2, ?_⟩
  by_contra hno
  obtain ⟨g3, g4⟩ := both_of_two h2 (x := a 1) (y := a 4) fun w hw => by
    rcases nbr_V2 B hH hw with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd (h ▸ hw).symm hno
  obtain ⟨-, e0, e1, e2, e3, e4⟩ := B
  rcases hC _ _ _ _ g1.symm g2 g4.symm g3 with h | h <;> rw [Fin.ext_iff] at h <;> omega

end Block

/-! ## The choice of the middle block -/

/-- `j` is the block before `i`; the blocks are cyclic when `n = 2k`. -/
def Before (n k j i : ℕ) : Prop := i = j + 1 ∨ (n = 2 * k ∧ j + 1 = k ∧ i = 0)

/-- With enough blocks some three consecutive ones avoid the ends of both paths. -/
lemma exists_middle {n k : ℕ} (hk : (n = 2 * k ∧ 9 ≤ k) ∨ 11 ≤ k) (e₁ e₂ f₁ f₂ : ℕ) :
    ∃ j i l, j < k ∧ i < k ∧ l < k ∧ Before n k j i ∧ Before n k i l ∧
      (e₁ ≠ j ∧ e₁ ≠ i) ∧ (e₂ ≠ j ∧ e₂ ≠ i) ∧ (f₁ ≠ i ∧ f₁ ≠ l) ∧ (f₂ ≠ i ∧ f₂ ≠ l) := by
  have pick : ∀ (S : Finset ℕ) (L : List ℕ), L.length < S.card → ∃ i ∈ S, i ∉ L := by
    intro S L h
    obtain ⟨i, h1, h2⟩ := Finset.exists_mem_notMem_of_card_lt_card
      ((List.toFinset_card_le L).trans_lt h)
    exact ⟨i, h1, fun h => h2 (List.mem_toFinset.mpr h)⟩
  rcases hk with ⟨hn, hk⟩ | hk
  · let nx : ℕ → ℕ := fun e => if e + 1 = k then 0 else e + 1
    let pv : ℕ → ℕ := fun e => if e = 0 then k - 1 else e - 1
    obtain ⟨i, h1, h2⟩ := pick (Finset.range k) [e₁, nx e₁, e₂, nx e₂, f₁, pv f₁, f₂, pv f₂]
      (by simp; omega)
    rw [Finset.mem_range] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h2
    refine ⟨pv i, i, nx i, ?_, h1, ?_, ?_, ?_, ⟨?_, Ne.symm g1⟩, ⟨?_, Ne.symm g3⟩,
      ⟨Ne.symm g5, ?_⟩, ⟨Ne.symm g7, ?_⟩⟩ <;>
    · simp only [nx, pv, Before] at g2 g4 g6 g8 ⊢
      split_ifs at * <;> omega
  · obtain ⟨i, h1, h2⟩ := pick (Finset.Icc 1 (k - 2))
      [e₁, e₁ + 1, e₂, e₂ + 1, f₁, f₁ - 1, f₂, f₂ - 1] (by simp; omega)
    rw [Finset.mem_Icc] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h2
    refine ⟨i - 1, i, i + 1, by omega, by omega, by omega, Or.inl (by omega), Or.inl rfl, ?_⟩
    omega

/-! ## No matching between `U` and `V` -/

theorem no_bridge {n k : ℕ} (hkn : 2 * k ≤ n) (hk : (n = 2 * k ∧ 9 ≤ k) ∨ 11 ≤ k)
    (Y : Matching (labelX n)) (H₁ H₂ : SimpleGraph (Fin (2 * n))) (hp1 : IsSpanningPath H₁)
    (hp2 : IsSpanningPath H₂) (hU : DisjComp (labelX n) H₁ (U n k))
    (hY1 : DisjComp (labelX n) H₁ Y.1) (hY2 : DisjComp (labelX n) H₂ Y.1)
    (hV : DisjComp (labelX n) H₂ (V n k)) : False := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨e₁, e₂, p1, p2, p3⟩ := path_facts hp1
  obtain ⟨f₁, f₂, q1, q2, q3⟩ := path_facts hp2
  obtain ⟨j, i, l, hj, hi, hl, hji, hil, he1, he2, hf1, hf2⟩ :=
    exists_middle hk (e₁.val / 4) (e₂.val / 4) (f₁.val / 4) (f₂.val / 4)
  obtain ⟨b, B⟩ := exists_block hkn hj
  obtain ⟨a, A⟩ := exists_block hkn hi
  obtain ⟨c, C⟩ := exists_block hkn hl
  have hba : b 4 = a 0 := by
    apply Fin.ext
    have h1 := B.h4
    have h2 := A.h0
    have h3 := (b 4).isLt
    simp only [Before] at hji
    omega
  have hac : a 4 = c 0 := by
    apply Fin.ext
    have h1 := A.h4
    have h2 := C.h0
    have h3 := (a 4).isLt
    simp only [Before] at hil
    omega
  have two1 : ∀ v : Fin (2 * n), v.val / 4 ≠ e₁.val / 4 → v.val / 4 ≠ e₂.val / 4 →
      ∃ s t, s ≠ t ∧ H₁.Adj v s ∧ H₁.Adj v t := fun v h1 h2 =>
    p1 v (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
  have two2 : ∀ v : Fin (2 * n), v.val / 4 ≠ f₁.val / 4 → v.val / 4 ≠ f₂.val / 4 →
      ∃ s t, s ≠ t ∧ H₂.Adj v s ∧ H₂.Adj v t := fun v h1 h2 =>
    q1 v (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))
  have A1 := A.h1
  have A2 := A.h2
  have A3 := A.h3
  have A0 := A.h0
  have A4 := A.h4
  have B1 := B.h1
  have B2 := B.h2
  have C2 := C.h2
  have C3 := C.h3
  have C0 := C.h0
  obtain ⟨-, -, b24⟩ := block_U B hU p3 (two1 _ (by omega) (by omega)) (two1 _ (by omega) (by omega))
  have a2one := two1 (a 2) (by omega) (by omega)
  have a2two := two2 (a 2) (by omega) (by omega)
  obtain ⟨a01, a13, a24⟩ := block_U A hU p3 (two1 _ (by omega) (by omega)) a2one
  obtain ⟨-, a34, a02⟩ := block_V A hV q3 (two2 _ (by omega) (by omega)) a2two
  obtain ⟨-, -, c02⟩ := block_V C hV q3 (two2 _ (by omega) (by omega)) (two2 _ (by omega) (by omega))
  rw [hba] at b24
  rw [← hac] at c02
  -- the partner of `4i+2` in `Y`
  obtain ⟨w, hw, -⟩ := Y.2.1 (a 2)
  have hw' : w = a 1 ∨ w = a 3 := by
    have n1 := hY1.2 _ _ _ _ a13 hw
    have n2 : w ≠ a 4 := fun h => hY1.1 _ _ a24 (h ▸ hw)
    have n3 : w ≠ a 0 := fun h => hY2.1 _ _ a02 (h ▸ hw).symm
    have n4 := hw.ne
    have n5 := w.isLt
    by_contra hc
    simp only [not_or, ne_eq, Fin.ext_iff] at n2 n3 n4 hc
    refine n1 ⟨fun h => ?_, fun h => ?_, ?_⟩
    · simp only [HullEdge] at h
      omega
    · simp only [HullEdge] at h
      omega
    · simp only [Sep]
      omega
  rcases hw' with rfl | rfl
  · obtain ⟨-, g⟩ := both_of_two a2two (x := a 0) (y := a 4) fun u hu => by
      rcases nbr_V2 A hV hu with h | h | h
      · exact absurd hw (hY2.1 _ _ (h ▸ hu))
      · exact Or.inr h
      · exact Or.inl h
    simp only [Before] at hil
    rcases q2 _ _ _ _ g.symm a34.symm c02 with h | h | h <;> rw [Fin.ext_iff] at h <;> omega
  · obtain ⟨g, -⟩ := both_of_two a2one (x := a 0) (y := a 4) fun u hu => by
      rcases nbr_U2 A hU hu with h | h | h
      · exact Or.inl h
      · exact absurd hw (hY1.1 _ _ (h ▸ hu))
      · exact Or.inr h
    simp only [Before] at hji
    rcases p2 _ _ _ _ a01 g.symm b24.symm with h | h | h <;> rw [Fin.ext_iff] at h <;> omega

lemma three_le_edist {W : Type*} {G : SimpleGraph W} {A B : W} (h0 : A ≠ B) (h1 : ¬ G.Adj A B)
    (h2 : ∀ Y, G.Adj A Y → ¬ G.Adj Y B) : 3 ≤ G.edist A B := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hlt)
  rw [← hp] at hlt
  have hlen : p.length < 3 := by exact_mod_cast hlt
  cases p with
  | nil => exact h0 rfl
  | cons g1 q =>
    cases q with
    | nil => exact h1 g1
    | cons g2 r =>
      cases r with
      | nil => exact h2 _ g1 g2
      | cons g3 r => simp only [Walk.length_cons] at hlen; omega

/-- In the graph of the plane spanning paths of the double circle (label model) the matchings `U`
and `V` with `k` blocks have distance at least 3, for `n = 2k` and `k ≥ 9`, and for `k ≥ 11`. -/
theorem doubleCircle_edist_ge_three {n k : ℕ} (hkn : 2 * k ≤ n)
    (hk : (n = 2 * k ∧ 9 ≤ k) ∨ 11 ≤ k) :
    3 ≤ (DCG (labelX n) IsSpanningPath).edist (UM n k hkn) (VM n k hkn) := by
  apply three_le_edist
  · intro h
    have h1 : U n k = V n k := congrArg Subtype.val h
    have h2 : (U n k).Adj ⟨0, by omega⟩ ⟨3, by omega⟩ :=
      Or.inl (Or.inl ⟨by change 0 < 4 * k; omega, rfl, rfl⟩)
    rw [h1] at h2
    simp only [V, vE] at h2
    omega
  · rintro ⟨-, H, s1, -, s2, s3⟩
    exact no_bridge hkn hk (VM n k hkn) H H s1 s1 s2 s3 s3 s3
  · rintro Y ⟨-, H₁, s1, -, s2, s3⟩ ⟨-, H₂, t1, -, t2, t3⟩
    exact no_bridge hkn hk Y H₁ H₂ s1 t1 s2 s3 t2 t3

/-- For `n = 18`, `n = 20` and every `n ≥ 22` two matchings of the double circle on `2n` points
(label model) have distance at least 3 (possibly infinite) in the graph of the spanning paths. -/
theorem doubleCircle_dist_ge_three (n : ℕ) (hn : n = 18 ∨ n = 20 ∨ 22 ≤ n) :
    ∃ M N : Matching (labelX n), 3 ≤ (DCG (labelX n) IsSpanningPath).edist M N :=
  ⟨UM n (n / 2) (by omega), VM n (n / 2) (by omega),
    doubleCircle_edist_ge_three (by omega) (by omega)⟩

/-! ## The double circle in the plane -/

/-- Twice the signed area of the triangle `a b c`; positive iff `a, b, c` is counterclockwise. -/
def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The segments `ab` and `cd` cross: each line separates the ends of the other segment. -/
def Cross (a b c d : ℝ × ℝ) : Prop :=
  orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0

/-- The crossing relation of the labels of a point set `P`: `ab` and `cd` cross. -/
def crossing {V : Type*} (P : V → ℝ × ℝ) : V → V → V → V → Prop :=
  fun a b c d => Cross (P a) (P b) (P c) (P d)

/-- `a`, `b`, `c` are the labels of `p_j`, `q_j`, `p_(j+1)` for some `j`. -/
def Tri (n : ℕ) (a b c : Fin (2 * n)) : Prop :=
  a.val % 2 = 0 ∧ b.val = a.val + 1 ∧ (c.val = a.val + 2 ∨ (a.val + 2 = 2 * n ∧ c.val = 0))

/-- `P` is a double circle on `2n` points in counterclockwise order: the point with the label `2j` is
the hull point `p_j`, the point with the label `2j+1` is the inner point `q_j`. The hull points are
the vertices of a convex polygon, the inner points are inside it, and all points other than `p_j`,
`q_j`, `p_(j+1)` are strictly on the inner side of the lines `p_j q_j` and `q_j p_(j+1)`. -/
structure IsDoubleCircle (n : ℕ) (P : Fin (2 * n) → ℝ × ℝ) : Prop where
  three_le : 3 ≤ n
  hull : ∀ i j k : Fin (2 * n), i.val % 2 = 0 → j.val % 2 = 0 → k.val % 2 = 0 → i < j → j < k →
    0 < orient (P i) (P j) (P k)
  inside : ∀ a b c z, Tri n a b c → z.val % 2 = 1 → 0 < orient (P a) (P c) (P z)
  outer : ∀ a b c z, Tri n a b c → z ≠ a → z ≠ b → z ≠ c →
    0 < orient (P a) (P b) (P z) ∧ 0 < orient (P b) (P c) (P z)

lemma orient_cyc (a b c : ℝ × ℝ) : orient b c a = orient a b c := by simp only [orient]; ring

lemma orient_anti (a b c : ℝ × ℝ) : orient b a c = -orient a b c := by simp only [orient]; ring

/-- `i, j, k` are different and in cyclic order. -/
def Cy (i j k : ℕ) : Prop := (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j)

/-- `i, j, k` is, up to rotation, a triple `p_j`, `q_j`, `p_(j+1)`. -/
def Tri3 (n : ℕ) (i j k : Fin (2 * n)) : Prop := Tri n i j k ∨ Tri n j k i ∨ Tri n k i j

section Geometry

variable {n : ℕ} {P : Fin (2 * n) → ℝ × ℝ}

lemma inside_all (hP : IsDoubleCircle n P) {a b c z : Fin (2 * n)} (h : Tri n a b c) (h1 : z ≠ a)
    (h2 : z ≠ c) : 0 < orient (P a) (P c) (P z) := by
  rcases Nat.mod_two_eq_zero_or_one z.val with hz | hz
  · obtain ⟨g1, g2, g3⟩ := h
    simp only [ne_eq, Fin.ext_iff] at h1 h2
    have := z.isLt
    have := a.isLt
    rcases g3 with g3 | ⟨g3, g4⟩
    · rcases Nat.lt_or_gt_of_ne h1 with h | h
      · rw [orient_cyc (P z) (P a) (P c)]
        exact hP.hull z a c hz g1 (by omega) h (by rw [Fin.lt_def]; omega)
      · exact hP.hull a c z g1 (by omega) hz (by rw [Fin.lt_def]; omega) (by rw [Fin.lt_def]; omega)
    · rw [← orient_cyc (P a) (P c) (P z)]
      exact hP.hull c z a (by omega) hz g1 (by rw [Fin.lt_def]; omega) (by rw [Fin.lt_def]; omega)
  · exact hP.inside a b c z h hz

/-- Every triple in cyclic order is counterclockwise, except the triples `p_j`, `q_j`, `p_(j+1)`. -/
lemma orient_pos (hP : IsDoubleCircle n P) : ∀ (m : ℕ) (i j k : Fin (2 * n)),
    i.val % 2 + j.val % 2 + k.val % 2 ≤ m → Cy i.val j.val k.val → ¬ Tri3 n i j k →
    0 < orient (P i) (P j) (P k) := by
  intro m
  induction m with
  | zero =>
    intro i j k hm hc _
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hP.hull i j k (by omega) (by omega) (by omega) h1 h2
    · rw [← orient_cyc (P i) (P j) (P k)]
      exact hP.hull j k i (by omega) (by omega) (by omega) h1 h2
    · rw [orient_cyc (P k) (P i) (P j)]
      exact hP.hull k i j (by omega) (by omega) (by omega) h1 h2
  | succ m ih =>
    have first : ∀ i j k : Fin (2 * n), i.val % 2 = 1 → i.val % 2 + j.val % 2 + k.val % 2 ≤ m + 1 →
        Cy i.val j.val k.val → ¬ Tri3 n i j k → 0 < orient (P i) (P j) (P k) := by
      intro i j k hi hm hc ht
      have hi' := i.isLt
      have hj' := j.isLt
      have hk' := k.isLt
      obtain ⟨u, hu⟩ : ∃ u, i.val = u + 1 := ⟨i.val - 1, by omega⟩
      obtain ⟨a, ha⟩ : ∃ a : Fin (2 * n), a.val = u := ⟨⟨u, by omega⟩, rfl⟩
      obtain ⟨c, hac⟩ : ∃ c : Fin (2 * n),
          c.val = a.val + 2 ∨ (a.val + 2 = 2 * n ∧ c.val = 0) := by
        by_cases h : a.val + 2 = 2 * n
        · exact ⟨⟨0, by omega⟩, Or.inr ⟨h, rfl⟩⟩
        · exact ⟨⟨a.val + 2, by omega⟩, Or.inl rfl⟩
      have T : Tri n a i c := ⟨by omega, by omega, hac⟩
      have hji : j ≠ i := by rw [ne_eq, Fin.ext_iff]; simp only [Cy] at hc; omega
      have hki : k ≠ i := by rw [ne_eq, Fin.ext_iff]; simp only [Cy] at hc; omega
      have hja : j ≠ a := by rw [ne_eq, Fin.ext_iff]; simp only [Cy] at hc; omega
      have hkc : k ≠ c := by rw [ne_eq, Fin.ext_iff]; simp only [Cy] at hc; omega
      by_cases hka : k = a
      · subst hka
        have hjc : j ≠ c := fun h => ht (Or.inr (Or.inr (h ▸ T)))
        rw [orient_cyc (P k) (P i) (P j)]
        exact (hP.outer _ _ _ j T hja hji hjc).1
      by_cases hjc : j = c
      · subst hjc
        exact (hP.outer _ _ _ k T hka hki hkc).2
      have e1 := (hP.outer _ _ _ j T hja hji hjc).1
      have e2 := (hP.outer _ _ _ j T hja hji hjc).2
      have e3 := inside_all hP T hja hjc
      simp only [ne_eq, Fin.ext_iff] at hji hki hja hkc hka hjc
      by_cases t1 : Tri n j k a
      · have g := (hP.outer _ _ _ i t1 (by rw [ne_eq, Fin.ext_iff]; omega)
          (by rw [ne_eq, Fin.ext_iff]; omega) (by rw [ne_eq, Fin.ext_iff]; omega)).1
        rwa [orient_cyc (P i) (P j) (P k)] at g
      by_cases t2 : Tri n c j k
      · have g := (hP.outer _ _ _ i t2 (by rw [ne_eq, Fin.ext_iff]; omega)
          (by rw [ne_eq, Fin.ext_iff]; omega) (by rw [ne_eq, Fin.ext_iff]; omega)).2
        rwa [orient_cyc (P i) (P j) (P k)] at g
      have g1 : 0 < orient (P a) (P j) (P k) := by
        refine ih a j k (by omega) (by simp only [Cy] at hc ⊢; omega) ?_
        rintro (h | h | h)
        · have := h.2.1; omega
        · exact t1 h
        · have := h.1; have := h.2.1; omega
      have g2 : 0 < orient (P c) (P j) (P k) := by
        refine ih c j k (by omega) (by simp only [Cy] at hc ⊢; omega) ?_
        rintro (h | h | h)
        · exact t2 h
        · have := h.2.1; have := h.2.2; omega
        · have := h.1; have := h.2.1; omega
      have key : orient (P i) (P j) (P k) * orient (P a) (P c) (P j) =
          orient (P a) (P j) (P k) * orient (P i) (P c) (P j) +
            orient (P c) (P j) (P k) * orient (P a) (P i) (P j) := by
        simp only [orient]; ring
      have g3 : 0 < orient (P i) (P j) (P k) * orient (P a) (P c) (P j) := by
        rw [key]; positivity
      exact (pos_iff_pos_of_mul_pos g3).mpr e3
    intro i j k hm hc ht
    by_cases hi : i.val % 2 = 1
    · exact first i j k hi hm hc ht
    by_cases hj : j.val % 2 = 1
    · rw [← orient_cyc (P i) (P j) (P k)]
      refine first j k i hj (by omega) (by simp only [Cy] at hc ⊢; omega) ?_
      rintro (h | h | h)
      · exact ht (Or.inr (Or.inl h))
      · exact ht (Or.inr (Or.inr h))
      · exact ht (Or.inl h)
    by_cases hk : k.val % 2 = 1
    · rw [orient_cyc (P k) (P i) (P j)]
      refine first k i j hk (by omega) (by simp only [Cy] at hc ⊢; omega) ?_
      rintro (h | h | h)
      · exact ht (Or.inr (Or.inr h))
      · exact ht (Or.inl h)
      · exact ht (Or.inr (Or.inl h))
    exact ih i j k (by omega) hc ht

/-- Two different points on the same side: the sign of the product. -/
lemma same_side (hP : IsDoubleCircle n P) {a b c d : Fin (2 * n)}
    (h1 : (Cy a.val b.val c.val ∧ Cy a.val b.val d.val) ∨ (Cy b.val a.val c.val ∧ Cy b.val a.val d.val))
    (t1 : ¬ Tri3 n a b c) (t2 : ¬ Tri3 n b a c) (t3 : ¬ Tri3 n a b d) (t4 : ¬ Tri3 n b a d) :
    0 < orient (P a) (P b) (P c) * orient (P a) (P b) (P d) := by
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact mul_pos (orient_pos hP _ _ _ _ le_rfl h1 t1) (orient_pos hP _ _ _ _ le_rfl h2 t3)
  · rw [orient_anti (P b) (P a) (P c), orient_anti (P b) (P a) (P d), neg_mul_neg]
    exact mul_pos (orient_pos hP _ _ _ _ le_rfl h1 t2) (orient_pos hP _ _ _ _ le_rfl h2 t4)

lemma other_side (hP : IsDoubleCircle n P) {a b c d : Fin (2 * n)}
    (h1 : (Cy a.val b.val c.val ∧ Cy b.val a.val d.val) ∨ (Cy b.val a.val c.val ∧ Cy a.val b.val d.val))
    (t1 : ¬ Tri3 n a b c) (t2 : ¬ Tri3 n b a c) (t3 : ¬ Tri3 n a b d) (t4 : ¬ Tri3 n b a d) :
    orient (P a) (P b) (P c) * orient (P a) (P b) (P d) < 0 := by
  rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [orient_anti (P b) (P a) (P d)]
    have := mul_pos (orient_pos hP _ _ _ _ le_rfl h1 t1) (orient_pos hP _ _ _ _ le_rfl h2 t4)
    linarith
  · rw [orient_anti (P b) (P a) (P c)]
    have := mul_pos (orient_pos hP _ _ _ _ le_rfl h1 t2) (orient_pos hP _ _ _ _ le_rfl h2 t3)
    linarith

/-- The line of a hull edge has all other points on one side. -/
lemma hull_same_side (hP : IsDoubleCircle n P) {a b c d : Fin (2 * n)} (h : HullEdge n a b)
    (h1 : c ≠ a) (h2 : c ≠ b) (h3 : d ≠ a) (h4 : d ≠ b) :
    0 < orient (P a) (P b) (P c) * orient (P a) (P b) (P d) := by
  have ha := a.isLt
  have hb := b.isLt
  obtain ⟨g1, g2, g3 | g3⟩ := h
  · have T : Tri n a ⟨a.val + 1, by omega⟩ b := ⟨g1, rfl, g3⟩
    exact mul_pos (inside_all hP T h1 h2) (inside_all hP T h3 h4)
  · have T : Tri n b ⟨b.val + 1, by omega⟩ a := ⟨g2, rfl, g3⟩
    rw [orient_anti (P b) (P a) (P c), orient_anti (P b) (P a) (P d), neg_mul_neg]
    exact mul_pos (inside_all hP T h2 h1) (inside_all hP T h4 h3)

lemma hullEdge_of_tri {a b c : Fin (2 * n)} (h : Tri n a b c) : HullEdge n a c ∧ HullEdge n c a := by
  obtain ⟨h1, h2, h3⟩ := h
  have := a.isLt
  have h4 : c.val % 2 = 0 := by omega
  exact ⟨⟨h1, h4, Or.inl h3⟩, ⟨h4, h1, Or.inr h3⟩⟩

/-- An exceptional triple `a, b, c` in which `ab` is no hull edge: `ab` is a side, and `c` is the
other neighbour of its odd end. -/
lemma tri_side {a b c : Fin (2 * n)} (h : Tri3 n a b c ∨ Tri3 n b a c) (hab : ¬ HullEdge n a b) :
    (Tri n a b c ∨ Tri n c b a) ∨ (Tri n b a c ∨ Tri n c a b) := by
  rcases h with (h | h | h) | (h | h | h)
  · exact Or.inl (Or.inl h)
  · exact absurd (hullEdge_of_tri h).2 hab
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact absurd (hullEdge_of_tri h).1 hab
  · exact Or.inl (Or.inr h)

/-- Two disjoint pairs do not interleave. -/
def Apart (a b c d : ℕ) : Prop := ¬ (Sep a b c d ∨ Sep a b d c)

lemma cy_of_apart {a b c d : ℕ} (h : Apart a b c d) (h0 : a ≠ b) (h1 : a ≠ c) (h2 : a ≠ d)
    (h3 : b ≠ c) (h4 : b ≠ d) : (Cy a b c ∧ Cy a b d) ∨ (Cy b a c ∧ Cy b a d) := by
  simp only [Apart, Sep, Cy] at h ⊢
  rcases Nat.lt_or_gt_of_ne h0 with g0 | g0 <;> rcases Nat.lt_or_gt_of_ne h1 with g1 | g1 <;>
    rcases Nat.lt_or_gt_of_ne h2 with g2 | g2 <;> rcases Nat.lt_or_gt_of_ne h3 with g3 | g3 <;>
    rcases Nat.lt_or_gt_of_ne h4 with g4 | g4 <;> omega

lemma apart_swap {a b c d : ℕ} (h : Apart a b c d) (h0 : a ≠ b) (h1 : a ≠ c) (h2 : a ≠ d)
    (h3 : b ≠ c) (h4 : b ≠ d) (h5 : c ≠ d) : Apart c d a b := by
  simp only [Apart, Sep] at h ⊢
  omega

/-- If `a, b, c` is exceptional and `cd` does not interleave with `ab`, then `a` and `b` are on the
same side of the line `cd`. -/
lemma same_side_of_tri (hP : IsDoubleCircle n P) {a b c d : Fin (2 * n)} (hab : ¬ HullEdge n a b)
    (hcd : ¬ HullEdge n c d) (h0 : a ≠ b) (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d)
    (h5 : c ≠ d) (hs : Apart a.val b.val c.val d.val) (h : Tri3 n a b c ∨ Tri3 n b a c) :
    0 < orient (P c) (P d) (P a) * orient (P c) (P d) (P b) := by
  have hn := hP.three_le
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have T := tri_side h hab
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2 h3 h4 h5
  have no1 : ¬ (Tri3 n c d a ∨ Tri3 n d c a) := by
    intro h'
    have T' := tri_side h' hcd
    simp only [Tri] at T T'
    rcases T with (T | T) | (T | T) <;> rcases T' with (T' | T') | (T' | T') <;> omega
  have no2 : ¬ (Tri3 n c d b ∨ Tri3 n d c b) := by
    intro h'
    have T' := tri_side h' hcd
    simp only [Tri] at T T'
    rcases T with (T | T) | (T | T) <;> rcases T' with (T' | T') | (T' | T') <;> omega
  rw [not_or] at no1 no2
  exact same_side hP (cy_of_apart (apart_swap hs h0 h1 h2 h3 h4 h5) h5 (Ne.symm h1) (Ne.symm h3)
    (Ne.symm h2) (Ne.symm h4)) no1.1 no1.2 no2.1 no2.2

/-- Crossing pairs of the label model form no exceptional triple. -/
lemma no_tri {a b c d : Fin (2 * n)} (hab : ¬ HullEdge n a b)
    (hs : Sep a.val b.val c.val d.val ∨ Sep a.val b.val d.val c.val) :
    ¬ Tri3 n a b c ∧ ¬ Tri3 n b a c := by
  rw [← not_or]
  intro h
  have T := tri_side h hab
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [Tri, Sep] at T hs
  rcases T with (T | T) | (T | T) <;> omega

lemma sep_swap {a b c d : ℕ} (hs : Sep a b c d ∨ Sep a b d c) : Sep c d a b ∨ Sep c d b a := by
  simp only [Sep] at hs ⊢
  omega

lemma cy_of_sep {a b c d : ℕ} (hs : Sep a b c d ∨ Sep a b d c) :
    (Cy a b c ∧ Cy b a d) ∨ (Cy b a c ∧ Cy a b d) := by
  simp only [Sep, Cy] at hs ⊢
  omega

/-- **Crossings in a double circle.** Two segments cross iff neither is a hull edge and their ends
interleave. -/
theorem crossing_doubleCircle (hP : IsDoubleCircle n P) : crossing P = labelX n := by
  have z1 : ∀ a c : ℝ × ℝ, orient a a c = 0 := by intros; simp only [orient]; ring
  have z2 : ∀ a b : ℝ × ℝ, orient a b a = 0 := by intros; simp only [orient]; ring
  have z3 : ∀ a b : ℝ × ℝ, orient a b b = 0 := by intros; simp only [orient]; ring
  funext a b c d
  apply propext
  constructor
  · rintro ⟨x1, x2⟩
    have h0 : a ≠ b := by rintro rfl; rw [z1, zero_mul] at x1; exact lt_irrefl _ x1
    have h1 : a ≠ c := by rintro rfl; rw [z2, zero_mul] at x1; exact lt_irrefl _ x1
    have h2 : a ≠ d := by rintro rfl; rw [z2, mul_zero] at x1; exact lt_irrefl _ x1
    have h3 : b ≠ c := by rintro rfl; rw [z3, zero_mul] at x1; exact lt_irrefl _ x1
    have h4 : b ≠ d := by rintro rfl; rw [z3, mul_zero] at x1; exact lt_irrefl _ x1
    have h5 : c ≠ d := by rintro rfl; rw [z1, zero_mul] at x2; exact lt_irrefl _ x2
    have hab : ¬ HullEdge n a b := fun h =>
      lt_asymm x1 (hull_same_side hP h h1.symm h3.symm h2.symm h4.symm)
    have hcd : ¬ HullEdge n c d := fun h => lt_asymm x2 (hull_same_side hP h h1 h2 h3 h4)
    refine ⟨hab, hcd, ?_⟩
    by_contra hs
    have hs' : Apart a.val b.val d.val c.val := fun h => hs h.symm
    by_cases e1 : Tri3 n a b c ∨ Tri3 n b a c
    · exact lt_asymm x2 (same_side_of_tri hP hab hcd h0 h1 h2 h3 h4 h5 hs e1)
    by_cases e2 : Tri3 n a b d ∨ Tri3 n b a d
    · have hdc : ¬ HullEdge n d c := fun h => hcd ⟨h.2.1, h.1, h.2.2.symm⟩
      have := same_side_of_tri hP hab hdc h0 h2 h1 h4 h3 h5.symm hs' e2
      rw [orient_anti (P c) (P d) (P a), orient_anti (P c) (P d) (P b), neg_mul_neg] at this
      exact lt_asymm x2 this
    rw [not_or] at e1 e2
    refine lt_asymm x1 (same_side hP (cy_of_apart hs ?_ ?_ ?_ ?_ ?_) e1.1 e1.2 e2.1 e2.2) <;>
      rwa [ne_eq, ← Fin.ext_iff]
  · rintro ⟨hab, hcd, hs⟩
    have hs2 := sep_swap hs
    obtain ⟨t1, t2⟩ := no_tri hab hs
    obtain ⟨t3, t4⟩ := no_tri hab hs.symm
    obtain ⟨t5, t6⟩ := no_tri hcd hs2
    obtain ⟨t7, t8⟩ := no_tri hcd hs2.symm
    exact ⟨other_side hP (cy_of_sep hs) t1 t2 t3 t4, other_side hP (cy_of_sep hs2) t5 t6 t7 t8⟩

end Geometry

/-- For `n = 18`, `n = 20` and every `n ≥ 22`, every double circle on `2n` points in the plane has
two matchings at distance at least 3 (possibly infinite) in the graph of the plane spanning paths. -/
theorem doubleCircle_plane_dist_ge_three {n : ℕ} {P : Fin (2 * n) → ℝ × ℝ}
    (hP : IsDoubleCircle n P) (hn : n = 18 ∨ n = 20 ∨ 22 ≤ n) :
    ∃ M N : Matching (crossing P), 3 ≤ (DCG (crossing P) IsSpanningPath).edist M N := by
  rw [crossing_doubleCircle hP]
  exact doubleCircle_dist_ge_three n hn

/-! ## Double circles exist -/

section Existence

/-- A double circle on `2n` points: hull points `(j, j^2)`, inner points close to the middle of the
sides. -/
noncomputable def model (n : ℕ) (v : Fin (2 * n)) : ℝ × ℝ :=
  if v.val % 2 = 0 then (((v.val / 2 : ℕ) : ℝ), ((v.val / 2 : ℕ) : ℝ) ^ 2)
  else if v.val + 1 = 2 * n then (((n : ℝ) - 1) / 2, ((n : ℝ) - 1) ^ 2 / 2 - 1 / 8)
  else (((v.val / 2 : ℕ) : ℝ) + 1 / 2, ((v.val / 2 : ℕ) : ℝ) ^ 2 + ((v.val / 2 : ℕ) : ℝ) + 3 / 4)

lemma model_even {n : ℕ} {v : Fin (2 * n)} {j : ℕ} (h : v.val = 2 * j) :
    model n v = ((j : ℝ), (j : ℝ) ^ 2) := by
  have h1 : v.val % 2 = 0 := by omega
  have h2 : v.val / 2 = j := by omega
  rw [model, ite_eq_left h1, h2]

lemma model_odd {n : ℕ} {v : Fin (2 * n)} {j : ℕ} (h : v.val = 2 * j + 1) (hj : j + 1 < n) :
    model n v = ((j : ℝ) + 1 / 2, (j : ℝ) ^ 2 + j + 3 / 4) := by
  have h1 : ¬ v.val % 2 = 0 := by omega
  have h2 : v.val / 2 = j := by omega
  have h3 : ¬ v.val + 1 = 2 * n := by omega
  rw [model, ite_eq_right h1, ite_eq_right h3, h2]

lemma model_last {n m : ℕ} {v : Fin (2 * n)} (h : v.val = 2 * m + 1) (hm : m + 1 = n) :
    model n v = ((m : ℝ) / 2, (m : ℝ) ^ 2 / 2 - 1 / 8) := by
  have h1 : ¬ v.val % 2 = 0 := by omega
  have h3 : v.val + 1 = 2 * n := by omega
  have h4 : (n : ℝ) - 1 = m := by rw [← hm]; push_cast; ring
  rw [model, ite_eq_right h1, ite_eq_left h3, h4]

/-- For every `n ≥ 3` there is a double circle on `2n` points. -/
theorem exists_doubleCircle {n : ℕ} (hn : 3 ≤ n) : IsDoubleCircle n (model n) := by
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = n := ⟨n - 1, by omega⟩
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  -- a label is a hull point, an inner point at a short side, or the last inner point
  have kinds : ∀ z : Fin (2 * n), (∃ l, z.val = 2 * l ∧ l ≤ m) ∨
      (∃ l, z.val = 2 * l + 1 ∧ l + 1 ≤ m) ∨ z.val = 2 * m + 1 := by
    intro z
    have := z.isLt
    rcases Nat.mod_two_eq_zero_or_one z.val with h | h
    · exact Or.inl ⟨z.val / 2, by omega, by omega⟩
    · by_cases h' : z.val = 2 * m + 1
      · exact Or.inr (Or.inr h')
      · exact Or.inr (Or.inl ⟨z.val / 2, by omega, by omega⟩)
  have tri : ∀ a b c : Fin (2 * n), Tri n a b c →
      (∃ j, a.val = 2 * j ∧ b.val = 2 * j + 1 ∧ c.val = 2 * (j + 1) ∧ j + 1 ≤ m) ∨
        (a.val = 2 * m ∧ b.val = 2 * m + 1 ∧ c.val = 2 * 0) := by
    rintro a b c ⟨h1, h2, h3⟩
    have := a.isLt
    have := c.isLt
    by_cases h : a.val = 2 * m
    · exact Or.inr ⟨h, by omega, by omega⟩
    · exact Or.inl ⟨a.val / 2, by omega, by omega, by omega, by omega⟩
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro i j k hi hj hk hij hjk
    rw [Fin.lt_def] at hij hjk
    obtain ⟨x, hx⟩ : ∃ x, i.val = 2 * x := ⟨i.val / 2, by omega⟩
    obtain ⟨y, hy⟩ : ∃ y, j.val = 2 * y := ⟨j.val / 2, by omega⟩
    obtain ⟨z, hz⟩ : ∃ z, k.val = 2 * z := ⟨k.val / 2, by omega⟩
    rw [model_even hx, model_even hy, model_even hz]
    have h1 : (0 : ℝ) < y - x := sub_pos.mpr (by exact_mod_cast (by omega : x < y))
    have h2 : (0 : ℝ) < z - y := sub_pos.mpr (by exact_mod_cast (by omega : y < z))
    have h3 : (0 : ℝ) < z - x := by linarith
    have h4 : orient ((x : ℝ), (x : ℝ) ^ 2) ((y : ℝ), (y : ℝ) ^ 2) ((z : ℝ), (z : ℝ) ^ 2) =
        ((y : ℝ) - x) * (z - y) * (z - x) := by simp only [orient]; ring
    rw [h4]; positivity
  · intro a b c z ht hz
    rcases tri a b c ht with ⟨j, ha, -, hc, hj⟩ | ⟨ha, -, hc⟩
    · have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [model_even ha, model_even hc]
      rcases kinds z with ⟨l, hl, -⟩ | ⟨l, hl, hlm⟩ | hl
      · omega
      · rw [model_odd hl (by omega)]
        simp only [orient]; push_cast
        nlinarith [sq_nonneg ((l : ℝ) - j)]
      · rw [model_last hl hm]
        simp only [orient]; push_cast
        nlinarith [mul_nonneg hj0 hj0, mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hj'),
          mul_nonneg hj0 (sub_nonneg.mpr hj')]
    · rw [model_even ha, model_even hc]
      rcases kinds z with ⟨l, hl, -⟩ | ⟨l, hl, hlm⟩ | hl
      · omega
      · have hl' : (l : ℝ) + 1 ≤ m := by exact_mod_cast hlm
        have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        have h0 : (0 : ℝ) < m * (l * (m - (l + 1)) + ((m : ℝ) - 1) / 2 - 1 / 4) := by
          have := mul_nonneg hl0 (sub_nonneg.mpr hl')
          exact mul_pos (by linarith) (by linarith)
        rw [model_odd hl (by omega)]
        simp only [orient]; push_cast
        linarith
      · rw [model_last hl hm]
        simp only [orient]; push_cast
        nlinarith
  · intro a b c z ht h1 h2 h3
    rw [ne_eq, Fin.ext_iff] at h1 h2 h3
    rcases tri a b c ht with ⟨j, ha, hb, hc, hj⟩ | ⟨ha, hb, hc⟩
    · have hj' : (j : ℝ) + 1 ≤ m := by exact_mod_cast hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [model_even ha, model_even hc, model_odd hb (by omega)]
      rcases kinds z with ⟨l, hl, hlm⟩ | ⟨l, hl, hlm⟩ | hl
      · rw [model_even hl]
        have hu : (l : ℝ) + 1 ≤ j ∨ (j : ℝ) + 2 ≤ l := by
          rcases Nat.lt_or_ge l j with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast (by omega : j + 2 ≤ l)
        have g1 : 0 < ((l : ℝ) - j) * (l - j - 3 / 2) := by
          rcases hu with h | h
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          · exact mul_pos (by linarith) (by linarith)
        have g2 : 0 < ((l : ℝ) - j - 1) * (l - j + 1 / 2) := by
          rcases hu with h | h
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          · exact mul_pos (by linarith) (by linarith)
        simp only [orient]; push_cast
        constructor <;> linarith
      · rw [model_odd hl (by omega)]
        have hu : (l : ℝ) + 1 ≤ j ∨ (j : ℝ) + 1 ≤ l := by
          rcases Nat.lt_or_ge l j with h | h
          · left; exact_mod_cast h
          · right; exact_mod_cast (by omega : j + 1 ≤ l)
        have g1 : 0 < ((l : ℝ) - j) * (l - j - 1 / 2) := by
          rcases hu with h | h
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          · exact mul_pos (by linarith) (by linarith)
        have g2 : 0 < ((l : ℝ) - j) * (l - j + 1 / 2) := by
          rcases hu with h | h
          · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
          · exact mul_pos (by linarith) (by linarith)
        simp only [orient]; push_cast
        constructor <;> linarith
      · rw [model_last hl hm]
        -- with `s = m - j - 1` and `j` natural numbers, `s + j ≥ 1`
        obtain ⟨s, hs⟩ : ∃ s, m = j + 1 + s := ⟨m - (j + 1), by omega⟩
        have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
        have hms : (m : ℝ) = j + 1 + s := by rw [hs]; push_cast; ring
        have h5 : (1 : ℝ) ≤ s + j := by exact_mod_cast (by omega : 1 ≤ s + j)
        have h6 : (s : ℝ) ≤ s * s := by exact_mod_cast Nat.le_mul_self s
        have h7 : (j : ℝ) ≤ j * j := by exact_mod_cast Nat.le_mul_self j
        rw [hms]
        simp only [orient]; push_cast
        constructor <;> nlinarith
    · rw [model_even ha, model_even hc, model_last hb hm]
      rcases kinds z with ⟨l, hl, hlm⟩ | ⟨l, hl, hlm⟩ | hl
      · rw [model_even hl]
        have k1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
        have k2 : (l : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : l + 1 ≤ m)
        have g1 : 0 < ((m : ℝ) - l) * (m * l / 2 - 1 / 8) :=
          mul_pos (by linarith) (by nlinarith)
        have g2 : 0 < (l : ℝ) * (m * (m - l) / 2 - 1 / 8) :=
          mul_pos (by linarith) (by nlinarith)
        simp only [orient]; push_cast
        constructor <;> linarith
      · rw [model_odd hl (by omega)]
        have hl' : (l : ℝ) + 1 ≤ m := by exact_mod_cast hlm
        have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
        have g1 : (0 : ℝ) ≤ m * (l * (m - (l + 1))) :=
          mul_nonneg (by linarith) (mul_nonneg hl0 (sub_nonneg.mpr hl'))
        have g2 : (0 : ℝ) ≤ m * (m - 2) := mul_nonneg (by linarith) (by linarith)
        simp only [orient]; push_cast
        constructor <;> linarith
      · omega

end Existence

/-! ## The six points of Figure 2 -/

/-- The six points of Figure 2 in the order `p_0, q_0, p_1, q_1, p_2, q_2`. -/
noncomputable def fig2 (v : Fin (2 * 3)) : ℝ × ℝ :=
  if v.val = 0 then (0, 0) else if v.val = 1 then (5, 1) else if v.val = 2 then (12, 0)
  else if v.val = 3 then (8, 5) else if v.val = 4 then (6, 12) else (3, 5)

/-- The six points of Figure 2 are a double circle with `n = 3`. -/
theorem fig2_isDoubleCircle : IsDoubleCircle 3 fig2 := by
  refine ⟨le_refl 3, ?_, ?_, ?_⟩
  · intro i j k hi hj hk hij hjk
    rw [Fin.lt_def] at hij hjk
    have := k.isLt
    have hi' : i.val = 0 := by omega
    have hj' : j.val = 2 := by omega
    have hk' : k.val = 4 := by omega
    simp only [fig2, hi', hj', hk', orient]
    norm_num
  · rintro a b c z ⟨h1, h2, h3⟩ hz
    have := a.isLt
    have := c.isLt
    have := z.isLt
    have hc : c.val = (a.val + 2) % 6 := by omega
    have ha : a.val = 0 ∨ a.val = 2 ∨ a.val = 4 := by omega
    have hz' : z.val = 1 ∨ z.val = 3 ∨ z.val = 5 := by omega
    rcases ha with ha | ha | ha <;> rcases hz' with hz' | hz' | hz' <;>
      (simp only [fig2, hc, ha, hz', orient]; norm_num)
  · rintro a b c z ⟨h1, h2, h3⟩ hza hzb hzc
    have := a.isLt
    have := c.isLt
    have := z.isLt
    have hza' : z.val ≠ a.val := fun h => hza (Fin.ext h)
    have hzb' : z.val ≠ b.val := fun h => hzb (Fin.ext h)
    have hzc' : z.val ≠ c.val := fun h => hzc (Fin.ext h)
    have hc : c.val = (a.val + 2) % 6 := by omega
    have ha : a.val = 0 ∨ a.val = 2 ∨ a.val = 4 := by omega
    have hz' : z.val = 0 ∨ z.val = 1 ∨ z.val = 2 ∨ z.val = 3 ∨ z.val = 4 ∨ z.val = 5 := by omega
    rcases ha with ha | ha | ha <;> rcases hz' with hz' | hz' | hz' | hz' | hz' | hz' <;>
      first
        | omega
        | (simp only [fig2, hc, h2, ha, hz', orient]; norm_num)

end GG16

#print axioms GG16.doubleCircle_edist_ge_three
#print axioms GG16.doubleCircle_dist_ge_three
#print axioms GG16.crossing_doubleCircle
#print axioms GG16.doubleCircle_plane_dist_ge_three
#print axioms GG16.exists_doubleCircle
#print axioms GG16.fig2_isDoubleCircle
