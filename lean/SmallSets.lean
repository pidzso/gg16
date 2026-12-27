import Mathlib

/-!
# Disjoint compatibility graphs of plane perfect matchings: explicit small sets

* six points for which the graph of the plane spanning paths is connected;
* the graph of the plane spanning trees of a convex 6-gon (no edge), 8-gon (three components)
  and 10-gon (connected), for every convex polygon with real coordinates.

The lists between the markers BEGIN DATA and END DATA are written by `gen/gen_small.py`;
every property that is used of them is checked by the kernel.
-/

namespace GG16

open SimpleGraph

/-! ## Definitions -/

/-- Twice the signed area of the triangle `a b c`; positive iff `a, b, c` is counterclockwise. -/
def orient (a b c : ℝ × ℝ) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The segments `ab` and `cd` cross: each line separates the ends of the other segment. -/
def Cross (a b c d : ℝ × ℝ) : Prop :=
  orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0

/-- No three points on a line. -/
def GeneralPosition {V : Type*} (P : V → ℝ × ℝ) : Prop :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → orient (P a) (P b) (P c) ≠ 0

/-- The crossing relation of the labels of a point set `P`: `ab` and `cd` cross. -/
def crossing {V : Type*} (P : V → ℝ × ℝ) : V → V → V → V → Prop :=
  fun a b c d => Cross (P a) (P b) (P c) (P d)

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

/-- The points `P 0, P 1, ...` are the vertices of a convex polygon in counterclockwise order. -/
def ConvexPolygon {n : ℕ} (P : Fin n → ℝ × ℝ) : Prop :=
  ∀ i j k, i < j → j < k → 0 < orient (P i) (P j) (P k)

/-! ## `Cross` is the crossing of segments -/

/-- In general position two segments cross iff their relative interiors have a common point. -/
theorem cross_iff_openSegment (a b c d : ℝ × ℝ) (h1 : orient a b c ≠ 0) (h2 : orient a b d ≠ 0)
    (h3 : orient c d a ≠ 0) (h4 : orient c d b ≠ 0) :
    Cross a b c d ↔ (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  obtain ⟨d1, d2⟩ := d
  have key : ∀ x y s t : ℝ, x ≠ 0 → y ≠ 0 → 0 < s → 0 < t → s * x + t * y = 0 → x * y < 0 := by
    intro x y s t hx hy hs ht h
    have h5 : t * (x * y) = -(s * x ^ 2) := by linear_combination x * h
    have h6 : 0 < s * x ^ 2 := by positivity
    by_contra h7
    have h8 : 0 ≤ t * (x * y) := mul_nonneg ht.le (not_lt.mp h7)
    linarith
  constructor
  · rintro ⟨h5, h6⟩
    simp only [orient] at h5 h6
    set u := (b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1) with hu
    set v := (b1 - a1) * (d2 - a2) - (b2 - a2) * (d1 - a1) with hv
    set p := (d1 - c1) * (a2 - c2) - (d2 - c2) * (a1 - c1) with hp
    set q := (d1 - c1) * (b2 - c2) - (d2 - c2) * (b1 - c1) with hq
    have huv : v - u ≠ 0 := by
      intro h; have : v = u := by linarith
      rw [this] at h5; nlinarith [mul_self_nonneg u]
    have hpq : p - q ≠ 0 := by
      intro h; have : p = q := by linarith
      rw [this] at h6; nlinarith [mul_self_nonneg q]
    have hrel : p - q = v - u := by rw [hu, hv, hp, hq]; ring
    have frac : ∀ x y : ℝ, x * y < 0 → 0 < x / (x - y) ∧ 0 < -y / (x - y) := by
      intro x y h
      rcases mul_neg_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact ⟨div_pos hx (by linarith), div_pos (by linarith) (by linarith)⟩
      · exact ⟨div_pos_of_neg_of_neg hx (by linarith), div_pos_of_neg_of_neg (by linarith)
          (by linarith)⟩
    obtain ⟨f1, f2⟩ := frac p q h6
    obtain ⟨g1, g2⟩ := frac v u (by linarith [mul_comm u v])
    refine ⟨((-q / (p - q)) * a1 + (p / (p - q)) * b1, (-q / (p - q)) * a2 + (p / (p - q)) * b2),
      ⟨-q / (p - q), p / (p - q), f2, f1, by field_simp; ring, by simp⟩,
      ⟨v / (v - u), -u / (v - u), g1, g2, by field_simp; ring, ?_⟩⟩
    rw [hrel]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
    constructor
    · field_simp
      rw [hu, hv, hp, hq]; ring
    · field_simp
      rw [hu, hv, hp, hq]; ring
  · rintro ⟨⟨x1, x2⟩, ⟨s, t, hs, ht, hst, hx⟩, ⟨s', t', hs', ht', hst', hx'⟩⟩
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hx hx'
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hx'
    have es : s = 1 - t := by linarith
    have es' : s' = 1 - t' := by linarith
    refine ⟨key _ _ s' t' h1 h2 hs' ht' ?_, key _ _ s t h3 h4 hs ht ?_⟩
    · simp only [orient]
      subst es es'
      have e1 : (1 - t') * c1 + t' * d1 = (1 - t) * a1 + t * b1 := by rw [hy1, hx1]
      have e2 : (1 - t') * c2 + t' * d2 = (1 - t) * a2 + t * b2 := by rw [hy2, hx2]
      linear_combination (b1 - a1) * e2 - (b2 - a2) * e1
    · simp only [orient]
      subst es es'
      have e1 : (1 - t') * c1 + t' * d1 = (1 - t) * a1 + t * b1 := by rw [hy1, hx1]
      have e2 : (1 - t') * c2 + t' * d2 = (1 - t) * a2 + t * b2 := by rw [hy2, hx2]
      linear_combination (d2 - c2) * e1 - (d1 - c1) * e2

/-! ## Graphs given by lists of edges -/

section Lists

variable {n : ℕ}

/-- The graph with the listed edges. -/
def gr (L : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ L ∨ (b, a) ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `ab` or `ba` is in the list. -/
def has (L : List (Fin n × Fin n)) (a b : Fin n) : Bool :=
  L.any fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a)

lemma has_iff (L : List (Fin n × Fin n)) (a b : Fin n) :
    has L a b = true ↔ (a, b) ∈ L ∨ (b, a) ∈ L := by
  simp only [has, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨c, d⟩, h, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

variable (x : Fin n → Fin n → Fin n → Fin n → Bool)

/-- The crossing relation given by a Boolean function. -/
abbrev rel : Fin n → Fin n → Fin n → Fin n → Prop := fun a b c d => x a b c d = true

/-- The crossing test does not depend on the order of the ends of a segment. -/
def Unordered : Prop := ∀ a b c d, x b a c d = x a b c d ∧ x a b d c = x a b c d

/-- No edge of `L` crosses an edge of `K`. -/
def free (L K : List (Fin n × Fin n)) : Bool :=
  L.all fun e => K.all fun f => !x e.1 e.2 f.1 f.2

variable {x}

lemma free_spec (hx : Unordered x) {L K : List (Fin n × Fin n)} (h : free x L K = true)
    {a b c d : Fin n} (h1 : (gr L).Adj a b) (h2 : (gr K).Adj c d) : ¬ rel x a b c d := by
  simp only [free, List.all_eq_true, Bool.not_eq_true'] at h
  rw [rel, Bool.not_eq_true]
  rcases h1.2 with h1 | h1 <;> rcases h2.2 with h2 | h2 <;> have h3 := h _ h1 _ h2
  · exact h3
  · rwa [(hx a b c d).2] at h3
  · rwa [(hx a b c d).1] at h3
  · rwa [(hx a b d c).1, (hx a b c d).2] at h3

variable (x)

/-! ### The list of all plane perfect matchings -/

/-- All ways to match the points of the second argument so that no edge crosses an edge of the
third argument or another new edge. -/
def pms : ℕ → List (Fin n) → List (Fin n × Fin n) → List (List (Fin n × Fin n))
  | 0, _, acc => [acc]
  | _ + 1, [], acc => [acc]
  | k + 1, a :: rest, acc => rest.flatMap fun b =>
      if acc.any (fun e => x e.1 e.2 a b) then [] else pms k (rest.erase b) ((a, b) :: acc)

lemma pms_complete {M : SimpleGraph (Fin n)} (hM : IsPM M) (hP : Plane (rel x) M) :
    ∀ (k : ℕ) (rem : List (Fin n)) (acc : List (Fin n × Fin n)), rem.length ≤ 2 * k → rem.Nodup →
      (∀ e ∈ acc, M.Adj e.1 e.2) → (∀ v, v ∈ rem ∨ ∃ w, (v, w) ∈ acc ∨ (w, v) ∈ acc) →
      (∀ v ∈ rem, ∀ w, M.Adj v w → w ∈ rem) → ∃ L ∈ pms x k rem acc, M = gr L := by
  have base : ∀ acc : List (Fin n × Fin n), (∀ e ∈ acc, M.Adj e.1 e.2) →
      (∀ v, ∃ w, (v, w) ∈ acc ∨ (w, v) ∈ acc) → M = gr acc := by
    intro acc h1 h2
    ext a b
    constructor
    · intro h
      refine ⟨h.ne, ?_⟩
      obtain ⟨w, hw⟩ := h2 a
      have : M.Adj a w := by
        rcases hw with hw | hw
        · exact h1 _ hw
        · exact (h1 _ hw).symm
      rw [(hM a).unique h this]
      exact hw
    · rintro ⟨-, h | h⟩
      · exact h1 _ h
      · exact (h1 _ h).symm
  intro k
  induction k with
  | zero =>
    intro rem acc h1 _ h3 h4 _
    have : rem = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    exact ⟨acc, by simp [pms], base acc h3 (by simpa using h4)⟩
  | succ k ih =>
    intro rem acc h1 h2 h3 h4 h5
    cases rem with
    | nil => exact ⟨acc, by simp [pms], base acc h3 (by simpa using h4)⟩
    | cons a rest =>
      obtain ⟨b, hb, hb'⟩ := hM a
      have hab : a ≠ b := hb.ne
      have hbr : b ∈ rest := by
        rcases List.mem_cons.mp (h5 a List.mem_cons_self b hb) with h | h
        · exact absurd h.symm hab
        · exact h
      obtain ⟨har, hrn⟩ := List.nodup_cons.mp h2
      obtain ⟨L, hL, hML⟩ := ih (rest.erase b) ((a, b) :: acc)
        (by rw [List.length_erase_of_mem hbr]; simp only [List.length_cons] at h1; omega)
        (hrn.erase b)
        (by
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact hb
          · exact h3 e he)
        (by
          intro v
          by_cases hva : v = a
          · exact Or.inr ⟨b, Or.inl (by simp [hva])⟩
          by_cases hvb : v = b
          · exact Or.inr ⟨a, Or.inr (by simp [hvb])⟩
          rcases h4 v with h | ⟨w, h⟩
          · left
            rcases List.mem_cons.mp h with h | h
            · exact absurd h hva
            · exact (List.mem_erase_of_ne hvb).mpr h
          · exact Or.inr ⟨w, h.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)⟩)
        (by
          intro v hv w hw
          have hvb : v ≠ b := fun h => by
            rw [h] at hv; exact (hrn.mem_erase_iff.mp hv).1 rfl
          have hvr : v ∈ rest := List.mem_of_mem_erase hv
          have hwb : w ≠ b := fun h => by
            rw [h] at hw
            have := (hM b).unique hw.symm hb.symm
            exact har (this ▸ hvr)
          have hwa : w ≠ a := fun h => by
            rw [h] at hw
            exact hvb ((hM a).unique hw.symm hb)
          rcases List.mem_cons.mp (h5 v (List.mem_cons_of_mem _ hvr) w hw) with h | h
          · exact absurd h hwa
          · exact (List.mem_erase_of_ne hwb).mpr h)
      refine ⟨L, ?_, hML⟩
      simp only [pms, List.mem_flatMap]
      refine ⟨b, hbr, ?_⟩
      rw [ite_eq_right]
      · exact hL
      · rw [List.any_eq_true]
        rintro ⟨e, he, hx⟩
        exact hP _ _ _ _ (h3 e he) hb hx

/-- `L` is a plane perfect matching. -/
def okPM (L : List (Fin n × Fin n)) : Bool :=
  free x L L && (List.finRange n).all fun v =>
    ((List.finRange n).filter fun w => v != w && has L v w).length == 1

lemma okPM_spec (hx : Unordered x) {L : List (Fin n × Fin n)} (h : okPM x L = true) :
    IsPM (gr L) ∧ Plane (rel x) (gr L) := by
  simp only [okPM, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨fun v => ?_, fun a b c d h1 h2 => free_spec hx h.1 h1 h2⟩
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp (h.2 v (List.mem_finRange v))
  have key : ∀ u, (gr L).Adj v u ↔ u = w := by
    intro u
    have : u ∈ (List.finRange n).filter (fun w => v != w && has L v w) ↔ u = w := by
      rw [hw]; simp
    rw [← this]
    simp [gr, has_iff]
  exact ⟨w, (key w).mpr rfl, fun u hu => (key u).mp hu⟩

/-- `L` and `K` have different graphs. -/
def differ (L K : List (Fin n × Fin n)) : Bool := L.any fun e => e.1 != e.2 && !has K e.1 e.2

lemma differ_spec {L K : List (Fin n × Fin n)} (h : differ L K = true) : gr L ≠ gr K := by
  simp only [differ, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
  obtain ⟨e, he, h1, h2⟩ := h
  intro h3
  have h4 : (gr L).Adj e.1 e.2 := ⟨h1, Or.inl he⟩
  rw [h3] at h4
  rw [(has_iff K _ _).mpr h4.2] at h2
  exact absurd h2 (by simp)

/-! ### Connected graphs and spanning trees -/

/-- The vertices reached from the first argument when the listed edges are used once, in order. -/
def grow : List (Fin n) → List (Fin n × Fin n) → List (Fin n)
  | vis, [] => vis
  | vis, e :: L => if vis.contains e.1 then grow (e.2 :: vis) L else grow vis L

lemma grow_spec {G : SimpleGraph (Fin n)} (r : Fin n) :
    ∀ (L : List (Fin n × Fin n)) (vis : List (Fin n)),
      (∀ e ∈ L, e.1 ≠ e.2 → G.Adj e.1 e.2) → (∀ v ∈ vis, G.Reachable r v) →
      ∀ v ∈ grow vis L, G.Reachable r v := by
  intro L
  induction L with
  | nil => intro vis _ h v hv; exact h v hv
  | cons e L ih =>
    intro vis h1 h2 v hv
    have h1' : ∀ e ∈ L, e.1 ≠ e.2 → G.Adj e.1 e.2 := fun f hf => h1 f (List.mem_cons_of_mem _ hf)
    rw [grow] at hv
    split_ifs at hv with h
    · refine ih _ h1' ?_ v hv
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · have h3 := h2 e.1 (by simpa using h)
        by_cases h4 : e.1 = e.2
        · rwa [← h4]
        · exact h3.trans (h1 e List.mem_cons_self h4).reachable
      · exact h2 u hu
    · exact ih _ h1' h2 v hv

/-- `L` is a spanning tree, its edges listed from `r` outwards. -/
def okTree (r : Fin n) (L : List (Fin n × Fin n)) : Bool :=
  L.length + 1 == n && (List.finRange n).all fun v => (grow [r] L).contains v

lemma okTree_spec {r : Fin n} {L : List (Fin n × Fin n)} (h : okTree r L = true) :
    (gr L).IsTree := by
  simp only [okTree, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have hc : (gr L).Connected := by
    have hr : ∀ v, (gr L).Reachable r v := fun v =>
      grow_spec (G := gr L) r L [r] (fun e he hne => ⟨hne, Or.inl he⟩) (by simp) v
        (by simpa using h.2 v (List.mem_finRange v))
    have : Nonempty (Fin n) := ⟨r⟩
    exact ⟨fun u v => (hr u).symm.trans (hr v)⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨hc, le_antisymm ?_ hc.card_vert_le_card_edgeSet_add_one⟩
  have hsub : (gr L).edgeSet ⊆ ((L.map fun e => s(e.1, e.2)).toFinset : Set (Sym2 (Fin n))) := by
    intro e
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      rw [mem_edgeSet] at h
      simp only [List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
      rcases h.2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  have h1 : Nat.card (gr L).edgeSet ≤ L.length := by
    rw [Nat.card_coe_set_eq]
    calc (gr L).edgeSet.ncard
        ≤ ((L.map fun e => s(e.1, e.2)).toFinset : Set (Sym2 (Fin n))).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ ≤ L.length := by
          rw [Set.ncard_coe_finset]
          exact (List.toFinset_card_le _).trans (by simp)
  have h2 : Nat.card (Fin n) = n := by simp
  omega

/-- The edges of the path that visits the listed vertices in order. -/
def pathEdges (s : List (Fin n)) : List (Fin n × Fin n) := s.zip s.tail

/-- `L` lists the edges of a spanning path in order. -/
def okPath (L : List (Fin n × Fin n)) : Bool :=
  match L with
  | [] => false
  | e :: _ =>
    let s := e.1 :: L.map Prod.snd
    L == pathEdges s && s.length == n && decide s.Nodup

lemma pathEdges_spec {s : List (Fin n)} (h1 : s.length = n) (h2 : s.Nodup) :
    IsSpanningPath (gr (pathEdges s)) := by
  have hinj : Function.Injective fun i : Fin n => s[i.val]'(by omega) := by
    intro i j h
    exact Fin.ext ((List.Nodup.getElem_inj_iff h2).mp h)
  let f : Fin n ≃ Fin n := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  have hf : ∀ i : Fin n, f i = s[i.val]'(by omega) := fun i => rfl
  have hmem : ∀ i j : Fin n, (f i, f j) ∈ pathEdges s ↔ i.val + 1 = j.val := by
    intro i j
    rw [pathEdges, List.mem_iff_getElem]
    constructor
    · rintro ⟨k, hk, h⟩
      simp only [List.length_zip, List.length_tail] at hk
      rw [List.getElem_zip, List.getElem_tail, Prod.mk.injEq, hf, hf] at h
      have e1 := (List.Nodup.getElem_inj_iff h2).mp h.1
      have e2 := (List.Nodup.getElem_inj_iff h2).mp h.2
      omega
    · intro h
      refine ⟨i.val, ?_, ?_⟩
      · simp only [List.length_zip, List.length_tail]
        have := j.isLt
        omega
      · rw [List.getElem_zip, List.getElem_tail, hf, hf]
        simp only [h]
  refine ⟨n, ⟨⟨f, ?_⟩⟩⟩
  intro i j
  rw [pathGraph_adj]
  change (f i ≠ f j ∧ _) ↔ _
  rw [hmem, hmem, f.injective.ne_iff]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun h' => ?_, h⟩
    subst h'
    omega

lemma okPath_spec {L : List (Fin n × Fin n)} (h : okPath L = true) : IsSpanningPath (gr L) := by
  cases L with
  | nil => simp [okPath] at h
  | cons e L =>
    simp only [okPath, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h1]
    exact pathEdges_spec h2 h3

/-! ### Certificates for "connected" -/

/-- `T` is plane and disjoint compatible to `L`. -/
def okDC (T L : List (Fin n × Fin n)) : Bool :=
  free x T T && free x T L && T.all fun e => !has L e.1 e.2

lemma okDC_spec (hx : Unordered x) {T L : List (Fin n × Fin n)} (h : okDC x T L = true) :
    Plane (rel x) (gr T) ∧ DisjComp (rel x) (gr T) (gr L) := by
  simp only [okDC, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun a b c d => free_spec hx h1, ?_, fun a b c d => free_spec hx h2⟩
  rintro a b ⟨-, h | h⟩ h'
  · have := h3 _ h
    rw [(has_iff L _ _).mpr h'.2] at this
    exact absurd this (by simp)
  · have := h3 _ h
    rw [(has_iff L _ _).mpr h'.2.symm] at this
    exact absurd this (by simp)

/-- Follow the certificate: an entry `(v, u, T)` joins the matching `v` to the matching `u`, already
reached, by the member `T` of the family. -/
def follow (fam : List (Fin n × Fin n) → Bool) (mats : List (List (Fin n × Fin n))) :
    List ℕ → List (ℕ × ℕ × List (Fin n × Fin n)) → List ℕ
  | vis, [] => vis
  | vis, c :: C =>
    if vis.contains c.2.1 && fam c.2.2 && okPM x (mats.getD c.1 []) &&
        okDC x c.2.2 (mats.getD c.1 []) && okDC x c.2.2 (mats.getD c.2.1 [])
    then follow fam mats (c.1 :: vis) C else follow fam mats vis C

lemma follow_spec (hx : Unordered x) {F : SimpleGraph (Fin n) → Prop} {fam : List (Fin n × Fin n) → Bool}
    (hF : ∀ T, fam T = true → F (gr T)) (mats : List (List (Fin n × Fin n)))
    (R : Matching (rel x)) :
    ∀ (C : List (ℕ × ℕ × List (Fin n × Fin n))) (vis : List ℕ),
      (∀ i ∈ vis, ∃ N : Matching (rel x), N.1 = gr (mats.getD i []) ∧
        (DCG (rel x) F).Reachable R N) →
      ∀ i ∈ follow x fam mats vis C, ∃ N : Matching (rel x), N.1 = gr (mats.getD i []) ∧
        (DCG (rel x) F).Reachable R N := by
  intro C
  induction C with
  | nil => intro vis h i hi; exact h i hi
  | cons c C ih =>
    intro vis h i hi
    rw [follow] at hi
    split_ifs at hi with hc
    · refine ih _ ?_ i hi
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · obtain ⟨N, hN, hR⟩ := h c.2.1 (by simpa using h1)
        let N' : Matching (rel x) := ⟨gr (mats.getD c.1 []), okPM_spec x hx h3⟩
        refine ⟨N', rfl, ?_⟩
        by_cases hNN : N = N'
        · rwa [← hNN]
        · refine hR.trans (Adj.reachable ⟨hNN, gr c.2.2, hF _ h2, (okDC_spec x hx h4).1, ?_,
            (okDC_spec x hx h4).2⟩)
          rw [hN]
          exact (okDC_spec x hx h5).2
      · exact h j hj
    · exact ih vis h i hi

/-- The list `mats` holds every plane perfect matching. -/
lemma mats_complete (k : ℕ) (hk : n = 2 * k) (mats : List (List (Fin n × Fin n)))
    (h : (pms x k (List.finRange n) [] == mats) = true) (M : Matching (rel x)) :
    ∃ i < mats.length, M.1 = gr (mats.getD i []) := by
  obtain ⟨L, hL, hM⟩ := pms_complete x M.2.1 M.2.2 k (List.finRange n) [] (by simp [hk])
    (List.nodup_finRange n) (by simp) (by simp) (by simp)
  rw [beq_iff_eq.mp h] at hL
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hL
  exact ⟨i, hi, by rw [hM, List.getD_eq_getElem _ _ hi]⟩

/-- Certificate that everything is connected. -/
def okAll (fam : List (Fin n × Fin n) → Bool) (mats : List (List (Fin n × Fin n)))
    (C : List (ℕ × ℕ × List (Fin n × Fin n))) : Bool :=
  okPM x (mats.getD 0 []) &&
    (List.range mats.length).all fun i => (follow x fam mats [0] C).contains i

lemma connected_of_okAll (hx : Unordered x) {F : SimpleGraph (Fin n) → Prop} {fam : List (Fin n × Fin n) → Bool}
    (hF : ∀ T, fam T = true → F (gr T)) (k : ℕ) (hk : n = 2 * k)
    (mats : List (List (Fin n × Fin n))) (C : List (ℕ × ℕ × List (Fin n × Fin n)))
    (h : (pms x k (List.finRange n) [] == mats) = true) (hC : okAll x fam mats C = true) :
    (DCG (rel x) F).Connected := by
  simp only [okAll, Bool.and_eq_true, List.all_eq_true] at hC
  let R : Matching (rel x) := ⟨gr (mats.getD 0 []), okPM_spec x hx hC.1⟩
  have hR : ∀ M, (DCG (rel x) F).Reachable R M := by
    intro M
    obtain ⟨i, hi, hM⟩ := mats_complete x k hk mats h M
    obtain ⟨N, hN, hRN⟩ := follow_spec x hx hF mats R C [0]
      (by
        intro i hi
        rw [List.mem_singleton] at hi
        subst hi
        exact ⟨R, rfl, Reachable.refl _⟩) i (by simpa using hC.2 i (List.mem_range.mpr hi))
    have : N = M := Subtype.ext (hN.trans hM.symm)
    rwa [← this]
  have : Nonempty (Matching (rel x)) := ⟨R⟩
  exact ⟨fun M N => (hR M).symm.trans (hR N)⟩

/-! ### Certificates for "no common spanning tree" -/

/-- One pass through the edges: the set of vertices `S`, a bit mask, grows along the edges. -/
def pass : ℕ → List (Fin n × Fin n) → ℕ
  | S, [] => S
  | S, e :: L =>
    if S.testBit e.1.val then pass (S ||| 1 <<< e.2.val) L
    else if S.testBit e.2.val then pass (S ||| 1 <<< e.1.val) L else pass S L

/-- Passes until nothing changes. -/
def closure (L : List (Fin n × Fin n)) : ℕ → ℕ → ℕ
  | 0, S => S
  | k + 1, S => if pass S L == S then S else closure L k (pass S L)

/-- `L` is not connected: the set found from the vertex `r` is closed under the edges and is not everything
(both are checked, so nothing has to be proved about `closure`). -/
def disc (r : Fin n) (L : List (Fin n × Fin n)) : Bool :=
  let S := closure L n (1 <<< r.val)
  S.testBit r.val && S != 1 <<< n - 1 && ((List.finRange n).any fun v => !S.testBit v.val) &&
    L.all fun e => S.testBit e.1.val == S.testBit e.2.val

lemma not_connected_of_closed {G : SimpleGraph (Fin n)} (S : Fin n → Bool)
    (h : ∀ a b, G.Adj a b → S a = S b) {r v : Fin n} (hr : S r = true) (hv : S v = false) :
    ¬ G.Connected := by
  intro hc
  obtain ⟨p⟩ := hc.preconnected r v
  have : ∀ {u w : Fin n}, G.Walk u w → S u = S w := by
    intro u w p
    induction p with
    | nil => rfl
    | cons h1 _ ih => exact (h _ _ h1).trans ih
  rw [this p, hv] at hr
  exact absurd hr (by simp)

lemma disc_spec {r : Fin n} {L : List (Fin n × Fin n)} (h : disc r L = true)
    {G : SimpleGraph (Fin n)} (hG : ∀ a b, G.Adj a b → (a, b) ∈ L ∨ (b, a) ∈ L) :
    ¬ G.Connected := by
  simp only [disc, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, -⟩, v, -, h2⟩, h3⟩ := h
  refine not_connected_of_closed (fun u => (closure L n (1 <<< r.val)).testBit u.val) ?_ h1 h2
  intro a b hab
  rcases hG a b hab with h | h
  · exact h3 _ h
  · exact (h3 _ h).symm

/-- No plane connected graph has all its edges in the two lists. The first list is worked off: an edge is taken, and then the edges that cross it are
dropped, or it is dropped; a branch ends as soon as the edges left do not connect the points. -/
def noConn (r : Fin n) : ℕ → List (Fin n × Fin n) → List (Fin n × Fin n) → Bool
  | 0, rest, acc => disc r (acc ++ rest)
  | _ + 1, [], acc => disc r (acc ++ [])
  | k + 1, e :: rest, acc => disc r (acc ++ e :: rest) ||
      if rest.all fun f => !(x e.1 e.2 f.1 f.2) then noConn r k rest (e :: acc)
      else noConn r k rest acc && noConn r k (rest.filter fun f => !(x e.1 e.2 f.1 f.2)) (e :: acc)

lemma noConn_spec {r : Fin n} {G : SimpleGraph (Fin n)} (hG : Plane (rel x) G) :
    ∀ (k : ℕ) (rest acc : List (Fin n × Fin n)), noConn x r k rest acc = true →
      (∀ a b, G.Adj a b → ((a, b) ∈ acc ∨ (a, b) ∈ rest) ∨ ((b, a) ∈ acc ∨ (b, a) ∈ rest)) →
      ¬ G.Connected := by
  have hd : ∀ rest acc : List (Fin n × Fin n), disc r (acc ++ rest) = true →
      (∀ a b, G.Adj a b → ((a, b) ∈ acc ∨ (a, b) ∈ rest) ∨ ((b, a) ∈ acc ∨ (b, a) ∈ rest)) →
      ¬ G.Connected := by
    intro rest acc h h1
    refine disc_spec h ?_
    intro a b hab
    simpa only [List.mem_append] using h1 a b hab
  intro k
  induction k with
  | zero => intro rest acc h h1; exact hd rest acc h h1
  | succ k ih =>
    intro rest acc h h1
    cases rest with
    | nil => rw [noConn] at h; exact hd [] acc h h1
    | cons e rest' =>
      rw [noConn, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hd _ acc h h1
      · split_ifs at h with hl
        · refine ih _ _ h ?_
          intro a b hab
          have := h1 a b hab
          simp only [List.mem_cons] at this ⊢
          tauto
        · rw [Bool.and_eq_true] at h
          by_cases he : G.Adj e.1 e.2
          · refine ih _ _ h.2 ?_
            intro a b hab
            have h2 := h1 a b hab
            have h3 := hG _ _ _ _ he hab
            have h4 := hG _ _ _ _ he hab.symm
            simp only [rel, Bool.not_eq_true] at h3 h4
            simp only [List.mem_cons, List.mem_filter, h3, h4, Bool.not_false, and_true] at h2 ⊢
            tauto
          · refine ih _ _ h.1 ?_
            intro a b hab
            have h2 := h1 a b hab
            have h3 : (a, b) ≠ e := by rintro rfl; exact he hab
            have h4 : (b, a) ≠ e := by rintro rfl; exact he hab.symm
            simp only [List.mem_cons, h3, h4, false_or] at h2
            exact h2

/-- The pairs of the list `Q` that are in neither matching and cross no edge of them. -/
def allowed (Q L K : List (Fin n × Fin n)) : List (Fin n × Fin n) :=
  Q.filter fun e =>
      !has L e.1 e.2 && !has K e.1 e.2 && (L.all fun f => !(x e.1 e.2 f.1 f.2 && f.1 != f.2)) &&
        K.all fun f => !(x e.1 e.2 f.1 f.2 && f.1 != f.2)

lemma mem_allowed {H : SimpleGraph (Fin n)} {Q L K : List (Fin n × Fin n)}
    (h1 : DisjComp (rel x) H (gr L)) (h2 : DisjComp (rel x) H (gr K)) {a b : Fin n}
    (hab : H.Adj a b) (hQ : (a, b) ∈ Q) : (a, b) ∈ allowed x Q L K := by
  have key : ∀ J : List (Fin n × Fin n), DisjComp (rel x) H (gr J) →
      has J a b = false ∧ ∀ f ∈ J, (x a b f.1 f.2 && f.1 != f.2) = false := by
    intro J hJ
    constructor
    · by_contra h
      rw [Bool.not_eq_false, has_iff] at h
      exact hJ.1 a b hab ⟨hab.ne, h⟩
    · intro f hf
      by_contra h
      rw [Bool.not_eq_false, Bool.and_eq_true, bne_iff_ne] at h
      exact hJ.2 a b f.1 f.2 hab ⟨h.2, Or.inl hf⟩ h.1
  obtain ⟨p1, p2⟩ := key L h1
  obtain ⟨q1, q2⟩ := key K h2
  simp only [allowed, List.mem_filter, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  exact ⟨hQ, ⟨⟨p1, q1⟩, p2⟩, q2⟩

/-- `Q` holds every pair in one of its two orders. -/
def AllPairs (Q : List (Fin n × Fin n)) : Prop := ∀ a b : Fin n, a < b → (a, b) ∈ Q

/-- No plane connected graph is disjoint compatible to both `L` and `K`; `Q` lists all pairs. -/
def noTree (Q : List (Fin n × Fin n)) (r : Fin n) (L K : List (Fin n × Fin n)) : Bool :=
  noConn x r (n * n) (allowed x Q L K) []

lemma noTree_spec {Q : List (Fin n × Fin n)} (hQ : AllPairs Q) {r : Fin n}
    {L K : List (Fin n × Fin n)} (h : noTree x Q r L K = true)
    {H : SimpleGraph (Fin n)} (hH : Plane (rel x) H) (h1 : DisjComp (rel x) H (gr L))
    (h2 : DisjComp (rel x) H (gr K)) : ¬ H.Connected := by
  refine noConn_spec x hH _ _ _ h ?_
  intro a b hab
  rcases Nat.lt_or_gt_of_ne (fun h => hab.ne (Fin.ext h)) with hlt | hlt
  · exact Or.inl (Or.inr (mem_allowed x h1 h2 hab (hQ a b hlt)))
  · exact Or.inr (Or.inr (mem_allowed x h1 h2 hab.symm (hQ b a hlt)))

/-- Certificate that the class `A` of matchings is a component: it is connected by `C`, and no
matching outside is adjacent to one inside. -/
def okClass (Q : List (Fin n × Fin n)) (r : Fin n) (mats : List (List (Fin n × Fin n))) (A : List ℕ)
    (C : List (ℕ × ℕ × List (Fin n × Fin n))) : Bool :=
  A.all (fun i => (follow x (okTree r) mats [A.headD 0] C).contains i && decide (i < mats.length) &&
    (List.range mats.length).all fun j => A.contains j ||
      (noTree x Q r (mats.getD i []) (mats.getD j []) && differ (mats.getD i []) (mats.getD j []))) &&
  A.contains (A.headD 0) && okPM x (mats.getD (A.headD 0) [])

/-- The matchings joined to the first matching of a certified class are those of the class. -/
lemma okClass_spec (hx : Unordered x) {Q : List (Fin n × Fin n)} (hQ : AllPairs Q) {r : Fin n} (k : ℕ) (hk : n = 2 * k) (mats : List (List (Fin n × Fin n)))
    (h : (pms x k (List.finRange n) [] == mats) = true) (A : List ℕ)
    (C : List (ℕ × ℕ × List (Fin n × Fin n))) (hA : okClass x Q r mats A C = true) :
    ∃ R : Matching (rel x), ∀ M, (DCG (rel x) IsTree).Reachable R M ↔
      ∃ i ∈ A, M.1 = gr (mats.getD i []) := by
  simp only [okClass, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.mem_range,
    decide_eq_true_eq] at hA
  obtain ⟨⟨h1, h2⟩, h3⟩ := hA
  let R : Matching (rel x) := ⟨gr (mats.getD (A.headD 0) []), okPM_spec x hx h3⟩
  refine ⟨R, fun M => ⟨?_, ?_⟩⟩
  · rintro ⟨p⟩
    have step : ∀ {M N : Matching (rel x)}, (DCG (rel x) IsTree).Walk M N →
        (∃ i ∈ A, M.1 = gr (mats.getD i [])) → ∃ i ∈ A, N.1 = gr (mats.getD i []) := by
      intro M N p
      induction p with
      | nil => exact id
      | @cons M N _ hMN _ ih =>
        rintro ⟨i, hi, hM⟩
        apply ih
        obtain ⟨j, hj, hN⟩ := mats_complete x k hk mats h N
        obtain ⟨-, H, hH1, hH2, hH3, hH4⟩ := hMN
        rcases (h1 i hi).2 j hj with h4 | h4
        · exact ⟨j, by simpa using h4, hN⟩
        · rw [hM] at hH3
          rw [hN] at hH4
          exact absurd hH1.connected (noTree_spec x hQ h4.1 hH2 hH3 hH4)
    exact step p ⟨_, by simpa using h2, rfl⟩
  · rintro ⟨i, hi, hM⟩
    obtain ⟨N, hN, hRN⟩ := follow_spec x hx (fun T hT => okTree_spec hT) mats R C [A.headD 0]
      (by
        intro i hi
        rw [List.mem_singleton] at hi
        subst hi
        exact ⟨R, rfl, Reachable.refl _⟩) i (by simpa using (h1 i hi).1.1)
    have : N = M := Subtype.ext (hN.trans hM.symm)
    rwa [← this]

/-- All listed matchings are plane perfect matchings, and they are pairwise different. -/
def okList (mats : List (List (Fin n × Fin n))) : Bool :=
  (List.range mats.length).all fun i => okPM x (mats.getD i []) &&
    (List.range mats.length).all fun j => i == j || differ (mats.getD i []) (mats.getD j [])

/-- The number of plane perfect matchings with an index in the list `A`. -/
lemma ncard_of_okList (hx : Unordered x) (mats : List (List (Fin n × Fin n))) (hL : okList x mats = true)
    (A : List ℕ) (hA : A.Nodup) (hlt : ∀ i ∈ A, i < mats.length) (S : Set (Matching (rel x)))
    (hS : ∀ M, M ∈ S ↔ ∃ i ∈ A, M.1 = gr (mats.getD i [])) : S.ncard = A.length := by
  simp only [okList, List.all_eq_true, Bool.and_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at hL
  have hS' : Subtype.val '' S = (fun i => gr (mats.getD i [])) '' (A.toFinset : Set ℕ) := by
    ext G
    constructor
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨i, hi, h⟩ := (hS M).mp hM
      exact ⟨i, by simpa using hi, h.symm⟩
    · rintro ⟨i, hi, rfl⟩
      have hi : i ∈ A := by simpa using hi
      exact ⟨⟨_, okPM_spec x hx (hL i (hlt i hi)).1⟩, (hS _).mpr ⟨i, hi, rfl⟩, rfl⟩
  rw [← Set.ncard_image_of_injective S Subtype.val_injective, hS', Set.InjOn.ncard_image,
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hA]
  intro i hi j hj hij
  have hi : i ∈ A := by simpa using hi
  have hj : j ∈ A := by simpa using hj
  rcases (hL i (hlt i hi)).2 j (hlt j hj) with h | h
  · exact h
  · exact absurd hij (differ_spec h)

/-- The number of all plane perfect matchings. -/
lemma card_of_okList (hx : Unordered x) (k : ℕ) (hk : n = 2 * k) (mats : List (List (Fin n × Fin n)))
    (h : (pms x k (List.finRange n) [] == mats) = true) (hL : okList x mats = true) :
    Nat.card (Matching (rel x)) = mats.length := by
  rw [← Set.ncard_univ, ncard_of_okList x hx mats hL (List.range mats.length) List.nodup_range
    (fun i hi => List.mem_range.mp hi), List.length_range]
  intro M
  obtain ⟨i, hi, hM⟩ := mats_complete x k hk mats h M
  exact ⟨fun _ => ⟨i, List.mem_range.mpr hi, hM⟩, fun _ => Set.mem_univ _⟩

end Lists

/-! ## Convex polygons: crossing is interleaving of the labels -/

/-- `c` is strictly between `a` and `b`, and `d` is on the other side. -/
def sep (a b c d : ℕ) : Bool :=
  ((Nat.blt a c && Nat.blt c b) || (Nat.blt b c && Nat.blt c a)) &&
    ((Nat.blt d a && Nat.blt d b) || (Nat.blt a d && Nat.blt b d))

/-- The pairs `ab` and `cd` interleave. -/
def ilv {n : ℕ} (a b c d : Fin n) : Bool := sep a.val b.val c.val d.val || sep a.val b.val d.val c.val

lemma ilv_unordered {n : ℕ} : Unordered (ilv (n := n)) := by
  intro a b c d
  constructor <;> rw [Bool.eq_iff_iff] <;>
    simp only [ilv, sep, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq] <;> omega

lemma crossing_convex {n : ℕ} {P : Fin n → ℝ × ℝ} (hP : ConvexPolygon P) :
    crossing P = rel ilv := by
  have cyc : ∀ a b c : ℝ × ℝ, orient b c a = orient a b c := by intros; simp only [orient]; ring
  have anti : ∀ a b c : ℝ × ℝ, orient b a c = -orient a b c := by intros; simp only [orient]; ring
  have e1 : ∀ a c : ℝ × ℝ, orient a a c = 0 := by intros; simp only [orient]; ring
  have e2 : ∀ a b : ℝ × ℝ, orient a b a = 0 := by intros; simp only [orient]; ring
  have e3 : ∀ a b : ℝ × ℝ, orient a b b = 0 := by intros; simp only [orient]; ring
  have pos : ∀ a b c : Fin n, a < b → (c < a ∨ b < c) → 0 < orient (P a) (P b) (P c) := by
    rintro a b c hab (h | h)
    · rw [cyc (P c) (P a) (P b)]; exact hP c a b h hab
    · exact hP a b c hab h
  have neg : ∀ a b c : Fin n, a < c → c < b → orient (P a) (P b) (P c) < 0 := by
    intro a b c h1 h2
    have := hP a c b h1 h2
    have h3 : orient (P a) (P b) (P c) = -orient (P a) (P c) (P b) := by simp only [orient]; ring
    linarith
  have half : ∀ a b c d : Fin n, a < b → (orient (P a) (P b) (P c) * orient (P a) (P b) (P d) < 0 ↔
      ((a < c ∧ c < b) ∧ (d < a ∨ b < d)) ∨ ((a < d ∧ d < b) ∧ (c < a ∨ b < c))) := by
    intro a b c d hab
    have tri : ∀ c : Fin n, (a < c ∧ c < b) ∨ (c < a ∨ b < c) ∨ (c = a ∨ c = b) := by
      intro c; omega
    have zero : ∀ c : Fin n, (c = a ∨ c = b) → orient (P a) (P b) (P c) = 0 := by
      rintro c (rfl | rfl)
      · exact e2 _ _
      · exact e3 _ _
    rcases tri c with hc | hc | hc
    · have h1 := neg a b c hc.1 hc.2
      rcases tri d with hd | hd | hd
      · have h2 := neg a b d hd.1 hd.2
        have h3 := mul_pos_of_neg_of_neg h1 h2
        constructor
        · intro h; linarith
        · intro h; omega
      · have h2 := pos a b d hab hd
        exact ⟨fun _ => Or.inl ⟨hc, hd⟩, fun _ => mul_neg_of_neg_of_pos h1 h2⟩
      · rw [zero d hd, mul_zero]
        constructor
        · intro h; exact absurd h (lt_irrefl _)
        · intro h; omega
    · have h1 := pos a b c hab hc
      rcases tri d with hd | hd | hd
      · have h2 := neg a b d hd.1 hd.2
        exact ⟨fun _ => Or.inr ⟨hd, hc⟩, fun _ => mul_neg_of_pos_of_neg h1 h2⟩
      · have h2 := pos a b d hab hd
        have h3 := mul_pos h1 h2
        constructor
        · intro h; linarith
        · intro h; omega
      · rw [zero d hd, mul_zero]
        constructor
        · intro h; exact absurd h (lt_irrefl _)
        · intro h; omega
    · rw [zero c hc, zero_mul]
      constructor
      · intro h; exact absurd h (lt_irrefl _)
      · intro h; omega
  have full : ∀ a b c d : Fin n, orient (P a) (P b) (P c) * orient (P a) (P b) (P d) < 0 ↔
      ilv a b c d = true := by
    intro a b c d
    simp only [ilv, sep, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Fin.val_fin_lt]
    rcases lt_trichotomy a b with h | h | h
    · rw [half a b c d h]; omega
    · subst h
      rw [e1, zero_mul]
      constructor
      · intro h; exact absurd h (lt_irrefl _)
      · intro h; omega
    · rw [anti (P b) (P a) (P c), anti (P b) (P a) (P d), neg_mul_neg, half b a c d h]; omega
  funext a b c d
  apply propext
  change (_ ∧ _) ↔ ilv a b c d = true
  rw [full, full]
  simp only [ilv, sep, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Fin.val_fin_lt]
  omega

/-! ## The six points -/

/-- The six points with integer coordinates. -/
def ptsZ : Fin 6 → ℤ × ℤ := ![(0, 0), (12, 0), (6, 12), (5, 1), (8, 5), (3, 5)]

/-- The six points in the plane. -/
def pts : Fin 6 → ℝ × ℝ := fun i => ((ptsZ i).1, (ptsZ i).2)

/-- `orient` for integer coordinates. -/
def orientZ (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- The crossing test for the six points. -/
def crS (a b c d : Fin 6) : Bool :=
  decide (orientZ (ptsZ a) (ptsZ b) (ptsZ c) * orientZ (ptsZ a) (ptsZ b) (ptsZ d) < 0) &&
    decide (orientZ (ptsZ c) (ptsZ d) (ptsZ a) * orientZ (ptsZ c) (ptsZ d) (ptsZ b) < 0)

lemma crS_unordered : Unordered crS := by unfold Unordered; decide +kernel

lemma orient_pts (a b c : Fin 6) :
    orient (pts a) (pts b) (pts c) = (orientZ (ptsZ a) (ptsZ b) (ptsZ c) : ℝ) := by
  simp only [orient, pts, orientZ]; push_cast; ring

lemma crossing_pts : crossing pts = rel crS := by
  funext a b c d
  apply propext
  simp only [crossing, Cross, rel, crS, orient_pts, Bool.and_eq_true, decide_eq_true_eq]
  norm_cast

/-- No three of the six points are on a line. -/
theorem pts_generalPosition : GeneralPosition pts := by
  have h : ∀ a b c : Fin 6, a ≠ b → a ≠ c → b ≠ c → orientZ (ptsZ a) (ptsZ b) (ptsZ c) ≠ 0 := by
    decide +kernel
  intro a b c h1 h2 h3
  rw [orient_pts]
  exact_mod_cast h a b c h1 h2 h3

/-! ## Data -/

/-! BEGIN DATA -/

def matsS : List (List (Fin 6 × Fin 6)) := [
  [(3, 5), (2, 4), (0, 1)],
  [(3, 4), (2, 5), (0, 1)],
  [(4, 5), (1, 3), (0, 2)],
  [(3, 5), (1, 4), (0, 2)],
  [(4, 5), (1, 2), (0, 3)],
  [(2, 5), (1, 4), (0, 3)],
  [(2, 4), (1, 5), (0, 3)],
  [(2, 5), (1, 3), (0, 4)],
  [(3, 4), (1, 2), (0, 5)],
  [(2, 4), (1, 3), (0, 5)],
  [(2, 3), (1, 4), (0, 5)]]

def certS : List (ℕ × ℕ × List (Fin 6 × Fin 6)) := [
  (1, 0, [(3, 0), (0, 2), (2, 1), (1, 4), (4, 5)]),
  (7, 0, [(3, 0), (0, 2), (2, 1), (1, 4), (4, 5)]),
  (9, 0, [(3, 0), (0, 2), (2, 1), (1, 4), (4, 5)]),
  (4, 9, [(3, 5), (5, 2), (2, 0), (0, 1), (1, 4)]),
  (6, 9, [(3, 5), (5, 2), (2, 0), (0, 1), (1, 4)]),
  (8, 9, [(3, 5), (5, 2), (2, 0), (0, 1), (1, 4)]),
  (3, 4, [(0, 1), (1, 3), (3, 4), (4, 2), (2, 5)]),
  (10, 4, [(0, 1), (1, 3), (3, 4), (4, 2), (2, 5)]),
  (2, 10, [(0, 1), (1, 2), (2, 4), (4, 3), (3, 5)]),
  (5, 10, [(0, 1), (1, 2), (2, 4), (4, 3), (3, 5)])]

def mats6 : List (List (Fin 6 × Fin 6)) := [
  [(4, 5), (2, 3), (0, 1)],
  [(3, 4), (2, 5), (0, 1)],
  [(4, 5), (1, 2), (0, 3)],
  [(3, 4), (1, 2), (0, 5)],
  [(2, 3), (1, 4), (0, 5)]]

/-- All pairs. -/
def pairs6 : List (Fin 6 × Fin 6) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]

def mats8 : List (List (Fin 8 × Fin 8)) := [
  [(6, 7), (4, 5), (2, 3), (0, 1)],
  [(5, 6), (4, 7), (2, 3), (0, 1)],
  [(6, 7), (3, 4), (2, 5), (0, 1)],
  [(5, 6), (3, 4), (2, 7), (0, 1)],
  [(4, 5), (3, 6), (2, 7), (0, 1)],
  [(6, 7), (4, 5), (1, 2), (0, 3)],
  [(5, 6), (4, 7), (1, 2), (0, 3)],
  [(6, 7), (3, 4), (1, 2), (0, 5)],
  [(6, 7), (2, 3), (1, 4), (0, 5)],
  [(5, 6), (3, 4), (1, 2), (0, 7)],
  [(4, 5), (3, 6), (1, 2), (0, 7)],
  [(5, 6), (2, 3), (1, 4), (0, 7)],
  [(4, 5), (2, 3), (1, 6), (0, 7)],
  [(3, 4), (2, 5), (1, 6), (0, 7)]]

/-- All pairs. -/
def pairs8 : List (Fin 8 × Fin 8) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 2), (1, 3), (1, 4), (1, 5),
    (1, 6), (1, 7), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7),
    (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]

def cls8_0 : List ℕ := [1, 2, 3, 5, 7, 10, 11, 12]

def cert8_0 : List (ℕ × ℕ × List (Fin 8 × Fin 8)) := [
  (3, 1, [(0, 7), (0, 2), (7, 6), (7, 3), (2, 1), (6, 4), (4, 5)]),
  (11, 1, [(0, 4), (4, 6), (4, 5), (4, 3), (6, 7), (3, 1), (1, 2)]),
  (2, 3, [(0, 7), (0, 2), (2, 6), (2, 4), (2, 3), (2, 1), (4, 5)]),
  (12, 11, [(0, 6), (0, 1), (6, 7), (1, 5), (1, 3), (1, 2), (3, 4)]),
  (7, 2, [(0, 7), (0, 6), (6, 5), (5, 4), (5, 1), (4, 2), (2, 3)]),
  (10, 12, [(0, 6), (0, 1), (6, 7), (6, 5), (6, 2), (5, 3), (3, 4)]),
  (5, 7, [(0, 7), (0, 6), (0, 4), (0, 2), (0, 1), (6, 5), (2, 3)])]

def cls8_1 : List ℕ := [0, 4, 8]

def cert8_1 : List (ℕ × ℕ × List (Fin 8 × Fin 8)) := [
  (4, 0, [(0, 7), (0, 2), (2, 6), (2, 1), (6, 5), (5, 3), (3, 4)]),
  (8, 0, [(0, 7), (0, 6), (0, 4), (6, 5), (4, 3), (3, 1), (1, 2)])]

def cls8_2 : List ℕ := [6, 9, 13]

def cert8_2 : List (ℕ × ℕ × List (Fin 8 × Fin 8)) := [
  (9, 6, [(0, 4), (0, 2), (0, 1), (4, 6), (4, 5), (2, 3), (6, 7)]),
  (13, 9, [(0, 6), (0, 1), (6, 7), (1, 5), (5, 4), (4, 2), (2, 3)])]

def mats10 : List (List (Fin 10 × Fin 10)) := [
  [(8, 9), (6, 7), (4, 5), (2, 3), (0, 1)],
  [(7, 8), (6, 9), (4, 5), (2, 3), (0, 1)],
  [(8, 9), (5, 6), (4, 7), (2, 3), (0, 1)],
  [(7, 8), (5, 6), (4, 9), (2, 3), (0, 1)],
  [(6, 7), (5, 8), (4, 9), (2, 3), (0, 1)],
  [(8, 9), (6, 7), (3, 4), (2, 5), (0, 1)],
  [(7, 8), (6, 9), (3, 4), (2, 5), (0, 1)],
  [(8, 9), (5, 6), (3, 4), (2, 7), (0, 1)],
  [(8, 9), (4, 5), (3, 6), (2, 7), (0, 1)],
  [(7, 8), (5, 6), (3, 4), (2, 9), (0, 1)],
  [(6, 7), (5, 8), (3, 4), (2, 9), (0, 1)],
  [(7, 8), (4, 5), (3, 6), (2, 9), (0, 1)],
  [(6, 7), (4, 5), (3, 8), (2, 9), (0, 1)],
  [(5, 6), (4, 7), (3, 8), (2, 9), (0, 1)],
  [(8, 9), (6, 7), (4, 5), (1, 2), (0, 3)],
  [(7, 8), (6, 9), (4, 5), (1, 2), (0, 3)],
  [(8, 9), (5, 6), (4, 7), (1, 2), (0, 3)],
  [(7, 8), (5, 6), (4, 9), (1, 2), (0, 3)],
  [(6, 7), (5, 8), (4, 9), (1, 2), (0, 3)],
  [(8, 9), (6, 7), (3, 4), (1, 2), (0, 5)],
  [(7, 8), (6, 9), (3, 4), (1, 2), (0, 5)],
  [(8, 9), (6, 7), (2, 3), (1, 4), (0, 5)],
  [(7, 8), (6, 9), (2, 3), (1, 4), (0, 5)],
  [(8, 9), (5, 6), (3, 4), (1, 2), (0, 7)],
  [(8, 9), (4, 5), (3, 6), (1, 2), (0, 7)],
  [(8, 9), (5, 6), (2, 3), (1, 4), (0, 7)],
  [(8, 9), (4, 5), (2, 3), (1, 6), (0, 7)],
  [(8, 9), (3, 4), (2, 5), (1, 6), (0, 7)],
  [(7, 8), (5, 6), (3, 4), (1, 2), (0, 9)],
  [(6, 7), (5, 8), (3, 4), (1, 2), (0, 9)],
  [(7, 8), (4, 5), (3, 6), (1, 2), (0, 9)],
  [(6, 7), (4, 5), (3, 8), (1, 2), (0, 9)],
  [(5, 6), (4, 7), (3, 8), (1, 2), (0, 9)],
  [(7, 8), (5, 6), (2, 3), (1, 4), (0, 9)],
  [(6, 7), (5, 8), (2, 3), (1, 4), (0, 9)],
  [(7, 8), (4, 5), (2, 3), (1, 6), (0, 9)],
  [(7, 8), (3, 4), (2, 5), (1, 6), (0, 9)],
  [(6, 7), (4, 5), (2, 3), (1, 8), (0, 9)],
  [(5, 6), (4, 7), (2, 3), (1, 8), (0, 9)],
  [(6, 7), (3, 4), (2, 5), (1, 8), (0, 9)],
  [(5, 6), (3, 4), (2, 7), (1, 8), (0, 9)],
  [(4, 5), (3, 6), (2, 7), (1, 8), (0, 9)]]

def cert10 : List (ℕ × ℕ × List (Fin 10 × Fin 10)) := [
  (4, 0, [(0, 9), (0, 4), (0, 3), (0, 2), (4, 8), (2, 1), (8, 7), (7, 5), (5, 6)]),
  (8, 0, [(0, 9), (0, 8), (0, 7), (0, 2), (2, 6), (2, 1), (6, 5), (5, 3), (3, 4)]),
  (10, 0, [(0, 9), (0, 2), (2, 8), (2, 1), (8, 7), (8, 4), (8, 3), (7, 5), (5, 6)]),
  (11, 0, [(0, 9), (0, 2), (2, 8), (2, 7), (2, 6), (2, 1), (6, 5), (5, 3), (3, 4)]),
  (12, 0, [(0, 9), (0, 2), (2, 8), (2, 1), (8, 7), (7, 3), (3, 6), (3, 5), (3, 4)]),
  (21, 0, [(0, 9), (0, 8), (0, 7), (0, 6), (0, 4), (6, 5), (4, 3), (3, 1), (1, 2)]),
  (24, 0, [(0, 9), (0, 8), (0, 6), (8, 7), (6, 5), (6, 2), (6, 1), (5, 3), (3, 4)]),
  (25, 0, [(0, 9), (0, 8), (0, 6), (0, 5), (0, 4), (8, 7), (4, 3), (3, 1), (1, 2)]),
  (26, 0, [(0, 9), (0, 8), (0, 6), (8, 7), (6, 5), (5, 1), (1, 4), (1, 3), (1, 2)]),
  (34, 0, [(0, 5), (0, 4), (5, 9), (5, 7), (5, 6), (4, 3), (7, 8), (3, 1), (1, 2)]),
  (5, 10, [(0, 9), (0, 2), (2, 8), (2, 4), (2, 3), (2, 1), (8, 7), (4, 5), (5, 6)]),
  (1, 11, [(0, 9), (0, 2), (9, 8), (2, 6), (2, 1), (6, 7), (6, 5), (5, 3), (3, 4)]),
  (14, 24, [(0, 9), (0, 8), (0, 6), (0, 2), (0, 1), (8, 7), (6, 5), (2, 3), (3, 4)]),
  (2, 25, [(0, 9), (0, 8), (0, 4), (8, 7), (4, 6), (4, 5), (4, 3), (3, 1), (1, 2)]),
  (37, 34, [(0, 8), (0, 1), (8, 9), (8, 7), (1, 5), (1, 3), (1, 2), (5, 6), (3, 4)]),
  (7, 5, [(0, 9), (0, 8), (0, 7), (0, 2), (2, 6), (2, 4), (2, 3), (2, 1), (4, 5)]),
  (9, 5, [(0, 9), (0, 2), (2, 8), (2, 7), (2, 6), (2, 4), (2, 3), (2, 1), (4, 5)]),
  (19, 5, [(0, 9), (0, 8), (0, 7), (0, 6), (6, 5), (5, 4), (5, 1), (4, 2), (2, 3)]),
  (23, 5, [(0, 9), (0, 8), (0, 6), (0, 5), (8, 7), (5, 4), (5, 1), (4, 2), (2, 3)]),
  (27, 5, [(0, 9), (0, 8), (0, 6), (8, 7), (6, 5), (5, 4), (5, 1), (4, 2), (2, 3)]),
  (29, 5, [(0, 5), (5, 9), (5, 7), (5, 6), (5, 4), (5, 1), (7, 8), (4, 2), (2, 3)]),
  (3, 1, [(0, 9), (0, 4), (0, 3), (0, 2), (9, 8), (9, 5), (2, 1), (8, 6), (6, 7)]),
  (22, 1, [(0, 9), (0, 6), (0, 4), (9, 8), (6, 7), (6, 5), (4, 3), (3, 1), (1, 2)]),
  (30, 1, [(0, 6), (6, 8), (6, 7), (6, 5), (6, 2), (6, 1), (8, 9), (5, 3), (3, 4)]),
  (33, 1, [(0, 6), (0, 5), (0, 4), (6, 8), (6, 7), (4, 3), (8, 9), (3, 1), (1, 2)]),
  (35, 1, [(0, 6), (6, 8), (6, 7), (6, 5), (8, 9), (5, 1), (1, 4), (1, 3), (1, 2)]),
  (18, 14, [(0, 9), (0, 4), (0, 2), (0, 1), (4, 8), (4, 3), (8, 7), (7, 5), (5, 6)]),
  (31, 14, [(0, 2), (0, 1), (2, 3), (3, 9), (3, 7), (3, 6), (3, 5), (3, 4), (7, 8)]),
  (13, 2, [(0, 9), (0, 2), (2, 8), (2, 1), (8, 7), (7, 6), (7, 3), (6, 4), (4, 5)]),
  (41, 37, [(0, 8), (0, 1), (8, 9), (8, 7), (1, 2), (2, 6), (6, 5), (5, 3), (3, 4)]),
  (6, 9, [(0, 9), (0, 2), (9, 8), (2, 6), (2, 4), (2, 3), (2, 1), (6, 7), (4, 5)]),
  (16, 23, [(0, 9), (0, 8), (0, 4), (0, 2), (0, 1), (8, 7), (4, 6), (4, 5), (2, 3)]),
  (39, 29, [(0, 8), (0, 1), (8, 9), (8, 7), (1, 5), (5, 6), (5, 4), (4, 2), (2, 3)]),
  (15, 30, [(0, 6), (0, 2), (0, 1), (6, 8), (6, 7), (6, 5), (2, 3), (8, 9), (3, 4)]),
  (38, 33, [(0, 8), (0, 1), (8, 9), (1, 7), (1, 3), (1, 2), (7, 6), (3, 4), (4, 5)]),
  (20, 6, [(0, 9), (0, 6), (9, 8), (6, 7), (6, 5), (5, 4), (5, 1), (4, 2), (2, 3)]),
  (28, 6, [(0, 6), (0, 5), (6, 8), (6, 7), (5, 4), (5, 1), (8, 9), (4, 2), (2, 3)]),
  (36, 6, [(0, 6), (6, 8), (6, 7), (6, 5), (8, 9), (5, 4), (5, 1), (4, 2), (2, 3)]),
  (17, 16, [(0, 9), (0, 4), (0, 2), (0, 1), (4, 8), (4, 6), (4, 5), (4, 3), (6, 7)]),
  (32, 16, [(0, 2), (0, 1), (2, 3), (3, 9), (3, 7), (3, 4), (7, 8), (7, 6), (4, 5)]),
  (40, 39, [(0, 8), (0, 1), (8, 9), (8, 7), (1, 2), (2, 6), (2, 4), (2, 3), (4, 5)])]

/-! END DATA -/

/-! ## Theorems -/

lemma pairs6_all : AllPairs pairs6 := by unfold AllPairs; decide +kernel

lemma pairs8_all : AllPairs pairs8 := by unfold AllPairs; decide +kernel

/-- The six points have exactly 11 plane perfect matchings. -/
theorem sixPoint_card : Nat.card (Matching (crossing pts)) = 11 := by
  rw [crossing_pts]
  exact card_of_okList crS crS_unordered 3 rfl matsS (by decide +kernel) (by decide +kernel)

/-- For the six points the graph of the plane spanning paths is connected. -/
theorem sixPoint_path_connected : (DCG (crossing pts) IsSpanningPath).Connected := by
  rw [crossing_pts]
  exact connected_of_okAll crS crS_unordered (fun _ => okPath_spec) 3 rfl matsS certS (by decide +kernel)
    (by decide +kernel)

/-- A convex 6-gon, 8-gon and 10-gon have 5, 14 and 42 plane perfect matchings. -/
theorem convex6_card {P : Fin 6 → ℝ × ℝ} (hP : ConvexPolygon P) :
    Nat.card (Matching (crossing P)) = 5 := by
  rw [crossing_convex hP]
  exact card_of_okList ilv ilv_unordered 3 rfl mats6 (by decide +kernel) (by decide +kernel)

theorem convex8_card {P : Fin 8 → ℝ × ℝ} (hP : ConvexPolygon P) :
    Nat.card (Matching (crossing P)) = 14 := by
  rw [crossing_convex hP]
  exact card_of_okList ilv ilv_unordered 4 rfl mats8 (by decide +kernel) (by decide +kernel)

theorem convex10_card {P : Fin 10 → ℝ × ℝ} (hP : ConvexPolygon P) :
    Nat.card (Matching (crossing P)) = 42 := by
  rw [crossing_convex hP]
  exact card_of_okList ilv ilv_unordered 5 rfl mats10 (by decide +kernel) (by decide +kernel)

/-- In a convex 6-gon no two different matchings have a common disjoint compatible plane spanning
tree. -/
theorem convex6_isolated {P : Fin 6 → ℝ × ℝ} (hP : ConvexPolygon P)
    (M N : Matching (crossing P)) : ¬ (DCG (crossing P) IsTree).Adj M N := by
  revert M N
  rw [crossing_convex hP]
  intro M N h
  have hm : (pms ilv 3 (List.finRange 6) [] == mats6) = true := by decide +kernel
  have hc : ∀ i < mats6.length, ∀ j < mats6.length, i = j ∨
      noTree ilv pairs6 0 (mats6.getD i []) (mats6.getD j []) = true := by decide +kernel
  obtain ⟨i, hi, hM⟩ := mats_complete ilv 3 rfl mats6 hm M
  obtain ⟨j, hj, hN⟩ := mats_complete ilv 3 rfl mats6 hm N
  obtain ⟨hne, H, h1, h2, h3, h4⟩ := h
  rcases hc i hi j hj with h | h
  · subst h
    exact hne (Subtype.ext (hM.trans hN.symm))
  · rw [hM] at h3
    rw [hN] at h4
    exact noTree_spec ilv pairs6_all h h2 h3 h4 h1.connected

/-- The graph of the plane spanning trees of a convex 6-gon is not connected. -/
theorem convex6_disconnected {P : Fin 6 → ℝ × ℝ} (hP : ConvexPolygon P) :
    ¬ (DCG (crossing P) IsTree).Connected := by
  intro hc
  have h5 := convex6_card hP
  have : Finite (Matching (crossing P)) := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial (Matching (crossing P)) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨M, N, hMN⟩ := exists_pair_ne (Matching (crossing P))
  obtain ⟨p⟩ := hc.preconnected M N
  cases p with
  | nil => exact hMN rfl
  | cons h _ => exact convex6_isolated hP _ _ h

/-- The graph of the plane spanning trees of a convex 8-gon has exactly three components, with
8, 3 and 3 matchings. -/
theorem convex8_components {P : Fin 8 → ℝ × ℝ} (hP : ConvexPolygon P) :
    ∃ A B C : Matching (crossing P),
      {M | (DCG (crossing P) IsTree).Reachable A M}.ncard = 8 ∧
      {M | (DCG (crossing P) IsTree).Reachable B M}.ncard = 3 ∧
      {M | (DCG (crossing P) IsTree).Reachable C M}.ncard = 3 ∧
      ¬ (DCG (crossing P) IsTree).Reachable A B ∧ ¬ (DCG (crossing P) IsTree).Reachable A C ∧
      ¬ (DCG (crossing P) IsTree).Reachable B C ∧
      ∀ M, (DCG (crossing P) IsTree).Reachable A M ∨ (DCG (crossing P) IsTree).Reachable B M ∨
        (DCG (crossing P) IsTree).Reachable C M := by
  rw [crossing_convex hP]
  have hm : (pms ilv 4 (List.finRange 8) [] == mats8) = true := by decide +kernel
  have hl : okList ilv mats8 = true := by decide +kernel
  obtain ⟨A, hA⟩ := okClass_spec ilv ilv_unordered pairs8_all (r := 0) 4 rfl mats8 hm cls8_0 cert8_0 (by decide +kernel)
  obtain ⟨B, hB⟩ := okClass_spec ilv ilv_unordered pairs8_all (r := 0) 4 rfl mats8 hm cls8_1 cert8_1 (by decide +kernel)
  obtain ⟨C, hC⟩ := okClass_spec ilv ilv_unordered pairs8_all (r := 0) 4 rfl mats8 hm cls8_2 cert8_2 (by decide +kernel)
  have hL := hl
  simp only [okList, List.all_eq_true, Bool.and_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq] at hL
  have dis : ∀ (S T : List ℕ), (∀ i ∈ S, ∀ j ∈ T, i ≠ j ∧ i < mats8.length ∧ j < mats8.length) →
      ∀ R Q : Matching (rel ilv),
      (∀ M, (DCG (rel ilv) IsTree).Reachable R M ↔ ∃ i ∈ S, M.1 = gr (mats8.getD i [])) →
      (∀ M, (DCG (rel ilv) IsTree).Reachable Q M ↔ ∃ i ∈ T, M.1 = gr (mats8.getD i [])) →
      ¬ (DCG (rel ilv) IsTree).Reachable R Q := by
    intro S T hST R Q hR hQ h
    obtain ⟨i, hi, h1⟩ := (hR Q).mp h
    obtain ⟨j, hj, h2⟩ := (hQ Q).mp (Reachable.refl _)
    obtain ⟨h3, h4, h5⟩ := hST i hi j hj
    rcases (hL i h4).2 j h5 with h6 | h6
    · exact h3 h6
    · exact differ_spec h6 (h1.symm.trans h2)
  refine ⟨A, B, C, ?_, ?_, ?_, dis _ _ (by decide +kernel) A B hA hB,
    dis _ _ (by decide +kernel) A C hA hC, dis _ _ (by decide +kernel) B C hB hC, ?_⟩
  · exact ncard_of_okList ilv ilv_unordered mats8 hl cls8_0 (by decide +kernel) (by decide +kernel) _ hA
  · exact ncard_of_okList ilv ilv_unordered mats8 hl cls8_1 (by decide +kernel) (by decide +kernel) _ hB
  · exact ncard_of_okList ilv ilv_unordered mats8 hl cls8_2 (by decide +kernel) (by decide +kernel) _ hC
  · intro M
    obtain ⟨i, hi, hM⟩ := mats_complete ilv 4 rfl mats8 hm M
    have : ∀ i < mats8.length, i ∈ cls8_0 ∨ i ∈ cls8_1 ∨ i ∈ cls8_2 := by decide +kernel
    rcases this i hi with h | h | h
    · exact Or.inl ((hA M).mpr ⟨i, h, hM⟩)
    · exact Or.inr (Or.inl ((hB M).mpr ⟨i, h, hM⟩))
    · exact Or.inr (Or.inr ((hC M).mpr ⟨i, h, hM⟩))

/-- The graph of the plane spanning trees of a convex 8-gon is not connected. -/
theorem convex8_disconnected {P : Fin 8 → ℝ × ℝ} (hP : ConvexPolygon P) :
    ¬ (DCG (crossing P) IsTree).Connected := by
  intro hc
  obtain ⟨A, B, _, _, _, _, h, _⟩ := convex8_components hP
  exact h (hc.preconnected A B)

/-- The graph of the plane spanning trees of a convex 10-gon is connected. -/
theorem convex10_connected {P : Fin 10 → ℝ × ℝ} (hP : ConvexPolygon P) :
    (DCG (crossing P) IsTree).Connected := by
  rw [crossing_convex hP]
  exact connected_of_okAll ilv ilv_unordered (fun _ => okTree_spec (r := 0)) 5 rfl mats10 cert10
    (by decide +kernel) (by decide +kernel)

/-- Convex polygons exist: the points `(i, i^2)`. -/
theorem convexPolygon_parabola (n : ℕ) :
    ConvexPolygon fun i : Fin n => ((i.val : ℝ), (i.val : ℝ) ^ 2) := by
  intro i j k hij hjk
  have h1 : (i.val : ℝ) < j.val := by exact_mod_cast hij
  have h2 : (j.val : ℝ) < k.val := by exact_mod_cast hjk
  have h3 : orient ((i.val : ℝ), (i.val : ℝ) ^ 2) ((j.val : ℝ), (j.val : ℝ) ^ 2)
      ((k.val : ℝ), (k.val : ℝ) ^ 2) =
      ((j.val : ℝ) - i.val) * ((k.val : ℝ) - j.val) * ((k.val : ℝ) - i.val) := by
    simp only [orient]; ring
  rw [h3]
  have := sub_pos.mpr h1
  have := sub_pos.mpr h2
  have : (0 : ℝ) < k.val - i.val := by linarith
  positivity

end GG16

#print axioms GG16.cross_iff_openSegment
#print axioms GG16.pms_complete
#print axioms GG16.crossing_convex
#print axioms GG16.crossing_pts
#print axioms GG16.pts_generalPosition
#print axioms GG16.sixPoint_card
#print axioms GG16.sixPoint_path_connected
#print axioms GG16.convexPolygon_parabola
#print axioms GG16.convex6_card
#print axioms GG16.convex6_isolated
#print axioms GG16.convex6_disconnected
#print axioms GG16.convex8_card
#print axioms GG16.convex8_components
#print axioms GG16.convex8_disconnected
#print axioms GG16.convex10_card
#print axioms GG16.convex10_connected
