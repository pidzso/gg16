import Mathlib

/-!
# Counting steps of Theorems B and D

Three steps of the paper that are pure counting.

* `three_far_indices`, `cap_indices`: the choice of three indices in the proof of Theorem D(a).
* `sigmaPts_closed`, `sigmaPts_le`, `razen_size_le`: the number of points in the proof of
  Theorem B(b).
* `diameter_recursion`: the solution of the recursion in the proof of Theorem B(a).

The geometry of these proofs is not formalized here.
-/

namespace GG16

/-! ## Theorem D(a): three indices at cyclic distance at least 4 -/

/-- Among at least nine numbers `f` with `f + 4 ≤ h` there are three, `a < b < c`, with
`b - a ≥ 4`, `c - b ≥ 4` and `a + h - c ≥ 4`. -/
theorem three_far_indices {h : ℕ} (good : Finset ℕ) (h9 : 9 ≤ good.card)
    (hlt : ∀ f ∈ good, f + 4 ≤ h) :
    ∃ a ∈ good, ∃ b ∈ good, ∃ c ∈ good, a + 4 ≤ b ∧ b + 4 ≤ c ∧ c + 4 ≤ a + h := by
  have hne : good.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hamin⟩ : ∃ a ∈ good, ∀ b ∈ good, a ≤ b :=
    ⟨good.min' hne, good.min'_mem hne, fun b hb => good.min'_le b hb⟩
  obtain ⟨c, hc, hcmax⟩ : ∃ c ∈ good, ∀ b ∈ good, b ≤ c :=
    ⟨good.max' hne, good.max'_mem hne, fun b hb => good.le_max' b hb⟩
  have key : ∃ b ∈ good, a + 4 ≤ b ∧ b + 4 ≤ c := by
    by_contra hno
    have hsub : good ⊆ Finset.Icc a (a + 3) ∪ Finset.Icc (c - 3) c := by
      intro b hb
      have h1 := hamin b hb
      have h2 := hcmax b hb
      simp only [Finset.mem_union, Finset.mem_Icc]
      by_cases h4 : a + 4 ≤ b
      · right
        by_contra h5
        exact hno ⟨b, hb, h4, by omega⟩
      · left; omega
    have hcard := Finset.card_le_card hsub
    have h5 : (Finset.Icc a (a + 3) ∪ Finset.Icc (c - 3) c).card ≤ 8 := by
      refine (Finset.card_union_le _ _).trans ?_
      simp only [Nat.card_Icc]
      omega
    omega
  obtain ⟨b, hb, h1, h2⟩ := key
  exact ⟨a, ha, b, hb, c, hc, h1, h2, by have := hlt c hc; omega⟩

/-- The choice of indices in the proof of Theorem D(a). The indices are `0, ..., h - 1`, and `bad`
is the set of the indices `a` for which the quadrilateral `R_a` contains an interior point; it has
at most `3i` elements. If `i = 0`, or if the last three indices are bad, there are three indices
that are not bad and have pairwise cyclic distance at least 4. -/
theorem cap_indices (h i : ℕ) (bad : Finset ℕ) (hh : 12 ≤ h) (hi : 3 * i + 9 ≤ h)
    (hbad : bad.card ≤ 3 * i) (hlast : i = 0 ∨ ∀ f, f < h → h ≤ f + 3 → f ∈ bad) :
    ∃ a b c, a ∉ bad ∧ b ∉ bad ∧ c ∉ bad ∧ c < h ∧ a + 4 ≤ b ∧ b + 4 ≤ c ∧ c + 4 ≤ a + h := by
  rcases hlast with h0 | hlast
  · subst h0
    have he : bad = ∅ := Finset.card_eq_zero.mp (by omega)
    subst he
    exact ⟨0, 4, 8, by simp, by simp, by simp, by omega, by omega, by omega, by omega⟩
  · have h9 : 9 ≤ (Finset.range h \ bad).card := by
      have := Finset.le_card_sdiff bad (Finset.range h)
      rw [Finset.card_range] at this
      omega
    obtain ⟨a, ha, b, hb, c, hc, h1, h2, h3⟩ :=
      three_far_indices (h := h) (Finset.range h \ bad) h9 (by
        intro f hf
        rw [Finset.mem_sdiff, Finset.mem_range] at hf
        by_contra hcon
        exact hf.2 (hlast f hf.1 (by omega)))
    rw [Finset.mem_sdiff, Finset.mem_range] at ha hb hc
    exact ⟨a, b, c, ha.2, hb.2, hc.2, hc.1, h1, h2, h3⟩

/-! ## Theorem B(b): the number of points -/

/-- The number `s_i` of points of `Σ_i` when `a_1 = ... = a_i = a`: `s_0 = 2` and
`s_i = a s_(i-1) + (a - 1) k_(i-1)` with `k_(i-1) = 2 a^(i-1)`. -/
def sigmaPts (a : ℕ) : ℕ → ℕ
  | 0 => 2
  | i + 1 => a * sigmaPts a i + (a - 1) * (2 * a ^ i)

/-- `s_d = 2 a^d + 2 d (a - 1) a^(d-1)`, multiplied by `a = b + 1`. -/
theorem sigmaPts_closed (b d : ℕ) :
    (b + 1) * sigmaPts (b + 1) d = 2 * (b + 1) ^ (d + 1) + 2 * d * b * (b + 1) ^ d := by
  induction d with
  | zero =>
    show (b + 1) * 2 = 2 * (b + 1) ^ (0 + 1) + 2 * 0 * b * (b + 1) ^ 0
    ring
  | succ d ih =>
    have e : sigmaPts (b + 1) (d + 1) =
        (b + 1) * sigmaPts (b + 1) d + (b + 1 - 1) * (2 * (b + 1) ^ d) := rfl
    rw [e, Nat.add_sub_cancel]
    have e2 : (b + 1) * ((b + 1) * sigmaPts (b + 1) d + b * (2 * (b + 1) ^ d)) =
        (b + 1) * ((b + 1) * sigmaPts (b + 1) d) + 2 * b * (b + 1) ^ (d + 1) := by ring
    rw [e2, ih]
    ring

/-- With `a = d + 1`: `s_d ≤ (2d + 2) (d + 1)^d`. -/
theorem sigmaPts_le (d : ℕ) : sigmaPts (d + 1) d ≤ (2 * d + 2) * (d + 1) ^ d := by
  have h := sigmaPts_closed d d
  have e : (d + 1) * ((2 * d + 2) * (d + 1) ^ d) =
      2 * (d + 1) ^ (d + 1) + 2 * d * d * (d + 1) ^ d + 2 * d * (d + 1) ^ d := by ring
  have key : (d + 1) * sigmaPts (d + 1) d ≤ (d + 1) * ((2 * d + 2) * (d + 1) ^ d) := by
    rw [h, e]
    exact Nat.le_add_right _ _
  exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos d)

/-- The bound `|S| ≤ s_d + 2 k_d + k_d + 1 ≤ (2d + 8) (d + 1)^d + 1` of the proof of
Theorem B(b), with `k_d = 2 (d + 1)^d`. -/
theorem razen_size_le (d : ℕ) :
    sigmaPts (d + 1) d + 2 * (2 * (d + 1) ^ d) + (2 * (d + 1) ^ d + 1) ≤
      (2 * d + 8) * (d + 1) ^ d + 1 := by
  have h := sigmaPts_le d
  have e : (2 * d + 8) * (d + 1) ^ d = (2 * d + 2) * (d + 1) ^ d + 6 * (d + 1) ^ d := by ring
  rw [e]
  omega

/-! ## Theorem B(a): the recursion -/

/-- If `δ n ≤ D` for `5 ≤ n ≤ 9` and `δ n ≤ 2 (D + 6) + max (δ ⌈n/2⌉) (δ ⌊n/2⌋)` for `n ≥ 10`,
then `δ n ≤ (2D + 12) ⌈log₂ n⌉ + D` for all `n ≥ 5`. -/
theorem diameter_recursion (δ : ℕ → ℕ) (D : ℕ) (hbase : ∀ n, 5 ≤ n → n ≤ 9 → δ n ≤ D)
    (hstep : ∀ n, 10 ≤ n → δ n ≤ 2 * (D + 6) + max (δ ((n + 1) / 2)) (δ (n / 2)))
    (n : ℕ) (hn : 5 ≤ n) : δ n ≤ (2 * D + 12) * Nat.clog 2 n + D := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h9 : n ≤ 9
    · exact (hbase n hn h9).trans (Nat.le_add_left _ _)
    · have h10 : 10 ≤ n := by omega
      have hc : Nat.clog 2 n = Nat.clog 2 ((n + 2 - 1) / 2) + 1 :=
        Nat.clog_of_two_le (by norm_num) (by omega)
      have e1 : n + 2 - 1 = n + 1 := by omega
      rw [e1] at hc
      have i1 := ih ((n + 1) / 2) (by omega) (by omega)
      have i2 := ih (n / 2) (by omega) (by omega)
      have m : Nat.clog 2 (n / 2) ≤ Nat.clog 2 ((n + 1) / 2) :=
        Nat.clog_mono_right 2 (by omega)
      have i2' : δ (n / 2) ≤ (2 * D + 12) * Nat.clog 2 ((n + 1) / 2) + D :=
        i2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ m) _)
      have mx := max_le i1 i2'
      rw [hc]
      calc δ n ≤ 2 * (D + 6) + max (δ ((n + 1) / 2)) (δ (n / 2)) := hstep n h10
        _ ≤ 2 * (D + 6) + ((2 * D + 12) * Nat.clog 2 ((n + 1) / 2) + D) :=
          Nat.add_le_add_left mx _
        _ = (2 * D + 12) * (Nat.clog 2 ((n + 1) / 2) + 1) + D := by ring

end GG16

#print axioms GG16.three_far_indices
#print axioms GG16.cap_indices
#print axioms GG16.sigmaPts_closed
#print axioms GG16.sigmaPts_le
#print axioms GG16.razen_size_le
#print axioms GG16.diameter_recursion
