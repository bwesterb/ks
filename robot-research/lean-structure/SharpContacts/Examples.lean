import Exchange.Examples
import SharpContacts.Main

/-!
# The lower bounds, the theorem, and controls

1. `attained`: the 31 rays of Conway and Kochen have eight, nine and ten bases with exactly 25, 31 and 38 pairs (the lists of the text).  Nothing is assumed.
2. `sharpPairs`: the theorem of 056bp40; what it assumes is in `Main.lean`.
3. `exists_shared`: eight bases on 22 rays with 26 pairs and nine bases on 26 rays with 32 pairs exist, with the graphs 2 and 13 of the list: so 25 and 31 are false without "no colouring", and `IsGraph` can be met.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace SharpContacts.Examples

/-! ### Conway and Kochen -/

section
open Exchange.Examples

/-- The bases 2, 3, 5, 10, ..., 16 of the text; the first nine are its list of nine. -/
def b10 : Fin 10 → Fin 3 → Fin 31 := ![![15, 6, 5], ![15, 7, 1], ![20, 10, 0], ![23, 16, 9], ![25, 14, 11], ![26, 21, 2], ![27, 24, 0], ![28, 19, 4], ![29, 17, 3], ![30, 13, 3]]
def b9 : Fin 9 → Fin 3 → Fin 31 := fun i => b10 i.castSucc
/-- The bases 1, 6, 8, 10, 11, 13, 14, 16 of the text. -/
def b8 : Fin 8 → Fin 3 → Fin 31 := ![![15, 4, 2], ![20, 11, 8], ![21, 18, 10], ![23, 16, 9], ![25, 14, 11], ![27, 24, 0], ![28, 19, 4], ![30, 13, 3]]

theorem ck_rays : RealRays ck := ⟨ck_isKS.ne_zero, ck_isKS.not_parallel⟩

theorem ck_bases {n : ℕ} {e : Fin n → Fin 3 → Fin 31} (h1 : ∀ i a b, a ≠ b → e i a ≠ e i b ∧ dot (z (e i a)) (z (e i b)) = 0) (h2 : ∀ i j, i ≠ j → ∃ a, ∀ b, e i a ≠ e j b) : Bases ck e where
  rays := ck_rays
  inj i a b k := by by_contra ab; exact (h1 i a b ab).1 k
  base i a b ab := ck_orth.2 (h1 i a b ab).2
  different i j k := by
    by_contra ij
    obtain ⟨a, ha⟩ := h2 i j ij
    have : e i a ∈ setOf e j := by rw [← k]; exact mem_setOf.2 ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := mem_setOf.1 this
    exact ha b hb.symm

theorem ck_touching {n : ℕ} (e : Fin n → Fin 3 → Fin 31) :
    (touching ck e).card = (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ (∀ a b, e p.1 a ≠ e p.2 b) ∧ ∃ a b, dot (z (e p.1 a)) (z (e p.2 b)) = 0).card := by
  congr 1; ext p
  rw [mem_touching, mem_filter]
  unfold Marked Share
  simp only [ne_eq, ck_orth, mem_univ, true_and]
  push Not
  exact Iff.rfl

/-- **The lower bounds.** -/
theorem attained : Attained 31 8 25 ∧ Attained 31 9 31 ∧ Attained 31 10 38 :=
  ⟨⟨ck, b8, ck_isKS, ck_bases (by decide +kernel) (by decide +kernel), by rw [ck_touching]; decide +kernel⟩,
   ⟨ck, b9, ck_isKS, ck_bases (by decide +kernel) (by decide +kernel), by rw [ck_touching]; decide +kernel⟩,
   ⟨ck, b10, ck_isKS, ck_bases (by decide +kernel) (by decide +kernel), by rw [ck_touching]; decide +kernel⟩⟩

end

/-- **056bp40.** -/
theorem sharpPairs (H1 : EighthFour) (H2 : EightSearch) (H8 : ExtremeEights.NoEight 31) (G8 : EightGraphs) (G9 : NineGraphs) (H : Extensions) : SharpPairs :=
  have ⟨a, b, c⟩ := upper H1 H2 H8 G8 G9 H
  have ⟨a', b', c'⟩ := attained
  ⟨⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩⟩

/-- The same with the hypotheses of 056bp35 written out. -/
theorem sharpPairs' (H1 : EighthFour) (H2 : EightSearch) (H3 : ExtremeEights.LowEight) (H4 : ExtremeEights.EightExtensions) (G8 : EightGraphs) (G9 : NineGraphs) (H : Extensions) : SharpPairs :=
  sharpPairs H1 H2 (ExtremeEights.noEight H1 H2 H3 H4) G8 G9 H

/-! ### 26 and 32 pairs do occur -/

/-- Rays in the coordinates of `search/coords.py`: the first axis is scaled by `√2`. -/
def dt (p q : Fin 3 → ℤ) : ℤ := 2 * p 0 * q 0 + p 1 * q 1 + p 2 * q 2
noncomputable def vec (p : Fin 3 → ℤ) : E := !₂[√2 * p 0, (p 1 : ℝ), (p 2 : ℝ)]

theorem inner_vec (p q : Fin 3 → ℤ) : ⟪vec p, vec q⟫_ℝ = (dt p q : ℤ) := by
  have s : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  simp only [vec, PiLp.inner_apply, Fin.sum_univ_three, dt]
  simp
  linear_combination (p 0 * q 0 : ℝ) * s

theorem zero_iff (p q : Fin 3 → ℤ) : ⟪vec p, vec q⟫_ℝ = 0 ↔ dt p q = 0 := by rw [inner_vec]; exact Int.cast_eq_zero

variable {n T : ℕ} {f : Fin n → Fin 3 → ℤ}

theorem rays (h0 : ∀ i, dt (f i) (f i) ≠ 0) (h : ∀ i j, i ≠ j → dt (f i) (f j) * dt (f i) (f j) ≠ dt (f i) (f i) * dt (f j) (f j)) : RealRays fun i => vec (f i) := by
  refine ⟨fun n z => h0 n ((zero_iff _ _).1 (by have z : vec (f n) = 0 := z; rw [z, inner_zero_left])), fun n k nk r e => h n k nk ?_⟩
  have h1 := inner_vec (f n) (f k); have h2 := inner_vec (f k) (f k); have h0 := inner_vec (f n) (f n)
  have e : vec (f k) = r • vec (f n) := e
  rw [e, real_inner_smul_right, h0] at h1
  rw [e, real_inner_smul_left, real_inner_smul_right, h0] at h2
  have : ((dt (f n) (f k) * dt (f n) (f k) : ℤ) : ℝ) = ((dt (f n) (f n) * dt (f k) (f k) : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_mul, ← h1, ← h2]; ring
  exact_mod_cast this

theorem bases (hx : RealRays fun i => vec (f i)) {e : Fin T → Fin 3 → Fin n} (h1 : ∀ i a b, a ≠ b → e i a ≠ e i b ∧ dt (f (e i a)) (f (e i b)) = 0) (h2 : ∀ i j, i ≠ j → ∃ a, ∀ b, e i a ≠ e j b) : Bases (fun i => vec (f i)) e where
  rays := hx
  inj i a b k := by by_contra ab; exact (h1 i a b ab).1 k
  base i a b ab := (zero_iff _ _).2 (h1 i a b ab).2
  different i j k := by
    by_contra ij
    obtain ⟨a, ha⟩ := h2 i j ij
    have : e i a ∈ setOf e j := by rw [← k]; exact mem_setOf.2 ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := mem_setOf.1 this
    exact ha b hb.symm

theorem card_touching (e : Fin T → Fin 3 → Fin n) :
    (touching (fun i => vec (f i)) e).card = (univ.filter fun p : Fin T × Fin T => p.1 < p.2 ∧ (∀ a b, e p.1 a ≠ e p.2 b) ∧ ∃ a b, dt (f (e p.1 a)) (f (e p.2 b)) = 0).card := by
  congr 1; ext p
  rw [mem_touching, mem_filter]
  unfold Marked Share
  simp only [ne_eq, zero_iff, mem_univ, true_and]
  push Not
  exact Iff.rfl

/-- The 22 rays of the graph 2. -/
def r22 : Fin 22 → Fin 3 → ℤ := ![![1, 0, 2], ![1, -1, 1], ![1, 0, 1], ![0, 1, -3], ![1, 1, -3], ![1, 1, 0], ![4, 1, -3], ![2, 1, 1], ![0, 0, 1], ![0, 1, 1], ![1, 1, 1], ![1, 1, 3], ![1, -5, 1], ![1, -3, -1], ![1, -2, -2], ![0, 3, 1], ![0, 1, -1], ![0, 1, 0], ![1, 0, -2], ![1, 0, 0], ![1, -2, 0], ![1, 1, -1]]
def e8 : Fin 8 → Fin 3 → Fin 22 := ![![0, 13, 21], ![1, 9, 21], ![2, 17, 18], ![3, 15, 19], ![4, 10, 20], ![5, 8, 20], ![6, 11, 12], ![7, 14, 16]]

/-- The 26 rays of the graph 13. -/
def r26 : Fin 26 → Fin 3 → ℤ := ![![1, 0, -1], ![2, 3, 1], ![1, -3, 1], ![1, -1, 3], ![0, 1, -1], ![1, 0, 0], ![1, -2, 0], ![1, -1, 1], ![1, 1, -1], ![3, -1, 1], ![1, 3, -3], ![3, 1, 3], ![1, 5, -1], ![1, 2, 0], ![3, -6, -4], ![1, -2, -8], ![4, -3, -7], ![1, 1, 0], ![0, 0, 1], ![0, 1, 0], ![1, 1, 1], ![1, 0, 2], ![1, 0, -2], ![1, -2, 2], ![1, -1, -1], ![0, 1, 1]]
def e9 : Fin 9 → Fin 3 → Fin 26 := ![![0, 19, 21], ![1, 16, 23], ![2, 20, 22], ![3, 13, 24], ![4, 5, 25], ![6, 17, 18], ![7, 8, 25], ![9, 12, 15], ![10, 11, 14]]

set_option maxRecDepth 100000 in
/-- **26 pairs on eight bases and 32 on nine bases occur**, with shared rays; both sets of rays have a colouring (`graph_colour`). -/
theorem exists_shared :
    (∃ (x : Fin 22 → E) (e : Fin 8 → Fin 3 → Fin 22), Bases x e ∧ (touching x e).card = 26 ∧ IsGraph x 2 id ∧ ∃ i j, i ≠ j ∧ Share e i j) ∧
    (∃ (x : Fin 26 → E) (e : Fin 9 → Fin 3 → Fin 26), Bases x e ∧ (touching x e).card = 32 ∧ IsGraph x 13 id ∧ ∃ i j, i ≠ j ∧ Share e i j) := by
  refine ⟨⟨fun i => vec (r22 i), e8, bases (rays (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel), by rw [card_touching]; decide +kernel, ⟨Function.injective_id, ?_⟩, ?_⟩,
    ⟨fun i => vec (r26 i), e9, bases (rays (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel), by rw [card_touching]; decide +kernel, ⟨Function.injective_id, ?_⟩, ?_⟩⟩
  · have : ∀ i j : Fin 22, dt (r22 i) (r22 j) = 0 ↔ ((graph 2).getD i 0).testBit j = true := by decide +kernel
    exact fun i j => (zero_iff _ _).trans (this i j)
  · unfold Share; decide +kernel
  · have : ∀ i j : Fin 26, dt (r26 i) (r26 j) = 0 ↔ ((graph 13).getD i 0).testBit j = true := by decide +kernel
    exact fun i j => (zero_iff _ _).trans (this i j)
  · unfold Share; decide +kernel

/-! ### The bound for anchors -/

/-- `anchor_le` is false without "no four-cycle": four vertices all joined, two of them old. -/
theorem anchor_needs : ∃ (Q O : Finset (Fin 4)) (v : Fin 4), Disjoint Q O ∧ v ∈ O ∧ Anchor (⊤ : SimpleGraph (Fin 4)) Q v ∧ (sup (⊤ : SimpleGraph (Fin 4)) Q v).card < mixedDeg (⊤ : SimpleGraph (Fin 4)) Q O v + 2 := by
  classical
  refine ⟨{0, 1}, {2, 3}, 2, by decide, by decide, ⟨0, by decide, 1, by decide, by decide, by decide, by decide⟩, ?_⟩
  have s : (sup (⊤ : SimpleGraph (Fin 4)) {0, 1} 2).card ≤ 2 := by
    have : sup (⊤ : SimpleGraph (Fin 4)) {0, 1} 2 ⊆ {0, 1} := fun p hp => (mem_sup.1 hp).1
    exact card_le_card this
  have m : 0 < mixedDeg (⊤ : SimpleGraph (Fin 4)) {0, 1} {2, 3} 2 := card_pos.2 ⟨3, mem_filter.2 ⟨by decide, by decide, by decide, by decide, 0, by decide, by decide, by decide⟩⟩
  omega

end SharpContacts.Examples
