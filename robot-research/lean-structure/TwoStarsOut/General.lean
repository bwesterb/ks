import TwoStarsOut.Rows

/-!
# One star of three bases, any number of other bases

What the orbit lemma gives without any count of rays or bases: `c` a ray in exactly three bases of the list,
and bases of the list that meet no other base ("loose") and saturate the star of `c` (three right angles with
its leaves).
* at most four (`TwoStarsOut.atMostFour`);
* if the list is full, no three of them are pairwise joined (`noTriangle`);
* for any list: if three of them are pairwise joined, the squared cosines of `c` with some ray of one of
  them is `1/6` (`jointHeights`; the others are then `1/2` and `1/3`).
-/

open scoped InnerProductSpace

namespace TwoStarsOut

open Classical TriangleRules NoFourfold
open StarBases (un)

/-- A loose base of `T` that saturates the star of `c`. -/
structure Saturates {V : Type} (x : V → E) (T : Finset (Finset V)) (c : V) (B : Finset V) : Prop where
  mem : B ∈ T
  notMem : c ∉ B
  loose : ∀ s ∈ T, s ≠ B → Disjoint s B
  three : 3 ≤ e (orthGraph x) T (leaves T c) B

/-- **No three joined** (full list): `T` contains every orthogonal triple of the rays, `c` lies in exactly three
of them.  Of three different loose bases that saturate the star of `c`, some two have no right angle between
them. -/
def NoTriangle : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (c : V), BowTies.IsRays x →
    (∀ t, t ∈ T ↔ (orthGraph x).IsNClique 3 t) → (through T c).card = 3 →
    ∀ A B C, Saturates x T c A → Saturates x T c B → Saturates x T c C → A ≠ B → A ≠ C → B ≠ C →
      ¬(Jn x A B ∧ Jn x A C ∧ Jn x B C)

/-- **Three joined** (any list): then one of the three bases has a ray at `cos² = 1/6` from `c`. -/
def JointHeights : Prop :=
  ∀ {V : Type} (x : V → E) (T : Finset (Finset V)) (c : V), BowTies.IsRays x →
    (∀ t ∈ T, (orthGraph x).IsNClique 3 t) → (through T c).card = 3 →
    ∀ A B C, Saturates x T c A → Saturates x T c B → Saturates x T c C → A ≠ B → A ≠ C → B ≠ C →
      Jn x A B → Jn x A C → Jn x B C →
      ∃ D, (D = A ∨ D = B ∨ D = C) ∧ ∃ b ∈ D, ⟪un (x c), un (x b)⟫_ℝ ^ 2 = 1 / 6

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {c : V}

/-- The pattern of three such bases. -/
lemma pattern (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t)
    (h3 : (through T c).card = 3) {A B C : Finset V} (sA : Saturates x T c A) (sB : Saturates x T c B)
    (sC : Saturates x T c C) (AB : A ≠ B) (AC : A ≠ C) (BC : B ≠ C) :
    ∃ l l' A' B' C' g g' g'' d, Star x T c l l' ∧ Pat x c l l' A' B' C' g g' g'' d ∧
      ({A', B', C'} : Finset (Finset V)) = {A, B, C} ∧ A' ≠ B' ∧ A' ≠ C' ∧
      ∀ b ∈ A', ⟪x c, x b⟫_ℝ ≠ 0 := by
  obtain ⟨l, l', hs⟩ := exists_star hT h3
  have dis : ∀ {D}, Saturates x T c D → ∀ s ∈ through T c, Disjoint s D := fun sD s hs =>
    sD.loose s (mem_through.1 hs).1 fun h => sD.notMem (h ▸ (mem_through.1 hs).2)
  obtain ⟨g, gA⟩ := exists_sat hx hT hs sA.mem (dis sA) sA.three
  obtain ⟨g', gB⟩ := exists_sat hx hT hs sB.mem (dis sB) sB.three
  obtain ⟨g'', gC⟩ := exists_sat hx hT hs sC.mem (dis sC) sC.three
  have nA := sat_ne hx hT hs sA.mem (dis sA) sA.three
  have nB := sat_ne hx hT hs sB.mem (dis sB) sB.three
  have nC := sat_ne hx hT hs sC.mem (dis sC) sC.three
  obtain ⟨A', B', C', h, h', h'', d, hp, e⟩ := exists_pat hx hT hs sA.mem sB.mem sC.mem
    (sB.loose A sA.mem AB) (sC.loose A sA.mem AC) (sC.loose B sB.mem BC) gA gB gC nA nB nC
  have card3 : ({A', B', C'} : Finset (Finset V)).card = 3 := by
    rw [e, Finset.card_eq_three]; exact ⟨A, B, C, AB, AC, BC, rfl⟩
  refine ⟨l, l', A', B', C', h, h', h'', d, hs, hp, e, ?_, ?_, ?_⟩
  · rintro rfl
    have := Finset.card_le_two (a := A') (b := C'); simp at card3; omega
  · rintro rfl
    have := Finset.card_le_two (a := A') (b := B')
    rw [show ({A', B', A'} : Finset (Finset V)) = {A', B'} by ext; simp; tauto] at card3; omega
  · have : A' = A ∨ A' = B ∨ A' = C := by
      have := (Finset.ext_iff.1 e A').1 (by simp); simpa using this
    rcases this with rfl | rfl | rfl
    · exact nA
    · exact nB
    · exact nC
end

theorem noTriangle : NoTriangle := by
  intro V x T c hx hT h3 A B C sA sB sC AB AC BC ⟨j1, j2, j3⟩
  have hT' : ∀ t ∈ T, (orthGraph x).IsNClique 3 t := fun t ht => (hT t).1 ht
  obtain ⟨l, l', A', B', C', g, g', g'', d, hs, hp, e, AB', -, nA⟩ := pattern hx hT' h3 sA sB sC AB AC BC
  have m : ∀ D ∈ ({A', B', C'} : Finset (Finset V)), D = A ∨ D = B ∨ D = C := fun D hD => by
    rw [e] at hD; simpa using hD
  have mA := m A' (by simp)
  have mB := m B' (by simp)
  have st : ∀ {D}, D = A ∨ D = B ∨ D = C → Saturates x T c D := by
    rintro D (rfl | rfl | rfl) <;> assumption
  have j : Jn x A' B' := by
    rcases mA with rfl | rfl | rfl <;> rcases mB with rfl | rfl | rfl
    · exact absurd rfl AB'
    · exact j1
    · exact j2
    · exact j1.symm
    · exact absurd rfl AB'
    · exact j3
    · exact j2.symm
    · exact j3.symm
    · exact absurd rfl AB'
  have sA' := st mA
  have sB' := st mB
  obtain ⟨i, hi⟩ := hp.opp hx hT' sA'.mem nA j
  obtain ⟨m, hm, vm⟩ : ∃ m, (orthGraph x).Adj m (g i) ∧ (orthGraph x).Adj c m := by
    rcases hp.sA.leaf i with h | h
    · exact ⟨_, h, hs.cl i⟩
    · exact ⟨_, h, hs.cl' i⟩
  have dm : ⟪d, x m⟫_ℝ = 0 := (hp.centre hx _).2 vm.2
  have m2 : ⟪x m, x (g' i)⟫_ℝ = 0 := by
    rw [(hp.ab i).inner]
    unfold half
    rw [inner_sub_right, inner_smul_right, hm.2, real_inner_comm d (x m), dm]; ring
  have mne : m ≠ g' i := by
    rintro rfl
    have h1 := (hp.ab i).inner (x (g i)) |>.1 (by rw [real_inner_comm]; exact hm.2)
    have h2 := (hp.ab i).inner d |>.1 dm
    unfold half at h1 h2
    rw [inner_sub_right, inner_smul_right, hp.unit hx] at h2
    exact nA _ (hp.sA.mem i) ((hp.centre hx _).1 (by linarith))
  have cl : (orthGraph x).IsNClique 3 {g i, g' i, m} :=
    SimpleGraph.is3Clique_triple_iff.2 ⟨hi, hm.symm,
      SimpleGraph.Adj.symm (show (orthGraph x).Adj m (g' i) from ⟨mne, m2⟩)⟩
  have ht := (hT _).2 cl
  by_cases e : ({g i, g' i, m} : Finset V) = A'
  · have : g' i ∈ A' := e ▸ by simp
    exact Finset.disjoint_left.1 (sB'.loose A' sA'.mem AB') this (hp.sB.mem i)
  · exact Finset.disjoint_left.1 (sA'.loose _ ht e) (by simp) (hp.sA.mem i)

theorem jointHeights : JointHeights := by
  intro V x T c hx hT h3 A B C sA sB sC AB AC BC j1 j2 j3
  obtain ⟨l, l', A', B', C', g, g', g'', d, hs, hp, e, AB', AC', nA⟩ := pattern hx hT h3 sA sB sC AB AC BC
  have m : ∀ D ∈ ({A', B', C'} : Finset (Finset V)), D = A ∨ D = B ∨ D = C := fun D hD => by
    rw [e] at hD; simpa using hD
  have mA := m A' (by simp)
  have jj : ∀ {D D'}, D = A ∨ D = B ∨ D = C → D' = A ∨ D' = B ∨ D' = C → D ≠ D' → Jn x D D' := by
    rintro D D' (rfl | rfl | rfl) (rfl | rfl | rfl) h
    · exact absurd rfl h
    · exact j1
    · exact j2
    · exact j1.symm
    · exact absurd rfl h
    · exact j3
    · exact j2.symm
    · exact j3.symm
    · exact absurd rfl h
  have hA : A' ∈ T := by
    rcases mA with rfl | rfl | rfl
    · exact sA.mem
    · exact sB.mem
    · exact sC.mem
  obtain ⟨k, hk⟩ := hp.sixth hx hT hA nA (jj mA (m B' (by simp)) AB') (jj mA (m C' (by simp)) AC')
  refine ⟨A', mA, g k, hp.sA.mem k, ?_⟩
  rcases hp.dd with h | h <;> rw [h] at hk
  · exact hk
  · rw [inner_neg_left, neg_sq] at hk; exact hk

end TwoStarsOut
