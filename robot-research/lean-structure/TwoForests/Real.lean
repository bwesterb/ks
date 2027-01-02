import TwoForests.Count
import TwoForests.Pentagons
import IntegralTurns.Space
import IntegralTurns.Colour

/-!
# Real rays: the theorem of 081h

`x : V → E` are nonzero real vectors on different lines; a frame (`FrameRings.Frame`) is a base or a right angle in no base; `L v` is the name of the label of `v`.
`Turns x L O P` lists what section 1 and 081c say about the turns; `O`, `P` are valuation rings of the real numbers, over 3 and over `q`.
-/

open scoped InnerProductSpace
open IntegralTurns SimpleGraph TriangleRules BowTies FrameRings DyadicAngles

namespace TwoForests

variable {V : Type} {x : V → E} {L : V → Lab} {O P : ValuationSubring ℝ}

/-- `y` and `z` are at a right angle to `v`, different and not at a right angle to each other: a turn at `v`. -/
structure TurnAt (x : V → E) (v y z : V) : Prop where
  left : ⟪x v, x y⟫_ℝ = 0
  right : ⟪x v, x z⟫_ℝ = 0
  ne : y ≠ z
  not_orth : ⟪x y, x z⟫_ℝ ≠ 0

/-- **The hypotheses on the turns**: the table of section 1 and the type rules. -/
structure Turns (x : V → E) (L : V → Lab) (O P : ValuationSubring ℝ) : Prop where
  /-- no right angles `AD`, `AW`, `DD`, `WW` -/
  rows : ∀ u v, u ≠ v → ⟪x u, x v⟫_ℝ = 0 → (L u).IsRow → (L v).IsRow → L u = .A ∧ L v = .A ∨ L u = .D ∧ L v = .W ∨ L u = .W ∧ L v = .D
  /-- no right angle `BC` -/
  cols : ∀ u v, u ≠ v → ⟪x u, x v⟫_ℝ = 0 → (L u).IsCol → (L v).IsCol → L u = L v
  /-- at 3, `A`, `D`, `W`: zero -/
  three_row : ∀ v y z, TurnAt x v y z → (L v).IsRow → sqCos (x y) (x z) ∈ O
  /-- at 3, `B`, `C`: positive -/
  three_col : ∀ v y z, TurnAt x v y z → (L v).IsCol → sqCos (x y) (x z) ∉ O
  /-- at `q`, `B`, `C`: zero -/
  q_col : ∀ v y z, TurnAt x v y z → (L v).IsCol → sqCos (x y) (x z) ∈ P
  /-- at `q`, `A`: positive except for 45° -/
  q_A : ∀ v y z, TurnAt x v y z → L v = .A → sqCos (x y) (x z) ∈ P → sqCos (x y) (x z) = 1 / 2
  /-- two rays of label 1 do not make an angle of 45° (their squared cosine is the square of a rational number) -/
  A_square : ∀ y z, L y = .A → L z = .A → sqCos (x y) (x z) ≠ 1 / 2
  /-- at `q`, `D`: positive -/
  q_D : ∀ v y z, TurnAt x v y z → L v = .D → sqCos (x y) (x z) ∉ P
  /-- at `W` two neighbours with label 6 have the squared cosine 1/4 -/
  W_quarter : ∀ v y z, TurnAt x v y z → L v = .W → L y = .D → L z = .D → sqCos (x y) (x z) = 1 / 4
  /-- at `q`, `W`: zero -/
  q_W : ∀ v y z, TurnAt x v y z → L v = .W → sqCos (x y) (x z) ∈ P
  /-- `q` is not 2 and not 3: the number 3/4 is a unit -/
  unit : P.valuation (3 / 4) = 1

/-- Rays of two different frames with a common ray make a turn. -/
theorem turn_of_frames (hx : IsRays x) {F G : Frame (orthGraph x)} (ne : F ≠ G) {v y z : V} (h1 : v ∈ F) (h2 : v ∈ G) (h3 : y ∈ F) (h4 : z ∈ G) (yv : y ≠ v)
    (zv : z ≠ v) : TurnAt x v y z where
  left := (F.adj h1 h3 yv.symm).2
  right := (G.adj h2 h4 zv.symm).2
  ne := fun e => yv (common_unique hx ne (e ▸ h3) (e ▸ h4) h1 h2 |>.trans rfl |> fun h => by subst e; exact h)
  not_orth := fun o => by
    have yz : y ≠ z := fun e => by subst e; exact yv (common_unique hx ne h3 h4 h1 h2)
    obtain ⟨H, a, b, c⟩ := frame_of_triangle (F.adj h1 h3 yv.symm) (G.adj h2 h4 zv.symm) ⟨yz, o⟩
    exact ne ((frame_unique hx yv h3 h1 b a).trans (frame_unique hx zv h4 h2 c a).symm)

/-- The setting for the frames of the rays. -/
theorem Turns.setting (hx : IsRays x) (A : Axes x) (T : Turns x L O P) : Setting (realSystem hx A) L O P := by
  -- a fact about the turns at `v` decides the relation of two frames
  have yes : ∀ (Q : ValuationSubring ℝ) (v : V) (F G : Frame (orthGraph x)), v ∈ F → v ∈ G → (∀ y z, TurnAt x v y z → sqCos (x y) (x z) ∈ Q) → (realSystem hx A).Rel Q F G := by
    intro Q v F G h1 h2 h
    by_cases ne : F = G
    · subst ne; exact (realSystem hx A).rel_equiv.refl F
    · obtain ⟨y, hy, yv⟩ := F.exists_ne v
      obtain ⟨z, hz, zv⟩ := G.exists_ne v
      exact rel_of_one hx A h1 h2 hy yv hz zv (h y z (turn_of_frames hx ne h1 h2 hy hz yv zv))
  have cos : ∀ (Q : ValuationSubring ℝ) (F G : Frame (orthGraph x)) (y z : V), y ∈ F → z ∈ G → (realSystem hx A).Rel Q F G → sqCos (x y) (x z) ∈ Q := by
    intro Q F G y z hy hz r
    rw [sqCos_eq, sq_mem, ← entry_ray hx A hy hz]; exact r _ _
  have no : ∀ (Q : ValuationSubring ℝ) (v : V) (F G : Frame (orthGraph x)), F ≠ G → v ∈ F → v ∈ G → (∀ y z, TurnAt x v y z → sqCos (x y) (x z) ∉ Q) → ¬(realSystem hx A).Rel Q F G := by
    intro Q v F G ne h1 h2 h r
    obtain ⟨y, hy, yv⟩ := F.exists_ne v
    obtain ⟨z, hz, zv⟩ := G.exists_ne v
    exact h y z (turn_of_frames hx ne h1 h2 hy hz yv zv) (cos Q F G y z hy hz r)
  exact {
    row_row := fun u v F h1 h2 uv a b => T.rows u v uv (F.adj h1 h2 uv).2 a b
    col_col := fun u v F h1 h2 uv a b => T.cols u v uv (F.adj h1 h2 uv).2 a b
    three_col := fun v F G ne h1 h2 c => no O v F G ne h1 h2 fun y z t => T.three_col v y z t c
    three_row := fun v F G h1 h2 c => yes O v F G h1 h2 fun y z t => T.three_row v y z t c
    q_col := fun v F G h1 h2 c => yes P v F G h1 h2 fun y z t => T.q_col v y z t c
    q_A := fun a b c F G ne h1 h2 h3 h4 ab cb la lb lc r => T.A_square a c la lc (T.q_A b a c (turn_of_frames hx ne h2 h3 h1 h4 ab cb) lb (cos P F G a c h1 h4 r))
    q_D := fun v F G ne h1 h2 c => no P v F G ne h1 h2 fun y z t => T.q_D v y z t c
    q_W := fun v F G h1 h2 c => yes P v F G h1 h2 fun y z t => T.q_W v y z t c
    sine := fun d w e F G ne h1 h2 h3 h4 ld lw le => by
      have dw : d ≠ w := fun k => by rw [k, lw] at ld; cases ld
      have ew : e ≠ w := fun k => by rw [k, lw] at le; cases le
      have q := T.W_quarter w d e (turn_of_frames hx ne h2 h3 h1 h4 dw ew) lw ld le
      rw [sqCos_eq, ← entry_ray hx A h1 h4] at q
      change P.valuation (1 - (realSystem hx A).trans F G (A.place F d) (A.place G e) ^ 2) = 1
      rw [q, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]; exact T.unit }

/-- Membership in a frame. -/
def inFrame (x : V → E) (v : V) (F : Frame (orthGraph x)) : Prop := v ∈ F

theorem noSquares (hx : IsRays x) : NoSquares (inFrame x) := by
  have ad : ∀ {a b}, Near (inFrame x) a b → (orthGraph x).Adj a b := fun ⟨ne, F, h, k⟩ => F.adj h k ne
  exact fun a b c d ac bd h1 h2 h3 h4 => OneCut.noSquare_orthGraph hx a b c d ac bd (ad h1) (ad h2) (ad h3) (ad h4)

/-- Near rays are the rays at a right angle. -/
theorem near_iff {u v : V} : Near (inFrame x) u v ↔ u ≠ v ∧ ⟪x u, x v⟫_ℝ = 0 := by
  constructor
  · rintro ⟨ne, F, h, k⟩; exact F.adj h k ne
  · intro h
    obtain ⟨F, a, b⟩ := exists_frame (G := orthGraph x) h
    exact ⟨h.1, F, a, b⟩

/-- **081h, main statement for the two sides.**  Both sides are forests; a row and a column have at most one frame in common. -/
theorem Turns.sides (hx : IsRays x) (T : Turns x L O P) : Sides (inFrame x) (side L) := by
  obtain ⟨A⟩ := exists_axes hx; exact (T.setting hx A).sides

theorem Turns.forests (hx : IsRays x) (T : Turns x L O P) : ∀ b, (sideGraph (inFrame x) (side L) b).IsAcyclic := (T.sides hx).acyclic

/-- **`M = 2T + E - N + R + S`** for the number `M` of mixed frames, and `(R - 1)(S - 1) ≥ 2T + E - N + 1`.  `R` rows, `S` columns, `T` bases, `E` right angles in no base, `N` rays. -/
theorem Turns.count [Fintype V] (hx : IsRays x) (T : Turns x L O P) (deg : ∀ v, ∃ w, w ≠ v ∧ ⟪x v, x w⟫_ℝ = 0) :
    (Nat.card {F // Mixed (inFrame x) (side L) F} : ℤ) =
      2 * numBases x + numExtra x - Fintype.card V + (blocks (inFrame x) (side L) true).ncard + (blocks (inFrame x) (side L) false).ncard ∧
    2 * (numBases x : ℤ) + numExtra x - Fintype.card V + 1 ≤ ((blocks (inFrame x) (side L) true).ncard - 1) * ((blocks (inFrame x) (side L) false).ncard - 1) := by
  have S := T.sides hx
  have cover : ∀ v, ∃ F, inFrame x v F := fun v => by
    obtain ⟨w, ne, h⟩ := deg v
    obtain ⟨-, F, a, -⟩ := near_iff.2 ⟨ne.symm, h⟩; exact ⟨F, a⟩
  have full : ∀ F, ∃ v, inFrame x v F := fun F => by
    have := F.two_le
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < F.1.card); exact ⟨v, hv⟩
  have h1 := S.count cover full
  have h2 := S.le_mul
  obtain ⟨f1, f2⟩ := frames_count (x := x)
  change ∑ v, (framesAt (inFrame x) v).card = _ at f2
  rw [f1, f2] at h1
  have h1' : (Nat.card {F // Mixed (inFrame x) (side L) F} : ℤ) + Fintype.card V + (numBases x + numExtra x) =
      3 * numBases x + 2 * numExtra x + (blocks (inFrame x) (side L) true).ncard + (blocks (inFrame x) (side L) false).ncard := by exact_mod_cast h1
  have h2' : (Nat.card {F // Mixed (inFrame x) (side L) F} : ℤ) ≤ (blocks (inFrame x) (side L) true).ncard * (blocks (inFrame x) (side L) false).ncard := by exact_mod_cast h2
  exact ⟨by linarith, by linarith⟩

/-- **Pentagons and rectangles correspond bijectively.**  `Pentagons` are the sets of five rays `v 0, …, v 4` with right angles between neighbours (`near_iff`). -/
theorem Turns.bijection (hx : IsRays x) (T : Turns x L O P) :
    Set.BijOn (blocksOf (inFrame x) (side L)) (Pentagons (inFrame x)) {ρ | IsRectangle (inFrame x) (side L) ρ} := (T.sides hx).bijection (noSquares hx)

/-- **Lengths**: along a path of a column the lengths at 3 add up to the distance and each is positive, and the distance at `q` is zero; along a path of a row the lengths at `q`
add up to the distance and the distance at 3 is zero.  (Lengths are written multiplicatively.) -/
theorem Turns.lengths (hx : IsRays x) (A : Axes x) (T : Turns x L O P) {n u v F G} :
    (∀ g, Way (realSystem hx A) (fun v => (L v).IsCol) O n u v F G g → dist (realSystem hx A) O F G = g ∧ 1 < g) ∧
    (∀ g, Way (realSystem hx A) (fun v => (L v).IsCol) P n u v F G g → dist (realSystem hx A) P F G = 1) ∧
    (∀ g, Way (realSystem hx A) (fun v => (L v).IsRow) P n u v F G g → dist (realSystem hx A) P F G = g) ∧
    (∀ g, Way (realSystem hx A) (fun v => (L v).IsRow) O n u v F G g → dist (realSystem hx A) O F G = 1) :=
  have S := T.setting hx A
  ⟨fun _ w => S.col_add w, fun _ w => dist_rel (S.col_q w), fun _ w => S.row_add w, fun _ w => dist_rel (S.row_three w)⟩

end TwoForests
