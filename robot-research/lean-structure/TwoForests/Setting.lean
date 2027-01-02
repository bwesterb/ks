import TwoForests.Heights

/-!
# The setting, and lengths along each side (081h, section 2)

`Y : System K V Φ` (library IntegralTurns): frames as orthogonal matrices over a field `K`, and rays that are an axis, up to sign, of each of their frames.
`O` and `P` are two valuation rings of `K`: the places over 3 and over `q` of the text.
-/

open Matrix IntegralTurns

namespace TwoForests

/-- The names of the five labels. -/
inductive Lab | A | B | C | D | W
  deriving DecidableEq

/-- The side of the rows. -/
def Lab.IsRow (l : Lab) : Prop := l = .A ∨ l = .D ∨ l = .W
/-- The side of the columns. -/
def Lab.IsCol (l : Lab) : Prop := l = .B ∨ l = .C

theorem Lab.row_iff (l : Lab) : l.IsRow ↔ ¬l.IsCol := by cases l <;> simp [IsRow, IsCol]

variable {K : Type*} [Field K] {V Φ : Type}

/-- **What the text knows of the turns** (the table of section 1, the type rules of 081c, and the squared cosine 1/4 at `W`).
`O` is the place over 3, `P` the place over `q`. -/
structure Setting (Y : System K V Φ) (L : V → Lab) (O P : ValuationSubring K) : Prop where
  /-- two rays of a frame that are both on the row side are `A, A` or `D, W` -/
  row_row : ∀ u v F, Y.mem u F → Y.mem v F → u ≠ v → (L u).IsRow → (L v).IsRow → L u = .A ∧ L v = .A ∨ L u = .D ∧ L v = .W ∨ L u = .W ∧ L v = .D
  /-- two rays of a frame that are both on the column side have one label -/
  col_col : ∀ u v F, Y.mem u F → Y.mem v F → u ≠ v → (L u).IsCol → (L v).IsCol → L u = L v
  /-- at 3: `B` and `C` positive -/
  three_col : ∀ v F G, F ≠ G → Y.mem v F → Y.mem v G → (L v).IsCol → ¬Y.Rel O F G
  /-- at 3: `A`, `D`, `W` zero -/
  three_row : ∀ v F G, Y.mem v F → Y.mem v G → (L v).IsRow → Y.Rel O F G
  /-- at `q`: `B`, `C` zero -/
  q_col : ∀ v F G, Y.mem v F → Y.mem v G → (L v).IsCol → Y.Rel P F G
  /-- at `q`: a turn at `A` between two neighbours of label `A` is positive (it is not 45°) -/
  q_A : ∀ a b c F G, F ≠ G → Y.mem a F → Y.mem b F → Y.mem b G → Y.mem c G → a ≠ b → c ≠ b → L a = .A → L b = .A → L c = .A → ¬Y.Rel P F G
  /-- at `q`: `D` positive -/
  q_D : ∀ v F G, F ≠ G → Y.mem v F → Y.mem v G → L v = .D → ¬Y.Rel P F G
  /-- at `q`: `W` zero -/
  q_W : ∀ v F G, Y.mem v F → Y.mem v G → L v = .W → Y.Rel P F G
  /-- at `q`: the squared sine between two `D` neighbours of a `W` in different frames (3/4) is a unit -/
  sine : ∀ d w e F G, F ≠ G → Y.mem d F → Y.mem w F → Y.mem w G → Y.mem e G → L d = .D → L w = .W → L e = .D →
    P.valuation (1 - Y.trans F G (Y.slot F d) (Y.slot G e) ^ 2) = 1

/-- The **distance** of two frames: the largest valuation of an entry of the transition matrix, written multiplicatively (one is distance zero). -/
noncomputable def dist (Y : System K V Φ) (O : ValuationSubring K) (F G : Φ) : O.ValueGroup := height O (Y.trans F G)

/-- A path of frames whose pivots are on one side: `n` turns from `F` to `G`, first pivot `u`, last pivot `v`, the pivot changes at every frame;
`g` is the product of the distances of the turns (the sum of their lengths, written multiplicatively). -/
inductive Way (Y : System K V Φ) (s : V → Prop) (O : ValuationSubring K) : ℕ → V → V → Φ → Φ → O.ValueGroup → Prop
  | one {v F G} : s v → Y.mem v F → Y.mem v G → F ≠ G → Way Y s O 1 v v F G (dist Y O F G)
  | snoc {n u v w F G H g} : Way Y s O n u v F G g → w ≠ v → s w → Y.mem w G → Y.mem w H → G ≠ H → Way Y s O (n + 1) u w F H (g * dist Y O G H)

variable {Y : System K V Φ} {L : V → Lab} {O P : ValuationSubring K}

theorem dist_rel {F G : Φ} (h : Y.Rel O F G) : dist Y O F G = 1 := eq_one (Y.trans_orth F G) h
theorem rel_iff {F G : Φ} : Y.Rel O F G ↔ dist Y O F G = 1 := ⟨dist_rel, fun h => int_iff.2 h.le⟩
theorem one_le_dist (F G : Φ) : 1 ≤ dist Y O F G := one_le (Y.trans_orth F G)
theorem one_lt_dist {F G : Φ} (h : ¬Y.Rel O F G) : 1 < dist Y O F G := lt_of_not_ge fun k => h (int_iff.2 k)
theorem dist_tri (F G H : Φ) : dist Y O F H ≤ dist Y O F G * dist Y O G H := by unfold dist; rw [← Y.trans_mul F G H]; exact height_mul _ _
theorem dist_comm (F G : Φ) : dist Y O F G = dist Y O G F := by
  unfold dist; rw [← height_transpose]; congr 1; unfold System.trans; rw [transpose_mul, transpose_transpose]
theorem dist_right {F G H : Φ} (h : Y.Rel O G H) : dist Y O F H = dist Y O F G := by unfold dist; rw [← Y.trans_mul F G H, height_right (Y.trans_orth G H) h]
theorem dist_left {F G H : Φ} (h : Y.Rel O F G) : dist Y O F H = dist Y O G H := by unfold dist; rw [← Y.trans_mul F G H, height_left (Y.trans_orth F G) h]

/-- The ends of two paths that are joined by integral transitions have the same distance ("opposite sides"). -/
theorem dist_opposite {F G F' G' : Φ} (h : Y.Rel O F F') (k : Y.Rel O G G') : dist Y O F G = dist Y O F' G' := by rw [dist_left h, dist_right k]

theorem Way.last {s : V → Prop} {n u v F G g} (c : Way Y s O n u v F G g) : s v ∧ Y.mem v G := by cases c <;> exact ⟨by assumption, by assumption⟩
theorem Way.first {s : V → Prop} {n u v F G g} (c : Way Y s O n u v F G g) : s u ∧ Y.mem u F := by
  induction c with
  | one a b _ _ => exact ⟨a, b⟩
  | snoc _ _ _ _ _ _ ih => exact ih
theorem Way.pos {s : V → Prop} {n u v F G g} (c : Way Y s O n u v F G g) : 1 ≤ n := by cases c <;> omega

theorem Way.le {s : V → Prop} {n u v F G g} (c : Way Y s O n u v F G g) : dist Y O F G ≤ g := by
  induction c with
  | one => exact le_rfl
  | @snoc n u v w F G H g _ _ _ _ _ _ ih => exact (dist_tri F G H).trans (mul_le_mul_left ih _)

variable (S : Setting Y L O P)
include S

/-- **A row has diameter zero at 3.** -/
theorem Setting.row_three {n u v F G g} (c : Way Y (fun v => (L v).IsRow) O n u v F G g) : Y.Rel O F G := by
  induction c with
  | one a b d _ => exact S.three_row _ _ _ b d a
  | snoc _ _ a b d _ ih => exact Y.rel_equiv.trans ih (S.three_row _ _ _ b d a)

/-- **A column has diameter zero at `q`.** -/
theorem Setting.col_q {n u v F G g} (c : Way Y (fun v => (L v).IsCol) P n u v F G g) : Y.Rel P F G := by
  induction c with
  | one a b d _ => exact S.q_col _ _ _ b d a
  | snoc _ _ a b d _ ih => exact Y.rel_equiv.trans ih (S.q_col _ _ _ b d a)

/-- **Additivity at 3 along a column**; every step is positive. -/
theorem Setting.col_add {n u v F G g} (c : Way Y (fun v => (L v).IsCol) O n u v F G g) : dist Y O F G = g ∧ 1 < g := by
  have key : 1 < g ∧ ∃ i, Big O (Y.trans F G i) (Y.slot G v) g := by
    induction c with
    | @one v F G a b d e =>
      obtain ⟨i, hi⟩ := exists_ne (Y.slot F v)
      have n := S.three_col v F G e b d a
      exact ⟨one_lt_dist n, i, Big.start (Y.pivot b d) (one_lt_dist n) (fun i j hi hj => (entry_height (Y.trans_orth F G) (Y.pivot b d) n hi hj).1) hi⟩
    | @snoc n u v w F G H g c a b d e f ih =>
      obtain ⟨g1, i, hi⟩ := ih
      have n := S.three_col w G H f d e b
      have hv := c.last.2
      refine ⟨one_lt_mul_of_lt_of_le' g1 (one_lt_dist n).le, i, ?_⟩
      rw [← Y.trans_mul F G H, row_mul]
      exact hi.step (fun k => a (Y.inj G w v d hv k.symm)) (Y.pivot d e) (one_lt_dist n) fun i j hi hj => (entry_height (Y.trans_orth G H) (Y.pivot d e) n hi hj).1
  exact ⟨Big.height key.2.choose_spec c.le, key.1⟩

/-- The state of a path of a row after its last turn. -/
inductive State (Y : System K V Φ) (L : V → Lab) (P : ValuationSubring K) : V → Φ → Φ → P.ValueGroup → Prop
  /-- the last turn was not integral: a row of the product is large outside the last pivot -/
  | big {v F G g i} : 1 < g → Big P (Y.trans F G i) (Y.slot G v) g → State Y L P v F G g
  /-- one turn only, and integral -/
  | single {v F G} : F ≠ G → Y.mem v F → Y.Rel P F G → State Y L P v F G 1
  /-- two turns, both integral -/
  | double {a v F E G} : Y.mem a F → L a ≠ .D → Y.mem a E → Y.mem v E → a ≠ v → (L a).IsRow → F ≠ E → E ≠ G → Y.Rel P F E → Y.Rel P E G → State Y L P v F G 1
  /-- the last turn was integral, the one before was not -/
  | after {a v F E G g i} : 1 < g → Big P (Y.trans F E i) (Y.slot E a) g → Y.mem a E → Y.mem v E → a ≠ v → (L a).IsRow → E ≠ G → Y.Rel P E G → State Y L P v F G g

theorem Setting.state {n u v F G g} (c : Way Y (fun v => (L v).IsRow) P n u v F G g) : State Y L P v F G g := by
  induction c with
  | @one v F G a b d e =>
    by_cases n : Y.Rel P F G
    · rw [dist_rel n]; exact .single e b n
    · obtain ⟨i, hi⟩ := exists_ne (Y.slot F v)
      exact .big (one_lt_dist n) (Big.start (Y.pivot b d) (one_lt_dist n) (fun i j hi hj => (entry_height (Y.trans_orth F G) (Y.pivot b d) n hi hj).1) hi)
  | @snoc n u v w F G H g c wv b d e f ih =>
    obtain ⟨rv, hv⟩ := c.last
    have ht : ∀ n : ¬Y.Rel P G H, ∀ i j, i ≠ Y.slot G w → j ≠ Y.slot H w → P.valuation (Y.trans G H i j) = dist Y P G H :=
      fun n i j hi hj => (entry_height (Y.trans_orth G H) (Y.pivot d e) n hi hj).1
    -- a turn between two turns of the same row is integral only at `W`
    have mid : ∀ {a E}, Y.mem a E → Y.mem v E → a ≠ v → (L a).IsRow → E ≠ G → Y.Rel P E G → L a = .D ∧ L v = .W ∧ L w = .D := by
      intro a E h1 h2 h3 h4 h5 h6
      have r2 := S.row_row v w G hv d wv.symm rv b
      rcases S.row_row a v E h1 h2 h3 h4 rv with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
      · rw [y] at r2
        have z : L w = .A := by simpa using r2
        exact absurd h6 (S.q_A a v w E G h5 h1 h2 hv d h3 wv x y z)
      · rw [y] at r2; exact ⟨x, y, by simpa using r2⟩
      · exact absurd h6 (S.q_D v E G h5 h2 hv y)
    cases ih with
    | @big _ _ _ _ i g1 hi =>
      by_cases n : Y.Rel P G H
      · rw [dist_rel n, mul_one]; exact .after g1 hi hv d wv.symm rv f n
      · refine .big (i := i) (one_lt_mul_of_lt_of_le' g1 (one_lt_dist n).le) ?_
        rw [← Y.trans_mul F G H, row_mul]
        exact hi.step (fun k => wv (Y.inj G w v d hv k.symm)) (Y.pivot d e) (one_lt_dist n) (ht n)
    | single h1 h2 h3 =>
      by_cases n : Y.Rel P G H
      · rw [dist_rel n, mul_one]
        by_cases lv : L v = .D
        · exact absurd h3 (S.q_D v F G h1 h2 hv lv)
        · exact .double h2 lv hv d wv.symm rv h1 f h3 n
      · rw [one_mul]
        obtain ⟨i, hi⟩ := big_start (Y.trans_orth F G) h3 (Y.trans_orth G H) (Y.pivot d e) n
        rw [Y.trans_mul] at hi; exact .big (one_lt_dist n) hi
    | double h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => exact absurd (mid h3 h4 h5 h6 h8 h10).1 h2
    | @after a _ _ E _ _ i g1 hi h3 h4 h5 h6 h7 h8 =>
      obtain ⟨la, lv, lw⟩ := mid h3 h4 h5 h6 h7 h8
      have n := S.q_D w G H f d e lw
      refine .big (i := i) (one_lt_mul_of_lt_of_le' g1 (one_lt_dist n).le) ?_
      have := across (Y.trans_orth F E) (Y.trans_orth E G) (Y.trans_orth G H) g1 hi (fun k => h5 (Y.inj E a v h3 h4 k)) (fun k => wv (Y.inj G w v d hv k))
        (Y.pivot h4 hv) h8 (S.sine a v w E G h7 h3 h4 hv d la lv lw) (Y.pivot d e) n
      rwa [Y.trans_mul, Y.trans_mul] at this

/-- **Additivity at `q` along a row**, although turns at `W`, and 45° at the two ends of a path of `A`, have length zero. -/
theorem Setting.row_add {n u v F G g} (c : Way Y (fun v => (L v).IsRow) P n u v F G g) : dist Y P F G = g := by
  have le := c.le
  cases S.state c with
  | big _ h => exact Big.height h le
  | single _ _ h => exact dist_rel h
  | double _ _ _ _ _ _ _ _ h k => exact dist_rel (Y.rel_equiv.trans h k)
  | after _ h _ _ _ _ _ k =>
    rw [dist_right k] at le ⊢; exact Big.height h le

/-- A path in a row does not return to its first frame. -/
theorem Setting.row_open {n u v F G g} (c : Way Y (fun v => (L v).IsRow) P n u v F G g) : F ≠ G := by
  rintro rfl
  have h1 : g = 1 := (S.row_add c).symm.trans (dist_rel (Y.rel_equiv.refl F))
  cases S.state c with
  | big h _ => exact h.ne' h1
  | single h _ _ => exact h rfl
  | double h _ h3 h4 h5 _ h7 _ _ _ => exact h5 (Y.once _ _ h7 _ _ h h3 c.last.2 h4)
  | after h => exact h.ne' h1

end TwoForests
