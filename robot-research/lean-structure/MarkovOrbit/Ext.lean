import MarkovOrbit.Count
import MarkovOrbit.Test
/-! The last records: tests with free bits on all of `V`, `Z` and `H`.  A record is now a set of the 133 rays, without marks. -/
open EqualProducts
namespace MarkovOrbit

variable {W : Type} {y : W → R3}

/-! ### The test -/

/-- The bits of a test for the axis `a`: on the axes only `a`, on `W` the dominance rule; free on the rays 3-84. -/
structure ValidX (a : Fin 3) (c : Nat) : Prop where
  ax : ∀ i, i < 3 → (bit c i = true ↔ i = a.val)
  w : ∀ i, 85 ≤ i → i < 133 → (bit c i = true ↔ bit (ent domT 133 m133 a.val) i = true)

/-- A violation of the test `c` belongs to the system. -/
def ViolX (y : W → R3) (c : Nat) : Prop :=
  (∃ n m, n < 133 ∧ m < 133 ∧ Pres y n ∧ Pres y m ∧ od n m = true ∧ bit c n = true ∧ bit c m = true) ∨
    ∃ n m l, n < 133 ∧ m < 133 ∧ l < 133 ∧ Pres y n ∧ Pres y m ∧ Pres y l ∧ od n m = true ∧ od n l = true ∧ od m l = true ∧
      ¬bit c n = true ∧ ¬bit c m = true ∧ ¬bit c l = true

def SelX (a : Fin 3) (c : Nat) (v : R3) : Prop := (∃ n, On v n ∧ bit c n = true) ∨ ((∀ n, ¬On v n) ∧ Do a v)

theorem selX_on {a : Fin 3} {c : Nat} {v : R3} {n : ℕ} (h : On v n) : SelX a c v ↔ bit c n = true := by
  constructor
  · rintro (⟨m, h', b⟩ | ⟨h', -⟩)
    · rwa [h.uniq h']
    · exact absurd h (h' n)
  · exact fun b => .inl ⟨n, h, b⟩

/-- Outside the rays 3-84 the colouring follows the dominant coordinate. -/
theorem selX_far {a : Fin 3} {c : Nat} (V : ValidX a c) {v : R3} (h : ∀ n, On v n → 85 ≤ n) : SelX a c v ↔ Do a v := by
  by_cases q : ∃ n, On v n
  · obtain ⟨n, o⟩ := q
    rw [selX_on o, V.w n (h n o) o.1, o.dom]
  · push Not at q
    constructor
    · rintro (⟨n, o, -⟩ | ⟨-, d⟩)
      exacts [absurd o (q n), d]
    · exact fun d => .inr ⟨q, d⟩

theorem ax_of_on {v : R3} {p : ℕ} (op : On v p) (hp : p < 3) : Ax ⟨p, hp⟩ v := by
  refine ⟨fun h => ?_, fun j hj => (op.zero j).2 ?_⟩
  · have := (op.zero _).1 h
    have t := axis_tv ⟨p, hp⟩ ⟨p, hp⟩
    rw [t] at this; simp at this
  · have t := axis_tv ⟨p, hp⟩ j
    rw [t, ite_eq_right hj]

theorem ax_not_do {a : Fin 3} {v w : R3} (h : Ax a v) (d : Do a w) : dot v w ≠ 0 := by
  obtain ⟨j, k, d'⟩ := ex_D a
  intro e
  rw [d'.dot, h.2 j d'.1.symm, h.2 k d'.2.1.symm] at e
  have : w a = 0 := (mul_eq_zero.1 (by linarith : v a * w a = 0)).resolve_left h.1
  rw [Do.D d', this] at d; nlinarith [sq_nonneg (w j), sq_nonneg (w k)]

variable (S : Sys y) {a : Fin 3} {c : Nat} (V : ValidX a c)
include S V

theorem pairX {v w : W} (e : dot (y v) (y w) = 0) (h1 : SelX a c (y v)) (h2 : SelX a c (y w)) (no : ¬ViolX y c) : False := by
  -- one ray among the 133, one outside
  have key : ∀ {v w : W}, dot (y v) (y w) = 0 → SelX a c (y v) → SelX a c (y w) → (∃ n, On (y v) n) → (¬∃ n, On (y w) n) → False := by
    intro v w e h1 h2 q1 q2
    obtain ⟨n, o⟩ := q1
    push Not at q2
    have d := (selX_far V fun n o => absurd o (q2 n)).1 h2
    by_cases n3 : n < 3
    · have := (V.ax n n3).1 ((selX_on o).1 h1)
      have A := ax_of_on o n3
      rw [show (⟨n, n3⟩ : Fin 3) = a from Fin.ext this] at A
      exact ax_not_do A d e
    · by_cases n85 : n < 85
      · obtain ⟨m, om, -⟩ := neighbour o (by omega) n85 (S.ne w) (S.int w) e
        exact q2 m om
      · exact ((selX_far V fun m o' => by rw [← o.uniq o']; omega).1 h1).not_orth d e
  by_cases q1 : ∃ n, On (y v) n <;> by_cases q2 : ∃ n, On (y w) n
  · obtain ⟨n, o⟩ := q1; obtain ⟨m, o'⟩ := q2
    exact no (.inl ⟨n, m, o.1, o'.1, ⟨v, o⟩, ⟨w, o'⟩, (o.od o').2 e, (selX_on o).1 h1, (selX_on o').1 h2⟩)
  · exact key e h1 h2 q1 q2
  · exact key ((dot_comm _ _).trans e) h2 h1 q2 q1
  · push Not at q1 q2
    exact ((selX_far V fun n o => absurd o (q1 n)).1 h1).not_orth ((selX_far V fun n o => absurd o (q2 n)).1 h2) e

/-- Three rays outside 0-84 that form a base. -/
theorem baseX_E {u v w : W} (e1 : dot (y u) (y v) = 0) (e2 : dot (y u) (y w) = 0) (e3 : dot (y v) (y w) = 0)
    (hu : ∀ n, On (y u) n → 85 ≤ n) (hv : ∀ n, On (y v) n → 85 ≤ n) (hw : ∀ n, On (y w) n → 85 ≤ n) :
    SelX a c (y u) ∨ SelX a c (y v) ∨ SelX a c (y w) := by
  obtain ⟨i, di⟩ := exists_dom (S.ne u) (S.int u) fun n o => by have := hu n o; omega
  obtain ⟨j, dj⟩ := exists_dom (S.ne v) (S.int v) fun n o => by have := hv n o; omega
  obtain ⟨k, dk⟩ := exists_dom (S.ne w) (S.int w) fun n o => by have := hw n o; omega
  have ij : i ≠ j := fun h => di.not_orth (h ▸ dj) e1
  have ik : i ≠ k := fun h => di.not_orth (h ▸ dk) e2
  have jk : j ≠ k := fun h => dj.not_orth (h ▸ dk) e3
  rcases (show D i j k from ⟨ij, ik, jk⟩).cov a with e | e | e
  · exact .inl ((selX_far V hu).2 (e ▸ di))
  · exact .inr (.inl ((selX_far V hv).2 (e ▸ dj)))
  · exact .inr (.inr ((selX_far V hw).2 (e ▸ dk)))

/-- An axis and two rays of its plane outside 0-84. -/
theorem baseX_A {u v w : W} {i : Fin 3} (hu : Ax i (y u)) (hv : Pl i (y v)) (hw : Pl i (y w)) (e3 : dot (y v) (y w) = 0)
    (kv : ∀ n, On (y v) n → 85 ≤ n) (kw : ∀ n, On (y w) n → 85 ≤ n) : SelX a c (y u) ∨ SelX a c (y v) ∨ SelX a c (y w) := by
  by_cases ia : i = a
  · exact .inl ((selX_on (on_axis hu)).2 ((V.ax _ (by omega)).2 (by rw [ia])))
  obtain ⟨j, dj⟩ := exists_dom (S.ne v) (S.int v) fun n o => by have := kv n o; omega
  obtain ⟨k, dk⟩ := exists_dom (S.ne w) (S.int w) fun n o => by have := kw n o; omega
  have jk : j ≠ k := fun h => dj.not_orth (h ▸ dk) e3
  have ne : ∀ {v : R3} {j : Fin 3}, Pl i v → Do j v → i ≠ j := by
    rintro v j h d rfl
    obtain ⟨k, l, d'⟩ := ex_D i
    rw [Do.D d', h.1] at d; nlinarith [sq_nonneg (v k), sq_nonneg (v l)]
  rcases (show D i j k from ⟨ne hv dj, ne hw dk, jk⟩).cov a with e | e | e
  · exact absurd e.symm ia
  · exact .inr (.inl ((selX_far V kv).2 (e ▸ dj)))
  · exact .inr (.inr ((selX_far V kw).2 (e ▸ dk)))

omit V in
/-- A ray that is no axis and at a right angle to a ray outside the 133 is outside 0-84. -/
theorem far_of {u v : W} (hu : ∀ n, ¬On (y u) n) (e : dot (y u) (y v) = 0) (hv : ∀ i, ¬Ax i (y v)) : ∀ n, On (y v) n → 85 ≤ n := by
  intro n o
  by_contra q
  by_cases n3 : n < 3
  · exact hv _ (ax_of_on o n3)
  · obtain ⟨m, om, -⟩ := neighbour o (by omega) (by omega) (S.ne u) (S.int u) ((dot_comm _ _).trans e)
    exact hu m om

theorem baseX_out {u v w : W} (e1 : dot (y u) (y v) = 0) (e2 : dot (y u) (y w) = 0) (e3 : dot (y v) (y w) = 0)
    (hu : ∀ n, ¬On (y u) n) : SelX a c (y u) ∨ SelX a c (y v) ∨ SelX a c (y w) := by
  have pa : ∀ {v : R3} {i}, Pl i v → ∀ j, ¬Ax j v := by
    intro v i h j h'
    obtain ⟨k, l, d⟩ := ex_D i
    by_cases e : k = j
    · exact h.2 l d.2.1.symm (h'.2 l (e ▸ d.2.2.symm))
    · exact h.2 k d.1.symm (h'.2 k e)
  have ia : ∀ {v : R3}, In v → ∀ j, ¬Ax j v := by
    intro v h j h'
    obtain ⟨k, l, d⟩ := ex_D j
    exact h k (h'.2 k d.1.symm)
  have hu' : ∀ n, On (y u) n → 85 ≤ n := fun n o => absurd o (hu n)
  rcases base_kinds (S.ne u) (S.ne v) (S.ne w) (S.int u) (S.int v) (S.int w) e1 e2 e3 with ⟨p, q, r, d, h1, h2, h3⟩ |
      ⟨i, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · exact absurd (on_axis h1) (hu _)
  · exact absurd (on_axis h1) (hu _)
  · have := baseX_A S V h1 h2 h3 e2 hu' (far_of S hu e2 (pa h3)); tauto
  · have := baseX_A S V h1 h2 h3 e1 hu' (far_of S hu e1 (pa h3)); tauto
  · exact baseX_E S V e1 e2 e3 hu' (far_of S hu e1 (ia h2)) (far_of S hu e2 (ia h3))
  · exact baseX_E S V e1 e2 e3 hu' (far_of S hu e1 (pa h1)) (far_of S hu e2 (ia h3))
  · exact baseX_E S V e1 e2 e3 hu' (far_of S hu e1 (ia h3)) (far_of S hu e2 (pa h1))

/-- **The test with free bits on `V`, `Z` and `H`**: a violation belongs to the system. -/
theorem testX : ViolX y c := by
  by_contra no
  obtain ⟨u, v, w, a1, a2, a3, n1, n2, n3⟩ := S.uncol' (c := {v | SelX a c (y v)}) fun v hv w hw e => pairX S V e hv hw no
  simp only [Set.mem_ofPred_eq] at n1 n2 n3
  by_cases q1 : ∃ n, On (y u) n
  · by_cases q2 : ∃ n, On (y v) n
    · by_cases q3 : ∃ n, On (y w) n
      · obtain ⟨n, o⟩ := q1; obtain ⟨m, o'⟩ := q2; obtain ⟨l, o''⟩ := q3
        exact no (.inr ⟨n, m, l, o.1, o'.1, o''.1, ⟨u, o⟩, ⟨v, o'⟩, ⟨w, o''⟩, (o.od o').2 a1, (o.od o'').2 a2, (o'.od o'').2 a3,
          (selX_on o).not.1 n1, (selX_on o').not.1 n2, (selX_on o'').not.1 n3⟩)
      · push Not at q3
        have := baseX_out S V ((dot_comm _ _).trans a2) ((dot_comm _ _).trans a3) a1 q3; tauto
    · push Not at q2
      have := baseX_out S V ((dot_comm _ _).trans a1) a3 a2 q2; tauto
  · push Not at q1
    have := baseX_out S V a1 a2 a3 q1; tauto

end MarkovOrbit
