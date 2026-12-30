import StrictOrder.Order
import ThreeSquares.Checker

/-!
# A checker for closed walks of arrows

A certificate for a graph6 string: the ray `v`, a start, and steps `(a, y, x')`.  A step from `x` asks for
`x - y` and the triangle `a y x'` with `a - v`, and `x ≠ x'`, `v ≠ y`, `v ≠ x'`.  The walk must return to
its start.  Nothing here has to be trusted: `Cert.sound` is proved.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares

namespace StrictOrder

structure Cert where
  graph : String
  n : ℕ
  len : ℕ
  bits : ℕ
  v : ℕ
  start : ℕ
  steps : List (ℕ × ℕ × ℕ)

/-- One step. -/
def okStep (n len bits v x : ℕ) (s : ℕ × ℕ × ℕ) : Bool :=
  Nat.blt s.1 n && (Nat.blt s.2.1 n && (Nat.blt s.2.2 n &&
    (ed len bits x s.2.1 && (ed len bits s.1 v && (ed len bits s.1 s.2.1 && (ed len bits s.1 s.2.2 &&
    (ed len bits s.2.1 s.2.2 && (ne x s.2.2 && (ne v s.2.1 && ne v s.2.2)))))))))

/-- All steps, and the last one ends in `e`. -/
def okWalk (n len bits v e : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | _, [] => false
  | x, [s] => okStep n len bits v x s && Nat.beq s.2.2 e
  | x, s :: t :: r => okStep n len bits v x s && okWalk n len bits v e s.2.2 (t :: r)

def Cert.check (c : Cert) : Bool :=
  Nat.beq (g6Order c.graph) c.n && (Nat.beq (g6Len c.graph) c.len && (Nat.beq (g6Bits c.graph) c.bits &&
    (Nat.blt c.v c.n && (Nat.blt c.start c.n && okWalk c.n c.len c.bits c.v c.start c.start c.steps))))

theorem adj_of_ed {s : String} {i j : ℕ} (hi : i < g6Order s) (hj : j < g6Order s)
    (h : ed (g6Len s) (g6Bits s) i j = true) : (g6Graph s).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [ed, Bool.and_eq_true] at h
  have hij : i ≠ j := ne_iff.1 h.1
  rw [pl_eq i j hij] at h
  exact ⟨fun e => hij (by simpa using e), h.2⟩

theorem step_sound {s : String} {v x : ℕ} (hv : v < g6Order s) (hx : x < g6Order s) {t : ℕ × ℕ × ℕ}
    (h : okStep (g6Order s) (g6Len s) (g6Bits s) v x t = true) :
    ∃ ht : t.2.2 < g6Order s, Arrow (g6Graph s) ⟨v, hv⟩ ⟨x, hx⟩ ⟨t.2.2, ht⟩ := by
  simp only [okStep, Bool.and_eq_true, blt_iff, ne_iff] at h
  obtain ⟨h1, h2, h3, e1, e2, e3, e4, e5, n1, n2, n3⟩ := h
  exact ⟨h3, fun e => n1 (by simpa using e), ⟨t.2.1, h2⟩, adj_of_ed hx h2 e1, fun e => n2 (by simpa using e),
    fun e => n3 (by simpa using e), ⟨t.1, h1⟩, adj_of_ed h1 hv e2, adj_of_ed h1 h2 e3, adj_of_ed h1 h3 e4,
    adj_of_ed h2 h3 e5⟩

theorem walk_sound {s : String} {v e : ℕ} (hv : v < g6Order s) (he : e < g6Order s) :
    ∀ (l : List (ℕ × ℕ × ℕ)) {x : ℕ} (hx : x < g6Order s),
      okWalk (g6Order s) (g6Len s) (g6Bits s) v e x l = true →
        Relation.TransGen (Arrow (g6Graph s) ⟨v, hv⟩) ⟨x, hx⟩ ⟨e, he⟩
  | [], _, _, h => Bool.noConfusion h
  | [t], x, hx, h => by
    simp only [okWalk, Bool.and_eq_true] at h
    obtain ⟨ht, ha⟩ := step_sound hv hx h.1
    have := Nat.eq_of_beq_eq_true h.2
    subst this
    exact .single ha
  | t :: t' :: r, x, hx, h => by
    simp only [okWalk, Bool.and_eq_true] at h
    obtain ⟨ht, ha⟩ := step_sound hv hx h.1
    exact .head ha (walk_sound hv he (t' :: r) ht h.2)

/-- A valid certificate is a closed walk of arrows in the graph. -/
theorem Cert.walk {c : Cert} (h : c.check = true) :
    ∃ v u, Relation.TransGen (Arrow (g6Graph c.graph) v) u u := by
  simp only [Cert.check, Bool.and_eq_true, blt_iff] at h
  obtain ⟨h1, h2, h3, hv, hs, hw⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  rw [← h1] at hv hs
  rw [← h1, ← h2, ← h3] at hw
  exact ⟨_, _, walk_sound hv hs c.steps hs hw⟩

/-- **Soundness**: a valid certificate excludes embeddings in `𝕜³`, for `𝕜 = ℝ` and `𝕜 = ℂ`. -/
theorem Cert.sound (𝕜 : Type*) [RCLike 𝕜] {c : Cert} (h : c.check = true) : NotEmbeddableOver 𝕜 c.graph := by
  obtain ⟨v, u, hw⟩ := c.walk h
  exact no_cycle (by simp) hw

theorem notEmbeddable_iff {s : String} : NotEmbeddableOver ℝ s ↔ NotEmbeddable s := by
  unfold NotEmbeddableOver NotEmbeddable
  simp only [embeds_iff]

/-- All graphs of a list of valid certificates. -/
theorem all_sound {l : List Cert} (h : l.all Cert.check = true) :
    ∀ s ∈ l.map Cert.graph, NotEmbeddable s ∧ NotEmbeddableOver ℂ s := by
  intro s hs
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
  have := List.all_eq_true.1 h c hc
  exact ⟨notEmbeddable_iff.1 (c.sound ℝ this), c.sound ℂ this⟩

end StrictOrder
