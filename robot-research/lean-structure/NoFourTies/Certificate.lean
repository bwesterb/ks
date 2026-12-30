import NoFourTies.Statement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Certificates for a sign contradiction

A list of equations of `SignRules` whose sum reads `0 = 1`.  `Eqn.check` tests this with a Boolean
adjacency function; `contradiction_of_check` is its soundness, for every graph.
-/

namespace NoFourTies

/-- One equation: `four u v a a' b b'` or `base u v a b c`. -/
inductive Eqn (V : Type*)
  | four (u v a a' b b' : V)
  | base (u v a b c : V)

namespace Eqn
variable {V : Type*} [DecidableEq V]

/-- The pairs whose signs are added. -/
def pairs : Eqn V → List (V × V)
  | four _ _ a a' b b' => [(a, b), (a, b'), (a', b), (a', b')]
  | base u v a b _ => [(u, a), (v, a), (u, b), (v, b)]

/-- The right side of the equation. -/
def rhs : Eqn V → ZMod 2
  | four .. => 0
  | base .. => 1

/-- The equation is one of those of the graph. -/
def valid (adj : V → V → Bool) : Eqn V → Bool
  | four u v a a' b b' => adj u v && adj u a && a != v && adj u a' && a' != v && adj v b && b != u && adj v b' && b' != u
  | base u v a b c => adj u v && adj a b && adj a c && adj b c && u != a && u != b && v != a && v != b && v != c && adj u c

/-- Every pair (in either order) can be cancelled against an equal one, or has equal members. -/
def cancel : ℕ → List (V × V) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | k + 1, p :: l => if p.1 = p.2 then cancel k l else if p ∈ l then cancel k (l.erase p)
      else if (p.2, p.1) ∈ l then cancel k (l.erase (p.2, p.1)) else false

/-- **The check**: all equations belong to the graph, the left sides cancel, the right sides add up to 1. -/
def check (adj : V → V → Bool) (L : List (Eqn V)) : Bool :=
  L.all (valid adj) && cancel (4 * L.length) (L.flatMap pairs) && ((L.map rhs).sum == 1)

/-- The value of the left side. -/
def val (σ : V → V → ZMod 2) (l : List (V × V)) : ZMod 2 := (l.map fun p => σ p.1 p.2).sum

theorem two (a : ZMod 2) : a + a = 0 := by revert a; decide

theorem val_erase (σ : V → V → ZMod 2) {p : V × V} {l : List (V × V)} (h : p ∈ l) :
    val σ l = σ p.1 p.2 + val σ (l.erase p) := by
  have := (List.perm_cons_erase h).map fun p : V × V => σ p.1 p.2
  simpa [val] using this.sum_eq

theorem val_cancel {G : SimpleGraph V} {σ : V → V → ZMod 2} (h : SignRules G σ) :
    ∀ (k : ℕ) (l : List (V × V)), cancel k l = true → val σ l = 0
  | _, [], _ => rfl
  | 0, _ :: _, hc => by simp [cancel] at hc
  | k + 1, p :: l, hc => by
      have e : val σ (p :: l) = σ p.1 p.2 + val σ l := by simp [val]
      rw [cancel] at hc
      split_ifs at hc with h1 h2 h3
      · rw [e, val_cancel h k l hc, h1, h.self, add_zero]
      · rw [e, val_erase σ h2, val_cancel h k _ hc, add_zero, two]
      · rw [e, val_erase σ h3, val_cancel h k _ hc, add_zero, h.symm p.2 p.1, two]

theorem val_pairs {G : SimpleGraph V} {σ : V → V → ZMod 2} (h : SignRules G σ) {adj : V → V → Bool}
    (ha : ∀ a b, adj a b = true → G.Adj a b) (e : Eqn V) (hv : valid adj e = true) : val σ e.pairs = e.rhs := by
  cases e with
  | four u v a a' b b' =>
    simp only [valid, Bool.and_eq_true, bne_iff_ne] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hv
    have := h.four u v a a' b b' (ha _ _ h1) (ha _ _ h2) h3 (ha _ _ h4) h5 (ha _ _ h6) h7 (ha _ _ h8) h9
    simpa [val, pairs, rhs, add_assoc] using this
  | base u v a b c =>
    simp only [valid, Bool.and_eq_true, bne_iff_ne] at hv
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hv
    have := h.base u v a b c (ha _ _ h1) (ha _ _ h2) (ha _ _ h3) (ha _ _ h4) h5 h6 h7 h8 h9 (ha _ _ h10)
    simpa [val, pairs, rhs, add_assoc] using this

/-- **Soundness**: a list that passes the check is a sign contradiction. -/
theorem contradiction_of_check {G : SimpleGraph V} {adj : V → V → Bool} (ha : ∀ a b, adj a b = true → G.Adj a b)
    {L : List (Eqn V)} (hL : check adj L = true) : SignContradiction G := by
  rintro ⟨σ, h⟩
  simp only [check, Bool.and_eq_true, beq_iff_eq] at hL
  obtain ⟨⟨h1, h2⟩, h3⟩ := hL
  have h0 := val_cancel h _ _ h2
  have : ∀ L : List (Eqn V), L.all (valid adj) = true → val σ (L.flatMap pairs) = (L.map rhs).sum := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons e L ih =>
      intro hl
      rw [List.all_cons, Bool.and_eq_true] at hl
      have h4 := val_pairs h ha e hl.1
      have h5 := ih hl.2
      rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← h4, ← h5]
      simp [val]
  rw [this L h1, h3] at h0
  exact absurd h0 (by decide)

end Eqn
end NoFourTies
