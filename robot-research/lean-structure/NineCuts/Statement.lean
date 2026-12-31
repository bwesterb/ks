import TwoTerminals.Statement
import EightMargin.Statement
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Nine bases that force a zero, and trees of pair obstructions: definitions (math-model 027h, 027i)

Definitions only.  Main theorems: `Main.lean`; controls: `Examples.lean`.
From the earlier libraries: `E` is Euclidean 3-space; `IsRays x`: the vectors `x a` are nonzero and on different lines; `IsBase x t`: `t`
consists of three rays, pairwise at a right angle; `NoRightAngle x c`: no two different members of `c` are at a right angle;
`TwoTerminals.absCos u w = |cos|` of the angle; `TwoTerminals.Extends x a b F`: some set of rays without a right angle contains `a`, `b` and a ray
of every base of `F`; `EightMargin.ForcesPole x v F`: the bases of `F` rule out that the direction `v` has the value 1.
-/

open scoped InnerProductSpace LinearAlgebra.Projectivization
open TriangleRules Exchange Cutting

namespace NineCuts

/-! ### 027h -/

section
variable {V : Type} (x : V → E) (v : E)

/-- `a` is an active ray: it is not perpendicular to `v`. -/
def Active (a : V) : Prop := ⟪v, x a⟫_ℝ ≠ 0

/-- **The directions `u` and `w` can both be 1 over `F`**: they are not perpendicular, and some set of rays without a right angle, none
perpendicular to `u` or `w`, has a ray in every base of `F`.  (`u`, `w` are vectors; they need not be among the rays.  For `u = w` this
says that `u` can be 1.) -/
def Both (u w : E) (F : Finset (Finset V)) : Prop :=
  ⟪u, w⟫_ℝ ≠ 0 ∧ ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ ∀ a ∈ c, ⟪u, x a⟫_ℝ ≠ 0 ∧ ⟪w, x a⟫_ℝ ≠ 0

/-- **A crossing edge** between the lists `C` and `D`: `a` is an active ray of a base of `C`, `b` one of a base of `D`, and they are at a right
angle.  (A ray may occur in both lists.) -/
structure Crossing (C D : Finset (Finset V)) (a b : V) : Prop where
  left : ∃ s ∈ C, a ∈ s
  right : ∃ t ∈ D, b ∈ t
  active_left : Active x v a
  active_right : Active x v b
  orth : ⟪x a, x b⟫_ℝ = 0

/-- **The graph on the bases of `F`**: two different ones are joined if an active ray of one is at a right angle to an active ray of the
other. -/
def contextGraph (F : Finset (Finset V)) : SimpleGraph {t // t ∈ F} where
  Adj s t := s ≠ t ∧ ∃ a ∈ s.1, ∃ b ∈ t.1, Active x v a ∧ Active x v b ∧ ⟪x a, x b⟫_ℝ = 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨-, a, ha, b, hb, h1, h2, h3⟩ := h
    exact ⟨b, hb, a, ha, h2, h1, by rw [real_inner_comm]; exact h3⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

open Classical in
/-- The active rays of a base. -/
noncomputable def activeRays (A : Finset V) : Finset V := {a ∈ A | Active x v a}

end

/-- The bounds of 027h, section 2, for the squared `|cos|` of two directions that cannot both be 1 over `j` bases. -/
noncomputable def bud : ℕ → ℝ
  | 0 | 1 => 0
  | 2 => 1 / 9
  | 3 => 1 / 5
  | 4 => (558 / 1000) ^ 2
  | 5 => (69 / 100) ^ 2
  | 6 => (7 / 8) ^ 2
  | 7 => (31 / 33) ^ 2
  | _ => (1599 / 1600) ^ 2

/-! ### 027i -/

/-- All lines through the origin: the largest set of rays. -/
abbrev Line : Type := ℙ ℝ E

/-- A vector on each line. -/
noncomputable def vec (l : Line) : E := l.rep

/-- `F` is a list of bases (of lines) over which the lines `a` and `b` cannot both be 1.  For `a = b`: `F` forces `a` to 0. -/
def Obstructs (F : Finset (Finset Line)) (a b : Line) : Prop := (∀ t ∈ F, IsBase vec t) ∧ ¬TwoTerminals.Extends vec a b F

/-- **At the overlap `p`, `m` bases suffice**: any two lines with `|cos| = p` cannot both be 1 over some list of at most `m` bases. -/
def Suffices (m : ℕ) (p : ℝ) : Prop :=
  ∀ a b : Line, TwoTerminals.absCos (vec a) (vec b) = p → ∃ F : Finset (Finset Line), F.card ≤ m ∧ Obstructs F a b

/-- **Proof trees** of 027i, section 2.  `Tree k n a b`: a tree with leaves of at most `k` bases and `n` uses of bases in all shows that `a` and `b`
cannot both be 1.
* A leaf is any list of at most `k` bases that is an obstruction for the pair; it costs its number of bases.
* A node uses one base `{r, s, t}`; for each member there is a tree for this member and one of `a`, `b`.  It costs one more than its three
  subtrees. -/
inductive Tree (k : ℕ) : ℕ → Line → Line → Prop
  | leaf {a b : Line} (F : Finset (Finset Line)) (h : F.card ≤ k) (hF : Obstructs F a b) : Tree k F.card a b
  | node {a b r s t a₁ a₂ a₃ : Line} {i j l : ℕ} (hrs : ⟪vec r, vec s⟫_ℝ = 0) (hrt : ⟪vec r, vec t⟫_ℝ = 0) (hst : ⟪vec s, vec t⟫_ℝ = 0)
      (h₁ : a₁ = a ∨ a₁ = b) (h₂ : a₂ = a ∨ a₂ = b) (h₃ : a₃ = a ∨ a₃ = b)
      (t₁ : Tree k i r a₁) (t₂ : Tree k j s a₂) (t₃ : Tree k l t a₃) : Tree k (i + j + l + 1) a b

end NineCuts
