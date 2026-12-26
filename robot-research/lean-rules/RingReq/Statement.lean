import Ring.Statement

/-! The ring test with colouring requirements: definitions.  Nothing is proved here.

`Ring.Graph`, `Ring.IsEmbedding`, `Ring.Compat`, `Ring.RingLabelling` are those of the ring
test (A/theory/check-L1).  New: listed bases, "no colouring", and the requirements
(R4), (R5) of A/balance/R2/PROOF.md as the solver uses them (`-req`, `deadQ`, `deadQ2`). -/

namespace Ring

/-- The listed bases are triangles of `G`.  (They need not be all triangles of `G`.) -/
def Bases (G : Graph) (T : Finset (Finset ℕ)) : Prop :=
  ∀ t ∈ T, t.card = 3 ∧ (∀ v ∈ t, v < G.n) ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w

/-- No colouring: no set of vertices (the 1s) without two joined members meets every
listed base. -/
def Uncolourable (G : Graph) (T : Finset (Finset ℕ)) : Prop :=
  ∀ c : Set ℕ, (∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w) → ∃ t ∈ T, ∀ v ∈ t, v ∉ c

/-- No colouring of the rays themselves: no set of vertices without two orthogonal rays
meets every listed base.  This is what a partial graph of the search inherits from the
wanted system (a subgraph has more colourings, the rays do not). -/
def RayUncolourable (x : ℕ → V) (T : Finset (Finset ℕ)) : Prop :=
  ∀ c : Set ℕ, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → x v ⬝ᵥ x w ≠ 0) → ∃ t ∈ T, ∀ v ∈ t, v ∉ c

/-- The position `l < 8K` is one of the `len` positions `s, s+1, …, s+len-1`, read modulo
`8K`.  (Used with `s + len ≤ 16K` only, so one wrap is enough.) -/
def InArc (K s len l : ℕ) : Prop :=
  (s ≤ l ∧ l < s + len) ∨ (s ≤ l + 8 * K ∧ l + 8 * K < s + len)

instance (K s len l : ℕ) : Decidable (InArc K s len l) := by unfold InArc; infer_instance

/-- A witness: a listed base without the centre whose three vertices all have a position
(label `< 8K`: off the plane) and none of them a position in the arc. -/
def Witness (T : Finset (Finset ℕ)) (K r : ℕ) (lab : ℕ → ℕ) (s len : ℕ) : Prop :=
  ∃ t ∈ T, ∀ v ∈ t, v ≠ r ∧ lab v < 8 * K ∧ ¬InArc K s len (lab v)

/-- The requirements at a chosen neighbour `c.1` with direction `c.2` (even, `< 4K`).
Quarter number `m` starts at the position `c.2 + 2Km` and ends at `c.2 + 2Km + 2K`. -/
structure Requirements (T : Finset (Finset ℕ)) (K r : ℕ) (c : ℕ × ℕ) (lab : ℕ → ℕ) :
    Prop where
  /-- (R5) a base avoiding the `2K` positions of the quarter without its first point -/
  open_first : ∀ m < 4, Witness T K r lab (c.2 + 2 * K * m + 1) (2 * K)
  /-- (R5) a base avoiding the `2K` positions of the quarter without its last point -/
  open_last : ∀ m < 4, Witness T K r lab (c.2 + 2 * K * m) (2 * K)
  /-- (R4) if no listed base contains the centre and the chosen neighbour: a base avoiding
  all `2K + 1` positions of the closed quarter -/
  closed : (¬∃ t ∈ T, r ∈ t ∧ c.1 ∈ t) → ∀ m < 4, Witness T K r lab (c.2 + 2 * K * m) (2 * K + 1)

/-- The path test with requirements passes at `a - r - b`: ONE labelling for two crosses
that passes the ring test and meets the requirements at `a` and at `b`. -/
def ReqPasses2 (G : Graph) (T : Finset (Finset ℕ)) (r a b : ℕ) : Prop :=
  ∃ lab, RingLabelling G 2 r [(a, 0), (b, 2)] lab ∧ Requirements T 2 r (a, 0) lab ∧
    Requirements T 2 r (b, 2) lab

/-- The edge test with requirements passes at `r - a`. -/
def ReqPasses1 (G : Graph) (T : Finset (Finset ℕ)) (r a : ℕ) : Prop :=
  ∃ lab, RingLabelling G 1 r [(a, 0)] lab ∧ Requirements T 1 r (a, 0) lab

/-- In the labelling no vertex other than the chosen ones and their partners lies on a
chosen cross (label `8K + even`): the sharper domains of `deadQ2` (FIXED BASES). -/
def Strict (G : Graph) (K r : ℕ) (chosen : List (ℕ × ℕ)) (lab : ℕ → ℕ) : Prop :=
  ∀ v < G.n, v ≠ r → 8 * K ≤ lab v → lab v % 2 = 0 →
    ∃ c ∈ chosen, v = c.1 ∨ (G.Adj r v ∧ G.Adj c.1 v)

/-- FIXED BASES: three vertices whose rays are pairwise orthogonal form a triangle of `G`
(every base of the set of rays is a triangle of `G`; other pairs may be missing). -/
def FixedBases (G : Graph) (x : ℕ → V) : Prop :=
  ∀ u < G.n, ∀ v < G.n, ∀ w < G.n, u ≠ v → u ≠ w → v ≠ w →
    x u ⬝ᵥ x v = 0 → x u ⬝ᵥ x w = 0 → x v ⬝ᵥ x w = 0 → G.Adj u v ∧ G.Adj u w ∧ G.Adj v w

/-- The path test of the solver (`deadQ2`, bases fixed) passes at `a - r - b`: one labelling
with the sharper domains that passes the ring test and meets the requirements. -/
def ReqPassesFixed2 (G : Graph) (T : Finset (Finset ℕ)) (r a b : ℕ) : Prop :=
  ∃ lab, RingLabelling G 2 r [(a, 0), (b, 2)] lab ∧ Strict G 2 r [(a, 0), (b, 2)] lab ∧
    Requirements T 2 r (a, 0) lab ∧ Requirements T 2 r (b, 2) lab

/-- The edge test of the solver (`deadQ`, bases fixed) passes at `r - a`. -/
def ReqPassesFixed1 (G : Graph) (T : Finset (Finset ℕ)) (r a : ℕ) : Prop :=
  ∃ lab, RingLabelling G 1 r [(a, 0)] lab ∧ Strict G 1 r [(a, 0)] lab ∧
    Requirements T 1 r (a, 0) lab

end Ring
