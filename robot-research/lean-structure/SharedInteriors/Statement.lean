import AlternatingPaths.Main

/-!
# Shared interiors force long alternating paths: definitions (math-model 056az)

Definitions only.  Everything about the four interior bases comes from `AlternatingPaths` (056aw):
`IsFrame a b c`; `InClass a b c i v` (octant `i`); `selected x a b c i` (`S_i`); `pairGraph x a b c i j` (the right
angles on the symmetric difference of `S_i` and `S_j`); `IsQuad x a b c p` (`p i j` is the ray in octant `j` of a base
`D_i` of interiors that misses octant `i`); `len x a b c p i j` (`L_ij`, `⊤` if there is no path); `pairs` (the six
pairs `i < j`); `col i j` (the coordinate `i XOR j`, counted from 0); `cd a b c v r` (coordinate `r` of `v`);
`rat a b c v q r = |v_r| / |v_q|`.
-/

open scoped InnerProductSpace
open TriangleRules AlternatingPaths

namespace SharedInteriors

variable {V : Type*}

/-- `d j`, for the three `j ≠ i`, are the rays of one base of interiors that misses octant `i`; `d j` lies in
octant `j` (the value `d i` is not used).  `IsQuad x a b c p` says this for `p 0, p 1, p 2, p 3`. -/
structure Misses (x : V → E) (a b c : E) (i : Fin 4) (d : Fin 4 → V) : Prop where
  off : ∀ j, i ≠ j → OffPlanes a b c (x (d j))
  mem : ∀ j, i ≠ j → d j ∈ selected x a b c j
  orth : ∀ j k, i ≠ j → i ≠ k → j ≠ k → ⟪x (d j), x (d k)⟫_ℝ = 0

/-- `P_r Q_r` of the text, for a base `d` that misses octant `i` and a base `e` that misses octant `j`:
`P_r = |u_r| / |u_q|` for the end point `u = d j`, `Q_r` the same for the end point `e i`; `q = i XOR j`. -/
noncomputable def endProduct (x : V → E) (a b c : E) (i j : Fin 4) (d e : Fin 4 → V) (r : Fin 3) : ℝ :=
  rat a b c (x (d j)) (col i j) r * rat a b c (x (e i)) (col i j) r

/-- The two vectors lie on one line (the multiple is not zero for the rays of a base). -/
def SameLine (u v : E) : Prop := ∃ r : ℝ, u = r • v

/-- `D_i` and `D_j` share their ray in octant `k`.  For different rays this is `p i k = p j k`. -/
def ShareAt (x : V → E) (p : Fin 4 → Fin 4 → V) (i j k : Fin 4) : Prop :=
  k ≠ i ∧ k ≠ j ∧ SameLine (x (p i k)) (x (p j k))

/-- The intersection graph of the four bases. -/
def meetGraph (x : V → E) (p : Fin 4 → Fin 4 → V) : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ((∃ k, ShareAt x p i j k) ∨ ∃ k, ShareAt x p j i k)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The intersection graph of four bases given as sets of rays. -/
def interGraph (D : Fin 4 → Finset V) : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ ∃ v, v ∈ D i ∧ v ∈ D j
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ => And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `d`: the number of direct pairs. -/
noncomputable def direct (L : Fin 4 → Fin 4 → ℕ∞) : ℕ := {e ∈ pairs | L e.1 e.2 = 1}.card

/-- `h`: the number of long pairs. -/
noncomputable def long (L : Fin 4 → Fin 4 → ℕ∞) : ℕ := {e ∈ pairs | 5 ≤ L e.1 e.2}.card

end SharedInteriors
