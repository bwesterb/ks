import FrameRings.Statement

/-!
# Two cycles for one common system of matchings: definitions (math-model 060l)

Definitions only.  Theorems: `Main.lean`; general forms: `General.lean`; controls: `Examples.lean`.

Three languages occur, and the library shows that they say the same.
* **Lists of equations.**  `(u, v, g)` stands for the equation `h v - h u = g` between the values ("potentials") at `u` and `v`.
* **Multigraphs** with loops and parallel edges: the edge `e` goes from `s e` to `t e` with gain `g e`; `Route`, `IsSimpleCycle`.
* **Graphs** `G : SimpleGraph W` with a gain on every directed edge: `gain γ c` for a walk `c` of Mathlib; simple cycles are `Walk.IsCycle`.
From `FrameRings`: `Frame G`, `rayFrameGraph G`, `Slots G`, `Colourable G`, `IsRing`, `Axes`.
-/

open SimpleGraph FrameRings

namespace TwoCycles

/-! ### Lists of equations -/

section equations
variable {V K : Type*} [AddCommGroup K]

/-- The values `h` satisfy all equations `h v - h u = g` of the list `D`. -/
def Sat (D : Set (V × V × K)) (h : V → K) : Prop := ∀ u v g, (u, v, g) ∈ D → h v - h u = g

/-- **Balanced**: potentials exist. -/
def Balanced (D : Set (V × V × K)) : Prop := ∃ h, Sat D h

end equations

/-! ### Multigraphs with gains -/

section multigraph
variable {V E K : Type*} [AddCommGroup K]

/-- The equations of the edges in `S`. -/
def eqs (s t : E → V) (g : E → K) (S : Set E) : Set (V × V × K) := (fun e => (s e, t e, g e)) '' S

/-- `Route s t g u v l c`: a route from `u` to `v` along the edges of `l`, in either direction, with gain `c`.  The list `l` gives for every
step the point where it starts and the edge. -/
inductive Route (s t : E → V) (g : E → K) : V → V → List (V × E) → K → Prop
  | nil (v) : Route s t g v v [] 0
  | forward (e) {w l c} : Route s t g (t e) w l c → Route s t g (s e) w ((s e, e) :: l) (g e + c)
  | backward (e) {w l c} : Route s t g (s e) w l c → Route s t g (t e) w ((t e, e) :: l) (-g e + c)

/-- **An unbalanced simple cycle of a multigraph**: a closed route with nonzero gain that leaves every point at most once and uses every edge at
most once.  A loop with nonzero gain and two parallel edges with different gains are such cycles. -/
structure IsUnbalancedCycle (s t : E → V) (g : E → K) (l : List (V × E)) : Prop where
  points : (l.map Prod.fst).Nodup
  edges : (l.map Prod.snd).Nodup
  closed : ∃ v c, Route s t g v v l c ∧ c ≠ 0

end multigraph

/-! ### Graphs with gains -/

section graph
variable {W K : Type*} [AddCommGroup K]

/-- The gain of a walk: the sum of `γ a b` over its steps from `a` to `b`. -/
def gain (γ : W → W → K) {H : SimpleGraph W} : ∀ {a b : W}, H.Walk a b → K
  | _, _, .nil => 0
  | a, _, .cons (v := w) _ p => γ a w + gain γ p

/-- The gain is negated for reverse travel. -/
def Anti (H : SimpleGraph W) (γ : W → W → K) : Prop := ∀ a b, H.Adj a b → γ b a = -γ a b

end graph

/-! ### Oriented right angles -/

section orientation
variable {V : Type} (G : SimpleGraph V)

/-- **An orientation of the right angles in which every base is a directed triangle.**  `arrow v w = 1` if the edge is directed from `v` to `w`,
and `-1` if it is directed from `w` to `v`. -/
structure Orientation where
  arrow : V → V → ZMod 3
  one : ∀ v w, G.Adj v w → arrow v w = 1 ∨ arrow v w = -1
  anti : ∀ v w, G.Adj v w → arrow w v = -arrow v w
  /-- going around a triangle all three edges have the same direction -/
  cyclic : ∀ u v w, G.Adj u v → G.Adj v w → G.Adj w u → arrow u v = arrow v w

/-- The edge from `v` to `w` lies in a base (a triangle). -/
def InBase (v w : V) : Prop := G.Adj v w ∧ ∃ u, G.Adj u v ∧ G.Adj u w

/-- **An extra pair**: a right angle that belongs to no base. -/
def ExtraPair (v w : V) : Prop := G.Adj v w ∧ ¬∃ u, G.Adj u v ∧ G.Adj u w

/-- The graph of the edges in bases (`G₀` in the text). -/
def baseGraph : SimpleGraph V where
  Adj := InBase G
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ k => k.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

variable {G}

/-- A base among the frames. -/
def Frame.IsBase (F : FrameRings.Frame G) : Prop := G.IsNClique 3 F.1

/-- **The slots are in the prescribed cyclic order**: if the edge goes from `v` to `w`, then `w` comes directly after `v`. -/
def Fits (O : Orientation G) (L : Slots G) : Prop :=
  ∀ F : FrameRings.Frame G, ∀ v ∈ F, ∀ w ∈ F, v ≠ w → (L.place F w - L.place F v : Fin 3) = O.arrow v w

/-- The gain on the graph of rays and frames: from a frame to a ray the slot of the ray, back its negative. -/
def slotGain (L : Slots G) : V ⊕ FrameRings.Frame G → V ⊕ FrameRings.Frame G → ZMod 3
  | .inr F, .inl v => L.place F v
  | .inl v, .inr F => -(show ZMod 3 from L.place F v)
  | _, _ => 0

/-- **The matching of the axes of `F` with those of `F'` that keeps the ray `v` and the cyclic order.** -/
def shift (L : Slots G) (v : V) (F F' : FrameRings.Frame G) : Equiv.Perm (Fin 3) :=
  Equiv.addRight (L.place F' v - L.place F v)

/-- **A coherent ring**: a simple ring of frames (`IsRing`: different frames, all three axes are moved) with different pivots, in which every
matching keeps the cyclic order. -/
structure IsCoherentRing (L : Slots G) (n : ℕ) (F : ℕ → FrameRings.Frame G) (v : ℕ → V) : Prop where
  ring : IsRing L n F v fun k => shift L (v k) (F k) (F (k + 1))
  pivots : ∀ k < n, ∀ l < n, v k = v l → k = l

/-- The places where a ring passes between a ray and a frame: `v k` with `F k` and with `F (k + 1)`. -/
def incidences (n : ℕ) (F : ℕ → FrameRings.Frame G) (v : ℕ → V) : Set (V × FrameRings.Frame G) :=
  {p | ∃ k < n, p = (v k, F k) ∨ p = (v k, F (k + 1))}

/-- Two rings that share no extra frame: a frame that occurs in both is a base. -/
def ShareOnlyBases (n : ℕ) (F : ℕ → FrameRings.Frame G) (n' : ℕ) (F' : ℕ → FrameRings.Frame G) : Prop :=
  ∀ k < n, ∀ l < n', F k = F' l → Frame.IsBase (F k)

end orientation

/-! ### The matching given by a pole -/

section pole
open scoped InnerProductSpace
open TriangleRules (E orthGraph IsKS)
open BowTies

/-- Its sign is the sign of `det (p, a, b)` when `a` and `b` are replaced by the representatives of their lines that face `p`. -/
noncomputable def poleSign (p a b : E) : ℝ := ⟪p, a⟫_ℝ * ⟪p, b⟫_ℝ * ⟪p, cross a b⟫_ℝ

/-- **A generic pole**: at a right angle to no ray, and to no third axis of a right angle. -/
structure IsPole {V : Type} (x : V → E) (p : E) : Prop where
  ray : ∀ v, ⟪p, x v⟫_ℝ ≠ 0
  axis : ∀ v w, (orthGraph x).Adj v w → ⟪p, cross (x v) (x w)⟫_ℝ ≠ 0

open Classical in
/-- **The pole rule**: the edge goes from `v` to `w` if `det (p, x v, x w) > 0` for the representatives that face the pole. -/
noncomputable def poleArrow {V : Type} (x : V → E) (p : E) (v w : V) : ZMod 3 := if 0 < poleSign p (x v) (x w) then 1 else -1

/-- The three axes are numbered in the cyclic order of the pole. -/
def PoleOrder (p : E) (f : Fin 3 → E) : Prop := ∀ i, 0 < poleSign p (f i) (f (i + 1))

/-- **A turn about `v` that does not pass the cut.**  `a t`, `0 ≤ t ≤ 1`, is one of the two moving axes; the third axis is `cross v (a t)`.  The frame
`v, a t, cross v (a t)` is the cut frame (obtained by projecting the pole perpendicular to `v`) exactly if one of the two moving axes is at a right angle to `p`. -/
structure AvoidsCut (p v : E) (a : ℝ → E) : Prop where
  continuous : ContinuousOn a (Set.Icc 0 1)
  about : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪v, a t⟫_ℝ = 0
  uncut : ∀ t ∈ Set.Icc (0 : ℝ) 1, ⟪p, a t⟫_ℝ ≠ 0 ∧ ⟪p, cross v (a t)⟫_ℝ ≠ 0

end pole

end TwoCycles
