import Interval.Examples
import Linear.Statement

/-!
# Yu–Oh and four pairwise short pairs: definitions and statements

Text: math-model 016 (`yu-oh/016-virtual-cliques.md`, commit 82340998).  Only definitions and statements
(as `Prop`s).  From `lean-rules`: `E`, `IsEmbedding`, `orthGraph`; from `Interval`: `csq` (`cos²` of the
angle of two lines), `Orthogonal` (nonzero vectors, joined vertices orthogonal, coincidences allowed),
`Refuted`, integer rays `toE`, `dotZ`.
-/

open scoped InnerProductSpace

namespace YuOh

open TriangleRules Interval

variable {V : Type}

/-! ### Short pairs -/

/-- **The eight-ray witness** for the terminals `p`, `q`: bases `{a, b, c}` and `{a', b', d}`, `p` joined to
`a` and `a'`, `q` joined to `b` and `b'`, `c` joined to `d`; eight different vertices. -/
structure Gadget (G : SimpleGraph V) (p q a b c a' b' d : V) : Prop where
  pa : G.Adj p a
  qb : G.Adj q b
  ab : G.Adj a b
  ac : G.Adj a c
  bc : G.Adj b c
  pa' : G.Adj p a'
  qb' : G.Adj q b'
  ab' : G.Adj a' b'
  ad : G.Adj a' d
  bd : G.Adj b' d
  cd : G.Adj c d
  nodup : [p, q, a, b, c, a', b', d].Nodup

/-- `p`, `q` are the terminals of an eight-ray gadget. -/
def IsGadgetPair (G : SimpleGraph V) (p q : V) : Prop := ∃ a b c a' b' d, Gadget G p q a b c a' b' d

/-- **Short**: joined, or the terminals of an eight-ray gadget. -/
def Short (G : SimpleGraph V) (p q : V) : Prop := G.Adj p q ∨ IsGadgetPair G p q

/-! ### The thirteen rays -/

/-- The rays of Yu and Oh: three axes (0 to 2), six face diagonals (3 to 8), four body diagonals (9 to 12)
of a cube. -/
def cube : Fin 13 → ℤ × ℤ × ℤ :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1),
    (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0),
    (1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]

/-- The numbers of the four body diagonals. -/
def diag : Fin 4 → Fin 13 := ![9, 10, 11, 12]

/-- `f` finds in `x` the thirteen rays, turned by the orthogonal map `U`. -/
def Copy (x : V → E) (f : Fin 13 → V) (U : E ≃ₗᵢ[ℝ] E) : Prop :=
  ∀ i, ∃ r : ℝ, x (f i) = r • U (toE (cube i))

/-- `W` is the set of vertices of a Yu–Oh configuration and `K` the set of its four body diagonals. -/
def IsYuOh (x : V → E) (K W : Set V) : Prop :=
  ∃ f U, Copy x f U ∧ K = Set.range (f ∘ diag) ∧ W = Set.range f

/-- `K` consists of four different vertices, pairwise short. -/
def ShortFour (G : SimpleGraph V) (K : Set V) : Prop :=
  ∃ t : Fin 4 → V, Function.Injective t ∧ K = Set.range t ∧ ∀ i j, i ≠ j → Short G (t i) (t j)

/-! ### Item 1: the gadget -/

/-- `cos² ≤ 1/9` for the terminals (from `Interval.phi2`; coincidences allowed). -/
def GadgetBound : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), Orthogonal G x →
  ∀ p q, Short G p q → csq (x p) (x q) ≤ 1 / 9

/-- With different rays the terminals of a gadget are not orthogonal. -/
def GadgetNotOrth : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
  ∀ p q, IsGadgetPair G p q → ⟪x p, x q⟫_ℝ ≠ 0

/-- **Equality fixes the inner rays, coordinates.**  If `cos² = 1/9` there are orthogonal axes in which the
lines of the eight rays are `p = (1,1,1)`, `q = (-1,1,1)`, `c = (0,1,0)`, `a = (1,0,-1)`, `b = (1,0,1)`,
`d = (0,0,1)`, `a' = (1,-1,0)`, `b' = (1,1,0)`.  Coincidences allowed. -/
def GadgetEqual : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), Orthogonal G x →
  ∀ p q a b c a' b' d, Gadget G p q a b c a' b' d → csq (x p) (x q) = 1 / 9 →
    ∃ U : E ≃ₗᵢ[ℝ] E,
      (∃ r : ℝ, x p = r • U (toE (1, 1, 1))) ∧ (∃ r : ℝ, x q = r • U (toE (-1, 1, 1))) ∧
      (∃ r : ℝ, x c = r • U (toE (0, 1, 0))) ∧ (∃ r : ℝ, x a = r • U (toE (1, 0, -1))) ∧
      (∃ r : ℝ, x b = r • U (toE (1, 0, 1))) ∧ (∃ r : ℝ, x d = r • U (toE (0, 0, 1))) ∧
      (∃ r : ℝ, x a' = r • U (toE (1, -1, 0))) ∧ ∃ r : ℝ, x b' = r • U (toE (1, 1, 0))

/-- **Equality fixes the inner rays, uniqueness.**  Different rays, `cos² = 1/9`: two gadgets with the same
terminals have the same six inner rays, and the same pair `c, d`. -/
def GadgetUnique : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
  ∀ p q a b c a' b' d a₂ b₂ c₂ a₂' b₂' d₂, Gadget G p q a b c a' b' d →
    Gadget G p q a₂ b₂ c₂ a₂' b₂' d₂ → csq (x p) (x q) = 1 / 9 →
    ({c, d} : Set V) = {c₂, d₂} ∧ ({a, b, a', b'} : Set V) = {a₂, b₂, a₂', b₂'}

/-! ### Item 2: four pairwise short rays -/

/-- **Four pairwise short rays are the body diagonals of a cube, and the thirteen rays are there.**  `G` may be
a partial graph of right angles.  The rays `t 0, …, t 3` are the body diagonals in this order; no two of
them are joined; every inner ray of every gadget between two of them is one of the nine axes and face
diagonals `f 0, …, f 8`. -/
def FourShort : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
  ∀ t : Fin 4 → V, (∀ i j, i ≠ j → Short G (t i) (t j)) →
    ∃ f U, Copy x f U ∧ (∀ i, f (diag i) = t i) ∧
      (∀ i j, i ≠ j → csq (x (t i)) (x (t j)) = 1 / 9 ∧ ¬G.Adj (t i) (t j)) ∧
      ∀ i j, i ≠ j → ∀ a b c a' b' d, Gadget G (t i) (t j) a b c a' b' d →
        ∀ v ∈ [a, b, c, a', b', d], ∃ k : Fin 13, k.val < 9 ∧ v = f k

/-- **No orthogonal pair** in four pairwise short rays; coinciding rays allowed. -/
def NoOrthogonalPair : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), Orthogonal G x →
  ∀ t : Fin 4 → V, (∀ i j, i ≠ j → Short G (t i) (t j)) → ∀ i j, i ≠ j → ⟪x (t i), x (t j)⟫_ℝ ≠ 0

/-- **The bijection.**  Different rays, all right angles in the graph: the sets of four pairwise short rays
correspond one to one to the Yu–Oh sets, each four being the body diagonals of its set. -/
def Bijection : Prop := ∀ {V : Type} (x : V → E), IsEmbedding (orthGraph x) x →
  ∃ Φ : {K : Set V // ShortFour (orthGraph x) K} ≃ {W : Set V // ∃ K, IsYuOh x K W},
    ∀ K, IsYuOh x K.1 (Φ K).1

/-! ### Item 4: further restrictions -/

/-- Two sets of four pairwise short rays with two common rays are equal. -/
def EdgeDisjoint : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
  ∀ K K' : Set V, ShortFour G K → ShortFour G K' →
    ∀ p q, p ≠ q → p ∈ K → q ∈ K → p ∈ K' → q ∈ K' → K = K'

/-- A ray that is not one of four pairwise short rays is short to at most two of them. -/
def NoOutside : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
  ∀ t : Fin 4 → V, (∀ i j, i ≠ j → Short G (t i) (t j)) → ∀ v, (∀ i, v ≠ t i) →
    ¬∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Short G v (t i) ∧ Short G v (t j) ∧ Short G v (t k)

/-- `p, q` short, `r` and `s` short to both. -/
structure Five (G : SimpleGraph V) (p q r s : V) : Prop where
  pq : Short G p q
  pr : Short G p r
  ps : Short G p s
  qr : Short G q r
  qs : Short G q s

/-- **Five short pairs**: the sixth has `|cos| ≥ 1/3`; coincidences allowed. -/
def FiveShort : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), Orthogonal G x →
  ∀ p q r s, Five G p q r s → 1 / 9 ≤ csq (x r) (x s)

/-- **Equality**: then the sixth pair has a gadget too in the full graph of right angles, and the four rays are
the body diagonals of a Yu–Oh set. -/
def FiveEqual : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), IsEmbedding G x →
  ∀ p q r s, Five G p q r s → csq (x r) (x s) = 1 / 9 →
    IsGadgetPair (orthGraph x) r s ∧ ∃ W, IsYuOh x {p, q, r, s} W

/-- **Five short pairs, one of them a right angle**: `|cos| ≥ 5/9` for the sixth; coincidences allowed. -/
def FiveNinths : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), Orthogonal G x →
  ∀ p q r s, Five G p q r s →
    (G.Adj p q ∨ G.Adj p r ∨ G.Adj p s ∨ G.Adj q r ∨ G.Adj q s) → 25 / 81 ≤ csq (x r) (x s)

/-- So `r = s = 1` is not refuted by three forced moves. -/
def NotThreeMoves : Prop := ∀ {V : Type} (G : SimpleGraph V) (x : V → E), Orthogonal G x →
  ∀ p q r s, Five G p q r s →
    (G.Adj p q ∨ G.Adj p r ∨ G.Adj p s ∨ G.Adj q r ∨ G.Adj q s) → ¬Refuted G 3 {r, s}

/-! ### Generalisations -/

/-- **Moment inequality**, any dimension, any finite family of nonzero vectors, any real weights. -/
def Moment : Prop := ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type} [Fintype ι] (x : ι → F) (w : ι → ℝ), (∀ i, x i ≠ 0) →
    (∑ i, w i) ^ 2 ≤ Module.finrank ℝ F * ∑ i, ∑ j, w i * w j * csq (x i) (x j)

/-- **Dependent unit vectors.**  `n` linearly dependent unit vectors, any real inner product space, all
`|⟪·,·⟫| ≤ 1/(n-1)`: after changes of sign all inner products are `-1/(n-1)` (a regular simplex, seen from
its centre).  Four vectors in space: `n - 1 = 3`. -/
def Simplex : Prop := ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  (t : Fin n → F), (∀ i, ‖t i‖ = 1) → ¬LinearIndependent ℝ t →
    (∀ i j, i ≠ j → |⟪t i, t j⟫_ℝ| * (n - 1) ≤ 1) →
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i j, i ≠ j → ⟪ε i • t i, ε j • t j⟫_ℝ * (n - 1) = -1

/-! ### Item 3: the checker -/

/-- Joined in the list of edges. -/
def adjb (G : Ring.Graph) (a b : ℕ) : Bool := G.edges.contains (a, b) || G.edges.contains (b, a)

/-- Is `a` joined to one of the rays of `S`? -/
def zerob (G : Ring.Graph) (S : List ℕ) (a : ℕ) : Bool := S.any (adjb G a)

/-- Do these forced moves refute the 1s in `S`?  A move `(a, b, c)`: a base, `a` and `b` are 0, so `c` is 1.
At the end two 1s are joined. -/
def refuteb (G : Ring.Graph) : List ℕ → List (ℕ × ℕ × ℕ) → Bool
  | S, [] => S.any (zerob G S)
  | S, (a, b, c) :: M => adjb G a b && adjb G a c && adjb G b c && zerob G S a && zerob G S b &&
      refuteb G (c :: S) M

/-- 45 times the bound for `cos²` after `s` moves: 0, 0, 1/9, 1/5, then 1. -/
def bound45 : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 5
  | 3 => 9
  | _ => 45

/-- 45 times a bound for `cos²` of the pair `v, u`: from the moves if they are correct, otherwise 1. -/
def link (G : Ring.Graph) (v u : ℕ) (M : List (ℕ × ℕ × ℕ)) : ℕ :=
  if refuteb G [v, u] M then bound45 M.length else 45

/-- A list of rays: each with a weight and with moves for its pairs with the later rays, in order. -/
abbrev Cert := List (ℕ × ℕ × List (List (ℕ × ℕ × ℕ)))

/-- 45 times a bound for the sum over the later rays of weight times `cos²`. -/
def rowTotal (G : Ring.Graph) (v : ℕ) : Cert → List (List (ℕ × ℕ × ℕ)) → ℕ
  | [], _ => 0
  | (_, w, _) :: C, [] => 45 * w + rowTotal G v C []
  | (u, w, _) :: C, M :: Ms => w * link G v u M + rowTotal G v C Ms

/-- 45 times a bound for the sum over all pairs of the two weights times `cos²`. -/
def pairTotal (G : Ring.Graph) : Cert → ℕ
  | [] => 0
  | (v, w, Ms) :: C => w * rowTotal G v C Ms + pairTotal G C

def weight (C : Cert) : ℕ := (C.map fun e => e.2.1).sum
def squares (C : Cert) : ℕ := (C.map fun e => e.2.1 ^ 2).sum

/-- **The checker**: the bounds contradict the moment inequality in dimension three. -/
def check (G : Ring.Graph) (C : Cert) : Bool :=
  G.edges.all (fun e => decide (e.1 < G.n ∧ e.2 < G.n)) && C.all (fun e => decide (e.1 < G.n)) &&
    decide (2 * pairTotal G C + 45 * squares C < 15 * weight C ^ 2)

/-- **Soundness**: not even a position with coinciding rays. -/
def Sound : Prop := ∀ (G : Ring.Graph) (C : Cert), check G C = true → ¬Linear.Placeable G

/-- Soundness for embeddings with different rays. -/
def SoundEmb : Prop := ∀ (G : Ring.Graph) (C : Cert), check G C = true → ¬Ring.Embeddable G

end YuOh
