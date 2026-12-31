import ProjectedSigns.Signs

/-!
# The checker of 056ap, section 4: definitions

`Slots` is a list of contexts and contacts with blocker sides; `Realises S p y` says that real vectors `y a` have them, seen from the pole `p`.
`check S c` is a computation with whole numbers: a number is a sum of unknown signs over the field with two elements (bit `i n + j`
is the sign `D(i, j)` of two direction variables `i < j`; bit 0 is the constant 1).  `Sound.lean`: `check S c = true` excludes `Realises S p y`.
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies

namespace ProjectedSigns

/-- **A partial list of contacts** between the slots `0, …, n - 1`.  Every slot stands for an active ray, turned towards the pole. -/
structure Slots where
  /-- number of slots -/
  n : ℕ
  /-- full contexts: orthogonal triples -/
  full : List (ℕ × ℕ × ℕ)
  /-- binary contexts: perpendicular pairs whose plane contains the pole -/
  pairs : List (ℕ × ℕ)
  /-- contacts: further perpendicular pairs -/
  contacts : List (ℕ × ℕ)
  /-- pairs of slots known to be different rays (perpendicular slots need not be listed) -/
  different : List (ℕ × ℕ)
  /-- blocker sides.  `(t, a, true)` says that `[t, a]` is positive, `(t, a, false)` that it is negative; of each list at least one
  entry holds. -/
  sides : List (List (ℕ × ℕ × Bool))

/-- One statement about a side. -/
def OnSide (p : E) (y : ℕ → E) (l : ℕ × ℕ × Bool) : Prop :=
  if l.2.2 then 0 < br p (y l.1) (y l.2.1) else br p (y l.1) (y l.2.1) < 0

/-- **The vectors `y 0, …, y (n - 1)` have the listed right angles and blocker sides, seen from the pole `p`.**  Other right angles and
equal rays in slots that are not listed as different are allowed. -/
structure Realises (S : Slots) (p : E) (y : ℕ → E) : Prop where
  height : ∀ a < S.n, 0 < ⟪p, y a⟫_ℝ
  full : ∀ q ∈ S.full, ⟪y q.1, y q.2.1⟫_ℝ = 0 ∧ ⟪y q.1, y q.2.2⟫_ℝ = 0 ∧ ⟪y q.2.1, y q.2.2⟫_ℝ = 0
  pairs : ∀ q ∈ S.pairs, IsPair p (y q.1) (y q.2)
  contacts : ∀ q ∈ S.contacts, ⟪y q.1, y q.2⟫_ℝ = 0
  different : ∀ q ∈ S.different, Off (y q.1) (y q.2)
  sides : ∀ c ∈ S.sides, ∃ l ∈ c, OnSide p y l

/-! ### Look-up -/

def mem2 (l : List (ℕ × ℕ)) (a b : ℕ) : Bool := l.any fun q => (q.1 == a && q.2 == b) || (q.1 == b && q.2 == a)

namespace Slots
variable (S : Slots)

/-- All numbers in the lists are below `n`. -/
def ok : Bool := decide (0 < S.n) && S.full.all (fun q => decide (q.1 < S.n ∧ q.2.1 < S.n ∧ q.2.2 < S.n)) &&
  S.pairs.all (fun q => decide (q.1 < S.n ∧ q.2 < S.n)) && S.contacts.all (fun q => decide (q.1 < S.n ∧ q.2 < S.n)) &&
  S.different.all (fun q => decide (q.1 < S.n ∧ q.2 < S.n)) &&
  S.sides.all (fun c => c.all fun l => decide (l.1 < S.n ∧ l.2.1 < S.n))

/-- a known right angle -/
def edge (a b : ℕ) : Bool := mem2 S.contacts a b || mem2 S.pairs a b ||
  S.full.any fun q => mem2 [(q.1, q.2.1), (q.1, q.2.2), (q.2.1, q.2.2)] a b

/-- different rays -/
def off (a b : ℕ) : Bool := S.edge a b || mem2 S.different a b

/-- The direction variable of a slot: the second slot of a binary context has the variable of the first one, with the opposite direction. -/
def var (a : ℕ) : ℕ := match S.pairs.find? (fun q => q.2 == a) with
  | some q => q.1
  | none => a

def neg (a : ℕ) : Bool := (S.pairs.find? fun q => q.2 == a).isSome

/-- The sign `D(a, b)` as a sum; `none` if both slots have the same variable. -/
def dm (a b : ℕ) : Option ℕ :=
  let i := S.var a
  let j := S.var b
  let c := if xor (S.neg a) (S.neg b) then 1 else 0
  if i < S.n ∧ j < S.n then
    if i < j then some (2 ^ (i * S.n + j) ^^^ c) else if j < i then some ((2 ^ (j * S.n + i) ^^^ 1) ^^^ c) else none
  else none

end Slots

/-! ### States and rules -/

/-- What is known: sums that are zero, signs of inner products `(a, b, m)`, and short slots. -/
structure State where
  zero : List ℕ
  dots : List (ℕ × ℕ × ℕ)
  short : List ℕ

/-- Elimination: each stored sum removes its highest term. -/
def reduce (F : List ℕ) (m : ℕ) : ℕ := F.foldr (fun f m => if m.testBit (Nat.log2 f) then m ^^^ f else m) m

inductive Out where
  | fail
  | closed
  | next (s : State)

def Out.bind : Out → (State → Out) → Out
  | .next s, f => f s
  | .closed, _ => .closed
  | .fail, _ => .fail

/-- Add the equation `m = 0`. -/
def addZero (s : State) (m : ℕ) : Out :=
  let r := reduce s.zero m
  if r = 0 then .next s else if r = 1 then .closed else .next { s with zero := r :: s.zero }

/-- The known sign of `⟪a, b⟫`. -/
def dot (s : State) (a b : ℕ) : Option ℕ :=
  if a = b then some 0 else match s.dots.find? (fun q => (q.1 == a && q.2.1 == b) || (q.1 == b && q.2.1 == a)) with
    | some q => some q.2.2
    | none => none

/-- Add: `⟪a, b⟫` is not zero and has the sign `m`. -/
def addDot (S : Slots) (s : State) (a b m : ℕ) : Out :=
  if S.edge a b then .closed else match dot s a b with
    | some m' => addZero s (m ^^^ m')
    | none => .next { s with dots := (a, b, m) :: s.dots }

/-- `⟪a, b⟫` is zero, or has the sign `g`. -/
def zeroOr (S : Slots) (s : State) (a b g : ℕ) : Bool := S.edge a b || match dot s a b with
  | some m => reduce s.zero (m ^^^ g) == 0
  | none => false

/-- **The rules.** -/
inductive Rule where
  /-- formula (2) on the walk `a, i, j, b`; rule (1) is the case of a binary context `i, j` -/
  | walk (a i j b : ℕ)
  /-- a full triangle -/
  | tri (a b c : ℕ)
  /-- neighbours `a`, `b` of `i` on different sides -/
  | opp (i a b : ℕ)
  /-- neighbours `a`, `b` of `i` on one side -/
  | same (i a b : ℕ)
  /-- four directions: the first two of the three signs agree, the third is opposite -/
  | four (a b c d : ℕ)
  /-- three neighbours of `i` and `z`: gives the sign of `⟪c, z⟫` -/
  | nbr (i a b c z : ℕ)
  /-- a full context and `z`: `⟪a, z⟫`, `⟪b, z⟫` are not positive, so `⟪c, z⟫` is -/
  | full (a b c z : ℕ)
  /-- a full context and `z`: each of the three products is zero or has the sign `g`; then `g` is positive -/
  | fullEq (a b c z g : ℕ)
  /-- the same two rules for a binary context -/
  | pair (t s z : ℕ)
  | pairEq (t s z g : ℕ)
  /-- a contact `a b` of binary contexts `a a'`, `b b'`: `⟪a', b'⟫ > 0` -/
  | cross (a a' b b' : ℕ)
  /-- short slots `t`, `u`; `s` is the partner of `t` -/
  | short (t s u : ℕ)
  /-- the list number `k` of sides: all entries but number `i` are known to be false, so this one holds -/
  | side (k i : ℕ)

/-- The condition of a statement about a side in terms of sums is known to fail. -/
def sideFails (S : Slots) (s : State) (l : ℕ × ℕ × Bool) : Bool := match S.dm l.1 l.2.1 with
  | some m => reduce s.zero (m ^^^ if l.2.2 then 1 else 0) == 0
  | none => false

def step (S : Slots) (s : State) : Rule → Out
  | .walk a i j b => if S.edge a i && S.edge i j && S.edge j b && S.off a j && S.off b i then
      match S.dm a j, S.dm i b with
      | some m, some m' => addDot S s a b (m ^^^ m')
      | _, _ => .fail
    else .fail
  | .tri a b c => if S.edge a b && S.edge b c && S.edge c a then
      match S.dm a b, S.dm b c, S.dm c a with
      | some f, some g, some h => (addZero s (f ^^^ g)).bind fun s' => addZero s' (g ^^^ h)
      | _, _, _ => .fail
    else .fail
  | .opp i a b => if S.edge i a && S.edge i b then
      match S.dm i a, S.dm i b, S.dm a b with
      | some f, some g, some h => if reduce s.zero ((f ^^^ g) ^^^ 1) = 0 then addZero s (h ^^^ f) else .fail
      | _, _, _ => .fail
    else .fail
  | .same i a b => if S.edge i a && S.edge i b then
      match S.dm i a, S.dm i b with
      | some f, some g => if reduce s.zero (f ^^^ g) = 0 then addDot S s a b 0 else .fail
      | _, _ => .fail
    else .fail
  | .four a b c d => match S.dm a b, S.dm c d, S.dm a c, S.dm b d, S.dm a d, S.dm b c with
      | some ab, some cd, some ac, some bd, some ad, some bc =>
        if reduce s.zero ((ab ^^^ cd) ^^^ ((ac ^^^ bd) ^^^ 1)) = 0 then addZero s (((ad ^^^ bc) ^^^ (ab ^^^ cd)) ^^^ 1) else .fail
      | _, _, _, _, _, _ => .fail
  | .nbr i a b c z => if S.edge i a && S.edge i b && S.edge i c && S.off a b && S.off b c && S.off c a then
      match S.dm b c, S.dm c a, S.dm a b with
      | some bc, some ca, some ab =>
        if S.edge a z then
          if S.edge b z then (if (dot s c z).isSome then .closed else .fail)
          else match dot s b z with
            | some g => addDot S s c z (((ca ^^^ g) ^^^ 1) ^^^ ab)
            | none => .fail
        else match dot s a z with
          | none => .fail
          | some f => if S.edge b z then addDot S s c z (((bc ^^^ f) ^^^ 1) ^^^ ab) else match dot s b z with
            | none => .fail
            | some g => if reduce s.zero ((bc ^^^ f) ^^^ (ca ^^^ g)) = 0 then addDot S s c z (((bc ^^^ f) ^^^ 1) ^^^ ab) else .fail
      | _, _, _ => .fail
    else .fail
  | .full a b c z => if S.edge a b && S.edge a c && S.edge b c && zeroOr S s a z 1 && zeroOr S s b z 1 then addDot S s c z 0 else .fail
  | .fullEq a b c z g => if S.edge a b && S.edge a c && S.edge b c && zeroOr S s a z g && zeroOr S s b z g && zeroOr S s c z g then
      addZero s g else .fail
  | .pair t u z => if mem2 S.pairs t u && zeroOr S s t z 1 then addDot S s u z 0 else .fail
  | .pairEq t u z g => if mem2 S.pairs t u && zeroOr S s t z g && zeroOr S s u z g then addZero s g else .fail
  | .cross a a' b b' => if mem2 S.pairs a a' && mem2 S.pairs b b' && S.edge a b && S.off a' b then addDot S s a' b' 0 else .fail
  | .short t u v => if mem2 S.pairs t u && s.short.contains t && s.short.contains v && S.off u v then addDot S s t v 0 else .fail
  | .side k i => match S.sides[k]? with
      | some c => if (c.eraseIdx i).all (sideFails S s) then
          match c[i]? with
          | some l => match S.dm l.1 l.2.1 with
            | some m => addZero s (m ^^^ if l.2.2 then 0 else 1)
            | none => .fail
          | none => .fail
        else .fail
      | none => .fail

/-- **Certificates**: apply a rule and go on; distinguish the two values of a sum; distinguish which slot of a binary context is short. -/
inductive Cert where
  | stop
  | rule (r : Rule) (c : Cert)
  | split (m : ℕ) (c₀ c₁ : Cert)
  | short (t u : ℕ) (c₀ c₁ : Cert)

/-- The certificate leads to a contradiction from the state `s`. -/
def run (S : Slots) : Cert → State → Bool
  | .stop, _ => false
  | .rule r c, s => match step S s r with
      | .fail => false
      | .closed => true
      | .next s' => run S c s'
  | .split m c₀ c₁, s =>
      (match addZero s m with | .fail => false | .closed => true | .next s' => run S c₀ s') &&
      (match addZero s (m ^^^ 1) with | .fail => false | .closed => true | .next s' => run S c₁ s')
  | .short t u c₀ c₁, s => mem2 S.pairs t u && run S c₀ { s with short := t :: s.short } && run S c₁ { s with short := u :: s.short }

/-- **The checker.** -/
def check (S : Slots) (c : Cert) : Bool := S.ok && run S c ⟨[], [], []⟩

end ProjectedSigns
