import NineRequired.Main
import CommonMate.Contacts

/-!
# At most two pairs with a choice of contact degree one: definitions (math-model 056aa)

Definitions only.  Theorems: `Main.lean` (sections 1 to 3) and `Cost.lean` (section 4); controls: `Examples.lean`.

From other libraries:
* `Cutting.IsRays x`: `x : V → E` gives nonzero vectors on different lines of ℝ³; `V` may be infinite;
* `Exchange.IsBase x t`: `t` consists of three different rays, pairwise at right angles;
* `Cutting.Forces x F v`: every set of rays that contains `v` and has no right angle misses some base of the list `F` completely
  ("`F` forbids `v` at one");
* `NineRequired.Contact x v A B a b`: the bases `A`, `B` have no common ray, `a ∈ A`, `b ∈ B`, `a ⟂ b`, and neither `a` nor `b`
  is at a right angle to `v`;
* `NineRequired.Touched x v t`: some ray of the base `t` is at a right angle to `v`.  Then `t` leaves a **pair** context (its two
  other rays); otherwise it leaves a full triple.

`v` is the prescribed ray (`x` in the text); a ray is *active* if it is not at a right angle to `v`.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace ActivePairs

variable {V : Type}

/-- `a` and `b` are the two ends of a **contact** for the list `F`: active, at a right angle, and in two members of `F` without a
common ray. -/
def Linked (x : V → E) (v : V) (F : Finset (Finset V)) (a b : V) : Prop :=
  ∃ A ∈ F, ∃ B ∈ F, NineRequired.Contact x v A B a b

/-- All rays of the bases in the list. -/
noncomputable def rays (F : Finset (Finset V)) : Finset V := F.biUnion id

/-- **The contact degree**: the number of different partners of `a` in contacts. -/
noncomputable def deg (x : V → E) (v : V) (F : Finset (Finset V)) (a : V) : ℕ := ((rays F).filter (Linked x v F a)).card

/-- **The contacts**, as unordered pairs of rays: a pair counts once, however many bases supply it.  The number `m` of the text is
`(contacts x v F).card`. -/
noncomputable def contacts (x : V → E) (v : V) (F : Finset (Finset V)) : Finset (Sym2 V) :=
  (rays F).sym2.filter fun s => ∃ a b, s = s(a, b) ∧ Linked x v F a b

/-- The bases that leave a pair context.  The number `b` of the text is `(pairs x v F).card`. -/
noncomputable def pairs (x : V → E) (v : V) (F : Finset (Finset V)) : Finset (Finset V) := F.filter (NineRequired.Touched x v)

/-- **The low pairs**: pair contexts with some endpoint of contact degree one. -/
noncomputable def lowPairs (x : V → E) (v : V) (F : Finset (Finset V)) : Finset (Finset V) :=
  (pairs x v F).filter fun t => ∃ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 ∧ deg x v F a = 1

/-- **The table of the text**: `table b f` for `b` pair contexts of which `f` have a chosen endpoint of contact degree one. -/
def table : ℕ → ℕ → ℕ
  | 1, 1 => 20
  | 2, 1 => 19 | 2, 2 => 30
  | 3, 1 => 17 | 3, 2 => 29 | 3, 3 => 40
  | 4, 1 => 15 | 4, 2 => 27 | 4, 3 => 39
  | 5, 1 => 13 | 5, 2 => 26 | 5, 3 => 38
  | 6, 1 => 12 | 6, 2 => 27 | 6, 3 => 44
  | 7, 1 => 15 | 7, 2 => 33 | 7, 3 => 50
  | 8, 1 => 21 | 8, 2 => 38 | 8, 3 => 56
  | 9, 1 => 27 | 9, 2 => 44 | 9, 3 => 61
  | _, _ => 0

/-! ### Section 4: a system with all its bases

`G = orthGraph x` is the graph of ALL right angles, `TwoThreefold.bases G` all bases, `mul G v` the number `r(v)` of bases through `v`,
`load G v` the number `k(v)`; `CommonMate.Mate` / `CommonMate.Extra`: at a right angle and in a / in no common base; `CommonMate.Act G o u`:
`u` is another ray than `o` and not at a right angle to it.  `o` is the ray `x` of the text. -/

open TwoThreefold CommonMate

section
variable [Fintype V] (x : V → E) (o : V)

/-- The bases that miss `o`. -/
noncomputable def off : Finset (Finset V) := (bases (orthGraph x)).filter fun t => o ∉ t

/-- **`U`**: the pairs of bases that miss `o`, have no common ray and no active contact. -/
noncomputable def gaps : Finset (Finset (Finset V)) :=
  ((off x o).powersetCard 2).filter fun P => (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
    ¬∃ A ∈ P, ∃ B ∈ P, ∃ a b, NineRequired.Contact x o A B a b

/-- **`M`**: the incidences at active twofold rays `s` of extra pairs `u, s` with both ends active. -/
noncomputable def doubled : Finset (V × V) :=
  Finset.univ.filter fun p => Act (orthGraph x) o p.1 ∧ Act (orthGraph x) o p.2 ∧ Extra (orthGraph x) p.1 p.2 ∧ mul (orthGraph x) p.2 = 2

/-- `w`: the twofold rays. -/
noncomputable def twofold : Finset V := Finset.univ.filter fun v => mul (orthGraph x) v = 2

/-- `H`: the twofold mates of `o`. -/
noncomputable def twofoldMates : Finset V := Finset.univ.filter fun v => Mate (orthGraph x) o v ∧ mul (orthGraph x) v = 2

/-- The pairs of bases that miss `o` and have a common ray. -/
noncomputable def crossing : Finset (Finset (Finset V)) :=
  ((off x o).powersetCard 2).filter fun P => ¬∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B

/-- **The general form of `M`**, for rays in any number of bases: over the contacts `u, s` in both orders the sum of `c(u, s) - 1`, where
`c(u, s)` is the number of bases through `s` that miss `u`. -/
noncomputable def surplus : ℕ :=
  ∑ p ∈ Finset.univ.filter (fun p : V × V => Linked x o (off x o) p.1 p.2), (cost (orthGraph x) p.1 p.2 - 1)

end

end ActivePairs
