import EightMargin.Statement
import SevenApart.Random

/-!
# A wider margin from the equator on eight listed bases: definitions and statements (math-model 056bp36)

Definitions and statements only.  Theorems: `Main.lean`; controls: `Examples.lean`; axioms: `Ax.lean`.
From earlier libraries: `E` (Euclidean 3-space); `IsRays x`: the vectors `x a` are nonzero and on different lines; `IsBase x t`: `t` consists of three rays, pairwise at a right angle;
`NoRightAngle x c`: no two members of `c` are at a right angle; `cosSq v a`: the height `c(a) = |v·a|²` of the text (squared cosine, for vectors of any length);
`SevenApart.Margin m d`: every list of at most `m` bases has, for every pole, a set of rays without a right angle that has a ray in each base and whose rays all have height `> d`;
`SevenApart.Contact x A S T a b`: the bases `S`, `T` are disjoint, `a ∈ S`, `b ∈ T` are in `A` and at a right angle; `SevenApart.Uncolourable`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open SevenApart (Contact Margin Uncolourable)

namespace WiderMargin

variable {V : Type}

/-- **A selection above `δ`**: rays without a right angle, one or more in each base of the list, all of height `> δ`. -/
def Selects (x : V → E) (v : E) (F : Finset (Finset V)) (δ : ℝ) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ ∀ a ∈ c, δ < cosSq v (x a)

open Classical in
/-- **The number of low slots** at `δ`: a ray counts once for each base of the list that contains it. -/
noncomputable def lowSlots (x : V → E) (v : E) (F : Finset (Finset V)) (δ : ℝ) : ℕ := ∑ t ∈ F, (t.filter fun a => cosSq v (x a) ≤ δ).card

open Classical in
/-- **The contacts of the list between rays of `A`**: the unordered pairs of rays of `A` at a right angle that lie in two disjoint bases of the list.  A pair counts once, also with several witnesses.
With `A` = all rays the number of contacts is `E` of the text. -/
noncomputable def contacts (x : V → E) (A : Set V) (F : Finset (Finset V)) : Finset (Sym2 V) :=
  ((F.biUnion id).sym2).filter fun k => ∃ S ∈ F, ∃ T ∈ F, ∃ a b, k = s(a, b) ∧ Contact x A S T a b

/-- **A free base** `S`: one of its three slots is in no contact of `S` with a base of the list. -/
def Free (x : V → E) (F : Finset (Finset V)) (S : Finset V) : Prop := ∃ a ∈ S, ∀ T ∈ F, ∀ b, ¬Contact x Set.univ S T a b

/-! ### The two arrangements with 26 contacts (056bp29, section 3) -/

/-- The two pairs of bases without contact. -/
def Missing (i j : Fin 8) : Prop := (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) ∨ (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6)

instance (i j : Fin 8) : Decidable (Missing i j) := by unfold Missing; infer_instance

/-- Pattern A: the slot of base `i` that is in contact with base `j` (no meaning for `i = j` and for missing pairs, printed as `-` and `.` in the text, here 0). -/
def patternA : Fin 8 → Fin 8 → Fin 3 :=
  ![![0, 0, 0, 0, 1, 2, 1, 2],
    ![0, 0, 0, 1, 0, 0, 1, 2],
    ![0, 0, 0, 1, 1, 2, 1, 2],
    ![0, 1, 2, 0, 2, 2, 0, 2],
    ![0, 1, 0, 0, 0, 0, 1, 1],
    ![0, 1, 2, 1, 0, 0, 1, 2],
    ![0, 1, 1, 2, 2, 0, 0, 0],
    ![0, 1, 2, 1, 2, 2, 0, 0]]

/-- Pattern B. -/
def patternB : Fin 8 → Fin 8 → Fin 3 :=
  ![![0, 0, 0, 1, 0, 0, 2, 2],
    ![0, 0, 1, 2, 0, 1, 2, 2],
    ![0, 1, 0, 2, 1, 1, 0, 0],
    ![0, 0, 1, 0, 2, 1, 0, 2],
    ![0, 0, 1, 0, 0, 0, 1, 2],
    ![0, 1, 1, 2, 0, 0, 0, 0],
    ![0, 1, 1, 1, 2, 2, 0, 0],
    ![0, 0, 1, 1, 0, 2, 0, 0]]

/-- The bases `{e i 0, e i 1, e i 2}` have the contacts of the table `p`. -/
def HasPattern (x : V → E) (p : Fin 8 → Fin 8 → Fin 3) (e : Fin 8 → Fin 3 → V) : Prop :=
  ∀ i j, i ≠ j → ¬Missing i j → ⟪x (e i (p i j)), x (e j (p j i))⟫_ℝ = 0

/-! ### The two computer results that are hypotheses -/

open Classical in
/-- **Hypothesis 1** (056bp29, sections 1 to 3: `complete_seven.cpp`, `eight_replacements.cpp`, `eight_extreme.py`).  Eight different bases have at most 26 contacts.  With 26 contacts the bases are
disjoint, and for some numbering of the bases and of the rays in each base their contacts are those of pattern A or of pattern B. -/
def TwentySix : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)), IsRays x → (∀ t ∈ F, IsBase x t) → F.card = 8 →
  (contacts x Set.univ F).card ≤ 26 ∧ ((contacts x Set.univ F).card = 26 →
    ∃ e : Fin 8 → Fin 3 → V, (∀ i j a b, e i a = e j b → i = j ∧ a = b) ∧ F = Finset.univ.image (fun i => Finset.univ.image (e i)) ∧
      (HasPattern x patternA e ∨ HasPattern x patternB e))

open Classical in
/-- **Hypothesis 2** (056bp36, section 1: the searches of 056bp23 and 056bp32, `four_free_triangle.cpp`, `four_free.py`).  Eight different bases with exactly 25 contacts have at most three free bases. -/
def TwentyFive : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)), IsRays x → (∀ t ∈ F, IsBase x t) → F.card = 8 →
  (contacts x Set.univ F).card = 25 → (F.filter (Free x F)).card ≤ 3

/-! ### The statements -/

/-- **The row table** of the text: the denominator `D` for `b` low slots.  (From nine low slots on, some base has two of them.) -/
def rowD : ℕ → ℕ
  | 0 => 66 | 1 => 66 | 2 => 119 | 3 => 395 | 4 => 464 | 5 => 463 | 6 => 231 | 7 => 158 | 8 => 128 | _ => 66

/-- A second table, for which no contact hypothesis is needed. -/
def freeD : ℕ → ℕ
  | 0 => 66 | 1 => 66 | 2 => 1764 | 3 => 1764 | 4 => 1764 | 5 => 1764 | 6 => 454 | 7 => 222 | 8 => 160 | _ => 66

/-- **The row theorem** for a table `D`: eight different bases, `b` low slots at `δ`, `0 ≤ δ ≤ 1 / D b`: one may discard all low slots and still select. -/
def Rows (D : ℕ → ℕ) : Prop := ∀ (V : Type) (x : V → E) (v : E) (F : Finset (Finset V)) (δ : ℝ), IsRays x → v ≠ 0 → (∀ t ∈ F, IsBase x t) → F.card = 8 →
  0 ≤ δ → δ * D (lowSlots x v F δ) ≤ 1 → Selects x v F δ

/-- **056bp36, the margin**: at most eight bases leave the margin `1/464`. -/
def WideMargin : Prop := Margin 8 (1 / 464)

open Classical in
/-- **The cap of 2.66 degrees**: every closed cap of this radius (in both directions of the axis `v`) misses at least nine bases of an uncolourable list. -/
def WideCap : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)), IsRays x → (∀ t ∈ F, IsBase x t) → Uncolourable x F → ∀ v : E, v ≠ 0 →
  9 ≤ (F.filter fun t => ∀ a ∈ t, cosSq v (x a) < Real.cos (2.66 * (Real.pi / 180)) ^ 2).card

open Classical in
/-- **The angle of 5.32 degrees**: two rays missed together by at most eight bases of an uncolourable list; both angles between their lines are larger. -/
def WideAngle : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)), IsRays x → (∀ t ∈ F, IsBase x t) → Uncolourable x F → ∀ a b : V,
  (F.filter fun t => a ∉ t ∧ b ∉ t).card ≤ 8 →
    5.32 * (Real.pi / 180) < InnerProductGeometry.angle (x a) (x b) ∧ 5.32 * (Real.pi / 180) < Real.pi - InnerProductGeometry.angle (x a) (x b)

open Classical in
/-- **The example, for any number of bases**: two different rays that lie in `r` and `s` bases of an uncolourable list of at most `8 + r + s` bases.  The text has 12 bases, `r, s ≥ 2`. -/
def WideExample : Prop := ∀ (V : Type) (x : V → E) (F : Finset (Finset V)), IsRays x → (∀ t ∈ F, IsBase x t) → Uncolourable x F → ∀ a b : V, a ≠ b →
  F.card ≤ 8 + (F.filter fun t => a ∈ t).card + (F.filter fun t => b ∈ t).card →
    5.32 * (Real.pi / 180) < InnerProductGeometry.angle (x a) (x b) ∧ 5.32 * (Real.pi / 180) < Real.pi - InnerProductGeometry.angle (x a) (x b)

end WiderMargin
