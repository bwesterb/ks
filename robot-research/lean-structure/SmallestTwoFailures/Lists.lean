import SmallestTwoFailures.Statement
import OneCopy.Position

/-!
# The finite facts over `ℤ[√2]`, by the kernel

`UT s`: the 26 rays of `Y` and `R Y`.
-/

open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy

namespace SmallestTwoFailures

/-- The two copies. -/
def UT (s : Bool) : List Vec := YV ++ YT s
/-- The twelve possible new rays. -/
def CT (s : Bool) : List Vec := (List.finRange 4).flatMap fun i => (List.finRange 3).map (cand s i)

theorem good_all : ∀ s, ∀ v ∈ UT s ++ CT s, Good v := by decide +kernel
theorem apart_all : ∀ s, (UT s ++ CT s).Pairwise fun v w => cross v w ≠ zero3 := by decide +kernel
theorem body_mem : ∀ s i, body s i ∈ UT s := by decide +kernel
/-- All rays of the copies but the four bodies are in bases of the union, and these four are not. -/
theorem based : ∀ s, ∀ v ∈ UT s, InBase (UT s) v ∨ ∃ i, v = body s i := by decide +kernel
theorem unbased : ∀ s i, ¬InBase (UT s) (body s i) := by decide +kernel
/-- Three different neighbours in the union. -/
theorem three_nb : ∀ s, ∀ v ∈ UT s, 3 ≤ ((UT s).filter fun w => dot v w = zeroN).length := by decide +kernel
/-- The common normal of a body and any of its neighbours is one of the three candidates. -/
theorem normals_body : ∀ s i, ∀ w ∈ UT s, dot (body s i) w = zeroN → ∃ j, dot (cand s i j) (body s i) = zeroN ∧ dot (cand s i j) w = zeroN := by decide +kernel
/-- The two neighbours of a candidate in the union. -/
theorem cand_nb : ∀ s i j, ∃ w ∈ UT s, dot (body s i) w = zeroN ∧ dot (cand s i j) w = zeroN ∧ dot (cand s i j) (body s i) = zeroN ∧ w ≠ body s i ∧ ∀ u ∈ UT s, dot (cand s i j) u = zeroN → u = w ∨ u = body s i := by decide +kernel
theorem cand_cand : ∀ s i j k l, dot (cand s i j) (cand s k l) ≠ zeroN := by decide +kernel
/-- A common normal of two orthogonal rays of the union is at a right angle to no candidate. -/
theorem closure_cand : ∀ s, ∀ a ∈ UT s, ∀ b ∈ UT s, dot a b = zeroN → Good (cross a b) ∧ (InList (UT s) (cross a b) ∨ ∀ i j, dot (cross a b) (cand s i j) ≠ zeroN) := by decide +kernel

/-- **A pair `x`, `y` at the body `i` where `x` touches the candidate `l` at another body `k`**: no other candidate is touched, and `y` has no further neighbour in the copies. -/
theorem pair_new : ∀ s i k l, k ≠ i → let x := cross (body s i) (cand s k l); let y := cross (body s i) x
    Good x ∧ Good y ∧ (InList (UT s) x ∨ InList (UT s) y ∨ (∀ k' l', k' ≠ i → dot y (cand s k' l') ≠ zeroN ∧ (dot x (cand s k' l') = zeroN → k' = k ∧ l' = l)) ∧ ∀ u ∈ UT s, dot y u = zeroN → u = body s i) := by decide +kernel

theorem cand_deg : ∀ s i j, ((UT s).filter fun w => dot (cand s i j) w = zeroN).length = 2 := by decide +kernel
theorem cand_new : ∀ s i j, ∀ v ∈ UT s, cross v (cand s i j) ≠ zero3 := by decide +kernel
theorem cand_apart : ∀ s i j k l, (i, j) ≠ (k, l) → cross (cand s i j) (cand s k l) ≠ zero3 := by decide +kernel
theorem good_cand : ∀ s i j, Good (cand s i j) := by decide +kernel
theorem turned_good : ∀ s, ∀ v ∈ YV, Good (turned s v) := by decide +kernel
theorem body_apart : ∀ s i j, i ≠ j → cross (body s i) (body s j) ≠ zero3 := by decide +kernel

/-! ### For section 3 -/

/-- `3 (v·w)² - |v|² |w|²`. -/
def tilt (v w : Vec) : OneCopy.Num := let d := (dot v w).mul (dot v w); ((d.add d).add d).sub ((dot v v).mul (dot w w))
/-- The three axes. -/
def ax : Fin 3 → Vec := ![whole (1, 0, 0), whole (0, 1, 0), whole (0, 0, 1)]
def times (n : OneCopy.Num) (w : Vec) : Vec := (n.mul w.1, n.mul w.2.1, n.mul w.2.2)
def plus (v w : Vec) : Vec := (v.1.add w.1, v.2.1.add w.2.1, v.2.2.add w.2.2)
def sgn (b : Bool) : OneCopy.Num := if b then ⟨1, 0⟩ else ⟨-1, 0⟩
/-- The map that takes the axis `i` to `±` the axis `a i`. -/
def mono (a : Fin 3 → Fin 3) (e : Fin 3 → Bool) (v : Vec) : Vec := plus (plus (times (v.1.mul (sgn (e 0))) (ax (a 0))) (times (v.2.1.mul (sgn (e 1))) (ax (a 1)))) (times (v.2.2.mul (sgn (e 2))) (ax (a 2)))

/-- `p`, `q`, `r` are among the three axes `f i`. -/
def Axes (f : Fin 3 → Vec) (p q r : Vec) : Prop := (∃ i, p = f i) ∧ (∃ i, q = f i) ∧ ∃ i, r = f i
instance (f : Fin 3 → Vec) (p q r : Vec) : Decidable (Axes f p q r) := by unfold Axes; infer_instance
/-- `w` has equal angles with `p`, `q`, `r`. -/
def Even (p q r w : Vec) : Prop := tilt p w = zeroN ∧ tilt q w = zeroN ∧ tilt r w = zeroN
instance (p q r w : Vec) : Decidable (Even p q r w) := by unfold Even; infer_instance
/-- The bases with a ray at equal angles are the two coordinate frames. -/
theorem frame : ∀ s, ∀ p ∈ UT s, ∀ q ∈ UT s, dot p q = zeroN → ∀ r ∈ UT s, dot p r = zeroN → dot q r = zeroN → ∀ w ∈ UT s, Even p q r w → Axes ax p q r ∨ Axes (fun i => turned s (ax i)) p q r := by decide +kernel
theorem ax_mem : ∀ s i, ax i ∈ UT s := by decide +kernel
theorem ax_tilt : ∀ i, tilt (ax i) (whole (1, 1, 1)) = zeroN := by decide +kernel
theorem diag_mem : ∀ s, whole (1, 1, 1) ∈ UT s := by decide +kernel
theorem ax_orth : ∀ i j, i ≠ j → dot (ax i) (ax j) = zeroN := by decide +kernel
theorem ax_self : ∀ i, dot (ax i) (ax i) ≠ zeroN := by decide +kernel
set_option maxRecDepth 100000 in
theorem rigid : ∀ s s' (a : Fin 3 → Fin 3), a 0 ≠ a 1 → a 0 ≠ a 2 → a 1 ≠ a 2 → ∀ e : Fin 3 → Bool, (∀ v ∈ UT s, InList (UT s') (mono a e v)) → s = s' ∧ (∀ i, a i = i) ∧ e 1 = e 0 ∧ e 2 = e 0 := by decide +kernel
theorem turned_UT : ∀ s, ∀ v ∈ UT s, Good (turned s v) ∧ InList (UT s) (turned s v) := by decide +kernel
theorem turned_twice : ∀ s i, Good (turned s (turned s (ax i))) ∧ cross (turned s (turned s (ax i))) (ax i) = zero3 := by decide +kernel
theorem turned_cand : ∀ s i j, Good (turned s (cand s i j)) ∧ cross (turned s (cand s i j)) (cand s (i + 2) j) = zero3 := by decide +kernel

/-! ### For the control with 31 rays -/

/-- The pair at the first body touches the new ray of the second one. -/
def many31 : List Vec := let x := cross (body true 0) (cand true 1 0); UT true ++ [x, cross (body true 0) x, cand true 1 0, cand true 2 0, cand true 3 0]
theorem many_three : (many31.filter fun v => (many31.filter fun w => dot v w = zeroN).length = 2).length = 3 := by decide +kernel
theorem many_good : ∀ v ∈ many31, Good v := by decide +kernel
theorem many_apart : many31.Pairwise fun v w => cross v w ≠ zero3 := by decide +kernel
theorem many_covered : ∀ v ∈ many31, InBase many31 v := by decide +kernel

end SmallestTwoFailures
