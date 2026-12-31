import IntegralTurns.Algebra
import IntegralTurns.Euler

/-!
# Any field with any valuation ring

A `System K V Φ`: orthogonal 3 x 3 matrices (the rows are the three axes of a frame, unit vectors for the standard dot product of `K³`), and rays
that are, up to sign, the same axis in all their frames; two different frames have at most one ray in common.  `K` is any field, of any
characteristic, and `O` any valuation ring of `K`.  Nothing is asked about colourings.  Real rays are the special case of `Space.lean`.
-/

open Matrix

namespace IntegralTurns

/-- Frames and rays over the field `K`. -/
structure System (K : Type*) [Field K] (V Φ : Type) where
  /-- the ray is in the frame -/
  mem : V → Φ → Prop
  /-- the axes of the frame, as rows -/
  axes : Φ → Matrix (Fin 3) (Fin 3) K
  /-- the row of the ray in the frame -/
  slot : Φ → V → Fin 3
  orth : ∀ F, axes F * (axes F)ᵀ = 1
  inj : ∀ F v w, mem v F → mem w F → slot F v = slot F w → v = w
  same : ∀ F G v, mem v F → mem v G → axes F (slot F v) = axes G (slot G v) ∨ axes F (slot F v) = -axes G (slot G v)
  once : ∀ F G, F ≠ G → ∀ v w, mem v F → mem v G → mem w F → mem w G → v = w

variable {K : Type*} [Field K] {V Φ : Type} (Y : System K V Φ) (O : ValuationSubring K)

/-- The transition matrix: the cosines between the axes of `F` and those of `G`. -/
def System.trans (F G : Φ) : Matrix (Fin 3) (Fin 3) K := Y.axes F * (Y.axes G)ᵀ

/-- All cosines between the axes of `F` and those of `G` are in `O`. -/
def System.Rel (F G : Φ) : Prop := Int O (Y.trans F G)

/-- The turn at `v` from `F` to `G` is integral. -/
def System.Turn (v : V) (F G : Φ) : Prop := Y.mem v F ∧ Y.mem v G ∧ Y.Rel O F G

variable {Y O}

theorem System.orth' (F : Φ) : (Y.axes F)ᵀ * Y.axes F = 1 := mul_eq_one_comm.1 (Y.orth F)

theorem System.trans_mul (F G H : Φ) : Y.trans F G * Y.trans G H = Y.trans F H := by
  unfold System.trans
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Y.axes G)ᵀ, Y.orth', Matrix.one_mul]

theorem System.trans_orth (F G : Φ) : Y.trans F G * (Y.trans F G)ᵀ = 1 := by
  unfold System.trans
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (Y.axes G)ᵀ, Y.orth', Matrix.one_mul, Y.orth]

theorem System.pivot {v : V} {F G : Φ} (h : Y.mem v F) (h' : Y.mem v G) : IsPivot (Y.trans F G) (Y.slot F v) (Y.slot G v) := by
  have hF := Y.orth F
  have hG := Y.orth G
  have e : ∀ i j, Y.trans F G i j = Y.axes F i ⬝ᵥ Y.axes G j := fun i j => rfl
  have f : ∀ i j, Y.axes F i ⬝ᵥ Y.axes F j = (1 : Matrix (Fin 3) (Fin 3) K) i j := fun i j => by rw [← hF]; rfl
  have g : ∀ i j, Y.axes G i ⬝ᵥ Y.axes G j = (1 : Matrix (Fin 3) (Fin 3) K) i j := fun i j => by rw [← hG]; rfl
  have s := Y.same F G v h h'
  refine ⟨?_, fun j hj => ?_, fun i hi => ?_⟩
  · rw [e]
    rcases s with s | s <;> rw [s]
    · rw [g, one_apply_eq]; exact Or.inl rfl
    · rw [neg_dotProduct, g, one_apply_eq]; exact Or.inr rfl
  · rw [e]
    rcases s with s | s <;> rw [s]
    · rw [g, one_apply_ne hj.symm]
    · rw [neg_dotProduct, g, one_apply_ne hj.symm, neg_zero]
  · have s' : Y.axes G (Y.slot G v) = Y.axes F (Y.slot F v) ∨ Y.axes G (Y.slot G v) = -Y.axes F (Y.slot F v) := by
      rcases s with s | s
      exacts [Or.inl s.symm, Or.inr (by rw [s, neg_neg])]
    rw [e]
    rcases s' with s | s <;> rw [s]
    · rw [f, one_apply_ne hi]
    · rw [dotProduct_neg, f, one_apply_ne hi, neg_zero]

theorem System.rel_equiv : Equivalence (Y.Rel O) where
  refl F i j := by
    unfold System.trans
    rw [Y.orth, one_apply]; split_ifs
    exacts [O.one_mem, O.zero_mem]
  symm {F G} h i j := by
    have : Y.trans G F i j = Y.trans F G j i := by
      unfold System.trans; simp only [mul_apply, transpose_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [this]; exact h j i
  trans {F G H} h k i j := by
    rw [← Y.trans_mul F G H, mul_apply]
    exact sum_mem fun l _ => O.mul_mem _ _ (h i l) (k l j)

/-- In a chain some row of the transition matrix is large outside the slot of the last pivot. -/
theorem System.chain_big {p q : V} {F G : Φ} (c : Chain Y.mem (Y.Rel O) p q F G) :
    Y.mem q G ∧ ∃ i g, 1 < g ∧ Big O (Y.trans F G i) (Y.slot G q) g := by
  induction c with
  | @one F G a b d =>
    obtain ⟨h, h1, hh⟩ := height (Y.trans_orth F G) (Y.pivot a b) d
    obtain ⟨i, hi⟩ := exists_ne (Y.slot F p)
    exact ⟨b, i, h, h1, Big.start (Y.pivot a b) h1 hh hi⟩
  | @snoc q v F G H _ a b d e ih =>
    obtain ⟨m, i, g, g1, hg⟩ := ih
    obtain ⟨h, h1, hh⟩ := height (Y.trans_orth G H) (Y.pivot b d) e
    refine ⟨d, i, g * h, one_lt_mul_of_lt_of_le' g1 h1.le, ?_⟩
    rw [← Y.trans_mul F G H, row_mul]
    exact hg.step (fun k => a (Y.inj G v q b m k.symm)) (Y.pivot b d) h1 hh

variable (Y O)

/-- **Section 1**: what the algebra gives to the combinatorics. -/
theorem System.rigid : Rigid Y.mem (Y.Rel O) where
  equiv := Y.rel_equiv
  closed p q F G c h := by
    obtain ⟨-, i, g, g1, hg⟩ := Y.chain_big c
    obtain ⟨j, hj⟩ := hg.not_mem g1
    exact hj (h i j)
  once := Y.once

theorem System.agrees : Agrees Y.mem (Y.Rel O) (Y.Turn O) := fun _ _ _ h h' => ⟨fun k => k.2.2, fun k => ⟨h, h', k⟩⟩

/-- **Every ring with at least four turns has two integral turns that do not follow each other**, over any field. -/
theorem System.two_turns {m : ℕ} {F : ZMod m → Φ} {v : ZMod m → V} (h : IsRing Y.mem m F v) (h4 : 4 ≤ m) :
    ∃ j k, Separated j k ∧ Y.Turn O (v j) (F j) (F (j + 1)) ∧ Y.Turn O (v k) (F k) (F (k + 1)) := by
  obtain ⟨j, k, a, b, c⟩ := (Y.rigid O).two_turns h h4
  exact ⟨j, k, a, ⟨h.left j, h.right j, b⟩, ⟨h.left k, h.right k, c⟩⟩

/-- **The forest, Euler's formula and inequality (2)**, over any field. -/
theorem System.forest [Fintype V] [Fintype Φ] {K' : V → Φ → Prop} (hK : Selection Y.mem (Y.Turn O) K') :
    (keptGraph K').IsAcyclic ∧
    ∑ v, (framesAt Y.mem v).card + trees K' = Fintype.card V + Fintype.card Φ + ∑ v, delta Y.mem (Y.Turn O) v ∧
    ∀ B, (by classical exact 1 + ∑ v with Y.mem v B, delta Y.mem (Y.Turn O) v ≤ trees K') := by
  have ha := (hK.thin (Y.agrees O)).acyclic (Y.rigid O)
  refine ⟨ha, ?_, fun B => frame_bound (Y.rigid O) (Y.agrees O) hK B⟩
  have h1 := euler ha
  have h2 : ∑ v, delta Y.mem (Y.Turn O) v + ∑ v, (framesAt K' v).card = ∑ v, (framesAt Y.mem v).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => (delta_eq (Y.rel_equiv) (Y.agrees O) hK v).2
  omega

/-- **Each class of frames (integral transition matrix, common ray or not) has at most one frame in each tree**, for every choice of the kept
incidences. -/
theorem System.same_tree {K' : V → Φ → Prop} (hK : Selection Y.mem (Y.Turn O) K') {F G : Φ}
    (h : (keptGraph K').Reachable (.inr F) (.inr G)) (hs : Y.Rel O F G) : F = G := (hK.thin (Y.agrees O)).same_tree (Y.rigid O) h hs

theorem System.exists_selection : ∃ K', Selection Y.mem (Y.Turn O) K' := IntegralTurns.exists_selection Y.rel_equiv (Y.agrees O)

end IntegralTurns
