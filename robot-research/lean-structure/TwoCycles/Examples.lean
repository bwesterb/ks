import TwoCycles.General
import TwoCycles.Pole
import TwoRings.Examples

/-!
# Controls
-/

open SimpleGraph FrameRings
open TriangleRules (E orthGraph IsKS)

namespace TwoCycles.Examples

/-- **The hypotheses can be met**: a finite Kochen-Specker system (at most 31 rays), a generic pole, axes in its order; so its graph is uncolourable, finite
and has a cyclic orientation with fitting slots. -/
theorem exists_system : ∃ (V : Type) (_ : Fintype V) (x : V → E) (hx : IsKS x) (p : E) (hp : IsPole x p) (L : Axes x),
    Fintype.card V ≤ 31 ∧ ¬Colourable (orthGraph x) ∧ Fits (poleOrientation hx.isRays hp) L.toSlots := by
  obtain ⟨V, i, x, hx, -, hc, -⟩ := TwoRings.Examples.exists_system
  obtain ⟨p, hp, L, hL⟩ := exists_pole_axes hx.isRays
  exact ⟨V, i, x, hx, p, hp, L, hc, (isKS_iff_not_colourable hx.isRays).1 hx, hL⟩

/-! ### The lemma is sharp -/

/-- A loop with nonzero gain is an unbalanced cycle. -/
theorem loop_cycle {V E K : Type*} [AddCommGroup K] (s : E → V) {g : E → K} (e : E) (h : g e ≠ 0) : IsUnbalancedCycle s s g [(s e, e)] :=
  ⟨by simp, by simp, s e, _, .forward e (.nil _), by simpa using h⟩

/-- **With two edge-disjoint unbalanced cycles the lemma is false.**  One point, two loops with gain 1 that forbid the values 0 and 1, and the additional
prohibition of the value 2: nothing is left.  There are only two edges, so no three disjoint cycles. -/
theorem two_loops : ∃ (g a b : Fin 2 → ZMod 3), (∀ e, b e - a e ≠ g e) ∧
    (∃ l l', IsUnbalancedCycle (fun _ : Fin 2 => ()) (fun _ => ()) g l ∧ IsUnbalancedCycle (fun _ : Fin 2 => ()) (fun _ => ()) g l' ∧
      ∀ e ∈ l.map Prod.snd, e ∉ l'.map Prod.snd) ∧
    ¬∃ h : Unit → ZMod 3, (∀ e, ¬(h () = a e ∧ h () = b e)) ∧ ¬(h () = 2 ∧ h () = 2) := by
  refine ⟨fun _ => 1, ![0, 1], ![0, 1], by decide, ⟨_, _, loop_cycle _ 0 (by decide), loop_cycle _ 1 (by decide), by simp⟩, ?_⟩
  rintro ⟨h, h1, h2⟩
  have k0 := h1 0
  have k1 := h1 1
  revert k0 k1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, and_self]
  generalize h () = c
  revert c; decide

/-- **The forbidden pair must violate the equation**: three loops with gain 0 (no unbalanced cycle at all) can forbid all three values. -/
theorem needs_violation : ∃ (g a b : Fin 3 → ZMod 3), (∀ l, ¬IsUnbalancedCycle (fun _ : Fin 3 => ()) (fun _ => ()) g l) ∧
    ¬∃ h : Unit → ZMod 3, ∀ e, ¬(h () = a e ∧ h () = b e) := by
  refine ⟨0, ![0, 1, 2], ![0, 1, 2], fun l hl => ?_, fun ⟨h, h1⟩ => ?_⟩
  · exact not_balanced_iff.2 ⟨l, hl, fun e _ => Set.mem_univ e⟩ ⟨0, by rw [sat_eqs]; simp⟩
  · have k0 := h1 0
    have k1 := h1 1
    have k2 := h1 2
    revert k0 k1 k2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, and_self]
    generalize h () = c
    revert c; decide

/-! ### Two values: `q - 1 = 1` cycle is all one gets -/

def s7 : Fin 7 → Fin 5 := ![3, 4, 4, 2, 1, 2, 1]
def t7 : Fin 7 → Fin 5 := ![0, 2, 3, 0, 0, 1, 4]
def g7 : Fin 7 → ZMod 2 := ![1, 1, 1, 0, 0, 1, 1]
def a7 : Fin 7 → ZMod 2 := ![0, 1, 1, 0, 1, 1, 0]
def b7 : Fin 7 → ZMod 2 := ![0, 1, 1, 1, 0, 1, 0]

/-- **For two values the lemma cannot give two disjoint cycles**: five points, seven edges, every forbidden pair violates its equation, no choice is
possible, and there are no two edge-disjoint unbalanced cycles.  (So `m < q` cannot be replaced by `m ≤ q` in `q_choice` for `q = 2`.) -/
theorem two_values : (∀ e, b7 e - a7 e ≠ g7 e) ∧ (¬∃ h : Fin 5 → ZMod 2, ∀ e, ¬(h (s7 e) = a7 e ∧ h (t7 e) = b7 e)) ∧
    ¬∃ l l', IsUnbalancedCycle s7 t7 g7 l ∧ IsUnbalancedCycle s7 t7 g7 l' ∧ ∀ e ∈ l.map Prod.snd, e ∉ l'.map Prod.snd := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨l, l', h1, h2, h3⟩
  have key : ∀ S : Finset (Fin 7), (∃ h : Fin 5 → ZMod 2, ∀ e ∈ S, h (t7 e) - h (s7 e) = g7 e) ∨ ∃ h : Fin 5 → ZMod 2, ∀ e ∉ S, h (t7 e) - h (s7 e) = g7 e := by
    decide +kernel
  rcases key (l.map Prod.snd).toFinset with ⟨h, hh⟩ | ⟨h, hh⟩
  · exact not_balanced_iff.2 ⟨l, h1, fun e he => (List.mem_toFinset.2 he : e ∈ ((l.map Prod.snd).toFinset : Set (Fin 7)))⟩ ⟨h, sat_eqs.2 fun e he => hh e he⟩
  · exact not_balanced_iff.2 ⟨l', h2, fun e he => (fun h' => h3 e (List.mem_toFinset.1 h') he : e ∈ {e | e ∉ (l.map Prod.snd).toFinset})⟩
      ⟨h, sat_eqs.2 fun e he => hh e he⟩

/-! ### Colourable graphs -/

/-- One base, directed 0 → 1 → 2 → 0. -/
def oneBase : Orientation (⊤ : SimpleGraph (Fin 3)) where
  arrow v w := if w = v + 1 then 1 else -1
  one := by decide
  anti := by decide
  cyclic := by decide

/-- **A colourable graph need not have an unbalanced cycle**: a single base has none. -/
theorem one_base : Colourable (⊤ : SimpleGraph (Fin 3)) ∧ ∀ (a : Fin 3) (c : (⊤ : SimpleGraph (Fin 3)).Walk a a), gain oneBase.arrow c = 0 := by
  refine ⟨⟨{0}, by simp, fun t ht => ⟨0, ?_, rfl⟩⟩, fun a c => ?_⟩
  · have : t = Finset.univ := by rw [← Finset.card_eq_iff_eq_univ, ht.card_eq]; rfl
    rw [this]; exact Finset.mem_univ _
  · have key : ∀ u v : Fin 3, u ≠ v → (id v : ZMod 3) - (id u : ZMod 3) = oneBase.arrow u v := by decide
    exact (gain_sat (K := ZMod 3) (h := id) (γ := oneBase.arrow) c fun u v huv => key u v (c.adj_of_mem_edges huv)).symm.trans (sub_self _)

/-- Two squares without a common point. -/
def squares : SimpleGraph (Fin 2 × Fin 4) where
  Adj v w := v.1 = w.1 ∧ (w.2 = v.2 + 1 ∨ v.2 = w.2 + 1)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel squares.Adj := fun v w => by unfold squares; infer_instance

/-- Both squares directed around. -/
def around4 : Orientation squares where
  arrow v w := if w.2 = v.2 + 1 then 1 else -1
  one := by decide
  anti := by decide +kernel
  cyclic := by decide +kernel

/-- Once around the square `i`. -/
def square (i : Fin 2) : squares.Walk (i, 0) (i, 0) :=
  .cons (v := (i, 1)) ⟨rfl, .inl rfl⟩ (.cons (v := (i, 2)) ⟨rfl, .inl rfl⟩ (.cons (v := (i, 3)) ⟨rfl, .inl rfl⟩ (.cons (v := (i, 0)) ⟨rfl, .inl rfl⟩ .nil)))

/-- **Two disjoint unbalanced cycles do not make a graph uncolourable**: the theorem is a necessary condition only. -/
theorem two_squares : Colourable squares ∧ (∀ i, (square i).IsCycle ∧ gain around4.arrow (square i) ≠ 0) ∧ ∀ e ∈ (square 0).edges, e ∉ (square 1).edges := by
  refine ⟨⟨∅, by simp, fun t ht => ?_⟩, fun i => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨a, b, c, h1, h2, h3, -⟩ := is3Clique_iff.1 ht
    exfalso
    have : ∀ a b c, squares.Adj a b → squares.Adj a c → squares.Adj b c → False := by decide +kernel
    exact this a b c h1 h2 h3
  · rw [Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, (by decide : 3 ≤ 4)⟩
    rw [Walk.isPath_def]
    revert i; decide +kernel
  · revert i; decide +kernel
  · decide +kernel

end TwoCycles.Examples
