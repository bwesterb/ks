import SevenApart.Examples
import HeightSupports.Records
import HeightSupports.Intervals
import HeightSupports.Moving

/-!
# Controls for 056bc

* `upper_sharp`: two bases, `i(v) = 2`, and `c(v) = 1/9 = B(2)`: the upper bound of (1) with equality.
* `lower_sharp`: three bases, `j(u) = 3`, `c(u) = 8/9`: (1) gives 4/5, the improvement `one_less` gives `1 - B(2) = 8/9`, with equality.
* `active_needed`: if one active ray is treated as if it could not be selected, both bounds of (1) become false.
* `inactive_zero`: for an inactive ray `i(v) = 0`, so `i(v) ≥ 2` needs that `v` is active.  (The interval (1) itself does not.)
* `omit_needs_member`: the second record decides omission only for rays of the subfamily.
* `five_ring`: a run of `visit`.  `four_joined`: a run of the interval test.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace HeightSupports

/-! ### Nine rays, three bases, and the direction `(1, 1, 1)` -/

/-- first coordinates -/
def f : Fin 9 → ℤ := ![1, 0, 0, 1, 1, 1, 0, 1, 1]
/-- second coordinates -/
def g : Fin 9 → ℤ := ![1, 1, 1, 0, 0, 0, 1, 1, -1]
/-- third coordinates -/
def h : Fin 9 → ℤ := ![-1, -1, 1, 0, -1, 1, 0, 2, 0]

/-- The rays `(1,1,-1)`; `(0,1,-1)`, `(0,1,1)`, `(1,0,0)`; `(1,0,-1)`, `(1,0,1)`, `(0,1,0)`; `(1,1,2)`, `(1,-1,0)`. -/
noncomputable def ray (i : Fin 9) : E := SevenApart.vec (f i) (g i) (h i)

/-- The direction `X = (1, 1, 1)`. -/
noncomputable def pole : E := SevenApart.vec 1 1 1

/-- Three bases. -/
def three : Finset (Finset (Fin 9)) := {{1, 2, 3}, {4, 5, 6}, {0, 7, 8}}

/-- The rays not perpendicular to `X`. -/
def act : Set (Fin 9) := {a | ⟪pole, ray a⟫_ℝ ≠ 0}

theorem ray_inner (i j : Fin 9) : ⟪ray i, ray j⟫_ℝ = 0 ↔ f i * f j + g i * g j + h i * h j = 0 := by
  unfold ray; rw [SevenApart.vec_inner]; exact_mod_cast Iff.rfl

theorem pole_inner (i : Fin 9) : ⟪pole, ray i⟫_ℝ = 0 ↔ f i + g i + h i = 0 := by
  unfold ray pole; rw [SevenApart.vec_inner, one_mul, one_mul, one_mul]; exact_mod_cast Iff.rfl

theorem adj (i j : Fin 9) : (orthGraph ray).Adj i j ↔ i ≠ j ∧ f i * f j + g i * g j + h i * h j = 0 := and_congr_right fun _ => ray_inner i j

theorem rays : IsRays ray := SevenApart.vec_rays (by decide) (by decide)

theorem pole_ne : pole ≠ 0 := fun e => by
  have := SevenApart.vec_inner 1 1 1 1 1 1
  unfold pole at e
  rw [e, inner_zero_left] at this; norm_num at this

theorem three_bases : ∀ t ∈ three, IsBase ray t := by
  intro t ht
  simp only [three, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact SimpleGraph.is3Clique_iff.2 ⟨1, 2, 3, (adj _ _).2 (by decide), (adj _ _).2 (by decide), (adj _ _).2 (by decide), rfl⟩
  · exact SimpleGraph.is3Clique_iff.2 ⟨4, 5, 6, (adj _ _).2 (by decide), (adj _ _).2 (by decide), (adj _ _).2 (by decide), rfl⟩
  · exact SimpleGraph.is3Clique_iff.2 ⟨0, 7, 8, (adj _ _).2 (by decide), (adj _ _).2 (by decide), (adj _ _).2 (by decide), rfl⟩

theorem realises : Realises (orthGraph ray) act three ray pole := ⟨rays, pole_ne, three_bases, fun _ _ hab => hab.2, fun _ ha => ha⟩

theorem full : Full (orthGraph ray) three := fun t ht _ ha _ hb hab => (three_bases t ht).isClique ha hb hab

theorem c_zero : cosSq pole (ray 0) = 1 / 9 := by
  unfold pole ray; rw [SevenApart.vec_cosSq]; norm_num [f, g, h]

theorem c_seven : cosSq pole (ray 7) = 8 / 9 := by
  unfold pole ray; rw [SevenApart.vec_cosSq]; norm_num [f, g, h, Matrix.cons_val]

theorem not_act {a : Fin 9} (e : f a + g a + h a = 0) : a ∉ act := fun h => h ((pole_inner a).2 e)

theorem is_act {a : Fin 9} (e : f a + g a + h a ≠ 0) : a ∈ act := fun h => e ((pole_inner a).1 h)

/-- The first two bases exclude ray 0. -/
theorem no_zero : ¬CanSelect (orthGraph ray) act {{1, 2, 3}, {4, 5, 6}} 0 := by
  rintro ⟨c, ⟨c1, c2⟩, c3, c4⟩
  obtain ⟨a, a1, a2⟩ := c3 {1, 2, 3} (by simp)
  obtain ⟨b, b1, b2⟩ := c3 {4, 5, 6} (by simp)
  have ha : a = 3 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at a1
    rcases a1 with rfl | rfl | rfl
    · exact absurd (c1 a2) (not_act (by decide))
    · exact absurd ((adj _ _).2 (by decide)) (c2 _ c4 _ a2)
    · rfl
  have hb : b = 6 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at b1
    rcases b1 with rfl | rfl | rfl
    · exact absurd (c1 b2) (not_act (by decide))
    · exact absurd ((adj _ _).2 (by decide)) (c2 _ c4 _ b2)
    · rfl
  subst ha; subst hb
  exact c2 _ a2 _ b2 ((adj _ _).2 (by decide))

/-- The three bases require ray 7. -/
theorem need_seven : ¬CanOmit (orthGraph ray) act three 7 := by
  rintro ⟨c, c1, c3, c4⟩
  obtain ⟨a, a1, a2⟩ := c3 {0, 7, 8} (by simp [three])
  simp only [Finset.mem_insert, Finset.mem_singleton] at a1
  rcases a1 with rfl | rfl | rfl
  · exact no_zero ⟨c, c1, fun t ht => c3 t (by simp only [three, Finset.mem_insert, Finset.mem_singleton] at ht ⊢; tauto), a2⟩
  · exact c4 a2
  · exact not_act (by decide) (c1.1 a2)

/-- **The upper bound of (1) is reached**: `i(v) = 2` and `c(v) = 1/9 = B(2)`. -/
theorem upper_sharp : forbidSize (orthGraph ray) act three 0 = 2 ∧ cosSq pole (ray 0) = B 2 := by
  refine ⟨le_antisymm ?_ (two_le_forbidSize realises (is_act (by decide))), ?_⟩
  · exact forbidSize_le (by decide) no_zero
  · rw [c_zero, show B 2 = NineCuts.bud 2 from B_nat (k := 2) (by norm_num)]; rfl

/-- **The lower bound**: `j(u) = 3`, `c(u) = 8/9`.  (1) gives `1 - B(3) = 4/5`; the improvement gives `1 - B(2) = 8/9`, which is reached. -/
theorem lower_sharp : forceSize (orthGraph ray) act three 7 = 3 ∧ cosSq pole (ray 7) = 8 / 9 ∧ 1 - B 3 = 4 / 5 ∧ 1 - B 2 = 8 / 9 := by
  refine ⟨le_antisymm (forceSize_le le_rfl need_seven) (three_le_forceSize realises full (by rw [c_seven]; norm_num)), c_seven, ?_, ?_⟩
  · rw [show B 3 = NineCuts.bud 3 from B_nat (k := 3) (by norm_num)]; norm_num [NineCuts.bud]
  · rw [show B 2 = NineCuts.bud 2 from B_nat (k := 2) (by norm_num)]; norm_num [NineCuts.bud]

/-- **Active rays must be allowed.**  Forbid ray 0, which is active (`c = 1/9`).  Everything else is as in `Realises`, but both bounds of (1) fail:
the upper one for ray 0 (`i = 0` would give `c ≤ 0`), the lower one for ray 7 (`j = 1` would give `c ≥ 1`, but `c = 8/9`). -/
theorem active_needed : ⟪pole, ray 0⟫_ℝ ≠ 0 ∧ ¬cosSq pole (ray 0) ≤ B (forbidSize (orthGraph ray) (act \ {0}) three 0) ∧
    ¬1 - B (forceSize (orthGraph ray) (act \ {0}) three 7) ≤ cosSq pole (ray 7) := by
  have b0 : B 0 = 0 := B_nat (k := 0) (by norm_num)
  have b1 : B 1 = 0 := B_nat (k := 1) (by norm_num)
  refine ⟨is_act (by decide), ?_, ?_⟩
  · have e : forbidSize (orthGraph ray) (act \ {0}) three 0 = 0 :=
      le_antisymm (forbidSize_le (Finset.empty_subset _) fun ⟨c, c1, _, c3⟩ => (c1.1 c3).2 rfl) (zero_le)
    rw [e, b0, c_zero]; norm_num
  · have e : forceSize (orthGraph ray) (act \ {0}) three 7 = 1 := by
      refine le_antisymm (forceSize_le (G := {{0, 7, 8}}) (by decide) ?_) one_le_forceSize
      rintro ⟨c, c1, c3, c4⟩
      obtain ⟨a, a1, a2⟩ := c3 {0, 7, 8} (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at a1
      rcases a1 with rfl | rfl | rfl
      · exact (c1.1 a2).2 rfl
      · exact c4 a2
      · exact not_act (by decide) (c1.1 a2).1
    rw [e, b1, c_seven]; norm_num

/-- **An inactive ray has `i(v) = 0`**, here ray 8. -/
theorem inactive_zero : ⟪pole, ray 8⟫_ℝ = 0 ∧ forbidSize (orthGraph ray) act three 8 = 0 :=
  ⟨(pole_inner 8).2 (by decide), le_antisymm (forbidSize_le (Finset.empty_subset _) fun ⟨_, c1, _, c3⟩ => not_act (by decide) (c1.1 c3)) (zero_le)⟩

/-! ### The records -/

/-- **The second record is wrong for rays outside the subfamily**: one active ray, no triple.  It can be omitted, but every maximal set contains it. -/
theorem omit_needs_member : CanOmit (⊥ : SimpleGraph (Fin 1)) (({0} : Finset (Fin 1)) : Set (Fin 1)) ∅ 0 ∧
    ∀ S, Maximal (IndepF (⊥ : SimpleGraph (Fin 1)) {0}) S → 0 ∈ S := by
  refine ⟨⟨∅, ⟨Set.empty_subset _, by simp⟩, by simp [Meets], by simp⟩, fun S hS => ?_⟩
  exact hS.2 (y := {0}) ⟨le_rfl, by simp⟩ hS.1.1 (Finset.mem_singleton_self _)

/-- A ring of five. -/
def ring5 : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun a b => b = a + 1

instance : DecidableRel ring5.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b ∧ (b = a + 1 ∨ a = b + 1)))

/-- **A run of `visit`** with the pivot and the order of the program (least number first): the five maximal independent sets of a ring of five, each once. -/
theorem five_ring : visit ring5 (fun s => ((List.finRange 5).find? (· ∈ s)).getD 0) (fun s => (List.finRange 5).filter (· ∈ s)) 5 ∅ Finset.univ ∅ =
    [{0, 2}, {0, 3}, {1, 3}, {1, 4}, {2, 4}] := by decide +kernel

/-! ### The interval test -/

/-- **A run of the interval test**: four rays pairwise at right angles do not exist (pole 0, one triple). -/
theorem four_joined : ¬∃ y : Fin 4 → E, IsRays y ∧ ∀ p q, (⊤ : SimpleGraph (Fin 4)).Adj p q → ⟪y p, y q⟫_ℝ = 0 := by
  let b : Box (Fin 4 × Fin 4) := fun t => if t.1 = t.2 then ⟨0, One⟩ else ⟨0, 0⟩
  refine no_realisation (o := 0) (F := {{1, 2, 3}}) (b := b) ⊤ ?_ ⟨?_, ?_, ?_⟩ ?_
  · intro t ht
    rw [Finset.mem_singleton] at ht; subst ht
    exact SimpleGraph.is3Clique_iff.2 ⟨1, 2, 3, by simp, by simp, by simp, rfl⟩
  · intro p q hpq
    have : p ≠ q := hpq
    simp [b, this]
  · intro p q hpq _ _
    have : p = q := by simpa using hpq
    simp [b, this]
  · intro v hv t ht
    have : 0 = v := by simpa using hv
    subst this
    have : t = (0, 0) := by simpa using ht
    subst this
    have hO := one_pos
    simp only [b, ite_true, Int.cast_zero]
    exact ⟨mul_nonneg (by linarith [B_le_one (forceSize (⊤ : SimpleGraph (Fin 4)) {a | ¬(⊤ : SimpleGraph (Fin 4)).Adj 0 a} {{1, 2, 3}} 0)]) hO.le,
      by nlinarith [B_le_one (forbidSize (⊤ : SimpleGraph (Fin 4)) {a | ¬(⊤ : SimpleGraph (Fin 4)).Adj 0 a} {{1, 2, 3}} 0)]⟩
  · refine .after (.sum b (i := (0, 1)) (j := (0, 2)) (k := (0, 3)) (Or.inl ⟨0, 1, 2, 3, by simp, by simp, by simp, rfl⟩)) (.empty (0, 1) ?_)
    decide

end HeightSupports
