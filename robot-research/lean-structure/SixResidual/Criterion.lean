import SixResidual.Statement
import TwelveInterior.Criterion

/-!
# When a choice of one ray in every remaining base extends to a colouring (math-model 056, section 2)

`S` is the set of the chosen vectors, `a` the axis with the value 1.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior

namespace SixResidual

variable {a : Fin 3} {S : Set Vec}

/-- The three conditions on the chosen vectors. -/
structure Good (a : Fin 3) (S : Set Vec) : Prop where
  axis : ∀ r ∈ S, r a ≠ 0
  indep : ∀ r ∈ S, ∀ s ∈ S, dot r s ≠ 0
  proj : ∀ i, i ≠ a → ∀ r ∈ S, ∀ s ∈ S, ¬Opp i r s

/-- The value of a ray `u` of the plane `i ≠ a`: 0 if it is orthogonal to a chosen ray, 1 if the ray at a right
angle to it in the plane is; otherwise decided by the sign of the product of its coordinates. -/
def col (S : Set Vec) (i : Fin 3) (u : Vec) : Prop :=
  (¬∃ r ∈ S, dot u r = 0) ∧
    ((∃ r ∈ S, Same i u r) ∨ ∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < u j * u k)

/-- Of two rays of a plane at a right angle exactly one gets the value 1. -/
lemma col_mate {i : Fin 3} (hi : i ≠ a) (hF : Good a S) {u w : Vec} (hu : Pl i u) (hw : Pl i w)
    (h : dot u w = 0) : (col S i u ∧ ¬col S i w) ∨ (¬col S i u ∧ col S i w) := by
  have h' : dot w u = 0 := by rw [dot_comm]; exact h
  have e1 := mate_iff hu hw h
  have e2 := mate_iff hw hu h'
  have n2 : ¬((∃ r ∈ S, dot u r = 0) ∧ ∃ r ∈ S, Same i u r) := by
    rintro ⟨⟨r, hr, h1⟩, s, hs, h2⟩
    exact hF.proj i hi r hr s hs (opp_of hu h1 h2)
  have sg : (∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < u j * u k) ↔
      ¬∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < w j * w k := by
    obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
    rw [hd, hu.1, zero_mul, zero_add] at h
    have q : ∀ z : Vec, (∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < z j * z k) ↔ 0 < z j * z k := by
      intro z
      refine ⟨fun h => h j k hj hk hjk, fun h j' k' h1 h2 h3 => ?_⟩
      rcases hl j' with e | e | e <;> rcases hl k' with e' | e' | e' <;>
        first
        | exact absurd e h1
        | exact absurd e' h2
        | exact absurd (e.trans e'.symm) h3
        | (rw [e, e']; exact h)
        | (rw [e, e', mul_comm]; exact h)
    rw [q u, q w]
    have uj := hu.2 j hj; have uk := hu.2 k hk; have wj := hw.2 j hj; have wk := hw.2 k hk
    have p : (u j * u k) * (w j * w k) < 0 := by
      have : (u j * u k) * (w j * w k) = -(u j * w j) ^ 2 := by linear_combination (u j * w j) * h
      rw [this]; have := mul_ne_zero uj wj; have := pow_pos (abs_pos.2 this) 2; rw [sq_abs] at this
      linarith
    constructor
    · intro h1 h2; nlinarith
    · intro h1
      by_contra h2
      push Not at h1 h2
      nlinarith
  simp only [col, e1, sg, ← e2]
  generalize (∃ r ∈ S, dot u r = 0) = B at *
  generalize (∃ r ∈ S, Same i u r) = B' at *
  generalize (∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < w j * w k) = C at *
  clear hF hu hw h h' e1 e2 sg
  by_cases hB : B <;> by_cases hB' : B' <;> by_cases hC : C <;> simp_all

/-- The colouring of all vectors: 1 for the chosen rays, for the axis `a`, and by `col` in the planes `i ≠ a`. -/
def value (a : Fin 3) (S : Set Vec) (u : Vec) : Prop :=
  (∃ r ∈ S, ∃ t : ℝ, t ≠ 0 ∧ u = t • r) ∨ Ax a u ∨ ∃ i, i ≠ a ∧ Pl i u ∧ col S i u

variable (hF : Good a S)
include hF

lemma value_indep {u w : Vec} (h : dot u w = 0) (hu : value a S u) (hw : value a S w) : False := by
  have mix : ∀ {u w : Vec}, dot u w = 0 → (∃ r ∈ S, ∃ t : ℝ, t ≠ 0 ∧ u = t • r) →
      (Ax a w ∨ ∃ i, i ≠ a ∧ Pl i w ∧ col S i w) → False := by
    rintro u w h ⟨r, hr, t, ht, rfl⟩ (h1 | ⟨i, hi, h1, h2, -⟩)
    · rw [dot_comm] at h; exact mul_ne_zero ht (hF.axis r hr) (h1.zero h)
    · rw [dot_smul] at h
      have h := (mul_eq_zero.1 h).resolve_left ht
      rw [dot_comm] at h
      exact h2 ⟨r, hr, h⟩
  have h' : dot w u = 0 := by rw [dot_comm]; exact h
  rcases hu with hu | hu
  · rcases hw with hw | hw
    · obtain ⟨r, hr, t, ht, rfl⟩ := hu
      obtain ⟨s, hs, t', ht', rfl⟩ := hw
      exact hF.indep r hr s hs (dot_smul2 ht ht' h)
    · exact mix h hu hw
  rcases hw with hw | hw
  · exact mix h' hw hu
  have ax : ∀ {u w : Vec}, dot u w = 0 → Ax a u → (Ax a w ∨ ∃ i, i ≠ a ∧ Pl i w ∧ col S i w) →
      False := by
    rintro u w h h1 (h2 | ⟨i, hi, h2, -⟩)
    · exact h2.1 (h1.zero h)
    · exact h2.2 a (Ne.symm hi) (h1.zero h)
  rcases hu with hu | ⟨i, hi, hu, cu⟩
  · exact ax h hu hw
  rcases hw with hw | ⟨j, hj, hw, cw⟩
  · exact ax h' hw (Or.inr ⟨i, hi, hu, cu⟩)
  rcases hu.of_dot h (fun e => by obtain ⟨l, hl⟩ := exists_ne j; exact hw.2 l hl (by simp [e]))
    with h1 | h1 | h1
  · exact h1 j hw.1
  · have : i = j := by by_contra e; exact h1.2 j (Ne.symm e) hw.1
    subst this
    rcases col_mate hi hF hu h1 h with h2 | h2
    exacts [h2.2 cw, h2.1 cu]
  · obtain ⟨l, k, h3, h4, h5, h6, -⟩ := three i
    by_cases h7 : l = j
    · exact hw.2 k (fun e => h5 (h7.trans e.symm)) (h1.2 k h4)
    · exact hw.2 l h7 (h1.2 l h3)

/-- A base with an axis gets a 1, listed or not. -/
lemma base_axis {u v w : Vec} (v0 : v ≠ 0) (w0 : w ≠ 0) {b : Fin 3} (hu : Ax b u)
    (uv : dot u v = 0) (uw : dot u w = 0) (vw : dot v w = 0) :
    value a S u ∨ value a S v ∨ value a S w := by
  by_cases hb : b = a
  · subst hb; exact Or.inl (Or.inr (Or.inl hu))
  have h1 := hu.zero uv
  have h2 := hu.zero uw
  rcases classify v0 with h | ⟨i, h⟩ | ⟨c, h⟩
  · exact absurd h1 (h b)
  · have : i = b := by by_contra e; exact h.2 b (Ne.symm e) h1
    subst this
    rcases h.of_dot vw w0 with h3 | h3 | h3
    · exact absurd h2 (h3 i)
    · rcases col_mate hb hF h h3 vw with h4 | h4
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨i, hb, h, h4.1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hb, h3, h4.2⟩)))
    · exact absurd h2 h3.1
  · by_cases hc : c = a
    · subst hc; exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    have h3 := h.zero vw
    have hbc : b ≠ c := by rintro rfl; exact h.1 h1
    have h4 : ∀ l, l ≠ a → w l = 0 := by
      intro l hl
      have : l = b ∨ l = c := by omega
      rcases this with rfl | rfl <;> assumption
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fun e => w0 (by
      ext l; by_cases hl : l = a
      · subst hl; exact e
      · exact h4 l hl), h4⟩)))

omit hF in
/-- **The criterion**: `T` any list of bases without a colouring, `c` a family that contains, up to factors, every
listed base without an axis.  Then no choice passes the test. -/
theorem not_selectable {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T)
    (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) {κ : Type*} (c : κ → Fin 3 → Vec)
    (hc : ∀ t ∈ T, (∀ v ∈ t, ∀ b, ¬Ax b (coords e (x v))) →
      ∃ k, ∀ j, ∃ v ∈ t, ∃ s : ℝ, s ≠ 0 ∧ coords e (x v) = s • c k j) : ¬Selectable c := by
  classical
  rintro ⟨a, f, h1, h2⟩
  have hF : Good a {u | ∃ k, u = c k (f k)} := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩; exact h1 k
    · rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩; exact (h2 k l).1
    · rintro i hi _ ⟨k, rfl⟩ _ ⟨l, rfl⟩; exact (h2 k l).2 i hi
  obtain ⟨t, ht, miss⟩ := hK {v | value a {u | ∃ k, u = c k (f k)} (coords e (x v))} (fun v hv w hw _ h0 =>
    value_indep hF (by rw [← inner_eq_dot he]; exact h0) hv hw)
  obtain ⟨h3, h0, ho⟩ := hT t ht
  by_cases hax : ∀ v ∈ t, ∀ b, ¬Ax b (coords e (x v))
  · obtain ⟨k, hk⟩ := hc t ht hax
    obtain ⟨v, hv, s, hs, e1⟩ := hk (f k)
    exact miss v hv (Or.inl ⟨_, ⟨k, rfl⟩, s, hs, e1⟩)
  push Not at hax
  obtain ⟨u, hu, b, hb⟩ := hax
  obtain ⟨v, w, hvw, e1⟩ : ∃ v w, v ≠ w ∧ t.erase u = {v, w} :=
    Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hu, h3])
  have hv : v ∈ t ∧ v ≠ u := by
    have : v ∈ t.erase u := by rw [e1]; simp
    rw [Finset.mem_erase] at this; exact this.symm
  have hw : w ∈ t ∧ w ≠ u := by
    have : w ∈ t.erase u := by rw [e1]; simp
    rw [Finset.mem_erase] at this; exact this.symm
  have o : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → dot (coords e (x p)) (coords e (x q)) = 0 := fun p hp q hq hpq => by
    rw [← inner_eq_dot he]; exact ho p hp q hq hpq
  rcases base_axis hF (coords_ne he (h0 v hv.1)) (coords_ne he (h0 w hw.1)) hb (o u hu v hv.1 hv.2.symm)
    (o u hu w hw.1 hw.2.symm) (o v hv.1 w hw.1 hvw) with h | h | h
  exacts [miss u hu h, miss v hv.1 h, miss w hw.1 h]

end SixResidual
