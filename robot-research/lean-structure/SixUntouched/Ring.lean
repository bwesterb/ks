import SixUntouched.Numbers
import WindingNumber.Main

/-!
# One turn: the groups on the ring of 051n stand on it in the order of their angles (057zg, section 4)

`turn_unique`: on a ring whose positive steps have the sum 1, for every angle `θ` exactly one step passes `θ`.
`same_group`: two active rays with the same angle belong to one group, so all ties are excluded (the texts perturb).
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches
open WindingNumber
open Classical

namespace SixUntouched

/-! ### Lists -/

section lists
variable {A N : Type} {s t : A → N}

theorem walk_next {l : List A} : ∀ {u v : N}, IsWalk s t u l v → ∀ e ∈ l, t e = v ∨ ∃ e' ∈ l, s e' = t e := by
  induction l with
  | nil => intro u v _ e he; simp at he
  | cons a l ih =>
    rintro u v ⟨h1, h2⟩ e he
    rcases List.mem_cons.1 he with rfl | he
    · cases l with
      | nil => exact Or.inl h2
      | cons b l => exact Or.inr ⟨b, by simp, h2.1⟩
    · rcases ih h2 e he with h | ⟨e', h, h'⟩
      · exact Or.inl h
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ h, h'⟩

theorem walk_prev {l : List A} : ∀ {u v : N}, IsWalk s t u l v → ∀ e ∈ l, s e = u ∨ ∃ e' ∈ l, t e' = s e := by
  induction l with
  | nil => intro u v _ e he; simp at he
  | cons a l ih =>
    rintro u v ⟨h1, h2⟩ e he
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl h1
    · rcases ih h2 e he with h | ⟨e', h, h'⟩
      · exact Or.inr ⟨a, by simp, h.symm⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ h, h'⟩

theorem walk_last {l : List A} (n : l ≠ []) : ∀ {u v : N}, IsWalk s t u l v → ∃ e ∈ l, t e = v := by
  induction l with
  | nil => exact absurd rfl n
  | cons a l ih =>
    rintro u v ⟨h1, h2⟩
    by_cases h : l = []
    · subst h; exact ⟨a, by simp, h2⟩
    · obtain ⟨e, he, h'⟩ := ih h h2; exact ⟨e, List.mem_cons_of_mem _ he, h'⟩

theorem cycle_next {l : List A} (h : IsCycle s t l) {e : A} (he : e ∈ l) : ∃ e' ∈ l, s e' = t e := by
  obtain ⟨n, -, u, hw⟩ := h
  rcases walk_next hw e he with h | h
  · obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil n
    exact ⟨a, by simp, hw.1.trans h.symm⟩
  · exact h

theorem cycle_prev {l : List A} (h : IsCycle s t l) {e : A} (he : e ∈ l) : ∃ e' ∈ l, t e' = s e := by
  obtain ⟨n, -, u, hw⟩ := h
  rcases walk_prev hw e he with h | h
  · obtain ⟨e', h1, h2⟩ := walk_last n hw; exact ⟨e', h1, h2.trans h.symm⟩
  · exact h

theorem one_of_sum {l : List A} {P : A → Prop} [DecidablePred P] (h : (l.map fun e => if P e then (1 : ℝ) else 0).sum = 1) {e e' : A} (he : e ∈ l) (he' : e' ∈ l)
    (p : P e) (p' : P e') : e = e' := by
  have : ((l.filter fun e => decide (P e)).length : ℝ) = 1 := by
    rw [← h]; clear h he he'
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
      by_cases q : P a <;> simp [q, add_comm]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (by exact_mod_cast this)
  have h1 : e ∈ l.filter fun e => decide (P e) := List.mem_filter.2 ⟨he, by simpa using p⟩
  have h2 : e' ∈ l.filter fun e => decide (P e) := List.mem_filter.2 ⟨he', by simpa using p'⟩
  rw [hb, List.mem_singleton] at h1 h2
  rw [h1, h2]

end lists

/-! ### Going round -/

/-- Going round from `a`, the angle `u` comes before the angle `w`. -/
def Bef (a u w : ℝ) : Prop := a ≤ u ∧ (u < w ∨ w < a) ∨ u < a ∧ w < a ∧ u < w

theorem fract_shift {a u : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hu : 0 ≤ u) (hu' : u < 1) :
    Int.fract (u - a) = if a ≤ u then u - a else u - a + 1 := by
  split_ifs with h
  · exact Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
  · rw [← Int.fract_add_one]; exact Int.fract_eq_self.2 ⟨by push Not at h; linarith, by push Not at h; linarith⟩

theorem bef_iff {a u w : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hu : 0 ≤ u) (hu' : u < 1) (hw : 0 ≤ w) (hw' : w < 1) :
    Bef a u w ↔ Int.fract (u - a) < Int.fract (w - a) := by
  rw [fract_shift ha ha' hu hu', fract_shift ha ha' hw hw']
  unfold Bef
  split_ifs with h1 h2 h2
  · constructor
    · rintro (⟨-, h | h⟩ | ⟨h, -, -⟩) <;> linarith
    · intro h; exact Or.inl ⟨h1, Or.inl (by linarith)⟩
  · push Not at h2
    exact ⟨fun _ => by linarith, fun _ => Or.inl ⟨h1, Or.inr h2⟩⟩
  · push Not at h1
    constructor
    · rintro (⟨h, -⟩ | ⟨-, h, -⟩) <;> linarith
    · intro h; linarith
  · push Not at h1 h2
    constructor
    · rintro (⟨h, -⟩ | ⟨-, -, h⟩) <;> linarith
    · intro h; exact Or.inr ⟨h1, h2, by linarith⟩

theorem step_shift {a u w : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hu : 0 ≤ u) (hu' : u < 1) (hw : 0 ≤ w) (hw' : w < 1) :
    Int.fract (w - u) = (Int.fract (w - a) - Int.fract (u - a)) + if Bef a w u then 1 else 0 := by
  have e := bef_iff ha ha' hw hw' hu hu'
  rw [fract_shift hu hu' hw hw']
  split_ifs with h1 h2 h2 <;> [rw [e] at h2; rw [e] at h2; rw [e] at h2; rw [e] at h2] <;>
    rw [fract_shift ha ha' hu hu', fract_shift ha ha' hw hw'] at * <;> split_ifs at * <;> linarith

/-- **One turn.**  A ring of steps between points of the circle, each step positive, with sum 1: for every angle `θ` only one step
passes it. -/
theorem turn_unique {A N : Type} {s t : A → N} {l : List A} (hl : IsCycle s t l) {f : N → ℝ} (h0 : ∀ e ∈ l, 0 ≤ f (s e) ∧ f (s e) < 1)
    (hs : (l.map fun e => Int.fract (f (t e) - f (s e))).sum = 1) {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ < 1) {e e' : A} (he : e ∈ l) (he' : e' ∈ l)
    (h : Bef θ (f (t e)) (f (s e))) (h' : Bef θ (f (t e')) (f (s e'))) : e = e' := by
  refine one_of_sum (l := l) (P := fun e => Bef θ (f (t e)) (f (s e))) ?_ he he' h h'
  obtain ⟨-, -, u, hw⟩ := id hl
  have tel := walk_sum' (fun g => Int.fract (f g - θ)) hw
  rw [sub_self] at tel
  have h : (l.map fun e => Int.fract (f (t e) - f (s e))).sum = (l.map fun e => Int.fract (f (t e) - θ) - Int.fract (f (s e) - θ)).sum +
      (l.map fun e => if Bef θ (f (t e)) (f (s e)) then (1 : ℝ) else 0).sum := by
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun e he => ?_)
    obtain ⟨e2, h2, h3⟩ := cycle_next hl he
    have a := h0 e he
    have b := h0 e2 h2
    rw [h3] at b
    exact step_shift t0 t1 a.1 a.2 b.1 b.2
  rw [hs, tel, zero_add] at h
  exact h.symm

/-! ### Groups -/

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- Different by one or by three quarters. -/
def Odd (i j : ZMod 4) : Prop := j = i + 1 ∨ j = i + 3

omit [Fintype V] in
/-- A horizontal ray is at a right angle to every ray of its angle that is an odd number of quarters away. -/
theorem foot_of (hx : IsRays x) (hp : p ≠ 0) (A : Axes p a b) {h u : V} (hh : Horizontal x p h) (hu : ∀ r : ℝ, x u ≠ r • p)
    (e : angle p a b (x u) = angle p a b (x h)) (o : Odd (quadrant p a b (x h)) (quadrant p a b (x u))) : Orth x h u := by
  have n1 := A.plane' hp (fun r => Horizontal.off hx hp hh r)
  have n2 := A.plane' hp hu
  rcases same_residue n1 n2 e.symm with ⟨h1, -⟩ | ⟨-, h2⟩
  · exfalso
    change quadrant p a b (x u) = quadrant p a b (x h) ∨ quadrant p a b (x u) = quadrant p a b (x h) + 2 at h1
    unfold Odd at o
    generalize quadrant p a b (x u) = i at *
    generalize quadrant p a b (x h) = j at *
    clear n1 n2 e
    revert i j; decide
  · unfold Orth
    rw [Axes.inner hp A, show ⟪p, x h⟫_ℝ = 0 from hh, zero_mul, mul_zero, add_zero]
    have s1 := side_ne p (x h); have s2 := side_ne p (x u)
    have : side p (x h) * side p (x u) * (⟪x h, a⟫_ℝ * ⟪x u, a⟫_ℝ + ⟪x h, b⟫_ℝ * ⟪x u, b⟫_ℝ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero s1 s2)

omit [Fintype V] in
/-- A ray with the angle of a perpendicular pair of horizontals is at a right angle to one of them. -/
theorem foot_pair (hx : IsRays x) (hp : p ≠ 0) (A : Axes p a b) {h h' u : V} (hh : Horizontal x p h) (hh' : Horizontal x p h') (o : Orth x h h')
    (hu : ∀ r : ℝ, x u ≠ r • p) (e : angle p a b (x u) = angle p a b (x h)) : Orth x h u ∨ Orth x h' u := by
  obtain ⟨g, g'⟩ := geo_right hx hp A hh (Or.inl hh') o
  by_cases k : Odd (quadrant p a b (x h)) (quadrant p a b (x u))
  · exact Or.inl (foot_of hx hp A hh hu e k)
  · refine Or.inr (foot_of hx hp A hh' hu (e.trans g') ?_)
    unfold Odd at *
    generalize quadrant p a b (x u) = i at *
    generalize quadrant p a b (x h) = j at *
    generalize quadrant p a b (x h') = m at *
    clear e g'
    revert i j m; decide

/-- What is kept in the reduced system: active rays without a horizontal neighbour, and some neighbour of every single horizontal, are in untouched
bases. -/
structure Kept (x : V → E) (T : Finset (Finset V)) (p : E) : Prop where
  lone : ∀ u, Active x p u → (∀ h, Horizontal x p h → ¬Orth x h u) → mult x T p u ≠ 0
  single : ∀ h, Horizontal x p h → (∀ h', Horizontal x p h' → ¬Orth x h h') → ∃ z, Orth x h z ∧ mult x T p z ≠ 0

/-- Everything that is fixed. -/
structure Ctx (x : V → E) (T : Finset (Finset V)) (p a b : E) : Prop where
  rays : IsRays x
  bases : Bases x T
  pole : p ≠ 0
  blocks : Blocks x T p
  five : (untouched x T p).card = 5
  axes : Axes p a b
  kept : Kept x T p

/-- The ring of 051n with what is used of it: `f` is the angle of a group in units of a quarter turn. -/
structure Ringed (x : V → E) (T : Finset (Finset V)) (p a b : E) (l : List (Arrow (group x p) (ActiveOrth x p))) : Prop where
  cycle : IsCycle from' to' l
  moving : ∀ g, WindingNumber.Moves x T p a b g → g ∈ l.map from'
  slots : ∀ e ∈ l, ∀ e' ∈ l, to' e = from' e' →
    (WindingNumber.Moves x T p a b (to' e) ∧ IsRun (occ x T p a b (to' e)) (colour x p a b e.1.2) (colour x p a b e'.1.1)) ∨
      (¬WindingNumber.Moves x T p a b (to' e) ∧ colour x p a b e'.1.1 = colour x p a b e.1.2 - 1)
  sum : (l.map fun e => Int.fract (groupPhase x p a b (to' e) - groupPhase x p a b (from' e))).sum = 1
  step : ∀ e ∈ l, 0 < Int.fract (groupPhase x p a b (to' e) - groupPhase x p a b (from' e)) ∧
    (phase p a b (x e.1.1) < phase p a b (x e.1.2) ∧ colour x p a b e.1.2 = colour x p a b e.1.1 + 1 ∨
      phase p a b (x e.1.2) < phase p a b (x e.1.1) ∧ colour x p a b e.1.2 = colour x p a b e.1.1 + 2)

theorem exists_ring (C : Ctx x T p a b) (two : ∃ g g', g ≠ g' ∧ WindingNumber.Moves x T p a b g ∧ WindingNumber.Moves x T p a b g') :
    ∃ l, Ringed x T p a b l := by
  obtain ⟨l, h1, h2, h3, h4, h5⟩ := five_contacts C.rays C.bases C.pole C.blocks C.axes C.five two
  have pi := Real.pi_pos
  refine ⟨l, h1, h2, fun e he e' he' h => (h3 e he e' he' h).imp id fun h => ⟨h.1, h.2.1⟩, ?_, fun e he => ?_⟩
  · have : (l.map fun e => turn p a b (x e.1.1) (x e.1.2) - Real.pi / 2) =
        l.map fun e => Real.pi / 2 * Int.fract (groupPhase x p a b (to' e) - groupPhase x p a b (from' e)) :=
      List.map_congr_left fun e he => by obtain ⟨d, k1, -, -, k2, -⟩ := h5 e he; rw [k1, ← k2]; ring
    rw [this, List.sum_map_mul_left] at h4
    have h : Real.pi / 2 ≠ 0 := by positivity
    field_simp at h4
    linarith
  · obtain ⟨d, k1, k2, k3, k4, -⟩ := h5 e he
    constructor
    · by_contra n
      have : Real.pi / 2 * Int.fract (groupPhase x p a b (to' e) - groupPhase x p a b (from' e)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 n)
      linarith
    · obtain ⟨a1, a2, a3⟩ := e.2.1
      have q := (turn_eq C.pole C.axes a1.1 a2.1 a3).1
      have m1 := phase_mem p a b (x e.1.1) C.pole C.axes a1.2
      have m2 := phase_mem p a b (x e.1.2) C.pole C.axes a2.2
      have q' : (1 : ℝ) < ((colour x p a b e.1.2 - colour x p a b e.1.1).val : ℝ) + phase p a b (x e.1.2) - phase p a b (x e.1.1) ∧
          ((colour x p a b e.1.2 - colour x p a b e.1.1).val : ℝ) + phase p a b (x e.1.2) - phase p a b (x e.1.1) < 2 := by
        unfold colour
        constructor
        · by_contra n
          have := mul_le_mul_of_nonneg_left (not_lt.1 n) (by positivity : 0 ≤ Real.pi / 2)
          linarith
        · by_contra n
          have := mul_le_mul_of_nonneg_left (not_lt.1 n) (by positivity : 0 ≤ Real.pi / 2)
          linarith
      have v := ZMod.val_lt (colour x p a b e.1.2 - colour x p a b e.1.1)
      have cases : ∀ i j : ZMod 4, ((j - i).val = 1 → j = i + 1) ∧ ((j - i).val = 2 → j = i + 2) := by decide
      obtain ⟨c1, c2⟩ := cases (colour x p a b e.1.1) (colour x p a b e.1.2)
      generalize (colour x p a b e.1.2 - colour x p a b e.1.1).val = n at *
      have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · push_cast at q'; linarith [q'.1]
      · push_cast at q'; exact Or.inl ⟨by linarith [q'.1], c1 rfl⟩
      · push_cast at q'; exact Or.inr ⟨by linarith [q'.2], c2 rfl⟩
      · push_cast at q'; linarith [q'.2]

theorem phase_lt {y z : E} : phase p a b y < phase p a b z ↔ angle p a b y < angle p a b z := by
  unfold phase
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact Real.arctan_strictMono.lt_iff_lt

theorem phase_eq {y z : E} : phase p a b y = phase p a b z ↔ angle p a b y = angle p a b z := by
  unfold phase
  rw [div_left_inj' (by positivity)]
  exact Real.arctan_strictMono.injective.eq_iff

namespace Ringed

variable {l : List (Arrow (group x p) (ActiveOrth x p))}

theorem fro (C : Ctx x T p a b) (e : Arrow (group x p) (ActiveOrth x p)) : groupPhase x p a b (from' e) = phase p a b (x e.1.1) :=
  groupPhase_eq C.rays C.pole C.axes e.2.1.1

theorem too (C : Ctx x T p a b) (e : Arrow (group x p) (ActiveOrth x p)) : groupPhase x p a b (to' e) = phase p a b (x e.1.2) :=
  groupPhase_eq C.rays C.pole C.axes e.2.1.2.1

/-- **Only one step passes the angle of a given ray.** -/
theorem unique (R : Ringed x T p a b l) (C : Ctx x T p a b) {v : V} (hv : ∀ r : ℝ, x v ≠ r • p) {e e' : Arrow (group x p) (ActiveOrth x p)} (he : e ∈ l)
    (he' : e' ∈ l) (h : Bef (phase p a b (x v)) (phase p a b (x e.1.2)) (phase p a b (x e.1.1)))
    (h' : Bef (phase p a b (x v)) (phase p a b (x e'.1.2)) (phase p a b (x e'.1.1))) : e = e' := by
  have m := phase_mem p a b (x v) C.pole C.axes hv
  refine turn_unique R.cycle (f := groupPhase x p a b) (fun e _ => ?_) R.sum m.1 m.2 he he' ?_ ?_
  · rw [fro C]; exact phase_mem p a b _ C.pole C.axes e.2.1.1.2
  · rwa [fro C, too C]
  · rwa [fro C, too C]

/-- Two groups on the ring with the same angle are equal. -/
theorem to_inj (R : Ringed x T p a b l) (C : Ctx x T p a b) {e e' : Arrow (group x p) (ActiveOrth x p)} (he : e ∈ l) (he' : e' ∈ l)
    (h : phase p a b (x e.1.2) = phase p a b (x e'.1.2)) : e = e' := by
  have ne : ∀ e ∈ l, phase p a b (x e.1.1) ≠ phase p a b (x e.1.2) := fun e he => by
    rcases (R.step e he).2 with h | h
    · exact h.1.ne
    · exact h.1.ne'
  have pass : ∀ e ∈ l, Bef (phase p a b (x e.1.2)) (phase p a b (x e.1.2)) (phase p a b (x e.1.1)) := fun e he =>
    Or.inl ⟨le_rfl, (ne e he).lt_or_gt.symm⟩
  refine unique R C (v := e.1.2) e.2.1.2.1.2 he he' (pass e he) ?_
  rw [h]; exact pass e' he'

end Ringed

/-- A group without a perpendicular pair of horizontals moves. -/
theorem moves_of_no_pair (C : Ctx x T p a b) {u : V} (hu : Active x p u)
    (n : ∀ h h', Horizontal x p h → Horizontal x p h' → Orth x h h' → ¬Orth x h u) : WindingNumber.Moves x T p a b (group x p u) := by
  rw [moves_iff_count C.rays C.bases C.pole C.blocks C.axes C.five, groupCount_eq (a := a) (b := b) C.rays C.pole hu, sum_weight C.rays C.bases C.pole]
  by_cases h : ∃ h, Horizontal x p h ∧ Orth x h u
  · obtain ⟨h, hh, o⟩ := h
    have sing : ∀ h', Horizontal x p h' → ¬Orth x h h' := fun h' hh' o' => n h h' hh hh' o' o
    have le := unpaired C.rays C.bases C.pole C.blocks hh sing
    rw [C.five] at le
    obtain ⟨z, hz, mz⟩ := C.kept.single h hh sing
    have e : {t ∈ untouched x T p | ∃ w ∈ t, SameGroup x p u w} = {t ∈ untouched x T p | ∃ w ∈ t, Orth x h w} := by
      refine Finset.filter_congr fun t ht => exists_congr fun w => and_congr_right fun hw => ?_
      rw [group_eq_around C.rays C.pole hh hu o]
      constructor
      · rintro ⟨-, h', ⟨-, k1, k2⟩, k3⟩
        rcases k2 with rfl | k2
        · exact k3
        · exact absurd k2 (sing h' k1)
      · exact fun k => ⟨active_of_untouched C.rays C.bases ht hw, h, Mates.refl hh, k⟩
    rw [e]
    have pos : 0 < meeting x T p h := by
      obtain ⟨t, ht⟩ := Finset.card_ne_zero.1 mz
      obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
      exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨t1, z, t2, hz⟩⟩
    change meeting x T p h ∈ _
    have : meeting x T p h = 1 := by omega
    rw [this]; simp
  · push Not at h
    have e : {t ∈ untouched x T p | ∃ w ∈ t, SameGroup x p u w} = {t ∈ untouched x T p | u ∈ t} := by
      refine Finset.filter_congr fun t _ => ⟨?_, fun h => ⟨u, h, SameGroup.refl hu⟩⟩
      rintro ⟨w, hw, -, -, rfl | ⟨k, k', m, o, -⟩⟩
      · exact hw
      · exact absurd o (h k m.1)
    rw [e]
    change mult x T p u ∈ _
    have h1 := C.kept.lone u hu h
    have h2 := mult_le C.rays C.bases C.pole C.blocks u
    rw [C.five] at h2
    have : mult x T p u = 1 ∨ mult x T p u = 2 := by omega
    rcases this with h | h <;> rw [h] <;> simp

/-- **No ties**: two active rays of the reduced system with the same angle belong to one group. -/
theorem same_group (C : Ctx x T p a b) {u w : V} (hu : Active x p u) (hw : Active x p w) (e : angle p a b (x u) = angle p a b (x w)) :
    SameGroup x p u w := by
  have key : ∀ {u w : V}, Active x p u → Active x p w → angle p a b (x u) = angle p a b (x w) →
      (∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h h' ∧ Orth x h u) → SameGroup x p u w := by
    rintro u w hu hw e ⟨h, h', hh, hh', o, o'⟩
    have := (geo_right C.rays C.pole C.axes hh (Or.inr hu) o').2
    rcases foot_pair C.rays C.pole C.axes hh hh' o hw.2 (e.symm.trans this.symm) with k | k
    · exact ⟨hu, hw, Or.inr ⟨h, h, Mates.refl hh, o', k⟩⟩
    · exact ⟨hu, hw, Or.inr ⟨h, h', ⟨hh, hh', Or.inr o⟩, o', k⟩⟩
  by_cases pu : ∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h h' ∧ Orth x h u
  · exact key hu hw e pu
  by_cases pw : ∃ h h', Horizontal x p h ∧ Horizontal x p h' ∧ Orth x h h' ∧ Orth x h w
  · exact (key hw hu e.symm pw).symm
  by_contra n
  have mu := moves_of_no_pair C hu fun h h' h1 h2 h3 h4 => pu ⟨h, h', h1, h2, h3, h4⟩
  have mw := moves_of_no_pair C hw fun h h' h1 h2 h3 h4 => pw ⟨h, h', h1, h2, h3, h4⟩
  have ne : group x p u ≠ group x p w := fun h => n ((group_eq C.rays C.pole hu).1 h.symm)
  obtain ⟨l, R⟩ := exists_ring C ⟨_, _, ne, mu, mw⟩
  obtain ⟨e1, h1, k1⟩ := List.mem_map.1 (R.moving _ mu)
  obtain ⟨e2, h2, k2⟩ := List.mem_map.1 (R.moving _ mw)
  obtain ⟨d1, i1, j1⟩ := cycle_prev R.cycle h1
  obtain ⟨d2, i2, j2⟩ := cycle_prev R.cycle h2
  have t1 := Ringed.too C d1
  have t2 := Ringed.too C d2
  rw [j1, k1, groupPhase_eq C.rays C.pole C.axes hu] at t1
  rw [j2, k2, groupPhase_eq C.rays C.pole C.axes hw] at t2
  have : d1 = d2 := R.to_inj C i1 i2 (t1.symm.trans ((phase_eq.2 e).trans t2))
  subst this
  exact ne (k1.symm.trans (j1.symm.trans (j2.trans k2)))

end SixUntouched
