import FifthNeighbour.Conf

/-! Section 1: how the five bases sit on the two pairs of axes. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

set_option linter.unusedSectionVars false

namespace FifthNeighbour

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- A ray without horizontal neighbour. -/
def Lonely (x : V → E) (p : E) (z : V) : Prop := ∀ s, Horizontal x p s → ¬Orth x s z

/-- **The two groups in coordinates.**  Four horizontal rays `h ⟂ h'`, `k ⟂ k'`; the rays `X i` with slope of length `1 / A i` in
direction `90° i`, the rays `Y j` in direction `90° j + δ`, where `D` is the cotangent of `δ`.  Every untouched base consists of
one `X i`, one `Y j` and a ray without horizontal neighbour. -/
structure Conf (x : V → E) (T : Finset (Finset V)) (p a b : E) (h h' k k' : V) (X Y : ZMod 4 → V) (A g : ZMod 4 → ℝ) (D : ℝ) :
    Prop where
  ax : Axes p a b
  hor : Horizontal x p h ∧ Horizontal x p h' ∧ Horizontal x p k ∧ Horizontal x p k'
  mate : Orth x h h' ∧ Orth x k k'
  only : ∀ s, Horizontal x p s → s = h ∨ s = h' ∨ s = k ∨ s = k'
  fh : ∃ r : ℝ, r ≠ 0 ∧ flat a b (x h) = (0, r)
  fh' : ∃ r : ℝ, r ≠ 0 ∧ flat a b (x h') = (r, 0)
  fk : ∃ r : ℝ, r ≠ 0 ∧ flat a b (x k) = (-r, r * D)
  fk' : ∃ r : ℝ, r ≠ 0 ∧ flat a b (x k') = (r * D, r)
  D0 : 0 < D
  A0 : ∀ i, 0 < A i
  g0 : ∀ j, 0 < g j
  acX : ∀ i, Active x p (X i)
  acY : ∀ j, Active x p (Y j)
  sX : ∀ i, slope p a b (x (X i)) = rot i (1 / A i, 0)
  sY : ∀ j, slope p a b (x (Y j)) = rot j (g j * D, g j)
  oneX : ∀ t ∈ untouched x T p, ∀ i i', X i ∈ t → X i' ∈ t → i = i'
  oneY : ∀ t ∈ untouched x T p, ∀ j j', Y j ∈ t → Y j' ∈ t → j = j'
  bases : ∀ t ∈ untouched x T p, ∃ i j z, t = {X i, Y j, z} ∧ Orth x (X i) (Y j) ∧ Orth x (X i) z ∧ Orth x (Y j) z ∧
    Lonely x p z ∧ Active x p z
  twice : mult x T p (X 0) = 2
  once : ∀ i, i ≠ 0 → mult x T p (X i) = 1
  covY : ∀ j, mult x T p (Y j) ≠ 0

/-- Two rays in two untouched bases each, and only four horizontals: the two groups. -/
theorem exists_conf (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p) (h5 : (untouched x T p).card = 5)
    (hH : (Finset.univ.filter fun h => Horizontal x p h).card ≤ 4) {u w : V} (n : u ≠ w) (hu : mult x T p u = 2)
    (hw : mult x T p w = 2) : ∃ a b h h' k k' X Y A g D, Conf x T p a b h h' k k' X Y A g D := by
  have hu3 : mult x T p u + 3 = (untouched x T p).card := by omega
  have hw3 : mult x T p w + 3 = (untouched x T p).card := by omega
  have au := mult_active hx hT (by omega : mult x T p u ≠ 0)
  have aw := mult_active hx hT (by omega : mult x T p w ≠ 0)
  obtain ⟨a, b, AX, q0, r0⟩ := axes_at hp au
  obtain ⟨h, h', y, z, z', hh, hh', m, o1, -, -, -, -, -, dy, dz, dz', only, -⟩ := top_structure hx hT hp hB hu3
  obtain ⟨k, k', -, -, -, hk, hk', m', o1', -, -, -, -, -, -, -, -, -, -⟩ := top_structure hx hT hp hB hw3
  have ng : ¬SameGroup x p u w := by
    intro s
    rcases only w s (by omega) with e | e | e | e
    · exact n e.symm
    all_goals subst e; omega
  have nm : ¬Mates x p h k := fun M => ng ⟨au, aw, Or.inr ⟨h, k, M, o1, o1'⟩⟩
  have hhm : Mates x p h h' := ⟨hh, hh', Or.inr m⟩
  have hkm : Mates x p k k' := ⟨hk, hk', Or.inr m'⟩
  -- the four horizontals are different, so there are no others
  have only4 : ∀ s, Horizontal x p s → s = h ∨ s = h' ∨ s = k ∨ s = k' := by
    have n1 : h ≠ h' := orth_ne hx m
    have n2 : k ≠ k' := orth_ne hx m'
    have n3 : h ≠ k := by rintro rfl; exact nm (Mates.refl hh)
    have n4 : h ≠ k' := by rintro rfl; exact nm hkm.symm
    have n5 : h' ≠ k := by rintro rfl; exact nm hhm
    have n6 : h' ≠ k' := by rintro rfl; exact nm (hhm.trans hx hp hkm.symm)
    have c : ({h, h', k, k'} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [n1, n3, n4]), Finset.card_insert_of_notMem (by simp [n5, n6]), Finset.card_pair n2]
    have sub : ({h, h', k, k'} : Finset V) ⊆ Finset.univ.filter fun h => Horizontal x p h := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rcases hs with rfl | rfl | rfl | rfl <;> assumption
    have e := Finset.eq_of_subset_of_card_le sub (by rw [c]; exact hH)
    intro s hs
    have : s ∈ ({h, h', k, k'} : Finset V) := by rw [e]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
    simpa using this
  obtain ⟨X, X1, X2, X3, X4, X5⟩ := four_of hx hT hp hB AX hu3
  obtain ⟨Y, Y1, Y2, Y3, Y4, Y5⟩ := four_of hx hT hp hB AX hw3
  rw [q0] at X3 X4
  have aX : ∀ i, Active x p (X i) := fun i => (X1 i).2.1
  have aY : ∀ i, Active x p (Y i) := fun i => (Y1 i).2.1
  set ρ := angle p a b (x w) with hρ
  -- the two groups have different angles
  have g1 := (geo_right hx hp AX hh (Or.inr au) o1).2
  have g2 := (geo_right hx hp AX hk (Or.inr aw) o1').2
  have ρ0 : 0 < ρ := by
    refine lt_of_le_of_ne (slope_form hp AX aw.1 aw.2).1 fun e => nm (mates_of_angle hx hp AX hh hk ?_)
    rw [g1, g2, r0, e]
  have fX : ∀ i, ∃ P : ℝ, 0 < P ∧ slope p a b (x (X i)) = rot i (P, 0) := by
    intro i
    obtain ⟨-, P, hP, e⟩ := slope_form hp AX (aX i).1 (aX i).2
    rw [X2, ← angle_group hx hp AX (X1 i), r0, zero_mul] at e
    exact ⟨P, hP, e⟩
  have fY : ∀ i, ∃ P : ℝ, 0 < P ∧ slope p a b (x (Y i)) = rot i (P, ρ * P) := by
    intro i
    obtain ⟨-, P, hP, e⟩ := slope_form hp AX (aY i).1 (aY i).2
    rw [Y2, ← angle_group hx hp AX (Y1 i)] at e
    exact ⟨P, hP, e⟩
  choose P P0 hP using fX
  choose G G0 hG using fY
  -- the horizontals
  have nz : ∀ {s}, Horizontal x p s → flat a b (x s) ≠ 0 := fun hs => flat_ne hx hp AX hs
  have Fh : ∃ r : ℝ, r ≠ 0 ∧ flat a b (x h) = (0, r) := by
    have e := (flat_iff hp AX hh au).1 o1
    rw [← X3, hP 0, rot0] at e
    have n := nz hh
    generalize flat a b (x h) = f at *
    obtain ⟨c, d⟩ := f
    simp only [dot, mul_zero, add_zero] at e
    have c0 := (mul_eq_zero.1 e).resolve_right (P0 0).ne'
    subst c0
    exact ⟨d, fun e => n (by rw [e]; rfl), rfl⟩
  have Fh' : ∃ r : ℝ, r ≠ 0 ∧ flat a b (x h') = (r, 0) := by
    obtain ⟨r, r0, er⟩ := Fh
    have e := (flat_flat hp AX hh).1 m
    rw [er] at e
    have n := nz hh'
    generalize flat a b (x h') = f at *
    obtain ⟨c, d⟩ := f
    simp only [dot, zero_mul, zero_add] at e
    have c0 := (mul_eq_zero.1 e).resolve_left r0
    subst c0
    exact ⟨c, fun e => n (by rw [e]; rfl), rfl⟩
  -- two forms of a horizontal ray of the second pair
  have turnE : ∀ s s', Horizontal x p s → Horizontal x p s' → Orth x s s' →
      (∃ r : ℝ, r ≠ 0 ∧ flat a b (x s) = (-r, r * (1 / ρ))) → ∃ r : ℝ, r ≠ 0 ∧ flat a b (x s') = (r * (1 / ρ), r) := by
    rintro s s' hs hs' o ⟨r, r0, er⟩
    have e := (flat_flat hp AX hs).1 o
    rw [er] at e
    have n := nz hs'
    generalize flat a b (x s') = f at *
    obtain ⟨c, d⟩ := f
    simp only [dot] at e
    have : c = d * (1 / ρ) := by apply mul_left_cancel₀ r0; linear_combination -e
    refine ⟨d, ?_, by rw [this]⟩
    rintro rfl; exact n (by rw [this, zero_mul]; rfl)
  have turnO : ∀ s s', Horizontal x p s → Horizontal x p s' → Orth x s s' →
      (∃ r : ℝ, r ≠ 0 ∧ flat a b (x s) = (r * (1 / ρ), r)) → ∃ r : ℝ, r ≠ 0 ∧ flat a b (x s') = (-r, r * (1 / ρ)) := by
    rintro s s' hs hs' o ⟨r, r0, er⟩
    have e := (flat_flat hp AX hs).1 o
    rw [er] at e
    have n := nz hs'
    generalize flat a b (x s') = f at *
    obtain ⟨c, d⟩ := f
    simp only [dot] at e
    have : d = -c * (1 / ρ) := by apply mul_left_cancel₀ r0; linear_combination e
    refine ⟨-c, ?_, by rw [this]; simp⟩
    intro e; exact n (by rw [this, neg_eq_zero.1 e]; simp)
  have Fk : (∃ r : ℝ, r ≠ 0 ∧ flat a b (x k) = (-r, r * (1 / ρ))) ∨ ∃ r : ℝ, r ≠ 0 ∧ flat a b (x k) = (r * (1 / ρ), r) := by
    have e := (flat_iff hp AX hk aw).1 o1'
    rw [← Y3, hG] at e
    have n := nz hk
    generalize flat a b (x k) = f at *
    obtain ⟨c, d⟩ := f
    generalize quadrant p a b (x w) = j at *
    have gj := (G0 j).ne'
    have E : c + d * ρ = 0 → ∃ r : ℝ, r ≠ 0 ∧ ((c, d) : ℝ × ℝ) = (-r, r * (1 / ρ)) := by
      intro e
      have : c = -(d * ρ) := by linarith
      refine ⟨d * ρ, fun e' => n ?_, by rw [this]; congr 1; field_simp⟩
      have d0 := (mul_eq_zero.1 e').resolve_right ρ0.ne'
      rw [this, d0]; simp
    have O : d = c * ρ → ∃ r : ℝ, r ≠ 0 ∧ ((c, d) : ℝ × ℝ) = (r * (1 / ρ), r) := by
      intro e
      refine ⟨d, ?_, by rw [e]; congr 1; field_simp⟩
      rintro rfl
      have c0 := (mul_eq_zero.1 e.symm).resolve_right ρ0.ne'
      exact n (by rw [c0]; rfl)
    rcases four j with rfl | rfl | rfl | rfl
    · rw [rot0] at e; simp only [dot] at e
      exact Or.inl (E (by apply mul_right_cancel₀ gj; linear_combination e))
    · rw [rot1] at e; simp only [dot] at e
      exact Or.inr (O (by apply mul_right_cancel₀ gj; linear_combination e))
    · rw [rot2] at e; simp only [dot] at e
      exact Or.inl (E (by apply mul_right_cancel₀ gj; linear_combination -e))
    · rw [rot3] at e; simp only [dot] at e
      exact Or.inr (O (by apply mul_right_cancel₀ gj; linear_combination -e))
  obtain ⟨k₁, k₂, hk1, hk2, mk, onlyk, Fk1, Fk2⟩ : ∃ k₁ k₂, Horizontal x p k₁ ∧ Horizontal x p k₂ ∧ Orth x k₁ k₂ ∧
      (∀ s, Horizontal x p s → s = h ∨ s = h' ∨ s = k₁ ∨ s = k₂) ∧
      (∃ r : ℝ, r ≠ 0 ∧ flat a b (x k₁) = (-r, r * (1 / ρ))) ∧ ∃ r : ℝ, r ≠ 0 ∧ flat a b (x k₂) = (r * (1 / ρ), r) := by
    rcases Fk with F | F
    · exact ⟨k, k', hk, hk', m', only4, F, turnE k k' hk hk' m' F⟩
    · exact ⟨k', k, hk', hk, osymm m', fun s hs => by rcases only4 s hs with e | e | e | e <;> simp [e], turnO k k' hk hk' m' F, F⟩
  have sgX : ∀ i i', SameGroup x p (X i) (X i') := fun i i' => SameGroup.trans hx hp (X1 i).symm (X1 i')
  have sgY : ∀ i i', SameGroup x p (Y i) (Y i') := fun i i' => SameGroup.trans hx hp (Y1 i).symm (Y1 i')
  refine ⟨a, b, h, h', k₁, k₂, X, Y, fun i => 1 / P i, fun j => ρ * G j, 1 / ρ, ⟨AX, ⟨hh, hh', hk1, hk2⟩, ⟨m, mk⟩, onlyk, Fh, Fh', Fk1, Fk2,
    by positivity, fun i => one_div_pos.2 (P0 i), fun j => mul_pos ρ0 (G0 j), aX, aY, ?_, ?_, ?_, ?_, ?_, ?_, X4, ?_⟩⟩
  · intro i; rw [hP, one_div_one_div]
  · intro j; rw [hG]; congr 2; field_simp
  · intro t ht i i' h1 h2
    rw [← X2 i, ← X2 i', one_per_base hx hT hp ht h1 h2 (sgX i i')]
  · intro t ht i i' h1 h2
    rw [← Y2 i, ← Y2 i', one_per_base hx hT hp ht h1 h2 (sgY i i')]
  · intro t ht
    obtain ⟨i, hi⟩ := X5 t ht
    obtain ⟨j, hj⟩ := Y5 t ht
    have ht' := hT t (mem_untouched.1 ht).1
    have nij : X i ≠ Y j := by
      intro e
      exact ng (SameGroup.trans hx hp (X1 i) (e ▸ (Y1 j).symm))
    have third : ∀ c, X i ≠ c → Y j ≠ c → c ∈ t → Lonely x p c := by
      intro c n1 n2 hc s hs o
      have ac := active_of_untouched hx hT ht hc
      have : c ∈ around x p h ∨ c ∈ around x p k := by
        rcases only4 s hs with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨ac, _, Mates.refl hs, o⟩
        · exact Or.inl ⟨ac, _, hhm, o⟩
        · exact Or.inr ⟨ac, _, Mates.refl hs, o⟩
        · exact Or.inr ⟨ac, _, hkm, o⟩
      rcases this with h | h
      · exact n1 (one_per_base hx hT hp ht hi hc (SameGroup.trans hx hp (X1 i).symm ((group_eq_around hx hp hh au o1 c).2 h)))
      · exact n2 (one_per_base hx hT hp ht hj hc (SameGroup.trans hx hp (Y1 j).symm ((group_eq_around hx hp hk aw o1' c).2 h)))
    obtain ⟨c, d, h1, h2, h3, rfl⟩ := tri_mem ht' hi
    have hj' := hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj'
    rcases hj' with e | e | e
    · exact absurd e.symm nij
    · subst e
      exact ⟨i, j, d, rfl, h1.2, h2.2, h3.2, third d h2.1 h3.1 (by simp), active_of_untouched hx hT ht (by simp)⟩
    · subst e
      exact ⟨i, j, c, by ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h2.2, h1.2, osymm h3.2,
        third c h1.1 h3.1.symm (by simp), active_of_untouched hx hT ht (by simp)⟩
  · rw [X3]; exact hu
  · intro j
    by_cases c : j = quadrant p a b (x w)
    · rw [c, Y3, hw]; norm_num
    · rw [Y4 j c]; norm_num

variable {h h' k k' : V} {X Y : ZMod 4 → V} {A g : ZMod 4 → ℝ} {D : ℝ}

/-- An outer base with index `i`: `X i`, `Y (i+1)` and a third ray. -/
def Out (x : V → E) (T : Finset (Finset V)) (p : E) (X Y : ZMod 4 → V) (i : ZMod 4) (z : V) : Prop :=
  {X i, Y (i + 1), z} ∈ untouched x T p ∧ Orth x (X i) (Y (i + 1)) ∧ Orth x (X i) z ∧ Orth x (Y (i + 1)) z ∧ Lonely x p z ∧
    Active x p z

/-- An inner base with index `i`: `X i`, `Y (i+2)` and a third ray. -/
def Inn (x : V → E) (T : Finset (Finset V)) (p : E) (X Y : ZMod 4 → V) (i : ZMod 4) (z : V) : Prop :=
  {X i, Y (i + 2), z} ∈ untouched x T p ∧ Orth x (X i) (Y (i + 2)) ∧ Orth x (X i) z ∧ Orth x (Y (i + 2)) z ∧ Lonely x p z ∧
    Active x p z

namespace Conf

/-- Only `Y (i+1)` and `Y (i+2)` can be perpendicular to `X i`; formula (1). -/
theorem pair_dot (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) {i j : ZMod 4} (o : Orth x (X i) (Y j)) :
    j = i + 1 ∧ g j = A i ∨ j = i + 2 ∧ g j * D = A i := by
  have e := (orth_iff hp C.ax (C.acX i) (C.acY j)).1 o
  rw [C.sX, C.sY] at e
  have A0 := C.A0 i
  have g0 := C.g0 j
  have D0 := C.D0
  have q : 0 < 1 / A i := by positivity
  have q1 := mul_pos q g0
  have q2 := mul_pos q (mul_pos g0 D0)
  have z : 1 / A i * A i = 1 := by field_simp
  have E1 : 1 / A i * g j = 1 → g j = A i := fun h => by apply mul_left_cancel₀ q.ne'; rw [h, z]
  have E2 : 1 / A i * (g j * D) = 1 → g j * D = A i := fun h => by apply mul_left_cancel₀ q.ne'; rw [h, z]
  rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;>
    simp only [rot0, rot1, rot2, rot3, dot] at e <;>
  first
  | (exfalso; linarith)
  | exact Or.inl ⟨by decide, E1 (by linarith)⟩
  | exact Or.inr ⟨by decide, E2 (by linarith)⟩

/-- Every untouched base is outer or inner. -/
theorem cases (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) {t : Finset V} (ht : t ∈ untouched x T p) :
    ∃ i z, Out x T p X Y i z ∧ t = {X i, Y (i + 1), z} ∨ Inn x T p X Y i z ∧ t = {X i, Y (i + 2), z} := by
  obtain ⟨i, j, z, rfl, o1, o2, o3, l, ac⟩ := C.bases t ht
  rcases C.pair_dot hp o1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨i, z, Or.inl ⟨⟨ht, o1, o2, o3, l, ac⟩, rfl⟩⟩
  · exact ⟨i, z, Or.inr ⟨⟨ht, o1, o2, o3, l, ac⟩, rfl⟩⟩

/-- **The mirror image**: the axis `b` reversed.  Outer and inner bases change places. -/
theorem mirror (C : Conf x T p a b h h' k k' X Y A g D) :
    Conf x T p a (-b) h h' k' k (fun i => X (-i)) (fun j => Y (3 - j)) (fun i => A (-i)) (fun j => g (3 - j) * D) (1 / D) := by
  have D0 := C.D0
  have fl : ∀ y, flat a (-b) y = ((flat a b y).1, -(flat a b y).2) := fun y => by unfold flat; rw [inner_neg_right]
  have sl : ∀ y, slope p a (-b) y = ((slope p a b y).1, -(slope p a b y).2) := fun y => by
    unfold slope; rw [inner_neg_right, neg_div]
  refine ⟨⟨C.ax.norm_a, by rw [norm_neg]; exact C.ax.norm_b, by rw [inner_neg_right, C.ax.ab, neg_zero], C.ax.pa,
    by rw [inner_neg_right, C.ax.pb, neg_zero]⟩, ⟨C.hor.1, C.hor.2.1, C.hor.2.2.2, C.hor.2.2.1⟩, ⟨C.mate.1, osymm C.mate.2⟩,
    fun s hs => by rcases C.only s hs with e | e | e | e <;> simp [e], ?_, ?_, ?_, ?_, by positivity, fun i => C.A0 _,
    fun j => mul_pos (C.g0 _) D0, fun i => C.acX _, fun j => C.acY _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun j => C.covY _⟩
  · obtain ⟨r, r0, e⟩ := C.fh; exact ⟨-r, neg_ne_zero.2 r0, by rw [fl, e]⟩
  · obtain ⟨r, r0, e⟩ := C.fh'; exact ⟨r, r0, by rw [fl, e]; simp⟩
  · obtain ⟨r, r0, e⟩ := C.fk'
    exact ⟨-(r * D), neg_ne_zero.2 (mul_ne_zero r0 D0.ne'), by
      rw [fl, e]; ext
      · simp
      · simp; field_simp⟩
  · obtain ⟨r, r0, e⟩ := C.fk
    exact ⟨-(r * D), neg_ne_zero.2 (mul_ne_zero r0 D0.ne'), by
      rw [fl, e]; ext
      · simp; field_simp
      · simp⟩
  · intro i
    rw [sl, C.sX]
    rcases four i with rfl | rfl | rfl | rfl
    · rw [show (-0 : ZMod 4) = 0 from rfl, rot0]; simp
    · rw [show (-1 : ZMod 4) = 3 from rfl, rot3, rot1]; simp
    · rw [show (-2 : ZMod 4) = 2 from rfl, rot2]; simp
    · rw [show (-3 : ZMod 4) = 1 from rfl, rot3, rot1]; simp
  · intro j
    have z : g (3 - j) * D * (1 / D) = g (3 - j) := by field_simp
    rw [sl, C.sY, z]
    rcases four j with rfl | rfl | rfl | rfl
    · rw [show (3 - 0 : ZMod 4) = 3 from rfl, rot3, rot0]; simp
    · rw [show (3 - 1 : ZMod 4) = 2 from rfl, rot2, rot1]; simp
    · rw [show (3 - 2 : ZMod 4) = 1 from rfl, rot1, rot2]
    · rw [show (3 - 3 : ZMod 4) = 0 from rfl, rot0, rot3]
  · intro t ht i i' h1 h2; exact neg_inj.1 (C.oneX t ht _ _ h1 h2)
  · intro t ht i i' h1 h2; exact sub_right_inj.1 (C.oneY t ht _ _ h1 h2)
  · intro t ht
    obtain ⟨i, j, z, e⟩ := C.bases t ht
    exact ⟨-i, 3 - j, z, by simpa using e⟩
  · exact C.twice
  · intro i hi; exact C.once _ (neg_ne_zero.2 hi)

theorem mirror_out {i : ZMod 4} {z : V} :
    Out x T p (fun i => X (-i)) (fun j => Y (3 - j)) i z ↔ Inn x T p X Y (-i) z := by
  unfold Out Inn
  beta_reduce
  rw [show 3 - (i + 1) = -i + 2 by ring]

theorem mirror_inn {i : ZMod 4} {z : V} :
    Inn x T p (fun i => X (-i)) (fun j => Y (3 - j)) i z ↔ Out x T p X Y (-i) z := by
  unfold Out Inn
  beta_reduce
  rw [show 3 - (i + 2) = -i + 1 by ring]

end Conf

/-- **The first shape**: the repeated rays `X 0`, `Y 2` occur together. -/
def Together (x : V → E) (T : Finset (Finset V)) (p : E) (X Y : ZMod 4 → V) (I O : ZMod 4 → V) : Prop :=
  Inn x T p X Y 0 (I 0) ∧ Out x T p X Y 0 (O 0) ∧ Out x T p X Y 1 (O 1) ∧ Out x T p X Y 2 (O 2) ∧ Out x T p X Y 3 (O 3) ∧
    ∀ t ∈ untouched x T p, t = {X 0, Y 2, I 0} ∨ t = {X 0, Y 1, O 0} ∨ t = {X 1, Y 2, O 1} ∨ t = {X 2, Y 3, O 2} ∨
      t = {X 3, Y 0, O 3}

/-- **The second shape**: the repeated rays `X 0`, `Y 3` occur apart. -/
def Apart (x : V → E) (T : Finset (Finset V)) (p : E) (X Y : ZMod 4 → V) (I O : ZMod 4 → V) : Prop :=
  Inn x T p X Y 0 (I 0) ∧ Out x T p X Y 0 (O 0) ∧ Inn x T p X Y 1 (I 1) ∧ Out x T p X Y 2 (O 2) ∧ Out x T p X Y 3 (O 3) ∧
    ∀ t ∈ untouched x T p, t = {X 0, Y 2, I 0} ∨ t = {X 0, Y 1, O 0} ∨ t = {X 1, Y 3, I 1} ∨ t = {X 2, Y 3, O 2} ∨
      t = {X 3, Y 0, O 3}

namespace Conf

/-- **Section 1**: up to a mirror image there are the two shapes of the table. -/
theorem shapes (C : Conf x T p a b h h' k k' X Y A g D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) :
    ∃ b k k' X Y A g D I O, Conf x T p a b h h' k k' X Y A g D ∧ (Together x T p X Y I O ∨ Apart x T p X Y I O) := by
  -- the base of an index and a type
  have ext : ∀ {t t'}, t ∈ untouched x T p → t' ∈ untouched x T p → ∀ i j, X i ∈ t → Y j ∈ t → X i ∈ t' → Y j ∈ t' →
      Orth x (X i) (Y j) → t = t' := fun ht ht' i j h1 h2 h3 h4 o =>
    base_ext hx (hT _ (mem_untouched.1 ht).1) (hT _ (mem_untouched.1 ht').1) (orth_ne hx o) h1 h2 h3 h4
  have some : ∀ {u}, mult x T p u ≠ 0 → ∃ t ∈ untouched x T p, u ∈ t := fun hu => by
    obtain ⟨t, ht⟩ := Finset.card_ne_zero.1 hu
    exact ⟨t, (Finset.mem_filter.1 ht).1, (Finset.mem_filter.1 ht).2⟩
  have typ : ∀ i, ∀ t ∈ untouched x T p, X i ∈ t → ∃ z, Out x T p X Y i z ∧ t = {X i, Y (i + 1), z} ∨
      Inn x T p X Y i z ∧ t = {X i, Y (i + 2), z} := by
    intro i t ht hi
    obtain ⟨i', z, hz⟩ := C.cases hp ht
    have : i = i' := C.oneX t ht i i' hi (by rcases hz with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp)
    subst this
    exact ⟨z, hz⟩
  -- index 0 has both types
  obtain ⟨O0, I0, hO0, hI0, all0⟩ : ∃ O0 I0, Out x T p X Y 0 O0 ∧ Inn x T p X Y 0 I0 ∧
      ∀ t ∈ untouched x T p, X 0 ∈ t → t = {X 0, Y 2, I0} ∨ t = {X 0, Y 1, O0} := by
    obtain ⟨t, t', n, e⟩ := Finset.card_eq_two.1 C.twice
    have ht := Finset.mem_filter.1 (e ▸ (by simp : t ∈ ({t, t'} : Finset _)))
    have ht' := Finset.mem_filter.1 (e ▸ (by simp : t' ∈ ({t, t'} : Finset _)))
    have all : ∀ s ∈ untouched x T p, X 0 ∈ s → s = t ∨ s = t' := fun s hs h0 => by
      have : s ∈ ({t, t'} : Finset _) := e ▸ Finset.mem_filter.2 ⟨hs, h0⟩
      simpa using this
    obtain ⟨z, ⟨o, ez⟩ | ⟨o, ez⟩⟩ := typ 0 t ht.1 ht.2 <;> obtain ⟨z', ⟨o', ez'⟩ | ⟨o', ez'⟩⟩ := typ 0 t' ht'.1 ht'.2
    · exact absurd (ext ht.1 ht'.1 0 (0 + 1) ht.2 (by rw [ez]; simp) ht'.2 (by rw [ez']; simp) o.2.1) n
    · exact ⟨z, z', o, o', fun s hs h0 => (all s hs h0).symm.imp (fun h => h.trans ez') fun h => h.trans ez⟩
    · exact ⟨z', z, o', o, fun s hs h0 => (all s hs h0).imp (fun h => h.trans ez) fun h => h.trans ez'⟩
    · exact absurd (ext ht.1 ht'.1 0 (0 + 2) ht.2 (by rw [ez]; simp) ht'.2 (by rw [ez']; simp) o.2.1) n
  have single : ∀ i, i ≠ 0 → ∃ z, (Out x T p X Y i z ∧ ∀ t ∈ untouched x T p, X i ∈ t → t = {X i, Y (i + 1), z}) ∨
      Inn x T p X Y i z ∧ ∀ t ∈ untouched x T p, X i ∈ t → t = {X i, Y (i + 2), z} := by
    intro i hi
    obtain ⟨t, e⟩ := Finset.card_eq_one.1 (C.once i hi)
    have ht := Finset.mem_filter.1 (e ▸ (by simp : t ∈ ({t} : Finset _)))
    have all : ∀ s ∈ untouched x T p, X i ∈ s → s = t := fun s hs h0 => by
      have : s ∈ ({t} : Finset _) := e ▸ Finset.mem_filter.2 ⟨hs, h0⟩
      simpa using this
    obtain ⟨z, ⟨o, ez⟩ | ⟨o, ez⟩⟩ := typ i t ht.1 ht.2
    · exact ⟨z, Or.inl ⟨o, fun s hs h => (all s hs h).trans ez⟩⟩
    · exact ⟨z, Or.inr ⟨o, fun s hs h => (all s hs h).trans ez⟩⟩
  obtain ⟨z1, hz1⟩ := single 1 (by decide)
  obtain ⟨z2, hz2⟩ := single 2 (by decide)
  obtain ⟨z3, hz3⟩ := single 3 (by decide)
  have idx : ∀ t ∈ untouched x T p, X 0 ∈ t ∨ X 1 ∈ t ∨ X 2 ∈ t ∨ X 3 ∈ t := by
    intro t ht
    obtain ⟨i, z, hz⟩ := C.cases hp ht
    have : X i ∈ t := by rcases hz with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> simp
    rcases four i with rfl | rfl | rfl | rfl <;> simp [this]
  have y1 : ∀ i z, ({X i, Y (i + 1), z} : Finset V) ∈ untouched x T p → ∀ j, Y j ∈ ({X i, Y (i + 1), z} : Finset V) → j = i + 1 :=
    fun i z ht j hj => C.oneY _ ht _ _ hj (by simp)
  have y2 : ∀ i z, ({X i, Y (i + 2), z} : Finset V) ∈ untouched x T p → ∀ j, Y j ∈ ({X i, Y (i + 2), z} : Finset V) → j = i + 2 :=
    fun i z ht j hj => C.oneY _ ht _ _ hj (by simp)
  -- `Y 0` and `Y 3` must occur
  obtain ⟨t, ht, yt⟩ := some (C.covY 0)
  obtain ⟨s, hs, ys⟩ := some (C.covY 3)
  have z0 : ¬(0 : ZMod 4) = 0 + 1 ∧ ¬(0 : ZMod 4) = 0 + 2 ∧ ¬(0 : ZMod 4) = 1 + 1 ∧ ¬(0 : ZMod 4) = 1 + 2 ∧ ¬(0 : ZMod 4) = 2 + 1 ∧
    ¬(0 : ZMod 4) = 3 + 2 ∧ ¬(3 : ZMod 4) = 0 + 1 ∧ ¬(3 : ZMod 4) = 0 + 2 ∧ ¬(3 : ZMod 4) = 1 + 1 ∧ ¬(3 : ZMod 4) = 2 + 2 ∧
    ¬(3 : ZMod 4) = 3 + 1 ∧ ¬(3 : ZMod 4) = 3 + 2 := by decide
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12⟩ := z0
  have Q0 : (∃ z, Out x T p X Y 3 z) ∨ ∃ z, Inn x T p X Y 2 z := by
    obtain ⟨i, z, ⟨o, rfl⟩ | ⟨o, rfl⟩⟩ := C.cases hp ht
    · have := y1 _ _ ht _ yt
      rcases four i with rfl | rfl | rfl | rfl
      · exact absurd this w1
      · exact absurd this w3
      · exact absurd this w5
      · exact Or.inl ⟨z, o⟩
    · have := y2 _ _ ht _ yt
      rcases four i with rfl | rfl | rfl | rfl
      · exact absurd this w2
      · exact absurd this w4
      · exact Or.inr ⟨z, o⟩
      · exact absurd this w6
  have Q3 : (∃ z, Out x T p X Y 2 z) ∨ ∃ z, Inn x T p X Y 1 z := by
    obtain ⟨i, z, ⟨o, rfl⟩ | ⟨o, rfl⟩⟩ := C.cases hp hs
    · have := y1 _ _ hs _ ys
      rcases four i with rfl | rfl | rfl | rfl
      · exact absurd this w7
      · exact absurd this w9
      · exact Or.inl ⟨z, o⟩
      · exact absurd this w11
    · have := y2 _ _ hs _ ys
      rcases four i with rfl | rfl | rfl | rfl
      · exact absurd this w8
      · exact Or.inr ⟨z, o⟩
      · exact absurd this w10
      · exact absurd this w12
  -- one index has one type
  have ne12 : ∀ i : ZMod 4, i + 1 ≠ i + 2 := by decide
  have excl : ∀ i z z', Out x T p X Y i z → (∀ t ∈ untouched x T p, X i ∈ t → t = {X i, Y (i + 1), z}) → ¬Inn x T p X Y i z' := by
    intro i z z' _ h o'
    have e := h _ o'.1 (by simp)
    exact ne12 i (y1 _ _ (e ▸ o'.1) (i + 2) (e ▸ by simp)).symm
  have excl' : ∀ i z z', Inn x T p X Y i z → (∀ t ∈ untouched x T p, X i ∈ t → t = {X i, Y (i + 2), z}) → ¬Out x T p X Y i z' := by
    intro i z z' _ h o'
    have e := h _ o'.1 (by simp)
    exact ne12 i (y2 _ _ (e ▸ o'.1) (i + 1) (e ▸ by simp))
  rcases hz1 with ⟨o1, a1⟩ | ⟨o1, a1⟩ <;> rcases hz2 with ⟨o2, a2⟩ | ⟨o2, a2⟩ <;> rcases hz3 with ⟨o3, a3⟩ | ⟨o3, a3⟩
  · -- outer 1, 2, 3
    refine ⟨b, k, k', X, Y, A, g, D, ![I0, I0, I0, I0], ![O0, z1, z2, z3], C, Or.inl ⟨hI0, hO0, o1, o2, o3, fun t ht => ?_⟩⟩
    rcases idx t ht with h | h | h | h
    · rcases all0 t ht h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (a1 t ht h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (a2 t ht h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (a3 t ht h))))
  · exfalso
    rcases Q0 with ⟨z, o⟩ | ⟨z, o⟩
    · exact excl' _ _ _ o3 a3 o
    · exact excl _ _ _ o2 a2 o
  · exfalso
    rcases Q3 with ⟨z, o⟩ | ⟨z, o⟩
    · exact excl' _ _ _ o2 a2 o
    · exact excl _ _ _ o1 a1 o
  · exfalso
    rcases Q3 with ⟨z, o⟩ | ⟨z, o⟩
    · exact excl' _ _ _ o2 a2 o
    · exact excl _ _ _ o1 a1 o
  · -- inner 1, outer 2, 3
    refine ⟨b, k, k', X, Y, A, g, D, ![I0, z1, I0, I0], ![O0, O0, z2, z3], C, Or.inr ⟨hI0, hO0, o1, o2, o3, fun t ht => ?_⟩⟩
    rcases idx t ht with h | h | h | h
    · rcases all0 t ht h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (a1 t ht h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (a2 t ht h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (a3 t ht h))))
  · exfalso
    rcases Q0 with ⟨z, o⟩ | ⟨z, o⟩
    · exact excl' _ _ _ o3 a3 o
    · exact excl _ _ _ o2 a2 o
  · -- inner 1, 2, outer 3: the mirror image of the last case but one
    refine ⟨-b, k', k, fun i => X (-i), fun j => Y (3 - j), fun i => A (-i), fun j => g (3 - j) * D, 1 / D, ![O0, z3, O0, O0], ![I0, I0, z2, z1],
      C.mirror, Or.inr ⟨mirror_inn.2 hO0, mirror_out.2 hI0, mirror_inn.2 o3, mirror_out.2 o2, mirror_out.2 o1, fun t ht => ?_⟩⟩
    rcases idx t ht with h | h | h | h
    · rcases all0 t ht h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (a1 t ht h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (a2 t ht h))))
    · exact Or.inr (Or.inr (Or.inl (a3 t ht h)))
  · -- inner 1, 2, 3: the mirror image of the first case
    refine ⟨-b, k', k, fun i => X (-i), fun j => Y (3 - j), fun i => A (-i), fun j => g (3 - j) * D, 1 / D, ![O0, O0, O0, O0], ![I0, z3, z2, z1],
      C.mirror, Or.inl ⟨mirror_inn.2 hO0, mirror_out.2 hI0, mirror_out.2 o3, mirror_out.2 o2, mirror_out.2 o1, fun t ht => ?_⟩⟩
    rcases idx t ht with h | h | h | h
    · rcases all0 t ht h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (a1 t ht h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (a2 t ht h))))
    · exact Or.inr (Or.inr (Or.inl (a3 t ht h)))

end Conf

end FifthNeighbour
