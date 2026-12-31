import FifthNeighbour.Shape

/-! Section 2: formula (2), the three new right angles, formula (3); and the two completions for the four horizontals. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches

set_option linter.unusedSectionVars false

namespace FifthNeighbour

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}
variable {h h' k k' : V} {X Y : ZMod 4 → V} {A g : ZMod 4 → ℝ} {D : ℝ}

/-! ### Two unselected horizontals -/

/-- Four horizontals `g₁ ⟂ g₁'`, `g₂ ⟂ g₂'`, no others, no other right angles; `g₁'` and `g₂'` will be selected. -/
structure Pick (x : V → E) (p : E) (g₁ g₁' g₂ g₂' : V) : Prop where
  hor : Horizontal x p g₁ ∧ Horizontal x p g₁' ∧ Horizontal x p g₂ ∧ Horizontal x p g₂'
  mate : Orth x g₁ g₁' ∧ Orth x g₂ g₂'
  cross : ¬Orth x g₁ g₂ ∧ ¬Orth x g₁ g₂' ∧ ¬Orth x g₁' g₂ ∧ ¬Orth x g₁' g₂'
  only : ∀ s, Horizontal x p s → s = g₁ ∨ s = g₁' ∨ s = g₂ ∨ s = g₂'

namespace Pick
variable {g₁ g₁' g₂ g₂' : V}

theorem selects (P : Pick x p g₁ g₁' g₂ g₂') (hx : IsRays x) : Selects x p {g₁', g₂'} := by
  have self : ∀ s, ¬Orth x s s := fun s o => orth_ne hx o rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro s (rfl | rfl); exacts [P.hor.2.1, P.hor.2.2.2]
  · rintro s (rfl | rfl) s' (rfl | rfl) o
    exacts [self _ o, P.cross.2.2.2 o, P.cross.2.2.2 (osymm o), self _ o]
  · intro s s' hs hs' o
    rcases P.only s hs with rfl | rfl | rfl | rfl
    · rcases P.only s' hs' with rfl | rfl | rfl | rfl
      exacts [absurd o (self _), Or.inr (Or.inl rfl), absurd o P.cross.1, Or.inr (Or.inr rfl)]
    · exact Or.inl (Or.inl rfl)
    · rcases P.only s' hs' with rfl | rfl | rfl | rfl
      exacts [absurd (osymm o) P.cross.1, Or.inr (Or.inl rfl), absurd o (self _), Or.inr (Or.inr rfl)]
    · exact Or.inl (Or.inr rfl)

theorem free₁ (P : Pick x p g₁ g₁' g₂ g₂') (hx : IsRays x) : g₁ ∉ ({g₁', g₂'} : Set V) := by
  rintro (e | e)
  · exact orth_ne hx P.mate.1 e
  · exact P.cross.1 (by rw [e]; exact osymm P.mate.2)

theorem free₂ (P : Pick x p g₁ g₁' g₂ g₂') (hx : IsRays x) : g₂ ∉ ({g₁', g₂'} : Set V) := by
  rintro (e | e)
  · exact P.cross.1 (by rw [e]; exact P.mate.1)
  · exact orth_ne hx P.mate.2 e

theorem ne (P : Pick x p g₁ g₁' g₂ g₂') : g₂ ≠ g₁ := by
  rintro rfl; exact P.cross.2.1 P.mate.2

theorem two (P : Pick x p g₁ g₁' g₂ g₂') {s : V} (hs : Horizontal x p s) (n : s ∉ ({g₁', g₂'} : Set V)) : s = g₁ ∨ s = g₂ := by
  rcases P.only s hs with e | e | e | e
  exacts [Or.inl e, absurd (Or.inl e) n, Or.inr e, absurd (Or.inr e) n]

theorem compat (P : Pick x p g₁ g₁' g₂ g₂') (hx : IsRays x) (hp : p ≠ 0) {u : V} (hu : Active x p u)
    (o : Lonely x p u ∨ Orth x g₁ u ∨ Orth x g₂ u) : ∀ s ∈ ({g₁', g₂'} : Set V), ¬Orth x s u := by
  rcases o with o | o | o
  · exact fun s hs => o s ((P.selects hx).hor s hs)
  · exact compatible hx hp (P.selects hx) P.hor.1 (P.free₁ hx) hu o
  · exact compatible hx hp (P.selects hx) P.hor.2.2.1 (P.free₂ hx) hu o

end Pick

/-- A choice that meets every touched base misses an untouched one. -/
theorem stuck (hT : Bases x T) (hB : Blocks x T p) {c : Set V} (h1 : ∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0)
    (h2 : ∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p)
    (h3 : ∀ t, (orthGraph x).IsNClique 3 t → (∃ u ∈ t, Horizontal x p u) → ∃ u ∈ t, u ∈ c) :
    ∃ t ∈ untouched x T p, ∀ u ∈ t, u ∉ c := by
  obtain ⟨t, ht, hm⟩ := hB c h1 h2
  refine ⟨t, mem_untouched.2 ⟨ht, fun u hu h0 => ?_⟩, hm⟩
  obtain ⟨w, hw, hwc⟩ := h3 t (hT t ht) ⟨u, hu, h0⟩
  exact hm w hw hwc

/-- The sector choice for four horizontals: some untouched base avoids `C` and the chosen directions. -/
theorem sector_four {g₁ g₁' g₂ g₂' : V} (P : Pick x p g₁ g₁' g₂ g₂') (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0)
    (hB : Blocks x T p) (ax : Axes p a b) (e₁ e₂ : ℝ × ℝ) (n1 : e₁ ≠ 0) (n2 : e₂ ≠ 0) (d1 : dot (flat a b (x g₁)) e₁ = 0)
    (d2 : dot (flat a b (x g₂)) e₂ = 0) (d12 : 0 ≤ dot e₁ e₂) (C : Set V) (hC : ∀ u ∈ C, Active x p u ∧ Lonely x p u ∧
      0 ≤ dot (slope p a b (x u)) e₁ ∧ 0 ≤ dot (slope p a b (x u)) e₂) (hCC : ∀ u ∈ C, ∀ w ∈ C, ¬Orth x u w) :
    ∃ t ∈ untouched x T p, ∀ u ∈ t, u ∉ C ∧ (Active x p u → Orth x g₁ u → ¬0 < dot (slope p a b (x u)) e₁) ∧
      (Active x p u → Orth x g₂ u → ¬0 < dot (slope p a b (x u)) e₂) := by
  have s1 : ∀ e : ℝ × ℝ, 0 ≤ dot e e := fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  let d : V → ℝ × ℝ := fun s => if s = g₁ then e₁ else e₂
  have dd1 : d g₁ = e₁ := ite_eq_left rfl
  have dd2 : d g₂ = e₂ := ite_eq_right P.ne
  obtain ⟨c, h1, h2, h3, h4, h5⟩ := sector hx hp ax (P.selects hx) (C := C) d
    (by
      intro s hs n
      rcases P.two hs n with rfl | rfl
      · rw [dd1]; exact ⟨n1, d1⟩
      · rw [dd2]; exact ⟨n2, d2⟩)
    (by
      intro s s' hs n hs' n'
      rcases P.two hs n with rfl | rfl <;> rcases P.two hs' n' with rfl | rfl <;> simp only [dd1, dd2]
      exacts [s1 _, d12, by rw [dot_comm]; exact d12, s1 _])
    (fun u hu => (hC u hu).1) (fun u hu => P.compat hx hp (hC u hu).1 (Or.inl (hC u hu).2.1)) hCC
    (by
      intro u hu s hs n
      rcases P.two hs n with rfl | rfl
      · rw [dd1]; exact (hC u hu).2.2.1
      · rw [dd2]; exact (hC u hu).2.2.2)
  obtain ⟨t, ht, hm⟩ := stuck hT hB h1 h2 h5
  refine ⟨t, ht, fun u hu => ⟨fun q => hm u hu (h3 q), fun au o q => hm u hu ?_, fun au o q => hm u hu ?_⟩⟩
  · exact h4 u g₁ au P.hor.1 (P.free₁ hx) o (by rw [dd1]; exact q)
  · exact h4 u g₂ au P.hor.2.2.1 (P.free₂ hx) o (by rw [dd2]; exact q)

/-- The completion of section 3 for four horizontals: roots that meet all untouched bases lead to a conflict. -/
theorem roots_four {g₁ g₁' g₂ g₂' : V} (P : Pick x p g₁ g₁' g₂ g₂') (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0)
    (hB : Blocks x T p) (ax : Axes p a b) (e₁ e₂ : ℝ × ℝ) (n1 : e₁ ≠ 0) (n2 : e₂ ≠ 0) (d1 : dot (flat a b (x g₁)) e₁ = 0)
    (d2 : dot (flat a b (x g₂)) e₂ = 0) (Q : Set V)
    (hQ : ∀ u ∈ Q, Active x p u ∧ (Lonely x p u ∨ Orth x g₁ u ∨ Orth x g₂ u))
    (hm : ∀ t ∈ untouched x T p, ∃ u ∈ t, u ∈ Q) :
    ∃ u ∈ Q, ∃ w ∈ Q, ∃ y y', Orb e₁ e₂ (slope p a b (x u)) y ∧ Orb e₁ e₂ (slope p a b (x w)) y' ∧ dot y y' = -1 := by
  by_contra! con
  have hL : ∀ l ∈ activeLines x p a b {g₁', g₂'}, ∃ r : ℝ, r ≠ 0 ∧ (l = r • e₁ ∨ l = r • e₂) := by
    rintro l ⟨s, hs, n, rfl⟩
    have fn := flat_ne hx hp ax hs
    have go : ∀ e : ℝ × ℝ, e ≠ 0 → dot (flat a b (x s)) e = 0 → ∃ r : ℝ, r ≠ 0 ∧ normal (flat a b (x s)) = r • e := by
      intro e ne de
      obtain ⟨r, hr⟩ := on_normal fn de
      have r0 : r ≠ 0 := by rintro rfl; exact ne (by rw [hr, zero_smul])
      exact ⟨r⁻¹, inv_ne_zero r0, by rw [hr, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩
    rcases P.two hs n with rfl | rfl
    · obtain ⟨r, r0, hr⟩ := go e₁ n1 d1; exact ⟨r, r0, Or.inl hr⟩
    · obtain ⟨r, r0, hr⟩ := go e₂ n2 d2; exact ⟨r, r0, Or.inr hr⟩
  obtain ⟨c, h1, h2, -, h3, h4⟩ := completion hx hp ax (P.selects hx) (Q := Q) (fun u hu => (hQ u hu).1)
    (fun u hu => P.compat hx hp (hQ u hu).1 (hQ u hu).2) (by
      intro z w hz hw
      obtain ⟨_, ⟨u, hu, rfl⟩, o⟩ := reach_orb n1 n2 hL hz
      obtain ⟨_, ⟨u', hu', rfl⟩, o'⟩ := reach_orb n1 n2 hL hw
      exact con u hu u' hu' _ _ o o')
  obtain ⟨t, ht, hn⟩ := stuck hT hB h1 h2 h4
  obtain ⟨u, hu, hq⟩ := hm t ht
  exact hn u hu (h3 hq)

namespace Conf

theorem crossed (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) :
    ¬Orth x h k ∧ ¬Orth x h k' ∧ ¬Orth x h' k ∧ ¬Orth x h' k' := by
  obtain ⟨r, r0, e⟩ := C.fh
  obtain ⟨r', r0', e'⟩ := C.fh'
  obtain ⟨s, s0, f⟩ := C.fk
  obtain ⟨s', s0', f'⟩ := C.fk'
  have D0 := C.D0.ne'
  rw [flat_flat hp C.ax C.hor.1, flat_flat hp C.ax C.hor.1, flat_flat hp C.ax C.hor.2.1, flat_flat hp C.ax C.hor.2.1, e, e', f, f']
  simp only [dot]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [r0, r0', s0, s0', D0]

theorem pick (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) : Pick x p h h' k k' :=
  ⟨C.hor, C.mate, C.crossed hp, C.only⟩

theorem pick' (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) : Pick x p h' h k' k := by
  obtain ⟨c1, c2, c3, c4⟩ := C.crossed hp
  exact ⟨⟨C.hor.2.1, C.hor.1, C.hor.2.2.2, C.hor.2.2.1⟩, ⟨osymm C.mate.1, osymm C.mate.2⟩, ⟨c4, c3, c2, c1⟩,
    fun s hs => by rcases C.only s hs with e | e | e | e <;> simp [e]⟩

theorem pick_mixed (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) : Pick x p h h' k' k := by
  obtain ⟨c1, c2, c3, c4⟩ := C.crossed hp
  exact ⟨⟨C.hor.1, C.hor.2.1, C.hor.2.2.2, C.hor.2.2.1⟩, ⟨C.mate.1, osymm C.mate.2⟩, ⟨c2, c1, c4, c3⟩,
    fun s hs => by rcases C.only s hs with e | e | e | e <;> simp [e]⟩

/-- Which horizontal is perpendicular to which ray of the two groups. -/
theorem feet (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) :
    (Orth x h (X 0) ∧ Orth x h (X 2) ∧ Orth x h' (X 1) ∧ Orth x h' (X 3)) ∧
      Orth x k (Y 0) ∧ Orth x k (Y 2) ∧ Orth x k' (Y 1) ∧ Orth x k' (Y 3) := by
  obtain ⟨r, r0, e⟩ := C.fh
  obtain ⟨r', r0', e'⟩ := C.fh'
  obtain ⟨s, s0, f⟩ := C.fk
  obtain ⟨s', s0', f'⟩ := C.fk'
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [flat_iff hp C.ax C.hor.1 (C.acX _), e, C.sX, rot0]; simp [dot]
  · rw [flat_iff hp C.ax C.hor.1 (C.acX _), e, C.sX, rot2]; simp [dot]
  · rw [flat_iff hp C.ax C.hor.2.1 (C.acX _), e', C.sX, rot1]; simp [dot]
  · rw [flat_iff hp C.ax C.hor.2.1 (C.acX _), e', C.sX, rot3]; simp [dot]
  · rw [flat_iff hp C.ax C.hor.2.2.1 (C.acY _), f, C.sY, rot0]; simp only [dot]; ring
  · rw [flat_iff hp C.ax C.hor.2.2.1 (C.acY _), f, C.sY, rot2]; simp only [dot]; ring
  · rw [flat_iff hp C.ax C.hor.2.2.2 (C.acY _), f', C.sY, rot1]; simp only [dot]; ring
  · rw [flat_iff hp C.ax C.hor.2.2.2 (C.acY _), f', C.sY, rot3]; simp only [dot]; ring

/-- The directions of the lines. -/
theorem lines (C : Conf x T p a b h h' k k' X Y A g D) : (∀ c, dot (flat a b (x h)) (c, 0) = 0) ∧
    (∀ c, dot (flat a b (x h')) (0, c) = 0) ∧ (∀ c, dot (flat a b (x k)) (c * D, c) = 0) ∧
    ∀ c, dot (flat a b (x k')) (-c, c * D) = 0 := by
  obtain ⟨r, r0, e⟩ := C.fh
  obtain ⟨r', r0', e'⟩ := C.fh'
  obtain ⟨s, s0, f⟩ := C.fk
  obtain ⟨s', s0', f'⟩ := C.fk'
  rw [e, e', f, f']
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_⟩ <;> simp only [dot] <;> ring

/-- **Formulas (1) and (2)** for an outer base. -/
theorem out_slope (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) {i : ZMod 4} {z : V} (o : Out x T p X Y i z) :
    g (i + 1) = A i ∧ ∃ H, 0 < H ∧ D * H = A i + 1 / A i ∧ slope p a b (x z) = rot i (-A i, -H) := by
  obtain ⟨-, o1, o2, o3, -, ac⟩ := o
  have ne12 : ∀ i : ZMod 4, i + 1 ≠ i + 2 := by decide
  obtain ⟨-, gA⟩ := (C.pair_dot hp o1).resolve_right fun e => ne12 i e.1
  have A0 := C.A0 i
  have D0 := C.D0
  refine ⟨gA, (A i + 1 / A i) / D, by positivity, by field_simp, ?_⟩
  have e2 := (orth_iff hp C.ax (C.acX i) ac).1 o2
  have e3 := (orth_iff hp C.ax (C.acY _) ac).1 o3
  rw [C.sX] at e2
  rw [C.sY, gA] at e3
  generalize slope p a b (x z) = s at *
  obtain ⟨c, d⟩ := s
  generalize A i = α at *
  rcases four i with rfl | rfl | rfl | rfl
  · rw [rot0] at e2
    rw [show (0 + 1 : ZMod 4) = 1 from rfl, rot1] at e3
    simp only [dot] at e2 e3
    have q : c = -α := by field_simp at e2; linarith
    subst q; rw [rot0]; congr 1; field_simp; field_simp at e3; linarith
  · rw [rot1] at e2
    rw [show (1 + 1 : ZMod 4) = 2 from rfl, rot2] at e3
    simp only [dot] at e2 e3
    have q : d = -α := by field_simp at e2; linarith
    subst q; rw [rot1]; congr 1; field_simp; field_simp at e3; linarith
  · rw [rot2] at e2
    rw [show (2 + 1 : ZMod 4) = 3 from rfl, rot3] at e3
    simp only [dot] at e2 e3
    have q : c = α := by field_simp at e2; linarith
    subst q; rw [rot2]; simp only [neg_neg]; congr 1; field_simp; field_simp at e3; linarith
  · rw [rot3] at e2
    rw [show (3 + 1 : ZMod 4) = 0 from rfl, rot0] at e3
    simp only [dot] at e2 e3
    have q : d = α := by field_simp at e2; linarith
    subst q; rw [rot3]; simp only [neg_neg]; congr 1; field_simp; field_simp at e3; linarith

/-- **Formulas (1) and (2)** for an inner base. -/
theorem inn_slope (C : Conf x T p a b h h' k k' X Y A g D) (hp : p ≠ 0) {i : ZMod 4} {z : V} (o : Inn x T p X Y i z) :
    g (i + 2) * D = A i ∧ slope p a b (x z) = rot i (-A i, D * (A i + 1 / A i)) := by
  obtain ⟨-, o1, o2, o3, -, ac⟩ := o
  have ne12 : ∀ i : ZMod 4, i + 2 ≠ i + 1 := by decide
  obtain ⟨-, gA⟩ := (C.pair_dot hp o1).resolve_left fun e => ne12 i e.1
  have A0 := C.A0 i
  have D0 := C.D0
  refine ⟨gA, ?_⟩
  have gA' : g (i + 2) = A i / D := by rw [eq_div_iff D0.ne']; exact gA
  have e2 := (orth_iff hp C.ax (C.acX i) ac).1 o2
  have e3 := (orth_iff hp C.ax (C.acY _) ac).1 o3
  rw [C.sX] at e2
  rw [C.sY, gA, gA'] at e3
  generalize slope p a b (x z) = s at *
  obtain ⟨c, d⟩ := s
  generalize A i = α at *
  rcases four i with rfl | rfl | rfl | rfl
  · rw [rot0] at e2
    rw [show (0 + 2 : ZMod 4) = 2 from rfl, rot2] at e3
    simp only [dot] at e2 e3
    have q : c = -α := by field_simp at e2; linarith
    subst q; rw [rot0]; congr 1; field_simp; field_simp at e3; linarith
  · rw [rot1] at e2
    rw [show (1 + 2 : ZMod 4) = 3 from rfl, rot3] at e3
    simp only [dot] at e2 e3
    have q : d = -α := by field_simp at e2; linarith
    subst q; rw [rot1]; congr 1; field_simp; field_simp at e3; linarith
  · rw [rot2] at e2
    rw [show (2 + 2 : ZMod 4) = 0 from rfl, rot0] at e3
    simp only [dot] at e2 e3
    have q : c = α := by field_simp at e2; linarith
    subst q; rw [rot2]; simp only [neg_neg]; congr 1; field_simp; field_simp at e3; linarith
  · rw [rot3] at e2
    rw [show (3 + 2 : ZMod 4) = 1 from rfl, rot1] at e3
    simp only [dot] at e2 e3
    have q : d = α := by field_simp at e2; linarith
    subst q; rw [rot3]; simp only [neg_neg]; congr 1; field_simp; field_simp at e3; linarith

end Conf

end FifthNeighbour
