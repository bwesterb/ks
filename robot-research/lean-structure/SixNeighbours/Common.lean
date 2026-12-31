import SixNeighbours.Bounds

/-! Without any bound on the number of rays: the fifth horizontal does not meet the base with both repeated rays. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

set_option linter.unusedSectionVars false

namespace SixNeighbours

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}
variable {h h' k k' s I : V} {X Y O : ZMod 4 → V} {A : ZMod 4 → ℝ} {D : ℝ}

namespace Fig

/-- Rays of different kinds are different, and so are rays of one kind with different indices. -/
theorem different (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hp : p ≠ 0) :
    (∀ i j, X i = X j → i = j) ∧ (∀ i j, Y i = Y j → i = j) ∧ (∀ i j, X i ≠ Y j) ∧ (∀ i j, X i ≠ O j) ∧ (∀ i j, Y i ≠ O j) ∧
      (∀ i, X i ≠ I) ∧ (∀ i, Y i ≠ I) ∧ (∀ i, O i ≠ I) ∧ (∀ i, ¬Orth x s (X i)) ∧ ∀ i, ¬Orth x s (Y i) := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨y0, y1, y2, y3⟩, o0, o1, o2, o3⟩ := F.slopes
  have D0 := F.D0
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have b0 : 0 < 1 / A 0 := by positivity
  have b1 : 0 < 1 / A 1 := by positivity
  have b2 : 0 < 1 / A 2 := by positivity
  have b3 : 0 < 1 / A 3 := by positivity
  have h0 : 0 < (A 0 + 1 / A 0) / D := by positivity
  have h1 : 0 < (A 1 + 1 / A 1) / D := by positivity
  have h2 : 0 < (A 2 + 1 / A 2) / D := by positivity
  have h3 : 0 < (A 3 + 1 / A 3) / D := by positivity
  have d0 := mul_pos a0 D0
  have d1 := mul_pos a1 D0
  have d2 := mul_pos a2 D0
  have d3 := mul_pos a3 D0
  have hi : 0 < D * (A 0 + 1 / A 0) := by positivity
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := F.pick.ne hx
  have fX : ∀ i, ∃ g, (g = h ∨ g = h') ∧ Horizontal x p g ∧ Orth x g (X i) := by
    intro i
    rcases four i with rfl | rfl | rfl | rfl
    exacts [⟨h, Or.inl rfl, F.hor.1, F.footX.1⟩, ⟨h', Or.inr rfl, F.hor.2.1, F.footX.2.2.1⟩, ⟨h, Or.inl rfl, F.hor.1, F.footX.2.1⟩,
      ⟨h', Or.inr rfl, F.hor.2.1, F.footX.2.2.2⟩]
  have fY : ∀ i, ∃ g, (g = k ∨ g = k') ∧ Horizontal x p g ∧ Orth x g (Y i) := by
    intro i
    rcases four i with rfl | rfl | rfl | rfl
    exacts [⟨k, Or.inl rfl, F.hor.2.2.1, F.footY.1⟩, ⟨k', Or.inr rfl, F.hor.2.2.2, F.footY.2.2.1⟩, ⟨k, Or.inl rfl, F.hor.2.2.1, F.footY.2.1⟩,
      ⟨k', Or.inr rfl, F.hor.2.2.2, F.footY.2.2.2⟩]
  have hk' : h' ≠ k' := fun e => F.cross.2.1 (e ▸ F.mate.1)
  have ns : ∀ g, g = h ∨ g = h' ∨ g = k ∨ g = k' → g ≠ s := by
    rintro g (rfl | rfl | rfl | rfl)
    exacts [m3, m7, m6, m8]
  have sX : ∀ i, ¬Orth x s (X i) := by
    intro i o
    obtain ⟨g, hg, h1, h2⟩ := fX i
    exact ns g (hg.elim Or.inl fun e => Or.inr (Or.inl e)) (foot_unique hx hp (F.acX i) h1 F.hs h2 o)
  have sY : ∀ i, ¬Orth x s (Y i) := by
    intro i o
    obtain ⟨g, hg, h1, h2⟩ := fY i
    exact ns g (hg.elim (fun e => Or.inr (Or.inr (Or.inl e))) fun e => Or.inr (Or.inr (Or.inr e))) (foot_unique hx hp (F.acY i) h1 F.hs h2 o)
  have pr : ∀ {y y'}, y = y' → (slope p a b (x y)).1 = (slope p a b (x y')).1 ∧ (slope p a b (x y)).2 = (slope p a b (x y')).2 := by
    rintro y _ rfl; exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sX, sY⟩
  · intro i j e
    obtain ⟨e1, e2⟩ := pr e
    rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;> first
      | rfl
      | (exfalso; simp only [x0, x1, x2, x3] at e1 e2; linarith)
  · intro i j e
    obtain ⟨e1, e2⟩ := pr e
    rcases four i with rfl | rfl | rfl | rfl <;> rcases four j with rfl | rfl | rfl | rfl <;> first
      | rfl
      | (exfalso; simp only [y0, y1, y2, y3] at e1 e2; linarith)
  · intro i j e
    obtain ⟨g, hg, h1, h2⟩ := fX i
    obtain ⟨g', hg', h1', h2'⟩ := fY j
    have := foot_unique hx hp (F.acX i) h1 h1' h2 (e ▸ h2')
    subst this
    rcases hg with rfl | rfl <;> rcases hg' with e | e
    exacts [m9 e.symm, m2 e, m4 e.symm, hk' e]
  · intro i j e
    obtain ⟨g, hg, h1, h2⟩ := fX i
    have q := F.freeO j g h1 (e ▸ h2)
    exact ns g (hg.elim Or.inl fun e => Or.inr (Or.inl e)) q
  · intro i j e
    obtain ⟨g, hg, h1, h2⟩ := fY i
    have q := F.freeO j g h1 (e ▸ h2)
    exact ns g (hg.elim (fun e => Or.inr (Or.inr (Or.inl e))) fun e => Or.inr (Or.inr (Or.inr e))) q
  · intro i e
    obtain ⟨g, hg, h1, h2⟩ := fX i
    exact ns g (hg.elim Or.inl fun e => Or.inr (Or.inl e)) (F.freeI g h1 (e ▸ h2))
  · intro i e
    obtain ⟨g, hg, h1, h2⟩ := fY i
    exact ns g (hg.elim (fun e => Or.inr (Or.inr (Or.inl e))) fun e => Or.inr (Or.inr (Or.inr e))) (F.freeI g h1 (e ▸ h2))
  · intro i e
    obtain ⟨e1, e2⟩ := pr e
    rcases four i with rfl | rfl | rfl | rfl
    · simp only [o0, F.sI] at e1 e2; linarith
    · simp only [o1, F.sI] at e1 e2; linarith
    · simp only [o2, F.sI] at e1 e2; linarith
    · simp only [o3, F.sI] at e1 e2
      -- the same quadrant: `O 3` is on one side of the line of `Y 1`, `I` on the other
      have c1 : (A 3 + 1 / A 3) / D * D = A 3 + 1 / A 3 := by field_simp
      have c2 : A 0 * D = A 3 + 1 / A 3 := by rw [← c1]; congr 1; linarith
      nlinarith

/-- **Two different rays that occur twice, in one base `t`: then `s` meets no ray of `t`.**  No bound on the number of rays. -/
theorem common (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (hz : ∀ z ∈ usedRays x T p, ∀ z' ∈ usedRays x T p, Orth x s z → Orth x s z' → z = z') {t : Finset V} (ht : t ∈ untouched x T p)
    {u w y : V} (n : u ≠ w) (ut : u ∈ t) (wt : w ∈ t) (hu : mult x T p u = 2) (hw : mult x T p w = 2) (yt : y ∈ t) : ¬Orth x s y := by
  intro oy
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := F.different hx hp
  have uI : I ∈ usedRays x T p := Finset.mem_biUnion.2 ⟨_, F.memI, by simp⟩
  -- `s` meets an outer ray
  have ex : ∃ i, Orth x s (O i) := by
    by_contra! c
    exact F.none hx hT hp hB c
  obtain ⟨i, oi⟩ := ex
  have nI : ¬Orth x s I := fun o => d8 i (hz _ (F.used i) _ uI oi o)
  have form : ∀ t ∈ untouched x T p, t = {X 0, Y 2, I} ∨ ∃ i, t = {X i, Y (i + 1), O i} := by
    intro t ht
    rcases F.bases t ht with e | e | e | e | e
    exacts [Or.inl e, Or.inr ⟨0, e⟩, Or.inr ⟨1, e⟩, Or.inr ⟨2, e⟩, Or.inr ⟨3, e⟩]
  rcases form t ht with e | ⟨j, e⟩
  · rw [e] at yt
    simp only [Finset.mem_insert, Finset.mem_singleton] at yt
    rcases yt with rfl | rfl | rfl
    exacts [d9 _ oy, d10 _ oy, nI oy]
  have one_of : ∀ j : ZMod 4, j + 1 = 2 → j = 1 := by decide
  -- a second base with a ray of `t`
  have sec : ∀ e ∈ t, mult x T p e = 2 → (e = X j ∧ j = 0) ∨ e = Y (j + 1) ∧ j = 1 := by
    intro z zt mz
    have : ∃ t' ∈ untouched x T p, z ∈ t' ∧ t' ≠ t := by
      obtain ⟨t', ht', ne⟩ := Finset.exists_mem_ne (show 1 < mult x T p z by omega) t
      exact ⟨t', (Finset.mem_filter.1 ht').1, (Finset.mem_filter.1 ht').2, ne⟩
    obtain ⟨t', ht', zt', ne⟩ := this
    rw [e] at zt
    simp only [Finset.mem_insert, Finset.mem_singleton] at zt
    rcases form t' ht' with e' | ⟨j', e'⟩ <;> rw [e'] at zt' <;> simp only [Finset.mem_insert, Finset.mem_singleton] at zt' <;>
      rcases zt with rfl | rfl | rfl
    · rcases zt' with q | q | q
      exacts [Or.inl ⟨rfl, d1 _ _ q⟩, absurd q (d3 _ _), absurd q (d6 _)]
    · rcases zt' with q | q | q
      exacts [absurd q.symm (d3 _ _), Or.inr ⟨rfl, one_of _ (d2 _ _ q)⟩, absurd q (d7 _)]
    · rcases zt' with q | q | q
      exacts [absurd q.symm (d4 _ _), absurd q.symm (d5 _ _), absurd q (d8 _)]
    all_goals
      exfalso
      apply ne
      rw [e, e']
    · rcases zt' with q | q | q
      exacts [by rw [d1 _ _ q], absurd q (d3 _ _), absurd q (d4 _ _)]
    · rcases zt' with q | q | q
      exacts [absurd q.symm (d3 _ _), by rw [add_right_cancel (d2 _ _ q)], absurd q (d5 _ _)]
    · rcases zt' with q | q | q
      exacts [absurd q.symm (d4 _ _), absurd q.symm (d5 _ _), by rw [F.outer_inj q]]
  have z01 : (0 : ZMod 4) ≠ 1 := by decide
  rcases sec u ut hu with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases sec w wt hw with ⟨b1, b2⟩ | ⟨b1, b2⟩
  exacts [n (a1.trans b1.symm), z01 (a2.symm.trans b2), z01 (b2.symm.trans a2), n (a1.trans b1.symm)]

end Fig

end SixNeighbours
