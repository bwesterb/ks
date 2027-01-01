import StarFilling.Normal
import StarFilling.Octants

/-! # Four rays never miss exactly one base (064m, sections 1, 3, 4) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays

namespace StarFilling

attribute [local irreducible] R

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

theorem isym {p q : V} (h : ⟪x p, x q⟫_ℝ = 0) : ⟪x q, x p⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

theorem isym' {p q : V} (h : ⟪x p, x q⟫_ℝ ≠ 0) : ⟪x q, x p⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact h

/-- A blocker that is alone at its axis has a witness (064m, section 1). -/
theorem single_witness (hs : System x F) {t₀ : Finset V} {e A : V} {S : Set V} (hS : NoRightAngle x S) (he : e ∈ t₀)
    (hit : ∀ t ∈ F, t ≠ t₀ → Hits S t) (hA : ⟪x A, x e⟫_ℝ = 0) (only : ∀ s ∈ S, s ≠ A → ⟪x s, x e⟫_ℝ ≠ 0) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ A ∧ q ≠ A ∧ p ≠ q ∧ R x A p q := by
  have k1 : NoRightAngle x ({s | s ∈ S ∧ s ≠ A} ∪ {e}) := by
    rintro a (ha | ha) b (hb | hb) n
    · exact hS a ha.1 b hb.1 n
    · rw [Set.mem_singleton_iff.1 hb]; exact only a ha.1 ha.2
    · rw [Set.mem_singleton_iff.1 ha]; exact isym' (only b hb.1 hb.2)
    · exact absurd ((Set.mem_singleton_iff.1 ha).trans (Set.mem_singleton_iff.1 hb).symm) n
  have k2 : ∀ g ∈ ({e} : Set V), ⟪x A, x g⟫_ℝ = 0 := by
    intro g hg; rw [Set.mem_singleton_iff.1 hg]; exact hA
  have k3 : ∀ t ∈ F, A ∉ t → Hits ({s | s ∈ S ∧ s ≠ A} ∪ {e}) t := by
    intro t ht At
    by_cases tt : t = t₀
    · exact ⟨e, tt ▸ he, Or.inr rfl⟩
    · obtain ⟨s, st, hs'⟩ := hit t ht tt
      exact ⟨s, st, Or.inl ⟨hs', fun h => At (h ▸ st)⟩⟩
  obtain ⟨p, hp, q, hq, n, r⟩ := one_change hs k1 k2 k3 fun k hk => hk.2
  exact ⟨p, hp.1, q, hq.1, hp.2, hq.2, n, r⟩

/-- What a filling of the stars at `A`, `B` that keeps `C`, `D` and an axis proves. -/
theorem close_up (hs : System x F) {t₀ : Finset V} {A B C D e : V} (he : e ∈ t₀)
    (hit : ∀ t ∈ F, t ≠ t₀ → A ∈ t ∨ B ∈ t ∨ C ∈ t ∨ D ∈ t) {s : Set V} (hC : C ∈ s) (hD : D ∈ s) (hes : e ∈ s) (fs : NoRightAngle x s)
    (fill : ∀ t, IsBase x t → A ∈ t ∨ B ∈ t → Hits s t) : False := by
  obtain ⟨t, ht, hm⟩ := hs.uncol s fs
  by_cases tt : t = t₀
  · exact hm e (tt ▸ he) hes
  rcases hit t ht tt with h | h | h | h
  · obtain ⟨a, ha, ha'⟩ := fill t (hs.base t ht) (Or.inl h); exact hm a ha ha'
  · obtain ⟨a, ha, ha'⟩ := fill t (hs.base t ht) (Or.inr h); exact hm a ha ha'
  · exact hm C h hC
  · exact hm D h hD

/-- Four rays, pairwise different and not at right angles. -/
structure Quad (x : V → E) (A B C D : V) : Prop where
  AB : A ≠ B
  AC : A ≠ C
  AD : A ≠ D
  BC : B ≠ C
  BD : B ≠ D
  CD : C ≠ D
  ab : ⟪x A, x B⟫_ℝ ≠ 0
  ac : ⟪x A, x C⟫_ℝ ≠ 0
  ad : ⟪x A, x D⟫_ℝ ≠ 0
  bc : ⟪x B, x C⟫_ℝ ≠ 0
  bd : ⟪x B, x D⟫_ℝ ≠ 0
  cd : ⟪x C, x D⟫_ℝ ≠ 0

theorem Quad.swapBC {A B C D : V} (q : Quad x A B C D) : Quad x A C B D :=
  ⟨q.AC, q.AB, q.AD, q.BC.symm, q.CD, q.BD, q.ac, q.ab, q.ad, isym' q.bc, q.cd, q.bd⟩
theorem Quad.swapAB {A B C D : V} (q : Quad x A B C D) : Quad x B A C D :=
  ⟨q.AB.symm, q.BC, q.BD, q.AC, q.AD, q.CD, isym' q.ab, q.bc, q.bd, q.ac, q.ad, q.cd⟩
theorem Quad.swapCD {A B C D : V} (q : Quad x A B C D) : Quad x A B D C :=
  ⟨q.AB, q.AD, q.AC, q.BD, q.BC, q.CD.symm, q.ab, q.ad, q.ac, q.bd, q.bc, isym' q.cd⟩

/-- `D` in the coordinates of `normal`, if `R(B,A,D)`. -/
theorem second_coordinate {y : V → E} {A B D : V} {b : ℝ} (hb : 0 < b) (yA : y A = !₂[1, 0, 0]) (yB : y B = !₂[1, b, 0]) (D0 : y D 0 = 1)
    (r : R y B A D) : y D = !₂[1, b, y D 2] := by
  unfold R at r
  rw [yA, yB, inner_eq, inner_eq, inner_eq, inner_eq] at r
  simp [D0] at r
  have : y D 1 = b := (r.resolve_right hb.ne').symm
  conv_lhs => rw [eta (y D), D0, this]

/-- Filling after `R(A,B,C)`, `R(B,A,D)` and a third right angle; `G` is empty or an axis of a missed base. -/
theorem three_fill_first (hx : IsRays x) {A B C D : V} (q : Quad x A B C D) (r1 : R x A B C) (r2 : R x B A D)
    (r3 : (R x C A D ∧ ⟪x B, x B⟫_ℝ * ⟪x A, x C⟫_ℝ ^ 2 ≤ ⟪x C, x C⟫_ℝ * ⟪x A, x B⟫_ℝ ^ 2) ∨ R x C B D)
    {G : Set V} (one : ∀ g ∈ G, ∀ g' ∈ G, g = g') (hG : ∀ g ∈ G, ⟪x A, x g⟫_ℝ = 0 ∧ ⟪x g, x C⟫_ℝ ≠ 0 ∧ R x g B C) :
    ∃ s : Set V, {C, D} ∪ G ⊆ s ∧ NoRightAngle x s ∧ A ∉ s ∧ B ∉ s ∧ ∀ t, IsBase x t → A ∈ t ∨ B ∈ t → Hits s t := by
  obtain ⟨y, l, b, c, sm, hb, hc, yA, yB, yC, y1, y2⟩ := normal hx q.ab q.ac q.AB q.AC r1
  have hy := sm.rays hx
  have yD := second_coordinate hb yA yB (y1 D q.ad) (sm.R.2 r2)
  generalize y D 2 = d at yD
  have four : b ^ 2 < (1 + b ^ 2) * (c * d) := by
    rcases r3 with ⟨r3, le⟩ | r3
    · have r3 := sm.R.2 r3
      unfold R at r3
      rw [yA, yC, yD] at r3; simp only [inner_eq] at r3; simp at r3
      have dc : d = c := (r3.resolve_right hc.ne').symm
      have h2 : (1 + b * b) ≤ (1 + c * c) := by
        have e1 := sm.inner B B; have e2 := sm.inner A C; have e3 := sm.inner C C; have e4 := sm.inner A B
        have h3 : ⟪y B, y B⟫_ℝ * ⟪y A, y C⟫_ℝ ^ 2 ≤ ⟪y C, y C⟫_ℝ * ⟪y A, y B⟫_ℝ ^ 2 := by
          rw [e1, e2, e3, e4]
          have := mul_le_mul_of_nonneg_left le (sq_nonneg (l A * l B * l C))
          nlinarith
        rw [yA, yB, yC] at h3; simp only [inner_eq] at h3; simpa using h3
      rw [dc]; nlinarith [mul_pos hb hb, mul_pos hc hc]
    · have r3 := sm.R.2 r3
      unfold R at r3
      rw [yB, yC, yD] at r3; simp only [inner_eq] at r3; simp at r3
      have : c * d = (1 + c * c) * (1 + b * b) - 1 := by linarith
      rw [this]; nlinarith [mul_pos hb hb, mul_pos hc hc, mul_pos (mul_pos hb hb) (mul_pos hc hc)]
  have hd : 0 < d := by
    have : 0 < (1 + b ^ 2) * (c * d) := by nlinarith [mul_pos hb hb]
    exact pos_of_mul_pos_right (pos_of_mul_pos_right this (by positivity)) hc.le
  obtain ⟨s, h1, h2, h3, h4, h5⟩ := first_filling hy hb hc hd yA yB yC yD four (G := G) (by
    intro g hg
    obtain ⟨g1, g2, g3⟩ := hG g hg
    obtain ⟨z0, z2⟩ := y2 g g1 g2
    refine ⟨z0, z2, ?_⟩
    have r := sm.R.2 g3
    unfold R at r
    rw [yB, yC] at r; simp only [inner_eq, z0, z2] at r; simp at r
    linarith) one
  exact ⟨s, h1, sm.noRight.1 h2, h3, h4, fun t ht h => h5 t (sm.base.2 ht) h⟩

/-- **The filling of 064m, section 3.**  `R(A,B,C)`, `R(B,A,D)` and `R(C,A,D)` or `R(C,B,D)`: for `X = B` or `X = C` the stars at `A` and `X` can be
filled, keeping the other two rays and (if `G` is not empty) one axis blocked by `A` only. -/
theorem three_fill (hx : IsRays x) {A B C D : V} (q : Quad x A B C D) (r1 : R x A B C) (r2 : R x B A D) (r3 : R x C A D ∨ R x C B D)
    {G : Set V} (one : ∀ g ∈ G, ∀ g' ∈ G, g = g') (hG : ∀ g ∈ G, ⟪x A, x g⟫_ℝ = 0 ∧ ⟪x g, x C⟫_ℝ ≠ 0 ∧ ⟪x g, x B⟫_ℝ ≠ 0 ∧ R x g B C) :
    ∃ X Y, ((X = B ∧ Y = C) ∨ (X = C ∧ Y = B)) ∧ ∃ s : Set V, {Y, D} ∪ G ⊆ s ∧ NoRightAngle x s ∧ A ∉ s ∧ X ∉ s ∧
      ∀ t, IsBase x t → A ∈ t ∨ X ∈ t → Hits s t := by
  rcases r3 with r3 | r3
  · rcases le_total (⟪x B, x B⟫_ℝ * ⟪x A, x C⟫_ℝ ^ 2) (⟪x C, x C⟫_ℝ * ⟪x A, x B⟫_ℝ ^ 2) with h | h
    · exact ⟨B, C, Or.inl ⟨rfl, rfl⟩, three_fill_first hx q r1 r2 (Or.inl ⟨r3, h⟩) one fun g hg => ⟨(hG g hg).1, (hG g hg).2.1, (hG g hg).2.2.2⟩⟩
    · exact ⟨C, B, Or.inr ⟨rfl, rfl⟩, three_fill_first hx q.swapBC r1.symm r3 (Or.inl ⟨r2, h⟩) one fun g hg =>
        ⟨(hG g hg).1, (hG g hg).2.2.1, (hG g hg).2.2.2.symm⟩⟩
  · exact ⟨B, C, Or.inl ⟨rfl, rfl⟩, three_fill_first hx q r1 r2 (Or.inr r3) one fun g hg => ⟨(hG g hg).1, (hG g hg).2.1, (hG g hg).2.2.2⟩⟩

/-- Three witnesses for three rays `A, B, C` and a fourth `D`: after a change of names `R(A,B,C)`, `R(B,A,D)` and `R(C,A,D)` or `R(C,B,D)`. -/
theorem name_witnesses (hx : IsRays x) {A B C D : V} (q : Quad x A B C D)
    (wA : R x A B C ∨ R x A B D ∨ R x A C D) (wB : R x B A C ∨ R x B A D ∨ R x B C D) (wC : R x C A B ∨ R x C A D ∨ R x C B D) :
    ∃ P Q T, Quad x P Q T D ∧ R x P Q T ∧ R x Q P D ∧ (R x T P D ∨ R x T Q D) ∧
      ((P = A ∧ (Q = B ∧ T = C ∨ Q = C ∧ T = B)) ∨ (P = B ∧ (Q = A ∧ T = C ∨ Q = C ∧ T = A)) ∨ (P = C ∧ (Q = A ∧ T = B ∨ Q = B ∧ T = A))) := by
  have step : ∀ P Q T, Quad x P Q T D → R x P Q T → (R x Q P T ∨ R x Q P D ∨ R x Q T D) → (R x T P Q ∨ R x T P D ∨ R x T Q D) →
      (R x Q P D ∧ (R x T P D ∨ R x T Q D)) ∨ (R x T P D ∧ (R x Q P D ∨ R x Q T D)) := by
    intro P Q T q r rQ rT
    have h1 : ¬R x Q P T := fun h => r.unique hx q.AB q.ac q.bc h
    have h2 : ¬R x T P Q := fun h => r.symm.unique hx q.AC q.ab (isym' q.bc) h
    have h3 : R x Q T D → ¬R x T Q D := fun h h' => h.unique hx q.BC q.bd q.cd h'
    tauto
  by_cases a : R x A B C
  · rcases step A B C q a wB wC with h | h
    · exact ⟨A, B, C, q, a, h.1, h.2, Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
    · exact ⟨A, C, B, q.swapBC, a.symm, h.1, h.2, Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩⟩
  by_cases b : R x B A C
  · rcases step B A C q.swapAB b wA (wC.imp R.symm Or.symm) with h | h
    · exact ⟨B, A, C, q.swapAB, b, h.1, h.2, Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · exact ⟨B, C, A, q.swapAB.swapBC, b.symm, h.1, h.2, Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩
  by_cases c : R x C A B
  · have q' : Quad x C A B D := q.swapBC.swapAB
    rcases step C A B q' c (wA.imp R.symm Or.symm) (wB.imp R.symm Or.symm) with h | h
    · exact ⟨C, A, B, q', c, h.1, h.2, Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)⟩
    · exact ⟨C, B, A, q'.swapBC, c.symm, h.1, h.2, Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)⟩
  -- otherwise each uses `D` and the squared cosines with `D` decrease along a cycle
  exfalso
  have pA := self_pos hx A; have pB := self_pos hx B; have pC := self_pos hx C
  have dec : ∀ {P Q : V}, P ≠ Q → ⟪x P, x D⟫_ℝ ≠ 0 → 0 < ⟪x P, x P⟫_ℝ → 0 < ⟪x Q, x Q⟫_ℝ → R x P Q D →
      ⟪x Q, x D⟫_ℝ ^ 2 / ⟪x Q, x Q⟫_ℝ < ⟪x P, x D⟫_ℝ ^ 2 / ⟪x P, x P⟫_ℝ := by
    intro P Q n o p1 p2 r
    have := r.symm.smaller hx n o
    rw [real_inner_comm] at this
    rw [div_lt_div_iff₀ p2 p1]; exact this
  rcases wA.resolve_left a with h1 | h1 <;> rcases wB.resolve_left b with h2 | h2 <;> rcases wC.resolve_left c with h3 | h3
  · linarith [dec q.AB q.ad pA pB h1, dec q.AB.symm q.bd pB pA h2]
  · linarith [dec q.AB q.ad pA pB h1, dec q.AB.symm q.bd pB pA h2]
  · linarith [dec q.AB q.ad pA pB h1, dec q.BC q.bd pB pC h2, dec q.AC.symm q.cd pC pA h3]
  · linarith [dec q.BC q.bd pB pC h2, dec q.BC.symm q.cd pC pB h3]
  · linarith [dec q.AC q.ad pA pC h1, dec q.AC.symm q.cd pC pA h3]
  · linarith [dec q.AC q.ad pA pC h1, dec q.BC.symm q.cd pC pB h3, dec q.AB.symm q.bd pB pA h2]
  · linarith [dec q.AC q.ad pA pC h1, dec q.AC.symm q.cd pC pA h3]
  · linarith [dec q.BC q.bd pB pC h2, dec q.BC.symm q.cd pC pB h3]

/-- The missed base `e, f, g`. -/
structure Miss (x : V → E) (t₀ : Finset V) (e f g : V) : Prop where
  ax : Axes x e f g
  he : e ∈ t₀
  hf : f ∈ t₀
  hg : g ∈ t₀

/-- **Three different single blockers** (064m, section 3). -/
theorem three_single (hs : System x F) {t₀ : Finset V} {e f g A B C D : V} (m : Miss x t₀ e f g) (q : Quad x A B C D)
    (hit : ∀ t ∈ F, t ≠ t₀ → A ∈ t ∨ B ∈ t ∨ C ∈ t ∨ D ∈ t)
    (Ae : ⟪x A, x e⟫_ℝ = 0) (Af : ⟪x A, x f⟫_ℝ ≠ 0) (Ag : ⟪x A, x g⟫_ℝ ≠ 0) (Be : ⟪x B, x e⟫_ℝ ≠ 0) (Bf : ⟪x B, x f⟫_ℝ = 0) (Bg : ⟪x B, x g⟫_ℝ ≠ 0)
    (Ce : ⟪x C, x e⟫_ℝ ≠ 0) (Cf : ⟪x C, x f⟫_ℝ ≠ 0) (Cg : ⟪x C, x g⟫_ℝ = 0)
    (wA : R x A B C ∨ R x A B D ∨ R x A C D) (wB : R x B A C ∨ R x B A D ∨ R x B C D) (wC : R x C A B ∨ R x C A D ∨ R x C B D)
    (De : ⟪x D, x e⟫_ℝ ≠ 0) (Df : ⟪x D, x f⟫_ℝ ≠ 0) (Dg : ⟪x D, x g⟫_ℝ ≠ 0) : False := by
  have hx := hs.rays
  have main : ∀ {P Q T e f g : V}, Miss x t₀ e f g → Quad x P Q T D → R x P Q T → R x Q P D → (R x T P D ∨ R x T Q D) →
      (∀ t ∈ F, t ≠ t₀ → P ∈ t ∨ Q ∈ t ∨ T ∈ t ∨ D ∈ t) → ⟪x P, x e⟫_ℝ = 0 → ⟪x Q, x e⟫_ℝ ≠ 0 → ⟪x T, x e⟫_ℝ ≠ 0 → ⟪x Q, x f⟫_ℝ = 0 → ⟪x T, x g⟫_ℝ = 0 → False := by
    intro P Q T e f g m q r1 r2 r3 hit Pe Qe Te Qf Tg
    have re : R x e Q T := R_of_blocked hx m.ax.ef m.ax.eg m.ax.fg Qf Tg
    obtain ⟨X, Y, hXY, s, h1, h2, -, -, h5⟩ := three_fill hx q r1 r2 r3 (G := {e}) (by rintro _ rfl _ rfl; rfl)
      (by rintro _ rfl; exact ⟨Pe, isym' Te, isym' Qe, re⟩)
    refine close_up hs m.he (A := P) (B := X) (C := Y) (D := D) ?_ (h1 (Or.inl (by simp))) (h1 (Or.inl (by simp))) (h1 (Or.inr rfl)) h2 h5
    intro t ht tt
    rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hit t ht tt
    · rcases hit t ht tt with h | h | h | h <;> simp [h]
  obtain ⟨P, Q, T, q', r1, r2, r3, names⟩ := name_witnesses hx q wA wB wC
  have hit2 : ∀ t ∈ F, t ≠ t₀ → P ∈ t ∨ Q ∈ t ∨ T ∈ t ∨ D ∈ t := by
    intro t ht tt
    have := hit t ht tt
    clear wA wB wC r1 r2 r3
    rcases names with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rcases this with h | h | h | h <;> simp [h]
  have ax := m.ax
  have m' : ∀ {a b c : V}, Axes x a b c → a ∈ t₀ → b ∈ t₀ → c ∈ t₀ → Miss x t₀ a b c := fun h h1 h2 h3 => ⟨h, h1, h2, h3⟩
  rcases names with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact main m q' r1 r2 r3 hit2 Ae Be Ce Bf Cg
  · exact main (m' ax.swap m.he m.hg m.hf) q' r1 r2 r3 hit2 Ae Ce Be Cg Bf
  · exact main (m' ⟨hx, isym ax.ef, ax.fg, ax.eg⟩ m.hf m.he m.hg) q' r1 r2 r3 hit2 Bf Af Cf Ae Cg
  · exact main (m' ⟨hx, ax.fg, isym ax.ef, isym ax.eg⟩ m.hf m.hg m.he) q' r1 r2 r3 hit2 Bf Cf Af Cg Ae
  · exact main (m' ⟨hx, isym ax.eg, isym ax.fg, ax.ef⟩ m.hg m.he m.hf) q' r1 r2 r3 hit2 Cg Ag Bg Ae Bf
  · exact main (m' ⟨hx, isym ax.fg, isym ax.eg, isym ax.ef⟩ m.hg m.hf m.he) q' r1 r2 r3 hit2 Cg Bg Ag Bf Ae

/-- Section 4, the case `R(A,B,C)`, `R(B,A,D)`: the filling of section 3 again. -/
theorem double_first (hs : System x F) {t₀ : Finset V} {e f g A B C D : V} (m : Miss x t₀ e f g) (q : Quad x A B C D)
    (hit : ∀ t ∈ F, t ≠ t₀ → A ∈ t ∨ B ∈ t ∨ C ∈ t ∨ D ∈ t)
    (Ae : ⟪x A, x e⟫_ℝ = 0) (Bf : ⟪x B, x f⟫_ℝ = 0) (Ce : ⟪x C, x e⟫_ℝ ≠ 0) (Cg : ⟪x C, x g⟫_ℝ = 0) (Dg : ⟪x D, x g⟫_ℝ = 0)
    (r1 : R x A B C) (r2 : R x B A D) : False := by
  have hx := hs.rays
  have re : R x e B C := R_of_blocked hx m.ax.ef m.ax.eg m.ax.fg Bf Cg
  have re' : R x e B D := R_of_blocked hx m.ax.ef m.ax.eg m.ax.fg Bf Dg
  obtain ⟨y, l, b, c, sm, hb, hc, yA, yB, yC, y1, y2⟩ := normal hx q.ab q.ac q.AB q.AC r1
  have hy := sm.rays hx
  have yD := second_coordinate hb yA yB (y1 D q.ad) (sm.R.2 r2)
  generalize y D 2 = d at yD
  obtain ⟨z0, z2⟩ := y2 e Ae (isym' Ce)
  have h1 := sm.R.2 re
  have h2 := sm.R.2 re'
  unfold R at h1 h2
  rw [yB, yC] at h1; rw [yB, yD] at h2
  simp only [inner_eq, z0, z2] at h1 h2; simp at h1 h2
  generalize hσ : y e 1 = s at h1 h2
  have h2' : b * s * d = 1 + b ^ 2 + s ^ 2 := by linarith
  have h1' : 1 + s ^ 2 = b * c * s := by linarith
  have bs : 0 < b * s := by
    have : 0 < c * (b * s) := by nlinarith [sq_nonneg s]
    exact pos_of_mul_pos_right this hc.le
  have hd : 0 < d := by
    have : 0 < b * s * d := by nlinarith [sq_nonneg s, sq_nonneg b]
    exact pos_of_mul_pos_right this bs.le
  have cd : 1 < c * d := by
    have e1 : (b * s) ^ 2 * (c * d) = (1 + s ^ 2) * (1 + b ^ 2 + s ^ 2) := by rw [← h2', h1']; ring
    by_contra hcc; push Not at hcc
    have := mul_le_mul_of_nonneg_left hcc (sq_nonneg (b * s))
    rw [e1] at this
    nlinarith [sq_nonneg s, sq_nonneg b, mul_nonneg (sq_nonneg s) (sq_nonneg b)]
  obtain ⟨u, g1, g2, -, -, g5⟩ := first_filling hy hb hc hd yA yB yC yD (by nlinarith [sq_nonneg b]) (G := {e})
    (by rintro _ rfl; exact ⟨z0, z2, by rw [hσ]; exact h1'⟩) (by rintro _ rfl _ rfl; rfl)
  exact close_up (sm.system hs) m.he hit (g1 (Or.inl (by simp))) (g1 (Or.inl (by simp))) (g1 (Or.inr rfl)) g2 g5

set_option maxHeartbeats 1000000 in
/-- Section 4, the case `R(A,B,C)`, `R(B,C,D)`: drop `C` and `D`. -/
theorem double_second (hs : System x F) {t₀ : Finset V} {e f g A B C D : V} (m : Miss x t₀ e f g) (q : Quad x A B C D)
    (hit : ∀ t ∈ F, t ≠ t₀ → A ∈ t ∨ B ∈ t ∨ C ∈ t ∨ D ∈ t)
    (Ae : ⟪x A, x e⟫_ℝ = 0) (Ag : ⟪x A, x g⟫_ℝ ≠ 0) (Be : ⟪x B, x e⟫_ℝ ≠ 0) (Bf : ⟪x B, x f⟫_ℝ = 0) (Bg : ⟪x B, x g⟫_ℝ ≠ 0)
    (Ce : ⟪x C, x e⟫_ℝ ≠ 0) (Cf : ⟪x C, x f⟫_ℝ ≠ 0) (Cg : ⟪x C, x g⟫_ℝ = 0) (De : ⟪x D, x e⟫_ℝ ≠ 0) (Dg : ⟪x D, x g⟫_ℝ = 0)
    (r1 : R x A B C) (r2 : R x B C D) : False := by
  have hx := hs.rays
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * (⟪x B, nn (x g)⟫_ℝ / ⟪x B, nn (x e)⟫_ℝ * (⟪x C, nn (x f)⟫_ℝ / ⟪x C, nn (x e)⟫_ℝ)) := by
    have nz : ∀ p q : V, ⟪x p, x q⟫_ℝ ≠ 0 → ⟪x p, nn (x q)⟫_ℝ ≠ 0 := by
      intro p q h; unfold nn; rw [real_inner_smul_right]
      exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero q))) h
    have : ⟪x B, nn (x g)⟫_ℝ / ⟪x B, nn (x e)⟫_ℝ * (⟪x C, nn (x f)⟫_ℝ / ⟪x C, nn (x e)⟫_ℝ) ≠ 0 :=
      mul_ne_zero (div_ne_zero (nz _ _ Bg) (nz _ _ Be)) (div_ne_zero (nz _ _ Cf) (nz _ _ Ce))
    rcases lt_or_gt_of_ne this with h | h
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
  have f0 := frame_of hx m.ax.ef m.ax.eg m.ax.fg
  have σ1 : ‖σ‖ = 1 := by rw [Real.norm_eq_abs, ← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hσ]; norm_num
  have fr : IsFrame (nn (x e)) (nn (x f)) (σ • nn (x g)) :=
    ⟨f0.1, f0.2.1, by rw [norm_smul, f0.2.2.1, σ1, one_mul], f0.2.2.2.1, by rw [real_inner_smul_right, f0.2.2.2.2.1, mul_zero],
      by rw [real_inner_smul_right, f0.2.2.2.2.2, mul_zero]⟩
  have z : ∀ p q : V, ⟪x p, x q⟫_ℝ = 0 → ⟪x p, nn (x q)⟫_ℝ = 0 := by
    intro p q h; unfold nn; rw [real_inner_smul_right, h, mul_zero]
  have nz : ∀ p q : V, ⟪x p, x q⟫_ℝ ≠ 0 → ⟪x p, nn (x q)⟫_ℝ ≠ 0 := by
    intro p q h; unfold nn; rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero q))) h
  classical
  let l : V → ℝ := fun v => if ⟪x v, nn (x e)⟫_ℝ = 0 then 1 else (⟪x v, nn (x e)⟫_ℝ)⁻¹
  have hl : ∀ v, l v ≠ 0 := by
    intro v; simp only [l]; split_ifs with h
    · exact one_ne_zero
    · exact inv_ne_zero h
  have l1 : ∀ v, ⟪x v, x e⟫_ℝ ≠ 0 → l v = (⟪x v, nn (x e)⟫_ℝ)⁻¹ := fun v h => by simp only [l]; rw [ite_eq_right (nz _ _ h)]
  have sm := same_of_frame fr x hl
  generalize hyy : (fun v => (!₂[l v * ⟪x v, nn (x e)⟫_ℝ, l v * ⟪x v, nn (x f)⟫_ℝ, l v * ⟪x v, σ • nn (x g)⟫_ℝ] : E)) = y at sm
  have yy : ∀ v, y v = !₂[l v * ⟪x v, nn (x e)⟫_ℝ, l v * ⟪x v, nn (x f)⟫_ℝ, l v * ⟪x v, σ • nn (x g)⟫_ℝ] := fun v => by rw [← hyy]
  have hy := sm.rays hx
  have yA : y A = !₂[0, y A 1, y A 2] := by rw [yy A]; ext i; fin_cases i <;> simp [z _ _ Ae]
  have yB : y B = !₂[1, 0, y B 2] := by
    rw [yy B]; ext i; fin_cases i
    · simpa using by rw [l1 B Be]; exact inv_mul_cancel₀ (nz _ _ Be)
    · simp [z _ _ Bf]
    · simp
  have yC : y C = !₂[1, y C 1, 0] := by
    rw [yy C]; ext i; fin_cases i
    · simpa using by rw [l1 C Ce]; exact inv_mul_cancel₀ (nz _ _ Ce)
    · simp
    · simp [real_inner_smul_right, z _ _ Cg]
  have yD : y D = !₂[1, y D 1, 0] := by
    rw [yy D]; ext i; fin_cases i
    · simpa using by rw [l1 D De]; exact inv_mul_cancel₀ (nz _ _ De)
    · simp
    · simp [real_inner_smul_right, z _ _ Dg]
  have yg : y g = !₂[0, 0, y g 2] := by
    rw [yy g]; ext i; fin_cases i <;> simp [z _ _ (isym m.ax.eg), z _ _ (isym m.ax.fg)]
  have sg : 0 < y B 2 * y C 1 := by
    have e1 : y B 2 = (⟪x B, nn (x e)⟫_ℝ)⁻¹ * (σ * ⟪x B, nn (x g)⟫_ℝ) := by rw [yy B, l1 B Be, real_inner_smul_right]; rfl
    have e2 : y C 1 = (⟪x C, nn (x e)⟫_ℝ)⁻¹ * ⟪x C, nn (x f)⟫_ℝ := by rw [yy C, l1 C Ce]; rfl
    rw [e1, e2]; convert hσ' using 1; ring
  have A2 : y A 2 ≠ 0 := by
    intro h; have := (sm.zero A g).not.2 Ag; rw [yA, yg, inner_eq] at this; simp [h] at this
  have g2 : y g 2 ≠ 0 := by
    intro h; have := (sm.zero A g).not.2 Ag; rw [yg, inner_eq] at this; simp [h] at this
  have B2 : y B 2 ≠ 0 := by rintro h; rw [h] at sg; simp at sg
  have h1 := sm.R.2 r1
  have h2 := sm.R.2 r2
  have AB := (sm.zero A B).not.2 q.ab
  have Ag' := (sm.zero A g).not.2 Ag
  have Bg' := (sm.zero B g).not.2 Bg
  unfold R at h1 h2
  rw [yA, yB, yC] at h1; rw [yB, yC, yD] at h2
  simp only [inner_eq] at h1 h2; simp at h1 h2
  generalize y A 1 = a₁ at *
  generalize y A 2 = a₂ at *
  generalize y B 2 = β at *
  generalize y C 1 = c at *
  generalize y D 1 = d at *
  generalize y g 2 = γ at *
  -- r is the slope of A
  obtain ⟨r, hr⟩ : ∃ r, r = a₁ / a₂ := ⟨_, rfl⟩
  have e1 : 1 + r ^ 2 = r * (β * c) := by rw [hr]; field_simp; linarith
  have r0 : 0 < r := by
    have : 0 < r * (β * c) := by rw [← e1]; positivity
    exact pos_of_mul_pos_left this sg.le
  have cdv : (1 + β ^ 2) * (1 + c * d) = 1 := by linarith
  have cd1 : 0 < 1 + c * d := by
    have : 0 < (1 + β ^ 2) * (1 + c * d) := by rw [cdv]; norm_num
    exact pos_of_mul_pos_right this (by positivity)
  have cd2 : c * d * (1 + β ^ 2) = -β ^ 2 := by linarith
  have cdneg : c * d < 0 := by
    by_contra h; push Not at h
    have : 0 < β ^ 2 := by positivity
    have := mul_nonneg h (by positivity : 0 ≤ 1 + β ^ 2); linarith
  have bd : 0 < -d / β := by
    have e : -d / β = -(c * d) * (β * c) / (β * c) ^ 2 * 1 := by
      have : c ≠ 0 := by rintro rfl; simp at sg
      field_simp
    rw [e]; have : 0 < -(c * d) := by linarith
    positivity
  have cb : 0 < c / β := by
    have e : c / β = β * c / β ^ 2 := by field_simp
    rw [e]; positivity
  have k1 : c / β * r ≤ c ^ 2 := by
    have e : c / β * r * (1 + r ^ 2) = c ^ 2 * r ^ 2 := by rw [e1]; field_simp
    have : c / β * r * (1 + r ^ 2) ≤ c ^ 2 * (1 + r ^ 2) := by rw [e]; nlinarith [sq_nonneg c]
    exact le_of_mul_le_mul_right this (by positivity)
  have k2 : c / β * (-d / β) < 1 := by
    have e : c / β * (-d / β) * (1 + β ^ 2) = 1 := by
      have : c / β * (-d / β) * (1 + β ^ 2) = -(c * d * (1 + β ^ 2)) / β ^ 2 := by field_simp
      rw [this, cd2]; field_simp
    have : 0 < β ^ 2 := by positivity
    nlinarith
  have free : NoRightAngle y {A, B, g} := by
    intro p hp q hq n
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals first | exact absurd rfl n | assumption | (rw [real_inner_comm]; assumption)
  have slopes : ∀ p ∈ ({A, B, g} : Set V), y p 2 ≠ 0 ∧ -(c / β) ≤ (y p 1 - c * y p 0) / y p 2 ∧ (y p 1 - c * y p 0) / y p 2 ≤ r ∧
      -0 ≤ (y p 1 - d * y p 0) / y p 2 ∧ (y p 1 - d * y p 0) / y p 2 ≤ max r (-d / β) := by
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl
    · rw [yA]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply, mul_zero, sub_zero]
      rw [← hr]; exact ⟨A2, by linarith, le_rfl, by linarith, le_max_left _ _⟩
    · rw [yB]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply, mul_one, zero_sub]
      have e2 : -c / β = -(c / β) := neg_div _ _
      exact ⟨B2, by rw [e2], by rw [e2]; linarith, by linarith, le_max_right _ _⟩
    · rw [yg]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, PiLp.toLp_apply, mul_zero, sub_zero, zero_div]
      exact ⟨g2, by linarith, r0.le, by linarith, r0.le.trans (le_max_left _ _)⟩
  have c12 : c / β * max r (-d / β) * (1 + c * d) < (1 + c ^ 2) * (1 + d ^ 2) := by
    have h3 : c / β * max r (-d / β) < 1 + c ^ 2 := by
      rcases max_choice r (-d / β) with h | h <;> rw [h] <;> nlinarith [sq_nonneg c]
    have h4 : 0 ≤ c / β * max r (-d / β) := mul_nonneg cb.le (r0.le.trans (le_max_left _ _))
    calc c / β * max r (-d / β) * (1 + c * d) ≤ c / β * max r (-d / β) * 1 := mul_le_mul_of_nonneg_left (by linarith) h4
      _ < (1 + c ^ 2) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg d]) (by positivity)
  obtain ⟨s, s1, s2, -, -, s5⟩ := fill_coord hy (u := C) (v := D) (c := c) (d := d) yC yD cd1.le free
    (L₁ := r) (N₁ := c / β) (L₂ := max r (-d / β)) (N₂ := 0) r0.le (r0.le.trans (le_max_left _ _)) slopes (by nlinarith [sq_nonneg c]) c12
    (by simp; positivity) (by simp; positivity)
  exact close_up (sm.system hs) m.hg (A := C) (B := D) (C := A) (D := B) (by intro t ht tt; have := hit t ht tt; tauto)
    (s1 (by simp)) (s1 (by simp)) (s1 (by simp)) s2 s5

set_option maxHeartbeats 1000000 in
/-- **One doubly blocked axis** (064m, section 4): `A` blocks `e`, `B` blocks `f`, both `C` and `D` block `g`. -/
theorem double_block (hs : System x F) {t₀ : Finset V} {e f g A B C D : V} (m : Miss x t₀ e f g) (q : Quad x A B C D)
    (hit : ∀ t ∈ F, t ≠ t₀ → A ∈ t ∨ B ∈ t ∨ C ∈ t ∨ D ∈ t)
    (Ae : ⟪x A, x e⟫_ℝ = 0) (Af : ⟪x A, x f⟫_ℝ ≠ 0) (Ag : ⟪x A, x g⟫_ℝ ≠ 0) (Be : ⟪x B, x e⟫_ℝ ≠ 0) (Bf : ⟪x B, x f⟫_ℝ = 0) (Bg : ⟪x B, x g⟫_ℝ ≠ 0)
    (Ce : ⟪x C, x e⟫_ℝ ≠ 0) (Cf : ⟪x C, x f⟫_ℝ ≠ 0) (Cg : ⟪x C, x g⟫_ℝ = 0) (De : ⟪x D, x e⟫_ℝ ≠ 0) (Df : ⟪x D, x f⟫_ℝ ≠ 0) (Dg : ⟪x D, x g⟫_ℝ = 0)
    (wA : R x A B C ∨ R x A B D ∨ R x A C D) (wB : R x B A C ∨ R x B A D ∨ R x B C D) : False := by
  have hx := hs.rays
  have ax := m.ax
  have m' : Miss x t₀ f e g := ⟨⟨hx, isym ax.ef, ax.fg, ax.eg⟩, m.hf, m.he, m.hg⟩
  have hitCD : ∀ t ∈ F, t ≠ t₀ → A ∈ t ∨ B ∈ t ∨ D ∈ t ∨ C ∈ t := fun t ht tt => by have := hit t ht tt; tauto
  have hitAB : ∀ t ∈ F, t ≠ t₀ → B ∈ t ∨ A ∈ t ∨ C ∈ t ∨ D ∈ t := fun t ht tt => by have := hit t ht tt; tauto
  have hitAC : ∀ t ∈ F, t ≠ t₀ → B ∈ t ∨ A ∈ t ∨ D ∈ t ∨ C ∈ t := fun t ht tt => by have := hit t ht tt; tauto
  rcases wA with a | a | a <;> rcases wB with b | b | b
  · exact a.unique hx q.AB q.ac q.bc b
  · exact double_first hs m q hit Ae Bf Ce Cg Dg a b
  · exact double_second hs m q hit Ae Ag Be Bf Bg Ce Cf Cg De Dg a b
  · exact double_first hs m q.swapCD hitCD Ae Bf De Dg Cg a b
  · exact a.unique hx q.AB q.ad q.bd b
  · exact double_second hs m q.swapCD hitCD Ae Ag Be Bf Bg De Df Dg Ce Cg a b.symm
  · exact double_second hs m' q.swapAB hitAB Bf Bg Af Ae Ag Cf Ce Cg Df Dg b a
  · exact double_second hs m' q.swapAB.swapCD hitAC Bf Bg Af Ae Ag Df De Dg Cf Cg b a.symm
  · -- both use `C`, `D`: impossible
    obtain ⟨k₁, k₂, k₃, p1, p2, p3, i⟩ := ax.inner
    unfold R at a b
    rw [i, i C D, i A C, i A D] at a
    rw [i, i C D, i B C, i B D] at b
    rw [Ae, Cg, Dg] at a; rw [Bf, Cg, Dg] at b
    have n1 := mul_ne_zero Ce De
    generalize hu : ⟪x C, x e⟫_ℝ * ⟪x D, x e⟫_ℝ = u at *
    have a' : k₁ * u * (k₂ * ⟪x A, x f⟫_ℝ ^ 2 + k₃ * ⟪x A, x g⟫_ℝ ^ 2) = -(k₂ * (⟪x C, x f⟫_ℝ * ⟪x D, x f⟫_ℝ)) * (k₃ * ⟪x A, x g⟫_ℝ ^ 2) := by linear_combination a
    have b' : k₂ * (⟪x C, x f⟫_ℝ * ⟪x D, x f⟫_ℝ) * (k₁ * ⟪x B, x e⟫_ℝ ^ 2 + k₃ * ⟪x B, x g⟫_ℝ ^ 2) = -(k₁ * u) * (k₃ * ⟪x B, x g⟫_ℝ ^ 2) := by linear_combination b + k₁ ^ 2 * ⟪x B, x e⟫_ℝ ^ 2 * hu
    have s1 : 0 < k₂ * ⟪x A, x f⟫_ℝ ^ 2 := by positivity
    have s2 : 0 < k₃ * ⟪x A, x g⟫_ℝ ^ 2 := by positivity
    have s3 : 0 < k₁ * ⟪x B, x e⟫_ℝ ^ 2 := by positivity
    have s4 : 0 < k₃ * ⟪x B, x g⟫_ℝ ^ 2 := by positivity
    have n2 : k₁ * u ≠ 0 := mul_ne_zero p1.ne' n1
    generalize k₁ * u = U at *
    generalize k₂ * (⟪x C, x f⟫_ℝ * ⟪x D, x f⟫_ℝ) = W at *
    generalize k₂ * ⟪x A, x f⟫_ℝ ^ 2 = α at *
    generalize k₃ * ⟪x A, x g⟫_ℝ ^ 2 = β at *
    generalize k₁ * ⟪x B, x e⟫_ℝ ^ 2 = γ at *
    generalize k₃ * ⟪x B, x g⟫_ℝ ^ 2 = δ at *
    have : U * (α * γ + α * δ + β * γ) = 0 := by linear_combination (γ + δ) * a' - β * b'
    exact (mul_ne_zero n2 (by positivity)) this

end StarFilling
