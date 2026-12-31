import SixNeighbours.Figure

/-! Sections 1 and 2: the mirror image, the order of the heights and the right angles between consecutive outer rays.  In place of 051n
(winding number) every fact comes from one explicit choice by sectors. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

set_option linter.unusedSectionVars false

namespace SixNeighbours

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- **The sector choice, with exact exceptions** (`FifthNeighbour.sector` asks for angles of at most 90 degrees between `C` and all
directions).  For every unselected horizontal `g` a direction `d g` of its line, no two more than 90 degrees apart; a set `C` of active rays.  If
no ray of a pair in a chosen direction is perpendicular to a ray of `C`, then `C` and all rays in the chosen directions that are
perpendicular to no ray of `C` are completed by `S`. -/
theorem sector_exact (hx : IsRays x) (hp : p ≠ 0) (X : Axes p a b) {S C : Set V} (hS : Selects x p S) (d : V → ℝ × ℝ)
    (hd : ∀ g, Horizontal x p g → g ∉ S → d g ≠ 0 ∧ dot (flat a b (x g)) (d g) = 0)
    (hdd : ∀ g g', Horizontal x p g → g ∉ S → Horizontal x p g' → g' ∉ S → 0 ≤ dot (d g) (d g'))
    (hC : ∀ u ∈ C, Active x p u) (hCS : ∀ u ∈ C, ∀ s ∈ S, ¬Orth x s u) (hCC : ∀ u ∈ C, ∀ w ∈ C, ¬Orth x u w)
    (hCd : ∀ u ∈ C, ∀ g y w, Pair x p S g y w → 0 < dot (slope p a b (x y)) (d g) → ¬Orth x u y) :
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ (∀ u ∈ c, ∀ r : ℝ, x u ≠ r • p) ∧ C ⊆ c ∧
      (∀ u g, Active x p u → Horizontal x p g → g ∉ S → Orth x g u → 0 < dot (slope p a b (x u)) (d g) → (∀ y ∈ C, ¬Orth x y u) →
        u ∈ c) ∧
      ∀ t, (orthGraph x).IsNClique 3 t → (∃ u ∈ t, Horizontal x p u) → ∃ u ∈ t, u ∈ c := by
  let F : Set V := {u | Active x p u ∧ (∃ g, Horizontal x p g ∧ g ∉ S ∧ Orth x g u ∧ 0 < dot (slope p a b (x u)) (d g)) ∧ ∀ y ∈ C, ¬Orth x y u}
  have mul : ∀ u g, Active x p u → Horizontal x p g → g ∉ S → Orth x g u → ∃ s : ℝ, slope p a b (x u) = s • d g := by
    intro u g au hg gS o
    have fn := flat_ne hx hp X hg
    obtain ⟨n0, n1⟩ := hd g hg gS
    obtain ⟨s, hs⟩ := on_normal fn ((flat_iff hp X hg au).1 o)
    obtain ⟨t, ht⟩ := on_normal fn n1
    have t0 : t ≠ 0 := by rintro rfl; exact n0 (by rw [ht, zero_smul])
    exact ⟨s / t, by rw [hs, ht, smul_smul, div_mul_cancel₀ _ t0]⟩
  have pos : ∀ u g, Active x p u → Horizontal x p g → g ∉ S → Orth x g u → 0 < dot (slope p a b (x u)) (d g) →
      ∃ s : ℝ, 0 < s ∧ slope p a b (x u) = s • d g := by
    intro u g au hg gS o h
    obtain ⟨s, hs⟩ := mul u g au hg gS o
    refine ⟨s, ?_, hs⟩
    rw [hs, dot_smul] at h
    exact (pos_iff_pos_of_mul_pos h).2 (dot_self_pos (hd g hg gS).1)
  obtain ⟨h1, h2, h3⟩ := choice hx hp (c := F ∪ C) hS (by rintro u (h | h); exacts [h.1, hC u h])
    (by
      rintro u (hu | hu) w (hw | hw) o
      · obtain ⟨au, ⟨g, hg, gS, o1, h⟩, -⟩ := hu
        obtain ⟨aw, ⟨g', hg', gS', o1', h'⟩, -⟩ := hw
        obtain ⟨s, s0, hs⟩ := pos u g au hg gS o1 h
        obtain ⟨s', s0', hs'⟩ := pos w g' aw hg' gS' o1' h'
        have := (orth_iff hp X au aw).1 o
        rw [hs, hs', dot_smul, dot_smul'] at this
        have := mul_nonneg s0.le (mul_nonneg s0'.le (hdd g g' hg gS hg' gS'))
        linarith
      · exact hu.2.2 w hw (osymm o)
      · exact hw.2.2 u hu o
      · exact hCC u hu w hw o)
    (by
      rintro u (⟨au, ⟨g, hg, gS, o1, h⟩, -⟩ | hu)
      · exact compatible hx hp hS hg gS au o1
      · exact hCS u hu)
    (by
      intro h u w hh hhS au aw o1 o2 o3
      have P : Pair x p S h u w := ⟨hh, hhS, au, aw, o1, o2, o3⟩
      obtain ⟨s, hs⟩ := mul u h au hh hhS o1
      obtain ⟨t, ht⟩ := mul w h aw hh hhS o2
      have q := (orth_iff hp X au aw).1 o3
      have E0 := dot_self_pos (hd h hh hhS).1
      rw [hs, ht, dot_smul, dot_smul'] at q
      rcases lt_or_ge 0 s with c | c
      · have c' : 0 < dot (slope p a b (x u)) (d h) := by rw [hs, dot_smul]; positivity
        exact Or.inl (Or.inl ⟨au, ⟨h, hh, hhS, o1, c'⟩, fun y hy => hCd y hy h u w P c'⟩)
      · have : 0 < t := by
          by_contra! c'
          have := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos c c') E0.le
          linarith
        have c' : 0 < dot (slope p a b (x w)) (d h) := by rw [ht, dot_smul]; positivity
        exact Or.inr (Or.inl ⟨aw, ⟨h, hh, hhS, o2, c'⟩, fun y hy => hCd y hy h w u P.symm c'⟩))
  exact ⟨_, h1, h2, fun u hu => Or.inr (Or.inr hu), fun u g au hg gS o h hc => Or.inr (Or.inl ⟨au, ⟨g, hg, gS, o, h⟩, hc⟩), h3⟩

/-! ### Which horizontals are selected -/

/-- Four horizontals `g₁ ⟂ g₁'`, `g₂ ⟂ g₂'`, no other right angles, and an unpaired one, `s`; `g₁'`, `g₂'` will be selected. -/
structure Pick5 (x : V → E) (p : E) (g₁ g₁' g₂ g₂' s : V) : Prop where
  hor : Horizontal x p g₁ ∧ Horizontal x p g₁' ∧ Horizontal x p g₂ ∧ Horizontal x p g₂'
  hs : Horizontal x p s
  mate : Orth x g₁ g₁' ∧ Orth x g₂ g₂'
  cross : ¬Orth x g₁ g₂ ∧ ¬Orth x g₁ g₂' ∧ ¬Orth x g₁' g₂ ∧ ¬Orth x g₁' g₂'
  alone : ∀ g, Horizontal x p g → ¬Orth x s g
  only : ∀ g, Horizontal x p g → g = g₁ ∨ g = g₁' ∨ g = g₂ ∨ g = g₂' ∨ g = s

namespace Pick5
variable {g₁ g₁' g₂ g₂' s : V}

/-- With or without `s`. -/
theorem selects (P : Pick5 x p g₁ g₁' g₂ g₂' s) (hx : IsRays x) {S : Set V} (h1 : g₁' ∈ S) (h2 : g₂' ∈ S)
    (hS : ∀ g ∈ S, g = g₁' ∨ g = g₂' ∨ g = s) : Selects x p S := by
  have self : ∀ s, ¬Orth x s s := fun s o => orth_ne hx o rfl
  have hor : ∀ g ∈ S, Horizontal x p g := by
    intro g hg
    rcases hS g hg with rfl | rfl | rfl
    exacts [P.hor.2.1, P.hor.2.2.2, P.hs]
  refine ⟨hor, ?_, ?_⟩
  · intro g hg g' hg' o
    rcases hS g hg with rfl | rfl | rfl <;> rcases hS g' hg' with rfl | rfl | rfl
    exacts [self _ o, P.cross.2.2.2 o, P.alone _ P.hor.2.1 (osymm o), P.cross.2.2.2 (osymm o), self _ o, P.alone _ P.hor.2.2.2 (osymm o),
      P.alone _ P.hor.2.1 o, P.alone _ P.hor.2.2.2 o, self _ o]
  · intro g g' hg hg' o
    rcases P.only g hg with rfl | rfl | rfl | rfl | rfl
    · rcases P.only g' hg' with rfl | rfl | rfl | rfl | rfl
      exacts [absurd o (self _), Or.inr h1, absurd o P.cross.1, Or.inr h2, absurd (osymm o) (P.alone _ hg)]
    · exact Or.inl h1
    · rcases P.only g' hg' with rfl | rfl | rfl | rfl | rfl
      exacts [absurd (osymm o) P.cross.1, Or.inr h1, absurd o (self _), Or.inr h2, absurd (osymm o) (P.alone _ hg)]
    · exact Or.inl h2
    · exact absurd o (P.alone _ hg')

theorem ne (P : Pick5 x p g₁ g₁' g₂ g₂' s) (hx : IsRays x) : g₁ ≠ g₁' ∧ g₁ ≠ g₂' ∧ g₁ ≠ s ∧ g₂ ≠ g₁' ∧ g₂ ≠ g₂' ∧ g₂ ≠ s ∧ g₁' ≠ s ∧ g₂' ≠ s ∧ g₂ ≠ g₁ := by
  refine ⟨orth_ne hx P.mate.1, ?_, ?_, ?_, orth_ne hx P.mate.2, ?_, ?_, ?_, ?_⟩
  · rintro rfl; exact P.cross.1 (osymm P.mate.2)
  · rintro rfl; exact P.alone _ P.hor.2.1 P.mate.1
  · rintro rfl; exact P.cross.1 P.mate.1
  · rintro rfl; exact P.alone _ P.hor.2.2.2 P.mate.2
  · rintro rfl; exact P.alone _ P.hor.1 (osymm P.mate.1)
  · rintro rfl; exact P.alone _ P.hor.2.2.1 (osymm P.mate.2)
  · rintro rfl; exact P.cross.2.1 P.mate.2

end Pick5

/-- **One choice by sectors.**  `e₁`, `e₂`: directions on the lines of `g₁`, `g₂`; `C`: active rays without right angles, on the side of
`e₁` and `e₂`, without horizontal neighbour except `s`.  Either an untouched base avoids `C`, `e₁` and `e₂`, or `s` has a pair whose
member on the side of the neighbour `z ∈ C` of `s` is perpendicular to another member of `C`. -/
theorem sweep {g₁ g₁' g₂ g₂' s : V} (P : Pick5 x p g₁ g₁' g₂ g₂' s) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0)
    (hB : Blocks x T p) (ax : Axes p a b) (e₁ e₂ : ℝ × ℝ) (n1 : e₁ ≠ 0) (n2 : e₂ ≠ 0) (d1 : dot (flat a b (x g₁)) e₁ = 0)
    (d2 : dot (flat a b (x g₂)) e₂ = 0) (d12 : 0 ≤ dot e₁ e₂) (C : Set V) (hC : ∀ u ∈ C, Active x p u ∧
      (∀ g, Horizontal x p g → Orth x g u → g = s) ∧ 0 ≤ dot (slope p a b (x u)) e₁ ∧ 0 ≤ dot (slope p a b (x u)) e₂)
    (hCC : ∀ u ∈ C, ∀ w ∈ C, ¬Orth x u w) :
    (∃ t ∈ untouched x T p, ∀ u ∈ t, u ∉ C ∧ (Active x p u → Orth x g₁ u → ¬0 < dot (slope p a b (x u)) e₁) ∧
      (Active x p u → Orth x g₂ u → ¬0 < dot (slope p a b (x u)) e₂)) ∨
    ∃ z ∈ C, Orth x s z ∧ ∃ y w, Pair x p {g₁', g₂'} s y w ∧ 0 < dot (slope p a b (x y)) (slope p a b (x z)) ∧ ∃ u ∈ C, Orth x u y := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := P.ne hx
  have s1 : ∀ e : ℝ × ℝ, 0 ≤ dot e e := fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have finish : ∀ (S : Set V) (e₃ : ℝ × ℝ), g₁' ∈ S → g₂' ∈ S → (∀ g ∈ S, g = g₁' ∨ g = g₂' ∨ g = s) →
      (s ∉ S → e₃ ≠ 0 ∧ dot (flat a b (x s)) e₃ = 0 ∧ 0 ≤ dot e₁ e₃ ∧ 0 ≤ dot e₂ e₃) → (s ∈ S → ∀ u ∈ C, ¬Orth x s u) →
      (∀ u ∈ C, ∀ y w, Pair x p S s y w → 0 < dot (slope p a b (x y)) e₃ → ¬Orth x u y) →
      ∃ t ∈ untouched x T p, ∀ u ∈ t, u ∉ C ∧ (Active x p u → Orth x g₁ u → ¬0 < dot (slope p a b (x u)) e₁) ∧
        (Active x p u → Orth x g₂ u → ¬0 < dot (slope p a b (x u)) e₂) := by
    intro S e₃ h1 h2 hS he₃ hs hy
    have f1 : g₁ ∉ S := fun q => by rcases hS _ q with e | e | e; exacts [m1 e, m2 e, m3 e]
    have f2 : g₂ ∉ S := fun q => by rcases hS _ q with e | e | e; exacts [m4 e, m5 e, m6 e]
    let d : V → ℝ × ℝ := fun g => if g = g₁ then e₁ else if g = g₂ then e₂ else e₃
    have dd1 : d g₁ = e₁ := by simp [d]
    have dd2 : d g₂ = e₂ := by simp [d, m9]
    have dd3 : d s = e₃ := by simp [d, m3.symm, m6.symm]
    have un : ∀ g, Horizontal x p g → g ∉ S → g = g₁ ∨ g = g₂ ∨ g = s := by
      intro g hg n
      rcases P.only g hg with e | e | e | e | e
      exacts [Or.inl e, absurd (e ▸ h1) n, Or.inr (Or.inl e), absurd (e ▸ h2) n, Or.inr (Or.inr e)]
    -- a ray of `C` and a chosen direction on a primary line
    have side : ∀ u ∈ C, ∀ g e, Horizontal x p g → e ≠ 0 → dot (flat a b (x g)) e = 0 → 0 ≤ dot (slope p a b (x u)) e → ∀ y, Active x p y →
        Orth x g y → 0 < dot (slope p a b (x y)) e → ¬Orth x u y := by
      intro u hu g e hg e0 de ue y ay oy ye o
      have fn := flat_ne hx hp ax hg
      obtain ⟨r, hr⟩ := on_normal fn ((flat_iff hp ax hg ay).1 oy)
      obtain ⟨r', hr'⟩ := on_normal fn de
      have r0 : r' ≠ 0 := by rintro rfl; exact e0 (by rw [hr', zero_smul])
      have key : slope p a b (x y) = (r / r') • e := by rw [hr, hr', smul_smul, div_mul_cancel₀ _ r0]
      have q := (orth_iff hp ax (hC u hu).1 ay).1 o
      rw [key, dot_smul] at ye
      have t0 := (pos_iff_pos_of_mul_pos ye).2 (dot_self_pos e0)
      rw [key, dot_smul'] at q
      have := mul_nonneg t0.le ue
      linarith
    obtain ⟨c, c1, c2, c3, c4, c5⟩ := sector_exact hx hp ax (P.selects hx h1 h2 hS) (C := C) d
      (by
        intro g hg n
        rcases un g hg n with rfl | rfl | rfl
        · rw [dd1]; exact ⟨n1, d1⟩
        · rw [dd2]; exact ⟨n2, d2⟩
        · rw [dd3]; exact ⟨(he₃ n).1, (he₃ n).2.1⟩)
      (by
        intro g g' hg n hg' n'
        rcases un g hg n with rfl | rfl | rfl <;> rcases un g' hg' n' with rfl | rfl | rfl <;> simp only [dd1, dd2, dd3]
        exacts [s1 _, d12, (he₃ n').2.2.1, by rw [dot_comm]; exact d12, s1 _, (he₃ n').2.2.2, by rw [dot_comm]; exact (he₃ n).2.2.1,
          by rw [dot_comm]; exact (he₃ n).2.2.2, s1 _])
      (fun u hu => (hC u hu).1) (by
        intro u hu g hg o
        have := (hC u hu).2.1 g ((P.selects hx h1 h2 hS).hor g hg) o
        rw [this] at hg o
        exact hs hg u hu o) hCC
      (by
        intro u hu g y w F hy'
        rcases un g F.hor F.free with rfl | rfl | rfl
        · rw [dd1] at hy'; exact side u hu _ _ F.hor n1 d1 (hC u hu).2.2.1 y F.au F.gu hy'
        · rw [dd2] at hy'; exact side u hu _ _ F.hor n2 d2 (hC u hu).2.2.2 y F.au F.gu hy'
        · rw [dd3] at hy'; exact hy u hu y w F hy')
    obtain ⟨t, ht, hm⟩ := stuck hT hB c1 c2 c5
    refine ⟨t, ht, fun u hu => ⟨fun q => hm u hu (c3 q), fun au o q => hm u hu ?_, fun au o q => hm u hu ?_⟩⟩
    · exact c4 u g₁ au P.hor.1 f1 o (by rw [dd1]; exact q) fun y hy => side y hy _ _ P.hor.1 n1 d1 (hC y hy).2.2.1 u au o q
    · exact c4 u g₂ au P.hor.2.2.1 f2 o (by rw [dd2]; exact q) fun y hy => side y hy _ _ P.hor.2.2.1 n2 d2 (hC y hy).2.2.2 u au o q
  by_cases hz : ∃ z ∈ C, Orth x s z
  · obtain ⟨z, hz, oz⟩ := hz
    by_cases con : ∃ y w, Pair x p {g₁', g₂'} s y w ∧ 0 < dot (slope p a b (x y)) (slope p a b (x z)) ∧ ∃ u ∈ C, Orth x u y
    · exact Or.inr ⟨z, hz, oz, con⟩
    left
    push Not at con
    obtain ⟨az, -, z1, z2⟩ := hC z hz
    refine finish {g₁', g₂'} (slope p a b (x z)) (by simp) (by simp) (by rintro g (rfl | rfl) <;> simp) (fun _ => ⟨?_, ?_, ?_, ?_⟩)
      (fun q => ?_) fun u hu y w F h => con y w F h u hu
    · intro e
      have q := ax.plane hp az.2
      have q' := ht_ne hp az.1
      apply q
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only [slope, Prod.fst_zero, Prod.snd_zero, div_eq_zero_iff, or_iff_left q'] at e1 e2
      exact ⟨e1, e2⟩
    · exact (flat_iff hp ax P.hs az).1 oz
    · rw [dot_comm]; exact z1
    · rw [dot_comm]; exact z2
    · rcases q with q | q
      exacts [absurd q.symm m7, absurd (Set.mem_singleton_iff.1 q).symm m8]
  · left
    push Not at hz
    exact finish {g₁', g₂', s} 0 (by simp) (by simp) (by rintro g (rfl | rfl | rfl) <;> simp) (fun q => absurd (by simp) q) (fun _ => hz)
      fun u _ y w F _ => absurd (by simp) F.free

end SixNeighbours
