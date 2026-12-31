import SixNeighbours.Order

/-! Sections 2 to 4: the three choices and their products. -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies QuadrantSwitches FifthNeighbour

set_option linter.unusedSectionVars false

namespace SixNeighbours

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)} {p a b : E}

/-- The direction of the unselected `g₁`, and that of the other one. -/
noncomputable def dir (g₁ : V) (e₁ e₂ : ℝ × ℝ) (g : V) : ℝ × ℝ := if g = g₁ then e₁ else e₂

/-- **One choice with `s` selected.**  `P`, `N` are the positive and the negative roots; they meet all untouched bases.  As the choice does not
extend, there is a shortest path of `m` pairs, and one of five products is `-1`. -/
theorem choice_fails {g₁ g₁' g₂ g₂' s : V} (K : Pick5 x p g₁ g₁' g₂ g₂' s) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0)
    (hB : Blocks x T p) (ax : Axes p a b) (e₁ e₂ : ℝ × ℝ) (n1 : e₁ ≠ 0) (n2 : e₂ ≠ 0) (d1 : dot (flat a b (x g₁)) e₁ = 0)
    (d2 : dot (flat a b (x g₂)) e₂ = 0) (d12 : 0 ≤ dot e₁ e₂) {P N : Set V}
    (hQ : ∀ u, u ∈ P ∨ u ∈ N → Active x p u ∧ (Orth x g₁ u ∨ Orth x g₂ u ∨ ¬Orth x s u ∧ ∀ g, Horizontal x p g → Orth x g u → g = s))
    (hP : ∀ u ∈ P, 0 ≤ dot (slope p a b (x u)) e₁ ∧ 0 ≤ dot (slope p a b (x u)) e₂)
    (hN : ∀ u ∈ N, dot (slope p a b (x u)) e₁ ≤ 0 ∧ dot (slope p a b (x u)) e₂ ≤ 0)
    (hPP : ∀ u ∈ P, ∀ w ∈ P, 0 ≤ dot (slope p a b (x u)) (slope p a b (x w)))
    (hNN : ∀ u ∈ N, ∀ w ∈ N, 0 ≤ dot (slope p a b (x u)) (slope p a b (x w)))
    (hm : ∀ t ∈ untouched x T p, ∃ u ∈ t, u ∈ P ∨ u ∈ N) :
    ∃ q q' m g u w, Shortest x p a b {g₁', g₂', s} P N (dir g₁ e₁ e₂) q q' m g u w ∧
      (∀ i < m, g i = g₁ ∨ g i = g₂) ∧
      (m = 0 ∧ dot (slope p a b (x q)) (slope p a b (x q')) = -1 ∨ ∃ k,
        (m = 2 * k + 1 ∧ ¬Orth x g₁ q ∧ ¬Orth x g₁ q' ∧
          ratio e₁ e₂ ^ k * (dot (slope p a b (x q)) e₁ * dot (slope p a b (x q')) e₁ * (dot e₁ e₁)⁻¹) = -1) ∨
        (m = 2 * k + 1 ∧ ¬Orth x g₂ q ∧ ¬Orth x g₂ q' ∧
          ratio e₁ e₂ ^ k * (dot (slope p a b (x q)) e₂ * dot (slope p a b (x q')) e₂ * (dot e₂ e₂)⁻¹) = -1) ∨
        (m = 2 * k + 2 ∧ ¬Orth x g₁ q ∧ ¬Orth x g₂ q' ∧
          ratio e₁ e₂ ^ k * (dot (slope p a b (x q)) e₁ * dot e₁ e₂ * dot (slope p a b (x q')) e₂ * (dot e₁ e₁)⁻¹ * (dot e₂ e₂)⁻¹) = -1) ∨
        (m = 2 * k + 2 ∧ ¬Orth x g₂ q ∧ ¬Orth x g₁ q' ∧
          ratio e₁ e₂ ^ k * (dot (slope p a b (x q)) e₂ * dot e₁ e₂ * dot (slope p a b (x q')) e₁ * (dot e₁ e₁)⁻¹ * (dot e₂ e₂)⁻¹) = -1)) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := K.ne hx
  have s1 : ∀ e : ℝ × ℝ, 0 ≤ dot e e := fun z => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hS := K.selects hx (S := {g₁', g₂', s}) (by simp) (by simp) (by rintro g (rfl | rfl | rfl) <;> simp)
  have f1 : g₁ ∉ ({g₁', g₂', s} : Set V) := by simp [m1, m2, m3]
  have f2 : g₂ ∉ ({g₁', g₂', s} : Set V) := by simp [m4, m5, m6]
  have dd1 : dir g₁ e₁ e₂ g₁ = e₁ := by simp [dir]
  have dd2 : dir g₁ e₁ e₂ g₂ = e₂ := by simp [dir, m9]
  have two : ∀ g, Horizontal x p g → g ∉ ({g₁', g₂', s} : Set V) → g = g₁ ∨ g = g₂ := by
    intro g hg n
    rcases K.only g hg with e | e | e | e | e
    exacts [Or.inl e, absurd (by simp [e]) n, Or.inr e, absurd (by simp [e]) n, absurd (by simp [e]) n]
  have hd : ∀ g, Horizontal x p g → g ∉ ({g₁', g₂', s} : Set V) → dir g₁ e₁ e₂ g ≠ 0 ∧ dot (flat a b (x g)) (dir g₁ e₁ e₂ g) = 0 := by
    intro g hg n
    rcases two g hg n with rfl | rfl
    · rw [dd1]; exact ⟨n1, d1⟩
    · rw [dd2]; exact ⟨n2, d2⟩
  have no : ∀ {u w}, Active x p u → Active x p w → 0 ≤ dot (slope p a b (x u)) (slope p a b (x w)) → ¬Orth x u w := by
    intro u w au aw c o
    have := (orth_iff hp ax au aw).1 o
    linarith
  obtain ⟨q, q', m, g, u, w, S⟩ := shortest hx hT hp hB ax hS (dir g₁ e₁ e₂) hd
    (by
      intro g g' hg n hg' n'
      rcases two g hg n with rfl | rfl <;> rcases two g' hg' n' with rfl | rfl <;> simp only [dd1, dd2]
      exacts [s1 _, d12, by rw [dot_comm]; exact d12, s1 _])
    (P := P) (N := N) (by
      intro u hu
      obtain ⟨au, h | h | ⟨h, h'⟩⟩ := hQ u hu
      · exact ⟨au, compatible hx hp hS K.hor.1 f1 au h⟩
      · exact ⟨au, compatible hx hp hS K.hor.2.2.1 f2 au h⟩
      · exact ⟨au, fun g hg o => h (h' g (hS.hor g hg) o ▸ o)⟩)
    (by
      intro u hu g hg n
      rcases two g hg n with rfl | rfl
      · rw [dd1]; exact (hP u hu).1
      · rw [dd2]; exact (hP u hu).2)
    (by
      intro u hu g hg n
      rcases two g hg n with rfl | rfl
      · rw [dd1]; exact (hN u hu).1
      · rw [dd2]; exact (hN u hu).2)
    (fun u hu w hw => no (hQ u (Or.inl hu)).1 (hQ w (Or.inl hw)).1 (hPP u hu w hw))
    (fun u hu w hw => no (hQ u (Or.inr hu)).1 (hQ w (Or.inr hw)).1 (hNN u hu w hw)) hm
  refine ⟨q, q', m, g, u, w, S, fun i hi => two _ (S.path.pair i hi).hor (S.path.pair i hi).free, ?_⟩
  rcases S.products hx hp ax (hQ q (Or.inl S.hq)).1 (hQ q' (Or.inr S.hq')).1 two (fun g h1 h2 => (hd g h1 h2).1) with h | ⟨F, G, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, n, k, h | h⟩
  · exact Or.inl h
  · rw [dd1, dd2] at h
    exact Or.inr ⟨k, Or.inl ⟨h.1, n, h.2.1, h.2.2⟩⟩
  · rw [dd1, dd2] at h
    exact Or.inr ⟨k, Or.inr (Or.inr (Or.inl ⟨h.1, n, h.2.1, h.2.2⟩))⟩
  · rw [dd1, dd2, ratio_comm] at h
    exact Or.inr ⟨k, Or.inr (Or.inl ⟨h.1, n, h.2.1, h.2.2⟩)⟩
  · rw [dd1, dd2, ratio_comm, dot_comm e₂ e₁] at h
    refine Or.inr ⟨k, Or.inr (Or.inr (Or.inr ⟨h.1, n, h.2.1, ?_⟩))⟩
    rw [← h.2.2]; ring

variable {h h' k k' s I : V} {X Y O : ZMod 4 → V} {A : ZMod 4 → ℝ} {D : ℝ}

namespace Fig

/-- **Section 4, the first choice `X 0, X 2, Y 0, O 1`** on the lines `E`, `F`; `s` is selected.  In the text the three entries are `1/P`,
`H²/B + 1/P`, `L/P`. -/
theorem first (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (hs : ¬Orth x s (O 1)) (D1 : D < 1) : ∃ j : ℕ, 1 / (A 0 * A 2) * (D ^ 2 / (1 + D ^ 2)) ^ j = 1 ∨
      (A 1 + 1 / A 1) / D / A 2 * (D ^ 2 / (1 + D ^ 2)) ^ j = 1 ∨ D ^ 2 / (1 + D ^ 2) / (A 0 * A 2) * (D ^ 2 / (1 + D ^ 2)) ^ j = 1 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨y0, y1, y2, y3⟩, o0, o1, o2, o3⟩ := F.slopes
  have D0 := F.D0
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have ln := F.lines hp
  have b0 : 0 < 1 / A 0 := by positivity
  have b1 : 0 < 1 / A 1 := by positivity
  have b2 : 0 < 1 / A 2 := by positivity
  have h1 : 0 < (A 1 + 1 / A 1) / D := by positivity
  have e1 : (A 1 + 1 / A 1) / D * D = A 1 + 1 / A 1 := by field_simp
  have ord : A 3 < A 2 := F.order hx hT hp hB (i := 2) (by decide)
  have top := F.top
  have cn := F.pick.ne hx
  obtain ⟨q, q', m, g, u, w, S, -, c⟩ := choice_fails F.pick hx hT hp hB F.ax (1, 0) (D, 1) (by simp) (by simp) (ln.1 _)
    (by simpa using ln.2.2.1 1) (by simp only [dot]; linarith) (P := {X 0, Y 0, O 1}) (N := {X 2})
    (by
      rintro u ((rfl | rfl | rfl) | rfl)
      exacts [⟨F.acX _, Or.inl F.footX.1⟩, ⟨F.acY _, Or.inr (Or.inl F.footY.1)⟩, ⟨F.acO _, Or.inr (Or.inr ⟨hs, F.freeO _⟩)⟩, ⟨F.acX _, Or.inl F.footX.2.1⟩])
    (by
      rintro u (rfl | rfl | rfl)
      · rw [x0]; simp only [dot]; constructor <;> nlinarith
      · rw [y0]; simp only [dot]; constructor <;> nlinarith [mul_pos a3 D0, mul_pos (mul_pos a3 D0) D0]
      · rw [o1]; simp only [dot]; constructor <;> nlinarith)
    (by rintro u rfl; rw [x2]; simp only [dot]; constructor <;> nlinarith)
    (by
      rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) <;> simp only [x0, y0, o1, dot]
      · nlinarith
      · have := mul_pos b0 (mul_pos a3 D0); linarith
      · have := mul_pos b0 h1; linarith
      · have := mul_pos b0 (mul_pos a3 D0); linarith
      · nlinarith [mul_self_nonneg (A 3 * D)]
      · have : A 3 * D * ((A 1 + 1 / A 1) / D) + A 3 * -A 1 = A 3 * (1 / A 1) := by linear_combination A 3 * e1
        rw [this]; positivity
      · have := mul_pos b0 h1; linarith
      · have : (A 1 + 1 / A 1) / D * (A 3 * D) + -A 1 * A 3 = A 3 * (1 / A 1) := by linear_combination A 3 * e1
        rw [this]; positivity
      · nlinarith [mul_self_nonneg ((A 1 + 1 / A 1) / D)])
    (by rintro u rfl w rfl; rw [x2]; simp only [dot]; nlinarith)
    (fun t ht => by rcases F.bases t ht with rfl | rfl | rfl | rfl | rfl <;> simp)
  have r0 : ratio (1, 0) (D, 1) = D ^ 2 / (1 + D ^ 2) := by unfold ratio; simp only [dot]; field_simp; ring
  have L0 : 0 ≤ D ^ 2 / (1 + D ^ 2) := by positivity
  have L1 : D ^ 2 / (1 + D ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have small : A 3 * D / A 2 < 1 := by rw [div_lt_one a2]; nlinarith
  obtain rfl : q' = X 2 := S.hq'
  rw [r0] at c
  have hq := S.hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · rw [x0, x2] at c
    simp only [dot] at c
    rcases c with ⟨-, c⟩ | ⟨j, ⟨-, n, -⟩ | ⟨-, -, -, c⟩ | ⟨-, n, -⟩ | ⟨-, -, n, -⟩⟩
    · refine ⟨0, Or.inl ?_⟩
      rw [pow_zero]; field_simp; field_simp at c; linarith
    · exact absurd F.footX.1 n
    · refine ⟨j + 1, Or.inl ?_⟩
      rw [← neg_inj, ← c, pow_succ]; field_simp; ring
    · exact absurd F.footX.1 n
    · exact absurd F.footX.2.1 n
  · exfalso
    rw [y0, x2] at c
    simp only [dot] at c
    rcases c with ⟨-, c⟩ | ⟨j, ⟨-, -, n, -⟩ | ⟨-, n, -, -⟩ | ⟨-, -, -, c⟩ | ⟨-, n, -⟩⟩
    · refine small_pow small L0 L1 0 ?_
      rw [← neg_inj, ← c]; field_simp; ring
    · exact absurd F.footX.2.1 n
    · exact absurd F.footY.1 n
    · refine small_pow small L0 L1 (j + 1) ?_
      rw [← neg_inj, ← c, pow_succ]; field_simp; ring
    · exact absurd F.footY.1 n
  · rw [o1, x2] at c
    simp only [dot] at c
    rcases c with ⟨-, c⟩ | ⟨j, ⟨-, -, n, -⟩ | ⟨-, -, -, c⟩ | ⟨-, -, -, c⟩ | ⟨-, -, n, -⟩⟩
    · refine ⟨0, Or.inr (Or.inl ?_)⟩
      rw [pow_zero, ← neg_inj, ← c]; field_simp; ring
    · exact absurd F.footX.2.1 n
    · refine ⟨j, Or.inr (Or.inr ?_)⟩
      rw [← neg_inj, ← c, ← top]; field_simp; ring
    · refine ⟨j + 1, Or.inr (Or.inl ?_)⟩
      rw [← neg_inj, ← c, pow_succ]; field_simp; ring
    · exact absurd F.footX.2.1 n

/-- **Section 4, the second choice `X 2, Y 0, Y 2, O 0`**.  In the text the three entries are `Q/W`, `HG + Q/W`, `LQ/W`. -/
theorem second (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (hs : ¬Orth x s (O 0)) (D1 : D < 1) : ∃ j : ℕ, A 1 * A 3 * (1 + D ^ 2) * (D ^ 2 / (1 + D ^ 2)) ^ j = 1 ∨
      A 3 * (A 0 * D + (A 0 + 1 / A 0) / D) * (D ^ 2 / (1 + D ^ 2)) ^ j = 1 ∨ A 1 * A 3 * D ^ 2 * (D ^ 2 / (1 + D ^ 2)) ^ j = 1 := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨y0, y1, y2, y3⟩, o0, o1, o2, o3⟩ := F.slopes
  have D0 := F.D0
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have ln := F.lines hp
  have b0 : 0 < 1 / A 0 := by positivity
  have b2 : 0 < 1 / A 2 := by positivity
  have h0 : 0 < (A 0 + 1 / A 0) / D := by positivity
  have ord : A 3 < A 2 := F.order hx hT hp hB (i := 2) (by decide)
  have top := F.top
  have d1 := mul_pos a1 D0
  have d3 := mul_pos a3 D0
  obtain ⟨q, q', m, g, u, w, S, -, c⟩ := choice_fails F.pick hx hT hp hB F.ax (1, 0) (D, 1) (by simp) (by simp) (ln.1 _)
    (by simpa using ln.2.2.1 1) (by simp only [dot]; linarith) (P := {Y 0}) (N := {X 2, Y 2, O 0})
    (by
      rintro u (rfl | (rfl | rfl | rfl))
      exacts [⟨F.acY _, Or.inr (Or.inl F.footY.1)⟩, ⟨F.acX _, Or.inl F.footX.2.1⟩, ⟨F.acY _, Or.inr (Or.inl F.footY.2.1)⟩,
        ⟨F.acO _, Or.inr (Or.inr ⟨hs, F.freeO _⟩)⟩])
    (by rintro u rfl; rw [y0]; simp only [dot]; constructor <;> nlinarith)
    (by
      rintro u (rfl | rfl | rfl)
      · rw [x2]; simp only [dot]; constructor <;> nlinarith
      · rw [y2]; simp only [dot]; constructor <;> nlinarith
      · rw [o0]; simp only [dot]; constructor <;> nlinarith)
    (by rintro u rfl w rfl; rw [y0]; simp only [dot]; nlinarith)
    (by
      rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) <;> simp only [x2, y2, o0, dot]
      · nlinarith
      · have := mul_pos b2 d1; linarith
      · have := mul_pos b2 a0; linarith
      · have := mul_pos b2 d1; linarith
      · nlinarith
      · have := mul_pos d1 a0; have := mul_pos a1 h0; linarith
      · have := mul_pos b2 a0; linarith
      · have := mul_pos d1 a0; have := mul_pos a1 h0; linarith
      · nlinarith)
    (fun t ht => by rcases F.bases t ht with rfl | rfl | rfl | rfl | rfl <;> simp)
  have r0 : ratio (1, 0) (D, 1) = D ^ 2 / (1 + D ^ 2) := by unfold ratio; simp only [dot]; field_simp; ring
  have L0 : 0 ≤ D ^ 2 / (1 + D ^ 2) := by positivity
  have L1 : D ^ 2 / (1 + D ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have small : A 3 * D / A 2 < 1 := by rw [div_lt_one a2]; nlinarith
  obtain rfl : q = Y 0 := S.hq
  rw [r0] at c
  have hq := S.hq'
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · exfalso
    rw [y0, x2] at c
    simp only [dot] at c
    rcases c with ⟨-, c⟩ | ⟨j, ⟨-, -, n, -⟩ | ⟨-, n, -, -⟩ | ⟨-, -, -, c⟩ | ⟨-, n, -⟩⟩
    · refine small_pow small L0 L1 0 ?_
      rw [← neg_inj, ← c]; field_simp; ring
    · exact absurd F.footX.2.1 n
    · exact absurd F.footY.1 n
    · refine small_pow small L0 L1 (j + 1) ?_
      rw [← neg_inj, ← c, pow_succ]; field_simp; ring
    · exact absurd F.footY.1 n
  · rw [y0, y2] at c
    simp only [dot] at c
    rcases c with ⟨-, c⟩ | ⟨j, ⟨-, -, -, c⟩ | ⟨-, n, -, -⟩ | ⟨-, -, n, -⟩ | ⟨-, n, -⟩⟩
    · refine ⟨0, Or.inl ?_⟩
      rw [pow_zero, ← neg_inj, ← c]; ring
    · refine ⟨j + 1, Or.inl ?_⟩
      have e : A 1 * A 3 * (1 + D ^ 2) * (D ^ 2 / (1 + D ^ 2)) = A 1 * A 3 * D ^ 2 := by field_simp
      rw [← neg_inj, ← c, pow_succ]; linear_combination (-(D ^ 2 / (1 + D ^ 2)) ^ j) * e
    · exact absurd F.footY.1 n
    · exact absurd F.footY.2.1 n
    · exact absurd F.footY.1 n
  · rw [y0, o0] at c
    simp only [dot] at c
    rcases c with ⟨-, c⟩ | ⟨j, ⟨-, -, -, c⟩ | ⟨-, n, -, -⟩ | ⟨-, -, -, c⟩ | ⟨-, n, -⟩⟩
    · refine ⟨0, Or.inr (Or.inl ?_)⟩
      rw [pow_zero, ← neg_inj, ← c]; ring
    · refine ⟨j, Or.inr (Or.inr ?_)⟩
      rw [← neg_inj, ← c, ← top]; field_simp; ring
    · exact absurd F.footY.1 n
    · refine ⟨j + 1, Or.inr (Or.inl ?_)⟩
      rw [← neg_inj, ← c, pow_succ]; field_simp; ring
    · exact absurd F.footY.1 n

/-- **Sections 2 and 3, the choice `X 0, Y 3, O 1, O 3`** on the lines `E`, `R³F`; `s` is selected.  `m` is the number of pairs on a
shortest path.  `N` is any set of rays that are inactive or neighbours of `s`, and in no untouched base: together with the rays in the
untouched bases and the pairs there are at least `|N| + |used| + 2m - 1` rays.  The products are those of the table of section 3; the last
line is the comparison of `O 1` with `O 3`. -/
theorem mixed (F : Fig x T p a b h h' k k' s X Y O I A D) (hx : IsRays x) (hT : Bases x T) (hp : p ≠ 0) (hB : Blocks x T p)
    (hs1 : ¬Orth x s (O 1)) (hs3 : ¬Orth x s (O 3)) {N : Finset V} (hN : ∀ u ∈ N, (¬Active x p u ∨ Orth x s u) ∧ u ∉ usedRays x T p) :
    ∃ m k : ℕ, N.card + (usedRays x T p).card + 2 * m ≤ Fintype.card V + 1 ∧
      (m = 2 * k ∧ (1 / (1 + D ^ 2)) ^ k * (1 / A 0 * ((A 3 + 1 / A 3) / D)) = 1 ∨
       m = 2 * k + 1 ∧ (1 / (1 + D ^ 2)) ^ (k + 1) * (1 / A 0 * ((A 3 + 1 / A 3) / D + A 3 * D)) = 1 ∨
       m = 2 * k ∧ (1 / (1 + D ^ 2)) ^ k * (A 2 * ((A 3 + 1 / A 3) / D + A 3 * D)) = 1 ∨
       m = 2 * k + 1 ∧ (1 / (1 + D ^ 2)) ^ k * (A 2 * ((A 3 + 1 / A 3) / D)) = 1 ∨
       2 * k ≤ m ∧ (1 / (1 + D ^ 2)) ^ (k + 1) * ((A 1 + 1 / A 1) / D * ((A 3 + 1 / A 3) / D)) ≤ 1) := by
  obtain ⟨⟨x0, x1, x2, x3⟩, ⟨y0, y1, y2, y3⟩, o0, o1, o2, o3⟩ := F.slopes
  have D0 := F.D0
  have a0 := F.A0 0; have a1 := F.A0 1; have a2 := F.A0 2; have a3 := F.A0 3
  have ln := F.lines hp
  have b0 : 0 < 1 / A 0 := by positivity
  have b2 : 0 < 1 / A 2 := by positivity
  have h1 : 0 < (A 1 + 1 / A 1) / D := by positivity
  have h3 : 0 < (A 3 + 1 / A 3) / D := by positivity
  have d1 := mul_pos a1 D0
  have d2 := mul_pos a2 D0
  have d3 := mul_pos a3 D0
  have d0 := mul_pos a0 D0
  obtain ⟨q, q', m, g, u, w, S, two, c⟩ := choice_fails F.pick_mixed hx hT hp hB F.ax (1, 0) (1, -D) (by simp) (by simp) (ln.1 _)
    (by have := ln.2.2.2 (-1); simpa using this) (by simp only [dot]; linarith) (P := {X 0, Y 3, O 1}) (N := {O 3})
    (by
      rintro u ((rfl | rfl | rfl) | rfl)
      exacts [⟨F.acX _, Or.inl F.footX.1⟩, ⟨F.acY _, Or.inr (Or.inl F.footY.2.2.2)⟩, ⟨F.acO _, Or.inr (Or.inr ⟨hs1, F.freeO _⟩)⟩,
        ⟨F.acO _, Or.inr (Or.inr ⟨hs3, F.freeO _⟩)⟩])
    (by
      rintro u (rfl | rfl | rfl)
      · rw [x0]; simp only [dot]; constructor <;> nlinarith
      · rw [y3]; simp only [dot]; constructor <;> nlinarith
      · rw [o1]; simp only [dot]; constructor <;> nlinarith)
    (by rintro u rfl; rw [o3]; simp only [dot]; constructor <;> nlinarith)
    (by
      rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) <;> simp only [x0, y3, o1, dot]
      · nlinarith
      · have := mul_pos b0 a2; linarith
      · have := mul_pos b0 h1; linarith
      · have := mul_pos b0 a2; linarith
      · nlinarith
      · have := mul_pos a2 h1; have := mul_pos d2 a1; linarith
      · have := mul_pos b0 h1; linarith
      · have := mul_pos a2 h1; have := mul_pos d2 a1; linarith
      · nlinarith)
    (by rintro u rfl w rfl; rw [o3]; simp only [dot]; nlinarith)
    (fun t ht => by rcases F.bases t ht with rfl | rfl | rfl | rfl | rfl <;> simp)
  have r0 : ratio (1, 0) (1, -D) = 1 / (1 + D ^ 2) := by unfold ratio; simp only [dot]; field_simp; ring
  obtain rfl : q' = O 3 := S.hq'
  -- the count
  have dn : ∀ g, Horizontal x p g → g ∉ ({h', k, s} : Set V) → dir h ((1, 0) : ℝ × ℝ) (1, -D) g ≠ 0 := by
    intro g _ _; unfold dir; split_ifs <;> simp
  have foot : ∀ {y g'}, Active x p y → Horizontal x p g' → Orth x g' y → ∀ i < m, Orth x (g i) y → g' = h ∨ g' = k' := by
    intro y g' ay hg' oy i hi o
    rw [foot_unique hx hp ay hg' (S.path.pair i hi).hor oy o]; exact two i hi
  obtain ⟨mm1, mm2, mm3, mm4, mm5, mm6, mm7, mm8, mm9⟩ := F.pick_mixed.ne hx
  have hk'h : h' ≠ k' := fun e => mm4 e.symm
  have hkh : k ≠ h := fun e => mm2 e.symm
  have hkk : k ≠ k' := fun e => mm5 e.symm
  have hhh : h' ≠ h := fun e => mm1 e.symm
  -- a ray of the untouched bases on one of the two lines
  have usd : ∀ y ∈ usedRays x T p, Active x p y → ∀ i < m, Orth x (g i) y → y = X 0 ∨ y = X 2 ∨ y = Y 1 ∨ y = Y 3 := by
    intro y hy ay i hi o
    obtain ⟨t, ht, hyt⟩ := Finset.mem_biUnion.1 hy
    have ht' := F.bases t ht
    have fx1 := foot (F.acX 1) F.hor.2.1 F.footX.2.2.1 i hi
    have fx3 := foot (F.acX 3) F.hor.2.1 F.footX.2.2.2 i hi
    have fy0 := foot (F.acY 0) F.hor.2.2.1 F.footY.1 i hi
    have fy2 := foot (F.acY 2) F.hor.2.2.1 F.footY.2.1 i hi
    have fo : ∀ j, ¬Orth x (g i) (O j) := by
      intro j o
      have e := F.freeO j _ (S.path.pair i hi).hor o
      rcases two i hi with e' | e'
      exacts [mm3 (e'.symm.trans e), mm6 (e'.symm.trans e)]
    have fi : ¬Orth x (g i) I := by
      intro o
      have e := F.freeI _ (S.path.pair i hi).hor o
      rcases two i hi with e' | e'
      exacts [mm3 (e'.symm.trans e), mm6 (e'.symm.trans e)]
    simp only [id] at hyt
    rcases ht' with rfl | rfl | rfl | rfl | rfl <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hyt <;> rcases hyt with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases fy2 o with e | e; exacts [absurd e hkh, absurd e hkk]
    · exact absurd o fi
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd o (fo _)
    · rcases fx1 o with e | e; exacts [absurd e hhh, absurd e hk'h]
    · rcases fy2 o with e | e; exacts [absurd e hkh, absurd e hkk]
    · exact absurd o (fo _)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd o (fo _)
    · rcases fx3 o with e | e; exacts [absurd e hhh, absurd e hk'h]
    · rcases fy0 o with e | e; exacts [absurd e hkh, absurd e hkk]
    · exact absurd o (fo _)
  have notN : ∀ y, Active x p y → ∀ i < m, Orth x (g i) y → y ∉ N := by
    intro y ay i hi o hy
    rcases (hN y hy).1 with c | c
    · exact c ay
    · have e := foot_unique hx hp ay (S.path.pair i hi).hor F.hs o c
      rcases two i hi with e' | e'
      exacts [mm3 (e'.symm.trans e), mm6 (e'.symm.trans e)]
  have side1 : ∀ i < m, 0 < (slope p a b (x (w (i + 1)))).1 := by
    intro i hi
    obtain ⟨t, t0, ht⟩ := S.pos i hi
    rw [ht]; unfold dir; split_ifs <;> simpa using t0
  have side2 : ∀ i < m, (slope p a b (x (u i))).1 < 0 := by
    intro i hi
    obtain ⟨t, t0, ht⟩ := S.neg i hi
    rw [ht]; unfold dir; split_ifs <;> simpa using t0
  have cnt := S.count hx hp dn (B := N ∪ usedRays x T p)
    (by
      intro i hi q
      have P := S.path.pair i hi
      rcases Finset.mem_union.1 q with q | q
      · exact notN _ P.aw i hi P.gw q
      · have s := side1 i hi
        rcases usd _ q P.aw i hi P.gw with e | e | e | e
        · exact S.no_root hi (by rw [e]; simp)
        · rw [e, x2] at s; simp only at s; linarith
        · rw [e, y1] at s; simp only at s; linarith
        · exact S.no_root hi (by rw [e]; simp))
    (by
      intro i hi q
      have P := S.path.pair i hi
      rcases Finset.mem_union.1 q with q | q
      · exact absurd q (notN _ P.au i hi P.gu)
      · have s := side2 i hi
        rcases usd _ q P.au i hi P.gu with e | e | e | e
        · rw [e, x0] at s; simp only at s; linarith
        · refine S.root_first (r := Y 3) (by simp) hi ?_
          rw [e, orth_iff hp F.ax (F.acY _) (F.acX _), y3, x2]; simp only [dot]; field_simp; ring
        · refine S.root_first (r := X 0) (by simp) hi ?_
          rw [e, orth_iff hp F.ax (F.acX _) (F.acY _), y1, x0]; simp only [dot]; field_simp; ring
        · rw [e, y3] at s; simp only at s; linarith)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun y h1 h2 => (hN y h1).2 h2)] at cnt
  rw [r0] at c
  have W0 : 0 < 1 / (1 + D ^ 2) := by positivity
  have W1 : 1 / (1 + D ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have WD : 1 / (1 + D ^ 2) * (1 + D ^ 2) = 1 := by field_simp
  have hq := S.hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl
  · rw [x0, o3] at c
    simp only [dot] at c
    rcases c with ⟨m0, c⟩ | ⟨j, ⟨-, n, -⟩ | ⟨mj, -, -, c⟩ | ⟨-, n, -⟩ | ⟨mj, -, -, c⟩⟩
    · refine ⟨m, 0, cnt, Or.inl ⟨by omega, ?_⟩⟩
      rw [pow_zero, ← neg_inj, ← c]; ring
    · exact absurd F.footX.1 n
    · refine ⟨m, j, cnt, Or.inr (Or.inl ⟨mj, ?_⟩)⟩
      rw [← neg_inj, ← c, pow_succ]; field_simp; ring
    · exact absurd F.footX.1 n
    · refine ⟨m, j + 1, cnt, Or.inl ⟨by omega, ?_⟩⟩
      rw [← neg_inj, ← c, pow_succ]; field_simp; ring
  · rw [y3, o3] at c
    simp only [dot] at c
    rcases c with ⟨m0, c⟩ | ⟨j, ⟨mj, -, -, c⟩ | ⟨-, n, -⟩ | ⟨mj, -, -, c⟩ | ⟨-, n, -⟩⟩
    · refine ⟨m, 0, cnt, Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩))⟩
      rw [pow_zero, ← neg_inj, ← c]; ring
    · refine ⟨m, j, cnt, Or.inr (Or.inr (Or.inr (Or.inl ⟨mj, ?_⟩)))⟩
      rw [← neg_inj, ← c]; field_simp; ring
    · exact absurd F.footY.2.2.2 n
    · refine ⟨m, j + 1, cnt, Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩))⟩
      rw [← neg_inj, ← c, pow_succ]; field_simp; ring
    · exact absurd F.footY.2.2.2 n
  · rw [o1, o3] at c
    simp only [dot] at c
    generalize (A 1 + 1 / A 1) / D = J at *
    generalize (A 3 + 1 / A 3) / D = J' at *
    have JJ := mul_pos h1 h3
    generalize hW : 1 / (1 + D ^ 2) = W at *
    have hW' : (1 * 1 + -D * -D : ℝ)⁻¹ = W := by rw [← hW]; field_simp
    have k1 := mul_pos h1 d3
    have k2 := mul_pos d1 h3
    have k3 := mul_pos d1 d3
    rw [hW'] at c
    rcases c with ⟨m0, c⟩ | ⟨j, ⟨mj, -, -, c⟩ | ⟨mj, -, -, c⟩ | ⟨mj, -, -, c⟩ | ⟨mj, -, -, c⟩⟩
    · refine ⟨m, 0, cnt, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)))⟩
      have := mul_pos a1 a3
      rw [zero_add, pow_one]
      nlinarith
    · refine ⟨m, j, cnt, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)))⟩
      have pj := pow_pos W0 j
      have e : W ^ j * (J * J') = 1 := by rw [← neg_inj, ← c]; ring
      rw [pow_succ]; nlinarith
    all_goals
      refine ⟨m, j, cnt, Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩)))⟩
      have pj := pow_pos W0 (j + 1)
    · have e : W ^ (j + 1) * ((J + A 1 * D) * (J' + A 3 * D)) = 1 := by rw [← neg_inj, ← c, pow_succ]; ring
      rw [← e]; exact mul_le_mul_of_nonneg_left (by nlinarith) pj.le
    · have e : W ^ (j + 1) * (J * (J' + A 3 * D)) = 1 := by rw [← neg_inj, ← c, pow_succ]; ring
      rw [← e]; exact mul_le_mul_of_nonneg_left (by nlinarith) pj.le
    · have e : W ^ (j + 1) * ((J + A 1 * D) * J') = 1 := by rw [← neg_inj, ← c, pow_succ]; ring
      rw [← e]; exact mul_le_mul_of_nonneg_left (by nlinarith) pj.le

end Fig

end SixNeighbours
