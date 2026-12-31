import EssentialBases.Statement
import SixResidual.Reduction

/-!
# Colourings of a system extend over further rays of the coordinate planes (math-model 056d section 4, 047b section 3)

`m : W → Vec`: a system containing the three axes.  `IsModel`: for an interior ray `w` and a plane `i`, the ray of the plane at a
right angle to `w` belongs to the system, or its mate is orthogonal to no interior ray and is itself not in the system.
`needed_listed`: if the remaining bases of `x` consist of rays of the system, then every base of the system that is needed
is listed in `T`.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior SixResidual

namespace EssentialBases

structure IsModel {W : Type*} (m : W → Vec) : Prop where
  ne : ∀ w, m w ≠ 0
  axes : ∀ i, ∃ a, Ax i (m a)
  contact : ∀ w, (∀ j, m w j ≠ 0) → ∀ i, (∃ h, Pl i (m h) ∧ dot (m h) (m w) = 0) ∨
    ((∀ w', (∀ j, m w' j ≠ 0) → ¬Opp i (m w) (m w')) ∧ ∀ h, Pl i (m h) → ¬Same i (m h) (m w))

/-- `col_mate` of `SixResidual`, with only the hypothesis that it uses. -/
lemma mate_col {i : Fin 3} {S : Set Vec} (hF : ∀ r ∈ S, ∀ s ∈ S, ¬Opp i r s) {u w : Vec} (hu : Pl i u) (hw : Pl i w)
    (h : dot u w = 0) : (col S i u ∧ ¬col S i w) ∨ (¬col S i u ∧ col S i w) := by
  have h' : dot w u = 0 := by rw [dot_comm]; exact h
  have e1 := mate_iff hu hw h
  have e2 := mate_iff hw hu h'
  have n2 : ¬((∃ r ∈ S, dot u r = 0) ∧ ∃ r ∈ S, Same i u r) := by
    rintro ⟨⟨r, hr, h1⟩, s, hs, h2⟩
    exact hF r hr s hs (opp_of hu h1 h2)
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
  simp only [SixResidual.col, e1, sg, ← e2]
  generalize (∃ r ∈ S, dot u r = 0) = B at *
  generalize (∃ r ∈ S, Same i u r) = B' at *
  generalize (∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < w j * w k) = C at *
  clear hF hu hw h h' e1 e2 sg
  by_cases hB : B <;> by_cases hB' : B' <;> by_cases hC : C <;> simp_all

/-- Two rays of a plane orthogonal to the same ray, which is not on the axis: parallel. -/
lemma plane_unique {i : Fin 3} {u v w : Vec} (hu : Pl i u) (hv : Pl i v) (hw : ∃ j, j ≠ i ∧ w j ≠ 0) (h1 : dot u w = 0)
    (h2 : dot v w = 0) : ∃ s : ℝ, s ≠ 0 ∧ u = s • v := by
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
  rw [hd, hu.1, zero_mul, zero_add] at h1
  rw [hd, hv.1, zero_mul, zero_add] at h2
  have uj := hu.2 j hj; have uk := hu.2 k hk; have vj := hv.2 j hj; have vk := hv.2 k hk
  have key : u j * v k = u k * v j := by
    obtain ⟨l, hl', wl⟩ := hw
    have e1 : (u j * v k - u k * v j) * w j = 0 := by linear_combination v k * h1 - u k * h2
    have e2 : (u j * v k - u k * v j) * w k = 0 := by linear_combination -v j * h1 + u j * h2
    rcases hl l with rfl | rfl | rfl
    · exact absurd rfl hl'
    · exact sub_eq_zero.1 ((mul_eq_zero.1 e1).resolve_right wl)
    · exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right wl)
  refine ⟨u j / v j, div_ne_zero uj vj, ?_⟩
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases hl l with rfl | rfl | rfl
  · rw [hu.1, hv.1, mul_zero]
  · field_simp
  · field_simp; linarith

section
variable {W : Type*} {m : W → Vec}

/-- `u` is a multiple of the ray `w` of the system. -/
def On (m : W → Vec) (u : Vec) (w : W) : Prop := ∃ s : ℝ, s ≠ 0 ∧ u = s • m w

lemma On.dot {u v : Vec} {w : W} (h : On m u w) : dot u v = 0 ↔ dot (m w) v = 0 := by
  obtain ⟨s, hs, rfl⟩ := h; rw [dot_smul]; simp [hs]
lemma On.pl {u : Vec} {w : W} (h : On m u w) {i : Fin 3} : Pl i u ↔ Pl i (m w) := by
  obtain ⟨s, hs, rfl⟩ := h; simp [Pl, hs]
lemma On.ax {u : Vec} {w : W} (h : On m u w) {i : Fin 3} : Ax i u ↔ Ax i (m w) := by
  obtain ⟨s, hs, rfl⟩ := h; simp [Ax, hs]
lemma On.trans {u v : Vec} {w : W} (h : On m v w) {s : ℝ} (hs : s ≠ 0) (e : u = s • v) : On m u w := by
  obtain ⟨t, ht, rfl⟩ := h; exact ⟨s * t, mul_ne_zero hs ht, by rw [e, smul_smul]⟩

/-- The interior rays whose neighbour in the plane `i` is not in the system. -/
def Open (m : W → Vec) (i : Fin 3) : Set Vec :=
  {r | ∃ w, r = m w ∧ (∀ j, m w j ≠ 0) ∧ ¬∃ h, Pl i (m h) ∧ dot (m h) (m w) = 0}

/-- **The rule for a further ray of the plane `i`**: the axis is not 1; the complement of its mate if that is in the system;
otherwise 0 if it is orthogonal to an interior ray, and one of the two rays of a pair gets 1. -/
def Extra (m : W → Vec) (c : Set W) (i : Fin 3) (u : Vec) : Prop :=
  (∀ a, Ax i (m a) → a ∉ c) ∧ Pl i u ∧ (∀ w, ¬On m u w) ∧ (∀ h, Pl i (m h) → dot u (m h) = 0 → h ∉ c) ∧
    ((∃ h, Pl i (m h) ∧ dot u (m h) = 0) ∨ col (Open m i) i u)

/-- The colouring. -/
def ext (m : W → Vec) (c : Set W) (u : Vec) : Prop := (∃ w ∈ c, On m u w) ∨ ∃ i, Extra m c i u

variable (M : IsModel m)
include M

lemma open_free (i : Fin 3) : ∀ r ∈ Open m i, ∀ s ∈ Open m i, ¬Opp i r s := by
  rintro _ ⟨w, rfl, hw, hn⟩ _ ⟨w', rfl, hw', -⟩
  exact ((M.contact w hw i).resolve_left hn).1 w' hw'

/-- An interior ray orthogonal to a further ray of a plane is in `Open`, and the mate is not in the system. -/
lemma open_of {i : Fin 3} {u : Vec} (hu : Pl i u) (hn : ∀ w, ¬On m u w) {w : W} (hw : ∀ j, m w j ≠ 0) (h : dot u (m w) = 0) :
    m w ∈ Open m i ∧ ∀ h, Pl i (m h) → dot u (m h) ≠ 0 := by
  have h1 : ¬∃ h, Pl i (m h) ∧ dot (m h) (m w) = 0 := by
    rintro ⟨g, hg, h0⟩
    obtain ⟨j, hj⟩ := exists_ne i
    exact hn g (plane_unique hu hg ⟨j, hj, hw j⟩ h h0)
  refine ⟨⟨w, rfl, hw, h1⟩, fun g hg h0 => ?_⟩
  exact ((M.contact w hw i).resolve_left h1).2 g hg ((mate_iff hg hu (by rw [dot_comm]; exact h0) _).1 h)

lemma ext_indep {c : Set W} (ind : ∀ v ∈ c, ∀ w ∈ c, dot (m v) (m w) ≠ 0) {u w : Vec} (h : dot u w = 0) (hu : ext m c u)
    (hw : ext m c w) : False := by
  have mix : ∀ {u w : Vec}, dot u w = 0 → (∃ v ∈ c, On m w v) → (∃ i, Extra m c i u) → False := by
    rintro u w h ⟨v, hv, ov⟩ ⟨i, h1, h2, h3, h4, h5⟩
    have h0 : dot u (m v) = 0 := by rw [dot_comm] at h ⊢; exact ov.dot.1 h
    rcases h2.of_dot h0 (M.ne v) with q | q | q
    · obtain ⟨o1, o2⟩ := open_of M h2 h3 q h0
      rcases h5 with ⟨g, hg, hg'⟩ | h5
      · exact o2 g hg hg'
      · exact h5.1 ⟨_, o1, h0⟩
    · exact h4 v q h0 hv
    · exact h1 v q hv
  have h' : dot w u = 0 := by rw [dot_comm]; exact h
  rcases hu with hu | hu <;> rcases hw with hw | hw
  · obtain ⟨v, hv, ov⟩ := hu
    obtain ⟨v', hv', ov'⟩ := hw
    refine ind v hv v' hv' (ov.dot.1 ?_)
    rw [dot_comm]; exact ov'.dot.1 h'
  · exact mix h' hu hw
  · exact mix h hw hu
  · obtain ⟨i, -, h2, h3, -, h5⟩ := hu
    obtain ⟨j, -, k2, k3, -, k5⟩ := hw
    have w0 : w ≠ 0 := fun e => by obtain ⟨l, hl⟩ := exists_ne j; exact k2.2 l hl (by simp [e])
    have : Pl i w := by
      rcases h2.of_dot h w0 with q | q | q
      · exact absurd k2.1 (q j)
      · exact q
      · by_cases hij : j = i
        · subst hij; exact absurd k2.1 q.1
        · obtain ⟨l, -, -, hl, hl', -⟩ : ∃ l k : Fin 3, l ≠ k ∧ l ≠ i ∧ l ≠ j ∧ True := by
            clear h2 h3 h5 k2 k3 k5 q; revert i j; decide
          exact absurd (q.2 l hl) (k2.2 l hl')
    have : j = i := by by_contra e; exact this.2 j e k2.1
    subst this
    have no : ∀ {u w : Vec}, Pl j u → Pl j w → dot u w = 0 → (∀ v, ¬On m w v) → ¬∃ h, Pl j (m h) ∧ dot u (m h) = 0 := by
      rintro u w a b h0 hn ⟨g, hg, hg'⟩
      obtain ⟨l, hl⟩ := exists_ne j
      exact hn g (plane_unique b hg ⟨l, hl, a.2 l hl⟩ (by rw [dot_comm]; exact h0) (by rw [dot_comm]; exact hg'))
    have a := h5.resolve_left (no h2 k2 h k3)
    have b := k5.resolve_left (no k2 h2 h' h3)
    rcases mate_col (open_free M j) h2 k2 h with q | q
    exacts [q.2 b, q.1 a]

/-- Three pairwise orthogonal vectors, the first on an axis: one is 1, or they are the base `β` of the system. -/
lemma ext_axis {c : Set W} {β : Finset W} [DecidableEq W]
    (hit : ∀ u v w, dot (m u) (m v) = 0 → dot (m u) (m w) = 0 → dot (m v) (m w) = 0 → u ∈ c ∨ v ∈ c ∨ w ∈ c ∨ β ⊆ {u, v, w})
    {u v w : Vec} (v0 : v ≠ 0) (w0 : w ≠ 0) {b : Fin 3} (hu : Ax b u) (uv : dot u v = 0) (uw : dot u w = 0) (vw : dot v w = 0) :
    ext m c u ∨ ext m c v ∨ ext m c w ∨ ∀ z ∈ β, On m u z ∨ On m v z ∨ On m w z := by
  have onax : ∀ {b : Fin 3} {u : Vec}, Ax b u → ∃ a, On m u a := by
    intro b u hu
    obtain ⟨a, ha⟩ := M.axes b
    refine ⟨a, u b / m a b, div_ne_zero hu.1 ha.1, ?_⟩
    ext l
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hl : l = b
    · subst hl; rw [div_mul_cancel₀ _ ha.1]
    · rw [hu.2 l hl, ha.2 l hl, mul_zero]
  have full : (∃ a, On m u a) → (∃ a, On m v a) → (∃ a, On m w a) →
      ext m c u ∨ ext m c v ∨ ext m c w ∨ ∀ z ∈ β, On m u z ∨ On m v z ∨ On m w z := by
    rintro ⟨a, ha⟩ ⟨a', ha'⟩ ⟨a'', ha''⟩
    have red : ∀ {u v : Vec} {a a' : W}, On m u a → On m v a' → dot u v = 0 → dot (m a) (m a') = 0 := by
      intro u v a a' h h' h0
      have := h.dot.1 h0
      rw [dot_comm] at this ⊢
      exact h'.dot.1 this
    rcases hit a a' a'' (red ha ha' uv) (red ha ha'' uw) (red ha' ha'' vw) with h | h | h | h
    · exact Or.inl (Or.inl ⟨a, h, ha⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨a', h, ha'⟩))
    · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨a'', h, ha''⟩)))
    · refine Or.inr (Or.inr (Or.inr fun z hz => ?_))
      have := h hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [Or.inl ha, Or.inr (Or.inl ha'), Or.inr (Or.inr ha'')]
  have h1 := hu.zero uv
  have h2 := hu.zero uw
  rcases classify v0 with h | ⟨i, h⟩ | ⟨d, h⟩
  · exact absurd h1 (h b)
  · have : i = b := by by_contra e; exact h.2 b (Ne.symm e) h1
    subst this
    rcases h.of_dot vw w0 with h3 | h3 | h3
    · exact absurd h2 (h3 i)
    · by_cases ax : ∀ a, Ax i (m a) → a ∉ c
      · obtain ⟨l, hl⟩ := exists_ne i
        have wv : dot w v = 0 := by rw [dot_comm]; exact vw
        have half : ∀ {v w : Vec}, Pl i v → Pl i w → dot v w = 0 → (∃ a, On m v a) → (¬∃ a, On m w a) →
            ext m c v ∨ ext m c w := by
          rintro v w hv hw h0 ⟨a, ha⟩ hn
          by_cases k : ∃ g, Pl i (m g) ∧ dot w (m g) = 0 ∧ g ∈ c
          · obtain ⟨g, g1, g2, g3⟩ := k
            exact Or.inl (Or.inl ⟨g, g3, plane_unique hv g1 ⟨l, hl, hw.2 l hl⟩ h0 (by rw [dot_comm]; exact g2)⟩)
          · push Not at k hn
            exact Or.inr (Or.inr ⟨i, ax, hw, hn, k, Or.inl ⟨a, ha.pl.1 hv, by rw [dot_comm]; exact ha.dot.1 h0⟩⟩)
        by_cases q1 : ∃ a, On m v a <;> by_cases q2 : ∃ a, On m w a
        · exact full (onax hu) q1 q2
        · rcases half h h3 vw q1 q2 with r | r
          exacts [Or.inr (Or.inl r), Or.inr (Or.inr (Or.inl r))]
        · rcases half h3 h wv q2 q1 with r | r
          exacts [Or.inr (Or.inr (Or.inl r)), Or.inr (Or.inl r)]
        · have no : ∀ {u w : Vec}, Pl i u → Pl i w → dot u w = 0 → (¬∃ v, On m w v) → ∀ h, Pl i (m h) → dot u (m h) ≠ 0 := by
            rintro u w a b h0 hn g hg hg'
            exact hn ⟨g, plane_unique b hg ⟨l, hl, a.2 l hl⟩ (by rw [dot_comm]; exact h0) (by rw [dot_comm]; exact hg')⟩
          have n1 := no h h3 vw q2
          have n2 := no h3 h wv q1
          push Not at q1 q2
          rcases mate_col (open_free M i) h h3 vw with q | q
          · exact Or.inr (Or.inl (Or.inr ⟨i, ax, h, q1, fun g hg h0 => absurd h0 (n1 g hg), Or.inr q.1⟩))
          · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨i, ax, h3, q2, fun g hg h0 => absurd h0 (n2 g hg), Or.inr q.2⟩)))
      · push Not at ax
        obtain ⟨a, ha, hac⟩ := ax
        refine Or.inl (Or.inl ⟨a, hac, u i / m a i, div_ne_zero hu.1 ha.1, ?_⟩)
        ext l
        simp only [Pi.smul_apply, smul_eq_mul]
        by_cases hl : l = i
        · subst hl; rw [div_mul_cancel₀ _ ha.1]
        · rw [hu.2 l hl, ha.2 l hl, mul_zero]
    · exact absurd h2 h3.1
  · have h3 := h.zero vw
    have hbd : b ≠ d := by rintro rfl; exact h.1 h1
    obtain ⟨g, gb, gd, hall⟩ : ∃ g : Fin 3, g ≠ b ∧ g ≠ d ∧ ∀ l, l ≠ g → l = b ∨ l = d := by
      clear h hu h1 h2 h3; revert b d; decide
    have h4 : ∀ l, l ≠ g → w l = 0 := fun l hl => by rcases hall l hl with rfl | rfl <;> assumption
    refine full (onax hu) (onax h) (onax (b := g) ⟨fun e => w0 (_root_.funext fun l => ?_), h4⟩)
    by_cases hl : l = g
    · subst hl; exact e
    · exact h4 l hl

/-- **Every needed base of the system is listed.**  `c`: a set of rays of the system without right angles that meets every
orthogonal triple of the system except `β`. -/
theorem needed_listed [DecidableEq W] {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T)
    (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e)
    (rest : ∀ t ∈ residual x T e, ∀ v ∈ t, ∃ w, On m (coords e (x v)) w) {c : Set W} {β : Finset W}
    (ind : ∀ v ∈ c, ∀ w ∈ c, dot (m v) (m w) ≠ 0)
    (hit : ∀ u v w, dot (m u) (m v) = 0 → dot (m u) (m w) = 0 → dot (m v) (m w) = 0 → u ∈ c ∨ v ∈ c ∨ w ∈ c ∨ β ⊆ {u, v, w}) :
    ∃ t ∈ T, ∀ w ∈ β, ∃ v ∈ t, On m (coords e (x v)) w := by
  classical
  obtain ⟨t, ht, miss⟩ := hK {v | ext m c (coords e (x v))} (fun v hv w hw _ h0 =>
    ext_indep M ind (by rw [← inner_eq_dot he]; exact h0) hv hw)
  refine ⟨t, ht, ?_⟩
  obtain ⟨h3, h0, ho⟩ := hT t ht
  have o : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → dot (coords e (x p)) (coords e (x q)) = 0 := fun p hp q hq hpq => by
    rw [← inner_eq_dot he]; exact ho p hp q hq hpq
  by_cases hr : t ∈ residual x T e
  · obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 h3
    have mu : u ∈ ({u, v, w} : Finset V) := by simp
    have mv : v ∈ ({u, v, w} : Finset V) := by simp
    have mw : w ∈ ({u, v, w} : Finset V) := by simp
    obtain ⟨a, ha⟩ := rest _ hr u mu
    obtain ⟨a', ha'⟩ := rest _ hr v mv
    obtain ⟨a'', ha''⟩ := rest _ hr w mw
    have red : ∀ {u v : Vec} {a a' : W}, On m u a → On m v a' → dot u v = 0 → dot (m a) (m a') = 0 := by
      intro u v a a' h h' h0
      have := h.dot.1 h0
      rw [dot_comm] at this ⊢
      exact h'.dot.1 this
    rcases hit a a' a'' (red ha ha' (o u mu v mv uv)) (red ha ha'' (o u mu w mw uw)) (red ha' ha'' (o v mv w mw vw)) with
      h | h | h | h
    · exact absurd (Or.inl ⟨a, h, ha⟩) (miss u mu)
    · exact absurd (Or.inl ⟨a', h, ha'⟩) (miss v mv)
    · exact absurd (Or.inl ⟨a'', h, ha''⟩) (miss w mw)
    · intro z hz
      have := h hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      exacts [⟨u, mu, ha⟩, ⟨v, mv, ha'⟩, ⟨w, mw, ha''⟩]
  · rw [mem_residual] at hr
    push Not at hr
    obtain ⟨u, hu, b, hb⟩ := hr ht
    have hb := ax_of_onLine he (h0 u hu) hb
    obtain ⟨v, w, hvw, e1⟩ : ∃ v w, v ≠ w ∧ t.erase u = {v, w} :=
      Finset.card_eq_two.1 (by rw [Finset.card_erase_of_mem hu, h3])
    have hv : v ∈ t ∧ v ≠ u := by
      have : v ∈ t.erase u := by rw [e1]; simp
      rw [Finset.mem_erase] at this; exact this.symm
    have hw : w ∈ t ∧ w ≠ u := by
      have : w ∈ t.erase u := by rw [e1]; simp
      rw [Finset.mem_erase] at this; exact this.symm
    rcases ext_axis M hit (coords_ne he (h0 v hv.1)) (coords_ne he (h0 w hw.1)) hb (o u hu v hv.1 hv.2.symm)
      (o u hu w hw.1 hw.2.symm) (o v hv.1 w hw.1 hvw) with h | h | h | h
    · exact absurd h (miss u hu)
    · exact absurd h (miss v hv.1)
    · exact absurd h (miss w hw.1)
    · intro z hz
      rcases h z hz with h | h | h
      exacts [⟨u, hu, h⟩, ⟨v, hv.1, h⟩, ⟨w, hw.1, h⟩]

end

end EssentialBases
