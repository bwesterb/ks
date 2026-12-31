import StarsApart.Space

/-! # The selection: following the chain, and one sign everywhere else (proofs) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace StarsApart

variable {V : Type} {x : V → E} {X Y f : V} {T : Set (Finset V)} {H U W : E}

/-! ### Bases -/

theorem base_orth {t : Finset V} (ht : IsBase x t) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) : ⟪x a, x b⟫_ℝ = 0 := (ht.1 ha hb h).2

/-- The third ray of a base. -/
theorem split {t : Finset V} (ht : IsBase x t) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) :
    ∃ c ∈ t, c ≠ a ∧ c ≠ b ∧ ∀ w ∈ t, w = a ∨ w = b ∨ w = c := by
  classical
  have h3 := ht.2
  have hs : ({a, b} : Finset V) ⊆ t := by intro w; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl) <;> assumption
  have hc : (t \ {a, b}).card = 1 := by rw [Finset.card_sdiff_of_subset hs, h3, Finset.card_pair h]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hc
  have k : ∀ w, w ∈ t \ {a, b} ↔ w = c := by intro w; rw [hc, Finset.mem_singleton]
  have hc' := (k c).2 rfl
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc' k
  exact ⟨c, hc'.1, hc'.2.1, hc'.2.2, fun w hw => by have := k w; tauto⟩

theorem another {t : Finset V} (ht : IsBase x t) (a : V) : ∃ b ∈ t, b ≠ a :=
  Finset.exists_mem_ne (by rw [ht.2]; norm_num) a

/-- Leaves of the star through `X`. -/
def LeafAt (T : Set (Finset V)) (X a : V) : Prop := ∃ t ∈ T, X ∈ t ∧ a ∈ t ∧ a ≠ X

theorem Stars.symm (S : Stars x X Y T) : Stars x Y X T :=
  ⟨S.rays, S.ne.symm, S.base, fun t ht => (S.centre t ht).symm, fun t ht h => S.notBoth t ht h.symm⟩

theorem Stars.leaf_perp (S : Stars x X Y T) {a : V} (h : LeafAt T X a) : ⟪x a, x X⟫_ℝ = 0 := by
  obtain ⟨t, ht, hX, ha, hn⟩ := h; exact base_orth (S.base t ht) ha hX hn

theorem Stars.leaf_iff (S : Stars x X Y T) (a : V) : Leaf T X Y a ↔ LeafAt T X a ∨ LeafAt T Y a := by
  constructor
  · rintro ⟨t, ht, ha, h1, h2⟩
    rcases S.centre t ht with h | h
    exacts [Or.inl ⟨t, ht, h, ha, h1⟩, Or.inr ⟨t, ht, h, ha, h2⟩]
  · rintro (⟨t, ht, h, ha, h1⟩ | ⟨t, ht, h, ha, h1⟩)
    exacts [⟨t, ht, ha, h1, fun e => S.notBoth t ht ⟨h, e ▸ ha⟩⟩, ⟨t, ht, ha, fun e => S.notBoth t ht ⟨e ▸ ha, h⟩, h1⟩]

/-- A leaf at `X` has a mate in its base. -/
theorem Stars.mate (S : Stars x X Y T) {a : V} (h : LeafAt T X a) : ∃ b, LeafAt T X b ∧ ⟪x a, x b⟫_ℝ = 0 ∧ ∃ t ∈ T, X ∈ t ∧ a ∈ t ∧ b ∈ t := by
  obtain ⟨t, ht, hX, ha, hn⟩ := h
  obtain ⟨b, hb, b1, b2, -⟩ := split (S.base t ht) hX ha hn.symm
  exact ⟨b, ⟨t, ht, hX, hb, b1⟩, base_orth (S.base t ht) ha hb b2.symm, t, ht, hX, ha, hb⟩

theorem eq_of_smul (hx : IsRays x) {a b : V} {r : ℝ} (h : x b = r • x a) : a = b := by
  by_contra e; exact hx.not_parallel a b e r h

theorem ray_ne (hx : IsRays x) {a b : V} (h : a ≠ b) : ∀ r : ℝ, x b ≠ r • x a := hx.not_parallel a b h

/-- `CanSelect` with the addition that only `f` and leaves get a 1. -/
def SelectIn (x : V → E) (T : Set (Finset V)) (X Y f : V) : Prop :=
  ∃ c : Set V, NoRightAngle x c ∧ f ∈ c ∧ X ∉ c ∧ Y ∉ c ∧ (∀ t ∈ T, ∃ a ∈ t, a ∈ c) ∧ ∀ a ∈ c, a = f ∨ Leaf T X Y a

theorem SelectIn.can (h : SelectIn x T X Y f) : CanSelect x T X Y f := by
  obtain ⟨c, h1, h2, h3, h4, h5, -⟩ := h; exact ⟨c, h1, h2, h3, h4, h5⟩

/-- Rules for the two stars that fit together give a selection. -/
theorem build (S : Stars x X Y T) (fX : f ≠ X) (fY : f ≠ Y) (GX GY : V → Prop)
    (cX : ∀ a b, LeafAt T X a → LeafAt T X b → ⟪x a, x b⟫_ℝ = 0 → GX a ∨ GX b)
    (cY : ∀ a b, LeafAt T Y a → LeafAt T Y b → ⟪x a, x b⟫_ℝ = 0 → GY a ∨ GY b)
    (iX : ∀ a b, LeafAt T X a → LeafAt T X b → GX a → GX b → ⟪x a, x b⟫_ℝ ≠ 0)
    (iY : ∀ a b, LeafAt T Y a → LeafAt T Y b → GY a → GY b → ⟪x a, x b⟫_ℝ ≠ 0)
    (iXY : ∀ a b, LeafAt T X a → LeafAt T Y b → GX a → GY b → ⟪x a, x b⟫_ℝ ≠ 0)
    (jX : ∀ a, LeafAt T X a → GX a → ⟪x f, x a⟫_ℝ ≠ 0) (jY : ∀ a, LeafAt T Y a → GY a → ⟪x f, x a⟫_ℝ ≠ 0) : SelectIn x T X Y f := by
  have ff : ⟪x f, x f⟫_ℝ ≠ 0 := (BowTies.inner_self_pos (S.rays.ne_zero f)).ne'
  have LX : ∀ {a}, LeafAt T X a → a ≠ X ∧ a ≠ Y := fun h => by obtain ⟨-, -, -, h⟩ := (S.leaf_iff _).2 (Or.inl h); exact h
  have LY : ∀ {a}, LeafAt T Y a → a ≠ X ∧ a ≠ Y := fun h => by obtain ⟨-, -, -, h⟩ := (S.leaf_iff _).2 (Or.inr h); exact h
  refine ⟨{a | a = f ∨ (LeafAt T X a ∧ GX a) ∨ (LeafAt T Y a ∧ GY a)}, ?_, Or.inl rfl, ?_, ?_, ?_, ?_⟩
  · rintro a (rfl | ⟨a1, a2⟩ | ⟨a1, a2⟩) b (rfl | ⟨b1, b2⟩ | ⟨b1, b2⟩) -
    · exact ff
    · exact jX b b1 b2
    · exact jY b b1 b2
    · exact fun e => jX a a1 a2 (sy e)
    · exact iX a b a1 b1 a2 b2
    · exact iXY a b a1 b1 a2 b2
    · exact fun e => jY a a1 a2 (sy e)
    · exact fun e => iXY b a b1 a1 b2 a2 (sy e)
    · exact iY a b a1 b1 a2 b2
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    exacts [fX h.symm, (LX h).1 rfl, (LY h).1 rfl]
  · rintro (h | ⟨h, -⟩ | ⟨h, -⟩)
    exacts [fY h.symm, (LX h).2 rfl, (LY h).2 rfl]
  · intro t ht
    have go : ∀ Z, Z ∈ t → ∃ a b, a ∈ t ∧ b ∈ t ∧ LeafAt T Z a ∧ LeafAt T Z b ∧ ⟪x a, x b⟫_ℝ = 0 := by
      intro Z hZ
      obtain ⟨a, ha, h1⟩ := another (S.base t ht) Z
      obtain ⟨b, hb, b1, b2, -⟩ := split (S.base t ht) hZ ha h1.symm
      exact ⟨a, b, ha, hb, ⟨t, ht, hZ, ha, h1⟩, ⟨t, ht, hZ, hb, b1⟩, base_orth (S.base t ht) ha hb b2.symm⟩
    rcases S.centre t ht with h | h
    · obtain ⟨a, b, ha, hb, la, lb, o⟩ := go X h
      rcases cX a b la lb o with g | g
      exacts [⟨a, ha, Or.inr (Or.inl ⟨la, g⟩)⟩, ⟨b, hb, Or.inr (Or.inl ⟨lb, g⟩)⟩]
    · obtain ⟨a, b, ha, hb, la, lb, o⟩ := go Y h
      rcases cY a b la lb o with g | g
      exacts [⟨a, ha, Or.inr (Or.inr ⟨la, g⟩)⟩, ⟨b, hb, Or.inr (Or.inr ⟨lb, g⟩)⟩]
  · rintro a (h | ⟨h, -⟩ | ⟨h, -⟩)
    exacts [Or.inl h, Or.inr ((S.leaf_iff a).2 (Or.inl h)), Or.inr ((S.leaf_iff a).2 (Or.inr h))]

/-! ### Signs of coordinates -/

/-- Slope `u/h` in `[0, ∞)`. -/
def Pos0 (h u : ℝ) : Prop := h ≠ 0 ∧ 0 ≤ h * u

theorem pos_cover {h u h' u' : ℝ} (n : ¬(h = 0 ∧ u = 0)) (n' : ¬(h' = 0 ∧ u' = 0)) (o : u * u' + h * h' = 0) : Pos0 h u ∨ Pos0 h' u' := by
  unfold Pos0
  by_cases e : h = 0
  · have hu : u ≠ 0 := fun k => n ⟨e, k⟩
    have : u' = 0 := by rw [e, zero_mul, add_zero] at o; exact (mul_eq_zero.1 o).resolve_left hu
    exact Or.inr ⟨fun k => n' ⟨k, this⟩, by rw [this, mul_zero]⟩
  by_cases k : 0 ≤ h * u
  · exact Or.inl ⟨e, k⟩
  · right
    have h2 : (h * u) * (h' * u') ≤ 0 := by
      have : (h * u) * (h' * u') = -(h * h') ^ 2 := by linear_combination h * h' * o
      rw [this]; nlinarith [sq_nonneg (h * h')]
    refine ⟨fun k' => ?_, by by_contra k'; nlinarith [mul_pos_of_neg_of_neg (not_le.1 k) (not_le.1 k')]⟩
    rw [k', mul_zero, add_zero] at o
    rcases mul_eq_zero.1 o with q | q
    · exact k (by rw [q, mul_zero])
    · exact n' ⟨k', q⟩

theorem pos_cross {h u h' u' p : ℝ} (hp : 0 ≤ p) (a : Pos0 h u) (b : Pos0 h' u') : h * h' + p * (u * u') ≠ 0 := by
  intro e
  have h1 : 0 < (h * h') ^ 2 := by have := mul_ne_zero a.1 b.1; positivity
  have h2 : 0 ≤ p * ((h * u) * (h' * u')) := mul_nonneg hp (mul_nonneg a.2 b.2)
  have : (h * h') ^ 2 + p * ((h * u) * (h' * u')) = h * h' * (h * h' + p * (u * u')) := by ring
  rw [e, mul_zero] at this; linarith

theorem pos_f {h u c s : ℝ} (hc : c ≠ 0) (hcs : 0 ≤ c * s) (a : Pos0 h u) : u * s + h * c ≠ 0 := by
  have := pos_cross (p := 1) zero_le_one a ⟨hc, hcs⟩
  intro e; apply this; linarith

section
variable (S : Stars x X Y T) (A : Axes (x X) (x Y) H U W)
include S A

theorem coord_ne {a : V} (h : LeafAt T X a) : ¬(⟪x a, H⟫_ℝ = 0 ∧ ⟪x a, U⟫_ℝ = 0) := fun ⟨h1, h2⟩ =>
  S.rays.ne_zero a (A.zero (S.rays.ne_zero X) (S.leaf_perp h) h2 h1)

theorem same_inner {a : V} (h : LeafAt T X a) (z : E) : ⟪x a, z⟫_ℝ = ⟪x a, U⟫_ℝ * ⟪z, U⟫_ℝ + ⟪x a, H⟫_ℝ * ⟪z, H⟫_ℝ :=
  A.innerX (S.rays.ne_zero X) (S.leaf_perp h) z

theorem cross_inner {a b : V} (h : LeafAt T X a) (h' : LeafAt T Y b) :
    ⟪x a, x b⟫_ℝ = ⟪x a, H⟫_ℝ * ⟪x b, H⟫_ℝ + ⟪U, W⟫_ℝ * (⟪x a, U⟫_ℝ * ⟪x b, W⟫_ℝ) :=
  A.cross (S.rays.ne_zero X) (S.rays.ne_zero Y) (S.leaf_perp h) (S.symm.leaf_perp h')

/-- `c` is not 0 or `s` is not 0. -/
theorem f_ne (fX : f ≠ X) (hc : ⟪x f, H⟫_ℝ = 0) : ⟪x f, U⟫_ℝ ≠ 0 := by
  intro hs
  obtain ⟨r, h⟩ := BowTies.third (ne_of_unit A.nU) (ne_of_unit A.nH) (S.rays.ne_zero X) A.UH (sy A.XU) (sy A.XH) hs hc
  exact fX (eq_of_smul S.rays h).symm

/-- One sign for both stars. -/
theorem select_same (fX : f ≠ X) (fY : f ≠ Y) (hc : ⟪x f, H⟫_ℝ ≠ 0) (hs : 0 ≤ ⟪x f, H⟫_ℝ * ⟪x f, U⟫_ℝ) (ht : 0 ≤ ⟪x f, H⟫_ℝ * ⟪x f, W⟫_ℝ) :
    SelectIn x T X Y f := by
  refine build S fX fY (fun a => Pos0 ⟪x a, H⟫_ℝ ⟪x a, U⟫_ℝ) (fun a => Pos0 ⟪x a, H⟫_ℝ ⟪x a, W⟫_ℝ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b la lb o; exact pos_cover (coord_ne S A la) (coord_ne S A lb) (by rw [← same_inner S A la]; exact o)
  · intro a b la lb o; exact pos_cover (coord_ne S.symm A.symm la) (coord_ne S.symm A.symm lb) (by rw [← same_inner S.symm A.symm la]; exact o)
  · intro a b la lb ga gb; rw [same_inner S A la, add_comm]; simpa using pos_cross zero_le_one ga gb
  · intro a b la lb ga gb; rw [same_inner S.symm A.symm la, add_comm]; simpa using pos_cross zero_le_one ga gb
  · intro a b la lb ga gb; rw [cross_inner S A la lb]; exact pos_cross A.pos ga gb
  · intro a la ga; rw [real_inner_comm, same_inner S A la]; exact pos_f hc hs ga
  · intro a la ga; rw [real_inner_comm, same_inner S.symm A.symm la]; exact pos_f hc ht ga

/-- `f` in the plane of `X` and `Y`: here the common perpendicular `H` must be 0. -/
theorem select_plane (fX : f ≠ X) (fY : f ≠ Y) (hp : 0 < ⟪U, W⟫_ℝ) (hc : ⟪x f, H⟫_ℝ = 0) : SelectIn x T X Y f := by
  have sw : ∀ {h u : ℝ}, ¬(h = 0 ∧ u = 0) → ¬(u = 0 ∧ h = 0) := fun n k => n k.symm
  refine build S fX fY (fun a => Pos0 ⟪x a, U⟫_ℝ ⟪x a, H⟫_ℝ) (fun a => Pos0 ⟪x a, W⟫_ℝ ⟪x a, H⟫_ℝ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b la lb o; exact pos_cover (sw (coord_ne S A la)) (sw (coord_ne S A lb)) (by rw [add_comm, ← same_inner S A la]; exact o)
  · intro a b la lb o
    exact pos_cover (sw (coord_ne S.symm A.symm la)) (sw (coord_ne S.symm A.symm lb)) (by rw [add_comm, ← same_inner S.symm A.symm la]; exact o)
  · intro a b la lb ga gb; rw [same_inner S A la]; simpa using pos_cross zero_le_one ga gb
  · intro a b la lb ga gb; rw [same_inner S.symm A.symm la]; simpa using pos_cross zero_le_one ga gb
  · intro a b la lb ga gb; rw [cross_inner S A la lb]
    have h1 := mul_ne_zero ga.1 gb.1
    have h2 := mul_nonneg ga.2 gb.2
    intro e
    have h3 : 0 < ⟪U, W⟫_ℝ * (⟪x a, U⟫_ℝ * ⟪x b, W⟫_ℝ) ^ 2 := by positivity
    have : ⟪x a, U⟫_ℝ * ⟪x b, W⟫_ℝ * (⟪x a, H⟫_ℝ * ⟪x b, H⟫_ℝ + ⟪U, W⟫_ℝ * (⟪x a, U⟫_ℝ * ⟪x b, W⟫_ℝ)) = 0 := by rw [e, mul_zero]
    linarith
  · intro a la ga; rw [real_inner_comm, same_inner S A la, hc, mul_zero, add_zero]; exact mul_ne_zero ga.1 (f_ne S A fX hc)
  · intro a la ga; rw [real_inner_comm, same_inner S.symm A.symm la, hc, mul_zero, add_zero]; exact mul_ne_zero ga.1 (f_ne S.symm A.symm fY hc)

/-- If `X ⊥ Y` no leaf has a coordinate 0. -/
theorem perp_leaf (hp : ⟪U, W⟫_ℝ = 0) {a : V} (la : LeafAt T X a) : ⟪x a, H⟫_ℝ ≠ 0 ∧ ⟪x a, U⟫_ℝ ≠ 0 := by
  have hYU : ∃ r : ℝ, r ≠ 0 ∧ x Y = r • U := par (ne_of_unit A.nW) (ne_of_unit A.nH) A.WH (ne_of_unit A.nU) (S.rays.ne_zero Y) hp A.UH A.YW A.YH
  obtain ⟨r, r0, hr⟩ := hYU
  have no : ∀ {b}, LeafAt T X b → ⟪x b, H⟫_ℝ ≠ 0 := by
    intro b lb h0
    obtain ⟨q, q0, hq⟩ := par (S.rays.ne_zero X) (ne_of_unit A.nH) A.XH (S.rays.ne_zero Y) (S.rays.ne_zero b)
      (by rw [hr, real_inner_smul_left, sy A.XU, mul_zero]) A.YH (S.leaf_perp lb) h0
    have := eq_of_smul S.rays hq
    exact ((S.leaf_iff b).2 (Or.inl lb)).choose_spec.2.2.2 this.symm
  refine ⟨no la, fun h0 => ?_⟩
  obtain ⟨b, lb, o, -⟩ := S.mate la
  rw [same_inner S A la, h0, zero_mul, zero_add] at o
  exact (mul_ne_zero (no la) (no lb)) o

/-- `X ⊥ Y`: every `f` can be selected. -/
theorem select_perp (fX : f ≠ X) (fY : f ≠ Y) (hp : ⟪U, W⟫_ℝ = 0) : SelectIn x T X Y f := by
  have hp' : ⟪W, U⟫_ℝ = 0 := sy hp
  -- the sign for one star
  have sg : ∀ c s : ℝ, ∃ e : ℝ, e ≠ 0 ∧ 0 ≤ e * (c * s) := fun c s => by
    rcases le_total 0 (c * s) with h | h
    exacts [⟨1, one_ne_zero, by linarith⟩, ⟨-1, by norm_num, by linarith⟩]
  obtain ⟨e, e0, he⟩ := sg ⟪x f, H⟫_ℝ ⟪x f, U⟫_ℝ
  obtain ⟨d, d0, hd⟩ := sg ⟪x f, H⟫_ℝ ⟪x f, W⟫_ℝ
  have cov : ∀ {e h u h' u' : ℝ}, e ≠ 0 → h ≠ 0 → u ≠ 0 → h' ≠ 0 → u' ≠ 0 → u * u' + h * h' = 0 → 0 < e * (h * u) ∨ 0 < e * (h' * u') := by
    intro e h u h' u' e0 h0 u0 h0' u0' o
    by_contra k; push Not at k
    have : (e * (h * u)) * (e * (h' * u')) = -(e * (h * h')) ^ 2 := by linear_combination e ^ 2 * h * h' * o
    have h1 : 0 < (e * (h * h')) ^ 2 := by positivity
    nlinarith [mul_nonneg_of_nonpos_of_nonpos k.1 k.2]
  have ind : ∀ {e h u h' u' : ℝ}, 0 < e * (h * u) → 0 < e * (h' * u') → u * u' + h * h' ≠ 0 := by
    intro e h u h' u' a b o
    have : (e * (h * u)) * (e * (h' * u')) = -(e * (h * h')) ^ 2 := by linear_combination e ^ 2 * h * h' * o
    nlinarith [mul_pos a b, sq_nonneg (e * (h * h'))]
  have jf : ∀ {e h u c s : ℝ}, e ≠ 0 → 0 ≤ e * (c * s) → 0 < e * (h * u) → (c = 0 → s ≠ 0) → u * s + h * c ≠ 0 := by
    intro e h u c s e0 k a n o
    have : (e * (h * u)) * (e * (c * s)) = -(e * (h * c)) ^ 2 := by linear_combination e ^ 2 * h * c * o
    have h1 : (e * (h * c)) ^ 2 = 0 := le_antisymm (by nlinarith [mul_nonneg a.le k]) (sq_nonneg _)
    have h2 : e * (h * c) = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
    have hh : h ≠ 0 := by rintro rfl; simp at a
    have hu : u ≠ 0 := by rintro rfl; simp at a
    have hc : c = 0 := by simpa [e0, hh] using h2
    rw [hc, mul_zero, add_zero] at o
    exact n hc ((mul_eq_zero.1 o).resolve_left hu)
  refine build S fX fY (fun a => 0 < e * (⟪x a, H⟫_ℝ * ⟪x a, U⟫_ℝ)) (fun a => 0 < d * (⟪x a, H⟫_ℝ * ⟪x a, W⟫_ℝ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b la lb o
    obtain ⟨a1, a2⟩ := perp_leaf S A hp la
    obtain ⟨b1, b2⟩ := perp_leaf S A hp lb
    exact cov e0 a1 a2 b1 b2 (by rw [← same_inner S A la]; exact o)
  · intro a b la lb o
    obtain ⟨a1, a2⟩ := perp_leaf S.symm A.symm hp' la
    obtain ⟨b1, b2⟩ := perp_leaf S.symm A.symm hp' lb
    exact cov d0 a1 a2 b1 b2 (by rw [← same_inner S.symm A.symm la]; exact o)
  · intro a b la lb ga gb; rw [same_inner S A la]; exact ind ga gb
  · intro a b la lb ga gb; rw [same_inner S.symm A.symm la]; exact ind ga gb
  · intro a b la lb _ _; rw [cross_inner S A la lb, hp, zero_mul, add_zero]
    exact mul_ne_zero (perp_leaf S A hp la).1 (perp_leaf S.symm A.symm hp' lb).1
  · intro a la ga; rw [real_inner_comm, same_inner S A la]; exact jf e0 he ga (f_ne S A fX)
  · intro a la ga; rw [real_inner_comm, same_inner S.symm A.symm la]; exact jf d0 hd ga (f_ne S.symm A.symm fY)

end

/-! ### The case with a chain -/

/-- `a` is the leaf of the `k`-th projection, and all projections up to it are leaves. -/
def Forced (x : V → E) (T : Set (Finset V)) (X Y f a : V) (k : ℕ) : Prop :=
  (∃ r : ℝ, r ≠ 0 ∧ x a = r • chain (x X) (x Y) (x f) k) ∧ HasChain x T X Y f (k + 1)

/-- Next step of the chain: if `b, b'` is the pair of leaves of a base at the centre `alt X Y k`, and `b` is perpendicular to the previous projection
(to `f` for `k = 0`), then `b'` is the leaf of the `k`-th projection. -/
theorem next (hx : IsRays x) {k : ℕ} {b b' : V} (hch : chain (x X) (x Y) (x f) k ≠ 0) (hb : ⟪x b, x (alt X Y k)⟫_ℝ = 0) (hb' : ⟪x b', x (alt X Y k)⟫_ℝ = 0)
    (o : ⟪x b', x b⟫_ℝ = 0) (h : ⟪chain (x X) (x Y) (x f) k, x b⟫_ℝ = 0) : ∃ r : ℝ, r ≠ 0 ∧ x b' = r • chain (x X) (x Y) (x f) k := by
  refine par (hx.ne_zero (alt X Y k)) (hx.ne_zero b) (sy hb) hch (hx.ne_zero b') ?_ h hb' o
  have := chain_perp (f := x f) (hx.ne_zero X) (hx.ne_zero Y) k
  unfold alt at this ⊢; split_ifs at this ⊢ <;> exact this

theorem HasChain.succ {k : ℕ} (h : HasChain x T X Y f k) {t : Finset V} (ht : t ∈ T) (hc : alt X Y k ∈ t) {a : V} (ha : a ∈ t)
    (hr : ∃ r : ℝ, r ≠ 0 ∧ x a = r • chain (x X) (x Y) (x f) k) : HasChain x T X Y f (k + 1) := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h' | rfl
  exacts [h j h', ⟨t, ht, hc, a, ha, hr⟩]

section
variable (S : Stars x X Y T) (A : Axes (x X) (x Y) H U W)
include S A

theorem step {k : ℕ} (hc : ⟪x f, H⟫_ℝ ≠ 0) (hk : HasChain x T X Y f k) {b b' : V} {t : Finset V} (ht : t ∈ T) (hZ : alt X Y k ∈ t) (hb : b ∈ t)
    (hb' : b' ∈ t) (n : b ≠ alt X Y k) (n' : b' ≠ alt X Y k) (o : ⟪x b, x b'⟫_ℝ = 0) (h : ⟪chain (x X) (x Y) (x f) k, x b⟫_ℝ = 0) :
    Forced x T X Y f b' k := by
  have r := next S.rays (A.chain_ne (S.rays.ne_zero X) (S.rays.ne_zero Y) hc k) (base_orth (S.base t ht) hb hZ n) (base_orth (S.base t ht) hb' hZ n') (sy o) h
  exact ⟨r, hk.succ ht hZ hb' r⟩

theorem select_forced (fX : f ≠ X) (fY : f ≠ Y) (hp : 0 < ⟪U, W⟫_ℝ) (hs : 0 < ⟪x f, H⟫_ℝ * ⟪x f, U⟫_ℝ) (ht : ⟪x f, H⟫_ℝ * ⟪x f, W⟫_ℝ < 0)
    (no : ∀ k, ¬Even k → HasChain x T X Y f (k + 1) → ⟪x f, chain (x X) (x Y) (x f) k⟫_ℝ ≠ 0) : SelectIn x T X Y f := by
  have x0 := S.rays.ne_zero X
  have y0 := S.rays.ne_zero Y
  have hc : ⟪x f, H⟫_ℝ ≠ 0 := by intro h; rw [h, zero_mul] at hs; exact lt_irrefl _ hs
  -- coordinates of forced leaves
  have cX : ∀ {a k}, Even k → Forced x T X Y f a k → Pos0 ⟪x a, H⟫_ℝ ⟪x a, U⟫_ℝ := by
    rintro a k e ⟨⟨r, r0, hr⟩, -⟩
    obtain ⟨h1, h2⟩ := A.chain x0 y0 (x f) k
    rw [alt_even e] at h2
    rw [hr, real_inner_smul_left, real_inner_smul_left, h1, h2]
    exact ⟨mul_ne_zero r0 hc, by have : 0 < r ^ 2 := by positivity
                                 have h3 := mul_pos (mul_pos this (pow_pos hp k)) hs
                                 linarith⟩
  have cY : ∀ {a k}, ¬Even k → Forced x T X Y f a k → Pos0 ⟪x a, H⟫_ℝ ⟪x a, W⟫_ℝ := by
    rintro a k e ⟨⟨r, r0, hr⟩, -⟩
    obtain ⟨h1, h2⟩ := A.chain x0 y0 (x f) k
    rw [alt_odd e] at h2
    rw [hr, real_inner_smul_left, real_inner_smul_left, h1, h2]
    exact ⟨mul_ne_zero r0 hc, by have : 0 < r ^ 2 := by positivity
                                 have h3 := mul_pos (mul_pos this (pow_pos hp k)) hs
                                 linarith⟩
  let NX : V → Prop := fun a => Pos0 ⟪x a, H⟫_ℝ (-⟪x a, U⟫_ℝ) ∧ ∀ b k, Even k → LeafAt T X b → ⟪x a, x b⟫_ℝ = 0 → ¬Forced x T X Y f b k
  let NY : V → Prop := fun a => Pos0 ⟪x a, H⟫_ℝ (-⟪x a, W⟫_ℝ) ∧ ∀ b k, ¬Even k → LeafAt T Y b → ⟪x a, x b⟫_ℝ = 0 → ¬Forced x T X Y f b k
  refine build S fX fY (fun a => (∃ k, Even k ∧ Forced x T X Y f a k) ∨ NX a) (fun a => (∃ k, ¬Even k ∧ Forced x T X Y f a k) ∨ NY a) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b la lb o
    by_cases fa : ∃ k, Even k ∧ Forced x T X Y f a k
    · exact Or.inl (Or.inl fa)
    by_cases fb : ∃ k, Even k ∧ Forced x T X Y f b k
    · exact Or.inr (Or.inl fb)
    have key : ∀ {a b c}, LeafAt T X a → LeafAt T X b → LeafAt T X c → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x c⟫_ℝ = 0 → b = c := by
      intro a b c la lb lc o1 o2
      obtain ⟨r, -, hr⟩ := par (S.rays.ne_zero X) (S.rays.ne_zero a) (sy (S.leaf_perp la)) (S.rays.ne_zero b) (S.rays.ne_zero c) (S.leaf_perp lb) (sy o1)
        (S.leaf_perp lc) (sy o2)
      exact eq_of_smul S.rays hr
    have o' := o
    rw [same_inner S A la] at o'
    rcases pos_cover (u := -⟪x a, U⟫_ℝ) (u' := -⟪x b, U⟫_ℝ) (fun k => coord_ne S A la ⟨k.1, neg_eq_zero.1 k.2⟩)
      (fun k => coord_ne S A lb ⟨k.1, neg_eq_zero.1 k.2⟩) (by linarith) with k | k
    · exact Or.inl (Or.inr ⟨k, fun c j e lc oc hc => fb ⟨j, e, by rw [key la lb lc o oc]; exact hc⟩⟩)
    · exact Or.inr (Or.inr ⟨k, fun c j e lc oc hc => fa ⟨j, e, by rw [key lb la lc (sy o) oc]; exact hc⟩⟩)
  · intro a b la lb o
    by_cases fa : ∃ k, ¬Even k ∧ Forced x T X Y f a k
    · exact Or.inl (Or.inl fa)
    by_cases fb : ∃ k, ¬Even k ∧ Forced x T X Y f b k
    · exact Or.inr (Or.inl fb)
    have key : ∀ {a b c}, LeafAt T Y a → LeafAt T Y b → LeafAt T Y c → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x c⟫_ℝ = 0 → b = c := by
      intro a b c la lb lc o1 o2
      obtain ⟨r, -, hr⟩ := par (S.rays.ne_zero Y) (S.rays.ne_zero a) (sy (S.symm.leaf_perp la)) (S.rays.ne_zero b) (S.rays.ne_zero c)
        (S.symm.leaf_perp lb) (sy o1) (S.symm.leaf_perp lc) (sy o2)
      exact eq_of_smul S.rays hr
    have o' := o
    rw [same_inner S.symm A.symm la] at o'
    rcases pos_cover (u := -⟪x a, W⟫_ℝ) (u' := -⟪x b, W⟫_ℝ) (fun k => coord_ne S.symm A.symm la ⟨k.1, neg_eq_zero.1 k.2⟩)
      (fun k => coord_ne S.symm A.symm lb ⟨k.1, neg_eq_zero.1 k.2⟩) (by linarith) with k | k
    · exact Or.inl (Or.inr ⟨k, fun c j e lc oc hc => fb ⟨j, e, by rw [key la lb lc o oc]; exact hc⟩⟩)
    · exact Or.inr (Or.inr ⟨k, fun c j e lc oc hc => fa ⟨j, e, by rw [key lb la lc (sy o) oc]; exact hc⟩⟩)
  · rintro a b la lb (⟨k, e, fa⟩ | na) (⟨j, e', fb⟩ | nb) o
    · rw [same_inner S A la, add_comm] at o
      exact pos_cross zero_le_one (cX e fa) (cX e' fb) (by linarith)
    · exact nb.2 a k e la (sy o) fa
    · exact na.2 b j e' lb o fb
    · rw [same_inner S A la, add_comm] at o
      exact pos_cross zero_le_one na.1 nb.1 (by linarith)
  · rintro a b la lb (⟨k, e, fa⟩ | na) (⟨j, e', fb⟩ | nb) o
    · rw [same_inner S.symm A.symm la, add_comm] at o
      exact pos_cross zero_le_one (cY e fa) (cY e' fb) (by linarith)
    · exact nb.2 a k e la (sy o) fa
    · exact na.2 b j e' lb o fb
    · rw [same_inner S.symm A.symm la, add_comm] at o
      exact pos_cross zero_le_one na.1 nb.1 (by linarith)
  · rintro a b la lb (⟨k, e, fa⟩ | na) (⟨j, e', fb⟩ | nb) o
    · rw [cross_inner S A la lb] at o
      exact pos_cross hp.le (cX e fa) (cY e' fb) o
    · -- `a` is forced and hits `b`: the mate of `b` is forced
      obtain ⟨b', lb', ob, t, ht, hYt, hb, hb'⟩ := S.symm.mate lb
      have ek : ¬Even (k + 1) := by simpa [Nat.even_add_one] using e
      have hz : alt X Y (k + 1) = Y := alt_odd ek
      refine nb.2 b' (k + 1) ek lb' ob (step S A hc fa.2 ht (by rw [hz]; exact hYt) hb hb' ?_ ?_ ob ?_)
      · rw [hz]; exact lb.choose_spec.2.2.2
      · rw [hz]; exact lb'.choose_spec.2.2.2
      · obtain ⟨⟨r, r0, hr⟩, -⟩ := fa
        rw [chain, alt_odd ek, flat_inner _ (sy (S.symm.leaf_perp lb))]
        rw [hr, real_inner_smul_left] at o
        exact (mul_eq_zero.1 o).resolve_left r0
    · obtain ⟨a', la', oa, t, ht, hXt, ha, ha'⟩ := S.mate la
      have ej : Even (j + 1) := by simpa [Nat.even_add_one] using e'
      have hz : alt X Y (j + 1) = X := alt_even ej
      refine na.2 a' (j + 1) ej la' oa (step S A hc fb.2 ht (by rw [hz]; exact hXt) ha ha' ?_ ?_ oa ?_)
      · rw [hz]; exact la.choose_spec.2.2.2
      · rw [hz]; exact la'.choose_spec.2.2.2
      · obtain ⟨⟨r, r0, hr⟩, -⟩ := fb
        rw [chain, alt_even ej, flat_inner _ (sy (S.leaf_perp la))]
        rw [real_inner_comm, hr, real_inner_smul_left] at o
        exact (mul_eq_zero.1 o).resolve_left r0
    · rw [cross_inner S A la lb] at o
      exact pos_cross hp.le na.1 nb.1 (by linarith)
  · rintro a la (⟨k, e, fa⟩ | na) o
    · rw [real_inner_comm, same_inner S A la] at o
      exact pos_f hc hs.le (cX e fa) o
    · obtain ⟨a', la', oa, t, ht, hXt, ha, ha'⟩ := S.mate la
      have hz : alt X Y 0 = X := alt_even (by decide)
      refine na.2 a' 0 (by decide) la' oa (step S A hc (fun j hj => absurd hj (Nat.not_lt_zero j)) ht (by rw [hz]; exact hXt) ha ha' ?_ ?_ oa ?_)
      · rw [hz]; exact la.choose_spec.2.2.2
      · rw [hz]; exact la'.choose_spec.2.2.2
      · rw [chain, flat_inner _ (sy (S.leaf_perp la))]; exact o
  · rintro a la (⟨k, e, fa⟩ | na) o
    · refine no k e fa.2 ?_
      obtain ⟨⟨r, r0, hr⟩, -⟩ := fa
      rw [hr, real_inner_smul_right] at o
      exact (mul_eq_zero.1 o).resolve_left r0
    · rw [real_inner_comm, same_inner S.symm A.symm la] at o
      exact pos_f hc (s := -⟪x f, W⟫_ℝ) (by linarith) na.1 (by linarith)

/-- All cases together. -/
theorem select_all (fX : f ≠ X) (fY : f ≠ Y)
    (no : ∀ k, ¬Even k → HasChain x T X Y f (k + 1) → ⟪x f, chain (x X) (x Y) (x f) k⟫_ℝ ≠ 0) : SelectIn x T X Y f := by
  rcases A.pos.lt_or_eq with hp | hp
  swap
  · exact select_perp S A fX fY hp.symm
  by_cases hc : ⟪x f, H⟫_ℝ = 0
  · exact select_plane S A fX fY hp hc
  have hn : ⟪x f, -H⟫_ℝ ≠ 0 := by rw [inner_neg_right]; exact neg_ne_zero.2 hc
  rcases le_or_gt 0 (⟪x f, H⟫_ℝ * ⟪x f, U⟫_ℝ) with h1 | h1 <;> rcases le_or_gt 0 (⟪x f, H⟫_ℝ * ⟪x f, W⟫_ℝ) with h2 | h2
  · exact select_same S A fX fY hc h1 h2
  · rcases h1.lt_or_eq with h1 | h1
    · exact select_forced S A fX fY hp h1 h2 no
    · exact select_same S A.neg fX fY hn (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)
  · rcases h2.lt_or_eq with h2 | h2
    · exact select_forced S A.neg fX fY hp (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith) no
    · exact select_same S A.neg fX fY hn (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)
  · exact select_same S A.neg fX fY hn (by rw [inner_neg_right]; linarith) (by rw [inner_neg_right]; linarith)

end

end StarsApart
