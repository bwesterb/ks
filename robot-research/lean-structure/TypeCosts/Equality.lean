import TypeCosts.Graph

/-!
# Sections 2 and 3 of 057, for any graph without a 4-cycle
-/

open SevenApart (NoSquare four_triples triangle_share)

namespace TypeCosts

variable {W : Type*} {G : SimpleGraph W} {F : Finset (Finset W)} {r s x y : W}

/-- `Y = {y, a, b}`. -/
def Is3 (Y : Finset W) (y a b : W) : Prop := y ≠ a ∧ y ≠ b ∧ a ≠ b ∧ ∀ w, w ∈ Y ↔ w = y ∨ w = a ∨ w = b

theorem Is3.swap {Y : Finset W} {y a b : W} (h : Is3 Y y a b) : Is3 Y y b a := ⟨h.2.1, h.1, h.2.2.1.symm, fun w => by rw [h.2.2.2 w]; tauto⟩

theorem Is3.m {Y : Finset W} {y a b : W} (h : Is3 Y y a b) : y ∈ Y ∧ a ∈ Y ∧ b ∈ Y :=
  ⟨(h.2.2.2 y).2 (by simp), (h.2.2.2 a).2 (by simp), (h.2.2.2 b).2 (by simp)⟩

theorem not_occurs (h : ¬Occurs G F x y true false) {c : Set W} (hc : Colours G F c) (hx : x ∈ c) : y ∈ c := by
  by_contra hy
  exact h ⟨c, hc, by simpa using hx, by simpa using hy⟩

/-- If 1 at `x` forces 1 at `y`, then `x` and a neighbour of `y` are never 1 together. -/
theorem not_together (h : ¬Occurs G F x y true false) {a : W} (hya : G.Adj y a) : ¬Together G F x a :=
  fun ⟨c, hc, hx, ha⟩ => hc.indep y (not_occurs h hc hx) a ha hya

/-- A triple forced by `x, a` and by `x, b`, for a base `y, a, b`, contains `y` and the common neighbour of `x` and `y`. -/
theorem forced_both (hG : NoSquare G) {Y t : Finset W} {a b : W} (hY : G.IsNClique 3 Y) (h3 : Is3 Y y a b)
    (ht : G.IsNClique 3 t) {p q z p' q' z' : W} (f : Forced G x a t p q z) (f' : Forced G x b t p' q' z') :
    y ∈ t ∧ p ∈ t ∧ G.Adj x p ∧ G.Adj y p := by
  obtain rfl : p = p' := near_unique hG ht f.r_out f.mem.1 f'.mem.1 f.rp f'.rp
  have ya := hY.isClique h3.m.1 h3.m.2.1 h3.1
  have yb := hY.isClique h3.m.1 h3.m.2.2 h3.2.1
  have ab := hY.isClique h3.m.2.1 h3.m.2.2 h3.2.2.1
  have hy : y ∈ t := by
    by_cases e : q = q'
    · subst e
      rw [common_unique hG h3.2.2.1 ya.symm yb.symm f.sq f'.sq]; exact f.mem.2.1
    · exact (hG a q q' b (fun k => f.s_out (k ▸ f'.mem.2.1)) (fun k => f'.s_out (k ▸ f.mem.2.1)) f.sq
        (ht.isClique f.mem.2.1 f'.mem.2.1 e) f'.sq.symm ab.symm).elim
  refine ⟨hy, f.mem.1, f.rp, ht.isClique hy f.mem.1 ?_⟩
  rintro rfl
  -- `p = y`: then `q` is joined to `a` and `y`, so `q = b`
  have hq : q = b := common_unique hG h3.1 (ht.isClique hy f.mem.2.1 f.pq) f.sq yb ab
  exact f'.s_out (hq ▸ f.mem.2.1)

/-- A triple forced by `x, a` is disjoint from the base `y, a, b` if `b` is joined to `x`. -/
theorem forced_disjoint (hG : NoSquare G) (hxy : x ≠ y) (nxy : ¬G.Adj x y) {Y t : Finset W} {a b : W} (hY : G.IsNClique 3 Y)
    (h3 : Is3 Y y a b) (xb : G.Adj x b) (ht : G.IsNClique 3 t) {p q z : W} (f : Forced G x a t p q z) : Disjoint Y t := by
  have ya := hY.isClique h3.m.1 h3.m.2.1 h3.1
  have yb := hY.isClique h3.m.1 h3.m.2.2 h3.2.1
  have ab := hY.isClique h3.m.2.1 h3.m.2.2 h3.2.2.1
  have hb : b ∉ t := fun e =>
    f.pq ((near_unique hG ht f.r_out f.mem.1 e f.rp xb).trans (near_unique hG ht f.s_out f.mem.2.1 e f.sq ab).symm)
  have hy : y ∉ t := fun e => by
    have hp : p ≠ y := fun k => nxy (k ▸ f.rp)
    exact hb (common_unique hG hxy f.rp (ht.isClique e f.mem.1 hp.symm) xb yb ▸ f.mem.1)
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases (h3.2.2.2 w).1 h1 with rfl | rfl | rfl
  · exact hy h2
  · exact f.s_out h2
  · exact hb h2

open Classical in
/-- If 1 at `x` forces 1 at `y` and at most four triples miss `x`, then `y` lies in a triple that misses `x`. -/
theorem terminal_occurs (hG : NoSquare G) (hF : ∀ t ∈ F, G.IsNClique 3 t) (hxy : x ≠ y) (h : ¬Occurs G F x y true false)
    (h4 : (F.filter fun t => x ∉ t).card ≤ 4) : ¬G.Adj x y ∧ ∃ Y ∈ F, y ∈ Y ∧ x ∉ Y := by
  obtain ⟨c, hc, hx⟩ := select_one hG hF h4
  have hy := not_occurs h hc hx
  have nxy := hc.indep x hx y hy
  refine ⟨nxy, ?_⟩
  by_contra hno
  push Not at hno
  have : y ∈ c \ {y} := not_occurs h ⟨fun a ha b hb => hc.indep a ha.1 b hb.1, fun t ht => by
    obtain ⟨a, ha, hac⟩ := hc.meets t ht
    by_cases e : a = y
    · subst e
      exact ⟨x, hno t ht ha, hx, hxy⟩
    · exact ⟨a, ha, hac, e⟩⟩ ⟨hx, hxy⟩
  exact this.2 rfl

open Classical in
/-- **Section 2.**  If the values 1, 0 at `x, y` are impossible, at least three triples miss `x`.  If just three miss `x` and `x, y` are
not joined, these are `Y = {y, a, b}` with `b` joined to `x`, and a gadget for `x, a`; the three are pairwise disjoint. -/
theorem implication (hG : NoSquare G) (hF : ∀ t ∈ F, G.IsNClique 3 t) (hxy : x ≠ y) (h : ¬Occurs G F x y true false) :
    3 ≤ (F.filter fun t => x ∉ t).card ∧ ((F.filter fun t => x ∉ t).card = 3 → ¬G.Adj x y ∧
      ∃ Y t₁ t₂ a b, (∀ t, t ∈ F ∧ x ∉ t ↔ t = Y ∨ t = t₁ ∨ t = t₂) ∧ Is3 Y y a b ∧ G.Adj x b ∧ ¬G.Adj x a ∧ Gadget G x a t₁ t₂ ∧
        Disjoint Y t₁ ∧ Disjoint Y t₂) := by
  suffices H : (F.filter fun t => x ∉ t).card ≤ 3 → (F.filter fun t => x ∉ t).card = 3 ∧ ¬G.Adj x y ∧
      ∃ Y t₁ t₂ a b, (∀ t, t ∈ F ∧ x ∉ t ↔ t = Y ∨ t = t₁ ∨ t = t₂) ∧ Is3 Y y a b ∧ G.Adj x b ∧ ¬G.Adj x a ∧ Gadget G x a t₁ t₂ ∧
        Disjoint Y t₁ ∧ Disjoint Y t₂ by
    refine ⟨?_, fun e => (H e.le).2⟩
    by_contra hlt
    have := (H (by omega)).1
    omega
  intro h3
  obtain ⟨nxy, Y, hYF, hyY, hxY⟩ := terminal_occurs hG hF hxy h (by omega)
  have cY := hF Y hYF
  set U := (F.filter fun t => x ∉ t).erase Y with hU
  have mY : Y ∈ F.filter fun t => x ∉ t := Finset.mem_filter.2 ⟨hYF, hxY⟩
  have cU : U.card + 1 = (F.filter fun t => x ∉ t).card := Finset.card_erase_add_one mY
  -- a mate `a` of `y` not joined to `x`: a gadget
  have gad : ∀ a b, Is3 Y y a b → ¬G.Adj x a → ∃ t₁ t₂, (∀ t, t ∈ U ↔ t = t₁ ∨ t = t₂) ∧ Gadget G x a t₁ t₂ := by
    intro a b hY3 nxa
    have ya := cY.isClique hY3.m.1 hY3.m.2.1 hY3.1
    have hsub : U.filter (fun t => a ∉ t) ⊆ U := Finset.filter_subset _ _
    obtain ⟨t₁, t₂, e, g⟩ := fail_two hG nxa (not_together h ya) ∅ (U.filter fun t => a ∉ t) ((Finset.card_le_card hsub).trans (by omega))
      (fun t ht => by
        rw [Finset.mem_filter, hU, Finset.mem_erase, Finset.mem_filter] at ht
        exact ⟨hF t ht.1.2.1, ht.1.2.2, ht.2⟩)
      (fun t ht => by
        by_cases k : x ∈ t
        · exact Or.inl k
        by_cases k' : a ∈ t
        · exact Or.inr (Or.inl k')
        refine Or.inr (Or.inr (Or.inl ?_))
        rw [Finset.mem_filter, hU, Finset.mem_erase, Finset.mem_filter]
        exact ⟨⟨fun e => k' (e ▸ hY3.m.2.1), ht, k⟩, k'⟩)
    refine ⟨t₁, t₂, ?_, g⟩
    have c2 : (U.filter fun t => a ∉ t) = {t₁, t₂} := by ext t; rw [e t]; simp
    have : U.filter (fun t => a ∉ t) = U := Finset.eq_of_subset_of_card_le hsub (by
      rw [c2, Finset.card_pair g.ne]; omega)
    rw [← this]; exact e
  have key : ∀ a b, Is3 Y y a b → ¬G.Adj x a → G.Adj x b := by
    intro a b hY3 nxa
    by_contra nxb
    obtain ⟨t₁, t₂, e, g⟩ := gad a b hY3 nxa
    obtain ⟨t₁', t₂', e', g'⟩ := gad b a hY3.swap nxb
    have inU : ∀ t ∈ U, t ∈ F ∧ x ∉ t := fun t ht => by
      rw [hU, Finset.mem_erase, Finset.mem_filter] at ht; exact ht.2
    have fa : ∀ t ∈ U, ∃ p q z, Forced G x a t p q z := by
      intro t ht
      obtain ⟨-, p₁, q₁, z₁, p₂, q₂, z₂, f₁, f₂, -⟩ := g
      rcases (e t).1 ht with rfl | rfl
      exacts [⟨_, _, _, f₁⟩, ⟨_, _, _, f₂⟩]
    have fb : ∀ t ∈ U, ∃ p q z, Forced G x b t p q z := by
      intro t ht
      obtain ⟨-, p₁, q₁, z₁, p₂, q₂, z₂, f₁, f₂, -⟩ := g'
      rcases (e' t).1 ht with rfl | rfl
      exacts [⟨_, _, _, f₁⟩, ⟨_, _, _, f₂⟩]
    have m1 : t₁ ∈ U := (e t₁).2 (by simp)
    have m2 : t₂ ∈ U := (e t₂).2 (by simp)
    have two : ∀ t ∈ U, y ∈ t := fun t ht => by
      obtain ⟨_, _, _, f⟩ := fa t ht
      obtain ⟨_, _, _, f'⟩ := fb t ht
      exact (forced_both hG cY hY3 (hF t (inU t ht).1) f f').1
    exact Finset.disjoint_left.1 g.1 (two t₁ m1) (two t₂ m2)
  obtain ⟨a, b, hY3, nxa⟩ : ∃ a b, Is3 Y y a b ∧ ¬G.Adj x a := by
    obtain ⟨a, b, h1, h2, h3, h4⟩ := triple_at cY hyY
    by_cases k : G.Adj x a
    · refine ⟨b, a, Is3.swap ⟨h1, h2, h3, h4⟩, fun k' => h3 (near_unique hG cY hxY ((h4 a).2 (by simp)) ((h4 b).2 (by simp)) k k')⟩
    · exact ⟨a, b, ⟨h1, h2, h3, h4⟩, k⟩
  have xb := key a b hY3 nxa
  obtain ⟨t₁, t₂, e, g⟩ := gad a b hY3 nxa
  have m1 : t₁ ∈ U := (e t₁).2 (by simp)
  have m2 : t₂ ∈ U := (e t₂).2 (by simp)
  have c2 : U = {t₁, t₂} := by ext t; rw [e t]; simp
  have cU2 : U.card = 2 := by rw [c2, Finset.card_pair g.ne]
  have inF : ∀ t ∈ U, t ∈ F := fun t ht => by rw [hU, Finset.mem_erase, Finset.mem_filter] at ht; exact ht.2.1
  refine ⟨by omega, nxy, Y, t₁, t₂, a, b, fun t => ?_, hY3, xb, nxa, g, ?_, ?_⟩
  · rw [← e t, hU, Finset.mem_erase, Finset.mem_filter]
    constructor
    · intro k; by_cases k' : t = Y
      · exact Or.inl k'
      · exact Or.inr ⟨k', k⟩
    · rintro (rfl | k)
      · exact ⟨hYF, hxY⟩
      · exact k.2
  · obtain ⟨-, p₁, q₁, z₁, p₂, q₂, z₂, f₁, f₂, -⟩ := g
    exact forced_disjoint hG hxy nxy cY hY3 xb (hF t₁ (inF _ m1)) f₁
  · obtain ⟨-, p₁, q₁, z₁, p₂, q₂, z₂, f₁, f₂, -⟩ := g
    exact forced_disjoint hG hxy nxy cY hY3 xb (hF t₂ (inF _ m2)) f₂

/-! ### Section 3 -/

/-- What section 3 uses about the two terminals and their triples `X = {x, c, d}`, `Y = {y, a, b}`; `R` are the other triples. -/
structure Eq5 (G : SimpleGraph W) (F : Finset (Finset W)) (x y : W) (X Y : Finset W) (R : Finset (Finset W)) (a b c d : W) : Prop where
  sq : NoSquare G
  tri : ∀ t ∈ F, G.IsNClique 3 t
  ne : x ≠ y
  nadj : ¬G.Adj x y
  xy : ¬Occurs G F x y true false
  yx : ¬Occurs G F y x true false
  XF : X ∈ F
  YF : Y ∈ F
  X3 : Is3 X x c d
  Y3 : Is3 Y y a b
  cov : ∀ t ∈ F, t = X ∨ t = Y ∨ t ∈ R
  RF : ∀ t ∈ R, t ∈ F
  R3 : R.card ≤ 3

namespace Eq5
variable {X Y : Finset W} {R : Finset (Finset W)} {a b c d : W}

theorem symm (h : Eq5 G F x y X Y R a b c d) : Eq5 G F y x Y X R c d a b :=
  ⟨h.sq, h.tri, h.ne.symm, fun k => h.nadj k.symm, h.yx, h.xy, h.YF, h.XF, h.Y3, h.X3, fun t ht => by have := h.cov t ht; tauto, h.RF, h.R3⟩

theorem swapY (h : Eq5 G F x y X Y R a b c d) : Eq5 G F x y X Y R b a c d :=
  ⟨h.sq, h.tri, h.ne, h.nadj, h.xy, h.yx, h.XF, h.YF, h.X3, h.Y3.swap, h.cov, h.RF, h.R3⟩

theorem swapX (h : Eq5 G F x y X Y R a b c d) : Eq5 G F x y X Y R a b d c :=
  ⟨h.sq, h.tri, h.ne, h.nadj, h.xy, h.yx, h.XF, h.YF, h.X3.swap, h.Y3, h.cov, h.RF, h.R3⟩

theorem ya (h : Eq5 G F x y X Y R a b c d) : G.Adj y a := (h.tri Y h.YF).isClique h.Y3.m.1 h.Y3.m.2.1 h.Y3.1
theorem yb (h : Eq5 G F x y X Y R a b c d) : G.Adj y b := (h.tri Y h.YF).isClique h.Y3.m.1 h.Y3.m.2.2 h.Y3.2.1
theorem ab (h : Eq5 G F x y X Y R a b c d) : G.Adj a b := (h.tri Y h.YF).isClique h.Y3.m.2.1 h.Y3.m.2.2 h.Y3.2.2.1
theorem xY (h : Eq5 G F x y X Y R a b c d) : x ∉ Y := fun k => h.nadj ((h.tri Y h.YF).isClique k h.Y3.m.1 h.ne)

/-- For a mate `a` of `y` not joined to `x`, some triple of `R` is forced by `x, a`. -/
theorem forcing (h : Eq5 G F x y X Y R a b c d) (nxa : ¬G.Adj x a) : ∃ t ∈ R, ∃ p q z, Forced G x a t p q z := by
  classical
  obtain ⟨t, ht, p, q, z, f⟩ := forced_exists h.sq h.tri nxa (not_together h.xy h.ya) (by
    refine (Finset.card_le_card (t := R) fun t ht => ?_).trans (h.R3.trans (by norm_num))
    obtain ⟨ht, k1, k2⟩ := Finset.mem_filter.1 ht
    rcases h.cov t ht with rfl | rfl | k
    · exact absurd h.X3.m.1 k1
    · exact absurd h.Y3.m.2.1 k2
    · exact k)
  rcases h.cov t ht with rfl | rfl | k
  · exact absurd h.X3.m.1 f.r_out
  · exact absurd h.Y3.m.2.1 f.s_out
  · exact ⟨t, k, p, q, z, f⟩

/-- For `x, a` as before and a triple `C` of `R` that is met or free: both other triples of `R` are forced. -/
theorem others (h : Eq5 G F x y X Y R a b c d) (nxa : ¬G.Adj x a) {C : Finset W} (hC : C ∈ R)
    (hCC : x ∈ C ∨ a ∈ C ∨ ∀ z ∈ C, ¬G.Adj x z ∧ ¬G.Adj a z) :
    ∃ t₁ t₂, (∀ t, t ∈ R ∧ t ≠ C ↔ t = t₁ ∨ t = t₂) ∧ Gadget G x a t₁ t₂ := by
  classical
  have hsub : (R.erase C).filter (fun t => x ∉ t ∧ a ∉ t) ⊆ R.erase C := Finset.filter_subset _ _
  have cR : (R.erase C).card + 1 = R.card := Finset.card_erase_add_one hC
  have := h.R3
  obtain ⟨t₁, t₂, e, g⟩ := fail_two h.sq nxa (not_together h.xy h.ya) C _ ((Finset.card_le_card hsub).trans (by omega))
    (fun t ht => by
      rw [Finset.mem_filter, Finset.mem_erase] at ht
      exact ⟨h.tri t (h.RF t ht.1.2), ht.2⟩)
    (fun t ht => by
      by_cases k1 : x ∈ t
      · exact Or.inl k1
      by_cases k2 : a ∈ t
      · exact Or.inr (Or.inl k2)
      rcases h.cov t ht with rfl | rfl | k
      · exact absurd h.X3.m.1 k1
      · exact absurd h.Y3.m.2.1 k2
      by_cases e : t = C
      · subst e
        exact Or.inr (Or.inr (Or.inr ⟨rfl, h.tri _ ht, (hCC.resolve_left k1).resolve_left k2⟩))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨e, k⟩, k1, k2⟩))))
  refine ⟨t₁, t₂, fun t => ?_, g⟩
  have c2 : (R.erase C).filter (fun t => x ∉ t ∧ a ∉ t) = {t₁, t₂} := by ext t; rw [e t]; simp
  have : (R.erase C).filter (fun t => x ∉ t ∧ a ∉ t) = R.erase C := Finset.eq_of_subset_of_card_le hsub (by
    rw [c2, Finset.card_pair g.ne]; omega)
  rw [← e t, this, Finset.mem_erase, and_comm]

/-- `C` forced by `x, a`, with `b` joined to `x`: no contact with `y`. -/
theorem no_contact (h : Eq5 G F x y X Y R a b c d) (xb : G.Adj x b) {C : Finset W} (hC : C ∈ F) {p q z : W} (f : Forced G x a C p q z) :
    Disjoint Y C ∧ ∀ w ∈ C, ¬G.Adj y w := by
  have dj := forced_disjoint h.sq h.ne h.nadj (h.tri Y h.YF) h.Y3 xb (h.tri C hC) f
  exact ⟨dj, fun w hw k => h.Y3.1 (one_contact h.sq (h.tri Y h.YF) (h.tri C hC) dj h.Y3.m.1 h.Y3.m.2.1 hw f.mem.2.1 k f.sq).1⟩

theorem gadget_forced {t₁ t₂ : Finset W} {u v : W} (g : Gadget G u v t₁ t₂) {t : Finset W} (ht : t = t₁ ∨ t = t₂) :
    ∃ p q z, Forced G u v t p q z := by
  obtain ⟨-, p₁, q₁, z₁, p₂, q₂, z₂, f₁, f₂, -⟩ := g
  rcases ht with rfl | rfl
  exacts [⟨_, _, _, f₁⟩, ⟨_, _, _, f₂⟩]

/-- First case, after the choice of `c`: `b` is joined to `x`; `X` contains `b` if some triple contains `x` and `b`. -/
theorem case_mate' (h : Eq5 G F x y X Y R a b c d) (xb : G.Adj x b) (hX : (∃ t ∈ F, x ∈ t ∧ b ∈ t) → b ∈ X)
    {C : Finset W} (hC : C ∈ R) {p q z : W} (f : Forced G x a C p q z) (nyc : ¬G.Adj y c) (hc : c ∈ C ∨ ∀ w ∈ C, ¬G.Adj c w) : False := by
  have hG := h.sq
  have nc := h.no_contact xb (h.RF C hC) f
  obtain ⟨D₁, D₂, eD, gD⟩ := h.symm.others nyc hC (by
    rcases hc with k | k
    · exact Or.inr (Or.inl k)
    · exact Or.inr (Or.inr fun w hw => ⟨nc.2 w hw, k w hw⟩))
  have xc := h.symm.ya
  have xd := h.symm.yb
  -- `d = b`
  have hdb : d = b := by
    by_cases yd : G.Adj y d
    · exact common_unique hG h.ne xd yd xb h.yb
    obtain ⟨t, ht, p', q', z', f'⟩ := h.swapX.symm.forcing yd
    have htC : t ≠ C := by rintro rfl; exact nc.2 _ f'.mem.1 f'.rp
    obtain ⟨p₁, q₁, z₁, f₁⟩ := gadget_forced gD ((eD t).1 ⟨ht, htC⟩)
    obtain ⟨k1, k2, k3, k4⟩ := forced_both hG (h.tri X h.XF) h.X3 (h.tri t (h.RF t ht)) f₁ f'
    have : p₁ = b := common_unique hG h.ne k4 k3 xb h.yb
    have hbX := hX ⟨t, h.RF t ht, k1, this ▸ k2⟩
    rcases (h.X3.2.2.2 b).1 hbX with e | e | e
    · exact absurd (e ▸ xb) G.irrefl
    · exact absurd (e ▸ h.yb) nyc
    · exact e.symm
  subst hdb
  -- `D₁` plays the role of `C`
  obtain ⟨p₁, q₁, z₁, f₁⟩ := gadget_forced gD (Or.inl rfl)
  obtain ⟨p₂, q₂, z₂, f₂⟩ := gadget_forced gD (Or.inr rfl)
  have m1 := (eD D₁).2 (Or.inl rfl)
  have m2 := (eD D₂).2 (Or.inr rfl)
  have n1 := h.symm.no_contact h.yb (h.RF _ m1.1) f₁
  have n2 := h.symm.no_contact h.yb (h.RF _ m2.1) f₂
  have nxa : ¬G.Adj x a := fun k => h.Y3.2.2.1 (near_unique hG (h.tri Y h.YF) h.xY h.Y3.m.2.1 h.Y3.m.2.2 k xb)
  obtain ⟨E₁, E₂, eE, gE⟩ := h.others nxa m1.1 (by
    by_cases k : a ∈ D₁
    · exact Or.inr (Or.inl k)
    refine Or.inr (Or.inr fun w hw => ⟨n1.2 w hw, fun k' => ?_⟩)
    have dj : Disjoint Y D₁ := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rcases (h.Y3.2.2.2 v).1 h1 with rfl | rfl | rfl
      · exact f₁.r_out h2
      · exact k h2
      · exact Finset.disjoint_left.1 n1.1 h.X3.m.2.2 h2
    exact h.Y3.1 (one_contact hG (h.tri Y h.YF) (h.tri D₁ (h.RF _ m1.1)) dj h.Y3.m.1 h.Y3.m.2.1 f₁.mem.1 hw f₁.rp k').1)
  obtain ⟨p', q', z', f'⟩ := gadget_forced gE ((eE D₂).1 ⟨m2.1, gD.ne.symm⟩)
  exact n2.2 _ f'.mem.1 f'.rp

/-- **First case**: the mate `b` of `y` is joined to `x`. -/
theorem case_mate (h : Eq5 G F x y X Y R a b c d) (xb : G.Adj x b) (hX : (∃ t ∈ F, x ∈ t ∧ b ∈ t) → b ∈ X) : False := by
  have hG := h.sq
  have nxa : ¬G.Adj x a := fun k => h.Y3.2.2.1 (near_unique hG (h.tri Y h.YF) h.xY h.Y3.m.2.1 h.Y3.m.2.2 k xb)
  obtain ⟨C, hC, p, q, z, f⟩ := h.forcing nxa
  have nc := h.no_contact xb (h.RF C hC) f
  have xc := h.symm.ya
  have xd := h.symm.yb
  have shared : ∀ {c}, G.Adj x c → c ∈ C → ¬G.Adj y c := fun {c} k1 k2 k3 =>
    Finset.disjoint_left.1 nc.1 h.Y3.m.2.2 (common_unique hG h.ne k1 k3 xb h.yb ▸ k2)
  by_cases cC : c ∈ C
  · exact h.case_mate' xb hX hC f (shared xc cC) (Or.inl cC)
  by_cases dC : d ∈ C
  · exact h.swapX.case_mate' xb hX hC f (shared xd dC) (Or.inl dC)
  have dj : Disjoint X C := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases (h.X3.2.2.2 v).1 h1 with rfl | rfl | rfl
    · exact f.r_out h2
    · exact cC h2
    · exact dC h2
  have one := fun {v w} (hv : v ∈ X) (hw : w ∈ C) (k : G.Adj v w) =>
    (one_contact hG (h.tri X h.XF) (h.tri C (h.RF C hC)) dj h.X3.m.1 hv f.mem.1 hw f.rp k).1
  by_cases yc : G.Adj y c
  · have yd : ¬G.Adj y d := fun k => h.X3.2.2.1 (common_unique hG h.ne xc yc xd k)
    exact h.swapX.case_mate' xb hX hC f yd (Or.inr fun w hw k => h.X3.2.1 (one h.X3.m.2.2 hw k))
  · exact h.case_mate' xb hX hC f yc (Or.inr fun w hw k => h.X3.1 (one h.X3.m.2.1 hw k))

/-- A triple forced by `x, a` and by `y, c` contains `b` and `d`, if `b` is not joined to `x`, nor `d` to `y`. -/
theorem shares (h : Eq5 G F x y X Y R a b c d) {C : Finset W} (hC : C ∈ F) {p q z p' q' z' : W}
    (f : Forced G x a C p q z) (f' : Forced G y c C p' q' z') : b ∈ C ∧ d ∈ C := by
  have hG := h.sq
  constructor
  · by_contra k
    have dj : Disjoint Y C := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rcases (h.Y3.2.2.2 v).1 h1 with rfl | rfl | rfl
      exacts [f'.r_out h2, f.s_out h2, k h2]
    exact h.Y3.1 (one_contact hG (h.tri Y h.YF) (h.tri C hC) dj h.Y3.m.1 h.Y3.m.2.1 f'.mem.1 f.mem.2.1 f'.rp f.sq).1
  · by_contra k
    have dj : Disjoint X C := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      rcases (h.X3.2.2.2 v).1 h1 with rfl | rfl | rfl
      exacts [f.r_out h2, f'.s_out h2, k h2]
    exact h.X3.1 (one_contact hG (h.tri X h.XF) (h.tri C hC) dj h.X3.m.1 h.X3.m.2.1 f.mem.1 f'.mem.2.1 f.rp f'.sq).1

/-- Second case, `C` forced by `x, a` and by `y, c`. -/
theorem case_none' (h : Eq5 G F x y X Y R a b c d) (nxa : ¬G.Adj x a) (nxb : ¬G.Adj x b) (nyd : ¬G.Adj y d)
    {C : Finset W} (hC : C ∈ R) {p q z p' q' z' : W} (f : Forced G x a C p q z) (f' : Forced G y c C p' q' z') : False := by
  have hG := h.sq
  obtain ⟨bC, dC⟩ := h.shares (h.RF C hC) f f'
  have xd := h.symm.yb
  have hbd : G.Adj b d := (h.tri C (h.RF C hC)).isClique bC dC (by rintro rfl; exact nxb xd)
  obtain ⟨E₁, E₂, eE, gE⟩ := h.swapY.others nxb hC (Or.inr (Or.inl bC))
  obtain ⟨D, hD, p₁, q₁, z₁, f₁⟩ := h.swapX.symm.forcing nyd
  have hDC : D ≠ C := by rintro rfl; exact f₁.s_out dC
  obtain ⟨p₂, q₂, z₂, f₂⟩ := gadget_forced gE ((eE D).1 ⟨hD, hDC⟩)
  obtain ⟨aD, cD⟩ := h.swapY.swapX.shares (h.RF D hD) f₂ f₁
  have hac : G.Adj a c := (h.tri D (h.RF D hD)).isClique aD cD (by rintro rfl; exact nxa h.symm.ya)
  have dj : Disjoint Y X := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    rcases (h.Y3.2.2.2 v).1 h1 with rfl | rfl | rfl
    · exact h.symm.xY h2
    · exact nxa ((h.tri X h.XF).isClique h.X3.m.1 h2 (by rintro rfl; exact h.xY h1))
    · exact nxb ((h.tri X h.XF).isClique h.X3.m.1 h2 (by rintro rfl; exact h.xY h1))
  exact h.Y3.2.2.1 (one_contact hG (h.tri Y h.YF) (h.tri X h.XF) dj h.Y3.m.2.1 h.Y3.m.2.2 h.X3.m.2.1 h.X3.m.2.2 hac hbd).1

/-- **Second case**: no triple through `x` or `y` contains the common neighbour of `x` and `y`. -/
theorem case_none (h : Eq5 G F x y X Y R a b c d) (hy : ∀ t ∈ F, y ∈ t → ∀ w ∈ t, ¬(G.Adj x w ∧ G.Adj y w))
    (hx : ∀ t ∈ F, x ∈ t → ∀ w ∈ t, ¬(G.Adj x w ∧ G.Adj y w)) : False := by
  classical
  have hG := h.sq
  have nxa : ¬G.Adj x a := fun k => hy Y h.YF h.Y3.m.1 a h.Y3.m.2.1 ⟨k, h.ya⟩
  have nxb : ¬G.Adj x b := fun k => hy Y h.YF h.Y3.m.1 b h.Y3.m.2.2 ⟨k, h.yb⟩
  have nyc : ¬G.Adj y c := fun k => hx X h.XF h.X3.m.1 c h.X3.m.2.1 ⟨h.symm.ya, k⟩
  have nyd : ¬G.Adj y d := fun k => hx X h.XF h.X3.m.1 d h.X3.m.2.2 ⟨h.symm.yb, k⟩
  obtain ⟨A, hA, pa, qa, za, fa⟩ := h.forcing nxa
  obtain ⟨B, hB, pb, qb, zb, fb⟩ := h.swapY.forcing nxb
  obtain ⟨C, hC, pc, qc, zc, fc⟩ := h.symm.forcing nyc
  obtain ⟨D, hD, pd, qd, zd, fd⟩ := h.symm.swapY.forcing nyd
  have hAB : A ≠ B := by
    rintro rfl
    obtain ⟨k1, k2, k3, k4⟩ := forced_both hG (h.tri Y h.YF) h.Y3 (h.tri A (h.RF A hA)) fa fb
    exact hy A (h.RF A hA) k1 _ k2 ⟨k3, k4⟩
  have hCD : C ≠ D := by
    rintro rfl
    obtain ⟨k1, k2, k3, k4⟩ := forced_both hG (h.tri X h.XF) h.X3 (h.tri C (h.RF C hC)) fc fd
    exact hx C (h.RF C hC) k1 _ k2 ⟨k4, k3⟩
  have : A = C ∨ A = D ∨ B = C ∨ B = D := by
    by_contra hcon
    push Not at hcon
    have k : ({A, B, C, D} : Finset (Finset W)).card ≤ R.card := Finset.card_le_card (by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption)
    rw [Finset.card_insert_of_notMem (by simp [hAB, hcon.1, hcon.2.1]), Finset.card_insert_of_notMem (by simp [hcon.2.2.1, hcon.2.2.2]),
      Finset.card_pair hCD] at k
    have := h.R3
    omega
  rcases this with rfl | rfl | rfl | rfl
  · exact h.case_none' nxa nxb nyd hA fa fc
  · exact h.swapX.case_none' nxa nxb nyc hA fa fd
  · exact h.swapY.case_none' nxb nxa nyd hB fb fc
  · exact h.swapY.swapX.case_none' nxb nxa nyc hB fb fd

end Eq5

/-- **Section 3**, for any graph without a 4-cycle: if neither 1, 0 nor 0, 1 is possible at `x, y`, but `x` can be 1, at least six
triples are needed. -/
theorem equality_six (hG : NoSquare G) (hF : ∀ t ∈ F, G.IsNClique 3 t) (hxy : x ≠ y) (h : ¬Occurs G F x y true false)
    (h' : ¬Occurs G F y x true false) (h1 : ∃ c, Colours G F c ∧ x ∈ c) : 6 ≤ F.card := by
  classical
  by_contra hlt
  obtain ⟨c, hc, hx⟩ := h1
  have hy := not_occurs h hc hx
  have nxy := hc.indep x hx y hy
  -- both terminals occur
  have occ : ∀ {x y : W}, x ≠ y → ¬Occurs G F x y true false → x ∈ c → y ∈ c → ∃ t ∈ F, y ∈ t := by
    intro x y hxy h hx hy
    by_contra hno
    push Not at hno
    have : y ∈ c \ {y} := not_occurs h ⟨fun a ha b hb => hc.indep a ha.1 b hb.1, fun t ht => by
      obtain ⟨a, ha, hac⟩ := hc.meets t ht
      exact ⟨a, ha, hac, by rintro rfl; exact hno t ht ha⟩⟩ ⟨hx, hxy⟩
    exact this.2 rfl
  have build : ∀ {x y : W} {X Y : Finset W}, x ≠ y → ¬G.Adj x y → ¬Occurs G F x y true false → ¬Occurs G F y x true false → X ∈ F → Y ∈ F →
      ∀ {a b c d}, Is3 X x c d → Is3 Y y a b → Eq5 G F x y X Y ((F.erase X).erase Y) a b c d := by
    intro x y X Y hxy nxy h h' hX hY a b c d h3 h4
    have hne : X ≠ Y := by rintro rfl; exact nxy ((hF X hX).isClique h3.m.1 h4.m.1 hxy)
    refine ⟨hG, hF, hxy, nxy, h, h', hX, hY, h3, h4, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · rw [Finset.mem_erase, Finset.mem_erase]; tauto
    · rw [Finset.mem_erase, Finset.mem_erase] at ht; exact ht.2.2
    · have e1 := Finset.card_erase_add_one hX
      have e2 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hne.symm, hY⟩)
      omega
  -- the first case, with a name for the mate
  have first : ∀ {x y : W}, x ≠ y → ¬G.Adj x y → ¬Occurs G F x y true false → ¬Occurs G F y x true false → (∃ t ∈ F, x ∈ t) →
      ∀ Y ∈ F, y ∈ Y → ∀ b ∈ Y, G.Adj x b → G.Adj y b → False := by
    intro x y hxy nxy h h' ⟨X₀, hX₀, x0⟩ Y hY yY b hb xb yb
    obtain ⟨X, hX, xX, hXb⟩ : ∃ X ∈ F, x ∈ X ∧ ((∃ t ∈ F, x ∈ t ∧ b ∈ t) → b ∈ X) := by
      by_cases k : ∃ t ∈ F, x ∈ t ∧ b ∈ t
      · obtain ⟨t, ht, k1, k2⟩ := k; exact ⟨t, ht, k1, fun _ => k2⟩
      · exact ⟨X₀, hX₀, x0, fun k' => absurd k' k⟩
    obtain ⟨c, d, h3⟩ := triple_at (hF X hX) xX
    obtain ⟨a, b', h4⟩ := triple_at (hF Y hY) yY
    rcases (h4.2.2.2 b).1 hb with rfl | rfl | rfl
    · exact G.irrefl yb
    · exact (build hxy nxy h h' hX hY h3 h4).swapY.case_mate xb hXb
    · exact (build hxy nxy h h' hX hY h3 h4).case_mate xb hXb
  have ox := occ hxy.symm h' hy hx
  have oy := occ hxy h hx hy
  obtain ⟨X, hX, xX⟩ := ox
  obtain ⟨Y, hY, yY⟩ := oy
  obtain ⟨c, d, h3⟩ := triple_at (hF X hX) xX
  obtain ⟨a, b, h4⟩ := triple_at (hF Y hY) yY
  refine (build hxy nxy h h' hX hY h3 h4).case_none (fun t ht k w hw e => ?_) (fun t ht k w hw e => ?_)
  · exact first hxy nxy h h' ⟨X, hX, xX⟩ t ht k w hw e.1 e.2
  · exact first hxy.symm (fun k => nxy k.symm) h' h ⟨Y, hY, yY⟩ t ht k w hw e.2 e.1

end TypeCosts
