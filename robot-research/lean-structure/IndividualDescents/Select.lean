import IndividualDescents.Core

/-!
# The selection at one point of the circle, in one row (sections 1 and 2)

`A0` are the original arcs, `A1` the arcs with the enlargement.  A horizontal is activated (`Act`) if one of its anchor neighbours is
selected by an original arc.
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange Cutting ThreeSquares ActivePairs TwoSidedRepairs
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace IndividualDescents

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)} {dir pole : E → UnitAddCircle} {p θ : ℝ} {w : ℝ → ℝ}

open Classical in
/-- The original width of a ray. -/
noncomputable def w0 (x : V → E) (v : V) (w : ℝ → ℝ) (a : V) : ℝ := if 0 < cosSq (x v) (x a) then w (cosSq (x v) (x a)) else 0

/-- The original arc. -/
noncomputable def A0 (x : V → E) (v : V) (dir : E → UnitAddCircle) (p : ℝ) (w : ℝ → ℝ) (a : V) : Set UnitAddCircle := ActivePairs.arc x dir p (w0 x v w a) a

/-- The arc after the enlargement. -/
noncomputable def A1 (x : V → E) (v : V) (dir : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (a : V) : Set UnitAddCircle :=
  ActivePairs.arc x dir p (rw' x v p θ w a) a

/-- The horizontal `h` is activated at `y`. -/
def Act (x : V → E) (v : V) (T : Finset (Finset V)) (dir : E → UnitAddCircle) (p : ℝ) (w : ℝ → ℝ) (y : UnitAddCircle) (h : V) : Prop :=
  ∃ a ∈ anchors x v T, ⟪x h, x a⟫_ℝ = 0 ∧ y ∈ A0 x v dir p w a

/-- **The side `t` needs attention**: its horizontal is activated and neither option is selected. -/
def Bad (x : V → E) (v : V) (T : Finset (Finset V)) (dir : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (t : Finset V) : Set UnitAddCircle :=
  miss x dir p (rw' x v p θ w) t ∩ {y | ∃ h ∈ t, Flat x v h ∧ Act x v T dir p w y h}

/-- The chosen repairs: at each `t ∈ M` the option `u t` has no active blocker on the side `up t`. -/
structure Mends (x : V → E) (v : V) (T M : Finset (Finset V)) (u h : Finset V → V) (up : Finset V → Bool) : Prop where
  mem : ∀ t ∈ M, t ∈ T
  memu : ∀ t ∈ M, u t ∈ t
  actu : ∀ t ∈ M, ¬Flat x v (u t)
  memh : ∀ t ∈ M, h t ∈ t
  h0 : ∀ t ∈ M, Flat x v (h t)
  lacks : ∀ t ∈ M, ∀ y, ¬Flat x v y → ⟪x (u t), x y⟫_ℝ = 0 → ¬Side x v (h t) (up t) y

/-- The free gap and the blocked gap. -/
def free (x : V → E) (v : V) (dir pole : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (h : Finset V → V) (up : Finset V → Bool) (t : Finset V) :
    Set UnitAddCircle := gap x dir pole p (rw' x v p θ w) t (h t) (up t)
def blocked (x : V → E) (v : V) (dir pole : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (h : Finset V → V) (up : Finset V → Bool) (t : Finset V) :
    Set UnitAddCircle := gap x dir pole p (rw' x v p θ w) t (h t) (!up t)

theorem A1_flat (R : Row p θ w 0) (hx : IsRays x) {a : V} (h : Flat x v a) : A1 x v dir p θ w a = ∅ := by
  have c0 : cosSq (x v) (x a) = 0 := le_antisymm (not_lt.1 fun h' => (cosSq_pos_iff hx a).1 h' h) (CapCircles.cosSq_nonneg' (x v) _)
  have : rw' x v p θ w a = 0 := by unfold rw' wd; rw [c0, nw_low R.nonneg]
  unfold A1 ActivePairs.arc; rw [this, ite_eq_right (lt_irrefl _)]

theorem w0_le (R : Row p θ w 0) (hz : ∀ c, 0 < c → c ≤ θ → w c = 0) (a : V) : w0 x v w a ≤ rw' x v p θ w a := by
  unfold w0
  split_ifs with h
  · exact le_nw R.w_le (hz _ h)
  · exact R.wd_nonneg

theorem A0_sub (R : Row p θ w 0) (hz : ∀ c, 0 < c → c ≤ θ → w c = 0) (a : V) : A0 x v dir p w a ⊆ A1 x v dir p θ w a :=
  arc_mono dir R.p_pos (w0_le R hz a) a

/-- `a`, `b` at right angles and active are selected together on a null set only. -/
theorem null_arcs (R : Row p θ w 0) (hov : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → ovt p w c d = 0) (hx : IsRays x) (hd : Dirs x v dir pole)
    {a b : V} (ha : ¬Flat x v a) (hb : ¬Flat x v b) (o : ⟪x a, x b⟫_ℝ = 0) : volume.real (A1 x v dir p θ w a ∩ A1 x v dir p θ w b) = 0 := by
  have c := clash R hx hd o ha hb (Or.inl rfl) (Or.inl rfl)
  rw [hov _ _ (height_pos hx ha) (height_pos hx hb) (cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero v) o), empty_inter, inter_empty,
    measureReal_empty, mul_zero, add_zero, add_zero] at c
  exact le_antisymm (nonpos_of_mul_nonpos_right c R.p_pos) measureReal_nonneg

/-- The repaired option and an active ray on the blocked side are selected together on a null set only. -/
theorem null_gap (R : Row p θ w 0) (ap : ∀ c d, 0 < c → 0 < d → c + d ≤ 1 → 0 < w c → 0 < w d → w c + w d ≤ p * D c d) (hx : IsRays x)
    (hd : Dirs x v dir pole) {t : Finset V} {a a' h b : V} (W : Trio x v t a a' h) {up : Bool} (o : ⟪x a, x b⟫_ℝ = 0) (hb : ¬Flat x v b)
    (S : Side x v h (!up) b) : volume.real (gap x dir pole p (rw' x v p θ w) t h up ∩ A1 x v dir p θ w b) = 0 := by
  have c := extra R hx hd W o hb S
  have ca := height_pos hx W.actu
  have cb := height_pos hx hb
  have s := cosSq_add_le (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero v) o
  have le : (if θ < cosSq (x v) (x a) ∧ θ < cosSq (x v) (x b) then
        max 0 ((w (cosSq (x v) (x b)) - p * D (cosSq (x v) (x a)) (cosSq (x v) (x b)) - w (cosSq (x v) (x a))) / 2) else 0) ≤ 0 := by
    split_ifs with k
    · have p1 := R.pos _ k.1 (by linarith) fun h => by linarith [h.2]
      have p2 := R.pos _ k.2 (by linarith) fun h => by linarith [h.2]
      exact max_le le_rfl (by linarith [ap _ _ ca cb s p1 p2])
    · exact le_rfl
  exact le_antisymm (nonpos_of_mul_nonpos_right (c.trans le) R.p_pos) measureReal_nonneg

theorem Mends.trio {M : Finset (Finset V)} {u h : Finset V → V} {up : Finset V → Bool} (F : Family x v T) (HM : Mends x v T M u h up)
    {t : Finset V} (ht : t ∈ M) : ∃ a, Trio x v t (u t) a (h t) :=
  F.trio (HM.mem t ht) (HM.memu t ht) (HM.memh t ht) (HM.actu t ht) (HM.h0 t ht)

/-- A ray at a right angle to the repaired option and outside the side is on the blocked side. -/
theorem Mends.side {M : Finset (Finset V)} {u h : Finset V → V} {up : Finset V → Bool} (F : Family x v T) (HM : Mends x v T M u h up)
    {t : Finset V} (ht : t ∈ M) {y : V} (hy : y ∉ t) (ay : ¬Flat x v y) (o : ⟪x (u t), x y⟫_ℝ = 0) : Side x v (h t) (!up t) y :=
  (side_or F.rays (F.bases t (HM.mem t ht)) (HM.memu t ht) (HM.memh t ht) (fun e => HM.actu t ht (e ▸ HM.h0 t ht)) hy ay o (up t)).resolve_left
    (HM.lacks t ht y ay o)

/-- Repaired options at right angles are in different sides. -/
theorem Mends.notMem {M : Finset (Finset V)} {u h : Finset V → V} {up : Finset V → Bool} (F : Family x v T) (HM : Mends x v T M u h up)
    {t s : Finset V} (ht : t ∈ M) (hs : s ∈ M) (o : ⟪x (u t), x (u s)⟫_ℝ = 0) : u s ∉ t := by
  intro h1
  have e : s = t := only_pair F.rays F.good (HM.mem s hs) (HM.mem t ht) ⟨h s, HM.memh s hs, HM.h0 s hs⟩ ⟨h t, HM.memh t ht, HM.h0 t ht⟩
    (HM.actu s hs) (HM.memu s hs) h1
  rw [e] at o
  exact F.rays.ne_zero _ (inner_self_eq_zero.1 o)

/-- **Two colours** for the repaired sides: the direction of the free gap. -/
theorem Mends.colour {M : Finset (Finset V)} {u h : Finset V → V} {up : Finset V → Bool} (F : Family x v T) (HM : Mends x v T M u h up)
    (hd : Dirs x v dir pole) : ∃ c : Finset V → Prop, ∀ t ∈ M, ∀ s ∈ M, ⟪x (u t), x (u s)⟫_ℝ = 0 → (c t ↔ ¬c s) := by
  classical
  have hx := F.rays
  have co : ∀ t, ∃ η : ℝ, t ∈ M → (η = 1 ∨ η = -1) ∧ ∀ y, ¬Flat x v y → ⟪x (u t), x y⟫_ℝ = 0 → Side x v (h t) (!up t) y →
      dir (x y) = TwoSidedRepairs.pt (dir (x (u t))) (sg η (up t)) (-(D (cosSq (x v) (x (u t))) (cosSq (x v) (x y)) / 2)) ∧
        D (cosSq (x v) (x (u t))) (cosSq (x v) (x y)) < 1 := by
    intro t
    by_cases ht : t ∈ M
    · obtain ⟨a, W⟩ := HM.trio F ht
      obtain ⟨η, h1, -, h2⟩ := exists_coords hx hd W
      refine ⟨η, fun _ => ⟨h1, fun y a1 a2 a3 => ?_⟩⟩
      rw [← pt_neg_sg]; exact h2 y _ a1 a2 a3
    · exact ⟨0, fun h => absurd h ht⟩
  choose η hη using co
  refine ⟨fun t => sg (η t) (up t) = 1, fun t ht s hs o => ?_⟩
  have o' : ⟪x (u s), x (u t)⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  obtain ⟨k1, k2⟩ := hη t ht
  obtain ⟨k3, k4⟩ := hη s hs
  obtain ⟨p1, lt⟩ := k2 (u s) (HM.actu s hs) o (HM.side F ht (HM.notMem F ht hs o) (HM.actu s hs) o)
  obtain ⟨p2, -⟩ := k4 (u t) (HM.actu t ht) o' (HM.side F hs (HM.notMem F hs ht o') (HM.actu t ht) o')
  rw [D_comm] at p2
  have := opp_dir (sg_or k1 _) (sg_or k3 _) D_lt.1 (by linarith) p1 p2
  beta_reduce
  rw [this]
  rcases sg_or k1 (up t) with e | e <;> rw [e] <;> norm_num

/-- **The selection.**  Outside the listed sets there would be a colouring with `v` at zero. -/
theorem cover (F : Family x v T) (R : Row p θ w 0) (hz : ∀ c, 0 < c → c ≤ θ → w c = 0) {M : Finset (Finset V)} {u h : Finset V → V}
    {up : Finset V → Bool} (HM : Mends x v T M u h up) (y : UnitAddCircle) :
    (∃ t ∈ untouched x v T, y ∈ miss x dir p (w0 x v w) t) ∨ (∃ t ∈ sides x v T, t ∉ M ∧ y ∈ Bad x v T dir p θ w t) ∨
      (∃ t ∈ M, y ∈ miss x dir p (rw' x v p θ w) t ∧ y ∉ free x v dir pole p θ w h up t) ∨
      (∃ t ∈ M, ∃ s ∈ M, ⟪x (u t), x (u s)⟫_ℝ = 0 ∧ y ∈ free x v dir pole p θ w h up t ∩ free x v dir pole p θ w h up s) ∨
      (∃ t ∈ T, ∃ a ∈ t, ∃ s ∈ T, ∃ b ∈ s, ¬Flat x v a ∧ ¬Flat x v b ∧ ⟪x a, x b⟫_ℝ = 0 ∧ y ∈ A1 x v dir p θ w a ∩ A1 x v dir p θ w b) ∨
      (∃ t ∈ M, ∃ s ∈ T, ∃ b ∈ s, ¬Flat x v b ∧ ⟪x (u t), x b⟫_ℝ = 0 ∧ Side x v (h t) (!up t) b ∧
        y ∈ free x v dir pole p θ w h up t ∩ A1 x v dir p θ w b) := by
  classical
  by_contra no
  push Not at no
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := no
  have hx := F.rays
  have sy : ∀ a b : V, ⟪x a, x b⟫_ℝ = 0 → ⟪x b, x a⟫_ℝ = 0 := fun a b h => by rw [real_inner_comm]; exact h
  have hit : ∀ {ω : V → ℝ} {t : Finset V}, y ∉ miss x dir p ω t → ∃ a ∈ t, y ∈ ActivePairs.arc x dir p (ω a) a := by
    intro ω t h
    simpa [miss] using h
  let K : V → Prop := Act x v T dir p w y
  -- the selected active rays
  let P : V → Prop := fun a => ¬Flat x v a ∧ (∃ t ∈ T, a ∈ t) ∧ (∀ k, Flat x v k → ⟪x k, x a⟫_ℝ = 0 → K k) ∧
    (y ∈ A1 x v dir p θ w a ∨ ∃ t ∈ M, a = u t ∧ y ∈ free x v dir pole p θ w h up t)
  have optP : ∀ t ∈ T, ∀ k ∈ t, Flat x v k → K k → ∀ a ∈ t, ¬Flat x v a → ∀ l, Flat x v l → ⟪x l, x a⟫_ℝ = 0 → K l := by
    intro t ht k hk fk Kk a ha fa l fl o
    have : l = k := foot hx fl fk o (base_orth (F.bases t ht) hk ha fun e => fa (e ▸ fk)) fun e => F.v_notMem ht (e ▸ ha)
    exact this ▸ Kk
  refine F.noZero ⟨{a | (Flat x v a ∧ ¬K a) ∨ P a}, ?_, ?_, ?_⟩
  · rintro (⟨h1, -⟩ | ⟨-, ⟨t, ht, h1⟩, -⟩)
    · exact not_flat_self hx h1
    · exact F.v_notMem ht h1
  · -- no right angle
    have PP : ∀ a b, P a → P b → ⟪x a, x b⟫_ℝ = 0 → y ∈ A1 x v dir p θ w b → (∃ t ∈ M, a = u t ∧ y ∈ free x v dir pole p θ w h up t) → False := by
      rintro a b ⟨fa, -, -, -⟩ ⟨fb, ⟨s, hs, bs⟩, -, -⟩ o yb ⟨t, ht, rfl, yt⟩
      by_cases bt : b ∈ t
      · refine yt.1 ?_
        exact mem_iUnion₂.2 ⟨b, bt, yb⟩
      · exact n6 t ht s hs b bs fb o (HM.side F ht bt fb o) ⟨yt, yb⟩
    rintro a (⟨fa, na⟩ | Pa) b (⟨fb, nb⟩ | Pb) nab o
    · exact F.noPerp a b fa fb o
    · exact na (Pb.2.2.1 a fa o)
    · exact nb (Pa.2.2.1 b fb (sy _ _ o))
    · rcases Pa.2.2.2 with ya | ya <;> rcases Pb.2.2.2 with yb | yb
      · obtain ⟨t, ht, at'⟩ := Pa.2.1
        obtain ⟨s, hs, bs⟩ := Pb.2.1
        exact n5 t ht a at' s hs b bs Pa.1 Pb.1 o ⟨ya, yb⟩
      · exact PP b a Pb Pa (sy _ _ o) ya yb
      · exact PP a b Pa Pb o yb ya
      · obtain ⟨t, ht, rfl, yt⟩ := ya
        obtain ⟨s, hs, rfl, ys⟩ := yb
        exact n4 t ht s hs o ⟨yt, ys⟩
  · -- every triple is met
    intro t ht
    by_cases tt : Touched x v t
    swap
    · obtain ⟨a, ha, ya⟩ := hit (n1 t (mem_untouched.2 ⟨ht, tt⟩))
      have an : a ∈ anchors x v T := mem_anchors.2 ⟨t, ht, tt, ha⟩
      exact ⟨a, ha, Or.inr ⟨anchor_active an, ⟨t, ht, ha⟩, fun k _ o => ⟨a, an, o, ya⟩, Or.inl (A0_sub R hz a ya)⟩⟩
    obtain ⟨k, hk, fk⟩ := id tt
    by_cases Kk : K k
    swap
    · exact ⟨k, hk, Or.inl ⟨fk, Kk⟩⟩
    have opt := optP t ht k hk fk Kk
    by_cases ym : y ∈ miss x dir p (rw' x v p θ w) t
    swap
    · obtain ⟨a, ha, ya⟩ := hit ym
      have fa : ¬Flat x v a := fun f => by
        have : y ∈ A1 x v dir p θ w a := ya
        rw [A1_flat R hx f] at this; exact this
      exact ⟨a, ha, Or.inr ⟨fa, ⟨t, ht, ha⟩, opt a ha fa, Or.inl ya⟩⟩
    by_cases tM : t ∈ M
    · by_cases yf : y ∈ free x v dir pole p θ w h up t
      · exact ⟨u t, HM.memu t tM, Or.inr ⟨HM.actu t tM, ⟨t, ht, HM.memu t tM⟩, opt _ (HM.memu t tM) (HM.actu t tM), Or.inr ⟨t, tM, rfl, yf⟩⟩⟩
      · exact absurd (n3 t tM ym) yf
    · exact absurd ⟨ym, k, hk, fk, Kk⟩ (n2 t (mem_sides.2 ⟨ht, tt⟩) tM)

end IndividualDescents
