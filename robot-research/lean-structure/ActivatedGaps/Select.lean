import ActivatedGaps.Clip

/-!
# The selection with perpendicular horizontals (101zm, sections 1 and 2)
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace NNReal
open TriangleRules Exchange ThreeSquares ActivePairs TwoSidedRepairs IndividualDescents
open Cutting hiding base_orth
open NineRequired hiding arc arc_meas arc_vol arc_inter pt

namespace ActivatedGaps

variable {V : Type} {x : V → E} {v : V} {T : Finset (Finset V)} {dir pole : E → UnitAddCircle} {p θ : ℝ} {w : ℝ → ℝ}

theorem osymm {a b : V} (h : ⟪x a, x b⟫_ℝ = 0) : ⟪x b, x a⟫_ℝ = 0 := by rw [real_inner_comm]; exact h

theorem mem_sds {t : Finset V} : t ∈ sds x v T ↔ t ∈ T ∧ Touched x v t ∧ v ∉ t := by classical exact Finset.mem_filter
theorem mem_wings {t : Finset V} : t ∈ wings v T ↔ t ∈ T ∧ v ∈ t := by classical exact Finset.mem_filter
theorem mem_counted {t : Finset V} : t ∈ counted x v T ↔ t ∈ sds x v T ∧ (Descends x v T t ∨ Crowded x v T t) := by classical exact Finset.mem_filter

theorem Fam.good (F : Fam x v T) : ∀ t ∈ sds x v T, IsBase x t ∧ v ∉ t := fun t ht => ⟨F.bases t (mem_sds.1 ht).1, (mem_sds.1 ht).2.2⟩

/-- A horizontal has at most one horizontal neighbour. -/
theorem flat_mate (hx : IsRays x) {h k k' : V} (hh : Flat x v h) (hk : Flat x v k) (hk' : Flat x v k') (o : ⟪x h, x k⟫_ℝ = 0) (o' : ⟪x h, x k'⟫_ℝ = 0) :
    k = k' := by
  by_contra n
  exact BowTies.no_ring_of_four (bowRays hx) (a := v) (b := k) (c := h) (d := k') (fun e => not_flat_self hx (e ▸ hh : Flat x v v)) n hk (osymm o) o' (osymm hk')

/-- A triple with two horizontals contains `v`. -/
theorem two_flats (hx : IsRays x) {t : Finset V} (tb : IsBase x t) {h k : V} (h1 : h ∈ t) (k1 : k ∈ t) (hh : Flat x v h) (hk : Flat x v k)
    (n : h ≠ k) : ∀ a ∈ t, a = v ∨ a = h ∨ a = k := by
  intro a ha
  by_contra c
  push Not at c
  exact BowTies.no_ring_of_four (bowRays hx) (a := v) (b := h) (c := a) (d := k) c.1.symm n hh (base_orth tb h1 ha c.2.1.symm)
    (base_orth tb ha k1 c.2.2) (osymm hk)

theorem v_mem_of_two (hx : IsRays x) {t : Finset V} (tb : IsBase x t) {h k : V} (h1 : h ∈ t) (k1 : k ∈ t) (hh : Flat x v h) (hk : Flat x v k)
    (n : h ≠ k) : v ∈ t := by
  classical
  by_contra nv
  have : t ⊆ {h, k} := fun a ha => by
    rcases two_flats hx tb h1 k1 hh hk n a ha with rfl | rfl | rfl
    · exact absurd ha nv
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have := Finset.card_le_card this
  rw [tb.card_eq, Finset.card_pair n] at this; omega

theorem flat_uniq (hx : IsRays x) {t : Finset V} (tb : IsBase x t) (vt : v ∉ t) {h k : V} (h1 : h ∈ t) (k1 : k ∈ t) (hh : Flat x v h)
    (hk : Flat x v k) : h = k := by
  by_contra n; exact vt (v_mem_of_two hx tb h1 k1 hh hk n)

/-- A side with its options. -/
theorem Fam.exists_side (F : Fam x v T) {t : Finset V} (ht : t ∈ sds x v T) : ∃ u w h, Trio x v t u w h := by
  obtain ⟨tT, ⟨h, hh, h0⟩, vt⟩ := mem_sds.1 ht
  have tb := F.bases t tT
  obtain ⟨u, hu, n⟩ : ∃ u ∈ t, u ≠ h := by
    by_contra k
    push Not at k
    have c := Finset.card_le_card (fun u hu => Finset.mem_singleton.2 (k u hu) : t ⊆ {h})
    rw [tb.card_eq, Finset.card_singleton] at c
    omega
  have au : ¬Flat x v u := fun k => n (flat_uniq F.rays tb vt hu hh k h0)
  obtain ⟨w, W⟩ := exists_trio F.rays tb vt hu hh au h0
  exact ⟨u, w, h, W⟩

/-! ### Repairs -/

section mends
variable {M : Finset (Finset V)} {u h : Finset V → V} {up : Finset V → Bool}

theorem mtrio (F : Fam x v T) (HM : Mends x v (sds x v T) M u h up) {t : Finset V} (ht : t ∈ M) : ∃ a, Trio x v t (u t) a (h t) :=
  exists_trio F.rays (F.good t (HM.mem t ht)).1 (F.good t (HM.mem t ht)).2 (HM.memu t ht) (HM.memh t ht) (HM.actu t ht) (HM.h0 t ht)

theorem mside (F : Fam x v T) (HM : Mends x v (sds x v T) M u h up) {t : Finset V} (ht : t ∈ M) {y : V} (hy : y ∉ t) (ay : ¬Flat x v y)
    (o : ⟪x (u t), x y⟫_ℝ = 0) : Side x v (h t) (!up t) y :=
  (side_or F.rays (F.good t (HM.mem t ht)).1 (HM.memu t ht) (HM.memh t ht) (fun e => HM.actu t ht (e ▸ HM.h0 t ht)) hy ay o (up t)).resolve_left
    (HM.lacks t ht y ay o)

/-- An active ray is in one side only. -/
theorem side_eq (F : Fam x v T) {s t : Finset V} (hs : s ∈ sds x v T) (ht : t ∈ sds x v T) {a : V} (fa : ¬Flat x v a) (h1 : a ∈ s) (h2 : a ∈ t) : s = t :=
  only_pair F.rays F.good hs ht (mem_sds.1 hs).2.1 (mem_sds.1 ht).2.1 fa h1 h2

theorem mnotMem (F : Fam x v T) (HM : Mends x v (sds x v T) M u h up) {t s : Finset V} (ht : t ∈ M) (hs : s ∈ M) (o : ⟪x (u t), x (u s)⟫_ℝ = 0) :
    u s ∉ t := by
  intro h1
  have e : s = t := side_eq F (HM.mem s hs) (HM.mem t ht) (HM.actu s hs) (HM.memu s hs) h1
  rw [e] at o
  exact F.rays.ne_zero _ (inner_self_eq_zero.1 o)

theorem mcolour (F : Fam x v T) (HM : Mends x v (sds x v T) M u h up) (hd : Dirs x v dir pole) :
    ∃ c : Finset V → Prop, ∀ t ∈ M, ∀ s ∈ M, ⟪x (u t), x (u s)⟫_ℝ = 0 → (c t ↔ ¬c s) := by
  classical
  have hx := F.rays
  have co : ∀ t, ∃ η : ℝ, t ∈ M → (η = 1 ∨ η = -1) ∧ ∀ y, ¬Flat x v y → ⟪x (u t), x y⟫_ℝ = 0 → Side x v (h t) (!up t) y →
      dir (x y) = TwoSidedRepairs.pt (dir (x (u t))) (sg η (up t)) (-(D (cosSq (x v) (x (u t))) (cosSq (x v) (x y)) / 2)) ∧
        D (cosSq (x v) (x (u t))) (cosSq (x v) (x y)) < 1 := by
    intro t
    by_cases ht : t ∈ M
    · obtain ⟨a, W⟩ := mtrio F HM ht
      obtain ⟨η, h1, -, h2⟩ := exists_coords hx hd W
      refine ⟨η, fun _ => ⟨h1, fun y a1 a2 a3 => ?_⟩⟩
      rw [← pt_neg_sg]; exact h2 y _ a1 a2 a3
    · exact ⟨0, fun h => absurd h ht⟩
  choose η hη using co
  refine ⟨fun t => sg (η t) (up t) = 1, fun t ht s hs o => ?_⟩
  obtain ⟨k1, k2⟩ := hη t ht
  obtain ⟨k3, k4⟩ := hη s hs
  obtain ⟨p1, lt⟩ := k2 (u s) (HM.actu s hs) o (mside F HM ht (mnotMem F HM ht hs o) (HM.actu s hs) o)
  obtain ⟨p2, -⟩ := k4 (u t) (HM.actu t ht) (osymm o) (mside F HM hs (mnotMem F HM hs ht (osymm o)) (HM.actu t ht) (osymm o))
  rw [D_comm] at p2
  have := opp_dir (sg_or k1 _) (sg_or k3 _) D_lt.1 (by linarith) p1 p2
  beta_reduce
  rw [this]
  rcases sg_or k1 (up t) with e | e <;> rw [e] <;> norm_num

/-- Different repaired options. -/
theorem minj (F : Fam x v T) (HM : Mends x v (sds x v T) M u h up) {t s : Finset V} (ht : t ∈ M) (hs : s ∈ M) (e : u t = u s) : t = s :=
  side_eq F (HM.mem t ht) (HM.mem s hs) (HM.actu t ht) (HM.memu t ht) (e ▸ HM.memu s hs)

end mends

/-- **The forest**: a bipartite graph on at most five vertices without a four-cycle has fewer edges than vertices. -/
theorem small_forest {τ : Type} [DecidableEq τ] {A B : Finset τ} {K : Finset (τ × τ)} (hK : K ⊆ A ×ˢ B) (h2 : A.card ≤ 2) (h1 : 0 < A.card + B.card)
    (no : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → ∀ b b', (a, b) ∈ K → (a', b) ∈ K → (a, b') ∈ K → (a', b') ∈ K → b = b') : K.card + 1 ≤ A.card + B.card := by
  classical
  let N : τ → Finset τ := fun a => B.filter fun b => (a, b) ∈ K
  have e : K.card = ∑ a ∈ A, (N a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A) fun k hk => (Finset.mem_product.1 (hK hk)).1]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.card_bij (fun k _ => k.2) ?_ ?_ ?_
    · rintro ⟨a', b⟩ h; obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 (hK h1)).2, h1⟩
    · rintro ⟨a1, b1⟩ h ⟨a2, b2⟩ h' (rfl : b1 = b2)
      rw [show a1 = a from (Finset.mem_filter.1 h).2, show a2 = a from (Finset.mem_filter.1 h').2]
    · intro b hb; exact ⟨(a, b), Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).2, rfl⟩, rfl⟩
  have le : ∀ a, (N a).card ≤ B.card := fun a => Finset.card_filter_le _ _
  rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2) with c | c | c
  · rw [Finset.card_eq_zero.1 c, Finset.sum_empty] at e; omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 c
    rw [Finset.sum_singleton] at e; have := le a; omega
  · obtain ⟨a, a', n, rfl⟩ := Finset.card_eq_two.1 c
    rw [Finset.sum_pair n] at e
    have u := Finset.card_union_add_card_inter (N a) (N a')
    have u1 : (N a ∪ N a').card ≤ B.card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have u2 : (N a ∩ N a').card ≤ 1 := Finset.card_le_one.2 fun b hb b' hb' => by
      rw [Finset.mem_inter] at hb hb'
      exact no a (Finset.mem_insert_self _ _) a' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) n b b' (Finset.mem_filter.1 hb.1).2
        (Finset.mem_filter.1 hb.2).2 (Finset.mem_filter.1 hb'.1).2 (Finset.mem_filter.1 hb'.2).2
    omega

/-! ### Activation -/

/-- The phase `y` is within an eighth of the line of the options at the horizontal `h`. -/
def Close (x : V → E) (pole : E → UnitAddCircle) (y : UnitAddCircle) (h : V) : Prop := |‖y - pole (x h)‖ - 1 / 4| ≤ 1 / 8

/-- One of two perpendicular lines is close. -/
theorem close_or (hx : IsRays x) (hq : Quarter x v pole) {h k : V} (hh : Flat x v h) (hk : Flat x v k) (o : ⟪x h, x k⟫_ℝ = 0) (y : UnitAddCircle) :
    Close x pole y h ∨ Close x pole y k := by
  have q := hq (x k) (x h) (hx.ne_zero k) (hx.ne_zero h) hk hh (osymm o)
  obtain ⟨r, hr, e, n⟩ := exists_pt (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (pole (x h)) y
  have hr' := abs_le.1 hr
  unfold Close
  rw [n]
  by_cases c : |(|r| - 1 / 4)| ≤ 1 / 8
  · exact Or.inl c
  right
  have c' : |r| < 1 / 8 ∨ 3 / 8 < |r| := by
    by_contra d; push Not at d; exact c (by rw [abs_le]; constructor <;> linarith)
  rcases quarter q with e' | e'
  · rw [e, e', pt_sub, one_mul]
    rcases le_or_gt (-(1 / 4)) r with l | l
    · rw [nrm (by rw [abs_le]; constructor <;> linarith), abs_le]
      rcases abs_cases r with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (r - 1 / 4) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a] at c' <;> rw [b] <;>
        rcases c' with c' | c' <;> constructor <;> linarith
    · rw [nrm' (by rw [abs_of_neg (show r - 1 / 4 < 0 by linarith)]; linarith) (by rw [abs_of_neg (show r - 1 / 4 < 0 by linarith)]; linarith),
        abs_of_neg (show r - 1 / 4 < 0 by linarith), abs_le]
      rcases abs_cases r with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at c' <;> rcases c' with c' | c' <;> constructor <;> linarith
  · rw [e, e', pt_sub, one_mul]
    rcases le_or_gt r (1 / 4) with l | l
    · rw [nrm (by rw [abs_le]; constructor <;> linarith), abs_le]
      rcases abs_cases r with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases (r - -(1 / 4)) with ⟨b, _⟩ | ⟨b, _⟩ <;> rw [a] at c' <;> rw [b] <;>
        rcases c' with c' | c' <;> constructor <;> linarith
    · rw [nrm' (by rw [abs_of_pos (show 0 < r - -(1 / 4) by linarith)]; linarith) (by rw [abs_of_pos (show 0 < r - -(1 / 4) by linarith)]; linarith),
        abs_of_pos (show 0 < r - -(1 / 4) by linarith), abs_le]
      rcases abs_cases r with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at c' <;> rcases c' with c' | c' <;> constructor <;> linarith

/-- **The activated horizontals** at one phase: those with a selected anchor; at a perpendicular pair without one, exactly one, by the rule of
the text. -/
theorem exists_active (hx : IsRays x) (hq : Quarter x v pole) (A : V → Prop) (y : UnitAddCircle) : ∃ K : V → Prop, (∀ h, A h → K h) ∧
    (∀ h k, Flat x v h → Flat x v k → ⟪x h, x k⟫_ℝ = 0 → K h ∨ K k) ∧
    ∀ h, Flat x v h → K h → ¬A h → ∃ k, Flat x v k ∧ ⟪x h, x k⟫_ℝ = 0 ∧ ¬K k ∧ (¬HasSide x v T h ∨ HasSide x v T k ∧ Close x pole y h) := by
  classical
  let G : V → V → Prop := fun h k => ¬HasSide x v T h ∨ HasSide x v T k ∧ Close x pole y h
  let R : V → V → Prop := WellOrderingRel
  have as : ∀ {a b}, R a b → ¬R b a := fun h h' => asymm_of WellOrderingRel h h'
  refine ⟨fun h => A h ∨ ∃ k, Flat x v k ∧ ⟪x h, x k⟫_ℝ = 0 ∧ ¬A k ∧ G h k ∧ (¬G k h ∨ R h k), fun h => Or.inl, fun h k hh hk o => ?_, fun h hh Kh na => ?_⟩
  · by_cases a : A h
    · exact Or.inl (Or.inl a)
    by_cases b : A k
    · exact Or.inr (Or.inl b)
    have n : h ≠ k := fun e => hx.ne_zero h (inner_self_eq_zero.1 (by rw [← e] at o; exact o))
    have tot : G h k ∨ G k h := by
      by_cases s : HasSide x v T h
      · by_cases s' : HasSide x v T k
        · rcases close_or hx hq hh hk o y with c | c
          · exact Or.inl (Or.inr ⟨s', c⟩)
          · exact Or.inr (Or.inr ⟨s, c⟩)
        · exact Or.inr (Or.inl s')
      · exact Or.inl (Or.inl s)
    by_cases g : G h k
    · by_cases g' : G k h
      · rcases trichotomous_of WellOrderingRel h k with c | c | c
        · exact Or.inl (Or.inr ⟨k, hk, o, b, g, Or.inr c⟩)
        · exact absurd c n
        · exact Or.inr (Or.inr ⟨h, hh, osymm o, a, g', Or.inr c⟩)
      · exact Or.inl (Or.inr ⟨k, hk, o, b, g, Or.inl g'⟩)
    · exact Or.inr (Or.inr ⟨h, hh, osymm o, a, tot.resolve_left g, Or.inl g⟩)
  · obtain ⟨k, hk, o, nk, g, c⟩ := Kh.resolve_left na
    refine ⟨k, hk, o, ?_, g⟩
    rintro (a | ⟨h', hh', o', -, g', c'⟩)
    · exact nk a
    · obtain rfl := flat_mate hx hk hh hh' (osymm o) o'
      rcases c with c | c
      · exact c g'
      · rcases c' with c' | c'
        · exact c' g
        · exact as c c'

/-! ### The selection -/

/-- The clipped set where neither option is selected. -/
def cmiss (x : V → E) (v : V) (dir : E → UnitAddCircle) (p θ : ℝ) (w : ℝ → ℝ) (t : Finset V) : Set UnitAddCircle :=
  miss x dir p (rw' x v p θ w) t ∩ near x v dir p (w 1) t

/-- All horizontals of `t` have selected anchors. -/
def both (x : V → E) (v : V) (T : Finset (Finset V)) (dir : E → UnitAddCircle) (p : ℝ) (w : ℝ → ℝ) (t : Finset V) : Set UnitAddCircle :=
  {y | ∀ h ∈ t, Flat x v h → Act x v T dir p w y h}

/-- An anchor is different from `v`. -/
theorem anchor_ne (hx : IsRays x) (F : Fam x v T) {a : V} (h : a ∈ anchors x v T) : a ≠ v := by
  classical
  rintro rfl
  obtain ⟨t, ht, n, at'⟩ := mem_anchors.1 h
  have tb := F.bases t ht
  obtain ⟨b, hb, hn⟩ : ∃ b ∈ t, b ≠ a := by
    by_contra k; push Not at k
    have c := Finset.card_le_card (fun u hu => Finset.mem_singleton.2 (k u hu) : t ⊆ {a})
    rw [tb.card_eq, Finset.card_singleton] at c; omega
  exact n ⟨b, hb, base_orth tb at' hb hn.symm⟩

/-- If the horizontal of a side is activated, the phase is in the clip of this side. -/
theorem near_of (F : Fam x v T) (hd : Dirs x v dir pole) (R : Row p θ w 0) (mo : Monotone w) (q : p ≤ 4 * w 1) {y : UnitAddCircle} {t : Finset V}
    (ht : t ∈ sds x v T) {h : V} (hh : h ∈ t) (fh : Flat x v h) (c : Act x v T dir p w y h ∨ Close x pole y h) : y ∈ near x v dir p (w 1) t := by
  have hx := F.rays
  have hp := R.p_pos
  have hW : 0 < w 1 := by linarith
  obtain ⟨u, w', h', S⟩ := F.exists_side ht
  obtain rfl := flat_uniq hx (F.good t ht).1 (F.good t ht).2 hh S.memh fh S.h0
  rcases c with ⟨a, an, o, ya⟩ | c
  · have fa := anchor_active an
    have ya' : ∀ b, dir (x a) = dir (x b) → y ∈ ActivePairs.arc x dir p (w 1) b := by
      intro b e
      unfold A0 w0 at ya
      rw [ite_eq_left (height_pos hx fa)] at ya
      have := arc_mono dir hp (mo (height_le (v := v) hx a)) a ya
      unfold ActivePairs.arc at this ⊢; rwa [e] at this
    rcases dir_or hx hd S (anchor_ne hx F an) o with e | e
    · exact ⟨u, S.memu, S.actu, ya' u e⟩
    · exact ⟨w', S.memw, S.actw, ya' w' e⟩
  · have q1 := (hd.side (x h) (x u) (hx.ne_zero h) fh (hx.ne_zero u) (by linarith [S.sum, height_pos hx S.actw])).2.2 S.orthu
    have q8 : 1 / 8 ≤ w 1 / (2 * p) := by rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hl := abs_le.1 c
    -- the distances of `y` to the two opposite directions
    obtain ⟨r, hr, e, n⟩ := exists_pt (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (pole (x h)) y
    rw [n] at hl
    have key : ∀ b, dir (x b) = pt (pole (x h)) 1 (1 / 4) ∨ dir (x b) = pt (pole (x h)) 1 (-(1 / 4)) → b ∈ t → ¬Flat x v b →
        (dir (x b) = pt (pole (x h)) 1 (1 / 4) → 0 ≤ r) → (dir (x b) = pt (pole (x h)) 1 (-(1 / 4)) → r ≤ 0) → y ∈ near x v dir p (w 1) t := by
      intro b hb bt fb k1 k2
      refine ⟨b, bt, fb, ?_⟩
      unfold ActivePairs.arc; rw [ite_eq_left hW, mem_closedBall, dist_eq_norm]
      refine le_trans ?_ q8
      rcases hb with hb | hb
      · have := k1 hb; rw [abs_of_nonneg this] at hl hr
        rw [hb, e, pt_sub, one_mul, nrm (by rw [abs_le]; constructor <;> linarith), abs_le]; constructor <;> linarith
      · have := k2 hb; rw [abs_of_nonpos this] at hl hr
        rw [hb, e, pt_sub, one_mul, nrm (by rw [abs_le]; constructor <;> linarith), abs_le]; constructor <;> linarith
    have q2 := (hd.side (x h) (x w') (hx.ne_zero h) fh (hx.ne_zero w') (by linarith [S.sum, height_pos hx S.actu])).2.2 S.orthw
    have ne : pt (pole (x h)) 1 (1 / 4) ≠ pt (pole (x h)) 1 (-(1 / 4)) := by
      rw [ne_eq, ← sub_eq_zero, pt_sub, ← norm_eq_zero, one_mul, nrm (by norm_num [abs_of_pos])]; norm_num
    have du := dir_ne hx hd S
    rcases le_total 0 r with r0 | r0
    · rcases quarter q1 with e1 | e1
      · exact key u (Or.inl e1) S.memu S.actu (fun _ => r0) fun e2 => absurd (e1.symm.trans e2) ne
      · have e2 := (quarter q2).resolve_right fun e2 => du (e2.trans e1.symm)
        exact key w' (Or.inl e2) S.memw S.actw (fun _ => r0) fun e3 => absurd (e2.symm.trans e3) ne
    · rcases quarter q1 with e1 | e1
      · have e2 := (quarter q2).resolve_left fun e2 => du (e2.trans e1.symm)
        exact key w' (Or.inr e2) S.memw S.actw (fun e3 => absurd (e3.symm.trans e2) ne) fun _ => r0
      · exact key u (Or.inr e1) S.memu S.actu (fun e3 => absurd (e3.symm.trans e1) ne) fun _ => r0

/-- **The selection.**  Outside the listed sets there would be a colouring with `v` at zero. -/
theorem cover (F : Fam x v T) (hd : Dirs x v dir pole) (hq : Quarter x v pole) (R : Row p θ w 0) (mo : Monotone w) (q : p ≤ 4 * w 1)
    (hz : ∀ c, 0 < c → c ≤ θ → w c = 0) {M : Finset (Finset V)} {u h : Finset V → V}
    {up : Finset V → Bool} (HM : Mends x v (sds x v T) M u h up) (y : UnitAddCircle) :
    (∃ t ∈ untouched x v T, y ∈ miss x dir p (w0 x v w) t) ∨ (∃ t ∈ sds x v T, t ∉ M ∧ ¬Crowded x v T t ∧ y ∈ Bad x v T dir p θ w t) ∨
      (∃ t ∈ sds x v T, t ∉ M ∧ Crowded x v T t ∧ y ∈ cmiss x v dir p θ w t) ∨
      (∃ t ∈ M, y ∈ cmiss x v dir p θ w t ∧ y ∉ cgap x v dir pole p θ w t (h t) (up t)) ∨
      (∃ t ∈ M, ∃ s ∈ M, ⟪x (u t), x (u s)⟫_ℝ = 0 ∧ y ∈ cgap x v dir pole p θ w t (h t) (up t) ∩ cgap x v dir pole p θ w s (h s) (up s)) ∨
      (∃ t ∈ T, ∃ a ∈ t, ∃ s ∈ T, ∃ b ∈ s, ¬Flat x v a ∧ ¬Flat x v b ∧ ⟪x a, x b⟫_ℝ = 0 ∧ y ∈ A1 x v dir p θ w a ∩ A1 x v dir p θ w b) ∨
      (∃ t ∈ M, ∃ s ∈ T, ∃ b ∈ s, ¬Flat x v b ∧ ⟪x (u t), x b⟫_ℝ = 0 ∧ Side x v (h t) (!up t) b ∧
        y ∈ cgap x v dir pole p θ w t (h t) (up t) ∩ A1 x v dir p θ w b) ∨
      ∃ t ∈ wings v T, y ∈ both x v T dir p w t := by
  classical
  by_contra no
  push Not at no
  obtain ⟨n1, n2, n2', n3, n4, n5, n6, n7⟩ := no
  have hx := F.rays
  have hit : ∀ {ω : V → ℝ} {t : Finset V}, y ∉ miss x dir p ω t → ∃ a ∈ t, y ∈ ActivePairs.arc x dir p (ω a) a := by
    intro ω t h
    simpa [miss] using h
  obtain ⟨K, K1, K2, K3⟩ := exists_active (T := T) hx hq (Act x v T dir p w y) y
  let P : V → Prop := fun a => ¬Flat x v a ∧ a ≠ v ∧ (∃ t ∈ T, a ∈ t) ∧ (∀ k, Flat x v k → ⟪x k, x a⟫_ℝ = 0 → K k) ∧
    (y ∈ A1 x v dir p θ w a ∨ ∃ t ∈ M, a = u t ∧ y ∈ cgap x v dir pole p θ w t (h t) (up t))
  have optP : ∀ t ∈ T, v ∉ t → ∀ k ∈ t, Flat x v k → K k → ∀ a ∈ t, ¬Flat x v a → ∀ l, Flat x v l → ⟪x l, x a⟫_ℝ = 0 → K l := by
    intro t ht vt k hk fk Kk a ha fa l fl o
    have : l = k := foot hx fl fk o (base_orth (F.bases t ht) hk ha fun e => fa (e ▸ fk)) fun e => vt (e ▸ ha)
    exact this ▸ Kk
  refine F.noZero ⟨{a | (Flat x v a ∧ ¬K a) ∨ P a}, ?_, ?_, ?_⟩
  · rintro (⟨h1, -⟩ | ⟨-, h1, -⟩)
    · exact not_flat_self hx h1
    · exact h1 rfl
  · have PP : ∀ a b, P a → P b → ⟪x a, x b⟫_ℝ = 0 → y ∈ A1 x v dir p θ w b →
        (∃ t ∈ M, a = u t ∧ y ∈ cgap x v dir pole p θ w t (h t) (up t)) → False := by
      rintro a b ⟨fa, -, -, -, -⟩ ⟨fb, -, ⟨s, hs, bs⟩, -, -⟩ o yb ⟨t, ht, rfl, yt⟩
      by_cases bt : b ∈ t
      · exact yt.1.1 (mem_iUnion₂.2 ⟨b, bt, yb⟩)
      · exact n6 t ht s hs b bs fb o (mside F HM ht bt fb o) ⟨yt, yb⟩
    rintro a (⟨fa, na⟩ | Pa) b (⟨fb, nb⟩ | Pb) nab o
    · rcases K2 a b fa fb o with k | k
      exacts [na k, nb k]
    · exact na (Pb.2.2.2.1 a fa o)
    · exact nb (Pa.2.2.2.1 b fb (osymm o))
    · rcases Pa.2.2.2.2 with ya | ya <;> rcases Pb.2.2.2.2 with yb | yb
      · obtain ⟨t, ht, at'⟩ := Pa.2.2.1
        obtain ⟨s, hs, bs⟩ := Pb.2.2.1
        exact n5 t ht a at' s hs b bs Pa.1 Pb.1 o ⟨ya, yb⟩
      · exact PP b a Pb Pa (osymm o) ya yb
      · exact PP a b Pa Pb o yb ya
      · obtain ⟨t, ht, rfl, yt⟩ := ya
        obtain ⟨s, hs, rfl, ys⟩ := yb
        exact n4 t ht s hs o ⟨yt, ys⟩
  · intro t ht
    by_cases tt : Touched x v t
    swap
    · obtain ⟨a, ha, ya⟩ := hit (n1 t (mem_untouched.2 ⟨ht, tt⟩))
      have an : a ∈ anchors x v T := mem_anchors.2 ⟨t, ht, tt, ha⟩
      exact ⟨a, ha, Or.inr ⟨anchor_active an, anchor_ne hx F an, ⟨t, ht, ha⟩, fun k _ o => K1 k ⟨a, an, o, ya⟩, Or.inl (A0_sub R hz a ya)⟩⟩
    by_cases vt : v ∈ t
    · -- a triple through `v`
      by_contra c
      push Not at c
      have all : ∀ k ∈ t, Flat x v k → K k := fun k hk fk => by
        by_contra nk; exact c k hk (Or.inl ⟨fk, nk⟩)
      refine n7 t (mem_wings.2 ⟨ht, vt⟩) fun k hk fk => ?_
      by_contra na
      obtain ⟨l, fl, o, nl, -⟩ := K3 k fk (all k hk fk) na
      have tb := F.bases t ht
      have kv : k ≠ v := fun e => not_flat_self hx (e ▸ fk : Flat x v v)
      obtain ⟨m, hm, hn⟩ : ∃ m ∈ t, m ∉ ({v, k} : Finset V) := by
        by_contra z; push Not at z
        have := Finset.card_le_card (fun m hm => z m hm : t ⊆ {v, k})
        rw [tb.card_eq, Finset.card_pair kv.symm] at this; omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have fm : Flat x v m := base_orth tb vt hm (Ne.symm hn.1)
      obtain rfl := flat_mate hx fk fm fl (base_orth tb hk hm (Ne.symm hn.2)) o
      exact nl (all m hm fm)
    have tS : t ∈ sds x v T := mem_sds.2 ⟨ht, tt, vt⟩
    obtain ⟨k, hk, fk⟩ := id tt
    by_cases Kk : K k
    swap
    · exact ⟨k, hk, Or.inl ⟨fk, Kk⟩⟩
    have opt := optP t ht vt k hk fk Kk
    have av : ∀ a ∈ t, a ≠ v := fun a ha e => vt (e ▸ ha)
    by_cases ym : y ∈ miss x dir p (rw' x v p θ w) t
    swap
    · obtain ⟨a, ha, ya⟩ := hit ym
      have fa : ¬Flat x v a := fun f => by
        have : y ∈ A1 x v dir p θ w a := ya
        rw [A1_flat R hx f] at this; exact this
      exact ⟨a, ha, Or.inr ⟨fa, av a ha, ⟨t, ht, ha⟩, opt a ha fa, Or.inl ya⟩⟩
    -- activated without an anchor: then the side is crowded
    have why : Act x v T dir p w y k ∨ Crowded x v T t ∧ Close x pole y k := by
      by_cases a : Act x v T dir p w y k
      · exact Or.inl a
      obtain ⟨l, fl, o, -, g⟩ := K3 k fk Kk a
      rcases g with g | ⟨g, g'⟩
      · exact absurd ⟨t, tS, hk⟩ g
      · exact Or.inr ⟨⟨k, hk, fk, l, fl, o, g⟩, g'⟩
    have yc : y ∈ cmiss x v dir p θ w t := ⟨ym, near_of F hd R mo q tS hk fk (why.imp id And.right)⟩
    by_cases tM : t ∈ M
    · by_cases yf : y ∈ cgap x v dir pole p θ w t (h t) (up t)
      · exact ⟨u t, HM.memu t tM, Or.inr ⟨HM.actu t tM, av _ (HM.memu t tM), ⟨t, ht, HM.memu t tM⟩, opt _ (HM.memu t tM) (HM.actu t tM),
          Or.inr ⟨t, tM, rfl, yf⟩⟩⟩
      · exact absurd (n3 t tM yc) yf
    · by_cases cr : Crowded x v T t
      · exact absurd yc (n2' t tS tM cr)
      · exact absurd ⟨ym, k, hk, fk, why.resolve_right fun z => cr z.1⟩ (n2 t tS tM cr)

end ActivatedGaps
