import StrongLinks.Rigid
import StrongLinks.Losses
import StrongLinks.NinthCheck

/-!
# 056bp29, section 5: a ninth base

READ THIS.  `ninth`: a further base has at most five right angles between its new rays and the 24 rays of either pattern.  The cases are those of the text: every new ray has at most one old ray at a right
angle; or one new ray `f` has two, so it is their common perpendicular, and either the other rays have none (at most three in all), or another new ray has one, `q`, and the base is determined by `f` and `q`.
The checks are calculations with integers (`NinthData.lean`, `NinthCheck.lean`), done by the kernel.  Nothing is assumed.
-/

open scoped InnerProductSpace
open TriangleRules Finset SevenAndThree

namespace StrongLinks

/-! ### What the check says -/

/-- The number for a new ray, 0 for an old one, without the evaluation order. -/
theorem newCnt_eq (L : List Tri) (g p : Tri) : newCnt L g p = if cnt (low g p) L ≤ 1 then cnt (low g p) L else if oldT p L = true then 0 else cnt (low g p) L := by
  rw [newCnt, force3_eq, forceN_eq]
  by_cases h : cnt (low g p) L ≤ 1
  · rw [if_pos h, show Nat.ble (cnt (low g p) L) 1 = true from by rw [Nat.ble_eq]; exact h]; rfl
  · rw [if_neg h, show Nat.ble (cnt (low g p) L) 1 = false from by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h]
    cases oldT p L <;> rfl

/-- The common perpendicular in the metric `g`. -/
def crossT (g p q : Tri) : Tri := cross3 (low g p) (low g q)

theorem goodPole_spec {L : List Tri} {g p : Tri} (h : goodPole L g p = true) : oldT p L = true ∨ cnt (low g p) L ≤ 3 ∧ ∀ q ∈ L, zeroT (crossT g p q) = false ∧ zeroT (crossT g p (crossT g p q)) = false ∧
    cnt (low g p) L + newCnt L g (crossT g p q) + newCnt L g (crossT g p (crossT g p q)) ≤ 5 := by
  unfold goodPole at h
  cases o : oldT p L with
  | true => exact Or.inl rfl
  | false =>
    rw [o, cond_false, force3_eq, forceN_eq, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
    refine Or.inr ⟨h.1, fun q hq => ?_⟩
    have := h.2 q hq
    simp only [force3_eq, goodPair, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

/-- Two members of the list where `P` holds: the first two. -/
theorem first_two {α : Type} (P : α → Bool) : ∀ L : List α, 2 ≤ L.countP P → ∃ l1 l2 p q, L = l1 ++ q :: l2 ∧ p ∈ l1 ∧ P p = true ∧ P q = true ∧ l1.countP P ≤ 1 := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro h; simp at h
  | append_singleton L r ih =>
    intro h
    by_cases k : 2 ≤ L.countP P
    · obtain ⟨l1, l2, p, q, e, h1, h2, h3, h4⟩ := ih k
      exact ⟨l1, l2 ++ [r], p, q, by rw [e]; simp, h1, h2, h3, h4⟩
    · rw [List.countP_append, List.countP_singleton] at h
      have hr : P r = true := by
        by_contra n; rw [if_neg n] at h; exact k h
      have h1 : 0 < L.countP P := by rw [if_pos hr] at h; omega
      obtain ⟨p, hp, h2⟩ := List.countP_pos_iff.1 h1
      exact ⟨L, [], p, r, rfl, hp, h2, hr, by omega⟩

/-! ### Real vectors with integer coordinates -/

/-- `v` is on the line of `p` in the axes `X`. -/
def OnLine (X : Fin 3 → E) (v : E) (p : Tri) : Prop := ∃ r : ℝ, r ≠ 0 ∧ v = r • ((p.1 : ℝ) • X 0 + (p.2.1 : ℝ) • X 1 + (p.2.2 : ℝ) • X 2)

/-- Orthogonal axes with the squared lengths `C g`. -/
structure AxesT (X : Fin 3 → E) (g : Tri) (C : ℝ) : Prop where
  pos : 0 < C
  g0 : 0 < g.1
  g1 : 0 < g.2.1
  g2 : 0 < g.2.2
  dot : ∀ a b c a' b' c' : ℝ, ⟪a • X 0 + b • X 1 + c • X 2, a' • X 0 + b' • X 1 + c' • X 2⟫_ℝ = C * (g.1 * a * a' + g.2.1 * b * b' + g.2.2 * c * c')

variable {X : Fin 3 → E} {g : Tri} {C : ℝ}

theorem AxesT.perp (A : AxesT X g C) {v w : E} {p q : Tri} (hv : OnLine X v p) (hw : OnLine X w q) : ⟪v, w⟫_ℝ = 0 ↔ dotT g p q = 0 := by
  obtain ⟨r, r0, rfl⟩ := hv; obtain ⟨s, s0, rfl⟩ := hw
  rw [real_inner_smul_left, real_inner_smul_right, A.dot, mul_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right r0, or_iff_right s0, or_iff_right A.pos.ne', ← Int.cast_eq_zero (α := ℝ)]
  unfold dotT; push_cast; rfl

theorem AxesT.ne (A : AxesT X g C) {p : Tri} (h : zeroT p = false) : (p.1 : ℝ) • X 0 + (p.2.1 : ℝ) • X 1 + (p.2.2 : ℝ) • X 2 ≠ 0 := fun e => by
  have s := A.dot p.1 p.2.1 p.2.2 p.1 p.2.1 p.2.2
  rw [e, inner_zero_left] at s
  have := (mul_eq_zero.1 s.symm).resolve_left A.pos.ne'
  have g0 : (0 : ℝ) < g.1 := by exact_mod_cast A.g0
  have g1 : (0 : ℝ) < g.2.1 := by exact_mod_cast A.g1
  have g2 : (0 : ℝ) < g.2.2 := by exact_mod_cast A.g2
  have a0 : (0 : ℝ) ≤ g.1 * p.1 * p.1 := by rw [mul_assoc]; exact mul_nonneg g0.le (mul_self_nonneg _)
  have a1 : (0 : ℝ) ≤ g.2.1 * p.2.1 * p.2.1 := by rw [mul_assoc]; exact mul_nonneg g1.le (mul_self_nonneg _)
  have a2 : (0 : ℝ) ≤ g.2.2 * p.2.2 * p.2.2 := by rw [mul_assoc]; exact mul_nonneg g2.le (mul_self_nonneg _)
  have z0 : (g.1 : ℝ) * p.1 * p.1 = 0 := by linarith
  have z1 : (g.2.1 : ℝ) * p.2.1 * p.2.1 = 0 := by linarith
  have z2 : (g.2.2 : ℝ) * p.2.2 * p.2.2 = 0 := by linarith
  have c0 : p.1 = 0 := by simpa [g0.ne'] using z0
  have c1 : p.2.1 = 0 := by simpa [g1.ne'] using z1
  have c2 : p.2.2 = 0 := by simpa [g2.ne'] using z2
  rw [zeroT, c0, c1, c2] at h; exact absurd h (by decide)

theorem cross_dot (g p q r : Tri) : dotT g (crossT g p q) r = g.1 * (g.2.1 * p.2.1 * (g.2.2 * q.2.2) - g.2.2 * p.2.2 * (g.2.1 * q.2.1)) * r.1 +
    g.2.1 * (g.2.2 * p.2.2 * (g.1 * q.1) - g.1 * p.1 * (g.2.2 * q.2.2)) * r.2.1 + g.2.2 * (g.1 * p.1 * (g.2.1 * q.2.1) - g.2.1 * p.2.1 * (g.1 * q.1)) * r.2.2 := rfl

/-- The common perpendicular. -/
theorem AxesT.cross (A : AxesT X g C) {v a b : E} {p q : Tri} (ha : OnLine X a p) (hb : OnLine X b q) (v0 : v ≠ 0) (li : LinearIndependent ℝ ![a, b]) (va : ⟪v, a⟫_ℝ = 0) (vb : ⟪v, b⟫_ℝ = 0)
    (nz : zeroT (crossT g p q) = false) : OnLine X v (crossT g p q) := by
  have w : OnLine X (((crossT g p q).1 : ℝ) • X 0 + ((crossT g p q).2.1 : ℝ) • X 1 + ((crossT g p q).2.2 : ℝ) • X 2) (crossT g p q) := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨r, e⟩ := ThirtyContacts.parallel li (A.ne nz) va vb ((A.perp w ha).2 (by rw [cross_dot]; ring)) ((A.perp w hb).2 (by rw [cross_dot]; ring))
  exact ⟨r, fun k => v0 (by rw [e, k, zero_smul]), e⟩

/-- Two vectors on lines with cross product zero are parallel. -/
theorem same_line {v w : E} {p q : Tri} (hv : OnLine X v p) (hw : OnLine X w q) (v0 : v ≠ 0) (z : zeroT (cross3 p q) = true) : ∃ r : ℝ, w = r • v := by
  obtain ⟨r, r0, rfl⟩ := hv; obtain ⟨s, s0, rfl⟩ := hw
  rw [zeroT, Bool.and_eq_true, Bool.and_eq_true, isZ_iff, isZ_iff, isZ_iff] at z
  obtain ⟨⟨z0, z1⟩, z2⟩ := z
  change p.2.1 * q.2.2 - p.2.2 * q.2.1 = 0 at z0; change p.2.2 * q.1 - p.1 * q.2.2 = 0 at z1; change p.1 * q.2.1 - p.2.1 * q.1 = 0 at z2
  have z0 : (p.2.1 : ℝ) * q.2.2 - p.2.2 * q.2.1 = 0 := by exact_mod_cast z0
  have z1 : (p.2.2 : ℝ) * q.1 - p.1 * q.2.2 = 0 := by exact_mod_cast z1
  have z2 : (p.1 : ℝ) * q.2.1 - p.2.1 * q.1 = 0 := by exact_mod_cast z2
  -- if `t p = b q`, componentwise, the two lines are the same
  have key : ∀ t b : ℝ, t ≠ 0 → t * q.1 = b * p.1 → t * q.2.1 = b * p.2.1 → t * q.2.2 = b * p.2.2 →
      ∃ c : ℝ, s • ((q.1 : ℝ) • X 0 + (q.2.1 : ℝ) • X 1 + (q.2.2 : ℝ) • X 2) = c • r • ((p.1 : ℝ) • X 0 + (p.2.1 : ℝ) • X 1 + (p.2.2 : ℝ) • X 2) := fun t b t0 h0 h1 h2 => by
    refine ⟨s * (b / t) * r⁻¹, ?_⟩
    have e0 : (q.1 : ℝ) = b / t * p.1 := by field_simp; linear_combination h0
    have e1 : (q.2.1 : ℝ) = b / t * p.2.1 := by field_simp; linear_combination h1
    have e2 : (q.2.2 : ℝ) = b / t * p.2.2 := by field_simp; linear_combination h2
    rw [e0, e1, e2, smul_smul, inv_mul_cancel_right₀ r0]; module
  by_cases p0 : (p.1 : ℝ) = 0
  · by_cases p1 : (p.2.1 : ℝ) = 0
    · by_cases p2 : (p.2.2 : ℝ) = 0
      · exact absurd (by rw [p0, p1, p2]; simp) v0
      · exact key p.2.2 q.2.2 p2 (by linear_combination z1) (by linear_combination -z0) (by ring)
    · exact key p.2.1 q.2.1 p1 (by linear_combination -z2) (by ring) (by linear_combination z0)
  · exact key p.1 q.1 p0 (by ring) (by linear_combination z2) (by linear_combination -z1)

/-! ### The count -/

theorem cnt_eq (p : Tri) : ∀ L : List Tri, cnt p L = L.countP fun q => isZ (dot3 p q)
  | [] => rfl
  | q :: L => by
    rw [cnt, forceN_eq, cnt_eq p L, List.countP_cons]
    cases isZ (dot3 p q) <;> rfl

theorem dot3_low (g p q : Tri) : dot3 (low g p) q = dotT g p q := rfl

theorem oldT_iff (p : Tri) : ∀ L : List Tri, oldT p L = true → ∃ q ∈ L, zeroT (cross3 p q) = true
  | [], h => by simp [oldT] at h
  | q :: L, h => by
    rw [oldT] at h
    cases z : zeroT (cross3 p q) with
    | true => exact ⟨q, by simp, z⟩
    | false =>
      rw [z] at h
      obtain ⟨r, hr, k⟩ := oldT_iff p L h
      exact ⟨r, by simp [hr], k⟩

theorem card_finRange {n : ℕ} (P : Fin n → Prop) [DecidablePred P] : (univ.filter P).card = (List.finRange n).countP fun i => decide (P i) := by
  rw [Finset.card, filter_val, ← Multiset.countP_eq_card_filter]; rfl

variable {V : Type} {x : V → E}

/-- The number of the ray `n`. -/
def lab (e : Fin 8 → Fin 3 → V) (n : Fin 24) : V := e ⟨n.val / 3, by omega⟩ ⟨n.val % 3, by omega⟩

/-- The coordinates of the ray `n`. -/
def row (m : Fin 2) (n : Fin 24) : Tri := (coord m n 0, coord m n 1, coord m n 2)

/-- The old rays at a right angle to `v`. -/
noncomputable def at90 (x : V → E) (e : Fin 8 → Fin 3 → V) (v : V) : ℕ := (univ.filter fun n : Fin 24 => ⟪x v, x (lab e n)⟫_ℝ = 0).card

open Classical in
/-- The same for new rays, and 0 for old ones. -/
noncomputable def new90 (x : V → E) (e : Fin 8 → Fin 3 → V) (v : V) : ℕ := if ∃ n, v = lab e n then 0 else at90 x e v

section
variable {e : Fin 8 → Fin 3 → V} {m : Fin 2} {X : Fin 3 → E} {C : ℝ}

theorem Placed.axesT (h : Placed m x e X C) : AxesT X (gT m) C := by
  have A := h.axes
  have g : ∀ m, 0 < (gT m).1 ∧ 0 < (gT m).2.1 ∧ 0 < (gT m).2.2 ∧ metric m 0 = (gT m).1 ∧ metric m 1 = (gT m).2.1 ∧ metric m 2 = (gT m).2.2 := by decide
  obtain ⟨g0, g1, g2, e0, e1, e2⟩ := g m
  refine ⟨h.pos, g0, g1, g2, fun a b c a' b' c' => ?_⟩
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, A, e0, e1, e2]
  simp
  ring

theorem Placed.onLine (h : Placed m x e X C) (n : Fin 24) : OnLine X (x (lab e n)) (row m n) := by
  obtain ⟨r, r0, k⟩ := h.ray ⟨n.val / 3, by omega⟩ ⟨n.val % 3, by omega⟩
  have en : (⟨3 * (n.val / 3) + n.val % 3, by omega⟩ : Fin 24) = n := Fin.ext (by dsimp only; omega)
  refine ⟨r, r0, ?_⟩
  dsimp only at k
  rw [en, Fin.sum_univ_three] at k
  exact k

theorem rows_row (m : Fin 2) : rows m = (List.finRange 24).map (row m) := rows_eq m

variable (h : Placed m x e X C)
include h

/-- The count from the coordinates. -/
theorem Placed.count {v : V} {p : Tri} (hv : OnLine X (x v) p) (l : List (Fin 24)) : cnt (low (gT m) p) (l.map (row m)) = l.countP fun n => decide (⟪x v, x (lab e n)⟫_ℝ = 0) := by
  rw [cnt_eq, List.countP_map]
  refine List.countP_congr fun n _ => ?_
  rw [Function.comp, isZ_iff, dot3_low, decide_eq_true_eq, h.axesT.perp hv (h.onLine n)]

theorem Placed.at90_eq {v : V} {p : Tri} (hv : OnLine X (x v) p) : at90 x e v = cnt (low (gT m) p) (rows m) := by
  rw [at90, card_finRange, rows_row, h.count hv]

theorem Placed.old (hx : RealRays x) {v : V} {p : Tri} (hv : OnLine X (x v) p) (o : oldT p (rows m) = true) : ∃ n, v = lab e n := by
  obtain ⟨q, hq, z⟩ := oldT_iff _ _ o
  rw [rows_row] at hq
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hq
  obtain ⟨r, k⟩ := same_line hv (h.onLine n) (hx.1 v) z
  exact ⟨n, by_contra fun ne => hx.2 _ _ ne r k⟩

theorem Placed.new90_le (hx : RealRays x) {v : V} {p : Tri} (hv : OnLine X (x v) p) : new90 x e v ≤ newCnt (rows m) (gT m) p := by
  rw [newCnt_eq, ← h.at90_eq hv, new90]
  by_cases o : oldT p (rows m) = true
  · rw [if_pos (h.old hx hv o)]; exact Nat.zero_le _
  · rw [if_neg o]; split_ifs <;> omega

/-- **A new ray with two old rays at right angles** is a common perpendicular that passed the check. -/
theorem Placed.pole (hx : RealRays x) (li' : ∀ n k, n ≠ k → LinearIndependent ℝ ![x (lab e n), x (lab e k)]) {v : V} (h2 : 2 ≤ at90 x e v) : ∃ p, OnLine X (x v) p ∧ goodPole (rows m) (gT m) p = true := by
  rw [at90, card_finRange] at h2
  obtain ⟨l1, l2, p, q, el, hp, zp, zq, c1⟩ := first_two _ _ h2
  have zp := of_decide_eq_true zp; have zq := of_decide_eq_true zq
  have len : l1.length < 24 := by have := congrArg List.length el; rw [List.length_finRange, List.length_append, List.length_cons] at this; omega
  have st := steps m l1.length len
  have tk : (rows m).take l1.length = l1.map (row m) := by rw [rows_row, el, List.map_append, List.take_left' (by rw [List.length_map])]
  have gd : (rows m).getD l1.length (0, 0, 0) = row m q := by rw [rows_row, el, List.map_append, List.getD_append_right _ _ _ _ (by rw [List.length_map]), List.length_map, Nat.sub_self]; rfl
  rw [stepOK, tk, gd, List.all_eq_true] at st
  have ok := st _ (List.mem_map_of_mem hp)
  simp only [pairOK, force3_eq, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.ble_eq] at ok
  have pq : p ≠ q := fun k => by
    have nd := List.nodup_finRange 24
    rw [el, List.nodup_append] at nd
    exact nd.2.2 p hp q (by simp) k
  have on := h.axesT.cross (h.onLine p) (h.onLine q) (hx.1 v) (li' p q pq) zp zq ok.1
  refine ⟨_, on, ok.2.resolve_left fun k => ?_⟩
  have := h.count on l1
  change cnt (low (gT m) (cross3 (low (gT m) (row m p)) (low (gT m) (row m q)))) _ = _ at this
  rw [this] at k; omega

/-- **A ninth base**: at most five right angles between its new rays and the old ones. -/
theorem Placed.ninth (hx : RealRays x) (li' : ∀ n k, n ≠ k → LinearIndependent ℝ ![x (lab e n), x (lab e k)]) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) : ∑ v ∈ B, new90 x e v ≤ 5 := by
  classical
  by_cases big : ∃ v ∈ B, 2 ≤ new90 x e v
  · obtain ⟨v, hv, h2⟩ := big
    have nv : ¬∃ n, v = lab e n := fun k => by rw [new90, if_pos k] at h2; omega
    have ev : new90 x e v = at90 x e v := if_neg nv
    obtain ⟨p, on, good⟩ := h.pole hx li' (ev ▸ h2)
    have good := (goodPole_spec good).resolve_left fun o => nv (h.old hx on o)
    rw [← h.at90_eq on, ← ev] at good
    by_cases more : ∃ w ∈ B, w ≠ v ∧ 1 ≤ new90 x e w
    · obtain ⟨w, hw, wv, h1⟩ := more
      have nw : ¬∃ n, w = lab e n := fun k => by rw [new90, if_pos k] at h1; omega
      rw [new90, if_neg nw, at90, Nat.succ_le_iff, card_pos] at h1
      obtain ⟨n, hn⟩ := h1
      have hn := (mem_filter.1 hn).2
      obtain ⟨b, hb, b0, b1⟩ := TurnsHarmonic.list_other hB hv hw wv
      have o1 := hb.orth 1 0 (by decide); have o2 := hb.orth 2 0 (by decide); have o3 := hb.orth 2 1 (by decide)
      rw [b0, b1] at o1; rw [b0] at o2; rw [b1] at o3
      obtain ⟨z1, z2, le⟩ := good.2 (row m n) (by rw [rows_row]; exact List.mem_map_of_mem (List.mem_finRange n))
      have on1 := h.axesT.cross on (h.onLine n) (hx.1 w) (ThirtyContacts.indep hx.1 hx.2 fun k => nv ⟨n, k⟩) o1 hn z1
      have on2 := h.axesT.cross on on1 (hx.1 (b 2)) (ThirtyContacts.indep hx.1 hx.2 wv.symm) o2 o3 z2
      have : ∑ v ∈ B, new90 x e v = new90 x e v + new90 x e w + new90 x e (b 2) := by
        have : B = univ.map ⟨b, hb.inj⟩ := by ext v; rw [hb.mem]; simp
        rw [this, sum_map, Fin.sum_univ_three]
        change new90 x e (b 0) + new90 x e (b 1) + _ = _
        rw [b0, b1]; rfl
      rw [this]
      have := h.new90_le hx on1; have := h.new90_le hx on2
      omega
    · push Not at more
      rw [← add_sum_erase _ _ hv, sum_eq_zero fun w hw => Nat.lt_one_iff.1 (more w (mem_of_mem_erase hw) (ne_of_mem_erase hw))]
      omega
  · push Not at big
    have := sum_le_card_nsmul B (new90 x e) 1 fun v hv => Nat.lt_succ_iff.1 (big v hv)
    rw [hB.card_eq] at this; exact this.trans (by norm_num)

end

/-- **056bp29, section 5**, for either pattern. -/
theorem ninth (hx : RealRays x) {e : Fin 8 → Fin 3 → V} {m : Fin 2} (ex : Exactly x e (pattern m)) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) : ∑ v ∈ B, new90 x e v ≤ 5 := by
  classical
  obtain ⟨X, C, h⟩ := placed hx ex
  exact h.ninth hx (fun n k => ray_li hx ex n k) hB

theorem atMostFive : AtMostFive := fun V x e m hx ex B hB => by
  classical
  refine le_trans ?_ (ninth hx ex hB)
  rw [card_filter, sum_product]
  refine sum_le_sum fun v _ => ?_
  rw [new90]
  split_ifs with o
  · obtain ⟨n, rfl⟩ := o
    refine (sum_eq_zero fun k _ => if_neg fun q => q.1 _ _ rfl).le
  · rw [at90, ← card_filter]
    refine card_le_card_of_injOn (fun k => ⟨3 * k.1.val + k.2.val, by omega⟩) (fun k hk => ?_) fun k _ k' _ q => ?_
    · have hk := (mem_filter.1 (mem_coe.1 hk)).2.2
      refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
      have h1 : (⟨(3 * k.1.val + k.2.val) / 3, by omega⟩ : Fin 8) = k.1 := Fin.ext (show (3 * k.1.val + k.2.val) / 3 = k.1.val by omega)
      have h2 : (⟨(3 * k.1.val + k.2.val) % 3, by omega⟩ : Fin 3) = k.2 := Fin.ext (show (3 * k.1.val + k.2.val) % 3 = k.2.val by omega)
      unfold lab; dsimp only; rw [h1, h2]; exact hk
    · have q := congrArg Fin.val q
      dsimp only at q
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end StrongLinks
