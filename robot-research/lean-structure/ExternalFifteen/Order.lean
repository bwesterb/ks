import ExternalFifteen.Signs
import ExternalSeven.Tight

/-!
# The order of the crossings (101zj §3)
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched ExternalSeven
open Classical Finset
namespace ExternalFifteen

variable {V : Type} [Fintype V] {x : V → E} {p a b : E}

/-! ### Labels of the groups -/

/-- The group of a ray, by its horizontal rays; a ray without them is a group by itself. -/
noncomputable def lab (x : V → E) (p : E) (u : V) : Finset V :=
  if Horizontal x p u then {u, mate x p u} else
    if c : ∃ h, Horizontal x p h ∧ Orth x h u then {c.choose, mate x p c.choose} else {u}

theorem lab_hor {h : V} (hh : Horizontal x p h) : lab x p h = {h, mate x p h} := by unfold lab; rw [ite_eq_left hh]

theorem lab_act (S : Six x p) {h u : V} (hu : Active x p u) (hh : Horizontal x p h) (o : Orth x h u) : lab x p u = {h, mate x p h} := by
  have c : ∃ h, Horizontal x p h ∧ Orth x h u := ⟨h, hh, o⟩
  unfold lab; rw [ite_eq_right (show ¬Horizontal x p u from fun h => hu.1 h), dite_eq_left c,
    foot_unique S.ks.isRays S.pole hu c.choose_spec.1 hh c.choose_spec.2 o]

theorem lab_alone {u : V} (hu : Active x p u) (c : ¬∃ h, Horizontal x p h ∧ Orth x h u) : lab x p u = {u} := by
  unfold lab; rw [ite_eq_right (show ¬Horizontal x p u from fun h => hu.1 h), dite_eq_right c]

theorem mate_of_orth (S : Six x p) {h k : V} (hh : Horizontal x p h) (hk : Horizontal x p k) (o : Orth x h k) : mate x p h = k := by
  have c : ∃ k, Horizontal x p k ∧ Orth x h k := ⟨k, hk, o⟩
  rw [mate_eq c]
  exact mate_unique S.ks.isRays S.pole hh c.choose_spec.1 hk c.choose_spec.2 o

theorem lab_eq_hor (S : Six x p) {h u : V} (hh : Horizontal x p h) (o : Orth x h u) : lab x p h = lab x p u := by
  rcases S.act_or u with hu | hu
  · rw [lab_hor hh, lab_hor hu, mate_of_orth S hh hu o, mate_of_orth S hu hh (osymm o), pair_comm]
  · rw [lab_hor hh, lab_act S hu hh o]

theorem mates_of_lab {h k : V} (hh : Horizontal x p h) (hk : Horizontal x p k) (e : ({h, mate x p h} : Finset V) = {k, mate x p k}) :
    Mates x p h k := by
  have : k ∈ ({h, mate x p h} : Finset V) := e ▸ mem_insert_self _ _
  rw [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl
  · exact Mates.refl hh
  · exact mate_mates hh

theorem lab_hh {h k : V} (hh : Horizontal x p h) (hk : Horizontal x p k) (e : lab x p h = lab x p k) : Mates x p h k := by
  rw [lab_hor hh, lab_hor hk] at e; exact mates_of_lab hh hk e

theorem lab_ha (S : Six x p) {h u : V} (hh : Horizontal x p h) (hu : Active x p u) (e : lab x p h = lab x p u) :
    ∃ k, Mates x p h k ∧ Orth x k u := by
  by_cases c : ∃ h, Horizontal x p h ∧ Orth x h u
  · obtain ⟨k, hk, o⟩ := c
    rw [lab_hor hh, lab_act S hu hk o] at e
    exact ⟨k, mates_of_lab hh hk e, o⟩
  · rw [lab_hor hh, lab_alone hu c] at e
    have : h ∈ ({u} : Finset V) := e ▸ mem_insert_self _ _
    rw [mem_singleton] at this; rw [this] at hh; exact absurd hh hu.1

theorem lab_aa (S : Six x p) {u w : V} (hu : Active x p u) (hw : Active x p w) (e : lab x p u = lab x p w) : SameGroup x p u w := by
  by_cases c : ∃ h, Horizontal x p h ∧ Orth x h u
  · obtain ⟨h, hh, o⟩ := c
    rw [← lab_eq_hor S hh o] at e
    obtain ⟨k, m, o'⟩ := lab_ha S hh hw e
    exact ⟨hu, hw, Or.inr ⟨h, k, m, o, o'⟩⟩
  · by_cases c' : ∃ h, Horizontal x p h ∧ Orth x h w
    · obtain ⟨h, hh, o⟩ := c'
      rw [← lab_eq_hor S hh o] at e
      obtain ⟨k, m, o'⟩ := lab_ha S hh hu e.symm
      exact absurd ⟨k, m.2.1, o'⟩ c
    · rw [lab_alone hu c, lab_alone hw c', singleton_inj] at e
      exact ⟨hu, hw, Or.inl e⟩

theorem lab_group (S : Six x p) {u w : V} (g : SameGroup x p u w) : lab x p u = lab x p w := by
  obtain ⟨-, -, rfl | ⟨h, k, m, o, o'⟩⟩ := g
  · rfl
  · rw [← lab_eq_hor S m.1 o, ← lab_eq_hor S m.2.1 o']
    rcases m.2.2 with rfl | o2
    · rfl
    · exact lab_eq_hor S m.1 o2

/-! ### Ranks -/

/-- Ranks of a key: how many rays have a smaller one. -/
noncomputable def rank {K : Type} [LinearOrder K] (f : V → K) (u : V) : ℕ := (univ.filter fun w => f w < f u).card

theorem rank_lt {K : Type} [LinearOrder K] {f : V → K} {u w : V} (h : f u < f w) : rank f u < rank f w := by
  refine card_lt_card ⟨fun z hz => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2.trans h⟩, fun c => ?_⟩
  exact lt_irrefl _ (mem_filter.1 (c (mem_filter.2 ⟨mem_univ u, h⟩))).2

theorem rank_eq {K : Type} [LinearOrder K] {f : V → K} {u w : V} (h : f u = f w) : rank f u = rank f w := by
  unfold rank; rw [h]

theorem eq_of_rank {K : Type} [LinearOrder K] {f : V → K} {u w : V} (h : rank f u = rank f w) : f u = f w := by
  rcases lt_trichotomy (f u) (f w) with c | c | c
  · have := rank_lt c; omega
  · exact c
  · have := rank_lt c; omega

theorem angle_lab (S : Six x p) (X : Axes p a b) {u w : V} (e : lab x p u = lab x p w) :
    angle p a b (x u) = angle p a b (x w) := by
  have hx := S.ks.isRays
  have hm : ∀ {h k}, Mates x p h k → angle p a b (x h) = angle p a b (x k) := fun {h k} m => by
    rcases m.2.2 with rfl | o
    · rfl
    · exact (geo_right hx S.pole X m.1 (Or.inl m.2.1) o).2
  have ha : ∀ {h u}, Horizontal x p h → Active x p u → lab x p h = lab x p u → angle p a b (x h) = angle p a b (x u) := by
    intro h u hh hu e
    obtain ⟨k, m, o⟩ := lab_ha S hh hu e
    exact (hm m).trans (geo_right hx S.pole X m.2.1 (Or.inr hu) o).2
  rcases S.act_or u with hu | hu <;> rcases S.act_or w with hw | hw
  · exact hm (lab_hh hu hw e)
  · exact ha hu hw e
  · exact (ha hw hu e.symm).symm
  · exact angle_group hx S.pole X (lab_aa S hu hw e)

/-- **The order of crossing**: by the angle, then any order of the groups in which that of `u₀` is the first. -/
theorem exists_rank (S : Six x p) (X : Axes p a b) (u₀ : V) (h0 : ∀ u, angle p a b (x u₀) ≤ angle p a b (x u)) : ∃ r : V → ℕ,
    (∀ u w, angle p a b (x u) < angle p a b (x w) → r u < r w) ∧ (∀ u w, r u = r w ↔ lab x p u = lab x p w) ∧ r u₀ = 0 := by
  let i : V → ℕ := fun u => if lab x p u = lab x p u₀ then 0 else 1 + (Fintype.equivFin (Finset V) (lab x p u)).val
  let f : V → ℝ ×ₗ ℕ := fun u => toLex (angle p a b (x u), i u)
  have ii : ∀ u w, i u = i w → lab x p u = lab x p w := by
    intro u w e
    simp only [i] at e
    split_ifs at e with c c' c'
    · exact c.trans c'.symm
    · omega
    · omega
    · exact (Fintype.equivFin (Finset V)).injective (Fin.ext (by omega))
  refine ⟨rank f, fun u w h => rank_lt (Prod.Lex.toLex_lt_toLex.2 (Or.inl h)), fun u w => ⟨fun h => ?_, fun h => rank_eq ?_⟩, ?_⟩
  · exact ii u w (congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) (eq_of_rank h))
  · simp only [f, i]; rw [angle_lab S X h, h]
  · unfold rank
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w _ h
    rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨-, h⟩
    · exact absurd h (not_lt.2 (h0 w))
    · simp only [i, ite_true] at h; exact absurd h (Nat.not_lt_zero _)

/-! ### Axes with a given ray first -/

theorem axes_first (S : Six x p) {u : V} (hu : Active x p u) : ∃ a b, Axes p a b ∧ quadrant p a b (x u) = 1 ∧ angle p a b (x u) = 0 := by
  obtain ⟨a', b', A⟩ := exists_axes S.pole
  let y : E := ⟪up x p u, a'⟫_ℝ • a' + ⟪up x p u, b'⟫_ℝ • b'
  have aa : ⟪a', a'⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.norm_a, one_pow]
  have bb : ⟪b', b'⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, A.norm_b, one_pow]
  have ba : ⟪b', a'⟫_ℝ = 0 := by rw [real_inner_comm]; exact A.ab
  have n := plane_ne S.ks.isRays S.pole S.absent A u
  have ya : ⟪y, a'⟫_ℝ = ⟪up x p u, a'⟫_ℝ := by
    simp only [y, inner_add_left, real_inner_smul_left, aa, ba]; ring
  have yb : ⟪y, b'⟫_ℝ = ⟪up x p u, b'⟫_ℝ := by
    simp only [y, inner_add_left, real_inner_smul_left, bb, A.ab]; ring
  have yp : ⟪p, y⟫_ℝ = 0 := by simp only [y, inner_add_right, real_inner_smul_right, A.pa, A.pb]; ring
  have y0 : y ≠ 0 := fun h => n ⟨by rw [← ya, h, inner_zero_left], by rw [← yb, h, inner_zero_left]⟩
  obtain ⟨c, C⟩ := axes_on S.pole y0 yp
  have C' : Axes p c (‖y‖⁻¹ • y) := ⟨C.norm_b, C.norm_a, by rw [real_inner_comm]; exact C.ab, C.pb, C.pa⟩
  have uy : 0 < ⟪up x p u, y⟫_ℝ := by
    have : ⟪up x p u, y⟫_ℝ = ⟪up x p u, a'⟫_ℝ ^ 2 + ⟪up x p u, b'⟫_ℝ ^ 2 := by
      simp only [y, inner_add_right, real_inner_smul_right]; ring
    rw [this]
    by_contra h
    exact n ⟨by nlinarith [sq_nonneg ⟪up x p u, a'⟫_ℝ, sq_nonneg ⟪up x p u, b'⟫_ℝ],
      by nlinarith [sq_nonneg ⟪up x p u, a'⟫_ℝ, sq_nonneg ⟪up x p u, b'⟫_ℝ]⟩
  have uc : ⟪up x p u, c⟫_ℝ = 0 := by
    have h1 : ⟪y, c⟫_ℝ = 0 := by
      have := C.ab
      rw [real_inner_smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 y0))
    have h2 := A.inner S.pole y c
    have h3 := A.inner S.pole (up x p u) c
    rw [h1, ya, yb, yp] at h2
    rw [h3, C.pb]; linarith
  have ub : 0 < ⟪up x p u, ‖y‖⁻¹ • y⟫_ℝ := by
    rw [real_inner_smul_right]; exact mul_pos (inv_pos.2 (norm_pos_iff.2 y0)) uy
  refine ⟨c, _, C', ?_, ?_⟩
  · unfold quadrant; rw [← up_a, ← up_a, uc]; unfold quad
    rw [ite_eq_right (by simp), ite_eq_left ⟨le_rfl, ub⟩]
  · unfold angle; rw [← up_a, ← up_a, uc]; unfold residue
    split_ifs <;> simp

theorem angle_nonneg (S : Six x p) (X : Axes p a b) (u : V) : 0 ≤ angle p a b (x u) := by
  obtain ⟨P, R, h1, h2, h3, -⟩ := quad_form (X.plane' S.pole (S.absent u))
  unfold angle; rw [h3]; positivity

/-! ### The crossings -/

section sweep
variable {r : V → ℕ}

theorem state_moved (s : ℕ) : state (fun u => quadrant p a b (x u)) r s = moved x p a b {v | r v < s} := by
  ext v; simp [state, moved]

theorem state_ok (S : Six x p) (X : Axes p a b) (h1 : ∀ u w, angle p a b (x u) < angle p a b (x w) → r u < r w)
    (h2 : ∀ u w, r u = r w ↔ lab x p u = lab x p w) (s : ℕ) :
    Fits x p (state (fun u => quadrant p a b (x u)) r s) ∧ Proper x p (state (fun u => quadrant p a b (x u)) r s) := by
  rw [state_moved]
  refine ⟨moved_fits S.ks.isRays S.pole X fun h u hh _ o => ?_, moved_proper S.pole X fun u w _ _ hw h => ?_⟩
  · simp only [Set.mem_ofPred_eq]; rw [(h2 h u).2 (lab_eq_hor S hh o)]
  · simp only [Set.mem_ofPred_eq] at hw ⊢; exact (h1 u w h).trans hw

/-- **The scheduling rule**: the ray that crosses is in the quadrant after the one that its base misses. -/
theorem crossing (S : Six x p) (X : Axes p a b) (h1 : ∀ u w, angle p a b (x u) < angle p a b (x w) → r u < r w)
    (h2 : ∀ u w, r u = r w ↔ lab x p u = lab x p w) {t : Finset V} (ht : t ∈ untouched x (allBases x) p) {u : V} (hu : u ∈ t) :
    let q := fun u => quadrant p a b (x u)
    state q r (r u) u = q u ∧ (∀ v ∈ t, state q r (r u) v ≠ q u - 1) ∧ ∀ v ∈ t, state q r (r u + 1) v ≠ q u := by
  intro q
  have hx := S.ks.isRays
  have act : ∀ v ∈ t, Active x p v := fun v hv => active_of_untouched hx (bas x) ht hv
  have or : ∀ v ∈ t, v ≠ u → Orth x v u := fun v hv n => base_orth (bas x t (mem_untouched.1 ht).1) hv hu n
  have e0 : state q r (r u) u = q u := by simp [state]
  have e1 : state q r (r u + 1) u = q u - 1 := by simp [state]
  have same : ∀ v ∈ t, v ≠ u → state q r (r u + 1) v = state q r (r u) v := by
    intro v hv n
    have : r v ≠ r u := fun e => n (one_per_base hx (bas x) S.pole ht hv hu (lab_aa S (act v hv) (act u hu) ((h2 v u).1 e)))
    have : r v < r u + 1 ↔ r v < r u := by omega
    simp only [state, this]
  have P0 := (state_ok S X h1 h2 (r u)).2
  have P1 := (state_ok S X h1 h2 (r u + 1)).2
  have ne1 : ∀ z : ZMod 4, z ≠ z - 1 := by decide
  refine ⟨e0, fun v hv => ?_, fun v hv => ?_⟩
  · by_cases n : v = u
    · rw [n, e0]; exact ne1 _
    · rw [← same v hv n, ← e1]; exact P1 v u (act v hv) (act u hu) (or v hv n)
  · by_cases n : v = u
    · rw [n, e1]; exact (ne1 _).symm
    · rw [same v hv n]; intro h; exact P0 v u (act v hv) (act u hu) (or v hv n) (h.trans e0.symm)

end sweep

/-! ### Signs -/

theorem planar_dot (S : Six x p) (X : Axes p a b) (u w : V) : ⟪up x p u, up x p w⟫_ℝ =
    ⟪up x p u, a⟫_ℝ * ⟪up x p w, a⟫_ℝ + ⟪up x p u, b⟫_ℝ * ⟪up x p w, b⟫_ℝ + (‖p‖⁻¹) ^ 2 * (⟪p, up x p u⟫_ℝ * ⟪p, up x p w⟫_ℝ) :=
  X.inner S.pole _ _

theorem reading (S : Six x p) (X : Axes p a b) {r : V → ℕ} (h1 : ∀ u w, angle p a b (x u) < angle p a b (x w) → r u < r w) (u w : V) :
    let q := fun u => quadrant p a b (x u)
    (⟪up x p u, a⟫_ℝ * ⟪up x p w, b⟫_ℝ - ⟪up x p u, b⟫_ℝ * ⟪up x p w, a⟫_ℝ ≠ 0 →
      SignType.sign (⟪up x p u, a⟫_ℝ * ⟪up x p w, b⟫_ℝ - ⟪up x p u, b⟫_ℝ * ⟪up x p w, a⟫_ℝ) = area q r u w) ∧
    (⟪up x p u, a⟫_ℝ * ⟪up x p w, a⟫_ℝ + ⟪up x p u, b⟫_ℝ * ⟪up x p w, b⟫_ℝ ≠ 0 →
      SignType.sign (⟪up x p u, a⟫_ℝ * ⟪up x p w, a⟫_ℝ + ⟪up x p u, b⟫_ℝ * ⟪up x p w, b⟫_ℝ) = dot q r u w) ∧
    (dot q r u w ≠ -1 → 0 ≤ ⟪up x p u, a⟫_ℝ * ⟪up x p w, a⟫_ℝ + ⟪up x p u, b⟫_ℝ * ⟪up x p w, b⟫_ℝ) := by
  intro q
  have hx := S.ks.isRays
  refine read (plane_ne hx S.pole S.absent X u) (plane_ne hx S.pole S.absent X w) ?_ ?_ ?_ ?_
  · simp only [q, quadrant, up_a]
  · simp only [q, quadrant, up_a]
  · simp only [up_a]; exact h1 u w
  · simp only [up_a]; exact h1 w u

end ExternalFifteen
