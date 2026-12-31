import TwoThreefold.Statement
import SevenApart30.Main

/-!
# The places and the signed log ratios of the rays of a system (math-model 056n, sections 2 and 4; 047d)

`placed_of`: for any system of rays, any orthonormal frame `e` and rays `p i` on its axes, the places and the numbers
`log |u (i+1) / u (i+2)|` satisfy `Placed`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos
open SevenApart30

namespace TwoThreefold

open Place

/-! ### Vectors -/

/-- The place of a vector. -/
noncomputable def placeVec (u : Vec) : Place :=
  if h : ∃ i, Ax i u then axis h.choose
  else if h : ∃ i, Pl i u then plane h.choose (decide (u (h.choose + 1) * u (h.choose + 2) < 0))
  else if h : ∃ q, InOct q u then inner h.choose else inner 0

/-- `log |u (i+1) / u (i+2)|`. -/
noncomputable def logVec (i : Fin 3) (u : Vec) : ℝ := Real.log |u (i + 1)| - Real.log |u (i + 2)|

lemma ax_unique {i j : Fin 3} {u : Vec} (h : Ax i u) (h' : Ax j u) : i = j := by
  by_contra hij; exact h.1 (h'.2 i hij)

lemma ax_not_pl {i j : Fin 3} {u : Vec} (h : Ax i u) (h' : Pl j u) : False := by
  obtain ⟨k, h1, h2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
  exact h'.2 k h2 (h.2 k h1)

lemma ax_not_oct {i : Fin 3} {q : Fin 4} {u : Vec} (h : Ax i u) (h' : InOct q u) : False := by
  obtain ⟨j, hj⟩ := exists_ne i; exact h'.ne j (h.2 j hj)

lemma pl_not_oct {i : Fin 3} {q : Fin 4} {u : Vec} (h : Pl i u) (h' : InOct q u) : False := h'.ne i h.1

lemma place_cases {u : Vec} (h0 : u ≠ 0) : (∃ i, Ax i u) ∨ (∃ i, Pl i u) ∨ ∃ q, InOct q u := by
  rcases classify h0 with h | h | h
  exacts [Or.inr (Or.inr (exists_oct h)), Or.inr (Or.inl h), Or.inl h]

lemma place_of_ax {i : Fin 3} {u : Vec} (h : Ax i u) : placeVec u = axis i := by
  have h' : ∃ i, Ax i u := ⟨i, h⟩
  rw [placeVec, dif_pos h', ax_unique h'.choose_spec h]

lemma place_of_pl {i : Fin 3} {u : Vec} (h : Pl i u) : placeVec u = plane i (decide (u (i + 1) * u (i + 2) < 0)) := by
  have h1 : ¬∃ i, Ax i u := fun ⟨j, hj⟩ => ax_not_pl hj h
  have h' : ∃ i, Pl i u := ⟨i, h⟩
  rw [placeVec, dif_neg h1, dif_pos h', Pl.unique h'.choose_spec h]

lemma place_of_oct {q : Fin 4} {u : Vec} (h : InOct q u) : placeVec u = inner q := by
  have h1 : ¬∃ i, Ax i u := fun ⟨j, hj⟩ => ax_not_oct hj h
  have h2 : ¬∃ i, Pl i u := fun ⟨j, hj⟩ => pl_not_oct hj h
  have h' : ∃ i, InOct i u := ⟨q, h⟩
  rw [placeVec, dif_neg h1, dif_neg h2, dif_pos h', h'.choose_spec.unique h]

lemma place_axis {i : Fin 3} {u : Vec} (h0 : u ≠ 0) : placeVec u = axis i ↔ Ax i u := by
  refine ⟨fun h => ?_, place_of_ax⟩
  rcases place_cases h0 with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [place_of_ax hj] at h; cases h; exact hj
  · rw [place_of_pl hj] at h; cases h
  · rw [place_of_oct hj] at h; cases h

lemma place_plane {i : Fin 3} {s : Bool} {u : Vec} (h0 : u ≠ 0) :
    placeVec u = plane i s ↔ Pl i u ∧ decide (u (i + 1) * u (i + 2) < 0) = s := by
  constructor
  · intro h
    rcases place_cases h0 with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [place_of_ax hj] at h; cases h
    · rw [place_of_pl hj] at h; cases h; exact ⟨hj, rfl⟩
    · rw [place_of_oct hj] at h; cases h
  · rintro ⟨h, rfl⟩; exact place_of_pl h

lemma place_inner {q : Fin 4} {u : Vec} (h0 : u ≠ 0) : placeVec u = inner q ↔ InOct q u := by
  refine ⟨fun h => ?_, place_of_oct⟩
  rcases place_cases h0 with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [place_of_ax hj] at h; cases h
  · rw [place_of_pl hj] at h; cases h
  · rw [place_of_oct hj] at h; cases h; exact hj

lemma cyc (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 ∧ i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i ∧ i + 2 + 1 = i ∧ i + 2 + 2 = i + 1 := by
  revert i; decide

lemma dot_cyc (i : Fin 3) (u v : Vec) : dot u v = u i * v i + u (i + 1) * v (i + 1) + u (i + 2) * v (i + 2) := by
  fin_cases i
  · rfl
  · change u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = u 1 * v 1 + u 2 * v 2 + u 0 * v 0; ring
  · change u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = u 2 * v 2 + u 0 * v 0 + u 1 * v 1; ring

lemma sum_log (u : Vec) : logVec 0 u + logVec 1 u + logVec 2 u = 0 := by
  simp only [logVec]
  change Real.log |u 1| - Real.log |u 2| + (Real.log |u 2| - Real.log |u 0|) + (Real.log |u 0| - Real.log |u 1|) = 0
  ring

/-- The octant sign at `i` is the sign of the product of the two other coordinates. -/
lemma pos_iff {q : Fin 4} {i : Fin 3} {u : Vec} (h : InOct q u) : pos q i = true ↔ 0 < u (i + 1) * u (i + 2) := by
  obtain ⟨h1, h2, h3, -⟩ := cyc i
  have := oct_sign h h1 h2 h3
  cases hp : pos q i
  · have := this.2 hp; constructor <;> intro h <;> [cases h; linarith]
  · exact ⟨fun _ => this.1 hp, fun _ => rfl⟩

/-- **The absolute values of an interior pair** at right angles: with `i` the coordinate at which the octants have equal signs,
`|uᵢvᵢ| = |uⱼvⱼ| + |uₖvₖ|`. -/
lemma abs_split {q q' : Fin 4} {i : Fin 3} {u v : Vec} (hu : InOct q u) (hv : InOct q' v) (h : dot u v = 0) (hq : pos q i = pos q' i) :
    |u i * v i| = |u (i + 1) * v (i + 1)| + |u (i + 2) * v (i + 2)| := by
  rw [dot_cyc i] at h
  have a := pos_iff (i := i) hu
  have b := pos_iff (i := i) hv
  have ne : u (i + 1) * u (i + 2) ≠ 0 := mul_ne_zero (hu.ne _) (hu.ne _)
  have ne' : v (i + 1) * v (i + 2) ≠ 0 := mul_ne_zero (hv.ne _) (hv.ne _)
  have s : 0 < (u (i + 1) * v (i + 1)) * (u (i + 2) * v (i + 2)) := by
    have e : (u (i + 1) * v (i + 1)) * (u (i + 2) * v (i + 2)) = (u (i + 1) * u (i + 2)) * (v (i + 1) * v (i + 2)) := by ring
    rw [e]
    by_cases hp : pos q i = true
    · exact mul_pos (a.1 hp) (b.1 (hq ▸ hp))
    · refine mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.1 fun h => hp (a.2 h)) ne) (lt_of_le_of_ne (not_lt.1 fun h => hp (hq ▸ b.2 h)) ne')
  have e : u i * v i = -(u (i + 1) * v (i + 1) + u (i + 2) * v (i + 2)) := by linarith
  rw [e, abs_neg]
  rcases mul_pos_iff.1 s with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_pos h1, abs_of_pos h2, abs_of_pos (add_pos h1 h2)]
  · rw [abs_of_neg h1, abs_of_neg h2, abs_of_neg (add_neg h1 h2)]; ring

lemma log_pair {i : Fin 3} {u v : Vec} (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    logVec i u + logVec i v = Real.log |u (i + 1) * v (i + 1)| - Real.log |u (i + 2) * v (i + 2)| := by
  simp only [logVec, abs_mul]
  rw [Real.log_mul (abs_ne_zero.2 (hu _)) (abs_ne_zero.2 (hv _)), Real.log_mul (abs_ne_zero.2 (hu _)) (abs_ne_zero.2 (hv _))]
  ring

/-- The three sums of an interior pair, by two positive numbers `A`, `B`. -/
lemma pair_numbers {q q' : Fin 4} {i : Fin 3} {u v : Vec} (hu : InOct q u) (hv : InOct q' v) (h : dot u v = 0) (hq : pos q i = pos q' i) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ logVec i u + logVec i v = Real.log A - Real.log B ∧
      logVec (i + 1) u + logVec (i + 1) v = Real.log B - Real.log (A + B) ∧
      logVec (i + 2) u + logVec (i + 2) v = Real.log (A + B) - Real.log A := by
  obtain ⟨-, -, -, e1, e2, e3, e4⟩ := cyc i
  refine ⟨|u (i + 1) * v (i + 1)|, |u (i + 2) * v (i + 2)|, abs_pos.2 (mul_ne_zero (hu.ne _) (hv.ne _)),
    abs_pos.2 (mul_ne_zero (hu.ne _) (hv.ne _)), log_pair hu.ne hv.ne, ?_, ?_⟩
  · rw [log_pair hu.ne hv.ne, e1, e2, abs_split hu hv h hq]
  · rw [log_pair hu.ne hv.ne, e3, e4, abs_split hu hv h hq]

/-- **The lemma of 047d**: the differences are ordered as `A / B`. -/
lemma compare {A B A' B' : ℝ} (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A') (hB' : 0 < B') :
    (Real.log A - Real.log B < Real.log A' - Real.log B' ↔ Real.log B' - Real.log (A' + B') < Real.log B - Real.log (A + B)) ∧
    (Real.log A - Real.log B < Real.log A' - Real.log B' ↔ Real.log (A' + B') - Real.log A' < Real.log (A + B) - Real.log A) := by
  have key : ∀ {a b c d : ℝ}, 0 < a → 0 < b → 0 < c → 0 < d → (Real.log a - Real.log b < Real.log c - Real.log d ↔ a * d < c * b) := by
    intro a b c d ha hb hc hd
    rw [← Real.log_lt_log_iff (mul_pos ha hd) (mul_pos hc hb), Real.log_mul ha.ne' hd.ne', Real.log_mul hc.ne' hb.ne']
    constructor <;> intro h <;> linarith
  rw [key hA hB hA' hB', key hB' (by positivity) hB (by positivity), key (by positivity) hA' (by positivity) hA]
  constructor <;> constructor <;> intro h <;> nlinarith

/-- A plane ray and an interior ray at right angles: the products of the two coordinates have opposite signs. -/
lemma plane_inner {i : Fin 3} {q : Fin 4} {h u : Vec} (hh : Pl i h) (hu : InOct q u) (o : dot h u = 0) :
    pos q i = decide (h (i + 1) * h (i + 2) < 0) := by
  rw [dot_cyc i, hh.1, zero_mul, zero_add] at o
  obtain ⟨h1, h2, -⟩ := cyc i
  have a := pos_iff (i := i) hu
  have hj := hh.2 _ h1; have hk := hh.2 _ h2
  have uj := hu.ne (i + 1); have uk := hu.ne (i + 2)
  have key : (h (i + 1) * h (i + 2)) * (u (i + 1) * u (i + 2)) < 0 := by
    have e : (h (i + 1) * h (i + 2)) * (u (i + 1) * u (i + 2)) = -((h (i + 1) * u (i + 1)) * (h (i + 1) * u (i + 1))) := by
      linear_combination (h (i + 1) * u (i + 1)) * o
    rw [e]; exact neg_neg_of_pos (mul_self_pos.2 (mul_ne_zero hj uj))
  rw [Bool.eq_iff_iff, a, decide_eq_true_iff]
  rcases mul_neg_iff.1 key with ⟨x, y⟩ | ⟨x, y⟩ <;> constructor <;> intro h <;> linarith

/-- The log ratio of an interior neighbour of a plane ray. -/
lemma log_normal {i : Fin 3} {q : Fin 4} {h u : Vec} (hh : Pl i h) (hu : InOct q u) (o : dot h u = 0) : logVec i u = -logVec i h := by
  rw [dot_cyc i, hh.1, zero_mul, zero_add] at o
  obtain ⟨h1, h2, -⟩ := cyc i
  have e : |h (i + 1) * u (i + 1)| = |h (i + 2) * u (i + 2)| := by rw [← abs_neg (h (i + 2) * u (i + 2))]; congr 1; linarith
  rw [abs_mul, abs_mul] at e
  have := congrArg Real.log e
  rw [Real.log_mul (abs_ne_zero.2 (hh.2 _ h1)) (abs_ne_zero.2 (hu.ne _)), Real.log_mul (abs_ne_zero.2 (hh.2 _ h2)) (abs_ne_zero.2 (hu.ne _))] at this
  simp only [logVec]; linarith

/-- The log ratios of a perpendicular pair of a plane. -/
lemma log_planes {i : Fin 3} {h h' : Vec} (hh : Pl i h) (hh' : Pl i h') (o : dot h h' = 0) : logVec i h = -logVec i h' := by
  rw [dot_cyc i, hh.1, zero_mul, zero_add] at o
  obtain ⟨h1, h2, -⟩ := cyc i
  have e : |h (i + 1) * h' (i + 1)| = |h (i + 2) * h' (i + 2)| := by rw [← abs_neg (h (i + 2) * h' (i + 2))]; congr 1; linarith
  rw [abs_mul, abs_mul] at e
  have := congrArg Real.log e
  rw [Real.log_mul (abs_ne_zero.2 (hh.2 _ h1)) (abs_ne_zero.2 (hh'.2 _ h1)), Real.log_mul (abs_ne_zero.2 (hh.2 _ h2)) (abs_ne_zero.2 (hh'.2 _ h2))] at this
  simp only [logVec]; linarith

lemma plane_signs {i : Fin 3} {h h' : Vec} (hh : Pl i h) (hh' : Pl i h') (o : dot h h' = 0) :
    decide (h (i + 1) * h (i + 2) < 0) ≠ decide (h' (i + 1) * h' (i + 2) < 0) := by
  rw [dot_cyc i, hh.1, zero_mul, zero_add] at o
  obtain ⟨h1, h2, -⟩ := cyc i
  have key : (h (i + 1) * h (i + 2)) * (h' (i + 1) * h' (i + 2)) < 0 := by
    have e : (h (i + 1) * h (i + 2)) * (h' (i + 1) * h' (i + 2)) = -((h (i + 1) * h' (i + 1)) * (h (i + 1) * h' (i + 1))) := by
      linear_combination (h (i + 1) * h' (i + 1)) * o
    rw [e]; exact neg_neg_of_pos (mul_self_pos.2 (mul_ne_zero (hh.2 _ h1) (hh'.2 _ h1)))
  intro e
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff] at e
  rcases mul_neg_iff.1 key with ⟨x, y⟩ | ⟨x, y⟩
  · have := e.2 y; linarith
  · have := e.1 x; linarith

/-! ### Systems -/

section
variable {V : Type} {x : V → E} {e : Fin 3 → E}

/-- The place of a ray for the frame `e`. -/
noncomputable def placeOf (x : V → E) (e : Fin 3 → E) (v : V) : Place := placeVec (at_ x e v)

/-- The log ratios of a ray for the frame `e`. -/
noncomputable def logOf (x : V → E) (e : Fin 3 → E) (i : Fin 3) (v : V) : ℝ := logVec i (at_ x e v)

/-- **All conditions of `Placed` hold for every system and every frame of rays of the system.** -/
theorem placed_of (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) {p : Fin 3 → V} (hp : ∀ i, OnLine x (e i) (p i)) :
    Placed (orthGraph x) (placeOf x e) p (logOf x e) := by
  have n0 : ∀ v, at_ x e v ≠ 0 := fun v => coords_ne he (hx.ne_zero v)
  have axp : ∀ i, Ax i (at_ x e (p i)) := fun i => ax_of_onLine he (hx.ne_zero _) (hp i)
  have o : ∀ {v w}, (orthGraph x).Adj v w → dot (at_ x e v) (at_ x e w) = 0 := fun h => (orth_iff he).1 h.2
  have ps : ∀ {v i s}, placeOf x e v = plane i s → Pl i (at_ x e v) ∧ decide (at_ x e v (i + 1) * at_ x e v (i + 2) < 0) = s :=
    fun h => (place_plane (n0 _)).1 h
  have is : ∀ {v q}, placeOf x e v = inner q → InOct q (at_ x e v) := fun h => (place_inner (n0 _)).1 h
  have aiff : ∀ i v, placeOf x e v = axis i ↔ v = p i := fun i v =>
    ⟨fun h => onLine_unique hx (onLine_of_ax he ((place_axis (n0 v)).1 h)) (hp i), by rintro rfl; exact place_of_ax (axp i)⟩
  refine ⟨fun a b c d ac bd h1 h2 h3 h4 => ?_, aiff, fun i v => ?_, fun v w i j s s' h h1 h2 => ?_, fun h u i s q ha h1 h2 => ?_,
    fun u v q q' h h1 h2 => ?_, fun u q _ => sum_log _, fun u v q q' i h h1 h2 hq => ?_, fun u v u' v' q q' r r' i h h1 h2 hq h' h1' h2' hq' => ?_,
    fun h u v i s q q' hh hu hv h1 h2 => ?_, fun h h' u v i s s' q q' hh hh' hu hv h1 h2 h3 => ?_⟩
  · exact BowTies.no_ring_of_four ⟨hx.ne_zero, hx.not_parallel⟩ ac bd h1.2 h2.2 h3.2 h4.2
  · constructor
    · intro h
      have z := (axp i).zero (o h)
      rcases place_cases (n0 v) with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
      · exact Or.inl ⟨j, fun e => hj.1 (e ▸ z), (aiff j v).1 (place_of_ax hj)⟩
      · obtain rfl : i = j := by by_contra hij; exact hj.2 i hij z
        exact Or.inr ⟨_, place_of_pl hj⟩
      · exact absurd z (hj.ne i)
    · rintro (⟨j, hj, rfl⟩ | ⟨s, hs⟩)
      · refine ⟨fun h => (axp i).1 ?_, (orth_iff he).2 ?_⟩
        · rw [h]; exact (axp j).2 i hj.symm
        · rw [dot_cyc i, (axp j).2 i hj.symm, (axp i).2 _ (cyc i).1, (axp i).2 _ (cyc i).2.1]; ring
      · have := (ps hs).1
        refine ⟨fun h => ax_not_pl (axp i) (h ▸ this), (orth_iff he).2 ?_⟩
        rw [dot_cyc i, this.1, (axp i).2 _ (cyc i).1, (axp i).2 _ (cyc i).2.1]; ring
  · obtain ⟨a, rfl⟩ := ps h1
    obtain ⟨b, rfl⟩ := ps h2
    have hij : i = j := by by_contra hij; exact Pl.cross hij a b (o h)
    subst hij
    exact ⟨rfl, plane_signs a b (o h)⟩
  · obtain ⟨a, rfl⟩ := ps h1
    exact plane_inner a (is h2) (o ha)
  · rintro rfl; exact (is h1).not_perp (is h2) (o h)
  · obtain ⟨A, B, hA, hB, -, e2, e3⟩ := pair_numbers (is h1) (is h2) (o h) hq
    simp only [logOf]
    rw [e2, e3]
    have := Real.log_lt_log hB (by linarith : B < A + B)
    have := Real.log_lt_log hA (by linarith : A < A + B)
    constructor <;> linarith
  · obtain ⟨A, B, hA, hB, e1, e2, e3⟩ := pair_numbers (is h1) (is h2) (o h) hq
    obtain ⟨A', B', hA', hB', e1', e2', e3'⟩ := pair_numbers (is h1') (is h2') (o h') hq'
    simp only [logOf]
    rw [e1, e2, e3, e1', e2', e3']
    exact compare hA hB hA' hB'
  · simp only [logOf]
    rw [log_normal (ps hh).1 (is hu) (o h1), log_normal (ps hh).1 (is hv) (o h2)]
  · simp only [logOf]
    rw [log_normal (ps hh).1 (is hu) (o h2), log_normal (ps hh').1 (is hv) (o h3), log_planes (ps hh).1 (ps hh').1 (o h1)]

end
end TwoThreefold
