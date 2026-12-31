import TwelveEquality.Data

/-!
# The systems of Conway-Kochen and Peres without one ray (math-model 047b, section 3)

If all interior rays of a system are rays of `ck31` (or of `peres33`) in the frame `e`, and one ray of that
list is missing, then the listed bases have a colouring: the colouring of the list without the missing ray,
extended over the plane rays outside the list.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior

namespace TwelveEquality

/-! ### Exact arithmetic in `ℤ[√2]` -/

def mulN (z w : Num) : Num := (z.1 * w.1 + 2 * (z.2 * w.2), z.1 * w.2 + z.2 * w.1)
def addN (z w : Num) : Num := (z.1 + w.1, z.2 + w.2)

/-- The inner product of two rays. -/
def dotN (z w : Ray) : Num := addN (addN (mulN z.1 w.1) (mulN z.2.1 w.2.1)) (mulN z.2.2 w.2.2)

def isZ (z : Num) : Bool := z.1 == 0 && z.2 == 0

/-- The coordinate number `i`. -/
def Ray.at (z : Ray) (i : Fin 3) : Num := match i with | 0 => z.1 | 1 => z.2.1 | 2 => z.2.2

lemma num_mul (z w : Num) : num (mulN z w) = num z * num w := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  simp only [num, mulN]; push_cast; linear_combination (-(z.2 : ℝ) * w.2) * h
lemma num_add (z w : Num) : num (addN z w) = num z + num w := by
  simp only [num, addN]; push_cast; ring

lemma num_zero {z : Num} : num z = 0 ↔ isZ z = true := by
  obtain ⟨a, b⟩ := z
  simp only [num, isZ, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    by_cases hb : b = 0
    · subst hb; simp at h; exact ⟨h, rfl⟩
    · exfalso
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      have : Real.sqrt 2 = ((-a / b : ℚ) : ℝ) := by push_cast; field_simp; linarith
      exact irrational_sqrt_two ⟨_, this.symm⟩
  · rintro ⟨rfl, rfl⟩; simp

lemma ray_at (z : Ray) (i : Fin 3) : ray z i = num (z.at i) := by fin_cases i <;> rfl

lemma dot_ray (z w : Ray) : dot (ray z) (ray w) = 0 ↔ isZ (dotN z w) = true := by
  rw [← num_zero]; simp only [dotN, num_add, num_mul, dot, ray_at, Ray.at]

lemma ray_ne {z : Ray} {i : Fin 3} : ray z i ≠ 0 ↔ isZ (z.at i) = false := by
  rw [Ne, ray_at, num_zero, Bool.not_eq_true]

/-! ### The conditions -/

/-- What is used of the list `L` of rays, the missing ray `c` and the rays `S` with value 1. -/
structure Good (L : List Ray) (c : Ray) (S : List Ray) : Prop where
  axes : ∀ i, ∃ r ∈ L, Ax i (ray r)
  /-- the list is closed: with `r` also the ray of the plane `i` at a right angle to `r` -/
  closed : ∀ r ∈ L, ∀ i, (∀ j, j ≠ i → ray r j ≠ 0) → ∃ w ∈ L, Pl i (ray w) ∧ dot (ray w) (ray r) = 0
  indep : ∀ r ∈ S, ∀ w ∈ S, dot (ray r) (ray w) ≠ 0
  base : ∀ r ∈ L, ∀ s ∈ L, ∀ t ∈ L, r ≠ c → s ≠ c → t ≠ c → dot (ray r) (ray s) = 0 → dot (ray r) (ray t) = 0 →
    dot (ray s) (ray t) = 0 → r ∈ S ∨ s ∈ S ∨ t ∈ S

/-- Test for `Ax`. -/
def isAx (i : Fin 3) (r : Ray) : Bool :=
  (!isZ (r.at i)) && [0, 1, 2].all fun j => j == i || isZ (r.at j)
/-- Test for `Pl`. -/
def isPl (i : Fin 3) (r : Ray) : Bool :=
  isZ (r.at i) && [0, 1, 2].all fun j => j == i || !isZ (r.at j)

/-- The part of the test that depends only on the list. -/
def okList (L : List Ray) : Bool :=
  ([0, 1, 2] : List (Fin 3)).all (fun i => L.any fun r => isAx i r) &&
  L.all fun r => ([0, 1, 2] : List (Fin 3)).all fun i =>
    ([0, 1, 2] : List (Fin 3)).any (fun j => j != i && isZ (r.at j)) || L.any fun w => isPl i w && isZ (dotN w r)

/-- The colouring. -/
def okCol (L : List Ray) (c : Ray) (S : List Ray) : Bool :=
  (S.all fun r => S.all fun w => !isZ (dotN r w)) &&
  L.all fun r => r == c || S.contains r || L.all fun s => !isZ (dotN r s) || s == c || S.contains s ||
    L.all fun t => !isZ (dotN r t) || !isZ (dotN s t) || t == c || S.contains t

lemma all3 {p : Fin 3 → Bool} : ([0, 1, 2] : List (Fin 3)).all p = true ↔ ∀ i, p i = true := by
  simp [Fin.forall_fin_succ]

lemma isAx_iff {i : Fin 3} {r : Ray} : isAx i r = true ↔ Ax i (ray r) := by
  simp only [isAx, Bool.and_eq_true, all3, Ax, ray_ne, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [ray_at, num_zero]; tauto

lemma isPl_iff {i : Fin 3} {r : Ray} : isPl i r = true ↔ Pl i (ray r) := by
  simp only [isPl, Bool.and_eq_true, all3, Pl, ray_ne, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq]
  refine and_congr (by rw [ray_at, num_zero]) (forall_congr' fun j => ?_)
  tauto

theorem good_of {L : List Ray} {c : Ray} {S : List Ray} (h1 : okList L = true) (h2 : okCol L c S = true) :
    Good L c S := by
  simp only [okList, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.or_eq_true] at h1
  simp only [okCol, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem,
    Bool.not_eq_true'] at h2
  refine ⟨fun i => ?_, fun r hr i hi => ?_, fun r hr w hw h => ?_, ?_⟩
  · obtain ⟨r, hr, h⟩ := h1.1 i (by fin_cases i <;> simp); exact ⟨r, hr, isAx_iff.1 h⟩
  · rcases h1.2 r hr i (by fin_cases i <;> simp) with ⟨j, -, h⟩ | ⟨w, hw, h, h'⟩
    · simp only [bne_iff_ne] at h
      exact absurd h.2 (by rw [ray_ne.1 (hi j h.1)]; simp)
    · exact ⟨w, hw, isPl_iff.1 h, (dot_ray _ _).2 h'⟩
  · rw [dot_ray, h2.1 r hr w hw] at h; simp at h
  · intro r hr s hs t ht rc sc tc a b d
    rw [dot_ray] at a b d
    rcases h2.2 r hr with (h | h) | h
    · exact absurd h rc
    · exact Or.inl h
    rcases h s hs with ((h | h) | h) | h
    · rw [a] at h; simp at h
    · exact absurd h sc
    · exact Or.inr (Or.inl h)
    rcases h t ht with (((h | h) | h) | h)
    · rw [b] at h; simp at h
    · rw [d] at h; simp at h
    · exact absurd h tc
    · exact Or.inr (Or.inr h)

/-! ### The colouring of all rays -/

/-- `u` is a ray of the list. -/
def Named (L : List Ray) (u : Vec) : Prop := ∃ r ∈ L, ∃ a : ℝ, a ≠ 0 ∧ u = a • ray r

/-- Rays of the list: value 1 if in `S`.  Other rays of the plane `i`: 1 if the axis `i` is not 1 and the
product of the two coordinates is positive. -/
def val1 (L S : List Ray) (u : Vec) : Prop :=
  Named S u ∨ ∃ i, Pl i u ∧ ¬Named L u ∧ (∀ v, Ax i v → ¬Named S v) ∧ ∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < u j * u k

lemma dot_named {u v r s : Vec} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hu : u = a • r) (hv : v = b • s)
    (h : dot u v = 0) : dot r s = 0 := by subst hu hv; exact dot_smul2 ha hb h

section Colour
variable {L S : List Ray} {c : Ray} (hG : Good L c S)
include hG

lemma named_ax {i : Fin 3} {u : Vec} (hu : Ax i u) : Named L u := by
  obtain ⟨r, hr, h⟩ := hG.axes i
  refine ⟨r, hr, u i / ray r i, div_ne_zero hu.1 h.1, ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj; simp [div_mul_cancel₀ _ h.1]
  · simp [hu.2 j hj, h.2 j hj]

omit hG in
/-- Rays of the plane `i` at a right angle to the same ray are parallel. -/
lemma par_of {i : Fin 3} {u w v : Vec} (hu : Pl i u) (hw : Pl i w) (hv : ∀ j, j ≠ i → v j ≠ 0)
    (h1 : dot u v = 0) (h2 : dot w v = 0) : ∃ a : ℝ, a ≠ 0 ∧ u = a • w := by
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
  rw [hd, hu.1, zero_mul, zero_add] at h1
  rw [hd, hw.1, zero_mul, zero_add] at h2
  have wj := hw.2 j hj; have wk := hw.2 k hk; have vk := hv k hk
  refine ⟨u j / w j, div_ne_zero (hu.2 j hj) wj, ?_⟩
  ext l
  rcases hl l with rfl | rfl | rfl
  · simp [hu.1, hw.1]
  · simp [div_mul_cancel₀ _ wj]
  · have : v l * (u l * w j - u j * w l) = 0 := by linear_combination w j * h1 - u j * h2
    have := (mul_eq_zero.1 this).resolve_left vk
    simp only [Pi.smul_apply, smul_eq_mul]; field_simp; linarith

/-- A plane ray at a right angle to a ray of the list that is not its axis is in the list. -/
lemma named_of_dot {i : Fin 3} {u v : Vec} (hu : Pl i u) (hv : Named L v) (hj : ∀ j, j ≠ i → v j ≠ 0)
    (h : dot u v = 0) : Named L u := by
  obtain ⟨r, hr, a, ha, rfl⟩ := hv
  have hr' : ∀ j, j ≠ i → ray r j ≠ 0 := fun j h e => hj j h (by simp [e])
  obtain ⟨w, hw, h1, h2⟩ := hG.closed r hr i hr'
  have h3 : dot u (ray r) = 0 := by
    rw [dot_comm, dot_smul] at h; rw [dot_comm]; exact (mul_eq_zero.1 h).resolve_left ha
  obtain ⟨b, hb, e⟩ := par_of hu h1 hr' h3 h2
  exact ⟨w, hw, b, hb, e⟩

variable (hS : ∀ r ∈ S, r ∈ L)
include hS

omit hG in
lemma named_sub {u : Vec} (h : Named S u) : Named L u := by
  obtain ⟨r, hr, h⟩ := h; exact ⟨r, hS r hr, h⟩

lemma val1_indep {u w : Vec} (h : dot u w = 0) (hu : val1 L S u) (hw : val1 L S w) : False := by
  have mix : ∀ {u w : Vec}, dot w u = 0 → Named S u → (∃ i, Pl i w ∧ ¬Named L w ∧
      (∀ v, Ax i v → ¬Named S v) ∧ ∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < w j * w k) → False := by
    rintro u w h hu ⟨i, h1, h2, h3, -⟩
    have u0 : u ≠ 0 := by
      rintro rfl
      obtain ⟨r, hr, a, ha, e⟩ := hu
      refine hG.indep r hr r hr ?_
      have : ray r = 0 := (smul_eq_zero.1 e.symm).resolve_left ha
      rw [this]; simp [dot]
    have hu' := named_sub hS hu
    rcases h1.of_dot h u0 with h4 | h4 | h4
    · exact h2 (named_of_dot hG h1 hu' (fun j _ => h4 j) h)
    · exact h2 (named_of_dot hG h1 hu' h4.2 h)
    · exact h3 u h4 hu
  have h' : dot w u = 0 := by rw [dot_comm]; exact h
  rcases hu with hu | hu
  · rcases hw with hw | hw
    · obtain ⟨r, hr, a, ha, e1⟩ := hu
      obtain ⟨s, hs, b, hb, e2⟩ := hw
      exact hG.indep r hr s hs (dot_named ha hb e1 e2 h)
    · exact mix h' hu hw
  · rcases hw with hw | ⟨k, h5, h6, h7, h8⟩
    · exact mix h hw hu
    · obtain ⟨i, h1, h2, h3, h4⟩ := hu
      have w0 : w ≠ 0 := by
        rintro rfl; obtain ⟨j, hj⟩ := exists_ne k; exact h5.2 j hj rfl
      rcases h1.of_dot h w0 with h9 | h9 | h9
      · exact h9 k h5.1
      · have : i = k := by by_contra e; exact h9.2 k (Ne.symm e) h5.1
        subst this
        obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
        rw [hd, h1.1, zero_mul, zero_add] at h
        have a := h4 j k hj hk hjk; have b := h8 j k hj hk hjk
        have : (u j * u k) * (w j * w k) = -(u j * w j) ^ 2 := by linear_combination (u j * w j) * h
        nlinarith [mul_pos a b, sq_nonneg (u j * w j)]
      · exact h6 (named_ax hG h9)

omit hS in
/-- A base with a ray outside the list. -/
lemma base_out {u v w : Vec} (cu : (∀ i, u i ≠ 0) → Named L u) (cv : (∀ i, v i ≠ 0) → Named L v)
    (cw : (∀ i, w i ≠ 0) → Named L w) (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (uv : dot u v = 0) (uw : dot u w = 0) (vw : dot v w = 0) (hu : ¬Named L u) :
    val1 L S u ∨ val1 L S v ∨ val1 L S w := by
  rcases classify u0 with h | ⟨i, h⟩ | ⟨b, h⟩
  · exact absurd (cu h) hu
  swap
  · exact absurd (named_ax hG h) hu
  -- the two cases that remain, `v` in the plane and `w` on the axis
  have key : ∀ {v w : Vec}, dot u v = 0 → Pl i v → Ax i w → val1 L S u ∨ val1 L S v ∨ val1 L S w := by
    intro v w uv hv hw
    by_cases hs : Named S w
    · exact Or.inr (Or.inr (Or.inl hs))
    have ha : ∀ z, Ax i z → ¬Named S z := by
      rintro z hz ⟨r, hr, a, ha, e⟩
      refine hs ⟨r, hr, w i / z i * a, mul_ne_zero (div_ne_zero hw.1 hz.1) ha, ?_⟩
      rw [mul_smul, ← e]
      ext j; by_cases hj : j = i
      · subst hj; simp [div_mul_cancel₀ _ hz.1]
      · simp [hw.2 j hj, hz.2 j hj]
    have hv' : ¬Named L v := fun hn => hu (named_of_dot hG h hn hv.2 uv)
    obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
    have q : ∀ z : Vec, 0 < z j * z k → ∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < z j * z k := by
      intro z h j' k' h1 h2 h3
      rcases hl j' with e | e | e <;> rcases hl k' with e' | e' | e' <;>
        first
        | exact absurd e h1
        | exact absurd e' h2
        | exact absurd (e.trans e'.symm) h3
        | (rw [e, e']; exact h)
        | (rw [e, e', mul_comm]; exact h)
    rw [hd, h.1, zero_mul, zero_add] at uv
    by_cases p : 0 < u j * u k
    · exact Or.inl (Or.inr ⟨i, h, hu, ha, q u p⟩)
    · refine Or.inr (Or.inl (Or.inr ⟨i, hv, hv', ha, q v ?_⟩))
      have e : (u j * u k) * (v j * v k) = -(u j * v j) ^ 2 := by linear_combination (u j * v j) * uv
      have n : u j * u k < 0 := lt_of_le_of_ne (not_lt.1 p) (mul_ne_zero (h.2 j hj) (h.2 k hk))
      have m : 0 < (u j * v j) ^ 2 := by
        have := mul_ne_zero (h.2 j hj) (hv.2 j hj); positivity
      by_contra hc
      nlinarith [mul_nonneg_of_nonpos_of_nonpos n.le (not_lt.1 hc)]
  rcases h.of_dot uv v0 with h1 | h1 | h1
  · exact absurd (named_of_dot hG h (cv h1) (fun j _ => h1 j) uv) hu
  · rcases h.of_dot uw w0 with h2 | h2 | h2
    · exact absurd (named_of_dot hG h (cw h2) (fun j _ => h2 j) uw) hu
    · exact absurd h2 (fun h2 => by
        have := ax_of_two w0 h h1 uv uw vw
        obtain ⟨l, hl⟩ := exists_ne i; exact h2.2 l hl (this.2 l hl))
    · exact key uv h1 h2
  · rcases h.of_dot uw w0 with h2 | h2 | h2
    · exact absurd (named_of_dot hG h (cw h2) (fun j _ => h2 j) uw) hu
    · have := key uw h2 h1; tauto
    · exact absurd (h1.zero vw) h2.1

end Colour

lemma coords_place {e : Fin 3 → E} (he : Orthonormal ℝ e) (z : Ray) : coords e (place e z) = ray z := by
  have h0 : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0 := fun i j h => he.2 h
  ext i
  simp only [coords, place, inner_add_right, inner_smul_right]
  fin_cases i <;> simp [he.1, h0]

lemma eq_of_coords {e : Fin 3 → E} (he : Orthonormal ℝ e) {v w : E} (h : coords e v = coords e w) : v = w := by
  by_contra hn
  refine coords_ne he (sub_ne_zero.2 hn) ?_
  ext i
  have := congrFun h i
  simp only [coords] at this
  simp [coords, inner_sub_right, this]

/-- **A missing ray gives a colouring.** -/
theorem has_copy {L : List Ray} (hL : ∀ c ∈ L, ∃ S, (∀ r ∈ S, r ∈ L) ∧ Good L c S)
    {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T) (hK : VectorUncolourable x T)
    {e : Fin 3 → E} (he : Orthonormal ℝ e)
    (hR : ∀ t ∈ T, ∀ v ∈ t, (∀ i, coords e (x v) i ≠ 0) → Named L (coords e (x v))) : HasCopy x T e L := by
  classical
  intro c hc
  by_contra hn
  push Not at hn
  obtain ⟨S, hS, hG⟩ := hL c hc
  obtain ⟨t, ht, h⟩ := hK {v | (∃ t ∈ T, v ∈ t) ∧ val1 L S (coords e (x v))} (fun v hv w hw _ h0 =>
    val1_indep hG hS (by rw [← inner_eq_dot he]; exact h0) hv.2 hw.2)
  obtain ⟨h3, h0, ho⟩ := hT t ht
  have nc : ∀ v ∈ t, ∀ r ∈ L, ∀ a : ℝ, a ≠ 0 → coords e (x v) = a • ray r → r ≠ c := by
    rintro v hv r hr a ha h1 rfl
    refine hn t ht v hv a ha (eq_of_coords he ?_)
    rw [h1, ← coords_place he r]; ext i; simp [coords, inner_smul_right]
  have hR := hR t ht
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 h3
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h h0 nc hR
  have oo : ∀ p ∈ ({u, v, w} : Finset V), ∀ q ∈ ({u, v, w} : Finset V), p ≠ q →
      dot (coords e (x p)) (coords e (x q)) = 0 := fun p hp q hq hpq => by
    rw [← inner_eq_dot he]; exact ho p hp q hq hpq
  have o1 := oo u (by simp) v (by simp) uv
  have o2 := oo u (by simp) w (by simp) uw
  have o3 := oo v (by simp) w (by simp) vw
  have u0 := coords_ne he h0.1; have v0 := coords_ne he h0.2.1; have w0 := coords_ne he h0.2.2
  have key : val1 L S (coords e (x u)) ∨ val1 L S (coords e (x v)) ∨ val1 L S (coords e (x w)) := by
    by_cases nu : Named L (coords e (x u))
    swap
    · exact base_out hG hR.1 hR.2.1 hR.2.2 u0 v0 w0 o1 o2 o3 nu
    by_cases nv : Named L (coords e (x v))
    swap
    · have := base_out hG hR.2.1 hR.1 hR.2.2 v0 u0 w0 (by rw [dot_comm]; exact o1) o3 o2 nv; tauto
    by_cases nw : Named L (coords e (x w))
    swap
    · have := base_out hG hR.2.2 hR.1 hR.2.1 w0 u0 v0 (by rw [dot_comm]; exact o2)
        (by rw [dot_comm]; exact o3) o1 nw
      tauto
    obtain ⟨r, hr, a, ha, e1⟩ := nu
    obtain ⟨s, hs, b, hb, e2⟩ := nv
    obtain ⟨q, hq, d, hd, e3⟩ := nw
    rcases hG.base r hr s hs q hq (nc.1 r hr a ha e1) (nc.2.1 s hs b hb e2) (nc.2.2 q hq d hd e3)
      (dot_named ha hb e1 e2 o1) (dot_named ha hd e1 e3 o2) (dot_named hb hd e2 e3 o3) with h1 | h1 | h1
    · exact Or.inl (Or.inl ⟨r, h1, a, ha, e1⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨s, h1, b, hb, e2⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨q, h1, d, hd, e3⟩))
  have m : ∀ z ∈ ({u, v, w} : Finset V), val1 L S (coords e (x z)) →
      z ∈ {v | (∃ t ∈ T, v ∈ t) ∧ val1 L S (coords e (x v))} := fun z hz h => ⟨⟨_, ht, hz⟩, h⟩
  rcases key with h1 | h1 | h1
  · exact h.1 (m u (by simp) h1)
  · exact h.2.1 (m v (by simp) h1)
  · exact h.2.2 (m w (by simp) h1)

lemma vec_ne {p : ℝ × ℝ} (h : Nz p) (i : Fin 3) : vec p i ≠ 0 := by
  fin_cases i
  · simp [vec]
  · simpa [vec] using h.1
  · simpa [vec] using h.2

/-! ### The two systems -/

/-- The rays with the given numbers. -/
def pick (L : List Ray) (l : List ℕ) : List Ray := l.filterMap fun k => L[k]?

/-- All colourings of a table. -/
def okAll (L : List Ray) (cols : List (List ℕ)) : Bool :=
  (L.zip cols).all (fun z => okCol L z.1 (pick L z.2)) && Nat.beq L.length cols.length

lemma good_all {L : List Ray} {cols : List (List ℕ)} (h1 : okList L = true) (h2 : okAll L cols = true) :
    ∀ c ∈ L, ∃ S, (∀ r ∈ S, r ∈ L) ∧ Good L c S := by
  simp only [okAll, Bool.and_eq_true, List.all_eq_true, Nat.beq_eq] at h2
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  refine ⟨pick L (cols[k]'(by omega)), fun r hr => ?_, good_of h1 (h2.1 (L[k], cols[k]'(by omega)) ?_)⟩
  · obtain ⟨j, -, h⟩ := List.mem_filterMap.1 hr
    exact List.mem_of_getElem? h
  · rw [List.mem_iff_getElem]
    exact ⟨k, by rw [List.length_zip]; omega, by simp⟩

theorem ck_good : ∀ c ∈ ck31, ∃ S, (∀ r ∈ S, r ∈ ck31) ∧ Good ck31 c S :=
  good_all (cols := ckCol) (by decide +kernel) (by decide +kernel)

theorem peres_good : ∀ c ∈ peres33, ∃ S, (∀ r ∈ S, r ∈ peres33) ∧ Good peres33 c S :=
  good_all (cols := peresCol) (by decide +kernel) (by decide +kernel)

end TwelveEquality
