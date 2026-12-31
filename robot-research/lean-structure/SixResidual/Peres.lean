import SixResidual.Profiles

/-!
# The 33 rays of Peres: six is sharp (math-model 056, introduction)

Coordinates `p + q √2` with whole numbers `p`, `q`, in the order of the file `peres33.txt` of the text.  All finite
facts are computed by the kernel.
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior Cutting

namespace SixResidual.Peres

/-- The rays: three pairs `(p, q)`, meaning `p + q √2`. -/
def z : Fin 33 → Fin 3 → ℤ × ℤ :=
  ![![(0, 0), (0, 0), (1, 0)], ![(0, 0), (0, 1), (-1, 0)], ![(0, 0), (0, 1), (1, 0)], ![(0, 0), (1, 0), (-1, 0)],
   ![(0, 0), (1, 0), (0, -1)], ![(0, 0), (1, 0), (0, 0)], ![(0, 0), (1, 0), (0, 1)], ![(0, 0), (1, 0), (1, 0)],
   ![(0, 1), (-1, 0), (-1, 0)], ![(0, 1), (-1, 0), (0, 0)], ![(0, 1), (-1, 0), (1, 0)], ![(0, 1), (0, 0), (-1, 0)],
   ![(0, 1), (0, 0), (1, 0)], ![(0, 1), (1, 0), (-1, 0)], ![(0, 1), (1, 0), (0, 0)], ![(0, 1), (1, 0), (1, 0)],
   ![(1, 0), (-1, 0), (0, -1)], ![(1, 0), (-1, 0), (0, 0)], ![(1, 0), (-1, 0), (0, 1)], ![(1, 0), (0, -1), (-1, 0)],
   ![(1, 0), (0, -1), (0, 0)], ![(1, 0), (0, -1), (1, 0)], ![(1, 0), (0, 0), (-1, 0)], ![(1, 0), (0, 0), (0, -1)],
   ![(1, 0), (0, 0), (0, 0)], ![(1, 0), (0, 0), (0, 1)], ![(1, 0), (0, 0), (1, 0)], ![(1, 0), (0, 1), (-1, 0)],
   ![(1, 0), (0, 1), (0, 0)], ![(1, 0), (0, 1), (1, 0)], ![(1, 0), (1, 0), (0, -1)], ![(1, 0), (1, 0), (0, 0)],
   ![(1, 0), (1, 0), (0, 1)]]

/-- The rays as vectors. -/
noncomputable def ray (v : Fin 33) : E := WithLp.toLp 2 fun i => ((z v i).1 : ℝ) + (z v i).2 * √2

/-- The inner product is `ipA + ipB √2`. -/
def ipA (v w : Fin 33) : ℤ := (z v 0).1 * (z w 0).1 + 2 * ((z v 0).2 * (z w 0).2) + ((z v 1).1 * (z w 1).1 + 2 * ((z v 1).2 * (z w 1).2)) +
  ((z v 2).1 * (z w 2).1 + 2 * ((z v 2).2 * (z w 2).2))
def ipB (v w : Fin 33) : ℤ := (z v 0).1 * (z w 0).2 + (z v 0).2 * (z w 0).1 + ((z v 1).1 * (z w 1).2 + (z v 1).2 * (z w 1).1) +
  ((z v 2).1 * (z w 2).2 + (z v 2).2 * (z w 2).1)

/-- The rays orthogonal to `v`, as bits of a number. -/
def tab : Fin 33 → ℕ := ![2433892896, 4311810112, 1090781200, 16810368, 554172420, 130029569, 153092098, 16786440, 302022664, 939524097, 276832384, 4328783904, 1082196000, 34604160, 3670017, 9437448, 2147749890, 7516192769, 2147551236, 201342992, 57345, 541081664, 606076960, 37920, 255, 10528, 138936352, 67633728, 1793, 6291984, 4295102468, 458753, 1073874946]
def od (v w : Fin 33) : Bool := (tab v).testBit w

/-- Thirteen bases, in a good order for the search. -/
def required : List (Fin 33 × Fin 33 × Fin 33) := [(0, 5, 24), (2, 4, 24), (5, 11, 25), (17, 30, 32), (5, 12, 23), (1, 6, 24), (16, 18, 31), (3, 8, 15), (19, 26, 27), (0, 9, 28), (0, 14, 20), (7, 10, 13), (21, 22, 29)]
/-- The three bases whose requirement can be dropped. -/
def optional : List (Fin 33 × Fin 33 × Fin 33) := [(0, 17, 31), (3, 7, 24), (5, 22, 26)]

def set3 (t : Fin 33 × Fin 33 × Fin 33) : Finset (Fin 33) := {t.1, t.2.1, t.2.2}

/-- The axes: numbers 24, 5, 0. -/
def axis : Fin 3 → Fin 33 := ![24, 5, 0]

set_option maxRecDepth 100000 in
lemma tab_ok : ∀ v w, od v w = (decide (ipA v w = 0) && decide (ipB v w = 0)) := by decide +kernel
set_option maxRecDepth 100000 in
lemma self_ne : ∀ v, od v v = false := by decide +kernel

lemma sqrt_zero {p q : ℤ} : (p : ℝ) + q * √2 = 0 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have hq : q = 0 := by
      by_contra hq
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
      refine irrational_sqrt_two ⟨-(p : ℚ) / q, ?_⟩
      push_cast
      rw [div_eq_iff hq']; linarith
    subst hq
    refine ⟨?_, rfl⟩
    simpa using h
  · rintro ⟨rfl, rfl⟩; simp

lemma inner_ray (v w : Fin 33) : ⟪ray v, ray w⟫_ℝ = ipA v w + ipB v w * √2 := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  simp only [ray, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, ipA, ipB]
  push_cast
  linear_combination ((z v 0).2 * (z w 0).2 + (z v 1).2 * (z w 1).2 + (z v 2).2 * (z w 2).2 : ℝ) * h

lemma orth {v w : Fin 33} : ⟪ray v, ray w⟫_ℝ = 0 ↔ od v w = true := by
  rw [inner_ray, sqrt_zero, tab_ok, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

lemma ray_ne (v : Fin 33) : ray v ≠ 0 := by
  intro h
  have : od v v = true := orth.1 (by rw [h]; simp)
  rw [self_ne] at this; simp at this

set_option maxRecDepth 100000 in
lemma differ : ((List.finRange 33).all fun v => (List.finRange 33).all fun w =>
    decide (v = w) || (List.finRange 33).any fun u => od v u != od w u) = true := by decide +kernel

/-- Different rays have different orthogonal sets, so they are on different lines. -/
lemma rays : IsRays ray := by
  refine ⟨ray_ne, fun v w hvw r h => ?_⟩
  have r0 : r ≠ 0 := by rintro rfl; exact ray_ne w (by rw [h, zero_smul])
  have key : ∀ u, od v u = od w u := fun u => by
    rw [Bool.eq_iff_iff, ← orth, ← orth, h, real_inner_smul_left]; simp [r0]
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 differ v (List.mem_finRange v)) w (List.mem_finRange w)
  rw [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
  obtain ⟨u, -, hu⟩ := h1.resolve_left hvw
  rw [key u] at hu; simp at hu

/-! ### No colouring -/

/-- Every choice of one ray per base meets a right angle. -/
def fails : List (Fin 33 × Fin 33 × Fin 33) → List (Fin 33) → Bool
  | [], _ => false
  | (a, b, d) :: ts, one =>
    (one.any (od a) || fails ts (a :: one)) && (one.any (od b) || fails ts (b :: one)) &&
      (one.any (od d) || fails ts (d :: one))

lemma fails_sound {c : Set (Fin 33)} (hc : ∀ v ∈ c, ∀ w ∈ c, od v w ≠ true) (ts : List (Fin 33 × Fin 33 × Fin 33)) :
    ∀ one : List (Fin 33), fails ts one = true → (∀ i ∈ one, i ∈ c) → ∃ t ∈ ts, ∀ v ∈ set3 t, v ∉ c := by
  induction ts with
  | nil => intro one h; simp [fails] at h
  | cons t ts ih =>
    obtain ⟨a, b, d⟩ := t
    intro one h h1
    have go : ∀ e, (one.any (od e) || fails ts (e :: one)) = true → e ∈ c → ∃ t ∈ ts, ∀ v ∈ set3 t, v ∉ c := by
      intro e he hec
      rw [Bool.or_eq_true, List.any_eq_true] at he
      rcases he with ⟨i, hi, hie⟩ | he
      · exact absurd hie (hc e hec i (h1 i hi))
      · exact ih _ he fun i hi => by
          rcases List.mem_cons.1 hi with rfl | hi
          exacts [hec, h1 i hi]
    simp only [fails, Bool.and_eq_true] at h
    by_cases ha : a ∈ c
    · obtain ⟨t, ht, h⟩ := go a h.1.1 ha; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hb : b ∈ c
    · obtain ⟨t, ht, h⟩ := go b h.1.2 hb; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    by_cases hd : d ∈ c
    · obtain ⟨t, ht, h⟩ := go d h.2 hd; exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    exact ⟨_, List.mem_cons_self, by simp [set3, ha, hb, hd]⟩

set_option maxRecDepth 100000 in
lemma fails_required : fails required [] = true := by decide +kernel

/-- The thirteen bases as a list of sets, and all sixteen. -/
def T13 : Finset (Finset (Fin 33)) := (required.map set3).toFinset
def T16 : Finset (Finset (Fin 33)) := ((required ++ optional).map set3).toFinset

lemma uncol_of {T : Finset (Finset (Fin 33))} (h : T13 ⊆ T) : VectorUncolourable ray T := by
  intro c hc
  obtain ⟨t, ht, h'⟩ := fails_sound (c := c) (fun v hv w hw hvw => by
    by_cases e : v = w
    · subst e; rw [self_ne] at hvw; simp at hvw
    · exact hc v hv w hw e (orth.2 hvw)) required [] fails_required (by simp)
  exact ⟨set3 t, h (List.mem_toFinset.2 (List.mem_map_of_mem ht)), h'⟩

set_option maxRecDepth 100000 in
lemma good_list : ((required ++ optional).all fun t => od t.1 t.2.1 && od t.1 t.2.2 && od t.2.1 t.2.2) = true := by
  decide +kernel

lemma od_symm {v w : Fin 33} (h : od v w = true) : od w v = true :=
  orth.1 (by rw [real_inner_comm]; exact orth.2 h)

lemma od_ne {v w : Fin 33} (h : od v w = true) : v ≠ w := by
  rintro rfl; rw [self_ne] at h; simp at h

lemma T16_good : ∀ t ∈ T16, t.card = 3 ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → od v w = true := by
  intro t ht
  obtain ⟨⟨a, b, d⟩, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
  have h := List.all_eq_true.1 good_list _ hm
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨Finset.card_eq_three.2 ⟨a, b, d, od_ne h1, od_ne h2, od_ne h3, rfl⟩, ?_⟩
  intro v hv w hw hvw
  simp only [set3, Finset.mem_insert, Finset.mem_singleton] at hv hw
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> first
    | exact absurd rfl hvw
    | assumption
    | (apply od_symm; assumption)
lemma T13_sub : T13 ⊆ T16 := by
  intro t ht
  rw [T13, List.mem_toFinset] at ht
  rw [T16, List.mem_toFinset, List.map_append]
  exact List.mem_append_left _ ht

lemma realizes {T : Finset (Finset (Fin 33))} (h : T ⊆ T16) : Realizes ray T := fun t ht =>
  ⟨(T16_good t (h ht)).1, fun v _ => ray_ne v, fun v hv w hw hvw => orth.2 ((T16_good t (h ht)).2 v hv w hw hvw)⟩

/-- **The rays of Peres are a Kochen-Specker system.** -/
theorem isKS : IsKS ray := by
  refine ⟨ray_ne, rays.not_parallel, fun c hc => ?_⟩
  obtain ⟨t, ht, h⟩ := uncol_of T13_sub c hc
  obtain ⟨h3, -, ho⟩ := realizes subset_rfl t ht
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 h3
  exact ⟨u, v, w, uv, uw, vw, ho u (by simp) v (by simp) uv, ho u (by simp) w (by simp) uw,
    ho v (by simp) w (by simp) vw, h u (by simp), h v (by simp), h w (by simp)⟩

set_option maxRecDepth 100000 in
/-- Every orthogonal triple is one of the sixteen. -/
lemma triples_all : ∀ u v, od u v = true → ∀ w, od u w = true → od v w = true → ({u, v, w} : Finset (Fin 33)) ∈ T16 := by
  decide +kernel

theorem allBases_eq : allBases ray = T16 := by
  ext t
  rw [mem_allBases]
  constructor
  · intro h
    obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 h.card_eq
    have o : ∀ p ∈ ({u, v, w} : Finset (Fin 33)), ∀ q ∈ ({u, v, w} : Finset (Fin 33)), p ≠ q → od p q = true :=
      fun p hp q hq hpq => orth.1 (h.isClique hp hq hpq).2
    exact triples_all u v (o u (by simp) v (by simp) uv) w (o u (by simp) w (by simp) uw) (o v (by simp) w (by simp) vw)
  · intro h
    exact ⟨fun v hv w hw hvw => ⟨hvw, orth.2 ((T16_good t h).2 v hv w hw hvw)⟩, (T16_good t h).1⟩

/-! ### The coordinate axes -/

/-- The coordinate frame; its three rays belong to the system. -/
noncomputable def frame (i : Fin 3) : E := ray (axis i)

lemma frame_orthonormal : Orthonormal ℝ frame := by
  have h1 : ∀ i, ipA (axis i) (axis i) = 1 ∧ ipB (axis i) (axis i) = 0 := by decide +kernel
  have h2 : ∀ i j, i ≠ j → od (axis i) (axis j) = true := by decide +kernel
  refine ⟨fun i => ?_, fun i j hij => orth.2 (h2 i j hij)⟩
  have : ‖frame i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, frame, inner_ray, (h1 i).1, (h1 i).2]; simp
  nlinarith [norm_nonneg (frame i), sq_nonneg (‖frame i‖ - 1)]

lemma residual_eq (T : Finset (Finset (Fin 33))) : residual ray T frame = T.filter fun t => ∀ i, axis i ∉ t := by
  ext t
  rw [mem_residual, Finset.mem_filter]
  refine and_congr_right fun _ => ⟨fun h i hi => h _ hi i ⟨1, (one_smul _ _).symm⟩, fun h v hv i hl => ?_⟩
  exact h i (by rwa [onLine_unique rays (p := frame i) ⟨1, (one_smul _ _).symm⟩ hl])

set_option maxRecDepth 100000 in
lemma count : T16.card = 16 ∧ T13.card = 13 ∧ (T16.filter fun t => ∀ i, axis i ∉ t).card = 6 ∧
    (T13.filter fun t => ∀ i, axis i ∉ t).card = 6 := by decide +kernel

/-- `v` is orthogonal to no axis. -/
def inn (v : Fin 33) : Bool := (List.finRange 3).all fun i => !od (axis i) v
/-- `v` is orthogonal to the axis `i` only. -/
def pla (v : Fin 33) (i : Fin 3) : Bool := (List.finRange 3).all fun j => od (axis j) v == decide (j = i)
def ax (v : Fin 33) : Bool := (List.finRange 3).any fun i => decide (axis i = v)
/-- The first two of `u v w` interior, the third in one plane. -/
def side3 (u v w : Fin 33) : Bool := inn u && inn v && (List.finRange 3).any (pla w)

set_option maxRecDepth 100000 in
/-- In each of the six, two rays are orthogonal to no axis; the third is orthogonal to exactly one. -/
lemma shape : ((required ++ optional).all fun t => ax t.1 || ax t.2.1 || ax t.2.2 || side3 t.1 t.2.1 t.2.2 ||
    side3 t.1 t.2.2 t.2.1 || side3 t.2.1 t.2.2 t.1) = true := by decide +kernel

/-- **Six is best possible**: the 33 rays of Peres with all their sixteen bases, and the coordinate axes. -/
theorem sharp : IsKS ray ∧ Orthonormal ℝ frame ∧ Realizes ray (allBases ray) ∧ VectorUncolourable ray (allBases ray) ∧
    (allBases ray).card = 16 ∧ (residual ray (allBases ray) frame).card = 6 := by
  refine ⟨isKS, frame_orthonormal, (ks_system isKS).1, (ks_system isKS).2, ?_, ?_⟩
  · rw [allBases_eq]; exact count.1
  · rw [allBases_eq, residual_eq]; exact count.2.2.1

/-- **The same with thirteen required bases.** -/
theorem sharp_thirteen : T13 ⊆ allBases ray ∧ Realizes ray T13 ∧ VectorUncolourable ray T13 ∧ T13.card = 13 ∧
    (residual ray T13 frame).card = 6 := by
  refine ⟨by rw [allBases_eq]; exact T13_sub, realizes T13_sub, uncol_of subset_rfl, count.2.1, ?_⟩
  rw [residual_eq]; exact count.2.2.2

/-- **The six remaining bases are side bases**: exactly two interior rays, and a ray on exactly one coordinate plane. -/
theorem side_bases : ∀ t ∈ residual ray (allBases ray) frame,
    (∃ u ∈ t, ∃ v ∈ t, u ≠ v ∧ (∀ i, ⟪frame i, ray u⟫_ℝ ≠ 0) ∧ (∀ i, ⟪frame i, ray v⟫_ℝ ≠ 0)) ∧
      ∃ w ∈ t, ∃! i, ⟪frame i, ray w⟫_ℝ = 0 := by
  rw [allBases_eq, residual_eq]
  intro t ht
  rw [Finset.mem_filter] at ht
  obtain ⟨h16, hax⟩ := ht
  have hg := (T16_good t h16).2
  obtain ⟨⟨a, b, d⟩, hm, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 h16)
  have h := List.all_eq_true.1 shape _ hm
  have h0 := List.all_eq_true.1 good_list _ hm
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨ab, ad⟩, bd⟩ := h0
  have noax : ∀ v ∈ set3 (a, b, d), ax v = false := fun v hv => by
    rw [← Bool.not_eq_true]; intro h
    obtain ⟨i, -, hi⟩ := List.any_eq_true.1 h
    exact hax i (by rw [of_decide_eq_true hi]; exact hv)
  have go : ∀ u v w, u ∈ set3 (a, b, d) → v ∈ set3 (a, b, d) → w ∈ set3 (a, b, d) → u ≠ v → side3 u v w = true →
      (∃ u ∈ set3 (a, b, d), ∃ v ∈ set3 (a, b, d), u ≠ v ∧ (∀ i, ⟪frame i, ray u⟫_ℝ ≠ 0) ∧ (∀ i, ⟪frame i, ray v⟫_ℝ ≠ 0)) ∧
      ∃ w ∈ set3 (a, b, d), ∃! i, ⟪frame i, ray w⟫_ℝ = 0 := by
    intro u v w hu hv hw huv h
    simp only [side3, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨i, -, hi⟩ := List.any_eq_true.1 h3
    have ni : ∀ {v}, inn v = true → ∀ i, ⟪frame i, ray v⟫_ℝ ≠ 0 := fun {v} h i h' => by
      have := List.all_eq_true.1 h i (List.mem_finRange i)
      rw [frame, orth] at h'; rw [h'] at this; simp at this
    have pi : ∀ j, od (axis j) w = decide (j = i) := fun j => by
      simpa using List.all_eq_true.1 hi j (List.mem_finRange j)
    exact ⟨⟨u, hu, v, hv, huv, ni h1, ni h2⟩, w, hw, i, orth.2 (by rw [pi]; simp), fun j hj => by
      have := orth.1 hj; rw [pi] at this; exact of_decide_eq_true this⟩
  have ma : a ∈ set3 (a, b, d) := by simp [set3]
  have mb : b ∈ set3 (a, b, d) := by simp [set3]
  have md : d ∈ set3 (a, b, d) := by simp [set3]
  simp only [noax a ma, noax b mb, noax d md, Bool.false_or, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact go a b d ma mb md (od_ne ab) h
  · exact go a d b ma md mb (od_ne ad) h
  · exact go b d a mb md ma (od_ne bd) h

end SixResidual.Peres
