import RingsOfTransfers.Rings

/-! # Testing actual touches; the turns -/

set_option linter.unusedSectionVars false
open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands

namespace RingsOfTransfers
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- **The touch test for a single exchange**, for any two islands.  `S' = S - u + y`, `u` and `y` orthogonal, `p = ±u`, `q = ±y` unit vectors chosen so
that every common member has products of the same sign with both: the islands touch iff `|z·(p+q)| ≥ 1` for all common members `z`. -/
theorem touch_iff (hU : RaySystem x T) {S S' : Set V} {F F' : Finset V} {P P' : Set E} (h : IsIsland x T P S F) (h' : IsIsland x T P' S' F')
    {u y : V} (hu : u ∈ S) (e : S' = insert y (S \ {u})) (o : ⟪ray x u, ray x y⟫_ℝ = 0) {p q : E}
    (hp : p = ray x u ∨ p = -ray x u) (hq : q = ray x y ∨ q = -ray x y) (hc : ∀ z ∈ S ∩ S', 0 < ⟪ray x z, p⟫_ℝ * ⟪ray x z, q⟫_ℝ) :
    Touch P P' ↔ ∀ z ∈ S ∩ S', 1 ≤ |⟪ray x z, p + q⟫_ℝ| := by
  have up : ‖p‖ = 1 := by rcases hp with e | e <;> rw [e] <;> simp [hU.unit]
  have uq : ‖q‖ = 1 := by rcases hq with e | e <;> rw [e] <;> simp [hU.unit]
  have pq : ⟪p, q⟫_ℝ = 0 := by rcases hp with e | e <;> rcases hq with e' | e' <;> rw [e, e'] <;> simp [o]
  have sp : ∀ v : E, ⟪v, ray x u⟫_ℝ ^ 2 = ⟪v, p⟫_ℝ ^ 2 := fun v => by rcases hp with e | e <;> rw [e] <;> simp
  have sq : ∀ v : E, ⟪v, ray x y⟫_ℝ ^ 2 = ⟪v, q⟫_ℝ ^ 2 := fun v => by rcases hq with e | e <;> rw [e] <;> simp
  have hyS : y ∈ S' := by rw [e]; exact Set.mem_insert _ _
  have test : ∀ z, 1 ≤ |⟪ray x z, p + q⟫_ℝ| ↔ 1 ≤ (⟪ray x z, p⟫_ℝ + ⟪ray x z, q⟫_ℝ) ^ 2 := fun z => by
    rw [inner_add_right, one_le_sq_iff_one_le_abs]
  unfold Touch
  rw [h.border hU, h'.border hU]
  constructor
  · rintro ⟨c, h1, h2⟩ z hz
    rw [test]
    have t := orth_ties h1.1 up uq (by rw [← sp]; exact h1.2 u hu) (by rw [← sq]; exact h2.2 y hyS) pq
    have ec := two_ties h1.1 up uq t.1 t.2 pq
    have b := h1.2 z hz.1
    have i1 : ⟪c, ray x z⟫_ℝ = ⟪c, p⟫_ℝ * ⟪ray x z, p⟫_ℝ + ⟪c, q⟫_ℝ * ⟪ray x z, q⟫_ℝ := by
      conv_lhs => rw [ec]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (ray x z), real_inner_comm (ray x z)]
    rw [i1] at b
    have g := gram_nonneg (hU.unit z) up uq
    rw [pq] at g
    have k := hc z hz
    set X := ⟪ray x z, p⟫_ℝ
    set Y := ⟪ray x z, q⟫_ℝ
    rcases sq_eq_half t.2 t.1 with d | d
    · rw [d] at b
      have : (⟪c, p⟫_ℝ * X + ⟪c, p⟫_ℝ * Y) ^ 2 = 1 / 2 * (X + Y) ^ 2 := by linear_combination (X + Y) ^ 2 * t.1
      linarith
    · rw [d] at b
      have : (⟪c, p⟫_ℝ * X + -⟪c, p⟫_ℝ * Y) ^ 2 = 1 / 2 * (X - Y) ^ 2 := by linear_combination (X - Y) ^ 2 * t.1
      nlinarith
  · intro k
    have s2 : √(1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have n1 : ‖√(1 / 2 : ℝ) • (p + q)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, s2, norm_add_sq_real, up, uq, pq]; norm_num
    have pp : ⟪p, p⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, up]; norm_num
    have qq : ⟪q, q⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, uq]; norm_num
    have qp : ⟪q, p⟫_ℝ = 0 := by rw [real_inner_comm]; exact pq
    have cu : 1 / 2 ≤ ⟪√(1 / 2 : ℝ) • (p + q), ray x u⟫_ℝ ^ 2 := by
      rw [sp, real_inner_smul_left, inner_add_left, pp, qp, mul_pow, s2]; norm_num
    have cy : 1 / 2 ≤ ⟪√(1 / 2 : ℝ) • (p + q), ray x y⟫_ℝ ^ 2 := by
      rw [sq, real_inner_smul_left, inner_add_left, qq, pq, mul_pow, s2]; norm_num
    have cz : ∀ z ∈ S ∩ S', 1 / 2 ≤ ⟪√(1 / 2 : ℝ) • (p + q), ray x z⟫_ℝ ^ 2 := fun z hz => by
      have := (test z).1 (k z hz)
      rw [real_inner_smul_left, inner_add_left, mul_pow, s2, real_inner_comm (ray x z) p, real_inner_comm (ray x z) q]
      linarith
    refine ⟨√(1 / 2 : ℝ) • (p + q), ⟨n1, fun v hv => ?_⟩, ⟨n1, fun v hv => ?_⟩⟩
    · by_cases c : v = u
      · rw [c]; exact cu
      · exact cz v ⟨hv, by rw [e]; exact Set.mem_insert_of_mem _ ⟨hv, c⟩⟩
    · by_cases c : v = y
      · rw [c]; exact cy
      · refine cz v ⟨?_, hv⟩
        rw [e] at hv
        exact ((Set.mem_insert_iff.1 hv).resolve_left c).1

variable {m : ℕ} {S : ZMod m → Set V} {F : ZMod m → Finset V} {r w : ZMod m → V} {e : ZMod m → E}

/-- The islands of a walk. -/
lemma IslandWalk.isIsland (hU : RaySystem x T) (W : IslandWalk x T m S F) (k : ZMod m) : IsIsland x T (openCaps x (S k)) (S k) (F k) :=
  isIsland_of hU (W.walk.single k) (W.island k)

section
variable (hU : RaySystem x T) (W : IslandWalk x T m S F) (R : IsRingOf (orthGraph x) T m S F r w) (P : PositiveRing x m r e)
include hU W R P

/-- From time `k` to `k+1` the ring ray at the place `-2k-1` is exchanged for the one at `-2k`. -/
lemma step_at (k : ZMod m) : r (-2 * k - 1) ∈ S k ∧ r (-2 * k) ∉ S k ∧ S (k + 1) = insert (r (-2 * k)) (S k \ {r (-2 * k - 1)}) := by
  have m5 := R.five
  have hh := R.half
  have h1 : r (-2 * k - 1) ∈ S k := (R.window _ _).2 ⟨(m - 1) / 2 - 1, by omega, by
    rw [Nat.cast_sub (by omega)]; push_cast; linear_combination -hh⟩
  have h2 : r (-2 * k) ∉ S k := (W.walk.single k).miss.2 _ (by rw [R.missed]; simp)
  have h3 : r (-2 * k) ∈ S (k + 1) := (R.window _ _).2 ⟨0, by omega, by push_cast; ring⟩
  have h4 : r (-2 * k - 1) ∉ S (k + 1) := (W.walk.single (k + 1)).miss.2 _ (by
    rw [R.missed, show -2 * (k + 1) + 1 = -2 * k - 1 by ring]; simp)
  obtain ⟨u, hu, y, hy, e'⟩ := W.walk.step k
  have eu : r (-2 * k - 1) = u := by
    by_contra c; rw [e'] at h4; exact h4 (Set.mem_insert_of_mem _ ⟨h1, c⟩)
  have ey : r (-2 * k) = y := by
    rw [e'] at h3; exact (Set.mem_insert_iff.1 h3).resolve_right fun c => h2 c.1
  rw [eu, ey]; exact ⟨hu, hy, e'⟩

/-- **The touch test (2).**  The islands at times `k` and `k+1` exchange the ring rays at the places `i = -2k-1` and `i+1`.  They touch iff
`|z·(e i + e (i+1))| ≥ 1` for all rays that are selected at both times: the fixed ones, and the ring rays at `i+3, i+5, …, i+2h-1`. -/
theorem touch_test (hfix : ∀ a ∈ fixedSet S, ∀ i j, 0 < ⟪ray x a, e i⟫_ℝ * ⟪ray x a, e j⟫_ℝ) (k : ZMod m) :
    Touch (openCaps x (S k)) (openCaps x (S (k + 1))) ↔
      (∀ a ∈ fixedSet S, 1 ≤ |⟪ray x a, e (-2 * k - 1) + e (-2 * k)⟫_ℝ|) ∧
      ∀ s : ℕ, s + 1 < (m - 1) / 2 → 1 ≤ ⟪e (-2 * k - 1 + 3 + 2 * s), e (-2 * k - 1) + e (-2 * k)⟫_ℝ := by
  have m5 := R.five
  have hh := R.half
  obtain ⟨h1, h2, h3⟩ := step_at hU W R P k
  -- the common rays
  have com : ∀ z, z ∈ S k ∩ S (k + 1) ↔ z ∈ fixedSet S ∨ ∃ s : ℕ, s + 1 < (m - 1) / 2 ∧ z = r (-2 * k - 1 + 3 + 2 * s) := by
    intro z
    constructor
    · rintro ⟨a, b⟩
      by_cases c : ∃ i, z = r i
      · obtain ⟨i, rfl⟩ := c
        obtain ⟨s, hs, q⟩ := (R.window _ _).1 a
        refine .inr ⟨s, ?_, by rw [q]; congr 1; ring⟩
        by_contra d
        have : s = (m - 1) / 2 - 1 := by omega
        have : r i = r (-2 * k - 1) := by
          rw [q, this, Nat.cast_sub (by omega)]; congr 1; push_cast; linear_combination hh
        rw [h3] at b
        rcases b with b | b
        · exact h2 (b ▸ a)
        · exact b.2 this
      · push Not at c; exact .inl fun k' => R.fixed k z a c k'
    · rintro (h | ⟨s, hs, rfl⟩)
      · exact ⟨h k, h _⟩
      · exact ⟨(R.window _ _).2 ⟨s, by omega, by ring⟩, (R.window _ _).2 ⟨s + 1, hs, by push_cast; ring⟩⟩
  have pr : ∀ s : ℕ, s + 1 < (m - 1) / 2 → 0 < ⟪e (-2 * k - 1 + 3 + 2 * s), e (-2 * k - 1)⟫_ℝ ∧ 0 < ⟪e (-2 * k - 1 + 3 + 2 * s), e (-2 * k)⟫_ℝ := by
    intro s hs
    have c1 := cast_ne (m := m) (2 * s + 4) (by omega) (by omega)
    have c2 := cast_ne (m := m) (2 * s + 2) (by omega) (by omega)
    have c3 := cast_ne (m := m) (2 * s + 3) (by omega) (by omega)
    have c4 := cast_ne (m := m) (2 * s + 1) (by omega) (by omega)
    push_cast at c1 c2 c3 c4
    exact ⟨P.pos _ _ (fun q => c1 (by linear_combination -q)) fun q => c2 (by linear_combination q),
      P.pos _ _ (fun q => c3 (by linear_combination -q)) fun q => c4 (by linear_combination q)⟩
  have repz : ∀ (i : ZMod m) (v : E), |⟪ray x (r i), v⟫_ℝ| = |⟪e i, v⟫_ℝ| := fun i v => by rcases P.rep i with q | q <;> rw [q] <;> simp
  have T := touch_iff hU (W.isIsland hU k) (W.isIsland hU (k + 1)) h1 h3 (by
      have := (R.adj (-2 * k - 1) (-2 * k)).2 (.inl (by ring)); exact hU.adj this) (P.rep _) (P.rep _) (fun z hz => by
      rcases (com z).1 hz with h | ⟨s, hs, rfl⟩
      · exact hfix z h _ _
      · obtain ⟨a, b⟩ := pr s hs
        rcases P.rep (-2 * k - 1 + 3 + 2 * s) with q | q <;> rw [q] at a b
        · exact mul_pos a b
        · rw [inner_neg_left] at a b; nlinarith)
  rw [T]
  constructor
  · intro q
    refine ⟨fun a ha => q a ((com a).2 (.inl ha)), fun s hs => ?_⟩
    have := q _ ((com _).2 (.inr ⟨s, hs, rfl⟩))
    obtain ⟨a, b⟩ := pr s hs
    rwa [repz, abs_of_pos (by rw [inner_add_right]; linarith)] at this
  · rintro ⟨q1, q2⟩ z hz
    rcases (com z).1 hz with h | ⟨s, hs, rfl⟩
    · exact q1 z h
    · rw [repz]; exact (q2 s hs).trans (le_abs_self _)

/-- The scalar product of two ring rays three places apart. -/
lemma three_apart (i : ZMod m) : ⟪e i, e (i + 3)⟫_ℝ ^ 2 = (1 - ⟪e i, e (i + 2)⟫_ℝ ^ 2) * (1 - ⟪e (i + 1), e (i + 3)⟫_ℝ ^ 2) := by
  have f := frame_at hU W.walk R P (i + 1)
  have u : ∀ i, ⟪e i, e i⟫_ℝ = 1 := fun i => by rw [real_inner_self_eq_norm_sq, P.unit hU]; norm_num
  have z1 : ⟪e i, e (i + 1)⟫_ℝ = 0 := P.next i
  have z2 : ⟪e (i + 3), e (i + 2)⟫_ℝ = 0 := by rw [real_inner_comm, show i + 3 = i + 2 + 1 by ring]; exact P.next _
  rw [show i + 1 + 1 = i + 2 by ring] at f
  have e1 := f (e i) (e (i + 3))
  have e2 := f (e i) (e i)
  have e3 := f (e (i + 3)) (e (i + 3))
  rw [z1, z2] at e1
  rw [u, z1] at e2
  rw [u, z2] at e3
  rw [e1, real_inner_comm (e (i + 3)) (e (i + 1))]
  set A := ⟪e i, ray x (w (i + 1))⟫_ℝ
  set B := ⟪e (i + 3), ray x (w (i + 1))⟫_ℝ
  have a2 : A ^ 2 = 1 - ⟪e i, e (i + 2)⟫_ℝ ^ 2 := by linear_combination -e2
  have b2 : B ^ 2 = 1 - ⟪e (i + 3), e (i + 1)⟫_ℝ ^ 2 := by linear_combination -e3
  rw [← a2, ← b2]; ring

/-- All turns are strictly between 0 and 90 degrees. -/
lemma turn_cos (i : ZMod m) : 0 < ⟪e (i - 1), e (i + 1)⟫_ℝ ∧ ⟪e (i - 1), e (i + 1)⟫_ℝ < 1 := by
  have n1 := R.ne 1 (by norm_num) (by norm_num)
  have n2 := R.ne 2 (by norm_num) (by norm_num)
  have n3 := R.ne 3 (by norm_num) (by norm_num)
  push_cast at n1 n2 n3
  have h1 : 0 < ⟪e (i - 1), e (i + 1)⟫_ℝ := P.pos _ _ (fun q => n1 (by linear_combination q)) fun q => n3 (by linear_combination -q)
  refine ⟨h1, lt_of_not_ge fun h => ?_⟩
  have sq : ⟪ray x (r (i - 1)), ray x (r (i + 1))⟫_ℝ ^ 2 = ⟪e (i - 1), e (i + 1)⟫_ℝ ^ 2 := by
    rcases P.rep (i - 1) with q | q <;> rcases P.rep (i + 1) with q' | q' <;> rw [q, q'] <;> simp
  have : r (i - 1) = r (i + 1) := hU.eq_of (by rw [sq]; nlinarith)
  exact n2 (by linear_combination -R.inj this)

/-- The two inequalities at every place, if all consecutive islands touch. -/
lemma all_touch (hfix : ∀ a ∈ fixedSet S, ∀ i j, 0 < ⟪ray x a, e i⟫_ℝ * ⟪ray x a, e j⟫_ℝ)
    (ht : ∀ k, Touch (openCaps x (S k)) (openCaps x (S (k + 1)))) (i : ZMod m) :
    1 ≤ ⟪e (i + 3), e i + e (i + 1)⟫_ℝ ∧ 1 ≤ ⟪e (i - 2), e i + e (i + 1)⟫_ℝ := by
  have m5 := R.five
  have hh := R.half
  set H := (m - 1) / 2 with hH
  have t := ((touch_test hU W R P hfix ((H : ZMod m) * (i + 1))).1 (ht _)).2
  have e1 : -2 * ((H : ZMod m) * (i + 1)) = i + 1 := by linear_combination -(i + 1) * hh
  rw [e1] at t
  have t0 := t 0 (by omega)
  have t1 := t (H - 2) (by omega)
  rw [show i + 1 - 1 + 3 + 2 * ((0 : ℕ) : ZMod m) = i + 3 by push_cast; ring, show i + 1 - 1 = i by ring] at t0
  rw [show i + 1 - 1 + 3 + 2 * ((H - 2 : ℕ) : ZMod m) = i - 2 by rw [Nat.cast_sub (by omega)]; push_cast; linear_combination hh,
    show i + 1 - 1 = i by ring] at t1
  exact ⟨t0, t1⟩

omit hU W R P in
lemma tan_half_le {c s : ℝ} (h0 : 0 < c) (h1 : c < 1) (h : 1 - c ≤ √(1 - c ^ 2) * s) : Real.tan (Real.arccos c / 2) ≤ s := by
  have hc : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) h1.le
  have hs : Real.sin (Real.arccos c) = √(1 - c ^ 2) := Real.sin_arccos c
  have sp : 0 < √(1 - c ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h2 := Real.cos_sq (Real.arccos c / 2)
  have h3 := Real.sin_two_mul (Real.arccos c / 2)
  rw [show 2 * (Real.arccos c / 2) = Real.arccos c by ring] at h2 h3
  rw [hc] at h2
  rw [hs] at h3
  have c0 : Real.cos (Real.arccos c / 2) ≠ 0 := fun k => by rw [k] at h2; nlinarith
  have h4 := Real.sin_sq_add_cos_sq (Real.arccos c / 2)
  have : Real.tan (Real.arccos c / 2) * √(1 - c ^ 2) = 1 - c := by
    rw [Real.tan_eq_sin_div_cos, h3, div_mul_eq_mul_div, div_eq_iff c0]
    linear_combination 2 * Real.cos (Real.arccos c / 2) * (h4 - h2)
  refine le_of_mul_le_mul_right ?_ sp
  rw [this, mul_comm s]; exact h

/-- **The turn conditions (3).** -/
theorem turn_conditions (hfix : ∀ a ∈ fixedSet S, ∀ i j, 0 < ⟪ray x a, e i⟫_ℝ * ⟪ray x a, e j⟫_ℝ)
    (ht : ∀ k, Touch (openCaps x (S k)) (openCaps x (S (k + 1)))) (i : ZMod m) :
    Real.tan (turnAt e i / 2) ≤ Real.sin (turnAt e (i + 1)) ∧ Real.tan (turnAt e (i + 1) / 2) ≤ Real.sin (turnAt e i) := by
  have n2 := R.ne 2 (by norm_num) (by norm_num)
  have n4 := R.ne 4 (by norm_num) (by norm_num)
  push_cast at n2 n4
  -- the product of rays three places apart, with its sign
  have pr : ∀ i, ⟪e (i - 1), e (i + 2)⟫_ℝ = √(1 - ⟪e (i - 1), e (i + 1)⟫_ℝ ^ 2) * √(1 - ⟪e i, e (i + 2)⟫_ℝ ^ 2) := by
    intro i
    have h1 := three_apart hU W R P (i - 1)
    rw [show i - 1 + 3 = i + 2 by ring, show i - 1 + 2 = i + 1 by ring, show i - 1 + 1 = i by ring] at h1
    have c1 := turn_cos hU W R P i
    have p : 0 < ⟪e (i - 1), e (i + 2)⟫_ℝ := P.pos _ _ (fun q => n2 (by linear_combination q)) fun q => n4 (by linear_combination -q)
    rw [← Real.sqrt_mul (by nlinarith), ← h1, Real.sqrt_sq p.le]
  have c1 := turn_cos hU W R P i
  have c2 := turn_cos hU W R P (i + 1)
  rw [add_sub_cancel_right, show i + 1 + 1 = i + 2 by ring] at c2
  have q := pr i
  unfold turnAt
  rw [Real.sin_arccos, Real.sin_arccos, add_sub_cancel_right, show i + 1 + 1 = i + 2 by ring]
  constructor
  · -- `e (i-1)` against the pair `(i+1, i+2)`
    refine tan_half_le c1.1 c1.2 ?_
    have := (all_touch hU W R P hfix ht (i + 1)).2
    rw [show i + 1 - 2 = i - 1 by ring, show i + 1 + 1 = i + 2 by ring, inner_add_right, q] at this
    linarith
  · refine tan_half_le c2.1 c2.2 ?_
    have := (all_touch hU W R P hfix ht (i - 1)).1
    rw [show i - 1 + 3 = i + 2 by ring, show i - 1 + 1 = i by ring, inner_add_right, real_inner_comm (e (i - 1)) (e (i + 2)), q,
      real_inner_comm (e i) (e (i + 2))] at this
    rw [mul_comm]; linarith

end
end RingsOfTransfers
