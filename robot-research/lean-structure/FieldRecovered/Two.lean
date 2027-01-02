import EveryDeletion.Main

/-! # Two placements in coordinates

`Co G F a`: the graph `G` is placed in the space by unit vectors with coordinates `a v 0, a v 1, a v 2`, with the base `F` on the axes.  `Two G F S a b`: two placements of the same labelled
graph, in which the squared cosines between rays of `S` agree; `G` has no colouring, `S` is independent and meets every base except `F`, and every ray of `F` has two neighbours in `S`. -/

open scoped InnerProductSpace
open TriangleRules OneFailure

namespace FieldRecovered

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- The inner product in coordinates. -/
def dt (p q : Fin 3 → ℝ) : ℝ := p 0 * q 0 + p 1 * q 1 + p 2 * q 2

/-- A placement of `G` in coordinates, `F` on the axes. -/
structure Co (G : SimpleGraph V) (F : Fin 3 → V) (a : V → Fin 3 → ℝ) : Prop where
  unit : ∀ v, dt (a v) (a v) = 1
  adj : ∀ v w, v ≠ w → (G.Adj v w ↔ dt (a v) (a w) = 0)
  line : ∀ v w, v ≠ w → ∀ r : ℝ, ¬∀ i, a w i = r * a v i
  ax : ∀ i j, j ≠ i → a (F i) j = 0

structure Two (G : SimpleGraph V) (F : Fin 3 → V) (S : Set V) (a b : V → Fin 3 → ℝ) : Prop where
  A : Co G F a
  B : Co G F b
  nc : NoColouring G
  fail : IsOneFailure G S F
  sq : ∀ v ∈ S, ∀ w ∈ S, dt (b v) (b w) ^ 2 = dt (a v) (a w) ^ 2
  two : ∀ i, ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ G.Adj (F i) s ∧ G.Adj (F i) t

theorem sum3 (f : Fin 3 → ℝ) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : f 0 + f 1 + f 2 = f i + f j + f k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl ij | exact absurd rfl ik | exact absurd rfl jk | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> try ring)

theorem dt3 (p q : Fin 3 → ℝ) {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : dt p q = p i * q i + p j * q j + p k * q k := sum3 (fun m => p m * q m) ij ik jk

theorem all3 {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ∀ m, m = i ∨ m = j ∨ m = k := by revert i j k; decide

theorem third3 : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide

theorem dt_comm (p q : Fin 3 → ℝ) : dt p q = dt q p := by unfold dt; ring

section co
variable (A : Co G F a)
include A

theorem Co.axis (i : Fin 3) : a (F i) i ^ 2 = 1 := by
  obtain ⟨j, k, ij, ik, jk, -⟩ := SignField.others i
  have := A.unit (F i)
  rw [dt3 _ _ ij ik jk, A.ax i j ij.symm, A.ax i k ik.symm] at this
  linarith

theorem Co.axis_ne (i : Fin 3) : a (F i) i ≠ 0 := fun k => by have := A.axis i; rw [k] at this; norm_num at this

theorem Co.dot_axis (i : Fin 3) (v : V) : dt (a (F i)) (a v) = a (F i) i * a v i := by
  obtain ⟨j, k, ij, ik, jk, -⟩ := SignField.others i
  rw [dt3 _ _ ij ik jk, A.ax i j ij.symm, A.ax i k ik.symm]; ring

theorem Co.adjF {i : Fin 3} {v : V} (n : F i ≠ v) : G.Adj (F i) v ↔ a v i = 0 := by
  rw [A.adj _ _ n, A.dot_axis, mul_eq_zero, or_iff_right (A.axis_ne i)]

theorem Co.zero_of {i : Fin 3} {v : V} (h : G.Adj (F i) v) : a v i = 0 := (A.adjF h.ne).1 h

/-- Two vectors in a coordinate plane with proportional coordinates are one ray. -/
theorem Co.para {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) {s t : V} (hs : a s i = 0) (ht : a t i = 0) (e : a s j * a t k = a s k * a t j) : s = t := by
  by_contra n
  have u := A.unit s
  rw [dt3 _ _ ij ik jk, hs] at u
  refine A.line s t n (a s j * a t j + a s k * a t k) fun m => ?_
  rcases all3 ij ik jk m with rfl | rfl | rfl
  · rw [hs, ht]; ring
  · linear_combination (-a t m) * u - a s k * e
  · linear_combination (-a t m) * u + a s j * e

end co

section two
variable (T : Two G F S a b)
include T

theorem Two.out {s : V} (hs : s ∈ S) (i : Fin 3) : F i ≠ s := fun e => T.fail.out i (e ▸ hs)

theorem Two.symm : Two G F S b a := ⟨T.B, T.A, T.nc, T.fail, fun v hv w hw => (T.sq v hv w hw).symm, T.two⟩

/-- A member of `S` is in at most one coordinate plane. -/
theorem Two.side {s : V} (hs : s ∈ S) {i j : Fin 3} (ij : i ≠ j) (h : a s i = 0) : a s j ≠ 0 := fun h' => by
  obtain ⟨k, ik, jk⟩ := third3 i j ij
  refine T.A.line (F k) s (T.out hs k) (a s k / a (F k) k) fun m => ?_
  rcases all3 ij ik jk m with rfl | rfl | rfl
  · rw [h, T.A.ax k m ik, mul_zero]
  · rw [h', T.A.ax k m jk, mul_zero]
  · rw [div_mul_cancel₀ _ (T.A.axis_ne m)]

theorem Two.zero {s : V} (hs : s ∈ S) (i : Fin 3) : b s i = 0 ↔ a s i = 0 := by
  rw [← T.A.adjF (T.out hs i), ← T.B.adjF (T.out hs i)]

theorem Two.free {s t : V} (hs : s ∈ S) (ht : t ∈ S) : dt (a s) (a t) ≠ 0 := fun h => by
  by_cases e : s = t
  · subst e; rw [T.A.unit] at h; exact one_ne_zero h
  · exact T.fail.indep s hs t ht ((T.A.adj s t e).2 h)

/-- Two blockers of each axis. -/
theorem Two.pair (i : Fin 3) : ∃ s ∈ S, ∃ t ∈ S, s ≠ t ∧ a s i = 0 ∧ a t i = 0 := by
  obtain ⟨s, hs, t, ht, n, h1, h2⟩ := T.two i
  exact ⟨s, hs, t, ht, n, T.A.zero_of h1, T.A.zero_of h2⟩

/-- Another choice of the directions of the axes in the second placement. -/
theorem Two.flip (d : Fin 3 → ℝ) (hd : ∀ i, d i ^ 2 = 1) : Two G F S a fun v i => d i * b v i := by
  have e : ∀ v w, dt (fun i => d i * b v i) (fun i => d i * b w i) = dt (b v) (b w) := fun v w => by
    unfold dt; linear_combination (b v 0 * b w 0) * hd 0 + (b v 1 * b w 1) * hd 1 + (b v 2 * b w 2) * hd 2
  refine ⟨T.A, ⟨fun v => by rw [e]; exact T.B.unit v, fun v w n => by rw [e]; exact T.B.adj v w n, fun v w n r h => T.B.line v w n r fun i => ?_, fun i j ij => by rw [T.B.ax i j ij, mul_zero]⟩,
    T.nc, T.fail, fun v hv w hw => by rw [e]; exact T.sq v hv w hw, T.two⟩
  linear_combination (d i) * h i - (b w i - r * b v i) * hd i

end two

/-- The next coordinate comes first. -/
theorem dt_cyc (p q : Fin 3 → ℝ) : dt (fun i => p (i + 1)) (fun i => q (i + 1)) = dt p q := by
  show p 1 * q 1 + p 2 * q 2 + p 0 * q 0 = _; unfold dt; ring

theorem Co.cyc (A : Co G F a) : Co G (fun i => F (i + 1)) fun v i => a v (i + 1) :=
  ⟨fun v => by rw [dt_cyc]; exact A.unit v, fun v w n => by rw [dt_cyc]; exact A.adj v w n, fun v w n r h => A.line v w n r fun i => by
    have := h (i + 2); rwa [show i + 2 + 1 = i from (by decide : ∀ i : Fin 3, i + 2 + 1 = i) i] at this, fun i j ij => A.ax _ _ fun k => ij (add_right_cancel k)⟩

theorem Two.cyc (T : Two G F S a b) : Two G (fun i => F (i + 1)) S (fun v i => a v (i + 1)) fun v i => b v (i + 1) := by
  refine ⟨T.A.cyc, T.B.cyc, T.nc, ⟨fun i j ij => T.fail.base _ _ fun k => ij (add_right_cancel k), T.fail.indep, fun i => T.fail.out _, fun p q r h => ?_⟩,
    fun v hv w hw => by rw [dt_cyc, dt_cyc]; exact T.sq v hv w hw, fun i => T.two _⟩
  rcases T.fail.met p q r h with k | k | k | k
  exacts [Or.inl k, Or.inr (Or.inl k), Or.inr (Or.inr (Or.inl k)), Or.inr (Or.inr (Or.inr fun i => k _))]

/-! ### Octants -/

/-- The point with given coordinates. -/
noncomputable def vec (c : Fin 3 → ℝ) : E := WithLp.toLp 2 c

theorem inner_vec (c d : Fin 3 → ℝ) : ⟪vec c, vec d⟫_ℝ = dt c d := by
  simp [vec, dt, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem isKS (A : Co G F a) (nc : NoColouring G) : IsKS (fun v => vec (a v)) ∧ orthGraph (fun v => vec (a v)) = G := by
  have e : orthGraph (fun v => vec (a v)) = G := by
    ext v w; rw [orthGraph_adj, inner_vec]
    exact ⟨fun h => (A.adj v w h.1).2 h.2, fun h => ⟨h.ne, (A.adj v w h.ne).1 h⟩⟩
  have n0 : ∀ v, vec (a v) ≠ 0 := fun v k => by
    have := A.unit v; rw [← inner_vec, k, inner_zero_left] at this; exact zero_ne_one this
  refine ⟨⟨n0, fun v w n r k => A.line v w n r fun i => by simpa [vec] using congrArg (fun p : E => p i) k, fun c hc => ?_⟩, e⟩
  obtain ⟨p, q, r, hb, hp, hq, hr⟩ := nc c fun v hv w hw h => hc v hv w hw h.ne (by rw [inner_vec]; exact (A.adj v w h.ne).1 h)
  refine ⟨p, q, r, hb.1.ne, hb.2.1.ne, hb.2.2.ne, ?_, ?_, ?_, hp, hq, hr⟩ <;> rw [inner_vec]
  exacts [(A.adj _ _ hb.1.ne).1 hb.1, (A.adj _ _ hb.2.1.ne).1 hb.2.1, (A.adj _ _ hb.2.2.ne).1 hb.2.2]

/-- **The octants of another frame** (064i section 2): if every member of `S` is in exactly one coordinate plane of an orthonormal frame, then all rays of `F` are on its axes. -/
theorem frame_is_base (A : Co G F a) (nc : NoColouring G) (fail : IsOneFailure G S F) {e : Fin 3 → E} (he : Orthonormal ℝ e) (hp : ∀ v ∈ S, ∃ i, SignField.Side (fun m => ⟪e m, vec (a v)⟫_ℝ) i)
    (i : Fin 3) : ∃ m, ∀ n, n ≠ m → ⟪e n, vec (a (F i))⟫_ℝ = 0 := by
  obtain ⟨hx, eG⟩ := isKS A nc
  obtain ⟨e', fl, nn⟩ := SignField.exists_flip (fun v => vec (a v)) e (F i)
  by_cases ps : SignField.Pos (SignField.coord (fun v => vec (a v)) e' (F i))
  · exfalso
    obtain ⟨p, q, r, hb, ⟨np, nq, nr⟩, ns⟩ := SignField.octant_misses hx (fl.orthonormal he)
    have out : ∀ w, (w = p ∨ w = q ∨ w = r) → w ∉ S := fun w hw hS => by
      obtain ⟨m, hm⟩ := hp w hS
      exact ns w hw m (fl.side w m hm)
    rw [eG] at hb
    rcases fail.met p q r hb with k | k | k | k
    · exact out p (Or.inl rfl) k
    · exact out q (Or.inr (Or.inl rfl)) k
    · exact out r (Or.inr (Or.inr rfl)) k
    · rcases k i with k | k | k
      exacts [np (k ▸ ps), nq (k ▸ ps), nr (k ▸ ps)]
  · obtain ⟨m, hm⟩ := SignField.onAxis_of nn ps
    exact ⟨m, fun n hn => (fl.zero (F i) n).1 (hm n hn)⟩

/-- **One interior** (064p section 1): if `t` is the only interior member of `S`, then some blocker of the axis 0 has the sign of `t` in this plane. -/
theorem one_interior (T : Two G F S a b) {t : V} (ht : t ∈ S) (int : ∀ i, a t i ≠ 0) (only : ∀ s ∈ S, (∀ i, a s i ≠ 0) → s = t) :
    ∃ s ∈ S, a s 0 = 0 ∧ 0 < (a s 1 * a s 2) * (a t 1 * a t 2) := by
  by_contra no
  push Not at no
  obtain ⟨hx, eG⟩ := isKS T.A T.nc
  -- the closed octant of `t`, without the plane of the axis 0
  let d : Fin 3 → ℝ := fun i => if 0 < a t i then 1 else -1
  have d2 : ∀ i, d i ^ 2 = 1 := fun i => by simp only [d]; split_ifs <;> norm_num
  have dp : ∀ i, 0 < d i * a t i := fun i => by
    simp only [d]; split_ifs with k
    · rw [one_mul]; exact k
    · have := lt_of_le_of_ne (not_lt.1 k) (int i); linarith
  have dn : ∀ i, d i ≠ 0 := fun i k => by have := d2 i; rw [k] at this; norm_num at this
  let c : V → Fin 3 → ℝ := fun v i => d i * a v i
  have dc : ∀ v w, ∑ i, c v i * c w i = dt (a v) (a w) := fun v w => by
    rw [Fin.sum_univ_three]; simp only [c, dt]
    linear_combination (a v 0 * a w 0) * d2 0 + (a v 1 * a w 1) * d2 1 + (a v 2 * a w 2) * d2 2
  have c0 : ∀ v i, c v i = 0 ↔ a v i = 0 := fun v i => by simp only [c]; rw [mul_eq_zero, or_iff_right (dn i)]
  have cn : ∀ v, ∃ m, c v m ≠ 0 := fun v => by
    by_contra k; push Not at k
    have := dc v v; rw [T.A.unit] at this; simp [k] at this
  let P : Set V := {v | SignField.Pos (c v) ∧ c v 0 ≠ 0} ∪ {F 0}
  have hP : ∀ v ∈ P, ∀ w ∈ P, ¬G.Adj v w := by
    rintro v (⟨v1, v2⟩ | rfl) w (⟨w1, w2⟩ | rfl) k
    · exact v1.oblique w1 (by rw [dc]; exact (T.A.adj _ _ k.ne).1 k)
    · exact v2 ((c0 _ _).2 (T.A.zero_of k.symm))
    · exact w2 ((c0 _ _).2 (T.A.zero_of k))
    · exact k.ne rfl
  obtain ⟨p, q, r, hb, hp, hq, hr⟩ := T.nc P hP
  have sq : OneCut.NoSquare G := eG ▸ OneFailure.square_of_ks hx
  -- a base with a member `s` of `S` is hit
  have go : ∀ {s p q : V}, Base G s p q → s ∈ S → s ∉ P → p ∉ P → q ∉ P → False := by
    intro s p q hb hs ns np nq
    have o1 := (T.A.adj _ _ hb.1.ne).1 hb.1; have o2 := (T.A.adj _ _ hb.2.1.ne).1 hb.2.1; have o3 := (T.A.adj _ _ hb.2.2.ne).1 hb.2.2
    by_cases i : ∀ i, a s i ≠ 0
    · obtain rfl := only s hs i
      refine ns (Or.inl ⟨⟨⟨0, 1, by decide, (dp 0).ne', (dp 1).ne'⟩, fun i j => (mul_pos (dp i) (dp j)).le⟩, (dp 0).ne'⟩)
    push Not at i
    obtain ⟨i, hi⟩ := i
    have sd : SignField.Side (c s) i := ⟨(c0 _ _).2 hi, fun j hj k => T.side hs hj.symm hi ((c0 _ _).1 k)⟩
    have hit := SignField.hit sd (by rw [dc]; exact o1) (by rw [dc]; exact o2) (by rw [dc]; exact o3) (cn p) (cn q)
    -- a member of the octant in the plane of the axis 0
    have inplane : ∀ w, w ∉ P → SignField.Pos (c w) → a w 0 = 0 := fun w nw pw => by
      by_contra k; exact nw (Or.inl ⟨pw, fun z => k ((c0 _ _).1 z)⟩)
    have fin : ∀ {p q : V}, Base G s p q → p ∉ P → q ∉ P → SignField.Pos (c p) → False := fun {p q} hb np nq pp => by
      have p0 := inplane p np pp
      have pF : F 0 ≠ p := fun k => np (Or.inr k.symm)
      have qF : F 0 ≠ q := fun k => nq (Or.inr k.symm)
      have a2 := (T.A.adjF pF).2 p0
      by_cases i0 : i = 0
      · subst i0
        have a1 := (T.A.adjF (T.out hs 0)).2 hi
        exact sq (F 0) s q p qF hb.1.ne a1 hb.2.1 hb.2.2.symm a2.symm
      · rcases SignField.side_or_axis ((c0 _ _).2 p0) with k | ⟨l, -, hl⟩
        · exact i0 (sd.same k (by rw [dc]; exact (T.A.adj _ _ hb.1.ne).1 hb.1))
        · obtain ⟨⟨m, n, mn, hm, hn⟩, -⟩ := pp
          exact mn ((by_contra fun k => hm (hl m k) : m = l).trans (by_contra fun k => hn (hl n k) : n = l).symm)
    rcases hit with k | k | k
    · have s0 := inplane s ns k
      have n := no s hs s0
      have h1 := T.side hs (by decide : (0 : Fin 3) ≠ 1) s0; have h2 := T.side hs (by decide : (0 : Fin 3) ≠ 2) s0
      have h3 : 0 ≤ c s 1 * c s 2 := k.2 1 2
      have h4 := mul_pos (dp 1) (dp 2)
      have h5 := mul_nonneg h3 h4.le
      have e : c s 1 * c s 2 * (d 1 * a t 1 * (d 2 * a t 2)) = (a s 1 * a s 2) * (a t 1 * a t 2) := by
        simp only [c]; linear_combination (a s 1 * a s 2 * (a t 1 * a t 2)) * ((d 2) ^ 2 * d2 1 + d2 2)
      rw [e] at h5
      exact mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero (int 1) (int 2)) (le_antisymm n h5)
    · exact fin hb np nq k
    · exact fin ⟨hb.2.1, hb.1, hb.2.2.symm⟩ nq np k
  rcases T.fail.met p q r hb with k | k | k | k
  · exact go hb k hp hq hr
  · exact go ⟨hb.1.symm, hb.2.2, hb.2.1⟩ k hq hp hr
  · exact go ⟨hb.2.1.symm, hb.2.2.symm, hb.1⟩ k hr hp hq
  · rcases k 0 with k | k | k
    exacts [hp (Or.inr k.symm), hq (Or.inr k.symm), hr (Or.inr k.symm)]

end FieldRecovered
