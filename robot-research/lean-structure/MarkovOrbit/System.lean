import MarkovOrbit.Rays
/-! A minimal system in coordinates; its record; the three axes belong to it (section 1). -/
open EqualProducts
namespace MarkovOrbit

/-- A minimal system in coordinates, all of whose interior rays are signed Markov triples. -/
structure Sys {W : Type} (y : W → R3) : Prop where
  ne : ∀ v, y v ≠ 0
  npar : ∀ v w, v ≠ w → ∀ r : ℝ, ¬∀ i, y w i = r * y v i
  int : ∀ v, In (y v) → Mk (y v)
  uncol : ∀ c : Set W, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → dot (y v) (y w) ≠ 0) →
    ∃ u v w, dot (y u) (y v) = 0 ∧ dot (y u) (y w) = 0 ∧ dot (y v) (y w) = 0 ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c
  base : ∀ v, ∃ a b, dot (y v) (y a) = 0 ∧ dot (y v) (y b) = 0 ∧ dot (y a) (y b) = 0
  third : ∀ v a b, ∃ u, dot (y v) (y u) = 0 ∧ u ≠ a ∧ u ≠ b

/-- Ray `n` of the 133 is present. -/
def Pres {W : Type} (y : W → R3) (n : ℕ) : Prop := ∃ w, On (y w) n
/-- **The marks** of section 3: the ray `n` of `Z` is present and lies in a base with a ray of `H` and a ray of `W` that are present. -/
def Mark {W : Type} (y : W → R3) (n : ℕ) : Prop := (37 ≤ n ∧ n < 61 ∧ Pres y n) ∧
  ∃ h l, (61 ≤ h ∧ h < 85) ∧ 85 ≤ l ∧ Pres y h ∧ Pres y l ∧ od n h = true ∧ od n l = true ∧ od h l = true
/-- **The record** of the system. -/
def Rc {W : Type} (y : W → R3) (i : ℕ) : Prop := (i < 61 ∧ Pres y i) ∨ (61 ≤ i ∧ Mark y (i - 24))

/-! ### The kinds of bases -/

theorem flat {u v w : R3} {i j k : Fin 3} (d : D i j k) (hu : Pl i u) (hv : Pl i v) (_ : w j ≠ 0) (wk : w k ≠ 0)
    (a : dot u v = 0) (b : dot u w = 0) (c : dot v w = 0) : False := by
  rw [d.dot, hu.1] at a b; rw [d.dot, hv.1] at c
  exact flat3 (a := v j) (c := w j) (y := u k) (hv.2 k d.2.1.symm) wk (hu.2 j d.1.symm) (by linarith) (by linarith) (by linarith)

theorem no_base {u v w : R3} (hu : Mk u) (hv : Mk v) (hw : Mk w) (a : dot u v = 0) (b : dot u w = 0) (c : dot v w = 0) : False := by
  obtain ⟨m, r, h1, r0, e⟩ := hu; obtain ⟨n, s, h2, s0, f⟩ := hv; obtain ⟨p, t, h3, t0, g⟩ := hw
  rw [dot_cast e f] at a; rw [dot_cast e g] at b; rw [dot_cast f g] at c
  refine no_interior_base h1 h2 h3 ?_ ?_ ?_
  · exact_mod_cast (mul_eq_zero.1 a).resolve_left (mul_ne_zero r0 s0)
  · exact_mod_cast (mul_eq_zero.1 b).resolve_left (mul_ne_zero r0 t0)
  · exact_mod_cast (mul_eq_zero.1 c).resolve_left (mul_ne_zero s0 t0)

/-- **The kinds of bases**: the axes; an axis and two rays of its plane; a plane ray and two interior rays. -/
theorem base_kinds {u v w : R3} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (mu : In u → Mk u) (mv : In v → Mk v) (mw : In w → Mk w)
    (a : dot u v = 0) (b : dot u w = 0) (c : dot v w = 0) :
    (∃ i j k, D i j k ∧ Ax i u ∧ Ax j v ∧ Ax k w) ∨ ∃ i, (Ax i u ∧ Pl i v ∧ Pl i w) ∨ (Ax i v ∧ Pl i u ∧ Pl i w) ∨
      (Ax i w ∧ Pl i u ∧ Pl i v) ∨ (Pl i u ∧ In v ∧ In w) ∨ (Pl i v ∧ In u ∧ In w) ∨ (Pl i w ∧ In u ∧ In v) := by
  have a' := (dot_comm v u).trans a; have b' := (dot_comm w u).trans b; have c' := (dot_comm w v).trans c
  have aa : ∀ {p q : R3} {i j : Fin 3}, Ax i p → Ax j q → dot p q = 0 → i ≠ j := fun h h' e q => by
    subst q; exact ax_ax h h' e
  rcases kinds hu with ⟨i, ku⟩ | ⟨i, ku⟩ | ku <;> rcases kinds hv with ⟨j, kv⟩ | ⟨j, kv⟩ | kv <;> rcases kinds hw with ⟨k, kw⟩ | ⟨k, kw⟩ | kw
  · exact .inl ⟨i, j, k, ⟨aa ku kv a, aa ku kw b, aa kv kw c⟩, ku, kv, kw⟩
  · have h1 := pl_ax kw ku b'; have h2 := pl_ax kw kv c'; exact absurd (h1.trans h2.symm) (aa ku kv a)
  · exact absurd b' (in_ax kw ku)
  · have h1 := pl_ax kv ku a'; have h2 := pl_ax kv kw c; exact absurd (h1.trans h2.symm) (aa ku kw b)
  · have h1 := pl_ax kv ku a'; have h2 := pl_ax kw ku b'; subst h1; subst h2; exact .inr ⟨_, .inl ⟨ku, kv, kw⟩⟩
  · exact absurd b' (in_ax kw ku)
  · exact absurd a' (in_ax kv ku)
  · exact absurd a' (in_ax kv ku)
  · exact absurd a' (in_ax kv ku)
  · have h1 := pl_ax ku kv a; have h2 := pl_ax ku kw b; exact absurd (h1.trans h2.symm) (aa kv kw c)
  · have h1 := pl_ax ku kv a; have h2 := pl_ax kw kv c'; subst h1; subst h2; exact .inr ⟨_, .inr (.inl ⟨kv, ku, kw⟩)⟩
  · exact absurd c' (in_ax kw kv)
  · have h1 := pl_ax ku kw b; have h2 := pl_ax kv kw c; subst h1; subst h2; exact .inr ⟨_, .inr (.inr (.inl ⟨kw, ku, kv⟩))⟩
  · have h1 := pl_pl ku kv a; have h2 := pl_pl ku kw b; subst h1; subst h2
    obtain ⟨j, k, d⟩ := ex_D k
    exact (flat d ku kv (kw.2 j d.1.symm) (kw.2 k d.2.1.symm) a b c).elim
  · have h1 := pl_pl ku kv a; subst h1
    obtain ⟨j, k, d⟩ := ex_D j
    exact (flat d ku kv (kw j) (kw k) a b c).elim
  · exact absurd c (in_ax kv kw)
  · have h1 := pl_pl ku kw b; subst h1
    obtain ⟨j, k, d⟩ := ex_D k
    exact (flat d ku kw (kv j) (kv k) b a c').elim
  · exact .inr ⟨i, .inr (.inr (.inr (.inl ⟨ku, kv, kw⟩)))⟩
  · exact absurd a (in_ax ku kv)
  · exact absurd a (in_ax ku kv)
  · exact absurd a (in_ax ku kv)
  · exact absurd b (in_ax ku kw)
  · have h1 := pl_pl kv kw c; subst h1
    obtain ⟨j, k, d⟩ := ex_D k
    exact (flat d kv kw (ku j) (ku k) c a' b').elim
  · exact .inr ⟨j, .inr (.inr (.inr (.inr (.inl ⟨kv, ku, kw⟩))))⟩
  · exact absurd b (in_ax ku kw)
  · exact .inr ⟨k, .inr (.inr (.inr (.inr (.inr ⟨kw, ku, kv⟩))))⟩
  · exact (no_base (mu ku) (mv kv) (mw kw) a b c).elim

/-! ### The axes belong to the system -/

/-- In the closed octant, up to sign. -/
def Oct (v : R3) : Prop := ∀ i j, 0 ≤ v i * v j

theorem Oct.of {v : R3} {i j k : Fin 3} (d : D i j k) (a : 0 ≤ v i * v j) (b : 0 ≤ v i * v k) (c : 0 ≤ v j * v k) : Oct v := by
  intro p q
  rcases d.cov p with rfl | rfl | rfl <;> rcases d.cov q with rfl | rfl | rfl <;>
    first | exact mul_self_nonneg _ | assumption | rwa [mul_comm]

theorem oct_pair {v w : R3} (h : Oct v) (h' : Oct w) (e : dot v w = 0) (i : Fin 3) : v i * w i = 0 := by
  have p : ∀ i j, 0 ≤ (v i * w i) * (v j * w j) := fun i j => by
    rw [show (v i * w i) * (v j * w j) = (v i * v j) * (w i * w j) by ring]; exact mul_nonneg (h i j) (h' i j)
  obtain ⟨j, k, d⟩ := ex_D i
  rw [d.dot] at e
  have a := p i j; have b := p i k; have c := p j k
  generalize v i * w i = r at *; generalize v j * w j = s at *; generalize v k * w k = t at *
  have : r ^ 2 = 0 := by
    have : (r + s + t) ^ 2 = 0 := by rw [e]; ring
    nlinarith [sq_nonneg r, sq_nonneg s, sq_nonneg t]
  exact pow_eq_zero_iff (by norm_num) |>.1 this

theorem oct_plane {i : Fin 3} {v w : R3} (hv : Pl i v) (hw : Pl i w) (e : dot v w = 0) : Oct v ∨ Oct w := by
  obtain ⟨j, k, d⟩ := ex_D i
  rw [d.dot, hv.1] at e
  have z1 : ∀ x, 0 ≤ v i * x := fun x => by rw [hv.1, zero_mul]
  have z2 : ∀ x, 0 ≤ w i * x := fun x => by rw [hw.1, zero_mul]
  rcases le_total 0 (v j * v k) with q | q
  · exact .inl (.of d (z1 _) (z1 _) q)
  · refine .inr (.of d (z2 _) (z2 _) ?_)
    have h1 : (v j * v k) * (w j * w k) = -(v k * w k) ^ 2 := by linear_combination (v k * w k) * e
    have h2 : v j * v k < 0 := lt_of_le_of_ne q (mul_ne_zero (hv.2 j d.1.symm) (hv.2 k d.2.1.symm))
    by_contra n; push Not at n; nlinarith [mul_pos_of_neg_of_neg h2 n, sq_nonneg (v k * w k)]

theorem oct_side {i : Fin 3} {h u v : R3} (hh : Pl i h) (hu : In u) (hv : In v) (e1 : dot h u = 0) (e2 : dot h v = 0)
    (e3 : dot u v = 0) : Oct h ∨ Oct u ∨ Oct v := by
  obtain ⟨j, k, d⟩ := ex_D i
  rw [d.dot, hh.1] at e1 e2
  rw [d.dot] at e3
  have z1 : ∀ x, 0 ≤ h i * x := fun x => by rw [hh.1, zero_mul]
  rcases le_total 0 (h j * h k) with q | q
  · exact .inl (.of d (z1 _) (z1 _) q)
  have hk := hh.2 k d.2.1.symm
  have h2 : h j * h k < 0 := lt_of_le_of_ne q (mul_ne_zero (hh.2 j d.1.symm) hk)
  -- the coordinates `j`, `k` of `u` have the same sign, and those of `v`
  have key : ∀ {u : R3}, In u → h i * u i + h j * u j + h k * u k = 0 → 0 < u j * u k := by
    intro u hu e
    rw [hh.1] at e
    have a : (h j * h k) * (u j * u k) = -(h k * u k) ^ 2 := by linear_combination (h k * u k) * e
    have b : 0 < (h k * u k) ^ 2 := by have := mul_ne_zero hk (hu k); positivity
    by_contra n; push Not at n; nlinarith [mul_nonneg_of_nonpos_of_nonpos q n]
  have ku := key hu (by rw [hh.1]; exact e1); have kv := key hv (by rw [hh.1]; exact e2)
  -- `uᵢ vᵢ` and `uⱼ vⱼ` have different signs
  have s1 : 0 < (u j * v j) * (u k * v k) := by nlinarith [mul_pos ku kv]
  have s2 : (u i * v i) * (u j * v j) < 0 := by
    have t : u j * v j ≠ 0 := mul_ne_zero (hu j) (hv j)
    have : (u i * v i) * (u j * v j) = -((u j * v j) ^ 2 + (u j * v j) * (u k * v k)) := by linear_combination (u j * v j) * e3
    rw [this]; have : 0 < (u j * v j) ^ 2 := by positivity
    linarith
  have s3 : ∀ {u : R3}, In u → 0 < u j * u k → 0 ≤ u i * u j → Oct u := by
    intro u hu a b
    refine .of d b ?_ a.le
    by_contra n; push Not at n
    have : (u i * u j) * (u j * u k) = u j ^ 2 * (u i * u k) := by ring
    have h1 := mul_nonneg b a.le
    have h2 : 0 < u j ^ 2 := by have := hu j; positivity
    nlinarith
  rcases le_total 0 (u i * u j) with a | a
  · exact .inr (.inl (s3 hu ku a))
  · refine .inr (.inr (s3 hv kv ?_))
    by_contra n; push Not at n
    nlinarith [mul_nonneg_of_nonpos_of_nonpos a n.le]

theorem Sys.uncol' {W : Type} {y : W → R3} (S : Sys y) {c : Set W} (h : ∀ v ∈ c, ∀ w ∈ c, dot (y v) (y w) ≠ 0) :
    ∃ u v w, dot (y u) (y v) = 0 ∧ dot (y u) (y w) = 0 ∧ dot (y v) (y w) = 0 ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c :=
  S.uncol c fun v hv w hw _ => h v hv w hw

/-- **Section 1: the three axes belong to the system.** -/
theorem Sys.axes {W : Type} {y : W → R3} (S : Sys y) (i : Fin 3) : ∃ w, Ax i (y w) := by
  by_contra no
  push Not at no
  have two : ∀ {v : R3}, v ≠ 0 → (¬∃ i, Ax i v) → ∀ l, ∃ m, m ≠ l ∧ v m ≠ 0 := by
    intro v hv n l
    by_contra q; push Not at q
    apply n
    refine ⟨l, fun z => hv ?_, fun j hj => q j hj⟩
    ext j; by_cases e : j = l
    · rw [e]; exact z
    · exact q j e
  obtain ⟨u, v, w, a, b, c, n1, n2, n3⟩ := S.uncol' (c := {v | (¬∃ i, Ax i (y v)) ∧ Oct (y v)}) (by
    rintro v ⟨v1, v2⟩ w ⟨w1, w2⟩ e
    have z := oct_pair v2 w2 e
    obtain ⟨l, -, hl⟩ := two (S.ne v) v1 0
    obtain ⟨m, ml, hm⟩ := two (S.ne v) v1 l
    have wl := (mul_eq_zero.1 (z l)).resolve_left hl
    have wm := (mul_eq_zero.1 (z m)).resolve_left hm
    obtain ⟨k, d⟩ := ex_D2 ml
    obtain ⟨r, rk, hr⟩ := two (S.ne w) w1 k
    rcases d.cov r with e | e | e
    · exact hr (e ▸ wm)
    · exact hr (e ▸ wl)
    · exact rk e)
  have pa : ∀ {v : R3} {i}, Pl i v → ¬∃ j, Ax j v := by
    rintro v i h ⟨j, h'⟩
    obtain ⟨k, l, d⟩ := ex_D i
    by_cases e : k = j
    · exact h.2 l d.2.1.symm (h'.2 l (e ▸ d.2.2.symm))
    · exact h.2 k d.1.symm (h'.2 k e)
  have ia : ∀ {v : R3}, In v → ¬∃ j, Ax j v := by
    rintro v h ⟨j, h'⟩
    obtain ⟨k, l, d⟩ := ex_D j
    exact h k (h'.2 k d.1.symm)
  have a' := (dot_comm (y v) (y u)).trans a; have b' := (dot_comm (y w) (y u)).trans b
  rcases base_kinds (S.ne u) (S.ne v) (S.ne w) (S.int u) (S.int v) (S.int w) a b c with ⟨p, q, r, d, h1, h2, h3⟩ |
      ⟨j, ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · rcases d.cov i with rfl | rfl | rfl
    exacts [no _ h1, no _ h2, no _ h3]
  · rcases oct_plane h2 h3 c with o | o
    exacts [n2 ⟨pa h2, o⟩, n3 ⟨pa h3, o⟩]
  · rcases oct_plane h2 h3 b with o | o
    exacts [n1 ⟨pa h2, o⟩, n3 ⟨pa h3, o⟩]
  · rcases oct_plane h2 h3 a with o | o
    exacts [n1 ⟨pa h2, o⟩, n2 ⟨pa h3, o⟩]
  · rcases oct_side h1 h2 h3 a b c with o | o | o
    exacts [n1 ⟨pa h1, o⟩, n2 ⟨ia h2, o⟩, n3 ⟨ia h3, o⟩]
  · rcases oct_side h1 h2 h3 a' c b with o | o | o
    exacts [n2 ⟨pa h1, o⟩, n1 ⟨ia h2, o⟩, n3 ⟨ia h3, o⟩]
  · rcases oct_side h1 h2 h3 b' ((dot_comm (y w) (y v)).trans c) a with o | o | o
    exacts [n3 ⟨pa h1, o⟩, n1 ⟨ia h2, o⟩, n2 ⟨ia h3, o⟩]

theorem Sys.rc_axes {W : Type} {y : W → R3} (S : Sys y) {i : ℕ} (h : i < 3) : Rc y i := by
  obtain ⟨w, hw⟩ := S.axes ⟨i, h⟩
  exact .inl ⟨by omega, w, on_axis hw⟩

end MarkovOrbit
