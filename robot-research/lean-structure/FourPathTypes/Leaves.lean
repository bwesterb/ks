import FourSignPaths.Cases
import FourPathTypes.Mid

/-! # The two leaves of an untyped side (math-model 107s, section 1) -/

open OneFailure FieldRecovered
open scoped Classical

namespace MissingSignPaths

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- Parseval for three orthonormal vectors. -/
theorem parse {s y z : Fin 3 → ℝ} (s1 : dt s s = 1) (y1 : dt y y = 1) (z1 : dt z z = 1) (sy : dt s y = 0) (sz : dt s z = 0) (yz : dt y z = 0) (t u : Fin 3 → ℝ) :
    dt t u = dt t s * dt u s + dt t y * dt u y + dt t z * dt u z := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![s, y, z]
  unfold dt at *
  have h : M * M.transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.transpose_apply] <;> linarith
  have h' : M.transpose * M = 1 := mul_eq_one_comm.1 h
  have e : ∀ i j, s i * s j + y i * y j + z i * z j = if i = j then 1 else 0 := fun i j => by
    have := congrFun (congrFun h' i) j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at this
    simpa [M, Matrix.transpose_apply] using this
  have e00 := e 0 0; have e11 := e 1 1; have e22 := e 2 2; have e01 := e 0 1; have e02 := e 0 2; have e12 := e 1 2
  simp only [if_true, Fin.reduceEq, if_false] at e00 e11 e22 e01 e02 e12
  linear_combination (-(t 0 * u 0)) * e00 - (t 1 * u 1) * e11 - (t 2 * u 2) * e22 - (t 0 * u 1 + t 1 * u 0) * e01 - (t 0 * u 2 + t 2 * u 0) * e02 - (t 1 * u 2 + t 2 * u 1) * e12

section
variable (P : Pl G F S a b)
include P

/-- **Equation (1)**: contacts of the two leaves with interiors of the type without the plane of the side. -/
theorem Pl.leaves_eq {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {s y z t u : V} (hs : s ∈ S) (s0 : a s m = 0) (hb : Base G s y z) (ht : Ty a b m t) (hu : Ty a b m u) (yt : G.Adj y t) (zu : G.Adj z u) :
    a t k * a u l + a t l * a u k = 0 ∧ a s l ^ 2 * (a t k * a u k) + a s k ^ 2 * (a t l * a u l) + a t m * a u m = 0 := by
  have gen : ∀ {c : V → Fin 3 → ℝ}, Co G F c → dt (c t) (c u) = dt (c t) (c s) * dt (c u) (c s) := fun {c} A => by
    have h := parse (A.unit s) (A.unit y) (A.unit z) ((A.adj _ _ hb.1.ne).1 hb.1) ((A.adj _ _ hb.2.1.ne).1 hb.2.1) ((A.adj _ _ hb.2.2.ne).1 hb.2.2) (c t) (c u)
    rw [(A.adj _ _ yt.symm.ne).1 yt.symm, (A.adj _ _ zu.symm.ne).1 zu.symm] at h
    linarith
  have ea := gen P.T.A; have eb := gen P.T.B
  have tz := P.turn s hs m s0 k km
  obtain ⟨r, hr⟩ := tz; obtain ⟨r1, h1⟩ := ht; obtain ⟨r2, h2⟩ := hu
  have q := Ty.factor P.T.A P.T.B ⟨r, hr⟩ hr; have q1 := Ty.factor P.T.A P.T.B ⟨r1, h1⟩ h1; have q2 := Ty.factor P.T.A P.T.B ⟨r2, h2⟩ h2
  rw [dt3 _ _ lk lm km, dt3 _ _ lk lm km, dt3 _ _ lk lm km] at ea eb
  rw [hr l, hr k, hr m, h1 l, h1 k, h1 m, h2 l, h2 k, h2 m, fl_self, fl_self, fl_ne lk, fl_ne lm, fl_ne km, fl_ne km.symm, s0] at eb
  rw [s0] at ea
  have ns := mul_ne_zero (P.T.side hs lm.symm s0) (P.T.side hs km.symm s0)
  have us := P.T.A.unit s
  rw [dt3 _ _ lk lm km, s0] at us
  have n12 : r1 * r2 ≠ 0 := fun h => by
    have : (r1 * r2) ^ 2 = 1 := by rw [mul_pow, q1, q2]; norm_num
    rw [h] at this; norm_num at this
  have eb' : a t l * a u l + a t k * a u k + a t m * a u m = (a t l * a s l - a t k * a s k) * (a u l * a s l - a u k * a s k) := by
    refine mul_left_cancel₀ n12 ?_
    linear_combination eb + (r1 * r2 * (a t l * a s l - a t k * a s k) * (a u l * a s l - a u k * a s k)) * q
  have cr : a t k * a u l + a t l * a u k = 0 := by
    have : a s l * a s k * (a t k * a u l + a t l * a u k) = 0 := by linear_combination (eb' - ea) / 2
    exact (mul_eq_zero.1 this).resolve_left ns
  exact ⟨cr, by linear_combination ea + (a s l * a s k) * cr + (a t l * a u l + a t k * a u k) * us⟩

/-- **Contacts of the two leaves have opposite signs.** -/
theorem Pl.leaves_sign {m : Fin 3} {s y z t u : V} (hs : s ∈ S) (s0 : a s m = 0) (hb : Base G s y z) (it : Int a t) (iu : Int a u) (ht : Ty a b m t) (hu : Ty a b m u) (yt : G.Adj y t) (zu : G.Adj z u) :
    Sg a m t ↔ ¬Sg a m u := by
  have c := (by decide : ∀ m : Fin 3, m + 1 ≠ m + 2 ∧ m + 1 ≠ m ∧ m + 2 ≠ m) m
  have e := (P.leaves_eq c.1 c.2.1 c.2.2 hs s0 hb ht hu yt zu).1
  unfold Sg
  have n1 := mul_ne_zero (it (m + 1)) (it (m + 2)); have n2 := mul_ne_zero (iu (m + 1)) (iu (m + 2))
  have neg : a t (m + 1) * a t (m + 2) * (a u (m + 1) * a u (m + 2)) < 0 := by
    have : a t (m + 1) * a t (m + 2) * (a u (m + 1) * a u (m + 2)) = -(a t (m + 1) * a u (m + 2)) ^ 2 := by linear_combination (a t (m + 1) * a u (m + 2)) * e
    rw [this, neg_lt_zero]
    exact sq_pos_of_ne_zero (mul_ne_zero (it _) (iu _))
  constructor
  · intro h h'; exact absurd neg (not_lt.2 (mul_pos h h').le)
  · intro h
    have h := lt_of_le_of_ne (not_lt.1 h) n2
    by_contra h'
    have h' := lt_of_le_of_ne (not_lt.1 h') n1
    exact absurd neg (not_lt.2 (mul_pos_of_neg_of_neg h' h).le)

/-- **If both contacts are in the outward choice at a small slot**, the blocker of the side has a small ratio. -/
theorem Pl.leaves_small [Fintype V] {l k m : Fin 3} (lk : l ≠ k) (lm : l ≠ m) (km : k ≠ m) {s y z : V} {q t u : Ints a} (hs : s ∈ S) (s0 : a s m = 0) (hb : Base G s y z) (tq : Ty a b m q.1) (le : |ra a m k q.1| ≤ 1)
    (ht : Out G S a q l t) (hu : Out G S a q l u) (yt : G.Adj y t.1) (zu : G.Adj z u.1) : a s l ^ 2 < a s k ^ 2 := by
  have tt := P.reach_ty ht.reach tq; have tu := P.reach_ty hu.reach tq
  obtain ⟨e1, e2⟩ := P.leaves_eq lk lm km hs s0 hb tt tu yt zu
  have nt := t.2 m; have nu := u.2 m
  have f1 : ra a m k t.1 * ra a m l u.1 + ra a m l t.1 * ra a m k u.1 = 0 := by unfold ra; field_simp; linear_combination e1
  have f2 : a s l ^ 2 * (ra a m k t.1 * ra a m k u.1) + a s k ^ 2 * (ra a m l t.1 * ra a m l u.1) + 1 = 0 := by unfold ra; field_simp; linear_combination e2
  have D := P.out_D lk lm km tq ht
  have n1 := ra_ne (m := m) (j := k) t.2; have n2 := ra_ne (m := m) (j := l) t.2; have n3 := ra_ne (m := m) (j := k) u.2
  have ne : t ≠ u := fun e => by
    rw [← e] at f1
    have : ra a m k t.1 * ra a m l t.1 = 0 := by linarith
    exact mul_ne_zero n1 n2 this
  -- the same sign of the coordinate of the slot
  have pos : 0 < ra a m k t.1 * ra a m k u.1 := by
    obtain ⟨y', z', p, hp, r0, cov⟩ := P.cover q
    obtain ⟨n, hn, e⟩ := cov q (.refl _); obtain ⟨i, hi, ei⟩ := cov t ht.reach; obtain ⟨j, hj, ej⟩ := cov u hu.reach
    have ty := P.reach_ty r0 tq
    have ii : i ≠ j := fun q => ne (by rw [← ei, ← ej, q])
    obtain ⟨j1, k1, jk1, jm1, km1, first⟩ := P.exists_planes ty p (by omega)
    have A := P.path_alt jk1 jm1 km1 p hp ty fun _ => first
    have ab : |ra a m k t.1| * |ra a m l u.1| = |ra a m k u.1| * |ra a m l t.1| := by
      rw [← abs_mul, ← abs_mul, show ra a m k t.1 * ra a m l u.1 = -(ra a m k u.1 * ra a m l t.1) by linarith, abs_neg]
    have ab' : |ra a m l t.1| * |ra a m k u.1| = |ra a m l u.1| * |ra a m k t.1| := by linarith
    have c : ∀ l k m j1 k1 : Fin 3, l ≠ k → l ≠ m → k ≠ m → j1 ≠ k1 → j1 ≠ m → k1 ≠ m → (j1 = k ∧ k1 = l) ∨ (j1 = l ∧ k1 = k) := by decide
    rcases c l k m j1 k1 lk lm km jk1 jm1 km1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases Nat.lt_or_gt_of_ne ii with o | o
      · have := (Alt.mid A hi hj hn o (by simp only [ei, ej]; exact ab)).1 (by simp only [e]; exact le)
        simpa only [ei, ej, ra] using this
      · have := (Alt.mid A hj hi hn o (by simp only [ei, ej]; exact ab.symm)).1 (by simp only [e]; exact le)
        rw [mul_comm]; simpa only [ei, ej, ra] using this
    · rcases Nat.lt_or_gt_of_ne ii with o | o
      · have := (Alt.mid A hi hj hn o (by simp only [ei, ej]; exact ab')).2 (by simp only [e]; exact le)
        simpa only [ei, ej, ra] using this
      · have := (Alt.mid A hj hi hn o (by simp only [ei, ej]; exact ab'.symm)).2 (by simp only [e]; exact le)
        rw [mul_comm]; simpa only [ei, ej, ra] using this
  -- numbers
  have r1 : ra a m k q.1 ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) le
  have big : ra a m l t.1 ^ 2 < ra a m k t.1 ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right r1 (sq_nonneg (ra a m k t.1))]
  generalize ra a m k t.1 = x at *; generalize ra a m l t.1 = y at *; generalize ra a m k u.1 = X at *; generalize ra a m l u.1 = Y at *
  have e3 : a s l ^ 2 * x ^ 2 * (x * X) + x ^ 2 = a s k ^ 2 * y ^ 2 * (x * X) := by linear_combination x ^ 2 * f2 - (a s k ^ 2 * y * x) * f1
  have x2 := sq_pos_of_ne_zero n1
  have h1 : a s l ^ 2 * x ^ 2 < a s k ^ 2 * y ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ pos.le; linarith
  have h2 : a s k ^ 2 * y ^ 2 ≤ a s k ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left big.le (sq_nonneg _)
  exact lt_of_mul_lt_mul_right (h1.trans_le h2) x2.le

/-! ### Contacts of the leaves -/

/-- The other leaf is untyped too. -/
theorem Pl.un_other {l : Fin 3} {y z : Ints a} (u : Un a b y.1) (L : Lab G S a l y.1 z.1) : Un a b z.1 := fun m t => u m (P.lab_ty z.2 L.symm t).2

/-- The only plane contact of a leaf is its blocker. -/
theorem Pl.un_blocker {l : Fin 3} {s v : V} {y z : Ints a} (u : Un a b y.1) (hs : s ∈ S) (s0 : a s l = 0) (hb : Base G s y.1 z.1) (ax : ∀ j, v ≠ F j) {i : Fin 3} (v0 : a v i = 0) (h : G.Adj v y.1) : v = s := by
  obtain ⟨-, h'⟩ := P.un_plane y.2 u ⟨s, hs, s0, hb⟩ ax v0 h.symm
  exact P.thin hb.2.2.ne h.symm hb.1.symm h'.symm hb.2.1.symm

/-- All untyped interiors of its component are the two leaves. -/
theorem Pl.un_comp {l : Fin 3} {y z w : Ints a} (u : Un a b y.1) (L : Lab G S a l y.1 z.1) (r : (H G S a).Reachable y w) : w = y ∨ w = z := by
  rcases P.un_reach u r with e | ⟨i, hi⟩
  · exact Or.inl e
  · right
    obtain ⟨s, hs, s0, hb⟩ := hi
    obtain rfl := (P.un_plane y.2 u L (fun j => (P.T.out hs j).symm) s0 hb.1.symm).1
    exact Subtype.ext (P.lab_unique y.2 ⟨s, hs, s0, hb⟩ L)

end

end MissingSignPaths
