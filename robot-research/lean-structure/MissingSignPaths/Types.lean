import MissingSignPaths.Numbers
import FieldRecovered.Main

/-! # Three ways of comparing the placements (math-model 107p, section 1)

The second placement is normalised so that ALL blocker slopes change their sign.  Then the three alignments of the text are the three reflections of one coordinate: a ray has the type without
the plane `m` if the reflection of the coordinate `m` takes its line in the first placement to that in the second. -/

open OneFailure FieldRecovered

namespace MissingSignPaths

variable {V : Type} {G : SimpleGraph V} {F : Fin 3 → V} {S : Set V} {a b : V → Fin 3 → ℝ}

/-- `-1` at `m`, `1` elsewhere. -/
def fl (m i : Fin 3) : ℝ := if i = m then -1 else 1

theorem fl_sq (m i : Fin 3) : fl m i ^ 2 = 1 := by unfold fl; split_ifs <;> norm_num
theorem fl_self (m : Fin 3) : fl m m = -1 := if_pos rfl
theorem fl_ne {m i : Fin 3} (h : i ≠ m) : fl m i = 1 := if_neg h

/-- **The type without the plane `m`** (for a ray in a plane this can hold for two `m`). -/
def Ty (a b : V → Fin 3 → ℝ) (m : Fin 3) (v : V) : Prop := ∃ r : ℝ, ∀ i, b v i = r * (fl m i * a v i)

/-- All coordinates are nonzero. -/
def Int (a : V → Fin 3 → ℝ) (v : V) : Prop := ∀ i, a v i ≠ 0

/-- **Two placements as in the text**: all members of `S` lie in coordinate planes, and the slopes of all of them change their signs and nothing else; every ray is in a base. -/
structure Pl (G : SimpleGraph V) (F : Fin 3 → V) (S : Set V) (a b : V → Fin 3 → ℝ) : Prop where
  T : Two G F S a b
  plane : ∀ s ∈ S, ∃ i, a s i = 0
  turn : ∀ s ∈ S, ∀ i, a s i = 0 → ∀ m, m ≠ i → Ty a b m s
  cov : ∀ v, ∃ p q, Base G v p q

/-- Normalisation: if the squares are kept and `S` does not stay the same, then one may assume `Pl`. -/
theorem exists_pl (T : Two G F S a b) (K : Kept S a b) (n : ¬Same S a b) (pl : ∀ s ∈ S, ∃ i, a s i = 0) (cov : ∀ v, ∃ p q, Base G v p q) : ∃ b', Pl G F S a b' := by
  obtain ⟨d, d2, r, hr, N⟩ := exists_nor T K
  have T1 := T.flip d d2
  rcases hr with rfl | rfl
  · refine absurd (Same.flip d2 ⟨fun _ => 1, fun _ => by norm_num, fun s hs => ?_⟩) n
    -- equal slopes: the same line
    obtain ⟨i, hi⟩ := pl s hs
    have z := (T1.zero hs i).2 hi
    have key : ∀ j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → d j * b s j * (d k * b s k) = a s j * a s k → ∃ r : ℝ, ∀ l, d l * b s l = r * (1 * a s l) := fun j k ij ik jk e => by
      have a1 := T.side hs ij hi
      have q := N.kept s hs i hi j
      have q : (d j * b s j) ^ 2 = a s j ^ 2 := q
      refine ⟨d j * b s j / a s j, fun l => ?_⟩
      rcases all3 ij ik jk l with rfl | rfl | rfl
      · rw [hi, mul_zero, mul_zero]; exact z
      · field_simp
      · have : d j * b s j ≠ 0 := fun h => by rw [h] at q; exact pow_ne_zero 2 a1 (by rw [← q]; norm_num)
        refine mul_left_cancel₀ this ?_
        rw [e]; field_simp; linear_combination (-(a s l)) * q
    fin_cases i
    · exact key 1 2 (by decide) (by decide) (by decide) (N.k0 s hs hi)
    · exact key 2 0 (by decide) (by decide) (by decide) (N.k1 s hs hi)
    · exact key 0 1 (by decide) (by decide) (by decide) (by have := N.k2 s hs hi; rw [one_mul] at this; exact this)
  · have e2 : ∀ i, fl 2 i ^ 2 = 1 := fl_sq 2
    refine ⟨fun v i => fl 2 i * (d i * b v i), T1.flip (fl 2) e2, pl, fun s hs i hi m mi => ?_, cov⟩
    have z := (T1.zero hs i).2 hi
    have key : ∀ j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → d j * b s j * (d k * b s k) = -(fl 2 j * fl 2 k) * (a s j * a s k) → ∃ r : ℝ, ∀ l, fl 2 l * (d l * b s l) = r * (fl j l * a s l) := fun j k ij ik jk e => by
      have a1 := T.side hs ij hi
      have q := N.kept s hs i hi j
      have q : (d j * b s j) ^ 2 = a s j ^ 2 := q
      refine ⟨-(fl 2 j * (d j * b s j)) / a s j, fun l => ?_⟩
      rcases all3 ij ik jk l with rfl | rfl | rfl
      · rw [hi, mul_zero, mul_zero]
        have z : d l * b s l = 0 := z
        rw [z, mul_zero]
      · rw [fl_self]; field_simp
      · rw [fl_ne jk.symm]
        have : d j * b s j ≠ 0 := fun h => by rw [h] at q; exact pow_ne_zero 2 a1 (by rw [← q]; norm_num)
        refine mul_left_cancel₀ this ?_
        field_simp
        linear_combination (a s j * fl 2 l) * e - (a s j ^ 2 * a s l * fl 2 j) * fl_sq 2 l + (a s l * fl 2 j) * q
    have f0 : fl 2 0 = 1 := fl_ne (by decide); have f1 : fl 2 1 = 1 := fl_ne (by decide); have f2 : fl 2 2 = -1 := fl_self 2
    have k0 : ∀ s ∈ S, a s 0 = 0 → d 1 * b s 1 * (d 2 * b s 2) = a s 1 * a s 2 := N.k0
    have k1 : ∀ s ∈ S, a s 1 = 0 → d 2 * b s 2 * (d 0 * b s 0) = a s 2 * a s 0 := N.k1
    have k2 : ∀ s ∈ S, a s 2 = 0 → d 0 * b s 0 * (d 1 * b s 1) = -1 * (a s 0 * a s 1) := N.k2
    fin_cases i <;> fin_cases m <;> first | exact absurd rfl mi | skip
    · exact key 1 2 (by decide) (by decide) (by decide) (by rw [f1, f2, k0 s hs hi]; ring)
    · exact key 2 1 (by decide) (by decide) (by decide) (by rw [f1, f2, mul_comm, k0 s hs hi]; ring)
    · exact key 0 2 (by decide) (by decide) (by decide) (by rw [f0, f2, mul_comm, k1 s hs hi]; ring)
    · exact key 2 0 (by decide) (by decide) (by decide) (by rw [f0, f2, k1 s hs hi]; ring)
    · exact key 0 1 (by decide) (by decide) (by decide) (by rw [f0, f1, k2 s hs hi]; ring)
    · exact key 1 0 (by decide) (by decide) (by decide) (by rw [f0, f1, mul_comm, k2 s hs hi]; ring)

/-! ### Rays of one type and of two types -/

/-- A vector at right angles to two different unit vectors on different lines is determined up to a factor. -/
theorem normal {p q c u : Fin 3 → ℝ} (hp : dt p p = 1) (n : ∀ r : ℝ, ¬∀ i, q i = r * p i) (c1 : dt c p = 0) (c2 : dt c q = 0) (u1 : dt u p = 0) (u2 : dt u q = 0) (un : dt u u = 1) :
    ∀ i, c i = dt c u * u i := by
  -- both are on the line of `p × q`
  have cr : ∀ w : Fin 3 → ℝ, dt w p = 0 → dt w q = 0 → w 0 * (p 2 * q 0 - p 0 * q 2) = w 1 * (p 1 * q 2 - p 2 * q 1) ∧ w 1 * (p 0 * q 1 - p 1 * q 0) = w 2 * (p 2 * q 0 - p 0 * q 2) ∧
      w 2 * (p 1 * q 2 - p 2 * q 1) = w 0 * (p 0 * q 1 - p 1 * q 0) := fun w h1 h2 => by
    unfold dt at h1 h2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-q 2) * h1 + (p 2) * h2
    · linear_combination (-q 0) * h1 + (p 0) * h2
    · linear_combination (-q 1) * h1 + (p 1) * h2
  have nz : p 1 * q 2 - p 2 * q 1 ≠ 0 ∨ p 2 * q 0 - p 0 * q 2 ≠ 0 ∨ p 0 * q 1 - p 1 * q 0 ≠ 0 := by
    by_contra k
    push Not at k
    obtain ⟨k1, k2, k3⟩ := k
    refine n (dt p q) fun i => ?_
    unfold dt at hp ⊢
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination (-q 0) * hp + (p 2) * k2 - (p 1) * k3
    · linear_combination (-q 1) * hp + (p 0) * k3 - (p 2) * k1
    · linear_combination (-q 2) * hp + (p 1) * k1 - (p 0) * k2
  obtain ⟨a1, a2, a3⟩ := cr c c1 c2; obtain ⟨b1, b2, b3⟩ := cr u u1 u2
  -- so `c × u = 0`
  have x0 : c 1 * u 2 = c 2 * u 1 := by
    rcases nz with h | h | h
    · exact mul_right_cancel₀ (mul_ne_zero h h) (by linear_combination (-(u 2 * (p 1 * q 2 - p 2 * q 1))) * a1 + (c 0 * (p 2 * q 0 - p 0 * q 2)) * b3 + (c 0 * (p 0 * q 1 - p 1 * q 0)) * b1 - (u 1 * (p 1 * q 2 - p 2 * q 1)) * a3)
    · exact mul_right_cancel₀ h (by linear_combination (-c 1) * b2 + (u 1) * a2)
    · exact mul_right_cancel₀ h (by linear_combination (u 2) * a2 - (c 2) * b2)
  have x1 : c 2 * u 0 = c 0 * u 2 := by
    rcases nz with h | h | h
    · exact mul_right_cancel₀ h (by linear_combination (u 0) * a3 - (c 0) * b3)
    · exact mul_right_cancel₀ (mul_ne_zero h h) (by linear_combination (-(u 0 * (p 2 * q 0 - p 0 * q 2))) * a2 + (c 1 * (p 0 * q 1 - p 1 * q 0)) * b1 + (c 1 * (p 1 * q 2 - p 2 * q 1)) * b2 - (u 2 * (p 2 * q 0 - p 0 * q 2)) * a1)
    · exact mul_right_cancel₀ h (by linear_combination (-c 2) * b3 + (u 2) * a3)
  have x2 : c 0 * u 1 = c 1 * u 0 := by
    rcases nz with h | h | h
    · exact mul_right_cancel₀ h (by linear_combination (-c 0) * b1 + (u 0) * a1)
    · exact mul_right_cancel₀ h (by linear_combination (u 1) * a1 - (c 1) * b1)
    · exact mul_right_cancel₀ (mul_ne_zero h h) (by linear_combination (-(u 1 * (p 0 * q 1 - p 1 * q 0))) * a3 + (c 2 * (p 1 * q 2 - p 2 * q 1)) * b2 + (c 2 * (p 2 * q 0 - p 0 * q 2)) * b3 - (u 0 * (p 0 * q 1 - p 1 * q 0)) * a2)
  intro i
  unfold dt at un ⊢
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (-c 0) * un + (u 1) * x2 - (u 2) * x1
  · linear_combination (-c 1) * un + (u 2) * x0 - (u 0) * x2
  · linear_combination (-c 2) * un + (u 0) * x1 - (u 1) * x0

section
variable (A : Co G F a) (B : Co G F b)

include A B in
/-- The factor in a type is `±1`. -/
theorem Ty.factor {m : Fin 3} {v : V} (_h : Ty a b m v) {r : ℝ} (hr : ∀ i, b v i = r * (fl m i * a v i)) : r ^ 2 = 1 := by
  have h1 := A.unit v; have h2 := B.unit v
  unfold dt at h1 h2
  rw [hr 0, hr 1, hr 2] at h2
  linear_combination h2 - r ^ 2 * (h1 + (a v 0 ^ 2) * fl_sq m 0 + (a v 1 ^ 2) * fl_sq m 1 + (a v 2 ^ 2) * fl_sq m 2)

include A B in
/-- **An interior has at most one type.** -/
theorem Ty.unique {m m' : Fin 3} {v : V} (i : Int a v) (h : Ty a b m v) (h' : Ty a b m' v) : m = m' := by
  by_contra n
  obtain ⟨k, mk, mk'⟩ := third3 m m' n
  obtain ⟨r, hr⟩ := h; obtain ⟨r', hr'⟩ := h'
  have r2 := Ty.factor A B ⟨r, hr⟩ hr
  have e1 := (hr k).symm.trans (hr' k); have e2 := (hr m).symm.trans (hr' m)
  rw [fl_ne mk.symm, fl_ne mk'.symm, one_mul] at e1
  rw [fl_self, fl_ne n, one_mul] at e2
  have e3 := mul_right_cancel₀ (i k) e1
  have e4 : r * -1 = r' := mul_right_cancel₀ (i m) (by linear_combination e2)
  have : r = 0 := by linarith
  rw [this] at r2; norm_num at r2

include A B in
/-- **Two types at a right angle**: the product of the coordinates at the third place is zero. -/
theorem Ty.clash {m m' k : Fin 3} {v w : V} (mm : m ≠ m') (mk : m ≠ k) (mk' : m' ≠ k) (h : Ty a b m v) (h' : Ty a b m' w) (vw : G.Adj v w) : a v k * a w k = 0 := by
  obtain ⟨r, hr⟩ := h; obtain ⟨r', hr'⟩ := h'
  have r2 := Ty.factor A B ⟨r, hr⟩ hr; have r2' := Ty.factor A B ⟨r', hr'⟩ hr'
  have e1 := (A.adj _ _ vw.ne).1 vw; have e2 := (B.adj _ _ vw.ne).1 vw
  rw [dt3 _ _ mm mk mk'] at e1 e2
  rw [hr, hr, hr, hr', hr', hr', fl_self, fl_self, fl_ne mm, fl_ne mm.symm, fl_ne mk.symm, fl_ne mk'.symm] at e2
  have n : r * r' ≠ 0 := mul_ne_zero (fun h => by rw [h] at r2; norm_num at r2) fun h => by rw [h] at r2'; norm_num at r2'
  have : a v k * a w k - (a v m * a w m + a v m' * a w m') = 0 := mul_left_cancel₀ n (by linear_combination e2)
  linarith

include A B in
/-- **A common perpendicular of two rays of one type has this type.** -/
theorem Ty.common {m : Fin 3} {u v w : V} (vw : v ≠ w) (h : Ty a b m v) (h' : Ty a b m w) (uv : G.Adj u v) (uw : G.Adj u w) : Ty a b m u := by
  obtain ⟨r, hr⟩ := h; obtain ⟨r', hr'⟩ := h'
  have r2 := Ty.factor A B ⟨r, hr⟩ hr; have r2' := Ty.factor A B ⟨r', hr'⟩ hr'
  have n : r ≠ 0 := fun h => by rw [h] at r2; norm_num at r2
  have n' : r' ≠ 0 := fun h => by rw [h] at r2'; norm_num at r2'
  let c : Fin 3 → ℝ := fun i => fl m i * b u i
  have c1 : dt c (a v) = 0 := by
    have e := (B.adj _ _ uv.ne).1 uv
    refine mul_left_cancel₀ n ?_
    unfold dt at e ⊢; rw [hr 0, hr 1, hr 2] at e; simp only [c]; linear_combination e
  have c2 : dt c (a w) = 0 := by
    have e := (B.adj _ _ uw.ne).1 uw
    refine mul_left_cancel₀ n' ?_
    unfold dt at e ⊢; rw [hr' 0, hr' 1, hr' 2] at e; simp only [c]; linear_combination e
  have := normal (A.unit v) (fun r => A.line v w vw r) c1 c2 ((A.adj _ _ uv.ne).1 uv) ((A.adj _ _ uw.ne).1 uw) (A.unit u)
  refine ⟨dt c (a u), fun i => ?_⟩
  have e := this i
  simp only [c] at e
  linear_combination (fl m i) * e - (b u i) * fl_sq m i

end

/-! ### The bases -/

section
variable (P : Pl G F S a b)
include P

theorem Pl.thin {u v p q : V} (uv : u ≠ v) (up : G.Adj u p) (uq : G.Adj u q) (vp : G.Adj v p) (vq : G.Adj v q) : p = q := by
  obtain ⟨hx, e⟩ := isKS P.T.A P.T.nc
  rw [← e] at up uq vp vq
  by_contra n
  exact square_of_ks hx u p v q uv n up vp.symm vq uq.symm

/-- A ray with two zero coordinates is an axis; here for a ray that is no axis. -/
theorem Pl.side {v : V} (n : ∀ i, v ≠ F i) {i j : Fin 3} (ij : i ≠ j) (h : a v i = 0) : a v j ≠ 0 := fun h' => by
  obtain ⟨k, ik, jk⟩ := third3 i j ij
  refine P.T.A.line (F k) v (n k).symm (a v k / a (F k) k) fun m => ?_
  rcases all3 ij ik jk m with rfl | rfl | rfl
  · rw [h, P.T.A.ax k m ik, mul_zero]
  · rw [h', P.T.A.ax k m jk, mul_zero]
  · rw [div_mul_cancel₀ _ (P.T.A.axis_ne _)]

theorem Pl.adjF {i : Fin 3} {v : V} (n : F i ≠ v) : G.Adj (F i) v ↔ a v i = 0 := P.T.A.adjF n

theorem Pl.int_ne {v : V} (h : Int a v) (i : Fin 3) : v ≠ F i := fun e => by
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := ⟨i + 1, (by decide : ∀ i : Fin 3, i + 1 ≠ i) i⟩
  exact h j (by rw [e]; exact P.T.A.ax i j hj)

theorem Pl.axis_ty (i m : Fin 3) : Ty a b m (F i) := by
  have h1 := P.T.A.axis_ne i
  refine ⟨b (F i) i * fl m i / a (F i) i, fun j => ?_⟩
  by_cases h : j = i
  · subst h; field_simp; linear_combination (-(b (F j) j)) * fl_sq m j
  · rw [P.T.A.ax i j h, P.T.B.ax i j h]; ring

/-- **A side has two interiors**: a base at a blocker without its axis. -/
theorem Pl.interior {s y z : V} (hb : Base G s y z) (hs : s ∈ S) {i : Fin 3} (s0 : a s i = 0) (yn : y ≠ F i) (zn : z ≠ F i) : Int a y ∧ Int a z := by
  have Fs : G.Adj (F i) s := (P.adjF (P.T.out hs i)).2 s0
  have key : ∀ {y z : V}, Base G s y z → y ≠ F i → z ≠ F i → Int a y := fun {y z} hb yn zn l h => by
    by_cases li : l = i
    · subst li
      exact zn (P.thin (G.ne_of_adj hb.1) hb.2.1 Fs.symm hb.2.2 ((P.adjF yn.symm).2 h).symm)
    · have yl : F l ≠ y := fun e => P.T.side hs (Ne.symm li) s0 ((P.adjF (P.T.out hs l)).1 (e ▸ hb.1.symm))
      have := P.thin (u := F i) (v := y) yn.symm Fs (P.T.fail.base i l (Ne.symm li)) hb.1.symm ((P.adjF yl).2 h).symm
      exact P.T.out hs l this.symm
  exact ⟨key hb yn zn, key ⟨hb.2.1, hb.1, hb.2.2.symm⟩ zn yn⟩

/-- **Every ray in a coordinate plane is fixed by the two reflections at the other coordinates**: axes, blockers and mates. -/
theorem Pl.plane_ty {v : V} {i : Fin 3} (v0 : a v i = 0) {m : Fin 3} (mi : m ≠ i) : Ty a b m v := by
  by_cases ax : ∃ j, v = F j
  · obtain ⟨j, rfl⟩ := ax; exact P.axis_ty j m
  push Not at ax
  by_cases vS : v ∈ S
  · exact P.turn v vS i v0 m mi
  have Fv : G.Adj (F i) v := (P.adjF (ax i).symm).2 v0
  obtain ⟨p, q, hb⟩ := P.cov v
  -- the base has a member `s` of `S` and is an old one
  have key : ∀ {s z : V}, Base G v s z → s ∈ S → a s i = 0 := fun {s z} hb hs => by
    obtain ⟨j, hj⟩ := P.plane s hs
    have hz : z = F j := by
      by_contra zn
      exact (P.interior (s := s) (y := v) (z := z) ⟨hb.1.symm, hb.2.2, hb.2.1⟩ hs hj (ax j) zn).1 i v0
    by_cases ij : j = i
    · exact ij ▸ hj
    · exact absurd ((P.adjF (ax j).symm).1 (hz ▸ hb.2.1.symm)) (P.side ax (Ne.symm ij) v0)
  rcases P.T.fail.met v p q hb with h | h | h | h
  · exact absurd h vS
  · exact Ty.common P.T.A P.T.B (P.T.out h i) (P.axis_ty i m) (P.turn p h i (key hb h) m mi) Fv.symm hb.1
  · exact Ty.common P.T.A P.T.B (P.T.out h i) (P.axis_ty i m) (P.turn q h i (key ⟨hb.2.1, hb.1, hb.2.2.symm⟩ h) m mi) Fv.symm hb.2.1
  · exfalso
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, F j ≠ p ∧ F j ≠ q := by
      have inj : ∀ i j, F i = F j → i = j := fun i j e => by by_contra n; exact (P.T.fail.base i j n).ne e
      by_contra k
      push Not at k
      have c : ∀ j, F j = p ∨ F j = q := fun j => by by_cases h : F j = p; exacts [Or.inl h, Or.inr (k j h)]
      rcases c 0 with h0 | h0 <;> rcases c 1 with h1 | h1 <;> rcases c 2 with h2 | h2 <;> first
        | exact absurd (inj 0 1 (h0.trans h1.symm)) (by decide) | exact absurd (inj 0 2 (h0.trans h2.symm)) (by decide) | exact absurd (inj 1 2 (h1.trans h2.symm)) (by decide)
    rcases h j with h | h | h
    exacts [ax j h.symm, hj.1 h, hj.2 h]

/-- **A typed interior is at no right angle to a ray of the remaining plane.** -/
theorem Pl.no_missing {y v : V} {m : Fin 3} (hy : Int a y) (t : Ty a b m y) (nv : ∀ i, v ≠ F i) (v0 : a v m = 0) : ¬G.Adj y v := fun h => by
  obtain ⟨j, k, mj, mk, jk, -⟩ := SignField.others m
  have := Ty.clash P.T.A P.T.B mj mk jk t (P.plane_ty v0 mj.symm) h
  exact (mul_eq_zero.1 this).elim (hy k) (P.side nv mk v0)

/-- **Interiors of different types are at no right angle.** -/
theorem Pl.no_mixed {y z : V} {m m' : Fin 3} (hy : Int a y) (hz : Int a z) (t : Ty a b m y) (t' : Ty a b m' z) (n : m ≠ m') : ¬G.Adj y z := fun h => by
  obtain ⟨k, mk, mk'⟩ := third3 m m' n
  exact (mul_eq_zero.1 (Ty.clash P.T.A P.T.B n mk mk' t t' h)).elim (hy k) (hz k)

/-- **Neighbours in two planes give the type.** -/
theorem Pl.two_planes {y v w : V} {i j m : Fin 3} (ij : i ≠ j) (im : i ≠ m) (jm : j ≠ m) (hy : Int a y) (v0 : a v i = 0) (w0 : a w j = 0) (yv : G.Adj y v) (yw : G.Adj y w) : Ty a b m y := by
  refine Ty.common P.T.A P.T.B (fun e => ?_) (P.plane_ty v0 im.symm) (P.plane_ty w0 jm.symm) yv yw
  subst e
  by_cases ax : ∀ l, v ≠ F l
  · exact P.side ax ij v0 w0
  · push Not at ax
    obtain ⟨l, rfl⟩ := ax
    exact hy l ((P.adjF (P.int_ne hy l).symm).1 yw.symm)

/-- **Two interiors of a side have the same type**, without the plane of the side. -/
theorem Pl.side_ty {s y z : V} (hb : Base G s y z) {i m : Fin 3} (s0 : a s i = 0) (ns : ∀ l, s ≠ F l) (hy : Int a y) (t : Ty a b m y) : m ≠ i ∧ Ty a b m z := by
  have mi : m ≠ i := fun e => P.no_missing hy t ns (e ▸ s0) hb.1.symm
  exact ⟨mi, Ty.common P.T.A P.T.B (G.ne_of_adj hb.1) (P.plane_ty s0 mi) t hb.2.1.symm hb.2.2.symm⟩

/-- The common perpendicular of two interiors of one type that is an interior has this type. -/
theorem Pl.common {u v w : V} {m : Fin 3} (vw : v ≠ w) (h : Ty a b m v) (h' : Ty a b m w) (uv : G.Adj u v) (uw : G.Adj u w) : Ty a b m u := Ty.common P.T.A P.T.B vw h h' uv uw

end

end MissingSignPaths
