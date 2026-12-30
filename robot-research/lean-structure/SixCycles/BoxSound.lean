import SixCycles.Box
import ThreeBowTies.Cycle

/-! # The checker of `Box.lean` is sound -/

namespace SixCycles

open ThreeBowTies.Boxes (F)

lemma loss_aux {U l h d : ℕ} {p : ℝ} (h1 : (l:ℝ) ≤ U * p) (h2 : U * p ≤ h) (hd : d = (2 * l - U) + (U - 2 * h)) :
    ((d * d : ℕ):ℝ) ≤ U ^ 2 * F p := by
  have lh : l ≤ h := by exact_mod_cast h1.trans h2
  unfold F
  rcases le_total U (2 * l) with a | a
  · have e : d = 2 * l - U := by omega
    have e' : (d:ℝ) = 2 * l - U := by rw [e, Nat.cast_sub a]; push_cast; ring
    have a' : (U:ℝ) ≤ 2 * l := by exact_mod_cast a
    push_cast; rw [e']; nlinarith
  · rcases le_total (2 * h) U with b | b
    · have e : d = U - 2 * h := by omega
      have e' : (d:ℝ) = U - 2 * h := by rw [e, Nat.cast_sub b]; push_cast; ring
      have b' : 2 * (h:ℝ) ≤ U := by exact_mod_cast b
      push_cast; rw [e']; nlinarith
    · have e : d = 0 := by omega
      rw [e]; push_cast; nlinarith [mul_nonneg (sq_nonneg (U:ℝ)) (sq_nonneg (1 - 2 * p))]

lemma cast_U : ((4096:ℕ):ℝ) = 4096 := by norm_num

lemma lossN_ok {l h : ℕ} {p : ℝ} (h1 : (l:ℝ) ≤ 4096 * p) (h2 : 4096 * p ≤ h) (k : ℕ → Bool) :
    ∃ s : ℕ, lossN l h k = k s ∧ (s:ℝ) ≤ 16777216 * F p := by
  refine ⟨_, by unfold lossN; rw [fr_eq], ?_⟩
  have := loss_aux (U := 4096) (l := l) (h := h) (p := p) (by rwa [cast_U]) (by rwa [cast_U]) rfl
  rw [cast_U] at this
  refine le_trans this (le_of_eq (by norm_num))

lemma fracN_ok {nl nh tl th : ℕ} {X T p : ℝ} (h1 : (nl:ℝ) ≤ X) (h2 : X ≤ nh) (h3 : (tl:ℝ) ≤ T) (h4 : T ≤ th) (T0 : 0 < T)
    (hp : p * T = X) (p1 : p ≤ 1) (k : ℕ → Bool) : ∃ s : ℕ, fracN nl nh tl th k = k s ∧ (s:ℝ) ≤ 16777216 * F p := by
  unfold fracN
  rw [fr_eq]
  simp only [Nat.mul_eq, Nat.succ_eq_add_one]
  have th0 : (0:ℝ) < th := T0.trans_le h4
  have n0 : (0:ℝ) ≤ nl := Nat.cast_nonneg _
  have pe : p = X / T := by rw [eq_div_iff T0.ne']; exact hp
  have L : ((nl * 4096 / th : ℕ):ℝ) ≤ 4096 * p := by
    refine Nat.cast_div_le.trans ?_
    rw [pe, div_le_iff₀ th0]; push_cast
    have : X ≤ X / T * th := by rw [div_mul_eq_mul_div, le_div_iff₀ T0]; nlinarith
    nlinarith
  rcases Nat.eq_zero_or_pos tl with t0 | t0
  · have : Nat.beq tl 0 = true := by rw [t0]; rfl
    rw [this]
    exact lossN_ok L (by push_cast; linarith) k
  · have : Nat.beq tl 0 = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]; omega
    rw [this]
    simp only [fr_eq]
    refine lossN_ok L ?_ k
    have tl0 : (0:ℝ) < tl := by exact_mod_cast t0
    have := (Nat.lt_floor_add_one ((nh * 4096 : ℕ) / (tl:ℝ) : ℝ)).le
    rw [Nat.floor_div_natCast, Nat.floor_natCast] at this
    push_cast at this ⊢
    refine le_trans ?_ this
    rw [pe, le_div_iff₀ tl0]
    have : X / T * tl ≤ X := by rw [div_mul_eq_mul_div, div_le_iff₀ T0]; nlinarith
    nlinarith

lemma mx_eq (u v : ℕ) : mx u v = max u v := by
  unfold mx
  by_cases h : u ≤ v
  · rw [Nat.ble_eq_true_of_le h]; exact (max_eq_right h).symm
  · have : Nat.ble u v = false := by
      rw [← Bool.not_eq_true]; exact fun c => h (Nat.le_of_ble_eq_true c)
    rw [this]; exact (max_eq_left (Nat.le_of_not_le h)).symm

/-- The sign: `c + ab` or `c - ab`. -/
def sgn (sg : Bool) : ℝ := bif sg then 1 else -1

lemma angN_ok (sg : Bool) {al ah bl bh cl ch Al Ah Bl Bh : ℕ} {a b c p : ℝ} (a1 : (al:ℝ) ≤ 4096 * a) (a2 : 4096 * a ≤ ah)
    (b1 : (bl:ℝ) ≤ 4096 * b) (b2 : 4096 * b ≤ bh) (c1 : (cl:ℝ) ≤ 4096 * c) (c2 : 4096 * c ≤ ch)
    (hA : (16777216 * (1 - a ^ 2) : ℝ) ≤ Al) (hA' : (Ah:ℝ) ≤ 16777216 * (1 - a ^ 2))
    (hB : (16777216 * (1 - b ^ 2) : ℝ) ≤ Bl) (hB' : (Bh:ℝ) ≤ 16777216 * (1 - b ^ 2)) (a3 : a ^ 2 < 1) (b3 : b ^ 2 < 1)
    (hp : p * ((1 - a ^ 2) * (1 - b ^ 2)) = (c + sgn sg * (a * b)) ^ 2) (p1 : p ≤ 1) (k : ℕ → Bool) :
    ∃ s : ℕ, angN sg al ah bl bh (Nat.mul 4096 cl) (Nat.mul 4096 ch) Al Ah Bl Bh k = k s ∧ (s:ℝ) ≤ 16777216 * F p := by
  unfold angN
  simp only [fr_eq, Nat.add_eq, Nat.sub_eq, Nat.mul_eq, mx_eq]
  have al0 : (0:ℝ) ≤ al := Nat.cast_nonneg _
  have bl0 : (0:ℝ) ≤ bl := Nat.cast_nonneg _
  have cl0 : (0:ℝ) ≤ cl := Nat.cast_nonneg _
  have m1 : ((al * bl : ℕ):ℝ) ≤ 16777216 * (a * b) := by push_cast; nlinarith [mul_le_mul a1 b1 bl0 (al0.trans a1)]
  have m2 : 16777216 * (a * b) ≤ ((ah * bh : ℕ):ℝ) := by
    push_cast; nlinarith [mul_le_mul a2 b2 (bl0.trans b1) ((al0.trans a1).trans a2)]
  have n1 : ((4096 * cl : ℕ):ℝ) ≤ 16777216 * c := by push_cast; linarith
  have n2 : 16777216 * c ≤ ((4096 * ch : ℕ):ℝ) := by push_cast; linarith
  have ab0 : 0 ≤ 16777216 * (a * b) := le_trans (Nat.cast_nonneg _) m1
  have c0 : 0 ≤ 16777216 * c := le_trans (Nat.cast_nonneg _) n1
  generalize al * bl = pl at *
  generalize ah * bh = ph at *
  generalize 4096 * cl = cl at *
  generalize 4096 * ch = ch at *
  have ha : 0 < 1 - a ^ 2 := by linarith
  have hb : 0 < 1 - b ^ 2 := by linarith
  have key : ∀ lo hi : ℕ, (lo:ℝ) ≤ |16777216 * c + sgn sg * (16777216 * (a * b))| →
      |16777216 * c + sgn sg * (16777216 * (a * b))| ≤ hi →
      ∃ s : ℕ, fracN (lo * lo) (hi * hi) (Ah * Bh) (Al * Bl) k = k s ∧ (s:ℝ) ≤ 16777216 * F p := by
    intro lo hi g1 g2
    set y := 16777216 * c + sgn sg * (16777216 * (a * b)) with hy
    refine fracN_ok (X := y ^ 2) (T := (16777216 * (1 - a ^ 2)) * (16777216 * (1 - b ^ 2))) ?_ ?_ ?_ ?_ (by positivity) ?_ p1 k
    · push_cast; rw [← sq_abs]; nlinarith [Nat.cast_nonneg (α := ℝ) lo]
    · push_cast; rw [← sq_abs]; nlinarith [abs_nonneg y]
    · push_cast; exact mul_le_mul hA' hB' (Nat.cast_nonneg _) (by positivity)
    · push_cast; exact mul_le_mul hA hB (by positivity) (Nat.cast_nonneg _)
    · rw [hy]; linear_combination 16777216 ^ 2 * hp
  have lc : cl ≤ ch := by exact_mod_cast n1.trans n2
  have lp : pl ≤ ph := by exact_mod_cast m1.trans m2
  cases sg
  · refine key _ _ ?_ ?_
    · simp only [sgn, Bool.cond_false]
      rcases le_total cl ph with h | h
      · rw [Nat.sub_eq_zero_of_le h, zero_add]
        rcases le_total pl ch with h' | h'
        · rw [Nat.sub_eq_zero_of_le h']; simp
        · rw [Nat.cast_sub h', le_abs]; right; linarith
      · rw [show pl - ch = 0 by omega, add_zero, Nat.cast_sub h, le_abs]; left; linarith
    · simp only [sgn, Bool.cond_false]
      have h1 : (ch:ℝ) - pl ≤ ((ch - pl : ℕ):ℝ) := by rw [sub_le_iff_le_add]; exact_mod_cast (by omega : ch ≤ ch - pl + pl)
      have h2 : (ph:ℝ) - cl ≤ ((ph - cl : ℕ):ℝ) := by rw [sub_le_iff_le_add]; exact_mod_cast (by omega : ph ≤ ph - cl + cl)
      rw [Nat.cast_max, abs_le]
      constructor
      · linarith [le_max_right ((ch - pl : ℕ):ℝ) ((ph - cl : ℕ):ℝ)]
      · linarith [le_max_left ((ch - pl : ℕ):ℝ) ((ph - cl : ℕ):ℝ)]
  · refine key _ _ ?_ ?_
    · simp only [sgn, Bool.cond_true, one_mul]; rw [abs_of_nonneg (by linarith)]; push_cast; linarith
    · simp only [sgn, Bool.cond_true, one_mul]; rw [abs_of_nonneg (by linarith)]; push_cast; linarith

lemma sqN_ok {l h : ℕ} {a : ℝ} (h1 : (l:ℝ) ≤ 4096 * a) (h2 : 4096 * a ≤ h) (k : ℕ → Bool) :
    ∃ s : ℕ, sqN l h k = k s ∧ (s:ℝ) ≤ 16777216 * F (a ^ 2) := by
  unfold sqN
  simp only [fr_eq, Nat.mul_eq, Nat.succ_eq_add_one]
  have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  refine lossN_ok ?_ ?_ k
  · refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ (by norm_num)]; push_cast; nlinarith
  · have := (Nat.lt_floor_add_one ((h * h : ℕ) / ((4096:ℕ):ℝ) : ℝ)).le
    rw [Nat.floor_div_natCast, Nat.floor_natCast] at this
    push_cast at this ⊢
    refine le_trans ?_ this
    rw [le_div_iff₀ (by norm_num)]; nlinarith

/-- `Six` for `a, b, c ≥ 0`, with the sign of the product of the three cosines apart. -/
structure SixN (sg : Bool) (a b c p0 p2 p4 : ℝ) : Prop where
  a1 : a ^ 2 < 1
  b1 : b ^ 2 < 1
  c1 : c ^ 2 < 1
  e2 : p2 * ((1 - a ^ 2) * (1 - b ^ 2)) = (c + sgn sg * (a * b)) ^ 2
  e4 : p4 * ((1 - b ^ 2) * (1 - c ^ 2)) = (a + sgn sg * (b * c)) ^ 2
  e0 : p0 * ((1 - a ^ 2) * (1 - c ^ 2)) = (b + sgn sg * (a * c)) ^ 2
  l0 : p0 ≤ 1
  l2 : p2 ≤ 1
  l4 : p4 ≤ 1

/-- The sum of the six losses. -/
def S6 (a b c p0 p2 p4 : ℝ) : ℝ := F (a ^ 2) + F (b ^ 2) + F (c ^ 2) + F p0 + F p2 + F p4

lemma enough_ok {thr s : ℕ} {S : ℝ} (h : enough thr s = true) (hs : (s:ℝ) ≤ 16777216 * S) : (thr:ℝ) / 16777216000 ≤ S := by
  have := Nat.le_of_ble_eq_true h
  simp only [Nat.mul_eq] at this
  have : (thr:ℝ) ≤ 1000 * s := by exact_mod_cast this
  rw [div_le_iff₀ (by norm_num)]; linarith

lemma step1 {k e : Bool} (h : (Bool.rec k true e : Bool) = true) : e = true ∨ k = true := by cases e <;> simp_all

lemma up_aux {W l : ℕ} {y : ℝ} (hl : (l:ℝ) ≤ y) : (W:ℝ) - y ^ 2 ≤ ((Nat.sub W (Nat.mul l l) : ℕ):ℝ) := by
  show (W:ℝ) - y ^ 2 ≤ ((W - l * l : ℕ):ℝ)
  have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have : (W:ℝ) ≤ ((W - l * l : ℕ):ℝ) + l * l := by exact_mod_cast (by omega : W ≤ W - l * l + l * l)
  nlinarith

lemma dn_aux {W l : ℕ} {y : ℝ} (y0 : 0 ≤ y) (hl : y ≤ l) (y1 : y ^ 2 ≤ W) : ((Nat.sub W (Nat.mul l l) : ℕ):ℝ) ≤ W - y ^ 2 := by
  show ((W - l * l : ℕ):ℝ) ≤ W - y ^ 2
  rcases le_total (l * l) W with g | g
  · rw [Nat.cast_sub g]; push_cast; nlinarith
  · rw [Nat.sub_eq_zero_of_le g]; push_cast; linarith

lemma up {W l : ℕ} (hW : (W:ℝ) = 16777216) {y : ℝ} (hl : (l:ℝ) ≤ 4096 * y) :
    16777216 * (1 - y ^ 2) ≤ ((Nat.sub W (Nat.mul l l) : ℕ):ℝ) := by
  have := up_aux (W := W) hl
  rw [hW] at this; linarith

lemma dn {W l : ℕ} (hW : (W:ℝ) = 16777216) {y : ℝ} (y0 : 0 ≤ y) (hl : 4096 * y ≤ l) (y1 : y ^ 2 < 1) :
    ((Nat.sub W (Nat.mul l l) : ℕ):ℝ) ≤ 16777216 * (1 - y ^ 2) := by
  have := dn_aux (W := W) (by positivity) hl (by rw [hW]; nlinarith)
  rw [hW] at this; linarith

lemma cast_ad (u v : ℕ) : ((Nat.add u v : ℕ):ℝ) = u + v := Nat.cast_add u v

lemma sum3 {s1 s2 s3 : ℕ} {f1 f2 f3 f0 f4 f5 : ℝ} (h1 : (s1:ℝ) ≤ 16777216 * f1) (h2 : (s2:ℝ) ≤ 16777216 * f2)
    (h3 : (s3:ℝ) ≤ 16777216 * f3) (q0 : 0 ≤ f0) (q2 : 0 ≤ f4) (q4 : 0 ≤ f5) :
    ((Nat.add (Nat.add s1 s2) s3 : ℕ):ℝ) ≤ 16777216 * (f1 + f2 + f3 + f0 + f4 + f5) := by
  rw [cast_ad, cast_ad]; linarith

lemma sum4 {s1 s2 s3 t1 : ℕ} {f1 f2 f3 f0 f4 f5 : ℝ} (h1 : (s1:ℝ) ≤ 16777216 * f1) (h2 : (s2:ℝ) ≤ 16777216 * f2)
    (h3 : (s3:ℝ) ≤ 16777216 * f3) (k1 : (t1:ℝ) ≤ 16777216 * f4) (q0 : 0 ≤ f0) (q4 : 0 ≤ f5) :
    ((Nat.add (Nat.add (Nat.add s1 s2) s3) t1 : ℕ):ℝ) ≤ 16777216 * (f1 + f2 + f3 + f0 + f4 + f5) := by
  rw [cast_ad, cast_ad, cast_ad]; linarith

lemma sum5 {s1 s2 s3 t1 t2 : ℕ} {f1 f2 f3 f0 f4 f5 : ℝ} (h1 : (s1:ℝ) ≤ 16777216 * f1) (h2 : (s2:ℝ) ≤ 16777216 * f2)
    (h3 : (s3:ℝ) ≤ 16777216 * f3) (k1 : (t1:ℝ) ≤ 16777216 * f4) (k2 : (t2:ℝ) ≤ 16777216 * f5) (q0 : 0 ≤ f0) :
    ((Nat.add (Nat.add (Nat.add (Nat.add s1 s2) s3) t1) t2 : ℕ):ℝ) ≤ 16777216 * (f1 + f2 + f3 + f0 + f4 + f5) := by
  rw [cast_ad, cast_ad, cast_ad, cast_ad]; linarith

lemma sum6 {s1 s2 s3 t1 t2 t3 : ℕ} {f1 f2 f3 f0 f4 f5 : ℝ} (h1 : (s1:ℝ) ≤ 16777216 * f1) (h2 : (s2:ℝ) ≤ 16777216 * f2)
    (h3 : (s3:ℝ) ≤ 16777216 * f3) (k1 : (t1:ℝ) ≤ 16777216 * f4) (k2 : (t2:ℝ) ≤ 16777216 * f5) (k3 : (t3:ℝ) ≤ 16777216 * f0) :
    ((Nat.add (Nat.add (Nat.add (Nat.add (Nat.add s1 s2) s3) t1) t2) t3 : ℕ):ℝ) ≤ 16777216 * (f1 + f2 + f3 + f0 + f4 + f5) := by
  rw [cast_ad, cast_ad, cast_ad, cast_ad, cast_ad]; linarith

theorem boxW_ok {W : ℕ} (hW : (W:ℝ) = 16777216) {sg : Bool} {thr al ah bl bh cl ch : ℕ} {a b c p0 p2 p4 : ℝ} (H : SixN sg a b c p0 p2 p4)
    (a1 : (al:ℝ) ≤ 4096 * a) (a2 : 4096 * a ≤ ah) (b1 : (bl:ℝ) ≤ 4096 * b) (b2 : 4096 * b ≤ bh) (c1 : (cl:ℝ) ≤ 4096 * c)
    (c2 : 4096 * c ≤ ch) (h : boxW W sg thr al ah bl bh cl ch = true) : (thr:ℝ) / 16777216000 ≤ S6 a b c p0 p2 p4 := by
  have F0 : ∀ p, 0 ≤ F p := ThreeBowTies.Boxes.F_nonneg
  have a0 : 0 ≤ a := by have : (0:ℝ) ≤ al := Nat.cast_nonneg _; linarith
  have b0 : 0 ≤ b := by have : (0:ℝ) ≤ bl := Nat.cast_nonneg _; linarith
  have c0 : 0 ≤ c := by have : (0:ℝ) ≤ cl := Nat.cast_nonneg _; linarith
  have q0 := F0 p0
  have q2 := F0 p2
  have q4 := F0 p4
  unfold S6
  unfold boxW at h
  obtain ⟨s1, e, h1⟩ := sqN_ok a1 a2 _; rw [e] at h; clear e
  obtain ⟨s2, e, h2⟩ := sqN_ok b1 b2 _; rw [e] at h; clear e
  obtain ⟨s3, e, h3⟩ := sqN_ok c1 c2 _; rw [e] at h; clear e
  rw [fr_eq] at h
  have T := sum3 h1 h2 h3 q0 q2 q4
  generalize hk : fr _ _ = kk at h
  generalize ge : enough _ _ = ee at h
  replace h := step1 h
  rcases h with g | h
  · exact enough_ok (ge.trans g) T
  rw [← hk] at h; clear hk
  rw [fr_eq, fr_eq, fr_eq, fr_eq, fr_eq, fr_eq] at h
  obtain ⟨t1, e, k1⟩ := angN_ok sg a1 a2 b1 b2 c1 c2 (up hW a1) (dn hW a0 a2 H.a1) (up hW b1) (dn hW b0 b2 H.b1) H.a1 H.b1 H.e2 H.l2 _
  rw [e, fr_eq] at h; clear e
  have T := sum4 h1 h2 h3 k1 q0 q4
  generalize hk : angN _ _ _ _ _ _ _ _ _ _ _ _ = kk at h
  generalize ge : enough _ _ = ee at h
  replace h := step1 h
  rcases h with g | h
  · exact enough_ok (ge.trans g) T
  rw [← hk] at h; clear hk
  obtain ⟨t2, e, k2⟩ := angN_ok sg b1 b2 c1 c2 a1 a2 (up hW b1) (dn hW b0 b2 H.b1) (up hW c1) (dn hW c0 c2 H.c1) H.b1 H.c1 H.e4 H.l4 _
  rw [e, fr_eq] at h; clear e
  have T := sum5 h1 h2 h3 k1 k2 q0
  generalize hk : angN _ _ _ _ _ _ _ _ _ _ _ _ = kk at h
  generalize ge : enough _ _ = ee at h
  replace h := step1 h
  rcases h with g | h
  · exact enough_ok (ge.trans g) T
  rw [← hk] at h; clear hk
  obtain ⟨t3, e, k3⟩ := angN_ok sg a1 a2 c1 c2 b1 b2 (up hW a1) (dn hW a0 a2 H.a1) (up hW c1) (dn hW c0 c2 H.c1) H.a1 H.c1 H.e0 H.l0 _
  rw [e] at h; clear e
  exact enough_ok h (sum6 h1 h2 h3 k1 k2 k3)

theorem box_ok {sg : Bool} {thr al ah bl bh cl ch : ℕ} {a b c p0 p2 p4 : ℝ} (H : SixN sg a b c p0 p2 p4)
    (a1 : (al:ℝ) ≤ 4096 * a) (a2 : 4096 * a ≤ ah) (b1 : (bl:ℝ) ≤ 4096 * b) (b2 : 4096 * b ≤ bh) (c1 : (cl:ℝ) ≤ 4096 * c)
    (c2 : 4096 * c ≤ ch) (h : box sg thr al ah bl bh cl ch = true) : (thr:ℝ) / 16777216000 ≤ S6 a b c p0 p2 p4 :=
  boxW_ok (by norm_num) H a1 a2 b1 b2 c1 c2 h

lemma rec3 {q x y : Bool} (h : (Bool.rec x y q : Bool) = true) : x = true ∨ (q = true ∧ y = true) := by cases q <;> simp_all

lemma rec_and {x y : Bool} (h : (Bool.rec false x y : Bool) = true) : x = true ∧ y = true := by cases y <;> simp_all

theorem runN_ok {sg : Bool} {thr : ℕ} {a b c p0 p2 p4 : ℝ} (H : SixN sg a b c p0 p2 p4) (ab : b ≤ a) (bc : c ≤ b) :
    ∀ (n al ah bl bh cl ch : ℕ), runN sg thr n al ah bl bh cl ch = true → (al:ℝ) ≤ 4096 * a → 4096 * a ≤ ah → (bl:ℝ) ≤ 4096 * b →
      4096 * b ≤ bh → (cl:ℝ) ≤ 4096 * c → 4096 * c ≤ ch → (thr:ℝ) / 16777216000 ≤ S6 a b c p0 p2 p4 := by
  intro n
  induction n with
  | zero => intro al ah bl bh cl ch h; exact absurd h (by simp [runN])
  | succ n ih =>
    intro al ah bl bh cl ch h a1 a2 b1 b2 c1 c2
    have o1 : Nat.ble bl ah = true := Nat.ble_eq_true_of_le (by have : (bl:ℝ) ≤ ah := by linarith
                                                                exact_mod_cast this)
    have o2 : Nat.ble cl bh = true := Nat.ble_eq_true_of_le (by have : (cl:ℝ) ≤ bh := by linarith
                                                                exact_mod_cast this)
    unfold runN at h
    rw [o1, o2] at h
    replace h := rec3 h
    rcases h with h | ⟨h, -⟩
    swap
    · exact box_ok H a1 a2 b1 b2 c1 c2 h
    replace h := rec3 h
    rcases h with h | ⟨-, h⟩
    · replace h := rec3 h
      rcases h with h | ⟨-, h⟩ <;> rw [fr_eq] at h <;> obtain ⟨h1, h2⟩ := rec_and h
      · rcases le_total (4096 * c) ((Nat.div (Nat.add cl ch) 2 : ℕ):ℝ) with m | m
        · exact ih _ _ _ _ _ _ h2 a1 a2 b1 b2 c1 m
        · exact ih _ _ _ _ _ _ h1 a1 a2 b1 b2 m c2
      · rcases le_total (4096 * b) ((Nat.div (Nat.add bl bh) 2 : ℕ):ℝ) with m | m
        · exact ih _ _ _ _ _ _ h2 a1 a2 b1 m c1 c2
        · exact ih _ _ _ _ _ _ h1 a1 a2 m b2 c1 c2
    · rw [fr_eq] at h
      obtain ⟨h1, h2⟩ := rec_and h
      rcases le_total (4096 * a) ((Nat.div (Nat.add al ah) 2 : ℕ):ℝ) with m | m
      · exact ih _ _ _ _ _ _ h2 a1 m b1 b2 c1 c2
      · exact ih _ _ _ _ _ _ h1 m a2 b1 b2 c1 c2

end SixCycles
