import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-!
# Lower bounds for sums of `(1 - 2 p)²` by cutting boxes

All numbers are whole, in units of `1/1024`.  A box is cut in two until a bound on it is good enough.
-/

namespace ThreeBowTies.Boxes

set_option linter.deprecated false
set_option linter.unusedTactic false

/-- The unit. -/
abbrev N : ℤ := 1024
/-- Its square. -/
abbrev N2 : ℤ := 1048576

/-- `f z`, but the kernel computes `z` first. -/
def force {α : Type} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | Int.ofNat n => Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Int.ofNat (Nat.succ k))) n
  | Int.negSucc n => Nat.rec (motive := fun _ => α) (f (-1)) (fun k _ => f (Int.negSucc (Nat.succ k))) n

@[simp] lemma force_eq {α : Type} (z : ℤ) (f : ℤ → α) : force z f = f z := by
  rcases z with n | n <;> cases n <;> rfl

/-- Lower bound for `(N - 2 P)²` if `l ≤ P ≤ h`. -/
def dF (l h : ℤ) : ℤ := force (max 0 (max (2 * l - N) (N - 2 * h))) fun d => d * d

lemma dF_le {l h : ℤ} {P : ℝ} (h1 : (l : ℝ) ≤ P) (h2 : P ≤ h) : (dF l h : ℝ) ≤ (1024 - 2 * P) ^ 2 := by
  unfold dF
  rw [force_eq]
  push_cast
  rw [← pow_two]
  rcases le_total ((2:ℝ) * l - 1024) (1024 - 2 * h) with a | a
  · rw [max_eq_right a]
    rcases le_total (0:ℝ) (1024 - 2 * h) with b | b
    · rw [max_eq_right b]; nlinarith
    · rw [max_eq_left b]; nlinarith [sq_nonneg (1024 - 2 * P)]
  · rw [max_eq_left a]
    rcases le_total (0:ℝ) (2 * l - 1024) with b | b
    · rw [max_eq_right b]; nlinarith
    · rw [max_eq_left b]; nlinarith [sq_nonneg (1024 - 2 * P)]

/-- The same for `P = N X / T`, `P ≤ N`, `nl ≤ X ≤ nh`, `tl ≤ T ≤ th`. -/
def qF (nl nh tl th : ℤ) : ℤ :=
  if th < nl then 1000000000 else
    force (if th ≤ 0 then 0 else nl * N / th) fun l => force (if tl ≤ 0 then N else min N (nh * N / tl + 1)) fun h => dF l h

lemma qF_le {nl nh tl th : ℤ} {X T P : ℝ} (n0 : 0 ≤ nl) (h1 : (nl : ℝ) ≤ X) (h2 : X ≤ nh) (h3 : (tl : ℝ) ≤ T)
    (h4 : T ≤ th) (T0 : 0 < T) (hP : P * T = 1024 * X) (P1 : P ≤ 1024) : (qF nl nh tl th : ℝ) ≤ (1024 - 2 * P) ^ 2 := by
  have n0' : (0:ℝ) ≤ nl := by exact_mod_cast n0
  have X0 : 0 ≤ X := n0'.trans h1
  have P0 : 0 ≤ P := by
    by_contra h; push Not at h; nlinarith
  have XT : X ≤ T := by nlinarith
  unfold qF
  rw [if_neg (by
    intro h
    have : (th : ℝ) < nl := by exact_mod_cast h
    linarith), force_eq, force_eq]
  have th0 : (0:ℝ) < th := T0.trans_le h4
  have th0' : 0 < th := by exact_mod_cast th0
  refine dF_le ?_ ?_
  · rw [if_neg (by omega)]
    have a : ((nl * N / th : ℤ) : ℝ) * th ≤ nl * 1024 := by
      exact_mod_cast Int.ediv_mul_le (nl * N) (by omega : th ≠ 0)
    have : ((nl * N / th : ℤ) : ℝ) * th ≤ P * th := by nlinarith
    exact le_of_mul_le_mul_right this th0
  · split_ifs with h
    · exact_mod_cast P1
    · push Not at h
      push_cast
      refine le_min P1 ?_
      have tl0 : (0:ℝ) < tl := by exact_mod_cast h
      have a : (nh : ℝ) * 1024 < (((nh * N / tl : ℤ) : ℝ) + 1) * tl := by
        have := Int.lt_ediv_add_one_mul_self (nh * N) h
        exact_mod_cast this
      push_cast at a
      have : P * tl ≤ (((nh * N / tl : ℤ) : ℝ) + 1) * tl := by nlinarith
      push_cast at this
      exact le_of_mul_le_mul_right this tl0

/-! ### Products and squares on intervals -/

def mlo (al ah bl bh : ℤ) : ℤ := min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh))
def mhi (al ah bl bh : ℤ) : ℤ := max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh))
def slo (l h : ℤ) : ℤ := if l ≤ 0 ∧ 0 ≤ h then 0 else min (l * l) (h * h)
def shi (l h : ℤ) : ℤ := max (l * l) (h * h)

lemma mul_mem {al ah bl bh : ℤ} {a b : ℝ} (a1 : (al : ℝ) ≤ a) (a2 : a ≤ ah) (b1 : (bl : ℝ) ≤ b) (b2 : b ≤ bh) :
    (mlo al ah bl bh : ℝ) ≤ a * b ∧ a * b ≤ mhi al ah bl bh := by
  have lin : ∀ {c l h : ℝ} (y : ℝ), l ≤ y → y ≤ h → min (c * l) (c * h) ≤ c * y ∧ c * y ≤ max (c * l) (c * h) := by
    intro c l h y h1 h2
    rcases le_total 0 c with hc | hc
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left h1 hc),
        (mul_le_mul_of_nonneg_left h2 hc).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left h2 hc),
        (mul_le_mul_of_nonpos_left h1 hc).trans (le_max_left _ _)⟩
  obtain ⟨c1, c2⟩ := lin (c := b) a a1 a2
  obtain ⟨d1, d2⟩ := lin (c := (al:ℝ)) b b1 b2
  obtain ⟨e1, e2⟩ := lin (c := (ah:ℝ)) b b1 b2
  unfold mlo mhi
  push_cast
  rw [mul_comm b, mul_comm b, mul_comm b] at c1 c2
  exact ⟨(min_le_min d1 e1).trans c1, c2.trans (max_le_max d2 e2)⟩

lemma sq_mem {l h : ℤ} {a : ℝ} (a1 : (l : ℝ) ≤ a) (a2 : a ≤ h) : (slo l h : ℝ) ≤ a ^ 2 ∧ a ^ 2 ≤ shi l h := by
  constructor
  · unfold slo
    split_ifs with c
    · push_cast; positivity
    · push_cast
      rcases le_or_gt l 0 with h0 | h0
      · have h1 : h < 0 := by by_contra h2; exact c ⟨h0, by omega⟩
        have : (h:ℝ) < 0 := by exact_mod_cast h1
        exact (min_le_right _ _).trans (by nlinarith)
      · have : (0:ℝ) < l := by exact_mod_cast h0
        exact (min_le_left _ _).trans (by nlinarith)
  · unfold shi
    push_cast
    rcases le_total 0 a with h0 | h0
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)

lemma slo_nonneg (l h : ℤ) : 0 ≤ slo l h := by
  unfold slo; split_ifs
  · exact le_rfl
  · exact le_min (mul_self_nonneg _) (mul_self_nonneg _)

/-! ### Cutting -/

/-- `f` holds on each box of a subdivision, cutting the longest side at most `n` times. -/
def run (f : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) : ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, al, ah, bl, bh, cl, ch => f al ah bl bh cl ch
  | n + 1, al, ah, bl, bh, cl, ch => f al ah bl bh cl ch ||
      if bh - bl ≤ ah - al ∧ ch - cl ≤ ah - al then
        force ((al + ah) / 2) fun m => run f n al m bl bh cl ch && run f n m ah bl bh cl ch
      else if ch - cl ≤ bh - bl then
        force ((bl + bh) / 2) fun m => run f n al ah bl m cl ch && run f n al ah m bh cl ch
      else force ((cl + ch) / 2) fun m => run f n al ah bl bh cl m && run f n al ah bl bh m ch

theorem run_sound {f : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool} {Q : ℝ → ℝ → ℝ → Prop}
    (hf : ∀ al ah bl bh cl ch, f al ah bl bh cl ch = true → ∀ a b c : ℝ, (al : ℝ) ≤ a → a ≤ ah → (bl : ℝ) ≤ b → b ≤ bh →
      (cl : ℝ) ≤ c → c ≤ ch → Q a b c) : ∀ n al ah bl bh cl ch, run f n al ah bl bh cl ch = true →
      ∀ a b c : ℝ, (al : ℝ) ≤ a → a ≤ ah → (bl : ℝ) ≤ b → b ≤ bh → (cl : ℝ) ≤ c → c ≤ ch → Q a b c := by
  intro n
  induction n with
  | zero => exact fun al ah bl bh cl ch h => hf _ _ _ _ _ _ h
  | succ n ih =>
    intro al ah bl bh cl ch h a b c a1 a2 b1 b2 c1 c2
    rw [run, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hf _ _ _ _ _ _ h a b c a1 a2 b1 b2 c1 c2
    · simp only [force_eq] at h
      split_ifs at h
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
        rcases le_total a (((al + ah) / 2 : ℤ) : ℝ) with k | k
        · exact ih _ _ _ _ _ _ h1 a b c a1 k b1 b2 c1 c2
        · exact ih _ _ _ _ _ _ h2 a b c k a2 b1 b2 c1 c2
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
        rcases le_total b (((bl + bh) / 2 : ℤ) : ℝ) with k | k
        · exact ih _ _ _ _ _ _ h1 a b c a1 a2 b1 k c1 c2
        · exact ih _ _ _ _ _ _ h2 a b c a1 a2 k b2 c1 c2
      · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
        rcases le_total c (((cl + ch) / 2 : ℤ) : ℝ) with k | k
        · exact ih _ _ _ _ _ _ h1 a b c a1 a2 b1 b2 c1 k
        · exact ih _ _ _ _ _ _ h2 a b c a1 a2 b1 b2 k c2

/-! ### The five-ring -/

/-- `(1 - 2 p)²`. -/
def F (p : ℝ) : ℝ := (1 - 2 * p) ^ 2
/-- `min (1, 2 p)`. -/
noncomputable def R (p : ℝ) : ℝ := min 1 (2 * p)

lemma F_nonneg (p : ℝ) : 0 ≤ F p := sq_nonneg _

/-- `qF` with its numbers computed first. -/
def qf (a b c d : ℤ) : ℤ := force a fun a => force b fun b => force c fun c => force d fun d => qF a b c d

lemma qf_eq (a b c d : ℤ) : qf a b c d = qF a b c d := by simp [qf]

/-- The bound on a box for the numbers `a = p₂`, `b = p₃`; `w i = 1` or 0: the term `i` is used or not. -/
def pent (w0 w1 w2 w3 w4 : ℕ) (thr : ℤ) (al ah bl bh _cl _ch : ℤ) : Bool :=
    decide (0 ≤ al ∧ ah ≤ N ∧ 0 ≤ bl ∧ bh ≤ N) &&
  decide (thr * N2 ≤ 1000 * (w0 * min (N2) (2 * ((N - ah) * (N - bh))) +
    w1 * qf (al * (N - bh)) (ah * (N - bl)) (N * (al + bl) - al * bl) (N * (ah + bh) - ah * bh) + w2 * dF al ah + w3 * dF bl bh +
    w4 * qf (bl * (N - ah)) (bh * (N - al)) (N * (al + bl) - al * bl) (N * (ah + bh) - ah * bh)))

/-- What a five-ring satisfies: `a = p₂`, `b = p₃`. -/
structure Five (p0 p1 a b p4 : ℝ) : Prop where
  a0 : 0 ≤ a
  a1 : a ≤ 1
  b0 : 0 ≤ b
  b1 : b ≤ 1
  t0 : 0 < a + b - a * b
  e0 : p0 = (1 - a) * (1 - b)
  e1 : p1 * (a + b - a * b) = a * (1 - b)
  e4 : p4 * (a + b - a * b) = b * (1 - a)
  l1 : p1 ≤ 1
  l4 : p4 ≤ 1

theorem pent_sound {w0 w1 w2 w3 w4 : ℕ} {thr : ℤ} {n : ℕ}
    (h : run (pent w0 w1 w2 w3 w4 thr) n 0 N 0 N 0 0 = true) {p0 p1 a b p4 : ℝ} (H : Five p0 p1 a b p4) :
    (thr : ℝ) / 1000 ≤ w0 * R p0 + w1 * F p1 + w2 * F a + w3 * F b + w4 * F p4 := by
  have key := run_sound (Q := fun a' b' _ => a' = 1024 * a → b' = 1024 * b →
    (thr : ℝ) / 1000 ≤ w0 * R p0 + w1 * F p1 + w2 * F a + w3 * F b + w4 * F p4) ?_ n 0 N 0 N 0 0 h (1024 * a) (1024 * b) 0
    (by have := H.a0; push_cast; linarith) (by have := H.a1; push_cast; linarith)
    (by have := H.b0; push_cast; linarith) (by have := H.b1; push_cast; linarith) (by simp) (by simp)
  · exact key rfl rfl
  clear h n
  rintro al ah bl bh cl ch h a' b' c a1 a2 b1 b2 - - rfl rfl
  unfold pent at h
  simp only [qf_eq] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨k1, k2, k3, k4⟩ := of_decide_eq_true h1
  have h2 := of_decide_eq_true h2
  have k1' : (0:ℝ) ≤ al := by exact_mod_cast k1
  have k2' : (ah:ℝ) ≤ 1024 := by exact_mod_cast k2
  have k3' : (0:ℝ) ≤ bl := by exact_mod_cast k3
  have k4' : (bh:ℝ) ≤ 1024 := by exact_mod_cast k4
  have t0 := H.t0
  have tl : (((N * (al + bl) - al * bl : ℤ)) : ℝ) ≤ 1024 ^ 2 * (a + b - a * b) := by push_cast; nlinarith
  have th : 1024 ^ 2 * (a + b - a * b) ≤ (((N * (ah + bh) - ah * bh : ℤ)) : ℝ) := by push_cast; nlinarith
  have g1 : ((qF (al * (N - bh)) (ah * (N - bl)) (N * (al + bl) - al * bl) (N * (ah + bh) - ah * bh) : ℤ) : ℝ) ≤
      1024 ^ 2 * F p1 := by
    refine (qF_le (X := (1024 * a) * (1024 - 1024 * b)) (P := 1024 * p1) (mul_nonneg k1 (by omega)) ?_ ?_ tl th
      (by positivity) ?_ (by have := H.l1; linarith)).trans (le_of_eq ?_)
    · push_cast; exact mul_le_mul a1 (by linarith) (by linarith) (by linarith)
    · push_cast; exact mul_le_mul a2 (by linarith) (by linarith) (by linarith)
    · linear_combination 1024 ^ 3 * H.e1
    · unfold F; ring
  have g4 : ((qF (bl * (N - ah)) (bh * (N - al)) (N * (al + bl) - al * bl) (N * (ah + bh) - ah * bh) : ℤ) : ℝ) ≤
      1024 ^ 2 * F p4 := by
    refine (qF_le (X := (1024 * b) * (1024 - 1024 * a)) (P := 1024 * p4) (mul_nonneg k3 (by omega)) ?_ ?_ tl th
      (by positivity) ?_ (by have := H.l4; linarith)).trans (le_of_eq ?_)
    · push_cast; exact mul_le_mul b1 (by linarith) (by linarith) (by linarith)
    · push_cast; exact mul_le_mul b2 (by linarith) (by linarith) (by linarith)
    · linear_combination 1024 ^ 3 * H.e4
    · unfold F; ring
  have g2 : ((dF al ah : ℤ) : ℝ) ≤ 1024 ^ 2 * F a := (dF_le a1 a2).trans (le_of_eq (by unfold F; ring))
  have g3 : ((dF bl bh : ℤ) : ℝ) ≤ 1024 ^ 2 * F b := (dF_le b1 b2).trans (le_of_eq (by unfold F; ring))
  have g0 : ((min (N2) (2 * ((N - ah) * (N - bh))) : ℤ) : ℝ) ≤ 1024 ^ 2 * R p0 := by
    unfold R
    push_cast
    rw [mul_min_of_nonneg _ _ (by norm_num), H.e0]
    refine min_le_min (by norm_num) ?_
    have : (1024 - (ah:ℝ)) * (1024 - bh) ≤ (1024 - 1024 * a) * (1024 - 1024 * b) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  have h2' : (thr : ℝ) * 1024 ^ 2 ≤ 1000 * (w0 * ((min (N2) (2 * ((N - ah) * (N - bh))) : ℤ) : ℝ) +
    w1 * ((qF (al * (N - bh)) (ah * (N - bl)) (N * (al + bl) - al * bl) (N * (ah + bh) - ah * bh) : ℤ) : ℝ) +
    w2 * ((dF al ah : ℤ) : ℝ) + w3 * ((dF bl bh : ℤ) : ℝ) +
    w4 * ((qF (bl * (N - ah)) (bh * (N - al)) (N * (al + bl) - al * bl) (N * (ah + bh) - ah * bh) : ℤ) : ℝ)) := by
    exact_mod_cast h2
  have m0 := mul_le_mul_of_nonneg_left g0 (Nat.cast_nonneg (α := ℝ) w0)
  have m1 := mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg (α := ℝ) w1)
  have m2 := mul_le_mul_of_nonneg_left g2 (Nat.cast_nonneg (α := ℝ) w2)
  have m3 := mul_le_mul_of_nonneg_left g3 (Nat.cast_nonneg (α := ℝ) w3)
  have m4 := mul_le_mul_of_nonneg_left g4 (Nat.cast_nonneg (α := ℝ) w4)
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

/-! ### The six-ring -/

/-- `N⁴ (c - a b)²` and `N⁴ (1 - a²) (1 - b²)` on a box, for `p = (c - a b)² / ((1 - a²) (1 - b²))`. -/
def ang (al ah bl bh cl ch : ℤ) : ℤ :=
  force (N * cl - mhi al ah bl bh) fun l => force (N * ch - mlo al ah bl bh) fun h =>
  qf (slo l h) (shi l h) ((N2 - shi al ah) * (N2 - shi bl bh)) ((N2 - slo al ah) * (N2 - slo bl bh))

def hex (w0 : ℕ) (thr : ℤ) (al ah bl bh cl ch : ℤ) : Bool :=
  decide (shi al ah ≤ N2 ∧ shi bl bh ≤ N2 ∧ shi cl ch ≤ N2) &&
  decide (thr * N2 ≤ 1000 * (qf (slo al ah) (shi al ah) N2 N2 + qf (slo bl bh) (shi bl bh) N2 N2 +
    qf (slo cl ch) (shi cl ch) N2 N2 + ang al ah bl bh cl ch + ang bl bh cl ch al ah + w0 * ang al ah cl ch bl bh))

lemma ang_le {al ah bl bh cl ch : ℤ} {a b c p : ℝ} (a1 : (al : ℝ) ≤ 1024 * a) (a2 : 1024 * a ≤ ah)
    (b1 : (bl : ℝ) ≤ 1024 * b) (b2 : 1024 * b ≤ bh) (c1 : (cl : ℝ) ≤ 1024 * c) (c2 : 1024 * c ≤ ch)
    (ha : shi al ah ≤ N2) (hb : shi bl bh ≤ N2) (a3 : a ^ 2 < 1) (b3 : b ^ 2 < 1)
    (hp : p * ((1 - a ^ 2) * (1 - b ^ 2)) = (c - a * b) ^ 2) (p1 : p ≤ 1) :
    (ang al ah bl bh cl ch : ℝ) ≤ 1024 ^ 2 * F p := by
  obtain ⟨m1, m2⟩ := mul_mem a1 a2 b1 b2
  obtain ⟨sa1, sa2⟩ := sq_mem a1 a2
  obtain ⟨sb1, sb2⟩ := sq_mem b1 b2
  obtain ⟨s1, s2⟩ := sq_mem (l := N * cl - mhi al ah bl bh) (h := N * ch - mlo al ah bl bh)
    (a := 1024 * (1024 * c) - 1024 * a * (1024 * b)) (by push_cast; linarith) (by push_cast; linarith)
  have ha' : (shi al ah : ℝ) ≤ 1024 ^ 2 := by exact_mod_cast ha
  have hb' : (shi bl bh : ℝ) ≤ 1024 ^ 2 := by exact_mod_cast hb
  have q1 : 0 < 1 - a ^ 2 := by linarith
  have q2 : 0 < 1 - b ^ 2 := by linarith
  unfold ang
  simp only [force_eq, qf_eq]
  refine (qF_le (X := (1024 * (1024 * c) - 1024 * a * (1024 * b)) ^ 2)
    (T := (1024 ^ 2 - (1024 * a) ^ 2) * (1024 ^ 2 - (1024 * b) ^ 2)) (P := 1024 * p) (slo_nonneg _ _) s1 s2 ?_ ?_ ?_ ?_
    (by linarith)).trans (le_of_eq (by unfold F; ring))
  · push_cast; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · push_cast
    refine mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · have : (1024 ^ 2 - (1024 * a) ^ 2) * (1024 ^ 2 - (1024 * b) ^ 2) = 1024 ^ 4 * ((1 - a ^ 2) * (1 - b ^ 2)) := by ring
    rw [this]; positivity
  · linear_combination 1024 ^ 5 * hp

/-- What a six-ring satisfies: `a, b, c` are the cosines between the rays 0 and 2, 2 and 4, 4 and 0. -/
structure Six (a b c p0 p2 p4 : ℝ) : Prop where
  a1 : a ^ 2 < 1
  b1 : b ^ 2 < 1
  c1 : c ^ 2 < 1
  e2 : p2 * ((1 - a ^ 2) * (1 - b ^ 2)) = (c - a * b) ^ 2
  e4 : p4 * ((1 - b ^ 2) * (1 - c ^ 2)) = (a - b * c) ^ 2
  e0 : p0 * ((1 - a ^ 2) * (1 - c ^ 2)) = (b - a * c) ^ 2
  l0 : p0 ≤ 1
  l2 : p2 ≤ 1
  l4 : p4 ≤ 1

theorem hex_sound {w0 : ℕ} {thr : ℤ} {n : ℕ} (h : run (hex w0 thr) n (-N) N (-N) N (-N) N = true)
    {a b c p0 p2 p4 : ℝ} (H : Six a b c p0 p2 p4) :
    (thr : ℝ) / 1000 ≤ F (a ^ 2) + F (b ^ 2) + F (c ^ 2) + F p2 + F p4 + w0 * F p0 := by
  have bd : ∀ {y : ℝ}, y ^ 2 < 1 → ((-N : ℤ) : ℝ) ≤ 1024 * y ∧ 1024 * y ≤ ((N : ℤ) : ℝ) := fun {y} hy => by
    have := abs_lt.1 ((sq_lt_one_iff_abs_lt_one y).1 hy)
    push_cast; constructor <;> linarith [this.1, this.2]
  have key := run_sound (Q := fun a' b' c' => a' = 1024 * a → b' = 1024 * b → c' = 1024 * c →
    (thr : ℝ) / 1000 ≤ F (a ^ 2) + F (b ^ 2) + F (c ^ 2) + F p2 + F p4 + w0 * F p0) ?_ n _ _ _ _ _ _ h (1024 * a) (1024 * b)
    (1024 * c) (bd H.a1).1 (bd H.a1).2 (bd H.b1).1 (bd H.b1).2 (bd H.c1).1 (bd H.c1).2
  · exact key rfl rfl rfl
  clear h n
  rintro al ah bl bh cl ch h a' b' c' a1 a2 b1 b2 c1 c2 rfl rfl rfl
  unfold hex at h
  simp only [qf_eq] at h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 h
  obtain ⟨k1, k2, k3⟩ := of_decide_eq_true h1
  have h2 := of_decide_eq_true h2
  have sq1 : ∀ {l h : ℤ} {y : ℝ}, (l : ℝ) ≤ 1024 * y → 1024 * y ≤ h → y ^ 2 < 1 →
      ((qF (slo l h) (shi l h) (N2) (N2) : ℤ) : ℝ) ≤ 1024 ^ 2 * F (y ^ 2) := fun {l h y} y1 y2 y3 => by
    obtain ⟨s1, s2⟩ := sq_mem y1 y2
    refine (qF_le (X := (1024 * y) ^ 2) (T := 1024 ^ 2) (P := 1024 * y ^ 2) (slo_nonneg _ _) s1 s2 (by push_cast; norm_num)
      (by push_cast; norm_num) (by norm_num) (by ring) (by linarith)).trans (le_of_eq (by unfold F; ring))
  have g1 := sq1 a1 a2 H.a1
  have g2 := sq1 b1 b2 H.b1
  have g3 := sq1 c1 c2 H.c1
  have g4 := ang_le a1 a2 b1 b2 c1 c2 k1 k2 H.a1 H.b1 H.e2 H.l2
  have g5 := ang_le b1 b2 c1 c2 a1 a2 k2 k3 H.b1 H.c1 H.e4 H.l4
  have g6 := ang_le a1 a2 c1 c2 b1 b2 k1 k3 H.a1 H.c1 H.e0 H.l0
  have m6 := mul_le_mul_of_nonneg_left g6 (Nat.cast_nonneg (α := ℝ) w0)
  have h2' : (thr : ℝ) * 1024 ^ 2 ≤ 1000 * (((qF (slo al ah) (shi al ah) (N2) (N2) : ℤ) : ℝ) +
    ((qF (slo bl bh) (shi bl bh) (N2) (N2) : ℤ) : ℝ) + ((qF (slo cl ch) (shi cl ch) (N2) (N2) : ℤ) : ℝ) +
    (ang al ah bl bh cl ch : ℝ) + (ang bl bh cl ch al ah : ℝ) + w0 * (ang al ah cl ch bl bh : ℝ)) := by
    exact_mod_cast h2
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

end ThreeBowTies.Boxes
