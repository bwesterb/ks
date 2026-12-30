import Mathlib.Tactic
import Mathlib.Basic.Real.Basic

/-! # Interval arithmetic on whole numbers, checked in the kernel -/

namespace RigidCorner.Enclose

/-- An interval with ends `lo / 2 ^ 24`, `hi / 2 ^ 24`. -/
structure I where
  lo : ℤ
  hi : ℤ

def sc : ℤ := 16777216

def I.mem (i : I) (x : ℝ) : Prop := (i.lo : ℝ) ≤ x * sc ∧ x * sc ≤ i.hi

/-- `n / d` cut off to `[0, 1]`. -/
noncomputable def cut (n d : ℝ) : ℝ := max 0 (min 1 (n / d))

/-- Expressions. -/
inductive X where
  | v (n : ℕ)
  | c (z : ℤ)
  | add (a b : X)
  | sub (a b : X)
  | mul (a b : X)
  | sq (a : X)
  | rat (n d : X)

/-- Upwards rounded division by the scale. -/
def up (z : ℤ) : ℤ := -((-z) / sc)

def imul (a b : I) : I :=
  let p := a.lo * b.lo; let q := a.lo * b.hi; let r := a.hi * b.lo; let s := a.hi * b.hi
  ⟨min (min p q) (min r s) / sc, up (max (max p q) (max r s))⟩

def isq (a : I) : I :=
  ⟨if 0 ≤ a.lo then a.lo * a.lo / sc else if a.hi ≤ 0 then a.hi * a.hi / sc else 0,
    up (max (a.lo * a.lo) (a.hi * a.hi))⟩

def irat (n d : I) : I :=
  if d.lo ≤ 0 then ⟨0, sc⟩ else
    ⟨if n.lo ≤ 0 then 0 else min sc (n.lo * sc / d.hi), if n.hi ≤ 0 then 0 else min sc (-((-(n.hi * sc)) / d.lo))⟩

def X.ev (e : List I) : X → I
  | v n => e.getD n ⟨0, 0⟩
  | c z => ⟨z * sc, z * sc⟩
  | add a b => ⟨(a.ev e).lo + (b.ev e).lo, (a.ev e).hi + (b.ev e).hi⟩
  | sub a b => ⟨(a.ev e).lo - (b.ev e).hi, (a.ev e).hi - (b.ev e).lo⟩
  | mul a b => imul (a.ev e) (b.ev e)
  | sq a => isq (a.ev e)
  | rat n d => irat (n.ev e) (d.ev e)

noncomputable def X.val (e : List ℝ) : X → ℝ
  | v n => e.getD n 0
  | c z => z
  | add a b => a.val e + b.val e
  | sub a b => a.val e - b.val e
  | mul a b => a.val e * b.val e
  | sq a => a.val e ^ 2
  | rat n d => cut (n.val e) (d.val e)

lemma sc_pos : (0 : ℝ) < (sc : ℤ) := by norm_num [sc]

lemma fl (z : ℤ) {y : ℝ} (h : (z : ℝ) ≤ y * sc) : ((z / sc : ℤ) : ℝ) ≤ y := by
  have h1 : z / sc * sc ≤ z := Int.ediv_mul_le z (by decide)
  have h2 : ((z / sc : ℤ) : ℝ) * sc ≤ z := by exact_mod_cast h1
  exact le_of_mul_le_mul_right (h2.trans h) sc_pos

lemma cl (z : ℤ) {y : ℝ} (h : y * sc ≤ z) : y ≤ (up z : ℝ) := by
  have := fl (-z) (y := -y) (by push_cast; linarith)
  unfold up; push_cast at *; linarith

lemma mem_mul {a b : I} {x y : ℝ} (ha : a.mem x) (hb : b.mem y) : (imul a b).mem (x * y) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  have hs := sc_pos
  set u := x * sc
  set w := y * sc
  have e : x * y * sc * sc = u * w := by simp only [u, w]; ring
  have lo : min (min ((a.lo : ℝ) * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi)) ≤ u * w := by
    rcases le_total 0 w with hw | hw
    · rcases le_total 0 (a.lo : ℝ) with h | h
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by nlinarith))
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by nlinarith))
    · rcases le_total 0 (a.hi : ℝ) with h | h
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by nlinarith))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by nlinarith))
  have hi : u * w ≤ max (max ((a.lo : ℝ) * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi)) := by
    rcases le_total 0 w with hw | hw
    · rcases le_total 0 (a.hi : ℝ) with h | h
      · exact le_trans (by nlinarith) ((le_max_right _ _).trans (le_max_right _ _))
      · exact le_trans (by nlinarith) ((le_max_left _ _).trans (le_max_right _ _))
    · rcases le_total 0 (a.lo : ℝ) with h | h
      · exact le_trans (by nlinarith) ((le_max_right _ _).trans (le_max_left _ _))
      · exact le_trans (by nlinarith) ((le_max_left _ _).trans (le_max_left _ _))
  exact ⟨fl _ (by rw [e]; push_cast; exact lo), cl _ (by rw [e]; push_cast; exact hi)⟩

lemma mem_sq {a : I} {x : ℝ} (ha : a.mem x) : (isq a).mem (x ^ 2) := by
  obtain ⟨a1, a2⟩ := ha
  have hs := sc_pos
  set u := x * sc
  have e : x ^ 2 * sc * sc = u * u := by simp only [u]; ring
  constructor
  · unfold isq
    simp only
    split_ifs with h h'
    · have h : (0 : ℝ) ≤ a.lo := by exact_mod_cast h
      exact fl _ (by rw [e]; push_cast; nlinarith)
    · have h' : (a.hi : ℝ) ≤ 0 := by exact_mod_cast h'
      exact fl _ (by rw [e]; push_cast; nlinarith)
    · push_cast; positivity
  · refine cl _ ?_
    rw [e]; push_cast
    rcases le_total 0 u with h | h
    · exact le_trans (by nlinarith) (le_max_right _ _)
    · exact le_trans (by nlinarith) (le_max_left _ _)

lemma mem_rat {n d : I} {x y : ℝ} (hn : n.mem x) (hd : d.mem y) : (irat n d).mem (cut x y) := by
  obtain ⟨n1, n2⟩ := hn
  obtain ⟨d1, d2⟩ := hd
  have hs := sc_pos
  have c0 : 0 ≤ cut x y := le_max_left _ _
  have c1 : cut x y ≤ 1 := max_le zero_le_one (min_le_left _ _)
  unfold irat
  by_cases h : d.lo ≤ 0
  · rw [ite_eq_left h]
    exact ⟨by push_cast; positivity, by simpa using mul_le_mul_of_nonneg_right c1 hs.le⟩
  · rw [ite_eq_right h]
    push Not at h
    have dl : (0 : ℝ) < d.lo := by exact_mod_cast h
    have y0 : 0 < y := pos_of_mul_pos_left (dl.trans_le d1) hs.le
    have dh : (0 : ℝ) < d.hi := dl.trans_le (d1.trans d2)
    have dh' : 0 < d.hi := by exact_mod_cast dh
    have ex : x / y = x * sc / (y * sc) := by field_simp
    constructor
    · simp only
      split_ifs with h1
      · push_cast; positivity
      · push Not at h1
        have nl : (0 : ℝ) < n.lo := by exact_mod_cast h1
        have q : (((n.lo * sc / d.hi : ℤ)) : ℝ) ≤ x / y * sc := by
          have a1 : (n.lo * sc / d.hi) * d.hi ≤ n.lo * sc := Int.ediv_mul_le _ dh'.ne'
          have a2 : (((n.lo * sc / d.hi : ℤ)) : ℝ) * d.hi ≤ n.lo * sc := by exact_mod_cast a1
          rw [ex, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          by_cases hq : (0 : ℝ) ≤ ((n.lo * sc / d.hi : ℤ) : ℝ)
          · nlinarith
          · push Not at hq
            have : 0 < y * sc := by positivity
            nlinarith
        have xy : 0 ≤ x / y := div_nonneg (pos_of_mul_pos_left (nl.trans_le n1) hs.le).le y0.le
        have : cut x y = min 1 (x / y) := max_eq_right (le_min zero_le_one xy)
        rw [this]; push_cast
        rcases le_total 1 (x / y) with g | g
        · rw [min_eq_left g, one_mul]; exact min_le_left _ _
        · rw [min_eq_right g]; exact (min_le_right _ _).trans (by exact_mod_cast q)
    · simp only
      split_ifs with h1
      · have nh : (n.hi : ℝ) ≤ 0 := by exact_mod_cast h1
        have x0 : x ≤ 0 := by
          by_contra! hx
          have : 0 < x * sc := by positivity
          linarith
        have : cut x y = 0 := max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg x0 y0.le))
        rw [this]; simp
      · push Not at h1
        have nh : (0 : ℝ) < n.hi := by exact_mod_cast h1
        have q : x / y * sc ≤ ((-(-(n.hi * sc) / d.lo) : ℤ) : ℝ) := by
          have a1 : (-(n.hi * sc) / d.lo) * d.lo ≤ -(n.hi * sc) := Int.ediv_mul_le _ h.ne'
          have a2 : (((-(n.hi * sc) / d.lo : ℤ)) : ℝ) * d.lo ≤ -(n.hi * sc) := by exact_mod_cast a1
          rw [Int.cast_neg, ex, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          have hq : (0 : ℝ) ≤ -(((-(n.hi * sc) / d.lo : ℤ)) : ℝ) := by
            by_contra! hq
            have : (0 : ℝ) < n.hi * sc := by positivity
            nlinarith
          nlinarith
        have q0 : (0 : ℝ) ≤ ((-(-(n.hi * sc) / d.lo) : ℤ) : ℝ) := by
          have : -(n.hi * sc) / d.lo ≤ 0 := Int.ediv_nonpos_of_nonpos_of_neg (by
            have : 0 < sc := by decide
            nlinarith) h
          exact_mod_cast (by omega : 0 ≤ -(-(n.hi * sc) / d.lo))
        rw [Int.cast_min]
        refine le_min (by simpa using mul_le_mul_of_nonneg_right c1 hs.le) ?_
        unfold cut
        rcases le_total 0 (min 1 (x / y)) with g | g
        · rw [max_eq_right g]
          exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le).trans q
        · rw [max_eq_left g, zero_mul]; exact q0

/-- Lists of numbers in lists of intervals. -/
abbrev Mem (b : List I) (e : List ℝ) : Prop := List.Forall₂ I.mem b e

theorem X.sound {b : List I} {e : List ℝ} (h : Mem b e) (x : X) : (x.ev b).mem (x.val e) := by
  induction x with
  | v n =>
    unfold X.ev X.val
    induction h generalizing n with
    | nil => simp [I.mem]
    | cons h1 _ ih =>
      cases n with
      | zero => simpa using h1
      | succ n => simpa using ih n
  | c z => simp [X.ev, X.val, I.mem]
  | add a b ha hb => exact ⟨by simp only [ev, val]; push_cast; linarith [ha.1, hb.1], by simp only [ev, val]; push_cast; linarith [ha.2, hb.2]⟩
  | sub a b ha hb => exact ⟨by simp only [ev, val]; push_cast; linarith [ha.1, hb.2], by simp only [ev, val]; push_cast; linarith [ha.2, hb.1]⟩
  | mul a b ha hb => exact mem_mul ha hb
  | sq a ha => exact mem_sq ha
  | rat a b ha hb => exact mem_rat ha hb

/-- A problem: first the numbers `st` are computed from the variables, then `goal` and `side` from
these.  Claim: `side ≥ 0` implies `goal ≥ q / 1000`. -/
structure Problem where
  st : List X
  goal : X
  side : X
  q : ℤ

def leaf (P : Problem) (b : List I) : Bool :=
  let e := P.st.map (X.ev b)
  decide (P.q * sc ≤ 1000 * (P.goal.ev e).lo) || decide ((P.side.ev e).hi < 0)

/-- Cut the box in halves, the variables in turn. -/
def chk (P : Problem) : ℕ → ℕ → List I → Bool
  | 0, _, b => leaf P b
  | n + 1, k, b => leaf P b ||
    (let i := b.getD k ⟨0, 0⟩
     let m := (i.lo + i.hi) / 2
     let k' := if k + 1 = b.length then 0 else k + 1
     chk P n k' (b.set k ⟨i.lo, m⟩) && chk P n k' (b.set k ⟨m, i.hi⟩))

lemma mem_set {b : List I} {e : List ℝ} (h : Mem b e) (k : ℕ) (m : ℤ) :
    Mem (b.set k ⟨(b.getD k ⟨0, 0⟩).lo, m⟩) e ∨ Mem (b.set k ⟨m, (b.getD k ⟨0, 0⟩).hi⟩) e := by
  induction h generalizing k with
  | nil => left; exact .nil
  | @cons i x b e h1 h2 ih =>
    cases k with
    | zero =>
      rcases le_total (x * sc) m with g | g
      · left; exact .cons ⟨by simpa using h1.1, g⟩ h2
      · right; exact .cons ⟨g, by simpa using h1.2⟩ h2
    | succ k =>
      rcases ih k with g | g
      · left; exact .cons h1 (by simpa using g)
      · right; exact .cons h1 (by simpa using g)

theorem chk_sound (P : Problem) : ∀ n k b, chk P n k b = true → ∀ e, Mem b e →
    0 ≤ P.side.val (P.st.map (X.val e)) → (P.q : ℝ) / 1000 ≤ P.goal.val (P.st.map (X.val e)) := by
  have hl : ∀ b, leaf P b = true → ∀ e, Mem b e →
      0 ≤ P.side.val (P.st.map (X.val e)) → (P.q : ℝ) / 1000 ≤ P.goal.val (P.st.map (X.val e)) := by
    intro b h e he hs
    have hm : Mem (P.st.map (X.ev b)) (P.st.map (X.val e)) := by
      unfold Mem
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun x _ => X.sound he x
    simp only [leaf, Bool.or_eq_true, decide_eq_true_eq] at h
    have p := sc_pos
    rcases h with h | h
    · have h : (P.q : ℝ) * sc ≤ 1000 * ((P.goal.ev (P.st.map (X.ev b))).lo : ℝ) := by exact_mod_cast h
      have := (X.sound hm P.goal).1
      rw [div_le_iff₀ (by norm_num)]
      refine le_of_mul_le_mul_right ?_ p
      nlinarith
    · have h : (((P.side.ev (P.st.map (X.ev b))).hi : ℤ) : ℝ) < 0 := by exact_mod_cast h
      have := (X.sound hm P.side).2
      have := mul_nonneg hs p.le
      linarith
  intro n
  induction n with
  | zero => intro k b h; exact hl b h
  | succ n ih =>
    intro k b h e he hs
    rw [chk, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hl b h e he hs
    · simp only [Bool.and_eq_true] at h
      rcases mem_set he k (((b.getD k ⟨0, 0⟩).lo + (b.getD k ⟨0, 0⟩).hi) / 2) with g | g
      · exact ih _ _ h.1 e g hs
      · exact ih _ _ h.2 e g hs

/-! ### The three problems of the cost -/

section terms
/-- `F(p) = (1 - 2p)²`. -/
def f (p : X) : X := .sq (.sub (.c 1) (.mul (.c 2) p))
abbrev h : X := .v 0
def H : X := .sq h
def L : X := .sub (.c 1) (.sq h)

/-- The five terms of `X`, `Y`. -/
def five (a : X) : X :=
  .add (f a) (.add (f (.mul L a)) (.add (f (.rat (.mul H a) (.sub (.c 1) (.mul L a))))
    (.add (f (.mul H a)) (f (.rat (.mul L a) (.sub (.c 1) (.mul H a)))))))

def tA (a ar b : X) : X := f (.rat (.mul (.mul L (.sq (.add (.mul h a) ar))) b) (.sub (.c 1) (.mul L a)))
def tB (a b : X) : X := f (.rat (.mul (.mul L (.sub (.c 1) b)) a) (.sub (.c 1) (.mul H a)))
def tG (a b : X) : X := f (.rat (.mul (.sq (.sub (.c 1) (.mul (.add H (.v 5)) a))) b) (.sub (.c 1) (.mul H a)))

abbrev a : X := .v 1
abbrev b : X := .v 2
abbrev ar : X := .v 3
abbrev br : X := .v 4

/-- Variables `h a b a·r b·r h·r`; the ten terms of `XY` and `XZ` and the two of each pair. -/
def goalBC : X := .add (.add (five a) (five b)) (.add (.add (tA a ar b) (tB b a)) (.add (tB a b) (tA b br a)))
def goalBG : X := .add (.add (five a) (five b)) (.add (.add (tA a ar b) (tB b a)) (.add (tG a b) (tG b a)))
def goalAG : X := .add (.add (five a) (five b)) (.add (.add (tA a ar b) (tA b br a)) (.add (tG a b) (tG b a)))

/-- `h` as the variable. -/
def BC : Problem where
  st := let a := X.rat h L
    [h, a, a, .sub (.c 1) a, .sub (.c 1) a, .sub L h]
  goal := goalBC
  side := .c 0
  q := 2120

def den : X := .add (.c 1) (.add (.v 0) (.sq (.v 0)))
/-- `m = r / (1 + h)` as the variable: `h` and `r`. -/
def hm : X := .rat (.sub (.c 1) (.sq (.v 0))) den
def rm : X := .rat (.mul (.v 0) (.add (.c 2) (.v 0))) den

def BG : Problem where
  st := let a := X.rat rm (.add hm rm)
    let b := X.rat hm (.add hm (.mul rm (.sq rm)))
    [hm, a, b, .mul a rm, .mul b rm, .mul hm rm]
  goal := goalBG
  side := .c 0
  q := 2120

/-- `T + S`, times `h`. -/
def km : X := .sub (.mul rm (.sq rm)) (.mul hm (.sq hm))
/-- `2 h T`, with the second variable `(T - S) / (T + S)`. -/
def jm : X := .mul km (.add (.c 1) (.v 1))

def AG : Problem where
  st := let a := X.rat (.mul (.c 2) hm) (.add (.mul (.c 2) hm) jm)
    let b := X.rat jm (.add jm (.mul (.mul (.c 2) hm) (.sq rm)))
    [hm, a, b, .mul a rm, .mul b rm, .mul hm rm, .sub km (.mul (.c 2) (.mul hm rm))]
  goal := goalAG
  side := .v 6
  q := 2120
end terms

end RigidCorner.Enclose
