import FiveUntouched.Box

/-!
# Tables and boxes with one further pair

The place `x` of the further horizontal ray and `t = c 2 / c 1` can both be small when `g = 2`; three charts
(`x ≤ t`, `x² ≤ t ≤ x`, `t ≤ x²`) keep all factors away from 0 and from cancellation.
-/

namespace FiveUntouched
namespace Chk

/-- The twelve factors in chart `ch`, over any arithmetic.  `0, 1`: `g = 0, 1`, `y = t`, `z = x`; `5`: `g = 2`, the same;
`2`: `t = y, x = z y`; `3`: `x = z y, t = z x`; `4`: `x = z, t = y z z`. -/
def chL {α : Type} (ad ml : α → α → α) (one : α) (om : α → α) (ch : ℕ) (r y z : α) : List α :=
  match ch with
  | 0 => let m := ml r y; let F := ad (ad one r) m
    [r, y, ad one r, ad one y, ad one m, F, z, om z, ad F (ml (ml z z) (ml r m)), ad F (ml z (ml r m)), ad (ad one m) (ml r (om z)), ad one (ml z m)]
  | 1 => let m := ml r y; let F := ad (ad one r) m
    [r, y, ad one r, ad one y, ad one m, F, z, om z, ad F (ml (ml z z) y), ad F (ml z y), ad (ad one r) (ml m (om z)), ad r z]
  | 2 => let x := ml z y; let m := ml r y; let F := ad (ad one r) m
    [r, y, ad one r, ad one y, ad one m, F, z, om x, ad F (ml z x), ad F z, ad (ad (om x) r) m, ad one z]
  | 3 => let x := ml z y; let t := ml z x; let m := ml r t; let F := ad (ad one r) m
    [r, y, ad one r, ad one t, ad one m, F, z, om x, ad F y, ad one (ml F z), ad (ad (om x) r) m, ad one z]
  | 4 => let t := ml y (ml z z); let m := ml r t; let F := ad (ad one r) m
    [r, y, ad one r, ad one t, ad one m, F, z, om z, ad one (ml F y), ad one (ml F (ml y z)), ad (ad (om z) r) m, ad one (ml y z)]
  | _ => let m := ml r y; let F := ad (ad one r) m
    [r, y, ad one r, ad one y, ad one m, F, z, om z, ad (ml F y) (ml z z), ad (ml F y) z, ad (ad (om z) r) m, ad y z]

/-- `t` and `x` in a chart. -/
def tx {α : Type} (ml : α → α → α) (ch : ℕ) (y z : α) : α × α :=
  match ch with
  | 2 => (y, ml z y)
  | 3 => (ml z (ml z y), ml z y)
  | 4 => (ml y (ml z z), z)
  | _ => (y, z)

noncomputable def fR (ch : ℕ) (r y z : ℝ) : List ℝ := chL (· + ·) (· * ·) 1 (fun x => 1 - x) ch r y z

abbrev I := ℕ × ℕ
def iad (a b : I) : I := (Nat.add a.1 b.1, Nat.add a.2 b.2)
def iml (a b : I) : I := (Nat.div (Nat.mul a.1 b.1) 1073741824, Nat.succ (Nat.div (Nat.mul a.2 b.2) 1073741824))
def iom (a : I) : I := (Nat.sub 1073741824 a.2, Nat.sub 1073741824 a.1)
def i1 : I := (1073741824, 1073741824)
def bI (ch : ℕ) (r y z : I) : List I := chL iad iml i1 iom ch r y z

/-- Value and interval. -/
def RI (a : ℝ) (i : I) : Prop := 0 ≤ a ∧ B a i.1 i.2

theorem RI_ad {a b : ℝ} {i j : I} (h1 : RI a i) (h2 : RI b j) : RI (a + b) (iad i j) := ⟨add_nonneg h1.1 h2.1, B_add h1.2 h2.2⟩
theorem RI_ml {a b : ℝ} {i j : I} (h1 : RI a i) (h2 : RI b j) : RI (a * b) (iml i j) :=
  ⟨mul_nonneg h1.1 h2.1, B_mul h1.1 h2.1 h1.2 h2.2⟩
theorem RI_1 : RI 1 i1 := ⟨zero_le_one, B_one⟩
theorem RI_om {a : ℝ} {i : I} (h1 : a ≤ 1) (h : RI a i) : RI (1 - a) (iom i) := by
  have hS := S_pos
  obtain ⟨h0, h2, h3⟩ := h
  refine ⟨by linarith, ?_, ?_⟩
  · show ((S - i.2 : ℕ) : ℝ) ≤ (1 - a) * S
    rcases le_total i.2 S with h | h
    · rw [Nat.cast_sub h]; linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]; exact mul_nonneg (by linarith) hS.le
  · show (1 - a) * S ≤ ((S - i.1 : ℕ) : ℝ)
    have : i.1 ≤ S := by
      have : (i.1 : ℝ) ≤ S := h2.trans (by nlinarith)
      exact_mod_cast this
    rw [Nat.cast_sub this]; linarith

theorem bd_of : ∀ {f : List ℝ} {b : List I}, List.Forall₂ RI f b → Bd f b := by
  intro f b h
  induction h with
  | nil => simp [Bd]
  | cons h1 _ ih => exact ⟨h1.2.1, h1.2.2, ih⟩

theorem bd_chart {ch : ℕ} {r y z : ℝ} {ir iy iz : I} (hr : RI r ir) (hy : RI y iy) (hz : RI z iz) (y1 : y ≤ 1) (z1 : z ≤ 1) :
    Bd (fR ch r y z) (bI ch ir iy iz) := by
  apply bd_of
  have hx : z * y ≤ 1 := by nlinarith [hy.1, hz.1]
  unfold fR bI
  match ch with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
    simp only [chL]
    repeat' first
      | exact List.Forall₂.nil
      | refine List.Forall₂.cons ?_ ?_
    all_goals repeat' first
      | assumption
      | exact RI_1
      | refine RI_ad ?_ ?_
      | refine RI_ml ?_ ?_
      | refine RI_om ?_ ?_

/-! ### Substitution -/

def smul (n : ℕ) (s : List ℕ) : List ℕ := s.map (n * ·)
def sbst : List (List ℕ) → List ℕ → List ℕ
  | s :: ss, n :: a => add (smul n s) (sbst ss a)
  | _, _ => []
def sbM (σ : List (List ℕ)) (a : Mono) : Mono := (sbst σ a.1, sbst σ a.2)

theorem pv_smul (f : List ℝ) (n : ℕ) (s : List ℕ) : pv f (smul n s) = pv f s ^ n := by
  induction f generalizing s with
  | nil => simp [pv]
  | cons x f ih =>
    cases s with
    | nil => simp [pv, smul]
    | cons k s =>
      show x ^ (n * k) * pv f (smul n s) = _
      rw [ih]; simp only [pv, mul_pow, ← pow_mul, mul_comm n k]

theorem pv_sbst {f' : List ℝ} {f : List ℝ} {σ : List (List ℕ)} (h : List.Forall₂ (fun x s => x = pv f' s) f σ) (a : List ℕ) :
    pv f' (sbst σ a) = pv f a := by
  induction h generalizing a with
  | nil => simp [sbst, pv, pv_nil]
  | cons h1 _ ih =>
    cases a with
    | nil => simp [sbst, pv, pv_nil]
    | cons n a => simp only [sbst, pv, pv_add, pv_smul, ih, h1]

theorem val_sbM {f' : List ℝ} {f : List ℝ} {σ : List (List ℕ)} (h : List.Forall₂ (fun x s => x = pv f' s) f σ) (a : Mono) :
    val f' (sbM σ a) = val f a := by unfold val sbM; rw [pv_sbst h, pv_sbst h]

/-- The base chart of a gap. -/
def bas (ch : ℕ) : ℕ := if ch < 2 then ch else 5
def gof (ch : ℕ) : Fin 3 := if ch = 0 then 0 else if ch = 1 then 1 else 2

def sg12 (ch : ℕ) : List (List ℕ) :=
  match ch with
  | 2 => [[1], [0,1], [0,0,1], [0,0,0,1], [0,0,0,0,1], [0,0,0,0,0,1], [0,1,0,0,0,0,1], [0,0,0,0,0,0,0,1],
      [0,1,0,0,0,0,0,0,1], [0,1,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,0,1], [0,1,0,0,0,0,0,0,0,0,0,1]]
  | 3 => [[1], [0,1,0,0,0,0,2], [0,0,1], [0,0,0,1], [0,0,0,0,1], [0,0,0,0,0,1], [0,1,0,0,0,0,1], [0,0,0,0,0,0,0,1],
      [0,1,0,0,0,0,2,0,1], [0,1,0,0,0,0,1,0,0,1], [0,0,0,0,0,0,0,0,0,0,1], [0,1,0,0,0,0,1,0,0,0,0,1]]
  | 4 => [[1], [0,1,0,0,0,0,2], [0,0,1], [0,0,0,1], [0,0,0,0,1], [0,0,0,0,0,1], [0,0,0,0,0,0,1], [0,0,0,0,0,0,0,1],
      [0,0,0,0,0,0,2,0,1], [0,0,0,0,0,0,1,0,0,1], [0,0,0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,1,0,0,0,0,1]]
  | _ => [[1], [0,1], [0,0,1], [0,0,0,1], [0,0,0,0,1], [0,0,0,0,0,1], [0,0,0,0,0,0,1], [0,0,0,0,0,0,0,1],
      [0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,0,0,1]]

theorem sg12_ok {ch : ℕ} (hch : ch < 5) (r y z : ℝ) :
    List.Forall₂ (fun x s => x = pv (fR ch r y z) s) (fR (bas ch) r (tx (· * ·) ch y z).1 (tx (· * ·) ch y z).2) (sg12 ch) := by
  unfold fR bas tx
  interval_cases ch <;>
  · simp only [chL, sg12, Nat.reduceLT, if_true, if_false]
    repeat' first
      | exact List.Forall₂.nil
      | refine List.Forall₂.cons ?_ ?_
    all_goals (simp only [pv, pow_zero, pow_one, mul_one, one_mul]; try ring)

/-! ### The table of the further line -/

def A0 (g : Fin 3) : Mono := if g = 0 then u 8 else mul (u 8) (u 0)
def B0 (g : Fin 3) : Mono := if g = 0 then u 9 else mul (u 9) (u 0)
def D0 (g : Fin 3) : Mono := if g = 2 then mul (u 11) (u 0) else u 11
def dv (a b : Mono) : Mono := mul a (inv b)

def AN (g t : Fin 3) (p : Fin 2) : Mono :=
  if t = g + 1 then
    (if p = 1 then dv (mul (u 5) (NN g)) (A0 g) else dv (mul (mul (u 6) (u 6)) (mul (NN (g + 1)) (NN (g + 2)))) (A0 g))
  else if t = g + 2 then
    (if p = 0 then dv (mul (B0 g) (B0 g)) (mul (mul (MM (g + 1)) (MM (g + 2))) (A0 g))
      else dv (mul (mul (u 7) (u 7)) (mul (mul (NN (g + 1)) (NN (g + 2))) (mul (u 5) (NN g)))) (mul (mul (MM (g + 1)) (MM (g + 2))) (A0 g)))
  else
    (if p = 0 then dv (mul (mul (u 10) (u 10)) (mul (NN (g + 2)) (NN g))) (mul (mul (MM (g + 1)) (MM g)) (A0 g))
      else dv (mul (NN (g + 1)) (mul (mul (D0 g) (D0 g)) (u 5))) (mul (mul (MM (g + 1)) (MM g)) (A0 g)))

def DB (g : Fin 3) (side : Fin 2) (o : Fin 3) (l l' : Fin 4) : Mono :=
  if l = 3 then AN g (idx o l') (par (turns 0 l' - shift o g side))
  else if l' = 3 then AN g (idx o l) (par (turns 0 l - shift o g side))
  else DD o l l'

/-- The tables in a chart. -/
def GC (ch : ℕ) (o : Fin 3) (l : Fin 4) : Mono := red (sbM (sg12 ch) (GG o l))
def DC (ch : ℕ) (side : Fin 2) (o : Fin 3) (l l' : Fin 4) : Mono := red (sbM (sg12 ch) (DB (gof ch) side o l l'))

section
variable {c : Fin 3 → ℝ} (hc : Heights c)

/-- The last six factors for the gap `g`. -/
noncomputable def ex (c : Fin 3 → ℝ) (g : Fin 3) (x : ℝ) : List ℝ := (fR (if g = 0 then 0 else if g = 1 then 1 else 5) (c 1 / c 0) (c 2 / c 1) x).drop 6

theorem ff_ex (c : Fin 3 → ℝ) (g : Fin 3) (x : ℝ) :
    ff c (ex c g x) = fR (if g = 0 then 0 else if g = 1 then 1 else 5) (c 1 / c 0) (c 2 / c 1) x := by
  fin_cases g <;> rfl

theorem val_u (f : List ℝ) (k : ℕ) : val f (u k) = f.getD k 1 := by
  have : ∀ (f : List ℝ) k, pv f (un k) = f.getD k 1 := by
    intro f
    induction f with
    | nil => intro k; simp [pv]
    | cons x f ih =>
      intro k
      cases k with
      | zero => simp [un, pv, pv_nil]
      | succ k => simp [un, pv, ih]
  unfold val u; rw [this, pv_nil, div_one]

include hc

variable {x : ℝ} (x0 : 0 < x) (x1 : x < 1) (g : Fin 3)
include x0 x1

theorem ex_pos : Pos (ex c g x) := by
  have h0 := hc.pos 0; have h1 := hc.pos 1; have h2 := hc.pos 2
  have r0 : 0 < c 1 / c 0 := by positivity
  have t0 : 0 < c 2 / c 1 := by positivity
  have y0 : 0 < 1 - x := by linarith
  unfold ex fR
  generalize c 1 / c 0 = r at *
  generalize c 2 / c 1 = t at *
  fin_cases g <;>
  · intro w hw
    simp only [chL, List.drop, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, if_true, one_ne_zero, if_false, Fin.reduceEq, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> positivity

theorem v6 : val (ff c (ex c g x)) (u 6) = x := by rw [val_u]; fin_cases g <;> rfl
theorem v7 : val (ff c (ex c g x)) (u 7) = 1 - x := by rw [val_u]; fin_cases g <;> rfl

theorem v8 : val (ff c (ex c g x)) (A0 g) = den c g x / (c 0 * c 0) := by
  have h0 := (hc.pos 0).ne'; have h1 := (hc.pos 1).ne'; have s := hc.sum
  have hf := ff_pos hc (ex_pos hc x0 x1 g)
  have e : 1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1) = 1 / c 0 := by field_simp; linarith
  unfold den
  fin_cases g
  · show val _ (u 8) = (c 0 + x ^ 2 * (c 1 * c 2)) / _
    rw [val_u]
    show (1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1)) + x * x * (c 1 / c 0 * (c 1 / c 0 * (c 2 / c 1))) = _
    rw [e]; field_simp
  · show val _ (mul (u 8) (u 0)) = (c 1 + x ^ 2 * (c 2 * c 0)) / _
    rw [val_mul hf, val_u, val_u]
    show ((1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1)) + x * x * (c 2 / c 1)) * (c 1 / c 0) = _
    rw [e]; field_simp
  · show val _ (mul (u 8) (u 0)) = (c 2 + x ^ 2 * (c 0 * c 1)) / _
    rw [val_mul hf, val_u, val_u]
    show ((1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1)) * (c 2 / c 1) + x * x) * (c 1 / c 0) = _
    rw [e]; field_simp

theorem v9 : val (ff c (ex c g x)) (B0 g) = (c g + x * (c (g + 1) * c (g + 2))) / (c 0 * c 0) := by
  have h0 := (hc.pos 0).ne'; have h1 := (hc.pos 1).ne'; have s := hc.sum
  have hf := ff_pos hc (ex_pos hc x0 x1 g)
  have e : 1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1) = 1 / c 0 := by field_simp; linarith
  fin_cases g
  · show val _ (u 9) = (c 0 + x * (c 1 * c 2)) / _
    rw [val_u]
    show (1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1)) + x * (c 1 / c 0 * (c 1 / c 0 * (c 2 / c 1))) = _
    rw [e]; field_simp
  · show val _ (mul (u 9) (u 0)) = (c 1 + x * (c 2 * c 0)) / _
    rw [val_mul hf, val_u, val_u]
    show ((1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1)) + x * (c 2 / c 1)) * (c 1 / c 0) = _
    rw [e]; field_simp
  · show val _ (mul (u 9) (u 0)) = (c 2 + x * (c 0 * c 1)) / _
    rw [val_mul hf, val_u, val_u]
    show ((1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1)) * (c 2 / c 1) + x) * (c 1 / c 0) = _
    rw [e]; field_simp

theorem v10 : val (ff c (ex c g x)) (u 10) = (1 - x * c (g + 1)) / c 0 := by
  have h0 := (hc.pos 0).ne'; have h1 := (hc.pos 1).ne'; have s := hc.sum
  rw [val_u]
  fin_cases g
  · show 1 + c 1 / c 0 * (c 2 / c 1) + c 1 / c 0 * (1 - x) = (1 - x * c 1) / c 0
    field_simp; linarith
  · show 1 + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1) * (1 - x) = (1 - x * c 2) / c 0
    field_simp; linarith
  · show 1 - x + c 1 / c 0 + c 1 / c 0 * (c 2 / c 1) = (1 - x * c 0) / c 0
    field_simp; linarith

theorem v11 : val (ff c (ex c g x)) (D0 g) = (c g + x * c (g + 2)) / c 0 := by
  have h0 := (hc.pos 0).ne'; have h1 := (hc.pos 1).ne'
  have hf := ff_pos hc (ex_pos hc x0 x1 g)
  fin_cases g
  · show val _ (u 11) = (c 0 + x * c 2) / c 0
    rw [val_u]
    show 1 + x * (c 1 / c 0 * (c 2 / c 1)) = _
    field_simp
  · show val _ (u 11) = (c 1 + x * c 0) / c 0
    rw [val_u]
    show c 1 / c 0 + x = _
    field_simp
  · show val _ (mul (u 11) (u 0)) = (c 2 + x * c 1) / c 0
    rw [val_mul hf, val_u, val_u]
    show (c 2 / c 1 + x) * (c 1 / c 0) = _
    field_simp

theorem val_AN (t : Fin 3) (p : Fin 2) : ang c g x t p = val (ff c (ex c g x)) (AN g t p) := by
  have he := ex_pos hc x0 x1 g
  have hf := ff_pos hc he
  have h0 := (hc.pos 0).ne'
  have m0 := (m_pos hc g).ne'; have m1 := (m_pos hc (g + 1)).ne'; have m2 := (m_pos hc (g + 2)).ne'
  have hd : den c g x ≠ 0 := by
    have a := hc.pos g; have b := hc.pos (g + 1); have d := hc.pos (g + 2)
    unfold den; positivity
  unfold ang AN dv
  split_ifs <;> simp only [val_mul hf, val_inv, val_NN hc he, val_MM hc he, val_F hc he, v6 hc x0 x1, v7 hc x0 x1, v8 hc x0 x1,
    v9 hc x0 x1, v10 hc x0 x1, v11 hc x0 x1] <;> field_simp

theorem val_DB (side : Fin 2) (o : Fin 3) (l l' : Fin 4) : dc c g x side o l l' = val (ff c (ex c g x)) (DB g side o l l') := by
  by_cases h : l = 3
  · unfold dc DB; rw [ite_eq_left h, ite_eq_left h]; exact val_AN hc x0 x1 g _ _
  · by_cases h' : l' = 3
    · unfold dc DB; rw [ite_eq_right h, ite_eq_right h, ite_eq_left h', ite_eq_left h']; exact val_AN hc x0 x1 g _ _
    · rw [val_DD hc (ex_pos hc x0 x1 g) g x side o h h']; unfold DB; rw [ite_eq_right h, ite_eq_right h']

omit x0 x1 in
/-- The tables in a chart have the right values. -/
theorem chart_ok {ch : ℕ} (hch : ch < 5) {y z : ℝ} (y0 : 0 < y) (z0 : 0 < z) (x1 : x < 1)
    (ht : (tx (· * ·) ch y z).1 = c 2 / c 1) (hx : (tx (· * ·) ch y z).2 = x) :
    Pos (fR ch (c 1 / c 0) y z) ∧ (∀ o l, hn c o l = val (fR ch (c 1 / c 0) y z) (GC ch o l)) ∧
      ∀ side o l l', dc c (gof ch) x side o l l' = val (fR ch (c 1 / c 0) y z) (DC ch side o l l') := by
  have h0 := hc.pos 0; have h1 := hc.pos 1; have h2 := hc.pos 2
  have x0 : 0 < x := by
    rw [← hx]; unfold tx; interval_cases ch <;> simp only <;> positivity
  have w : 0 < 1 - (tx (· * ·) ch y z).2 := by rw [hx]; linarith
  have hp : Pos (fR ch (c 1 / c 0) y z) := by
    have r0 : 0 < c 1 / c 0 := by positivity
    generalize c 1 / c 0 = r at *
    unfold fR
    clear hx ht
    interval_cases ch <;>
    · simp only [tx] at w
      intro w' hw
      simp only [chL, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
  have hs := sg12_ok hch (c 1 / c 0) y z
  rw [ht, hx] at hs
  have eb : fR (bas ch) (c 1 / c 0) (c 2 / c 1) x = ff c (ex c (gof ch) x) := by
    rw [ff_ex]; interval_cases ch <;> rfl
  rw [eb] at hs
  refine ⟨hp, fun o l => ?_, fun side o l l' => ?_⟩
  · unfold GC; rw [val_red hp, val_sbM hs]; exact val_GG hc (ex_pos hc x0 x1 _) o l
  · unfold DC; rw [val_red hp, val_sbM hs]; exact val_DB hc x0 x1 _ side o l l'
end

def four : List (Fin 4) := [0, 1, 2, 3]
/-- The words in chart `ch` for the caps 4 to 7 and all orders and places. -/
def mkW (ch : ℕ) (c0 : Fin 3) : List (List (List Wd)) :=
  [4, 5, 6, 7].map fun cap => [((0 : Fin 3), (0 : Fin 2)), (1, 0), (2, 0), (c0, 1)].map fun i => allWords (DC ch i.2 i.1) (GC ch i.1) four cap

end Chk
end FiveUntouched
