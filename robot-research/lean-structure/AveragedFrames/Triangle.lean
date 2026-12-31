import OverlapIslands.Poly

/-!
# A checker for "this form in three variables is nonnegative for nonnegative values"

`val2 F X Y Z = ∑ₖ Zᵏ val (F k) X Y`: a list of forms in two variables.  If all coefficients are `≥ 0`, so is the value.  If not, the triangle is cut in two through the middle of the side `X, Y`
(`Y ↦ X + 2Y` as in `OverlapIslands.chk`, and `Z ↦ 2Z`), and `X` and `Z` are exchanged (`tp`), so that the next cut takes the side opposite to the new corner.
`form3`: the form that belongs to `∑ ℓⱼ zʲ` for a linear form `z`.
-/

namespace AveragedFrames

open OverlapIslands

/-- `∑ₖ Zᵏ val (F k) X Y`. -/
noncomputable def val2 : List (List ℤ) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | r :: F, X, Y, Z => val r X Y + Z * val2 F X Y Z

/-- Rows of the lengths `n + 1, n, …, 1`. -/
def shp : ℕ → List (List ℤ) → Bool
  | 0, F => match F with
    | [[_]] => true
    | _ => false
  | n + 1, F => match F with
    | [] => false
    | r :: F => r.length == n + 2 && shp n F

lemma shp_zero {F : List (List ℤ)} (h : shp 0 F = true) : ∃ a, F = [[a]] := by
  unfold shp at h; split at h
  · exact ⟨_, rfl⟩
  · simp at h

lemma shp_succ {n : ℕ} {F : List (List ℤ)} (h : shp (n + 1) F = true) : ∃ r G, F = r :: G ∧ r.length = n + 2 ∧ shp n G = true := by
  unfold shp at h
  cases F with
  | nil => simp at h
  | cons r G => simp at h; exact ⟨r, G, rfl, h.1, h.2⟩

/-! ### Exchange of `X` and `Z` -/

/-- A new first column. -/
def zc : List ℤ → List (List ℤ) → List (List ℤ)
  | [], _ => []
  | a :: r, [] => [a] :: zc r []
  | a :: r, q :: Q => (a :: q) :: zc r Q

/-- Exchange. -/
def tp : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: F => zc r (tp F)

lemma zc_ok (n : ℕ) : ∀ (r : List ℤ) (Q : List (List ℤ)), r.length = n + 2 → shp n Q = true →
    shp (n + 1) (zc r Q) = true ∧ ∀ X Y Z, val2 (zc r Q) Z Y X = val r X Y + Z * val2 Q Z Y X := by
  induction n with
  | zero =>
    intro r Q hr hQ
    obtain ⟨a, rfl⟩ := shp_zero hQ
    obtain ⟨b, c, rfl⟩ := List.length_eq_two.1 hr
    refine ⟨by simp [zc, shp], fun X Y Z => ?_⟩
    simp [zc, val2, val]; ring
  | succ n ih =>
    intro r Q hr hQ
    obtain ⟨q, G, rfl, hq, hG⟩ := shp_succ hQ
    cases r with
    | nil => simp at hr
    | cons b r =>
      have hr : r.length = n + 2 := by simpa using hr
      obtain ⟨h1, h2⟩ := ih r G hr hG
      refine ⟨by simp only [zc]; unfold shp; simp [hq, h1], fun X Y Z => ?_⟩
      simp only [zc, val2, val, h2, hq, hr]; ring

lemma tp_ok (n : ℕ) : ∀ F : List (List ℤ), shp n F = true → shp n (tp F) = true ∧ ∀ X Y Z, val2 (tp F) Z Y X = val2 F X Y Z := by
  induction n with
  | zero => intro F h; obtain ⟨a, rfl⟩ := shp_zero h; exact ⟨by simp [tp, zc, shp], fun X Y Z => by simp [tp, zc, val2, val]⟩
  | succ n ih =>
    intro F h
    obtain ⟨r, G, rfl, hr, hG⟩ := shp_succ h
    obtain ⟨h1, h2⟩ := ih G hG
    obtain ⟨h3, h4⟩ := zc_ok n r (tp G) hr h1
    exact ⟨h3, fun X Y Z => by simp only [tp, val2, h4, h2]⟩

/-! ### The checker -/

/-- `Y ↦ X + 2 Y`, `Z ↦ 2 Z`; the rows get the factors `s, 2s, 4s, …`. -/
def cut : ℤ → List (List ℤ) → List (List ℤ)
  | _, [] => []
  | s, r :: F => sm s (tr 1 2 [] r) :: cut (2 * s) F

/-- `X ↔ Y`. -/
def rv (F : List (List ℤ)) : List (List ℤ) := F.map List.reverse

lemma sm_val (s : ℤ) (c : List ℤ) (X Y : ℝ) : val (sm s c) X Y = s * val c X Y := by
  have l : ∀ c, (sm s c).length = c.length := fun c => by induction c with
    | nil => rfl
    | cons c cs ih => simp [sm, ih]
  induction c with
  | nil => simp [sm, val]
  | cons c cs ih => simp only [sm, val, ih, l]; push_cast; ring

lemma cut_val (s : ℤ) (F : List (List ℤ)) (X Y Z : ℝ) : val2 (cut s F) X Y Z = s * val2 F X (X + 2 * Y) (2 * Z) := by
  induction F generalizing s with
  | nil => simp [cut, val2]
  | cons r F ih => simp only [cut, val2, sm_val, sub_val, ih]; push_cast; ring_nf

lemma rv_val (F : List (List ℤ)) (X Y Z : ℝ) : val2 (rv F) X Y Z = val2 F Y X Z := by
  induction F with
  | nil => rfl
  | cons r F ih => simp only [rv, List.map_cons, val2, val_reverse] at ih ⊢; rw [ih]

/-- **The checker**: at most `d` cuts in a row. -/
def chk3 (n : ℕ) : ℕ → List (List ℤ) → Bool
  | 0, F => F.all allNN
  | d + 1, F => F.all allNN || (shp n (cut 1 F) && shp n (cut 1 (rv F)) && chk3 n d (tp (cut 1 F)) && chk3 n d (tp (cut 1 (rv F))))

lemma all_val {F : List (List ℤ)} (h : F.all allNN = true) {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) : 0 ≤ val2 F X Y Z := by
  induction F with
  | nil => simp [val2]
  | cons r F ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := allNN_val h.1 hX hY
    have := ih h.2
    simp only [val2]; positivity

theorem chk3_val {n d : ℕ} {F : List (List ℤ)} (h : chk3 n d F = true) {X Y Z : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) : 0 ≤ val2 F X Y Z := by
  induction d generalizing F X Y Z with
  | zero => exact all_val h hX hY hZ
  | succ d ih =>
    simp only [chk3, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨⟨⟨s1, s2⟩, h1⟩, h2⟩
    · exact all_val h hX hY hZ
    · have k : ∀ (F : List (List ℤ)) (X Y : ℝ), shp n (cut 1 F) = true → chk3 n d (tp (cut 1 F)) = true → 0 ≤ X → X ≤ Y → 0 ≤ val2 F X Y Z := by
        intro F X Y s h hX hXY
        have := ih h (X := Z / 2) (Y := (Y - X) / 2) (Z := X) (by linarith) (by linarith) hX
        rw [(tp_ok n _ s).2, cut_val] at this
        convert this using 1; push_cast; rw [one_mul]; congr 1 <;> ring
      rcases le_total X Y with e | e
      · exact k F X Y s1 h1 hX e
      · have := k (rv F) Y X s2 h2 hY e
        rwa [rv_val] at this

/-- The two halves. -/
def hA (F : List (List ℤ)) : List (List ℤ) := tp (cut 1 F)
def hB (F : List (List ℤ)) : List (List ℤ) := tp (cut 1 (rv F))

/-- The checker in two parts (this saves memory). -/
lemma chk3_two {n d : ℕ} {F : List (List ℤ)} (s1 : shp n (cut 1 F) = true) (s2 : shp n (cut 1 (rv F)) = true) (h1 : chk3 n d (hA F) = true)
    (h2 : chk3 n d (hB F) = true) : chk3 n (d + 1) F = true := by
  unfold hA at h1; unfold hB at h2
  simp only [chk3, s1, s2, h1, h2, Bool.and_self, Bool.or_true]

/-! ### Forms -/

/-- Sum of two lists of the same length. -/
def ad : List ℤ → List ℤ → List ℤ
  | a :: r, b :: s => (a + b) :: ad r s
  | _, _ => []

lemma ad_ok : ∀ r s : List ℤ, r.length = s.length → (ad r s).length = r.length ∧ ∀ X Y, val (ad r s) X Y = val r X Y + val s X Y := by
  intro r
  induction r with
  | nil => intro s h; cases s with
    | nil => simp [ad, val]
    | cons => simp at h
  | cons a r ih => intro s h; cases s with
    | nil => simp at h
    | cons b s =>
      have h : r.length = s.length := by simpa using h
      obtain ⟨h1, h2⟩ := ih s h
      refine ⟨by simp [ad, h1], fun X Y => ?_⟩
      simp only [ad, val, h2, h1, h]; push_cast; ring

/-- Sum of two forms of the same degree. -/
def ad2 : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | r :: F, s :: G => ad r s :: ad2 F G
  | _, _ => []

lemma ad2_ok (n : ℕ) : ∀ F G : List (List ℤ), shp n F = true → shp n G = true → shp n (ad2 F G) = true ∧ ∀ X Y Z, val2 (ad2 F G) X Y Z = val2 F X Y Z + val2 G X Y Z := by
  induction n with
  | zero =>
    intro F G h h'
    obtain ⟨a, rfl⟩ := shp_zero h; obtain ⟨b, rfl⟩ := shp_zero h'
    exact ⟨by simp [ad2, ad, shp], fun X Y Z => by simp [ad2, ad, val2, val]⟩
  | succ n ih =>
    intro F G h h'
    obtain ⟨r, F, rfl, hr, hF⟩ := shp_succ h; obtain ⟨s, G, rfl, hs, hG⟩ := shp_succ h'
    obtain ⟨h1, h2⟩ := ih F G hF hG
    obtain ⟨h3, h4⟩ := ad_ok r s (by omega)
    refine ⟨by simp only [ad2]; unfold shp; simp [h3, hr, h1], fun X Y Z => ?_⟩
    simp only [ad2, val2, h4, h2]; ring

/-- Product with the linear form `a X + b Y + c Z`. -/
def lm (a b c : ℤ) (F : List (List ℤ)) : List (List ℤ) :=
  ad2 (F.map (fun r => sm a (0 :: r)) ++ [[0]]) (ad2 (F.map (fun r => sm b (r ++ [0])) ++ [[0]]) (List.replicate (F.length + 1) 0 :: F.map (sm c)))

lemma sm_length (s : ℤ) (c : List ℤ) : (sm s c).length = c.length := by
  induction c with
  | nil => rfl
  | cons c cs ih => simp [sm, ih]

lemma zeros_val (k : ℕ) (X Y : ℝ) : val (List.replicate k 0) X Y = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, val, ih]

lemma shp_length {n : ℕ} {F : List (List ℤ)} (h : shp n F = true) : F.length = n + 1 := by
  induction n generalizing F with
  | zero => obtain ⟨a, rfl⟩ := shp_zero h; rfl
  | succ n ih => obtain ⟨r, G, rfl, -, hG⟩ := shp_succ h; simp [ih hG]

lemma lm_ok {n : ℕ} (a b c : ℤ) {F : List (List ℤ)} (h : shp n F = true) :
    shp (n + 1) (lm a b c F) = true ∧ ∀ X Y Z, val2 (lm a b c F) X Y Z = (a * X + b * Y + c * Z) * val2 F X Y Z := by
  have x1 : ∀ n F, shp n F = true → shp (n + 1) (F.map (fun r => sm a (0 :: r)) ++ [[0]]) = true := by
    intro n; induction n with
    | zero => intro F h; obtain ⟨d, rfl⟩ := shp_zero h; simp [shp, sm]
    | succ n ih => intro F h; obtain ⟨r, G, rfl, hr, hG⟩ := shp_succ h; have := ih G hG; unfold shp; simp [sm_length, hr] at this ⊢; exact this
  have x2 : ∀ n F, shp n F = true → shp (n + 1) (F.map (fun r => sm b (r ++ [0])) ++ [[0]]) = true := by
    intro n; induction n with
    | zero => intro F h; obtain ⟨d, rfl⟩ := shp_zero h; simp [shp, sm]
    | succ n ih => intro F h; obtain ⟨r, G, rfl, hr, hG⟩ := shp_succ h; have := ih G hG; unfold shp; simp [sm_length, hr] at this ⊢; exact this
  have x3 : ∀ n F, shp n F = true → shp n (F.map (sm c)) = true := by
    intro n; induction n with
    | zero => intro F h; obtain ⟨d, rfl⟩ := shp_zero h; simp [shp, sm]
    | succ n ih => intro F h; obtain ⟨r, G, rfl, hr, hG⟩ := shp_succ h; have := ih G hG; unfold shp; simp [sm_length, hr] at this ⊢; exact this
  have x3' : shp (n + 1) (List.replicate (F.length + 1) 0 :: F.map (sm c)) = true := by unfold shp; simp [shp_length h, x3 n F h]
  have v1 : ∀ (F : List (List ℤ)) X Y Z, val2 (F.map (fun r => sm a (0 :: r)) ++ [[0]]) X Y Z = a * X * val2 F X Y Z := by
    intro F X Y Z; induction F with
    | nil => simp [val2, val]
    | cons r F ih => simp only [List.map_cons, List.cons_append, val2, ih, sm_val, val]; push_cast; ring
  have v2 : ∀ (F : List (List ℤ)) X Y Z, val2 (F.map (fun r => sm b (r ++ [0])) ++ [[0]]) X Y Z = b * Y * val2 F X Y Z := by
    intro F X Y Z; induction F with
    | nil => simp [val2, val]
    | cons r F ih => simp only [List.map_cons, List.cons_append, val2, ih, sm_val, val_append, val]; push_cast; simp; ring
  have v3 : ∀ (F : List (List ℤ)) X Y Z, val2 (F.map (sm c)) X Y Z = c * val2 F X Y Z := by
    intro F X Y Z; induction F with
    | nil => simp [val2]
    | cons r F ih => simp only [List.map_cons, val2, ih, sm_val]; ring
  obtain ⟨p1, p2⟩ := ad2_ok _ _ _ (x2 n F h) x3'
  obtain ⟨p3, p4⟩ := ad2_ok _ _ _ (x1 n F h) p1
  refine ⟨p3, fun X Y Z => ?_⟩
  unfold lm
  rw [p4, p2, v1, v2]; simp only [val2, zeros_val, v3]; ring

/-- `t (2X + 2Y + 2Z)ⁿ`. -/
def sp (t : ℤ) : ℕ → List (List ℤ)
  | 0 => [[t]]
  | n + 1 => lm 2 2 2 (sp t n)

lemma sp_ok (t : ℤ) (n : ℕ) : shp n (sp t n) = true ∧ ∀ X Y Z, val2 (sp t n) X Y Z = t * (2 * X + 2 * Y + 2 * Z) ^ n := by
  induction n with
  | zero => exact ⟨by simp [sp, shp], fun X Y Z => by simp [sp, val2, val]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := lm_ok 2 2 2 ih.1
    exact ⟨h1, fun X Y Z => by simp only [sp, h2, ih.2]; push_cast; ring⟩

/-- `∑ ℓⱼ zʲ (2X + 2Y + 2Z)ⁿ⁻ʲ` for `z = a X + b Y + c Z`. -/
def form3 (a b c : ℤ) : List ℤ → List (List ℤ)
  | [] => []
  | [t] => [[t]]
  | t :: u :: l => ad2 (sp t (l.length + 1)) (lm a b c (form3 a b c (u :: l)))

lemma form3_ok (a b c : ℤ) (l : List ℤ) : ∀ t, shp l.length (form3 a b c (t :: l)) = true ∧
    ∀ X Y Z, X + Y + Z = 1 → val2 (form3 a b c (t :: l)) X Y Z = 2 ^ l.length * pe (t :: l) ((a * X + b * Y + c * Z) / 2) := by
  induction l with
  | nil => intro t; exact ⟨by simp [form3, shp], fun X Y Z _ => by simp [form3, val2, val]⟩
  | cons u l ih =>
    intro t
    obtain ⟨h1, h2⟩ := lm_ok a b c (ih u).1
    obtain ⟨h3, h4⟩ := sp_ok t (l.length + 1)
    obtain ⟨h5, h6⟩ := ad2_ok _ _ _ h3 h1
    refine ⟨h5, fun X Y Z h => ?_⟩
    have e : 2 * X + 2 * Y + 2 * Z = 2 := by linarith
    rw [form3, h6, h4, h2, (ih u).2 X Y Z h, e, pe_cons t, List.length_cons]; ring

/-- The form for `p(z₁) + p(z₂) + p(z₃) - t`, with the sides given by three linear forms. -/
def tri3 (u v w : ℤ × ℤ × ℤ) (t : ℤ) (l : List ℤ) : List (List ℤ) :=
  ad2 (form3 u.1 u.2.1 u.2.2 l) (ad2 (form3 v.1 v.2.1 v.2.2 l) (ad2 (form3 w.1 w.2.1 w.2.2 l) (sp (-t) (l.length - 1))))

lemma tri3_val {u v w : ℤ × ℤ × ℤ} {t : ℤ} {l : List ℤ} (hl : l ≠ []) {n d : ℕ} (h : chk3 n d (tri3 u v w t l) = true) {X Y Z : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (h1 : X + Y + Z = 1) :
    (t : ℝ) ≤ pe l ((u.1 * X + u.2.1 * Y + u.2.2 * Z) / 2) + pe l ((v.1 * X + v.2.1 * Y + v.2.2 * Z) / 2) + pe l ((w.1 * X + w.2.1 * Y + w.2.2 * Z) / 2) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hl
  have := chk3_val h hX hY hZ
  obtain ⟨u1, u2⟩ := form3_ok u.1 u.2.1 u.2.2 l a
  obtain ⟨v1, v2⟩ := form3_ok v.1 v.2.1 v.2.2 l a
  obtain ⟨w1, w2⟩ := form3_ok w.1 w.2.1 w.2.2 l a
  obtain ⟨s1, s2⟩ := sp_ok (-t) l.length
  obtain ⟨a1, a2⟩ := ad2_ok _ _ _ w1 s1
  obtain ⟨b1, b2⟩ := ad2_ok _ _ _ v1 a1
  obtain ⟨c1, c2⟩ := ad2_ok _ _ _ u1 b1
  have e : tri3 u v w t (a :: l) = ad2 (form3 u.1 u.2.1 u.2.2 (a :: l)) (ad2 (form3 v.1 v.2.1 v.2.2 (a :: l)) (ad2 (form3 w.1 w.2.1 w.2.2 (a :: l)) (sp (-t) l.length))) := by
    simp [tri3]
  have e2 : 2 * X + 2 * Y + 2 * Z = 2 := by linarith
  rw [e, c2, b2, a2, u2 X Y Z h1, v2 X Y Z h1, w2 X Y Z h1, s2, e2] at this
  have p : (0 : ℝ) < 2 ^ l.length := by positivity
  push_cast at this
  have : 0 ≤ (2 : ℝ) ^ l.length * (pe (a :: l) ((u.1 * X + u.2.1 * Y + u.2.2 * Z) / 2) + pe (a :: l) ((v.1 * X + v.2.1 * Y + v.2.2 * Z) / 2)
    + pe (a :: l) ((w.1 * X + w.2.1 * Y + w.2.2 * Z) / 2) - t) := by linarith
  have := (mul_nonneg_iff_of_pos_left p).1 this
  linarith

end AveragedFrames
