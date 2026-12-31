import TwelveEquality.Clauses

/-!
# The clauses hold in every `World` that is not `Known` (math-model 047b)

As `TwelveInterior/Sound.lean`, with twelve rays; new: `used_true` and `known_true`.
-/

namespace TwelveEquality

open TwelveInterior hiding World Search pairs cands goods Desc Val hP hD hQ hL nz perp_oct ex_sum ex_neg val_oc form form_add
  form_mul form_one form_zero value_form sum_form sum_nonpos lin_false diff_false hLe two_labels desc_true mem_pairs candA candB
  candC candT candM candO row_true val_ax val_row not_all_of_lin

/-- The clause `A` holds in every world of the instance whose rays are not those of the two systems. -/
def Val (I : Inst) (A : ℕ) : Prop := ∀ p, World (oc I.C) p → ¬Known p → True' I.n (I.H p) A

variable {c : ℕ → ℕ} {p : ℕ → ℝ × ℝ} {C : ℕ}

lemma lt12_iff {x : ℕ} : lt12 x = true ↔ x < 12 := blt_iff

section Codes2
variable {x y i : ℕ} (hx : x < 12) (hy : y < 12) (hi : i < 4)
include hx hy

lemma hP : Hold c p (cP x y) ↔ Perp p x y := by
  unfold cP; cases h : Nat.blt x y <;> simp only [Bool.cond_true, Bool.cond_false]
  · rw [hold0 (by omega) (by omega), perp_comm]
  · rw [hold0 (by omega) (by omega)]
lemma hD : Hold c p (cD x y) ↔ Edge c p x y := by
  unfold cD; cases h : Nat.blt x y <;> simp only [Bool.cond_true, Bool.cond_false]
  · rw [hold1 (by omega) (by omega), edge_comm]
  · rw [hold1 (by omega) (by omega)]
include hi
lemma hQ : Hold c p (cQ i x y) ↔ Eqv p i x y := by
  unfold cQ; cases h : Nat.blt x y <;> simp only [Bool.cond_true, Bool.cond_false]
  · rw [hold2 (by omega) (by omega) (by omega), eqv_comm]
  · rw [hold2 (by omega) (by omega) (by omega)]
lemma hL : Hold c p (cL i x y) ↔ Leq p i x y := hold3 (by omega) (by omega) (by omega)
end Codes2

/-! ### The small clauses -/

section Small
variable (hp : World (oc C) p)
include hp

lemma nz {x : ℕ} (hx : x < 12) : Nz (p x) := hp.ne x hx

lemma perp_oct {x y : ℕ} (hx : x < 12) (hy : y < 12) (h : Perp p x y) : oc C x ≠ oc C y := by
  have := (perp_facts (nz hp hx) (nz hp hy) h).1
  rwa [hp.oct x hx, hp.oct y hy] at this

lemma ex_sum {x y : ℕ} (hx : x < 12) (hy : y < 12) (h : Perp p x y) :
    Real.exp (ex C p true x y) + Real.exp (ex C p false x y) = 1 := by
  have := (perp_facts (nz hp hx) (nz hp hy) h).2
  rw [hp.oct x hx, hp.oct y hy] at this
  exact this

lemma ex_neg {x y : ℕ} (hx : x < 12) (hy : y < 12) (h : Perp p x y) (b : Bool) : ex C p b x y < 0 := by
  have h1 := ex_sum hp hx hy h
  have a := Real.exp_pos (ex C p true x y); have b' := Real.exp_pos (ex C p false x y)
  cases b <;> exact Real.exp_lt_one_iff.1 (by linarith)

lemma val_oc {x i : ℕ} (hx : x < 12) : val i (p x) = if pos (oc C x) i then lg i (p x) else -lg i (p x) := by
  unfold val; rw [hp.oct x hx]
end Small

/-! ### Linear certificates -/

section Linear
variable (hp : World (oc C) p)

lemma cyc_mem {i : ℕ} : cyc i = 1 ∨ cyc i = 2 ∨ cyc i = 3 := by unfold cyc; omega

/-- The linear form with coefficients `f v` at `log|s|` and `g v` at `log|t|` of the ray `v`. -/
noncomputable def form (p : ℕ → ℝ × ℝ) (f g : ℕ → ℤ) : ℝ :=
  ∑ v ∈ Finset.range 12, ((f v : ℝ) * Real.log |(p v).1| + (g v : ℝ) * Real.log |(p v).2|)

lemma form_add (f g f' g' : ℕ → ℤ) : form p (fun v => f v + f' v) (fun v => g v + g' v) =
    form p f g + form p f' g' := by
  unfold form; rw [← Finset.sum_add_distrib]; congr 1; ext v; push_cast; ring

lemma form_mul (m : ℤ) (f g : ℕ → ℤ) : form p (fun v => m * f v) (fun v => m * g v) = m * form p f g := by
  unfold form; rw [Finset.mul_sum]; congr 1; ext v; push_cast; ring

lemma form_one {x : ℕ} (hx : x < 12) (a b : ℤ) : form p (fun v => bif v == x then a else 0)
    (fun v => bif v == x then b else 0) = a * Real.log |(p x).1| + b * Real.log |(p x).2| := by
  unfold form
  rw [Finset.sum_eq_single x]
  · simp
  · intro v _ h
    have : (v == x) = false := by simpa using h
    simp [this]
  · intro h; exact absurd (Finset.mem_range.2 hx) h

include hp in
lemma value_form {r : Row} (h : rowGood r = true) :
    r.value C p = form p (fun v => r.coef C al v) (fun v => r.coef C be v) := by
  cases r with
  | q i x y =>
    simp only [rowGood, Bool.and_eq_true, blt_iff] at h
    obtain ⟨⟨⟨hx, hy⟩, h1⟩, h2⟩ := h
    have hi : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    have e : ∀ f : ℕ → ℤ, (fun v => (Row.q i x y).coef C f v) = fun v =>
        (bif v == x then (bif pos (oc C x) i then f i else -f i) else 0) +
        (-1) * (bif v == y then (bif pos (oc C y) i then f i else -f i) else 0) := fun f => by
      ext v; simp only [Row.coef]; ring
    rw [e, e, form_add, form_mul, form_one hx, form_one hy, Row.value, val_oc hp hx, val_oc hp hy,
      lg_split hi, lg_split hi]
    cases pos (oc C x) i <;> cases pos (oc C y) i <;> simp <;> ring
  | e b x y =>
    simp only [rowGood, Bool.and_eq_true, blt_iff] at h
    have e : ∀ f : ℕ → ℤ, (fun v => (Row.e b x y).coef C f v) = fun v =>
        (bif v == x then (bif b then f (cyc (lab C x y)) else -f (cyc (cyc (lab C x y)))) else 0) +
        (bif v == y then (bif b then f (cyc (lab C x y)) else -f (cyc (cyc (lab C x y)))) else 0) := fun f => rfl
    rw [e, e, form_add, form_one h.1, form_one h.2, Row.value, ex, lg_split cyc_mem, lg_split cyc_mem,
      lg_split cyc_mem, lg_split cyc_mem]
    cases b <;> simp <;> ring

/-- The sum of the rows. -/
noncomputable def sumV (C : ℕ) (p : ℕ → ℝ × ℝ) : List (ℤ × Row) → ℝ
  | [] => 0
  | (m, r) :: l => m * r.value C p + sumV C p l

include hp in
lemma sum_form {l : List (ℤ × Row)} (h : goods l = true) :
    sumV C p l = form p (fun v => total C al v l) (fun v => total C be v l) := by
  induction l with
  | nil => simp [sumV, total, form]
  | cons a l ih =>
    obtain ⟨m, r⟩ := a
    simp only [goods, Bool.and_eq_true] at h
    simp only [sumV, total]
    rw [form_add, form_mul, ih h.2, value_form hp h.1]

lemma form_zero {f g : ℕ → ℤ} (h : ∀ v < 12, f v = 0 ∧ g v = 0) : form p f g = 0 := by
  unfold form
  refine Finset.sum_eq_zero fun v hv => ?_
  obtain ⟨a, b⟩ := h v (Finset.mem_range.1 hv)
  rw [a, b]; simp

include hp in
/-- True rows: the sum is not positive, and negative if a strict row has a positive factor. -/
lemma sum_nonpos {l : List (ℤ × Row)} (h : goods l = true) (hs : signs l = true)
    (ht : ∀ a ∈ l, a.2.True C p) : sumV C p l ≤ 0 ∧ (strict l = true → sumV C p l < 0) := by
  induction l with
  | nil => simp [sumV, strict]
  | cons a l ih =>
    obtain ⟨m, r⟩ := a
    simp only [goods, signs, Bool.and_eq_true] at h hs
    obtain ⟨i1, i2⟩ := ih h.2 hs.2 fun a ha => ht a (List.mem_cons_of_mem _ ha)
    have t := ht (m, r) (by simp)
    cases r with
    | q i x y =>
      have hg := h.1
      simp only [rowGood, Bool.and_eq_true, blt_iff] at hg
      have t' : Eqv p i x y := (hQ hg.1.1.1 hg.1.1.2 hg.1.2).1 t
      have z : Row.value C p (.q i x y) = 0 := sub_eq_zero.2 t'
      simp only [sumV, strict, z, mul_zero, zero_add, Bool.false_or]
      exact ⟨i1, i2⟩
    | e b x y =>
      have hg := h.1
      simp only [rowGood, Bool.and_eq_true, blt_iff] at hg
      have t' : Perp p x y := (hP hg.1 hg.2).1 t
      have z : Row.value C p (.e b x y) < 0 := ex_neg hp hg.1 hg.2 t' b
      have m0 : (0 : ℝ) ≤ m := by exact_mod_cast of_decide_eq_true hs.1
      simp only [sumV, strict, Bool.or_eq_true]
      refine ⟨by nlinarith, fun h => ?_⟩
      rcases h with h | h
      · have : (0 : ℝ) < m := by exact_mod_cast of_decide_eq_true h
        nlinarith
      · have := i2 h; nlinarith

lemma not_all_of_lin {l : List (ℤ × Row)} (h : ¬∀ a ∈ l, a.2.True C p) :
    ∃ s ∈ negs l, LitC (oc C) p s := by
  push Not at h
  obtain ⟨a, ha, h⟩ := h
  exact ⟨2 * a.2.code + 1, List.mem_map.2 ⟨a, ha, rfl⟩, litC_neg.2 h⟩

include hp in
lemma lin_false {l : List (ℤ × Row)} (h1 : goods l = true) (h2 : signs l = true) (h3 : strict l = true)
    (h4 : zeros C l 12 = true) (ht : ∀ a ∈ l, a.2.True C p) : False := by
  have := (sum_nonpos hp h1 h2 ht).2 h3
  rw [sum_form hp h1, form_zero (zeros_iff h4)] at this
  exact lt_irrefl _ this

include hp in
lemma diff_false {l : List (ℤ × Row)} {m : ℤ} {b b' : Bool} {x y x' y' : ℕ} (hx : x < 12) (hy : y < 12)
    (hx' : x' < 12) (hy' : y' < 12) (h1 : goods l = true) (h2 : signs l = true) (h0 : 0 ≤ m)
    (h4 : zeros' C (fun f v => addDiff m b x y b' x' y' C f v) l 12 = true)
    (ht : ∀ a ∈ l, a.2.True C p) (hd : ex C p b x y ≤ ex C p b' x' y')
    (h3 : strict l = true ∨ (0 < m ∧ ex C p b x y < ex C p b' x' y')) : False := by
  have s := sum_nonpos hp h1 h2 ht
  have e : sumV C p l + m * (ex C p b x y - ex C p b' x' y') = 0 := by
    have g1 : rowGood (Row.e b x y) = true := by simp [rowGood, hx, hy]
    have g2 : rowGood (Row.e b' x' y') = true := by simp [rowGood, hx', hy']
    have e1 := value_form hp g1
    have e2 := value_form hp g2
    simp only [Row.value] at e1 e2
    rw [sum_form hp h1, e1, e2]
    have : (form p (fun v => (Row.e b x y).coef C al v) (fun v => (Row.e b x y).coef C be v) -
        form p (fun v => (Row.e b' x' y').coef C al v) (fun v => (Row.e b' x' y').coef C be v)) =
        form p (fun v => (Row.e b x y).coef C al v + (-1) * (Row.e b' x' y').coef C al v)
          (fun v => (Row.e b x y).coef C be v + (-1) * (Row.e b' x' y').coef C be v) := by
      rw [form_add, form_mul]; push_cast; ring
    rw [this, ← form_mul, ← form_add]
    refine form_zero fun v hv => ?_
    have := zeros'_iff h4 v hv
    simp only [addDiff] at this
    constructor
    · rw [← this.1]; ring
    · rw [← this.2]; ring
  have m0 : (0 : ℝ) ≤ m := by exact_mod_cast h0
  rcases h3 with h3 | ⟨h3, h5⟩
  · have := s.2 h3; nlinarith
  · have : (0 : ℝ) < m := by exact_mod_cast h3
    have := s.1; nlinarith

end Linear

/-! ### All small clauses -/

/-! ### The clause of a choice `(a, S)` -/

lemma mem_pairs {x y : ℕ} : (x, y) ∈ pairs ↔ x < y ∧ y < 12 := by
  simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; exact ⟨hb, ha⟩
  · rintro ⟨h1, h2⟩; exact ⟨y, h2, x, h1, rfl, rfl⟩

section Cands
variable {x y z u w i : ℕ}

lemma candA (h : x < y) (hy : y < 12) (ho : oc C x ≠ oc C y) :
    ⟨0, bit x ||| bit y, 0, cod 0 x y 0 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  exact List.mem_flatMap.2 ⟨(x, y), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, hy⟩, ne'_iff.2 ho⟩, by simp⟩

lemma candB (h : x < y) (hy : y < 12) (ho : oc C x ≠ oc C y) :
    ⟨4 + lab C x y, 0, bit x ||| bit y, cod 1 x y 0 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  exact List.mem_flatMap.2 ⟨(x, y), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, hy⟩, ne'_iff.2 ho⟩, by simp⟩

lemma candC (h : x < y) (hy : y < 12) (hi : i = 1 ∨ i = 2 ∨ i = 3) (ho : pos (oc C x) i ≠ pos (oc C y) i) :
    ⟨i, bit x ||| bit y, 0, cod 2 i x y 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
  exact List.mem_flatMap.2 ⟨(x, y), mem_pairs.2 ⟨h, hy⟩, List.mem_map.2 ⟨i, List.mem_filter.2
    ⟨by simpa using hi, by simpa using ho⟩, rfl⟩⟩

lemma candT (h : x < y) (hz : y < z) (h11 : z < 12) (o1 : oc C x ≠ oc C y) (o2 : oc C x ≠ oc C z)
    (o3 : oc C y ≠ oc C z) : ⟨0, 0, bit x ||| bit y ||| bit z, cod 4 x y z 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  exact List.mem_flatMap.2 ⟨(x, y), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, by omega⟩, ne'_iff.2 o1⟩,
    List.mem_map.2 ⟨z, List.mem_filter.2 ⟨List.mem_range.2 h11, by
      simp only [Bool.and_eq_true, blt_iff, ne'_iff]; exact ⟨⟨hz, o2⟩, o3⟩⟩, rfl⟩⟩

lemma candM (h : y < z) (hz : z < 12) (hx : x < 12) (o1 : oc C y ≠ oc C z) (xy : x ≠ y) (xz : x ≠ z)
    (hq : pos (oc C x) (lab C y z) = pos (oc C y) (lab C y z)) :
    ⟨lab C y z, bit x, bit y ||| bit z, cod 5 x y z 0⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_flatMap.2 ⟨(y, z), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, hz⟩, ne'_iff.2 o1⟩,
    List.mem_map.2 ⟨x, List.mem_filter.2 ⟨List.mem_range.2 hx, by
      simp only [Bool.and_eq_true, ne'_iff, beq_iff_eq]; exact ⟨⟨xy, xz⟩, hq⟩⟩, rfl⟩⟩

lemma candO (h : y < z) (hz : z < 12) (h' : u < w) (hw : w < 12) (o1 : oc C y ≠ oc C z)
    (o2 : oc C u ≠ oc C w) (yu : y < u) (hl : lab C y z = lab C u w)
    (hq : pos (oc C u) (lab C y z) ≠ pos (oc C y) (lab C y z)) :
    ⟨lab C y z, 0, bit y ||| bit z ||| (bit u ||| bit w), cod 6 y z u w⟩ ∈ cands C := by
  unfold cands
  refine List.mem_append_right _ ?_
  exact List.mem_flatMap.2 ⟨(y, z), List.mem_filter.2 ⟨mem_pairs.2 ⟨h, hz⟩, ne'_iff.2 o1⟩,
    List.mem_map.2 ⟨(u, w), List.mem_filter.2 ⟨mem_pairs.2 ⟨h', hw⟩, by
      simp only [Bool.and_eq_true, blt_iff, ne'_iff, Nat.beq_eq, bne_iff_ne]
      exact ⟨⟨⟨yu, o2⟩, hl⟩, hq⟩⟩, rfl⟩⟩
end Cands

section Desc
variable (hp : World (oc C) p)
include hp

lemma hLe {i x y : ℕ} (hx : x < 12) (hy : y < 12) (hi : i = 1 ∨ i = 2 ∨ i = 3) (h : oc C x = oc C y) :
    Hold (oc C) p (cLe C i x y) ↔ lg i (p x) ≤ lg i (p y) := by
  have e1 := val_oc hp (i := i) hx
  have e2 := val_oc hp (i := i) hy
  rw [← h] at e2
  unfold cLe
  cases hc : pos (oc C x) i <;> simp only [hc, Bool.cond_true, Bool.cond_false] at e1 e2 ⊢
  · rw [hL hy hx (by omega), Leq, e1, e2]; simp
  · rw [hL hx hy (by omega), Leq, e1, e2]; simp

/-- Same octant, two equal labels: the same number. -/
lemma two_labels {x y i j : ℕ} (hx : x < 12) (hy : y < 12) (h : oc C x = oc C y) (hi : i = 1 ∨ i = 2 ∨ i = 3)
    (hj : j = 1 ∨ j = 2 ∨ j = 3) (hij : i ≠ j) (h1 : Eqv p i x y) (h2 : Eqv p j x y) : x = y := by
  obtain ⟨i', rfl⟩ := fin_label hi
  obtain ⟨j', rfl⟩ := fin_label hj
  exact hp.inj x hx y hy (eq_of_two (nz hp hx) (nz hp hy) (by rw [hp.oct x hx, hp.oct y hy, h])
    (by rintro rfl; exact hij rfl) h1 h2)


/-- The base or the side edge of a ray is in the list of obstacles. -/
lemma used_true {x : ℕ} (hx : x < 12) : ∃ s ∈ (Desc.used x).lits C, LitC (oc C) p s := by
  have key : ∀ d ∈ cands C, (d.n % 16 = 4 ∨ d.n % 16 = 1) → d.O.testBit x = true → Hold (oc C) p d.n →
      ∃ s ∈ (Desc.used x).lits C, LitC (oc C) p s := by
    intro d hd h1 h2 h3
    refine ⟨2 * d.n, List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, ?_⟩, rfl⟩, litC_pos.2 h3⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true']
    refine ⟨h1, ?_⟩
    rw [← Bool.not_eq_true, Nat.beq_eq]
    intro h
    have := congrArg (fun m => m.testBit x) h
    have e : (Nat.land d.O (bit x)).testBit x = (d.O.testBit x && (bit x).testBit x) := Nat.testBit_and _ _ _
    simp only [e, h2, testBit_bit.2 rfl, Bool.and_self, Nat.zero_testBit] at this
    exact absurd this (by simp)
  have tri : ∀ a b d : ℕ, a < b → b < d → d < 12 → Perp p a b → Perp p a d → Perp p b d → (x = a ∨ x = b ∨ x = d) →
      ∃ s ∈ (Desc.used x).lits C, LitC (oc C) p s := by
    intro a b d h1 h2 h3 h4 h5 h6 h7
    refine key _ (candT h1 h2 h3 (perp_oct hp (by omega) (by omega) h4) (perp_oct hp (by omega) h3 h5)
      (perp_oct hp (by omega) h3 h6)) (Or.inl (by simp only [cod]; omega)) ?_
      ((hold4 (by omega) (by omega) (by omega)).2 ⟨h4, h5, h6⟩)
    simp only [Nat.testBit_or, Bool.or_eq_true, testBit_bit]
    rcases h7 with h | h | h <;> simp [h]
  have ne : ∀ {r s : ℕ}, r < 12 → s < 12 → Perp p r s → r ≠ s := fun h1 h2 h e => by
    subst e; exact perp_oct hp h1 h2 h rfl
  rcases hp.used x hx with ⟨i, hi, j, hj, h1, h2, h3⟩ | ⟨i, j, hj, h⟩
  · have h1 : Perp p x i := h1
    have h2 : Perp p x j := h2
    have h3 : Perp p i j := h3
    have n1 := ne hx hi h1; have n2 := ne hx hj h2; have n3 := ne hi hj h3
    rcases lt_or_gt_of_ne n1 with b1 | b1 <;> rcases lt_or_gt_of_ne n2 with b2 | b2 <;>
      rcases lt_or_gt_of_ne n3 with b3 | b3
    · exact tri x i j b1 b3 hj h1 h2 h3 (by simp)
    · exact tri x j i b2 b3 hi h2 h1 (perp_comm.1 h3) (by simp)
    · omega
    · exact tri j x i b2 b1 hi (perp_comm.1 h2) (perp_comm.1 h3) h1 (by simp)
    · exact tri i x j b1 b2 hj (perp_comm.1 h1) h3 h2 (by simp)
    · omega
    · exact tri i j x b3 b2 hx h3 (perp_comm.1 h1) (perp_comm.1 h2) (by simp)
    · exact tri j i x b3 b1 hx (perp_comm.1 h3) (perp_comm.1 h2) (perp_comm.1 h1) (by simp)
  · have h1 : Perp p x j := h.1
    have ho := perp_oct hp hx hj h1
    obtain ⟨h2, h3⟩ := (same_iff_val (nz hp hx) (nz hp hj) i).1 h.2
    rw [hp.oct x hx, hp.oct j hj] at h2
    have h4 := (pos_lab ho (show (i : ℕ) + 1 = 1 ∨ (i : ℕ) + 1 = 2 ∨ (i : ℕ) + 1 = 3 by omega)).1 h2
    have hE : Edge (oc C) p x j := ⟨h1, by rw [h4] at h3; exact h3⟩
    rcases lt_or_gt_of_ne (ne hx hj h1) with b1 | b1
    · refine key _ (candB b1 hj ho) (Or.inr (by simp only [cod]; omega)) ?_ ((hold1 (by omega) (by omega)).2 hE)
      simp only [Nat.testBit_or, Bool.or_eq_true, testBit_bit]; simp
    · refine key _ (candB b1 hx ho.symm) (Or.inr (by simp only [cod]; omega)) ?_
        ((hold1 (by omega) (by omega)).2 (edge_comm.1 hE))
      simp only [Nat.testBit_or, Bool.or_eq_true, testBit_bit]; simp

/-- An equality that follows from others. -/
lemma imp_true {k : ℤ} {i x y : ℕ} {l : List (ℤ × Row)} (hk : k ≠ 0) (hi : i = 1 ∨ i = 2 ∨ i = 3) (hx : x < 12)
    (hy : y < 12) (hg : goods l = true) (hq : onlyQ (l.map (·.2)) = true) (hz : zeros C ((k, .q i x y) :: l) 12 = true) :
    ∃ s ∈ (Desc.imp k i x y l).lits C, LitC (oc C) p s := by
  have i4 : i < 4 := by omega
  by_cases ht : ∀ a ∈ l, a.2.True C p
  swap
  · obtain ⟨s, hs, h⟩ := not_all_of_lin ht
    exact ⟨s, by simp [Desc.lits, hs], h⟩
  refine ⟨2 * cQ i x y, by simp [Desc.lits], litC_pos.2 ((hQ hx hy i4).2 ?_)⟩
  have s0 : sumV C p l = 0 := by
    clear hz
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨m, r⟩ := a
      cases r with
      | e b x y => simp [onlyQ] at hq
      | q j a b =>
        simp only [goods, rowGood, Bool.and_eq_true, blt_iff] at hg
        have t : Eqv p j a b := (hQ hg.1.1.1.1 hg.1.1.1.2 hg.1.1.2).1 (ht (m, .q j a b) (by simp))
        have z : Row.value C p (.q j a b) = 0 := sub_eq_zero.2 t
        simp only [sumV, z, mul_zero, zero_add]
        exact ih hg.2 (by simpa [onlyQ] using hq) fun a ha => ht a (List.mem_cons_of_mem _ ha)
  have h1 := sum_form hp (l := (k, .q i x y) :: l) (C := C) (by
    simp only [goods, rowGood, Bool.and_eq_true, blt_iff]; exact ⟨⟨⟨⟨hx, hy⟩, i4⟩, by omega⟩, hg⟩)
  rw [form_zero (zeros_iff hz)] at h1
  simp only [sumV, s0, add_zero] at h1
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hk))


/-! ### Chains of comparisons -/

omit hp in
/-- The comparison holds, between exponents of right angles. -/
def Df.True (C : ℕ) (p : ℕ → ℝ × ℝ) (d : Df) : Prop :=
  (d.x < 12 ∧ d.y < 12 ∧ d.x' < 12 ∧ d.y' < 12) ∧ ex C p d.b d.x d.y ≤ ex C p d.b' d.x' d.y'

omit hp in
lemma goods_append {l m : List (ℤ × Row)} (h1 : goods l = true) (h2 : goods m = true) : goods (l ++ m) = true := by
  induction l with
  | nil => exact h2
  | cons a l ih =>
    obtain ⟨k, r⟩ := a
    simp only [goods, List.cons_append, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2⟩

omit hp in
lemma sumV_append (l m : List (ℤ × Row)) : sumV C p (l ++ m) = sumV C p l + sumV C p m := by
  induction l with
  | nil => simp [sumV]
  | cons a l ih => obtain ⟨k, r⟩ := a; simp only [sumV, List.cons_append, ih]; ring

omit hp in
lemma expand_true {ms : List ℤ} {D : List Df} (h0 : nonneg ms = true) (hD : ∀ d ∈ D, d.True C p) :
    goods (expand ms D) = true ∧ sumV C p (expand ms D) ≤ 0 := by
  induction ms generalizing D with
  | nil => cases D <;> simp [expand, goods, sumV]
  | cons m ms ih =>
    cases D with
    | nil => simp [expand, goods, sumV]
    | cons d D =>
      simp only [nonneg, Bool.and_eq_true, decide_eq_true_eq] at h0
      obtain ⟨i1, i2⟩ := ih h0.2 fun e he => hD e (List.mem_cons_of_mem _ he)
      obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hD d (by simp)
      have m0 : (0 : ℝ) ≤ m := by exact_mod_cast h0.1
      unfold expand
      cases m == 0
      · simp only [Bool.cond_false, goods, rowGood, sumV, Row.value, i1, Bool.and_true, Bool.and_eq_true, blt_iff]
        refine ⟨⟨⟨a1, a2⟩, a3, a4⟩, ?_⟩
        push_cast; nlinarith
      · exact ⟨i1, i2⟩

omit hp in
/-- One row of a comparison. -/
lemma sumV_expand_two (m n : ℤ) (d e : Df) : sumV C p (expand [m, n] [d, e]) =
    m * (ex C p d.b d.x d.y - ex C p d.b' d.x' d.y') + n * (ex C p e.b e.x e.y - ex C p e.b' e.x' e.y') := by
  have h : ∀ k : ℤ, (k == 0) = true → k = 0 := fun k hk => by simpa using hk
  unfold expand
  cases h1 : m == 0 <;> simp only [Bool.cond_true, Bool.cond_false, expand] <;> cases h2 : n == 0 <;>
    simp only [Bool.cond_true, Bool.cond_false, sumV, Row.value]
  · push_cast; ring
  · rw [h n h2]; push_cast; ring
  · rw [h m h1]; push_cast; ring
  · rw [h m h1, h n h2]; simp

omit hp in
lemma inL_mem {l : List ℕ} {n : ℕ} (h : inL l n = true) : n ∈ l := by
  simp only [inL, List.any_eq_true, Nat.beq_eq] at h
  obtain ⟨m, hm, rfl⟩ := h; exact hm

lemma df_co_true {d : Df} (hd : d.True C p) (h1 : Perp p d.x d.y) (h2 : Perp p d.x' d.y') : d.co.True C p := by
  obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hd
  refine ⟨⟨a3, a4, a1, a2⟩, ?_⟩
  have e1 := ex_sum hp a1 a2 h1
  have e2 := ex_sum hp a3 a4 h2
  have a6 := Real.exp_le_exp.2 a5
  show ex C p (!d.b') d.x' d.y' ≤ ex C p (!d.b) d.x d.y
  rw [← Real.exp_le_exp]
  revert a6
  cases d.b <;> cases d.b' <;> simp only [Bool.not_true, Bool.not_false] <;> intro a6 <;> linarith

lemma step_true {fc : List ℕ} (hF : ∀ n ∈ fc, Hold (oc C) p n) {D : List Df} (hD : ∀ d ∈ D, d.True C p) {s : St}
    (h : s.ok C fc D = true) : s.d.True C p ∧ s.d.co.True C p := by
  simp only [St.ok, rowsIn, Df.good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    lt12_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, f1⟩, f2⟩, h0⟩, n1⟩, n2⟩, hs⟩, hz⟩ := h
  have p1 : Perp p s.d.x s.d.y := (hP a1 a2).1 (hF _ (inL_mem f1))
  have p2 : Perp p s.d.x' s.d.y' := (hP a3 a4).1 (hF _ (inL_mem f2))
  have main : s.d.True C p := by
    refine ⟨⟨a1, a2, a3, a4⟩, ?_⟩
    by_contra hc
    rw [not_le] at hc
    have hc' : ex C p (!s.d.b) s.d.x s.d.y < ex C p (!s.d.b') s.d.x' s.d.y' := by
      have e1 := ex_sum hp a1 a2 p1
      have e2 := ex_sum hp a3 a4 p2
      have a6 := Real.exp_lt_exp.2 hc
      rw [← Real.exp_lt_exp]
      revert a6
      cases s.d.b <;> cases s.d.b' <;> simp only [Bool.not_true, Bool.not_false] <;> intro a6 <;> linarith
    have b1 := sum_nonpos hp g1 g2 fun a ha => hF _ (inL_mem (g3 a ha))
    have b2 := expand_true h0 hD
    have g4 : goods (expand [s.n₁, s.n₂] [s.d.rev, s.d.co.rev]) = true :=
      (expand_true (p := p) (C := C) (by simp [nonneg, n1, n2]) (by
        intro d hd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        · exact ⟨⟨a3, a4, a1, a2⟩, hc.le⟩
        · exact ⟨⟨a1, a2, a3, a4⟩, hc'.le⟩)).1
    have e := sum_form hp (goods_append g1 (goods_append g4 b2.1))
    rw [form_zero (zeros_iff hz), sumV_append, sumV_append, sumV_expand_two] at e
    simp only [Df.rev, Df.co] at e
    have m1 : (0 : ℝ) ≤ s.n₁ := by exact_mod_cast n1
    have m2 : (0 : ℝ) ≤ s.n₂ := by exact_mod_cast n2
    have t1 := mul_nonneg m1 (sub_nonneg.2 hc.le)
    have t2 := mul_nonneg m2 (sub_nonneg.2 hc'.le)
    rcases hs with (hs | hs) | hs
    · have := b1.2 hs; linarith [b2.2]
    · have : (0 : ℝ) < s.n₁ := by exact_mod_cast hs
      have := mul_pos this (sub_pos.2 hc); linarith [b1.1, b2.2]
    · have : (0 : ℝ) < s.n₂ := by exact_mod_cast hs
      have := mul_pos this (sub_pos.2 hc'); linarith [b1.1, b2.2]
  exact ⟨main, df_co_true hp main p1 p2⟩

lemma chain_false {fc : List ℕ} (hF : ∀ n ∈ fc, Hold (oc C) p n) {r : List St} {l : List (ℤ × Row)} {dm : List ℤ} :
    ∀ {D : List Df}, (∀ d ∈ D, d.True C p) → chainOk C fc D r l dm = true → False := by
  induction r with
  | nil =>
    intro D hD h
    simp only [chainOk, rowsIn, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, hs⟩, h0⟩, hz⟩ := h
    have b1 := (sum_nonpos hp g1 g2 fun a ha => hF _ (inL_mem (g3 a ha))).2 hs
    have b2 := expand_true h0 hD
    have e := sum_form hp (goods_append g1 b2.1)
    rw [form_zero (zeros_iff hz), sumV_append] at e
    linarith [b2.2]
  | cons s r ih =>
    intro D hD h
    simp only [chainOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := step_true hp hF hD h.1
    refine ih (fun d hd => ?_) h.2
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h1
    rcases List.mem_cons.1 hd with rfl | hd
    exacts [h2, hD d hd]

lemma chain_true {F : List Row} {r : List St} {l : List (ℤ × Row)} {dm : List ℤ}
    (h : chainOk C (F.map Row.code) [] r l dm = true) :
    ∃ s ∈ (Desc.chain F r l dm).lits C, LitC (oc C) p s := by
  by_contra hc
  push Not at hc
  refine chain_false hp (fc := F.map Row.code) (fun n hn => ?_) (by simp) h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hn
  by_contra h1
  exact hc (2 * a.code + 1) (List.mem_map.2 ⟨a, ha, rfl⟩) (litC_neg.2 h1)

/-! ### Recovering the coordinates (section 3) -/

omit hp in
lemma num_pw (a : ℕ) : num (pw a) = Real.sqrt 2 ^ a := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    match a with
    | 0 => simp [pw, num]
    | 1 => simp [pw, num]
    | k + 2 =>
      have := ih k (by omega)
      rw [pow_succ, pow_succ, mul_assoc, h, ← this]
      simp only [pw, num]; push_cast; ring

omit hp in
lemma num_neg (z : Num) : num (neg z) = -num z := by simp only [num, neg]; push_cast; ring

omit hp in
/-- From the logarithm to the number. -/
lemma abs_of_log {y : ℝ} (hy : y ≠ 0) {a : ℕ} (h : 2 * Real.log |y| = ((a : ℝ) - 2) * Real.log 2) :
    2 * |y| = num (pw a) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have e : Real.log (2 * |y|) = Real.log (Real.sqrt 2 ^ a) := by
    rw [Real.log_mul (by norm_num) (abs_ne_zero.2 hy), Real.log_pow, Real.log_sqrt (by norm_num)]
    linarith
  rw [num_pw]
  exact Real.log_injOn_pos (Set.mem_Ioi.2 (by have := abs_pos.2 hy; positivity)) (Set.mem_Ioi.2 (by positivity)) e

omit hp in
lemma sum_q {F : List Row} (hq : onlyQ F = true) (hF : ∀ r ∈ F, r.value C p = 0) (m : List ℤ) :
    sumV C p (comb F m) = 0 := by
  unfold comb
  induction F generalizing m with
  | nil => cases m <;> simp [sumV]
  | cons r F ih =>
    cases m with
    | nil => simp [sumV]
    | cons a m =>
      have h1 : onlyQ F = true := by cases r <;> simp_all [onlyQ]
      simp only [List.zip_cons_cons, sumV, hF r (by simp), mul_zero, zero_add]
      exact ih h1 (fun r hr => hF r (List.mem_cons_of_mem _ hr)) m

omit hp in
lemma goods_comb {F : List Row} (h : F.all rowGood = true) (m : List ℤ) : goods (comb F m) = true := by
  unfold comb
  induction F generalizing m with
  | nil => cases m <;> rfl
  | cons r F ih =>
    cases m with
    | nil => rfl
    | cons a m =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [List.zip_cons_cons, goods, h.1, Bool.true_and]
      exact ih h.2 m

/-- A combination that vanishes identically. -/
lemma comb_form {F : List Row} (hg : F.all rowGood = true) (hq : onlyQ F = true) (hF : ∀ r ∈ F, r.value C p = 0)
    {m : List ℤ} {g : (ℕ → ℤ) → ℕ → ℤ} (h : zeros' C g (comb F m) 12 = true) : form p (g al) (g be) = 0 := by
  have h1 := sum_form hp (goods_comb hg m)
  rw [sum_q hq hF] at h1
  have h2 := form_zero (p := p) (zeros'_iff h)
  rw [form_add, ← h1, zero_add] at h2
  exact h2

/-- The coordinates of the ray `v`. -/
lemma co_true {F : List Row} {L : Bool} {g σ x y v : ℕ} {d : Co} (hx : x < 12) (hy : y < 12) (hv : v < 12)
    (hg : F.all rowGood = true) (hq : onlyQ F = true) (hF : ∀ r ∈ F, r.value C p = 0)
    (hu : ex C p true x y = -Real.log 2) (h : d.ok C F L g σ x y v = true) :
    ∃ z ∈ theList L, ∃ c : ℝ, c ≠ 0 ∧ ∀ i, (if sg g i then (-1 : ℝ) else 1) * vec (p v) (perm σ i) = c * ray z i := by
  simp only [Co.ok, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  have g1 : rowGood (Row.e true x y) = true := by simp [rowGood, hx, hy]
  have e1 := value_form hp g1
  simp only [Row.value] at e1
  have s1 : ((d.cs : ℤ) : ℝ) * ex C p true x y + d.ks * Real.log |(p v).1| = 0 := by
    have := comb_form hp hg hq hF h3
    rw [form_add, form_mul, ← e1, form_one hv (d.ks * (bif al 1 == 1 then 1 else 0)) (d.ks * (bif be 1 == 1 then 1 else 0))] at this
    simpa [al, be, -Real.log_abs] using this
  have s2 : ((d.ct : ℤ) : ℝ) * ex C p true x y + d.kt * Real.log |(p v).2| = 0 := by
    have := comb_form hp hg hq hF h4
    rw [form_add, form_mul, ← e1, form_one hv (d.kt * (bif al 1 == 1 then 0 else 1)) (d.kt * (bif be 1 == 1 then 0 else 1))] at this
    simpa [al, be, -Real.log_abs] using this
  rw [hu] at s1 s2
  have nzv := nz hp hv
  have l1 : 2 * |(p v).1| = num (pw d.a) := by
    refine abs_of_log nzv.1 ?_
    have k0 : (d.ks : ℝ) ≠ 0 := by exact_mod_cast h1
    have h5' : 2 * (d.cs : ℝ) = ((d.a : ℝ) - 2) * d.ks := by exact_mod_cast h5
    refine mul_left_cancel₀ k0 ?_
    linear_combination 2 * s1 + Real.log 2 * h5'
  have l2 : 2 * |(p v).2| = num (pw d.b) := by
    refine abs_of_log nzv.2 ?_
    have k0 : (d.kt : ℝ) ≠ 0 := by exact_mod_cast h2
    have h6' : 2 * (d.ct : ℝ) = ((d.b : ℝ) - 2) * d.kt := by exact_mod_cast h6
    refine mul_left_cancel₀ k0 ?_
    linear_combination 2 * s2 + Real.log 2 * h6'
  have w : ∀ i, num (w3 (oc C v) d.a d.b i) = 2 * vec (p v) i := by
    have h0 : num (pw 2) = 2 := by simp [pw, num]
    have ho := hp.oct v hv
    intro i
    rcases oct_cases nzv with ⟨a, b, q⟩ | ⟨a, b, q⟩ | ⟨a, b, q⟩ | ⟨a, b, q⟩ <;> rw [← ho, q] <;>
      fin_cases i <;>
      simp only [w3, vec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Nat.beq, Bool.or_false, Bool.or_true,
        Bool.false_or, Bool.cond_true, Bool.cond_false, num_neg, h0, ← l1, ← l2, mul_one] <;>
      first
      | rw [abs_of_pos a]
      | rw [abs_of_neg a]; ring
      | rw [abs_of_pos b]
      | rw [abs_of_neg b]; ring
  cases hz : (theList L)[d.z]? with
  | none => rw [hz] at h7; simp at h7
  | some z =>
    rw [hz] at h7
    simp only [parOk, Bool.and_eq_true, Bool.not_eq_true'] at h7
    obtain ⟨⟨r0, m1⟩, m2⟩ := h7
    have r0 : ray z 0 ≠ 0 := ray_ne.2 r0
    set y : Fin 3 → ℝ := fun i => (if sg g i then (-1 : ℝ) else 1) * vec (p v) (perm σ i) with hyd
    have yi : ∀ i, num (bif sg g i then neg (w3 (oc C v) d.a d.b (perm σ i)) else w3 (oc C v) d.a d.b (perm σ i)) =
        2 * y i := by
      intro i; rw [hyd]; cases h : sg g i <;> simp [num_neg, w, h]
    have y0 : y 0 ≠ 0 := by
      have := vec_ne nzv (perm σ 0)
      rw [hyd]; cases h : sg g 0 <;> simp [this, h]
    have mm : ∀ j, isZ (addN (mulN (bif sg g 0 then neg (w3 (oc C v) d.a d.b (perm σ 0)) else w3 (oc C v) d.a d.b (perm σ 0)) (z.at j))
        (neg (mulN (bif sg g j then neg (w3 (oc C v) d.a d.b (perm σ j)) else w3 (oc C v) d.a d.b (perm σ j)) (z.at 0)))) = true →
        y j = y 0 / ray z 0 * ray z j := by
      intro j h
      rw [← num_zero, num_add, num_neg, num_mul, num_mul, yi, yi, ← ray_at, ← ray_at] at h
      field_simp; linarith
    refine ⟨z, List.mem_of_getElem? hz, y 0 / ray z 0, div_ne_zero y0 r0, fun i => ?_⟩
    show y i = _
    fin_cases i
    · exact (div_mul_cancel₀ _ r0).symm
    · exact mm 1 m1
    · exact mm 2 m2

omit hp in
lemma all_ok {F : List Row} {L : Bool} {g σ x y : ℕ} {co : List Co} {v : ℕ} (h : Co.all C F L g σ x y v co = true) :
    ∀ w, v ≤ w → w < 12 → ∃ d : Co, d.ok C F L g σ x y w = true := by
  induction co generalizing v with
  | nil => intro w h1 h2; simp only [Co.all, Nat.beq_eq] at h; omega
  | cons d l ih =>
    simp only [Co.all, Bool.and_eq_true] at h
    intro w h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    exacts [⟨d, h.1⟩, ih h.2 w h3 h2]

/-- **The equalities force the coordinates** (section 3). -/
lemma known_true (hk : ¬Known p) {L : Bool} {g σ x y : ℕ} {F : List Row} {d₀ : ℤ} {m₀ : List ℤ} {co : List Co}
    (hd : (Desc.known L g σ x y F d₀ m₀ co).good C = true) :
    ∃ s ∈ (Desc.known L g σ x y F d₀ m₀ co).lits C, LitC (oc C) p s := by
  simp only [Desc.good, Bool.and_eq_true, lt12_iff] at hd
  obtain ⟨⟨⟨⟨⟨⟨hx, hy⟩, hg⟩, hq⟩, hd0⟩, h0⟩, hc⟩ := hd
  by_contra hn
  push Not at hn
  have hxy : Perp p x y := by
    have := hn (2 * cP x y + 1) (by simp [Desc.lits])
    rwa [litC_neg, not_not, hP hx hy] at this
  have hF : ∀ r ∈ F, r.value C p = 0 := by
    intro r hr
    have h1 := hn (2 * r.code + 1) (by simp only [Desc.lits, List.mem_cons, List.mem_map]; exact Or.inr ⟨r, hr, rfl⟩)
    rw [litC_neg, not_not] at h1
    have h2 := List.all_eq_true.1 hg r hr
    cases r with
    | q i a b =>
      simp only [rowGood, Bool.and_eq_true, blt_iff] at h2
      exact sub_eq_zero.2 ((hQ h2.1.1.1 h2.1.1.2 h2.1.2).1 h1)
    | e b a c =>
      exfalso
      clear h0 hc hg h1 h2 hn
      induction F with
      | nil => simp at hr
      | cons s F ih =>
        rcases List.mem_cons.1 hr with rfl | hr
        · simp [onlyQ] at hq
        · exact ih (by cases s <;> simp_all [onlyQ]) hr
  have g1 : ∀ b, rowGood (Row.e b x y) = true := fun b => by simp [rowGood, hx, hy]
  have e1 := value_form hp (g1 true)
  have e2 := value_form hp (g1 false)
  simp only [Row.value] at e1 e2
  have eq : ex C p true x y = ex C p false x y := by
    have h := comb_form hp hg hq hF h0
    have hd0 : (d₀ : ℝ) ≠ 0 := by
      intro h; have : d₀ = 0 := by exact_mod_cast h
      subst this; simp at hd0
    have : form p (fun v => addDiff d₀ true x y false x y C al v) (fun v => addDiff d₀ true x y false x y C be v) =
        form p (fun v => d₀ * ((Row.e true x y).coef C al v + (-1) * (Row.e false x y).coef C al v))
          (fun v => d₀ * ((Row.e true x y).coef C be v + (-1) * (Row.e false x y).coef C be v)) := by
      congr 1 <;> (ext v; simp only [addDiff]; ring)
    rw [this, form_mul, form_add, form_mul, ← e1, ← e2] at h
    have h := (mul_eq_zero.1 h).resolve_left hd0
    push_cast at h; linarith
  have hu : ex C p true x y = -Real.log 2 := by
    have h := ex_sum hp hx hy hxy
    rw [← eq] at h
    have : Real.exp (ex C p true x y) = 2⁻¹ := by linarith
    rw [← Real.log_inv, ← this, Real.log_exp]
  refine hk ⟨theList L, by cases L <;> simp [theList], perm σ, fun i => if sg g i then -1 else 1, fun i => ?_,
    fun k hk => ?_⟩
  · cases h : sg g i <;> simp [h]
  · obtain ⟨d, hd⟩ := all_ok hc k (by omega) hk
    exact co_true hp hx hy hk hg hq hF hu hd

theorem desc_true (hk : ¬Known p) (d : Desc) (hd : d.good C = true) : ∃ s ∈ d.lits C, LitC (oc C) p s := by
  cases d with
  | tot i x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, is3_iff] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, hL hx hy i4, hL hy hx i4]
    exact le_total _ _
  | q1 i x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, is3_iff] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hL hx hy i4, hQ hx hy i4]
    have : Eqv p i x y → Leq p i x y := le_of_eq
    tauto
  | q2 i x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, is3_iff] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hL hy hx i4, hQ hx hy i4]
    have : Eqv p i x y → Leq p i y x := ge_of_eq
    tauto
  | q3 i x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, is3_iff] at hd
    obtain ⟨⟨hi, hx⟩, hy⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hL hx hy i4, hL hy hx i4, hQ hx hy i4]
    have : Leq p i x y → Leq p i y x → Eqv p i x y := le_antisymm
    tauto
  | tr i x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, is3_iff] at hd
    obtain ⟨⟨⟨hi, hx⟩, hy⟩, hz⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hL hx hy i4, hL hy hz i4, hL hx hz i4]
    have : Leq p i x y → Leq p i y z → Leq p i x z := le_trans
    tauto
  | g1 b x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, ne'_iff] at hd
    obtain ⟨⟨hx, hy⟩, ho⟩ := hd
    have hl := lab_mem ho
    have j3 : cyc (lab C x y) = 1 ∨ cyc (lab C x y) = 2 ∨ cyc (lab C x y) = 3 := cyc_mem
    have k3 : cyc (cyc (lab C x y)) = 1 ∨ cyc (cyc (lab C x y)) = 2 ∨ cyc (cyc (lab C x y)) = 3 := cyc_mem
    have j4 : cyc (lab C x y) < 4 := by omega
    have k4 : cyc (cyc (lab C x y)) < 4 := by omega
    have jn : cyc (lab C x y) ≠ lab C x y := by unfold cyc; omega
    have kn : cyc (cyc (lab C x y)) ≠ lab C x y := by unfold cyc; omega
    have pj := (pos_lab ho j3).not.2 jn
    have pk := (pos_lab ho k3).not.2 kn
    by_cases h : Perp p x y
    · have h1 := ex_neg hp hx hy h true
      have h2 := ex_neg hp hx hy h false
      simp only [ex, ite_true, Bool.false_eq_true, ite_false] at h1 h2
      refine ⟨_, by simp only [Desc.lits, List.mem_cons]; exact Or.inr (Or.inl rfl), litC_neg.2 ?_⟩
      cases b <;> simp only [Bool.cond_true, Bool.cond_false]
      · cases ha : pos (oc C x) (cyc (cyc (lab C x y))) <;> cases hb : pos (oc C y) (cyc (cyc (lab C x y))) <;>
          first
          | exact absurd (ha.trans hb.symm) pk
          | (simp only [Bool.cond_true, Bool.cond_false]
             first | rw [hL hx hy k4] | rw [hL hy hx k4]
             rw [Leq, val_oc hp hx, val_oc hp hy, ha, hb, not_le]; simp; linarith)
      · cases ha : pos (oc C x) (cyc (lab C x y)) <;> cases hb : pos (oc C y) (cyc (lab C x y)) <;>
          first
          | exact absurd (ha.trans hb.symm) pj
          | (simp only [Bool.cond_true, Bool.cond_false]
             first | rw [hL hx hy j4] | rw [hL hy hx j4]
             rw [Leq, val_oc hp hx, val_oc hp hy, ha, hb, not_le]; simp; linarith)
    · exact ⟨2 * cP x y + 1, by simp [Desc.lits], litC_neg.2 (by rw [hP hx hy]; exact h)⟩
  | d1 x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, ne'_iff] at hd
    obtain ⟨⟨hx, hy⟩, ho⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hD hx hy, hP hx hy, Edge]
    tauto
  | d2 x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, ne'_iff] at hd
    obtain ⟨⟨hx, hy⟩, ho⟩ := hd
    have hl := lab_mem ho
    have e : lab C x y = oc C x ^^^ oc C y := rfl
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hD hx hy, hQ hx hy (show lab C x y < 4 by omega)]
    simp only [Edge, e]
    tauto
  | d3 x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, ne'_iff] at hd
    obtain ⟨⟨hx, hy⟩, ho⟩ := hd
    have hl := lab_mem ho
    have e : lab C x y = oc C x ^^^ oc C y := rfl
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_pos, litC_neg, hD hx hy, hP hx hy, hQ hx hy (show lab C x y < 4 by omega)]
    simp only [Edge, e]
    tauto
  | g2 a b e f =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, ne'_iff] at hd
    obtain ⟨⟨⟨⟨⟨ha, hb⟩, he⟩, hf⟩, hab⟩, hef⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, hP ha he, hP ha hf, hP hb he, hP hb hf]
    have : Perp p a e → Perp p a f → Perp p b e → Perp p b f → False :=
      no_square (fun h => hab (hp.inj a ha b hb h)) (fun h => hef (hp.inj e he f hf h))
    tauto
  | g4 i x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, is3_iff, ne'_iff, beq_iff_eq] at hd
    obtain ⟨⟨⟨⟨⟨hi, hx⟩, hy⟩, hz⟩, hxy⟩, hpos⟩ := hd
    have i4 : i < 4 := by omega
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, hP hx hz, hP hy hz, hQ hx hy i4]
    have : Eqv p i x y → Perp p x z → Perp p y z → False := fun h => by
      obtain ⟨j, rfl⟩ := fin_label hi
      exact no_common (nz hp hz) (fun h => hxy (hp.inj x hx y hy h)) j
        ((same_iff_val (nz hp hx) (nz hp hy) j).2 ⟨by rw [hp.oct x hx, hp.oct y hy]; exact hpos, h⟩)
    tauto
  | g5a i j x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, is3_iff, ne'_iff, Nat.beq_eq] at hd
    obtain ⟨⟨⟨⟨⟨⟨hi, hj⟩, hij⟩, hx⟩, hy⟩, hxy⟩, ho⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, hQ hx hy (show i < 4 by omega), hQ hx hy (show j < 4 by omega)]
    have := two_labels hp hx hy ho hi hj hij
    tauto
  | g5b i j k x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, is3_iff, ne'_iff, Nat.beq_eq] at hd
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi, hj⟩, hk⟩, hij⟩, hik⟩, hjk⟩, hx⟩, hy⟩, ho⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hLe hp hx hy hi ho, hLe hp hx hy hj ho, hLe hp hy hx hk ho.symm]
    have h1 := lg_sum (p x); have h2 := lg_sum (p y)
    by_contra hc
    push Not at hc
    obtain ⟨a, b, c⟩ := hc
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
      first | exact hij rfl | exact hik rfl | exact hjk rfl | linarith
  | g5c x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, ne'_iff, Nat.beq_eq] at hd
    obtain ⟨⟨⟨hx, hy⟩, hxy⟩, ho⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, hLe hp hx hy (Or.inl rfl) ho, hLe hp hx hy (Or.inr (Or.inl rfl)) ho,
      hLe hp hx hy (Or.inr (Or.inr rfl)) ho]
    have h1 := lg_sum (p x); have h2 := lg_sum (p y)
    by_contra hc
    push Not at hc
    obtain ⟨a, b, c⟩ := hc
    have e1 : lg 1 (p x) = lg 1 (p y) := by linarith
    have e2 : lg 2 (p x) = lg 2 (p y) := by linarith
    refine hxy (two_labels hp hx hy ho (Or.inl rfl) (Or.inr (Or.inl rfl)) (by decide) ?_ ?_) <;>
      (rw [Eqv, val_oc hp hx, val_oc hp hy, ho]; simp only [e1, e2])
  | sym x y =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, Nat.beq_eq, blt_iff] at hd
    obtain ⟨⟨hxy, hy⟩, ho⟩ := hd
    refine ⟨2 * cL 1 x y, by simp [Desc.lits], litC_pos.2 ?_⟩
    rw [hL (by omega) hy (by decide)]
    exact hp.sorted x y hxy hy ho
  | t1 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hP hx hy, hold4 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    tauto
  | t2 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hP hx hz, hold4 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    tauto
  | t3 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hP hy hz, hold4 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    tauto
  | m1 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hD hy hz, hold5 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    tauto
  | m2 x y z =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff] at hd
    obtain ⟨⟨hx, hy⟩, hz⟩ := hd
    have l4 : lab C y z < 4 := Nat.xor_lt_two_pow (n := 2) (oc_lt C y) (oc_lt C z)
    have e : lab C y z = oc C y ^^^ oc C z := rfl
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hQ hx hy l4, hold5 (show x < 16 by omega) (show y < 16 by omega) (show z < 16 by omega)]
    simp only [e]
    tauto
  | o1 y z u w =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff] at hd
    obtain ⟨⟨⟨hy, hz⟩, hu⟩, hw⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hD hy hz, hold6 (show y < 16 by omega) (show z < 16 by omega) (show u < 16 by omega) (show w < 16 by omega)]
    tauto
  | o2 y z u w =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff] at hd
    obtain ⟨⟨⟨hy, hz⟩, hu⟩, hw⟩ := hd
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hD hu hw, hold6 (show y < 16 by omega) (show z < 16 by omega) (show u < 16 by omega) (show w < 16 by omega)]
    tauto
  | o3 y z u w =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff] at hd
    obtain ⟨⟨⟨hy, hz⟩, hu⟩, hw⟩ := hd
    have l4 : lab C y z < 4 := Nat.xor_lt_two_pow (n := 2) (oc_lt C y) (oc_lt C z)
    have e : lab C y z = oc C y ^^^ oc C z := rfl
    simp only [Desc.lits, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      litC_neg, litC_pos, hQ hy hu l4, hold6 (show y < 16 by omega) (show z < 16 by omega) (show u < 16 by omega) (show w < 16 by omega)]
    simp only [e]
    tauto
  | lin l =>
    simp only [Desc.good, Bool.and_eq_true] at hd
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hd
    exact not_all_of_lin fun ht => lin_false hp h1 h2 h3 h4 ht
  | comp b x y b' x' y' m₁ l₁ m₂ l₂ =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, decide_eq_true_eq, Bool.or_eq_true] at hd
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hx, hy⟩, hx'⟩, hy'⟩, g1⟩, g2⟩, s1⟩, s2⟩, t1⟩, n1⟩, n2⟩, t2⟩, z1⟩, z2⟩ := hd
    by_cases c1 : Perp p x y
    swap
    · exact ⟨2 * cP x y + 1, by simp [Desc.lits], litC_neg.2 (by rw [hP hx hy]; exact c1)⟩
    by_cases c2 : Perp p x' y'
    swap
    · exact ⟨2 * cP x' y' + 1, by simp [Desc.lits], litC_neg.2 (by rw [hP hx' hy']; exact c2)⟩
    by_cases c3 : ∀ a ∈ l₁, a.2.True C p
    swap
    · obtain ⟨s, hs, h⟩ := not_all_of_lin c3
      exact ⟨s, by simp [Desc.lits, hs], h⟩
    by_cases c4 : ∀ a ∈ l₂, a.2.True C p
    swap
    · obtain ⟨s, hs, h⟩ := not_all_of_lin c4
      exact ⟨s, by simp [Desc.lits, hs], h⟩
    exfalso
    have e1 := ex_sum hp hx hy c1
    have e2 := ex_sum hp hx' hy' c2
    by_cases c5 : ex C p b x y ≤ ex C p b' x' y'
    · exact diff_false hp hx hy hx' hy' g1 s1 n1 z1 c3 c5 (Or.inl t1)
    · have c6 : ex C p (!b) x y < ex C p (!b') x' y' := by
        rw [not_le] at c5
        have c7 := Real.exp_lt_exp.2 c5
        rw [← Real.exp_lt_exp]
        cases b <;> cases b' <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
      exact diff_false hp hx hy hx' hy' g2 s2 n2 z2 c4 c6.le (t2.imp id fun h => ⟨h, c6⟩)
  | used x =>
    simp only [Desc.good, lt12_iff] at hd
    exact used_true hp hd
  | chain F r l dm => exact chain_true hp hd
  | imp k i x y l =>
    simp only [Desc.good, Bool.and_eq_true, lt12_iff, is3_iff, Bool.not_eq_true', beq_eq_false_iff_ne] at hd
    exact imp_true hp hd.1.1.1.1.1.1 hd.1.1.1.1.1.2 hd.1.1.1.1.2 hd.1.1.1.2 hd.1.1.2 hd.1.2 hd.2
  | known L g σ x y F d₀ m₀ co => exact known_true hp hk hd

end Desc

theorem val_ax (I : Inst) (d : Desc) (ls : List ℕ) (A : ℕ) (h : okAx I d ls A = true) : Val I A := by
  simp only [okAx, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, rfl⟩ := h
  intro p hp hk
  obtain ⟨s, hs, hl⟩ := desc_true hp hk d h1
  rw [← beqL_eq h2] at hs
  obtain ⟨l, hl1, rfl⟩ := List.mem_map.1 hs
  exact ⟨l, testBit_maskOf.2 hl1, lit_of_code (blt_iff.1 (List.all_eq_true.1 h3 l hl1)) hl⟩

/-- **Every choice meets an obstacle of the list.** -/
theorem row_true (hp : World (oc C) p) {a : ℕ} (ha : a = 1 ∨ a = 2 ∨ a = 3) (S : ℕ) :
    ∃ d ∈ cands C, d.applies a S = true ∧ Hold (oc C) p d.n := by
  by_contra hc
  push Not at hc
  obtain ⟨a, rfl⟩ := fin_label ha
  refine hp.blocked a {k | S.testBit k = true} ?_
  have cl : ∀ {i j : Fin 3}, i ≠ j → (i : ℕ) + 1 ≠ j + 1 := fun h e => h (Fin.ext (by omega))
  have i3 : ∀ i : Fin 3, (i : ℕ) + 1 = 1 ∨ (i : ℕ) + 1 = 2 ∨ (i : ℕ) + 1 = 3 := fun i => by omega
  have ne : ∀ {r s : Fin 12}, Perp p r s → oc C r ≠ oc C s := fun {r s} h => perp_oct hp r.2 s.2 h
  have sm : ∀ {i : Fin 3} {r s : Fin 12}, Same i (vec (p r)) (vec (p s)) →
      pos (oc C r) (i + 1) = pos (oc C s) (i + 1) ∧ Eqv p (i + 1) r s := fun {i r s} h => by
    have := (same_iff_val (nz hp r.2) (nz hp s.2) i).1 h
    rwa [hp.oct r r.2, hp.oct s s.2] at this
  have op : ∀ {i : Fin 3} {r s : Fin 12}, Opp i (vec (p r)) (vec (p s)) →
      pos (oc C r) (i + 1) ≠ pos (oc C s) (i + 1) ∧ Eqv p (i + 1) r s := fun {i r s} h => by
    have := (opp_iff_val (nz hp r.2) (nz hp s.2) i).1 h
    rwa [hp.oct r r.2, hp.oct s s.2] at this
  -- a side edge, in increasing order
  have sd : ∀ {i : Fin 3} {r s : Fin 12}, Side i (vec (p r)) (vec (p s)) →
      oc C r ≠ oc C s ∧ lab C r s = i + 1 ∧ Edge (oc C) p r s := fun {i r s} h => by
    have h1 : Perp p r s := h.1
    obtain ⟨h2, h3⟩ := sm h.2
    have h4 := (pos_lab (ne h1) (i3 i)).1 h2
    refine ⟨ne h1, h4.symm, h1, ?_⟩
    rw [h4] at h3; exact h3
  have lc : ∀ x y, lab C x y = lab C y x := fun x y => Nat.xor_comm _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- two rays of S at a right angle
    have key : ∀ r s : Fin 12, S.testBit r = true → S.testBit s = true → Perp p r s → (r : ℕ) < s → False := by
      intro r s hr hs h hrs
      refine hc _ (candA hrs s.2 (ne h)) (applies_iff (Or.inl rfl) ?_ (by simp)) ?_
      · intro k hk
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, testBit_bit] at hk
        rcases hk with rfl | rfl <;> assumption
      · exact (hold0 (by omega) (by omega)).2 h
    intro r hr s hs h
    have h : Perp p r s := h
    rcases lt_trichotomy (r : ℕ) s with h1 | h1 | h1
    · exact key r s hr hs h h1
    · exact ne h (by rw [h1])
    · exact key s r hs hr h.symm h1
  · -- a base missed
    have key : ∀ r s t : Fin 12, S.testBit r = false → S.testBit s = false → S.testBit t = false →
        Perp p r s → Perp p r t → Perp p s t → (r : ℕ) < s → (s : ℕ) < t → False := by
      intro r s t hr hs ht h1 h2 h3 h4 h5
      refine hc _ (candT h4 h5 t.2 (ne h1) (ne h2) (ne h3)) (applies_iff (Or.inl rfl) (by simp) ?_) ?_
      · intro k hk
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, testBit_bit, testBit_bit,
          testBit_bit] at hk
        rcases hk with (rfl | rfl) | rfl <;> assumption
      · exact (hold4 (by omega) (by omega) (by omega)).2 ⟨h1, h2, h3⟩
    intro r s t h1 h2 h3
    have h1 : Perp p r s := h1
    have h2 : Perp p r t := h2
    have h3 : Perp p s t := h3
    by_contra hn
    simp only [Set.mem_setOf_eq, not_or, Bool.not_eq_true] at hn
    obtain ⟨a1, a2, a3⟩ := hn
    have n1 : (r : ℕ) ≠ s := fun e => ne h1 (by rw [e])
    have n2 : (r : ℕ) ≠ t := fun e => ne h2 (by rw [e])
    have n3 : (s : ℕ) ≠ t := fun e => ne h3 (by rw [e])
    rcases lt_or_gt_of_ne n1 with b1 | b1 <;> rcases lt_or_gt_of_ne n2 with b2 | b2 <;>
      rcases lt_or_gt_of_ne n3 with b3 | b3
    · exact key r s t a1 a2 a3 h1 h2 h3 b1 b3
    · exact key r t s a1 a3 a2 h2 h1 h3.symm b2 b3
    · omega
    · exact key t r s a3 a1 a2 h2.symm h3.symm h1 b2 b1
    · exact key s r t a2 a1 a3 h1.symm h3 h2 b1 b2
    · omega
    · exact key s t r a2 a3 a1 h3 h1.symm h2.symm b3 b2
    · exact key t s r a3 a2 a1 h3.symm h2.symm h1.symm b3 b1
  · -- a side edge of label a missed
    have key : ∀ r s : Fin 12, S.testBit r = false → S.testBit s = false → Side a (vec (p r)) (vec (p s)) →
        (r : ℕ) < s → False := by
      intro r s hr hs h hrs
      obtain ⟨h1, h2, h3⟩ := sd h
      refine hc _ (candB hrs s.2 h1) (applies_iff (Or.inr (Or.inr (by simp only [h2]))) (by simp) ?_) ?_
      · intro k hk
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, testBit_bit] at hk
        rcases hk with rfl | rfl <;> assumption
      · exact (hold1 (by omega) (by omega)).2 h3
    intro r s h
    by_contra hn
    simp only [Set.mem_setOf_eq, not_or, Bool.not_eq_true] at hn
    rcases lt_trichotomy (r : ℕ) s with h1 | h1 | h1
    · exact key r s hn.1 hn.2 h h1
    · exact (sd h).1 (by rw [h1])
    · exact key s r hn.2 hn.1 ⟨by rw [dot_comm]; exact h.1, fun j k hj hk => by linarith [h.2 k j hk hj]⟩ h1
  · -- two zeros at a right angle
    have key : ∀ i : Fin 3, i ≠ a → ∀ r s : Fin 12, S.testBit r = true → S.testBit s = true →
        pos (oc C r) (i + 1) ≠ pos (oc C s) (i + 1) → Eqv p (i + 1) r s → (r : ℕ) < s → False := by
      intro i hi r s hr hs h1 h2 hrs
      refine hc _ (candC hrs s.2 (i3 i) h1) (applies_iff (Or.inr (Or.inl ⟨by simp only; omega, cl hi⟩)) ?_ (by simp)) ?_
      · intro k hk
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, testBit_bit] at hk
        rcases hk with rfl | rfl <;> assumption
      · exact (hold2 (by omega) (by omega) (by omega)).2 h2
    intro i hi r hr s hs h
    obtain ⟨h1, h2⟩ := op h
    rcases lt_trichotomy (r : ℕ) s with h3 | h3 | h3
    · exact key i hi r s hr hs h1 h2 h3
    · exact h1 (by rw [h3])
    · exact key i hi s r hs hr h1.symm h2.symm h3
  · -- zero and one
    have key : ∀ i : Fin 3, i ≠ a → ∀ r s t : Fin 12, S.testBit r = true → S.testBit s = false →
        S.testBit t = false → oc C s ≠ oc C t → lab C s t = i + 1 → Edge (oc C) p s t →
        pos (oc C r) (i + 1) = pos (oc C s) (i + 1) → Eqv p (i + 1) r s → (s : ℕ) < t → False := by
      intro i hi r s t hr hs ht h1 h2 h3 h4 h5 h6
      have n1 : (r : ℕ) ≠ s := fun e => by rw [e, hs] at hr; exact absurd hr (by simp)
      have n2 : (r : ℕ) ≠ t := fun e => by rw [e, ht] at hr; exact absurd hr (by simp)
      refine hc _ (candM h6 t.2 r.2 h1 n1 n2 (by rw [h2]; exact h4))
        (applies_iff (Or.inr (Or.inl ⟨by simp only [h2]; omega, by simp only [h2]; exact cl hi⟩)) ?_ ?_) ?_
      · intro k hk
        rw [testBit_bit] at hk
        rw [← hk]; exact hr
      · intro k hk
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, testBit_bit] at hk
        rcases hk with rfl | rfl <;> assumption
      · refine (hold5 (by omega) (by omega) (by omega)).2 ⟨h3, ?_⟩
        rw [show oc C s ^^^ oc C t = i + 1 from h2]; exact h5
    intro i hi r hr s t hs ht h h'
    simp only [Set.mem_setOf_eq, Bool.not_eq_true] at hs ht hr
    obtain ⟨h1, h2, h3⟩ := sd h
    obtain ⟨h4, h5⟩ := sm h'
    obtain ⟨h6, h7⟩ := sm h.2
    rcases lt_trichotomy (s : ℕ) t with h8 | h8 | h8
    · exact key i hi r s t hr hs ht h1 h2 h3 h4 h5 h8
    · exact h1 (by rw [h8])
    · exact key i hi r t s hr ht hs h1.symm (by rw [lc]; exact h2) (edge_comm.1 h3) (h4.trans h6)
        (Eq.trans h5 h7) h8
  · -- two ones at a right angle
    have key : ∀ i : Fin 3, i ≠ a → ∀ s t s' t' : Fin 12, S.testBit s = false → S.testBit t = false →
        S.testBit s' = false → S.testBit t' = false → oc C s ≠ oc C t → lab C s t = i + 1 →
        Edge (oc C) p s t → oc C s' ≠ oc C t' → lab C s' t' = i + 1 → Edge (oc C) p s' t' →
        pos (oc C s) (i + 1) ≠ pos (oc C s') (i + 1) → Eqv p (i + 1) s s' →
        (s : ℕ) < t → (s' : ℕ) < t' → (s : ℕ) < s' → False := by
      intro i hi s t s' t' a1 a2 a3 a4 b1 b2 b3 c1 c2 c3 d1 d2 e1 e2 e3
      refine hc _ (candO e1 t.2 e2 t'.2 b1 c1 e3 (b2.trans c2.symm) (by rw [b2]; exact d1.symm))
        (applies_iff (Or.inr (Or.inl ⟨by simp only [b2]; omega, by simp only [b2]; exact cl hi⟩)) (by simp) ?_) ?_
      · intro k hk
        rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
          testBit_bit, testBit_bit, testBit_bit, testBit_bit] at hk
        rcases hk with (rfl | rfl) | (rfl | rfl) <;> assumption
      · refine (hold6 (by omega) (by omega) (by omega) (by omega)).2 ⟨b3, c3, ?_⟩
        rw [show oc C s ^^^ oc C t = i + 1 from b2]; exact d2
    have key2 : ∀ i : Fin 3, i ≠ a → ∀ s t s' t' : Fin 12, S.testBit s = false → S.testBit t = false →
        S.testBit s' = false → S.testBit t' = false → oc C s ≠ oc C t → lab C s t = i + 1 →
        Edge (oc C) p s t → oc C s' ≠ oc C t' → lab C s' t' = i + 1 → Edge (oc C) p s' t' →
        pos (oc C s) (i + 1) ≠ pos (oc C s') (i + 1) → Eqv p (i + 1) s s' →
        (s : ℕ) < t → (s' : ℕ) < t' → False := by
      intro i hi s t s' t' a1 a2 a3 a4 b1 b2 b3 c1 c2 c3 d1 d2 e1 e2
      rcases lt_trichotomy (s : ℕ) s' with h | h | h
      · exact key i hi s t s' t' a1 a2 a3 a4 b1 b2 b3 c1 c2 c3 d1 d2 e1 e2 h
      · exact d1 (by rw [h])
      · exact key i hi s' t' s t a3 a4 a1 a2 c1 c2 c3 b1 b2 b3 d1.symm d2.symm e2 e1 h
    intro i hi s t s' t' hs ht hs' ht' h h' h''
    simp only [Set.mem_setOf_eq, Bool.not_eq_true] at hs ht hs' ht'
    obtain ⟨b1, b2, b3⟩ := sd h
    obtain ⟨c1, c2, c3⟩ := sd h'
    obtain ⟨d1, d2⟩ := op h''
    obtain ⟨f1, f2⟩ := sm h.2
    obtain ⟨g1, g2⟩ := sm h'.2
    have b2' := (lc t s).trans b2
    have c2' := (lc t' s').trans c2
    rcases lt_trichotomy (s : ℕ) t with e1 | e1 | e1
    · rcases lt_trichotomy (s' : ℕ) t' with e2 | e2 | e2
      · exact key2 i hi s t s' t' hs ht hs' ht' b1 b2 b3 c1 c2 c3 d1 d2 e1 e2
      · exact c1 (by rw [e2])
      · exact key2 i hi s t t' s' hs ht ht' hs' b1 b2 b3 c1.symm c2' (edge_comm.1 c3) (by rw [← g1]; exact d1)
          (Eq.trans d2 g2) e1 e2
    · exact b1 (by rw [e1])
    · rcases lt_trichotomy (s' : ℕ) t' with e2 | e2 | e2
      · exact key2 i hi t s s' t' ht hs hs' ht' b1.symm b2' (edge_comm.1 b3) c1 c2 c3 (by rw [← f1]; exact d1)
          (Eq.trans f2.symm d2) e1 e2
      · exact c1 (by rw [e2])
      · exact key2 i hi t s t' s' ht hs ht' hs' b1.symm b2' (edge_comm.1 b3) c1.symm c2' (edge_comm.1 c3)
          (by rw [← f1, ← g1]; exact d1) (Eq.trans f2.symm (Eq.trans d2 g2)) e1 e2

theorem val_row (I : Inst) (hI : okObs I = true) (a S A : ℕ)
    (h : (is3 a && Nat.beq (rowMask a S I.obs) A) = true) : Val I A := by
  simp only [Bool.and_eq_true, is3_iff, Nat.beq_eq] at h
  obtain ⟨ha, rfl⟩ := h
  simp only [okObs, Bool.and_eq_true, decide_eq_true_eq] at hI
  intro p hp _
  obtain ⟨d, hd, h1, h2⟩ := row_true hp ha S
  rw [← hI.1] at hd
  obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
  exact ⟨d'.n, testBit_rowMask ⟨d', hd', h1, rfl⟩, Or.inl ⟨blt_iff.1 (List.all_eq_true.1 hI.2 d' hd'), h2⟩⟩

/-- The octants as bits of a number. -/
theorem to_oc (n₀ n₁ n₂ C : ℕ) (h : ((List.range 12).all fun x => Nat.beq (octs n₀ n₁ n₂ x) (oc C x)) = true)
    (H : ∀ p, World (oc C) p → Known p) (p : ℕ → ℝ × ℝ) (hp : World (octs n₀ n₁ n₂) p) : Known p := by
  have e : ∀ x < 12, octs n₀ n₁ n₂ x = oc C x := fun x hx =>
    Nat.eq_of_beq_eq_true (List.all_eq_true.1 h x (List.mem_range.2 hx))
  exact H p ⟨hp.ne, fun k hk => (hp.oct k hk).trans (e k hk), hp.inj, fun j k h1 h2 h3 =>
    hp.sorted j k h1 h2 (by rw [e j (by omega), e k h2, h3]), hp.blocked, hp.used⟩

end TwelveEquality
