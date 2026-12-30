import TwelveInterior.Statement

/-!
# The colouring test without the rays of the coordinate planes (math-model 047, sections 1 and 3)
-/

open scoped InnerProductSpace
open TriangleRules

namespace TwelveInterior

lemma three (i : Fin 3) : ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (∀ l, l = i ∨ l = j ∨ l = k) ∧
    ∀ u v : Vec, dot u v = u i * v i + u j * v j + u k * v k := by
  fin_cases i
  · exact ⟨1, 2, by decide, by decide, by decide, by decide, fun u v => rfl⟩
  · exact ⟨0, 2, by decide, by decide, by decide, by decide, fun u v => by simp [dot]; ring⟩
  · exact ⟨0, 1, by decide, by decide, by decide, by decide, fun u v => by simp [dot]; ring⟩

lemma dot_comm (u v : Vec) : dot u v = dot v u := by simp [dot]; ring
lemma dot_smul (t : ℝ) (u v : Vec) : dot (t • u) v = t * dot u v := by simp [dot]; ring

lemma same_iff {i j k : Fin 3} (hj : j ≠ i) (hk : k ≠ i) (hl : ∀ l, l = i ∨ l = j ∨ l = k) {u v : Vec} :
    Same i u v ↔ u j * v k = u k * v j := by
  refine ⟨fun h => h j k hj hk, fun h j' k' h1 h2 => ?_⟩
  rcases hl j' with e | e | e <;> rcases hl k' with e' | e' | e' <;>
    first | exact absurd e h1 | exact absurd e' h2 | (rw [e, e']; done) | (rw [e, e']; exact h) | (rw [e, e']; exact h.symm)

/-- `u` is on the axis `b`. -/
def Ax (b : Fin 3) (u : Vec) : Prop := u b ≠ 0 ∧ ∀ j, j ≠ b → u j = 0

/-- `u` is in the plane `i` and on no axis. -/
def Pl (i : Fin 3) (u : Vec) : Prop := u i = 0 ∧ ∀ j, j ≠ i → u j ≠ 0

/-- Nonzero vectors: interior, in one coordinate plane, or on an axis. -/
lemma classify {u : Vec} (hu : u ≠ 0) : (∀ i, u i ≠ 0) ∨ (∃ i, Pl i u) ∨ ∃ b, Ax b u := by
  have h : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
    by_contra h; push Not at h
    exact hu (by ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2])
  simp only [Fin.exists_fin_succ, Fin.forall_fin_succ, Pl, Ax]
  by_cases h0 : u 0 = 0 <;> by_cases h1 : u 1 = 0 <;> by_cases h2 : u 2 = 0 <;> simp_all

variable {ι : Type*} {X : ι → Vec} {a : Fin 3} {S : Set ι}

/-- A side edge of label `i` that `S` misses, at `s`. -/
def Missed (X : ι → Vec) (S : Set ι) (i : Fin 3) (s : ι) : Prop :=
  s ∉ S ∧ ∃ t, t ∉ S ∧ Side i (X s) (X t)

/-- The value of a ray `u` of the plane `i ≠ a`. -/
def col (X : ι → Vec) (S : Set ι) (i : Fin 3) (u : Vec) : Prop :=
  (∃ s, Missed X S i s ∧ dot u (X s) = 0) ∨
    ((¬∃ r ∈ S, dot u (X r) = 0) ∧ (¬∃ s, Missed X S i s ∧ Same i u (X s)) ∧
      ((∃ r ∈ S, Same i u (X r)) ∨ ∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < u j * u k))

/-- In the plane `i`: `w` at a right angle to `u`.  Then `w ⟂ v` iff `u` is parallel to the projection of `v`. -/
lemma mate_iff {i : Fin 3} {u w : Vec} (hu : Pl i u) (hw : Pl i w) (h : dot u w = 0) (v : Vec) :
    dot w v = 0 ↔ Same i u v := by
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
  rw [hd, hu.1, zero_mul, zero_add] at h
  rw [hd, hw.1, zero_mul, zero_add]
  have uj := hu.2 j hj; have uk := hu.2 k hk; have wj := hw.2 j hj; have wk := hw.2 k hk
  rw [same_iff hj hk hl]
  constructor
  · intro h1
    · have : w j * (u j * v k - u k * v j) = 0 := by linear_combination v k * h - u k * h1
      linarith [(mul_eq_zero.1 this).resolve_left wj]
  · intro key
    have : u j * (w j * v j + w k * v k) = 0 := by linear_combination v j * h + w k * key
    exact (mul_eq_zero.1 this).resolve_left uj

lemma same_of_dot {i : Fin 3} {u v w : Vec} (hu : Pl i u) (h1 : dot u v = 0) (h2 : dot u w = 0) :
    Same i v w := by
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
  rw [hd, hu.1, zero_mul, zero_add] at h1 h2
  have uj := hu.2 j hj
  have key : v j * w k = v k * w j := by
    have : u j * (v j * w k - v k * w j) = 0 := by linear_combination w k * h1 - v k * h2
    linarith [(mul_eq_zero.1 this).resolve_left uj]
  exact (same_iff hj hk hl).2 key

lemma opp_of {i : Fin 3} {u v w : Vec} (hu : Pl i u) (h1 : dot u v = 0) (h2 : Same i u w) :
    Opp i v w := by
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
  rw [hd, hu.1, zero_mul, zero_add] at h1
  have key := h2 j k hj hk
  have uj := hu.2 j hj
  have : u j * (v j * w j + v k * w k) = 0 := by linear_combination w j * h1 + v k * key
  rw [Opp, hd]; linarith [(mul_eq_zero.1 this).resolve_left uj]

/-- Of two rays of a plane at a right angle exactly one gets the value 1. -/
lemma col_mate {i : Fin 3} (hi : i ≠ a) (hF : Fits X a S) {u w : Vec} (hu : Pl i u) (hw : Pl i w)
    (h : dot u w = 0) : (col X S i u ∧ ¬col X S i w) ∨ (¬col X S i u ∧ col X S i w) := by
  have h' : dot w u = 0 := by rw [dot_comm]; exact h
  have e1 := mate_iff hu hw h
  have e2 := mate_iff hw hu h'
  have n1 : ¬((∃ s, Missed X S i s ∧ dot u (X s) = 0) ∧ ∃ r ∈ S, dot u (X r) = 0) := by
    rintro ⟨⟨s, ⟨hs, t, ht, hst⟩, h1⟩, r, hr, h2⟩
    exact hF.mixed i hi r hr s t hs ht hst (same_of_dot hu h2 h1)
  have n1' : ¬((∃ s, Missed X S i s ∧ Same i u (X s)) ∧ ∃ r ∈ S, Same i u (X r)) := by
    rintro ⟨⟨s, ⟨hs, t, ht, hst⟩, h1⟩, r, hr, h2⟩
    exact hF.mixed i hi r hr s t hs ht hst (same_of_dot hw ((e1 _).2 h2) ((e1 _).2 h1))
  have n2 : ¬((∃ r ∈ S, dot u (X r) = 0) ∧ ∃ r ∈ S, Same i u (X r)) := by
    rintro ⟨⟨r, hr, h1⟩, s, hs, h2⟩
    exact hF.zero i hi r hr s hs (opp_of hu h1 h2)
  have n3 : ¬((∃ s, Missed X S i s ∧ dot u (X s) = 0) ∧ ∃ s, Missed X S i s ∧ Same i u (X s)) := by
    rintro ⟨⟨r, ⟨hr, t, ht, hrt⟩, h1⟩, s, ⟨hs, t', ht', hst⟩, h2⟩
    exact hF.one i hi r t s t' hr ht hs ht' hrt hst (opp_of hu h1 h2)
  have sg : (∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < u j * u k) ↔
      ¬∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < w j * w k := by
    obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
    rw [hd, hu.1, zero_mul, zero_add] at h
    have q : ∀ z : Vec, (∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < z j * z k) ↔ 0 < z j * z k := by
      intro z
      refine ⟨fun h => h j k hj hk hjk, fun h j' k' h1 h2 h3 => ?_⟩
      rcases hl j' with e | e | e <;> rcases hl k' with e' | e' | e' <;>
        first
        | exact absurd e h1
        | exact absurd e' h2
        | exact absurd (e.trans e'.symm) h3
        | (rw [e, e']; exact h)
        | (rw [e, e', mul_comm]; exact h)
    rw [q u, q w]
    have uj := hu.2 j hj; have uk := hu.2 k hk; have wj := hw.2 j hj; have wk := hw.2 k hk
    have p : (u j * u k) * (w j * w k) < 0 := by
      have : (u j * u k) * (w j * w k) = -(u j * w j) ^ 2 := by linear_combination (u j * w j) * h
      rw [this]; have := mul_ne_zero uj wj; have := pow_pos (abs_pos.2 this) 2; rw [sq_abs] at this
      linarith
    constructor
    · intro h1 h2; nlinarith
    · intro h1
      by_contra h2
      push Not at h1 h2
      nlinarith
  simp only [col, e1, sg, ← e2]
  generalize (∃ s, Missed X S i s ∧ dot u (X s) = 0) = A at *
  generalize (∃ r ∈ S, dot u (X r) = 0) = B at *
  generalize (∃ s, Missed X S i s ∧ Same i u (X s)) = A' at *
  generalize (∃ r ∈ S, Same i u (X r)) = B' at *
  generalize (∀ j k, j ≠ i → k ≠ i → j ≠ k → 0 < w j * w k) = C at *
  clear hF hu hw h h' e1 e2 sg
  by_cases hA : A <;> by_cases hB : B <;> by_cases hA' : A' <;> by_cases hB' : B' <;>
    by_cases hC : C <;> simp_all

/-! ### The colouring -/

/-- The coordinates of `v` for the axes `e`. -/
noncomputable def coords (e : Fin 3 → E) (v : E) : Vec := fun i => ⟪e i, v⟫_ℝ

lemma inner_eq_dot {e : Fin 3 → E} (he : Orthonormal ℝ e) (v w : E) :
    ⟪v, w⟫_ℝ = dot (coords e v) (coords e w) := by
  let b := OrthonormalBasis.mk he (by
    rw [he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)])
  have hb : ∀ i, b i = e i := fun i => by simp [b]
  rw [← b.sum_inner_mul_inner v w, Fin.sum_univ_three]
  simp only [hb, dot, coords, real_inner_comm v]

lemma coords_ne {e : Fin 3 → E} (he : Orthonormal ℝ e) {v : E} (hv : v ≠ 0) : coords e v ≠ 0 := by
  intro h
  have := inner_eq_dot he v v
  rw [h, real_inner_self_eq_norm_sq] at this
  simp only [dot, Pi.zero_apply, mul_zero, add_zero] at this
  exact hv (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- Values of all vectors: `S` for the interior rays, 1 on the axis `a`, `col` on the planes `i ≠ a`. -/
def value (X : ι → Vec) (a : Fin 3) (S : Set ι) (u : Vec) : Prop :=
  (∃ r ∈ S, ∃ t : ℝ, t ≠ 0 ∧ u = t • X r) ∨ Ax a u ∨ ∃ i, i ≠ a ∧ Pl i u ∧ col X S i u

section Value
variable (hX : ∀ r i, X r i ≠ 0) (hF : Fits X a S)
include hX hF

omit hX hF in
lemma Pl.of_dot {i : Fin 3} {u w : Vec} (hu : Pl i u) (h : dot u w = 0) (hw : w ≠ 0) :
    (∀ l, w l ≠ 0) ∨ Pl i w ∨ Ax i w := by
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
  rw [hd, hu.1, zero_mul, zero_add] at h
  have uj := hu.2 j hj; have uk := hu.2 k hk
  have e1 : w j = 0 ↔ w k = 0 := by
    constructor <;> intro h0 <;> rw [h0] at h <;> simpa [uj, uk] using h
  by_cases h1 : w j = 0
  · have h2 := e1.1 h1
    refine Or.inr (Or.inr ⟨fun h3 => hw ?_, fun l h => ?_⟩)
    · ext l; rcases hl l with rfl | rfl | rfl <;> simp [*]
    · rcases hl l with rfl | rfl | rfl
      exacts [absurd rfl h, h1, h2]
  · have h2 : w k ≠ 0 := fun h => h1 (e1.2 h)
    by_cases h3 : w i = 0
    · refine Or.inr (Or.inl ⟨h3, fun l h => ?_⟩)
      rcases hl l with rfl | rfl | rfl
      exacts [absurd rfl h, h1, h2]
    · left; intro l
      rcases hl l with rfl | rfl | rfl
      exacts [h3, h1, h2]

omit hX hF in
lemma Ax.zero {b : Fin 3} {u : Vec} (hu : Ax b u) {w : Vec} (h : dot u w = 0) : w b = 0 := by
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three b
  rw [hd, hu.2 j hj, hu.2 k hk, zero_mul, zero_mul, add_zero, add_zero] at h
  exact (mul_eq_zero.1 h).resolve_left hu.1

omit hF in
lemma int_of {r : ι} {t : ℝ} (ht : t ≠ 0) {u : Vec} (h : u = t • X r) (l : Fin 3) : u l ≠ 0 := by
  rw [h]; exact mul_ne_zero ht (hX r l)

lemma value_indep {u w : Vec} (h : dot u w = 0) (hu : value X a S u) (hw : value X a S w) : False := by
  have mix : ∀ {u w : Vec}, dot u w = 0 → (∃ r ∈ S, ∃ t : ℝ, t ≠ 0 ∧ u = t • X r) →
      (Ax a w ∨ ∃ i, i ≠ a ∧ Pl i w ∧ col X S i w) → False := by
    rintro u w h ⟨r, hr, t, ht, rfl⟩ (h1 | ⟨i, hi, h1, h2⟩)
    · rw [dot_comm] at h; exact int_of hX ht rfl a (h1.zero h)
    · rw [dot_smul] at h
      have h := (mul_eq_zero.1 h).resolve_left ht
      rw [dot_comm] at h
      rcases h2 with ⟨s, ⟨hs, t, ht, hst⟩, h2⟩ | ⟨h2, -⟩
      · exact hF.mixed i hi r hr s t hs ht hst (same_of_dot h1 h h2)
      · exact h2 ⟨r, hr, h⟩
  have h' : dot w u = 0 := by rw [dot_comm]; exact h
  rcases hu with hu | hu
  · rcases hw with hw | hw
    · obtain ⟨r, hr, t, ht, rfl⟩ := hu
      obtain ⟨s, hs, t', ht', rfl⟩ := hw
      rw [dot_smul, dot_comm, dot_smul] at h
      have h := (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ht)).resolve_left ht'
      exact hF.indep s hs r hr h
    · exact mix h hu hw
  rcases hw with hw | hw
  · exact mix h' hw hu
  have ax : ∀ {u w : Vec}, dot u w = 0 → Ax a u → (Ax a w ∨ ∃ i, i ≠ a ∧ Pl i w ∧ col X S i w) →
      False := by
    rintro u w h h1 (h2 | ⟨i, hi, h2, -⟩)
    · exact h2.1 (h1.zero h)
    · exact h2.2 a (Ne.symm hi) (h1.zero h)
  rcases hu with hu | ⟨i, hi, hu, cu⟩
  · exact ax h hu hw
  rcases hw with hw | ⟨j, hj, hw, cw⟩
  · exact ax h' hw (Or.inr ⟨i, hi, hu, cu⟩)
  rcases hu.of_dot h (fun e => by obtain ⟨l, hl⟩ := exists_ne j; exact hw.2 l hl (by simp [e]))
    with h1 | h1 | h1
  · exact h1 j hw.1
  · have : i = j := by by_contra e; exact h1.2 j (Ne.symm e) hw.1
    subst this
    rcases col_mate hi hF hu h1 h with h2 | h2
    exacts [h2.2 cw, h2.1 cu]
  · obtain ⟨l, k, h3, h4, h5, h6, -⟩ := three i
    by_cases h7 : l = j
    · exact hw.2 k (fun e => h5 (h7.trans e.symm)) (h1.2 k h4)
    · exact hw.2 l h7 (h1.2 l h3)

omit hX in
lemma base_axis {u v w : Vec} (v0 : v ≠ 0) (w0 : w ≠ 0) {b : Fin 3} (hu : Ax b u)
    (uv : dot u v = 0) (uw : dot u w = 0) (vw : dot v w = 0) :
    value X a S u ∨ value X a S v ∨ value X a S w := by
  by_cases hb : b = a
  · subst hb; exact Or.inl (Or.inr (Or.inl hu))
  have h1 := hu.zero uv
  have h2 := hu.zero uw
  rcases classify v0 with h | ⟨i, h⟩ | ⟨c, h⟩
  · exact absurd h1 (h b)
  · have : i = b := by by_contra e; exact h.2 b (Ne.symm e) h1
    subst this
    rcases h.of_dot vw w0 with h3 | h3 | h3
    · exact absurd h2 (h3 i)
    · rcases col_mate hb hF h h3 vw with h4 | h4
      · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨i, hb, h, h4.1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hb, h3, h4.2⟩)))
    · exact absurd h2 h3.1
  · by_cases hc : c = a
    · subst hc; exact Or.inr (Or.inl (Or.inr (Or.inl h)))
    have h3 := h.zero vw
    have hbc : b ≠ c := by rintro rfl; exact h.1 h1
    have h4 : ∀ l, l ≠ a → w l = 0 := by
      intro l hl
      have : l = b ∨ l = c := by omega
      rcases this with rfl | rfl <;> assumption
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨fun e => w0 (by
      ext l; by_cases hl : l = a
      · subst hl; exact e
      · exact h4 l hl), h4⟩)))

omit hX hF in
lemma ax_of_two {i : Fin 3} {u v w : Vec} (w0 : w ≠ 0) (hu : Pl i u) (hv : Pl i v)
    (uv : dot u v = 0) (uw : dot u w = 0) (vw : dot v w = 0) : Ax i w := by
  have h := opp_of hu uw ((mate_iff hu hv uv w).1 vw)
  obtain ⟨j, k, hj, hk, hjk, hl, hd⟩ := three i
  rw [Opp, hd] at h
  have hj0 : w j = 0 := by nlinarith [mul_self_nonneg (w j), mul_self_nonneg (w k)]
  have hk0 : w k = 0 := by nlinarith [mul_self_nonneg (w j), mul_self_nonneg (w k)]
  rcases hu.of_dot uw w0 with h1 | h1 | h1
  · exact absurd hj0 (h1 j)
  · exact absurd hj0 (h1.2 j hj)
  · exact h1

omit hX hF in
lemma Same.smul {i : Fin 3} {t t' : ℝ} (ht : t ≠ 0) (ht' : t' ≠ 0) {u v : Vec}
    (h : Same i (t • u) (t' • v)) : Same i u v := by
  intro j k hj hk
  have := h j k hj hk
  simp only [Pi.smul_apply, smul_eq_mul] at this
  have h2 : (t * t') * (u j * v k - u k * v j) = 0 := by linear_combination this
  linarith [(mul_eq_zero.1 h2).resolve_left (mul_ne_zero ht ht')]

omit hX hF in
lemma dot_smul2 {t t' : ℝ} (ht : t ≠ 0) (ht' : t' ≠ 0) {u v : Vec} (h : dot (t • u) (t' • v) = 0) :
    dot u v = 0 := by
  rw [dot_smul, dot_comm, dot_smul, dot_comm] at h
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ht)).resolve_left ht'

/-- `u` is a (nonzero) multiple of some `X r`. -/
def Has (X : ι → Vec) (u : Vec) : Prop := ∃ r, ∃ t : ℝ, t ≠ 0 ∧ u = t • X r

omit hX in
lemma base_side {i : Fin 3} {u v w : Vec} (hu : Pl i u) (hv : Has X v) (hw : Has X w)
    (uv : dot u v = 0) (uw : dot u w = 0) (vw : dot v w = 0) :
    value X a S u ∨ value X a S v ∨ value X a S w := by
  have sm := same_of_dot hu uv uw
  obtain ⟨r, t, ht, rfl⟩ := hv
  obtain ⟨s, t', ht', rfl⟩ := hw
  have hs : Side i (X r) (X s) := ⟨dot_smul2 ht ht' vw, sm.smul ht ht'⟩
  by_cases h1 : r ∈ S
  · exact Or.inr (Or.inl (Or.inl ⟨r, h1, t, ht, rfl⟩))
  by_cases h2 : s ∈ S
  · exact Or.inr (Or.inr (Or.inl ⟨s, h2, t', ht', rfl⟩))
  by_cases hi : i = a
  · subst hi; rcases hF.side r s hs with h | h
    exacts [absurd h h1, absurd h h2]
  refine Or.inl (Or.inr (Or.inr ⟨i, hi, hu, Or.inl ⟨r, ⟨h1, s, h2, hs⟩, ?_⟩⟩))
  rw [dot_comm, dot_smul, dot_comm] at uv
  exact (mul_eq_zero.1 uv).resolve_left ht

/-- Every base gets a 1. -/
lemma value_base {u v w : Vec} (cu : (∀ i, u i ≠ 0) → Has X u) (cv : (∀ i, v i ≠ 0) → Has X v)
    (cw : (∀ i, w i ≠ 0) → Has X w) (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (uv : dot u v = 0) (uw : dot u w = 0) (vw : dot v w = 0) :
    value X a S u ∨ value X a S v ∨ value X a S w := by
  have vu : dot v u = 0 := by rw [dot_comm]; exact uv
  have wu : dot w u = 0 := by rw [dot_comm]; exact uw
  have wv : dot w v = 0 := by rw [dot_comm]; exact vw
  rcases classify u0 with hu | ⟨i, hu⟩ | ⟨b, hu⟩
  · rcases classify v0 with hv | ⟨j, hv⟩ | ⟨b, hv⟩
    · rcases classify w0 with hw | ⟨k, hw⟩ | ⟨b, hw⟩
      · obtain ⟨r, t, ht, rfl⟩ := cu hu
        obtain ⟨s, t', ht', rfl⟩ := cv hv
        obtain ⟨q, t'', ht'', rfl⟩ := cw hw
        rcases hF.triple r s q (dot_smul2 ht ht' uv) (dot_smul2 ht ht'' uw) (dot_smul2 ht' ht'' vw)
          with h | h | h
        · exact Or.inl (Or.inl ⟨r, h, t, ht, rfl⟩)
        · exact Or.inr (Or.inl (Or.inl ⟨s, h, t', ht', rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨q, h, t'', ht'', rfl⟩))
      · have := base_side hF hw (cu hu) (cv hv) wu wv uv; tauto
      · have := base_axis hF u0 v0 hw wu wv uv; tauto
    · rcases hv.of_dot vw w0 with hw | hw | hw
      · have := base_side hF hv (cu hu) (cw hw) vu vw uw; tauto
      · have := base_axis hF v0 w0 (ax_of_two u0 hv hw vw vu wu) uv uw vw; tauto
      · have := base_axis hF u0 v0 hw wu wv uv; tauto
    · have := base_axis hF u0 w0 hv vu vw uw; tauto
  · rcases hu.of_dot uv v0 with hv | hv | hv
    · rcases hu.of_dot uw w0 with hw | hw | hw
      · exact base_side hF hu (cv hv) (cw hw) uv uw vw
      · have := base_axis hF u0 w0 (ax_of_two v0 hu hw uw uv wv) vu vw uw; tauto
      · have := base_axis hF u0 v0 hw wu wv uv; tauto
    · have := base_axis hF u0 v0 (ax_of_two w0 hu hv uv uw vw) wu wv uv; tauto
    · have := base_axis hF u0 w0 hv vu vw uw; tauto
  · exact base_axis hF v0 w0 hu uv uw vw

end Value

/-- **The criterion** (math-model 047, sections 1 and 3): if the test succeeds for one axis `a` and one
set `S`, then the listed bases have a colouring.  `X`: interior vectors that contain, up to factors, all
interior rays of the system; there may be more of them. -/
theorem no_fit {V : Type*} {x : V → E} {T : Finset (Finset V)} (hT : Realizes x T)
    (hK : VectorUncolourable x T) {e : Fin 3 → E} (he : Orthonormal ℝ e) (hX : ∀ r i, X r i ≠ 0)
    (hR : ∀ v, (∀ i, coords e (x v) i ≠ 0) → Has X (coords e (x v))) (a : Fin 3) (S : Set ι) :
    ¬Fits X a S := by
  classical
  intro hF
  obtain ⟨t, ht, h⟩ := hK {v | value X a S (coords e (x v))} (fun v hv w hw _ h0 =>
    value_indep hX hF (by rw [← inner_eq_dot he]; exact h0) hv hw)
  obtain ⟨h3, h0, ho⟩ := hT t ht
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 h3
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h h0
  have o : ∀ p ∈ ({u, v, w} : Finset V), ∀ q ∈ ({u, v, w} : Finset V), p ≠ q →
      dot (coords e (x p)) (coords e (x q)) = 0 := fun p hp q hq hpq => by
    rw [← inner_eq_dot he]; exact ho p hp q hq hpq
  have := value_base hX hF (hR u) (hR v) (hR w) (coords_ne he h0.1) (coords_ne he h0.2.1)
    (coords_ne he h0.2.2) (o u (by simp) v (by simp) uv) (o u (by simp) w (by simp) uw)
    (o v (by simp) w (by simp) vw)
  simp only [Set.mem_setOf_eq] at h
  tauto

end TwelveInterior
