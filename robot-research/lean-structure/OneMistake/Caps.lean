import OneMistake.Mistake
import Exchange.General

/-!
# Caps and islands in any real inner product space

`Cap s p v`: `cos² > s` for the angle between the lines of `p` and `v`; `s = 1/2` is 45 degrees.
`y : V → H` gives the rays, `T` is a list of bases, `W` = the rays in bases.
Everything is proved here for `s ≥ 1/2` and with "every direction has at least `j` failing bases";
the plain statements are in `Main.lean`.
-/

open scoped InnerProductSpace symmDiff Topology Pointwise
open Classical TriangleRules

namespace OneMistake

section Space
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The angle between the lines of `p` and `v` has `cos² > s`. -/
def Cap (s : ℝ) (p v : H) : Prop := s * (‖p‖ ^ 2 * ‖v‖ ^ 2) < ⟪p, v⟫_ℝ ^ 2

theorem near_iff_cap {p v : E} : Exchange.Near p v ↔ Cap (1 / 2) p v := by
  unfold Exchange.Near Cap; constructor <;> intro h <;> linarith

variable {s : ℝ}

theorem cap_not_orth (hs : 1 / 2 ≤ s) {p u v : H} (hu : Cap s p u) (hv : Cap s p v) :
    ⟪u, v⟫_ℝ ≠ 0 := by
  have key : ∀ w, Cap s p w → Exchange.General.NearK ℝ p w := by
    intro w hw
    unfold Cap at hw
    unfold Exchange.General.NearK
    rw [Real.norm_eq_abs, sq_abs]
    have : 0 ≤ ‖p‖ ^ 2 * ‖w‖ ^ 2 := by positivity
    nlinarith
  exact Exchange.General.nearK_not_orth (key u hu) (key v hv)

theorem cap_ne (hs : 0 ≤ s) {p v : H} (h : Cap s p v) : ⟪p, v⟫_ℝ ≠ 0 := by
  intro h0
  unfold Cap at h
  rw [h0] at h
  have : 0 ≤ s * (‖p‖ ^ 2 * ‖v‖ ^ 2) := by positivity
  nlinarith

/-- Two rays in one circle: the sign of their product is the product of their signs. -/
theorem cap_sign (hs : 1 / 2 ≤ s) {p u v : H} (hu : Cap s p u) (hv : Cap s p v) :
    0 < ⟪p, u⟫_ℝ * ⟪p, v⟫_ℝ * ⟪u, v⟫_ℝ := by
  have a0 := cap_ne (by linarith) hu
  have b0 := cap_ne (by linarith) hv
  have hP : 0 < ‖p‖ ^ 2 := by
    have : p ≠ 0 := by rintro rfl; simp at a0
    positivity
  have cs := real_inner_mul_inner_self_le (‖p‖ ^ 2 • u - ⟪p, u⟫_ℝ • p) (‖p‖ ^ 2 • v - ⟪p, v⟫_ℝ • p)
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm p u, real_inner_comm p v] at cs
  simp only [real_inner_self_eq_norm_sq] at cs
  unfold Cap at hu hv
  have U0 := sq_nonneg ‖u‖
  have V0 := sq_nonneg ‖v‖
  have cu := real_inner_mul_inner_self_le p u
  have cv := real_inner_mul_inner_self_le p v
  simp only [real_inner_self_eq_norm_sq] at cu cv
  set P := ‖p‖ ^ 2
  set U := ‖u‖ ^ 2
  set W := ‖v‖ ^ 2
  set a := ⟪p, u⟫_ℝ
  set b := ⟪p, v⟫_ℝ
  set c := ⟪u, v⟫_ℝ
  have hu' : P * U - a ^ 2 < a ^ 2 := by nlinarith [mul_nonneg hP.le U0]
  have hv' : P * W - b ^ 2 < b ^ 2 := by nlinarith [mul_nonneg hP.le V0]
  have cu' : 0 ≤ P * U - a ^ 2 := by nlinarith
  have cv' : 0 ≤ P * W - b ^ 2 := by nlinarith
  have m : (P * U - a ^ 2) * (P * W - b ^ 2) < a ^ 2 * b ^ 2 :=
    mul_lt_mul'' hu' hv' cu' cv'
  have e : P ^ 2 * (P * c - a * b) ^ 2 ≤ P ^ 2 * ((P * U - a ^ 2) * (P * W - b ^ 2)) := by
    nlinarith [cs]
  have e' := le_of_mul_le_mul_left e (by positivity)
  have f : 0 < P * (a * b * c) := by nlinarith [mul_nonneg (sq_nonneg P) (sq_nonneg c)]
  exact pos_of_mul_pos_right f hP.le

theorem cap_open (v : H) : IsOpen {q : H | Cap s q v} := by
  unfold Cap; exact isOpen_lt (by fun_prop) (by fun_prop)

/-- One half of a double cap. -/
def Half (s : ℝ) (p v : H) : Set H := {q | Cap s q v ∧ 0 < ⟪p, v⟫_ℝ * ⟪q, v⟫_ℝ}

theorem half_open (p v : H) : IsOpen (Half s p v) := by
  have h : IsOpen {q : H | 0 < ⟪p, v⟫_ℝ * ⟪q, v⟫_ℝ} := isOpen_lt (by fun_prop) (by fun_prop)
  exact (cap_open v).inter h

theorem cap_pos_iff (hs : 0 ≤ s) {q v : H} :
    Cap s q v ∧ 0 < ⟪q, v⟫_ℝ ↔ √s * (‖q‖ * ‖v‖) < ⟪q, v⟫_ℝ := by
  have e : (√s * (‖q‖ * ‖v‖)) ^ 2 = s * (‖q‖ ^ 2 * ‖v‖ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt hs]; ring
  have h0 : 0 ≤ √s * (‖q‖ * ‖v‖) := by positivity
  unfold Cap
  rw [← e]
  constructor
  · rintro ⟨h1, h2⟩; exact lt_of_pow_lt_pow_left₀ 2 h2.le h1
  · intro h; exact ⟨pow_lt_pow_left₀ h h0 two_ne_zero, h0.trans_lt h⟩

theorem convex_pos (hs : 0 ≤ s) (v : H) : Convex ℝ {q : H | Cap s q v ∧ 0 < ⟪q, v⟫_ℝ} := by
  simp only [cap_pos_iff hs]
  intro q hq r hr a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hq hr ⊢
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h1 : ‖a • q + b • r‖ ≤ a * ‖q‖ + b * ‖r‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h2 : √s * (‖a • q + b • r‖ * ‖v‖) ≤ √s * ((a * ‖q‖ + b * ‖r‖) * ‖v‖) := by gcongr
  have h3 : a * (√s * (‖q‖ * ‖v‖)) + b * (√s * (‖r‖ * ‖v‖)) < a * ⟪q, v⟫_ℝ + b * ⟪r, v⟫_ℝ := by
    rcases ha.eq_or_lt with rfl | ha'
    · have : b = 1 := by linarith
      subst this; simpa using hr
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hq ha')
        (mul_le_mul_of_nonneg_left hr.le hb)
  calc _ ≤ _ := h2
    _ = _ := by ring
    _ < _ := h3

theorem half_convex (hs : 0 ≤ s) (p v : H) : Convex ℝ (Half s p v) := by
  rcases lt_trichotomy ⟪p, v⟫_ℝ 0 with h | h | h
  · have : Half s p v = {q | Cap s q (-v) ∧ 0 < ⟪q, -v⟫_ℝ} := by
      ext q
      simp only [Half, Cap, Set.mem_ofPred_eq, inner_neg_right, norm_neg, neg_sq]
      refine and_congr_right fun _ => ⟨fun k => ?_, fun k => ?_⟩
      · by_contra hn; push Not at hn; nlinarith
      · nlinarith
    rw [this]; exact convex_pos hs _
  · have : Half s p v = ∅ := by
      ext q; simp [Half, h]
    rw [this]; exact convex_empty
  · have : Half s p v = {q | Cap s q v ∧ 0 < ⟪q, v⟫_ℝ} := by
      ext q
      exact and_congr_right fun _ => mul_pos_iff_of_pos_left h
    rw [this]; exact convex_pos hs _

/-- Bessel for two orthogonal vectors, without division. -/
theorem bessel_two {p u v : H} (h : ⟪u, v⟫_ℝ = 0) :
    ⟪p, u⟫_ℝ ^ 2 * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2 * ‖u‖ ^ 2 ≤ ‖p‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  have ha0 : 0 < ‖u‖ ^ 2 := by positivity
  have hb0 : 0 < ‖v‖ ^ 2 := by positivity
  have key := real_inner_self_nonneg (x := (‖u‖ ^ 2 * ‖v‖ ^ 2) • p - (‖v‖ ^ 2 * ⟪p, u⟫_ℝ) • u
    - (‖u‖ ^ 2 * ⟪p, v⟫_ℝ) • v)
  have h' : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    h, h', real_inner_comm p u, real_inner_comm p v] at key
  simp only [real_inner_self_eq_norm_sq] at key
  have e : 0 ≤ (‖u‖ ^ 2 * ‖v‖ ^ 2) * (‖p‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 -
      (⟪p, u⟫_ℝ ^ 2 * ‖v‖ ^ 2 + ⟪p, v⟫_ℝ ^ 2 * ‖u‖ ^ 2)) := by nlinarith [key]
  linarith [nonneg_of_mul_nonneg_right e (mul_pos ha0 hb0)]

/-! ### Cells -/

variable {V : Type*} {G : SimpleGraph V} {T : Finset (Finset V)} {y : V → H}

/-- The rays in the circle of level `s` round `p`. -/
def capSet (s : ℝ) (y : V → H) (p : H) : Set V := {v | Cap s p (y v)}

/-- `G` only joins orthogonal rays. -/
def Orthogonal (G : SimpleGraph V) (y : V → H) : Prop := ∀ v w, G.Adj v w → ⟪y v, y w⟫_ℝ = 0

theorem capSet_indep (hs : 1 / 2 ≤ s) (hG : Orthogonal G y) (p : H) : Indep G (capSet s y p) :=
  fun v hv w hw e => cap_not_orth hs hv hw (hG v w e)

/-- The directions `q` in the same halves of the caps of all rays in bases that contain `p`. -/
def Cell (s : ℝ) (T : Finset (Finset V)) (y : V → H) (p : H) : Set H :=
  {q | ∀ v, (∃ t ∈ T, v ∈ t) → Cap s p (y v) → Cap s q (y v) ∧ 0 < ⟪p, y v⟫_ℝ * ⟪q, y v⟫_ℝ}

theorem mem_cell_self (hs : 0 ≤ s) (p : H) : p ∈ Cell s T y p :=
  fun _ _ h => ⟨h, mul_self_pos.2 (cap_ne hs h)⟩

theorem cell_eq (p : H) : Cell s T y p =
    ⋂ v ∈ {v | (∃ t ∈ T, v ∈ t) ∧ Cap s p (y v)}, Half s p (y v) := by
  ext q
  simp only [Cell, Half, Set.mem_ofPred_eq, Set.mem_iInter, and_imp]

theorem cell_convex (hs : 0 ≤ s) (p : H) : Convex ℝ (Cell s T y p) := by
  rw [cell_eq]; exact convex_iInter₂ fun v _ => half_convex hs p (y v)

theorem cell_open (p : H) : IsOpen (Cell s T y p) := by
  rw [cell_eq]
  refine Set.Finite.isOpen_biInter ((T.biUnion id).finite_toSet.subset ?_) fun v _ => half_open p (y v)
  rintro v ⟨⟨t, ht, hv⟩, -⟩
  simpa using ⟨t, ht, hv⟩

/-- A cell is a cone. -/
theorem cell_cone {p q : H} (hq : q ∈ Cell s T y p) {r : ℝ} (hr : 0 < r) : r • q ∈ Cell s T y p := by
  intro v hv h
  obtain ⟨h1, h2⟩ := hq v hv h
  unfold Cap at h1 ⊢
  rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hr.le]
  constructor
  · have := mul_lt_mul_of_pos_left h1 (pow_pos hr 2)
    nlinarith [this]
  · have := mul_pos hr h2
    nlinarith [this]

variable (hs : 1 / 2 ≤ s) (hG : Orthogonal G y) (hT : Cliques G T) {j : ℕ}
  (hj : ∀ p, j ≤ (failing T (capSet s y p)).card)

include hs hG hT

/-- If `q` lies in all caps of the rays in bases that contain `p`, and at least as many bases fail
at `q` as at `p`, then the same bases fail and the same rays in bases are 1. -/
theorem same_caps {p q : H} (hle : (failing T (capSet s y p)).card ≤ (failing T (capSet s y q)).card)
    (hq : ∀ v, (∃ t ∈ T, v ∈ t) → Cap s p (y v) → Cap s q (y v)) :
    failing T (capSet s y q) = failing T (capSet s y p) ∧
      ∀ v, (∃ t ∈ T, v ∈ t) → (Cap s q (y v) ↔ Cap s p (y v)) := by
  obtain ⟨h1, h2⟩ := same_ones hT (capSet_indep hs hG q) (fun v hv hb => hq v hb hv) hle
  exact ⟨h1, fun v hv => ⟨fun h => h2 v h hv, hq v hv⟩⟩

theorem cell_same {p q : H} (hle : (failing T (capSet s y p)).card ≤ (failing T (capSet s y q)).card)
    (hq : q ∈ Cell s T y p) : Cell s T y q = Cell s T y p := by
  obtain ⟨-, h2⟩ := same_caps hs hG hT hle fun v hv h => (hq v hv h).1
  ext r
  constructor
  · intro hr v hv h
    have hqv := hq v hv h
    have hrv := hr v hv hqv.1
    refine ⟨hrv.1, ?_⟩
    have h3 : 0 < (⟪p, y v⟫_ℝ * ⟪q, y v⟫_ℝ) * (⟪q, y v⟫_ℝ * ⟪r, y v⟫_ℝ) := mul_pos hqv.2 hrv.2
    have h4 := mul_self_pos.2 (cap_ne (by linarith) hqv.1)
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg h4.le (neg_nonneg.2 hn)]
  · intro hr v hv h
    have h' := (h2 v hv).1 h
    have hqv := hq v hv h'
    have hrv := hr v hv h'
    refine ⟨hrv.1, ?_⟩
    have h3 : 0 < (⟪p, y v⟫_ℝ * ⟪q, y v⟫_ℝ) * (⟪p, y v⟫_ℝ * ⟪r, y v⟫_ℝ) := mul_pos hqv.2 hrv.2
    have h4 := mul_self_pos.2 (cap_ne (by linarith) h')
    by_contra hn; push Not at hn
    nlinarith [mul_nonneg h4.le (neg_nonneg.2 hn)]

include hj

/-- **The regions where exactly `j` bases fail.**  If at least `j` bases fail everywhere, the
connected part of `p` in `{exactly j fail}` is the cell of `p`. -/
theorem component_eq_cell {p : H} (hp : (failing T (capSet s y p)).card = j) :
    connectedComponentIn {q | (failing T (capSet s y q)).card = j} p = Cell s T y p := by
  have h0 : 0 ≤ s := by linarith
  have sub : ∀ q, (failing T (capSet s y q)).card = j →
      Cell s T y q ⊆ {q | (failing T (capSet s y q)).card = j} := by
    intro q hq r hr
    have := (same_caps hs hG hT (by rw [hq]; exact hj r) fun v hv h => (hr v hv h).1).1
    rw [Set.mem_ofPred_eq, this, hq]
  apply subset_antisymm
  · let U : Set H := ⋃ q ∈ {q | (failing T (capSet s y q)).card = j ∧ q ∉ Cell s T y p}, Cell s T y q
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := U) (cell_open p)
      (isOpen_biUnion fun q _ => cell_open q) ?_ ?_ ⟨p, mem_connectedComponentIn hp, mem_cell_self h0 p⟩
    · rw [Set.disjoint_left]
      intro r hr hr'
      obtain ⟨q, ⟨hq, hqp⟩, hrq⟩ := Set.mem_iUnion₂.1 hr'
      have e1 := cell_same hs hG hT (by rw [hp]; exact hj r) hr
      have e2 := cell_same hs hG hT (by rw [hq]; exact hj r) hrq
      exact hqp (e1 ▸ e2 ▸ mem_cell_self h0 q)
    · intro q hq
      have hq' := connectedComponentIn_subset _ _ hq
      by_cases hc : q ∈ Cell s T y p
      · exact Or.inl hc
      · exact Or.inr (Set.mem_iUnion₂.2 ⟨q, ⟨hq', hc⟩, mem_cell_self h0 q⟩)
  · exact (cell_convex h0 p).isPreconnected.subset_connectedComponentIn (mem_cell_self h0 p) (sub p hp)

omit hj hG hT in
/-- Without the signs: all caps together are the cell and its mirror image. -/
theorem cell_union_neg (p : H) :
    {q | ∀ v, (∃ t ∈ T, v ∈ t) → Cap s p (y v) → Cap s q (y v)} =
      Cell s T y p ∪ -Cell s T y p := by
  have h0 : 0 ≤ s := by linarith
  have cneg : ∀ q v : H, Cap s (-q) v ↔ Cap s q v := by
    intro q v; unfold Cap; rw [inner_neg_left, norm_neg, neg_sq]
  ext q
  constructor
  · intro hq
    by_cases hex : ∃ v0, (∃ t ∈ T, v0 ∈ t) ∧ Cap s p (y v0)
    · obtain ⟨v0, hv0, h00⟩ := hex
      have key : ∀ v, (∃ t ∈ T, v ∈ t) → Cap s p (y v) →
          0 < (⟪p, y v⟫_ℝ * ⟪q, y v⟫_ℝ) * (⟪p, y v0⟫_ℝ * ⟪q, y v0⟫_ℝ) := by
        intro v hv h
        have h1 := cap_sign hs h h00
        have h2 := cap_sign hs (hq v hv h) (hq v0 hv0 h00)
        have h3 := mul_pos h1 h2
        have h4 : 0 < ⟪y v, y v0⟫_ℝ ^ 2 := by
          have := cap_not_orth hs h h00
          positivity
        have h5 : 0 < ⟪y v, y v0⟫_ℝ ^ 2 *
            ((⟪p, y v⟫_ℝ * ⟪q, y v⟫_ℝ) * (⟪p, y v0⟫_ℝ * ⟪q, y v0⟫_ℝ)) := by nlinarith [h3]
        exact pos_of_mul_pos_right h5 h4.le
      rcases lt_or_ge 0 (⟪p, y v0⟫_ℝ * ⟪q, y v0⟫_ℝ) with hσ | hσ
      · exact Or.inl fun v hv h => ⟨hq v hv h, by
          by_contra hn; push Not at hn; nlinarith [key v hv h]⟩
      · refine Or.inr fun v hv h => ⟨(cneg _ _).2 (hq v hv h), ?_⟩
        rw [inner_neg_left]
        by_contra hn; push Not at hn
        nlinarith [key v hv h]
    · exact Or.inl fun v hv h => absurd ⟨v, hv, h⟩ hex
  · rintro (hq | hq) v hv h
    · exact (hq v hv h).1
    · exact (cneg _ _).1 (hq v hv h).1

/-- **Two regions touch only where two circles meet.** -/
theorem touch {p q r : H} (hp : (failing T (capSet s y p)).card = j)
    (hq : (failing T (capSet s y q)).card = j) (hne : Cell s T y p ≠ Cell s T y q)
    (hrp : r ∈ closure (Cell s T y p)) (hrq : r ∈ closure (Cell s T y q)) (hr : r ≠ 0) :
    ∃ u w, (∃ t ∈ T, u ∈ t) ∧ (∃ t ∈ T, w ∈ t) ∧ (Cap s p (y u) ∧ ¬Cap s q (y u)) ∧
      (Cap s q (y w) ∧ ¬Cap s p (y w)) ∧ ⟪r, y u⟫_ℝ ^ 2 = s * (‖r‖ ^ 2 * ‖y u‖ ^ 2) ∧
      ⟪r, y w⟫_ℝ ^ 2 = s * (‖r‖ ^ 2 * ‖y w‖ ^ 2) := by
  have h0 : 0 ≤ s := by linarith
  -- what the closure keeps
  have cl : ∀ p', r ∈ closure (Cell s T y p') → ∀ v, (∃ t ∈ T, v ∈ t) → Cap s p' (y v) →
      s * (‖r‖ ^ 2 * ‖y v‖ ^ 2) ≤ ⟪r, y v⟫_ℝ ^ 2 ∧ 0 ≤ ⟪p', y v⟫_ℝ * ⟪r, y v⟫_ℝ := by
    intro p' h v hv hc
    have hcl : IsClosed {r : H | s * (‖r‖ ^ 2 * ‖y v‖ ^ 2) ≤ ⟪r, y v⟫_ℝ ^ 2 ∧
        0 ≤ ⟪p', y v⟫_ℝ * ⟪r, y v⟫_ℝ} := by
      have k1 : IsClosed {r : H | s * (‖r‖ ^ 2 * ‖y v‖ ^ 2) ≤ ⟪r, y v⟫_ℝ ^ 2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have k2 : IsClosed {r : H | 0 ≤ ⟪p', y v⟫_ℝ * ⟪r, y v⟫_ℝ} :=
        isClosed_le (by fun_prop) (by fun_prop)
      exact k1.inter k2
    exact hcl.closure_subset_iff.2 (fun z hz => And.intro (hz v hv hc).1.le (hz v hv hc).2.le) h
  have co : ∀ p', (failing T (capSet s y p')).card = j → r ∈ closure (Cell s T y p') →
      ∀ v, (∃ t ∈ T, v ∈ t) → ¬Cap s p' (y v) → ⟪r, y v⟫_ℝ ^ 2 ≤ s * (‖r‖ ^ 2 * ‖y v‖ ^ 2) := by
    intro p' hp' h v hv hc
    have hcl : IsClosed {r : H | ⟪r, y v⟫_ℝ ^ 2 ≤ s * (‖r‖ ^ 2 * ‖y v‖ ^ 2)} :=
      isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal (fun z hz => ?_) hcl h
    have := (same_caps hs hG hT (by rw [hp']; exact hj z) fun v hv h => (hz v hv h).1).2 v hv
    exact not_lt.1 fun k => hc (this.1 k)
  -- one direction of the comparison is enough, by symmetry
  have ex : ∀ p' q', (failing T (capSet s y p')).card = j → (failing T (capSet s y q')).card = j →
      Cell s T y p' ≠ Cell s T y q' → r ∈ closure (Cell s T y p') → r ∈ closure (Cell s T y q') →
      ∃ u, (∃ t ∈ T, u ∈ t) ∧ Cap s p' (y u) ∧ ¬Cap s q' (y u) := by
    intro p' q' hp' hq' hne' h1 h2
    by_contra hn
    push Not at hn
    have hin : q' ∈ Cell s T y p' := by
      intro v hv h
      have hqv := hn v hv h
      refine ⟨hqv, ?_⟩
      obtain ⟨a1, a2⟩ := cl p' h1 v hv h
      obtain ⟨-, b2⟩ := cl q' h2 v hv hqv
      have hrv : ⟪r, y v⟫_ℝ ≠ 0 := by
        intro h3
        rw [h3] at a1
        have hv0 : y v ≠ 0 := by
          intro h4; exact cap_ne h0 h (by rw [h4, inner_zero_right])
        have : 0 < s * (‖r‖ ^ 2 * ‖y v‖ ^ 2) := by
          have : 0 < s := by linarith
          positivity
        nlinarith
      have h5 := mul_nonneg a2 b2
      have h6 : 0 < ⟪r, y v⟫_ℝ ^ 2 := by positivity
      have h7 : 0 ≤ ⟪p', y v⟫_ℝ * ⟪q', y v⟫_ℝ := by
        refine nonneg_of_mul_nonneg_right (a := ⟪r, y v⟫_ℝ ^ 2) ?_ h6
        nlinarith [h5]
      exact lt_of_le_of_ne h7 (mul_ne_zero (cap_ne h0 h) (cap_ne h0 hqv)).symm
    exact hne' (cell_same hs hG hT (by rw [hp', hq']) hin).symm
  obtain ⟨u, hu, hu1, hu2⟩ := ex p q hp hq hne hrp hrq
  obtain ⟨w, hw, hw1, hw2⟩ := ex q p hq hp hne.symm hrq hrp
  exact ⟨u, w, hu, hw, ⟨hu1, hu2⟩, ⟨hw1, hw2⟩,
    le_antisymm (co q hq hrq u hu hu2) (cl p hrp u hu hu1).1,
    le_antisymm (co p hp hrp w hw hw2) (cl q hrq w hw hw1).1⟩

end Space

/-! ### Two circles in ℝ³ -/

/-- Two circles round different lines meet in finitely many directions. -/
theorem two_circles_finite {u w : E} (hu : u ≠ 0) (huw : ∀ r : ℝ, w ≠ r • u) :
    {r : E | ‖r‖ = 1 ∧ OnCircle r u ∧ OnCircle r w}.Finite := by
  have fin : ∀ α β : ℝ, {r : E | ‖r‖ = 1 ∧ ⟪r, u⟫_ℝ = α ∧ ⟪r, w⟫_ℝ = β}.Finite := by
    intro α β
    by_cases hsub : {r : E | ‖r‖ = 1 ∧ ⟪r, u⟫_ℝ = α ∧ ⟪r, w⟫_ℝ = β}.Subsingleton
    · exact hsub.finite
    · rw [Set.not_subsingleton_iff] at hsub
      obtain ⟨q0, ⟨a0, a1, a2⟩, q1, ⟨b0, b1, b2⟩, hne⟩ := hsub
      refine (Set.toFinite {q0, q1}).subset ?_
      rintro r ⟨c0, c1, c2⟩
      have hn : q1 - q0 ≠ 0 := sub_ne_zero.2 hne.symm
      obtain ⟨t, ht⟩ := BowTies.perp_unique (b := u) (d := w) (a := q1 - q0) (c := r - q0) hu hn huw
        (by rw [inner_sub_left, a1, b1, sub_self]) (by rw [inner_sub_left, a2, b2, sub_self])
        (by rw [inner_sub_left, a1, c1, sub_self]) (by rw [inner_sub_left, a2, c2, sub_self])
      have hr : r = q0 + t • (q1 - q0) := by rw [← ht]; abel
      have e : ∀ τ : ℝ, ‖q0 + τ • (q1 - q0)‖ ^ 2 =
          1 + τ * (2 * ⟪q0, q1 - q0⟫_ℝ) + τ ^ 2 * ‖q1 - q0‖ ^ 2 := by
        intro τ
        rw [norm_add_sq_real, a0, norm_smul, real_inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      have e1 := e 1
      rw [one_smul, add_sub_cancel, b0] at e1
      have e2 := e t
      rw [← hr, c0] at e2
      have h3 : t * (t - 1) * ‖q1 - q0‖ ^ 2 = 0 := by linear_combination t * e1 - e2
      have h4 : ‖q1 - q0‖ ^ 2 ≠ 0 := by positivity
      rcases mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right h4) with h | h
      · left; rw [hr, h, zero_smul, add_zero]
      · right
        have : t = 1 := by linarith
        rw [hr, this, one_smul]; simp
  have sq : ∀ r v : E, ‖r‖ = 1 → OnCircle r v →
      ⟪r, v⟫_ℝ = √(‖v‖ ^ 2 / 2) ∨ ⟪r, v⟫_ℝ = -√(‖v‖ ^ 2 / 2) := by
    intro r v hr h
    unfold OnCircle at h
    rw [hr] at h
    apply sq_eq_sq_iff_eq_or_eq_neg.1
    rw [Real.sq_sqrt (by positivity)]; linarith
  refine ((((fin (√(‖u‖ ^ 2 / 2)) (√(‖w‖ ^ 2 / 2))).union (fin (√(‖u‖ ^ 2 / 2)) (-√(‖w‖ ^ 2 / 2)))).union
    (fin (-√(‖u‖ ^ 2 / 2)) (√(‖w‖ ^ 2 / 2)))).union (fin (-√(‖u‖ ^ 2 / 2)) (-√(‖w‖ ^ 2 / 2)))).subset ?_
  rintro r ⟨hr, h1, h2⟩
  rcases sq r u hr h1 with a | a <;> rcases sq r w hr h2 with b | b
  · exact Or.inl (Or.inl (Or.inl ⟨hr, a, b⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨hr, a, b⟩))
  · exact Or.inl (Or.inr ⟨hr, a, b⟩)
  · exact Or.inr ⟨hr, a, b⟩

end OneMistake
