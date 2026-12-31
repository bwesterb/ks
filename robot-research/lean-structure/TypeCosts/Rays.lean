import TypeCosts.Equality
import SevenApart.Pairs
import NineRequired.General

/-!
# Sections 1 to 3 of 057 for rays: overlaps and counts
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open SevenApart (noSquare nn nn_norm nn_orth nn_sq nn_inner expand third_bound)
open ThreeSquares (cosSq)

namespace TypeCosts

/-! ### Overlaps -/

theorem overlap_nn (u v : E) : overlap u v = |⟪nn u, nn v⟫_ℝ| := by
  unfold overlap
  rw [nn_inner, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg u)), abs_of_nonneg (inv_nonneg.2 (norm_nonneg v)),
    div_eq_mul_inv, mul_inv]
  ring

theorem overlap_sq (u v : E) : overlap u v ^ 2 = cosSq u v := by rw [overlap_nn, sq_abs, nn_sq]

theorem overlap_nonneg (u v : E) : 0 ≤ overlap u v := by unfold overlap; positivity

theorem overlap_comm (u v : E) : overlap u v = overlap v u := by unfold overlap; rw [real_inner_comm, mul_comm]

theorem overlap_pos {u v : E} (h : ⟪u, v⟫_ℝ ≠ 0) : 0 < overlap u v := by
  have hu : u ≠ 0 := by rintro rfl; simp at h
  have hv : v ≠ 0 := by rintro rfl; simp at h
  unfold overlap
  exact div_pos (abs_pos.2 h) (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv))

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {u v : V}

/-- Two different rays have overlap less than 1. -/
theorem overlap_lt_one (hx : IsRays x) (h : u ≠ v) : overlap (x u) (x v) < 1 := by
  have hu := hx.ne_zero u
  have hv := hx.ne_zero v
  unfold overlap
  rw [div_lt_one (mul_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv))]
  refine lt_of_le_of_ne (abs_real_inner_le_norm _ _) fun e => ?_
  have : |⟪x u, x v⟫_ℝ / (‖x u‖ * ‖x v‖)| = 1 := by
    rw [abs_div, e, abs_of_nonneg (by positivity)]
    exact div_self (mul_ne_zero (norm_ne_zero_iff.2 hu) (norm_ne_zero_iff.2 hv))
  obtain ⟨-, r, -, hr⟩ := abs_real_inner_div_norm_mul_norm_eq_one_iff (x u) (x v) |>.1 this
  exact hx.not_parallel u v h r hr

/-- The adjacency of `orthGraph`. -/
theorem adj_iff {a b : V} : (orthGraph x).Adj a b ↔ a ≠ b ∧ ⟪x a, x b⟫_ℝ = 0 := Iff.rfl

theorem inner_ne {a b : V} (hab : a ≠ b) (h : ¬(orthGraph x).Adj a b) : ⟪x a, x b⟫_ℝ ≠ 0 := fun k => h ⟨hab, k⟩

theorem indep_iff {c : Set V} : (∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b) ↔ NoRightAngle x c :=
  ⟨fun h a ha b hb hab k => h a ha b hb ⟨hab, k⟩, fun h a ha b hb k => h a ha b hb k.1 k.2⟩

theorem colours_iff {c : Set V} : Colours (orthGraph x) F c ↔ NoRightAngle x c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c :=
  ⟨fun h => ⟨indep_iff.1 h.indep, h.meets⟩, fun h => ⟨indep_iff.2 h.1, h.2⟩⟩

/-- Products in a base of rays. -/
theorem base_inner (hx : IsRays x) {p q z : V} (pq : (orthGraph x).Adj p q) (pz : (orthGraph x).Adj p z) (qz : (orthGraph x).Adj q z)
    (e f : E) : ⟪e, f⟫_ℝ = ⟪e, nn (x p)⟫_ℝ * ⟪f, nn (x p)⟫_ℝ + ⟪e, nn (x q)⟫_ℝ * ⟪f, nn (x q)⟫_ℝ + ⟪e, nn (x z)⟫_ℝ * ⟪f, nn (x z)⟫_ℝ := by
  conv_lhs => rw [expand (nn_norm (hx.ne_zero p)) (nn_norm (hx.ne_zero q)) (nn_norm (hx.ne_zero z)) (nn_orth pq.2) (nn_orth pz.2)
    (nn_orth qz.2) f]
  simp only [inner_add_right, real_inner_smul_right]; ring

/-- Formula (1) of the text: `r·s = (r·z)(s·z)` for a triple forced by `r, s` with output `z`. -/
theorem forced_inner (hx : IsRays x) {r s : V} {t : Finset V} (ht : IsBase x t) {p q z : V} (f : Forced (orthGraph x) r s t p q z) :
    ⟪nn (x r), nn (x s)⟫_ℝ = ⟪nn (x r), nn (x z)⟫_ℝ * ⟪nn (x s), nn (x z)⟫_ℝ := by
  obtain ⟨mp, mq, mz⟩ := f.mem
  have k := base_inner hx (ht.isClique mp mq f.pq) (ht.isClique mp mz f.pz) (ht.isClique mq mz f.qz) (nn (x r)) (nn (x s))
  rw [k, nn_orth f.rp.2, nn_orth f.sq.2]; ring

/-- **The overlap in a gadget is at most 1/3** (section 1, and 027f). -/
theorem gadget_overlap (hx : IsRays x) {r s : V} {t₁ t₂ : Finset V} (h₁ : IsBase x t₁) (h₂ : IsBase x t₂)
    (g : Gadget (orthGraph x) r s t₁ t₂) : overlap (x r) (x s) ≤ 1 / 3 := by
  obtain ⟨-, p₁, q₁, z₁, p₂, q₂, z₂, f₁, f₂, hz⟩ := g
  rw [overlap_nn]
  exact third_bound (nn_norm (hx.ne_zero r)) (nn_norm (hx.ne_zero s)) (nn_norm (hx.ne_zero z₁)) (nn_norm (hx.ne_zero z₂))
    (nn_orth hz.2) (forced_inner hx h₁ f₁) (forced_inner hx h₂ f₂)

/-- In a base `y, a, b` with `b` at a right angle to `x`: `|x·y|² = 1 - |x·a|²`. -/
theorem mate_overlap (hx : IsRays x) {Y : Finset V} (hY : IsBase x Y) {y a b w : V} (h3 : Is3 Y y a b) (hb : (orthGraph x).Adj w b) :
    overlap (x w) (x y) ^ 2 = 1 - overlap (x w) (x a) ^ 2 := by
  have k := base_inner hx (hY.isClique h3.m.1 h3.m.2.1 h3.1) (hY.isClique h3.m.1 h3.m.2.2 h3.2.1) (hY.isClique h3.m.2.1 h3.m.2.2 h3.2.2.1)
    (nn (x w)) (nn (x w))
  rw [real_inner_self_eq_norm_sq, nn_norm (hx.ne_zero w), nn_orth hb.2] at k
  rw [overlap_nn, overlap_nn, sq_abs, sq_abs]
  linarith

theorem root_bound {p : ℝ} (h0 : 0 ≤ p) (h : 8 / 9 ≤ p ^ 2) : √8 / 3 ≤ p := by
  rw [div_le_iff₀ (by norm_num)]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

/-! ### Counting -/

section Count
variable {W : Type*} {G : SimpleGraph W} {F : Finset (Finset W)} {u v : W}

theorem mem_rays {w : W} : w ∈ rays F u v ↔ w = u ∨ w = v ∨ ∃ t ∈ F, w ∈ t := by
  simp only [rays, Finset.mem_insert, Finset.mem_biUnion, id]

theorem mem_extra {a b : W} : s(a, b) ∈ extra G F u v ↔ (a ∈ rays F u v ∧ b ∈ rays F u v) ∧ G.Adj a b ∧ ∀ t ∈ F, ¬(a ∈ t ∧ b ∈ t) := by
  simp only [extra, Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]

/-- Counting with names for the rays. -/
theorem count_le {n : ℕ} (φ : Fin n → W) (hφ : Function.Injective φ) (hr : ∀ i, φ i ∈ rays F u v) (P : Finset (Sym2 (Fin n)))
    (hP : ∀ i j, s(i, j) ∈ P → G.Adj (φ i) (φ j) ∧ ∀ t ∈ F, ¬(φ i ∈ t ∧ φ j ∈ t)) :
    n ≤ (rays F u v).card ∧ P.card ≤ (extra G F u v).card := by
  classical
  constructor
  · have := Finset.card_le_card (show Finset.univ.image φ ⊆ rays F u v from fun w hw => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw; exact hr i)
    rwa [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin] at this
  · rw [← Finset.card_image_of_injective P (Sym2.map.injective hφ)]
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
    clear he
    induction e' using Sym2.ind with
    | _ i j => rw [Sym2.map_mk]; exact mem_extra.2 ⟨⟨hr i, hr j⟩, hP i j he'⟩

theorem inj_of_nodup {n : ℕ} {φ : Fin n → W} (h : (List.ofFn φ).Nodup) : Function.Injective φ := List.nodup_ofFn.1 h

/-- A gadget has 8 rays and 5 contacts outside its two triples. -/
theorem gadget_counts {t₁ t₂ : Finset W} (g : Gadget G u v t₁ t₂) (hF : ∀ t, t ∈ F ↔ t = t₁ ∨ t = t₂) (huv : u ≠ v) :
    8 ≤ (rays F u v).card ∧ 5 ≤ (extra G F u v).card := by
  obtain ⟨dj, p₁, q₁, z₁, p₂, q₂, z₂, f₁, f₂, hz⟩ := g
  have d := fun {w} (h : w ∈ t₁) => Finset.disjoint_left.1 dj h
  have d' := fun {w} (h : w ∈ t₂) => Finset.disjoint_right.1 dj h
  obtain ⟨a1, a2, a3⟩ := f₁.mem
  obtain ⟨b1, b2, b3⟩ := f₂.mem
  have c1 := d a1; have c2 := d a2; have c3 := d a3
  have e1 := d' b1; have e2 := d' b2; have e3 := d' b3
  have r1 := f₁.r_out; have r2 := f₂.r_out; have s1 := f₁.s_out; have s2 := f₂.s_out
  have n1 := f₁.pq; have n2 := f₁.pz; have n3 := f₁.qz; have n4 := f₂.pq; have n5 := f₂.pz; have n6 := f₂.qz
  have m1 : t₁ ∈ F := (hF _).2 (Or.inl rfl)
  have m2 : t₂ ∈ F := (hF _).2 (Or.inr rfl)
  refine count_le ![u, v, p₁, q₁, z₁, p₂, q₂, z₂] (inj_of_nodup ?_) ?_ {s(0, 2), s(0, 5), s(1, 3), s(1, 6), s(4, 7)} ?_
  · simp only [List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil, Matrix.cons_val_zero, Matrix.cons_val_succ, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (rintro rfl; contradiction)
  · intro i
    rw [mem_rays]
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨_, m1, a1⟩), Or.inr (Or.inr ⟨_, m1, a2⟩), Or.inr (Or.inr ⟨_, m1, a3⟩),
      Or.inr (Or.inr ⟨_, m2, b1⟩), Or.inr (Or.inr ⟨_, m2, b2⟩), Or.inr (Or.inr ⟨_, m2, b3⟩)]
  · have H : ∀ i j : Fin 8, (i, j) ∈ ([(0, 2), (0, 5), (1, 3), (1, 6), (4, 7)] : List (Fin 8 × Fin 8)) →
        G.Adj (![u, v, p₁, q₁, z₁, p₂, q₂, z₂] i) (![u, v, p₁, q₁, z₁, p₂, q₂, z₂] j) ∧
          ∀ t ∈ F, ¬(![u, v, p₁, q₁, z₁, p₂, q₂, z₂] i ∈ t ∧ ![u, v, p₁, q₁, z₁, p₂, q₂, z₂] j ∈ t) := by
      intro i j h
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨f₁.rp, fun t ht k => by rcases (hF t).1 ht with rfl | rfl; exacts [r1 k.1, r2 k.1]⟩
      · exact ⟨f₂.rp, fun t ht k => by rcases (hF t).1 ht with rfl | rfl; exacts [r1 k.1, r2 k.1]⟩
      · exact ⟨f₁.sq, fun t ht k => by rcases (hF t).1 ht with rfl | rfl; exacts [s1 k.1, s2 k.1]⟩
      · exact ⟨f₂.sq, fun t ht k => by rcases (hF t).1 ht with rfl | rfl; exacts [s1 k.1, s2 k.1]⟩
      · exact ⟨hz, fun t ht k => by rcases (hF t).1 ht with rfl | rfl; exacts [e3 k.2, c3 k.1]⟩
    intro i j h
    rcases (by revert i j; decide : ∀ i j : Fin 8, s(i, j) ∈ ({s(0, 2), s(0, 5), s(1, 3), s(1, 6), s(4, 7)} : Finset (Sym2 (Fin 8))) →
      (i, j) ∈ ([(0, 2), (0, 5), (1, 3), (1, 6), (4, 7)] : List (Fin 8 × Fin 8)) ∨
      (j, i) ∈ ([(0, 2), (0, 5), (1, 3), (1, 6), (4, 7)] : List (Fin 8 × Fin 8))) i j h with k | k
    · exact H i j k
    · exact ⟨(H j i k).1.symm, fun t ht k' => (H j i k).2 t ht k'.symm⟩

end Count

/-! ### Sections 1 to 3 -/

open Classical in
/-- **Section 1.**  Two rays, not at a right angle, that are never 1 together: at least two triples of the list miss both.  If just two
do, they form a gadget and the overlap is at most 1/3. -/
theorem forbid_both (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (huv : ⟪x u, x v⟫_ℝ ≠ 0) (h : ¬Occurs (orthGraph x) F u v true true) :
    2 ≤ (F.filter fun t => u ∉ t ∧ v ∉ t).card ∧ ((F.filter fun t => u ∉ t ∧ v ∉ t).card = 2 →
      (∃ t₁ t₂, (∀ t, t ∈ F ∧ u ∉ t ∧ v ∉ t ↔ t = t₁ ∨ t = t₂) ∧ Gadget (orthGraph x) u v t₁ t₂) ∧ overlap (x u) (x v) ≤ 1 / 3) := by
  have hG := noSquare hx
  have nt : ¬Together (orthGraph x) F u v := fun ⟨c, hc, h1, h2⟩ => h ⟨c, hc, by simpa using h1, by simpa using h2⟩
  have key : (F.filter fun t => u ∉ t ∧ v ∉ t).card ≤ 2 → ∃ t₁ t₂, (∀ t, t ∈ F.filter (fun t => u ∉ t ∧ v ∉ t) ↔ t = t₁ ∨ t = t₂) ∧
      Gadget (orthGraph x) u v t₁ t₂ := fun h2 =>
    fail_two hG (fun k => huv k.2) nt ∅ _ h2 (fun t ht => by rw [Finset.mem_filter] at ht; exact ⟨hF t ht.1, ht.2⟩)
      (fun t ht => by
        by_cases k : u ∈ t
        · exact Or.inl k
        by_cases k' : v ∈ t
        · exact Or.inr (Or.inl k')
        exact Or.inr (Or.inr (Or.inl (Finset.mem_filter.2 ⟨ht, k, k'⟩))))
  constructor
  · by_contra hlt
    obtain ⟨t₁, t₂, e, g⟩ := key (by omega)
    have : (F.filter fun t => u ∉ t ∧ v ∉ t) = {t₁, t₂} := by ext t; rw [e t]; simp
    rw [this, Finset.card_pair g.ne] at hlt
    omega
  · intro h2
    obtain ⟨t₁, t₂, e, g⟩ := key h2.le
    have m := fun t ht => hF t (Finset.mem_filter.1 ((e t).2 ht)).1
    exact ⟨⟨t₁, t₂, fun t => by rw [← e t, Finset.mem_filter], g⟩, gadget_overlap hx (m _ (Or.inl rfl)) (m _ (Or.inr rfl)) g⟩

/-- **First row of the table**: rays not at a right angle that are never 1 together need two triples; with just two there are at least
8 rays and 5 other pairs, and the overlap is in `(0, 1/3]`. -/
theorem row_one (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hne : u ≠ v) (huv : ⟪x u, x v⟫_ℝ ≠ 0)
    (h : ¬Occurs (orthGraph x) F u v true true) : 2 ≤ F.card ∧ (F.card = 2 →
      8 ≤ (rays F u v).card ∧ 5 ≤ (extra (orthGraph x) F u v).card ∧ 0 < overlap (x u) (x v) ∧ overlap (x u) (x v) ≤ 1 / 3) := by
  classical
  obtain ⟨h1, h2⟩ := forbid_both hx hF huv h
  have hs := Finset.card_filter_le F fun t => u ∉ t ∧ v ∉ t
  refine ⟨h1.trans hs, fun e => ?_⟩
  obtain ⟨⟨t₁, t₂, e', g⟩, ho⟩ := h2 (by omega)
  have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun t => u ∉ t ∧ v ∉ t) F) (by omega)
  obtain ⟨k1, k2⟩ := gadget_counts g (F := F) (fun t => by
    rw [← e' t]
    exact ⟨fun ht => ⟨ht, (Finset.mem_filter.1 (hall.symm.subset ht)).2⟩, fun ht => ht.1⟩) hne
  exact ⟨k1, k2, overlap_pos huv, ho⟩

open Classical in
/-- **Section 2.**  If 1, 0 is impossible at `u, v`, at least three triples miss `u`.  If just three do and `u, v` are not at a right
angle, they are `Y = {v, a, b}` with `b ⟂ u` and a gadget for `u, a`, the three pairwise disjoint, and the overlap is at least `√8/3`.
(If `u, v` are at a right angle, at least nine miss `u`: `never_one`.) -/
theorem forbid_oneZero (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hne : u ≠ v) (h : ¬Occurs (orthGraph x) F u v true false) :
    3 ≤ (F.filter fun t => u ∉ t).card ∧ ((F.filter fun t => u ∉ t).card = 3 → ⟪x u, x v⟫_ℝ ≠ 0 ∧
      ∃ Y t₁ t₂ a b, (∀ t, t ∈ F ∧ u ∉ t ↔ t = Y ∨ t = t₁ ∨ t = t₂) ∧ Is3 Y v a b ∧ (orthGraph x).Adj u b ∧
        Gadget (orthGraph x) u a t₁ t₂ ∧ Disjoint Y t₁ ∧ Disjoint Y t₂ ∧ overlap (x u) (x a) ≤ 1 / 3 ∧
        overlap (x u) (x v) ^ 2 = 1 - overlap (x u) (x a) ^ 2 ∧ √8 / 3 ≤ overlap (x u) (x v)) := by
  obtain ⟨h1, h2⟩ := implication (noSquare hx) hF hne h
  refine ⟨h1, fun e => ?_⟩
  obtain ⟨nuv, Y, t₁, t₂, a, b, k1, k2, k3, k4, k5, k6, k7⟩ := h2 e
  have m := fun t ht => hF t ((k1 t).2 ht).1
  have o1 := gadget_overlap hx (m _ (by simp)) (m _ (by simp)) k5
  have o2 := mate_overlap hx (m Y (by simp)) k2 k3
  refine ⟨inner_ne hne nuv, Y, t₁, t₂, a, b, k1, k2, k3, k5, k6, k7, o1, o2, root_bound (overlap_nonneg _ _) ?_⟩
  have := overlap_nonneg (x u) (x a)
  nlinarith

/-- **Never 1**: at least nine triples miss a ray that cannot be 1 (027c; no hypothesis left). -/
theorem never_one (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h : ¬∃ c, Colours (orthGraph x) F c ∧ u ∈ c) [DecidablePred fun t : Finset V => u ∉ t] :
    9 ≤ (F.filter fun t => u ∉ t).card := by
  by_contra hlt
  obtain ⟨c, h1, h2, h3⟩ := NineRequired.exists_choice_through hx u hF (by convert (by omega : (F.filter fun t => u ∉ t).card ≤ 8))
  exact h ⟨c, colours_iff.2 ⟨h1, h3⟩, h2⟩

/-- **Section 3: equality takes six triples.**  Neither 1, 0 nor 0, 1 is possible at two different rays: at least six triples.
(No other hypothesis: 0, 0 and 1, 1 may be possible or not.) -/
theorem equality_needs_six (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hne : u ≠ v) (h : ¬Occurs (orthGraph x) F u v true false)
    (h' : ¬Occurs (orthGraph x) F u v false true) : 6 ≤ F.card := by
  classical
  have h'' : ¬Occurs (orthGraph x) F v u true false := fun ⟨c, h1, h2, h3⟩ => h' ⟨c, h1, h3, h2⟩
  by_cases h1 : ∃ c, Colours (orthGraph x) F c ∧ u ∈ c
  · exact equality_six (noSquare hx) hF hne h h'' h1
  · have := never_one hx hF h1
    have := Finset.card_filter_le F fun t => u ∉ t
    omega

/-- **Second row of the table**: with just three triples in the list at least 10 rays and 6 other pairs, and the overlap is in
`[√8/3, 1)`. -/
theorem row_two (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hne : u ≠ v) (h : ¬Occurs (orthGraph x) F u v true false) :
    3 ≤ F.card ∧ (F.card = 3 → 10 ≤ (rays F u v).card ∧ 6 ≤ (extra (orthGraph x) F u v).card ∧ √8 / 3 ≤ overlap (x u) (x v) ∧
      overlap (x u) (x v) < 1) := by
  classical
  obtain ⟨h1, h2⟩ := forbid_oneZero hx hF hne h
  have hs := Finset.card_filter_le F fun t => u ∉ t
  refine ⟨h1.trans hs, fun e => ?_⟩
  obtain ⟨-, Y, t₁, t₂, a, b, k1, k2, k3, g, dj1, dj2, -, -, o⟩ := h2 (by omega)
  have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun t => u ∉ t) F) (by omega)
  have hF' : ∀ t, t ∈ F ↔ t = Y ∨ t = t₁ ∨ t = t₂ := fun t => by
    rw [← k1 t]
    exact ⟨fun ht => ⟨ht, (Finset.mem_filter.1 (hall.symm.subset ht)).2⟩, fun ht => ht.1⟩
  suffices H : 10 ≤ (rays F u v).card ∧ 6 ≤ (extra (orthGraph x) F u v).card from ⟨H.1, H.2, o, overlap_lt_one hx hne⟩
  obtain ⟨dj, p₁, q₁, z₁, p₂, q₂, z₂, f₁, f₂, hz⟩ := g
  obtain ⟨a1, a2, a3⟩ := f₁.mem
  obtain ⟨b1, b2, b3⟩ := f₂.mem
  have uY := ((k1 Y).2 (Or.inl rfl)).2
  obtain ⟨y1, y2, y3⟩ := k2.m
  have c1 := Finset.disjoint_left.1 dj a1; have c2 := Finset.disjoint_left.1 dj a2; have c3 := Finset.disjoint_left.1 dj a3
  have e1 := Finset.disjoint_right.1 dj b1; have e2 := Finset.disjoint_right.1 dj b2; have e3 := Finset.disjoint_right.1 dj b3
  have g1 := Finset.disjoint_left.1 dj1 y1; have g2 := Finset.disjoint_left.1 dj1 y2; have g3 := Finset.disjoint_left.1 dj1 y3
  have i1 := Finset.disjoint_left.1 dj2 y1; have i2 := Finset.disjoint_left.1 dj2 y2; have i3 := Finset.disjoint_left.1 dj2 y3
  have j1 := Finset.disjoint_right.1 dj1 a2; have j2 := Finset.disjoint_right.1 dj2 b2
  have r1 := f₁.r_out; have r2 := f₂.r_out
  have n1 := f₁.pq; have n2 := f₁.pz; have n3 := f₁.qz; have n4 := f₂.pq; have n5 := f₂.pz; have n6 := f₂.qz
  have n7 := k2.1; have n8 := k2.2.1; have n9 := k2.2.2.1
  have m0 : Y ∈ F := (hF' _).2 (Or.inl rfl)
  have m1 : t₁ ∈ F := (hF' _).2 (Or.inr (Or.inl rfl))
  have m2 : t₂ ∈ F := (hF' _).2 (Or.inr (Or.inr rfl))
  let L : List (Fin 10 × Fin 10) := [(0, 3), (0, 4), (0, 7), (2, 5), (2, 8), (6, 9)]
  refine count_le ![u, v, a, b, p₁, q₁, z₁, p₂, q₂, z₂] (inj_of_nodup ?_) ?_ {s(0, 3), s(0, 4), s(0, 7), s(2, 5), s(2, 8), s(6, 9)} ?_
  · simp only [List.ofFn_succ, List.ofFn_zero, List.nodup_cons, List.mem_cons, List.not_mem_nil, Matrix.cons_val_zero, Matrix.cons_val_succ, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
      (rintro rfl; contradiction)
  · intro i
    rw [mem_rays]
    fin_cases i
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨_, m0, y2⟩), Or.inr (Or.inr ⟨_, m0, y3⟩),
      Or.inr (Or.inr ⟨_, m1, a1⟩), Or.inr (Or.inr ⟨_, m1, a2⟩), Or.inr (Or.inr ⟨_, m1, a3⟩),
      Or.inr (Or.inr ⟨_, m2, b1⟩), Or.inr (Or.inr ⟨_, m2, b2⟩), Or.inr (Or.inr ⟨_, m2, b3⟩)]
  · have H : ∀ i j : Fin 10, (i, j) ∈ L →
        (orthGraph x).Adj (![u, v, a, b, p₁, q₁, z₁, p₂, q₂, z₂] i) (![u, v, a, b, p₁, q₁, z₁, p₂, q₂, z₂] j) ∧
          ∀ t ∈ F, ¬(![u, v, a, b, p₁, q₁, z₁, p₂, q₂, z₂] i ∈ t ∧ ![u, v, a, b, p₁, q₁, z₁, p₂, q₂, z₂] j ∈ t) := by
      intro i j h
      simp only [L, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨k3, fun t ht k => by rcases (hF' t).1 ht with rfl | rfl | rfl; exacts [uY k.1, r1 k.1, r2 k.1]⟩
      · exact ⟨f₁.rp, fun t ht k => by rcases (hF' t).1 ht with rfl | rfl | rfl; exacts [uY k.1, r1 k.1, r2 k.1]⟩
      · exact ⟨f₂.rp, fun t ht k => by rcases (hF' t).1 ht with rfl | rfl | rfl; exacts [uY k.1, r1 k.1, r2 k.1]⟩
      · exact ⟨f₁.sq, fun t ht k => by rcases (hF' t).1 ht with rfl | rfl | rfl; exacts [j1 k.2, g2 k.1, i2 k.1]⟩
      · exact ⟨f₂.sq, fun t ht k => by rcases (hF' t).1 ht with rfl | rfl | rfl; exacts [j2 k.2, g2 k.1, i2 k.1]⟩
      · exact ⟨hz, fun t ht k => by rcases (hF' t).1 ht with rfl | rfl | rfl; exacts [Finset.disjoint_right.1 dj1 a3 k.1, e3 k.2, c3 k.1]⟩
    intro i j h
    rcases (by revert i j; decide : ∀ i j : Fin 10, s(i, j) ∈ ({s(0, 3), s(0, 4), s(0, 7), s(2, 5), s(2, 8), s(6, 9)} : Finset (Sym2 (Fin 10))) →
      (i, j) ∈ ([(0, 3), (0, 4), (0, 7), (2, 5), (2, 8), (6, 9)] : List (Fin 10 × Fin 10)) ∨
      (j, i) ∈ ([(0, 3), (0, 4), (0, 7), (2, 5), (2, 8), (6, 9)] : List (Fin 10 × Fin 10))) i j h with k | k
    · exact H i j k
    · exact ⟨(H j i k).1.symm, fun t ht k' => (H j i k).2 t ht k'.symm⟩

end TypeCosts
