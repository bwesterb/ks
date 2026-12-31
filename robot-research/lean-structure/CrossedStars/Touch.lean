import CrossedStars.Frame

/-!
# Contacts in coordinates (056bp47, section 1)

READ THIS.  `touch_iff`: for wings at `X` or `Y` and at `C` or `D`, contact means `|z i - ε z j| = - log g`, where `(g, ε)` is `(c, 1)`, `(d, -1)`, `(d, 1)`, `(c, 1)` for `XC`, `XD`, `YC`, `YD`;
`leaf_once`: at most one right angle between leaves for each pair; `K_blocks`: `K` is the sum of the four numbers of contacts.
-/

open scoped InnerProductSpace
open TriangleRules SevenAndThree StrongLinks Finset

namespace CrossedStars

variable {V : Type} {x : V → E} {e : Fin 12 → Fin 3 → V}

theorem fin2 (a : Fin 2) : a = 0 ∨ a = 1 := by revert a; decide

/-- The four products `U · U'`, with a positive number. -/
theorem products {c d : ℝ} : ∀ k l : Fin 4, k < 2 → 2 ≤ l → (dir c d k).1 * (dir c d l).1 + (dir c d k).2 * (dir c d l).2 = ![![0, 0, c, -d], ![0, 0, d, c], 0, 0] k l := by
  intro k l hk hl
  fin_cases k <;> fin_cases l <;> first | (exfalso; revert hk hl; decide) | simp [dir]

/-- **The contact equations**: `g + (vertical product) = 0`. -/
theorem vertical {g z w : ℝ} (hg : 0 < g) (a b : Fin 2) :
    (g + (if a = 0 then Real.exp z else -Real.exp (-z)) * (if b = 0 then Real.exp w else -Real.exp (-w)) = 0 ↔ a = 0 ∧ b = 1 ∧ z = w - -Real.log g ∨ a = 1 ∧ b = 0 ∧ z = w + -Real.log g) ∧
    (-g + (if a = 0 then Real.exp z else -Real.exp (-z)) * (if b = 0 then Real.exp w else -Real.exp (-w)) = 0 ↔ a = 0 ∧ b = 0 ∧ z = -w - -Real.log g ∨ a = 1 ∧ b = 1 ∧ z = -w + -Real.log g) := by
  have ex : ∀ t, Real.exp t = g ↔ t = Real.log g := fun t => ⟨fun h => by rw [← h, Real.log_exp], fun h => by rw [h, Real.exp_log hg]⟩
  have p := Real.exp_pos (z + w); have q := Real.exp_pos (-z + -w)
  rcases fin2 a with rfl | rfl <;> rcases fin2 b with rfl | rfl <;>
    simp only [if_true, one_ne_zero, if_false, zero_ne_one, true_and, false_and, or_false, false_or, neg_mul, mul_neg, neg_neg, ← Real.exp_add, iff_false]
  · exact ⟨by linarith, by rw [← sub_eq_neg_add, sub_eq_zero, ex]; constructor <;> intro h <;> linarith⟩
  · refine ⟨?_, by have := Real.exp_pos (z + -w); linarith⟩
    rw [← sub_eq_add_neg, sub_eq_zero, eq_comm, ex]; constructor <;> intro h <;> linarith
  · refine ⟨?_, by have := Real.exp_pos (-z + w); linarith⟩
    rw [← sub_eq_add_neg, sub_eq_zero, eq_comm, ex]; constructor <;> intro h <;> linarith
  · exact ⟨by linarith, by rw [← sub_eq_neg_add, sub_eq_zero, ex]; constructor <;> intro h <;> linarith⟩

/-- The sign of a block: -1 for `X D` only. -/
def eps (k l : Fin 4) : ℝ := if k = 0 ∧ l = 3 then -1 else 1
/-- The number of a block. -/
def cof (c d : ℝ) (k l : Fin 4) : ℝ := if k = 0 then (if l = 2 then c else d) else (if l = 2 then d else c)

variable {U : E ≃ₗᵢ[ℝ] E} {c d : ℝ} {z : Fin 10 → ℝ} {s : Fin 10 → Fin 2}

theorem Frame.lt (F : Frame x e U c d z s) : c < 1 ∧ d < 1 := ⟨by nlinarith [F.one, F.cpos, F.dpos, pow_pos F.dpos 2], by nlinarith [F.one, F.cpos, F.dpos, pow_pos F.cpos 2]⟩

/-- The step of a block is positive. -/
theorem Frame.step_pos (F : Frame x e U c d z s) (k l : Fin 4) : 0 < cof c d k l ∧ 0 < -Real.log (cof c d k l) := by
  have := F.lt
  have : 0 < cof c d k l ∧ cof c d k l < 1 := by unfold cof; split_ifs <;> [exact ⟨F.cpos, this.1⟩; exact ⟨F.dpos, this.2⟩; exact ⟨F.dpos, this.2⟩; exact ⟨F.cpos, this.1⟩]
  exact ⟨this.1, neg_pos.2 (Real.log_neg this.1 this.2)⟩

/-- The leaf that can be at a right angle to the leaf `a`. -/
def partner (k l : Fin 4) (a : Fin 2) : Fin 2 := if k = 0 ∧ l = 3 then a else 1 - a

/-- The right angles between leaves in coordinates. -/
theorem Frame.leaf_iff (F : Frame x e U c d z s) {i j : Fin 10} (hi : star i < 2) (hj : 2 ≤ star j) (a b : Fin 2) : ⟪x (leaf e i (a + s i)), x (leaf e j (b + s j))⟫_ℝ = 0 ↔
    b = partner (star i) (star j) a ∧ (a = 0 ∧ z i = eps (star i) (star j) * z j - -Real.log (cof c d (star i) (star j)) ∨
      a = 1 ∧ z i = eps (star i) (star j) * z j + -Real.log (cof c d (star i) (star j))) := by
  obtain ⟨r, r0, h1⟩ := F.leaves i a; obtain ⟨r', r0', h2⟩ := F.leaves j b
  have g0 := (F.step_pos (star i) (star j)).1
  have v := vertical (z := z i) (w := z j) g0 a b
  have pr := products (c := c) (d := d) _ _ hi hj
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right, mul_eq_zero, or_iff_right r0, mul_eq_zero, or_iff_right r0', U.inner_map_map, inner3]
  simp only [pos, Sum.elim_inr]
  have e3 : ∀ p q r p' q' r' : ℝ, (!₂[p, q, r] : E) 0 * (!₂[p', q', r'] : E) 0 + (!₂[p, q, r] : E) 1 * (!₂[p', q', r'] : E) 1 + (!₂[p, q, r] : E) 2 * (!₂[p', q', r'] : E) 2 = p * p' + q * q' + r * r' := fun _ _ _ _ _ _ => by simp
  rw [e3, pr]
  revert v hi hj
  generalize star i = k; generalize star j = l
  intro hi hj v
  have kl : (k = 0 ∨ k = 1) ∧ (l = 2 ∨ l = 3) := by clear v; revert k l; decide
  have p1 : (1 : Fin 2) - 0 = 1 := rfl
  have p2 : (1 : Fin 2) - 1 = 0 := rfl
  obtain ⟨rfl | rfl, rfl | rfl⟩ := kl
  · refine (v.1.trans ?_); rcases fin2 a with rfl | rfl <;> simp [partner, eps, cof, p1, p2]
  · refine (v.2.trans ?_); rcases fin2 a with rfl | rfl <;> simp [partner, eps, cof]
  · refine (v.1.trans ?_); rcases fin2 a with rfl | rfl <;> simp [partner, eps, cof, p1, p2]
  · refine (v.1.trans ?_); rcases fin2 a with rfl | rfl <;> simp [partner, eps, cof, p1, p2]

/-- **Contact of two wings.** -/
theorem Frame.touch_iff (F : Frame x e U c d z s) {i j : Fin 10} (hi : star i < 2) (hj : 2 ≤ star j) : Touch x e i j ↔ |z i - eps (star i) (star j) * z j| = -Real.log (cof c d (star i) (star j)) := by
  rw [abs_iff (F.step_pos _ _).2]
  have sh : Touch x e i j ↔ ∃ a b, ⟪x (leaf e i (a + s i)), x (leaf e j (b + s j))⟫_ℝ = 0 := by
    constructor
    · rintro ⟨a, b, h⟩; exact ⟨a - s i, b - s j, by rwa [sub_add_cancel, sub_add_cancel]⟩
    · rintro ⟨a, b, h⟩; exact ⟨_, _, h⟩
  rw [sh]
  constructor
  · rintro ⟨a, b, h⟩
    exact ((F.leaf_iff hi hj a b).1 h).2.imp And.right And.right
  · rintro (h | h)
    exacts [⟨0, _, (F.leaf_iff hi hj 0 _).2 ⟨rfl, .inl ⟨rfl, h⟩⟩⟩, ⟨1, _, (F.leaf_iff hi hj 1 _).2 ⟨rfl, .inr ⟨rfl, h⟩⟩⟩]

/-- **At most one right angle between the leaves of two wings.** -/
theorem Frame.leaf_once (F : Frame x e U c d z s) {i j : Fin 10} (hi : star i < 2) (hj : 2 ≤ star j) {a b a' b' : Fin 2} (h : ⟪x (leaf e i a), x (leaf e j b)⟫_ℝ = 0) (h' : ⟪x (leaf e i a'), x (leaf e j b')⟫_ℝ = 0) :
    a = a' ∧ b = b' := by
  have p := (F.step_pos (star i) (star j)).2
  rw [← sub_add_cancel a (s i), ← sub_add_cancel b (s j), F.leaf_iff hi hj] at h
  rw [← sub_add_cancel a' (s i), ← sub_add_cancel b' (s j), F.leaf_iff hi hj] at h'
  suffices a - s i = a' - s i by exact ⟨sub_left_injective this, sub_left_injective (h.1.trans ((congrArg _ this).trans h'.1.symm))⟩
  rcases h.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h'.2 with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact h1.trans k1.symm
  · exfalso; linarith
  · exfalso; linarith
  · exact h1.trans k1.symm

/-- **`K` counts the right angles between leaves across the sides.** -/
theorem K_leaf (h : Crossed x e) : (leafPairs x e).card = K x e := by
  classical
  obtain ⟨U, c, d, z, s, F⟩ := exists_frame h
  unfold K leafPairs
  refine card_bij (fun p _ => (p.1.1, p.2.1)) (fun p hp => ?_) (fun p hp q hq t => ?_) fun p hp => ?_
  · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨mem_univ _, h1, _, _, h2⟩
  · obtain ⟨⟨i, a⟩, j, b⟩ := p; obtain ⟨⟨i', a'⟩, j', b'⟩ := q
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hp; obtain ⟨-, -, k2⟩ := mem_filter.1 hq
    injection t with t1 t2
    dsimp only at t1 t2 h1 h2 k2
    subst t1; subst t2
    obtain ⟨rfl, rfl⟩ := F.leaf_once h1.1 h1.2 h2 k2; rfl
  · obtain ⟨-, h1, a, b, h2⟩ := mem_filter.1 hp
    exact ⟨((p.1, a), (p.2, b)), mem_filter.2 ⟨mem_univ _, h1, h2⟩, rfl⟩

/-- The wings at a centre. -/
def at_ (k : Fin 4) : Finset (Fin 10) := univ.filter fun i => star i = k
theorem mem_at {k : Fin 4} {i : Fin 10} : i ∈ at_ k ↔ star i = k := by simp [at_]
theorem at_card : ∀ k, (at_ k).card = ![3, 3, 2, 2] k := by decide

/-- **Different wings at a centre have different logarithms.** -/
theorem Frame.log_inj (h : Crossed x e) (F : Frame x e U c d z s) {i j : Fin 10} (ij : star i = star j) (zz : z i = z j) : i = j := by
  obtain ⟨r, r0, h1⟩ := F.leaves i 0; obtain ⟨r', r0', h2⟩ := F.leaves j 0
  have pq : pos c d z (.inr (i, 0)) = pos c d z (.inr (j, 0)) := by simp only [pos, Sum.elim_inr, ij, zz]
  by_contra ne
  refine h.bases.rays.2 (leaf e i (0 + s i)) (leaf e j (0 + s j)) (fun t => ne (h.leaf_inj t).1) (r' / r) ?_
  rw [h1, h2, pq, smul_smul, div_mul_cancel₀ _ r0]

/-- The contacts of a block, for any wings. -/
theorem Frame.block (h : Crossed x e) (F : Frame x e U c d z s) {k l : Fin 4} (hk : k < 2) (hl : 2 ≤ l) {A B : Finset (Fin 10)} (hA : A ⊆ at_ k) (hB : B ⊆ at_ l) [DecidablePred fun p : Fin 10 × Fin 10 => Touch x e p.1 p.2] :
    ((A ×ˢ B).filter fun p => Touch x e p.1 p.2).card = cnt (A.image z) (B.image fun j => eps k l * z j) (-Real.log (cof c d k l)) := by
  classical
  have e0 : eps k l ≠ 0 := by unfold eps; split_ifs <;> norm_num
  rw [← cnt_image (fun i hi j hj t => F.log_inj h ((mem_at.1 (hA hi)).trans (mem_at.1 (hA hj)).symm) t)
    (fun i hi j hj t => F.log_inj h ((mem_at.1 (hB hi)).trans (mem_at.1 (hB hj)).symm) (mul_left_cancel₀ e0 t))]
  congr 1
  refine filter_congr fun p hp => ?_
  have h1 := mem_at.1 (hA (mem_product.1 hp).1); have h2 := mem_at.1 (hB (mem_product.1 hp).2)
  rw [F.touch_iff (by rw [h1]; exact hk) (by rw [h2]; exact hl), h1, h2]

/-- **`K` is the sum over the four blocks.** -/
theorem Frame.K_blocks (h : Crossed x e) (F : Frame x e U c d z s) : K x e = cnt ((at_ 0).image z) ((at_ 2).image z) (-Real.log c) + cnt ((at_ 0).image z) ((at_ 3).image fun j => -z j) (-Real.log d)
    + cnt ((at_ 1).image z) ((at_ 2).image z) (-Real.log d) + cnt ((at_ 1).image z) ((at_ 3).image z) (-Real.log c) := by
  classical
  have b1 := F.block h (k := 0) (l := 2) (by decide) (by decide) (A := at_ 0) (B := at_ 2) Subset.rfl Subset.rfl
  have b2 := F.block h (k := 0) (l := 3) (by decide) (by decide) (A := at_ 0) (B := at_ 3) Subset.rfl Subset.rfl
  have b3 := F.block h (k := 1) (l := 2) (by decide) (by decide) (A := at_ 1) (B := at_ 2) Subset.rfl Subset.rfl
  have b4 := F.block h (k := 1) (l := 3) (by decide) (by decide) (A := at_ 1) (B := at_ 3) Subset.rfl Subset.rfl
  simp only [eps, cof, if_true, one_ne_zero, if_false, show (2 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 2 by decide, and_false, and_true, false_and, one_mul, neg_mul] at b1 b2 b3 b4
  rw [← b1, ← b2, ← b3, ← b4]
  have key : (univ.filter fun p : Fin 10 × Fin 10 => (star p.1 < 2 ∧ 2 ≤ star p.2) ∧ Touch x e p.1 p.2) =
      ((({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4))).biUnion fun q => (at_ q.1 ×ˢ at_ q.2).filter fun p => Touch x e p.1 p.2) := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_product, mem_at]
    have : ∀ k l : Fin 4, k < 2 ∧ 2 ≤ l ↔ (k, l) ∈ ({(0, 2), (0, 3), (1, 2), (1, 3)} : Finset (Fin 4 × Fin 4)) := by decide
    rw [this]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, h1, ⟨rfl, rfl⟩, h2⟩
    · rintro ⟨⟨k, l⟩, h1, ⟨h2, h3⟩, h4⟩; dsimp only at h2 h3; subst h2 h3; exact ⟨h1, h4⟩
  unfold K
  rw [show (univ.filter fun p : Fin 10 × Fin 10 => (star p.1 < 2 ∧ 2 ≤ star p.2) ∧ Touch x e p.1 p.2).card = _ from congrArg card key, card_biUnion ?_]
  · rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  · intro q _ q' _ ne
    refine disjoint_left.2 fun p h1 h2 => ne ?_
    simp only [mem_filter, mem_product, mem_at] at h1 h2
    exact Prod.ext (h1.1.1.symm.trans h2.1.1) (h1.1.2.symm.trans h2.1.2)

end CrossedStars
