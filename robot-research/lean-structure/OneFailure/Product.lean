import OneFailure.Pairs

/-! # A single blocker is the exact middle of two other selected rays (section 2) -/

open scoped InnerProductSpace
open TriangleRules CosineField

namespace OneFailure

variable {V : Type} {S : Set V} {F : Fin 3 → V} {x : V → E}

theorem cosSq_comm (p q : E) : cosSq p q = cosSq q p := by unfold cosSq; rw [real_inner_comm, mul_comm]

theorem cosSq_pos {p q : E} (h : ⟪p, q⟫_ℝ ≠ 0) : 0 < cosSq p q := by
  have hp : p ≠ 0 := by rintro rfl; simp at h
  have hq : q ≠ 0 := by rintro rfl; simp at h
  have := norm_pos_iff.2 hp; have := norm_pos_iff.2 hq
  unfold cosSq; positivity

theorem cosSq_le_one (p q : E) : cosSq p q ≤ 1 := by
  unfold cosSq
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p q) 2

theorem cosSq_lt_one (hx : IsKS x) {v w : V} (h : v ≠ w) : cosSq (x v) (x w) < 1 :=
  lt_of_le_of_ne (cosSq_le_one _ _) fun e => by
    obtain ⟨r, hr⟩ := (cosSq_eq_one (hx.ne_zero v) (hx.ne_zero w)).1 e
    exact hx.not_parallel v w h r hr

/-- `s` is **the middle** of `a` and `b`: three different rays of `S`, no two at a right angle, with (1) of the text for the vectors themselves and for the
squared cosines.  So `-log |a·b|` (for unit vectors) is exactly the sum of the two other lengths, all of them positive and finite. -/
structure Middle (x : V → E) (S : Set V) (s a b : V) : Prop where
  mem : s ∈ S ∧ a ∈ S ∧ b ∈ S
  ne : a ≠ s ∧ b ≠ s ∧ a ≠ b
  product : ⟪x a, x b⟫_ℝ * ⟪x s, x s⟫_ℝ = ⟪x a, x s⟫_ℝ * ⟪x s, x b⟫_ℝ
  cosines : cosSq (x a) (x b) = cosSq (x a) (x s) * cosSq (x s) (x b)
  left : 0 < cosSq (x a) (x s) ∧ cosSq (x a) (x s) < 1
  right : 0 < cosSq (x s) (x b) ∧ cosSq (x s) (x b) < 1

/-- The middle is opposite to the largest angle: the squared cosine of the outer pair is less than the two others. -/
theorem Middle.lt {s a b : V} (h : Middle x S s a b) : cosSq (x a) (x b) < cosSq (x a) (x s) ∧ cosSq (x a) (x b) < cosSq (x s) (x b) := by
  rw [h.cosines]
  exact ⟨mul_lt_of_lt_one_right h.left.1 h.right.2, mul_lt_of_lt_one_left h.right.1 h.left.2⟩

/-- **Of three given rays only one can be the middle.** -/
theorem Middle.unique {s a b : V} (h : Middle x S s a b) : ¬Middle x S a s b ∧ ¬Middle x S a b s ∧ ¬Middle x S b s a ∧ ¬Middle x S b a s := by
  have h1 := h.lt
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> have h2 := k.lt
  · linarith [h1.2, h2.2]
  · linarith [h1.2, h2.1, cosSq_comm (x b) (x s), cosSq_comm (x b) (x a)]
  · linarith [h1.1, h2.2, cosSq_comm (x b) (x a), cosSq_comm (x s) (x a)]
  · linarith [h1.1, h2.1]

section
variable (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F)
include hx h

/-- Different members of `S` are not at a right angle. -/
theorem inner_ne {v w : V} (hv : v ∈ S) (hw : w ∈ S) : ⟪x v, x w⟫_ℝ ≠ 0 := fun o => by
  by_cases e : v = w
  · subst e; exact hx.ne_zero v (inner_self_eq_zero.1 o)
  · exact h.indep v hv w hw ⟨e, o⟩

/-- **A single blocker is a middle (section 2)**: if `s` is the only blocker of an axis, then `a·b = (a·s)(s·b)` for some `a`, `b` in `S` (unit vectors).
They do not block the axis. -/
theorem exact_product {i : Fin 3} {s : V} (hs : ∀ a, a ∈ blockers (orthGraph x) S (F i) ↔ a = s) :
    ∃ a b, Middle x S s a b ∧ ¬(orthGraph x).Adj (F i) a ∧ ¬(orthGraph x).Adj (F i) b := by
  have sq := square_of_ks hx
  obtain ⟨y, z, hb, -, ⟨a, ha, na, ya⟩, b, hb', nb, zb⟩ := both_blocked sq h (noColouring_of_ks hx) hs
  have hsS := (hs s).2 rfl
  have as : a ≠ s := fun e => na (e ▸ hsS.2)
  have bs : b ≠ s := fun e => nb (e ▸ hsS.2)
  have ab : a ≠ b := by
    rintro rfl
    exact sq a y s z as hb.2.2.ne ya.symm hb.1.symm hb.2.1 zb
  have n := hx.ne_zero
  have ss := (real_inner_self_pos.2 (n s)).ne'
  have e := parseval (n s) (n y) (n z) hb.1.2 hb.2.1.2 hb.2.2.2 (x a) (x b)
  rw [show ⟪x a, x y⟫_ℝ = 0 from ya.symm.2, zb.2, zero_mul, mul_zero, zero_div, zero_div, add_zero, add_zero] at e
  have p : ⟪x a, x b⟫_ℝ * ⟪x s, x s⟫_ℝ = ⟪x a, x s⟫_ℝ * ⟪x s, x b⟫_ℝ := by rw [e]; field_simp
  refine ⟨a, b, ⟨⟨hsS.1, ha, hb'⟩, ⟨as, bs, ab⟩, p, ?_, ⟨cosSq_pos (inner_ne hx h ha hsS.1), cosSq_lt_one hx as⟩,
    cosSq_pos (inner_ne hx h hsS.1 hb'), cosSq_lt_one hx bs.symm⟩, na, nb⟩
  have na' := norm_ne_zero_iff.2 (n a); have nb' := norm_ne_zero_iff.2 (n b); have ns := norm_ne_zero_iff.2 (n s)
  rw [real_inner_self_eq_norm_sq] at p
  unfold cosSq
  rw [div_mul_div_comm, ← mul_pow ⟪x a, x s⟫_ℝ, ← p]
  field_simp

omit hx h in
theorem two_triples : ∀ i j : Fin 3, i ≠ j → ∀ k1 k2 k3 k4 : Fin 3, (¬k1 = i ∧ ¬k2 = i ∧ ¬k1 = k2) → (¬k3 = j ∧ ¬k4 = j ∧ ¬k3 = k4) →
    (k1 = j ∨ k2 = j) ∧ (k3 = i ∨ k4 = i) ∧ ∀ l, l ≠ i → l ≠ j → (k1 = l ∨ k2 = l) ∧ (k3 = l ∨ k4 = l) := by decide

omit hx h in
/-- **Three single blockers**: at most one of the three products uses only the three blockers. -/
theorem two_inside {u : Fin 3 → V} (inj : Function.Injective u) {i j : Fin 3} (hij : i ≠ j) {a b a' b' : V} (h1 : Middle x S (u i) a b)
    (h2 : Middle x S (u j) a' b') : ¬((∃ k, a = u k) ∧ (∃ k, b = u k) ∧ (∃ k, a' = u k) ∧ ∃ k, b' = u k) := by
  rintro ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, k4, rfl⟩
  have e1 := h1.lt; have e2 := h2.lt
  have n1 := h1.ne; have n2 := h2.ne
  simp only [ne_eq, inj.eq_iff] at n1 n2
  have c := fun i j => cosSq_comm (x (u i)) (x (u j))
  have q := two_triples i j hij k1 k2 k3 k4 n1 n2
  obtain ⟨l, li, lj, -⟩ := third_index i j hij
  obtain ⟨q1, q2, q3'⟩ := q
  obtain ⟨q3, q4⟩ := q3' l li lj
  clear q3'
  have f1 : cosSq (x (u j)) (x (u l)) < cosSq (x (u i)) (x (u l)) := by
    rcases q1 with rfl | rfl <;> rcases q3 with r | r
    · exact absurd r lj.symm
    · subst r; exact e1.2
    · subst r; rw [c k2 k1, c i k1]; exact e1.1
    · exact absurd r lj.symm
  have f2 : cosSq (x (u i)) (x (u l)) < cosSq (x (u j)) (x (u l)) := by
    rcases q2 with rfl | rfl <;> rcases q4 with r | r
    · exact absurd r li.symm
    · subst r; exact e2.2
    · subst r; rw [c k4 k3, c j k3]; exact e2.1
    · exact absurd r li.symm
  exact lt_asymm f1 f2

/-- **`S` has at least four members.** -/
theorem four_selected [Finite V] : 4 ≤ S.ncard := by
  have sq := square_of_ks hx
  choose u hu using blockers_nonempty sq h (noColouring_of_ks hx)
  have inj : Function.Injective u := fun i j e => by
    by_contra hij
    exact blocker_one sq h (hu i).1 hij (hu i).2 (e ▸ (hu j).2)
  have c3 : (Set.range u).ncard = 3 := by rw [← Set.image_univ, Set.ncard_image_of_injective _ inj]; simp
  by_contra hlt
  have e : Set.range u = S := Set.eq_of_subset_of_ncard_le (by rintro _ ⟨i, rfl⟩; exact (hu i).1) (by omega) (Set.toFinite _)
  have one : ∀ i a, a ∈ blockers (orthGraph x) S (F i) ↔ a = u i := fun i a => by
    refine ⟨fun ha => ?_, fun e => e ▸ hu i⟩
    obtain ⟨j, rfl⟩ : a ∈ Set.range u := e ▸ ha.1
    by_contra hn
    exact blocker_one sq h ha.1 (fun e => hn (by rw [e])) ha.2 (hu j).2
  obtain ⟨a, b, m, -⟩ := exact_product hx h (one 0)
  obtain ⟨a', b', m', -⟩ := exact_product hx h (one 1)
  have r : ∀ {a}, a ∈ S → ∃ k, a = u k := fun ha => by rw [← e] at ha; obtain ⟨k, hk⟩ := ha; exact ⟨k, hk.symm⟩
  exact two_inside inj (by decide) m m' ⟨r m.mem.2.1, r m.mem.2.2, r m'.mem.2.1, r m'.mem.2.2⟩

end

end OneFailure
