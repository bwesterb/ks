import ExceptionalProducts.Statement
import Smallest.System
/-! Splits; vectors from coordinates; images of a system; a smallest system is stiff. -/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-! ### Coordinates -/

/-- The vector with given coordinates. -/
noncomputable def vec (f : Fin 3 → ℝ) : E := b.repr.symm (WithLp.toLp 2 f)

@[simp] theorem co_vec (f : Fin 3 → ℝ) : co b (vec b f) = f := by
  ext i; show ⟪b i, vec b f⟫_ℝ = _
  rw [← b.repr_apply_apply, vec, LinearIsometryEquiv.apply_symm_apply]

theorem co_eq {p q : E} (h : co b p = co b q) : p = q := co_inj b fun i => congrFun h i

theorem co_smul (r : ℝ) (p : E) (i : Fin 3) : co b (r • p) i = r * co b p i := inner_smul_right _ _ _

theorem co_ne {p : E} (h : p ≠ 0) : co b p ≠ 0 := fun e => h (co_inj b fun i => by simpa [co] using congrFun e i)

theorem ne_of_co {p : E} (h : co b p ≠ 0) : p ≠ 0 := by
  rintro rfl; exact h (by ext i; simp [co])

theorem orth_iff (p q : E) : ⟪p, q⟫_ℝ = 0 ↔ dot (co b p) (co b q) = 0 := by rw [co_dot]

theorem orth_D {i j k : Fin 3} (d : D i j k) {p q : E} (h : ⟪p, q⟫_ℝ = 0) :
    co b p i * co b q i + co b p j * co b q j + co b p k * co b q k = 0 := by
  rw [← d.dot]; exact (orth_iff b p q).1 h

theorem absProd_co (p q : E) (i : Fin 3) : absProd b p q i = |co b p i * co b q i| := rfl

/-! ### Splits -/

/-- Three numbers with sum zero, in absolute value `A`, `B`, `C`: for some order `A + B = C`, `A ≤ B`. -/
theorem order3 (P : Fin 3 → ℝ) (h : P 0 + P 1 + P 2 = 0) : ∃ i j k, D i j k ∧ |P i| ≤ |P j| ∧ |P i| + |P j| = |P k| := by
  have main : ∀ i j k : Fin 3, D i j k → P i + P j + P k = 0 → 0 ≤ P i → 0 ≤ P j → P k ≤ 0 →
      ∃ i j k, D i j k ∧ |P i| ≤ |P j| ∧ |P i| + |P j| = |P k| := by
    intro i j k d e a b c
    rcases le_total (P i) (P j) with l | l
    · exact ⟨i, j, k, d, by rwa [abs_of_nonneg a, abs_of_nonneg b], by rw [abs_of_nonneg a, abs_of_nonneg b, abs_of_nonpos c]; linarith⟩
    · exact ⟨j, i, k, ⟨d.1.symm, d.2.2, d.2.1⟩, by rwa [abs_of_nonneg a, abs_of_nonneg b], by
        rw [abs_of_nonneg a, abs_of_nonneg b, abs_of_nonpos c]; linarith⟩
  have main' : ∀ i j k : Fin 3, D i j k → P i + P j + P k = 0 → P i ≤ 0 → P j ≤ 0 → 0 ≤ P k →
      ∃ i j k, D i j k ∧ |P i| ≤ |P j| ∧ |P i| + |P j| = |P k| := by
    intro i j k d e a b c
    rcases le_total (P j) (P i) with l | l
    · exact ⟨i, j, k, d, by rw [abs_of_nonpos a, abs_of_nonpos b]; linarith, by rw [abs_of_nonpos a, abs_of_nonpos b, abs_of_nonneg c]; linarith⟩
    · exact ⟨j, i, k, ⟨d.1.symm, d.2.2, d.2.1⟩, by rw [abs_of_nonpos a, abs_of_nonpos b]; linarith, by
        rw [abs_of_nonpos a, abs_of_nonpos b, abs_of_nonneg c]; linarith⟩
  have d0 : D 0 1 2 := by unfold D; decide
  have d1 : D 1 2 0 := by unfold D; decide
  have d2 : D 0 2 1 := by unfold D; decide
  rcases le_total 0 (P 0) with a | a <;> rcases le_total 0 (P 1) with b | b <;> rcases le_total 0 (P 2) with c | c
  · exact main 0 1 2 d0 h a b (by linarith)
  · exact main 0 1 2 d0 h a b c
  · exact main 0 2 1 d2 (by linarith) a c b
  · exact main' 1 2 0 d1 (by linarith) b c a
  · exact main 1 2 0 d1 (by linarith) b c a
  · exact main' 0 2 1 d2 (by linarith) a c b
  · exact main' 0 1 2 d0 h a b c
  · exact main' 0 1 2 d0 h a b (by linarith)

theorem split_eq {i j k : Fin 3} (d : D i j k) {p q : E} (h1 : absProd b p q i ≤ absProd b p q j)
    (h2 : absProd b p q j ≤ absProd b p q k) : split b p q = absProd b p q i / absProd b p q k := by
  have h3 := h1.trans h2
  unfold split; revert d; unfold D
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false, false_and, and_false, IsEmpty.forall_iff] at * <;>
    intro _ <;> simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h1, h2, h3]

/-- **The three products** of two orthogonal interior rays: `a M`, `(1-a) M`, `M`, with `a` the split, `0 < a ≤ 1/2`. -/
theorem split_spec {p q : E} (hp : Interior b p) (hq : Interior b q) (h : ⟪p, q⟫_ℝ = 0) :
    0 < split b p q ∧ split b p q ≤ 1 / 2 ∧ ∃ i j k, D i j k ∧ absProd b p q i = split b p q * absProd b p q k ∧
      absProd b p q j = (1 - split b p q) * absProd b p q k ∧ 0 < absProd b p q k := by
  have pos : ∀ i, 0 < absProd b p q i := fun i => abs_pos.2 (mul_ne_zero (hp i) (hq i))
  obtain ⟨i, j, k, d, l, e⟩ := order3 (fun i => co b p i * co b q i) ((orth_iff b p q).1 h)
  have l : absProd b p q i ≤ absProd b p q j := l
  have e : absProd b p q i + absProd b p q j = absProd b p q k := e
  have hi := pos i; have hj := pos j; have hk := pos k
  have s := split_eq b d l (by linarith)
  have s1 : absProd b p q i = split b p q * absProd b p q k := by rw [s]; field_simp
  refine ⟨by rw [s]; positivity, ?_, i, j, k, d, s1, by linarith, hk⟩
  rw [s, div_le_iff₀ hk]; linarith

/-- Any three positions with `|P i| + |P j| = |P k|`: the two ratios are the split and one minus the split. -/
theorem split_any {p q : E} (hp : Interior b p) (hq : Interior b q) {i j k : Fin 3} (d : D i j k)
    (e : absProd b p q i + absProd b p q j = absProd b p q k) :
    (absProd b p q i ≤ absProd b p q j ∧ absProd b p q i = split b p q * absProd b p q k ∧
        absProd b p q j = (1 - split b p q) * absProd b p q k) ∨
      (absProd b p q j ≤ absProd b p q i ∧ absProd b p q j = split b p q * absProd b p q k ∧
        absProd b p q i = (1 - split b p q) * absProd b p q k) := by
  have pos : ∀ i, 0 < absProd b p q i := fun i => abs_pos.2 (mul_ne_zero (hp i) (hq i))
  have hi := pos i; have hj := pos j; have hk := pos k
  rcases le_total (absProd b p q i) (absProd b p q j) with l | l
  · have s := split_eq b d l (by linarith)
    have s1 : absProd b p q i = split b p q * absProd b p q k := by rw [s]; field_simp
    exact .inl ⟨l, s1, by linarith⟩
  · have s := split_eq b (i := j) (j := i) (k := k) ⟨d.1.symm, d.2.2, d.2.1⟩ l (by linarith)
    have s1 : absProd b p q j = split b p q * absProd b p q k := by rw [s]; field_simp
    exact .inr ⟨l, s1, by linarith⟩

theorem split_comm (p q : E) : split b p q = split b q p := by
  have : ∀ i, absProd b p q i = absProd b q p i := fun i => by unfold absProd; rw [mul_comm]
  unfold split; simp only [this]

theorem exc_range {a : ℝ} (h : a ∈ Exc b x) : 0 < a ∧ a < 1 / 2 := by
  obtain ⟨ne, v, w, hv, hw, h0, rfl⟩ := h
  obtain ⟨h1, h2, -⟩ := split_spec b hv hw h0
  exact ⟨h1, lt_of_le_of_ne h2 ne⟩

theorem exc_finite [Finite V] : (Exc b x).Finite := by
  refine (Set.finite_range fun p : V × V => split b (x p.1) (x p.2)).subset ?_
  rintro a ⟨-, v, w, -, -, -, rfl⟩; exact ⟨(v, w), rfl⟩

/-- No exceptional value: condition (1) of 050. -/
theorem twoEqual_iff : TwoEqual b x ↔ Exc b x = ∅ := by
  constructor
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    rintro a ⟨ne, v, w, hv, hw, h0, rfl⟩
    obtain ⟨p1, p2, i, j, k, d, e1, e2, e3⟩ := split_spec b hv hw h0
    apply ne
    have q : absProd b (x v) (x w) i = absProd b (x v) (x w) j ∨ absProd b (x v) (x w) i = absProd b (x v) (x w) k ∨
        absProd b (x v) (x w) j = absProd b (x v) (x w) k := by
      have := h v w hv hw h0
      revert d this; unfold D; clear e1 e2 e3
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp <;> intro h <;> rcases h with h | h | h <;> simp [h]
    rw [e1, e2] at q
    rcases q with q | q | q
    · have := mul_right_cancel₀ e3.ne' q; linarith
    · have : split b (x v) (x w) = 1 := mul_right_cancel₀ e3.ne' (by linarith)
      linarith
    · have : 1 - split b (x v) (x w) = 1 := mul_right_cancel₀ e3.ne' (by linarith)
      linarith
  · intro h v w hv hw h0
    have hs : split b (x v) (x w) = 1 / 2 := by
      by_contra ne
      have : split b (x v) (x w) ∈ Exc b x := ⟨ne, v, w, hv, hw, h0, rfl⟩
      rw [h] at this; exact this
    obtain ⟨-, -, i, j, k, d, e1, e2, -⟩ := split_spec b hv hw h0
    rw [hs] at e1 e2
    have : absProd b (x v) (x w) i = absProd b (x v) (x w) j := by rw [e1, e2]; ring
    revert d this; unfold D; clear e1 e2
    fin_cases i <;> fin_cases j <;> simp <;> intros <;> simp [*]

/-! ### Images -/

/-- **Images.**  A map to nonzero vectors that keeps the right angles of an uncolourable system gives a Kochen-Specker system,
after coinciding rays are identified: the system `y ∘ f` for an injective `f`; every `y v` is on the line of one of its rays. -/
theorem image_ks [Fintype V] (hx : IsKS x) {y : V → E} (h0 : ∀ v, y v ≠ 0)
    (ho : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0) :
    ∃ (W : Type) (_ : Fintype W) (f : W → V), Function.Injective f ∧ IsKS (y ∘ f) ∧ ∀ v, ∃ w, ∃ r : ℝ, r ≠ 0 ∧ y v = r • y (f w) := by
  classical
  let s : Setoid V := ⟨fun v w => ∃ r : ℝ, r ≠ 0 ∧ y v = r • y w, ⟨fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩,
    fun ⟨r, h, e⟩ => ⟨r⁻¹, inv_ne_zero h, by rw [e, smul_smul, inv_mul_cancel₀ h, one_smul]⟩,
    fun ⟨r, h, e⟩ ⟨t, h', e'⟩ => ⟨r * t, mul_ne_zero h h', by rw [e, e', smul_smul]⟩⟩⟩
  have out : ∀ v, ∃ r : ℝ, r ≠ 0 ∧ y v = r • y (Quotient.mk s v).out := fun v => Setoid.symm (Quotient.mk_out (s := s) v)
  refine ⟨Quotient s, inferInstance, Quotient.out, Quotient.out_injective, ⟨fun v => h0 _, ?_, ?_⟩, fun v => ⟨_, out v⟩⟩
  · intro v w ne r e
    have e : y w.out = r • y v.out := e
    have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact h0 _ e
    exact ne (Quotient.out_equiv_out.1 (Setoid.symm (⟨r, r0, e⟩ : s w.out v.out)))
  · intro c hc
    have key : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪y (Quotient.mk s v).out, y (Quotient.mk s w).out⟫_ℝ = 0 ∧ Quotient.mk s v ≠ Quotient.mk s w := by
      intro v w h
      have k : ⟪y (Quotient.mk s v).out, y (Quotient.mk s w).out⟫_ℝ = 0 := by
        obtain ⟨r, hr, e⟩ := out v; obtain ⟨t, ht, e'⟩ := out w
        have := ho v w h
        rw [e, e', real_inner_smul_left, real_inner_smul_right] at this
        simpa [hr, ht] using this
      refine ⟨k, fun e => ?_⟩
      rw [e, real_inner_self_eq_norm_sq] at k
      exact h0 _ (by simpa using k)
    obtain ⟨u, v, w, -, -, -, p1, p2, p3, n1, n2, n3⟩ := hx.uncolourable {v | Quotient.mk s v ∈ c} fun v hv w hw _ h =>
      hc _ hv _ hw (key v w h).2 (key v w h).1
    exact ⟨_, _, _, (key _ _ p1).2, (key _ _ p2).2, (key _ _ p3).2, (key _ _ p1).1, (key _ _ p2).1, (key _ _ p3).1, n1, n2, n3⟩

theorem ne_of_orth (h0 : ∀ v, x v ≠ 0) {v w : V} (h : ⟪x v, x w⟫_ℝ = 0) : v ≠ w := by
  rintro rfl; rw [real_inner_self_eq_norm_sq] at h; exact h0 v (by simpa using h)

/-- A vertex-critical system: three neighbours. -/
theorem third_of_critical [Fintype V] (h : Critical (orthGraph x)) (v a b : V) : ∃ u, ⟪x v, x u⟫_ℝ = 0 ∧ u ≠ a ∧ u ≠ b := by
  by_contra no
  push Not at no
  obtain ⟨p, q, vp, vq, pq⟩ := h.in_triangle v
  obtain ⟨y, vy, yp, yq⟩ := h.third vp vq pq
  have k1 := no p vp.2; have k2 := no q vq.2; have k3 := no y vy.2
  have pq := pq.1
  by_cases e1 : p = a
  · have h2 := k2 (fun e => pq (e1.trans e.symm)); have h3 := k3 (fun e => yp (e.trans e1.symm))
    exact yq (h3.trans h2.symm)
  · have h1 := k1 e1
    by_cases e2 : q = a
    · exact yp ((k3 fun e => yq (e.trans e2.symm)).trans h1.symm)
    · exact pq (h1.trans (k2 e2).symm)

/-- **A system of minimum cardinality is stiff.** -/
theorem stiff_of_smallest [Fintype V] (h : IsSmallestKS x) : Stiff x where
  ne_zero := h.ks.ne_zero
  third := third_of_critical h.critical
  noCollapse := by
    intro y h0 ho v w ne r e
    have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact h0 _ e
    obtain ⟨W, _, f, hf, hk, hs⟩ := image_ks h.ks h0 ho
    have le := Fintype.card_le_of_injective f hf
    rcases lt_or_eq_of_le le with lt | eq
    · exact h.least _ lt ⟨W, _, _, rfl, hk⟩
    · obtain ⟨-, sur⟩ := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, eq⟩
      obtain ⟨v', rfl⟩ := sur v; obtain ⟨w', rfl⟩ := sur w
      exact hk.not_parallel v' w' (fun e => ne (congrArg f e)) r e

end ExceptionalProducts
