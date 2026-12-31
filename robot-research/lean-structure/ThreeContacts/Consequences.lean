import ThreeContacts.Main
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Instances.Matrix
import TriangleRules.Statement

/-!
# Consequences

Repeated endpoints, three contacts in general, motions, a base cut off by three edges.
-/

open Matrix
open scoped InnerProductSpace

namespace ThreeContacts

/-- An injective map to four labels. -/
theorem four_le {S : Set (Matrix (Fin 3) (Fin 3) ℝ)} (f : Matrix (Fin 3) (Fin 3) ℝ → Bool × Bool)
    (hf : Set.InjOn f S) : S.encard ≤ 4 := by
  rw [← hf.encard_image]
  refine (Set.encard_le_encard (Set.subset_univ _)).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  simp

/-- **A shared ray and one contact that avoids it**: at most four rotations. -/
theorem shared_ray {a a' b b' : Fin 3 → ℝ} (ha : Different a a') (hb : Different b b') :
    {R ∈ Rotations | Same a (R *ᵥ b) ∧ a' ⬝ᵥ (R *ᵥ b') = 0}.encard ≤ 4 := by
  classical
  obtain ⟨P, hP, α, x, z, α0, x0, P0, P1⟩ := exists_axes ha.cross
  obtain ⟨Q, hQ, β, x', z', β0, x0', Q0, Q1⟩ := exists_axes hb.cross
  refine four_le (fun R => (decide ((P * R * Qᵀ) 2 2 = 1), decide (0 ≤ (P * R * Qᵀ) 0 1))) ?_
  -- in the axes the third row and column are known
  have shape : ∀ R ∈ {R ∈ Rotations | Same a (R *ᵥ b) ∧ a' ⬝ᵥ (R *ᵥ b') = 0},
      ∃ T : Matrix (Fin 3) (Fin 3) ℝ, P * R * Qᵀ = T ∧ T ∈ Rot ℝ ∧ T 0 2 = 0 ∧ T 1 2 = 0 ∧
        T 2 0 = 0 ∧ T 2 1 = 0 ∧ (T 2 2 = 1 ∨ T 2 2 = -1) ∧ x * x' * T 0 0 = -(z * z' * T 2 2) := by
    rintro R ⟨hr, ⟨r, r0, h1⟩, h2⟩
    have hT : P * R * Qᵀ ∈ Rot ℝ := rot_mul (rot_mul hP hr) (rot_transpose hQ)
    refine ⟨_, rfl, hT, ?_⟩
    set T := P * R * Qᵀ with hTd
    have key : ∀ w, T *ᵥ (Q *ᵥ w) = P *ᵥ (R *ᵥ w) := fun w => by
      rw [hTd, mulVec_mulVec, Matrix.mul_assoc, rot_left hQ, Matrix.mul_one, mulVec_mulVec]
    have k0 := key b
    rw [h1, mulVec_smul, P0, Q0] at k0
    have k00 := congrFun k0 0
    have k01 := congrFun k0 1
    simp [mv, β0] at k00 k01
    have k1 : (P *ᵥ a') ⬝ᵥ (T *ᵥ (Q *ᵥ b')) = 0 := by rw [key, rot_dot hP, h2]
    rw [P1, Q1, dot3, mv, mv, mv] at k1
    have e22 := congrFun (congrFun (rot_left hT) 2) 2
    have f22 := congrFun (congrFun hT.1 2) 2
    simp [mul_apply, Fin.sum_univ_three, k00, k01] at e22 f22
    have s22 : T 2 2 ^ 2 = 1 := by rw [sq]; exact e22
    have t0 : T 2 0 = 0 := by nlinarith [sq_nonneg (T 2 0), sq_nonneg (T 2 1)]
    have t1 : T 2 1 = 0 := by nlinarith [sq_nonneg (T 2 0), sq_nonneg (T 2 1)]
    refine ⟨k00, k01, t0, t1, mul_self_eq_one_iff.1 e22, ?_⟩
    simp [k00, t0] at k1
    linear_combination k1
  intro R hR S hS hRS
  obtain ⟨T, hT, hTr, a1, a2, a3, a4, a5, a6⟩ := shape R hR
  obtain ⟨U, hU, hUr, b1, b2, b3, b4, b5, b6⟩ := shape S hS
  simp only [hT, hU, Prod.mk.injEq, decide_eq_decide] at hRS
  have e22 : T 2 2 = U 2 2 := by
    rcases a5 with h | h
    · rw [h, hRS.1.1 h]
    · rcases b5 with h' | h'
      · rw [h', hRS.1.2 h']
      · rw [h, h']
  have xx : x * x' ≠ 0 := mul_ne_zero x0 x0'
  have e00 : T 0 0 = U 0 0 := mul_left_cancel₀ xx (by rw [a6, b6, e22])
  have n1 := congrFun (congrFun hTr.1 0) 0
  have n2 := congrFun (congrFun hUr.1 0) 0
  simp [mul_apply, Fin.sum_univ_three, a1, b1] at n1 n2
  have e01 : T 0 1 = U 0 1 := by
    have : T 0 1 ^ 2 = U 0 1 ^ 2 := by rw [e00] at n1; linear_combination n1 - n2
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h | h
    · exact h
    · by_cases p : 0 ≤ T 0 1
      · have := hRS.2.1 p; linarith
      · have : ¬0 ≤ U 0 1 := fun q => p (hRS.2.2 q)
        push Not at p this; linarith
  obtain ⟨-, ⟨c1, c2, -⟩, -⟩ := cof hTr
  obtain ⟨-, ⟨d1, d2, -⟩, -⟩ := cof hUr
  have eTU : T = U := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact e00
    · exact e01
    · rw [a1, b1]
    · rw [c1, d1, a1, b1, e01, e22]; ring
    · rw [c2, d2, a1, b1, e00, e22]; ring
    · rw [a2, b2]
    · rw [a3, b3]
    · rw [a4, b4]
    · exact e22
  have := congrArg (fun M => Pᵀ * M * Q) (hT.trans (eTU.trans hU.symm))
  simpa [Matrix.mul_assoc, rot_left hQ, ← Matrix.mul_assoc Pᵀ, rot_left hP] using this

/-- **A repeated endpoint**: `a` is orthogonal to two rays of the other piece, and a third contact
has another endpoint.  At most four rotations keep `b'` off the ray `a`. -/
theorem repeated {a a' b₀ b₁ b' : Fin 3 → ℝ} (ha : Different a a') (hb : Different b₀ b₁) :
    {R ∈ Rotations | a ⬝ᵥ (R *ᵥ b₀) = 0 ∧ a ⬝ᵥ (R *ᵥ b₁) = 0 ∧ a' ⬝ᵥ (R *ᵥ b') = 0 ∧
      Different a (R *ᵥ b')}.encard ≤ 4 := by
  have sm : ∀ R ∈ Rotations, a ⬝ᵥ (R *ᵥ b₀) = 0 → a ⬝ᵥ (R *ᵥ b₁) = 0 →
      Same a (R *ᵥ (b₀ ⨯₃ b₁)) := fun R hR h0 h1 => by
    have c : R *ᵥ (b₀ ⨯₃ b₁) ≠ 0 := by
      rw [rot_cross hR]; exact cross_rot_ne hR hb.cross
    have c' := c
    rw [rot_cross hR] at c'
    refine same_of_cross ha.1 c ?_
    rw [rot_cross hR]
    exact perp2' c' h0 h1 (by rw [dotProduct_comm]; exact dot_self_cross _ _)
      (by rw [dotProduct_comm]; exact dot_cross_self _ _)
  by_cases h : (b₀ ⨯₃ b₁) ⨯₃ b' = 0
  · convert zero_le (a := (4 : ℕ∞))
    rw [Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro R ⟨hR, h0, h1, -, hd⟩
    obtain ⟨r, r0, hr⟩ := sm R hR h0 h1
    obtain ⟨s, hs⟩ := of_cross hb.cross h
    exact hd.2.2 (s * r) (by rw [hs, mulVec_smul, hr, smul_smul])
  · have hd : Different (b₀ ⨯₃ b₁) b' :=
      ⟨hb.cross, by rintro rfl; simp at h, by rintro r rfl; simp at h⟩
    refine (Set.encard_le_encard ?_).trans (shared_ray ha hd)
    rintro R ⟨hR, h0, h1, h2, -⟩
    exact ⟨hR, sm R hR h0 h1, h2⟩

/-- The relative rotations of two pieces `a`, `b` (any families of vectors) with the listed right
angles `a (i k) ⟂ R (b (j k))` and no ray of `a` on a ray of `b`. -/
def Relative {ι κ : Type*} (a : ι → Fin 3 → ℝ) (b : κ → Fin 3 → ℝ) (i : Fin 3 → ι) (j : Fin 3 → κ) :
    Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {R ∈ Rotations | (∀ k, a (i k) ⬝ᵥ (R *ᵥ b (j k)) = 0) ∧ ∀ m n, Different (a m) (R *ᵥ b n)}

theorem different_symm {v w : Fin 3 → ℝ} (h : Different v w) : Different w v :=
  ⟨h.2.1, h.1, fun r hr => h.cross (by rw [hr]; simp)⟩

theorem relative_swap {ι κ : Type*} (a : ι → Fin 3 → ℝ) (b : κ → Fin 3 → ℝ) (i : Fin 3 → ι)
    (j : Fin 3 → κ) : (Relative a b i j).encard ≤ (Relative b a j i).encard := by
  rw [← (transpose_injective (m := Fin 3) (n := Fin 3) (α := ℝ)).encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨R, ⟨hR, hc, hd⟩, rfl⟩
  have hR' := rot_transpose hR
  refine ⟨hR', fun k => ?_, fun m n => ?_⟩
  · have := hc k
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm] at this
    exact this
  · have h := different_symm (hd n m)
    have := cross_rot_ne hR' h.cross
    rw [mulVec_mulVec, rot_left hR, one_mulVec] at this
    exact ⟨by rintro e; simp [e] at this, by rintro e; simp [e] at this,
      by rintro r e; simp [e] at this⟩

theorem relative_repeated {ι κ : Type*} {a : ι → Fin 3 → ℝ} {b : κ → Fin 3 → ℝ}
    (ha : ∀ m n, m ≠ n → Different (a m) (a n)) (hb : ∀ m n, m ≠ n → Different (b m) (b n))
    {i : Fin 3 → ι} {j : Fin 3 → κ} (hij : Function.Injective fun k => (i k, j k))
    (hi : ¬∀ k l, i k = i l) (h : ¬Function.Injective i) : (Relative a b i j).encard ≤ 4 := by
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨k, l, hkl, hne⟩ := h
  obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = k ∧ σ 1 = l := by
    clear hkl; revert k l; decide
  have h2 : i (σ 0) ≠ i (σ 2) := fun e => hi (by
    have : ∀ k, i (σ k) = i (σ 0) := by
      intro k; fin_cases k
      · rfl
      · exact hkl.symm
      · exact e.symm
    have all : ∀ k, i k = i (σ 0) := fun k => by simpa using this (σ.symm k)
    intro k l
    rw [all k, all l])
  have h3 : j (σ 0) ≠ j (σ 1) := fun e => hne (hij (Prod.ext hkl e))
  refine (Set.encard_le_encard ?_).trans
    (repeated (b' := b (j (σ 2))) (ha _ _ h2) (hb _ _ h3))
  rintro R ⟨hR, hc, hd⟩
  exact ⟨hR, hc _, by rw [hkl]; exact hc _, hc _, hd _ _⟩

/-- **Three contacts suffice unless all have a common endpoint.**  Two pieces with fixed internal
shapes, the rays of each piece different; three different right angles between them, not all at one
ray.  At most eight relative rotations keep all rays different. -/
theorem three_contacts {ι κ : Type*} {a : ι → Fin 3 → ℝ} {b : κ → Fin 3 → ℝ}
    (ha : ∀ m n, m ≠ n → Different (a m) (a n)) (hb : ∀ m n, m ≠ n → Different (b m) (b n))
    {i : Fin 3 → ι} {j : Fin 3 → κ} (hij : Function.Injective fun k => (i k, j k))
    (hi : ¬∀ k l, i k = i l) (hj : ¬∀ k l, j k = j l) : (Relative a b i j).encard ≤ 8 := by
  by_cases h : Function.Injective i
  · by_cases h' : Function.Injective j
    · refine (Set.encard_le_encard ?_).trans
        (eight (a := a ∘ i) (b := b ∘ j) (fun m n hmn => ha _ _ (h.ne hmn))
          (fun m n hmn => hb _ _ (h'.ne hmn)))
      rintro R ⟨hR, hc, -⟩
      exact ⟨hR, hc⟩
    · refine (relative_swap a b i j).trans ((relative_repeated hb ha ?_ hj h').trans (by norm_num))
      intro k l e
      exact hij (Prod.ext (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1)
  · exact (relative_repeated ha hb hij hi h).trans (by norm_num)

/-- **No motion of the union.**  `T` is a connected parameter space (an interval, say); the pieces
move by continuous rotations `P t`, `Q t`; the three right angles hold and all rays stay different.
Then the relative rotation, and with it every inner product between the pieces, is constant. -/
theorem no_motion {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {ι κ : Type*}
    {a : ι → Fin 3 → ℝ} {b : κ → Fin 3 → ℝ}
    (ha : ∀ m n, m ≠ n → Different (a m) (a n)) (hb : ∀ m n, m ≠ n → Different (b m) (b n))
    {i : Fin 3 → ι} {j : Fin 3 → κ} (hij : Function.Injective fun k => (i k, j k))
    (hi : ¬∀ k l, i k = i l) (hj : ¬∀ k l, j k = j l)
    {P Q : T → Matrix (Fin 3) (Fin 3) ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (rP : ∀ t, P t ∈ Rotations) (rQ : ∀ t, Q t ∈ Rotations)
    (hc : ∀ t k, (P t *ᵥ a (i k)) ⬝ᵥ (Q t *ᵥ b (j k)) = 0)
    (hd : ∀ t m n, Different (P t *ᵥ a m) (Q t *ᵥ b n)) (s t : T) :
    (P s)ᵀ * Q s = (P t)ᵀ * Q t ∧
      ∀ m n, (P s *ᵥ a m) ⬝ᵥ (Q s *ᵥ b n) = (P t *ᵥ a m) ⬝ᵥ (Q t *ᵥ b n) := by
  have back : ∀ t m n, a m ⬝ᵥ (((P t)ᵀ * Q t) *ᵥ b n) = (P t *ᵥ a m) ⬝ᵥ (Q t *ᵥ b n) := fun t m n => by
    rw [← rot_dot (rP t) (a m), mulVec_mulVec, ← Matrix.mul_assoc, (rP t).1, Matrix.one_mul]
  have mem : ∀ t, (P t)ᵀ * Q t ∈ Relative a b i j := fun t => by
    refine ⟨rot_mul (rot_transpose (rP t)) (rQ t), fun k => by rw [back, hc], fun m n => ?_⟩
    have := cross_rot_ne (rot_transpose (rP t)) (hd t m n).cross
    rw [mulVec_mulVec, mulVec_mulVec, rot_left (rP t), one_mulVec] at this
    exact ⟨by rintro e; simp [e] at this, by rintro e; simp [e] at this,
      by rintro r e; simp [e] at this⟩
  have fin : (Relative a b i j).Finite := Set.finite_of_encard_le_coe (k := 8)
    (three_contacts ha hb hij hi hj)
  have cont : Continuous fun t => (P t)ᵀ * Q t := hP.matrix_transpose.matrix_mul hQ
  have sub : (Set.range fun t => (P t)ᵀ * Q t).Subsingleton :=
    Set.Countable.isTotallyDisconnected (X := Fin 3 → Fin 3 → ℝ) fin.countable _ (Set.range_subset_iff.2 mem) (isPreconnected_range cont)
  have e := sub ⟨s, rfl⟩ ⟨t, rfl⟩
  dsimp only at e
  exact ⟨e, fun m n => by rw [← back, ← back, e]⟩

/-! ### A base cut off by three edges -/

open TriangleRules in
/-- Let `t 0, t 1, t 2` be a triangle of a graph, `w 0, w 1, w 2` three different vertices with
`t i` joined to `w i`.  Of three embeddings that agree (as rays) at the `w i`, two agree at the `t i`. -/
theorem base_cut {V : Type*} {G : SimpleGraph V} {x : Fin 3 → V → E} (hx : ∀ k, IsEmbedding G (x k))
    {t w : Fin 3 → V} (ht : ∀ i j, i ≠ j → G.Adj (t i) (t j)) (hw : Function.Injective w)
    (htw : ∀ i, G.Adj (t i) (w i))
    (agree : ∀ k l i, ∃ r : ℝ, r ≠ 0 ∧ x l (w i) = r • x k (w i)) :
    ∃ k l, k ≠ l ∧ ∀ i, ∃ r : ℝ, r ≠ 0 ∧ x l (t i) = r • x k (t i) := by
  have inn : ∀ p q : E, ⟪p, q⟫_ℝ = p.ofLp ⬝ᵥ q.ofLp := fun p q => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; simp
  have nz : ∀ p : E, p ≠ 0 → p.ofLp ≠ 0 := fun p hp e => hp (by ext i; simp [e])
  have pl : ∀ k, IsPlacement (fun i => (x 0 (w i)).ofLp) (fun i => (x k (t i)).ofLp) := fun k => by
    refine ⟨fun i => nz _ ((hx k).ne_zero _), fun i j hij => ?_, fun i => ?_⟩
    · rw [← inn]; exact (hx k).orth _ _ (ht i j hij)
    · obtain ⟨r, -, hr⟩ := agree k 0 i
      dsimp only
      rw [hr, WithLp.ofLp_smul, dotProduct_smul, ← inn, (hx k).orth _ _ (htw i), smul_zero]
  have dw : ∀ i j, i ≠ j → Different (x 0 (w i)).ofLp (x 0 (w j)).ofLp := fun i j hij =>
    ⟨nz _ ((hx 0).ne_zero _), nz _ ((hx 0).ne_zero _), fun r hr =>
      (hx 0).not_parallel _ _ (hw.ne hij) r (by ext n; exact congrFun hr n)⟩
  have lift : ∀ k l, (∀ i, Same (x k (t i)).ofLp (x l (t i)).ofLp) →
      ∀ i, ∃ r : ℝ, r ≠ 0 ∧ x l (t i) = r • x k (t i) := fun k l h i => by
    obtain ⟨r, r0, hr⟩ := h i
    exact ⟨r, r0, by ext n; exact congrFun hr n⟩
  rcases loose_base dw (pl 0) (pl 1) (pl 2) with h | h | h
  · exact ⟨0, 1, by decide, lift 0 1 h⟩
  · exact ⟨0, 2, by decide, lift 0 2 h⟩
  · exact ⟨1, 2, by decide, lift 1 2 h⟩

end ThreeContacts
