import ThreeContacts.Main

/-!
# Eight is sharp

* `sharp_base`: rational example.  The first piece is the base `e₀, e₁, e₂`, the second is
  `(0,2,1), (1,0,2), (2,1,0)`.  Two placements of the base, eight rotations, no two labels on one ray.
* `sharp_gram`: the example of the text.  Both pieces are the same three unit vectors with all inner
  products `1/10`; `gram_exists` gives such vectors.
-/

open Matrix

namespace ThreeContacts

/-- The rotations with the three contacts for which no ray of the first piece is a ray of the second. -/
def DistinctContacts (a b : Fin 3 → Fin 3 → ℝ) : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {R ∈ Contacts a b | ∀ i j, Different (a i) (R *ᵥ b j)}

theorem distinct_le {a b : Fin 3 → Fin 3 → ℝ} : DistinctContacts a b ⊆ Contacts a b := fun _ h => h.1

/-! ### The rational example -/

def e3 : Fin 3 → Fin 3 → ℝ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
def b3 : Fin 3 → Fin 3 → ℝ := ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]

/-- The second placement, a rational base. -/
noncomputable def second : Fin 3 → Fin 3 → ℝ :=
  ![![2/3, -1/3, 2/3], ![2/3, 2/3, -1/3], ![-1/3, 2/3, 2/3]]

noncomputable def sgn (t : Bool) : ℝ := if t then 1 else -1

/-- The eight rotations: rows `± f i`, with `f` one of the two placements. -/
noncomputable def ex (t : Bool × Bool × Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  let f := if t.1 then e3 else second
  of ![sgn t.2.1 • f 0, sgn t.2.2 • f 1, (sgn t.2.1 * sgn t.2.2) • f 2]

theorem different_of {v w : Fin 3 → ℝ} (h : v ⨯₃ w ≠ 0) : Different v w :=
  ⟨by rintro rfl; simp at h, by rintro rfl; simp at h, by rintro r rfl; simp at h⟩

theorem ne_of {v : Fin 3 → ℝ} (i : Fin 3) (h : v i ≠ 0) : v ≠ 0 := fun e => h (by simp [e])

theorem b3_different : ∀ i j, i ≠ j → Different (b3 i) (b3 j) := by
  intro i j hij
  apply different_of
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (refine ne_of 0 ?_; simp [b3, cross_apply]; done)
    | (refine ne_of 0 ?_; norm_num [b3, cross_apply]; done)

theorem e3_different : ∀ i j, i ≠ j → Different (e3 i) (e3 j) := by
  intro i j hij
  apply different_of
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (refine ne_of 0 ?_; norm_num [e3, cross_apply]; done)
    | (refine ne_of 1 ?_; norm_num [e3, cross_apply]; done)
    | (refine ne_of 2 ?_; norm_num [e3, cross_apply]; done)

theorem ex_mem (t : Bool × Bool × Bool) : ex t ∈ DistinctContacts e3 b3 := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨x, y, z⟩ := t
    ext i j
    cases x <;> cases y <;> cases z <;> fin_cases i <;> fin_cases j <;>
      norm_num [ex, sgn, e3, second, mul_apply, Fin.sum_univ_three]
  · obtain ⟨x, y, z⟩ := t
    cases x <;> cases y <;> cases z <;> norm_num [ex, sgn, e3, second, det_fin_three]
  · obtain ⟨x, y, z⟩ := t
    intro i
    cases x <;> cases y <;> cases z <;> fin_cases i <;>
      simp only [dot3, mv] <;> norm_num [ex, sgn, e3, b3, second]
  · obtain ⟨x, y, z⟩ := t
    intro i j
    apply different_of
    cases x <;> cases y <;> cases z <;> fin_cases i <;> fin_cases j <;> first
    | (refine ne_of 0 ?_; norm_num [ex, sgn, e3, b3, second, cross_apply, mv]; done)
    | (refine ne_of 1 ?_; norm_num [ex, sgn, e3, b3, second, cross_apply, mv]; done)
    | (refine ne_of 2 ?_; norm_num [ex, sgn, e3, b3, second, cross_apply, mv]; done)

theorem ex_inj : Function.Injective ex := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 1
  have h2 := congrFun (congrFun h 0) 1
  revert h0 h1 h2
  cases x <;> cases y <;> cases z <;> cases x' <;> cases y' <;> cases z' <;>
    norm_num [ex, sgn, e3, second]

theorem eight_le {S : Set (Matrix (Fin 3) (Fin 3) ℝ)} {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι = 8) {f : ι → Matrix (Fin 3) (Fin 3) ℝ} (hf : Function.Injective f)
    (h : ∀ t, f t ∈ S) : 8 ≤ S.encard := by
  refine le_trans ?_ (Set.encard_le_encard (Set.range_subset_iff.2 h))
  rw [← Set.image_univ, hf.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card, hι]
  norm_num

/-- **Eight is sharp**, for a base and three rays with small whole coordinates. -/
theorem sharp_base : (Contacts e3 b3).encard = 8 ∧ (DistinctContacts e3 b3).encard = 8 := by
  have h1 := eight_le (by simp) ex_inj ex_mem
  have h2 := Set.encard_le_encard (distinct_le (a := e3) (b := b3))
  have h3 := eight e3_different b3_different
  exact ⟨le_antisymm h3 (h1.trans h2), le_antisymm (h2.trans h3) h1⟩

/-- **Two placements occur** for a loose base. -/
theorem sharp_loose : IsPlacement b3 e3 ∧ IsPlacement b3 second ∧
    (rays '' {f | IsPlacement b3 f}).encard = 2 := by
  have p1 : IsPlacement b3 e3 := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i
      · exact ne_of 0 (by norm_num [e3])
      · exact ne_of 1 (by norm_num [e3])
      · exact ne_of 2 (by norm_num [e3])
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [e3, dot3]
    · fin_cases i <;> norm_num [e3, b3, dot3]
  have p2 : IsPlacement b3 second := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> exact ne_of 0 (by norm_num [second])
    · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [second, dot3]
    · fin_cases i <;> norm_num [second, b3, dot3]
  refine ⟨p1, p2, le_antisymm (loose_base_card b3_different) ?_⟩
  have hne : rays e3 ≠ rays second := fun h => by
    have h0 := congrFun h 0
    have : second 0 ∈ rays e3 0 := by rw [h0]; exact Submodule.mem_span_singleton_self _
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
    have := congrFun hr 1
    norm_num [e3, second] at this
  rw [← Set.encard_pair hne]
  refine Set.encard_le_encard ?_
  rintro _ (rfl | rfl)
  · exact ⟨_, p1, rfl⟩
  · exact ⟨_, p2, rfl⟩

/-! ### The example of the text -/

/-- Rotation about `m`, `N = m · m > 2`, by the angle with cosine `-1/(N-1)`: a vector `v` with
`v · v = 1` and `m · v = ± 1` goes to an orthogonal one. -/
noncomputable def turn (k s : ℝ) (m : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-k + k * (m 0 * m 0), -(s * m 2) + k * (m 0 * m 1), s * m 1 + k * (m 0 * m 2);
     s * m 2 + k * (m 1 * m 0), -k + k * (m 1 * m 1), -(s * m 0) + k * (m 1 * m 2);
     -(s * m 1) + k * (m 2 * m 0), s * m 0 + k * (m 2 * m 1), -k + k * (m 2 * m 2)]

theorem turn_rot {k s : ℝ} {m : Fin 3 → ℝ} (hk : k * (m ⬝ᵥ m - 1) = 1)
    (hs : s ^ 2 = k ^ 2 * (m ⬝ᵥ m - 2)) : turn k s m ∈ Rot ℝ := by
  rw [dot3] at hk hs
  set N := m 0 * m 0 + m 1 * m 1 + m 2 * m 2 with hN
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [turn, mul_apply, Fin.sum_univ_three]
    · linear_combination (N - m 0 * m 0) * hs + (k * (N - 1) + 1) * hk
    · linear_combination (-m 0 * m 1) * hs
    · linear_combination (-m 0 * m 2) * hs
    · linear_combination (-m 0 * m 1) * hs
    · linear_combination (N - m 1 * m 1) * hs + (k * (N - 1) + 1) * hk
    · linear_combination (-m 1 * m 2) * hs
    · linear_combination (-m 0 * m 2) * hs
    · linear_combination (-m 1 * m 2) * hs
    · linear_combination (N - m 2 * m 2) * hs + (k * (N - 1) + 1) * hk
  · have : (turn k s m).det = (k * (N - 1)) * (k ^ 2 + s ^ 2 * N) := by
      simp [turn, det_fin_three]; ring
    rw [this, hk, hs]
    linear_combination (k * (N - 1) + 1) * hk

theorem turn_dot (k s : ℝ) (m v : Fin 3 → ℝ) :
    v ⬝ᵥ (turn k s m *ᵥ v) = k * ((m ⬝ᵥ v) ^ 2 - v ⬝ᵥ v) := by
  simp only [dot3, mv]; simp [turn]; ring

/-- **The example of the text**: three unit vectors with inner products `1/10`, on both sides. -/
theorem sharp_gram {a : Fin 3 → Fin 3 → ℝ} (h1 : ∀ i, a i ⬝ᵥ a i = 1)
    (h2 : ∀ i j, i ≠ j → a i ⬝ᵥ a j = 1 / 10) :
    (Contacts a a).encard = 8 ∧ (DistinctContacts a a).encard = 8 := by
  have diff : ∀ i j, i ≠ j → Different (a i) (a j) := fun i j hij => by
    refine different_of fun e => ?_
    have l : (a i ⨯₃ a j) ⬝ᵥ (a i ⨯₃ a j) = (a i ⬝ᵥ a i) * (a j ⬝ᵥ a j) - (a i ⬝ᵥ a j) ^ 2 := by
      simp only [dot3, cross_apply, cons_val]; ring
    rw [e, h1, h1, h2 i j hij] at l
    norm_num at l
  -- the axis for a pattern of signs
  have axis : ∀ t : Fin 3 → Bool, ∃ m : Fin 3 → ℝ, (∀ i, a i ⬝ᵥ m = sgn (t i)) ∧ 5 / 2 ≤ m ⬝ᵥ m := by
    intro t
    have hdet : (of a).det ≠ 0 := by
      intro e
      have g : (of a * (of a)ᵀ).det = 0 := by rw [det_mul, e, zero_mul]
      have g' : of a * (of a)ᵀ = !![1, 1/10, 1/10; 1/10, 1, 1/10; 1/10, 1/10, 1] := by
        ext i j
        have : (of a * (of a)ᵀ) i j = a i ⬝ᵥ a j := rfl
        rw [this]
        fin_cases i <;> fin_cases j <;> first
          | exact h1 _
          | exact h2 _ _ (by decide)
      rw [g', det_fin_three] at g
      norm_num at g
    have hm : ∀ i, a i ⬝ᵥ ((of a)⁻¹ *ᵥ fun i => sgn (t i)) = sgn (t i) := fun i => by
      have : (of a) *ᵥ ((of a)⁻¹ *ᵥ fun i => sgn (t i)) = fun i => sgn (t i) := by
        rw [mulVec_mulVec, mul_nonsing_inv _ hdet.isUnit, one_mulVec]
      exact congrFun this i
    refine ⟨_, hm, ?_⟩
    set m := (of a)⁻¹ *ᵥ fun i => sgn (t i)
    have sq : ∀ i, sgn (t i) ^ 2 = 1 := fun i => by unfold sgn; split_ifs <;> norm_num
    set q := m - (5 / 6 : ℝ) • (sgn (t 0) • a 0 + sgn (t 1) • a 1 + sgn (t 2) • a 2) with hq
    have pos : 0 ≤ q ⬝ᵥ q := by
      rw [dot3]; nlinarith [mul_self_nonneg (q 0), mul_self_nonneg (q 1), mul_self_nonneg (q 2)]
    have hm' : ∀ i, m ⬝ᵥ a i = sgn (t i) := fun i => by rw [dotProduct_comm]; exact hm i
    have val : q ⬝ᵥ q = m ⬝ᵥ m - 5 / 3 * (sgn (t 0) ^ 2 + sgn (t 1) ^ 2 + sgn (t 2) ^ 2) +
        25 / 36 * (9 / 10 * (sgn (t 0) ^ 2 + sgn (t 1) ^ 2 + sgn (t 2) ^ 2) +
          1 / 10 * (sgn (t 0) + sgn (t 1) + sgn (t 2)) ^ 2) := by
      rw [hq]
      simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hm, hm', h1, h2 0 1 (by decide), h2 0 2 (by decide),
        h2 1 0 (by decide), h2 1 2 (by decide), h2 2 0 (by decide), h2 2 1 (by decide)]
      ring
    have s9 : (sgn (t 0) + sgn (t 1) + sgn (t 2)) ^ 2 ≤ 9 := by
      unfold sgn; split_ifs <;> norm_num
    rw [sq, sq, sq] at val
    linarith
  choose m hm hN using axis
  let k (t : Fin 3 → Bool) : ℝ := (m t ⬝ᵥ m t - 1)⁻¹
  let s (t : Fin 3 → Bool) : ℝ := k t * √(m t ⬝ᵥ m t - 2)
  have kpos : ∀ t, 0 < k t := fun t => inv_pos.2 (by linarith [hN t])
  have spos : ∀ t, 0 < s t := fun t =>
    mul_pos (kpos t) (Real.sqrt_pos.2 (by linarith [hN t]))
  have mem : ∀ t, turn (k t) (s t) (m t) ∈ DistinctContacts a a := fun t => by
    have hr : turn (k t) (s t) (m t) ∈ Rot ℝ := turn_rot
      (inv_mul_cancel₀ (by have := hN t; intro e; linarith))
      (by rw [mul_pow, Real.sq_sqrt (by linarith [hN t])])
    have hc : ∀ i, a i ⬝ᵥ (turn (k t) (s t) (m t) *ᵥ a i) = 0 := fun i => by
      rw [turn_dot, dotProduct_comm (m t), hm, h1]
      unfold sgn; split_ifs <;> norm_num
    refine ⟨⟨hr, hc⟩, fun i j => ?_⟩
    have a0 : ∀ i, a i ≠ 0 := fun i e => by have := h1 i; simp [e] at this
    have r0 : turn (k t) (s t) (m t) *ᵥ a j ≠ 0 := fun e => by
      have := rot_dot hr (a j) (a j)
      rw [e, h1] at this; simp at this
    refine ⟨a0 i, r0, fun r hr' => r0 ?_⟩
    have := hc j
    rw [hr', dotProduct_smul, smul_eq_mul] at this
    have r00 : r = 0 := by
      refine (mul_eq_zero.1 this).resolve_right ?_
      by_cases e : j = i
      · rw [e, h1]; norm_num
      · rw [h2 j i e]; norm_num
    rw [hr', r00, zero_smul]
  have inj : Function.Injective fun t => turn (k t) (s t) (m t) := by
    intro t t' h
    dsimp only at h
    have E : ∀ i j, turn (k t) (s t) (m t) i j = turn (k t') (s t') (m t') i j := fun i j => by rw [h]
    have e01 := E 0 1
    have e10 := E 1 0
    have e02 := E 0 2
    have e20 := E 2 0
    have e12 := E 1 2
    have e21 := E 2 1
    simp [turn] at e01 e10 e02 e20 e12 e21
    have v : s t • m t = s t' • m t' := by
      refine ext3 ?_ ?_ ?_ <;> simp only [Pi.smul_apply, smul_eq_mul]
      · linear_combination (e21 - e12) / 2
      · linear_combination (e02 - e20) / 2
      · linear_combination (e10 - e01) / 2
    funext i
    have := congrArg (a i ⬝ᵥ ·) v
    simp only [dotProduct_smul, hm, smul_eq_mul] at this
    have p1 := spos t
    have p2 := spos t'
    revert this
    cases t i <;> cases t' i <;> simp [sgn] <;> intro <;> linarith
  have h1 := eight_le (by simp) inj mem
  have h2 := Set.encard_le_encard (distinct_le (a := a) (b := a))
  have h3 := eight diff diff
  exact ⟨le_antisymm h3 (h1.trans h2), le_antisymm (h2.trans h3) h1⟩

/-- Such vectors exist. -/
theorem gram_exists : ∃ a : Fin 3 → Fin 3 → ℝ, (∀ i, a i ⬝ᵥ a i = 1) ∧
    ∀ i j, i ≠ j → a i ⬝ᵥ a j = 1 / 10 := by
  have s : √99 ^ 2 = (99 : ℝ) := Real.sq_sqrt (by norm_num)
  obtain ⟨x, z⟩ : ∃ x : ℝ, x ^ 2 = 54 / 55 := ⟨_, Real.sq_sqrt (by norm_num)⟩
  refine ⟨![![1, 0, 0], ![1 / 10, √99 / 10, 0], ![1 / 10, √99 / 110, x]], fun i => ?_,
    fun i j hij => ?_⟩
  · fin_cases i <;> simp [dot3]
    · linear_combination s / 100
    · linear_combination s / 12100 + z
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | (simp [dot3]; done)
      | (simp [dot3]; linear_combination s / 1100)

end ThreeContacts
