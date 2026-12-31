import ThreeContacts.Count
import ThreeContacts.Rot

/-!
# At most eight relative rotations

First two rays of the first piece that are not orthogonal: axes, then `sol_card`.  If the first piece
is a base: a loose base has at most two placements and four changes of sign.
-/

open Matrix

namespace ThreeContacts

/-- A real vector as a complex one. -/
def cv (v : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => (v i : ℂ)

/-- A real matrix as a complex one. -/
def cm (R : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ := R.map (fun x => (x : ℂ))

theorem cv_dot (v w : Fin 3 → ℝ) : cv v ⬝ᵥ cv w = ((v ⬝ᵥ w : ℝ) : ℂ) := by
  simp [dot3, cv]

theorem cv_cross (v w : Fin 3 → ℝ) : cv v ⨯₃ cv w = cv (v ⨯₃ w) := by
  refine ext3 ?_ ?_ ?_ <;> simp [cross_apply, cv]

theorem cv_mul (R : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : cm R *ᵥ cv v = cv (R *ᵥ v) := by
  funext i; simp [mv, cv, cm]

theorem cv_ne {v : Fin 3 → ℝ} (h : v ≠ 0) : cv v ≠ 0 := fun e => h (by
  funext i; simpa [cv] using congrFun e i)

theorem cm_rot {R : Matrix (Fin 3) (Fin 3) ℝ} (h : R ∈ Rot ℝ) : cm R ∈ Rot ℂ := by
  have e : cm R = (Complex.ofRealHom).mapMatrix R := rfl
  constructor
  · have : (cm R)ᵀ = (Complex.ofRealHom).mapMatrix Rᵀ := rfl
    rw [this, e, ← map_mul, h.1, map_one]
  · rw [e, ← RingHom.map_det, h.2, map_one]

theorem cm_inj {R S : Matrix (Fin 3) (Fin 3) ℝ} (h : cm R = cm S) : R = S := by
  ext i j; simpa [cm] using congrFun (congrFun h i) j

/-- The complex rotations with the three contacts. -/
def CContacts (a b : Fin 3 → Fin 3 → ℝ) : Set (Matrix (Fin 3) (Fin 3) ℂ) :=
  {R ∈ Rot ℂ | ∀ i, cv (a i) ⬝ᵥ (R *ᵥ cv (b i)) = 0}

/-- The count in the chosen axes. -/
theorem core {p : Data ℂ} (hp : p.Good) (F : Finset (Matrix (Fin 3) (Fin 3) ℂ))
    (hF : ∀ R ∈ F, R ∈ Rot ℂ ∧ R 2 2 = 0 ∧ R 0 0 + p.B * R 0 2 + p.A * R 2 0 = 0 ∧
      ![p.a, p.b, p.γ] ⬝ᵥ (R *ᵥ ![p.d, p.e, p.δ]) = 0) : F.card ≤ 8 := by
  classical
  rw [← Finset.card_image_of_injOn (f := fun R : Matrix (Fin 3) (Fin 3) ℂ =>
    (R 0 2, R 1 2, R 2 0, R 2 1))]
  · refine sol_card hp _ fun q hq => ?_
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨h, h22, h1, h2⟩ := hF R hR
    obtain ⟨⟨a, b, -⟩, ⟨d, e, -⟩, -⟩ := cof h
    have r := congrFun (congrFun h.1 2) 2
    have r' := congrFun (congrFun (rot_left h) 2) 2
    simp [mul_apply, Fin.sum_univ_three, h22] at r r'
    simp only [dot3, mv, cons_val] at h2
    rw [h22] at a b d e h2
    refine ⟨by linear_combination r', by linear_combination r, ?_, ?_⟩ <;> dsimp only
    · linear_combination h1 - a
    · linear_combination h2 - p.a * p.d * a - p.a * p.e * b - p.b * p.d * d - p.b * p.e * e
  · intro R hR S hS hRS
    obtain ⟨h, h22, -⟩ := hF R hR
    obtain ⟨h', h22', -⟩ := hF S hS
    obtain ⟨⟨a, b, -⟩, ⟨d, e, -⟩, -⟩ := cof h
    obtain ⟨⟨a', b', -⟩, ⟨d', e', -⟩, -⟩ := cof h'
    simp only [Prod.mk.injEq] at hRS
    obtain ⟨e1, e2, e3, e4⟩ := hRS
    rw [h22] at a b d e
    rw [h22'] at a' b' d' e'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [a, a', e2, e4]; ring
    · rw [b, b', e2, e3]; ring
    · exact e1
    · rw [d, d', e1, e4]; ring
    · rw [e, e', e1, e3]; ring
    · exact e2
    · exact e3
    · exact e4
    · rw [h22, h22']

theorem cross_rot_ne {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P ∈ Rot ℝ) {v w : Fin 3 → ℝ}
    (h : v ⨯₃ w ≠ 0) : (P *ᵥ v) ⨯₃ (P *ᵥ w) ≠ 0 := fun e => h (by
  rw [← rot_cross hP] at e
  have := congrArg (Pᵀ *ᵥ ·) e
  simpa [mulVec_mulVec, rot_left hP] using this)

/-- First case: the first two rays of the first piece are not orthogonal. -/
theorem oblique {a b : Fin 3 → Fin 3 → ℝ} (ha : ∀ i j, i ≠ j → a i ⨯₃ a j ≠ 0)
    (hb : ∀ i j, i ≠ j → b i ⨯₃ b j ≠ 0) (h01 : a 0 ⬝ᵥ a 1 ≠ 0)
    (F : Finset (Matrix (Fin 3) (Fin 3) ℂ)) (hF : ∀ R ∈ F, R ∈ CContacts a b) : F.card ≤ 8 := by
  classical
  obtain ⟨P, hP, α, x, z, α0, x0, P0, P1⟩ := exists_axes (ha 0 1 (by decide))
  obtain ⟨Q, hQ, β, x', z', β0, x0', Q0, Q1⟩ := exists_axes (hb 0 1 (by decide))
  have a02 := cross_rot_ne hP (ha 0 2 (by decide))
  have a12 := cross_rot_ne hP (ha 1 2 (by decide))
  have b02 := cross_rot_ne hQ (hb 0 2 (by decide))
  have b12 := cross_rot_ne hQ (hb 1 2 (by decide))
  have z0 : z ≠ 0 := by
    rintro rfl
    apply h01
    rw [← rot_dot hP, P0, P1, dot3]; simp
  rw [P0] at a02
  rw [P1] at a12
  rw [Q0] at b02
  rw [Q1] at b12
  set s := P *ᵥ a 2 with hs
  set t := Q *ᵥ b 2 with ht
  let p : Data ℂ := ⟨(z / x : ℝ), (z' / x' : ℝ), s 0, s 1, s 2, t 0, t 1, t 2⟩
  have hp : p.Good := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [p]
    · exact Complex.ofReal_ne_zero.2 (div_ne_zero z0 x0)
    · exact_mod_cast (by positivity : 1 + (z / x) ^ 2 ≠ 0)
    · exact_mod_cast (by positivity : 1 + (z' / x') ^ 2 ≠ 0)
    · rw [Complex.ofReal_eq_zero, Complex.ofReal_eq_zero]
      rintro ⟨u, v⟩
      exact a02 (by refine ext3 ?_ ?_ ?_ <;> simp [cross_apply, u, v])
    · rw [Complex.ofReal_eq_zero, Complex.ofReal_eq_zero]
      rintro ⟨u, v⟩
      exact b02 (by refine ext3 ?_ ?_ ?_ <;> simp [cross_apply, u, v])
    · rw [← Complex.ofReal_mul, Complex.ofReal_inj, Complex.ofReal_eq_zero]
      rintro ⟨u, v⟩
      refine a12 (by refine ext3 ?_ ?_ ?_ <;> simp [cross_apply, u, v]; field_simp; ring)
    · rw [← Complex.ofReal_mul, Complex.ofReal_inj, Complex.ofReal_eq_zero]
      rintro ⟨u, v⟩
      refine b12 (by refine ext3 ?_ ?_ ?_ <;> simp [cross_apply, u, v]; field_simp; ring)
  have cP := cm_rot hP
  have cQ := cm_rot hQ
  rw [← Finset.card_image_of_injective F (f := fun R => cm P * R * (cm Q)ᵀ)]
  · refine core hp _ fun R' hR' => ?_
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hR'
    obtain ⟨hr, hc⟩ := hF R hR
    set R' := cm P * R * (cm Q)ᵀ with hR'
    have key : ∀ v w : Fin 3 → ℝ, cv (P *ᵥ v) ⬝ᵥ (R' *ᵥ cv (Q *ᵥ w)) = cv v ⬝ᵥ (R *ᵥ cv w) :=
      fun v w => by
        rw [← cv_mul, ← cv_mul, hR', mulVec_mulVec, Matrix.mul_assoc, rot_left cQ, Matrix.mul_one,
          ← mulVec_mulVec, rot_dot cP]
    have k0 := (key (a 0) (b 0)).trans (hc 0)
    have k1 := (key (a 1) (b 1)).trans (hc 1)
    have k2 := (key (a 2) (b 2)).trans (hc 2)
    rw [P0, Q0] at k0
    rw [P1, Q1] at k1
    rw [← hs, ← ht] at k2
    simp [dot3, mv, cv] at k0 k1
    have αc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 α0
    have βc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 β0
    have xc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 x0
    have xc' : (x' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 x0'
    have r22 : R' 2 2 = 0 := by simpa [α0, β0] using k0
    refine ⟨rot_mul (rot_mul cP hr) (rot_transpose cQ), r22, ?_, ?_⟩
    · simp only [p, Complex.ofReal_div]
      field_simp
      rw [r22] at k1
      linear_combination k1
    · simpa only [dot3, mv, cv, p, cons_val] using k2
  · intro R S h
    dsimp only at h
    have := congrArg (fun T => (cm P)ᵀ * T * cm Q) h
    simpa [Matrix.mul_assoc, rot_left cQ, ← Matrix.mul_assoc (cm P)ᵀ, rot_left cP] using this

/-- Second case: the first piece is a base. -/
theorem base_case {a b : Fin 3 → Fin 3 → ℝ} (ha : ∀ i j, i ≠ j → a i ⨯₃ a j ≠ 0)
    (hb : ∀ i j, i ≠ j → b i ⨯₃ b j ≠ 0) (h : ∀ i j, i ≠ j → a i ⬝ᵥ a j = 0)
    (F : Finset (Matrix (Fin 3) (Fin 3) ℂ)) (hF : ∀ R ∈ F, R ∈ CContacts a b) : F.card ≤ 8 := by
  classical
  have an : ∀ i, cv (a i) ⬝ᵥ cv (a i) ≠ 0 := fun i => by
    rw [cv_dot]
    refine Complex.ofReal_ne_zero.2 (self_ne fun e => ?_)
    fin_cases i
    · exact ha 0 1 (by decide) (by simp at e; simp [e])
    · exact ha 1 0 (by decide) (by simp at e; simp [e])
    · exact ha 2 0 (by decide) (by simp at e; simp [e])
  have pl : ∀ R ∈ F, GPlacement (fun i => cv (b i)) (fun i => Rᵀ *ᵥ cv (a i)) := fun R hR => by
    obtain ⟨hr, hc⟩ := hF R hR
    have ht := rot_transpose hr
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · rw [rot_dot ht]; exact an i
    · rw [rot_dot ht, cv_dot, h i j hij, Complex.ofReal_zero]
    · have := hc i
      rwa [dotProduct_mulVec, ← mulVec_transpose] at this
  let Rel (R S : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
    ∀ i, (Rᵀ *ᵥ cv (a i)) ⨯₃ (Sᵀ *ᵥ cv (a i)) = 0
  -- a class has at most four elements
  have four : ∀ R ∈ F, ∀ G : Finset (Matrix (Fin 3) (Fin 3) ℂ), G ⊆ F → (∀ S ∈ G, Rel R S) →
      G.card ≤ 4 := fun R hR G hG hrel => by
    have sgn : ∀ S ∈ G, ∀ i, Sᵀ *ᵥ cv (a i) = Rᵀ *ᵥ cv (a i) ∨ Sᵀ *ᵥ cv (a i) = -(Rᵀ *ᵥ cv (a i)) :=
      fun S hS i => by
        obtain ⟨r, hr⟩ := of_cross ((pl R hR).ne_zero i) (hrel S hS i)
        have e := rot_dot (rot_transpose (hF S (hG hS)).1) (cv (a i)) (cv (a i))
        rw [hr, smul_dotProduct, dotProduct_smul, rot_dot (rot_transpose (hF R hR).1), smul_eq_mul,
          smul_eq_mul] at e
        have : r ^ 2 = 1 := mul_right_cancel₀ (an i) (by linear_combination e)
        rcases mul_self_eq_one_iff.1 ((sq r).symm.trans this) with rfl | rfl
        · left; rw [hr, one_smul]
        · right; rw [hr, neg_one_smul]
    have : G.card ≤ (Finset.univ : Finset (Bool × Bool)).card := by
      refine Finset.card_le_card_of_injOn (fun S => (decide (Sᵀ *ᵥ cv (a 0) = Rᵀ *ᵥ cv (a 0)),
        decide (Sᵀ *ᵥ cv (a 1) = Rᵀ *ᵥ cv (a 1)))) (fun _ _ => Finset.mem_univ _) ?_
      intro S hS T hT hST
      simp only [Prod.mk.injEq, decide_eq_decide] at hST
      have eq : ∀ i, (Sᵀ *ᵥ cv (a i) = Rᵀ *ᵥ cv (a i) ↔ Tᵀ *ᵥ cv (a i) = Rᵀ *ᵥ cv (a i)) →
          Sᵀ *ᵥ cv (a i) = Tᵀ *ᵥ cv (a i) := fun i hi => by
        by_cases e : Sᵀ *ᵥ cv (a i) = Rᵀ *ᵥ cv (a i)
        · rw [e, hi.1 e]
        · rw [(sgn S hS i).resolve_left e, (sgn T hT i).resolve_left (fun e' => e (hi.2 e'))]
      apply transpose_injective
      refine rot_ext (rot_transpose (hF S (hG hS)).1) (rot_transpose (hF T (hG hT)).1)
        (v := cv (a 0)) (w := cv (a 1)) ?_ (eq 0 hST.1) (eq 1 hST.2)
      rw [cv_cross, cv_dot]
      exact Complex.ofReal_ne_zero.2 (self_ne (ha 0 1 (by decide)))
    simpa using this
  rcases F.eq_empty_or_nonempty with rfl | ⟨R, hR⟩
  · simp
  have s1 := Finset.card_filter_add_card_filter_not (s := F) (fun S => Rel R S)
  have c1 := four R hR (F.filter (fun S => Rel R S)) (Finset.filter_subset _ _)
    (fun S hS => (Finset.mem_filter.1 hS).2)
  have c2 : (F.filter (fun S => ¬Rel R S)).card ≤ 4 := by
    rcases (F.filter (fun S => ¬Rel R S)).eq_empty_or_nonempty with e | ⟨S, hS⟩
    · rw [e]; simp
    have hS' := Finset.mem_filter.1 hS
    refine four S hS'.1 _ (Finset.filter_subset _ _) fun T hT => ?_
    have hT' := Finset.mem_filter.1 hT
    have cr : ∀ i j, i ≠ j → cv (b i) ⨯₃ cv (b j) ≠ 0 := fun i j hij => by
      rw [cv_cross]; exact cv_ne (hb i j hij)
    rcases at_most_two_field (w := fun i => cv (b i)) two_ne_zero
      (by rw [cv_cross, cv_dot]; exact Complex.ofReal_ne_zero.2 (self_ne (hb 0 1 (by decide))))
      (cr 0 2 (by decide)) (cr 1 2 (by decide)) (pl R hR) (pl S hS'.1) (pl T hT'.1) with e | e | e
    · exact (hS'.2 e).elim
    · exact (hT'.2 e).elim
    · exact e
  omega

/-- **At most eight, over the complex numbers**: the pieces are real, the rotation matrix may be
complex. -/
theorem eight_complex {a b : Fin 3 → Fin 3 → ℝ} (ha : ∀ i j, i ≠ j → Different (a i) (a j))
    (hb : ∀ i j, i ≠ j → Different (b i) (b j)) : (CContacts a b).encard ≤ 8 := by
  have fin : ∀ F : Finset (Matrix (Fin 3) (Fin 3) ℂ), (∀ R ∈ F, R ∈ CContacts a b) → F.card ≤ 8 := by
    intro F hF
    by_cases h : ∀ i j, i ≠ j → a i ⬝ᵥ a j = 0
    · exact base_case (fun i j hij => (ha i j hij).cross) (fun i j hij => (hb i j hij).cross) h F hF
    · push Not at h
      obtain ⟨i, j, hij, h⟩ := h
      obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin 3), σ 0 = i ∧ σ 1 = j := by
        clear h; revert i j; decide
      exact oblique (a := a ∘ σ) (b := b ∘ σ) (fun i j hij => (ha _ _ (σ.injective.ne hij)).cross)
        (fun i j hij => (hb _ _ (σ.injective.ne hij)).cross) h F
        (fun R hR => ⟨(hF R hR).1, fun i => (hF R hR).2 (σ i)⟩)
  by_contra H
  push Not at H
  have H' : ((9 : ℕ) : ℕ∞) ≤ _ := Order.add_one_le_of_lt H
  obtain ⟨t, ht, ht9⟩ := Set.exists_subset_encard_eq H'
  have tf : t.Finite := Set.finite_of_encard_eq_coe ht9
  have := fin tf.toFinset (fun R hR => ht (tf.mem_toFinset.1 hR))
  rw [tf.encard_eq_coe_toFinset_card] at ht9
  have : tf.toFinset.card = 9 := by exact_mod_cast ht9
  omega

/-- **At most eight relative rotations.**  `a 0, a 1, a 2` lie on three different rays, and so do
`b 0, b 1, b 2`.  Then at most eight rotations `R` satisfy `a i ⟂ R (b i)` for `i = 0, 1, 2`.
No other hypothesis: rays of the two pieces may coincide after the rotation. -/
theorem eight {a b : Fin 3 → Fin 3 → ℝ} (ha : ∀ i j, i ≠ j → Different (a i) (a j))
    (hb : ∀ i j, i ≠ j → Different (b i) (b j)) : (Contacts a b).encard ≤ 8 := by
  refine le_trans ?_ (eight_complex ha hb)
  rw [← Set.InjOn.encard_image (f := cm) (s := Contacts a b) (fun R _ S _ h => cm_inj h)]
  refine Set.encard_le_encard ?_
  rintro _ ⟨R, ⟨hR, hc⟩, rfl⟩
  exact ⟨cm_rot hR, fun i => by rw [cv_mul, cv_dot, hc i, Complex.ofReal_zero]⟩

end ThreeContacts
