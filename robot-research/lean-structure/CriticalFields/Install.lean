import CriticalFields.Turn

/-! # Installing the pieces in space (049c, section 3) -/

open scoped Matrix

namespace CriticalFields

theorem Avoid.symm {x a : R3} (h : Avoid x a) : Avoid a x :=
  ⟨by rw [dotProduct_comm]; exact h.1, cross_ne_comm h.2⟩

variable {W W₁ W₂ S S₁ S₂ : Type}

/-- The vectors `x` are a good position of the piece `G` with pole `o`: the pole at `p`, right angles
exactly at the pairs of `G`, different lines, coordinates in `K`, all rays but the pole neither
orthogonal nor equal to the lines in `A`; and `p` and the parameters `s` come back from the ratios. -/
structure Placed (G : SimpleGraph W) (o : W) (K : Subfield ℝ) (s : S → ℝ) (p : R3) (A : Finset R3)
    (x : W → R3) : Prop where
  pole : x o = p
  cross : ∀ v w, v ≠ w → x v ⨯₃ x w ≠ 0
  orth : ∀ v w, v ≠ w → (x v ⬝ᵥ x w = 0 ↔ G.Adj v w)
  coord : ∀ v, In K (x v)
  avoid : ∀ v, v ≠ o → ∀ a ∈ A, Avoid (x v) a
  back : ∀ F : Subfield ℝ, (∀ v i j, x v i / x v j ∈ F) → In F p ∧ ∀ i, s i ∈ F

/-- The piece can be placed with any unit pole, any parameters, off any finite set of lines. -/
def Installs (S : Type) (G : SimpleGraph W) (o : W) : Prop :=
  ∀ (K : Subfield ℝ) (s : S → ℝ) (p : R3) (A : Finset R3), (∀ i, s i ∈ K) → In K p → p ⬝ᵥ p = 1 →
    (∀ a ∈ A, p ⨯₃ a ≠ 0) → ∃ x, Placed G o K s p A x

/-! ### What the ratios give -/

/-- Entries of the projector from ratios. -/
theorem outer_mem {F : Subfield ℝ} {y : R3} (h : ∀ i j, y i / y j ∈ F) (i j : Fin 3) :
    y i * y j / (y ⬝ᵥ y) ∈ F := by
  by_cases hj : y j = 0
  · rw [hj, mul_zero, zero_div]; exact F.zero_mem
  have e : y i * y j / (y ⬝ᵥ y) = (y i / y j) / ((y 0 / y j) ^ 2 + (y 1 / y j) ^ 2 + (y 2 / y j) ^ 2) := by
    simp only [dotProduct, Fin.sum_univ_three]
    have : (y 0 / y j) ^ 2 + (y 1 / y j) ^ 2 + (y 2 / y j) ^ 2
        = (y 0 * y 0 + y 1 * y 1 + y 2 * y 2) / y j ^ 2 := by field_simp
    rw [this, div_div_div_eq, div_eq_div_iff_comm]
    by_cases h0 : y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = 0
    · simp [h0]
    · field_simp
  rw [e]
  exact F.div_mem (h i j) (F.add_mem (F.add_mem (F.pow_mem (h 0 j) 2) (F.pow_mem (h 1 j) 2))
    (F.pow_mem (h 2 j) 2))

/-- From the rays `p`, `p + v`, `p - v` the products `p i * v j`. -/
theorem outer_pair {F : Subfield ℝ} {p v : R3} (h : ON p v) (h0 : ∀ i j, p i / p j ∈ F)
    (h1 : ∀ i j, (p + v) i / (p + v) j ∈ F) (h2 : ∀ i j, (p - v) i / (p - v) j ∈ F) (i j : Fin 3) :
    p i * v j ∈ F := by
  have e1 : (p + v) ⬝ᵥ (p + v) = 2 := by
    simp only [add_dotProduct, dotProduct_add, h.pp, h.vv, h.pv, h.vp]; norm_num
  have e2 : (p - v) ⬝ᵥ (p - v) = 2 := by
    simp only [sub_dotProduct, dotProduct_sub, h.pp, h.vv, h.pv, h.vp]; norm_num
  have a0 : ∀ i j, p i * p j ∈ F := fun i j => by simpa [h.pp] using outer_mem h0 i j
  have m : ∀ i j, p i * v j + v i * p j ∈ F := by
    intro i j
    have := F.sub_mem (outer_mem h1 i j) (outer_mem h2 i j)
    rw [e1, e2] at this
    convert this using 1
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have : p i * v j = ∑ k, p i * p k * (p k * v j + v k * p j) := by
    have a := h.pp; have b := h.pv
    simp only [dotProduct, Fin.sum_univ_three] at a b ⊢
    linear_combination (-p i * v j) * a - p i * p j * b
  rw [this]
  exact F.sum_mem fun k _ => F.mul_mem (a0 i k) (m k j)

/-- **From the five rays `p`, `p ± v`, `p ± w` the whole frame `p, v, w` comes back**, signs included. -/
theorem frame_back {F : Subfield ℝ} {p v : R3} (h : ON p v) (h0 : ∀ i j, p i / p j ∈ F)
    (h1 : ∀ i j, (p + v) i / (p + v) j ∈ F) (h2 : ∀ i j, (p - v) i / (p - v) j ∈ F)
    (h3 : ∀ i j, (p + p ⨯₃ v) i / (p + p ⨯₃ v) j ∈ F)
    (h4 : ∀ i j, (p - p ⨯₃ v) i / (p - p ⨯₃ v) j ∈ F) : In F p ∧ In F v := by
  have a := outer_pair h h0 h1 h2
  have b := outer_pair h.right h0 h3 h4
  have c : ∀ i j, v i * (p ⨯₃ v) j ∈ F := by
    intro i j
    have : v i * (p ⨯₃ v) j = ∑ k, (p k * v i) * (p k * (p ⨯₃ v) j) := by
      have a := h.pp
      simp only [dotProduct, Fin.sum_univ_three] at a ⊢
      linear_combination (-v i * (p ⨯₃ v) j) * a
    rw [this]; exact F.sum_mem fun k _ => F.mul_mem (a k i) (b k j)
  constructor
  · intro i
    rw [← h.cross_v, cross_apply v]
    fin_cases i <;> exact F.sub_mem (c _ _) (c _ _)
  · intro i
    rw [← h.cross_p, cross_apply (p ⨯₃ v)]
    fin_cases i <;> (refine F.sub_mem ?_ ?_ <;> rw [mul_comm] <;> exact b _ _)

/-! ### The leaf -/

/-- The 25 rays with real coordinates. -/
def leafR (v : Fin 25) : R3 := fun i => (leaf v i : ℝ)

theorem leafR_cross {v w : Fin 25} (h : v ≠ w) : leafR v ⨯₃ leafR w ≠ 0 := by
  intro e
  refine leaf_cross v w h ?_
  ext i
  have := congrFun e i
  rw [cross_apply] at this ⊢
  simp only [leafR] at this
  fin_cases i <;> (simp at this ⊢; exact_mod_cast this)

theorem leafR_orth {v w : Fin 25} (h : v ≠ w) : leafR v ⬝ᵥ leafR w = 0 ↔ leafG.Adj v w := by
  have : leafR v ⬝ᵥ leafR w = (idot (leaf v) (leaf w) : ℝ) := by
    simp [leafR, idot, dotProduct, Fin.sum_univ_three]
  rw [this]
  exact ⟨fun e => ⟨h, by exact_mod_cast e⟩, fun e => by exact_mod_cast e.2⟩

theorem leaf_installs : Installs Unit leafG 16 := by
  classical
  intro K s p A hs hp hp1 hA
  obtain ⟨q, hq, hqF⟩ := exists_frame hp1
  obtain ⟨m, hm⟩ := exists_turn hq (s ()) ((Finset.univ.erase 16).image leafR) A (by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
    rcases leaf_moves v (Finset.ne_of_mem_erase hv) with h | h
    · left; simpa [leafR] using h
    · right; simpa [leafR] using h) hA
  have hv := hq.rot (s () + m)
  refine ⟨fun v => pt p (rot p q (s () + m)) (leafR v), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [pt, leafR, leaf_pole]
  · intro v w h; rw [Ne, pt_cross hv]; exact leafR_cross h
  · intro v w h; rw [pt_dot hv]; exact leafR_orth h
  · intro v
    exact pt_in hp (rot_in hp (hqF K hp) (K.add_mem (hs ()) (natCast_mem K m))) fun i => intCast_mem K _
  · intro v hv a ha
    exact hm _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hv, Finset.mem_univ _⟩)) a ha
  · intro F hF
    set v := rot p q (s () + m)
    have key : ∀ (k : Fin 25) (y : R3), pt p v (leafR k) = y → ∀ i j, y i / y j ∈ F :=
      fun k y e i j => by rw [← e]; exact hF k i j
    obtain ⟨a, b⟩ := frame_back hv (key 16 _ (by simp [pt, leafR, leaf_pole]))
      (key 20 _ (by simp [pt, leafR, leaf])) (key 12 _ (by simp [pt, leafR, leaf, sub_eq_add_neg]))
      (key 17 _ (by simp [pt, leafR, leaf])) (key 15 _ (by simp [pt, leafR, leaf, sub_eq_add_neg]))
    refine ⟨a, fun _ => ?_⟩
    have := F.sub_mem (rot_param hq a (hqF F a) b) (natCast_mem F m)
    rwa [add_sub_cancel_right] at this

/-! ### Two pieces -/

theorem join_installs [Fintype W₁] {G₁ : SimpleGraph W₁} {o₁ : W₁} {G₂ : SimpleGraph W₂} {o₂ : W₂}
    (H₁ : Installs S₁ G₁ o₁) (H₂ : Installs S₂ G₂ o₂) :
    Installs (S₁ ⊕ S₂ ⊕ Fin 2) (join G₁ o₁ G₂ o₂) (.inr (.inr 2)) := by
  classical
  intro K s p A hs hp hp1 hA
  -- the new base `a, b, p`
  obtain ⟨q, hq, hqF⟩ := exists_frame hp1
  obtain ⟨m₁, h₁⟩ := exists_turn hq (s (.inr (.inr 0))) {![0, 1, 0], ![0, 0, 1]} A (by simp) hA
  set a := rot p q (s (.inr (.inr 0)) + m₁) with ha
  have pa : ON p a := hq.rot _
  set b := p ⨯₃ a with hb
  have pb : ON p b := pa.right
  have ab : ON a b := pa.right'
  have aA : ∀ c ∈ A, Avoid a c := fun c hc => by simpa [pt] using h₁ ![0, 1, 0] (by simp) c hc
  have bA : ∀ c ∈ A, Avoid b c := fun c hc => by simpa [pt] using h₁ ![0, 0, 1] (by simp) c hc
  have aK : In K a := rot_in hp (hqF K hp) (K.add_mem (hs _) (natCast_mem K _))
  have bK : In K b := hp.cross aK
  -- the pole `x` of the first piece, at a rational angle
  obtain ⟨m₂, h₂⟩ := exists_turn pa.symm 0 {![0, 1, 0]} (A ∪ {p, b}) (by simp) (by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hc | rfl | rfl
    · exact (aA c hc).2
    · exact pa.symm.cross_ne
    · exact ab.cross_ne)
  set x := rot a p (0 + m₂) with hx
  have ax : ON a x := pa.symm.rot _
  have xA : ∀ c ∈ A ∪ {p, b}, Avoid x c := fun c hc => by simpa [pt] using h₂ ![0, 1, 0] (by simp) c hc
  have xp : Avoid x p := xA p (by simp)
  have xb : Avoid x b := xA b (by simp)
  have xK : In K x := rot_in aK hp (K.add_mem K.zero_mem (natCast_mem K _))
  -- the pole `y` of the second piece
  obtain ⟨m₃, h₃⟩ := exists_turn pb.symm (s (.inr (.inr 1))) {![0, 1, 0]} (A ∪ {p, a, x}) (by simp) (by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hc | rfl | rfl | rfl
    · exact (bA c hc).2
    · exact pb.symm.cross_ne
    · exact ab.symm.cross_ne
    · exact xb.symm.2)
  set y := rot b p (s (.inr (.inr 1)) + m₃) with hy
  have yb : ON b y := pb.symm.rot _
  have yA : ∀ c ∈ A ∪ {p, a, x}, Avoid y c := fun c hc => by simpa [pt] using h₃ ![0, 1, 0] (by simp) c hc
  have yp : Avoid y p := yA p (by simp)
  have ya : Avoid y a := yA a (by simp)
  have yx : Avoid y x := yA x (by simp)
  have yK : In K y := rot_in bK hp (K.add_mem (hs _) (natCast_mem K _))
  -- the two pieces
  obtain ⟨x₁, P₁⟩ := H₁ K (fun i => s (.inl i)) x (A ∪ {p, a, b, y}) (fun i => hs _) xK ax.vv (by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with hc | rfl | rfl | rfl | rfl
    · exact (xA c (by simp [hc])).2
    · exact xp.2
    · exact ax.symm.cross_ne
    · exact xb.2
    · exact yx.symm.2)
  have y1 : ∀ v, Avoid y (x₁ v) := fun v => by
    by_cases h : v = o₁
    · rw [h, P₁.pole]; exact yx
    · exact (P₁.avoid v h y (by simp)).symm
  obtain ⟨x₂, P₂⟩ := H₂ K (fun i => s (.inr (.inl i))) y (A ∪ {p, a, b} ∪ Finset.univ.image x₁)
    (fun i => hs _) yK yb.vv (by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hc
    rcases hc with (hc | rfl | rfl | rfl) | ⟨v, rfl⟩
    · exact (yA c (by simp [hc])).2
    · exact yp.2
    · exact ya.2
    · exact yb.symm.cross_ne
    · exact (y1 v).2)
  have c12 : ∀ v w, Avoid (x₂ w) (x₁ v) := fun v w => by
    by_cases h : w = o₂
    · rw [h, P₂.pole]; exact y1 v
    · exact P₂.avoid w h _ (by simp)
  set d : Fin 3 → R3 := ![a, b, p] with hd
  have c1 : ∀ v i, x₁ v ⨯₃ d i ≠ 0 ∧ (x₁ v ⬝ᵥ d i = 0 ↔ v = o₁ ∧ i = 0) := by
    intro v i
    by_cases h : v = o₁
    · rw [h, P₁.pole]
      fin_cases i
      · exact ⟨ax.symm.cross_ne, by simp [d, ax.vp]⟩
      · exact ⟨xb.2, by simpa [d] using xb.1⟩
      · exact ⟨xp.2, by simpa [d] using xp.1⟩
    · have := P₁.avoid v h (d i) (by fin_cases i <;> simp [d])
      exact ⟨this.2, iff_of_false this.1 fun e => h e.1⟩
  have c2 : ∀ v i, x₂ v ⨯₃ d i ≠ 0 ∧ (x₂ v ⬝ᵥ d i = 0 ↔ v = o₂ ∧ i = 1) := by
    intro v i
    by_cases h : v = o₂
    · rw [h, P₂.pole]
      fin_cases i
      · exact ⟨ya.2, by simpa [d] using ya.1⟩
      · exact ⟨yb.symm.cross_ne, by simp [d, yb.vp]⟩
      · exact ⟨yp.2, by simpa [d] using yp.1⟩
    · have := P₂.avoid v h (d i) (by fin_cases i <;> simp [d])
      exact ⟨this.2, iff_of_false this.1 fun e => h e.1⟩
  have dd : ∀ i j, i ≠ j → d i ⨯₃ d j ≠ 0 ∧ d i ⬝ᵥ d j = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact ⟨ab.cross_ne, ab.pv⟩
      | exact ⟨ab.symm.cross_ne, ab.vp⟩
      | exact ⟨pa.cross_ne, pa.pv⟩
      | exact ⟨pa.symm.cross_ne, pa.vp⟩
      | exact ⟨pb.cross_ne, pb.pv⟩
      | exact ⟨pb.symm.cross_ne, pb.vp⟩
  refine ⟨Sum.elim x₁ (Sum.elim x₂ d), ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (v | v | v) (w | w | w) h
    · exact P₁.cross v w fun e => h (e ▸ rfl)
    · exact (c12 v w).symm.2
    · exact (c1 v w).1
    · exact (c12 w v).2
    · exact P₂.cross v w fun e => h (e ▸ rfl)
    · exact (c2 v w).1
    · exact cross_ne_comm (c1 w v).1
    · exact cross_ne_comm (c2 w v).1
    · exact (dd v w fun e => h (e ▸ rfl)).1
  · rintro (v | v | v) (w | w | w) h
    · exact P₁.orth v w fun e => h (e ▸ rfl)
    · exact iff_of_false (c12 v w).symm.1 id
    · exact (c1 v w).2
    · exact iff_of_false (c12 w v).1 id
    · exact P₂.orth v w fun e => h (e ▸ rfl)
    · exact (c2 v w).2
    · show d v ⬝ᵥ x₁ w = 0 ↔ _
      rw [dotProduct_comm]; exact (c1 w v).2
    · show d v ⬝ᵥ x₂ w = 0 ↔ _
      rw [dotProduct_comm]; exact (c2 w v).2
    · have h' : v ≠ w := fun e => h (e ▸ rfl)
      exact iff_of_true (dd v w h').2 h'
  · rintro (v | v | v)
    · exact P₁.coord v
    · exact P₂.coord v
    · fin_cases v
      · exact aK
      · exact bK
      · exact hp
  · rintro (v | v | v) h c hc
    · by_cases hv : v = o₁
      · subst hv
        show Avoid (x₁ v) c
        rw [P₁.pole]; exact xA c (by simp [hc])
      · exact P₁.avoid v hv c (by simp [hc])
    · by_cases hv : v = o₂
      · subst hv
        show Avoid (x₂ v) c
        rw [P₂.pole]; exact yA c (by simp [hc])
      · exact P₂.avoid v hv c (by simp [hc])
    · fin_cases v
      · exact aA c hc
      · exact bA c hc
      · exact absurd rfl h
  · intro F hF
    obtain ⟨xF, s1⟩ := P₁.back F fun v => hF (.inl v)
    obtain ⟨yF, s2⟩ := P₂.back F fun v => hF (.inr (.inl v))
    have m2 : (0 + m₂ : ℝ) ∈ F := F.add_mem F.zero_mem (natCast_mem F _)
    -- `p`, from its projector applied to `x`
    have cne : Co (0 + m₂) ≠ 0 := by rw [← rot_dot_q pa.symm]; exact xp.1
    have pF : In F p := by
      intro i
      have o : ∀ i j, p i * p j ∈ F := fun i j => by
        simpa [hp1] using outer_mem (y := p) (hF (.inr (.inr 2))) i j
      have e : p i = (∑ k, p i * p k * x k) / Co (0 + m₂) := by
        rw [eq_div_iff cne, ← rot_dot_q pa.symm, ← hx]
        simp only [dotProduct, Fin.sum_univ_three]; ring
      rw [e]; exact F.div_mem (F.sum_mem fun k _ => F.mul_mem (o i k) (xF k)) (Co_mem m2)
    -- `a` and `b`
    have sne : Si (0 + m₂) ≠ 0 := by
      intro e
      apply xb.1
      rw [hx, rot, e, zero_smul, add_zero, smul_dotProduct, pb.pv, smul_zero]
    have apF : In F (a ⨯₃ p) := by
      have : a ⨯₃ p = (Si (0 + m₂))⁻¹ • (x - Co (0 + m₂) • p) := by
        rw [hx, rot, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ sne, one_smul]
      rw [this]; exact (xF.sub (pF.smul (Co_mem m2))).smul (F.inv_mem (Si_mem m2))
    have aF : In F a := by rw [← pa.symm.cross_v]; exact pF.cross apF
    refine ⟨pF, ?_⟩
    rintro (i | i | i)
    · exact s1 i
    · exact s2 i
    · fin_cases i
      · have := F.sub_mem (rot_param hq pF (hqF F pF) aF) (natCast_mem F m₁)
        rwa [add_sub_cancel_right] at this
      · have := F.sub_mem (rot_param pb.symm (pF.cross aF) pF yF) (natCast_mem F m₃)
        rwa [add_sub_cancel_right] at this

end CriticalFields
