import SmallestTwoFailures.Families

/-!
# Ninety families (049zzj, section 3)

An orthogonal map between two families takes the 26 rays of degree at least three to such rays.  The coordinate frames of the two copies are the only bases of these rays with a further one at equal angles to all
three members (`frame`).  So, after the half turn `R` if necessary, the map permutes the axes with signs, and of these maps only `1` and `-1` are possible (`rigid`).
-/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy

namespace SmallestTwoFailures

variable {g : E ≃ₗᵢ[ℝ] E} {s s' : Bool} {c c' : Fin 4 → Fin 3} {L L' : List Vec}

/-! ### Maps between lists of coordinates -/

/-- `g` takes the line of `v` to the line of `w`. -/
def To (g : E ≃ₗᵢ[ℝ] E) (v w : Vec) : Prop := ∃ r : ℝ, r ≠ 0 ∧ g (vec v) = r • vec w

theorem to_of_pt {v w : Vec} (hv : Good v) (hw : Good w) (h : pt g v = pt (.refl ℝ E) w) : To g v w := by
  obtain ⟨a, a0, e1⟩ := rep_pt (U := g) hv
  obtain ⟨b, b0, e2⟩ := rep_pt (U := .refl ℝ E) hw
  refine ⟨a⁻¹ * b, mul_ne_zero (inv_ne_zero a0) b0, ?_⟩
  rw [h, e2] at e1
  rw [mul_smul]
  have e1 : b • vec w = a • g (vec v) := e1
  rw [e1, smul_smul, inv_mul_cancel₀ a0, one_smul]

theorem to_of_cross {v w : Vec} (hv : Good v) (hw : Good w) (h : cross v w = zero3) : To (.refl ℝ E) v w := to_of_pt hv hw ((pt_eq hv hw).2 h)

theorem To.cross {v w : Vec} (hv : Good v) (hw : Good w) (h : To (.refl ℝ E) v w) : cross v w = zero3 := by
  obtain ⟨r, r0, e⟩ := h; exact (pt_eq hv hw).1 (pt_of_smul hv hw r0 e)

theorem To.trans {h : E ≃ₗᵢ[ℝ] E} {u v w : Vec} (h1 : To g u v) (h2 : To h v w) : To (g.trans h) u w := by
  obtain ⟨a, a0, e1⟩ := h1; obtain ⟨b, b0, e2⟩ := h2
  exact ⟨a * b, mul_ne_zero a0 b0, by rw [LinearIsometryEquiv.trans_apply, e1, map_smul, e2, smul_smul]⟩

theorem To.symm {v w : Vec} (h : To g v w) : To g.symm w v := by
  obtain ⟨a, a0, e⟩ := h
  exact ⟨a⁻¹, inv_ne_zero a0, by rw [← g.symm_apply_apply (vec v), e, map_smul, smul_smul, inv_mul_cancel₀ a0, one_smul]⟩

theorem to_halfTurn (v : Vec) : To (halfTurn s) v (turned s v) := by
  have n0 : (dot (axis s) (axis s)).val ≠ 0 := fun e => axis_good (Num.val_eq_zero.1 e)
  exact ⟨_, inv_ne_zero n0, by rw [vec_turned, smul_smul, inv_mul_cancel₀ n0, one_smul]⟩

theorem to_dot {v w v' w' : Vec} {r r' : ℝ} (h : g (vec v) = r • vec w) (h' : g (vec v') = r' • vec w') : (dot v v').val = r * r' * (dot w w').val := by
  rw [← inner_vec, ← g.inner_map_map, h, h', inner_smul_left, inner_smul_right, inner_vec]; simp [mul_assoc]

theorem To.orth {v w v' w' : Vec} (h : To g v w) (h' : To g v' w') (o : dot v v' = zeroN) : dot w w' = zeroN := by
  obtain ⟨r, r0, e⟩ := h; obtain ⟨r', r0', e'⟩ := h'
  have := to_dot e e'
  rw [Num.val_eq_zero.2 o] at this
  exact Num.val_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero r0 r0'))

theorem tilt_val (v w : Vec) : (tilt v w).val = 3 * (dot v w).val ^ 2 - (dot v v).val * (dot w w).val := by
  simp only [tilt, Num.val_sub, Num.val_add, Num.val_mul]; ring

theorem To.tilt {v w v' w' : Vec} (h : To g v w) (h' : To g v' w') (o : tilt v v' = zeroN) : tilt w w' = zeroN := by
  obtain ⟨r, r0, e⟩ := h; obtain ⟨r', r0', e'⟩ := h'
  have k := Num.val_eq_zero.2 o
  rw [tilt_val, to_dot e e', to_dot e e, to_dot e' e'] at k
  refine Num.val_eq_zero.1 ?_
  rw [tilt_val]
  have : (r * r') ^ 2 * (3 * (dot w w').val ^ 2 - (dot w w).val * (dot w' w').val) = 0 := by rw [← k]; ring
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 (mul_ne_zero r0 r0'))

/-- Every line of the first list goes to a line of the second. -/
def Sends (g : E ≃ₗᵢ[ℝ] E) (L L' : List Vec) : Prop := ∀ v ∈ L, ∃ w ∈ L', To g v w

theorem sends_of_rays (h1 : ∀ v ∈ L, Good v) (h2 : ∀ v ∈ L', Good v) (h : rays g L ⊆ rays (.refl ℝ E) L') : Sends g L L' := fun v hv => by
  obtain ⟨w, hw, e⟩ := mem_rays.1 (h (mem_rays.2 ⟨v, hv, rfl⟩)); exact ⟨w, hw, to_of_pt (h1 v hv) (h2 w hw) e.symm⟩

/-! ### The map -/

theorem vec_plus (v w : Vec) : vec (plus v w) = vec v + vec w := by ext i; fin_cases i <;> simp [vec, plus, Num.val_add]
theorem vec_times (n : OneCopy.Num) (w : Vec) : vec (times n w) = n.val • vec w := by ext i; fin_cases i <;> simp [vec, times, Num.val_mul]
theorem vec_ax (v : Vec) : vec v = v.1.val • vec (ax 0) + v.2.1.val • vec (ax 1) + v.2.2.val • vec (ax 2) := by ext i; fin_cases i <;> simp [vec, ax, whole, Num.val]

/-- **A map that takes the axes to axes, and the 26 rays to such rays, is `1` or `-1`.** -/
theorem of_axes (h : Sends g (UT s) (UT s')) (k : ∀ i, ∃ j, To g (ax i) (ax j)) : s = s' ∧ ∀ v, To g v v := by
  choose a r r0 e using k
  have one : ∀ i, (dot (ax i) (ax i)).val = 1 := fun i => by fin_cases i <;> simp [dot, ax, whole, Num.val, OneCopy.Num.add, OneCopy.Num.mul]
  have ne : ∀ i j, i ≠ j → a i ≠ a j := fun i j ij q => by
    have := to_dot (e i) (e j)
    rw [Num.val_eq_zero.2 (ax_orth i j ij), q, one, mul_one] at this
    exact mul_ne_zero (r0 i) (r0 j) this.symm
  have sq : ∀ i, ∃ b, r i = (sgn b).val := fun i => by
    have := to_dot (e i) (e i)
    rw [one, one, mul_one] at this
    rcases mul_self_eq_one_iff.1 this.symm with q | q
    · exact ⟨true, by rw [q]; simp [sgn, Num.val]⟩
    · exact ⟨false, by rw [q]; simp [sgn, Num.val]⟩
  choose b hb using sq
  have gm : ∀ v, g (vec v) = vec (mono a b v) := fun v => by
    rw [vec_ax v]; simp only [map_add, map_smul, e, hb, mono, vec_plus, vec_times, Num.val_mul, smul_smul]
  obtain ⟨es, ea, e1, e2⟩ := rigid s s' a (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide)) b fun v hv => by
    obtain ⟨w, hw, q⟩ := h v hv
    obtain ⟨r, r0, q⟩ := q
    have gd : Good (mono a b v) := fun z => vec_ne (good_UT hv) (g.map_eq_zero_iff.1 (by
      rw [gm]
      have := Num.val_eq_zero.2 z
      rwa [← inner_vec, inner_self_eq_zero] at this))
    exact ⟨w, hw, To.cross gd (good_UT hw) ⟨r, r0, by rw [← q, gm]; rfl⟩⟩
  refine ⟨es, fun v => ⟨r 0, r0 0, ?_⟩⟩
  have h1 : r 1 = r 0 := by rw [hb, hb, e1]
  have h2 : r 2 = r 0 := by rw [hb, hb, e2]
  rw [vec_ax v]; simp only [map_add, map_smul, e, ea, h1, h2, smul_add, smul_smul, mul_comm]

/-- **The symmetries of the two copies.** -/
theorem two_maps (h : Sends g (UT s) (UT s')) : s = s' ∧ ((∀ v, To g v v) ∨ ∀ v, To (g.trans (halfTurn s')) v v) := by
  choose a a1 a2 using fun i => h _ (ax_mem s i)
  obtain ⟨w, hw, k⟩ := h _ (diag_mem s)
  have o : ∀ i j, i ≠ j → dot (a i) (a j) = zeroN := fun i j ij => (a2 i).orth (a2 j) (ax_orth i j ij)
  have q : ∀ i, tilt (a i) w = zeroN := fun i => (a2 i).tilt k (ax_tilt i)
  rcases frame s' _ (a1 0) _ (a1 1) (o 0 1 (by decide)) _ (a1 2) (o 0 2 (by decide)) (o 1 2 (by decide)) w hw ⟨q 0, q 1, q 2⟩ with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have : ∀ i, ∃ j, a i = ax j := fun i => by fin_cases i <;> assumption
    obtain ⟨e, r⟩ := of_axes h fun i => (this i).imp fun j e => by rw [← e]; exact a2 i
    exact ⟨e, Or.inl r⟩
  · have : ∀ i, ∃ j, a i = turned s' (ax j) := fun i => by fin_cases i <;> assumption
    obtain ⟨e, r⟩ := of_axes (g := g.trans (halfTurn s')) (s := s) (s' := s') (fun v hv => by
      obtain ⟨u, hu, m⟩ := h v hv
      obtain ⟨g1, z, hz, m'⟩ := turned_UT s' u hu
      exact ⟨z, hz, (m.trans (to_halfTurn u)).trans (to_of_cross g1 (good_UT hz) m')⟩) fun i => by
        obtain ⟨j, e⟩ := this i
        obtain ⟨g1, m'⟩ := turned_twice s' j
        exact ⟨j, ((e ▸ a2 i).trans (to_halfTurn _)).trans (to_of_cross g1 (good_UT (ax_mem s' j)) m')⟩
    exact ⟨e, Or.inr r⟩

/-! ### The families -/

theorem degTwo_family : degTwo (rays g (family s c)) = rays g (newL s c) := by
  refine (Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_).symm
  · obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp; obtain ⟨i, rfl⟩ := mem_newL.1 hv
    exact Finset.mem_filter.2 ⟨mem_rays.2 ⟨_, List.mem_append_right _ hv, rfl⟩, degree_new i⟩
  · rw [(families g s c).2.2.2.2.2.1, card_rays (fun _ => good_newL) newL_apart]; rfl

theorem old_family : rays g (family s c) \ degTwo (rays g (family s c)) = rays g (UT s) := by
  ext p; rw [Finset.mem_sdiff, degTwo_family, family_eq, rays_append, Finset.mem_union]
  refine ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, fun k => ?_⟩⟩
  have := degree_UT (g := g) (s := s) (v := (mem_rays.1 h).choose) (mem_rays.1 h).choose_spec.1
  obtain ⟨v, hv, rfl⟩ := mem_rays.1 k; obtain ⟨i, rfl⟩ := mem_newL.1 hv
  obtain ⟨w, hw, e⟩ := mem_rays.1 h
  exact cand_new s i _ w hw ((pt_eq (good_UT hw) (good_cand s i _)).1 e)

/-- The exchange of the copies. -/
def swap (c : Fin 4 → Fin 3) : Fin 4 → Fin 3 := ![c 2, c 3, c 0, c 1]
theorem swap_at (c : Fin 4 → Fin 3) (i : Fin 4) : swap c (i + 2) = c i := by fin_cases i <;> rfl

theorem alike_iff (a b : Bool × (Fin 4 → Fin 3)) : Alike a b ↔ a.1 = b.1 ∧ (b.2 = a.2 ∨ b.2 = swap a.2) := by
  obtain ⟨s, c⟩ := a; obtain ⟨s', c'⟩ := b
  constructor
  · rintro ⟨g, h⟩
    simp only at h ⊢
    have h1 : Sends g (UT s) (UT s') := sends_of_rays (fun _ => good_UT) (fun _ => good_UT) (by rw [← old_family (c := c), h, old_family])
    have h2 : Sends g (newL s c) (newL s' c') := sends_of_rays (fun _ => good_newL) (fun _ => good_newL) (by rw [← degTwo_family, h, degTwo_family])
    obtain ⟨rfl, m⟩ := two_maps h1
    refine ⟨rfl, ?_⟩
    have same : ∀ i k, To (.refl ℝ E) (cand s i (c i)) (cand s k (c' k)) → c' i = c i := fun i k t => by
      have : (i, c i) = (k, c' k) := by_contra fun n => cand_apart s _ _ _ _ n (t.cross (good_cand s _ _) (good_cand s _ _))
      obtain ⟨rfl, e⟩ := Prod.mk.injEq .. ▸ this; exact e.symm
    rcases m with m | m
    · refine Or.inl (funext fun i => ?_)
      obtain ⟨w, hw, t⟩ := h2 _ (mem_newL.2 ⟨i, rfl⟩); obtain ⟨k, rfl⟩ := mem_newL.1 hw
      refine same i k ?_
      have := (m (cand s i (c i))).symm.trans t
      rwa [LinearIsometryEquiv.symm_trans_self] at this
    · refine Or.inr (funext fun j => ?_)
      obtain ⟨i, rfl⟩ : ∃ i : Fin 4, j = i + 2 := ⟨j + 2, by revert j; decide⟩
      rw [swap_at]
      obtain ⟨w, hw, t⟩ := h2 _ (mem_newL.2 ⟨i, rfl⟩); obtain ⟨k, rfl⟩ := mem_newL.1 hw
      obtain ⟨g1, z⟩ := turned_cand s k (c' k)
      have t' := (t.trans (to_halfTurn (s := s) _)).trans (to_of_cross g1 (good_cand s _ _) z)
      have := (m (cand s i (c i))).symm.trans t'
      have u : To (.refl ℝ E) (cand s i (c i)) (cand s (k + 2) (c' k)) := by
        obtain ⟨r, r0, e⟩ := this; exact ⟨r, r0, by simpa using e⟩
      have : (i, c i) = (k + 2, c' k) := by_contra fun n => cand_apart s _ _ _ _ n (u.cross (good_cand s _ _) (good_cand s _ _))
      obtain ⟨rfl, e⟩ := Prod.mk.injEq .. ▸ this
      rw [e]; congr 1; clear * -; revert k; decide
  · rintro ⟨e, h⟩
    simp only at e h; subst e
    rcases h with rfl | rfl
    · exact ⟨.refl ℝ E, rfl⟩
    · refine ⟨(halfTurn s).trans (.refl ℝ E), Finset.eq_of_subset_of_card_le (fun p hp => ?_) (by rw [(families _ s _).1, (families _ s _).1])⟩
      obtain ⟨v, hv, rfl⟩ := mem_rays.1 hp
      rcases List.mem_append.1 (family_eq ▸ hv) with k | k
      · obtain ⟨g1, z, hz, m⟩ := turned_UT s v k
        rw [pt_halfTurn (good_UT k) g1, (pt_eq g1 (good_UT hz)).2 m]; exact mem_rays.2 ⟨z, List.mem_append_left _ hz, rfl⟩
      · obtain ⟨i, rfl⟩ := mem_newL.1 k
        obtain ⟨g1, m⟩ := turned_cand s i (c i)
        rw [pt_halfTurn (good_cand s _ _) g1, (pt_eq g1 (good_cand s _ _)).2 m]
        exact mem_rays.2 ⟨_, List.mem_append_right _ (mem_newL.2 ⟨i + 2, by simp only [swap_at]⟩), rfl⟩

/-- The same relation, on the choices. -/
def rel : Setoid (Bool × (Fin 4 → Fin 3)) where
  r a b := a.1 = b.1 ∧ (b.2 = a.2 ∨ b.2 = swap a.2)
  iseqv := by
    have ss : ∀ c, swap (swap c) = c := fun c => by funext i; fin_cases i <;> rfl
    refine ⟨fun a => ⟨rfl, Or.inl rfl⟩, fun {a b} h => ⟨h.1.symm, ?_⟩, fun {a b c} h k => ⟨h.1.trans k.1, ?_⟩⟩
    · rcases h.2 with e | e
      exacts [Or.inl e.symm, Or.inr (by rw [e, ss])]
    · rcases h.2 with e | e <;> rcases k.2 with f | f <;> rw [e] at f
      exacts [Or.inl f, Or.inr f, Or.inr f, Or.inl (by rw [f, ss])]

theorem swap_swap (c : Fin 4 → Fin 3) : swap (swap c) = c := by funext i; fin_cases i <;> rfl

/-- 81 choices, 9 of them symmetric: `(81 + 9) / 2` for each sign.  A choice is `((x, y), (z, w))`; its class is the unordered pair of `(x, y)` and `(z, w)`. -/
theorem card_rel : Nat.card (Quotient rel) = 90 := by
  let f : Bool × (Fin 4 → Fin 3) → Bool × Sym2 (Fin 3 × Fin 3) := fun a => (a.1, s((a.2 0, a.2 1), (a.2 2, a.2 3)))
  have key : ∀ a b, rel.r a b ↔ f a = f b := fun ⟨s, c⟩ ⟨s', c'⟩ => by
    simp only [rel, f, Prod.mk.injEq, Sym2.eq_iff]
    refine and_congr_right fun _ => or_congr ⟨fun h => by simp only at h; rw [h]; simp, fun h => ?_⟩ ⟨fun h => by simp only at h; rw [h]; simp [swap], fun h => ?_⟩
    · funext i; fin_cases i; exacts [h.1.1.symm, h.1.2.symm, h.2.1.symm, h.2.2.symm]
    · funext i; fin_cases i; exacts [h.2.1.symm, h.2.2.symm, h.1.1.symm, h.1.2.symm]
  have bij : Function.Bijective (Quotient.lift (s := rel) f fun a b h => (key a b).1 h) := by
    constructor
    · intro x y; induction x using Quotient.ind; induction y using Quotient.ind; exact fun h => Quotient.sound ((key _ _).2 h)
    · rintro ⟨s, p⟩
      induction p using Sym2.ind with
      | _ x y => exact ⟨Quotient.mk rel (s, ![x.1, x.2, y.1, y.2]), rfl⟩
  rw [Nat.card_eq_of_bijective _ bij, Nat.card_eq_fintype_card, Fintype.card_prod, Sym2.card]; rfl

/-- **049zzj, section 3.** -/
theorem ninety : Ninety := by
  have h : Equivalence Alike := by
    have : Alike = fun a b => rel.r a b := by funext a b; exact propext (alike_iff a b)
    rw [this]; exact rel.iseqv
  refine ⟨alike_iff, h, ?_⟩
  have e : (⟨Alike, h⟩ : Setoid (Bool × (Fin 4 → Fin 3))) = rel := Setoid.ext fun a b => alike_iff a b
  rw [e]
  exact card_rel

end SmallestTwoFailures
