import Widening.Main

/-! # Exact extension by projection (064zh) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases Widening

namespace Extension

variable {ι K : Type}

/-- **The product of projections along a word**: for the list `[iₘ, …, i₁]` the vector `P_{iₘ} ⋯ P_{i₁} X`. -/
noncomputable def pr (C : ι → E) : List ι → E → E
  | [], x => x
  | i :: l, x => proj (C i) (pr C l x)

/-- **An available chain**: at every step the projected ray is perpendicular to one leaf of a listed basis at the centre, so that it lies on the other one (`avail_leaf`). -/
def Avail (C : K → E) (a : K → Bool → E) : List K → E → Prop
  | [], _ => True
  | k :: l, x => Avail C a l x ∧ ∃ b, ⟪pr C l x, a k (!b)⟫_ℝ = 0

/-- The listed bases: `C k` the centre, `a k false`, `a k true` the two leaves. -/
def Bases (C : K → E) (a : K → Bool → E) : Prop := ∀ k, IsFrame (C k) (a k false) (a k true)

/-- A selection of one leaf for every listed basis, without a right angle. -/
def Fill (a : K → Bool → E) (s : K → Bool) : Prop := ∀ k k', ⟪a k (s k), a k' (s k')⟫_ℝ ≠ 0

theorem Bases.leaf {C : K → E} {a : K → Bool → E} (B : Bases C a) (k : K) (b : Bool) : ‖a k b‖ = 1 ∧ ⟪C k, a k b⟫_ℝ = 0 ∧ ⟪a k b, a k (!b)⟫_ℝ = 0 := by
  obtain ⟨-, n1, n2, o1, o2, o3⟩ := B k
  cases b
  exacts [⟨n1, o1, o3⟩, ⟨n2, o2, sy o3⟩]

/-- A ray perpendicular to one leaf is projected onto the other one. -/
theorem proj_leaf {C : K → E} {a : K → Bool → E} (B : Bases C a) {k : K} {b : Bool} {x : E} (h : ⟪x, a k (!b)⟫_ℝ = 0) : proj (C k) x = ⟪x, a k b⟫_ℝ • a k b := by
  have r := (B k).repr x
  have : x = ⟪x, C k⟫_ℝ • C k + ⟪x, a k b⟫_ℝ • a k b := by
    cases b
    · change ⟪x, a k true⟫_ℝ = 0 at h; rw [h, zero_smul, add_zero] at r; exact r
    · change ⟪x, a k false⟫_ℝ = 0 at h; rw [h, zero_smul, add_zero] at r; exact r
  unfold proj
  rw [real_inner_comm x (C k)]
  nth_rw 1 [this]; rw [add_sub_cancel_left]

/-- **No projection vanishes.** -/
theorem pr_ne {C : ι → E} (nC : ∀ i, ‖C i‖ = 1) (CC : ∀ i j, ⟪C i, C j⟫_ℝ ≠ 0) {x : E} (hx : ∀ i, proj (C i) x ≠ 0) : ∀ l : List ι, ∀ i, proj (C i) (pr C l x) ≠ 0
  | [], i => hx i
  | j :: l, i => fun h => by
    have ih := pr_ne nC CC hx l j
    change proj (C i) (proj (C j) (pr C l x)) = 0 at h
    have o : ⟪C j, proj (C j) (pr C l x)⟫_ℝ = 0 := by unfold proj; rw [inner_sub_right, real_inner_smul_right, inner_self_one (nC j)]; ring
    generalize proj (C j) (pr C l x) = z at *
    unfold proj at h
    have h := sub_eq_zero.1 h
    rw [h, real_inner_smul_right] at o
    rcases mul_eq_zero.1 o with e | e
    · rw [e, zero_smul] at h; exact ih h
    · exact CC j i e

theorem avail_leaf {C : K → E} {a : K → Bool → E} (B : Bases C a) (CC : ∀ k k', ⟪C k, C k'⟫_ℝ ≠ 0) {x : E} (hx : ∀ k, proj (C k) x ≠ 0) {k : K} {l : List K} {b : Bool}
    (h : ⟪pr C l x, a k (!b)⟫_ℝ = 0) : ∃ c : ℝ, c ≠ 0 ∧ pr C (k :: l) x = c • a k b := by
  have e := proj_leaf B h
  exact ⟨_, fun z => pr_ne (fun k => (B k).1) CC hx l k (by rw [e, z, zero_smul]), e⟩

/-- **The exact criterion (section 1).**  Suppose the stars alone can be filled.  Then they can be filled together with the prescribed rays `S` if and only if no available chain between prescribed rays ends in a zero of
`Y · P_{iₘ} ⋯ P_{i₁} X`. -/
theorem exact {C : K → E} {a : K → Bool → E} (B : Bases C a) (CC : ∀ k k', ⟪C k, C k'⟫_ℝ ≠ 0) {S : Set E} (hS : ∀ X ∈ S, ∀ k, proj (C k) X ≠ 0) (SS : ∀ X ∈ S, ∀ Y ∈ S, ⟪Y, X⟫_ℝ ≠ 0)
    (fill : ∃ s, Fill a s) :
    (∃ s, Fill a s ∧ ∀ X ∈ S, ∀ k, ⟪X, a k (s k)⟫_ℝ ≠ 0) ↔ ∀ X ∈ S, ∀ Y ∈ S, ∀ l : List K, l ≠ [] → Avail C a l X → ⟪Y, pr C l X⟫_ℝ ≠ 0 := by
  classical
  constructor
  · rintro ⟨s, h1, h2⟩ X hX Y hY
    have key : ∀ l k, Avail C a (k :: l) X → ∃ c : ℝ, c ≠ 0 ∧ pr C (k :: l) X = c • a k (s k) := by
      intro l
      induction l with
      | nil =>
        rintro k ⟨-, b, hb⟩
        have e : s k = b := by
          by_contra n
          have : s k = !b := by cases b <;> cases h : s k <;> simp_all
          exact h2 X hX k (by rw [this]; exact hb)
        rw [e]; exact avail_leaf B CC (hS X hX) hb
      | cons k' l ih =>
        rintro k ⟨av, b, hb⟩
        obtain ⟨c, c0, hc⟩ := ih k' av
        have e : s k = b := by
          by_contra n
          have : s k = !b := by cases b <;> cases h : s k <;> simp_all
          rw [hc, real_inner_smul_left] at hb
          exact h1 k' k (by rw [this]; exact (mul_eq_zero.1 hb).resolve_left c0)
        rw [e]; exact avail_leaf B CC (hS X hX) hb
    intro l hl av
    obtain ⟨k, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    obtain ⟨c, c0, hc⟩ := key l k av
    rw [hc, real_inner_smul_right]
    exact mul_ne_zero c0 (h2 Y hY k)
  · intro H
    obtain ⟨s0, h0⟩ := fill
    -- two arrivals are never perpendicular: follow one chain backwards
    have back : ∀ X ∈ S, ∀ Y ∈ S, ∀ l m : List K, Avail C a l X → Avail C a m Y → ⟪pr C m Y, pr C l X⟫_ℝ ≠ 0 := by
      intro X hX Y hY l
      induction l with
      | nil =>
        intro m _ hm h
        by_cases e : m = []
        · subst e; exact SS X hX Y hY h
        · exact H Y hY X hX m e hm (sy h)
      | cons k l ih =>
        rintro m ⟨av, b, hb⟩ hm h
        obtain ⟨c, c0, hc⟩ := avail_leaf B CC (hS X hX) hb
        rw [hc, real_inner_smul_right] at h
        have h := (mul_eq_zero.1 h).resolve_left c0
        have h' : ⟪pr C m Y, a k (!(!b))⟫_ℝ = 0 := by rw [Bool.not_not]; exact h
        obtain ⟨c', c0', hc'⟩ := avail_leaf B CC (hS Y hY) h'
        refine ih (k :: m) av ⟨hm, _, h'⟩ ?_
        rw [hc', real_inner_smul_left, sy hb, mul_zero]
    let T : K → Bool → Prop := fun k b => ∃ X ∈ S, ∃ l, Avail C a l X ∧ ⟪pr C l X, a k (!b)⟫_ℝ = 0
    have TT : ∀ {k b k' b'}, T k b → T k' b' → ⟪a k b, a k' b'⟫_ℝ ≠ 0 := by
      rintro k b k' b' ⟨X, hX, l, av, h⟩ ⟨Y, hY, m, av', h'⟩ e
      obtain ⟨c, -, hc⟩ := avail_leaf B CC (hS X hX) h
      obtain ⟨c', -, hc'⟩ := avail_leaf B CC (hS Y hY) h'
      refine back Y hY X hX (k' :: m) (k :: l) ⟨av', _, h'⟩ ⟨av, _, h⟩ ?_
      rw [hc, hc', real_inner_smul_left, real_inner_smul_right, e]; ring
    have next : ∀ {k b k' b'}, T k b → ⟪a k b, a k' b'⟫_ℝ = 0 → T k' (!b') := by
      rintro k b k' b' ⟨X, hX, l, av, h⟩ e
      obtain ⟨c, -, hc⟩ := avail_leaf B CC (hS X hX) h
      exact ⟨X, hX, k :: l, ⟨av, _, h⟩, by rw [hc, real_inner_smul_left, Bool.not_not, e, mul_zero]⟩
    have both : ∀ {k b}, T k b → ¬T k (!b) := fun {k b} h h' => TT h h' (B.leaf k b).2.2
    obtain ⟨s, hs⟩ : ∃ s : K → Bool, ∀ k, T k (s k) ∨ ((∀ b, ¬T k b) ∧ s k = s0 k) := by
      have : ∀ k, ∃ b, T k b ∨ ((∀ b, ¬T k b) ∧ b = s0 k) := fun k => by
        by_cases h : ∃ b, T k b
        · obtain ⟨b, hb⟩ := h; exact ⟨b, Or.inl hb⟩
        · exact ⟨_, Or.inr ⟨not_exists.1 h, rfl⟩⟩
      choose s hs using this; exact ⟨s, hs⟩
    refine ⟨s, fun k k' e => ?_, fun X hX k e => ?_⟩
    · rcases hs k with h | h <;> rcases hs k' with h' | h'
      · exact TT h h' e
      · exact h'.1 _ (next h e)
      · exact h.1 _ (next h' (sy e))
      · rw [h.2, h'.2] at e; exact h0 _ _ e
    · have t : T k (!(s k)) := ⟨X, hX, [], trivial, by rw [Bool.not_not]; exact e⟩
      rcases hs k with h | h
      exacts [both h t, h.1 _ t]

/-- **A zero of any word gives a finite list of bases that cannot be filled** (end of section 1): one basis for every letter. -/
theorem obstruct {C : ι → E} (nC : ∀ i, ‖C i‖ = 1) (CC : ∀ i j, ⟪C i, C j⟫_ℝ ≠ 0) {X Y : E} (hX : ∀ i, proj (C i) X ≠ 0) {l : List ι} (hl : l ≠ []) (z : ⟪Y, pr C l X⟫_ℝ = 0) :
    ∃ a : Fin l.length → Bool → E, Bases (fun j => C (l.get j)) a ∧ ¬∃ s, Fill a s ∧ (∀ k, ⟪X, a k (s k)⟫_ℝ ≠ 0) ∧ ∀ k, ⟪Y, a k (s k)⟫_ℝ ≠ 0 := by
  have dr : ∀ j : Fin l.length, pr C (l.drop j) X = proj (C (l.get j)) (pr C (l.drop (j + 1)) X) := fun j => by
    rw [List.drop_eq_getElem_cons j.2]; rfl
  have nz0 : ∀ j : Fin l.length, pr C (l.drop j) X ≠ 0 := fun j => by rw [dr]; exact pr_ne nC CC hX _ _
  have o : ∀ j : Fin l.length, ⟪C (l.get j), pr C (l.drop j) X⟫_ℝ = 0 := fun j => by
    rw [dr]; generalize pr C _ X = w; unfold proj; rw [inner_sub_right, real_inner_smul_right, inner_self_one (nC _)]; ring
  let a : Fin l.length → Bool → E := fun j b => bif b then cr (C (l.get j)) (nz (pr C (l.drop j) X)) else nz (pr C (l.drop j) X)
  have B : Bases (fun j => C (l.get j)) a := fun j => frame_cr (nC _) (norm_nz (nz0 j)) (perp_nz (o j))
  have pos : 0 < l.length := List.length_pos_iff.2 hl
  have scale : ∀ (j : Fin l.length) (v : E), ⟪pr C (l.drop j) X, v⟫_ℝ = ‖pr C (l.drop j) X‖ * ⟪a j false, v⟫_ℝ := fun j v => by
    change _ = _ * ⟪nz _, v⟫_ℝ
    unfold nz; rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 (nz0 j)), one_mul]
  refine ⟨a, B, fun ⟨s, h1, h2, h3⟩ => ?_⟩
  -- every basis has to take the arrival
  have all : ∀ n : ℕ, ∀ j : Fin l.length, j.1 + 1 + n = l.length → s j = false := by
    intro n
    induction n with
    | zero =>
      intro j hj
      by_contra e
      have e : s j = true := by simpa using e
      refine h2 j ?_
      rw [e]
      have d := dr j
      have nil : l.drop (j.1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [nil] at d
      have q := (B j).2.2.2.2.2
      have q2 := (B j).2.2.2.2.1
      have := scale j (a j true)
      rw [q, mul_zero] at this
      rw [d] at this
      change ⟪proj _ X, _⟫_ℝ = 0 at this
      unfold proj at this; rw [inner_sub_left, real_inner_smul_left, q2, mul_zero, sub_zero] at this; exact this
    | succ n ih =>
      intro j hj
      have f := ih ⟨j.1 + 1, by omega⟩ (by simp only; omega)
      by_contra e
      have e : s j = true := by simpa using e
      refine h1 ⟨j.1 + 1, by omega⟩ j ?_
      rw [e, f]
      have d := dr j
      have q := (B j).2.2.2.2.2
      have q2 := (B j).2.2.2.2.1
      have := scale j (a j true)
      rw [q, mul_zero, d] at this
      unfold proj at this; rw [inner_sub_left, real_inner_smul_left, q2, mul_zero, sub_zero] at this
      have s2 := scale ⟨j.1 + 1, by omega⟩ (a j true)
      rw [this] at s2
      exact (mul_eq_zero.1 s2.symm).resolve_left (norm_ne_zero_iff.2 (nz0 _))
  refine h3 ⟨0, pos⟩ ?_
  rw [all (l.length - 1) ⟨0, pos⟩ (by simp only; omega)]
  have := scale ⟨0, pos⟩ Y
  rw [List.drop_zero, sy z] at this
  exact sy ((mul_eq_zero.1 this.symm).resolve_left (norm_ne_zero_iff.2 (by have := nz0 ⟨0, pos⟩; rwa [List.drop_zero] at this)))

/-! ### Coplanar centres (section 2) -/

/-- The common hypothesis: unit centres perpendicular to `H`, pairwise not perpendicular and different rays. -/
structure Coplanar (C : ι → E) (H : E) : Prop where
  unit : ∀ i, ‖C i‖ = 1
  unitH : ‖H‖ = 1
  perp : ∀ i, ⟪C i, H⟫_ℝ = 0
  skew : ∀ i j, ⟪C i, C j⟫_ℝ ≠ 0
  diff : ∀ i j, i ≠ j → C i ≠ C j ∧ C i ≠ -C j

/-- **Without prescriptions every list of bases at coplanar centres can be filled.** -/
theorem coplanar_fill {C : ι → E} {H : E} (D : Coplanar C H) (k : K → ι) {a : K → Bool → E} (B : Bases (fun x => C (k x)) a) : ∃ s, Fill a s := by
  have HH := inner_self_one D.unitH
  have arc : ∀ c : ℝ, c ≠ 0 → Arc H H (c • H) := fun c hc => ⟨c, 1, 0, hc, zero_le_one, le_rfl, by norm_num, by module⟩
  have pH : ∀ i, ∀ c : ℝ, proj (C i) (c • H) = c • H := fun i c => by unfold proj; rw [real_inner_smul_right, D.perp]; simp
  have only : ∀ x, Arc H H x → ∃ c : ℝ, c ≠ 0 ∧ x = c • H := fun x ⟨c, s, t, c0, _, _, st, e⟩ => ⟨c * (s + t), mul_ne_zero c0 st.ne', by rw [e]; module⟩
  obtain ⟨s, -, h, -⟩ := widening (A := C) (P := fun _ => H) (Q := fun _ => H) (S := ∅) D.unit (fun i j n => ⟨D.skew i j, D.diff i j n⟩) (fun _ => D.unitH) (fun _ => D.unitH) D.perp D.perp (fun _ => by rw [HH]; norm_num)
    (fun i j n h h0 o1 o2 => by
      have F := frame_cr (D.unit i) D.unitH (D.perp i)
      have e := plane_eq F o1
      have w0 : ⟪h, cr (C i) H⟫_ℝ = 0 := by
        by_contra w
        -- then `C j` is perpendicular to `H` and to the second direction
        have q : ⟪C j, cr (C i) H⟫_ℝ = 0 := by
          rw [e, inner_add_right, real_inner_smul_right, real_inner_smul_right, D.perp, mul_zero, zero_add] at o2
          exact (mul_eq_zero.1 o2).resolve_left w
        have r := F.repr (C j)
        rw [q, D.perp, zero_smul, zero_smul, add_zero, add_zero] at r
        have n' := congrArg norm r
        rw [norm_smul, D.unit, D.unit, mul_one, Real.norm_eq_abs] at n'
        rcases (abs_eq zero_le_one).1 n'.symm with c | c
        · rw [c, one_smul] at r; exact (D.diff i j n).1 r.symm
        · rw [c, neg_one_smul] at r; exact (D.diff i j n).2 (by rw [r, neg_neg])
      rw [w0, zero_smul, add_zero] at e
      have c0 : ⟪h, H⟫_ℝ ≠ 0 := fun c => h0 (by rw [e, c, zero_smul])
      rw [e]; exact arc _ c0)
    (fun _ X hX => hX.elim) (fun i j _ x hx => by obtain ⟨c, c0, rfl⟩ := only x hx; rw [pH]; exact arc c c0)
    k (fun x b => (B.leaf x b).1) (fun x b => (B.leaf x b).2.1) (fun x => (B x).2.2.2.2.2)
  exact ⟨s, h⟩

theorem pr_map {C : ι → E} (k : K → ι) (X : E) : ∀ l : List K, pr (fun x => C (k x)) l X = pr C (l.map k) X
  | [] => rfl
  | x :: l => by change proj _ (pr _ l X) = proj _ (pr C (l.map k) X); rw [pr_map k X l]

/-- **The theorem for coplanar centres**: every finite list of bases at the centres can be filled together with `S` if and only if the product is nonzero for every nonempty word; and then every infinite list too. -/
theorem coplanar {C : ι → E} {H : E} (D : Coplanar C H) {S : Set E} (hS : ∀ X ∈ S, ∀ i, proj (C i) X ≠ 0) (SS : ∀ X ∈ S, ∀ Y ∈ S, ⟪Y, X⟫_ℝ ≠ 0) :
    ((∀ X ∈ S, ∀ Y ∈ S, ∀ l : List ι, l ≠ [] → ⟪Y, pr C l X⟫_ℝ ≠ 0) →
        ∀ (K : Type) (k : K → ι) (a : K → Bool → E), Bases (fun x => C (k x)) a → ∃ s, Fill a s ∧ ∀ X ∈ S, ∀ x, ⟪X, a x (s x)⟫_ℝ ≠ 0) ∧
      ((∀ (n : ℕ) (k : Fin n → ι) (a : Fin n → Bool → E), Bases (fun x => C (k x)) a → ∃ s, Fill a s ∧ ∀ X ∈ S, ∀ x, ⟪X, a x (s x)⟫_ℝ ≠ 0) →
        ∀ X ∈ S, ∀ Y ∈ S, ∀ l : List ι, l ≠ [] → ⟪Y, pr C l X⟫_ℝ ≠ 0) := by
  constructor
  · intro h K k a B
    refine (exact B (fun _ _ => D.skew _ _) (fun X hX x => hS X hX (k x)) SS (coplanar_fill D k B)).2 fun X hX Y hY l hl _ => ?_
    rw [pr_map]; exact h X hX Y hY _ (by simpa using hl)
  · intro h X hX Y hY l hl z
    obtain ⟨a, B, no⟩ := obstruct D.unit D.skew (hS X hX) hl z
    obtain ⟨s, h1, h2⟩ := h _ _ a B
    exact no ⟨s, h1, h2 X hX, h2 Y hY⟩

/-- Projection keeps the product with `H`. -/
theorem height {C : ι → E} {H : E} (o : ∀ i, ⟪C i, H⟫_ℝ = 0) (X : E) : ∀ l : List ι, ⟪H, pr C l X⟫_ℝ = ⟪H, X⟫_ℝ
  | [] => rfl
  | i :: l => by
    change ⟪H, proj (C i) (pr C l X)⟫_ℝ = _
    unfold proj; rw [inner_sub_right, real_inner_smul_right, sy (o i), mul_zero, sub_zero, height o X l]

/-- **Restoring an axis** (end of section 2).  `S` independent rays, `H` a ray, `C i` exactly the rays dropped because they are perpendicular to `H`, `S` the remaining ones.  If no word gives a zero between two rays of `S`,
then `S` and `H` can be kept together for every list of bases at the dropped rays.  So in an uncolourable system every axis of the missed basis gives a zero among the original rays. -/
theorem restore {C : ι → E} {H : E} (D : Coplanar C H) {S : Set E} (hS : ∀ X ∈ S, ∀ i, proj (C i) X ≠ 0) (SS : ∀ X ∈ S, ∀ Y ∈ S, ⟪Y, X⟫_ℝ ≠ 0) (SH : ∀ X ∈ S, ⟪H, X⟫_ℝ ≠ 0)
    (h : ∀ X ∈ S, ∀ Y ∈ S, ∀ l : List ι, l ≠ [] → ⟪Y, pr C l X⟫_ℝ ≠ 0) (k : K → ι) {a : K → Bool → E} (B : Bases (fun x => C (k x)) a) :
    ∃ s, Fill a s ∧ ∀ X ∈ insert H S, ∀ x, ⟪X, a x (s x)⟫_ℝ ≠ 0 := by
  have HH : ⟪H, H⟫_ℝ ≠ 0 := by rw [inner_self_one D.unitH]; exact one_ne_zero
  have H0 : H ≠ 0 := fun e => HH (by rw [e, inner_zero_left])
  have fix : ∀ l : List ι, pr C l H = H := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih => change proj _ _ = _; rw [ih]; unfold proj; rw [D.perp, zero_smul, sub_zero]
  refine (coplanar D (S := insert H S) ?_ ?_).1 ?_ K k a B
  · rintro X (rfl | hX) i
    · have := fix [i]; change proj _ X = _ at this; rw [this]; exact H0
    · exact hS X hX i
  · rintro X (rfl | hX) Y (rfl | hY)
    exacts [HH, fun e => SH Y hY (sy e), SH X hX, SS X hX Y hY]
  · rintro X (rfl | hX) Y (rfl | hY) l hl
    · rw [fix]; exact HH
    · rw [fix]; exact fun e => SH Y hY (sy e)
    · rw [height D.perp]; exact SH X hX
    · exact h X hX Y hY l hl

/-- The product of the overlaps along a word. -/
noncomputable def along (W : ι → E) : List ι → ℝ
  | i :: j :: l => ⟪W i, W j⟫_ℝ * along W (j :: l)
  | _ => 1

/-- **Formula (2).** -/
theorem formula {C W : ι → E} {H : E} (F : ∀ i, IsFrame (C i) H (W i)) (X Y : E) (i : ι) (l : List ι) :
    ⟪Y, pr C (i :: l) X⟫_ℝ = ⟪H, X⟫_ℝ * ⟪H, Y⟫_ℝ + ⟪W ((i :: l).getLast (List.cons_ne_nil _ _)), X⟫_ℝ * ⟪W i, Y⟫_ℝ * along W (i :: l) := by
  have step : ∀ i Z, proj (C i) Z = ⟪H, Z⟫_ℝ • H + ⟪W i, Z⟫_ℝ • W i := fun i Z => by
    have r := (F i).repr Z
    rw [real_inner_comm (C i) Z, real_inner_comm H Z, real_inner_comm (W i) Z] at r
    unfold proj; nth_rw 1 [r]; module
  have main : ∀ (l : List ι) i, pr C (i :: l) X = ⟪H, X⟫_ℝ • H + (⟪W ((i :: l).getLast (List.cons_ne_nil _ _)), X⟫_ℝ * along W (i :: l)) • W i := by
    intro l
    induction l with
    | nil => intro i; change proj _ X = _; rw [step]; simp [along]
    | cons j l ih =>
      intro i
      change proj _ (pr C (j :: l) X) = _
      rw [step, ih j, List.getLast_cons (List.cons_ne_nil _ _)]
      have o1 := inner_self_one (F i).2.1
      have o2 := (F j).2.2.2.2.2; have o3 := (F i).2.2.2.2.2
      simp only [inner_add_right, real_inner_smul_right, o1, o2, sy o3, along]
      module
  rw [main, inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm H Y, real_inner_comm (W i) Y]; ring

/-- Bound for the product: with every overlap of different letters at most `p`, and no two consecutive equal letters. -/
theorem along_le {W : ι → E} {p : ℝ} (p0 : 0 ≤ p) (hp : ∀ i j, i ≠ j → |⟪W i, W j⟫_ℝ| ≤ p) : ∀ l : List ι, l.IsChain (· ≠ ·) → |along W l| ≤ p ^ (l.length - 1)
  | [], _ => by simp [along]
  | [_], _ => by simp [along]
  | i :: j :: l, h => by
    rw [List.isChain_cons_cons] at h
    have ih := along_le p0 hp (j :: l) h.2
    change |⟪W i, W j⟫_ℝ * along W (j :: l)| ≤ p ^ (l.length + 1)
    rw [abs_mul, pow_succ, mul_comm (p ^ _)]
    exact mul_le_mul (hp i j h.1) ih (abs_nonneg _) p0

/-- **Estimate (3)**: a zero of a word of length `m` without equal neighbours needs `p^(m-1) |w(X) w(Y)| ≥ |h(X) h(Y)|`.  For nonzero heights only finitely many lengths are possible. -/
theorem long_words {C W : ι → E} {H : E} (F : ∀ i, IsFrame (C i) H (W i)) {p : ℝ} (p0 : 0 ≤ p) (hp : ∀ i j, i ≠ j → |⟪W i, W j⟫_ℝ| ≤ p) {X Y : E} {i : ι} {l : List ι} (c : (i :: l).IsChain (· ≠ ·)) (z : ⟪Y, pr C (i :: l) X⟫_ℝ = 0) :
    |⟪H, X⟫_ℝ * ⟪H, Y⟫_ℝ| ≤ p ^ l.length * |⟪W ((i :: l).getLast (List.cons_ne_nil _ _)), X⟫_ℝ * ⟪W i, Y⟫_ℝ| := by
  rw [formula F] at z
  rw [show ⟪H, X⟫_ℝ * ⟪H, Y⟫_ℝ = -(⟪W ((i :: l).getLast (List.cons_ne_nil _ _)), X⟫_ℝ * ⟪W i, Y⟫_ℝ * along W (i :: l)) by linarith, abs_neg, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (along_le p0 hp _ c) (abs_nonneg _)

/-! ### Two centres (section 3) -/

/-- Equal neighbours in a word can be removed. -/
theorem pr_idem {C : ι → E} (nC : ∀ i, ‖C i‖ = 1) (i : ι) (l : List ι) (X : E) : pr C (i :: i :: l) X = pr C (i :: l) X := by
  change proj _ (proj _ _) = proj _ _
  generalize pr C l X = z
  unfold proj; rw [inner_sub_right, real_inner_smul_right, inner_self_one (nC i)]; simp

/-- Two vectors `W false`, `W true` with overlap `p`: along a word without equal neighbours the product is `p^(m-1)`, and the parity of `m` tells whether the two ends are equal. -/
theorem two_words {W : Bool → E} {p : ℝ} (e : ⟪W false, W true⟫_ℝ = p) : ∀ (l : List Bool) (i : Bool), (i :: l).IsChain (· ≠ ·) →
    along W (i :: l) = p ^ l.length ∧ (i :: l).getLast (List.cons_ne_nil _ _) = bif l.length.bodd then !i else i
  | [], i, _ => by simp [along]
  | j :: l, i, h => by
    rw [List.isChain_cons_cons] at h
    obtain ⟨h1, h2⟩ := two_words e l j h.2
    have ij : j = !i := by cases i <;> cases j <;> simp_all
    have q : ⟪W i, W j⟫_ℝ = p := by rw [ij]; cases i; exacts [e, by rw [real_inner_comm]; exact e]
    refine ⟨by change ⟪W i, W j⟫_ℝ * _ = _; rw [h1, q, List.length_cons, pow_succ]; ring, ?_⟩
    rw [List.getLast_cons (List.cons_ne_nil _ _), h2, ij, List.length_cons, Nat.bodd_succ]
    cases l.length.bodd <;> simp

/-- Every word is equivalent to one without equal neighbours. -/
theorem reduce {C : ι → E} (nC : ∀ i, ‖C i‖ = 1) (X : E) : ∀ (l : List ι) (i : ι), ∃ l', (i :: l').IsChain (· ≠ ·) ∧ pr C (i :: l) X = pr C (i :: l') X
  | [], i => ⟨[], by simp, rfl⟩
  | j :: l, i => by
    obtain ⟨l', h1, h2⟩ := reduce nC X l j
    by_cases e : i = j
    · subst e; exact ⟨l', h1, by rw [pr_idem nC, h2]⟩
    · refine ⟨j :: l', List.isChain_cons_cons.2 ⟨e, h1⟩, ?_⟩
      change proj _ (pr C (j :: l) X) = proj _ (pr C (j :: l') X); rw [h2]

/-- **The exact values (4) for two centres.**  `t i X = w_i(X) / h(X)` the slopes, `p` the overlap of the two directions.  All words are nonzero if and only if the slopes avoid `-p^(-2j)` at one centre and `-p^(-(2j+1))` at two. -/
theorem two_centres {C W : Bool → E} {H : E} (F : ∀ i, IsFrame (C i) H (W i)) {p : ℝ} (p0 : 0 < p) (e : ⟪W false, W true⟫_ℝ = p) {X Y : E} (hX : ⟪H, X⟫_ℝ ≠ 0) (hY : ⟪H, Y⟫_ℝ ≠ 0) :
    (∀ l : List Bool, l ≠ [] → ⟪Y, pr C l X⟫_ℝ ≠ 0) ↔
      ∀ (i : Bool) (j : ℕ), (⟪W i, X⟫_ℝ / ⟪H, X⟫_ℝ) * (⟪W i, Y⟫_ℝ / ⟪H, Y⟫_ℝ) ≠ -(1 / p ^ (2 * j)) ∧ (⟪W (!i), X⟫_ℝ / ⟪H, X⟫_ℝ) * (⟪W i, Y⟫_ℝ / ⟪H, Y⟫_ℝ) ≠ -(1 / p ^ (2 * j + 1)) := by
  have conv : ∀ (x y : ℝ) (n : ℕ), (x / ⟪H, X⟫_ℝ) * (y / ⟪H, Y⟫_ℝ) = -(1 / p ^ n) ↔ ⟪H, X⟫_ℝ * ⟪H, Y⟫_ℝ + x * y * p ^ n = 0 := fun x y n => by
    have pn : p ^ n ≠ 0 := (pow_pos p0 n).ne'
    constructor
    · intro h; field_simp at h; linarith
    · intro h; field_simp; linarith
  -- an alternating word of every length
  have alt : ∀ (n : ℕ) (i : Bool), ∃ l : List Bool, l.length = n ∧ (i :: l).IsChain (· ≠ ·) := by
    intro n
    induction n with
    | zero => exact fun i => ⟨[], rfl, by simp⟩
    | succ n ih => intro i; obtain ⟨l, h1, h2⟩ := ih (!i); exact ⟨(!i) :: l, by simp [h1], List.isChain_cons_cons.2 ⟨by cases i <;> decide, h2⟩⟩
  constructor
  · intro h i j
    constructor
    · intro q
      obtain ⟨l, h1, h2⟩ := alt (2 * j) i
      obtain ⟨a1, a2⟩ := two_words e l i h2
      refine h (i :: l) (List.cons_ne_nil _ _) ?_
      rw [formula F, a1, a2, h1]
      have : (2 * j).bodd = false := by simp
      rw [this]; exact (conv _ _ _).1 q
    · intro q
      obtain ⟨l, h1, h2⟩ := alt (2 * j + 1) i
      obtain ⟨a1, a2⟩ := two_words e l i h2
      refine h (i :: l) (List.cons_ne_nil _ _) ?_
      rw [formula F, a1, a2, h1]
      have : (2 * j + 1).bodd = true := by simp
      rw [this]; exact (conv _ _ _).1 q
  · intro h l hl z
    obtain ⟨i, l, rfl⟩ := List.exists_cons_of_ne_nil hl
    obtain ⟨l', c, r⟩ := reduce (fun i => (F i).1) X l i
    obtain ⟨a1, a2⟩ := two_words e l' i c
    rw [r, formula F, a1, a2] at z
    rcases Nat.even_or_odd' l'.length with ⟨j, hj | hj⟩
    · rw [hj] at z
      have : (2 * j).bodd = false := by simp
      rw [this] at z; exact (h i j).1 ((conv _ _ _).2 z)
    · rw [hj] at z
      have : (2 * j + 1).bodd = true := by simp
      rw [this] at z; exact (h i j).2 ((conv _ _ _).2 z)

/-- **The short sufficient test of section 3**: all numbers `t_i(X) t_i(Y)` and `p t_i(X) t_k(Y)` above `-1/p²` and none equal to `-1`. -/
theorem short_test {C W : Bool → E} {H : E} (F : ∀ i, IsFrame (C i) H (W i)) {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (e : ⟪W false, W true⟫_ℝ = p) {X Y : E} (hX : ⟪H, X⟫_ℝ ≠ 0) (hY : ⟪H, Y⟫_ℝ ≠ 0)
    (h1 : ∀ i, -(1 / p ^ 2) < (⟪W i, X⟫_ℝ / ⟪H, X⟫_ℝ) * (⟪W i, Y⟫_ℝ / ⟪H, Y⟫_ℝ) ∧ (⟪W i, X⟫_ℝ / ⟪H, X⟫_ℝ) * (⟪W i, Y⟫_ℝ / ⟪H, Y⟫_ℝ) ≠ -1)
    (h2 : ∀ i, -(1 / p ^ 2) < p * ((⟪W (!i), X⟫_ℝ / ⟪H, X⟫_ℝ) * (⟪W i, Y⟫_ℝ / ⟪H, Y⟫_ℝ)) ∧ p * ((⟪W (!i), X⟫_ℝ / ⟪H, X⟫_ℝ) * (⟪W i, Y⟫_ℝ / ⟪H, Y⟫_ℝ)) ≠ -1) :
    ∀ l : List Bool, l ≠ [] → ⟪Y, pr C l X⟫_ℝ ≠ 0 := by
  refine (two_centres F p0 e hX hY).2 fun i j => ?_
  have big : ∀ j : ℕ, 1 / p ^ 2 ≤ 1 / p ^ (2 * (j + 1)) := fun j =>
    one_div_le_one_div_of_le (pow_pos p0 _) (pow_le_pow_of_le_one p0.le p1.le (by omega))
  constructor
  · intro q
    obtain ⟨a, b⟩ := h1 i
    rw [q] at a b
    cases j with
    | zero => exact b (by norm_num)
    | succ j => have := big j; linarith
  · intro q
    obtain ⟨a, b⟩ := h2 i
    have r : p * -(1 / p ^ (2 * j + 1)) = -(1 / p ^ (2 * j)) := by rw [pow_succ]; field_simp
    rw [q, r] at a b
    cases j with
    | zero => exact b (by norm_num)
    | succ j => have := big j; linarith

end Extension
