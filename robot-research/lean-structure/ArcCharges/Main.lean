import ArcCharges.Words

/-!
# Counting overlapping rings on the same loops: theorems (math-model 060k, sections 1 to 4)

`counting`: inequality (1), with the separate loads of the loops; `counting_text`: with one bound `D`.
`prices`: the strict prices.  `bit_test`: section 3.  `sign_test`: section 4.  `balance`, `idle`: section 5, the balance and the frames that
no arc uses.  The three certificates are in `Certificates.lean`.
-/

open scoped InnerProductSpace
open TriangleRules FrameRings MeasureTheory Real

namespace ArcCharges
variable {V : Type*} {x : V → E}

/-! ### Prices -/

/-- **The strict prices** (section 2): every charge is longer than `price/40` quarter-turns. -/
theorem prices {c : Charge V} (h : c.Valid x) : (c.price : ℝ) / 40 * (π / 2) < lengths x c.turns := by
  rcases hk : c.kind with _ | _ | _
  · exact cost_A hk h.odd h.ne_zero h.orth
  · exact cost_B hk (h.five hk) h.ne_zero h.orth (h.spread (by rw [hk]; decide))
  · exact cost_H hk h.odd (h.long hk) h.ne_zero h.orth (h.spread (by rw [hk]; decide))

theorem turns_cases {c : Charge V} {τ : Turn V} (h : τ ∈ c.turns) : ∃ far i, τ = c.turnAt far i := by
  unfold Charge.turns at h
  split at h <;> obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
  exacts [⟨_, _, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩]

theorem Charge.Valid.onLoop {c : Charge V} (h : c.Valid x) {τ : Turn V} (hτ : τ ∈ c.turns) : τ.OnLoop x := by
  obtain ⟨far, i, rfl⟩ := turns_cases hτ
  have := h.odd.pos
  refine ⟨h.ne_zero _, h.ne_zero _, h.ne_zero _, ?_, h.orth _⟩
  have o := h.orth (i + (c.len - 1))
  rw [show i + (c.len - 1) + 1 = i + c.len by omega, c.at_add_len] at o
  rw [real_inner_comm]; exact o

/-! ### The counting theorem -/

/-- A book as a list of entries. -/
noncomputable def entries (C : Book V) : List (Entry V) := C.map fun p => ⟨p.1, p.2.turns, (p.2.price : ℝ) / 40⟩

theorem mem_entries {C : Book V} {p : Entry V} : p ∈ entries C ↔ ∃ q ∈ C, p = ⟨q.1, q.2.turns, (q.2.price : ℝ) / 40⟩ := by
  unfold entries; rw [List.mem_map]
  exact ⟨fun ⟨q, h1, h2⟩ => ⟨q, h1, h2.symm⟩, fun ⟨q, h1, h2⟩ => ⟨q, h1, h2.symm⟩⟩

theorem entry_marks {C : Book V} {v a : V} : EntryMarks (entries C) v a ↔ Marks C v a := by
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, rfl⟩ := mem_entries.1 hp
    exact ⟨q, hq, h⟩
  · rintro ⟨q, hq, h⟩; exact ⟨_, mem_entries.2 ⟨q, hq, rfl⟩, h⟩

theorem weightLoad_entries [DecidableEq V] (C : Book V) (v : V) (b : V → Bool) : weightLoad (entries C) v b = load C v b := by
  unfold weightLoad entries load
  rw [List.map_map, Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [uses, Charge.uses]

theorem total_entries (C : Book V) : ((entries C).map fun p => p.weight * p.price).sum = (total C : ℝ) / 40 := by
  unfold entries total
  rw [List.map_map, Nat.cast_list_sum, List.map_map, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]; push_cast; ring

section Valid
variable [DecidableEq V] {C : Book V} {P : Finset V}

omit [DecidableEq V] in
theorem entries_onLoop (hC : ∀ p ∈ C, p.2.Valid x) : ∀ p ∈ entries C, ∀ τ ∈ p.turns, τ.OnLoop x := by
  intro p hp τ hτ
  obtain ⟨q, hq, rfl⟩ := mem_entries.1 hp
  exact (hC q hq).onLoop hτ

omit [DecidableEq V] in
theorem entries_pivots (hP : PivotsIn C P) : ∀ p ∈ entries C, ∀ τ ∈ p.turns, τ.pivot ∈ P := by
  intro p hp τ hτ
  obtain ⟨q, hq, rfl⟩ := mem_entries.1 hp
  exact hP q hq τ hτ

/-- **The counting theorem (1)**, with a separate bound `D v` for each loop.  If in every open gap between marks on the loop of `v` at most `D v`
arcs of the book lie, then `115 A5 + 114 A7 + 80 B5 + 40 (H5 + H7) < 40 ∑ D v`; the sum is over the rays used as charged pivots. -/
theorem counting (hC : ∀ p ∈ C, p.2.Valid x) (hne : ∃ p ∈ C, 0 < p.1) (hP : PivotsIn C P) {D : V → ℕ}
    (hD : ∀ v ∈ P, ∀ f g, Generic x C v f g → load C v (fun a => bit f g (x a)) ≤ D v) : total C < 40 * ∑ v ∈ P, D v := by
  have h := counting_lt (x := x) (L := entries C) (P := P) (D := fun v => (D v : ℝ)) (entries_onLoop hC) (entries_pivots hP) ?_ ?_ ?_ ?_
  · rw [total_entries, ← Nat.cast_sum, div_lt_iff₀ (by norm_num)] at h
    have : ((total C : ℕ) : ℝ) < ((40 * ∑ v ∈ P, D v : ℕ) : ℝ) := by push_cast at h ⊢; linarith
    exact_mod_cast this
  · intro p hp; obtain ⟨q, -, rfl⟩ := mem_entries.1 hp; exact Nat.cast_nonneg _
  · intro p hp; obtain ⟨q, hq, rfl⟩ := mem_entries.1 hp; exact (prices (hC q hq)).le
  · obtain ⟨q, hq, h0⟩ := hne
    exact ⟨_, mem_entries.2 ⟨q, hq, rfl⟩, Nat.cast_pos.2 h0, prices (hC q hq)⟩
  · intro v hv f g hf hg
    rw [weightLoad_entries]
    exact_mod_cast hD v hv f g ⟨hf, fun a ha => hg a (entry_marks.2 ha)⟩

/-- **(1) as in the text**: the same bound `D` on every loop, `h` directions used as charged pivots. -/
theorem counting_text (hC : ∀ p ∈ C, p.2.Valid x) (hne : ∃ p ∈ C, 0 < p.1) (hP : PivotsIn C P) {D : ℕ}
    (hD : ∀ v ∈ P, ∀ f g, Generic x C v f g → load C v (fun a => bit f g (x a)) ≤ D) : total C < 40 * D * P.card := by
  have := counting hC hne hP (D := fun _ => D) hD
  rw [Finset.sum_const, smul_eq_mul] at this
  linarith

/-! ### Section 3: the bit test -/

omit [DecidableEq V] in
/-- At every frame in a gap the bits split the right angles between the marks. -/
theorem bits_split (hC : ∀ p ∈ C, p.2.Valid x) {v : V} {f g : E} (h : Generic x C v f g) :
    Splits (fun a b => Marks C v b ∧ ⟪x a, x b⟫_ℝ = 0) v fun a => bit f g (x a) := by
  rintro a a' ⟨ma, -⟩ ⟨ma', -⟩ ⟨-, o⟩
  have key : ∀ b, Marks C v b → x v ≠ 0 ∧ ⟪x v, x b⟫_ℝ = 0 := by
    rintro b ⟨p, hp, τ, hτ, rfl, hb⟩
    have := (hC p hp).onLoop hτ
    rcases hb with rfl | rfl
    exacts [⟨this.pivot_ne, this.left_orth⟩, ⟨this.pivot_ne, this.right_orth⟩]
  exact (bit_ne_iff (h.2 a ma) (h.2 a' ma')).2 (h.1.opposite (key a ma).1 (key a ma).2 o (h.2 a ma) (h.2 a' ma'))

/-- **The bit test** (section 3).  `R` is a list of right angles that hold in `x`.  If at each pivot `v` every bit assignment that splits the listed
right angles between the marks on the loop of `v` has load at most `D v`, then (1) holds: for every system `x` with these right angles, without
knowing the order on the loops. -/
theorem bit_test {R : V → V → Prop} (hR : ∀ a b, R a b → ⟪x a, x b⟫_ℝ = 0) (hC : ∀ p ∈ C, p.2.Valid x) (hne : ∃ p ∈ C, 0 < p.1)
    (hP : PivotsIn C P) {D : V → ℕ}
    (hD : ∀ v ∈ P, ∀ b : V → Bool, (∀ a a', Marks C v a → Marks C v a' → R a a' → b a ≠ b a') → load C v b ≤ D v) :
    total C < 40 * ∑ v ∈ P, D v := by
  refine counting hC hne hP fun v hv f g h => hD v hv _ fun a a' ma ma' r => ?_
  have hv : ∀ b, Marks C v b → ⟪x v, x b⟫_ℝ = 0 := by
    rintro b ⟨p, hp, τ, hτ, rfl, hb⟩
    have := (hC p hp).onLoop hτ
    rcases hb with rfl | rfl
    exacts [this.left_orth, this.right_orth]
  exact bits_split hC h a a' ⟨ma, hv a ma⟩ ⟨ma', hv a' ma'⟩ ⟨ma', hR _ _ r⟩

/-! ### Section 4: the sign test -/

omit [DecidableEq V] in
/-- The square of the determinant is the Gram determinant. -/
theorem det_frame {v f g : E} (h : IsFrame v f g) (hv : v ≠ 0) : det3 v f g ≠ 0 := by
  have gram : det3 v f g ^ 2 = ⟪v, v⟫_ℝ * (⟪f, f⟫_ℝ * ⟪g, g⟫_ℝ - ⟪f, g⟫_ℝ ^ 2) - ⟪f, v⟫_ℝ * (⟪f, v⟫_ℝ * ⟪g, g⟫_ℝ - ⟪f, g⟫_ℝ * ⟪g, v⟫_ℝ) +
      ⟪g, v⟫_ℝ * (⟪f, v⟫_ℝ * ⟪f, g⟫_ℝ - ⟪f, f⟫_ℝ * ⟪g, v⟫_ℝ) := by
    simp only [det3, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  rw [h.f_orth, h.g_orth, h.orth, unit_self h.f_unit, unit_self h.g_unit] at gram
  intro z
  rw [z] at gram
  exact hv (inner_self_eq_zero.1 (by linarith : ⟪v, v⟫_ℝ = 0))

omit [DecidableEq V] in
theorem det_coord {v f g a b : E} (h : IsFrame v f g) (hv : v ≠ 0) (ha : ⟪v, a⟫_ℝ = 0) (hb : ⟪v, b⟫_ℝ = 0) :
    det3 v a b = (⟪a, f⟫_ℝ * ⟪b, g⟫_ℝ - ⟪a, g⟫_ℝ * ⟪b, f⟫_ℝ) * det3 v f g := by
  have lin : ∀ p q r s : ℝ, det3 v (p • f + q • g) (r • f + s • g) = (p * s - q * r) * det3 v f g := by
    intros; simp only [det3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have := lin ⟪a, f⟫_ℝ ⟪a, g⟫_ℝ ⟪b, f⟫_ℝ ⟪b, g⟫_ℝ
  rwa [← h.eq hv ha, ← h.eq hv hb] at this

omit [DecidableEq V] in
/-- `s(a, b)` in a frame: a multiple of the coordinates. -/
theorem side_frame {v f g a b : E} (h : IsFrame v f g) (hv : v ≠ 0) (ha : ⟪v, a⟫_ℝ = 0) (hb : ⟪v, b⟫_ℝ = 0) :
    side v a b = det3 v f g * (mark f g b * (⟪a, f⟫_ℝ ^ 2 - ⟪a, g⟫_ℝ ^ 2) - mark f g a * (⟪b, f⟫_ℝ ^ 2 - ⟪b, g⟫_ℝ ^ 2)) := by
  unfold side mark
  rw [det_coord h hv ha hb, h.inner hv ha (b := b)]; ring

omit [DecidableEq V] in
theorem parallel_of_det {v f g a c : E} (h : IsFrame v f g) (hv : v ≠ 0) (ha : ⟪v, a⟫_ℝ = 0) (hc : ⟪v, c⟫_ℝ = 0) (m : mark f g a ≠ 0)
    (d : det3 v c a = 0) : Parallel a c := by
  rw [det_coord h hv hc ha] at d
  have d := (mul_eq_zero.1 d).resolve_right (det_frame h hv)
  have af : ⟪a, f⟫_ℝ ≠ 0 := left_ne_zero_of_mul m
  refine ⟨⟪c, f⟫_ℝ / ⟪a, f⟫_ℝ, ?_⟩
  have e : (⟪c, f⟫_ℝ / ⟪a, f⟫_ℝ) • (⟪a, f⟫_ℝ • f + ⟪a, g⟫_ℝ • g) = ⟪c, f⟫_ℝ • f + ⟪c, g⟫_ℝ • g := by
    rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ af, div_mul_eq_mul_div, show ⟪c, f⟫_ℝ * ⟪a, g⟫_ℝ / ⟪a, f⟫_ℝ = ⟪c, g⟫_ℝ by
      rw [div_eq_iff af]; linarith]
  rw [← h.eq hv ha, ← h.eq hv hc] at e
  exact e.symm

/-- The bits just after the mark of `c`, from the signs: does `a` get the other bit than `c`? -/
def after (s : V → V → V → SignType) (v c a : V) : Bool := decide (0 ≤ s v c a) && decide (a ≠ c)

/-- **Every gap comes just after a mark** (section 4): for some marked ray `c` the signs `s(c, ·)` give all bits in the gap. -/
theorem gap_after {v : V} {f g : E} (hv : x v ≠ 0) (h : IsFrame (x v) f g) {N : Finset V} (hN : N.Nonempty)
    (h0 : ∀ a ∈ N, ⟪x v, x a⟫_ℝ = 0 ∧ mark f g (x a) ≠ 0) (hp : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → ¬Parallel (x a) (x b))
    {s : V → V → V → SignType} {e : SignType} (he : e ≠ 0) (hs : ∀ a ∈ N, ∀ b ∈ N, SignType.sign (side (x v) (x a) (x b)) = e * s v a b) :
    ∃ c ∈ N, ∀ a ∈ N, (after s v c a = true ↔ bit f g (x a) ≠ bit f g (x c)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = det3 (x v) f g := ⟨_, rfl⟩
  have k0 : k ≠ 0 := hk ▸ det_frame h hv
  -- the cotangent of twice the angle of a mark
  let κ : V → ℝ := fun a => (⟪x a, f⟫_ℝ ^ 2 - ⟪x a, g⟫_ℝ ^ 2) / mark f g (x a)
  have form : ∀ c ∈ N, ∀ a ∈ N, side (x v) (x c) (x a) = k * (mark f g (x a) * mark f g (x c)) * (κ c - κ a) := by
    intro c hc a ha
    rw [side_frame h hv (h0 c hc).1 (h0 a ha).1, ← hk]
    have h1 := (h0 c hc).2
    have h2 := (h0 a ha).2
    simp only [κ]; field_simp
  -- the sign that turns `s` into the sign of `mark a * mark c * (κ c - κ a)`
  obtain ⟨j, j0, hj⟩ : ∃ j : ℝ, j ≠ 0 ∧ ∀ c ∈ N, ∀ a ∈ N, s v c a = SignType.sign (j * ((mark f g (x a) * mark f g (x c)) * (κ c - κ a))) := by
    have ee : e * e = 1 := (by decide : ∀ e : SignType, e ≠ 0 → e * e = 1) e he
    have e1 : e = 1 ∨ e = -1 := (by decide : ∀ e : SignType, e ≠ 0 → e = 1 ∨ e = -1) e he
    have key : ∀ c ∈ N, ∀ a ∈ N, s v c a = e * SignType.sign (k * ((mark f g (x a) * mark f g (x c)) * (κ c - κ a))) := fun c hc a ha => by
      rw [← mul_assoc k, ← form c hc a ha, hs c hc a ha, ← mul_assoc, ee, one_mul]
    rcases e1 with rfl | rfl
    · exact ⟨k, k0, fun c hc a ha => by rw [key c hc a ha, one_mul]⟩
    · exact ⟨-k, neg_ne_zero.2 k0, fun c hc a ha => by rw [key c hc a ha, neg_mul k, Left.sign_neg, neg_one_mul]⟩
  obtain ⟨c, hc, hmax⟩ := N.exists_min_image (fun a => j * κ a) hN
  refine ⟨c, hc, fun a ha => ?_⟩
  have m1 := (h0 a ha).2
  have m2 := (h0 c hc).2
  rw [bit_ne_iff m1 m2]
  have le : j * κ c - j * κ a ≤ 0 := by linarith [hmax a ha]
  have ex : j * ((mark f g (x a) * mark f g (x c)) * (κ c - κ a)) = (mark f g (x a) * mark f g (x c)) * (j * κ c - j * κ a) := by ring
  unfold after
  rw [hj c hc a ha, ex, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, sign_nonneg_iff]
  have m : mark f g (x a) * mark f g (x c) ≠ 0 := mul_ne_zero m1 m2
  constructor
  · rintro ⟨h1, h2⟩
    rcases le.lt_or_eq with l | l
    · by_contra n
      have : 0 < mark f g (x a) * mark f g (x c) := lt_of_le_of_ne (not_lt.1 n) m.symm
      nlinarith
    · -- the marks coincide: the rays are orthogonal
      have z : side (x v) (x c) (x a) = 0 := by
        rw [form c hc a ha]
        have : κ c - κ a = 0 := by
          have : j * (κ c - κ a) = 0 := by linarith
          exact (mul_eq_zero.1 this).resolve_left j0
        rw [this, mul_zero]
      have o : ⟪x a, x c⟫_ℝ = 0 := by
        by_contra o
        unfold side at z
        rw [real_inner_comm] at o
        have d := (mul_eq_zero.1 z).resolve_right o
        exact hp a ha c hc h2 (parallel_of_det h hv (h0 a ha).1 (h0 c hc).1 m1 d)
      exact h.opposite hv (h0 a ha).1 o m1 m2
  · intro n
    exact ⟨mul_nonneg_of_nonpos_of_nonpos n.le le, by rintro rfl; exact absurd (mul_self_nonneg (mark f g (x a))) (not_le.2 n)⟩

omit [DecidableEq V] in
theorem hit_flip {τ : Turn V} {b b' : V → Bool} {t : Bool} (h1 : b' τ.left = (b τ.left ^^ t)) (h2 : b' τ.right = (b τ.right ^^ t)) :
    τ.hit b' = τ.hit b := by
  unfold Turn.hit; rw [h1, h2]; cases b τ.left <;> cases b τ.right <;> cases t <;> rfl

/-- The load depends only on which marks have equal bits. -/
theorem load_flip {v : V} {b b' : V → Bool} {t : Bool} (h : ∀ a, Marks C v a → b' a = (b a ^^ t)) : load C v b' = load C v b := by
  unfold load
  congr 1
  refine List.map_congr_left fun p hp => ?_
  congr 1
  unfold Charge.uses
  refine List.countP_congr fun τ hτ => ?_
  by_cases hv : τ.pivot = v
  · rw [hit_flip (t := t) (h _ ⟨p, hp, τ, hτ, hv, Or.inl rfl⟩) (h _ ⟨p, hp, τ, hτ, hv, Or.inr rfl⟩)]
  · simp [hv]

theorem load_zero {v : V} (h : ∀ a, ¬Marks C v a) (b : V → Bool) : load C v b = 0 := by
  unfold load
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hn
  have : p.2.uses v b = 0 := by
    unfold Charge.uses
    rw [List.countP_eq_zero]
    intro τ hτ k
    rw [Bool.and_eq_true, decide_eq_true_eq] at k
    exact h _ ⟨p, hp, τ, hτ, k.1, Or.inl rfl⟩
  simp only [this, mul_zero]

omit [DecidableEq V] in
theorem marks_finite (C : Book V) (v : V) : {a | Marks C v a}.Finite := by
  refine Set.Finite.subset (List.finite_toSet (C.flatMap fun p => p.2.turns.map Turn.left ++ p.2.turns.map Turn.right)) ?_
  rintro a ⟨p, hp, τ, hτ, -, ha⟩
  refine List.mem_flatMap.2 ⟨p, hp, List.mem_append.2 ?_⟩
  rcases ha with rfl | rfl
  · exact Or.inl (List.mem_map_of_mem hτ)
  · exact Or.inr (List.mem_map_of_mem hτ)

/-- **The load in every gap is a load just after a mark**, read off from the signs. -/
theorem load_after (hC : ∀ p ∈ C, p.2.Valid x) {v : V} {f g : E} (h : Generic x C v f g)
    (hp : ∀ a b, Marks C v a → Marks C v b → a ≠ b → ¬Parallel (x a) (x b)) {s : V → V → V → SignType} {e : SignType} (he : e ≠ 0)
    (hs : ∀ a b, Marks C v a → Marks C v b → SignType.sign (side (x v) (x a) (x b)) = e * s v a b) :
    (∀ a, ¬Marks C v a) ∨ ∃ c, Marks C v c ∧ load C v (fun a => bit f g (x a)) = load C v (after s v c) := by
  by_cases hn : ∀ a, ¬Marks C v a
  · exact Or.inl hn
  push Not at hn
  obtain ⟨a₀, ha₀⟩ := hn
  have key : ∀ b, Marks C v b → x v ≠ 0 ∧ ⟪x v, x b⟫_ℝ = 0 := by
    rintro b ⟨p, hq, τ, hτ, rfl, hb⟩
    have := (hC p hq).onLoop hτ
    rcases hb with rfl | rfl
    exacts [⟨this.pivot_ne, this.left_orth⟩, ⟨this.pivot_ne, this.right_orth⟩]
  have mem : ∀ a, a ∈ (marks_finite C v).toFinset ↔ Marks C v a := fun a => by simp
  obtain ⟨c, hc, H⟩ := gap_after (key _ ha₀).1 h.1 (N := (marks_finite C v).toFinset) ⟨a₀, (mem _).2 ha₀⟩
    (fun a ha => ⟨(key a ((mem a).1 ha)).2, h.2 a ((mem a).1 ha)⟩) (fun a ha b hb => hp a b ((mem a).1 ha) ((mem b).1 hb)) he
    (fun a ha b hb => hs a b ((mem a).1 ha) ((mem b).1 hb))
  refine Or.inr ⟨c, (mem c).1 hc, load_flip (t := bit f g (x c)) fun a ha => ?_⟩
  have := H a ((mem a).2 ha)
  cases h1 : after s v c a <;> cases h2 : bit f g (x a) <;> cases h3 : bit f g (x c) <;> simp_all

/-- **The sign test** (section 4).  `s v a b` is the sign of `det (v, a, b) (a · b)` for the marks `a`, `b` on the loop of `v` (all signs at `v`
may be opposite).  If the load just after each mark, read off from `s`, is at most `D v`, then (1) holds. -/
theorem sign_test {s : V → V → V → SignType} (hC : ∀ p ∈ C, p.2.Valid x) (hne : ∃ p ∈ C, 0 < p.1) (hP : PivotsIn C P)
    (hp : ∀ v a b, Marks C v a → Marks C v b → a ≠ b → ¬Parallel (x a) (x b))
    (hs : ∀ v, ∃ e : SignType, e ≠ 0 ∧ ∀ a b, Marks C v a → Marks C v b → SignType.sign (side (x v) (x a) (x b)) = e * s v a b) {D : V → ℕ}
    (hD : ∀ v ∈ P, ∀ c, Marks C v c → load C v (after s v c) ≤ D v) : total C < 40 * ∑ v ∈ P, D v := by
  refine counting hC hne hP fun v hv f g h => ?_
  obtain ⟨e, he, hs⟩ := hs v
  rcases load_after hC h (hp v) he hs with h | ⟨c, hc, h⟩
  · rw [load_zero h]; exact Nat.zero_le _
  · rw [h]; exact hD v hv c hc

/-! ### Section 5: the balance -/

/-- **The balance**: what the loops have left over, plus what the charges cost above their prices, is `D h - (right side of (1))/40`. -/
theorem balance (hC : ∀ p ∈ C, p.2.Valid x) (hP : PivotsIn C P) {e : V → E × E} (he : ∀ v, IsFrame (x v) (e v).1 (e v).2) (D : ℕ) :
    (∑ v ∈ P, ∫ θ in (0 : ℝ)..π / 2, ((D : ℝ) - load C v (bits x (e v) θ))) +
      (C.map fun p => (p.1 : ℝ) * (lengths x p.2.turns - (p.2.price : ℝ) / 40 * (π / 2))).sum =
      (D * P.card - (total C : ℝ) / 40) * (π / 2) := by
  have h := sum_length (entries_onLoop hC) (entries_pivots hP) fun v _ => he v
  simp only [weightLoad_entries] at h
  have i : ∀ v, ∫ θ in (0 : ℝ)..π / 2, ((D : ℝ) - load C v (bits x (e v) θ)) = D * (π / 2) - ∫ θ in (0 : ℝ)..π / 2, (load C v (bits x (e v) θ) : ℝ) := by
    intro v
    have := (load_integral (entries_onLoop hC) (he v)).1
    simp only [weightLoad_entries] at this
    rw [intervalIntegral.integral_sub intervalIntegrable_const this]; simp [mul_comm]
  rw [Finset.sum_congr rfl fun v _ => i v, Finset.sum_sub_distrib, h, Finset.sum_const, nsmul_eq_mul]
  have t := total_entries C
  have e1 : ((entries C).map fun p => p.weight * lengths x p.turns).sum = (C.map fun p => (p.1 : ℝ) * lengths x p.2.turns).sum := by
    unfold entries; rw [List.map_map]; rfl
  have e2 : (C.map fun p => (p.1 : ℝ) * (lengths x p.2.turns - (p.2.price : ℝ) / 40 * (π / 2))).sum =
      (C.map fun p => (p.1 : ℝ) * lengths x p.2.turns).sum - (total C : ℝ) / 40 * (π / 2) := by
    rw [← t]; unfold entries; rw [List.map_map, ← List.sum_map_mul_right]
    clear t e1 h i hP hC
    induction C with
    | nil => simp
    | cons p C ih => simp only [List.map_cons, List.sum_cons, ih, Function.comp_apply]; ring
  rw [e1, e2]; ring

/-- **The frames that no arc uses** have total length less than `(h - (right side of (1))/(40 D))` quarter-turns. -/
theorem idle (hC : ∀ p ∈ C, p.2.Valid x) (hne : ∃ p ∈ C, 0 < p.1) (hP : PivotsIn C P) {D : ℕ} (hD0 : 0 < D)
    (hD : ∀ v ∈ P, ∀ f g, Generic x C v f g → load C v (fun a => bit f g (x a)) ≤ D) {e : V → E × E} (he : ∀ v, IsFrame (x v) (e v).1 (e v).2) :
    ∑ v ∈ P, volume.real {θ | θ ∈ Set.Ioc 0 (π / 2) ∧ load C v (bits x (e v) θ) = 0} < (P.card - (total C : ℝ) / (40 * D)) * (π / 2) := by
  have b := balance hC hP he D
  have pos : 0 < (C.map fun p => (p.1 : ℝ) * (lengths x p.2.turns - (p.2.price : ℝ) / 40 * (π / 2))).sum := by
    have h0 : ∀ p ∈ C, 0 ≤ (p.1 : ℝ) * (lengths x p.2.turns - (p.2.price : ℝ) / 40 * (π / 2)) := fun p hp =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (prices (hC p hp)).le)
    obtain ⟨p, hp, p0⟩ := hne
    have h1 : 0 < (p.1 : ℝ) * (lengths x p.2.turns - (p.2.price : ℝ) / 40 * (π / 2)) :=
      mul_pos (by exact_mod_cast p0) (sub_pos.2 (prices (hC p hp)))
    refine h1.trans_le (List.single_le_sum (fun y hy => ?_) _ (List.mem_map_of_mem hp))
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy; exact h0 q hq
  have each : ∀ v ∈ P, D * volume.real {θ | θ ∈ Set.Ioc 0 (π / 2) ∧ load C v (bits x (e v) θ) = 0} ≤
      ∫ θ in (0 : ℝ)..π / 2, ((D : ℝ) - load C v (bits x (e v) θ)) := by
    intro v hv
    have int := (load_integral (entries_onLoop hC) (he v)).1
    simp only [weightLoad_entries] at int
    have int' : IntegrableOn (fun θ => (load C v (bits x (e v) θ) : ℝ)) (Set.Ioc 0 (π / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).1 int
    have ae : ∀ᵐ θ ∂volume.restrict (Set.Ioc 0 (π / 2)), (load C v (bits x (e v) θ) : ℝ) ≤ D := by
      refine ae_restrict_of_ae ?_
      filter_upwards [generic_ae (entries_onLoop hC) (he v)] with θ h
      exact_mod_cast hD v hv _ _ ⟨fr_isFrame (he v) θ, fun a ha => h a (entry_marks.2 ha)⟩
    rw [intervalIntegral.integral_of_le (by positivity)]
    -- Markov
    have mk := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Set.Ioc 0 (π / 2))) (f := fun θ => (D : ℝ) - load C v (bits x (e v) θ))
      (ae.mono fun θ h => sub_nonneg.2 h) ((integrable_const _).sub int') D
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg D)) mk
    rw [measureReal_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    refine le_trans ?_ (Measure.le_restrict_apply _ _)
    exact measure_mono fun θ h => ⟨by show (D : ℝ) ≤ D - load C v (bits x (e v) θ); rw [h.2]; simp, h.1⟩
  have s := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at s
  have d : (0 : ℝ) < D := by exact_mod_cast hD0
  have : D * ∑ v ∈ P, volume.real {θ | θ ∈ Set.Ioc 0 (π / 2) ∧ load C v (bits x (e v) θ) = 0} < D * ((P.card - (total C : ℝ) / (40 * D)) * (π / 2)) := by
    have : D * ((P.card - (total C : ℝ) / (40 * D)) * (π / 2)) = (D * P.card - (total C : ℝ) / 40) * (π / 2) := by field_simp
    rw [this]; linarith
  exact lt_of_mul_lt_mul_left this d.le

end Valid

end ArcCharges
