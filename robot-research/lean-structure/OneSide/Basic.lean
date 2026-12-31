import OneSide.Statement

/-! # Gluing, the triangle lemma, and the component that forces `v` to 0 (no numbers, no computation) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut FifteenActive SeventeenActive

namespace OneSide

variable {V : Type} {x : V → E} {v : V}

theorem orth_symm {a b : V} (h : Orth x a b) : Orth x b a := symm0 h

theorem orth_irr (hx : IsRays x) (a : V) : ¬Orth x a a := fun h => hx.ne_zero a (inner_self_eq_zero.1 h)

/-- Two rays at right angles to the same two rays at a right angle are equal. -/
theorem third_unique (hx : IsRays x) {a b h k : V} (hab : Orth x a b) (h1 : Orth x h a) (h2 : Orth x h b)
    (k1 : Orth x k a) (k2 : Orth x k b) : h = k :=
  (not_dir hx.not_parallel (dir_perp (hx.ne_zero a) (hx.ne_zero b) hab (hx.ne_zero h) (hx.ne_zero k) h1 h2 k1 k2)).symm

/-- **Two different rays have at most one common neighbour.** -/
theorem common_unique (hx : IsRays x) {a b h k : V} (hab : a ≠ b) (h1 : Orth x h a) (h2 : Orth x h b)
    (k1 : Orth x k a) (k2 : Orth x k b) : h = k := by
  by_contra hk
  exact no_ring_of_four hx hab hk (orth_symm h1) h2 (orth_symm k2) k1

/-- A triple of pairwise right angles as a base. -/
theorem isBase_of {a b c : V} (h1 : Orth x a b) (h2 : Orth x a c) (h3 : Orth x b c) : IsBase x ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | assumption
    | exact orth_symm (by assumption)

/-! ### Gluing -/

/-- A family of sets of active rays that covers them and has no right angle across. -/
structure Split {ι : Type*} (x : V → E) (v : V) (B : ι → Set V) : Prop where
  sub : ∀ i, B i ⊆ active x v
  cover : ∀ w ∈ active x v, ∃ i, w ∈ B i
  cross : ∀ i j, ∀ a ∈ B i, ∀ b ∈ B j, Orth x a b → i = j
  disj : ∀ {i j a}, a ∈ B i → a ∈ B j → i = j

theorem outside_adj (hx : IsRays x) {a b : active x v} : (outside x v).Adj a b ↔ Orth x a.1 b.1 := by
  refine ⟨fun h => h.2, fun h => ⟨fun e => orth_irr hx b.1 ?_, h⟩⟩
  have e : a.1 = b.1 := e
  rwa [e] at h

theorem mem_part {K : (outside x v).ConnectedComponent} {a : V} :
    a ∈ part K ↔ ∃ h : a ∈ active x v, (outside x v).connectedComponentMk ⟨a, h⟩ = K := by
  simp only [part, Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  rfl

theorem split_parts (hx : IsRays x) : Split x v (fun K : (outside x v).ConnectedComponent => part K) where
  sub K a h := (mem_part.1 h).1
  cover w hw := ⟨_, mem_part.2 ⟨hw, rfl⟩⟩
  cross K L a ha b hb o := by
    obtain ⟨h1, rfl⟩ := mem_part.1 ha
    obtain ⟨h2, rfl⟩ := mem_part.1 hb
    exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ((outside_adj hx).2 o))
  disj ha hb := by
    obtain ⟨h1, rfl⟩ := mem_part.1 ha
    obtain ⟨h2, rfl⟩ := mem_part.1 hb
    rfl

variable {ι : Type*} {B : ι → Set V}

/-- What the fillings of the parts give for a base without `v` and with at most one horizontal ray. -/
theorem Split.hits (hB : Split x v B) (hx : IsRays x) {S : Set V} {I : ι → Set V}
    (hI : ∀ i, Fills x v (B i) S (I i)) {a b c : V} (ab : Orth x a b) (ac : Orth x a c) (bc : Orth x b c)
    (ha : a ∈ active x v) (hb : b ∈ active x v) (hc : c ≠ v) :
    (∃ i, a ∈ I i ∨ b ∈ I i ∨ c ∈ I i) ∨ c ∈ S := by
  obtain ⟨i, ai⟩ := hB.cover a ha
  obtain ⟨j, bj⟩ := hB.cover b hb
  obtain rfl := hB.cross i j a ai b bj ab
  by_cases hv : Orth x v c
  · by_cases hS : c ∈ S
    · exact Or.inr hS
    · exact Or.inl ⟨i, ((hI i).pair a ai b bj c hv ab ac bc hS).imp_right Or.inl⟩
  · obtain ⟨k, ck⟩ := hB.cover c ⟨hc, hv⟩
    obtain rfl := hB.cross i k a ai c ck ac
    exact Or.inl ⟨i, (hI i).tri a ai b bj c ck ab bc ac⟩

/-- Three rays pairwise at right angles, not `v`: two of them are active, and they can be listed first. -/
theorem two_active (hx : IsRays x) {T : Fin 3 → V} (hT : IsBase x T) (hv : ∀ i, T i ≠ v)
    {P : V → Prop} (H : ∀ a b c, Orth x a b → Orth x a c → Orth x b c → a ∈ active x v → b ∈ active x v →
      (∃ i, T i = a) → (∃ i, T i = b) → (∃ i, T i = c) → c ≠ v → ∃ i, P (T i)) : ∃ i, P (T i) := by
  have h2 : ∀ i j, i ≠ j → Orth x v (T i) → Orth x v (T j) → ∀ k, k ≠ i → k ≠ j → False := by
    intro i j hij h1 h2 k ki kj
    exact hv k (third_unique hx (hT i j hij) (hT k i ki) (hT k j kj) h1 h2)
  have go : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ¬Orth x v (T i) → ¬Orth x v (T j) → ∃ i, P (T i) :=
    fun i j k ij ik jk h1 h2 => H (T i) (T j) (T k) (hT i j ij) (hT i k ik) (hT j k jk) ⟨hv i, h1⟩ ⟨hv j, h2⟩
      ⟨i, rfl⟩ ⟨j, rfl⟩ ⟨k, rfl⟩ (hv k)
  by_cases h0 : Orth x v (T 0)
  · by_cases h1 : Orth x v (T 1)
    · exact (h2 0 1 (by decide) h0 h1 2 (by decide) (by decide)).elim
    · by_cases h3 : Orth x v (T 2)
      · exact (h2 0 2 (by decide) h0 h3 1 (by decide) (by decide)).elim
      · exact go 1 2 0 (by decide) (by decide) (by decide) h1 h3
  · by_cases h1 : Orth x v (T 1)
    · by_cases h3 : Orth x v (T 2)
      · exact (h2 1 2 (by decide) h1 h3 0 (by decide) (by decide)).elim
      · exact go 0 2 1 (by decide) (by decide) (by decide) h0 h3
    · exact go 0 1 2 (by decide) (by decide) (by decide) h0 h1

/-- **Gluing at `v = 0`.**  If a choice of horizontal 1s extends over every part, the rays have a colouring. -/
theorem Split.glue (hB : Split x v B) (hx : IsRays x) {S : Set V} (hS : Choice x v S)
    (h : ∀ i, Extends x v (B i) S) : ∃ c, IsColouring x Set.univ c := by
  choose I hI using h
  refine ⟨S ∪ ⋃ i, I i, fun _ _ => trivial, ?_, fun T hT _ => ?_⟩
  · rintro a (ha | ha) b (hb | hb) hab o
    · exact hS.indep a ha b hb o
    · obtain ⟨i, hb⟩ := Set.mem_iUnion.1 hb
      exact (hI i).free b hb a ha (orth_symm o)
    · obtain ⟨i, ha⟩ := Set.mem_iUnion.1 ha
      exact (hI i).free a ha b hb o
    · obtain ⟨i, ha⟩ := Set.mem_iUnion.1 ha
      obtain ⟨j, hb⟩ := Set.mem_iUnion.1 hb
      obtain rfl := hB.cross i j a ((hI i).sub ha) b ((hI j).sub hb) o
      exact (hI i).indep a ha b hb o
  · by_cases hv : ∃ i, T i = v
    · obtain ⟨i, hi⟩ := hv
      obtain ⟨j, k, ij, ik, jk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by clear hi; revert i; decide
      rcases hS.meets (T j) (T k) (hi ▸ hT i j ij) (hi ▸ hT i k ik) (hT j k jk) with h | h
      exacts [⟨j, Or.inl h⟩, ⟨k, Or.inl h⟩]
    · push Not at hv
      refine two_active hx hT hv (P := fun w => w ∈ S ∪ ⋃ i, I i) fun a b c ab ac bc ha hb ia ib ic hc => ?_
      rcases hB.hits hx hI ab ac bc ha hb hc with ⟨i, h | h | h⟩ | h
      · obtain ⟨k, rfl⟩ := ia; exact ⟨k, Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)⟩
      · obtain ⟨k, rfl⟩ := ib; exact ⟨k, Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)⟩
      · obtain ⟨k, rfl⟩ := ic; exact ⟨k, Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)⟩
      · obtain ⟨k, rfl⟩ := ic; exact ⟨k, Or.inl h⟩

/-- **Gluing at `v = 1`**: all horizontal rays are 0. -/
theorem Split.glue_one (hB : Split x v B) (hx : IsRays x) (h : ∀ i, Extends x v (B i) ∅) :
    ∃ c, IsColouring x Set.univ c := by
  choose I hI using h
  refine ⟨insert v (⋃ i, I i), fun _ _ => trivial, ?_, fun T hT _ => ?_⟩
  · have key : ∀ b ∈ ⋃ i, I i, ¬Orth x v b := by
      intro b hb
      obtain ⟨i, hb⟩ := Set.mem_iUnion.1 hb
      exact (hB.sub i ((hI i).sub hb)).2
    rintro a (rfl | ha) b (rfl | hb) hab o
    · exact hab rfl
    · exact key b hb o
    · exact key a ha (orth_symm o)
    · obtain ⟨i, ha⟩ := Set.mem_iUnion.1 ha
      obtain ⟨j, hb⟩ := Set.mem_iUnion.1 hb
      obtain rfl := hB.cross i j a ((hI i).sub ha) b ((hI j).sub hb) o
      exact (hI i).indep a ha b hb o
  · by_cases hv : ∃ i, T i = v
    · obtain ⟨i, hi⟩ := hv; exact ⟨i, Or.inl hi⟩
    · push Not at hv
      refine two_active hx hT hv (P := fun w => w ∈ insert v (⋃ i, I i)) fun a b c ab ac bc ha hb ia ib ic hc => ?_
      rcases hB.hits hx hI ab ac bc ha hb hc with ⟨i, h | h | h⟩ | h
      · obtain ⟨k, rfl⟩ := ia; exact ⟨k, Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)⟩
      · obtain ⟨k, rfl⟩ := ib; exact ⟨k, Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)⟩
      · obtain ⟨k, rfl⟩ := ic; exact ⟨k, Or.inr (Set.mem_iUnion.2 ⟨i, h⟩)⟩
      · exact h.elim

/-- A colouring of a side with `v = 0` gives a choice that extends over that side. -/
theorem of_colouring (hx : IsRays x) {A c : Set V} (hc : IsColouring x (side x v A) c)
    (hv : v ∉ c) : Choice x v (c ∩ horizontal x v) ∧ Extends x v A (c ∩ horizontal x v) := by
  have hit : ∀ a b d, a ∈ side x v A → b ∈ side x v A → d ∈ side x v A → Orth x a b → Orth x a d → Orth x b d →
      a ∈ c ∨ b ∈ c ∨ d ∈ c := by
    intro a b d ha hb hd ab ad bd
    obtain ⟨i, hi⟩ := hc.meets _ (isBase_of ab ad bd) (by intro i; fin_cases i <;> assumption)
    fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  have ind : ∀ a ∈ c, ∀ b ∈ c, ¬Orth x a b := fun a ha b hb o =>
    hc.not_orth a ha b hb (fun e => orth_irr hx b (e ▸ o)) o
  have sH : ∀ h, Orth x v h → h ∈ side x v A := fun h o => Or.inr (Or.inl o)
  have sA : ∀ h ∈ A, h ∈ side x v A := fun h o => Or.inr (Or.inr o)
  refine ⟨⟨fun _ h => h.2, fun h hh k hk => ind h hh.1 k hk.1, fun h k vh vk hk => ?_⟩, c ∩ A, fun _ h => h.2,
    fun a ha b hb => ind a ha.1 b hb.1, fun a ha h hh => ind a ha.1 h hh.1, fun a ha b hb d hd ab bd ad => ?_,
    fun a ha b hb h vh ab ah bh hS => ?_⟩
  · rcases hit v h k (Or.inl rfl) (sH h vh) (sH k vk) vh vk hk with h' | h' | h'
    exacts [absurd h' hv, Or.inl ⟨h', vh⟩, Or.inr ⟨h', vk⟩]
  · rcases hit a b d (sA a ha) (sA b hb) (sA d hd) ab ad bd with h | h | h
    exacts [Or.inl ⟨h, ha⟩, Or.inr (Or.inl ⟨h, hb⟩), Or.inr (Or.inr ⟨h, hd⟩)]
  · rcases hit a b h (sA a ha) (sA b hb) (sH h vh) ab ah bh with h' | h' | h'
    exacts [Or.inl ⟨h', ha⟩, Or.inr ⟨h', hb⟩, absurd ⟨h', vh⟩ hS]

/-- A colouring of a side with `v = 1` fills it with all horizontal rays 0. -/
theorem of_colouring_one (hx : IsRays x) {A c : Set V}
    (hc : IsColouring x (side x v A) c) (hv : v ∈ c) : Extends x v A ∅ := by
  have ind : ∀ a ∈ c, ∀ b ∈ c, ¬Orth x a b := fun a ha b hb o =>
    hc.not_orth a ha b hb (fun e => orth_irr hx b (e ▸ o)) o
  have hit : ∀ a b d, a ∈ side x v A → b ∈ side x v A → d ∈ side x v A → Orth x a b → Orth x a d → Orth x b d →
      a ∈ c ∨ b ∈ c ∨ d ∈ c := by
    intro a b d ha hb hd ab ad bd
    obtain ⟨i, hi⟩ := hc.meets _ (isBase_of ab ad bd) (by intro i; fin_cases i <;> assumption)
    fin_cases i
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  have sA : ∀ h ∈ A, h ∈ side x v A := fun h o => Or.inr (Or.inr o)
  refine ⟨c ∩ A, fun _ h => h.2, fun a ha b hb => ind a ha.1 b hb.1, fun a _ h hh => hh.elim,
    fun a ha b hb d hd ab bd ad => ?_, fun a ha b hb h vh ab ah bh _ => ?_⟩
  · rcases hit a b d (sA a ha) (sA b hb) (sA d hd) ab ad bd with h | h | h
    exacts [Or.inl ⟨h, ha⟩, Or.inr (Or.inl ⟨h, hb⟩), Or.inr (Or.inr ⟨h, hd⟩)]
  · rcases hit a b h (sA a ha) (sA b hb) (Or.inr (Or.inl vh)) ab ah bh with h' | h' | h'
    exacts [Or.inl ⟨h', ha⟩, Or.inr ⟨h', hb⟩, absurd vh (ind v hv h h')]

/-! ### The triangle lemma -/

/-- The share of `v` on the ray `a`: `cos²` times `|v|²`. -/
noncomputable def share (x : V → E) (v a : V) : ℝ := ⟪x v, x a⟫_ℝ ^ 2 / ⟪x a, x a⟫_ℝ

/-- In the plane of a right angle `a`-`b` completed by a horizontal ray: the shares add up to `|v|²`. -/
theorem share_add (hx : IsRays x) {a b h : V} (vh : Orth x v h) (ab : Orth x a b) (ah : Orth x a h)
    (bh : Orth x b h) : share x v a + share x v b = ⟪x v, x v⟫_ℝ := by
  obtain ⟨r, s, e⟩ := mem_span_pair (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero h) ab (orth_symm ah) (orth_symm bh)
    (orth_symm vh)
  have ha : ⟪x a, x a⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (hx.ne_zero a)
  have hb : ⟪x b, x b⟫_ℝ ≠ 0 := inner_self_ne_zero.2 (hx.ne_zero b)
  have ba : ⟪x b, x a⟫_ℝ = 0 := orth_symm ab
  have ab : ⟪x a, x b⟫_ℝ = 0 := ab
  simp only [share]
  rw [e]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, ab, ba]
  field_simp
  ring

/-- For any right angle `a`-`b`: at most `|v|²`, with equality only if the third ray of `a`, `b` is horizontal. -/
theorem share_le (hx : IsRays x) {a b : V} (ab : Orth x a b) :
    share x v a + share x v b ≤ ⟪x v, x v⟫_ℝ ∧ (share x v a + share x v b = ⟪x v, x v⟫_ℝ →
      ∃ r s : ℝ, x v = r • x a + s • x b) := by
  have ha : 0 < ⟪x a, x a⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero a)
  have hb : 0 < ⟪x b, x b⟫_ℝ := real_inner_self_pos.2 (hx.ne_zero b)
  have ba : ⟪x b, x a⟫_ℝ = 0 := orth_symm ab
  have ab : ⟪x a, x b⟫_ℝ = 0 := ab
  set r := ⟪x v, x a⟫_ℝ / ⟪x a, x a⟫_ℝ with hr
  set s := ⟪x v, x b⟫_ℝ / ⟪x b, x b⟫_ℝ with hs
  have key : ⟪x v - (r • x a + s • x b), x v - (r • x a + s • x b)⟫_ℝ =
      ⟪x v, x v⟫_ℝ - (share x v a + share x v b) := by
    have va : ⟪x a, x v⟫_ℝ = ⟪x v, x a⟫_ℝ := real_inner_comm _ _
    have vb : ⟪x b, x v⟫_ℝ = ⟪x v, x b⟫_ℝ := real_inner_comm _ _
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, ab, ba, va, vb, share, hr, hs]
    field_simp
    ring
  refine ⟨by have := real_inner_self_nonneg (x := x v - (r • x a + s • x b)); linarith, fun h => ⟨r, s, ?_⟩⟩
  rw [h, sub_self] at key
  exact sub_eq_zero.1 (inner_self_eq_zero.1 key)

/-- **Triangle lemma.**  A set of active rays without a triangle can be filled for every set of horizontal 1s. -/
theorem extends_of_no_triangle (hx : IsRays x) {A : Set V} (hA : A ⊆ active x v) (ht : ¬HasTriangle x A) {S : Set V}
    (hS' : S ⊆ horizontal x v) :
    Extends x v A S := by
  classical
  let P : V → V → Prop := fun a b => b ∈ A ∧ ∃ h, Orth x v h ∧ h ∉ S ∧ Orth x a b ∧ Orth x a h ∧ Orth x b h
  let W : V → V → Prop := fun a b => share x v b < share x v a ∨ share x v b = share x v a ∧ WellOrderingRel a b
  have asym : ∀ a b, W a b → W b a → False := by
    rintro a b (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · linarith
    · linarith
    · linarith
    · exact asymm_of WellOrderingRel h' k'
  have half : ∀ a b, P a b → W a b → ⟪x v, x v⟫_ℝ ≤ 2 * share x v a := by
    rintro a b ⟨-, h, vh, -, ab, ah, bh⟩ hw
    have := share_add hx vh ab ah bh
    rcases hw with h | ⟨h, -⟩ <;> linarith
  refine ⟨{a | a ∈ A ∧ ∃ b, P a b ∧ W a b}, fun _ h => h.1, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨ha, b, pb, wb⟩ a' ⟨ha', b', pb', wb'⟩ o
    have h1 := half a b pb wb
    have h2 := half a' b' pb' wb'
    obtain ⟨h3, h4⟩ := share_le (v := v) hx o
    obtain ⟨r, s, e⟩ := h4 (by linarith)
    -- the third ray of the pair `a`, `b` is at a right angle to `a'`
    have third : ∀ {a a' b : V}, a ∈ A → a' ∈ A → Orth x a a' → P a b → (∃ r s : ℝ, x v = r • x a + s • x a') →
        a' = b := by
      rintro a a' b ha ha' o ⟨-, h, vh, -, ab, ah, bh⟩ ⟨r, s, e⟩
      have hs : s ≠ 0 := by
        rintro rfl
        rw [zero_smul, add_zero] at e
        exact (hx.not_parallel a v (hA ha).1 r) e
      have : Orth x a' h := by
        have h0 : ⟪x v, x h⟫_ℝ = 0 := vh
        have ah : ⟪x a, x h⟫_ℝ = 0 := ah
        rw [e, inner_add_left, real_inner_smul_left, real_inner_smul_left, ah, mul_zero, zero_add] at h0
        exact (mul_eq_zero.1 h0).resolve_left hs
      exact third_unique hx ah (orth_symm o) this (orth_symm ab) bh
    have e1 := third ha ha' o pb ⟨r, s, e⟩
    have e2 := third ha' ha (orth_symm o) pb' ⟨s, r, by rw [e, add_comm]⟩
    subst e1; subst e2
    exact asym _ _ wb wb'
  · rintro a ⟨ha, b, ⟨-, h, vh, hS, -, ah, -⟩, -⟩ k hk o
    have : h = k := common_unique hx (hA ha).1.symm (orth_symm vh) (orth_symm ah) (orth_symm (hS' hk)) (orth_symm o)
    exact hS (this ▸ hk)
  · intro a ha b hb c hc ab bc ac
    exact absurd ⟨a, ha, b, hb, c, hc, ab, bc, ac⟩ ht
  · intro a ha b hb h vh ab ah bh hS
    rcases lt_trichotomy (share x v a) (share x v b) with h' | h' | h'
    · exact Or.inr ⟨hb, a, ⟨ha, h, vh, hS, orth_symm ab, bh, ah⟩, Or.inl h'⟩
    · rcases trichotomous_of WellOrderingRel a b with k | k | k
      · exact Or.inl ⟨ha, b, ⟨hb, h, vh, hS, ab, ah, bh⟩, Or.inr ⟨h'.symm, k⟩⟩
      · exact absurd (k ▸ ab) (orth_irr hx b)
      · exact Or.inr ⟨hb, a, ⟨ha, h, vh, hS, orth_symm ab, bh, ah⟩, Or.inr ⟨h', k⟩⟩
    · exact Or.inl ⟨ha, b, ⟨hb, h, vh, hS, ab, ah, bh⟩, Or.inl h'⟩

end OneSide
