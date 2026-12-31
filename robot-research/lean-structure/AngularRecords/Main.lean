import AngularRecords.Reduction
import AngularRecords.Cert15
import AngularRecords.Cert16

/-!
# One full triple and at most sixteen binary pairs always extend: main theorems (math-model 056ak)

The text has fifteen pairs (`one_full_triple_sixteen`: sixteen triples).  The bounds of `Share.lean` give sixteen pairs (`one_full_triple`: seventeen triples), and
`Examples.lean` shows that seventeen pairs can prevent the extension.  No hypothesis is left.

The parts that go from rays to slopes and back follow `OneFullTriple.Rays` and `OneFullTriple.Main`.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting OneFullTriple

set_option linter.unusedSectionVars false

namespace AngularRecords

theorem FiniteCheck.mono {B B' : ℕ} (h : FiniteCheck B) (hB : B' ≤ B) : FiniteCheck B' :=
  fun x p q u h0 o1 o2 s hb h1 hu h2 h3 => h x p q u h0 o1 o2 s hb (fun i => (h1 i).trans hB) hu (fun i => (h2 i).trans (by omega)) (h3.trans (by omega))

/-! ### Slopes in the plane orthogonal to a unit vector -/

section General

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {e v y : H}

theorem slope_orth (he : ‖e‖ = 1) (hy : ⟪e, y⟫_ℝ ≠ 0) : ⟪e, OneFullTriple.slope e y⟫_ℝ = 0 := by
  unfold OneFullTriple.slope
  rw [inner_sub_right, real_inner_smul_right, inv_mul_cancel₀ hy, real_inner_self_eq_norm_sq, he]; norm_num

/-- A plane is `ℂ`. -/
theorem exists_iso {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] (h : Module.finrank ℝ P = 2) : Nonempty (P ≃ₗᵢ[ℝ] ℂ) := by
  have : FiniteDimensional ℝ P := Module.finite_of_finrank_pos (by omega)
  exact ⟨((stdOrthonormalBasis ℝ P).reindex (finCongr h)).equiv Complex.orthonormalBasisOneI (Equiv.refl _)⟩

/-- **Some root can be selected**: at most `B` pairs and a full triple, all in the plane orthogonal to `e`. -/
theorem exists_root {B : ℕ} (hB : FiniteCheck B) (hH : Module.finrank ℝ H = 3) (he : ‖e‖ = 1) {A : Finset H} (A0 : (0 : H) ∉ A) (Ao : ∀ T ∈ A, ⟪e, T⟫_ℝ = 0)
    (cA : A.card ≤ B) {a b k : H} (ha : ⟪e, a⟫_ℝ = 0) (hb : ⟪e, b⟫_ℝ = 0) (hk : ⟪e, k⟫_ℝ = 0) (t : Triple a b k) : ¬Blocks A a ∨ ¬Blocks A b ∨ ¬Blocks A k := by
  classical
  let U : Submodule ℝ H := (ℝ ∙ e)ᗮ
  have mU : ∀ {x : H}, ⟪e, x⟫_ℝ = 0 → x ∈ U := fun h => Submodule.mem_orthogonal_singleton_iff_inner_right.2 h
  have : FiniteDimensional ℝ H := Module.finite_of_finrank_pos (by omega)
  have rk : Module.finrank ℝ U = 2 := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton (by rintro rfl; simp at he), hH] at h1
    change 1 + Module.finrank ℝ U = 3 at h1
    omega
  obtain ⟨L⟩ := exists_iso rk
  let A' : Finset U := A.attach.image fun T => ⟨T.1, mU (Ao T.1 T.2)⟩
  have down : ∀ r : U, Blocks A (r : H) → Blocks A' r := by
    intro r h c hc hr
    obtain ⟨T, hT, h1, h2⟩ := h ((↑) '' c) (by rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩; exact hc u hu w hw) ⟨r, hr, rfl⟩
    refine ⟨⟨T, mU (Ao T hT)⟩, Finset.mem_image.2 ⟨⟨T, hT⟩, Finset.mem_attach _ _, rfl⟩, fun h => h1 ⟨_, h, rfl⟩, fun h => h2 ⟨_, h, rfl⟩⟩
  have A0' : (0 : ℂ) ∉ A'.image L := by
    intro h
    obtain ⟨x, hx, h⟩ := Finset.mem_image.1 h
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hx
    have := congrArg Subtype.val (L.map_eq_zero_iff.1 h)
    exact A0 (by rw [← show (T : H) = 0 from this]; exact T.2)
  have t' : Triple (⟨a, mU ha⟩ : U) ⟨b, mU hb⟩ ⟨k, mU hk⟩ := ⟨t.ab, t.ak, t.bk, t.sum⟩
  have main := reduce_plane hB A0' (Finset.card_image_le.trans (Finset.card_image_le.trans (by rw [Finset.card_attach]; exact cA))) (triple_map L t')
  exact main.imp (fun h h' => h (blocks_map L (down ⟨a, mU ha⟩ h'))) (Or.imp (fun h h' => h (blocks_map L (down ⟨b, mU hb⟩ h'))) fun h h' => h (blocks_map L (down ⟨k, mU hk⟩ h')))

/-- **From rays to slopes** (`OneFullTriple.lift`, with the additional information that the slopes lie in the plane orthogonal to `e`).  The bases with two active rays give a list `A` of binary pairs; a set `c` of slopes without conflict that meets
all these pairs, and all bases with more active rays, gives a selection of rays with `e`. -/
theorem lift_plane (he : ‖e‖ = 1) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans e t) :
    ∃ A : Finset H, A.card ≤ (pairSets e F).card ∧ (0 : H) ∉ A ∧ (∀ T ∈ A, ⟪e, T⟫_ℝ = 0) ∧ ∀ c : Set H, Free c → (∀ T ∈ A, T ∈ c ∨ opp T ∈ c) →
      (∀ t ∈ F, 3 ≤ (active e t).card → ∃ y ∈ active e t, OneFullTriple.slope e y ∈ c) →
      ∃ c' : H → Prop, IsSelection c' ∧ c' e ∧ (∀ y, ⟪e, y⟫_ℝ ≠ 0 → OneFullTriple.slope e y ∈ c → c' y) ∧ ∀ t ∈ F, ∃! y, y ∈ t ∧ c' y := by
  classical
  have ee : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have act : ∀ t y, y ∈ active e t ↔ y ∈ t ∧ ⟪e, y⟫_ℝ ≠ 0 := fun t y => Finset.mem_filter
  -- every base with two active rays gives a binary pair
  have pair : ∀ t ∈ pairSets e F, ∃ T : H, T ≠ 0 ∧ ⟪e, T⟫_ℝ = 0 ∧ ∀ c : Set H, (T ∈ c ∨ opp T ∈ c) → ∃ y ∈ active e t, OneFullTriple.slope e y ∈ c := by
    intro t ht
    obtain ⟨ht, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨y, z, ne, hyz⟩ := Finset.card_eq_two.1 h2
    have s := sum_overlap he (hF t ht)
    have my := (act t y).1 (by rw [hyz]; simp)
    have mz := (act t z).1 (by rw [hyz]; simp)
    rw [hyz, Finset.sum_pair ne] at s
    have c := (slope_conflict he my.2 mz.2).2 ((hF t ht).orth y my.1 z mz.1 ne)
    have o := eq_opp_of_sum c s
    refine ⟨OneFullTriple.slope e y, ?_, slope_orth he my.2, fun c h => ?_⟩
    · intro h0
      rw [h0] at c
      simp [Conflict] at c
    · rcases h with h | h
      · exact ⟨y, by rw [hyz]; simp, h⟩
      · exact ⟨z, by rw [hyz]; simp, by rwa [o]⟩
  choose! T T0 To hT using pair
  refine ⟨(pairSets e F).image T, Finset.card_image_le, fun h => ?_, fun S hS => ?_, fun c hc hA h3 => ?_⟩
  · obtain ⟨t, ht, h⟩ := Finset.mem_image.1 h
    exact T0 t ht h
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hS
    exact To t ht
  have hc := zero_free hc
  have sel : IsSelection fun y => ⟪e, y⟫_ℝ ≠ 0 ∧ OneFullTriple.slope e y ∈ insert 0 c := by
    refine ⟨fun r y hr => ?_, fun y z _ _ hyz h => ?_⟩
    · simp only [slope_smul hr, real_inner_smul_right, mul_ne_zero_iff]
      tauto
    · exact hc _ h.1.2 _ h.2.2 ((slope_conflict he h.1.1 h.2.1).2 hyz)
  refine ⟨_, sel, ⟨by rw [ee]; exact one_ne_zero, Or.inl (by unfold OneFullTriple.slope; rw [ee]; simp)⟩, fun y h h' => ⟨h, Or.inr h'⟩, fun t ht => ?_⟩
  have s := sum_overlap he (hF t ht)
  have no0 : (active e t).card ≠ 0 := by
    intro h
    rw [Finset.card_eq_zero.1 h] at s
    simp at s
  have ex : ∃ y ∈ active e t, OneFullTriple.slope e y ∈ insert 0 c := by
    by_cases h : (active e t).card = 1
    · obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h
      rw [hy, Finset.sum_singleton] at s
      refine ⟨y, by rw [hy]; exact Finset.mem_singleton_self y, Or.inl ?_⟩
      have h0 : ‖OneFullTriple.slope e y‖ ^ 2 = 0 := by rw [sq_eq, s]; norm_num
      rwa [sq_eq_zero_iff, norm_eq_zero] at h0
    · obtain ⟨y, h1, h2⟩ : ∃ y ∈ active e t, OneFullTriple.slope e y ∈ c := by
        by_cases h2 : (active e t).card = 2
        · have m : t ∈ pairSets e F := Finset.mem_filter.2 ⟨ht, h2⟩
          exact hT t m c (hA _ (Finset.mem_image_of_mem T m))
        · exact h3 t ht (by omega)
      exact ⟨y, h1, Or.inr h2⟩
  obtain ⟨y, h1, h2⟩ := ex
  have h1 := (act t y).1 h1
  refine ⟨y, ⟨h1.1, h1.2, h2⟩, fun z hz => ?_⟩
  by_contra hne
  exact sel.orth z y ((hF t ht).ne_zero z hz.1) ((hF t ht).ne_zero y h1.1) ((hF t ht).orth z hz.1 y h1.1 hne) ⟨hz.2, h1.2, h2⟩

/-- **The general theorem in dimension three, for a unit vector.** -/
theorem select_unit {B : ℕ} (hB : FiniteCheck B) (hH : Module.finrank ℝ H = 3) (he : ‖e‖ = 1) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans e t) (h3 : ∀ t ∈ F, (active e t).card ≤ 3)
    (h1 : ∀ s ∈ F, ∀ t ∈ F, (active e s).card = 3 → (active e t).card = 3 → s = t)
    (h9 : (∃ t ∈ F, (active e t).card = 3) → (pairSets e F).card ≤ B) :
    ∃ c : H → Prop, IsSelection c ∧ c e ∧ ∀ t ∈ F, ∃! y, y ∈ t ∧ c y := by
  classical
  have act : ∀ t y, y ∈ active e t ↔ y ∈ t ∧ ⟪e, y⟫_ℝ ≠ 0 := fun t y => Finset.mem_filter
  obtain ⟨A, cA, A0, Ao, hl⟩ := lift_plane he F hF
  suffices ∃ c : Set H, Free c ∧ (∀ T ∈ A, T ∈ c ∨ opp T ∈ c) ∧ ∀ t ∈ F, 3 ≤ (active e t).card → ∃ y ∈ active e t, OneFullTriple.slope e y ∈ c by
    obtain ⟨c, c1, c2, c3⟩ := this
    obtain ⟨c', h1, h2, -, h4⟩ := hl c c1 c2 c3
    exact ⟨c', h1, h2, h4⟩
  by_cases full : ∃ t ∈ F, (active e t).card = 3
  · obtain ⟨t, ht, t3⟩ := full
    have cA := cA.trans (h9 ⟨t, ht, t3⟩)
    obtain ⟨y1, y2, y3, n12, n13, n23, hy⟩ := Finset.card_eq_three.1 t3
    have s := sum_overlap he (hF t ht)
    have m1 := (act t y1).1 (by rw [hy]; simp)
    have m2 := (act t y2).1 (by rw [hy]; simp)
    have m3 := (act t y3).1 (by rw [hy]; simp)
    rw [hy, Finset.sum_insert (by simp [n12, n13]), Finset.sum_pair n23, ← add_assoc] at s
    have O := (hF t ht).orth
    have tr : Triple (OneFullTriple.slope e y1) (OneFullTriple.slope e y2) (OneFullTriple.slope e y3) :=
      ⟨(slope_conflict he m1.2 m2.2).2 (O _ m1.1 _ m2.1 n12), (slope_conflict he m1.2 m3.2).2 (O _ m1.1 _ m3.1 n13),
        (slope_conflict he m2.2 m3.2).2 (O _ m2.1 _ m3.1 n23), s⟩
    have : ∃ y ∈ active e t, ¬Blocks A (OneFullTriple.slope e y) := by
      rcases exists_root hB hH he A0 Ao cA (slope_orth he m1.2) (slope_orth he m2.2) (slope_orth he m3.2) tr with h | h | h
      exacts [⟨y1, by rw [hy]; simp, h⟩, ⟨y2, by rw [hy]; simp, h⟩, ⟨y3, by rw [hy]; simp, h⟩]
    obtain ⟨y, my, hb⟩ := this
    obtain ⟨c, c1, c2, c3⟩ := not_blocks_iff hb
    refine ⟨c, c1, c3, fun s hs ns => ?_⟩
    rw [h1 s hs t ht (le_antisymm (h3 s hs) ns) t3]
    exact ⟨y, my, c2⟩
  · obtain ⟨c, c1, -, c3⟩ := not_blocks_iff fun h : Blocks A 0 => h.ne_zero A0 rfl
    exact ⟨c, c1, c3, fun s hs ns => absurd ⟨s, hs, le_antisymm (h3 s hs) ns⟩ full⟩

/-- **The general theorem** in a three-dimensional real inner product space `H`, from the finite check for `B`.  Let `v ≠ 0`, and let `F` be a finite list of orthogonal sets, each with
`v` in its span and with at most three members that are not orthogonal to `v`; at most one of them has three.  If there is such a
one, let at most `B` members of `F` have exactly two rays that are not orthogonal to `v`.  Then some selection of rays contains
`v` and exactly one ray of every member of `F`. -/
theorem select {B : ℕ} (hB : FiniteCheck B) (hH : Module.finrank ℝ H = 3) (hv : v ≠ 0) (F : Finset (Finset H)) (hF : ∀ t ∈ F, Spans v t) (h3 : ∀ t ∈ F, (active v t).card ≤ 3)
    (h1 : ∀ s ∈ F, ∀ t ∈ F, (active v s).card = 3 → (active v t).card = 3 → s = t)
    (h8 : (∃ t ∈ F, (active v t).card = 3) → (pairSets v F).card ≤ B) :
    ∃ c : H → Prop, IsSelection c ∧ c v ∧ ∀ t ∈ F, ∃! y, y ∈ t ∧ c y := by
  have n0 := norm_pos_iff.2 hv
  have i0 := inv_ne_zero n0.ne'
  obtain ⟨c, h, hc, hm⟩ := select_unit hB hH (e := ‖v‖⁻¹ • v) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']) F
    (fun t ht => ⟨(hF t ht).ne_zero, (hF t ht).orth, Submodule.smul_mem _ _ (hF t ht).span⟩) (by simpa only [active_smul i0] using h3)
    (by simpa only [active_smul i0] using h1) (by simpa only [pairSets, active_smul i0] using h8)
  exact ⟨c, h, (h.line _ v i0).1 hc, hm⟩

/-- With one full member, a list of at most `B + 1` has at most `B` binary pairs. -/
theorem pairs_le {B : ℕ} {F : Finset (Finset H)} (h : ∃ t ∈ F, (active v t).card = 3) (h9 : F.card ≤ B + 1) : (pairSets v F).card ≤ B := by
  classical
  obtain ⟨t, ht, t3⟩ := h
  have : (pairSets v F).card ≤ (F.erase t).card := Finset.card_le_card fun s hs => by
    obtain ⟨hs, s2⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_erase.2 ⟨by rintro rfl; omega, hs⟩
  rw [Finset.card_erase_of_mem ht] at this
  omega

end General

/-! ### Three dimensions -/

/-- **The theorem for at most `B` pairs, from the finite check for `B`** (stated for `B + 1` triples, the full one included). -/
theorem one_full_of_check {B : ℕ} (hB : FiniteCheck B) {v : E} (hv : v ≠ 0) {n : ℕ} (hn : n ≤ B + 1) (b : Fin n → Fin 3 → E) (hb : ∀ i, TenRequired.IsBase (b i))
    (h1 : ∀ i j, (∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v) → (∀ k, ⟪v, b j k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b j k ≠ r • v) → i = j) :
    ∃ c : E → Prop, TenRequired.IsColouring c ∧ c v ∧ ∀ i, ∃! k, c (b i k) := by
  classical
  have inj : ∀ i, Function.Injective (b i) := by
    intro i k l e
    by_contra hne
    have := (hb i).orth k l hne
    rw [e, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at this
    exact (hb i).ne_zero l this
  have c3 : ∀ i, (Finset.univ.image (b i)).card = 3 := fun i => by rw [Finset.card_image_of_injective _ (inj i)]; simp
  have full : ∀ i, (active v (Finset.univ.image (b i))).card = 3 → ∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v := by
    intro i h
    have e : active v (Finset.univ.image (b i)) = Finset.univ.image (b i) := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h, c3])
    have a : ∀ k, ⟪v, b i k⟫_ℝ ≠ 0 := fun k => (Finset.mem_filter.1 (show b i k ∈ active _ _ from e ▸ Finset.mem_image_of_mem (b i) (Finset.mem_univ k))).2
    refine fun k => ⟨a k, fun r hr => a (k + 1) ?_⟩
    have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at hr; exact (hb i).ne_zero k hr
    have := (hb i).orth k (k + 1) ((by decide : ∀ k : Fin 3, k ≠ k + 1) k)
    rw [hr, real_inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left r0
  obtain ⟨c, h, hc, hm⟩ := select hB (by simp) hv (Finset.univ.image fun i => Finset.univ.image (b i))
    (fun t ht => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact spans_of_base (hb i) v)
    (fun t ht => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact (Finset.card_filter_le _ _).trans (c3 i).le)
    (fun s hs t ht h h' => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ht
      rw [h1 i j (full i h) (full j h')])
    fun h => pairs_le h (Finset.card_image_le.trans (by simpa using hn))
  refine ⟨c, ⟨h.line, h.orth⟩, hc, fun i => ?_⟩
  obtain ⟨y, ⟨hy, cy⟩, u⟩ := hm _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨k, cy, fun l hl => inj i (u _ ⟨Finset.mem_image_of_mem _ (Finset.mem_univ l), hl⟩)⟩

/-- **Math-model 056ak.**  A ray `v` of ℝ³ and a list of at most sixteen orthogonal triples (they may share rays or coincide), of which at
most one consists entirely of rays distinct from `v` and not orthogonal to `v`.  Then there is a colouring of all rays of ℝ³, no two
orthogonal rays selected, in which `v` is selected and exactly one ray of every listed triple is. -/
theorem one_full_triple_sixteen {v : E} (hv : v ≠ 0) {n : ℕ} (hn : n ≤ 16) (b : Fin n → Fin 3 → E) (hb : ∀ i, TenRequired.IsBase (b i))
    (h1 : ∀ i j, (∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v) → (∀ k, ⟪v, b j k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b j k ≠ r • v) → i = j) :
    ∃ c : E → Prop, TenRequired.IsColouring c ∧ c v ∧ ∀ i, ∃! k, c (b i k) :=
  one_full_of_check finiteCheck_fifteen hv hn b hb h1

/-- **Seventeen triples.**  A ray `v` of ℝ³ and a list of at most SEVENTEEN orthogonal triples (they may share rays or coincide), of which at
most one consists entirely of rays distinct from `v` and not orthogonal to `v`.  Then there is a colouring of all rays of ℝ³, no two
orthogonal rays selected, in which `v` is selected and exactly one ray of every listed triple is.
The number is best possible: `eighteen` in `Examples.lean`. -/
theorem one_full_triple {v : E} (hv : v ≠ 0) {n : ℕ} (hn : n ≤ 17) (b : Fin n → Fin 3 → E) (hb : ∀ i, TenRequired.IsBase (b i))
    (h1 : ∀ i j, (∀ k, ⟪v, b i k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b i k ≠ r • v) → (∀ k, ⟪v, b j k⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, b j k ≠ r • v) → i = j) :
    ∃ c : E → Prop, TenRequired.IsColouring c ∧ c v ∧ ∀ i, ∃! k, c (b i k) :=
  one_full_of_check finiteCheck_sixteen hv hn b hb h1

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)}

open Classical in
/-- Both cases together: at most one full base, and at most `B + 1` bases if there is a full one. -/
theorem not_forces_of_check {B : ℕ} (hB : FiniteCheck B) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : (∃ t ∈ F, IsFull x v t) → F.card ≤ B + 1)
    (h1 : (F.filter (IsFull x v)).card ≤ 1) : ¬Forces x F v := by
  have inj : Function.Injective x := fun a b h => by
    by_contra hne
    exact hx.not_parallel a b hne 1 (by rw [one_smul, h])
  have orth : ∀ t ∈ F, ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪x a, x b⟫_ℝ = 0 := fun t ht a ha b hb ne => ((hF t ht).isClique ha hb ne).2
  have full : ∀ t ∈ F, (active (x v) (t.image x)).card = 3 → IsFull x v t := by
    intro t ht h a ha
    have c3 : (t.image x).card = 3 := by rw [Finset.card_image_of_injective _ inj]; exact (hF t ht).card_eq
    have e : active (x v) (t.image x) = t.image x := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h, c3])
    have act : ∀ a ∈ t, ⟪x v, x a⟫_ℝ ≠ 0 := fun a ha => (Finset.mem_filter.1 (show x a ∈ active _ _ from e ▸ Finset.mem_image_of_mem x ha)).2
    refine ⟨?_, act a ha⟩
    rintro rfl
    obtain ⟨b, hb, ne⟩ := Finset.exists_mem_ne (by rw [(hF t ht).card_eq]; norm_num) a
    exact act b hb (orth t ht a ha b hb ne.symm)
  obtain ⟨c, h, hc, hm⟩ := select hB (by simp) (hx.ne_zero v) (F.image fun t => t.image x)
    (fun t ht => by
      replace ht := Finset.mem_image.1 ht
      obtain ⟨t, ht, rfl⟩ := ht
      obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 (hF t ht).card_eq
      have O := orth _ ht
      have hb : TenRequired.IsBase ![x a, x b, x d] := by
        have h1 := O a (by simp) b (by simp) ab
        have h2 := O a (by simp) d (by simp) ad
        have h3 := O b (by simp) d (by simp) bd
        refine ⟨fun k => by fin_cases k <;> exact hx.ne_zero _, fun k l hkl => ?_⟩
        fin_cases k <;> fin_cases l
        exacts [absurd rfl hkl, h1, h2, (real_inner_comm _ _).trans h1, absurd rfl hkl, h3, (real_inner_comm _ _).trans h2,
          (real_inner_comm _ _).trans h3, absurd rfl hkl]
      have := spans_of_base hb (x v)
      convert this using 1
      ext y
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and, Fin.exists_fin_succ, exists_eq_or_imp,
        exists_eq_left]
      simp)
    (fun t ht => by
      replace ht := Finset.mem_image.1 ht
      obtain ⟨t, ht, rfl⟩ := ht
      exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (hF t ht).card_eq.le))
    (fun s hs t ht h h' => by
      replace hs := Finset.mem_image.1 hs
      obtain ⟨s, hs, rfl⟩ := hs
      replace ht := Finset.mem_image.1 ht
      obtain ⟨t, ht, rfl⟩ := ht
      rw [Finset.card_le_one.1 h1 s (Finset.mem_filter.2 ⟨hs, full s hs h⟩) t (Finset.mem_filter.2 ⟨ht, full t ht h'⟩)])
    fun ⟨t, ht, h⟩ => pairs_le ⟨t, ht, h⟩ <| by
      replace ht := Finset.mem_image.1 ht
      obtain ⟨t, ht, rfl⟩ := ht
      exact Finset.card_image_le.trans (h9 ⟨t, ht, full t ht h⟩)
  intro hf
  obtain ⟨t, ht, miss⟩ := hf {a | c (x a)} (fun a ha b hb _ hab => h.orth _ _ (hx.ne_zero a) (hx.ne_zero b) hab ⟨ha, hb⟩) hc
  obtain ⟨y, ⟨hy, cy⟩, -⟩ := hm _ (Finset.mem_image_of_mem _ ht)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
  exact miss a ha cy

open Classical in
/-- **In the terms of `Cutting`**: at most 17 bases, of which at most one is full, do not forbid `v` at one.
(Bases through `v` are allowed.) -/
theorem not_forces (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 17) (h1 : (F.filter (IsFull x v)).card ≤ 1) : ¬Forces x F v :=
  not_forces_of_check finiteCheck_sixteen hx hF (fun _ => h9) h1

open Classical in
/-- **Corollary**: 17 bases (or fewer) that forbid `v` at one contain at least two full ones.  Any number of rays. -/
theorem two_full (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h9 : F.card ≤ 17) (hf : Forces x F v) : 2 ≤ (F.filter (IsFull x v)).card := by
  by_contra h
  exact not_forces hx hF h9 (by omega) hf

open Classical in
/-- **Corollary**: bases that forbid `v` at one, with just one full base, contain at least 17 others that are not full and miss `v`
(each leaves a pair of active choices). -/
theorem seventeen_pairs (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (hf : Forces x F v) (h1 : (F.filter (IsFull x v)).card = 1) :
    17 ≤ (F.filter fun t => ¬IsFull x v t ∧ v ∉ t).card := by
  by_contra h
  have e : F.filter (fun t => v ∉ t) = F.filter (IsFull x v) ∪ F.filter fun t => ¬IsFull x v t ∧ v ∉ t := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    have : IsFull x v t → v ∉ t := fun h hv => (h v hv).1 rfl
    tauto
  have c := Finset.card_union_le (F.filter (IsFull x v)) (F.filter fun t => ¬IsFull x v t ∧ v ∉ t)
  rw [← e] at c
  refine not_forces (v := v) (F := F.filter fun t => v ∉ t) hx (fun t ht => hF t (Finset.mem_filter.1 ht).1) (by omega) ?_ fun d hd hv => ?_
  · refine le_trans (Finset.card_le_card fun t ht => ?_) h1.le
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 h1).1, h2⟩
  · obtain ⟨t, ht, hm⟩ := hf d hd hv
    exact ⟨t, by simpa using ⟨ht, fun h => hm v h hv⟩, hm⟩

end AngularRecords
