import SignField.Octant
import SignField.SixRays
import RealEmbeddings.Main

/-!
# A deletion colouring sees the whole field up to one square root: main theorems of 064h and 064i

The theorems of 049l are in `Signs.lean`, the example of degree four in `SixRays.lean`, the sign rules of 056by7 in `FrameSigns.lean`.
`F = cosField x`, `L = partField x S`, `E = signField L x S`.  The only hypothesis that is not proved here is `ThroughThirtyOne` (064g), and only where it is written.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField OneFailure SevenPairs

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {v : V} {F : Fin 3 → V}

/-! ### One missed base, any number of rays, no computer search -/

/-- If some axis of the missed base has two neighbours in `S`, then `S` alone reaches every ray. -/
theorem reached_of_two_blockers (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) {i : Fin 3} (hr : reached x (insert (F i) S) = Set.univ) {j : Fin 3} {a b : V}
    (ha : a ∈ blockers (orthGraph x) S (F j)) (hb : b ∈ blockers (orthGraph x) S (F j)) (ab : a ≠ b) : reached x S = Set.univ := by
  have sub : S ⊆ reached x S := fun v hv => .start v hv
  have al := axes_reached hx h sub (i := j) (.perp _ a b (.start a ha.1) (.start b hb.1) ab ha.2 hb.2) i
  exact Set.eq_univ_of_univ_subset (hr ▸ reached_mono fun v hv => by
    rcases hv with rfl | hv
    exacts [al, sub hv])

/-- **One missed base, `S` generates: `F = E`**, at most one square root. -/
theorem field_of_alone (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hr : reached x S = Set.univ) :
    cosField x = signField (partField x S) x S ∧ OneRoot (partField x S) (cosField x) := by
  obtain ⟨hz, hn⟩ := zero_label hx h (L := partField x S) le_rfl
  have sel := selection_of_indep hx h.indep
  have e := field_eq_sign hx hn sel hr
  exact ⟨e, by rw [e]; exact one_root_of_zero sel le_rfl hz⟩

/-- **The dichotomy of the exact test.**  `x` any Kochen-Specker system (also infinite), `S` independent and meeting every base except `F`; `S` with one axis of `F` reaches every ray.
Either `S` alone reaches every ray and `F = E`; or it does not, every axis has exactly one blocker, and `E = L`. -/
theorem exact_test (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) {i : Fin 3} (hr : reached x (insert (F i) S) = Set.univ) :
    (reached x S = Set.univ ∧ cosField x = signField (partField x S) x S) ∨
    (reached x S ≠ Set.univ ∧ (∀ j, ∃ s, ∀ a, a ∈ blockers (orthGraph x) S (F j) ↔ a = s) ∧ signField (partField x S) x S = partField x S) := by
  by_cases k : reached x S = Set.univ
  · exact Or.inl ⟨k, (field_of_alone hx h k).1⟩
  · choose u hu using blockers_nonempty (square_of_ks hx) h (noColouring_of_ks hx)
    have one : ∀ j a, a ∈ blockers (orthGraph x) S (F j) ↔ a = u j := fun j a =>
      ⟨fun ha => by by_contra n; exact k (reached_of_two_blockers hx h hr ha (hu j) n), fun e => e ▸ hu j⟩
    exact Or.inr ⟨k, fun j => ⟨u j, one j⟩, sign_eq_single hx h le_rfl (one 0)⟩

/-- **One missed base: at most one square root.** -/
theorem one_missed_base (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) {i : Fin 3} (hr : reached x (insert (F i) S) = Set.univ) : OneRoot (partField x S) (cosField x) := by
  rcases exact_test hx h hr with ⟨k, -⟩ | ⟨-, -, e⟩
  · exact (field_of_alone hx h k).2
  · choose u hu using blockers_nonempty (square_of_ks hx) h (noColouring_of_ks hx)
    obtain ⟨r, r2, le, -⟩ := root_of_axis hx h hr hu
    have le' := le 1 (by rw [e]; exact le_antisymm (le_adjoinTwo _ _ _) (adjoinTwo_le le_rfl (Subfield.one_mem _) (Subfield.one_mem _)))
    exact oneRoot_between r2 IslandField.partField_le_cosField (le'.trans (adjoinTwo_le (le_adjoinTwo _ _ _) (Subfield.one_mem _) left_mem))

/-- **`F = L`** if `S` generates and some axis of the missed base has a single blocker. -/
theorem field_eq_of_single (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) (hr : reached x S = Set.univ) {i : Fin 3} {s : V}
    (hs : ∀ a, a ∈ blockers (orthGraph x) S (F i) ↔ a = s) : cosField x = partField x S := by
  rw [(field_of_alone hx h hr).1, sign_eq_single hx h le_rfl hs]

/-- **`F = L(√D)`**, `D = (1−p−q−r)² − 4pqr` for the squared cosines `p, q, r` of three linearly independent blockers, if some axis has a single blocker. -/
theorem field_eq_disc (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) {i : Fin 3} (hr : reached x (insert (F i) S) = Set.univ) {j : Fin 3} {s : V}
    (hs : ∀ a, a ∈ blockers (orthGraph x) S (F j) ↔ a = s) {u : Fin 3 → V} (hu : ∀ i, u i ∈ blockers (orthGraph x) S (F i)) (li : LinearIndependent ℝ (fun i => x (u i))) :
    cosField x = rootsField (partField x S) {IslandField.discOf x (u 0) (u 1) (u 2)} := by
  obtain ⟨r, -, le, k⟩ := root_of_axis hx h hr hu
  obtain ⟨er, rF⟩ := k li
  have e := sign_eq_single hx h (L := partField x S) le_rfl hs
  have le' := le 1 (by rw [e]; exact le_antisymm (le_adjoinTwo _ _ _) (adjoinTwo_le le_rfl (Subfield.one_mem _) (Subfield.one_mem _)))
  refine le_antisymm (le'.trans (adjoinTwo_le (fun z hz => Subfield.subset_closure (Or.inl hz)) (Subfield.one_mem _) (Subfield.subset_closure (Or.inr ⟨_, rfl, er.symm⟩)))) ?_
  refine Subfield.closure_le.2 ?_
  rintro z (hz | ⟨_, rfl, rfl⟩)
  · exact IslandField.partField_le_cosField hz
  · exact er ▸ rF

/-! ### Every ray in at least two bases: no hypothesis, any finite number of rays -/

/-- **No ray in only one base: `F = L`.**  `x` a finite Kochen-Specker system in which every ray is in at least two bases; `v` a ray that is in at most four bases, or else every ray
is in at least three.  `S` a colouring after deleting `v`.  Then `S` alone reaches every ray, and its squared cosines generate the whole field. -/
theorem no_private_ray [Fintype V] (hx : IsKS x) (h2 : ∀ w, 2 ≤ mult (orthGraph x) w) (hv : mult (orthGraph x) v ≤ 4 ∨ ∀ w, 3 ≤ mult (orthGraph x) w)
    (d : DeletionColouring (orthGraph x) S v) : reached x S = Set.univ ∧ cosField x = partField x S := by
  obtain ⟨s, a, b, m⟩ := exists_middle hx d h2 hv
  have r := reached_all hx d h2
  exact ⟨r, by rw [field_eq_sign hx (Middle.spans hx m) (selection_of_indep hx d.indep) r, sign_eq_deletion hx h2 d le_rfl m]⟩

/-! ### At most 31 rays -/

/-- **Theorem of 064i** (with the reconstruction of 064h).  `x` ray-critical, at most 31 rays; `v` in as few bases as possible; `S` any colouring after deleting `v`.
1. `S` and `v` reach every ray.  2. **`F` arises from `L` by at most one square root.**  3. If every ray is in at least two bases, `S` alone reaches every ray and `F = L`.
4. If `S` alone reaches every ray, `F = E`.  5. Otherwise `S` misses exactly one base, each of its rays has exactly one blocker, and `E = L`.
064g is used only when `v` is in a single base. -/
theorem deletion_colouring [Fintype V] (h31 : ThroughThirtyOne) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (hmin : ∀ w, mult (orthGraph x) v ≤ mult (orthGraph x) w)
    (d : DeletionColouring (orthGraph x) S v) :
    reached x (insert v S) = Set.univ ∧ OneRoot (partField x S) (cosField x) ∧
    ((∀ w, 2 ≤ mult (orthGraph x) w) → reached x S = Set.univ ∧ cosField x = partField x S) ∧
    (reached x S = Set.univ → cosField x = signField (partField x S) x S) ∧
    (reached x S ≠ Set.univ → signField (partField x S) x S = partField x S ∧
      ∃ F : Fin 3 → V, F 0 = v ∧ IsOneFailure (orthGraph x) S F ∧ ∀ j, ∃ s, ∀ a, a ∈ blockers (orthGraph x) S (F j) ↔ a = s) := by
  have hx := hc.ks
  have big : (∀ w, 2 ≤ mult (orthGraph x) w) → reached x S = Set.univ ∧ cosField x = partField x S := fun h2 =>
    no_private_ray hx h2 (v := v) (S := S) (by
      by_cases k : mult (orthGraph x) v ≤ 4
      · exact Or.inl k
      · exact Or.inr fun w => by have := hmin w; omega) d
  by_cases h2 : ∀ w, 2 ≤ mult (orthGraph x) w
  · obtain ⟨r, e⟩ := big h2
    refine ⟨Set.eq_univ_of_univ_subset (r ▸ reached_mono fun w hw => .start w (Or.inr hw)), ?_, big, fun _ => ?_, fun k => absurd r k⟩
    · rw [e]; exact oneRoot_between (s := 1) (by simp) le_rfl (le_adjoinTwo _ _ _)
    · exact le_antisymm (e.le.trans le_signField) (signField_le_cosField hx S IslandField.partField_le_cosField)
  · push Not at h2
    obtain ⟨w, hw⟩ := h2
    have le := hmin w
    have pos : 1 ≤ mult (orthGraph x) v := by
      classical
      obtain ⟨a, b, h1, h2, h3⟩ := Critical.in_triangle ⟨hx.uncol, hc.needed⟩ v
      rw [mult_eq]
      exact Finset.card_pos.2 ⟨{v, a, b}, Cutting.mem_through.2 ⟨clique_of_base ⟨h1, h2, h3⟩, by simp⟩⟩
    obtain ⟨F, e, hF⟩ := oneFailure_of_private hx d (by omega)
    have r := h31 V x hc n S F hF 0
    refine ⟨by rw [← e]; exact r, one_missed_base hx hF r, big, fun k => (field_of_alone hx hF k).1, fun k => ?_⟩
    obtain ⟨-, s, t⟩ := (exact_test hx hF r).resolve_left fun c => k c.1
    exact ⟨t, F, e, hF, s⟩

/-- **Any independent set that misses just one base**, at most 31 rays (no colouring after deletion is needed). -/
theorem one_missed_base_31 [Fintype V] (h31 : ThroughThirtyOne) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (h : IsOneFailure (orthGraph x) S F) :
    (∀ i, reached x (insert (F i) S) = Set.univ) ∧ OneRoot (partField x S) (cosField x) :=
  ⟨h31 V x hc n S F h, one_missed_base hc.ks h (h31 V x hc n S F h 0)⟩

/-! ### Consequences -/

/-- If `F` has odd degree over the rational numbers and arises from `L ≤ F` by at most one square root, then `F = L`. -/
theorem OneRoot.eq_of_odd {L K : Subfield ℝ} (h : OneRoot L K) (hL : L ≤ K) (o : _root_.Odd ((⊥ : Subfield ℝ).relfinrank K)) : K = L := by
  have m := Subfield.relfinrank_mul_relfinrank (bot_le : (⊥ : Subfield ℝ) ≤ L) hL
  rw [← m] at o
  have o' := (Nat.odd_mul.1 o).2
  rcases h.degree with e | e
  · exact le_antisymm (Subfield.relfinrank_eq_one_iff.1 e) hL
  · rw [e] at o'; exact absurd o' (by decide)

/-- `L(√A)` with `A ≥ 0` in `L`. -/
theorem OneRoot.root {L K : Subfield ℝ} (h : OneRoot L K) : ∃ A ∈ L, 0 ≤ A ∧ K = rootsField L {A} := by
  obtain ⟨s, s2, rfl⟩ := h
  refine ⟨s ^ 2, s2, sq_nonneg s, le_antisymm (adjoinTwo_le (fun z hz => Subfield.subset_closure (Or.inl hz)) ?_ (Subfield.one_mem _)) (Subfield.closure_le.2 ?_)⟩
  · have : √(s ^ 2) ∈ rootsField L {s ^ 2} := Subfield.subset_closure (Or.inr ⟨_, rfl, rfl⟩)
    rw [Real.sqrt_sq_eq_abs] at this
    rcases abs_choice s with e | e <;> rw [e] at this
    exacts [this, by simpa using Subfield.neg_mem _ this]
  · rintro z (hz | ⟨_, rfl, rfl⟩)
    · exact le_adjoinTwo _ _ _ hz
    · rw [Real.sqrt_sq_eq_abs]
      rcases abs_choice s with e | e <;> rw [e]
      exacts [left_mem, Subfield.neg_mem _ left_mem]

/-- **Odd degree**: every deletion colouring at a ray in as few bases as possible gives the whole field. -/
theorem odd_degree [Fintype V] (h31 : ThroughThirtyOne) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (hmin : ∀ w, mult (orthGraph x) v ≤ mult (orthGraph x) w)
    (d : DeletionColouring (orthGraph x) S v) (o : _root_.Odd ((⊥ : Subfield ℝ).relfinrank (cosField x))) : cosField x = partField x S :=
  (deletion_colouring h31 hc n hmin d).2.1.eq_of_odd IslandField.partField_le_cosField o

/-- The degree over the smallest subfield is the degree over the rational numbers. -/
theorem relfinrank_bot (K : Subfield ℝ) : (⊥ : Subfield ℝ).relfinrank K = Module.finrank ℚ K := by
  rw [Subfield.relfinrank_eq_finrank_of_le bot_le]
  have sur : Function.Surjective (algebraMap ℚ (⊥ : Subfield ℝ)) := by
    intro r
    have : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange := bot_le
    obtain ⟨q, hq⟩ := this r.2
    exact ⟨q, Subtype.ext (by rw [← hq]; simp)⟩
  have inj : Function.Injective (algebraMap ℚ (⊥ : Subfield ℝ)) := (algebraMap ℚ (⊥ : Subfield ℝ)).injective
  symm
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective _ ⟨inj, sur⟩) (RingEquiv.refl K) (by ext q; simp)

/-- **A system with only one placement**: every deletion colouring at a ray in as few bases as possible gives the whole field. -/
theorem rigid_field [Fintype V] (h31 : ThroughThirtyOne) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (hmin : ∀ w, mult (orthGraph x) v ≤ mult (orthGraph x) w)
    (d : DeletionColouring (orthGraph x) S v) (hr : RealEmbeddings.Rigid x) : cosField x = partField x S :=
  odd_degree h31 hc n hmin d (by rw [relfinrank_bot]; exact (RealEmbeddings.rigid_system hc.ks hr).2.2.1)

/-- **Rational squared cosines inside one such colouring**: `F = ℚ(√A)` with a rational `A ≥ 0`; it is `ℚ` or a real quadratic field. -/
theorem rational_selection [Fintype V] (h31 : ThroughThirtyOne) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (hmin : ∀ w, mult (orthGraph x) v ≤ mult (orthGraph x) w)
    (d : DeletionColouring (orthGraph x) S v) (hq : ∀ a ∈ S, ∀ b ∈ S, ∃ q : ℚ, cosSq (x a) (x b) = q) :
    (∃ A : ℚ, 0 ≤ A ∧ cosField x = rootsField ⊥ {(A : ℝ)}) ∧ (Module.finrank ℚ (cosField x) = 1 ∨ Module.finrank ℚ (cosField x) = 2) := by
  have e : partField x S = ⊥ := le_antisymm (Subfield.closure_le.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨q, e⟩ := hq a ha b hb
    rw [e]; exact SubfieldClass.ratCast_mem _ q)) bot_le
  have o := (deletion_colouring h31 hc n hmin d).2.1
  rw [e] at o
  refine ⟨?_, by rw [← relfinrank_bot]; exact o.degree⟩
  obtain ⟨A, hA, A0, k⟩ := o.root
  have : (⊥ : Subfield ℝ) ≤ (algebraMap ℚ ℝ).fieldRange := bot_le
  obtain ⟨A', rfl⟩ := this hA
  exact ⟨A', (Rat.cast_nonneg (K := ℝ)).1 A0, k⟩

/-- **Rational squared cosines and only one placement**: the system has whole-number coordinates after a rotation. -/
theorem rational_rigid [Fintype V] (h31 : ThroughThirtyOne) (hc : OneCut.RayCritical x) (n : Fintype.card V ≤ 31) (hmin : ∀ w, mult (orthGraph x) v ≤ mult (orthGraph x) w)
    (d : DeletionColouring (orthGraph x) S v) (hq : ∀ a ∈ S, ∀ b ∈ S, ∃ q : ℚ, cosSq (x a) (x b) = q) (hr : RealEmbeddings.Rigid x) :
    ∃ z : V → Fin 3 → ℤ, Fields.IntegerCoordinates x z := by
  have e : cosField x ≤ (algebraMap ℚ ℝ).fieldRange := by
    rw [rigid_field h31 hc n hmin d hr]
    refine Subfield.closure_le.2 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨q, e⟩ := hq a ha b hb
    exact ⟨q, by rw [e]; rfl⟩
  refine Fields.integer_coordinates hc.ks fun a l => ?_
  have m : Fields.invariant x a l ∈ cosField x := by
    rw [← RealEmbeddings.cosField_eq_invariants hc.ks]; exact Subfield.subset_closure ⟨a, l, rfl⟩
  obtain ⟨q, hq⟩ := e m
  exact ⟨q, hq⟩

end SignField
