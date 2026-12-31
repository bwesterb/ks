import RigidFifteen.Cover
import RigidFifteen.Field

/-!
# Exactly two minimal failures of proper three-colouring up to fifteen rays (math-model 049zzd)

The only hypothesis is `Enumeration` (the table of section 1), and only in `classify`, `exactly_two`, `sizes`, `two_failures`.
-/

open scoped InnerProductSpace
open TriangleRules ThreeSquares
open SevenAndThree (RealRays NoSquare)

namespace RigidFifteen

variable {V W : Type} {t : ℝ}

/-! ### Copies -/

/-- A copy has the same right angles. -/
theorem IsCopy.iso {x : V → E} {y : W → E} (h : IsCopy x y) (hx : RealRays x) : Nonempty (orthGraph y ≃g orthGraph x) := by
  obtain ⟨e, U, k⟩ := h
  choose r hr using k
  have r0 : ∀ i, r i ≠ 0 := fun i k => hx.1 (e i) (by rw [hr, k, zero_smul])
  refine ⟨⟨e, fun {a b} => ?_⟩⟩
  change (e a ≠ e b ∧ ⟪x (e a), x (e b)⟫_ℝ = 0) ↔ (a ≠ b ∧ ⟪y a, y b⟫_ℝ = 0)
  rw [hr, hr, real_inner_smul_left, real_inner_smul_right, U.inner_map_map, e.injective.ne_iff]
  simp [r0]

theorem IsCopy.critical {x : V → E} {y : W → E} (h : IsCopy x y) (hx : RealRays x) (c : Critical (orthGraph y)) : Critical (orthGraph x) := by
  obtain ⟨i⟩ := h.iso hx; exact c.iso i

theorem IsCopy.card [Fintype V] [Fintype W] {x : V → E} {y : W → E} (h : IsCopy x y) : Fintype.card V = Fintype.card W := by
  obtain ⟨e, -⟩ := h; exact (Fintype.card_congr e).symm

/-! ### The two families -/

/-- **The thirteen rays**: different, with exactly the 24 right angles listed. -/
theorem rays13 : RealRays thirteen := realRays_rv (by decide +kernel) (by decide +kernel)

theorem orth13 : orthGraph thirteen = graph13 := by
  have k : ∀ i j : Fin 13, graph13.Adj i j ↔ i ≠ j ∧ poles i 0 * poles j 0 + poles i 1 * poles j 1 + poles i 2 * poles j 2 = 0 := by decide +kernel
  ext i j; exact orthZ.trans (k i j).symm

/-- **Yu–Oh is an inclusion-minimal failure.** -/
theorem thirteen_critical : Critical (orthGraph thirteen) := by rw [orth13]; exact critical13

/-- **The fifteen rays are one**, too: no proper three-colouring, and one after leaving out any ray. -/
theorem fifteen_critical (h : IsRoot t) : Critical (orthGraph (fifteen t)) := by rw [orth15 h]; exact critical15

/-- **Both have a KS colouring.** -/
theorem fifteen_ks (h : IsRoot t) : IsColouring (orthGraph (fifteen t)) {13, 14} := by rw [orth15 h]; exact ks15
theorem thirteen_ks : IsColouring (orthGraph thirteen) {0, 1, 7} := by rw [orth13]; exact ks13

/-- Every placement of the graph of thirteen rays, also without the right angle between two face diagonals. -/
theorem placement13 (x : Fin 13 → E) (hx : RealRays x) (h : ∀ i j, graph13'.Adj i j → ⟪x i, x j⟫_ℝ = 0) : ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i, ∃ r : ℝ, x i = r • U (thirteen i) := by
  have k : ∀ i j : Fin 13, (i, j) ≠ (1, 3) → (i, j) ≠ (3, 1) → graph13.Adj i j → graph13'.Adj i j := by decide +kernel
  exact missingPair x hx fun i j h1 h2 a => h i j (k i j h1 h2 (by rw [← orth13]; exact a))

/-! ### The classification -/

theorem placed {n m : ℕ} {x : V → E} {G : SimpleGraph (Fin m)} (e : Fin n ≃ V) (i : orthGraph (x ∘ e) ≃g G) : ∀ a b, G.Adj a b → ⟪(x ∘ (i.symm.toEquiv.trans e)) a, (x ∘ (i.symm.toEquiv.trans e)) b⟫_ℝ = 0 :=
  fun _ _ h => (i.symm.map_rel_iff.2 h).2

/-- **The enumeration and the placements together**: an inclusion-minimal failure with at most 15 rays is Yu–Oh or the rigid fifteen. -/
theorem classify (h : Enumeration) (ht : IsRoot t) [Fintype V] {x : V → E} (hx : RealRays x) (hc : Critical (orthGraph x)) (hn : Fintype.card V ≤ 15) : IsCopy x thirteen ∨ IsCopy x (fifteen t) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hx' := realRays_comp hx e.injective
  have hc' : Critical (orthGraph (x ∘ e)) := hc.iso (orthIso x e).symm
  have four : 4 ≤ Fintype.card V := by
    obtain ⟨v⟩ : Nonempty V := by
      by_contra k
      rw [not_nonempty_iff] at k
      exact hc.1 ⟨SimpleGraph.Coloring.mk (fun v => k.elim v) fun {v} => k.elim v⟩
    have d := hc.degree v
    have s : insert v ((orthGraph x).neighborSet v) ⊆ Set.univ := Set.subset_univ _
    have := Set.ncard_le_ncard s (Set.toFinite _)
    rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _), Set.ncard_univ, Nat.card_eq_fintype_card] at this
    omega
  rcases h _ four hn _ (noSquare hx') hc'.degree hc' ⟨_, cosSystem hx'⟩ with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · left
    have sub : ∀ i j : Fin 13, graph13'.Adj i j → graph13.Adj i j := by decide +kernel
    obtain ⟨U, hU⟩ := placement13 _ (realRays_comp hx (i.symm.toEquiv.trans e).injective) fun a b hab => placed e i a b (sub a b hab)
    exact ⟨_, U, hU⟩
  · left
    obtain ⟨U, hU⟩ := placement13 _ (realRays_comp hx (i.symm.toEquiv.trans e).injective) (placed e i)
    exact ⟨_, U, hU⟩
  · right
    obtain ⟨s, U, hs, hU⟩ := placement _ (realRays_comp hx (i.symm.toEquiv.trans e).injective) (placed e i)
    obtain rfl := tau_unique ht hs
    exact ⟨_, U, hU⟩

/-- **Theorem of 049zzd: up to orthogonal transformations there are exactly two inclusion-minimal failures of proper three-colouring with at most fifteen rays**, the thirteen Yu–Oh rays and the rigid
fifteen (they differ in number). -/
theorem exactly_two (h : Enumeration) (ht : IsRoot t) [Fintype V] {x : V → E} (hx : RealRays x) (hn : Fintype.card V ≤ 15) : Critical (orthGraph x) ↔ IsCopy x thirteen ∨ IsCopy x (fifteen t) := by
  refine ⟨fun hc => classify h ht hx hc hn, ?_⟩
  rintro (k | k)
  exacts [k.critical hx thirteen_critical, k.critical hx (fifteen_critical ht)]

/-- The number of rays of an inclusion-minimal failure. -/
theorem sizes (h : Enumeration) [Fintype V] {x : V → E} (hx : RealRays x) (hc : Critical (orthGraph x)) : Fintype.card V = 13 ∨ Fintype.card V = 15 ∨ 16 ≤ Fintype.card V := by
  obtain ⟨t, ht⟩ := exists_root
  by_cases hn : Fintype.card V ≤ 15
  · rcases classify h ht hx hc hn with k | k
    exacts [Or.inl (by simpa using k.card), Or.inr (Or.inl (by simpa using k.card))]
  · omega

/-! ### Two disjoint failures -/

/-- The possible pairs of sizes, the smaller one first. -/
def pairs31 : List (ℕ × ℕ) := [(13, 13), (13, 15), (13, 16), (13, 17), (13, 18), (15, 15), (15, 16)]

theorem part_rays {x : V → E} (hx : RealRays x) (S : Finset V) : RealRays (part x S) := realRays_comp hx Subtype.val_injective

/-- **Two disjoint minimal failures among at most 31 rays**: the sizes are in the list, and the smaller one is Yu–Oh or the rigid fifteen. -/
theorem two_minimal (h : Enumeration) (ht : IsRoot t) [Fintype V] {x : V → E} (hx : RealRays x) (hn : Fintype.card V ≤ 31) {S T : Finset V} (d : Disjoint S T) (hS : Critical (orthGraph (part x S)))
    (hT : Critical (orthGraph (part x T))) (le : S.card ≤ T.card) : (S.card, T.card) ∈ pairs31 ∧ (IsCopy (part x S) thirteen ∨ IsCopy (part x S) (fifteen t)) := by
  have c : S.card + T.card ≤ 31 := by classical rw [← Finset.card_union_of_disjoint d]; exact (Finset.card_le_univ _).trans hn
  have s := sizes h (part_rays hx S) hS
  have s' := sizes h (part_rays hx T) hT
  rw [Fintype.card_coe] at s s'
  have five : S.card ≤ 15 := by omega
  refine ⟨?_, classify h ht (part_rays hx S) hS (by rw [Fintype.card_coe]; exact five)⟩
  have t18 : T.card ≤ 18 := by omega
  simp only [pairs31, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
  omega

/-- **A family of at most 31 rays with two disjoint failures of proper three-colouring contains a Yu–Oh copy or the rigid fifteen**, inside one of the two failures; and minimal failures `S'`, `T'` inside them
have sizes in the list, in one of the two orders. -/
theorem two_failures (h : Enumeration) (ht : IsRoot t) [Fintype V] {x : V → E} (hx : RealRays x) (hn : Fintype.card V ≤ 31) {S T : Finset V} (d : Disjoint S T) (hS : ¬(orthGraph (part x S)).Colorable 3)
    (hT : ¬(orthGraph (part x T)).Colorable 3) : ∃ S' ⊆ S, ∃ T' ⊆ T, Critical (orthGraph (part x S')) ∧ Critical (orthGraph (part x T')) ∧ ((S'.card, T'.card) ∈ pairs31 ∨ (T'.card, S'.card) ∈ pairs31) ∧
      ((IsCopy (part x S') thirteen ∨ IsCopy (part x S') (fifteen t)) ∨ IsCopy (part x T') thirteen ∨ IsCopy (part x T') (fifteen t)) := by
  have same : ∀ S : Finset V, orthGraph (part x S) = (orthGraph x).induce (S : Set V) := fun S => by
    ext a b
    change (a ≠ b ∧ _) ↔ (a.1 ≠ b.1 ∧ _)
    rw [Subtype.coe_injective.ne_iff]; rfl
  rw [same] at hS hT
  obtain ⟨S', s1, s2⟩ := exists_critical _ S hS
  obtain ⟨T', t1, t2⟩ := exists_critical _ T hT
  rw [← same] at s2 t2
  have d' : Disjoint S' T' := Finset.disjoint_of_subset_left s1 (Finset.disjoint_of_subset_right t1 d)
  refine ⟨S', s1, T', t1, s2, t2, ?_⟩
  rcases le_total S'.card T'.card with le | le
  · obtain ⟨a, b⟩ := two_minimal h ht hx hn d' s2 t2 le
    exact ⟨Or.inl a, Or.inl b⟩
  · obtain ⟨a, b⟩ := two_minimal h ht hx hn d'.symm t2 s2 le
    exact ⟨Or.inr a, Or.inr b⟩

/-- **The fifteen occur in no covered family with at most eighteen rays**, so in none of the exceptions of 073c (whose list is not needed). -/
theorem not_in_eighteen [Fintype W] (ht : IsRoot t) {y : W → E} (hy : RealRays y) (cov : ∀ v, InBase (orthGraph y) v) (hn : Fintype.card W ≤ 18) (S : Finset W) : ¬IsCopy (part y S) (fifteen t) := by
  rintro ⟨e, U, h⟩
  have k := four_new y hy (fun i => (e i).1) (fun i j hij => e.injective (Subtype.ext hij)) (fun i j hij => by
    have hij : ⟪fifteen t i, fifteen t j⟫_ℝ = 0 := by rw [← orth15 ht] at hij; exact hij.2
    obtain ⟨r, hr⟩ := h i
    obtain ⟨s, hs⟩ := h j
    change ⟪part y S (e i), part y S (e j)⟫_ℝ = 0
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right, U.inner_map_map, hij, mul_zero, mul_zero]) fun l _ => cov _
  omega

end RigidFifteen
