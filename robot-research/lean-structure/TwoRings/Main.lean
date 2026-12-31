import TwoRings.Lift

/-!
# Two disjoint rings in every finite real Kochen-Specker system: main theorems (math-model 060f)

`x : V → E` with `V` finite and `IsKS x`.  No hypothesis is left: the 180 degrees are `HalfTurn.halfTurn` (060b), Lovász's classification
is replaced by a direct proof (`Obstructed.absurd`), the ten bases are `TenBases.ten_bases`.
Definitions: `Statement.lean`; controls: `Examples.lean`.
-/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings

namespace TwoRings

variable {V : Type} {x : V → E}

/-! ### Section 1 -/

/-- **Section 1**: without all rays on any plane (with normal `n`) the graph of rays and frames still has a cycle. -/
theorem cycle_off_plane [Fintype V] (hx : IsKS x) {n : E} (hn : n ≠ 0) :
    ¬((rayFrameGraph (orthGraph x)).induce {p | ∀ v, p = .inl v → ⟪n, x v⟫_ℝ ≠ 0}).IsAcyclic := by
  classical
  obtain ⟨X, cX, h⟩ := exists_core_off ((isKS_iff_not_colourable hx.isRays).1 hx) (isCut_plane hx.isRays hn)
  exact (core_iff_cycle _).1 ⟨X, cX, fun p hp v e h0 => h v h0 (e ▸ hp)⟩

/-- **No two rays meet all incidence cycles.** -/
theorem cycle_off_two [Fintype V] (hx : IsKS x) (a b : V) :
    ¬((rayFrameGraph (orthGraph x)).induce {p | p ≠ .inl a ∧ p ≠ .inl b}).IsAcyclic := by
  classical
  obtain ⟨X, cX, h, h'⟩ := exists_core_off_two hx.isRays ((isKS_iff_not_colourable hx.isRays).1 hx) a b
  exact (core_iff_cycle _).1 ⟨X, cX, fun p hp => ⟨fun e => h (e ▸ hp), fun e => h' (e ▸ hp)⟩⟩

/-! ### Section 2 -/

/-- **A graph theorem in place of Lovász's classification**: a finite graph, all degrees at least two, at least seven points of degree
three or more, a cycle avoids any two given points; then there are two disjoint cycles. -/
theorem two_disjoint_cycles {W : Type*} [Fintype W] {H : SimpleGraph W} [DecidableRel H.Adj] (h2 : ∀ v, 2 ≤ H.degree v)
    (h7 : 7 ≤ (Finset.univ.filter fun v => 3 ≤ H.degree v).card) (ho : ∀ a b, ¬(H.induce {p | p ≠ a ∧ p ≠ b}).IsAcyclic) :
    ∃ X Y : Set W, Disjoint X Y ∧ ¬(H.induce X).IsAcyclic ∧ ¬(H.induce Y).IsAcyclic := by
  classical
  have dg : ∀ v, deg (tab H) Finset.univ v = H.degree v := fun v => by
    rw [deg_tab, ← card_neighborFinset_eq_degree]; congr 1; ext w; simp
  have off : ∀ a b, ∃ X ⊆ Finset.univ, IsCore (tab H) X ∧ a ∉ X ∧ b ∉ X := fun a b => by
    obtain ⟨X, cX, h⟩ := (core_iff_cycle _).2 (ho a b)
    exact ⟨X, Finset.subset_univ _, cX, fun k => (h k).1 rfl, fun k => (h k).2 rfl⟩
  by_contra hn
  push Not at hn
  refine Obstructed.absurd (μ := tab H) (L := fun _ _ => True) (S := Finset.univ) ⟨tab_symm H, tab_loop H, fun v _ => ?_, ?_, fun X _ Y _ cX cY hd => ?_,
    fun y _ => ?_, fun y _ z _ _ _ _ => off y z, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ => trivial⟩
  · rw [dg]; exact h2 v
  · simpa only [dg] using h7
  · exact cY.not_acyclic (hn X Y (Finset.disjoint_coe.2 hd) cX.not_acyclic)
  · obtain ⟨X, h1, h3, h4, -⟩ := off y y
    exact ⟨X, h1, h3, h4⟩

/-- **Section 2**: the graph of rays and frames of a ray-critical system has two disjoint cycles. -/
theorem two_incidence_cycles [Fintype V] (hx : OneCut.RayCritical x) :
    ∃ X Y : Set (V ⊕ Frame (orthGraph x)), Disjoint X Y ∧ ¬((rayFrameGraph (orthGraph x)).induce X).IsAcyclic ∧
      ¬((rayFrameGraph (orthGraph x)).induce Y).IsAcyclic := by
  obtain ⟨X, Y, cX, cY, h⟩ := two_cores_of_critical hx
  exact ⟨X, Y, Finset.disjoint_coe.2 h, cX.not_acyclic, cY.not_acyclic⟩

/-! ### The theorem -/

/-- **Two disjoint rings.**  Every finite Kochen-Specker system has two induced polygons of rays, each with at least five sides, with
no pivot and no frame in common.  They do not depend on any choice.  For every numbering `L` of the axes both polygons are liftable:
from any choice of the turns one gets a ring that moves all three axes by changing at most two adjacent turns, at any place; each turn is
less than 90 degrees and each ring turns by more than 180 degrees. -/
theorem two_disjoint_rings [Fintype V] (hx : IsKS x) : ∃ m n F v F' v', 5 ≤ m ∧ 5 ≤ n ∧
    IsPolygon (orthGraph x) m F v ∧ IsPolygon (orthGraph x) n F' v' ∧
    (∀ k < m, ∀ l < n, v k ≠ v' l) ∧ (∀ k < m, ∀ l < n, F k ≠ F' l) ∧
    ∀ L : Axes x, Liftable L m F v ∧ Liftable L n F' v' ∧
      11 ≤ (ringChoices L.toSlots m F v).ncard ∧ 11 ≤ (ringChoices L.toSlots n F' v').ncard := by
  obtain ⟨m, n, F, v, F', v', hm, hn, h1, h2, d1, d2⟩ := two_polygons hx
  exact ⟨m, n, F, v, F', v', hm, hn, h1, h2, d1, d2, fun L => ⟨h1.liftable hx.isRays (by omega) L, h2.liftable hx.isRays (by omega) L,
    (h1.count (by omega) L.toSlots).2 hm, (h2.count (by omega) L.toSlots).2 hn⟩⟩

/-- A polygon with shortest turns, chosen in advance, except at most at the turn `j` and the turn before it. -/
def ShortLift {V : Type} {x : V → E} (L : Axes x) (σ : Links (frameGraph (orthGraph x)) (Fin 3)) (n : ℕ) (F : ℕ → Frame (orthGraph x))
    (v : ℕ → V) (j : ℕ) (β : ℕ → Equiv.Perm (Fin 3)) : Prop :=
  IsRing L.toSlots n F v β ∧ (∀ k < n, k ≠ j → k ≠ before n j → β k = σ.map (F k) (F (k + 1)) ∧ L.turn (F k) (F (k + 1)) (β k) ≤ Real.pi / 4) ∧
    (∀ k < n, L.turn (F k) (F (k + 1)) (β k) < Real.pi / 2) ∧ Real.pi < L.total n F β

/-- **The theorem of the text.**  First the two polygons; then any shortest turns `σ` (with any choice at 45 degrees), any place `i` on the
first and `j` on the second; then two rings, all turns those of `σ` except at most two adjacent ones at the given places. -/
theorem two_rings_shortest [Fintype V] (hx : IsKS x) : ∃ m n F v F' v', 5 ≤ m ∧ 5 ≤ n ∧
    IsPolygon (orthGraph x) m F v ∧ IsPolygon (orthGraph x) n F' v' ∧
    (∀ k < m, ∀ l < n, v k ≠ v' l) ∧ (∀ k < m, ∀ l < n, F k ≠ F' l) ∧
    ∀ (L : Axes x) (σ : Links (frameGraph (orthGraph x)) (Fin 3)), IsShortest L σ → ∀ i < m, ∀ j < n,
      (∃ β, ShortLift L σ m F v i β) ∧ ∃ β, ShortLift L σ n F' v' j β := by
  obtain ⟨m, n, F, v, F', v', hm, hn, h1, h2, d1, d2, h⟩ := two_disjoint_rings hx
  refine ⟨m, n, F, v, F', v', hm, hn, h1, h2, d1, d2, fun L σ hσ => ?_⟩
  have key : ∀ {n : ℕ} {F : ℕ → Frame (orthGraph x)} {v : ℕ → V}, 5 ≤ n → IsPolygon (orthGraph x) n F v → Liftable L n F v → ∀ j < n,
      ∃ β, ShortLift L σ n F v j β := by
    intro n F v hn hp hl j hj
    have ne : ∀ k < n, F k ≠ F (k + 1) := fun k hk e => by
      by_cases k1 : k + 1 < n
      · have := hp.different k hk _ k1 e; omega
      · rw [show k + 1 = n by omega, hp.closed] at e
        have := hp.different k hk 0 (by omega) e; omega
    obtain ⟨β, a, r, t, s, -⟩ := hl (fun k => σ.map (F k) (F (k + 1)))
      (fun k hk => hσ.1 _ _ (ne k hk) _ (hp.pivot k hk).1 (hp.pivot k hk).2) j hj
    refine ⟨β, r, fun k hk k1 k2 => ⟨a k k1 k2, ?_⟩, t, s⟩
    rw [a k k1 k2]
    exact hσ.2 _ _ ⟨ne k hk, v k, (hp.pivot k hk).1, (hp.pivot k hk).2⟩
  exact fun i hi j hj => ⟨key hm h1 (h L).1 i hi, key hn h2 (h L).2.1 j hj⟩

/-! ### The paths in the space of frames of lines -/

theorem exists_perm3 : ∀ i j k i' j' k' : Fin 3, i ≠ j → i ≠ k → j ≠ k → i' ≠ j' → i' ≠ k' → j' ≠ k' →
    ∃ π : Equiv.Perm (Fin 3), π i = i' ∧ π j = j' ∧ π k = k' := by decide +kernel

/-- Two axes systems with two different lines in common are the same frame of lines. -/
theorem sameFrame_of_two (hx : IsRays x) {v w : V} (hvw : v ≠ w) {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) (h1 : OnCircle x v f)
    (h2 : OnCircle x w f) (h3 : OnCircle x v g) (h4 : OnCircle x w g) : SameFrame f g := by
  obtain ⟨i, hi⟩ := h1
  obtain ⟨j, hj⟩ := h2
  obtain ⟨i', hi'⟩ := h3
  obtain ⟨j', hj'⟩ := h4
  have tr : ∀ {a b c : E}, SameLine a b → SameLine a c → SameLine b c := by
    rintro a b c ⟨r, r0, rfl⟩ ⟨s, s0, rfl⟩
    exact ⟨s * r⁻¹, mul_ne_zero s0 (inv_ne_zero r0), by rw [smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one]⟩
  have ne : ∀ {f : Fin 3 → E} {i j}, SameLine (x v) (f i) → SameLine (x w) (f j) → i ≠ j := by
    rintro f i j hi hj rfl
    obtain ⟨r, r0, h⟩ := hi
    obtain ⟨s, s0, h'⟩ := hj
    refine hx.not_parallel v w hvw (s⁻¹ * r) ?_
    rw [← smul_smul, ← h, h', smul_smul, inv_mul_cancel₀ s0, one_smul]
  have hij := ne hi hj
  have hij' := ne hi' hj'
  obtain ⟨k, k1, k2⟩ := third_index i j hij
  obtain ⟨k', k1', k2'⟩ := third_index i' j' hij'
  obtain ⟨π, p1, p2, p3⟩ := exists_perm3 i j k i' j' k' hij k1 k2 hij' k1' k2'
  have l1 := tr hi hi'
  have l2 := tr hj hj'
  refine ⟨π, three i j k hij k1 k2 _ (p1 ▸ l1) (p2 ▸ l2) (p3 ▸ ?_)⟩
  obtain ⟨r, hr⟩ := third (hf.ne_zero i) (hf.ne_zero j) (hf.ne_zero k) (hf.orth _ _ hij) (hf.orth _ _ k1) (hf.orth _ _ k2)
    (v := g k') (by rw [real_inner_comm]; exact l1.symm.orth (hg.orth _ _ k1')) (by rw [real_inner_comm]; exact l2.symm.orth (hg.orth _ _ k2'))
  exact ⟨r, fun h0 => hg.ne_zero k' (by rw [hr, h0, zero_smul]), hr⟩

/-- **Each path is simple**: a frame of lines on the circles of two different pivots of a polygon is the frame between them, where the path
changes over; the two pivots are consecutive. -/
theorem path_simple (hx : IsRays x) (L : Axes x) {n : ℕ} {F : ℕ → Frame (orthGraph x)} {v : ℕ → V} (h : IsPolygon (orthGraph x) n F v)
    {k l : ℕ} (hk : k < n) (hl : l < n) (hkl : k ≠ l) {f : Fin 3 → E} (hf : IsAxes f) (h1 : OnCircle x (v k) f) (h2 : OnCircle x (v l) f) :
    k = before n l ∧ SameFrame f (L.axis (F l)) ∨ l = before n k ∧ SameFrame f (L.axis (F k)) := by
  have hne : v k ≠ v l := fun e => hkl (h.pivots k hk l hl e)
  have on : ∀ {F : Frame (orthGraph x)} {v : V}, v ∈ F → OnCircle x v (L.axis F) := fun {F v} hv =>
    ⟨L.place F v, by rw [L.on_ray F v hv]; exact SameLine.refl _⟩
  have o : (orthGraph x).Adj (v k) (v l) := by
    refine ⟨hne, ?_⟩
    obtain ⟨i, hi⟩ := h1
    obtain ⟨j, hj⟩ := h2
    have hij : i ≠ j := by
      rintro rfl
      obtain ⟨r, r0, h⟩ := hi
      obtain ⟨s, s0, h'⟩ := hj
      refine hx.not_parallel _ _ hne (s⁻¹ * r) ?_
      rw [← smul_smul, ← h, h', smul_smul, inv_mul_cancel₀ s0, one_smul]
    have := hi.symm.orth (hf.orth i j hij)
    rw [real_inner_comm] at this ⊢
    exact hj.symm.orth this
  rcases h.induced k hk l hl o with e | e
  · have := h.frame l hl
    rw [← e] at this
    exact .inl ⟨e, sameFrame_of_two hx hne hf (L.isAxes _) h1 h2 (on this.1) (on this.2)⟩
  · have := h.frame k hk
    rw [← e] at this
    exact .inr ⟨e, sameFrame_of_two hx hne hf (L.isAxes _) h1 h2 (on this.2) (on this.1)⟩

/-- **On one turn of less than 90 degrees no frame of lines comes twice**: two axes systems with a common axis `i`, turned by an angle
`0 < t < 90` degrees, are different frames of lines. -/
theorem turn_simple {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g) {i : Fin 3} (h : SameLine (f i) (g i)) (h0 : 0 < turning f g)
    (h1 : turning f g < Real.pi / 2) : ¬SameFrame f g := by
  rintro ⟨π, hπ⟩
  have back : ∀ a b, SameLine (f a) (g b) → ∀ c, c ≠ b → ⟪f a, g c⟫_ℝ = 0 := fun a b k c hc => k.symm.orth (hg.orth b c hc.symm)
  have pi : π i = i := by
    by_contra hn
    have o := back i _ (hπ i) i (Ne.symm hn)
    have := h.lineAngle (hf.ne_zero i)
    rw [lineAngle_orth o] at this
    linarith [Real.pi_pos]
  obtain ⟨j, hj⟩ := exists_other i
  have e := turning_eq hf hg hj h
  by_cases pj : π j = j
  · have := hπ j
    rw [pj] at this
    have := this.lineAngle (hf.ne_zero j)
    linarith
  · rw [lineAngle_orth (back j _ (hπ j) j (Ne.symm pj))] at e
    linarith

/-- **No common arc**: the circles of two different rays have at most one frame of lines in common.  So the paths of the two rings meet in at
most `m n` frames of lines. -/
theorem no_common_arc (hx : IsRays x) {v w : V} (hvw : v ≠ w) {f g : Fin 3 → E} (hf : IsAxes f) (hg : IsAxes g)
    (h1 : OnCircle x v f ∧ OnCircle x w f) (h2 : OnCircle x v g ∧ OnCircle x w g) : SameFrame f g :=
  sameFrame_of_two hx hvw hf hg h1.1 h1.2 h2.1 h2.2

end TwoRings
