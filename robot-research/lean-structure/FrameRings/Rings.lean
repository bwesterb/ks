import FrameRings.Space

/-! # From simple cycles to rings of frames, and the turning of a ring -/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies

namespace FrameRings

theorem apply_inv {S : Type*} (π : Equiv.Perm S) (i : S) : π (π⁻¹ i) = i := π.apply_symm_apply i

/-! ### Transport as a product -/

theorem around_succ' {S : Type*} (β : ℕ → Equiv.Perm S) (n : ℕ) :
    around β (n + 1) = around (fun k => β (k + 1)) n * β 0 := by
  induction n with
  | zero => simp [around]
  | succ n ih => rw [around, ih, around, mul_assoc]

theorem along_eq_around {W S : Type*} {H : SimpleGraph W} (σ : Links H S) {a b : W} (p : H.Walk a b) :
    σ.along p = around (fun k => σ.map (p.getVert k) (p.getVert (k + 1))) p.length := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    rw [Walk.length_cons, around_succ', along_cons, ih]
    simp

theorem around_two {S : Type*} (γ : ℕ → Equiv.Perm S) (β : ℕ → Equiv.Perm S) (n : ℕ)
    (h : ∀ k < n, β k = γ (2 * k + 1) * γ (2 * k)) : around γ (2 * n) = around β n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, around, around, around, ih fun k hk => h k (by omega),
      h n (by omega), mul_assoc]

/-! ### Cycles of the frame graph -/

section graph
variable {V : Type} {G : SimpleGraph V} {L : Slots G}

/-- A simple cycle of the frame graph that moves all axes is a ring. -/
theorem ring_of_cycle {σ : Links (frameGraph G) (Fin 3)} (hσ : KeepsRays L σ) {F₀ : Frame G}
    {c : (frameGraph G).Walk F₀ F₀} (hc : c.IsCycle) (hm : MovesAll (σ.along c)) :
    ∃ n F v, IsRing L n F v (fun k => σ.map (F k) (F (k + 1))) := by
  have adj : ∀ k, k < c.length → (frameGraph G).Adj (c.getVert k) (c.getVert (k + 1)) := fun k hk =>
    c.adj_getVert_succ hk
  have hv : ∀ k, ∃ v, k < c.length → v ∈ c.getVert k ∧ v ∈ c.getVert (k + 1) := by
    intro k
    by_cases hk : k < c.length
    · obtain ⟨-, v, h1, h2⟩ := adj k hk
      exact ⟨v, fun _ => ⟨h1, h2⟩⟩
    · obtain ⟨a, -⟩ := Finset.card_pos.1 (by have := F₀.two_le; omega : 0 < F₀.1.card)
      exact ⟨a, fun h => absurd h hk⟩
  choose v hv using hv
  refine ⟨c.length, c.getVert, v, by simp, fun k hk l hl e => ?_, hv, fun k hk => ?_, ?_⟩
  · exact hc.getVert_injOn' (by show k ≤ _; omega) (by show l ≤ _; omega) e
  · exact hσ _ _ (adj k hk).1 _ (hv k hk).1 (hv k hk).2
  · rw [← along_eq_around]; exact hm

/-! ### Cycles of the graph of rays and frames -/

/-- A cycle in the graph of rays and frames that moves all slots can be started at a frame. -/
theorem start_at_frame {m : V → Frame G → Equiv.Perm (Fin 3)} {p : V ⊕ Frame G} {c : (rayFrameGraph G).Walk p p}
    (hc : c.IsCycle) (hm : MovesAll ((incidence m).along c)) :
    ∃ (F : Frame G) (c : (rayFrameGraph G).Walk (.inr F) (.inr F)), c.IsCycle ∧ MovesAll ((incidence m).along c) := by
  classical
  rcases p with v | F
  · cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ w _ h r =>
      rcases w with w | F
      · exact h.elim
      · rw [Walk.cons_isCycle_iff] at hc
        have hne : (r.append (.cons h .nil)).IsCycle := by
          have hl : r.length ≠ 1 := by
            intro hl
            cases r with
            | cons h' r' =>
              cases r' with
              | nil => exact hc.2 (by simp [Sym2.eq_swap])
              | cons _ _ => simp at hl
          have h2 : 1 < r.length := by
            have : r.length ≠ 0 := fun h0 => by cases r; simp at h0
            omega
          refine hc.1.isCycle_append (Walk.IsPath.of_adj h) ?_ (Or.inl h2)
          intro z h3 h4
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at h4
          subst h4
          have h5 := hc.1.support_nodup
          rw [← Walk.cons_tail_support] at h5
          exact (List.nodup_cons.1 h5).1 h3
        refine ⟨F, _, hne, fun i hi => ?_⟩
        rw [along_append] at hi
        simp only [along_cons, along_nil, one_mul] at hi hm
        refine hm (((incidence m).map (.inl v) (.inr F))⁻¹ i) ?_
        have e : (incidence m).along r i = ((incidence m).map (.inl v) (.inr F))⁻¹ i := by
          rw [Equiv.Perm.eq_inv_iff_eq]; exact hi
        simp only [Equiv.Perm.mul_apply, apply_inv]
        exact e
  · exact ⟨F, c, hc, hm⟩

/-- On a walk from a frame, frames and rays alternate. -/
theorem alternate {q : V ⊕ Frame G} : ∀ {p : V ⊕ Frame G} (c : (rayFrameGraph G).Walk p q), ∀ k ≤ c.length,
    ((c.getVert k).isRight = (if k % 2 = 0 then p.isRight else !p.isRight)) := by
  intro p c
  induction c with
  | nil => intro k hk; simp at hk; subst hk; simp
  | @cons u w _ h c ih =>
    intro k hk
    rcases k with _ | k
    · simp
    · have h1 : w.isRight = !u.isRight := by rcases u with u | u <;> rcases w with w | w <;> first | exact h.elim | rfl
      have h2 : (k + 1) % 2 = 0 ↔ ¬k % 2 = 0 := by omega
      rw [Walk.getVert_cons_succ, ih k (by simpa using hk), h1]
      by_cases h3 : k % 2 = 0 <;> simp [h3, h2]

/-- **A simple cycle in the graph of rays and frames that moves all slots is a ring with different pivots.** -/
theorem ring_of_rayFrame_cycle {m : V → Frame G → Equiv.Perm (Fin 3)} (hI : IsIncidence L m) {F₀ : Frame G}
    {c : (rayFrameGraph G).Walk (.inr F₀) (.inr F₀)} (hc : c.IsCycle) (hm : MovesAll ((incidence m).along c)) :
    ∃ n F v, IsRing L n F v (fun k => (m (v k) (F (k + 1)))⁻¹ * m (v k) (F k)) ∧
      ∀ k < n, ∀ l < n, v k = v l → k = l := by
  have alt := alternate c
  simp only [Sum.isRight_inr, Bool.not_true] at alt
  have even : c.length % 2 = 0 := by
    have := alt c.length le_rfl
    rw [Walk.getVert_length] at this
    by_contra h
    simp [h] at this
  obtain ⟨n, hn⟩ : ∃ n, c.length = 2 * n := ⟨c.length / 2, by omega⟩
  have hF : ∀ k, ∃ F, c.getVert (2 * k) = .inr F := by
    intro k
    by_cases hk : 2 * k ≤ c.length
    · have := alt _ hk
      rw [ite_eq_left (by omega)] at this
      exact Sum.isRight_iff.1 this
    · exact ⟨F₀, c.getVert_of_length_le (by omega)⟩
  obtain ⟨a, -⟩ := Finset.card_pos.1 (by have := F₀.two_le; omega : 0 < F₀.1.card)
  have hv : ∀ k, ∃ v, k < n → c.getVert (2 * k + 1) = .inl v := by
    intro k
    by_cases hk : k < n
    · have := alt (2 * k + 1) (by omega)
      rw [ite_eq_right (by omega)] at this
      rcases e : c.getVert (2 * k + 1) with v | F
      · exact ⟨v, fun _ => rfl⟩
      · rw [e] at this; simp at this
    · exact ⟨a, fun h => absurd h hk⟩
  choose F hF using hF
  choose v hv using hv
  have a1 : ∀ k < n, v k ∈ F k := fun k hk => by
    have := c.adj_getVert_succ (i := 2 * k) (by omega)
    rwa [hF k, hv k hk] at this
  have a2 : ∀ k < n, v k ∈ F (k + 1) := fun k hk => by
    have := c.adj_getVert_succ (i := 2 * k + 1) (by omega)
    rwa [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hF (k + 1), hv k hk] at this
  refine ⟨n, F, v, ⟨?_, fun k hk l hl e => ?_, fun k hk => ⟨a1 k hk, a2 k hk⟩, fun k hk => ?_, ?_⟩, fun k hk l hl e => ?_⟩
  · have h1 := hF n
    have h2 := hF 0
    rw [← hn, Walk.getVert_length] at h1
    rw [Nat.mul_zero, Walk.getVert_zero] at h2
    exact Sum.inr_injective (h1.symm.trans h2)
  · have := hc.getVert_injOn' (x₁ := 2 * k) (x₂ := 2 * l) (by show 2 * k ≤ _; omega) (by show 2 * l ≤ _; omega)
      (by rw [hF, hF, e])
    omega
  · rw [Equiv.Perm.mul_apply, hI _ _ (a1 k hk), Equiv.Perm.inv_eq_iff_eq]
    exact (hI _ _ (a2 k hk)).symm
  · rw [along_eq_around, hn, around_two _ (fun k => (m (v k) (F (k + 1)))⁻¹ * m (v k) (F k))] at hm
    · exact hm
    · intro k hk
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hF k, hF (k + 1), hv k hk]; rfl
  · have := hc.getVert_injOn' (x₁ := 2 * k + 1) (x₂ := 2 * l + 1) (by show 2 * k + 1 ≤ _; omega)
      (by show 2 * l + 1 ≤ _; omega) (by rw [hv k hk, hv l hl, e])
    omega

end graph

/-! ### Rings in space -/

variable {V : Type} {x : V → E} {n : ℕ} {F : ℕ → Frame (orthGraph x)} {v : ℕ → V} {β : ℕ → Equiv.Perm (Fin 3)}

/-- The axes along a ring, followed by the bijections. -/
theorem IsRing.follow {L : Axes x} (h : IsRing L.toSlots n F v β) :
    (∀ k, IsAxes fun i => L.axis (F k) (around β k i)) ∧
    (∀ k < n, ∃ i, SameLine (L.axis (F k) (around β k i)) (L.axis (F (k + 1)) (around β (k + 1) i))) ∧
    (∃ π : Equiv.Perm (Fin 3), MovesAll π ∧ ∀ i, SameLine (L.axis (F n) (around β n i)) (L.axis (F 0) (around β 0 (π i)))) ∧
    L.total n F β = ∑ k ∈ Finset.range n, turning (fun i => L.axis (F k) (around β k i))
      fun i => L.axis (F (k + 1)) (around β (k + 1) i) := by
  refine ⟨fun k => (L.isAxes _).comp _, fun k hk => ⟨(around β k)⁻¹ (L.place (F k) (v k)), ?_⟩,
    ⟨around β n, h.moves, fun i => ?_⟩, Finset.sum_congr rfl fun k _ => ?_⟩
  · simp only [around, Equiv.Perm.mul_apply, apply_inv]
    rw [h.keeps k hk]
    exact L.sameLine (h.pivot k hk).1 (h.pivot k hk).2
  · rw [h.closed]; exact SameLine.refl _
  · unfold Axes.turn turning
    rw [← Equiv.sum_comp (around β k)]
    simp [around]

/-- **At least 135 degrees, without any hypothesis.** -/
theorem IsRing.easy {L : Axes x} (h : IsRing L.toSlots n F v β) : 3 * Real.pi / 4 ≤ L.total n F β := by
  obtain ⟨h1, -, h3, h4⟩ := h.follow
  rw [h4]
  exact easy_bound n (fun k i => L.axis (F k) (around β k i)) (fun k _ => h1 k) h3

/-- The frames of a ring are different frames of lines. -/
theorem IsRing.not_sameFrame (hx : IsRays x) {L : Axes x} (h : IsRing L.toSlots n F v β) :
    ∀ k < n, ∀ l < n, k ≠ l →
      ¬SameFrame (fun i => L.axis (F k) (around β k i)) fun i => L.axis (F l) (around β l i) := by
  rintro k hk l hl hkl ⟨π, hπ⟩
  refine hkl (h.different k hk l hl (frame_eq_of_sameFrame hx L ⟨around β l * π * (around β k)⁻¹, fun i => ?_⟩))
  have := hπ ((around β k)⁻¹ i)
  simpa using this

/-- **More than 180 degrees**, from 060b. -/
theorem IsRing.half (hH : HalfTurn) (hx : IsRays x) {L : Axes x} (h : IsRing L.toSlots n F v β) :
    Real.pi < L.total n F β := by
  obtain ⟨h1, h2, h3, h4⟩ := h.follow
  rw [h4]
  exact (hH n (fun k i => L.axis (F k) (around β k i)) (fun k _ => h1 k) h2 h3).2 (h.not_sameFrame hx)

/-- A ring has two frames at least. -/
theorem IsRing.two_le {G : SimpleGraph V} {L : Slots G} {F : ℕ → Frame G} (h : IsRing L n F v β) : 2 ≤ n := by
  by_contra hn
  have hn : n = 0 ∨ n = 1 := by omega
  rcases hn with rfl | rfl
  · exact h.moves 0 rfl
  · refine h.moves (L.place (F 0) (v 0)) ?_
    have := h.keeps 0 (by omega)
    rw [h.closed] at this
    simpa [around] using this

/-- Next frames in a ring are different. -/
theorem IsRing.next_ne {G : SimpleGraph V} {L : Slots G} {F : ℕ → Frame G} (h : IsRing L n F v β) {k : ℕ} (hk : k < n) :
    F k ≠ F (k + 1) := by
  intro e
  have h2 := h.two_le
  by_cases k1 : k + 1 < n
  · have := h.different k hk (k + 1) k1 e; omega
  · have e' : k + 1 = n := by omega
    rw [e', h.closed] at e
    have := h.different k hk 0 (by omega) e; omega

/-- **Every turn of a ring is less than 90 degrees.** -/
theorem IsRing.turn_lt (hx : IsRays x) {L : Axes x} (h : IsRing L.toSlots n F v β) {k : ℕ} (hk : k < n) :
    L.turn (F k) (F (k + 1)) (β k) < Real.pi / 2 := by
  have hs : SameLine (L.axis (F k) (L.place (F k) (v k))) (L.axis (F (k + 1)) (β k (L.place (F k) (v k)))) := by
    rw [h.keeps k hk]; exact L.sameLine (h.pivot k hk).1 (h.pivot k hk).2
  refine lt_of_le_of_ne (turning_le (L.isAxes _) ((L.isAxes _).comp (β k)) hs) fun e => ?_
  obtain ⟨π, hπ⟩ := sameFrame_of_quarter (L.isAxes _) ((L.isAxes _).comp (β k)) hs e
  exact h.next_ne hk (frame_eq_of_sameFrame hx L ⟨β k * π, hπ⟩)

/-- **Turns of at most 45 degrees: at least five of them**, from 060b. -/
theorem IsRing.five_of_short (hH : HalfTurn) (hx : IsRays x) {L : Axes x} (h : IsRing L.toSlots n F v β)
    (hs : ∀ k < n, L.turn (F k) (F (k + 1)) (β k) ≤ Real.pi / 4) : 5 ≤ n := by
  have h1 := h.half hH hx
  have h2 : L.total n F β ≤ n * (Real.pi / 4) := by
    have := Finset.sum_le_card_nsmul (Finset.range n) _ _ fun k hk => hs k (Finset.mem_range.1 hk)
    simpa [Axes.total] using this
  by_contra hn
  have h3 : (n : ℝ) ≤ 4 := by exact_mod_cast (by omega : n ≤ 4)
  nlinarith [Real.pi_pos]

/-- **Different pivots: at least five of them**, without any hypothesis.  Next pivots are at right angles. -/
theorem IsRing.five_of_pivots (hx : IsRays x) {L : Slots (orthGraph x)} (h : IsRing L n F v β)
    (hv : ∀ k < n, ∀ l < n, v k = v l → k = l) : 5 ≤ n ∧ ∀ k, k + 1 < n → Orth x (v k) (v (k + 1)) := by
  have adj : ∀ k, k + 1 < n → (orthGraph x).Adj (v k) (v (k + 1)) := fun k hk =>
    (F (k + 1)).adj (h.pivot k (by omega)).2 (h.pivot (k + 1) hk).1 fun e => by
      have := hv k (by omega) (k + 1) hk e; omega
  refine ⟨?_, fun k hk => (adj k hk).2⟩
  have h2 := h.two_le
  by_contra hn
  have hn : n = 2 ∨ n = 3 ∨ n = 4 := by omega
  have p := h.pivot
  have c := h.closed
  rcases hn with rfl | rfl | rfl
  · have a := (p 1 (by omega)).2
    rw [c] at a
    have := hv 0 (by omega) 1 (by omega) (common_unique hx (h.next_ne (k := 0) (by omega)) (p 0 (by omega)).1
      (p 0 (by omega)).2 a (p 1 (by omega)).1)
    omega
  · have a := (p 2 (by omega)).2
    rw [c] at a
    have ne : v 0 ≠ v 2 := fun e => by have := hv 0 (by omega) 2 (by omega) e; omega
    have ad := (F 0).adj (p 0 (by omega)).1 a ne
    classical
    let T : Frame (orthGraph x) := ⟨{v 0, v 1, v 2}, Or.inl (is3Clique_iff.2
      ⟨_, _, _, adj 0 (by omega), ad, adj 1 (by omega), rfl⟩)⟩
    have t0 : v 0 ∈ T := mem_frame.2 (by simp [T])
    have t1 : v 1 ∈ T := mem_frame.2 (by simp [T])
    have t2 : v 2 ∈ T := mem_frame.2 (by simp [T])
    have e1 : F 1 = T := by
      by_contra e
      exact (adj 0 (by omega)).ne (common_unique hx e (p 0 (by omega)).2 t0 (p 1 (by omega)).1 t1)
    have e2 : F 2 = T := by
      by_contra e
      exact (adj 1 (by omega)).ne (common_unique hx e (p 1 (by omega)).2 t1 (p 2 (by omega)).1 t2)
    have := h.different 1 (by omega) 2 (by omega) (e1.trans e2.symm)
    omega
  · have a := (p 3 (by omega)).2
    rw [c] at a
    have ne : ∀ i j, i < 4 → j < 4 → i ≠ j → v i ≠ v j := fun i j hi hj hij e => hij (hv i hi j hj e)
    have ad := (F 0).adj a (p 0 (by omega)).1 (ne 3 0 (by omega) (by omega) (by omega))
    exact OneCut.noSquare_orthGraph hx _ _ _ _ (ne 0 2 (by omega) (by omega) (by omega))
      (ne 1 3 (by omega) (by omega) (by omega)) (adj 0 (by omega)) (adj 1 (by omega)) (adj 2 (by omega)) ad

end FrameRings
