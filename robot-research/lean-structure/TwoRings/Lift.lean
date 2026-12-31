import TwoRings.Statement
import TwoRings.Polygons
import HalfTurn.Main

/-!
# From two induced polygons to two disjoint rings; any finite Kochen-Specker system
-/

open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings

namespace TwoRings

theorem before_lt {n k : ℕ} (hk : k < n) : before n k < n := by unfold before; split_ifs <;> omega

/-! ### A copy of the cycle graph gives a polygon -/

section graph
variable {V : Type} {G : SimpleGraph V}

theorem IsPolygon.pivot {n : ℕ} {F : ℕ → Frame G} {v : ℕ → V} (h : IsPolygon G n F v) : ∀ k < n, v k ∈ F k ∧ v k ∈ F (k + 1) := by
  refine fun k hk => ⟨(h.frame k hk).2, ?_⟩
  by_cases h1 : k + 1 < n
  · simpa [before] using (h.frame (k + 1) h1).1
  · obtain rfl : n = k + 1 := by omega
    rw [h.closed]; simpa [before] using (h.frame 0 (by omega)).1

theorem IsPolygon.of_embedding {n : ℕ} (hn : 5 ≤ n)
    (e : cycleGraph n ↪g G) : ∃ F v, IsPolygon G n F v ∧ ∀ k, ∃ i, v k = e i := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let v : ℕ → V := fun k => e ⟨k % (n + 2), Nat.mod_lt _ (by omega)⟩
  have hv : ∀ k (hk : k < n + 2), v k = e ⟨k, hk⟩ := fun k hk => by simp only [v, Nat.mod_eq_of_lt hk]
  have adj : ∀ k < n + 2, ∀ l < n + 2, G.Adj (v k) (v l) ↔ k = before (n + 2) l ∨ l = before (n + 2) k := by
    intro k hk l hl
    rw [hv k hk, hv l hl, e.map_adj_iff, cycleGraph_adj']
    simp only [Fin.sub_def, before]
    have m1 : (n + 2 - l + k) % (n + 2) = if l ≤ k then k - l else n + 2 - l + k := by
      split_ifs with h
      · rw [show n + 2 - l + k = k - l + (n + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have m2 : (n + 2 - k + l) % (n + 2) = if k ≤ l then l - k else n + 2 - k + l := by
      split_ifs with h
      · rw [show n + 2 - k + l = l - k + (n + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [m1, m2]
    split_ifs <;> omega
  have inj : ∀ k < n + 2, ∀ l < n + 2, v k = v l → k = l := fun k hk l hl h => by
    rw [hv k hk, hv l hl] at h; exact congrArg Fin.val (e.injective h)
  have ex : ∀ k, ∃ F : Frame G, k < n + 2 → v (before (n + 2) k) ∈ F ∧ v k ∈ F := fun k => by
    by_cases hk : k < n + 2
    · obtain ⟨F, h1, h2⟩ := exists_frame ((adj _ (before_lt hk) k hk).2 (.inl rfl))
      exact ⟨F, fun _ => ⟨h1, h2⟩⟩
    · obtain ⟨F, -⟩ := exists_frame ((adj _ (before_lt (show 0 < n + 2 by omega)) 0 (by omega)).2 (.inl rfl))
      exact ⟨F, fun h => absurd h hk⟩
  choose F hF using ex
  refine ⟨fun k => F (k % (n + 2)), v, ⟨by simp, fun k hk => ?_, inj, fun k hk l hl h => ?_, fun k hk l hl h => (adj k hk l hl).1 h⟩,
    fun k => ⟨_, rfl⟩⟩
  · simp only [Nat.mod_eq_of_lt hk]; exact hF k hk
  · simp only [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
    by_contra hkl
    have hk' := before_lt hk
    have hl' := before_lt hl
    obtain ⟨a1, a2⟩ := hF k hk
    obtain ⟨b1, b2⟩ := hF l hl
    rw [← h] at b1 b2
    -- three different rays in one frame, pairwise joined: impossible in an induced polygon with five sides
    have ad : ∀ i < n + 2, ∀ j < n + 2, i ≠ j → v i ∈ F k → v j ∈ F k → i = before (n + 2) j ∨ j = before (n + 2) i :=
      fun i hi j hj hij h1 h2 => (adj i hi j hj).1 ((F k).adj h1 h2 fun e => hij (inj i hi j hj e))
    have c1 := ad k hk l hl hkl a2 b2
    have c2 : before (n + 2) k ≠ l → _ := fun h => ad _ hk' l hl h a1 b2
    have c3 : k ≠ before (n + 2) l → _ := fun h => ad k hk _ hl' h a2 b1
    unfold before at *
    split_ifs at * <;> omega

/-- In each frame of a polygon the incoming and the outgoing pivot have different slots. -/
theorem IsPolygon.slots_ne {n : ℕ} {F : ℕ → Frame G} {v : ℕ → V} (h : IsPolygon G n F v) (hn : 2 ≤ n) (L : Slots G) :
    ∀ k < n, L.place (F k) (v k) ≠ L.place (F (before n k + 1)) (v (before n k)) := by
  intro k hk e
  have e1 : F (before n k + 1) = F k := by
    unfold before; split_ifs with h0
    · subst h0; rw [show n - 1 + 1 = n by omega]; exact h.closed
    · congr 1; omega
  rw [e1] at e
  have h1 := h.pivots k hk _ (before_lt hk) (L.inj _ _ (h.frame k hk).2 _ (h.frame k hk).1 e)
  unfold before at h1; split_ifs at h1 <;> omega

/-- A polygon with matchings that keep the pivots and move all axes is a ring. -/
theorem IsPolygon.isRing_iff {n : ℕ} {F : ℕ → Frame G} {v : ℕ → V} (h : IsPolygon G n F v) (L : Slots G) (β : ℕ → Equiv.Perm (Fin 3)) :
    IsRing L n F v β ↔ Keeps L n F v β ∧ MovesAll (around β n) :=
  ⟨fun r => ⟨r.keeps, r.moves⟩, fun r => ⟨h.closed, h.different, h.pivot, r.1, r.2⟩⟩

/-- **Section 4**: exactly `(2^n - (-1)^n) / 3` of the choices of turns make a polygon a ring; at least 11 for five or more sides. -/
theorem IsPolygon.count {n : ℕ} {F : ℕ → Frame G} {v : ℕ → V} (h : IsPolygon G n F v) (hn : 2 ≤ n) (L : Slots G) :
    (3 * (ringChoices L n F v).ncard : ℤ) = 2 ^ n - (-1) ^ n ∧ (5 ≤ n → 11 ≤ (ringChoices L n F v).ncard) := by
  classical
  have key : (3 * (ringChoices L n F v).ncard : ℤ) = 2 ^ n - (-1) ^ n := by
    rw [← count_choices hn (p := fun k => L.place (F k) (v k)) (q := fun k => L.place (F (k + 1)) (v k)) (h.slots_ne hn L), ← Set.ncard_coe_finset]
    congr 3
    ext β
    simp only [ringChoices, Set.mem_ofPred_eq, h.isRing_iff, Finset.coe_filter, Finset.mem_univ, true_and]
    refine and_congr_left fun _ => ⟨fun k i => by simpa using k i i.2, fun k i hi => by simpa [hi] using k ⟨i, hi⟩⟩
  refine ⟨key, fun h5 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rcases m with _ | m
  · norm_num at key; omega
  · have h1 : (2 : ℤ) ^ (m + 1 + 5) = 64 * 2 ^ m := by ring
    have h2 : (1 : ℤ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have h3 : ((-1 : ℤ)) ^ (m + 1 + 5) ≤ 1 := by rcases neg_one_pow_eq_or ℤ (m + 1 + 5) with e | e <;> rw [e]; norm_num
    rw [h1] at key
    omega

end graph

/-! ### Rays -/

variable {V : Type} {x : V → E}

/-- **Section 3**: every polygon can be lifted, for every numbering of the axes. -/
theorem IsPolygon.liftable (hx : IsRays x) {n : ℕ} {F : ℕ → Frame (orthGraph x)} {v : ℕ → V} (h : IsPolygon (orthGraph x) n F v)
    (hn : 2 ≤ n) (L : Axes x) : Liftable L n F v := by
  intro β hβ j hj
  obtain ⟨β', h1, h2, h3, h4⟩ := switch_two hn (p := fun k => L.place (F k) (v k)) (q := fun k => L.place (F (k + 1)) (v k))
    (h.slots_ne hn L.toSlots) hβ hj
  have r := (h.isRing_iff L.toSlots β').2 ⟨h1, h3⟩
  exact ⟨β', h2, r, fun k hk => r.turn_lt hx hk, r.half HalfTurn.halfTurn hx, h4⟩

/-- **Every finite Kochen-Specker system contains a ray-critical one.** -/
theorem exists_critical_sub [Fintype V] (hx : IsKS x) : ∃ S : Finset V, OneCut.RayCritical (fun v : S => x v) := by
  classical
  have hr := hx.isRays
  have rs : ∀ S : Finset V, IsRays (fun v : S => x v) := fun S =>
    ⟨fun _ => hr.ne_zero _, fun _ _ h => hr.not_parallel _ _ fun e => h (Subtype.ext e)⟩
  have h0 : ((Finset.univ : Finset (Finset V)).filter fun S : Finset V => ¬Colourable (orthGraph fun v : S => x v)).Nonempty := by
    refine ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    rintro ⟨c, h1, h2⟩
    refine (isKS_iff_not_colourable hr).1 hx ⟨{v | (⟨v, Finset.mem_univ v⟩ : (Finset.univ : Finset V)) ∈ c}, fun v hv w hw h => ?_, fun t ht => ?_⟩
    · exact h1 _ hv _ hw ⟨fun e => h.1 (congrArg Subtype.val e), h.2⟩
    · obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := is3Clique_iff.1 ht
      obtain ⟨u, hu, hc⟩ := h2 {⟨a, Finset.mem_univ a⟩, ⟨b, Finset.mem_univ b⟩, ⟨d, Finset.mem_univ d⟩} (is3Clique_iff.2
        ⟨_, _, _, ⟨fun e => ab.1 (congrArg Subtype.val e), ab.2⟩, ⟨fun e => ad.1 (congrArg Subtype.val e), ad.2⟩,
          ⟨fun e => bd.1 (congrArg Subtype.val e), bd.2⟩, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [⟨a, by simp, hc⟩, ⟨b, by simp, hc⟩, ⟨d, by simp, hc⟩]
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image _ Finset.card h0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmin
  refine ⟨S, (isKS_iff_not_colourable (rs S)).2 hS, fun q => ?_⟩
  obtain ⟨c, h1, h2⟩ : Colourable (orthGraph fun v : (S.erase q.1 : Finset V) => x v) := by
    by_contra hn
    exact absurd (hmin _ hn) (not_le.2 (Finset.card_erase_lt_of_mem q.2))
  refine ⟨{v | ∃ h : v.1 ∈ S.erase q.1, ⟨v.1, h⟩ ∈ c}, fun ⟨h, _⟩ => (Finset.mem_erase.1 h).1 rfl, ?_, fun t ht hq => ?_⟩
  · rintro v ⟨hv, hvc⟩ w ⟨hw, hwc⟩ h
    exact h1 _ hvc _ hwc ⟨fun e => h.1 (Subtype.ext (congrArg (fun z : (S.erase q.1 : Finset V) => z.1) e)), h.2⟩
  · obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := is3Clique_iff.1 (show (orthGraph fun v : S => x v).IsNClique 3 t from (@mem_cliqueFinset_iff _ _ _ (_) (_) _ _).1 ht)
    have m : ∀ u ∈ ({a, b, d} : Finset S), u.1 ∈ S.erase q.1 := fun u hu =>
      Finset.mem_erase.2 ⟨fun e => hq (Subtype.ext e ▸ hu), u.2⟩
    have ma := m a (by simp)
    have mb := m b (by simp)
    have md := m d (by simp)
    obtain ⟨u, hu, hc⟩ := h2 {⟨a.1, ma⟩, ⟨b.1, mb⟩, ⟨d.1, md⟩} (is3Clique_iff.2 ⟨_, _, _,
      ⟨fun e => ab.1 (Subtype.ext (congrArg (fun z : (S.erase q.1 : Finset V) => z.1) e)), ab.2⟩, ⟨fun e => ad.1 (Subtype.ext (congrArg (fun z : (S.erase q.1 : Finset V) => z.1) e)), ad.2⟩,
      ⟨fun e => bd.1 (Subtype.ext (congrArg (fun z : (S.erase q.1 : Finset V) => z.1) e)), bd.2⟩, rfl⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [⟨a, by simp, ma, hc⟩, ⟨b, by simp, mb, hc⟩, ⟨d, by simp, md, hc⟩]

/-- **Two disjoint induced polygons in any finite Kochen-Specker system**, all pivots different and all frames different. -/
theorem two_polygons [Fintype V] (hx : IsKS x) : ∃ m n F v F' v', 5 ≤ m ∧ 5 ≤ n ∧ IsPolygon (orthGraph x) m F v ∧
    IsPolygon (orthGraph x) n F' v' ∧ (∀ k < m, ∀ l < n, v k ≠ v' l) ∧ ∀ k < m, ∀ l < n, F k ≠ F' l := by
  classical
  have hr := hx.isRays
  obtain ⟨S, hS⟩ := exists_critical_sub hx
  obtain ⟨m, n, hm, hn, e, f, hd⟩ := two_polygons_of_critical hS
  let i : orthGraph (fun v : S => x v) ↪g orthGraph x := ⟨⟨Subtype.val, Subtype.val_injective⟩, fun {a b} =>
    ⟨fun h => ⟨fun k => h.1 (congrArg Subtype.val k), h.2⟩, fun h => ⟨fun k => h.1 (Subtype.ext k), h.2⟩⟩⟩
  obtain ⟨F, v, h1, hv⟩ := IsPolygon.of_embedding hm (i.comp e)
  obtain ⟨F', v', h2, hv'⟩ := IsPolygon.of_embedding hn (i.comp f)
  have dv : ∀ k l, v k ≠ v' l := fun k l h => by
    obtain ⟨a, ha⟩ := hv k
    obtain ⟨b, hb⟩ := hv' l
    exact hd a b (Subtype.ext (ha.symm.trans (h.trans hb)))
  refine ⟨m, n, F, v, F', v', hm, hn, h1, h2, fun k _ l _ => dv k l, fun k hk l hl h => ?_⟩
  -- a common frame would contain two pivots of each polygon
  have a1 := h1.frame k hk
  have a2 := h2.frame l hl
  rw [← h] at a2
  have n1 : v (before m k) ≠ v k := fun e => by
    have := h1.pivots _ (before_lt hk) k hk e; unfold before at this; split_ifs at this <;> omega
  have n2 : v' (before n l) ≠ v' l := fun e => by
    have := h2.pivots _ (before_lt hl) l hl e; unfold before at this; split_ifs at this <;> omega
  have : ({v (before m k), v k, v' (before n l), v' l} : Finset V) ⊆ (F k).1 := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    exacts [a1.1, a1.2, a2.1, a2.2]
  have h3 := (Finset.card_le_card this).trans (F k).card_le
  rw [Finset.card_insert_of_notMem (by simp [n1, dv]), Finset.card_insert_of_notMem (by simp [dv]), Finset.card_pair n2] at h3
  omega

end TwoRings
