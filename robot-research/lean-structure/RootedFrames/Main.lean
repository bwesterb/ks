import RootedFrames.Labels

/-!
# One base as the coordinate frame: the theorems about rays

READ THIS.  `x v` are nonzero vectors in space, `T` is ANY finite list of bases among them; right angles outside the listed bases are allowed and count.
`may_of_orth`: the labels of two rays at a right angle; `base_types`: every base, for any orthonormal frame of space; `repair_test`: if some octant is not omitted, there is a colouring; `repair_fails`: the same for a
list without a colouring, for every octant, plane and orthonormal frame, whether or not its axes are rays of the system; `frame_unlisted`: four interior triples if the frame is no listed base; `exists_form`: every list
without a colouring, seen from any of its bases, satisfies `Form`; `exists_form_at`: and a chosen interior ray may be put in the octant 0; `exists_passes`, `discard`: the same for the program `passes`; `search`: if a search refutes all labels that pass, there is a colouring.
-/

open scoped InnerProductSpace
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual TwoThreefold SevenApart30
open TwelveInterior hiding pos

namespace RootedFrames

open Place

section
variable {V : Type} {x : V → E} {e : Fin 3 → E} {T : Finset (Finset V)}

/-- **Right angles and labels**: for ANY orthonormal frame, two rays at a right angle have labels allowed by `May`. -/
theorem may_of_orth (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) {v w : V} (h : ⟪x v, x w⟫_ℝ = 0) : May (placeOf x e v) (placeOf x e w) = true := by
  have o := (orth_iff he).1 h
  have o' : dot (at_ x e w) (at_ x e v) = 0 := (orth_iff he).1 (by rw [real_inner_comm]; exact h)
  unfold placeOf
  rcases place_cases (coords_ne he (h0 v)) with ⟨i, a⟩ | ⟨i, a⟩ | ⟨q, a⟩ <;> rcases place_cases (coords_ne he (h0 w)) with ⟨j, b⟩ | ⟨j, b⟩ | ⟨r, b⟩
  · rw [place_of_ax a, place_of_ax b]; simp only [May, ne_eq, decide_eq_true_eq]; rintro rfl
    exact b.1 (a.zero o)
  · rw [place_of_ax a, place_of_pl b]; simp only [May, decide_eq_true_eq]
    by_contra n; exact b.2 i n (a.zero o)
  · exact absurd (a.zero o) (b.ne i)
  · rw [place_of_pl a, place_of_ax b]; simp only [May, decide_eq_true_eq]
    by_contra n; exact a.2 j n (b.zero o')
  · obtain rfl : i = j := by by_contra n; exact Pl.cross n a b o
    rw [place_of_pl a, place_of_pl b]; simp only [May, decide_eq_true_eq]; exact ⟨trivial, plane_signs a b o⟩
  · rw [place_of_pl a, place_of_oct b]; simp only [May, decide_eq_true_eq]; exact plane_inner a b o
  · exact absurd (b.zero o') (a.ne j)
  · rw [place_of_oct a, place_of_pl b]; simp only [May, decide_eq_true_eq]; exact plane_inner b a o'
  · rw [place_of_oct a, place_of_oct b]; simp only [May, ne_eq, decide_eq_true_eq]; rintro rfl; exact a.not_perp b o

/-- The other direction for an axis: the ray on the axis `i` is at a right angle to every ray of the plane `i`. -/
theorem axis_orth (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) {v w : V} {i : Fin 3} {s : Bool} (hv : placeOf x e v = axis i) (hw : placeOf x e w = plane i s) : ⟪x v, x w⟫_ℝ = 0 := by
  have a := (place_axis (coords_ne he (h0 v))).1 hv
  have b := ((place_plane (coords_ne he (h0 w))).1 hw).1
  rw [orth_iff he, dot_cyc i, show at_ x e w i = 0 from b.1, show at_ x e v (i + 1) = 0 from a.2 _ (TwoThreefold.cyc i).1, show at_ x e v (i + 2) = 0 from a.2 _ (TwoThreefold.cyc i).2.1]; ring

theorem label_axis (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) {v : V} {i : Fin 3} : placeOf x e v = axis i ↔ OnLine x (e i) v :=
  (place_axis (coords_ne he (h0 v))).trans ⟨onLine_of_ax he, ax_of_onLine he (h0 v)⟩

theorem label_plane (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) {v : V} {i : Fin 3} : (∃ s, placeOf x e v = plane i s) ↔ ⟪e i, x v⟫_ℝ = 0 ∧ ∀ j, j ≠ i → ⟪e j, x v⟫_ℝ ≠ 0 :=
  ⟨fun ⟨_, h⟩ => ((place_plane (coords_ne he (h0 v))).1 h).1, fun h => ⟨_, place_of_pl (u := at_ x e v) h⟩⟩

theorem label_inner (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) {v : V} : (∃ q, placeOf x e v = inner q) ↔ ∀ j, ⟪e j, x v⟫_ℝ ≠ 0 := by
  constructor
  · rintro ⟨q, h⟩ j; exact ((place_inner (coords_ne he (h0 v))).1 h).ne j
  · intro h
    rcases place_cases (coords_ne he (h0 v)) with ⟨j, b⟩ | ⟨j, b⟩ | ⟨r, b⟩
    · obtain ⟨k, hk⟩ := exists_ne j; exact absurd (b.2 k hk) (h k)
    · exact absurd b.1 (h j)
    · exact ⟨r, place_of_oct b⟩

theorem adj_may (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) : ∀ v w, (orthGraph x).Adj v w → May (placeOf x e v) (placeOf x e w) = true := fun _ _ a => may_of_orth h0 he a.2

/-- **Every base for any orthonormal frame**: (1) three rays on the axes; (2) one axis and two rays of its plane, with opposite signs; (3) an interior triple: three different octants, exactly one is omitted; (4) a side:
one normal in a coordinate plane, two interior rays, in the two octants given by the sign of the normal. -/
theorem base_types (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) :
    (∀ v ∈ t, ∃ j, OnLine x (e j) v) ∨
    (∃ i, ∃ v ∈ t, OnLine x (e i) v ∧ ∃ u ∈ t, ∃ w ∈ t, ∃ s, u ≠ w ∧ placeOf x e u = plane i s ∧ placeOf x e w = plane i (!s)) ∨
    (Triple (placeOf x e) t ∧ (∀ v ∈ t, ∀ w ∈ t, v ≠ w → placeOf x e v ≠ placeOf x e w) ∧ ∃ q, ∀ r, (∃ v ∈ t, placeOf x e v = inner r) ↔ r ≠ q) ∨
    ∃ i, Side (placeOf x e) i t ∧ ∃ v ∈ t, ∃ s, placeOf x e v = plane i s ∧ (∀ w ∈ t, w ≠ v → ∃ q, placeOf x e w = inner q) ∧ ∀ r, (∃ w ∈ t, placeOf x e w = inner r) ↔ pos r i = s := by
  have hm := adj_may h0 he
  by_cases h : ∃ v ∈ t, ∃ i, placeOf x e v = axis i
  · obtain ⟨v, hv, i, a⟩ := h
    rcases on_axis hm ht hv a with b | b
    · exact Or.inl fun w hw => by obtain ⟨j, hj⟩ := b w hw; exact ⟨j, (label_axis h0 he).1 hj⟩
    · exact Or.inr (Or.inl ⟨i, v, hv, (label_axis h0 he).1 a, b⟩)
  · have off : ∀ v ∈ t, ∀ j, placeOf x e v ≠ axis j := fun v hv j k => h ⟨v, hv, j, k⟩
    rcases triple_or_side hm ht off with b | ⟨i, b⟩
    · exact Or.inr (Or.inr (Or.inl ⟨b, triple_word hm ht b⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, b, side_word hm ht b⟩))

theorem not_coloured : ¬Coloured x T ↔ GraphUncolourable (orthGraph x) T := by
  constructor
  · intro h c hc
    by_contra n
    exact h ⟨c, hc, fun t ht => by by_contra m; exact n ⟨t, ht, fun v hv k => m ⟨v, hv, k⟩⟩⟩
  · rintro h ⟨c, hc, a⟩
    obtain ⟨t, ht, m⟩ := h c hc
    obtain ⟨v, hv, k⟩ := a t ht
    exact m v hv k

/-- **The repair test**: any orthonormal frame, any list of bases.  If for some octant `q` and plane `i` no listed base omits `q` (every listed interior triple and every listed side in the plane `i` has a ray in the
octant `q`), then there is a colouring. -/
theorem repair_test (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) {q : Fin 4} {i : Fin 3} (h : ∀ t ∈ T, ¬Omits (placeOf x e) q i t) : Coloured x T := by
  by_contra n
  obtain ⟨t, ht, o⟩ := repair (adj_may h0 he) hT (not_coloured.1 n) q i
  exact h t ht o

/-- **Without a colouring the test fails for every octant and every plane.** -/
theorem repair_fails (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hU : ¬Coloured x T) (q : Fin 4) (i : Fin 3) : ∃ t ∈ T, Omits (placeOf x e) q i t :=
  repair (adj_may h0 he) hT (not_coloured.1 hU) q i

/-- **A frame that is no listed base**: without a colouring there are four listed bases that are interior triples, one omitting each octant. -/
theorem frame_unlisted (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hU : ¬Coloured x T) (hF : ∀ t ∈ T, ∃ v ∈ t, ∀ j, ¬OnLine x (e j) v) :
    ∃ f : Fin 4 → Finset V, Function.Injective f ∧ ∀ q, f q ∈ T ∧ Triple (placeOf x e) (f q) ∧ ∀ v ∈ f q, placeOf x e v ≠ inner q := by
  have hm := adj_may h0 he
  choose f a b c using unlisted hm hT (not_coloured.1 hU) (fun t ht => by obtain ⟨v, hv, n⟩ := hF t ht; exact ⟨v, hv, fun j k => n j ((label_axis h0 he).1 k)⟩)
  refine ⟨f, fun q r e' => ?_, fun q => ⟨a q, b q, c q⟩⟩
  obtain ⟨p, hp⟩ := (triple_word hm (hT _ (a q)) (b q)).2
  have k1 : q = p := by by_contra n; obtain ⟨v, hv, k⟩ := (hp q).2 n; exact c q v hv k
  have k2 : r = p := by by_contra n; obtain ⟨v, hv, k⟩ := (hp r).2 n; exact c r v (e' ▸ hv) k
  rw [k1, k2]

/-- Two different sides in one plane have no common interior ray. -/
theorem share (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) {t t' : Finset V} (ht : (orthGraph x).IsNClique 3 t) (ht' : (orthGraph x).IsNClique 3 t') {i : Fin 3} (h : Side (placeOf x e) i t)
    (h' : Side (placeOf x e) i t') {v : V} (hv : v ∈ t) (hv' : v ∈ t') {q : Fin 4} (iv : placeOf x e v = inner q) : t = t' := by
  have n0 := fun v => coords_ne he (hx.ne_zero v)
  obtain ⟨-, a, ha, s, pa⟩ := h; obtain ⟨-, b, hb, s', pb⟩ := h'
  have av : a ≠ v := by rintro rfl; rw [pa] at iv; cases iv
  have bv : b ≠ v := by rintro rfl; rw [pb] at iv; cases iv
  have o1 := (orth_iff he).1 (ht.1 ha hv av).2; have o2 := (orth_iff he).1 (ht'.1 hb hv' bv).2
  have A : Pl i (at_ x e a) := ((place_plane (n0 a)).1 pa).1; have B : Pl i (at_ x e b) := ((place_plane (n0 b)).1 pb).1; have I : InOct q (at_ x e v) := (place_inner (n0 v)).1 iv
  -- the two normals are on one line
  obtain rfl : a = b := by
    by_contra n
    obtain ⟨h1, h2, -⟩ := TwoThreefold.cyc i
    rw [dot_cyc i, A.1, zero_mul, zero_add] at o1; rw [dot_cyc i, B.1, zero_mul, zero_add] at o2
    have a1 := A.2 _ h1; have v2 := I.ne (i + 2)
    refine hx.not_parallel a b n (at_ x e b (i + 1) / at_ x e a (i + 1)) ((par_iff he).1 ?_)
    funext j
    have hj : j = i ∨ j = i + 1 ∨ j = i + 2 := by clear * -; revert i j; decide
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases hj with rfl | rfl | rfl
    · exact B.1.trans (by rw [show coords e (x a) j = 0 from A.1, mul_zero])
    · exact (div_mul_cancel₀ _ a1).symm
    · rw [div_mul_eq_mul_div, eq_div_iff a1]
      refine mul_right_cancel₀ v2 ?_
      linear_combination at_ x e a (i + 1) * o2 - at_ x e b (i + 1) * o1
  -- and two rays fix the third
  have key : ∀ {t t' : Finset V}, (orthGraph x).IsNClique 3 t → (orthGraph x).IsNClique 3 t' → a ∈ t → v ∈ t → a ∈ t' → v ∈ t' → t ⊆ t' := fun {t t'} ht ht' ha hv ha' hv' => by
    obtain ⟨u, w, hu, hw, au, aw, uw, all⟩ := three_of ht ha
    obtain ⟨z, hz, az, vz, tz⟩ : ∃ z ∈ t, a ≠ z ∧ v ≠ z ∧ ∀ y ∈ t, y = a ∨ y = v ∨ y = z := by
      rcases all v hv with rfl | rfl | rfl
      · exact absurd rfl av
      · exact ⟨w, hw, aw, uw, all⟩
      · exact ⟨u, hu, au, uw.symm, fun y hy => by rcases all y hy with h | h | h <;> simp [h]⟩
    obtain ⟨u', w', hu', hw', au', aw', uw', all'⟩ := three_of ht' ha'
    obtain ⟨z', hz', az', vz'⟩ : ∃ z ∈ t', a ≠ z ∧ v ≠ z := by
      rcases all' v hv' with rfl | rfl | rfl
      exacts [absurd rfl av, ⟨w', hw', aw', uw'⟩, ⟨u', hu', au', uw'.symm⟩]
    have e : z = z' := by
      by_contra n
      exact BowTies.no_ring_of_four ⟨hx.ne_zero, hx.not_parallel⟩ (a := a) (b := z) (c := v) (d := z') av n (ht.1 ha hz az).2 (ht.1 hz hv vz.symm).2 (ht'.1 hv' hz' vz').2 (ht'.1 hz' ha' az'.symm).2
    intro y hy
    rcases tz y hy with rfl | rfl | rfl
    exacts [ha', hv', e ▸ hz']
  exact Finset.Subset.antisymm (key ht ht' ha hv hb hv') (key ht' ht hb hv' ha hv)

/-- The unit vectors on the rays of a base. -/
theorem frame_of_base (h0 : ∀ v, x v ≠ 0) {F : Fin 3 → V} (hF : ∀ i j, i ≠ j → ⟪x (F i), x (F j)⟫_ℝ = 0) : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ ∀ i, OnLine x (e i) (F i) := by
  refine ⟨fun i => (‖x (F i)‖⁻¹ : ℝ) • x (F i), ⟨fun i => ?_, fun i j ij => ?_⟩, fun i => ⟨‖x (F i)‖, ?_⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 _))]
  · change ⟪_, _⟫_ℝ = 0
    rw [inner_smul_left, inner_smul_right, hF i j ij]; simp
  · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (h0 _)), one_smul]

/-- All conditions of `Form` hold for the labels of a list without a colouring, for a frame on three rays of the system. -/
theorem form_of (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) {F : Fin 3 → V} (hF : ∀ i, OnLine x (e i) (F i)) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hU : ¬Coloured x T) :
    Form (placeOf x e) F T where
  frame v i := (label_axis hx.ne_zero he).trans ⟨fun h => onLine_unique hx h (hF i), fun h => h ▸ hF i⟩
  shape t ht v hv w hw n := adj_may hx.ne_zero he v w ((hT t ht).1 hv hw n)
  share := fun t ht t' ht' _ h h' ⟨_, hv, hv', _, iv⟩ => share hx he (hT t ht) (hT t' ht') h h' hv hv' iv
  repair := repair_fails hx.ne_zero he hT hU

/-- **What a search with one base as frame may assume**: rays on different lines, any list of bases without a colouring, any listed base `F 0, F 1, F 2`: some orthonormal frame on these rays gives labels that satisfy
`Form`. -/
theorem exists_form (hx : Cutting.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hU : ¬Coloured x T) {F : Fin 3 → V} (hF : ∀ i j, i ≠ j → ⟪x (F i), x (F j)⟫_ℝ = 0) :
    ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ i, OnLine x (e i) (F i)) ∧ Form (placeOf x e) F T := by
  obtain ⟨e, he, l⟩ := frame_of_base hx.ne_zero hF
  exact ⟨e, he, l, form_of hx he l hT hU⟩

/-! ### The program -/

theorem different [DecidableEq V] {L : List (V × V × V)} (hT : ∀ t ∈ basesOf L, (orthGraph x).IsNClique 3 t) : ∀ t ∈ L, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := fun t ht => by
  have c : (trio t).card = 3 := (hT _ (mem_basesOf.2 ⟨t, ht, rfl⟩)).2
  unfold trio at c
  have two : ∀ a b : V, ({a, b} : Finset V).card ≤ 2 := fun a b => Finset.card_le_two
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [h, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at c; have := two t.2.1 t.2.2; omega
  · rw [h, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))] at c; have := two t.2.1 t.2.2; omega
  · rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at c; have := two t.1 t.2.2; omega

/-- **What a search may assume, as a program**: for the list `L` of all triples without a colouring and a listed or unlisted base `F 0, F 1, F 2` of the system, `passes` answers true for some frame on `F`. -/
theorem exists_passes [Fintype V] [DecidableEq V] {L : List (V × V × V)} (hx : Cutting.IsRays x) (hT : ∀ t ∈ basesOf L, (orthGraph x).IsNClique 3 t) (hU : ¬Coloured x (basesOf L)) {F : Fin 3 → V}
    (hF : ∀ i j, i ≠ j → ⟪x (F i), x (F j)⟫_ℝ = 0) : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ i, OnLine x (e i) (F i)) ∧ passes (placeOf x e) F L = true := by
  obtain ⟨e, he, l, f⟩ := exists_form hx hT hU hF
  exact ⟨e, he, l, (passes_iff (different hT)).2 f⟩

/-- **Discarding is right**: labels of real rays that do not pass the test belong to a system with a colouring. -/
theorem discard [Fintype V] [DecidableEq V] {L : List (V × V × V)} (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) {F : Fin 3 → V} (hF : ∀ i, OnLine x (e i) (F i))
    (hT : ∀ t ∈ basesOf L, (orthGraph x).IsNClique 3 t) (h : passes (placeOf x e) F L = false) : Coloured x (basesOf L) := by
  by_contra n
  rw [(passes_iff (different hT)).2 (form_of hx he hF hT n)] at h; cases h

open Classical in
/-- **All bases of a finite Kochen-Specker system**, seen from any of them (`IsKS`: rays on different lines without a colouring). -/
theorem ks_form [Fintype V] (h : IsKS x) {F : Fin 3 → V} (hF : ∀ i j, i ≠ j → ⟪x (F i), x (F j)⟫_ℝ = 0) :
    ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ i, OnLine x (e i) (F i)) ∧ Form (placeOf x e) F ((orthGraph x).cliqueFinset 3) := by
  refine exists_form ⟨h.ne_zero, h.not_parallel⟩ (fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) ?_ hF
  rintro ⟨c, hc, m⟩
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, cu, cv, cw⟩ := h.uncolourable c fun v hv w hw n o => hc v hv w hw ⟨n, o⟩
  obtain ⟨z, hz, k⟩ := m {u, v, w} (SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_iff.2 ⟨u, v, w, ⟨uv, o1⟩, ⟨uw, o2⟩, ⟨vw, o3⟩, rfl⟩))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [cu k, cv k, cw k]

/-! ### The signs of the axes -/

theorem turn_pos : ∀ r q i, pos (turn r q) i = (pos q i == pos r i) := by decide
theorem turn_self : ∀ r, turn r r = 0 := by decide
theorem turn_sg : ∀ r q i, SixResidual.sg (turn r q) i = SixResidual.sg r i * SixResidual.sg q i ∨ SixResidual.sg (turn r q) i = -(SixResidual.sg r i * SixResidual.sg q i) := by
  intro r q i; unfold SixResidual.sg; split_ifs <;> simp

/-- For each pair of octants one common sign. -/
theorem turn_sg' : ∀ r q, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ i, SixResidual.sg (turn r q) i = s * (SixResidual.sg r i * SixResidual.sg q i) := by
  intro r q
  by_cases h : r = 0 ∨ q = 0 ∨ r = q
  · refine ⟨1, Or.inl rfl, ?_⟩
    fin_cases r <;> fin_cases q <;> first | (exfalso; revert h; decide) | (intro i; fin_cases i <;> simp [turn, SixResidual.sg, Fin.ext_iff])
  · refine ⟨-1, Or.inr rfl, ?_⟩
    fin_cases r <;> fin_cases q <;> first | (exfalso; revert h; decide) | (intro i; fin_cases i <;> simp [turn, SixResidual.sg, Fin.ext_iff])

/-- **Turning round axes**: the frame with the signs of the octant `r` gives the labels `shift r`. -/
theorem shift_frame (h0 : ∀ v, x v ≠ 0) (he : Orthonormal ℝ e) (r : Fin 4) :
    ∃ e' : Fin 3 → E, Orthonormal ℝ e' ∧ (∀ i v, OnLine x (e' i) v ↔ OnLine x (e i) v) ∧ ∀ v, placeOf x e' v = shift r (placeOf x e v) := by
  have s1 : ∀ i, SixResidual.sg r i = 1 ∨ SixResidual.sg r i = -1 := fun i => by unfold SixResidual.sg; split_ifs <;> simp
  have s0 : ∀ i, SixResidual.sg r i ≠ 0 := fun i => by rcases s1 i with h | h <;> rw [h] <;> norm_num
  let e' : Fin 3 → E := fun i => SixResidual.sg r i • e i
  have he' : Orthonormal ℝ e' := by
    refine ⟨fun i => ?_, fun i j ij => ?_⟩
    · change ‖SixResidual.sg r i • e i‖ = 1
      rw [norm_smul, he.1 i]; rcases s1 i with h | h <;> rw [h] <;> simp
    · change ⟪SixResidual.sg r i • e i, SixResidual.sg r j • e j⟫_ℝ = 0
      rw [inner_smul_left, inner_smul_right, he.2 ij]; simp
  have at' : ∀ v i, at_ x e' v i = SixResidual.sg r i * at_ x e v i := fun v i => by change ⟪SixResidual.sg r i • e i, x v⟫_ℝ = _; rw [inner_smul_left]; rfl
  have lab : ∀ v, placeOf x e' v = shift r (placeOf x e v) := fun v => by
    unfold placeOf
    rcases place_cases (coords_ne he (h0 v)) with ⟨i, a⟩ | ⟨i, a⟩ | ⟨q, a⟩
    · rw [place_of_ax a]
      exact place_of_ax ⟨by rw [at']; exact mul_ne_zero (s0 i) a.1, fun j hj => by rw [at', show at_ x e v j = 0 from a.2 j hj, mul_zero]⟩
    · have b : Pl i (at_ x e' v) := ⟨by rw [at', show at_ x e v i = 0 from a.1, mul_zero], fun j hj => by rw [at']; exact mul_ne_zero (s0 j) (a.2 j hj)⟩
      rw [place_of_pl a, place_of_pl b]
      have n : at_ x e v (i + 1) * at_ x e v (i + 2) ≠ 0 := mul_ne_zero (a.2 _ (TwoThreefold.cyc i).1) (a.2 _ (TwoThreefold.cyc i).2.1)
      have m : at_ x e' v (i + 1) * at_ x e' v (i + 2) = (SixResidual.sg r (i + 1) * SixResidual.sg r (i + 2)) * (at_ x e v (i + 1) * at_ x e v (i + 2)) := by rw [at', at']; ring
      have k : ∀ (r : Fin 4) (i : Fin 3), SixResidual.sg r (i + 1) * SixResidual.sg r (i + 2) = if pos r i = true then 1 else -1 := by
        intro r i; fin_cases r <;> fin_cases i <;> simp [SixResidual.sg, pos, Fin.ext_iff]
      rw [m, k]; simp only [shift]; congr 1
      cases pos r i
      · simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul, beq_false]
        rcases lt_or_gt_of_ne n with h | h
        · simp [h, h.le]
        · simp [h, h.le]
      · simp
    · rw [place_of_oct a]
      obtain ⟨s, hs⟩ := a
      obtain ⟨t, ht, k⟩ := turn_sg' r q
      refine place_of_oct ⟨t * s, fun i => ?_⟩
      have t2 : t * t = 1 := by rcases ht with h | h <;> rw [h] <;> norm_num
      have r2 : SixResidual.sg r i * SixResidual.sg r i = 1 := by rcases s1 i with h | h <;> rw [h] <;> norm_num
      have := hs i
      rw [at', k i]
      calc 0 < s * (SixResidual.sg q i * at_ x e v i) := this
        _ = t * t * (SixResidual.sg r i * SixResidual.sg r i) * (s * (SixResidual.sg q i * at_ x e v i)) := by rw [t2, r2]; ring
        _ = _ := by ring
  refine ⟨e', he', fun i v => ?_, lab⟩
  rw [← label_axis h0 he, ← label_axis h0 he', lab v]
  rcases placeOf x e v with j | ⟨j, s⟩ | q <;> simp [shift]

/-- **The normalisation**: the same with a chosen interior ray (or, with `r`, any chosen octant) in the octant 0. -/
theorem exists_form_at (hx : Cutting.IsRays x) (hT : ∀ t ∈ T, (orthGraph x).IsNClique 3 t) (hU : ¬Coloured x T) {F : Fin 3 → V} (hF : ∀ i j, i ≠ j → ⟪x (F i), x (F j)⟫_ℝ = 0) {v : V}
    (hv : ∀ i, ⟪x (F i), x v⟫_ℝ ≠ 0) :
    ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ i, OnLine x (e i) (F i)) ∧ Form (placeOf x e) F T ∧ placeOf x e v = inner 0 := by
  obtain ⟨e, he, l⟩ := frame_of_base hx.ne_zero hF
  obtain ⟨q, hq⟩ := (label_inner hx.ne_zero he (v := v)).2 fun j k => hv j (by obtain ⟨c, hc⟩ := l j; rw [hc, inner_smul_left, k, mul_zero])
  obtain ⟨e', he', l', s⟩ := shift_frame hx.ne_zero he q
  exact ⟨e', he', fun i => (l' i _).2 (l i), form_of hx he' (fun i => (l' i _).2 (l i)) hT hU, by rw [s, hq]; simp [shift, turn_self]⟩

/-- **How a search is used**: if no labels that pass the test are the labels of the rays for a frame on `F` (this is what the search must show), there is a colouring. -/
theorem search [Fintype V] [DecidableEq V] {L : List (V × V × V)} (hx : Cutting.IsRays x) (hT : ∀ t ∈ basesOf L, (orthGraph x).IsNClique 3 t) {F : Fin 3 → V} (hF : ∀ i j, i ≠ j → ⟪x (F i), x (F j)⟫_ℝ = 0)
    (none : ∀ lab : V → Place, passes lab F L = true → ¬∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ i, OnLine x (e i) (F i)) ∧ lab = placeOf x e) : Coloured x (basesOf L) := by
  by_contra hU
  obtain ⟨e, he, l, p⟩ := exists_passes hx hT hU hF
  exact none _ p ⟨e, he, l, rfl⟩

end

end RootedFrames
