import QuadrantSwitches.Turns
import QuadrantSwitches.Path

/-!
# Switching one projection class at a time: main theorems (math-model 051l)

`x` is a finite set of different rays of ℝ³ (`IsRays x`), `v` one of them that cannot be zero (`CannotBeZero x v`);
`t = (untouched x (allBases x) (x v)).card` is the number of bases without a neighbour of `v`; "horizontal" and "active"
are relative to `v`.  `ks_cannotBeZero`: in a Kochen-Specker system this holds for every ray `v`.

The same theorems for any vector `p ≠ 0` in place of `x v` and any list `T` of bases (hypotheses `Bases x T`,
`Blocks x T p`) are `selection`, `weights`, `unpaired`, `paired`, `largest`, `mult_le`, `top_structure`, `top_unique`,
`two_repeated`, `thirteen`, `weights_five`, `rotations`, `path`; `ks_blocks`: in a Kochen-Specker system the hypothesis
holds for all bases and **every** vector `p`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies Relation

namespace QuadrantSwitches

variable {V : Type} [Fintype V] {x : V → E} {v : V} {a b : E}

/-! ### The hypotheses -/

theorem allBases_bases (x : V → E) : Bases x (allBases x) := fun _ h => SimpleGraph.mem_cliqueFinset_iff.1 h

theorem mem_allBases {t : Finset V} : t ∈ allBases x ↔ (orthGraph x).IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff

theorem CannotBeZero.blocks (h : CannotBeZero x v) : Blocks x (allBases x) (x v) :=
  fun c h1 h2 => h c h1 fun hv => h2 v hv 1 (one_smul ℝ _).symm

/-- In a Kochen-Specker system all bases together have no colouring, whatever `p` is. -/
theorem ks_blocks (h : IsKS x) (p : E) : Blocks x (allBases x) p := by
  intro c h1 _
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable c h1
  refine ⟨{u, v, w}, tri_of_adj ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩, fun z hz => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-- **In a Kochen-Specker system no ray can be zero.** -/
theorem ks_cannotBeZero (h : IsKS x) (v : V) : IsRays x ∧ CannotBeZero x v := by
  refine ⟨⟨h.ne_zero, h.not_parallel⟩, fun c h1 _ => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable c h1
  refine ⟨{u, v, w}, tri_of_adj ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩, fun z hz => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> assumption

/-! ### Section 1 -/

/-- **The four selections.**  (Holds for every ray `v`, forced or not.)  For each quadrant `j` there is a choice of 1s that
leaves `v` at zero, contains exactly the active rays of quadrant `j`, no two rays at a right angle, and meets every base
that is not untouched. -/
theorem four_selections (hx : IsRays x) (X : Axes (x v) a b) (j : ZMod 4) :
    ∃ c : Set V, (∀ u ∈ c, ∀ w ∈ c, u ≠ w → ⟪x u, x w⟫_ℝ ≠ 0) ∧ v ∉ c ∧
      (∀ u, Active x (x v) u → (u ∈ c ↔ quadrant (x v) a b (x u) = j)) ∧
      ∀ t ∈ allBases x, t ∉ untouched x (allBases x) (x v) → ∃ u ∈ t, u ∈ c := by
  have hp := hx.ne_zero v
  obtain ⟨f, P⟩ := quadrant_fits hx hp X
  obtain ⟨c, h1, h2, h3, h4⟩ := selection hx hp f (P.free j)
  refine ⟨c, h1, fun hv => h2 v hv 1 (one_smul ℝ _).symm, h3, fun t ht hu => h4 t (allBases_bases x t ht) ?_⟩
  by_contra! hc
  exact hu (mem_untouched.2 ⟨ht, hc⟩)

/-! ### Section 2 -/

/-- **Inequality (2)**: `4 + ∑ (w_{j+1} - w_j)₊ ≤ t` for the weights of the group of any ray `u` (natural numbers: the
difference is 0 if it would be negative), for every choice of the borders of the quadrants. -/
theorem inequality_two (hx : IsRays x) (hv : CannotBeZero x v) (X : Axes (x v) a b) (u : V) :
    4 + ∑ j, (weight x (allBases x) (x v) a b u (j + 1) - weight x (allBases x) (x v) a b u j)
      ≤ (untouched x (allBases x) (x v)).card :=
  weights hx (allBases_bases x) (hx.ne_zero v) hv.blocks X u

/-- **Formula (3)**: `t ≥ 4 + max(|a - b|, 2p - a, 2q - b)` for a perpendicular pair of horizontals `h`, `h'`; `a`, `b` count
the untouched bases that contain a neighbour of `h`, of `h'`, and `u`, `w` are any neighbours of `h`, `h'` (`p = d(u)`,
`q = d(w)`). -/
theorem formula_three (hx : IsRays x) (hv : CannotBeZero x v) {h h' : V} (hh : Horizontal x (x v) h)
    (hh' : Horizontal x (x v) h') (o : Orth x h h') {u w : V} (hu : Orth x h u) (hw : Orth x h' w) :
    4 + max |(meeting x (allBases x) (x v) h : ℤ) - meeting x (allBases x) (x v) h'|
      (max (2 * mult x (allBases x) (x v) u - meeting x (allBases x) (x v) h)
        (2 * mult x (allBases x) (x v) w - meeting x (allBases x) (x v) h'))
      ≤ (untouched x (allBases x) (x v)).card := by
  have hT := allBases_bases x
  have hp := hx.ne_zero v
  have h1 := paired hx hT hp hv.blocks hh hh' o
  have h2 := paired hx hT hp hv.blocks hh' hh (osymm o)
  have h3 := largest hx hT hp hv.blocks hh hu
  have h4 := largest hx hT hp hv.blocks hh' hw
  have : max |(meeting x (allBases x) (x v) h : ℤ) - meeting x (allBases x) (x v) h'|
      (max (2 * mult x (allBases x) (x v) u - meeting x (allBases x) (x v) h)
        (2 * mult x (allBases x) (x v) w - meeting x (allBases x) (x v) h'))
      ≤ (untouched x (allBases x) (x v)).card - 4 :=
    max_le (abs_le.2 ⟨by omega, by omega⟩) (max_le (by omega) (by omega))
  linarith

/-- **An unpaired horizontal ray**: at most `t - 4` untouched bases contain a neighbour of it. -/
theorem unpaired_bound (hx : IsRays x) (hv : CannotBeZero x v) {h : V} (hh : Horizontal x (x v) h)
    (hn : ∀ h', Horizontal x (x v) h' → ¬Orth x h h') :
    meeting x (allBases x) (x v) h + 4 ≤ (untouched x (allBases x) (x v)).card :=
  unpaired hx (allBases_bases x) (hx.ne_zero v) hv.blocks hh hn

/-- **A perpendicular pair of horizontals**: the two counts differ by at most `t - 4`. -/
theorem paired_bound (hx : IsRays x) (hv : CannotBeZero x v) {h h' : V} (hh : Horizontal x (x v) h)
    (hh' : Horizontal x (x v) h') (o : Orth x h h') :
    |(meeting x (allBases x) (x v) h : ℤ) - meeting x (allBases x) (x v) h'| ≤
      (untouched x (allBases x) (x v)).card - 4 := by
  have h1 := paired hx (allBases_bases x) (hx.ne_zero v) hv.blocks hh hh' o
  have h2 := paired hx (allBases_bases x) (hx.ne_zero v) hv.blocks hh' hh (osymm o)
  exact abs_le.2 ⟨by omega, by omega⟩

/-! ### Section 3 -/

/-- **No ray occurs in more than `t - 3` untouched bases**, for every `t`. -/
theorem multiplicity (hx : IsRays x) (hv : CannotBeZero x v) (u : V) :
    mult x (allBases x) (x v) u + 3 ≤ (untouched x (allBases x) (x v)).card :=
  mult_le hx (allBases_bases x) (hx.ne_zero v) hv.blocks u

/-- **For `t ≥ 6` at most one ray occurs in `t - 3` untouched bases.** -/
theorem multiplicity_unique (hx : IsRays x) (hv : CannotBeZero x v) (h6 : 6 ≤ (untouched x (allBases x) (x v)).card)
    {u w : V} (hu : mult x (allBases x) (x v) u + 3 = (untouched x (allBases x) (x v)).card)
    (hw : mult x (allBases x) (x v) w + 3 = (untouched x (allBases x) (x v)).card) : u = w :=
  top_unique hx (allBases_bases x) (hx.ne_zero v) hv.blocks h6 hu hw

/-- **Five untouched bases contain at least thirteen different rays**; no ray occurs three times, at most two occur twice. -/
theorem five_untouched (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (untouched x (allBases x) (x v)).card = 5) :
    13 ≤ (usedRays x (allBases x) (x v)).card ∧ (∀ u, mult x (allBases x) (x v) u ≤ 2) ∧
      {u | mult x (allBases x) (x v) u = 2}.toFinset.card ≤ 2 := by
  have h2 : ∀ u, mult x (allBases x) (x v) u ≤ 2 := fun u => by have := multiplicity hx hv u; omega
  refine ⟨thirteen hx (allBases_bases x) (hx.ne_zero v) hv.blocks h5, h2, ?_⟩
  refine le_trans (Finset.card_le_card fun u hu => ?_) (two_repeated hx (allBases_bases x) (hx.ne_zero v) hv.blocks h5)
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hu ⊢
  exact hu.ge

/-- **A ray in `t - 3` untouched bases needs a perpendicular pair of horizontals, both of degree at least four**, and
different such rays need different pairs (no horizontal ray in common), if `t ≥ 5`.  (At `t = 5` these are the rays that occur twice.) -/
theorem own_pair (hx : IsRays x) (hv : CannotBeZero x v) :
    (∀ u, mult x (allBases x) (x v) u + 3 = (untouched x (allBases x) (x v)).card → ∃ h h', Horizontal x (x v) h ∧
      Horizontal x (x v) h' ∧ Orth x h h' ∧ Orth x h u ∧ 4 ≤ {w | (orthGraph x).Adj h w}.toFinset.card ∧
      4 ≤ {w | (orthGraph x).Adj h' w}.toFinset.card) ∧
    (5 ≤ (untouched x (allBases x) (x v)).card → ∀ u w, u ≠ w →
      mult x (allBases x) (x v) u + 3 = (untouched x (allBases x) (x v)).card →
      mult x (allBases x) (x v) w + 3 = (untouched x (allBases x) (x v)).card →
      ∀ h k, Orth x h u → Orth x k w → ¬Mates x (x v) h k) := by
  have hT := allBases_bases x
  have hp := hx.ne_zero v
  constructor
  · intro u hu
    obtain ⟨h, h', y, z, z', hh, hh', o, o1, o2, o3, o4, n1, n2, dy, dz, dz', -, -⟩ := top_structure hx hT hp hv.blocks hu
    have := four_le hx hT hp hv.blocks
    have deg : ∀ h h' u y, Horizontal x (x v) h → Horizontal x (x v) h' → Orth x h h' → Orth x h u → Orth x h y → u ≠ y →
        Active x (x v) u → Active x (x v) y → 4 ≤ {w | (orthGraph x).Adj h w}.toFinset.card := by
      intro h h' u y hh hh' o o1 o2 n au ay
      have vh : v ≠ h' := by rintro rfl; exact hp (inner_self_eq_zero.1 hh')
      have vu : v ≠ u := by rintro rfl; exact au.2 1 (one_smul ℝ _).symm
      have vy : v ≠ y := by rintro rfl; exact ay.2 1 (one_smul ℝ _).symm
      have hu : h' ≠ u := by rintro rfl; exact au.1 hh'
      have hy : h' ≠ y := by rintro rfl; exact ay.1 hh'
      have c : ({v, h', u, y} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [vh, vu, vy]), Finset.card_insert_of_notMem (by simp [hu, hy]),
          Finset.card_pair n]
      rw [← c]
      refine Finset.card_le_card fun w hw => ?_
      have ov : Orth x h v := osymm hh
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨orth_ne hx ov, ov⟩
      · exact ⟨orth_ne hx o, o⟩
      · exact ⟨orth_ne hx o1, o1⟩
      · exact ⟨orth_ne hx o2, o2⟩
    have ac := fun {u} (h : mult x (allBases x) (x v) u ≠ 0) => mult_active hx hT h
    exact ⟨h, h', hh, hh', o, o1, deg h h' u y hh hh' o o1 o2 n1 (ac (by omega)) (ac (by omega)),
      deg h' h z z' hh' hh (osymm o) o3 o4 n2 (ac (by omega)) (ac (by omega))⟩
  · intro h5 u w n hu hw h k o o' M
    obtain ⟨_, _, y, z, z', -, -, -, -, -, -, -, -, -, dy, dz, dz', only, -⟩ := top_structure hx hT hp hv.blocks hu
    have s : SameGroup x (x v) u w :=
      ⟨mult_active hx hT (by omega), mult_active hx hT (by omega), Or.inr ⟨h, k, M, o, o'⟩⟩
    rcases only w s (by omega) with e | e | e | e
    · exact n e.symm
    all_goals subst e; omega

/-- **The weights at `t = 5`**, up to a turn. -/
theorem five_weights (hx : IsRays x) (hv : CannotBeZero x v) (X : Axes (x v) a b)
    (h5 : (untouched x (allBases x) (x v)).card = 5) {u : V} (hu : u ∈ usedRays x (allBases x) (x v)) :
    ∃ q : ZMod 4, (weight x (allBases x) (x v) a b u q, weight x (allBases x) (x v) a b u (q + 1),
      weight x (allBases x) (x v) a b u (q + 2), weight x (allBases x) (x v) a b u (q + 3)) ∈
      ([(1, 0, 0, 0), (1, 1, 0, 0), (1, 1, 1, 0), (1, 1, 1, 1), (2, 1, 1, 1)] : List (ℕ × ℕ × ℕ × ℕ)) :=
  weights_five hx (allBases_bases x) (hx.ne_zero v) hv.blocks X h5 hu

/-- **Four untouched bases**: `B 0, B 1, B 2, B 3`, each one the quarter-turn about `v` of the one before; twelve different
rays. -/
theorem four_untouched (hx : IsRays x) (hv : CannotBeZero x v) (X : Axes (x v) a b)
    (h4 : (untouched x (allBases x) (x v)).card = 4) :
    (∃ B : ZMod 4 → Finset V, (∀ t, t ∈ untouched x (allBases x) (x v) ↔ ∃ j, t = B j) ∧
      ∀ j, ∀ u ∈ B j, ∃ w ∈ B (j + 1), ∃ r : ℝ, x w = r • turned (x v) a b (x u)) ∧
    (usedRays x (allBases x) (x v)).card = 12 :=
  ⟨rotations hx (allBases_bases x) (hx.ne_zero v) hv.blocks X h4, twelve hx (allBases_bases x) (hx.ne_zero v) hv.blocks h4⟩

/-! ### Section 4 -/

/-- **The directed path**, for any two different quadrants `i`, `j` (the text: `j = i + 1`): from an `i`-ray of an untouched
base without `j`-ray to a `j`-ray of an untouched base without `i`-ray, by steps inside a group and along arrows. -/
theorem directed_path (hx : IsRays x) (hv : CannotBeZero x v) (X : Axes (x v) a b) {i j : ZMod 4} (n : i ≠ j) :
    ∃ u w, (∃ t ∈ untouched x (allBases x) (x v), u ∈ t ∧ quadrant (x v) a b (x u) = i ∧
        ∀ z ∈ t, quadrant (x v) a b (x z) ≠ j) ∧
      (∃ t ∈ untouched x (allBases x) (x v), w ∈ t ∧ quadrant (x v) a b (x w) = j ∧
        ∀ z ∈ t, quadrant (x v) a b (x z) ≠ i) ∧
      ReflTransGen (PathStep x (allBases x) (x v) (fun u => quadrant (x v) a b (x u)) i j) u w := by
  obtain ⟨f, P⟩ := quadrant_fits hx (hx.ne_zero v) X
  exact path hx (allBases_bases x) (hx.ne_zero v) hv.blocks f P n

omit [Fintype V] in
/-- "All these arrows strictly increase the residue of the angle modulo 90 degrees", and the residue is constant in a
group: so a path without reversed arrows never comes back to a group it has left along an arrow. -/
theorem arrows_increase (hx : IsRays x) (X : Axes (x v) a b) (u w : V) :
    (Active x (x v) u → Active x (x v) w → Orth x u w → quadrant (x v) a b (x w) = quadrant (x v) a b (x u) + 1 →
      angle (x v) a b (x u) < angle (x v) a b (x w)) ∧
    (SameGroup x (x v) u w → angle (x v) a b (x u) = angle (x v) a b (x w)) :=
  ⟨fun hu hw o => (geo_obtuse (hx.ne_zero v) X hu hw o).2, angle_group hx (hx.ne_zero v) X⟩

/-! ### Kochen-Specker systems -/

/-- **For every ray `v` of a Kochen-Specker system**: the numerical statements of the theorem. -/
theorem ks_summary (h : IsKS x) (v : V) :
    4 ≤ (untouched x (allBases x) (x v)).card ∧
    (∀ u, mult x (allBases x) (x v) u + 3 ≤ (untouched x (allBases x) (x v)).card) ∧
    (6 ≤ (untouched x (allBases x) (x v)).card →
      {u | mult x (allBases x) (x v) u + 3 = (untouched x (allBases x) (x v)).card}.toFinset.card ≤ 1) ∧
    ((untouched x (allBases x) (x v)).card = 5 → 13 ≤ (usedRays x (allBases x) (x v)).card ∧
      {u | mult x (allBases x) (x v) u = 2}.toFinset.card ≤ 2) ∧
    (∀ k, Horizontal x (x v) k → (∀ k', Horizontal x (x v) k' → ¬Orth x k k') →
      meeting x (allBases x) (x v) k + 4 ≤ (untouched x (allBases x) (x v)).card) ∧
    ∀ k k', Horizontal x (x v) k → Horizontal x (x v) k' → Orth x k k' →
      |(meeting x (allBases x) (x v) k : ℤ) - meeting x (allBases x) (x v) k'| ≤
        (untouched x (allBases x) (x v)).card - 4 := by
  obtain ⟨hx, hv⟩ := ks_cannotBeZero h v
  refine ⟨four_le hx (allBases_bases x) (hx.ne_zero v) hv.blocks, multiplicity hx hv, fun h6 => ?_, fun h5 => ?_,
    fun k hk hn => unpaired_bound hx hv hk hn, fun k k' hk hk' o => paired_bound hx hv hk hk' o⟩
  · refine Finset.card_le_one.2 fun u hu w hw => multiplicity_unique hx hv h6 ?_ ?_
    · simpa using hu
    · simpa using hw
  · exact ⟨(five_untouched hx hv h5).1, (five_untouched hx hv h5).2.2⟩

end QuadrantSwitches
