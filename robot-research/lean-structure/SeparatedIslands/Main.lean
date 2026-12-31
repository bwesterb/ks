import SeparatedIslands.Path
import SeparatedIslands.Rotation
import Islands.Main

/-!
# How far apart two islands are, and how large one is: the main theorems (math-model 038d, 038e)

Definitions: `Statement.lean`.  `RaySystem x T`: rays on different lines, `T` any finite list of bases without a colouring.  `IsIsland x T P S F`: `P` is
an island, `S` its selection, `F` the base it misses.  Two islands may miss the same base unless `F ≠ F'` is said.  No theorem has a hypothesis that is
not in the text.
-/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands MeasureTheory
open FrameRings (lineAngle SameLine IsAxes)
open Real (arccos arcsin sin cos tan arctan pi)

namespace SeparatedIslands
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S S' : Set V} {F F' : Finset V} {P Q : Set E}

/-! ### 038d, section 1 -/

/-- **The blockers are the neighbours among the changed rays**, and every changed ray has one. -/
theorem blockers (hU : RaySystem x T) (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {y : V} (hy : y ∈ S' \ S) :
    (∀ z, Blocks (orthGraph x) S y z ↔ z ∈ symmDiff S S' ∧ (orthGraph x).Adj y z) ∧ ∃ z, Blocks (orthGraph x) S y z := by
  have hS := (h.spec hU).1
  have hS' := (h'.spec hU).1
  refine ⟨fun z => ⟨fun ⟨k, a⟩ => ⟨.inl ⟨k, fun n => hS'.one.indep y hy.1 z n a⟩, a⟩, ?_⟩, ?_⟩
  · rintro ⟨k | k, a⟩
    · exact ⟨k.1, a⟩
    · exact (hS'.one.indep y hy.1 z k.1 a).elim
  · obtain ⟨z, hz, a⟩ := hS.blocked hU.sys (hS'.sub hy.1) hy.2
    exact ⟨z, hz, a⟩

/-- **Inequality (1).**  If `y`, selected on `Q`, has two blockers `z`, `w` in the selection of `P` at the angle `θ`, the two islands are at a distance at
least `d(θ)`; on the closures this holds for every two directions, and on the islands themselves strictly.  (For the other direction exchange
the islands; `z = w` is allowed.) -/
theorem distance (hU : RaySystem x T) (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {y z w : V} (hy : y ∈ S')
    (hz : Blocks (orthGraph x) S y z) (hw : Blocks (orthGraph x) S y w) :
    apart (lineAngle (x z) (x w)) ≤ islandDist P Q ∧ (∀ p ∈ border P, ∀ q ∈ border Q, apart (lineAngle (x z) (x w)) ≤ lineAngle p q) ∧
      ∀ p ∈ P, ∀ q ∈ Q, apart (lineAngle (x z) (x w)) < lineAngle p q := by
  refine ⟨(forced_dist hU h h').1 y hy z w hz hw, fun p hp q hq => ?_, fun p hp q hq => ?_⟩
  · rw [h.border hU] at hp; rw [h'.border hU] at hq
    exact (closed_distance hU hp hq hy hz hw).1
  · obtain ⟨-, e, -⟩ := h.spec hU
    obtain ⟨-, e', -⟩ := h'.spec hU
    have p0 := near_ne ((e ▸ hp : p ∈ openCaps x S) z hz.1)
    have q0 := near_ne ((e' ▸ hq : q ∈ openCaps x S') y hy)
    have hp1 : StarBases.un p ∈ P := by
      rw [e] at hp ⊢; intro v hv; exact smul_near (inv_ne_zero (norm_ne_zero_iff.2 p0)) (hp v hv)
    have hq1 : StarBases.un q ∈ Q := by
      rw [e'] at hq ⊢; intro v hv; exact smul_near (inv_ne_zero (norm_ne_zero_iff.2 q0)) (hq v hv)
    rw [lineAngle_congr2 (sameLine_un p0) (sameLine_un q0) p0 q0]
    obtain ⟨a, -⟩ := island_strict hU h hp1 (StarBases.norm_un p0)
    obtain ⟨b, b'⟩ := island_strict hU h' hq1 (StarBases.norm_un q0)
    exact (closed_distance hU a b hy hz hw).2 (b' y hy)

/-- **The two numbers of the text**: `d(60°)` is between 9.7356 and 9.7357 degrees; closed caps at an angle below 15 degrees have all blockers at
products above 1/3. -/
theorem numbers : (9.7356 * (pi / 180) < apart (pi / 3) ∧ apart (pi / 3) < 9.7357 * (pi / 180)) ∧ ratio (pi / 12) = 1 / 3 := by
  have t3 : tan (pi / 3 / 2) ^ 2 = 1 / 3 := by
    rw [tan_half_sq (by positivity) (by linarith [Real.pi_pos]), Real.cos_pi_div_three]; norm_num
  have r0 : 0 < √2 := by positivity
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have p1 := Real.pi_lt_d20
  have p2 := Real.pi_gt_d20
  have c1 : (0.7071067811:ℝ) < 1 / √2 := by
    rw [lt_div_iff₀ r0, ← lt_div_iff₀' (by norm_num), Real.sqrt_lt' (by norm_num)]; norm_num
  have c2 : 1 / √2 < (0.7071067812:ℝ) := by
    rw [div_lt_iff₀ r0, ← div_lt_iff₀' (by norm_num), Real.lt_sqrt (by norm_num)]; norm_num
  have e : Real.arcsin (1 / 3) = arctan (1 / 3 / (2 / 3) * (1 / √2)) := Islands.arcsin_eq (m := 2 / 3) (by norm_num) (by norm_num)
  have lo : (0.3398369:ℝ) ≤ Real.arcsin (1 / 3) := by
    rw [e]
    refine le_trans ?_ (Real.arctan_mono (show (0.35355339055:ℝ) ≤ _ by linarith))
    exact le_trans (by norm_num [Independent.atn, Finset.sum_range_succ]) (Independent.atn_le (n := 12) (by decide) (by norm_num))
  have hi : Real.arcsin (1 / 3) ≤ 0.3398370 := by
    rw [e]
    refine le_trans (Real.arctan_mono (show _ ≤ (0.3535533906:ℝ) by linarith)) ?_
    exact le_trans (Independent.le_atn (n := 11) (by decide) (by norm_num)) (by norm_num [Independent.atn, Finset.sum_range_succ])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold apart; rw [t3]; linarith
  · unfold apart; rw [t3]; linarith
  · rw [ratio, show 2 * (pi / 12) = pi / 6 by ring, Real.sin_pi_div_six]; norm_num

/-- **Inequality (2)**: `u` selected on `P` and `y` on `Q` are joined; any two blockers `z`, `z'` of `y` and `w`, `w'` of `u` (so also those at the largest
angles; `z = z'` gives the angle 0). -/
theorem two_ends (hU : RaySystem x T) (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {u y : V} (hu : u ∈ S) (hy : y ∈ S')
    (a : (orthGraph x).Adj u y) {z z' w w' : V} (hz : Blocks (orthGraph x) S y z) (hz' : Blocks (orthGraph x) S y z')
    (hw : Blocks (orthGraph x) S' u w) (hw' : Blocks (orthGraph x) S' u w') :
    ∀ p ∈ border P, ∀ q ∈ border Q,
      1 / √2 * √(drop (lineAngle (x z) (x z')) ^ 2 + drop (lineAngle (x w) (x w')) ^ 2) ≤ 2 * sin (lineAngle p q / 2) := fun p hp q hq => by
  rw [h.border hU] at hp; rw [h'.border hU] at hq
  exact closed_two hU hp hq hu hy a hz hz' hw hw'

/-- **The arc of all blockers.**  Seen from `p` in the closure of `P`, every blocker of `y` is at most `arccos (c/|p'|) ≤ 45°` from the projection `p'` of `p` to
the plane orthogonal to `y`; and two blockers `z`, `w` are the ends: oriented towards `p`, all others are nonnegative combinations of them, and no two are
at a larger angle. -/
theorem arc_of_blockers (hU : RaySystem x T) (h : IsIsland x T P S F) {y : V} (hy : ∃ z, Blocks (orthGraph x) S y z) {p : E} (hp : p ∈ border P) :
    (∀ z, Blocks (orthGraph x) S y z → 0 < ‖shadow x y p‖ ∧ lineAngle (shadow x y p) (x z) ≤ arccos (1 / √2 / ‖shadow x y p‖) ∧
      arccos (1 / √2 / ‖shadow x y p‖) ≤ pi / 4) ∧
    ∃ z w, Blocks (orthGraph x) S y z ∧ Blocks (orthGraph x) S y w ∧
      (∀ u v, Blocks (orthGraph x) S y u → Blocks (orthGraph x) S y v → lineAngle (x u) (x v) ≤ lineAngle (x z) (x w)) ∧
      ∃ s : V → ℝ, (∀ v, s v = 1 ∨ s v = -1) ∧ ∀ u, Blocks (orthGraph x) S y u → 0 < ⟪p, s u • ray x u⟫_ℝ ∧
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ s u • ray x u = α • (s z • ray x z) + β • (s w • ray x w) := by
  obtain ⟨-, -, -, -, -, -, fin⟩ := island_gap hU h
  obtain ⟨z₀, h0⟩ := hy
  rw [h.border hU] at hp
  exact ⟨fun z hz => have k := blocker_near_shadow hU hp hz; ⟨k.1, k.2.2⟩, blockers_arc hU (h.spec hU).1.one.indep fin h0 hp⟩

/-! ### 038d, section 2 -/

/-- **The path between two missed bases.**  Any graph without a four-cycle, any list of triangles without a colouring, any two single failures; they need
not come from islands. -/
theorem path_exists {G : SimpleGraph V} (hG : Sys G T) (hS : SingleFailure G T S F) (hS' : SingleFailure G T S' F') :
    F ≠ F' ↔ ∃ k a b B, FailurePath G T S S' F F' k a b B :=
  ⟨exists_failurePath hG hS hS', fun ⟨_, _, _, _, p⟩ => no_path_same p⟩

/-- **The internal turns.**  `δ` the distance of the islands, for EVERY such path: for `δ ≤ 45°` each of the `2 k - 2` internal turns is at most `α(δ)`, and
`90° - γ ≤ (k - 1) α(δ)` for the angle `γ` of the end rays; for `δ < d(45°)` each internal turn is below 45 degrees; for `δ = 0` the path has one contact. -/
theorem turns (hU : RaySystem x T) (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {k : ℕ} {a b : ℕ → V} {B : ℕ → Finset V}
    (p : FailurePath (orthGraph x) T S S' F F' k a b B) :
    (islandDist P Q ≤ pi / 4 → (∀ i, i + 1 < k → lineAngle (x (a i)) (x (a (i + 1))) ≤ maxTurn (islandDist P Q) ∧
        lineAngle (x (b i)) (x (b (i + 1))) ≤ maxTurn (islandDist P Q)) ∧
      pi / 2 - lineAngle (x (a 0)) (x (b (k - 1))) ≤ (k - 1 : ℕ) * maxTurn (islandDist P Q)) ∧
    (islandDist P Q < apart (pi / 4) → ∀ i, i + 1 < k → lineAngle (x (a i)) (x (a (i + 1))) < pi / 4 ∧ lineAngle (x (b i)) (x (b (i + 1))) < pi / 4) ∧
    (islandDist P Q = 0 → k = 1) := by
  have f := forced_dist hU h h'
  exact ⟨fun hd => ⟨fun i hi => turns_le hU p f hd hi, ends_le hU p f hd⟩, fun hd i hi => turns_lt hU p f hd hi, fun e => direct hU p (e ▸ f)⟩

/-- **Below d(45°) all internal turns are the unique shortest rotations.**  `f` the axes of the contact `a i, b i` (`f 2` the normal, which need not be a
ray), `g` those of the base `B (i + 1)`; and `f'` the axes of this base, `g'` those of the next contact.  Numbered with the common ray first. -/
theorem turns_shortest (hU : RaySystem x T) (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {k : ℕ} {a b : ℕ → V} {B : ℕ → Finset V}
    (p : FailurePath (orthGraph x) T S S' F F' k a b B) (hd : islandDist P Q < apart (pi / 4)) {i : ℕ} (hi : i + 1 < k) :
    (∀ f g : Fin 3 → E, IsAxes f → IsAxes g → f 0 = x (b i) → f 1 = x (a i) → g 0 = x (b i) → g 1 = x (a (i + 1)) →
      ∃ R₀, TakesFrame f g R₀ ∧ R₀ (f 0) = f 0 ∧ (∀ j, SameLine (R₀ (f j)) (g j)) ∧ ∀ R, TakesFrame f g R → R ≠ R₀ → rotAngle R₀ < rotAngle R) ∧
    ∀ f g : Fin 3 → E, IsAxes f → IsAxes g → f 0 = x (a (i + 1)) → f 1 = x (b i) → g 0 = x (a (i + 1)) → g 1 = x (b (i + 1)) →
      ∃ R₀, TakesFrame f g R₀ ∧ R₀ (f 0) = f 0 ∧ (∀ j, SameLine (R₀ (f j)) (g j)) ∧ ∀ R, TakesFrame f g R → R ≠ R₀ → rotAngle R₀ < rotAngle R := by
  obtain ⟨t1, t2⟩ := (turns hU h h' p).2.1 hd i hi
  refine ⟨fun f g hf hg f0 f1 g0 g1 => ?_, fun f g hf hg f0 f1 g0 g1 => ?_⟩
  · obtain ⟨R, r1, r2, r3, -, r4⟩ := unique_shortest hf hg (by rw [f0, g0]; exact FrameRings.SameLine.refl _) (by rw [f1, g1]; exact t1)
    exact ⟨R, r1, r2, r3, r4⟩
  · obtain ⟨R, r1, r2, r3, -, r4⟩ := unique_shortest hf hg (by rw [f0, g0]; exact FrameRings.SameLine.refl _) (by rw [f1, g1]; exact t2)
    exact ⟨R, r1, r2, r3, r4⟩

/-! ### 038d, section 3 -/

/-- **The graph test**: for `d ≤ 45°` every pair of islands at distance strictly below `d` survives the test on scalar products.  So cliques and connected
pairs of the first graph are such in the second, and a vertex cover of the second covers the first. -/
theorem graph_test (hU : RaySystem x T) {d : ℝ} (hd : d ≤ pi / 4) :
    closeGraph x T d ≤ testGraph x T d ∧ (∀ C, (closeGraph x T d).IsClique C → (testGraph x T d).IsClique C) ∧
    (∀ A B, (closeGraph x T d).Reachable A B → (testGraph x T d).Reachable A B) ∧
    (closeGraph x T d).edgeSet ⊆ (testGraph x T d).edgeSet ∧
    ∀ C : Set (Set V), (∀ A B, (testGraph x T d).Adj A B → A ∈ C ∨ B ∈ C) → ∀ A B, (closeGraph x T d).Adj A B → A ∈ C ∨ B ∈ C := by
  have l := close_le_test hU hd
  exact ⟨l, fun C hC => hC.mono l, fun A B r => r.mono l, SimpleGraph.edgeSet_mono l, fun C hC A B k => hC A B (l k)⟩

/-- **Below 15 degrees** any two blockers have an absolute product above 1/3. -/
theorem below_fifteen (hU : RaySystem x T) (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') (hd : islandDist P Q < pi / 12) {y z w : V}
    (hy : y ∈ S') (hz : Blocks (orthGraph x) S y z) (hw : Blocks (orthGraph x) S y w) : 1 / 3 < |⟪ray x z, ray x w⟫_ℝ| := by
  rw [← numbers.2]; exact near_ratio hU h h' (by linarith [Real.pi_pos]) hd hy hz hw

/-! ### 038e -/

section Arc
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **An arc in the open gap of an orthonormal basis of a 3-space has length at most 45 degrees.**  `I` is an interval of any kind, the arc is `circ p w u` for
`u ∈ I`.  Two points of the arc are strictly less than 45 degrees apart; in particular `I` is bounded. -/
theorem arc_length (e : OrthonormalBasis (Fin 3) ℝ H) {p w : H} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (o : ⟪p, w⟫_ℝ = 0) {I : Set ℝ} (hI : I.OrdConnected)
    (h : ∀ u ∈ I, circ p w u ∈ openGap e) : (∀ u ∈ I, ∀ v ∈ I, |u - v| < pi / 4) ∧ volume I ≤ ENNReal.ofReal (pi / 4) :=
  interval_general I hI _ h fun _ _ k => arc_general e eighth_leaves hp hw o k

/-- **Dimension four** (not in the text): such an arc is less than half a circle. -/
theorem arc_length_four (e : OrthonormalBasis (Fin 4) ℝ H) {p w : H} (hp : ‖p‖ = 1) (hw : ‖w‖ = 1) (o : ⟪p, w⟫_ℝ = 0) {I : Set ℝ}
    (hI : I.OrdConnected) (h : ∀ u ∈ I, circ p w u ∈ openGap e) : (∀ u ∈ I, ∀ v ∈ I, |u - v| < pi) ∧ volume I ≤ ENNReal.ofReal pi :=
  interval_general I hI _ h fun _ _ k => arc_general e (fun p w a b _ => half_leaves p w a b) hp hw o k

end Arc

/-- **Every island has diameter at most 45 degrees**, two directions of the island itself are strictly closer. -/
theorem diameter (hU : RaySystem x T) (h : P ∈ Islands.islands x T) :
    (∀ p ∈ P, ∀ q ∈ P, lineAngle p q < pi / 4) ∧ ∀ p ∈ border P, ∀ q ∈ border P, lineAngle p q ≤ pi / 4 := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨F, hF⟩ := Finset.card_eq_one.1 hp
  exact island_diameter hU (S := sel x T p) (F := F) ⟨p, hp, rfl, rfl, hF⟩

/-- **A projective line meets an island in at most a quarter of its length.**  The line of the plane of the orthogonal unit vectors `a`, `b`; its points
are the lines of `circ a b u`, `u` in a half-open interval of length `π`. -/
theorem quarter (hU : RaySystem x T) (h : P ∈ Islands.islands x T) {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (o : ⟪a, b⟫_ℝ = 0) (t : ℝ) :
    volume ({u | circ a b u ∈ P} ∩ Set.Ioc t (t + pi)) ≤ ENNReal.ofReal (pi / 4) ∧
      (volume ({u | circ a b u ∈ P} ∩ Set.Ioc t (t + pi))).toReal / (volume (Set.Ioc t (t + pi))).toReal ≤ 1 / 4 := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨F, hF⟩ := Finset.card_eq_one.1 hp
  have hI : IsIsland x T (Islands.island x T p) (sel x T p) F := ⟨p, hp, rfl, rfl, hF⟩
  obtain ⟨f, hf, -, -, h1, h2, fin⟩ := island_gap hU hI
  rw [h2] at h1 ⊢
  have k := caps_quarter hf fin h1 ha hb o t
  refine ⟨k, ?_⟩
  have pi0 := Real.pi_pos
  rw [Real.volume_Ioc, show t + pi - t = pi by ring, ENNReal.toReal_ofReal pi0.le, div_le_iff₀ pi0]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top k
  rw [ENNReal.toReal_ofReal (by positivity)] at this
  linarith

/-- **Regions with several failures.**  `S` ANY set of rays that contains a blocker of each axis of some base (for a selection that misses at least one base
and is maximal this holds): its open caps meet in a set of diameter below 45 degrees, and if `S` is finite they meet every projective line in at most a quarter. -/
theorem several_failures {f : Fin 3 → E} (hf : IsAxes f) (hb : ∀ i, ∃ v ∈ S, ⟪x v, f i⟫_ℝ = 0) :
    (∀ p ∈ openCaps x S, ∀ q ∈ openCaps x S, lineAngle p q < pi / 4) ∧
    (S.Finite → ∀ a b : E, ‖a‖ = 1 → ‖b‖ = 1 → ⟪a, b⟫_ℝ = 0 → ∀ t,
      volume ({u | circ a b u ∈ openCaps x S} ∩ Set.Ioc t (t + pi)) ≤ ENNReal.ofReal (pi / 4)) :=
  ⟨fun _ hp _ hq => caps_diameter hf (blocked_gap hf hb) hp hq, fun fin _ _ ha hb' o t => caps_quarter hf fin (blocked_gap hf hb) ha hb' o t⟩

/-- **One lens** (the input of 039c, section 3, now up to `2 r = 45°`): two directions of one lift of `P` cannot be within `2 r` of opposite lifts of `Q`. -/
theorem one_lens (hU : RaySystem x T) (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {p p' q q' : E} (hp : p ∈ P) (hp' : p' ∈ P) (hq : q ∈ Q)
    (hq' : q' ∈ Q) (side : 0 < ⟪p, p'⟫_ℝ) {r : ℝ} (hr : 2 * r ≤ pi / 4) (h1 : InnerProductGeometry.angle p q ≤ 2 * r)
    (h2 : InnerProductGeometry.angle p' q' ≤ 2 * r) : 0 < ⟪q, q'⟫_ℝ := one_lift hU h h' hp hp' hq hq' side hr h1 h2

end SeparatedIslands
