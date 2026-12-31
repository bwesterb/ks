import SixResidual.Multiplicities
import TwelveInterior.Main
import NineRequired.Main

/-!
# The profiles of a listed frame (math-model 056, end of section 1 and end of section 3)
-/

open scoped InnerProductSpace
open TriangleRules TwelveInterior Cutting

namespace SixResidual

/-! ### Interior triples among the remaining bases -/

section Kinds
variable {V : Type*} {x : V → E} {T : Finset (Finset V)} {e : Fin 3 → E}

open Classical in
/-- The remaining bases with three interior rays. -/
noncomputable def interiorTriples (x : V → E) (T : Finset (Finset V)) (e : Fin 3 → E) : Finset (Finset V) :=
  {t ∈ residual x T e | ∀ v ∈ t, ∀ i, ⟪e i, x v⟫_ℝ ≠ 0}

lemma mem_triples {t : Finset V} : t ∈ interiorTriples x T e ↔ t ∈ residual x T e ∧ ∀ v ∈ t, ∀ i, ⟪e i, x v⟫_ℝ ≠ 0 := by
  classical
  simp [interiorTriples]

lemma triple_interior {m : Fin 4} {t : Fin 3 → Vec} (h : IsTriple m t) (j i : Fin 3) : t j i ≠ 0 := by
  obtain ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩ : ∃ p q r : Fin 4, p ≠ m ∧ q ≠ m ∧ r ≠ m ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    clear h; revert m; decide
  obtain ⟨a, ha⟩ := h.2 p hp
  obtain ⟨b, hb⟩ := h.2 q hq
  obtain ⟨c, hc⟩ := h.2 r hr
  have ab : a ≠ b := by rintro rfl; exact pq (ha.unique hb)
  have ac : a ≠ c := by rintro rfl; exact pr (ha.unique hc)
  have bc : b ≠ c := by rintro rfl; exact qr (hb.unique hc)
  have : j = a ∨ j = b ∨ j = c := by omega
  rcases this with rfl | rfl | rfl
  exacts [ha.ne i, hb.ne i, hc.ne i]

/-- **The list of section 3**, for any system without a colouring (no computer search): `g` interior triples among
the `t` remaining bases: `t ≥ g + 6` if `g ≤ 1`, `t ≥ 7` if `g = 2`, `t ≥ 6` if `g = 3`. -/
theorem interior_triples (hT : Realizes x T) (hK : VectorUncolourable x T) (he : Orthonormal ℝ e) :
    let g := (interiorTriples x T e).card
    let t := (residual x T e).card
    (g ≤ 1 → g + 6 ≤ t) ∧ (g = 2 → 7 ≤ t) ∧ (g = 3 → 6 ≤ t) := by
  classical
  have h3 : ∀ t : residual x T e, t.1.card = 3 := fun t => (hT _ (mem_residual.1 t.2).1).1
  choose p hp hm hall using fun t : residual x T e => exists_enum (h3 t)
  have hn := residual_not hT hK he (R := residual x T e) (fun t ht => ⟨t, ht, fun v hv => ⟨v, hv, 1, (one_smul _ _).symm⟩⟩) p hm
  choose w hw using fun k => residual_kind hT he k.2 (hp k) (hm k)
  have key := many hw hn
  have hg : (Finset.univ.filter fun k => (w k).isLeft = true).card = (interiorTriples x T e).card := by
    rw [interiorTriples, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
    congr 1
    ext t
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨k, hk, rfl⟩
      refine ⟨k.2, fun v hv i => ?_⟩
      obtain ⟨j, rfl⟩ := hall k v hv
      have := hw k
      rcases hwk : w k with m | y
      · rw [hwk] at this; exact triple_interior this j i
      · rw [hwk] at hk; simp at hk
    · rintro ⟨ht, h⟩
      refine ⟨⟨t, ht⟩, ?_, rfl⟩
      have := hw ⟨t, ht⟩
      rcases hwk : w ⟨t, ht⟩ with m | ⟨i, b⟩
      · rfl
      · rw [hwk] at this
        obtain ⟨-, ⟨j, hj, -⟩, -⟩ := this
        exact absurd hj (h _ (hm ⟨t, ht⟩ j) i)
  simp only [hg, Fintype.card_coe] at key
  exact key

/-- A base with a ray that is not interior has at most two interior rays. -/
lemma two_interior (hT : Realizes x T) {t : Finset V} (ht : t ∈ T) (h : ¬∀ v ∈ t, ∀ i, ⟪e i, x v⟫_ℝ ≠ 0) :
    ∀ [DecidablePred fun v => ∀ i, ⟪e i, x v⟫_ℝ ≠ 0], (t.filter fun v => ∀ i, ⟪e i, x v⟫_ℝ ≠ 0).card ≤ 2 := by
  intro _
  push Not at h
  obtain ⟨v, hv, i, hi⟩ := h
  have := Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, hv, fun h' => h' i hi⟩ :
    (t.filter fun v => ∀ i, ⟪e i, x v⟫_ℝ ≠ 0) ⊂ t)
  rw [(hT t ht).1] at this
  omega

end Kinds

/-! ### A listed frame with six remaining bases -/

section Frame
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- The remaining bases for a base `b` of the system: the listed bases that contain no `b i`. -/
noncomputable def left (T : Finset (Finset V)) (b : Fin 3 → V) : Finset (Finset V) := by
  classical exact {t ∈ T | ∀ i, b i ∉ t}

/-- `kᵢ`: the number of listed bases through `b i` other than the frame. -/
noncomputable def other (T : Finset (Finset V)) (b : Fin 3 → V) (i : Fin 3) : ℕ := times T (b i) - 1

/-- `b 0, b 1, b 2` are the rays of a listed base. -/
def IsListed (T : Finset (Finset V)) (b : Fin 3 → V) : Prop := Function.Injective b ∧ ∃ t ∈ T, ∀ i, b i ∈ t

lemma listed_orth (hT : Realizes x T) {b : Fin 3 → V} (hb : IsListed T b) (i j : Fin 3) (h : i ≠ j) :
    ⟪x (b i), x (b j)⟫_ℝ = 0 := by
  obtain ⟨hi, t, ht, h'⟩ := hb
  exact (hT t ht).2.2 _ (h' i) _ (h' j) (hi.ne h)

lemma left_eq (hx : IsRays x) (b : Fin 3 → V) : left T b = residual x T (unit fun i => x (b i)) := by
  classical
  ext t
  simp only [left, mem_residual, Finset.mem_filter, and_congr_right_iff, unit_onLine fun i => hx.ne_zero (b i)]
  intro _
  constructor
  · intro h v hv i hl
    exact h i (by rwa [onLine_unique hx (p := x (b i)) ⟨1, (one_smul _ _).symm⟩ hl])
  · intro h i hi
    exact h _ hi i ⟨1, (one_smul _ _).symm⟩

lemma times_pos {b : Fin 3 → V} (hb : IsListed T b) (i : Fin 3) : 1 ≤ times T (b i) := by
  classical
  obtain ⟨-, t, ht, h⟩ := hb
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h i⟩⟩

/-- **`T = t + 1 + k₁ + k₂ + k₃`** for a listed frame. -/
theorem listed_card (hT : Realizes x T) (hx : IsRays x) {b : Fin 3 → V} (hb : IsListed T b) :
    T.card = (left T b).card + 1 + other T b 0 + other T b 1 + other T b 2 := by
  classical
  have h0 : ∀ i, x (b i) ≠ 0 := fun i => hx.ne_zero _
  have h1 := residual_card hT hx (unit_orthonormal h0 (listed_orth hT hb))
  have h2 : Listed x T (unit fun i => x (b i)) := by
    obtain ⟨-, t, ht, h⟩ := hb
    exact ⟨t, ht, fun i => ⟨b i, h i, (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩⟩⟩
  simp only [ite_eq_left h2, ← left_eq hx, unit_mult h0, mult_eq hx, Fin.sum_univ_three] at h1
  have := times_pos hb 0; have := times_pos hb 1; have := times_pos hb 2
  simp only [other]
  omega

lemma isBase_of (hT : Realizes x T) : ∀ t ∈ T, Exchange.IsBase x t := fun t ht => by
  obtain ⟨h3, -, ho⟩ := hT t ht
  exact ⟨fun v hv w hw h => ⟨h, ho v hv w hw h⟩, h3⟩

/-- **The ray bound** `r(v) ≤ T - 9` (math-model 027c, library `NineRequired`). -/
theorem ray_bound (hT : Realizes x T) (hx : IsRays x) (hK : VectorUncolourable x T) (v : V) :
    times T v + 9 ≤ T.card := by
  have := NineRequired.members_le hx (isBase_of hT) (fun c hc => hK c hc) v
  unfold times; convert this

/-- With `t` remaining bases: `t + kⱼ + kₗ ≥ 9` for every two of the three rays. -/
theorem pair_other (hT : Realizes x T) (hx : IsRays x) (hK : VectorUncolourable x T) {b : Fin 3 → V}
    (hb : IsListed T b) : 9 ≤ (left T b).card + other T b 0 + other T b 1 ∧
      9 ≤ (left T b).card + other T b 0 + other T b 2 ∧ 9 ≤ (left T b).card + other T b 1 + other T b 2 := by
  have h := listed_card hT hx hb
  have h0 := ray_bound hT hx hK (b 0)
  have h1 := ray_bound hT hx hK (b 1)
  have h2 := ray_bound hT hx hK (b 2)
  have := times_pos hb 0; have := times_pos hb 1; have := times_pos hb 2
  simp only [other] at *
  omega

/-- **If `t = 6`**: `kⱼ + kₗ ≥ 3` for every pair and `k₁ + k₂ + k₃ ≥ 5`. -/
theorem six_left_other (hT : Realizes x T) (hx : IsRays x) (hK : VectorUncolourable x T) {b : Fin 3 → V}
    (hb : IsListed T b) (h6 : (left T b).card = 6) : 3 ≤ other T b 0 + other T b 1 ∧ 3 ≤ other T b 0 + other T b 2 ∧
      3 ≤ other T b 1 + other T b 2 ∧ 5 ≤ other T b 0 + other T b 1 + other T b 2 := by
  have := pair_other hT hx hK hb
  omega

end Frame

/-! ### At most thirty rays -/

section Small
variable {V : Type} [Fintype V] {x : V → E}

open Classical in
/-- All bases of the system. -/
noncomputable def allBases (x : V → E) : Finset (Finset V) := (orthGraph x).cliqueFinset 3

lemma mem_allBases {t : Finset V} : t ∈ allBases x ↔ (orthGraph x).IsNClique 3 t := by
  classical
  unfold allBases; exact SimpleGraph.mem_cliqueFinset_iff

omit [Fintype V] in
lemma ks_rays (h : IsKS x) : IsRays x := ⟨h.ne_zero, h.not_parallel⟩

lemma ks_system (h : IsKS x) : Realizes x (allBases x) ∧ VectorUncolourable x (allBases x) := system h

open Classical in
lemma allBases_listed {b : Fin 3 → V} (hb : FrameForest.IsFrame (orthGraph x) b) : IsListed (allBases x) b := by
  refine ⟨fun i j h => ?_, Finset.univ.image b, ?_, fun i => by simp⟩
  · by_contra hij; exact (hb i j hij).1 h
  · rw [allBases, SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨fun v hv w hw h => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hv)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hw)
      exact hb i j (fun e => h (by rw [e]))
    · rw [Finset.card_image_of_injective _ (fun i j h => by by_contra hij; exact (hb i j hij).1 h)]; simp

open Classical in
/-- Each base through a ray gives two neighbours: `deg(bᵢ) ≥ 2 kᵢ + 2`. -/
lemma degree_ge (h : IsKS x) {b : Fin 3 → V} (hb : FrameForest.IsFrame (orthGraph x) b) (i : Fin 3) :
    2 * other (allBases x) b i + 2 ≤ (orthGraph x).degree (b i) := by
  have h1 := FrameForest.degree_eq (FrameForest.noSquare (x := x) ⟨h.ne_zero, h.not_parallel⟩) (b i)
  have h2 : FrameForest.k (orthGraph x) (b i) = times (allBases x) (b i) := by
    unfold FrameForest.k times FrameForest.bases allBases; rfl
  have h3 : 1 ≤ times (allBases x) (b i) := by
    obtain ⟨-, t, ht, h⟩ := allBases_listed hb
    exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h i⟩⟩
  rw [h2] at h1
  simp only [other]
  omega

open Classical in
/-- The interior rays of a system in a frame. -/
noncomputable def interiors (x : V → E) (e : Fin 3 → E) : Finset V := {v | ∀ i, ⟪e i, x v⟫_ℝ ≠ 0}

/-- **The consequence of math-model 047c** that the text uses: a system of at most thirty rays has at least fourteen
interior rays in every orthonormal frame.  Not proved here: it is used as a hypothesis. -/
def FourteenInterior : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), IsKS x → Fintype.card V ≤ 30 → ∀ e : Fin 3 → E, Orthonormal ℝ e →
    14 ≤ (interiors x e).card

/-- Interior rays and the numbers `kᵢ`: `2 (k₁ + k₂ + k₃) + r + 3 ≤ n`. -/
theorem other_le (h : IsKS x) {b : Fin 3 → V} (hb : FrameForest.IsFrame (orthGraph x) b) :
    2 * (other (allBases x) b 0 + other (allBases x) b 1 + other (allBases x) b 2) + 3 +
      (interiors x (FrameForest.axes x b)).card ≤ Fintype.card V := by
  classical
  have hx : BowTies.IsRays x := ⟨h.ne_zero, h.not_parallel⟩
  have h2 := FrameForest.card_inner hb (FrameForest.noSquare hx)
  have h3 : interiors x (FrameForest.axes x b) = FrameForest.inner (orthGraph x) b := by
    ext v
    simp only [interiors, FrameForest.inner, Finset.mem_filter, Finset.mem_univ, true_and, FrameForest.inner_iff hb]
    refine forall_congr' fun i => ?_
    rw [FrameForest.axes, real_inner_smul_left]
    simp [hx.ne_zero]
  have d0 := degree_ge h hb 0
  have d1 := degree_ge h hb 1
  have d2 := degree_ge h hb 2
  rw [h3]
  simp only [Fin.sum_univ_three] at h2
  omega

/-- **The table of section 1**, for `n ≤ 30` and six remaining bases, with the input of 047c. -/
theorem table (H14 : FourteenInterior) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {b : Fin 3 → V}
    (hb : FrameForest.IsFrame (orthGraph x) b) (h6 : (left (allBases x) b).card = 6)
    (s1 : other (allBases x) b 0 ≤ other (allBases x) b 1) (s2 : other (allBases x) b 1 ≤ other (allBases x) b 2) :
    let k := (other (allBases x) b 0, other (allBases x) b 1, other (allBases x) b 2)
    ((allBases x).card = 12 ∧ k = (1, 2, 2) ∧ 27 ≤ Fintype.card V) ∨
      ((allBases x).card = 13 ∧ (k = (0, 3, 3) ∨ k = (1, 2, 3) ∨ k = (2, 2, 2)) ∧ 29 ≤ Fintype.card V) := by
  have hx := ks_rays h
  obtain ⟨hT, hK⟩ := ks_system h
  have h1 := six_left_other hT hx hK (allBases_listed hb) h6
  have h2 := listed_card hT hx (allBases_listed hb)
  have h3 := other_le h hb
  have h4 := H14 x h h30 _ (FrameForest.axes_orthonormal ⟨h.ne_zero, h.not_parallel⟩ hb)
  dsimp only
  simp only [Prod.mk.injEq]
  omega

/-- The same without the input of 047c (at least twelve interior rays are proved in `TwelveInterior`): four more
profiles, all with 14 bases. -/
theorem table_proved (h : IsKS x) (h30 : Fintype.card V ≤ 30) {b : Fin 3 → V}
    (hb : FrameForest.IsFrame (orthGraph x) b) (h6 : (left (allBases x) b).card = 6)
    (s1 : other (allBases x) b 0 ≤ other (allBases x) b 1) (s2 : other (allBases x) b 1 ≤ other (allBases x) b 2) :
    let k := (other (allBases x) b 0, other (allBases x) b 1, other (allBases x) b 2)
    ((allBases x).card = 12 ∧ k = (1, 2, 2) ∧ 25 ≤ Fintype.card V) ∨
      ((allBases x).card = 13 ∧ (k = (0, 3, 3) ∨ k = (1, 2, 3) ∨ k = (2, 2, 2)) ∧ 27 ≤ Fintype.card V) ∨
      ((allBases x).card = 14 ∧ (k = (0, 3, 4) ∨ k = (1, 2, 4) ∨ k = (1, 3, 3) ∨ k = (2, 2, 3)) ∧
        29 ≤ Fintype.card V) := by
  have hx := ks_rays h
  obtain ⟨hT, hK⟩ := ks_system h
  have h1 := six_left_other hT hx hK (allBases_listed hb) h6
  have h2 := listed_card hT hx (allBases_listed hb)
  have h3 := other_le h hb
  have h4 : 12 ≤ (interiors x (FrameForest.axes x b)).card :=
    main_twelve h (FrameForest.axes_orthonormal ⟨h.ne_zero, h.not_parallel⟩ hb)
  dsimp only
  simp only [Prod.mk.injEq]
  omega

/-! ### Interior rays in no base -/

/-- The rays that are not interior or lie in a base. -/
def Kept (x : V → E) (e : Fin 3 → E) (v : V) : Prop := (∃ i, ⟪e i, x v⟫_ℝ = 0) ∨ ∃ t ∈ allBases x, v ∈ t

lemma triple_mem {u v w : V} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (h1 : ⟪x u, x v⟫_ℝ = 0) (h2 : ⟪x u, x w⟫_ℝ = 0)
    (h3 : ⟪x v, x w⟫_ℝ = 0) : ∃ t ∈ allBases x, u ∈ t ∧ v ∈ t ∧ w ∈ t := by
  classical
  refine ⟨{u, v, w}, ?_, by simp, by simp, by simp⟩
  rw [allBases, SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
  exact ⟨⟨uv, h1⟩, ⟨uw, h2⟩, ⟨vw, h3⟩⟩

/-- Interior rays in no base can be dropped. -/
lemma kept_ks (h : IsKS x) (e : Fin 3 → E) : IsKS fun v : {v // Kept x e v} => x v.1 := by
  refine ⟨fun v => h.ne_zero _, fun v w hvw => h.not_parallel _ _ fun e => hvw (Subtype.ext e), fun c hc => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, h1, h2, h3, cu, cv, cw⟩ := h.uncolourable (Subtype.val '' c) (by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw; exact hc v hv w hw fun e => hvw (by rw [e]))
  obtain ⟨t, ht, ut, vt, wt⟩ := triple_mem uv uw vw h1 h2 h3
  have k : ∀ v ∈ t, Kept x e v := fun v hv => Or.inr ⟨t, ht, hv⟩
  exact ⟨⟨u, k u ut⟩, ⟨v, k v vt⟩, ⟨w, k w wt⟩, fun e => uv (congrArg Subtype.val e), fun e => uw (congrArg Subtype.val e),
    fun e => vw (congrArg Subtype.val e), h1, h2, h3, fun h => cu ⟨_, h, rfl⟩, fun h => cv ⟨_, h, rfl⟩, fun h => cw ⟨_, h, rfl⟩⟩

/-- If no remaining base is an interior triple, then the kept system has at most `2 t` interior rays. -/
lemma kept_interiors (h : IsKS x) {e : Fin 3 → E} (he : Orthonormal ℝ e) (h0 : interiorTriples x (allBases x) e = ∅)
    [Fintype {v // Kept x e v}] :
    (interiors (fun v : {v // Kept x e v} => x v.1) e).card ≤ 2 * (residual x (allBases x) e).card := by
  classical
  obtain ⟨hT, -⟩ := ks_system h
  have h1 : (interiors (fun v : {v // Kept x e v} => x v.1) e).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      (residual x (allBases x) e).biUnion fun t => t.filter fun v => ∀ i, ⟪e i, x v⟫_ℝ ≠ 0 := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
    have hw : ∀ i, ⟪e i, x w.1⟫_ℝ ≠ 0 := (Finset.mem_filter.1 hw).2
    rcases w.2 with ⟨i, hi⟩ | ⟨t, ht, hwt⟩
    · exact absurd hi (hw i)
    · refine Finset.mem_biUnion.2 ⟨t, mem_residual.2 ⟨ht, fun u hu i hl => ?_⟩, Finset.mem_filter.2 ⟨hwt, hw⟩⟩
      obtain ⟨-, n0, ho⟩ := hT t ht
      by_cases e1 : u = w.1
      · subst e1
        have a := ax_of_onLine he (n0 _ hu) hl
        obtain ⟨j, hj⟩ := exists_ne i
        exact hw j (a.2 j hj)
      · obtain ⟨r, hr⟩ := hl
        have := ho u hu _ hwt e1
        rw [hr, real_inner_smul_left] at this
        rcases mul_eq_zero.1 this with r0 | h
        · exact n0 u hu (by rw [hr, r0, zero_smul])
        · exact hw i h
  have h2 := Finset.card_le_card h1
  rw [Finset.card_map] at h2
  refine h2.trans (Finset.card_biUnion_le.trans ?_)
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun t ht => two_interior hT (mem_residual.1 ht).1 fun hall => ?_
  have : t ∈ interiorTriples x (allBases x) e := mem_triples.2 ⟨ht, hall⟩
  rw [h0] at this; simp at this

/-- **End of section 3**: at most thirty rays and six remaining bases: at least three of them are interior triples
(with the input of 047c). -/
theorem three_triples (H14 : FourteenInterior) (h : IsKS x) (h30 : Fintype.card V ≤ 30) {e : Fin 3 → E}
    (he : Orthonormal ℝ e) (h6 : (residual x (allBases x) e).card = 6) : 3 ≤ (interiorTriples x (allBases x) e).card := by
  classical
  obtain ⟨hT, hK⟩ := ks_system h
  have h1 := interior_triples hT hK he
  dsimp only at h1
  rw [h6] at h1
  by_contra hn
  have h0 : interiorTriples x (allBases x) e = ∅ := by rw [← Finset.card_eq_zero]; omega
  have h2 := kept_interiors h he h0
  have h3 := H14 _ (kept_ks h e) ((Fintype.card_subtype_le _).trans h30) e he
  omega

end Small

end SixResidual
