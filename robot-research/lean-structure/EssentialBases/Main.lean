import EssentialBases.Six
import EssentialBases.Search
import SixResidual.Patterns
import QuadrantSwitches.Count
import FiveUntouched.Main

/-!
# An essential base with six disjoint bases: main theorems (math-model 056d)

`x`: rays (`IsRays`); `T`: a finite list of bases without a colouring; all right angles are kept.  No theorem here has a
computer search as a hypothesis: `EqualitySearch` is proved in `Search.lean`.
-/

open scoped InnerProductSpace
open SixResidual Cutting
open TriangleRules hiding sg sg_sq sg_ne
open TwelveInterior hiding pos

namespace EssentialBases

/-! ### Sections 1 to 4 -/

section Any
variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- **The classification, for a frame that need not be present**: exactly six listed bases avoid the axes `e 0, e 1, e 2`, and
each coordinate plane contains a ray of one of the six.  Then `x` contains Peres 33 with thirteen listed bases, or the cubic
system of 39 rays with sixteen listed bases, with `e` as coordinate frame. -/
theorem classification (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E}
    (he : Orthonormal ℝ e) (h6 : (residual x T e).card = 6) (hc : ∀ i, Contact x T e i) :
    (∃ f, Copy peresVec Peres.T13 x T e f) ∨ ∃ f, Copy cubicVec cubicBases x T e f :=
  classification_of_search equalitySearch hx hT hK he h6 hc

lemma uncol_erase {b : Finset V} : ¬Essential x T b ↔ VectorUncolourable x (T.erase b) := by
  constructor
  · intro h c hc
    by_contra h'
    push Not at h'
    exact h ⟨c, hc, fun t ht htb => h' t (Finset.mem_erase.2 ⟨htb, ht⟩)⟩
  · rintro h ⟨c, hc, hit⟩
    obtain ⟨t, ht, h⟩ := h c hc
    obtain ⟨v, hv, hvc⟩ := hit t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)
    exact h v hv hvc

/-- A vector other than 0 is not orthogonal to itself. -/
lemma dot_self_ne {u : Vec} (h : u ≠ 0) : TwelveInterior.dot u u ≠ 0 := by
  intro e
  have e : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 0 := e
  have a := mul_self_nonneg (u 0); have b := mul_self_nonneg (u 1); have c := mul_self_nonneg (u 2)
  refine h (_root_.funext fun l => ?_)
  fin_cases l <;> exact mul_self_eq_zero.1 (by simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; linarith)

omit [DecidableEq V] in
lemma mem_away {b t : Finset V} : t ∈ away T b ↔ t ∈ T ∧ Disjoint b t := by
  classical
  simp [away]

omit [DecidableEq V] in
/-- A listed base as a frame. -/
lemma as_frame (hx : IsRays x) (hT : Realizes x T) {b : Finset V} (hb : b ∈ T) : ∃ p : Fin 3 → V, Function.Injective p ∧
    (∀ i, p i ∈ b) ∧ (∀ v ∈ b, ∃ i, v = p i) ∧ Orthonormal ℝ (unit fun i => x (p i)) ∧
      (∀ i, OnLine x (unit (fun i => x (p i)) i) (p i)) ∧ away T b = residual x T (unit fun i => x (p i)) := by
  classical
  obtain ⟨h3, h0, ho⟩ := hT b hb
  obtain ⟨p, hp, hm, hall⟩ := exists_enum h3
  have n0 : ∀ i, x (p i) ≠ 0 := fun i => hx.ne_zero _
  refine ⟨p, hp, hm, hall, unit_orthonormal n0 fun i j hij => ho _ (hm i) _ (hm j) (hp.ne hij),
    fun i => (unit_onLine n0).2 ⟨1, (one_smul _ _).symm⟩, ?_⟩
  ext t
  rw [mem_away, mem_residual]
  refine and_congr_right fun _ => ?_
  rw [Finset.disjoint_left]
  constructor
  · intro h v hv i hi
    obtain rfl : p i = v := onLine_unique hx (p := x (p i)) ⟨1, (one_smul _ _).symm⟩ ((unit_onLine n0).1 hi)
    exact h (hm i) hv
  · intro h v hv hvt
    obtain ⟨i, rfl⟩ := hall v hv
    exact h _ hvt i ((unit_onLine n0).2 ⟨1, (one_smul _ _).symm⟩)

omit [DecidableEq V] in
/-- Six or more listed bases are disjoint from a listed base (math-model 056). -/
theorem six_away (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b : Finset V} (hb : b ∈ T) :
    6 ≤ (away T b).card := by
  obtain ⟨p, -, -, -, he, -, h⟩ := as_frame hx hT hb
  rw [h]; exact at_least_six hT hK he

/-- **The theorem of 056d.**  `b`: a listed base whose requirement is essential, with exactly six disjoint listed bases.  Then
`x` contains one of the two systems, with the rays `p 0, p 1, p 2` of `b` as coordinate axes. -/
theorem essential_six (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b : Finset V} (hb : b ∈ T)
    (he : Essential x T b) (h6 : (away T b).card = 6) : ∃ p : Fin 3 → V, Function.Injective p ∧ (∀ i, p i ∈ b) ∧
      ((∃ f, Copy peresVec Peres.T13 x T (unit fun i => x (p i)) f) ∨
        ∃ f, Copy cubicVec cubicBases x T (unit fun i => x (p i)) f) := by
  obtain ⟨p, hp, hm, -, ho, hl, h⟩ := as_frame hx hT hb
  exact ⟨p, hp, hm, classification hx hT hK ho (h ▸ h6) (contact_of_essential hx hT hK ho he hm hl)⟩

/-- **The contact condition is the same as "listed and essential"**, if exactly six bases remain. -/
theorem contact_iff (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {e : Fin 3 → E}
    (he : Orthonormal ℝ e) (h6 : (residual x T e).card = 6) :
    (∀ i, Contact x T e i) ↔ ∃ t ∈ T, (∀ i, ∃ v ∈ t, OnLine x (e i) v) ∧ Essential x T t := by
  constructor
  · intro hc
    rcases classification hx hT hK he h6 hc with ⟨f, h⟩ | ⟨f, h⟩
    exacts [h.frame peres_needed he, h.frame cubic_needed he]
  · rintro ⟨t, -, h, ht⟩
    choose p hp hpe using h
    exact contact_of_essential hx hT hK he ht hp hpe

lemma Copy.card {W : Type*} [DecidableEq W] {m : W → Vec} {B : Finset (Finset W)} {e : Fin 3 → E} {f : W → V}
    (h : Copy m B x T e f) : B.card ≤ T.card := by
  classical
  have h1 : B.image (fun b => b.image f) ⊆ T := fun t ht => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht; exact h.listed b hb
  have h2 := Finset.card_le_card h1
  rwa [Finset.card_image_of_injective _ (Finset.image_injective h.injective)] at h2

lemma cubicBases_card : cubicBases.card = 16 := by decide +kernel

/-- At least 13 bases and 33 rays; in the second case at least 16 and 39. -/
theorem essential_six_size [Fintype V] (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b : Finset V}
    (hb : b ∈ T) (he : Essential x T b) (h6 : (away T b).card = 6) : 13 ≤ T.card ∧ 33 ≤ Fintype.card V := by
  obtain ⟨p, -, -, ⟨f, h⟩ | ⟨f, h⟩⟩ := essential_six hx hT hK hb he h6
  · have h1 := h.card
    have h2 := Fintype.card_le_of_injective f h.injective
    rw [Peres.count.2.1] at h1
    rw [Fintype.card_fin] at h2
    exact ⟨h1, h2⟩
  · have h1 := h.card
    have h2 := Fintype.card_le_of_injective f h.injective
    rw [cubicBases_card] at h1
    have : Fintype.card CubicSystem.Ray = 39 := by simp
    omega

/-- **An essential base leaves at least seven bases through order 32.** -/
theorem seven_through_32 [Fintype V] (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b : Finset V}
    (hb : b ∈ T) (he : Essential x T b) (hn : Fintype.card V ≤ 32) : 7 ≤ (away T b).card := by
  have h := six_away hx hT hK hb
  by_contra h7
  have := essential_six_size hx hT hK hb he (by omega)
  omega

/-- **An essential base leaves at least seven bases if `T ≤ 12`**; the number of rays is not used. -/
theorem seven_if_twelve (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b : Finset V}
    (hb : b ∈ T) (he : Essential x T b) (hn : T.card ≤ 12) : 7 ≤ (away T b).card := by
  have h := six_away hx hT hK hb
  by_contra h7
  obtain ⟨p, -, -, ⟨f, h⟩ | ⟨f, h⟩⟩ := essential_six hx hT hK hb he (by omega)
  · have h1 := h.card
    rw [Peres.count.2.1] at h1; omega
  · have h1 := h.card
    rw [cubicBases_card] at h1; omega

/-- In an inclusion-minimal list every base is essential. -/
theorem essential_of_minimal (hK : VectorUncolourable x T) (hmin : ∀ T' ⊂ T, ¬VectorUncolourable x T') {b : Finset V}
    (hb : b ∈ T) : Essential x T b := by
  by_contra h
  exact hmin _ (Finset.erase_ssubset hb) (uncol_erase.1 h)

omit [DecidableEq V] in
/-- A base with a private ray in a ray-critical system is essential. -/
theorem essential_of_private (hc : RayCritical x T) {b : Finset V} {v : V} (hv : ∀ t ∈ T, v ∈ t → t = b) :
    Essential x T b := by
  obtain ⟨c, -, h1, h2⟩ := hc v
  exact ⟨c, h1, fun t ht htb => h2 t ht fun h => htb (hv t ht h)⟩

lemma Copy.dot {W : Type*} [DecidableEq W] {m : W → Vec} {B : Finset (Finset W)} {e : Fin 3 → E} (he : Orthonormal ℝ e)
    {f : W → V} (h : Copy m B x T e f) (v w : W) : ⟪x (f v), x (f w)⟫_ℝ = 0 ↔ dot (m v) (m w) = 0 := by
  obtain ⟨π, σ, hσ, hc⟩ := h.coordinates
  obtain ⟨s, hs, h1⟩ := hc v
  obtain ⟨t, ht, h2⟩ := hc w
  have md : TwelveInterior.dot (move π σ (m v)) (move π σ (m w)) = TwelveInterior.dot (m v) (m w) := by
    have e : ∀ u v : Vec, TwelveInterior.dot u v = ∑ i, u i * v i := fun u v => by rw [Fin.sum_univ_three]; rfl
    rw [e, e, ← Equiv.sum_comp π fun i => m v i * m w i]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : σ i * σ i = 1 := by rcases hσ i with h | h <;> simp [h]
    calc σ i * m v (π i) * (σ i * m w (π i)) = (σ i * σ i) * (m v (π i) * m w (π i)) := by ring
      _ = _ := by rw [this, one_mul]
  rw [inner_eq_dot he, h1, h2, ← md]
  constructor
  · exact dot_smul2 hs ht
  · intro h0; rw [dot_smul, dot_comm, dot_smul, dot_comm, h0]; simp

/-- **In the ray-critical case `x` is the copy.** -/
theorem Copy.surjective {W : Type*} [DecidableEq W] {m : W → Vec} {B : Finset (Finset W)} (N : NeededBases m B)
    {e : Fin 3 → E} (he : Orthonormal ℝ e) {f : W → V} (h : Copy m B x T e f) (hc : RayCritical x T) :
    Function.Bijective f := by
  refine ⟨h.injective, fun v => ?_⟩
  by_contra hv
  push Not at hv
  obtain ⟨c, -, h1, h2⟩ := hc v
  obtain ⟨b, hb, h3⟩ := N.uncolourable {w | f w ∈ c} fun w hw w' hw' h0 => by
    by_cases hww : w = w'
    · subst hww; exact dot_self_ne (N.model.ne w) h0
    · exact h1 _ hw _ hw' (h.injective.ne hww) ((h.dot he w w').2 h0)
  obtain ⟨u, hu, huc⟩ := h2 _ (h.listed b hb) fun hvb => by
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hvb; exact hv w hw
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hu
  exact h3 w hw huc

/-- **The ray-critical case of the theorem**: `x` is one of the two systems. -/
theorem critical_six (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) (hc : RayCritical x T)
    {b : Finset V} (hb : b ∈ T) (he : Essential x T b) (h6 : (away T b).card = 6) :
    ∃ p : Fin 3 → V, Function.Injective p ∧ (∀ i, p i ∈ b) ∧
      ((∃ f, Function.Bijective f ∧ Copy peresVec Peres.T13 x T (unit fun i => x (p i)) f) ∨
        ∃ f, Function.Bijective f ∧ Copy cubicVec cubicBases x T (unit fun i => x (p i)) f) := by
  obtain ⟨p, hp, hm, h⟩ := essential_six hx hT hK hb he h6
  have ho : Orthonormal ℝ (unit fun i => x (p i)) := unit_orthonormal (fun i => hx.ne_zero _) fun i j hij =>
    (hT b hb).2.2 _ (hm i) _ (hm j) (hp.ne hij)
  refine ⟨p, hp, hm, ?_⟩
  rcases h with ⟨f, h⟩ | ⟨f, h⟩
  exacts [Or.inl ⟨f, h.surjective peres_needed ho hc, h⟩, Or.inr ⟨f, h.surjective cubic_needed ho hc, h⟩]

/-- **The first bound for a base with a private ray in a ray-critical system.** -/
theorem private_seven [Fintype V] (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) (hc : RayCritical x T)
    {b : Finset V} (hb : b ∈ T) {v : V} (hv : ∀ t ∈ T, v ∈ t → t = b) (hn : Fintype.card V ≤ 32) :
    7 ≤ (away T b).card :=
  seven_through_32 hx hT hK hb (essential_of_private hc hv) hn

/-! ### Section 5 -/

/-- A ray orthogonal to two rays of a base belongs to the base. -/
lemma close (hx : IsRays x) (hT : Realizes x T) {s : Finset V} (hs : s ∈ T) {a b d : V} (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) (h1 : ⟪x a, x d⟫_ℝ = 0) (h2 : ⟪x b, x d⟫_ℝ = 0) : d ∈ s := by
  obtain ⟨p, hp, hm, hall, he, hl, -⟩ := as_frame hx hT hs
  obtain ⟨i, rfl⟩ := hall a ha
  obtain ⟨j, rfl⟩ := hall b hb
  have hij : i ≠ j := fun h => hab (by rw [h])
  have ax := fun i => ax_of_onLine he (hx.ne_zero _) (hl i)
  have di := (ax i).zero (by rw [← inner_eq_dot he]; exact h1)
  have dj := (ax j).zero (by rw [← inner_eq_dot he]; exact h2)
  obtain ⟨k, hk⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, ∀ l, l ≠ k → l = i ∨ l = j) i j hij
  have h4 : ∀ l, l ≠ k → coords (unit fun i => x (p i)) (x d) l = 0 := fun l hl => by
    rcases hk l hl with rfl | rfl <;> assumption
  have : Ax k (coords (unit fun i => x (p i)) (x d)) := ⟨fun h => coords_ne he (hx.ne_zero d) (_root_.funext fun l => by
    by_cases hl : l = k
    · subst hl; exact h
    · exact h4 l hl), h4⟩
  rw [onLine_unique hx (onLine_of_ax he this) (hl k)]; exact hm k

/-- Two bases with two common rays are equal. -/
lemma eq_of_common (hx : IsRays x) (hT : Realizes x T) {s t : Finset V} (hs : s ∈ T) (ht : t ∈ T) {a b : V} (hab : a ≠ b)
    (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t := by
  refine Finset.eq_of_subset_of_card_le (fun d hd => ?_) (by rw [(hT t ht).1, (hT s hs).1])
  by_cases h1 : a = d
  · rwa [← h1]
  · by_cases h2 : b = d
    · rwa [← h2]
    · exact close hx hT ht at' bt hab ((hT s hs).2.2 a as d hd h1) ((hT s hs).2.2 b bs d hd h2)

/-- **Inequality (1), first part**: `t(B) + t(C) ≥ (T - r(v)) + u(v)` for two listed bases that meet at `v`. -/
theorem meeting_sum (hx : IsRays x) (hT : Realizes x T) {b c : Finset V} (hb : b ∈ T) (hc : c ∈ T) (hbc : b ≠ c) {v : V}
    (vb : v ∈ b) (vc : v ∈ c) :
    T.card + (QuadrantSwitches.untouched x T (x v)).card ≤ (away T b).card + (away T c).card + times T v := by
  classical
  have e1 : (T.filter fun t => v ∉ t).card + times T v = T.card := by
    have := Finset.card_filter_add_card_filter_not (s := T) (fun t => v ∈ t)
    have e : times T v = (T.filter fun t => v ∈ t).card := by unfold times; congr
    rw [e, add_comm]; exact this
  have e2 : (away T b).card = ∑ t ∈ T.filter fun t => v ∉ t, if Disjoint b t then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_filter]
    congr 1; ext t
    rw [mem_away, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, fun hv => Finset.disjoint_left.1 h.2 vb hv, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have e3 : (away T c).card = ∑ t ∈ T.filter fun t => v ∉ t, if Disjoint c t then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_filter]
    congr 1; ext t
    rw [mem_away, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, fun hv => Finset.disjoint_left.1 h.2 vc hv, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have notin : ∀ t ∈ T, (∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0) → v ∉ t := fun t ht h hv => by
    obtain ⟨u, hu, hne⟩ := Finset.exists_mem_ne (by rw [(hT t ht).1]; norm_num) v
    exact h u hu ((hT t ht).2.2 v hv u hu hne.symm)
  have e4 : (QuadrantSwitches.untouched x T (x v)).card =
      ∑ t ∈ T.filter fun t => v ∉ t, if ∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_filter]
    congr 1; ext t
    simp only [QuadrantSwitches.untouched, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, notin t h.1 h.2, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have key : (T.filter fun t => v ∉ t).card + (QuadrantSwitches.untouched x T (x v)).card ≤ (away T b).card + (away T c).card := by
    rw [e2, e3, e4, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨htT, hvt⟩ := Finset.mem_filter.1 ht
    have orth : ∀ {b}, b ∈ T → v ∈ b → ¬Disjoint b t → ∃ u ∈ b, u ∈ t ∧ v ≠ u ∧ ⟪x v, x u⟫_ℝ = 0 := by
      intro b hb vb h
      obtain ⟨u, hu, hut⟩ := Finset.not_disjoint_iff.1 h
      have : v ≠ u := by rintro rfl; exact hvt hut
      exact ⟨u, hu, hut, this, (hT b hb).2.2 v vb u hu this⟩
    by_cases d1 : Disjoint b t <;> by_cases d2 : Disjoint c t
    · simp only [d1, d2, ite_true]; split_ifs <;> omega
    · obtain ⟨u, -, hut, -, h0⟩ := orth hc vc d2
      have : ¬∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 := fun h => h u hut h0
      simp [d1, d2, this]
    · obtain ⟨u, -, hut, -, h0⟩ := orth hb vb d1
      have : ¬∀ u ∈ t, ⟪x v, x u⟫_ℝ ≠ 0 := fun h => h u hut h0
      simp [d1, d2, this]
    · exfalso
      obtain ⟨u, hu, hut, vu, h0⟩ := orth hb vb d1
      obtain ⟨u', hu', hut', vu', h0'⟩ := orth hc vc d2
      by_cases huu : u = u'
      · subst huu; exact hbc (eq_of_common hx hT hb hc vu vb hu vc hu')
      · exact hvt (close hx hT htT hut hut' huu (by rw [real_inner_comm]; exact h0) (by rw [real_inner_comm]; exact h0'))
  omega

lemma four_untouched [Fintype V] (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) (v : V) :
    4 ≤ (QuadrantSwitches.untouched x T (x v)).card := by
  classical
  refine QuadrantSwitches.four_le ⟨hx.ne_zero, hx.not_parallel⟩ (fun t ht => ?_) (hx.ne_zero v) fun c hc _ => hK c hc
  obtain ⟨h3, -, ho⟩ := hT t ht
  exact ⟨fun a ha b hb hab => ⟨hab, ho a ha b hb hab⟩, h3⟩

/-- **Inequality (1)**: `t(B) + t(C) ≥ m + u(v) ≥ 13`. -/
theorem meeting_thirteen [Fintype V] (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b c : Finset V} (hb : b ∈ T)
    (hc : c ∈ T) (hbc : b ≠ c) (hm : ¬Disjoint b c) : 13 ≤ (away T b).card + (away T c).card := by
  obtain ⟨v, vb, vc⟩ := Finset.not_disjoint_iff.1 hm
  have h1 := meeting_sum hx hT hb hc hbc vb vc
  have h2 := ray_bound hT hx hK v
  have h3 := four_untouched hx hT hK v
  omega

/-- A base disjoint from a listed base with exactly six disjoint bases is essential. -/
theorem essential_of_disjoint (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b c : Finset V}
    (hb : b ∈ T) (hc : c ∈ T) (hd : Disjoint b c) (h6 : (away T c).card = 6) : Essential x T b := by
  by_contra h
  have h1 := uncol_erase.1 h
  have hcb : c ≠ b := by
    rintro rfl
    have := (hT c hc).1
    rw [Finset.disjoint_self_iff_empty] at hd
    rw [hd] at this; simp at this
  have h2 := six_away hx (fun t ht => hT t (Finset.mem_of_mem_erase ht)) h1 (Finset.mem_erase.2 ⟨hcb, hc⟩)
  have h3 : away (T.erase b) c ⊆ (away T c).erase b := fun t ht => by
    obtain ⟨a1, a2⟩ := mem_away.1 ht
    exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase a1, mem_away.2 ⟨Finset.mem_of_mem_erase a1, a2⟩⟩
  have h4 := Finset.card_le_card h3
  rw [Finset.card_erase_of_mem (mem_away.2 ⟨hb, hd.symm⟩), h6] at h4
  omega

/-- In a copy the six bases that avoid the frame are pairwise disjoint. -/
lemma Copy.apart {W : Type*} [DecidableEq W] {m : W → Vec} {B : Finset (Finset W)} (N : NeededBases m B)
    {e : Fin 3 → E} (he : Orthonormal ℝ e) {f : W → V} (h : Copy m B x T e f) (hx : IsRays x)
    (h6 : (residual x T e).card = 6) : ∀ t ∈ residual x T e, ∀ t' ∈ residual x T e, t ≠ t' → Disjoint t t' := by
  classical
  obtain ⟨S, hS, S6, h1, h2⟩ := N.apart
  obtain ⟨π, σ, hσ, hc⟩ := h.coordinates
  have s0 : ∀ i, σ i ≠ 0 := fun i => by rcases hσ i with h | h <;> simp [h]
  have sub : S.image (fun b => b.image f) ⊆ residual x T e := fun t ht => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht
    refine mem_residual.2 ⟨h.listed b (hS hb), fun v hv i hi => ?_⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    have a := ax_of_onLine he (hx.ne_zero _) hi
    obtain ⟨s, hs, e1⟩ := hc w
    rw [e1] at a
    refine h1 b hb w hw (π i) ⟨fun h => a.1 (by simp [move, h]), fun j hj => ?_⟩
    obtain ⟨j, rfl⟩ := π.surjective j
    have := a.2 j fun e => hj (by rw [e])
    simpa [move, hs, s0] using this
  have eq : S.image (fun b => b.image f) = residual x T e := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ (Finset.image_injective h.injective), S6, h6])
  intro t ht t' ht' hne
  rw [← eq] at ht ht'
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ht
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 ht'
  exact (Finset.disjoint_image h.injective).2 (h2 b hb b' hb' fun e => hne (by rw [e]))

/-- **The six bases of an essential base with `t = 6` have many disjoint bases**: `t(C) ≥ T - 2` for each of them. -/
theorem six_have_many (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b : Finset V} (hb : b ∈ T)
    (he : Essential x T b) (h6 : (away T b).card = 6) {c : Finset V} (hc : c ∈ away T b) : T.card ≤ (away T c).card + 2 := by
  classical
  obtain ⟨p, hp, hm, hall, ho, hl, hr⟩ := as_frame hx hT hb
  rw [hr] at h6 hc
  have ap : ∀ t ∈ residual x T (unit fun i => x (p i)), ∀ t' ∈ residual x T (unit fun i => x (p i)), t ≠ t' → Disjoint t t' := by
    rcases classification hx hT hK ho h6 (contact_of_essential hx hT hK ho he hm hl) with ⟨f, h⟩ | ⟨f, h⟩
    exacts [h.apart peres_needed ho hx h6, h.apart cubic_needed ho hx h6]
  have hcT := (mem_residual.1 hc).1
  have axp := fun i => ax_of_onLine ho (hx.ne_zero _) (hl i)
  -- a listed base, not one of the six, that meets `c`: the common ray is the plane ray of `c`
  have one : ∀ t ∈ T, t ≠ c → ¬Disjoint c t → ∃ i, p i ∈ t ∧ ∃ v ∈ c, v ∈ t ∧ ⟪x (p i), x v⟫_ℝ = 0 := by
    intro t ht htc hd
    have : t ∉ residual x T (unit fun i => x (p i)) := fun h => hd (ap c hc t h (Ne.symm htc))
    rw [mem_residual] at this
    push Not at this
    obtain ⟨u, hu, i, hi⟩ := this ht
    obtain rfl : p i = u := onLine_unique hx (hl i) hi
    obtain ⟨v, hv, hvt⟩ := Finset.not_disjoint_iff.1 hd
    refine ⟨i, hu, v, hv, hvt, (hT t ht).2.2 _ hu v hvt ?_⟩
    rintro rfl
    exact (mem_residual.1 hc).2 _ hv i hi
  have uni : ∀ {i j v w}, v ∈ c → w ∈ c → ⟪x (p i), x v⟫_ℝ = 0 → ⟪x (p j), x w⟫_ℝ = 0 → i = j ∧ v = w := by
    intro i j v w hv hw h1 h2
    obtain ⟨q, hq, qm, qall⟩ := exists_enum (hT c hcT).1
    obtain ⟨k, hk⟩ := residual_kind hT ho hc hq qm
    have z1 : coords (unit fun i => x (p i)) (x v) i = 0 := (axp i).zero (by rw [← inner_eq_dot ho]; exact h1)
    have z2 : coords (unit fun i => x (p i)) (x w) j = 0 := (axp j).zero (by rw [← inner_eq_dot ho]; exact h2)
    obtain ⟨a, rfl⟩ := qall v hv
    obtain ⟨a', rfl⟩ := qall w hw
    rcases k with m | ⟨l, s⟩
    · exact absurd z1 (triple_interior hk a i)
    · obtain ⟨-, ⟨r, hr0, hr1⟩, h3⟩ := hk
      obtain ⟨o, o', oo, o1, o2⟩ := (by decide : ∀ (l : Fin 3) (s : Bool), ∃ o o' : Fin 4, o ≠ o' ∧ SixResidual.pos o l = s ∧
        SixResidual.pos o' l = s) l s
      obtain ⟨y, hy⟩ := h3 o o1
      obtain ⟨y', hy'⟩ := h3 o' o2
      have a1 : y ≠ y' := by rintro rfl; exact oo (hy.unique hy')
      have a2 : y ≠ r := by rintro rfl; exact hy.ne l hr0
      have a3 : y' ≠ r := by rintro rfl; exact hy'.ne l hr0
      have pl : ∀ {a i}, coords (unit fun i => x (p i)) (x (q a)) i = 0 → a = r ∧ i = l := by
        intro a i z
        have : a = y ∨ a = y' ∨ a = r := by omega
        rcases this with rfl | rfl | rfl
        · exact absurd z (hy.ne i)
        · exact absurd z (hy'.ne i)
        · exact ⟨rfl, by by_contra h; exact hr1 i h z⟩
      obtain ⟨rfl, rfl⟩ := pl z1
      obtain ⟨rfl, rfl⟩ := pl z2
      exact ⟨rfl, rfl⟩
  have le1 : (T.filter fun t => t ≠ c ∧ ¬Disjoint c t).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro t ht t' ht'
    obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 ht
    obtain ⟨h1', h2', h3'⟩ := Finset.mem_filter.1 ht'
    obtain ⟨i, pi, v, vc, vt, v0⟩ := one t h1 h2 h3
    obtain ⟨j, pj, w, wc, wt, w0⟩ := one t' h1' h2' h3'
    obtain ⟨rfl, rfl⟩ := uni vc wc v0 w0
    refine eq_of_common hx hT h1 h1' (a := p i) (b := v) ?_ pi vt pj wt
    rintro rfl; exact (mem_residual.1 hc).2 _ vc i (hl i)
  have cov : T ⊆ away T c ∪ insert c (T.filter fun t => t ≠ c ∧ ¬Disjoint c t) := fun t ht => by
    by_cases h1 : t = c
    · simp [h1]
    · by_cases h2 : Disjoint c t
      · exact Finset.mem_union_left _ (mem_away.2 ⟨ht, h2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨ht, h1, h2⟩))
  have a := Finset.card_le_card cov
  have b := Finset.card_union_le (away T c) (insert c (T.filter fun t => t ≠ c ∧ ¬Disjoint c t))
  have d := Finset.card_insert_le c (T.filter fun t => t ≠ c ∧ ¬Disjoint c t)
  omega

/-- **At most one listed base has exactly six disjoint listed bases**, for any number of rays; requirements may be redundant. -/
theorem at_most_one [Fintype V] (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b c : Finset V} (hb : b ∈ T)
    (hc : c ∈ T) (h6 : (away T b).card = 6) (h6' : (away T c).card = 6) : b = c := by
  by_contra hne
  by_cases hd : Disjoint b c
  · have e1 := essential_of_disjoint hx hT hK hb hc hd h6'
    have h1 := six_have_many hx hT hK hb e1 h6 (mem_away.2 ⟨hc, hd⟩)
    have h2 := ray_bound hT hx hK
    obtain ⟨p, -, -, ⟨f, h⟩ | ⟨f, h⟩⟩ := essential_six hx hT hK hb e1 h6
    · have h3 := h.card
      rw [Peres.count.2.1] at h3; omega
    · have h3 := h.card
      rw [cubicBases_card] at h3; omega
  · have := meeting_thirteen hx hT hK hb hc hne hd
    omega

/-- All bases but one leave at least seven. -/
theorem seven_but_one [Fintype V] (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) :
    (T.filter fun b => (away T b).card ≤ 6).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro b hb c hc
  obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
  obtain ⟨c1, c2⟩ := Finset.mem_filter.1 hc
  have := six_away hx hT hK b1
  have := six_away hx hT hK c1
  exact at_most_one hx hT hK b1 c1 (by omega) (by omega)

/-- **The multiplicities of an essential base**: `r(a) + r(b) + r(c) ≤ T - 5`, for at most 32 rays or at most 12 bases. -/
theorem essential_multiplicities [Fintype V] (hx : IsRays x) (hT : Realizes x T) (hK : VectorUncolourable x T) {b : Finset V}
    (hb : b ∈ T) (he : Essential x T b) (hn : Fintype.card V ≤ 32 ∨ T.card ≤ 12) : ∑ v ∈ b, times T v + 5 ≤ T.card := by
  classical
  have h7 : 7 ≤ (away T b).card := by
    rcases hn with h | h
    exacts [seven_through_32 hx hT hK hb he h, seven_if_twelve hx hT hK hb he h]
  obtain ⟨p, hp, hm, hall, ho, hl, hr⟩ := as_frame hx hT hb
  have hL : IsListed T p := ⟨hp, b, hb, hm⟩
  have h1 := listed_card hT hx hL
  rw [left_eq hx, ← hr] at h1
  have e : b = Finset.univ.image p := by
    ext v; constructor
    · intro hv; obtain ⟨i, rfl⟩ := hall v hv; simp
    · intro hv; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; exact hm i
  have h2 : ∑ v ∈ b, times T v = times T (p 0) + times T (p 1) + times T (p 2) := by
    conv_lhs => rw [e]
    rw [Finset.sum_image fun i _ j _ h => hp h, Fin.sum_univ_three]
  have := times_pos hL 0; have := times_pos hL 1; have := times_pos hL 2
  simp only [other] at h1
  omega

end Any

/-! ### All bases listed, at most thirty rays -/

section Thirty
variable {V : Type} [Fintype V] [DecidableEq V] {x : V → E}

/-- **The right side of (1) is at least 14 through order 30** (with 024d, library `FiveUntouched`). -/
theorem meeting_fourteen (h : IsKS x) (hn : Fintype.card V ≤ 30) {b c : Finset V} (hb : b ∈ allBases x)
    (hc : c ∈ allBases x) (hbc : b ≠ c) (hm : ¬Disjoint b c) : 14 ≤ (away (allBases x) b).card + (away (allBases x) c).card := by
  classical
  have hx := ks_rays h
  obtain ⟨hT, hK⟩ := ks_system h
  obtain ⟨v, vb, vc⟩ := Finset.not_disjoint_iff.1 hm
  have h1 := meeting_sum hx hT hb hc hbc vb vc
  have h2 := ray_bound hT hx hK v
  have h3 := FiveUntouched.fiveUntouched30 x h hn v
  have h4 : FiveUntouched.untouched x v = QuadrantSwitches.untouched x (allBases x) (x v) := by
    ext t
    simp only [FiveUntouched.untouched, QuadrantSwitches.untouched, Finset.mem_filter]
    refine and_congr_left fun _ => ?_
    rw [mem_allBases]
    unfold FiveUntouched.bases; simp only [SimpleGraph.mem_cliqueFinset_iff]
  rw [h4] at h3
  omega

/-- **The last remark**: through order 30 a base with `t = 6` is redundant, every base disjoint from it is essential, and every
base that meets it has at least eight disjoint bases. -/
theorem six_through_thirty (h : IsKS x) (hn : Fintype.card V ≤ 30) {b : Finset V} (hb : b ∈ allBases x)
    (h6 : (away (allBases x) b).card = 6) : ¬Essential x (allBases x) b ∧
      (∀ c ∈ allBases x, Disjoint c b → Essential x (allBases x) c) ∧
        ∀ c ∈ allBases x, c ≠ b → ¬Disjoint b c → 8 ≤ (away (allBases x) c).card := by
  have hx := ks_rays h
  obtain ⟨hT, hK⟩ := ks_system h
  refine ⟨fun he => ?_, fun c hc hd => essential_of_disjoint hx hT hK hc hb hd h6, fun c hc hne hd => ?_⟩
  · have := seven_through_32 hx hT hK hb he (by omega); omega
  · have := meeting_fourteen h hn hb hc (Ne.symm hne) hd; omega

end Thirty

end EssentialBases
