import SevenApart30.Groups
import SevenApart30.Moves

/-!
# The budget of interior rays and pairs (math-model 056e, sections 2 and 3)

`x` rays, `L` a list of bases without a colouring, `e` an orthonormal frame, six remaining bases `b`, four of them without a
plane ray.  The rays outside all listed bases are dropped, the missing axes are added, and all bases through an axis are listed.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual
open TwelveInterior hiding pos

namespace SevenApart30

variable {V : Type} [Fintype V] {x : V → E} {L : Finset (Finset V)} {e : Fin 3 → E}

/-- The rays that are kept: the axes that are present, and the rays of the listed bases. -/
def Kept (x : V → E) (L : Finset (Finset V)) (e : Fin 3 → E) (v : V) : Prop := (∃ i, OnLine x (e i) v) ∨ ∃ t ∈ L, v ∈ t

/-- The axis `i` is absent. -/
def Absent (x : V → E) (e : Fin 3 → E) (i : Fin 3) : Prop := ∀ v, ¬OnLine x (e i) v

/-- The kept rays and the absent axes. -/
def New (x : V → E) (L : Finset (Finset V)) (e : Fin 3 → E) : Type := {v // Kept x L e v} ⊕ {i // Absent x e i}

noncomputable instance : Fintype (New x L e) := inferInstanceAs (Fintype ({v // Kept x L e v} ⊕ {i // Absent x e i}))

/-- A kept ray. -/
def old (v : V) (h : Kept x L e v) : New x L e := Sum.inl ⟨v, h⟩

lemma old_inj {v w : V} {h : Kept x L e v} {h' : Kept x L e w} (e' : old v h = old w h') : v = w :=
  congrArg Subtype.val (Sum.inl_injective e')

noncomputable def newRay (x : V → E) (L : Finset (Finset V)) (e : Fin 3 → E) : New x L e → E := Sum.elim (fun v => x v) fun i => e i

lemma new_rays (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) : Cutting.IsRays (newRay x L e) := by
  constructor
  · rintro (v | i)
    exacts [hx.ne_zero _, he.ne_zero _]
  · rintro (v | i) (w | j) hne r h
    · exact hx.not_parallel v w (fun e => hne (congrArg _ (Subtype.ext e))) r h
    · change e j = r • x v at h
      have r0 : r ≠ 0 := by rintro rfl; exact he.ne_zero j (by rw [h, zero_smul])
      exact j.2 v ⟨r⁻¹, by rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩
    · exact i.2 w ⟨r, h⟩
    · change e j = r • e i at h
      have : (i : Fin 3) ≠ j := fun e => hne (congrArg _ (Subtype.ext e))
      have h2 : ⟪e j, e j⟫_ℝ = 0 := by nth_rw 2 [h]; rw [real_inner_smul_right, he.2 this.symm, mul_zero]
      exact he.ne_zero j (inner_self_eq_zero.1 h2)

/-- Every axis is a ray now. -/
lemma new_axis (i : Fin 3) : ∃ v, OnLine (newRay x L e) (e i) v := by
  by_cases h : Absent x e i
  · exact ⟨.inr ⟨i, h⟩, 1, by simp [newRay]⟩
  · unfold Absent at h; push Not at h
    obtain ⟨v, r, hr⟩ := h
    exact ⟨.inl ⟨v, Or.inl ⟨i, r, hr⟩⟩, r, hr⟩

variable {κ : Type*} [Fintype κ] {b : κ → Fin 3 → V}

/-- The remaining bases, as bases of the kept rays. -/
def lift (B : Listing x L e b) (k : κ) (j : Fin 3) : New x L e := old (b k j) (Or.inr ⟨_, B.base k, B.mem_base k j⟩)

/-- All bases through an axis, and the remaining bases. -/
noncomputable def newList (B : Listing x L e b) : Finset (Finset (New x L e)) :=
  ((allBases (newRay x L e)).filter fun t => ∃ i, ∃ v ∈ t, OnLine (newRay x L e) (e i) v) ∪
    Finset.univ.image fun k => Finset.univ.image (lift B k)

lemma fam_lift (B : Listing x L e b) : fam (newRay x L e) e (lift B) = fam x e b := rfl

lemma lift_inj (B : Listing x L e b) (k : κ) : Function.Injective (lift B k) := fun i j h =>
  B.inj k (old_inj h)

lemma isBase_iff {W : Type} [Fintype W] {y : W → E} {t : Finset W} : t ∈ allBases y ↔ t.card = 3 ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → ⟪y v, y w⟫_ℝ = 0 := by
  rw [mem_allBases]
  exact ⟨fun h => ⟨h.2, fun v hv w hw hvw => (h.1 hv hw hvw).2⟩, fun h => ⟨fun v hv w hw hvw => ⟨hvw, h.2 v hv w hw hvw⟩, h.1⟩⟩

lemma new_realizes (hx : Cutting.IsRays x) (hT : Realizes x L) (he : Orthonormal ℝ e) (B : Listing x L e b) :
    Realizes (newRay x L e) (newList B) := by
  intro t ht
  have h0 : ∀ v ∈ t, newRay x L e v ≠ 0 := fun v _ => (new_rays hx he).ne_zero v
  rcases Finset.mem_union.1 ht with ht | ht
  · obtain ⟨h1, h2⟩ := isBase_iff.1 (Finset.mem_filter.1 ht).1
    exact ⟨h1, h0, h2⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨by rw [Finset.card_image_of_injective _ (lift_inj B k)]; rfl, h0, ?_⟩
    intro v hv w hw hvw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
    exact (orth_iff he).2 (B.orth hT he k fun e => hvw (by rw [e]))

/-- **The new list has no colouring.** -/
lemma new_uncolourable (hT : Realizes x L) (hK : VectorUncolourable x L) (B : Listing x L e b) :
    VectorUncolourable (newRay x L e) (newList B) := by
  intro c hc
  obtain ⟨t, ht, miss⟩ := hK {v | ∃ h : Kept x L e v, old v h ∈ c} (by
    rintro v ⟨h, hv⟩ w ⟨h', hw⟩ hvw
    exact hc _ hv _ hw fun e => hvw (old_inj e))
  let t' : Finset (New x L e) := t.attach.image fun v => old v.1 (Or.inr ⟨t, ht, v.2⟩)
  have mt : ∀ v', v' ∈ t' ↔ ∃ v, ∃ hv : v ∈ t, v' = old v (Or.inr ⟨t, ht, hv⟩) := fun v' => by
    simp only [t', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩, fun ⟨a, h, e⟩ => ⟨a, h, e.symm⟩⟩
  have miss' : ∀ v' ∈ t', v' ∉ c := fun v' hv' hc' => by
    obtain ⟨v, hv, rfl⟩ := (mt _).1 hv'
    exact miss v hv ⟨_, hc'⟩
  refine ⟨t', ?_, miss'⟩
  by_cases hr : t ∈ residual x L e
  · obtain ⟨k, hk⟩ := B.all t hr
    refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, ?_⟩)
    ext v'
    rw [mt]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨b k j, by rw [← hk]; exact B.mem_base k j, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      rw [← hk] at hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨j, rfl⟩
  · rw [mem_residual] at hr
    push Not at hr
    obtain ⟨u, hu, i, hi⟩ := hr ht
    refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨isBase_iff.2 ⟨?_, ?_⟩, i, old u (Or.inr ⟨t, ht, hu⟩), (mt _).2 ⟨u, hu, rfl⟩, hi⟩)
    · have inj : Function.Injective fun v : {v // v ∈ t} => (old v.1 (Or.inr ⟨t, ht, v.2⟩) : New x L e) := fun v w h => Subtype.ext (old_inj h)
      show (t.attach.image fun v => old v.1 (Or.inr ⟨t, ht, v.2⟩)).card = 3
      rw [Finset.card_image_of_injective _ inj, Finset.card_attach, (hT t ht).1]
    · intro v' hv' w' hw' hvw
      obtain ⟨v, hv, rfl⟩ := (mt _).1 hv'
      obtain ⟨w, hw, rfl⟩ := (mt _).1 hw'
      exact (hT t ht).2.2 v hv w hw fun h => hvw (by subst h; rfl)

lemma new_listing (B : Listing x L e b) : Listing (newRay x L e) (newList B) e (lift B) where
  inj := lift_inj B
  mem k := by
    refine mem_residual.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩), fun v hv i hi => ?_⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    exact (mem_residual.1 (B.mem k)).2 _ (B.mem_base k j) i hi
  all t ht := by
    obtain ⟨h1, h2⟩ := mem_residual.1 ht
    rcases Finset.mem_union.1 h1 with h | h
    · obtain ⟨i, v, hv, h⟩ := (Finset.mem_filter.1 h).2
      exact absurd h (h2 v hv i)
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h; exact ⟨k, hk⟩
  one k l h := by
    refine B.one k l ?_
    have sub : ∀ {k l}, Finset.univ.image (lift B k) = Finset.univ.image (lift B l) → Finset.univ.image (b k) ⊆ Finset.univ.image (b l) := by
      intro k l h v hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
      have : lift B k j ∈ Finset.univ.image (lift B l) := h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
      obtain ⟨j', -, h'⟩ := Finset.mem_image.1 this
      exact Finset.mem_image.2 ⟨j', Finset.mem_univ _, old_inj h'⟩
    exact (sub h).antisymm (sub h.symm)

/-! ### Pairs in a plane and bases through an axis -/

/-- The rays of `M` with a perpendicular partner in `M`. -/
noncomputable def paired (M : Finset Vec) : Finset Vec := M.filter fun h => ∃ h' ∈ M, dot h h' = 0

/-- **The number of bases through an axis**: if all bases through the axis `i` are listed, there are twice as many paired rays
in the plane as listed bases through the axis other than the frame. -/
theorem paired_card {W : Type} [Fintype W] {y : W → E} {A : Finset (Finset W)} (hy : Cutting.IsRays y) (hA : Realizes y A)
    (he : Orthonormal ℝ e) (hax : ∀ i, ∃ v, OnLine y (e i) v)
    (full : ∀ t ∈ allBases y, (∃ i, ∃ v ∈ t, OnLine y (e i) v) → t ∈ A) (i : Fin 3) :
    2 * SixResidual.mult y A (e i) = (paired (planeRays y e i)).card + 2 := by
  choose p hp using hax
  have axp : ∀ j, Ax j (at_ y e (p j)) := fun j => ax_of_onLine he (hy.ne_zero _) (hp j)
  have pi : Function.Injective p := fun j k h => by
    by_contra hjk; exact (axp j).1 (by rw [h]; exact (axp k).2 j hjk)
  let F : Finset W := Finset.univ.image p
  have hF : F ∈ A := by
    refine full F (isBase_iff.2 ⟨by rw [Finset.card_image_of_injective _ pi]; rfl, ?_⟩) ⟨0, p 0, Finset.mem_image_of_mem _ (Finset.mem_univ _), hp 0⟩
    intro v hv w hw hvw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨r, hr⟩ := hp j; obtain ⟨s, hs⟩ := hp k
    rw [hr, hs, real_inner_smul_left, real_inner_smul_right, he.2 fun e => hvw (by rw [e]), mul_zero, mul_zero]
  let A' := (A.filter fun t => p i ∈ t).erase F
  have cA : SixResidual.mult y A (e i) = A'.card + 1 := by
    have h1 : SixResidual.mult y A (e i) = (A.filter fun t => p i ∈ t).card := by
      unfold SixResidual.mult
      congr 1; ext t
      simp only [Finset.mem_filter, and_congr_right_iff]
      exact fun _ => ⟨fun ⟨v, hv, h⟩ => onLine_unique hy (hp i) h ▸ hv, fun h => ⟨_, h, hp i⟩⟩
    rw [h1]
    exact (Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hF, Finset.mem_image_of_mem p (Finset.mem_univ i)⟩)).symm
  -- the two other rays of a base through the axis `i`
  have two : ∀ t ∈ A', ∀ v ∈ t.erase (p i), Pl i (at_ y e v) ∧ ∃ w ∈ t.erase (p i), w ≠ v ∧ ⟪y v, y w⟫_ℝ = 0 := by
    intro t ht v hv
    obtain ⟨tF, ht⟩ := Finset.mem_erase.1 ht
    obtain ⟨tA, hit⟩ := Finset.mem_filter.1 ht
    obtain ⟨vp, vt⟩ := Finset.mem_erase.1 hv
    obtain ⟨t3, t0, tor⟩ := hA t tA
    have z : at_ y e v i = 0 := (axp i).zero ((orth_iff he).1 (tor _ hit v vt vp.symm))
    constructor
    · rcases classify (coords_ne he (hy.ne_zero v)) with h | ⟨j, h⟩ | ⟨j, h⟩
      · exact absurd z (h i)
      · obtain rfl : i = j := by by_contra hij; exact h.2 i hij z
        exact h
      · exfalso
        have hji : i ≠ j := by rintro rfl; exact h.1 z
        refine tF (frame_unique hA hy he tA hF (third_axis hA he tA hji ⟨_, hit, hp i⟩ ⟨v, vt, onLine_of_ax he h⟩)
          fun k => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ k), hp k⟩)
    · obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (s := t.erase (p i)) (by rw [Finset.card_erase_of_mem hit, t3]; norm_num) v
      exact ⟨w, hw, hwv, tor v vt w (Finset.mem_erase.1 hw).2 hwv.symm⟩
  have key : paired (planeRays y e i) = A'.biUnion fun t => (t.erase (p i)).image (at_ y e) := by
    ext h
    simp only [paired, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hh, h', hh', o⟩
      obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hh
      obtain ⟨w, hw, rfl⟩ := mem_planeRays.1 hh'
      have vw : v ≠ w := by rintro rfl; exact Pl.self hv o
      have pv : p i ≠ v := by rintro h; exact (axp i).1 (by rw [h]; exact hv.1)
      have pw : p i ≠ w := by rintro h; exact (axp i).1 (by rw [h]; exact hw.1)
      have o1 : ⟪y (p i), y v⟫_ℝ = 0 := by
        obtain ⟨s, hs⟩ := hp i; rw [hs, real_inner_smul_left]; exact mul_eq_zero_of_right _ hv.1
      have o2 : ⟪y (p i), y w⟫_ℝ = 0 := by
        obtain ⟨s, hs⟩ := hp i; rw [hs, real_inner_smul_left]; exact mul_eq_zero_of_right _ hw.1
      have o3 := (orth_iff he).2 o
      refine ⟨{p i, v, w}, Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2 ⟨full _ (isBase_iff.2 ⟨?_, ?_⟩) ⟨i, p i, by simp, hp i⟩, by simp⟩⟩,
        v, Finset.mem_erase.2 ⟨pv.symm, by simp⟩, rfl⟩
      · intro h
        have : v ∈ F := by rw [← h]; simp
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 this
        obtain ⟨k, hk⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
        exact hv.2 k hk.1 ((axp j).2 k hk.2)
      · rw [Finset.card_insert_of_notMem (by simp [pv, pw]), Finset.card_pair vw]
      · have o1' := o1; have o2' := o2; have o3' := o3
        rw [real_inner_comm] at o1' o2' o3'
        intro a ha c hc hac
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
        rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> first
          | exact absurd rfl hac
          | assumption
    · rintro ⟨t, ht, v, hv, rfl⟩
      obtain ⟨h1, w, hw, -, h2⟩ := two t ht v hv
      exact ⟨mem_planeRays.2 ⟨v, h1, rfl⟩, _, mem_planeRays.2 ⟨w, (two t ht w hw).1, rfl⟩, (orth_iff he).1 h2⟩
  have dis : (paired (planeRays y e i)).card = 2 * A'.card := by
    rw [key, Finset.card_biUnion, Finset.sum_const_nat (m := 2), mul_comm]
    · intro t ht
      obtain ⟨tA, hit⟩ := Finset.mem_filter.1 (Finset.mem_erase.1 ht).2
      rw [Finset.card_image_of_injective _ (at_inj hy he), Finset.card_erase_of_mem hit, (hA t tA).1]
    · intro t ht t' ht' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro h h1 h2
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨w, hw, h⟩ := Finset.mem_image.1 h2
      obtain rfl := at_inj hy he h
      obtain ⟨tA, hit⟩ := Finset.mem_filter.1 (Finset.mem_erase.1 ht).2
      obtain ⟨tA', hit'⟩ := Finset.mem_filter.1 (Finset.mem_erase.1 ht').2
      exact hne (EssentialBases.eq_of_common hy hA tA tA' (Finset.mem_erase.1 hv).1.symm hit (Finset.mem_erase.1 hv).2 hit'
        (Finset.mem_erase.1 hw).2)
  omega

end SevenApart30
