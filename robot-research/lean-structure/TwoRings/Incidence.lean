import TwoRings.Suppress
import TwoRings.Cut
import TenBases.Main

/-!
# Section 2: two disjoint incidence cycles

`obstructed_of_no_two`: if the graph of rays and frames of a ray-critical system had no two disjoint cycles, it would be `Obstructed`;
`Obstructed.absurd` is the direct proof that this cannot be.  Lovász's classification is not used.
-/

open Classical Finset
open scoped InnerProductSpace
open SimpleGraph TriangleRules BowTies FrameRings

namespace TwoRings

/-! ### Chains of points of degree two -/

/-- `b` can be reached from `a` through points of degree two (or `a`, `b` are linked). -/
inductive Through {W : Type*} (H : SimpleGraph W) (S : Finset W) : W → W → Prop
  | link {a b : W} : H.Adj a b → Through H S a b
  | step {a v b : W} : H.Adj a v → deg (tab H) S v = 2 → Through H S v b → Through H S a b

theorem Through.trans {W : Type*} {H : SimpleGraph W} {S : Finset W} {a v b : W} (h : Through H S a v)
    (h2 : deg (tab H) S v = 2) (h' : Through H S v b) : Through H S a b := by
  induction h with
  | link h => exact .step h h2 h'
  | step h h3 _ ih => exact .step h h3 (ih h2 h')

/-- A core that avoids a neighbour of a point of degree two avoids the point. -/
theorem avoid_next {W : Type*} {H : SimpleGraph W} {S X : Finset W} {a v : W} (h : H.Adj v a) (h2 : deg (tab H) S v = 2) (haS : a ∈ S)
    (hX : X ⊆ S) (cX : IsCore (tab H) X) (ha : a ∉ X) : v ∉ X := fun hv => by
  have := cX.two v hv
  have := deg_mono (μ := tab H) (subset_erase.2 ⟨hX, ha⟩) v
  have := deg_erase (μ := tab H) haS v
  have := one_le_tab.2 h
  omega

theorem Through.avoid {W : Type*} [Fintype W] {H : SimpleGraph W} {X : Finset W} {v b : W} (h : Through H univ v b)
    (h2 : deg (tab H) univ v = 2) (cX : IsCore (tab H) X) (hb : b ∉ X) : v ∉ X := by
  induction h with
  | link h => exact avoid_next h h2 (mem_univ _) (subset_univ _) cX hb
  | step h h3 _ ih => exact avoid_next h h2 (mem_univ _) (subset_univ _) cX (ih h3 hb)

/-! ### Degrees -/

section graph
variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem deg_frame (X : Finset (V ⊕ Frame G)) (F : Frame G) :
    deg (tab (rayFrameGraph G)) X (.inr F) = {v ∈ F.1 | .inl v ∈ X}.card := by
  rw [deg_tab]
  symm
  refine card_bij (fun v _ => .inl v) (fun v hv => ?_) (fun v _ w _ h => Sum.inl_injective h) fun p hp => ?_
  · rw [mem_filter] at hv ⊢; exact ⟨hv.2, hv.1⟩
  · rw [mem_filter] at hp
    rcases p with v | F'
    · exact ⟨v, mem_filter.2 ⟨hp.2, hp.1⟩, rfl⟩
    · exact hp.2.elim

omit [Fintype V] in
/-- A core without two of the rays of a frame does not contain the frame. -/
theorem frame_avoid {X : Finset (V ⊕ Frame G)} (cX : IsCore (tab (rayFrameGraph G)) X) {F : Frame G} {a b : V} (ha : a ∈ F) (hb : b ∈ F)
    (hab : a ≠ b) (haX : .inl a ∉ X) (hbX : .inl b ∉ X) : .inr F ∉ X := fun hF => by
  have h1 := cX.two _ hF
  rw [deg_frame] at h1
  have h2 : {v ∈ F.1 | .inl v ∈ X} ⊆ (F.1.erase a).erase b := fun v hv => by
    rw [mem_filter] at hv
    refine mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, hv.1⟩⟩ <;> rintro rfl <;> tauto
  have h3 := card_le_card h2
  have h4 := card_erase_add_one (mem_frame.1 ha)
  have h5 := card_erase_add_one (mem_erase.2 ⟨hab.symm, mem_frame.1 hb⟩)
  have := F.card_le
  omega

/-- **The graph of rays and frames is obstructed** if it has no two disjoint cores.  Hypotheses: every ray is in two frames, no two rays
meet all cores, and there are seven bases. -/
theorem obstructed_of_no_two (h2 : ∀ v : V, ∃ F F' : Frame G, F ≠ F' ∧ v ∈ F ∧ v ∈ F')
    (ho : ∀ a b : V, ∃ X, IsCore (tab (rayFrameGraph G)) X ∧ .inl a ∉ X ∧ .inl b ∉ X) (h7 : 7 ≤ (G.cliqueFinset 3).card)
    (hn : ∀ X Y, IsCore (tab (rayFrameGraph G)) X → IsCore (tab (rayFrameGraph G)) Y → ¬Disjoint X Y) :
    Obstructed (tab (rayFrameGraph G)) (Through (rayFrameGraph G) univ) univ := by
  have fr : ∀ F : Frame G, deg (tab (rayFrameGraph G)) univ (.inr F) = F.1.card := fun F => by rw [deg_frame]; simp
  refine ⟨tab_symm _, tab_loop _, fun p _ => ?_, ?_, fun X _ Y _ => hn X Y, fun p _ => ?_, fun y _ z _ hyz h4 hy => ?_,
    fun y _ z _ h => .link (one_le_tab.1 h), fun y _ v _ z _ h3 h h' => h.trans h3 h'⟩
  · rcases p with v | F
    · obtain ⟨F, F', hne, h, h'⟩ := h2 v
      exact two_le_deg (mem_univ (.inr F)) (mem_univ (.inr F')) (fun e => hne (Sum.inr_injective e)) 
        (one_le_tab.2 (show (rayFrameGraph G).Adj (.inl v) (.inr F) from h))
        (one_le_tab.2 (show (rayFrameGraph G).Adj (.inl v) (.inr F') from h'))
    · rw [fr]; exact F.two_le
  · refine h7.trans ?_
    rw [← Fintype.card_coe, ← card_univ]
    let f : G.cliqueFinset 3 → Frame G := fun t => ⟨t.1, .inl (mem_cliqueFinset_iff.1 t.2)⟩
    refine card_le_card_of_injOn (fun t => .inr (f t)) (fun t _ => ?_) fun t _ t' _ h => ?_
    · have := fr (f t)
      have h3 : (f t).1.card = 3 := (mem_cliqueFinset_iff.1 t.2).card_eq
      exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [this, h3]⟩)
    · have : f t = f t' := Sum.inr_injective h
      exact Subtype.ext (congrArg (fun F : Frame G => F.1) this)
  · rcases p with v | F
    · obtain ⟨X, cX, h, -⟩ := ho v v
      exact ⟨X, subset_univ _, cX, h⟩
    · obtain ⟨a, ha⟩ := card_pos.1 (by have := F.two_le; omega : 0 < F.1.card)
      obtain ⟨b, hb, hab⟩ := F.exists_ne a
      obtain ⟨X, cX, h, h'⟩ := ho a b
      exact ⟨X, subset_univ _, cX, frame_avoid cX ha hb hab.symm h h'⟩
  · rcases z with r | F
    swap
    · rw [fr] at h4; have := F.card_le; omega
    rcases y with s | F
    · obtain ⟨X, cX, h, h'⟩ := ho s r
      exact ⟨X, subset_univ _, cX, h, h'⟩
    · have hT : Through (rayFrameGraph G) univ (.inr F) (.inl r) := hy.resolve_left fun h => by
        rw [fr] at h; have := F.card_le; omega
      -- the first ray `q` on the way from `F` to `r` is avoided with `r`
      obtain ⟨q, hq, hqX⟩ : ∃ q ∈ F, ∀ X, IsCore (tab (rayFrameGraph G)) X → .inl r ∉ X → .inl q ∉ X := by
        cases hT with
        | link h => exact ⟨r, h, fun X _ h => h⟩
        | @step _ v _ h h3 h' =>
          rcases v with q | F'
          · exact ⟨q, h, fun X cX hr => h'.avoid h3 cX hr⟩
          · exact h.elim
      obtain ⟨s, hs, hsq⟩ := F.exists_ne q
      obtain ⟨X, cX, h, h'⟩ := ho s r
      exact ⟨X, subset_univ _, cX, frame_avoid cX hs hq hsq h (hqX X cX h'), h'⟩

/-- **Two disjoint incidence cycles for any graph** with these properties. -/
theorem two_cores (h2 : ∀ v : V, ∃ F F' : Frame G, F ≠ F' ∧ v ∈ F ∧ v ∈ F')
    (ho : ∀ a b : V, ∃ X, IsCore (tab (rayFrameGraph G)) X ∧ .inl a ∉ X ∧ .inl b ∉ X) (h7 : 7 ≤ (G.cliqueFinset 3).card) :
    ∃ X Y, IsCore (tab (rayFrameGraph G)) X ∧ IsCore (tab (rayFrameGraph G)) Y ∧ Disjoint X Y := by
  by_contra hn
  push Not at hn
  exact (obstructed_of_no_two h2 ho h7 hn).absurd

end graph

/-! ### Systems of rays -/

variable {V : Type} [Fintype V] {x : V → E}

/-- **At least ten bases** (`TenBases.ten_bases`; the text needs nine and proves them with caps; seven are enough). -/
theorem ten_triangles (hx : IsKS x) : 10 ≤ ((orthGraph x).cliqueFinset 3).card := by
  have inj : Function.Injective x := fun a b h => by
    by_contra hab; exact hx.not_parallel a b hab 1 (by rw [one_smul, h])
  have h := TenBases.ten_bases (univ.image x) ⟨fun v hv => by
    obtain ⟨a, -, rfl⟩ := mem_image.1 hv; exact hx.ne_zero a, ?_⟩
  · refine h.trans ((card_le_card fun b hb => ?_).trans (card_image_le (f := Finset.image x)))
    simp only [TenBases.bases, mem_filter, mem_powerset] at hb
    obtain ⟨hs, h3, ho⟩ := hb
    have e : ({v | x v ∈ b} : Finset V).image x = b := by
      ext p; constructor
      · intro hp; obtain ⟨a, ha, rfl⟩ := mem_image.1 hp; simpa using ha
      · intro hp; obtain ⟨a, -, rfl⟩ := mem_image.1 (hs hp); exact mem_image_of_mem x (by simpa using hp)
    refine mem_image.2 ⟨_, mem_cliqueFinset_iff.2 ⟨fun v hv w hw hvw => ?_, ?_⟩, e⟩
    · exact ⟨hvw, ho _ (by simpa using hv) _ (by simpa using hw) fun k => hvw (inj k)⟩
    · exact (card_image_of_injective _ inj).symm.trans ((congrArg card e).trans h3)
  · rintro ⟨f, h1, h2⟩
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := hx.uncolourable {v | f (x v) = true} fun v hv w hw _ o =>
      h1 _ (mem_image_of_mem x (mem_univ v)) _ (mem_image_of_mem x (mem_univ w)) o ⟨hv, hw⟩
    obtain ⟨p, hp, hf⟩ := h2 {x u, x v, x w} (by
      simp only [TenBases.bases, mem_filter, mem_powerset]
      refine ⟨by simp [insert_subset_iff], card_eq_three.2 ⟨_, _, _, inj.ne uv, inj.ne uw, inj.ne vw, rfl⟩, fun p hp q hq hpq => ?_⟩
      simp only [mem_insert, mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first | exact (hpq rfl).elim | assumption | rwa [real_inner_comm])
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    exacts [n1 hf, n2 hf, n3 hf]

/-- In a ray-critical system every ray is in two frames. -/
theorem two_frames (hx : OneCut.RayCritical x) (v : V) : ∃ F F' : Frame (orthGraph x), F ≠ F' ∧ v ∈ F ∧ v ∈ F' := by
  have hc : Critical (orthGraph x) := by
    refine ⟨fun c hc => ?_, hx.needed⟩
    by_contra hn
    push Not at hn
    exact (isKS_iff_not_colourable hx.ks.isRays).1 hx.ks ⟨c, hc, fun t ht => hn t (mem_cliqueFinset_iff.2 ht)⟩
  obtain ⟨a, b, va, vb, ab⟩ := hc.in_triangle v
  obtain ⟨F, hF, -⟩ := exists_frame va
  obtain ⟨u, vu, hu⟩ := leavesFrames_of_critical hx F v hF
  obtain ⟨F', hF', huF'⟩ := exists_frame vu
  exact ⟨F, F', fun e => hu (e ▸ huF'), hF, hF'⟩

/-- **Section 2: two disjoint incidence cycles** in a ray-critical system. -/
theorem two_cores_of_critical (hx : OneCut.RayCritical x) :
    ∃ X Y, IsCore (tab (rayFrameGraph (orthGraph x))) X ∧ IsCore (tab (rayFrameGraph (orthGraph x))) Y ∧ Disjoint X Y :=
  two_cores (two_frames hx) (exists_core_off_two hx.ks.isRays ((isKS_iff_not_colourable hx.ks.isRays).1 hx.ks))
    (by have := ten_triangles hx.ks; omega)

end TwoRings
