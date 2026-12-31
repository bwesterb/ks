import TwoHighStars.Statement
import PolePair.Main

/-!
# Any orthonormal frame of a system (math-model 056v, sections 1 and 6)

The axes need not be rays.  The axes that are missing are added to the family (`Full`); the larger family is again a system, and the
results of `TwoThreefold` (047d, 051l) and `PolePair` (frame lemma) for frames of rays apply to it.

* `geo`: the conditions `Geo` for the family itself;
* `groups`: 051l, if five bases are untouched by the axis;
* `words`, `four_triples`: the frame lemma, if some axis is missing.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open SevenApart30
open TwoThreefold

namespace TwoHighStars

open Place

variable {V : Type} [Fintype V] {x : V → E} {e : Fin 3 → E}

/-- The numbers of the axes that are on no ray. -/
abbrev Miss (x : V → E) (e : Fin 3 → E) : Type := {i : Fin 3 // ∀ v, ¬OnLine x (e i) v}

/-- The family with the missing axes. -/
def Full (x : V → E) (e : Fin 3 → E) : V ⊕ Miss x e → E := Sum.elim x fun i => e i.1

/-- The axes as members of the larger family. -/
noncomputable def ax (x : V → E) (e : Fin 3 → E) (i : Fin 3) : V ⊕ Miss x e :=
  if h : ∃ v, OnLine x (e i) v then Sum.inl h.choose else Sum.inr ⟨i, fun v hv => h ⟨v, hv⟩⟩

lemma ax_line (i : Fin 3) : OnLine (Full x e) (e i) (ax x e i) := by
  unfold ax
  split_ifs with h
  · exact h.choose_spec
  · exact ⟨1, (one_smul _ _).symm⟩

lemma ax_inr (j : Miss x e) : ax x e j.1 = Sum.inr j := by
  unfold ax
  split_ifs with h
  · exact absurd h.choose_spec (j.2 _)
  · rfl

omit [Fintype V] in
lemma full_adj (v w : V) : (orthGraph (Full x e)).Adj (Sum.inl v) (Sum.inl w) ↔ (orthGraph x).Adj v w := by
  simp only [orthGraph_adj, ne_eq, Sum.inl.injEq, Full, Sum.elim_inl]

theorem full_ks (h : IsKS x) (he : Orthonormal ℝ e) : IsKS (Full x e) := by
  refine ⟨fun v => ?_, fun v w hvw r => ?_, fun c hc => ?_⟩
  · rcases v with v | i
    exacts [h.ne_zero v, he.ne_zero i.1]
  · rcases v with v | i <;> rcases w with w | j
    · exact h.not_parallel v w (fun e => hvw (by rw [e])) r
    · intro q
      change e j.1 = r • x v at q
      have r0 : r ≠ 0 := by rintro rfl; exact he.ne_zero j.1 (by rw [q, zero_smul])
      exact j.2 v ⟨r⁻¹, by rw [q, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩
    · exact fun q => i.2 w ⟨r, q⟩
    · intro q
      change e j.1 = r • e i.1 at q
      have hij : j.1 ≠ i.1 := fun q => hvw (by rw [Subtype.ext q])
      have a : ⟪e j.1, e i.1⟫_ℝ = 0 := he.2 hij
      have b := he.1 j.1
      rw [q, real_inner_smul_left, real_inner_self_eq_norm_sq, he.1 i.1] at a
      have : r = 0 := by simpa using a
      rw [q, this, zero_smul, norm_zero] at b
      exact zero_ne_one b
  · obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.uncolourable {v | Sum.inl v ∈ c}
      fun v hv w hw hvw => hc _ hv _ hw fun e => hvw (Sum.inl.inj e)
    exact ⟨Sum.inl u, Sum.inl v, Sum.inl w, by simpa using h1, by simpa using h2, by simpa using h3, h4, h5, h6, h7, h8, h9⟩

theorem full_placed (h : IsKS x) (he : Orthonormal ℝ e) :
    Placed (orthGraph (Full x e)) (placeOf (Full x e) e) (ax x e) (logOf (Full x e) e) :=
  placed_of (ks_rays (full_ks h he)) he ax_line

/-- A ray is an axis iff it is at this place. -/
lemma inl_ax (h : IsKS x) (he : Orthonormal ℝ e) (i : Fin 3) (v : V) : placeOf x e v = axis i ↔ Sum.inl v = ax x e i :=
  (full_placed h he).axis_iff i (Sum.inl v)

/-- **All conditions of `Geo` hold for every system and every orthonormal frame.** -/
theorem geo (h : IsKS x) (he : Orthonormal ℝ e) : Geo (orthGraph x) (placeOf x e) (logOf x e) := by
  have P := full_placed h he
  have G : ∀ {v w}, (orthGraph (Full x e)).Adj (Sum.inl v) (Sum.inl w) ↔ (orthGraph x).Adj v w := fun {v w} => full_adj v w
  have ne : ∀ {v w : V}, v ≠ w → (Sum.inl v : V ⊕ Miss x e) ≠ Sum.inl w := fun h e => h (Sum.inl.inj e)
  refine ⟨fun a b c d ac bd h1 h2 h3 h4 => P.square _ _ _ _ (ne ac) (ne bd) (G.2 h1) (G.2 h2) (G.2 h3) (G.2 h4),
    fun i v w hv hw => Sum.inl.inj (((inl_ax h he i v).1 hv).trans ((inl_ax h he i w).1 hw).symm),
    fun i a ha v => ?_, fun v w i j s s' h => P.plane_adj (Sum.inl v) (Sum.inl w) i j s s' (G.2 h),
    fun h u i s q a => P.normal_adj (Sum.inl h) (Sum.inl u) i s q (G.2 a),
    fun u v q q' a => P.inner_adj (Sum.inl u) (Sum.inl v) q q' (G.2 a), fun u => P.sum_zero (Sum.inl u),
    fun u v q q' i a => P.edge (Sum.inl u) (Sum.inl v) q q' i (G.2 a),
    fun u v u' v' q q' r r' i a h1 h2 h3 a' => P.order (Sum.inl u) (Sum.inl v) (Sum.inl u') (Sum.inl v') q q' r r' i (G.2 a) h1 h2 h3 (G.2 a'),
    fun h u v i s q q' h1 h2 h3 a a' => P.same (Sum.inl h) (Sum.inl u) (Sum.inl v) i s q q' h1 h2 h3 (G.2 a) (G.2 a'),
    fun h h' u v i s s' q q' h1 h2 h3 h4 a a' a'' =>
      P.opposite (Sum.inl h) (Sum.inl h') (Sum.inl u) (Sum.inl v) i s s' q q' h1 h2 h3 h4 (G.2 a) (G.2 a') (G.2 a'')⟩
  have := P.axis_adj i (Sum.inl v)
  rw [← (inl_ax h he i a).1 ha, G] at this
  rw [this]
  exact or_congr (exists_congr fun j => and_congr_right' (inl_ax h he j v).symm) Iff.rfl

/-! ### Bases of the larger family -/

/-- A set of old rays. -/
def up (M : Type) : Finset V ↪ Finset (V ⊕ M) := (Finset.mapEmbedding Function.Embedding.inl).toEmbedding

section
variable {M : Type}
omit [Fintype V]
lemma mem_up {t : Finset V} {v : V} : Sum.inl v ∈ up M t ↔ v ∈ t := by simp [up]
lemma inr_up {t : Finset V} {i : M} : Sum.inr i ∉ up M t := by simp [up]
lemma up_forall {t : Finset V} {Q : V ⊕ M → Prop} : (∀ v ∈ up M t, Q v) ↔ ∀ v ∈ t, Q (Sum.inl v) := by simp [up]
lemma up_exists {t : Finset V} {Q : V ⊕ M → Prop} : (∃ v ∈ up M t, Q v) ↔ ∃ v ∈ t, Q (Sum.inl v) := by simp [up]
lemma up_card {t : Finset V} : (up M t).card = t.card := by simp [up]
end

lemma up_base {t : Finset V} : up _ t ∈ bases (orthGraph (Full x e)) ↔ t ∈ bases (orthGraph x) := by
  rw [mem_bases, mem_bases, up_forall, up_card]
  simp only [up_forall, full_adj, ne_eq, Sum.inl.injEq]

lemma exists_up {t : Finset (V ⊕ Miss x e)} (ht : t ∈ bases (orthGraph (Full x e))) (hn : ∀ i, Sum.inr i ∉ t) :
    ∃ s ∈ bases (orthGraph x), up _ s = t := by
  have : up _ (Finset.univ.filter fun v => (Sum.inl v : V ⊕ Miss x e) ∈ t) = t := by
    ext v
    rcases v with v | i
    · simp [mem_up]
    · simp [inr_up, hn]
  exact ⟨_, up_base.1 (this.symm ▸ ht), this⟩

omit [Fintype V] in
lemma card_up {M : Type} {A : Finset (Finset V)} {Q : Finset V → Prop} {Q' : Finset (V ⊕ M) → Prop} [DecidablePred Q] [DecidablePred Q']
    (h : ∀ t, Q' (up M t) ↔ Q t) : ((A.map (up M)).filter Q').card = (A.filter Q).card := by
  rw [Finset.filter_map, Finset.card_map]; congr 1; ext t; simp [h]

/-- The bases untouched by an axis are the same in both families. -/
lemma free_ax (h : IsKS x) (he : Orthonormal ℝ e) (i : Fin 3) :
    free (orthGraph (Full x e)) (ax x e i) = (untouched (orthGraph x) (placeOf x e) i).map (up _) := by
  have P := full_placed h he
  -- a base that meets an axis is touched by the axis `i`
  have key : ∀ {t}, t ∈ free (orthGraph (Full x e)) (ax x e i) → ∀ j, ax x e j ∉ t := fun {t} ht j hj => by
    obtain ⟨tb, ht⟩ := mem_free.1 ht
    by_cases hij : j = i
    · subst hij
      obtain ⟨y, hy, h3⟩ := (mem_touched.1 (touched_of_mem tb hj)).2
      exact ht y hy h3
    · exact ht _ hj ((P.axis_adj i _).2 (Or.inl ⟨j, hij, rfl⟩))
  ext t
  rw [Finset.mem_map]
  constructor
  · intro ht
    obtain ⟨tb, free⟩ := mem_free.1 ht
    obtain ⟨s, hs, rfl⟩ := exists_up tb fun j hj => key ht j.1 (by rw [ax_inr]; exact hj)
    refine ⟨s, Finset.mem_filter.2 ⟨hs, fun v hv => ⟨fun j hj => key ht j ((inl_ax h he j v).1 hj ▸ mem_up.2 hv), fun s' hs' => ?_⟩⟩, rfl⟩
    exact free _ (mem_up.2 hv) ((P.axis_adj i _).2 (Or.inr ⟨s', hs'⟩))
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
    refine mem_free.2 ⟨up_base.2 h1, up_forall.2 fun v hv a => ?_⟩
    rcases (P.axis_adj i _).1 a with ⟨j, -, hj⟩ | ⟨s', hs'⟩
    · exact (h2 v hv).1 j ((inl_ax h he j v).2 hj)
    · exact (h2 v hv).2 s' hs'

/-- **051l for the groups in the plane `i`**, for any orthonormal frame, if at least five bases are untouched. -/
theorem groups (h : IsKS x) (he : Orthonormal ℝ e) (i : Fin 3) (h5 : 5 ≤ (untouched (orthGraph x) (placeOf x e) i).card) :
    Groups (orthGraph x) (placeOf x e) i (untouched (orthGraph x) (placeOf x e) i).card := by
  have fu := free_ax h he i
  have fc : (free (orthGraph (Full x e)) (ax x e i)).card = (untouched (orthGraph x) (placeOf x e) i).card := by rw [fu, Finset.card_map]
  have ks := full_ks h he
  have G := groups_of (ks_rays ks) he ax_line ks i (by rw [fc]; exact h5)
  have we : ∀ a b q, TwoThreefold.weight (orthGraph (Full x e)) (placeOf (Full x e) e) (ax x e i) (Sum.inl a) (Sum.inl b) q =
      weight (orthGraph x) (placeOf x e) i a b q := fun a b q => by
    unfold TwoThreefold.weight weight
    rw [fu]
    refine card_up fun t => ?_
    rw [up_exists]
    exact exists_congr fun v => and_congr_right' (and_congr_right' (or_congr (full_adj _ _) (full_adj _ _)))
  refine ⟨fun g hg => ?_, fun g g' s s' h1 h2 a => ?_, fun g g' s s' h1 h2 a q => ?_, fun g g' s s' h1 h2 a _ q q' e1 e2 => ?_⟩
  · have := G.unpaired (Sum.inl g) ⟨hg.1, fun g' s a => by
      rcases g' with g' | j
      · exact hg.2 g' s ((full_adj _ _).1 a)
      · intro hs
        have e2 := ((full_placed h he).axis_iff j.1 (Sum.inr j)).2 (ax_inr j).symm
        rw [hs] at e2; cases e2⟩
    rw [fc, fu, card_up (Q := fun t => ∃ v ∈ t, (orthGraph x).Adj g v) fun t => by
      rw [up_exists]; exact exists_congr fun v => and_congr_right' (full_adj _ _)] at this
    exact this
  · have := G.total (Sum.inl g) (Sum.inl g') s s' h1 h2 ((full_adj _ _).2 a)
    rw [fc] at this
    simpa only [we] using this
  · have := G.each (Sum.inl g) (Sum.inl g') s s' h1 h2 ((full_adj _ _).2 a) q
    rwa [fc, we] at this
  · have := G.one (Sum.inl g) (Sum.inl g') s s' h1 h2 ((full_adj _ _).2 a) q q'
    rw [fc, we, we] at this
    exact this e1 e2

/-! ### The frame lemma -/

section
variable (h : IsKS x) (he : Orthonormal ℝ e) (hm : ∃ i, ∀ v, placeOf x e v ≠ axis i)
include h he hm

lemma frame_missing : Finset.univ.image (ax x e) ∉ (bases (orthGraph x)).map (up (Miss x e)) := fun ht => by
  obtain ⟨s, -, hs⟩ := Finset.mem_map.1 ht
  obtain ⟨i, hi⟩ := hm
  have : ax x e i ∈ up (Miss x e) s := by
    rw [hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  rcases q : ax x e i with v | j
  · exact hi v ((inl_ax h he i v).2 q.symm)
  · rw [q] at this; exact inr_up this

omit h he hm in
lemma old_sub : (bases (orthGraph x)).map (up (Miss x e)) ⊆ bases (orthGraph (Full x e)) := fun t ht => by
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht; exact up_base.2 hs

omit he hm in
lemma old_unc : GraphUncolourable (orthGraph (Full x e)) ((bases (orthGraph x)).map (up (Miss x e))) := fun c hc => by
  obtain ⟨t, ht, miss⟩ := unc h {v | Sum.inl v ∈ c} fun v hv w hw a => hc _ hv _ hw ((full_adj v w).2 a)
  exact ⟨up _ t, Finset.mem_map_of_mem _ ht, up_forall.2 miss⟩

/-- **The frame lemma**: if some axis is no ray, every octant is missed by an interior triple. -/
theorem words (q : Fin 4) : ∃ t ∈ bases (orthGraph x), ∀ v ∈ t, ∃ q', placeOf x e v = inner q' ∧ q' ≠ q := by
  obtain ⟨t, ht, h1⟩ := PolePair.missed_octant (full_placed h he) old_sub (by convert frame_missing h he hm) (old_unc h) q
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
  exact ⟨s, hs, up_forall.1 h1⟩

/-- **At least four bases are interior triples**, if some axis is no ray. -/
theorem four_triples : 4 ≤ (triples (orthGraph x) (placeOf x e)).card := by
  have := PolePair.four_triples (full_placed h he) old_sub (by convert frame_missing h he hm) (old_unc h)
  unfold triples
  rw [← card_up (Q := fun t => ∀ v ∈ t, ∃ q, placeOf x e v = Place.inner q)
    (Q' := fun t => ∀ v ∈ t, ∃ q, placeOf (Full x e) e v = Place.inner q) fun t => up_forall]
  convert this

end
end TwoHighStars
