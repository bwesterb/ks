import PolePair.System
import PolePair.Table
import QuadrantSwitches.Main
import TenRequired.Main
import TwoRings.Lift

/-!
# An extra pair of rays of multiplicity three at twelve bases (math-model 056u), any number of rays

`Poles.form_of`: sections 1 and 2; `exists_critical`: the reduction to a ray-critical family; `extra_pair_colourable`: the theorem.
The only hypothesis that is not proved in Lean is `PoleSearch` (the search of `poles.py`).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open SevenApart30
open TwoThreefold

namespace PolePair

open Place

variable {V : Type} [Fintype V] {x : V → E} {p : Fin 2 → V}

/-! ### Section 1 -/

/-- **The frame lemma for an extra pair**: every octant is missed by an interior triple. -/
theorem Setup.triples {z : E} {e : Fin 3 → E} (S : Setup x p z e) (h : IsKS x) :
    (∀ q, ∃ t ∈ bases (orthGraph x), ∀ v ∈ t, ∃ q', placeOf x e v = inner q' ∧ q' ≠ q) ∧ 4 ≤ (inner3 (orthGraph x) (placeOf x e)).card := by
  have hB : (bases (orthGraph x)).map up ⊆ bases (orthGraph (add x z)) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
    exact (up_base add_adj).2 hs
  have hF : Finset.univ.image (axes p) ∉ (bases (orthGraph x)).map up := fun ht => by
    obtain ⟨s, hs, e⟩ := Finset.mem_map.1 ht
    exact none_up (t := s) (e ▸ Finset.mem_image.2 ⟨2, Finset.mem_univ _, rfl⟩)
  have hU : GraphUncolourable (orthGraph (add x z)) ((bases (orthGraph x)).map up) := fun c hc => by
    obtain ⟨t, ht, miss⟩ := unc h {v | some v ∈ c} fun v hv w hw a => hc _ hv _ hw ((add_adj v w).2 a)
    exact ⟨up t, Finset.mem_map_of_mem _ ht, up_forall.2 miss⟩
  constructor
  · intro q
    obtain ⟨t, ht, h1⟩ := missed_octant S.placed hB (by convert hF) hU q
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
    exact ⟨s, hs, up_forall.1 h1⟩
  · have := four_triples S.placed hB (by convert hF) hU
    unfold inner3
    rw [← card_up (Q := fun t => ∀ v ∈ t, ∃ q, placeOf x e v = Place.inner q)
      (Q' := fun t => ∀ v ∈ t, ∃ q, placeOf (add x z) e v = Place.inner q) fun t => up_forall]
    convert this

/-- `sᵢ ≥ 1` for a ray in `T - 9` bases. -/
lemma Setup.side_pos {z : E} {e : Fin 3 → E} (S : Setup x p z e) (h : IsKS x) (hn : ¬Together (orthGraph x) (p 0) (p 1))
    (h1 : ∀ i, 1 ≤ mul (orthGraph x) (p i)) (i : Fin 2) (hT : (bases (orthGraph x)).card ≤ mul (orthGraph x) (p i) + 9) :
    1 ≤ (side (orthGraph x) (placeOf x e) p i).card := by
  have P := S.poled
  obtain ⟨j, hij⟩ := exists_ne i
  have hn' : ¬Together (orthGraph x) (p i) (p j) := fun ⟨t, ht, a, b⟩ => hij (P.not_both ht b a)
  obtain ⟨t, ht, h2, h3, v, hv, a⟩ := side_exists h (P.poles' hij.symm) hn' (h1 j) hT
  have no : ∀ k, p k ∉ t := fun k => by
    have : k = i ∨ k = j := by omega
    rcases this with rfl | rfl <;> assumption
  refine Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, no, v, hv, ?_⟩⟩
  rcases (P.axis_adj i v).1 a with ⟨k, -, rfl⟩ | h
  exacts [absurd hv (no k), h]

/-- **The numbers of section 1 for any number `T` of bases and of rays, without criticality**: for an extra pair `a`, `b` of
multiplicities `r`, `s ≥ 1` one has `r + s + 4 ≤ T`, one more if `r ≥ T - 9`, and one more if `s ≥ T - 9`. -/
theorem extra_total (h : IsKS x) (o : (orthGraph x).Adj (p 0) (p 1)) (hn : ¬Together (orthGraph x) (p 0) (p 1))
    (h1 : ∀ i, 1 ≤ mul (orthGraph x) (p i)) :
    mul (orthGraph x) (p 0) + mul (orthGraph x) (p 1) + 4 + (if (bases (orthGraph x)).card ≤ mul (orthGraph x) (p 0) + 9 then 1 else 0) +
      (if (bases (orthGraph x)).card ≤ mul (orthGraph x) (p 1) + 9 then 1 else 0) ≤ (bases (orthGraph x)).card := by
  obtain ⟨z, e, S⟩ := exists_setup h o hn
  have c := S.poled.split
  have c4 := (S.triples h).2
  have s0 := S.side_pos h hn h1 0
  have s1 := S.side_pos h hn h1 1
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at c
  split_ifs with a b b <;> simp only [a, b, true_implies] at s0 s1 <;> omega

namespace Poles
variable (h : Poles x p)
include h

lemma crit : Critical (orthGraph x) := ⟨bases_clique (G := orthGraph x) ▸ unc h.ks, h.critical⟩

lemma one_le (v : V) : 1 ≤ mul (orthGraph x) v := by
  obtain ⟨a, b, h1, h2, h3⟩ := h.crit.in_triangle v
  exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨triangle h1 h2 h3, by simp⟩⟩

variable {z : E} {e : Fin 3 → E} (S : Setup x p z e)
include S

/-- **Section 1**: one side in `H₁`, one in `H₂`, four interior triples, and no ray in the third plane. -/
theorem section_one : (∀ i, (side (orthGraph x) (placeOf x e) p i).card = 1) ∧ (inner3 (orthGraph x) (placeOf x e)).card = 4 ∧
    ∀ v s, placeOf x e v ≠ plane 2 s := by
  have P := S.poled
  have c := P.split
  have c4 := (S.triples h.ks).2
  have s0 := S.side_pos h.ks h.apart (fun i => h.one_le _) 0 (by rw [h.twelve, h.three])
  have s1 := S.side_pos h.ks h.apart (fun i => h.one_le _) 1 (by rw [h.twelve, h.three])
  rw [Fin.sum_univ_two, Fin.sum_univ_two, h.three, h.three, h.twelve] at c
  refine ⟨fun i => ?_, by omega, fun v s hv => ?_⟩
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> omega
  · obtain ⟨t, ht⟩ := Finset.card_pos.1 (h.one_le v)
    obtain ⟨tb, vt⟩ := Finset.mem_filter.1 ht
    have : 0 < (third3 (orthGraph x) (placeOf x e)).card := Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨tb, v, vt, s, hv⟩⟩
    omega

/-- Five bases are untouched by each pole. -/
lemma five_free (i : Fin 2) : (free (orthGraph x) (p i)).card = 5 := by
  have c := S.poled.free_split i
  rw [Fin.sum_univ_two, h.three, h.three, h.twelve, (h.section_one S).1 i] at c
  omega

/-- The missing axis is joined to the poles only. -/
lemma ext : Ext (orthGraph x) p (orthGraph (add x z)) := by
  refine ⟨add_adj, fun v => (S.new_adj v).trans ⟨fun h' => h'.resolve_right fun ⟨s, hs⟩ => (h.section_one S).2.2 v s hs, Or.inl⟩, h.extra, S.poled.apart⟩

/-- **051l at a pole**: the bounds for the groups. -/
theorem five (i : Fin 2) : Five (orthGraph x) (placeOf x e) p i := by
  have H := h.ext S
  have P := S.poled
  have hx' := ks_rays S.ks
  have ax : axes p i.castSucc = some (p i) := by fin_cases i <;> rfl
  have fu : free (orthGraph (add x z)) (axes p i.castSucc) = (free (orthGraph x) (p i)).map up := by
    rw [ax]; exact free_up add_adj ((H.new _).2 ⟨i, rfl⟩).symm
  have f5 := h.five_free S i
  have f5' : (free (orthGraph (add x z)) (axes p i.castSucc)).card = 5 := by rw [fu, Finset.card_map, f5]
  have G := groups_of hx' S.he S.line S.ks i.castSucc f5'.ge
  have we : ∀ a b q, weight (orthGraph (add x z)) (placeOf (add x z) e) (axes p i.castSucc) (some a) (some b) q =
      weight (orthGraph x) (placeOf x e) (p i) a b q := fun a b q => by
    unfold weight
    rw [fu]
    refine card_up fun t => ?_
    rw [up_exists]
    exact exists_congr fun v => and_congr_right' (and_congr_right' (or_congr (add_adj _ _) (add_adj _ _)))
  refine ⟨fun g hg => ?_, fun g g' s s' h1 h2 a => ?_, fun g g' s s' h1 h2 a q => ?_, fun g g' s s' h1 h2 a q q' e1 e2 => ?_, fun v => ?_⟩
  · have := G.unpaired (some g) ⟨hg.1, fun g' s a => by
      rcases g' with _ | g'
      · intro hs
        have e2 := (S.placed.axis_iff 2 none).2 rfl
        rw [hs] at e2; cases e2
      · exact hg.2 g' s ((add_adj _ _).1 a)⟩
    rw [f5', fu, card_up (Q := fun t => ∃ v ∈ t, (orthGraph x).Adj g v) fun t => by
      rw [up_exists]; exact exists_congr fun v => and_congr_right' (add_adj _ _)] at this
    omega
  · have := G.total (some g) (some g') s s' h1 h2 ((add_adj _ _).2 a)
    rw [f5'] at this
    simpa only [we] using this
  · have := G.each (some g) (some g') s s' h1 h2 ((add_adj _ _).2 a) q
    rw [f5', we] at this; omega
  · have := G.one (some g) (some g') s s' h1 h2 ((add_adj _ _).2 a) q q'
    rw [f5', we, we, e1, e2] at this
    exact this rfl rfl
  · have := QuadrantSwitches.five_untouched (x := x) (v := p i) ⟨h.ks.ne_zero, h.ks.not_parallel⟩ (QuadrantSwitches.ks_cannotBeZero h.ks _).2
      (by rw [← f5]; congr 1; ext t
          rw [QuadrantSwitches.mem_untouched, mem_free]
          exact and_congr Iff.rfl (forall₂_congr fun v hv => not_congr ⟨fun o => ⟨by rintro rfl; exact h.ks.ne_zero _ (inner_self_eq_zero.1 o), o⟩, fun o => o.2⟩))
    refine le_trans (le_of_eq ?_) (this.2.1 v)
    unfold QuadrantSwitches.mult
    congr 1; ext t
    rw [Finset.mem_filter, Finset.mem_filter, QuadrantSwitches.mem_untouched, mem_free]
    exact and_congr_left' (and_congr Iff.rfl (forall₂_congr fun v hv => not_congr
      ⟨fun o => o.2, fun o => ⟨by rintro rfl; exact h.ks.ne_zero _ (inner_self_eq_zero.1 o), o⟩⟩))

/-- **At least twelve interior rays**: the five bases untouched by `p 0` have thirteen rays (051l), one of them the normal of the side in `H₂`. -/
theorem twelve_inner : 12 ≤ (Finset.univ.filter fun v => ∃ q, placeOf x e v = inner q).card := by
  have P := S.poled
  have fe : QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) (x (p 0)) = free (orthGraph x) (p 0) := by
    ext t
    rw [QuadrantSwitches.mem_untouched, mem_free]
    exact and_congr Iff.rfl (forall₂_congr fun v hv => not_congr ⟨fun o => ⟨by rintro rfl; exact h.ks.ne_zero _ (inner_self_eq_zero.1 o), o⟩, fun o => o.2⟩)
  have t13 := (QuadrantSwitches.five_untouched (x := x) (v := p 0) ⟨h.ks.ne_zero, h.ks.not_parallel⟩ (QuadrantSwitches.ks_cannotBeZero h.ks _).2
    (by rw [fe, h.five_free S])).1
  obtain ⟨t₁, ht₁⟩ := Finset.card_eq_one.1 ((h.section_one S).1 1)
  have m₁ : t₁ ∈ side (orthGraph x) (placeOf x e) p 1 := by rw [ht₁]; simp
  have c1 : (t₁.filter fun v => ∃ s, placeOf x e v = plane 1 s).card ≤ 1 := Finset.card_le_one.2 fun v hv w hw => by
    obtain ⟨v1, s, hs⟩ := Finset.mem_filter.1 hv
    obtain ⟨w1, s', hs'⟩ := Finset.mem_filter.1 hw
    exact P.one_normal m₁ v1 w1 hs hs'
  have sub : QuadrantSwitches.usedRays x (QuadrantSwitches.allBases x) (x (p 0)) ⊆
      (Finset.univ.filter fun v => ∃ q, placeOf x e v = inner q) ∪ t₁.filter fun v => ∃ s, placeOf x e v = plane 1 s := by
    intro v hv
    unfold QuadrantSwitches.usedRays at hv
    rw [fe] at hv
    obtain ⟨t, ht, hv⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨tb, free⟩ := mem_free.1 ht
    have hv : v ∈ t := hv
    have no : ∀ i, p i ∉ t := fun i hi => by
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · obtain ⟨y, hy, a⟩ := (mem_touched.1 (touched_of_mem tb hi)).2
        exact free y hy a
      · exact free _ hi P.poles
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hp : placeOf x e v with j | ⟨j, s⟩ | q
    · exfalso
      induction j using Fin.lastCases with
      | last => exact P.no_axis v hp
      | cast j => exact no j ((P.axis_iff _ _).1 hp ▸ hv)
    · right
      have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact absurd (P.of_plane (i := 0) hp) (free v hv)
      · have : t ∈ side (orthGraph x) (placeOf x e) p 1 := Finset.mem_filter.2 ⟨tb, no, v, hv, s, hp⟩
        rw [ht₁, Finset.mem_singleton] at this
        exact ⟨this ▸ hv, s, rfl⟩
      · exact absurd hp ((h.section_one S).2.2 v s)
    · exact Or.inl ⟨Finset.mem_univ _, q, rfl⟩
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

/-- **Section 2, the extra neighbour of an unpaired normal besides its axis.** -/
theorem normal (i : Fin 3) (g : V) (hg : Unpaired (orthGraph x) (placeOf x e) i g) :
    ∃ w q, placeOf x e w = inner q ∧ (orthGraph x).Adj g w ∧ ¬Together (orthGraph x) g w := by
  have H := h.ext S
  have P := S.poled
  induction i using Fin.lastCases with
  | last => obtain ⟨⟨s, hs⟩, -⟩ := hg; exact absurd hs ((h.section_one S).2.2 g s)
  | cast i =>
  obtain ⟨j, hij⟩ := exists_ne i
  have ax : axes p j.castSucc = some (p j) := by fin_cases j <;> rfl
  have gp : ∀ k, g ≠ p k := by
    rintro k rfl
    obtain ⟨⟨s, hs⟩, -⟩ := hg
    rw [P.axis_place] at hs; cases hs
  have m1 : mul (orthGraph (add x z)) (some g) = 1 := by
    rw [H.mul_other gp, P.lonely_mul ((h.section_one S).1 i) hg (h.one_le g)]
  obtain ⟨w, q, h1, h2, h3⟩ := normal_extra S.ks S.he S.line (a := j.castSucc) (by rw [ax, H.card_bases, H.mul_pole, h.twelve, h.three])
    (i := i.castSucc) (fun e => hij (Fin.castSucc_injective _ e)) (v := some g) ⟨hg.1, fun g' s a => by
      rcases g' with _ | g'
      · intro hs
        have e2 := (S.placed.axis_iff 2 none).2 rfl
        rw [hs] at e2; cases e2
      · exact hg.2 g' s ((add_adj _ _).1 a)⟩ m1.ge (Or.inl m1)
  rcases w with _ | w
  · have e2 := (S.placed.axis_iff 2 none).2 rfl
    rw [h1] at e2; cases e2
  · exact ⟨w, q, h1, (add_adj _ _).1 h2, fun t => h3 ((H.together gp).2 t)⟩

/-- **Sections 1 and 2**: the family gives a form. -/
theorem form_of : Form (orthGraph x) (placeOf x e) p (logOf x e) := by
  obtain ⟨s1, -, s3⟩ := h.section_one S
  refine ⟨S.poled, unc h.ks, h.twelve, h.three, fun v => ⟨h.one_le v, ?_⟩, s3, s1, (S.triples h.ks).1, h.twelve_inner S, h.five S,
    fun v => private_extra h.critical h.ks, h.normal S, fun v => ?_, fun v w hvw hn => ?_⟩
  · have := mul_bound h.ks v; rw [h.twelve] at this; omega
  · have := load_bound4 h.ks v; rw [h.twelve] at this; omega
  · have := pair_load_bound h.ks hvw hn; rw [h.twelve] at this; omega

omit S in
/-- **No ray-critical family with twelve bases has an extra pair of rays of multiplicity three.** -/
theorem false_of_search (H : PoleSearch) : False := by
  obtain ⟨z, e, S⟩ := exists_setup h.ks h.extra h.apart
  exact H _ _ _ _ (h.form_of S)

end Poles

/-! ### The reduction to a ray-critical family -/

lemma mul_eq {W : Type} [Fintype W] [DecidableEq W] (G : SimpleGraph W) (v : W) : mul G v = ((bases G).filter fun t => v ∈ t).card := by
  unfold mul times; congr

/-- **036 and 027c**: an uncolourable family with at most twelve bases and an extra pair of rays, each in at least three bases,
contains a ray-critical one with the same extra pair and all bases; there are exactly twelve, and both multiplicities are three. -/
theorem exists_poles (h : IsKS x) (h12 : (bases (orthGraph x)).card ≤ 12) (h3 : ∀ i, 3 ≤ mul (orthGraph x) (p i))
    (o : (orthGraph x).Adj (p 0) (p 1)) (hn : ¬Together (orthGraph x) (p 0) (p 1)) :
    ∃ (S : Finset V) (p' : Fin 2 → S), (∀ i, (p' i : V) = p i) ∧ Poles (fun v : S => x v) p' := by
  obtain ⟨S, hS⟩ := TwoRings.exists_critical_sub h
  let j : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have adj : ∀ v w : S, (orthGraph fun v : S => x v).Adj v w ↔ (orthGraph x).Adj v w := fun v w => by
    simp only [orthGraph_adj, ne_eq, Subtype.ext_iff]
  have jb : ∀ t, t ∈ bases (orthGraph fun v : S => x v) ↔ t.map j ∈ bases (orthGraph x) := fun t => by
    rw [mem_bases, mem_bases, Finset.card_map]
    refine and_congr_left' ?_
    simp only [Finset.forall_mem_map]
    exact forall₂_congr fun v _ => forall₂_congr fun w _ => by rw [adj, ne_eq, Subtype.ext_iff]; rfl
  -- the bases of the smaller family
  have sub : (bases (orthGraph fun v : S => x v)).image (fun t => t.map j) ⊆ bases (orthGraph x) := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht; exact (jb s).1 hs
  have inj : Function.Injective fun t : Finset S => t.map j := Finset.map_injective j
  have card : ((bases (orthGraph fun v : S => x v)).image fun t => t.map j).card = (bases (orthGraph fun v : S => x v)).card :=
    Finset.card_image_of_injective _ inj
  have e11 : 11 ≤ (bases (orthGraph fun v : S => x v)).card := by
    have := TenRequired.eleven_bases _ hS.ks
    rw [bases_clique (G := orthGraph fun v : S => x v)]; convert this
  -- at most one base is lost
  have lost : (bases (orthGraph x) \ (bases (orthGraph fun v : S => x v)).image fun t => t.map j).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset sub, card]; omega
  -- a ray that is in three bases of the smaller family forces all twelve
  have full : 12 ≤ (bases (orthGraph fun v : S => x v)).card := by
    -- some pole is in no lost base
    obtain ⟨i, hi⟩ : ∃ i, ∀ t ∈ bases (orthGraph x), p i ∈ t → t ∈ (bases (orthGraph fun v : S => x v)).image fun t => t.map j := by
      by_contra hc
      push Not at hc
      obtain ⟨t0, a0, b0, c0⟩ := hc 0
      obtain ⟨t1, a1, b1, c1⟩ := hc 1
      have := Finset.card_le_one.1 lost t0 (Finset.mem_sdiff.2 ⟨a0, c0⟩) t1 (Finset.mem_sdiff.2 ⟨a1, c1⟩)
      exact hn ⟨t0, a0, b0, this ▸ b1⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (h3 i) : 0 < mul (orthGraph x) (p i))
    obtain ⟨tb, it⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hi t tb it)
    obtain ⟨v, -, hv⟩ := Finset.mem_map.1 it
    have b := mul_bound hS.ks v
    have : mul (orthGraph x) (p i) ≤ mul (orthGraph fun v : S => x v) v := by
      rw [mul_eq, mul_eq, ← Finset.card_image_of_injective _ inj]
      refine Finset.card_le_card fun t ht => ?_
      obtain ⟨tb, it⟩ := Finset.mem_filter.1 ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (hi t tb it)
      refine Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hs, ?_⟩, rfl⟩
      rw [← hv] at it
      exact (Finset.mem_map' j).1 it
    have := h3 i
    omega
  have eq : (bases (orthGraph fun v : S => x v)).image (fun t => t.map j) = bases (orthGraph x) :=
    Finset.eq_of_subset_of_card_le sub (by rw [card]; omega)
  have memS : ∀ i, p i ∈ S := fun i => by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (h3 i) : 0 < mul (orthGraph x) (p i))
    obtain ⟨tb, it⟩ := Finset.mem_filter.1 ht
    rw [← eq] at tb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 tb
    obtain ⟨v, -, hv⟩ := Finset.mem_map.1 it
    exact hv ▸ v.2
  have m : ∀ i, 3 ≤ mul (orthGraph fun v : S => x v) ⟨p i, memS i⟩ := fun i => by
    refine (h3 i).trans ?_
    rw [mul_eq, mul_eq, ← Finset.card_image_of_injective _ inj]
    refine Finset.card_le_card fun t ht => ?_
    obtain ⟨tb, it⟩ := Finset.mem_filter.1 ht
    rw [← eq] at tb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 tb
    exact Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hs, (Finset.mem_map' j (a := ⟨p i, memS i⟩)).1 it⟩, rfl⟩
  have le := Finset.card_le_card sub
  rw [card] at le
  refine ⟨S, fun i => ⟨p i, memS i⟩, fun i => rfl, hS.ks, hS.needed, by omega, fun i => ?_, (adj _ _).2 o, ?_⟩
  · have := mul_bound hS.ks ⟨p i, memS i⟩
    have := m i
    omega
  · rintro ⟨t, ht, a, b⟩
    exact hn ⟨t.map j, (jb t).1 ht, (Finset.mem_map' j (a := ⟨p 0, memS 0⟩)).2 a, (Finset.mem_map' j (a := ⟨p 1, memS 1⟩)).2 b⟩

/-- **056u, slightly more general**: different rays with at most twelve bases, two of them perpendicular, in no common base, and each in at
least three bases: there is a colouring.  Any number of rays. -/
theorem extra_pair_colourable' (H : PoleSearch) (hx : Cutting.IsRays x) (h12 : (bases (orthGraph x)).card ≤ 12) {a b : V}
    (ha : 3 ≤ mul (orthGraph x) a) (hb : 3 ≤ mul (orthGraph x) b) (o : ⟪x a, x b⟫_ℝ = 0) (hn : ¬Together (orthGraph x) a b) :
    ∃ c, Colours x c := by
  by_contra hc
  have ks : IsKS x := by
    refine ⟨hx.ne_zero, hx.not_parallel, fun c hci => ?_⟩
    by_contra hno
    push Not at hno
    refine hc ⟨c, hci, fun t ht => ?_⟩
    obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 ht).2
    have adj := (mem_bases.1 ht).1
    have a1 := (adj u (by simp) v (by simp) uv).2
    have a2 := (adj u (by simp) w (by simp) uw).2
    have a3 := (adj v (by simp) w (by simp) vw).2
    obtain ⟨y, hy, hyc⟩ : ∃ y ∈ ({u, v, w} : Finset V), y ∈ c := by
      by_contra hm
      push Not at hm
      exact hm w (by simp) (hno u v w uv uw vw a1 a2 a3 (hm u (by simp)) (hm v (by simp)))
    exact ⟨y, ⟨hy, hyc⟩, fun y' ⟨h1, h2⟩ => by
      by_contra hne
      exact hci y' h2 y hyc hne (adj y' h1 y hy hne).2⟩
  have ab : a ≠ b := by rintro rfl; exact hx.ne_zero a (inner_self_eq_zero.1 o)
  obtain ⟨S, p', -, P⟩ := exists_poles (p := ![a, b]) ks h12 (fun i => by fin_cases i; exacts [ha, hb]) ⟨ab, o⟩ hn
  exact P.false_of_search H

/-- **The theorem of 056u.**  A family of different real rays with exactly twelve bases (all right angles and all bases count), in which two
rays of multiplicity three are perpendicular and in no common base, has a colouring.  There is no bound on the number of rays. -/
theorem extra_pair_colourable (H : PoleSearch) (hx : Cutting.IsRays x) (h12 : (bases (orthGraph x)).card = 12) {a b : V}
    (ha : mul (orthGraph x) a = 3) (hb : mul (orthGraph x) b = 3) (o : ⟪x a, x b⟫_ℝ = 0) (hn : ¬Together (orthGraph x) a b) :
    ∃ c, Colours x c :=
  extra_pair_colourable' H hx h12.le ha.ge hb.ge o hn

end PolePair
