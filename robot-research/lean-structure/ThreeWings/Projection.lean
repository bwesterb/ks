import ThreeWings.Statement
import TwoHighStars.Pair
import CommonMate.Main

/-!
# Three facts of 051l at a frame of rays (math-model 056ad, section 2)

* `spread`: two octant weights of a perpendicular pair of plane rays differ by at most `t - 4`;
* `axes_bound`: the two other axes are a pair of the projection too; its four weights are the numbers of signed sides;
* `five_twice`: five untouched bases contain at most two rays twice.
Only `IsKS` is used; the numbers of rays and bases are arbitrary.
-/

set_option linter.unusedSectionVars false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult
open TwelveInterior hiding pos
open SevenApart30
open TwoThreefold
open QuadrantSwitches (Horizontal Active Mates around quadrant mult)

namespace ThreeWings

open Place

variable {V : Type} [Fintype V] {x : V → E}

lemma sum_bools (f : Bool → Bool → ℤ) : ∑ s, ∑ s', f s s' = f true true + f true false + (f false true + f false false) := by
  simp

lemma quad_pos {c a b : ℝ} (hc : 0 < c) : QuadrantSwitches.quad (c * a) (c * b) = QuadrantSwitches.quad a b := by
  have h1 : ∀ a : ℝ, 0 < c * a ↔ 0 < a := fun a => mul_pos_iff_of_pos_left hc
  have h2 : ∀ a : ℝ, 0 ≤ c * a ↔ 0 ≤ a := fun a => mul_nonneg_iff_of_pos_left hc
  have h3 : ∀ a : ℝ, c * a ≤ 0 ↔ a ≤ 0 := fun a => by rw [← not_lt, ← not_lt, h1]
  have h4 : ∀ a : ℝ, c * a < 0 ↔ a < 0 := fun a => by rw [← not_le, ← not_le, h2]
  unfold QuadrantSwitches.quad
  simp only [h1, h2, h3, h4]

/-- The quadrant only depends on the ratio, with sign. -/
lemma quad_scale {t u a b : ℝ} (h : 0 < t * u) : QuadrantSwitches.quad (t * a) (t * b) = QuadrantSwitches.quad (u * a) (u * b) := by
  rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [quad_pos h1, quad_pos h2]
  · have e : ∀ {t : ℝ}, t < 0 → QuadrantSwitches.quad (t * a) (t * b) = QuadrantSwitches.quad (-a) (-b) := fun {t} ht => by
      rw [show t * a = -t * -a by ring, show t * b = -t * -b by ring, quad_pos (neg_pos.2 ht)]
    rw [e h1, e h2]

section Frame
variable {e : Fin 3 → E} {p : Fin 3 → V} (h : IsKS x) (he : Orthonormal ℝ e) (hp : ∀ i, OnLine x (e i) (p i))
include h he hp

/-- **The range of the weights of a pair in a plane** (051l, section 2). -/
theorem spread (i : Fin 3) {a b : V} {s s' : Bool} (ha : placeOf x e a = plane i s) (hb : placeOf x e b = plane i s') (o : (orthGraph x).Adj a b)
    (q q' : Fin 4) : weight (orthGraph x) (placeOf x e) (p i) a b q + 4 ≤
      weight (orthGraph x) (placeOf x e) (p i) a b q' + (free (orthGraph x) (p i)).card := by
  have hx := ks_rays h
  have hT := (ks_system h).1
  have hK := (ks_system h).2
  have n0 : ∀ v, at_ x e v ≠ 0 := fun v => coords_ne he (hx.ne_zero v)
  obtain ⟨b', B⟩ := exists_listing hT (e := e) rfl
  have W := weights_of hx hT hK he B i
  have fe := free_eq hx hp i
  have cf := card_far hx hT he B i
  rw [← fe] at cf
  have nr : ∀ {v s}, placeOf x e v = plane i s → at_ x e v ∈ planeRays x e i := fun h => mem_planeRays.2 ⟨_, ((place_plane (n0 _)).1 h).1, rfl⟩
  have adj : ∀ {v w}, (orthGraph x).Adj v w ↔ dot (at_ x e v) (at_ x e w) = 0 := fun {v w} =>
    ⟨fun h => (orth_iff he).1 h.2, fun h => ⟨by rintro rfl; exact EssentialBases.dot_self_ne (n0 _) h, (orth_iff he).2 h⟩⟩
  have img : ∀ (k : Fin _) (Q : V → Prop), (∃ u ∈ Finset.univ.image (b' k), Q u) ↔ ∃ j, Q (b' k j) := fun k Q => by simp
  have we : ∀ q, weight (orthGraph x) (placeOf x e) (p i) a b q = SevenApart30.load (fam x e b') i (at_ x e a) (at_ x e b) q := by
    intro q
    unfold weight SevenApart30.load
    rw [fe]
    refine (count_far hx hT he B i fun m _ => ?_).symm
    rw [img m fun u => placeOf x e u = inner q ∧ ((orthGraph x).Adj a u ∨ (orthGraph x).Adj b u)]
    exact exists_congr fun j => and_congr (place_inner (n0 _)).symm (or_congr adj.symm adj.symm)
  rw [we, we, ← cf]
  exact W.range _ (nr ha) _ (nr hb) (adj.1 o) q q'

/-- The signed sides of a label `j ≠ i` are the bases untouched by the axis `i` with a ray of the plane `j` of this sign. -/
lemma signed_eq {i j : Fin 3} (hij : j ≠ i) (s : Bool) : signed (orthGraph x) (placeOf x e) p j s =
    ((free (orthGraph x) (p i)).filter fun t => ∃ v ∈ t, placeOf x e v = plane j s).card := by
  have P := placed_of (ks_rays h) he hp
  unfold signed
  congr 1; ext t
  simp only [Finset.mem_filter, sides, mem_free]
  constructor
  · rintro ⟨⟨tb, hax, -⟩, v, hv, hs⟩
    refine ⟨⟨tb, fun u hu o => ?_⟩, v, hv, hs⟩
    rcases (P.axis_adj i u).1 o with ⟨k, -, rfl⟩ | ⟨s', hs'⟩
    · exact hax k hu
    · obtain rfl := P.one_plane tb hax hu hv hs' hs
      rw [hs] at hs'; cases hs'; exact hij rfl
  · rintro ⟨⟨tb, hf⟩, v, hv, hs⟩
    refine ⟨⟨tb, fun k hk => ?_, v, hv, s, hs⟩, v, hv, hs⟩
    by_cases hki : k = i
    · subst hki
      obtain ⟨y, hy, h3⟩ := (mem_touched.1 (touched_of_mem tb hk)).2
      exact hf y hy h3
    · exact hf _ hk ((P.axis_adj i _).2 (Or.inl ⟨k, hki, rfl⟩))

/-- **The other two axes form a pair of the projection along the axis `i`** (056ad, section 2, first item): going round, the four weights are the numbers of
sides of label `i + 2` with positive sign, `i + 1` positive, `i + 2` negative, `i + 1` negative, and the increases add up to at most `t - 4`. -/
theorem axes_steps (i : Fin 3) :
    let a := signed (orthGraph x) (placeOf x e) p (i + 1)
    let b := signed (orthGraph x) (placeOf x e) p (i + 2)
    4 + ((a false - b false) + (b true - a false) + (a true - b true) + (b false - a true)) ≤ (free (orthGraph x) (p i)).card := by
  intro a b
  have hx := ks_rays h
  have hx' : BowTies.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have hT := (ks_system h).1
  have hL := bases_of hT
  have hB := blocks_of (ks_system h).2 (e i)
  have P := placed_of hx he hp
  have n0 : ∀ v, at_ x e v ≠ 0 := fun v => coords_ne he (hx.ne_zero v)
  obtain ⟨n1, n2, n3, e0, e1, e2, e3⟩ := TwoThreefold.cyc i
  have X := axes_of he n1 n2 n3
  have hor : Horizontal x (e i) (p (i + 1)) := (adj_axis hx hp i _).1 (P.axes_adj n1.symm)
  have hor' : Horizontal x (e i) (p (i + 2)) := (adj_axis hx hp i _).1 (P.axes_adj n2.symm)
  have fe := free_eq hx hp i
  obtain ⟨W, hW, key⟩ := QuadrantSwitches.around_steps hx' hL (he.ne_zero i) hB X hor
  -- the quadrant of a plane ray
  have ps : ∀ {v j s}, placeOf x e v = plane j s → Pl j (at_ x e v) ∧ decide (at_ x e v (j + 1) * at_ x e v (j + 2) < 0) = s :=
    fun h => (place_plane (n0 _)).1 h
  have qd : ∀ v, at_ x e v i ≠ 0 → quadrant (e i) (e (i + 1)) (e (i + 2)) (x v) =
      QuadrantSwitches.quad (at_ x e v i * at_ x e v (i + 1)) (at_ x e v i * at_ x e v (i + 2)) := by
    intro v hv
    unfold quadrant
    have cj : ⟪x v, e (i + 1)⟫_ℝ = at_ x e v (i + 1) := by rw [real_inner_comm]; rfl
    have ck : ⟪x v, e (i + 2)⟫_ℝ = at_ x e v (i + 2) := by rw [real_inner_comm]; rfl
    rw [cj, ck]
    have sd : 0 < QuadrantSwitches.side (e i) (x v) * at_ x e v i := QuadrantSwitches.side_pos (p := e i) (y := x v) hv
    generalize QuadrantSwitches.side (e i) (x v) = t at *
    generalize at_ x e v = u at *
    exact quad_scale sd
  have q1 : ∀ {v s}, placeOf x e v = plane (i + 1) s → quadrant (e i) (e (i + 1)) (e (i + 2)) (x v) = if s then 3 else 1 := by
    intro v s hv
    obtain ⟨pl, sg⟩ := ps hv
    rw [e0, e1] at sg
    have a1 := pl.2 i n1.symm
    have a2 := pl.2 (i + 2) n3.symm
    rw [qd v a1, pl.1, mul_zero]
    have m0 : at_ x e v i * at_ x e v (i + 2) ≠ 0 := mul_ne_zero a1 a2
    rw [mul_comm] at sg
    unfold QuadrantSwitches.quad
    rcases lt_or_gt_of_ne m0 with c | c
    · rw [decide_eq_true c] at sg; subst sg; simp [c.not_gt]
    · rw [decide_eq_false c.not_gt] at sg; subst sg; simp [c]
  have q2 : ∀ {v s}, placeOf x e v = plane (i + 2) s → quadrant (e i) (e (i + 1)) (e (i + 2)) (x v) = if s then 2 else 0 := by
    intro v s hv
    obtain ⟨pl, sg⟩ := ps hv
    rw [e2, e3] at sg
    have a1 := pl.2 i n2.symm
    have a2 := pl.2 (i + 1) n3
    rw [qd v a1, pl.1, mul_zero]
    have m0 : at_ x e v i * at_ x e v (i + 1) ≠ 0 := mul_ne_zero a1 a2
    unfold QuadrantSwitches.quad
    rcases lt_or_gt_of_ne m0 with c | c
    · rw [decide_eq_true c] at sg; subst sg; simp [c.not_gt, c, c.le]
    · rw [decide_eq_false c.not_gt] at sg; subst sg; simp [c]
  -- the weights
  have we : ∀ j, W j = ((free (orthGraph x) (p i)).filter fun t => ∃ v ∈ t, ((∃ s, placeOf x e v = plane (i + 1) s) ∨ ∃ s, placeOf x e v = plane (i + 2) s) ∧
      quadrant (e i) (e (i + 1)) (e (i + 2)) (x v) = j).card := by
    intro j
    rw [hW]
    simp only
    rw [QuadrantSwitches.sum_mult_of_le_one, fe]
    · congr 1
      refine Finset.filter_congr fun t ht => exists_congr fun v => and_congr_right fun hv => ?_
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      refine and_congr_left' ?_
      have act := QuadrantSwitches.active_of_untouched hx' hL ht hv
      have hf := (mem_free.1 (fe ▸ ht)).2
      have nax : ∀ k, v ≠ p k := by
        rintro k rfl
        by_cases hki : k = i
        · subst hki; exact act.1 ((adj_axis hx hp k _).1 (by
            obtain ⟨y, hy, h3⟩ := (mem_touched.1 (touched_of_mem (mem_free.1 (fe ▸ ht)).1 hv)).2
            exact absurd h3 (hf y hy)))
        · exact hf _ hv (P.axes_adj (Ne.symm hki))
      have ad : ∀ k, BowTies.Orth x (p k) v ↔ ∃ s, placeOf x e v = plane k s := by
        intro k
        constructor
        · intro o
          rcases (P.axis_adj k v).1 ⟨(nax k).symm, o⟩ with ⟨k', -, rfl⟩ | h
          exacts [absurd rfl (nax k'), h]
        · rintro ⟨s, hs⟩; exact (P.of_plane hs).2
      constructor
      · rintro ⟨-, h', ⟨-, hh', hm⟩, o⟩
        rcases hm with rfl | hm
        · exact Or.inl ((ad _).1 o)
        · right
          have : h' = p (i + 2) := QuadrantSwitches.mate_unique hx' (he.ne_zero i) hor hh' hor' hm (P.axes_adj n3).2
          subst this; exact (ad _).1 o
      · rintro (hs | hs)
        · exact ⟨act, _, QuadrantSwitches.Mates.refl hor, (ad _).2 hs⟩
        · exact ⟨act, _, ⟨hor, hor', Or.inr (P.axes_adj n3).2⟩, (ad _).2 hs⟩
    · intro t ht u hu w hw c d
      exact QuadrantSwitches.one_per_base hx' hL (he.ne_zero i) ht hu hw (QuadrantSwitches.around_same (Finset.mem_filter.1 c).2.1
        (Finset.mem_filter.1 d).2.1 hx' (he.ne_zero i))
  have w0 : W 0 = b false := by
    rw [we]; simp only [b, signed_eq h he hp n2]; congr 1; ext t
    simp only [Finset.mem_filter]
    refine and_congr_right' (exists_congr fun v => and_congr_right' ⟨?_, fun hs => ⟨Or.inr ⟨_, hs⟩, by rw [q2 hs]; rfl⟩⟩)
    rintro ⟨⟨s, hs⟩ | ⟨s, hs⟩, hq⟩
    · rw [q1 hs] at hq; cases s <;> exact absurd hq (by decide)
    · rw [q2 hs] at hq; cases s
      exacts [hs, absurd hq (by decide)]
  have w2 : W 2 = b true := by
    rw [we]; simp only [b, signed_eq h he hp n2]; congr 1; ext t
    simp only [Finset.mem_filter]
    refine and_congr_right' (exists_congr fun v => and_congr_right' ⟨?_, fun hs => ⟨Or.inr ⟨_, hs⟩, by rw [q2 hs]; rfl⟩⟩)
    rintro ⟨⟨s, hs⟩ | ⟨s, hs⟩, hq⟩
    · rw [q1 hs] at hq; cases s <;> exact absurd hq (by decide)
    · rw [q2 hs] at hq; cases s
      exacts [absurd hq (by decide), hs]
  have w1 : W 1 = a false := by
    rw [we]; simp only [a, signed_eq h he hp n1]; congr 1; ext t
    simp only [Finset.mem_filter]
    refine and_congr_right' (exists_congr fun v => and_congr_right' ⟨?_, fun hs => ⟨Or.inl ⟨_, hs⟩, by rw [q1 hs]; rfl⟩⟩)
    rintro ⟨⟨s, hs⟩ | ⟨s, hs⟩, hq⟩
    · rw [q1 hs] at hq; cases s
      exacts [hs, absurd hq (by decide)]
    · rw [q2 hs] at hq; cases s <;> exact absurd hq (by decide)
  have w3 : W 3 = a true := by
    rw [we]; simp only [a, signed_eq h he hp n1]; congr 1; ext t
    simp only [Finset.mem_filter]
    refine and_congr_right' (exists_congr fun v => and_congr_right' ⟨?_, fun hs => ⟨Or.inl ⟨_, hs⟩, by rw [q1 hs]; rfl⟩⟩)
    rintro ⟨⟨s, hs⟩ | ⟨s, hs⟩, hq⟩
    · rw [q1 hs] at hq; cases s
      exacts [absurd hq (by decide), hs]
    · rw [q2 hs] at hq; cases s <;> exact absurd hq (by decide)
  have k := key 0
  rw [zero_add, zero_add, zero_add, w0, w1, w2, w3, ← fe] at k
  exact k

/-- The same as a statement about all four differences, for both directions at once. -/
theorem axes_bound (i : Fin 3) : ∑ s, ∑ s', |(signed (orthGraph x) (placeOf x e) p (i + 1) s : ℤ) - signed (orthGraph x) (placeOf x e) p (i + 2) s'| ≤
    2 * ((free (orthGraph x) (p i)).card - 4) := by
  have k := axes_steps h he hp i
  simp only at k
  rw [sum_bools fun s s' => |(signed (orthGraph x) (placeOf x e) p (i + 1) s : ℤ) - signed (orthGraph x) (placeOf x e) p (i + 2) s'|]
  generalize signed (orthGraph x) (placeOf x e) p (i + 1) true = a at *
  generalize signed (orthGraph x) (placeOf x e) p (i + 1) false = a' at *
  generalize signed (orthGraph x) (placeOf x e) p (i + 2) true = b at *
  generalize signed (orthGraph x) (placeOf x e) p (i + 2) false = b' at *
  have ab : ∀ a b : ℕ, |(a : ℤ) - b| = ((a - b : ℕ) : ℤ) + ((b - a : ℕ) : ℤ) := fun a b => by
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  rw [ab, ab, ab, ab]
  omega

end Frame

/-- **Five untouched bases contain at most two rays twice** (051l, section 3), in terms of the graph. -/
theorem five_twice (h : IsKS x) (v : V) (h5 : (free (orthGraph x) v).card = 5) :
    (Finset.univ.filter fun u => 2 ≤ ((free (orthGraph x) v).filter fun t => u ∈ t).card).card ≤ 2 := by
  obtain ⟨hx, hv⟩ := QuadrantSwitches.ks_cannotBeZero h v
  have fe : free (orthGraph x) v = QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) (x v) := CommonMate.free_eq hx v
  rw [fe] at h5 ⊢
  obtain ⟨-, h1, h2⟩ := QuadrantSwitches.five_untouched hx hv h5
  refine le_trans (Finset.card_le_card fun u hu => ?_) h2
  have := h1 u
  have k := (Finset.mem_filter.1 hu).2
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
  exact le_antisymm this k

end ThreeWings
