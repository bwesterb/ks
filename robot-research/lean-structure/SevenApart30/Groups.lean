import SevenApart30.Frame

/-!
# The bounds of 051l for the projection groups, in terms of octants (math-model 056e, section 3)

`weights_of`: the structure `Weights` holds for every list without a colouring and every frame, in every plane.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult
open TwelveInterior hiding pos
open QuadrantSwitches (untouched Horizontal Active Mates SameGroup quadrant around mult)

namespace SevenApart30

/-! ### Octants and quadrants -/

/-- The quadrant that belongs to the octant `q` for the pole `i` and the plane axes `j`, `k`. -/
noncomputable def turnOf (i j k : Fin 3) (q : Fin 4) : ZMod 4 := QuadrantSwitches.quad (sg q i * sg q j) (sg q i * sg q k)

lemma quad_sign {X Y X' Y' : ℝ} (hX : 0 < X * X') (hY : 0 < Y * Y') : QuadrantSwitches.quad X Y = QuadrantSwitches.quad X' Y' := by
  unfold QuadrantSwitches.quad
  rcases mul_pos_iff.1 hX with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases mul_pos_iff.1 hY with ⟨c, d⟩ | ⟨c, d⟩ <;>
    simp [a, b, c, d, a.le, b.le, c.le, d.le, not_lt_of_gt, not_le_of_gt]

lemma turnOf_inj {i j k : Fin 3} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) : Function.Injective (turnOf i j k) := by
  have n1 : ¬(0 : ℝ) < -1 := by norm_num
  have n2 : ¬(0 : ℝ) ≤ -1 := by norm_num
  have n3 : ¬(1 : ℝ) ≤ 0 := by norm_num
  have n4 : ¬(1 : ℝ) < 0 := by norm_num
  have n5 : (-1 : ℝ) < 0 := by norm_num
  have n6 : (-1 : ℝ) ≤ 0 := by norm_num
  intro q r h
  by_contra hqr
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hj
    | skip
  all_goals fin_cases k <;> first
    | exact absurd rfl hk
    | exact absurd rfl hjk
    | skip
  all_goals
    fin_cases q <;> fin_cases r <;> first
      | exact absurd rfl hqr
      | (simp [turnOf, sg, QuadrantSwitches.quad, n1, n2, n3, n4, n5, n6] at h; done)
      | (simp [turnOf, sg, QuadrantSwitches.quad, n1, n2, n3, n4, n5, n6] at h; revert h; decide)

section
variable {V : Type} {x : V → E} {L : Finset (Finset V)} {e : Fin 3 → E}

lemma quadrant_oct {i j k : Fin 3} {v : V} {q : Fin 4} (h : InOct q (at_ x e v)) :
    quadrant (e i) (e j) (e k) (x v) = turnOf i j k q := by
  obtain ⟨s, hs⟩ := h
  have a := hs i; have b := hs j; have d := hs k
  have ss : 0 < s * s := mul_self_pos.2 (by rintro rfl; simp at a)
  have sd : 0 < QuadrantSwitches.side (e i) (x v) * at_ x e v i :=
    QuadrantSwitches.side_pos (p := e i) (y := x v) (fun h0 => by
      have : at_ x e v i = 0 := h0
      rw [this] at a; simp at a)
  unfold quadrant turnOf
  have cj : ⟪x v, e j⟫_ℝ = at_ x e v j := by rw [real_inner_comm]; rfl
  have ck : ⟪x v, e k⟫_ℝ = at_ x e v k := by rw [real_inner_comm]; rfl
  rw [cj, ck]
  generalize QuadrantSwitches.side (e i) (x v) = t at *
  generalize at_ x e v = u at *
  have key : ∀ l, 0 < s * (sg q l * u l) → 0 < t * u l * (sg q i * sg q l) := by
    intro l hl
    have h1 := mul_pos (mul_pos a hl) sd
    have h2 : s * (sg q i * u i) * (s * (sg q l * u l)) * (t * u i) = (s * s) * (u i * u i) * (t * u l * (sg q i * sg q l)) := by ring
    rw [h2] at h1
    have u2 : 0 < u i * u i := mul_self_pos.2 (by rintro h; rw [h] at a; simp at a)
    exact (mul_pos_iff_of_pos_left (mul_pos ss u2)).1 h1
  exact quad_sign (key j b) (key k d)

lemma axes_of (he : Orthonormal ℝ e) {i j k : Fin 3} (hj : j ≠ i) (hk : k ≠ i) (hjk : j ≠ k) :
    QuadrantSwitches.Axes (e i) (e j) (e k) := ⟨he.1 j, he.1 k, he.2 hjk, he.2 hj.symm, he.2 hk.symm⟩

variable [Fintype V]

lemma bases_of (hT : Realizes x L) : QuadrantSwitches.Bases x L := fun t ht =>
  ⟨fun a ha b hb hab => ⟨hab, (hT t ht).2.2 a ha b hb hab⟩, (hT t ht).1⟩

lemma blocks_of (hK : VectorUncolourable x L) (p : E) : QuadrantSwitches.Blocks x L p := fun c hc _ => hK c hc

/-- An untouched base is one of the remaining bases. -/
lemma untouched_residual (hx : Cutting.IsRays x) (hT : Realizes x L) (he : Orthonormal ℝ e) {i : Fin 3} {t : Finset V}
    (ht : t ∈ untouched x L (e i)) : t ∈ residual x L e := by
  obtain ⟨h1, h2⟩ := QuadrantSwitches.mem_untouched.1 ht
  refine mem_residual.2 ⟨h1, fun v hv j hj => ?_⟩
  have a := ax_of_onLine he (hx.ne_zero v) hj
  by_cases hij : i = j
  · subst hij
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne (by rw [(hT t h1).1]; norm_num) v
    exact h2 w hw (a.zero ((orth_iff he).1 ((hT t h1).2.2 v hv w hw hne.symm)))
  · exact h2 v hv (a.2 i hij)

variable {κ : Type*} [Fintype κ] {b : κ → Fin 3 → V}

/-- Counting untouched bases by their numbers. -/
lemma count_far (hx : Cutting.IsRays x) (hT : Realizes x L) (he : Orthonormal ℝ e) (B : Listing x L e b) (i : Fin 3)
    {Q : Finset V → Prop} {R : κ → Prop} [DecidablePred Q] [DecidablePred R]
    (h : ∀ k, Finset.univ.image (b k) ∈ untouched x L (e i) → (R k ↔ Q (Finset.univ.image (b k)))) :
    ((far (fam x e b) i).filter R).card = ((untouched x L (e i)).filter Q).card := by
  have fa : ∀ k, k ∈ far (fam x e b) i ↔ Finset.univ.image (b k) ∈ untouched x L (e i) := fun k => by
    rw [QuadrantSwitches.mem_untouched]
    simp only [far, Finset.mem_filter, Finset.mem_univ, true_and, B.base k, Finset.mem_image, forall_exists_index,
      forall_apply_eq_imp_iff]
    rfl
  refine Finset.card_bij (fun k _ => Finset.univ.image (b k)) (fun k hk => ?_) (fun k _ l _ => B.one k l) fun t ht => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨(fa k).1 h1, (h k ((fa k).1 h1)).1 h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨k, rfl⟩ := B.all t (untouched_residual hx hT he h1)
    exact ⟨k, Finset.mem_filter.2 ⟨(fa k).2 h1, (h k h1).2 h2⟩, rfl⟩

lemma card_far (hx : Cutting.IsRays x) (hT : Realizes x L) (he : Orthonormal ℝ e) (B : Listing x L e b) (i : Fin 3) :
    (far (fam x e b) i).card = (untouched x L (e i)).card := by
  have := count_far hx hT he B i (Q := fun _ => True) (R := fun _ => True) fun _ _ => Iff.rfl
  simpa using this

lemma steps_range {W : ZMod 4 → ℕ} {n : ℕ}
    (h : ∀ q, 4 + ((W (q + 1) - W q) + (W (q + 2) - W (q + 1)) + (W (q + 3) - W (q + 2)) + (W q - W (q + 3))) ≤ n)
    (p q : ZMod 4) : W p + 4 ≤ W q + n := by
  have := h q
  clear h
  have : p = q ∨ p = q + 1 ∨ p = q + 2 ∨ p = q + 3 := by clear this; revert p q; decide
  rcases this with rfl | rfl | rfl | rfl <;> omega

/-- A horizontal ray at a right angle to an interior ray is a plane ray. -/
lemma plane_of_horizontal (hx : Cutting.IsRays x) (he : Orthonormal ℝ e) {i : Fin 3} {h u : V} (hh : Horizontal x (e i) h)
    (hu : ∀ j, at_ x e u j ≠ 0) (o : ⟪x h, x u⟫_ℝ = 0) : Pl i (at_ x e h) := by
  have z : at_ x e h i = 0 := hh
  rcases classify (coords_ne he (hx.ne_zero h)) with a | ⟨j, a⟩ | ⟨j, a⟩
  · exact absurd z (a i)
  · obtain rfl : i = j := by by_contra hij; exact a.2 i hij z
    exact a
  · exact absurd (a.zero ((orth_iff he).1 o)) (hu j)

/-- **Section 3**: the bounds of 051l, in the form `Weights`. -/
theorem weights_of (hx : Cutting.IsRays x) (hT : Realizes x L) (hK : VectorUncolourable x L) (he : Orthonormal ℝ e)
    (B : Listing x L e b) (i : Fin 3) : Weights (fam x e b) (planeRays x e i) i := by
  have hx' : BowTies.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have hL := bases_of hT
  have p0 := he.ne_zero i
  have hB := blocks_of hK (e i)
  obtain ⟨j, k, hj, hk, hjk, hl, -⟩ := three i
  have X := axes_of he hj hk hjk
  have cf := card_far hx hT he B i
  have hor : ∀ {v}, Pl i (at_ x e v) → Horizontal x (e i) v := fun h => h.1
  have img : ∀ (k : κ) (P : V → Prop), (∃ u ∈ Finset.univ.image (b k), P u) ↔ ∃ j, P (b k j) := fun k P => by simp
  -- members of untouched bases are interior
  have inter : ∀ {t}, t ∈ untouched x L (e i) → ∀ u ∈ t, ∀ w, Horizontal x (e i) w → ⟪x w, x u⟫_ℝ = 0 → Pl i (at_ x e w) →
      ∀ l, at_ x e u l ≠ 0 := by
    intro t ht u hu w _ o pw l
    rcases pw.of_dot ((orth_iff he).1 o) (coords_ne he (hx.ne_zero u)) with h | h | h
    · exact h l
    · exact absurd h.1 ((QuadrantSwitches.mem_untouched.1 ht).2 u hu)
    · exact absurd (onLine_of_ax he h) ((mem_residual.1 (untouched_residual hx hT he ht)).2 u hu i)
  -- the weights of a pair are the numbers of 051l
  have load_eq : ∀ v v', Pl i (at_ x e v) → Pl i (at_ x e v') → ⟪x v, x v'⟫_ℝ = 0 → ∀ q,
      load (fam x e b) i (at_ x e v) (at_ x e v') q =
        ∑ u with u ∈ around x (e i) v ∧ quadrant (e i) (e j) (e k) (x u) = turnOf i j k q, mult x L (e i) u := by
    intro v v' hv hv' o q
    rw [QuadrantSwitches.sum_mult_of_le_one]
    · unfold load; refine count_far hx hT he B i fun m hm => ?_
      rw [img m fun u => u ∈ Finset.univ.filter fun u => u ∈ around x (e i) v ∧ quadrant (e i) (e j) (e k) (x u) = turnOf i j k q]
      refine exists_congr fun l => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have act := QuadrantSwitches.active_of_untouched hx' hL hm (B.mem_base m l)
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨act, ?_⟩, quadrant_oct h1⟩
        rcases h2 with h2 | h2
        · exact ⟨v, Mates.refl (hor hv), (orth_iff he).2 h2⟩
        · exact ⟨v', ⟨hor hv, hor hv', Or.inr o⟩, (orth_iff he).2 h2⟩
      · rintro ⟨⟨-, h', ⟨-, hh', hm'⟩, o'⟩, h2⟩
        have o' : ⟪x h', x (b m l)⟫_ℝ = 0 := o'
        have all : h' = v ∨ h' = v' := by
          rcases hm' with rfl | hm'
          · exact Or.inl rfl
          · right
            have hm' : ⟪x v, x h'⟫_ℝ = 0 := hm'
            have z : at_ x e h' i = 0 := hh'
            have pl : Pl i (at_ x e h') := by
              rcases hv.of_dot ((orth_iff he).1 hm') (coords_ne he (hx.ne_zero h')) with a | a | a
              exacts [absurd z (a i), a, absurd z a.1]
            obtain ⟨s, hs⟩ := Pl.par hv hv' pl ((orth_iff he).1 o) ((orth_iff he).1 hm')
            exact par_eq hx he hs
        have pl : Pl i (at_ x e h') := by rcases all with rfl | rfl <;> assumption
        obtain ⟨q', hq'⟩ := exists_oct (inter hm _ (B.mem_base m l) h' hh' o' pl)
        have : q' = q := turnOf_inj hj hk hjk ((quadrant_oct hq').symm.trans h2)
        subst this
        refine ⟨hq', ?_⟩
        rcases all with rfl | rfl
        exacts [Or.inl ((orth_iff he).1 o'), Or.inr ((orth_iff he).1 o')]
    · intro t ht u hu w hw c d
      exact QuadrantSwitches.one_per_base hx' hL p0 ht hu hw (QuadrantSwitches.around_same (Finset.mem_filter.1 c).2.1
        (Finset.mem_filter.1 d).2.1 hx' p0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h hh hn
    obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hh
    have := QuadrantSwitches.unpaired hx' hL p0 hB (hor hv) fun h' hh' o => by
      have o : ⟪x v, x h'⟫_ℝ = 0 := o
      have z : at_ x e h' i = 0 := hh'
      rcases hv.of_dot ((orth_iff he).1 o) (coords_ne he (hx.ne_zero h')) with a | a | a
      exacts [absurd z (a i), hn _ (mem_planeRays.2 ⟨h', a, rfl⟩) ((orth_iff he).1 o), absurd z a.1]
    rw [cf]
    refine le_trans (le_of_eq ?_) this
    unfold QuadrantSwitches.meeting; refine congrArg (· + 4) ?_
    refine count_far hx hT he B i (Q := fun t => ∃ u ∈ t, BowTies.Orth x v u)
      (R := fun m => ∃ l, dot (at_ x e v) (fam x e b m l) = 0) fun m _ => ?_
    rw [img m fun u => BowTies.Orth x v u]
    exact exists_congr fun l => (orth_iff he).symm
  · intro h hh h' hh' o
    obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hh
    obtain ⟨v', hv', rfl⟩ := mem_planeRays.1 hh'
    unfold load
    rw [← Finset.card_biUnion]
    · exact Finset.card_le_card fun m hm => by
        obtain ⟨q, -, hq⟩ := Finset.mem_biUnion.1 hm
        exact (Finset.mem_filter.1 hq).1
    · intro q _ q' _ hqq
      rw [Function.onFun, Finset.disjoint_left]
      intro m h1 h2
      obtain ⟨hm, l, h3, h4⟩ := Finset.mem_filter.1 h1
      obtain ⟨-, l', h3', h4'⟩ := Finset.mem_filter.1 h2
      have ut : Finset.univ.image (b m) ∈ untouched x L (e i) := by
        rw [QuadrantSwitches.mem_untouched]
        refine ⟨B.base m, fun u hu => ?_⟩
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hu
        exact (Finset.mem_filter.1 hm).2 l
      have ar : ∀ l, (dot (at_ x e v) (fam x e b m l) = 0 ∨ dot (at_ x e v') (fam x e b m l) = 0) → b m l ∈ around x (e i) v := by
        intro l h
        refine ⟨QuadrantSwitches.active_of_untouched hx' hL ut (B.mem_base m l), ?_⟩
        rcases h with h2 | h2
        · exact ⟨v, Mates.refl (hor hv), (orth_iff he).2 h2⟩
        · exact ⟨v', ⟨hor hv, hor hv', Or.inr ((orth_iff he).2 o)⟩, (orth_iff he).2 h2⟩
      have := QuadrantSwitches.one_per_base hx' hL p0 ut (B.mem_base m l) (B.mem_base m l')
        (QuadrantSwitches.around_same (ar l h4) (ar l' h4') hx' p0)
      have : fam x e b m l = fam x e b m l' := by simp only [fam, this]
      rw [this] at h3
      exact hqq (h3.unique h3')
  · intro h hh h' hh' o q q'
    obtain ⟨v, hv, rfl⟩ := mem_planeRays.1 hh
    obtain ⟨v', hv', rfl⟩ := mem_planeRays.1 hh'
    obtain ⟨W, hW, key⟩ := QuadrantSwitches.around_steps hx' hL p0 hB X (hor hv)
    have o' := (orth_iff he).2 o
    rw [load_eq v v' hv hv' o', load_eq v v' hv hv' o', cf]
    have := steps_range key (turnOf i j k q) (turnOf i j k q')
    rwa [hW] at this
  · intro m l int hn
    have hw := QuadrantSwitches.weights hx' hL p0 hB X (b m l)
    have only : ∀ w, SameGroup x (e i) (b m l) w → w = b m l := by
      rintro w ⟨-, -, rfl | ⟨h, h', m1, o, -⟩⟩
      · rfl
      · have o : ⟪x h, x (b m l)⟫_ℝ = 0 := o
        exact absurd ((orth_iff he).1 o) (hn _ (mem_planeRays.2 ⟨h, plane_of_horizontal hx he m1.1 int o, rfl⟩))
    have act : Active x (e i) (b m l) := ⟨int i, fun r hr => by
      have := (ax_of_onLine he (hx.ne_zero _) ⟨r, hr⟩).2 j hj
      exact int j this⟩
    have w1 := QuadrantSwitches.le_weight (T := L) (a := e j) (b := e k) (SameGroup.refl act)
    have w0 : ∀ j', j' ≠ quadrant (e i) (e j) (e k) (x (b m l)) → QuadrantSwitches.weight x L (e i) (e j) (e k) (b m l) j' = 0 := by
      intro j' hj'
      refine Finset.sum_eq_zero fun w hw => ?_
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
      rw [only w h1] at h2
      exact absurd h2.symm hj'
    have w2 := hw
    rw [QuadrantSwitches.steps_turned (quadrant (e i) (e j) (e k) (x (b m l)))] at w2
    have ne3 : ∀ q : ZMod 4, q + 3 ≠ q := by decide
    rw [w0 _ (ne3 _)] at w2
    rw [cf]
    have : ((far (fam x e b) i).filter fun n => ∃ j', fam x e b n j' = fam x e b m l).card = mult x L (e i) (b m l) := by
      unfold QuadrantSwitches.mult
      refine count_far hx hT he B i fun n _ => ?_
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact exists_congr fun j' => ⟨fun h => at_inj hx he h, fun h => by simp only [fam, h]⟩
    rw [this]
    omega

end
end SevenApart30
