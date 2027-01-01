import ExternalSeven.Sweep
import ExternalSeven.Statement
import LooseFull.Family

/-!
# Counting the rays around an external pole (101zi §3)
-/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies QuadrantSwitches SixUntouched
open Classical Finset
namespace ExternalSeven

variable {V : Type} [Fintype V] {x : V → E} {p : E}

/-- The horizontal rays. -/
noncomputable def hors (x : V → E) (p : E) : Finset V := univ.filter fun h => Horizontal x p h

/-- The sides: the bases with a horizontal ray. -/
noncomputable def sds (x : V → E) (p : E) : Finset (Finset V) := (allBases x).filter fun t => ∃ h ∈ t, Horizontal x p h

/-- The options: the active rays in the sides. -/
noncomputable def opts (x : V → E) (p : E) : Finset V := univ.filter fun u => Active x p u ∧ ∃ t ∈ sds x p, u ∈ t

theorem mem_hors {h : V} : h ∈ hors x p ↔ Horizontal x p h := by simp [hors]

theorem Six.card_sds (S : Six x p) : (sds x p).card + 6 = (allBases x).card := by
  rw [← S.six, ← card_filter_add_card_filter_not (s := allBases x) fun t => ∃ h ∈ t, Horizontal x p h]
  congr 2
  unfold untouched
  ext t; simp only [mem_filter, Horizontal, not_exists, not_and, ne_eq]

theorem Six.act_or (S : Six x p) (u : V) : Horizontal x p u ∨ Active x p u := by
  by_cases h : Horizontal x p u
  · exact Or.inl h
  · exact Or.inr ⟨h, fun r => S.absent u r⟩

/-- A base has at most one horizontal ray. -/
theorem Six.one_hor (S : Six x p) {t : Finset V} (ht : t ∈ allBases x) {h k : V} (hh : h ∈ t) (hk : k ∈ t)
    (h1 : Horizontal x p h) (h2 : Horizontal x p k) : h = k := by
  by_contra n
  obtain ⟨z, hz, hne⟩ := exists_mem_notMem_of_card_lt_card (s := {h, k}) (t := t)
    (by rw [card_pair n, (bas x t ht).2]; norm_num)
  simp only [mem_insert, mem_singleton, not_or] at hne
  have o1 : ⟪x z, x h⟫_ℝ = 0 := base_orth (bas x t ht) hz hh hne.1
  have o2 : ⟪x z, x k⟫_ℝ = 0 := base_orth (bas x t ht) hz hk hne.2
  obtain ⟨r, hr⟩ := FifteenActive.perp_unique (S.ks.ne_zero h) (S.ks.ne_zero k) (base_orth (bas x t ht) hh hk n) S.pole o1 o2 h1 h2
  exact S.absent z r hr

/-- An active ray is in at most one side. -/
theorem Six.one_side (S : Six x p) {t s : Finset V} (ht : t ∈ sds x p) (hs : s ∈ sds x p) {u : V} (hu : Active x p u)
    (ut : u ∈ t) (us : u ∈ s) : t = s := by
  obtain ⟨t1, h, hh, h1⟩ := mem_filter.1 ht
  obtain ⟨s1, k, hk, k1⟩ := mem_filter.1 hs
  have n1 : h ≠ u := by rintro rfl; exact hu.1 h1
  have n2 : k ≠ u := by rintro rfl; exact hu.1 k1
  obtain rfl := foot_unique S.ks.isRays S.pole hu h1 k1 (base_orth (bas x t t1) hh ut n1) (base_orth (bas x s s1) hk us n2)
  exact base_ext S.ks.isRays (bas x t t1) (bas x s s1) n1 hh ut hk us

theorem Six.card_opts (S : Six x p) : (opts x p).card = 2 * (sds x p).card := by
  have e : opts x p = (sds x p).biUnion fun t => t.filter fun u => Active x p u := by
    ext u; simp only [opts, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨h, t, ht, hu⟩; exact ⟨t, ht, hu, h⟩
    · rintro ⟨t, ht, hu, h⟩; exact ⟨h, t, ht, hu⟩
  rw [e, card_biUnion]
  · rw [sum_congr rfl (g := fun _ => 2), sum_const, smul_eq_mul, mul_comm]
    intro t ht
    obtain ⟨t1, h, hh, h1⟩ := mem_filter.1 ht
    have : t.filter (fun u => Active x p u) = t.erase h := by
      ext u; rw [mem_filter, mem_erase]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by rintro rfl; exact b.1 h1, a⟩
      · rintro ⟨a, b⟩; exact ⟨b, (S.act_or u).resolve_left fun hu => a (S.one_hor t1 b hh hu h1)⟩
    rw [this, card_erase_of_mem hh, (bas x t t1).2]
  · intro t ht s hs n
    change Disjoint _ _
    rw [disjoint_left]; intro u h1 h2
    obtain ⟨a, b⟩ := mem_filter.1 h1
    exact n (S.one_side ht hs b a (mem_filter.1 h2).1)

/-- The anchors. -/
noncomputable def ancs (x : V → E) (p : E) : Finset V := univ.filter fun u => Anchor x p u

theorem anc_act (S : Six x p) {u : V} (h : Anchor x p u) : Active x p u := mult_active S.ks.isRays (bas x) h

/-- The rays: horizontal, options, and the other anchors. -/
theorem Six.rays (S : Six x p) : (hors x p).card + 2 * (sds x p).card + (ancs x p \ opts x p).card ≤ Fintype.card V := by
  rw [← S.card_opts, ← card_union_of_disjoint, ← card_union_of_disjoint]
  · exact card_le_univ _
  · rw [disjoint_left]; intro u h1 h2
    rcases mem_union.1 h1 with h | h
    · exact (anc_act S (mem_filter.1 (mem_sdiff.1 h2).1).2).1 (mem_hors.1 h)
    · exact (mem_sdiff.1 h2).2 h
  · rw [disjoint_left]; intro u h1 h2
    exact (mem_filter.1 h2).2.1.1 (mem_hors.1 h1)

theorem Six.total (S : Six x p) : ∑ u, M x p u = 18 := by
  have := sum_mult (x := x) (T := allBases x) (p := p) (univ : Finset V)
  rw [this, sum_congr rfl (g := fun _ => 3) fun t ht => ?_, sum_const, S.six]; · rfl
  rw [filter_true_of_mem fun _ _ => mem_univ _]; exact (bas x t (mem_untouched.1 ht).1).2

/-! ### Pairing the horizontal rays -/

/-- The horizontal neighbour of a horizontal ray, or the ray itself. -/
noncomputable def mate (x : V → E) (p : E) (h : V) : V :=
  if c : ∃ k, Horizontal x p k ∧ Orth x h k then c.choose else h

theorem mate_eq {h : V} (c : ∃ k, Horizontal x p k ∧ Orth x h k) : mate x p h = c.choose := by
  unfold mate; rw [dite_eq_left c]

theorem mate_mates {h : V} (hh : Horizontal x p h) : Mates x p h (mate x p h) := by
  unfold mate; split_ifs with c
  · exact ⟨hh, c.choose_spec.1, Or.inr c.choose_spec.2⟩
  · exact Mates.refl hh

theorem mate_mate (S : Six x p) {h : V} (hh : Horizontal x p h) : mate x p (mate x p h) = h := by
  by_cases c : ∃ k, Horizontal x p k ∧ Orth x h k
  · have e : mate x p h = c.choose := by unfold mate; rw [dite_eq_left c]
    have c1 := c.choose_spec
    rw [← e] at c1
    have c' : ∃ k, Horizontal x p k ∧ Orth x (mate x p h) k := ⟨h, hh, osymm c1.2⟩
    rw [mate_eq c']
    exact mate_unique S.ks.isRays S.pole c1.1 c'.choose_spec.1 hh c'.choose_spec.2 (osymm c1.2)
  · have e : mate x p h = h := by unfold mate; rw [dite_eq_right c]
    rw [e, e]

/-- **Summing over the groups of the horizontal rays**: it is enough to compare a ray and its mate. -/
theorem Six.pairs (S : Six x p) (f : V → ℕ) (g : V → ℕ)
    (hyp : ∀ h, Horizontal x p h → f h + f (mate x p h) ≤ g h + g (mate x p h)) : ∑ h ∈ hors x p, f h ≤ ∑ h ∈ hors x p, g h := by
  have inv : ∀ f : V → ℕ, ∑ h ∈ hors x p, f (mate x p h) = ∑ h ∈ hors x p, f h := by
    intro f
    refine sum_nbij' (mate x p) (mate x p) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro h hh; exact mem_coe.2 (mem_hors.2 (mate_mates (mem_hors.1 (mem_coe.1 hh))).2.1)
    · intro h hh; exact mem_coe.2 (mem_hors.2 (mate_mates (mem_hors.1 (mem_coe.1 hh))).2.1)
    · intro h hh; exact mate_mate S (mem_hors.1 (mem_coe.1 hh))
    · intro h hh; exact mate_mate S (mem_hors.1 (mem_coe.1 hh))
  have := sum_le_sum fun h hh => hyp h (mem_hors.1 hh)
  rw [sum_add_distrib, sum_add_distrib, inv, inv] at this
  omega

/-- The sum of the occurrences around `h` and its mate is at most two. -/
theorem Six.around_le (S : Six x p) {h : V} (hh : Horizontal x p h) :
    ∑ u with u ∈ around x p h, M x p u ≤ 2 := by
  by_cases c : ∃ u, u ∈ around x p h
  · obtain ⟨u, hu⟩ := c
    have := group_le_two S.ks S.pole S.absent S.six hu.1
    refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) this
    ext w; simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hw => around_same hu hw S.ks.isRays S.pole, fun s => (around_groups S.ks.isRays S.pole h).closed u w s hu⟩
  · rw [filter_eq_empty_iff.2 fun u _ hu => c ⟨u, hu⟩]; simp

/-- Every weight on active rays, summed over their horizontal neighbours. -/
theorem Six.fibres (S : Six x p) (g : V → ℕ) (hg : ∀ u, g u ≠ 0 → Active x p u) :
    ∑ h ∈ hors x p, ∑ u with Orth x h u, g u = ∑ u with ∃ h, Horizontal x p h ∧ Orth x h u, g u := by
  simp only [sum_filter (s := (univ : Finset V))]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  by_cases h0 : g u = 0
  · simp [h0]
  have ha := hg u h0
  split_ifs with c
  · obtain ⟨h, hh, o⟩ := c
    rw [sum_eq_single_of_mem h (mem_hors.2 hh) fun k hk n => ite_eq_right fun o' =>
      n (foot_unique S.ks.isRays S.pole ha (mem_hors.1 hk) hh o' o), ite_eq_left o]
  · exact sum_eq_zero fun h hh => ite_eq_right fun o => c ⟨h, mem_hors.1 hh, o⟩

/-- A ray and its different mate: their neighbours together are those of the group. -/
theorem Six.two (S : Six x p) {h : V} (hh : Horizontal x p h) (n : mate x p h ≠ h) (g : V → ℕ)
    (hg : ∀ u, g u ≠ 0 → Active x p u) : ∑ u with Orth x h u, g u + ∑ u with Orth x (mate x p h) u, g u =
      ∑ u with u ∈ around x p h, g u := by
  have m := mate_mates hh
  simp only [sum_filter (s := (univ : Finset V))]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h0 : g u = 0
  · simp [h0]
  have ha := hg u h0
  have i : u ∈ around x p h ↔ Orth x h u ∨ Orth x (mate x p h) u := by
    constructor
    · rintro ⟨-, k, mk, o⟩
      rcases mk.2.2 with rfl | o1
      · exact Or.inl o
      · rcases m.2.2 with e | o2
        · exact absurd e.symm n
        · rw [mate_unique S.ks.isRays S.pole hh m.2.1 mk.2.1 o2 o1]; exact Or.inr o
    · rintro (o | o)
      · exact ⟨ha, h, Mates.refl hh, o⟩
      · exact ⟨ha, _, m, o⟩
  have d : ¬(Orth x h u ∧ Orth x (mate x p h) u) := fun ⟨o1, o2⟩ =>
    n (foot_unique S.ks.isRays S.pole ha m.2.1 hh o2 o1)
  simp only [i]
  by_cases o1 : Orth x h u
  · have o2 : ¬Orth x (mate x p h) u := fun o2 => d ⟨o1, o2⟩
    simp [o1, o2]
  · simp [o1]

theorem Six.le_around (S : Six x p) {h : V} (hh : Horizontal x p h) : ∑ u with Orth x h u, M x p u ≤ 2 := by
  refine le_trans ?_ (S.around_le hh)
  simp only [sum_filter (s := (univ : Finset V))]
  refine sum_le_sum fun u _ => ?_
  by_cases h0 : M x p u = 0
  · simp [h0]
  · split_ifs with a b
    · exact le_rfl
    · exact absurd ⟨anc_act S h0, h, Mates.refl hh, a⟩ b
    · exact Nat.zero_le _
    · exact le_rfl

/-! ### The first bound -/

/-- The occurrences, those in single and adjacent groups counted twice. -/
noncomputable def gg (x : V → E) (p a b : E) (u : V) : ℕ := M x p u + if u ∈ lone x p a b then 1 else 0

theorem gg_le (a b : E) (u : V) : gg x p a b u ≤ 2 * M x p u := by
  unfold gg; split_ifs with h
  · rw [(mem_filter.1 h).2.1]
  · omega

theorem gg_act (S : Six x p) (a b : E) (u : V) (h : gg x p a b u ≠ 0) : Active x p u :=
  anc_act S (fun h0 => h (by have := gg_le (x := x) (p := p) a b u; simp only [M] at this; omega))

theorem Six.le_two (S : Six x p) (u : V) : M x p u ≤ 2 := by
  by_cases h : M x p u = 0
  · omega
  · have ha := anc_act S h
    refine le_trans ?_ (group_le_two S.ks S.pole S.absent S.six ha)
    exact single_le_sum (f := fun w => M x p w) (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ u, SameGroup.refl ha⟩)

/-- What the horizontal rays of a group pay. -/
theorem Six.pay (S : Six x p) {a b : E} (X : Axes p a b) (h : V) (hh : Horizontal x p h) :
    ∑ u with Orth x h u, gg x p a b u + ∑ u with Orth x (mate x p h) u, gg x p a b u ≤ 2 + 2 := by
  have hx := S.ks.isRays
  set L := lone x p a b with hL
  have L1 : ∀ u ∈ L, M x p u = 1 := fun u hu => (mem_filter.1 hu).2.1
  let g : V → ℕ := gg x p a b
  have g2 : ∀ u, g u ≤ 2 * M x p u := gg_le a b
  have ga : ∀ u, g u ≠ 0 → Active x p u := gg_act S a b
  change ∑ u with Orth x h u, g u + ∑ u with Orth x (mate x p h) u, g u ≤ 2 + 2
  by_cases n : mate x p h = h
  · -- unpaired
    rw [n]
    suffices ∑ u with Orth x h u, g u ≤ 2 by omega
    have h2 := S.le_around hh
    by_cases c : ∃ u ∈ L, Orth x h u
    · obtain ⟨u, hu, o⟩ := c
      have hz : ∀ v, v ≠ u → Orth x h v → M x p v = 0 := by
        intro v hvu o'
        by_contra h0
        have av := anc_act S h0
        have au := ga u (by simp only [g, gg]; rw [L1 u hu]; omega)
        have := L1 u hu
        have h3 : ∑ z ∈ ({u, v} : Finset V), M x p z ≤ ∑ z with Orth x h z, M x p z :=
          sum_le_sum_of_subset fun z hz => by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.2 ⟨mem_univ _, o⟩
            · exact mem_filter.2 ⟨mem_univ _, o'⟩
        rw [sum_pair hvu.symm] at h3
        refine (mem_filter.1 hu).2.2 ⟨v, hvu, ⟨au, av, Or.inr ⟨h, h, Mates.refl hh, o, o'⟩⟩, by omega, ?_⟩
        have q1 := (geo_right hx S.pole X hh (Or.inr au) o).1
        have q2 := (geo_right hx S.pole X hh (Or.inr av) o').1
        revert q1 q2
        generalize quadrant p a b (x u) = z1
        generalize quadrant p a b (x v) = z2
        generalize quadrant p a b (x h) = z3
        revert z1 z2 z3; decide
      rw [sum_eq_single_of_mem u (mem_filter.2 ⟨mem_univ _, o⟩) fun v hv hne => by
        have := hz v hne (mem_filter.1 hv).2
        have := g2 v; omega]
      have := g2 u; have := L1 u hu; omega
    · push Not at c
      refine le_trans (sum_le_sum fun u hu => ?_) h2
      simp only [g, gg]; rw [ite_eq_right fun h => c u h (mem_filter.1 hu).2]; exact le_rfl
  · rw [S.two hh n g ga]
    refine le_trans (sum_le_sum fun u _ => g2 u) ?_
    rw [← mul_sum]; have := S.around_le hh; omega

/-- **The ledger of §3.**  The left side counts twice: horizontal rays, extra anchors, and the anchors without a
horizontal neighbour. -/
theorem Six.ledger (S : Six x p) {a b : E} (X : Axes p a b) :
    ∑ h ∈ hors x p, ∑ u with Orth x h u, gg x p a b u ≤ ∑ h ∈ hors x p, 2 ∧
    18 + (lone x p a b).card + 4 * (allBases x).card + 2 * (extras x p).card ≤ 2 * Fintype.card V + 24 +
      (∑ h ∈ hors x p, ∑ u with Orth x h u, gg x p a b u) - 2 * (hors x p).card := by
  have hx := S.ks.isRays
  set L := lone x p a b with hL
  have L1 : ∀ u ∈ L, M x p u = 1 := fun u hu => (mem_filter.1 hu).2.1
  let g : V → ℕ := gg x p a b
  have g2 : ∀ u, g u ≤ 2 * M x p u := gg_le a b
  have ga : ∀ u, g u ≠ 0 → Active x p u := gg_act S a b
  have b1 : ∑ h ∈ hors x p, ∑ u with Orth x h u, g u ≤ ∑ h ∈ hors x p, 2 := S.pairs _ _ (S.pay X)
  refine ⟨b1, ?_⟩
  change _ ≤ 2 * Fintype.card V + 24 + (∑ h ∈ hors x p, ∑ u with Orth x h u, g u) - 2 * (hors x p).card
  rw [S.fibres g ga]
  -- the anchors without a horizontal neighbour
  let R := univ.filter fun u => Anchor x p u ∧ ¬∃ h, Horizontal x p h ∧ Orth x h u
  have b2 : ∑ u with ¬∃ h, Horizontal x p h ∧ Orth x h u, g u ≤ 2 * R.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    have : ∑ u ∈ R, g u = ∑ u with ¬∃ h, Horizontal x p h ∧ Orth x h u, g u := by
      refine sum_subset (fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.2⟩) fun u hu hn => ?_
      by_contra h0
      have : M x p u ≠ 0 := fun h => h0 (by have := g2 u; omega)
      exact hn (mem_filter.2 ⟨mem_univ _, this, (mem_filter.1 hu).2⟩)
    rw [← this]
    refine sum_le_sum fun u _ => ?_
    simp only [g, gg]; split_ifs with h
    · rw [L1 u h]
    · exact S.le_two u
  have b3 : ∑ u, g u = 18 + L.card := by
    simp only [g, gg]; rw [sum_add_distrib, S.total, ← card_filter]
    have : (univ.filter fun u => u ∈ L) = L := by ext; simp
    rw [this]
  rw [← sum_filter_add_sum_filter_not univ fun u => ∃ h, Horizontal x p h ∧ Orth x h u] at b3
  have b4 : (extras x p).card + R.card ≤ (ancs x p \ opts x p).card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun u hu => ?_
      rcases mem_union.1 hu with hu | hu
      · obtain ⟨-, h1, h, hh, o, no⟩ := mem_filter.1 hu
        refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, fun ho => ?_⟩
        obtain ⟨-, ua, t, ht, ut⟩ := mem_filter.1 ho
        obtain ⟨t1, k, kt, k1⟩ := mem_filter.1 ht
        have nk : k ≠ u := by rintro rfl; exact ua.1 k1
        obtain rfl := foot_unique hx S.pole ua hh k1 o (base_orth (bas x t t1) kt ut nk)
        exact no ⟨t, t1, kt, ut⟩
      · obtain ⟨-, h1, no⟩ := mem_filter.1 hu
        refine mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, h1⟩, fun ho => ?_⟩
        obtain ⟨-, ua, t, ht, ut⟩ := mem_filter.1 ho
        obtain ⟨t1, k, kt, k1⟩ := mem_filter.1 ht
        have nk : k ≠ u := by rintro rfl; exact ua.1 k1
        exact no ⟨k, k1, base_orth (bas x t t1) kt ut nk⟩
    · rw [disjoint_left]; intro u h1 h2
      obtain ⟨-, -, h, hh, o, -⟩ := mem_filter.1 h1
      exact (mem_filter.1 h2).2.2 ⟨h, hh, o⟩
  have b5 := S.rays
  have b6 := S.card_sds
  omega

/-- **101zi §3, first bound.** -/
theorem repeated : Repeated := by
  intro V _ x p S ⟨u₀, hu₀⟩
  have hx := S.ks.isRays
  obtain ⟨a, b, X⟩ := exists_axes S.pole
  have a0 : Active x p u₀ := anc_act S (show mult x (allBases x) p u₀ ≠ 0 by omega)
  have h4 := four_lone S.ks S.pole S.absent S.six X (u₀ := u₀) (hu₀.trans (le_weight (SameGroup.refl a0)))
  have := S.ledger X
  rw [sum_const, smul_eq_mul] at this
  omega

/-! ### The second bound -/

/-- **101zi §3, second bound.** -/
theorem allDifferent : AllDifferent := by
  intro V _ x p S h1
  have hx := S.ks.isRays
  have M1 : ∀ u, Anchor x p u → M x p u = 1 := fun u hu => by
    have h1 := h1 u
    have hu : mult x (allBases x) p u ≠ 0 := hu
    simp only [M]; omega
  have c18 : (ancs x p).card = 18 := by
    rw [← S.total, ancs, card_filter]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with h
    · exact (M1 u h).symm
    · exact (not_not.1 h).symm
  let D := ancs x p ∩ opts x p
  let d : V → ℕ := fun u => if u ∈ D then 1 else 0
  have dM : ∀ u, d u ≤ M x p u := fun u => by
    simp only [d]; split_ifs with h
    · exact (M1 u (mem_filter.1 (mem_inter.1 h).1).2).ge
    · exact Nat.zero_le _
  have da : ∀ u, d u ≠ 0 → Active x p u := fun u h => anc_act S (fun h0 => h (by have := dM u; simp only [M] at this; omega))
  have nb : ∀ u ∈ D, ∃ h, Horizontal x p h ∧ Orth x h u := by
    intro u hu
    obtain ⟨-, ua, t, ht, ut⟩ := mem_filter.1 (mem_inter.1 hu).2
    obtain ⟨t1, k, kt, k1⟩ := mem_filter.1 ht
    exact ⟨k, k1, base_orth (bas x t t1) kt ut (by rintro rfl; exact ua.1 k1)⟩
  let s : V → ℕ := fun h => ((sds x p).filter fun t => h ∈ t).card
  let β : V → ℕ := fun h => if h ∈ thin x p then 1 else 0
  have key : ∑ h ∈ hors x p, 2 * (∑ u with Orth x h u, d u) ≤ ∑ h ∈ hors x p, (2 + s h + β h) := by
    refine S.pairs _ _ fun h hh => ?_
    by_cases n : mate x p h = h
    · rw [n]
      suffices 2 * (∑ u with Orth x h u, d u) ≤ 2 + s h + β h by omega
      have h2 : ∑ u with Orth x h u, d u ≤ 2 := (sum_le_sum fun u _ => dM u).trans (S.le_around hh)
      by_cases c : ∑ u with Orth x h u, d u ≤ 1
      · omega
      have e2 : ∑ u with Orth x h u, d u = 2 := by omega
      have e3 : ((D.filter fun u => Orth x h u)).card = 2 := by
        rw [← e2, card_filter, sum_filter]
        rw [← sum_subset (subset_univ D) fun u _ hu => by simp [d, hu]]
        exact sum_congr rfl fun u hu => by simp [d, hu]
      obtain ⟨u, v, uv, e⟩ := card_eq_two.1 e3
      have mu : u ∈ D ∧ Orth x h u := mem_filter.1 (e ▸ mem_insert_self _ _)
      have mv : v ∈ D ∧ Orth x h v := mem_filter.1 (e ▸ mem_insert_of_mem (mem_singleton_self _))
      have sd : ∀ u, u ∈ D → Orth x h u → ∃ t ∈ sds x p, h ∈ t ∧ u ∈ t := by
        intro u hu o
        obtain ⟨-, ua, t, ht, ut⟩ := mem_filter.1 (mem_inter.1 hu).2
        obtain ⟨t1, k, kt, k1⟩ := mem_filter.1 ht
        have nk : k ≠ u := by rintro rfl; exact ua.1 k1
        obtain rfl := foot_unique hx S.pole ua hh k1 o (base_orth (bas x t t1) kt ut nk)
        exact ⟨t, ht, kt, ut⟩
      obtain ⟨t, ht, tht, ut⟩ := sd u mu.1 mu.2
      obtain ⟨t', ht', tht', vt⟩ := sd v mv.1 mv.2
      have s1 : 1 ≤ s h := card_pos.2 ⟨t, mem_filter.2 ⟨ht, tht⟩⟩
      by_cases s2 : 2 ≤ s h
      · omega
      have only : ∀ r ∈ sds x p, h ∈ r → r = t := fun r hr hhr =>
        card_le_one.1 (Nat.le_of_lt_succ (not_le.1 s2) : ((sds x p).filter fun t => h ∈ t).card ≤ 1) r (mem_filter.2 ⟨hr, hhr⟩) t (mem_filter.2 ⟨ht, tht⟩)
      obtain rfl := only t' ht' tht'
      have t1 := (mem_filter.1 ht).1
      have au := da u (by simp [d, mu.1])
      have av := da v (by simp [d, mv.1])
      have hu : h ≠ u := by rintro rfl; exact au.1 hh
      have hv : h ≠ v := by rintro rfl; exact av.1 hh
      have et : ({h, u, v} : Finset V) = t' := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        · rw [(bas x t' t1).2, card_insert_of_notMem (by simp [hu, hv]), card_pair uv]
      have hb : h ∈ thin x p := by
        refine mem_filter.2 ⟨mem_univ _, hh, u, v, et ▸ t1, (mem_filter.1 (mem_inter.1 mu.1).1).2,
          (mem_filter.1 (mem_inter.1 mv.1).1).2, hu, hv, fun w o ⟨r, hr, wr⟩ => ?_⟩
        by_contra hw; push Not at hw
        rcases S.act_or w with hw1 | wa
        · -- a horizontal neighbour: then the mate is different
          have m := mate_mates hh
          have c : ∃ k, Horizontal x p k ∧ Orth x h k := ⟨w, hw1, o⟩
          have em : mate x p h = c.choose := by unfold mate; rw [dite_eq_left c]
          have := c.choose_spec.2
          rw [← em, n] at this
          exact orth_ne hx this rfl
        by_cases hr' : ∃ k ∈ r, Horizontal x p k
        · obtain ⟨k, kr, k1⟩ := hr'
          have nk : k ≠ w := by rintro rfl; exact wa.1 k1
          obtain rfl := foot_unique hx S.pole wa hh k1 o (base_orth (bas x r hr) kr wr nk)
          have er := only r (mem_filter.2 ⟨hr, h, kr, hh⟩) kr
          rw [er, ← et] at wr
          simp only [mem_insert, mem_singleton] at wr
          rcases wr with rfl | rfl | rfl
          · exact nk rfl
          · exact hw.1 rfl
          · exact hw.2 rfl
        · have wA : M x p w ≠ 0 := by
            push Not at hr'
            exact card_ne_zero.2 ⟨r, mem_filter.2 ⟨mem_untouched.2 ⟨hr, hr'⟩, wr⟩⟩
          have h3 : ∑ z ∈ ({u, v, w} : Finset V), M x p z ≤ ∑ z with Orth x h z, M x p z :=
            sum_le_sum_of_subset fun z hz => by
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact mem_filter.2 ⟨mem_univ _, mu.2⟩
              · exact mem_filter.2 ⟨mem_univ _, mv.2⟩
              · exact mem_filter.2 ⟨mem_univ _, o⟩
          rw [sum_insert (by simp [uv, hw.1.symm]), sum_pair hw.2.symm, M1 u (mem_filter.1 (mem_inter.1 mu.1).1).2,
            M1 v (mem_filter.1 (mem_inter.1 mv.1).1).2] at h3
          have := S.le_around hh; omega
      have : β h = 1 := ite_eq_left hb
      omega
    · have := S.two hh n d da
      have h3 : ∑ u with u ∈ around x p h, d u ≤ 2 := (sum_le_sum fun u _ => dM u).trans (S.around_le hh)
      omega
  rw [← mul_sum, S.fibres d da, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at key
  have k1 : ∑ u with ∃ h, Horizontal x p h ∧ Orth x h u, d u = D.card := by
    rw [card_eq_sum_ones]; symm
    have : ∑ u ∈ D, 1 = ∑ u ∈ D, d u := sum_congr rfl fun u hu => by simp [d, hu]
    rw [this]
    refine sum_subset (fun u hu => mem_filter.2 ⟨mem_univ _, nb u hu⟩) fun u _ hu => by simp [d, hu]
  have k2 : ∑ h ∈ hors x p, s h ≤ (sds x p).card := by
    simp only [s, card_filter]
    rw [sum_comm, card_eq_sum_ones]
    refine sum_le_sum fun t ht => ?_
    rw [← card_filter, card_le_one]
    intro h hh k hk
    obtain ⟨a1, a2⟩ := mem_filter.1 hh
    obtain ⟨b1, b2⟩ := mem_filter.1 hk
    exact S.one_hor (mem_filter.1 ht).1 a2 b2 (mem_hors.1 a1) (mem_hors.1 b1)
  have k3 : ∑ h ∈ hors x p, β h ≤ (thin x p).card := by
    simp only [β]; rw [← card_filter]; exact card_le_card fun h hh => (mem_filter.1 hh).2
  have k4 : (ancs x p \ opts x p).card + D.card = 18 := by rw [← c18]; exact card_sdiff_add_card_inter _ _
  have b5 := S.rays
  have b6 := S.card_sds
  rw [k1] at key
  omega

end ExternalSeven
