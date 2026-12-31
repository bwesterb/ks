import ThreeCuts.Cases
import DirectedContacts.Main

/-!
# The local rules (section 4 of 056as)

General statements, for any Kochen-Specker system and any number `T` of bases: `cut_sum_general`, `tight_cut`, `no_target`, `blocker`, `pair_bound`.
Then `Fr.localRules`: all rules of section 4 in the situation of the theorem.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open TwoThreefold hiding sides triples
open CommonMate
open TwoHighStars (Geo sides triples axial untouched geo base_private cost_mate cost_extra cost_sum_le together_symm sharedMates)

namespace ThreeCuts

open Place

variable {V : Type} [Fintype V] {x : V → E} {a b h u v w : V} {e : Fin 3 → E}

local notation "𝔾" => orthGraph x

lemma bow (hK : IsKS x) : BowTies.IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩

/-! ### 057zg in terms of `r` and `k` -/

/-- **"The local result gives `r + k ≤ T - 6` when `r ≤ 2`."** -/
theorem load_low (H : SixLow) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) (hv : mul 𝔾 v ≤ 2) : load 𝔾 v + mul 𝔾 v + 6 ≤ (bases 𝔾).card := by
  have k := H x hK h30 (x v) (hK.ne_zero v) fun u ⟨r, hr⟩ => by
    by_cases e : v = u
    · exact e ▸ hv
    · exact absurd hr (hK.not_parallel v u e r)
  rw [← free_eq (bow hK)] at k
  have := untouched_count (bow hK) v
  omega

/-- **The theorem of 057zg for two rays not at a right angle, from its local result**: `r(a) + r(b) ≤ T - 6`.  With 024d if their common perpendicular is a ray. -/
theorem pair_bound (H : SixLow) (hK : IsKS x) (h30 : Fintype.card V ≤ 30) (hb : Act 𝔾 a b) : mul 𝔾 a + mul 𝔾 b + 6 ≤ (bases 𝔾).card := by
  obtain ⟨e, he, pa, s, pb⟩ := exists_frame hK hb.1.symm hb.2
  have P := geo hK he
  have dAB : Disjoint ((bases 𝔾).filter fun t => a ∈ t) ((bases 𝔾).filter fun t => b ∈ t) := Finset.disjoint_left.2 fun t h1 h2 =>
    hb.2 (adj_mem (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2 hb.1.symm)
  set U := untouched 𝔾 (placeOf x e) 2 with hU
  have dU : Disjoint ((bases 𝔾).filter (fun t => a ∈ t) ∪ (bases 𝔾).filter fun t => b ∈ t) U := Finset.disjoint_left.2 fun t h1 h2 => by
    obtain ⟨-, h2⟩ := Finset.mem_filter.1 h2
    rcases Finset.mem_union.1 h1 with h | h
    exacts [(h2 a (Finset.mem_filter.1 h).2).1 0 pa, (h2 b (Finset.mem_filter.1 h).2).2 s pb]
  have sub : (bases 𝔾).filter (fun t => a ∈ t) ∪ (bases 𝔾).filter (fun t => b ∈ t) ∪ U ⊆ bases 𝔾 :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have c := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dU, Finset.card_union_of_disjoint dAB] at c
  have ca : ((bases 𝔾).filter fun t => a ∈ t).card = mul 𝔾 a := rfl
  have cb : ((bases 𝔾).filter fun t => b ∈ t).card = mul 𝔾 b := rfl
  by_cases low : ∀ v, (∃ r : ℝ, x v = r • e 2) → mul 𝔾 v ≤ 2
  · have k := H x hK h30 (e 2) (he.ne_zero 2) low
    rw [← untouched_dir hK he, ← hU] at k
    omega
  · -- `h` is on the common perpendicular, in at least three bases; one of them contains neither `a` nor `b`
    push Not at low
    obtain ⟨h, ⟨r, hr⟩, h3⟩ := low
    have ph := axis_of_line hK he hr
    have ha := (P.axis_axis ph pa).2 (by decide)
    have hb' := (P.axis_plane ph pb).2 rfl
    have f5 := five_free hK h30 h
    rw [P.free_eq ph, ← hU] at f5
    have t2 : ((bases 𝔾).filter fun t => h ∈ t ∧ (a ∈ t ∨ b ∈ t)).card ≤ 2 := by
      have e' : (bases 𝔾).filter (fun t => h ∈ t ∧ (a ∈ t ∨ b ∈ t)) = (bases 𝔾).filter (fun t => h ∈ t ∧ a ∈ t) ∪ (bases 𝔾).filter fun t => h ∈ t ∧ b ∈ t := by
        ext t; simp only [Finset.mem_filter, Finset.mem_union]; tauto
      have one : ∀ c, (𝔾).Adj h c → ((bases 𝔾).filter fun t => h ∈ t ∧ c ∈ t).card ≤ 1 := fun c o => Finset.card_le_one.2 fun s hs t ht => by
        obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hs
        obtain ⟨h4, h5, h6⟩ := Finset.mem_filter.1 ht
        exact base_eq (noSquare hK) h1 h4 o.ne h2 h3 h5 h6
      rw [e']
      have := Finset.card_union_le ((bases 𝔾).filter fun t => h ∈ t ∧ a ∈ t) ((bases 𝔾).filter fun t => h ∈ t ∧ b ∈ t)
      have := one a ha
      have := one b hb'
      omega
    obtain ⟨t, ht, k⟩ : ∃ t ∈ bases 𝔾, h ∈ t ∧ a ∉ t ∧ b ∉ t := by
      by_contra hno
      push Not at hno
      have : mul 𝔾 h ≤ ((bases 𝔾).filter fun t => h ∈ t ∧ (a ∈ t ∨ b ∈ t)).card := Finset.card_le_card fun t ht => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
        refine Finset.mem_filter.2 ⟨h1, h2, ?_⟩
        by_cases q : a ∈ t
        exacts [Or.inl q, Or.inr (hno t h1 h2 q)]
      omega
    have nt : t ∉ (bases 𝔾).filter (fun t => a ∈ t) ∪ (bases 𝔾).filter (fun t => b ∈ t) ∪ U := fun q => by
      rcases Finset.mem_union.1 q with q | q
      · rcases Finset.mem_union.1 q with q | q
        exacts [k.2.1 (Finset.mem_filter.1 q).2, k.2.2 (Finset.mem_filter.1 q).2]
      · exact ((Finset.mem_filter.1 q).2 h k.1).1 2 ph
    have c' := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨sub, fun q => nt (by rw [q]; exact ht)⟩)
    rw [Finset.card_union_of_disjoint dU, Finset.card_union_of_disjoint dAB] at c'
    omega

/-! ### The two cuts -/

/-- **"On a cut `(h, v, w)`"**: `r(v) + r(w) + r(X) ≤ r(h) + k(h) + 1`, for every system.  At thirteen bases with `r(X) = 4` and `r(h) + k(h) ≤ 7` this is `r(v) + r(w) ≤ 4`. -/
theorem cut_sum_general (hB : {h, v, w} ∈ cuts 𝔾 a) (o : (𝔾).Adj a h) :
    mul 𝔾 v + mul 𝔾 w + mul 𝔾 a ≤ load 𝔾 h + mul 𝔾 h + 1 := by
  obtain ⟨hb, ha, -⟩ := mem_cuts.1 hB
  obtain ⟨hv, hw, vw⟩ := triad hb
  have av : a ≠ v := by rintro rfl; exact ha (by simp)
  have aw : a ≠ w := by rintro rfl; exact ha (by simp)
  have k := cost_sum_le (G := 𝔾) (v := h) (S := {a, v, w}) (by
    intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl; exacts [o.symm, hv, hw])
  rw [Finset.sum_insert (by simp [av, aw]), Finset.sum_pair vw.ne, cost_mate (v := h) (w := v) (tog hb (by simp) (by simp)),
    cost_mate (v := h) (w := w) (tog hb (by simp) (by simp))] at k
  have m1 : 1 ≤ mul 𝔾 v := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hb, by simp⟩⟩
  have m2 : 1 ≤ mul 𝔾 w := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hb, by simp⟩⟩
  by_cases t : Together 𝔾 h a
  · rw [cost_mate t] at k
    obtain ⟨s, hs, s1, s2⟩ := t
    have : 1 < mul 𝔾 h := Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨hs, s1⟩, _, Finset.mem_filter.2 ⟨hb, by simp⟩, fun q => ha (q ▸ s2)⟩
    omega
  · rw [cost_extra t] at k
    have : 1 ≤ mul 𝔾 h := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hb, by simp⟩⟩
    omega

/-- **"In 056y the value seven requires a common mate with `X`, hence a cut.  Equality at `u` would require a further contribution at that mate"**: if `r(u) + k(u)` has the largest value
`T - 2 - r(X)` of 056y, then `u` is in a cut `{u, h, w}` with `r(u) + r(w) + r(X) ≤ r(h) + k(h)`: one less than `cut_sum_general` allows. -/
theorem tight_cut (hK : IsKS x) (hu : Act 𝔾 a u) (ht : load 𝔾 u + mul 𝔾 u + mul 𝔾 a + 2 = (bases 𝔾).card) :
    ∃ h w, {h, u, w} ∈ cuts 𝔾 a ∧ (𝔾).Adj a h ∧ mul 𝔾 u + mul 𝔾 w + mul 𝔾 a ≤ load 𝔾 h + mul 𝔾 h := by
  have hx := bow hK
  have s := second_inequality hK (act_symm hu)
  have m := le_max_left (load 𝔾 u) (load 𝔾 a)
  have b1 := share_le (x := x) u a
  have b2 := share_le (x := x) a u
  have b : both 𝔾 u a = 2 := by unfold both at s ⊢; omega
  have T : Tight 𝔾 u a := (tight_iff hx).2 (by omega)
  have s1 : share 𝔾 u a = 1 := by unfold both at b; omega
  unfold share at s1
  split_ifs at s1 with s2
  obtain ⟨h, ⟨o, t⟩, oh⟩ := s2
  obtain ⟨B, hB, uB, hB'⟩ := t
  obtain ⟨w, rfl, uh, uw, hw⟩ := mem_pair hB uB hB' o.ne
  have na : a ∉ ({u, h, w} : Finset V) := fun q => by
    by_cases e : a = u
    · exact hu.1 e.symm
    · exact hu.2 (adj_mem hB q uB e)
  have c := (equality_loads hx (QuadrantSwitches.ks_cannotBeZero hK u).2 (act_symm hu) hB oh T).1
  refine ⟨h, w, mem_cuts.2 ⟨by rw [Finset.insert_comm]; exact hB, by rw [Finset.insert_comm]; exact na, h, by simp, oh⟩, oh, ?_⟩
  have m1 : 1 ≤ mul 𝔾 u := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hB, uB⟩⟩
  have m2 : 1 ≤ mul 𝔾 w := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hB, by simp⟩⟩
  by_cases t : Together 𝔾 h a
  · rw [cost_mate t] at c
    obtain ⟨s, hs, s1, s2⟩ := t
    have : 1 < mul 𝔾 h := Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨hs, s1⟩, _, Finset.mem_filter.2 ⟨hB, hB'⟩, fun q => na (q ▸ s2)⟩
    omega
  · rw [cost_extra t] at c
    have : 1 ≤ mul 𝔾 h := Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨hB, hB'⟩⟩
    omega

/-- A ray that is active for `X` is in at most one cut, and that cut contains the common perpendicular. -/
lemma cut_unique (hK : IsKS x) (hu : Act 𝔾 a u) {s t : Finset V} (hs : s ∈ cuts 𝔾 a) (ht : t ∈ cuts 𝔾 a) (us : u ∈ s) (ut : u ∈ t) : s = t := by
  obtain ⟨hs, -, h, h1, h2⟩ := mem_cuts.1 hs
  obtain ⟨ht, -, h', h3, h4⟩ := mem_cuts.1 ht
  have n1 : u ≠ h := by rintro rfl; exact hu.2 h2
  have n2 : u ≠ h' := by rintro rfl; exact hu.2 h4
  obtain rfl := normal_unique (bow hK) hu.1 h2 (adj_mem hs us h1 n1) h4 (adj_mem ht ut h3 n2)
  exact base_eq (noSquare hK) hs ht n1 us h1 ut h3

/-! ### The private ray with one extra neighbour; active blockers -/

/-- **"Its target cannot be perpendicular to `X`"**: `X` in all bases but nine, `v` in one base with exactly one extra neighbour `w`; then `w` is not at a right angle to `X`.  Any number of bases;
no criticality. -/
theorem no_target (hK : IsKS x) (h9 : (bases 𝔾).card = mul 𝔾 a + 9) (va : v ≠ a) (hv : mul 𝔾 v = 1) (h1 : extraDeg 𝔾 v = 1) (hw : Extra 𝔾 v w) : ¬(𝔾).Adj w a := by
  intro wa
  obtain ⟨F, hF⟩ := Finset.card_pos.1 (by rw [← TwoHighStars.mul_def (G := 𝔾), hv]; norm_num : 0 < ((bases 𝔾).filter fun t => v ∈ t).card)
  obtain ⟨hF, vF⟩ := Finset.mem_filter.1 hF
  have nva : ¬(𝔾).Adj v a := fun o => hw.2 ⟨_, triangle hw.1 o wa, by simp, by simp⟩
  have aF : a ∉ F := fun q => nva (adj_mem hF vF q va)
  have hFm : F ∈ DirectedContacts.missing x a := DirectedContacts.mem_missing.2 ⟨hF, aF⟩
  have c9 := DirectedContacts.card_missing (x := x) a
  obtain ⟨c, c1, c2, c3⟩ := NineRequired.exists_choice (x := x) (v := a) (F := (DirectedContacts.missing x a).erase F) ⟨hK.ne_zero, hK.not_parallel⟩
    (fun t ht => DirectedContacts.missing_base t (Finset.mem_of_mem_erase ht)) (by rw [Finset.card_erase_of_mem hFm]; omega)
  have ind : ∀ u ∈ c, ∀ v ∈ c, ¬(𝔾).Adj u v := fun u hu v hv o => c1 u hu v hv o.1 o.2
  have hit : ∀ t ∈ bases 𝔾, t ≠ F → ∃ u ∈ t, u ∈ c := fun t ht n => by
    by_cases q : a ∈ t
    · exact ⟨a, q, c2⟩
    · exact c3 t (Finset.mem_erase.2 ⟨n, DirectedContacts.mem_missing.2 ⟨ht, q⟩⟩)
  obtain ⟨t, ht, miss⟩ := unc hK c ind
  have : t = F := by
    by_contra n
    obtain ⟨u, hu, k⟩ := hit t ht n
    exact miss u hu k
  subst this
  have za : ∀ u ∈ c, ¬(𝔾).Adj v u := fun u hu o => by
    by_cases q : Together 𝔾 v u
    · obtain ⟨s, hs, vs, us⟩ := q
      exact miss u (base_private hv hs hF vs vF ▸ us) hu
    · have := Finset.card_le_one.1 h1.le u (Finset.mem_filter.2 ⟨Finset.mem_univ _, o, q⟩) w (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)
      exact ind w (this ▸ hu) a c2 wa
  obtain ⟨s, hs, miss'⟩ := unc hK (insert v c) (by
    rintro u (rfl | hu) w (rfl | hw)
    · exact fun o => o.ne rfl
    · exact za w hw
    · exact fun o => za u hu o.symm
    · exact ind u hu w hw)
  by_cases q : s = t
  · subst q; exact miss' v vF (Or.inl rfl)
  · obtain ⟨u, hu, k⟩ := hit s hs q
    exact miss' u hu (Or.inr k)

/-- **Active blockers** (056ac): `X` in all bases but nine.  In each base with an active `v` some active neighbour of `v` occurs in a base disjoint from that one. -/
theorem blocker (hK : IsKS x) (h9 : (bases 𝔾).card = mul 𝔾 a + 9) {t : Finset V} (ht : t ∈ bases 𝔾) (hv : v ∈ t) (av : Act 𝔾 a v) :
    ∃ u, Act 𝔾 a u ∧ (𝔾).Adj v u ∧ ∃ s ∈ bases 𝔾, Disjoint t s ∧ u ∈ s := by
  have hx : Cutting.IsRays x := ⟨hK.ne_zero, hK.not_parallel⟩
  have na : a ∉ t := fun q => av.2 (adj_mem ht q hv av.1.symm)
  have c9 := DirectedContacts.card_missing (x := x) a
  have k := DirectedContacts.one_le_of_nine hx DirectedContacts.missing_base (DirectedContacts.missing_forces hK a) (by omega)
    (DirectedContacts.mem_missing.2 ⟨ht, na⟩) hv fun q => av.2 ⟨av.1.symm, q⟩
  obtain ⟨u, h1, h2, s, hs, h3, h4⟩ := DirectedContacts.one_le_dirDeg.1 k
  obtain ⟨hs, as⟩ := DirectedContacts.mem_missing.1 hs
  exact ⟨u, ⟨fun q => as (q ▸ h4), fun o => h1 o.2⟩, ⟨fun q => Finset.disjoint_left.1 h3 hv (q ▸ h4), h2⟩, s, hs, h3, h4⟩

/-- **Every ray of a critical system has at least three neighbours.** -/
theorem three_nbrs (S : Thirteen x) (v : V) : 3 ≤ (𝔾).degree v := by
  obtain ⟨t, ht, vt⟩ := S.base_of v
  obtain ⟨p, hp, pv, -⟩ := third ht v v
  obtain ⟨q, hq, qv, qp⟩ := third ht v p
  obtain ⟨w, o, wp, wq⟩ : ∃ w, (𝔾).Adj v w ∧ w ≠ p ∧ w ≠ q := by
    by_cases m : mul 𝔾 v = 1
    · obtain ⟨w, o, n⟩ := private_extra S.critical S.ks m
      exact ⟨w, o, fun e => n ⟨t, ht, vt, e ▸ hp⟩, fun e => n ⟨t, ht, vt, e ▸ hq⟩⟩
    · have := S.one_le v
      obtain ⟨s, hs, n⟩ := Finset.exists_mem_ne (by omega : 1 < mul 𝔾 v) t
      obtain ⟨hs, vs⟩ := Finset.mem_filter.1 hs
      obtain ⟨w, hw, wv, -⟩ := third hs v v
      exact ⟨w, adj_mem hs vs hw wv.symm, fun e => n (base_eq (noSquare S.ks) hs ht wv.symm vs hw vt (e ▸ hp)),
        fun e => n (base_eq (noSquare S.ks) hs ht wv.symm vs hw vt (e ▸ hq))⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_eq_three.2 ⟨p, q, w, qp.symm, wp.symm, wq.symm, rfl⟩]
  refine Finset.card_le_card fun u hu => ?_
  rw [SimpleGraph.mem_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  exacts [adj_mem ht vt hp pv.symm, adj_mem ht vt hq qv.symm, o]

/-! ### All rules -/

/-- **Inequality (1)**: `r(v) + k(v) ≤ 7` for every ray. -/
theorem Few.load_one (S : Few x a) (H : SixLow) (v : V) : load 𝔾 v + mul 𝔾 v ≤ 7 := by
  have T := S.sys.thirteen
  by_cases e : v = a
  · subst e; rw [S.load_a, S.four]; norm_num
  by_cases o : (𝔾).Adj a v
  · have := load_low H S.ks S.sys.order (S.nbr_le o); omega
  · have s := second_inequality S.ks (act_symm ⟨e, o⟩)
    have m := le_max_left (load 𝔾 v) (load 𝔾 a)
    have b1 := share_le (x := x) v a
    have b2 := share_le (x := x) a v
    have := S.four
    unfold both at s; omega

/-- The value 7 at an active ray: a cut with `r + r ≤ 3`. -/
theorem Few.seven_cut (S : Few x a) (H : SixLow) (hu : Act 𝔾 a u) (h7 : 7 ≤ load 𝔾 u + mul 𝔾 u) :
    ∃ h w, {h, u, w} ∈ cuts 𝔾 a ∧ (𝔾).Adj a h ∧ mul 𝔾 u + mul 𝔾 w ≤ 3 := by
  have := S.load_one H u
  have T := S.sys.thirteen
  have f := S.four
  obtain ⟨h, w, h1, h2, h3⟩ := tight_cut S.ks hu (by omega)
  have := S.load_one H h
  exact ⟨h, w, h1, h2, by omega⟩

/-- **"The two cuts."** -/
theorem Few.cut_sum (S : Few x a) (H : SixLow) (hB : {h, v, w} ∈ cuts 𝔾 a) (o : (𝔾).Adj a h) :
    mul 𝔾 v + mul 𝔾 w ≤ 4 ∧ (mul 𝔾 v + mul 𝔾 w = 4 → load 𝔾 v + mul 𝔾 v ≤ 6 ∧ load 𝔾 w + mul 𝔾 w ≤ 6) := by
  have g := cut_sum_general hB o
  have l := S.load_one H h
  have f := S.four
  obtain ⟨hb, ha, -⟩ := mem_cuts.1 hB
  obtain ⟨hv, hw, vw⟩ := triad hb
  have key : ∀ {v w}, {h, v, w} ∈ cuts 𝔾 a → (𝔾).Adj h v → (𝔾).Adj h w → (𝔾).Adj v w → mul 𝔾 v + mul 𝔾 w = 4 → load 𝔾 v + mul 𝔾 v ≤ 6 := by
    intro v w hB hv hw vw e
    obtain ⟨-, ha, -⟩ := mem_cuts.1 hB
    have av : Act 𝔾 a v := ⟨fun q => ha (by simp [q]), fun q => hv.ne (one_horizontal S.ks hB (by simp) (by simp) o q)⟩
    by_contra n
    obtain ⟨h', w', h1, h2, h3⟩ := S.seven_cut H av (by omega)
    have eq := cut_unique S.ks av hB h1 (by simp) (by simp)
    have hh : h' = h := one_horizontal S.ks h1 (by simp) (by rw [← eq]; simp) h2 o
    subst hh
    obtain ⟨-, k2, k3⟩ := triad (mem_cuts.1 h1).1
    have : w' ∈ ({h', v, w} : Finset V) := by rw [eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with q | q | q
    exacts [k2.ne q.symm, k3.ne q.symm, by subst q; omega]
  refine ⟨by omega, fun e => ⟨key hB hv hw vw e, key ?_ hw hv vw.symm (by omega)⟩⟩
  rw [Finset.pair_comm]; exact hB

namespace Fr
variable (F : Fr x a b e)
include F

/-- `t ≥ 6` at all three axes: seven at `X`. -/
theorem free_six (i : Fin 3) : 6 ≤ (untouched 𝔾 (placeOf x e) i).card := by
  by_cases h : i = 0
  · subst h
    have c := F.P.free_eq F.pa
    have := untouched_count (bow F.few.ks) a
    have := F.few.load_a; have := F.few.four; have := F.few.sys.thirteen
    rw [← c]; omega
  · exact F.six i h

/-- **All local rules of section 4 hold**; `Interiors m` is 047f for `m = 15`. -/
theorem localRules (H : SixLow) {m : ℕ} (Hm : TwoHighStars.Interiors m) : LocalRules 𝔾 (placeOf x e) a m := by
  have S := F.few
  have T := S.sys.thirteen
  have f := S.four
  have hP : NineTransfer.Retained 𝔾 a (activeExtra 𝔾 a) := fun _ _ h => h
  refine ⟨S.load_one H, fun v w h => ?_, three_nbrs S.sys, fun v hv => TwoHighStars.ordinary_extra S.ks S.sys.critical (S.sys.one_le v) hv,
    fun t ht => TwoHighStars.degree_bound Hm S.ks S.sys.order ht, fun t ht => ?_, F.free_six, fun i => TwoHighStars.groups S.ks F.he i (by have := F.free_six i; omega),
    fun v w h1 h2 h3 => no_target S.ks S.nine (by rintro rfl; omega) h1 h2 h3, fun h v w hB o => S.cut_sum H hB o, fun v hv hn => ?_, fun v hv => ?_, fun u v h hu hv => ?_,
    fun t ht v hv av => blocker S.ks S.nine ht hv av⟩
  · have := pair_load_bound S.ks h.1 h.2; omega
  · have := TwoHighStars.rule_B S.ks ht; omega
  · by_contra n
    obtain ⟨h, w, h1, -, -⟩ := S.seven_cut H hv (by omega)
    exact hn _ h1 (by simp)
  · have k := NineTransfer.one_general S.ks hP hv
    have ee : HeightSupports.eps 𝔾 a v ≤ if ∃ t ∈ cuts 𝔾 a, v ∈ t then 1 else 0 := by
      unfold HeightSupports.eps
      split_ifs with q1 q2 <;> try omega
      obtain ⟨y, ⟨-, t, ht, vt, yt⟩, o⟩ := q1
      exact absurd ⟨t, mem_cuts.2 ⟨ht, fun q => hv.2 (adj_mem ht q vt hv.1.symm), y, yt, o⟩, vt⟩ q2
    unfold activeLoad; omega
  · have k := NineTransfer.pair_general S.ks hP (u := u) (v := v) ⟨h, hu, hv⟩
    unfold activeLoad; omega

end Fr
end ThreeCuts
