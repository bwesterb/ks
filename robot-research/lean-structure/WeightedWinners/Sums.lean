import WeightedWinners.Pairs

/-!
# The count at 33 extra right angles  (math-model 026d)

`Cn`: the four shared rays; `Wn`: the 16 private rays with a shared mate (*wings*); `Ln`: the nine rays of the
loose bases.  All counts are of ordered pairs.
-/

open Classical TriangleRules

namespace WeightedWinners

open EndPrices
open ThreeLoose (numExtra)

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x : V → E}

noncomputable def Cn (G : SimpleGraph V) : Finset V := Finset.univ.filter (IsShared G)
/-- A wing. -/
def Wing (G : SimpleGraph V) (v : V) : Prop := ¬IsShared G v ∧ zz G v = 1
/-- A ray of a loose base. -/
def Lo (G : SimpleGraph V) (v : V) : Prop := ¬IsShared G v ∧ zz G v = 0
noncomputable def Wn (G : SimpleGraph V) : Finset V := Finset.univ.filter (Wing G)
noncomputable def Ln (G : SimpleGraph V) : Finset V := Finset.univ.filter (Lo G)

/-- Number of extra neighbours with a property. -/
noncomputable def nb (G : SimpleGraph V) (Q : V → Prop) (v : V) : ℕ := {u ∈ partners G v | Q u}.card

lemma mem_Cn {v : V} : v ∈ Cn G ↔ IsShared G v := by simp [Cn]
lemma mem_Wn {v : V} : v ∈ Wn G ↔ Wing G v := by simp [Wn]
lemma mem_Ln {v : V} : v ∈ Ln G ↔ Lo G v := by simp [Ln]

lemma tri_adj {t : Finset V} (ht : t ∈ bases G) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (h : a ≠ b) : G.Adj a b :=
  (mem_bases.1 ht).isClique ha hb h

/-- Two joined rays with extra neighbours in the same base. -/
lemma no_two (sq : NoSquare G) {t : Finset V} (ht : t ∈ bases G) {a b u u' : V} (hab : G.Adj a b) (hu : u ∈ t)
    (hu' : u' ∈ t) (h : Partner G a u) (h' : Partner G b u') : False := by
  by_cases e : u = u'
  · subst e; exact h.2 ⟨b, hab, h'.1.symm⟩
  have huu : G.Adj u u' := (tri_adj ht hu hu' e)
  have n1 : a ≠ u' := fun e => by subst e; exact (partner_iff.1 h).2 ⟨t, ht, hu', hu⟩
  have n2 : u ≠ b := fun e => by subst e; exact (partner_iff.1 h').2 ⟨t, ht, hu, hu'⟩
  exact sq a u' u b n1 n2 h.1 hab huu.symm h'.1.symm

/-- At most one extra neighbour per base. -/
lemma at_most {t : Finset V} (ht : t ∈ bases G) (a : V) : {u ∈ t | Partner G a u}.card ≤ 1 := by
  refine Finset.card_le_one.2 fun u hu u' hu' => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hu'
  by_contra e
  exact h2.2 ⟨u', h4.1, tri_adj ht h1 h3 e⟩

/-- An even count of ordered pairs. -/
lemma even_ends (P : V → Prop) : ∃ l, ∑ v with P v, nb G P v = 2 * l := by
  let H : SimpleGraph V :=
    { Adj := fun v u => Partner G v u ∧ P v ∧ P u
      symm := ⟨fun _ _ h => ⟨partner_symm h.1, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun v h => h.1.1.ne rfl⟩ }
  refine ⟨H.edgeFinset.card, ?_⟩
  rw [← H.sum_degrees_eq_twice_card_edges, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with h
  · unfold nb partners; congr 1; ext u; simp [H, h]
  · symm; rw [Finset.card_eq_zero]; ext u; simp [H, h]

namespace Sys
variable (S : Sys G x)
include S

lemma wing_of {X v : V} (hX : IsShared G X) (h : v ∈ mates G X) : Wing G v := by
  have h1 := S.mate_private hX h
  refine ⟨h1, le_antisymm (S.zz_private h1) (Finset.card_pos.2 ⟨X, Finset.mem_filter.2 ⟨mates_symm h, hX⟩⟩)⟩

omit S in
lemma centre_of {v : V} (h : Wing G v) : ∃ X, IsShared G X ∧ v ∈ mates G X := by
  obtain ⟨X, hX⟩ := Finset.card_pos.1 (by rw [show ({u ∈ mates G v | IsShared G u}).card = 1 from h.2]; norm_num)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hX
  exact ⟨X, h2, mates_symm h1⟩

/-- Extra neighbours: shared, wings, loose. -/
lemma mm_three (v : V) : mm G v = qq G v + nb G (Wing G) v + nb G (Lo G) v := by
  have e1 := card_not (partners G v) (IsShared G)
  have e2 : {u ∈ partners G v | ¬IsShared G u}.card = nb G (Wing G) v + nb G (Lo G) v := by
    unfold nb
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩
        have := S.zz_private h2
        rcases Nat.lt_or_ge (zz G u) 1 with h | h
        · exact Or.inr ⟨h1, h2, by omega⟩
        · exact Or.inl ⟨h1, h2, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, h2.1⟩
    · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
      have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2.2; omega
  unfold mm qq
  omega

lemma card_mates {X : V} (hX : IsShared G X) : (mates G X).card = 4 := by
  obtain ⟨w, B⟩ := S.bow hX
  have : mates G X = Finset.univ.image fun p : Fin 2 × Fin 2 => w p.1 p.2 := by
    ext v; rw [B.mem]; simp [eq_comm]
  rw [this, Finset.card_image_of_injective _ fun p q h => Prod.ext (B.inj _ _ _ _ h).1 (B.inj _ _ _ _ h).2]
  rfl

lemma wings_eq : Wn G = (Cn G).biUnion (mates G) := by
  ext v
  simp only [mem_Wn, Finset.mem_biUnion, mem_Cn]
  exact ⟨centre_of, fun ⟨X, h1, h2⟩ => S.wing_of h1 h2⟩

lemma mates_disj : ∀ X ∈ Cn G, ∀ Y ∈ Cn G, X ≠ Y → Disjoint (mates G X) (mates G Y) := fun X hX Y hY hne =>
  Finset.disjoint_left.2 fun v h1 h2 => hne (S.mate_unique (mem_Cn.1 hX) (mem_Cn.1 hY) h1 h2)

lemma card_C : (Cn G).card = 4 := S.card_shared

lemma card_W : (Wn G).card = 16 := by
  rw [S.wings_eq, Finset.card_biUnion S.mates_disj, Finset.sum_congr rfl fun X hX => S.card_mates (mem_Cn.1 hX),
    Finset.sum_const, S.card_C]; rfl

/-- Private rays are wings or loose. -/
lemma sum_private {M : Type} [AddCommMonoid M] (f : V → M) :
    ∑ v with ¬IsShared G v, f v = ∑ v ∈ Wn G, f v + ∑ v ∈ Ln G, f v := by
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, mem_Wn, mem_Ln, Wing, Lo]
    refine ⟨fun h => ?_, by tauto⟩
    have := S.zz_private h
    rcases Nat.lt_or_ge (zz G v) 1 with h' | h'
    · exact Or.inr ⟨h, by omega⟩
    · exact Or.inl ⟨h, by omega⟩
  · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
    have := (mem_Wn.1 h1).2; have := (mem_Ln.1 h2).2; omega

lemma card_L : (Ln G).card = 9 := by
  have h := S.sum_private fun _ => 1
  have c := S.card_private
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  have : (Finset.univ.filter fun v => ¬IsShared G v).card = 25 := by convert c
  rw [this, S.card_W] at h; omega

/-- **A bow-tie and a loose base** have two extra pairs at most, and none if the centre has one there. -/
lemma loose_pair {X : V} (hX : IsShared G X) {t : Finset V} (ht : t ∈ bases G) :
    ∑ v ∈ mates G X, {u ∈ t | Partner G v u}.card + 2 * {u ∈ t | Partner G X u}.card ≤ 2 := by
  obtain ⟨w, B⟩ := S.bow hX
  have e : ∑ v ∈ mates G X, {u ∈ t | Partner G v u}.card =
      ∑ i, ∑ j, {u ∈ t | Partner G (w i j) u}.card := by
    have : mates G X = Finset.univ.image fun p : Fin 2 × Fin 2 => w p.1 p.2 := by
      ext v; rw [B.mem]; simp [eq_comm]
    rw [this, Finset.sum_image fun p _ q _ h => Prod.ext (B.inj _ _ _ _ h).1 (B.inj _ _ _ _ h).2,
      Fintype.sum_prod_type]
  have z : ∀ {a b}, G.Adj a b → {u ∈ t | Partner G a u}.card = 0 ∨ {u ∈ t | Partner G b u}.card = 0 := by
    intro a b hab
    by_contra hn
    push Not at hn
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.1)
    obtain ⟨u', hu'⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hn.2)
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hu'
    exact no_two S.sq ht hab h1 h3 h2 h4
  rw [e]
  simp only [Fin.sum_univ_two]
  have a0 := at_most ht (w 0 0); have a1 := at_most ht (w 0 1); have a2 := at_most ht (w 1 0)
  have a3 := at_most ht (w 1 1); have a4 := at_most ht X
  have z0 := z (B.tri 0 0 1 (by decide)); have z1 := z (B.tri 1 0 1 (by decide))
  have y0 := z (B.adj 0 0); have y1 := z (B.adj 0 1); have y2 := z (B.adj 1 0); have y3 := z (B.adj 1 1)
  omega

lemma nb_loose (v : V) : nb G (Lo G) v ≤ ∑ t ∈ (bases G).filter (fun t => dd G t = 0), {u ∈ t | Partner G v u}.card := by
  refine le_trans (Finset.card_le_card fun u hu => ?_) Finset.card_biUnion_le
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
  obtain ⟨t, ht, hut⟩ := S.loose_base h2.1 h2.2
  exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_filter.2 ⟨hut, mem_partners.1 h1⟩⟩

/-- Extra pairs of bow-ties and loose bases. -/
lemma loose_total : ∑ v ∈ Wn G, nb G (Lo G) v + 2 * ∑ X ∈ Cn G, nb G (Lo G) X ≤ 24 := by
  rw [S.wings_eq, Finset.sum_biUnion S.mates_disj, Finset.mul_sum, ← Finset.sum_add_distrib]
  have : ∀ X ∈ Cn G, ∑ v ∈ mates G X, nb G (Lo G) v + 2 * nb G (Lo G) X ≤ 6 := fun X hX => by
    have h1 := Finset.sum_le_sum fun v (_ : v ∈ mates G X) => S.nb_loose v
    rw [Finset.sum_comm] at h1
    have h2 := S.nb_loose X
    have h3 := Finset.sum_le_sum fun t (ht : t ∈ (bases G).filter fun t => dd G t = 0) =>
      S.loose_pair (mem_Cn.1 hX) (Finset.mem_filter.1 ht).1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, S.card_loose_bases] at h3
    simp only [smul_eq_mul] at h3
    omega
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, S.card_C]; norm_num

/-! ### The pairs of bow-ties -/

/-- The bow-ties of two shared rays. -/
lemma two {X Y : V} (hX : IsShared G X) (hY : IsShared G Y) (h : X ≠ Y) : ∃ w u, Two G X Y w u := by
  obtain ⟨w, B⟩ := S.bow hX
  obtain ⟨u, B'⟩ := S.bow hY
  refine ⟨w, u, S.sq, B, B', h, fun i j k l e => ?_, fun i j e => ?_, fun k l e => ?_⟩
  · exact h (S.mate_unique hX hY ((B.mem _).2 ⟨i, j, rfl⟩) ((B'.mem _).2 ⟨k, l, e⟩))
  · exact S.mate_private hX ((B.mem _).2 ⟨i, j, rfl⟩) (e ▸ hY)
  · exact S.mate_private hY ((B'.mem _).2 ⟨k, l, rfl⟩) (e ▸ hX)

/-- Wing-wing pairs belong to two different bow-ties. -/
lemma ww_le : ∑ v ∈ Wn G, nb G (Wing G) v ≤ ∑ p ∈ (Cn G).offDiag, (RR G p.1 p.2).card := by
  unfold nb
  rw [← Finset.card_sigma]
  refine le_trans ?_ Finset.card_biUnion_le
  refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h2
    obtain ⟨X, hX, a⟩ := centre_of (mem_Wn.1 h1)
    obtain ⟨Y, hY, b⟩ := centre_of h3
    have h2 := mem_partners.1 h2
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(X, Y), Finset.mem_offDiag.2 ⟨mem_Cn.2 hX, mem_Cn.2 hY, fun e => ?_⟩,
      mem_RR.2 ⟨a, b, h2⟩⟩)
    have e : X = Y := e
    subst e
    exact h2.2 ⟨X, (mem_mates.1 a).1.symm, (mem_mates.1 b).1.symm⟩
  · obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl

/-- Wing-centre pairs too. -/
lemma wc_le : ∑ v ∈ Wn G, qq G v ≤ ∑ p ∈ (Cn G).offDiag, (Arr G p.1 p.2).card := by
  unfold qq
  rw [← Finset.card_sigma]
  have e : ∀ p : V × V, (Arr G p.1 p.2).card = ((Arr G p.1 p.2) ×ˢ {p.2}).card := fun p => by simp
  rw [Finset.sum_congr rfl fun p _ => e p]
  refine le_trans ?_ Finset.card_biUnion_le
  refine Finset.card_le_card_of_injOn (fun p => (p.1, p.2)) (fun p hp => ?_) (fun p _ q _ h => ?_)
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h2
    obtain ⟨X, hX, a⟩ := centre_of (mem_Wn.1 h1)
    have h2 := mem_partners.1 h2
    refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨(X, p.2), Finset.mem_offDiag.2 ⟨mem_Cn.2 hX, mem_Cn.2 h3, fun e => ?_⟩, ?_⟩)
    · exact (partner_iff.1 h2).2 (by
        obtain ⟨-, t, ht, b, c⟩ := mem_mates.1 a
        exact ⟨t, ht, c, by rw [← show X = p.2 from e]; exact b⟩)
    · exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨a, h2⟩, by simp⟩
  · obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl

/-- A common part of two families over pairs of centres. -/
lemma pair_unique {X Y X' Y' v u : V} (hX : IsShared G X) (hY : IsShared G Y) (hX' : IsShared G X')
    (hY' : IsShared G Y') (h1 : v ∈ mates G X) (h2 : u ∈ insert Y (mates G Y)) (h3 : v ∈ mates G X')
    (h4 : u ∈ insert Y' (mates G Y')) : X = X' ∧ Y = Y' := by
  refine ⟨S.mate_unique hX hX' h1 h3, ?_⟩
  rcases Finset.mem_insert.1 h2 with rfl | h2 <;> rcases Finset.mem_insert.1 h4 with e | h4
  · exact e
  · exact absurd hY (S.mate_private hY' h4)
  · subst e; exact absurd hY' (S.mate_private hY h2)
  · exact S.mate_unique hY hY' h2 h4

/-- **The gains of the pairs are part of the gains of the wings.** -/
lemma gain_le (Om : V → V → Prop) (c : V → V) (hc : ∀ X v, IsShared G X → v ∈ mates G X → c v = X) :
    ∑ p ∈ (Cn G).offDiag, TT G x Om p.1 p.2 ≤ ∑ v ∈ Wn G, ∑ u ∈ partners G v, gain x Om (c v) v u := by
  let A : V × V → Finset (V × V) := fun p => RR G p.1 p.2 ∪ (Arr G p.1 p.2) ×ˢ {p.2}
  have mA : ∀ p ∈ (Cn G).offDiag, ∀ z ∈ A p, z.1 ∈ mates G p.1 ∧ z.2 ∈ insert p.2 (mates G p.2) ∧ Partner G z.1 z.2 := by
    rintro ⟨X, Y⟩ hp ⟨v, u⟩ hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨h1, h2, h3⟩ := mem_RR.1 hz
      exact ⟨h1, Finset.mem_insert_of_mem h2, h3⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hz
      obtain rfl : u = Y := by simpa using h2
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
      exact ⟨h3, Finset.mem_insert_self _ _, h4⟩
  have e : ∀ p ∈ (Cn G).offDiag, TT G x Om p.1 p.2 = ∑ z ∈ A p, gain x Om (c z.1) z.1 z.2 := by
    rintro ⟨X, Y⟩ hp
    obtain ⟨hX, hY, hne⟩ := Finset.mem_offDiag.1 hp
    have hX := mem_Cn.1 hX; have hY := mem_Cn.1 hY
    rw [Finset.sum_union, Finset.sum_product]
    · unfold TT
      refine congr_arg₂ _ (Finset.sum_congr rfl fun z hz => ?_) (Finset.sum_congr rfl fun z hz => ?_)
      · rw [hc X z.1 hX (mem_RR.1 (show (z.1, z.2) ∈ RR G X Y from hz)).1]
      · rw [Finset.sum_singleton, hc X z hX (Finset.mem_filter.1 hz).1]
    · refine Finset.disjoint_left.2 fun z h1 h2 => ?_
      have h1 := (mem_RR.1 (show (z.1, z.2) ∈ RR G X Y from h1)).2.1
      have h2 : z.2 = Y := by simpa using (Finset.mem_product.1 h2).2
      rw [h2] at h1
      exact (mem_mates.1 h1).1.ne rfl
  rw [Finset.sum_congr rfl e, ← Finset.sum_biUnion, Finset.sum_sigma']
  · have i : ∑ q ∈ (Wn G).sigma (fun v => partners G v), gain x Om (c q.1) q.1 q.2 =
        ∑ z ∈ ((Wn G).sigma fun v => partners G v).image (fun q => (q.1, q.2)), gain x Om (c z.1) z.1 z.2 := by
      rw [Finset.sum_image]
      rintro ⟨p1, p2⟩ _ ⟨q1, q2⟩ _ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
    rw [i]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => gain_nonneg _ _ _ _
    obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨h1, h2, h3⟩ := mA p hp z hz
    refine Finset.mem_image.2 ⟨⟨z.1, z.2⟩, Finset.mem_sigma.2 ⟨mem_Wn.2 (S.wing_of (mem_Cn.1 (Finset.mem_offDiag.1 hp).1) h1),
      mem_partners.2 h3⟩, rfl⟩
  · intro p hp q hq hne
    refine Finset.disjoint_left.2 fun z h1 h2 => hne ?_
    obtain ⟨a1, a2, -⟩ := mA p hp z h1
    obtain ⟨b1, b2, -⟩ := mA q hq z h2
    obtain ⟨p1, p2, -⟩ := Finset.mem_offDiag.1 hp
    obtain ⟨q1, q2, -⟩ := Finset.mem_offDiag.1 hq
    obtain ⟨c1, c2⟩ := S.pair_unique (mem_Cn.1 p1) (mem_Cn.1 p2) (mem_Cn.1 q1) (mem_Cn.1 q2) a1 a2 b1 b2
    exact Prod.ext c1 c2

/-- Omitted ends between wings. -/
lemma om_le (Om : V → V → Prop) :
    ∑ p ∈ (Cn G).offDiag, om G Om p.1 p.2 ≤ ∑ v ∈ Wn G, (Finset.univ.filter fun u => Wing G u ∧ Om v u).card := by
  unfold om
  rw [← Finset.card_biUnion, ← Finset.card_sigma]
  · refine Finset.card_le_card_of_injOn (fun z => ⟨z.1, z.2⟩) (fun z hz => ?_) fun p _ q _ h => ?_
    · obtain ⟨p, hp, hz⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hz)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
      obtain ⟨a, b, -⟩ := mem_RR.1 (show (z.1, z.2) ∈ RR G p.1 p.2 from h1)
      obtain ⟨p1, p2, -⟩ := Finset.mem_offDiag.1 hp
      exact Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨mem_Wn.2 (S.wing_of (mem_Cn.1 p1) a),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, S.wing_of (mem_Cn.1 p2) b, h2⟩⟩)
    · simp only [Sigma.mk.injEq, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
  · intro p hp q hq hne
    refine Finset.disjoint_left.2 fun z h1 h2 => hne ?_
    obtain ⟨a1, a2, -⟩ := mem_RR.1 (show (z.1, z.2) ∈ RR G p.1 p.2 from (Finset.mem_filter.1 h1).1)
    obtain ⟨b1, b2, -⟩ := mem_RR.1 (show (z.1, z.2) ∈ RR G q.1 q.2 from (Finset.mem_filter.1 h2).1)
    obtain ⟨p1, p2, -⟩ := Finset.mem_offDiag.1 hp
    obtain ⟨q1, q2, -⟩ := Finset.mem_offDiag.1 hq
    obtain ⟨c1, c2⟩ := S.pair_unique (mem_Cn.1 p1) (mem_Cn.1 p2) (mem_Cn.1 q1) (mem_Cn.1 q2) a1
      (Finset.mem_insert_of_mem a2) b1 (Finset.mem_insert_of_mem b2)
    exact Prod.ext c1 c2

/-- Shared rays at a right angle. -/
lemma cc_eq : ∑ p ∈ (Cn G).offDiag, (if G.Adj p.1 p.2 then 1 else 0) = ∑ X ∈ Cn G, qq G X := by
  unfold qq
  rw [← Finset.card_filter, ← Finset.card_sigma]
  refine Finset.card_bij (fun z _ => ⟨z.1, z.2⟩) (fun z hz => ?_) (fun p _ q _ h => ?_) fun q hq => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    obtain ⟨p1, p2, hne⟩ := Finset.mem_offDiag.1 h1
    refine Finset.mem_sigma.2 ⟨p1, Finset.mem_filter.2 ⟨mem_partners.2 (partner_iff.2 ⟨h2, fun ⟨t, ht, a, b⟩ => ?_⟩), mem_Cn.1 p2⟩⟩
    exact hne (S.shared_eq ht a b (mem_Cn.1 p1) (mem_Cn.1 p2))
  · simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact Prod.ext h.1 h.2
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hq
    obtain ⟨h2, h3⟩ := Finset.mem_filter.1 h2
    have h2 := (mem_partners.1 h2).1
    exact ⟨(q.1, q.2), Finset.mem_filter.2 ⟨Finset.mem_offDiag.2 ⟨h1, mem_Cn.2 h3, h2.ne⟩, h2⟩, rfl⟩

/-- **The gains of all pairs**, for `L` between 177 and 333. -/
lemma pairs_total {Om : V → V → Prop} (hO : ∀ v z, Om v z → ¬IsShared G z) {L : ℝ} (L0 : 177 ≤ L) (L1 : L ≤ 333) :
    L * ((∑ p ∈ (Cn G).offDiag, (RR G p.1 p.2).card : ℕ) - 24 + 2 * (∑ X ∈ Cn G, qq G X : ℕ)) +
      666 * (∑ p ∈ (Cn G).offDiag, (Arr G p.1 p.2).card : ℕ) - 352 * (∑ p ∈ (Cn G).offDiag, om G Om p.1 p.2 : ℕ) ≤
      2000 * ∑ p ∈ (Cn G).offDiag, TT G x Om p.1 p.2 := by
  have sw : ∀ {M : Type} [AddCommMonoid M] (f : V → V → M),
      ∑ p ∈ (Cn G).offDiag, f p.2 p.1 = ∑ p ∈ (Cn G).offDiag, f p.1 p.2 := fun f => by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun p hp => ?_) fun _ _ => rfl
    · obtain ⟨p1, p2, hne⟩ := Finset.mem_offDiag.1 hp
      exact Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1
    · obtain ⟨p1, p2, hne⟩ := Finset.mem_offDiag.1 hp
      exact ⟨(p.2, p.1), Finset.mem_offDiag.2 ⟨p2, p1, hne.symm⟩, rfl⟩
  have key : ∀ p ∈ (Cn G).offDiag, L * ((RR G p.1 p.2).card - 2 + 2 * ((if G.Adj p.1 p.2 then 1 else 0 : ℕ) : ℝ)) +
      333 * ((Arr G p.1 p.2).card + (Arr G p.2 p.1).card) - 176 * ((om G Om p.1 p.2 : ℝ) + om G Om p.2 p.1) ≤
      1000 * (TT G x Om p.1 p.2 + TT G x Om p.2 p.1) := by
    rintro ⟨X, Y⟩ hp
    obtain ⟨hX, hY, hne⟩ := Finset.mem_offDiag.1 hp
    have hX := mem_Cn.1 hX; have hY := mem_Cn.1 hY
    obtain ⟨w, u, H⟩ := S.two hX hY hne
    have t0 : 0 ≤ TT G x Om X Y + TT G x Om Y X := add_nonneg (TT_nonneg _ _) (TT_nonneg _ _)
    simp only
    split_ifs with h
    · have r0 : (RR G X Y).card = 0 := by
        refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
        obtain ⟨h1, h2, h3⟩ := mem_RR.1 (show (z.1, z.2) ∈ RR G X Y from hz)
        obtain ⟨i, j, e1⟩ := (H.bX.mem _).1 h1
        obtain ⟨k, l, e2⟩ := (H.bY.mem _).1 h2
        rw [e1, e2] at h3
        exact H.joined' h h3.1
      have r1 : (Arr G X Y).card = 0 := by
        refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hz
        obtain ⟨i, j, rfl⟩ := (H.bX.mem _).1 h1
        exact H.swap.joined h.symm h3.1.symm
      have r2 : (Arr G Y X).card = 0 := by
        refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun z hz => ?_)
        obtain ⟨h1, h3⟩ := Finset.mem_filter.1 hz
        obtain ⟨i, j, rfl⟩ := (H.bY.mem _).1 h1
        exact H.joined h h3.1.symm
      rw [r0, r1, r2]
      have o1 : (0:ℝ) ≤ om G Om X Y := Nat.cast_nonneg _
      have o2 : (0:ℝ) ≤ om G Om Y X := Nat.cast_nonneg _
      push_cast; linarith
    · have := pair_gain S.emb H hO hX hY L0 L1
      push_cast at this ⊢; linarith
  have s := Finset.sum_le_sum key
  have c12 : (Cn G).offDiag.card = 12 := by rw [Finset.offDiag_card, S.card_C]
  have cc : ((∑ p ∈ (Cn G).offDiag, (if G.Adj p.1 p.2 then 1 else 0) : ℕ) : ℝ) = (∑ X ∈ Cn G, qq G X : ℕ) :=
    congrArg _ S.cc_eq
  have w1 := sw fun X Y => ((Arr G X Y).card : ℝ)
  have w2 := sw fun X Y => (om G Om X Y : ℝ)
  have w3 := sw fun X Y => TT G x Om X Y
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, c12, nsmul_eq_mul] at s
  rw [w1, w2, w3] at s
  push_cast at cc s ⊢
  rw [cc] at s
  linarith

end Sys

end WeightedWinners
