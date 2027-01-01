import TwoColumns.FewRigid

/-!
# Four common rays with at most three independent labels (057zzbi, section 5)

READ THIS.  `four_marks`: impossible, from the search of section 6 (`OppositeSearch`) in the case of the rigid side with its three terminals and a fourth ray (`rigid_four`).
-/

open scoped InnerProductSpace
open TriangleRules Finset Classical
open SevenAndThree (RealRays NoSquare noSquare third same)
open ParityBlocks
open SelectionCode (Sides SideCol)

namespace TwoColumns

variable {V : Type} {x : V → E} {A B S R : Finset V} {g : V → F3}

theorem parity4 {a b c e : V} (ab : a ≠ b) (ac : a ≠ c) (ae : a ≠ e) (bc : b ≠ c) (be : b ≠ e) (ce : c ≠ e) (d : Set V) :
    (({a, b, c, e} : Finset V).filter (· ∈ d)).card % 2 = 0 ↔ (decide (a ∈ d) ^^ decide (b ∈ d) ^^ decide (c ∈ d) ^^ decide (e ∈ d)) = false := by
  rw [filter_insert, filter_insert, filter_insert, filter_singleton]
  by_cases h1 : a ∈ d <;> by_cases h2 : b ∈ d <;> by_cases h3 : c ∈ d <;> by_cases h4 : e ∈ d <;> simp [h1, h2, h3, h4, ab, ac, ae, bc, be, ce]

section
variable [Fintype V] (I : CutInputs) (c : Cut x A B)
include I c

/-- A basis and a further ray: two of the three choices on each side, with the further ray 0. -/
theorem base_four {T : Finset V} {y : V} (hT : (orthGraph x).IsNClique 3 T) (yT : y ∉ T) (e : A ∩ B = insert y T) : False := by
  have tR : T ⊆ A ∩ B := e ▸ subset_insert y T
  have yR : y ∈ A ∩ B := e ▸ mem_insert_self y T
  have r := c.rays
  have two : ∀ {S : Finset V}, S.card ≤ 18 → T ⊆ S → y ∈ S → 2 ≤ (T.filter fun a => ∃ d, SideCol x S d ∧ y ∉ d ∧ a ∈ d).card := by
    intro S n tS yS
    have f2 := (SelectionCode.sides_few I.searches ⟨r.1, r.2⟩ n).2.1
    have other : ∀ a ∈ T, ∃ b ∈ T.filter (fun a => ∃ d, SideCol x S d ∧ y ∉ d ∧ a ∈ d), b ≠ a := fun a ha => by
      obtain ⟨d, hd, h1, h2⟩ := f2 y yS a (tS ha) fun e => yT (e ▸ ha)
      obtain ⟨b, hb, bd⟩ := hit_base hd tS hT
      exact ⟨b, mem_filter.2 ⟨hb, d, hd, h1, bd⟩, fun e => h2 (e ▸ bd)⟩
    obtain ⟨a, ha⟩ := card_pos.1 (by rw [hT.card_eq]; norm_num : 0 < T.card)
    obtain ⟨b, hb, -⟩ := other a ha
    obtain ⟨b', hb', n⟩ := other b (mem_filter.1 hb).1
    exact one_lt_card.2 ⟨b', hb', b, hb, n⟩
  have p1 := two c.left (tR.trans inter_subset_left) (mem_inter.1 yR).1
  have p2 := two c.right (tR.trans inter_subset_right) (mem_inter.1 yR).2
  obtain ⟨a, ha⟩ : ((T.filter fun a => ∃ d, SideCol x A d ∧ y ∉ d ∧ a ∈ d) ∩ T.filter fun a => ∃ d, SideCol x B d ∧ y ∉ d ∧ a ∈ d).Nonempty := by
    rw [← card_pos]
    have u := card_union_add_card_inter (T.filter fun a => ∃ d, SideCol x A d ∧ y ∉ d ∧ a ∈ d) (T.filter fun a => ∃ d, SideCol x B d ∧ y ∉ d ∧ a ∈ d)
    have v := card_le_card (union_subset (filter_subset (fun a => ∃ d, SideCol x A d ∧ y ∉ d ∧ a ∈ d) T) (filter_subset (fun a => ∃ d, SideCol x B d ∧ y ∉ d ∧ a ∈ d) T))
    rw [hT.card_eq] at v; omega
  rw [mem_inter, mem_filter, mem_filter] at ha
  obtain ⟨⟨aT, d, hd, yd, ad⟩, -, d', hd', yd', ad'⟩ := ha
  refine c.glue hd hd' fun v hv => ?_
  rw [e, mem_insert] at hv
  rcases hv with rfl | hv
  · exact ⟨fun k => (yd k).elim, fun k => (yd' k).elim⟩
  · by_cases va : v = a
    · subst va; exact ⟨fun _ => ad', fun _ => ad⟩
    · have := hT.isClique aT hv (Ne.symm va)
      exact ⟨fun k => (hd.ind a ad v k this).elim, fun k => (hd'.ind a ad' v k this).elim⟩

/-- Four rays in a plane: four zeros on each side. -/
theorem plane_four {z : V} (h : ∀ v ∈ A ∩ B, (orthGraph x).Adj z v) : False := by
  have r := c.rays
  obtain ⟨d, hd, zd⟩ := (SelectionCode.sides_few I.searches ⟨r.1, r.2⟩ c.left).2.2 z
  obtain ⟨d', hd', zd'⟩ := (SelectionCode.sides_few I.searches ⟨r.1, r.2⟩ c.right).2.2 z
  exact c.glue hd hd' fun v hv => ⟨fun k => (zd v (h v hv) k).elim, fun k => (zd' v (h v hv) k).elim⟩

/-- The four rays of a prism: an even number of ones on the other side. -/
theorem quad_four {f : Fin 17 → V} (h : Prism x A f) (e : A ∩ B = quad f) : False := by
  obtain ⟨d, hd, p⟩ := odd_col I c.rays c.right (H := quad f) (e ▸ inter_subset_right)
  have q : quad f = {f 0, f 1, f 2, f 3} := by rw [quad]; simp [image_insert]
  rw [h.quad_card, q, parity4 (h.inj.ne (by decide)) (h.inj.ne (by decide)) (h.inj.ne (by decide)) (h.inj.ne (by decide)) (h.inj.ne (by decide)) (h.inj.ne (by decide))] at p
  obtain ⟨m, hm, b⟩ := even4 (spec x f) _ _ _ _ p fun ⟨s, a, b⟩ => hd.ind _ (of_decide_eq_true a) _ (of_decide_eq_true b) ((h.adj 0 3).2 (by rw [s]; decide))
  refine c.glue (h.col hm) hd fun v hv => ?_
  have g0 := bits_get b 0 rfl; have g1 := bits_get b 1 rfl; have g2 := bits_get b 2 rfl; have g3 := bits_get b 3 rfl
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g0 g1 g2 g3
  have fin : ∀ {i : Fin 17}, decide (f i ∈ d) = m.testBit i.1 → (f i ∈ put f m ↔ f i ∈ d) := fun {i} k => by rw [mem_put h.inj, ← k, decide_eq_true_eq]
  rw [e, q] at hv; simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  exacts [fin (i := 0) g0, fin (i := 1) g1, fin (i := 2) g2, fin (i := 3) g3]

theorem six_apart : ∀ e ∈ six, ∀ e' ∈ six, e.1 = e'.1 → e = e' := by decide +kernel
theorem six_ends : ∀ e ∈ six, e.2 ∈ ends3 ∧ e.1 ∉ ends3 := by decide +kernel

/-- **The rigid side, its terminals and a fourth ray**: the search of section 6. -/
theorem rigid_four {f : Fin 18 → V} (h : Rigid x A f) (r4 : (A ∩ B).card = 4) : False := by
  have PR := c.ends_marked h
  have p3 := h.ends_card
  obtain ⟨y, hy⟩ := card_eq_one.1 (by rw [card_sdiff_of_subset PR]; omega : ((A ∩ B) \ ends f).card = 1)
  obtain ⟨yR, yP⟩ := mem_sdiff.1 (hy ▸ mem_singleton_self y : y ∈ (A ∩ B) \ ends f)
  obtain ⟨m, rfl⟩ : ∃ m, f m = y := by have := (mem_inter.1 yR).1; rw [h.img] at this; simpa using this
  have mP : m ∉ ends3 := fun k => yP (mem_image_of_mem f k)
  have Re : ∀ v ∈ A ∩ B, v = f 1 ∨ v = f 2 ∨ v = f 17 ∨ v = f m := fun v hv => by
    by_cases k : v ∈ ends f
    · rw [h.ends_eq3] at k; simp only [mem_insert, mem_singleton] at k; tauto
    · exact Or.inr (Or.inr (Or.inr (mem_singleton.1 (hy ▸ mem_sdiff.2 ⟨hv, k⟩))))
  -- a colouring of `B` that is odd at the terminals is one of the six
  have key : ∀ d, SideCol x B d → (decide (f 1 ∈ d) ^^ decide (f 2 ∈ d) ^^ decide (f 17 ∈ d)) = true → ∃ e ∈ six, e.1 = m ∧ ∀ v ∈ A ∩ B, v ∈ d ↔ v = f e.2 ∨ v = f m := fun d hd p => by
    have near : ∀ i : Fin 18, near eleven m i = true → decide (f m ∈ d) = true → decide (f i ∈ d) = false := fun i n k =>
      decide_eq_false fun k' => hd.ind _ (of_decide_eq_true k) _ k' ((h.adj m i).2 n)
    rcases table6 m mP _ _ _ _ p (near 1) (near 2) (near 17) with ⟨k, hk, b⟩ | ⟨e, he, e1, b4, b1, b2, b3⟩
    · exfalso
      have g0 := bits_get b 0 rfl; have g1 := bits_get b 1 rfl; have g2 := bits_get b 2 rfl; have g3 := bits_get b 3 rfl
      simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g0 g1 g2 g3
      have fin : ∀ {i : Fin 18}, decide (f i ∈ d) = k.testBit i.1 → (f i ∈ put f k ↔ f i ∈ d) := fun {i} k => by rw [mem_put h.inj, ← k, decide_eq_true_eq]
      refine c.glue (h.col hk) hd fun v hv => ?_
      rcases Re v hv with rfl | rfl | rfl | rfl
      exacts [fin (i := 1) g0, fin (i := 2) g1, fin (i := 17) g2, fin g3]
    · refine ⟨e, he, e1, fun v hv => ?_⟩
      have n : ∀ {i : Fin 18}, i ∈ ends3 → i ≠ m := fun k k' => mP (k' ▸ k)
      have t : ∀ {i : Fin 18}, i ∈ ends3 → decide (f i ∈ d) = decide (e.2 = i) → (f i ∈ d ↔ f i = f e.2 ∨ f i = f m) := fun {i} hi k => by
        rw [h.inj.eq_iff, h.inj.eq_iff, decide_eq_decide.1 k]; simp [n hi, eq_comm]
      rcases Re v hv with rfl | rfl | rfl | rfl
      · exact t (by decide) b1
      · exact t (by decide) b2
      · exact t (by decide) b3
      · simpa using b4
  obtain ⟨d₀, hd₀, p₀⟩ := odd_col I c.rays c.right (PR.trans inter_subset_right)
  obtain ⟨⟨m', j⟩, he, rfl, -⟩ := key d₀ hd₀ ((h.parity d₀).1 p₀)
  simp only at *
  have one : ∀ d, SideCol x B d → (decide (f 1 ∈ d) ^^ decide (f 2 ∈ d) ^^ decide (f 17 ∈ d)) = true → ∀ v ∈ A ∩ B, v ∈ d ↔ v = f j ∨ v = f m' := fun d hd p => by
    obtain ⟨e, he', e1, k⟩ := key d hd p
    obtain rfl := six_apart I c _ he' _ he e1; exact k
  have jP : j ∈ ends3 := (six_ends I c _ he).1
  have jm : j ≠ m' := fun k => mP (k ▸ jP)
  have jR : f j ∈ A ∩ B := PR (mem_image_of_mem f jP)
  have cov : ∀ v, (∀ t ⊆ B, (orthGraph x).IsNClique 3 t → v ∉ t) → ∀ d, SideCol x B d → ∃ D : Set V, SideCol x B D ∧ ∀ w, w ∈ D ↔ w ∈ d ∧ w ≠ v := fun v n d hd =>
    ⟨{w | w ∈ d ∧ w ≠ v}, ⟨fun a ha => hd.sub a ha.1, fun a ha b hb => hd.ind a ha.1 b hb.1, fun t ht s => by
      obtain ⟨a, h1, h2⟩ := hd.hit t ht s; exact ⟨a, h1, h2, fun e => n t s (mem_all.1 ht) (e ▸ h1)⟩⟩, fun _ => Iff.rfl⟩
  have cu := card_union_add_card_inter A B
  have c18 : A.card = 18 := by rw [h.img, card_image_of_injective _ h.inj, card_univ, Fintype.card_fin]
  have cV := (card_le_univ (A ∪ B)).trans c.few
  refine I.opposite V x A B f m' j ⟨c.rays, h.inj, h.placed, by convert h.img, he, ?_, by omega, fun a b k => c.sides.inside a b k, fun v vB hv => ?_, fun v vB vA => ?_, fun d hd o v hv => ?_⟩
  · have : A ∩ B = {f 1, f 2, f 17, f m'} := by
      ext v; simp only [mem_insert, mem_singleton]
      refine ⟨Re v, ?_⟩
      have := h.ends_eq3
      rintro (rfl | rfl | rfl | rfl)
      exacts [PR (by rw [this]; simp), PR (by rw [this]; simp), PR (by rw [this]; simp), yR]
    convert this
  · -- the covered rays
    by_contra n
    have n : ∀ t ⊆ B, (orthGraph x).IsNClique 3 t → v ∉ t := fun t s ht k => n ⟨t, ht, k, s⟩
    rcases hv with vA | rfl | rfl
    · obtain ⟨t, ht, k⟩ := c.covered v
      exact n t ((c.base ht).resolve_left fun s => vA (s k)) ht k
    · -- the fourth ray could be switched off
      have p := (h.parity d₀).1 p₀
      obtain ⟨D, hD, mD⟩ := cov _ n d₀ hd₀
      have o := one D hD (by
        have q : ∀ {i : Fin 18}, i ∈ ends3 → (decide (f i ∈ D) = decide (f i ∈ d₀)) := fun {i} hi => by
          rw [decide_eq_decide, mD]; exact ⟨fun k => k.1, fun k => ⟨k, fun e => mP (h.inj e ▸ hi)⟩⟩
        rw [q (by decide), q (by decide), q (by decide)]; exact p) (f m') yR
      exact ((mD _).1 (o.2 (Or.inr rfl))).2 rfl
    · -- without `j` the two other terminals agree in every colouring
      obtain ⟨k, l, kl, kj, lj, e3⟩ : ∃ k l : Fin 18, k ≠ l ∧ k ≠ j ∧ l ≠ j ∧ ends3 = {j, k, l} := by
        have : ∀ j ∈ ends3, ∃ k l : Fin 18, k ≠ l ∧ k ≠ j ∧ l ≠ j ∧ ends3 = {j, k, l} := by decide +kernel
        exact this j jP
      have Pe : ends f = {f j, f k, f l} := by rw [ends, e3]; simp [image_insert]
      have kB : f k ∈ B := (mem_inter.1 (PR (by rw [Pe]; simp))).2
      have lB : f l ∈ B := (mem_inter.1 (PR (by rw [Pe]; simp))).2
      have r := c.rays
      have cb : (B.erase (f j)).card + 1 = B.card := card_erase_add_one vB
      have := I.equal x (B.erase (f j)) (f k) (f l) ⟨r.1, r.2⟩ (mem_erase.2 ⟨h.inj.ne kj, kB⟩) (mem_erase.2 ⟨h.inj.ne lj, lB⟩) (h.inj.ne kl) (fun d hd => ?_) (by omega)
      · omega
      obtain ⟨D, mD⟩ : ∃ D : Set V, ∀ v, v ∈ D ↔ v ∈ d ∧ v ∈ B.erase (f j) := ⟨{v | v ∈ d ∧ v ∈ B.erase (f j)}, fun _ => Iff.rfl⟩
      have hd' : SideCol x B D := by
        refine ⟨fun a ha => mem_of_mem_erase ((mD a).1 ha).2, fun a ha b hb k => hd.not_orth a ((mD a).1 ha).1 b ((mD b).1 hb).1 k.1 k.2, fun t ht s => ?_⟩
        rw [mem_all] at ht
        have inn : ∀ a ∈ t, a ∈ B.erase (f j) := fun a ha => mem_erase.2 ⟨fun e => n t s ht (e ▸ ha), s ha⟩
        obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
        obtain ⟨i, hi⟩ := hd.meets ![p, q, r] (by
          intro i j n
          fin_cases i <;> fin_cases j <;> first
            | exact absurd rfl n
            | exact pq.2
            | exact pr.2
            | exact qr.2
            | exact pq.symm.2
            | exact pr.symm.2
            | exact qr.symm.2) fun i => by fin_cases i; exacts [inn p (by simp), inn q (by simp), inn r (by simp)]
        fin_cases i
        exacts [⟨p, by simp, (mD p).2 ⟨hi, inn p (by simp)⟩⟩, ⟨q, by simp, (mD q).2 ⟨hi, inn q (by simp)⟩⟩, ⟨r, by simp, (mD r).2 ⟨hi, inn r (by simp)⟩⟩]
      have jd : f j ∉ D := fun k => notMem_erase _ _ ((mD _).1 k).2
      have even : ¬(((ends f).filter (· ∈ D)).card % 2 = (ends f).card % 2) := fun p =>
        jd ((one _ hd' ((h.parity _).1 p) (f j) jR).2 (Or.inl rfl))
      have m1 : f k ∈ D ↔ f k ∈ d := ⟨fun a => ((mD _).1 a).1, fun a => (mD _).2 ⟨a, mem_erase.2 ⟨h.inj.ne kj, kB⟩⟩⟩
      have m2 : f l ∈ D ↔ f l ∈ d := ⟨fun a => ((mD _).1 a).1, fun a => (mD _).2 ⟨a, mem_erase.2 ⟨h.inj.ne lj, lB⟩⟩⟩
      rw [p3, Pe, show 3 % 2 = 1 from rfl, parity3 (h.inj.ne kj.symm) (h.inj.ne lj.symm) (h.inj.ne kl)] at even
      by_cases a : f k ∈ d <;> by_cases b : f l ∈ d <;> simp [a, b, m1, m2, jd] at even ⊢
  · -- three right angles
    have inn : ∀ w, (orthGraph x).Adj v w → w ∈ B := fun w k => c.symm.inner vA k
    by_contra lt
    have e : (orthGraph x).neighborSet v ∩ B = (orthGraph x).neighborSet v := Set.inter_eq_left.2 fun w hw => inn w hw
    rw [e] at lt
    have f := (Set.toFinite ((orthGraph x).neighborSet v))
    refine c.degree v ?_
    rw [Set.ncard_eq_toFinset_card _ f] at lt
    have mem : ∀ w, (orthGraph x).Adj v w ↔ w ∈ f.toFinset := fun w => by rw [Set.Finite.mem_toFinset]; rfl
    generalize f.toFinset = F at lt mem
    rcases (by omega : F.card ≤ 1 ∨ F.card = 2) with k | k
    · rw [card_le_one] at k
      by_cases ne : F.Nonempty
      · obtain ⟨a, ha⟩ := ne; exact ⟨a, a, fun w hw => Or.inl (k w ((mem w).1 hw) a ha)⟩
      · exact ⟨v, v, fun w hw => absurd ⟨w, (mem w).1 hw⟩ ne⟩
    · obtain ⟨a, b, -, k⟩ := card_eq_two.1 k
      exact ⟨a, b, fun w hw => by have := (mem w).1 hw; rw [k] at this; simpa using this⟩
  · refine one d hd ?_ v (by convert hv)
    by_cases a : f 1 ∈ d <;> by_cases b : f 2 ∈ d <;> by_cases e : f 17 ∈ d <;> simp [a, b, e] at o ⊢

/-- **Four common rays**, a boundary in the side `A`. -/
theorem four_left (L : PairLists) (M' : PrismLists) (M : Marks x (A ∩ B) g) (r4 : (A ∩ B).card = 4) {U : Finset V} (UR : U ⊆ A ∩ B) (ne : U.Nonempty) (l : Loc x A U) : False := by
  have sz := M.size UR l.rel
  have := card_pos.2 ne; have := card_le_card UR
  rcases kinds L M' c.rays c.left with k | ⟨f, k⟩ | ⟨f, k⟩
  rotate_left
  · exact rigid_four I c k r4
  all_goals
    have t : Tame x A := by first | exact Or.inl k | exact Or.inr ⟨f, k⟩
    rcases (by omega : U.card = 3 ∨ U.card = 4) with u | u
    · have hU := t.three l u
      obtain ⟨y, hy⟩ := card_eq_one.1 (by rw [card_sdiff_of_subset UR]; omega : ((A ∩ B) \ U).card = 1)
      refine base_four I c hU (y := y) (mem_sdiff.1 (hy ▸ mem_singleton_self y : y ∈ (A ∩ B) \ U)).2 ?_
      rw [insert_eq, ← hy, sdiff_union_of_subset UR]
    · have e := eq_of_subset_of_card_le UR (by omega)
      rcases t.four l u with g | ⟨f', p, e'⟩
      · obtain ⟨z, hz, -⟩ := g.centre; exact plane_four I c (z := z) (e ▸ hz)
      · exact quad_four I c p (e.symm.trans e')

theorem four_marks (L : PairLists) (M' : PrismLists) (M : Marks x (A ∩ B) g) (r4 : (A ∩ B).card = 4) : False := by
  obtain ⟨U, UR, ne, l⟩ := M.some r4.ge
  obtain ⟨U₁, s1, U₂, s2, l1, l2, e⟩ := c.split UR l
  by_cases k : U₁.Nonempty
  · exact four_left I c L M' M r4 s1 k l1
  · rw [not_nonempty_iff_eq_empty] at k
    have k : U₂.Nonempty := nonempty_iff_ne_empty.2 fun k' => by rw [e, k, k'] at ne; simp at ne
    have i := inter_comm A B
    exact four_left I c.symm L M' (i ▸ M) (i ▸ r4) (i ▸ s2) k l2
end
end TwoColumns
