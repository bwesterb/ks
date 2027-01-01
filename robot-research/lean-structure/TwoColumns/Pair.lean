import TwoColumns.Least

/-!
# Two columns through 31 rays (057zzbh)

READ THIS.  `no_two`: no list of bases of an uncolourable system on at most 31 rays has a boundary of two rays.  `three_cases`: the three cases of section 3.  Then `anyTwo`, `anyTwoBits`, `distinctLabels`, `threeLabels`.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays NoSquare noSquare third same)
open EvenBases (mult used mem_used)
open ParityBlocks

namespace TwoColumns

section
variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

theorem clique3 {a b c : V} (ab : (orthGraph x).Adj a b) (ac : (orthGraph x).Adj a c) (bc : (orthGraph x).Adj b c) : (orthGraph x).IsNClique 3 {a, b, c} := SimpleGraph.is3Clique_iff.2 ⟨a, b, c, ab, ac, bc, rfl⟩
theorem adj3 {a b c : V} (h : (orthGraph x).IsNClique 3 {a, b, c}) : (orthGraph x).Adj a b ∧ (orthGraph x).Adj a c ∧ (orthGraph x).Adj b c := by
  have h3 := h.card_eq
  have ab : a ≠ b := by rintro rfl; have := card_le_two (a := a) (b := c); simp at h3; omega
  have ac : a ≠ c := by rintro rfl; have := card_le_two (a := a) (b := b); rw [pair_comm b a, ← insert_eq_of_mem (mem_insert_self a {b})] at h3; simp at h3; omega
  have bc : b ≠ c := by rintro rfl; have := card_le_two (a := a) (b := b); simp at h3; omega
  exact ⟨h.isClique (by simp) (by simp) ab, h.isClique (by simp) (by simp) ac, h.isClique (by simp) (by simp) bc⟩

/-- **Section 3**: the three cases for three new rays. -/
theorem three_cases [Fintype V] (h : Left x T 3) : Completes x T ∨ NewBasis x T ∨ NewPath x T := by
  by_contra k
  rw [not_or, not_or] at k
  obtain ⟨k1, k2, k3⟩ := k
  have sq := noSquare h.rays.1 h.rays.2
  -- every basis with a new ray has a second one
  have second : ∀ t, (orthGraph x).IsNClique 3 t → ∀ y ∈ t, y ∉ used T → ∃ z ∈ t, z ≠ y ∧ z ∉ used T := fun t ht y hy yo => by
    by_contra m; push Not at m
    obtain ⟨a, b, ab, ay, bY, rfl⟩ := split3 ht.card_eq hy
    exact k1 ⟨y, yo, a, m a (by simp) ay, b, m b (by simp) bY, ht, fun n => h.list.apart a n.1 b n.2 ab _ ht ⟨by simp, by simp⟩⟩
  have nc : (univ \ used T).card = 3 := by
    have := card_sdiff_add_card_eq_card (subset_univ (used T)); rw [card_univ, h.card] at this; have := h.new; omega
  have mem : ∀ v, v ∈ univ \ used T ↔ v ∉ used T := fun v => by simp
  have full : ¬(orthGraph x).IsNClique 3 (univ \ used T) := fun g => k2 ⟨_, g, mem, fun s hs => by
    by_contra m; rw [not_or] at m; push Not at m
    obtain ⟨n, y, hy, yo⟩ := m
    obtain ⟨z, hz, zy, zo⟩ := second s hs y hy yo
    exact n (same sq hs g zy.symm hy hz ((mem y).2 yo) ((mem z).2 zo))⟩
  -- a pair of new rays in a basis with an old ray, `z` in both bases
  have path : ∀ y z w, univ \ used T = {y, z, w} → y ≠ z → y ≠ w → z ≠ w → (∃ t, (orthGraph x).IsNClique 3 t ∧ y ∈ t ∧ z ∈ t) → (∃ t, (orthGraph x).IsNClique 3 t ∧ z ∈ t ∧ w ∈ t) → False := by
    rintro y z w e yz yw zw ⟨t, ht, ty, tz⟩ ⟨s, hs, sz, sw⟩
    have new : ∀ v, v ∉ used T ↔ v = y ∨ v = z ∨ v = w := fun v => by rw [← mem, e]; simp
    have nyw : ¬(orthGraph x).Adj y w := fun a => full (e ▸ clique3 (ht.isClique ty tz yz) a (hs.isClique sz sw zw))
    have third' : ∀ {t : Finset V} {p q : V}, (orthGraph x).IsNClique 3 t → p ∈ t → q ∈ t → p ≠ q → ∃ a, t = {a, p, q} := fun {t p q} ht hp hq pq => by
      obtain ⟨a, b, -, -, -, rfl⟩ := split3 ht.card_eq hp
      simp only [mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact absurd rfl pq
      · exact ⟨b, by ext u; simp; tauto⟩
      · exact ⟨a, by ext u; simp; tauto⟩
    obtain ⟨a, rfl⟩ := third' ht ty tz yz
    obtain ⟨b, rfl⟩ := third' hs sz sw zw
    obtain ⟨ay, az, -⟩ := adj3 ht; obtain ⟨bz, bw, zw'⟩ := adj3 hs
    have ao : a ∈ used T := by
      by_contra m; rcases (new a).1 m with rfl | rfl | rfl
      exacts [ay.ne rfl, az.ne rfl, nyw ay.symm]
    have bo : b ∈ used T := by
      by_contra m; rcases (new b).1 m with rfl | rfl | rfl
      exacts [nyw bw, bz.ne rfl, bw.ne rfl]
    have yo := (new y).2 (Or.inl rfl)
    have ab : a ≠ b := by
      rintro rfl
      have := same sq ht hs az.ne (by simp) (by simp) (by simp) (by simp)
      have : w ∈ ({a, y, z} : Finset V) := this ▸ by simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with e | e | e
      exacts [bw.ne e.symm, yw e.symm, zw e.symm]
    have nab : ¬(orthGraph x).Adj a b := fun g => by
      have := third sq ht (u := a) (v := z) (w := b) (by simp) (by simp) az.ne g bz.symm
      simp only [mem_insert, mem_singleton] at this
      rcases this with e | e | e
      exacts [ab e.symm, yo (e ▸ bo), bz.ne e]
    refine k3 ⟨y, z, w, a, b, new, yz, yw, zw, ao, bo, ab, ht, hs, nyw, nab, fun u h1 h2 => sq a b u z ab h1 h2 az bz, fun r hr => ?_⟩
    by_contra m; rw [not_or, not_or] at m; push Not at m
    obtain ⟨n1, n2, p, hp, po⟩ := m
    obtain ⟨q, hq, qp, qo⟩ := second r hr p hp po
    rcases (new p).1 po with rfl | rfl | rfl <;> rcases (new q).1 qo with rfl | rfl | rfl
    · exact qp rfl
    · exact n1 (same sq hr ht qp.symm hp hq (by simp) (by simp))
    · exact nyw (hr.isClique hp hq qp.symm)
    · exact n1 (same sq hr ht qp hq hp (by simp) (by simp))
    · exact qp rfl
    · exact n2 (same sq hr hs qp.symm hp hq (by simp) (by simp))
    · exact nyw (hr.isClique hq hp qp)
    · exact n2 (same sq hr hs qp hq hp (by simp) (by simp))
    · exact qp rfl
  obtain ⟨p, q, r, pq, pr, qr, e⟩ := card_eq_three.1 nc
  have new : ∀ v, v ∉ used T ↔ v = p ∨ v = q ∨ v = r := fun v => by rw [← mem, e]; simp
  have two : ∀ y, y ∉ used T → ∃ z, z ≠ y ∧ z ∉ used T ∧ ∃ t, (orthGraph x).IsNClique 3 t ∧ y ∈ t ∧ z ∈ t := fun y yo => by
    obtain ⟨t, ht, hy⟩ := h.basis y yo
    obtain ⟨z, hz, zy, zo⟩ := second t ht y hy yo
    exact ⟨z, zy, zo, t, ht, hy, hz⟩
  have sw : ∀ {y z : V}, (∃ t, (orthGraph x).IsNClique 3 t ∧ y ∈ t ∧ z ∈ t) → ∃ t, (orthGraph x).IsNClique 3 t ∧ z ∈ t ∧ y ∈ t := fun ⟨t, h1, h2, h3⟩ => ⟨t, h1, h3, h2⟩
  have e1 : univ \ used T = {q, p, r} := by rw [e]; ext u; simp; tauto
  have e2 : univ \ used T = {p, r, q} := by rw [e]; ext u; simp; tauto
  obtain ⟨a, ap, ao, A⟩ := two p ((new p).2 (by simp))
  obtain ⟨b, bq, bo, B⟩ := two q ((new q).2 (by simp))
  obtain ⟨c, cr, co, C⟩ := two r ((new r).2 (by simp))
  rcases (new a).1 ao with rfl | rfl | rfl
  · exact ap rfl
  · rcases (new c).1 co with rfl | rfl | rfl
    · exact path _ _ _ e1 pq.symm qr pr (sw A) (sw C)
    · exact path _ _ _ e pq pr qr A (sw C)
    · exact cr rfl
  · rcases (new b).1 bo with rfl | rfl | rfl
    · exact path _ _ _ e1 pq.symm qr pr B A
    · exact bq rfl
    · exact path _ _ _ e2 pr pq qr.symm A (sw B)

end

section
variable (I : PairInputs) {V : Type} [Fintype V] [DecidableEq V] {x : V → E}
include I

/-- **Section 1: a colouring without one ray outside a list with a boundary of two rays.** -/
theorem without (h : IsKS x) (n : Fintype.card V ≤ 31) {T : Finset (Finset V)} (hT : Bases x T) (b : (boundary T).card = 2) {y : V} (hy : y ∉ used T) :
    ∃ S ∈ colourings (x ∘ (Subtype.val : {w // w ≠ y} → V)), True := by
  by_contra k
  let g : {w // w ≠ y} → V := Subtype.val
  have gi : Function.Injective g := Subtype.val_injective
  have ks : IsKS (x ∘ g) := by
    have r := EqualPairs.rays_comp (EqualPairs.ks_rays h) gi
    refine ⟨r.1, r.2, fun c hc => ?_⟩
    by_contra m
    classical
    refine k ⟨univ.filter fun v => v ∈ c, EqualPairs.col_iff.2 ⟨fun v hv w hw a => hc v (mem_filter.1 hv).2 w (mem_filter.1 hw).2 a.1 a.2, fun p q r pq pr qr => ?_⟩, trivial⟩
    by_contra o
    simp only [mem_filter, mem_univ, true_and, not_or] at o
    exact m ⟨p, q, r, pq.1, pr.1, qr.1, pq.2, pr.2, qr.2, o⟩
  let T' : Finset (Finset {w // w ≠ y}) := T.image fun t => t.subtype fun w => w ≠ y
  have back : ∀ t ∈ T, (t.subtype fun w => w ≠ y).image g = t := fun t ht => by
    ext v; simp only [mem_image, mem_subtype]
    refine ⟨?_, fun hv => ⟨⟨v, fun e => hy (mem_used.2 ⟨t, ht, e ▸ hv⟩)⟩, hv, rfl⟩⟩
    rintro ⟨w, hw, rfl⟩; exact hw
  have im : T'.image (Finset.image g) = T := by
    ext t; rw [mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩; obtain ⟨s, hs, rfl⟩ := mem_image.1 hr; rw [back s hs]; exact hs
    · exact fun ht => ⟨_, mem_image_of_mem _ ht, back t ht⟩
  have hT' : Bases (x ∘ g) T' := fun t ht => by
    obtain ⟨s, hs, rfl⟩ := mem_image.1 ht
    have hb := back s hs
    refine ⟨fun v hv w hw vw => (EqualPairs.adj_comp gi v w).2 ((hT s hs).isClique ?_ ?_ (gi.ne vw)), ?_⟩
    · exact mem_subtype.1 hv
    · exact mem_subtype.1 hw
    · rw [← card_image_of_injective _ gi, hb]; exact (hT s hs).card_eq
  have bd : (boundary T').image g = boundary T := by
    ext v; constructor
    · intro hv; obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      rw [mem_boundary] at hw ⊢; rwa [← im, IntegralRank.mult_image gi]
    · intro hv
      have vy : v ≠ y := fun e => hy (e ▸ boundary_used hv)
      refine mem_image.2 ⟨⟨v, vy⟩, ?_, rfl⟩
      rw [mem_boundary] at hv ⊢; rw [← im] at hv
      rwa [show v = g ⟨v, vy⟩ from rfl, IntegralRank.mult_image gi] at hv
  refine EqualPairs.no_two I.extend I.large ks ?_ hT' (by rw [← card_image_of_injective _ gi, bd]; exact b)
  have := Fintype.card_subtype_compl fun w => w = y
  rw [Fintype.card_subtype_eq] at this
  have e : Fintype.card {w // w ≠ y} = Fintype.card V - 1 := by convert this
  rw [e]; omega

/-- **What section 1 leaves.** -/
theorem left (h : IsKS x) (n : Fintype.card V ≤ 31) {T₁ : Finset (Finset V)} (hT₁ : Bases x T₁) (b₁ : (boundary T₁).card = 2) : ∃ T, Left x T 0 ∨ Left x T 1 ∨ Left x T 3 := by
  classical
  have hx := EqualPairs.ks_rays h
  have n31 : Fintype.card V = 31 := by
    by_contra k; exact EqualPairs.no_two I.extend I.large h (by omega) hT₁ b₁
  obtain ⟨T, hT, min⟩ := exists_min_image (univ.filter fun T : Finset (Finset V) => Bases x T ∧ (boundary T).card = 2) card ⟨T₁, mem_filter.2 ⟨mem_univ _, hT₁, b₁⟩⟩
  obtain ⟨-, hT, b⟩ := mem_filter.1 hT
  have least : ∀ T', Bases x T' → (boundary T').card = 2 → T.card ≤ T'.card := fun T' h1 h2 => min T' (mem_filter.2 ⟨mem_univ _, h1, h2⟩)
  have cu : (used T).card ≤ 31 := n31 ▸ card_le_univ _
  have L := pairList hx (fun T' h1 ne => by
    have a := card_pos.2 (nonempty_iff_ne_empty.2 (EqualPairs.no_zero I.full h n h1 ne)); have := I.single V x T' h n h1; omega) hT b least (EqualPairs.covers28 I.extend I.first V x T n h hT b) cu
  have := I.list29 V x T hx L
  have no : ¬∃ S, S ∈ colourings x := EqualPairs.ks_none h
  have F : ∀ m, (used T).card + m = 31 → Left x T m := fun m e =>
    { rays := hx, card := n31, list := L, new := e
      basis := fun y hy => (EqualPairs.restore y (without I h n hT b hy) no).2
      degree := fun y hy => (EqualPairs.restore y (without I h n hT b hy) no).1
      others := fun y hy => by
        obtain ⟨S, hS, -⟩ := without I h n hT b hy
        obtain ⟨h1, h2⟩ := EqualPairs.col_iff.1 hS
        refine ⟨S.map (Function.Embedding.subtype _), by simp, fun p hp q hq a => ?_, fun t ht ny => ?_⟩
        · obtain ⟨p, hp', rfl⟩ := mem_map.1 hp; obtain ⟨q, hq', rfl⟩ := mem_map.1 hq
          exact h1 p hp' q hq' ((EqualPairs.adj_comp Subtype.val_injective _ _).2 a)
        · obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
          simp only [mem_insert, mem_singleton, not_or] at ny
          have m : ∀ v (hv : y ≠ v), (⟨v, hv.symm⟩ : {w // w ≠ y}) ∈ S → v ∈ S.map (Function.Embedding.subtype _) := fun v hv k => mem_map.2 ⟨_, k, rfl⟩
          rcases h2 ⟨p, Ne.symm ny.1⟩ ⟨q, Ne.symm ny.2.1⟩ ⟨r, Ne.symm ny.2.2⟩ ((EqualPairs.adj_comp Subtype.val_injective _ _).2 pq) ((EqualPairs.adj_comp Subtype.val_injective _ _).2 pr) ((EqualPairs.adj_comp Subtype.val_injective _ _).2 qr) with k | k | k
          exacts [⟨p, by simp, m p ny.1 k⟩, ⟨q, by simp, m q ny.2.1 k⟩, ⟨r, by simp, m r ny.2.2 k⟩] }
  have := L.five; have := EqualPairs.covers28 I.extend I.first V x T n h hT b
  obtain e | e | e : (used T).card + 0 = 31 ∨ (used T).card + 1 = 31 ∨ (used T).card + 3 = 31 := by omega
  exacts [⟨T, Or.inl (F 0 e)⟩, ⟨T, Or.inr (Or.inl (F 1 e))⟩, ⟨T, Or.inr (Or.inr (F 3 e))⟩]

/-- **No boundary has two rays**, through 31 rays. -/
theorem no_two (h : IsKS x) (n : Fintype.card V ≤ 31) {T : Finset (Finset V)} (hT : Bases x T) : (boundary T).card ≠ 2 := fun b => by
  refine EqualPairs.ks_none h ?_
  obtain ⟨T, L | L | L⟩ := left I h n hT b
  · exact I.full31 V x T L
  · exact I.one V x T L
  · rcases three_cases L with k | k | k
    exacts [I.completes V x T L k, I.basis V x T L k, I.path V x T L k]

theorem three_up (h : IsKS x) (n : Fintype.card V ≤ 31) {T : Finset (Finset V)} (hT : Bases x T) (ne : T.Nonempty) : 3 ≤ (boundary T).card := by
  have a := EqualPairs.no_zero I.full h n hT ne
  have b := I.single V x T h n hT
  have c := no_two I h n hT
  have := card_pos.2 (nonempty_iff_ne_empty.2 a)
  omega

end
end TwoColumns
