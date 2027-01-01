import FourteenContacts.Statement
import StrongLinks.Count

/-! The bases as sets: multiplicities, missing pairs, centres (section 1). -/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace FourteenContacts

variable {V : Type} {x : V → E} {e : Fin 9 → Fin 3 → V}

/-- The bases through `v`. -/
noncomputable def thr (e : Fin 9 → Fin 3 → V) (v : V) : Finset (Fin 9) := univ.filter fun k => v ∈ StrongLinks.setOf e k
/-- The multiplicity of `v`. -/
noncomputable def mu (e : Fin 9 → Fin 3 → V) (v : V) : ℕ := (thr e v).card

theorem mem_thr {v : V} {k : Fin 9} : k ∈ thr e v ↔ v ∈ setOf e k := by simp [thr]

theorem sq (h : Bases x e) : NoSquare (orthGraph x) := SevenAndThree.noSquare h.rays.1 h.rays.2

/-- Two bases with two common rays are the same. -/
theorem two_common (h : Bases x e) {i j : Fin 9} {u v : V} (uv : u ≠ v) (h1 : u ∈ setOf e i) (h2 : v ∈ setOf e i) (h3 : u ∈ setOf e j) (h4 : v ∈ setOf e j) : i = j :=
  h.different (same (sq h) (h.clique i) (h.clique j) uv h1 h2 h3 h4)

theorem share_iff {i j : Fin 9} : Share e i j ↔ ∃ v, v ∈ setOf e i ∧ v ∈ setOf e j := by
  constructor
  · rintro ⟨a, b, k⟩; exact ⟨_, mem_setOf.2 ⟨a, rfl⟩, mem_setOf.2 ⟨b, k.symm⟩⟩
  · rintro ⟨v, h1, h2⟩
    obtain ⟨a, rfl⟩ := mem_setOf.1 h1; obtain ⟨b, k⟩ := mem_setOf.1 h2; exact ⟨a, b, k.symm⟩

/-- Of two members of a base, one common neighbour is a member. -/
theorem third' (h : Bases x e) {k : Fin 9} {u v w : V} (hu : u ∈ setOf e k) (hv : v ∈ setOf e k) (uv : u ≠ v) (a : (orthGraph x).Adj u w) (b : (orthGraph x).Adj v w) : w ∈ setOf e k :=
  third (sq h) (h.clique k) hu hv uv a b

theorem inside (h : Bases x e) {k : Fin 9} {u v : V} (hu : u ∈ setOf e k) (hv : v ∈ setOf e k) (uv : u ≠ v) : (orthGraph x).Adj u v := (h.clique k).isClique hu hv uv

/-- The missing pairs at a base. -/
noncomputable def miss (x : V → E) (e : Fin 9 → Fin 3 → V) (k : Fin 9) : Finset (Fin 9) := univ.filter fun i => i ≠ k ∧ Marked x e i k

theorem miss_le (h : Extreme x e) (k : Fin 9) : (miss x e k).card ≤ 2 := by
  have h8 := h.eights k
  have h1 := h.pairs
  have split := card_filter_add_card_filter_not (s := touching x e) fun p => p.1 = k ∨ p.2 = k
  have a1 : ((touching x e).filter fun p => p.1 = k ∨ p.2 = k).card ≤ (univ.filter fun i => i ≠ k ∧ ¬Marked x e i k).card := by
    refine card_le_card_of_injOn (fun p => if p.1 = k then p.2 else p.1) (fun p hp => ?_) (fun p hp q hq e1 => ?_)
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_touching] at hp
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      obtain ⟨⟨lt, nm⟩, h1 | h1⟩ := hp
      · rw [ite_eq_left h1]; exact ⟨fun e => by rw [h1, e] at lt; exact lt_irrefl _ lt, fun m => nm (by rw [h1]; exact m.symm)⟩
      · have : p.1 ≠ k := fun e => by rw [h1, e] at lt; exact lt_irrefl _ lt
        rw [ite_eq_right this]; exact ⟨this, by rwa [h1] at nm⟩
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_touching] at hp hq
      obtain ⟨⟨lt, -⟩, h1⟩ := hp; obtain ⟨⟨lt', -⟩, h2⟩ := hq
      obtain ⟨p1, p2⟩ := p; obtain ⟨q1, q2⟩ := q
      simp only at *
      split_ifs at e1 with c1 c2 c2 <;> (rw [Prod.mk.injEq]; omega)
  have a2 : ((touching x e).filter fun p => ¬(p.1 = k ∨ p.2 = k)).card ≤ (touching x fun i : Fin 8 => e (k.succAbove i)).card := by
    have inj := Fin.succAbove_right_injective (p := k)
    refine (card_le_card (t := (touching x fun i : Fin 8 => e (k.succAbove i)).image fun p => (k.succAbove p.1, k.succAbove p.2)) fun p hp => ?_).trans card_image_le
    simp only [mem_filter, mem_touching, not_or] at hp
    obtain ⟨⟨lt, nm⟩, n1, n2⟩ := hp
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq n1; obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq n2
    refine mem_image.2 ⟨(a, b), mem_touching.2 ⟨?_, ?_⟩, by rw [ha, hb]⟩
    · rw [← ha, ← hb] at lt; exact (Fin.succAbove_lt_succAbove_iff).1 lt
    · rw [← ha, ← hb] at nm; exact nm
  have a3 : (miss x e k).card + (univ.filter fun i => i ≠ k ∧ ¬Marked x e i k).card = 8 := by
    have := card_filter_add_card_filter_not (s := univ.filter fun i : Fin 9 => i ≠ k) fun i => Marked x e i k
    rw [filter_filter, filter_filter] at this
    rw [miss, this, filter_ne', card_erase_of_mem (mem_univ k)]; rfl
  omega

theorem marks_five (h : Extreme x e) : (marks x e).card = 5 := by
  have := marks_touching (x := x) (e := e)
  rw [h.pairs] at this
  have k : (univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2).card = 36 := by decide +kernel
  omega

/-- Two bases with a common ray are a missing pair. -/
theorem mem_miss {v : V} {i k : Fin 9} (hi : v ∈ setOf e i) (hk : v ∈ setOf e k) (ik : i ≠ k) : i ∈ miss x e k := by
  simp only [miss, mem_filter, mem_univ, true_and]; exact ⟨ik, .inl (share_iff.2 ⟨v, hi, hk⟩)⟩

theorem mu_pos {v : V} {k : Fin 9} (hv : v ∈ setOf e k) : 1 ≤ mu e v := card_pos.2 ⟨k, mem_thr.2 hv⟩

/-- A ray lies in at most three bases. -/
theorem mu_le (h : Extreme x e) (v : V) : mu e v ≤ 3 := by
  rcases (thr e v).eq_empty_or_nonempty with e0 | ⟨k, hk⟩
  · unfold mu; rw [e0]; simp
  have : (thr e v).erase k ⊆ miss x e k := fun i hi => by
    rw [mem_erase, mem_thr] at hi; exact mem_miss hi.2 (mem_thr.1 hk) hi.1
  have := (card_le_card this).trans (miss_le h k)
  rw [card_erase_of_mem hk] at this; unfold mu; omega

/-- Two rays of a base: the multiplicities add up to at most four. -/
theorem mu_add (h : Extreme x e) {k : Fin 9} {u v : V} (hu : u ∈ setOf e k) (hv : v ∈ setOf e k) (uv : u ≠ v) : mu e u + mu e v ≤ 4 := by
  have dis : Disjoint ((thr e u).erase k) ((thr e v).erase k) := by
    rw [disjoint_left]; intro i h1 h2
    rw [mem_erase, mem_thr] at h1 h2
    exact h1.1 (two_common h.bases uv h1.2 h2.2 hu hv)
  have sub : ((thr e u).erase k) ∪ ((thr e v).erase k) ⊆ miss x e k := fun i hi => by
    rw [mem_union, mem_erase, mem_erase, mem_thr, mem_thr] at hi
    rcases hi with hi | hi
    · exact mem_miss hi.2 hu hi.1
    · exact mem_miss hi.2 hv hi.1
  have := (card_le_card sub).trans (miss_le h k)
  rw [card_union_of_disjoint dis, card_erase_of_mem (mem_thr.2 hu), card_erase_of_mem (mem_thr.2 hv)] at this
  have := mu_pos hu; have := mu_pos hv; unfold mu at *; omega

/-- At most two centres in a base. -/
theorem no_three (h : Extreme x e) {k : Fin 9} {u v w : V} (hu : u ∈ setOf e k) (hv : v ∈ setOf e k) (hw : w ∈ setOf e k) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (mu2 : 2 ≤ mu e u) (mv2 : 2 ≤ mu e v) (mw2 : 2 ≤ mu e w) : False := by
  have ex : ∀ z, z ∈ setOf e k → 2 ≤ mu e z → ∃ i ∈ miss x e k, z ∈ setOf e i ∧ i ≠ k := fun z hz m => by
    have : 0 < ((thr e z).erase k).card := by rw [card_erase_of_mem (mem_thr.2 hz)]; unfold mu at m; omega
    obtain ⟨i, hi⟩ := card_pos.1 this
    rw [mem_erase, mem_thr] at hi
    exact ⟨i, mem_miss hi.2 hz hi.1, hi.2, hi.1⟩
  obtain ⟨a, a1, a2, a3⟩ := ex u hu mu2; obtain ⟨b, b1, b2, b3⟩ := ex v hv mv2; obtain ⟨d, d1, d2, d3⟩ := ex w hw mw2
  have ab : a ≠ b := fun e => a3 (two_common h.bases uv a2 (e ▸ b2) hu hv)
  have ad : a ≠ d := fun e => a3 (two_common h.bases uw a2 (e ▸ d2) hu hw)
  have bd : b ≠ d := fun e => b3 (two_common h.bases vw b2 (e ▸ d2) hv hw)
  have : ({a, b, d} : Finset (Fin 9)) ⊆ miss x e k := by intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl | rfl <;> assumption
  have := (card_le_card this).trans (miss_le h k)
  rw [card_insert_of_notMem (by simp [ab, ad]), card_insert_of_notMem (by simp [bd]), card_singleton] at this
  omega

/-- The pairs of bases through `v`. -/
noncomputable def prs (e : Fin 9 → Fin 3 → V) (v : V) : Finset (Fin 9 × Fin 9) := univ.filter fun p => p.1 < p.2 ∧ v ∈ StrongLinks.setOf e p.1 ∧ v ∈ StrongLinks.setOf e p.2

set_option maxRecDepth 100000 in
theorem lt_card : ∀ S : Finset (Fin 9), (univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S).card = S.card.choose 2 := by
  intro S
  have h1 : (univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S).card = (S.powersetCard 2).card := by
    refine card_bij (fun p _ => {p.1, p.2}) (fun p hp => ?_) (fun p hp q hq k => ?_) (fun T hT => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hp
      rw [mem_powersetCard]; exact ⟨by intro i hi; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl; exacts [hp.2.1, hp.2.2], card_pair hp.1.ne⟩
    · simp only [mem_filter, mem_univ, true_and] at hp hq
      have a := (Finset.ext_iff.1 k p.1).1 (by simp); have b := (Finset.ext_iff.1 k p.2).1 (by simp); have c := (Finset.ext_iff.1 k q.1).2 (by simp)
      simp only [mem_insert, mem_singleton] at a b c
      have := hp.1; have := hq.1
      ext <;> omega
    · rw [mem_powersetCard] at hT
      obtain ⟨a, b, ab, rfl⟩ := card_eq_two.1 hT.2
      have ha := hT.1 (mem_insert_self a _); have hb := hT.1 (mem_insert_of_mem (mem_singleton_self b))
      rcases lt_or_gt_of_ne ab with l | l
      · exact ⟨(a, b), by simp [l, ha, hb], rfl⟩
      · exact ⟨(b, a), by simp [l, ha, hb], pair_comm _ _⟩
  rw [h1, card_powersetCard]

theorem prs_card (v : V) : (prs e v).card = (mu e v).choose 2 := by
  rw [mu, ← lt_card, prs]; congr 1; ext p; simp [mem_thr]

theorem prs_disjoint (h : Bases x e) {u v : V} (uv : u ≠ v) : Disjoint (prs e u) (prs e v) := by
  rw [disjoint_left]; intro p h1 h2
  simp only [prs, mem_filter, mem_univ, true_and] at h1 h2
  exact h1.1.ne (two_common h uv h1.2.1 h2.2.1 h1.2.2 h2.2.2)

theorem prs_sub (D : Finset V) : D.biUnion (prs e) ⊆ marks x e := fun p hp => by
  obtain ⟨v, -, hv⟩ := mem_biUnion.1 hp
  simp only [prs, mem_filter, mem_univ, true_and] at hv
  exact mem_marks.2 ⟨hv.1, .inl (share_iff.2 ⟨v, hv.2.1, hv.2.2⟩)⟩

/-- **The five missing pairs bound the multiplicities.** -/
theorem choose_sum (h : Extreme x e) (D : Finset V) : ∑ v ∈ D, (mu e v).choose 2 ≤ 5 := by
  rw [← marks_five h]
  refine le_trans (le_of_eq ?_) (card_le_card (prs_sub D))
  rw [card_biUnion fun u _ v _ uv => prs_disjoint h.bases uv]
  exact sum_congr rfl fun v _ => (prs_card v).symm

/-- If they are all used, every other pair is disjoint and in contact. -/
theorem all_touch (h : Extreme x e) {D : Finset V} (h5 : ∑ v ∈ D, (mu e v).choose 2 = 5) {i j : Fin 9} (ij : i ≠ j) (s : ¬Share e i j) : ¬Marked x e i j := by
  have eq : D.biUnion (prs e) = marks x e := by
    refine eq_of_subset_of_card_le (prs_sub D) ?_
    rw [marks_five h, card_biUnion fun u _ v _ uv => prs_disjoint h.bases uv, sum_congr rfl fun v _ => prs_card v, h5]
  have key : ∀ {i j : Fin 9}, i < j → ¬Share e i j → ¬Marked x e i j := fun {i j} lt s m => by
    have : (i, j) ∈ marks x e := mem_marks.2 ⟨lt, m⟩
    rw [← eq] at this
    obtain ⟨v, -, hv⟩ := mem_biUnion.1 this
    simp only [prs, mem_filter, mem_univ, true_and] at hv
    exact s (share_iff.2 ⟨v, hv.2.1, hv.2.2⟩)
  rcases lt_or_gt_of_ne ij with l | l
  · exact key l s
  · exact fun m => key l (fun k => s k.symm) m.symm

/-- Contact as a statement on sets. -/
theorem contact_of {i j : Fin 9} (h : Bases x e) (nm : ¬Marked x e i j) : ∃ u ∈ setOf e i, ∃ v ∈ setOf e j, (orthGraph x).Adj u v := by
  unfold Marked at nm; push Not at nm
  obtain ⟨-, a, b, k⟩ := nm
  exact ⟨_, mem_setOf.2 ⟨a, rfl⟩, _, mem_setOf.2 ⟨b, rfl⟩, StrongLinks.adj_of h.rays k⟩

/-- **Five rays that include all centres**, in order of multiplicity. -/
theorem centres (h : Extreme x e) : ∃ c : Fin 5 → V, Function.Injective c ∧ Monotone (fun i => mu e (c i)) ∧ (∀ i, 1 ≤ mu e (c i)) ∧ ∀ v, 2 ≤ mu e v → ∃ i, c i = v := by
  let W : Finset V := univ.image fun q : Fin 9 × Fin 3 => e q.1 q.2
  have memW : ∀ {k v}, v ∈ setOf e k → v ∈ W := fun {k v} hv => by
    obtain ⟨a, rfl⟩ := mem_setOf.1 hv; exact mem_image.2 ⟨(k, a), mem_univ _, rfl⟩
  have Wmem : ∀ v ∈ W, 1 ≤ mu e v := fun v hv => by
    obtain ⟨q, -, rfl⟩ := mem_image.1 hv; exact mu_pos (k := q.1) (mem_setOf.2 ⟨q.2, rfl⟩)
  let C := W.filter fun v => 2 ≤ mu e v
  have hC : C.card ≤ 5 := by
    refine le_trans ?_ (choose_sum h C)
    rw [card_eq_sum_ones]
    exact sum_le_sum fun v hv => Nat.choose_pos (mem_filter.1 hv).2
  have hW : 5 ≤ W.card := by
    obtain ⟨p, hp⟩ : (touching x e).Nonempty := card_pos.1 (by rw [h.pairs]; norm_num)
    obtain ⟨-, nm⟩ := mem_touching.1 hp
    have ds := disjoint_iff.2 fun s => nm (.inl s)
    have := card_le_card (union_subset (fun v hv => memW hv) (fun v hv => memW hv) : setOf e p.1 ∪ setOf e p.2 ⊆ W)
    rw [card_union_of_disjoint ds, (h.bases.clique _).card_eq, (h.bases.clique _).card_eq] at this; omega
  obtain ⟨D, h1, h2, h3⟩ := exists_subsuperset_card_eq (filter_subset _ W : C ⊆ W) hC hW
  let q := (D.equivFinOfCardEq h3).symm
  let r : Fin 5 → ℕ := fun i => mu e (q i)
  let s := Tuple.sort r
  refine ⟨fun i => q (s i), fun i j k => s.injective (q.injective (Subtype.ext k)), Tuple.monotone_sort r, fun i => Wmem _ (h2 (q (s i)).2), fun v hv => ?_⟩
  have : v ∈ D := h1 (mem_filter.2 ⟨by
    obtain ⟨k, hk⟩ := card_pos.1 (show 0 < (thr e v).card by unfold mu at hv; omega)
    exact memW (mem_thr.1 hk), hv⟩)
  exact ⟨s.symm (q.symm ⟨v, this⟩), by simp⟩

end FourteenContacts
