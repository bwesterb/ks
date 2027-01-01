import Mathlib

/-! # Completing the extra pairs (math-model 108c, section 1): frames and their cliques -/

open scoped Classical
open Finset

namespace CompletedPairs

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)}

/-- The graph of all right angles and its bases: the bases are all triangles, there is no four-cycle, every ray is in a base. -/
structure Sys (G : SimpleGraph V) (B : Finset (Finset V)) : Prop where
  clique : ∀ t ∈ B, #t = 3 ∧ ∀ v ∈ t, ∀ w ∈ t, v ≠ w → G.Adj v w
  all : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj a c → ∃ t ∈ B, a ∈ t ∧ b ∈ t ∧ c ∈ t
  sq : ∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False
  covered : ∀ v, ∃ t ∈ B, v ∈ t

/-- `xy` is an extra pair: a right angle in no base. -/
def Extra (G : SimpleGraph V) (B : Finset (Finset V)) (x y : V) : Prop := G.Adj x y ∧ ∀ t ∈ B, x ∈ t → y ∉ t

/-- The added frames, each given by its two original rays; its third slot is its own. -/
noncomputable def added (G : SimpleGraph V) (B : Finset (Finset V)) : Finset (Finset V) := univ.filter fun f => ∃ x y, Extra G B x y ∧ f = {x, y}

/-- **The frames**: original bases and added frames, each as the set of its original rays. -/
abbrev Frame (G : SimpleGraph V) (B : Finset (Finset V)) := {f : Finset V // f ∈ B ∪ added G B}

/-- **The graph `H⁺`**: two frames are joined if they share an original ray. -/
def Hp (G : SimpleGraph V) (B : Finset (Finset V)) : SimpleGraph (Frame G B) where
  Adj f g := f ≠ g ∧ ∃ r, r ∈ f.1 ∧ r ∈ g.1
  symm := ⟨fun _ _ ⟨h, r, h1, h2⟩ => ⟨h.symm, r, h2, h1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The frames with the ray `r`; their number is `k(r)`. -/
noncomputable def star (G : SimpleGraph V) (B : Finset (Finset V)) (r : V) : Finset (Frame G B) := univ.filter fun f => r ∈ f.1

/-- `r(x)`. -/
noncomputable def mul (B : Finset (Finset V)) (v : V) : ℕ := #{t ∈ B | v ∈ t}
/-- `e(x)`. -/
noncomputable def ext (G : SimpleGraph V) (B : Finset (Finset V)) (v : V) : ℕ := #(univ.filter fun y => Extra G B v y)

/-- The nontrivial maximal cliques. -/
def Big {W : Type} (K : SimpleGraph W) (C : Finset W) : Prop := 2 ≤ #C ∧ Maximal (fun D : Finset W => K.IsClique (D : Set W)) C

theorem mem_star {r : V} {f : Frame G B} : f ∈ star G B r ↔ r ∈ f.1 := by simp [star]

theorem Sys.eq (S : Sys G B) {s t : Finset V} (hs : s ∈ B) (ht : t ∈ B) {a b : V} (ab : a ≠ b) (as : a ∈ s) (bs : b ∈ s) (at' : a ∈ t) (bt : b ∈ t) : s = t := by
  refine eq_of_subset_of_card_le (fun c cs => ?_) (by rw [(S.clique s hs).1, (S.clique t ht).1])
  by_cases ca : c = a
  · exact ca ▸ at'
  by_cases cb : c = b
  · exact cb ▸ bt
  obtain ⟨d, dt, nd⟩ := exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := t) (by rw [card_pair ab, (S.clique t ht).1]; norm_num)
  simp only [mem_insert, mem_singleton, not_or] at nd
  by_contra ct
  exact S.sq a c b d ab (fun e => ct (e ▸ dt)) ((S.clique s hs).2 a as c cs (Ne.symm ca)) ((S.clique s hs).2 c cs b bs cb) ((S.clique t ht).2 b bt d dt (Ne.symm nd.2))
    ((S.clique t ht).2 d dt a at' nd.1)

theorem Extra.symm {x y : V} (h : Extra G B x y) : Extra G B y x := ⟨h.1.symm, fun t ht hy hx => h.2 t ht hx hy⟩

/-- An added frame is given by any two different rays in it. -/
theorem added_pair {f : Finset V} (hf : f ∈ added G B) {p q : V} (pq : p ≠ q) (hp : p ∈ f) (hq : q ∈ f) : Extra G B p q ∧ f = {p, q} := by
  obtain ⟨x, y, e, rfl⟩ := (mem_filter.1 hf).2
  simp only [mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd rfl pq
  · exact ⟨e, rfl⟩
  · exact ⟨e.symm, pair_comm _ _⟩
  · exact absurd rfl pq

theorem added_card {f : Finset V} (hf : f ∈ added G B) : #f = 2 := by
  obtain ⟨x, y, e, rfl⟩ := (mem_filter.1 hf).2
  exact card_pair e.1.ne

/-- **Original bases have three original rays, added frames two.** -/
theorem Sys.base_iff (S : Sys G B) (f : Frame G B) : f.1 ∈ B ↔ #f.1 = 3 := by
  refine ⟨fun h => (S.clique _ h).1, fun h => ?_⟩
  rcases mem_union.1 f.2 with k | k
  · exact k
  · rw [added_card k] at h; omega

theorem Sys.added_iff (S : Sys G B) (f : Frame G B) : f.1 ∈ added G B ↔ #f.1 = 2 := by
  refine ⟨added_card, fun h => ?_⟩
  rcases mem_union.1 f.2 with k | k
  · rw [(S.clique _ k).1] at h; omega
  · exact k

theorem Sys.frame_adj (S : Sys G B) (f : Frame G B) {p q : V} (pq : p ≠ q) (hp : p ∈ f.1) (hq : q ∈ f.1) : G.Adj p q := by
  rcases mem_union.1 f.2 with k | k
  · exact (S.clique _ k).2 p hp q hq pq
  · exact (added_pair k pq hp hq).1.1

/-- **Two rays share a frame exactly if they are at right angles**: `G` is recovered from the frames. -/
theorem Sys.adj_iff (S : Sys G B) (p q : V) : G.Adj p q ↔ p ≠ q ∧ ∃ f : Frame G B, p ∈ f.1 ∧ q ∈ f.1 := by
  constructor
  · intro a
    refine ⟨a.ne, ?_⟩
    by_cases h : ∃ t ∈ B, p ∈ t ∧ q ∈ t
    · obtain ⟨t, ht, h⟩ := h; exact ⟨⟨t, mem_union_left _ ht⟩, h⟩
    · push Not at h
      exact ⟨⟨{p, q}, mem_union_right _ (mem_filter.2 ⟨mem_univ _, p, q, ⟨a, h⟩, rfl⟩)⟩, by simp, by simp⟩
  · rintro ⟨n, f, hp, hq⟩; exact S.frame_adj f n hp hq

/-- Two frames share at most one original ray. -/
theorem Sys.once (S : Sys G B) {f g : Frame G B} (n : f ≠ g) {p q : V} (pf : p ∈ f.1) (pg : p ∈ g.1) (qf : q ∈ f.1) (qg : q ∈ g.1) : p = q := by
  by_contra pq
  refine n (Subtype.ext ?_)
  rcases mem_union.1 f.2 with k | k <;> rcases mem_union.1 g.2 with l | l
  · exact S.eq k l pq pf qf pg qg
  · exact absurd qf ((added_pair l pq pg qg).1.2 _ k pf)
  · exact absurd qg ((added_pair k pq pf qf).1.2 _ l pg)
  · rw [(added_pair k pq pf qf).2, (added_pair l pq pg qg).2]

/-- **Three frames that meet pairwise have a common original ray.** -/
theorem Sys.triangle (S : Sys G B) {f g k : Frame G B} (fg : f ≠ g) (gk : g ≠ k) (kf : k ≠ f) {p q r : V} (pf : p ∈ f.1) (pg : p ∈ g.1) (qg : q ∈ g.1) (qk : q ∈ k.1)
    (rk : r ∈ k.1) (rf : r ∈ f.1) : p ∈ k.1 := by
  by_contra pk
  have pq : p ≠ q := fun e => pk (e ▸ qk)
  have pr : p ≠ r := fun e => pk (e ▸ rk)
  have qr : q ≠ r := fun e => pq (S.once fg pf pg (e ▸ rf) qg)
  obtain ⟨t, ht, h1, h2, h3⟩ := S.all p q r (S.frame_adj g pq pg qg) (S.frame_adj k qr qk rk) (S.frame_adj f pr pf rf)
  let T : Frame G B := ⟨t, mem_union_left _ ht⟩
  have e1 : f = T := by by_contra n; exact pr (S.once n pf h1 rf h3)
  have e2 : g = T := by by_contra n; exact pq (S.once n pg h1 qg h2)
  exact fg (e1.trans e2.symm)

theorem star_clique (r : V) : (Hp G B).IsClique (star G B r : Set (Frame G B)) := fun _ ha _ hb ab => ⟨ab, r, mem_star.1 ha, mem_star.1 hb⟩

theorem Sys.clique_ray (S : Sys G B) {C : Finset (Frame G B)} (hC : (Hp G B).IsClique (C : Set (Frame G B))) {a b : Frame G B} (ha : a ∈ C) (hb : b ∈ C) (ab : a ≠ b) {r : V}
    (ra : r ∈ a.1) (rb : r ∈ b.1) : C ⊆ star G B r := by
  intro c hc; rw [mem_star]
  by_cases ca : c = a
  · rwa [ca]
  by_cases cb : c = b
  · rwa [cb]
  obtain ⟨-, q, qb, qc⟩ := hC hb hc (Ne.symm cb)
  obtain ⟨-, s, sc, sa⟩ := hC hc ha ca
  exact S.triangle ab (Ne.symm cb) ca ra rb qb qc sc sa

/-- **The nontrivial maximal cliques of `H⁺` are the stars of the original rays in at least two frames.** -/
theorem Sys.big_iff (S : Sys G B) (C : Finset (Frame G B)) : Big (Hp G B) C ↔ ∃ r, 2 ≤ #(star G B r) ∧ star G B r = C := by
  constructor
  · rintro ⟨c2, hC, mC⟩
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 c2
    obtain ⟨-, r, ra, rb⟩ := hC ha hb ab
    have s := S.clique_ray hC ha hb ab ra rb
    have e : star G B r = C := Subset.antisymm (mC (star_clique r) s) s
    exact ⟨r, by rw [e]; exact c2, e⟩
  · rintro ⟨r, c2, rfl⟩
    refine ⟨c2, star_clique r, fun D hD sub => ?_⟩
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 c2
    exact S.clique_ray hD (sub ha) (sub hb) ab (mem_star.1 ha) (mem_star.1 hb)

theorem Sys.star_inj (S : Sys G B) {r s : V} (c2 : 2 ≤ #(star G B r)) (e : star G B r = star G B s) : r = s := by
  obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 c2
  exact S.once ab (mem_star.1 ha) (mem_star.1 hb) (mem_star.1 (e ▸ ha)) (mem_star.1 (e ▸ hb))

/-- **A frame lies in as many nontrivial maximal cliques as it has original rays**, if every ray is in two frames: three for a base, two for an added frame. -/
theorem Sys.cliques_at (S : Sys G B) (k2 : ∀ r, 2 ≤ #(star G B r)) (f : Frame G B) : #(univ.filter fun C => Big (Hp G B) C ∧ f ∈ C) = #f.1 := by
  rw [show (univ.filter fun C => Big (Hp G B) C ∧ f ∈ C) = f.1.image (star G B) from ?_, card_image_of_injOn fun r _ s _ e => S.star_inj (k2 r) e]
  ext C
  simp only [mem_filter, mem_univ, true_and, mem_image, S.big_iff]
  constructor
  · rintro ⟨⟨r, -, rfl⟩, h⟩; exact ⟨r, mem_star.1 h, rfl⟩
  · rintro ⟨r, h, rfl⟩; exact ⟨⟨r, k2 r, rfl⟩, mem_star.2 h⟩

/-! ### `k` and `d` -/

/-- **`k(x) = r(x) + e(x)`.** -/
theorem Sys.k_eq (S : Sys G B) (v : V) : #(star G B v) = mul B v + ext G B v := by
  have e : (star G B v).map ⟨Subtype.val, Subtype.val_injective⟩ = {t ∈ B | v ∈ t} ∪ (univ.filter fun y => Extra G B v y).image fun y => {v, y} := by
    ext f
    simp only [mem_map, mem_star, Function.Embedding.coeFn_mk, mem_union, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨⟨f, hf⟩, h, rfl⟩
      rcases mem_union.1 hf with k | k
      · exact Or.inl ⟨k, h⟩
      · obtain ⟨x, y, e, q⟩ := (mem_filter.1 k).2
        have h' : v ∈ f := h
        rw [q] at h'; simp only [mem_insert, mem_singleton] at h'
        rcases h' with rfl | rfl
        · exact Or.inr ⟨y, e, q.symm⟩
        · exact Or.inr ⟨x, e.symm, by rw [pair_comm]; exact q.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨y, e, rfl⟩)
      · exact ⟨⟨f, mem_union_left _ h1⟩, h2, rfl⟩
      · exact ⟨⟨{v, y}, mem_union_right _ (mem_filter.2 ⟨mem_univ _, v, y, e, rfl⟩)⟩, by simp, rfl⟩
  rw [← card_map, e, card_union_of_disjoint, card_image_of_injOn]
  · rfl
  · intro y hy z hz e
    have hy := (mem_filter.1 hy).2
    have : y ∈ ({v, z} : Finset V) := by rw [← show ({v, y} : Finset V) = {v, z} from e]; simp
    simp only [mem_insert, mem_singleton] at this
    exact this.resolve_left hy.1.ne.symm
  · rw [Finset.disjoint_left]
    intro t ht h
    obtain ⟨y, hy, rfl⟩ := mem_image.1 h
    exact (mem_filter.1 hy).2.2 _ (mem_filter.1 ht).1 (by simp) (by simp)

/-- **`d(x) = 2 r(x) + e(x)`.** -/
theorem Sys.d_eq (S : Sys G B) (v : V) : G.degree v = 2 * mul B v + ext G B v := by
  have e : G.neighborFinset v = ({t ∈ B | v ∈ t}.biUnion fun t => t.erase v) ∪ univ.filter fun y => Extra G B v y := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_biUnion, mem_filter, mem_erase, mem_univ, true_and]
    constructor
    · intro a
      by_cases h : ∃ t ∈ B, v ∈ t ∧ y ∈ t
      · obtain ⟨t, ht, h1, h2⟩ := h; exact Or.inl ⟨t, ⟨ht, h1⟩, a.ne.symm, h2⟩
      · push Not at h; exact Or.inr ⟨a, h⟩
    · rintro (⟨t, ⟨ht, h1⟩, n, h2⟩ | h)
      · exact (S.clique t ht).2 v h1 y h2 n.symm
      · exact h.1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, e, card_union_of_disjoint, card_biUnion]
  · rw [sum_congr rfl fun t ht => by rw [card_erase_of_mem (mem_filter.1 ht).2, (S.clique t (mem_filter.1 ht).1).1], sum_const, smul_eq_mul, mul_comm]; rfl
  · intro s hs t ht n
    show Disjoint (s.erase v) (t.erase v)
    rw [Finset.disjoint_left]
    intro y h1 h2
    have h1 := mem_erase.1 h1; have h2 := mem_erase.1 h2
    exact n (S.eq (mem_filter.1 hs).1 (mem_filter.1 ht).1 h1.1.symm (mem_filter.1 hs).2 h1.2 (mem_filter.1 ht).2 h2.2)
  · rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨t, ht, h⟩ := mem_biUnion.1 h1
    exact (mem_filter.1 h2).2.2 t (mem_filter.1 ht).1 (mem_filter.1 ht).2 (mem_erase.1 h).2

/-! ### Colourings -/

/-- An independent selection that meets every base. -/
def Colouring (G : SimpleGraph V) (B : Finset (Finset V)) (S : Finset V) : Prop := (∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w) ∧ ∀ t ∈ B, ∃ v ∈ S, v ∈ t

/-- **Ray-critical**: no colouring, but for each ray an independent selection off it that meets all bases without it. -/
structure Critical (G : SimpleGraph V) (B : Finset (Finset V)) : Prop where
  none : ¬∃ S, Colouring G B S
  drop : ∀ v, ∃ S : Finset V, v ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, ¬G.Adj a b) ∧ ∀ t ∈ B, v ∉ t → ∃ a ∈ S, a ∈ t

theorem Critical.covered (C : Critical G B) (v : V) : 1 ≤ mul B v := by
  by_contra k
  have k : ∀ t ∈ B, v ∉ t := filter_eq_empty_iff.1 (card_eq_zero.1 (by unfold mul at k; omega))
  obtain ⟨S, -, i, h⟩ := C.drop v
  exact C.none ⟨S, i, fun t ht => h t ht (k t ht)⟩

/-- **Every ray is in at least two frames.** -/
theorem Critical.k_ge (C : Critical G B) (S : Sys G B) (v : V) : 2 ≤ #(star G B v) := by
  rw [S.k_eq]
  have c := C.covered v
  by_contra k
  have m1 : mul B v = 1 := by omega
  have e0 : ext G B v = 0 := by omega
  obtain ⟨t, et⟩ := card_eq_one.1 m1
  have ht := mem_filter.1 (et ▸ mem_singleton_self t)
  have only : ∀ s ∈ B, v ∈ s → s = t := fun s hs vs => mem_singleton.1 (et ▸ mem_filter.2 ⟨hs, vs⟩)
  have nb : ∀ y, G.Adj v y → y ∈ t := by
    intro y a
    by_contra n
    have : y ∈ univ.filter fun y => Extra G B v y := mem_filter.2 ⟨mem_univ _, a, fun s hs vs ys => n (only s hs vs ▸ ys)⟩
    rw [card_eq_zero.1 e0] at this; exact notMem_empty _ this
  obtain ⟨T, vT, i, h⟩ := C.drop v
  by_cases q : ∃ a ∈ T, a ∈ t
  · refine C.none ⟨T, i, fun s hs => ?_⟩
    by_cases vs : v ∈ s
    · rw [only s hs vs]; exact q
    · exact h s hs vs
  · push Not at q
    refine C.none ⟨insert v T, fun a ha b hb ab => ?_, fun s hs => ?_⟩
    · rcases mem_insert.1 ha with e1 | h1 <;> rcases mem_insert.1 hb with e2 | h2
      · exact ab.ne (e1.trans e2.symm)
      · exact q b h2 (nb b (e1 ▸ ab))
      · exact q a h1 (nb a (e2 ▸ ab.symm))
      · exact i a h1 b h2 ab
    · by_cases vs : v ∈ s
      · exact ⟨v, mem_insert_self _ _, vs⟩
      · obtain ⟨a, ha, as⟩ := h s hs vs; exact ⟨a, mem_insert_of_mem ha, as⟩

/-- **Every ray has at least three right angles.** -/
theorem Critical.d_ge (C : Critical G B) (S : Sys G B) (v : V) : 3 ≤ G.degree v := by
  have := C.k_ge S v; rw [S.k_eq] at this; rw [S.d_eq]; have := C.covered v; omega

/-- **The completed system**: bits on the rays (`S`) and on the local third slots (`L`), one in every frame. -/
def Full (S : Finset V) (L : Finset (Frame G B)) : Prop := (∀ f ∈ L, f.1 ∈ added G B) ∧ ∀ f : Frame G B, #(f.1 ∩ S) + (if f ∈ L then 1 else 0) = 1

/-- **Completion is a bijection on colourings**: a colouring has exactly one completion, a local slot gets one exactly if both original rays of its frame get zero. -/
theorem Sys.full_iff (Y : Sys G B) (S : Finset V) (L : Finset (Frame G B)) : Full S L ↔ Colouring G B S ∧ L = univ.filter fun f => f.1 ∈ added G B ∧ Disjoint f.1 S := by
  have dis : ∀ t ∈ B, t ∉ added G B := fun t ht h => by have := added_card h; rw [(Y.clique t ht).1] at this; omega
  have le : (∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w) → ∀ f : Frame G B, #(f.1 ∩ S) ≤ 1 := fun i f => card_le_one.2 fun a ha b hb => by
    have ha := mem_inter.1 ha; have hb := mem_inter.1 hb
    by_contra n; exact i a ha.2 b hb.2 (Y.frame_adj f n ha.1 hb.1)
  constructor
  · rintro ⟨h1, h2⟩
    have h2 : ∀ f : Frame G B, #(f.1 ∩ S) + (if f ∈ L then 1 else 0) = 1 := h2
    refine ⟨⟨fun v hv w hw a => ?_, fun t ht => ?_⟩, ?_⟩
    · obtain ⟨n, f, hv', hw'⟩ := (Y.adj_iff v w).1 a
      have := one_lt_card.2 ⟨v, mem_inter.2 ⟨hv', hv⟩, w, mem_inter.2 ⟨hw', hw⟩, n⟩
      have := h2 f; omega
    · have := h2 ⟨t, mem_union_left _ ht⟩
      rw [if_neg fun h => dis t ht (h1 _ h)] at this
      have z : #(t ∩ S) + 0 = 1 := this
      obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < #(t ∩ S))
      exact ⟨v, (mem_inter.1 hv).2, (mem_inter.1 hv).1⟩
    · ext f
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h
        have z : #(f.1 ∩ S) = 0 := by have := h2 f; rw [if_pos h] at this; omega
        exact ⟨h1 f h, disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 z)⟩
      · rintro ⟨-, h⟩
        by_contra n
        have := h2 f
        rw [if_neg n, disjoint_iff_inter_eq_empty.1 h] at this; simp at this
  · rintro ⟨⟨i, m⟩, rfl⟩
    refine ⟨fun f hf => (mem_filter.1 hf).2.1, fun f => ?_⟩
    have l := le i f
    by_cases h : Disjoint f.1 S
    · have a : f.1 ∈ added G B := by
        rcases mem_union.1 f.2 with k | k
        · obtain ⟨v, vS, vt⟩ := m _ k; exact absurd vS (Finset.disjoint_left.1 h vt)
        · exact k
      rw [if_pos (mem_filter.2 ⟨mem_univ _, a, h⟩), disjoint_iff_inter_eq_empty.1 h]; rfl
    · rw [if_neg fun k => h (mem_filter.1 k).2.2]
      have : #(f.1 ∩ S) ≠ 0 := fun k => h (disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 k))
      omega

/-! ### Recovering the system from `H⁺` -/

section Iso
variable {V' : Type} [Fintype V'] {G' : SimpleGraph V'} {B' : Finset (Finset V')}

theorem big_map {W W' : Type} [Fintype W] [Fintype W'] {K : SimpleGraph W} {K' : SimpleGraph W'} (φ : K ≃g K') {C : Finset W} (h : Big K C) : Big K' (C.map φ.toEquiv.toEmbedding) := by
  refine ⟨by rw [card_map]; exact h.1, ?_, fun D hD sub => ?_⟩
  · intro a ha b hb ab
    obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
    exact φ.map_rel_iff.2 (h.2.1 ha' hb' fun e => ab (by rw [e]))
  · have cl : K.IsClique ((D.map φ.symm.toEquiv.toEmbedding : Finset W) : Set W) := by
      intro a ha b hb ab
      obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
      exact φ.symm.map_rel_iff.2 (hD ha' hb' fun e => ab (by rw [e]))
    have := h.2.2 cl (fun c hc => mem_map.2 ⟨φ c, sub (mem_map.2 ⟨c, hc, rfl⟩), φ.symm_apply_apply c⟩)
    intro d hd
    exact mem_map.2 ⟨φ.symm d, this (mem_map.2 ⟨d, hd, rfl⟩), φ.apply_symm_apply d⟩

theorem ray_map (S : Sys G B) (S' : Sys G' B') (k2 : ∀ r, 2 ≤ #(star G B r)) (φ : Hp G B ≃g Hp G' B') (r : V) : ∃ r', ∀ f, r' ∈ (φ f).1 ↔ r ∈ f.1 := by
  obtain ⟨r', -, e⟩ := (S'.big_iff _).1 (big_map φ ((S.big_iff _).2 ⟨r, k2 r, rfl⟩))
  refine ⟨r', fun f => ?_⟩
  rw [← mem_star, e, ← mem_star]
  exact mem_map' φ.toEquiv.toEmbedding

/-- **`H⁺` determines everything**: an isomorphism of the graphs of frames comes from a bijection of the rays that preserves the right angles and the original bases. -/
theorem recover (S : Sys G B) (S' : Sys G' B') (k2 : ∀ r, 2 ≤ #(star G B r)) (k2' : ∀ r, 2 ≤ #(star G' B' r)) (φ : Hp G B ≃g Hp G' B') :
    ∃ ψ : V ≃ V', (∀ f r, ψ r ∈ (φ f).1 ↔ r ∈ f.1) ∧ (∀ x y, G'.Adj (ψ x) (ψ y) ↔ G.Adj x y) ∧ ∀ f, (φ f).1 ∈ B' ↔ f.1 ∈ B := by
  choose u hu using ray_map S S' k2 φ
  choose w hw using ray_map S' S k2' φ.symm
  have l : ∀ r, w (u r) = r := fun r => by
    refine S.star_inj (k2 _) ?_
    ext f; rw [mem_star, mem_star, ← hu r f]
    have := hw (u r) (φ f); rwa [φ.symm_apply_apply] at this
  have l' : ∀ r, u (w r) = r := fun r => by
    refine S'.star_inj (k2' _) ?_
    ext f; rw [mem_star, mem_star, ← hw r f]
    have := hu (w r) (φ.symm f); rwa [φ.apply_symm_apply] at this
  let ψ : V ≃ V' := ⟨u, w, l, l'⟩
  have h : ∀ f r, ψ r ∈ (φ f).1 ↔ r ∈ f.1 := fun f r => hu r f
  refine ⟨ψ, h, fun x y => ?_, fun f => ?_⟩
  · rw [S.adj_iff, S'.adj_iff]
    refine and_congr ψ.injective.ne_iff ⟨fun ⟨f, a, b⟩ => ⟨φ.symm f, ?_, ?_⟩, fun ⟨f, a, b⟩ => ⟨φ f, (h f x).2 a, (h f y).2 b⟩⟩
    · rw [← h, φ.apply_symm_apply]; exact a
    · rw [← h, φ.apply_symm_apply]; exact b
  · rw [S.base_iff, S'.base_iff, ← card_map ψ.toEmbedding (s := f.1)]
    rw [show f.1.map ψ.toEmbedding = (φ f).1 from ?_]
    ext r
    rw [mem_map_equiv, ← h, ψ.apply_symm_apply]

end Iso

end CompletedPairs
