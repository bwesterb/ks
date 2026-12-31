import HigherCounts.Part
import TwoHighStars.Pair
import OrdinaryMatching.Statement

/-!
# Counting in a frame whose third axis is absent (066g, section 1; 066i, sections 1 and 2)

READ THIS.  For any `Frame`, nothing is assumed: `axial_card` (four bases at `x`, `y`), `rest` (eight others), `load_first`, `load_second`: `k(x) = 2 + s₁`, `k(y) = 2 + s₂`; `one_plane`: a side has one plane ray;
`free_bound`: a free plane ray of the plane `i` has at most `4 - sᵢ` ordinary interiors on its sides.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold hiding sides triples
open CommonMate
open TwoHighStars (sharedMates needB Geo sides triples untouched Groups axial base_private)

namespace OrdinaryMatching

open Place

variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {l : Fin 3 → V → ℝ} {x y : V}

theorem Frame.adj (F : Frame G place l x y) : G.Adj x y := (F.geo.axis_axis F.first F.second).2 (by decide)

theorem mem_adj {t : Finset V} (ht : t ∈ bases G) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (h : u ≠ v) : G.Adj u v := (mem_bases.1 ht).1 u hu v hv h

/-- `x` and `y` have no common neighbour. -/
theorem Frame.no_common (F : Frame G place l x y) (v : V) (h1 : G.Adj x v) (h2 : G.Adj y v) : False := by
  rcases (F.geo.axis_adj 0 x F.first v).1 h1 with ⟨j, j0, hj⟩ | ⟨s, hs⟩
  · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · exact h2.ne (F.geo.axis_one 1 y v F.second hj)
    · exact F.absent v hj
  · rcases (F.geo.axis_adj 1 y F.second v).1 h2 with ⟨j, -, hj⟩ | ⟨s', hs'⟩
    · rw [hs] at hj; cases hj
    · rw [hs] at hs'; injection hs' with e; exact absurd e (by decide)

/-- So they have no common base: they form an extra pair. -/
theorem Frame.apart (F : Frame G place l x y) {t : Finset V} (ht : t ∈ bases G) (h1 : x ∈ t) (h2 : y ∈ t) : False := by
  obtain ⟨c, hc, cx, cy⟩ := third ht x y
  exact F.no_common c (mem_adj ht h1 hc cx.symm) (mem_adj ht h2 hc cy.symm)

theorem Frame.extra (F : Frame G place l x y) : Extra G x y := ⟨F.adj, fun ⟨_, ht, h1, h2⟩ => F.apart ht h1 h2⟩

theorem Frame.on_axis (F : Frame G place l x y) {v : V} {j : Fin 3} (h : place v = axis j) : v = x ∨ v = y := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  exacts [Or.inl (F.geo.axis_one 0 v x h F.first), Or.inr (F.geo.axis_one 1 v y h F.second), absurd h (F.absent v)]

/-- A base without `x`, `y` contains no axis. -/
theorem Frame.off (F : Frame G place l x y) {t : Finset V} (h1 : x ∉ t) (h2 : y ∉ t) : ∀ v ∈ t, ∀ j, place v ≠ axis j := fun v hv j hj => by
  rcases F.on_axis hj with rfl | rfl
  exacts [h1 hv, h2 hv]

/-- **Four bases pass through `x` or `y`.** -/
theorem Frame.axial_card (F : Frame G place l x y) : (axial G place).card = 4 := by
  have e : axial G place = ((bases G).filter fun t => x ∈ t) ∪ (bases G).filter fun t => y ∈ t := by
    ext t
    simp only [axial, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h, v, hv, j, hj⟩
      rcases F.on_axis hj with rfl | rfl
      exacts [Or.inl ⟨h, hv⟩, Or.inr ⟨h, hv⟩]
    · rintro (⟨h, k⟩ | ⟨h, k⟩)
      exacts [⟨h, x, k, 0, F.first⟩, ⟨h, y, k, 1, F.second⟩]
  rw [e, Finset.card_union_of_disjoint]
  · have a : ((bases G).filter fun t => x ∈ t).card = 2 := F.two.1
    have b : ((bases G).filter fun t => y ∈ t).card = 2 := F.two.2
    rw [a, b]
  · rw [Finset.disjoint_left]
    intro t h1 h2
    exact F.apart (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2

/-- **The other eight are sides or interior triples**, each of exactly one kind. -/
theorem Frame.rest (F : Frame G place l x y) : (sides G place 0).card + (sides G place 1).card + (sides G place 2).card + (triples G place).card = 8 := by
  have := F.geo.split; rw [F.axial_card, F.twelve] at this; omega

/-- **`8 - sᵢ` bases are untouched**, at the absent axis too. -/
theorem Frame.untouched_card (F : Frame G place l x y) (i : Fin 3) : (untouched G place i).card + (sides G place i).card = 8 := by
  have := TwoHighStars.Geo.free_split (G := G) (place := place) i; rw [F.axial_card, F.twelve] at this; omega

theorem Frame.load_axis (F : Frame G place l x y) {a : V} {i : Fin 3} (ha : place a = axis i) (h2 : mul G a = 2) : load G a = 2 + (sides G place i).card := by
  have a1 := touched_card F.geo.sq a
  have a2 := free_add_touched (G := G) a
  rw [F.geo.free_eq ha, F.twelve] at a2
  have := F.untouched_card i
  omega

/-- **`k(x) = 2 + s₁`** and **`k(y) = 2 + s₂`**. -/
theorem Frame.load_first (F : Frame G place l x y) : load G x = 2 + (sides G place 0).card := F.load_axis F.first F.two.1
theorem Frame.load_second (F : Frame G place l x y) : load G y = 2 + (sides G place 1).card := F.load_axis F.second F.two.2

/-- **A side has only one plane ray.** -/
theorem one_plane (P : Geo G place l) {t : Finset V} (ht : t ∈ bases G) (off : ∀ v ∈ t, ∀ j, place v ≠ axis j) {u v : V} {i j : Fin 3} {s s' : Bool} (hu : u ∈ t) (hv : v ∈ t)
    (pu : place u = plane i s) (pv : place v = plane j s') : u = v := by
  by_contra n
  obtain ⟨rfl, ss⟩ := P.plane_adj u v i j s s' (mem_adj ht hu hv n) pu pv
  obtain ⟨w, hw, wu, wv⟩ := third ht u v
  have h1 := mem_adj ht hu hw wu.symm; have h2 := mem_adj ht hv hw wv.symm
  rcases pw : place w with k | ⟨k, r⟩ | q
  · exact off w hw k pw
  · have a := (P.plane_adj u w i k s r h1 pu pw).2; have b := (P.plane_adj v w i k s' r h2 pv pw).2
    cases s <;> cases s' <;> cases r <;> simp_all
  · exact ss ((P.normal_adj u w i s q h1 pu pw).symm.trans (P.normal_adj v w i s' q h2 pv pw))

/-- An axis ray joined to the plane `i`, for the two axes that are rays. -/
theorem Frame.axis_ray (F : Frame G place l x y) {i : Fin 3} (hi : i ≠ 2) : ∃ a, place a = axis i ∧ (a = x ∨ a = y) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [⟨x, F.first, Or.inl rfl⟩, ⟨y, F.second, Or.inr rfl⟩]

/-- **A free plane ray has no perpendicular partner in its plane**, if at most one side is at the absent axis. -/
theorem Frame.unpaired (F : Frame G place l x y) (cover : ∀ v, ∃ t ∈ bases G, v ∈ t) (h2 : (sides G place 2).card ≤ 1) {n : V} {i : Fin 3} {s : Bool} (pn : place n = plane i s) (free : ¬Paired G x y n) :
    Unpaired G place i n := by
  refine ⟨⟨s, pn⟩, fun h' s' a ph => ?_⟩
  by_cases i2 : i = 2
  · subst i2
    -- both rays are on the only side at this plane
    have on : ∀ {v r}, place v = plane 2 r → ∃ t ∈ sides G place 2, v ∈ t := fun {v r} pv => by
      obtain ⟨t, ht, hv⟩ := cover v
      refine ⟨t, Finset.mem_filter.2 ⟨ht, F.off (fun hx => ?_) (fun hy => ?_), v, hv, r, pv⟩, hv⟩
      · have ne : x ≠ v := by rintro rfl; rw [F.first] at pv; cases pv
        exact absurd ((F.geo.axis_plane F.first pv).1 (mem_adj ht hx hv ne)) (by decide)
      · have ne : y ≠ v := by rintro rfl; rw [F.second] at pv; cases pv
        exact absurd ((F.geo.axis_plane F.second pv).1 (mem_adj ht hy hv ne)) (by decide)
    obtain ⟨t, ht, nt⟩ := on pn; obtain ⟨t', ht', nt'⟩ := on ph
    obtain rfl := Finset.card_le_one.1 h2 t ht t' ht'
    obtain ⟨tb, off, -⟩ := Finset.mem_filter.1 ht
    exact a.ne (one_plane F.geo tb off nt nt' pn ph)
  · obtain ⟨b, pb, hb⟩ := F.axis_ray i2
    have h1 := (F.geo.axis_plane pb pn).2 rfl; have h3 := (F.geo.axis_plane pb ph).2 rfl
    have T : Together G b n := ⟨_, triangle h1 h3 a, by simp, by simp⟩
    rcases hb with rfl | rfl
    exacts [free (Or.inl T), free (Or.inr T)]

/-- **The bound `4 - sᵢ`** (066i, section 2): the ordinary interiors on the sides of a free plane ray of the plane `i`, its sides combined. -/
theorem Frame.free_bound (F : Frame G place l x y) (cover : ∀ v, ∃ t ∈ bases G, v ∈ t) (h2 : (sides G place 2).card ≤ 1) (gr : ∀ i, Groups G place i (untouched G place i).card)
    {n : V} {i : Fin 3} {s : Bool} (pn : place n = plane i s) (free : ¬Paired G x y n) :
    (Finset.univ.filter fun v => mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v).card + (sides G place i).card ≤ 4 := by
  have U := F.unpaired cover h2 pn free
  have g := (gr i).unpaired n U
  have u := F.untouched_card i
  refine Nat.add_le_of_le_sub (by omega) (le_trans ?_ (show ((untouched G place i).filter fun t => ∃ v ∈ t, G.Adj n v).card ≤ 4 - (sides G place i).card by omega))
  -- the other base of such an interior is untouched
  have ch : ∀ v, ∃ t, mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v → t ∈ untouched G place i ∧ v ∈ t ∧ G.Adj n v := fun v => by
    by_cases h : mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v
    swap
    · exact ⟨∅, fun k => absurd k h⟩
    obtain ⟨m2, ⟨q, pv⟩, t, ht, nt, vt⟩ := h
    have nv : n ≠ v := by rintro rfl; rw [pn] at pv; cases pv
    have a := mem_adj ht nt vt nv
    obtain ⟨t', ht', tt⟩ : ∃ t' ∈ (bases G).filter (fun t => v ∈ t), t' ≠ t := by
      refine Finset.exists_mem_ne ?_ t
      have : ((bases G).filter fun t => v ∈ t).card = 2 := m2
      omega
    obtain ⟨tb', vt'⟩ := Finset.mem_filter.1 ht'
    have nt' : n ∉ t' := fun k => tt (base_eq F.geo.sq tb' ht nv k vt' nt vt)
    have off : ∀ w ∈ t', ∀ j, place w ≠ axis j := fun w hw j pw => by
      have wv : w ≠ v := by rintro rfl; rw [pw] at pv; cases pv
      exact F.geo.axis_inner pw pv (mem_adj tb' hw vt' wv)
    refine ⟨t', fun _ => ⟨Finset.mem_filter.2 ⟨tb', fun w hw => ⟨off w hw, fun r pw => ?_⟩⟩, vt', a⟩⟩
    have wv : w ≠ v := by rintro rfl; rw [pw] at pv; cases pv
    have wn : w ≠ n := by rintro rfl; exact nt' hw
    have b := mem_adj tb' hw vt' wv
    by_cases i2 : i = 2
    · subst i2
      have S' : t' ∈ sides G place 2 := Finset.mem_filter.2 ⟨tb', off, w, hw, r, pw⟩
      have S : t ∈ sides G place 2 := Finset.mem_filter.2 ⟨ht, fun w hw j pw => by
        have wv : w ≠ v := by rintro rfl; rw [pw] at pv; cases pv
        exact F.geo.axis_inner pw pv (mem_adj ht hw vt wv), n, nt, s, pn⟩
      exact tt (Finset.card_le_one.1 h2 _ S' _ S)
    · obtain ⟨c, pc, -⟩ := F.axis_ray i2
      have cv : c ≠ v := by rintro rfl; rw [pc] at pv; cases pv
      exact F.geo.square c n v w cv wn.symm ((F.geo.axis_plane pc pn).2 rfl) a b.symm ((F.geo.axis_plane pc pw).2 rfl).symm
  choose f hf using ch
  refine Finset.card_le_card_of_injOn f (fun v hv => ?_) fun v hv w hw e => ?_
  · obtain ⟨a, b, c⟩ := hf v (Finset.mem_filter.1 hv).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨a, v, b, c⟩)
  · by_contra vw
    obtain ⟨a, b, c⟩ := hf v (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
    obtain ⟨-, b', c'⟩ := hf w (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).2
    have e : f v = f w := e
    rw [← e] at b'
    obtain ⟨tb, h⟩ := Finset.mem_filter.1 a
    exact (h n (close F.geo.sq tb b b' vw c c')).2 s pn

/-- A free plane ray cannot repeat at the plane of a ray without ordinary mates by a pair: **if `x` has no ordinary mate, no side at its plane uses a mate of `x`.** -/
theorem Frame.bare_plane (F : Frame G place l x y) {a : V} {i : Fin 3} (pa : place a = axis i) (h0 : sharedMates G a = 0) {t : Finset V} (ht : t ∈ sides G place i) {v : V} (hv : v ∈ t) : ¬Together G a v := by
  rintro ⟨t', ht', at', vt'⟩
  obtain ⟨tb, off, -⟩ := Finset.mem_filter.1 ht
  have av : a ≠ v := by rintro rfl; exact off a hv i pa
  have ne : t ≠ t' := by rintro rfl; exact off a at' i pa
  have : v ∈ Finset.univ.filter fun w => G.Adj a w ∧ Together G a w ∧ 2 ≤ mul G w := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, mem_adj ht' at' vt' av, ⟨t', ht', at', vt'⟩, ?_⟩
    rw [← Finset.card_pair ne]
    exact Finset.card_le_card (by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_filter]; exact ⟨⟨tb, hv⟩, ht', vt'⟩)
  unfold sharedMates at h0
  rw [Finset.card_eq_zero] at h0
  rw [h0] at this; exact absurd this (Finset.notMem_empty _)

end OrdinaryMatching
