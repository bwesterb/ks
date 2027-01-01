import ThreeNeighbours.Matching

/-!
# No extra pair of ordinary rays (066j)

READ THIS.  `noOrdinaryExtra`: the theorem, from `SmallSearch` and the hypotheses of 066i; `matching_free`: so every matching in the graph of bases is an independent selection.
By hand: `loads_three` (`k = 3` at both ends), `smallRules` (one side at each of the two axes, at most two at the absent one, all rules).  About the absent axis, for any frame: `third_side`, `third_free`,
`third_private` (two different normals are private, and if perpendicular of opposite sign), `third_bound` (the bound `4 - s₃` for a repeated normal), `third_automatic`.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold hiding sides triples
open CommonMate
open OrdinaryMatching
open EndPrices (kk IsShared)
open TwoHighStars (sharedMates needB Geo sides triples untouched Groups)

namespace ThreeNeighbours

open Place

/-! ### The plane of the absent axis -/

section
variable {V : Type} [Fintype V] {G : SimpleGraph V} {place : V → Place} {l : Fin 3 → V → ℝ} {x y : V} (Fr : Frame G place l x y)
include Fr

/-- A base with a ray of the third plane is a side there: it misses `x` and `y`. -/
theorem third_side {v : V} {r : Bool} (pv : place v = plane 2 r) {t : Finset V} (ht : t ∈ bases G) (hv : v ∈ t) : t ∈ sides G place 2 := by
  refine Finset.mem_filter.2 ⟨ht, Fr.off (fun hx => ?_) fun hy => ?_, v, hv, r, pv⟩
  · have ne : x ≠ v := by rintro rfl; rw [Fr.first] at pv; cases pv
    exact absurd ((Fr.geo.axis_plane Fr.first pv).1 (mem_adj ht hx hv ne)) (by decide)
  · have ne : y ≠ v := by rintro rfl; rw [Fr.second] at pv; cases pv
    exact absurd ((Fr.geo.axis_plane Fr.second pv).1 (mem_adj ht hy hv ne)) (by decide)

/-- "In `H₃` use free normals only." -/
theorem third_free {v : V} {r : Bool} (pv : place v = plane 2 r) : ¬Paired G x y v := by
  rintro (⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩) <;> have h := (Finset.mem_filter.1 (third_side Fr pv ht h2)).2.1 _ h1
  exacts [h 0 Fr.first, h 1 Fr.second]

/-- **Two sides with different normals** in the third plane: the normals are private; if they are perpendicular, their signs are opposite. -/
theorem third_private (h2 : (sides G place 2).card = 2) {n n' : V} {r r' : Bool} (pn : place n = plane 2 r) (pn' : place n' = plane 2 r') (ne : n ≠ n') :
    mul G n = 1 ∧ mul G n' = 1 ∧ (G.Adj n n' → r ≠ r') := by
  have key : ∀ {n n' : V} {r r' : Bool}, place n = plane 2 r → place n' = plane 2 r' → n ≠ n' → mul G n = 1 := by
    intro n n' r r' pn pn' ne
    have hn := Fr.flat n; have hn' := Fr.flat n'
    by_contra h
    have sub : (bases G).filter (fun t => n ∈ t) ⊆ sides G place 2 := fun t ht => third_side Fr pn (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
    have e := Finset.eq_of_subset_of_card_le sub (by rw [h2]; change 2 ≤ mul G n; omega)
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (show 0 < ((bases G).filter fun t => n' ∈ t).card from hn'.1)
    obtain ⟨tb, nt'⟩ := Finset.mem_filter.1 ht
    have hs := third_side Fr pn' tb nt'
    have nt : n ∈ t := (Finset.mem_filter.1 (by rw [e]; exact hs : t ∈ (bases G).filter fun t => n ∈ t)).2
    exact ne (one_plane Fr.geo tb (Finset.mem_filter.1 hs).2.1 nt nt' pn pn')
  exact ⟨key pn pn' ne, key pn' pn ne.symm, fun a => (Fr.geo.plane_adj n n' 2 2 r r' a pn pn').2⟩

/-- **The repeated normal**: with two sides at the third plane on one normal `n`, this has no partner there, and the original bound `4 - s₃ = 2` holds for the ordinary interiors of both sides together. -/
theorem third_bound (gr : Groups G place 2 (untouched G place 2).card) (h2 : (sides G place 2).card = 2) {n : V} {r : Bool} (pn : place n = plane 2 r) (m2 : mul G n = 2) :
    Unpaired G place 2 n ∧ (Finset.univ.filter fun v => mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v).card ≤ 2 := by
  have sub : (bases G).filter (fun t => n ∈ t) ⊆ sides G place 2 := fun t ht => third_side Fr pn (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2
  have e := Finset.eq_of_subset_of_card_le sub (by rw [h2]; exact m2.ge)
  have on : ∀ t ∈ sides G place 2, n ∈ t := fun t ht => (Finset.mem_filter.1 (by rw [e]; exact ht : t ∈ (bases G).filter fun t => n ∈ t)).2
  have U : Unpaired G place 2 n := ⟨⟨r, pn⟩, fun h' s' a ph => by
    have := (third_private Fr h2 pn ph a.ne).1; omega⟩
  refine ⟨U, ?_⟩
  have g := gr.unpaired n U
  have u := Fr.untouched_card 2
  refine le_trans ?_ (show ((untouched G place 2).filter fun t => ∃ v ∈ t, G.Adj n v).card ≤ 2 by omega)
  have ch : ∀ v, ∃ t, mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v → t ∈ untouched G place 2 ∧ v ∈ t ∧ G.Adj n v := fun v => by
    by_cases h : mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v
    swap
    · exact ⟨∅, fun k => absurd k h⟩
    obtain ⟨mv, ⟨q, pv⟩, t, ht, nt, vt⟩ := h
    have nv : n ≠ v := by rintro rfl; rw [pn] at pv; cases pv
    obtain ⟨t', ht', tt⟩ : ∃ t' ∈ (bases G).filter (fun t => v ∈ t), t' ≠ t := by
      refine Finset.exists_mem_ne ?_ t
      have : ((bases G).filter fun t => v ∈ t).card = 2 := mv
      omega
    obtain ⟨tb', vt'⟩ := Finset.mem_filter.1 ht'
    have off : ∀ w ∈ t', ∀ j, place w ≠ axis j := fun w hw j pw => by
      have wv : w ≠ v := by rintro rfl; rw [pw] at pv; cases pv
      exact Fr.geo.axis_inner pw pv (mem_adj tb' hw vt' wv)
    refine ⟨t', fun _ => ⟨Finset.mem_filter.2 ⟨tb', fun w hw => ⟨off w hw, fun r' pw => ?_⟩⟩, vt', mem_adj ht nt vt nv⟩⟩
    exact tt (base_eq Fr.geo.sq tb' ht nv (on _ (third_side Fr pw tb' hw)) vt' nt vt)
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
    exact (h n (close Fr.geo.sq tb b b' vw c c')).2 r pn

omit Fr in
/-- For a private normal the bound 2 is automatic: a side has only two other rays. -/
theorem third_automatic {n : V} {r : Bool} (pn : place n = plane 2 r) (m1 : mul G n = 1) : (Finset.univ.filter fun v => mul G v = 2 ∧ (∃ q, place v = inner q) ∧ Together G n v).card ≤ 2 := by
  obtain ⟨t, ht⟩ := Finset.card_eq_one.1 (show ((bases G).filter fun t => n ∈ t).card = 1 from m1)
  have h : t ∈ (bases G).filter fun t => n ∈ t := by rw [ht]; simp
  obtain ⟨tb, nt⟩ := Finset.mem_filter.1 h
  refine (Finset.card_le_card (t := t.erase n) fun v hv => ?_).trans (by rw [Finset.card_erase_of_mem nt, (mem_bases.1 tb).2])
  obtain ⟨-, -, ⟨q, pv⟩, u, hu, nu, vu⟩ := (Finset.mem_filter.1 hv)
  have : u ∈ (bases G).filter fun t => n ∈ t := Finset.mem_filter.2 ⟨hu, nu⟩
  rw [ht, Finset.mem_singleton] at this
  exact Finset.mem_erase.2 ⟨by rintro rfl; rw [pn] at pv; injection pv, this ▸ vu⟩

end

/-! ### From rays to the rules -/

section
variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

/-- **`k = 3` at both ends** (066i). -/
theorem loads_three (A : Earlier) (H : PairSearch) (L : LinkSearch) (S : Covered x) {a b : V} (ha : mul 𝔾 a = 2) (hb : mul 𝔾 b = 2) (p : Extra 𝔾 a b) : load 𝔾 a = 3 ∧ load 𝔾 b = 3 := by
  have h := small_ends A H L S (shared_iff.2 ha.ge) (shared_iff.2 hb.ge) (partner_extra.2 p)
  have F := flat12 A S
  rw [load_kk F, load_kk F]
  unfold EndPrices.kk
  obtain ⟨h1, h2⟩ := h
  constructor
  · rcases h1 with h | h <;> omega
  · rcases h2 with h | h <;> omega

/-- **066j, section 1: the frame and its rules.** -/
theorem smallRules (A : Earlier) (H : PairSearch) (L : LinkSearch) (S : Covered x) {a b : V} (ha : mul 𝔾 a = 2) (hb : mul 𝔾 b = 2) (p : Extra 𝔾 a b) :
    ∃ (place : V → Place) (l : Fin 3 → V → ℝ) (s : Fin 3 → ℕ), SmallRules 𝔾 place l a b s := by
  have F := flat12 A S
  have h29 := S.order
  have h30 : Fintype.card V ≤ 30 := by omega
  obtain ⟨e, he, pa, pb, ab⟩ := exists_frame S.ks p
  have Fr : Frame 𝔾 (placeOf x e) (logOf x e) a b := ⟨TwoHighStars.geo S.ks he, S.twelve, mul_two F, pa, pb, ab, ha, hb⟩
  have hm : ∃ i, ∀ v, placeOf x e v ≠ axis i := ⟨2, ab⟩
  have h4 := TwoHighStars.four_triples S.ks he hm
  have r := Fr.rest
  have la := Fr.load_first; have lb := Fr.load_second
  obtain ⟨ka, kb⟩ := loads_three A H L S ha hb p
  let s : Fin 3 → ℕ := fun i => (sides 𝔾 (placeOf x e) i).card
  have hs : ∀ i, (sides 𝔾 (placeOf x e) i).card = s i := fun _ => rfl
  rw [hs] at la lb; rw [hs, hs, hs] at r
  have s2 : ∀ i, s i ≤ 2 := fun i => by
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    all_goals omega
  refine ⟨placeOf x e, logOf x e, s, { Fr with
    order := h29, sides_card := hs, row := ?_, words := TwoHighStars.words S.ks he hm, groups := fun i => TwoHighStars.groups S.ks he i ?_, degrees := fun t ht => ?_,
    private_extra := fun v hv => ?_, ordinary_extra := fun v hv hz => ?_, load_one := fun v => ?_, load_two := fun v w hvw => ?_, rule_B := fun t ht => ?_,
    two_extra := fun v hv h0 => ?_, high := fun v w hvw hv hw _ _ => ?_ }⟩
  · have ex : ∀ r : ℕ, s 2 = r → s = ![1, 1, r] := fun r h2 => by
      have h0 : s 0 = 1 := by omega
      have h1 : s 1 = 1 := by omega
      funext i; fin_cases i <;> simp_all
    rcases (by have := s2 2; omega : s 2 = 0 ∨ s 2 = 1 ∨ s 2 = 2) with h | h | h
    exacts [Or.inl (ex _ h), Or.inr (Or.inl (ex _ h)), Or.inr (Or.inr (ex _ h))]
  · have := Fr.untouched_card i; rw [hs] at this; have := s2 i; omega
  · have := TwoHighStars.degree_bound A.interiors S.ks h30 ht; omega
  · obtain ⟨w, hw⟩ := private_extra (needed A.twelve S) S.ks hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩
  · exact TwoHighStars.ordinary_extra S.ks (needed A.twelve S) (by omega) hz
  · have := A.six x S.ks h30 v; rw [S.twelve] at this; omega
  · have := pair_load_bound S.ks hvw.1 hvw.2; rw [S.twelve] at this; omega
  · have := TwoHighStars.rule_B S.ks ht; rw [S.twelve] at this; omega
  · rw [← mm_eq]; exact OrdinaryMatching.two_extra F A S.order (shared_iff.2 hv.ge) (by rw [zz_eq]; exact h0)
  · have := loads_three A H L S hv hw hvw; omega

/-- **THEOREM 066j.** -/
theorem noOrdinaryExtra (A : Earlier) (H : PairSearch) (L : LinkSearch) (M : SmallSearch) : NoOrdinaryExtra := by
  intro V _ x S v u hv hu p
  obtain ⟨place, l, s, R⟩ := smallRules A H L S hv hu p
  have n := M (orthGraph x) place l v u s R
  exact n (TwoThreefold.unc S.ks)

/-- **Every matching in the graph of bases is an independent selection.** -/
theorem matching_free (N : NoOrdinaryExtra) (S : Covered x) {M : Finset V} (m : Matching (bases 𝔾) M) : Cutting.NoRightAngle x (M : Set V) := fun a ha b hb e h =>
  matching_independent (G := 𝔾) m (fun v w hvw k => N x S v w k.1 k.2 hvw) a ha b hb ⟨e, h⟩

end

end ThreeNeighbours
