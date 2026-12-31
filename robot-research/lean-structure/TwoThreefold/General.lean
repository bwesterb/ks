import TwoThreefold.Main
import TwoThreefold.Count

/-!
# More than the text needs, and the text's own argument for `sᵢ ≥ 1`
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open TwelveInterior hiding pos
open SevenApart30

namespace TwoThreefold

open Place

variable {V : Type} [Fintype V] {x : V → E}

/-- **Section 1, `sᵢ ≥ 1` for a ray in many bases, by the argument of the text, without ray-criticality.**  `a`, `b`, `c` are the
three axes, `c` is in no other base, `b` is in a second one, and `T ≤ r(a) + 9` (at twelve bases: `r(a) = 3`).  Any number of rays. -/
theorem side_of_many (h : IsKS x) {e : Fin 3 → E} {p : Fin 3 → V} (he : Orthonormal ℝ e) (hp : ∀ i, OnLine x (e i) (p i))
    {a b c : Fin 3} (ab : a ≠ b) (hall : ∀ i, i = a ∨ i = b ∨ i = c) (hc : mul (orthGraph x) (p c) = 1) (hb : 2 ≤ mul (orthGraph x) (p b))
    (hT : (bases (orthGraph x)).card ≤ mul (orthGraph x) (p a) + 9) : (sides (orthGraph x) (placeOf x e) p a).Nonempty := by
  by_contra hno
  have hx := ks_rays h
  have P := placed_of hx he hp
  set G := orthGraph x
  have mB : ∀ j, p j ∈ Finset.univ.image p := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- a mate `y` of `b` outside the frame, set to one
  obtain ⟨t₀, ht₀, h0B⟩ := Finset.exists_mem_ne (s := (bases G).filter fun t => p b ∈ t) (by unfold mul times at hb; omega) (Finset.univ.image p)
  obtain ⟨tb, bt⟩ := Finset.mem_filter.1 ht₀
  obtain ⟨y, hy, yb, -⟩ := third tb (p b) (p b)
  obtain ⟨s, hs⟩ := P.wing tb h0B bt hy yb
  have nay : ¬G.Adj (p a) y := fun o => by
    rcases (P.axis_adj a y).1 o with ⟨j, -, rfl⟩ | ⟨s', hs'⟩
    · rw [P.axis_place] at hs; cases hs
    · rw [hs] at hs'; cases hs'; exact ab rfl
  have ya : p a ≠ y := by rintro rfl; rw [P.axis_place] at hs; cases hs
  let F := (bases G).filter fun t => p a ∉ t ∧ y ∉ t
  have cF : F.card ≤ 8 := by
    have c1 := Finset.card_filter_add_card_filter_not (s := bases G) (fun t => p a ∈ t)
    have c2 : F.card < ((bases G).filter fun t => p a ∉ t).card := by
      refine Finset.card_lt_card ⟨fun t ht => ?_, fun hs => ?_⟩
      · obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 ht; exact Finset.mem_filter.2 ⟨h1, h2⟩
      · have : t₀ ∈ F := hs (Finset.mem_filter.2 ⟨tb, fun ha => nay ((mem_bases.1 tb).1 _ ha y hy ya)⟩)
        exact (Finset.mem_filter.1 this).2.2 hy
    unfold mul times at hT
    omega
  obtain ⟨c', hc', hyc, hit⟩ := NineRequired.exists_choice hx (v := y) (F := F) (fun t ht => by
    obtain ⟨h1, -, h2⟩ := Finset.mem_filter.1 ht
    exact ⟨SixResidual.isBase_of (ks_system h).1 t h1, h2⟩) cF
  have ind : ∀ u ∈ c', ∀ w ∈ c', ¬G.Adj u w := fun u hu w hw o => hc' u hu w hw o.1 o.2
  -- `b` is zero, so the axis `a` can be set to one
  have bz : p b ∉ c' := fun hbc => ind _ hbc _ hyc ((mem_bases.1 tb).1 _ bt y hy yb.symm)
  obtain ⟨t, ht, miss⟩ := unc h {w | w ∈ c' ∧ ¬G.Adj (p a) w ∨ w = p a} (by
    rintro u (⟨hu, hu'⟩ | rfl) w (⟨hw, hw'⟩ | rfl)
    · exact ind u hu w hw
    · exact fun o => hu' o.symm
    · exact hw'
    · exact G.loopless.irrefl _)
  have hat : p a ∉ t := fun h => miss _ h (Or.inr rfl)
  have hyt : y ∉ t := fun h => miss _ h (Or.inl ⟨hyc, nay⟩)
  have tB : t ≠ Finset.univ.image p := by rintro rfl; exact hat (mB a)
  have ct : p c ∉ t := fun hct => tB (Finset.card_le_one.1 (le_of_eq hc) t (Finset.mem_filter.2 ⟨ht, hct⟩) _
    (Finset.mem_filter.2 ⟨P.frame_base, mB c⟩))
  obtain ⟨u, hu, huc⟩ := hit t (Finset.mem_filter.2 ⟨ht, hat, hyt⟩)
  have au : G.Adj (p a) u := by by_contra h; exact miss u hu (Or.inl ⟨huc, h⟩)
  rcases (P.axis_adj a u).1 au with ⟨j, hj, rfl⟩ | ⟨s', hs'⟩
  · rcases hall j with rfl | rfl | rfl
    exacts [hj rfl, bz huc, ct hu]
  · -- `u` lies in the plane `a`: its base is a side, or contains an axis
    by_cases hbt : p b ∈ t
    · obtain ⟨s'', hs''⟩ := P.wing ht tB hbt hu (by rintro rfl; exact bz huc)
      rw [hs'] at hs''; cases hs''; exact ab rfl
    · refine hno ⟨t, Finset.mem_filter.2 ⟨ht, fun j => ?_, u, hu, s', hs'⟩⟩
      rcases hall j with rfl | rfl | rfl
      exacts [hat, hbt, ct]

/-- **The words of the seven remaining bases** (section 2): the test that `high_frame.py` applies before anything else holds for every
frame that is a base of a system, with any number of bases. -/
theorem words_of (h : IsKS x) {e : Fin 3 → E} {p : Fin 3 → V} (he : Orthonormal ℝ e) (hp : ∀ i, OnLine x (e i) (p i)) {q : Fin 4}
    (hq : ∀ t ∈ bases (orthGraph x), (∀ v ∈ t, ∃ q', placeOf x e v = inner q') → ∃ v ∈ t, placeOf x e v = inner q) (i : Fin 3) :
    ∃ t ∈ sides (orthGraph x) (placeOf x e) p i, ∀ v ∈ t, placeOf x e v ≠ inner q :=
  (placed_of (ks_rays h) he hp).blocked_octant (unc h) hq i

/-- The sum of the squares of the multiplicities at twelve bases is at most 84 (056e), and at most `12` pairs (base, ray in three
bases) exist, because every base has at most one such ray: at most four rays are in three bases. -/
theorem Twelve.at_most_four (h : Twelve x) (H : FourteenInterior) (S₇ : SevenSearch) (S : HighSearch) :
    (Finset.univ.filter fun v => mul (orthGraph x) v = 3).card ≤ 4 := by
  have key : ∑ v with mul (orthGraph x) v = 3, mul (orthGraph x) v ≤ 12 := by
    have : ∑ v with mul (orthGraph x) v = 3, mul (orthGraph x) v =
        ∑ t ∈ bases (orthGraph x), (t.filter fun v => mul (orthGraph x) v = 3).card := by
      conv_lhs => rw [Finset.sum_congr rfl fun v _ => show mul (orthGraph x) v = ∑ t ∈ bases (orthGraph x), if v ∈ t then 1 else 0 from
        Finset.card_filter _ _]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.card_filter, Finset.filter_filter]
      congr 1; ext v; simp [and_comm]
    rw [this]
    refine (Finset.sum_le_card_nsmul _ _ 1 fun t ht => (h.base_total H S₇ S ht).2).trans ?_
    rw [h.twelve]; norm_num
  rw [Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2, Finset.sum_const, smul_eq_mul] at key
  omega

end TwoThreefold
