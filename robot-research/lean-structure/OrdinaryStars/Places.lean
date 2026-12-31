import OrdinaryStars.Arrows

/-!
# The four kinds of private rays, and where the extra neighbours of a ray lie

`Yr`: private rays with a high mate (`Y = W ∪ B` of the text); `Hr`: private rays with `h` as their only centre mate; `Lr`: the rays
of the loose bases.  `star v y`: the extra neighbours of `v` in the star of the high centre `y` (`y` itself or a mate of `y`); at most
one, by uniqueness of the common perpendicular.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OrdinaryStars

open EndPrices
open SharedWinner (basesAt Shared)
open TurnsHarmonic (Com mem_par mate_base mem_mates_of adj_split noSq sum_adj)
open TwoThreefold (load)
open ThreeStars

variable {V : Type} [Fintype V] {x : V → E} {h : V}

local notation "𝔾" => orthGraph x

noncomputable def Yr (x : V → E) : Finset V := {v | numBases (orthGraph x) v = 1 ∧ 0 < zc x v}
noncomputable def Hr (x : V → E) (h : V) : Finset V := {v | numBases (orthGraph x) v = 1 ∧ zc x v = 0 ∧ zh x h v = 1}
noncomputable def Lr (x : V → E) (h : V) : Finset V := {v | numBases (orthGraph x) v = 1 ∧ zc x v = 0 ∧ zh x h v = 0}

/-- The loose bases: all three rays private. -/
noncomputable def loose (x : V → E) : Finset (Finset V) := {t ∈ bases (orthGraph x) | ∀ v ∈ t, numBases (orthGraph x) v = 1}

/-- The extra neighbours of `v` in `Y`, `H`, `L`. -/
noncomputable def nY (x : V → E) (v : V) : ℕ := {u ∈ partners (orthGraph x) v | u ∈ Yr x}.card
noncomputable def nH (x : V → E) (h v : V) : ℕ := {u ∈ partners (orthGraph x) v | u ∈ Hr x h}.card
noncomputable def nL (x : V → E) (h v : V) : ℕ := {u ∈ partners (orthGraph x) v | u ∈ Lr x h}.card

/-- The extra neighbours of `v` in the star of `y`. -/
noncomputable def star (x : V → E) (v y : V) : Finset V := {u ∈ partners (orthGraph x) v | u = y ∨ Com (orthGraph x) y u}

theorem mem_Y {v : V} : v ∈ Yr x ↔ numBases 𝔾 v = 1 ∧ 0 < zc x v := by simp [Yr]
theorem mem_H {v : V} : v ∈ Hr x h ↔ numBases 𝔾 v = 1 ∧ zc x v = 0 ∧ zh x h v = 1 := by simp [Hr]
theorem mem_L {v : V} : v ∈ Lr x h ↔ numBases 𝔾 v = 1 ∧ zc x v = 0 ∧ zh x h v = 0 := by simp [Lr]

theorem H_adj {v : V} (hv : v ∈ Hr x h) : (𝔾).Adj v h := by
  obtain ⟨h1, h2⟩ := zh_one.1 (mem_H.1 hv).2.2; exact com_adj h2 h1.symm

namespace Stars
variable (S : Stars x h)
include S

/-! ### No ring of four, in the forms used below -/

/-- Two orthogonal rays with a common perpendicular ray form a base with it. -/
theorem tri_com {a b c : V} (h1 : (𝔾).Adj a b) (h2 : (𝔾).Adj a c) (h3 : (𝔾).Adj b c) : Com 𝔾 a b :=
  ⟨{a, b, c}, base_of h1 h2 h3, by simp, by simp⟩

theorem common {a b c d : V} (hab : a ≠ b) (h1 : (𝔾).Adj a c) (h2 : (𝔾).Adj b c) (h3 : (𝔾).Adj a d) (h4 : (𝔾).Adj b d) : c = d := by
  by_contra hne; exact S.sq a b c d hab hne h1 h3 h2 h4

theorem star_le {v y : V} (hvy : v ≠ y) : (star x v y).card ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
  have a1 := mem_par.1 a1
  have b1 := mem_par.1 b1
  have key : ∀ u, Partner 𝔾 v y → Partner 𝔾 v u → Com 𝔾 y u → u = y := fun u h1 h2 h3 => by
    by_contra hne
    exact h1.2 ⟨u, h2.1, com_adj h3 (Ne.symm hne)⟩
  rcases a2 with rfl | a2 <;> rcases b2 with rfl | b2
  · rfl
  · exact (key b a1 b1 b2).symm
  · exact key a b1 a1 a2
  · by_cases ay : a = y
    · subst ay; exact (key b a1 b1 b2).symm
    by_cases by' : b = y
    · subst by'; exact key a b1 a1 a2
    exact S.common hvy a1.1 (com_adj a2 (Ne.symm ay)) b1.1 (com_adj b2 (Ne.symm by'))

/-- A mate `v` of `h` has no extra neighbour in the star of a high centre orthogonal to `h`. -/
theorem star_h {v y : V} (hv : Com 𝔾 v h) (hvh : v ≠ h) (hvy : v ≠ y) (hy : (𝔾).Adj y h) : star x v y = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u hu hn => ?_
  have hu := mem_par.1 hu
  have vh := com_adj hv hvh
  rcases hn with rfl | hn
  · exact hu.2 ⟨h, vh, hy⟩
  · by_cases uy : u = y
    · subst uy; exact hu.2 ⟨h, vh, hy⟩
    have : u = h := S.common hvy hu.1 (com_adj hn (Ne.symm uy)) vh hy
    subst this; exact not_com hu hv

/-- If a ray `v` of the base `F` has the extra neighbour `y`, no other ray of `F` has an extra neighbour in the star of `y`. -/
theorem star_mate {v v' y : V} {F : Finset V} (hF : F ∈ bases 𝔾) (hv : v ∈ F) (hv' : v' ∈ F) (hne : v ≠ v') (hy : Partner 𝔾 v y) :
    star x v' y = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun u hu hn => ?_
  have hu := mem_par.1 hu
  have nF : y ∉ F := fun k => not_com hy ⟨F, hF, hv, k⟩
  rcases hn with rfl | ⟨t, t1, t2, t3⟩
  · exact nF (mem_of_two S.sq hF hv hv' hne hy.1.symm hu.1.symm)
  · obtain ⟨c, c1, c2⟩ := meets S.sq hF hv hv' hne (Finset.mem_filter.2 ⟨t1, y, t2, hy.1⟩) (Finset.mem_filter.2 ⟨t1, u, t3, hu.1⟩)
    have vt : v ∈ t := by
      by_cases cv : c = v
      · exact cv ▸ c2
      · exact mem_of_two S.sq t1 c2 t2 (by rintro rfl; exact nF c1) (adj_of hF hv c1 (Ne.symm cv)) hy.1
    exact not_com hy ⟨t, t1, vt, t2⟩

/-! ### Loose bases -/

theorem loose_base {v : V} (hv : v ∈ Lr x h) {t : Finset V} (ht : t ∈ bases 𝔾) (hvt : v ∈ t) : t ∈ loose x := by
  obtain ⟨h1, h2, h3⟩ := mem_L.1 hv
  refine Finset.mem_filter.2 ⟨ht, fun c hc => ?_⟩
  by_cases hcv : c = v
  · exact hcv ▸ h1
  rcases S.rest c with rfl | e | e
  · have : zh x c v = 1 := zh_one.2 ⟨hcv, t, ht, hvt, hc⟩
    omega
  · exact e
  · have : 0 < zc x v := zc_pos.2 ⟨c, hcv, ⟨t, ht, hvt, hc⟩, e⟩
    omega

theorem mem_loose {v : V} {t : Finset V} (ht : t ∈ loose x) (hvt : v ∈ t) : v ∈ Lr x h := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
  have hv := h2 v hvt
  refine mem_L.2 ⟨hv, ?_, ?_⟩
  · by_contra hn
    obtain ⟨c, c0, ⟨s, s1, s2, s3⟩, c2⟩ := zc_pos.1 (Nat.pos_of_ne_zero hn)
    have := h2 c (base_private hv s1 h1 s2 hvt ▸ s3); omega
  · by_contra hn
    have h1' : zh x h v = 1 := by have := zh_le (x := x) (h := h) v; omega
    obtain ⟨-, s, s1, s2, s3⟩ := zh_one.1 h1'
    have := h2 h (base_private hv s1 h1 s2 hvt ▸ s3); have := S.two; omega

/-- **`1 + s` loose bases.** -/
theorem card_loose : (loose x).card = 1 + zc x h := by
  let A := (hi x).biUnion fun c => basesAt (bases 𝔾) c
  let B := basesAt (bases 𝔾) h
  have cA : A.card = 9 := by
    rw [Finset.card_biUnion, Finset.sum_congr rfl fun c hc => show (basesAt (bases 𝔾) c).card = 3 from mem_hi.1 hc,
      Finset.sum_const, S.three]; · rfl
    intro c hc d hd hcd
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨t1, t2⟩ := mem_basesAt.1 h1
    exact hcd (S.hi_com (mem_hi.1 hc) (mem_hi.1 hd) ⟨t, t1, t2, (mem_basesAt.1 h2).2⟩)
  have cB : B.card = 2 := S.two
  have cAB : (A ∩ B).card = zc x h := by
    have hmem : ∀ u ∈ {u ∈ mates 𝔾 h | numBases 𝔾 u = 3}, ∃ t ∈ bases 𝔾, h ∈ t ∧ u ∈ t := fun u hu =>
      (mem_mates.1 (Finset.mem_filter.1 hu).1).2
    choose! f f1 f2 f3 using hmem
    symm
    refine Finset.card_bij (fun u _ => f u) (fun u hu => ?_) (fun u hu w hw e => ?_) fun t ht => ?_
    · exact Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨u, mem_hi.2 (Finset.mem_filter.1 hu).2, mem_basesAt.2 ⟨f1 u hu, f3 u hu⟩⟩,
        mem_basesAt.2 ⟨f1 u hu, f2 u hu⟩⟩
    · have e : f u = f w := e
      exact S.hi_com (Finset.mem_filter.1 hu).2 (Finset.mem_filter.1 hw).2 ⟨f u, f1 u hu, f3 u hu, e ▸ f3 w hw⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.1 ht
      obtain ⟨c, c1, c2⟩ := Finset.mem_biUnion.1 h1
      obtain ⟨t1, t2⟩ := mem_basesAt.1 c2
      have ht' := (mem_basesAt.1 h2).2
      have hu : c ∈ {u ∈ mates 𝔾 h | numBases 𝔾 u = 3} :=
        Finset.mem_filter.2 ⟨mem_mates_of t1 ht' t2 (S.h_ne (mem_hi.1 c1)), mem_hi.1 c1⟩
      exact ⟨c, hu, base_unique S.sq (f1 c hu) t1 (S.h_ne (mem_hi.1 c1)).symm (f2 c hu) (f3 c hu) ht' t2⟩
  have e : loose x = bases 𝔾 \ (A ∪ B) := by
    ext t
    simp only [loose, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, A, B, Finset.mem_biUnion, mem_basesAt, mem_hi, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_, fun k => ?_⟩
      · rintro ⟨c, c1, -, c2⟩; have := h2 c c2; omega
      · have := h2 h k.2; have := S.two; omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, fun v hv => ?_⟩
      rcases S.rest v with rfl | e | e
      exacts [absurd ⟨h1, hv⟩ h3, e, absurd ⟨v, e, h1, hv⟩ h2]
  have sub : A ∪ B ⊆ bases 𝔾 := by
    refine Finset.union_subset (Finset.biUnion_subset.2 fun c _ t ht => (mem_basesAt.1 ht).1) fun t ht => (mem_basesAt.1 ht).1
  have h1 := Finset.card_union_add_card_inter A B
  rw [e, Finset.card_sdiff_of_subset sub, S.card_bases]
  have := S.s_le
  omega

/-- The extra neighbours of `u` in loose bases: one at most in each. -/
theorem nL_le (u : V) : nL x h u ≤ ((loose x).filter fun t => t ∈ touched 𝔾 u ∧ u ∉ t).card := by
  have ex : ∀ a, ∃ t, t ∈ bases 𝔾 ∧ a ∈ t := fun a => S.covered a
  choose b b1 b2 using ex
  refine Finset.card_le_card_of_injOn b (fun a ha => ?_) fun a ha a' ha' e => ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    have h1 := mem_par.1 h1
    exact Finset.mem_filter.2 ⟨S.loose_base h2 (b1 a) (b2 a), Finset.mem_filter.2 ⟨b1 a, a, b2 a, h1.1⟩,
      fun k => not_com h1 ⟨_, b1 a, k, b2 a⟩⟩
  · by_contra hne
    have h1 := mem_par.1 (Finset.mem_filter.1 ha).1
    have h2 := mem_par.1 (Finset.mem_filter.1 ha').1
    have : u ∈ b a := mem_of_two S.sq (b1 a) (b2 a) (by rw [e]; exact b2 a') hne h1.1 h2.1
    exact not_com h1 ⟨_, b1 a, this, b2 a⟩

theorem nL_le' (u : V) : nL x h u ≤ 1 + zc x h := by
  rw [← S.card_loose]; exact (S.nL_le u).trans (Finset.card_filter_le _ _)

/-- A ray of a loose base meets at most the other ones. -/
theorem nL_L {u : V} (hu : u ∈ Lr x h) : nL x h u ≤ zc x h := by
  obtain ⟨B, hB, uB⟩ := S.covered u
  refine (S.nL_le u).trans ?_
  have : (loose x).filter (fun t => t ∈ touched 𝔾 u ∧ u ∉ t) ⊆ (loose x).erase B := fun t ht => by
    obtain ⟨t1, -, t3⟩ := Finset.mem_filter.1 ht
    exact Finset.mem_erase.2 ⟨by rintro rfl; exact t3 uB, t1⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (S.loose_base hu hB uB), S.card_loose] at this; omega

/-! ### The extra neighbours in `H` -/

/-- At most one extra neighbour in `H`. -/
theorem nH_le {v : V} (hv : v ≠ h) : nH x h v ≤ 1 := by
  refine Finset.card_le_one.2 fun a ha b hb => ?_
  obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
  exact S.common hv (mem_par.1 a1).1 (H_adj a2).symm (mem_par.1 b1).1 (H_adj b2).symm

omit S in
/-- None if the ray is orthogonal to `h`, or `h` itself. -/
theorem nH_zero {v : V} (hv : v = h ∨ (𝔾).Adj v h) : nH x h v = 0 := by
  refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun u hu hn => ?_)
  have hu := mem_par.1 hu
  rcases hv with rfl | hv
  · exact not_com hu (com_symm (zh_one.1 (mem_H.1 hn).2.2).2)
  · exact hu.2 ⟨h, hv, H_adj hn⟩

/-! ### The partition of the extra neighbours -/

theorem kinds (u : V) : u = h ∨ numBases 𝔾 u = 3 ∨ u ∈ Yr x ∨ u ∈ Hr x h ∨ u ∈ Lr x h := by
  rcases S.rest u with e | e | e
  · exact Or.inl e
  · by_cases h1 : zc x u = 0
    · by_cases h2 : zh x h u = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inr (mem_L.2 ⟨e, h1, h2⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (mem_H.2 ⟨e, h1, by have := zh_le (x := x) (h := h) u; omega⟩))))
    · exact Or.inr (Or.inr (Or.inl (mem_Y.2 ⟨e, Nat.pos_of_ne_zero h1⟩)))
  · exact Or.inr (Or.inl e)

/-- **`m = o + p + n_Y + n_H + n_L`.** -/
theorem mm_split (v : V) : mm 𝔾 v = oo x h v + pp x v + nY x v + nH x h v + nL x h v := by
  have h1 : ∀ u ∈ partners 𝔾 v, 1 = (if u = h then 1 else 0) + (if numBases 𝔾 u = 3 then 1 else 0) + (if u ∈ Yr x then 1 else 0)
      + (if u ∈ Hr x h then 1 else 0) + (if u ∈ Lr x h then 1 else 0) := by
    intro u _
    have h2 := S.two
    rcases S.kinds u with rfl | e | e | e | e
    · simp [mem_Y, mem_H, mem_L, h2]
    · simp [mem_Y, mem_H, mem_L, e, S.h_ne e]
    · obtain ⟨a, b⟩ := mem_Y.1 e; simp [mem_Y, mem_H, mem_L, a, b, b.ne', S.priv_ne a]
    · obtain ⟨a, b, c⟩ := mem_H.1 e; simp [mem_Y, mem_H, mem_L, a, b, c, S.priv_ne a]
    · obtain ⟨a, b, c⟩ := mem_L.1 e; simp [mem_Y, mem_H, mem_L, a, b, c, S.priv_ne a]
  have h3 : mm 𝔾 v = ∑ u ∈ partners 𝔾 v, 1 := by simp [mm]
  rw [h3, Finset.sum_congr rfl h1]
  simp only [Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_ite_eq']
  rfl

/-- The extra neighbours in the three stars. -/
theorem nY_le (v : V) : pp x v + nY x v ≤ ∑ y ∈ hi x, (star x v y).card := by
  have hd : Disjoint {u ∈ partners 𝔾 v | numBases 𝔾 u = 3} {u ∈ partners 𝔾 v | u ∈ Yr x} := by
    rw [Finset.disjoint_left]; intro u h1 h2
    have := (Finset.mem_filter.1 h1).2; have := (mem_Y.1 (Finset.mem_filter.1 h2).2).1; omega
  unfold pp nY
  rw [← Finset.card_union_of_disjoint hd]
  refine (Finset.card_le_card fun u hu => ?_).trans Finset.card_biUnion_le
  rcases Finset.mem_union.1 hu with k | k
  · obtain ⟨k1, k2⟩ := Finset.mem_filter.1 k
    exact Finset.mem_biUnion.2 ⟨u, mem_hi.2 k2, Finset.mem_filter.2 ⟨k1, Or.inl rfl⟩⟩
  · obtain ⟨k1, k2⟩ := Finset.mem_filter.1 k
    obtain ⟨y, y0, y1, y2⟩ := zc_pos.1 (mem_Y.1 k2).2
    exact Finset.mem_biUnion.2 ⟨y, mem_hi.2 y2, Finset.mem_filter.2 ⟨k1, Or.inr (com_symm y1)⟩⟩

theorem nY_le3 {v : V} (hv : numBases 𝔾 v ≠ 3) : pp x v + nY x v ≤ 3 := by
  refine (S.nY_le v).trans ((Finset.sum_le_card_nsmul _ _ 1 fun y hy => S.star_le ?_).trans (by rw [S.three]; norm_num))
  rintro rfl; exact hv (mem_hi.1 hy)

/-! ### Extra pairs inside `Y` -/

/-- **An extra pair inside `Y` has `m = 2` at both ends**, and both ends are in wings without `h`. -/
theorem YY {u w : V} (hu : u ∈ Yr x) (hw : w ∈ Yr x) (huw : Partner 𝔾 u w) : mm 𝔾 u = 2 ∧ pp x u = 0 ∧ zh x h u = 0 := by
  obtain ⟨u1, u2⟩ := mem_Y.1 hu
  obtain ⟨w1, w2⟩ := mem_Y.1 hw
  have key : ∀ u w, numBases 𝔾 u = 1 → 0 < zc x w → Partner 𝔾 u w → 2 ≤ mm 𝔾 u := fun u w h1 h2 h3 => by
    by_contra hn
    obtain ⟨y, y0, y1, y2⟩ := zc_pos.1 h2
    exact S.no_target h1 (by have := S.mm_ge h1; omega) h3 y2 (com_adj y1 (Ne.symm y0))
  have a := key u w u1 w2 huw
  have b := key w u w1 u2 (partner_symm huw)
  have c := S.load2 huw
  rw [S.load_eq, S.load_eq] at c
  omega

end Stars
end OrdinaryStars
