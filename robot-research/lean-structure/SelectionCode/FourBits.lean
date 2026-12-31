import SelectionCode.Twelve
import ThreeOnAPlane.Main
import SeventeenActive.Main

/-!
# Four independent bits across a small cut (082d, section 1)
-/

open scoped InnerProductSpace

namespace SelectionCode

open Classical Module TriangleRules
open BowTies (IsColouring IsRays Orth)
open TwoThreefold (bases mul)

/-! ### At most eighteen rays -/

/-- **What 051e, 051c and 053 give for a family of at most eighteen rays**: any ray can be selected, any two can be unselected, all rays orthogonal to a given vector can be unselected. -/
theorem few_rays (S : ThreeOnAPlane.Searches) {Y : Type} [Fintype Y] {y : Y → E} (hy : IsRays y) (h : Fintype.card Y ≤ 18) :
    (∀ v, ∃ c, IsColouring y Set.univ c ∧ v ∈ c) ∧ (∀ a b, a ≠ b → ∃ c, IsColouring y Set.univ c ∧ a ∉ c ∧ b ∉ c) ∧
      ∀ n : E, n ≠ 0 → ∃ c, IsColouring y Set.univ c ∧ ∀ v, ⟪n, y v⟫_ℝ = 0 → v ∉ c := by
  obtain ⟨S1, S2, S3⟩ := S
  refine ⟨fun v => ?_, fun a b ab => ?_, fun n hn => ?_⟩
  · by_contra c
    push Not at c
    have := SeventeenActive.zeroNeeds_twenty S1 S2 Y y v hy c
    omega
  · by_contra c
    push Not at c
    have := TwoZeros.zeroZeroNeeds_twenty S1 S2 S3 Y y a b hy ab fun c' hc' => by
      by_contra k; push Not at k; exact k.2 (c c' hc' k.1)
    omega
  · by_contra c
    have hz : ¬ThreeOnAPlane.CanBeZero y (ThreeOnAPlane.plane y n) := fun ⟨c', h1, h2⟩ => c ⟨c', h1, h2⟩
    have S : ThreeOnAPlane.Searches := ⟨S1, S2, S3⟩
    obtain ⟨R, ⟨hR, hi, -⟩, -⟩ := ThreeOnAPlane.detects S hy (by omega) hn hz
    rcases ThreeOnAPlane.sizes S hy (by omega) hn hR hi with k | k | k
    · have := ThreeOnAPlane.two_marked S hy (by omega) hn hR hi k; omega
    · have := (ThreeOnAPlane.three_marked S hy (by omega) hn hR hi k).1; omega
    · have := (ThreeOnAPlane.four_marked S hy (by omega) hn hR hi k).1; omega

variable {V : Type} [Fintype V] {x : V → E}

/-- A colouring of the induced family on `S`: no two selected rays of `S` at a right angle, one in every base inside `S`. -/
structure SideCol (x : V → E) (S : Finset V) (c : Set V) : Prop where
  sub : ∀ v ∈ c, v ∈ S
  ind : ∀ a ∈ c, ∀ b ∈ c, ¬(orthGraph x).Adj a b
  hit : ∀ t ∈ bases (orthGraph x), t ⊆ S → ∃ a ∈ t, a ∈ c

omit [Fintype V] in
lemma side_col [Fintype V] {S : Finset V} {c : Set {v // v ∈ S}} (h : IsColouring (fun v : {v // v ∈ S} => x v) Set.univ c) : SideCol x S (Subtype.val '' c) where
  sub := by rintro _ ⟨v, -, rfl⟩; exact v.2
  ind := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ab
    exact h.not_orth a ha b hb (fun e => ab.1 (congrArg Subtype.val e)) ab.2
  hit := by
    intro t ht hS
    obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := three_of (tri_bases x) ht
    have hp : p ∈ S := hS (by simp)
    have hq : q ∈ S := hS (by simp)
    have hr : r ∈ S := hS (by simp)
    obtain ⟨i, hi⟩ := h.meets ![⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩] (by
      intro i j n
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl n
        | exact pq.2
        | exact pr.2
        | exact qr.2
        | exact pq.symm.2
        | exact pr.symm.2
        | exact qr.symm.2) fun _ => trivial
    fin_cases i
    exacts [⟨p, by simp, _, hi, rfl⟩, ⟨q, by simp, _, hi, rfl⟩, ⟨r, by simp, _, hi, rfl⟩]

lemma sides_few (N : ThreeOnAPlane.Searches) (hx : IsRays x) {S : Finset V} (h : S.card ≤ 18) :
    (∀ v ∈ S, ∃ c, SideCol x S c ∧ v ∈ c) ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c, SideCol x S c ∧ a ∉ c ∧ b ∉ c) ∧ ∀ z, ∃ c, SideCol x S c ∧ ∀ v, (orthGraph x).Adj z v → v ∉ c := by
  obtain ⟨f1, f2, f3⟩ := few_rays N (y := fun v : {v // v ∈ S} => x v) ⟨fun v => hx.ne_zero v, fun v w n => hx.not_parallel v w fun e => n (Subtype.ext e)⟩ (by simpa using h)
  refine ⟨fun v hv => ?_, fun a ha b hb ab => ?_, fun z => ?_⟩
  · obtain ⟨c, hc, m⟩ := f1 ⟨v, hv⟩
    exact ⟨_, side_col hc, _, m, rfl⟩
  · obtain ⟨c, hc, m, m'⟩ := f2 ⟨a, ha⟩ ⟨b, hb⟩ fun e => ab (congrArg Subtype.val e)
    refine ⟨_, side_col hc, ?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩; exact m hu
    · rintro ⟨u, hu, rfl⟩; exact m' hu
  · obtain ⟨c, hc, m⟩ := f3 (x z) (hx.ne_zero z)
    refine ⟨_, side_col hc, ?_⟩
    rintro _ zv ⟨u, hu, rfl⟩; exact m u zv.2 hu

/-- **Gluing**: colourings of two sides with the same values on the common rays. -/
lemma no_glue (hU : GraphUncolourable (orthGraph x) (bases (orthGraph x))) {A D : Finset V} (hs : Sides x A D) (hb : ∀ t ∈ bases (orthGraph x), t ⊆ A ∨ t ⊆ D) {c d : Set V} (hc : SideCol x A c)
    (hd : SideCol x D d) (e : ∀ v ∈ A ∩ D, v ∈ c ↔ v ∈ d) : False := by
  have cross : ∀ a ∈ c, ∀ b ∈ d, ¬(orthGraph x).Adj a b := by
    intro a ha b hb ab
    rcases hs.inside a b ab with ⟨-, h⟩ | ⟨h, -⟩
    · exact hc.ind a ha b ((e b (Finset.mem_inter.2 ⟨h, hd.sub b hb⟩)).2 hb) ab
    · exact hd.ind a ((e a (Finset.mem_inter.2 ⟨hc.sub a ha, h⟩)).1 ha) b hb ab
  obtain ⟨t, ht, n⟩ := hU (c ∪ d) (by
    rintro a (ha | ha) b (hb | hb) ab
    exacts [hc.ind a ha b hb ab, cross a ha b hb ab, cross b hb a ha ab.symm, hd.ind a ha b hb ab])
  rcases hb t ht with h | h
  · obtain ⟨a, h1, h2⟩ := hc.hit t ht h; exact n a h1 (Or.inl h2)
  · obtain ⟨a, h1, h2⟩ := hd.hit t ht h; exact n a h1 (Or.inr h2)

/-- **Section 1**: the common rays of two sides with at most eighteen rays have at least four independent labels. -/
theorem rank_four (N : CutInputs) (h : TwelveCovered x) (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) {A D : Finset V} (hs : Sides x A D)
    (hb : ∀ t ∈ bases (orthGraph x), t ⊆ A ∨ t ⊆ D) (hA : A.card ≤ 18) (hD : D.card ≤ 18) : 4 ≤ rk (bases (orthGraph x)) (A ∩ D) := by
  have F := h.facts N.toInputs hn
  by_contra lt
  have h4 := N.common x A D (h.critical N.twelve (by omega)) (by omega) hs hA hD
  obtain ⟨a1, a2, a3⟩ := sides_few N.searches h.rays hA
  obtain ⟨d1, d2, d3⟩ := sides_few N.searches h.rays hD
  have adj : ∀ {t}, t ∈ bases (orthGraph x) → ∀ {a b}, a ∈ t → b ∈ t → a ≠ b → (orthGraph x).Adj a b := fun ht _ _ ha hb n => (tri_bases x _ ht).isClique ha hb n
  rcases low_rank F.tri F.flat F.girth F.seven h4 (by omega) with ⟨-, s, hs', t, ht, st, ⟨z, zs, zt⟩, e⟩ | ⟨-, t, ht, y, yt, e⟩ | ⟨-, s, hs', t, ht, st, z, zs, zt, e⟩
  · -- two bases with the common ray `z`: select it on both sides
    have zR : z ∈ A ∩ D := e ▸ Finset.mem_union_left t zs
    obtain ⟨c, hc, zc⟩ := a1 z (Finset.mem_inter.1 zR).1
    obtain ⟨d, hd, zd⟩ := d1 z (Finset.mem_inter.1 zR).2
    refine no_glue F.unc hs hb hc hd fun v hv => ?_
    by_cases vz : v = z
    · subst vz; exact ⟨fun _ => zd, fun _ => zc⟩
    · have : (orthGraph x).Adj z v := by
        rw [e, Finset.mem_union] at hv
        rcases hv with hv | hv
        exacts [adj hs' zs hv (Ne.symm vz), adj ht zt hv (Ne.symm vz)]
      exact ⟨fun k => (hc.ind z zc v k this).elim, fun k => (hd.ind z zd v k this).elim⟩
  · -- a base `t` and a further ray `y`: two of the three choices on each side, with `y` unselected
    have tR : t ⊆ A ∩ D := e ▸ Finset.subset_insert y t
    have yR : y ∈ A ∩ D := e ▸ Finset.mem_insert_self y t
    have two : ∀ {S : Finset V}, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∃ c, SideCol x S c ∧ a ∉ c ∧ b ∉ c) → t ⊆ S → y ∈ S → 2 ≤ {a ∈ t | ∃ c, SideCol x S c ∧ y ∉ c ∧ a ∈ c}.card := by
      intro S f2 tS yS
      have other : ∀ a ∈ t, ∃ b ∈ {a ∈ t | ∃ c, SideCol x S c ∧ y ∉ c ∧ a ∈ c}, b ≠ a := by
        intro a ha
        obtain ⟨c, hc, h1, h2⟩ := f2 y yS a (tS ha) fun e => yt (e ▸ ha)
        obtain ⟨b, hb, bc⟩ := hc.hit t ht tS
        exact ⟨b, Finset.mem_filter.2 ⟨hb, c, hc, h1, bc⟩, fun e => h2 (e ▸ bc)⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < t.card by rw [(tri_bases x t ht).card_eq]; norm_num)
      obtain ⟨b, hb, -⟩ := other a ha
      obtain ⟨b', hb', n⟩ := other b (Finset.mem_filter.1 hb).1
      exact Finset.one_lt_card.2 ⟨b', hb', b, hb, n⟩
    have p1 := two a2 (tR.trans Finset.inter_subset_left) (Finset.mem_inter.1 yR).1
    have p2 := two d2 (tR.trans Finset.inter_subset_right) (Finset.mem_inter.1 yR).2
    obtain ⟨a, ha⟩ : ({a ∈ t | ∃ c, SideCol x A c ∧ y ∉ c ∧ a ∈ c} ∩ {a ∈ t | ∃ c, SideCol x D c ∧ y ∉ c ∧ a ∈ c}).Nonempty := by
      rw [← Finset.card_pos]
      have u := Finset.card_union_add_card_inter {a ∈ t | ∃ c, SideCol x A c ∧ y ∉ c ∧ a ∈ c} {a ∈ t | ∃ c, SideCol x D c ∧ y ∉ c ∧ a ∈ c}
      have v := Finset.card_le_card (Finset.union_subset (Finset.filter_subset (fun a => ∃ c, SideCol x A c ∧ y ∉ c ∧ a ∈ c) t) (Finset.filter_subset (fun a => ∃ c, SideCol x D c ∧ y ∉ c ∧ a ∈ c) t))
      rw [(tri_bases x t ht).card_eq] at v
      omega
    rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at ha
    obtain ⟨⟨at', c, hc, yc, ac⟩, -, d, hd, yd, ad⟩ := ha
    refine no_glue F.unc hs hb hc hd fun v hv => ?_
    rw [e, Finset.mem_insert] at hv
    rcases hv with rfl | hv
    · exact ⟨fun k => (yc k).elim, fun k => (yd k).elim⟩
    · by_cases va : v = a
      · subst va; exact ⟨fun _ => ad, fun _ => ac⟩
      · have := adj ht at' hv (Ne.symm va)
        exact ⟨fun k => (hc.ind a ac v k this).elim, fun k => (hd.ind a ad v k this).elim⟩
  · -- the four mates of `z` are in a plane: unselect them all
    obtain ⟨c, hc, zc⟩ := a3 z
    obtain ⟨d, hd, zd⟩ := d3 z
    refine no_glue F.unc hs hb hc hd fun v hv => ?_
    rw [e, Finset.mem_erase, Finset.mem_union] at hv
    have : (orthGraph x).Adj z v := by
      rcases hv.2 with hv' | hv'
      exacts [adj hs' zs hv' (Ne.symm hv.1), adj ht zt hv' (Ne.symm hv.1)]
    exact ⟨fun k => (zc v this k).elim, fun k => (zd v this k).elim⟩

/-! ### Freely specifiable bits -/

section
variable {T : Finset (Finset V)}

/-- A part of `R` whose labels are a basis of the span. -/
lemma exists_free (R : Finset V) : ∃ U ⊆ R, labels T U = labels T R ∧ U.card = rk T R := by
  induction R using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl _, rfl, (Nat.le_zero.1 ((rk_le_card ∅).trans (by simp))).symm⟩
  | insert v R hv ih =>
    obtain ⟨U, h1, h2, h3⟩ := ih
    have e : ∀ W, labels T (insert v W) = labels T {v} ⊔ labels T W := fun W => by rw [Finset.insert_eq, labels_union]
    by_cases m : labels T {v} ≤ labels T R
    · refine ⟨U, h1.trans (Finset.subset_insert v R), ?_, ?_⟩
      · rw [e, sup_eq_right.2 m, h2]
      · rw [h3, rk, rk, e, sup_eq_right.2 m]
    · refine ⟨insert v U, Finset.insert_subset_insert v h1, by rw [e, e, h2], ?_⟩
      have lt : rk T R < rk T (insert v R) := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (labels_mono (Finset.subset_insert v R)) fun k => m (by rw [k, e]; exact le_sup_left))
      have le : rk T (insert v R) ≤ rk T {v} + rk T R := by unfold rk; rw [e]; exact Submodule.finrank_add_le_finrank_add_finrank _ _
      have one : rk T {v} ≤ 1 := (rk_le_card _).trans (Finset.card_singleton v).le
      rw [Finset.card_insert_of_notMem fun k => hv (h1 k), h3]
      omega

/-- With `rk R` at least `k`, some `k` rays of `R` can be given any values by words of the code. -/
theorem free_bits {R : Finset V} {k : ℕ} (h : k ≤ rk T R) : ∃ U ⊆ R, U.card = k ∧ ∀ s : V → F2, ∃ b ∈ code T, ∀ v ∈ U, b v = s v := by
  obtain ⟨U, h1, h2, h3⟩ := exists_free (T := T) R
  obtain ⟨W, hW, hc⟩ := Finset.exists_subset_card_eq (h3 ▸ h)
  refine ⟨W, hW.trans h1, hc, fun s => ?_⟩
  have top : strings T U = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [finrank_strings, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, h3]; unfold rk; rw [h2])
  obtain ⟨b, hb, e⟩ := mem_strings.1 (top ▸ Submodule.mem_top : (fun v : {v // v ∈ U} => s v.1) ∈ strings T U)
  exact ⟨b, hb, fun v hv => (e ⟨v, hW hv⟩).symm⟩
end

/-- The two families of sites of a cut are two sides. -/
lemma sides_of_cut (hc : ∀ v, 1 ≤ mul (orthGraph x) v) (hn : 19 ≤ Fintype.card V) {A D : Finset (Finset V)} (h : A ∪ D = sites (orthGraph x) (bases (orthGraph x))) (hA : (rays A).card ≤ 18)
    (hD : (rays D).card ≤ 18) : Sides x (rays A) (rays D) where
  cover v := by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (hc v)
    obtain ⟨t1, t2⟩ := Finset.mem_filter.1 ht
    have : t ∈ A ∪ D := h ▸ mem_sites.2 (Or.inl t1)
    rcases Finset.mem_union.1 this with k | k
    exacts [Or.inl (mem_rays.2 ⟨t, k, t2⟩), Or.inr (mem_rays.2 ⟨t, k, t2⟩)]
  properA := by
    by_contra n; push Not at n
    have := Finset.card_le_card (show Finset.univ ⊆ rays A from fun v _ => n v)
    rw [Finset.card_univ] at this; omega
  properB := by
    by_contra n; push Not at n
    have := Finset.card_le_card (show Finset.univ ⊆ rays D from fun v _ => n v)
    rw [Finset.card_univ] at this; omega
  inside a b ab := by
    obtain ⟨F, hF, ha, hb⟩ := site_of (T := bases (orthGraph x)) ab
    rcases Finset.mem_union.1 (h ▸ hF : F ∈ A ∪ D) with k | k
    exacts [Or.inl ⟨mem_rays.2 ⟨F, k, ha⟩, mem_rays.2 ⟨F, k, hb⟩⟩, Or.inr ⟨mem_rays.2 ⟨F, k, ha⟩, mem_rays.2 ⟨F, k, hb⟩⟩]

/-- **The theorem of 082d**: across a cut of the sites into two families that use at most eighteen rays each, the matrix of the code has rank at least sixteen over every field; the common rays
have at least sixteen boundary strings, and some four of them take any values. -/
theorem four_bits (N : CutInputs) (h : TwelveCovered x) (hn : Fintype.card V = 29 ∨ Fintype.card V = 30) {A D : Finset (Finset V)} (hAD : A ∪ D = sites (orthGraph x) (bases (orthGraph x)))
    (hA : (rays A).card ≤ 18) (hD : (rays D).card ≤ 18) :
    (∀ (K : Type) [Field K], 16 ≤ (cutMatrix (bases (orthGraph x)) K A D).rank) ∧ 16 ≤ Nat.card (strings (bases (orthGraph x)) (rays A ∩ rays D)) ∧
      ∃ U ⊆ rays A ∩ rays D, U.card = 4 ∧ ∀ s : V → F2, ∃ b ∈ code (bases (orthGraph x)), ∀ v ∈ U, b v = s v := by
  have hT : ∀ t ∈ bases (orthGraph x), t ∈ A ∨ t ∈ D := fun t ht => Finset.mem_union.1 (hAD ▸ mem_sites.2 (Or.inl ht))
  have h4 := rank_four N h hn (sides_of_cut h.covered (by omega) hAD hA hD)
    (fun t ht => (hT t ht).imp (fun k v hv => mem_rays.2 ⟨t, k, hv⟩) fun k v hv => mem_rays.2 ⟨t, k, hv⟩) hA hD
  have p : 16 ≤ 2 ^ rk (bases (orthGraph x)) (rays A ∩ rays D) := (Nat.pow_le_pow_right (by norm_num) h4 : 2 ^ 4 ≤ _)
  exact ⟨fun K _ => by rw [rank_cut K hT]; exact p, by rw [card_strings]; exact p, free_bits h4⟩

end SelectionCode
