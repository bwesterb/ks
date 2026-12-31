import ForcedOne24.Statement
import ForcedCosts.Degree
import OneSide.FiveSix
import LowMates.Extend

/-! # Five pair contexts at a mate of degree four (math-model 057zzf, section 1) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide LowMates ClosedNeighbourhood
open FifteenActive (actives hors Enumeration)
open SeventeenActive (OnlyOne16)

namespace ForcedOne24

variable {V : Type} {x : V → E} {u v w : V} {W A c : Set V} {P : Set (Finset V)} {t : Finset V}

/-! ### Bases as sets -/

theorem hit_fin (hc : IsColouring x A c) (ht : Exchange.IsBase x t) (hA : ∀ a ∈ t, a ∈ A) : ∃ a ∈ t, a ∈ c := by
  classical
  obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := triple_of_isBase ht
  rcases col_hit hc (hA a (by simp)) (hA b (by simp)) (hA d (by simp)) ab ad bd with h | h | h
  exacts [⟨a, by simp, h⟩, ⟨b, by simp, h⟩, ⟨d, by simp, h⟩]

theorem col_fin (hx : IsRays x) (h1 : c ⊆ A) (h2 : ∀ a ∈ c, ∀ b ∈ c, ¬Orth x a b)
    (h3 : ∀ t, Exchange.IsBase x t → (∀ a ∈ t, a ∈ A) → ∃ a ∈ t, a ∈ c) : IsColouring x A c := by
  classical
  refine col_mk h1 h2 fun a b d ha hb hd ab ad bd => ?_
  obtain ⟨z, hz, hc⟩ := h3 _ (isBase_triple hx ab ad bd) (by simp [ha, hb, hd])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl <;> tauto

theorem orth_in (ht : Exchange.IsBase x t) {a b : V} (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) : Orth x a b :=
  (ForcedCosts.adj_in ht ha hb hab).2

/-- A base with three given members. -/
theorem base_eq (ht : Exchange.IsBase x t) {a b d : V} (ha : a ∈ t) (hb : b ∈ t) (hd : d ∈ t) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) :
    ∀ z, z ∈ t ↔ z = a ∨ z = b ∨ z = d := by
  classical
  have e : ({a, b, d} : Finset V) = t := Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, ha, hb, hd])
    (by rw [ht.card_eq, Finset.card_eq_three.2 ⟨a, b, d, ab, ad, bd, rfl⟩])
  intro z; rw [← e]; simp

/-- The members of a base beside `a`. -/
theorem base_at (ht : Exchange.IsBase x t) {a : V} (ha : a ∈ t) :
    ∃ b d, Orth x a b ∧ Orth x a d ∧ Orth x b d ∧ b ∈ t ∧ d ∈ t ∧ ∀ z, z ∈ t ↔ z = a ∨ z = b ∨ z = d := by
  obtain ⟨b, d, ab, ad, bd, h⟩ := TypeCosts.triple_at ht ha
  have hb := (h b).2 (by simp); have hd := (h d).2 (by simp)
  exact ⟨b, d, orth_in ht ha hb ab, orth_in ht ha hd ad, orth_in ht hb hd bd, hb, hd, h⟩

/-- A base without `v` with a horizontal ray `h`: the two other rays are active. -/
theorem context_active (hx : IsRays x) (ht : Exchange.IsBase x t) (hv : v ∉ t) {h : V} (vh : Orth x v h) (hh : h ∈ t) :
    ∀ a ∈ t, a ≠ h → a ∈ active x v := by
  obtain ⟨b, d, hb, hd, bd, mb, md, all⟩ := base_at ht hh
  intro a ha hah
  rcases (all a).1 ha with rfl | rfl | rfl
  · exact absurd rfl hah
  · exact active_of hx vh hb hd bd (fun e => hv (e ▸ mb)) fun e => hv (e ▸ md)
  · exact active_of hx vh hd hb (orth_symm bd) (fun e => hv (e ▸ md)) fun e => hv (e ▸ mb)

/-! ### At least three labels -/

/-- **The common perpendicular of the exceptional pair** on twenty rays is at a right angle to a third ray of the twenty (051f). -/
theorem third_horizontal (hU : ForcedCosts.UniqueTwenty) [Finite V] (hx : IsRays x) {R : Set V} (hR : R.ncard ≤ 20) {p q : R} (hpq : p ≠ q)
    (hf : ForbidsZeroZero (fun z : R => x z) p q) (vp : Orth x v p) (vq : Orth x v q) : ∃ r ∈ R, r ≠ p.1 ∧ r ≠ q.1 ∧ Orth x v r := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨L, l, hl, hlab⟩ := hU _ _ p q (isRays_sub hx) hpq hf (by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])
  have o : ∀ i, (l i).1 = p.1 ∨ (l i).1 = q.1 → ⟪L.symm (x v), TwoZeros.twenty i⟫_ℝ = 0 := fun i hi => by
    have k : ⟪x v, x (l i)⟫_ℝ = 0 := by rcases hi with e | e <;> rw [e]; exacts [vp, vq]
    obtain ⟨r, hr, e⟩ := hl i
    rw [e, real_inner_smul_right] at k
    rw [← L.inner_map_map, L.apply_symm_apply]
    exact (mul_eq_zero.1 k).resolve_left hr
  have o17 := o 17 (by rcases hlab with ⟨e, -⟩ | ⟨-, e⟩ <;> simp [e])
  have o18 := o 18 (by rcases hlab with ⟨-, e⟩ | ⟨e, -⟩ <;> simp [e])
  have o19 : ⟪L.symm (x v), TwoZeros.twenty 19⟫_ℝ = 0 := by
    have : (3 : ℝ) • TwoZeros.twenty 19 = TwoZeros.twenty 18 - TwoZeros.twenty 17 := by
      ext i; fin_cases i <;> simp [TwoZeros.twenty, TwoZeros.vec20, TwoZeros.coords, TwoZeros.Zr.val]
    have k : (3 : ℝ) * ⟪L.symm (x v), TwoZeros.twenty 19⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, this, inner_sub_right, o17, o18, sub_zero]
    linarith
  have n1 : ∀ i : Fin 20, i ≠ 19 → (l 19).1 ≠ (l i).1 := fun i hi e => hi (l.injective (Subtype.ext e)).symm
  refine ⟨(l 19).1, (l 19).2, ?_, ?_, ?_⟩
  · rcases hlab with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> exact n1 _ (by decide)
  · rcases hlab with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact n1 _ (by decide)
  · obtain ⟨r, hr, e⟩ := hl 19
    change ⟪x v, x (l 19)⟫_ℝ = 0
    rw [e, real_inner_smul_right, ← L.symm.inner_map_map, L.symm_apply_apply, o19, mul_zero]

/-- **At least three labels occur** in every contradiction on at most 18 active rays. -/
theorem three_labels (h23 : ForcedOne.OneNeeds 23) (hU : ForcedCosts.UniqueTwenty) [Finite V] (hx : IsRays x) (hW : W ⊆ active x v)
    (hc : W.ncard ≤ 18) (hP : ∀ t ∈ P, IsContext x v W t) (no : ∀ c, ¬Row x W P c) : 3 ≤ (labels x v P).ncard := by
  classical
  have := Fintype.ofFinite V
  by_contra hlt
  obtain ⟨N, hN⟩ : ∃ N : Finset V, (N : Set V) = labels x v P := ⟨Set.Finite.toFinset (s := labels x v P) (Set.toFinite _), Set.Finite.coe_toFinset _⟩
  have mN : ∀ {z}, z ∈ N ↔ z ∈ labels x v P := fun {z} => by rw [← hN]; rfl
  have cN : N.card ≤ 2 := by rw [← Set.ncard_coe_finset, hN]; omega
  let R : Set V := W ∪ N
  have hR : R.ncard ≤ 20 := (Set.ncard_union_le _ _).trans (by rw [Set.ncard_coe_finset]; omega)
  obtain ⟨p, q, hpq, e, hf⟩ := ForcedCosts.two_of_forbid h23 hx hR (N := N) (fun z hz => Or.inr hz) cN fun c hc => by
    by_contra hno
    push Not at hno
    have cW : c ⊆ W := fun z hz => (hc.subset hz).resolve_right fun k => hno z k hz
    refine no c ⟨cW, fun a ha b hb => col_indep hx hc ha hb, fun t ht hA => hit_fin hc ht fun a ha => Or.inl (hA a ha), fun t ht => ?_⟩
    exact hit_fin hc (hP t ht).base fun a ha => ((hP t ht).other a ha).elim (fun k => Or.inr (mN.2 ⟨k, t, ht, ha⟩)) Or.inl
  have pN : p.1 ∈ N := by rw [e]; simp
  have qN : q.1 ∈ N := by rw [e]; simp
  obtain ⟨r, hr, rp, rq, vr⟩ := third_horizontal hU hx hR hpq hf (mN.1 pN).1 (mN.1 qN).1
  rcases hr with hr | hr
  · exact (hW hr).2 vr
  · have hr : r ∈ N := hr
    rw [e] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    exact hr.elim rp rq

/-! ### At least seventeen active rays -/

/-- **Not 15 or 16 active rays** (051b, section 1), if `v` has only four neighbours, two of them at a right angle: those contradictions need four labels,
pairwise not at a right angle. -/
theorem seventeen (h : Enumeration) (h16 : OnlyOne16) [Finite V] (hx : IsRays x) (hW : W ⊆ active x v)
    (hP : ∀ t ∈ P, IsContext x v W t) (no : ∀ c, ¬Row x W P c) (h4 : (horizontal x v).ncard = 4)
    (he : ∃ a b, Orth x v a ∧ Orth x v b ∧ Orth x a b) : 17 ≤ W.ncard := by
  classical
  by_contra hlt
  have hz : AllZero x (side x v W) v := by
    intro c hc hv
    have nh : ∀ a ∈ c, ¬Orth x v a := fun a ha => col_indep hx hc hv ha
    have act : ∀ a ∈ side x v W, a ∈ c → a ≠ v → a ∈ W := by
      rintro a (rfl | ha | ha) hac hav
      exacts [absurd rfl hav, absurd ha (nh a hac), ha]
    refine no (c ∩ W) ⟨fun _ h => h.2, fun a ha b hb => col_indep hx hc ha.1 hb.1, fun t ht hA => ?_, fun t ht => ?_⟩
    · obtain ⟨a, ha, hac⟩ := hit_fin hc ht fun a ha => Or.inr (Or.inr (hA a ha))
      exact ⟨a, ha, hac, hA a ha⟩
    · have k := hP t ht
      obtain ⟨a, ha, hac⟩ := hit_fin hc k.base fun a ha => Or.inr (k.other a ha)
      exact ⟨a, ha, hac, (k.other a ha).resolve_left (nh a hac)⟩
  rcases (fifteen_of_searches h h16 hx hW hz (by omega) he).2 with ⟨-, h6⟩ | ⟨L, l, F, hb⟩
  · omega
  have sub : l '' (actives : Set ℕ) ⊆ W := by rintro _ ⟨i, hi, rfl⟩; exact F.mem i hi
  have F0 : IsFifteen x v (l '' (actives : Set ℕ)) L l :=
    ⟨hx, sub.trans hW, F.state, fun i hi => ⟨i, hi, rfl⟩, F.dir, fun w hw w' hw' n n' => by
      obtain ⟨i, hi, rfl⟩ := hw; exact absurd rfl (n i hi)⟩
  have hg := F0.hor (by rintro _ ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩) hb
  have : Nonempty V := ⟨v⟩
  choose! g g1 g2 using hg
  have Pl : Placed x v W L l g := ⟨F, g1, g2⟩
  have D4 : (g '' (hors : Set ℕ)).ncard = 4 := by
    rw [Set.InjOn.ncard_image (fun d hd e he k => by by_contra hne; exact Pl.inj hd he hne k), Set.ncard_coe_finset]
    decide
  have e := Set.eq_of_subset_of_ncard_le (s := g '' (hors : Set ℕ)) (t := horizontal x v) (by rintro _ ⟨k, hk, rfl⟩; exact g1 k hk)
    (by omega) (Set.toFinite _)
  obtain ⟨a, b, va, vb, ab⟩ := he
  have ha : a ∈ g '' (hors : Set ℕ) := e ▸ va
  have hb : b ∈ g '' (hors : Set ℕ) := e ▸ vb
  obtain ⟨i, hi, rfl⟩ := ha
  obtain ⟨j, hj, rfl⟩ := hb
  exact Pl.apart hi hj ab

/-! ### A least contradiction inside a given one -/

theorem exists_least [Finite V] (hW : W ⊆ active x v) (hP : ∀ t ∈ P, IsContext x v W t) (no : ∀ c, ¬Row x W P c) :
    ∃ W' ⊆ W, ∃ P' ⊆ P, LeastContradiction x v W' P' := by
  classical
  let Q : Set V → Set (Finset V) := fun W' => {t | t ∈ P ∧ ∀ a ∈ t, Orth x v a ∨ a ∈ W'}
  have hQ : Q W = P := Set.ext fun t => ⟨fun h => h.1, fun h => ⟨h, (hP t h).other⟩⟩
  obtain ⟨W', hm⟩ := (Set.toFinite {W' : Set V | W' ⊆ W ∧ ∀ c, ¬Row x W' (Q W') c}).exists_minimal ⟨W, subset_rfl, by rwa [hQ]⟩
  obtain ⟨P', hm'⟩ := (Set.toFinite {P' : Set (Finset V) | P' ⊆ Q W' ∧ ∀ c, ¬Row x W' P' c}).exists_minimal ⟨Q W', subset_rfl, hm.prop.2⟩
  refine ⟨W', hm.prop.1, P', fun t ht => (hm'.prop.1 ht).1, hm.prop.1.trans hW, fun t ht => ?_, hm'.prop.2, fun w hw => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := hm'.prop.1 ht
    have := hP t h1
    exact ⟨this.base, this.out, this.label, h2⟩
  · by_contra hn
    push Not at hn
    have : ∀ c, ¬Row x (W' \ {w}) (Q (W' \ {w})) c := fun c hc => hn c ⟨hc.sub, hc.indep, hc.tri, fun t ht => hc.pairs t
      ⟨(hm'.prop.1 ht.1).1, fun a ha => ((hm'.prop.1 ht.1).2 a ha).imp_right fun k => ⟨k, fun e => ht.2 (e ▸ ha)⟩⟩⟩
    exact (hm.le_of_le ⟨Set.sdiff_subset.trans hm.prop.1, this⟩ Set.sdiff_subset hw).2 rfl
  · by_contra hn
    push Not at hn
    exact (hm'.le_of_le ⟨Set.sdiff_subset.trans hm'.prop.1, hn⟩ Set.sdiff_subset ht).2 rfl

/-! ### The claim -/

/-- The required bases `F` that avoid `v` and contain a neighbour of `v`. -/
def contexts (x : V → E) (v : V) (F : Set (Finset V)) : Set (Finset V) := {t | t ∈ F ∧ v ∉ t ∧ ∃ h ∈ t, Orth x v h}

/-- Colourings for a list `F` of required bases. -/
def Colours (x : V → E) (F : Set (Finset V)) (c : Set V) : Prop := (∀ a ∈ c, ∀ b ∈ c, ¬Orth x a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c

theorem colours_of_col {F : Set (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, Exchange.IsBase x t) (hc : IsColouring x Set.univ c) : Colours x F c :=
  ⟨fun _ ha _ hb => col_indep hx hc ha hb, fun t ht => hit_fin hc (hF t ht) fun _ _ => trivial⟩

/-- If a neighbour `u` of `v` is 1 in every colouring, the active rays with the contexts of `F` have no choice. -/
theorem no_row {F : Set (Finset V)} (hx : IsRays x) (hu : ∀ c, Colours x F c → u ∈ c) (hF : ∀ t ∈ F, Exchange.IsBase x t) (vu : Orth x v u) :
    ∀ c, ¬Row x (active x v) (contexts x v F) c := by
  intro c hc
  have h := hu (insert v c) ⟨?_, fun t ht => ?_⟩
  · rcases h with h | h
    exacts [hor_ne hx vu h, (hc.sub h).2 vu]
  · rintro a (rfl | ha) b (rfl | hb) o
    exacts [orth_irr hx _ o, (hc.sub hb).2 o, (hc.sub ha).2 (orth_symm o), hc.indep a ha b hb o]
  · by_cases hv : v ∈ t
    · exact ⟨v, hv, Or.inl rfl⟩
    by_cases hh : ∃ h ∈ t, Orth x v h
    · obtain ⟨a, ha, k⟩ := hc.pairs t ⟨ht, hv, hh⟩; exact ⟨a, ha, Or.inr k⟩
    · push Not at hh
      obtain ⟨a, ha, k⟩ := hc.tri t (hF t ht) fun a ha => ⟨fun e => hv (e ▸ ha), hh a ha⟩
      exact ⟨a, ha, Or.inr k⟩

theorem context_of {F : Set (Finset V)} (hx : IsRays x) (hF : ∀ t ∈ F, Exchange.IsBase x t) (ht : t ∈ contexts x v F) : IsContext x v (active x v) t := by
  obtain ⟨h1, h2, h, hh, vh⟩ := ht
  refine ⟨hF t h1, h2, ⟨h, hh, vh⟩, fun a ha => ?_⟩
  by_cases e : a = h
  · exact Or.inl (e ▸ vh)
  · exact Or.inr (context_active hx (hF t h1) h2 vh hh a ha e)

/-- **057zzf section 1, the claim.**  23 rays; `u` is 1 in every colouring of the required bases `F` (some of the bases of the rays); `v` is a mate of `u`
(`u, v, m` are pairwise at right angles) and has exactly four neighbours.  Then at least five bases of `F` avoid `v` and contain a neighbour of `v`; their
other two rays are active.  And at least three neighbours of `v` occur in them.  (The text asks that `u, v, m` stays required: not needed.) -/
theorem five_contexts (h : Enumeration) (h16 : OnlyOne16) (h23 : ForcedOne.OneNeeds 23) (hU : ForcedCosts.UniqueTwenty) (hS : FewPairsSearch)
    [Fintype V] (hx : IsRays x) (hn : Fintype.card V = 23) {F : Set (Finset V)} (hF : ∀ t ∈ F, Exchange.IsBase x t)
    (hu : ∀ c, Colours x F c → u ∈ c) {m : V} (vu : Orth x v u) (vm : Orth x v m) (um : Orth x u m) (h4 : (horizontal x v).ncard = 4) :
    5 ≤ (contexts x v F).ncard ∧ 3 ≤ (labels x v (contexts x v F)).ncard := by
  classical
  have no := no_row hx hu hF vu
  have ctx : ∀ t ∈ contexts x v F, IsContext x v (active x v) t := fun t => context_of hx hF
  have c18 : (active x v).ncard = 18 := by
    have e : (Set.univ : Set V) = ({v} ∪ horizontal x v) ∪ active x v := by
      ext z
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_iff]
      by_cases h1 : z = v
      · exact Or.inl (Or.inl h1)
      by_cases h2 : Orth x v z
      exacts [Or.inl (Or.inr h2), Or.inr ⟨h1, h2⟩]
    have := Set.ncard_univ V
    rw [e, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.ncard_singleton, h4,
      Nat.card_eq_fintype_card] at this
    · omega
    · rw [Set.disjoint_singleton_left]; exact orth_irr hx v
    · refine Set.disjoint_left.2 ?_
      rintro z (h1 | h1) h2
      exacts [h2.1 h1, h2.2 h1]
  refine ⟨?_, three_labels h23 hU hx subset_rfl c18.le ctx no⟩
  by_contra hlt
  obtain ⟨W, hW, P, hP, L⟩ := exists_least subset_rfl ctx no
  have w17 := seventeen h h16 hx L.active L.context L.none h4 ⟨u, m, vu, vm, um⟩
  have w18 := Set.ncard_le_ncard hW (Set.toFinite _)
  have p4 := Set.ncard_le_ncard hP (Set.toFinite _)
  have l3 := three_labels h23 hU hx L.active (by omega) L.context L.none
  have cov : ∀ a ∈ active x v, ∃ t, Exchange.IsBase x t ∧ a ∈ t := by
    intro a ha
    -- a ray in no base can be deleted
    by_contra hno
    push Not at hno
    have hau : u ≠ a := by rintro rfl; exact ha.2 vu
    have := h23 _ (fun z : ({a}ᶜ : Set V) => x z) ⟨u, hau⟩ (isRays_sub hx) fun c hc => by
      have hc := isColouring_image hc
      have := hu (Subtype.val '' c) ⟨fun p hp q hq => col_indep hx hc hp hq, fun t ht => hit_fin hc (hF t ht) fun z hz e => hno t (hF t ht) (e ▸ hz)⟩
      obtain ⟨z, hz, e⟩ := this
      have : z = ⟨u, hau⟩ := Subtype.ext e
      rwa [← this]
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
    have e := Set.ncard_add_ncard_compl ({a} : Set V)
    rw [Set.ncard_singleton, Nat.card_eq_fintype_card] at e
    omega
  obtain ⟨c, hc, -, k⟩ := hS V x v W P hx hn h4 ⟨u, m, vu, vm, um⟩ cov L (by omega) (by omega) l3 u vu
  exact k (hu c (colours_of_col hx hF hc))

end ForcedOne24
