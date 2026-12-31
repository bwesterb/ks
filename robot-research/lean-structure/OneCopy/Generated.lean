import OneCopy.Spare

/-! # All further rays are generated (049zzf, section 2) -/

open TriangleRules BowTies BalancedCuts
open scoped Classical InnerProductSpace

namespace OneCopy

variable {F M Q L : Finset Ray} {k : ℕ}

/-- The next generated ray. -/
theorem Generated.step (h : Generated Q M) {T : Set Ray} (hT : (Q : Set Ray) ⊆ T) {m : Ray} (hm : m ∈ M) (hn : m ∉ T) : ∃ r ∈ M, r ∉ T ∧ ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Orth rep r a ∧ Orth rep r b := by
  by_contra n
  push Not at n
  exact hn (h T hT (fun r hr a ha b hb ab o1 o2 => by by_contra k; exact n r hr k a ha b hb ab o1 o2) hm)

/-- The first generated ray has two neighbours in `Q`; if it is in a pair at `p`, it is anchored. -/
theorem Generated.first (h : Generated Q M) (hd : Disjoint Q M) (hne : M.Nonempty) : ∃ r ∈ M, ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ Orth rep r a ∧ Orth rep r b := by
  obtain ⟨m, hm⟩ := hne
  obtain ⟨r, hr, -, a, ha, b, hb, h⟩ := h.step subset_rfl hm (Finset.disjoint_right.1 hd hm)
  exact ⟨r, hr, a, ha, b, hb, h⟩

theorem anchored_of_two {p r a b : Ray} (ha : a ∈ Q) (hb : b ∈ Q) (ab : a ≠ b) (o1 : Orth rep r a) (o2 : Orth rep r b) : Anchored Q p r := by
  by_cases k : a = p
  · exact ⟨b, hb, fun e => ab (k.trans e.symm), o2⟩
  · exact ⟨a, ha, k, o1⟩

theorem Omits.mono {D : Finset Ray} {s t : ℕ} (h : Omits Q D s) (st : t ≤ s) : Omits Q D t := fun O hO c => h O hO (c.trans st)

/-- **Rays in no base** can be left at zero. -/
theorem omit_free {D D' : Finset Ray} {s : ℕ} (h : Omits Q D s) (hD : D ⊆ D') (hn : ∀ v ∈ D', v ∉ D → v ∉ Q → ¬Covered rep (Q ∪ D') v) : Omits Q D' s := by
  intro O hO c
  obtain ⟨c, hc, hz⟩ := h (O ∩ (Q ∪ D)) Finset.inter_subset_right ((Finset.card_le_card Finset.inter_subset_left).trans c)
  refine ⟨c, extend (Finset.union_subset_union_right hD) (fun v hv nv => ?_) rep_rays hc, fun v hv vc => hz v (Finset.mem_inter.2 ⟨hv, hc.subset vc⟩) vc⟩
  rw [Finset.mem_union, not_or] at nv
  exact hn v ((Finset.mem_union.1 hv).resolve_left nv.1) nv.2 nv.1

/-- **A pair whose ray `x` has no other neighbour in `Q`**: every colouring of `Q` extends with `y` at zero. -/
theorem loose_pair (hQ : Closed Q) {p x y : Ray} (hp : p ∈ Q) (h : PairAt Q p x y) (hx : ¬Anchored Q p x) {c : Set Ray} (hc : IsColouring rep Q c) :
    ∃ c', IsColouring rep (Q ∪ {x, y} : Finset Ray) c' ∧ (∀ v ∈ Q, v ∈ c' ↔ v ∈ c) ∧ y ∉ c' := by
  have h1 : IsColouring rep (insert y Q : Finset Ray) c := by
    refine extend (Finset.subset_insert _ _) (fun v hv nv => ?_) rep_rays hc
    obtain rfl : v = y := (Finset.mem_insert.1 hv).resolve_right nv
    rintro ⟨a, ha, b, hb, B⟩
    exact no_two hQ nv B ⟨(Finset.mem_insert.1 ha).resolve_left (perp_ne B.1).symm, (Finset.mem_insert.1 hb).resolve_left (perp_ne B.2.1).symm⟩
  have B : Base rep x p y := ⟨orth_symm h.base.1, h.base.2.2, h.base.2.1⟩
  have hn : ∀ w ∈ insert y Q, Orth rep x w → w = p ∨ w = y := fun w hw o => by
    rcases Finset.mem_insert.1 hw with e | hw
    · exact Or.inr e
    · by_contra n; push Not at n; exact hx ⟨w, hw, n.1, o⟩
  obtain ⟨c', h2, h3, -⟩ := restore rep_rays (S := insert y Q) (by simp [h.left, perp_ne h.base.2.2]) B (Finset.mem_insert_of_mem hp) (Finset.mem_insert_self _ _) hn h1
  have e : insert x (insert y Q) = Q ∪ {x, y} := by ext r; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
  rw [e] at h2
  exact ⟨c', h2, fun v hv => h3 v (Finset.mem_insert_of_mem hv), fun k => h.right (hc.subset ((h3 y (Finset.mem_insert_self _ _)).1 k))⟩

/-- A pair at a ray of `Q`: any ray can be zero. -/
theorem pair_one (hQ : Closed Q) (T : OmitTests Q F) {p x y : Ray} (hp : p ∈ Q) (h : PairAt Q p x y) : Omits Q {x, y} 1 := by
  by_cases a1 : Anchored Q p x
  · exact T.pair p hp x y h a1
  by_cases a2 : Anchored Q p y
  · rw [Finset.pair_comm]; exact T.pair p hp y x h.swap a2
  intro O hO hc
  obtain ⟨c, h1, h2⟩ := T.none (O ∩ Q) (Finset.inter_subset_right.trans (by simp)) ((Finset.card_le_card Finset.inter_subset_left).trans (hc.trans (by norm_num)))
  rw [Finset.union_empty] at h1
  by_cases k : x ∈ O
  · obtain ⟨c', h3, h4, h5⟩ := loose_pair hQ hp h.swap a2 h1
    rw [Finset.pair_comm] at h3
    refine ⟨c', h3, fun v hv => ?_⟩
    rw [Finset.card_le_one.1 hc v hv x k]; exact h5
  · obtain ⟨c', h3, h4, h5⟩ := loose_pair hQ hp h a1 h1
    refine ⟨c', h3, fun v hv => ?_⟩
    rcases Finset.mem_union.1 (hO hv) with m | m
    · rw [h4 v m]; exact h2 v (Finset.mem_inter.2 ⟨hv, m⟩)
    · rcases Finset.mem_insert.1 m with rfl | m
      · exact absurd hv k
      · rw [Finset.mem_singleton.1 m]; exact h5

/-- **One generated unit**: any two rays can be zero. -/
theorem omit_one (hQ : Closed Q) (T : OmitTests Q F) (hd : Disjoint Q L) (hU : Units F L 1) (hG : Generated Q L) : Omits Q L 2 := by
  rcases hU.two (by norm_num) hd with c | ⟨p, hp, x, y, hx, -, -, e | ⟨k, -⟩⟩ | ⟨k, -⟩
  · refine omit_free T.none (Finset.empty_subset _) fun v hv _ nq hcov => ?_
    obtain ⟨a, ha, b, hb, B, na⟩ := partner hQ nq hcov
    have am := (Finset.mem_union.1 ha).resolve_left na
    exact perp_ne B.1 (Finset.card_le_one.1 c v hv a am)
  · obtain ⟨r, hr, a, ha, b, hb, ab, o1, o2⟩ := hG.first hd ⟨x, by rw [e]; simp⟩
    have an : Anchored Q p r := anchored_of_two ha hb ab o1 o2
    rw [e] at hr
    rcases Finset.mem_insert.1 hr with rfl | hr
    · rw [e]; exact T.loose p hp r y hx an
    · obtain rfl := Finset.mem_singleton.1 hr
      rw [e, Finset.pair_comm]; exact T.loose p hp r x hx.swap an
  all_goals omega

/-- **Two generated units**: any ray can be zero. -/
theorem omit_two (hQ : Closed Q) (hF : F ⊆ Q) (T : OmitTests Q F) (hd : Disjoint Q L) (hU : Units F L 2) (hG : Generated Q L) : Omits Q L 1 := by
  have out : ∀ m ∈ L, m ∉ Q := fun m hm => Finset.disjoint_right.1 hd hm
  rcases hU.two le_rfl hd with c | ⟨p, hp, x, y, hx, xm, ym, e | ⟨-, z, zx, zy, e⟩⟩ | ⟨-, p, hp, q, hq, pq, x, y, u, v, hx, hu, xu, xv, yu, yv, e⟩
  · by_cases k : ∃ v ∈ L, Covered rep (Q ∪ L) v
    · obtain ⟨m, hm, hcov⟩ := k
      obtain ⟨a, ha, b, hb, B, na⟩ := partner hQ (out m hm) hcov
      have am := (Finset.mem_union.1 ha).resolve_left na
      have s : {m, a} ⊆ L := Finset.insert_subset hm (by simpa using am)
      have c2 := Finset.card_pair (perp_ne B.1)
      have e : L = {m, a} := (Finset.eq_of_subset_of_card_le s (by omega)).symm
      have bQ : b ∈ Q := (Finset.mem_union.1 hb).resolve_right fun h => by
        rw [e] at h
        rcases Finset.mem_insert.1 h with rfl | h
        exacts [perp_ne B.2.1 rfl, perp_ne B.2.2 (Finset.mem_singleton.1 h).symm]
      rw [e]
      exact pair_one hQ T bQ ⟨⟨orth_symm B.2.1, orth_symm B.2.2, B.1⟩, out m hm, out a am⟩
    · push Not at k
      exact omit_free (T.none.mono (by norm_num)) (Finset.empty_subset _) fun v hv _ _ => k v hv
  · rw [e]; exact pair_one hQ T (hF hp) hx
  · -- a pair and a single ray
    have zm : z ∈ L := by rw [e]; simp
    by_cases k : Covered rep (Q ∪ L) z
    · obtain ⟨a, ha, b, hb, B, na⟩ := partner hQ (out z zm) k
      have am := (Finset.mem_union.1 ha).resolve_left na
      have mem : ∀ w ∈ L, w = x ∨ w = y ∨ w = z := fun w hw => by simpa [e] using hw
      have zp : z ≠ p := fun h => out z zm (h ▸ hF hp)
      have xy := hx.base.2.2
      have bQ : b ∈ Q := (Finset.mem_union.1 hb).resolve_right fun h => by
        rcases mem a am with rfl | rfl | rfl <;> rcases mem b h with rfl | rfl | rfl
        · exact perp_ne B.2.2 rfl
        · exact zp (normal_eq (perp_ne xy) B.1 B.2.1 hx.base.1 hx.base.2.1)
        · exact perp_ne B.2.1 rfl
        · exact zp (normal_eq (perp_ne xy) B.2.1 B.1 hx.base.1 hx.base.2.1)
        · exact perp_ne B.2.2 rfl
        · exact perp_ne B.2.1 rfl
        all_goals exact perp_ne B.1 rfl
      rcases mem a am with rfl | rfl | rfl
      · rw [e]
        exact T.three p hp a y z hx b bQ (fun h => zy (normal_eq (perp_ne B.2.2) B.1 B.2.1 (orth_symm xy) (h ▸ orth_symm hx.base.2.1))) ⟨orth_symm B.2.2, orth_symm B.2.1, orth_symm B.1⟩ (out z zm)
      · rw [e, Finset.insert_comm]
        exact T.three p hp a x z hx.swap b bQ (fun h => zx (normal_eq (perp_ne B.2.2) B.1 B.2.1 xy (h ▸ orth_symm hx.base.1))) ⟨orth_symm B.2.2, orth_symm B.2.1, orth_symm B.1⟩ (out z zm)
      · exact absurd rfl (perp_ne B.1)
    · refine omit_free (pair_one hQ T (hF hp) hx) (by rw [e]; intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢; tauto) fun v hv nv _ => ?_
      have : v = z := by
        rw [e] at hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv nv
        tauto
      rwa [this]
  · -- two pairs
    have key : ∀ {p q x y u v}, p ∈ F → q ∈ F → p ≠ q → PairAt Q p x y → PairAt Q q u v → x ≠ u → x ≠ v → y ≠ u → y ≠ v → L = {x, y, u, v} → Anchored Q p x ∨ Anchored Q p y → Omits Q L 1 := by
      intro p q x y u v hp hq pq hx hu xu xv yu yv e a1
      have mem : ∀ w ∈ L, w = x ∨ w = y ∨ w = u ∨ w = v := fun w hw => by simpa [e] using hw
      have e2 : L = {x, y, v, u} := by rw [e]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have e3 : L = {y, x, u, v} := by rw [e]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have e4 : L = {y, x, v, u} := by rw [e]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      by_cases b1 : Anchored Q q u
      · rcases a1 with a1 | a1
        · rw [e]; exact T.two p hp q hq pq x y u v hx hu a1 b1 xu xv yu yv
        · rw [e3]; exact T.two p hp q hq pq y x u v hx.swap hu a1 b1 yu yv xu xv
      by_cases b2 : Anchored Q q v
      · rcases a1 with a1 | a1
        · rw [e2]; exact T.two p hp q hq pq x y v u hx hu.swap a1 b2 xv xu yv yu
        · rw [e4]; exact T.two p hp q hq pq y x v u hx.swap hu.swap a1 b2 yv yu xv xu
      -- the second pair is generated from the first
      have um : u ∈ L := by rw [e]; simp
      obtain ⟨r, hr, nr, a, ha, b, hb, ab, o1, o2⟩ := hG.step (T := (Q : Set Ray) ∪ {x, y}) Set.subset_union_left um (by simp [out u um, xu.symm, yu.symm])
      have side : ∀ {r}, ¬Anchored Q q r → ∀ {a b}, a ∈ (Q : Set Ray) ∪ {x, y} → b ∈ (Q : Set Ray) ∪ {x, y} → a ≠ b → Orth rep r a → Orth rep r b → Orth rep x r ∨ Orth rep y r := by
        intro r hr a b ha hb ab o1 o2
        have f : ∀ {a}, a ∈ (Q : Set Ray) ∪ {x, y} → Orth rep r a → a ≠ q → Orth rep x r ∨ Orth rep y r := by
          intro a ha o n
          rcases ha with ha | ha | ha
          · exact absurd ⟨a, ha, n, o⟩ hr
          · exact Or.inl (orth_symm (ha ▸ o))
          · exact Or.inr (orth_symm (ha ▸ o))
        by_cases k : a = q
        · exact f hb o2 fun h => ab (k.trans h.symm)
        · exact f ha o1 k
      have a1' := a1.symm
      rcases mem r hr with rfl | rfl | rfl | rfl
      · exact absurd (by simp) nr
      · exact absurd (by simp) nr
      · rcases side b1 ha hb ab o1 o2 with o | o
        · rw [e]; exact T.touch p hp q hq pq x y r v hx hu a1 o xu xv yu yv
        · rw [e3]; exact T.touch p hp q hq pq y x r v hx.swap hu a1' o yu yv xu xv
      · rcases side b2 ha hb ab o1 o2 with o | o
        · rw [e2]; exact T.touch p hp q hq pq x y r u hx hu.swap a1 o xv xu yv yu
        · rw [e4]; exact T.touch p hp q hq pq y x r u hx.swap hu.swap a1' o yv yu xv xu
    obtain ⟨r, hr, a, ha, b, hb, ab, o1, o2⟩ := hG.first hd ⟨x, by rw [e]; simp⟩
    have an : ∀ p, Anchored Q p r := fun p => anchored_of_two ha hb ab o1 o2
    have e' : L = {u, v, x, y} := by rw [e]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hr' := hr
    rw [e] at hr'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl | rfl | rfl
    · exact key hp hq pq hx hu xu xv yu yv e (Or.inl (an p))
    · exact key hp hq pq hx hu xu xv yu yv e (Or.inr (an p))
    · exact key hq hp pq.symm hu hx xu.symm yu.symm xv.symm yv.symm e' (Or.inl (an q))
    · exact key hq hp pq.symm hu hx xu.symm yu.symm xv.symm yv.symm e' (Or.inr (an q))

/-! ### 049zf for the rays that are not generated -/

/-- **049zf in the language of finite sets**: `R` closed in `R ∪ H`; the omission of `s` rays suffices. -/
theorem outsiders {R H : Finset Ray} {s : ℕ} (hd : Disjoint R H) (hR : ∀ v ∈ H, ∀ a ∈ R, ∀ b ∈ R, a ≠ b → Orth rep v a → Orth rep v b → False) (hs : H.card ≤ 8 ∧ s = 2 ∨ H.card ≤ 5 ∧ s = 1)
    (ho : ∀ O ⊆ R, O.card ≤ s → ∃ c, IsColouring rep R c ∧ ∀ v ∈ O, v ∉ c) : Colourable (R ∪ H) := by
  let x := only rep (R ∪ H)
  let R' : Set ↥(R ∪ H) := {v | v.1 ∈ R}
  have cl : EightOutsiders.ClosedPerp x R' := fun a ha b hb ab v o1 o2 => by
    by_contra n
    exact hR v.1 ((Finset.mem_union.1 v.2).resolve_left n) a.1 ha b.1 hb (fun e => ab (Subtype.ext e)) o1 o2
  have en : R'ᶜ.encard = H.card := by
    rw [← Subtype.val_injective.encard_image, ← Set.encard_coe_eq_coe_finsetCard]
    congr 1
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (Finset.mem_union.1 w.2).resolve_left hw
    · intro hv; exact ⟨⟨v, Finset.mem_union_right _ hv⟩, Finset.disjoint_right.1 hd hv, rfl⟩
  have f := (EightOutsiders.forRays _ x R' (isRays_only rep_rays _) cl).1
  have suff : EightOutsiders.Suffice (orthGraph x) R' s := by
    rcases hs with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact f.1 (by rw [en]; exact_mod_cast h)
    · exact f.2.1 (by rw [en]; exact_mod_cast h)
  obtain ⟨S, hS, hc, hE⟩ := suff
  have fin : S.Finite := Set.finite_of_encard_le_coe hc
  obtain ⟨c, h1, h2⟩ := ho (fin.toFinset.image Subtype.val) (by
      intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
      exact hS (fin.mem_toFinset.1 hw)) (by
      refine Finset.card_image_le.trans ?_
      rw [fin.encard_eq_coe_toFinset_card] at hc
      exact_mod_cast hc)
  have adj : ∀ {v w : ↥(R ∪ H)}, (orthGraph x).Adj v w → Orth rep v.1 w.1 := fun h => h.2
  obtain ⟨d, hd, -⟩ := hE {v | v.1 ∈ c} ⟨fun v hv => h1.subset hv, fun v _ w _ o h => apart rep_rays h1 h.1 h.2 (adj o), fun u hu v hv w hw o1 o2 o3 => by
      have un : ∀ a b, (a = u ∨ a = v ∨ a = w) → (b = u ∨ b = v ∨ b = w) → a.1 ∈ c → b.1 ∈ c → a = b := by
        intro a b ha hb ca cb
        have n := apart rep_rays h1 ca cb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | rfl | exact absurd (adj o1) n | exact absurd (adj o2) n | exact absurd (adj o3) n | exact absurd (orth_symm (adj o1)) n | exact absurd (orth_symm (adj o2)) n | exact absurd (orth_symm (adj o3)) n
      rcases meet h1 hu hv hw ⟨adj o1, adj o2, adj o3⟩ with k | k | k
      · exact ⟨u, ⟨by simp, k⟩, fun z hz => un z u hz.1 (by simp) hz.2 k⟩
      · exact ⟨v, ⟨by simp, k⟩, fun z hz => un z v hz.1 (by simp) hz.2 k⟩
      · exact ⟨w, ⟨by simp, k⟩, fun z hz => un z w hz.1 (by simp) hz.2 k⟩⟩ (Set.disjoint_left.2 fun v hv hs => h2 v.1 (Finset.mem_image.2 ⟨v, fin.mem_toFinset.2 hs, rfl⟩) hv)
  have rx := isRays_only rep_rays (R ∪ H)
  suffices col : IsColouring x ((Finset.univ : Finset ↥(R ∪ H)) : Set ↥(R ∪ H)) d by
    rw [Finset.coe_univ] at col
    exact ⟨_, col_image col⟩
  refine mkCol (fun v _ => Finset.mem_univ v) (fun a ha b hb o => hd.edge a trivial b trivial ⟨rx.ne_of_orth o, o⟩ ⟨ha, hb⟩) fun a _ b _ e _ B => ?_
  obtain ⟨z, ⟨rfl | rfl | rfl, hz⟩, -⟩ := hd.triangle a trivial b trivial e trivial ⟨rx.ne_of_orth B.1, B.1⟩ ⟨rx.ne_of_orth B.2.1, B.2.1⟩ ⟨rx.ne_of_orth B.2.2, B.2.2⟩
  exacts [Or.inl hz, Or.inr (Or.inl hz), Or.inr (Or.inr hz)]

/-- **All of `M` is generated.** -/
theorem all_generated (hQ : Closed Q) (hF : F ⊆ Q) (T : OmitTests Q F) (hd : Disjoint Q M) (hU : Units F M k) (hk : k ≤ 4) (hc : ¬Colourable (Q ∪ M)) (hdeg : ∀ v ∈ M, ¬LowDegree rep (Q ∪ M) v) : Generated Q M := by
  let Gen : Ray → Prop := fun m => ∀ T : Set Ray, (Q : Set Ray) ⊆ T → (∀ m ∈ M, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Orth rep m a → Orth rep m b → m ∈ T) → m ∈ T
  let L := M.filter Gen
  have hL : L ⊆ M := Finset.filter_subset _ _
  have inT : ∀ {v}, v ∈ Q ∪ L → Gen v := fun hv => by
    rcases Finset.mem_union.1 hv with h | h
    · exact fun T hT _ => hT h
    · exact (Finset.mem_filter.1 h).2
  have clo : ∀ v ∈ M, ∀ a ∈ Q ∪ L, ∀ b ∈ Q ∪ L, a ≠ b → Orth rep v a → Orth rep v b → v ∈ L := fun v hv a ha b hb ab o1 o2 =>
    Finset.mem_filter.2 ⟨hv, fun T h1 h2 => h2 v hv a (inT ha T h1 h2) b (inT hb T h1 h2) ab o1 o2⟩
  have gL : Generated Q L := by
    intro T h1 h2 m hm
    have := (Finset.mem_filter.1 hm).2 (T ∩ ((Q ∪ L : Finset Ray) : Set Ray)) (fun v hv => ⟨h1 hv, Finset.mem_union_left _ hv⟩) fun v hv a ha b hb ab o1 o2 => by
      have vL := clo v hv a ha.2 b hb.2 ab o1 o2
      exact ⟨h2 v vL a ha.1 b hb.1 ab o1 o2, Finset.mem_union_right _ vL⟩
    exact this.1
  by_cases e : L = M
  · exact e ▸ gL
  exfalso
  have hdH : Disjoint (Q ∪ L) (M \ L) := Finset.disjoint_left.2 fun v hv hw => by
    obtain ⟨w1, w2⟩ := Finset.mem_sdiff.1 hw
    exact (Finset.mem_union.1 hv).elim (fun h => Finset.disjoint_left.1 hd h w1) w2
  have un : Q ∪ L ∪ (M \ L) = Q ∪ M := by rw [Finset.union_assoc, Finset.union_sdiff_of_subset hL]
  have hR : ∀ v ∈ M \ L, ∀ a ∈ Q ∪ L, ∀ b ∈ Q ∪ L, a ≠ b → Orth rep v a → Orth rep v b → False := fun v hv a ha b hb ab o1 o2 =>
    (Finset.mem_sdiff.1 hv).2 (clo v (Finset.mem_sdiff.1 hv).1 a ha b hb ab o1 o2)
  obtain ⟨k1, k2, ks, u1, u2⟩ := hU.split hL fun p hp x _ y ym B xL => clo y ym p (Finset.mem_union_left _ (hF hp)) x (Finset.mem_union_right _ xL) (perp_ne B.1) (orth_symm B.2.1) (orth_symm B.2.2)
  have hcard := u2.card_le
  have three : 3 ≤ (M \ L).card := by
    by_contra lt
    obtain ⟨v, hv⟩ : (M \ L).Nonempty := Finset.sdiff_nonempty.2 fun h => e (Finset.Subset.antisymm hL h)
    have hv1 := Finset.card_erase_of_mem hv
    refine hdeg v (Finset.mem_sdiff.1 hv).1 ?_
    -- at most one neighbour in `Q ∪ L` and one outside
    have a1 : ∃ a, ∀ w ∈ Q ∪ L, Orth rep v w → w = a := by
      by_cases k : ∃ a ∈ Q ∪ L, Orth rep v a
      · obtain ⟨a, ha, o⟩ := k
        exact ⟨a, fun w hw o' => by by_contra n; exact hR v hv w hw a ha n o' o⟩
      · push Not at k; exact ⟨v, fun w hw o => absurd o (k w hw)⟩
    have b1 : ∃ b, ∀ w ∈ M \ L, Orth rep v w → w = b := by
      by_cases k : ∃ b ∈ M \ L, Orth rep v b
      · obtain ⟨b, hb, o⟩ := k
        refine ⟨b, fun w hw o' => Finset.card_le_one.1 (show ((M \ L).erase v).card ≤ 1 by omega) w (Finset.mem_erase.2 ⟨(perp_ne o').symm, hw⟩) b (Finset.mem_erase.2 ⟨(perp_ne o).symm, hb⟩)⟩
      · push Not at k; exact ⟨v, fun w hw o => absurd o (k w hw)⟩
    obtain ⟨a, ha⟩ := a1
    obtain ⟨b, hb⟩ := b1
    refine ⟨a, b, fun w hw o => ?_⟩
    rw [← un] at hw
    exact (Finset.mem_union.1 hw).imp (fun h => ha w h o) fun h => hb w h o
  have hdL : Disjoint Q L := hd.mono_right hL
  rw [← un] at hc
  by_cases six : 6 ≤ (M \ L).card
  · exact hc (outsiders hdH hR (Or.inl ⟨by omega, rfl⟩) (omit_one hQ T hdL (u1.mono (by omega)) gL))
  · exact hc (outsiders hdH hR (Or.inr ⟨by omega, rfl⟩) (omit_two hQ hF T hdL (u1.mono (by omega)) gL))

/-! ### Components (049zzf, section 4) -/

/-- The component search as it is used: all components, not only the visited states. -/
structure ComponentSearch (Q F : Finset Ray) (k : ℕ) : Prop where
  one : ∀ M, ¬Component Q F M 1
  extends_ : ∀ M, Component Q F M k → Colourable (Q ∪ M)
  both : ∀ M M', Component Q F M 2 → Component Q F M' 2 → ∃ c c', IsColouring rep (Q ∪ M : Finset Ray) c ∧ IsColouring rep (Q ∪ M' : Finset Ray) c' ∧ ∀ v ∈ Q, v ∈ c ↔ v ∈ c'

/-- A part without right angles to the rest. -/
def Apart (M K : Finset Ray) : Prop := ∀ a ∈ K, ∀ b ∈ M, Orth rep a b → b ∈ K

/-- A smallest part without right angles to the rest is connected. -/
theorem exists_part {T : Finset Ray} (hT : T ⊆ M) (hne : T.Nonempty) (hA : Apart M T) : ∃ K ⊆ T, K.Nonempty ∧ Apart M K ∧ Connected K := by
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    by_cases k : Connected T
    · exact ⟨T, subset_rfl, hne, hA, k⟩
    · simp only [Connected] at k
      push Not at k
      obtain ⟨S, hS, h1, h2, h3⟩ := k
      have lt : S.card < n := hn ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hS, h2⟩)
      obtain ⟨K, hK, h⟩ := ih _ lt (hS.trans hT) h1 (fun a ha b hb o => by by_contra n; exact h3 a ha b (hA a (hS ha) b hb o) n o) rfl
      exact ⟨K, hK.trans hS, h⟩

theorem component (hd : Disjoint Q M) (hcov : ∀ v ∈ M, Covered rep (Q ∪ M) v) (hdeg : ∀ v ∈ M, ¬LowDegree rep (Q ∪ M) v) (hG : Generated Q M) {K : Finset Ray} (hK : K ⊆ M) (hne : K.Nonempty) (hA : Apart M K)
    (hC : Connected K) (hU : Units F K k) : Component Q F K k := by
  have mem : ∀ v ∈ K, ∀ w ∈ Q ∪ M, Orth rep v w → w ∈ Q ∪ K := fun v hv w hw o => (Finset.mem_union.1 hw).elim (Finset.mem_union_left _) fun h => Finset.mem_union_right _ (hA v hv w h o)
  refine ⟨hd.mono_right hK, hne, hC, fun T h1 h2 v hv => ?_, hU, fun v hv => ?_, fun v hv h => ?_⟩
  · have := hG (T ∪ {v | v ∈ M ∧ v ∉ K}) (h1.trans Set.subset_union_left) (fun m hm a ha b hb ab o1 o2 => ?_) (hK hv)
    · exact this.resolve_right fun h => h.2 hv
    · by_cases mK : m ∈ K
      · have f : ∀ {a}, a ∈ T ∪ {v | v ∈ M ∧ v ∉ K} → Orth rep m a → a ∈ T := fun ha o => ha.resolve_right fun h => h.2 (hA m mK _ h.1 o)
        exact Or.inl (h2 m mK a (f ha o1) b (f hb o2) ab o1 o2)
      · exact Or.inr ⟨hm, mK⟩
  · obtain ⟨a, ha, b, hb, B⟩ := hcov v (hK hv)
    exact ⟨a, mem v hv a ha B.1, b, mem v hv b hb B.2.1, B⟩
  · obtain ⟨a, b, h⟩ := h
    exact hdeg v (hK hv) ⟨a, b, fun w hw o => h w (mem v hv w hw o) o⟩

/-- **The checked closed set**: at most `k ≤ 4` units extend. -/
theorem dense (hQ : Closed Q) (hF : F ⊆ Q) (T : OmitTests Q F) (hk : k ≤ 4) (C : ComponentSearch Q F k) (hd : Disjoint Q M) (hU : Units F M k) : Colourable (Q ∪ M) := by
  by_contra n
  obtain ⟨N, hN, hU, n, hcov, hdeg⟩ := minimise hU hd n
  have hd := hd.mono_right hN
  have hne : N.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    obtain ⟨c, h, -⟩ := T.none ∅ (Finset.empty_subset _) (by simp)
    exact n ⟨c, h⟩
  have hG := all_generated hQ hF T hd hU hk n hdeg
  have sp : ∀ {M K : Finset Ray} {j}, K ⊆ M → Apart M K → Units F M j → ∃ k1 k2, k1 + k2 ≤ j ∧ Units F K k1 ∧ Units F (M \ K) k2 := fun hK hA h => h.split hK fun p _ x _ y ym B xK => hA x xK y ym B.2.2
  have self : Apart N N := fun _ _ _ hb _ => hb
  obtain ⟨K, hK, k0, kA, kC⟩ := exists_part subset_rfl hne self
  by_cases e : K = N
  · subst e
    exact n (C.extends_ _ (component hd hcov hdeg hG subset_rfl k0 kA kC hU))
  have ne' : (N \ K).Nonempty := Finset.sdiff_nonempty.2 fun h => e (Finset.Subset.antisymm hK h)
  have aA : Apart N (N \ K) := fun a ha b hb o => Finset.mem_sdiff.2 ⟨hb, fun h => (Finset.mem_sdiff.1 ha).2 (kA b h a (Finset.mem_sdiff.1 ha).1 (orth_symm o))⟩
  obtain ⟨K', hK', k0', kA', kC'⟩ := exists_part Finset.sdiff_subset ne' aA
  have kN' := hK'.trans Finset.sdiff_subset
  obtain ⟨j1, j2, js, u1, u2⟩ := sp hK kA hU
  obtain ⟨j3, j4, js', u3, u4⟩ := sp hK' (fun a ha b hb o => kA' a ha b (Finset.mem_sdiff.1 hb).1 o) u2
  have two : ∀ {K : Finset Ray} {j}, K ⊆ N → K.Nonempty → Apart N K → Connected K → Units F K j → 2 ≤ j := fun h1 h2 h3 h4 h5 => by
    by_contra lt
    exact C.one _ (component hd hcov hdeg hG h1 h2 h3 h4 (h5.mono (by omega)))
  have t1 := two hK k0 kA kC u1
  have t2 := two kN' k0' kA' kC' u3
  have r0 := u4.card_le
  have rest : (N \ K) \ K' = ∅ := Finset.card_eq_zero.1 (by omega)
  have cover : ∀ v ∈ N, v ∈ K ∨ v ∈ K' := fun v hv => by
    by_contra h
    push Not at h
    have : v ∈ (N \ K) \ K' := Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨hv, h.1⟩, h.2⟩
    rw [rest] at this
    exact absurd this (Finset.notMem_empty _)
  have far : ∀ a ∈ K, ∀ b ∈ K', ¬Orth rep a b := fun a ha b hb o => (Finset.mem_sdiff.1 (hK' hb)).2 (kA a ha b (kN' hb) o)
  obtain ⟨c, c', h1, h2, h3⟩ := C.both K K' (component hd hcov hdeg hG hK k0 kA kC (u1.mono (by omega))) (component hd hcov hdeg hG kN' k0' kA' kC' (u3.mono (by omega)))
  have side : ∀ v ∈ Q ∪ N, v ∈ Q ∨ v ∈ K ∨ v ∈ K' := fun v hv => (Finset.mem_union.1 hv).imp id (cover v)
  have i1 : ∀ {v}, v ∈ Q ∨ v ∈ K → v ∈ Q ∪ K := Finset.mem_union.2
  have i2 : ∀ {v}, v ∈ Q ∨ v ∈ K' → v ∈ Q ∪ K' := Finset.mem_union.2
  have q1 : ∀ {v}, v ∈ c → v ∈ Q → v ∈ c' := fun h h' => (h3 _ h').1 h
  have q2 : ∀ {v}, v ∈ c' → v ∈ Q → v ∈ c := fun h h' => (h3 _ h').2 h
  refine n ⟨c ∪ c', mkCol ?_ ?_ ?_⟩
  · rintro v (hv | hv)
    · exact (Finset.union_subset_union_right hK) (h1.subset hv)
    · exact (Finset.union_subset_union_right kN') (h2.subset hv)
  · have x : ∀ a ∈ c, ∀ b ∈ c', ¬Orth rep a b := fun a ha b hb o => by
      rcases Finset.mem_union.1 (h1.subset ha) with aQ | aK
      · exact apart rep_rays h2 (q1 ha aQ) hb o
      · rcases Finset.mem_union.1 (h2.subset hb) with bQ | bK
        · exact apart rep_rays h1 ha (q2 hb bQ) o
        · exact far a aK b bK o
    rintro a (ha | ha) b (hb | hb) o
    exacts [apart rep_rays h1 ha hb o, x a ha b hb o, x b hb a ha (orth_symm o), apart rep_rays h2 ha hb o]
  · intro a ha b hb d hd' B
    have r1 : a ∈ Q ∪ K → b ∈ Q ∪ K → d ∈ Q ∪ K → a ∈ c ∪ c' ∨ b ∈ c ∪ c' ∨ d ∈ c ∪ c' := fun x y z => (meet h1 x y z B).imp Or.inl (Or.imp Or.inl Or.inl)
    have r2 : a ∈ Q ∪ K' → b ∈ Q ∪ K' → d ∈ Q ∪ K' → a ∈ c ∪ c' ∨ b ∈ c ∪ c' ∨ d ∈ c ∪ c' := fun x y z => (meet h2 x y z B).imp Or.inr (Or.imp Or.inr Or.inr)
    have no : ∀ {a b}, Orth rep a b → a ∈ K → b ∈ K' → False := fun o x y => far _ x _ y o
    rcases side a ha with a0 | a0 | a0 <;> rcases side b hb with b0 | b0 | b0 <;> rcases side d hd' with d0 | d0 | d0 <;>
      first
      | exact (no B.1 a0 b0).elim | exact (no (orth_symm B.1) b0 a0).elim | exact (no B.2.1 a0 d0).elim | exact (no (orth_symm B.2.1) d0 a0).elim | exact (no B.2.2 b0 d0).elim | exact (no (orth_symm B.2.2) d0 b0).elim
      | exact r1 (i1 (by first | exact Or.inl a0 | exact Or.inr a0)) (i1 (by first | exact Or.inl b0 | exact Or.inr b0)) (i1 (by first | exact Or.inl d0 | exact Or.inr d0))
      | exact r2 (i2 (by first | exact Or.inl a0 | exact Or.inr a0)) (i2 (by first | exact Or.inl b0 | exact Or.inr b0)) (i2 (by first | exact Or.inl d0 | exact Or.inr d0))

end OneCopy
