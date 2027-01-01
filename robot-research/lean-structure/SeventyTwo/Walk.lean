import SeventyTwo.Core

/-!
# Strips of quadrilaterals (104c, section 1)

Start at a triangle with an ordinary side, cross that side, and go straight on through
quadrilaterals with ordinary corners only.  The strip never ends at a second triangle.
-/

open Finset
namespace SeventyTwo
namespace Arr
variable {L : Type*} [Fintype L] [DecidableEq L] {A : Arr L}

/-- Every line has two different (not antipodal) vertices on at least three lines. -/
def Heavy2 (A : Arr L) : Prop := ∀ a, ∃ v ∈ A.V, ∃ w ∈ A.V, v a = 0 ∧ w a = 0 ∧ ¬Od v ∧ ¬Od w ∧
  w ≠ v ∧ w ≠ -v

/-- A face with ordinary corners only. -/
def AllOd (A : Arr L) (T : Sg L) : Prop := ∀ v ∈ A.cn T, Od v
instance (T : Sg L) : Decidable (A.AllOd T) := by unfold AllOd; infer_instance
/-- The quadrilaterals with ordinary corners only (the set `Q` of the text). -/
def Quad (A : Arr L) (T : Sg L) : Prop := (A.sd T).card = 4 ∧ A.AllOd T
instance (T : Sg L) : Decidable (A.Quad T) := by unfold Quad; infer_instance
/-- Side `a` of `T` has two ordinary ends. -/
def OdSide (A : Arr L) (T : Sg L) (a : L) : Prop := ∀ v ∈ A.cn T, v a = 0 → Od v
instance (T : Sg L) (a : L) : Decidable (A.OdSide T a) := by unfold OdSide; infer_instance

theorem od_neg {v : Sg L} : Od (-v) ↔ Od v := by
  have : zer (-v) = zer v := by ext i; simp [mem_zer]
  simp [Od, this]

/-- The position of a strip that started at the apex `u` between the lines `b`, `c`, just after
it crossed the line `a` into the face `T`. -/
structure Strip (A : Arr L) (u : Sg L) (b c : L) (s : SignType) (T : Sg L) (a : L) : Prop where
  hu : u ∈ A.V
  hT : T ∈ A.F
  hbc : b ≠ c
  ub : u b = 0
  uc : u c = 0
  ua : u a ≠ 0
  side : a ∈ A.sd T
  back : T a = -u a
  sc : T c = s
  ends : ∃ v ∈ A.cn T, ∃ w ∈ A.cn T, Od v ∧ Od w ∧ v a = 0 ∧ v b = 0 ∧ w a = 0 ∧ w c = 0
  done : ∀ l, u l ≠ 0 → T l ≠ u l → ∃ w ∈ A.V, Od w ∧ w l = 0 ∧ w b = 0

theorem Strip.not_tri (H : A.Heavy2) {u : Sg L} {b c : L} {s : SignType} {T : Sg L} {a : L}
    (h : Strip A u b c s T a) : (A.sd T).card ≠ 3 := by
  intro h3
  obtain ⟨v, hv, w, hw, ov, ow, va, vb, wa, wc⟩ := h.ends
  have hb := od_lines h.hT hv ov vb
  have hc := od_lines h.hT hw ow wc
  obtain ⟨-, x, hx, xb, xc⟩ := tri_adj h.hT h3 hb hc h.hbc
  rcases A.V_unique u h.hu x (mem_cn.1 hx).1 b c h.hbc h.ub h.uc xb xc with rfl | rfl
  · have := (mem_cn.1 hx).2 a h.ua
    rw [h.back] at this; exact neg_ne h.ua this.symm
  · have hall : ∀ l, u l ≠ 0 → T l ≠ u l := by
      intro l hl
      have := (mem_cn.1 hx).2 l (by simpa using hl)
      rw [← this]; exact neg_ne hl
    have key : ∀ y ∈ A.V, y b = 0 → ¬Od y → y = u ∨ y = -u := by
      intro y hy yb oy
      by_contra hcon
      have h2 := A.V_two y hy
      obtain ⟨l, hl, hlb⟩ : ∃ l ∈ zer y, l ≠ b := by
        by_contra hh; push Not at hh
        have : zer y ⊆ {b} := fun l hl => by simpa using hh l hl
        have := card_le_card this; simp at this; omega
      rw [mem_zer] at hl
      have ul : u l ≠ 0 := fun h0 => hcon (A.V_unique u h.hu y hy l b hlb h0 h.ub hl yb)
      obtain ⟨z, hz, oz, zl, zb⟩ := h.done l ul (hall l ul)
      rcases A.V_unique z hz y hy l b hlb zl zb hl yb with e | e
      · exact oy (e ▸ oz)
      · exact oy (by rw [e, od_neg]; exact oz)
    obtain ⟨y, hy, z, hz, yb, zb, oy, oz, h1, h2⟩ := H b
    rcases key y hy yb oy with rfl | rfl <;> rcases key z hz zb oz with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h2 (by simp)
    · exact h1 rfl

/-- The lines already crossed. -/
def crossed (u T : Sg L) : Finset L := univ.filter fun l => u l ≠ 0 ∧ T l ≠ u l

theorem Strip.step {u : Sg L} {b c : L} {s : SignType} {T : Sg L} {a : L}
    (h : Strip A u b c s T a) (hQ : A.Quad T) {d : L} (hd : d ∈ A.sd T) (hda : d ≠ a)
    (had : ¬A.Adj T a d) :
    Strip A u b c s (flip d T) d ∧ (crossed u T).card < (crossed u (flip d T)).card := by
  obtain ⟨v, hv, w, hw, ov, ow, va, vb, wa, wc⟩ := h.ends
  have hT := h.hT
  have hb := od_lines hT hv ov vb
  have hc := od_lines hT hw ow wc
  have hab : a ≠ b := by rintro rfl; exact h.ua h.ub
  have hac : a ≠ c := by rintro rfl; exact h.ua h.uc
  obtain ⟨d', hd', -, -, hu', hx⟩ := quad_opp hT hQ.1 h.side
  obtain rfl := hu' d hd hda had
  obtain ⟨hdb, x, hxc, xd, xb⟩ := hx b hb ⟨hab, v, hv, va, vb⟩
  obtain ⟨hdc, y, hyc, yd, yc⟩ := hx c hc ⟨hac, w, hw, wa, wc⟩
  have ox := hQ.2 x hxc
  have oy := hQ.2 y hyc
  have xc : x c ≠ 0 := fun h0 => by
    rcases od_two ox hdb xd xb h0 with e | e
    · exact hdc e.symm
    · exact h.hbc e.symm
  have vc : v c ≠ 0 := fun h0 => by
    rcases od_two ov hab va vb h0 with e | e
    · exact hac e.symm
    · exact h.hbc e.symm
  have xa : x a ≠ 0 := fun h0 => by
    rcases od_two ox hdb xd xb h0 with e | e
    · exact hda e.symm
    · exact hab e
  have vd : v d ≠ 0 := fun h0 => by
    rcases od_two ov hab va vb h0 with e | e
    · exact hda e
    · exact hdb e
  have ud : u d ≠ 0 := fun h0 => by
    rcases A.V_unique u h.hu x (mem_cn.1 hxc).1 d b hdb h0 h.ub xd xb with e | e
    · exact xc (by rw [e]; exact h.uc)
    · exact xc (by rw [e]; simp [h.uc])
  have hv2 := (mem_cn.1 hv).2
  have hx2 := (mem_cn.1 hxc).2
  have hy2 := (mem_cn.1 hyc).2
  have hne := A.order u h.hu v (mem_cn.1 hv).1 x (mem_cn.1 hxc).1 b c a d h.ub vb xb h.uc
    (by rw [hv2 c vc, hx2 c xc]) vc va xd h.ua ud (by rw [hx2 a xa, h.back])
  have hTd : T d = u d := by
    rw [hv2 d vd] at hne
    exact (eq_or_neg (A.F_ne T hT d) ud).resolve_right hne
  refine ⟨⟨h.hu, mem_sd.1 hd, h.hbc, h.ub, h.uc, ud, mem_sd_flip hT d, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [flip_same, hTd]
  · rw [flip_ne hdc.symm]; exact h.sc
  · exact ⟨x, mem_cn.2 ⟨(mem_cn.1 hxc).1, hx2.flip xd⟩, y, mem_cn.2 ⟨(mem_cn.1 hyc).1, hy2.flip yd⟩,
      ox, oy, xd, xb, yd, yc⟩
  · intro l hl hne'
    by_cases hld : l = d
    · subst hld; exact ⟨x, (mem_cn.1 hxc).1, ox, xd, xb⟩
    · rw [flip_ne hld] at hne'; exact h.done l hl hne'
  · apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨d, ?_, ?_⟩
      · simp only [crossed, mem_filter, mem_univ, true_and, flip_same]
        exact ⟨ud, by rw [hTd]; exact neg_ne ud⟩
      · simp [crossed, hTd]
    · intro l
      simp only [crossed, mem_filter, mem_univ, true_and]
      rintro ⟨h1, h2⟩
      have : l ≠ d := by rintro rfl; exact h2 hTd
      rw [flip_ne this]; exact ⟨h1, h2⟩

/-- The start of a strip: cross an ordinary side of a triangle. -/
theorem start {D : Sg L} (hD : D ∈ A.F) (h3 : (A.sd D).card = 3) {a : L} (ha : a ∈ A.sd D)
    (ho : A.OdSide D a) : ∃ u b c s, Strip A u b c s (flip a D) a := by
  obtain ⟨v, hv, w, hw, b, hb, c, hc, hvw, hba, hca, hbc, va, vb, wa, wc, h1, h2, h3'⟩ :=
    side_data hD ha
  obtain ⟨-, u, hu, ub, uc⟩ := tri_adj hD h3 hb hc hbc
  have ua : u a ≠ 0 := fun h0 => by
    rcases h1 u hu h0 with e | e
    · subst e; rcases h2 c hc uc with e | e
      · exact hca e
      · exact hbc e.symm
    · subst e; rcases h3' b hb ub with e | e
      · exact hba e
      · exact hbc e
  have hu2 := (mem_cn.1 hu).2
  refine ⟨u, b, c, flip a D c, (mem_cn.1 hu).1, mem_sd.1 ha, hbc, ub, uc, ua, mem_sd_flip hD a,
    ?_, rfl, ?_, ?_⟩
  · rw [flip_same, hu2 a ua]
  · exact ⟨v, mem_cn.2 ⟨(mem_cn.1 hv).1, (mem_cn.1 hv).2.flip va⟩, w,
      mem_cn.2 ⟨(mem_cn.1 hw).1, (mem_cn.1 hw).2.flip wa⟩, ho v hv va, ho w hw wa, va, vb, wa, wc⟩
  · intro l hl hne
    by_cases hla : l = a
    · subst hla; exact ⟨v, (mem_cn.1 hv).1, ho v hv va, va, vb⟩
    · rw [flip_ne hla] at hne; exact absurd (hu2 l hl).symm hne

/-- An edge with two ordinary ends does not border two triangles (104, 104b §1). -/
theorem not_two_tri (H : A.Heavy2) {D : Sg L} (hD : D ∈ A.F) (h3 : (A.sd D).card = 3) {a : L}
    (ha : a ∈ A.sd D) (ho : A.OdSide D a) : (A.sd (flip a D)).card ≠ 3 := by
  obtain ⟨u, b, c, s, h⟩ := start hD h3 ha ho
  exact h.not_tri H

/-- One step of a strip: from `T`, entered through `a`, across the opposite side `d`. -/
def Step (A : Arr L) (p q : Sg L × L) : Prop :=
  A.Quad p.1 ∧ p.1 ∈ A.F ∧ p.2 ∈ A.sd p.1 ∧ q.2 ∈ A.sd p.1 ∧ q.2 ≠ p.2 ∧ ¬A.Adj p.1 p.2 q.2 ∧
    q.1 = flip q.2 p.1

theorem Step.back_unique {p p' q : Sg L × L} (h : Step A p q) (h' : Step A p' q) : p = p' := by
  obtain ⟨hQ, hF, hs, hq, hne, hadj, he⟩ := h
  obtain ⟨hQ', hF', hs', hq', hne', hadj', he'⟩ := h'
  have e : p.1 = p'.1 := by
    have := congrArg (flip q.2) (he.symm.trans he')
    rwa [flip_flip, flip_flip] at this
  obtain ⟨d, -, -, -, hu, -⟩ := quad_opp hF hQ.1 hq
  rw [← e] at hs' hadj'
  have h1 := hu _ hs hne.symm (fun h => hadj h.symm)
  have h2 := hu _ hs' hne'.symm (fun h => hadj' h.symm)
  exact Prod.ext e (h1.trans h2.symm)

/-- Every strip leaves the quadrilaterals, at a face that is no triangle. -/
theorem Strip.exit (H : A.Heavy2) {u : Sg L} {b c : L} {s : SignType} {T : Sg L} {a : L}
    (h : Strip A u b c s T a) : ∃ q, Relation.ReflTransGen (Step A) (T, a) q ∧ ¬A.Quad q.1 ∧
      Strip A u b c s q.1 q.2 := by
  induction hn : Fintype.card L - (crossed u T).card using Nat.strong_induction_on
    generalizing T a with
  | _ n ih =>
    by_cases hQ : A.Quad T
    · obtain ⟨d, hd, hda, had, -⟩ := quad_opp h.hT hQ.1 h.side
      obtain ⟨h', hlt⟩ := h.step hQ hd hda had
      have hle : (crossed u (flip d T)).card ≤ Fintype.card L := card_le_univ _
      obtain ⟨q, hq, h1, h2⟩ := ih _ (by omega) h' rfl
      exact ⟨q, Relation.ReflTransGen.head ⟨hQ, h.hT, h.side, hd, hda, had, rfl⟩ hq, h1, h2⟩
    · exact ⟨(T, a), .refl, hQ, h⟩

/-- Two strips from places without a predecessor that end at the same place are equal. -/
theorem same_start {α : Type*} {r : α → α → Prop} (hr : ∀ p p' q, r p q → r p' q → p = p')
    {s s' e : α} (hs : ∀ p, ¬r p s) (hs' : ∀ p, ¬r p s') (h : Relation.ReflTransGen r s e)
    (h' : Relation.ReflTransGen r s' e) : s = s' := by
  induction h with
  | refl =>
    rcases h'.cases_tail with e | ⟨p, -, hp⟩
    · exact e
    · exact absurd hp (hs p)
  | tail h1 h2 ih =>
    rcases h'.cases_tail with e | ⟨p, hp, hp'⟩
    · subst e; exact absurd h2 (hs' _)
    · rw [hr _ _ _ h2 hp'] at ih; exact ih hp

/-- **The strips of 104c §1**: there are at least as many pairs (face that is neither a triangle
nor in `Q`, ordinary side of it with no triangle behind) as pairs (face in `Q`, side of it with a
triangle behind). -/
theorem strips (H : A.Heavy2) :
    ((A.F ×ˢ univ).filter fun p : Sg L × L => A.Quad p.1 ∧ p.2 ∈ A.sd p.1 ∧
      (A.sd (flip p.2 p.1)).card = 3).card ≤
    ((A.F ×ˢ univ).filter fun p : Sg L × L => (A.sd p.1).card ≠ 3 ∧ ¬A.Quad p.1 ∧ p.2 ∈ A.sd p.1 ∧
      A.OdSide p.1 p.2 ∧ (A.sd (flip p.2 p.1)).card ≠ 3).card := by
  have ex : ∀ p : Sg L × L, p.1 ∈ A.F → A.Quad p.1 → p.2 ∈ A.sd p.1 →
      (A.sd (flip p.2 p.1)).card = 3 → ∃ q, Relation.ReflTransGen (Step A) p q ∧ ¬A.Quad q.1 ∧
        q.1 ∈ A.F ∧ (A.sd q.1).card ≠ 3 ∧ q.2 ∈ A.sd q.1 ∧ A.OdSide q.1 q.2 := by
    rintro ⟨T, a⟩ hT hQ ha h3
    have ho : A.OdSide (flip a T) a := fun v hv va => hQ.2 v (mem_cn.2 ⟨(mem_cn.1 hv).1, by
      have := (mem_cn.1 hv).2.flip va; rwa [flip_flip] at this⟩)
    obtain ⟨u, b, c, s, h⟩ := start (mem_sd.1 ha) h3 (mem_sd_flip hT a) ho
    rw [flip_flip] at h
    obtain ⟨q, hq, h1, h2⟩ := h.exit H
    refine ⟨q, hq, h1, h2.hT, h2.not_tri H, h2.side, ?_⟩
    obtain ⟨v, hv, w, hw, ov, ow, va, vb, wa, wc⟩ := h2.ends
    obtain ⟨x, hx, hxv, -, hxx⟩ := end_of_side h2.hT hv h2.side va
    have hvw : w ≠ v := by
      rintro rfl
      rcases od_two ov (by rintro rfl; exact h2.ua h2.ub) va vb wc with e | e
      · exact h2.ua (by rw [← e]; exact h2.uc)
      · exact h2.hbc e.symm
    intro y hy ya
    rcases hxx y hy ya with rfl | rfl
    · exact ov
    · rcases hxx w hw wa with e | e
      · exact absurd e hvw
      · exact e ▸ ow
  choose! f hf using ex
  have nopred : ∀ p : Sg L × L, (A.sd (flip p.2 p.1)).card = 3 → ∀ r, ¬Step A r p := by
    rintro p h3 r ⟨hQ, -, -, -, -, -, he⟩
    rw [he, flip_flip, hQ.1] at h3; omega
  apply card_le_card_of_injOn f
  · intro p hp
    simp only [coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq] at hp ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hf p h1 h2 h3 h4
    refine ⟨g3, g4, g2, g5, g6, ?_⟩
    rcases g1.cases_tail with e | ⟨r, -, hr⟩
    · rw [e] at g2; exact absurd h2 g2
    · rw [hr.2.2.2.2.2.2, flip_flip, hr.1.1]; omega
  · intro p hp p' hp' he
    simp only [coe_filter, mem_product, mem_univ, and_true, Set.mem_ofPred_eq] at hp hp'
    obtain ⟨h1, h2, h3, h4⟩ := hp
    obtain ⟨h1', h2', h3', h4'⟩ := hp'
    have g := (hf p h1 h2 h3 h4).1
    rw [he] at g
    exact same_start (r := Step A) (s := p) (s' := p') (fun _ _ _ h h' => h.back_unique h')
      (nopred p h4) (nopred p' h4') g (hf p' h1' h2' h3' h4').1

/-- A quadrilateral in `Q` has at most two sides with a triangle behind. -/
theorem quad_le_two (H : A.Heavy2) {T : Sg L} (hT : T ∈ A.F) (hQ : A.Quad T) :
    ((A.sd T).filter fun a => (A.sd (flip a T)).card = 3).card ≤ 2 := by
  have key : ∀ a ∈ A.sd T, (A.sd (flip a T)).card = 3 →
      ∃ d ∈ A.sd T, (A.sd (flip d T)).card ≠ 3 ∧ d ≠ a ∧ ¬A.Adj T a d := by
    intro a ha h3
    have ho : A.OdSide (flip a T) a := fun v hv va => hQ.2 v (mem_cn.2 ⟨(mem_cn.1 hv).1, by
      have := (mem_cn.1 hv).2.flip va; rwa [flip_flip] at this⟩)
    obtain ⟨u, b, c, s, h⟩ := start (mem_sd.1 ha) h3 (mem_sd_flip hT a) ho
    rw [flip_flip] at h
    obtain ⟨d, hd, hda, had, -⟩ := quad_opp hT hQ.1 ha
    exact ⟨d, hd, (h.step hQ hd hda had).1.not_tri H, hda, had⟩
  choose! f hf using key
  have h1 : ((A.sd T).filter fun a => (A.sd (flip a T)).card = 3).card ≤
      ((A.sd T).filter fun a => ¬(A.sd (flip a T)).card = 3).card := by
    apply card_le_card_of_injOn f
    · intro a ha
      simp only [coe_filter, Set.mem_ofPred_eq] at ha ⊢
      exact ⟨(hf a ha.1 ha.2).1, (hf a ha.1 ha.2).2.1⟩
    · intro a ha a' ha' he
      simp only [coe_filter, Set.mem_ofPred_eq] at ha ha'
      obtain ⟨g1, -, g3, g4⟩ := hf a ha.1 ha.2
      obtain ⟨g1', -, g3', g4'⟩ := hf a' ha'.1 ha'.2
      obtain ⟨d, -, -, -, hu, -⟩ := quad_opp hT hQ.1 g1
      rw [← he] at g3' g4'
      exact (hu a ha.1 g3.symm fun h => g4 h.symm).trans
        (hu a' ha'.1 g3'.symm fun h => g4' h.symm).symm
  have h2 := card_filter_add_card_filter_not (s := A.sd T) fun a => (A.sd (flip a T)).card = 3
  have := hQ.1
  omega

end Arr
end SeventyTwo
