import SeventyFive.Heavy

/-!
# Paying for the quadrilaterals with four ordinary corners (104d, section 2)

`Mk T c`: the side `c` of the quadrilateral `T` is opposite to a side with a triangle behind (the marks of 104b).  The assignment of the text is
used in units of 1/2, with a simpler rule for the quadrilaterals without triangle neighbours: take a side that the neighbour there does not
mark, and give 1/2 to both its ends.
-/

open Finset SeventyTwo
open scoped Classical
namespace SeventyFive

variable {L : Type*} [Fintype L] [DecidableEq L] {A : Arr L}

def Tri (A : Arr L) (T : Sg L) : Prop := (A.sd T).card = 3

/-- `T` can be entered through `a` by a strip that started at a triangle. -/
def In (A : Arr L) (T : Sg L) (a : L) : Prop := ∃ u b c s, Arr.Strip A u b c s T a

/-- Opposite sides. -/
def Opp (A : Arr L) (T : Sg L) (a d : L) : Prop := a ∈ A.sd T ∧ d ∈ A.sd T ∧ d ≠ a ∧ ¬A.Adj T a d

theorem Opp.symm {T : Sg L} {a d : L} (h : Opp A T a d) : Opp A T d a := ⟨h.2.1, h.1, h.2.2.1.symm, fun k => h.2.2.2 k.symm⟩

theorem Opp.uniq {T : Sg L} (hT : T ∈ A.F) (hQ : A.Quad T) {a d d' : L} (h : Opp A T a d) (h' : Opp A T a d') : d = d' := by
  obtain ⟨e, -, -, -, hu, -⟩ := Arr.quad_opp hT hQ.1 h.1
  exact (hu d h.2.1 h.2.2.1 h.2.2.2).trans (hu d' h'.2.1 h'.2.2.1 h'.2.2.2).symm

theorem exists_opp {T : Sg L} (hT : T ∈ A.F) (hQ : A.Quad T) {a : L} (ha : a ∈ A.sd T) : ∃ d, Opp A T a d := by
  obtain ⟨d, h1, h2, h3, -⟩ := Arr.quad_opp hT hQ.1 ha
  exact ⟨d, ha, h1, h2, h3⟩

theorem In.start {T : Sg L} (hT : T ∈ A.F) (hQ : A.Quad T) {a : L} (ha : a ∈ A.sd T) (h3 : Tri A (SeventyTwo.flip a T)) : In A T a := by
  have ho : A.OdSide (SeventyTwo.flip a T) a := fun v hv va => hQ.2 v ((cn_flip va).1 hv)
  obtain ⟨u, b, c, s, h⟩ := Arr.start (Arr.mem_sd.1 ha) h3 (Arr.mem_sd_flip hT a) ho
  rw [SeventyTwo.flip_flip] at h
  exact ⟨u, b, c, s, h⟩

theorem In.step {T : Sg L} {a d : L} (h : In A T a) (hQ : A.Quad T) (o : Opp A T a d) : In A (SeventyTwo.flip d T) d := by
  obtain ⟨u, b, c, s, h⟩ := h
  exact ⟨u, b, c, s, (h.step hQ o.2.1 o.2.2.1 o.2.2.2).1⟩

theorem In.not_tri (H : A.Heavy2) {T : Sg L} {a : L} (h : In A T a) : ¬Tri A T := by
  obtain ⟨u, b, c, s, h⟩ := h; exact h.not_tri H

/-- The side `c` is marked by `T`. -/
def Mk (A : Arr L) (T : Sg L) (c : L) : Prop := A.Quad T ∧ ∃ a, Opp A T a c ∧ Tri A (SeventyTwo.flip a T)

/-- Two triangle neighbours. -/
def TN2 (A : Arr L) (T : Sg L) : Prop := A.Quad T ∧ ∃ a ∈ A.sd T, ∃ b ∈ A.sd T, a ≠ b ∧ Tri A (SeventyTwo.flip a T) ∧ Tri A (SeventyTwo.flip b T)

theorem Mk.out {T : Sg L} (hT : T ∈ A.F) {c : L} (h : Mk A T c) : In A (SeventyTwo.flip c T) c := by
  obtain ⟨hQ, a, o, t⟩ := h
  exact (In.start hT hQ o.1 t).step hQ o

/-- No triangle behind a marked side. -/
theorem mark_one (H : A.Heavy2) {T : Sg L} (hT : T ∈ A.F) {c : L} (h : Mk A T c) : ¬Tri A (SeventyTwo.flip c T) := (h.out hT).not_tri H

/-- A side is marked from one side only. -/
theorem mark_two (H : A.Heavy2) {T : Sg L} (hT : T ∈ A.F) {c : L} (h : Mk A T c) : ¬Mk A (SeventyTwo.flip c T) c := by
  rintro ⟨hQ, a, o, t⟩
  exact ((h.out hT).step hQ o.symm).not_tri H t

/-- The neighbours of a quadrilateral do not mark two opposite sides of it. -/
theorem mark_three (H : A.Heavy2) {T : Sg L} (hQ : A.Quad T) {c d : L} (o : Opp A T c d)
    (h : Mk A (SeventyTwo.flip c T) c) : ¬Mk A (SeventyTwo.flip d T) d := by
  rintro ⟨hQ', a, o', t⟩
  have i := h.out (Arr.mem_sd.1 o.1)
  rw [SeventyTwo.flip_flip] at i
  exact ((i.step hQ o).step hQ' o'.symm).not_tri H t

theorem mk_both {T : Sg L} (hT : T ∈ A.F) {a b : L} (hab : a ≠ b) (h1 : Mk A T a) (h2 : Mk A T b) : TN2 A T := by
  obtain ⟨hQ, a', o1, t1⟩ := h1
  obtain ⟨-, b', o2, t2⟩ := h2
  exact ⟨hQ, a', o1.1, b', o2.1, fun e => hab (Opp.uniq hT hQ (e ▸ o1) o2), t1, t2⟩

/-- The properties of the assignment that are used at a vertex (units 1/2). -/
structure Pays (A : Arr L) (T : Sg L) (g : Sg L → ℕ) : Prop where
  total : 2 ≤ ∑ o ∈ A.cn T, g o
  le : ∀ o, g o ≤ 2
  elig : ∀ o ∈ A.cn T, 0 < g o → ∀ a, o a = 0 → ¬Tri A (SeventyTwo.flip a T)
  two : ∀ o ∈ A.cn T, g o = 2 → (∀ a, o a = 0 → Mk A T a) ∨ ∃ a b, a ≠ b ∧ o a = 0 ∧ o b = 0 ∧ Tri A (SeventyTwo.flip a (SeventyTwo.flip b T))
  one : ∀ o ∈ A.cn T, g o = 1 → (∃ a, o a = 0 ∧ Mk A T a) ∨
    ((∃ a, o a = 0 ∧ ¬Mk A (SeventyTwo.flip a T) a) ∧ ∀ e ∈ A.sd T, ¬TN2 A (SeventyTwo.flip e T))

theorem sum_side {T : Sg L} (hT : T ∈ A.F) {c : L} (hc : c ∈ A.sd T) : ∑ o ∈ A.cn T, (if o c = 0 then 1 else 0) = 2 := by
  rw [← card_filter]; exact Arr.card_ends_of hT hc

theorem sum_point {T : Sg L} {x : Sg L} (hx : x ∈ A.cn T) : ∑ o ∈ A.cn T, (if o = x then 2 else 0) = 2 := by
  rw [sum_ite_eq' , ite_eq_left hx]

/-- **The assignment.** -/
theorem exists_pays (H : A.Heavy2) {T : Sg L} (hT : T ∈ A.F) (hQ : A.Quad T) : ∃ g, Pays A T g := by
  have sides : ∀ {o}, o ∈ A.cn T → ∀ {a}, o a = 0 → a ∈ A.sd T := fun ho _ h => Arr.od_lines hT ho (hQ.2 _ ho) h
  by_cases h1 : ∃ a ∈ A.sd T, Tri A (SeventyTwo.flip a T)
  · obtain ⟨a, ha, ta⟩ := h1
    obtain ⟨d, od⟩ := exists_opp hT hQ ha
    have Md : Mk A T d := ⟨hQ, a, od, ta⟩
    by_cases h2 : ∃ b ∈ A.sd T, b ≠ a ∧ Tri A (SeventyTwo.flip b T)
    · obtain ⟨b, hb, ba, tb⟩ := h2
      obtain ⟨d', od'⟩ := exists_opp hT hQ hb
      have Md' : Mk A T d' := ⟨hQ, b, od', tb⟩
      have dd : d ≠ d' := fun e => ba (Opp.uniq hT hQ (e ▸ od'.symm) od.symm)
      have da' : d' ≠ a := fun e => mark_one H hT Md' (e ▸ ta)
      have ad : A.Adj T d d' := by
        by_contra k
        exact da' (Opp.uniq hT hQ ⟨od.2.1, od'.2.1, dd.symm, k⟩ od.symm)
      obtain ⟨-, x, hx, xd, xd'⟩ := ad
      refine ⟨fun o => if o = x then 2 else 0, (sum_point hx).ge, fun o => by split_ifs <;> omega, fun o _ h y hy => ?_, fun o _ h => ?_, fun o _ h => ?_⟩
      · have e : o = x := by by_contra k; simp [k] at h
        subst e
        rcases Arr.od_two (hQ.2 o hx) dd xd xd' hy with rfl | rfl
        exacts [mark_one H hT Md, mark_one H hT Md']
      · have e : o = x := by by_contra k; simp [k] at h
        subst e
        refine Or.inl fun y hy => ?_
        rcases Arr.od_two (hQ.2 o hx) dd xd xd' hy with rfl | rfl
        exacts [Md, Md']
      · exfalso; split_ifs at h <;> omega
    · push Not at h2
      refine ⟨fun o => if o d = 0 then 1 else 0, (sum_side hT od.2.1).ge, fun o => by split_ifs <;> omega, fun o ho h y hy t => ?_, fun o _ h => ?_, fun o _ h => ?_⟩
      · have od0 : o d = 0 := by by_contra k; simp [k] at h
        have ya : y = a := by by_contra k; exact h2 y (sides ho hy) k t
        subst ya
        exact od.2.2.2 ⟨od.2.2.1.symm, o, ho, hy, od0⟩
      · exfalso; split_ifs at h <;> omega
      · have od0 : o d = 0 := by by_contra k; simp [k] at h
        exact Or.inl ⟨d, od0, Md⟩
  · push Not at h1
    by_cases h2 : ∃ e ∈ A.sd T, TN2 A (SeventyTwo.flip e T)
    · obtain ⟨e, he, hQ', a, ha, b, hb, hab, ta, tb⟩ := h2
      have hT' := Arr.mem_sd.1 he
      have he' := Arr.mem_sd_flip hT e
      have ne : ∀ {y}, Tri A (SeventyTwo.flip y (SeventyTwo.flip e T)) → y ≠ e := fun t k => by
        rw [k, SeventyTwo.flip_flip] at t; have := hQ.1; unfold Tri at t; omega
      obtain ⟨y, hy, ty, ad⟩ : ∃ y ∈ A.sd (SeventyTwo.flip e T), Tri A (SeventyTwo.flip y (SeventyTwo.flip e T)) ∧ A.Adj (SeventyTwo.flip e T) e y := by
        by_contra k
        push Not at k
        exact hab (Opp.uniq hT' hQ' ⟨he', ha, ne ta, k a ha ta⟩ ⟨he', hb, ne tb, k b hb tb⟩)
      obtain ⟨-, x, hx, xe, xy⟩ := ad
      have hx' := (cn_flip xe).1 hx
      refine ⟨fun o => if o = x then 2 else 0, (sum_point hx').ge, fun o => by split_ifs <;> omega, fun o ho _ z hz => h1 z (sides ho hz), fun o _ h => ?_, fun o _ h => ?_⟩
      · have e1 : o = x := by by_contra k; simp [k] at h
        subst e1
        exact Or.inr ⟨y, e, ne ty, xy, xe, ty⟩
      · exfalso; split_ifs at h <;> omega
    · push Not at h2
      obtain ⟨c, hc, fc⟩ : ∃ c ∈ A.sd T, ¬Mk A (SeventyTwo.flip c T) c := by
        obtain ⟨a, ha⟩ := A.F_side T hT
        obtain ⟨d, od⟩ := exists_opp hT hQ (Arr.mem_sd.2 ha)
        by_cases k : Mk A (SeventyTwo.flip a T) a
        · exact ⟨d, od.2.1, mark_three H hQ od k⟩
        · exact ⟨a, od.1, k⟩
      refine ⟨fun o => if o c = 0 then 1 else 0, (sum_side hT hc).ge, fun o => by split_ifs <;> omega, fun o ho _ z hz => h1 z (sides ho hz), fun o _ h => ?_, fun o _ h => ?_⟩
      · exfalso; split_ifs at h <;> omega
      · have oc0 : o c = 0 := by by_contra k; simp [k] at h
        exact Or.inr ⟨⟨c, oc0, fc⟩, h2⟩

end SeventyFive
