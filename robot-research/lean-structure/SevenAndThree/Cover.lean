import SevenAndThree.Triples

/-!
# Section 3 of 056bp24: at most twenty colours fail

READ THIS.  `cover_le`: for three good shapes the colours that can fail number at most 20.
-/

open Finset

namespace SevenAndThree

/-- **Section 3**: for three good shapes, one of them with a marked part `m` (or none), at most 20 colours can fail. -/
theorem cover_le {a b c : Shape} (ha : Good a = true) (hb : Good b = true) (hc : Good c = true) {m : ℕ} (hm : m = 0 ∨ m ∈ a.2.2) : (cover a.1 a.2.1 m b.1 b.2.1 c.1 c.2.1).card ≤ 20 := by
  by_contra big
  obtain ⟨d, u, s⟩ := a; obtain ⟨e, v, s'⟩ := b; obtain ⟨f, w, s''⟩ := c
  replace ha := good_out ha; replace hb := good_out hb; replace hc := good_out hc
  simp only at hm big
  have mz : bits 0 = ∅ := by decide
  have mu : bits m ⊆ bits u ∧ 2 * (bits d).card + (bits u).card + (bits m).card ≤ 24 := by
    rcases hm with rfl | hm
    · rw [mz]; exact ⟨empty_subset _, by have := ha.1.1; rw [card_empty]; omega⟩
    · have := ha.2 m hm; exact this.1
  have pr := price (d := d) (u := u) (m := m) (e := e) (v := v) (f := f) (w := w) mu.1
  obtain ⟨q2, h2, s2, t2⟩ := hb.1.2.resolve_left (by omega)
  obtain ⟨q3, h3, s3, t3⟩ := hc.1.2.resolve_left (by omega)
  have hm' : m ∈ s := hm.resolve_left fun e => by
    subst e; rw [mz, card_empty] at pr; have := ha.1.1; have := hb.1.1; have := hc.1.1; omega
  have hp := (ha.2 m hm').2
  obtain ⟨q1, h1, s1, t1, r1⟩ := hp.resolve_left (by have := hb.1.1; have := hc.1.1; omega)
  -- the larger cases cover at least as much
  have sub : cover d u m e v f w ⊆ cover q1.1 q1.2.1 q1.2.2.1 q2.1 q2.2.1 q3.1 q3.2.1 := fun j hj => by
    have a1 := @s1 j; have a2 := @s2 j; have a3 := @s3 j; have b1 := @t1 j; have b2 := @t2 j; have b3 := @t3 j; have c1 := @r1 j
    simp only [cover, mem_union, mem_inter] at hj a1 a2 a3 b1 b2 b3 c1 ⊢
    grind
  have big' := card_le_card sub
  obtain ⟨p1, p2, p3, p4⟩ := pivots_price q1 h1
  have g2 := high_price q2 h2; have g3 := high_price q3 h3
  have pr' := price (d := q1.1) (u := q1.2.1) (m := q1.2.2.1) (e := q2.1) (v := q2.2.1) (f := q3.1) (w := q3.2.1) (bits_sub p3)
  have c : ∀ n, (bits n).card = ones 24 n := card_bitsOf 24
  simp only [← c] at p4 g2 g3
  have o := outer_sound high_ok (fun q hq => ⟨(high_price q hq).1, (high_price q hq).2.1⟩) p1 p2 (by have := List.all_eq_true.1 triples_ok q1 h1; rwa [force_eq] at this) q2 h2 q3 h3 (by omega)
  omega

end SevenAndThree
