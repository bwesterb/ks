import TwoColumns.Columns
import TwoColumns.Points

/-!
# The Fano plane (057zzbi, section 1)

READ THIS.  `Marks x R`: the labels of the rays `R` are different and not zero, and a set of rays of `R` is a boundary exactly if the labels have sum zero in three-dimensional space over two elements.  `size`: then a boundary has
0, 3, 4 or 7 rays; `line`, `line_avoid`, `pair_line`: the lines that are left when one or two points are missing.
-/

open scoped InnerProductSpace
open TriangleRules Finset Classical
open ParityBlocks

namespace TwoColumns


section
variable {V : Type} {x : V → E} {R : Finset V}

/-- `U` is the boundary of a list of bases. -/
def Rel (x : V → E) (U : Finset V) : Prop := ∃ T, Bases x T ∧ boundary T = U

/-- The labels of the rays `R` in three-dimensional space. -/
structure Marks (x : V → E) (R : Finset V) (g : V → F3) : Prop where
  nz : ∀ v ∈ R, g v ≠ 0
  inj : ∀ v ∈ R, ∀ w ∈ R, g v = g w → v = w
  rel : ∀ U ⊆ R, Rel x U ↔ ∑ v ∈ U, g v = 0

variable {g : V → F3} (M : Marks x R g)
include M

theorem Marks.size {U : Finset V} (s : U ⊆ R) (h : Rel x U) : U.card = 0 ∨ U.card = 3 ∨ U.card = 4 ∨ U.card = 7 := by
  have i : Set.InjOn g U := fun v hv w hw => M.inj v (s hv) w (s hw)
  rw [← card_image_of_injOn i]
  refine fano_size _ (fun k => ?_) (by rw [sum_image i]; exact (M.rel U s).1 h)
  obtain ⟨v, hv, e⟩ := mem_image.1 k; exact M.nz v (s hv) e

theorem Marks.card_le : R.card ≤ 7 := by
  rw [← card_image_of_injOn (f := g) fun v hv w hw => M.inj v hv w hw]
  refine (card_le_card (t := univ.erase 0) fun v hv => ?_).trans (by decide +kernel)
  obtain ⟨w, hw, rfl⟩ := mem_image.1 hv; exact mem_erase.2 ⟨M.nz w hw, mem_univ _⟩

/-- Outside the marks there are at most two points. -/
theorem Marks.missing {k : ℕ} (h : 7 ≤ R.card + k) : (univ.erase (0 : F3) \ R.image g).card ≤ k := by
  have i : (R.image g).card = R.card := card_image_of_injOn fun v hv w hw => M.inj v hv w hw
  have s : R.image g ⊆ univ.erase 0 := fun v hv => by obtain ⟨w, hw, rfl⟩ := mem_image.1 hv; exact mem_erase.2 ⟨M.nz w hw, mem_univ _⟩
  have : (univ.erase (0 : F3)).card = 7 := by decide +kernel
  rw [card_sdiff_of_subset s, i, this]; omega

theorem Marks.miss2 (h : 5 ≤ R.card) : ∃ o o', (∀ v ∈ R, g v ≠ o ∧ g v ≠ o') ∧ (6 ≤ R.card → o = o') ∧ ∀ p, p ≠ 0 → p ≠ o → p ≠ o' → ∃ v ∈ R, g v = p := by
  have c := M.missing (k := 7 - R.card) (by have := M.card_le; omega)
  have key : ∀ Z : Finset F3, Z = univ.erase (0 : F3) \ R.image g → ∀ o o', Z ⊆ {o, o'} → (o ∈ Z ∨ o = 0) → (o' ∈ Z ∨ o' = 0) → (∀ v ∈ R, g v ≠ o ∧ g v ≠ o') ∧ ∀ p, p ≠ 0 → p ≠ o → p ≠ o' → ∃ v ∈ R, g v = p := by
    rintro Z rfl o o' hZ ho ho'
    have away : ∀ o, (o ∈ univ.erase (0 : F3) \ R.image g ∨ o = 0) → ∀ v ∈ R, g v ≠ o := by
      rintro o (k | rfl) v hv e
      · exact (mem_sdiff.1 k).2 (e ▸ mem_image_of_mem g hv)
      · exact M.nz v hv e
    refine ⟨fun v hv => ⟨away o ho v hv, away o' ho' v hv⟩, fun p p0 po po' => by_contra fun k => ?_⟩
    have := hZ (mem_sdiff.2 ⟨mem_erase.2 ⟨p0, mem_univ _⟩, fun m => k (by simpa using m)⟩)
    rw [mem_insert, mem_singleton] at this; exact this.elim po po'
  generalize hz : univ.erase (0 : F3) \ R.image g = Z at c
  rcases (by omega : Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 ∧ R.card = 5) with k | k | ⟨k, r⟩
  · rw [card_eq_zero] at k
    obtain ⟨a, b⟩ := key Z hz.symm 0 0 (by simp [k]) (Or.inr rfl) (Or.inr rfl); exact ⟨0, 0, a, fun _ => rfl, b⟩
  · obtain ⟨o, k⟩ := card_eq_one.1 k
    obtain ⟨a, b⟩ := key Z hz.symm o o (by simp [k]) (Or.inl (by simp [k])) (Or.inl (by simp [k])); exact ⟨o, o, a, fun _ => rfl, b⟩
  · obtain ⟨o, o', -, k⟩ := card_eq_two.1 k
    obtain ⟨a, b⟩ := key Z hz.symm o o' k.subset (Or.inl (by simp [k])) (Or.inl (by simp [k])); exact ⟨o, o', a, fun _ => by omega, b⟩

theorem Marks.rel3 {p q r : V} (hp : p ∈ R) (hq : q ∈ R) (hr : r ∈ R) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (e : g p + g q = g r) : Rel x {p, q, r} := by
  refine (M.rel _ (by simp [insert_subset_iff, hp, hq, hr])).2 ?_
  rw [sum_insert (by simp [pq, pr]), sum_pair qr, ← add_assoc, e, fano_self]

theorem Marks.sum3 {p q r : V} (hp : p ∈ R) (hq : q ∈ R) (hr : r ∈ R) (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (h : Rel x {p, q, r}) : g p + g q = g r := by
  have e := (M.rel _ (by simp [insert_subset_iff, hp, hq, hr])).1 h
  rw [sum_insert (by simp [pq, pr]), sum_pair qr, ← add_assoc] at e
  have : g p + g q = g p + g q + (g r + g r) := by rw [fano_self, add_zero]
  rw [this, ← add_assoc, e, zero_add]

/-- **With five marks there is a line.** -/
theorem Marks.line (h : 5 ≤ R.card) : ∃ U ⊆ R, U.card = 3 ∧ Rel x U := by
  obtain ⟨o, o', -, -, k⟩ := M.miss2 h
  obtain ⟨p, q, p0, q0, pq, po, qo, so, po', qo', so'⟩ := fano_line o o'
  have s0 : p + q ≠ 0 := fun e => pq (by rw [← add_zero p, ← fano_self q, ← add_assoc, e, zero_add])
  obtain ⟨a, ha, rfl⟩ := k p p0 po po'; obtain ⟨b, hb, rfl⟩ := k q q0 qo qo'; obtain ⟨c, hc, e⟩ := k _ s0 so so'
  have ab : a ≠ b := fun e => pq (by rw [e])
  have ac : a ≠ c := by rintro rfl; exact q0 (by simpa using e)
  have bc : b ≠ c := by rintro rfl; exact p0 (by simpa using e)
  exact ⟨_, by simp [insert_subset_iff, ha, hb, hc], card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩, M.rel3 ha hb hc ab ac bc e.symm⟩

/-- **With six marks some line has one of two given points.** -/
theorem Marks.line_avoid (h : 6 ≤ R.card) {p q : V} (hp : p ∈ R) (hq : q ∈ R) (pq : p ≠ q) : ∃ U ⊆ R, Rel x U ∧ (U ∩ {p, q}).card = 1 := by
  obtain ⟨o, o', no, eo, k⟩ := M.miss2 (by omega)
  obtain rfl := eo h
  obtain ⟨a, a0, ap, aq, ao, b0, bp, bq, bo, ab⟩ := fano_two o (g p) (g q) (M.nz p hp) (M.nz q hq) (fun e => pq (M.inj p hp q hq e)) (no p hp).1 (no q hq).1
  obtain ⟨a, ha, rfl⟩ := k a a0 ao ao; obtain ⟨b, hb, e⟩ := k _ b0 bo bo
  have pa : p ≠ a := fun e => ap (by rw [e])
  have qa : q ≠ a := fun e => aq (by rw [e])
  have pb : p ≠ b := by rintro rfl; exact bp e.symm
  have qb : q ≠ b := by rintro rfl; exact bq e.symm
  have ab' : a ≠ b := by rintro rfl; exact ab e
  refine ⟨_, by simp [insert_subset_iff, hp, ha, hb], M.rel3 hp ha hb pa pb ab' e.symm, card_eq_one.2 ⟨p, ?_⟩⟩
  ext v; simp only [mem_inter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, k | k⟩ <;> first | rfl | exact k | exact absurd k.symm ‹_› | exact absurd k ‹_›
  · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- **With five marks another line meets a given line**: two points of the given line, one of them on the other line. -/
theorem Marks.pair_line (h : 5 ≤ R.card) {T : Finset V} (s : T ⊆ R) (c : T.card = 3) (t : Rel x T) : ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ ∃ U ⊆ R, Rel x U ∧ (U ∩ {p, q}).card = 1 := by
  obtain ⟨o, o', no, -, k⟩ := M.miss2 h
  obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := card_eq_three.1 c
  have hp : p ∈ R := s (by simp); have hq : q ∈ R := s (by simp); have hr : r ∈ R := s (by simp)
  have e := M.sum3 hp hq hr pq pr qr t
  obtain ⟨w, hw, a, a0, ap, aq, ar, ao, ao', b0, bp, bq, br, bo, bo', ab⟩ := fano_five o o' (g p) (g q) (M.nz p hp) (M.nz q hq) (fun e => pq (M.inj p hp q hq e)) (no p hp).1 (no q hq).1 (e ▸ (no r hr).1) (no p hp).2 (no q hq).2 (e ▸ (no r hr).2)
  rw [e] at hw ar br
  obtain ⟨a, ha, rfl⟩ := k a a0 ao ao'; obtain ⟨b, hb, e'⟩ := k _ b0 bo bo'
  have key : ∀ u ∈ ({p, q, r} : Finset V), ∀ u' ∈ ({p, q, r} : Finset V), u ≠ u' → g u = w → ∃ p' ∈ ({p, q, r} : Finset V), ∃ q' ∈ ({p, q, r} : Finset V), p' ≠ q' ∧ ∃ U ⊆ R, Rel x U ∧ (U ∩ {p', q'}).card = 1 := by
    intro u hu u' hu' uu e1
    have far : ∀ z ∈ ({p, q, r} : Finset V), z ≠ a ∧ z ≠ b := fun z hz => by
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨fun e => ap (by rw [e]), fun z => bp (by rw [← e', ← z])⟩
      · exact ⟨fun e => aq (by rw [e]), fun z => bq (by rw [← e', ← z])⟩
      · exact ⟨fun e => ar (by rw [e]), fun z => br (by rw [← e', ← z])⟩
    have ab' : a ≠ b := by rintro rfl; exact ab e'
    have huR := s hu
    refine ⟨u, hu, u', hu', uu, _, by simp [insert_subset_iff, huR, ha, hb], M.rel3 huR ha hb (far u hu).1 (far u hu).2 ab' (by rw [e1, e']), card_eq_one.2 ⟨u, ?_⟩⟩
    obtain ⟨f1, f2⟩ := far u hu; obtain ⟨f3, f4⟩ := far u' hu'
    ext v; simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, k | k⟩ <;> first | rfl | exact k | exact absurd k.symm ‹_› | exact absurd k ‹_›
    · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
  rcases hw with hw | hw | hw
  · exact key p (by simp) q (by simp) pq hw.symm
  · exact key q (by simp) p (by simp) pq.symm hw.symm
  · exact key r (by simp) p (by simp) pr.symm hw.symm

/-- **With four marks there is a boundary.** -/
theorem Marks.some (h : 4 ≤ R.card) : ∃ U ⊆ R, U.Nonempty ∧ Rel x U := by
  obtain ⟨R', s, c⟩ := exists_subset_card_eq h
  obtain ⟨a, b, e, d, ab, ac, ad, bc, bd, cd, rfl⟩ := card_eq_four.1 c
  have ha : a ∈ R := s (by simp); have hb : b ∈ R := s (by simp); have hc : e ∈ R := s (by simp); have hd : d ∈ R := s (by simp)
  have n : ∀ {v w}, v ∈ R → w ∈ R → v ≠ w → g v ≠ g w := fun hv hw k e => k (M.inj _ hv _ hw e)
  have t : ∀ {p q r : F3}, p + q + r = 0 → p + q = r := fun {p q r} k => by rw [← add_zero (p + q), ← fano_self r, ← add_assoc, k, zero_add]
  rcases fano_four _ _ _ _ (M.nz a ha) (M.nz b hb) (M.nz e hc) (M.nz d hd) (n ha hb ab) (n ha hc ac) (n ha hd ad) (n hb hc bc) (n hb hd bd) (n hc hd cd) with k | k | k | k | k
  · exact ⟨{a, b, e}, by simp [insert_subset_iff, ha, hb, hc], ⟨a, by simp⟩, M.rel3 ha hb hc ab ac bc (t k)⟩
  · exact ⟨{a, b, d}, by simp [insert_subset_iff, ha, hb, hd], ⟨a, by simp⟩, M.rel3 ha hb hd ab ad bd (t k)⟩
  · exact ⟨{a, e, d}, by simp [insert_subset_iff, ha, hc, hd], ⟨a, by simp⟩, M.rel3 ha hc hd ac ad cd (t k)⟩
  · exact ⟨{b, e, d}, by simp [insert_subset_iff, hb, hc, hd], ⟨b, by simp⟩, M.rel3 hb hc hd bc bd cd (t k)⟩
  · exact ⟨{a, b, e, d}, s, ⟨a, by simp⟩, (M.rel _ s).2 (by rw [sum_insert (by simp [ab, ac, ad]), sum_insert (by simp [bc, bd]), sum_pair cd, ← k]; abel)⟩

end
end TwoColumns
