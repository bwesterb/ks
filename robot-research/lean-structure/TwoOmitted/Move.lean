import TwoOmitted.Table

/-!
# Section 3: moving an ordinary hole
-/

set_option linter.unusedSectionVars false

namespace TwoOmitted

lemma three_wings : ∀ a b a1 b1 a2 b2 : Fin 3, a ≠ b → a1 ≠ b1 → a2 ≠ b2 →
    (∀ i, (i ≠ a ∧ i ≠ b) ∨ (i ≠ a1 ∧ i ≠ b1) ∨ (i ≠ a2 ∧ i ≠ b2)) →
    ∀ i, ¬(i ≠ a ∧ i ≠ b) → ((i ≠ a1 ∧ i ≠ b1) ↔ ¬(i ≠ a2 ∧ i ≠ b2)) := by decide +kernel

lemma one_wing : ∀ a a2 b2 : Fin 3, a2 ≠ b2 → (∀ i, i ≠ a ∨ (i ≠ a2 ∧ i ≠ b2)) → ∀ i, (i ≠ a ↔ ¬(i ≠ a2 ∧ i ≠ b2)) := by decide +kernel

open Classical
open TriangleRules (GraphUncolourable)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {B : Finset (Finset V)} {c : V → Fin 3} {x y p h : V}

lemma mult_two (r : mult B h = 2) : ∃ t1 t2, t1 ≠ t2 ∧ t1 ∈ B ∧ t2 ∈ B ∧ h ∈ t1 ∧ h ∈ t2 ∧ ∀ t ∈ B, h ∈ t → t = t1 ∨ t = t2 := by
  obtain ⟨t1, t2, n, e⟩ := Finset.card_eq_two.1 r
  have m : ∀ t, t ∈ B ∧ h ∈ t ↔ t = t1 ∨ t = t2 := fun t => by rw [← mem_filter_mult, e]; simp
  exact ⟨t1, t2, n, ((m t1).2 (Or.inl rfl)).1, ((m t2).2 (Or.inr rfl)).1, ((m t1).2 (Or.inl rfl)).2, ((m t2).2 (Or.inr rfl)).2, fun t a b => (m t).1 ⟨a, b⟩⟩

lemma mult_one (r : mult B p = 1) : ∃ t0, t0 ∈ B ∧ p ∈ t0 ∧ ∀ t ∈ B, p ∈ t → t = t0 := by
  obtain ⟨t0, e⟩ := Finset.card_eq_one.1 r
  have m : ∀ t, t ∈ B ∧ p ∈ t ↔ t = t0 := fun t => by rw [← mem_filter_mult, e]; simp
  exact ⟨t0, ((m t0).2 rfl).1, ((m t0).2 rfl).2, fun t a b => (m t).1 ⟨a, b⟩⟩

lemma extra_zero (k : ∀ v, G.Adj h v → v ≠ p → Common B h v) : extra G B p h = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ m => m.2.2 (k v m.1 m.2.1))

lemma ne_of_mult (rp : mult B p = 1) (rh : mult B h = 2) : p ≠ h := by rintro rfl; omega

/-- Every label but that failing at the basis of `p` (any label if `p` and `h` have a common basis) fails at exactly one of the two bases of `h`. -/
lemma exactly_one (hF : Family G B) (hU : GraphUncolourable G B) (hc : Proper G c p h) (rp : mult B p = 1) {t1 t2 : Finset V} (n : t1 ≠ t2)
    (b1 : t1 ∈ B) (b2 : t2 ∈ B) (h1 : h ∈ t1) (h2 : h ∈ t2) (all : ∀ t ∈ B, h ∈ t → t = t1 ∨ t = t2) (ph : p ≠ h) (i : Fin 3)
    (hi : Common B p h ∨ ∀ t ∈ B, p ∈ t → ¬Fails c p h t i) : Fails c p h t1 i ↔ ¬Fails c p h t2 i := by
  have key : ∀ {t1 t2 : Finset V}, t1 ≠ t2 → t1 ∈ B → t2 ∈ B → h ∈ t1 → h ∈ t2 → (∀ t ∈ B, h ∈ t → t = t1 ∨ t = t2) → p ∈ t1 →
      (Fails c p h t1 i ↔ ¬Fails c p h t2 i) := by
    intro t1 t2 n b1 b2 h1 h2 all p1
    obtain ⟨t0, b0, p0, e0⟩ := mult_one rp
    have p2 : p ∉ t2 := fun k => n ((e0 _ b1 p1).trans (e0 _ b2 k).symm)
    obtain ⟨w, -, -, -, f1⟩ := two_holes (c := c) hF ph b1 p1 h1
    obtain ⟨v, w', -, -, -, -, -, -, d, f2⟩ := one_hole hF hc.symm b2 h2 p2
    rw [f1, fails_comm, f2]
    refine one_wing _ _ _ d (fun j => ?_) i
    obtain ⟨t, ht, f⟩ := all_fail hU hc j
    by_cases k : h ∈ t
    · rcases all t ht k with rfl | rfl
      · exact Or.inl ((f1 j).1 f)
      · exact Or.inr ((f2 j).1 (fails_comm.1 f))
    · by_cases k' : p ∈ t
      · have := (e0 _ ht k').trans (e0 _ b1 p1).symm; subst this; exact absurd h1 k
      · exact absurd f (no_fail hF hc ht k' k j)
  by_cases p1 : p ∈ t1
  · exact key n b1 b2 h1 h2 all p1
  by_cases p2 : p ∈ t2
  · have := key n.symm b2 b1 h2 h1 (fun t a b => (all t a b).symm) p2; tauto
  have nc : ¬Common B p h := fun ⟨t, ht, a, b⟩ => by rcases all t ht b with rfl | rfl <;> contradiction
  have hi := hi.resolve_left nc
  obtain ⟨t0, b0, p0, e0⟩ := mult_one rp
  have h0 : h ∉ t0 := fun k => nc ⟨t0, b0, p0, k⟩
  obtain ⟨_, _, -, -, -, -, -, -, d0, f0⟩ := one_hole hF hc b0 p0 h0
  obtain ⟨_, _, -, -, -, -, -, -, d1, f1⟩ := one_hole hF hc.symm b1 h1 p1
  obtain ⟨_, _, -, -, -, -, -, -, d2, f2⟩ := one_hole hF hc.symm b2 h2 p2
  rw [fails_comm, fails_comm (t := t2), f1, f2]
  refine three_wings _ _ _ _ _ _ d0 d1 d2 (fun j => ?_) i (by rw [← f0]; exact hi t0 b0 p0)
  obtain ⟨t, ht, f⟩ := all_fail hU hc j
  by_cases k : h ∈ t
  · rcases all t ht k with rfl | rfl
    · exact Or.inr (Or.inl ((f1 j).1 (fails_comm.1 f)))
    · exact Or.inr (Or.inr ((f2 j).1 (fails_comm.1 f)))
  · by_cases k' : p ∈ t
    · have := e0 _ ht k'; subst this; exact Or.inl ((f0 j).1 f)
    · exact absurd f (no_fail hF hc ht k' k j)

/-- **The hole moves** from `h` to its neighbour `u`, if no other neighbour of `h` has the label of `u`. -/
lemma Proper.move (hc : Proper G c p h) {u : V} (uh : u ≠ h) (hu : ∀ v, G.Adj h v → v ≠ p → v ≠ u → c v ≠ c u) :
    Proper G (Function.update c h (c u)) p u := by
  intro a b h1 h2 h3 h4 ab
  by_cases ha : a = h <;> by_cases hb : b = h
  · subst ha; subst hb; exact absurd ab G.irrefl
  · subst ha; rw [Function.update_self, Function.update_of_ne hb]; exact (hu b ab h3 h4).symm
  · subst hb; rw [Function.update_self, Function.update_of_ne ha]; exact hu a ab.symm h1 h2
  · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hc a b h1 ha h3 hb ab

lemma rows_x : ∀ R ∈ rows, R.common = [] → R.wingsX.length ≠ 0 := by decide

/-- Two holes have together at least three bases in an uncolourable family. -/
lemma three_le (hF : Family G B) (hU : GraphUncolourable G B) (hc : Proper G c x y) (hxy : x ≠ y) : 3 ≤ mult B x + mult B y := by
  by_contra n
  have k : mult B x ≤ 2 ∧ mult B y ≤ 2 := by omega
  obtain ⟨R, hR, π, f | f⟩ := six_rows hF hc hxy k.1 k.2 (all_fail hU hc)
  · obtain ⟨m1, m2, -⟩ := fits_mult hF hc hxy f
    rcases rows_kinds R hR with ⟨k0, k1, k2⟩ | ⟨k0, k1, k2, k3, k4⟩ | ⟨k0, k1, k2, k3, k4⟩
    · have := rows_x R hR k0
      omega
    · omega
    · omega
  · obtain ⟨m1, m2, -⟩ := fits_mult hF hc.symm hxy.symm f
    rcases rows_kinds R hR with ⟨k0, k1, k2⟩ | ⟨k0, k1, k2, k3, k4⟩ | ⟨k0, k1, k2, k3, k4⟩
    · have := rows_x R hR k0
      omega
    · omega
    · omega

/-- The new hole is an ordinary ray of `C_p`, or in at least three bases. -/
lemma new_hole (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) {u : V} (hc : Proper G c p u) (pu : p ≠ u) : u ∈ CC G B p ∪ big B := by
  have := three_le hF hU hc pu
  simp only [Finset.mem_union, CC, big, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases Nat.lt_or_ge (mult B u) 3 with k | k
  · exact Or.inl ⟨by omega, c, hc⟩
  · exact Or.inr k

/-- A label that fails at one basis of `h` and not at the other has an extra neighbour of `h`, or exactly one mate, and the hole can move there. -/
lemma slot (hF : Family G B) (hU : GraphUncolourable G B) (hc : Proper G c p h) (rp : mult B p = 1) {t1 t2 : Finset V}
    (b1 : t1 ∈ B) (h1 : h ∈ t1) (all : ∀ t ∈ B, h ∈ t → t = t1 ∨ t = t2) {i : Fin 3} (f1 : ¬Fails c p h t1 i) (f2 : Fails c p h t2 i) :
    (∃ v, G.Adj h v ∧ v ≠ p ∧ ¬Common B h v ∧ c v = i) ∨ ∃ u ∈ t1, u ≠ h ∧ c u = i ∧ u ∈ CC G B p ∪ big B := by
  by_cases e : ∃ v, G.Adj h v ∧ v ≠ p ∧ ¬Common B h v ∧ c v = i
  · exact Or.inl e
  right
  push Not at e
  unfold Fails at f1; push Not at f1
  obtain ⟨u, ut, k⟩ := f1
  refine ⟨u, ut, k.2.1, k.2.2, new_hole hF hU rp (hc.move k.2.1 fun v hv vp vu => ?_) k.1.symm⟩
  rw [k.2.2]
  by_cases m : Common B h v
  · obtain ⟨t, ht, a, b⟩ := m
    intro cv
    rcases all t ht a with rfl | rfl
    · exact hc v u vp hv.ne' k.1 k.2.1 (hF.adj ht b ut vu) (cv.trans k.2.2.symm)
    · exact f2 v b ⟨vp, hv.ne', cv⟩
  · exact e v hv vp m

/-- **The inequality of section 3**, general case. -/
theorem exchange (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) (hh : h ∈ CC G B p) :
    need B p h ≤ extra G B p h + (mates B h ∩ (CC G B p ∪ big B)).card := by
  obtain ⟨rh, c, hc⟩ := (Finset.mem_filter.1 hh).2
  have ph := ne_of_mult rp rh
  obtain ⟨t1, t2, n, b1, b2, h1, h2, all⟩ := mult_two rh
  let L : Finset (Fin 3) := {i | Common B p h ∨ ∀ t ∈ B, p ∈ t → ¬Fails c p h t i}
  have cL : need B p h ≤ L.card := by
    unfold need
    split_ifs with k
    · have : L = Finset.univ := by ext i; simp [L, k]
      rw [this]; simp
    · obtain ⟨t0, b0, p0, e0⟩ := mult_one rp
      obtain ⟨v, w, -, -, -, -, -, -, d0, f0⟩ := one_hole hF hc b0 p0 fun m => k ⟨t0, b0, p0, m⟩
      have : ({c v, c w} : Finset (Fin 3)) ⊆ L := fun i hi => by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        right; intro t ht pt
        rw [e0 t ht pt, f0]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi; tauto
      have := Finset.card_le_card this
      rwa [Finset.card_pair d0] at this
  have sub : L ⊆ (({v | G.Adj h v ∧ v ≠ p ∧ ¬Common B h v} : Finset V) ∪ (mates B h ∩ (CC G B p ∪ big B))).image c := fun i hi => by
    have hi := (Finset.mem_filter.1 hi).2
    have x1 := exactly_one hF hU hc rp n b1 b2 h1 h2 all ph i hi
    have fin : ∀ {t}, t ∈ B → h ∈ t → ((∃ v, G.Adj h v ∧ v ≠ p ∧ ¬Common B h v ∧ c v = i) ∨ ∃ u ∈ t, u ≠ h ∧ c u = i ∧ u ∈ CC G B p ∪ big B) →
        i ∈ (({v | G.Adj h v ∧ v ≠ p ∧ ¬Common B h v} : Finset V) ∪ (mates B h ∩ (CC G B p ∪ big B))).image c := by
      rintro t ht hht (⟨v, a, b, d, e⟩ | ⟨u, a, b, d, e⟩)
      · exact Finset.mem_image.2 ⟨v, Finset.mem_union_left _ (by simp [a, b, d]), e⟩
      · exact Finset.mem_image.2 ⟨u, Finset.mem_union_right _ (Finset.mem_inter.2 ⟨by simp only [mates, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨b, t, ht, hht, a⟩, e⟩), d⟩
    by_cases f : Fails c p h t1 i
    · exact fin b2 h2 (slot (t2 := t1) hF hU hc rp b2 h2 (fun t a b => (all t a b).symm) (x1.1 f) f)
    · exact fin b1 h1 (slot hF hU hc rp b1 h1 all f (by tauto))
  exact cL.trans ((Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_union_le _ _)))

/-- No common basis and no extra neighbour: each basis of `h` has an eligible mate. -/
theorem each_wing (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) (hh : h ∈ CC G B p) (nc : ¬Common B p h)
    (h0 : extra G B p h = 0) {t : Finset V} (ht : t ∈ B) (hht : h ∈ t) : ∃ u ∈ t, u ≠ h ∧ u ∈ CC G B p ∪ big B := by
  obtain ⟨rh, c, hc⟩ := (Finset.mem_filter.1 hh).2
  have ph := ne_of_mult rp rh
  have h0 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 h0)
  have key : ∀ {t1 t2 : Finset V}, t1 ≠ t2 → t1 ∈ B → t2 ∈ B → h ∈ t1 → h ∈ t2 → (∀ t ∈ B, h ∈ t → t = t1 ∨ t = t2) →
      ∃ u ∈ t1, u ≠ h ∧ u ∈ CC G B p ∪ big B := by
    intro t1 t2 n b1 b2 h1 h2 all
    have p1 : p ∉ t1 := fun k => nc ⟨t1, b1, k, h1⟩
    have p2 : p ∉ t2 := fun k => nc ⟨t2, b2, k, h2⟩
    obtain ⟨t0, b0, p0, e0⟩ := mult_one rp
    obtain ⟨a, b, -, -, -, -, -, -, d0, f0⟩ := one_hole hF hc b0 p0 fun m => nc ⟨t0, b0, p0, m⟩
    obtain ⟨a1, a2, -, -, -, -, -, -, d1, f1⟩ := one_hole hF hc.symm b1 h1 p1
    -- a label of `t1` that does not fail at `p`'s basis and fails at `t2`
    have cand : ∀ i, (i = c a ∨ i = c b) → (Fails c p h t1 i ↔ ¬Fails c p h t2 i) := fun i hi =>
      exactly_one hF hU hc rp n b1 b2 h1 h2 all ph i (Or.inr fun t ht pt => by rw [e0 t ht pt, f0]; tauto)
    have : ∃ i, (i = c a ∨ i = c b) ∧ ¬Fails c p h t1 i := by
      by_contra m; push Not at m
      have m1 := (f1 _).1 (fails_comm.1 (m _ (Or.inl rfl)))
      have m2 := (f1 _).1 (fails_comm.1 (m _ (Or.inr rfl)))
      rcases fin3 d1 m1.1.symm m1.2.symm (c b) with k | k | k
      exacts [m2.1 k, m2.2 k, d0 k.symm]
    obtain ⟨i, hi, f⟩ := this
    rcases slot hF hU hc rp b1 h1 all f (by have := cand i hi; tauto) with ⟨v, a, b, d, -⟩ | ⟨u, a, b, -, d⟩
    · exact absurd ⟨a, b, d⟩ (h0 (Finset.mem_univ v))
    · exact ⟨u, a, b, d⟩
  obtain ⟨t1, t2, n, b1, b2, h1, h2, all⟩ := mult_two rh
  rcases all t ht hht with rfl | rfl
  · exact key n b1 b2 h1 h2 all
  · exact key n.symm b2 b1 h2 h1 fun t a b => (all t a b).symm

/-- **The discarding process loses no member of `C_p`.** -/
theorem reached_keeps (hF : Family G B) (hU : GraphUncolourable G B) (rp : mult B p = 1) {S : Finset V} (hS : Reached G B p S) : CC G B p ⊆ S := by
  induction hS with
  | start => intro v hv; simp only [CC, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.1
  | step S h _ hh d ih =>
    refine fun v hv => Finset.mem_erase.2 ⟨?_, ih hv⟩
    rintro rfl
    have sub : CC G B p ∪ big B ⊆ S ∪ big B := Finset.union_subset_union ih (Finset.Subset.refl _)
    rcases d with d | ⟨nc, h0, t, ht, hht, d⟩
    · have a := exchange hF hU rp hv
      have b := Finset.card_le_card (Finset.inter_subset_inter (Finset.Subset.refl (mates B v)) sub)
      omega
    · obtain ⟨u, a, b, k⟩ := each_wing hF hU rp hv nc h0 ht hht
      exact d u a b (sub k)

end TwoOmitted
