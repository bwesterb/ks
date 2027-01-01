import TwoColumns.Cut

/-!
# Five to seven common rays with at most three independent labels (057zzbi, sections 3 and 4)

READ THIS.  `five_up`: impossible.  Every case but three ends with a set `N` of two rays (or of all common rays) that meets every local boundary in an even number of rays, but not every boundary of common rays (`Cut.kill`).
The three cases are glued: `two_bases`, `rigid_base`, `rigid_quad`.
-/

open scoped InnerProductSpace
open TriangleRules Finset Classical
open SevenAndThree (RealRays NoSquare noSquare third same)
open ParityBlocks
open SelectionCode (Sides SideCol)

namespace TwoColumns

variable {V : Type} {x : V → E} {A B S R : Finset V} {g : V → F3}

theorem Loc.rel {U : Finset V} (h : Loc x S U) : Rel x U := by obtain ⟨T, a, -, b⟩ := h; exact ⟨T, a, b⟩
theorem rel_base {t : Finset V} (h : (orthGraph x).IsNClique 3 t) : Rel x t := (Loc.base h Subset.rfl).rel

/-- **Two boundaries of common rays**: sizes, and the size of the intersection. -/
theorem Marks.inter (M : Marks x R g) {U U' : Finset V} (s : U ⊆ R) (s' : U' ⊆ R) (h : Rel x U) (h' : Rel x U') :
    ∃ m, (m = 0 ∨ m = 3 ∨ m = 4 ∨ m = 7) ∧ m + 2 * (U ∩ U').card = U.card + U'.card ∧ (U ∩ U').card ≤ U.card ∧ (U ∩ U').card ≤ U'.card ∧ (U ∪ U').card + (U ∩ U').card = U.card + U'.card ∧ (U ∪ U').card ≤ R.card := by
  refine ⟨(symmDiff U U').card, M.size (fun v hv => ?_) ?_, symm_card U U', card_le_card inter_subset_left, card_le_card inter_subset_right, card_union_add_card_inter U U', card_le_card (union_subset s s')⟩
  · rcases mem_symmDiff.1 hv with k | k
    exacts [s k.1, s' k.1]
  · obtain ⟨T, a, rfl⟩ := h; obtain ⟨T', a', rfl⟩ := h'
    exact ⟨symmDiff T T', fun t ht => (mem_symmDiff.1 ht).elim (fun k => a t k.1) fun k => a' t k.1, boundary_symm T T'⟩

theorem eq_of_inter {U U' : Finset V} (h : (U ∩ U').card = U.card) (c : U.card = U'.card) : U = U' :=
  eq_of_subset_of_card_le (inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left h.ge)) c.ge

theorem even_zero {U N : Finset V} (h : U ∩ N = ∅) : Even (U ∩ N).card := by rw [h]; exact ⟨0, rfl⟩

/-- A side that is not rigid. -/
def Tame (x : V → E) (S : Finset V) : Prop := Plain x S ∨ ∃ f, Prism x S f

theorem Tame.three (h : Tame x S) {U : Finset V} (l : Loc x S U) (c : U.card = 3) : (orthGraph x).IsNClique 3 U := by
  rcases h with h | ⟨f, h⟩
  · rcases h U l (Or.inl c) with k | ⟨C, D, hC, hD, -, -, i, rfl⟩
    · exact k.1
    · have := card_symm4 hC.card_eq hD.card_eq i; omega
  · exact h.three l c

theorem Tame.four (h : Tame x S) {U : Finset V} (l : Loc x S U) (c : U.card = 4) : Geo4 x S U ∨ ∃ f, Prism x S f ∧ U = quad f := by
  rcases h with h | ⟨f, h⟩
  · rcases h U l (Or.inr c) with ⟨k, -⟩ | k
    · have := k.card_eq; omega
    · exact Or.inl k
  · exact (h.four l c).imp_right fun e => ⟨f, h, e⟩

section
variable (M : Marks x R g)
include M

theorem Marks.full {U : Finset V} (s : U ⊆ R) (c : U.card = 7) : U = R := eq_of_subset_of_card_le s (by rw [c]; exact M.card_le)

/-- **With a basis among the common rays**, without its ray `w₀`. -/
theorem even_base (sq : NoSquare (orthGraph x)) (RS : R ⊆ S) (h : Tame x S) {T : Finset V} (TR : T ⊆ R) (hT : (orthGraph x).IsNClique 3 T) {w₀ : V} (w0 : w₀ ∈ T)
    (only : ∀ D ⊆ R, (orthGraph x).IsNClique 3 D → ∀ w, D ∩ T = {w} → w = w₀) : ∀ U ⊆ R, Loc x S U → Even (U ∩ T.erase w₀).card := fun U UR l => by
  have c2 : (T.erase w₀).card = 2 := by rw [card_erase_of_mem w0, hT.card_eq]
  have full : ∀ {U : Finset V}, T.erase w₀ ⊆ U → Even (U ∩ T.erase w₀).card := fun k => by rw [inter_eq_right.2 k, c2]; exact ⟨1, rfl⟩
  have none : ∀ {U : Finset V}, U ∩ T ⊆ {w₀} → Even (U ∩ T.erase w₀).card := fun k => even_zero (eq_empty_of_forall_notMem fun v hv => by
    rw [mem_inter, mem_erase] at hv; exact hv.2.1 (mem_singleton.1 (k (mem_inter.2 ⟨hv.1, hv.2.2⟩))))
  obtain ⟨m, hm, e, le, le', -⟩ := M.inter UR TR l.rel (rel_base hT)
  have t3 := hT.card_eq
  rcases M.size UR l.rel with c | c | c | c
  · rw [card_eq_zero.1 c]; simp
  · have hU := h.three l c
    rcases (by omega : (U ∩ T).card = 3 ∨ (U ∩ T).card = 1) with k | k
    · rw [eq_of_inter (k.trans c.symm) (by omega)]; exact full (erase_subset _ _)
    · obtain ⟨w, k⟩ := card_eq_one.1 k
      exact none (by rw [k, only U UR hU w k])
  · rcases (by omega : (U ∩ T).card = 0 ∨ (U ∩ T).card = 2) with k | k
    · exact none (by rw [card_eq_zero.1 k]; simp)
    · rcases h.four l c with k' | ⟨f, p, rfl⟩
      · obtain ⟨w, wT, e1, D, hD, cD, e2⟩ := k'.meets sq c hT k
        obtain rfl := only D (hD.trans (union_subset UR TR)) cD w e2
        exact full (by rw [← e1]; exact inter_subset_left)
      · have := p.one (TR.trans RS) hT; rw [inter_comm] at this; omega
  · rw [M.full UR c]; exact full ((erase_subset _ _).trans TR)

/-- **Seven common rays without a basis**, a side that is not rigid: two common rays that meet every local boundary evenly. -/
theorem even_pair (sq : NoSquare (orthGraph x)) (r7 : R.card = 7) (h : Tame x S) (no : ∀ t ⊆ R, ¬(orthGraph x).IsNClique 3 t) : ∃ p ∈ R, ∃ q ∈ R, p ≠ q ∧ ∀ U ⊆ R, Loc x S U → Even (U ∩ {p, q}).card := by
  have full : ∀ {p q : V}, p ≠ q → ∀ {U : Finset V}, p ∈ U → q ∈ U → Even (U ∩ {p, q}).card := fun pq U a b => by rw [inter_eq_right.2 (by simp [insert_subset_iff, a, b]), card_pair pq]; exact ⟨1, rfl⟩
  have rest : ∀ {p q : V}, p ∈ R → q ∈ R → p ≠ q → (∀ U ⊆ R, Loc x S U → U.card = 4 → Even (U ∩ {p, q}).card) → ∀ U ⊆ R, Loc x S U → Even (U ∩ {p, q}).card := fun hp hq pq k U UR l => by
    rcases M.size UR l.rel with c | c | c | c
    · rw [card_eq_zero.1 c]; simp
    · exact absurd (h.three l c) (no U UR)
    · exact k U UR l c
    · rw [M.full UR c]; exact full pq hp hq
  by_cases k : ∃ U₀ ⊆ R, Loc x S U₀ ∧ U₀.card = 4
  · obtain ⟨U₀, s0, l0, c0⟩ := k
    have two : ∀ U ⊆ R, Loc x S U → U.card = 4 → (U ∩ U₀).card = 2 ∨ U = U₀ := fun U UR l c => by
      obtain ⟨m, hm, e, le, le', u, u'⟩ := M.inter UR s0 l.rel l0.rel
      rcases (by omega : (U ∩ U₀).card = 2 ∨ (U ∩ U₀).card = 4) with k | k
      exacts [Or.inl k, Or.inr (eq_of_inter (k.trans c.symm) (by omega))]
    by_cases k : ∃ f, Prism x S f ∧ quad f ⊆ R ∧ Loc x S (quad f)
    · obtain ⟨f, p, s, l⟩ := k
      have c4 := p.quad_card
      obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (by omega : 1 < (quad f).card)
      refine ⟨a, s ha, b, s hb, ab, rest (s ha) (s hb) ab fun U UR l' c => ?_⟩
      have e : U = quad f := by
        rcases p.four l' c with k | k
        · have := p.mates k
          obtain ⟨m, hm, e, le, le', u, u'⟩ := M.inter UR s l'.rel l.rel
          omega
        · exact k
      rw [e]; exact full ab ha hb
    · have geo : ∀ U ⊆ R, Loc x S U → U.card = 4 → Geo4 x S U := fun U UR l c => (h.four l c).resolve_right fun ⟨f, p, e⟩ => k ⟨f, p, e ▸ UR, e ▸ l⟩
      obtain ⟨p, hp, q, hq, pq, key⟩ := (geo U₀ s0 l0 c0).pairs (S' := S) (U' := ∅) sq c0
      refine ⟨p, s0 hp, q, s0 hq, pq, rest (s0 hp) (s0 hq) pq fun U UR l c => ?_⟩
      have i := key U (geo U UR l c) (by rcases two U UR l c with k | rfl; exacts [k.ge, by rw [inter_self, c]; norm_num])
      by_cases pU : p ∈ U
      · exact full pq pU (i.1 pU)
      · refine even_zero (eq_empty_of_forall_notMem fun v hv => ?_)
        rw [mem_inter, mem_insert, mem_singleton] at hv
        rcases hv with ⟨a, rfl | rfl⟩
        exacts [pU a, pU (i.2 a)]
  · obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (by omega : 1 < R.card)
    exact ⟨a, ha, b, hb, ab, rest ha hb ab fun U UR l c => absurd ⟨U, UR, l, c⟩ k⟩
end

theorem not_even_one {n : ℕ} (h : Even n) (k : n = 1) : False := by rw [k] at h; exact absurd h (by decide)

section
variable [Fintype V] (I : CutInputs) (c : Cut x A B)
include I c

/-- Two bases on five common rays: select the common ray on both sides. -/
theorem two_bases {T T' : Finset V} {z : V} (e : A ∩ B = T ∪ T') (hT : (orthGraph x).IsNClique 3 T) (hT' : (orthGraph x).IsNClique 3 T') (zT : z ∈ T) (zT' : z ∈ T') : False := by
  have zR : z ∈ A ∩ B := e ▸ mem_union_left _ zT
  have r := c.rays
  obtain ⟨d, hd, zd⟩ := (SelectionCode.sides_few I.searches ⟨r.1, r.2⟩ c.left).1 z (mem_inter.1 zR).1
  obtain ⟨d', hd', zd'⟩ := (SelectionCode.sides_few I.searches ⟨r.1, r.2⟩ c.right).1 z (mem_inter.1 zR).2
  refine c.glue hd hd' fun v hv => ?_
  by_cases vz : v = z
  · subst vz; exact ⟨fun _ => zd', fun _ => zd⟩
  · have a : (orthGraph x).Adj z v := by
      rw [e, mem_union] at hv
      rcases hv with hv | hv
      exacts [hT.isClique zT hv (Ne.symm vz), hT'.isClique zT' hv (Ne.symm vz)]
    exact ⟨fun k => (hd.ind z zd v k a).elim, fun k => (hd'.ind z zd' v k a).elim⟩

/-- **No side is rigid.** -/
theorem tame_five (M : Marks x (A ∩ B) g) (r5 : 5 ≤ (A ∩ B).card) (hA : Tame x A) (hB : Tame x B) : False := by
  have sq := c.sq
  by_cases k : ∃ T ⊆ A ∩ B, (orthGraph x).IsNClique 3 T
  · obtain ⟨T, TR, hT⟩ := k
    have even : ∀ {w₀}, w₀ ∈ T → (∀ D ⊆ A ∩ B, (orthGraph x).IsNClique 3 D → ∀ w, D ∩ T = {w} → w = w₀) → ∀ U ⊆ A ∩ B, Rel x U → Even (U ∩ T.erase w₀).card := fun w0 only U s h =>
      c.kill (even_base M sq inter_subset_left hA TR hT w0 only) (even_base M sq inter_subset_right hB TR hT w0 only) s h
    by_cases k : ∃ T' ⊆ A ∩ B, (orthGraph x).IsNClique 3 T' ∧ T' ≠ T
    · obtain ⟨T', TR', hT', ne⟩ := k
      have t3 := hT.card_eq; have t3' := hT'.card_eq
      have one : ∀ {D D' : Finset V}, D ⊆ A ∩ B → D' ⊆ A ∩ B → (orthGraph x).IsNClique 3 D → (orthGraph x).IsNClique 3 D' → D ≠ D' → ∃ z, D ∩ D' = {z} := fun {D D'} s s' h h' n => by
        obtain ⟨m, hm, e, le, le', -⟩ := M.inter s s' (rel_base h) (rel_base h')
        have := h.card_eq; have := h'.card_eq
        rcases (by omega : (D ∩ D').card = 3 ∨ (D ∩ D').card = 1) with k | k
        exacts [absurd (eq_of_inter (k.trans h.card_eq.symm) (by omega)) n, card_eq_one.1 k]
      obtain ⟨z, hz⟩ := one TR TR' hT hT' ne.symm
      obtain ⟨zT, zT'⟩ := mem_inter.1 (hz ▸ mem_singleton_self z : z ∈ T ∩ T')
      have u := card_union_add_card_inter T T'
      rw [hz, card_singleton] at u
      rcases (by omega : (A ∩ B).card = 5 ∨ 6 ≤ (A ∩ B).card) with r | r
      · exact two_bases I c (eq_of_subset_of_card_le (union_subset TR TR') (by omega)).symm hT hT' zT zT'
      obtain ⟨p, q, pq, e⟩ := card_eq_two.1 (by rw [card_erase_of_mem zT, t3] : (T.erase z).card = 2)
      have hp : p ∈ T.erase z := by rw [e]; simp
      have hq : q ∈ T.erase z := by rw [e]; simp
      obtain ⟨U, UR, h, k⟩ := M.line_avoid r (TR (mem_of_mem_erase hp)) (TR (mem_of_mem_erase hq)) pq
      refine not_even_one (even zT (fun D DR hD w hw => ?_) U UR h) (by rw [e]; exact k)
      by_contra wz
      obtain ⟨wD, wT⟩ := mem_inter.1 (hw ▸ mem_singleton_self w : w ∈ D ∩ T)
      have zD : z ∉ D := fun k => wz (mem_singleton.1 (hw ▸ mem_inter.2 ⟨k, zT⟩ : z ∈ ({w} : Finset V))).symm
      obtain ⟨w', hw'⟩ := one DR TR' hD hT' fun e => zD (e ▸ zT')
      obtain ⟨wD', wT'⟩ := mem_inter.1 (hw' ▸ mem_singleton_self w' : w' ∈ D ∩ T')
      have ww : w ≠ w' := fun e => wz (mem_singleton.1 (hz ▸ mem_inter.2 ⟨wT, e ▸ wT'⟩))
      exact zD (third sq hD wD wD' ww (hT.isClique wT zT wz) (hT'.isClique wT' zT' fun e => zD (e ▸ wD')))
    · push Not at k
      obtain ⟨p, hp, q, hq, pq, U, UR, h, one⟩ := M.pair_line r5 TR hT.card_eq (rel_base hT)
      obtain ⟨w, hw, wp, wq, e⟩ : ∃ w ∈ T, w ≠ p ∧ w ≠ q ∧ T.erase w = {p, q} := by
        obtain ⟨a, b, ab, ap, bp, e⟩ := split3 hT.card_eq hp
        have hq' := hq; rw [e, mem_insert, mem_insert, mem_singleton] at hq'
        rcases hq' with k | rfl | rfl
        · exact absurd k.symm pq
        · exact ⟨b, by rw [e]; simp, bp, ab.symm, by rw [e]; ext v; simp only [mem_erase, mem_insert, mem_singleton]; constructor
                                                     · rintro ⟨h, k⟩; tauto
                                                     · rintro (rfl | rfl); exacts [⟨bp.symm, by simp⟩, ⟨ab, by simp⟩]⟩
        · exact ⟨a, by rw [e]; simp, ap, ab, by rw [e]; ext v; simp only [mem_erase, mem_insert, mem_singleton]; constructor
                                                · rintro ⟨h, k⟩; tauto
                                                · rintro (rfl | rfl); exacts [⟨ap.symm, by simp⟩, ⟨ab.symm, by simp⟩]⟩
      refine not_even_one (even hw (fun D DR hD w hw => ?_) U UR h) (by rw [e]; exact one)
      rw [k D DR hD, inter_self] at hw
      have := hT.card_eq; rw [hw, card_singleton] at this; omega
  · push Not at k
    -- a side with all seven common rays as a boundary has no other
    have only : ∀ {S : Finset V}, Tame x S → (A ∩ B).card = 7 → Loc x S (A ∩ B) → ∀ U ⊆ A ∩ B, Loc x S U → ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, p ≠ q → Even (U ∩ {p, q}).card := fun {S} h r7 l U UR l' p hp q hq pq => by
      rcases M.size UR l'.rel with u | u | u | u
      · rw [card_eq_zero.1 u]; simp
      · exact absurd (h.three l' u) (k U UR)
      · have e := symm_card U (A ∩ B)
        rw [inter_eq_left.2 UR] at e
        refine absurd (h.three (l'.symm l) (by omega)) (k _ fun v hv => ?_)
        rcases mem_symmDiff.1 hv with a | a
        exacts [UR a.1, a.1]
      · rw [M.full UR u, inter_eq_right.2 (by simp [insert_subset_iff, hp, hq]), card_pair pq]; exact ⟨1, rfl⟩
    have fin : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, p ≠ q → (A ∩ B).card = 7 → (∀ U ⊆ A ∩ B, Loc x A U → Even (U ∩ {p, q}).card) → (∀ U ⊆ A ∩ B, Loc x B U → Even (U ∩ {p, q}).card) → False := fun p hp q hq pq r7 h1 h2 => by
      obtain ⟨U, UR, h, one⟩ := M.line_avoid (by omega) hp hq pq
      exact not_even_one (c.kill h1 h2 UR h) one
    by_cases r7 : (A ∩ B).card = 7 ∧ (Loc x A (A ∩ B) ∨ Loc x B (A ∩ B))
    · obtain ⟨r7, l | l⟩ := r7
      · obtain ⟨p, hp, q, hq, pq, h2⟩ := even_pair M sq r7 hB k
        exact fin p hp q hq pq r7 (fun U UR l' => only hA r7 l U UR l' p hp q hq pq) h2
      · obtain ⟨p, hp, q, hq, pq, h2⟩ := even_pair M sq r7 hA k
        exact fin p hp q hq pq r7 h2 fun U UR l' => only hB r7 l U UR l' p hp q hq pq
    · have all : ∀ {S : Finset V}, (S = A ∨ S = B) → Tame x S → ∀ U ⊆ A ∩ B, Loc x S U → Even (U ∩ (A ∩ B)).card := fun {S} hS h U UR l => by
        rw [inter_eq_left.2 UR]
        rcases M.size UR l.rel with u | u | u | u
        · rw [u]; decide
        · exact absurd (h.three l u) (k U UR)
        · rw [u]; decide
        · have e := M.full UR u
          refine absurd ⟨e ▸ u, ?_⟩ r7
          rw [e] at l
          rcases hS with rfl | rfl
          exacts [Or.inl l, Or.inr l]
      obtain ⟨U, UR, u, h⟩ := M.line r5
      have := c.kill (all (Or.inl rfl) hA) (all (Or.inr rfl) hB) UR h
      rw [inter_eq_left.2 UR, u] at this; exact absurd this (by decide)
end
end TwoColumns
