import TwoColumns.Few

/-!
# Five to seven common rays and a rigid side (057zzbi, section 4)

READ THIS.  `rigid_five`: impossible.
-/

open scoped InnerProductSpace
open TriangleRules Finset Classical
open SevenAndThree (RealRays NoSquare noSquare third same)
open ParityBlocks
open SelectionCode (Sides SideCol)

namespace TwoColumns

variable {V : Type} {x : V → E} {A B S R : Finset V} {g : V → F3}

theorem bits_get {n : ℕ} {p : List ℕ} {c : ℕ} {b : List Bool} (h : bits p c = b) (i : ℕ) (hi : p[i]? = some n) : b[i]? = some (c.testBit n) := by
  rw [← h, bits, List.getElem?_map, hi]; rfl

/-- The number of rays of three that are in a set, as a parity. -/
theorem parity3 {a b c : V} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (d : Set V) : (({a, b, c} : Finset V).filter (· ∈ d)).card % 2 = 1 ↔ (decide (a ∈ d) ^^ decide (b ∈ d) ^^ decide (c ∈ d)) = true := by
  rw [filter_insert, filter_insert, filter_singleton]
  by_cases h1 : a ∈ d <;> by_cases h2 : b ∈ d <;> by_cases h3 : c ∈ d <;> simp [h1, h2, h3, ab, ac, bc]

section
variable {f : Fin 18 → V} (h : Rigid x S f)
include h
theorem Rigid.ends_eq3 : ends f = {f 1, f 2, f 17} := by rw [ends, ends3]; simp [image_insert]
theorem Rigid.parity (d : Set V) : ((ends f).filter (· ∈ d)).card % 2 = (ends f).card % 2 ↔ (decide (f 1 ∈ d) ^^ decide (f 2 ∈ d) ^^ decide (f 17 ∈ d)) = true := by
  rw [h.ends_card, h.ends_eq3]; exact parity3 (h.inj.ne (by decide)) (h.inj.ne (by decide)) (h.inj.ne (by decide)) d
end

section
variable [Fintype V] (I : CutInputs) (c : Cut x A B) {f : Fin 18 → V} (h : Rigid x A f)
include I c h

/-- **Five marks, the terminals and a basis**: the twelve colourings give every string. -/
theorem rigid_base {T : Finset V} (e : A ∩ B = ends f ∪ T) (hT : (orthGraph x).IsNClique 3 T) (i : (T ∩ ends f).Nonempty) : False := by
  have TR : T ⊆ A ∩ B := e ▸ subset_union_right
  have PR : ends f ⊆ A ∩ B := e ▸ subset_union_left
  obtain ⟨d, hd, p⟩ := odd_col I c.rays c.right (PR.trans inter_subset_right)
  rw [h.parity] at p
  obtain ⟨r, hr, rfl⟩ := h.base (TR.trans inter_subset_left) hT
  obtain ⟨t, ht, rfl⟩ := mem_fam.1 hr
  rw [ends, ← image_inter _ _ h.inj, image_nonempty] at i
  obtain ⟨k, hk, e3⟩ := ends_bases t ht i
  have k1 := list_bases
  obtain ⟨n1, n2, n3, n4⟩ := k1 k hk
  have Te : t.toFinset.image f = {f k.1, f k.2.1, f k.2.2} := by rw [e3]; simp [image_insert]
  rw [Te] at hT TR
  have a1 : (orthGraph x).Adj (f k.1) (f k.2.1) := hT.isClique (by simp) (by simp) (h.inj.ne n1)
  have a2 : (orthGraph x).Adj (f k.1) (f k.2.2) := hT.isClique (by simp) (by simp) (h.inj.ne n2)
  have a3 : (orthGraph x).Adj (f k.2.1) (f k.2.2) := hT.isClique (by simp) (by simp) (h.inj.ne n3)
  have v1 : (if k.1 = 1 then decide (f 1 ∈ d) else if k.1 = 2 then decide (f 2 ∈ d) else decide (f 17 ∈ d)) = decide (f k.1 ∈ d) := by
    rcases n4 with k | k | k <;> rw [k] <;> simp
  have one : [if k.1 = 1 then decide (f 1 ∈ d) else if k.1 = 2 then decide (f 2 ∈ d) else decide (f 17 ∈ d), decide (f k.2.1 ∈ d), decide (f k.2.2 ∈ d)].count true = 1 := by
    rw [v1]
    obtain ⟨v, hv, vd⟩ := hit_base hd (TR.trans inter_subset_right) hT
    have h1 : f k.1 ∈ d → f k.2.1 ∉ d := fun a b => hd.ind _ a _ b a1
    have h2 : f k.1 ∈ d → f k.2.2 ∉ d := fun a b => hd.ind _ a _ b a2
    have h3 : f k.2.1 ∈ d → f k.2.2 ∉ d := fun a b => hd.ind _ a _ b a3
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · simp [vd, h1 vd, h2 vd]
    · have n : f k.1 ∉ d := fun a => h1 a vd
      simp [vd, h3 vd, n]
    · have n : f k.1 ∉ d := fun a => h2 a vd
      have n' : f k.2.1 ∉ d := fun a => h3 a vd
      simp [vd, n, n']
  obtain ⟨m, hm, b⟩ := odd_T k hk _ _ _ _ _ p one
  refine c.glue (h.col hm) hd fun v hv => ?_
  rw [e, h.ends_eq3, Te] at hv
  have g0 := bits_get b 0 rfl; have g1 := bits_get b 1 rfl; have g2 := bits_get b 2 rfl; have g3 := bits_get b 3 rfl; have g4 := bits_get b 4 rfl
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g0 g1 g2 g3 g4
  have fin : ∀ {i : Fin 18}, decide (f i ∈ d) = m.testBit i.1 → (f i ∈ put f m ↔ f i ∈ d) := fun {i} k => by rw [mem_put h.inj, ← k, decide_eq_true_eq]
  have f0 := fin (i := 1) g0; have f1 := fin (i := 2) g1; have f2 := fin (i := 17) g2; have f3 := fin g3; have f4 := fin g4
  simp only [mem_union, mem_insert, mem_singleton] at hv
  rcases hv with (rfl | rfl | rfl) | rfl | rfl | rfl
  · exact f0
  · exact f1
  · exact f2
  · rcases n4 with k | k | k <;> rw [k]
    exacts [f0, f1, f2]
  · exact f3
  · exact f4

set_option maxHeartbeats 1000000 in
/-- **Five marks, the terminals and the four rays of a prism on the other side.** -/
theorem rigid_quad {f' : Fin 17 → V} (h' : Prism x B f') (e : A ∩ B = ends f ∪ quad f') (i : (quad f' ∩ ends f).card = 2) : False := by
  have QR : quad f' ⊆ A ∩ B := e ▸ subset_union_right
  have PR : ends f ⊆ A ∩ B := e ▸ subset_union_left
  have uc := card_union_add_card_inter (quad f') (ends f)
  have q4 := h'.quad_card; have p3 := h.ends_card
  -- the terminal outside the four rays
  have c1 : (ends f \ quad f').card = 1 := by have := card_sdiff_add_card_inter (ends f) (quad f'); rw [inter_comm] at this; omega
  obtain ⟨z, hz⟩ := card_eq_one.1 c1
  obtain ⟨zP, zQ⟩ := mem_sdiff.1 (hz ▸ mem_singleton_self z : z ∈ ends f \ quad f')
  have inQ : ∀ v ∈ ends f, v ≠ z → v ∈ quad f' := fun v hv n => by by_contra k; exact n (mem_singleton.1 (hz ▸ mem_sdiff.2 ⟨hv, k⟩))
  obtain ⟨k, hk, hke⟩ : ∃ k ∈ [((1 : Fin 18), (2 : Fin 18), (17 : Fin 18)), (1, 17, 2), (2, 17, 1)], f k.2.2 = z := by
    rw [h.ends_eq3] at zP; simp only [mem_insert, mem_singleton] at zP
    rcases zP with rfl | rfl | rfl
    exacts [⟨(2, 17, 1), by simp, rfl⟩, ⟨(1, 17, 2), by simp, rfl⟩, ⟨(1, 2, 17), by simp, rfl⟩]
  have k1 := list_ends
  obtain ⟨n1, n2, n3, e3⟩ := k1 k hk
  have Pe : ends f = {f k.1, f k.2.1, f k.2.2} := by rw [ends, e3]; simp [image_insert]
  have q1 := inQ (f k.1) (by rw [Pe]; simp) (by rw [← hke]; exact h.inj.ne n2)
  have q2 := inQ (f k.2.1) (by rw [Pe]; simp) (by rw [← hke]; exact h.inj.ne n3)
  -- the two other marks
  have c2 : (quad f' \ ends f).card = 2 := by have := card_sdiff_add_card_inter (quad f') (ends f); omega
  obtain ⟨y, y', yy, hy⟩ := card_eq_two.1 c2
  obtain ⟨yQ, yP⟩ := mem_sdiff.1 (by rw [hy]; simp : y ∈ quad f' \ ends f); obtain ⟨yQ', yP'⟩ := mem_sdiff.1 (by rw [hy]; simp : y' ∈ quad f' \ ends f)
  have inA : ∀ v ∈ quad f', ∃ i, f i = v := fun v hv => by have := (mem_inter.1 (QR hv)).1; rw [h.img] at this; simpa using this
  obtain ⟨u, rfl⟩ := inA y yQ; obtain ⟨u', rfl⟩ := inA y' yQ'
  have uP : u ∉ ends3 := fun k => yP (mem_image_of_mem f k)
  have uP' : u' ∉ ends3 := fun k => yP' (mem_image_of_mem f k)
  have uu : u ≠ u' := fun k => yy (by rw [k])
  have four : ∀ v ∈ quad f', ∃ a : Fin 4, f' (a.castLE (by decide)) = v := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    have : ∀ i ∈ ({0, 1, 2, 3} : Finset (Fin 17)), ∃ a : Fin 4, a.castLE (by decide) = i := by decide
    obtain ⟨a, rfl⟩ := this i hi; exact ⟨a, rfl⟩
  obtain ⟨a1, e1⟩ := four _ q1; obtain ⟨a2, e2⟩ := four _ q2; obtain ⟨a3, e3'⟩ := four _ yQ; obtain ⟨a4, e4⟩ := four _ yQ'
  have ne : ∀ {a b : Fin 4} {i j : Fin 18}, f' (a.castLE (by decide)) = f i → f' (b.castLE (by decide)) = f j → i ≠ j → a ≠ b := fun h1 h2 n k => n (h.inj (by rw [← h1, ← h2, k]))
  have kP : k.1 ∈ ends3 ∧ k.2.1 ∈ ends3 := by rw [e3]; simp
  have nu : ∀ {i j : Fin 18}, i ∈ ends3 → j ∉ ends3 → i ≠ j := fun a b k => b (k ▸ a)
  have near_eq : ∀ {a b : Fin 17} {i j : Fin 18}, f' a = f i → f' b = f j → near eleven i j = near10 (spec x f') a b := fun {a b i j} h1 h2 => by
    rw [Bool.eq_iff_iff, ← h.adj, ← h'.adj, h1, h2]
  have mA := mem_listA k hk u u' uP uP' uu
  have glue : ∀ m ∈ cs11, ∀ m' ∈ cs10 (spec x f'), m.testBit k.1.1 = m'.testBit a1.1 → m.testBit k.2.1.1 = m'.testBit a2.1 → m.testBit u.1 = m'.testBit a3.1 → m.testBit u'.1 = m'.testBit a4.1 →
      (f k.2.2 ∈ put f m ↔ f k.2.2 ∈ put f' m') → False := fun m hm m' hm' b1 b2 b3 b4 b5 => by
    have fin : ∀ {i : Fin 18} {a : Fin 4}, f' (a.castLE (by decide)) = f i → m.testBit i.1 = m'.testBit a.1 → (f i ∈ put f m ↔ f i ∈ put f' m') := fun {i a} k b => by
      rw [mem_put h.inj, b, ← k, mem_put h'.inj]; rfl
    have g1 := fin e1 b1; have g2 := fin e2 b2; have g3 := fin e3' b3; have g4 := fin e4 b4
    refine c.glue (h.col hm) (h'.col hm') fun v hv => ?_
    rw [e, mem_union] at hv
    have : v ∈ ends f ∨ v ∈ quad f' \ ends f := by by_cases k : v ∈ ends f; exacts [Or.inl k, Or.inr (mem_sdiff.2 ⟨hv.resolve_left k, k⟩)]
    rw [hy, Pe] at this; simp only [mem_insert, mem_singleton] at this
    rcases this with (rfl | rfl | rfl) | rfl | rfl
    exacts [g1, g2, b5, g3, g4]
  have len : ∀ (a b c d e : ℕ) (a' b' c' d' e' : ℕ), [a, b, c, d, e].length = [a', b', c', d', e'].length := fun _ _ _ _ _ _ _ _ _ _ => rfl
  have A1 := ne e1 e2 n1; have A2 := ne e1 e3' (nu kP.1 uP); have A3 := ne e1 e4 (nu kP.1 uP'); have A4 := ne e2 e3' (nu kP.2 uP); have A5 := ne e2 e4 (nu kP.2 uP'); have A6 := ne e3' e4 uu
  have ang_eq : ang (near eleven) k.1 k.2.1 u u' = ang (near10 (spec x f')) (a1.castLE (by decide)) (a2.castLE (by decide)) (a3.castLE (by decide)) (a4.castLE (by decide)) := by
    simp only [ang, near_eq e1 e2, near_eq e1 e3', near_eq e1 e4, near_eq e2 e3', near_eq e2 e4, near_eq e3' e4]
  by_cases w : ∃ j, f' j = f k.2.2
  · obtain ⟨j, hj⟩ := w
    have j4 : ∀ i ∈ (some j : Option (Fin 17)), 4 ≤ i.1 := fun i hi => by
      obtain rfl : j = i := by simpa using hi
      by_contra lt
      have : ∀ j : Fin 17, ¬4 ≤ j.1 → j ∈ ({0, 1, 2, 3} : Finset (Fin 17)) := by decide
      exact zQ (hke ▸ hj ▸ mem_image_of_mem f' (this j lt))
    have mB := mem_listB (spec x f') a1 a2 a3 a4 A1 A2 A3 A4 A5 A6 (some j) j4
    have l := lists_meet _ mA _ mB (congrArg num ang_eq) (Or.inr (congrArg num (by simp only [ang5, near_eq e1 hj, near_eq e2 hj, near_eq e3' hj, near_eq e4 hj])))
    obtain ⟨m, hm, m', hm', b⟩ := common_str (len ..) l
    simp only [bits, List.map_cons, List.map_nil, List.cons.injEq, and_true] at b
    obtain ⟨b1, b2, b3, b4, b5⟩ := b
    exact glue m hm m' hm' b1 b2 b3 b4 (by rw [mem_put h.inj, b5, ← hj, mem_put h'.inj])
  · have mB := mem_listB (spec x f') a1 a2 a3 a4 A1 A2 A3 A4 A5 A6 none (by simp)
    have l := lists_meet _ mA _ mB (congrArg num ang_eq) (Or.inl rfl)
    obtain ⟨m, hm, m', hm', b⟩ := common_str (len ..) l
    simp only [bits, List.map_cons, List.map_nil, List.cons.injEq, and_true] at b
    obtain ⟨b1, b2, b3, b4, b5⟩ := b
    have z20 : ∀ s, ∀ m ∈ cs10 s, m.testBit 20 = false := by decide +kernel
    refine glue m hm m' hm' b1 b2 b3 b4 ?_
    rw [mem_put h.inj, b5, z20 _ m' hm']
    exact ⟨fun k => (by cases k), fun ⟨j, hj, _⟩ => absurd ⟨j, hj⟩ w⟩

/-- **A rigid side.** -/
theorem rigid_five (L : PairLists) (M' : PrismLists) (M : Marks x (A ∩ B) g) (r5 : 5 ≤ (A ∩ B).card) : False := by
  have PR := c.ends_marked h
  have p3 := h.ends_card
  have lP := h.ends_loc.rel
  have far : ¬(orthGraph x).IsNClique 3 (ends f) := fun k => by
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (by omega : 1 < (ends f).card)
    exact h.ends_far a ha b hb (k.isClique ha hb ab)
  have kB := kinds L M' c.rays c.right
  have three : ∀ {S : Finset V}, S = A ∨ S = B → ∀ U ⊆ A ∩ B, Loc x S U → U.card = 3 → (orthGraph x).IsNClique 3 U ∨ U = ends f := by
    rintro S (rfl | rfl) U UR l u
    · exact h.three l u
    · rcases kB with k | ⟨f', k⟩ | k
      · exact Or.inl ((show Tame x S from Or.inl k).three l u)
      · exact (k.three l u).imp_right fun e => e.trans (h.ends_eq k ((c.symm.ends_marked k).trans inter_subset_right))
      · exact Or.inl ((show Tame x S from Or.inr k).three l u)
  have geo : ∀ {S U : Finset V}, U ⊆ A ∩ B → Rel x U → U.card = 4 → Geo4 x S U → U ∩ ends f = ∅ := fun {S U} UR l u k => by
    obtain ⟨m, hm, e, le, le', -⟩ := M.inter UR PR l lP
    refine card_eq_zero.1 ?_
    by_contra n
    obtain ⟨z, z1, -⟩ := k.centre
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (by omega : 1 < (U ∩ ends f).card)
    obtain ⟨v, vU, vP⟩ : ∃ v ∈ U, v ∉ ends f := by by_contra k; push Not at k; rw [inter_eq_left.2 k] at e; omega
    rw [mem_inter] at ha hb
    exact h.plane c.rays ha.2 hb.2 ab (mem_inter.1 (UR vU)).1 (fun e => vP (e ▸ ha.2)) (fun e => vP (e ▸ hb.2)) (z1 a ha.1) (z1 b hb.1) (z1 v vU)
  have sub : ∀ {t U : Finset V}, U ⊆ A ∩ B → U = symmDiff (ends f) t → t ⊆ A ∩ B := fun {t U} UR e v hv => by
    by_cases k : v ∈ ends f
    exacts [PR k, UR (e ▸ mem_symmDiff.2 (Or.inr ⟨hv, k⟩))]
  have four : ∀ {S : Finset V}, S = A ∨ S = B → ∀ U ⊆ A ∩ B, Loc x S U → U.card = 4 → U ∩ ends f = ∅ ∨ (∃ t ⊆ A ∩ B, (orthGraph x).IsNClique 3 t ∧ U = symmDiff (ends f) t) ∨ ∃ f', Prism x B f' ∧ U = quad f' := by
    rintro S (rfl | rfl) U UR l u
    · rcases h.four l u with k | ⟨t, -, k, -, e⟩
      exacts [Or.inl (geo UR l.rel u k), Or.inr (Or.inl ⟨t, sub UR e, k, e⟩)]
    · rcases kB with k | ⟨f', k⟩ | k
      · exact ((show Tame x S from Or.inl k).four l u).imp (geo UR l.rel u) Or.inr
      · rcases k.four l u with k' | ⟨t, -, k', -, e⟩
        · exact Or.inl (geo UR l.rel u k')
        · rw [h.ends_eq k ((c.symm.ends_marked k).trans inter_subset_right)] at e
          exact Or.inr (Or.inl ⟨t, sub UR e, k', e⟩)
      · exact ((show Tame x S from Or.inr k).four l u).imp (geo UR l.rel u) Or.inr
  have meet : ∀ t ⊆ A ∩ B, (orthGraph x).IsNClique 3 t → (t ∩ ends f).card = 1 := fun t tR ht => by
    obtain ⟨m, hm, e, le, le', -⟩ := M.inter tR PR (rel_base ht) lP
    have := ht.card_eq
    rcases (by omega : (t ∩ ends f).card = 3 ∨ (t ∩ ends f).card = 1) with k | k
    exacts [absurd (eq_of_inter (k.trans ht.card_eq.symm) (by omega) ▸ ht) far, k]
  have full : ∀ {N U : Finset V}, N.card = 2 → N ⊆ U → Even (U ∩ N).card := fun n k => by rw [inter_eq_right.2 k, n]; exact ⟨1, rfl⟩
  by_cases k : ∃ T ⊆ A ∩ B, (orthGraph x).IsNClique 3 T
  · obtain ⟨T, TR, hT⟩ := k
    have t3 := hT.card_eq
    have tP := meet T TR hT
    have uniq : ∀ D ⊆ A ∩ B, (orthGraph x).IsNClique 3 D → D = T := fun D DR hD => by
      obtain ⟨m, hm, e, le, le', -⟩ := M.inter DR TR (rel_base hD) (rel_base hT)
      have := hD.card_eq
      exact h.apart (DR.trans inter_subset_left) hD (TR.trans inter_subset_left) hT (card_pos.1 (by rw [meet D DR hD]; norm_num)) (card_pos.1 (by rw [tP]; norm_num)) (card_pos.1 (by omega))
    have u := card_union_add_card_inter (ends f) T
    rw [inter_comm, tP] at u
    rcases (by omega : (A ∩ B).card = 5 ∨ 6 ≤ (A ∩ B).card) with r | r
    · exact rigid_base I c h (eq_of_subset_of_card_le (union_subset PR TR) (by omega)).symm hT (card_pos.1 (by omega))
    obtain ⟨p, hp⟩ := card_eq_one.1 tP
    obtain ⟨pT, pP⟩ := mem_inter.1 (hp ▸ mem_singleton_self p : p ∈ T ∩ ends f)
    have n2 : ((ends f).erase p).card = 2 := by rw [card_erase_of_mem pP]; omega
    have off : ∀ v ∈ T, v ∉ (ends f).erase p := fun v hv k => (mem_erase.1 k).1 (mem_singleton.1 (hp ▸ mem_inter.2 ⟨hv, (mem_erase.1 k).2⟩))
    have all : ∀ {S : Finset V}, S = A ∨ S = B → ∀ U ⊆ A ∩ B, Loc x S U → Even (U ∩ (ends f).erase p).card := fun {S} hS U UR l => by
      rcases M.size UR l.rel with w | w | w | w
      · rw [card_eq_zero.1 w]; simp
      · rcases three hS U UR l w with k | rfl
        · rw [uniq U UR k]; exact even_zero (eq_empty_of_forall_notMem fun v hv => off v (mem_inter.1 hv).1 (mem_inter.1 hv).2)
        · exact full n2 (erase_subset _ _)
      · rcases four hS U UR l w with k | ⟨t, tR, ht, e⟩ | ⟨f', k, rfl⟩
        · exact even_zero (subset_empty.1 (k ▸ inter_subset_inter_left (erase_subset _ _)))
        · rw [uniq t tR ht] at e
          exact full n2 fun v hv => e ▸ mem_symmDiff.2 (Or.inl ⟨mem_of_mem_erase hv, fun k => off v k hv⟩)
        · have o := k.one (TR.trans inter_subset_right) hT
          obtain ⟨m, hm, e, le, le', -⟩ := M.inter UR TR l.rel (rel_base hT)
          have z : quad f' ∩ T = ∅ := card_eq_zero.1 (by rw [inter_comm] at o; omega)
          have pU : p ∉ quad f' := fun k => notMem_empty p (z ▸ mem_inter.2 ⟨k, pT⟩)
          obtain ⟨m', hm', e', le1, le2, -⟩ := M.inter UR PR l.rel lP
          have : quad f' ∩ (ends f).erase p = quad f' ∩ ends f := by ext v; simp only [mem_inter, mem_erase]; exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, fun e => pU (e ▸ k.1), k.2⟩⟩
          rw [this, Nat.even_iff]; omega
      · rw [M.full UR w]; exact full n2 ((erase_subset _ _).trans PR)
    obtain ⟨a, b, ab, e⟩ := card_eq_two.1 n2
    have ha : a ∈ (ends f).erase p := by rw [e]; simp
    have hb : b ∈ (ends f).erase p := by rw [e]; simp
    obtain ⟨U, UR, l, one⟩ := M.line_avoid r (PR (mem_of_mem_erase ha)) (PR (mem_of_mem_erase hb)) ab
    exact not_even_one (c.kill (all (Or.inl rfl)) (all (Or.inr rfl)) UR l) (by rw [e]; exact one)
  · push Not at k
    have gen : ∀ {N : Finset V}, N ⊆ ends f → N.card = 2 → (∀ f', Prism x B f' → quad f' ⊆ A ∩ B → Rel x (quad f') → Even (quad f' ∩ N).card) → ∀ S : Finset V, S = A ∨ S = B → ∀ U ⊆ A ∩ B, Loc x S U → Even (U ∩ N).card :=
      fun {N} NP n2 q S hS U UR l => by
        rcases M.size UR l.rel with w | w | w | w
        · rw [card_eq_zero.1 w]; simp
        · rcases three hS U UR l w with k' | rfl
          exacts [absurd k' (k U UR), full n2 NP]
        · rcases four hS U UR l w with k' | ⟨t, tR, ht, e⟩ | ⟨f', k', rfl⟩
          · exact even_zero (subset_empty.1 (k' ▸ inter_subset_inter_left NP))
          · exact absurd ht (k t tR)
          · exact q f' k' UR l.rel
        · rw [M.full UR w]; exact full n2 (NP.trans PR)
    have sizes : ∀ f', Prism x B f' → quad f' ⊆ A ∩ B → Rel x (quad f') → (quad f' ∩ ends f).card = 0 ∨ (quad f' ∩ ends f).card = 2 := fun f' k' s l => by
      obtain ⟨m, hm, e, le, le', -⟩ := M.inter s PR l lP
      have := k'.quad_card; omega
    by_cases q : ∃ f', Prism x B f' ∧ quad f' ⊆ A ∩ B ∧ (quad f' ∩ ends f).card = 2
    · obtain ⟨f', k', s, i⟩ := q
      have u := card_union_add_card_inter (quad f') (ends f)
      have q4 := k'.quad_card
      rcases (by omega : (A ∩ B).card = 5 ∨ 6 ≤ (A ∩ B).card) with r | r
      · exact rigid_quad I c h k' (eq_of_subset_of_card_le (union_subset PR s) (by rw [union_comm]; omega)).symm i
      have all := gen (N := quad f' ∩ ends f) inter_subset_right i fun f'' k'' _ _ => by rw [k''.quad_eq k']; exact full i inter_subset_left
      obtain ⟨a, b, ab, e⟩ := card_eq_two.1 i
      have ha : a ∈ quad f' ∩ ends f := by rw [e]; simp
      have hb : b ∈ quad f' ∩ ends f := by rw [e]; simp
      obtain ⟨U, UR, l, one⟩ := M.line_avoid r (s (mem_inter.1 ha).1) (s (mem_inter.1 hb).1) ab
      exact not_even_one (c.kill (all _ (Or.inl rfl)) (all _ (Or.inr rfl)) UR l) (by rw [e]; exact one)
    · obtain ⟨a, ha, b, hb, ab, U, UR, l, one⟩ := M.pair_line r5 PR p3 lP
      have N : ({a, b} : Finset V) ⊆ ends f := by simp [insert_subset_iff, ha, hb]
      have all := gen N (card_pair ab) fun f' k' s l => by
        rcases sizes f' k' s l with z | z
        · exact even_zero (subset_empty.1 (card_eq_zero.1 z ▸ inter_subset_inter_left N))
        · exact absurd ⟨f', k', s, z⟩ q
      exact not_even_one (c.kill (all _ (Or.inl rfl)) (all _ (Or.inr rfl)) UR l) one
end
end TwoColumns
