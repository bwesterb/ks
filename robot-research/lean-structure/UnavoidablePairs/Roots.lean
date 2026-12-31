import UnavoidablePairs.Extend
import UnavoidablePairs.Facts

/-!
# Which case trees are needed

If there are two triangles of outsiders, they can be numbered such that one of six trees applies: two triangles (disjoint or joined) and no other;
or three triangles, `star` (`0 1 2`, `0 3 4`, `0 5 6`), `path` (`0 1 2`, `0 3 4`, `1 5 6`), `split` (`0 1 2`, `0 3 4`, `5 6 7`), `three` (disjoint).
-/

open Classical TriangleRules EightOutsiders

namespace UnavoidablePairs

variable {V : Type} {G : SimpleGraph V} {Q : Set V}

/-- A numbering with an end of a case tree. -/
def Out (G : SimpleGraph V) (Q : Set V) (h : ℕ) (goal : ℕ → ℕ → ℕ → List ℕ → Bool) : Prop :=
  ∃ e : ↥Qᶜ → ℕ, Function.Injective e ∧ (∀ u, e u < h) ∧ (∀ i < h, ∃ u, e u = i) ∧ ∃ T0 A N M SL,
    Sem h T0 (push e (oadj G Q)) (push e (mrel G Q)) ∧ State (push e (oadj G Q)) (push e (mrel G Q)) A N M SL ∧ goal A N M SL = true

/-- The table of a list of pairs. -/
def tl (l : List (ℕ × ℕ)) : ℕ := l.foldl (fun A p => add A p.1 p.2) 0

lemma tab_list {r : ℕ → ℕ → Prop} (hs : ∀ i j, r i j → r j i) (l : List (ℕ × ℕ)) {A : ℕ} (hA : tl l = A)
    (h : ∀ p ∈ l, p.1 < 16 ∧ p.2 < 16 ∧ r p.1 p.2) : Tab r A := by
  subst hA
  have key : ∀ (l : List (ℕ × ℕ)) (A : ℕ), Tab r A → (∀ p ∈ l, p.1 < 16 ∧ p.2 < 16 ∧ r p.1 p.2) → Tab r (l.foldl (fun A p => add A p.1 p.2) A) := by
    intro l
    induction l with
    | nil => intro A h _; exact h
    | cons p l ih =>
      intro A hA h
      have hp := h p List.mem_cons_self
      exact ih _ (hA.add hs hp.1 hp.2.1 hp.2.2) fun q hq => h q (List.mem_cons_of_mem _ hq)
  exact key l 0 tab_zero h

lemma known_none {r : ℕ → ℕ → Prop} {M : ℕ} : Known r M 0 := by intro i j h; simp at h

lemma rr {A B C : Prop} : (A ∨ B ∨ C) ↔ (B ∨ C ∨ A) := by tauto
lemma rs {A B C : Prop} : (A ∨ B ∨ C) ↔ (A ∨ C ∨ B) := by tauto
lemma ss {A B C : Prop} : (A ∨ B ∨ C) ↔ (B ∨ A ∨ C) := by tauto
lemma rv {A B C : Prop} : (A ∨ B ∨ C) ↔ (C ∨ B ∨ A) := by tauto
lemma out3 {α : Type} {s a b c : α} (h : s = a ∨ s = b ∨ s = c) (hd : s ≠ a ∧ s ≠ b ∧ s ≠ c) : False := h.elim hd.1 fun h => h.elim hd.2.1 hd.2.2

lemma not_all {α : Type} {p r : α → α → α → Prop} (h : ¬∀ u v w, p u v w → r u v w) : ∃ u v w, p u v w ∧ ¬r u v w := by
  by_contra hc
  exact h fun u v w a => by_contra fun b => hc ⟨u, v, w, a, b⟩

section
variable [Fintype ↥Qᶜ]

theorem out_root (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (hP : Peeled G Q) {h : ℕ} (hc : Fintype.card ↥Qᶜ = h) (h9 : h ≤ 9) {vs : List ℕ}
    (hv : ∀ i, i ∈ vs ↔ i < h) {goal : ℕ → ℕ → ℕ → List ℕ → Bool} (l : List ↥Qᶜ) (hl : l.Nodup) {T0 N0 A M U : ℕ}
    (hs : Settled T0 N0 vs goal (leaves T0 vs h 0 A M U))
    (h0 : ∀ e : ↥Qᶜ → ℕ, Function.Injective e → (∀ u, e u < h) → (∀ i (hi : i < l.length), e l[i] = i) →
      (∀ u v w, Tri G Q u v w → bit T0 (e u) (e v) = true) ∧ Tab (push e (oadj G Q)) A ∧ Tab (fun i j => ¬push e (oadj G Q) i j) N0 ∧
        Tab (push e (mrel G Q)) M ∧ Known (push e (mrel G Q)) M U) : Out G Q h goal := by
  obtain ⟨e, he, hlt, hel⟩ := numbering hc.le l hl
  have hsurj : ∀ i < h, ∃ u, e u = i := by
    intro i hi
    have hb : Function.Bijective (fun u => (⟨e u, hlt u⟩ : Fin h)) := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun u v huv => he (congrArg Fin.val huv), by rw [hc, Fintype.card_fin]⟩
    obtain ⟨u, hu⟩ := hb.2 ⟨i, hi⟩
    exact ⟨u, congrArg Fin.val hu⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h0 e he hlt hel
  have H := sem_of_peeled h4 h1 hP he h9 hlt hsurj a1
  obtain ⟨A', N', M', SL, hS, hg⟩ := root_sound H hv a2 a3 a4 a5 hs
  exact ⟨e, he, hlt, hsurj, T0, A', N', M', SL, H, hS, hg⟩

omit [Fintype ↥Qᶜ] in
/-- Two triangles with two common vertices are equal. -/
lemma closed3 (h4 : NoFourCycle G) {a b c x y w : ↥Qᶜ} (h : Tri G Q a b c) (h' : Tri G Q x y w) (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) :
    w = a ∨ w = b ∨ w = c := by
  have hne := h'.1.ne
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact .inr (.inr (share h4 h h').symm)
  · exact .inr (.inl (share h4 h.rot.rot.swap h').symm)
  · exact .inr (.inr (share h4 h.swap h').symm)
  · exact absurd rfl hne
  · exact .inl (share h4 h.rot h').symm
  · exact .inr (.inl (share h4 h.rot.rot h').symm)
  · exact .inl (share h4 h.rot.swap h').symm
  · exact absurd rfl hne

/-- All pairs below nine may lie on triangles. -/
def allPairs : ℕ := 22300745198530623141535718272648361505980415

lemma allPairs_bit {h : ℕ} (h9 : h ≤ 9) {i j : ℕ} (hi : i < h) (hj : j < h) : bit allPairs i j = true := by
  have : ∀ i < 9, ∀ j < 9, bit allPairs i j = true := by decide
  exact this i (by omega) j (by omega)

omit [Fintype ↥Qᶜ] in
lemma psymm {e : ↥Qᶜ → ℕ} : ∀ i j, push e (oadj G Q) i j → push e (oadj G Q) j i := by
  rintro _ _ ⟨u, w, rfl, rfl, h⟩; exact ⟨w, u, rfl, rfl, SimpleGraph.Adj.symm h⟩

omit [Fintype ↥Qᶜ] in
lemma msymm {e : ↥Qᶜ → ℕ} : ∀ i j, push e (mrel G Q) i j → push e (mrel G Q) j i := by
  rintro _ _ ⟨u, w, rfl, rfl, h⟩; exact ⟨w, u, rfl, rfl, mrel_symm h⟩

variable (h4 : NoFourCycle G) (h1 : OneNeighbour G Q) (hP : Peeled G Q) {h : ℕ} (hc : Fintype.card ↥Qᶜ = h) (h9 : h ≤ 9) {vs : List ℕ}
  (hv : ∀ i, i ∈ vs ↔ i < h) {goal : ℕ → ℕ → ℕ → List ℕ → Bool}
include h4 h1 hP hc h9 hv

set_option maxHeartbeats 2000000 in
/-- The trees for two triangles or more. -/
theorem two_triangles
    (sD : Settled 29014957554024860342353926 0 vs goal (leaves 29014957554024860342353926 vs h 0 29014957554024860342353926 0 0))
    (sJ : Settled 166025481750875275294 0 vs goal (leaves 166025481750875275294 vs h 0 166025481750875275294 0 0))
    (sS : 7 ≤ h → Settled allPairs 0 vs goal (leaves allPairs vs h 0 2614607943315023573234181537918 0 0))
    (sP : 7 ≤ h → Settled allPairs 0 vs goal (leaves allPairs vs h 0 2693837314755107525456906485790 0 0))
    (sX : 8 ≤ h → Settled allPairs 0 vs goal (leaves allPairs vs h 0 498473175157459658024433167056044062 0 0))
    (sT : 9 ≤ h → Settled allPairs 21438100656683399206824539617849259852080 vs goal
      (leaves allPairs vs h 0 65335876014238559550244114046506066313222 0 0))
    {a b c p q r : ↥Qᶜ} (t1 : Tri G Q a b c) (t2 : Tri G Q p q r) (hne : ¬((p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧ (r = a ∨ r = b ∨ r = c))) :
    Out G Q h goal := by
  have card : ∀ l : List ↥Qᶜ, l.Nodup → l.length ≤ h := fun l hl => by
    rw [← List.toFinset_card_of_nodup hl, ← hc]; exact Finset.card_le_univ _
  by_cases hj : ∃ z a b c d, Tri G Q z a b ∧ Tri G Q z c d ∧ [z, a, b, c, d].Nodup
  · clear t1 t2 hne a b c p q r
    obtain ⟨z, a, b, c, d, t1, t2, hn⟩ := hj
    have hn' := hn
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hn'
    obtain ⟨⟨za, zb, zc, zd⟩, ⟨ab, ac, ad⟩, ⟨bc, bd⟩, cd⟩ := hn'
    by_cases hall : ∀ u v w, Tri G Q u v w → ((u = z ∨ u = a ∨ u = b) ∧ (v = z ∨ v = a ∨ v = b)) ∨ ((u = z ∨ u = c ∨ u = d) ∧ (v = z ∨ v = c ∨ v = d))
    · refine out_root h4 h1 hP hc h9 hv [z, a, b, c, d] hn sJ fun e he hlt hel => ?_
      have e0 : e z = 0 := hel 0 (by simp)
      have e1 : e a = 1 := hel 1 (by simp)
      have e2 : e b = 2 := hel 2 (by simp)
      have e3 : e c = 3 := hel 3 (by simp)
      have e4 : e d = 4 := hel 4 (by simp)
      refine ⟨fun u v w t => ?_, tab_list psymm [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)] (by decide) ?_, tab_zero, tab_zero, known_none⟩
      · rcases hall u v w t with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd rfl t.1.ne | (simp only [e0, e1, e2, e3, e4]; decide)
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨⟨by norm_num, by norm_num, z, a, e0, e1, t1.1⟩, ⟨by norm_num, by norm_num, z, b, e0, e2, t1.2.1⟩, ⟨by norm_num, by norm_num, a, b, e1, e2, t1.2.2⟩,
          ⟨by norm_num, by norm_num, z, c, e0, e3, t2.1⟩, ⟨by norm_num, by norm_num, z, d, e0, e4, t2.2.1⟩, ⟨by norm_num, by norm_num, c, d, e3, e4, t2.2.2⟩⟩
    · obtain ⟨u, v, w, t, hall⟩ := not_all hall
      have n1 := fun h => hall (.inl h)
      have n2 := fun h => hall (.inr h)
      -- the third triangle has at most one vertex on each of the two others
      have m1 : ∀ {x y w'}, Tri G Q x y w' → (∀ s, (s = x ∨ s = y ∨ s = w') ↔ (s = u ∨ s = v ∨ s = w)) → (x = z ∨ x = a ∨ x = b) → (y = z ∨ y = a ∨ y = b) → False := by
        intro x y w' t3 hs hx hy
        have hw := closed3 h4 t1 t3 hx hy
        have key : ∀ s, (s = u ∨ s = v ∨ s = w) → s = z ∨ s = a ∨ s = b := fun s h => by
          rcases (hs s).2 h with rfl | rfl | rfl <;> assumption
        exact n1 ⟨key u (.inl rfl), key v (.inr (.inl rfl))⟩
      have m2 : ∀ {x y w'}, Tri G Q x y w' → (∀ s, (s = x ∨ s = y ∨ s = w') ↔ (s = u ∨ s = v ∨ s = w)) → (x = z ∨ x = c ∨ x = d) → (y = z ∨ y = c ∨ y = d) → False := by
        intro x y w' t3 hs hx hy
        have hw := closed3 h4 t2 t3 hx hy
        have key : ∀ s, (s = u ∨ s = v ∨ s = w) → s = z ∨ s = c ∨ s = d := fun s h => by
          rcases (hs s).2 h with rfl | rfl | rfl <;> assumption
        exact n2 ⟨key u (.inl rfl), key v (.inr (.inl rfl))⟩
      -- a triangle `z p q`
      have star : ∀ {p q}, Tri G Q z p q → (∀ s, (s = z ∨ s = p ∨ s = q) ↔ (s = u ∨ s = v ∨ s = w)) → Out G Q h goal := by
        intro p q t3 hs
        have hs' : ∀ s, (s = z ∨ s = q ∨ s = p) ↔ (s = u ∨ s = v ∨ s = w) := fun s => rs.trans (hs s)
        have p1 : ¬(p = z ∨ p = a ∨ p = b) := fun h => m1 t3 hs (.inl rfl) h
        have p2 : ¬(p = z ∨ p = c ∨ p = d) := fun h => m2 t3 hs (.inl rfl) h
        have q1 : ¬(q = z ∨ q = a ∨ q = b) := fun h => m1 t3.rot.rot.swap hs' (.inl rfl) h
        have q2 : ¬(q = z ∨ q = c ∨ q = d) := fun h => m2 t3.rot.rot.swap hs' (.inl rfl) h
        push Not at p1 p2 q1 q2
        have hn3 : [z, a, b, c, d, p, q].Nodup := by
          simp [za, zb, zc, zd, ab, ac, ad, bc, bd, cd, p1.1.symm, p1.2.1.symm, p1.2.2.symm, p2.2.1.symm, p2.2.2.symm, q1.1.symm, q1.2.1.symm, q1.2.2.symm,
            q2.2.1.symm, q2.2.2.symm, t3.2.2.ne]
        refine out_root h4 h1 hP hc h9 hv _ hn3 (sS (card _ hn3)) fun e he hlt hel => ?_
        have e0 : e z = 0 := hel 0 (by simp)
        have e1 : e a = 1 := hel 1 (by simp)
        have e2 : e b = 2 := hel 2 (by simp)
        have e3 : e c = 3 := hel 3 (by simp)
        have e4 : e d = 4 := hel 4 (by simp)
        have e5 : e p = 5 := hel 5 (by simp)
        have e6 : e q = 6 := hel 6 (by simp)
        refine ⟨fun u v w t => allPairs_bit h9 (hlt u) (hlt v), tab_list psymm [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (0, 5), (0, 6), (5, 6)] (by decide) ?_,
          tab_zero, tab_zero, known_none⟩
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨⟨by norm_num, by norm_num, z, a, e0, e1, t1.1⟩, ⟨by norm_num, by norm_num, z, b, e0, e2, t1.2.1⟩, ⟨by norm_num, by norm_num, a, b, e1, e2, t1.2.2⟩,
          ⟨by norm_num, by norm_num, z, c, e0, e3, t2.1⟩, ⟨by norm_num, by norm_num, z, d, e0, e4, t2.2.1⟩, ⟨by norm_num, by norm_num, c, d, e3, e4, t2.2.2⟩,
          ⟨by norm_num, by norm_num, z, p, e0, e5, t3.1⟩, ⟨by norm_num, by norm_num, z, q, e0, e6, t3.2.1⟩, ⟨by norm_num, by norm_num, p, q, e5, e6, t3.2.2⟩⟩
      -- a triangle `x p q` at another vertex `x` of the first two
      have path : ∀ {z x y s s' p q}, Tri G Q z x y → Tri G Q z s s' → Tri G Q x p q → [z, x, y, s, s', p, q].Nodup → Out G Q h goal := by
        intro z a b c d p q t1 t2 t3 hn3
        refine out_root h4 h1 hP hc h9 hv _ hn3 (sP (card _ hn3)) fun e he hlt hel => ?_
        have e0 : e z = 0 := hel 0 (by simp)
        have e1 : e a = 1 := hel 1 (by simp)
        have e2 : e b = 2 := hel 2 (by simp)
        have e3 : e c = 3 := hel 3 (by simp)
        have e4 : e d = 4 := hel 4 (by simp)
        have e5 : e p = 5 := hel 5 (by simp)
        have e6 : e q = 6 := hel 6 (by simp)
        refine ⟨fun u v w t => allPairs_bit h9 (hlt u) (hlt v), tab_list psymm [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (1, 5), (1, 6), (5, 6)] (by decide) ?_,
          tab_zero, tab_zero, known_none⟩
        simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨⟨by norm_num, by norm_num, z, a, e0, e1, t1.1⟩, ⟨by norm_num, by norm_num, z, b, e0, e2, t1.2.1⟩, ⟨by norm_num, by norm_num, a, b, e1, e2, t1.2.2⟩,
          ⟨by norm_num, by norm_num, z, c, e0, e3, t2.1⟩, ⟨by norm_num, by norm_num, z, d, e0, e4, t2.2.1⟩, ⟨by norm_num, by norm_num, c, d, e3, e4, t2.2.2⟩,
          ⟨by norm_num, by norm_num, a, p, e1, e5, t3.1⟩, ⟨by norm_num, by norm_num, a, q, e1, e6, t3.2.1⟩, ⟨by norm_num, by norm_num, p, q, e5, e6, t3.2.2⟩⟩
      -- no vertex of the third triangle is `z`: then one on the first two excludes another
      have leaf : ∀ {x p q}, Tri G Q x p q → (∀ s, (s = x ∨ s = p ∨ s = q) ↔ (s = u ∨ s = v ∨ s = w)) → z ≠ x → z ≠ p → z ≠ q →
          (x = a ∨ x = b ∨ x = c ∨ x = d) → Out G Q h goal := by
        intro x p q t3 hs zx zp zq hx
        have adjz : oadj G Q z x := by
          rcases hx with rfl | rfl | rfl | rfl
          exacts [t1.1, t1.2.1, t2.1, t2.2.1]
        -- `p` and `q` are not among `a, b, c, d`
        have far : ∀ {p q}, Tri G Q x p q → (∀ s, (s = x ∨ s = p ∨ s = q) ↔ (s = u ∨ s = v ∨ s = w)) → z ≠ q → oadj G Q z p → False := by
          intro p q t3 hs zq zp
          have t4 : Tri G Q x p z := ⟨t3.1, adjz.symm, zp.symm⟩
          exact zq (share h4 t4 t3)
        have hs' : ∀ s, (s = x ∨ s = q ∨ s = p) ↔ (s = u ∨ s = v ∨ s = w) := fun s => rs.trans (hs s)
        have np : p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
          exacts [far t3 hs zq t1.1, far t3 hs zq t1.2.1, far t3 hs zq t2.1, far t3 hs zq t2.2.1]
        have nq : q ≠ a ∧ q ≠ b ∧ q ≠ c ∧ q ≠ d := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
          exacts [far t3.rot.rot.swap hs' zp t1.1, far t3.rot.rot.swap hs' zp t1.2.1, far t3.rot.rot.swap hs' zp t2.1, far t3.rot.rot.swap hs' zp t2.2.1]
        have t1' : Tri G Q z b a := t1.rot.rot.swap
        have t2' : Tri G Q z d c := t2.rot.rot.swap
        rcases hx with rfl | rfl | rfl | rfl
        · refine path t1 t2 t3 ?_
          simp [za, zb, zc, zd, ab, ac, ad, bc, bd, cd, zp, zq, np.1.symm, np.2.1.symm, np.2.2.1.symm, np.2.2.2.symm, nq.1.symm, nq.2.1.symm, nq.2.2.1.symm,
            nq.2.2.2.symm, t3.2.2.ne]
        · refine path t1' t2 t3 ?_
          simp [za, zb, zc, zd, Ne.symm ab, ac, ad, bc, bd, cd, zp, zq, np.1.symm, np.2.1.symm, np.2.2.1.symm, np.2.2.2.symm, nq.1.symm, nq.2.1.symm, nq.2.2.1.symm,
            nq.2.2.2.symm, t3.2.2.ne]
        · refine path t2 t1 t3 ?_
          simp [za, zb, zc, zd, ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, cd, zp, zq, np.1.symm, np.2.1.symm, np.2.2.1.symm, np.2.2.2.symm, nq.1.symm,
            nq.2.1.symm, nq.2.2.1.symm, nq.2.2.2.symm, t3.2.2.ne]
        · refine path t2' t1 t3 ?_
          simp [za, zb, zc, zd, ab, Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd, zp, zq, np.1.symm, np.2.1.symm, np.2.2.1.symm, np.2.2.2.symm, nq.1.symm,
            nq.2.1.symm, nq.2.2.1.symm, nq.2.2.2.symm, t3.2.2.ne]
      have r1 : ∀ s, (s = v ∨ s = w ∨ s = u) ↔ (s = u ∨ s = v ∨ s = w) := fun s => rr.symm
      have r2 : ∀ s, (s = w ∨ s = u ∨ s = v) ↔ (s = u ∨ s = v ∨ s = w) := fun s => rr
      by_cases zu : z = u
      · subst zu; exact star t fun _ => Iff.rfl
      by_cases zv : z = v
      · subst zv; exact star t.rot r1
      by_cases zw : z = w
      · subst zw; exact star t.rot.rot r2
      by_cases hu : u = a ∨ u = b ∨ u = c ∨ u = d
      · exact leaf t (fun _ => Iff.rfl) zu zv zw hu
      by_cases hv' : v = a ∨ v = b ∨ v = c ∨ v = d
      · exact leaf t.rot r1 zv zw zu hv'
      by_cases hw : w = a ∨ w = b ∨ w = c ∨ w = d
      · exact leaf t.rot.rot r2 zw zu zv hw
      push Not at hu hv' hw
      have hn3 : [z, a, b, c, d, u, v, w].Nodup := by
        simp [za, zb, zc, zd, ab, ac, ad, bc, bd, cd, zu, zv, zw, hu.1.symm, hu.2.1.symm, hu.2.2.1.symm, hu.2.2.2.symm, hv'.1.symm, hv'.2.1.symm, hv'.2.2.1.symm,
          hv'.2.2.2.symm, hw.1.symm, hw.2.1.symm, hw.2.2.1.symm, hw.2.2.2.symm, t.1.ne, t.2.1.ne, t.2.2.ne]
      refine out_root h4 h1 hP hc h9 hv _ hn3 (sX (card _ hn3)) fun e he hlt hel => ?_
      have e0 : e z = 0 := hel 0 (by simp)
      have e1 : e a = 1 := hel 1 (by simp)
      have e2 : e b = 2 := hel 2 (by simp)
      have e3 : e c = 3 := hel 3 (by simp)
      have e4 : e d = 4 := hel 4 (by simp)
      have e5 : e u = 5 := hel 5 (by simp)
      have e6 : e v = 6 := hel 6 (by simp)
      have e7 : e w = 7 := hel 7 (by simp)
      refine ⟨fun u v w t => allPairs_bit h9 (hlt u) (hlt v), tab_list psymm [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (5, 6), (5, 7), (6, 7)] (by decide) ?_,
        tab_zero, tab_zero, known_none⟩
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨by norm_num, by norm_num, z, a, e0, e1, t1.1⟩, ⟨by norm_num, by norm_num, z, b, e0, e2, t1.2.1⟩, ⟨by norm_num, by norm_num, a, b, e1, e2, t1.2.2⟩,
        ⟨by norm_num, by norm_num, z, c, e0, e3, t2.1⟩, ⟨by norm_num, by norm_num, z, d, e0, e4, t2.2.1⟩, ⟨by norm_num, by norm_num, c, d, e3, e4, t2.2.2⟩,
        ⟨by norm_num, by norm_num, u, v, e5, e6, t.1⟩, ⟨by norm_num, by norm_num, u, w, e5, e7, t.2.1⟩, ⟨by norm_num, by norm_num, v, w, e6, e7, t.2.2⟩⟩
  · -- two different triangles have no common vertex
    have apart : ∀ {a b c p q r}, Tri G Q a b c → Tri G Q p q r → ¬((p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧ (r = a ∨ r = b ∨ r = c)) →
        p ≠ a ∧ p ≠ b ∧ p ≠ c := by
      intro a b c p q r t1 t2 hne
      have key : ∀ {a b c}, Tri G Q a b c → ¬((p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧ (r = a ∨ r = b ∨ r = c)) → p ≠ a := by
        rintro a b c t1 hne rfl
        have nq : ¬(q = p ∨ q = b ∨ q = c) := fun h => hne ⟨.inl rfl, h, closed3 h4 t1 t2 (.inl rfl) h⟩
        have nr : ¬(r = p ∨ r = b ∨ r = c) := fun h => hne ⟨.inl rfl, closed3 h4 t1 t2.rot.rot.swap (.inl rfl) h, h⟩
        push Not at nq nr
        exact hj ⟨p, b, c, q, r, t1, t2, by simp [t1.1.ne, t1.2.1.ne, t1.2.2.ne, t2.1.ne, t2.2.1.ne, t2.2.2.ne, nq.2.1.symm, nq.2.2.symm, nr.2.1.symm, nr.2.2.symm]⟩
      exact ⟨key t1 hne, key t1.rot (fun h => hne ⟨rr.2 h.1, rr.2 h.2.1, rr.2 h.2.2⟩), key t1.rot.rot (fun h => hne ⟨rr.1 h.1, rr.1 h.2.1, rr.1 h.2.2⟩)⟩
    have apart3 : ∀ {a b c p q r}, Tri G Q a b c → Tri G Q p q r → ¬((p = a ∨ p = b ∨ p = c) ∧ (q = a ∨ q = b ∨ q = c) ∧ (r = a ∨ r = b ∨ r = c)) →
        (p ≠ a ∧ p ≠ b ∧ p ≠ c) ∧ (q ≠ a ∧ q ≠ b ∧ q ≠ c) ∧ (r ≠ a ∧ r ≠ b ∧ r ≠ c) := fun t1 t2 hne =>
      ⟨apart t1 t2 hne, apart t1 t2.rot (fun h => hne ⟨h.2.2, h.1, h.2.1⟩), apart t1 t2.rot.rot (fun h => hne ⟨h.2.1, h.2.2, h.1⟩)⟩
    have d12 := apart3 t1 t2 hne
    by_cases hall : ∀ u v w, Tri G Q u v w → ((u = a ∨ u = b ∨ u = c) ∧ (v = a ∨ v = b ∨ v = c)) ∨ ((u = p ∨ u = q ∨ u = r) ∧ (v = p ∨ v = q ∨ v = r))
    · have hn : [a, b, c, p, q, r].Nodup := by
        simp [t1.1.ne, t1.2.1.ne, t1.2.2.ne, t2.1.ne, t2.2.1.ne, t2.2.2.ne, d12.1.1.symm, d12.1.2.1.symm, d12.1.2.2.symm, d12.2.1.1.symm, d12.2.1.2.1.symm,
          d12.2.1.2.2.symm, d12.2.2.1.symm, d12.2.2.2.1.symm, d12.2.2.2.2.symm]
      refine out_root h4 h1 hP hc h9 hv _ hn sD fun e he hlt hel => ?_
      have e0 : e a = 0 := hel 0 (by simp)
      have e1 : e b = 1 := hel 1 (by simp)
      have e2 : e c = 2 := hel 2 (by simp)
      have e3 : e p = 3 := hel 3 (by simp)
      have e4 : e q = 4 := hel 4 (by simp)
      have e5 : e r = 5 := hel 5 (by simp)
      refine ⟨fun u v w t => ?_, tab_list psymm [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)] (by decide) ?_, tab_zero, tab_zero, known_none⟩
      · rcases hall u v w t with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          first | exact absurd rfl t.1.ne | (simp only [e0, e1, e2, e3, e4, e5]; decide)
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨⟨by norm_num, by norm_num, a, b, e0, e1, t1.1⟩, ⟨by norm_num, by norm_num, a, c, e0, e2, t1.2.1⟩, ⟨by norm_num, by norm_num, b, c, e1, e2, t1.2.2⟩,
          ⟨by norm_num, by norm_num, p, q, e3, e4, t2.1⟩, ⟨by norm_num, by norm_num, p, r, e3, e5, t2.2.1⟩, ⟨by norm_num, by norm_num, q, r, e4, e5, t2.2.2⟩⟩
    · obtain ⟨u, v, w, t3, hall⟩ := not_all hall
      have n1 := fun h => hall (.inl h)
      have n2 := fun h => hall (.inr h)
      have d13 := apart3 t1 t3 (fun h => n1 ⟨h.1, h.2.1⟩)
      have d23 := apart3 t2 t3 (fun h => n2 ⟨h.1, h.2.1⟩)
      -- the only right angle between two of the triangles
      have contact : ∀ {a b c p q r}, Tri G Q a b c → Tri G Q p q r → (p ≠ a ∧ p ≠ b ∧ p ≠ c) ∧ (q ≠ a ∧ q ≠ b ∧ q ≠ c) ∧ (r ≠ a ∧ r ≠ b ∧ r ≠ c) →
          ∃ x y, (x = a ∨ x = b ∨ x = c) ∧ (y = p ∨ y = q ∨ y = r) ∧ ∀ s t, (s = a ∨ s = b ∨ s = c) → (t = p ∨ t = q ∨ t = r) → oadj G Q s t → s = x ∧ t = y := by
        intro a b c p q r t1 t2 hd
        have joined : ∀ {a b c s s'}, Tri G Q a b c → (s = a ∨ s = b ∨ s = c) → (s' = a ∨ s' = b ∨ s' = c) → s ≠ s' → oadj G Q s s' := by
          intro a b c s s' t h h' ne
          rcases h with rfl | rfl | rfl <;> rcases h' with rfl | rfl | rfl
          · exact absurd rfl ne
          · exact t.1
          · exact t.2.1
          · exact t.1.symm
          · exact absurd rfl ne
          · exact t.2.2
          · exact t.2.1.symm
          · exact t.2.2.symm
          · exact absurd rfl ne
        have dis : ∀ s, (s = a ∨ s = b ∨ s = c) → (s = p ∨ s = q ∨ s = r) → False := by
          intro s h h'
          rcases h' with rfl | rfl | rfl
          exacts [out3 h hd.1, out3 h hd.2.1, out3 h hd.2.2]
        by_cases hex : ∃ x y, (x = a ∨ x = b ∨ x = c) ∧ (y = p ∨ y = q ∨ y = r) ∧ oadj G Q x y
        · obtain ⟨x, y, hx, hy, xy⟩ := hex
          refine ⟨x, y, hx, hy, fun s t hs ht st => ?_⟩
          by_cases sx : s = x
          · subst sx
            refine ⟨rfl, ?_⟩
            by_contra ty
            exact dis s hs (closed3 h4 t2 ⟨joined t2 ht hy ty, st.symm, xy.symm⟩ ht hy)
          · by_cases ty : t = y
            · subst ty
              exact (dis t (closed3 h4 t1 ⟨joined t1 hs hx sx, st, xy⟩ hs hx) ht).elim
            · exact (h4 s t y x (fun h => dis s hs (by rw [show s = y from Subtype.ext h]; exact hy)) (fun h => dis x hx (by rw [← show t = x from Subtype.ext h]; exact ht))
                st (joined t2 ht hy ty) xy.symm (joined t1 hx hs (Ne.symm sx))).elim
        · exact ⟨a, p, .inl rfl, .inl rfl, fun s t hs ht st => absurd ⟨s, t, hs, ht, st⟩ hex⟩
      have order : ∀ {a b c x y}, Tri G Q a b c → (x = a ∨ x = b ∨ x = c) → (y = a ∨ y = b ∨ y = c) →
          ∃ b' c', Tri G Q x b' c' ∧ (∀ s, (s = x ∨ s = b' ∨ s = c') ↔ (s = a ∨ s = b ∨ s = c)) ∧ (y = x ∨ y = b') := by
        intro a b c x y t hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact ⟨b, c, t, fun _ => Iff.rfl, .inl rfl⟩
        · exact ⟨_, c, t, fun _ => Iff.rfl, .inr rfl⟩
        · exact ⟨_, b, t.rot.rot.swap, fun _ => rs, .inr rfl⟩
        · exact ⟨_, c, t.swap, fun _ => ss, .inr rfl⟩
        · exact ⟨a, c, t.swap, fun _ => ss, .inl rfl⟩
        · exact ⟨_, a, t.rot, fun _ => rr.symm, .inr rfl⟩
        · exact ⟨_, b, t.rot.rot, fun _ => rr, .inr rfl⟩
        · exact ⟨_, a, t.rot.swap, fun _ => rv, .inr rfl⟩
        · exact ⟨a, b, t.rot.rot, fun _ => rr, .inl rfl⟩
      obtain ⟨x1, y1, hx1, hy1, c1⟩ := contact t1 t2 d12
      obtain ⟨y2, z2, hy2, hz2, c2⟩ := contact t2 t3 d23
      obtain ⟨x3, z3, hx3, hz3, c3⟩ := contact t1 t3 d13
      obtain ⟨a', a'', ta, sa, oa⟩ := order t1 hx1 hx3
      obtain ⟨b', b'', tb, sb, ob⟩ := order t2 hy1 hy2
      obtain ⟨c', c'', tc, sc, oc⟩ := order t3 hz2 hz3
      have D : ∀ s t, (s = x1 ∨ s = a' ∨ s = a'') → (t = y1 ∨ t = b' ∨ t = b'') → s ≠ t := by
        rintro s _ hs ht rfl
        rw [sa] at hs; rw [sb] at ht
        rcases ht with rfl | rfl | rfl
        exacts [out3 hs d12.1, out3 hs d12.2.1, out3 hs d12.2.2]
      have D' : ∀ s t, (s = x1 ∨ s = a' ∨ s = a'') → (t = z2 ∨ t = c' ∨ t = c'') → s ≠ t := by
        rintro s _ hs ht rfl
        rw [sa] at hs; rw [sc] at ht
        rcases ht with rfl | rfl | rfl
        exacts [out3 hs d13.1, out3 hs d13.2.1, out3 hs d13.2.2]
      have D'' : ∀ s t, (s = y1 ∨ s = b' ∨ s = b'') → (t = z2 ∨ t = c' ∨ t = c'') → s ≠ t := by
        rintro s _ hs ht rfl
        rw [sb] at hs; rw [sc] at ht
        rcases ht with rfl | rfl | rfl
        exacts [out3 hs d23.1, out3 hs d23.2.1, out3 hs d23.2.2]
      have hn : [x1, a', a'', y1, b', b'', z2, c', c''].Nodup := by
        simp [ta.1.ne, ta.2.1.ne, ta.2.2.ne, tb.1.ne, tb.2.1.ne, tb.2.2.ne, tc.1.ne, tc.2.1.ne, tc.2.2.ne, D, D', D'']
      refine out_root h4 h1 hP hc h9 hv _ hn (sT (card _ hn)) fun e he hlt hel => ?_
      have e0 : e x1 = 0 := hel 0 (by simp)
      have e1 : e a' = 1 := hel 1 (by simp)
      have e2 : e a'' = 2 := hel 2 (by simp)
      have e3 : e y1 = 3 := hel 3 (by simp)
      have e4 : e b' = 4 := hel 4 (by simp)
      have e5 : e b'' = 5 := hel 5 (by simp)
      have e6 : e z2 = 6 := hel 6 (by simp)
      have e7 : e c' = 7 := hel 7 (by simp)
      have e8 : e c'' = 8 := hel 8 (by simp)
      have inA : ∀ s, e s < 3 → s = x1 ∨ s = a' ∨ s = a'' := by
        intro s hs
        have : e s = 0 ∨ e s = 1 ∨ e s = 2 := by omega
        rcases this with h | h | h
        · exact .inl (he (h.trans e0.symm))
        · exact .inr (.inl (he (h.trans e1.symm)))
        · exact .inr (.inr (he (h.trans e2.symm)))
      have inB : ∀ s, 3 ≤ e s → e s < 6 → s = y1 ∨ s = b' ∨ s = b'' := by
        intro s hs hs'
        have : e s = 3 ∨ e s = 4 ∨ e s = 5 := by omega
        rcases this with h | h | h
        · exact .inl (he (h.trans e3.symm))
        · exact .inr (.inl (he (h.trans e4.symm)))
        · exact .inr (.inr (he (h.trans e5.symm)))
      have inC : ∀ s, 6 ≤ e s → s = z2 ∨ s = c' ∨ s = c'' := by
        intro s hs
        have := hlt s
        have : e s = 6 ∨ e s = 7 ∨ e s = 8 := by omega
        rcases this with h | h | h
        · exact .inl (he (h.trans e6.symm))
        · exact .inr (.inl (he (h.trans e7.symm)))
        · exact .inr (.inr (he (h.trans e8.symm)))
      have k1 : ∀ s t, oadj G Q s t → e s < 3 → 3 ≤ e t → e t < 6 → e s = 0 ∧ e t = 3 := by
        intro s t st hs ht ht'
        obtain ⟨rfl, rfl⟩ := c1 s t ((sa s).1 (inA s hs)) ((sb t).1 (inB t ht ht')) st
        exact ⟨e0, e3⟩
      have k2 : ∀ s t, oadj G Q s t → 3 ≤ e s → e s < 6 → 6 ≤ e t → (e s = 3 ∨ e s = 4) ∧ e t = 6 := by
        intro s t st hs hs' ht
        obtain ⟨rfl, rfl⟩ := c2 s t ((sb s).1 (inB s hs hs')) ((sc t).1 (inC t ht)) st
        exact ⟨ob.imp (fun h => by rw [h, e3]) fun h => by rw [h, e4], e6⟩
      have k3 : ∀ s t, oadj G Q s t → e s < 3 → 6 ≤ e t → (e s = 0 ∨ e s = 1) ∧ (e t = 6 ∨ e t = 7) := by
        intro s t st hs ht
        obtain ⟨rfl, rfl⟩ := c3 s t ((sa s).1 (inA s hs)) ((sc t).1 (inC t ht)) st
        exact ⟨oa.imp (fun h => by rw [h, e0]) fun h => by rw [h, e1], oc.imp (fun h => by rw [h, e6]) fun h => by rw [h, e7]⟩
      refine ⟨fun u v w t => allPairs_bit h9 (hlt u) (hlt v), tab_list psymm [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8)] (by decide) ?_,
        ?_, tab_zero, known_none⟩
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
        exact ⟨⟨by norm_num, by norm_num, _, _, e0, e1, ta.1⟩, ⟨by norm_num, by norm_num, _, _, e0, e2, ta.2.1⟩, ⟨by norm_num, by norm_num, _, _, e1, e2, ta.2.2⟩,
          ⟨by norm_num, by norm_num, _, _, e3, e4, tb.1⟩, ⟨by norm_num, by norm_num, _, _, e3, e5, tb.2.1⟩, ⟨by norm_num, by norm_num, _, _, e4, e5, tb.2.2⟩,
          ⟨by norm_num, by norm_num, _, _, e6, e7, tc.1⟩, ⟨by norm_num, by norm_num, _, _, e6, e8, tc.2.1⟩, ⟨by norm_num, by norm_num, _, _, e7, e8, tc.2.2⟩⟩
      · rintro i j _ hb ⟨s, t, rfl, rfl, st⟩
        have := hlt s
        have := hlt t
        rcases cross_facts _ (by omega) _ (by omega) hb with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
        · exact a4 (k1 s t st a1 a2 a3)
        · exact a4 (k1 t s st.symm a1 a2 a3)
        · exact a4 (k2 s t st a1 a2 a3)
        · exact a4 (k2 t s st.symm a1 a2 a3)
        · exact a3 (k3 s t st a1 a2)
        · exact a3 (k3 t s st.symm a1 a2)

end

end UnavoidablePairs
