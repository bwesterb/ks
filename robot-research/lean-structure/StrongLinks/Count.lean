import StrongLinks.Ninth

/-!
# 056bp29, sections 1 and 5: the counts for eight and nine bases

READ THIS.  `eightBases`, `nineBases`: the statements of the text, from three named computer results: `EighthFour` (056bp23, section 4), `EightSearch` and `NoTriangle` (056bp29, sections 2 and 3).
That `E = 32` leaves one witness for each contact needs no argument about the witnesses: then `E = J`.
-/

open scoped InnerProductSpace
open TriangleRules Finset SevenAndThree

namespace StrongLinks

variable {V : Type} {x : V → E} {n : ℕ} {e : Fin n → Fin 3 → V}

theorem Share.symm {i j : Fin n} : Share e i j → Share e j i := fun ⟨a, b, h⟩ => ⟨b, a, h.symm⟩

theorem Marked.symm {i j : Fin n} : Marked x e i j → Marked x e j i :=
  Or.imp Share.symm fun h a b k => h b a (by rw [real_inner_comm]; exact k)

theorem Bases.clique (h : Bases x e) (i : Fin n) : (orthGraph x).IsNClique 3 (setOf e i) := base_clique h.rays h.inj h.base i

theorem mem_setOf {i : Fin n} {v : V} : v ∈ setOf e i ↔ ∃ a, e i a = v := by
  classical
  unfold setOf; simp

theorem disjoint_iff {i j : Fin n} : Disjoint (setOf e i) (setOf e j) ↔ ¬Share e i j := by
  rw [disjoint_left]
  constructor
  · rintro h ⟨a, b, k⟩; exact h (mem_setOf.2 ⟨a, rfl⟩) (mem_setOf.2 ⟨b, k.symm⟩)
  · intro h v h1 h2
    obtain ⟨a, rfl⟩ := mem_setOf.1 h1; obtain ⟨b, k⟩ := mem_setOf.1 h2
    exact h ⟨a, b, k.symm⟩

/-- Two disjoint bases have at most one contact. -/
theorem Bases.unique (h : Bases x e) {i j : Fin n} (s : ¬Share e i j) {a b a' b' : Fin 3} (h1 : ⟪x (e i a), x (e j b)⟫_ℝ = 0) (h2 : ⟪x (e i a'), x (e j b')⟫_ℝ = 0) : e i a = e i a' ∧ e j b = e j b' :=
  one_contact (SevenAndThree.noSquare h.rays.1 h.rays.2) (h.clique i) (h.clique j) (disjoint_iff.2 s) (mem_setOf.2 ⟨a, rfl⟩) (mem_setOf.2 ⟨b, rfl⟩) (mem_setOf.2 ⟨a', rfl⟩) (mem_setOf.2 ⟨b', rfl⟩)
    (adj_of h.rays h1) (adj_of h.rays h2)

theorem mem_marks {p : Fin n × Fin n} : p ∈ marks x e ↔ p.1 < p.2 ∧ Marked x e p.1 p.2 := by simp [marks]
theorem mem_touching {p : Fin n × Fin n} : p ∈ touching x e ↔ p.1 < p.2 ∧ ¬Marked x e p.1 p.2 := by simp [touching]

/-- A pair is marked or touching. -/
theorem marks_touching : (marks x e).card + (touching x e).card = (univ.filter fun p : Fin n × Fin n => p.1 < p.2).card := by
  classical
  unfold marks touching
  rw [← filter_filter, ← filter_filter]
  convert card_filter_add_card_filter_not (s := univ.filter fun p : Fin n × Fin n => p.1 < p.2) fun p => Marked x e p.1 p.2

theorem mem_contacts {s : Sym2 V} : s ∈ contacts x e ↔ ∃ p, Witness x e s p := by
  classical
  unfold contacts
  rw [mem_filter, and_iff_right_iff_imp]
  rintro ⟨p, -, -, a, b, rfl, -⟩
  exact mem_image.2 ⟨((p.1, a), (p.2, b)), mem_univ _, rfl⟩

/-- **Each contact comes from a touching pair, and each touching pair gives one contact**: `E ≤ J`. -/
theorem Bases.source (h : Bases x e) : ∃ g : Fin n × Fin n → Sym2 V, (∀ s p, Witness x e s p → p ∈ touching x e ∧ g p = s) ∧ ∀ p ∈ touching x e, Witness x e (g p) p := by
  classical
  have ex : ∀ p : Fin n × Fin n, ∃ s : Sym2 V, p ∈ touching x e → Witness x e s p := fun p => by
    by_cases hp : p ∈ touching x e
    · obtain ⟨lt, hm⟩ := mem_touching.1 hp
      unfold Marked at hm; push Not at hm
      obtain ⟨s, a, b, k⟩ := hm
      exact ⟨s(e p.1 a, e p.2 b), fun _ => ⟨lt, s, a, b, rfl, k⟩⟩
    · exact ⟨s(e p.1 0, e p.1 0), fun k => absurd k hp⟩
  choose g hg using ex
  refine ⟨g, fun s p w => ?_, hg⟩
  have hp : p ∈ touching x e := by
    obtain ⟨lt, s1, a, b, -, k⟩ := w
    exact mem_touching.2 ⟨lt, fun m => m.elim s1 fun m => m a b k⟩
  refine ⟨hp, ?_⟩
  obtain ⟨-, s1, a, b, e1, k⟩ := w
  obtain ⟨-, -, a', b', e2, k'⟩ := hg p hp
  obtain ⟨q1, q2⟩ := h.unique s1 k k'
  rw [e1, e2, q1, q2]

theorem Bases.contacts_le (h : Bases x e) : (contacts x e).card ≤ (touching x e).card := by
  classical
  obtain ⟨g, g1, g2⟩ := h.source
  refine (card_le_card fun s hs => ?_).trans (card_image_le (f := g))
  obtain ⟨p, w⟩ := mem_contacts.1 hs
  exact mem_image.2 ⟨p, (g1 s p w).1, (g1 s p w).2⟩

/-- With `E = J` each contact has one witness. -/
theorem Bases.one_witness (h : Bases x e) (q : (contacts x e).card = (touching x e).card) (s : Sym2 V) (p p' : Fin n × Fin n) (w : Witness x e s p) (w' : Witness x e s p') : p = p' := by
  classical
  obtain ⟨g, g1, g2⟩ := h.source
  have im : contacts x e = (touching x e).image g := by
    ext s; rw [mem_contacts, mem_image]
    exact ⟨fun ⟨p, w⟩ => ⟨p, g1 s p w⟩, fun ⟨p, hp, k⟩ => ⟨p, k ▸ g2 p hp⟩⟩
  rw [im] at q
  exact card_image_iff.1 q (mem_coe.2 (g1 s p w).1) (mem_coe.2 (g1 s p' w').1) ((g1 s p w).2.trans (g1 s p' w').2.symm)

/-- Some of the bases, in another order. -/
theorem Bases.sub {k : ℕ} (h : Bases x e) {f : Fin k → Fin n} (hf : Function.Injective f) : Bases x fun i => e (f i) :=
  ⟨h.rays, fun i => h.inj _, fun i => h.base _, fun _ _ q => hf (h.different q)⟩

/-- The bases `i` with a marked pair `i, k`, other than `k` and the ones in `D`. -/
noncomputable def around (x : V → E) (e : Fin n → Fin 3 → V) (k : Fin n) (D : Finset (Fin n)) : Finset (Fin n) := by
  classical exact univ.filter fun i => i ≠ k ∧ i ∉ D ∧ Marked x e i k

/-- The pair `i, k` in increasing order. -/
def pr (i k : Fin n) : Fin n × Fin n := if i < k then (i, k) else (k, i)

theorem pr_inj {k : Fin n} {i j : Fin n} (h : pr i k = pr j k) (hi : i ≠ k) (hj : j ≠ k) : i = j := by
  unfold pr at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h
  · exact h.1
  · exact absurd h.2 hj.symm
  · exact absurd h.2 hi
  · exact h.2

theorem pr_marks {i k : Fin n} (ik : i ≠ k) (m : Marked x e i k) : pr i k ∈ marks x e := by
  unfold pr; split_ifs with h
  · exact mem_marks.2 ⟨h, m⟩
  · exact mem_marks.2 ⟨lt_of_le_of_ne (not_lt.1 h) ik.symm, m.symm⟩

theorem mem_around {k i : Fin n} {D : Finset (Fin n)} : i ∈ around x e k D ↔ i ≠ k ∧ i ∉ D ∧ Marked x e i k := by simp [around]

/-- The marked pairs at `k`. -/
theorem around_le (k : Fin n) (D : Finset (Fin n)) : (around x e k D).card ≤ ((marks x e).filter fun p => (p.1 = k ∨ p.2 = k) ∧ p.1 ∉ D.erase k ∧ p.2 ∉ D.erase k).card := by
  classical
  refine card_le_card_of_injOn (fun i => pr i k) (fun i hi => ?_) fun i hi j hj q => pr_inj q (mem_around.1 (mem_coe.1 hi)).1 (mem_around.1 (mem_coe.1 hj)).1
  obtain ⟨h1, h2, h3⟩ := mem_around.1 (mem_coe.1 hi)
  refine mem_coe.2 (mem_filter.2 ⟨pr_marks h1 h3, ?_⟩)
  have a : i ∉ D.erase k := fun h => h2 (mem_of_mem_erase h)
  have b : k ∉ D.erase k := notMem_erase _ _
  dsimp only; unfold pr; split_ifs
  · exact ⟨Or.inr rfl, a, b⟩
  · exact ⟨Or.inl rfl, b, a⟩

/-- An eighth base next to a complete seven has at least three marked pairs. -/
theorem three_marks_at (H : EighthFour) {e : Fin 8 → Fin 3 → V} (h : Bases x e) (k : Fin 8) (rest : ∀ i j, i ≠ k → j ≠ k → i ≠ j → ¬Marked x e i j) : 3 ≤ (around x e k ∅).card := by
  classical
  have h4 := H V x e h k rest
  have s := card_filter_add_card_filter_not (s := univ.filter fun i : Fin 8 => i ≠ k) fun i => Marked x e i k
  have c : (univ.filter fun i : Fin 8 => i ≠ k).card = 7 := by rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [c, filter_filter, filter_filter] at s
  have e1 : around x e k ∅ = univ.filter fun i => i ≠ k ∧ Marked x e i k := by ext i; rw [mem_around]; simp
  rw [e1]
  have : (univ.filter fun i => i ≠ k ∧ ¬Marked x e i k).card ≤ 4 := by convert h4
  omega

/-! ### Eight bases -/

theorem marks_eight (H : EighthFour) {e : Fin 8 → Fin 3 → V} (h : Bases x e) : 2 ≤ (marks x e).card ∧ ((marks x e).card = 2 → ∃ i j k l, i < j ∧ k < l ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ marks x e = {(i, j), (k, l)}) := by
  classical
  -- no base is on all marked pairs, unless there are at least three
  have key : ∀ k, (∀ p ∈ marks x e, p.1 = k ∨ p.2 = k) → 3 ≤ (marks x e).card := fun k hk => by
    refine (three_marks_at H h k fun i j ik jk ij m => ?_).trans ((around_le k ∅).trans (card_le_card (filter_subset _ _)))
    rcases lt_or_gt_of_ne ij with lt | lt
    · exact (hk _ (mem_marks.2 ⟨lt, m⟩ : ((i, j) : Fin 8 × Fin 8) ∈ _)).elim ik jk
    · exact (hk _ (mem_marks.2 ⟨lt, m.symm⟩ : ((j, i) : Fin 8 × Fin 8) ∈ _)).elim jk ik
  constructor
  · by_contra lt
    have : (marks x e).card ≤ 1 := by omega
    rcases (marks x e).eq_empty_or_nonempty with q | ⟨p, hp⟩
    · have := key 0 (by rw [q]; simp); omega
    · have := key p.1 fun r hr => Or.inl (by rw [card_le_one.1 this r hr p hp]); omega
  · intro c2
    obtain ⟨⟨i, j⟩, ⟨k, l⟩, ne, q⟩ := card_eq_two.1 c2
    have m1 := (mem_marks.1 (show (i, j) ∈ marks x e by rw [q]; simp)).1
    have m2 := (mem_marks.1 (show (k, l) ∈ marks x e by rw [q]; simp)).1
    have no : ∀ v, (i = v ∨ j = v) → (k = v ∨ l = v) → False := fun v h1 h2 => by
      have := key v fun p hp => by
        rw [q, mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        exacts [h1, h2]
      omega
    exact ⟨i, j, k, l, m1, m2, fun h => no k (Or.inl h) (Or.inl rfl), fun h => no l (Or.inl h) (Or.inr rfl), fun h => no k (Or.inr h) (Or.inl rfl), fun h => no l (Or.inr h) (Or.inr rfl), q⟩

/-- **056bp29, part 1.** -/
theorem eightBases (H : EighthFour) (S : EightSearch) : EightBases := fun V x e h => by
  have le := h.contacts_le
  have m := marks_eight H h
  have s := marks_touching (x := x) (e := e)
  have c : (univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2).card = 28 := by decide
  rw [c] at s
  refine ⟨le, by omega, fun q => ?_⟩
  rcases S V x e h (m.2 (by omega)) with k | ⟨m, σ, τ, ex⟩
  · omega
  · refine ⟨fun i j ij ⟨a, b, k⟩ => ij ?_, m, σ, τ, ex⟩
    have := (ex.disjoint (σ.symm i) (σ.symm j) ((τ (σ.symm i)).symm a) ((τ (σ.symm j)).symm b) (by simpa using k)).1
    exact σ.symm.injective this

/-! ### Nine bases -/

theorem marks_nine (H : EighthFour) (N : NoTriangle) {e : Fin 9 → Fin 3 → V} (h : Bases x e) : 4 ≤ (marks x e).card := by
  classical
  by_contra lt
  -- two bases never cover all marked pairs
  have key : ∀ k l, k ≠ l → ¬∀ p ∈ marks x e, p.1 = k ∨ p.2 = k ∨ p.1 = l ∨ p.2 = l := fun k l kl cov => by
    have three : ∀ k l : Fin 9, k ≠ l → (∀ p ∈ marks x e, p.1 = k ∨ p.2 = k ∨ p.1 = l ∨ p.2 = l) → 3 ≤ (around x e k {l}).card := fun k l kl cov => by
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq kl
      have t := three_marks_at H (h.sub (Fin.succAbove_right_injective (p := l))) k' fun i j ik jk ij m => by
        have ij' : l.succAbove i ≠ l.succAbove j := (Fin.succAbove_right_injective (p := l)).ne ij
        have ik' : l.succAbove i ≠ l.succAbove k' := (Fin.succAbove_right_injective (p := l)).ne ik
        have jk' : l.succAbove j ≠ l.succAbove k' := (Fin.succAbove_right_injective (p := l)).ne jk
        have il := Fin.succAbove_ne l i; have jl := Fin.succAbove_ne l j
        have m : Marked x e (l.succAbove i) (l.succAbove j) := m
        rcases lt_or_gt_of_ne ij' with lt | lt
        · rcases cov _ (mem_marks.2 ⟨lt, m⟩ : ((l.succAbove i, l.succAbove j) : Fin 9 × Fin 9) ∈ _) with q | q | q | q
          exacts [ik' q, jk' q, il q, jl q]
        · rcases cov _ (mem_marks.2 ⟨lt, m.symm⟩ : ((l.succAbove j, l.succAbove i) : Fin 9 × Fin 9) ∈ _) with q | q | q | q
          exacts [jk' q, ik' q, jl q, il q]
      refine t.trans (card_le_card_of_injOn l.succAbove (fun i hi => ?_) (Fin.succAbove_right_injective (p := l)).injOn)
      obtain ⟨h1, -, h3⟩ := mem_around.1 (mem_coe.1 hi)
      exact mem_coe.2 (mem_around.2 ⟨(Fin.succAbove_right_injective (p := l)).ne h1, by rw [mem_singleton]; exact Fin.succAbove_ne l i, h3⟩)
    have t1 := (three k l kl cov).trans (around_le k {l})
    have t2 := (three l k kl.symm fun p hp => by rcases cov p hp with q | q | q | q <;> simp [q]).trans (around_le l {k})
    rw [erase_eq_of_notMem (by simpa using kl)] at t1
    rw [erase_eq_of_notMem (by simpa using kl.symm)] at t2
    have dis : Disjoint ((marks x e).filter fun p => (p.1 = k ∨ p.2 = k) ∧ p.1 ∉ ({l} : Finset (Fin 9)) ∧ p.2 ∉ ({l} : Finset (Fin 9)))
        ((marks x e).filter fun p => (p.1 = l ∨ p.2 = l) ∧ p.1 ∉ ({k} : Finset (Fin 9)) ∧ p.2 ∉ ({k} : Finset (Fin 9))) := by
      refine disjoint_left.2 fun p h1 h2 => ?_
      obtain ⟨-, -, a, b⟩ := mem_filter.1 h1; obtain ⟨-, c, -⟩ := mem_filter.1 h2
      rw [mem_singleton] at a b
      exact c.elim a b
    have := card_union_of_disjoint dis
    have := card_le_card (union_subset (filter_subset (fun p => (p.1 = k ∨ p.2 = k) ∧ p.1 ∉ ({l} : Finset (Fin 9)) ∧ p.2 ∉ ({l} : Finset (Fin 9))) (marks x e))
      (filter_subset (fun p => (p.1 = l ∨ p.2 = l) ∧ p.1 ∉ ({k} : Finset (Fin 9)) ∧ p.2 ∉ ({k} : Finset (Fin 9))) (marks x e)))
    omega
  have other : ∀ k : Fin 9, ∃ l, k ≠ l := by decide
  -- a base on two marked pairs, or fewer than three pairs: two bases cover all
  by_cases c3 : (marks x e).card = 3
  · refine N V x e h c3 fun p hp q hq pq => ?_
    have cov : ∀ k, (p.1 = k ∨ p.2 = k) → (q.1 = k ∨ q.2 = k) → False := fun k h1 h2 => by
      have one : ((marks x e).erase p |>.erase q).card = 1 := by rw [card_erase_of_mem (mem_erase.2 ⟨pq.symm, hq⟩), card_erase_of_mem hp, c3]
      obtain ⟨r, hr⟩ := card_eq_one.1 one
      have all : ∀ s ∈ marks x e, s = p ∨ s = q ∨ s = r := fun s hs => by
        by_cases s1 : s = p
        · exact Or.inl s1
        by_cases s2 : s = q
        · exact Or.inr (Or.inl s2)
        have : s ∈ ((marks x e).erase p |>.erase q) := mem_erase.2 ⟨s2, mem_erase.2 ⟨s1, hs⟩⟩
        rw [hr, mem_singleton] at this; exact Or.inr (Or.inr this)
      have lt := (mem_marks.1 (mem_of_mem_erase (mem_of_mem_erase (hr ▸ mem_singleton_self r : r ∈ ((marks x e).erase p |>.erase q))))).1
      obtain ⟨l, kl, hl⟩ : ∃ l, k ≠ l ∧ (r.1 = l ∨ r.2 = l) := by
        by_cases r1 : k = r.1
        · exact ⟨r.2, fun k' => lt.ne (r1.symm.trans k'), Or.inr rfl⟩
        · exact ⟨r.1, r1, Or.inl rfl⟩
      refine key k l kl fun s hs => ?_
      rcases all s hs with rfl | rfl | rfl
      · exact h1.imp_right Or.inl
      · exact h2.imp_right Or.inl
      · exact Or.inr (Or.inr hl)
    exact ⟨fun k => cov _ (Or.inl rfl) (Or.inl k.symm), fun k => cov _ (Or.inl rfl) (Or.inr k.symm), fun k => cov _ (Or.inr rfl) (Or.inl k.symm), fun k => cov _ (Or.inr rfl) (Or.inr k.symm)⟩
  · have c2 : (marks x e).card ≤ 2 := by omega
    rcases (marks x e).eq_empty_or_nonempty with q | ⟨p, hp⟩
    · exact key 0 1 (by decide) (by rw [q]; simp)
    · have one : ((marks x e).erase p).card ≤ 1 := by rw [card_erase_of_mem hp]; omega
      by_cases more : ∃ q ∈ marks x e, q ≠ p
      · obtain ⟨q, hq, qp⟩ := more
        have lt := (mem_marks.1 hq).1
        obtain ⟨l, kl, hl⟩ : ∃ l, p.1 ≠ l ∧ (q.1 = l ∨ q.2 = l) := by
          by_cases r1 : p.1 = q.1
          · exact ⟨q.2, fun k' => lt.ne (r1.symm.trans k'), Or.inr rfl⟩
          · exact ⟨q.1, r1, Or.inl rfl⟩
        refine key p.1 l kl fun s hs => ?_
        by_cases sp : s = p
        · exact Or.inl (by rw [sp])
        · rw [card_le_one.1 one s (mem_erase.2 ⟨sp, hs⟩) q (mem_erase.2 ⟨qp, hq⟩)]; exact Or.inr (Or.inr hl)
      · push Not at more
        obtain ⟨l, hl⟩ := other p.1
        exact key p.1 l hl fun s hs => Or.inl (by rw [more s hs])

/-- A contact, in either order of the bases. -/
theorem witness_of {i j : Fin n} (ij : i ≠ j) (s : ¬Share e i j) {a b : Fin 3} (k : ⟪x (e i a), x (e j b)⟫_ℝ = 0) : s(e i a, e j b) ∈ contacts x e := by
  rcases lt_or_gt_of_ne ij with lt | lt
  · exact mem_contacts.2 ⟨(i, j), lt, s, a, b, rfl, k⟩
  · exact mem_contacts.2 ⟨(j, i), lt, fun h => s h.symm, b, a, Sym2.eq_swap, by rw [real_inner_comm]; exact k⟩

/-- **A ninth base adds at most five contacts** to one of the two patterns. -/
theorem add_five {e : Fin 9 → Fin 3 → V} (h : Bases x e) (k : Fin 9) {m : Fin 2} {σ : Equiv.Perm (Fin 8)} {τ : Fin 8 → Equiv.Perm (Fin 3)}
    (ex : Exactly x (fun i a => e (k.succAbove (σ i)) (τ i a)) (pattern m)) : (contacts x e).card ≤ (contacts x fun i => e (k.succAbove i)).card + 5 := by
  classical
  let e' : Fin 8 → Fin 3 → V := fun i a => e (k.succAbove (σ i)) (τ i a)
  have five := atMostFive V x e' m h.rays ex (setOf e k) (h.clique k)
  let f : V × (Fin 8 × Fin 3) → Sym2 V := fun p => s(p.1, e' p.2.1 p.2.2)
  let D : Finset (V × (Fin 8 × Fin 3)) := ((setOf e k) ×ˢ (univ : Finset (Fin 8 × Fin 3))).filter fun p => (∀ i a, p.1 ≠ e' i a) ∧ ⟪x p.1, x (e' p.2.1 p.2.2)⟫_ℝ = 0
  have five : D.card ≤ 5 := by convert five
  have nm : ∀ i : Fin 9, i ≠ k → ∀ a, ∃ j b, e' j b = e i a := fun i ik a => by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ik
    exact ⟨σ.symm j, (τ (σ.symm j)).symm a, by simp [e']⟩
  -- contacts of the ninth base with an old one
  have key : ∀ i, i ≠ k → ¬Share e k i → ∀ a b, ⟪x (e k a), x (e i b)⟫_ℝ = 0 → s(e k a, e i b) ∈ contacts x (fun i => e (k.succAbove i)) ∪ D.image f := fun i ik ns a b z => by
    rw [mem_union]
    by_cases o : ∃ j c, e k a = e' j c
    · obtain ⟨j, c, o⟩ := o
      obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq ik
      refine Or.inl ?_
      have ne : σ j ≠ i' := fun q => ns ⟨a, τ j c, by rw [o, ← q]⟩
      rw [o] at z ⊢
      refine witness_of (e := fun i => e (k.succAbove i)) ne (fun ⟨a', b', q⟩ => ne ?_) z
      have := (ex.disjoint j (σ.symm i') ((τ j).symm a') ((τ (σ.symm i')).symm b') (by simpa using q)).1
      rw [this]; simp
    · push Not at o
      obtain ⟨j, c, q⟩ := nm i ik b
      exact Or.inr (mem_image.2 ⟨(e k a, (j, c)), mem_filter.2 ⟨mem_product.2 ⟨mem_setOf.2 ⟨a, rfl⟩, mem_univ _⟩, o, by dsimp only; rw [q]; exact z⟩, by change s(_, e' j c) = _; rw [q]⟩)
  refine (card_le_card (t := contacts x (fun i => e (k.succAbove i)) ∪ D.image f) fun s hs => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_image_le (s := D) (f := f)).trans five) _))
  obtain ⟨⟨i, j⟩, lt, ns, a, b, rfl, z⟩ := mem_contacts.1 hs
  dsimp only at lt ns z ⊢
  by_cases ik : i = k
  · subst ik; exact key j lt.ne' ns a b z
  by_cases jk : j = k
  · subst jk; rw [Sym2.eq_swap]; exact key i ik (fun h => ns h.symm) b a (by rw [real_inner_comm]; exact z)
  obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq ik
  obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq jk
  exact mem_union_left _ (witness_of (e := fun i => e (k.succAbove i)) (fun q => lt.ne (by rw [q])) ns z)

/-- Contacts that need the base `k` come from touching pairs at `k`. -/
theorem without {e : Fin 9 → Fin 3 → V} (h : Bases x e) (k : Fin 9) : (contacts x e).card + (around x e k ∅).card ≤ (contacts x fun i => e (k.succAbove i)).card + 8 := by
  classical
  obtain ⟨g, g1, g2⟩ := h.source
  have sub : contacts x e ⊆ contacts x (fun i => e (k.succAbove i)) ∪ (univ.filter fun i => i ≠ k ∧ ¬Marked x e i k).image fun i => g (pr i k) := fun s hs => by
    obtain ⟨⟨i, j⟩, w⟩ := mem_contacts.1 hs
    obtain ⟨tp, gp⟩ := g1 s _ w
    obtain ⟨lt, nm⟩ := mem_touching.1 tp
    obtain ⟨-, ns, a, b, rfl, z⟩ := w
    dsimp only at lt nm ns z gp ⊢
    rw [mem_union]
    by_cases ik : i = k
    · subst ik; exact Or.inr (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, lt.ne', fun m => nm m.symm⟩, by rw [pr, if_neg lt.not_gt]; exact gp⟩)
    by_cases jk : j = k
    · subst jk; exact Or.inr (mem_image.2 ⟨i, mem_filter.2 ⟨mem_univ _, ik, nm⟩, by rw [pr, if_pos lt]; exact gp⟩)
    obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq ik
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq jk
    exact Or.inl (witness_of (e := fun i => e (k.succAbove i)) (fun q => lt.ne (by rw [q])) ns z)
  have s := card_filter_add_card_filter_not (s := univ.filter fun i : Fin 9 => i ≠ k) fun i => Marked x e i k
  have c : (univ.filter fun i : Fin 9 => i ≠ k).card = 8 := by rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  rw [c, filter_filter, filter_filter] at s
  have e1 : around x e k ∅ = univ.filter fun i => i ≠ k ∧ Marked x e i k := by ext i; rw [mem_around]; simp
  have := (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  rw [e1]; omega

/-- **056bp29, part 2.** -/
theorem nineBases (H : EighthFour) (S : EightSearch) (N : NoTriangle) : NineBases := fun V x e h => by
  classical
  have le := h.contacts_le
  have m := marks_nine H N h
  have s := marks_touching (x := x) (e := e)
  have c : (univ.filter fun p : Fin 9 × Fin 9 => p.1 < p.2).card = 36 := by decide
  rw [c] at s
  refine ⟨le, by omega, fun q => ⟨by omega, fun p hp r hr pr' => ?_, h.one_witness (by omega)⟩⟩
  -- every base is on at most one marked pair
  have deg : ∀ k, (around x e k ∅).card ≤ 1 := fun k => by
    have sb := h.sub (Fin.succAbove_right_injective (p := k))
    have E8 := eightBases H S V x _ sb
    have w := without h k
    by_cases c26 : (contacts x fun i => e (k.succAbove i)).card = 26
    · obtain ⟨-, m, σ, τ, ex⟩ := E8.2.2 c26
      have := add_five h k ex; omega
    · have := E8.1.trans E8.2.1; omega
  have one : ∀ k i j, i ≠ k → j ≠ k → Marked x e i k → Marked x e j k → i = j := fun k i j ik jk mi mj =>
    card_le_one.1 (deg k) i (mem_around.2 ⟨ik, by simp, mi⟩) j (mem_around.2 ⟨jk, by simp, mj⟩)
  obtain ⟨l1, m1⟩ := mem_marks.1 hp; obtain ⟨l2, m2⟩ := mem_marks.1 hr
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · exact pr' (Prod.ext k (one p.1 _ _ l1.ne' (k ▸ l2.ne') m1.symm (by rw [k]; exact m2.symm)))
  · have := one p.1 _ _ l1.ne' (by rw [k]; exact l2.ne) m1.symm (by rw [k]; exact m2)
    rw [k, this] at l1; exact lt_asymm l1 l2
  · have := one p.2 _ _ l1.ne (by rw [k]; exact l2.ne') m1 (by rw [k]; exact m2.symm)
    rw [k, this] at l1; exact lt_asymm l1 l2
  · exact pr' (Prod.ext (one p.2 _ _ l1.ne (by rw [k]; exact l2.ne) m1 (by rw [k]; exact m2)) k)

end StrongLinks
