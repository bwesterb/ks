import FourGapGraphs.Block

/-! # A path outside the starting graph joins vertices of one segment only (math-model 107h, section 2)

The text splits the first mark and goes around an intervening one.  Here: two vertices that are in no common segment are separated on the cycle by two marks, and two closed walks, each missing
one of these, would have even length, while together they use the whole odd cycle. -/

open scoped Classical
open SimpleGraph Finset
open OddCycleMoves

namespace FourGapGraphs

variable {W : Type} [Fintype W] {K : SimpleGraph W} {n : ℕ} {f : ℕ → W}

/-- The vertices of the gap that starts at the place `i`, without its two marks. -/
noncomputable def Ins (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) (i : ℕ) : Finset W := {y | Inner K (f i) (f (nxt K n f i)) ((nxt K n f i - i) % 2) y}

/-- **The block of a gap**: the two marks and the vertices on the direct paths between them that have the parity of the arc. -/
noncomputable def Blk (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) (i : ℕ) : Finset W := insert (f i) (insert (f (nxt K n f i)) (Ins K n f i))

/-- From `a` there are walks to the places `i ≤ j` without other marks, and their lengths add up to the parity of `j - i`. -/
def Loc (K : SimpleGraph W) (f : ℕ → W) (a : W) (i j : ℕ) : Prop := ∃ (p : K.Walk a (f i)) (q : K.Walk a (f j)), (∀ v ∈ p.support, Mark K v → v = f i) ∧ (∀ v ∈ q.support, Mark K v → v = f j) ∧
  (p.length + q.length) % 2 = (j - i) % 2

theorem gap_spec {i : ℕ} (h : i ∈ gaps K n f) : i < n ∧ Mark K (f i) ∧ ¬Common K (f i) (f (i + 1)) :=
  ⟨mem_range.1 (mem_filter.1 (mem_filter.1 h).1).1, (mem_filter.1 (mem_filter.1 h).1).2, (mem_filter.1 h).2⟩

theorem ne_places (R : Ring K n f) {s t : ℕ} (hs : s < n) (ht : t ≤ n) (st : s ≠ t) (z : s = 0 → t ≠ n) : f s ≠ f t := by
  intro e
  rcases ht.lt_or_eq with h | h
  · exact st (R.inj _ hs _ h e)
  · rw [h, R.close] at e; exact z (R.inj _ hs 0 (by omega) e) h

theorem sep (R : Ring K n f) {a b : W} {i j i' j' : ℕ} (h1 : i ≤ j) (h2 : j ≤ i') (h3 : i' ≤ j') (h4 : j' ≤ n) (la : Loc K f a i j) (lb : Loc K f b i' j') (Q : K.Walk a b) {m1 m2 : W}
    (M1 : Mark K m1) (M2 : Mark K m2) (q1 : m1 ∉ Q.support) (q2 : m2 ∉ Q.support) (o1 : ∀ k ≤ i, m1 ≠ f k) (o2 : ∀ k, j' ≤ k → k ≤ n → m1 ≠ f k) (o3 : ∀ k, j ≤ k → k ≤ i' → m2 ≠ f k) : False := by
  obtain ⟨a0, a1, x0, x1, pa⟩ := la; obtain ⟨b0, b1, y0, y1, pb⟩ := lb
  obtain ⟨p, p1, p2, -⟩ := R.arc h2 (by omega)
  obtain ⟨q, c1, c2, -⟩ := R.arc (Nat.zero_le i) (by omega)
  obtain ⟨r, r1, r2, -⟩ := R.arc h4 le_rfl
  have e2 := M2.even ((a1.append p).append b0.reverse) Q (fun h => by
    rcases (Walk.mem_support_append_iff _ _).1 h with h | h
    · rcases (Walk.mem_support_append_iff _ _).1 h with h | h
      · exact o3 j le_rfl h2 (x1 _ h M2)
      · obtain ⟨t, t1, t2, e⟩ := p2 _ h; exact o3 t t1 t2 e.symm
    · rw [Walk.support_reverse, List.mem_reverse] at h; exact o3 i' h2 le_rfl (y0 _ h M2)) q2
  have e1 := M1.even ((a0.append q.reverse).append ((r.reverse.copy R.close rfl).append b1.reverse)) Q (fun h => by
    rcases (Walk.mem_support_append_iff _ _).1 h with h | h
    · rcases (Walk.mem_support_append_iff _ _).1 h with h | h
      · exact o1 i le_rfl (x0 _ h M1)
      · rw [Walk.support_reverse, List.mem_reverse] at h; obtain ⟨t, t1, t2, e⟩ := c2 _ h; exact o1 t t2 e.symm
    · rcases (Walk.mem_support_append_iff _ _).1 h with h | h
      · rw [Walk.support_copy, Walk.support_reverse, List.mem_reverse] at h; obtain ⟨t, t1, t2, e⟩ := r2 _ h; exact o2 t t1 t2 e.symm
      · rw [Walk.support_reverse, List.mem_reverse] at h; exact o2 j' le_rfl h4 (y1 _ h M1)) q1
  simp only [Walk.length_append, Walk.length_reverse, Walk.length_copy] at e1 e2
  have := R.odd
  omega

theorem mark_nxt (R : Ring K n f) (m0 : Mark K (f 0)) {i : ℕ} (hi : i < n) : Mark K (f (nxt K n f i)) := by
  rcases (nxt_spec (K := K) (f := f) hi).2.2.1 with e | m
  · rw [e, R.close]; exact m0
  · exact m

/-- With two marks the ends of a gap are different. -/
theorem ne_nxt (R : Ring K n f) (two : 1 < #(places K n f)) {i : ℕ} (hi : i < n) (mi : Mark K (f i)) : f i ≠ f (nxt K n f i) := by
  obtain ⟨h1, h2, h3, h4⟩ := nxt_spec (K := K) (f := f) hi
  refine ne_places R hi h2 (by omega) fun i0 h => ?_
  subst i0
  refine absurd two (not_lt.2 (card_le_one.2 fun a ha b hb => ?_))
  have z : ∀ a ∈ places K n f, a = 0 := fun a ha => by
    by_contra q
    have ha := mem_filter.1 ha
    exact h4 a (by omega) (by rw [h]; exact mem_range.1 ha.1) ha.2
  rw [z a ha, z b hb]

theorem loc_mark (i : ℕ) : Loc K f (f i) i i := ⟨.nil, .nil, fun v h _ => by simpa using h, fun v h _ => by simpa using h, by simp⟩

theorem loc_ins (R : Ring K n f) (m0 : Mark K (f 0)) (two : 1 < #(places K n f)) {i : ℕ} (hi : i < n) (mi : Mark K (f i)) {y : W} (hy : y ∈ Ins K n f i) : Loc K f y i (nxt K n f i) := by
  obtain ⟨p, q, hp, hq, pq⟩ := (mem_filter.1 hy).2.walks (ne_nxt R two hi mi) mi (mark_nxt R m0 hi)
  exact ⟨p, q, hp, hq, pq⟩

theorem ins_not {i : ℕ} {y : W} (hy : y ∈ Ins K n f i) : ¬Mark K y := (mem_filter.1 hy).2.1

/-- Different gaps: no walk without marks joins further vertices of them. -/
theorem apart (R : Ring K n f) (m0 : Mark K (f 0)) (two : 1 < #(places K n f)) {i j : ℕ} (hi : i < n) (hj : j < n) (mi : Mark K (f i)) (mj : Mark K (f j)) (ij : i < j) {y z : W}
    (hy : y ∈ Ins K n f i) (hz : z ∈ Ins K n f j) (Q : K.Walk y z) (q : ∀ v ∈ Q.support, Mark K v → v = y ∨ v = z) : False := by
  obtain ⟨a1, a2, a3, a4⟩ := nxt_spec (K := K) (f := f) hi
  obtain ⟨b1, b2, b3, b4⟩ := nxt_spec (K := K) (f := f) hj
  have nij : nxt K n f i ≤ j := by by_contra k; exact a4 j ij (by omega) mj
  have no : ∀ m, Mark K m → m ∉ Q.support := fun m M h => by
    rcases q m h M with rfl | rfl; exacts [ins_not hy M, ins_not hz M]
  have mn := mark_nxt R m0 hi
  exact sep R a1.le nij b1.le b2 (loc_ins R m0 two hi mi hy) (loc_ins R m0 two hj mj hz) Q mn mi (no _ mn) (no _ mi) (fun k hk => ne_places R (by omega) (by omega) (by omega) (by omega))
    (fun k k1 k2 => ne_places R (by omega) k2 (by omega) (by omega)) fun k k1 k2 => ne_places R hi (by omega) (by omega) (by omega)

/-- In a segment: a gap, or a common edge. -/
def Same (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) (a b : W) : Prop := (∃ i ∈ gaps K n f, a ∈ Blk K n f i ∧ b ∈ Blk K n f i) ∨ Common K a b

theorem Same.symm {a b : W} (h : Same K n f a b) : Same K n f b a := by
  rcases h with ⟨i, hi, h1, h2⟩ | h; exacts [Or.inl ⟨i, hi, h2, h1⟩, Or.inr h.symm]

theorem left_mem (i : ℕ) : f i ∈ Blk K n f i := mem_insert_self _ _
theorem right_mem (i : ℕ) : f (nxt K n f i) ∈ Blk K n f i := mem_insert_of_mem (mem_insert_self _ _)
theorem ins_mem {i : ℕ} {y : W} (h : y ∈ Ins K n f i) : y ∈ Blk K n f i := mem_insert_of_mem (mem_insert_of_mem h)

/-- Next marks are in a segment. -/
theorem consecutive {i : ℕ} (hi : i < n) (mi : Mark K (f i)) : Same K n f (f i) (f (nxt K n f i)) := by
  by_cases g : i ∈ gaps K n f
  · exact Or.inl ⟨i, g, left_mem i, right_mem i⟩
  · have c : Common K (f i) (f (i + 1)) := by
      by_contra c; exact g (mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 hi, mi⟩, c⟩)
    obtain ⟨a1, a2, a3, a4⟩ := nxt_spec (K := K) (f := f) hi
    have : nxt K n f i = i + 1 := by
      by_contra k; exact a4 (i + 1) (by omega) (by omega) c.symm.mark
    rw [this]; exact Or.inr c

/-- The vertices of the starting graph. -/
def Start (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) (a : W) : Prop := Mark K a ∨ ∃ i ∈ gaps K n f, a ∈ Ins K n f i

/-- **The bridge lemma.** -/
theorem bridge (R : Ring K n f) (m0 : Mark K (f 0)) (two : 1 < #(places K n f)) {a b : W} (ab : a ≠ b) (ha : Start K n f a) (hb : Start K n f b) (Q : K.Walk a b)
    (q : ∀ v ∈ Q.support, Mark K v → v = a ∨ v = b) : Same K n f a b := by
  have no : ∀ m, Mark K m → m ≠ a → m ≠ b → m ∉ Q.support := fun m M h1 h2 h => by rcases q m h M with h | h; exacts [h1 h, h2 h]
  -- a further vertex of a gap and a mark
  have mixed : ∀ {a b : W} (i k : ℕ), i ∈ gaps K n f → a ∈ Ins K n f i → k < n → f k = b → Mark K b → (Q : K.Walk a b) → (∀ v ∈ Q.support, Mark K v → v = a ∨ v = b) → Same K n f a b := by
    intro a b i k hi ha hk e mb Q q
    obtain ⟨hi', mi, -⟩ := gap_spec hi
    obtain ⟨a1, a2, a3, a4⟩ := nxt_spec (K := K) (f := f) hi'
    have mn := mark_nxt R m0 hi'
    by_cases s1 : i = k
    · exact Or.inl ⟨i, hi, ins_mem ha, by rw [← e, ← s1]; exact left_mem i⟩
    by_cases s2 : f (nxt K n f i) = b
    · exact Or.inl ⟨i, hi, ins_mem ha, by rw [← s2]; exact right_mem i⟩
    have no : ∀ m, Mark K m → m ≠ b → m ∉ Q.support := fun m M h2 h => by rcases q m h M with h | h; exacts [ins_not ha (h ▸ M), h2 h]
    have la := loc_ins R m0 two hi' mi ha
    have lb : Loc K f b k k := e ▸ loc_mark k
    have n1 : f i ≠ b := fun h => s1 (R.inj _ hi' _ hk (h.trans e.symm))
    exfalso
    rcases Nat.lt_or_gt_of_ne s1 with h | h
    · have l : nxt K n f i < k := by
        rcases Nat.lt_trichotomy (nxt K n f i) k with l | l | l
        · exact l
        · exact absurd (by rw [l, e]) s2
        · exact absurd (e.symm ▸ mb) (a4 k h l)
      exact sep R a1.le l.le le_rfl hk.le la lb Q mn mi (no _ mn s2) (no _ mi n1) (fun t ht => ne_places R (by omega) (by omega) (by omega) (by omega))
        (fun t t1 t2 => ne_places R (by omega) t2 (by omega) (by omega)) fun t t1 t2 => ne_places R hi' (by omega) (by omega) (by omega)
    · refine sep R le_rfl h.le a1.le a2 lb la Q.reverse mi mn (fun h => no _ mi n1 (by simpa using h)) (fun h => no _ mn s2 (by simpa using h)) (fun t ht => ne_places R hi' (by omega) (by omega) (by omega))
        (fun t t1 t2 => ne_places R hi' t2 (by omega) (by omega)) fun t t1 t2 h' => ?_
      by_cases tk : t = k
      · exact s2 (h'.trans (tk ▸ e))
      · exact ne_places R (show t < n by omega) a2 (by omega) (by omega) h'.symm
  -- two marks
  have marks : ∀ {a b : W} (i k : ℕ), i < k → k < n → f i = a → f k = b → Mark K a → Mark K b → (Q : K.Walk a b) → (∀ v ∈ Q.support, Mark K v → v = a ∨ v = b) → Same K n f a b := by
    intro a b i k ik hk ea eb ma mb Q q
    subst ea; subst eb
    obtain ⟨a1, a2, a3, a4⟩ := nxt_spec (K := K) (f := f) (show i < n by omega)
    obtain ⟨b1, b2, b3, b4⟩ := nxt_spec (K := K) (f := f) hk
    have l : nxt K n f i ≤ k := by by_contra l; exact a4 k ik (by omega) mb
    rcases l.eq_or_lt with l | l
    · rw [← l]; exact consecutive (by omega) ma
    by_cases s : i = 0 ∧ nxt K n f k = n
    · have := consecutive (K := K) (f := f) hk mb
      rw [s.2, R.close, ← s.1] at this; exact this.symm
    have no : ∀ m, Mark K m → m ≠ f i → m ≠ f k → m ∉ Q.support := fun m M h1 h2 h => by rcases q m h M with h | h; exacts [h1 h, h2 h]
    have n1 := mark_nxt R m0 (show i < n by omega)
    have n2 := mark_nxt R m0 hk
    exact (sep R le_rfl ik.le le_rfl hk.le (loc_mark i) (loc_mark k) Q n1 n2 (no _ n1 (ne_places R (by omega) (by omega) (by omega) (by omega)) (ne_places R (by omega) (by omega) (by omega) (by omega)))
      (no _ n2 (ne_places R (by omega) b2 (by omega) (by omega)).symm (ne_places R (by omega) b2 (by omega) (by omega)).symm) (fun t ht => ne_places R (by omega) (by omega) (by omega) (by omega))
      (fun t t1 t2 => ne_places R (by omega) t2 (by omega) (by omega)) fun t t1 t2 => (ne_places R (by omega) b2 (by omega) (by omega)).symm).elim
  have q' : ∀ v ∈ Q.reverse.support, Mark K v → v = b ∨ v = a := fun v hv m => (q v (by simpa using hv) m).symm
  rcases ha with ma | ⟨i, hi, ha⟩ <;> rcases hb with mb | ⟨j, hj, hb⟩
  · obtain ⟨i, hi, ei⟩ := R.marks a ma; obtain ⟨k, hk, ek⟩ := R.marks b mb
    rcases Nat.lt_trichotomy i k with h | h | h
    · exact marks i k h hk ei ek ma mb Q q
    · exact absurd (by rw [← ei, ← ek, h]) ab
    · exact (marks k i h hi ek ei mb ma Q.reverse q').symm
  · obtain ⟨i, hi, ei⟩ := R.marks a ma
    exact (mixed j i hj hb hi ei ma Q.reverse q').symm
  · obtain ⟨k, hk, ek⟩ := R.marks b mb
    exact mixed i k hi ha hk ek mb Q q
  · obtain ⟨hi', mi, -⟩ := gap_spec hi; obtain ⟨hj', mj, -⟩ := gap_spec hj
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact (apart R m0 two hi' hj' mi mj h ha hb Q q).elim
    · exact Or.inl ⟨i, hi, ins_mem ha, h ▸ ins_mem hb⟩
    · exact (apart R m0 two hj' hi' mj mi h hb ha Q.reverse q').elim

/-! ### Two neighbours inside the block -/

/-- Another direct path of the same parity, missing an edge that is not common. -/
theorem another {u w : W} (uw : u ≠ w) (mu : Mark K u) (mw : Mark K w) {P : K.Walk u w} (dP : Direct K P) {s : W} {C : K.Walk s s} (hC : C.IsCycle) (odd : Odd C.length)
    {e : Sym2 W} (eC : e ∉ C.edges) : ∃ B : K.Walk u w, Direct K B ∧ B.length % 2 = P.length % 2 ∧ e ∉ B.edges := by
  obtain ⟨a, b, ha, hb, len, meet, ea, eb⟩ := split hC (mu s C hC odd) (mw s C hC odd) uw
  rw [Nat.odd_iff] at odd
  have main : ∀ (B B' : K.Walk u w), B.IsPath → (B.length + B'.length) % 2 = 1 → (∀ v ∈ B.support, v ∈ B'.support → v = u ∨ v = w) → B.length % 2 = P.length % 2 → Direct K B := by
    intro B B' hp o m h
    refine ⟨hp, fun v hv mv => ?_⟩
    obtain ⟨r, Q, q1, q2, -, q4⟩ := odd_cycle _ (P.append B'.reverse) rfl (by rw [Nat.odd_iff, Walk.length_append, Walk.length_reverse]; omega)
    rcases (Walk.mem_support_append_iff _ _).1 (q4 v (mv r Q q1 q2)) with k | k
    · exact dP.2 v k mv
    · rw [Walk.support_reverse, List.mem_reverse] at k; exact m v hv k
  have m' : ∀ v ∈ b.reverse.support, v ∈ a.support → v = u ∨ v = w := fun v h1 h2 => meet v h2 (by simpa using h1)
  have m'' : ∀ v ∈ a.support, v ∈ b.reverse.support → v = u ∨ v = w := fun v h1 h2 => meet v h1 (by simpa using h2)
  by_cases par : a.length % 2 = P.length % 2
  · exact ⟨a, main a b.reverse ha (by rw [Walk.length_reverse]; omega) m'' par, par, fun h => eC (ea e h)⟩
  · have par' : b.reverse.length % 2 = P.length % 2 := by rw [Walk.length_reverse]; omega
    exact ⟨b.reverse, main b.reverse a hb.reverse (by rw [Walk.length_reverse]; omega) m' par', par', fun h => eC (eb e (by simpa using h))⟩

theorem blk_of_path {i : ℕ} {p : K.Walk (f i) (f (nxt K n f i))} (d : Direct K p) (par : p.length % 2 = (nxt K n f i - i) % 2) {v : W} (hv : v ∈ p.support) : v ∈ Blk K n f i := by
  by_cases m : Mark K v
  · rcases d.2 v hv m with rfl | rfl; exacts [left_mem i, right_mem i]
  · exact ins_mem (mem_filter.2 ⟨mem_univ _, m, p, d, par, hv⟩)

theorem blk_two (R : Ring K n f) (m0 : Mark K (f 0)) (two : 1 < #(places K n f)) {i : ℕ} (hi : i ∈ gaps K n f) : ∀ y ∈ Blk K n f i, ∃ a ∈ Blk K n f i, ∃ b ∈ Blk K n f i, a ≠ b ∧ K.Adj y a ∧ K.Adj y b := by
  obtain ⟨hn, mi, nc⟩ := gap_spec hi
  obtain ⟨h1, h2, h3, h4⟩ := nxt_spec (K := K) (f := f) hn
  have mn := mark_nxt R m0 hn
  have ne := ne_nxt R two hn mi
  obtain ⟨P, p1, p2, p3, p4⟩ := R.arc h1.le h2
  have dP : Direct K P := by
    refine ⟨p4 fun ⟨a, b⟩ => ne (by rw [b, R.close, a]), fun v hv mv => ?_⟩
    obtain ⟨k, k1, k2, e⟩ := p2 v hv
    rcases k1.lt_or_eq with k1 | rfl
    · rcases k2.lt_or_eq with k2 | rfl
      · exact absurd (e ▸ mv) (h4 k k1 k2)
      · exact Or.inr e.symm
    · exact Or.inl e.symm
  have onP : ∀ v ∈ P.support, v ∈ Blk K n f i := fun v hv => blk_of_path dP (by rw [p1]) hv
  have miss : ∀ k, i ≤ k → k < nxt K n f i → ∃ B : K.Walk (f i) (f (nxt K n f i)), Direct K B ∧ B.length % 2 = (nxt K n f i - i) % 2 ∧ s(f k, f (k + 1)) ∉ B.edges := by
    intro k k1 k2
    have nk : ¬Common K (f k) (f (k + 1)) := fun c => by
      rcases k1.eq_or_lt with rfl | k1; exacts [nc c, h4 k k1 k2 c.mark]
    obtain ⟨s, C, hC, odd, eC⟩ : ∃ (s : W) (C : K.Walk s s), C.IsCycle ∧ Odd C.length ∧ s(f k, f (k + 1)) ∉ C.edges := by
      by_contra q
      push Not at q
      exact nk ⟨R.adj k (by omega), q⟩
    rw [← p1]; exact another ne mi mn dP hC odd eC
  intro y hy
  rcases mem_insert.1 hy with rfl | hy
  · obtain ⟨B, dB, pB, eB⟩ := miss i le_rfl h1
    have nn : ¬B.Nil := fun h => ne h.eq
    refine ⟨f (i + 1), onP _ (P.snd_mem_support_of_mem_edges (p3 i le_rfl h1)), B.snd, blk_of_path dB pB (Walk.getVert_mem_support _ 1), fun e => eB ?_, R.adj i hn, B.adj_snd nn⟩
    rw [e]; exact B.mk_start_snd_mem_edges nn
  rcases mem_insert.1 hy with rfl | hy
  · obtain ⟨j, hj⟩ : ∃ j, nxt K n f i = j + 1 := ⟨nxt K n f i - 1, by omega⟩
    obtain ⟨B, dB, pB, eB⟩ := miss j (by omega) (by omega)
    have nn : ¬B.Nil := fun h => ne h.eq
    refine ⟨f j, onP _ (P.fst_mem_support_of_mem_edges (p3 j (by omega) (by omega))), B.penultimate, blk_of_path dB pB (Walk.getVert_mem_support _ _), fun e => eB ?_, ?_, (B.adj_penultimate nn).symm⟩
    · rw [e, ← hj]; exact B.mk_penultimate_end_mem_edges nn
    · rw [hj]; exact (R.adj j (by omega)).symm
  · obtain ⟨-, p, d, par, hp⟩ := (mem_filter.1 hy).2
    obtain ⟨k, e, hk⟩ := Walk.mem_support_iff_exists_getVert.1 hp
    have ny := ins_not hy
    have k0 : k ≠ 0 := fun h => ny (by rw [← e, h]; simpa using mi)
    have kl : k ≠ p.length := fun h => ny (by rw [← e, h]; simpa using mn)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k0
    have a1 := p.adj_getVert_succ (show j < p.length by omega)
    have a2 := p.adj_getVert_succ (show j + 1 < p.length by omega)
    refine ⟨p.getVert j, blk_of_path d par (Walk.getVert_mem_support _ _), p.getVert (j + 1 + 1), blk_of_path d par (Walk.getVert_mem_support _ _), fun h => ?_, ?_, ?_⟩
    · have := d.1.getVert_injOn (by simp; omega) (by simp; omega) h; omega
    · rw [← e]; exact a1.symm
    · rw [← e]; exact a2

end FourGapGraphs
