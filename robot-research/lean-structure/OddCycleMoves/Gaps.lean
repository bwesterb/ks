import OddCycleMoves.Odd

/-! # Two different gaps use different vertices, each at least four (math-model 107g, section 3)

The text orders the marks by splitting the first one and uses the two-path form of Menger's theorem.  Here both are replaced by parity: a closed walk that misses a mark has even
length; and a gap with at most three further vertices would be a forest, in which paths are unique. -/

open scoped Classical
open SimpleGraph Finset

namespace OddCycleMoves

variable {W : Type} {K : SimpleGraph W}

/-- Along a walk that avoids `m` the labels off `m` alternate. -/
theorem Off.parity {m : W} {c : W → Bool} (o : Off K m c) {s t : W} (p : K.Walk s t) (h : m ∉ p.support) : p.length % 2 = if c s = c t then 0 else 1 := by
  induction p with
  | nil => simp
  | @cons a b d e r ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at h
    have i := ih h.2
    have ne := o a b e (Ne.symm h.1) fun k => h.2 (k ▸ r.start_mem_support)
    rw [Walk.length_cons, Nat.add_mod, i]
    revert ne; cases c a <;> cases c b <;> cases c d <;> decide

/-- A closed walk of two parts that misses a mark is even. -/
theorem Mark.even {m s t : W} (h : Mark K m) (p q : K.Walk s t) (hp : m ∉ p.support) (hq : m ∉ q.support) : p.length % 2 = q.length % 2 := by
  obtain ⟨c, o⟩ := (mark_iff m).1 h
  rw [o.parity p hp, o.parity q hq]

/-! ### One odd cycle, by places -/

/-- An odd cycle, as places `0, ..., n` with `f n = f 0`. -/
structure Ring (K : SimpleGraph W) (n : ℕ) (f : ℕ → W) : Prop where
  odd : n % 2 = 1
  three : 3 ≤ n
  close : f n = f 0
  adj : ∀ i < n, K.Adj (f i) (f (i + 1))
  inj : ∀ i < n, ∀ j < n, f i = f j → i = j
  /-- every mark is on it -/
  marks : ∀ v, Mark K v → ∃ i < n, f i = v
  /-- every move is on it -/
  commons : ∀ v w, Common K v w → ∃ i < n, s(f i, f (i + 1)) = s(v, w)

theorem ring_of {u : W} {p : K.Walk u u} (hp : p.IsCycle) (odd : Odd p.length) : Ring K p.length p.getVert where
  odd := Nat.odd_iff.1 odd
  three := hp.three_le_length
  close := by simp
  adj i hi := p.adj_getVert_succ hi
  inj i hi j hj e := hp.getVert_injOn' (by simp; omega) (by simp; omega) e
  marks v hv := by
    obtain ⟨i, e, hi⟩ := Walk.mem_support_iff_exists_getVert.1 (hv u p hp odd)
    rcases hi.lt_or_eq with h | h
    · exact ⟨i, h, e⟩
    · exact ⟨0, by have := hp.three_le_length; omega, by rw [← e, h]; simp⟩
  commons v w h := by
    obtain ⟨i, hi, e⟩ := (Walk.mk_mem_edges_iff_exists p).1 (h.2 u p hp odd)
    exact ⟨i, hi, e⟩

variable {n : ℕ} {f : ℕ → W}

/-- The arc from place `i` to place `j`. -/
theorem Ring.arc (R : Ring K n f) {i j : ℕ} (ij : i ≤ j) (jn : j ≤ n) : ∃ p : K.Walk (f i) (f j), p.length = j - i ∧ (∀ v ∈ p.support, ∃ k, i ≤ k ∧ k ≤ j ∧ f k = v) ∧
    (∀ k, i ≤ k → k < j → s(f k, f (k + 1)) ∈ p.edges) ∧ (¬(i = 0 ∧ j = n) → p.IsPath) := by
  induction j, ij using Nat.le_induction with
  | base => exact ⟨.nil, by simp, fun v hv => ⟨i, le_rfl, le_rfl, ((Walk.mem_support_nil_iff).1 hv).symm⟩, fun k h1 h2 => absurd h1 (by omega), fun _ => .nil⟩
  | succ j ij ih =>
    obtain ⟨p, h1, h2, h3, h4⟩ := ih (by omega)
    refine ⟨p.concat (R.adj j (by omega)), by rw [Walk.length_concat, h1]; omega, fun v hv => ?_, fun k k1 k2 => ?_, fun ne => ?_⟩
    · simp only [Walk.support_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · obtain ⟨k, a, b, e⟩ := h2 v hv; exact ⟨k, a, by omega, e⟩
      · exact ⟨j + 1, by omega, le_rfl, rfl⟩
    · simp only [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
      rcases Nat.lt_succ_iff_lt_or_eq.1 k2 with h | rfl
      exacts [Or.inl (h3 k k1 h), Or.inr rfl]
    · refine (h4 (by omega)).concat (fun hv => ?_) _
      obtain ⟨k, a, b, e⟩ := h2 _ hv
      by_cases jn' : j + 1 = n
      · rw [jn', R.close] at e
        have := R.inj k (by omega) 0 (by omega) e; omega
      · have := R.inj k (by omega) (j + 1) (by omega) e; omega

/-- **No vertex that is no mark reaches three marks without passing another mark.** -/
theorem Ring.three_marks (R : Ring K n f) {i j k : ℕ} (ij : i < j) (jk : j < k) (kn : k < n) (mi : Mark K (f i)) (mj : Mark K (f j)) (mk : Mark K (f k)) {y : W}
    (a : ∃ p : K.Walk y (f i), ∀ v ∈ p.support, Mark K v → v = f i) (b : ∃ p : K.Walk y (f j), ∀ v ∈ p.support, Mark K v → v = f j)
    (c : ∃ p : K.Walk y (f k), ∀ v ∈ p.support, Mark K v → v = f k) : False := by
  obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b; obtain ⟨c, hc⟩ := c
  have ne : ∀ {s t}, s < n → t < n → s ≠ t → f s ≠ f t := fun hs ht st e => st (R.inj _ hs _ ht e)
  obtain ⟨p, p1, p2, -⟩ := R.arc ij.le (by omega)
  obtain ⟨q, q1, q2, -⟩ := R.arc jk.le (by omega)
  obtain ⟨r, r1, r2, -⟩ := R.arc kn.le le_rfl
  obtain ⟨s, s1, s2, -⟩ := R.arc (Nat.zero_le i) (by omega)
  have e1 := mk.even (a.append p) b (fun h => by
    rcases (Walk.mem_support_append_iff _ _).1 h with h | h
    · exact ne kn (by omega) (by omega) (ha _ h mk)
    · obtain ⟨t, t1, t2, e⟩ := p2 _ h; exact ne (by omega) kn (by omega) e) fun h => ne kn (by omega) (by omega) (hb _ h mk)
  have e2 := mi.even (b.append q) c (fun h => by
    rcases (Walk.mem_support_append_iff _ _).1 h with h | h
    · exact ne (by omega) (by omega) (by omega) (hb _ h mi)
    · obtain ⟨t, t1, t2, e⟩ := q2 _ h; exact ne (by omega) (by omega) (by omega) e) fun h => ne (by omega) kn (by omega) (hc _ h mi)
  have e3 := mj.even ((c.append r).append (s.copy R.close.symm rfl)) a (fun h => by
    rcases (Walk.mem_support_append_iff _ _).1 h with h | h
    · rcases (Walk.mem_support_append_iff _ _).1 h with h | h
      · exact ne (by omega) kn (by omega) (hc _ h mj)
      · obtain ⟨t, t1, t2, e⟩ := r2 _ h
        rcases t2.lt_or_eq with t2 | rfl
        · exact ne t2 (by omega) (by omega) e
        · rw [R.close] at e; exact ne (by omega) (by omega) (by omega) e
    · rw [Walk.support_copy] at h
      obtain ⟨t, t1, t2, e⟩ := s2 _ h; exact ne (by omega) (by omega) (by omega) e) fun h => ne (by omega) (by omega) (by omega) (ha _ h mj)
  simp only [Walk.length_append, Walk.length_copy] at e1 e2 e3
  have := R.odd
  omega

/-! ### The vertices of a gap -/

/-- A path from `u` to `w` that meets no other mark. -/
def Direct (K : SimpleGraph W) {u w : W} (p : K.Walk u w) : Prop := p.IsPath ∧ ∀ v ∈ p.support, Mark K v → v = u ∨ v = w

/-- The vertices that are no marks on such paths whose length has the parity `q`. -/
def Inner (K : SimpleGraph W) (u w : W) (q : ℕ) (y : W) : Prop := ¬Mark K y ∧ ∃ p : K.Walk u w, Direct K p ∧ p.length % 2 = q ∧ y ∈ p.support

/-- From such a vertex there are walks to both ends, each without another mark. -/
theorem Inner.walks {u w y : W} {q : ℕ} (h : Inner K u w q y) (uw : u ≠ w) (mu : Mark K u) (mw : Mark K w) : ∃ (a : K.Walk y u) (b : K.Walk y w), (∀ v ∈ a.support, Mark K v → v = u) ∧
    (∀ v ∈ b.support, Mark K v → v = w) ∧ (a.length + b.length) % 2 = q := by
  obtain ⟨ny, p, ⟨hp, d⟩, hq, hy⟩ := h
  have yu : y ≠ u := fun e => ny (e ▸ mu)
  have yw : y ≠ w := fun e => ny (e ▸ mw)
  refine ⟨(p.takeUntil y hy).reverse, p.dropUntil y hy, fun v hv m => ?_, fun v hv m => ?_, ?_⟩
  · rw [Walk.support_reverse, List.mem_reverse] at hv
    rcases d v (p.support_takeUntil_subset_support hy hv) m with e | rfl
    · exact e
    · exact absurd hv (Walk.endpoint_notMem_support_takeUntil hp hy yw.symm)
  · rcases d v (p.support_dropUntil_subset_support hy hv) m with rfl | e
    · have : v ∉ (p.dropUntil y hy).support := by
        have h1 := Walk.endpoint_notMem_support_takeUntil (p := p.reverse) hp.reverse (by simpa using hy) yu.symm
        intro h2
        have sp := p.take_spec hy
        have nd := hp.support_nodup
        rw [← sp, Walk.support_append] at nd
        have h3 : v ∈ (p.takeUntil y hy).support := Walk.start_mem_support _
        have h4 : v ∈ (p.dropUntil y hy).support.tail := by
          rw [← Walk.cons_tail_support, List.mem_cons] at h2; exact h2.resolve_left yu.symm
        exact (List.nodup_append'.1 nd).2.2 h3 h4
      exact absurd hv this
    · exact e
  · rw [Walk.length_reverse, ← Walk.length_append, Walk.take_spec, hq]

/-- No triangle and no four-cycle. -/
structure Girth (K : SimpleGraph W) : Prop where
  tri : ∀ a b c, K.Adj a b → K.Adj b c → K.Adj a c → False
  sq : ∀ a b c d, a ≠ c → b ≠ d → K.Adj a b → K.Adj b c → K.Adj c d → K.Adj d a → False

/-- **A cycle through `u` and `w`** consists of two paths with only these two vertices in common. -/
theorem split {s u w : W} {C : K.Walk s s} (hC : C.IsCycle) (hu : u ∈ C.support) (hw : w ∈ C.support) (uw : u ≠ w) : ∃ (a : K.Walk u w) (b : K.Walk w u), a.IsPath ∧ b.IsPath ∧
    a.length + b.length = C.length ∧ (∀ v ∈ a.support, v ∈ b.support → v = u ∨ v = w) ∧ (∀ e ∈ a.edges, e ∈ C.edges) ∧ ∀ e ∈ b.edges, e ∈ C.edges := by
  have hD := hC.rotate hu
  have ed : ∀ e, e ∈ (C.rotate u hu).edges ↔ e ∈ C.edges := fun e => (C.rotate_edges u hu).perm.mem_iff
  have len : (C.rotate u hu).length = C.length := by
    rw [← Walk.length_edges, ← Walk.length_edges]; exact (C.rotate_edges u hu).perm.length_eq
  have wD : w ∈ (C.rotate u hu).support := by
    obtain ⟨e, he, we⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hC.not_nil).1 hw
    exact (Walk.mem_support_iff_exists_mem_edges_of_not_nil hD.not_nil).2 ⟨e, (ed e).2 he, we⟩
  revert hD ed len wD
  generalize C.rotate u hu = D
  intro hD ed len wD
  have sp := D.take_spec wD
  have n1 : ¬(D.takeUntil w wD).Nil := fun h => uw h.eq
  have n2 : ¬(D.dropUntil w wD).Nil := fun h => uw h.eq.symm
  have hD' : ((D.takeUntil w wD).append (D.dropUntil w wD)).IsCycle := sp.symm ▸ hD
  refine ⟨D.takeUntil w wD, D.dropUntil w wD, hD'.isPath_of_append_left n2, hD'.isPath_of_append_right n1, by rw [← Walk.length_append, sp, len], fun v h1 h2 => ?_,
    fun e he => (ed e).1 (D.edges_takeUntil_subset_edges wD he), fun e he => (ed e).1 (D.edges_dropUntil_subset_edges wD he)⟩
  by_contra k
  rw [not_or] at k
  have nd := hD'.support_nodup
  rw [Walk.tail_support_append] at nd
  rw [← Walk.cons_tail_support, List.mem_cons] at h1 h2
  exact (List.nodup_append'.1 nd).2.2 (h1.resolve_left k.1) (h2.resolve_left k.2)

end OddCycleMoves
