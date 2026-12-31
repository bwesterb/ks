import DirectContacts.Forest

/-! # Section 3: the supporting bases of six paths; at least six of them -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths PathsGenerate

namespace DirectContacts

variable {V : Type} {f : Fin 3 → E} {x : V → E}

/-- The pair of two different labels in increasing order. -/
def pairOf (a y : Fin 4) (h : a ≠ y) : Pairs 4 := if q : a < y then ⟨(a, y), q⟩ else ⟨(y, a), lt_of_le_of_ne (not_lt.1 q) h.symm⟩

theorem pairOf_inj : ∀ a y y' (h : a ≠ y) (h' : a ≠ y'), pairOf a y h = pairOf a y' h' → y = y' := by decide

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Two pairs without `m` have a common label `a`, and the three pairs with `a` are these two and `a, m`. -/
theorem common : ∀ (m : Fin 4) (p q : Pairs 4), p ≠ q → p.1.1 ≠ m → p.1.2 ≠ m → q.1.1 ≠ m → q.1.2 ≠ m →
    ∃ a, a ≠ m ∧ ∀ y (h : a ≠ y), y = m ∨ pairOf a y h = p ∨ pairOf a y h = q := by decide

section
variable (hf : IsAxes f) (h0 : ∀ v, Off f (x v))
include hf h0

theorem missing_spec {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) : ∀ v ∈ t, octant f (x v) ≠ missing f x t := by
  classical
  have : ∃ m, ∀ v ∈ t, octant f (x v) ≠ m := by
    by_contra! hn
    have h1 : t.image (fun v => octant f (x v)) = Finset.univ := Finset.eq_univ_of_forall fun m => by
      obtain ⟨v, hv, e⟩ := hn m; exact Finset.mem_image.2 ⟨v, hv, e⟩
    have h2 := Finset.card_image_le (s := t) (f := fun v => octant f (x v))
    rw [h1, ht.card_eq, Finset.card_univ, Fintype.card_fin] at h2
    omega
  obtain ⟨m, hm⟩ := this
  rw [missing_eq hf h0 ht hm]; exact hm

end

/-- A choice of six paths for the octants of a generic frame, in a system of rays, with bases of three rays. -/
structure Setting (f : Fin 3 → E) (x : V → E) (T : Set (Finset V)) (k : Pairs 4 → ℕ) (a b : Pairs 4 → ℕ → V) (F : Pairs 4 → ℕ → Finset V) : Prop where
  rays : IsRays x
  axes : IsAxes f
  off : ∀ v, Off f (x v)
  triples : ∀ t ∈ T, (orthGraph x).IsNClique 3 t
  paths : Choice (orthGraph x) T (coloring axes off) k a b F

namespace Setting

variable {T : Set (Finset V)} {k : Pairs 4 → ℕ} {a b : Pairs 4 → ℕ → V} {F : Pairs 4 → ℕ → Finset V}

section
variable (H : Setting f x T k a b F)
include H

theorem clique {p : Pairs 4} {i : ℕ} (hi : i ≤ k p) : (orthGraph x).IsNClique 3 (F p i) := H.triples _ ((H.paths p).base i hi)

theorem pos (p : Pairs 4) : 0 < k p := (H.paths p).pos

theorem label_a {p : Pairs 4} {i : ℕ} (hi : i < k p) : octant f (x (a p i)) = p.1.1 := ((H.paths p).inA i hi).1

theorem label_b {p : Pairs 4} {i : ℕ} (hi : i < k p) : octant f (x (b p i)) = p.1.2 := ((H.paths p).inB i hi).1

theorem miss_first (p : Pairs 4) : missing f x (F p 0) = p.1.2 :=
  missing_eq H.axes H.off (H.clique (Nat.zero_le _)) fun v hv e => (H.paths p).first v hv e

theorem miss_last (p : Pairs 4) : missing f x (F p (k p)) = p.1.1 := missing_eq H.axes H.off (H.clique le_rfl) fun v hv e => (H.paths p).last v hv e

/-- An inner base misses neither label of its path. -/
theorem miss_inner {p : Pairs 4} {i : ℕ} (h1 : 0 < i) (h2 : i < k p) : p.1.1 ≠ missing f x (F p i) ∧ p.1.2 ≠ missing f x (F p i) := by
  have s := missing_spec H.axes H.off (H.clique h2.le)
  constructor
  · rw [← H.label_a h2]; exact s _ ((H.paths p).inA i h2).2
  · have q := (H.paths p).inB (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at q
    rw [← H.label_b (p := p) (i := i - 1) (by omega)]; exact s _ q.2

theorem direct {p : Pairs 4} (h : k p = 1) : Direct f x (F p 0) (a p 0) (F p 1) (b p 0) where
  base := H.clique (Nat.zero_le _)
  base' := H.clique h.ge
  mem := ((H.paths p).inA 0 (H.pos p)).2
  mem' := ((H.paths p).inB 0 (H.pos p)).2
  right := ((H.paths p).contact 0 (H.pos p)).2
  miss v hv := by rw [H.label_b (H.pos p)]; exact fun e => (H.paths p).first v hv e
  miss' v hv := by rw [H.label_a (H.pos p)]; exact fun e => (H.paths p).last v (h ▸ hv) e

theorem indep (i : Fin 4) : Independent (orthGraph x) (cls (coloring H.axes H.off) i) := cls_independent _ i

theorem bases_ne {p : Pairs 4} {i j : ℕ} (hi : i ≤ k p) (hj : j ≤ k p) (e : F p i = F p j) : i = j :=
  (H.paths p).bases_ne (fun t ht => (H.triples t ht).isClique) (H.indep _) i hi j hj e

/-- **The contacts of different paths are different as pairs of bases.** -/
theorem jumps {p q : Pairs 4} (h : p ≠ q) {i j : ℕ} (hi : i < k p) (hj : j < k q) : s(F p i, F p (i + 1)) ≠ s(F q j, F q (j + 1)) := fun e =>
  Set.disjoint_left.1 (jumps_disjoint (noSquare H.rays) (fun t ht => (H.triples t ht).isClique) (fun t ht => (H.triples t ht).card_eq.ge) (pairs_ne h)
    (H.paths p) (H.paths q)) ⟨i, hi, rfl⟩ ⟨j, hj, e⟩

/-- Also within one path. -/
theorem jumps_self {p : Pairs 4} {i j : ℕ} (hi : i < k p) (hj : j < k p) (e : s(F p i, F p (i + 1)) = s(F p j, F p (j + 1))) : i = j := by
  rcases Sym2.eq_iff.1 e with ⟨e1, -⟩ | ⟨e1, e2⟩
  · exact H.bases_ne hi.le hj.le e1
  · have := H.bases_ne hi.le hj e1
    have := H.bases_ne hi hj.le e2
    omega

/-- **The contact at the end of the path with the labels `m`, `y`**: `e` is the end base that misses `m`, `t'` the next one; it misses `y` if the path is direct
and is an inner base otherwise. -/
theorem end_jump (m y : Fin 4) (h : m ≠ y) : ∃ i j, i ≤ k (pairOf m y h) ∧ j ≤ k (pairOf m y h) ∧ missing f x (F (pairOf m y h) i) = m ∧
    (∃ r < k (pairOf m y h), s(F (pairOf m y h) i, F (pairOf m y h) j) = s(F (pairOf m y h) r, F (pairOf m y h) (r + 1))) ∧
    ((k (pairOf m y h) = 1 ∧ missing f x (F (pairOf m y h) j) = y) ∨ (0 < j ∧ j < k (pairOf m y h))) := by
  have pos := H.pos (pairOf m y h)
  have m1 := H.miss_first (pairOf m y h)
  have m2 := H.miss_last (pairOf m y h)
  have e : pairOf m y h = (if q : m < y then ⟨(m, y), q⟩ else ⟨(y, m), lt_of_le_of_ne (not_lt.1 q) h.symm⟩) := rfl
  generalize pairOf m y h = p at *
  by_cases q : m < y
  · rw [dite_eq_left q] at e
    have e1 : p.1.1 = m := by rw [e]
    have e2 : p.1.2 = y := by rw [e]
    refine ⟨k p, k p - 1, le_rfl, by omega, m2.trans e1, ⟨k p - 1, by omega, by rw [show k p - 1 + 1 = k p by omega]; exact Sym2.eq_swap⟩, ?_⟩
    by_cases c : k p = 1
    · exact Or.inl ⟨c, by rw [c]; exact m1.trans e2⟩
    · exact Or.inr ⟨by omega, by omega⟩
  · rw [dite_eq_right q] at e
    have e1 : p.1.2 = m := by rw [e]
    have e2 : p.1.1 = y := by rw [e]
    refine ⟨0, 1, by omega, pos, m1.trans e1, ⟨0, pos, rfl⟩, ?_⟩
    by_cases c : k p = 1
    · exact Or.inl ⟨c, by rw [c] at m2; exact m2.trans e2⟩
    · exact Or.inr ⟨by omega, by omega⟩

end

/-- The supporting bases as a finite set. -/
def bases [DecidableEq V] (k : Pairs 4 → ℕ) (F : Pairs 4 → ℕ → Finset V) : Finset (Finset V) :=
  Finset.univ.biUnion fun p => (Finset.range (k p + 1)).image (F p)

theorem mem_bases [DecidableEq V] {t : Finset V} : t ∈ bases k F ↔ ∃ p, ∃ i ≤ k p, t = F p i := by
  simp only [bases, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun ⟨p, i, hi, e⟩ => ⟨p, i, hi, e.symm⟩, fun ⟨p, i, hi, e⟩ => ⟨p, i, hi, e.symm⟩⟩

theorem supporting_eq [DecidableEq V] : supporting k F = (bases k F : Set (Finset V)) := by
  ext t; exact mem_bases.symm

section
variable [DecidableEq V] (H : Setting f x T k a b F)
include H

omit H in
theorem F_mem {p : Pairs 4} {i : ℕ} (hi : i ≤ k p) : F p i ∈ bases k F := mem_bases.2 ⟨p, i, hi, rfl⟩

/-- **One more base than direct paths.** -/
theorem direct_lt : (Finset.univ.filter fun p => k p = 1).card + 1 ≤ (bases k F).card := by
  have := card_direct (ι := {p // k p = 1}) H.axes H.off (S := bases k F) ⟨_, F_mem (p := ⟨(0, 1), by decide⟩) (Nat.zero_le _)⟩
    (t := fun p => F p.1 0) (t' := fun p => F p.1 1) (u := fun p => a p.1 0) (w := fun p => b p.1 0) (fun p => H.direct p.2)
    (fun p q e => by
      rw [H.label_a (H.pos _), H.label_b (H.pos _), H.label_a (H.pos _), H.label_b (H.pos _)] at e
      by_contra ne
      exact pairs_ne (fun h => ne (Subtype.ext h)) e)
    (fun p => F_mem (Nat.zero_le _)) fun p => F_mem p.2.ge
  rwa [Fintype.card_subtype] at this

/-- The number of supporting bases that miss the label `m`. -/
noncomputable def cnt (f : Fin 3 → E) (x : V → E) (k : Pairs 4 → ℕ) (F : Pairs 4 → ℕ → Finset V) (m : Fin 4) : ℕ := by
  classical exact ((bases k F).filter fun t => missing f x t = m).card

omit H in
theorem cnt_sum : cnt f x k F 0 + cnt f x k F 1 + cnt f x k F 2 + cnt f x k F 3 = (bases k F).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := missing f x) (t := Finset.univ) (fun _ _ => by simp), Fin.sum_univ_four]; rfl

theorem cnt_pos (m : Fin 4) : 1 ≤ cnt f x k F m := by
  classical
  obtain ⟨y, hy⟩ : ∃ y, m ≠ y := by revert m; decide
  obtain ⟨i, _, hi, -, e, -⟩ := H.end_jump m y hy
  exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨F_mem hi, e⟩⟩

/-- **An inner base that is the only one with its missing label needs six bases**: it has two contacts on its path and is an end of three others. -/
theorem inner_unique {p : Pairs 4} {i : ℕ} (h1 : 0 < i) (h2 : i < k p)
    (one : ∀ t ∈ bases k F, missing f x t = missing f x (F p i) → t = F p i) : 6 ≤ (bases k F).card := by
  have mi := H.miss_inner h1 h2
  generalize hm : missing f x (F p i) = m at mi one
  choose r j hr hj e ex alt using fun y : {y : Fin 4 // m ≠ y} => H.end_jump m y.1 y.2
  have er : ∀ y : {y : Fin 4 // m ≠ y}, F (pairOf m y.1 y.2) (r y) = F p i := fun y => one _ (F_mem (hr y)) (e y)
  have hp : ∀ y : {y : Fin 4 // m ≠ y}, pairOf m y.1 y.2 ≠ p := by
    rintro ⟨y, hy⟩ rfl
    revert mi; clear * -
    revert m y; decide
  -- the five neighbours
  let g : {y : Fin 4 // m ≠ y} ⊕ Bool → Finset V := Sum.elim (fun y => F (pairOf m y.1 y.2) (j y)) fun c => if c then F p (i + 1) else F p (i - 1)
  have g1 : ∀ c : Bool, ∃ q < k p, s(F p i, if c then F p (i + 1) else F p (i - 1)) = s(F p q, F p (q + 1)) := by
    rintro (_ | _)
    · exact ⟨i - 1, by omega, by rw [show i - 1 + 1 = i by omega]; exact Sym2.eq_swap⟩
    · exact ⟨i, h2, rfl⟩
  have g2 : ∀ y : {y : Fin 4 // m ≠ y}, ∃ q < k (pairOf m y.1 y.2), s(F p i, F (pairOf m y.1 y.2) (j y)) = s(F (pairOf m y.1 y.2) q, F (pairOf m y.1 y.2) (q + 1)) := fun y => by
    have := ex y; rwa [er y] at this
  have inj : Function.Injective g := by
    rintro (y | c) (y' | c') e
    · obtain ⟨q, hq, e1⟩ := g2 y
      obtain ⟨q', hq', e2⟩ := g2 y'
      by_contra ne
      refine H.jumps (fun h => ne (congrArg _ (Subtype.ext (pairOf_inj _ _ _ _ _ h)))) hq hq' ?_
      rw [← e1, ← e2]; exact congrArg (fun z => s(F p i, z)) e
    · obtain ⟨q, hq, e1⟩ := g2 y
      obtain ⟨q', hq', e2⟩ := g1 c'
      refine (H.jumps (hp y) hq hq' ?_).elim
      rw [← e1, ← e2]; exact congrArg (fun z => s(F p i, z)) e
    · obtain ⟨q, hq, e1⟩ := g1 c
      obtain ⟨q', hq', e2⟩ := g2 y'
      refine (H.jumps (hp y') hq' hq ?_).elim
      rw [← e1, ← e2]; exact congrArg (fun z => s(F p i, z)) e.symm
    · have : F p (i - 1) ≠ F p (i + 1) := fun h => by have := H.bases_ne (by omega) (by omega) h; omega
      rcases c with _ | _ <;> rcases c' with _ | _
      · rfl
      · exact (this e).elim
      · exact (this e.symm).elim
      · rfl
  have mem : ∀ z, g z ∈ (bases k F).erase (F p i) := by
    rintro (y | c)
    · obtain ⟨q, hq, e1⟩ := g2 y
      refine Finset.mem_erase.2 ⟨fun h => ?_, F_mem (hj y)⟩
      rw [show F (pairOf m y.1 y.2) (j y) = F p i from h] at e1
      rcases Sym2.eq_iff.1 e1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        (have := H.bases_ne (p := pairOf m y.1 y.2) (by omega) (by omega) (a1.symm.trans a2); omega)
    · rcases c with _ | _
      · exact Finset.mem_erase.2 ⟨fun h => by have := H.bases_ne (p := p) (by omega) (by omega) h; omega, F_mem (by omega)⟩
      · exact Finset.mem_erase.2 ⟨fun h => by have := H.bases_ne (p := p) (by omega) (by omega) h; omega, F_mem (by omega)⟩
  have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := (bases k F).erase (F p i)) g (fun z _ => mem z) inj.injOn
  have c5 : Fintype.card ({y : Fin 4 // m ≠ y} ⊕ Bool) = 5 := by clear * -; revert m; decide
  rw [Finset.card_univ, c5, Finset.card_erase_of_mem (F_mem h2.le)] at this
  omega

/-- With at most five bases an inner base shares its missing label with another base. -/
theorem inner_double (h5 : (bases k F).card ≤ 5) {p : Pairs 4} {i : ℕ} (h1 : 0 < i) (h2 : i < k p) : 2 ≤ cnt f x k F (missing f x (F p i)) := by
  classical
  by_contra c
  have := H.inner_unique h1 h2 fun t ht e => by
    refine Finset.card_le_one.1 (not_lt.1 c) t (Finset.mem_filter.2 ⟨ht, e⟩) _ (Finset.mem_filter.2 ⟨F_mem h2.le, rfl⟩)
  omega

/-- **At least six supporting bases.** -/
theorem six : 6 ≤ (bases k F).card := by
  classical
  by_contra h5
  have h5 : (bases k F).card ≤ 5 := by omega
  have sum := cnt_sum (f := f) (x := x) (k := k) (F := F)
  have p0 := H.cnt_pos 0
  have p1 := H.cnt_pos 1
  have p2 := H.cnt_pos 2
  have p3 := H.cnt_pos 3
  -- only one label is missing twice, and no label three times
  have le2 : ∀ m, cnt f x k F m ≤ 2 := fun m => by fin_cases m <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  have uni : ∀ m m', 2 ≤ cnt f x k F m → 2 ≤ cnt f x k F m' → m = m' := fun m m' h h' => by
    fin_cases m <;> fin_cases m' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h h' ⊢ <;> omega
  -- at most one path is not direct
  have one : ∀ p q, k p ≠ 1 → k q ≠ 1 → p = q := by
    intro p q hp hq
    by_contra ne
    have kp := H.pos p
    have kq := H.pos q
    have dp := H.inner_double h5 (p := p) (i := 1) one_pos (by omega)
    have dq := H.inner_double h5 (p := q) (i := 1) one_pos (by omega)
    have mp := H.miss_inner (p := p) (i := 1) one_pos (by omega)
    have mq := H.miss_inner (p := q) (i := 1) one_pos (by omega)
    rw [← uni _ _ dp dq] at mq
    generalize missing f x (F p 1) = m at *
    obtain ⟨c, cm, hc⟩ := common m p q ne mp.1 mp.2 mq.1 mq.2
    have c1 : cnt f x k F c ≤ 1 := by
      by_contra h
      exact cm (uni _ _ (by omega) dp)
    choose r j hr hj e ex alt using fun y : {y : Fin 4 // c ≠ y} => H.end_jump c y.1 y.2
    have same : ∀ y y' : {y : Fin 4 // c ≠ y}, F (pairOf c y.1 y.2) (r y) = F (pairOf c y'.1 y'.2) (r y') := fun y y' =>
      Finset.card_le_one.1 c1 _ (Finset.mem_filter.2 ⟨F_mem (hr y), e y⟩) _ (Finset.mem_filter.2 ⟨F_mem (hr y'), e y'⟩)
    have mis : ∀ y : {y : Fin 4 // c ≠ y}, missing f x (F (pairOf c y.1 y.2) (j y)) = m := fun y => by
      rcases alt y with ⟨k1, h⟩ | ⟨h1, h2⟩
      · rcases hc y.1 y.2 with q' | q' | q'
        · exact h.trans q'
        · rw [q'] at k1; exact (hp k1).elim
        · rw [q'] at k1; exact (hq k1).elim
      · exact uni _ _ (H.inner_double h5 h1 h2) dp
    have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := (bases k F).filter fun t => missing f x t = m)
      (fun y : {y : Fin 4 // c ≠ y} => F (pairOf c y.1 y.2) (j y)) (fun y _ => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨F_mem (hj y), mis y⟩))
      fun y _ y' _ (h : F (pairOf c y.1 y.2) (j y) = F (pairOf c y'.1 y'.2) (j y')) => by
        by_contra ne
        obtain ⟨q, hq, e1⟩ := ex y
        obtain ⟨q', hq', e2⟩ := ex y'
        exact H.jumps (fun h => ne (Subtype.ext (pairOf_inj _ _ _ _ _ h))) hq hq' (by rw [← e1, ← e2, same y y', h])
    have c3 : Fintype.card {y : Fin 4 // c ≠ y} = 3 := by clear * -; revert c; decide
    rw [Finset.card_univ, c3] at this
    exact absurd (this.trans (le2 m)) (by omega)
  have h1 : (Finset.univ.filter fun p : Pairs 4 => ¬k p = 1).card ≤ 1 := Finset.card_le_one.2 fun p hp q hq =>
    one p q (by simpa using hp) (by simpa using hq)
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Pairs 4))) fun p => k p = 1
  have h3 := H.direct_lt
  have c6 : (Finset.univ : Finset (Pairs 4)).card = 6 := by decide
  omega

end

end Setting

end DirectContacts
