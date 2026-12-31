import SevenAndThree.Checks
import SevenAndThree.Fail

/-!
# 056bp24, section 1: every new base has a good shape

READ THIS.  `Config`: real rays that contain the 21 old rays in exact coordinates.  `exists_shape`: every base of three rays at right angles, whatever rays it shares, has a shape that passed the check
`Good`.  The cases are those of the text: an old ray in the base or not; a ray with two old rays at right angles; single right angles.
-/

open scoped InnerProductSpace
open TriangleRules ThirtyContacts Finset

namespace SevenAndThree

variable {V : Type} {x : V → E} {old : Fin 21 → V} {X Y Z : E} {t C : ℝ}

/-- Real rays `x`, different labels on different lines, and the 21 old rays among them in the coordinates of 056bp23. -/
structure Config (x : V → E) (old : Fin 21 → V) (X Y Z : E) (t C : ℝ) : Prop where
  cubic : Cubic X Y Z t C
  ne_zero : ∀ v, x v ≠ 0
  lines : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v
  has : ∀ i, Has X Y Z t (x (old i)) (coord i)

/-- The old rays that the colour `c` selects. -/
def sel (old : Fin 21 → V) (c : Fin 24) : Set V := {v | ∃ i, v = old i ∧ (pal i).testBit c = false}

/-- Real rays have no four-cycle. -/
theorem noSquare (n0 : ∀ v, x v ≠ 0) (ln : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) : NoSquare (orthGraph x) := fun u v w z uv uw vw uz vz => by
  by_contra wz
  have sw : ∀ {i j}, (orthGraph x).Adj i j → ⟪x j, x i⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h.2
  obtain ⟨r, e⟩ := parallel (indep n0 ln uv) (n0 z) (sw uw) (sw vw) (sw uz) (sw vz)
  exact ln z w (Ne.symm wz) r e

theorem isResidue_cast {n : ℕ} {p : Triple} (h : isResidue n p = true) : (n : ZMod modulus) = ev (rho : ZMod modulus) p := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.dvd_of_emod_eq_zero (of_decide_eq_true h))
  push_cast at this
  simp only [ev]; linear_combination this

theorem isRes (i : Fin 21) : IsRes (residue i) (coord i) := by
  have := residue_ok i
  simp only [Bool.and_eq_true] at this
  exact ⟨isResidue_cast this.1.1, isResidue_cast this.1.2, isResidue_cast this.2⟩

namespace Config
variable (h : Config x old X Y Z t C)
include h

theorem sq : NoSquare (orthGraph x) := noSquare h.ne_zero h.lines

theorem near (i : Fin 21) : Near X Y Z t (x (old i)) (residue i) := ⟨_, h.has i, isRes i⟩

theorem adj_of {v w : V} (e : ⟪x v, x w⟫_ℝ = 0) : (orthGraph x).Adj v w := ⟨fun k => h.ne_zero w (inner_self_eq_zero.1 (k ▸ e)), e⟩

theorem inner (i j : Fin 21) : ⟪x (old i), x (old j)⟫_ℝ = 0 ↔ edge i j = true := (Has.dot h.cubic (h.has i) (h.has j)).trans (edge_dot i j).symm

theorem adj (i j : Fin 21) : (orthGraph x).Adj (old i) (old j) ↔ edge i j = true := ⟨fun a => (h.inner i j).1 a.2, fun e => h.adj_of ((h.inner i j).2 e)⟩

theorem injective : Function.Injective old := by
  have sep : ∀ i j : Fin 21, i ≠ j → ∃ k : Fin 21, edge k i = true ∧ edge k j = false := by decide +kernel
  intro i j e
  by_contra ij
  obtain ⟨k, h1, h2⟩ := sep i j ij
  have := (h.inner k i).2 h1
  rw [e, h.inner, h2] at this; exact absurd this (by decide)

theorem sel_old (i : Fin 21) (c : Fin 24) : old i ∈ sel old c ↔ (pal i).testBit c = false :=
  ⟨fun ⟨j, e, k⟩ => by rw [h.injective e]; exact k, fun k => ⟨i, rfl, k⟩⟩

theorem sel_independent (c : Fin 24) : Independent (orthGraph x) (sel old c) := by
  rintro v ⟨i, rfl, hi⟩ w ⟨j, rfl, hj⟩ a
  rcases pal_edge i j ((h.adj i j).1 a) c with k | k
  · rw [hi] at k; exact absurd k (by decide)
  · rw [hj] at k; exact absurd k (by decide)

/-- An available old ray is selected. -/
theorem selected {i : Fin 21} {c : Fin 24} (a : Available (orthGraph x) (sel old c) (old i)) : old i ∈ sel old c := by
  rw [h.sel_old]
  by_contra k
  obtain ⟨j, e, m⟩ := pal_mate i c (by simpa using k)
  exact a _ ((h.sel_old j c).2 m) ((h.adj i j).2 e)

omit h in
theorem avail_bit {v : Res} {c : ℕ} : ∀ (L : List Res) (M : List ℕ) (acc : ℕ), (avail v acc L M).testBit c = true → acc.testBit c = true ∧ ∀ k, k < L.length → k < M.length → dotN v (L.getD k default) = 0 → (M.getD k 0).testBit c = true
  | [], _, acc => fun e => ⟨by simpa [avail] using e, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | _ :: _, [], acc => fun e => ⟨by simpa [avail] using e, fun k _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | r :: L, a :: M, acc => fun e => by
    rw [avail, force_eq] at e
    obtain ⟨e1, e2⟩ := avail_bit L M _ e
    have both : acc.testBit c = true ∧ (dotN v r = 0 → a.testBit c = true) := by
      cases k : Nat.beq (dotN v r) 0 with
      | true =>
        rw [k] at e1
        have e1 : (acc &&& a).testBit c = true := e1
        rw [Nat.testBit_and, Bool.and_eq_true] at e1; exact ⟨e1.1, fun _ => e1.2⟩
      | false =>
        rw [k] at e1; exact ⟨e1, fun z => by rw [z] at k; exact absurd k (by decide)⟩
    refine ⟨both.1, fun k h1 h2 z => ?_⟩
    cases k with
    | zero => exact both.2 z
    | succ k => exact e2 k (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2) z

/-- The mask `okay` is right. -/
theorem okay_sound {v : V} {r : Res} (hv : Near X Y Z t (x v) r) (c : Fin 24) (e : (okay r).testBit c = true) : Available (orthGraph x) (sel old c) v := by
  rintro o ⟨i, rfl, hi⟩ a
  have := (avail_bit residues palList full e).2 i (i.2.trans_le (by decide)) (i.2.trans_le (by decide)) (Near.dot h.cubic hv (h.near i) a.2)
  change (pal i).testBit c = true at this
  rw [hi] at this; exact absurd this (by decide)

/-- A ray with at most the old ray `i` at a right angle. -/
theorem pal_sound {v : V} {i : Fin 21} (hv : ∀ j, (orthGraph x).Adj v (old j) → j = i) (c : Fin 24) (e : (pal i).testBit c = true) : Available (orthGraph x) (sel old c) v := by
  rintro o ⟨j, rfl, hj⟩ a
  rw [hv j a, e] at hj; exact absurd hj (by decide)

theorem full_sound {v : V} (hv : ∀ j, ¬(orthGraph x).Adj v (old j)) (c : Fin 24) : Available (orthGraph x) (sel old c) v := by
  rintro o ⟨j, rfl, -⟩ a; exact hv j a

end Config

/-! ### Shapes -/

/-- The shape `h` bounds the colours that are lost at the base `T`. -/
structure Shaped (G : SimpleGraph V) (old : Fin 21 → V) (T : Finset V) (h : Shape) : Prop where
  dead : ∀ c, (∀ b ∈ T, ¬Available G (sel old c) b) → c ∈ bits h.1
  forced : ∀ c b, Forced G (sel old c) T b → c ∈ bits h.1 ∪ bits h.2.1
  mark : ∀ b, ∃ m, (m = 0 ∨ m ∈ h.2.2) ∧ ∀ c, Forced G (sel old c) T b → c ∈ bits h.1 ∪ bits m

/-- `T` consists of the three rays `p`, `q`, `r`, pairwise at right angles. -/
structure Three (G : SimpleGraph V) (T : Finset V) (p q r : V) : Prop where
  mem : ∀ v, v ∈ T ↔ v = p ∨ v = q ∨ v = r
  pq : G.Adj p q
  pr : G.Adj p r
  qr : G.Adj q r

theorem Three.swap {G : SimpleGraph V} {T : Finset V} {p q r : V} (h : Three G T p q r) : Three G T p r q := ⟨fun v => (h.mem v).trans (by tauto), h.pr, h.pq, h.qr.symm⟩
theorem Three.rot {G : SimpleGraph V} {T : Finset V} {p q r : V} (h : Three G T p q r) : Three G T q r p := ⟨fun v => (h.mem v).trans (by tauto), h.qr, h.pq.symm, h.pr.symm⟩

theorem three_of {G : SimpleGraph V} {T : Finset V} (h : G.IsNClique 3 T) {p : V} (hp : p ∈ T) : ∃ q r, Three G T p q r := by
  classical
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 h
  have T0 : Three G {a, b, c} a b c := ⟨fun v => by simp, ab, ac, bc⟩
  rcases (T0.mem p).1 hp with rfl | rfl | rfl
  · exact ⟨_, _, T0⟩
  · exact ⟨_, _, T0.rot⟩
  · exact ⟨_, _, T0.rot.rot⟩

theorem mem_part {c : Fin 24} {a b z : ℕ} : c ∈ bits (Nat.land a (Nat.xor full (Nat.lor b z))) ↔ c ∈ bits a ∧ c ∉ bits b ∧ c ∉ bits z := by
  change c ∈ bits (a &&& (full ^^^ (b ||| z))) ↔ _
  rw [bits_and, bits_full, bits_or]; simp [not_or]

/-- Masks of available colours give a shape. -/
theorem shaped_mk {G : SimpleGraph V} {T : Finset V} {p q r : V} (h : Three G T p q r) {a b z : ℕ} {f g k : Bool} (ha : ∀ c : Fin 24, a.testBit c = true → Available G (sel old c) p)
    (hb : ∀ c : Fin 24, b.testBit c = true → Available G (sel old c) q) (hz : ∀ c : Fin 24, z.testBit c = true → Available G (sel old c) r)
    (hf : f = true → ∀ c, Available G (sel old c) p → p ∈ sel old c) (hg : g = true → ∀ c, Available G (sel old c) q → q ∈ sel old c) (hk : k = true → ∀ c, Available G (sel old c) r → r ∈ sel old c) :
    Shaped G old T (shape a b z f g k) := by
  have mp := (h.mem p).2 (Or.inl rfl); have mq := (h.mem q).2 (Or.inr (Or.inl rfl)); have mr := (h.mem r).2 (Or.inr (Or.inr rfl))
  have d : ∀ c : Fin 24, c ∈ bits (shape a b z f g k).1 ↔ c ∉ bits a ∧ c ∉ bits b ∧ c ∉ bits z := fun c => by
    change c ∈ bits (full ^^^ (a ||| b ||| z)) ↔ _
    rw [bits_full, bits_or, bits_or]; simp [not_or, and_assoc]
  -- the part that belongs to one ray
  have one : ∀ {p q r : V} {a b z : ℕ} {f : Bool}, p ∈ T → q ∈ T → r ∈ T → p ≠ q → p ≠ r → (∀ c : Fin 24, b.testBit c = true → Available G (sel old c) q) → (∀ c : Fin 24, z.testBit c = true → Available G (sel old c) r) →
      (f = true → ∀ c, Available G (sel old c) p → p ∈ sel old c) → ∀ c, Forced G (sel old c) T p → (c ∉ bits b ∧ c ∉ bits z) ∧ (c ∈ bits a → c ∈ bits (cond f 0 (Nat.land a (Nat.xor full (Nat.lor b z))))) := by
    intro p q r a b z f mp mq mr pq pr hb hz hf c fo
    have nb : c ∉ bits b := fun e => pq (fo.1.2.2 q mq (hb c (mem_bits.1 e))).symm
    have nz : c ∉ bits z := fun e => pr (fo.1.2.2 r mr (hz c (mem_bits.1 e))).symm
    refine ⟨⟨nb, nz⟩, fun e => ?_⟩
    cases f with
    | true => exact absurd (hf rfl c fo.1.2.1) fo.2
    | false => exact mem_part.2 ⟨e, nb, nz⟩
  have mark : ∀ b', ∃ m, (m = 0 ∨ m ∈ (shape a b z f g k).2.2) ∧ ∀ c, Forced G (sel old c) T b' → c ∈ bits (shape a b z f g k).1 ∪ bits m := fun b' => by
    by_cases e : b' ∈ T
    · rcases (h.mem b').1 e with rfl | rfl | rfl
      · refine ⟨_, Or.inr List.mem_cons_self, fun c fo => ?_⟩
        have o := one (a := a) (f := f) mp mq mr h.pq.ne h.pr.ne hb hz hf c fo
        by_cases k : c ∈ bits a
        · exact mem_union_right _ (o.2 k)
        · exact mem_union_left _ ((d c).2 ⟨k, o.1⟩)
      · refine ⟨_, Or.inr (List.mem_cons_of_mem _ List.mem_cons_self), fun c fo => ?_⟩
        have o := one (a := b) (f := g) mq mp mr h.pq.ne' h.qr.ne ha hz hg c fo
        by_cases k : c ∈ bits b
        · exact mem_union_right _ (o.2 k)
        · exact mem_union_left _ ((d c).2 ⟨o.1.1, k, o.1.2⟩)
      · refine ⟨_, Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), fun c fo => ?_⟩
        have o := one (a := z) (f := k) mr mp mq h.pr.ne' h.qr.ne' ha hb hk c fo
        by_cases k : c ∈ bits z
        · exact mem_union_right _ (o.2 k)
        · exact mem_union_left _ ((d c).2 ⟨o.1.1, o.1.2, k⟩)
    · exact ⟨0, Or.inl rfl, fun c fo => absurd fo.1.1 e⟩
  have u : ∀ m, m ∈ (shape a b z f g k).2.2 → bits m ⊆ bits (shape a b z f g k).2.1 := fun m hm => by
    simp only [shape, List.mem_cons, List.not_mem_nil, or_false] at hm
    change bits m ⊆ bits (_ ||| _ ||| _)
    rw [bits_or, bits_or]
    rcases hm with rfl | rfl | rfl
    · exact fun j hj => mem_union_left _ (mem_union_left _ hj)
    · exact fun j hj => mem_union_left _ (mem_union_right _ hj)
    · exact fun j hj => mem_union_right _ hj
  refine ⟨fun c n => (d c).2 ⟨fun e => n p mp (ha c (mem_bits.1 e)), fun e => n q mq (hb c (mem_bits.1 e)), fun e => n r mr (hz c (mem_bits.1 e))⟩, fun c b' fo => ?_, mark⟩
  obtain ⟨m, hm, k⟩ := mark b'
  have k := k c fo
  rcases hm with rfl | hm
  · rw [show bits 0 = ∅ by decide, union_empty] at k; exact mem_union_left _ k
  · exact union_subset_union_right (u m hm) k

namespace Config
variable (h : Config x old X Y Z t C) {T : Finset V} {p q r : V}
include h

theorem inn {v w : V} (a : (orthGraph x).Adj v w) : ⟪x w, x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact a.2

theorem common_iff {i j : Fin 21} (e : common i j = true) : ∃ o : Fin 21, edge o i = true ∧ edge o j = true := by
  simp only [common, List.any_eq_true, List.mem_range, Bool.and_eq_true] at e
  obtain ⟨o, lt, e⟩ := e; exact ⟨⟨o, lt⟩, e⟩

/-- The two other rays of a base with `p`, `q ⟂ u`, from the residues. -/
theorem near_two (T3 : Three (orthGraph x) T p q r) {P : Res} (hp : Near X Y Z t (x p) P) {u : Fin 21} (pu : p ≠ old u) (qu : (orthGraph x).Adj q (old u)) :
    Near X Y Z t (x q) (crossN P (residue u)) ∧ Near X Y Z t (x r) (crossN P (crossN P (residue u))) := by
  have a := Near.cross h.cubic hp (h.near u) (h.ne_zero q) (indep h.ne_zero h.lines pu) (h.inn T3.pq) qu.2
  exact ⟨a, Near.cross h.cubic hp a (h.ne_zero r) (indep h.ne_zero h.lines T3.pq.ne) (h.inn T3.pr) (h.inn T3.qr)⟩

/-- A hint is an old ray in the base. -/
theorem no_hint (T3 : Three (orthGraph x) T p q r) {P : Vec} (hp : Has X Y Z t (x p) P) {u : Fin 21} (pu : p ≠ old u) (qu : (orthGraph x).Adj q (old u)) (nq : ∀ i, q ≠ old i) (nr : ∀ i, r ≠ old i)
    {o : ℕ} (lt : o < 21) (e : excluded o P u = true) : False := by
  simp only [excluded, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at e
  obtain ⟨e1, e2⟩ := e
  have op := h.adj_of ((Has.dot h.cubic (h.has ⟨o, lt⟩) hp).2 e1)
  rcases e2 with e2 | e2
  · exact nq ⟨o, lt⟩ (h.sq p (old u) q (old ⟨o, lt⟩) pu T3.pq qu.symm op.symm ((h.adj ⟨o, lt⟩ u).2 e2).symm)
  · have hq := Has.cross h.cubic hp (h.has u) (h.ne_zero q) (indep h.ne_zero h.lines pu) (h.inn T3.pq) qu.2
    have oq := h.adj_of ((Has.dot h.cubic (h.has ⟨o, lt⟩) hq).2 e2)
    exact nr ⟨o, lt⟩ (h.sq p q r (old ⟨o, lt⟩) T3.pq.ne T3.pr T3.qr op.symm oq.symm)

theorem of_frame (T3 : Three (orthGraph x) T p q r) {P : Res} (hp : Near X Y Z t (x p) P) {u : Fin 21} (pu : p ≠ old u) (qu : (orthGraph x).Adj q (old u)) {f : Bool}
    (hf : f = true → ∃ i, p = old i) (e : frame P u f = true) : ∃ s, Good s = true ∧ Shaped (orthGraph x) old T s := by
  obtain ⟨hq, hr⟩ := h.near_two T3 hp pu qu
  simp only [frame, forceRes_eq, test_eq] at e
  exact ⟨_, e, shaped_mk T3 (h.okay_sound hp) (h.okay_sound hq) (h.okay_sound hr) (fun k c a => by obtain ⟨i, rfl⟩ := hf k; exact h.selected a) (fun k => absurd k (by decide)) (fun k => absurd k (by decide))⟩

/-- Two old rays in the base. -/
theorem case_two {o o' : Fin 21} (T3 : Three (orthGraph x) T (old o) (old o') r) : ∃ s, Good s = true ∧ Shaped (orthGraph x) old T s := by
  have e := (h.adj o o').1 T3.pq
  have hr := Near.cross h.cubic (h.near o) (h.near o') (h.ne_zero r) (indep h.ne_zero h.lines T3.pq.ne) (h.inn T3.pr) (h.inn T3.qr)
  have g := shapes_two o o' e
  rw [test_eq] at g
  refine ⟨_, g, shaped_mk T3 (h.okay_sound (h.near o)) (h.okay_sound (h.near o')) (h.okay_sound hr) (fun _ c a => h.selected a) (fun _ c a => h.selected a) fun k c a => ?_⟩
  obtain ⟨w, h1, h2⟩ := h.common_iff k
  have : r = old w := h.sq _ _ _ _ T3.pq.ne T3.pr T3.qr ((h.adj w o).2 h1).symm ((h.adj w o').2 h2).symm
  rw [this] at a ⊢; exact h.selected a

/-- One old ray, and a new ray at a right angle to another old ray. -/
theorem case_one {o u : Fin 21} (T3 : Three (orthGraph x) T (old o) q r) (nq : ∀ i, q ≠ old i) (nr : ∀ i, r ≠ old i) (ou : o ≠ u) (qu : (orthGraph x).Adj q (old u)) :
    ∃ s, Good s = true ∧ Shaped (orthGraph x) old T s := by
  have pu : old o ≠ old u := h.injective.ne ou
  rcases shapes_one o u with (e | e | e | e) | e
  · exact absurd e ou
  · exact absurd (h.sq (old o) q r (old u) T3.pq.ne T3.pr T3.qr ((h.adj u o).2 e).symm qu) (nr u)
  · obtain ⟨w, h1, h2⟩ := h.common_iff e
    exact absurd (h.sq (old o) (old u) q (old w) pu T3.pq qu.symm ((h.adj w o).2 h1).symm ((h.adj w u).2 h2).symm) (nq w)
  · exact (h.no_hint T3 (h.has o) pu qu nq nr e (hint1_ok o u e)).elim
  · exact h.of_frame T3 (h.near o) pu qu (fun _ => ⟨o, rfl⟩) e

/-- One old ray, nothing else. -/
theorem case_own {o : Fin 21} (T3 : Three (orthGraph x) T (old o) q r) (hq : ∀ u, (orthGraph x).Adj q (old u) → u = o) (hr : ∀ u, (orthGraph x).Adj r (old u) → u = o) :
    ∃ s, Good s = true ∧ Shaped (orthGraph x) old T s := by
  have g := shapes_own o
  rw [test_eq] at g
  exact ⟨_, g, shaped_mk T3 (h.okay_sound (h.near o)) (h.pal_sound hq) (h.pal_sound hr) (fun _ c a => h.selected a) (fun k => absurd k (by decide)) (fun k => absurd k (by decide))⟩

/-- No old ray, but a ray at right angles to two old rays. -/
theorem case_normal (T3 : Three (orthGraph x) T p q r) (np : ∀ i, p ≠ old i) (nq : ∀ i, q ≠ old i) (nr : ∀ i, r ≠ old i) {i j : Fin 21} (ij : i < j) (pi : (orthGraph x).Adj p (old i)) (pj : (orthGraph x).Adj p (old j)) :
    ∃ s, Good s = true ∧ Shaped (orthGraph x) old T s := by
  have ne := h.injective.ne ij.ne
  have li := indep h.ne_zero h.lines ne
  have hp := Near.cross h.cubic (h.near i) (h.near j) (h.ne_zero p) li pi.2 pj.2
  have hP := Has.cross h.cubic (h.has i) (h.has j) (h.ne_zero p) li pi.2 pj.2
  have nc : ¬(j ≤ i ∨ common i j = true) := by
    rintro (e | e)
    · exact absurd ij (not_lt.2 e)
    · obtain ⟨w, h1, h2⟩ := h.common_iff e
      exact np w (h.sq _ _ _ _ ne pi.symm pj.symm ((h.adj w i).2 h1).symm ((h.adj w j).2 h2).symm)
  have new := (shapes_new i j).resolve_left nc
  by_cases a : ∃ u, (orthGraph x).Adj q (old u)
  · obtain ⟨u, qu⟩ := a
    rcases new u with e | e
    · exact (h.no_hint T3 hP (np u) qu nq nr e ((hint2_ok i j).resolve_left nc u e)).elim
    · exact h.of_frame T3 hp (np u) qu (fun k => absurd k (by decide)) e
  by_cases b : ∃ u, (orthGraph x).Adj r (old u)
  · obtain ⟨u, ru⟩ := b
    rcases new u with e | e
    · exact (h.no_hint T3.swap hP (np u) ru nr nq e ((hint2_ok i j).resolve_left nc u e)).elim
    · exact h.of_frame T3.swap hp (np u) ru (fun k => absurd k (by decide)) e
  · have g := (shapes_alone i j).resolve_left nc
    rw [test_eq] at g
    exact ⟨_, g, shaped_mk T3 (h.okay_sound hp) (fun c _ => h.full_sound (fun j k => a ⟨j, k⟩) c) (fun c _ => h.full_sound (fun j k => b ⟨j, k⟩) c) (fun k => absurd k (by decide)) (fun k => absurd k (by decide))
      (fun k => absurd k (by decide))⟩

/-- `n` is the only old ray at a right angle to `v`, or 21 if there is none. -/
def Single (x : V → E) (old : Fin 21 → V) (v : V) (n : Fin 22) : Prop := (∀ i, (orthGraph x).Adj v (old i) → i.val = n.val) ∧ (n.val < 21 → ∃ i : Fin 21, i.val = n.val ∧ (orthGraph x).Adj v (old i))

theorem single_sound {v : V} {n : Fin 22} (hv : Single x old v n) (c : Fin 24) (e : (pal' n).testBit c = true) : Available (orthGraph x) (sel old c) v := by
  by_cases k : n.val < 21
  · have : pal' n = pal n := by unfold pal'; rw [show Nat.ble 21 n = false from by rw [Bool.eq_false_iff]; exact fun m => absurd (Nat.le_of_ble_eq_true m) (not_le.2 k)]; rfl
    rw [this] at e
    exact h.pal_sound (i := ⟨n, k⟩) (fun j a => Fin.ext (hv.1 j a)) c e
  · exact h.full_sound (fun j a => k (by rw [← hv.1 j a]; exact j.2)) c

theorem single_fits (T3 : Three (orthGraph x) T p q r) (np : ∀ i, p ≠ old i) (nq : ∀ i, q ≠ old i) (nr : ∀ i, r ≠ old i) {m n : Fin 22} (hm : Single x old p m) (hn : Single x old q n) (le : m ≤ n) : fits m n = true := by
  by_cases k : n.val < 21
  · obtain ⟨j, ej, aj⟩ := hn.2 k; obtain ⟨i, ei, ai⟩ := hm.2 (lt_of_le_of_lt le k)
    rw [← ei, ← ej]
    have n1 : i ≠ j := fun e => by subst e; exact nr i (h.sq _ _ _ _ T3.pq.ne T3.pr T3.qr ai aj)
    have n2 : edge i j = false := by
      rw [Bool.eq_false_iff]; intro e
      exact nq i (h.sq p (old j) q (old i) (np j) T3.pq aj.symm ai ((h.adj i j).2 e).symm)
    have n3 : Nat.beq i j = false := by rw [Bool.eq_false_iff]; exact fun e => n1 (Fin.ext (Nat.eq_of_beq_eq_true e))
    simp only [fits, n2, n3, Bool.not_false, Bool.and_true, Bool.or_true]
  · have : Nat.ble 21 n = true := Nat.ble_eq_true_of_le (not_lt.1 k)
    simp only [fits, this, Bool.true_or]

/-- Only single right angles, in increasing order. -/
theorem case_single (T3 : Three (orthGraph x) T p q r) (np : ∀ i, p ≠ old i) (nq : ∀ i, q ≠ old i) (nr : ∀ i, r ≠ old i) {i j k : Fin 22} (hi : Single x old p i) (hj : Single x old q j) (hk : Single x old r k)
    (ij : i ≤ j) (jk : j ≤ k) : ∃ s, Good s = true ∧ Shaped (orthGraph x) old T s := by
  have f1 := h.single_fits T3 np nq nr hi hj ij
  have f2 := h.single_fits T3.swap np nr nq hi hk (ij.trans jk)
  have f3 := h.single_fits T3.rot nq nr np hj hk jk
  have g := ((shapes_single i j).resolve_left (by rw [f1]; simp [not_lt.2 ij]) k).resolve_left (by rw [f2, f3]; simp [not_lt.2 jk])
  rw [test_eq] at g
  exact ⟨_, g, shaped_mk T3 (h.single_sound hi) (h.single_sound hj) (h.single_sound hk) (fun k => absurd k (by decide)) (fun k => absurd k (by decide)) (fun k => absurd k (by decide))⟩

/-- **Section 1**: every base has a good shape. -/
theorem exists_shape (hT : (orthGraph x).IsNClique 3 T) : ∃ s, Good s = true ∧ Shaped (orthGraph x) old T s := by
  by_cases a : ∃ o, old o ∈ T
  · obtain ⟨o, ho⟩ := a
    obtain ⟨q, r, T3⟩ := three_of hT ho
    by_cases b : ∃ i, q = old i
    · obtain ⟨i, rfl⟩ := b; exact h.case_two T3
    by_cases c : ∃ i, r = old i
    · obtain ⟨i, rfl⟩ := c; exact h.case_two T3.swap
    push Not at b c
    by_cases d : ∃ u, o ≠ u ∧ (orthGraph x).Adj q (old u)
    · obtain ⟨u, ou, qu⟩ := d; exact h.case_one T3 b c ou qu
    by_cases e : ∃ u, o ≠ u ∧ (orthGraph x).Adj r (old u)
    · obtain ⟨u, ou, ru⟩ := e; exact h.case_one T3.swap c b ou ru
    push Not at d e
    exact h.case_own T3 (fun u k => by_contra fun n => d u (Ne.symm n) k) (fun u k => by_contra fun n => e u (Ne.symm n) k)
  · push Not at a
    have no : ∀ v ∈ T, ∀ i, v ≠ old i := fun v hv i e => a i (e ▸ hv)
    by_cases b : ∃ p ∈ T, ∃ i j, i < j ∧ (orthGraph x).Adj p (old i) ∧ (orthGraph x).Adj p (old j)
    · obtain ⟨p, hp, i, j, ij, pi, pj⟩ := b
      obtain ⟨q, r, T3⟩ := three_of hT hp
      exact h.case_normal T3 (no p hp) (no q ((T3.mem q).2 (Or.inr (Or.inl rfl)))) (no r ((T3.mem r).2 (Or.inr (Or.inr rfl)))) ij pi pj
    · push Not at b
      have si : ∀ v ∈ T, ∃ n, Single x old v n := fun v hv => by
        by_cases e : ∃ i, (orthGraph x).Adj v (old i)
        · obtain ⟨i, hi⟩ := e
          refine ⟨i.castSucc, fun j hj => ?_, fun _ => ⟨i, rfl, hi⟩⟩
          rcases lt_trichotomy i j with l | l | l
          · exact absurd hj (b v hv i j l hi)
          · rw [l]; rfl
          · exact absurd hi (b v hv j i l hj)
        · exact ⟨Fin.last 21, fun j hj => absurd ⟨j, hj⟩ e, fun k => absurd k (lt_irrefl _)⟩
      obtain ⟨p, hp⟩ : T.Nonempty := card_pos.1 (by rw [hT.card_eq]; norm_num)
      obtain ⟨q, r, T3⟩ := three_of hT hp
      have hq := (T3.mem q).2 (Or.inr (Or.inl rfl)); have hr := (T3.mem r).2 (Or.inr (Or.inr rfl))
      obtain ⟨j, sj⟩ := si q hq; obtain ⟨k, sk⟩ := si r hr; obtain ⟨i, si⟩ := si p hp
      have np := no p hp; have nq := no q hq; have nr := no r hr
      rcases le_total i j with ij | ij <;> rcases le_total j k with jk | jk <;> rcases le_total i k with ik | ik
      · exact h.case_single T3 np nq nr si sj sk ij jk
      · exact h.case_single T3 np nq nr si sj sk ij jk
      · exact h.case_single T3.swap np nr nq si sk sj ik jk
      · exact h.case_single T3.rot.rot nr np nq sk si sj ik ij
      · exact h.case_single T3.rot.swap nq np nr sj si sk ij ik
      · exact h.case_single T3.rot nq nr np sj sk si jk ik
      · exact h.case_single T3.rot.rot.swap nr nq np sk sj si jk ij
      · exact h.case_single T3.rot.rot.swap nr nq np sk sj si jk ij

end Config
end SevenAndThree
