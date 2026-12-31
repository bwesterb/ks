import MarkovOrbit.System
/-! Section 4: a test with the dominance rule outside `V` gives a colouring unless a violation belongs to the system. -/
open EqualProducts
namespace MarkovOrbit

/-! ### Finite incidences of section 2 -/

def pt (n : Nat) : Nat := Nat.shiftLeft 1 n

theorem edges_ok : all 61 (fun n => all 61 fun m => cond (od n m) (edges.contains (Nat.lor (pt n) (pt m))) true) = true := by
  decide +kernel
theorem bases_ok : all 61 (fun n => all 61 fun m => cond (od n m) (all 61 fun l => cond (od n l) (cond (od m l)
    (bases.contains (Nat.lor (pt n) (Nat.lor (pt m) (pt l)))) true) true) true) = true := by decide +kernel
/-- A ray 3-36 has all its neighbours among the first 61. -/
theorem nbV : all 37 (fun n => cond (Nat.ble 3 n) (all 133 fun m => cond (od n m) (Nat.ble (Nat.succ m) 61) true) true) = true := by
  decide +kernel
/-- No right angles inside `Z`. -/
theorem nbZ : all 61 (fun n => cond (Nat.ble 37 n) (all 61 fun m => cond (od n m) (Nat.ble (Nat.succ m) 37) true) true) = true := by
  decide +kernel
/-- A ray of `Z` has at most two neighbours in `V`. -/
theorem twoZ : all 61 (fun n => cond (Nat.ble 37 n) (all 37 fun p => cond (od n p) (all 37 fun l => cond (od n l) (cond (od p l)
    (all 37 fun r => cond (od n r) (Bool.or (Nat.beq r p) (Nat.beq r l)) true) true) true) true) true) = true := by decide +kernel
/-- Two neighbours of a ray of `Z` outside `V`, at a right angle: one in `H`, one in `W`. -/
theorem sideZ : all 61 (fun n => cond (Nat.ble 37 n) (all 133 fun m => cond (od n m) (all 133 fun l => cond (od n l) (cond (od m l)
    (Bool.or (Nat.ble (Nat.succ m) 61) (Bool.or (Nat.ble (Nat.succ l) 61) (Bool.or (cond (Nat.ble (Nat.succ m) 85) (Nat.ble 85 l) false)
      (cond (Nat.ble (Nat.succ l) 85) (Nat.ble 85 m) false)))) true) true) true) true) = true := by decide +kernel
theorem inZ : ∀ n ∈ List.range 61, 37 ≤ n → ∀ i, tv n i ≠ 0 := by decide +kernel

theorem cT {a b : Bool} : cond a b true = true ↔ (a = true → b = true) := by cases a <;> simp

/-! ### Violations -/

/-- What a test `c` proves about the records: a violation belongs to the system. -/
def Viol {W : Type} (y : W → R3) (c : Nat) : Prop :=
  (∃ e ∈ edges, sub e c = true ∧ ∀ i, bit (Nat.lor e (Nat.shiftLeft (Nat.land e mZ) 24)) i = true → Rc y i) ∨
    ∃ e ∈ bases, Nat.land e c = 0 ∧ ∀ i, bit e i = true → Rc y i

/-- The bits of a test for the axis `a`: on the axes only `a`, on `Z` the dominance rule. -/
structure Valid (a : Fin 3) (c : Nat) : Prop where
  ax : ∀ i, i < 3 → (bit c i = true ↔ i = a.val)
  z : ∀ i, 37 ≤ i → i < 61 → (bit c i = true ↔ bit (ent domT 133 m133 a.val) i = true)

theorem bit_mZ {i : ℕ} (h : bit mZ i = true) : 37 ≤ i ∧ i < 61 := by
  by_cases q : i < 61
  · have : ∀ i ∈ List.range 61, bit mZ i = true → 37 ≤ i := by decide +kernel
    exact ⟨this i (List.mem_range.2 q) h, q⟩
  · rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : mZ < 2 ^ 61) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
    cases h

theorem bit_shift {x i : ℕ} (h : bit (Nat.shiftLeft x 24) i = true) : 24 ≤ i ∧ bit x (i - 24) = true := by
  rw [bit_iff] at h ⊢
  have h : (x <<< 24).testBit i = true := h
  rw [Nat.testBit_shiftLeft] at h; simpa using h

variable {W : Type} {y : W → R3} {a : Fin 3} {c : Nat}

theorem no_edge (no : ¬Viol y c) {n m : ℕ} (hn : n < 37) (hm : m < 61) (o : od n m = true) (pn : Pres y n) (pm : Pres y m)
    (bn : bit c n = true) (bm : bit c m = true) (mk : 37 ≤ m → Mark y m) : False := by
  have t := all_iff (all_iff edges_ok n (by omega)) m hm
  rw [cT] at t
  have t := List.contains_iff_mem.1 (t o)
  refine no (.inl ⟨_, t, sub_iff.2 fun i hi => ?_, fun i hi => ?_⟩)
  · rcases bit_lor.1 hi with h | h <;> rw [← bit_one.1 h] <;> assumption
  · rcases bit_lor.1 hi with h | h
    · rcases bit_lor.1 h with h | h <;> rw [← bit_one.1 h]
      exacts [.inl ⟨by omega, pn⟩, .inl ⟨hm, pm⟩]
    · obtain ⟨i24, h⟩ := bit_shift h
      obtain ⟨h1, h2⟩ := bit_land.1 h
      have r := bit_mZ h2
      rcases bit_lor.1 h1 with h | h
      · have := bit_one.1 h; omega
      · have := bit_one.1 h
        exact .inr ⟨by omega, this ▸ mk (by omega)⟩

theorem some_base (no : ¬Viol y c) {n m l : ℕ} (hn : n < 61) (hm : m < 61) (hl : l < 61) (o1 : od n m = true) (o2 : od n l = true)
    (o3 : od m l = true) (pn : Pres y n) (pm : Pres y m) (pl : Pres y l) : bit c n = true ∨ bit c m = true ∨ bit c l = true := by
  by_contra q
  push Not at q
  have t := all_iff (all_iff bases_ok n hn) m hm
  rw [cT] at t
  have t := all_iff (t o1) l hl
  rw [cT, cT] at t
  have t := List.contains_iff_mem.1 (t o2 o3)
  refine no (.inr ⟨_, t, ?_, fun i hi => ?_⟩)
  · apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    by_contra z
    have z := bit_iff.2 (Bool.not_eq_false _ ▸ z)
    obtain ⟨z1, z2⟩ := bit_land.1 z
    rcases bit_lor.1 z1 with h | h
    · rw [← bit_one.1 h] at z2; exact q.1 z2
    · rcases bit_lor.1 h with h | h <;> rw [← bit_one.1 h] at z2
      exacts [q.2.1 z2, q.2.2 z2]
  · rcases bit_lor.1 hi with h | h
    · rw [← bit_one.1 h]; exact .inl ⟨hn, pn⟩
    · rcases bit_lor.1 h with h | h <;> rw [← bit_one.1 h]
      exacts [.inl ⟨hm, pm⟩, .inl ⟨hl, pl⟩]

/-! ### The colouring -/

/-- The corrections of section 4: a ray of `Z` without a mark, at a right angle to a selected ray of `V` that is present. -/
def Off (y : W → R3) (c : Nat) (v : R3) : Prop :=
  ∃ z, On v z ∧ 37 ≤ z ∧ z < 61 ∧ ¬Mark y z ∧ ∃ p, p < 37 ∧ Pres y p ∧ bit c p = true ∧ od z p = true
/-- The colouring: the bits of the test on `V`, outside `V` the rays with dominant coordinate `a`, with the corrections. -/
def Sel (y : W → R3) (a : Fin 3) (c : Nat) (v : R3) : Prop :=
  (∃ n, n < 37 ∧ On v n ∧ bit c n = true) ∨ ((∀ n, On v n → 37 ≤ n) ∧ Do a v ∧ ¬Off y c v)

theorem sel_V {v : R3} {n : ℕ} (h : On v n) (hn : n < 37) : Sel y a c v ↔ bit c n = true := by
  constructor
  · rintro (⟨m, -, h', b⟩ | ⟨h', -⟩)
    · rwa [h.uniq h']
    · have := h' n h; omega
  · exact fun b => .inl ⟨n, hn, h, b⟩

variable (S : Sys y) (V : Valid a c) (no : ¬Viol y c)
include S V no

theorem pair_VE {v w : W} (e : dot (y v) (y w) = 0) {p : ℕ} (hp : p < 37) (op : On (y v) p) (bp : bit c p = true)
    (hw : ∀ n, On (y w) n → 37 ≤ n) (hD : Do a (y w)) (nof : ¬Off y c (y w)) : False := by
  by_cases p3 : p < 3
  · -- an axis
    have pa := (V.ax p p3).1 bp
    subst pa
    obtain ⟨j, k, d⟩ := ex_D a
    have z : ∀ j, j ≠ a → y v j = 0 := fun j hj => (op.zero j).2 (by rw [axis_tv, ite_eq_right hj])
    have z' : y v a ≠ 0 := fun h => by
      have := (op.zero a).1 h; rw [axis_tv] at this; simp at this
    rw [d.dot, z j d.1.symm, z k d.2.1.symm] at e
    have wa : y w a = 0 := by
      have : y v a * y w a = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left z'
    rw [Do.D d, wa] at hD
    nlinarith [sq_nonneg (y w j), sq_nonneg (y w k)]
  · obtain ⟨m, om, -⟩ := neighbour op (by omega) (by omega) (S.ne w) (S.int w) e
    have o := (op.od om).2 e
    have t := all_iff nbV p hp
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t (by omega)) m om.1
    rw [cT, Nat.ble_eq] at t
    have m61 : m < 61 := t o
    have m37 := hw m om
    have bm : bit c m = true := (V.z m m37 m61).2 ((om.dom a).2 hD)
    by_cases k : Mark y m
    · exact no_edge no hp m61 o ⟨v, op⟩ ⟨w, om⟩ bp bm fun _ => k
    · exact nof ⟨m, om, m37, m61, k, p, hp, ⟨v, op⟩, bp, by rw [od_comm]; exact o⟩

theorem pair_ok {v w : W} (h1 : Sel y a c (y v)) (h2 : Sel y a c (y w)) : dot (y v) (y w) ≠ 0 := by
  intro e
  rcases h1 with ⟨p, hp, op, bp⟩ | ⟨hv, dv, ov⟩
  · rcases h2 with ⟨q, hq, oq, bq⟩ | ⟨hw, dw, ow⟩
    · exact no_edge no hp (by omega) ((op.od oq).2 e) ⟨v, op⟩ ⟨w, oq⟩ bp bq fun h => by omega
    · exact pair_VE S V no e hp op bp hw dw ow
  · rcases h2 with ⟨q, hq, oq, bq⟩ | ⟨hw, dw, ow⟩
    · exact pair_VE S V no ((dot_comm _ _).trans e) hq oq bq hv dv ov
    · exact dv.not_orth dw e

/-- A base with a ray 3-36. -/
theorem base_V {u v w : W} (e1 : dot (y u) (y v) = 0) (e2 : dot (y u) (y w) = 0) (e3 : dot (y v) (y w) = 0) {p : ℕ} (p3 : 3 ≤ p)
    (hp : p < 37) (op : On (y u) p) : Sel y a c (y u) ∨ Sel y a c (y v) ∨ Sel y a c (y w) := by
  by_contra q
  push Not at q
  have nb : ∀ {w : W}, dot (y u) (y w) = 0 → ∃ m, m < 61 ∧ On (y w) m ∧ od p m = true := by
    intro w e
    obtain ⟨m, om, -⟩ := neighbour op p3 (by omega) (S.ne w) (S.int w) e
    have o := (op.od om).2 e
    have t := all_iff nbV p hp
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t p3) m om.1
    rw [cT, Nat.ble_eq] at t
    exact ⟨m, t o, om, o⟩
  obtain ⟨m, hm, om, pm⟩ := nb e1
  obtain ⟨l, hl, ol, pl⟩ := nb e2
  have ml := (om.od ol).2 e3
  have bp : ¬bit c p = true := fun b => q.1 ((sel_V op hp).2 b)
  -- a selected ray of `Z` is only turned off because of another ray of the base
  have key : ∀ {v w : W} {m l : ℕ}, m < 61 → l < 61 → On (y v) m → On (y w) l → od p m = true → od p l = true → od m l = true →
      ¬Sel y a c (y v) → ¬Sel y a c (y w) → ¬bit c m = true := by
    intro v w m l hm hl om ol pm pl ml n1 n2 b
    by_cases m37 : m < 37
    · exact n1 ((sel_V om m37).2 b)
    have dv : Do a (y v) := (om.dom a).1 ((V.z m (by omega) hm).1 b)
    have off : Off y c (y v) := by
      by_contra no
      exact n1 (.inr ⟨fun n h => by rw [← om.uniq h]; omega, dv, no⟩)
    obtain ⟨z, oz, -, -, -, r, hr, -, br, or⟩ := off
    have := om.uniq oz; subst this
    have l37 : l < 37 := by
      have t := all_iff nbZ m hm
      rw [cT, Nat.ble_eq] at t
      have t := all_iff (t (by omega)) l hl
      rw [cT, Nat.ble_eq] at t
      exact t ml
    have t := all_iff twoZ m hm
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t (by omega)) p hp
    rw [cT] at t
    have t := all_iff (t (by rw [od_comm]; exact pm)) l l37
    rw [cT, cT] at t
    have t := all_iff (t ml pl) r hr
    rw [cT, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at t
    rcases t or with rfl | rfl
    · exact bp br
    · exact n2 ((sel_V ol l37).2 br)
  rcases some_base no (by omega) hm hl pm pl ml ⟨u, op⟩ ⟨v, om⟩ ⟨w, ol⟩ with b | b | b
  · exact bp b
  · exact key hm hl om ol pm pl ml q.2.1 q.2.2 b
  · exact key hl hm ol om pl pm (by rw [od_comm]; exact ml) q.2.2 q.2.1 b

omit V no in
/-- The mark of a ray of `Z` in a base whose two other rays lie outside `V`. -/
theorem mark_of {u v w : W} (e1 : dot (y u) (y v) = 0) (e2 : dot (y u) (y w) = 0) (e3 : dot (y v) (y w) = 0) {z : ℕ} (z37 : 37 ≤ z)
    (hz : z < 61) (oz : On (y u) z) (hv : ∀ n, On (y v) n → 37 ≤ n) (hw : ∀ n, On (y w) n → 37 ≤ n) : Mark y z := by
  have nb : ∀ {w : W}, dot (y u) (y w) = 0 → (∀ n, On (y w) n → 37 ≤ n) → ∃ m, 61 ≤ m ∧ On (y w) m ∧ od z m = true := by
    intro w e hw
    obtain ⟨m, om, -⟩ := neighbour oz (by omega) (by omega) (S.ne w) (S.int w) e
    have o := (oz.od om).2 e
    refine ⟨m, ?_, om, o⟩
    by_contra q
    have t := all_iff nbZ z hz
    rw [cT, Nat.ble_eq] at t
    have t := all_iff (t z37) m (by omega)
    rw [cT, Nat.ble_eq] at t
    have := t o; have := hw m om; omega
  obtain ⟨m, hm, om, zm⟩ := nb e1 hv
  obtain ⟨l, hl, ol, zl⟩ := nb e2 hw
  have ml := (om.od ol).2 e3
  have t := all_iff sideZ z hz
  rw [cT, Nat.ble_eq] at t
  have t := all_iff (t z37) m om.1
  rw [cT] at t
  have t := all_iff (t zm) l ol.1
  rw [cT, cT, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, cnd, cnd, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq,
    Nat.ble_eq] at t
  refine ⟨⟨z37, hz, u, oz⟩, ?_⟩
  rcases t zl ml with h | h | h | h
  · omega
  · omega
  · exact ⟨m, l, ⟨hm, h.1⟩, h.2, ⟨v, om⟩, ⟨w, ol⟩, zm, zl, ml⟩
  · exact ⟨l, m, ⟨hl, h.1⟩, h.2, ⟨w, ol⟩, ⟨v, om⟩, zl, zm, by rw [od_comm]; exact ml⟩

omit V no in
/-- Three rays outside `V` that form a base. -/
theorem base_E {u v w : W} (e1 : dot (y u) (y v) = 0) (e2 : dot (y u) (y w) = 0) (e3 : dot (y v) (y w) = 0)
    (hu : ∀ n, On (y u) n → 37 ≤ n) (hv : ∀ n, On (y v) n → 37 ≤ n) (hw : ∀ n, On (y w) n → 37 ≤ n) :
    Sel y a c (y u) ∨ Sel y a c (y v) ∨ Sel y a c (y w) := by
  obtain ⟨i, di⟩ := exists_dom (S.ne u) (S.int u) hu
  obtain ⟨j, dj⟩ := exists_dom (S.ne v) (S.int v) hv
  obtain ⟨k, dk⟩ := exists_dom (S.ne w) (S.int w) hw
  have ij : i ≠ j := fun h => di.not_orth (h ▸ dj) e1
  have ik : i ≠ k := fun h => di.not_orth (h ▸ dk) e2
  have jk : j ≠ k := fun h => dj.not_orth (h ▸ dk) e3
  have key : ∀ {u v w : W}, dot (y u) (y v) = 0 → dot (y u) (y w) = 0 → dot (y v) (y w) = 0 → (∀ n, On (y u) n → 37 ≤ n) →
      (∀ n, On (y v) n → 37 ≤ n) → (∀ n, On (y w) n → 37 ≤ n) → Do a (y u) → Sel y a c (y u) := by
    intro u v w e1 e2 e3 hu hv hw d
    refine .inr ⟨hu, d, ?_⟩
    rintro ⟨z, oz, z37, z61, nm, -⟩
    exact nm (mark_of S e1 e2 e3 z37 z61 oz hv hw)
  rcases (show D i j k from ⟨ij, ik, jk⟩).cov a with rfl | rfl | rfl
  · exact .inl (key e1 e2 e3 hu hv hw di)
  · exact .inr (.inl (key ((dot_comm _ _).trans e1) e3 e2 hv hu hw dj))
  · exact .inr (.inr (key ((dot_comm _ _).trans e2) ((dot_comm _ _).trans e3) e1 hw hu hv dk))

omit no in
/-- An axis and two rays of its plane, both outside `V`. -/
theorem base_A {u v w : W} {i : Fin 3} (hu : Ax i (y u)) (hv : Pl i (y v)) (hw : Pl i (y w)) (e3 : dot (y v) (y w) = 0)
    (kv : ∀ n, On (y v) n → 37 ≤ n) (kw : ∀ n, On (y w) n → 37 ≤ n) : Sel y a c (y u) ∨ Sel y a c (y v) ∨ Sel y a c (y w) := by
  by_cases ia : i = a
  · exact .inl ((sel_V (on_axis hu) (by omega)).2 ((V.ax _ (by omega)).2 (by rw [ia])))
  obtain ⟨j, dj⟩ := exists_dom (S.ne v) (S.int v) kv
  obtain ⟨k, dk⟩ := exists_dom (S.ne w) (S.int w) kw
  have jk : j ≠ k := fun h => dj.not_orth (h ▸ dk) e3
  have ne : ∀ {v : R3} {j : Fin 3}, Pl i v → Do j v → i ≠ j := by
    rintro v j h d rfl
    obtain ⟨k, l, d'⟩ := ex_D i
    rw [Do.D d', h.1] at d; nlinarith [sq_nonneg (v k), sq_nonneg (v l)]
  have key : ∀ {v : W}, Pl i (y v) → (∀ n, On (y v) n → 37 ≤ n) → Do a (y v) → Sel y a c (y v) := by
    intro v h k d
    refine .inr ⟨k, d, ?_⟩
    rintro ⟨z, oz, z37, z61, -⟩
    exact inZ z (List.mem_range.2 z61) z37 i ((oz.zero i).1 h.1)
  rcases (show D i j k from ⟨ne hv dj, ne hw dk, jk⟩).cov a with e | e | e
  · exact absurd e.symm ia
  · exact .inr (.inl (key hv kv (e ▸ dj)))
  · exact .inr (.inr (key hw kw (e ▸ dk)))

theorem base_ok {u v w : W} (e1 : dot (y u) (y v) = 0) (e2 : dot (y u) (y w) = 0) (e3 : dot (y v) (y w) = 0) :
    Sel y a c (y u) ∨ Sel y a c (y v) ∨ Sel y a c (y w) := by
  have e1' := (dot_comm (y v) (y u)).trans e1; have e2' := (dot_comm (y w) (y u)).trans e2; have e3' := (dot_comm (y w) (y v)).trans e3
  by_cases q1 : ∃ p, 3 ≤ p ∧ p < 37 ∧ On (y u) p
  · obtain ⟨p, p3, hp, op⟩ := q1; exact base_V S V no e1 e2 e3 p3 hp op
  by_cases q2 : ∃ p, 3 ≤ p ∧ p < 37 ∧ On (y v) p
  · obtain ⟨p, p3, hp, op⟩ := q2; have := base_V S V no e1' e3 e2 p3 hp op; tauto
  by_cases q3 : ∃ p, 3 ≤ p ∧ p < 37 ∧ On (y w) p
  · obtain ⟨p, p3, hp, op⟩ := q3; have := base_V S V no e2' e3' e1 p3 hp op; tauto
  have out : ∀ {v : W}, (¬∃ p, 3 ≤ p ∧ p < 37 ∧ On (y v) p) → (∀ i, ¬Ax i (y v)) → ∀ n, On (y v) n → 37 ≤ n := by
    intro v q h n o
    by_contra k
    by_cases n3 : 3 ≤ n
    · exact q ⟨n, n3, by omega, o⟩
    · refine h ⟨n, by omega⟩ ⟨fun z => ?_, fun j hj => (o.zero j).2 ?_⟩
      · have := (o.zero _).1 z
        have t := axis_tv ⟨n, by omega⟩ ⟨n, by omega⟩
        rw [t] at this; simp at this
      · have t := axis_tv ⟨n, by omega⟩ j
        rw [t, ite_eq_right hj]
  have pa : ∀ {v : R3} {i}, Pl i v → ∀ j, ¬Ax j v := by
    intro v i h j h'
    obtain ⟨k, l, d⟩ := ex_D i
    by_cases e : k = j
    · exact h.2 l d.2.1.symm (h'.2 l (e ▸ d.2.2.symm))
    · exact h.2 k d.1.symm (h'.2 k e)
  have ia : ∀ {v : R3}, In v → ∀ j, ¬Ax j v := by
    intro v h j h'
    obtain ⟨k, l, d⟩ := ex_D j
    exact h k (h'.2 k d.1.symm)
  rcases base_kinds (S.ne u) (S.ne v) (S.ne w) (S.int u) (S.int v) (S.int w) e1 e2 e3 with ⟨p, q, r, d, h1, h2, h3⟩ |
      ⟨i, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
  · have key : ∀ {v : R3}, Ax a v → Sel y a c v := fun h => (sel_V (on_axis h) (by omega)).2 ((V.ax _ (by omega)).2 rfl)
    rcases d.cov a with e | e | e
    exacts [.inl (key (e ▸ h1)), .inr (.inl (key (e ▸ h2))), .inr (.inr (key (e ▸ h3)))]
  · exact base_A S V h1 h2 h3 e3 (out q2 (pa h2)) (out q3 (pa h3))
  · have := base_A S V h1 h2 h3 e2 (out q1 (pa h2)) (out q3 (pa h3)); tauto
  · have := base_A S V h1 h2 h3 e1 (out q1 (pa h2)) (out q2 (pa h3)); tauto
  · exact base_E S e1 e2 e3 (out q1 (pa h1)) (out q2 (ia h2)) (out q3 (ia h3))
  · exact base_E S e1 e2 e3 (out q1 (ia h2)) (out q2 (pa h1)) (out q3 (ia h3))
  · exact base_E S e1 e2 e3 (out q1 (ia h2)) (out q2 (ia h3)) (out q3 (pa h1))

omit no in
/-- **Section 4**: every test has a violation all of whose rays (and marks) belong to the system. -/
theorem test : Viol y c := by
  by_contra no
  obtain ⟨u, v, w, a1, a2, a3, n1, n2, n3⟩ := S.uncol' (c := {v | Sel y a c (y v)}) fun v hv w hw => pair_ok S V no hv hw
  rcases base_ok S V no a1 a2 a3 with h | h | h <;> contradiction

end MarkovOrbit
