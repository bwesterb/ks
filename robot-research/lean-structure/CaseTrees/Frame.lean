import CaseTrees.Sound

/-! # From an old set in a graph to `Conf`, and back to a colouring

`Frame`: a graph `H` with old vertices `f 0, …, f (n - 1)`, and a number `kind v` for every other vertex: `a < n` if `f a` is its only old neighbour, `n` if it has none, and more than `n` if it has at least two.
Two vertices have at most one common neighbour (rays: two different lines have one common perpendicular).  `tablesOK` compares the tables of a `Pat` with their meaning; the result is `Frame.colouring`. -/

namespace CaseTrees

/-- `f i` for all `i < n`. -/
def allN (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i ih => f i && ih) n
theorem allN_good {f : ℕ → Bool} : ∀ {n : ℕ}, allN n f = true → ∀ i < n, f i = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    have h : (f n && allN n f) = true := h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with q | rfl; exacts [allN_good h.2 i q, h.1]

/-- Row `i` of 32 bits. -/
def r32 (T i : ℕ) : ℕ := part T (Nat.mul 32 i) 32
def r256 (T i : ℕ) : ℕ := part T (Nat.mul 256 i) 256

/-- The old neighbours of the members of `s`. -/
def ban (n nb s : ℕ) : ℕ := Nat.rec 0 (fun a ih => bif s TB a then ih |. r32 nb a else ih) n
theorem ban_good {nb s b : ℕ} : ∀ {n : ℕ}, (ban n nb s) TB b = true → ∃ a < n, s TB a = true ∧ (r32 nb a) TB b = true
  | 0, h => by rw [show ban 0 nb s = 0 from rfl, tb_zero] at h; cases h
  | n + 1, h => by
    have h : (bif s TB n then ban n nb s |. r32 nb n else ban n nb s) TB b = true := h
    cases q : s TB n <;> rw [q] at h
    · obtain ⟨a, h1, h2⟩ := ban_good (n := n) h; exact ⟨a, by omega, h2⟩
    · rw [cond_true, tb_or, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨a, h1, h2⟩ := ban_good (n := n) h; exact ⟨a, by omega, h2⟩
      · exact ⟨n, by omega, q, h⟩

def single (s : ℕ) : Bool := s =. 0 || s =. Nat.pow 2 (Nat.log2 s)

theorem eq_zero_of_tb {s : ℕ} (h : ∀ a, s TB a = false) : (s =. 0) = true :=
  beq_iff.2 (Nat.eq_of_testBit_eq fun i => by rw [← tb_eq, h i, Nat.zero_testBit])
theorem exists_tb {s : ℕ} (h : (s =. 0) = false) : ∃ a, s TB a = true := by
  by_contra n; rw [eq_zero_of_tb fun a => Bool.eq_false_iff.2 fun q => n ⟨a, q⟩] at h; cases h
theorem single_good {s : ℕ} (h : ∀ a b, s TB a = true → s TB b = true → a = b) : single s = true := by
  unfold single
  cases z : (s =. 0)
  · have ne : s ≠ 0 := beq_false.1 z
    have top : s TB (Nat.log2 s) = true := by rw [tb_eq]; exact Nat.testBit_log2 ne
    rw [Bool.false_or, beq_iff]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [← tb_eq, ← tb_eq, tb_pow, Bool.eq_iff_iff, decide_eq_true_iff]
    exact ⟨fun q => h _ _ top q, fun q => q ▸ top⟩
  · rfl

section
variable (P : Pat) (n nt nb eD : ℕ)

/-- The allowed pairs `(i, j)` of kinds are in the tables. -/
def pairOK (i : ℕ) : Bool := fo (P.su i) fun si => fo (ban n nb si) fun bi => fo (r256 eD i) fun ei => fo (P.row 0 i) fun r0 => fo (P.row 1 i) fun r1 => fo (P.row 2 i) fun r2 => fo (P.row 3 i) fun r3 => fo (P.row 4 i) fun r4 =>
  fo (P.row 5 i) fun r5 => fo (P.row 6 i) fun r6 => fo (bif Nat.blt i n then P.ha i else 0) fun hi => allN nt fun j => fo (P.su j) fun sj => fo (si &. sj) fun s =>
    let both := Nat.blt n i && Nat.blt n j
    let ne := !(Nat.blt n i && i =. j)
    let far := ne && !(both && ei TB j)
    let near := (!both || ei TB j) && single s && (bi &. sj =. 0) && (!(Nat.blt n i && Nat.blt j n) || (ei &. P.ha j =. 0)) && (!(Nat.blt n j && Nat.blt i n) || (r256 eD j &. hi =. 0))
    (!far || r0 TB j) && (!near || r1 TB j) && (!(near && !(s =. 0)) || r2 TB j) && (!(far && s =. 0) || r3 TB j) && (!(near && s =. 0) || r4 TB j) && (!ne || r5 TB j) && (!(ne && s =. 0) || r6 TB j)

/-- The supports. -/
def supOK (k : ℕ) : Bool := fo (P.su k) fun s => (Nat.shiftRight s n =. 0) && allN n fun a => (s TB a) == ((P.ha a) TB k)

/-- The colouring `c`: `z` are the old rays with value 0. -/
def colOK (c : ℕ) : Bool := fo (P.zer c) fun z => fo (P.free c) fun fr => fo (P.miss c) fun mi =>
  (allN n fun a => fo (r32 nb a) fun na => bif z TB a then (allN n fun b => !(z TB b && na TB b) || (na &. r32 nb b &. z =. 0)) else (minus na z =. 0)) &&
  (allN nt fun k => fo (P.su k) fun s => (!(fr TB k) || (minus s z =. 0)) && (mi TB k || fo (s &. z) fun u => allN n fun a => !(u TB a) || (r32 nb a &. u =. 0))) &&
  (P.clash c || allN nt fun k => !(mi TB k) || (P.row 1 k &. mi =. 0))

def sizesOK : Bool := Nat.ble nt 254 && Nat.ble n 32 && Nat.blt 0 P.nc
end

/-- All checks. -/
structure Tables (P : Pat) (n nt nb eD : ℕ) : Prop where
  sizes : sizesOK P n nt = true
  pairs : allN nt (pairOK P n nt nb eD) = true
  sup : allN nt (supOK P n) = true
  col : allN P.nc (colOK P n nt nb) = true

/-- `v` is not old. -/
def New {V : Type} (n : ℕ) (f : ℕ → V) (v : V) : Prop := ∀ i < n, f i ≠ v

structure Frame (P : Pat) (n nt nb eD : ℕ) {V : Type} (H : V → V → Prop) (f : ℕ → V) (kind : V → ℕ) : Prop where
  sym : ∀ {u v}, H u v → H v u
  irr : ∀ {u}, ¬H u u
  sq : ∀ {u v p q}, u ≠ v → H u p → H v p → H u q → H v q → p = q
  inj : ∀ {i j}, i < n → j < n → f i = f j → i = j
  old : ∀ {i j}, i < n → j < n → (H (f i) (f j) ↔ (r32 nb i) TB j = true)
  lt : ∀ {v}, New n f v → kind v < nt
  sup : ∀ {v a}, New n f v → a < n → (H v (f a) ↔ (P.su (kind v)) TB a = true)
  /-- a ray with two old neighbours is known, -/
  same : ∀ {v w}, New n f v → New n f w → n < kind v → kind v = kind w → v = w
  fix : ∀ {v w}, New n f v → New n f w → n < kind v → n < kind w → (H v w ↔ (r256 eD (kind v)) TB (kind w) = true)
  /-- and if it is at a right angle to `w`, with one old neighbour, no known ray is at a right angle to both. -/
  far : ∀ {v w q}, New n f v → New n f w → n < kind v → kind w < n → H v w → (r256 eD (kind v)) TB q = true → (P.ha (kind w)) TB q = true → False

section
variable {P : Pat} {n nt nb eD : ℕ} {V : Type} {H : V → V → Prop} {f : ℕ → V} {kind : V → ℕ}

theorem Tables.supp (T : Tables P n nt nb eD) {k a : ℕ} (hk : k < nt) (h : (P.su k) TB a = true) : a < n ∧ (P.ha a) TB k = true := by
  have := allN_good T.sup k hk
  simp only [supOK, fo_eq, Bool.and_eq_true] at this
  have l : a < n := by
    by_contra q
    have z : (Nat.shiftRight (P.su k) n) TB (a - n) = true := by
      rw [tb_eq] at h ⊢; show (P.su k >>> n).testBit _ = true
      rw [Nat.testBit_shiftRight, show n + (a - n) = a by omega]; exact h
    rw [beq_iff.1 this.1, tb_zero] at z; cases z
  have e := allN_good this.2 a l
  rw [h] at e; exact ⟨l, by simpa using e⟩

theorem imp2 {a b : Bool} (h : (!a || b) = true) (k : a = true) : b = true := by subst k; simpa using h

/-- The conditions of `Conf`. -/
def Frame.conf (F : Frame P n nt nb eD H f kind) (T : Tables P n nt nb eD) : Conf P {v // New n f v} := by
  have sz : nt ≤ 254 ∧ n ≤ 32 := by
    have := T.sizes; simp only [sizesOK, Bool.and_eq_true, Nat.ble_eq] at this; exact this.1
  -- common old neighbours
  have com : ∀ {u v : {v // New n f v}} {a}, (P.su (kind u) &. P.su (kind v)) TB a = true → a < n ∧ H u (f a) ∧ H v (f a) := fun {u v a} h => by
    rw [tb_and, Bool.and_eq_true] at h
    have l := (T.supp (F.lt u.2) h.1).1
    exact ⟨l, (F.sup u.2 l).2 h.1, (F.sup v.2 l).2 h.2⟩
  have none : ∀ {u v w : {v // New n f v}}, u ≠ v → H u w → H v w → (P.su (kind u) &. P.su (kind v) =. 0) = true := fun {u v w} ne h1 h2 => eq_zero_of_tb fun a => Bool.eq_false_iff.2 fun h => by
    obtain ⟨l, k1, k2⟩ := com h
    exact w.2 a l (F.sq (fun e => ne (Subtype.ext e)) k1 k2 h1 h2)
  have some' : ∀ {u v : {v // New n f v}} {a}, (P.su (kind u)) TB a = true → (P.su (kind v)) TB a = true → (P.su (kind u) &. P.su (kind v) =. 0) = false := fun h1 h2 => ne_zero_of_tb (x := _) (by rw [tb_and, h1, h2]; rfl)
  have key := fun (u v : {v // New n f v}) => by
    have := allN_good T.pairs (kind u) (F.lt u.2)
    simp only [pairOK, fo_eq] at this
    exact allN_good this (kind v) (F.lt v.2)
  simp only [Bool.and_eq_true] at key
  have ne : ∀ {u v : {v // New n f v}}, u ≠ v → (!(Nat.blt n (kind u) && kind u =. kind v)) = true := fun {u v} h => by
    rw [Bool.not_eq_true', Bool.eq_false_iff]; intro q
    rw [Bool.and_eq_true, blt_iff, beq_iff] at q
    exact h (Subtype.ext (F.same u.2 v.2 q.1 q.2))
  have far : ∀ {u v : {v // New n f v}}, u ≠ v → ¬H u v → (!(Nat.blt n (kind u) && kind u =. kind v) && !(Nat.blt n (kind u) && Nat.blt n (kind v) && (r256 eD (kind u)) TB (kind v))) = true := fun {u v} h k => by
    rw [ne h, Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff]; intro q
    rw [Bool.and_eq_true, Bool.and_eq_true, blt_iff, blt_iff] at q
    exact k ((F.fix u.2 v.2 q.1.1 q.1.2).2 q.2)
  have near : ∀ {u v : {v // New n f v}}, H u v → ((!(Nat.blt n (kind u) && Nat.blt n (kind v)) || (r256 eD (kind u)) TB (kind v)) && single (P.su (kind u) &. P.su (kind v)) && (ban n nb (P.su (kind u)) &. P.su (kind v) =. 0) &&
      (!(Nat.blt n (kind u) && Nat.blt (kind v) n) || (r256 eD (kind u) &. P.ha (kind v) =. 0)) && (!(Nat.blt n (kind v) && Nat.blt (kind u) n) || (r256 eD (kind v) &. (bif Nat.blt (kind u) n then P.ha (kind u) else 0) =. 0))) = true := fun {u v} h => by
    have uv : (u : V) ≠ v := fun e => F.irr (e ▸ h)
    have gen : ∀ {a b : Bool}, (a = true → b = true) → (!a || b) = true := fun {a b} h => by cases a <;> simp_all
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨gen fun q => ?_, single_good fun a b ha hb => ?_⟩, eq_zero_of_tb fun b => Bool.eq_false_iff.2 fun q => ?_⟩, gen fun q => eq_zero_of_tb fun b => Bool.eq_false_iff.2 fun r => ?_⟩, gen fun q => eq_zero_of_tb fun b => Bool.eq_false_iff.2 fun r => ?_⟩
    · rw [Bool.and_eq_true, blt_iff, blt_iff] at q; exact (F.fix u.2 v.2 q.1 q.2).1 h
    · obtain ⟨la, a1, a2⟩ := com ha; obtain ⟨lb, b1, b2⟩ := com hb
      have e := F.sq uv a1 a2 b1 b2
      by_contra n'
      exact n' (F.inj la lb e)
    · rw [tb_and, Bool.and_eq_true] at q
      obtain ⟨a, la, a1, a2⟩ := ban_good q.1
      have lb := (T.supp (F.lt v.2) q.2).1
      have := F.sq (u := f a) (v := v) (fun e => v.2 a la e) (F.sym ((F.sup u.2 la).2 a1)) (F.sym h) ((F.old la lb).2 a2) ((F.sup v.2 lb).2 q.2)
      exact u.2 b lb this.symm
    · rw [Bool.and_eq_true, blt_iff, blt_iff] at q; rw [tb_and, Bool.and_eq_true] at r
      exact F.far u.2 v.2 q.1 q.2 h r.1 r.2
    · rw [Bool.and_eq_true, blt_iff] at q; rw [q.2, cond_true, tb_and, Bool.and_eq_true] at r
      exact F.far v.2 u.2 q.1 (blt_iff.1 q.2) (F.sym h) r.1 r.2
  exact {
    H := fun u v => H u v
    kind := fun u => kind u
    lt := fun u => (F.lt u.2).trans_le sz.1
    sym := F.sym
    irr := F.irr
    sq := fun ne h1 h2 h3 h4 => Subtype.ext (F.sq (fun e => ne (Subtype.ext e)) h1 h2 h3 h4)
    one := fun {u v a b} h a1 a2 b1 b2 => F.inj (T.supp (F.lt u.2) a1).1 (T.supp (F.lt u.2) b1).1 (F.sq (fun e => F.irr (e ▸ h)) ((F.sup u.2 (T.supp (F.lt u.2) a1).1).2 a1) ((F.sup v.2 (T.supp (F.lt u.2) a1).1).2 a2)
      ((F.sup u.2 (T.supp (F.lt u.2) b1).1).2 b1) ((F.sup v.2 (T.supp (F.lt u.2) b1).1).2 b2))
    alone := fun {u v w a} h a1 a2 h1 h2 => by
      have := none (u := u) (v := v) (w := w) (fun e => F.irr (e ▸ h)) h1 h2
      rw [some' a1 a2] at this; cases this
    has := fun {u a} h => ⟨(T.supp (F.lt u.2) h).1.trans_le sz.2, (T.supp (F.lt u.2) h).2⟩
    r0 := fun {u v} n h => imp2 (key u v).1.1.1.1.1.1 (far n h)
    r1 := fun {u v} h => imp2 (key u v).1.1.1.1.1.2 (near h)
    r2 := fun {u v a} h a1 a2 => imp2 (key u v).1.1.1.1.2 (by rw [near h, some' a1 a2]; rfl)
    r3 := fun {u v w} n h h1 h2 => imp2 (key u v).1.1.1.2 (by rw [far n h, none n h1 h2]; rfl)
    r4 := fun {u v w} h h1 h2 => imp2 (key u v).1.1.2 (by rw [near h, none (fun e => F.irr (e ▸ h)) h1 h2]; rfl)
    r5 := fun {u v} n => imp2 (key u v).1.2 (ne n)
    r6 := fun {u v w} n h1 h2 => imp2 (key u v).2 (by rw [ne n, none n h1 h2]; rfl)
    clash := fun {u v c} hc h H' m1 m2 => by
      have r1 := imp2 (key u v).1.1.1.1.1.2 (near H')
      have := allN_good T.col c hc
      simp only [colOK, fo_eq, Bool.and_eq_true, h, Bool.false_or] at this
      have := imp2 (allN_good this.2 (kind u) (F.lt u.2)) m1
      rw [ne_zero_of_tb (x := kind v) (by rw [tb_and, r1, m2]; rfl)] at this; cases this }

/-- **A colouring of the whole graph**, if there are at most `N` new vertices and the certificate for `N` is accepted. -/
theorem Frame.colouring [Fintype V] (F : Frame P n nt nb eD H f kind) (T : Tables P n nt nb eD) {N s q : ℕ} {L : Bin} (h : Part P N L 0 s) (hq : q < s) (e : (decode P.w L q).o = []) (e' : (decode P.w L q).M = [])
    (c : Fintype.card V ≤ n + N) : ∃ S : V → Prop, (∀ u v, S u → S v → ¬H u v) ∧ ∀ u v w, H u v → H u w → H v w → S u ∨ S v ∨ S w := by
  classical
  have sz : 0 < P.nc := by
    have := T.sizes; simp only [sizesOK, Bool.and_eq_true, blt_iff] at this; exact this.2
  let W := {v // New n f v}
  have cW : Fintype.card W ≤ N := by
    have a : (Finset.univ.filter fun v => New n f v).card = Fintype.card W := (Fintype.card_subtype _).symm
    have b : ((Finset.range n).image f).card = n := by
      rw [Finset.card_image_of_injOn, Finset.card_range]; intro i hi j hj q; exact F.inj (by simpa using hi) (by simpa using hj) q
    have d : Disjoint ((Finset.range n).image f) (Finset.univ.filter fun v => New n f v) := Finset.disjoint_left.2 fun u hu h => by
      obtain ⟨i, hi, q⟩ := Finset.mem_image.1 hu; exact (Finset.mem_filter.1 h).2 i (by simpa using hi) q
    have := Finset.card_le_univ ((Finset.range n).image f ∪ Finset.univ.filter fun v => New n f v)
    rw [Finset.card_union_of_disjoint d, a, b] at this; omega
  have ex : (F.conf T).Ex := by
    rcases isEmpty_or_nonempty W with i | i
    · exact ⟨0, sz, fun _ => True, fun u => (i.false u).elim, fun u => (i.false u).elim, fun u => (i.false u).elim, fun u => (i.false u).elim, fun u => (i.false u).elim⟩
    · exact all_ex h hq e e' W (F.conf T) cW
  obtain ⟨c, hc, J, j1, j2, j3, j4, j5⟩ := ex
  have t := allN_good T.col c hc
  simp only [colOK, fo_eq, Bool.and_eq_true] at t
  obtain ⟨⟨t1, t2⟩, -⟩ := t
  let one : ℕ → Prop := fun a => (P.zer c) TB a = false
  have o1 : ∀ {a b}, a < n → b < n → one a → one b → ¬H (f a) (f b) := fun {a b} ha hb oa ob k => by
    have := allN_good t1 a ha
    rw [show (P.zer c) TB a = false from oa, cond_false] at this
    have := minus_zero this ((F.old ha hb).1 k)
    rw [show (P.zer c) TB b = false from ob] at this; cases this
  have o3 : ∀ {a b d}, a < n → b < n → d < n → H (f a) (f b) → H (f a) (f d) → H (f b) (f d) → one a ∨ one b ∨ one d := fun {a b d} ha hb hd k1 k2 k3 => by
    by_contra z
    simp only [not_or, one, Bool.not_eq_false] at z
    have := allN_good t1 a ha
    rw [z.1, cond_true] at this
    have := imp2 (allN_good this b hb) (by rw [z.2.1, (F.old ha hb).1 k1]; rfl)
    rw [ne_zero_of_tb (x := d) (by rw [tb_and, tb_and, (F.old ha hd).1 k2, (F.old hb hd).1 k3, z.2.2]; rfl)] at this; cases this
  have f1 : ∀ {w : W} {a}, a < n → J w → one a → ¬H w (f a) := fun {w a} ha jw oa k => by
    have t := allN_good t2 (kind w) (F.lt w.2)
    rw [Bool.and_eq_true] at t
    have := minus_zero (imp2 t.1 (j2 w jw)) ((F.sup w.2 ha).1 k)
    rw [show (P.zer c) TB a = false from oa] at this; cases this
  have m1 : ∀ {w : W} {a b}, a < n → b < n → H w (f a) → H w (f b) → H (f a) (f b) → one a ∨ one b ∨ J w := fun {w a b} ha hb k1 k2 k3 => by
    by_contra z
    simp only [not_or, one, Bool.not_eq_false] at z
    refine z.2.2 (j5 w ?_)
    have t := allN_good t2 (kind w) (F.lt w.2)
    rw [Bool.and_eq_true] at t
    refine (Bool.or_eq_true_iff.1 t.2).resolve_right fun q => ?_
    have := imp2 (allN_good q a ha) (by rw [tb_and, (F.sup w.2 ha).1 k1, z.1]; rfl)
    rw [ne_zero_of_tb (x := b) (by rw [tb_and, tb_and, (F.old ha hb).1 k3, (F.sup w.2 hb).1 k2, z.2.1]; rfl)] at this; cases this
  have e1 : ∀ {v w : W} {a}, a < n → H v w → H v (f a) → H w (f a) → one a ∨ J v ∨ J w := fun {v w a} ha k1 k2 k3 => by
    by_cases o : one a
    · exact Or.inl o
    · exact Or.inr (j4 v w a k1 ((F.sup v.2 ha).1 k2) ((F.sup w.2 ha).1 k3) (by simpa [one] using o))
  let S : V → Prop := fun v => (∃ a < n, f a = v ∧ one a) ∨ ∃ h : New n f v, J ⟨v, h⟩
  have split : ∀ v, (∃ a < n, f a = v) ∨ New n f v := fun v => by
    by_cases z : ∃ a < n, f a = v
    · exact Or.inl z
    · exact Or.inr fun i hi q => z ⟨i, hi, q⟩
  have so : ∀ {a}, one a → a < n → S (f a) := fun o h => Or.inl ⟨_, h, rfl, o⟩
  have sn : ∀ {w} {h : New n f w}, J ⟨w, h⟩ → S w := fun j => Or.inr ⟨_, j⟩
  refine ⟨S, ?_, ?_⟩
  · rintro u v (⟨a, ha, rfl, oa⟩ | ⟨hu, ju⟩) (⟨b, hb, rfl, ob⟩ | ⟨hv, jv⟩) k
    · exact o1 ha hb oa ob k
    · exact f1 ha jv oa (F.sym k)
    · exact f1 hb ju ob k
    · exact j1 _ _ ju jv k
  · intro u v w k1 k2 k3
    rcases split u with ⟨a, ha, rfl⟩ | hu <;> rcases split v with ⟨b, hb, rfl⟩ | hv <;> rcases split w with ⟨d, hd, rfl⟩ | hw
    · rcases o3 ha hb hd k1 k2 k3 with o | o | o; exacts [Or.inl (so o ha), Or.inr (Or.inl (so o hb)), Or.inr (Or.inr (so o hd))]
    · rcases m1 (w := ⟨w, hw⟩) ha hb (F.sym k2) (F.sym k3) k1 with o | o | o; exacts [Or.inl (so o ha), Or.inr (Or.inl (so o hb)), Or.inr (Or.inr (sn o))]
    · rcases m1 (w := ⟨v, hv⟩) ha hd (F.sym k1) k3 k2 with o | o | o; exacts [Or.inl (so o ha), Or.inr (Or.inr (so o hd)), Or.inr (Or.inl (sn o))]
    · rcases e1 (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) ha k3 (F.sym k1) (F.sym k2) with o | o | o; exacts [Or.inl (so o ha), Or.inr (Or.inl (sn o)), Or.inr (Or.inr (sn o))]
    · rcases m1 (w := ⟨u, hu⟩) hb hd k1 k2 k3 with o | o | o; exacts [Or.inr (Or.inl (so o hb)), Or.inr (Or.inr (so o hd)), Or.inl (sn o)]
    · rcases e1 (v := ⟨u, hu⟩) (w := ⟨w, hw⟩) hb k2 k1 (F.sym k3) with o | o | o; exacts [Or.inr (Or.inl (so o hb)), Or.inl (sn o), Or.inr (Or.inr (sn o))]
    · rcases e1 (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) hd k1 k2 k3 with o | o | o; exacts [Or.inr (Or.inr (so o hd)), Or.inl (sn o), Or.inr (Or.inl (sn o))]
    · rcases j3 ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ k1 k2 k3 with o | o | o; exacts [Or.inl (sn o), Or.inr (Or.inl (sn o)), Or.inr (Or.inr (sn o))]
end

end CaseTrees
