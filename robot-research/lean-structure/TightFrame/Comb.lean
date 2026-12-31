import Mathlib.Tactic

/-! # The finite part: two orientations of the octahedron, and matchings (sections 2 to 4).  Checked by the kernel. -/

namespace TightFrame

abbrev Pr := Fin 6 × Fin 6

/-- The cyclic orientation: pairs `{i, i + 3}`, all arcs from pair `i` to pair `i + 1`. -/
def cyc (s t : Fin 6) : Bool := t.val % 3 = (s.val + 1) % 3
/-- The split orientation (4): `A i = i`, `B i = i + 3`. -/
def spl (s t : Fin 6) : Bool :=
  if s.val < 3 then t.val % 3 = (s.val + 1) % 3 else t.val = (s.val + 1) % 3 || t.val = 3 + (s.val + 2) % 3

/-! ### Orientations

A row of the graph (the targets of a vertex) is a number below 64, bit `y` for target `y`; so the kernel computes with literals. -/

/-- The 10 rows with two targets for vertex `x`. -/
def rows : ℕ → List ℕ
  | 0 => [6, 10, 12, 18, 20, 24, 34, 36, 40, 48]
  | 1 => [5, 9, 12, 17, 20, 24, 33, 36, 40, 48]
  | 2 => [3, 9, 10, 17, 18, 24, 33, 34, 40, 48]
  | 3 => [3, 5, 6, 17, 18, 20, 33, 34, 36, 48]
  | 4 => [3, 5, 6, 9, 10, 12, 33, 34, 36, 40]
  | _ => [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]

/-- Bit `y` of `m`. -/
def tb (m y : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m y) 1) 1
/-- No opposite arcs between `x` with row `m` and `y` with row `k`. -/
def op (x m y k : ℕ) : Bool := !(tb m y && tb k x)
/-- No common target of three rows. -/
def m3 (a b c : ℕ) : Bool := Nat.beq (Nat.land (Nat.land a b) c) 0

def idx : List ℕ := [0, 1, 2, 3, 4, 5]

def cycN (s t : ℕ) : Bool := (t % 3).beq ((s + 1) % 3)
def splN (s t : ℕ) : Bool := bif s.ble 2 then (t % 3).beq ((s + 1) % 3) else (t.beq ((s + 1) % 3) || t.beq (3 + (s + 2) % 3))

def pick (a b c d e f i : ℕ) : ℕ := match i with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

/-- Some vertex has two targets that are not joined. -/
def cond1 (R : ℕ → ℕ) : Bool := idx.any fun x => idx.any fun y => tb (R x) y && idx.any fun z =>
  tb (R x) z && !(Nat.beq y z) && !tb (R y) z && !tb (R z) y
/-- No two source triples are complementary. -/
def cond2 (R : ℕ → ℕ) : Bool := idx.all fun x => idx.all fun y =>
  !((Nat.lor (Nat.lor (R x) (2 ^ x)) (Nat.lor (R y) (2 ^ y))).beq 63)
def found (R : ℕ → ℕ) : Bool := idx.any fun a0 => idx.any fun a1 => tb (R a0) a1 && idx.any fun b1 => tb (R a0) b1 &&
  idx.any fun a2 => tb (R a1) a2 && tb (R b1) a2 && tb (R a2) a0 && idx.any fun b2 => tb (R a1) b2 &&
  idx.any fun b0 => tb (R a2) b0 &&
    ((idx.all fun i => idx.all fun j => tb (R (pick a0 a1 a2 b0 b1 b2 i)) (pick a0 a1 a2 b0 b1 b2 j) == cycN i j) ||
     (idx.all fun i => idx.all fun j => tb (R (pick a0 a1 a2 b0 b1 b2 i)) (pick a0 a1 a2 b0 b1 b2 j) == splN i j)) &&
    (idx.all fun i => idx.all fun j => i.beq j || !((pick a0 a1 a2 b0 b1 b2 i).beq (pick a0 a1 a2 b0 b1 b2 j)))
def good (R : ℕ → ℕ) : Bool := !cond1 R || !cond2 R || found R

def search (p0 : ℕ) : Bool :=
  (rows 1).all fun p1 => !(op 0 p0 1 p1) ||
  (rows 2).all fun p2 => !(op 0 p0 2 p2 && op 1 p1 2 p2 && m3 p0 p1 p2) ||
  (rows 3).all fun p3 => !(op 0 p0 3 p3 && op 1 p1 3 p3 && op 2 p2 3 p3 && m3 p0 p1 p3 && m3 p0 p2 p3 && m3 p1 p2 p3) ||
  (rows 4).all fun p4 => !(op 0 p0 4 p4 && op 1 p1 4 p4 && op 2 p2 4 p4 && op 3 p3 4 p4 && m3 p0 p1 p4 && m3 p0 p2 p4 &&
    m3 p1 p2 p4 && m3 p0 p3 p4 && m3 p1 p3 p4 && m3 p2 p3 p4) ||
  (rows 5).all fun p5 => !(op 0 p0 5 p5 && op 1 p1 5 p5 && op 2 p2 5 p5 && op 3 p3 5 p5 && op 4 p4 5 p5 && m3 p0 p1 p5 &&
    m3 p0 p2 p5 && m3 p1 p2 p5 && m3 p0 p3 p5 && m3 p1 p3 p5 && m3 p2 p3 p5 && m3 p0 p4 p5 && m3 p1 p4 p5 && m3 p2 p4 p5 &&
    m3 p3 p4 p5) || good (pick p0 p1 p2 p3 p4 p5)

theorem s6 : search 6 = true := by decide +kernel
theorem s10 : search 10 = true := by decide +kernel
theorem s12 : search 12 = true := by decide +kernel
theorem s18 : search 18 = true := by decide +kernel
theorem s20 : search 20 = true := by decide +kernel
theorem s24 : search 24 = true := by decide +kernel
theorem s34 : search 34 = true := by decide +kernel
theorem s36 : search 36 = true := by decide +kernel
theorem s40 : search 40 = true := by decide +kernel
theorem s48 : search 48 = true := by decide +kernel

theorem search_ok : ∀ p0 ∈ rows 0, search p0 = true := by
  intro p0 h
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [s6, s10, s12, s18, s20, s24, s34, s36, s40, s48]

def masks : List ℕ := [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

theorem rows_masks : ∀ x : Fin 6, ∀ m ∈ rows x, m ∈ masks := by decide

theorem exists_row : ∀ x : Fin 6, ∀ b0 b1 b2 b3 b4 b5 : Bool, (![b0, b1, b2, b3, b4, b5] : Fin 6 → Bool) x = false →
    (Finset.univ.filter fun y => (![b0, b1, b2, b3, b4, b5] : Fin 6 → Bool) y = true).card = 2 →
    ∃ m ∈ rows x, ∀ y : Fin 6, tb m y = (![b0, b1, b2, b3, b4, b5] : Fin 6 → Bool) y := by decide +kernel

theorem m3_of : ∀ a ∈ masks, ∀ b ∈ masks, ∀ c ∈ masks, (∀ y : Fin 6, ¬(tb a y = true ∧ tb b y = true ∧ tb c y = true)) →
    m3 a b c = true := by decide +kernel

theorem ne63 : ∀ a ∈ masks, ∀ b ∈ masks, ∀ x y z : Fin 6, z ≠ x → z ≠ y → tb a z = false → tb b z = false →
    (Nat.lor (Nat.lor a (2 ^ x.val)) (Nat.lor b (2 ^ y.val))).beq 63 = false := by decide +kernel

theorem mem_idx {i : ℕ} : i ∈ idx ↔ i < 6 := by simp only [idx, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- **Two orientations** (section 2, the part without geometry).  A simple directed graph on six vertices with two arcs out of and at
most two into each vertex; some vertex has two targets that are not joined, and no two source triples are complementary. -/
theorem orient (R : Fin 6 → Fin 6 → Bool) (irr : ∀ x, R x x = false) (two : ∀ x, (Finset.univ.filter fun y => R x y = true).card = 2)
    (anti : ∀ x y, R x y = true → R y x = false)
    (indeg : ∀ y a b c, a < b → b < c → ¬(R a y = true ∧ R b y = true ∧ R c y = true))
    (c1 : ∃ x y z, R x y = true ∧ R x z = true ∧ y ≠ z ∧ R y z = false ∧ R z y = false)
    (c2 : ∀ x y, ∃ z, z ≠ x ∧ z ≠ y ∧ R x z = false ∧ R y z = false) :
    ∃ e : Fin 6 → Fin 6, Function.Injective e ∧ ((∀ i j, R (e i) (e j) = cyc i j) ∨ ∀ i j, R (e i) (e j) = spl i j) := by
  have ex : ∀ x : Fin 6, ∃ m ∈ rows x, ∀ y : Fin 6, tb m y = R x y := by
    intro x
    have e : R x = ![R x 0, R x 1, R x 2, R x 3, R x 4, R x 5] := by funext y; fin_cases y <;> rfl
    have h1 := irr x; have h2 := two x
    rw [e] at h1 h2 ⊢
    exact exists_row x _ _ _ _ _ _ h1 h2
  choose p hp hb using ex
  have mk := fun x => rows_masks x (p x) (hp x)
  have o : ∀ x y : Fin 6, op x (p x) y (p y) = true := by
    intro x y
    have := anti x y
    simp only [op, hb]
    revert this; cases R x y <;> cases R y x <;> simp
  have m : ∀ a b c : Fin 6, a < b → b < c → m3 (p a) (p b) (p c) = true := fun a b c h1 h2 =>
    m3_of _ (mk a) _ (mk b) _ (mk c) fun y => by simp only [hb]; exact indeg y a b c h1 h2
  have g : good (pick (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)) = true := by
    have s := search_ok (p 0) (hp 0)
    unfold search at s
    have o' : ∀ x y : Fin 6, op x (p x) y (p y) = true := o
    have s := List.all_eq_true.1 s (p 1) (hp 1)
    rw [show op 0 (p 0) 1 (p 1) = true from o 0 1, Bool.not_true, Bool.false_or] at s
    have s := List.all_eq_true.1 s (p 2) (hp 2)
    rw [show op 0 (p 0) 2 (p 2) = true from o 0 2, show op 1 (p 1) 2 (p 2) = true from o 1 2, m 0 1 2 (by decide) (by decide)] at s
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at s
    have s := List.all_eq_true.1 s (p 3) (hp 3)
    rw [show op 0 (p 0) 3 (p 3) = true from o 0 3, show op 1 (p 1) 3 (p 3) = true from o 1 3,
      show op 2 (p 2) 3 (p 3) = true from o 2 3, m 0 1 3 (by decide) (by decide), m 0 2 3 (by decide) (by decide),
      m 1 2 3 (by decide) (by decide)] at s
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at s
    have s := List.all_eq_true.1 s (p 4) (hp 4)
    rw [show op 0 (p 0) 4 (p 4) = true from o 0 4, show op 1 (p 1) 4 (p 4) = true from o 1 4,
      show op 2 (p 2) 4 (p 4) = true from o 2 4, show op 3 (p 3) 4 (p 4) = true from o 3 4,
      m 0 1 4 (by decide) (by decide), m 0 2 4 (by decide) (by decide), m 1 2 4 (by decide) (by decide),
      m 0 3 4 (by decide) (by decide), m 1 3 4 (by decide) (by decide), m 2 3 4 (by decide) (by decide)] at s
    simp only [Bool.and_self, Bool.not_true, Bool.false_or] at s
    have s := List.all_eq_true.1 s (p 5) (hp 5)
    rw [show op 0 (p 0) 5 (p 5) = true from o 0 5, show op 1 (p 1) 5 (p 5) = true from o 1 5,
      show op 2 (p 2) 5 (p 5) = true from o 2 5, show op 3 (p 3) 5 (p 5) = true from o 3 5, show op 4 (p 4) 5 (p 5) = true from o 4 5,
      m 0 1 5 (by decide) (by decide), m 0 2 5 (by decide) (by decide), m 1 2 5 (by decide) (by decide),
      m 0 3 5 (by decide) (by decide), m 1 3 5 (by decide) (by decide), m 2 3 5 (by decide) (by decide),
      m 0 4 5 (by decide) (by decide), m 1 4 5 (by decide) (by decide), m 2 4 5 (by decide) (by decide),
      m 3 4 5 (by decide) (by decide)] at s
    simpa only [Bool.and_self, Bool.not_true, Bool.false_or] using s
  set Q := pick (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) with hQ
  have Qp : ∀ x : Fin 6, Q x = p x := by intro x; fin_cases x <;> rfl
  have Rb : ∀ x y : Fin 6, tb (Q x) y = R x y := fun x y => by rw [Qp, hb]
  have k1 : cond1 Q = true := by
    obtain ⟨x, y, z, a, b, c, d, e⟩ := c1
    refine List.any_eq_true.2 ⟨x, mem_idx.2 x.2, List.any_eq_true.2 ⟨y, mem_idx.2 y.2, ?_⟩⟩
    rw [Rb, a, Bool.true_and]
    refine List.any_eq_true.2 ⟨z, mem_idx.2 z.2, ?_⟩
    rw [Rb, Rb, Rb, b, d, e]
    have : Nat.beq y z = false := by
      cases h : Nat.beq y z
      · rfl
      · exact absurd (Fin.ext (Nat.eq_of_beq_eq_true h)) c
    rw [this]; rfl
  have k2 : cond2 Q = true := by
    refine List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun y hy => ?_
    obtain ⟨z, h1, h2, h3, h4⟩ := c2 ⟨x, mem_idx.1 hx⟩ ⟨y, mem_idx.1 hy⟩
    have ex := Qp ⟨x, mem_idx.1 hx⟩; have ey := Qp ⟨y, mem_idx.1 hy⟩
    dsimp only at ex ey
    rw [ex, ey, ne63 _ (mk _) _ (mk _) ⟨x, mem_idx.1 hx⟩ ⟨y, mem_idx.1 hy⟩ z h1 h2 (by rw [hb]; exact h3) (by rw [hb]; exact h4)]
    rfl
  unfold good at g
  rw [k1, k2] at g
  simp only [Bool.not_true, Bool.false_or, found, List.any_eq_true, Bool.and_eq_true] at g
  obtain ⟨a0, h0, a1, h1, -, b1, h2, -, a2, h3, -, b2, h4, -, b0, h5, ⟨-, h6⟩, h7⟩ := g
  have lt : ∀ i : Fin 6, pick a0 a1 a2 b0 b1 b2 i < 6 := by
    intro i; fin_cases i
    exacts [mem_idx.1 h0, mem_idx.1 h1, mem_idx.1 h3, mem_idx.1 h5, mem_idx.1 h2, mem_idx.1 h4]
  refine ⟨fun i => ⟨_, lt i⟩, fun i j hij => ?_, ?_⟩
  · have := List.all_eq_true.1 (List.all_eq_true.1 h7 i (mem_idx.2 i.2)) j (mem_idx.2 j.2)
    have e : pick a0 a1 a2 b0 b1 b2 i = pick a0 a1 a2 b0 b1 b2 j := congrArg Fin.val hij
    rw [e] at this
    simp at this
    exact Fin.ext this
  · have c : ∀ i j : Fin 6, cycN i j = cyc i j := by decide
    have s : ∀ i j : Fin 6, splN i j = spl i j := by decide
    rcases Bool.or_eq_true_iff.1 h6 with h | h
    · left; intro i j
      have := List.all_eq_true.1 (List.all_eq_true.1 h i (mem_idx.2 i.2)) j (mem_idx.2 j.2)
      rw [← c, ← eq_of_beq this]; exact (Rb ⟨_, lt i⟩ ⟨_, lt j⟩).symm
    · right; intro i j
      have := List.all_eq_true.1 (List.all_eq_true.1 h i (mem_idx.2 i.2)) j (mem_idx.2 j.2)
      rw [← s, ← eq_of_beq this]; exact (Rb ⟨_, lt i⟩ ⟨_, lt j⟩).symm

/-! ### Matchings -/

/-- Two arcs without a common vertex. -/
def dis (a b : Pr) : Bool := a.1 ≠ b.1 && a.1 ≠ b.2 && a.2 ≠ b.1 && a.2 ≠ b.2

def arc (t : Fin 6 → Fin 6 → Bool) (a : Pr) : Bool := t a.1 a.2

set_option maxRecDepth 100000 in
/-- A matching of the cyclic orientation has an arc from pair 0 to pair 1 and one from pair 1 to pair 2. -/
theorem cyc_matching : ∀ a, arc cyc a = true → ∀ b, (arc cyc b && dis a b) = true → ∀ c, (arc cyc c && dis a c && dis b c) = true →
    ∃ i j : Fin 3, i ≠ j ∧ (![a, b, c] i).1.val % 3 = 0 ∧ (![a, b, c] j).1.val % 3 = 1 := by decide +kernel

/-- The matching with code `w`: bit `i` says which ray of pair `i` is joined to pair `i + 1`. -/
def edge (w : Fin 8) (a : Pr) : Bool :=
  let v (i : ℕ) : ℕ := i + 3 * (w.val / 2 ^ i % 2)
  let u (i : ℕ) : ℕ := i + 3 * (1 - w.val / 2 ^ i % 2)
  let e (i j : ℕ) : Bool := (a.1.val = v i && a.2.val = u j) || (a.2.val = v i && a.1.val = u j)
  e 0 1 || e 1 2 || e 2 0

set_option maxRecDepth 100000 in
theorem spl_matching : ∀ a, arc spl a = true → ∀ b, (arc spl b && dis a b) = true → ∀ c, (arc spl c && dis a c && dis b c) = true →
    ∃ w, ∀ d, arc spl d = true → edge w d = (d = a || d = b || d = c) := by decide +kernel

set_option maxRecDepth 100000 in
/-- Four matchings that contain all arcs: one of them has a constant code. -/
theorem constant : ∀ w0 w1 w2 w3 : Fin 8, (∀ a, arc spl a = true → (edge w0 a || edge w1 a || edge w2 a || edge w3 a) = true) →
    (w0 = 0 ∨ w0 = 7) ∨ (w1 = 0 ∨ w1 = 7) ∨ (w2 = 0 ∨ w2 = 7) ∨ (w3 = 0 ∨ w3 = 7) := by decide +kernel

theorem code0 : edge 0 (0, 4) = true ∧ edge 0 (1, 5) = true := by decide
theorem code7 : edge 7 (3, 1) = true ∧ edge 7 (4, 2) = true := by decide

end TightFrame
