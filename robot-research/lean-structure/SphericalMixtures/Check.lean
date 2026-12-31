import SphericalMixtures.Rules

/-! # A checker for the hull of one graph

The polytope `K` of the inequalities is the hull of the colourings as soon as every point `q` of `K` has a colouring `c` such that every inequality which is an equality at `q` is one at `c`: move from
`q` away from `c` until a further inequality becomes an equality, and repeat.  A certificate is a tree: it asks "is inequality `k` an equality at `q`?" and ends in such a colouring, or in a linear
combination that shows that the answers are impossible. -/

open TriangleRules Finset

namespace SphericalMixtures

/-- One inequality of the system, with its witnesses. -/
inductive Con
  | pos (i : ℕ)
  | edge (i j : ℕ)
  | pent (a b c d e : ℕ)
  | clif (x y a b c a' b' c' : ℕ)
  | plane (x y₀ y₁ y₂ a₀ a₁ a₂ : ℕ)

/-- An affine form: constant and terms. -/
abbrev Form := ℤ × List (ℕ × ℤ)

/-- The inequality as `0 ≤ form`. -/
def Con.form : Con → Form
  | .pos i => (0, [(i, 1)])
  | .edge i j => (1, [(i, -1), (j, -1)])
  | .pent a b c d e => (2, [(a, -1), (b, -1), (c, -1), (d, -1), (e, -1)])
  | .clif x y _ _ _ _ _ _ => (1, [(x, -1), (y, -1)])
  | .plane x y₀ y₁ y₂ _ _ _ => (2, [(x, -2), (y₀, -1), (y₁, -1), (y₂, -1)])

def baseForm (b : ℕ × ℕ × ℕ) : Form := (1, [(b.1, -1), (b.2.1, -1), (b.2.2, -1)])

def tval (l : List (ℕ × ℤ)) (q : ℕ → ℝ) : ℝ := (l.map fun t => (t.2 : ℝ) * q t.1).sum
def val (f : Form) (q : ℕ → ℝ) : ℝ := f.1 + tval f.2 q
/-- The value at a set of ones, given as a bit mask. -/
def ival (f : Form) (c : ℕ) : ℤ := f.1 + (f.2.map fun t => if c.testBit t.1 then t.2 else 0).sum
/-- The coefficient of the variable `i`. -/
def coef (l : List (ℕ × ℤ)) (i : ℕ) : ℤ := (l.map fun t => if t.1 = i then t.2 else 0).sum

inductive Tree
  | col (c : ℕ)
  | no (l m : List (ℕ × ℤ))
  | ask (k : ℕ) (yes no : Tree)

/-- A graph with certificate. -/
structure Data where
  n : ℕ
  edges : List (ℕ × ℕ)
  masks : List ℕ
  bases : List (ℕ × ℕ × ℕ)
  cons : List Con
  tree : Tree

namespace Data
variable (D : Data)

def adj (i j : ℕ) : Bool := (D.masks.getD i 0).testBit j
def con (j : ℕ) : Form := (D.cons.getD j (.pos 0)).form
def base (j : ℕ) : Form := baseForm (D.bases.getD j (0, 0, 0))

def okTri (a b c : ℕ) : Bool := D.adj a b && D.adj a c && D.adj b c

def okCon : Con → Bool
  | .pos i => i < D.n
  | .edge i j => i < D.n && j < D.n && D.adj i j
  | .pent a b c d e => [a, b, c, d, e].all (· < D.n) && decide [a, b, c, d, e].Nodup && D.adj a b && D.adj b c && D.adj c d && D.adj d e && D.adj e a
  | .clif x y a b c a' b' c' => [x, y, a, b, c, a', b', c'].all (· < D.n) && D.okTri a b c && D.okTri a' b' c' && [a, b, c].all (fun v => !decide (v ∈ [a', b', c'])) &&
      D.adj x a && D.adj x a' && D.adj y b && D.adj y b' && D.adj c c'
  | .plane x y₀ y₁ y₂ a₀ a₁ a₂ => [x, y₀, y₁, y₂, a₀, a₁, a₂].all (· < D.n) && decide [y₀, y₁, y₂].Nodup && D.okTri a₀ a₁ a₂ && !decide (x ∈ [a₀, a₁, a₂]) &&
      D.adj x y₀ && D.adj x y₁ && D.adj x y₂ && D.adj y₀ a₀ && D.adj y₁ a₁ && D.adj y₂ a₂

/-- The masks, the bases and the inequalities belong to the graph. -/
def okGraph : Bool :=
  ((List.range D.n).all fun i => (List.range D.n).all fun j => D.adj i j == (i != j && (D.edges.contains (i, j) || D.edges.contains (j, i)))) &&
  (D.bases.all fun b => b.1 < D.n && b.2.1 < D.n && b.2.2 < D.n && D.okTri b.1 b.2.1 b.2.2) &&
  ((List.range D.n).all fun i => (List.range D.n).all fun j => !D.adj i j || (List.range D.n).all fun k => !(D.adj i k && D.adj j k) ||
    D.bases.any fun b => [i, j, k].all fun v => v == b.1 || v == b.2.1 || v == b.2.2) &&
  ((List.range D.n).all fun i => D.bases.any fun b => i == b.1 || i == b.2.1 || i == b.2.2) &&
  D.cons.all D.okCon &&
  ((List.range D.n).all fun i => match D.cons[i]? with
    | some (.pos k) => k == i
    | _ => false)

/-- `c` is a colouring in the polytope. -/
def okCol (c : ℕ) : Bool :=
  ((List.range D.n).all fun i => !c.testBit i || D.masks.getD i 0 &&& c == 0) && ((List.range D.bases.length).all fun j => ival (D.base j) c == 0) &&
  ((List.range D.cons.length).all fun j => 0 ≤ ival (D.con j) c)

/-- All terms of a linear combination. -/
def terms (l m : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  (l.flatMap fun t => (D.con t.1).2.map fun u => (u.1, t.2 * u.2)) ++ m.flatMap fun t => (D.base t.1).2.map fun u => (u.1, t.2 * u.2)
def const (l m : List (ℕ × ℤ)) : ℤ := (l.map fun t => t.2 * (D.con t.1).1).sum + (m.map fun t => t.2 * (D.base t.1).1).sum

/-- `T`, `N`: the inequalities known to be equalities, or known to be strict. -/
def okTree : Tree → ℕ → ℕ → Bool
  | .col c, _, N => D.okCol c && (List.range D.cons.length).all fun j => N.testBit j || ival (D.con j) c == 0
  | .no l m, T, N => (l.all fun t => t.1 < D.cons.length && (0 ≤ t.2 || T.testBit t.1)) && (m.all fun t => t.1 < D.bases.length) &&
      (let L := D.terms l m; (L.all fun u => u.1 < D.n) && (List.range D.n).all fun i => coef L i == 0) &&
      (let C := D.const l m; C < 0 || (C == 0 && l.any fun t => N.testBit t.1 && 0 < t.2))
  | .ask k y z, T, N => k < D.cons.length && okTree y (T ||| 2 ^ k) N && okTree z T (N ||| 2 ^ k)

def check : Bool := D.okGraph && D.okTree D.tree 0 0

def hasPent : Bool := D.cons.any fun | .pent .. => true | _ => false
def hasClif : Bool := D.cons.any fun | .clif .. => true | _ => false

end Data

/-! ### Soundness -/

theorem tval_nil (q : ℕ → ℝ) : tval [] q = 0 := rfl
theorem tval_cons (t : ℕ × ℤ) (l : List (ℕ × ℤ)) (q : ℕ → ℝ) : tval (t :: l) q = t.2 * q t.1 + tval l q := by simp [tval]
theorem tval_append (l m : List (ℕ × ℤ)) (q : ℕ → ℝ) : tval (l ++ m) q = tval l q + tval m q := by simp [tval]
theorem tval_scale (r : ℤ) (l : List (ℕ × ℤ)) (q : ℕ → ℝ) : tval (l.map fun u => (u.1, r * u.2)) q = r * tval l q := by
  induction l with
  | nil => simp [tval]
  | cons t l ih => rw [List.map_cons, tval_cons, tval_cons, ih]; push_cast; ring

theorem tval_affine (l : List (ℕ × ℤ)) (a b : ℕ → ℝ) (r s : ℝ) : tval l (fun i => r * a i + s * b i) = r * tval l a + s * tval l b := by
  induction l with
  | nil => simp [tval]
  | cons t l ih => rw [tval_cons, tval_cons, tval_cons, ih]; ring

theorem val_affine (f : Form) (a b : ℕ → ℝ) {r s : ℝ} (h : r + s = 1) : val f (fun i => r * a i + s * b i) = r * val f a + s * val f b := by
  unfold val; rw [tval_affine]; linear_combination -(f.1 : ℝ) * h

theorem tval_coef {n : ℕ} (l : List (ℕ × ℤ)) (h : ∀ u ∈ l, u.1 < n) (q : ℕ → ℝ) : tval l q = ∑ i ∈ range n, (coef l i : ℝ) * q i := by
  induction l with
  | nil => simp [tval, coef]
  | cons t l ih =>
    rw [tval_cons, ih fun u hu => h u (List.mem_cons_of_mem _ hu)]
    have : ∀ i, (coef (t :: l) i : ℝ) * q i = (if t.1 = i then (t.2 : ℝ) * q i else 0) + coef l i * q i := fun i => by
      simp only [coef, List.map_cons, List.sum_cons]; split_ifs <;> push_cast <;> ring
    simp only [this]
    rw [sum_add_distrib, sum_ite_eq, if_pos (mem_range.2 (h t List.mem_cons_self))]

/-- The point of a bit mask. -/
def pt (c : ℕ) (i : ℕ) : ℝ := if c.testBit i then 1 else 0

theorem val_pt (f : Form) (c : ℕ) : val f (pt c) = ival f c := by
  have : ∀ l : List (ℕ × ℤ), tval l (pt c) = ((l.map fun t => if c.testBit t.1 then t.2 else 0).sum : ℤ) := fun l => by
    induction l with
    | nil => simp [tval]
    | cons t l ih => rw [tval_cons, ih, List.map_cons, List.sum_cons]; unfold pt; split_ifs <;> push_cast <;> ring
  unfold val ival; rw [this]; push_cast; ring

namespace Data
variable {D : Data}

/-- `q` satisfies the inequalities of `D`. -/
structure Holds (D : Data) (q : ℕ → ℝ) : Prop where
  con : ∀ j < D.cons.length, 0 ≤ val (D.con j) q
  base : ∀ j < D.bases.length, val (D.base j) q = 0

theorem combination (l m : List (ℕ × ℤ)) (q : ℕ → ℝ) : (l.map fun t => (t.2 : ℝ) * val (D.con t.1) q).sum + (m.map fun t => (t.2 : ℝ) * val (D.base t.1) q).sum =
    D.const l m + tval (D.terms l m) q := by
  have key : ∀ (f : ℕ → Form) (l : List (ℕ × ℤ)), (l.map fun t => (t.2 : ℝ) * val (f t.1) q).sum =
      ((l.map fun t => t.2 * (f t.1).1).sum : ℤ) + tval (l.flatMap fun t => (f t.1).2.map fun u => (u.1, t.2 * u.2)) q := fun f l => by
    induction l with
    | nil => simp [tval]
    | cons t l ih => rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.flatMap_cons, tval_append, tval_scale]; unfold val; push_cast; ring
  rw [key, key, terms, tval_append, const]; push_cast; ring

/-- **The tree gives a colouring that is tight wherever `q` is.** -/
theorem tree_sound {q : ℕ → ℝ} (h : D.Holds q) : ∀ (t : Tree) (T N : ℕ), D.okTree t T N = true → (∀ j, T.testBit j → val (D.con j) q = 0) → (∀ j, N.testBit j → 0 < val (D.con j) q) →
    ∃ c, D.okCol c = true ∧ ∀ j < D.cons.length, val (D.con j) q = 0 → ival (D.con j) c = 0
  | .col c, T, N, ok, _, hN => by
    simp only [okTree, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at ok
    exact ⟨c, ok.1, fun j hj h0 => (ok.2 j hj).resolve_left fun hb => (hN j hb).ne' h0⟩
  | .no l m, T, N, ok, hT, hN => by
    exfalso
    simp only [okTree, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at ok
    obtain ⟨⟨⟨hl, hm⟩, hL, hc⟩, hC⟩ := ok
    have e := combination (D := D) l m q
    have z : tval (D.terms l m) q = 0 := by rw [tval_coef _ hL]; exact sum_eq_zero fun i hi => by rw [hc i (mem_range.1 hi)]; simp
    have zm : (m.map fun t => (t.2 : ℝ) * val (D.base t.1) q).sum = 0 := by
      refine List.sum_eq_zero fun r hr => ?_
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
      rw [h.base _ (hm t ht), mul_zero]
    have nn : ∀ r ∈ l.map fun t => (t.2 : ℝ) * val (D.con t.1) q, 0 ≤ r := fun r hr => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
      rcases (hl t ht).2 with h0 | h0
      · exact mul_nonneg (by exact_mod_cast h0) (h.con _ (hl t ht).1)
      · rw [hT _ h0, mul_zero]
    have s0 := List.sum_nonneg nn
    rw [z, zm, add_zero, add_zero] at e
    rcases hC with hC | ⟨hC, t, ht, hb, hp⟩
    · have : (D.const l m : ℝ) < 0 := by exact_mod_cast hC
      linarith
    · have p := List.single_le_sum nn _ (List.mem_map.2 ⟨t, ht, rfl⟩)
      have : 0 < (t.2 : ℝ) * val (D.con t.1) q := mul_pos (by exact_mod_cast hp) (hN _ hb)
      rw [e, hC] at p; simp at p; linarith
  | .ask k y z, T, N, ok, hT, hN => by
    simp only [okTree, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases (h.con k ok.1.1).eq_or_lt with e | e
    · refine tree_sound h y _ N ok.1.2 (fun j hj => ?_) hN
      rw [Nat.testBit_or, Nat.testBit_two_pow] at hj
      rcases Bool.or_eq_true_iff.1 hj with a | a
      · exact hT j a
      · rw [← of_decide_eq_true a]; exact e.symm
    · refine tree_sound h z T _ ok.2 hT fun j hj => ?_
      rw [Nat.testBit_or, Nat.testBit_two_pow] at hj
      rcases Bool.or_eq_true_iff.1 hj with a | a
      · exact hN j a
      · rw [← of_decide_eq_true a]; exact e

/-! ### The graph -/

/-- What `okGraph` says. -/
structure Good (D : Data) : Prop where
  adj : ∀ i < D.n, ∀ j < D.n, (D.adj i j = true ↔ i ≠ j ∧ ((i, j) ∈ D.edges ∨ (j, i) ∈ D.edges))
  bases : ∀ b ∈ D.bases, b.1 < D.n ∧ b.2.1 < D.n ∧ b.2.2 < D.n ∧ D.adj b.1 b.2.1 = true ∧ D.adj b.1 b.2.2 = true ∧ D.adj b.2.1 b.2.2 = true
  all : ∀ i < D.n, ∀ j < D.n, ∀ k < D.n, D.adj i j = true → D.adj i k = true → D.adj j k = true →
    ∃ b ∈ D.bases, (i = b.1 ∨ i = b.2.1 ∨ i = b.2.2) ∧ (j = b.1 ∨ j = b.2.1 ∨ j = b.2.2) ∧ (k = b.1 ∨ k = b.2.1 ∨ k = b.2.2)
  covered : ∀ i < D.n, ∃ b ∈ D.bases, i = b.1 ∨ i = b.2.1 ∨ i = b.2.2
  cons : ∀ c ∈ D.cons, D.okCon c = true
  pos : ∀ i < D.n, D.cons[i]? = some (.pos i)

theorem good (h : D.okGraph = true) : D.Good := by
  simp only [okGraph, okTri, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem, Bool.not_eq_true',
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨fun i hi j hj => ?_, fun b hb => ?_, fun i hi j hj k hk a1 a2 a3 => ?_, fun i hi => ?_, h5, fun i hi => ?_⟩
  · rw [h1 i hi j hj]; simp
  · have := h2 b hb; tauto
  · rcases h3 i hi j hj with a | a
    · rw [a1] at a; cases a
    · rcases a k hk with a | ⟨b, hb, a⟩
      · rw [a2, a3] at a; cases a
      · have e1 := a i (by simp); have e2 := a j (by simp); have e3 := a k (by simp)
        exact ⟨b, hb, by tauto, by tauto, by tauto⟩
  · obtain ⟨b, hb, a⟩ := h4 i hi; exact ⟨b, hb, by tauto⟩
  · have := h6 i hi
    split at this
    · rename_i k e; rw [e, beq_iff_eq.1 this]
    · cases this

theorem val_base (b : ℕ × ℕ × ℕ) (q : ℕ → ℝ) : val (baseForm b) q = 1 - q b.1 - q b.2.1 - q b.2.2 := by simp [val, baseForm, tval]; ring

theorem base_mem {b : ℕ × ℕ × ℕ} (hb : b ∈ D.bases) : ∃ j < D.bases.length, D.base j = baseForm b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hb
  exact ⟨j, hj, by unfold base; rw [List.getD_eq_getElem _ _ hj]⟩

theorem con_pos (g : D.Good) {i : ℕ} (hi : i < D.n) : i < D.cons.length ∧ ∀ q, val (D.con i) q = q i := by
  have e := g.pos i hi
  refine ⟨(List.getElem?_eq_some_iff.1 e).1, fun q => ?_⟩
  unfold con; rw [List.getD_eq_getElem?_getD, e]; simp [val, Con.form, tval]

theorem okCol_holds {c : ℕ} (h : D.okCol c = true) : D.Holds (pt c) := by
  simp only [okCol, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨fun j hj => by rw [val_pt]; exact_mod_cast h.2 j hj, fun j hj => by rw [val_pt, h.1.2 j hj]; norm_num⟩

theorem graph_adj (g : D.Good) (i j : Fin D.n) : (graphOf D.n D.edges).Adj i j ↔ D.adj i j = true := by
  rw [g.adj i i.2 j j.2]; simp [graphOf, Fin.ext_iff]

theorem okCol_mixture (g : D.Good) {c : ℕ} (h : D.okCol c = true) : Mixture (graphOf D.n D.edges) fun i => pt c i := by
  classical
  have H := okCol_holds h
  simp only [okCol, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  have col : IsColouring (graphOf D.n D.edges) (univ.filter fun i : Fin D.n => c.testBit i) := by
    refine ⟨fun v hv w hw a => ?_, fun t ht => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hv hw
      have a' := (graph_adj g v w).1 a
      rcases h.1.1 v v.2 with b | b
      · rw [hv] at b; cases b
      · have := congrArg (fun m => m.testBit w) b
        simp only [Nat.testBit_and, Nat.zero_testBit] at this
        unfold adj at a'; rw [a', hw] at this; cases this
    · obtain ⟨u, v, w, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      obtain ⟨b, hb, e1, e2, e3⟩ := g.all u u.2 v v.2 w w.2 ((graph_adj g _ _).1 h1) ((graph_adj g _ _).1 h2) ((graph_adj g _ _).1 h3)
      obtain ⟨j, hj, e⟩ := base_mem hb
      have z := H.base j hj
      rw [e, val_base] at z
      have : c.testBit b.1 = true ∨ c.testBit b.2.1 = true ∨ c.testBit b.2.2 = true := by
        by_contra hn; push Not at hn
        simp [pt, hn] at z
      have n1 : u.1 ≠ v.1 := fun e => h1.ne (Fin.ext e)
      have n2 : u.1 ≠ w.1 := fun e => h2.ne (Fin.ext e)
      have n3 : v.1 ≠ w.1 := fun e => h3.ne (Fin.ext e)
      have : c.testBit u = true ∨ c.testBit v = true ∨ c.testBit w = true := by
        rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> rcases e3 with e3 | e3 | e3 <;>
          first
          | exact absurd (e1.trans e2.symm) n1
          | exact absurd (e1.trans e3.symm) n2
          | exact absurd (e2.trans e3.symm) n3
          | (rw [e1, e2, e3]; tauto)
      rcases this with a | a | a
      exacts [⟨u, by simp, by simpa using a⟩, ⟨v, by simp, by simpa using a⟩, ⟨w, by simp, by simpa using a⟩]
  have e : (fun i : Fin D.n => pt c i) = ind (univ.filter fun i : Fin D.n => c.testBit i) := by ext i; simp [pt, ind]
  rw [e]; exact ⟨_, mix_single col⟩

theorem mixture_congr {V : Type} [Fintype V] {G : SimpleGraph V} {p q : V → ℝ} (h : ∀ v, p v = q v) (hp : Mixture G p) : Mixture G q := by rwa [← funext h]

/-- **A checked certificate proves the hull theorem for its graph.** -/
theorem mixture_of_holds (h : D.check = true) : ∀ (k : ℕ) (q : ℕ → ℝ), D.Holds q → ((range D.cons.length).filter fun j => val (D.con j) q ≠ 0).card = k →
    Mixture (graphOf D.n D.edges) fun i => q i := by
  classical
  unfold check at h
  rw [Bool.and_eq_true] at h
  have g := good h.1
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro q hq hk
  obtain ⟨c, hc, tight⟩ := tree_sound hq D.tree 0 0 h.2 (by simp) (by simp)
  have Hc := okCol_holds hc
  have Mc := okCol_mixture g hc
  by_cases hall : ∀ j < D.cons.length, val (D.con j) (pt c) ≤ val (D.con j) q
  · -- then `q` is the colouring
    refine mixture_congr (fun i => ?_) Mc
    have le : ∀ i < D.n, pt c i ≤ q i := fun i hi => by
      have := hall i (con_pos g hi).1
      rwa [(con_pos g hi).2, (con_pos g hi).2] at this
    obtain ⟨b, hb, e⟩ := g.covered i i.2
    obtain ⟨j, hj, eb⟩ := base_mem hb
    have z1 := Hc.base j hj; have z2 := hq.base j hj
    rw [eb, val_base] at z1 z2
    obtain ⟨b1, b2, b3, -⟩ := g.bases b hb
    have l1 := le _ b1; have l2 := le _ b2; have l3 := le _ b3
    rcases e with e | e | e <;> rw [e] <;> linarith
  · push Not at hall
    obtain ⟨j₁, hj₁, lt₁⟩ := hall
    let J := (range D.cons.length).filter fun j => 0 < val (D.con j) (pt c)
    have m₁ : j₁ ∈ J := mem_filter.2 ⟨mem_range.2 hj₁, (hq.con j₁ hj₁).trans_lt lt₁⟩
    obtain ⟨j₀, m₀, hmin⟩ := exists_min_image J (fun j => val (D.con j) q / val (D.con j) (pt c)) ⟨j₁, m₁⟩
    obtain ⟨r₀, p₀⟩ := mem_filter.1 m₀
    have r₀' := mem_range.1 r₀
    set t := val (D.con j₀) q / val (D.con j₀) (pt c) with ht
    have t1 : t < 1 := (hmin j₁ m₁).trans_lt ((div_lt_one (mem_filter.1 m₁).2).2 lt₁)
    have ne0 : val (D.con j₀) q ≠ 0 := fun e => by
      have := tight j₀ r₀' e
      rw [val_pt, this] at p₀; simp at p₀
    have t0 : 0 ≤ t := div_nonneg (hq.con _ r₀') p₀.le
    have ht0 : t * val (D.con j₀) (pt c) = val (D.con j₀) q := div_mul_cancel₀ _ p₀.ne'
    have s0 : 0 < 1 - t := by linarith
    let q' : ℕ → ℝ := fun i => (1 - t)⁻¹ * q i + (-(1 - t)⁻¹ * t) * pt c i
    have aff : ∀ f, val f q' = (1 - t)⁻¹ * (val f q - t * val f (pt c)) := fun f => by
      rw [val_affine f q (pt c) (by field_simp; ring)]; ring
    have H' : D.Holds q' := by
      refine ⟨fun j hj => ?_, fun j hj => by rw [aff, hq.base j hj, Hc.base j hj]; ring⟩
      rw [aff]
      refine mul_nonneg (inv_nonneg.2 s0.le) (sub_nonneg.2 ?_)
      rcases (Hc.con j hj).eq_or_lt with e | e
      · rw [← e, mul_zero]; exact hq.con j hj
      · exact (le_div_iff₀ e).1 (hmin j (mem_filter.2 ⟨mem_range.2 hj, e⟩))
    have sub : (range D.cons.length).filter (fun j => val (D.con j) q' ≠ 0) ⊂ (range D.cons.length).filter fun j => val (D.con j) q ≠ 0 := by
      refine ⟨fun j hj => ?_, fun hs => ?_⟩
      · obtain ⟨a, b⟩ := mem_filter.1 hj
        refine mem_filter.2 ⟨a, fun e => b ?_⟩
        rw [aff, e, val_pt, tight j (mem_range.1 a) e]; simp
      · refine (mem_filter.1 (hs (mem_filter.2 ⟨r₀, ne0⟩))).2 ?_
        rw [aff, ht0, sub_self, mul_zero]
    have M' := ih _ (hk ▸ card_lt_card sub) q' H' rfl
    refine mixture_congr (fun i => ?_) (Mc.mix t0 t1.le M')
    simp only [q']; field_simp; ring

/-- The rules, with those on pentagons and gadgets only if asked for. -/
structure RulesIf (P Q : Prop) {V : Type} (G : SimpleGraph V) (p : V → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ p v
  base : ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → p u + p v + p w = 1
  edge : ∀ v w, G.Adj v w → p v + p w ≤ 1
  pentagon : P → ∀ r : Fin 5 → V, Function.Injective r → (∀ i, G.Adj (r i) (r (i + 1))) → ∑ i, p (r i) ≤ 2
  clifton : Q → ∀ x y a b c a' b' c', IsClifton G x y a b c a' b' c' → p x + p y ≤ 1
  plane : ∀ (x : V) (y a : Fin 3 → V), Function.Injective y → (∀ i j, i ≠ j → G.Adj (a i) (a j)) → (∀ i, a i ≠ x) → (∀ i, G.Adj x (y i) ∧ G.Adj (y i) (a i)) →
    2 * p x + ∑ i, p (y i) ≤ 2

/-- **The hull theorem for a checked graph**, with only the kinds of inequalities that occur in its certificate. -/
theorem mixture (h : D.check = true) {p : Fin D.n → ℝ} (R : RulesIf (D.hasPent = true) (D.hasClif = true) (graphOf D.n D.edges) p) : Mixture (graphOf D.n D.edges) p := by
  have g := good (Bool.and_eq_true_iff.1 h).1
  let q : ℕ → ℝ := fun i => if h : i < D.n then p ⟨i, h⟩ else 0
  have hq : ∀ {i} (h : i < D.n), q i = p ⟨i, h⟩ := fun h => dif_pos h
  have A : ∀ {i j} (hi : i < D.n) (hj : j < D.n), D.adj i j = true → (graphOf D.n D.edges).Adj ⟨i, hi⟩ ⟨j, hj⟩ := fun hi hj a => (graph_adj g ⟨_, hi⟩ ⟨_, hj⟩).2 a
  refine mixture_congr (fun i => hq i.2) (mixture_of_holds h _ q ⟨fun j hj => ?_, fun j hj => ?_⟩ rfl)
  · have m : D.cons.getD j (.pos 0) ∈ D.cons := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    have ok := g.cons _ m
    unfold con
    generalize D.cons.getD j (.pos 0) = c at m ok ⊢
    cases c with
    | pos i =>
      simp only [okCon, decide_eq_true_eq] at ok
      simp only [val, Con.form, tval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [hq ok]; have := R.nonneg ⟨i, ok⟩; push_cast; linarith
    | edge i j =>
      simp only [okCon, decide_eq_true_eq, Bool.and_eq_true] at ok
      obtain ⟨⟨h1, h2⟩, h3⟩ := ok
      simp only [val, Con.form, tval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [hq h1, hq h2]; have := R.edge _ _ (A h1 h2 h3); push_cast; linarith
    | pent a b c d e =>
      simp only [okCon, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2, h3, h4, h5⟩, nd⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩ := ok
      have P : D.hasPent = true := List.any_eq_true.2 ⟨_, m, rfl⟩
      have := R.pentagon P ![⟨a, h1⟩, ⟨b, h2⟩, ⟨c, h3⟩, ⟨d, h4⟩, ⟨e, h5⟩] (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have := congrArg Fin.val hij; dsimp at this; omega)) (by
        intro i; fin_cases i; exacts [A _ _ a1, A _ _ a2, A _ _ a3, A _ _ a4, A _ _ a5])
      simp only [val, Con.form, tval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [hq h1, hq h2, hq h3, hq h4, hq h5]
      rw [Fin.sum_univ_five] at this
      change p ⟨a, h1⟩ + p ⟨b, h2⟩ + p ⟨c, h3⟩ + p ⟨d, h4⟩ + p ⟨e, h5⟩ ≤ 2 at this
      push_cast; linarith
    | clif x y a b c a' b' c' =>
      simp only [okCon, okTri, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, ⟨t1, t2⟩, t3⟩, ⟨s1, s2⟩, s3⟩, d1, d2, d3⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩ := ok
      have Q : D.hasClif = true := List.any_eq_true.2 ⟨_, m, rfl⟩
      have := R.clifton Q ⟨x, h1⟩ ⟨y, h2⟩ ⟨a, h3⟩ ⟨b, h4⟩ ⟨c, h5⟩ ⟨a', h6⟩ ⟨b', h7⟩ ⟨c', h8⟩
        ⟨⟨A _ _ t1, A _ _ t2, A _ _ t3⟩, ⟨A _ _ s1, A _ _ s2, A _ _ s3⟩, by
          rintro v (rfl | rfl | rfl)
          exacts [by simpa [Fin.ext_iff] using d1, by simpa [Fin.ext_iff] using d2, by simpa [Fin.ext_iff] using d3], ⟨A _ _ a1, A _ _ a2⟩, ⟨A _ _ a3, A _ _ a4⟩, A _ _ a5⟩
      simp only [val, Con.form, tval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [hq h1, hq h2]; push_cast; linarith
    | plane x y₀ y₁ y₂ a₀ a₁ a₂ =>
      simp only [okCon, okTri, decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at ok
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, nd⟩, ⟨t1, t2⟩, t3⟩, nx⟩, a1⟩, a2⟩, a3⟩, b1⟩, b2⟩, b3⟩ := ok
      have := R.plane ⟨x, h1⟩ ![⟨y₀, h2⟩, ⟨y₁, h3⟩, ⟨y₂, h4⟩] ![⟨a₀, h5⟩, ⟨a₁, h6⟩, ⟨a₂, h7⟩] (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at nd
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; have := congrArg Fin.val hij; dsimp at this; omega))
        (by intro i j ij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact A _ _ t1 | exact A _ _ t2 | exact A _ _ t3 | exact (A _ _ t1).symm | exact (A _ _ t2).symm | exact (A _ _ t3).symm)
        (by intro i e; have e' := congrArg Fin.val e; fin_cases i <;> dsimp at e' <;> exact nx (by omega))
        (by intro i; fin_cases i; exacts [⟨A _ _ a1, A _ _ b1⟩, ⟨A _ _ a2, A _ _ b2⟩, ⟨A _ _ a3, A _ _ b3⟩])
      simp only [val, Con.form, tval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [hq h1, hq h2, hq h3, hq h4]
      rw [Fin.sum_univ_three] at this
      change 2 * p ⟨x, h1⟩ + (p ⟨y₀, h2⟩ + p ⟨y₁, h3⟩ + p ⟨y₂, h4⟩) ≤ 2 at this
      push_cast; linarith
  · have m : D.bases.getD j (0, 0, 0) ∈ D.bases := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    obtain ⟨b1, b2, b3, a1, a2, a3⟩ := g.bases _ m
    unfold base; rw [val_base, hq b1, hq b2, hq b3]
    have := R.base _ _ _ (A b1 b2 a1) (A b1 b3 a2) (A b2 b3 a3)
    linarith

end Data

/-- Mixtures go along isomorphisms. -/
theorem Mixture.iso {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {p : W → ℝ} (h : Mixture H p) : Mixture G fun v => p (e v) := by
  classical
  obtain ⟨μ, h⟩ := h
  let f : Finset V ≃ Finset W := e.toEquiv.finsetCongr
  have hf : ∀ c v, e v ∈ f c ↔ v ∈ c := fun c v => by
    have : f c = c.map e.toEquiv.toEmbedding := rfl
    rw [this]; exact mem_map' e.toEquiv.toEmbedding
  refine ⟨fun c => μ (f c), fun c => h.nonneg _, fun c hc => ?_, by rw [← h.total]; exact f.sum_comp μ, fun v => ?_⟩
  · have k := h.support _ hc
    refine ⟨fun v hv w hw a => k.apart _ ((hf c v).2 hv) _ ((hf c w).2 hw) (e.map_rel_iff.2 a), fun t ht => ?_⟩
    obtain ⟨u, v, w, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
    obtain ⟨r, m, n⟩ := k.meets {e u, e v, e w} (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, e.map_rel_iff.2 h1, e.map_rel_iff.2 h2, e.map_rel_iff.2 h3, rfl⟩)
    simp only [mem_insert, mem_singleton] at m
    rcases m with rfl | rfl | rfl
    exacts [⟨u, by simp, (hf c _).1 n⟩, ⟨v, by simp, (hf c _).1 n⟩, ⟨w, by simp, (hf c _).1 n⟩]
  · rw [h.marginal, ← f.sum_comp]
    refine sum_congr rfl fun c _ => ?_
    congr 1
    by_cases hv : v ∈ c
    · rw [ind_of_mem hv, ind_of_mem ((hf c v).2 hv)]
    · rw [ind_of_not hv, ind_of_not fun h => hv ((hf c v).1 h)]

end SphericalMixtures
