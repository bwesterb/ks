import LeafMeasure.Tree

/-! # One random leaf for a whole tree, and the root (095, sections 1 and 3) -/

open scoped InnerProductSpace
open SimpleGraph
open TriangleRules ThreeSquares FourAngles MissedAngles

namespace LeafMeasure

variable {V : Type} {G : SimpleGraph V} {v : V → E} {ℓ : V → V → Fin 3}

/-- **A tree of sides**: different interior rays at the vertices, a side with its label on every edge. -/
structure Sides (G : SimpleGraph V) (v : V → E) (ℓ : V → V → Fin 3) : Prop where
  tree : G.IsTree
  unit : ∀ x, ‖v x‖ = 1
  interior : ∀ x k, v x k ≠ 0
  different : ∀ x y, x ≠ y → v x ≠ v y ∧ v x ≠ -v y
  side : ∀ x y, G.Adj x y → Side (v x) (v y) (ℓ x y)
  symm : ∀ x y, G.Adj x y → ℓ x y = ℓ y x

/-- At each vertex the labels of the sides are different. -/
theorem Sides.inj (S : Sides G v ℓ) {x y y' : V} (h : G.Adj x y) (h' : G.Adj x y') (e : ℓ x y = ℓ x y') : y = y' := by
  by_contra ne
  have d := S.different y' y (Ne.symm ne)
  have k := S.side x y' h'
  rw [← e] at k
  rcases consecutive (S.side x y h).symm k with r | r
  exacts [d.1 r, d.2 r]

/-- **The new leaves**: a vertex and a label that no side at it has. -/
def Lf (G : SimpleGraph V) (ℓ : V → V → Fin 3) : Type := {p : V × Fin 3 // ∀ y, G.Adj p.1 y → ℓ p.1 y ≠ p.2}

/-- The mass of a leaf. -/
def mass (v : V → E) (a : Lf G ℓ) : ℝ := sqc (v a.1.1) a.1.2

/-- **The leaves that give the vertex `z` the label `i`**: those behind the side of label `i`, or the leaf of label `i` at `z` itself. -/
def share (G : SimpleGraph V) (ℓ : V → V → Fin 3) (z : V) (i : Fin 3) : Set (Lf G ℓ) := {a | (∃ y, G.Adj z y ∧ ℓ z y = i ∧ a.1.1 ∈ branch G z y) ∨ a.1 = (z, i)}

theorem mass_pos (S : Sides G v ℓ) (a : Lf G ℓ) : 0 < mass v a := sqc_pos (S.interior _ _)

/-- **Every leaf gives every vertex exactly one label.** -/
theorem one_label (S : Sides G v ℓ) (a : Lf G ℓ) (z : V) : ∃! i, a ∈ share G ℓ z i := by
  obtain ⟨⟨w, l⟩, hl⟩ := a
  by_cases e : w = z
  · subst e
    refine ⟨l, Or.inr rfl, ?_⟩
    rintro i (⟨y, hy, -, h⟩ | h)
    · exact (not_mem S.tree.IsAcyclic hy h).elim
    · exact (Prod.ext_iff.1 h).2.symm
  · obtain ⟨y, hy, h⟩ := exists_branch S.tree e
    refine ⟨ℓ z y, Or.inl ⟨y, hy, rfl, h⟩, ?_⟩
    rintro i (⟨y', hy', rfl, h'⟩ | h')
    · by_cases c : y = y'
      · rw [c]
      · exact (disjoint_branches S.tree hy hy' c h h').elim
    · exact (e (Prod.ext_iff.1 h').1).elim

theorem share_side (S : Sides G v ℓ) {x y : V} (h : G.Adj x y) (a : Lf G ℓ) : a ∈ share G ℓ x (ℓ x y) ↔ a.1.1 ∈ branch G x y := by
  constructor
  · rintro (⟨y', hy', e, h'⟩ | e)
    · rwa [S.inj hy' h e] at h'
    · exact absurd (by rw [e]) (a.2 y (by rw [e]; exact h))
  · exact fun h' => Or.inl ⟨y, h, rfl, h'⟩

/-- **For every side of label `i`, exactly one end gets `i`.** -/
theorem one_end (S : Sides G v ℓ) {x y : V} (h : G.Adj x y) (a : Lf G ℓ) : a ∈ share G ℓ x (ℓ x y) ↔ a ∉ share G ℓ y (ℓ x y) := by
  rw [share_side S h, S.symm x y h, share_side S h.symm]; exact compl S.tree h _

variable [Fintype V]

open Classical in
noncomputable instance : Fintype (Lf G ℓ) := inferInstanceAs (Fintype {p : V × Fin 3 // ∀ y, G.Adj p.1 y → ℓ p.1 y ≠ p.2})

open Classical in
/-- The labels missing at a vertex. -/
theorem missing (S : Sides G v ℓ) (z : V) (f : Fin 3 → ℝ) : ∑ i, (if ∀ y, G.Adj z y → ℓ z y ≠ i then f i else 0) = ∑ i, f i - ∑ b, (if G.Adj z b then f (ℓ z b) else 0) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter (fun b => G.Adj z b)]
  have inj : Set.InjOn (ℓ z) (Finset.univ.filter fun b => G.Adj z b) := fun a ha b hb e =>
    S.inj (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2 e
  rw [← Finset.sum_image (f := f) inj, ← Finset.sum_filter, add_comm, ← Finset.sum_union]
  · congr 1; ext i
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : ∃ b, G.Adj z b ∧ ℓ z b = i
    · exact Or.inl h
    · exact Or.inr fun y hy e => h ⟨y, hy, e⟩
  · rw [Finset.disjoint_left]
    intro i h1 h2
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h1
    exact (Finset.mem_filter.1 h2).2 b (Finset.mem_filter.1 hb).2 e

open Classical in
/-- Sums over the leaves at a set of vertices. -/
theorem leaf_sum (S : Sides G v ℓ) (B : V → Prop) (f : V → Fin 3 → ℝ) : ∑ a : Lf G ℓ, (if B a.1.1 then f a.1.1 a.1.2 else 0) =
    ∑ z ∈ Finset.univ.filter B, (∑ i, f z i) - ∑ z ∈ Finset.univ.filter B, ∑ b, (if G.Adj z b then f z (ℓ z b) else 0) := by
  rw [← Finset.sum_sub_distrib]
  have e : ∑ a : Lf G ℓ, (if B a.1.1 then f a.1.1 a.1.2 else 0) = ∑ p : V × Fin 3, if ∀ y, G.Adj p.1 y → ℓ p.1 y ≠ p.2 then (if B p.1 then f p.1 p.2 else 0) else 0 := by
    symm
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype _ (fun p => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)) fun p : V × Fin 3 => if B p.1 then f p.1 p.2 else 0
  rw [e, Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : B z
  · simp only [if_pos h]; exact missing S z (f z)
  · simp only [if_neg h, ite_self, Finset.sum_const_zero]

theorem coords (S : Sides G v ℓ) (z : V) : ∑ i, sqc (v z) i = 1 := by rw [Fin.sum_univ_three]; exact sqc_sum (S.unit z)

theorem edge_one (S : Sides G v ℓ) (a b : V) (h : G.Adj a b) : sqc (v a) (ℓ a b) + sqc (v b) (ℓ b a) = 1 := by rw [← S.symm a b h]; exact (S.side a b h).sum

/-- **There are `m + 2` leaves.** -/
theorem leaf_count (S : Sides G v ℓ) : Fintype.card (Lf G ℓ) = Fintype.card V + 2 := by
  classical
  have h := leaf_sum S (fun _ => True) fun _ _ => 1
  have t := tree_sum S.tree (q := fun _ _ => 1 / 2) fun _ _ _ => by norm_num
  have t' : ∑ a, ∑ b, (if G.Adj a b then (1:ℝ) else 0) = 2 * (Fintype.card V - 1) := by
    rw [← t, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> norm_num
  simp only [if_true, Finset.filter_true, t', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin] at h
  have : (Fintype.card (Lf G ℓ) : ℝ) = Fintype.card V + 2 := by rw [h]; push_cast; ring
  exact_mod_cast this

/-- **The masses of the leaves add up to one.** -/
theorem mass_total (S : Sides G v ℓ) : ∑ a : Lf G ℓ, mass v a = 1 := by
  classical
  have h := leaf_sum S (fun _ => True) fun z i => sqc (v z) i
  simp only [if_true, Finset.filter_true] at h
  rw [tree_sum S.tree (q := fun a b => sqc (v a) (ℓ a b)) (edge_one S)] at h
  simp only [coords S, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact h.trans (by ring)

open Classical in
/-- **The squared coordinates are the probabilities**: the leaves that give `z` the label `i` have together the mass `zᵢ²`. -/
theorem marginal (S : Sides G v ℓ) (z : V) (i : Fin 3) : ∑ a ∈ Finset.univ.filter (· ∈ share G ℓ z i), mass v a = sqc (v z) i := by
  by_cases h : ∃ y, G.Adj z y ∧ ℓ z y = i
  · obtain ⟨y, hy, rfl⟩ := h
    have h := leaf_sum S (fun w => w ∈ branch G z y) fun z i => sqc (v z) i
    rw [branch_sum S.tree hy (q := fun a b => sqc (v a) (ℓ a b)) (edge_one S)] at h
    simp only [coords S, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    rw [Finset.sum_filter]
    simp only [share_side S hy]
    have e := edge_one S z y hy
    exact h.trans (by linarith)
  · push Not at h
    obtain ⟨a0, h0⟩ : ∃ a0 : Lf G ℓ, a0.1 = (z, i) := ⟨⟨(z, i), h⟩, rfl⟩
    have : Finset.univ.filter (· ∈ share G ℓ z i) = {a0} := by
      ext a
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, ⟨y, hy, e, -⟩ | e⟩
        · exact (h y hy e).elim
        · exact Subtype.ext (e.trans h0.symm)
      · rintro rfl; exact ⟨Finset.mem_univ _, Or.inr h0⟩
    rw [this, Finset.sum_singleton]; unfold mass; rw [h0]

/-! ### The root -/

/-- **An orientation of section 3**: each side points to an end with square at least 1/2 in its label (`A a b`: the arrow from `a` to `b`). -/
structure Arrows (G : SimpleGraph V) (v : V → E) (ℓ : V → V → Fin 3) (A : V → V → Prop) : Prop where
  adj : ∀ a b, A a b → G.Adj a b
  one : ∀ a b, G.Adj a b → (A a b ↔ ¬A b a)
  high : ∀ a b, A a b → 1 / 2 ≤ sqc (v b) (ℓ a b)

omit [Fintype V] in
theorem exists_arrows (S : Sides G v ℓ) : ∃ A, Arrows G v ℓ A := by
  classical
  let r : V → V → Prop := WellOrderingRel
  refine ⟨fun a b => G.Adj a b ∧ (1 / 2 < sqc (v b) (ℓ a b) ∨ sqc (v b) (ℓ a b) = 1 / 2 ∧ r a b), fun a b h => h.1, fun a b h => ?_, fun a b h => ?_⟩
  · have e := (S.side a b h).sum
    rw [← S.symm a b h]
    simp only [h, h.symm, true_and]
    rcases lt_trichotomy (sqc (v b) (ℓ a b)) (1 / 2) with c | c | c
    · refine ⟨fun h => ?_, fun h => absurd (Or.inl (by linarith)) h⟩
      rcases h with h | h <;> linarith
    · have c' : sqc (v a) (ℓ a b) = 1 / 2 := by linarith
      simp only [c, c', lt_irrefl, false_or, true_and]
      constructor
      · exact fun h h' => asymm_of r h h'
      · intro h'
        rcases trichotomous_of r a b with t | t | t
        exacts [t, absurd t h.ne, absurd t h']
    · refine ⟨fun _ h => ?_, fun _ => Or.inl c⟩
      rcases h with h | h <;> linarith
  · rcases h.2 with c | c
    exacts [c.le, c.1.ge]

omit [Fintype V] in
/-- No vertex receives two arrows. -/
theorem one_arrow (S : Sides G v ℓ) {A : V → V → Prop} (O : Arrows G v ℓ A) {a b z : V} (ha : A a z) (hb : A b z) : a = b := by
  have h1 := O.high _ _ ha; have h2 := O.high _ _ hb
  have a1 := O.adj _ _ ha; have a2 := O.adj _ _ hb
  rw [S.symm _ _ a1] at h1; rw [S.symm _ _ a2] at h2
  by_contra ne
  have := two_lt (S.unit z) (S.interior z) (i := ℓ z a) (k := ℓ z b) fun e => ne (S.inj a1.symm a2.symm e)
  linarith

open Classical in
theorem arrows_in (S : Sides G v ℓ) {A : V → V → Prop} (O : Arrows G v ℓ A) (z : V) : ∑ b, (if G.Adj z b then (if A b z then (1:ℝ) else 0) else 0) = if ∃ b, A b z then 1 else 0 := by
  by_cases h : ∃ b, A b z
  · obtain ⟨b, hb⟩ := h
    rw [if_pos ⟨b, hb⟩, Finset.sum_eq_single b, if_pos (O.adj _ _ hb).symm, if_pos hb]
    · intro c _ ne; rw [if_neg (fun hc => ne (one_arrow S O hc hb)), ite_self]
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [if_neg h]; push Not at h
    exact Finset.sum_eq_zero fun b _ => by rw [if_neg (h b), ite_self]

omit [Fintype V] in
theorem arrow_sum {A : V → V → Prop} (O : Arrows G v ℓ A) [DecidableRel A] (a b : V) (h : G.Adj a b) : (if A b a then (1:ℝ) else 0) + (if A a b then 1 else 0) = 1 := by
  have := O.one a b h
  by_cases c : A a b
  · rw [if_pos c, if_neg (this.1 c)]; norm_num
  · rw [if_neg c, if_pos (not_not.1 fun n => c (this.2 n))]; norm_num

/-- **The root**: exactly one vertex receives no arrow. -/
theorem root (S : Sides G v ℓ) {A : V → V → Prop} (O : Arrows G v ℓ A) : ∃! r, ∀ b, ¬A b r := by
  classical
  have t := tree_sum S.tree (q := fun a b => if A b a then (1:ℝ) else 0) (arrow_sum O)
  simp only [arrows_in S O] at t
  rw [Finset.sum_boole] at t
  have c := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) fun z => ∃ b, A b z
  have c1 : (Finset.univ.filter fun z => ¬∃ b, A b z).card = 1 := by
    have : ((Finset.univ.filter fun z => ∃ b, A b z).card : ℝ) + 1 = Fintype.card V := by linarith
    have : (Finset.univ.filter fun z => ∃ b, A b z).card + 1 = Fintype.card V := by exact_mod_cast this
    rw [Finset.card_univ] at c; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.1 c1
  have m : ∀ z, z = r ↔ ¬∃ b, A b z := fun z => by rw [← Finset.mem_singleton, ← hr]; simp
  exact ⟨r, not_exists.1 ((m r).1 rfl), fun z hz => (m z).2 (not_exists.2 hz)⟩

/-- **Every arrow points away from the root.** -/
theorem away (S : Sides G v ℓ) {A : V → V → Prop} (O : Arrows G v ℓ A) {r : V} (hr : ∀ b, ¬A b r) {x y : V} (h : A y x) : r ∈ branch G x y := by
  classical
  have xy := (O.adj _ _ h).symm
  rw [compl S.tree xy]
  intro hm
  have t := branch_sum S.tree xy.symm (q := fun a b => if A b a then (1:ℝ) else 0) (arrow_sum O)
  simp only [arrows_in S O, if_pos h] at t
  rw [Finset.sum_boole] at t
  have t : ((Finset.univ.filter (· ∈ branch G y x)).filter fun z => ∃ b, A b z).card = (Finset.univ.filter (· ∈ branch G y x)).card := by
    have : (((Finset.univ.filter (· ∈ branch G y x)).filter fun z => ∃ b, A b z).card : ℝ) = (Finset.univ.filter (· ∈ branch G y x)).card := by linarith
    exact_mod_cast this
  obtain ⟨b, hb⟩ := Finset.card_filter_eq_iff.1 t r (Finset.mem_filter.2 ⟨Finset.mem_univ _, hm⟩)
  exact hr b hb

/-- **Where the root can be** (section 3).  A path `w 0, …, w s` of at least two sides with a right angle between its ends: for every orientation the root lies in the branch from `w 0` towards `w s`
and in the branch from `w s` towards `w 0`. -/
theorem root_between (S : Sides G v ℓ) {A : V → V → Prop} (O : Arrows G v ℓ A) {r : V} (hr : ∀ b, ¬A b r) {w : ℕ → V} {s : ℕ} (s2 : 2 ≤ s) (ad : ∀ k < s, G.Adj (w k) (w (k + 1)))
    (path : ∀ k, k + 1 < s → w k ≠ w (k + 1 + 1)) (o : ⟪v (w 0), v (w s)⟫_ℝ = 0) : r ∈ branch G (w 0) (w 1) ∧ r ∈ branch G (w s) (w (s - 1)) := by
  have E := ends (x := fun k => v (w k)) (ℓ := fun k => ℓ (w k) (w (k + 1))) (s := s) (fun k hk => S.side _ _ (ad k hk)) (fun k hk e => path k hk (S.inj (ad k (by omega)).symm (ad (k + 1) hk) (by
    rw [← S.symm _ _ (ad k (by omega))]; exact e))) s2 o
  have into : ∀ {x y}, G.Adj x y → 1 / 2 < sqc (v x) (ℓ x y) → A y x := by
    intro x y h hx
    by_contra c
    have := O.high _ _ ((O.one x y h).2 c)
    have := (S.side x y h).sum
    linarith
  refine ⟨away S O hr (into (ad 0 (by omega)) E.1), away S O hr (into ?_ ?_)⟩
  · have := (ad (s - 1) (by omega)).symm; rwa [show s - 1 + 1 = s by omega] at this
  · have a := ad (s - 1) (by omega)
    have := E.2.1
    rw [S.symm _ _ a] at this
    rw [show s - 1 + 1 = s by omega] at this; exact this

/-- **No two further right angles at `x` in different branches at `x`.** -/
theorem one_direction (S : Sides G v ℓ) {w w' : ℕ → V} {s s' : ℕ} (s2 : 2 ≤ s) (s2' : 2 ≤ s') (e : w 0 = w' 0) (ne : w 1 ≠ w' 1) (ad : ∀ k < s, G.Adj (w k) (w (k + 1))) (ad' : ∀ k < s', G.Adj (w' k) (w' (k + 1)))
    (path : ∀ k, k + 1 < s → w k ≠ w (k + 1 + 1)) (path' : ∀ k, k + 1 < s' → w' k ≠ w' (k + 1 + 1)) (o : ⟪v (w 0), v (w s)⟫_ℝ = 0) : ⟪v (w' 0), v (w' s')⟫_ℝ ≠ 0 := by
  intro o'
  obtain ⟨A, O⟩ := exists_arrows S
  obtain ⟨r, hr, -⟩ := root S O
  have h := (root_between S O hr s2 ad path o).1
  have h' := (root_between S O hr s2' ad' path' o').1
  rw [← e] at h'
  exact disjoint_branches S.tree (ad 0 (by omega)) (by have := ad' 0 (by omega); rwa [← e] at this) ne h h'

end LeafMeasure
