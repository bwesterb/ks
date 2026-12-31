import PathSigns.Reorient
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Section 5: automorphisms of a graph with a placement

`rigid`: an automorphism that fixes an edge `x y`, changes the signs of the placement only by
reversals, and reverses neither `x` nor `y`, is the identity.  `card_edge_stabiliser`: at most
`4 N` automorphisms fix the ordered edge, `N` the number of normalised sign solutions of section 2
(`2 ^ h` in the text).  `card_automorphisms`: at most `8 |E| N` in all.
-/

namespace PathSigns

open TriangleRules

variable {V : Type*} {G : SimpleGraph V} {y : V → E}

theorem pluecker (a i j k x : E) : W i x k * W a x j = W i x j * W a x k + W a x i * W j x k := by unfold W; ring

theorem W_self (a x : E) : W a x a = 0 := by unfold W; ring

/-- The sign of a bit. -/
def sgn (z : ZMod 2) : ℝ := if z = 0 then 1 else -1

theorem sgn_sq (z : ZMod 2) : sgn z * sgn z = 1 := by unfold sgn; split_ifs <;> norm_num

theorem sgn_bit {r s : ℝ} {z : ZMod 2} (hr : r ≠ 0) (hs : s ≠ 0) (h : bit s = bit r + z) : 0 < sgn z * (r * s) := by
  have : bit (r * s) = z := by
    rw [bit_mul hr hs, h, ← add_assoc, two, zero_add]
  have n := mul_ne_zero hr hs
  unfold bit at this; unfold sgn
  split_ifs at this with c
  · rw [← this, ite_eq_right (by decide)]; linarith
  · rw [← this, ite_eq_left rfl, one_mul]; exact lt_of_le_of_ne (not_lt.1 c) n.symm

theorem sgn_add (z z' : ZMod 2) : sgn (z + z') = sgn z * sgn z' := by
  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases this z with rfl | rfl <;> rcases this z' with rfl | rfl <;> unfold sgn <;> simp [show (1 : ZMod 2) + 1 = 0 from by decide]

/-- `k` acts on the signs of the wedges like the reversals `ε`. -/
def ActsAs (G : SimpleGraph V) (y : V → E) (k : V → V) (ε : V → ZMod 2) : Prop :=
  ∀ x a b, G.Adj x a → G.Adj x b → a ≠ b →
    bit (W (y (k a)) (y (k x)) (y (k b))) = bit (W (y a) (y x) (y b)) + (ε a + ε x + ε b)

open Classical in
/-- Weight that turns the neighbour `i` of `x` to the positive side of `a`. -/
noncomputable def turn (y : V → E) (x a i : V) : ℝ := if i = a then 1 else W (y a) (y x) (y i)

/-- `i` comes before `j` in the half-turn at `x` that starts at `a`. -/
def Before (y : V → E) (x a i j : V) : Prop := 0 < turn y x a i * turn y x a j * W (y i) (y x) (y j)

theorem turn_self (x a : V) : turn y x a a = 1 := ite_eq_left rfl
theorem turn_of_ne {x a i : V} (h : i ≠ a) : turn y x a i = W (y a) (y x) (y i) := ite_eq_right h

theorem not_before_self (x a i : V) : ¬Before y x a i i := by unfold Before; rw [W_self]; simp

theorem not_before_first (x a i : V) : ¬Before y x a i a := by
  intro h
  by_cases c : i = a
  · subst c; exact not_before_self _ _ _ h
  · unfold Before at h
    rw [turn_self, turn_of_ne c, W_swap (y a) (y x) (y i)] at h
    nlinarith [sq_nonneg (W (y a) (y x) (y i))]

/-- **The order of section 2**: before is transitive. -/
theorem before_trans {x a i j k : V} (h1 : Before y x a i j) (h2 : Before y x a j k) : Before y x a i k := by
  have ja : j ≠ a := by rintro rfl; exact not_before_first _ _ _ h1
  have ka : k ≠ a := by rintro rfl; exact not_before_first _ _ _ h2
  have P := pluecker (y a) (y i) (y j) (y k) (y x)
  unfold Before at *
  have ek := turn_of_ne (y := y) (x := x) ka; have ej := turn_of_ne (y := y) (x := x) ja
  rw [← ek, ← ej] at P
  have tk : turn y x a k ≠ 0 := by intro e; rw [e] at h2; simp at h2
  have tj : turn y x a j ≠ 0 := by intro e; rw [e] at h2; simp at h2
  have ti : 0 ≤ turn y x a i * W (y a) (y x) (y i) := by
    by_cases c : i = a
    · subst c; rw [W_self, mul_zero]
    · rw [turn_of_ne c]; exact mul_self_nonneg _
  have pos : 0 < (turn y x a i * turn y x a k * W (y i) (y x) (y k)) * (turn y x a j * turn y x a j) := by
    have : (turn y x a i * turn y x a k * W (y i) (y x) (y k)) * (turn y x a j * turn y x a j) =
        (turn y x a i * turn y x a j * W (y i) (y x) (y j)) * (turn y x a k * turn y x a k) +
        (turn y x a j * turn y x a k * W (y j) (y x) (y k)) * (turn y x a i * W (y a) (y x) (y i)) := by
      linear_combination turn y x a i * turn y x a k * turn y x a j * P
    rw [this]
    exact add_pos_of_pos_of_nonneg (mul_pos h1 (mul_self_pos.2 tk)) (mul_nonneg h2.le ti)
  exact (pos_iff_pos_of_mul_pos pos).2 (mul_self_pos.2 tj)

variable (hy : UnitRays G y)
include hy

theorem turn_ne {x a i : V} (xa : G.Adj x a) (xi : G.Adj x i) : turn y x a i ≠ 0 := by
  by_cases c : i = a
  · subst c; rw [turn_self]; exact one_ne_zero
  · rw [turn_of_ne c]; exact hy.wedge_ne xa xi (Ne.symm c)

theorem before_total {x a i j : V} (xa : G.Adj x a) (xi : G.Adj x i) (xj : G.Adj x j) (ij : i ≠ j) :
    Before y x a i j ∨ Before y x a j i := by
  have n := mul_ne_zero (mul_ne_zero (turn_ne hy xa xi) (turn_ne hy xa xj)) (hy.wedge_ne xi xj ij)
  rcases lt_or_gt_of_ne n with h | h
  · right; unfold Before; rw [W_swap]; linarith
  · exact Or.inl h

variable [Finite V]

/-- If `x` and one neighbour `a` are fixed and not reversed, so are all neighbours of `x`. -/
theorem fix_neighbours {k : G ≃g G} {ε : V → ZMod 2} (h : ActsAs G y k ε) {x a : V} (xa : G.Adj x a) (kx : k x = x)
    (ka : k a = a) (ex : ε x = 0) (ea : ε a = 0) {b : V} (xb : G.Adj x b) : k b = b ∧ ε b = 0 := by
  have adj : ∀ {i}, G.Adj x i ↔ G.Adj x (k i) := fun {i} => by
    have := k.map_adj_iff (v := x) (w := i); rw [kx] at this; exact this.symm
  -- `turn` changes by the sign of `ε`
  have T : ∀ {i}, G.Adj x i → 0 < sgn (ε i) * (turn y x a i * turn y x a (k i)) := fun {i} xi => by
    by_cases c : i = a
    · subst c; rw [ka, turn_self, ea]; unfold sgn; simp
    · have c' : k i ≠ a := fun e => c (k.injective (e.trans ka.symm))
      have H := h x a i xa xi (Ne.symm c)
      rw [ka, kx, ex, ea, zero_add, zero_add] at H
      rw [turn_of_ne c, turn_of_ne c']
      exact sgn_bit (hy.wedge_ne xa xi (Ne.symm c)) (hy.wedge_ne xa (adj.1 xi) (Ne.symm c')) H
  have inv : ∀ {i j}, G.Adj x i → G.Adj x j → (Before y x a (k i) (k j) ↔ Before y x a i j) := fun {i j} xi xj => by
    by_cases c : i = j
    · subst c; exact ⟨fun q => absurd q (not_before_self _ _ _), fun q => absurd q (not_before_self _ _ _)⟩
    have H := h x i j xi xj c
    rw [kx, ex, add_zero] at H
    have w := sgn_bit (hy.wedge_ne xi xj c) (hy.wedge_ne (adj.1 xi) (adj.1 xj) fun e => c (k.injective e)) H
    rw [sgn_add] at w
    have p := mul_pos (mul_pos (T xi) (T xj)) w
    have e : sgn (ε i) * (turn y x a i * turn y x a (k i)) * (sgn (ε j) * (turn y x a j * turn y x a (k j))) *
        (sgn (ε i) * sgn (ε j) * (W (y i) (y x) (y j) * W (y (k i)) (y x) (y (k j)))) =
        (turn y x a (k i) * turn y x a (k j) * W (y (k i)) (y x) (y (k j))) * (turn y x a i * turn y x a j * W (y i) (y x) (y j)) := by
      linear_combination (turn y x a (k i) * turn y x a (k j) * W (y (k i)) (y x) (y (k j))) * (turn y x a i * turn y x a j * W (y i) (y x) (y j)) *
        (sgn (ε j) * sgn (ε j) * sgn_sq (ε i) + sgn_sq (ε j))
    rw [e] at p
    exact pos_iff_pos_of_mul_pos p
  -- an automorphism of a finite linear order is the identity
  let r : {i // G.Adj x i} → {i // G.Adj x i} → Prop := fun i j => Before y x a i j
  haveI : IsTrans _ r := ⟨fun _ _ _ => before_trans⟩
  haveI : Std.Irrefl r := ⟨fun i => not_before_self _ _ _⟩
  haveI : Std.Trichotomous r := ⟨fun i j h1 h2 => by
    by_contra c
    rcases before_total hy xa i.2 j.2 (fun e => c (Subtype.ext e)) with q | q
    · exact h1 q
    · exact h2 q⟩
  haveI : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  let K : r ≃r r := ⟨k.toEquiv.subtypeEquiv fun i => adj, fun {i j} => inv i.2 j.2⟩
  have fix : ∀ {i}, G.Adj x i → k i = i := fun {i} xi => by
    have := DFunLike.congr_fun (Subsingleton.elim K.toInitialSeg (RelIso.refl r).toInitialSeg) (⟨i, xi⟩ : {i // G.Adj x i})
    exact congrArg Subtype.val this
  refine ⟨fix xb, ?_⟩
  have t := T xb
  rw [fix xb] at t
  by_contra c
  unfold sgn at t; rw [ite_eq_right c] at t
  nlinarith [mul_self_nonneg (turn y x a b)]

/-- **The injectivity in section 5.** -/
theorem rigid (con : G.Connected) {k : G ≃g G} {ε : V → ZMod 2} (h : ActsAs G y k ε) {x a : V} (xa : G.Adj x a) (kx : k x = x)
    (ka : k a = a) (ex : ε x = 0) (ea : ε a = 0) : ∀ v, k v = v := by
  -- every vertex is fixed and not reversed, and so are its neighbours
  have key : ∀ {u v : V} (p : G.Walk u v), (∃ b, G.Adj u b ∧ k b = b ∧ ε b = 0) → k u = u → ε u = 0 → k v = v := by
    intro u v p
    induction p with
    | nil => exact fun _ h _ => h
    | cons e p ih =>
      rintro ⟨b, ub, kb, eb⟩ ku eu
      have := fix_neighbours hy h ub ku kb eu eb e
      exact ih ⟨_, e.symm, ku, eu⟩ this.1 this.2
  intro v
  obtain ⟨p⟩ := con.preconnected x v
  exact key p ⟨a, xa, ka, ea⟩ kx ex

/-! ### Counting -/

variable {i j k : V → V}

/-- The signs after an automorphism. -/
noncomputable def moved (y : V → E) (g : G ≃g G) (x a b : V) : ZMod 2 := bit (W (y (g a)) (y (g x)) (y (g b)))

theorem moved_system (g : G ≃g G) : SignSystem G (fun p q => bit (inner ℝ (y (g p)) (y (g q)))) (moved y g) := by
  have S := hy.signSystem
  have A : ∀ {u v}, G.Adj u v → G.Adj (g u) (g v) := fun e => g.map_adj_iff.2 e
  exact ⟨fun x a b xa xb ab => S.reverse _ _ _ (A xa) (A xb) fun e => ab (g.injective e), fun _ _ => S.symm _ _, fun _ => S.closed _,
    fun p a b q w => S.path _ _ _ _ ⟨A w.pa, A w.ab, A w.bq, fun e => w.pb (g.injective e), fun e => w.aq (g.injective e)⟩⟩

/-- The normalised solutions of section 2. -/
abbrev Normal (G : SimpleGraph V) (i j k : V → V) := {w // w ∈ Solutions G ∧ ∀ x, prod3 i j k w x = 0}

theorem same_automorphism (con : G.Connected) {x a : V} (xa : G.Adj x a) {g g' : G ≃g G} (gx : g x = x) (ga : g a = a)
    (gx' : g' x = x) (ga' : g' a = a) {ε ε' : V → ZMod 2} (ex : ε x = ε' x) (ea : ε a = ε' a)
    (h : reO G ε (moved y g) = reO G ε' (moved y g')) : g = g' := by
  have K := rigid hy con (k := g.symm.trans g') (ε := fun v => ε (g.symm v) + ε' (g.symm v)) (x := x) (a := a) (by
      intro z b c zb zc bc
      have S : ∀ {u v}, G.Adj u v → G.Adj (g.symm u) (g.symm v) := fun e => g.symm.map_adj_iff.2 e
      have w : G.Adj (g.symm z) (g.symm b) ∧ G.Adj (g.symm z) (g.symm c) ∧ g.symm b ≠ g.symm c :=
        ⟨S zb, S zc, fun e => bc (g.symm.injective e)⟩
      have q := congrFun (congrFun (congrFun h (g.symm z)) (g.symm b)) (g.symm c)
      rw [reO_on _ _ w, reO_on _ _ w] at q
      unfold reW moved at q
      simp only [RelIso.apply_symm_apply] at q
      change bit (W (y (g' (g.symm b))) (y (g' (g.symm z))) (y (g' (g.symm c)))) = _
      generalize bit _ = r at q ⊢; generalize bit _ = s at q ⊢
      beta_reduce
      revert q
      generalize ε _ = e1; generalize ε _ = e2; generalize ε _ = e3
      generalize ε' _ = f1; generalize ε' _ = f2; generalize ε' _ = f3
      revert r s e1 e2 e3 f1 f2 f3; decide) xa
    (by change g' (g.symm x) = x; rw [show g.symm x = x from g.symm_apply_eq.2 gx.symm, gx'])
    (by change g' (g.symm a) = a; rw [show g.symm a = a from g.symm_apply_eq.2 ga.symm, ga'])
    (by beta_reduce; rw [show g.symm x = x from g.symm_apply_eq.2 gx.symm, ex, two])
    (by beta_reduce; rw [show g.symm a = a from g.symm_apply_eq.2 ga.symm, ea, two])
  refine RelIso.ext fun v => ?_
  have := K (g v)
  change g' (g.symm (g v)) = g v at this
  rw [RelIso.symm_apply_apply] at this; exact this.symm

/-- **At most `4 N` automorphisms fix an ordered edge.** -/
theorem card_edge_stabiliser (con : G.Connected) (T : Three G i j k) {x a : V} (xa : G.Adj x a) :
    Nat.card {g : G ≃g G // g x = x ∧ g a = a} ≤ 4 * Nat.card (Normal G i j k) := by
  classical
  haveI := Fintype.ofFinite V
  let F : {g : G ≃g G // g x = x ∧ g a = a} → (ZMod 2 × ZMod 2) × Normal G i j k := fun g =>
    ((prod3 i j k (moved y g.1) x, prod3 i j k (moved y g.1) a),
      ⟨reO G (prod3 i j k (moved y g.1)) (moved y g.1), by
        have S := moved_system hy g.1
        have S' := reorient_system S (prod3 i j k (moved y g.1))
        refine ⟨⟨⟨_, fun z b c zb zc bc => ?_, S'.symm, S'.closed, fun p b c q W => ?_⟩, fun z b c n => ite_eq_right n⟩, fun z => by rw [prod3_reO T, two]⟩
        · rw [reO_on _ _ ⟨zc, zb, bc.symm⟩, reO_on _ _ ⟨zb, zc, bc⟩, S'.reverse _ _ _ zb zc bc]
        · rw [S'.path _ _ _ _ W, reO_on _ _ ⟨W.pa.symm, W.ab, W.pb⟩, reO_on _ _ ⟨W.ab.symm, W.bq, W.aq⟩]⟩)
  have inj : Function.Injective F := fun g g' e => by
    have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
    exact Subtype.ext (same_automorphism hy con xa g.2.1 g.2.2 g'.2.1 g'.2.2 (congrArg Prod.fst e1) (congrArg Prod.snd e1) (congrArg Subtype.val e2))
  have := Nat.card_le_card_of_injective F inj
  rwa [Nat.card_prod, Nat.card_prod, Nat.card_zmod] at this

/-- **At most `8 |E| N` automorphisms.** -/
theorem card_automorphisms (con : G.Connected) (T : Three G i j k) :
    Nat.card (G ≃g G) ≤ 8 * Nat.card G.edgeSet * Nat.card (Normal G i j k) := by
  classical
  haveI := Fintype.ofFinite V
  obtain ⟨x⟩ := con.nonempty
  have xa := T.adj_i x
  let f : (G ≃g G) → G.Dart := fun g => ⟨(g x, g (i x)), g.map_adj_iff.2 xa⟩
  haveI : Finite (G ≃g G) := Finite.of_injective (fun g : G ≃g G => (g : V → V)) DFunLike.coe_injective
  haveI := Fintype.ofFinite (G ≃g G)
  have fib : ∀ d ∈ Finset.univ.image f, (Finset.univ.filter fun g => f g = d).card ≤ 4 * Nat.card (Normal G i j k) := by
    intro d hd
    obtain ⟨g₀, -, rfl⟩ := Finset.mem_image.1 hd
    refine le_trans ?_ (card_edge_stabiliser hy con T xa)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_le_card_of_injOn (fun g => g.trans g₀.symm) (fun g hg => ?_) (fun g _ g' _ e => ?_)
    · have h := (Finset.mem_filter.1 hg).2
      have h1 : g x = g₀ x := congrArg (fun d : G.Dart => d.fst) h
      have h2 : g (i x) = g₀ (i x) := congrArg (fun d : G.Dart => d.snd) h
      simp [h1, h2]
    · refine RelIso.ext fun v => g₀.symm.injective ?_
      exact DFunLike.congr_fun e v
  have := Finset.card_le_mul_card_image Finset.univ _ fib
  rw [Finset.card_univ] at this
  rw [Nat.card_eq_fintype_card]
  have D : (Finset.univ.image f).card ≤ 2 * Nat.card G.edgeSet := by
    refine (Finset.card_le_univ _).trans ?_
    rw [G.dart_card_eq_twice_card_edges, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  calc _ ≤ _ := this
    _ ≤ 4 * Nat.card (Normal G i j k) * (2 * Nat.card G.edgeSet) := Nat.mul_le_mul_left _ D
    _ = _ := by ring

end PathSigns
