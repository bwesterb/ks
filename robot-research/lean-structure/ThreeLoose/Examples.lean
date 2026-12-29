import ThreeLoose.General
import BowTies.System36

/-!
# Controls

The hypotheses can be met, the score lemma is sharp, and the statements are false without the key
hypotheses.
-/

open scoped InnerProductSpace
open TriangleRules BowTies BowTies.Examples

namespace ThreeLoose.Examples

open ThreeLoose

/-! ### 1. The score lemma -/

/-- Right angles between three loose bases, from a list of `(j, a, k, b)`. -/
def rel (l : List (Fin 3 × Fin 3 × Fin 3 × Fin 3)) (j a k b : Fin 3) : Prop :=
  (j, a, k, b) ∈ l ∨ (k, b, j, a) ∈ l

instance (l j a k b) : Decidable (rel l j a k b) := by unfold rel; infer_instance

/-- **Sharp**: the three ways to stop a colouring with total score exactly 1.  One base with all rays
blocked; two bases with one ray left each, at a right angle; one ray left, two left, two left, and
all three right angles between the bases. -/
theorem score_sharp :
    (Stopped ![Finset.univ, ∅, ∅] (rel []) ∧
      ∑ j, score ((![Finset.univ, ∅, ∅] : Fin 3 → Finset (Fin 3)) j) 0 = 1) ∧
    (OnePair (rel [(0,0,1,0)]) ∧ Stopped ![{1,2}, {1,2}, ∅] (rel [(0,0,1,0)]) ∧
      ∑ j, score ((![{1,2}, {1,2}, ∅] : Fin 3 → Finset (Fin 3)) j) 2 = 1) ∧
    (OnePair (rel [(0,0,1,0), (0,0,2,0), (1,1,2,1)]) ∧
      Stopped ![{1,2}, {2}, {2}] (rel [(0,0,1,0), (0,0,2,0), (1,1,2,1)]) ∧
      ∑ j, score ((![{1,2}, {2}, {2}] : Fin 3 → Finset (Fin 3)) j) 2 = 1) := by
  refine ⟨⟨?_, by decide +kernel⟩, ⟨⟨?_, ?_⟩, ?_, by decide +kernel⟩, ⟨?_, ?_⟩, ?_, by decide +kernel⟩ <;>
    first | (unfold Stopped; decide +kernel) | decide +kernel

/-- **The special ray is needed**: a stopped colouring with score 0, if `g` may have a right angle to
another loose base. -/
theorem special_needed : OnePair (rel [(0,0,1,0)]) ∧ Stopped ![{1,2}, {1,2}, ∅] (rel [(0,0,1,0)]) ∧
    ∑ j, score ((![{1,2}, {1,2}, ∅] : Fin 3 → Finset (Fin 3)) j) 0 = 0 := by
  refine ⟨score_sharp.2.1.1, score_sharp.2.1.2.1, by decide +kernel⟩

/-- **"At most one right angle between two bases" is needed**: with two between any two, three bases
with two rays left each are stopped, and the score is 3/4. -/
theorem one_pair_needed : ∃ l, (∀ j a k b, rel l j a k b → rel l k b j a) ∧
    (∀ j k b, j ≠ k → ¬rel l j 2 k b) ∧ Stopped (fun _ => {2}) (rel l) ∧
    ∑ _j : Fin 3, score {2} 2 = 3 / 4 := by
  refine ⟨[(0,0,1,0), (0,0,2,0), (1,0,2,0), (0,1,1,1), (0,1,2,1), (1,1,2,1)], by decide +kernel,
    by decide +kernel, by unfold Stopped; decide +kernel, by decide +kernel⟩

/-- Right angles between eight loose bases, one between every two (found by local search). -/
def l28 : List (Fin 8 × Fin 3 × Fin 8 × Fin 3) := [(0,2,1,2), (0,0,2,2), (0,0,3,2), (0,1,4,2),
  (0,2,5,2), (0,2,6,2), (0,1,7,1), (1,0,2,0), (1,2,3,1), (1,2,4,0), (1,1,5,1), (1,0,6,0),
  (1,1,7,2), (2,1,3,0), (2,0,4,2), (2,2,5,1), (2,1,6,1), (2,2,7,2), (3,0,4,1), (3,1,5,2),
  (3,1,6,2), (3,2,7,2), (4,0,5,2), (4,0,6,2), (4,1,7,0), (5,0,6,1), (5,0,7,0), (6,0,7,1)]

/-- **Many loose bases need the special rays**: eight loose bases, at most one right angle between
two of them, no ray blocked, and still every choice of 1s is stopped.  So there is no score lemma
for eight bases that gives a base without blocked rays the score 0.  (A statement about graphs; not placed in space.) -/
theorem eight_bases_stopped : OnePair (fun j a k b => (j, a, k, b) ∈ l28 ∨ (k, b, j, a) ∈ l28) ∧
    Stopped (fun _ : Fin 8 => (∅ : Finset (Fin 3)))
      (fun j a k b => (j, a, k, b) ∈ l28 ∨ (k, b, j, a) ∈ l28) := by
  refine ⟨⟨fun j a k b h => h.symm, ?_⟩, ?_⟩
  · have : ∀ p ∈ l28, p.1 < p.2.2.1 ∧ ∀ q ∈ l28, p.1 = q.1 → p.2.2.1 = q.2.2.1 → p = q := by
      decide +kernel
    rintro j k hjk a b a' b' (h | h) (h' | h')
    · simpa using (this _ h).2 _ h' rfl rfl
    · exact absurd (this _ h).1 (lt_asymm (this _ h').1)
    · exact absurd (this _ h).1 (lt_asymm (this _ h').1)
    · have e := (this _ h).2 _ h' rfl rfl
      simp only [Prod.mk.injEq, true_and] at e
      exact ⟨e.2, e.1⟩
  · intro s _
    have key : ∀ a b c d e f g h : Fin 3, l28.any (fun p => ![a, b, c, d, e, f, g, h] p.1 == p.2.1 &&
        ![a, b, c, d, e, f, g, h] p.2.2.1 == p.2.2.2) = true := by decide +kernel
    have h := key (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
    have e : ![s 0, s 1, s 2, s 3, s 4, s 5, s 6, s 7] = s := by ext i; fin_cases i <;> rfl
    rw [e, List.any_eq_true] at h
    obtain ⟨⟨j, a, k, b⟩, hp, hq⟩ := h
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    have lt : ∀ p ∈ l28, p.1 ≠ p.2.2.1 := by decide +kernel
    exact ⟨j, k, lt _ hp, Or.inl (by rw [hq.1, hq.2]; exact hp)⟩

/-- The score lemma on a real system: 36 rays, two loose bases, the colouring of the core. -/
theorem score36 : ∃ g : Fin 2 → Fin 3,
    1 ≤ ∑ j, score (blocked x36 {v | v ∈ ones36} (loose36 j)) (g j) := by
  have hA : ∀ j k, j ≠ k → Apart (loose36 j) (loose36 k) := by unfold Apart; decide +kernel
  obtain ⟨g, hg⟩ := special_ray (by simp)
    (between_onePair isRays36 (fun j => (isLoose36 j).base) hA)
  exact ⟨g, score_lemma_space isKS36 isLoose36 hA g (fun j k b hjk => hg j k b hjk) core_colouring36⟩

/-! ### 2. Rays with three right angles -/

open Classical in
/-- Critical, from finite checks. -/
theorem critical_of {U : Type} [Fintype U] (G : SimpleGraph U) (a : U → U → Bool)
    (ha : ∀ i j, G.Adj i j ↔ a i j = true) (m : U → U → Bool)
    (h1 : ∀ c : U → Bool, (∀ i j, c i = true → c j = true → a i j = false) →
      ∃ i j k, a i j = true ∧ a i k = true ∧ a j k = true ∧ c i = false ∧ c j = false ∧ c k = false)
    (h2 : ∀ q, m q q = false ∧ (∀ i j, m q i = true → m q j = true → a i j = false) ∧
      ∀ i j k, a i j = true → a i k = true → a j k = true → q ≠ i → q ≠ j → q ≠ k →
        m q i = true ∨ m q j = true ∨ m q k = true) : Critical G := by
  constructor
  · intro c hc
    obtain ⟨i, j, k, ij, ik, jk, ci, cj, ck⟩ := h1 (fun i => decide (i ∈ c)) (by
      intro i j hi hj
      have := hc i (by simpa using hi) j (by simpa using hj)
      rw [ha] at this
      simpa using this)
    refine ⟨{i, j, k}, tri_of_adj ((ha _ _).2 ij) ((ha _ _).2 ik) ((ha _ _).2 jk), ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [by simpa using ci, by simpa using cj, by simpa using ck]
  · intro q
    obtain ⟨q0, q1, q2⟩ := h2 q
    refine ⟨{i | m q i = true}, by simp [q0], ?_, ?_⟩
    · intro i hi j hj
      rw [ha, q1 i j hi hj]; simp
    · intro t ht hq
      obtain ⟨i, j, k, ij, ik, jk, e⟩ :=
        SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 ht)
      rw [e] at hq ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      rcases q2 i j k ((ha _ _).1 ij) ((ha _ _).1 ik) ((ha _ _).1 jk) hq.1 hq.2.1 hq.2.2 with h | h | h
      exacts [⟨i, by simp, h⟩, ⟨j, by simp, h⟩, ⟨k, by simp, h⟩]

open Classical in
/-- **"Degree 3" alone is not enough in a graph.**  Four vertices, all joined: critical, all degrees 3,
and a ring of four that is no base.  (Every vertex lies in three triangles.  In space this graph does
not occur: `low_of_degree`.) -/
theorem degree_three_needs_space : Critical (⊤ : SimpleGraph (Fin 4)) ∧
    (∀ v, (⊤ : SimpleGraph (Fin 4)).degree v = 3) ∧
    ∃ (u : Fin 4) (p : (⊤ : SimpleGraph (Fin 4)).Walk u u), p.IsCycle ∧ p.length = 4 := by
  refine ⟨critical_of _ (fun i j => !(i == j)) (by simp)
    (fun q i => i == if q = 0 then 1 else 0) (by decide +kernel) (by decide +kernel), ?_, 0, ?_⟩
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, show (⊤ : SimpleGraph (Fin 4)).neighborFinset v =
      Finset.univ.erase v by ext w; simp [eq_comm], Finset.card_erase_of_mem (Finset.mem_univ _)]
    rfl
  · refine ⟨.cons (v := 1) (by simp) (.cons (v := 2) (by simp) (.cons (v := 3) (by simp)
      (.cons (v := 0) (by simp) .nil))), ?_, rfl⟩
    simp [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]

/-- The graph with the given list of edges. -/
def adjL {n : ℕ} (l : List (Fin n × Fin n)) (i j : Fin n) : Bool := l.contains (i, j) || l.contains (j, i)

/-- The graph with the given list of edges. -/
def ofL {n : ℕ} (l : List (Fin n × Fin n)) (h : ∀ i, adjL l i i = false) : SimpleGraph (Fin n) where
  Adj i j := adjL l i j = true
  symm := ⟨fun i j a => by unfold adjL at *; rwa [Bool.or_comm]⟩
  loopless := ⟨fun i a => by rw [h i] at a; exact Bool.noConfusion a⟩

open Classical in
theorem low_of {U : Type} [Fintype U] {G : SimpleGraph U} {a : U → U → Bool}
    (ha : ∀ i j, G.Adj i j ↔ a i j = true) {v p q y : U}
    (h : a v p = true ∧ a v q = true ∧ a p q = true ∧ a v y = true ∧ y ≠ p ∧ y ≠ q ∧
      a y p = false ∧ a y q = false ∧ ∀ w, a v w = true → w = p ∨ w = q ∨ w = y) : Low G v := by
  obtain ⟨vp, vq, pq, vy, yp, yq, ap, aq, hw⟩ := h
  have hP := (ha _ _).2 vp
  have hQ := (ha _ _).2 vq
  have hPQ := (ha _ _).2 pq
  refine ⟨⟨{v, p, q}, ⟨tri_of_adj hP hQ hPQ, by simp⟩, ?_⟩, ?_⟩
  · rintro t ⟨ht, hvt⟩
    obtain ⟨b, c, vb, vc, bc, rfl⟩ := tri_mem (SimpleGraph.mem_cliqueFinset_iff.1 ht) hvt
    rcases hw b ((ha _ _).1 vb) with rfl | rfl | rfl <;>
      rcases hw c ((ha _ _).1 vc) with rfl | rfl | rfl
    · exact absurd rfl bc.ne
    · rfl
    · exact absurd ((ha _ _).1 bc.symm) (by simp [ap])
    · rw [Finset.pair_comm]
    · exact absurd rfl bc.ne
    · exact absurd ((ha _ _).1 bc.symm) (by simp [aq])
    · exact absurd ((ha _ _).1 bc) (by simp [ap])
    · exact absurd ((ha _ _).1 bc) (by simp [aq])
    · exact absurd rfl bc.ne
  · have : G.neighborFinset v = {p, q, y} := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => hw w ((ha _ _).1 h)
      · rintro (rfl | rfl | rfl)
        exacts [hP, hQ, (ha _ _).2 vy]
    rw [← SimpleGraph.card_neighborFinset_eq_degree, this]
    exact Finset.card_eq_three.2 ⟨p, q, y, hPQ.ne, yp.symm, yq.symm, rfl⟩

/-- A critical graph with low vertices: 8 vertices, 7 triangles; 0 and 3 are low, and joined. -/
def g8 : List (Fin 8 × Fin 8) := [(0,3), (0,6), (0,7), (1,2), (1,4), (1,5), (1,6), (1,7), (2,3), (2,4),
  (2,5), (3,4), (4,7), (5,6), (6,7)]

/-- The hypotheses of `no_low_ring` and of the count can be met, with low vertices. -/
theorem critical8 : Critical (ofL g8 (by decide)) ∧ Low (ofL g8 (by decide)) 0 ∧
    Low (ofL g8 (by decide)) 3 ∧ Partner (ofL g8 (by decide)) 0 3 := by
  refine ⟨critical_of _ (adjL g8) (fun _ _ => Iff.rfl) (fun q i => (![[1,3], [0,2], [0,1], [0,1],
    [0,1], [2,7], [1,3], [1,3]] q : List (Fin 8)).contains i) (by decide +kernel) (by decide +kernel),
    low_of (a := adjL g8) (fun _ _ => Iff.rfl) (p := 6) (q := 7) (y := 3) (by decide +kernel),
    low_of (a := adjL g8) (fun _ _ => Iff.rfl) (p := 2) (q := 4) (y := 0) (by decide +kernel), ?_, ?_⟩
  · show adjL g8 0 3 = true
    decide
  · rintro ⟨z, h1, h2⟩
    have : ∀ z, adjL g8 0 z = true → adjL g8 3 z = true → False := by decide +kernel
    exact this z h1 h2

/-- Two triangles, joined twice. -/
def g6 : List (Fin 6 × Fin 6) := [(0,1), (0,2), (1,2), (3,4), (3,5), (4,5), (0,3), (1,4)]

/-- **"Critical" is needed**: here `0, 1, 4, 3` is a ring of four low vertices. -/
theorem critical_needed : (∀ v ∈ ([0, 1, 4, 3] : List (Fin 6)), Low (ofL g6 (by decide)) v) ∧
    ∃ p : (ofL g6 (by decide)).Walk 0 0, p.IsCycle ∧ p.support = [0, 1, 4, 3, 0] := by
  constructor
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact low_of (a := adjL g6) (fun _ _ => Iff.rfl) (p := 1) (q := 2) (y := 3) (by decide +kernel)
    · exact low_of (a := adjL g6) (fun _ _ => Iff.rfl) (p := 0) (q := 2) (y := 4) (by decide +kernel)
    · exact low_of (a := adjL g6) (fun _ _ => Iff.rfl) (p := 3) (q := 5) (y := 1) (by decide +kernel)
    · exact low_of (a := adjL g6) (fun _ _ => Iff.rfl) (p := 4) (q := 5) (y := 0) (by decide +kernel)
  · refine ⟨.cons (v := 1) (by decide : adjL g6 0 1 = true) (.cons (v := 4)
      (by decide : adjL g6 1 4 = true) (.cons (v := 3) (by decide : adjL g6 4 3 = true)
      (.cons (v := 0) (by decide : adjL g6 3 0 = true) .nil))), ?_, rfl⟩
    rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]
    refine ⟨?_, nofun, ?_⟩
    · show ([s(0,1), s(1,4), s(4,3), s(3,0)] : List (Sym2 (Fin 6))).Nodup
      decide
    · show ([1, 4, 3, 0] : List (Fin 6)).Nodup
      decide

/-! ### 3. Loose bases and bow-ties -/

/-- One bow-tie and one base, with the right angle `(1,1,0) ⟂ (2,-2,1)`. -/
def l8 : Fin 8 → Z3 := ![(0,0,1), (1,0,0), (0,1,0), (1,1,0), (1,-1,0), (1,2,2), (2,1,-2), (2,-2,1)]

/-- **`Pieces` can be met, and "no colouring" is needed for the upper bound**: one loose base and one
bow-tie with a right angle between them, where the bound for systems would be 0. -/
theorem uncolourable_needed : ∃ (x : Fin 8 → E) (L : Fin 1 → Fin 3 → Fin 8)
    (W : Fin 1 → Fin 5 → Fin 8), IsRays x ∧ Pieces x L W ∧
    ¬numBetween x L W + 2 ≤ 3 * Nat.choose 1 2 + 2 * (1 * 1) + Nat.choose 1 2 := by
  refine ⟨fun i => vec (l8 i), ![![5, 6, 7]], ![![0, 1, 2, 3, 4]],
    isRays _ (by decide) (by decide), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    exact isBase (by revert j; decide +kernel)
  · intro i
    refine ⟨by revert i; decide +kernel, ?_, ?_⟩ <;> exact isBase (by revert i; decide +kernel)
  · intro j k h; exact absurd (Subsingleton.elim j k) h
  · unfold Apart; decide +kernel
  · intro j k h; exact absurd (Subsingleton.elim j k) h
  · decide +kernel
  · intro T hT
    have o : ∀ i j, i ≠ j → idot (l8 (T i)) (l8 (T j)) = 0 := fun i j h => orth_iff.1 (hT i j h)
    have key : ∀ a b c : Fin 8, idot (l8 a) (l8 b) = 0 → idot (l8 a) (l8 c) = 0 →
        idot (l8 b) (l8 c) = 0 → (∀ v ∈ [a, b, c], v ∈ [5, 6, 7]) ∨
        (∀ v ∈ [a, b, c], v ∈ [0, 1, 2]) ∨ ∀ v ∈ [a, b, c], v ∈ [0, 3, 4] := by decide +kernel
    have mem : ∀ a, T a ∈ [T 0, T 1, T 2] := by intro a; fin_cases a <;> simp
    rcases key _ _ _ (o 0 1 (by decide)) (o 0 2 (by decide)) (o 1 2 (by decide)) with h | h | h
    · refine Or.inl ⟨0, fun a => ?_⟩
      have : ∀ v ∈ ([5, 6, 7] : List (Fin 8)), ∃ a' : Fin 3, v = ![5, 6, 7] a' := by decide +kernel
      exact this _ (h _ (mem a))
    · refine Or.inr ⟨0, 0, fun a => ?_⟩
      have : ∀ v ∈ ([0, 1, 2] : List (Fin 8)), ∃ a' : Fin 5, InHalf 0 a' ∧ v = ![0, 1, 2, 3, 4] a' := by
        decide +kernel
      exact this _ (h _ (mem a))
    · refine Or.inr ⟨0, 1, fun a => ?_⟩
      have : ∀ v ∈ ([0, 3, 4] : List (Fin 8)), ∃ a' : Fin 5, InHalf 1 a' ∧ v = ![0, 1, 2, 3, 4] a' := by
        decide +kernel
      exact this _ (h _ (mem a))
  · have h1 : 1 ≤ numBetween (fun i => vec (l8 i)) (![![5, 6, 7]] : Fin 1 → Fin 3 → Fin 8)
        (![![0, 1, 2, 3, 4]] : Fin 1 → Fin 5 → Fin 8) := by
      unfold numBetween
      simp only [pairs_eq, Finset.univ_unique, Finset.sum_singleton]
      have : 1 ≤ (Finset.univ.filter fun ij : Fin 3 × Fin 5 =>
        idot (l8 (![5, 6, 7] ij.1)) (l8 (![0, 1, 2, 3, 4] ij.2)) = 0).card := by decide +kernel
      refine le_trans this ?_
      refine le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    intro h
    have : Nat.choose 1 2 = 0 := rfl
    omega

/-! ### 4. Prices -/

open Classical in
/-- **A forced 0 exists**: the 30 rays of the core of the 36 rays have a colouring, and ray 16 is 0 in
all of them.  So the price is at most 30, and `ZeroNeeds 31` is false. -/
theorem price_at_most_30 : ¬ZeroNeeds 31 := by
  intro hN
  have m16 : (16 : Fin 36) ∈ core loose36 := by
    have : ∀ j i, (16 : Fin 36) ≠ loose36 j i := by decide +kernel
    exact this
  have h := hN {a // a ∈ core loose36} (fun a => x36 a.1) ⟨16, m16⟩
    ⟨fun a => isRays36.ne_zero _, fun a b hab r => isRays36.not_parallel _ _
      (fun e => hab (Subtype.ext e)) r⟩ ?_
  · have hc : Fintype.card {a // a ∈ core loose36} ≤ 30 := by
      rw [Fintype.card_subtype]
      have h30 : (Finset.univ.filter fun v : Fin 36 => ∀ j i, v ≠ loose36 j i).card = 30 := by
        decide +kernel
      refine le_trans (le_of_eq ?_) h30.le
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact mem_core36 v
    omega
  · intro c hc h16
    refine always_zero36 (Subtype.val '' c) ⟨?_, ?_, ?_⟩ ⟨_, h16, rfl⟩
    · rintro _ ⟨a, -, rfl⟩; exact Or.inl a.2
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact hc.not_orth a ha b hb (fun e => hab (by rw [e]))
    · intro T hT hS
      have hS' : ∀ i, T i ∈ core loose36 := fun i => (hS i).elim id fun e => by
        rw [show T i = 16 from e]; exact m16
      obtain ⟨i, hi⟩ := hc.meets (fun i => ⟨T i, hS' i⟩) hT (fun _ => trivial)
      exact ⟨i, _, hi, rfl⟩

end ThreeLoose.Examples
