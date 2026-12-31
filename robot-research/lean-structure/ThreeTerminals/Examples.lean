import ThreeTerminals.Main

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules Cutting

namespace ThreeTerminals

/-! ### Full pair projections are needed -/

def c3 : Fin 3 → Fin 3 → ℤ := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]

/-- **Without full pair projections 000 costs three rays and one base**: the three rays of a base. -/
theorem pairs_needed : IsRays (fun i => ofInt (c3 i)) ∧ s000 ∉ typ (fun i => ofInt (c3 i)) id ∧ s111 ∉ typ (fun i => ofInt (c3 i)) id ∧
    (bases fun i => ofInt (c3 i)).card = 1 := by
  have t : IsTable [6, 5, 3] fun i => ofInt (c3 i) := isTable_int c3 (by decide +kernel)
  have hr := t.rays (by decide +kernel)
  have p := hasPicture_of t (B := [(0, 1, 2)]) (P := []) (by decide +kernel)
  have e := typ_of t hr id [1, 2, 4] (by decide +kernel) (enum [6, 5, 3] 3) (by decide +kernel)
  exact ⟨hr, by rw [e]; decide, by rw [e]; decide, p.2.2.1⟩

/-- **Four required bases cannot be replaced by five**: the five bases of the fourteen rays. -/
theorem four_sharp : (∀ i j, i ≠ j → ⟪x000 (![0, 10, 13] i), x000 (![0, 10, 13] j)⟫_ℝ ≠ 0) ∧
    ∃ F : Finset (Finset (Fin 14)), (∀ t ∈ F, Exchange.IsBase x000 t) ∧ F.card = 5 ∧
      ¬∃ c : Set (Fin 14), NoRightAngle x000 c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ ∀ i, ![0, 10, 13] i ∉ c := by
  have hf : FullPairs x000 ![0, 10, 13] := fullPairs_iff.2 (by rw [ex000.2.1]; unfold PairFull; decide +kernel)
  have h0 : s000 ∉ typ x000 ![0, 10, 13] := by rw [ex000.2.1]; simp
  refine ⟨fun i j => hf.not_orth, bases x000, fun t => mem_bases.1, ex000.2.2.2.2.1, ?_⟩
  rintro ⟨c, c1, c2, c3⟩
  refine h0 ⟨c, isColouring_of (fun _ _ => trivial) c1 fun t ht _ => c2 t (mem_bases.2 ht), fun i => ?_⟩
  have z : ∀ i, s000 i = false := by decide
  rw [z]; exact ⟨fun h => absurd h (by decide), fun h => absurd h (c3 i)⟩

/-! ### Graphs: geometry is needed -/

/-- The labels below `n` with a table: colourings of the graph and of the table. -/
theorem graph_good {n : ℕ} {rows : List ℕ} {G : SimpleGraph (Fin n)} (h : ∀ i j, G.Adj i j ↔ bit rows i j = true) (c : Set ℕ) :
    ((∀ a ∈ {i : Fin n | (i : ℕ) ∈ c}, ∀ b ∈ {i : Fin n | (i : ℕ) ∈ c}, ¬G.Adj a b) ∧
      ∀ t, G.IsNClique 3 t → ∃ a ∈ t, a ∈ {i : Fin n | (i : ℕ) ∈ c}) ↔ Good rows n c := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · intro i hi j hj hic hjc
      rw [Bool.eq_false_iff]; exact fun e => h1 ⟨i, hi⟩ hic ⟨j, hj⟩ hjc ((h _ _).2 e)
    · intro i hi j hj k hk e1 e2 e3
      obtain ⟨z, hz, hzc⟩ := h2 {⟨i, hi⟩, ⟨j, by omega⟩, ⟨k, by omega⟩} (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, (h _ _).2 e1, (h _ _).2 e2,
        (h _ _).2 e3, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [Or.inl hzc, Or.inr (Or.inl hzc), Or.inr (Or.inr hzc)]
  · intro g
    refine ⟨fun a ha b hb e => ?_, fun t ht => ?_⟩
    · have := g.apart a a.2 b b.2 ha hb; rw [(h a b).1 e] at this; exact absurd this (by decide)
    · obtain ⟨p, q, r, pq, pr, qr, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
      have key : ∀ a b d : Fin n, G.Adj a b → G.Adj a d → G.Adj b d → b < a → d < b → (a : ℕ) ∈ c ∨ (b : ℕ) ∈ c ∨ (d : ℕ) ∈ c :=
        fun a b d e1 e2 e3 h1 h2 => g.hits a a.2 b h1 d h2 ((h _ _).1 e1) ((h _ _).1 e2) ((h _ _).1 e3)
      have fin : (p : ℕ) ∈ c ∨ (q : ℕ) ∈ c ∨ (r : ℕ) ∈ c := by
        rcases lt_or_gt_of_ne pq.ne with a | a <;> rcases lt_or_gt_of_ne pr.ne with b | b <;> rcases lt_or_gt_of_ne qr.ne with d | d
        · have := key r q p qr.symm pr.symm pq.symm d a; tauto
        · have := key q r p qr pq.symm pr.symm d b; tauto
        · exact absurd (a.trans d) (not_lt.2 b.le)
        · have := key q p r pq.symm qr pr a b; tauto
        · have := key r p q pr.symm qr.symm pq b a; tauto
        · exact absurd (b.trans d) (not_lt.2 a.le)
        · have := key p r q pr pq qr.symm b d; tauto
        · have := key p q r pq pr qr a d; tauto
      rcases fin with e | e | e
      exacts [⟨p, by simp, e⟩, ⟨q, by simp, e⟩, ⟨r, by simp, e⟩]

theorem graphTyp_of {n : ℕ} {rows : List ℕ} {G : SimpleGraph (Fin n)} (h : ∀ i j, G.Adj i j ↔ bit rows i j = true) (m : Fin 3 → Fin n)
    (T : List ℕ) (h1 : ((enum rows n).all fun O => T.contains (code (m 0) (m 1) (m 2) O)) = true)
    (ws : List ℕ) (h2 : (T.all fun p => ws.any fun O => okMask rows n O && Nat.beq (code (m 0) (m 1) (m 2) O) p) = true) :
    graphTyp G m = {s | num s ∈ T} := by
  have cod : ∀ (O : ℕ) (s : Fin 3 → Bool), (∀ i, s i = true ↔ O.testBit (m i) = true) → code (m 0) (m 1) (m 2) O = num s := by
    intro O s hs
    have e : ∀ i, O.testBit (m i) = s i := fun i => (Bool.eq_iff_iff.2 (hs i)).symm
    rw [code, num, e, e, e]
  have inj : ∀ s s' : Fin 3 → Bool, num s = num s' → s = s' := by decide
  ext s
  constructor
  · rintro ⟨c, c1, c2, hs⟩
    have ec : {i : Fin n | (i : ℕ) ∈ {i | ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ c}} = c := by
      ext i; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩
    have g := (graph_good h {i | ∃ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ c}).1 (by rw [ec]; exact ⟨c1, c2⟩)
    obtain ⟨O, hO, -, hb⟩ := enum_complete n g
    rw [List.all_eq_true] at h1
    have := h1 O hO
    rw [cod O s fun i => by rw [hs, hb _ (m i).2]; exact ⟨fun h => ⟨(m i).2, h⟩, fun ⟨_, h⟩ => h⟩] at this
    simpa using this
  · intro hs
    rw [List.all_eq_true] at h2
    obtain ⟨O, -, hO⟩ := List.any_eq_true.1 (h2 _ hs)
    rw [Bool.and_eq_true] at hO
    have g := (graph_good h {i | O.testBit i = true}).2 (good_of_ok hO.1)
    refine ⟨_, g.1, g.2, fun i => ?_⟩
    have e := inj (fun i => O.testBit (m i)) s ((cod O _ fun _ => Iff.rfl).symm.trans (Nat.eq_of_beq_eq_true hO.2))
    rw [← e]; exact Iff.rfl

/-- The graph of a symmetric table. -/
def tableGraph (rows : List ℕ) (n : ℕ) (h : ∀ i j : Fin n, bit rows i j = true → bit rows j i = true) (h0 : ∀ i : Fin n, bit rows i i = false) :
    SimpleGraph (Fin n) where
  Adj i j := bit rows i j = true
  symm := ⟨fun i j => h i j⟩
  loopless := ⟨fun i e => by rw [h0 i] at e; exact absurd e (by decide)⟩

/-- **For graphs alone thirteen vertices are enough, even for not-all-equal**: the graph `g13a` has no 4-cycle, every vertex is in a
triangle, and on the marks 3, 5, 8 exactly 000 and 111 are missing.  So the numbers 14 and 15 need the geometry, and the first
case in `Search14` cannot be left out. -/
theorem graph_thirteen : ∃ (G : SimpleGraph (Fin 13)) (m : Fin 3 → Fin 13), SevenApart.NoSquare G ∧ Covered G ∧
    graphTyp G m = {s | s ≠ s000 ∧ s ≠ s111} := by
  let G := tableGraph g13a 13 (by decide +kernel) (by decide +kernel)
  have h : ∀ i j, G.Adj i j ↔ bit g13a i j = true := fun _ _ => Iff.rfl
  refine ⟨G, ![3, 5, 8], ?_, ?_, ?_⟩
  · have k : ∀ a b c : Fin 13, bit g13a a b = true → bit g13a b c = true → a ≠ c → ∀ d : Fin 13, b ≠ d → bit g13a c d = true →
        bit g13a d a = false := by decide +kernel
    intro a b c d ac bd h1 h2 h3 h4
    have := k a b c h1 h2 ac d bd h3
    rw [(h _ _).1 h4] at this; exact absurd this (by decide)
  · have k : ∀ v : Fin 13, ∃ a b : Fin 13, bit g13a v a = true ∧ bit g13a v b = true ∧ bit g13a a b = true := by decide +kernel
    intro v
    obtain ⟨a, b, h1, h2, h3⟩ := k v
    exact ⟨{v, a, b}, SimpleGraph.is3Clique_iff.2 ⟨v, a, b, h1, h2, h3, rfl⟩, by simp⟩
  · rw [graphTyp_of h _ [1, 2, 3, 4, 5, 6] (by decide +kernel) (enum g13a 13) (by decide +kernel)]
    ext s; revert s; decide

/-- **The premises of `Search16` can be met**: by the graph of the fifteen rays. -/
theorem search16_premises : ∃ (G : SimpleGraph (Fin 15)) (m : Fin 3 → Fin 15), SevenApart.NoSquare G ∧ Covered G ∧
    graphTyp G m = {s | s ≠ s000 ∧ s ≠ s111} ∧ SignsPossible G := by
  obtain ⟨r, hr, -⟩ := root_unique
  have h := (ex15 hr).1
  refine ⟨orthGraph (x15 r), ![3, 5, 7], SevenApart.noSquare h, ?_, by rw [← typ_eq]; exact (ex15 hr).2.1, signsPossible h⟩
  have k : ∀ v : Fin 15, ∃ a b : Fin 15, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ bit r15 v a = true ∧ bit r15 v b = true ∧ bit r15 a b = true := by decide +kernel
  intro v
  obtain ⟨a, b, va, vb, ab, h1, h2, h3⟩ := k v
  exact ⟨{v, a, b}, SimpleGraph.is3Clique_iff.2 ⟨v, a, b, ⟨va, (table15 hr _ _).2 h1⟩, ⟨vb, (table15 hr _ _).2 h2⟩, ⟨ab, (table15 hr _ _).2 h3⟩, rfl⟩,
    by simp⟩

end ThreeTerminals
