import ThreeTerminals.Sound

/-! # Fifteen vertices with five disjoint triangles

The same check for the graphs on 15 vertices that consist of five disjoint triangles and further edges, without a 4-cycle and
without another triangle (2,093 graphs).  In all of them a type with full pair projections that lacks 000 contains 111, so
not-all-equal needs six bases. -/

namespace ThreeTerminals

/-! ### The checker -/

/-- Every three labels `k < j < i`, no two joined, are avoided by a mask, or listed with a colouring that contains them. -/
def leafOK5 (K x n : ℕ) (T W : List ℕ) (E : List (ℕ × ℕ)) : Bool :=
  triOK K x n T && W.all (colOK K n T) && allB (fun i => allB (fun j => aj K i j ||
    (Nat.beq (Nat.land (Nat.land (meetW i j W) (Nat.sub (Nat.shiftLeft 1 j) 1)) (Nat.xor 65535 (Nat.lor (nb K i) (nb K j)))) 0 ||
    allB (fun k => !tb (meetW i j W) k || aj K i k || aj K j k ||
    E.any fun e => Nat.beq e.1 (Nat.add (Nat.mul 256 i) (Nat.add (Nat.mul 16 j) k)) && colOK K n T e.2 && tb e.2 i && tb e.2 j && tb e.2 k) j)) i) n

/-- The labels that have a neighbour. -/
def used (K n : ℕ) : ℕ := orB (fun a => bif Nat.beq (nb K a) 0 then 0 else Nat.shiftLeft 1 a) n

/-- The check of a representative; now an added triangle avoids the used labels and an added edge does not make a triangle. -/
def repOK5 (t : Tree) (d N n q x : ℕ) (D : List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) : Bool :=
  force (fun K => force (fun v => bif Nat.blt v n then
      Nat.beq (nb K v) 0 && edges (fun e => Nat.blt (Nat.div e 16) n && Nat.blt (Nat.mod e 16) n &&
        !Nat.beq (Nat.land (nb K (Nat.div e 16)) (nb K (Nat.mod e 16))) 0) 64 x &&
      force (fun U => goI (fun i j w => chk t d N n q (Nat.lor K (Nat.lor (ed i j) (Nat.lor (ed i v) (ed j v)))) w)
        (fun i => bif tb U i then 65535 else U) n D.1) (Nat.lor (used K n) (Nat.shiftLeft 1 v))
    else goI (fun i j w => chk t d N n q (Nat.lor K (ed i j)) w)
        (fun i => force (fun N => Nat.lor N (stp K n N)) (stp K n (nb K i))) n D.1 &&
      allB (fun i => !Nat.beq (Nat.land (stp K n (nb K i)) (nb K i)) 0) n &&
      leafOK5 K x n D.2.1 D.2.2.1 D.2.2.2) (firstFree K n n)) (graphOf 64 x)

def listOK5 (t : Tree) (d N n : ℕ) : ℕ → List (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | q, D :: L => force (fun x => repOK5 t d N n q x D) (t.get d q) && listOK5 t d N n (q + 1) L

/-! ### It is sound -/

variable {W : Type} {G : SimpleGraph W} {n : ℕ}

/-- No vertex lies in two triangles. -/
def Disj (G : SimpleGraph W) : Prop := ∀ s t, G.IsNClique 3 s → G.IsNClique 3 t → ∀ v, v ∈ s → v ∈ t → s = t

/-- The conclusion: a type with full pair projections that lacks 000 contains 111. -/
def Goal5 (G : SimpleGraph W) : Prop := ∀ m : Fin 3 → W, PairFull (graphTyp G m) → s000 ∉ graphTyp G m → s111 ∈ graphTyp G m

theorem leaf_triple5 {x : ℕ} {T Ws : List ℕ} {E : List (ℕ × ℕ)} (hn : n ≤ 16) (h : leafOK5 (graphOf 64 x) x n T Ws E = true) {i j k : ℕ}
    (hi : i < n) (hj : j < i) (hk : k < j) (h1 : aj (graphOf 64 x) i j = false) (h2 : aj (graphOf 64 x) i k = false)
    (h3 : aj (graphOf 64 x) j k = false) :
    (∃ c ∈ Ws, tb c i = false ∧ tb c j = false ∧ tb c k = false) ∨
      ∃ c, colOK (graphOf 64 x) n T c = true ∧ tb c i = true ∧ tb c j = true ∧ tb c k = true := by
  rw [leafOK5, Bool.and_eq_true, allB_iff] at h
  have h := allB_iff.1 (h.2 i hi) j hj
  rw [h1, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · left
    apply meetW_spec (by omega)
    have := eq_zero_iff.1 (beq_iff.1 h) k
    have e1 : tb (Nat.sub (Nat.shiftLeft 1 j) 1) k = true := by
      rw [tb_eq]; change ((1 <<< j) - 1).testBit k = true
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]; simpa using hk
    have e2 : tb 65535 k = true := by
      rw [tb_eq, show (65535 : ℕ) = 2 ^ 16 - 1 by norm_num, Nat.testBit_two_pow_sub_one]; simp; omega
    rw [tb_land, tb_land, tb_xor, tb_lor, tb_nb, tb_nb, h2, h3, e1, e2] at this
    simpa using this
  · have h := allB_iff.1 h k hk
    rw [h2, h3, Bool.or_false, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true] at h
    rcases h with h | ⟨e, -, h⟩
    · exact Or.inl (meetW_spec (by omega) h)
    · simp only [Bool.and_eq_true] at h; exact Or.inr ⟨_, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem leaf_sound5 {x : ℕ} {f : ℕ → W} {T Ws : List ℕ} {E : List (ℕ × ℕ)} (hsq : SevenApart.NoSquare G) (hn : n ≤ 16)
    (hf : Emb G n (graphOf 64 x) f) (hx : Exact G n (graphOf 64 x) f) (h : leafOK5 (graphOf 64 x) x n T Ws E = true) : Goal5 G := by
  classical
  intro m hp h0
  have h' := h
  rw [leafOK5, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hT, hW⟩, -⟩ := h
  have hl : ∀ a, ∃ i < n, f i = m a := fun a => hf.surj _
  choose l ln le using hl
  have ne : ∀ a b, a ≠ b → l a ≠ l b := fun a b hab e => by
    obtain ⟨s, ⟨c, -, -, hs⟩, h1, h2⟩ := hp a b hab true false
    have := (hs b).2 (by rw [← le b, ← e, le a]; exact (hs a).1 h1)
    rw [h2] at this; exact absurd this (by decide)
  have na : ∀ a b, a ≠ b → aj (graphOf 64 x) (l a) (l b) = false := fun a b hab => by
    obtain ⟨s, ⟨c, hc, -, hs⟩, h1, h2⟩ := hp a b hab true true
    rw [Bool.eq_false_iff]; intro e
    have := hf.adj _ (ln a) _ (ln b) e
    rw [le, le] at this
    exact hc _ ((hs a).1 h1) _ ((hs b).1 h2) this
  obtain ⟨p, q, r, pq, pr, qr, hall, o1, o2⟩ : ∃ p q r : Fin 3, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ (∀ a, a = p ∨ a = q ∨ a = r) ∧ l q < l p ∧ l r < l q := by
    have h01 := ne 0 1 (by decide)
    have h02 := ne 0 2 (by decide)
    have h12 := ne 1 2 (by decide)
    rcases lt_or_gt_of_ne h01 with a | a <;> rcases lt_or_gt_of_ne h02 with b | b <;> rcases lt_or_gt_of_ne h12 with c | c
    · exact ⟨2, 1, 0, by decide, by decide, by decide, by decide, c, a⟩
    · exact ⟨1, 2, 0, by decide, by decide, by decide, by decide, c, b⟩
    · omega
    · exact ⟨1, 0, 2, by decide, by decide, by decide, by decide, a, b⟩
    · exact ⟨2, 0, 1, by decide, by decide, by decide, by decide, b, a⟩
    · omega
    · exact ⟨0, 2, 1, by decide, by decide, by decide, by decide, b, c⟩
    · exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, a, c⟩
  have z : ∀ a, s000 a = false := by decide
  have one : ∀ a, s111 a = true := by decide
  rcases leaf_triple5 hn h' (ln p) o1 o2 (na p q pq) (na p r pr) (na q r qr) with ⟨c, hc, c1, c2, c3⟩ | ⟨c, k, c1, c2, c3⟩
  · exfalso
    obtain ⟨k1, k2⟩ := colOK_sound hsq hn hf hx hT (hW c hc)
    refine h0 ⟨_, k1, k2, fun a => ?_⟩
    rw [z, ← le a, mem_setOf' hf (ln a)]
    rcases hall a with rfl | rfl | rfl
    exacts [by rw [c1], by rw [c2], by rw [c3]]
  · obtain ⟨k1, k2⟩ := colOK_sound hsq hn hf hx hT k
    refine ⟨_, k1, k2, fun a => ?_⟩
    rw [one, ← le a, mem_setOf' hf (ln a)]
    rcases hall a with rfl | rfl | rfl
    exacts [by rw [c1], by rw [c2], by rw [c3]]

theorem repOK5_sound {t : Tree} {d N q x : ℕ} {D : List ℕ × List ℕ × List ℕ × List (ℕ × ℕ)} (hsq : SevenApart.NoSquare G)
    (hcov : Covered G) (hd : Disj G) (hn : n ≤ 16) (hG : ¬Goal5 G) (h : repOK5 t d N n q x D = true)
    (later : ∀ q', q < q' → q' < N → ∀ f, ¬Emb G n (graphOf 64 (t.get d q')) f) (f : ℕ → W) : ¬Emb G n (graphOf 64 x) f := by
  classical
  intro hf
  rw [repOK5, force_eq, force_eq] at h
  generalize hK : graphOf 64 x = K at h hf
  have symK : ∀ i < 16, ∀ j < 16, aj K i j = true → aj K j i = true := by rw [← hK]; exact fun i hi j hj => graphOf_symm hi hj
  generalize firstFree K n n = v at h
  -- a triangle of `K` at `i`, and a triangle of `G` at the same vertex: the same
  have same : ∀ i < n, ∀ a < n, ∀ b < n, aj K i a = true → aj K i b = true → aj K a b = true → ∀ u w, G.Adj (f i) u → G.Adj (f i) w →
      G.Adj u w → u = f a ∨ u = f b := by
    intro i hi a ha b hb h1 h2 h3 u w h4 h5 h6
    have := hd {f i, f a, f b} {f i, u, w} (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, hf.adj i hi a ha h1, hf.adj i hi b hb h2,
      hf.adj a ha b hb h3, rfl⟩) (SimpleGraph.is3Clique_iff.2 ⟨_, _, _, h4, h5, h6, rfl⟩) (f i) (by simp) (by simp)
    have hu : u ∈ ({f i, f a, f b} : Finset W) := by rw [this]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    exact hu.resolve_left h4.ne'
  cases hv : Nat.blt v n
  · rw [hv, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true, allB_iff] at h
    obtain ⟨⟨hgo, htri⟩, hleaf⟩ := h
    by_cases hx : Exact G n K f
    · subst hK; exact hG (leaf_sound5 hsq hn hf hx hleaf)
    · have T1 : ∀ i < 16, ∀ j < 16, aj K i j = true → i < n ∧ j < n := by
        rw [leafOK5, Bool.and_eq_true, Bool.and_eq_true] at hleaf
        subst hK; exact (triOK_sound hleaf.1.1 hn).1
      unfold Exact at hx
      push Not at hx
      obtain ⟨i, hi, j, hj, hij, h0⟩ := hx
      rw [ne_eq, Bool.not_eq_true] at h0
      have key : ∀ i < n, ∀ j < i, G.Adj (f i) (f j) → aj K i j = false → False := by
        intro i hi j hj hij h0
        have two : ∀ a < n, aj K i a = true → aj K a j = true → False := by
          intro a ha h1 h2
          -- the triangle of `K` at `i`
          have := htri i hi
          rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq, eq_zero_iff] at this
          push Not at this
          obtain ⟨p, hp⟩ := this
          rw [Bool.ne_false_iff, tb_land, Bool.and_eq_true, tb_nb, Bool.and_eq_true, decide_eq_true_iff] at hp
          obtain ⟨hp, p16, h3⟩ := hp
          obtain ⟨b, hb, hb', -, h4⟩ := tb_stp.1 hp
          rw [tb_nb, Bool.and_eq_true] at hb'
          have pn := (T1 i (by omega) p p16 h3).2
          rcases same i hi b hb p pn hb'.2 h3 h4 (f j) (f a) hij (hf.adj i hi a ha h1) (hf.adj a ha j (by omega) h2).symm with e | e
          · have := hf.inj j (by omega) b hb e; subst this; rw [h0] at hb'; exact absurd hb'.2 (by decide)
          · have := hf.inj j (by omega) p pn e; subst this; rw [h0] at h3; exact absurd h3 (by decide)
        obtain ⟨w, hw⟩ := goI_spec hgo i hi j hj (by
          rw [force_eq, tb_lor, Bool.or_eq_false_iff]
          constructor
          · rw [Bool.eq_false_iff]; intro hb
            obtain ⟨a, ha, ha', -, h2⟩ := tb_stp.1 hb
            rw [tb_nb, Bool.and_eq_true] at ha'
            exact two a ha ha'.2 h2
          · rw [Bool.eq_false_iff]; intro hb
            obtain ⟨b, hb, hb', -, h3⟩ := tb_stp.1 hb
            obtain ⟨a, ha, ha', -, h2⟩ := tb_stp.1 hb'
            rw [tb_nb, Bool.and_eq_true] at ha'
            have h1 := ha'.2
            have ib : f i ≠ f b := fun e => by
              have := hf.inj i hi b hb e; subst this; rw [h0] at h3; exact absurd h3 (by decide)
            have aj' : f a ≠ f j := fun e => by
              have := hf.inj a ha j (by omega) e; subst this; rw [h0] at h1; exact absurd h1 (by decide)
            exact hsq (f i) (f a) (f b) (f j) ib aj' (hf.adj i hi a ha h1) (hf.adj a ha b hb h2) (hf.adj b hb j (by omega) h3) hij.symm)
        obtain ⟨q', hq, hq', f', hf'⟩ := chk_sound hn (adj_ed hn hf hi (by omega) hij) hw
        exact later q' hq hq' f' hf'
      rcases lt_trichotomy j i with l | rfl | l
      · exact key i hi j l hij h0
      · exact hij.ne rfl
      · exact key j hj i l hij.symm (by
          rw [Bool.eq_false_iff]; intro e; rw [symK j (by omega) i (by omega) e] at h0; exact absurd h0 (by decide))
  · rw [hv, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true, force_eq] at h
    have hv := blt_iff.1 hv
    obtain ⟨⟨hv0, hT⟩, h⟩ := h
    have v0 : ∀ j < 16, aj K v j = false := fun j hj => by
      have := eq_zero_iff.1 (beq_iff.1 hv0) j
      rw [tb_nb] at this; simpa [hj] using this
    obtain ⟨t, ht, hvt⟩ := hcov (f v)
    obtain ⟨a, b, va, vb, ab, -⟩ := TriangleRules.tri_mem ht hvt
    obtain ⟨i, hi, rfl⟩ := hf.surj a
    obtain ⟨j, hj, rfl⟩ := hf.surj b
    -- a neighbour of `v` has no edge in `K`
    have free : ∀ i < n, ∀ j < n, G.Adj (f v) (f i) → G.Adj (f v) (f j) → G.Adj (f i) (f j) →
        tb (Nat.lor (used K n) (Nat.shiftLeft 1 v)) i = false := by
      intro i hi j hj vi vj ij
      rw [tb_lor, tb_one, Bool.or_eq_false_iff]
      refine ⟨?_, by simpa using fun e : v = i => vi.ne (by rw [e])⟩
      rw [Bool.eq_false_iff]; intro hb
      obtain ⟨a, ha, h1⟩ := tb_orB.1 hb
      cases h2 : Nat.beq (nb K a) 0
      · rw [h2, Bool.cond_false, tb_one, decide_eq_true_iff] at h1
        subst h1
        rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq, eq_zero_iff] at h2
        push Not at h2
        obtain ⟨p, hp⟩ := h2
        rw [Bool.ne_false_iff, tb_nb, Bool.and_eq_true, decide_eq_true_iff] at hp
        obtain ⟨p16, hp⟩ := hp
        have hp' := hp
        rw [← hK] at hp'
        obtain ⟨e, he, h'⟩ := (aj_graphOf (by omega) p16).1 hp'
        have := edges_spec hT e he
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq, eq_zero_iff, Nat.blt_eq,
          Nat.blt_eq] at this
        obtain ⟨⟨e1n, e2n⟩, h3⟩ := this
        push Not at h3
        obtain ⟨c, h3⟩ := h3
        rw [Bool.ne_false_iff, tb_land, tb_nb, tb_nb] at h3
        simp only [Bool.and_eq_true, decide_eq_true_iff] at h3
        obtain ⟨⟨c16, h4⟩, -, h5⟩ := h3
        have cn : c < n := by
          rw [← hK] at h4
          obtain ⟨e2, he2, h6⟩ := (aj_graphOf (by omega) c16).1 h4
          have := edges_spec hT e2 he2
          rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at this
          rcases h6 with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [this.1.2, this.1.1]
        obtain ⟨pn, k1, k2⟩ : p < n ∧ aj K a c = true ∧ aj K p c = true := by
          rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [⟨e2n, h4, h5⟩, ⟨e1n, h5, h4⟩]
        rcases same a hi p pn c cn hp k1 k2 (f v) (f j) vi.symm ij vj with e | e
        · have := hf.inj v hv p pn e; subst this; rw [v0 c c16] at k2; exact absurd k2 (by decide)
        · have := hf.inj v hv c cn e; subst this
          have := symK p p16 v (by omega) k2
          rw [v0 p p16] at this; exact absurd this (by decide)
      · rw [h2, Bool.cond_true, tb_zero] at h1; exact absurd h1 (by decide)
    have key : ∀ i < n, ∀ j < i, G.Adj (f v) (f i) → G.Adj (f v) (f j) → G.Adj (f i) (f j) → False := by
      intro i hi j hj vi vj ij
      obtain ⟨w, hw⟩ := goI_spec h i hi j hj (by
        rw [free i hi j (by omega) vi vj ij, Bool.cond_false, free j (by omega) i hi vj vi ij.symm])
      obtain ⟨q', hq, hq', f', hf'⟩ := chk_sound hn (f := f) ⟨hf.inj, hf.surj, fun a ha b hb h' => by
        rw [aj_lor, aj_lor, aj_lor, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, aj_ed (by omega) (by omega) (by omega) (by omega),
          aj_ed (by omega) (by omega) (by omega) (by omega), aj_ed (by omega) (by omega) (by omega) (by omega)] at h'
        rcases h' with h' | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hf.adj a ha b hb h', ij, ij.symm, vi.symm, vi, vj.symm, vj]⟩ hw
      exact later q' hq hq' f' hf'
    rcases lt_trichotomy j i with l | rfl | l
    · exact key i hi j l va vb ab
    · exact ab.ne rfl
    · exact key j hj i l vb va ab.symm

/-- What a checked piece of the list says. -/
def Piece5 (t : Tree) (d N n a b : ℕ) : Prop := ∀ q, a ≤ q → q < b → ∃ D, repOK5 t d N n q (t.get d q) D = true

theorem piece5_of {t : Tree} {d N n : ℕ} : ∀ {L : List (List ℕ × List ℕ × List ℕ × List (ℕ × ℕ))} {a b : ℕ},
    listOK5 t d N n a L = true → b = a + L.length → Piece5 t d N n a b
  | [], a, b, _, hb => fun q h1 h2 => by simp at hb; omega
  | D :: L, a, b, h, hb => fun q h1 h2 => by
    rw [listOK5, force_eq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨D, h.1⟩
    · exact piece5_of h.2 (by rw [hb, List.length_cons]; omega) q h1 h2

theorem Piece5.append {t : Tree} {d N n a b c : ℕ} (h : Piece5 t d N n a b) (h' : Piece5 t d N n b c) : Piece5 t d N n a c :=
  fun q h1 h2 => by
    rcases Nat.lt_or_ge q b with l | l
    exacts [h q h1 l, h' q l h2]

theorem goal5_of {t : Tree} {d N : ℕ} (hn : n ≤ 16) (h : Piece5 t d N n 0 N) (hN : 0 < N) (h0 : t.get d 0 = 0)
    (G : SimpleGraph (Fin n)) (hsq : SevenApart.NoSquare G) (hcov : Covered G) (hd : Disj G) : Goal5 G := by
  by_contra hG
  have key : ∀ k q, N - q ≤ k → q < N → ∀ f, ¬Emb G n (graphOf 64 (t.get d q)) f := by
    intro k
    induction k with
    | zero => intro q h1 h2; omega
    | succ k ih =>
      intro q h1 h2
      obtain ⟨D, hD⟩ := h q (by omega) h2
      exact repOK5_sound hsq hcov hd hn hG hD fun q' h3 h4 => ih q' (by omega) h4
  have pos : 0 < n := by
    unfold Goal5 at hG; push Not at hG
    obtain ⟨m, -⟩ := hG
    exact (Nat.zero_le _).trans_lt (m 0).2
  refine key N 0 (by omega) hN (fun i => if h : i < n then ⟨i, h⟩ else ⟨0, pos⟩) ?_
  rw [h0]
  refine ⟨fun i hi j hj e => ?_, fun w => ⟨w, w.2, by simp⟩, fun i _ j _ e => ?_⟩
  · simpa [hi, hj] using e
  · rw [show graphOf 64 0 = 0 from rfl, aj, tb_zero] at e; exact absurd e (by decide)

open Classical in
/-- Fifteen vertices, each in a triangle, and at most five triangles: the triangles are disjoint. -/
theorem disj_of_card {G : SimpleGraph (Fin 15)} (hcov : Covered G) (h : (G.cliqueFinset 3).card ≤ 5) : Disj G := by
  intro s t hs ht v hvs hvt
  by_contra hst
  have ms := SimpleGraph.mem_cliqueFinset_iff.2 hs
  have mt := SimpleGraph.mem_cliqueFinset_iff.2 ht
  have cov : (Finset.univ : Finset (Fin 15)) ⊆ ((G.cliqueFinset 3).erase s).biUnion id ∪ s.erase v := fun w _ => by
    obtain ⟨u, hu, hw⟩ := hcov w
    by_cases e : u = s
    · subst e
      by_cases e' : w = v
      · subst e'
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨t, Finset.mem_erase.2 ⟨fun h => hst h.symm, mt⟩, hvt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨e', hw⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, Finset.mem_erase.2 ⟨e, SimpleGraph.mem_cliqueFinset_iff.2 hu⟩, hw⟩)
  have c1 := Finset.card_le_card cov
  have c2 := Finset.card_union_le (((G.cliqueFinset 3).erase s).biUnion id) (s.erase v)
  have c3 : (((G.cliqueFinset 3).erase s).biUnion id).card ≤ ((G.cliqueFinset 3).erase s).card * 3 :=
    Finset.card_biUnion_le_card_mul _ _ _ fun u hu =>
      (SimpleGraph.mem_cliqueFinset_iff.1 (Finset.mem_of_mem_erase hu)).card_eq.le
  rw [Finset.card_erase_of_mem ms] at c3
  rw [Finset.card_erase_of_mem hvs, hs.card_eq] at c2
  simp only [Finset.card_univ, Fintype.card_fin] at c1
  have : 0 < (G.cliqueFinset 3).card := Finset.card_pos.2 ⟨s, ms⟩
  omega

end ThreeTerminals
