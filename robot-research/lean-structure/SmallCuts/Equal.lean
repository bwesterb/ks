import ThreeTerminals.Sound
import SmallCuts.Small

/-! # Two vertices that are always equal: the check

`ThreeTerminals` has a list of graphs, checked by the kernel, that contains every graph without a four-cycle with every vertex in a triangle, through
fourteen vertices.  `list_complete` says this.  Here the kernel checks, for every graph of the list, some colourings that tell every two vertices
apart (data in `Sep/`, put together in `EqualAll.lean`). -/

open Classical

namespace SmallCuts
open ThreeTerminals

/-- Every two vertices have different values in some colouring. -/
def Apart2 {W : Type} (G : SimpleGraph W) : Prop := ∀ a b, a ≠ b →
  ∃ S : Set W, (∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w) ∧ (∀ t, G.IsNClique 3 t → ∃ v ∈ t, v ∈ S) ∧ (a ∈ S ↔ b ∉ S)

/-- `T` contains the triangles, `W` consists of colourings, and they tell every two labels apart. -/
def sepOK (K x n : ℕ) (T W : List ℕ) : Bool :=
  triOK K x n T && W.all (colOK K n T) && allB (fun i => allB (fun j => W.any fun c => tb c i ^^ tb c j) i) n

/-- The check of the graph with the number `q`, unless a vertex is in no triangle. -/
def sepRep (t : Tree) (d n q : ℕ) (D : List ℕ × List ℕ) : Bool :=
  force (fun x => force (fun K => bif Nat.blt (firstFree K n n) n then true else sepOK K x n D.1 D.2) (graphOf 64 x)) (t.get d q)

def sepList (t : Tree) (d n : ℕ) : ℕ → List (List ℕ × List ℕ) → Bool
  | _, [] => true
  | q, D :: L => sepRep t d n q D && sepList t d n (q + 1) L

/-- What a checked piece of the data says. -/
def SepPiece (t : Tree) (d n a b : ℕ) : Prop := ∀ q, a ≤ q → q < b → ∃ D, sepRep t d n q D = true

theorem sepPiece_of {t : Tree} {d n : ℕ} : ∀ {L : List (List ℕ × List ℕ)} {a b : ℕ}, sepList t d n a L = true → b = a + L.length → SepPiece t d n a b
  | [], a, b, _, hb => fun q h1 h2 => by simp at hb; omega
  | D :: L, a, b, h, hb => fun q h1 h2 => by
    rw [sepList, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨D, h.1⟩
    · exact sepPiece_of h.2 (by rw [hb, List.length_cons]; omega) q h1 h2

theorem SepPiece.append {t : Tree} {d n a b c : ℕ} (h : SepPiece t d n a b) (h' : SepPiece t d n b c) : SepPiece t d n a c :=
  fun q h1 h2 => by
    rcases Nat.lt_or_ge q b with l | l
    exacts [h q h1 l, h' q l h2]

section
variable {W : Type} {G : SimpleGraph W} {n : ℕ}

/-- The proof of `ThreeTerminals.repOK_sound` with another last step. -/
theorem rep_exact {t : Tree} {d N q x : ℕ} {D : List ℕ × List ℕ × List ℕ × List (ℕ × ℕ × ℕ)} (hsq : SevenApart.NoSquare G)
    (hcov : Covered G) (hn : n ≤ 16) (h : repOK t d N n q x D = true)
    (later : ∀ q', q < q' → q' < N → ∀ f, ¬Emb G n (graphOf 64 (t.get d q')) f) (f : ℕ → W)
    (hf : Emb G n (graphOf 64 x) f) : Exact G n (graphOf 64 x) f ∧ Nat.blt (firstFree (graphOf 64 x) n n) n = false := by
  rw [repOK, force_eq, force_eq] at h
  generalize hK : graphOf 64 x = K at h hf ⊢
  have symK : ∀ i < 16, ∀ j < 16, aj K i j = true → aj K j i = true := by rw [← hK]; exact fun i hi j hj => graphOf_symm hi hj
  generalize firstFree K n n = v at h ⊢
  -- a walk i - a - b - j and an edge ij give a 4-cycle
  have path3 : ∀ i < n, ∀ j < n, G.Adj (f i) (f j) → aj K i j = false → tb (stp K n (stp K n (nb K i))) j = false := by
    intro i hi j hj hij h0
    rw [Bool.eq_false_iff]; intro hb
    obtain ⟨b, hb, hb', -, h3⟩ := tb_stp.1 hb
    obtain ⟨a, ha, ha', -, h2⟩ := tb_stp.1 hb'
    rw [tb_nb, Bool.and_eq_true] at ha'
    have h1 := ha'.2
    have ib : f i ≠ f b := fun e => by
      have := hf.inj i hi b hb e; subst this; rw [h0] at h3; exact absurd h3 (by decide)
    have aj' : f a ≠ f j := fun e => by
      have := hf.inj a ha j hj e; subst this; rw [h0] at h1; exact absurd h1 (by decide)
    exact hsq (f i) (f a) (f b) (f j) ib aj' (hf.adj i hi a ha h1) (hf.adj a ha b hb h2) (hf.adj b hb j hj h3) hij.symm
  cases hv : Nat.blt v n
  · -- every vertex is in a triangle: add an edge, or the graph is `G`
    rw [hv, Bool.cond_false, Bool.and_eq_true] at h
    by_cases hx : Exact G n K f
    · exact ⟨hx, rfl⟩
    · exfalso
      unfold Exact at hx
      push Not at hx
      obtain ⟨i, hi, j, hj, hij, h0⟩ := hx
      rw [ne_eq, Bool.not_eq_true] at h0
      have key : ∀ i < n, ∀ j < i, G.Adj (f i) (f j) → aj K i j = false → False := by
        intro i hi j hj hij h0
        obtain ⟨w, hw⟩ := goI_spec h.1 i hi j hj (by rw [force_eq]; exact path3 i hi j (by omega) hij h0)
        obtain ⟨q', hq, hq', f', hf'⟩ := chk_sound hn (adj_ed hn hf hi (by omega) hij) hw
        exact later q' hq hq' f' hf'
      rcases lt_trichotomy j i with l | rfl | l
      · exact key i hi j l hij h0
      · exact hij.ne rfl
      · exact key j hj i l hij.symm (by
          rw [Bool.eq_false_iff]; intro e; rw [symK j (by omega) i (by omega) e] at h0; exact absurd h0 (by decide))
  · -- `v` is in no edge: add a triangle
    exfalso
    rw [hv, Bool.cond_true, Bool.and_eq_true, Bool.and_eq_true] at h
    have hv := blt_iff.1 hv
    obtain ⟨⟨hv0, hT⟩, h⟩ := h
    have v0 : ∀ j < 16, aj K v j = false := fun j hj => by
      have := eq_zero_iff.1 (beq_iff.1 hv0) j
      rw [tb_nb] at this; simpa [hj] using this
    have v0' : ∀ j < 16, aj K j v = false := fun j hj => by
      rw [Bool.eq_false_iff]; intro e; have := symK j hj v (by omega) e; rw [v0 j hj] at this; exact absurd this (by decide)
    obtain ⟨t, ht, hvt⟩ := hcov (f v)
    obtain ⟨a, b, va, vb, ab, -⟩ := TriangleRules.tri_mem ht hvt
    obtain ⟨i, hi, rfl⟩ := hf.surj a
    obtain ⟨j, hj, rfl⟩ := hf.surj b
    have key : ∀ i < n, ∀ j < i, G.Adj (f v) (f i) → G.Adj (f v) (f j) → G.Adj (f i) (f j) → False := by
      intro i hi j hj vi vj ij
      have iv : i ≠ v := fun e => vi.ne (by rw [e])
      have jv : j ≠ v := fun e => vj.ne (by rw [e])
      -- a common neighbour of i and j in K
      have com : ∀ a < n, aj K i a = true → aj K a j = true → False := by
        intro a ha h1 h2
        have hav : f a ≠ f v := fun e => by
          have := hf.inj a ha v hv e; subst this; rw [v0 j (by omega)] at h2; exact absurd h2 (by decide)
        exact hsq (f i) (f a) (f j) (f v) ij.ne hav (hf.adj i hi a ha h1) (hf.adj a ha j (by omega) h2) vj.symm vi
      have h0 : aj K i j = false := by
        rw [Bool.eq_false_iff]; intro e
        have e' := e
        rw [← hK] at e'
        obtain ⟨e, he, h'⟩ := (aj_graphOf (by omega) (by omega)).1 e'
        have := edges_spec hT e he
        rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq, eq_zero_iff] at this
        obtain ⟨-, h3⟩ := this
        push Not at h3
        obtain ⟨a, h3⟩ := h3
        rw [Bool.ne_false_iff, tb_land, tb_nb, tb_nb] at h3
        simp only [Bool.and_eq_true, decide_eq_true_iff] at h3
        obtain ⟨⟨a16, h4⟩, -, h5⟩ := h3
        have an : a < n := by
          rw [← hK] at h4
          obtain ⟨e2, he2, h6⟩ := (aj_graphOf (Nat.div_lt_of_lt_mul (dig_lt he)) a16).1 h4
          have := edges_spec hT e2 he2
          rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at this
          rcases h6 with ⟨-, rfl⟩ | ⟨-, rfl⟩
          exacts [this.1.2, this.1.1]
        rcases h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact com a an (by rw [e1]; exact h4) (symK j (by omega) a a16 (by rw [e2]; exact h5))
        · exact com a an (by rw [e1]; exact h5) (symK j (by omega) a a16 (by rw [e2]; exact h4))
      obtain ⟨w, hw⟩ := goI_spec h i hi j hj (by
        rw [show Nat.beq i v = false from by rw [Bool.eq_false_iff, ne_eq, Nat.beq_eq]; exact iv, Bool.cond_false, force_eq, tb_lor, tb_lor,
          path3 i hi j (by omega) ij h0, tb_one, Bool.or_false, Bool.or_eq_false_iff]
        refine ⟨?_, by simpa using fun e : v = j => jv e.symm⟩
        rw [Bool.eq_false_iff]; intro hb
        obtain ⟨a, ha, ha', -, h2⟩ := tb_stp.1 hb
        rw [tb_nb, Bool.and_eq_true] at ha'
        exact com a ha ha'.2 h2)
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


end

/-- **The list of `ThreeTerminals` is complete**: a graph without a four-cycle on `n` vertices, every vertex in a triangle, is one of the graphs of the list. -/
theorem list_complete {n : ℕ} {t : Tree} {d N : ℕ} (hn : n ≤ 16) (h : Piece t d N n 0 N) (hN : 0 < N) (h0 : t.get d 0 = 0) (pos : 0 < n)
    {G : SimpleGraph (Fin n)} (hsq : SevenApart.NoSquare G) (hcov : Covered G) :
    ∃ q < N, ∃ f, Emb G n (graphOf 64 (t.get d q)) f ∧ Exact G n (graphOf 64 (t.get d q)) f ∧
      Nat.blt (firstFree (graphOf 64 (t.get d q)) n n) n = false := by
  by_contra hG
  push Not at hG
  have key : ∀ k q, N - q ≤ k → q < N → ∀ f, ¬Emb G n (graphOf 64 (t.get d q)) f := by
    intro k
    induction k with
    | zero => intro q h1 h2; omega
    | succ k ih =>
      intro q h1 h2 f hf
      obtain ⟨D, hD⟩ := h q (by omega) h2
      obtain ⟨h3, h4⟩ := rep_exact hsq hcov hn hD (fun q' h3 h4 => ih q' (by omega) h4) f hf
      exact hG q h2 f hf h3 h4
  refine key N 0 (by omega) hN (fun i => if h : i < n then ⟨i, h⟩ else ⟨0, pos⟩) ?_
  rw [h0]
  refine ⟨fun i hi j hj e => ?_, fun w => ⟨w, w.2, by simp⟩, fun i _ j _ e => ?_⟩
  · simpa [hi, hj] using e
  · rw [show graphOf 64 0 = 0 from rfl, aj, tb_zero] at e; exact absurd e (by decide)

theorem apart_of {n : ℕ} {t : Tree} {d N : ℕ} (hn : n ≤ 16) (h : Piece t d N n 0 N) (hN : 0 < N) (h0 : t.get d 0 = 0) (pos : 0 < n)
    (hs : SepPiece t d n 0 N) {G : SimpleGraph (Fin n)} (hsq : SevenApart.NoSquare G) (hcov : Covered G) : Apart2 G := by
  obtain ⟨q, hq, f, hf, hx, hv⟩ := list_complete hn h hN h0 pos hsq hcov
  obtain ⟨D, hD⟩ := hs q (by omega) hq
  rw [sepRep, force_eq, force_eq, hv, Bool.cond_false, sepOK, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, allB_iff] at hD
  obtain ⟨⟨hT, hW⟩, hp⟩ := hD
  have key : ∀ i < n, ∀ j < i, ∃ S : Set (Fin n), (∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w) ∧ (∀ t, G.IsNClique 3 t → ∃ v ∈ t, v ∈ S) ∧ (f i ∈ S ↔ f j ∉ S) := by
    intro i hi j hj
    have := allB_iff.1 (hp i hi) j hj
    rw [List.any_eq_true] at this
    obtain ⟨c, hc, e⟩ := this
    obtain ⟨h1, h2⟩ := colOK_sound hsq hn hf hx hT (hW c hc)
    refine ⟨setOf' n f c, h1, h2, ?_⟩
    rw [mem_setOf' hf hi, mem_setOf' hf (by omega)]
    revert e
    generalize tb c i = p; generalize tb c j = q
    revert p q; decide
  intro a b ab
  obtain ⟨i, hi, rfl⟩ := hf.surj a
  obtain ⟨j, hj, rfl⟩ := hf.surj b
  rcases lt_trichotomy j i with l | rfl | l
  · exact key i hi j l
  · exact absurd rfl ab
  · obtain ⟨S, h1, h2, h3⟩ := key j hj i l
    exact ⟨S, h1, h2, by tauto⟩

theorem not_covered_small {n : ℕ} (hn : n < 3) (pos : 0 < n) {G : SimpleGraph (Fin n)} (hcov : Covered G) : False := by
  obtain ⟨t, ht, -⟩ := hcov ⟨0, pos⟩
  have := Finset.card_le_univ t
  rw [ht.2, Fintype.card_fin] at this
  omega

theorem apart_one {G : SimpleGraph (Fin 1)} (hcov : Covered G) : Apart2 G := (not_covered_small (by norm_num) (by norm_num) hcov).elim
theorem apart_two {G : SimpleGraph (Fin 2)} (hcov : Covered G) : Apart2 G := (not_covered_small (by norm_num) (by norm_num) hcov).elim

end SmallCuts
