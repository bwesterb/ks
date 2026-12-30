import CriticalFields.Statement

/-! # Pieces with a forced pole, and how they are joined (049c, section 2); graphs only -/

namespace CriticalFields

open TriangleRules

variable {W W₁ W₂ : Type}

/-- No two joined vertices in `c`. -/
def Indep (G : SimpleGraph W) (c : Set W) : Prop := ∀ v ∈ c, ∀ w ∈ c, ¬G.Adj v w

/-- `c` meets every triangle on which `P` holds everywhere. -/
def Hits (G : SimpleGraph W) (P : W → Prop) (c : Set W) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → G.Adj v w → P u → P v → P w → u ∈ c ∨ v ∈ c ∨ w ∈ c

/-- **A piece**: `o` (the pole) is 1 in every colouring, there is a colouring, and after the removal
of any other vertex there is a colouring with `o = 0`. -/
structure Piece (G : SimpleGraph W) (o : W) : Prop where
  forced : ∀ c, Indep G c → Hits G (fun _ => True) c → o ∈ c
  colour : ∃ c, Indep G c ∧ Hits G (fun _ => True) c
  drop : ∀ q, q ≠ o → ∃ c, Indep G c ∧ Hits G (· ≠ q) c ∧ q ∉ c ∧ o ∉ c

/-- After the removal of *any* vertex, the pole included. -/
theorem Piece.drop' {G : SimpleGraph W} {o : W} (h : Piece G o) (q : W) :
    ∃ c, Indep G c ∧ Hits G (· ≠ q) c ∧ q ∉ c ∧ o ∉ c := by
  by_cases e : q = o
  · subst e
    obtain ⟨c, h1, h2⟩ := h.colour
    refine ⟨c \ {q}, fun v hv w hw => h1 v hv.1 w hw.1, ?_, by simp, by simp⟩
    intro u v w a b d hu hv hw
    rcases h2 u v w a b d trivial trivial trivial with m | m | m
    · exact Or.inl ⟨m, hu⟩
    · exact Or.inr (Or.inl ⟨m, hv⟩)
    · exact Or.inr (Or.inr ⟨m, hw⟩)
  · exact h.drop q e

/-! ### Two pieces with a new base -/

/-- Adjacency of `join`: the two pieces, a new base `0, 1, 2`, and the pairs `o₁ 0`, `o₂ 1`. -/
def joinRel (G₁ : SimpleGraph W₁) (o₁ : W₁) (G₂ : SimpleGraph W₂) (o₂ : W₂) :
    W₁ ⊕ W₂ ⊕ Fin 3 → W₁ ⊕ W₂ ⊕ Fin 3 → Prop
  | .inl v, .inl w => G₁.Adj v w
  | .inr (.inl v), .inr (.inl w) => G₂.Adj v w
  | .inr (.inr i), .inr (.inr j) => i ≠ j
  | .inl v, .inr (.inr i) => v = o₁ ∧ i = 0
  | .inr (.inr i), .inl v => v = o₁ ∧ i = 0
  | .inr (.inl v), .inr (.inr i) => v = o₂ ∧ i = 1
  | .inr (.inr i), .inr (.inl v) => v = o₂ ∧ i = 1
  | .inl _, .inr (.inl _) => False
  | .inr (.inl _), .inl _ => False

/-- Two pieces joined by a new base. -/
def join (G₁ : SimpleGraph W₁) (o₁ : W₁) (G₂ : SimpleGraph W₂) (o₂ : W₂) :
    SimpleGraph (W₁ ⊕ W₂ ⊕ Fin 3) where
  Adj := joinRel G₁ o₁ G₂ o₂
  symm := ⟨by
    rintro (v | v | v) (w | w | w) h <;> simp only [joinRel] at h ⊢
    · exact h.symm
    · exact h
    · exact h.symm
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (v | v | v) h <;> simp only [joinRel] at h
    · exact h.ne rfl
    · exact h.ne rfl
    · exact h rfl⟩

/-- A set on the joined graph from its three parts. -/
def parts (c₁ : Set W₁) (c₂ : Set W₂) (d : Set (Fin 3)) : Set (W₁ ⊕ W₂ ⊕ Fin 3) :=
  {v | match v with
    | .inl v => v ∈ c₁
    | .inr (.inl v) => v ∈ c₂
    | .inr (.inr i) => i ∈ d}

variable {G₁ : SimpleGraph W₁} {o₁ : W₁} {G₂ : SimpleGraph W₂} {o₂ : W₂}

theorem parts_indep {c₁ : Set W₁} {c₂ : Set W₂} {d : Set (Fin 3)} (h₁ : Indep G₁ c₁)
    (h₂ : Indep G₂ c₂) (hd : ∀ i ∈ d, ∀ j ∈ d, i = j) (a : o₁ ∈ c₁ → 0 ∉ d) (b : o₂ ∈ c₂ → 1 ∉ d) :
    Indep (join G₁ o₁ G₂ o₂) (parts c₁ c₂ d) := by
  rintro (v | v | v) hv (w | w | w) hw h <;> simp only [join, joinRel, parts, Set.mem_ofPred_eq] at h hv hw
  · exact h₁ v hv w hw h
  · obtain ⟨rfl, rfl⟩ := h; exact a hv hw
  · exact h₂ v hv w hw h
  · obtain ⟨rfl, rfl⟩ := h; exact b hv hw
  · obtain ⟨rfl, rfl⟩ := h; exact a hw hv
  · obtain ⟨rfl, rfl⟩ := h; exact b hw hv
  · exact h (hd v hv w hw)

theorem parts_hits {P : W₁ ⊕ W₂ ⊕ Fin 3 → Prop} {c₁ : Set W₁} {c₂ : Set W₂} {d : Set (Fin 3)}
    (h₁ : Hits G₁ (fun v => P (.inl v)) c₁) (h₂ : Hits G₂ (fun v => P (.inr (.inl v))) c₂)
    (hd : (∀ i, P (.inr (.inr i))) → ∃ i, i ∈ d) :
    Hits (join G₁ o₁ G₂ o₂) P (parts c₁ c₂ d) := by
  rintro (u | u | u) (v | v | v) (w | w | w) a b e hu hv hw <;>
    simp only [join, joinRel, parts, Set.mem_ofPred_eq] at a b e ⊢
  · exact h₁ u v w a b e hu hv hw
  · exact absurd (b.1.trans e.1.symm) a.ne
  · exact absurd (a.1.trans e.1.symm) b.ne
  · exact absurd (a.2.trans b.2.symm) e
  · exact h₂ u v w a b e hu hv hw
  · exact absurd (b.1.trans e.1.symm) a.ne
  · exact absurd (a.1.trans e.1.symm) b.ne
  · exact absurd (a.2.trans b.2.symm) e
  · exact absurd (a.1.trans b.1.symm) e.ne
  · exact absurd (a.2.trans e.2.symm) b
  · exact absurd (a.1.trans b.1.symm) e.ne
  · exact absurd (a.2.trans e.2.symm) b
  · exact absurd (b.2.trans e.2.symm) a
  · exact absurd (b.2.trans e.2.symm) a
  · have all : ∀ i, i = u ∨ i = v ∨ i = w := by
      clear hu hv hw hd; revert u v w; decide
    obtain ⟨i, hi⟩ := hd fun i => by rcases all i with rfl | rfl | rfl <;> assumption
    rcases all i with rfl | rfl | rfl
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)

/-- **Joining keeps the properties of a piece**; the pole is the ray `2` of the new base. -/
theorem Piece.join (h₁ : Piece G₁ o₁) (h₂ : Piece G₂ o₂) :
    Piece (join G₁ o₁ G₂ o₂) (.inr (.inr 2)) := by
  obtain ⟨c₁, i₁, t₁⟩ := h₁.colour
  obtain ⟨c₂, i₂, t₂⟩ := h₂.colour
  constructor
  · intro c hi ht
    have a : .inl o₁ ∈ c := h₁.forced (Sum.inl ⁻¹' c) (fun v hv w hw h => hi _ hv _ hw h)
      fun u v w a b e _ _ _ => ht (.inl u) (.inl v) (.inl w) a b e trivial trivial trivial
    have b : .inr (.inl o₂) ∈ c := h₂.forced ((fun v => Sum.inr (Sum.inl v)) ⁻¹' c) (fun v hv w hw h => hi _ hv _ hw h)
      fun u v w a b e _ _ _ => ht (.inr (.inl u)) (.inr (.inl v)) (.inr (.inl w)) a b e trivial trivial trivial
    rcases ht (.inr (.inr 0)) (.inr (.inr 1)) (.inr (.inr 2)) (show (0 : Fin 3) ≠ 1 by decide)
      (show (0 : Fin 3) ≠ 2 by decide) (show (1 : Fin 3) ≠ 2 by decide) trivial trivial trivial with m | m | m
    · exact (hi _ a _ m ⟨rfl, rfl⟩).elim
    · exact (hi _ b _ m ⟨rfl, rfl⟩).elim
    · exact m
  · exact ⟨parts c₁ c₂ {2}, parts_indep i₁ i₂ (by simp) (by simp) (by simp),
      parts_hits t₁ t₂ fun _ => ⟨2, rfl⟩⟩
  · have mono : ∀ {W : Type} {G : SimpleGraph W} {P : W → Prop} {c : Set W},
        Hits G (fun _ => True) c → Hits G P c :=
      fun h u v w a b e _ _ _ => h u v w a b e trivial trivial trivial
    rintro (q | q | q) hq
    · obtain ⟨c, i, t, n, m⟩ := h₁.drop' q
      exact ⟨parts c c₂ {0}, parts_indep i i₂ (by simp) (fun h => absurd h m) (by simp),
        parts_hits (fun u v w a b e hu hv hw => t u v w a b e (fun h => hu (h ▸ rfl)) (fun h => hv (h ▸ rfl))
          (fun h => hw (h ▸ rfl))) (mono t₂) fun _ => ⟨0, rfl⟩, n, by simp [parts]⟩
    · obtain ⟨c, i, t, n, m⟩ := h₂.drop' q
      exact ⟨parts c₁ c {1}, parts_indep i₁ i (by simp) (by simp) (fun h => absurd h m),
        parts_hits (mono t₁) (fun u v w a b e hu hv hw => t u v w a b e (fun h => hu (h ▸ rfl))
          (fun h => hv (h ▸ rfl)) (fun h => hw (h ▸ rfl))) fun _ => ⟨1, rfl⟩, n, by simp [parts]⟩
    · exact ⟨parts c₁ c₂ ∅, parts_indep i₁ i₂ (by simp) (by simp) (by simp),
        parts_hits (mono t₁) (mono t₂) fun h => absurd rfl (h q), by simp [parts], by simp [parts]⟩

/-! ### The last step: the poles of two pieces joined -/

/-- Adjacency of `close`: the two pieces and the pair of poles. -/
def closeRel (G₁ : SimpleGraph W₁) (o₁ : W₁) (G₂ : SimpleGraph W₂) (o₂ : W₂) : W₁ ⊕ W₂ → W₁ ⊕ W₂ → Prop
  | .inl v, .inl w => G₁.Adj v w
  | .inr v, .inr w => G₂.Adj v w
  | .inl v, .inr w => v = o₁ ∧ w = o₂
  | .inr w, .inl v => v = o₁ ∧ w = o₂

/-- Two pieces, their poles joined. -/
def close (G₁ : SimpleGraph W₁) (o₁ : W₁) (G₂ : SimpleGraph W₂) (o₂ : W₂) : SimpleGraph (W₁ ⊕ W₂) where
  Adj := closeRel G₁ o₁ G₂ o₂
  symm := ⟨by
    rintro (v | v) (w | w) h <;> simp only [closeRel] at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by rintro (v | v) h <;> exact h.ne rfl⟩

theorem close_indep {c₁ : Set W₁} {c₂ : Set W₂} (h₁ : Indep G₁ c₁) (h₂ : Indep G₂ c₂)
    (h : ¬(o₁ ∈ c₁ ∧ o₂ ∈ c₂)) : Indep (close G₁ o₁ G₂ o₂) (Sum.elim c₁ c₂) := by
  rintro (v | v) hv (w | w) hw a
  · exact h₁ v hv w hw a
  · obtain ⟨rfl, rfl⟩ := a; exact h ⟨hv, hw⟩
  · obtain ⟨rfl, rfl⟩ := a; exact h ⟨hw, hv⟩
  · exact h₂ v hv w hw a

theorem close_hits {P : W₁ ⊕ W₂ → Prop} {c₁ : Set W₁} {c₂ : Set W₂}
    (h₁ : Hits G₁ (fun v => P (.inl v)) c₁) (h₂ : Hits G₂ (fun v => P (.inr v)) c₂) :
    Hits (close G₁ o₁ G₂ o₂) P (Sum.elim c₁ c₂) := by
  rintro (u | u) (v | v) (w | w) a b e hu hv hw
  · exact h₁ u v w a b e hu hv hw
  · exact absurd (b.1.trans e.1.symm) (G₁.ne_of_adj a)
  · exact absurd (a.1.trans e.1.symm) (G₁.ne_of_adj b)
  · exact absurd (a.2.trans b.2.symm) (G₂.ne_of_adj e)
  · exact absurd (a.1.trans b.1.symm) (G₁.ne_of_adj e)
  · exact absurd (a.2.trans e.2.symm) (G₂.ne_of_adj b)
  · exact absurd (b.2.trans e.2.symm) (G₂.ne_of_adj a)
  · exact h₂ u v w a b e hu hv hw

/-- `Critical` from sets that meet all triangles. -/
theorem critical_of [Fintype W] {G : SimpleGraph W}
    (h : ∀ c, Indep G c → ¬Hits G (fun _ => True) c)
    (d : ∀ q, ∃ c, Indep G c ∧ Hits G (· ≠ q) c ∧ q ∉ c) : Critical G := by
  classical
  constructor
  · intro c hc
    have := h c hc
    unfold Hits at this
    push Not at this
    obtain ⟨u, v, w, a, b, e, -, -, -, hu, hv, hw⟩ := this
    refine ⟨{u, v, w}, tri_of_adj a b e, fun z hz => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  · intro q
    obtain ⟨c, i, t, n⟩ := d q
    refine ⟨c, n, i, fun T hT hq => ?_⟩
    obtain ⟨u, v, w, a, b, e, rfl⟩ := SimpleGraph.is3Clique_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 hT)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rcases t u v w a b e (Ne.symm hq.1) (Ne.symm hq.2.1) (Ne.symm hq.2.2) with m | m | m
    · exact ⟨u, by simp, m⟩
    · exact ⟨v, by simp, m⟩
    · exact ⟨w, by simp, m⟩

/-- The whole is uncolourable, and every vertex is needed. -/
theorem Piece.close (h₁ : Piece G₁ o₁) (h₂ : Piece G₂ o₂) :
    (∀ c, Indep (close G₁ o₁ G₂ o₂) c → ¬Hits (close G₁ o₁ G₂ o₂) (fun _ => True) c) ∧
    ∀ q, ∃ c, Indep (close G₁ o₁ G₂ o₂) c ∧ Hits (close G₁ o₁ G₂ o₂) (· ≠ q) c ∧ q ∉ c := by
  obtain ⟨c₁, i₁, t₁⟩ := h₁.colour
  obtain ⟨c₂, i₂, t₂⟩ := h₂.colour
  constructor
  · intro c hi ht
    have a : .inl o₁ ∈ c := h₁.forced (Sum.inl ⁻¹' c) (fun v hv w hw h => hi _ hv _ hw h)
      fun u v w a b e _ _ _ => ht (.inl u) (.inl v) (.inl w) a b e trivial trivial trivial
    have b : .inr o₂ ∈ c := h₂.forced (Sum.inr ⁻¹' c) (fun v hv w hw h => hi _ hv _ hw h)
      fun u v w a b e _ _ _ => ht (.inr u) (.inr v) (.inr w) a b e trivial trivial trivial
    exact hi _ a _ b ⟨rfl, rfl⟩
  · rintro (q | q)
    · obtain ⟨c, i, t, n, m⟩ := h₁.drop' q
      exact ⟨Sum.elim c c₂, close_indep i i₂ fun h => m h.1,
        close_hits (fun u v w a b e hu hv hw => t u v w a b e (fun h => hu (h ▸ rfl)) (fun h => hv (h ▸ rfl))
          (fun h => hw (h ▸ rfl))) fun u v w a b e _ _ _ => t₂ u v w a b e trivial trivial trivial, n⟩
    · obtain ⟨c, i, t, n, m⟩ := h₂.drop' q
      exact ⟨Sum.elim c₁ c, close_indep i₁ i fun h => m h.2,
        close_hits (fun u v w a b e _ _ _ => t₁ u v w a b e trivial trivial trivial)
          fun u v w a b e hu hv hw => t u v w a b e (fun h => hu (h ▸ rfl)) (fun h => hv (h ▸ rfl))
          (fun h => hw (h ▸ rfl)), n⟩

/-! ### Checks on bit sets -/

/-- `c` is a colouring of the graph with neighbour sets `nb` without the vertex `q`. -/
def certOK {n : ℕ} (nb : Fin n → ℕ) (q : Fin n) (c : ℕ) : Bool :=
  !c.testBit q && ((List.finRange n).all fun v => !c.testBit v || nb v &&& c == 0) &&
  (List.finRange n).all fun u => c.testBit u || u == q || (List.finRange n).all fun v =>
    !(nb u).testBit v || c.testBit v || v == q ||
      (nb u &&& nb v) ||| (c ||| 1 <<< q.1) == c ||| 1 <<< q.1

theorem cert_sound {n : ℕ} {nb : Fin n → ℕ} {G : SimpleGraph (Fin n)}
    (hG : ∀ v w, G.Adj v w → (nb v).testBit w = true) {q : Fin n} {c : ℕ} (h : certOK nb q c = true) :
    Indep G {v | c.testBit v = true} ∧ Hits G (· ≠ q) {v | c.testBit v = true} ∧
      q ∉ {v : Fin n | c.testBit v = true} := by
  simp only [certOK, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨fun v hv w hw a => ?_, fun u v w a b e hu hv hw => ?_, by simp [h1]⟩
  · have hv' : c.testBit v = true := hv
    have hw' : c.testBit w = true := hw
    rcases h2 v with h | h
    · rw [hv'] at h; cases h
    · have := congrArg (Nat.testBit · w) h
      simp [hw', hG v w a] at this
  · simp only [Set.mem_ofPred_eq]
    by_contra hn
    simp only [not_or, Bool.not_eq_true] at hn
    obtain ⟨n1, n2, n3⟩ := hn
    rcases h3 u with (h | h) | h
    · rw [n1] at h; cases h
    · exact hu h
    rcases h v with ((h | h) | h) | h
    · rw [hG u v a] at h; cases h
    · rw [n2] at h; cases h
    · exact hv h
    · have := congrArg (Nat.testBit · w) h
      have hqw : ¬(q.1 = w.1) := fun e => hw (Fin.ext e.symm)
      simp only [Nat.testBit_or, Nat.testBit_and, hG u w b, hG v w e, n3, Nat.one_shiftLeft,
        Nat.testBit_two_pow_of_ne hqw] at this
      simp at this

end CriticalFields
