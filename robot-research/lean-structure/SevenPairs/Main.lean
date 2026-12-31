import SevenPairs.Closure

/-!
# Recovering the other rays from a set that meets every base: main theorems (math-model 059)

Two hypotheses rest on computer searches, and are written where they are used: `ForcedZeroRule` (051e: forcing a ray to 0 takes at
least twenty rays) and `NoPlacement` (section 3 of the text: no fifteen patterns on at most sixteen rays).  The list of the 34,998
graphs of section 2 is not needed: `three_graphs` (Graphs) is proved in the kernel.

More statements, in the files named: `piece_independent`, `piece_normal`, `piece_pattern`, `not_fourteen`, `piece_sixteen` (Seven: for any set `S`
that meets every base such that each other ray is at a right angle to at most one of its rays), `exists_order` (Closure).
-/

open scoped InnerProductSpace
open TriangleRules OneCut LinearRelations CosineField

namespace SevenPairs

variable {V : Type} [Fintype V] {x : V → E}

/-! ### The theorem -/

/-- **The theorem.**  A ray-critical system of at most thirty rays, `Y` a set of rays that meets every base.  Taking common
perpendiculars from `Y` reaches all rays, or the rays that are not reached form one connected component of at least sixteen
rays (an even number). -/
theorem recover (hR : ForcedZeroRule) (hN : NoPlacement) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) {Y : Set V}
    (hY : MeetsBases x Y) : reached x Y = Set.univ ∨ (((orthGraph x).induce (reached x Y)ᶜ).Connected ∧
      16 ≤ (reached x Y)ᶜ.ncard ∧ Even (reached x Y)ᶜ.ncard) := by
  have hM := reached_meets hY
  have hO : OneInside x (reached x Y) := reached_oneInside
  by_cases h : reached x Y = Set.univ
  · exact Or.inl h
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem _).1 h
  have pre := one_component hR hx hM hO hn
  have p : Piece x (reached x Y) (reached x Y)ᶜ := ⟨fun _ h => h, ⟨v, hv⟩, fun _ _ _ h _ => h⟩
  have : Nonempty ↥(reached x Y)ᶜ := ⟨⟨v, hv⟩⟩
  exact Or.inr ⟨⟨pre⟩, piece_sixteen hR hN hx hM hO p hn, (piece_ten hx hM hO p).2⟩

/-- **At most fifteen rays missing**: the process reaches everything. -/
theorem recover_fifteen (hR : ForcedZeroRule) (hN : NoPlacement) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) {Y : Set V}
    (hY : MeetsBases x Y) (hc : Fintype.card V ≤ Y.ncard + 15) : reached x Y = Set.univ :=
  Set.eq_univ_of_forall (nothing_outside_fifteen hR hN hx (reached_meets hY) reached_oneInside hn
    (hc.trans (Nat.add_le_add_right (Set.ncard_le_ncard subset_reached (Set.toFinite _)) 15)))

/-- **Any fifteen rays without a whole base are recovered in order**: `L` lists them (the last one first), each at a right angle to two
rays that are not among the fifteen or were recovered before. -/
theorem any_fifteen (hR : ForcedZeroRule) (hN : NoPlacement) (hx : RayCritical x) (hn : Fintype.card V ≤ 30) {F : Set V}
    (hF : F.ncard ≤ 15) (hB : ∀ a b c, (orthGraph x).Adj a b → (orthGraph x).Adj a c → (orthGraph x).Adj b c → ¬(a ∈ F ∧ b ∈ F ∧ c ∈ F)) :
    ∃ L, Order x Fᶜ L ∧ ∀ v, v ∈ L ↔ v ∈ F := by
  have h4 := Set.ncard_add_ncard_compl F (Set.toFinite _) (Set.toFinite _)
  rw [Nat.card_eq_fintype_card] at h4
  obtain ⟨L, h1, h2⟩ := exists_order (x := x) (Y := Fᶜ)
  refine ⟨L, h1, fun v => ?_⟩
  rw [h2, recover_fifteen hR hN hx hn (meets_compl hB) (by omega)]
  simp

/-! ### Any number of rays, no search -/

/-- **Without any search and for any number of rays** (not in the text): the rays that are not reached are none, or at least ten in every
component; so any nine rays without a whole base are recovered in order. -/
theorem any_nine (hx : RayCritical x) {F : Set V} (hF : F.ncard ≤ 9)
    (hB : ∀ a b c, (orthGraph x).Adj a b → (orthGraph x).Adj a c → (orthGraph x).Adj b c → ¬(a ∈ F ∧ b ∈ F ∧ c ∈ F)) :
    ∃ L, Order x Fᶜ L ∧ ∀ v, v ∈ L ↔ v ∈ F := by
  obtain ⟨L, h1, h2⟩ := exists_order (x := x) (Y := Fᶜ)
  refine ⟨L, h1, fun v => ?_⟩
  rw [h2]
  have : v ∈ reached x Fᶜ := by
    by_contra hv
    have p := piece_component (x := x) hv
    have h10 := (piece_ten hx (reached_meets (meets_compl hB)) reached_oneInside p).1
    have := Set.ncard_le_ncard (show component x (reached x Fᶜ) v ⊆ F from fun w hw => by
      by_contra h'; exact p.sub w hw (subset_reached h')) (Set.toFinite _)
    omega
  simp [this]

/-! ### Section 2: exactly seven pairs -/

/-- Pairs of terminals that are in contact but not allowed: the graph `L` of the text. -/
def forbiddenPairs (P : Pattern) : List (ℕ × ℕ) :=
  ((List.range P.n).flatMap fun i => ((List.range P.n).filter fun j => Nat.blt i j).map fun j => (i, j)).filter fun p =>
    bit (P.C.getD p.1 0) p.2 && !bit (P.A.getD p.1 0) p.2

/-- The degree of `i` in `L`. -/
def forbiddenDegree (P : Pattern) (i : ℕ) : ℕ :=
  ((List.range P.n).filter fun j => bit (P.C.getD i 0) j && !bit (P.A.getD i 0) j).length

/-- Labels reached from the set `s` of labels in `k` steps in `L`. -/
def spread (P : Pattern) : ℕ → List ℕ → List ℕ
  | 0, s => s
  | k + 1, s => spread P k ((List.range P.n).filter fun j => s.any fun i => Nat.beq i j || (bit (P.C.getD i 0) j && !bit (P.A.getD i 0) j))

/-- **The table of the text**: one pattern on 5 terminals with 9 pairs in `L`; three on 6 with 9, 11, 12; eleven on 7 with 7, 9, 10, 10, 11, 11,
12, 12, 12, 13, 15; in each every terminal is in at least two of the pairs, and `L` is connected. -/
theorem table : (patterns.map fun P => (P.n, (forbiddenPairs P).length)) =
      [(5, 9), (6, 9), (6, 11), (6, 12), (7, 7), (7, 9), (7, 10), (7, 10), (7, 11), (7, 11), (7, 12), (7, 12), (7, 12), (7, 13), (7, 15)] ∧
    (∀ P ∈ patterns, ∀ i < P.n, 2 ≤ forbiddenDegree P i) ∧ ∀ P ∈ patterns, spread P 6 [0] = List.range P.n := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **At least seven pairs that cannot both be 1.**  Exactly fourteen rays in a component outside `S`, at most 33 rays in all.  Among the other
rays there are five to seven terminals and at least seven pairs of them that are *not* at a right angle and yet are never both 1 in a
colouring of these other rays. -/
theorem seven_forbidden (hR : ForcedZeroRule) (hx : RayCritical x) {S C : Set V} (hM : MeetsBases x S) (hO : OneInside x S)
    (hC : Piece x S C) (h14 : C.ncard = 14) (hn : Fintype.card V ≤ 33) :
    ∃ n, 5 ≤ n ∧ n ≤ 7 ∧ ∃ τ : Fin n → {v // v ∉ C}, Function.Injective τ ∧ ∃ F : Finset (Fin n × Fin n), 7 ≤ F.card ∧
      ∀ p ∈ F, p.1 < p.2 ∧ ¬BowTies.Orth (others x C) (τ p.1) (τ p.2) ∧
        ¬∃ c, BowTies.IsColouring (others x C) Set.univ c ∧ τ p.1 ∈ c ∧ τ p.2 ∈ c := by
  obtain ⟨P, hP, τ, h1, h2, h3⟩ := piece_pattern hR hx hM hO hC h14 hn
  have num : ∀ P ∈ patterns, 5 ≤ P.n ∧ P.n ≤ 7 ∧
      7 ≤ (Finset.univ.filter fun p : Fin P.n × Fin P.n => Nat.blt p.1 p.2 && bit (P.C.getD p.1 0) p.2 && !bit (P.A.getD p.1 0) p.2).card := by
    decide +kernel
  obtain ⟨n5, n7, n9⟩ := num P hP
  refine ⟨P.n, n5, n7, τ, h1, _, n9, fun p hp => ?_⟩
  simp only [Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, blt_iff, bit_eq] at hp
  obtain ⟨-, ⟨lt, hc⟩, ha⟩ := hp
  have ne : p.1 ≠ p.2 := fun e => by rw [e] at lt; exact lt_irrefl _ lt
  exact ⟨lt, h2 _ _ ne hc, fun h => ha (h3 _ _ ne h)⟩

/-! ### The improvement of 049h -/

section
variable {K : Subfield ℝ} {b : Module.Basis (Fin 3) ℝ E}

/-- **Known rays.**  At most thirty rays, `x` ray-critical, `K`-rays for a basis with inner products in `K`, and the `K`-rays meet every base.
The other rays are none, or one component of at least sixteen; if at most fifteen rays are not `K`-rays, all are. -/
theorem known (hR : ForcedZeroRule) (hN : NoPlacement) (hx : RayCritical x) (hG : GramIn K b) (hM : MeetsBases x (kRays K b x))
    (hn : Fintype.card V ≤ 30) :
    (∀ v, ¬IsKRay K b (x v) → 16 ≤ (component x (kRays K b x) v).ncard) ∧
    ((orthGraph x).induce (kRays K b x)ᶜ).Preconnected ∧
    (Fintype.card V ≤ (kRays K b x).ncard + 15 → ∀ v, IsKRay K b (x v)) := by
  have hO := oneInside_kRays hG hx.ks
  exact ⟨fun v hv => piece_sixteen hR hN hx hM hO (piece_component (S := kRays K b x) hv) hn, one_component hR hx hM hO hn,
    fun h v => nothing_outside_fifteen hR hN hx hM hO hn h v⟩

/-- **Squared cosines.**  A smallest system of at most thirty rays; `Y` contains a base with a ray in each of its planes and an interior ray, and
meets every base; at most fifteen rays are outside `Y`.  Then all squared cosines lie in the field of those within `Y`. -/
theorem cosines_fifteen (hR : ForcedZeroRule) (hN : NoPlacement) (hx : IsSmallestKS x) {Y : Set V} (f : Frame x Y) (hY : MeetsBases x Y)
    (hn : Fintype.card V ≤ 30) (hc : Fintype.card V ≤ Y.ncard + 15) : cosField x = partField x Y := by
  obtain ⟨β, hG, hk, e⟩ := frame_coords hx.ks.ne_zero f
  rw [← e]
  refine allField_known ((known hR hN (rayCritical_of_smallest hx) hG (meets_mono hY hk) hn).2.2 (hc.trans ?_))
  exact Nat.add_le_add_right (Set.ncard_le_ncard hk (Set.toFinite _)) 15

end

end SevenPairs
