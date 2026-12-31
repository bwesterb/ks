import NineCover.Count

/-!
# The hand argument: from the rays to a form

`Blocks.form`: nine bases that forbid `X` give a form, with all rays at a right angle to `X` as terminals.  Any number of rays and of terminals.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open Exchange HeightSupports
open Cutting hiding bases mem_bases
open TwoThreefold (bases NoSquare)
open ActiveProblem (Mates times Choice retained lift Heights)
open ActiveProblem.Names (Blocked exists_minimal)
open TwoSidedRepairs (Blocker Lacks Side exceptional kept table)

set_option linter.unusedSectionVars false

namespace NineCover

variable {Y : Type} [Fintype Y] {y : Y → E} {X : E} {F : SimpleGraph Y}

/-- All extra pairs between variables. -/
def extras (y : Y → E) (X : E) : SimpleGraph Y where
  Adj a b := (orthGraph y).Adj a b ∧ ⟪X, y a⟫_ℝ ≠ 0 ∧ ⟪X, y b⟫_ℝ ≠ 0 ∧ ¬Mates (bases (orthGraph y)) a b
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2.1, h.2.1, fun ⟨n, t, ht, h1, h2⟩ => h.2.2.2 ⟨n.symm, t, ht, h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

local notation "𝔹" => bases (orthGraph y)
local notation "ℙ" => flat y X

theorem not_flat {a : Y} : a ∉ ℙ ↔ ⟪X, y a⟫_ℝ ≠ 0 := by rw [mem_flat]

theorem flat_some {a : Y} (h : a ∈ ℙ) : ⟪pt y X none, pt y X (some a)⟫_ℝ = 0 := (mem_flat (y := y) (X := X)).1 h

theorem act_some {a : Y} (h : a ∉ ℙ) : ⟪pt y X none, pt y X (some a)⟫_ℝ ≠ 0 := (not_flat (y := y) (X := X)).1 h

/-- Every retained pair is a right angle. -/
theorem ret_adj (hF : F ≤ extras y X) : retained 𝔹 ℙ F ≤ orthGraph (pt y X) := by
  rintro (_ | a) (_ | b) h
  · exact h.elim
  · exact ⟨by simp, flat_some h⟩
  · exact ⟨by simp, by rw [real_inner_comm]; exact flat_some h⟩
  · have k : (orthGraph y).Adj a b := h.elim mates_adj fun h => (hF h).1
    exact ⟨fun e => k.ne (Option.some.inj e), k.2⟩

theorem ret_retained (hF : F ≤ extras y X) : TwoSidedRepairs.Retained (pt y X) (retained 𝔹 ℙ F).Adj :=
  ⟨fun _ _ h => h.symm, fun _ _ h => (ret_adj hF h).2⟩

namespace Blocks
variable (S : Blocks y X)
include S

/-- "This problem is impossible." -/
theorem blocked : Blocked 𝔹 ℙ (extras y X) := by
  intro c ⟨h1, h2⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨t, ht, h⟩ := S.blocks c (fun a ha => not_flat.1 (h1 a ha)) fun a ha b hb k => by
    by_cases m : Mates 𝔹 a b
    · obtain ⟨n, t, ht, t1, t2⟩ := m
      exact n ((h2 t ht).unique ⟨t1, ha⟩ ⟨t2, hb⟩)
    · exact hcon a ha b hb ⟨k, not_flat.1 (h1 a ha), not_flat.1 (h1 b hb), m⟩
  obtain ⟨a, ⟨a1, a2⟩, -⟩ := h2 t ht
  exact h a a1 a2

theorem realises (hF : F ≤ extras y X) :
    Realises (retained 𝔹 ℙ F) {p | ¬(retained 𝔹 ℙ F).Adj none p} (lift 𝔹) (pt y X) X where
  rays := S.with_pole
  pole := S.pole
  bases t ht := (S.up_base t ht).1
  pairs _ _ h := (ret_adj hF h).2
  active _ h h' := h (ret_adj hF h').2

/-- With the retained pairs alone the bases forbid `X`. -/
theorem forbids (h1 : Blocked 𝔹 ℙ F) : TwoSidedRepairs.Forbids (retained 𝔹 ℙ F).Adj (up y) none := by
  intro c h0 hc
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, b, hb, h⟩ := h1 {a | some a ∈ c} ⟨fun a ha h => hc none h0 (some a) ha (by simp) h, fun t ht => by
    obtain ⟨p, p1, p2⟩ := hcon _ (mem_up.2 ⟨t, mem_bases'.1 ht, rfl⟩)
    obtain ⟨a, a1, rfl⟩ := Finset.mem_map.1 p1
    refine ⟨a, ⟨a1, p2⟩, fun b hb => ?_⟩
    by_contra n
    exact hc (some b) hb.2 (some a) p2 (fun e => n (Option.some.inj e)) (Or.inl ⟨n, t, ht, hb.1, a1⟩)⟩
  exact hc _ ha _ hb (fun e => h.ne (Option.some.inj e)) (Or.inr h)

/-- A blocker of a slot is one of the rays that `degAt` counts. -/
theorem blocker_mem {t : Finset Y} {a : Y} (hat : a ∈ t) {q : Option Y}
    (h : Blocker (pt y X) none (retained 𝔹 ℙ F).Adj (up y) (t.map Function.Embedding.some) (some a) q) :
    ∃ b, q = some b ∧ ((b ∉ ℙ ∧ b ∉ t ∧ Mates 𝔹 a b ∧ 2 ≤ times 𝔹 b) ∨ F.Adj a b) := by
  obtain ⟨h1, h2, B', hB, d, hq⟩ := h
  obtain ⟨s, hs, rfl⟩ := mem_up.1 hB
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hq
  refine ⟨b, rfl, h2.imp (fun m => ?_) id⟩
  have nb : b ∉ t := fun h => Finset.disjoint_left.1 d (some_mem.2 h) (some_mem.2 hb)
  have na : a ∉ s := fun h => Finset.disjoint_left.1 d (some_mem.2 hat) (some_mem.2 h)
  refine ⟨not_flat.2 h1, nb, m, ?_⟩
  obtain ⟨n, r, hr, r1, r2⟩ := m
  exact Finset.one_lt_card.2 ⟨s, Finset.mem_filter.2 ⟨mem_bases'.2 hs, hb⟩, r, Finset.mem_filter.2 ⟨hr, r2⟩, fun e => na (e ▸ r1)⟩

theorem blocker_pos (hF : F ≤ extras y X) (h1 : Blocked 𝔹 ℙ F) {t : Finset Y} (ht : t ∈ 𝔹) {a : Y} (hat : a ∈ t) (ha : a ∉ ℙ) : 1 ≤ degAt 𝔹 ℙ F t a := by
  obtain ⟨q, hq⟩ := TwoSidedRepairs.exists_blocker S.with_pole S.up_base (ret_retained hF) (S.forbids h1) S.up_card (mem_up.2 ⟨t, mem_bases'.1 ht, rfl⟩)
    (some_mem.2 hat) (act_some ha)
  obtain ⟨b, -, h | h⟩ := S.blocker_mem hat hq
  · exact le_add_right (Finset.card_pos.2 ⟨b, by simpa using h⟩)
  · exact le_add_left (Finset.card_pos.2 ⟨b, by simpa using h⟩)

/-- **A low pair context is exceptional** in the sense of 056ae: with at most one blocker some side has none. -/
theorem low_exceptional : (lowOf 𝔹 ℙ F).map ⟨Finset.map Function.Embedding.some, Finset.map_injective _⟩ ⊆
    exceptional (pt y X) none (up y) (Blocker (pt y X) none (retained 𝔹 ℙ F).Adj (up y)) := by
  intro t' ht'
  obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 ht'
  obtain ⟨h1, a, hat, ha, hd⟩ := Finset.mem_filter.1 ht
  obtain ⟨tB, p, hp, pP⟩ := Finset.mem_filter.1 h1
  refine Finset.mem_filter.2 ⟨by rw [pairs_up]; exact Finset.mem_map_of_mem _ h1, some a, some_mem.2 hat, act_some ha, ?_⟩
  -- all blockers are the same ray
  have one : ∀ q q', Blocker (pt y X) none (retained 𝔹 ℙ F).Adj (up y) (t.map Function.Embedding.some) (some a) q →
      Blocker (pt y X) none (retained 𝔹 ℙ F).Adj (up y) (t.map Function.Embedding.some) (some a) q' → q = q' := by
    intro q q' h h'
    obtain ⟨b, rfl, k⟩ := S.blocker_mem hat h
    obtain ⟨b', rfl, k'⟩ := S.blocker_mem hat h'
    congr 1
    by_contra n
    have hU := (Finset.card_union_le (Finset.univ.filter fun b => b ∉ ℙ ∧ b ∉ t ∧ Mates 𝔹 a b ∧ 2 ≤ times 𝔹 b) (Finset.univ.filter fun b => F.Adj a b)).trans hd
    exact n (Finset.card_le_one.1 hU b (by simpa using k) b' (by simpa using k'))
  by_cases hq : ∃ q, Blocker (pt y X) none (retained 𝔹 ℙ F).Adj (up y) (t.map Function.Embedding.some) (some a) q ∧ Side (pt y X) none (some p) true q
  · obtain ⟨q, k1, k2⟩ := hq
    refine ⟨false, some p, some_mem.2 hp, flat_some pP, fun q' h' h2 => ?_⟩
    rw [one q' q h' k1] at h2
    simp only [Side, ite_true, Bool.false_eq_true, ite_false] at k2 h2
    linarith
  · push Not at hq
    exact ⟨true, some p, some_mem.2 hp, flat_some pP, hq⟩

/-- **The retained contacts fit into the budget.** -/
theorem kept_le_budget (hF : F ≤ extras y X) : 2 * ((kept (pt y X) none (retained 𝔹 ℙ F).Adj (up y)).card : ℤ) ≤ budget2 𝔹 ℙ F := by
  refine le_trans ?_ (contacts_le_budget (P := ℙ) S.sqY (fun a b h => ⟨not_flat.2 (hF h).2.1, not_flat.2 (hF h).2.2.1, (hF h).1, (hF h).2.2.2⟩) S.nine)
  have symm : ∀ {a b}, Contacts 𝔹 ℙ F a b → Contacts 𝔹 ℙ F b a := fun h => ⟨h.2.1, h.1, h.2.2.imp SimpleGraph.Adj.symm
    fun ⟨⟨n, t, ht, h1, h2⟩, r1, r2⟩ => ⟨⟨n.symm, t, ht, h2, h1⟩, r2, r1⟩⟩
  let Q : SimpleGraph Y := ⟨Contacts 𝔹 ℙ F, ⟨fun _ _ => symm⟩, ⟨fun a h => h.2.2.elim (fun h => h.ne rfl) fun h => h.1.1 rfl⟩⟩
  have e : (Finset.univ.filter fun p : Y × Y => Contacts 𝔹 ℙ F p.1 p.2).card = 2 * Q.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1; ext b
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [e]
  have : (kept (pt y X) none (retained 𝔹 ℙ F).Adj (up y)).card ≤ Q.edgeFinset.card := by
    rw [← Finset.card_map ⟨Sym2.map (Option.some : Y → Option Y), Sym2.map.injective (Option.some_injective _)⟩]
    refine Finset.card_le_card fun s hs => ?_
    induction s using Sym2.ind with | _ p q => ?_
    obtain ⟨⟨A, hA, B', hB, c⟩, h⟩ := (TwoSidedRepairs.mem_kept (ret_retained hF)).1 hs
    obtain ⟨A, h1, rfl⟩ := mem_up.1 hA
    obtain ⟨B', h2, rfl⟩ := mem_up.1 hB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 c.memA
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 c.memB
    refine Finset.mem_map.2 ⟨s(a, b), ?_, rfl⟩
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    refine ⟨not_flat.2 c.actA, not_flat.2 c.actB, (Or.symm h).imp id fun m => ⟨m, ?_⟩⟩
    have na : a ∉ B' := fun h => Finset.disjoint_left.1 c.disj c.memA (some_mem.2 h)
    have nb : b ∉ A := fun h => Finset.disjoint_left.1 c.disj (some_mem.2 h) c.memB
    obtain ⟨n, r, hr, r1, r2⟩ := m
    exact ⟨Finset.one_lt_card.2 ⟨A, Finset.mem_filter.2 ⟨mem_bases'.2 h1, ha⟩, r, Finset.mem_filter.2 ⟨hr, r1⟩, fun e => nb (e ▸ r2)⟩,
      Finset.one_lt_card.2 ⟨B', Finset.mem_filter.2 ⟨mem_bases'.2 h2, hb⟩, r, Finset.mem_filter.2 ⟨hr, r2⟩, fun e => na (e ▸ r1)⟩⟩
  exact_mod_cast Nat.mul_le_mul_left 2 this

/-- **An arrow goes to a lower ray**: `b` at a right angle to the mate `a'` of `a`, in the vertical plane of `a`, `a'`. -/
theorem arrow_lower (hF : F ≤ extras y X) {a b : Y} (h : Arrow 𝔹 ℙ F a b) : ThreeSquares.cosSq X (y b) < ThreeSquares.cosSq X (y a) := by
  obtain ⟨n, ha, -, -, t, ht, hat, a', ha't, ha', na, hab⟩ := h
  obtain ⟨tB, p, hp, pP⟩ := Finset.mem_filter.1 ht
  have hab : (orthGraph y).Adj a' b := by have k := ret_adj hF hab; exact ⟨fun e => k.ne (congrArg _ e), k.2⟩
  have npa : p ≠ a := by rintro rfl; exact ha pP
  have npa' : p ≠ a' := by rintro rfl; exact ha' pP
  have o1 := adj_in tB ha't hp npa'.symm
  have ne := S.rays.ne_zero
  have pX : ⟪y p, X⟫_ℝ = 0 := by rw [real_inner_comm]; exact mem_flat.1 pP
  have r := path_rule (ne b) (ne a') (ne p) S.pole hab.symm.2 o1.2 pX
  have s := base_sum S.pole (ne a) (ne a') (ne p) (adj_in tB hat ha't na.symm).2 (adj_in tB hat hp npa.symm).2 o1.2
  rw [(cosSq_eq_zero S.pole (ne p)).2 (mem_flat.1 pP), add_zero] at s
  have c0 : 0 < ThreeSquares.cosSq X (y a) := lt_of_le_of_ne (cosSq_nonneg' _ _) fun e => not_flat.1 ha ((cosSq_eq_zero S.pole (ne a)).1 e.symm)
  have c1 : 0 < ThreeSquares.cosSq (y b) (y p) := lt_of_le_of_ne (cosSq_nonneg' _ _) fun e => by
    have o := (cosSq_eq_zero (ne b) (ne p)).1 e.symm
    have nbp : b ≠ p := by rintro rfl; exact ne _ (inner_self_eq_zero.1 o)
    have hbt := in_of_two S.sqY tB hp ha't npa' ⟨nbp, o⟩ hab.symm
    have := mem_bases'.1 tB
    have sub : ({a, a', p, b} : Finset Y) ⊆ t := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have k := Finset.card_le_card sub
    rw [this.card_eq, Finset.card_insert_of_notMem (by simp [na.symm, npa.symm, n]), Finset.card_insert_of_notMem (by simp [npa'.symm, hab.ne]),
      Finset.card_insert_of_notMem (by simpa using nbp.symm), Finset.card_singleton] at k
    omega
  rw [cosSq_symm (y a') X] at r
  rw [cosSq_symm X (y b), r]
  have : 1 - ThreeSquares.cosSq X (y a') = ThreeSquares.cosSq X (y a) := by linarith
  rw [this]
  nlinarith

/-- **Sections 1 of 056bj and 056bm, by hand**: nine bases that forbid `X` give a form, whose terminals are all rays at a right angle to `X`. -/
theorem form : ∃ F : SimpleGraph Y, F ≤ extras y X ∧ Form 𝔹 ℙ F := by
  obtain ⟨F, hF, h1, h2⟩ := exists_minimal S.blocked
  refine ⟨F, hF, ?_⟩
  have R := S.realises hF
  have low := S.low_exceptional (F := F)
  have lc : ((lowOf 𝔹 ℙ F).map ⟨Finset.map Function.Embedding.some, Finset.map_injective _⟩ : Finset (Finset (Option Y))).card = (lowOf 𝔹 ℙ F).card := Finset.card_map _
  have two : (lowOf 𝔹 ℙ F).card ≤ 2 := by
    rw [← lc]
    exact (Finset.card_le_card low).trans (TwoSidedRepairs.exceptional_le_two S.with_pole S.up_base (ret_retained hF) (S.forbids h1) S.up_card)
  have apart : ∀ {a b}, a ∈ ℙ → b ∈ ℙ → ¬(retained 𝔹 ℙ F).Adj (some a) (some b) := by
    rintro a b ha hb (⟨n, t, ht, t1, t2⟩ | h)
    · exact n (S.one_flat (mem_bases'.1 ht) t1 t2 (mem_flat.1 ha) (mem_flat.1 hb))
    · exact (hF h).2.1 (mem_flat.1 ha)
  exact {
    nine := S.nine
    three := fun t ht => (mem_bases'.1 ht).card_eq
    cover := S.covered
    one_terminal := fun t ht p hp q hq h h' => S.one_flat (mem_bases'.1 ht) hp hq (mem_flat.1 h) (mem_flat.1 h')
    group := fun p hp => S.group hp
    ends := fun a b h => ⟨not_flat.2 (hF h).2.1, not_flat.2 (hF h).2.2.1, (hF h).2.2.2⟩
    triangle := by
      rintro (_ | a) (_ | b) (_ | c) h3 h4 h5
      · exact h3.elim
      · exact h3.elim
      · exact h4.elim
      · exact absurd h5 (apart h3 h4)
      · exact h5.elim
      · exact absurd h4 (apart h3 h5)
      · exact absurd h3 (apart h4 h5)
      · have k : ∀ {a b}, (retained 𝔹 ℙ F).Adj (some a) (some b) → (orthGraph y).Adj a b := fun h => h.elim mates_adj fun h => (hF h).1
        have := Finset.mem_map_of_mem (⟨Finset.map Function.Embedding.some, Finset.map_injective _⟩ : Finset Y ↪ Finset (Option Y))
          (TwoThreefold.triangle (k h3) (k h4) (k h5))
        simpa [lift, Finset.map_insert] using this
    square := fun a b c d n m h3 h4 h5 h6 => S.sq a b c d n m (ret_adj hF h3) (ret_adj hF h4) (ret_adj hF h5) (ret_adj hF h6)
    blocked := h1
    minimal := h2
    eight := fun T hT h8 => by
      obtain ⟨c, ⟨c1, c2⟩, c3⟩ := can_meet R (G := lift T) (Finset.map_subset_map.2 hT) (by unfold lift; rwa [Finset.card_map])
      refine ⟨{a | some a ∈ c}, fun a ha h => c1 (a := some a) ha h, fun a ha b hb => not_or.1 (c2 (some a) ha (some b) hb), fun t ht => ?_⟩
      obtain ⟨q, q1, q2⟩ := c3 _ (Finset.mem_map_of_mem _ ht)
      obtain ⟨a, a1, rfl⟩ := Finset.mem_map.1 q1
      exact ⟨a, a1, q2⟩
    acyclic := fun a h => by
      have : ∀ {a b}, Relation.TransGen (Arrow 𝔹 ℙ F) a b → ThreeSquares.cosSq X (y b) < ThreeSquares.cosSq X (y a) := fun h => by
        induction h with
        | single h => exact S.arrow_lower hF h
        | tail _ h ih => exact (S.arrow_lower hF h).trans ih
      exact lt_irrefl _ (this h)
    blocker := fun t ht a hat ha => S.blocker_pos hF h1 ht hat ha
    low_two := two
    low_price := fun _ => by
      have k := (TwoSidedRepairs.table_le_kept S.with_pole S.up_base (ret_retained hF) (S.forbids h1) S.up_card low (by rw [lc]; omega)).1
      rw [lc, pairs_card] at k
      have k' : (table (pairsOf 𝔹 ℙ).card (lowOf 𝔹 ℙ F).card : ℤ) ≤ (kept (pt y X) none (retained 𝔹 ℙ F).Adj (up y)).card := by exact_mod_cast k
      linarith [S.kept_le_budget hF]
    numbers := ⟨fun t => ThreeSquares.cosSq (pt y X t.1) (pt y X t.2), solution_of _ S.with_pole.ne_zero fun p q h => (ret_adj hF h).2,
      fun p q h => (cosSq_eq_zero (S.with_pole.ne_zero _) (S.with_pole.ne_zero _)).2 (ret_adj hF h).2, fun _ _ => cosSq_symm _ _, fun p => support_interval R p⟩ }

/-- The number of pair contexts: at least one for each horizontal ray, and exactly the sum of their multiplicities. -/
theorem pairs_sum : (pairsOf 𝔹 ℙ).card = ∑ p ∈ ℙ, times 𝔹 p := by
  have e : pairsOf 𝔹 ℙ = (ℙ : Finset Y).biUnion fun p => (𝔹).filter fun t => p ∈ t := by
    ext t; unfold pairsOf; simp only [Finset.mem_filter, Finset.mem_biUnion]; exact ⟨fun ⟨h, p, h1, h2⟩ => ⟨p, h2, h, h1⟩, fun ⟨p, h2, h, h1⟩ => ⟨h, p, h1, h2⟩⟩
  rw [e, Finset.card_biUnion fun p hp q hq n => Finset.disjoint_left.2 fun t h h' => n ?_]
  · rfl
  · obtain ⟨tB, h1⟩ := Finset.mem_filter.1 h
    exact S.one_flat (mem_bases'.1 tB) h1 (Finset.mem_filter.1 h').2 (mem_flat.1 hp) (mem_flat.1 hq)

theorem flat_le_pairs : (ℙ).card ≤ (pairsOf 𝔹 ℙ).card := by
  rw [S.pairs_sum, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨t, ht, h⟩ := S.covered p
  exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, h⟩⟩

end Blocks
end NineCover
