import ParityBlocks.Boundary
import ParityBlocks.Prism

/-!
# Colourings, and those of the prism

READ THIS.  `colourings_eq`: if the right angles are given by a table, the colourings are exactly those that branching over the bases finds.  `prismColourings`: the numbers in 057zzaz, section 5.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (RealRays)
open EvenBases (mult used)

namespace ParityBlocks

/-- **Branching**: for each base without a 1 choose a ray that is at no right angle to the 1s. -/
def branch {n : ℕ} (adj : Fin n → Fin n → Bool) : List (List (Fin n)) → List (Fin n) → List (List (Fin n))
  | [], acc => [acc]
  | t :: ts, acc => if t.any fun v => acc.contains v then branch adj ts acc else t.flatMap fun v => if acc.all fun w => !adj v w then branch adj ts (v :: acc) else []

/-- What is computed about a table of right angles `adj` and a list of bases. -/
structure Table {n : ℕ} (l : List (List (Fin n))) (adj : Fin n → Fin n → Bool) : Prop where
  tri : ∀ a b c, adj a b = true → adj a c = true → adj b c = true → ∃ t ∈ l, a ∈ t ∧ b ∈ t ∧ c ∈ t
  good : ∀ t ∈ l, t.toFinset.card = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a ≠ b → adj a b = true
  cover : ∀ v, ∃ t ∈ l, v ∈ t

theorem mem_fam {n : ℕ} {l : List (List (Fin n))} {t : Finset (Fin n)} : t ∈ fam l ↔ ∃ s ∈ l, s.toFinset = t := by simp [fam]

section
variable {n : ℕ} {l : List (List (Fin n))} {adj : Fin n → Fin n → Bool} {x : Fin n → E}

/-- **The bases** are the listed ones. -/
theorem clique_iff (h : Table l adj) (A : ∀ v w, (orthGraph x).Adj v w ↔ adj v w = true) (t : Finset (Fin n)) : (orthGraph x).IsNClique 3 t ↔ t ∈ fam l := by
  rw [mem_fam]
  constructor
  · intro c
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := SimpleGraph.is3Clique_iff.1 c
    obtain ⟨s, hs, h1, h2, h3⟩ := h.tri a b d ((A _ _).1 ab) ((A _ _).1 ad) ((A _ _).1 bd)
    refine ⟨s, hs, (eq_of_subset_of_card_le ?_ (by rw [(h.good s hs).1, c.card_eq])).symm⟩
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simpa
  · rintro ⟨s, hs, rfl⟩
    exact ⟨fun a ha b hb ab => (A _ _).2 ((h.good s hs).2 a (by simpa using ha) b (by simpa using hb) ab), (h.good s hs).1⟩

theorem branch_all {S : Finset (Fin n)} (i : ∀ v ∈ S, ∀ w ∈ S, adj v w = false) : ∀ (ts : List (List (Fin n))) (acc : List (Fin n)), (∀ v ∈ acc, v ∈ S) → (∀ t ∈ ts, ∃ v ∈ S, v ∈ t) →
    ∃ s ∈ branch adj ts acc, (∀ v ∈ s, v ∈ S) ∧ (∀ v ∈ acc, v ∈ s) ∧ ∀ t ∈ ts, ∃ v ∈ s, v ∈ t
  | [], acc, ha, _ => ⟨acc, by simp [branch], ha, fun _ h => h, by simp⟩
  | t :: ts, acc, ha, ht => by
    rw [branch]
    split_ifs with c
    · obtain ⟨s, h1, h2, h3, h4⟩ := branch_all i ts acc ha fun t' h' => ht t' (List.mem_cons_of_mem _ h')
      refine ⟨s, h1, h2, h3, fun t' h' => ?_⟩
      rcases List.mem_cons.1 h' with rfl | h'
      · obtain ⟨v, v1, v2⟩ := List.any_eq_true.1 c
        exact ⟨v, h3 v (by simpa using v2), v1⟩
      · exact h4 t' h'
    · obtain ⟨v, vS, vt⟩ := ht t List.mem_cons_self
      obtain ⟨s, h1, h2, h3, h4⟩ := branch_all i ts (v :: acc) (fun w hw => by rcases List.mem_cons.1 hw with rfl | hw; exacts [vS, ha w hw]) fun t' h' => ht t' (List.mem_cons_of_mem _ h')
      refine ⟨s, List.mem_flatMap.2 ⟨v, vt, ?_⟩, h2, fun w hw => h3 w (List.mem_cons_of_mem _ hw), fun t' h' => ?_⟩
      · rw [ite_eq_left]
        · exact h1
        · exact List.all_eq_true.2 fun w hw => by rw [i v vS w (ha w hw)]; rfl
      · rcases List.mem_cons.1 h' with rfl | h'
        · exact ⟨v, h3 v List.mem_cons_self, vt⟩
        · exact h4 t' h'

/-- All results of the branching, as sets. -/
def found (l : List (List (Fin n))) (adj : Fin n → Fin n → Bool) : Finset (Finset (Fin n)) := ((branch adj l []).map List.toFinset).toFinset

/-- **The colourings are the results of the branching.** -/
theorem colourings_eq (h : Table l adj) (A : ∀ v w, (orthGraph x).Adj v w ↔ adj v w = true)
    (ok : ∀ s ∈ branch adj l [], (∀ t ∈ l, (s.toFinset ∩ t.toFinset).card = 1) ∧ ∀ v ∈ s, ∀ w ∈ s, adj v w = false) : colourings x = ↑(found l adj) := by
  ext S
  rw [mem_coe, found, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    have i : ∀ v ∈ S, ∀ w ∈ S, adj v w = false := fun v hv w hw => Bool.eq_false_iff.2 fun k => h2 v hv w hw ((A v w).2 k)
    have one : ∀ t ∈ l, (S ∩ t.toFinset).card = 1 := fun t ht => h1 _ ((clique_iff h A _).2 (mem_fam.2 ⟨t, ht, rfl⟩))
    obtain ⟨s, s1, s2, -, s4⟩ := branch_all i l [] (by simp) fun t ht => by
      obtain ⟨v, hv⟩ := card_pos.1 (by rw [one t ht]; decide)
      rw [mem_inter, List.mem_toFinset] at hv; exact ⟨v, hv⟩
    refine ⟨s, s1, ?_⟩
    ext v; rw [List.mem_toFinset]
    refine ⟨s2 v, fun hv => ?_⟩
    obtain ⟨t, ht, vt⟩ := h.cover v
    obtain ⟨w, ws, wt⟩ := s4 t ht
    have := card_le_one.1 (one t ht).le v (mem_inter.2 ⟨hv, List.mem_toFinset.2 vt⟩) w (mem_inter.2 ⟨s2 w ws, List.mem_toFinset.2 wt⟩)
    rwa [this]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨o1, o2⟩ := ok s hs
    refine ⟨fun t ht => ?_, fun v hv w hw k => ?_⟩
    · obtain ⟨r, hr, rfl⟩ := mem_fam.1 ((clique_iff h A t).1 ht); exact o1 r hr
    · have := o2 v (List.mem_toFinset.1 hv) w (List.mem_toFinset.1 hw)
      rw [(A v w).1 k] at this; exact absurd this (by decide)

/-- Counting a part of them. -/
theorem count_part {F : Finset (Finset (Fin n))} {C : Set (Finset (Fin n))} (e : C = ↑F) (p : Finset (Fin n) → Prop) [DecidablePred p] : {S ∈ C | p S}.ncard = (F.filter p).card := by
  rw [← Set.ncard_coe_finset, e]; congr 1; ext S; simp

end

/-- The subsets of a list. -/
theorem subsets {n : ℕ} {t : List (Fin n)} {p : Finset (Fin n) → Prop} (h : ∀ A ∈ t.sublists, p A.toFinset) {A : Finset (Fin n)} (s : A ⊆ t.toFinset) : p A := by
  have e : (t.filter fun v => v ∈ A).toFinset = A := by
    ext v; simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]; exact ⟨fun k => k.2, fun k => ⟨List.mem_toFinset.1 (s k), k⟩⟩
  rw [← e]; exact h _ (List.mem_sublists.2 List.filter_sublist)

/-- **Different lines from the table of right angles**: for two rays not at a right angle there is a ray at a right angle to the first only. -/
theorem rays_of {n : ℕ} {x : Fin n → E} {adj : Fin n → Fin n → Bool} (A : ∀ v w, v ≠ w → (⟪x v, x w⟫_ℝ = 0 ↔ adj v w = true)) (far : ∀ v, ∃ w, v ≠ w ∧ adj v w = false)
    (apart : ∀ v w, v ≠ w → adj v w = true ∨ ∃ s, v ≠ s ∧ adj v s = true ∧ w ≠ s ∧ adj w s = false) : RealRays x := by
  have n0 : ∀ v, x v ≠ 0 := fun v e => by
    obtain ⟨w, h1, h2⟩ := far v
    have := (A v w h1).1 (by rw [e, inner_zero_left])
    rw [h2] at this; exact absurd this (by decide)
  refine ⟨n0, fun v w vw r e => ?_⟩
  rcases apart v w vw with h | ⟨s, h1, h2, h3, h4⟩
  · have := (A v w vw).2 h
    exact n0 w (inner_self_eq_zero (𝕜 := ℝ).1 (by nth_rw 1 [e]; rw [real_inner_smul_left, this, mul_zero]))
  · have := (A w s h3).1 (by rw [e, real_inner_smul_left, (A v s h1).2 h2, mul_zero])
    rw [h4] at this; exact absurd this (by decide)

/-! ### The prism -/

/-- The right angles at the special parameter. -/
def near3 (v w : Fin 17) : Bool := near ten v w || (v == 0 && w == 3) || (v == 3 && w == 0)

set_option maxRecDepth 100000

theorem table10 : Table ten (near ten) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem table10' : Table ten near3 := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ok10 : ∀ s ∈ branch (near ten) ten [], (∀ t ∈ ten, (s.toFinset ∩ t.toFinset).card = 1) ∧ ∀ v ∈ s, ∀ w ∈ s, near ten v w = false := by decide +kernel
theorem ok10' : ∀ s ∈ branch near3 ten [], (∀ t ∈ ten, (s.toFinset ∩ t.toFinset).card = 1) ∧ ∀ v ∈ s, ∀ w ∈ s, near3 v w = false := by decide +kernel
theorem num10 : (found ten (near ten)).card = 15 ∧ ∀ A ∈ ([0, 1, 2, 3] : List (Fin 17)).sublists, ((found ten (near ten)).filter fun S => S ∩ {0, 1, 2, 3} = A.toFinset).card = prismTable false A.toFinset := by decide +kernel
theorem num10' : (found ten near3).card = 12 ∧ ∀ A ∈ ([0, 1, 2, 3] : List (Fin 17)).sublists, ((found ten near3).filter fun S => S ∩ {0, 1, 2, 3} = A.toFinset).card = prismTable true A.toFinset := by decide +kernel

theorem boundary_ten : boundary (fam ten) = {0, 1, 2, 3} := by
  ext v; rw [mem_boundary]; revert v; decide +kernel
theorem card_ten : (fam ten).card = 10 := by decide +kernel

theorem near_ne {n : ℕ} {l : List (List (Fin n))} {v w : Fin n} (h : near l v w = true) : v ≠ w := by
  rw [near, Bool.and_eq_true] at h; simpa using h.1

/-- **The right angles of any placement.** -/
theorem placed_iff {y : Fin 17 → E} (hy : Placed ten y) (v w : Fin 17) : (orthGraph y).Adj v w ↔ near ten v w = true ∨ ⟪y 0, y 3⟫_ℝ = 0 ∧ (v = 0 ∧ w = 3 ∨ v = 3 ∧ w = 0) := by
  obtain ⟨a, b, φ, c, p⟩ := to_model hy
  have e : ∀ v w : Fin 17, v ≠ w → (⟪y v, y w⟫_ℝ = 0 ↔ near ten v w = true ∨ P (b ^ 2) = 0 ∧ (v = 0 ∧ w = 3 ∨ v = 3 ∧ w = 0)) := fun v w vw => by
    rw [← model_iff c v w vw, ← (p v).zero (p w), φ.inner_map_map]
  have e3 : ⟪y 0, y 3⟫_ℝ = 0 ↔ P (b ^ 2) = 0 := by
    rw [e 0 3 (by decide)]
    have : near ten 0 3 = false := by decide +kernel
    simp [this]
  rw [e3]
  constructor
  · exact fun k => (e v w k.1).1 k.2
  · intro k
    have vw : v ≠ w := by
      rcases k with k | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact near_ne k
      · decide
      · decide
    exact ⟨vw, (e v w vw).2 k⟩

theorem adj10 {y : Fin 17 → E} (hy : Placed ten y) (n : ⟪y 0, y 3⟫_ℝ ≠ 0) (v w : Fin 17) : (orthGraph y).Adj v w ↔ near ten v w = true := by rw [placed_iff hy]; simp [n]
theorem adj10' {y : Fin 17 → E} (hy : Placed ten y) (n : ⟪y 0, y 3⟫_ℝ = 0) (v w : Fin 17) : (orthGraph y).Adj v w ↔ near3 v w = true := by rw [placed_iff hy]; simp [n, near3, or_assoc]

/-- **The bases of any placement are the ten.** -/
theorem clique10 {y : Fin 17 → E} (hy : Placed ten y) (t : Finset (Fin 17)) : (orthGraph y).IsNClique 3 t ↔ t ∈ fam ten := by
  by_cases n : ⟪y 0, y 3⟫_ℝ = 0
  · exact clique_iff table10' (adj10' hy n) t
  · exact clique_iff table10 (adj10 hy n) t

/-- **057zzaz, sections 3 and 5: the colourings of the prism.** -/
theorem prismColourings : PrismColourings := fun y hy => by
  refine ⟨fun S hS => ?_, fun n => ?_, fun n => ?_⟩
  · have := parity (T := fam ten) fun t ht => hS.1 t ((clique10 hy t).2 ht)
    rw [boundary_ten, card_ten] at this; exact this.2 (by decide)
  · have e := colourings_eq table10 (adj10 hy n) ok10
    refine ⟨by rw [e, Set.ncard_coe_finset]; exact num10.1, fun A hA => ?_⟩
    rw [count_part e]; exact subsets (t := [0, 1, 2, 3]) (p := fun A => ((found ten (near ten)).filter fun S => S ∩ {0, 1, 2, 3} = A).card = prismTable false A) num10.2 (by simpa using hA)
  · have e := colourings_eq table10' (adj10' hy n) ok10'
    refine ⟨by rw [e, Set.ncard_coe_finset]; exact num10'.1, fun A hA => ?_⟩
    rw [count_part e]; exact subsets (t := [0, 1, 2, 3]) (p := fun A => ((found ten near3).filter fun S => S ∩ {0, 1, 2, 3} = A).card = prismTable true A) num10'.2 (by simpa using hA)

end ParityBlocks
