import OddCycles.Graph
import FlatFits.Obstructions

/-! # The two patterns of ten rays (section 5 of 045b) -/

open scoped InnerProductSpace
open Classical TriangleRules

namespace OddCycles

open TwoAverages

abbrev t001 : Q := (false, false, true)
abbrev t010 : Q := (false, true, false)
abbrev t011 : Q := (false, true, true)
abbrev t100 : Q := (true, false, false)
abbrev t101 : Q := (true, false, true)
abbrev t110 : Q := (true, true, false)
abbrev t111 : Q := (true, true, true)

/-- Decide a statement on two types. -/
macro "types" : tactic => `(tactic| (rintro ⟨_ | _, _ | _, _ | _⟩ ⟨_ | _, _ | _, _ | _⟩ <;> simp [add, o]))

lemma pick₁ {V : Type} {q : V → Q} {A : Finset V} {a b c : V} (e : A = {a, b, c}) {s : Q} (ha : q a ≠ s) (hc : q c ≠ s) :
    ∀ z ∈ A, q z = s → z = b := by
  intro z hz h
  rw [e] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | h' | rfl
  · exact absurd h ha
  · exact h'
  · exact absurd h hc

lemma pick₂ {V : Type} {q : V → Q} {A : Finset V} {a b c : V} (e : A = {a, b, c}) {s : Q} (ha : q a ≠ s) (hb : q b ≠ s) :
    ∀ z ∈ A, q z = s → z = c := pick₁ (e.trans (by rw [Finset.pair_comm])) ha hb

lemma pick₀ {V : Type} {q : V → Q} {A : Finset V} {a b c : V} (e : A = {a, b, c}) {s : Q} (ha : q a ≠ s) (hb : q b ≠ s) (hc : q c ≠ s) :
    ∀ z ∈ A, q z ≠ s := by
  intro z hz h
  rw [e] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  exacts [ha h, hb h, hc h]

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)}
variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx

/-- **Obstruction A** of 022 for rays: four bases `x p₁ p₂`, `x q₁ q₂`, `y r₁ r₂`, `y s₁ s₂` and four right angles between them. -/
lemma obstruction {v p₁ p₂ q₁ q₂ y r₁ r₂ s₁ s₂ : V} (inj : Function.Injective ![r₂, q₁, s₂, q₂, p₁, r₁, p₂, s₁, v, y])
    (a1 : (orthGraph x).Adj v p₁) (a2 : (orthGraph x).Adj v p₂) (a3 : (orthGraph x).Adj p₁ p₂)
    (b1 : (orthGraph x).Adj v q₁) (b2 : (orthGraph x).Adj v q₂) (b3 : (orthGraph x).Adj q₁ q₂)
    (c1 : (orthGraph x).Adj y r₁) (c2 : (orthGraph x).Adj y r₂) (c3 : (orthGraph x).Adj r₁ r₂)
    (d1 : (orthGraph x).Adj y s₁) (d2 : (orthGraph x).Adj y s₂) (d3 : (orthGraph x).Adj s₁ s₂)
    (e1 : (orthGraph x).Adj p₁ r₁) (e2 : (orthGraph x).Adj q₁ r₂) (e3 : (orthGraph x).Adj p₂ s₁) (e4 : (orthGraph x).Adj q₂ s₂) :
    False := by
  let g : Fin 10 → V := ![r₂, q₁, s₂, q₂, p₁, r₁, p₂, s₁, v, y]
  have key : ∀ i j : Fin 10, i ≠ j → (FlatFits.edgesA[i].1 = FlatFits.edgesA[j].1 ∨ FlatFits.edgesA[i].1 = FlatFits.edgesA[j].2 ∨
      FlatFits.edgesA[i].2 = FlatFits.edgesA[j].1 ∨ FlatFits.edgesA[i].2 = FlatFits.edgesA[j].2) → (orthGraph x).Adj (g i) (g j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> intro h1 h2 <;>
      first
      | exact absurd rfl h1
      | (exfalso; revert h2; decide)
      | assumption
      | (apply SimpleGraph.Adj.symm; assumption)
  exact FlatFits.coreA (fun i => x (g i)) ⟨fun i => hx.ne_zero _, fun i j ij => hx.not_parallel _ _ (inj.ne ij), fun i j h1 h2 => (key i j h1 h2).2⟩

include hT

/-- Bases `R`, `S` at `y` that both meet one of the bases `P`, `Q` at `v`. -/
lemma square {v y r s : V} {P Q R S : Finset V} (hP : P ∈ T) (hQ : Q ∈ T) (hR : R ∈ T) (hS : S ∈ T) (RS : R ≠ S) (vy : v ≠ y)
    (vP : v ∈ P) (vQ : v ∈ Q) (yR : y ∈ R) (yS : y ∈ S) (rR : r ∈ R) (sS : s ∈ S) (rv : r ≠ v) (sv : s ≠ v) (ry : r ≠ y) (sy : s ≠ y)
    (r' : r ∈ P ∨ r ∈ Q) (s' : s ∈ P ∨ s ∈ Q) : False := by
  have sep := separate_of_rays hx hT
  have adj : ∀ {A u w}, A ∈ T → u ∈ A → w ∈ A → u ≠ w → BowTies.Orth x u w := fun hA h1 h2 n => ((hT _ hA).isClique h1 h2 n).2
  have rs : r ≠ s := fun h => RS (share_two hx hT hR hS ry rR yR (h ▸ sS) yS)
  have tri : ∀ {A}, A ∈ T → r ∈ A → s ∈ A → False := fun hA h1 h2 =>
    RS.symm (no_three (clique hT) sep hS hR hA sy ry.symm rs.symm sS yS yR rR h1 h2)
  rcases r' with h1 | h1 <;> rcases s' with h2 | h2
  · exact tri hP h1 h2
  · exact BowTies.no_ring_of_four hx vy rs (adj hP vP h1 rv.symm) (adj hR rR yR ry) (adj hS yS sS sy.symm) (adj hQ h2 vQ sv)
  · exact BowTies.no_ring_of_four hx vy rs (adj hQ vQ h1 rv.symm) (adj hR rR yR ry) (adj hS yS sS sy.symm) (adj hP h2 vP sv)
  · exact tri hQ h1 h2

variable {U : Finset V} {q : V → Q} (hN : Net T U q)
include hN

omit hx hT in
lemma Net.none {s : Q} (hs : s ≠ o) (h : num U q s = 0) (v : V) : q v ≠ s := fun e =>
  Finset.notMem_empty v ((Finset.card_eq_zero.1 h) ▸ Finset.mem_filter.2 ⟨(hN.mem v).2 (e ▸ hs), e⟩)

omit hx in
/-- A base at a single ray, with one of two pairs of types. -/
lemma Net.ways {s a b c d : Q} (hs : s ≠ o) (h : num U q s = 1) (h7 : num U q t111 = 0)
    (cl : ∀ u w : Q, u ≠ o → w ≠ o → u ≠ t111 → w ≠ t111 → add s (add u w) = o →
      (u = a ∧ w = b) ∨ (u = b ∧ w = a) ∨ (u = c ∧ w = d) ∨ (u = d ∧ w = c))
    {v : V} (hv : q v = s) {A : Finset V} (hA : A ∈ linked T v) :
    ∃ u w, A = {v, u, w} ∧ v ≠ u ∧ v ≠ w ∧ u ≠ w ∧ ((q u = a ∧ q w = b) ∨ (q u = c ∧ q w = d)) := by
  obtain ⟨u, w, e, vu, vw, uw, h1, h2, h3⟩ := hN.star hT hs h hv hA
  have n7 := hN.none (s := t111) (by decide) h7
  rcases cl _ _ h1 h2 (n7 u) (n7 w) h3 with h | h | h | h
  · exact ⟨u, w, e, vu, vw, uw, Or.inl h⟩
  · exact ⟨w, u, by rw [e, Finset.pair_comm], vw, vu, uw.symm, Or.inl h.symm⟩
  · exact ⟨u, w, e, vu, vw, uw, Or.inr h⟩
  · exact ⟨w, u, by rw [e, Finset.pair_comm], vw, vu, uw.symm, Or.inr h.symm⟩

/-- The mixed case: obstruction A. -/
lemma mixA (n1 : num U q t001 = 1) (n6 : num U q t110 = 1) (h7 : num U q t111 = 0) (n4 : num U q t100 = 2) (n2 : num U q t010 = 2)
    (n5 : num U q t101 = 2) (n3 : num U q t011 = 2) {v p₁ p₂ q₁ q₂ y r₁ r₂ s₁ s₂ : V} {P Q' R S : Finset V}
    (hv : q v = t001) (hy : q y = t110) (Lv : linked T v = {P, Q'}) (Ly : linked T y = {R, S})
    (eP : P = {v, p₁, p₂}) (eQ : Q' = {v, q₁, q₂}) (eR : R = {y, r₁, r₂}) (eS : S = {y, s₁, s₂})
    (p1 : q p₁ = t100) (p2 : q p₂ = t101) (q1 : q q₁ = t010) (q2 : q q₂ = t011)
    (r1 : q r₁ = t100) (r2 : q r₂ = t010) (s1 : q s₁ = t101) (s2 : q s₂ = t011) : False := by
  have ne : ∀ {a b : V}, q a ≠ q b → a ≠ b := fun h e => h (by rw [e])
  have mP : P ∈ T := (Finset.mem_filter.1 (show P ∈ linked T v by rw [Lv]; simp)).1
  have mQ : Q' ∈ T := (Finset.mem_filter.1 (show Q' ∈ linked T v by rw [Lv]; simp)).1
  have mR : R ∈ T := (Finset.mem_filter.1 (show R ∈ linked T y by rw [Ly]; simp)).1
  have mS : S ∈ T := (Finset.mem_filter.1 (show S ∈ linked T y by rw [Ly]; simp)).1
  have n7 := hN.none (s := t111) (by decide) h7
  -- a base at a ray of type `s`
  have H : ∀ s : Q, s ≠ o → (∀ a b, add s (add a b) = o → a = s ∨ b = s ∨ a = t111 ∨ b = t111 ∨ a = t001 ∨ b = t001 ∨ a = t110 ∨ b = t110) →
      ∀ z, q z = s → ∀ A ∈ linked T z, (∃ w ∈ A, w ≠ z ∧ q w = s) ∨ A = P ∨ A = Q' ∨ A = R ∨ A = S := by
    intro s hs cl z hz A hA
    obtain ⟨a, b, e, za, zb, -, sm⟩ := hN.base hT ((hN.mem z).2 (hz ▸ hs)) hA
    have aA : a ∈ A := by rw [e]; simp
    have bA : b ∈ A := by rw [e]; simp
    have h2 := hN.two z ((hN.mem z).2 (hz ▸ hs))
    have atv : ∀ c ∈ A, q c = t001 → (∃ w ∈ A, w ≠ z ∧ q w = s) ∨ A = P ∨ A = Q' ∨ A = R ∨ A = S := fun c hc h => by
      have := linked_move h2 hA hc
      rw [hN.only (by decide) n1 h hv, Lv] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    have aty : ∀ c ∈ A, q c = t110 → (∃ w ∈ A, w ≠ z ∧ q w = s) ∨ A = P ∨ A = Q' ∨ A = R ∨ A = S := fun c hc h => by
      have := linked_move h2 hA hc
      rw [hN.only (by decide) n6 h hy, Ly] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      tauto
    rcases cl _ _ (hz ▸ sm) with h | h | h | h | h | h | h | h
    · exact Or.inl ⟨a, aA, za.symm, h⟩
    · exact Or.inl ⟨b, bA, zb.symm, h⟩
    · exact absurd h (n7 a)
    · exact absurd h (n7 b)
    · exact atv a aA h
    · exact atv b bA h
    · exact aty a aA h
    · exact aty b bA h
  have B1 : p₁ ≠ r₁ ∧ (orthGraph x).Adj p₁ r₁ := by
    refine hN.bridge hx hT (s := t100) (P := P) (R := R) (by decide) n4 p1 r1 (by rw [eP]; simp) (by rw [eR]; simp) ?_ ?_ ?_
    · exact pick₁ eP (by rw [hv]; decide) (by rw [p2]; decide)
    · exact pick₁ eR (by rw [hy]; decide) (by rw [r2]; decide)
    · intro z hz A hA
      have zA := (Finset.mem_filter.1 hA).2.1
      rcases H t100 (by decide) (by types) z hz A hA with h | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
      · exact absurd hz (pick₀ eQ (by rw [hv]; decide) (by rw [q1]; decide) (by rw [q2]; decide) z zA)
      · exact Or.inr (Or.inl rfl)
      · exact absurd hz (pick₀ eS (by rw [hy]; decide) (by rw [s1]; decide) (by rw [s2]; decide) z zA)
  have B2 : q₁ ≠ r₂ ∧ (orthGraph x).Adj q₁ r₂ := by
    refine hN.bridge hx hT (s := t010) (P := Q') (R := R) (by decide) n2 q1 r2 (by rw [eQ]; simp) (by rw [eR]; simp) ?_ ?_ ?_
    · exact pick₁ eQ (by rw [hv]; decide) (by rw [q2]; decide)
    · exact pick₂ eR (by rw [hy]; decide) (by rw [r1]; decide)
    · intro z hz A hA
      have zA := (Finset.mem_filter.1 hA).2.1
      rcases H t010 (by decide) (by types) z hz A hA with h | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr h)
      · exact absurd hz (pick₀ eP (by rw [hv]; decide) (by rw [p1]; decide) (by rw [p2]; decide) z zA)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact absurd hz (pick₀ eS (by rw [hy]; decide) (by rw [s1]; decide) (by rw [s2]; decide) z zA)
  have B3 : p₂ ≠ s₁ ∧ (orthGraph x).Adj p₂ s₁ := by
    refine hN.bridge hx hT (s := t101) (P := P) (R := S) (by decide) n5 p2 s1 (by rw [eP]; simp) (by rw [eS]; simp) ?_ ?_ ?_
    · exact pick₂ eP (by rw [hv]; decide) (by rw [p1]; decide)
    · exact pick₁ eS (by rw [hy]; decide) (by rw [s2]; decide)
    · intro z hz A hA
      have zA := (Finset.mem_filter.1 hA).2.1
      rcases H t101 (by decide) (by types) z hz A hA with h | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
      · exact absurd hz (pick₀ eQ (by rw [hv]; decide) (by rw [q1]; decide) (by rw [q2]; decide) z zA)
      · exact absurd hz (pick₀ eR (by rw [hy]; decide) (by rw [r1]; decide) (by rw [r2]; decide) z zA)
      · exact Or.inr (Or.inl rfl)
  have B4 : q₂ ≠ s₂ ∧ (orthGraph x).Adj q₂ s₂ := by
    refine hN.bridge hx hT (s := t011) (P := Q') (R := S) (by decide) n3 q2 s2 (by rw [eQ]; simp) (by rw [eS]; simp) ?_ ?_ ?_
    · exact pick₂ eQ (by rw [hv]; decide) (by rw [q1]; decide)
    · exact pick₂ eS (by rw [hy]; decide) (by rw [s1]; decide)
    · intro z hz A hA
      have zA := (Finset.mem_filter.1 hA).2.1
      rcases H t011 (by decide) (by types) z hz A hA with h | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr h)
      · exact absurd hz (pick₀ eP (by rw [hv]; decide) (by rw [p1]; decide) (by rw [p2]; decide) z zA)
      · exact Or.inl rfl
      · exact absurd hz (pick₀ eR (by rw [hy]; decide) (by rw [r1]; decide) (by rw [r2]; decide) z zA)
      · exact Or.inr (Or.inl rfl)
  have adj : ∀ {A u w}, A ∈ T → u ∈ A → w ∈ A → q u ≠ q w → (orthGraph x).Adj u w := fun hA h1 h2 n => (hT _ hA).isClique h1 h2 (ne n)
  refine obstruction hx (v := v) (p₁ := p₁) (p₂ := p₂) (q₁ := q₁) (q₂ := q₂) (y := y) (r₁ := r₁) (r₂ := r₂) (s₁ := s₁) (s₂ := s₂) ?_
    (adj mP ?_ ?_ ?_) (adj mP ?_ ?_ ?_) (adj mP ?_ ?_ ?_) (adj mQ ?_ ?_ ?_) (adj mQ ?_ ?_ ?_) (adj mQ ?_ ?_ ?_)
    (adj mR ?_ ?_ ?_) (adj mR ?_ ?_ ?_) (adj mR ?_ ?_ ?_) (adj mS ?_ ?_ ?_) (adj mS ?_ ?_ ?_) (adj mS ?_ ?_ ?_)
    B1.2 B2.2 B3.2 B4.2
  · have k : ∀ i j, q (![r₂, q₁, s₂, q₂, p₁, r₁, p₂, s₁, v, y] i) = q (![r₂, q₁, s₂, q₂, p₁, r₁, p₂, s₁, v, y] j) → i = j ∨
        ![r₂, q₁, s₂, q₂, p₁, r₁, p₂, s₁, v, y] i ≠ ![r₂, q₁, s₂, q₂, p₁, r₁, p₂, s₁, v, y] j := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [p1, p2, q1, q2, r1, r2, s1, s2, hv, hy, B1.1, B1.1.symm, B2.1, B2.1.symm, B3.1, B3.1.symm, B4.1, B4.1.symm]
    intro i j h
    exact (k i j (by rw [h])).resolve_right fun n => n h
  all_goals first
    | (rw [eP]; simp) | (rw [eQ]; simp) | (rw [eR]; simp) | (rw [eS]; simp)
    | (simp [p1, p2, q1, q2, r1, r2, s1, s2, hv, hy])

/-- **Pattern A**: the subdivided `K₄`. -/
lemma caseA (n1 : num U q t001 = 1) (n6 : num U q t110 = 1) (h7 : num U q t111 = 0) (n4 : num U q t100 = 2) (n2 : num U q t010 = 2)
    (n5 : num U q t101 = 2) (n3 : num U q t011 = 2) : False := by
  obtain ⟨v, vU, hv, -⟩ := num_one n1
  obtain ⟨y, yU, hy, -⟩ := num_one n6
  obtain ⟨P, Q', PQ, Lv⟩ := Finset.card_eq_two.1 (hN.two v vU)
  obtain ⟨R, S, RS, Ly⟩ := Finset.card_eq_two.1 (hN.two y yU)
  have ne : ∀ {a b : V}, q a ≠ q b → a ≠ b := fun h e => h (by rw [e])
  have lP : P ∈ linked T v := by rw [Lv]; simp
  have lQ : Q' ∈ linked T v := by rw [Lv]; simp
  have lR : R ∈ linked T y := by rw [Ly]; simp
  have lS : S ∈ linked T y := by rw [Ly]; simp
  obtain ⟨mP, vP, -⟩ := Finset.mem_filter.1 lP
  obtain ⟨mQ, vQ, -⟩ := Finset.mem_filter.1 lQ
  obtain ⟨mR, yR, -⟩ := Finset.mem_filter.1 lR
  obtain ⟨mS, yS, -⟩ := Finset.mem_filter.1 lS
  have c1 : ∀ u w : Q, u ≠ o → w ≠ o → u ≠ t111 → w ≠ t111 → add t001 (add u w) = o →
      (u = t100 ∧ w = t101) ∨ (u = t101 ∧ w = t100) ∨ (u = t010 ∧ w = t011) ∨ (u = t011 ∧ w = t010) := by types
  have c6 : ∀ u w : Q, u ≠ o → w ≠ o → u ≠ t111 → w ≠ t111 → add t110 (add u w) = o →
      (u = t100 ∧ w = t010) ∨ (u = t010 ∧ w = t100) ∨ (u = t101 ∧ w = t011) ∨ (u = t011 ∧ w = t101) := by types
  obtain ⟨p₁, p₂, eP, -, -, -, tP⟩ := hN.ways hT (by decide) n1 h7 c1 hv lP
  obtain ⟨q₁, q₂, eQ, -, -, -, tQ⟩ := hN.ways hT (by decide) n1 h7 c1 hv lQ
  obtain ⟨r₁, r₂, eR, -, -, -, tR⟩ := hN.ways hT (by decide) n6 h7 c6 hy lR
  obtain ⟨s₁, s₂, eS, -, -, -, tS⟩ := hN.ways hT (by decide) n6 h7 c6 hy lS
  have p1 : p₁ ∈ P := by rw [eP]; simp
  have p2 : p₂ ∈ P := by rw [eP]; simp
  have q1 : q₁ ∈ Q' := by rw [eQ]; simp
  have q2 : q₂ ∈ Q' := by rw [eQ]; simp
  have r1 : r₁ ∈ R := by rw [eR]; simp
  have r2 : r₂ ∈ R := by rw [eR]; simp
  have s1 : s₁ ∈ S := by rw [eS]; simp
  have s2 : s₂ ∈ S := by rw [eS]; simp
  have vy : v ≠ y := ne (by rw [hv, hy]; decide)
  -- all rays of a type
  have allv : ∀ {s : Q}, s ≠ o → s ≠ t001 → num U q s = 2 → ∀ {a b}, a ∈ P → b ∈ Q' → q a = s → q b = s → ∀ z, q z = s → z ∈ P ∨ z ∈ Q' :=
    fun {s} h0 h1 h2 {a b} ha hb qa qb z hz => by
      have ab : a ≠ b := fun e => PQ (share_two hx hT mP mQ (ne (by rw [qa, hv]; exact h1)) ha vP (e ▸ hb) vQ)
      rcases hN.pair h0 h2 qa qb hz ab with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr hb
  have ally : ∀ {s : Q}, s ≠ o → s ≠ t110 → num U q s = 2 → ∀ {a b}, a ∈ R → b ∈ S → q a = s → q b = s → ∀ z, q z = s → z ∈ R ∨ z ∈ S :=
    fun {s} h0 h1 h2 {a b} ha hb qa qb z hz => by
      have ab : a ≠ b := fun e => RS (share_two hx hT mR mS (ne (by rw [qa, hy]; exact h1)) ha yR (e ▸ hb) yS)
      rcases hN.pair h0 h2 qa qb hz ab with rfl | rfl
      · exact Or.inl ha
      · exact Or.inr hb
  have sqv : ∀ {r s : V}, r ∈ R → s ∈ S → q r ≠ t001 → q s ≠ t001 → q r ≠ t110 → q s ≠ t110 → (r ∈ P ∨ r ∈ Q') → (s ∈ P ∨ s ∈ Q') → False :=
    fun hr hs a b c d h1 h2 => square hx hT mP mQ mR mS RS vy vP vQ yR yS hr hs (ne (by rwa [hv])) (ne (by rwa [hv]))
      (ne (by rwa [hy])) (ne (by rwa [hy])) h1 h2
  have sqy : ∀ {r s : V}, r ∈ P → s ∈ Q' → q r ≠ t001 → q s ≠ t001 → q r ≠ t110 → q s ≠ t110 → (r ∈ R ∨ r ∈ S) → (s ∈ R ∨ s ∈ S) → False :=
    fun hr hs a b c d h1 h2 => square hx hT mR mS mP mQ PQ vy.symm yR yS vP vQ hr hs (ne (by rwa [hy])) (ne (by rwa [hy]))
      (ne (by rwa [hv])) (ne (by rwa [hv])) h1 h2
  rcases tP with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases tQ with ⟨b1, b2⟩ | ⟨b1, b2⟩
  · -- both at `v` in the first way
    have A := allv (by decide) (by decide) n4 p1 q1 a1 b1
    have B := allv (by decide) (by decide) n5 p2 q2 a2 b2
    rcases tR with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases tS with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
      exact sqv r1 s1 (by rw [c1]; decide) (by rw [d1]; decide) (by rw [c1]; decide) (by rw [d1]; decide)
        (by first | exact A _ c1 | exact B _ c1) (by first | exact A _ d1 | exact B _ d1)
  · rcases tR with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases tS with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact sqy p1 q1 (by rw [a1]; decide) (by rw [b1]; decide) (by rw [a1]; decide) (by rw [b1]; decide)
        (ally (by decide) (by decide) n4 r1 s1 c1 d1 _ a1) (ally (by decide) (by decide) n2 r2 s2 c2 d2 _ b1)
    · exact mixA hx hT hN n1 n6 h7 n4 n2 n5 n3 hv hy Lv Ly eP eQ eR eS a1 a2 b1 b2 c1 c2 d1 d2
    · exact mixA hx hT hN n1 n6 h7 n4 n2 n5 n3 hv hy Lv (Ly.trans (Finset.pair_comm _ _)) eP eQ eS eR a1 a2 b1 b2 d1 d2 c1 c2
    · exact sqy p2 q2 (by rw [a2]; decide) (by rw [b2]; decide) (by rw [a2]; decide) (by rw [b2]; decide)
        (ally (by decide) (by decide) n5 r1 s1 c1 d1 _ a2) (ally (by decide) (by decide) n3 r2 s2 c2 d2 _ b2)
  · rcases tR with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases tS with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · exact sqy p1 q1 (by rw [a1]; decide) (by rw [b1]; decide) (by rw [a1]; decide) (by rw [b1]; decide)
        (ally (by decide) (by decide) n2 r2 s2 c2 d2 _ a1) (ally (by decide) (by decide) n4 r1 s1 c1 d1 _ b1)
    · exact mixA hx hT hN n1 n6 h7 n4 n2 n5 n3 hv hy (Lv.trans (Finset.pair_comm _ _)) Ly eQ eP eR eS b1 b2 a1 a2 c1 c2 d1 d2
    · exact mixA hx hT hN n1 n6 h7 n4 n2 n5 n3 hv hy (Lv.trans (Finset.pair_comm _ _)) (Ly.trans (Finset.pair_comm _ _)) eQ eP eS eR
        b1 b2 a1 a2 d1 d2 c1 c2
    · exact sqy p2 q2 (by rw [a2]; decide) (by rw [b2]; decide) (by rw [a2]; decide) (by rw [b2]; decide)
        (ally (by decide) (by decide) n3 r2 s2 c2 d2 _ a2) (ally (by decide) (by decide) n5 r1 s1 c1 d1 _ b2)
  · have A := allv (by decide) (by decide) n2 p1 q1 a1 b1
    have B := allv (by decide) (by decide) n3 p2 q2 a2 b2
    rcases tR with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> rcases tS with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;>
      exact sqv r2 s2 (by rw [c2]; decide) (by rw [d2]; decide) (by rw [c2]; decide) (by rw [d2]; decide)
        (by first | exact A _ c2 | exact B _ c2) (by first | exact A _ d2 | exact B _ d2)

/-- Pattern B when the ray on all three rings lies in bases of the types `s₁ d₁` and `s₂ d₂`. -/
lemma coreB {s₁ s₂ s₃ d₁ d₂ : Q} (n7 : num U q t111 = 1) (k3 : num U q s₃ = 1) (k1 : num U q s₁ = 1) (k2 : num U q s₂ = 1)
    (j1 : num U q d₁ = 2) (j2 : num U q d₂ = 2) (z : s₁ ≠ o ∧ s₂ ≠ o ∧ s₃ ≠ o ∧ d₁ ≠ o ∧ d₂ ≠ o)
    (df : s₃ ≠ t111 ∧ s₃ ≠ s₁ ∧ s₃ ≠ d₁ ∧ s₃ ≠ s₂ ∧ s₃ ≠ d₂ ∧ s₁ ≠ s₂ ∧ d₁ ≠ d₂ ∧ s₁ ≠ t111 ∧ s₂ ≠ t111 ∧ d₁ ≠ t111 ∧ d₂ ≠ t111)
    (cl : ∀ a b : Q, a ≠ o → b ≠ o → add s₃ (add a b) = o → (a = t111 ∨ b = t111) ∨ (a = s₁ ∧ b = s₂) ∨ (a = s₂ ∧ b = s₁) ∨
      (a = d₁ ∧ b = d₂) ∨ (a = d₂ ∧ b = d₁))
    {v u₁ w₁ u₂ w₂ : V} {P Q' : Finset V} (hv : q v = t111) (Lv : linked T v = {P, Q'}) (PQ : P ≠ Q')
    (eP : P = {v, u₁, w₁}) (eQ : Q' = {v, u₂, w₂}) (a1 : q u₁ = s₁) (a2 : q w₁ = d₁) (b1 : q u₂ = s₂) (b2 : q w₂ = d₂) : False := by
  obtain ⟨z1, z2, z3, z4, z5⟩ := z
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := df
  have ne : ∀ {a b : V}, q a ≠ q b → a ≠ b := fun h e => h (by rw [e])
  obtain ⟨mP, vP, -⟩ := Finset.mem_filter.1 (show P ∈ linked T v by rw [Lv]; simp)
  obtain ⟨mQ, vQ, -⟩ := Finset.mem_filter.1 (show Q' ∈ linked T v by rw [Lv]; simp)
  have u1 : u₁ ∈ P := by rw [eP]; simp
  have w1 : w₁ ∈ P := by rw [eP]; simp
  have u2 : u₂ ∈ Q' := by rw [eQ]; simp
  have w2 : w₂ ∈ Q' := by rw [eQ]; simp
  obtain ⟨y, yU, hy, -⟩ := num_one k3
  have h2 := hN.two y yU
  have vy : v ≠ y := ne (by rw [hv, hy]; exact f0.symm)
  have tri : ∀ {A a b}, A ∈ T → a ∈ P → b ∈ Q' → a ∈ A → b ∈ A → v ≠ a → v ≠ b → a ≠ b → False := fun hA h1 h2 h3 h4 n1 n2 n3 =>
    PQ.symm (no_three (clique hT) (separate_of_rays hx hT) mQ mP hA n2.symm n1 n3.symm h2 vQ vP h1 h3 h4)
  have yP : y ∉ P := fun h => by
    rw [eP] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact vy h.symm
    · exact f1 (by rw [← hy, h, a1])
    · exact f2 (by rw [← hy, h, a2])
  have yQ : y ∉ Q' := fun h => by
    rw [eQ] at h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact vy h.symm
    · exact f3 (by rw [← hy, h, b1])
    · exact f4 (by rw [← hy, h, b2])
  -- the bases at the third single ray
  have key : ∀ A ∈ linked T y, A ∈ T ∧ y ∈ A ∧ ∃ a ∈ A, ∃ b ∈ A, q a = d₁ ∧ q b = d₂ := by
    intro A hA
    obtain ⟨a, b, e, -, -, ab, za, zb, sm⟩ := hN.star hT z3 k3 hy hA
    have aA : a ∈ A := by rw [e]; simp
    have bA : b ∈ A := by rw [e]; simp
    obtain ⟨mA, yA, -⟩ := Finset.mem_filter.1 hA
    have no : ∀ c ∈ A, q c ≠ t111 := fun c hc h => by
      have := linked_move h2 hA hc
      rw [hN.only (by decide) n7 h hv, Lv] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl
      · exact yP yA
      · exact yQ yA
    have single : ∀ a ∈ A, ∀ b ∈ A, q a = s₁ → q b = s₂ → False := fun a aA b bA ha hb => by
      rw [hN.only z1 k1 ha a1] at aA
      rw [hN.only z2 k2 hb b1] at bA
      exact tri mA u1 u2 aA bA (ne (by rw [hv, a1]; exact f7.symm)) (ne (by rw [hv, b1]; exact f8.symm)) (ne (by rw [a1, b1]; exact f5))
    rcases cl _ _ za zb sm with (h | h) | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact absurd h (no a aA)
    · exact absurd h (no b bA)
    · exact (single a aA b bA h h').elim
    · exact (single b bA a aA h' h).elim
    · exact ⟨mA, yA, a, aA, b, bA, h, h'⟩
    · exact ⟨mA, yA, b, bA, a, aA, h', h⟩
  obtain ⟨M, N, MN, Ly⟩ := Finset.card_eq_two.1 h2
  obtain ⟨mM, yM, a, aM, b, bM, qa, qb⟩ := key M (by rw [Ly]; simp)
  obtain ⟨mN, yN, a', aN, b', bN, qa', qb'⟩ := key N (by rw [Ly]; simp)
  have aa : a ≠ a' := fun h => MN (share_two hx hT mM mN (ne (by rw [qa, hy]; exact f2.symm)) aM yM (h ▸ aN) yN)
  have bb : b ≠ b' := fun h => MN (share_two hx hT mM mN (ne (by rw [qb, hy]; exact f4.symm)) bM yM (h ▸ bN) yN)
  have vw1 : w₁ ≠ v := ne (by rw [hv, a2]; exact f9)
  have vw2 : w₂ ≠ v := ne (by rw [hv, b2]; exact f10)
  have yw1 : w₁ ≠ y := ne (by rw [hy, a2]; exact f2.symm)
  have yw2 : w₂ ≠ y := ne (by rw [hy, b2]; exact f4.symm)
  have ww : w₁ ≠ w₂ := ne (by rw [a2, b2]; exact f6)
  rcases hN.pair z4 j1 qa qa' a2 aa with h | h <;> rcases hN.pair z5 j2 qb qb' b2 bb with h' | h'
  · exact tri mM w1 w2 (h ▸ aM) (h' ▸ bM) vw1.symm vw2.symm ww
  · exact square hx hT mP mQ mM mN MN vy vP vQ yM yN (h ▸ aM) (h' ▸ bN) vw1 vw2 yw1 yw2 (Or.inl w1) (Or.inr w2)
  · exact square hx hT mP mQ mN mM MN.symm vy vP vQ yN yM (h ▸ aN) (h' ▸ bM) vw1 vw2 yw1 yw2 (Or.inl w1) (Or.inr w2)
  · exact tri mN w1 w2 (h ▸ aN) (h' ▸ bN) vw1.symm vw2.symm ww

/-- **Pattern B**: one ray on all three rings. -/
lemma caseB (n7 : num U q t111 = 1) (n1 : num U q t001 = 1) (n2 : num U q t010 = 1) (n3 : num U q t011 = 1) (n4 : num U q t100 = 2)
    (n5 : num U q t101 = 2) (n6 : num U q t110 = 2) : False := by
  obtain ⟨v, vU, hv, -⟩ := num_one n7
  obtain ⟨P, Q', PQ, Lv⟩ := Finset.card_eq_two.1 (hN.two v vU)
  have way : ∀ A ∈ linked T v, ∃ u w, A = {v, u, w} ∧ ((q u = t011 ∧ q w = t100) ∨ (q u = t010 ∧ q w = t101) ∨ (q u = t001 ∧ q w = t110)) := by
    intro A hA
    obtain ⟨u, w, e, -, -, -, h1, h2, h3⟩ := hN.star hT (by decide) n7 hv hA
    have cl : ∀ a b : Q, a ≠ o → b ≠ o → add t111 (add a b) = o →
        ((a = t011 ∧ b = t100) ∨ (a = t010 ∧ b = t101) ∨ (a = t001 ∧ b = t110)) ∨
        ((b = t011 ∧ a = t100) ∨ (b = t010 ∧ a = t101) ∨ (b = t001 ∧ a = t110)) := by types
    rcases cl _ _ h1 h2 h3 with h | h
    · exact ⟨u, w, e, h⟩
    · exact ⟨w, u, by rw [e, Finset.pair_comm], h⟩
  have lP : P ∈ linked T v := by rw [Lv]; simp
  have lQ : Q' ∈ linked T v := by rw [Lv]; simp
  obtain ⟨mP, vP, -⟩ := Finset.mem_filter.1 lP
  obtain ⟨mQ, vQ, -⟩ := Finset.mem_filter.1 lQ
  obtain ⟨u₁, w₁, eP, tP⟩ := way P lP
  obtain ⟨u₂, w₂, eQ, tQ⟩ := way Q' lQ
  have u1 : u₁ ∈ P := by rw [eP]; simp
  have u2 : u₂ ∈ Q' := by rw [eQ]; simp
  have same : ∀ {s : Q}, s ≠ o → s ≠ t111 → num U q s = 1 → q u₁ = s → q u₂ = s → False := fun h0 h7 h1 a b =>
    PQ (share_two hx hT mP mQ (u := v) (w := u₁) (fun e => h7 (by rw [← a, ← e, hv])) vP u1 vQ (hN.only h0 h1 a b ▸ u2))
  rcases tP with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases tQ with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
  · exact same (by decide) (by decide) n3 a1 b1
  · exact coreB hx hT hN (s₃ := t001) n7 n1 n3 n2 n4 n5 (by decide) (by decide) (by types) hv Lv PQ eP eQ a1 a2 b1 b2
  · exact coreB hx hT hN (s₃ := t010) n7 n2 n3 n1 n4 n6 (by decide) (by decide) (by types) hv Lv PQ eP eQ a1 a2 b1 b2
  · exact coreB hx hT hN (s₃ := t001) n7 n1 n2 n3 n5 n4 (by decide) (by decide) (by types) hv Lv PQ eP eQ a1 a2 b1 b2
  · exact same (by decide) (by decide) n2 a1 b1
  · exact coreB hx hT hN (s₃ := t011) n7 n3 n2 n1 n5 n6 (by decide) (by decide) (by types) hv Lv PQ eP eQ a1 a2 b1 b2
  · exact coreB hx hT hN (s₃ := t010) n7 n2 n1 n3 n6 n4 (by decide) (by decide) (by types) hv Lv PQ eP eQ a1 a2 b1 b2
  · exact coreB hx hT hN (s₃ := t011) n7 n3 n1 n2 n6 n5 (by decide) (by decide) (by types) hv Lv PQ eP eQ a1 a2 b1 b2
  · exact same (by decide) (by decide) n1 a1 b1

end

end OddCycles
