import CubicArrows.Union

/-! # Section 2 at twelve bases: star or triangle -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets Classical

namespace CubicArrows

/-- **Pairwise intersecting two-element sets form a star or a triangle.** -/
theorem star_or_triangle {β : Type*} [DecidableEq β] {Q : Finset (Finset β)} (h2 : ∀ P ∈ Q, P.card = 2) (hi : ∀ P ∈ Q, ∀ R ∈ Q, (P ∩ R).Nonempty) (hne : Q.Nonempty) :
    (∃ A, ∀ P ∈ Q, A ∈ P) ∨ ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Q = {{A, B}, {A, C}, {B, C}} := by
  by_cases hs : ∃ A, ∀ P ∈ Q, A ∈ P
  · exact Or.inl hs
  push Not at hs
  right
  obtain ⟨P, hP⟩ := hne
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.1 (h2 P hP)
  -- a member without `p` contains `q`; a member without `q` contains `p`
  have form : ∀ {p q}, p ≠ q → {p, q} ∈ Q → ∀ R ∈ Q, p ∉ R → ∃ r, r ≠ p ∧ r ≠ q ∧ R = {q, r} := by
    intro p q hpq hP R hR hp
    obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.1 (h2 R hR)
    obtain ⟨z, hz⟩ := hi _ hP _ hR
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, not_or] at hz hp
    rcases hz with ⟨rfl | rfl, rfl | rfl⟩
    · exact absurd rfl hp.1
    · exact absurd rfl hp.2
    · exact ⟨t, Ne.symm hp.2, hst.symm, rfl⟩
    · exact ⟨s, Ne.symm hp.1, hst, Finset.pair_comm _ _⟩
  obtain ⟨R, hR, hpR⟩ := hs p
  obtain ⟨r, r1, r2, rfl⟩ := form hpq hP R hR hpR
  obtain ⟨R', hR', hqR⟩ := hs q
  obtain ⟨r', r3, r4, rfl⟩ := form hpq.symm (by rwa [Finset.pair_comm]) R' hR' hqR
  have e : r' = r := by
    obtain ⟨z, hz⟩ := hi _ hR _ hR'
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with ⟨rfl | rfl, rfl | rfl⟩
    exacts [absurd rfl hpq, absurd rfl r3, absurd rfl r1, rfl]
  subst e
  refine ⟨p, q, r', hpq, r1.symm, r2.symm, Finset.ext fun X => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hX
    by_cases h1 : p ∈ X
    · by_cases h3 : q ∈ X
      · exact Or.inl (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, h1, h3]) (by rw [h2 X hX, Finset.card_pair hpq])).symm
      · obtain ⟨s, s1, s2, rfl⟩ := form hpq.symm (by rwa [Finset.pair_comm]) X hX h3
        obtain ⟨z, hz⟩ := hi _ hR _ hX
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with ⟨rfl | rfl, rfl | rfl⟩
        exacts [absurd rfl hpq, absurd rfl s1, absurd rfl r1, Or.inr (Or.inl rfl)]
    · obtain ⟨s, s1, s2, rfl⟩ := form hpq hP X hX h1
      obtain ⟨z, hz⟩ := hi _ hR' _ hX
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ⟨rfl | rfl, rfl | rfl⟩
      exacts [absurd rfl hpq, absurd rfl s1, absurd rfl r2, Or.inr (Or.inr rfl)]
  · rintro (rfl | rfl | rfl)
    exacts [hP, hR', hR]

variable {V : Type} {x : V → E} {F P : Finset (Finset V)} {S c : Set V} {A B C D : Finset V} {a b u v w y z : V}

/-- `|P(y) ∪ P(z)| ≤ T - 9` for two nonmutual targets. -/
theorem union_card (h : Listed x F) (hy : Nonmutual x F y) (hz : Nonmutual x F z) (hyz : y ≠ z) :
    (pred x F {y} ∪ pred x F {z}).card + 9 ≤ F.card := by
  rw [← pred_pair hy.2 hz.2]; exact union_pair h hyz

/-- **At twelve bases two of these sets always intersect.** -/
theorem pairSets_meet (h : Listed x F) (hT : F.card ≤ 12) : ∀ P ∈ pairSets x F, ∀ R ∈ pairSets x F, (P ∩ R).Nonempty := by
  intro P hP R hR
  obtain ⟨p2, y, hy, rfl⟩ := mem_pairSets.1 hP
  obtain ⟨r2, z, hz, rfl⟩ := mem_pairSets.1 hR
  by_cases e : y = z
  · subst e; rw [Finset.inter_self]; exact Finset.card_pos.1 (by omega)
  · have k := union_card h hy hz e
    have := Finset.card_union_add_card_inter (pred x F {y}) (pred x F {z})
    exact Finset.card_pos.1 (by omega)

/-- **At twelve bases: a star or a triangle, and at most three sets.** -/
theorem pairSets_shape (h : Listed x F) (hT : F.card ≤ 12) : (pairSets x F).card ≤ 3 ∧
    ((∃ A, ∀ P ∈ pairSets x F, A ∈ P) ∨ ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ pairSets x F = {{A, B}, {A, C}, {B, C}}) := by
  by_cases hne : (pairSets x F).Nonempty
  · have k := star_or_triangle (fun P hP => (mem_pairSets.1 hP).1) (pairSets_meet h hT) hne
    refine ⟨?_, k⟩
    rcases k with ⟨A, hA⟩ | ⟨A, B, C, -, -, -, e⟩
    · refine le_trans (Finset.card_le_card fun P hP => ?_) (star_le_three h A)
      exact Finset.mem_filter.2 ⟨hP, hA P hP⟩
    · rw [e]; exact Finset.card_le_three
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp

/-- In a triangle both bases of each set point directly to the target. -/
theorem triangle_direct {y₁ y₂ y₃ : V} (n₁ : Nonmutual x F y₁) (n₂ : Nonmutual x F y₂) (n₃ : Nonmutual x F y₃) (hAB : A ≠ B) (hAC : A ≠ C)
    (e₁ : pred x F {y₁} = {B, C}) (e₂ : pred x F {y₂} = {A, C}) (e₃ : pred x F {y₃} = {A, B}) :
    (∃ b, Source x F B b y₁) ∧ ∃ c, Source x F C c y₁ := by
  constructor
  · obtain ⟨p, q, s, rfl | hq⟩ := how_marked e₁
    · exact ⟨p, s⟩
    · exact (no_entry n₁ n₂ (e₁.trans (Finset.pair_comm B C)) (e₂.trans (Finset.pair_comm A C)) hAB.symm hq s).elim
  · obtain ⟨p, q, s, rfl | hq⟩ := how_marked (e₁.trans (Finset.pair_comm B C))
    · exact ⟨p, s⟩
    · exact (no_entry n₁ n₃ e₁ (e₃.trans (Finset.pair_comm A B)) hAC.symm hq s).elim

/-- **The triangle at twelve bases.**  Three targets with predecessor sets `BC`, `AC`, `AB`.  Each has two direct arrows; every colouring of the
other nine bases gives 1 to at least two of the three targets; each two of them are 1 together in one of these colourings, with the third 0; no
two are at a right angle. -/
theorem triangle (h : Listed x F) (hT : F.card = 12) {y₁ y₂ y₃ : V} (n₁ : Nonmutual x F y₁) (n₂ : Nonmutual x F y₂) (n₃ : Nonmutual x F y₃)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (e₁ : pred x F {y₁} = {B, C}) (e₂ : pred x F {y₂} = {A, C}) (e₃ : pred x F {y₃} = {A, B}) :
    (((∃ b, Source x F B b y₁) ∧ ∃ c, Source x F C c y₁) ∧ ((∃ a, Source x F A a y₂) ∧ ∃ c, Source x F C c y₂) ∧
      (∃ a, Source x F A a y₃) ∧ ∃ b, Source x F B b y₃) ∧
    (∀ c, Colours (orthGraph x) (F \ {A, B, C}) c → (y₁ ∈ c ∨ y₂ ∈ c) ∧ (y₁ ∈ c ∨ y₃ ∈ c) ∧ (y₂ ∈ c ∨ y₃ ∈ c)) ∧
    ((∃ c, Colours (orthGraph x) (F \ {A, B, C}) c ∧ y₁ ∉ c ∧ y₂ ∈ c ∧ y₃ ∈ c) ∧
      (∃ c, Colours (orthGraph x) (F \ {A, B, C}) c ∧ y₂ ∉ c ∧ y₁ ∈ c ∧ y₃ ∈ c) ∧
      ∃ c, Colours (orthGraph x) (F \ {A, B, C}) c ∧ y₃ ∉ c ∧ y₁ ∈ c ∧ y₂ ∈ c) ∧
    ¬(orthGraph x).Adj y₁ y₂ ∧ ¬(orthGraph x).Adj y₁ y₃ ∧ ¬(orthGraph x).Adj y₂ y₃ := by
  have pair : ∀ {y z}, Nonmutual x F y → Nonmutual x F z → pred x F {y} ∪ pred x F {z} = {A, B, C} →
      ∀ c, Colours (orthGraph x) (F \ {A, B, C}) c → y ∈ c ∨ z ∈ c := by
    intro y z hy hz e c hc
    rw [← e, ← pred_pair hy.2 hz.2] at hc
    obtain ⟨s, rfl | rfl, hs⟩ := union_forbids h hc
    exacts [Or.inl hs, Or.inr hs]
  have u12 : pred x F {y₁} ∪ pred x F {y₂} = {A, B, C} := by rw [e₁, e₂]; ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have u13 : pred x F {y₁} ∪ pred x F {y₃} = {A, B, C} := by rw [e₁, e₃]; ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have u23 : pred x F {y₂} ∪ pred x F {y₃} = {A, B, C} := by rw [e₂, e₃]; ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have h12 := pair n₁ n₂ u12
  have h13 := pair n₁ n₃ u13
  have h23 := pair n₂ n₃ u23
  have hsub : ({A, B, C} : Finset (Finset V)) ⊆ F := by rw [← u12]; exact Finset.union_subset pred_sub pred_sub
  have hc3 : ({A, B, C} : Finset (Finset V)).card = 3 := Finset.card_eq_three.2 ⟨A, B, C, hAB, hAC, hBC, rfl⟩
  have zero : ∀ u, ∃ c, Colours (orthGraph x) (F \ {A, B, C}) c ∧ u ∉ c := fun u =>
    zero_possible h.rays (base_rest h) (by have := card_rest hsub; omega) u
  obtain ⟨c1, k1, m1⟩ := zero y₁
  obtain ⟨c2, k2, m2⟩ := zero y₂
  obtain ⟨c3, k3, m3⟩ := zero y₃
  have a1 := (h12 c1 k1).resolve_left m1
  have b1 := (h13 c1 k1).resolve_left m1
  have a2 := (h12 c2 k2).resolve_right m2
  have b2 := (h23 c2 k2).resolve_left m2
  have a3 := (h13 c3 k3).resolve_right m3
  have b3 := (h23 c3 k3).resolve_right m3
  refine ⟨⟨triangle_direct n₁ n₂ n₃ hAB hAC e₁ e₂ e₃, triangle_direct n₂ n₁ n₃ hAB.symm hBC e₂ e₁ (e₃.trans (Finset.pair_comm A B)),
    triangle_direct n₃ n₁ n₂ hAC.symm hBC.symm e₃ (e₁.trans (Finset.pair_comm B C)) (e₂.trans (Finset.pair_comm A C))⟩,
    fun c hc => ⟨h12 c hc, h13 c hc, h23 c hc⟩, ⟨⟨c1, k1, m1, a1, b1⟩, ⟨c2, k2, m2, a2, b2⟩, c3, k3, m3, a3, b3⟩,
    k3.indep _ a3 _ b3, k2.indep _ a2 _ b2, k1.indep _ a1 _ b1⟩

end CubicArrows
