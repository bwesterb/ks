import ForcedCosts.Loose

/-! # 056bj, introduction: loose bases in a triangle of two-base predecessor sets -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts SeparatedTargets CubicArrows Classical

namespace ForcedCosts

variable {V : Type} [Fintype V] {x : V → E} {P : Finset (Finset V)} {A B C : Finset V} {a b c w y z : V}

omit [Fintype V] in
/-- Two different bases with arrows to the same target have no common ray. -/
theorem same_target_disjoint {F : Finset (Finset V)} (h : Listed x F) (s : Source x F A a y) (s' : Source x F B b y) (hAB : A ≠ B) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  have ab : a ≠ b := fun e => hAB (s'.only A s.base (e ▸ s.mem))
  have na : a ≠ w := fun e => hAB.symm (s.only B s'.base (e ▸ h2))
  have nb : b ≠ w := fun e => hAB (s'.only A s.base (e ▸ h1))
  have := common h ab s.adj s'.adj (mates_adj h s.base s.mem h1 na) (mates_adj h s'.base s'.mem h2 nb)
  exact s.out (this ▸ h1)

/-- A deleted base with arrows to two different targets loses two rays, and three if it is loose. -/
theorem lost_part (h : IsKS x) (hA : A ∈ P) (s : Source x (bases x) A a y) (s' : Source x (bases x) A b z) (hyz : y ≠ z) :
    ∃ Z ⊆ A, (∀ r ∈ Z, r ∉ cover (bases x \ P)) ∧ 2 + (if LooseBase (bases x) A then 1 else 0) ≤ Z.card := by
  have out : ∀ r ∈ A, (∀ t ∈ bases x, r ∈ t → t = A) → r ∉ cover (bases x \ P) := by
    rintro r - ho ⟨t, ht, k⟩
    rw [Finset.mem_sdiff] at ht; exact ht.2 (ho t ht.1 k ▸ hA)
  by_cases hl : LooseBase (bases x) A
  · exact ⟨A, subset_rfl, fun r hr => out r hr (hl.2 r hr), by rw [ite_eq_left hl, ((listed_of h).base A hl.1).card_eq]⟩
  · refine ⟨{a, b}, by simp [Finset.insert_subset_iff, s.mem, s'.mem], fun r hr => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      exacts [out _ s.mem s.only, out _ s'.mem s'.only]
    · rw [ite_eq_right hl, Finset.card_pair fun e => hyz (s.target_unique (e ▸ s'))]

/-- **056bj, introduction.**  Twelve bases, a triangle of two-base predecessor sets `BC`, `AC`, `AB` at nonmutual targets.  The three bases have no common
rays, and `n ≥ 28 +` the number of loose bases among them: at most one is loose if `n = 29`, at most two if `n = 30`. -/
theorem triangle_loose (hj : NineBases) (h : IsKS x) (hT : (bases x).card = 12) {y₁ y₂ y₃ : V} (n₁ : Nonmutual x (bases x) y₁)
    (n₂ : Nonmutual x (bases x) y₂) (n₃ : Nonmutual x (bases x) y₃) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (e₁ : pred x (bases x) {y₁} = {B, C}) (e₂ : pred x (bases x) {y₂} = {A, C}) (e₃ : pred x (bases x) {y₃} = {A, B}) :
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      28 + (({A, B, C} : Finset (Finset V)).filter (LooseBase (bases x))).card ≤ Fintype.card V := by
  have hL := listed_of h
  obtain ⟨⟨⟨⟨b1, sb1⟩, c1, sc1⟩, ⟨⟨a2, sa2⟩, c2, sc2⟩, ⟨a3, sa3⟩, b3, sb3⟩, -⟩ := triangle hL hT n₁ n₂ n₃ hAB hAC hBC e₁ e₂ e₃
  have dAB := same_target_disjoint hL sa3 sb3 hAB
  have dAC := same_target_disjoint hL sa2 sc2 hAC
  have dBC := same_target_disjoint hL sb1 sc1 hBC
  refine ⟨dAB, dAC, dBC, ?_⟩
  have y12 : y₁ ≠ y₂ := by
    rintro rfl
    have : B ∈ ({A, C} : Finset (Finset V)) := by rw [← e₂, e₁]; simp
    simp [hAB.symm, hBC] at this
  have y13 : y₁ ≠ y₃ := by
    rintro rfl
    have : C ∈ ({A, B} : Finset (Finset V)) := by rw [← e₃, e₁]; simp
    simp [hAC.symm, hBC.symm] at this
  have y23 : y₂ ≠ y₃ := by
    rintro rfl
    have : C ∈ ({A, B} : Finset (Finset V)) := by rw [← e₃, e₂]; simp
    simp [hAC.symm, hBC.symm] at this
  have eP : pred x (bases x) {y₁, y₂} = {A, B, C} := by
    rw [pred_pair n₁.2 n₂.2, e₁, e₂]; ext; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  obtain ⟨Z1, z1, o1, k1⟩ := lost_part h (P := pred x (bases x) {y₁, y₂}) (by rw [eP]; simp) sa2 sa3 y23
  obtain ⟨Z2, z2, o2, k2⟩ := lost_part h (P := pred x (bases x) {y₁, y₂}) (by rw [eP]; simp) sb1 sb3 y13
  obtain ⟨Z3, z3, o3, k3⟩ := lost_part h (P := pred x (bases x) {y₁, y₂}) (by rw [eP]; simp) sc1 sc2 y12
  have c3 : (pred x (bases x) {y₁, y₂}).card = 3 := by rw [eP]; exact Finset.card_eq_three.2 ⟨A, B, C, hAB, hAC, hBC, rfl⟩
  have key := three_lost hj h hT c3 (Z := Z1 ∪ Z2 ∪ Z3) fun r hr => by
    rcases Finset.mem_union.1 hr with hr | hr
    · exact (Finset.mem_union.1 hr).elim (o1 r) (o2 r)
    · exact o3 r hr
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨dAC.mono z1 z3, dBC.mono z2 z3⟩), Finset.card_union_of_disjoint (dAB.mono z1 z2)] at key
  have cl : (({A, B, C} : Finset (Finset V)).filter (LooseBase (bases x))).card =
      (if LooseBase (bases x) A then 1 else 0) + ((if LooseBase (bases x) B then 1 else 0) + if LooseBase (bases x) C then 1 else 0) := by
    rw [Finset.card_filter, Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_pair hBC]
  omega

end ForcedCosts
