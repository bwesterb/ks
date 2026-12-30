import TwoExtraEnds.Inside
import OneException.Lists
import TenRequired.Plug

/-!
# At least two extra ends on shared rays: main theorems

Math-model 041e.  No hypothesis is left open.  The statements are the `Prop`s of `Statement.lean`:

* `avoidEdge : AvoidEdge` (section 2), `Factor.lean`
* `twoEnds : TwoEnds`, `textForm : TextForm` (the theorem), `systemForm : SystemForm`

`no_exc` (`Inside.lean`) is the theorem for graphs; angles enter only through its hypotheses `Small` (ten bases, math-model 036)
and `Fixed` (seven bases and a fixed ray, math-model 025b).
-/

open Classical
open TriangleRules Exchange Cutting SharedDegree
open scoped InnerProductSpace

namespace TwoExtraEnds
variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- Two different bases share at most one ray. -/
theorem share (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (hne : A ≠ B) {u v : V}
    (n : u ≠ v) (h1 : u ∈ A) (h2 : v ∈ A) (h3 : u ∈ B) : v ∉ B := fun h4 =>
  hne (Cutting.base_eq hx (hT B hB) (hT A hA) n h3 h4 h1 h2)

/-- In a base there are two rays besides `v`. -/
theorem two_mates (hT : ∀ t ∈ T, IsBase x t) {C : Finset V} (hC : C ∈ T) {v : V} (hv : v ∈ C) :
    ∃ w₁ ∈ C, ∃ w₂ ∈ C, w₁ ≠ w₂ ∧ w₁ ≠ v ∧ w₂ ≠ v ∧ ⟪x v, x w₁⟫_ℝ = 0 ∧ ⟪x v, x w₂⟫_ℝ = 0 := by
  obtain ⟨w₁, h1, w₂, h2, n⟩ := Finset.one_lt_card.1 (by rw [Finset.card_erase_of_mem hv, (hT C hC).2]; norm_num : 1 < (C.erase v).card)
  obtain ⟨a1, a2⟩ := Finset.mem_erase.1 h1
  obtain ⟨b1, b2⟩ := Finset.mem_erase.1 h2
  exact ⟨w₁, a2, w₂, b2, n, a1, b1, ((hT C hC).1 hv a2 a1.symm).2, ((hT C hC).1 hv b2 b1.symm).2⟩

/-- **The theorem for lists of bases.** -/
theorem twoEnds : TwoEnds := fun {V} x T hx hT hn hu => by
  by_contra hno
  obtain ⟨A₀, hA0, B₀, hB0, n0, h, hhA, hhB, C₀, hC0, z, hzC, hzh, hhz, hzA, hzB⟩ :=
    shared_five TenRequired.colourPrice x T hx hT (by omega) hu
  have e0 : IsEnd x T h z := ⟨A₀, hA0, B₀, hB0, n0, hhA, hhB, ⟨C₀, hC0, hzC⟩, hhz, hzA, hzB⟩
  have uniq : ∀ v w, IsEnd x T v w → v = h ∧ w = z := fun v w e => by
    by_contra n
    exact hno ⟨v, w, h, z, fun e' => n (Prod.mk.inj e'), e, e0⟩
  have two : ∀ A ∈ T, ∀ B ∈ T, ∀ C ∈ T, ∀ v, v ∈ A → v ∈ B → v ∈ C → A = B ∨ A = C ∨ B = C := by
    intro A hA B hB C hC v h1 h2 h3
    by_contra! hcon
    obtain ⟨w₁, a1, w₂, a2, n, a3, a4, a5, a6⟩ := two_mates hT hC h3
    have k1 := uniq v w₁ ⟨A, hA, B, hB, hcon.1, h1, h2, ⟨C, hC, a1⟩, a5, share hx hT hC hA hcon.2.1.symm a3.symm h3 a1 h1,
      share hx hT hC hB hcon.2.2.symm a3.symm h3 a1 h2⟩
    have k2 := uniq v w₂ ⟨A, hA, B, hB, hcon.1, h1, h2, ⟨C, hC, a2⟩, a6, share hx hT hC hA hcon.2.1.symm a4.symm h3 a2 h1,
      share hx hT hC hB hcon.2.2.symm a4.symm h3 a2 h2⟩
    exact n (k1.2.trans k2.2.symm)
  have away : ∀ A ∈ T, h ∈ A → z ∉ A := fun A hA hh => by
    rcases two A₀ hA0 B₀ hB0 A hA h hhA hhB hh with e | e | e
    · exact absurd e n0
    · exact e ▸ hzA
    · exact e ▸ hzB
  refine no_exc (G := orthGraph x) (T := T) (h := h) (z := z)
    { square := square hx
      three := fun t ht => (hT t ht).2
      clique := fun t ht a ha b hb n => (hT t ht).1 ha hb n
      two := two
      only := fun A hA B hB n v h1 h2 C hC w hw e => ?_
      away := away
      shared := ⟨A₀, hA0, B₀, hB0, n0, hhA, hhB⟩
      private_z := fun ⟨A, hA, B, hB, n, h1, h2⟩ => hzh (uniq z h ⟨A, hA, B, hB, n, h1, h2, ⟨A₀, hA0, hhA⟩,
        by rw [real_inner_comm]; exact hhz, fun e => away A hA e h1, fun e => away B hB e h2⟩).1
      adj := ⟨hzh.symm, hhz⟩
      small := fun F hF hd h3 => small_31 (tenLoose_of TenRequired.colourPrice) hx hT F hF hd (by omega)
      fixed := fixed hx hT
      card := by unfold Partial.raysOf at hn; convert hn
      bad := fun ⟨c, h1, h2⟩ => ?_ }
  · by_contra! hcon
    have := uniq v w ⟨A, hA, B, hB, n, h1, h2, ⟨C, hC, hw⟩, e.2, hcon.1, hcon.2.1⟩
    exact hcon.2.2 this.1 this.2
  · obtain ⟨t, ht, h3⟩ := hu c fun a ha b hb hab e => h1 a ha b hb ⟨hab, e⟩
    obtain ⟨a, ha, hac⟩ := h2 t ht
    exact h3 a ha hac

/-- **The theorem in the words of the text.** -/
theorem textForm : TextForm := fun {V} _ x T hx hT hn hf hu => by
  obtain ⟨v, w, v', w', n, e, e'⟩ := twoEnds x T hx hT ((Finset.card_le_univ _).trans hn) hu
  unfold extra
  rw [← Finset.card_sigma]
  have key : ∀ v w, IsEnd x T v w → (⟨v, w⟩ : Σ _ : V, V) ∈ (Finset.univ.filter fun v => 2 ≤ (OneException.marked T v).card).sigma
      fun v => Finset.univ.filter fun w => w ≠ v ∧ ⟪x v, x w⟫_ℝ = 0 ∧ ∀ A ∈ T, v ∈ A → w ∉ A := by
    rintro v w ⟨A, hA, B, hB, n, h1, h2, -, h3, h4, h5⟩
    have hAB : ({A, B} : Finset (Finset V)) ⊆ OneException.marked T v := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact OneException.mem_marked.2 ⟨hA, h1⟩
      · exact OneException.mem_marked.2 ⟨hB, h2⟩
    have hc : ({A, B} : Finset (Finset V)).card = 2 := Finset.card_pair n
    have eq := Finset.eq_of_subset_of_card_le hAB (by rw [hc]; exact hf v)
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rw [← eq, hc], fun e => h4 (e ▸ h1), h3, fun X hX hvX => ?_⟩
    have : X ∈ OneException.marked T v := OneException.mem_marked.2 ⟨hX, hvX⟩
    rw [← eq] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  exact Finset.one_lt_card.2 ⟨_, key v w e, _, key v' w' e', fun h => n (by cases h; rfl)⟩

/-- A ray with two different extra ends has degree at least six. -/
theorem six_le_degree [Fintype V] (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) {v w w' : V} (n : w ≠ w') (e : IsEnd x T v w)
    (e' : IsEnd x T v w') : 6 ≤ degree x v := by
  obtain ⟨A, hA, B, hB, nAB, vA, vB, -, h1, h2, h3⟩ := e
  -- two different neighbours outside `A` and `B`
  obtain ⟨u, u', nu, o1, o2, a1, a2, b1, b2⟩ : ∃ u u', u ≠ u' ∧ ⟪x v, x u⟫_ℝ = 0 ∧ ⟪x v, x u'⟫_ℝ = 0 ∧ u ∉ A ∧ u' ∉ A ∧ u ∉ B ∧ u' ∉ B := by
    by_cases g : w' ∉ A ∧ w' ∉ B
    · obtain ⟨-, -, -, -, -, -, -, -, h4, -, -⟩ := e'
      exact ⟨w, w', n, h1, h4, h2, g.1, h3, g.2⟩
    · obtain ⟨A', hA', B', hB', n', vA', vB', -, -, h5, h6⟩ := e'
      obtain ⟨C, hC, vC, n1, n2⟩ : ∃ C ∈ T, v ∈ C ∧ C ≠ A ∧ C ≠ B := by
        by_contra! hcon
        have k1 := hcon A' hA' vA'
        have k2 := hcon B' hB' vB'
        by_cases c1 : A' = A <;> by_cases c2 : B' = A
        · exact n' (c1.trans c2.symm)
        · exact g ⟨c1 ▸ h5, k2 c2 ▸ h6⟩
        · exact g ⟨c2 ▸ h6, k1 c1 ▸ h5⟩
        · exact n' ((k1 c1).trans (k2 c2).symm)
      obtain ⟨u, c1, u', c2, nu, c3, c4, c5, c6⟩ := two_mates hT hC vC
      exact ⟨u, u', nu, c5, c6, share hx hT hC hA n1 c3.symm vC c1 vA, share hx hT hC hA n1 c4.symm vC c2 vA,
        share hx hT hC hB n2 c3.symm vC c1 vB, share hx hT hC hB n2 c4.symm vC c2 vB⟩
  have hd : Disjoint (A.erase v) (B.erase v) := Finset.disjoint_left.2 fun r h1 h2 =>
    share hx hT hA hB nAB (Finset.mem_erase.1 h1).1.symm vA (Finset.mem_erase.1 h1).2 vB (Finset.mem_erase.1 h2).2
  have e : (insert u (insert u' (A.erase v ∪ B.erase v))).card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [a1, b1, nu]), Finset.card_insert_of_notMem (by simp [a2, b2]),
      Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem vA, Finset.card_erase_of_mem vB, (hT A hA).2, (hT B hB).2]
  rw [← e]
  refine Finset.card_le_card fun r hr => ?_
  rw [Set.mem_toFinset]
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase] at hr
  rcases hr with rfl | rfl | ⟨c1, c2⟩ | ⟨c1, c2⟩
  · exact ⟨fun e => a1 (e ▸ vA), o1⟩
  · exact ⟨fun e => a2 (e ▸ vA), o2⟩
  · exact ⟨c1, ((hT A hA).1 vA c2 c1.symm).2⟩
  · exact ⟨c1, ((hT B hB).1 vB c2 c1.symm).2⟩

/-- **Kochen-Specker systems on at most 30 rays.** -/
theorem systemForm : SystemForm := fun {V} _ x hx hn => by
  intro Shared
  have hr : IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  have hT : ∀ t ∈ bases x, IsBase x t := fun t ht => mem_bases.1 ht
  obtain ⟨v, w, v', w', n, e, e'⟩ := twoEnds x (bases x) hr hT ((Finset.card_le_univ _).trans hn) fun c hc => by
    obtain ⟨u, v, w, n1, n2, n3, o1, o2, o3, u1, u2, u3⟩ := hx.uncolourable c hc
    refine ⟨{u, v, w}, mem_bases.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨⟨n1, o1⟩, ⟨n2, o2⟩, ⟨n3, o3⟩⟩), fun a ha => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have sh : ∀ v w, IsEnd x (bases x) v w → Shared v ∧ 5 ≤ degree x v := fun v w ⟨A, hA, B, hB, n, h1, h2, ⟨C, hC, h3⟩, h4, h5, h6⟩ =>
    ⟨⟨A, B, hT A hA, hT B hB, n, h1, h2⟩, (OneException.five_le_degree hr hT ⟨A, hA, B, hB, n, h1, h2, C, hC, w, h3, h4, h5, h6⟩).2⟩
  by_cases hv : v = v'
  · subst hv
    exact Or.inr ⟨v, (sh v w e).1, six_le_degree hr hT (fun h => n (by rw [h])) e e'⟩
  · exact Or.inl ⟨v, v', hv, (sh v w e).1, (sh v' w' e').1, (sh v w e).2, (sh v' w' e').2⟩

end TwoExtraEnds
