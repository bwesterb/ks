import ForcedOne.Prescribe
import ForcedOne.Statement

/-! # The neighbours of a forced one (math-model 037): at most sixteen active rays -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive SeventeenActive EighteenActive

namespace ForcedOne

variable {Y : Type} {y : Y → E} {u v : Y}

/-- A neighbour of a forced one is forced to 0. -/
theorem AlwaysOne.forced (h : AlwaysOne y u) (hne : v ≠ u) (ho : ⟪y v, y u⟫_ℝ = 0) : Forced y v :=
  fun c hc hv => hc.not_orth v hv u (h c hc) hne ho

theorem AlwaysOne.no (h : AlwaysOne y u) (hy : IsRays y) {c : Set Y}
    (c1 : ∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪y a, y b⟫_ℝ ≠ 0) (c2 : ∀ t ∈ bases y, ∃ a ∈ t, a ∈ c) : u ∈ c :=
  h c (isColouring_of hy c1 c2)

/-- **Math-model 037 for at most sixteen active rays**, given the enumerations at 15 and 16: a neighbour of a
forced one has at least seventeen active rays. -/
theorem seventeen_of_one (h : Enumeration) (h16 : OnlyOne16) (hy : IsRays y) (hu : AlwaysOne y u)
    (hne : v ≠ u) (ho : ⟪y v, y u⟫_ℝ = 0) [Fintype {w // Active y (y v) w}] :
    17 ≤ Fintype.card {w // Active y (y v) w} := by
  classical
  have hf := hu.forced hne ho
  have hg := (ghz_of_forced hy hf).active
  have h15 := h.1 _ _ _ _ hg fun w => w.2
  have hup : ⟪y u, y v⟫_ℝ = 0 := symm0 ho
  by_contra hlt
  have : Fintype.card {w // Active y (y v) w} = 15 ∨ Fintype.card {w // Active y (y v) w} = 16 := by omega
  rcases this with hc | hc
  · obtain ⟨l, hl, hP⟩ := h.2 _ _ _ _ hg (fun w => w.2) hc
    obtain ⟨c, c1, c2, c3⟩ := fifteen_prescribe hy.ne_zero hy.not_parallel (l := fun i => (l i).1) hP v
      (fun w hw _ => by
        obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ ⟨w, hw⟩)
        exact ⟨i, hi, (congrArg Subtype.val e).symm⟩) hup
    exact c3 (hu.no hy c1 c2)
  · rcases two_cases h h16 hg (fun w => w.2) hc (bases_active Set.subset_union_left) with
      ⟨w, -, l, hP, hl⟩ | ⟨l, hP, hl⟩
    · obtain ⟨c, c1, c2, c3⟩ := fifteen_prescribe hy.ne_zero hy.not_parallel (l := fun i => (l i).1) hP w.1
        (fun w' hw' hne => by
          obtain ⟨i, hi, e⟩ := hl ⟨w', hw'⟩ fun e => hne (congrArg Subtype.val e)
          exact ⟨i, hi, congrArg Subtype.val e⟩) hup
      exact c3 (hu.no hy c1 c2)
    · obtain ⟨c, c1, c2, c3⟩ := sixteen_prescribe hy.ne_zero hy.not_parallel (l := fun i => (l i).1) hP
        (fun i _ => (l i).2.1) (fun w' hw' => by
          obtain ⟨i, hi, e⟩ := hl ⟨w', hw'⟩
          exact ⟨i, hi, congrArg Subtype.val e⟩) hup
      exact c3 (hu.no hy c1 c2)

/-- With the enumeration at 15 alone: at least sixteen active rays. -/
theorem sixteen_of_one (h : Enumeration) (hy : IsRays y) (hu : AlwaysOne y u) (hne : v ≠ u)
    (ho : ⟪y v, y u⟫_ℝ = 0) [Fintype {w // Active y (y v) w}] : 16 ≤ Fintype.card {w // Active y (y v) w} := by
  classical
  have hg := (ghz_of_forced hy (hu.forced hne ho)).active
  have h15 := h.1 _ _ _ _ hg fun w => w.2
  by_contra hlt
  obtain ⟨l, hl, hP⟩ := h.2 _ _ _ _ hg (fun w => w.2) (by omega)
  obtain ⟨c, c1, c2, c3⟩ := fifteen_prescribe hy.ne_zero hy.not_parallel (l := fun i => (l i).1) hP v
    (fun w hw _ => by
      obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ ⟨w, hw⟩)
      exact ⟨i, hi, (congrArg Subtype.val e).symm⟩) (symm0 ho)
  exact c3 (hu.no hy c1 c2)

open Classical in
/-- **Every neighbour of a forced one has degree at most `n - 18`**, given the enumerations at 15 and 16. -/
theorem degree_add_18_of_one [Fintype Y] (h : Enumeration) (h16 : OnlyOne16) (hy : IsRays y)
    (hu : AlwaysOne y u) (hne : v ≠ u) (ho : ⟪y v, y u⟫_ℝ = 0) :
    (sides y v).card + 18 ≤ Fintype.card Y := by
  have h1 := seventeen_of_one h h16 hy hu hne ho
  have h2 := card_eq hy v
  omega

end ForcedOne
