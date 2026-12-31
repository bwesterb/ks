import CommonMate.Sum

/-!
# Inequality (4) of math-model 056aa, section 4

`{v, y, u}` is a base with `y` at a right angle to `o` and `u`, `v` active (a "pair context" with the endpoint `u`).  If `u` has contact
degree at most one, then `r(v) + k(v) ≤ T - 4 - r(o) + [o, y are mates]`; at `T = 12`, `r(o) = 3` this is `5 + a`.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies TwoThreefold
open QuadrantSwitches (CannotBeZero ks_cannotBeZero)

namespace CommonMate

variable {V : Type} [Fintype V] {x : V → E} {o v y z w u : V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-- A ray `s` outside the base `{v, y, u}` that adds something to `k(u)` gives an active contact at `u`. -/
lemma contact_of (hx : IsRays x) (hB : {v, y, u} ∈ bases G) (oy : (G).Adj o y) (au : Act G o u) (av : Act G o v) {s : V}
    (us : (G).Adj u s) (n1 : s ≠ v) (n2 : s ≠ y) (c : cost G u s ≠ 0) : Contact G o u s := by
  obtain ⟨vy, vu, yu⟩ := triad hB
  rw [cost_eq (sq hx) us] at c
  obtain ⟨S, hS⟩ := Finset.card_ne_zero.1 c
  obtain ⟨S1, S2, S3⟩ := Finset.mem_filter.1 hS
  have as : Act G o s := ⟨by rintro rfl; exact au.2 us.symm, fun a => n2 (normal_unique hx au.1 oy yu.symm a us)⟩
  refine ⟨us, au, as, _, hB, S, S1, ?_, fun oS => as.2 ((mem_bases.1 S1).1 o oS s S2 as.1.symm), by simp, S2, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨av.1.symm, oy.ne, au.1.symm⟩
  · rw [Finset.disjoint_left]
    intro g g1 g2
    have gu : u ≠ g := by rintro rfl; exact S3 g2
    have gs : s ≠ g := by
      rintro rfl
      simp only [Finset.mem_insert, Finset.mem_singleton] at g1
      rcases g1 with q | q | q
      exacts [n1 q, n2 q, us.ne' q]
    have := close (sq hx) hB (y := u) (by simp) g1 gu us.symm ((mem_bases.1 S1).1 s S2 g g2 gs)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with q | q | q
    exacts [n1 q, n2 q, us.ne' q]

/-- **056aa, inequality (4)**, for every number `T` of bases and every `r(o)`. -/
theorem low_contact (h : IsKS x) (hB : {v, y, u} ∈ bases G) (oy : (G).Adj o y) (au : Act G o u) (av : Act G o v)
    (low : contactDeg G o u ≤ 1) :
    mul G v + load G v + mul G o + 4 ≤ (bases G).card + if Together G o y then 1 else 0 := by
  have hx := (ks_cannotBeZero h v).1
  obtain ⟨vy, vu, yu⟩ := triad hB
  have b := second_inequality h (act_symm av)
  have c := le_max_left (load G v) (load G o)
  have e := (both_eq hx (act_symm av)).2 y vy oy
  rw [if_pos (tog hB (by simp) (by simp))] at e
  by_contra hc
  have t : Tight G v o := (tight_iff hx).2 (by omega)
  obtain ⟨-, -, u₁, u₂, b0, b1, b2, b3, b4, b5, b6, b7, b8, -⟩ := tight_mate hx (ks_cannotBeZero h v).2 (act_symm av) hB vy vu yu oy t
  have c1 := contact_of hx hB oy au av b1 b3 b4 (by omega)
  have c2 := contact_of hx hB oy au av b2 b5 b6 (by omega)
  have : ({u₁, u₂} : Finset V).card ≤ contactDeg G o u := Finset.card_le_card fun q hq => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, c1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, c2⟩]
  rw [Finset.card_pair b0] at this
  omega

/-- **056aa (4) at twelve bases**, `r(o) = 3`: `r(v) + k(v) ≤ 5 + a`. -/
theorem low_contact_twelve (h : IsKS x) (h12 : (bases G).card = 12) (h3 : mul G o = 3) (hB : {v, y, u} ∈ bases G) (oy : (G).Adj o y)
    (au : Act G o u) (av : Act G o v) (low : contactDeg G o u = 1) : mul G v + load G v ≤ 5 + if Together G o y then 1 else 0 := by
  have := low_contact h hB oy au av low.le
  omega

end CommonMate
