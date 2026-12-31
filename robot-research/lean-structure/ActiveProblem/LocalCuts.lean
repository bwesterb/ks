import ActiveProblem.Main

/-!
# The two local cuts of 056bf, section 2

Both hold for every Kochen-Specker system, any number `T` of bases and any pole `o`; the text has `T = 12`, `r(o) = 3`, `k(o) = 4`.  The table of 056bf section 1
and its search are NOT formalised.
-/

open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports
open QuadrantSwitches (ks_cannotBeZero)

namespace ActiveProblem

variable {V : Type} [Fintype V] {x : V → E} {o : V}

local notation "𝔾" => orthGraph x

/-- **Cut (1) in general.**  Let `r(o) + r(u) + k(o) + 4 = T + 1` and let no mate of the active ray `u` be at a right angle to `o` ("all bases of `u` are full").
Then `k_F(u) + 2 ≤ k(o)` for every set `F` of right angles between active rays. -/
theorem cut_full_general (hK : IsKS x) (F : SimpleGraph V) (hF : ActivePairs 𝔾 o F) {u : V} (au : Act 𝔾 o u)
    (e : mul 𝔾 o + mul 𝔾 u + load 𝔾 o + 4 = (bases 𝔾).card + 1) (full : ∀ y, Mate 𝔾 u y → ¬(𝔾).Adj o y) : loadF 𝔾 o F u + 2 ≤ load 𝔾 o := by
  have hx := (ks_cannotBeZero hK o).1
  have s := second_inequality hK au
  have m1 := le_max_left (load 𝔾 o) (load 𝔾 u)
  have m2 := le_max_right (load 𝔾 o) (load 𝔾 u)
  obtain ⟨y, oy, uy⟩ : ∃ y, (𝔾).Adj o y ∧ (𝔾).Adj u y := by
    by_contra n
    push Not at n
    have := (both_eq hx au).1 n
    omega
  have nt : ¬Together 𝔾 u y := fun t => full y ⟨uy, t⟩ oy
  have b := (both_eq hx au).2 y oy uy
  rw [ite_eq_right nt] at b
  have ty : Together 𝔾 o y := by
    by_contra n
    rw [ite_eq_right n] at b
    omega
  rw [ite_eq_left ty] at b
  have T1 : Tight 𝔾 o u := (tight_iff hx).2 (by omega)
  have lt : load 𝔾 u < load 𝔾 o := by
    by_contra n
    have T2 : Tight 𝔾 u o := (tight_iff hx).2 (by rw [both_symm]; omega)
    obtain ⟨t, ht, t1, t2⟩ := ty
    obtain ⟨w, rfl⟩ : ∃ w, t = {o, y, w} := by
      have c := (mem_bases.1 ht).2
      have c2 : ((t.erase o).erase y).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨oy.ne', t2⟩), Finset.card_erase_of_mem t1, c]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 c2
      refine ⟨w, ?_⟩
      rw [← hw, Finset.insert_erase (Finset.mem_erase.2 ⟨oy.ne', t2⟩), Finset.insert_erase t1]
    have l := (equality_loads hx (ks_cannotBeZero hK o).2 au ht uy T1).1
    have c0 : ∀ q ∈ Finset.univ.filter (fun q => (𝔾).Adj y q), q ∉ ({o, u} : Finset V) → TwoThreefold.cost 𝔾 y q = 0 := fun q hq n => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n
      have := equality_extra hx (ks_cannotBeZero hK u).2 (act_symm au) ⟨uy, nt⟩ oy T2 (Finset.mem_filter.1 hq).2 n.2 n.1
      unfold TwoThreefold.cost
      split_ifs with h
      · rcases this with h | h <;> omega
      · rcases this with h' | h'
        exacts [absurd h'.1 h, h']
    have sum : load 𝔾 y = TwoThreefold.cost 𝔾 y o + TwoThreefold.cost 𝔾 y u := by
      unfold load
      rw [← Finset.sum_subset (s₁ := {o, u}) (fun q hq => ?_) c0, Finset.sum_pair au.1.symm]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      exacts [Finset.mem_filter.2 ⟨Finset.mem_univ _, oy.symm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, uy.symm⟩]
    have co : TwoThreefold.cost 𝔾 y o = mul 𝔾 o - 1 := by
      unfold TwoThreefold.cost; exact ite_eq_left ⟨_, ht, t2, t1⟩
    omega
  have y1 := together_mul ty
  have d : loadF 𝔾 o F u + mul 𝔾 y ≤ load 𝔾 u := loadF_drop F uy (by
    unfold TwoThreefold.cost
    rw [ite_eq_right nt, ite_eq_right nt, ite_eq_right (fun h => (hF _ _ h).2.2.2 oy)]
    omega)
  omega

/-- **Cut (1) of 056bf**: `k(X) = 4`, `u` active, in two bases, both full: `k_F(u) ≤ 2`. -/
theorem cut_full (S : Setting x o) (h4 : load 𝔾 o = 4) (F : SimpleGraph V) (hF : ActivePairs 𝔾 o F) {u : V} (au : Act 𝔾 o u) (h2 : mul 𝔾 u = 2)
    (full : ∀ y, Mate 𝔾 u y → ¬(𝔾).Adj o y) : loadF 𝔾 o F u ≤ 2 := by
  have := cut_full_general S.ks F hF au (by rw [S.twelve, S.three]; omega) full
  omega

/-- **Cut (2) in general.**  Let `{u, h, w}` be a base with `u` active, `h` an EXTRA neighbour of `o`, and `T < r(u) + r(w) + r(o) + k(o) + 3`.  Then the bound
`r(u) + k_F(u) ≤ T - 4 - r(o) + 1` is not attained at `u`. -/
theorem cut_slot_general (hK : IsKS x) (F : SimpleGraph V) (hF : ActivePairs 𝔾 o F) {u h w : V} (au : Act 𝔾 o u) (hB : {u, h, w} ∈ bases 𝔾)
    (oh : Extra 𝔾 o h) (big : (bases 𝔾).card < mul 𝔾 u + mul 𝔾 w + mul 𝔾 o + load 𝔾 o + 3) :
    mul 𝔾 u + loadF 𝔾 o F u + mul 𝔾 o + 4 ≤ (bases 𝔾).card := by
  have hx := (ks_cannotBeZero hK u).1
  have a := act_symm au
  have r := reduced_bound hK F hF a
  have e1 : eps 𝔾 o u ≤ 1 := by unfold eps; split_ifs <;> omega
  by_contra n
  obtain ⟨uh, -, -⟩ := triad hB
  have b := (both_eq hx a).2 h uh oh.1
  rw [ite_eq_left (tog hB (by simp) (by simp)), ite_eq_right oh.2] at b
  have s := second_inequality hK a
  have m := le_max_left (load 𝔾 u) (load 𝔾 o)
  have l := @loadF_le V _ 𝔾 o F u
  have l2 := (equality_loads hx (ks_cannotBeZero hK u).2 a hB oh.1 ((tight_iff hx).2 (by omega))).1
  have c : TwoThreefold.cost 𝔾 h o = mul 𝔾 o := by
    unfold TwoThreefold.cost; exact ite_eq_right fun t => oh.2 (together_symm t)
  have p := pair_load_bound hK oh.1 oh.2
  have u1 := together_mul (tog hB (by simp : u ∈ _) (by simp : h ∈ _))
  have w1 := together_mul (tog hB (by simp : w ∈ _) (by simp : h ∈ _))
  omega

/-- **Cut (2) of 056bf**: `k(X) = 4`, `h` an extra neighbour of `X` in the base `{u, h, w}`, exactly one (or both) of `u`, `w` in two bases:
`r(u) + k_F(u) ≤ 5`. -/
theorem cut_slot (S : Setting x o) (h4 : load 𝔾 o = 4) (F : SimpleGraph V) (hF : ActivePairs 𝔾 o F) {u h w : V} (au : Act 𝔾 o u) (hB : {u, h, w} ∈ bases 𝔾)
    (oh : Extra 𝔾 o h) (q : 3 ≤ mul 𝔾 u + mul 𝔾 w) : mul 𝔾 u + loadF 𝔾 o F u ≤ 5 := by
  have := cut_slot_general S.ks F hF au hB oh (by rw [S.twelve, S.three]; omega)
  rw [S.twelve, S.three] at this
  omega

end ActiveProblem
