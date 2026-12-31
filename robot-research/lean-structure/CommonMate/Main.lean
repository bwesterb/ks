import CommonMate.Core

/-!
# A pair bound with the exact charge for each common mate: main theorems (math-model 056y, sections 1 to 3)

`x : V → E` is a finite set of different rays (`IsRays x`), `v` a ray that cannot be zero (`CannotBeZero x v`; in a Kochen-Specker
system every ray: `ks_cannotBeZero`), `z` another ray, not at a right angle to `v` (`Act (orthGraph x) v z`).
`a = both (orthGraph x) v z`, `T = (bases (orthGraph x)).card`.  Nothing is assumed about rays in no base.
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies TwoThreefold
open QuadrantSwitches (CannotBeZero ks_cannotBeZero allBases untouched mult)

namespace CommonMate

variable {V : Type} [Fintype V] {x : V → E} {v y z w u : V}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! ### Inequality (1) -/

/-- **`t(v) = T - r(v) - k(v)`** -/
theorem untouched_count (hx : IsRays x) (v : V) : (free G v).card + (load G v + mul G v) = (bases G).card := t_eq (sq hx) v

/-- **"Each basis missing `v` contains at most one neighbour of `v`."** -/
theorem one_neighbour (hx : IsRays x) {s : Finset V} (hs : s ∈ bases G) (hv : v ∉ s) {a b : V} (ha : a ∈ s) (hb : b ∈ s)
    (va : (G).Adj v a) (vb : (G).Adj v b) : a = b := by
  by_contra n; exact hv (close (sq hx) hs ha hb n va vb)

/-- **The first inequality of (1)**: `t(v) ≥ r(z) + 4 - a`, if only `v` cannot be zero.  All placements of the common perpendicular. -/
theorem first_inequality (hx : IsRays x) (hv : CannotBeZero x v) (h : Act G v z) : mul G z + 4 ≤ (free G v).card + both G v z :=
  first hx hv h

/-- The value of `a` for each placement of the common perpendicular `y`. -/
theorem both_eq (hx : IsRays x) (h : Act G v z) :
    ((∀ y, (G).Adj v y → ¬(G).Adj z y) → both G v z = 0) ∧
    ∀ y, (G).Adj v y → (G).Adj z y → both G v z = (if Together G v y then 1 else 0) + if Together G z y then 1 else 0 := by
  refine ⟨fun hn => ?_, fun y h1 h2 => ?_⟩
  · rw [both, share_none hn, share_none fun y a b => hn y b a]
  · rw [both, share_eq hx h h1 h2, share_eq hx (act_symm h) h2 h1]

/-- **The second inequality of (1)**: `r(v) + r(z) + max(k(v), k(z)) ≤ T - 4 + a` in a Kochen-Specker system. -/
theorem second_inequality (h : IsKS x) (hz : Act G v z) :
    mul G v + mul G z + max (load G v) (load G z) + 4 ≤ (bases G).card + both G v z := by
  have hx := (ks_cannotBeZero h v).1
  have a := first hx (ks_cannotBeZero h v).2 hz
  have b := first hx (ks_cannotBeZero h z).2 (act_symm hz)
  have c := untouched_count hx v
  have d := untouched_count hx z
  rw [both_symm] at b
  rcases le_total (load G v) (load G z) with e | e
  · rw [max_eq_right e]; omega
  · rw [max_eq_left e]; omega

/-- `Tight` is equality in the second inequality at the end `v`: `r(v) + r(z) + k(v) = T - 4 + a`. -/
theorem tight_iff (hx : IsRays x) : Tight G v z ↔ mul G v + mul G z + load G v + 4 = (bases G).card + both G v z := by
  have := untouched_count hx v
  unfold Tight; omega

/-! ### Section 2: equality -/

/-- **Equality, `y` an extra neighbour of `v`**: every neighbour of `y` other than `v`, `z` is a private mate of `y` (or lies in no base). -/
theorem equality_extra (hx : IsRays x) (hv : CannotBeZero x v) (h : Act G v z) (h1 : Extra G v y) (h2 : (G).Adj z y) (e : Tight G v z)
    (hu : (G).Adj y u) (n1 : u ≠ v) (n2 : u ≠ z) : (Together G y u ∧ mul G u = 1) ∨ mul G u = 0 :=
  cost_zero.1 (tight_extra hx hv h h1 h2 e n1 n2 hu)

lemma triad (hB : ({v, y, w} : Finset V) ∈ bases G) : (G).Adj v y ∧ (G).Adj v w ∧ (G).Adj y w :=
  SimpleGraph.is3Clique_triple_iff.1 (SimpleGraph.mem_cliqueFinset_iff.1 hB)

lemma tog {s : Finset V} (hs : s ∈ bases G) (a : v ∈ s) (b : u ∈ s) : Together G v u := ⟨s, hs, a, b⟩

/-- **Equality, `y` a mate of `v`** with base `B = {v, y, w}`:
1. every base contains a neighbour of a member of `B` (so it meets `B` or has a perpendicular contact with it);
2. outside `B` and `z`, exactly one neighbour of `y` adds something to `k(y)`: a mate in two bases or a private extra neighbour;
3. outside `B`, exactly two neighbours of `w` add something to `k(w)`, each of these two kinds;
4. all other neighbours of `y` or `w` outside `B` are private mates (or lie in no base). -/
theorem equality_mate (hx : IsRays x) (hv : CannotBeZero x v) (h : Act G v z) (hB : {v, y, w} ∈ bases G) (h2 : (G).Adj z y)
    (e : Tight G v z) :
    (∀ s ∈ bases G, ∃ q ∈ ({v, y, w} : Finset V), ∃ u ∈ s, (G).Adj q u) ∧
    (∃ u, (G).Adj y u ∧ u ≠ v ∧ u ≠ w ∧ u ≠ z ∧ ((Together G y u ∧ mul G u = 2) ∨ (¬Together G y u ∧ mul G u = 1)) ∧
      ∀ u', (G).Adj y u' → u' ≠ v → u' ≠ w → u' ≠ z → u' ≠ u → (Together G y u' ∧ mul G u' = 1) ∨ mul G u' = 0) ∧
    ∃ u₁ u₂, u₁ ≠ u₂ ∧ (G).Adj w u₁ ∧ (G).Adj w u₂ ∧ u₁ ≠ v ∧ u₁ ≠ y ∧ u₂ ≠ v ∧ u₂ ≠ y ∧
      ((Together G w u₁ ∧ mul G u₁ = 2) ∨ (¬Together G w u₁ ∧ mul G u₁ = 1)) ∧
      ((Together G w u₂ ∧ mul G u₂ = 2) ∨ (¬Together G w u₂ ∧ mul G u₂ = 1)) ∧
      ∀ u', (G).Adj w u' → u' ≠ v → u' ≠ y → u' ≠ u₁ → u' ≠ u₂ → (Together G w u' ∧ mul G u' = 1) ∨ mul G u' = 0 := by
  obtain ⟨vy, vw, yw⟩ := triad hB
  have := tight_mate hx hv h hB vy vw yw h2 e
  simp only [cost_zero, cost_one] at this
  refine ⟨fun s hs => ?_, this.2⟩
  by_cases f : s ∈ free G v
  · obtain ⟨u, hu, a | a⟩ := this.1 s f
    exacts [⟨y, by simp, u, hu, a⟩, ⟨w, by simp, u, hu, a⟩]
  · rw [mem_free] at f
    push Not at f
    obtain ⟨u, hu, a⟩ := f hs
    exact ⟨v, by simp, u, hu, a⟩

/-- **The loads at `y` and `w`**, equality with `y` a mate of `v`: `k(y) = (r(v)-1) + (r(w)-1) + (what z adds) + 1` and
`k(w) = (r(v)-1) + (r(y)-1) + 2`. -/
theorem equality_loads (hx : IsRays x) (hv : CannotBeZero x v) (h : Act G v z) (hB : {v, y, w} ∈ bases G) (h2 : (G).Adj z y)
    (e : Tight G v z) : load G y = (mul G v - 1) + (mul G w - 1) + cost G y z + 1 ∧ load G w = (mul G v - 1) + (mul G y - 1) + 2 := by
  obtain ⟨vy, vw, yw⟩ := triad hB
  obtain ⟨-, ⟨u, a1, a2, a3, a4, a5, a6⟩, u₁, u₂, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := tight_mate hx hv h hB vy vw yw h2 e
  have c : ∀ {a b : V}, a ∈ ({v, y, w} : Finset V) → b ∈ ({v, y, w} : Finset V) → cost G a b = mul G b - 1 := fun ha hb =>
    if_pos ⟨_, hB, ha, hb⟩
  have zw : z ≠ w := by rintro rfl; exact h.2 vw
  constructor
  · have : load G y = ∑ q ∈ ({v, w, z, u} : Finset V), cost G y q := by
      symm
      refine Finset.sum_subset (fun q hq => ?_) fun q hq nq => ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter]
        rcases hq with rfl | rfl | rfl | rfl
        exacts [⟨Finset.mem_univ _, vy.symm⟩, ⟨Finset.mem_univ _, yw⟩, ⟨Finset.mem_univ _, h2.symm⟩, ⟨Finset.mem_univ _, a1⟩]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nq
        exact a6 q (Finset.mem_filter.1 hq).2 nq.1 nq.2.1 nq.2.2.1 nq.2.2.2
    rw [this, Finset.sum_insert (by simp [vw.ne, h.1.symm, a2.symm]), Finset.sum_insert (by simp [zw.symm, a3.symm]),
      Finset.sum_pair a4.symm, a5, c (by simp) (by simp), c (by simp) (by simp)]
    ring
  · have : load G w = ∑ q ∈ ({v, y, u₁, u₂} : Finset V), cost G w q := by
      symm
      refine Finset.sum_subset (fun q hq => ?_) fun q hq nq => ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [Finset.mem_filter]
        rcases hq with rfl | rfl | rfl | rfl
        exacts [⟨Finset.mem_univ _, vw.symm⟩, ⟨Finset.mem_univ _, yw.symm⟩, ⟨Finset.mem_univ _, b1⟩, ⟨Finset.mem_univ _, b2⟩]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at nq
        exact b9 q (Finset.mem_filter.1 hq).2 nq.1 nq.2.1 nq.2.2.1 nq.2.2.2
    rw [this, Finset.sum_insert (by simp [vy.ne, b3.symm, b5.symm]), Finset.sum_insert (by simp [b4.symm, b6.symm]),
      Finset.sum_pair b0, b7, b8, c (by simp) (by simp), c (by simp) (by simp)]
    ring

/-! ### The remarks on `t(v) = 5` and `t(v) ≥ 6` -/

/-- A ray of multiplicity `t(v) - 2` has a common mate with `v`, and equality holds; a larger multiplicity does not occur. -/
theorem high_common_mate (hx : IsRays x) (hv : CannotBeZero x v) (h : Act G v z) :
    mul G z + 2 ≤ (free G v).card ∧ (mul G z + 2 = (free G v).card → (∃ y, Mate G v y ∧ Mate G z y) ∧ Tight G v z) := by
  have a := first hx hv h
  have b := share_le (x := x) v z
  have c := share_le (x := x) z v
  unfold both at a
  refine ⟨by omega, fun e => ?_⟩
  have b1 : share G v z = 1 := by omega
  have c1 : share G z v = 1 := by omega
  refine ⟨?_, by unfold Tight both; omega⟩
  unfold share at b1 c1
  split_ifs at b1 with b2
  split_ifs at c1 with c2
  obtain ⟨y, m, o⟩ := b2
  obtain ⟨y', m', o'⟩ := c2
  exact ⟨y, m, normal_unique hx h.1 m.1 o o' m'.1 ▸ m'⟩

/-- **Different such rays use different bases of `v`**: at most `r(v)` rays not at a right angle to `v` lie in `t(v) - 2` bases (`t(v) ≥ 5`). -/
theorem high_le_mul (hx : IsRays x) (hv : CannotBeZero x v) (h5 : 5 ≤ (free G v).card) :
    (Finset.univ.filter fun z => Act G v z ∧ mul G z + 2 = (free G v).card).card ≤ mul G v := by
  have key : ∀ z, Act G v z ∧ mul G z + 2 = (free G v).card →
      ∃ s, (s ∈ bases G ∧ v ∈ s) ∧ ∃ y ∈ s, Mate G v y ∧ (G).Adj z y := by
    rintro z ⟨h, e⟩
    obtain ⟨⟨y, m, m'⟩, -⟩ := (high_common_mate hx hv h).2 e
    obtain ⟨-, s, hs, a, b⟩ := id m
    exact ⟨s, ⟨hs, a⟩, y, b, m, m'.1⟩
  choose! f hf hy using key
  refine Finset.card_le_card_of_injOn f (fun z hz => ?_) fun z hz z' hz' e => ?_
  · exact Finset.mem_filter.2 (hf z (Finset.mem_filter.1 hz).2)
  · have hz := (Finset.mem_filter.1 hz).2
    have hz' := (Finset.mem_filter.1 hz').2
    obtain ⟨y, ys, m, o⟩ := hy z hz
    obtain ⟨y', ys', m', o'⟩ := hy z' hz'
    obtain ⟨hs, vs⟩ := hf z hz
    rw [← e] at ys'
    by_contra n
    obtain ⟨w, ew, vy, vw, yw⟩ := mem_pair hs vs ys m.1.ne
    rw [ew] at hs ys'
    have c := tight_mate hx hv hz.1 hs vy vw yw o ((high_common_mate hx hv hz.1).2 hz.2).2
    have big : 2 ≤ mult x (allBases x) (x v) z' := by
      have := mult_share hx hz'.1
      have := share_le (x := x) z' v
      omega
    have zw : z' ≠ w := by rintro rfl; exact hz'.1.2 vw
    have zy : z' ≠ y := by rintro rfl; exact hz'.1.2 vy
    simp only [Finset.mem_insert, Finset.mem_singleton] at ys'
    rcases ys' with rfl | rfl | rfl
    · exact m'.1.ne rfl
    · rw [mult_cost hx hz'.1 vy o'] at big
      obtain ⟨-, ⟨u, a1, a2, a3, a4, a5, a6⟩, -⟩ := c
      by_cases q : z' = u
      · subst q; omega
      · have := a6 z' o'.symm hz'.1.1 zw (Ne.symm n) q; omega
    · rw [mult_cost hx hz'.1 vw o'] at big
      obtain ⟨-, -, u₁, u₂, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := c
      by_cases q : z' = u₁
      · subst q; omega
      by_cases q' : z' = u₂
      · subst q'; omega
      have := b9 z' o'.symm hz'.1.1 zy q q'; omega

/-- **`t(v) = 5`**: no ray `z` not at a right angle to `v` lies in more than three bases; those in three have a common mate with `v`,
and there are at most `min(2, r(v))` of them. -/
theorem five (hx : IsRays x) (hv : CannotBeZero x v) (h5 : (free G v).card = 5) :
    (∀ z, Act G v z → mul G z ≤ 3 ∧ (mul G z = 3 → ∃ y, Mate G v y ∧ Mate G z y)) ∧
    (Finset.univ.filter fun z => Act G v z ∧ mul G z = 3).card ≤ min 2 (mul G v) := by
  refine ⟨fun z h => ⟨?_, fun e => ?_⟩, le_min ?_ ?_⟩
  · have := (high_common_mate hx hv h).1; omega
  · exact ((high_common_mate hx hv h).2 (by omega)).1
  · refine le_trans (Finset.card_le_card fun z hz => ?_) (QuadrantSwitches.five_untouched hx hv (by rw [← free_eq hx, h5])).2.2
    obtain ⟨-, h, e⟩ := Finset.mem_filter.1 hz
    have := mult_share hx h
    have := share_le (x := x) z v
    have := QuadrantSwitches.multiplicity hx hv z
    rw [← free_eq hx] at this
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq]
    omega
  · refine le_trans (Finset.card_le_card fun z hz => ?_) (high_le_mul hx hv h5.ge)
    obtain ⟨-, h, e⟩ := Finset.mem_filter.1 hz
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h, by omega⟩

/-- **`t(v) ≥ 6`**: at most one ray not at a right angle to `v` lies in `t(v) - 2` bases (and none in more: `high_common_mate`). -/
theorem six (hx : IsRays x) (hv : CannotBeZero x v) (h6 : 6 ≤ (free G v).card) :
    (Finset.univ.filter fun z => Act G v z ∧ mul G z + 2 = (free G v).card).card ≤ 1 := by
  refine Finset.card_le_one.2 fun z hz z' hz' => ?_
  have key : ∀ z, Act G v z ∧ mul G z + 2 = (free G v).card →
      mult x (allBases x) (x v) z + 3 = (untouched x (allBases x) (x v)).card := by
    rintro z ⟨h, e⟩
    have := mult_share hx h
    have := share_le (x := x) z v
    have := QuadrantSwitches.multiplicity hx hv z
    rw [← free_eq hx] at this ⊢
    omega
  exact QuadrantSwitches.multiplicity_unique hx hv (by rwa [← free_eq hx]) (key z (Finset.mem_filter.1 hz).2) (key z' (Finset.mem_filter.1 hz').2)

/-! ### Section 3: both ends -/

/-- **If `a = 1`, equality cannot hold at both ends.** -/
theorem one_end (hx : IsRays x) (hv : CannotBeZero x v) (hz : CannotBeZero x z) (h : Act G v z) (a1 : both G v z = 1) :
    ¬(Tight G v z ∧ Tight G z v) := by
  have main : ∀ v z : V, CannotBeZero x v → CannotBeZero x z → Act G v z → share G v z = 1 → share G z v = 0 →
      Tight G v z → Tight G z v → False := by
    intro v z hv hz h s1 s0 e e'
    unfold share at s1
    split_ifs at s1 with s2
    obtain ⟨y, m, o⟩ := s2
    have ex : Extra G z y := ⟨o, fun t => by rw [share_eq hx (act_symm h) o m.1, if_pos t] at s0; exact one_ne_zero s0⟩
    obtain ⟨-, s, hs, a, b⟩ := id m
    obtain ⟨w, rfl, vy, vw, yw⟩ := mem_pair hs a b m.1.ne
    obtain ⟨-, ⟨u, a1, a2, a3, a4, a5, a6⟩, -⟩ := tight_mate hx hv h hs vy vw yw o e
    have := tight_extra hx hz (act_symm h) ex vy e' a4 a2 a1
    omega
  rintro ⟨e, e'⟩
  have b := share_le (x := x) v z
  have c := share_le (x := x) z v
  unfold both at a1
  rcases (by omega : share G v z = 1 ∧ share G z v = 0 ∨ share G z v = 1 ∧ share G v z = 0) with ⟨p, q⟩ | ⟨p, q⟩
  · exact main v z hv hz h p q e e'
  · exact main z v hz hv (act_symm h) p q e' e

/-- **Inequality (2)**: `k(v) + k(z) ≤ 2 (T - 4 - r(v) - r(z) + a) - [a = 1]`. -/
theorem sum_inequality (h : IsKS x) (hz : Act G v z) :
    load G v + load G z + 2 * (mul G v + mul G z + 4) + (if both G v z = 1 then 1 else 0) ≤ 2 * ((bases G).card + both G v z) := by
  have hx := (ks_cannotBeZero h v).1
  have hv := (ks_cannotBeZero h v).2
  have hw := (ks_cannotBeZero h z).2
  have a := first hx hv hz
  have b := first hx hw (act_symm hz)
  have c := untouched_count hx v
  have d := untouched_count hx z
  rw [both_symm] at b
  split_ifs with e
  · have := one_end hx hv hw hz e
    unfold Tight at this
    rw [both_symm (v := z)] at this
    omega
  · omega

/-- **Equality at both ends with `a = 2`**, bases `{v, y, w}` and `{z, y, u}`: `r(w) = r(u)`, and this is 1 or 2; if it is 2, all
neighbours of `y` outside the two bases are private mates (or lie in no base). -/
theorem two_ends (hx : IsRays x) (hv : CannotBeZero x v) (hz : CannotBeZero x z) (h : Act G v z) (hB : {v, y, w} ∈ bases G)
    (hB' : {z, y, u} ∈ bases G) (e : Tight G v z) (e' : Tight G z v) :
    mul G w = mul G u ∧ (mul G w = 1 ∨ mul G w = 2) ∧
    (mul G w = 2 → ∀ q, (G).Adj y q → q ≠ v → q ≠ w → q ≠ z → q ≠ u → (Together G y q ∧ mul G q = 1) ∨ mul G q = 0) := by
  obtain ⟨vy, vw, yw⟩ := triad hB
  obtain ⟨zy, zu, yu⟩ := triad hB'
  obtain ⟨-, ⟨p, a1, a2, a3, a4, a5, a6⟩, -⟩ := tight_mate hx hv h hB vy vw yw zy e
  obtain ⟨-, ⟨q, b1, b2, b3, b4, b5, b6⟩, -⟩ := tight_mate hx hz (act_symm h) hB' zy zu yu vy e'
  have uv : u ≠ v := by rintro rfl; exact h.2 zu.symm
  have wz : w ≠ z := by rintro rfl; exact h.2 vw
  have uw : u ≠ w := by rintro rfl; exact yu.ne (normal_unique hx h.1 vw zu vy zy)
  have tw : Together G y w := tog hB (by simp) (by simp)
  have tu : Together G y u := tog hB' (by simp) (by simp)
  have cw : cost G y w = mul G w - 1 := if_pos tw
  have cu : cost G y u = mul G u - 1 := if_pos tu
  have mw := together_mul tw
  have mu := together_mul tu
  simp only [← cost_zero]
  by_cases pu : p = u
  · subst pu
    have qw : q = w := by
      by_contra n
      have := a6 q b1 b4 n b2 b3; omega
    subst qw
    exact ⟨by omega, by omega, fun _ q' c1 c2 c3 c4 c5 => a6 q' c1 c2 c3 c4 c5⟩
  · have u0 := a6 u yu uv uw zu.ne' (Ne.symm pu)
    have qp : p = q := by
      by_contra n
      have := b6 p a1 a4 pu a2 n; omega
    subst qp
    have w0 := b6 w yw wz (Ne.symm uw) vw.ne' (Ne.symm a3)
    exact ⟨by omega, by omega, fun c => by omega⟩

/-- **The example at twelve bases**: `r(v) = r(z) = 3`, `v`, `y` mates, `z`, `y` an extra pair.  Then `k(v), k(z) ≤ 3`, at most one of
them is 3, and if `k(v) = 3` then `k(y) = 5 + r(w)`. -/
theorem twelve_example (h : IsKS x) (h12 : (bases G).card = 12) (hz : Act G v z) (hv3 : mul G v = 3) (hz3 : mul G z = 3)
    (hB : {v, y, w} ∈ bases G) (zy : Extra G z y) :
    load G v ≤ 3 ∧ load G z ≤ 3 ∧ ¬(load G v = 3 ∧ load G z = 3) ∧ (load G v = 3 → load G y = 5 + mul G w) := by
  obtain ⟨vy, vw, yw⟩ := triad hB
  have hx := (ks_cannotBeZero h v).1
  have a : both G v z = 1 := by
    rw [(both_eq hx hz).2 y vy zy.1, if_pos (tog hB (by simp) (by simp)), if_neg zy.2]
  have b := second_inequality h hz
  have c := sum_inequality h hz
  have m := le_max_left (load G v) (load G z)
  have m' := le_max_right (load G v) (load G z)
  rw [a, h12, hv3, hz3] at b c
  rw [if_pos rfl] at c
  refine ⟨by omega, by omega, by omega, fun e => ?_⟩
  have t : Tight G v z := (tight_iff hx).2 (by omega)
  have := (equality_loads hx (ks_cannotBeZero h v).2 hz hB zy.1 t).1
  have k : cost G y z = 3 := by rw [cost, if_neg fun t => zy.2 (together_symm t), hz3]
  have := together_mul (tog hB (by simp) (by simp) : Together G v w)
  omega

end CommonMate
