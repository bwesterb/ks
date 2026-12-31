import SharedPair.Nine
import TwoChoices.Estimate
import TwoChoices.Bases

/-!
# A part with only one boundary ray `p`, at right angles to `h` and `g`

`avoid_both`: the bases without the one of `p` split into pairs with a common ray, neither `h` nor `g` (math-model 041f, end of section 2,
"the unique boundary").  Otherwise a set `S` of `t` bases leaves at least `t + 2` odd parts; all but one of them are single bases; the squared
overlaps with `p` add up to 1 on each single base, and all of it goes to `S`, where there is room for `t`.
-/

open Classical
open SharedDegree ThreeExtraEnds
open TwoExtraEnds hiding Inside
open TriangleRules Exchange Cutting
open scoped InnerProductSpace

namespace SharedPair
variable {V : Type} {x : V → E} {G : SimpleGraph V} {F : Finset (Finset V)} {S : Finset (Finset V)} {P : Finset (Finset (Finset V))}
  {C : Finset (Finset V)} {h g p : V} {A₀ : Finset V}

/-- The allowed rays. -/
def Neither (h g v : V) : Prop := v ≠ h ∧ v ≠ g

/-- The situation: `F` without the base `A₀` of its only boundary ray `p`, split for the matchings that avoid `h` and `g`. -/
structure Sole (G : SimpleGraph V) (F : Finset (Finset V)) (p h g : V) (A₀ : Finset V) (S : Finset (Finset V)) (P : Finset (Finset (Finset V)))
    (C : Finset (Finset V)) : Prop where
  set : Setting G F
  crit : FactorCritical (baseGraph V) F
  hA : A₀ ∈ F
  hp : p ∈ A₀
  bd : bd F = {p}
  strict : Strict (Use (Neither h g)) (F.erase A₀) S P C

namespace Sole
variable (Q : Sole G F p h g A₀ S P C)
include Q

theorem sub {D : Finset (Finset V)} (hD : D ∈ P) {A : Finset V} (hA : A ∈ D) : A ∈ F ∧ A ≠ A₀ ∧ A ∉ S := by
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 ((Q.strict.parts.part D hD).1 hA)
  obtain ⟨h1, h3⟩ := Finset.mem_erase.1 h1
  exact ⟨h3, h1, h2⟩

theorem crD {D : Finset (Finset V)} (hD : D ∈ P) : FactorCritical (baseGraph V) D := fun A hA =>
  TwoExtraEnds.Matchable.mono (H := Use (Neither h g)) (H' := baseGraph V) (fun _ _ ⟨n, v, _, h1, h2⟩ => ⟨n, v, h1, h2⟩) (Q.strict.critical D hD A hA)

/-- A boundary ray of a part lies in another base of `F`, outside the part. -/
theorem other {D : Finset (Finset V)} (hD : D ∈ P) {v : V} (hv : v ∈ SharedDegree.bd D) : v ≠ p ∧ ∃ A ∈ D, ∃ B ∈ F, v ∈ A ∧ v ∈ B ∧ A ≠ B ∧ B ∉ D := by
  obtain ⟨⟨A, hA, vA⟩, hu⟩ := mem_bd.1 hv
  obtain ⟨a1, a2, -⟩ := Q.sub hD hA
  have np : v ≠ p := by
    rintro rfl
    have : v ∈ SharedDegree.bd F := by rw [Q.bd]; simp
    exact a2 ((mem_bd.1 this).2 A a1 A₀ Q.hA vA Q.hp)
  refine ⟨np, A, hA, ?_⟩
  have : ¬IsBoundary F v := fun h => by
    have := mem_bd.2 h; rw [Q.bd, Finset.mem_singleton] at this; exact np this
  by_contra! hcon
  refine this ⟨⟨A, a1, vA⟩, ?_⟩
  have key : ∀ B ∈ F, v ∈ B → B = A := fun B hB vB => by
    by_contra n
    exact n (hu B (hcon B hB vA vB (Ne.symm n)) A hA vB vA)
  intro X hX Y hY x y
  rw [key X hX x, key Y hY y]

/-- **No bridge**: a part has at least three boundary rays. -/
theorem three_le {D : Finset (Finset V)} (hD : D ∈ P) : 3 ≤ (SharedDegree.bd D).card := by
  have hDF : D ⊆ F := fun A hA => (Q.sub hD hA).1
  have r := Q.set.card_rays hDF
  obtain ⟨k, hk⟩ := (Q.strict.parts.part D hD).2
  have n1 : (SharedDegree.bd D).card ≠ 1 := fun e => by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 e
    obtain ⟨-, A, hA, B, hB, vA, vB, n, nB⟩ := Q.other hD (v := v) (by rw [hv]; simp)
    obtain ⟨m, hm⟩ := Q.crit B hB
    refine Nat.not_even_iff_odd.2 ⟨k, hk⟩ (even_of_matchable (H := baseGraph V) ⟨m, fun X hX => ?_⟩)
    obtain ⟨h1, h2, h3⟩ := hm X (Finset.mem_erase.2 ⟨fun e => nB (e ▸ hX), hDF hX⟩)
    refine ⟨?_, h2, h3⟩
    by_contra hn
    obtain ⟨nn, w, wX, wm⟩ := h2
    obtain ⟨m1, m2⟩ := Finset.mem_erase.1 h1
    have hw : w ∈ SharedDegree.bd D := by
      refine mem_bd.2 ⟨⟨X, hX, wX⟩, ?_⟩
      have key : ∀ Y ∈ D, w ∈ Y → Y = X := fun Y hY wY => by
        rcases Q.set.plain.two Y (hDF hY) X (hDF hX) _ m2 w wY wX wm with e | e | e
        · exact e
        · exact absurd (e ▸ hY) hn
        · exact absurd e nn
      intro Y hY Z hZ y z; rw [key Y hY y, key Z hZ z]
    rw [hv, Finset.mem_singleton] at hw
    subst hw
    rcases Q.set.plain.two X (hDF hX) B hB _ m2 w wX vB wm with e | e | e
    · exact nB (e ▸ hX)
    · exact nn e
    · exact m1 e.symm
  omega

/-- **Where the boundary rays go**: to `S`, to `A₀`, or they are `h`, `g` (each at most twice). -/
theorem charge (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∑ D ∈ P, ∑ v ∈ SharedDegree.bd D, w v ≤ ∑ B ∈ S, ∑ v ∈ B, w v + ∑ v ∈ A₀.erase p, w v + 2 * w h + 2 * w g := by
  set U := F.biUnion id with hU
  have inU : ∀ B ∈ F, B ⊆ U := fun B hB v hv => mem_biU.2 ⟨B, hB, hv⟩
  have re : ∀ X ⊆ U, ∑ v ∈ X, w v = ∑ v ∈ U, if v ∈ X then w v else 0 := fun X hX => by
    rw [← Finset.sum_filter]; congr 1; ext v; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hX h, h⟩, fun h => h.2⟩
  have bU : ∀ D ∈ P, SharedDegree.bd D ⊆ U := fun D hD v hv => by
    obtain ⟨-, A, -, B, hB, -, h2, -⟩ := Q.other hD hv; exact inU B hB h2
  have SF : ∀ B ∈ S, B ∈ F := fun B hB => Finset.mem_of_mem_erase (Q.strict.parts.sub hB)
  have one : ∀ a : V, ∑ v ∈ U, (if v = a then 2 * w v else 0) ≤ 2 * w a := fun a => by
    rw [Finset.sum_ite_eq' U a fun v => 2 * w v]; have := hw a; split_ifs <;> linarith
  rw [Finset.sum_congr rfl fun D hD => re _ (bU D hD), Finset.sum_congr (rfl : S = S) fun B hB => re B (inU B (SF B hB)),
    re _ ((Finset.erase_subset _ _).trans (inU _ Q.hA)), Finset.sum_comm, Finset.sum_comm (s := S)]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (one h)) (one g))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have wv := hw v
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  set N := P.filter fun D => v ∈ SharedDegree.bd D with hN
  have n2 : N.card ≤ 2 := by
    by_contra hcon
    obtain ⟨D₁, D₂, D₃, h1, h2, h3, n12, n13, n23⟩ := Finset.two_lt_card_iff.1 (not_le.1 hcon)
    have get : ∀ D ∈ N, D ∈ P ∧ ∃ A ∈ D, A ∈ F ∧ v ∈ A := fun D hD => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hD
      obtain ⟨A, hA, vA⟩ := (mem_bd.1 b).1
      exact ⟨a, A, hA, (Q.sub a hA).1, vA⟩
    obtain ⟨p1, A₁, a1, f1, v1⟩ := get _ h1
    obtain ⟨p2, A₂, a2, f2, v2⟩ := get _ h2
    obtain ⟨p3, A₃, a3, f3, v3⟩ := get _ h3
    have dj := Q.strict.parts.disj
    rcases Q.set.plain.two A₁ f1 A₂ f2 A₃ f3 v v1 v2 v3 with e | e | e
    · exact n12 (dj _ p1 _ p2 A₁ a1 (e ▸ a2))
    · exact n13 (dj _ p1 _ p3 A₁ a1 (e ▸ a3))
    · exact n23 (dj _ p2 _ p3 A₂ a2 (e ▸ a3))
  have n2' : (N.card : ℝ) ≤ 2 := by exact_mod_cast n2
  have s0 : 0 ≤ ((S.filter fun B => v ∈ B).card : ℝ) * w v := by positivity
  have a0 : (0 : ℝ) ≤ if v ∈ A₀.erase p then w v else 0 := by split_ifs <;> linarith
  have h0 : (0 : ℝ) ≤ if v = h then 2 * w v else 0 := by split_ifs <;> linarith
  have g0 : (0 : ℝ) ≤ if v = g then 2 * w v else 0 := by split_ifs <;> linarith
  have b2 : (N.card : ℝ) * w v ≤ 2 * w v := mul_le_mul_of_nonneg_right n2' wv
  by_cases eh : v = h
  · rw [ite_eq_left eh] at h0 ⊢; linarith
  by_cases eg : v = g
  · rw [ite_eq_left eg] at g0 ⊢; linarith
  rcases N.eq_empty_or_nonempty with e | ⟨D, hD⟩
  · rw [e]; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; linarith
  obtain ⟨hDP, hDv⟩ := Finset.mem_filter.1 hD
  obtain ⟨np, A, hA, B, hB, vA, vB, nAB, nB⟩ := Q.other hDP hDv
  have adj : (Use (Neither h g)).Adj A B := ⟨nAB, v, ⟨eh, eg⟩, vA, vB⟩
  have hBS : B = A₀ ∨ B ∈ S := by
    by_contra! hc
    exact nB (Q.strict.parts.closed D hDP A hA B (Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hc.1, hB⟩, hc.2⟩) adj)
  have n1 : N.card ≤ 1 := Finset.card_le_one.2 fun X hX Y hY => by
    have key : ∀ X ∈ N, X = D := fun X hX => by
      obtain ⟨hXP, hXv⟩ := Finset.mem_filter.1 hX
      obtain ⟨Z, hZ, vZ⟩ := (mem_bd.1 hXv).1
      obtain ⟨z1, z2, z3⟩ := Q.sub hXP hZ
      rcases Q.set.plain.two Z z1 A (Q.sub hDP hA).1 B hB v vZ vA vB with e | e | e
      · exact Q.strict.parts.disj X hXP D hDP A (e ▸ hZ) hA
      · rcases hBS with k | k
        · exact absurd (e.trans k) z2
        · exact absurd (e ▸ k) z3
      · exact absurd e nAB
    rw [key X hX, key Y hY]
  have n1' : (N.card : ℝ) * w v ≤ 1 * w v := mul_le_mul_of_nonneg_right (by exact_mod_cast n1) wv
  rcases hBS with rfl | k
  · rw [ite_eq_left (Finset.mem_erase.2 ⟨np, vB⟩)] at a0 ⊢; linarith
  · have : 1 ≤ (S.filter fun B => v ∈ B).card := Finset.card_pos.2 ⟨B, Finset.mem_filter.2 ⟨k, vB⟩⟩
    have : (1 : ℝ) * w v ≤ ((S.filter fun B => v ∈ B).card : ℝ) * w v := mul_le_mul_of_nonneg_right (by exact_mod_cast this) wv
    linarith

/-- A single base: its three rays are its boundary. -/
theorem lone {D : Finset (Finset V)} (hD : D ∈ P) (h1 : D.card = 1) : ∃ B ∈ F, SharedDegree.bd D = B := by
  obtain ⟨B, rfl⟩ := Finset.card_eq_one.1 h1
  refine ⟨B, (Q.sub hD (by simp)).1, ?_⟩
  ext v; rw [mem_bd]; constructor
  · rintro ⟨⟨A, hA, hv⟩, -⟩; exact Finset.mem_singleton.1 hA ▸ hv
  · exact fun hv => ⟨⟨B, by simp, hv⟩, fun X hX Y hY _ _ => (Finset.mem_singleton.1 hX).trans (Finset.mem_singleton.1 hY).symm⟩

theorem even_erase : Even (F.erase A₀).card := even_of_matchable (Q.crit A₀ Q.hA)

theorem count : S.card + ∑ D ∈ P, D.card + C.card = (F.erase A₀).card := by
  have hs := Q.strict
  have e1 : (P.biUnion id).card = ∑ D ∈ P, D.card := Finset.card_biUnion fun D hD D' hD' n =>
    Finset.disjoint_left.2 fun A a b => n (hs.parts.disj D hD D' hD' A a b)
  have d1 : Disjoint S (P.biUnion id) := Finset.disjoint_left.2 fun A a b => by
    obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 b; exact (Q.sub hD h).2.2 a
  have d2 : Disjoint (S ∪ P.biUnion id) C := Finset.disjoint_left.2 fun A a b => by
    rcases Finset.mem_union.1 a with a | a
    · exact (Finset.mem_sdiff.1 (hs.subC b)).2 a
    · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 a; exact hs.disjC D hD A h b
  have eq : F.erase A₀ = S ∪ P.biUnion id ∪ C := by
    ext A; simp only [Finset.mem_union]
    constructor
    · intro hA
      by_cases hS : A ∈ S
      · exact Or.inl (Or.inl hS)
      · rcases hs.cover A hA hS with ⟨D, hD, h⟩ | h
        · exact Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨D, hD, h⟩))
        · exact Or.inr h
    · rintro ((a | a) | a)
      · exact hs.parts.sub a
      · obtain ⟨D, hD, h⟩ := Finset.mem_biUnion.1 a; exact Finset.mem_erase.2 ⟨(Q.sub hD h).2.1, (Q.sub hD h).1⟩
      · exact (Finset.mem_sdiff.1 (hs.subC a)).1
  rw [eq, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, e1]

/-- At least two parts more than `S` has members. -/
theorem two_more (hP : P.Nonempty) : S.card + 2 ≤ P.card := by
  have hs := Q.strict
  have h1 : S.card + 1 ≤ P.card := by
    rcases S.eq_empty_or_nonempty with rfl | h
    · have := Finset.card_pos.2 hP; simpa using this
    · exact (hs.strict S subset_rfl h).trans_le (Finset.card_le_card (Finset.filter_subset _ _))
  have c := Q.count
  obtain ⟨a, ha⟩ := Q.even_erase
  obtain ⟨b, hb⟩ := even_of_matchable hs.matched
  have par : (∑ D ∈ P, D.card) % 2 = P.card % 2 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl fun D hD => Nat.odd_iff.1 (hs.parts.part D hD).2]
    simp
  omega

/-- **No such split.** -/
theorem absurd (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h19 : F.card ≤ 19) (hh : ⟪x p, x h⟫_ℝ = 0) (hg : ⟪x p, x g⟫_ℝ = 0) (hP : P.Nonempty) : False := by
  have m2 := Q.two_more hP
  have c := Q.count
  have eF := Finset.card_erase_of_mem Q.hA
  have pos := Finset.card_pos.2 ⟨A₀, Q.hA⟩
  have eA : (A₀.erase p).card = 2 := by rw [Finset.card_erase_of_mem Q.hp, Q.set.three A₀ Q.hA]
  have SF : ∀ B ∈ S, B ∈ F := fun B hB => Finset.mem_of_mem_erase (Q.strict.parts.sub hB)
  -- counting
  have ch := Q.charge (fun _ => 1) fun _ => zero_le_one
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at ch
  rw [Finset.sum_congr (rfl : S = S) fun B hB => by rw [Q.set.three B (SF B hB)], Finset.sum_const, nsmul_eq_mul, eA] at ch
  have ch' : ∑ D ∈ P, (SharedDegree.bd D).card ≤ S.card * 3 + 2 + 2 + 2 := by exact_mod_cast ch
  have big : ∀ D ∈ P, (SharedDegree.bd D).card = 3 → D.card = 1 ∨ 11 ≤ D.card := fun D hD h3 => by
    have hDF : D ⊆ F := fun A hA => (Q.sub hD hA).1
    by_contra! hcon
    have t := Q.set.table hDF (Q.strict.parts.part D hD).2 (Q.crD hD) hcon.1
    have := five_boundary hx (fun t ht => hF t (hDF ht)) (Q.set.mono hDF) (by omega) (Q.crD hD)
    omega
  have low := Finset.card_nsmul_le_sum P (fun D => (SharedDegree.bd D).card) 3 fun D hD => Q.three_le hD
  rw [smul_eq_mul] at low
  have all3 : ∀ D ∈ P, (SharedDegree.bd D).card = 3 := fun D hD => by
    have h1 := Finset.add_sum_erase P (fun D => (SharedDegree.bd D).card) hD
    have h2 := Finset.card_nsmul_le_sum (P.erase D) (fun D => (SharedDegree.bd D).card) 3 fun X hX => Q.three_le (Finset.mem_of_mem_erase hX)
    rw [smul_eq_mul, Finset.card_erase_of_mem hD] at h2
    have := Q.three_le hD
    omega
  set O := P.filter fun D => D.card = 1 with hO
  have few : (P.filter fun D => ¬D.card = 1).card ≤ 1 := by
    have h1 := Finset.card_nsmul_le_sum (P.filter fun D => ¬D.card = 1) (fun D => D.card) 11 fun D hD => by
      obtain ⟨a, b⟩ := Finset.mem_filter.1 hD; exact (big D a (all3 D a)).resolve_left b
    have h2 := Finset.sum_le_sum_of_subset (f := fun D : Finset (Finset V) => D.card) (Finset.filter_subset (fun D => ¬D.card = 1) P)
    rw [smul_eq_mul] at h1
    omega
  have hOc : O.card + (P.filter fun D => ¬D.card = 1).card = P.card := Finset.card_filter_add_card_filter_not (s := P) fun D => D.card = 1
  -- squared overlaps with `p`
  have areB : TwoChoices.AreBases ℝ x F := fun t ht => ⟨by rw [(hF t ht).2]; simp [E], fun v _ => hx.ne_zero v, fun v hv w hw n => ((hF t ht).1 hv hw n).2⟩
  let w : V → ℝ := fun v => TwoChoices.sq ℝ (x p) (x v)
  have wb : ∀ t ∈ F, ∑ v ∈ t, w v = 1 := fun t ht => TwoChoices.base_sum areB ht (hx.ne_zero p)
  have w0 : ∀ v, ⟪x p, x v⟫_ℝ = 0 → w v = 0 := fun v e => by simp [w, TwoChoices.sq, e]
  have wn : ∀ v, 0 ≤ w v := fun v => TwoChoices.sq_nonneg' _ _
  have cw := Q.charge w wn
  rw [Finset.sum_congr (rfl : S = S) fun B hB => wb B (SF B hB), w0 h hh, w0 g hg,
    Finset.sum_eq_zero fun v hv => w0 v ((hF A₀ Q.hA).1 Q.hp (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv).symm).2] at cw
  have lw : (O.card : ℝ) ≤ ∑ D ∈ P, ∑ v ∈ SharedDegree.bd D, w v := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun D => D.card = 1) P) fun D _ _ => Finset.sum_nonneg fun v _ => wn v)
    rw [Finset.sum_congr rfl fun D hD => ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hD
    obtain ⟨B, hB, e⟩ := Q.lone a b
    rw [e, wb B hB]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero, add_zero] at cw
  have : O.card ≤ S.card := by exact_mod_cast lw.trans cw
  omega

end Sole

/-- **Avoiding both rays.**  `F` in space, without any one base it splits into pairs with a common ray, only one ray `p` in just one base, at most
nineteen bases; `h`, `g` at right angles to `p`.  Without the base of `p` it splits into pairs with a common ray other than `h`, `g`. -/
theorem avoid_both (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (Z : Setting G F) (hc : FactorCritical (baseGraph V) F) (hb : bd F = {p}) (h19 : F.card ≤ 19)
    (hA : A₀ ∈ F) (hp : p ∈ A₀) (hh : ⟪x p, x h⟫_ℝ = 0) (hg : ⟪x p, x g⟫_ℝ = 0) : Matchable (Use (Neither h g)) (F.erase A₀) := by
  obtain ⟨S, P, C, hs⟩ := exists_strict (Use (Neither h g)) (F.erase A₀)
  have Q : Sole G F p h g A₀ S P C := ⟨Z, hc, hA, hp, hb, hs⟩
  rcases P.eq_empty_or_nonempty with rfl | hP
  · have hS : S = ∅ := by
      by_contra n
      have := hs.strict S subset_rfl (Finset.nonempty_iff_ne_empty.2 n)
      simp [nbh] at this
    subst hS
    have : C = F.erase A₀ := by
      ext A; refine ⟨fun h => (Finset.mem_sdiff.1 (hs.subC h)).1, fun h => (hs.cover A h (by simp)).resolve_left (by simp)⟩
    exact this ▸ hs.matched
  · exact (Q.absurd hx hF h19 hh hg hP).elim

/-- **`SoleRay` holds.** -/
theorem soleRay : SoleRay := fun {V} x T h g p q P F J hx hT L ⟨e, hb, e', hp, h23, h2⟩ => by
  subst e e'
  have hs := L.strict
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hb
  have : p = u := by rw [hu, Finset.mem_singleton] at hp; exact hp
  subst this
  obtain ⟨A₀, hA, hpA⟩ := (mem_bd.1 hp).1
  have Z := L.two.setting.mono (Two.subD hs L.hF)
  have r := L.rays
  have e1 := Finset.add_sum_erase _ rho L.hF
  have cr := Z.card_rays subset_rfl
  have e2 := L.bases
  have e3 := Finset.add_sum_erase _ (fun D => D.card) L.hF
  have e4 : ∑ D ∈ P.erase F, D.card ≤ ∑ D ∈ P.erase F, rho D := Finset.sum_le_sum fun D hD => by
    have := (L.two.setting.mono (Two.subD hs (Finset.mem_of_mem_erase hD))).card_rays subset_rfl
    unfold rho; omega
  unfold rho at h23 e1 r e4
  have h19 : F.card ≤ 19 := by omega
  have rt : ∀ a, (orthGraph x).Adj a p → ⟪x p, x a⟫_ℝ = 0 := fun a e => e.symm.2
  obtain ⟨m, hm⟩ := avoid_both hx (fun t ht => hT t (Two.subD hs L.hF ht)) Z (hs.critical F L.hF) hu h19 hA hpA (rt h L.two.adj_h) (rt g L.two.adj_g)
  refine L.min.bad (L.two.all_but hs L.hF hA hpA (mem_bd.1 hp) (by omega) fun c _ _ => ⟨m, fun B hB => ?_⟩)
  obtain ⟨h1, ⟨h2, v, ⟨a, b⟩, h3⟩, h4⟩ := hm B hB
  exact ⟨h1, ⟨h2, v, ⟨fun _ => a, fun _ => b⟩, h3⟩, h4⟩

end SharedPair
