import VirtualContact.Count
import VirtualContact.Statement
import NineCuts.Main

/-!
# From two forced rays to the count

`twice`: a forced ray with a second one at `|cos| ≤ 1/3` is in at most two of the ten bases (027h: the ray and the projection of the ray to the plane
orthogonal to the second one are both 1 over any seven bases).  `exists_pair`: the restriction to the covered rays.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open PentagonCut (ColoursList ForcedAt up mem_up card_up mult_up)
open ThreeSquares (cosSq)

namespace VirtualContact

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {a b : V}

lemma cosSq_le (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) : cosSq (x a) (x b) ≤ 1 / 9 := by
  have h0 : 0 ≤ cosSq (x a) (x b) := by unfold ThreeSquares.cosSq; positivity
  have := Real.sq_sqrt h0
  unfold TwoTerminals.absCos at h
  nlinarith [Real.sqrt_nonneg (cosSq (x a) (x b))]

theorem twice (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h10 : F.card = 10) (hb : ForcedAt x F b) (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) :
    PentagonCut.mult F a ≤ 2 := by
  classical
  by_contra h3
  have hc := Finset.card_filter_add_card_filter_not (s := F) (fun t => a ∈ t)
  have a0 := hx.ne_zero a
  have b0 := hx.ne_zero b
  have na := norm_pos_iff.2 a0
  have nb := norm_pos_iff.2 b0
  have c9 := cosSq_le h
  set w : E := x a - (⟪x a, x b⟫_ℝ / ‖x b‖ ^ 2) • x b with hw
  set k := ⟪x a, x b⟫_ℝ with hk
  have ba : ⟪x b, x a⟫_ℝ = k := real_inner_comm _ _
  have k9 : 9 * k ^ 2 ≤ ‖x a‖ ^ 2 * ‖x b‖ ^ 2 := by
    unfold ThreeSquares.cosSq at c9
    rw [div_le_iff₀ (by positivity)] at c9; linarith
  have bw : ⟪x b, w⟫_ℝ = 0 := by
    rw [hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, ba]; field_simp; ring
  have aw : ⟪x a, w⟫_ℝ = ‖x a‖ ^ 2 - k ^ 2 / ‖x b‖ ^ 2 := by
    rw [hw, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have ww : ‖w‖ ^ 2 = ‖x a‖ ^ 2 - k ^ 2 / ‖x b‖ ^ 2 := by
    rw [← aw, ← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hw]
    rw [inner_sub_left, real_inner_smul_left, bw]; ring
  have q : k ^ 2 / ‖x b‖ ^ 2 ≤ ‖x a‖ ^ 2 / 9 := by rw [div_le_iff₀ (by positivity)]; linarith
  have wp : 0 < ‖w‖ ^ 2 := by rw [ww]; nlinarith [pow_pos na 2]
  have w0 : w ≠ 0 := by intro h; rw [h] at wp; simp at wp
  have big : (31 / 33 : ℝ) ^ 2 < cosSq (x a) w := by
    unfold ThreeSquares.cosSq
    rw [aw, ← ww, lt_div_iff₀ (by positivity)]
    have : 8 / 9 * ‖x a‖ ^ 2 ≤ ‖w‖ ^ 2 := by rw [ww]; linarith
    nlinarith [mul_pos (pow_pos na 2) wp]
  have both : NineCuts.Both x (x a) w {t ∈ F | a ∉ t} := by
    by_contra hn
    have := NineCuts.budget hx (F := {t ∈ F | a ∉ t}) (j := 7) (fun t ht => hF t (Finset.mem_filter.1 ht).1) (by norm_num) (by unfold PentagonCut.mult at h3; omega) a0 w0 hn
    exact absurd big (not_lt.2 this)
  obtain ⟨-, c, c1, c2, c3⟩ := both
  have hs : ColoursList x F ({a} ∪ c) := by
    refine ⟨NineCuts.noRight_union (by rintro p rfl q rfl hne; exact absurd rfl hne) c1 (by rintro q rfl y hy; exact (c3 y hy).1), fun t ht => ?_⟩
    by_cases h1 : a ∈ t
    · exact ⟨a, h1, Or.inl rfl⟩
    · obtain ⟨y, h2, h3⟩ := c2 t (Finset.mem_filter.2 ⟨ht, h1⟩); exact ⟨y, h2, Or.inr h3⟩
  rcases hb _ hs with h' | h'
  · -- `b = a`
    have e : b = a := h'
    rw [e] at c9; rw [PentagonCut.cosSq_self a0] at c9; norm_num at c9
  · exact (c3 b h').2 (by rw [real_inner_comm]; exact bw)

lemma forcedSet_of (ha : ForcedAt x F a) (hb : ForcedAt x F b) : ThreeForced.ForcedSet (orthGraph x) F {a, b} := by
  intro c h1 h2
  have hs : ColoursList x F c := ⟨fun p hp q hq hne h => h1 p hp q hq ⟨hne, h⟩, h2⟩
  rintro v (rfl | rfl)
  · exact ha c hs
  · exact hb c hs

/-- **The restriction to the covered rays** of a list of ten bases with two forced rays at `|cos| ≤ 1/3`. -/
theorem exists_pair [Fintype V] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h10 : F.card = 10) (hcol : ∃ s, ColoursList x F s) (hab : a ≠ b)
    (fa : ForcedAt x F a) (fb : ForcedAt x F b) (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) :
    ∃ (W : Type) (_ : Fintype W) (y : W → E) (L : Finset (Finset W)) (a' b' : W), Pair y L a' b' ∧ Fintype.card W = (used F).ncard ∧
      ForcedAt y L a' ∧ ForcedAt y L b' ∧ (∃ s, ColoursList y L s) ∧ ((∀ t, IsBase x t → t ∈ F) → ∀ t, IsBase y t → t ∈ L) := by
  classical
  let U : Set V := {v | ∃ t ∈ F, v ∈ t}
  have : Fintype {v // v ∈ U} := Fintype.ofFinite _
  let y : {v // v ∈ U} → E := fun v => x v.1
  let L : Finset (Finset {v // v ∈ U}) := Finset.univ.filter fun s => s.map (Function.Embedding.subtype _) ∈ F
  have mL : ∀ s, s ∈ L ↔ s.map (Function.Embedding.subtype _) ∈ F := fun s => by simp [L]
  have e : up L = F := by
    ext t; rw [mem_up]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact (mL s).1 hs
    · intro ht
      have e : (t.subtype (· ∈ U)).map (Function.Embedding.subtype _) = t := by
        rw [Finset.subtype_map, Finset.filter_eq_self]; exact fun a ha => ⟨t, ht, ha⟩
      exact ⟨t.subtype _, (mL _).2 (by rw [e]; exact ht), e⟩
  have kb : ∀ s : Finset {v // v ∈ U}, IsBase y s ↔ IsBase x (s.map (Function.Embedding.subtype _)) := fun s => by
    rw [← PentagonCut.clique_up]
    have : orthGraph y = PentagonCut.inside x U := by
      ext a b
      exact ⟨fun h => ⟨fun e => h.1 (Subtype.ext e), h.2⟩, fun h => ⟨fun e => h.1 (by rw [e]), h.2⟩⟩
    unfold IsBase; rw [this]
  have hy : IsRays y := PentagonCut.isRays_sub hx
  have hb : ∀ t ∈ L, IsBase y t := fun t ht => (kb t).2 (hF _ ((mL t).1 ht))
  have ty : L.card = 10 := by rw [← card_up, e]; exact h10
  have ca : a ∈ U := fa.covered hcol
  have cb : b ∈ U := fb.covered hcol
  have ga : ForcedAt y L ⟨a, ca⟩ := ForcedAt.down (by rw [e]; exact fa)
  have gb : ForcedAt y L ⟨b, cb⟩ := ForcedAt.down (by rw [e]; exact fb)
  have cov : ∀ v, NoFourfold.Covered L v := fun v => by
    have : 1 ≤ PentagonCut.mult L v := by
      rw [← mult_up, e]
      obtain ⟨t, ht, hv⟩ := v.2
      exact Finset.card_pos.2 ⟨t, by simp only [Finset.mem_filter]; exact ⟨ht, hv⟩⟩
    obtain ⟨t, ht⟩ := Finset.card_pos.1 this
    simp only [Finset.mem_filter] at ht
    exact ⟨t, ht⟩
  have hm : ∀ v, HighMultiplicity.mult L v = PentagonCut.mult L v := fun v => by
    unfold HighMultiplicity.mult PentagonCut.mult NoFourfold.through; congr
  refine ⟨_, this, y, L, ⟨a, ca⟩, ⟨b, cb⟩, ?_, by rw [← Nat.card_eq_fintype_card]; rfl, ga, gb, ?_, fun full t ht => (mL t).2 (full _ ((kb t).1 ht))⟩
  · refine ⟨hy, hb, ty, fun h => hab (congrArg Subtype.val h), cov, forcedSet_of ga gb, h, fun v hv => ?_, ?_, ?_⟩
    · have h1 : 1 ≤ HighMultiplicity.mult L v := FlatBudget.covered_iff.1 (cov v)
      have h2 : PentagonCut.mult L v + 9 ≤ 10 := by
        rw [← ty]; exact hv.elim (fun h => PentagonCut.forced_neighbour hy hb ga h.2) (fun h => PentagonCut.forced_neighbour hy hb gb h.2)
      rw [hm] at *; omega
    · rw [hm]; exact twice hy hb ty gb h
    · rw [hm]; exact twice hy hb ty ga (by
        have : TwoTerminals.absCos (x b) (x a) = TwoTerminals.absCos (x a) (x b) := by
          unfold TwoTerminals.absCos ThreeSquares.cosSq; rw [real_inner_comm, mul_comm]
        change TwoTerminals.absCos (x b) (x a) ≤ _; rw [this]; exact h)
  · obtain ⟨s, hs⟩ := hcol; rw [← e] at hs; exact ⟨_, hs.down⟩

/-- **057d, first assertion, with a colouring**: the ten bases contain at least 27 rays. -/
theorem list_27 [Fintype V] (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) (h10 : F.card = 10) (hcol : ∃ s, ColoursList x F s)
    (hab : a ≠ b) (fa : ForcedAt x F a) (fb : ForcedAt x F b) (h : TwoTerminals.absCos (x a) (x b) ≤ 1 / 3) : 27 ≤ (used F).ncard := by
  by_contra hn
  obtain ⟨W, _, y, L, a', b', S, hW, -⟩ := exists_pair hx hF h10 hcol hab fa fb h
  have := (S.reduce (by omega)).1
  omega

end VirtualContact
