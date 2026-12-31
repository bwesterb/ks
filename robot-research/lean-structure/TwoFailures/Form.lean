import TwoFailures.Signs
import TwoFailures.Counts
import OrdinaryMatching.Main

/-!
# 085e: from rays to the rules

READ THIS.  `rules`: if three orthogonal poles all miss the same base `F` (and hit the eleven others), then in the frame of `F`, with the signs of `turn`, all rules of the search hold.
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open OneMistake
open TwoThreefold hiding sides triples
open CommonMate
open SixResidual hiding mult FourteenInterior
open TwelveInterior hiding pos
open SevenApart30
open TwoHighStars (sharedMates needB Geo sides triples untouched Groups)
open CoincidentFailures (Setting Misses Frame sidesAt away)
open OrdinaryMatching (Covered Earlier flat12 mul_two needed twelve shared_iff partner_extra load_kk mm_eq zz_eq)

namespace TwoFailures

open Place

variable {V : Type} [Fintype V] {x : V → E}

local notation "𝔾" => orthGraph x

theorem setting (h : IsKS x) : Setting x (bases 𝔾) :=
  ⟨⟨h.ne_zero, h.not_parallel⟩, fun _ ht => (SimpleGraph.mem_cliqueFinset_iff).1 ht, unc h⟩

/-- **All rules hold**, for poles of any length. -/
theorem rules (A : Earlier) (M : OrdinaryMatching.OrdinaryMatching) (S : Covered x) {F : Finset V} {q : Fin 3 → E} (hq : ∀ i, q i ≠ 0) (o : ∀ i j, i ≠ j → ⟪q i, q j⟫_ℝ = 0)
    (m : ∀ i, Misses x (bases 𝔾) (q i) F) : ∃ (place : V → Place) (p : Fin 3 → V) (l : Fin 3 → V → ℝ) (s : Fin 3 → ℕ), Rules 𝔾 place p l s ∧ F = Finset.univ.image p := by
  have K := setting S.ks
  have hF := (m 0).listed
  have C := flat12 A S
  have N := needed A.twelve S
  have h30 : Fintype.card V ≤ 30 := by rw [S.order]; norm_num
  obtain ⟨p, e, H, s01, s12⟩ := sorted_frame K hF
  obtain ⟨ε, ε1, sg⟩ := turn H hq o m
  have ε0 : ∀ i, ε i ≠ 0 := fun i => by rcases ε1 i with h | h <;> rw [h] <;> norm_num
  let e' : Fin 3 → E := fun i => ε i • e i
  have he : Orthonormal ℝ e' := by
    refine ⟨fun i => ?_, fun i j ij => ?_⟩
    · rw [norm_smul, H.orthonormal.1 i]; rcases ε1 i with h | h <;> rw [h] <;> norm_num
    · change ⟪_, _⟫_ℝ = 0
      rw [real_inner_smul_left, real_inner_smul_right, H.orthonormal.2 ij, mul_zero, mul_zero]
  have hp : ∀ i, OnLine x (e' i) (p i) := fun i => by
    obtain ⟨r, hr⟩ := H.line.2 (rfl : p i = p i)
    refine ⟨r * (ε i)⁻¹, ?_⟩
    rw [hr, smul_smul, mul_assoc, inv_mul_cancel₀ (ε0 i), mul_one]
  have hx := ks_rays S.ks
  have P := placed_of hx he hp
  have G := TwoHighStars.geo S.ks he
  have ax : ∀ i, placeOf x e' (p i) = axis i := fun i => (P.axis_iff i _).2 rfl
  have cf : ∀ i v, at_ x e' v i = ε i * coords e (x v) i := fun i v => real_inner_smul_left _ _ _
  -- the axes are private
  obtain ⟨pr, three, -, -⟩ := CoincidentFailures.three_same V x _ F q K hq o m
  have loose : ∀ i, mul 𝔾 (p i) = 1 := fun i => by
    have h1 := (mul_two C (p i)).1
    refine le_antisymm (Finset.card_le_one.2 fun a ha b hb => ?_) h1
    obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha; obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
    have fi := (H.mem (p i)).2 ⟨i, rfl⟩
    rw [pr _ fi a a1 a2, pr _ fi b b1 b2]
  -- a ray at a right angle to the axis `i` in a base disjoint from `F` is a normal
  have pl : ∀ i v, ⟪x (p i), x v⟫_ℝ = 0 → (∃ t ∈ away (bases 𝔾) F, v ∈ t) → placeOf x e' v = plane i (decide (at_ x e' v (i + 1) * at_ x e' v (i + 2) < 0)) := by
    rintro i v z ⟨t, ht, hv⟩
    refine place_of_pl ⟨by rw [cf, H.coord_zero.2 z, mul_zero], fun j ji hj => ji ?_⟩
    rw [cf] at hj
    exact (H.one_axis ht hv z (H.coord_zero.1 ((mul_eq_zero.1 hj).resolve_left (ε0 j)))).symm
  have sc : ∀ i, sides 𝔾 (placeOf x e') i = sidesAt x (bases 𝔾) F (p i) := fun i => by
    rw [← sides_eq ax G]
    ext t
    rw [CoincidentFailures.mem_sidesAt, CoincidentFailures.mem_away, TwoThreefold.sides, Finset.mem_filter]
    have d : (∀ j, p j ∉ t) ↔ Disjoint t F := by
      rw [Finset.disjoint_right]
      exact ⟨fun h v hv => by obtain ⟨j, rfl⟩ := (H.mem v).1 hv; exact h j, fun h j => h ((H.mem _).2 ⟨j, rfl⟩)⟩
    rw [d, and_assoc]
    refine and_congr_right fun ht => and_congr_right fun ds => ⟨fun ⟨v, hv, r, e⟩ => ⟨v, hv, (P.of_plane e).2⟩, fun ⟨v, hv, z⟩ => ⟨v, hv, _, pl i v z ⟨t, CoincidentFailures.mem_away.2 ⟨ht, ds⟩, hv⟩⟩⟩
  let s : Fin 3 → ℕ := fun i => (sides 𝔾 (placeOf x e') i).card
  have s3 : ∀ i, 3 ≤ s i := fun i => by dsimp only [s]; rw [sc]; exact (three _ ((H.mem _).2 ⟨i, rfl⟩)).2
  have s01 : s 0 ≤ s 1 := by dsimp only [s]; rw [sc, sc]; exact s01
  have s12 : s 1 ≤ s 2 := by dsimp only [s]; rw [sc, sc]; exact s12
  have sum : s 0 + s 1 + s 2 ≤ 11 := by
    have h1 := P.rest_card
    have h2 := P.rest_split
    simp only [loose, S.twelve, sides_eq ax G, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Fin.sum_univ_three] at h1 h2
    dsimp only [s]; omega
  have row : s = ![3, 3, 3] ∨ s = ![3, 3, 4] ∨ s = ![3, 3, 5] ∨ s = ![3, 4, 4] := by
    have ex : ∀ a b c : ℕ, s 0 = a → s 1 = b → s 2 = c → s = ![a, b, c] := fun a b c h0 h1 h2 => by
      funext i; fin_cases i <;> simp_all
    have := s3 0; have := s3 1; have := s3 2
    rcases (by omega : s 0 = 3 ∧ s 1 = 3 ∧ s 2 = 3 ∨ s 0 = 3 ∧ s 1 = 3 ∧ s 2 = 4 ∨ s 0 = 3 ∧ s 1 = 3 ∧ s 2 = 5 ∨ s 0 = 3 ∧ s 1 = 4 ∧ s 2 = 4) with h | h | h | h
    exacts [Or.inl (ex _ _ _ h.1 h.2.1 h.2.2), Or.inr (Or.inl (ex _ _ _ h.1 h.2.1 h.2.2)), Or.inr (Or.inr (Or.inl (ex _ _ _ h.1 h.2.1 h.2.2))), Or.inr (Or.inr (Or.inr (ex _ _ _ h.1 h.2.1 h.2.2)))]
  have L : ∀ v, load 𝔾 v + mul 𝔾 v ≤ 6 := fun v => by have := A.six x S.ks h30 v; rw [S.twelve] at this; omega
  have ue : ∀ i, untouched 𝔾 (placeOf x e') i = free 𝔾 (p i) := fun i => (G.free_eq (ax i)).symm
  have u5 : ∀ i, 5 ≤ (untouched 𝔾 (placeOf x e') i).card := fun i => by
    rw [ue]
    have h1 := touched_card G.square (p i); have h2 := free_add_touched (G := 𝔾) (p i)
    have := L (p i); rw [S.twelve] at h2; omega
  refine ⟨placeOf x e', p, logOf x e', s, {
    geo := G, axes := ax, loose := loose, order := S.order, twelve := S.twelve, flat := mul_two C, sides_card := fun _ => rfl, row := row, signs := fun i => ?_,
    groups := fun i => TwoHighStars.groups S.ks he i (u5 i), degrees := fun t ht => ?_, private_extra := fun v hv => ?_,
    ordinary_extra := fun v hv hz => TwoHighStars.ordinary_extra S.ks N (by omega) hz, two_extra := fun v hv hz => ?_, load_one := L, load_two := fun v w hvw => ?_, matching := fun v w hvw hv hw => ?_,
    rule_B := fun t ht => ?_ }, ?_⟩
  · obtain ⟨a, b, c, ab, h, na, nb, pc⟩ := sg i (i + 1) (i + 2) (TwoThreefold.cyc i).1 (TwoThreefold.cyc i).2.1 (TwoThreefold.cyc i).2.2.1
    rw [← cf, ← cf] at na nb pc
    obtain ⟨a1, a2⟩ := h a (by simp); obtain ⟨b1, b2⟩ := h b (by simp); obtain ⟨c1, c2⟩ := h c (by simp)
    exact ⟨a, b, c, ab, by rw [pl i a a1 a2, decide_eq_true na], by rw [pl i b b1 b2, decide_eq_true nb], by rw [pl i c c1 c2, decide_eq_false (not_lt.2 pc.le)]⟩
  · have := TwoHighStars.degree_bound A.interiors S.ks h30 ht; have := S.order; omega
  · obtain ⟨w, hw⟩ := private_extra N S.ks hv
    exact Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩⟩
  · rw [← mm_eq]; exact OrdinaryMatching.two_extra C A S.order (shared_iff.2 hv.ge) (by rw [zz_eq]; exact hz)
  · have := pair_load_bound S.ks hvw.1 hvw.2; rw [S.twelve] at this; omega
  · obtain ⟨a, b⟩ := (M x S).2 v w (shared_iff.2 hv.ge) (shared_iff.2 hw.ge) (partner_extra.2 hvw)
    rw [load_kk C, load_kk C]
    unfold OrdinaryMatching.SmallEnd at a b; unfold EndPrices.kk
    omega
  · have := TwoHighStars.rule_B S.ks ht; rw [S.twelve] at this; omega
  · ext v; rw [H.mem]; simp [eq_comm]

end TwoFailures
