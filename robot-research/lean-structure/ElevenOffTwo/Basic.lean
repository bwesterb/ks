import ElevenOffTwo.Statement
import ElevenOffTwo.Sixteen

/-! # Selections: general facts, and the sixteen-ray argument -/

open scoped InnerProductSpace
open Classical TriangleRules FifteenActive TwoThreefold OutsideTwoPlanes

namespace ElevenOffTwo

variable {V : Type} {x : V → E} {X Y : E} {R : V → V → Prop} {O : Set V}

lemma Perp.symm {a b : V} (h : Perp x a b) : Perp x b a := by unfold Perp at *; rw [real_inner_comm]; exact h

lemma perp_ne (hx : Cutting.IsRays x) {a b : V} (h : Perp x a b) : a ≠ b := by rintro rfl; exact hx.ne_zero a (inner_self_eq_zero.1 h)

lemma adj (hx : Cutting.IsRays x) {a b : V} : (orthGraph x).Adj a b ↔ Perp x a b := ⟨fun h => h.2, fun h => ⟨perp_ne hx h, h⟩⟩

lemma triad [Fintype V] (hx : Cutting.IsRays x) {a b c : V} (h1 : Perp x a b) (h2 : Perp x a c) (h3 : Perp x b c) : ({a, b, c} : Finset V) ∈ bases (orthGraph x) :=
  triangle ((adj hx).2 h1) ((adj hx).2 h2) ((adj hx).2 h3)

/-- Two rays perpendicular to the same two different lines are equal. -/
lemma same (hx : Cutting.IsRays x) {P Q : E} (P0 : P ≠ 0) (n : ∀ r : ℝ, Q ≠ r • P) {a b : V} (h1 : ⟪x a, P⟫_ℝ = 0) (h2 : ⟪x a, Q⟫_ℝ = 0) (h3 : ⟪x b, P⟫_ℝ = 0) (h4 : ⟪x b, Q⟫_ℝ = 0) : a = b := by
  by_contra ab
  obtain ⟨r, e⟩ := BowTies.perp_unique P0 (hx.ne_zero a) n h1 h2 h3 h4
  exact hx.not_parallel a b ab r e

/-- A vector perpendicular to the third ray of a base is in the span of the two others. -/
lemma span_of (hx : Cutting.IsRays x) {a b h : V} (h1 : Perp x a b) (h2 : Perp x h a) (h3 : Perp x h b) (h4 : ⟪x h, X⟫_ℝ = 0) : X ∈ Submodule.span ℝ {x a, x b} := by
  obtain ⟨r, s, e⟩ := mem_span_pair (hx.ne_zero a) (hx.ne_zero b) (hx.ne_zero h) h1 h2 h3 h4
  exact Submodule.mem_span_pair.2 ⟨r, s, e.symm⟩

lemma perp_span {a b : V} {n : E} (h : X ∈ Submodule.span ℝ {x a, x b}) (h1 : ⟪n, x a⟫_ℝ = 0) (h2 : ⟪n, x b⟫_ℝ = 0) : ⟪n, X⟫_ℝ = 0 := by
  obtain ⟨r, s, e⟩ := Submodule.mem_span_pair.1 h
  rw [← e, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]; simp

/-- Fewer exclusions: a selection stays one. -/
lemma Sel.weaken {R' : V → V → Prop} (h : Sel x X R O) (hR : ∀ a b, R' a b → R a b) : Sel x X R' O := by
  obtain ⟨c, c1, c2, c3⟩ := h
  exact ⟨c, c1, fun a ha b hb k => c2 a ha b hb (hR a b k), c3⟩

/-- A selection on a set gives one on each subset. -/
lemma Sel.mono {O' : Set V} (h : Sel x X R O) (hO : O' ⊆ O) : Sel x X R O' := by
  obtain ⟨c, -, c2, c3, c4⟩ := h
  refine ⟨c ∩ O', Set.inter_subset_right, fun a ha b hb => c2 a ha.1 b hb.1, fun a ha b hb d hd h1 h2 h3 => ?_, fun a ha b hb h1 h2 => ?_⟩
  · rcases c3 a (hO ha) b (hO hb) d (hO hd) h1 h2 h3 with k | k | k
    exacts [Or.inl ⟨k, ha⟩, Or.inr (Or.inl ⟨k, hb⟩), Or.inr (Or.inr ⟨k, hd⟩)]
  · exact (c4 a (hO ha) b (hO hb) h1 h2).imp (fun k => ⟨k, ha⟩) fun k => ⟨k, hb⟩

/-- Selections in a family and in a larger one. -/
lemma sel_image {W : Type} {y : W → E} (i : W ↪ V) (hi : ∀ w, x (i w) = y w) (O : Set W) : Sel x X (Perp x) (i '' O) ↔ Sel y X (Perp y) O := by
  have p : ∀ a b, Perp x (i a) (i b) ↔ Perp y a b := fun a b => by unfold Perp; rw [hi, hi]
  constructor
  · rintro ⟨c, -, c2, c3, c4⟩
    refine ⟨i ⁻¹' c ∩ O, Set.inter_subset_right, fun a ha b hb k => c2 _ ha.1 _ hb.1 ((p a b).2 k), fun a ha b hb d hd h1 h2 h3 => ?_, fun a ha b hb h1 h2 => ?_⟩
    · rcases c3 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ ((p _ _).2 h1) ((p _ _).2 h2) ((p _ _).2 h3) with k | k | k
      exacts [Or.inl ⟨k, ha⟩, Or.inr (Or.inl ⟨k, hb⟩), Or.inr (Or.inr ⟨k, hd⟩)]
    · exact (c4 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ((p _ _).2 h1) (by rw [hi, hi]; exact h2)).imp (fun k => ⟨k, ha⟩) fun k => ⟨k, hb⟩
  · rintro ⟨c, c1, c2, c3, c4⟩
    refine ⟨i '' c, Set.image_mono c1, ?_, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ k; exact c2 a ha b hb ((p a b).1 k)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _ ⟨d, hd, rfl⟩ h1 h2 h3
      rcases c3 a ha b hb d hd ((p _ _).1 h1) ((p _ _).1 h2) ((p _ _).1 h3) with k | k | k
      exacts [Or.inl ⟨a, k, rfl⟩, Or.inr (Or.inl ⟨b, k, rfl⟩), Or.inr (Or.inr ⟨d, k, rfl⟩)]
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h1 h2
      exact (c4 a ha b hb ((p _ _).1 h1) (by rw [hi, hi] at h2; exact h2)).imp (fun k => ⟨a, k, rfl⟩) fun k => ⟨b, k, rfl⟩

/-- **In an uncolourable family there is no selection on all active rays**: "it would extend by selecting `X` and setting its neighbours to zero". -/
theorem no_sel (hx : IsKS x) (X0 : X ≠ 0) : ¬Sel x X (Perp x) (act x X) := by
  rintro ⟨c, c1, c2, c3, c4⟩
  have r : Cutting.IsRays x := ⟨hx.ne_zero, hx.not_parallel⟩
  obtain ⟨t', ⟨t, ht, tp, m⟩, h⟩ := (ghz_of_isKS hx X0).active.no_choice (Subtype.val ⁻¹' c) fun a ha b hb _ => c2 _ ha _ hb
  have miss : ∀ a ∈ t, a ∉ c := fun a ha hc => h ⟨a, c1 hc⟩ ((m ⟨a, c1 hc⟩).2 ha) hc
  obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := Finset.card_eq_three.1 ht.1
  have o1 : Perp x a b := ht.2 a (by simp) b (by simp) ab
  have o2 : Perp x a d := ht.2 a (by simp) d (by simp) ad
  have o3 : Perp x b d := ht.2 b (by simp) d (by simp) bd
  have key : ∀ a b d, Perp x a b → Perp x a d → Perp x b d → (∀ r : ℝ, x a ≠ r • X) → (∀ r : ℝ, x b ≠ r • X) → a ∉ c → b ∉ c → ⟪x d, X⟫_ℝ = 0 → False := by
    intro a b d h1 h2 h3 na nb ha hb hd
    have sp := span_of r h1 h2.symm h3.symm hd
    have ac : ∀ a b, Perp x a b → (∀ r : ℝ, x a ≠ r • X) → (∀ r : ℝ, x b ≠ r • X) → Perp x d a → Perp x d b → Active x X a := fun a b h na nb da db => ⟨fun k => by
      -- `a` and `d` perpendicular to `X`: then `b` is on its line
      obtain ⟨t, e⟩ := FifteenActive.perp_unique (hx.ne_zero a) (hx.ne_zero d) da.symm X0 h.symm db.symm (by rw [real_inner_comm]; exact k) (by rw [real_inner_comm]; exact hd)
      exact nb t e, na⟩
    rcases c4 a (ac a b h1 na nb h2.symm h3.symm) b (ac b a h1.symm nb na h3.symm h2.symm) h1 sp with k | k
    exacts [ha k, hb k]
  have na := tp a (by simp)
  have nb := tp b (by simp)
  have nd := tp d (by simp)
  have ma := miss a (by simp)
  have mb := miss b (by simp)
  have md := miss d (by simp)
  by_cases h1 : ⟪x a, X⟫_ℝ = 0
  · exact key b d a o3 o1.symm o2.symm nb nd mb md h1
  by_cases h2 : ⟪x b, X⟫_ℝ = 0
  · exact key a d b o2 o1 o3.symm na nd ma md h2
  by_cases h3 : ⟪x d, X⟫_ℝ = 0
  · exact key a b d o1 o2 o3 na nb ma mb h3
  rcases c3 a ⟨h1, na⟩ b ⟨h2, nb⟩ d ⟨h3, nd⟩ o1 o2 o3 with k | k | k
  exacts [ma k, mb k, md k]

/-- No selection: a proof of contextuality in the sense of 028. -/
theorem ghz_of (hx : Cutting.IsRays x) (X0 : X ≠ 0) (h : ¬Sel x X (Perp x) O) : IsGHZ (fun w : O => x w) X
    (FifteenActive.bases (fun w : O => x w) ∪ {t | ∃ a b : O, a ≠ b ∧ t = {a, b} ∧ Perp x a b ∧ X ∈ Submodule.span ℝ {x a, x b}}) := by
  refine ⟨X0, fun w => hx.ne_zero _, fun v w hvw r => hx.not_parallel _ _ (fun e => hvw (Subtype.ext e)) r, ?_, ?_, ?_⟩
  · rintro t (ht | ⟨a, b, -, rfl, o, -⟩) u hu v hv uv
    · exact ht.2 u hu v hv uv
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      exacts [absurd rfl uv, o, o.symm, absurd rfl uv]
  · rintro t (ht | ⟨a, b, -, rfl, -, s⟩)
    · exact mem_span_base (fun w => hx.ne_zero _) ht X
    · rwa [Finset.coe_insert, Finset.coe_singleton, Set.image_pair]
  · intro c hc
    by_contra k
    push Not at k
    refine h ⟨Subtype.val '' c, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, -, rfl⟩; exact a.2
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ o; exact hc a ha b hb (fun e => perp_ne hx o (congrArg _ e)) o
    · intro a ha b hb d hd h1 h2 h3
      have n : ∀ {u v : V} (hu : u ∈ O) (hv : v ∈ O), Perp x u v → (⟨u, hu⟩ : O) ≠ ⟨v, hv⟩ := fun hu hv o e => perp_ne hx o (congrArg Subtype.val e)
      have tb : ({⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩} : Finset O) ∈ FifteenActive.bases (fun w : O => x w) := by
        refine ⟨Finset.card_eq_three.2 ⟨_, _, _, n ha hb h1, n ha hd h2, n hb hd h3, rfl⟩, fun u hu v hv uv => ?_⟩
        change Perp x u v
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        exacts [absurd rfl uv, h1, h2, h1.symm, absurd rfl uv, h3, h2.symm, h3.symm, absurd rfl uv]
      obtain ⟨u, hu, uc⟩ := k _ (Or.inl tb)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [Or.inl ⟨_, uc, rfl⟩, Or.inr (Or.inl ⟨_, uc, rfl⟩), Or.inr (Or.inr ⟨_, uc, rfl⟩)]
    · intro a ha b hb h1 h2
      obtain ⟨u, hu, uc⟩ := k {⟨a, ha⟩, ⟨b, hb⟩} (Or.inr ⟨⟨a, ha⟩, ⟨b, hb⟩, fun e => perp_ne hx h1 (congrArg Subtype.val e), rfl, h1, h2⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      exacts [Or.inl ⟨_, uc, rfl⟩, Or.inr ⟨_, uc, rfl⟩]

/-- **"Every restriction retaining `Y` on at most sixteen active rays admits an independent selection"**, if at most nine rays are nonorthogonal to both (057zm, section 1). -/
theorem sixteen (h : Enumeration) (h16 : SeventeenActive.OnlyOne16) [Fintype V] (hx : Cutting.IsRays x) (X0 : X ≠ 0) (f9 : (off x X Y).card ≤ 9) (hO : O ⊆ act x X) (hq : ∃ q ∈ O, On x Y q)
    (h16' : O.ncard ≤ 16) : Sel x X (Perp x) O := by
  by_contra n
  obtain ⟨q, qO, r, e⟩ := hq
  have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero q (by rw [e, zero_smul])
  obtain ⟨B, hB, k⟩ := ten_beside' h h16 (ghz_of hx X0 n) (fun w => hO w.2) Set.subset_union_left (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact h16') ⟨q, qO⟩
  refine absurd (hB.trans (show B.card ≤ (off x X Y).card from ?_)) (by omega)
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  refine Finset.card_le_card fun v hv => ?_
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
  obtain ⟨w1, w2⟩ := k w hw
  refine mem_off.2 ⟨hO w.2, fun k => w2 ?_, fun t k => ?_⟩
  · change ⟪x q, x w⟫_ℝ = 0
    rw [e, real_inner_smul_left, real_inner_comm]; exact mul_eq_zero_of_right _ k
  · refine hx.not_parallel q w.1 (fun e => w1 (Subtype.ext e.symm)) (t * r⁻¹) ?_
    change x w.1 = _ at k
    rw [k, e, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one]

end ElevenOffTwo
