import FourAngles.Statement
import RealEmbeddings.Minimum

/-! # Adjoining bases to a part of a smallest system -/

open scoped InnerProductSpace
open TriangleRules

namespace FourAngles

/-- The labelled vectors `y` (labels may share a line) have no colouring. -/
def NoCol {W : Type} (y : W → E) : Prop := ∀ c : Set W, (∀ v ∈ c, ∀ w ∈ c, v ≠ w → ⟪y v, y w⟫_ℝ ≠ 0) →
  ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ⟪y u, y v⟫_ℝ = 0 ∧ ⟪y u, y w⟫_ℝ = 0 ∧ ⟪y v, y w⟫_ℝ = 0 ∧ u ∉ c ∧ v ∉ c ∧ w ∉ c

/-- Labels on one line are identified: from labelled vectors without a colouring to a system with at most as many rays, and fewer if two
labels share a line. -/
theorem hasKS_of_noCol {W : Type} [Fintype W] {y : W → E} (h0 : ∀ v, y v ≠ 0) (h : NoCol y) :
    ∃ m ≤ Fintype.card W, HasKS m ∧ ((∃ v w, v ≠ w ∧ ∃ r : ℝ, y w = r • y v) → m < Fintype.card W) := by
  classical
  let S : Setoid W :=
    { r := fun a b => ∃ s : ℝ, y b = s • y a
      iseqv := ⟨fun a => ⟨1, by simp⟩, fun {a b} ⟨s, hs⟩ => by
          have : s ≠ 0 := by rintro rfl; exact h0 b (by rw [hs, zero_smul])
          exact ⟨s⁻¹, by rw [hs, smul_smul, inv_mul_cancel₀ this, one_smul]⟩,
        fun {a b c} ⟨s, hs⟩ ⟨t, ht⟩ => ⟨t * s, by rw [ht, hs, smul_smul]⟩⟩ }
  have rep : ∀ a, ∃ s : ℝ, s ≠ 0 ∧ y (Quotient.mk S a).out = s • y a := fun a => by
    obtain ⟨s, hs⟩ : ∃ s : ℝ, y (Quotient.mk S a).out = s • y a := Setoid.symm (Quotient.mk_out (s := S) a)
    exact ⟨s, by rintro rfl; exact h0 _ (by rw [hs, zero_smul]), hs⟩
  have orth : ∀ a b, ⟪y (Quotient.mk S a).out, y (Quotient.mk S b).out⟫_ℝ = 0 ↔ ⟪y a, y b⟫_ℝ = 0 := fun a b => by
    obtain ⟨s, s0, hs⟩ := rep a
    obtain ⟨t, t0, ht⟩ := rep b
    rw [hs, ht, real_inner_smul_left, real_inner_smul_right]
    simp [s0, t0]
  have diff : ∀ a b, ⟪y a, y b⟫_ℝ = 0 → Quotient.mk S a ≠ Quotient.mk S b := fun a b o e => by
    have := (orth a b).2 o
    rw [e, inner_self_eq_zero] at this
    exact h0 _ this
  have ks : IsKS fun q : Quotient S => y q.out :=
    { ne_zero := fun q => h0 _
      not_parallel := fun p q hpq s hs => hpq (by
        rw [← Quotient.out_eq p, ← Quotient.out_eq q]
        exact Quotient.sound ⟨s, hs⟩)
      uncolourable := fun c hc => by
        obtain ⟨u, v, w, -, -, -, uv, uw, vw, hu, hv, hw⟩ := h {a | Quotient.mk S a ∈ c} fun v hv w hw hvw o =>
          hc _ hv _ hw (diff v w o) ((orth v w).2 o)
        exact ⟨_, _, _, diff u v uv, diff u w uw, diff v w vw, (orth u v).2 uv, (orth u w).2 uw, (orth v w).2 vw, hu, hv, hw⟩ }
  refine ⟨Fintype.card (Quotient S), Fintype.card_le_of_surjective _ (Quotient.mk_surjective (s := S)),
    ⟨Quotient S, inferInstance, _, rfl, ks⟩, ?_⟩
  rintro ⟨v, w, hvw, r, e⟩
  exact Fintype.card_lt_of_surjective_not_injective (Quotient.mk S) Quotient.mk_surjective fun i => hvw (i (Quotient.sound ⟨r, e⟩))

variable {V : Type} [Fintype V] {x : V → E} {S : Set V}

/-- Every proper part of a smallest system has a colouring. -/
theorem exists_colouring (hx : IsSmallestKS x) (hS : S ≠ Set.univ) : ∃ c, BowTies.IsColouring x S c := by
  classical
  by_contra hn
  have : NoCol (fun v : S => x v) := fun c hc => by
    by_contra hcon
    push Not at hcon
    refine hn ⟨Subtype.val '' c, ?_, ?_, ?_⟩
    · rintro _ ⟨v, -, rfl⟩; exact v.2
    · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hvw
      exact hc v hv w hw fun e => hvw (congrArg _ e)
    · intro T hT hS
      by_contra hno
      push Not at hno
      have ne : ∀ i j, i ≠ j → (⟨T i, hS i⟩ : S) ≠ ⟨T j, hS j⟩ := fun i j hij e => by
        have := hT i j hij
        rw [BowTies.Orth, show T i = T j from congrArg Subtype.val e, inner_self_eq_zero] at this
        exact hx.ks.ne_zero _ this
      have out : ∀ i, (⟨T i, hS i⟩ : S) ∉ c := fun i hi => hno i ⟨_, hi, rfl⟩
      exact out 2 (hcon ⟨T 0, hS 0⟩ ⟨T 1, hS 1⟩ ⟨T 2, hS 2⟩ (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
        (hT 0 1 (by decide)) (hT 0 2 (by decide)) (hT 1 2 (by decide)) (out 0) (out 1))
  obtain ⟨m, hm, h, -⟩ := hasKS_of_noCol (fun v => hx.ks.ne_zero _) this
  refine hx.least m (hm.trans_lt ?_) h
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem S).1 hS
  exact Fintype.card_subtype_lt hv

/-- `S` with new vectors `z`. -/
def adj {W : Type} (x : V → E) (S : Set V) (z : W → E) : S ⊕ W → E := Sum.elim (fun v => x v) z

/-- If no colouring of `S` can be continued to the new vectors, there is no colouring at all. -/
theorem noCol_adj {W : Type} {z : W → E} (hx : ∀ v, x v ≠ 0) (h : ∀ c, BowTies.IsColouring x S c → ∀ d : Set W,
    (∀ v ∈ d, ∀ w ∈ d, v ≠ w → ⟪z v, z w⟫_ℝ ≠ 0) → (∀ v ∈ c, ∀ w ∈ d, ⟪x v, z w⟫_ℝ ≠ 0) →
    ∃ u v w, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ ⟪z u, z v⟫_ℝ = 0 ∧ ⟪z u, z w⟫_ℝ = 0 ∧ ⟪z v, z w⟫_ℝ = 0 ∧ u ∉ d ∧ v ∉ d ∧ w ∉ d) :
    NoCol (adj x S z) := by
  intro c hc
  by_contra hcon
  push Not at hcon
  have C : BowTies.IsColouring x S {v | ∃ hv : v ∈ S, Sum.inl ⟨v, hv⟩ ∈ c} := by
    refine ⟨fun v ⟨hv, _⟩ => hv, ?_, ?_⟩
    · rintro v ⟨hv, hv'⟩ w ⟨hw, hw'⟩ hvw
      exact hc _ hv' _ hw' (fun e => hvw (by simpa using e))
    · intro T hT hS
      by_contra hno
      push Not at hno
      have ne : ∀ i j, i ≠ j → (Sum.inl ⟨T i, hS i⟩ : S ⊕ W) ≠ Sum.inl ⟨T j, hS j⟩ := fun i j hij e => by
        have := hT i j hij
        rw [BowTies.Orth, show T i = T j by simpa using e, inner_self_eq_zero] at this
        exact hx _ this
      have out : ∀ i, (Sum.inl ⟨T i, hS i⟩ : S ⊕ W) ∉ c := fun i hi => hno i ⟨hS i, hi⟩
      exact out 2 (hcon _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
        (hT 0 1 (by decide)) (hT 0 2 (by decide)) (hT 1 2 (by decide)) (out 0) (out 1))
  obtain ⟨u, v, w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h _ C {w | Sum.inr w ∈ c}
    (fun v hv w hw hvw => hc _ hv _ hw fun e => hvw (by simpa using e)) (fun v ⟨hv, hv'⟩ w hw => hc _ hv' _ hw (by simp))
  exact h9 (hcon (Sum.inr u) (Sum.inr v) (Sum.inr w) (by simpa using h1) (by simpa using h2) (by simpa using h3) h4 h5 h6 h7 h8)

/-- **Three forced ones never block the three rays of one base**, if at least four rays lie outside `S`. -/
theorem no_fit (hx : IsSmallestKS x) (hS : Nat.card S + 4 ≤ Fintype.card V) {P Q R : V} (hP : ForcedOneIn x S P) (hQ : ForcedOneIn x S Q)
    (hR : ForcedOneIn x S R) : ¬ThreeSquares.Fits (x P) (x Q) (x R) := by
  classical
  rintro ⟨a, b, c, ⟨a0, b0, c0, ab, ac, bc⟩, h1, h2, h3⟩
  have N : NoCol (adj x S ![a, b, c]) := noCol_adj hx.ks.ne_zero fun d hd e _ hde =>
    ⟨0, 1, 2, by decide, by decide, by decide, ab, ac, bc, fun h => hde _ (hP.2 d hd) _ h (by rw [real_inner_comm]; exact h1),
      fun h => hde _ (hQ.2 d hd) _ h (by rw [real_inner_comm]; exact h2), fun h => hde _ (hR.2 d hd) _ h (by rw [real_inner_comm]; exact h3)⟩
  obtain ⟨m, hm, h, -⟩ := hasKS_of_noCol (by rintro (v | i); exacts [hx.ks.ne_zero _, by fin_cases i <;> assumption]) N
  rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card] at hm
  exact hx.least m (by omega) h

/-- `S` with two bases as in `TwoBases`, blocked by forced ones: no colouring. -/
theorem noCol_two (hx : ∀ v, x v ≠ 0) {p q s t : V} (hp : ForcedOneIn x S p) (hq : ForcedOneIn x S q) (hs : ForcedOneIn x S s)
    (ht : ForcedOneIn x S t) {F G : Fin 3 → E} (h : TwoBases (x p) (x q) (x s) (x t) F G) : NoCol (adj x S (Sum.elim F G)) := by
  refine noCol_adj hx fun d hd e he hde => ?_
  have f1 : Sum.inl 1 ∉ e := fun h' => hde _ (hp.2 d hd) _ h' h.pu
  have f2 : Sum.inl 2 ∉ e := fun h' => hde _ (hq.2 d hd) _ h' h.qv
  have g1 : Sum.inr 1 ∉ e := fun h' => hde _ (hs.2 d hd) _ h' h.sw
  have g2 : Sum.inr 2 ∉ e := fun h' => hde _ (ht.2 d hd) _ h' h.tz
  by_cases f0 : Sum.inl 0 ∈ e
  · exact ⟨Sum.inr 0, Sum.inr 1, Sum.inr 2, by simp, by simp, by simp, h.g_orth 0 1 (by decide), h.g_orth 0 2 (by decide),
      h.g_orth 1 2 (by decide), fun g0 => he _ f0 _ g0 (by simp) h.xy, g1, g2⟩
  · exact ⟨Sum.inl 0, Sum.inl 1, Sum.inl 2, by simp, by simp, by simp, h.f_orth 0 1 (by decide), h.f_orth 0 2 (by decide),
      h.f_orth 1 2 (by decide), f0, f1, f2⟩

/-- **No coincidences** (057zzr, end of section 1): in a smallest system with exactly six rays outside `S`, no two of the vectors of `S` and of
the two bases of a placement lie on one line. -/
theorem no_coincidence (hx : IsSmallestKS x) (hS : Nat.card S + 6 = Fintype.card V) {p q s t : V} (hp : ForcedOneIn x S p)
    (hq : ForcedOneIn x S q) (hs : ForcedOneIn x S s) (ht : ForcedOneIn x S t) {F G : Fin 3 → E}
    (h : TwoBases (x p) (x q) (x s) (x t) F G) (v w : S ⊕ (Fin 3 ⊕ Fin 3)) (hvw : v ≠ w) :
    Different (adj x S (Sum.elim F G) v) (adj x S (Sum.elim F G) w) := by
  classical
  intro r e
  obtain ⟨m, -, h1, h2⟩ := hasKS_of_noCol
    (by rintro (v | i | i); exacts [hx.ks.ne_zero _, h.f_ne i, h.g_ne i]) (noCol_two hx.ks.ne_zero hp hq hs ht h)
  have := h2 ⟨v, w, hvw, r, e⟩
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card] at this
  exact hx.least m (by omega) h1

end FourAngles
