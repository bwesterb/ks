import EighteenActive.Statement

/-! # A selection extends to a colouring (math-model 030c, "One selection for all placements") -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive

namespace EighteenActive

variable {V : Type} {x : V → E} {p : E}

/-- A nonzero vector at a right angle to both rays of a pair spanning `p` is at a right angle to `p`. -/
theorem SpanPair.hor {b d : V} (h : SpanPair x p b d) {k : E} (h1 : ⟪k, x b⟫_ℝ = 0)
    (h2 : ⟪k, x d⟫_ℝ = 0) : ⟪k, p⟫_ℝ = 0 := by
  obtain ⟨r, s, e⟩ := Submodule.mem_span_pair.1 h.2.2.2
  rw [← e, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1, h2]; simp

theorem SpanPair.symm {b d : V} (h : SpanPair x p b d) : SpanPair x p d b :=
  ⟨h.2.1, h.1, symm0 h.2.2.1, by rw [Set.pair_comm]; exact h.2.2.2⟩

/-- A base with two active rays and a ray at a right angle to `p`: the two span `p`. -/
theorem spanPair_of (h0 : ∀ v, x v ≠ 0) {a b d : V} (hb : Active x p b) (hd : Active x p d)
    (ab : ⟪x a, x b⟫_ℝ = 0) (ad : ⟪x a, x d⟫_ℝ = 0) (bd : ⟪x b, x d⟫_ℝ = 0) (ap : ⟪x a, p⟫_ℝ = 0) :
    SpanPair x p b d := by
  obtain ⟨r, s, e⟩ := mem_span_pair (h0 b) (h0 d) (h0 a) bd ab ad ap
  exact ⟨hb, hd, bd, Submodule.mem_span_pair.2 ⟨r, s, e.symm⟩⟩

/-- **The extension.**  A selection on the active rays gives a colouring of all rays with `p` at 0: any
number of rays at a right angle to `p`, the ray `p` itself present or not, the system finite or not. -/
theorem Selection.colouring (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (hp : p ≠ 0) {S : Set {w // Active x p w}}
    (h : Selection (fun w : {w // Active x p w} => x w.1) p S) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
      ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c := by
  classical
  set y : {w // Active x p w} → E := fun w => x w.1 with hy
  have ne : ∀ w, y w ≠ 0 := fun w => h0 _
  let K : Set E := {k | k ≠ 0 ∧ ∃ b d, SpanPair y p b d ∧ b ∉ S ∧ d ∉ S ∧ ⟪k, y b⟫_ℝ = 0 ∧
    ⟪k, y d⟫_ℝ = 0}
  -- two pairs with a common ray have the same third ray
  have share : ∀ b d d' (k m : E), k ≠ 0 → m ≠ 0 → SpanPair y p b d → SpanPair y p b d' →
      ⟪k, y b⟫_ℝ = 0 → ⟪k, y d⟫_ℝ = 0 → ⟪m, y b⟫_ℝ = 0 → ⟪m, y d'⟫_ℝ = 0 → Dir m k := by
    intro b d d' k m hk hm h1 h2 kb kd mb md
    exact dir_perp' hp (fun r e => b.2.2 r e) hm hk mb (h2.hor mb md) kb (h1.hor kb kd)
  refine ZeroV.colouring (S := y '' S) (K := K) ⟨hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ h0 hn
  · rintro _ ⟨a, ha, rfl⟩; exact (h.active a ha).1
  · rintro k ⟨-, b, d, hs, -, -, kb, kd⟩; exact hs.hor kb kd
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hd
    exact h.one a ha b hb (by rintro rfl; exact hd (Dir.refl _))
  · rintro _ ⟨a, ha, rfl⟩ k ⟨hk, b, d, hs, hb, hd, kb, kd⟩
    exact h.three a ha b d hs hb hd k hk kb kd
  · rintro k ⟨hk, b, d, hs, hb, hd, kb, kd⟩ m ⟨hm, b', d', hs', hb', hd', mb, md⟩ hdir
    refine h.four b d b' d' hs hs' hb hd hb' hd' ?_ ?_ ?_ ?_ k m hk hm kb kd mb md
    · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs hs' kb kd mb md)
    · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs hs'.symm kb kd md mb)
    · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs.symm hs' kd kb mb md)
    · rintro rfl; exact hdir (share _ _ _ _ _ hk hm hs.symm hs'.symm kd kb md mb)
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ u w hu hw up wp ua wb
    by_cases hab : a = b
    · subst hab
      have d := dir_perp' hp (fun r e => a.2.2 r e) hu hw ua up wb wp
      rw [Ne, d.zero_iff]; exact inner_self_ne_zero.2 hw
    · exact h.two a ha b hb hab u w hu hw up wp ua wb
  · intro a b d hb hd ab ad bd
    by_cases bS : (⟨b, hb⟩ : {w // Active x p w}) ∈ S
    · exact ⟨b, by simp, _, Or.inl ⟨_, bS, rfl⟩, Dir.refl _⟩
    by_cases dS : (⟨d, hd⟩ : {w // Active x p w}) ∈ S
    · exact ⟨d, by simp, _, Or.inl ⟨_, dS, rfl⟩, Dir.refl _⟩
    by_cases ap : ⟪x a, p⟫_ℝ = 0
    · have hs := spanPair_of h0 hb hd ab ad bd ap
      exact ⟨a, by simp, x a, Or.inr ⟨h0 a, ⟨b, hb⟩, ⟨d, hd⟩, ⟨⟨hb.1, hb.2⟩, ⟨hd.1, hd.2⟩, bd, hs.2.2.2⟩,
        bS, dS, ab, ad⟩, Dir.refl _⟩
    · have ha : Active x p a := by
        refine ⟨ap, fun r e => ?_⟩
        rw [e, real_inner_smul_left] at ab
        rcases mul_eq_zero.1 ab with hr | hr
        · exact h0 a (by rw [e, hr, zero_smul])
        · exact hb.1 (symm0 hr)
      have hself : ∀ v, ⟪x v, x v⟫_ℝ ≠ 0 := fun v => inner_self_ne_zero.2 (h0 v)
      have nab : a ≠ b := by rintro rfl; exact hself _ ab
      have nad : a ≠ d := by rintro rfl; exact hself _ ad
      have nbd : b ≠ d := by rintro rfl; exact hself _ bd
      obtain ⟨c, hc, hcS⟩ := h.hits {⟨a, ha⟩, ⟨b, hb⟩, ⟨d, hd⟩} ⟨Finset.card_eq_three.2
          ⟨_, _, _, by simpa using nab, by simpa using nad, by simpa using nbd, rfl⟩, by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro u (rfl | rfl | rfl) w (rfl | rfl | rfl) huw <;>
          first | exact absurd rfl huw | assumption | (apply symm0; assumption)⟩
        fun c _ => ⟨c.2.1, c.2.2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨a, by simp, _, Or.inl ⟨_, hcS, rfl⟩, Dir.refl _⟩
      · exact absurd hcS bS
      · exact absurd hcS dS

/-- **No selection in a Kochen-Specker system**, for any direction `p`. -/
theorem no_selection (hx : IsKS x) (hp : p ≠ 0) (S : Set {w // Active x p w}) :
    ¬Selection (fun w : {w // Active x p w} => x w.1) p S := by
  intro h
  obtain ⟨c, hc, hm⟩ := h.colouring hx.ne_zero hx.not_parallel hp
  obtain ⟨t, ht, hno⟩ := (ghz_of_isKS hx hp).no_choice c hc
  obtain ⟨a, ha, hac⟩ := hm t ht
  exact hno a ha hac

end EighteenActive
