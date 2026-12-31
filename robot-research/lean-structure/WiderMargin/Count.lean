import WiderMargin.Strip
import WiderMargin.Contacts

/-!
# From a table to a selection (056bp36, sections 1 and 2)

`select`: inequality (2) for one table; no contact hypothesis, the bound `m` on the contacts is an argument.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open NineRequired (ov U)
open SevenApart EightMargin

namespace WiderMargin

variable {V : Type} {x : V → E} {v : E} {δ : ℝ} {F : Finset (Finset V)}

/-- **A high ray** (sections 1 and 2): a ray of height at least `32/33` in one of at most eight bases, then 027e for the others. -/
theorem of_high (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card ≤ 8) (h1 : δ ≤ 1 / 33) {t : Finset V} (ht : t ∈ F) {z : V} (hz : z ∈ t)
    (h : 32 / 33 ≤ cosSq v (x z)) : Selects x v F δ := by
  classical
  obtain ⟨c, c1, c2, c3⟩ := margin_seven V x v (F.erase t) hx hv (fun s hs => hF s (Finset.mem_of_mem_erase hs)) (by rw [Finset.card_erase_of_mem ht]; omega)
  have key : ∀ b ∈ c, ⟪x z, x b⟫_ℝ ≠ 0 := fun b hb h0 => by linarith [height_two hv (hx.ne_zero z) (hx.ne_zero b) h0, c3 b hb]
  refine ⟨{z} ∪ c, ?_, fun s hs => ?_, ?_⟩
  · rintro b (hb | hb) b' (hb' | hb') hne h0
    · exact hne ((Set.mem_singleton_iff.1 hb).trans (Set.mem_singleton_iff.1 hb').symm)
    · rw [Set.mem_singleton_iff.1 hb] at h0; exact key b' hb' h0
    · rw [Set.mem_singleton_iff.1 hb', real_inner_comm] at h0; exact key b hb h0
    · exact c1 b hb b' hb' hne h0
  · by_cases e : s = t
    · exact ⟨z, e ▸ hz, Or.inl rfl⟩
    · obtain ⟨b, hb, hbc⟩ := c2 s (Finset.mem_erase.2 ⟨e, hs⟩)
      exact ⟨b, hb, Or.inr hbc⟩
  · rintro b (hb | hb)
    · rw [Set.mem_singleton_iff.1 hb]; linarith
    · linarith [c3 b hb]

/-- **Two low slots in one base**: `1/66` suffices. -/
theorem of_two_low (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hc : F.card ≤ 8) (h1 : δ ≤ 1 / 66) {t : Finset V} (ht : t ∈ F) {a b : V} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) (la : cosSq v (x a) ≤ δ) (lb : cosSq v (x b) ≤ δ) : Selects x v F δ := by
  obtain ⟨c, hc', hac, hbc⟩ := third_of (hF t ht) a b
  have hs := height_sum hx hv (hF t ht) ha hb hc' hab hac hbc
  exact of_high hx hv hF hc (by linarith) ht hc' (by linarith)

/-- **Inequality (2)**: eight bases, `b` of them with a low slot, no two low slots in one base, at most `m` contacts between the other rays.  `s = 0`, or `1/N + δ₀ ≤ 1/33` (`η = s/N`). -/
theorem select {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {P L C δ₀ η β : ℝ} (T : Score p w P L C δ₀ η β) (hη : η = 0 ∨ η + δ₀ ≤ 1 / 33) (hx : IsRays x) (hv : v ≠ 0)
    (hF : ∀ t ∈ F, IsBase x t) (hc : F.card = 8) (d0 : 0 ≤ δ) (hδ : δ ≤ δ₀) (h66 : δ ≤ 1 / 66) (C0 : 0 ≤ C) {b m : ℕ} (hb : (tou (act x v δ) F).card = b) (hm : (contacts x (act x v δ) F).card ≤ m)
    (hbig : b * (P - β) + (8 - b) * (P - L) + m * C < P) : Selects x v F δ := by
  classical
  by_contra hcon
  have hno : ∀ c : Set V, c ⊆ act x v δ → NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c := by
    intro c c1 c2
    by_contra h
    push Not at h
    exact hcon ⟨c, c2, h, c1⟩
  have low : ∀ {a}, a ∉ act x v δ → cosSq v (x a) ≤ δ := fun h => not_lt.1 h
  have pos : ∀ a ∈ act x v δ, 0 < cosSq v (x a) := fun a h => d0.trans_lt h
  have cl := fun {t} (ht : t ∈ F) => (hF t ht).isClique
  have := winners hx hv hF pos hno T.p_nonneg T.w_nonneg T.w_le T.contact (fun t => if Touched (act x v δ) t then β else L) (fun t ht => ?_)
    (contacts x (act x v δ) F) (fun k hk => by obtain ⟨S, -, T, -, a, b, e, h⟩ := mem_contacts.1 hk; exact ⟨a, b, e, h.avS, h.avT, h.orth⟩)
    (fun S hS T hT a b h => mem_contacts.2 ⟨S, hS, T, hT, a, b, rfl, h⟩)
  · rw [T.sum, ← Finset.sum_filter_add_sum_filter_not F (Touched (act x v δ)),
      Finset.sum_congr rfl (g := fun _ => P - β) (fun t ht => by rw [if_pos (Finset.mem_filter.1 ht).2]),
      Finset.sum_congr (s₁ := F.filter fun t => ¬Touched (act x v δ) t) rfl (g := fun _ => P - L) (fun t ht => by rw [if_neg (Finset.mem_filter.1 ht).2]),
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at this
    have h1 : (F.filter (Touched (act x v δ))).card = b := by rw [← hb]; unfold tou; congr!
    have h2 : ((F.filter fun t => ¬Touched (act x v δ) t).card : ℝ) = 8 - b := by
      have := Finset.card_filter_add_card_filter_not (s := F) (Touched (act x v δ))
      rw [hc, h1] at this
      rw [eq_sub_iff_add_eq']; exact_mod_cast this
    rw [h1, h2] at this
    have h3 : ((contacts x (act x v δ) F).card : ℝ) * C ≤ m * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) C0
    linarith
  · obtain ⟨a, b, c, hab, hac, hbc, e⟩ := Finset.card_eq_three.1 (hF t ht).card_eq
    have ha : a ∈ t := by simp [e]
    have hb' : b ∈ t := by simp [e]
    have hc' : c ∈ t := by simp [e]
    split_ifs with h
    · obtain ⟨z, hz, h0⟩ := h
      obtain ⟨a, ha, hza, -⟩ := third_of (hF t ht) z z
      obtain ⟨b, hb, hzb, hab⟩ := third_of (hF t ht) z a
      have hs := height_sum hx hv (hF t ht) hz ha hb hza hzb hab
      have lz := low h0
      have aA : a ∈ act x v δ := by
        by_contra h'
        exact hcon (of_two_low hx hv hF hc.le h66 ht hz ha hza lz (low h'))
      have bA : b ∈ act x v δ := by
        by_contra h'
        exact hcon (of_two_low hx hv hF hc.le h66 ht hz hb hzb lz (low h'))
      have z0 : 0 ≤ cosSq v (x z) := by unfold cosSq; positivity
      have hη' : η < cosSq v (x a) ∧ η < cosSq v (x b) := by
        rcases hη with h | h
        · subst h; exact ⟨pos a aA, pos b bA⟩
        · constructor
          · by_contra h'
            push Not at h'
            exact hcon (of_high hx hv hF hc.le (by linarith) ht hb (by linarith))
          · by_contra h'
            push Not at h'
            exact hcon (of_high hx hv hF hc.le (by linarith) ht ha (by linarith))
      exact Or.inr ⟨a, ha, b, hb, hab, aA, bA, T.pair _ _ hη'.1 hη'.2 (by linarith) (by linarith)⟩
    · have cA : ∀ c ∈ t, c ∈ act x v δ := fun c hc => by by_contra h'; exact h ⟨c, hc, h'⟩
      exact Or.inl ⟨a, ha, b, hb', c, hc', hab, hac, hbc, cA a ha, cA b hb', cA c hc',
        T.triple _ _ _ (pos a (cA a ha)) (pos b (cA b hb')) (pos c (cA c hc')) (height_sum hx hv (hF t ht) ha hb' hc' hab hac hbc)⟩

end WiderMargin
