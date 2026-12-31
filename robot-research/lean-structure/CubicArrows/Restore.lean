import CubicArrows.Statement
import TypeCosts.Costs

/-! # Restoring deleted bases, in any graph

No geometry: `W` is any set, `G` any graph, the "bases" are any finite sets. -/

open TypeCosts Classical

namespace CubicArrows

variable {W : Type*} {G : SimpleGraph W} {F P D : Finset (Finset W)} {S c : Set W} {A : Finset W} {a : W}

/-- **Restoration.**  If the bases `P` are marked one after the other, every colouring of the other bases in which `S` is 0 gives a colouring of
all bases in which `S` is 0.  (Restore the last marked base first.) -/
theorem Discharged.restore (hP : Discharged G F S P) :
    ∀ c, Colours G (F \ P) c → (∀ y ∈ S, y ∉ c) → ∃ c', Colours G F c' ∧ ∀ y ∈ S, y ∉ c' := by
  induction hP with
  | nil => exact fun c hc h0 => ⟨c, by simpa using hc, h0⟩
  | @cons P A a _ hA ha only haS near ih =>
    intro c hc h0
    by_cases hit : ∃ w ∈ A, w ∈ c
    · refine ih c ⟨hc.indep, fun t ht => ?_⟩ h0
      by_cases e : t = A
      · exact e ▸ hit
      · rw [Finset.mem_sdiff] at ht
        exact hc.meets t (by simp [ht.1, ht.2, e])
    · push Not at hit
      let c0 : Set W := {v | v ∈ c ∧ ∃ t ∈ F \ insert A P, v ∈ t}
      have key : ∀ w ∈ c0, ¬G.Adj a w := by
        rintro w ⟨hw, t, ht, hwt⟩ k
        rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at ht
        rcases near w k with m | m | m
        exacts [hit w m hw, h0 w m hw, ht.2.2 (m t ht.1 hwt)]
      refine ih (insert a c0) ⟨?_, fun t ht => ?_⟩ ?_
      · rintro p (rfl | hp) q (rfl | hq) k
        exacts [G.loopless.irrefl _ k, key q hq k, key p hp k.symm, hc.indep p hp.1 q hq.1 k]
      · by_cases e : t = A
        · exact ⟨a, e ▸ ha, Or.inl rfl⟩
        · rw [Finset.mem_sdiff] at ht
          have ht' : t ∈ F \ insert A P := by simp [ht.1, ht.2, e]
          obtain ⟨w, hw, hwc⟩ := hc.meets t ht'
          exact ⟨w, hw, Or.inr ⟨hwc, t, ht', hw⟩⟩
      · rintro y hy (rfl | k)
        exacts [haS hy, h0 y hy k.1]

theorem Discharged.sub (hP : Discharged G F S P) : P ⊆ F := by
  induction hP with
  | nil => simp
  | cons _ hA _ _ _ _ ih => exact Finset.insert_subset hA ih

/-- If a list has no colouring, then after deleting marked bases every colouring gives 1 to a member of `S`. -/
theorem Discharged.one_of (hP : Discharged G F S P) (h : NoColours G F) (hc : Colours G (F \ P) c) : ∃ y ∈ S, y ∈ c := by
  by_contra hn
  push Not at hn
  obtain ⟨c', h1, -⟩ := hP.restore c hc hn
  exact h c' h1

/-- **To mark all of `P` it is enough that one can always go on.** -/
theorem discharged_of_peel (h : ∀ Q ⊂ P, ∃ A ∈ P, A ∉ Q ∧ A ∈ F ∧ ∃ a ∈ A, (∀ t ∈ F, a ∈ t → t = A) ∧ a ∉ S ∧
    ∀ w, G.Adj a w → w ∈ A ∨ w ∈ S ∨ ∀ t ∈ F, w ∈ t → t ∈ Q) : Discharged G F S P := by
  have key : ∀ n ≤ P.card, ∃ Q ⊆ P, Q.card = n ∧ Discharged G F S Q := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨∅, by simp, rfl, .nil⟩
    | succ n ih =>
      intro hn
      obtain ⟨Q, hQ, e, hd⟩ := ih (by omega)
      obtain ⟨A, hAP, hAQ, hAF, a, ha, h1, h2, h3⟩ := h Q (hQ.ssubset_of_ne (by rintro rfl; omega))
      exact ⟨insert A Q, Finset.insert_subset hAP hQ, by rw [Finset.card_insert_of_notMem hAQ, e], hd.cons hAF ha h1 h2 h3⟩
  obtain ⟨Q, hQ, e, hd⟩ := key _ le_rfl
  rwa [Finset.eq_of_subset_of_card_le hQ e.ge] at hd

/-- **Simultaneous restoration** without an order: every base of `P` has a ray `σ A` that lies in no other base, no two of these are joined, and
their other neighbours lie outside all remaining bases. -/
theorem restore_all (σ : Finset W → W) (hs : ∀ A ∈ P, σ A ∈ A ∧ (∀ t ∈ F, σ A ∈ t → t = A) ∧ ∀ w, G.Adj (σ A) w → w ∈ A ∨ ∀ t ∈ F, w ∈ t → t ∈ P)
    (hn : ∀ A ∈ P, ∀ B ∈ P, ¬G.Adj (σ A) (σ B)) (hc : Colours G (F \ P) c) : ∃ c', Colours G F c' := by
  let c0 : Set W := {v | v ∈ c ∧ ∃ t ∈ F \ P, v ∈ t}
  let N : Set W := {v | ∃ A ∈ P, v = σ A ∧ ∀ w ∈ A, w ∉ c0}
  have key : ∀ v ∈ N, ∀ w ∈ c0, ¬G.Adj v w := by
    rintro _ ⟨A, hA, rfl, h0⟩ w hw k
    rcases (hs A hA).2.2 w k with m | m
    · exact h0 w m hw
    · obtain ⟨-, t, ht, hwt⟩ := hw
      rw [Finset.mem_sdiff] at ht
      exact ht.2 (m t ht.1 hwt)
  refine ⟨c0 ∪ N, ?_, fun t ht => ?_⟩
  · rintro p (hp | hp) q (hq | hq) k
    · exact hc.indep p hp.1 q hq.1 k
    · exact key q hq p hp k.symm
    · exact key p hp q hq k
    · obtain ⟨A, hA, rfl, -⟩ := hp
      obtain ⟨B, hB, rfl, -⟩ := hq
      exact hn A hA B hB k
  · by_cases hP : t ∈ P
    · by_cases hit : ∃ w ∈ t, w ∈ c0
      · obtain ⟨w, h1, h2⟩ := hit; exact ⟨w, h1, Or.inl h2⟩
      · push Not at hit; exact ⟨σ t, (hs t hP).1, Or.inr ⟨t, hP, rfl, hit⟩⟩
    · have ht' : t ∈ F \ P := by simp [ht, hP]
      obtain ⟨w, h1, h2⟩ := hc.meets t ht'
      exact ⟨w, h1, Or.inl ⟨h2, t, ht', h1⟩⟩

/-- Fewer bases have more colourings. -/
theorem colours_mono {F' : Finset (Finset W)} (hc : Colours G F c) (h : F' ⊆ F) : Colours G F' c := ⟨hc.indep, fun t ht => hc.meets t (h ht)⟩

/-- Only the 1s inside the bases matter. -/
theorem colours_trim (hc : Colours G F c) : Colours G F (c ∩ cover F) :=
  ⟨fun a ha b hb => hc.indep a ha.1 b hb.1, fun t ht => by
    obtain ⟨w, h1, h2⟩ := hc.meets t ht; exact ⟨w, h1, h2, t, ht, h1⟩⟩

end CubicArrows
