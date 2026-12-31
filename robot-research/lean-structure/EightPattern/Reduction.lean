import EightPattern.Sound
import AlmostAllContacts.Eight

/-!
# From bases to the search

`start`: the partial table in which only the three missing contacts `0, 5`; `1, 6`; `2, 7` are known.  If it is excluded (`Bad8 2 start`), then
eight disjoint bases with 25 contacts have the pattern `shown8`.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open TwoMoreLines (DisjointBases contacts)

namespace EightPattern
open AlmostAllContacts
open SevenFrames (f3)

/-- Three missing contacts, nothing else known. -/
def start : ℕ := hz 2

/-- **What the search has to show.** -/
def Excluded : Prop := Bad8 2 start

lemma start_iff : ∀ i : Fin 8, ∀ j : Fin 8, (dg start i j = 0 ∨ (dg start i j = 4 ∧ InList [(0, 5), (1, 6), (2, 7)] i j)) ∧
    (InList [(0, 5), (1, 6), (2, 7)] i j → dg (hz 2) i j = 4) := by decide +kernel

/-- Two more bases. -/
lemma two_more {a b c d e f : ℕ} (h : a < 8 ∧ b < 8 ∧ c < 8 ∧ d < 8 ∧ e < 8 ∧ f < 8) (hn : [a, b, c, d, e, f].Nodup) :
    ∃ g k, g < 8 ∧ k < 8 ∧ [g, k, a, b, c, d, e, f].Nodup := by
  classical
  have h1 : 1 < (range 8 \ [a, b, c, d, e, f].toFinset).card := by
    have h2 := le_card_sdiff [a, b, c, d, e, f].toFinset (range 8)
    have h3 : [a, b, c, d, e, f].toFinset.card = 6 := List.toFinset_card_of_nodup hn
    rw [h3, card_range] at h2; omega
  obtain ⟨g, hg, k, hk, hgk⟩ := one_lt_card.1 h1
  rw [mem_sdiff, mem_range, List.mem_toFinset] at hg hk
  refine ⟨g, k, hg.1, hk.1, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hk.2, hn⟩⟩⟩
  rw [List.mem_cons]; rintro (h | h)
  · exact hgk h
  · exact hg.2 h

/-- No table of the class `X8`, from the search. -/
theorem no_X8 (K : Excluded) (sl : ℕ → ℕ → ℕ) : ¬X8 sl := by
  intro hx
  obtain ⟨a, b, c, d, e, f, hlt, hn, h⟩ := hx.2.1
  obtain ⟨g, k, hg, hk, hn'⟩ := two_more hlt hn
  let l : List ℕ := [a, c, e, g, k, b, d, f]
  have hl : l.Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try refine ⟨?_, ?_⟩) <;> grind
  let σ : ℕ → ℕ := fun i => l.getD i 0
  have h1 : ∀ i, i < 8 → σ i < 8 := by
    intro i hi
    interval_cases i
    exacts [hlt.1, hlt.2.2.1, hlt.2.2.2.2.1, hg, hk, hlt.2.1, hlt.2.2.2.1, hlt.2.2.2.2.2]
  have h2 : ∀ i j, i < 8 → j < 8 → σ i = σ j → i = j := by
    intro i j hi hj e
    have e1 : l.length = 8 := rfl
    have e2 : l[i]'(by omega) = l[j]'(by omega) := by
      simpa only [σ, List.getD_eq_getElem _ _ (show i < l.length by omega), List.getD_eq_getElem _ _ (show j < l.length by omega)] using e
    exact (hl.getElem_inj_iff).1 e2
  have key : ∀ i j, i < 8 → j < 8 → i ≠ j → (rel σ (fun _ => 1) sl i j = 3 ↔ InList [(0, 5), (1, 6), (2, 7)] i j) := by
    intro i j hi hj hij
    have h3 : σ i ≠ σ j := fun e => hij (h2 i j hi hj e)
    show ps 1 (sl (σ i) (σ j)) = 3 ↔ _
    rw [ps_eq_three (hx.1.le (h1 i hi) (h1 j hj) h3), h _ _ (h1 i hi) (h1 j hj) h3]
    have k : ∀ {x y : ℕ}, x < 8 → y < 8 → (σ x = σ y ↔ x = y) := fun hx hy => ⟨h2 _ _ hx hy, fun h => by rw [h]⟩
    have k0 : ∀ {x}, x < 8 → (σ x = a ↔ x = 0) := fun hx => k hx (by norm_num : 0 < 8)
    have k1 : ∀ {x}, x < 8 → (σ x = c ↔ x = 1) := fun hx => k hx (by norm_num : 1 < 8)
    have k2 : ∀ {x}, x < 8 → (σ x = e ↔ x = 2) := fun hx => k hx (by norm_num : 2 < 8)
    have k5 : ∀ {x}, x < 8 → (σ x = b ↔ x = 5) := fun hx => k hx (by norm_num : 5 < 8)
    have k6 : ∀ {x}, x < 8 → (σ x = d ↔ x = 6) := fun hx => k hx (by norm_num : 6 < 8)
    have k7 : ∀ {x}, x < 8 → (σ x = f ↔ x = 7) := fun hx => k hx (by norm_num : 7 < 8)
    simp only [InList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, k0 hi, k0 hj, k1 hi, k1 hj, k2 hi, k2 hj, k5 hi, k5 hj,
      k6 hi, k6 hj, k7 hi, k7 hj]
  refine K _ (cls8.rel sl hx σ (fun _ => 1) h1 h2) ?_ ?_
  · intro i j hi hj hij h3
    exact (start_iff ⟨i, hi⟩ ⟨j, hj⟩).2 ((key i j hi hj hij).1 h3)
  · intro i j hi hj hij
    rcases (start_iff ⟨i, hi⟩ ⟨j, hj⟩).1 with h3 | ⟨h3, h4⟩
    · exact Or.inl h3
    · right; rw [(key i j hi hj hij).2 h4]; exact h3

/-- Eight bases with 25 contacts lack three contacts with six different ends. -/
theorem three_of_contacts (H : EightTheorem) {e : Fin 8 → Fin 3 → E} (he : DisjointBases e) (h25 : contacts e = 25) {sl : ℕ → ℕ → ℕ}
    (h3 : ∀ i j : Fin 8, i ≠ j → (sl i j = 3 ↔ ¬Contact e i j)) : Three sl := by
  classical
  have hm := fun i j k => H.2 e he h25 i j k
  have sym : ∀ {i j : Fin 8}, ¬Contact e i j → ¬Contact e j i := fun h c => h c.symm
  let P := (univ : Finset (Fin 8 × Fin 8)).filter fun p => p.1 < p.2
  have hP : P.card = 28 := by decide +kernel
  have hc : (P.filter fun p => Contact e p.1 p.2).card = 25 := by
    rw [← h25]; unfold contacts; rw [filter_filter]; congr
  have hM : (P.filter fun p => ¬Contact e p.1 p.2).card = 3 := by
    have := card_filter_add_card_filter_not (s := P) fun p => Contact e p.1 p.2
    omega
  obtain ⟨p, q, r, hpq, hpr, hqr, hM⟩ := card_eq_three.1 hM
  have mem : ∀ x : Fin 8 × Fin 8, (x.1 < x.2 ∧ ¬Contact e x.1 x.2) ↔ x = p ∨ x = q ∨ x = r := by
    intro x
    have : x ∈ P.filter (fun p => ¬Contact e p.1 p.2) ↔ x ∈ ({p, q, r} : Finset _) := by rw [hM]
    simpa [P] using this
  have mp := (mem p).2 (by simp)
  have mq := (mem q).2 (by simp)
  have mr := (mem r).2 (by simp)
  -- different missing pairs have different ends
  have dis : ∀ x y : Fin 8 × Fin 8, x ≠ y → x.1 < x.2 ∧ ¬Contact e x.1 x.2 → y.1 < y.2 ∧ ¬Contact e y.1 y.2 →
      x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2 := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hne ⟨h1, h2⟩ ⟨h4, h5⟩
    simp only at *
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact h5 (hm a b d h1.ne h4.ne (fun h => hne (by rw [h])) h2)
    · exact sym h5 (hm a b c h1.ne h4.ne' (fun h => by subst h; exact lt_asymm h1 h4) h2)
    · exact h5 (hm b a d h1.ne' h4.ne (fun h => by subst h; exact lt_asymm h1 h4) (sym h2))
    · exact sym h5 (hm b a c h1.ne' h4.ne' (fun h => hne (by rw [h])) (sym h2))
  obtain ⟨a, b⟩ := p; obtain ⟨c, d⟩ := q; obtain ⟨f, g⟩ := r
  have d1 := dis _ _ hpq mp mq
  have d2 := dis _ _ hpr mp mr
  have d3 := dis _ _ hqr mq mr
  simp only at d1 d2 d3 mp mq mr
  refine ⟨a, b, c, d, f, g, ⟨a.2, b.2, c.2, d.2, f.2, g.2⟩, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← Fin.ext_iff, List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨mp.1.ne, d1.1, d1.2.1, d2.1, d2.2.1⟩, ⟨d1.2.2.1, d1.2.2.2, d2.2.2.1, d2.2.2.2⟩, ⟨mq.1.ne, d3.1, d3.2.1⟩, ⟨d3.2.2.1, d3.2.2.2⟩, mr.1.ne⟩
  · intro i j hi hj hij
    have hij' : (⟨i, hi⟩ : Fin 8) ≠ ⟨j, hj⟩ := fun h => hij (congrArg Fin.val h)
    rw [h3 ⟨i, hi⟩ ⟨j, hj⟩ hij']
    have m1 := mem (⟨i, hi⟩, ⟨j, hj⟩)
    have m2 := mem (⟨j, hj⟩, ⟨i, hi⟩)
    simp only [Prod.mk.injEq, Fin.ext_iff] at m1 m2
    simp only [InList, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rcases lt_or_gt_of_ne hij' with hlt | hlt
    · constructor
      · intro h; exact Or.inl (m1.1 ⟨hlt, h⟩)
      · rintro (h | h)
        · exact (m1.2 h).2
        · exact absurd (m2.2 h).1 (lt_asymm hlt)
    · constructor
      · intro h; exact Or.inr (m2.1 ⟨hlt, sym h⟩)
      · rintro (h | h)
        · exact absurd (m1.2 h).1 (lt_asymm hlt)
        · exact sym (m2.2 h).2

/-- The pattern of the table is the pattern of the bases. -/
theorem shown_of_isShown {e : Fin 8 → Fin 3 → E} {sl : ℕ → ℕ → ℕ} (hR : Real' 8 sl)
    (hc : ∀ i j : Fin 8, i ≠ j → ∀ a b : Fin 3, ⟪e i a, e j b⟫_ℝ = 0 ↔ sl i j = a.val ∧ sl j i = b.val) (h : IsShown sl) : Shown8 e := by
  obtain ⟨σ, τ, h1, h2, h3⟩ := h
  have inj : Function.Injective fun i : Fin 8 => (⟨σ i, h1 i i.2⟩ : Fin 8) := fun i j h => Fin.ext (h2 i j i.2 j.2 (congrArg Fin.val h))
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun i => τ i, fun i j hij a b => ?_⟩
  have hij' : (⟨σ i, h1 i i.2⟩ : Fin 8) ≠ ⟨σ j, h1 j j.2⟩ := fun h => hij (inj h)
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, hc _ _ hij', ← h3 i j hij, ← h3 j i hij.symm]
  have key : ∀ (π : Equiv.Perm (Fin 3)) (x : ℕ) (b : Fin 3), x ≤ 3 → (x = (π b).val ↔ ps π x = b.val) := by
    intro π x b hx
    unfold ps
    by_cases hx3 : x < 3
    · rw [ite_eq_left hx3, ← Fin.ext_iff, Equiv.symm_apply_eq, eq_comm, SevenFrames.f3_eq hx3, eq_comm]
    · rw [ite_eq_right hx3]; have := (π b).isLt; have := b.isLt; omega
  have n1 : σ i ≠ σ j := fun h => hij' (Fin.ext h)
  exact and_congr (key _ _ _ (hR.le (h1 i i.2) (h1 j j.2) n1)) (key _ _ _ (hR.le (h1 j j.2) (h1 i i.2) n1.symm))

/-- **057i, section 2**, from 057f, section 4, and the search. -/
theorem eightUnique_of (H : EightTheorem) (K : Excluded) : EightUnique := by
  intro e he h25
  obtain ⟨sl, hR, h3, hc⟩ := real_of_bases e he
  by_contra hn
  exact no_X8 K sl ⟨hR, three_of_contacts H he h25 h3, fun h => hn (shown_of_isShown hR hc h)⟩

end EightPattern
