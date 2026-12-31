import TwoTerminals.Places
import TwoTerminals.Data.States
import TwoTerminals.Data.SourceTab

/-!
# Five triples of which some are reduced to two available rays (027g, section 2)

`Classification`: the result of the search, the only hypothesis of this file; it is proved in `Classified.lean`.
-/

open SevenApart (NoSquare four_triples)

namespace TwoTerminals

/-- **The classification of 027g.**  Five triangles in a graph without 4-cycles, in `np` of them exactly two points are available, in the others
all three.  Then an independent set of available points meets all five, or one of the 24 patterns occurs. -/
def Classification : Prop := ∀ (W : Type) (G : SimpleGraph W) (A : Set W) (np : ℕ) (P : ℕ → W), np ≤ 5 → Five G A np P → Concl G A states np P

/-- The pattern `p` occurs in the triangles `t 0, …, t 4` with available points `A`: its vertices go to points such that the `i`-th context
becomes exactly the set of available points of the triangle `t (e i)`, and its further edges become edges. -/
def Occurs {W : Type} (G : SimpleGraph W) (A : Set W) (t : ℕ → Finset W) (p : List (List ℕ) × List (ℕ × ℕ)) : Prop :=
  ∃ (φ : ℕ → W) (e : ℕ → ℕ), (∀ i < 5, e i < 5) ∧ (∀ i < 5, ∀ j < 5, e i = e j → i = j) ∧
    (∀ i < 5, ∀ w, (w ∈ t (e i) ∧ w ∈ A) ↔ ∃ v ∈ p.1.getD i [], φ v = w) ∧
    (∀ i < 5, ∀ v ∈ p.1.getD i [], ∀ v' ∈ p.1.getD i [], φ v = φ v' → v = v') ∧ ∀ q ∈ p.2, G.Adj (φ q.1) (φ q.2)

/-- State `(np, r, m)` is the pattern `p`, vertex `v` at the place `sv v`. -/
def patOK (np r m : ℕ) (sv : List ℕ) (p : List (List ℕ) × List (ℕ × ℕ)) : Bool :=
  allN (fun i => match p.1.getD i [] with
    | [a, b] => isUn np (3 * i + 2) && !Nat.beq a b && Nat.blt (sv.getD a 0) 15 && Nat.blt (sv.getD b 0) 15 &&
        Nat.beq (dig r (sv.getD a 0)) (dig r (3 * i)) && Nat.beq (dig r (sv.getD b 0)) (dig r (3 * i + 1))
    | [a, b, c] => !isUn np (3 * i + 2) && Nat.blt (sv.getD a 0) 15 && Nat.blt (sv.getD b 0) 15 && Nat.blt (sv.getD c 0) 15 &&
        Nat.beq (dig r (sv.getD a 0)) (dig r (3 * i)) && Nat.beq (dig r (sv.getD b 0)) (dig r (3 * i + 1)) &&
        Nat.beq (dig r (sv.getD c 0)) (dig r (3 * i + 2))
    | _ => false) 5 &&
  p.2.all fun q => Nat.blt (sv.getD q.1 0) 15 && Nat.blt (sv.getD q.2 0) 15 && adj m (dig r (sv.getD q.1 0)) (dig r (sv.getD q.2 0))

theorem patterns_length : patterns.length = 24 := by decide +kernel

theorem patterns_ok : allN (fun l => patOK (states.get l).1 (states.get l).2.1 (states.get l).2.2 (places.getD l []) (patterns.getD l ([], []))) 24 = true := by
  decide +kernel

/-- Every pattern has at least three pairs. -/
theorem patterns_three : allN (fun l => Nat.ble 3 (states.get l).1) 24 = true := by decide +kernel

variable {W : Type} {G : SimpleGraph W} {A : Set W} {P : ℕ → W}

theorem isUn_iff {np p : ℕ} : isUn np p = true ↔ p / 3 < np ∧ p % 3 = 2 := by
  rw [isUn, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]

/-- A state that is a pattern gives an occurrence. -/
theorem occurs_of {np r m : ℕ} {sv : List ℕ} {p : List (List ℕ) × List (ℕ × ℕ)} (h : patOK np r m sv p = true) {f : ℕ → ℕ}
    (R : Ren f) (F' : Five G A np fun p => P (f p)) (hF : Facts G r m fun p => P (f p)) {t : ℕ → Finset W}
    (ht : ∀ i < 5, ∀ w, w ∈ t i ↔ ∃ p < 15, p / 3 = i ∧ P p = w) : Occurs G A t p := by
  rw [patOK, Bool.and_eq_true] at h
  have lt : ∀ {a b : ℕ}, Nat.blt a b = true → a < b := fun h => Eq.mp Nat.blt_eq h
  have same : ∀ a < 15, ∀ b < 15, dig r a = dig r b → P (f a) = P (f b) := fun a ha b hb e => by
    have h1 := (hF.eq a ha).2; have h2 := (hF.eq b hb).2
    beta_reduce at h1 h2; rw [h1, h2, e]
  have pts : ∀ i < 5, ∀ w, w ∈ t (f (3 * i) / 3) ↔ (P (f (3 * i)) = w ∨ P (f (3 * i + 1)) = w ∨ P (f (3 * i + 2)) = w) := fun i hi w => by
    have := R.lt (3 * i) (by omega)
    rw [ht _ (by omega)]
    constructor
    · rintro ⟨q, hq, e, rfl⟩
      obtain ⟨j, hj, rfl⟩ := R.surj hq
      have := (R.block j hj (3 * i) (by omega)).2 e
      rcases (by omega : j = 3 * i ∨ j = 3 * i + 1 ∨ j = 3 * i + 2) with rfl | rfl | rfl <;> simp
    · have bl := fun j (hj : j < 15) (e : j / 3 = 3 * i / 3) => (R.block j hj (3 * i) (by omega)).1 e
      rintro (h | h | h)
      · exact ⟨_, R.lt _ (by omega), rfl, h⟩
      · exact ⟨_, R.lt _ (by omega), bl _ (by omega) (by omega), h⟩
      · exact ⟨_, R.lt _ (by omega), bl _ (by omega) (by omega), h⟩
  have ne : ∀ i < 5, P (f (3 * i)) ≠ P (f (3 * i + 1)) ∧ P (f (3 * i)) ≠ P (f (3 * i + 2)) ∧ P (f (3 * i + 1)) ≠ P (f (3 * i + 2)) := fun i hi =>
    ⟨(F'.tri _ (by omega) _ (by omega) (by omega) (by omega)).ne, (F'.tri _ (by omega) _ (by omega) (by omega) (by omega)).ne,
      (F'.tri _ (by omega) _ (by omega) (by omega) (by omega)).ne⟩
  have a0 : ∀ i < 5, P (f (3 * i)) ∈ A := fun i hi => by
    by_contra hn; have := isUn_iff.1 ((F'.av (3 * i) (by omega)).2 hn); omega
  have a1 : ∀ i < 5, P (f (3 * i + 1)) ∈ A := fun i hi => by
    by_contra hn; have := isUn_iff.1 ((F'.av (3 * i + 1) (by omega)).2 hn); omega
  have key : ∀ i < 5, (∀ w, (w ∈ t (f (3 * i) / 3) ∧ w ∈ A) ↔ ∃ v ∈ p.1.getD i [], P (f (sv.getD v 0)) = w) ∧
      ∀ v ∈ p.1.getD i [], ∀ v' ∈ p.1.getD i [], P (f (sv.getD v 0)) = P (f (sv.getD v' 0)) → v = v' := by
    intro i hi
    have k := allN_sound h.1 i hi
    obtain ⟨n1, n2, n3⟩ := ne i hi
    split at k
    · rename_i a b hl
      simp only [Bool.and_eq_true, Nat.beq_eq] at k
      obtain ⟨⟨⟨⟨⟨k1, -⟩, k3⟩, k4⟩, k5⟩, k6⟩ := k
      have e1 := same _ (lt k3) _ (by omega) k5
      have e2 := same _ (lt k4) _ (by omega) k6
      have un := (F'.av (3 * i + 2) (by omega)).1 k1
      rw [hl]
      constructor
      · intro w
        rw [pts i hi]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, e1, e2]
        constructor
        · rintro ⟨h | h | h, hw⟩
          · exact Or.inl h
          · exact Or.inr h
          · rw [← h] at hw; exact absurd hw un
        · rintro (h | h)
          · exact ⟨Or.inl h, h ▸ a0 i hi⟩
          · exact ⟨Or.inr (Or.inl h), h ▸ a1 i hi⟩
      · intro v hv v' hv' e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hv'
        rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
        · rfl
        · rw [e1, e2] at e; exact absurd e n1
        · rw [e1, e2] at e; exact absurd e.symm n1
        · rfl
    · rename_i a b c hl
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at k
      obtain ⟨⟨⟨⟨⟨⟨k1, k3⟩, k4⟩, k4'⟩, k5⟩, k6⟩, k7⟩ := k
      have e1 := same _ (lt k3) _ (by omega) k5
      have e2 := same _ (lt k4) _ (by omega) k6
      have e3 := same _ (lt k4') _ (by omega) k7
      have a2 : P (f (3 * i + 2)) ∈ A := by
        by_contra hn; have := (F'.av (3 * i + 2) (by omega)).2 hn; rw [k1] at this; exact Bool.noConfusion this
      rw [hl]
      constructor
      · intro w
        rw [pts i hi]
        simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, e1, e2, e3]
        constructor
        · exact fun h => h.1
        · rintro (h | h | h)
          · exact ⟨Or.inl h, h ▸ a0 i hi⟩
          · exact ⟨Or.inr (Or.inl h), h ▸ a1 i hi⟩
          · exact ⟨Or.inr (Or.inr h), h ▸ a2⟩
      · intro v hv v' hv' e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv hv'
        rcases hv with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;> first
          | rfl
          | (simp only [e1, e2, e3] at e; first
              | exact absurd e n1
              | exact absurd e n2
              | exact absurd e n3
              | exact absurd e.symm n1
              | exact absurd e.symm n2
              | exact absurd e.symm n3)
    · exact absurd k (by simp)
  refine ⟨fun v => P (f (sv.getD v 0)), fun i => f (3 * i) / 3, fun i hi => ?_, fun i hi j hj e => ?_, fun i hi => (key i hi).1, fun i hi => (key i hi).2,
    fun q hq => ?_⟩
  · have := R.lt (3 * i) (by omega); beta_reduce; omega
  · have := (R.block (3 * i) (by omega) (3 * j) (by omega)).2 e; omega
  · have := List.all_eq_true.1 h.2 q hq
    simp only [Bool.and_eq_true] at this
    exact hF.at (lt this.1.1) (lt this.1.2) this.2

/-- `t 0, …, t 4` with fifteen places. -/
theorem occurs_of_concl {np : ℕ} (h : Concl G A states np P) {t : ℕ → Finset W}
    (ht : ∀ i < 5, ∀ w, w ∈ t i ↔ ∃ p < 15, p / 3 = i ∧ P p = w)
    (hno : ¬∃ c : Set W, c ⊆ A ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ i < 5, ∃ a ∈ t i, a ∈ c) : ∃ p ∈ patterns, Occurs G A t p := by
  rcases h with ⟨c, h1, h2, h3⟩ | ⟨l, hl, hn, f, R, H⟩
  · refine absurd ⟨c, h1, h2, fun i hi => ?_⟩ hno
    obtain ⟨p, hp, e, hc⟩ := h3 i hi
    exact ⟨P p, (ht i hi _).2 ⟨p, hp, e, rfl⟩, hc⟩
  · have k := allN_sound patterns_ok l hl
    have F' := H.1
    rw [hn] at k F'
    refine ⟨patterns.getD l ([], []), ?_, occurs_of k R F' H.2 ht⟩
    rw [List.getD_eq_getElem _ _ (by rw [patterns_length]; exact hl)]
    exact List.getElem_mem _

open Classical in
/-- **At most two reduced triples** (027g, first of the "two more conclusions"). -/
theorem two_reduced_of (hC : Classification) (hG : NoSquare G) (F : Finset (Finset W)) (hF : ∀ t ∈ F, G.IsNClique 3 t) (h5 : F.card ≤ 5)
    (hA : ∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ A ∧ b ∈ A) (h2 : {t ∈ F | ∃ a ∈ t, a ∉ A}.card ≤ 2) :
    ∃ c : Set W, c ⊆ A ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  rcases Nat.lt_or_ge F.card 5 with h | h
  · exact four_triples hG F hF (by omega) A hA
  obtain ⟨P, t, H, hn, -, t2, -, t4⟩ := exists_places hG F hF (by omega) A hA
  rcases hC W G A _ P hn H with ⟨c, h1, h2, h3⟩ | ⟨l, hl, e, -⟩
  · refine ⟨c, h1, h2, fun s hs => ?_⟩
    obtain ⟨i, hi, rfl⟩ := t2 s hs
    obtain ⟨p, hp, e, hc⟩ := h3 i hi
    exact ⟨P p, (t4 i hi _).2 ⟨p, hp, e, rfl⟩, hc⟩
  · have := Nat.le_of_ble_eq_true (allN_sound patterns_three l hl)
    omega

open Classical in
/-- **The 24 patterns are necessary for failure.** -/
theorem pattern_of (hC : Classification) (hG : NoSquare G) (F : Finset (Finset W)) (hF : ∀ t ∈ F, G.IsNClique 3 t) (h5 : F.card ≤ 5)
    (hA : ∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ A ∧ b ∈ A)
    (hno : ¬∃ c : Set W, c ⊆ A ∧ (∀ a ∈ c, ∀ b ∈ c, ¬G.Adj a b) ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c) :
    ∃ t : ℕ → Finset W, (∀ s, s ∈ F ↔ ∃ i < 5, t i = s) ∧ (∀ i < 5, ∀ j < 5, t i = t j → i = j) ∧ ∃ p ∈ patterns, Occurs G A t p := by
  rcases Nat.lt_or_ge F.card 5 with h | h
  · exact absurd (four_triples hG F hF (by omega) A hA) hno
  obtain ⟨P, t, H, hn, t1, t2, t3, t4⟩ := exists_places hG F hF (by omega) A hA
  refine ⟨t, fun s => ⟨t2 s, by rintro ⟨i, hi, rfl⟩; exact t1 i hi⟩, t3, occurs_of_concl (hC W G A _ P hn H) t4 fun ⟨c, h1, h2, h3⟩ => hno ⟨c, h1, h2, fun s hs => ?_⟩⟩
  obtain ⟨i, hi, rfl⟩ := t2 s hs
  exact h3 i hi

end TwoTerminals
