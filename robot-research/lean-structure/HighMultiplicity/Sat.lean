import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-!
# Unsatisfiable lists of clauses with two literals (046f, section 4, "two facts")

A clause `e` has the literals `p e`, `q e` (equal for a unit clause); the literal `(i, β)` is true for `s` if `s i = β`.  The text bounds the number of
occurrences of a literal in a minimal list with paths of implications.  Here: three clauses with a common literal, each with a choice `s` that violates only it;
the *majority* of the three choices satisfies every clause.
-/

open Classical

namespace HighMultiplicity

section
variable {ι I : Type} [Fintype ι] [Fintype I] (p q : ι → I × Bool)

/-- The choice `s` satisfies the clause `e`. -/
def Sat (s : I → Bool) (e : ι) : Prop := s (p e).1 = (p e).2 ∨ s (q e).1 = (q e).2

/-- The variables of a list. -/
noncomputable def vars (F : Finset ι) : Finset I := {i | ∃ e ∈ F, i = (p e).1 ∨ i = (q e).1}

variable {p q}

omit [Fintype I] in
lemma exists_minimal (h : ∀ s, ∃ e, ¬Sat p q s e) :
    ∃ F : Finset ι, (∀ s, ∃ e ∈ F, ¬Sat p q s e) ∧ ∀ e ∈ F, ∃ s, ¬Sat p q s e ∧ ∀ d ∈ F, d ≠ e → Sat p q s d := by
  let S : Finset (Finset ι) := {F | ∀ s, ∃ e ∈ F, ¬Sat p q s e}
  have ne : S.Nonempty := ⟨Finset.univ, by simpa [S] using h⟩
  obtain ⟨F, hF, hm⟩ := S.exists_min_image Finset.card ne
  have hF := (Finset.mem_filter.1 hF).2
  refine ⟨F, hF, fun e he => ?_⟩
  by_contra n
  push Not at n
  have : F.erase e ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun s => by
    obtain ⟨d, hd, bad⟩ := hF s
    by_cases de : d = e
    · subst de
      obtain ⟨c, hc, cd, h⟩ := n s bad
      exact ⟨c, Finset.mem_erase.2 ⟨cd, hc⟩, h⟩
    · exact ⟨d, Finset.mem_erase.2 ⟨de, hd⟩, bad⟩⟩
  have := hm _ this
  have := Finset.card_erase_lt_of_mem he
  omega

def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

lemma maj_two : ∀ a b c x : Bool, (a = x ∧ b = x) ∨ (a = x ∧ c = x) ∨ (b = x ∧ c = x) → maj a b c = x := by decide

lemma maj_clause : ∀ a b c a' b' c' x y : Bool, (a = x ∨ a' = y) → (b = x ∨ b' = y) → (c = x ∨ c' = y) →
    (maj a b c = x ∨ maj a' b' c' = y) := by decide

/-- A clause that contains the literal `l`. -/
def Has (p q : ι → I × Bool) (l : I × Bool) (e : ι) : Prop := p e = l ∨ q e = l

omit [Fintype ι] [Fintype I] in
lemma has_sat {l : I × Bool} {e : ι} (h : Has p q l e) {s : I → Bool} (n : ¬Sat p q s e) : s l.1 ≠ l.2 := by
  rintro hs; rcases h with rfl | rfl
  · exact n (Or.inl hs)
  · exact n (Or.inr hs)

/-- **The two facts**: more clauses than variables; a literal at most twice; a unit clause is the only one with its literal. -/
theorem facts (h : ∀ s, ∃ e, ¬Sat p q s e) : ∃ F : Finset ι, (vars p q F).card + 1 ≤ F.card ∧
    (∀ l, ∑ e ∈ F, ((if p e = l then 1 else 0) + if q e = l then 1 else 0) ≤ 2) ∧
    ∀ e ∈ F, p e = q e → ∀ d ∈ F, Has p q (p e) d → d = e := by
  obtain ⟨F, un, mi⟩ := exists_minimal h
  have unit : ∀ e ∈ F, p e = q e → ∀ d ∈ F, Has p q (p e) d → d = e := by
    intro e he eq d hd hh
    by_contra n
    obtain ⟨s, bad, good⟩ := mi d hd
    have := has_sat hh bad
    rcases good e he (Ne.symm n) with g | g
    · exact this g
    · rw [← eq] at g; exact this g
  have three : ∀ l, ({e ∈ F | Has p q l e}).card ≤ 2 := by
    intro l
    by_contra n
    obtain ⟨a, b, c, ha, hb, hc, ab, ac, bc⟩ := Finset.two_lt_card_iff.1 (not_le.1 n)
    obtain ⟨ha, la⟩ := Finset.mem_filter.1 ha
    obtain ⟨hb, lb⟩ := Finset.mem_filter.1 hb
    obtain ⟨hc, lc⟩ := Finset.mem_filter.1 hc
    obtain ⟨s, s1, s2⟩ := mi a ha
    obtain ⟨t, t1, t2⟩ := mi b hb
    obtain ⟨u, u1, u2⟩ := mi c hc
    have fs := has_sat la s1
    have ft := has_sat lb t1
    have fu := has_sat lc u1
    obtain ⟨e, he, bad⟩ := un fun i => maj (s i) (t i) (u i)
    -- a clause with `l`, satisfied by two of the choices
    have other : ∀ r : I → Bool, r l.1 ≠ l.2 → Has p q l e → Sat p q r e →
        (p e = l → r (q e).1 = (q e).2) ∧ (q e = l → r (p e).1 = (p e).2) := fun r hr _ hs =>
      ⟨fun h => hs.resolve_left (by rw [h]; exact hr), fun h => hs.resolve_right (by rw [h]; exact hr)⟩
    have two : Has p q l e → ∀ r r' : I → Bool, r l.1 ≠ l.2 → r' l.1 ≠ l.2 → Sat p q r e → Sat p q r' e →
        (∀ i x, r i = x → r' i = x → maj (s i) (t i) (u i) = x) → False := by
      intro hh r r' h1 h2 g1 g2 hm
      have a := other r h1 hh g1
      have b := other r' h2 hh g2
      rcases hh with hh | hh
      · exact bad (Or.inr (hm _ _ (a.1 hh) (b.1 hh)))
      · exact bad (Or.inl (hm _ _ (a.2 hh) (b.2 hh)))
    by_cases ea : e = a
    · subst ea; exact two la t u ft fu (t2 _ he ab) (u2 _ he ac) fun i x h1 h2 => maj_two _ _ _ _ (Or.inr (Or.inr ⟨h1, h2⟩))
    by_cases eb : e = b
    · subst eb; exact two lb s u fs fu (s2 _ he ab.symm) (u2 _ he bc) fun i x h1 h2 => maj_two _ _ _ _ (Or.inr (Or.inl ⟨h1, h2⟩))
    by_cases ec : e = c
    · subst ec; exact two lc s t fs ft (s2 _ he ac.symm) (t2 _ he bc.symm) fun i x h1 h2 => maj_two _ _ _ _ (Or.inl ⟨h1, h2⟩)
    exact bad (maj_clause _ _ _ _ _ _ _ _ (s2 e he ea) (t2 e he eb) (u2 e he ec))
  have lit : ∀ l, ∑ e ∈ F, ((if p e = l then 1 else 0) + if q e = l then 1 else 0) ≤ 2 := by
    intro l
    by_cases hu : ∃ e ∈ F, p e = l ∧ q e = l
    · obtain ⟨e, he, h1, h2⟩ := hu
      rw [Finset.sum_eq_single_of_mem e he fun d hd de => ?_]
      · rw [ite_eq_left h1, ite_eq_left h2]
      · have := fun hh => de (unit e he (h1.trans h2.symm) d hd (h1 ▸ hh))
        rw [ite_eq_right fun h => this (Or.inl h), ite_eq_right fun h => this (Or.inr h), add_zero]
    · push Not at hu
      refine le_trans (le_of_eq ?_) (three l)
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun e he => ?_
      have := hu e he
      unfold Has
      by_cases a : p e = l
      · simp [a, this a]
      · by_cases b : q e = l <;> simp [a, b]
  -- Hall's condition fails
  have fail : ¬∀ S : Finset F, S.card ≤ (S.biUnion fun e => ({(p e.1).1, (q e.1).1} : Finset I)).card := by
    intro H
    obtain ⟨g, gi, hg⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 H
    have ch : ∀ i, ∃ b : Bool, ∀ e, g e = i → ((p e.1).1 = i ∧ b = (p e.1).2) ∨ ((q e.1).1 = i ∧ b = (q e.1).2) := by
      intro i
      by_cases h : ∃ e, g e = i
      · obtain ⟨e, rfl⟩ := h
        have := hg e
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with h | h
        · exact ⟨(p e.1).2, fun d hd => by rw [gi hd]; exact Or.inl ⟨h.symm, rfl⟩⟩
        · exact ⟨(q e.1).2, fun d hd => by rw [gi hd]; exact Or.inr ⟨h.symm, rfl⟩⟩
      · exact ⟨true, fun e he => absurd ⟨e, he⟩ h⟩
    choose s hs using ch
    obtain ⟨e, he, bad⟩ := un s
    rcases hs _ ⟨e, he⟩ rfl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact bad (Or.inl (by rw [h1]; exact h2))
    · exact bad (Or.inr (by rw [h1]; exact h2))
  push Not at fail
  obtain ⟨S, hS⟩ := fail
  have sub : S.map (Function.Embedding.subtype _) ⊆ F := fun e he => by
    obtain ⟨d, -, rfl⟩ := Finset.mem_map.1 he; exact d.2
  refine ⟨S.map (Function.Embedding.subtype _), ?_, fun l => (Finset.sum_le_sum_of_subset sub).trans (lit l),
    fun e he eq d hd => unit e (sub he) eq d (sub hd)⟩
  rw [Finset.card_map]
  refine Nat.succ_le_of_lt (lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) hS)
  obtain ⟨e, he, h⟩ := (Finset.mem_filter.1 hi).2
  obtain ⟨d, hd, rfl⟩ := Finset.mem_map.1 he
  exact Finset.mem_biUnion.2 ⟨d, hd, by simpa using h⟩

end

end HighMultiplicity
