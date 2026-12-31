import NineRequired.SignCheck
import Mathlib

/-!
# The search of `SignCheck.lean` is right

`X g` is the profile of the full triple `g`, `K g h` the number of the matrix between two of them.  If the search says `true`
there are no `n` triples with profiles in the list.
-/

namespace NineRequired

theorem bitsAll_sound {f : ℕ → Bool} {k : ℕ} : ∀ (n m : ℕ), bitsAll n m f = true → m.testBit k = true → f k = true := by
  intro n
  induction n with
  | zero =>
    intro m h hk
    simp only [bitsAll, Nat.beq_eq] at h
    subst h; simp at hk
  | succ n ih =>
    intro m h hk
    have hm : m ≠ 0 := by rintro rfl; simp at hk
    have hb : Nat.beq m 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hm
    simp only [bitsAll, hb, Bool.cond_false, Bool.and_eq_true] at h
    by_cases hk' : k = Nat.log2 m
    · rw [hk']; exact h.1
    · refine ih _ h.2 ?_
      change (m ^^^ 2 ^ Nat.log2 m).testBit k = true
      rw [Nat.testBit_xor, hk, Nat.testBit_two_pow_of_ne (Ne.symm hk')]; rfl

section
variable {ι : Type} (X : ι → List ℕ) (K : ι → ι → ℕ)

/-- The state of the search for the chosen triples. -/
def chL : List ι → List ι → List (List ℕ × List ℕ)
  | _, [] => []
  | pre, g :: gs => (X g, pre.map fun a => K a g) :: chL (pre ++ [g]) gs

theorem chL_append (h : ι) : ∀ (gs pre : List ι), chL X K pre (gs ++ [h]) =
    chL X K pre gs ++ [(X h, (pre ++ gs).map fun a => K a h)] := by
  intro gs
  induction gs with
  | nil => intro pre; simp [chL]
  | cons g gs ih => intro pre; simp only [List.cons_append, chL, ih, List.append_assoc, List.nil_append]

variable {X K} {o : List ℕ → List ℕ → ℕ} {T : ℕ → ℕ → ℕ → Bool}
  (H2 : ∀ g h, g ≠ h → (o (X g) (X h)).testBit (K g h) = true)
  (H3 : ∀ g h l, g ≠ h → g ≠ l → h ≠ l → T (K g h) (K g l) (K h l) = true)
include H2 H3

theorem go_sound {h : ι} {F : List ℕ → Bool} : ∀ (gs pre : List ι), (pre ++ gs).Nodup → h ∉ pre ++ gs →
    go o T (X h) F (chL X K pre gs) (pre.map fun a => K a h) = true → F ((pre ++ gs).map fun a => K a h) = true := by
  intro gs
  induction gs with
  | nil => intro pre _ _ hg; simpa [chL, go] using hg
  | cons g gs ih =>
    intro pre hn hh hg
    simp only [chL, go] at hg
    have hgh : g ≠ h := by rintro rfl; exact hh (by simp)
    have := bitsAll_sound _ _ hg (H2 g h hgh)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    have hz : ∀ l : List ι, (∀ a ∈ l, a ≠ g ∧ a ≠ h) →
        zipOK T (K g h) (l.map fun a => K a g) (l.map fun a => K a h) = true := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons a l il =>
        intro hl
        simp only [List.map_cons, zipOK, Bool.and_eq_true]
        exact ⟨H3 a g h (hl a (by simp)).1 (hl a (by simp)).2 hgh, il fun a' ha' => hl a' (by simp [ha'])⟩
    have hz := hz pre fun a ha => ⟨fun e => by
      subst e
      exact (List.nodup_append.1 hn).2.2 a ha a (by simp) rfl, fun e => hh (by simp [← e, ha])⟩
    rcases this with h1 | h1
    · rw [hz] at h1; exact absurd h1 (by decide)
    · have := ih (pre ++ [g]) (by simpa using hn) (by simpa using hh) (by simpa using h1)
      simpa using this

theorem srch_sound [DecidableEq ι] : ∀ (n : ℕ) (gs : List ι) (cand : List (List ℕ)) (S : Finset ι), gs.Nodup → (∀ g ∈ S, g ∉ gs) →
    n ≤ S.card → (∀ g ∈ S, X g ∈ cand) → srch o T n (chL X K [] gs) cand = true → False := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; simp [srch] at h
  | succ n ih =>
    intro gs cand S hn hS hc hX h
    simp only [srch] at h
    induction cand with
    | nil =>
      obtain ⟨g, hg⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      exact absurd (hX g hg) (by simp)
    | cons w rest ihc =>
      simp only [each, Bool.and_eq_true] at h
      by_cases hw : ∃ g ∈ S, X g = w
      · obtain ⟨g, hg, rfl⟩ := hw
        have h1 := go_sound H2 H3 (h := g) gs [] (by simpa using hn) (by simpa using hS g hg) h.1
        simp only [List.nil_append] at h1
        have e := chL_append X K g gs []
        simp only [List.nil_append] at e
        rw [← e] at h1
        refine ih (gs ++ [g]) _ (S.erase g) ?_ ?_ ?_ ?_ h1
        · rw [List.nodup_append]
          refine ⟨hn, by simp, fun a ha b hb eab => ?_⟩
          rw [List.mem_singleton] at hb
          subst hb; subst eab; exact hS _ hg ha
        · intro a ha
          rw [Finset.mem_erase] at ha
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hS a ha.2, ha.1⟩
        · rw [Finset.card_erase_of_mem hg]; omega
        · intro a ha
          rw [Finset.mem_erase] at ha
          rw [List.mem_filter]
          refine ⟨hX a ha.2, ?_⟩
          have := H2 g a (Ne.symm ha.1)
          rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
          intro h0
          rw [h0] at this; simp at this
      · push Not at hw
        exact ihc (fun g hg => by
          have := hX g hg
          rw [List.mem_cons] at this
          exact this.resolve_left (hw g hg)) h.2

end

end NineRequired
