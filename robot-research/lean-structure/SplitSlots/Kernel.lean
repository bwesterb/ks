import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite graphs with arrows and without odd directed cycles have a kernel

`kernel`: the construction of 056al, section 1 (a component without incoming arrows, one of its two parity classes, repeat).  Independent of
geometry and of contexts.  (In the literature: Richardson's theorem.)
-/

namespace SplitSlots

variable {X : Type*} {A : X → X → Prop} {a b c : X} {m n : ℕ}

/-- A directed walk with `n` arrows. -/
inductive Walk (A : X → X → Prop) : ℕ → X → X → Prop
  | nil (a : X) : Walk A 0 a a
  | snoc {n : ℕ} {a b c : X} : Walk A n a b → A b c → Walk A (n + 1) a c

theorem Walk.trans (h : Walk A m a b) (h' : Walk A n b c) : Walk A (m + n) a c := by
  induction h' with
  | nil => exact h
  | snoc _ e ih => exact (ih h).snoc e

theorem Walk.single (h : A a b) : Walk A 1 a b := (Walk.nil a).snoc h

theorem Walk.mono {A' : X → X → Prop} (hA : ∀ a b, A a b → A' a b) (h : Walk A n a b) : Walk A' n a b := by
  induction h with
  | nil => exact .nil _
  | snoc _ e ih => exact ih.snoc (hA _ _ e)

/-- The vertices of a walk. -/
theorem Walk.points (h : Walk A n a b) : ∃ w : ℕ → X, w 0 = a ∧ w n = b ∧ ∀ i < n, A (w i) (w (i + 1)) := by
  induction h with
  | nil a => exact ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (by omega)⟩
  | @snoc n a b c _ e ih =>
    obtain ⟨w, h0, h1, h2⟩ := ih
    refine ⟨fun i => if i ≤ n then w i else c, by simp [h0], by simp, fun i hi => ?_⟩
    by_cases h : i = n
    · subst h; simpa [h1] using e
    · have : i < n := by omega
      simpa [this.le, Nat.succ_le_of_lt this] using h2 i this

theorem Walk.part {w : ℕ → X} (h : ∀ i < n, A (w i) (w (i + 1))) (i d : ℕ) (hd : i + d ≤ n) : Walk A d (w i) (w (i + d)) := by
  induction d with
  | zero => exact .nil _
  | succ d ih => exact (ih (by omega)).snoc (h _ (by omega))

/-- A closed walk with an odd number of arrows contains a simple directed cycle with an odd number of arrows. -/
theorem exists_odd_cycle (loop : ∀ a, ¬A a a) (h : Walk A n a a) (ho : Odd n) :
    ∃ k : ℕ, 1 < k ∧ Odd k ∧ ∃ r : ZMod k → X, Function.Injective r ∧ ∀ i, A (r i) (r (i + 1)) := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    obtain ⟨w, h0, h1, h2⟩ := h.points
    by_cases inj : ∀ i j, i < j → j < n → w i ≠ w j
    · have n1 : 1 < n := by
        by_contra hn
        obtain rfl : n = 1 := by have := ho.pos; omega
        have := h2 0 (by omega)
        rw [h0, show 0 + 1 = 1 from rfl, h1] at this
        exact loop a this
      have : NeZero n := ⟨by omega⟩
      refine ⟨n, n1, ho, fun i => w i.val, fun i j hij => ?_, fun i => ?_⟩
      · have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
        apply ZMod.val_injective
        rcases lt_trichotomy i.val j.val with h | h | h
        · exact absurd hij (inj _ _ h hj)
        · exact h
        · exact absurd hij.symm (inj _ _ h hi)
      · have hi := ZMod.val_lt i
        have e := h2 i.val hi
        have v : (i + 1).val = (i.val + 1) % n := by rw [ZMod.val_add, ZMod.val_one'' (by omega)]
        by_cases hn : i.val + 1 = n
        · rw [hn, h1, ← h0] at e
          show A (w i.val) (w (i + 1).val)
          rw [v, hn, Nat.mod_self]; exact e
        · show A (w i.val) (w (i + 1).val)
          rw [v, Nat.mod_eq_of_lt (by omega)]; exact e
    · push Not at inj
      obtain ⟨i, j, ij, jn, e⟩ := inj
      have p1 := Walk.part h2 0 i (by omega)
      have p2 := Walk.part h2 i (j - i) (by omega)
      have p3 := Walk.part h2 j (n - j) (by omega)
      rw [show 0 + i = i by omega, h0] at p1
      rw [show i + (j - i) = j by omega, ← e] at p2
      rw [show j + (n - j) = n by omega, h1, ← e] at p3
      rcases Nat.even_or_odd (j - i) with ev | od
      · refine ih (i + (n - j)) (by omega) (p1.trans p3) ?_
        have : n = i + (n - j) + (j - i) := by omega
        rw [this] at ho
        by_contra hn
        exact Nat.not_even_iff_odd.2 ho ((Nat.not_odd_iff_even.1 hn).add ev)
      · exact ih (j - i) (by omega) p2 od

/-- **The kernel.**  A finite graph with arrows, without loops and without a simple directed cycle of odd length, has a set `S` without an
arrow inside such that every other vertex receives an arrow from `S`. -/
theorem kernel [Finite X] (loop : ∀ a, ¬A a a)
    (odd : ∀ k : ℕ, 1 < k → Odd k → ∀ r : ZMod k → X, Function.Injective r → ¬∀ i, A (r i) (r (i + 1))) :
    ∃ S : Set X, (∀ a ∈ S, ∀ b ∈ S, ¬A a b) ∧ ∀ b, b ∉ S → ∃ a ∈ S, A a b := by
  classical
  have even : ∀ {n a}, Walk A n a a → Even n := fun h => by
    by_contra hn
    obtain ⟨k, k1, ko, r, hr, h⟩ := exists_odd_cycle loop h (Nat.not_even_iff_odd.1 hn)
    exact odd k k1 ko r hr h
  -- the same inside every part `s` of the graph
  suffices ∀ (n : ℕ) (s : Set X), s.ncard = n →
      ∃ S ⊆ s, (∀ a ∈ S, ∀ b ∈ S, ¬A a b) ∧ ∀ b ∈ s, b ∉ S → ∃ a ∈ S, A a b by
    obtain ⟨S, -, h1, h2⟩ := this _ Set.univ rfl
    exact ⟨S, h1, fun b => h2 b trivial⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    let B : X → X → Prop := fun a b => a ∈ s ∧ b ∈ s ∧ A a b
    have BA : ∀ a b, B a b → A a b := fun _ _ h => h.2.2
    let R : X → Set X := fun v => {u | ∃ n, Walk B n u v}
    -- `v`: as few vertices as possible lead to it; so it lies in a component without incoming arrows
    obtain ⟨v, vs, hv⟩ := s.toFinite.exists_minimalFor (fun v => (R v).ncard) s ne
    have back : ∀ u ∈ s, u ∈ R v → v ∈ R u := by
      intro u us hu
      have sub : R u ⊆ R v := fun z ⟨m, hz⟩ => by obtain ⟨n, hu⟩ := hu; exact ⟨_, hz.trans hu⟩
      have := Set.eq_of_subset_of_ncard_le sub (hv us (Set.ncard_le_ncard sub))
      rw [this]; exact ⟨0, .nil v⟩
    let P : Set X := {u | u ∈ s ∧ u ∈ R v ∧ ∃ n, Even n ∧ Walk B n v u}
    let K : Set X := {b | b ∈ R v ∨ ∃ a ∈ P, A a b}
    have vR : v ∈ R v := ⟨0, .nil v⟩
    have lt : (s \ K).ncard < n := by
      rw [← hs]
      exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h => (h vs).2 (Or.inl vR)⟩
    obtain ⟨S, Ss, S1, S2⟩ := ih _ lt (s \ K) rfl
    refine ⟨P ∪ S, ?_, ?_, ?_⟩
    · rintro a (ha | ha)
      · exact ha.1
      · exact (Ss ha).1
    · rintro a (ha | ha) b (hb | hb) hab
      · obtain ⟨as, -, m, me, wa⟩ := ha
        obtain ⟨bs, ⟨l, wb⟩, m', me', wb'⟩ := hb
        have e1 := even (((wa.snoc ⟨as, bs, hab⟩).trans wb).mono BA)
        have e2 := even ((wb'.trans wb).mono BA)
        rw [Nat.even_add] at e1 e2
        have := e1.2 (e2.1 me')
        rw [Nat.even_add_one] at this
        exact this me
      · exact (Ss hb).2 (Or.inr ⟨a, ha, hab⟩)
      · obtain ⟨bs, ⟨l, wb⟩, -⟩ := hb
        exact (Ss ha).2 (Or.inl ⟨_, (Walk.single ⟨(Ss ha).1, bs, hab⟩).trans wb⟩)
      · exact S1 a ha b hb hab
    · intro b bs hb
      by_cases bK : b ∈ K
      · rcases bK with bR | ⟨a, ha, hab⟩
        · obtain ⟨m, wb⟩ := back b bs bR
          have mo : ¬Even m := fun h => hb (Or.inl ⟨bs, bR, m, h, wb⟩)
          cases wb with
          | nil => exact absurd Even.zero mo
          | @snoc m _ u _ wu e =>
            rw [Nat.even_add_one, not_not] at mo
            obtain ⟨l, hl⟩ := bR
            exact ⟨u, Or.inl ⟨e.1, ⟨_, (Walk.single e).trans hl⟩, m, mo, wu⟩, e.2.2⟩
        · exact ⟨a, Or.inl ha, hab⟩
      · obtain ⟨a, ha, hab⟩ := S2 b ⟨bs, bK⟩ fun h => hb (Or.inr h)
        exact ⟨a, Or.inr ha, hab⟩

end SplitSlots
