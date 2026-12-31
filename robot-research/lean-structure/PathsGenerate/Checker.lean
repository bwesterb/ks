import PathsGenerate.Main

/-! # A checker for statements about all closed sets of a finite graph, sets as whole numbers (bit patterns)

`chk` runs through all closed sets by deciding the points in increasing order; the soundness proof uses only that `close` adds nothing that is not forced.
This is the enumeration of section 3 of the text (a branch in which a smaller undecided point appears is skipped). -/

namespace PathsGenerate.Checker

open SevenStarts PathsGenerate

/-- `k n`, with `n` evaluated first (this only helps the kernel). -/
def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.casesOn n (k 0) fun m => k (m + 1)

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

/-- `m` has at least two binary digits 1. -/
def two (m : ℕ) : Bool := force m fun m => !Nat.beq (Nat.land m (Nat.pred m)) 0

theorem beq_true {a b : ℕ} (h : a = b) : Nat.beq a b = true := by rw [Nat.beq_eq]; exact h

theorem two_iff {m : ℕ} : two m = true ↔ m &&& (m - 1) ≠ 0 := by
  unfold two
  rw [force_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]
  exact Iff.rfl

theorem two_sound {m : ℕ} (h : two m = true) : ∃ i j, i ≠ j ∧ m.testBit i = true ∧ m.testBit j = true := by
  by_contra! hn
  have h0 : m ≠ 0 := by rintro rfl; simp [two_iff] at h
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h0
  have e : m = 2 ^ k := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_two_pow]
    by_cases c : k = i
    · subst c; simp [hk]
    · simpa [c] using hn k i c hk
  subst e
  simp [two_iff, Nat.and_two_pow_sub_one_eq_mod] at h

/-- One round: every point joined to two members is added. -/
def round : List (ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | (v, m) :: r, s => bif two (Nat.land m s) then force (Nat.lor s v) (round r) else round r s

/-- Rounds until nothing changes. -/
def close (adj : List (ℕ × ℕ)) : ℕ → ℕ → ℕ
  | 0, s => s
  | f + 1, s => force (round adj s) fun t => bif Nat.beq t s then s else close adj f t

/-- All closed sets: the points `i` of the list are decided one after the other. -/
def chk (adj : List (ℕ × ℕ)) (good : ℕ → Bool) : List ℕ → ℕ → Bool
  | [], s => good s
  | i :: r, s =>
    bif Nat.beq (Nat.land s (2 ^ i)) 0 then
      force (close adj 40 (Nat.lor s (2 ^ i))) fun t => bif Nat.beq (t % 2 ^ i) (s % 2 ^ i) then chk adj good r t && chk adj good r s else chk adj good r s
    else chk adj good r s

theorem round_cons (v m : ℕ) (r : List (ℕ × ℕ)) (s : ℕ) : round ((v, m) :: r) s = round r (if two (m &&& s) then s ||| v else s) := by
  rw [round, force_eq]
  show _ = round r (if two (Nat.land m s) then s ||| v else s)
  cases h : two (Nat.land m s) <;> rfl

theorem close_succ (adj : List (ℕ × ℕ)) (f s : ℕ) : close adj (f + 1) s = if round adj s = s then s else close adj f (round adj s) := by
  rw [close, force_eq]
  by_cases h : round adj s = s
  · rw [beq_true h]; simp [h]
  · rw [Bool.eq_false_iff.2 fun c => h (Nat.eq_of_beq_eq_true c)]; simp [h]

theorem chk_cons {adj : List (ℕ × ℕ)} {good : ℕ → Bool} {i : ℕ} {r : List ℕ} {s : ℕ} (h : chk adj good (i :: r) s = true) :
    chk adj good r s = true ∧ (s.testBit i = false → close adj 40 (s ||| 2 ^ i) % 2 ^ i = s % 2 ^ i → chk adj good r (close adj 40 (s ||| 2 ^ i)) = true) := by
  rw [chk, force_eq] at h
  cases c : Nat.beq (Nat.land s (2 ^ i)) 0 with
  | false =>
    rw [c] at h
    refine ⟨h, fun h1 => ?_⟩
    have : s &&& 2 ^ i = 0 := by rw [Nat.and_two_pow, h1]; simp
    exact absurd (c.symm.trans (beq_true this)) (by decide)
  | true =>
    rw [c, Bool.cond_true] at h
    cases c' : Nat.beq (close adj 40 (Nat.lor s (2 ^ i)) % 2 ^ i) (s % 2 ^ i) with
    | false =>
      rw [c'] at h
      refine ⟨h, fun _ h2 => ?_⟩
      exact absurd (c'.symm.trans (beq_true h2)) (by decide)
    | true =>
      rw [c', Bool.cond_true, Bool.and_eq_true] at h
      exact ⟨h.2, fun _ _ => h.1⟩

variable {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List (ℕ × ℕ)}

/-- The set of a bit pattern. -/
def bits (n m : ℕ) : Set (Fin n) := {v | m.testBit v.1 = true}

/-- `adj` lists pairs (`2 ^ v`, the neighbours of `v`). -/
def Lists (G : SimpleGraph (Fin n)) (adj : List (ℕ × ℕ)) : Prop :=
  ∀ q ∈ adj, ∃ v : Fin n, q.1 = 2 ^ v.1 ∧ ∀ i, q.2.testBit i = true → ∃ w : Fin n, w.1 = i ∧ G.Adj v w

theorem lists_of (h : ∀ i : Fin n, (adj.getD i.1 (0, 0)).1 = 2 ^ i.1 ∧ (∀ j : Fin n, (adj.getD i.1 (0, 0)).2.testBit j.1 = true → G.Adj i j) ∧
    (adj.getD i.1 (0, 0)).2 < 2 ^ n) (hl : adj.length = n) : Lists G adj := by
  intro q hq
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hq
  obtain ⟨h1, h2, h3⟩ := h ⟨m, hl ▸ hm⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some] at h1 h2 h3
  refine ⟨⟨m, hl ▸ hm⟩, h1, fun i hi => ?_⟩
  have : i < n := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (h3.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))] at hi
    exact absurd hi (by decide)
  exact ⟨⟨i, this⟩, rfl, h2 _ hi⟩

theorem round_sub (hG : Lists G adj) {C : Set (Fin n)} (hC : Closed G C) : ∀ (r : List (ℕ × ℕ)) (s : ℕ), (∀ q ∈ r, q ∈ adj) → bits n s ⊆ C →
    bits n (round r s) ⊆ C := by
  intro r
  induction r with
  | nil => intro s _ h; exact h
  | cons q r ih =>
    obtain ⟨v, m⟩ := q
    intro s hr h
    rw [round_cons]
    refine ih _ (fun q hq => hr q (List.mem_cons_of_mem _ hq)) ?_
    split_ifs with c
    · obtain ⟨u, rfl, h2⟩ := hG _ (hr _ List.mem_cons_self)
      obtain ⟨i, j, hij, hi, hj⟩ := two_sound c
      rw [Nat.testBit_and, Bool.and_eq_true] at hi hj
      obtain ⟨w, rfl, o⟩ := h2 i hi.1
      obtain ⟨w', rfl, o'⟩ := h2 j hj.1
      have hu : u ∈ C := hC u w w' (h hi.2) (h hj.2) (fun e => hij (congrArg Fin.val e)) o o'
      intro z hz
      rw [bits, Set.mem_ofPred_eq, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hz
      rcases hz with hz | hz
      · exact h hz
      · rw [← Fin.ext (of_decide_eq_true hz)]; exact hu
    · exact h

theorem close_sub (hG : Lists G adj) {C : Set (Fin n)} (hC : Closed G C) : ∀ (f s : ℕ), bits n s ⊆ C → bits n (close adj f s) ⊆ C := by
  intro f
  induction f with
  | zero => intro s h; exact h
  | succ f ih =>
    intro s h
    rw [close_succ]
    split_ifs
    · exact h
    · exact ih _ (round_sub hG hC adj s (fun _ h => h) h)

theorem round_mono : ∀ (r : List (ℕ × ℕ)) (s i : ℕ), s.testBit i = true → (round r s).testBit i = true := by
  intro r
  induction r with
  | nil => intro s i h; exact h
  | cons q r ih =>
    intro s i h
    rw [show q = (q.1, q.2) from rfl, round_cons]
    refine ih _ _ ?_
    split_ifs
    · rw [Nat.testBit_or, h, Bool.true_or]
    · exact h

theorem close_mono : ∀ (f s i : ℕ), s.testBit i = true → (close adj f s).testBit i = true := by
  intro f
  induction f with
  | zero => intro s i h; exact h
  | succ f ih =>
    intro s i h
    rw [close_succ]
    split_ifs
    · exact h
    · exact ih _ _ (round_mono _ _ _ h)

/-- The decided points: every member of `C` that is not yet in the list `s` comes in the rest `r`. -/
theorem chk_sound (hG : Lists G adj) {good : ℕ → Bool} {C : Set (Fin n)} (hC : Closed G C) : ∀ (m a s : ℕ), chk adj good (List.range' a m) s = true →
    bits n s ⊆ C → (∀ v ∈ C, v ∉ bits n s → a ≤ v.1 ∧ v.1 < a + m) → ∃ s', good s' = true ∧ C = bits n s' := by
  intro m
  induction m with
  | zero =>
    intro a s h h1 h2
    refine ⟨s, h, Set.Subset.antisymm (fun v hv => ?_) h1⟩
    by_contra c
    have := h2 v hv c; omega
  | succ m ih =>
    intro a s h h1 h2
    rw [List.range'_succ] at h
    obtain ⟨g1, g2⟩ := chk_cons h
    -- the case that `a` is not needed
    have skip : (chk adj good (List.range' (a + 1) m) s = true) → (∀ v ∈ C, v.1 = a → v ∈ bits n s) → ∃ s', good s' = true ∧ C = bits n s' :=
      fun h' h3 => ih _ _ h' h1 fun v hv c => by
        have := h2 v hv c
        have : v.1 ≠ a := fun e => c (h3 v hv e)
        omega
    by_cases c : s.testBit a = true
    · exact skip g1 fun v _ e => by rw [bits, Set.mem_ofPred_eq, e]; exact c
    · by_cases c' : ∃ v ∈ C, v.1 = a
      · obtain ⟨v, hv, rfl⟩ := c'
        have sub : bits n (close adj 40 (s ||| 2 ^ v.1)) ⊆ C := close_sub hG hC _ _ fun z hz => by
          rw [bits, Set.mem_ofPred_eq, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hz
          rcases hz with hz | hz
          · exact h1 hz
          · rw [← Fin.ext (of_decide_eq_true hz)]; exact hv
        have mono : ∀ i, s.testBit i = true → (close adj 40 (s ||| 2 ^ v.1)).testBit i = true := fun i hi =>
          close_mono _ _ _ (by rw [Nat.testBit_or, hi, Bool.true_or])
        have mem : (close adj 40 (s ||| 2 ^ v.1)).testBit v.1 = true := close_mono _ _ _ (by rw [Nat.testBit_or, Nat.testBit_two_pow_self, Bool.or_true])
        have eq : close adj 40 (s ||| 2 ^ v.1) % 2 ^ v.1 = s % 2 ^ v.1 := Nat.eq_of_testBit_eq fun i => by
          rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases c1 : i < v.1
          · simp only [c1, decide_true, Bool.true_and]
            by_cases c2 : s.testBit i = true
            · rw [c2, mono i c2]
            · rw [Bool.eq_false_iff.2 c2, Bool.eq_false_iff]
              intro c3
              have := h2 ⟨i, c1.trans v.2⟩ (sub (show (⟨i, c1.trans v.2⟩ : Fin n) ∈ bits n _ from c3)) c2
              simp only at this; omega
          · simp [c1]
        refine ih _ _ (g2 (Bool.eq_false_iff.2 c) eq) sub fun w hw c1 => ?_
        have := h2 w hw fun h => c1 (mono _ h)
        have : w.1 ≠ v.1 := fun e => c1 (by rw [bits, Set.mem_ofPred_eq, e]; exact mem)
        omega
      · exact skip g1 fun v hv e => (c' ⟨v, hv, e⟩).elim

/-- **Soundness**: if `chk` accepts, then every closed set is the set of a bit pattern that passes the test `good`. -/
theorem all_closed (hG : Lists G adj) {good : ℕ → Bool} (h : chk adj good (List.range' 0 n) 0 = true) {C : Set (Fin n)} (hC : Closed G C) :
    ∃ s, good s = true ∧ C = bits n s :=
  chk_sound hG hC n 0 0 h (fun v hv => by simp [bits] at hv) fun v _ _ => ⟨Nat.zero_le _, by simp⟩

/-! ### Splitting a long computation -/

/-- The states of `chk` after the points of the first list. -/
def front (adj : List (ℕ × ℕ)) : List ℕ → ℕ → List ℕ
  | [], s => [s]
  | i :: r, s =>
    bif Nat.beq (Nat.land s (2 ^ i)) 0 then
      force (close adj 40 (Nat.lor s (2 ^ i))) fun t => bif Nat.beq (t % 2 ^ i) (s % 2 ^ i) then front adj r t ++ front adj r s else front adj r s
    else front adj r s

theorem chk_append (adj : List (ℕ × ℕ)) (good : ℕ → Bool) (r' : List ℕ) : ∀ (r : List ℕ) (s : ℕ),
    chk adj good (r ++ r') s = (front adj r s).all (chk adj good r') := by
  intro r
  induction r with
  | nil => intro s; simp [front]
  | cons i r ih =>
    intro s
    rw [List.cons_append, chk, front, force_eq, force_eq]
    cases Nat.beq (Nat.land s (2 ^ i)) 0 <;> simp only [Bool.cond_true, Bool.cond_false]
    · exact ih s
    · cases Nat.beq (close adj 40 (Nat.lor s (2 ^ i)) % 2 ^ i) (s % 2 ^ i) <;> simp only [Bool.cond_true, Bool.cond_false, List.all_append, ih]

end PathsGenerate.Checker
