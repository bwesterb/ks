import OneDoubledRay.Apply

/-!
# The two exceptional systems of weight nineteen (073d, 073e) as graphs, and the intermediate fact of 107zr

A graph on `0, …, n - 1` is the list of the neighbour sets as binary numbers.
-/

namespace WeightTwentyThree

/-- 073d: the thirteen Yu-Oh rays (axes first) and three further rays. -/
def G16 : List ℕ := [30, 101, 387, 2577, 5129, 1602, 6178, 3332, 4740, 8488, 16560, 32968, 336, 49664, 41984, 26624]
def W16 : List ℕ := [2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
/-- 073e, section 1, on nineteen rays. -/
def G19 : List ℕ := [66848, 71744, 12416, 140032, 36352, 25601, 133122, 20484, 36873, 73752, 131121, 82, 390, 556, 295072, 278800, 262659, 263240, 245760]
def W19 : List ℕ := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def adj (g : List ℕ) (i j : ℕ) : Bool := (g.getD i 0).testBit j

/-- Every set `m` of pairwise not adjacent vertices without common neighbours, extending `used` by vertices below `i`, satisfies `P`. -/
def every (g : List ℕ) (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, used, _ => P used
  | i + 1, used, seen => every g P i used seen && (if g.getD i 0 &&& (used ||| seen) = 0 then every g P i (used ||| 2 ^ i) (seen ||| g.getD i 0) else true)

/-- `m`: pairwise not adjacent, no common neighbours. -/
structure Loose (g : List ℕ) (n m : ℕ) : Prop where
  lt : ∀ a, m.testBit a = true → a < n
  apart : ∀ a b, m.testBit a = true → m.testBit b = true → a ≠ b → adj g a b = false
  common : ∀ a b c, m.testBit a = true → m.testBit b = true → a ≠ b → adj g a c = true → adj g b c = false

theorem every_sound {g : List ℕ} {P : ℕ → Bool} {n m : ℕ} (L : Loose g n m) : ∀ i used seen, every g P i used seen = true →
    (∀ c, used.testBit c = true ↔ i ≤ c ∧ m.testBit c = true) → (∀ c, seen.testBit c = true → ∃ a, i ≤ a ∧ m.testBit a = true ∧ adj g a c = true) → P m = true := by
  intro i
  induction i with
  | zero =>
    intro used seen h h1 _
    have : used = m := Nat.eq_of_testBit_eq fun c => by
      have := h1 c
      cases h : used.testBit c <;> cases h' : m.testBit c <;> simp_all
    rw [← this]; exact h
  | succ i ih =>
    intro used seen h h1 h2
    unfold every at h
    rw [Bool.and_eq_true] at h
    cases k : m.testBit i
    · refine ih used seen h.1 (fun c => (h1 c).trans ⟨fun q => ⟨by omega, q.2⟩, fun q => ⟨?_, q.2⟩⟩) fun c hc => ?_
      · rcases Nat.lt_or_ge i c with l | l
        · exact l
        · have : c = i := by omega
          rw [this, k] at q; simp at q
      · obtain ⟨a, a1, a2⟩ := h2 c hc; exact ⟨a, by omega, a2⟩
    · have z : g.getD i 0 &&& (used ||| seen) = 0 := by
        refine Nat.eq_of_testBit_eq fun c => ?_
        rw [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit]
        by_contra q
        simp only [Bool.not_eq_false, Bool.and_eq_true, Bool.or_eq_true] at q
        obtain ⟨q1, q2 | q2⟩ := q
        · obtain ⟨l, mc⟩ := (h1 c).1 q2
          have := L.apart i c k mc (by omega)
          unfold adj at this; rw [q1] at this; exact Bool.noConfusion this
        · obtain ⟨a, a1, a2, a3⟩ := h2 c q2
          have := L.common a i c a2 k (by omega) a3
          unfold adj at this; rw [q1] at this; exact Bool.noConfusion this
      have h' := h.2
      rw [if_pos z] at h'
      refine ih _ _ h' (fun c => ?_) fun c hc => ?_
      · rw [Nat.testBit_or, Bool.or_eq_true, h1 c, Nat.testBit_two_pow]
        constructor
        · rintro (q | q)
          · exact ⟨by omega, q.2⟩
          · have : i = c := by simpa using q
            exact ⟨by omega, this ▸ k⟩
        · rintro ⟨q1, q2⟩
          rcases Nat.lt_or_ge i c with l | l
          · exact Or.inl ⟨l, q2⟩
          · exact Or.inr (by simp; omega)
      · rw [Nat.testBit_or, Bool.or_eq_true] at hc
        rcases hc with q | q
        · obtain ⟨a, a1, a2⟩ := h2 c q; exact ⟨a, by omega, a2⟩
        · exact ⟨i, le_rfl, k, q⟩

/-- Independent sets of weight six, enough for all pairs of loose sets. -/
def L16 : List ℕ := [7681, 34058, 10292, 17042, 20524, 33364, 9482, 18721, 12449]
def L19 : List ℕ := [196916, 271746, 225296, 18244, 170528, 65784, 262175, 111680, 132002, 89096, 174209, 274513, 100396, 155922, 164359, 265120, 139411]

def sixOk (g w : List ℕ) (n s : ℕ) : Bool := (List.range n).all (fun a => !s.testBit a || (g.getD a 0 &&& s == 0)) &&
  decide (6 ≤ ∑ i : Fin n, if s.testBit i then w.getD i 0 else 0)

def pairs (g L : List ℕ) (n : ℕ) : Bool := every g (fun m => every g (fun m' => L.any fun s => s &&& (m ||| m') == 0) n 0 0) n 0 0

/-- At an edge, one end lies in a triangle. -/
def covered (g : List ℕ) (n : ℕ) : Bool := (List.range n).all fun a => (List.range n).all fun b => !adj g a b ||
  ((List.range n).any fun c => (List.range n).any fun d => adj g c d && ((adj g a c && adj g a d) || (adj g b c && adj g b d)))

/-- **The intermediate fact and two small ones**, checked by the kernel. -/
def Ok (g w L : List ℕ) (n : ℕ) : Prop := L.all (sixOk g w n) = true ∧ pairs g L n = true ∧ covered g n = true ∧ g.all (fun k => decide (k < 2 ^ n)) = true

theorem ok16 : Ok G16 W16 L16 16 := by unfold Ok; decide +kernel
theorem ok19 : Ok G19 W19 L19 19 := by unfold Ok; decide +kernel

/-- **The intermediate fact**: for two loose sets some independent set of weight six avoids both. -/
theorem Ok.six {g w L : List ℕ} {n : ℕ} (O : Ok g w L n) {m m' : ℕ} (h : Loose g n m) (h' : Loose g n m') :
    ∃ s : ℕ, (∀ a b, s.testBit a = true → s.testBit b = true → a < n → adj g a b = false) ∧ 6 ≤ ∑ i : Fin n, (if s.testBit i then w.getD i 0 else 0) ∧
      ∀ a, s.testBit a = true → m.testBit a = false ∧ m'.testBit a = false := by
  have z : ∀ {m : ℕ}, Loose g n m → (∀ c, (0:ℕ).testBit c = true ↔ n ≤ c ∧ m.testBit c = true) ∧ (∀ c, (0:ℕ).testBit c = true → ∃ a, n ≤ a ∧ m.testBit a = true ∧ adj g a c = true) := fun {m} h =>
    ⟨fun c => ⟨fun q => by simp at q, fun q => absurd (h.lt c q.2) (by omega)⟩, fun c q => by simp at q⟩
  have p1 := every_sound h n 0 0 O.2.1 (z h).1 (z h).2
  have p2 := every_sound h' n 0 0 p1 (z h').1 (z h').2
  obtain ⟨s, hs, q⟩ := List.any_eq_true.1 p2
  have sk := List.all_eq_true.1 O.1 s hs
  unfold sixOk at sk
  rw [Bool.and_eq_true] at sk
  have q' : s &&& (m ||| m') = 0 := by simpa using q
  refine ⟨s, fun a b ha hb an => ?_, of_decide_eq_true sk.2, fun a ha => ?_⟩
  · have := List.all_eq_true.1 sk.1 a (List.mem_range.2 an)
    rw [ha] at this
    have e : g.getD a 0 &&& s = 0 := by simpa using this
    have := congrArg (fun k => k.testBit b) e
    simp only [Nat.testBit_and, hb, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · have := congrArg (fun k => k.testBit a) q'
    simp only [Nat.testBit_and, Nat.testBit_or, ha, Bool.true_and, Nat.zero_testBit, Bool.or_eq_false_iff] at this
    exact this

theorem Ok.edge {g w L : List ℕ} {n : ℕ} (O : Ok g w L n) {a b : ℕ} (ha : a < n) (hb : b < n) (h : adj g a b = true) :
    ∃ c d, c < n ∧ d < n ∧ adj g c d = true ∧ ((adj g a c = true ∧ adj g a d = true) ∨ (adj g b c = true ∧ adj g b d = true)) := by
  have := List.all_eq_true.1 (List.all_eq_true.1 O.2.2.1 a (List.mem_range.2 ha)) b (List.mem_range.2 hb)
  rw [h] at this
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true] at this
  obtain ⟨c, hc, d, hd, h1, h2⟩ := this
  exact ⟨c, d, hc, hd, h1, h2⟩

theorem Ok.lt {g w L : List ℕ} {n : ℕ} (O : Ok g w L n) {a c : ℕ} (h : adj g a c = true) : c < n := by
  by_contra k
  have b : g.getD a 0 < 2 ^ n := by
    rw [List.getD_eq_getElem?_getD]
    cases e : g[a]? with
    | none => simp
    | some y => exact of_decide_eq_true (List.all_eq_true.1 O.2.2.2 y (List.mem_of_getElem? e))
  have := Nat.testBit_lt_two_pow (b.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 k)))
  unfold adj at h; rw [this] at h; exact Bool.noConfusion h

end WeightTwentyThree
