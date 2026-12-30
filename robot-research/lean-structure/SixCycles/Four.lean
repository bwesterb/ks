import SixCycles.Statement

/-!
# The graphs on six vertices of degree three: the finite check (046c, section 5)

A graph on `0, …, 5` is a number below `2 ^ 15`; the edge `a b`, `a < b`, is the bit `b (b - 1) / 2 + a`.  `F` is the graph between the bases with
three centres, and `C` has the pairs of them that are joined to the same base with two centres.  All possible `F` and `C` are gone through in the kernel.
-/

namespace SixCycles

/-- The place of the edge `a b`. -/
def ix (a b : ℕ) : ℕ := bif Nat.blt a b then b * (b - 1) / 2 + a else a * (a - 1) / 2 + b

/-- `Nat.testBit` in a form that is fast in the kernel. -/
def bt (F i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight F i) 1) 1

lemma bt_eq (F i : ℕ) : bt F i = F.testBit i := by
  have h : Nat.land (Nat.shiftRight F i) 1 = F >>> i % 2 := Nat.and_one_is_mod _
  rw [Bool.eq_iff_iff, bt, Nat.beq_eq, h, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]

/-- Is `a b` an edge? -/
def ed (F a b : ℕ) : Bool := bif Nat.beq a b then false else bt F (ix a b)

/-- The two ends of the edges, by their place. -/
def ends (i : ℕ) : ℕ × ℕ :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)].getD i (0, 0)

def six6 : List ℕ := [0, 1, 2, 3, 4, 5]

/-- The degree of `a`. -/
def dgr (F a : ℕ) : ℕ :=
  (ed F a 0).toNat + (ed F a 1).toNat + (ed F a 2).toNat + (ed F a 3).toNat + (ed F a 4).toNat + (ed F a 5).toNat

/-- `f (acc + m)` for all `m < 2 ^ n` with bits only where `al` allows them. -/
def goAll (al : ℕ → Bool) (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, acc => f acc
  | n + 1, acc => goAll al f n acc && (!al n || goAll al f n (acc + 2 ^ n))

lemma goAll_spec {al f : ℕ → Bool} : ∀ {n acc : ℕ}, goAll al f n acc = true → ∀ m < 2 ^ n, (∀ i < n, m.testBit i = true → al i = true) →
    f (acc + m) = true
  | 0, acc, h, m, hm, _ => by
    obtain rfl : m = 0 := by simpa using hm
    exact h
  | n + 1, acc, h, m, hm, hal => by
    rw [goAll, Bool.and_eq_true] at h
    by_cases c : m < 2 ^ n
    · exact goAll_spec h.1 m c fun i hi => hal i (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have k1 : k < 2 ^ n := by rw [pow_succ] at hm; omega
      have a := hal n (by omega) (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow k1]; rfl)
      have h2 := h.2
      rw [a] at h2
      rw [← add_assoc]
      exact goAll_spec (by simpa using h2) k k1 fun i hi hb => hal i (by omega) (by rwa [Nat.testBit_two_pow_add_gt hi])

/-- The number of bits of `m` below `n`. -/
def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => pop n m + (m.testBit n).toNat

lemma pop_add {n m k : ℕ} (h : n ≤ m) : pop n (2 ^ m + k) = pop n k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pop, pop, ih (by omega), Nat.testBit_two_pow_add_gt (by omega)]

/-- `f (acc + m)` for all `m < 2 ^ n` with `k` bits. -/
def goK (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, 0, acc => f acc
  | 0, _ + 1, _ => true
  | n + 1, 0, acc => goK f n 0 acc
  | n + 1, k + 1, acc => goK f n (k + 1) acc && goK f n k (acc + 2 ^ n)

lemma goK_spec {f : ℕ → Bool} : ∀ {n k acc : ℕ}, goK f n k acc = true → ∀ m < 2 ^ n, pop n m = k → f (acc + m) = true
  | 0, k, acc, h, m, hm, e => by
    obtain rfl : m = 0 := by simpa using hm
    obtain rfl : k = 0 := e.symm
    exact h
  | n + 1, k, acc, h, m, hm, e => by
    rw [pop] at e
    by_cases c : m < 2 ^ n
    · rw [Nat.testBit_lt_two_pow c] at e
      cases k with
      | zero => exact goK_spec (show goK f n 0 acc = true from h) m c e
      | succ k => rw [goK, Bool.and_eq_true] at h; exact goK_spec h.1 m c e
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have k1 : j < 2 ^ n := by rw [pow_succ] at hm; omega
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow k1, pop_add le_rfl] at e
      cases k with
      | zero => exact absurd e (by simp)
      | succ k =>
        rw [goK, Bool.and_eq_true] at h
        rw [← add_assoc]
        exact goK_spec h.2 j k1 (by simpa using e)

/-- No triangle, no four-cycle. -/
def thinB (F : ℕ) : Bool := six6.all fun a => six6.all fun b => !(Nat.blt a b) ||
  ((!(ed F a b) || six6.all fun c => !(ed F a c && ed F b c)) &&
    six6.all fun c => !(ed F a c && ed F b c) || six6.all fun d => !(Nat.blt c d) || !(ed F a d && ed F b d))

/-- May this pair be joined to the same further base? -/
def allow (F i : ℕ) : Bool := !(ed F (ends i).1 (ends i).2) && six6.all fun c => !(ed F (ends i).1 c && ed F (ends i).2 c)

/-- `F` and `C` for the four graphs. -/
def canon : List (ℕ × ℕ) := [
  (2 ^ ix 0 1 + 2 ^ ix 1 2 + 2 ^ ix 2 3 + 2 ^ ix 3 4 + 2 ^ ix 4 5, 2 ^ ix 0 3 + 2 ^ ix 2 5 + 2 ^ ix 0 4 + 2 ^ ix 1 5),
  (2 ^ ix 0 1 + 2 ^ ix 1 2 + 2 ^ ix 2 3 + 2 ^ ix 3 4 + 2 ^ ix 4 5, 2 ^ ix 0 3 + 2 ^ ix 2 5 + 2 ^ ix 0 5 + 2 ^ ix 1 4),
  (2 ^ ix 0 1 + 2 ^ ix 0 2 + 2 ^ ix 2 3 + 2 ^ ix 0 4 + 2 ^ ix 4 5, 2 ^ ix 2 5 + 2 ^ ix 3 4 + 2 ^ ix 1 3 + 2 ^ ix 1 5),
  (2 ^ ix 0 1 + 2 ^ ix 0 2 + 2 ^ ix 0 3 + 2 ^ ix 1 4 + 2 ^ ix 1 5, 2 ^ ix 2 4 + 2 ^ ix 2 5 + 2 ^ ix 3 4 + 2 ^ ix 3 5)]

/-- The pair `i j` of the graph `q` is the pair `a b` of `(F, C)`. -/
def same (q : ℕ × ℕ) (F C i j a b : ℕ) : Bool :=
  !(Nat.beq a b) && (ed F a b == ed q.1 i j) && (ed C a b == ed q.2 i j)

/-- The search for a numbering. -/
def search (F C : ℕ) : Bool := canon.any fun q =>
  six6.any fun a => six6.any fun b => same q F C 0 1 a b && six6.any fun c => (same q F C 0 2 a c && same q F C 1 2 b c) &&
    six6.any fun d => (same q F C 0 3 a d && same q F C 1 3 b d && same q F C 2 3 c d) &&
      six6.any fun e => (same q F C 0 4 a e && same q F C 1 4 b e && same q F C 2 4 c e && same q F C 3 4 d e) &&
        six6.any fun f => same q F C 0 5 a f && same q F C 1 5 b f && same q F C 2 5 c f && same q F C 3 5 d f && same q F C 4 5 e f

/-- The check for one pair `F`, `C`. -/
def checkC (F C : ℕ) : Bool := !(six6.all fun a => Nat.beq (dgr F a + dgr C a) 3) || search F C

/-- The degrees do not decrease, and are at most three. -/
def mono (F : ℕ) : Bool := Nat.ble (dgr F 0) (dgr F 1) && (Nat.ble (dgr F 1) (dgr F 2) && (Nat.ble (dgr F 2) (dgr F 3) &&
  (Nat.ble (dgr F 3) (dgr F 4) && (Nat.ble (dgr F 4) (dgr F 5) && Nat.ble (dgr F 5) 3))))

/-- The check for one `F`. -/
def checkF (F : ℕ) : Bool :=
  !(mono F) || !(thinB F) || goAll (allow F) (checkC F) 15 0

set_option maxRecDepth 100000 in
/-- The finite check.  The six vertices are numbered by increasing degree in `F`. -/
theorem check : goK checkF 15 5 0 = true := by decide +kernel

lemma mem_six {a : ℕ} : a ∈ six6 ↔ a < 6 := by
  simp only [six6, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- **The numbering.** -/
theorem numbering {F C : ℕ} (hF : F < 2 ^ 15) (hC : C < 2 ^ 15)
    (f5 : pop 15 F = 5) (mo : ∀ a < 5, dgr F a ≤ dgr F (a + 1)) (th : thinB F = true) (al : ∀ i < 15, C.testBit i = true → allow F i = true)
    (d3 : ∀ a < 6, dgr F a + dgr C a = 3) :
    ∃ g : Fin 4, ∃ σ : Fin 6 → ℕ, (∀ i, σ i < 6) ∧ ∀ i j : Fin 6, i < j →
      σ i ≠ σ j ∧ ed F (σ i) (σ j) = ed (canon.get g).1 i j ∧ ed C (σ i) (σ j) = ed (canon.get g).2 i j := by
  have h := goK_spec check F hF f5
  have m : mono F = true := by
    simp only [mono, Bool.and_eq_true, Nat.ble_eq]
    exact ⟨mo 0 (by norm_num), mo 1 (by norm_num), mo 2 (by norm_num), mo 3 (by norm_num), mo 4 (by norm_num), by have := d3 5 (by norm_num); omega⟩
  rw [zero_add, checkF, th, m] at h
  have h := goAll_spec (show goAll (allow F) (checkC F) 15 0 = true by simpa using h) C hC al
  rw [zero_add, checkC] at h
  have e : (six6.all fun a => Nat.beq (dgr F a + dgr C a) 3) = true := by
    rw [List.all_eq_true]; intro a ha; rw [d3 a (mem_six.1 ha)]; rfl
  rw [e] at h
  replace h : search F C = true := by simpa using h
  simp only [search, List.any_eq_true, Bool.and_eq_true, mem_six] at h
  obtain ⟨q, hq, a, ha, b, hb, h01, c, hc, ⟨h02, h12⟩, d, hd, ⟨⟨h03, h13⟩, h23⟩, e, he, ⟨⟨⟨h04, h14⟩, h24⟩, h34⟩, f, hf, ⟨⟨⟨h05, h15⟩, h25⟩, h35⟩, h45⟩ := h
  obtain ⟨g, rfl⟩ := List.get_of_mem hq
  have s : ∀ {i j a b : ℕ}, same (canon.get g) F C i j a b = true → a ≠ b ∧ ed F a b = ed (canon.get g).1 i j ∧ ed C a b = ed (canon.get g).2 i j := by
    intro i j a b h
    simp only [same, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    exact ⟨fun e => Bool.false_ne_true (h.1.1.symm.trans (Nat.beq_eq.symm ▸ e)), h.1.2, h.2⟩
  refine ⟨g, ![a, b, c, d, e, f], ?_, ?_⟩
  · intro i; fin_cases i <;> assumption
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (apply s; assumption)

/-! ### Numbers for graphs, and the four graphs again -/

/-- The number of a graph on six vertices. -/
lemma mk (p : Fin 6 → Fin 6 → Prop) (sym : ∀ a b, p a b → p b a) (irr : ∀ a, ¬p a a) :
    ∃ F < 2 ^ 15, ∀ a b : Fin 6, ed F a b = true ↔ p a b := by
  classical
  let e : Fin 15 → Fin 6 × Fin 6 := ![(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5)]
  refine ⟨Nat.ofBits fun i => decide (p (e i).1 (e i).2), Nat.ofBits_lt_two_pow _, fun a b => ?_⟩
  have key : ∀ i : Fin 15, bt (Nat.ofBits fun i => decide (p (e i).1 (e i).2)) i = decide (p (e i).1 (e i).2) := fun i => by
    rw [bt_eq, Nat.testBit_ofBits_lt _ _ i.2]
  have sy : ∀ a b, p a b ↔ p b a := fun a b => ⟨sym a b, sym b a⟩
  have look : ∀ a b : Fin 6, a ≠ b → ∃ i : Fin 15, ix a b = i ∧ (e i = (a, b) ∨ e i = (b, a)) := by decide
  by_cases ab : a = b
  · subst ab
    rw [ed, show Nat.beq (a : ℕ) a = true from Nat.beq_refl _]
    exact ⟨fun h => absurd h (by simp), fun h => absurd h (irr a)⟩
  · obtain ⟨i, h1, h2⟩ := look a b ab
    have : Nat.beq (a : ℕ) b = false := by
      rw [Bool.eq_false_iff]; intro h; exact ab (Fin.ext (Nat.eq_of_beq_eq_true h))
    rw [ed, this, Bool.cond_false, h1, key i, decide_eq_true_iff]
    rcases h2 with h2 | h2 <;> rw [h2]
    exact sy _ _

lemma blt_self (a : ℕ) : Nat.blt a a = false := by
  rw [Bool.eq_false_iff]; intro h; exact absurd (Nat.le_of_ble_eq_true h) (Nat.not_succ_le_self a)

lemma dgr_sum (F : ℕ) (a : Fin 6) : dgr F a = ∑ b : Fin 6, (ed F a b).toNat := by
  rw [Fin.sum_univ_six]; rfl

lemma ed_comm (F a b : ℕ) (ha : a < 6) (hb : b < 6) : ed F a b = ed F b a := by
  interval_cases a <;> interval_cases b <;> rfl

lemma ed_self (F a : ℕ) : ed F a a = false := by rw [ed, Nat.beq_refl]; rfl

lemma pop_dgr (F : ℕ) : dgr F 0 + dgr F 1 + dgr F 2 + dgr F 3 + dgr F 4 + dgr F 5 = 2 * pop 15 F := by
  have e : ∀ i, F.testBit i = bt F i := fun i => (bt_eq F i).symm
  simp only [pop, e]
  simp only [dgr, ed, ix, Nat.beq, Nat.blt, Bool.cond_false, Bool.cond_true, Bool.toNat_false]
  simp only [Nat.ble, Bool.cond_true, Bool.cond_false, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv, Nat.reduceAdd]
  omega

/-- The connectors of the four graphs. -/
def conn : Fin 4 → Fin 4 → Fin 6 × Fin 6 :=
  ![![(0, 3), (2, 5), (0, 4), (1, 5)], ![(0, 3), (2, 5), (0, 5), (1, 4)], ![(2, 5), (3, 4), (1, 3), (1, 5)], ![(2, 4), (2, 5), (3, 4), (3, 5)]]

lemma conn_lt : ∀ g j, (conn g j).1 < (conn g j).2 := by decide
lemma conn_ed : ∀ (g : Fin 4) (j : Fin 4), ed (canon.get g).2 (conn g j).1 (conn g j).2 = true := by decide
lemma conn_inj : ∀ g j k, (∀ i, (i = (conn g j).1 ∨ i = (conn g j).2) ↔ (i = (conn g k).1 ∨ i = (conn g k).2)) → j = k := by decide

instance (g : Fin 4) (i j : Fin 10) : Decidable (Joined g i j) := by unfold Joined; infer_instance

lemma joined_33 : ∀ (g : Fin 4) (i j : Fin 6), Joined g (Fin.castAdd 4 i) (Fin.castAdd 4 j) ↔ ed (canon.get g).1 i j = true := by decide
lemma joined_32 : ∀ (g : Fin 4) (i : Fin 6) (j : Fin 4), Joined g (Fin.castAdd 4 i) (Fin.natAdd 6 j) ↔ (i = (conn g j).1 ∨ i = (conn g j).2) := by decide
lemma joined_22 : ∀ (g : Fin 4) (i j : Fin 4), ¬Joined g (Fin.natAdd 6 i) (Fin.natAdd 6 j) := by decide
lemma joined_comm {g : Fin 4} {i j : Fin 10} : Joined g i j ↔ Joined g j i := or_comm

end SixCycles
