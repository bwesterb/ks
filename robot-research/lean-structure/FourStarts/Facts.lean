import FourStarts.Sound
import FourStarts.Data

/-!
# What is read off the lists

For a set `W` of vertices: `cc G W v` = neighbours of `v` in `W` that have a common neighbour with `v` in `W` (twice the
number of triangles inside `W` through `v`).  `facts` tests the table of math-model 034f and the two special
blocks on every graph of a list; `Facts` is what this means for `W`.
-/

namespace FourStarts

open Classical NoFourfold SevenStarts SixStarts

/-- `(a, u)`: at least `a` triangles and at least `u` vertices in none of them, for one of the pairs. -/
def rows : ℕ → ℕ → List (ℕ × ℕ)
  | 12, 19 => [(0, 0)] | 12, 20 => [(0, 0)] | 12, 21 => [(4, 3), (5, 1), (6, 0)]
  | 13, 22 => [(0, 0)] | 13, 23 => [(3, 4), (5, 1), (6, 0)] | 13, 24 => [(4, 4), (6, 1)]
  | 14, 25 => [(2, 8), (3, 5), (4, 3), (5, 1), (6, 0)] | 14, 26 => [(5, 3), (6, 1), (7, 0)] | 14, 27 => [(6, 2)]
  | 15, 28 => [(4, 4), (5, 2), (6, 0)] | 15, 29 => [(6, 2), (7, 0)] | 15, 30 => [(8, 0)]
  | _, _ => []

/-! ### The test -/

def c2 (k B i : ℕ) : ℕ := (List.range k).countP fun j => (rw' B i).testBit j && !((rw' B i &&& rw' B j) == 0)
def sumc (k B : ℕ) : ℕ := ((List.range k).map (c2 k B)).sum
def free (k B : ℕ) : ℕ := (List.range k).countP fun i => c2 k B i == 0
def more (k B : ℕ) : ℕ := ((List.range k).map fun i => c2 k B i / 2 - 1).sum
def busy (k B : ℕ) : ℕ := (List.range k).countP fun i => Nat.ble (c2 k B i) 2 && Nat.ble 4 (dgr k B i)
/-- No two vertices without a triangle are joined. -/
def apart (k B : ℕ) : Bool := (List.range k).all fun i => !(c2 k B i == 0) ||
  (List.range k).all fun j => !((rw' B i).testBit j && c2 k B j == 0)
def facts (k B : ℕ) : Bool :=
  (rows k (B >>> 240 / 2)).any (fun p => Nat.ble (6 * p.1) (sumc k B) && Nat.ble p.2 (free k B)) &&
  (!(k == 13 && (B >>> 240 == 46 && (Nat.blt (sumc k B) 24 && Nat.blt (free k B) 6) || B >>> 240 == 48 && Nat.blt (sumc k B) 36)) || apart k B) &&
  (!(k == 14 && B >>> 240 == 50 && Nat.ble (more k B) 3) ||
    Nat.ble 6 (busy k B + more k B)) &&
  (!(k == 15 && B >>> 240 == 56 && Nat.ble (more k B) 3) ||
    Nat.ble 9 (busy k B + more k B))
def allFacts (k : ℕ) (N : List ℕ) (i n : ℕ) : Bool := (List.range n).all fun j => facts k (gr N (i + j))

/-! ### Its meaning -/

variable {V : Type} {G : SimpleGraph V}

noncomputable def cc (G : SimpleGraph V) (W : Finset V) (v : V) : ℕ :=
  (W.filter fun w => G.Adj v w ∧ ∃ z ∈ W, G.Adj v z ∧ G.Adj w z).card
noncomputable def sumcc (G : SimpleGraph V) (W : Finset V) : ℕ := ∑ v ∈ W, cc G W v
/-- The vertices in no triangle inside `W`. -/
noncomputable def lone (G : SimpleGraph V) (W : Finset V) : Finset V := W.filter fun v => cc G W v = 0
noncomputable def moree (G : SimpleGraph V) (W : Finset V) : ℕ := ∑ v ∈ W, (cc G W v / 2 - 1)
/-- The vertices in at most one triangle inside `W` with at least four neighbours in `W`. -/
noncomputable def busyy (G : SimpleGraph V) (W : Finset V) : Finset V := W.filter fun v => cc G W v ≤ 2 ∧ 4 ≤ dg G W v

/-- What the lists give for a set `W` of 12 to 15 vertices with many right angles. -/
structure Facts (G : SimpleGraph V) (W : Finset V) : Prop where
  row : ∀ e, pairs G W W = 2 * e → ∃ p ∈ rows W.card e, 6 * p.1 ≤ sumcc G W ∧ p.2 ≤ (lone G W).card
  apart : W.card = 13 → (pairs G W W = 46 ∧ (sumcc G W < 24 ∧ (lone G W).card < 6) ∨ pairs G W W = 48 ∧ sumcc G W < 36) →
    ∀ a ∈ lone G W, ∀ b ∈ lone G W, ¬G.Adj a b
  fourteen : W.card = 14 → pairs G W W = 50 → moree G W ≤ 3 →
    6 ≤ (busyy G W).card + moree G W
  fifteen : W.card = 15 → pairs G W W = 56 → moree G W ≤ 3 →
    9 ≤ (busyy G W).card + moree G W

section
variable {k B : ℕ} {W : Finset V} {f : ℕ → V} (h : Rep G k B W f) (hk : k ≤ 15)
include h hk

lemma Rep.c2_eq {i : ℕ} (hi : i < k) : c2 k B i = cc G W (f i) := by
  unfold c2 cc
  rw [countP_card, h.count]
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [Bool.and_eq_true, rw_bit (by omega), h.adj i hi j hj, decide_eq_true_iff, Bool.not_eq_true', h.common hk hi hj]

omit hk in
lemma Rep.sum (F : V → ℕ) : ((List.range k).map fun i => F (f i)).sum = ∑ v ∈ W, F v := by
  have h2 : ∀ g : ℕ → ℕ, ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := fun g => by
    simp [Finset.sum, Finset.range, Multiset.range]
  rw [h2, ← h.im, Finset.sum_image fun i hi j hj e => h.inj i (by simpa using hi) j (by simpa using hj) e]

lemma Rep.sumc_eq : sumc k B = sumcc G W := by
  unfold sumc sumcc
  rw [← h.sum]
  exact congrArg List.sum (List.map_congr_left fun i hi => h.c2_eq hk (List.mem_range.1 hi))

lemma Rep.more_eq : more k B = moree G W := by
  unfold more moree
  rw [← h.sum]
  exact congrArg List.sum (List.map_congr_left fun i hi => by rw [h.c2_eq hk (List.mem_range.1 hi)])

lemma Rep.free_eq : free k B = (lone G W).card := by
  unfold free lone
  rw [countP_card, h.count]
  congr 1
  exact Finset.filter_congr fun i hi => by rw [beq_iff_eq, h.c2_eq hk (Finset.mem_range.1 hi)]

lemma Rep.busy_eq : busy k B = (busyy G W).card := by
  unfold busy busyy
  rw [countP_card, h.count]
  congr 1
  exact Finset.filter_congr fun i hi => by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, h.c2_eq hk (Finset.mem_range.1 hi), h.dgr_eq hk (Finset.mem_range.1 hi)]

theorem Rep.facts (hf : facts k B = true) : Facts G W := by
  have cW : W.card = k := by
    rw [← h.im, Finset.card_image_of_injOn fun i hi j hj e => h.inj i (by simpa using hi) j (by simpa using hj) e,
      Finset.card_range]
  unfold FourStarts.facts at hf
  rw [h.tot, h.sumc_eq hk, h.free_eq hk, h.busy_eq hk, h.more_eq hk] at hf
  simp only [Bool.and_eq_true, List.any_eq_true, Nat.ble_eq] at hf
  obtain ⟨⟨⟨⟨p, hp, h1⟩, h2⟩, h3⟩, h4⟩ := hf
  refine ⟨fun e he => ⟨p, ?_, h1⟩, fun hW hh => ?_, fun hW a c => ?_, fun hW a c => ?_⟩
  · rw [he, Nat.mul_div_cancel_left _ (by norm_num)] at hp; rw [cW]; exact hp
  · have h2 : apart k B = true := by
      rw [cW] at hW; subst hW
      have bl : ∀ {m n : ℕ}, m < n → Nat.blt m n = true := fun h => by rw [Nat.blt_eq]; exact h
      rcases hh with ⟨a, b, c⟩ | ⟨a, b⟩ <;> rw [a] at h2
      · simpa [bl b, bl c] using h2
      · simpa [bl b] using h2
    intro a ha b hb ab
    obtain ⟨haW, ha0⟩ := Finset.mem_filter.1 ha
    obtain ⟨hbW, hb0⟩ := Finset.mem_filter.1 hb
    rw [← h.im] at haW hbW
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 haW
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hbW
    have hi := Finset.mem_range.1 hi
    have hj := Finset.mem_range.1 hj
    have h5 := List.all_eq_true.1 h2 i (List.mem_range.2 hi)
    rw [h.c2_eq hk hi, ha0] at h5
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_or] at h5
    have h6 := List.all_eq_true.1 h5 j (List.mem_range.2 hj)
    rw [h.c2_eq hk hj, hb0, rw_bit (by omega), h.adj i hi j hj] at h6
    simp [ab] at h6
  · rw [cW] at hW; subst hW; rw [a] at h3
    simpa [Nat.ble_eq_true_of_le c] using h3
  · rw [cW] at hW; subst hW; rw [a] at h4
    simpa [Nat.ble_eq_true_of_le c] using h4

end

lemma Valid.facts {k e m : ℕ} {N : List ℕ} (h : Valid k e m N) (hk : k ≤ 15)
    (hf : ∀ i < m, facts k (gr N i) = true) (hN : NoSquare G) {W : Finset V} (hW : W.card = k)
    (he : 2 * e ≤ pairs G W W) : Facts G W := by
  obtain ⟨i, hi, f, hr⟩ := h G hN W hW he
  exact hr.facts hk (hf i hi)

lemma facts_more {k : ℕ} {N : List ℕ} {i n : ℕ} (h0 : ∀ j < i, facts k (gr N j) = true)
    (h : allFacts k N i n = true) : ∀ j < i + n, facts k (gr N j) = true := fun j hj => by
  rcases Nat.lt_or_ge j i with h1 | h1
  · exact h0 j h1
  · have := List.all_eq_true.1 h (j - i) (List.mem_range.2 (by omega))
    rwa [Nat.add_sub_cancel' h1] at this

lemma valid_one : Valid 1 0 1 N1 := by
  intro V G _ W hW _
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hW
  have g0 : gr N1 0 = 0 := by decide +kernel
  refine ⟨0, by norm_num, fun _ => v, ⟨fun i hi j hj _ => by omega, by simp, fun i hi j hj => ?_, ?_, fun i hi => ?_⟩⟩
  · rw [g0]; simp
  · rw [g0]
    simp [pairs, Finset.filter_singleton]
  · rw [g0]; simp [rw']

/-- Four vertices with four right angles contain a triangle, five with six contain two. -/
def smallFacts (k B : ℕ) : Bool :=
  (!(k == 4 && Nat.ble 8 (B >>> 240)) || Nat.ble 6 (sumc k B)) && (!(k == 5 && Nat.ble 12 (B >>> 240)) || Nat.ble 12 (sumc k B))

lemma Valid.small {k e m : ℕ} {N : List ℕ} (h : Valid k e m N) (hk : k ≤ 15)
    (hf : ∀ i < m, smallFacts k (gr N i) = true) (hN : NoSquare G) {W : Finset V} (hW : W.card = k)
    (he : 2 * e ≤ pairs G W W) : (k = 4 → 8 ≤ pairs G W W → 6 ≤ sumcc G W) ∧
      (k = 5 → 12 ≤ pairs G W W → 12 ≤ sumcc G W) := by
  obtain ⟨i, hi, f, hr⟩ := h G hN W hW he
  have := hf i hi
  unfold smallFacts at this
  rw [hr.tot, hr.sumc_eq hk] at this
  constructor
  · rintro rfl h8; simpa [Nat.ble_eq_true_of_le h8] using this
  · rintro rfl h8; simpa [Nat.ble_eq_true_of_le h8] using this

/-- **The table and the special blocks** for all graphs without a ring of four; proved in `Table.lean`. -/
def AllFacts : Prop := ∀ {V : Type} {G : SimpleGraph V}, NoSquare G → ∀ {W : Finset V},
  (W.card = 12 ∧ 38 ≤ pairs G W W ∨ W.card = 13 ∧ 44 ≤ pairs G W W ∨ W.card = 14 ∧ 50 ≤ pairs G W W ∨
    W.card = 15 ∧ 56 ≤ pairs G W W) → Facts G W

/-- Four vertices with four right angles contain a triangle, five with six contain two; proved in `Table.lean`. -/
def SmallFacts : Prop := ∀ {V : Type} {G : SimpleGraph V}, NoSquare G → ∀ {W : Finset V},
  (W.card = 4 → 8 ≤ pairs G W W → 6 ≤ sumcc G W) ∧ (W.card = 5 → 12 ≤ pairs G W W → 12 ≤ sumcc G W)

end FourStarts
