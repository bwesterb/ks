import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# A connected graph with degrees at most two is a path or a cycle
-/

open Classical Finset
namespace PathsAndCycle

variable {C : Type} [Fintype C] {H : SimpleGraph C}

theorem no_three (h2 : ∀ v, H.degree v ≤ 2) {v a b c : C} (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : False := by
  have h := h2 v
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h
  have : ({a, b, c} : Finset C).card ≤ (H.neighborFinset v).card := card_le_card fun w hw => by
    simp only [mem_insert, mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl | rfl <;> assumption
  rw [card_eq_three.2 ⟨a, b, c, ab, ac, bc, rfl⟩] at this; omega

/-- `f 0, …, f (n-1)` are different and consecutive ones are joined. -/
def Chain (H : SimpleGraph C) (n : ℕ) (f : ℕ → C) : Prop :=
  (∀ i < n, ∀ j < n, f i = f j → i = j) ∧ ∀ i, i + 1 < n → H.Adj (f i) (f (i + 1))

theorem Chain.le {n : ℕ} {f : ℕ → C} (h : Chain H n f) : n ≤ Fintype.card C := by
  have := Fintype.card_le_of_injective (fun i : Fin n => f i) fun i j e => Fin.ext (h.1 i i.2 j j.2 e)
  simpa using this

/-- A longest chain contains all vertices. -/
theorem exists_chain (hc : H.Connected) (h2 : ∀ v, H.degree v ≤ 2) :
    ∃ n f, 1 ≤ n ∧ Chain H n f ∧ ∀ v, ∃ i < n, f i = v := by
  obtain ⟨v0⟩ := hc.nonempty
  have h1 : ∃ f, Chain H 1 f := ⟨fun _ => v0, fun i hi j hj _ => by omega, fun i hi => by omega⟩
  let n := Nat.findGreatest (fun n => ∃ f, Chain H n f) (Fintype.card C)
  have hn : ∃ f, Chain H n f := Nat.findGreatest_spec (P := fun n => ∃ f, Chain H n f) (h1.choose_spec.le) h1
  have h1n : 1 ≤ n := Nat.le_findGreatest h1.choose_spec.le h1
  have hmax : ¬∃ f, Chain H (n + 1) f := fun ⟨f, hf⟩ => by
    have : n + 1 ≤ n := Nat.le_findGreatest hf.le ⟨f, hf⟩
    omega
  obtain ⟨f, hf⟩ := hn
  refine ⟨n, f, h1n, hf, ?_⟩
  by_contra hex
  push Not at hex
  obtain ⟨v, hv⟩ := hex
  have step : ∀ u w, H.Adj u w → (∃ i < n, f i = u) → ∃ i < n, f i = w := by
    rintro u w huw ⟨i, hi, rfl⟩
    by_contra hw
    push Not at hw
    by_cases hl : i + 1 = n
    · refine hmax ⟨fun k => if k < n then f k else w, fun a ha b hb e => ?_, fun a ha => ?_⟩
      · dsimp only at e
        split_ifs at e with h1 h2 h2
        · exact hf.1 a h1 b h2 e
        · exact absurd e (hw a h1)
        · exact absurd e.symm (hw b h2)
        · omega
      · dsimp only
        rw [if_pos (by omega)]
        split_ifs with h1
        · exact hf.2 a h1
        · have : a = i := by omega
          exact this ▸ huw
    · by_cases h0 : i = 0
      · refine hmax ⟨fun k => if k = 0 then w else f (k - 1), fun a ha b hb e => ?_, fun a ha => ?_⟩
        · dsimp only at e
          split_ifs at e with h1 h2 h2
          · omega
          · exact absurd e.symm (hw _ (by omega))
          · exact absurd e (hw _ (by omega))
          · have := hf.1 _ (by omega) _ (by omega) e; omega
        · dsimp only
          rw [if_neg (by omega : ¬a + 1 = 0)]
          split_ifs with h1
          · rw [h1, ← h0]; simpa [h0] using huw.symm
          · have := hf.2 (a - 1) (by omega)
            rwa [show a - 1 + 1 = a + 1 - 1 by omega] at this
      · have p := (hf.2 (i - 1) (by omega)).symm
        rw [show i - 1 + 1 = i by omega] at p
        refine no_three h2 p (hf.2 i (by omega)) huw (fun e => ?_) (hw _ (by omega)) (hw _ (by omega))
        have := hf.1 _ (by omega) _ (by omega) e; omega
  have all : ∀ u w, H.Reachable u w → (∃ i < n, f i = u) → ∃ i < n, f i = w := by
    rintro u w ⟨p⟩
    induction p with
    | nil => exact id
    | cons h _ ih => exact fun hu => ih (step _ _ h hu)
  obtain ⟨i, hi, e⟩ := all (f 0) v (hc.preconnected _ _) ⟨0, by omega, rfl⟩
  exact hv i hi e

/-- No further right angles except between the ends. -/
theorem Chain.adj (h2 : ∀ v, H.degree v ≤ 2) {n : ℕ} {f : ℕ → C} (h : Chain H n f) {i j : ℕ} (hij : i < j)
    (hj : j < n) (ha : H.Adj (f i) (f j)) : j = i + 1 ∨ i = 0 ∧ j + 1 = n := by
  by_contra hno
  push Not at hno
  have ne : ∀ a < n, ∀ b < n, a ≠ b → f a ≠ f b := fun a ha b hb hab e => hab (h.1 a ha b hb e)
  by_cases h0 : i = 0
  · have h3 := hno.2 h0
    have p := (h.2 (j - 1) (by omega)).symm
    rw [show j - 1 + 1 = j by omega] at p
    exact no_three h2 p (h.2 j (by omega)) ha.symm (ne _ (by omega) _ (by omega) (by omega))
      (ne _ (by omega) _ (by omega) (by omega)) (ne _ (by omega) _ (by omega) (by omega))
  · have p := (h.2 (i - 1) (by omega)).symm
    rw [show i - 1 + 1 = i by omega] at p
    exact no_three h2 p (h.2 i (by omega)) ha (ne _ (by omega) _ (by omega) (by omega))
      (ne _ (by omega) _ (by omega) (by omega)) (ne _ (by omega) _ (by omega) (by omega))

/-- **A connected graph with degrees at most two is a path or a cycle.** -/
theorem path_or_cycle (hc : H.Connected) (h2 : ∀ v, H.degree v ≤ 2) :
    (∃ m, Nonempty (H ≃g SimpleGraph.pathGraph (m + 1))) ∨ ∃ m, Nonempty (H ≃g SimpleGraph.cycleGraph (m + 3)) := by
  obtain ⟨n, f, hn, hf, hs⟩ := exists_chain hc h2
  let e : Fin n ≃ C := Equiv.ofBijective (fun i => f i)
    ⟨fun i j e => Fin.ext (hf.1 i i.2 j j.2 e), fun v => by obtain ⟨i, hi, e⟩ := hs v; exact ⟨⟨i, hi⟩, e⟩⟩
  have key : ∀ i j : Fin n, H.Adj (e i) (e j) ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨
      (H.Adj (f 0) (f (n - 1)) ∧ (i.1 = 0 ∧ j.1 + 1 = n ∨ j.1 = 0 ∧ i.1 + 1 = n)) := by
    intro i j
    change H.Adj (f i) (f j) ↔ _
    constructor
    · intro h
      rcases lt_trichotomy i.1 j.1 with hl | hl | hl
      · rcases hf.adj h2 hl j.2 h with h1 | ⟨h1, h3⟩
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr ⟨by rwa [h1, show j.1 = n - 1 by omega] at h, Or.inl ⟨h1, h3⟩⟩)
      · rw [hl] at h; exact absurd h (H.loopless.irrefl _)
      · rcases hf.adj h2 hl i.2 h.symm with h1 | ⟨h1, h3⟩
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inr (Or.inr ⟨by rw [h1, show i.1 = n - 1 by omega] at h; exact h.symm, Or.inr ⟨h1, h3⟩⟩)
    · rintro (h | h | ⟨h, ⟨h1, h3⟩ | ⟨h1, h3⟩⟩)
      · rw [← h]; exact hf.2 i (by omega)
      · rw [← h]; exact (hf.2 j (by omega)).symm
      · rw [h1, show j.1 = n - 1 by omega]; exact h
      · rw [h1, show i.1 = n - 1 by omega]; exact h.symm
  by_cases hcl : 3 ≤ n ∧ H.Adj (f 0) (f (n - 1))
  · right
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    refine ⟨m, ⟨(⟨e, fun {i j} => ?_⟩ : SimpleGraph.cycleGraph (m + 3) ≃g H).symm⟩⟩
    rw [key, SimpleGraph.cycleGraph_adj']
    have hi := i.2; have hj := j.2
    simp only [hcl.2, true_and, Fin.sub_def, Fin.val_mk]
    constructor
    · rintro (h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
      · right; rw [show m + 3 - i.1 + j.1 = (m + 3) + 1 by omega, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      · left; rw [show m + 3 - j.1 + i.1 = (m + 3) + 1 by omega, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega)
      · left; rw [show m + 3 - j.1 + i.1 = 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
      · right; rw [show m + 3 - i.1 + j.1 = 1 by omega]; exact Nat.mod_eq_of_lt (by omega)
    · rintro (h | h)
      · by_cases hl : j.1 ≤ i.1
        · rw [show m + 3 - j.1 + i.1 = (m + 3) + (i.1 - j.1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · by_cases hl : i.1 ≤ j.1
        · rw [show m + 3 - i.1 + j.1 = (m + 3) + (j.1 - i.1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)] at h; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · left
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨m, ⟨(⟨e, fun {i j} => ?_⟩ : SimpleGraph.pathGraph (m + 1) ≃g H).symm⟩⟩
    rw [key, SimpleGraph.pathGraph_adj]
    constructor
    · rintro (h | h | ⟨h, h'⟩)
      · exact Or.inl h
      · exact Or.inr h
      · by_cases h3 : 3 ≤ m + 1
        · exact absurd ⟨h3, h⟩ hcl
        · have : m ≠ 0 := by rintro rfl; exact H.loopless.irrefl _ h
          omega
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

theorem degree_iso {D : Type} [Fintype D] {K : SimpleGraph D} (e : H ≃g K) (v : C) : H.degree v = K.degree (e v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun w _ => e w) (fun w hw => ?_) (fun a _ b _ h => e.injective h) fun w hw => ?_
  · rw [SimpleGraph.mem_neighborFinset] at hw ⊢; exact e.map_adj_iff.2 hw
  · refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    rw [← e.map_adj_iff, e.apply_symm_apply]; exact hw

/-- Sum of the degrees of a path. -/
theorem sum_path {m : ℕ} (e : H ≃g SimpleGraph.pathGraph (m + 1)) :
    ∑ v, H.degree v + 2 = 2 * Fintype.card C ∧ Fintype.card C = m + 1 := by
  have hc : Fintype.card C = m + 1 := by rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
  refine ⟨?_, hc⟩
  have h1 : ∑ v, H.degree v = ∑ i : Fin (m + 1), (SimpleGraph.pathGraph (m + 1)).degree i :=
    Fintype.sum_equiv e.toEquiv _ _ fun v => degree_iso e v
  have h2 : ∀ i : Fin (m + 1), (SimpleGraph.pathGraph (m + 1)).degree i =
      (∑ j : Fin (m + 1), if i.1 + 1 = j.1 then 1 else 0) + ∑ j : Fin (m + 1), if j.1 + 1 = i.1 then 1 else 0 := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← sum_add_distrib, card_eq_sum_ones,
      SimpleGraph.neighborFinset_eq_filter, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [SimpleGraph.pathGraph_adj]
    split_ifs <;> first | rfl | omega
  have h3 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (if i.1 + 1 = j.1 then 1 else 0) = m := by
    rw [Fin.sum_univ_castSucc]
    have a : ∀ i : Fin m, ∑ j : Fin (m + 1), (if (i.castSucc : Fin (m + 1)).1 + 1 = j.1 then 1 else 0) = 1 := by
      intro i
      rw [sum_eq_single i.succ]
      · simp
      · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext (by simpa using h.symm))
      · simp
    have b : ∑ j : Fin (m + 1), (if (Fin.last m).1 + 1 = j.1 then 1 else 0) = 0 :=
      sum_eq_zero fun j _ => if_neg (by have := j.2; simp only [Fin.val_last]; omega)
    rw [sum_congr rfl fun i _ => a i, b]; simp
  rw [h1, sum_congr rfl fun i _ => h2 i, sum_add_distrib, h3, sum_comm, h3, hc]; ring

theorem sum_cycle {m : ℕ} (e : H ≃g SimpleGraph.cycleGraph (m + 3)) :
    ∑ v, H.degree v = 2 * Fintype.card C ∧ Fintype.card C = m + 3 := by
  have hc : Fintype.card C = m + 3 := by rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
  refine ⟨?_, hc⟩
  have : ∀ v, H.degree v = 2 := fun v => by
    rw [degree_iso e v]; convert SimpleGraph.cycleGraph_degree_three_le (v := e v)
  simp [this, mul_comm]

end PathsAndCycle
