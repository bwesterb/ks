import SplitSlots.Statement
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# The condition on cycles in the words of Mathlib

`Inc E` is the incidence graph of the contexts and their members.  A simple cycle of it has an even length, twice the number of its contexts; so
"an odd number of contexts" means "length 2 modulo 4".  `noOddRing_iff`: for contexts that are different as sets, `NoOddRing E` says exactly that
no cycle (`SimpleGraph.Walk.IsCycle`) of `Inc E` has a length of the form `4 m + 2`.
-/

namespace SplitSlots

variable {ι V : Type*} {E : ι → Set V}

/-- The incidence graph: contexts on one side, vertices on the other. -/
def Inc (E : ι → Set V) : SimpleGraph (ι ⊕ V) where
  Adj
    | .inl i, .inr a => a ∈ E i
    | .inr a, .inl i => a ∈ E i
    | _, _ => False
  symm := ⟨by rintro (i | a) (j | b) h <;> exact h⟩
  loopless := ⟨by rintro (i | a) h <;> exact h⟩

theorem walk_of {X : Type*} {G : SimpleGraph X} (w : ℕ → X) (n : ℕ) (h : ∀ i < n, G.Adj (w i) (w (i + 1))) :
    ∃ p : G.Walk (w 0) (w n), p.length = n ∧ ∀ i ≤ n, p.getVert i = w i := by
  induction n generalizing w with
  | zero => exact ⟨.nil, rfl, fun i hi => by obtain rfl : i = 0 := by omega
                                             rfl⟩
  | succ n ih =>
    obtain ⟨p, h1, h2⟩ := ih (fun i => w (i + 1)) fun i hi => h _ (by omega)
    refine ⟨.cons (h 0 (by omega)) p, by simp [h1], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => simpa using h2 i (by omega)

/-- A ring gives a cycle. -/
theorem Ring.exists_cycle {k : ℕ} {c : ZMod k → ι} {r : ZMod k → V} (h : Ring E k c r) (k1 : 1 < k) :
    ∃ (u : ι ⊕ V) (p : (Inc E).Walk u u), p.IsCycle ∧ p.length = 2 * k := by
  have : NeZero k := ⟨by omega⟩
  let w : ℕ → ι ⊕ V := fun n => if n % 2 = 0 then .inr (r (n / 2 : ℕ)) else .inl (c (n / 2 : ℕ))
  have we : ∀ m, w (2 * m) = .inr (r (m : ℕ)) := fun m => by simp [w]
  have wo : ∀ m, w (2 * m + 1) = .inl (c (m : ℕ)) := fun m => by
    have a : (2 * m + 1) % 2 = 1 := by omega
    have b : (2 * m + 1) / 2 = m := by omega
    simp [w, a, b]
  have cast : ∀ {m m' : ℕ}, m < k → m' < k → (m : ZMod k) = m' → m = m' := fun {m m'} a b e => by
    have := congrArg ZMod.val e
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at this
  obtain ⟨p, h1, h2⟩ := walk_of (G := Inc E) w (2 * k) fun i _ => by
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · rw [we, wo]; exact (h.mem m).1
    · rw [wo, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, we, Nat.cast_succ]; exact (h.mem m).2
  have e : w (2 * k) = w 0 := by rw [we, show w 0 = _ from we 0]; simp
  refine ⟨w 0, p.copy rfl e, ?_, by simp [h1]⟩
  have hl : (p.copy rfl e).length = 2 * k := by simp [h1]
  have hv : ∀ i ≤ 2 * k, (p.copy rfl e).getVert i = w i := fun i hi => by simpa using h2 i hi
  generalize p.copy rfl e = q at hl hv
  rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length, ← SimpleGraph.Walk.IsPath.getVert_injOn_iff]
  have nn : ¬q.Nil := fun hn => by have := SimpleGraph.Walk.length_eq_zero_iff.2 hn; omega
  have tl := SimpleGraph.Walk.length_tail_add_one nn
  refine ⟨fun i hi j hj hij => ?_, by omega⟩
  simp only [Set.mem_ofPred_eq] at hi hj
  rw [SimpleGraph.Walk.getVert_tail, SimpleGraph.Walk.getVert_tail, hv _ (by omega), hv _ (by omega)] at hij
  -- positions 1, …, 2k
  have red : ∀ m, 1 ≤ m → m ≤ k → ∃ m' < k, (m : ZMod k) = m' ∧ (m' = m ∨ (m' = 0 ∧ m = k)) := fun m _ b => by
    rcases b.lt_or_eq with b | rfl
    · exact ⟨m, b, rfl, Or.inl rfl⟩
    · exact ⟨0, by omega, by simp, Or.inr ⟨rfl, rfl⟩⟩
  rcases Nat.even_or_odd' (i + 1) with ⟨m, hm | hm⟩ <;> rcases Nat.even_or_odd' (j + 1) with ⟨m', hm' | hm'⟩ <;>
    rw [hm, hm'] at hij
  · rw [we, we] at hij
    have := h.rays (Sum.inr.inj hij)
    obtain ⟨a, a1, a2, a3⟩ := red m (by omega) (by omega)
    obtain ⟨b, b1, b2, b3⟩ := red m' (by omega) (by omega)
    have := cast a1 b1 (by rw [← a2, ← b2, this])
    omega
  · rw [we, wo] at hij; exact absurd hij (by simp)
  · rw [we, wo] at hij; exact absurd hij (by simp)
  · rw [wo, wo] at hij
    have := h.contexts (congrArg E (Sum.inl.inj hij))
    have := cast (m := m) (m' := m') (by omega) (by omega) this
    omega

/-- A cycle that starts at a vertex gives a ring, if the contexts are different as sets. -/
theorem ring_of_cycle (hE : Function.Injective E) {a : V} {p : (Inc E).Walk (.inr a) (.inr a)} (hp : p.IsCycle) {k : ℕ}
    (hl : p.length = 2 * k) : ∃ c r, Ring E k c r := by
  have h3 := hp.three_le_length
  have : NeZero k := ⟨by omega⟩
  have alt : ∀ m, m < k → ∃ a i b, p.getVert (2 * m) = .inr a ∧ p.getVert (2 * m + 1) = .inl i ∧ p.getVert (2 * (m + 1)) = .inr b ∧
      a ∈ E i ∧ b ∈ E i := by
    intro m
    have st : ∀ m < k, ∀ a, p.getVert (2 * m) = .inr a → ∃ i b, p.getVert (2 * m + 1) = .inl i ∧ p.getVert (2 * (m + 1)) = .inr b ∧
        a ∈ E i ∧ b ∈ E i := by
      intro m mk a ha
      have e1 := p.adj_getVert_succ (i := 2 * m) (by omega)
      have e2 := p.adj_getVert_succ (i := 2 * m + 1) (by omega)
      rw [ha] at e1
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      generalize p.getVert (2 * m + 1) = y at e1 e2 ⊢
      generalize p.getVert (2 * m + 1 + 1) = z at e2 ⊢
      rcases y with i | b
      · rcases z with j | b
        · exact False.elim e2
        · exact ⟨i, b, rfl, rfl, e1, e2⟩
      · exact False.elim e1
    induction m with
    | zero => intro mk; obtain ⟨i, b, h⟩ := st 0 mk a (by simp); exact ⟨a, i, b, by simp, h⟩
    | succ m ih =>
      intro mk
      obtain ⟨_, _, b, -, -, hb, -⟩ := ih (by omega)
      obtain ⟨i, b', h⟩ := st (m + 1) mk b hb
      exact ⟨b, i, b', hb, h⟩
  choose r c b h1 h2 h2' h4 h5 using fun i : ZMod k => alt i.val (ZMod.val_lt i)
  have inj := hp.getVert_injOn'
  refine ⟨c, r, fun i j hij => ?_, fun i j hij => ?_, fun i => ⟨h4 i, ?_⟩⟩
  · have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
    have := inj (x₁ := 2 * i.val + 1) (x₂ := 2 * j.val + 1) (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (by rw [h2, h2, hE hij])
    exact ZMod.val_injective k (by omega)
  · have hi := ZMod.val_lt i; have hj := ZMod.val_lt j
    have := inj (x₁ := 2 * i.val) (x₂ := 2 * j.val) (by simp only [Set.mem_ofPred_eq]; omega)
      (by simp only [Set.mem_ofPred_eq]; omega) (by rw [h1, h1, hij])
    exact ZMod.val_injective k (by omega)
  · have hi := ZMod.val_lt i
    have e : p.getVert (2 * (i.val + 1)) = p.getVert (2 * (i + 1).val) := by
      rw [ZMod.val_add, ZMod.val_one'' (by omega)]
      by_cases h : i.val + 1 = k
      · rw [h, Nat.mod_self, ← hl, p.getVert_length]; simp
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [h2', h1] at e
    rw [← Sum.inr.inj e]; exact h5 i

/-- **The condition of the theorem in the words of Mathlib.** -/
theorem noOddRing_iff (hE : Function.Injective E) :
    NoOddRing E ↔ ∀ (u : ι ⊕ V) (p : (Inc E).Walk u u), p.IsCycle → p.length % 4 ≠ 2 := by
  classical
  constructor
  · intro h u p hp hl
    have h3 := hp.three_le_length
    have key : ∀ (a : V) (q : (Inc E).Walk (.inr a) (.inr a)), q.IsCycle → q.length = p.length → False := by
      intro a q hq e
      obtain ⟨c, r, hr⟩ := ring_of_cycle hE hq (k := p.length / 2) (by omega)
      exact h _ (by omega) (Nat.odd_iff.2 (by omega)) c r hr
    rcases u with i | a
    · have e := p.adj_getVert_succ (i := 0) (by omega)
      have mem : p.getVert 1 ∈ p.support := p.getVert_mem_support 1
      rw [p.getVert_zero] at e
      rcases hv : p.getVert (0 + 1) with j | a
      · rw [hv] at e; exact e
      · rw [show (0 + 1) = 1 from rfl] at hv
        rw [hv] at mem
        exact key a (p.rotate _ mem) (hp.rotate mem) (by simp)
    · exact key a p hp rfl
  · intro h k k1 ho c r hr
    obtain ⟨u, p, hp, hl⟩ := hr.exists_cycle k1
    obtain ⟨m, rfl⟩ := ho
    exact h u p hp (by omega)

/-- With repeated contexts one direction remains: no such cycle, no odd ring. -/
theorem noOddRing_of_cycles (h : ∀ (u : ι ⊕ V) (p : (Inc E).Walk u u), p.IsCycle → p.length % 4 ≠ 2) : NoOddRing E := by
  intro k k1 ho c r hr
  obtain ⟨u, p, hp, hl⟩ := hr.exists_cycle k1
  obtain ⟨m, rfl⟩ := ho
  exact h u p hp (by omega)

end SplitSlots
