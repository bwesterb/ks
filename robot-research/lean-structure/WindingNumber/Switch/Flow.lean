/- Copied from the library SwitchCycles (M175, math-model 051m); only the namespace and the imports are changed. -/
import WindingNumber.Switch.Walk

/-! Integral circulations with lower bounds: an optimum has potentials; decomposition into simple cycles. -/

open Classical
set_option linter.unusedSectionVars false
attribute [-instance] Sum.instBEq

namespace WindingNumber

variable {N A : Type} [Fintype N] [Fintype A] {s t : A → N} {low f : A → ℤ}

/-- For a circulation the sum of a potential difference is 0. -/
theorem IsCirculation.potential (h : IsCirculation s t low f) (d : N → ℤ) : ∑ a, f a * (d (t a) - d (s a)) = 0 := by
  have e : ∀ r : A → N, ∑ a, f a * d (r a) = ∑ v, (∑ a with r a = v, f a) * d v := by
    intro r
    simp only [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  simp only [mul_sub, Finset.sum_sub_distrib, e, h.conserved, sub_self]

/-! ### The optimum -/

/-- The arrows of the residual graph: all arrows, and the reverse of those whose flow exceeds the lower bound. -/
abbrev Res (low f : A → ℤ) : Type := A ⊕ {a : A // low a < f a}

/-- What one residual arrow adds to the flow. -/
noncomputable def unit (r : Res low f) : A → ℤ := Sum.elim (fun a => Pi.single a 1) (fun a => -Pi.single a.1 1) r

theorem unit_sum (q : A → ℤ) (l : List (Res low f)) :
    ∑ a, (l.map unit).sum a * q a = (l.map (Sum.elim q fun a => -q a.1)).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    rcases r with a | a <;> simp [unit, Pi.single_apply]

theorem unit_low (a : A) (l : List (Res low f)) :
    -(if h : low a < f a then ((l.count (Sum.inr ⟨a, h⟩) : ℕ) : ℤ) else 0) ≤ (l.map unit).sum a := by
  induction l with
  | nil => split_ifs <;> simp
  | cons r l ih =>
    simp only [List.map_cons, List.sum_cons, Pi.add_apply]
    rcases r with b | ⟨b, hb⟩
    · have : (0 : ℤ) ≤ unit (low := low) (f := f) (Sum.inl b) a := by
        simp only [unit, Sum.elim_inl, Pi.single_apply]; split_ifs <;> norm_num
      split_ifs at ih ⊢ with h
      · rw [List.count_cons_of_ne (by simp)]; linarith
      · linarith
    · by_cases e : a = b
      · subst e
        have : unit (low := low) (f := f) (Sum.inr ⟨a, hb⟩) a = -1 := by simp [unit]
        rw [this]
        simp only [hb, dite_true, List.count_cons_self] at ih ⊢
        push_cast; linarith
      · have : unit (low := low) (f := f) (Sum.inr ⟨b, hb⟩) a = 0 := by simp [unit, e]
        rw [this]
        split_ifs at ih ⊢ with h
        · rw [List.count_cons_of_ne (by simp [Ne.symm e])]; linarith
        · linarith

theorem conserved_iff : (∀ v, ∑ a with t a = v, f a = ∑ a with s a = v, f a) ↔
    ∀ v, ∑ a, f a * ((if t a = v then 1 else 0) - (if s a = v then 1 else 0)) = 0 := by
  refine forall_congr' fun v => ?_
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, sub_eq_zero]

/-- **An optimal integral circulation and its potentials.**  With costs `≥ 0` and one circulation above the lower bounds there is a
circulation `f` and integers `d` on the vertices such that `d (t a) ≤ d (s a) + ℓ a` for every arrow, with equality
where `f` exceeds the lower bound. -/
theorem optimum (ℓ : A → ℤ) (hℓ : ∀ a, 0 ≤ ℓ a) (h0 : ∀ a, 0 ≤ low a) (hf : ∃ f, IsCirculation s t low f) :
    ∃ f, IsCirculation s t low f ∧ ∃ d : N → ℤ, (∀ a, d (t a) ≤ d (s a) + ℓ a) ∧
      ∀ a, low a < f a → d (t a) = d (s a) + ℓ a := by
  have val : ∀ f, IsCirculation s t low f → 0 ≤ ∑ a, f a * ℓ a := fun f h =>
    Finset.sum_nonneg fun a _ => mul_nonneg ((h0 a).trans (h.low_le a)) (hℓ a)
  obtain ⟨f, hf, hm⟩ := WellFounded.has_min (measure fun f : A → ℤ => (∑ a, f a * ℓ a).toNat).wf
    {f | IsCirculation s t low f} hf
  have hf : IsCirculation s t low f := hf
  have key : ∀ l : List (Res low f), IsCycle (Sum.elim s fun a => t a.1) (Sum.elim t fun a => s a.1) l →
      0 ≤ cost (Sum.elim ℓ fun a => -ℓ a.1) l := by
    intro l ⟨_, hn, u, hw⟩
    by_contra! neg
    have hc : IsCirculation s t low (f + (l.map unit).sum) := by
      constructor
      · intro a
        have h1 := unit_low a l
        have h2 := hf.low_le a
        rw [Pi.add_apply]
        split_ifs at h1 with h
        · have : (l.count (Sum.inr ⟨a, h⟩) : ℤ) ≤ 1 := by exact_mod_cast List.nodup_iff_count_le_one.1 (List.Nodup.of_map _ hn) _
          linarith
        · linarith
      · rw [conserved_iff]
        intro v
        have h1 := conserved_iff.1 hf.conserved v
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, zero_add, unit_sum]
        have h2 := walk_sum (fun w => if w = v then (1 : ℤ) else 0) hw
        rw [sub_self] at h2
        refine Eq.trans ?_ h2
        congr 2
        funext r
        rcases r with a | a <;> by_cases h1 : t a = v <;> by_cases h2 : s a = v <;> simp [h1, h2]
    refine hm _ hc ?_
    have h1 := val _ hc
    have h2 := val _ hf
    change (∑ a, (f + (l.map unit).sum) a * ℓ a).toNat < (∑ a, f a * ℓ a).toNat
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, unit_sum] at h1 ⊢
    unfold cost at neg
    omega
  obtain ⟨d, hd⟩ := potentials _ key
  refine ⟨f, hf, d, fun a => hd (Sum.inl a), fun a ha => le_antisymm (hd (Sum.inl a)) ?_⟩
  have : d (s a) ≤ d (t a) + -ℓ a := hd (Sum.inr ⟨a, ha⟩)
  linarith

/-- **Strong duality** for the optimum: its cost is the sum of `low` times the reduced cost. -/
theorem slack {ℓ : A → ℤ} (hf : IsCirculation s t low f) {d : N → ℤ} (h : ∀ a, low a < f a → d (t a) = d (s a) + ℓ a) :
    ∑ a, f a * ℓ a = ∑ a, low a * (ℓ a + d (s a) - d (t a)) := by
  have h1 := hf.potential d
  have h2 : ∑ a, f a * ℓ a = ∑ a, f a * (ℓ a + d (s a) - d (t a)) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h1]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases (hf.low_le a).lt_or_eq with c | c
  · rw [h a c]; ring
  · rw [c]

/-! ### Decomposition -/

theorem pos_walk (hf : IsCirculation s t 0 f) (n : ℕ) : ∀ v, (∃ a, s a = v ∧ 0 < f a) →
    ∃ l w, IsWalk s t v l w ∧ l.length = n ∧ ∀ a ∈ l, 0 < f a := by
  induction n with
  | zero => intro v _; exact ⟨[], v, rfl, rfl, by simp⟩
  | succ n ih =>
    rintro v ⟨a, rfl, ha⟩
    have : 0 < ∑ b with s b = t a, f b := by
      rw [← hf.conserved]
      exact lt_of_lt_of_le ha (Finset.single_le_sum (f := f) (fun i _ => hf.low_le i) (by simp))
    obtain ⟨b, hb, hb'⟩ := Finset.exists_lt_of_sum_lt (s := {b | s b = t a}) (f := fun _ => (0 : ℤ)) (g := f) (by simpa using this)
    obtain ⟨l, w, h1, h2, h3⟩ := ih (t a) ⟨b, by simpa using hb, hb'⟩
    exact ⟨a :: l, w, ⟨rfl, h1⟩, by simp [h2], by simpa using ⟨ha, h3⟩⟩

/-- **Decomposition**: a circulation of integers `≥ 0` is a sum of simple cycles. -/
theorem decompose (n : ℕ) : ∀ f : A → ℤ, IsCirculation s t 0 f → ∑ a, f a ≤ n →
    ∃ L : List (List A), (∀ l ∈ L, IsCycle s t l) ∧ ∀ a, f a = ((L.map fun l => l.count a).sum : ℕ) := by
  induction n with
  | zero =>
    intro f hf h
    refine ⟨[], by simp, fun a => ?_⟩
    have := Finset.single_le_sum (f := f) (fun i _ => hf.low_le i) (Finset.mem_univ a)
    have h2 : 0 ≤ f a := hf.low_le a
    simp only [List.map_nil, List.sum_nil]
    push_cast at *; linarith
  | succ n ih =>
    intro f hf h
    by_cases hz : ∃ a, 0 < f a
    · obtain ⟨a, ha⟩ := hz
      obtain ⟨l, w, h1, h2, h3⟩ := pos_walk hf (Fintype.card N + 1) (s a) ⟨a, rfl, ha⟩
      obtain ⟨l₁, c, l₃, rfl, hc, -⟩ := cut h1 (long_not_nodup (by omega))
      obtain ⟨c0, hn, u, hw⟩ := hc
      have hn' := List.Nodup.of_map _ hn
      have cs : ∀ q : A → ℤ, ∑ b, (c.count b : ℤ) * q b = (c.map q).sum := by
        intro q
        rw [Finset.sum_list_map_count, ← Finset.sum_subset (Finset.subset_univ c.toFinset)]
        · simp
        · intro b _ hb
          rw [List.count_eq_zero_of_not_mem (by simpa using hb)]; simp
      have hf' : IsCirculation s t 0 (fun b => f b - (c.count b : ℤ)) := by
        constructor
        · intro b
          by_cases hb : b ∈ c
          · have := h3 b (by simp [hb])
            have k : (c.count b : ℤ) ≤ 1 := by exact_mod_cast List.nodup_iff_count_le_one.1 hn' b
            change 0 ≤ f b - _; linarith
          · rw [List.count_eq_zero_of_not_mem hb]; simpa using hf.low_le b
        · rw [conserved_iff]
          intro v
          have k1 := conserved_iff.1 hf.conserved v
          have k2 := walk_sum (fun w => if w = v then (1 : ℤ) else 0) hw
          rw [sub_self, ← cs] at k2
          simp only [sub_mul, Finset.sum_sub_distrib, k1, k2, sub_self]
      have : 1 ≤ ∑ b, (c.count b : ℤ) := by
        have := cs fun _ => 1
        simp only [mul_one] at this
        rw [this]
        have := List.length_pos_iff.2 c0
        simp; omega
      obtain ⟨L, k1, k2⟩ := ih _ hf' (by rw [Finset.sum_sub_distrib]; push_cast at h; linarith)
      refine ⟨c :: L, by simpa using ⟨⟨c0, hn, u, hw⟩, k1⟩, fun b => ?_⟩
      have := k2 b
      simp only [List.map_cons, List.sum_cons]
      push_cast at this ⊢; linarith
    · push Not at hz
      exact ⟨[], by simp, fun a => by simpa using le_antisymm (hz a) (hf.low_le a)⟩

end WindingNumber
