import SwitchCycles.Statement
import Mathlib.Tactic

/-! Walks and simple cycles. -/

namespace SwitchCycles

variable {N A : Type} {s t : A → N}

theorem walk_append {l l' : List A} : ∀ {u v : N}, IsWalk s t u (l ++ l') v ↔ ∃ w, IsWalk s t u l w ∧ IsWalk s t w l' v := by
  induction l with
  | nil => intro u v; simp [IsWalk]
  | cons a l ih => intro u v; simp only [List.cons_append, IsWalk, ih]; tauto

/-- A walk that starts twice from one vertex contains a simple cycle; the rest is a walk with the same ends. -/
theorem cut {l : List A} : ∀ {u v : N}, IsWalk s t u l v → ¬(l.map s).Nodup →
    ∃ l₁ l₂ l₃, l = l₁ ++ l₂ ++ l₃ ∧ IsCycle s t l₂ ∧ IsWalk s t u (l₁ ++ l₃) v := by
  induction l with
  | nil => intro u v _ h; simp at h
  | cons a l ih =>
    intro u v hw hn
    by_cases h' : (l.map s).Nodup
    · have h : s a ∈ l.map s := by
        by_contra h; exact hn (List.nodup_cons.2 ⟨h, h'⟩)
      obtain ⟨b, hb, e⟩ := List.mem_map.1 h
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb
      obtain ⟨w, h1, h2⟩ := (walk_append (l := a :: l₁) (l' := b :: l₂)).1 hw
      have e1 : s a = u := h1.1
      have e2 : s b = w := h2.1
      have : w = u := by rw [← e2, e, e1]
      subst this
      refine ⟨[], a :: l₁, b :: l₂, by simp, ⟨by simp, ?_, w, h1⟩, h2⟩
      rw [List.map_append, List.map_cons, List.nodup_append] at h'
      rw [List.map_cons, List.nodup_cons]
      exact ⟨fun q => h'.2.2 _ q (s b) List.mem_cons_self e.symm, h'.1⟩
    · obtain ⟨l₁, l₂, l₃, e, h1, h2⟩ := ih hw.2 h'
      exact ⟨a :: l₁, l₂, l₃, by simp [e], h1, hw.1, h2⟩

/-- A walk longer than the number of vertices contains a simple cycle. -/
theorem long_not_nodup [Fintype N] {l : List A} (h : Fintype.card N < l.length) : ¬(l.map s).Nodup := fun hn => by
  have := hn.length_le_card
  rw [List.length_map] at this; omega

/-- **Potentials**: if no simple cycle has negative cost, there are integers `d` with `d (t a) ≤ d (s a) + ℓ a`. -/
theorem potentials [Finite N] [Finite A] (ℓ : A → ℤ) (h : ∀ l, IsCycle s t l → 0 ≤ cost ℓ l) :
    ∃ d : N → ℤ, ∀ a, d (t a) ≤ d (s a) + ℓ a := by
  have := Fintype.ofFinite N
  have := Fintype.ofFinite A
  let C : ℤ := ∑ a, |ℓ a|
  have hC : ∀ a, -C ≤ ℓ a := fun a => by
    have := Finset.single_le_sum (f := fun a => |ℓ a|) (fun i _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := neg_abs_le (ℓ a)
    change -(∑ a, |ℓ a|) ≤ _; linarith
  have C0 : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  have low : ∀ l : List A, -(l.length * C) ≤ cost ℓ l := by
    intro l
    induction l with
    | nil => simp [cost]
    | cons a l ih =>
      have := hC a
      simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at *
      push_cast; linarith
  have bd : ∀ (n : ℕ) (l : List A) (u v : N), l.length ≤ n → IsWalk s t u l v → -(Fintype.card N * C) ≤ cost ℓ l := by
    intro n
    induction n with
    | zero =>
      intro l u v hl _
      rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)]
      simp only [cost, List.map_nil, List.sum_nil]
      have : 0 ≤ (Fintype.card N : ℤ) * C := by positivity
      linarith
    | succ n ih =>
      intro l u v hl hw
      by_cases hc : l.length ≤ Fintype.card N
      · refine le_trans ?_ (low l)
        have : (l.length : ℤ) * C ≤ Fintype.card N * C := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) C0
        linarith
      · obtain ⟨l₁, l₂, l₃, rfl, h1, h2⟩ := cut hw (long_not_nodup (not_le.1 hc))
        have p := List.length_pos_iff.2 h1.1
        have := ih (l₁ ++ l₃) u v (by simp only [List.length_append] at *; omega) h2
        have k := h l₂ h1
        simp only [cost, List.map_append, List.sum_append] at *
        linarith
  let S : N → Set ℤ := fun v => {c | ∃ u l, IsWalk s t u l v ∧ cost ℓ l = c}
  have ne : ∀ v, (S v).Nonempty := fun v => ⟨0, v, [], rfl, rfl⟩
  have bb : ∀ v, BddBelow (S v) := fun v => ⟨-(Fintype.card N * C), by
    rintro c ⟨u, l, hw, rfl⟩; exact bd _ l u v le_rfl hw⟩
  refine ⟨fun v => sInf (S v), fun a => ?_⟩
  obtain ⟨u, l, hw, e⟩ := Int.csInf_mem (ne (s a)) (bb (s a))
  refine csInf_le (bb (t a)) ⟨u, l ++ [a], walk_append.2 ⟨s a, hw, rfl, rfl⟩, ?_⟩
  simp only [cost, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at *
  rw [e]

/-- A telescoping sum along a walk. -/
theorem walk_sum (d : N → ℤ) {l : List A} : ∀ {u v : N}, IsWalk s t u l v → (l.map fun a => d (t a) - d (s a)).sum = d v - d u := by
  induction l with
  | nil => intro u v h; rw [show u = v from h]; simp
  | cons a l ih =>
    intro u v h
    rw [List.map_cons, List.sum_cons, ih h.2, h.1]; ring

theorem walk_shift {l : List A} : ∀ {u v : N}, IsWalk s t u l v → u :: l.map t = l.map s ++ [v] := by
  induction l with
  | nil => intro u v h; rw [show u = v from h]; rfl
  | cons a l ih => intro u v h; rw [List.map_cons, ih h.2, List.map_cons, h.1]; rfl

theorem walk_perm {l : List A} {u : N} (h : IsWalk s t u l u) : (l.map t).Perm (l.map s) := by
  have h1 := walk_shift h
  have h2 : (u :: l.map t).Perm (u :: l.map s) := by rw [h1]; exact List.perm_append_comm
  exact h2.cons_inv

end SwitchCycles
