import SeventyFive.Main
import NoFourfold.Main
import DenseStarts.Statement
import DenseStarts.Core

/-!
# The table of 034g §1
-/

open Classical Finset TriangleRules SeventyTwo
open SevenStarts SixStarts NoFourfold
namespace DenseStarts

variable {V : Type} [Fintype V] {x : V → E}

theorem Rays.square (h : Rays x) : NoSquare (orthGraph x) := noSquare ⟨h.ne_zero, h.not_parallel⟩

theorem sub_rays (h : Rays x) (A : Finset V) : Rays fun v : A => x v :=
  ⟨fun v => h.ne_zero v, fun v w e => h.not_parallel v w fun e' => e (Subtype.ext e')⟩

theorem sub_deg (A : Finset V) (v : A) : deg (fun v : A => x v) v = dg (orthGraph x) A v := by
  unfold deg dg
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun w _ => w.1) (fun w hw => ?_) (fun _ _ _ _ => Subtype.ext) fun w hw => ?_
  · rw [SimpleGraph.mem_neighborFinset] at hw
    exact mem_filter.2 ⟨w.2, fun e => hw.1 (Subtype.ext e), hw.2⟩
  · rw [mem_filter] at hw
    exact ⟨⟨w, hw.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).2 ⟨fun e => hw.2.1 (congrArg Subtype.val e), hw.2.2⟩, rfl⟩

theorem sub_angles (A : Finset V) : pairs (orthGraph x) A A = 2 * angles fun v : A => x v := by
  rw [← sum_deg, pairs_dg, ← sum_coe_sort]
  exact sum_congr rfl fun v _ => (sub_deg A v).symm

theorem wt_ge (d : ℕ) (h : 3 ≤ d) : 12 * (5 - (d : ℤ)) ≤ SeventyFive.wt d := by
  unfold SeventyFive.wt
  rcases (by omega : d = 3 ∨ d = 4 ∨ 5 ≤ d) with rfl | rfl | h5
  · norm_num
  · norm_num
  · have h' : (5 : ℤ) ≤ d := by exact_mod_cast h5
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; nlinarith

/-- **The formula of 034g §1**: `312 m ≤ 11 j² + 469 j - 250` for `j ≥ 10` rays. -/
theorem formula (h : Rays x) : ∀ k, ∀ A : Finset V, A.card = k + 10 →
    (156 * pairs (orthGraph x) A A : ℤ) ≤ 11 * ((k : ℤ) + 10) ^ 2 + 469 * (k + 10) - 250 := by
  intro k
  induction k with
  | zero =>
    intro A hA
    have := le_ff (Rays.square h) (W := A) (by omega)
    rw [hA] at this
    have : (pairs (orthGraph x) A A : ℤ) ≤ 32 := by exact_mod_cast this
    push_cast; linarith
  | succ k ih =>
    intro A hA
    by_cases h3 : ∀ v ∈ A, 3 ≤ dg (orthGraph x) A v
    · have ne : Nonempty A := by
        obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < A.card); exact ⟨⟨v, hv⟩⟩
      have w := SeventyFive.weightedBound A (fun v : A => x v) (sub_rays h A) fun v => by
        rw [sub_deg]; exact h3 v v.2
      have e1 : ∑ v : A, (12 * (5 - (deg (fun v : A => x v) v : ℤ))) ≤ ∑ v : A, SeventyFive.wt (deg (fun v : A => x v) v) :=
        sum_le_sum fun v _ => wt_ge _ (by rw [sub_deg]; exact h3 v v.2)
      have e2 : (∑ v : A, (deg (fun v : A => x v) v : ℤ)) = 2 * angles fun v : A => x v := by exact_mod_cast sum_deg
      have e3 : (pairs (orthGraph x) A A : ℤ) = 2 * angles fun v : A => x v := by exact_mod_cast sub_angles A
      rw [← mul_sum, sum_sub_distrib, e2, sum_const, card_univ, Fintype.card_coe, hA] at e1
      rw [Fintype.card_coe, hA] at w
      rw [e3]
      rw [nsmul_eq_mul] at e1
      push_cast at w e1 ⊢; linarith
    · push Not at h3
      obtain ⟨v, hv, hd⟩ := h3
      obtain ⟨p1, p2⟩ := pairs_erase (G := orthGraph x) hv
      have := ih (A.erase v) (by rw [card_erase_of_mem hv]; omega)
      have hd' : (pairs (orthGraph x) A A : ℤ) ≤ pairs (orthGraph x) (A.erase v) (A.erase v) + 4 := by
        exact_mod_cast (by omega : pairs (orthGraph x) A A ≤ pairs (orthGraph x) (A.erase v) (A.erase v) + 4)
      have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
      push_cast; nlinarith

/-- **The bounds `U(j)` by hand.** -/
theorem hand_bound (h : Rays x) (A : Finset V) : pairs (orthGraph x) A A ≤ 2 * Uhand A.card := by
  by_cases h9 : A.card ≤ 9
  · have := le_ff (Rays.square h) (W := A) (by omega)
    rw [Uhand, if_pos h9]
    generalize A.card = c at *
    interval_cases c <;> exact this
  · obtain ⟨k, hk⟩ : ∃ k, A.card = k + 10 := ⟨A.card - 10, by omega⟩
    have := formula h k A hk
    obtain ⟨m, hm⟩ := pairs_two (G := orthGraph x) A
    rw [Uhand, if_neg h9, hk, hm]
    rw [hm] at this
    have c : 312 * m + 250 ≤ 11 * (k + 10) ^ 2 + 469 * (k + 10) := by
      have : (312 * m + 250 : ℤ) ≤ 11 * ((k : ℤ) + 10) ^ 2 + 469 * (k + 10) := by push_cast at this; linarith
      exact_mod_cast this
    have : m ≤ (11 * (k + 10) ^ 2 + 469 * (k + 10) - 250) / 312 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; omega
    omega

/-- **The bounds with 104f.** -/
theorem dense_bound (M : Values104f) (h : Rays x) (A : Finset V) : pairs (orthGraph x) A A ≤ 2 * Udense A.card := by
  by_cases hc : 10 ≤ A.card ∧ A.card ≤ 18
  · rw [Udense, if_pos hc]
    by_cases h12 : A.card ≤ 12
    · have := le_ff (Rays.square h) (W := A) h12
      obtain ⟨h10, -⟩ := hc
      generalize A.card = c at *
      interval_cases c <;> exact this
    · rw [sub_angles]
      have := M A.card (by omega) hc.2 A (fun v : A => x v) (sub_rays h A) (Fintype.card_coe A)
      omega
  · rw [Udense, if_neg hc]; exact hand_bound h A

theorem dense {U : ℕ → ℕ} {n m : ℕ} (h : Rays x) (hU : ∀ A : Finset V, pairs (orthGraph x) A A ≤ 2 * U A.card)
    (hn : Fintype.card V = n) (h3 : ∀ v, 3 ≤ deg x v) (hm : m ≤ angles x) : Dense (orthGraph x) U n m := by
  have e : ∀ v, dg (orthGraph x) univ v = deg x v := fun v => by
    unfold dg deg; rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp
  refine ⟨Rays.square h, hn, hU, ?_, fun v => by rw [e]; exact h3 v⟩
  rw [pairs_dg, sum_congr rfl fun v _ => e v, sum_deg]; omega

/-- **The graph theorem**, with the choice: a start outside a closed set that gives everything; if some vertex
outside has no neighbour in the closed set, the start is such a vertex; otherwise every start will do. -/
theorem start {G : SimpleGraph V} {U : ℕ → ℕ} {n m s0 h : ℕ} (D : Dense G U n m) (R : RowOK U n m s0 h) {S : Finset V}
    (hS : Closed G S) (h0 : s0 ≤ S.card) :
    (∃ v ∈ far G S, cl G (insert v S : Set V) = univ) ∨ ∀ v ∉ S, cl G (insert v S : Set V) = univ := by
  rcases (far G S).eq_empty_or_nonempty with hK | hK
  · exact Or.inr fun v hv => no_far D R hS h0 hK hv
  · exact Or.inl (some_far D R hS h0 hK)

theorem row {U : ℕ → ℕ} {n m s0 h : ℕ} (R : RowOK U n m s0 h)
    (hU : ∀ {V : Type} [Fintype V] {x : V → E}, Rays x → ∀ A : Finset V, pairs (orthGraph x) A A ≤ 2 * U A.card) :
    Row n m s0 h := by
  intro V _ x hx hn h3 hm
  have D := dense hx (hU hx) hn h3 hm
  have up : ∀ D : Finset V, D ⊆ cl (orthGraph x) (D : Set V) := fun D v hv => mem_cl.2 (.known hv)
  refine ⟨fun A hA => ?_, fun A hA => ?_⟩
  · have hc := hA.trans (card_le_card (up A))
    have key : ∀ v, cl (orthGraph x) (insert v (cl (orthGraph x) (A : Set V)) : Set V) = univ → Fills x (insert v A) := by
      intro v hv w
      have : Built (orthGraph x) (insert v (cl (orthGraph x) (A : Set V)) : Set V) w := mem_cl.1 (hv ▸ mem_univ w)
      refine Built.mono (fun u hu => ?_) this
      rcases hu with rfl | hu
      · exact .known (by simp)
      · exact Built.mono (fun z hz => .known (by rw [coe_insert]; exact Or.inr hz)) (mem_cl.1 hu)
    rcases start D R (closed_cl _) hc with ⟨v, -, hv⟩ | hall
    · exact ⟨v, key v hv⟩
    · by_cases hp : ∃ v, v ∉ cl (orthGraph x) (A : Set V)
      · obtain ⟨v, hv⟩ := hp; exact ⟨v, key v (hall v hv)⟩
      · push Not at hp
        obtain ⟨v, -⟩ := card_pos.1 (by have := R.start; omega : 0 < A.card)
        exact ⟨v, fun w => Built.mono (fun z hz => .known (by rw [coe_insert]; exact Or.inr hz)) (mem_cl.1 (hp w))⟩
  · intro w
    by_contra hw
    have := closed_le D R (closed_cl (A : Set V)) (by
      have := card_le_card (up A)
      have h1 := R.le
      omega) fun e => hw (mem_cl.1 (e ▸ mem_univ w))
    have := card_le_card (up A); omega

/-- **034g §1, by hand** (no hypothesis). -/
theorem handRows : HandRows :=
  ⟨row hand1 hand_bound, row hand2 hand_bound, row hand3 hand_bound, row hand4 hand_bound⟩

/-- **034g §1, with the values of 104f.** -/
theorem denseRows (M : Values104f) : DenseRows :=
  ⟨row dense1 (dense_bound M), row dense2 (dense_bound M), row dense3 (dense_bound M), row dense4 (dense_bound M)⟩

end DenseStarts
