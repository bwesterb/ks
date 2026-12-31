import TwoHoles.Transversal

/-! # Eleven bases (052d, section 3) -/

open Classical TriangleRules OddHoles StarBases
open scoped InnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace TwoHoles
variable {V : Type} [Fintype V] {c : Fin 5 → V} {x : V → E}

/-! ### Local numbers at a pentagon that meets every odd hole -/

/-- **`eᵢ`**: 1 if `c i`, `c (i + 1)` lie in a base, else 0. -/
noncomputable def ee (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : ℕ := (cn G (c i) (c (i + 1))).card

lemma ee_le {G : SimpleGraph V} (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) : ee G c i ≤ 1 := cn_le h4 (hc.adj i).ne

lemma away_next {G : SimpleGraph V} (hc : Ring G c) (i : Fin 5) : away G (c (i + 1)) (c i) + ee G c i = r G (c (i + 1)) := by
  rw [r_eq (hc.adj i).symm, cn_comm]; rfl

lemma away_prev {G : SimpleGraph V} (hc : Ring G c) (i : Fin 5) : away G (c (i + 4)) (c i) + ee G c (i + 4) = r G (c (i + 4)) := by
  rw [r_eq (hc.edges i).2.2.2.2, ee, (ix i).2.2.2.2.2.2.2.2.2.2.2.2.1]

/-- The bases with the edges on both sides of `c i` are different. -/
lemma ee_two {G : SimpleGraph V} (h4 : NoFourCycle G) (hc : Ring G c) (i : Fin 5) : ee G c i + ee G c (i + 4) ≤ r G (c i) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hc.edges i
  have e := (ix i).2.2.2.2.2.2.2.2.2.2.2.2.1
  have l1 := ee_le h4 hc i
  have l2 := ee_le h4 hc (i + 4)
  have q1 := r_eq a1
  have q2 := r_eq a5.symm
  have e1 : ee G c i = (cn G (c i) (c (i + 1))).card := rfl
  have e2 : ee G c (i + 4) = (cn G (c i) (c (i + 4))).card := by unfold ee; rw [e, cn_comm]
  rcases Nat.eq_zero_or_pos (ee G c (i + 4)) with h | h
  · omega
  · -- the base with `c (i + 4)` does not contain `c (i + 1)`
    rw [e2] at h
    obtain ⟨w, hw⟩ := Finset.card_pos.1 h
    rw [mem_cn] at hw
    have : 1 ≤ away G (c i) (c (i + 1)) := away_pos.2 ⟨_, base_of a5.symm hw.1.symm hw.2.symm, by simp, fun hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      obtain ⟨n1, n2, n3, n4, n12, n13, n14, n23, n24, n34⟩ := ix_ne i
      rcases hm with hm | hm | hm
      · exact n1 (hc.inj hm).symm
      · exact n14 (hc.inj hm)
      · rw [← hm] at hw
        have := (hc.chord h4 (i + 1)).2
        rw [(ix i).2.2.1] at this
        exact this hw.2⟩
    omega

/-- The bound after (5): `κᵢ ≥ 2 + r - e` for both neighbours on the ring. -/
theorem kap_ge (hd : HolesDecide (orthGraph x)) (h : IsKS x) (hc : Ring (orthGraph x) c) (tr : Meets (orthGraph x) c) (i : Fin 5) :
    2 + away (orthGraph x) (c (i + 4)) (c i) ≤ kap (orthGraph x) c i ∧ 2 + away (orthGraph x) (c (i + 1)) (c i) ≤ kap (orthGraph x) c i := by
  have t0 := tt_nonneg (x := x) (c := c) i
  have t1 := (tt_lt h hc i).le
  have p := (three hd h hc tr (i + 4)).1
  have m := (three hd h hc tr (i + 1)).2.1
  rw [(ix i).2.2.2.2.2.2.2.2.2.2.2.2.1] at p
  rw [(ix i).2.2.2.1] at m
  have p' := Kp_le h hc i
  have m' := Km_le h hc i
  set F := (only (orthGraph x) c i).card
  set A := (thirds (orthGraph x) c i).card
  set A' := (thirds (orthGraph x) c (i + 4)).card
  set U := away (orthGraph x) (c (i + 1)) (c i)
  set U' := away (orthGraph x) (c (i + 4)) (c i)
  have hk : kap (orthGraph x) c i = U + U' + A + A' + F := rfl
  have b1 : (A : ℝ) * tt x c i ≤ A := mul_le_of_le_one_right (Nat.cast_nonneg _) t1
  have b2 : (A' : ℝ) * tt x c i ≤ A' := mul_le_of_le_one_right (Nat.cast_nonneg _) t1
  have b3 : (U : ℝ) * (1 - tt x c i) ≤ U := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
  have b4 : (U' : ℝ) * (1 - tt x c i) ≤ U' := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)
  have c1 : 1 < F + A' + A + U := by
    have : (1 : ℝ) < ((F + A' + A + U : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have c2 : 1 < F + A + A' + U' := by
    have : (1 : ℝ) < ((F + A + A' + U' : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  omega

/-! ### The arithmetic of section 3 -/

/-- Twelve times the bound for the two values at a ray; `p i`: the multiplicity (0, 1 or 2), `e i`: the edge `i`, `i + 1` lies in a base.  (The text has
only the multiplicities 1 and 2.) -/
def cap11 (p : Fin 5 → Fin 3) (e : Fin 5 → Bool) (i : Fin 5) : ℕ :=
  if p i = 0 then 61 else if p i = 1 then 49
  else if (p (i + 1) = 1 ∧ e i = false) ∨ (p (i + 4) = 1 ∧ e (i + 4) = false) ∨ (p (i + 1) = 0 ∧ p (i + 4) = 2) ∨ (p (i + 4) = 0 ∧ p (i + 1) = 2) then 48
  else if p (i + 1) = 0 ∨ p (i + 4) = 0 then 72
  else if p (i + 1) = 1 ∧ p (i + 4) = 1 then 96 else if p (i + 1) = 1 ∨ p (i + 4) = 1 then 72 else 54

lemma cap11_sum : ∀ p : Fin 5 → Fin 3, ∀ e : Fin 5 → Bool, (∀ i, p i = 2 ∨ p (i + 1) = 2) → (∀ i, p i = 1 → ¬(e i ∧ e (i + 4))) →
    ∑ i, cap11 p e i ≤ 303 := by
  decide +kernel

lemma poly {κ b κ' b' s : ℝ} (s0 : 0 ≤ s) (hk : κ ≤ κ') (hb : b' ≤ b) : (1 + s) * (κ - b * s) ≤ (1 + s) * (κ' - b' * s) :=
  mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)

/-- The multiplicity as a number below 3. -/
noncomputable def cl (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) : Fin 3 := if r G (c i) = 0 then 0 else if r G (c i) = 1 then 1 else 2

lemma cl_iff (G : SimpleGraph V) (c : Fin 5 → V) (i : Fin 5) :
    (cl G c i = 0 ↔ r G (c i) = 0) ∧ (cl G c i = 1 ↔ r G (c i) = 1) ∧ (cl G c i = 2 ↔ 2 ≤ r G (c i)) := by
  unfold cl; split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · refine ⟨by simp [h1], by simp [h2], by simp; omega⟩

/-- **Eleven bases.**  027c is not needed (rule 1 gives `κ ≤ 4` also for a ray in three or more bases), and a ray of the pentagon may lie in no base. -/
theorem no_transversal_eleven (hd : HolesDecide (orthGraph x)) (h : IsKS x) (h11 : (bases (orthGraph x)).card = 11)
    (hc : Ring (orthGraph x) c) : ¬Meets (orthGraph x) c := by
  intro tr
  have h4 := noFourCycle (ks_rays h)
  have big := seven hd h hc tr
  have small : ∑ i, (Kp x c i + Km x c i) ≤ ∑ i, (cap11 (cl (orthGraph x) c) (fun i => decide (ee (orthGraph x) c i = 1)) i : ℝ) / 12 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have e8 := eight h hc i
    have s0 := Real.sqrt_nonneg (tt x c i)
    have s1 := Real.sqrt_le_one.2 (tt_lt h hc i).le
    set s := √(tt x c i)
    have kk := (Nat.le_add_right _ _).trans (kap_le h4 hc i)
    have k1 := (Nat.le_add_right _ _).trans (kap_le h4 hc (i + 1))
    have k4 := (Nat.le_add_right _ _).trans (kap_le h4 hc (i + 4))
    have f : r (orthGraph x) (c i) ≤ 2 → k (orthGraph x) (c i) + r (orthGraph x) (c i) + 5 ≤ 11 := fun q => by rw [← h11]; exact five h q
    have f' := four h (c i)
    have g := kap_ge hd h hc tr i
    have g1 := (kap_ge hd h hc tr (i + 1)).1
    have g4 := (kap_ge hd h hc tr (i + 4)).2
    rw [(ix i).2.2.2.1] at g1
    rw [(ix i).2.2.2.2.2.2.2.2.2.2.2.2.1] at g4
    have a1 := away_next hc i
    have a4 := away_prev hc i
    have a1' := away_prev hc (i + 1)
    have a4' := away_next hc (i + 4)
    rw [(ix i).2.2.2.1] at a1'
    rw [(ix i).2.2.2.2.2.2.2.2.2.2.2.2.1] at a4'
    have l1 := ee_le h4 hc i
    have l4 := ee_le h4 hc (i + 4)
    have two := ee_two h4 hc i
    have q1 : ee (orthGraph x) c i = 0 → k (orthGraph x) (c i) + k (orthGraph x) (c (i + 1)) + 4 ≤ 11 := fun e => by
      rw [← h11]; exact pair h (hc.adj i) (Finset.card_eq_zero.1 e)
    have q4 : ee (orthGraph x) c (i + 4) = 0 → k (orthGraph x) (c (i + 4)) + k (orthGraph x) (c i) + 4 ≤ 11 := fun e => by
      rw [← h11]; refine pair h (hc.edges i).2.2.2.2 (Finset.card_eq_zero.1 ?_)
      unfold ee at e; rwa [(ix i).2.2.2.2.2.2.2.2.2.2.2.2.1] at e
    have ne1 := no_private_edge hd h hc tr i
    have ne4 := no_private_edge hd h hc tr (i + 4)
    rw [(ix i).2.2.2.2.2.2.2.2.2.2.2.2.1] at ne4
    have hb : bb (orthGraph x) c i = away (orthGraph x) (c (i + 1)) (c i) + away (orthGraph x) (c (i + 4)) (c i) := rfl
    rw [h11] at f'
    have f : r (orthGraph x) (c i) ≤ 1 ∨ k (orthGraph x) (c i) ≤ 4 := by omega
    refine e8.trans ?_
    unfold cap11
    simp only [(cl_iff _ c _).1, (cl_iff _ c _).2.1, (cl_iff _ c _).2.2, decide_eq_false_iff_not]
    have use : ∀ κ' b' : ℕ, kap (orthGraph x) c i ≤ κ' → b' ≤ bb (orthGraph x) c i →
        (1 + s) * (kap (orthGraph x) c i - bb (orthGraph x) c i * s) ≤ (1 + s) * ((κ' : ℝ) - (b' : ℝ) * s) := fun κ' b' h1 h2 =>
      poly s0 (by exact_mod_cast h1) (by exact_mod_cast h2)
    split_ifs with c0 c1 c2 c3 c4 c5
    · refine (use 5 4 ?_ ?_).trans (by push_cast; nlinarith [sq_nonneg (s - 1 / 8)])
      · have := q1 (by omega); omega
      · omega
    · refine (use 4 3 ?_ ?_).trans (by push_cast; nlinarith [sq_nonneg (s - 1 / 6)])
      · rcases Nat.eq_zero_or_pos (ee (orthGraph x) c i) with z | z
        · have := q1 z; omega
        · have := q4 (by omega); omega
      · omega
    · refine (use 3 1 ?_ ?_).trans (by push_cast; nlinarith [sq_nonneg (s - 1)])
      · rcases c2 with ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩ | ⟨u, v⟩
        · have := q1 (by omega); omega
        · have := q4 (by omega); omega
        · have := q1 (by omega); omega
        · have := q4 (by omega); omega
      · omega
    · refine (use 3 0 ?_ (by omega)).trans (by push_cast; nlinarith)
      rcases c3 with u | u
      · have := q1 (by omega); omega
      · have := q4 (by omega); omega
    · exact (use 4 0 (by omega) (by omega)).trans (by push_cast; nlinarith)
    · exact (use 4 1 (by omega) (by omega)).trans (by push_cast; nlinarith)
    · exact (use 4 2 (by omega) (by omega)).trans (by push_cast; nlinarith [sq_nonneg (s - 1 / 2)])
  have fin := cap11_sum (cl (orthGraph x) c) (fun i => decide (ee (orthGraph x) c i = 1))
    (fun i => by have := no_private_edge hd h hc tr i; simpa only [(cl_iff _ c _).2.2] using this)
    (fun i => by have := ee_two h4 hc i; simp only [(cl_iff _ c _).2.1, decide_eq_true_eq]; omega)
  rw [← Finset.sum_div] at small
  have : (∑ i, (cap11 (cl (orthGraph x) c) (fun i => decide (ee (orthGraph x) c i = 1)) i : ℝ)) ≤ 303 := by exact_mod_cast fin
  have h2 : 2.2 < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

end TwoHoles
