import DoubleMisses.Graph

/-! # Which pairs of bases can fail together? (math-model 107zl): main theorems

READ THIS.  `cover`, `fifteen`, `single`, all from the certificate. -/

open scoped InnerProductSpace
open TriangleRules Finset RotatingSectors

namespace DoubleMisses

variable {V : Type} [Fintype V] {x : V → E} {u : V} {T : Finset (Finset V)}

theorem mem_miss {t S : Finset V} : t ∈ miss T S ↔ t ∈ T ∧ ∀ v ∈ t, v ∉ S := by classical simp [miss]

open Classical in
/-- **Each base is missed with probability at most `673/5000`**; here with a price `p` at every base. -/
theorem prices (C : Certificate) (hx : BowTies.IsRays x) (hT : ∀ t ∈ T, IsB x t) (p : Finset V → ℝ) (p0 : ∀ t, 0 ≤ p t) (c : ℝ) (h : ∀ S, Coh x u S → c ≤ ∑ t ∈ miss T S, p t) : c ≤ 673 / 5000 * ∑ t ∈ T, p t := by
  obtain ⟨μ, m0, m1, mc, ml⟩ := C V x hx u
  have one : ∀ t ∈ T, ∑ S with t ∈ miss T S, μ S ≤ 673 / 5000 := fun t ht => by
    have hit : ∀ S, μ S * (if t ∈ miss T S then 1 else 0) + ∑ v ∈ t, μ S * (if v ∈ S then 1 else 0) ≤ μ S := fun S => by
      by_cases z : μ S = 0
      · simp [z]
      have co := mc S z
      rw [← mul_sum, ← mul_add]
      refine mul_le_of_le_one_right (m0 S) ?_
      rw [← sum_filter, show (∑ a ∈ t with a ∈ S, (1 : ℝ)) = #{v ∈ t | v ∈ S} by simp]
      have c1 : #{v ∈ t | v ∈ S} ≤ 1 := card_le_one.2 fun a ha b hb => by
        by_contra n
        have := co.pos a (mem_filter.1 ha).2 b (mem_filter.1 hb).2
        rw [(hT t ht).2 a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 n, mul_zero] at this; exact lt_irrefl _ this
      have c1' : (#{v ∈ t | v ∈ S} : ℝ) ≤ 1 := by exact_mod_cast c1
      split_ifs with k
      · have : #{v ∈ t | v ∈ S} = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => (mem_miss.1 k).2 v hv)
        rw [this]; norm_num
      · linarith
    have s := sum_le_sum fun S (_ : S ∈ univ) => hit S
    rw [sum_add_distrib, m1, sum_comm] at s
    have e1 : ∑ S, μ S * (if t ∈ miss T S then 1 else 0) = ∑ S with t ∈ miss T S, μ S := by rw [sum_filter]; exact sum_congr rfl fun S _ => by split_ifs <;> simp
    have e2 : ∀ v, ∑ S, μ S * (if v ∈ S then 1 else 0) = ∑ S with v ∈ S, μ S := fun v => by rw [sum_filter]; exact sum_congr rfl fun S _ => by split_ifs <;> simp
    have l : 4327 / 5000 * ∑ v ∈ t, proj (x u) (x v) ≤ ∑ v ∈ t, ∑ S, μ S * (if v ∈ S then 1 else 0) := by rw [mul_sum]; exact sum_le_sum fun v _ => by rw [e2]; exact ml v
    rw [proj_base (hx.1 u) hx.1 (hT t ht)] at l
    rw [e1] at s; linarith
  calc c = ∑ S, μ S * c := by rw [← sum_mul, m1, one_mul]
    _ ≤ ∑ S, μ S * ∑ t ∈ miss T S, p t := sum_le_sum fun S _ => by
      by_cases z : μ S = 0
      · simp [z]
      · exact mul_le_mul_of_nonneg_left (h S (mc S z)) (m0 S)
    _ = ∑ t ∈ T, p t * ∑ S with t ∈ miss T S, μ S := by
      have : ∀ S, μ S * ∑ t ∈ miss T S, p t = ∑ t ∈ T, p t * (if t ∈ miss T S then μ S else 0) := fun S => by
        rw [mul_sum, show miss T S = T.filter (fun t => t ∈ miss T S) by ext t; rw [mem_filter]; exact ⟨fun k => ⟨(mem_miss.1 k).1, k⟩, fun k => k.2⟩, sum_filter]
        exact sum_congr rfl fun t ht => by
          have : t ∈ T.filter (fun t => t ∈ miss T S) ↔ t ∈ miss T S := by rw [mem_filter]; exact ⟨fun k => k.2, fun k => ⟨ht, k⟩⟩
          simp only [this]; split_ifs <;> ring
      rw [sum_congr rfl fun S _ => this S, sum_comm]
      exact sum_congr rfl fun t _ => by rw [← mul_sum, sum_filter]
    _ ≤ ∑ t ∈ T, p t * (673 / 5000) := sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (one t ht) (p0 t)
    _ = _ := by rw [← sum_mul, mul_comm]

theorem Pair.symm {B C : Finset V} (h : Pair x u T B C) : Pair x u T C B := ⟨h.1.symm, h.2.imp fun _ q => ⟨q.1, fun t => (q.2 t).trans or_comm⟩⟩

theorem Pair.mem {B C : Finset V} (h : Pair x u T B C) : B ∈ T ∧ C ∈ T := by
  obtain ⟨-, S, -, q⟩ := h
  exact ⟨(mem_miss.1 ((q B).2 (Or.inl rfl))).1, (mem_miss.1 ((q C).2 (Or.inr rfl))).1⟩

/-- **The theorem.** -/
theorem cover (C : Certificate) : Cover := by
  classical
  intro V _ x hx u T hT two
  let N : Finset (Finset V) → Finset (Finset V) := fun U => {z | ∃ a ∈ U, Pair x u T a z}
  have hN : ∀ U z, z ∈ N U ↔ ∃ a ∈ U, Pair x u T a z := fun U z => by simp [N]
  have NT : ∀ U, N U ⊆ T := fun U z hz => by obtain ⟨a, -, q⟩ := (hN U z).1 hz; exact q.mem.2
  have hall : ∀ U ⊆ T, 45 + #U ≤ #(N U) + 3 * #T := fun U UT => by
    let p : Finset V → ℝ := fun t => 1 + (1 + (if t ∈ N U then 1 else 0) - (if t ∈ U then 1 else 0)) / 2
    have q0 : ∀ t, 0 ≤ (1 + (if t ∈ N U then (1 : ℝ) else 0) - (if t ∈ U then 1 else 0)) / 2 := fun t => by split_ifs <;> norm_num
    have := prices (u := u) C hx (fun t ht => (hT t ht).1) p (fun t => by have := q0 t; simp only [p]; linarith) 3 fun S co => by
      have t2 := two S co
      have big : (#(miss T S) : ℝ) ≤ ∑ t ∈ miss T S, p t := by
        rw [card_eq_sum_ones]; push_cast; exact sum_le_sum fun t _ => by have := q0 t; simp only [p]; linarith
      rcases Nat.lt_or_ge 2 #(miss T S) with k | k
      · have : (3 : ℝ) ≤ #(miss T S) := by exact_mod_cast k
        linarith
      · obtain ⟨B, D, BD, e⟩ := card_eq_two.1 (le_antisymm k t2)
        have P : Pair x u T B D := ⟨BD, S, co, fun t => by rw [e]; simp⟩
        rw [e, sum_pair BD]
        have h1 : B ∈ U → D ∈ N U := fun h => (hN U D).2 ⟨B, h, P⟩
        have h2 : D ∈ U → B ∈ N U := fun h => (hN U B).2 ⟨D, h, P.symm⟩
        simp only [p]
        by_cases a : B ∈ U <;> by_cases b : D ∈ U
        · simp only [a, b, h1 a, h2 b, if_true]; norm_num
        · simp only [a, b, h1 a, if_true, if_false]; split_ifs <;> norm_num
        · simp only [a, b, h2 b, if_true, if_false]; split_ifs <;> norm_num
        · simp only [a, b, if_false]; split_ifs <;> norm_num
    have s : ∑ t ∈ T, p t = (3 * #T + #(N U) - #U) / 2 := by
      simp only [p]
      rw [sum_add_distrib, ← sum_div, sum_sub_distrib, sum_add_distrib, sum_ite_mem, sum_ite_mem, inter_eq_right.2 (NT U), inter_eq_right.2 UT]
      simp only [sum_const, nsmul_eq_mul, mul_one]; ring
    rw [s] at this
    have r : (44 : ℝ) + #U < #(N U) + 3 * #T := by linarith
    have : 44 + #U < #(N U) + 3 * #T := by exact_mod_cast r
    omega
  have t15 : 15 ≤ #T := by
    have := hall ∅ (empty_subset _)
    have e : N ∅ = ∅ := by ext z; rw [hN]; simp
    rw [e, card_empty] at this; omega
  refine ⟨t15, ?_⟩
  obtain ⟨U, UT, cU, co⟩ := cover_of_hall (R := Pair x u T) (fun _ _ h => h.symm) (fun _ h => h.1 rfl) T (fun _ _ h => h.mem) (3 * #T - 45) N hN fun U UT => by have := hall U UT; omega
  exact ⟨U, UT, by omega, co⟩

/-- **Fifteen bases.** -/
theorem fifteen (C : Certificate) : Fifteen := by
  classical
  intro V _ x hx u T hT two t15
  obtain ⟨-, U, UT, cU, σ, hσ⟩ := cover C V x hx u T hT two
  have e : U = T := eq_of_subset_of_card_le UT (by omega)
  subst e
  refine ⟨⟨σ, hσ, ?_⟩, ?_⟩
  · -- otherwise `σ` is an involution without fixed points on fifteen elements
    by_contra no
    push Not at no
    have p2 : ∀ B ∈ U, σ (σ B) = B := fun B hB => by
      have h := (hσ B hB).2.2
      have k : Function.minimalPeriod σ B = 2 := by
        rcases h with h | h
        · exact h
        · have := no B hB h
          have n1 : Function.minimalPeriod σ B ≠ 1 := fun q => (hσ B hB).2.1.1 (Function.minimalPeriod_eq_one_iff_isFixedPt.1 q).symm
          obtain ⟨m, hm⟩ := h; omega
      have := Function.isPeriodicPt_minimalPeriod σ B; rw [k] at this; exact this
    have ev : ∑ B ∈ U, (1 : ZMod 2) = 0 := sum_involution (fun B _ => σ B) (fun _ _ => by decide) (fun B hB _ k => (hσ B hB).2.1.1 k.symm) (fun B hB => (hσ B hB).1) p2
    rw [sum_const, t15] at ev; exact absurd ev (by decide)
  · have w : ∀ B, ∃ S, B ∈ U → Coh x u S ∧ ∀ t, t ∈ miss U S ↔ t = B ∨ t = σ B := fun B => by
      by_cases h : B ∈ U
      · obtain ⟨S, q⟩ := (hσ B h).2.1.2; exact ⟨S, fun _ => q⟩
      · exact ⟨∅, fun k => absurd k h⟩
    choose W hW using w
    have sm : ∀ Q : Finset V → Prop, ∑ S with Q S, (#{B ∈ U | W B = S} : ℝ) / 15 = #{B ∈ U | Q (W B)} / 15 := fun Q => by
      rw [← sum_div]; congr 1
      have := card_eq_sum_card_fiberwise (s := {B ∈ U | Q (W B)}) (t := univ.filter Q) (f := W) fun B hB => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hB).2⟩)
      rw [this]; push_cast
      refine sum_congr rfl fun S hS => ?_
      congr 2; ext B; simp only [mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ (mem_filter.1 hS).2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    refine ⟨fun S => #{B ∈ U | W B = S} / 15, fun S => by positivity, ?_, fun S hS => ?_, fun B hB => ?_⟩
    · have := sm fun _ => True
      simp only [filter_true] at this; rw [this, t15]; norm_num
    · have : #{B ∈ U | W B = S} ≠ 0 := fun k => hS (by simp [k])
      obtain ⟨B, hB⟩ := card_pos.1 (Nat.pos_of_ne_zero this)
      obtain ⟨h1, rfl⟩ := mem_filter.1 hB
      refine ⟨(hW B h1).1, ?_⟩
      have : miss U (W B) = {B, σ B} := by ext t; rw [(hW B h1).2]; simp
      rw [this, card_pair (hσ B h1).2.1.1]
    · refine Eq.trans (sum_congr (by ext; simp) fun _ _ => by dsimp only) ((sm fun S => B ∈ miss U S).trans ?_)
      obtain ⟨D, hD, e⟩ : ∃ D ∈ U, σ D = B := by
        have im : U.image σ = U := eq_of_subset_of_card_le (fun z hz => by obtain ⟨w, hw, rfl⟩ := mem_image.1 hz; exact (hσ w hw).1) (card_image_of_injective _ σ.injective).ge
        exact mem_image.1 (by rw [im]; exact hB : B ∈ U.image σ)
      have : ({A ∈ U | B ∈ miss U (W A)} : Finset _) = {B, D} := by
        ext A; rw [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          rcases ((hW A h1).2 B).1 h2 with k | k
          · exact Or.inl k.symm
          · exact Or.inr (σ.injective (k.symm.trans e.symm))
        · rintro (k | k)
          · rw [k]; exact ⟨hB, ((hW B hB).2 B).2 (Or.inl rfl)⟩
          · rw [k]; exact ⟨hD, ((hW D hD).2 B).2 (Or.inr e.symm)⟩
      have c2 : #({A ∈ U | B ∈ miss U (W A)}) = 2 := by rw [this, card_pair fun k => (hσ D hD).2.1.1 (k.symm.trans e.symm)]
      exact (congrArg (fun n : ℕ => (n : ℝ) / 15) (Eq.trans (by congr!) c2)).trans (by norm_num)

/-- **One miss.** -/
theorem single (C : Certificate) : Single := by
  classical
  intro V _ x hx u T hT one
  let Q : Finset (Finset V) := {B ∈ T | ∃ S, Coh x u S ∧ miss T S = {B}}
  refine ⟨Q, filter_subset _ _, ?_, fun B hB => (mem_filter.1 hB).2⟩
  have := prices (u := u) C hx (fun t ht => (hT t ht).1) (fun t => 1 + if t ∈ Q then 1 else 0) (fun t => by split_ifs <;> norm_num) 2 fun S co => by
    have t1 := one S co
    rcases Nat.lt_or_ge 1 #(miss T S) with k | k
    · have h : (2 : ℝ) ≤ #(miss T S) := by exact_mod_cast k
      refine h.trans ?_
      rw [card_eq_sum_ones]; push_cast; exact sum_le_sum fun t _ => by split_ifs <;> norm_num
    · obtain ⟨B, e⟩ := card_eq_one.1 (le_antisymm k t1)
      have hB : B ∈ Q := mem_filter.2 ⟨(mem_miss.1 (e ▸ mem_singleton_self B : B ∈ miss T S)).1, S, co, e⟩
      rw [e, sum_singleton, ite_eq_left hB]; norm_num
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 (filter_subset _ _)] at this
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  have r : (14 : ℝ) < #Q + #T := by linarith
  have : 14 < #Q + #T := by exact_mod_cast r
  omega

end DoubleMisses
