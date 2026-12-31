import EightMargin.SignComplete
import NineRequired.SignSound

/-!
# From rays to signs (027d, "Sign exclusions with tilted pair planes")

`SignModel`: pairs `p i 0, p i 1` and full triples `g j 0, g j 1, g j 2` of unit vectors, all on different lines.  Every two contexts
have a right angle between them, except the pairs of pairs excluded by `C`, which have none.  Condition 1 of 027c is a hypothesis
here (`plus_…`): among the products of a ray with the rays of another context one is positive.  Condition 3 is not used.
-/

open scoped InnerProductSpace
open TriangleRules
open NineRequired (sg sg_lt sg_zero sg_one sg_two sg_mul bal_sum expand ds ds_comm ds_lt ds_zero rcd rcd_lt dgt_rcd dgt bal orD orD cd cd_0 cd_1 cd_2
  row33 col33 full33 full23 T33_complete L23_complete L23 r0 r1 slot colm ent TRm TZm rowOK TR_complete TZ_complete third)

set_option linter.unusedSimpArgs false

namespace EightMargin

structure SignModel {V : Type} (y : V → E) (b f : ℕ) (p : ℕ → ℕ → V) (g : Fin f → ℕ → V) (C : ℕ → ℕ → Prop) : Prop where
  rays : BowTies.IsRays y
  unit : ∀ a, ‖y a‖ = 1
  p_orth : ∀ i < b, ⟪y (p i 0), y (p i 1)⟫_ℝ = 0
  g_orth : ∀ j, ∀ s < 3, ∀ t < 3, s ≠ t → ⟪y (g j s), y (g j t)⟫_ℝ = 0
  p_ne : ∀ i < b, ∀ s < 2, ∀ i' < b, ∀ s' < 2, p i s = p i' s' → i = i' ∧ s = s'
  g_ne : ∀ j, ∀ s < 3, ∀ j', ∀ s' < 3, g j s = g j' s' → j = j' ∧ s = s'
  pg_ne : ∀ i < b, ∀ s < 2, ∀ j, ∀ t < 3, p i s ≠ g j t
  pg_con : ∀ i < b, ∀ j, ∃ s < 2, ∃ t < 3, ⟪y (p i s), y (g j t)⟫_ℝ = 0
  gg_con : ∀ j k, j ≠ k → ∃ s < 3, ∃ t < 3, ⟪y (g j s), y (g k t)⟫_ℝ = 0
  pp_con : ∀ i < b, ∀ j < b, i ≠ j → C i j → ∃ s < 2, ∃ t < 2, ⟪y (p i s), y (p j t)⟫_ℝ = 0
  pp_non : ∀ i < b, ∀ j < b, i ≠ j → ¬C i j → ∀ s < 2, ∀ t < 2, ⟪y (p i s), y (p j t)⟫_ℝ ≠ 0
  plus_pp : ∀ i < b, ∀ j < b, i ≠ j → ∀ t < 2, ∃ s < 2, 0 < ⟪y (p i s), y (p j t)⟫_ℝ
  plus_pg : ∀ i < b, ∀ j, ∀ t < 3, ∃ s < 2, 0 < ⟪y (p i s), y (g j t)⟫_ℝ
  plus_gp : ∀ i < b, ∀ s < 2, ∀ j, ∃ t < 3, 0 < ⟪y (p i s), y (g j t)⟫_ℝ
  plus_gg : ∀ j k, j ≠ k → ∀ s < 3, ∃ t < 3, 0 < ⟪y (g j s), y (g k t)⟫_ℝ

variable {V : Type} {y : V → E} {b f : ℕ} {p : ℕ → ℕ → V} {g : Fin f → ℕ → V} {C : ℕ → ℕ → Prop}

namespace SignModel
variable (M : SignModel y b f p g C)
include M

theorem no_ring {a c e d : V} (ac : a ≠ e) (bd : c ≠ d) (h1 : ⟪y a, y c⟫_ℝ = 0) (h2 : ⟪y c, y e⟫_ℝ = 0) (h3 : ⟪y e, y d⟫_ℝ = 0)
    (h4 : ⟪y d, y a⟫_ℝ = 0) : False := BowTies.no_ring_of_four M.rays ac bd h1 h2 h3 h4

theorem p_orth' {i s t : ℕ} (hi : i < b) (hs : s < 2) (ht : t < 2) (hst : s ≠ t) : ⟪y (p i s), y (p i t)⟫_ℝ = 0 := by
  have := M.p_orth i hi
  have : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · assumption
  · rw [real_inner_comm]; assumption

theorem bal_g (j : Fin f) (a c : V) : bal (ds y a c) (orD (rcd y (g j) a) (rcd y (g j) c)) = true := by
  have h := expand (M.unit (g j 0)) (M.unit (g j 1)) (M.unit (g j 2)) (M.g_orth j 0 (by norm_num) 1 (by norm_num) (by norm_num))
    (M.g_orth j 0 (by norm_num) 2 (by norm_num) (by norm_num)) (M.g_orth j 1 (by norm_num) 2 (by norm_num) (by norm_num)) (y a) (y c)
  have := bal_sum h
  rw [sg_mul, sg_mul, sg_mul] at this
  unfold orD rcd
  rw [cd_0 (ds_lt _ _), cd_0 (ds_lt _ _), cd_1 (ds_lt _ _) (ds_lt _ _), cd_1 (ds_lt _ _) (ds_lt _ _), cd_2 (ds_lt _ _) (ds_lt _ _),
    cd_2 (ds_lt _ _) (ds_lt _ _)]
  exact this

/-- A ray outside a full triple is orthogonal to at most one of its rays. -/
theorem uniq_g {j : Fin f} {a : V} (ha : ∀ t < 3, a ≠ g j t) {s t : ℕ} (hs : s < 3) (ht : t < 3) (h1 : ⟪y a, y (g j s)⟫_ℝ = 0)
    (h2 : ⟪y a, y (g j t)⟫_ℝ = 0) : s = t := by
  by_contra hst
  obtain ⟨r, hr, h3, h4⟩ := third hs ht hst
  exact M.no_ring (ha r hr) (fun h => hst (M.g_ne j s hs j t ht h).2) h1 (M.g_orth j s hs r hr (Ne.symm h3))
    (M.g_orth j r hr t ht h4) (by rw [real_inner_comm]; exact h2)

/-- A pair and a full triple have only one right angle between them. -/
theorem uniq_pg {i : ℕ} (hi : i < b) (j : Fin f) {s t s' t' : ℕ} (hs : s < 2) (ht : t < 3) (hs' : s' < 2)
    (ht' : t' < 3) (h : ⟪y (p i s), y (g j t)⟫_ℝ = 0) (h' : ⟪y (p i s'), y (g j t')⟫_ℝ = 0) : s = s' ∧ t = t' := by
  by_cases h1 : s = s'
  · subst h1; exact ⟨rfl, M.uniq_g (M.pg_ne i hi s hs j) ht ht' h h'⟩
  · by_cases h2 : t = t'
    · subst h2
      obtain ⟨r, hr, h3⟩ := M.plus_pg i hi j t ht
      have : r = s ∨ r = s' := by omega
      rcases this with rfl | rfl <;> linarith
    · exact (M.no_ring (a := p i s) (c := g j t) (e := g j t') (d := p i s') (M.pg_ne i hi s hs j t' ht')
        (M.pg_ne i hi s' hs' j t ht).symm h (M.g_orth j t ht t' ht' h2) (by rw [real_inner_comm]; exact h')
        (M.p_orth' hi hs' hs (Ne.symm h1))).elim

/-- The code of the matrix between two pairs. -/
theorem pair_code {i j : ℕ} (hi : i < b) (hj : j < b) (hij : i ≠ j) : ∃ c < 15, (C i j → c ∈ con) ∧ (¬C i j → c ∈ non) ∧
    ∀ s < 2, ∀ t < 2, dig c s t = ds y (p i s) (p j t) := by
  have col : ∀ t < 2, ds y (p i 0) (p j t) = 1 ∨ ds y (p i 1) (p j t) = 1 := fun t ht => by
    obtain ⟨s, hs, h⟩ := M.plus_pp i hi j hj hij t ht
    interval_cases s
    · exact Or.inl (sg_one.2 h)
    · exact Or.inr (sg_one.2 h)
  have row : ∀ s < 2, ds y (p i s) (p j 0) = 1 ∨ ds y (p i s) (p j 1) = 1 := fun s hs => by
    obtain ⟨t, ht, h⟩ := M.plus_pp j hj i hi hij.symm s hs
    rw [real_inner_comm] at h
    interval_cases t
    · exact Or.inl (sg_one.2 h)
    · exact Or.inr (sg_one.2 h)
  have ring : ∀ s < 2, ∀ t < 2, ∀ s' < 2, ∀ t' < 2, s ≠ s' → t ≠ t' → ¬(ds y (p i s) (p j t) = 0 ∧ ds y (p i s') (p j t') = 0) := by
    rintro s hs t ht s' hs' t' ht' h1 h2 ⟨h3, h4⟩
    exact M.no_ring (a := p i s) (c := p j t) (e := p j t') (d := p i s') (fun h => hij (M.p_ne i hi s hs j hj t' ht' h).1)
      (fun h => hij (M.p_ne j hj t ht i hi s' hs' h).1.symm) (ds_zero.1 h3) (M.p_orth' hj ht ht' h2)
      (by rw [real_inner_comm]; exact ds_zero.1 h4) (M.p_orth' hi hs' hs (Ne.symm h1))
  obtain ⟨c, hc, e1, e2, e3, e4⟩ := code_ex (ds_lt (y := y) (p i 0) (p j 0)) (ds_lt (y := y) (p i 1) (p j 0)) (ds_lt (y := y) (p i 0) (p j 1))
    (ds_lt (y := y) (p i 1) (p j 1)) (row 0 (by norm_num)) (row 1 (by norm_num)) (col 0 (by norm_num)) (col 1 (by norm_num))
    (ring 0 (by norm_num) 0 (by norm_num) 1 (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num))
    (ring 1 (by norm_num) 0 (by norm_num) 0 (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num))
  have dd : ∀ s < 2, ∀ t < 2, dig c s t = ds y (p i s) (p j t) := fun s hs t ht => by
    interval_cases s <;> interval_cases t <;> assumption
  refine ⟨c, hc, fun hC => ?_, fun hC => ?_, dd⟩
  · obtain ⟨s, hs, t, ht, h0⟩ := M.pp_con i hi j hj hij hC
    exact code_con c hc s hs t ht (by rw [dd s hs t ht]; exact ds_zero.2 h0)
  · exact code_non c hc fun s hs t ht h => M.pp_non i hi j hj hij hC s hs t ht (ds_zero.1 (by rw [← dd s hs t ht]; exact h))

/-- The matrix between two full triples is in the table. -/
theorem mat_gg {j k : Fin f} (hjk : j ≠ k) : ∃ n < 126, (∀ s < 3, row33 n s = rcd y (g k) (g j s)) ∧
    ∀ t < 3, col33 n t = rcd y (g j) (g k t) := by
  obtain ⟨s₀, hs₀, t₀, ht₀, h0⟩ := M.gg_con j k hjk
  have ne : ∀ s < 3, ∀ t < 3, g j s ≠ g k t := fun s hs t ht h => hjk (M.g_ne j s hs k t ht h).1
  have uni : ∀ s < 3, ∀ t < 3, ⟪y (g j s), y (g k t)⟫_ℝ = 0 → s = s₀ ∧ t = t₀ := by
    intro s hs t ht h
    by_cases h1 : s = s₀
    · subst h1; exact ⟨rfl, M.uniq_g (ne s hs) ht ht₀ h h0⟩
    · by_cases h2 : t = t₀
      · subst h2
        exact absurd (M.uniq_g (fun s hs => (ne s hs t ht).symm) hs hs₀ (by rw [real_inner_comm]; exact h)
          (by rw [real_inner_comm]; exact h0)) h1
      · exfalso
        exact M.no_ring (a := g j s) (c := g k t) (e := g k t₀) (d := g j s₀) (ne s hs t₀ ht₀) (ne s₀ hs₀ t ht).symm h
          (M.g_orth k t ht t₀ ht₀ h2) (by rw [real_inner_comm]; exact h0) (M.g_orth j s₀ hs₀ s hs (Ne.symm h1))
  have dz : ∀ s < 3, ∀ t < 3, (Nat.beq (ds y (g j s) (g k t)) 0) = (Nat.beq s s₀ && Nat.beq t t₀) := by
    intro s hs t ht
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, ds_zero]
    exact ⟨uni s hs t ht, fun ⟨h1, h2⟩ => by rw [h1, h2]; exact h0⟩
  have hfull : full33 (rcd y (g k) (g j 0)) (rcd y (g k) (g j 1)) (rcd y (g k) (g j 2)) = true := by
    have pr : ∀ s < 3, ∃ t < 3, ds y (g j s) (g k t) = 1 := fun s hs => by
      obtain ⟨t, ht, h⟩ := M.plus_gg j k hjk s hs
      exact ⟨t, ht, sg_one.2 h⟩
    have pc : ∀ t < 3, ∃ s < 3, ds y (g j s) (g k t) = 1 := fun t ht => by
      obtain ⟨s, hs, h⟩ := M.plus_gg k j hjk.symm t ht
      exact ⟨s, hs, by rw [ds_comm]; exact sg_one.2 h⟩
    have b0 : ∀ s < 3, ∀ s' < 3, s ≠ s' → bal 0 (orD (rcd y (g k) (g j s)) (rcd y (g k) (g j s'))) = true := fun s hs s' hs' h => by
      have := M.bal_g k (g j s) (g j s')
      rwa [ds_zero.2 (M.g_orth j s hs s' hs' h)] at this
    unfold full33
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq]
    have any' : ∀ s < 3, ∃ t, t < 3 ∧ dgt (rcd y (g k) (g j s)) t = 1 := fun s hs => by
      obtain ⟨t, ht, h⟩ := pr s hs
      exact ⟨t, ht, by rw [dgt_rcd _ _ t ht]; exact h⟩
    refine ⟨⟨s₀, hs₀, t₀, ht₀, fun s hs t ht => ?_⟩, ⟨b0 0 (by norm_num) 1 (by norm_num) (by norm_num), b0 0 (by norm_num) 2 (by norm_num)
      (by norm_num), b0 1 (by norm_num) 2 (by norm_num) (by norm_num)⟩, ⟨any' 0 (by norm_num), any' 1 (by norm_num), any' 2 (by norm_num)⟩,
      fun t ht => ?_⟩
    · rw [← dz s hs t ht]
      interval_cases s <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> rw [dgt_rcd _ _ t ht]
    · rw [dgt_rcd _ _ t ht, dgt_rcd _ _ t ht, dgt_rcd _ _ t ht]
      obtain ⟨s, hs, h⟩ := pc t ht
      interval_cases s
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  obtain ⟨n, hn, h1, h2, h3, h4⟩ := T33_complete (rcd_lt _ _) (rcd_lt _ _) (rcd_lt _ _) hfull
  refine ⟨n, hn, fun s hs => ?_, fun t ht => ?_⟩
  · interval_cases s
    · exact h1
    · exact h2
    · exact h3
  · rw [h4 t ht, dgt_rcd _ _ t ht, dgt_rcd _ _ t ht, dgt_rcd _ _ t ht]
    unfold rcd
    rw [ds_comm (g k t), ds_comm (g k t), ds_comm (g k t)]

/-- The matrix between a pair and a full triple is in the list. -/
theorem mat_pg {i : ℕ} (hi : i < b) (j : Fin f) : ∃ x < 24, r0 (L x) = rcd y (g j) (p i 0) ∧ r1 (L x) = rcd y (g j) (p i 1) ∧ sl x < 2 ∧
    co x < 3 ∧ ⟪y (p i (sl x)), y (g j (co x))⟫_ℝ = 0 := by
  obtain ⟨s₀, hs₀, t₀, ht₀, h0⟩ := M.pg_con i hi j
  have dz : ∀ s < 2, ∀ t < 3, (Nat.beq (ds y (p i s) (g j t)) 0) = (Nat.beq s s₀ && Nat.beq t t₀) := by
    intro s hs t ht
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, ds_zero]
    exact ⟨fun h => M.uniq_pg hi j hs ht hs₀ ht₀ h h0, fun ⟨h1, h2⟩ => by rw [h1, h2]; exact h0⟩
  have hfull : full23 (rcd y (g j) (p i 0)) (rcd y (g j) (p i 1)) s₀ t₀ = true := by
    have any' : ∀ s < 2, ∃ t, t < 3 ∧ dgt (rcd y (g j) (p i s)) t = 1 := fun s hs => by
      obtain ⟨t, ht, h⟩ := M.plus_gp i hi s hs j
      exact ⟨t, ht, by rw [dgt_rcd _ _ t ht]; exact sg_one.2 h⟩
    unfold full23
    simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Nat.beq_eq, beq_iff_eq]
    refine ⟨fun s hs t ht => ?_, ?_, ⟨any' 0 (by norm_num), any' 1 (by norm_num)⟩, fun t ht => ?_⟩
    · rw [← dz s hs t ht]
      interval_cases s <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> rw [dgt_rcd _ _ t ht]
    · have := M.bal_g j (p i 0) (p i 1)
      rwa [ds_zero.2 (M.p_orth i hi)] at this
    · rw [dgt_rcd _ _ t ht, dgt_rcd _ _ t ht]
      obtain ⟨s, hs, h⟩ := M.plus_pg i hi j t ht
      interval_cases s
      · exact Or.inl (sg_one.2 h)
      · exact Or.inr (sg_one.2 h)
  obtain ⟨x, hx, h1, h2, h3, h4⟩ := L23_complete (rcd_lt _ _) (rcd_lt _ _) hs₀ ht₀ hfull
  obtain ⟨i', hi', rfl⟩ := mem_L hx
  rw [← sl_eq i' hi'] at h3
  rw [← co_eq i' hi'] at h4
  exact ⟨i', hi', h1, h2, by omega, by omega, by rw [h3, h4]; exact h0⟩

/-- The set of matrices that fit a ray contains the true one. -/
theorem bit_ray {j k : Fin f} {n : ℕ} (hn : n < 126) (hr : ∀ s < 3, row33 n s = rcd y (g k) (g j s))
    (hc : ∀ t < 3, col33 n t = rcd y (g j) (g k t)) (a : V) : (TRm (rcd y (g j) a) (rcd y (g k) a)).testBit n = true := by
  refine TR_complete _ (rcd_lt _ _) _ (rcd_lt _ _) n hn ?_
  unfold rowOK
  rw [List.all_eq_true]
  intro t ht
  rw [List.mem_range] at ht
  rw [Bool.and_eq_true, dgt_rcd _ _ t ht, dgt_rcd _ _ t ht, hr t ht, hc t ht]
  exact ⟨M.bal_g j a (g k t), M.bal_g k a (g j t)⟩

/-- `arr` holds the matrices between the pairs. -/
def Good (_ : SignModel y b f p g C) (arr : List (List ℕ)) : Prop := ∀ i < b, ∀ j < b, i ≠ j → ent arr i j < 15 ∧
  ∀ s < 2, ∀ t < 2, dig (ent arr i j) s t = ds y (p i s) (p j t)

end SignModel

end EightMargin
