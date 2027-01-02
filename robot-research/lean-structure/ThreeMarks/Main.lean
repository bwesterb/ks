import ThreeMarks.Contacts
import PentagonCut.Angles
import FifteenOff.Main

/-!
# Three marks at eleven bases (math-model 107zp): READ THIS
-/

open scoped InnerProductSpace
open Classical
open Finset

namespace ThreeMarks

open TriangleRules (E)
open FifteenOff (Indep Overlap prescribed15)
open RotatingSectors (IsB)
open TwoMoreLines (ContactBound)
open DoubleMisses (miss)
open WeightedCircle (nbrs len loss exists_list weighted_circle loss_equal)
open LayersOfWeight (times hits free free_total avoid marked mem_miss count_times pp pp_le one_term)
open OneDoubledRay

section unit
variable {V : Type} [Fintype V] {x : V → E}

/-- **Thirty rays of weight one**: every ray in a base scores at least `L`, the others at least `L - γ`. -/
theorem unit_line (hx : BowTies.IsRays x) (hV : Fintype.card V = 30) (K : Finset V)
    (hK : ∀ v ∈ K, ∃ y z, ⟪x v, x y⟫_ℝ = 0 ∧ ⟪x v, x z⟫_ℝ = 0 ∧ ⟪x y, x z⟫_ℝ = 0) :
    ∃ S, Indep x S ∧ 30 * line ((∑ v, #(nbrs x v) : ℕ) / 30) + (30 - #K) * gain 5 ≤ #S := by
  let w : V → ℕ := fun _ => 1
  choose b c ψ σ L using exists_list x hx.1 w
  obtain ⟨S, iS, hS⟩ := weighted_circle x hx.1 w b c ψ σ L
  have ln : ∀ v, len x w v = #(nbrs x v) := fun v => by unfold len; rw [card_eq_sum_ones]; exact sum_congr rfl fun _ _ => rfl
  refine ⟨S, iS, ?_⟩
  have e : ∀ v, line #(nbrs x v) + (if v ∈ K then 0 else gain 5) ≤ (w v : ℝ) - loss (ψ v) (len x w v) (w v) := by
    intro v
    split_ifs with h
    · obtain ⟨y, z, h1, h2, h3⟩ := hK v h
      obtain ⟨ψ', σ', k, Sp, -, -, e3⟩ := exists_split hx (w := w) rfl (fun _ => le_rfl) (L v) h1 h2 h3
      have := Sp.score.1
      rw [e3, ln] at this
      rw [ln]; simp only [w, Nat.cast_one] at this ⊢; linarith
    · have h := loss_equal (L v).turn (w v)
      have t := one_term x w v (by norm_num [w])
      have g := gain_nat #(nbrs x v)
      have g' : gain #(nbrs x v) = pp #(nbrs x v) - line #(nbrs x v) := rfl
      rw [ln] at t h ⊢
      simp only [w, Nat.cast_one, one_mul, div_one] at t h ⊢
      linarith
  have s := (sum_le_sum fun v (_ : v ∈ univ) => e v).trans hS
  rw [sum_add_distrib] at s
  have s1 : ∑ v, line #(nbrs x v) = 30 * line ((∑ v, #(nbrs x v) : ℕ) / 30) := by
    have : ∀ v, line #(nbrs x v) = (pp 4 - 4 * ((pp 6 - pp 4) / 2)) + #(nbrs x v) * ((pp 6 - pp 4) / 2) := fun v => by unfold line; ring
    rw [sum_congr rfl fun v _ => this v, sum_add_distrib, ← sum_mul, sum_const, card_univ, hV]; unfold line; push_cast; rw [nsmul_eq_mul]; push_cast; ring
  have s2 : ∑ v, (if v ∈ K then 0 else gain 5) = (30 - #K) * gain 5 := by
    have h : ∀ v, (if v ∈ K then 0 else gain 5) = gain 5 - if v ∈ K then gain 5 else 0 := fun v => by split_ifs <;> ring
    rw [sum_congr rfl fun v _ => h v, sum_sub_distrib, sum_const, card_univ, hV, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const]; simp; ring
  have s3 : ∑ v ∈ S, (w v : ℝ) = #S := by simp [w]
  rw [s1, s2, s3] at s; exact s

/-- The table: 71 pairs and 24 covered rays, 72 and 27, 66 and 30. -/
theorem numbers {m c : ℕ} (h : m ≤ 142 ∧ 24 ≤ c ∨ m ≤ 144 ∧ 27 ≤ c) (c30 : c ≤ 30) : 9 < 30 * line ((m : ℕ) / 30) + (30 - (c:ℝ)) * gain 5 := by
  have d := deficit
  have sl := slope
  have g5 := gain_five
  have up : pp 5 ≤ 0.298811 := by
    have := pp_le (d := 5) (c := 1 - 0.298811) (L := 3.14159 ^ 2 / (2 * 5) ^ 2) (H := 3.1416 ^ 2 / (2 * 5) ^ 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have g' : gain 5 = pp 5 - line 5 := rfl
  have g5' : gain 5 ≤ -0.0007 := by rw [g']; unfold line; have := p4; have := p6; linarith
  have ln : 30 * line ((m : ℕ) / 30) = 30 * line (24 / 5) + (144 - m) * (-((pp 6 - pp 4) / 2)) := by unfold line; ring
  rw [ln]
  have c30' : (c:ℝ) ≤ 30 := by exact_mod_cast c30
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1' : (m:ℝ) ≤ 142 := by exact_mod_cast h1
    have h2' : (24:ℝ) ≤ c := by exact_mod_cast h2
    nlinarith
  · have h1' : (m:ℝ) ≤ 144 := by exact_mod_cast h1
    have h2' : (27:ℝ) ≤ c := by exact_mod_cast h2
    nlinarith

end unit

variable {V : Type} [Fintype V] {x : V → E}

/-- The normal of the plane of the marks. -/
theorem plane_case (O : Overlap) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 11) (A : Finset V) {u : E} (u0 : u ≠ 0)
    (hu : ∀ v ∈ A, 0 < times T v → ⟪u, x v⟫_ℝ = 0) : ∃ S, Indep x S ∧ Disjoint S A ∧ (∀ v ∈ S, ∃ t ∈ T, v ∈ t) ∧ 10 ≤ hits T S := by
  have tp : ∀ {v : V} {t}, t ∈ T → v ∈ t → 0 < times T v := fun {v t} ht hv => card_pos.2 ⟨t, mem_filter.2 ⟨ht, hv⟩⟩
  -- it is enough to find a selection, no member at a right angle to `u`
  suffices h : ∃ S, Indep x S ∧ (∀ v ∈ S, ⟪u, x v⟫_ℝ ≠ 0) ∧ 10 ≤ hits T S by
    obtain ⟨S, iS, n, hS⟩ := h
    refine ⟨S.filter fun v => ∃ t ∈ T, v ∈ t, fun a ha b hb => iS a (mem_filter.1 ha).1 b (mem_filter.1 hb).1, disjoint_left.2 fun v hv hA => ?_, fun v hv => (mem_filter.1 hv).2, hS.trans ?_⟩
    · obtain ⟨h1, t, ht, hvt⟩ := mem_filter.1 hv
      exact n v h1 (hu v hA (tp ht hvt))
    · refine card_le_card fun t ht => ?_
      obtain ⟨h1, v, h2, h3⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨h1, v, h2, mem_filter.2 ⟨h3, t, h1, h2⟩⟩
  by_cases k : ∃ v₀ : V, ∃ r : ℝ, x v₀ = r • u
  · obtain ⟨v₀, r, e⟩ := k
    have r0 : r ≠ 0 := by rintro rfl; exact hx.1 v₀ (by rw [e, zero_smul])
    obtain ⟨S, m, iS, hS⟩ := prescribed15 O V x hx v₀ T hT ((card_filter_le _ _).trans (by omega))
    refine ⟨S, iS, fun v hv o => ?_, by unfold hits; omega⟩
    have o' : ⟪x v₀, x v⟫_ℝ = 0 := by rw [e, real_inner_smul_left, o, mul_zero]
    exact iS v₀ m v hv (ne_of_orth hx o') o'
  · push Not at k
    let y : Option V → E := fun v => v.elim u x
    have hy : BowTies.IsRays y := by
      refine ⟨fun v => ?_, fun v w n r => ?_⟩
      · cases v; exacts [u0, hx.1 _]
      · cases v with
        | none => cases w with
          | none => exact absurd rfl n
          | some w => exact k w r
        | some v => cases w with
          | none =>
            intro h
            change u = r • x v at h
            have r0 : r ≠ 0 := by rintro rfl; exact u0 (by rw [h, zero_smul])
            exact k v r⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul])
          | some w => exact hx.2 v w (fun e => n (by rw [e])) r
    let g : Finset V ↪ Finset (Option V) := ⟨fun t => t.map Function.Embedding.some, fun s t h => map_injective _ h⟩
    obtain ⟨S, m, iS, hS⟩ := prescribed15 O (Option V) y hy none (T.map g) (by
      intro t ht
      obtain ⟨t, h, rfl⟩ := mem_map.1 ht
      refine ⟨by change #(t.map _) = 3; rw [card_map]; exact (hT t h).1, fun a ha b hb ab => ?_⟩
      obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
      obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
      exact (hT t h).2 a ha' b hb' fun e => ab (by rw [e])) (le_trans (card_le_card (t := T.map g) fun t h => by simp only [mem_filter] at h; exact h.1) (by rw [card_map]; omega))
    refine ⟨univ.filter fun v => some v ∈ S, fun a ha b hb ab => iS _ (mem_filter.1 ha).2 _ (mem_filter.1 hb).2 fun e => ab (Option.some.inj e), fun v hv => ?_, ?_⟩
    · exact iS none m (some v) (mem_filter.1 hv).2 (by simp)
    · rw [card_map, c] at hS
      have hS' : 11 ≤ #((T.map g).filter fun t => ∃ v ∈ t, v ∈ S) + 1 := by convert hS
      have : (T.map g).filter (fun t => ∃ v ∈ t, v ∈ S) ⊆ (T.filter fun t => ∃ v ∈ t, v ∈ univ.filter fun v => some v ∈ S).map g := fun t ht => by
        obtain ⟨h1, v, h2, h3⟩ := mem_filter.1 ht
        obtain ⟨t, h, rfl⟩ := mem_map.1 h1
        obtain ⟨v, h4, rfl⟩ := mem_map.1 h2
        exact mem_map.2 ⟨t, mem_filter.2 ⟨h, v, h4, mem_filter.2 ⟨mem_univ _, h3⟩⟩, rfl⟩
      have := card_le_card this
      rw [card_map] at this
      unfold hits; omega

/-- **Eleven disjoint bases**, three different marks. -/
theorem disjoint_case (H10 : ContactBound 10 36) (H11 : ContactBound 11 44) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 11)
    (full : Full x T) (ap : Apart T) (A : Finset V) (h3 : ∑ v ∈ A, times T v = 3) : ∃ S, Indep x S ∧ 10 ≤ ∑ v ∈ S, free T A v := by
  have tot := free_total hT A
  set P := avail T A with hP
  have t1 : ∀ v, times T v ≤ 1 := fun v => card_le_one.2 fun s hs t ht => ap s (mem_filter.1 hs).1 t (mem_filter.1 ht).1 v (mem_filter.1 hs).2 (mem_filter.1 ht).2
  have f1 : ∀ v, free T A v = if v ∈ P then 1 else 0 := fun v => by
    unfold free
    by_cases h : v ∈ A
    · rw [ite_eq_left h, ite_eq_right fun k => (mem_filter.1 k).2.1 h]
    · rw [ite_eq_right h]
      by_cases k : ∃ t ∈ T, v ∈ t
      · rw [ite_eq_left (show v ∈ P from mem_filter.2 ⟨mem_univ _, h, k⟩)]
        obtain ⟨t, ht, hv⟩ := k
        have : 0 < times T v := card_pos.2 ⟨t, mem_filter.2 ⟨ht, hv⟩⟩
        have := t1 v; omega
      · rw [ite_eq_right fun q => k (mem_filter.1 q).2.2]
        by_contra z
        obtain ⟨t, ht⟩ := card_pos.1 (Nat.pos_of_ne_zero z)
        exact k ⟨t, (mem_filter.1 ht).1, (mem_filter.1 ht).2⟩
  have cP : #P = 30 := by
    rw [sum_congr rfl fun v _ => f1 v, sum_boole] at tot
    have : univ.filter (fun v => v ∈ P) = P := by ext v; simp
    rw [this] at tot; push_cast at tot; omega
  -- marks in each base
  let j : Finset V → ℕ := fun t => #(t ∩ A)
  have j3 : ∀ t ∈ T, j t ≤ 3 := fun t ht => (card_le_card inter_subset_left).trans (hT t ht).1.le
  have sj : ∑ t ∈ T, j t = 3 := by rw [← h3, count_times]
  have rest : ∀ t ∈ T, #(t ∩ P) = 3 - j t := fun t ht => by
    have : t ∩ P = t \ A := by
      ext v; simp only [mem_inter, mem_sdiff]
      exact ⟨fun h => ⟨h.1, (mem_filter.1 h.2).2.1⟩, fun h => ⟨h.1, mem_filter.2 ⟨mem_univ _, h.2, t, ht, h.1⟩⟩⟩
    rw [this]
    have := card_sdiff_add_card_inter t A
    have := (hT t ht).1
    change _ = 3 - #(t ∩ A); omega
  let q : ℕ → ℕ := fun i => #(T.filter fun t => j t = i)
  have q4 : q 0 + q 1 + q 2 + q 3 = 11 ∧ q 1 + 2 * q 2 + 3 * q 3 = 3 := by
    have a : ∀ t ∈ T, (if j t = 0 then 1 else 0) + (if j t = 1 then 1 else 0) + (if j t = 2 then 1 else 0) + (if j t = 3 then 1 else 0) = 1 ∧
        (if j t = 1 then 1 else 0) + 2 * (if j t = 2 then 1 else 0) + 3 * (if j t = 3 then 1 else 0) = j t := fun t ht => by
      have := j3 t ht
      rcases (by omega : j t = 0 ∨ j t = 1 ∨ j t = 2 ∨ j t = 3) with h | h | h | h <;> rw [h] <;> decide
    have b1 := sum_congr rfl fun t ht => (a t ht).1
    have b2 := sum_congr rfl fun t ht => (a t ht).2
    simp only [sum_add_distrib, ← mul_sum, ← card_filter] at b1 b2
    rw [sj] at b2
    simp only [sum_const, smul_eq_mul, mul_one, c] at b1
    exact ⟨b1, b2⟩
  -- the covered rays
  let K := (T.filter fun t => j t = 0).biUnion id
  have cK : #K = 3 * q 0 := by
    have : #K = ∑ t ∈ T.filter (fun t => j t = 0), #(id t) := card_biUnion fun s hs t ht st => disjoint_left.2 fun v h h' => st (ap s (mem_filter.1 hs).1 t (mem_filter.1 ht).1 v h h')
    exact this.trans ((sum_congr rfl (g := fun _ => 3) fun t ht => (hT t (mem_filter.1 ht).1).1).trans (by simp [q, mul_comm]))
  have inP : ∀ t ∈ T, j t = 0 → ∀ v ∈ t, v ∈ P := fun t ht h v hv =>
    mem_filter.2 ⟨mem_univ _, fun hA => by have := card_eq_zero.1 h; rw [Finset.ext_iff] at this; exact absurd ((this v).1 (mem_inter.2 ⟨hv, hA⟩)) (notMem_empty _), t, ht, hv⟩
  -- the right angles
  have inside : ∑ v ∈ P, #((nbrs x v).filter fun y => y ∈ P ∧ ∃ t ∈ T, v ∈ t ∧ y ∈ t) = 6 * q 0 + 2 * q 1 := by
    have h : ∀ v ∈ P, #((nbrs x v).filter fun y => y ∈ P ∧ ∃ t ∈ T, v ∈ t ∧ y ∈ t) = ∑ t ∈ T.filter (fun t => v ∈ t), (#(t ∩ P) - 1) := fun v hv => by
      obtain ⟨-, -, t, ht, vt⟩ := mem_filter.1 hv
      have : T.filter (fun t => v ∈ t) = {t} := by
        ext s; rw [mem_filter, mem_singleton]
        exact ⟨fun h => ap s h.1 t ht v h.2 vt, fun h => h ▸ ⟨ht, vt⟩⟩
      rw [this, sum_singleton, ← card_erase_of_mem (mem_inter.2 ⟨vt, hv⟩)]
      congr 1; ext y
      rw [mem_filter, mem_erase, mem_inter, nbrs, mem_filter]
      constructor
      · rintro ⟨⟨-, o⟩, h1, s, hs, h2, h3⟩
        exact ⟨(ne_of_orth hx o).symm, ap s hs t ht v h2 vt ▸ h3, h1⟩
      · rintro ⟨n, h1, h2⟩
        exact ⟨⟨mem_univ _, (hT t ht).2 v vt y h1 n.symm⟩, h2, t, ht, vt, h1⟩
    rw [sum_congr rfl h]
    simp only [sum_filter]
    rw [sum_comm]
    have h' : ∀ t ∈ T, (∑ v ∈ P, if v ∈ t then #(t ∩ P) - 1 else 0) = 6 * (if j t = 0 then 1 else 0) + 2 * (if j t = 1 then 1 else 0) := fun t ht => by
      rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, inter_comm, rest t ht]
      have := j3 t ht
      rcases (by omega : j t = 0 ∨ j t = 1 ∨ j t = 2 ∨ j t = 3) with h | h | h | h <;> rw [h] <;> decide
    rw [sum_congr rfl h', sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter, ← card_filter]
  have outside : ∑ v ∈ P, #((nbrs x v).filter fun y => y ∈ P ∧ ¬∃ t ∈ T, v ∈ t ∧ y ∈ t) ≤ if q 3 = 0 then 88 else 72 := by
    -- the bases with an available ray
    let T' := T.filter fun t => j t ≠ 3
    have sT : T' ⊆ T := filter_subset _ _
    have cT : #T' + q 3 = 11 := by
      have := card_filter_add_card_filter_not (s := T) fun t => j t = 3
      change q 3 + #T' = _ at this; omega
    have h : ∑ v ∈ P, #((nbrs x v).filter fun y => y ∈ P ∧ ¬∃ t ∈ T, v ∈ t ∧ y ∈ t) ≤ #(across x T') := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun p => (p.1, p.2)) (fun p hp => ?_) fun p _ p' _ h => ?_
      · obtain ⟨h1, h2⟩ := mem_sigma.1 (mem_coe.1 hp)
        obtain ⟨h2, h3, h4⟩ := mem_filter.1 h2
        have base : ∀ v ∈ P, ∃ t ∈ T', v ∈ t := fun v hv => by
          obtain ⟨-, a, t, ht, vt⟩ := mem_filter.1 hv
          refine ⟨t, mem_filter.2 ⟨ht, fun e => ?_⟩, vt⟩
          have r := rest t ht
          rw [e] at r
          exact absurd (mem_inter.2 ⟨vt, hv⟩) (by rw [card_eq_zero.1 r]; exact notMem_empty _)
        obtain ⟨s, hs, a⟩ := base _ h1
        obtain ⟨t, ht, b⟩ := base _ h3
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 h2).2, s, hs, t, ht, fun e => h4 ⟨t, sT ht, e ▸ a, b⟩, a, b⟩)
      · obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := p'
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl
    have full' : Full x T' := fun t B h => by
      have tT := full t B fun v hv => by obtain ⟨s, a, b⟩ := h v hv; exact ⟨s, sT a, b⟩
      obtain ⟨v, hv⟩ := card_pos.1 (by rw [B.1]; norm_num : 0 < #t)
      obtain ⟨s, a, b⟩ := h v hv
      exact ap t tT s (sT a) v hv b ▸ a
    have ap' : Apart T' := fun s hs t ht => ap s (sT hs) t (sT ht)
    have hT' : ∀ t ∈ T', IsB x t := fun t ht => hT t (sT ht)
    refine h.trans ?_
    split_ifs with z
    · have : #T' = 11 := by omega
      exact across_le hx hT' full' ap' (by rw [this]; exact H11)
    · have : #T' = 10 := by omega
      exact across_le hx hT' full' ap' (by rw [this]; exact H10)
  -- the thirty rays
  let y : P → E := fun v => x v
  have hy : BowTies.IsRays y := ⟨fun v => hx.1 v, fun v w n => hx.2 v w fun e => n (Subtype.ext e)⟩
  have deg : ∑ v : P, #(nbrs y v) = (6 * q 0 + 2 * q 1) + ∑ v ∈ P, #((nbrs x v).filter fun y => y ∈ P ∧ ¬∃ t ∈ T, v ∈ t ∧ y ∈ t) := by
    rw [← inside, ← sum_add_distrib, ← sum_coe_sort P]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_map (Function.Embedding.subtype fun v => v ∈ P), ← card_union_of_disjoint (disjoint_left.2 fun a h h' => (mem_filter.1 h').2.2 (mem_filter.1 h).2.2)]
    congr 1; ext a
    simp only [mem_map, mem_union, mem_filter, nbrs, mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases k : ∃ t ∈ T, v.1 ∈ t ∧ a ∈ t
      · exact Or.inl ⟨h2, h1, k⟩
      · exact Or.inr ⟨h2, h1, k⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩)
      · exact ⟨h2, h1⟩
      · exact ⟨h2, h1⟩
  let K' : Finset P := univ.filter fun v => v.1 ∈ K
  have cK' : #K' = #K := by
    rw [← card_map (Function.Embedding.subtype fun v => v ∈ P)]
    congr 1; ext v
    simp only [K', mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    obtain ⟨t, ht, hv⟩ := mem_biUnion.1 h
    exact inP t (mem_filter.1 ht).1 (mem_filter.1 ht).2 v hv
  obtain ⟨S, iS, hS⟩ := unit_line hy (by rw [Fintype.card_coe]; exact cP) K' fun v hv => by
    obtain ⟨t, ht, vt⟩ := mem_biUnion.1 (mem_filter.1 hv).2
    obtain ⟨tT, t0⟩ := mem_filter.1 ht
    have vt : v.1 ∈ t := vt
    have B := hT t tT
    have c2 : #(t.erase v.1) = 2 := by rw [card_erase_of_mem vt, B.1]
    obtain ⟨a, b, ab, e⟩ := card_eq_two.1 c2
    obtain ⟨a1, a2⟩ := mem_erase.1 (show a ∈ t.erase v.1 by rw [e]; simp)
    obtain ⟨b1, b2⟩ := mem_erase.1 (show b ∈ t.erase v.1 by rw [e]; simp)
    exact ⟨⟨a, inP t tT t0 a a2⟩, ⟨b, inP t tT t0 b b2⟩, B.2 v vt a a2 a1.symm, B.2 v vt b b2 b1.symm, B.2 a a2 b b2 ab⟩
  have big := numbers (m := ∑ v : P, #(nbrs y v)) (c := #K') (by
    rw [deg, cK', cK]
    split_ifs at outside <;> omega) (by rw [cK', cK]; omega)
  have s9 : 9 < #S := by exact_mod_cast big.trans_le hS
  refine ⟨S.map (Function.Embedding.subtype fun v => v ∈ P), ?_, ?_⟩
  · intro a ha b hb ne
    obtain ⟨a, ha', rfl⟩ := mem_map.1 ha
    obtain ⟨b, hb', rfl⟩ := mem_map.1 hb
    exact iS a ha' b hb' fun e => ne (by rw [e])
  · rw [sum_map, sum_congr rfl (g := fun _ => 1) fun v _ => by rw [f1]; exact ite_eq_left v.2]; simp; omega

/-- **107zp.**  Eleven bases, all bases on their union, at most three marked slots: some independent choice of unmarked rays meets at least ten.  No bound on the number of
rays.  Named hypotheses: the certificate of 107zm section 3 (`Overlap`) and the two bounds of 057r. -/
theorem three_marks (O : Overlap) (H10 : ContactBound 10 36) (H11 : ContactBound 11 44) (hx : BowTies.IsRays x) {T : Finset (Finset V)} (hT : ∀ t ∈ T, IsB x t) (c : #T = 11)
    (full : Full x T) (A : Finset V) (hA : ∑ v ∈ A, times T v ≤ 3) : ∃ S, Indep x S ∧ Disjoint S A ∧ (∀ v ∈ S, ∃ t ∈ T, v ∈ t) ∧ 10 ≤ hits T S := by
  by_cases easy : ∑ v ∈ A, times T v ≤ 2 ∨ ∑ v ∈ A, times T v ≤ 3 ∧ #(avail T A) ≤ 29
  · exact repair_29 hx hT c A easy
  push Not at easy
  have h3 : ∑ v ∈ A, times T v = 3 := by omega
  have h30 := easy.2 hA
  have tot := free_total hT A
  have pos : ∀ v ∈ avail T A, 1 ≤ free T A v := fun v hv => by
    obtain ⟨h, t, ht, vt⟩ := (mem_filter.1 hv).2
    unfold free; rw [ite_eq_right h]
    exact card_pos.2 ⟨t, mem_filter.2 ⟨ht, vt⟩⟩
  have s1 : ∑ v ∈ avail T A, free T A v ≤ 30 := (sum_le_sum_of_subset (subset_univ _)).trans (by omega)
  by_cases two : ∃ v ∈ A, 2 ≤ times T v
  · -- at most two marked rays
    obtain ⟨v, vA, h2⟩ := two
    have s := add_sum_erase _ (times T) vA
    obtain ⟨b, hb⟩ : ∃ b, ∀ u ∈ A.erase v, 0 < times T u → u = b := by
      by_cases k : ∃ b ∈ A.erase v, 0 < times T b
      · obtain ⟨b, bA, b0⟩ := k
        refine ⟨b, fun u hu u0 => ?_⟩
        by_contra ne
        have := add_sum_erase _ (times T) bA
        have := single_le_sum (f := times T) (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨ne, hu⟩)
        omega
      · exact ⟨v, fun u hu u0 => absurd ⟨u, hu, u0⟩ k⟩
    obtain ⟨u, u0, o1, o2⟩ := PentagonCut.exists_normal (x v) (x b)
    refine plane_case O hx hT c A u0 fun a ha a0 => ?_
    by_cases e : a = v
    · rw [e, real_inner_comm]; exact o1
    · rw [hb a (mem_erase.2 ⟨e, ha⟩) a0, real_inner_comm]; exact o2
  · push Not at two
    refine avoid hT (fun _ => le_rfl) (disjoint_case H10 H11 hx hT c full (fun s hs t ht v vs vt => ?_) A h3)
    have t1 : times T v ≤ 1 := by
      by_cases vA : v ∈ A
      · have := two v vA; omega
      · by_contra k
        have vP : v ∈ avail T A := mem_filter.2 ⟨mem_univ _, vA, s, hs, vs⟩
        have e := add_sum_erase _ (free T A) vP
        have l : ∑ u ∈ (avail T A).erase v, 1 ≤ ∑ u ∈ (avail T A).erase v, free T A u := sum_le_sum fun u hu => pos u (mem_erase.1 hu).2
        have d : #((avail T A).erase v) = ∑ u ∈ (avail T A).erase v, 1 := by simp
        rw [card_erase_of_mem vP] at d
        have f : free T A v = times T v := by unfold free; rw [ite_eq_right vA]
        omega
    exact card_le_one.1 t1 s (mem_filter.2 ⟨hs, vs⟩) t (mem_filter.2 ⟨ht, vt⟩)

/-- All bases on the rays. -/
noncomputable def bases (x : V → E) : Finset (Finset V) := {t | IsB x t}

/-- **The consequence**: an independent selection that misses exactly eleven of all bases and marks at most three of their slots extends to one that misses at most one. -/
theorem extend_three (O : Overlap) (H10 : ContactBound 10 36) (H11 : ContactBound 11 44) (hx : BowTies.IsRays x) (S₀ : Finset V) (i₀ : Indep x S₀)
    (c : #(miss (bases x) S₀) = 11) (hA : ∑ v ∈ marked x S₀, times (miss (bases x) S₀) v ≤ 3) : ∃ S, S₀ ⊆ S ∧ Indep x S ∧ #(miss (bases x) S) ≤ 1 := by
  refine extend_from i₀ ?_
  obtain ⟨S, a, b, -, e⟩ := three_marks O H10 H11 hx (T := miss (bases x) S₀) (fun t ht => (mem_filter.1 (mem_miss.1 ht).1).2) c
    (fun t B h => mem_miss.2 ⟨mem_filter.2 ⟨mem_univ _, B⟩, fun v hv => by obtain ⟨s, hs, k⟩ := h v hv; exact (mem_miss.1 hs).2 v k⟩) (marked x S₀) hA
  exact ⟨S, a, b, by omega⟩

end ThreeMarks
