import FourteenContacts.Charge

/-! Sections 1, 2 and 4: the loose bases, and the bound with its one exception. -/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace FourteenContacts

variable {V : Type} {x : V → E} {e : Fin 9 → Fin 3 → V} {c : Fin 5 → V}

/-- Two centres at a right angle, used by the same base: by the same ray, outside the bases, in no triangle. -/
theorem together (h : Extreme x e) {i j : Fin 5} {k : Fin 9} (u1 : Uses e c x i k) (u2 : Uses e c x j k) (a : (orthGraph x).Adj (c i) (c j)) :
    ∃ p ∈ StrongLinks.setOf e k, mu e p = 1 ∧ (orthGraph x).Adj (c i) p ∧ (orthGraph x).Adj (c j) p ∧ M e c x i j = 1 ∧ ∀ z : Fin 5, 2 ≤ mu e (c z) → (orthGraph x).Adj (c i) (c z) → (orthGraph x).Adj (c j) (c z) → False := by
  obtain ⟨o1, m1, p, p1, p2, p3⟩ := u1; obtain ⟨o2, m2, q, q1, q2, q3⟩ := u2
  have pq : p = q := by
    by_contra ne
    -- the four-cycle `c i, p, q, c j`
    have := sq h.bases (c i) q p (c j) (fun k => o1 (k ▸ q1)) p3 (inside h.bases q1 p1 (Ne.symm ne)) a q3.symm
    exact o2 (this ▸ p1)
  subst pq
  refine ⟨p, p1, p2, p3, q3, ?_, fun z m a1 a2 => ?_⟩
  · have ne := M_ne.2 ⟨a, m1, m2⟩
    have le := M_le (e := e) (c := c) (x := x) i j
    by_contra n1
    obtain ⟨-, l, l1, l2⟩ := M_two.1 (show M e c x i j = 2 by omega)
    exact o1 (one_base p2 (third' h.bases l1 l2 a.ne p3 q3) p1 ▸ l1)
  · have := sq h.bases _ _ _ _ a.ne p3 q3 a1 a2; subst this; omega

/-- The indices used at a base, as a test. -/
noncomputable def us (e : Fin 9 → Fin 3 → V) (c : Fin 5 → V) (x : V → E) (k : Fin 9) (n : ℕ) : Bool := if h : n < 5 then decide (Uses e c x ⟨n, h⟩ k) else false

theorem used_eq (k : Fin 9) : used e c x k = su (fun i => cond (us e c x k i) (rr e c i - 1) 0) five := by
  rw [← sum_f5 (fun i => cond (us e c x k i) (rr e c i - 1) 0)]
  refine sum_congr rfl fun i _ => ?_
  rw [rr_val]
  by_cases h : Uses e c x i k <;> simp [us, h]

theorem us_iff {k : Fin 9} {i : ℕ} (h : us e c x k i = true) : ∃ i' : Fin 5, (i' : ℕ) = i ∧ Uses e c x i' k := by
  unfold us at h; split_ifs at h with h5
  exact ⟨⟨i, h5⟩, rfl, by simpa using h⟩

/-- The bases with two centres. -/
def Twice (e : Fin 9 → Fin 3 → V) (c : Fin 5 → V) (k : Fin 9) : Prop := ∃ p ∈ p5, c p.1 ∈ StrongLinks.setOf e k ∧ c p.2 ∈ StrongLinks.setOf e k ∧ 2 ≤ mu e (c p.1) ∧ 2 ≤ mu e (c p.2)

/-- The number of loose bases. -/
theorem loose_card (h : Extreme x e) (ci : Function.Injective c) : (univ.filter fun k => Loose e k).card + met (rr e c) ≤ 9 + inner (mm e c x) := by
  have e1 : met (rr e c) = ∑ k : Fin 9, ((univ : Finset (Fin 5)).filter fun i => 2 ≤ mu e (c i) ∧ c i ∈ StrongLinks.setOf e k).card := by
    have : met (rr e c) = ∑ i : Fin 5, ∑ k : Fin 9, if 2 ≤ mu e (c i) ∧ c i ∈ StrongLinks.setOf e k then 1 else 0 := by
      unfold met; rw [← sum_f5 (fun i => cond (Nat.ble 2 (rr e c i)) (rr e c i) 0)]
      refine sum_congr rfl fun i _ => ?_
      rw [rr_val]
      by_cases h2 : 2 ≤ mu e (c i)
      · rw [Nat.ble_eq_true_of_le h2]; simp only [h2, true_and, Bool.cond_true]; rw [← card_filter]; rfl
      · simp [h2]
    rw [this, sum_comm]; exact sum_congr rfl fun k _ => (card_filter _ _).symm
  have e2 : ∀ k : Fin 9, ((univ : Finset (Fin 5)).filter fun i => 2 ≤ mu e (c i) ∧ c i ∈ StrongLinks.setOf e k).card ≤ (if ¬Loose e k then 1 else 0) + if Twice e c k then 1 else 0 := fun k => by
    set S := (univ : Finset (Fin 5)).filter fun i => 2 ≤ mu e (c i) ∧ c i ∈ StrongLinks.setOf e k with hS
    have mS : ∀ {i}, i ∈ S → 2 ≤ mu e (c i) ∧ c i ∈ StrongLinks.setOf e k := fun hi => (mem_filter.1 hi).2
    have le2 : S.card ≤ 2 := by
      by_contra hn; push Not at hn
      obtain ⟨a, ha, b, hb, d, hd, ab, ad, bd⟩ := two_lt_card.1 hn
      exact no_three h (mS ha).2 (mS hb).2 (mS hd).2 (fun k => ab (ci k)) (fun k => ad (ci k)) (fun k => bd (ci k)) (mS ha).1 (mS hb).1 (mS hd).1
    rcases Nat.eq_zero_or_pos S.card with z | pos
    · omega
    obtain ⟨a, ha⟩ := card_pos.1 pos
    have nl : ¬Loose e k := fun l => by have := l _ (mS ha).2; have := (mS ha).1; omega
    rw [ite_eq_left nl]
    by_cases one : S.card ≤ 1
    · omega
    obtain ⟨a, ha, b, hb, ab⟩ := one_lt_card.1 (not_le.1 one)
    have tw : Twice e c k := by
      rcases lt_or_gt_of_ne ab with l | l
      · exact ⟨(a, b), by simp [p5, l], (mS ha).2, (mS hb).2, (mS ha).1, (mS hb).1⟩
      · exact ⟨(b, a), by simp [p5, l], (mS hb).2, (mS ha).2, (mS hb).1, (mS ha).1⟩
    rw [ite_eq_left tw]; omega
  have e3 : ∑ k : Fin 9, (if Twice e c k then 1 else 0) ≤ inner (mm e c x) := by
    have : inner (mm e c x) = ∑ p ∈ p5, cond (Nat.beq (mm e c x p.1 p.2) 2) 1 0 := (sum_p5 fun i j => cond (Nat.beq (mm e c x i j) 2) 1 0).symm
    rw [this]
    refine rel_sum (fun k p => p ∈ p5 ∧ c p.1 ∈ StrongLinks.setOf e k ∧ c p.2 ∈ StrongLinks.setOf e k) (fun k _ h0 => ?_) (fun k _ k' _ p h1 h2 => ?_)
    · have tw : Twice e c k := by by_contra n; simp [n] at h0
      obtain ⟨p, hp, a, b, m1, m2⟩ := tw
      have ne : c p.1 ≠ c p.2 := fun k => (mem_filter.1 hp).2.ne (ci k)
      refine ⟨p, hp, ⟨hp, a, b⟩, ?_⟩
      rw [mm_val, M_two.2 ⟨⟨inside h.bases a b ne, m1, m2⟩, k, a, b⟩]; split_ifs <;> simp
    · exact two_common h.bases (fun k => (mem_filter.1 h1.1).2.ne (ci k)) h1.2.1 h1.2.2 h2.2.1 h2.2.2
  have e4 : ∑ k : Fin 9, (if ¬Loose e k then 1 else 0) + (univ.filter fun k => Loose e k).card = 9 := by
    rw [← card_filter, add_comm]; exact card_filter_add_card_filter_not (s := (univ : Finset (Fin 9))) fun k => Loose e k
  have e5 := sum_le_sum fun k (_ : k ∈ (univ : Finset (Fin 9))) => e2 k
  rw [sum_add_distrib, ← e1] at e5
  omega

/-- The uses at the loose bases. -/
theorem loose_uses (h : Extreme x e) : ∑ k ∈ univ.filter (fun k => Loose e k), used e c x k ≤ (univ.filter fun k => Loose e k).card * best (rr e c) (ind (mm e c x)) +
    min (univ.filter fun k => Loose e k).card (once (mm e c x)) * (best (rr e c) (adm (mm e c x)) - best (rr e c) (ind (mm e c x))) := by
  set A := best (rr e c) (adm (mm e c x)); set I := best (rr e c) (ind (mm e c x))
  let bad : Fin 9 → Prop := fun k => ∃ p ∈ p5, Uses e c x p.1 k ∧ Uses e c x p.2 k ∧ (orthGraph x).Adj (c p.1) (c p.2)
  have mz : ∀ {i j : Fin 5} {k : Fin 9}, Uses e c x i k → Uses e c x j k → ¬(orthGraph x).Adj (c i) (c j) → mm e c x i j = 0 := fun u1 u2 na => by
    rw [mm_val]; by_contra k; exact na (M_ne.1 k).1
  have each : ∀ k, used e c x k ≤ I + if bad k then A - I else 0 := fun k => by
    rw [used_eq]
    have hA : su (fun i => cond (us e c x k i) (rr e c i - 1) 0) five ≤ A := by
      refine le_go (w := fun i => rr e c i - 1) (by simp) fun i _ j _ h1 h2 => ?_
      obtain ⟨i, rfl, u1⟩ := us_iff h1; obtain ⟨j, rfl, u2⟩ := us_iff h2
      by_cases a : (orthGraph x).Adj (c i) (c j)
      · obtain ⟨p, -, -, -, -, m1, nc⟩ := together h u1 u2 a
        simp [adm, mm_val, m1, cn_mm nc]
      · simp [adm, mz u1 u2 a]
    split_ifs with hb
    · omega
    · refine (le_go (w := fun i => rr e c i - 1) (ok := ind (mm e c x)) (by simp) fun i _ j _ h1 h2 => ?_ : _ ≤ I)
      obtain ⟨i, rfl, u1⟩ := us_iff h1; obtain ⟨j, rfl, u2⟩ := us_iff h2
      have na : ¬(orthGraph x).Adj (c i) (c j) := fun a => by
        have ij : i ≠ j := fun k => a.ne (by rw [k])
        rcases lt_or_gt_of_ne ij with l | l
        · exact hb ⟨(i, j), by simp [p5, l], u1, u2, a⟩
        · exact hb ⟨(j, i), by simp [p5, l], u2, u1, a.symm⟩
      simp [ind, mz u1 u2 na]
  have few : ((univ.filter fun k => Loose e k).filter bad).card ≤ min (univ.filter fun k => Loose e k).card (once (mm e c x)) := by
    refine le_min (card_le_card (filter_subset _ _)) ?_
    have : once (mm e c x) = ∑ p ∈ p5, cond (Nat.beq (mm e c x p.1 p.2) 1 && Nat.beq (cn (mm e c x) p.1 p.2) 0) 1 0 := (sum_p5 fun i j => cond (Nat.beq (mm e c x i j) 1 && Nat.beq (cn (mm e c x) i j) 0) 1 0).symm
    rw [this, card_eq_sum_ones]
    refine rel_sum (fun k p => Uses e c x p.1 k ∧ Uses e c x p.2 k ∧ (orthGraph x).Adj (c p.1) (c p.2)) (fun k hk _ => ?_) (fun k _ k' _ p h1 h2 => ?_)
    · obtain ⟨p, hp, u1, u2, a⟩ := (mem_filter.1 hk).2
      obtain ⟨-, -, -, -, -, m1, nc⟩ := together h u1 u2 a
      refine ⟨p, hp, ⟨u1, u2, a⟩, ?_⟩
      rw [mm_val, m1, cn_mm nc]; exact le_rfl
    · obtain ⟨q, q1, q2, q3, q4, -, -⟩ := together h h1.1 h1.2.1 h1.2.2
      obtain ⟨q', q1', q2', q3', q4', -, -⟩ := together h h2.1 h2.2.1 h2.2.2
      have := sq h.bases _ _ _ _ h1.2.2.ne q3 q4 q3' q4'; subst this
      exact one_base q2 q1 q1'
  calc ∑ k ∈ univ.filter (fun k => Loose e k), used e c x k ≤ ∑ k ∈ univ.filter (fun k => Loose e k), (I + if bad k then A - I else 0) := sum_le_sum fun k _ => each k
    _ = (univ.filter fun k => Loose e k).card * I + ((univ.filter fun k => Loose e k).filter bad).card * (A - I) := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ few) _

/-- **The counting result of sections 1, 2 and 4**: `E ≥ 16`, unless there are exactly a threefold and two twofold centres, no two of them in a common base, with at least two right angles between them. -/
theorem count (h : Extreme x e) : 16 ≤ (contacts x e).card ∨ ∃ c : Fin 5 → V, Function.Injective c ∧ (∀ v, 2 ≤ mu e v → ∃ i, c i = v) ∧
    mu e (c 0) = 1 ∧ mu e (c 1) = 1 ∧ mu e (c 2) = 2 ∧ mu e (c 3) = 2 ∧ mu e (c 4) = 3 ∧ (∀ i j, M e c x i j ≠ 2) ∧ 2 ≤ M e c x 2 3 + M e c x 2 4 + M e c x 3 4 := by
  obtain ⟨c, ci, mono, pos, cc⟩ := centres h
  have b1 := second_bound h ci cc
  have b2 := loose_uses (c := c) h
  have b3 := loose_card h ci
  have five : (rr e c 0).choose 2 + (rr e c 1).choose 2 + (rr e c 2).choose 2 + (rr e c 3).choose 2 + (rr e c 4).choose 2 ≤ 5 := by
    have := choose_sum h (univ.image c)
    rw [sum_image (fun i _ j _ k => ci k), Fin.sum_univ_five] at this
    have r0 := rr_val (e := e) (c := c) 0; have r1 := rr_val (e := e) (c := c) 1; have r2 := rr_val (e := e) (c := c) 2; have r3 := rr_val (e := e) (c := c) 3; have r4 := rr_val (e := e) (c := c) 4
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at r0 r1 r2
    rw [r0, r1, r2, show rr e c 3 = mu e (c 3) from r3, show rr e c 4 = mu e (c 4) from r4]; exact this
  have t := table (r := rr e c) (m := mm e c x) (valid h ci) (to_fin fun i => by rw [rr_val]; exact pos i) (to_fin fun i => by rw [rr_val]; exact mu_le h _)
    ⟨by have := mono (show (0 : Fin 5) ≤ 1 by decide); simpa [rr] using this, by have := mono (show (1 : Fin 5) ≤ 2 by decide); simpa [rr] using this,
      by have := mono (show (2 : Fin 5) ≤ 3 by decide); simpa [rr] using this, by have := mono (show (3 : Fin 5) ≤ 4 by decide); simpa [rr] using this⟩ five b3
  rcases t with t | t
  · left; unfold bound at t; omega
  · right
    unfold exc at t
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at t
    obtain ⟨⟨⟨⟨⟨⟨t0, t1⟩, t2⟩, t3⟩, t4⟩, ti⟩, tm⟩ := t
    refine ⟨c, ci, cc, by simpa [rr] using t0, by simpa [rr] using t1, by simpa [rr] using t2, by simpa [rr] using t3, by simpa [rr] using t4, fun i j h2 => ?_, by simpa [mm] using tm⟩
    have key : ∀ i j : Fin 5, i < j → M e c x i j ≠ 2 := fun i j l h2 => by
      have e1 : inner (mm e c x) = ∑ p ∈ p5, cond (Nat.beq (mm e c x p.1 p.2) 2) 1 0 := (sum_p5 fun i j => cond (Nat.beq (mm e c x i j) 2) 1 0).symm
      rw [ti] at e1
      have := sum_eq_zero_iff.1 e1.symm (i, j) (by simp [p5, l])
      rw [mm_val, h2] at this; exact absurd this (by decide)
    have s : M e c x j i = 2 := by
      obtain ⟨⟨a, m1, m2⟩, k, k1, k2⟩ := M_two.1 h2; exact M_two.2 ⟨⟨a.symm, m2, m1⟩, k, k2, k1⟩
    have ij : i ≠ j := fun k => (M_two.1 h2).1.1.ne (by rw [k])
    rcases lt_or_gt_of_ne ij with l | l
    · exact key i j l h2
    · exact key j i l s

end FourteenContacts
