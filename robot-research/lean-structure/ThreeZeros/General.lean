import ThreeZeros.Main
import ThreeZeros.FourTerminals

/-!
# Any number of rays: five bases are necessary (generalisation of the bound "five bases" of 056bt)

`D`: any set of rays, finite or not, no two at a right angle.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting StarsApart ThreeCentres

namespace ThreeZeros

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

section
open Check

/-- Four rays, pairwise not at a right angle, all covered by at most four bases. -/
theorem four_terminals [DecidableEq V] (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (h4 : T.card ≤ 4) {D : Finset V} (hD : D.card = 4)
    (hp : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) (hc : ∀ a ∈ D, a ∈ covered T) : ZeroOn x T D := by
  have le1 : ∀ t ∈ T, (D ∩ t).card ≤ 1 := fun t ht => Finset.card_le_one.2 fun a ha b hb => by
    rw [Finset.mem_inter] at ha hb
    by_contra n
    exact hp a ha.1 b hb.1 n (StarsApart.base_orth (hT t ht) ha.2 hb.2 n)
  have sub : D ⊆ T.biUnion fun t => D ∩ t := fun a ha => by
    obtain ⟨t, ht, h⟩ := mem_covered.1 (hc a ha)
    exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_inter.2 ⟨ha, h⟩⟩
  have s4 : 4 ≤ ∑ t ∈ T, (D ∩ t).card := hD ▸ (Finset.card_le_card sub).trans Finset.card_biUnion_le
  have T4 : T.card = 4 := by
    have := Finset.sum_le_card_nsmul T (fun t => (D ∩ t).card) 1 le1
    rw [smul_eq_mul] at this; omega
  have ge1 : ∀ t ∈ T, ∃ a ∈ D, a ∈ t := fun t ht => by
    by_contra n
    push Not at n
    have z : (D ∩ t).card = 0 := Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun a ha => n a (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 ha).2)
    have s1 := Finset.add_sum_erase T (fun t => (D ∩ t).card) ht
    have s2 := Finset.sum_le_card_nsmul (T.erase t) (fun t => (D ∩ t).card) 1 fun s hs => le1 s (Finset.mem_of_mem_erase hs)
    rw [Finset.card_erase_of_mem ht, smul_eq_mul] at s2
    omega
  have adm : ∀ T' ⊆ T, ∀ L f, Check.Real 4 D T' L f → onefour L = true := by
    intro T' hT' L f R
    simp only [onefour, List.all_eq_true, Bool.or_eq_true, Nat.beq_eq]
    intro b hb
    obtain ⟨t, ht, e⟩ := R.base b hb
    have lt : ∀ {i}, i < 4 → i < L.n := fun h => h.trans_le R.le
    have bit : ∀ i < 4, (b % 16).testBit i = b.testBit i := fun i hi => by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow]; simp [hi]
    have key : ∀ r < 16, (r.testBit 0 || r.testBit 1 || r.testBit 2 || r.testBit 3) = true → (r.testBit 0 && r.testBit 1) = false → (r.testBit 0 && r.testBit 2) = false →
        (r.testBit 0 && r.testBit 3) = false → (r.testBit 1 && r.testBit 2) = false → (r.testBit 1 && r.testBit 3) = false → (r.testBit 2 && r.testBit 3) = false →
        ((r = 1 ∨ r = 2) ∨ r = 4) ∨ r = 8 := by
      intro r hr; interval_cases r <;> decide
    have no : ∀ i < 4, ∀ j < 4, i ≠ j → ((b % 16).testBit i && (b % 16).testBit j) = false := fun i hi j hj nij => by
      rw [bit i hi, bit j hj, Bool.eq_false_iff]
      intro h
      rw [Bool.and_eq_true, e i (lt hi), e j (lt hj)] at h
      have nf : f i ≠ f j := fun e => nij (R.inj i (lt hi) j (lt hj) e)
      exact hp _ (R.mark i hi) _ (R.mark j hj) nf (StarsApart.base_orth (hT t (hT' ht)) h.1 h.2 nf)
    refine key _ (Nat.mod_lt _ (by norm_num)) ?_ (no 0 (by decide) 1 (by decide) (by decide)) (no 0 (by decide) 2 (by decide) (by decide)) (no 0 (by decide) 3 (by decide) (by decide))
      (no 1 (by decide) 2 (by decide) (by decide)) (no 1 (by decide) 3 (by decide) (by decide)) (no 2 (by decide) 3 (by decide) (by decide))
    obtain ⟨a, ha, hat⟩ := ge1 t (hT' ht)
    obtain ⟨i, hi, rfl⟩ := R.markAll a ha
    have := (bit i hi).trans ((e i (lt hi)).2 hat)
    interval_cases i <;> rw [this] <;> simp
  obtain ⟨d0, hd0⟩ := Finset.card_pos.1 (show 0 < D.card by omega)
  have : Nonempty V := ⟨d0⟩
  have ch : Chain 4 D T N4 4 := ((((Chain.zero hD).step hx hT adm n1).step hx hT adm n2).step hx hT adm n3).step hx hT adm n4
  obtain ⟨L, hL, f, R⟩ := ch T le_rfl T4
  have h16 : L.n ≤ 16 := by
    rw [← R.card]
    have := covered_le hT
    refine (Finset.card_le_card (t := covered T) fun v hv => ?_).trans (by omega)
    simp only [Finset.mem_union, Finset.mem_biUnion, id] at hv
    rcases hv with h | h
    exacts [hc v h, mem_covered.2 h]
  have cov : (List.range 4).all (covers L) = true := by
    rw [List.all_eq_true]
    intro i hi
    have hi := List.mem_range.1 hi
    obtain ⟨t, ht, h⟩ := mem_covered.1 (hc _ (R.mark i hi))
    obtain ⟨b, hb, e⟩ := R.mask t ht
    simp only [covers, List.any_eq_true, tb_eq]
    exact ⟨b, hb, (e i (hi.trans_le R.le)).2 h⟩
  have lt : ∀ i ∈ [0, 1, 2, 3], i < 4 := by decide
  have marks : ∀ i ∈ [0, 1, 2, 3], ∀ j ∈ [0, 1, 2, 3], i ≠ j → ⟪x (f i), x (f j)⟫_ℝ ≠ 0 := fun i hi j hj n =>
    hp _ (R.mark i (lt i hi)) _ (R.mark j (lt j hj)) fun e => n (R.inj i ((lt i hi).trans_le R.le) j ((lt j hj).trans_le R.le) e)
  have F := R.fits h16 hx hT (ms := [0, 1, 2, 3]) (tg := []) (geo := false) (flag := false) (bud := 1000) marks (by simp) fun G hG => few_all h16 G hG
  obtain ⟨c, h1, h2, -, h4⟩ := R.select (x := x) (fun i hi => (lt i hi).trans_le R.le) (fourRuns_sound n4_runs L hL cov _ F)
  refine ⟨c, h1, fun d hd hdc => ?_, h4⟩
  obtain ⟨i, hi, rfl⟩ := R.markAll d hd
  exact absurd (h2 i (by interval_cases i <;> decide) hdc) (by simp)
end

/-- **At most four bases never forbid all 0 on any set of rays without a right angle**, however many rays it has. -/
theorem zero_of_four (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (h4 : T.card ≤ 4) {D : Set V} (hD : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) : ZeroOn x T D := by
  classical
  -- only the covered rays of D matter
  set D' : Finset V := (covered T).filter (· ∈ D) with hD'
  have mD : ∀ {v}, v ∈ D' ↔ v ∈ covered T ∧ v ∈ D := by intro v; rw [hD', Finset.mem_filter]
  suffices h : ZeroOn x T D' by
    obtain ⟨c, h1, h2, h3⟩ := h
    obtain ⟨k1, k2⟩ := restrict h1 h3
    exact ⟨_, k1, fun d hd hc => h2 d (Finset.mem_coe.2 (mD.2 ⟨Finset.mem_coe.1 hc.2, hd⟩)) hc.1, k2⟩
  have hp : ∀ a ∈ D', ∀ b ∈ D', a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0 := fun a ha b hb => hD a (mD.1 ha).2 b (mD.1 hb).2
  have c4 : D'.card ≤ 4 := by
    have sub : D' ⊆ T.biUnion fun t => D' ∩ t := fun a ha => by
      obtain ⟨t, ht, h⟩ := mem_covered.1 (mD.1 ha).1
      exact Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_inter.2 ⟨ha, h⟩⟩
    refine ((Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul T _ 1 fun t ht => ?_))).trans (by simpa using h4)
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    rw [Finset.mem_inter] at ha hb
    by_contra n
    exact hp a ha.1 b hb.1 n (StarsApart.base_orth (hT t ht) ha.2 hb.2 n)
  -- two rays
  have two : ∀ Y Z : V, Y ≠ Z → D' ⊆ {Y, Z} → ZeroOn x T D' := fun Y Z n s => by
    obtain ⟨c, h1, h2, h3, h4⟩ := two_zero hx hT (by omega) n
    refine ⟨c, h1, fun d hd => ?_, h4⟩
    have := s (Finset.mem_coe.1 hd)
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  rcases T.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · exact ⟨∅, by intro a ha; simp at ha, by simp, by simp⟩
  have t3 := (hT t ht).card_eq
  have : D'.card = 0 ∨ D'.card = 1 ∨ D'.card = 2 ∨ D'.card = 3 ∨ D'.card = 4 := by omega
  rcases this with h | h | h | h | h
  · obtain ⟨a, b, c, ab, -, -, -⟩ := Finset.card_eq_three.1 t3
    exact two a b ab (by rw [Finset.card_eq_zero.1 h]; simp)
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
    obtain ⟨b, -, hb⟩ := Finset.exists_mem_ne (show 1 < t.card by omega) a
    exact two a b hb.symm (by rw [ha]; simp)
  · obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 h
    exact two a b ab e.le
  · obtain ⟨a, b, c, ab, ac, bc, e⟩ := Finset.card_eq_three.1 h
    have C : Terminals x a b c := ⟨hx, ab, ac, bc, hp a (by simp [e]) b (by simp [e]) ab, hp a (by simp [e]) c (by simp [e]) ac, hp b (by simp [e]) c (by simp [e]) bc⟩
    have : AllZero x T a b c := by by_contra n; have := (lower_bounds C hT n).2; omega
    obtain ⟨s, h1, h2, h3, h4, h5⟩ := this
    refine ⟨s, h1, fun d hd => ?_, h5⟩
    rw [Finset.mem_coe, e] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  · exact four_terminals hx hT h4 h hp fun a ha => (mD.1 ha).1

end ThreeZeros
