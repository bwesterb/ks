import EqualProducts.Facts
import Mathlib.Combinatorics.Colex
/-! Correctness of the checker in `Check.lean`: what an accepted search proves about the set of rays among the 133. -/
namespace EqualProducts

variable {S : Finset ℕ}

theorem not_true {b : Bool} : Bool.not b = true ↔ ¬b = true := by cases b <;> simp
theorem ite_true' {a b : Bool} : cond a b true = true ↔ (a = true → b = true) := by cases a <;> simp

theorem basesAt_iff {i b : Nat} (hi : i < 133) (hb : b < 440) :
    bit (basesAt i) b = true ↔ 366 ≤ b ∧ bit (blk b) i = true := by
  have h := all_iff (all_iff basesAt_ok i hi) b hb
  have h2 : (cond (Nat.ble 366 b) (bit (blk b) i) false) = true ↔ 366 ≤ b ∧ bit (blk b) i = true := by
    rw [cnd, Nat.ble_eq]
  rw [← h2]
  revert h; generalize (cond (Nat.ble 366 b) (bit (blk b) i) false) = y
  cases bit (basesAt i) b <;> cases y <;> simp

theorem Good.imp (g : Good S) {i : ℕ} (hi : i ∈ S) : ∀ j, bit (imp i) j = true → j ∈ S := by
  intro j hj
  by_cases h9 : 9 ≤ i
  · obtain ⟨h133, b, b1, b2, b3, b4⟩ := g.base i hi h9
    have h := all_iff imp_ok i h133
    rw [show Nat.ble 9 i = true from Nat.ble_eq.symm ▸ h9, Bool.cond_true] at h
    have h := all_iff h b b2
    rw [(basesAt_iff h133 b2).2 ⟨b1, b3⟩, Bool.cond_true] at h
    by_cases l : bit LV i = true
    · rw [l, Bool.cond_true] at h
      obtain ⟨e, e1, e2, e3, e4⟩ := g.third i b h9 l b1 b2 b3 b4
      have h := all_iff h e e1
      rw [e2, show sub (blk e) (blk b) = false by simpa using e4, Bool.cond_true, Bool.cond_false] at h
      rcases bit_lor.1 (sub_iff.1 h j hj) with q | q
      · exact b4 j q
      · exact e3 j q
    · rw [show bit LV i = false by simpa using l, Bool.cond_false] at h
      exact b4 j (sub_iff.1 h j hj)
  · have h := all_iff imp_ok i (by omega)
    rw [show Nat.ble 9 i = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h9] at h
    have h : Nat.beq (EqualProducts.imp i) (Nat.shiftLeft 1 i) = true := h
    rw [Nat.beq_eq] at h
    rw [h, bit_one] at hj; exact hj ▸ hi

theorem grow_sound (g : Good S) {K : Nat} (h : ∀ i, bit K i = true → i ∈ S) :
    ∀ j, bit (grow K) j = true → j ∈ S := by
  unfold grow
  generalize 133 = n
  induction n with
  | zero => exact h
  | succ n ih =>
    intro j hj
    have hj : bit (cond (bit K n) (Nat.lor (EqualProducts.imp n) (Nat.rec K (fun i ih => cond (bit K i) (Nat.lor (EqualProducts.imp i) ih) ih) n))
      (Nat.rec K (fun i ih => cond (bit K i) (Nat.lor (EqualProducts.imp i) ih) ih) n)) j = true := hj
    by_cases q : bit K n = true
    · rw [q] at hj
      rcases bit_lor.1 hj with x | x
      · exact g.imp (h n q) j x
      · exact ih j x
    · rw [show bit K n = false by simpa using q] at hj; exact ih j hj

theorem clo_sound (g : Good S) {b : Nat} (hb : b < 440) (h : Full b S) : ∀ j, bit (clo b) j = true → j ∈ S := by
  intro j hj
  have := sub_iff.1 (all_iff clo_ok b hb) j hj
  rw [frc_eq] at this
  exact grow_sound g (grow_sound g (grow_sound g h)) j this

/-! ### Counting -/

theorem mod63 (x : Nat) (F : Finset ℕ) (h : ∀ i, x.testBit i = true ↔ i ∈ F) (h6 : ∀ i ∈ F, i % 6 = 0) :
    x % 63 = F.card % 63 := by
  have e : x = ∑ i ∈ F, 2 ^ i := by
    rw [show F = x.bitIndices.toFinset by ext i; simp [← h i]]; simp
  rw [e, Finset.card_eq_sum_ones, Finset.sum_nat_mod, Finset.sum_nat_mod F 63 (fun _ => 1)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨k, rfl⟩ : ∃ k, i = 6 * k := ⟨i / 6, by have := h6 i hi; omega⟩
  rw [pow_mul, Nat.pow_mod]; norm_num

theorem size_le {K : Nat} (h : ∀ i, bit K i = true → i ∈ S) : size K ≤ S.card := by
  have f6 : ∀ i, bit fields i = true → i % 6 = 0 := by
    intro i hi
    by_cases q : i < 140
    · have : ∀ i, i < 140 → bit fields i = true → i % 6 = 0 := by decide +kernel
      exact this i q hi
    · rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : fields < 2 ^ 140) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hi
      cases hi
  let A (j : ℕ) : Finset ℕ := (Finset.range 140).filter fun i => bit (Nat.land (Nat.shiftRight K j) fields) i = true
  have hA : ∀ j, Nat.land (Nat.shiftRight K j) fields % 63 = (A j).card % 63 := by
    intro j
    apply mod63
    · intro i
      simp only [A, Finset.mem_filter, Finset.mem_range, bit_iff]
      constructor
      · intro t; refine ⟨?_, t⟩
        by_contra q
        have := (bit_land.1 (bit_iff.2 t)).2
        rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : fields < 2 ^ 140) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
        cases this
      · exact fun t => t.2
    · intro i hi
      exact f6 i (bit_land.1 (Finset.mem_filter.1 hi).2).2
  have hB : ∀ j, j < 6 → (A j).card ≤ (S.filter fun i => i % 6 = j).card := by
    intro j hj
    apply Finset.card_le_card_of_injOn (fun i => i + j)
    · intro i hi
      have hi := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      have k := bit_land.1 hi
      have k6 := f6 i k.2
      simp only [Finset.coe_filter, Set.mem_ofPred_eq]
      refine ⟨h _ ?_, by omega⟩
      have := k.1; rw [bit_iff] at this ⊢
      have t : (K >>> j).testBit i = true := this
      rw [Nat.testBit_shiftRight] at t; rwa [Nat.add_comm]
    · intro a _ b _ hab; simpa using hab
  have hS : S.card = ∑ j ∈ Finset.range 6, (S.filter fun i => i % 6 = j).card :=
    Finset.card_eq_sum_card_fiberwise (fun i _ => by simp; omega)
  have h0 : size K = (∑ j ∈ Finset.range 6, (A j).card) % 63 := by
    have a0 := hA 0; have a1 := hA 1; have a2 := hA 2; have a3 := hA 3; have a4 := hA 4; have a5 := hA 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    show (Nat.land (Nat.shiftRight K 0) fields + (Nat.land (Nat.shiftRight K 1) fields + (Nat.land (Nat.shiftRight K 2) fields +
      (Nat.land (Nat.shiftRight K 3) fields + (Nat.land (Nat.shiftRight K 4) fields + Nat.land (Nat.shiftRight K 5) fields))))) % 63 = _
    omega
  rw [h0, hS]
  exact (Nat.mod_le _ _).trans (Finset.sum_le_sum fun j hj => hB j (Finset.mem_range.1 hj))

/-! ### The search -/

/-- The case `(K, X)` is settled: a set with the properties of sections 1 to 4 that contains `K` and completes no block of
`X` contains one of the six copies of the Conway-Kochen system. -/
def Ref (K X : Nat) : Prop := ∀ S, Good S → (∀ i, bit K i = true → i ∈ S) → (∀ b, bit X b = true → ¬Full b S) →
  ∃ k, k ≤ 5 ∧ ∀ i, bit (tgt k) i = true → i ∈ S

theorem test_sound (g : Good S) {i j : Nat} (hi : i < nT) (hj : j < nT)
    (h : Nat.land (tas i) 511 = Nat.land (tas j) 511) :
    ∃ b, Full b S ∧ (bit (tfl i) b = true ∧ bit EB b = true ∨ bit (tfl j) b = true ∧ bit OB b = true) := by
  have ex : ∀ t, t < nT → ∃ A o e, A < 3 ∧ o < 2 ∧ e < 2 ∧ valid (tas t) A o e = true := by
    intro t ht
    have := not_true.1 (all_iff tas_ok t ht)
    by_contra q; push Not at q
    apply this
    have mk : ∀ n (f : Nat → Bool), (∀ i, i < n → f i = true) → all n f = true := by
      intro n f; induction n with
      | zero => intro _; rfl
      | succ n ih => intro h; show cond (f n) (all n f) false = true
                     rw [h n (by omega)]; exact ih fun i hi => h i (by omega)
    exact mk _ _ fun A hA => mk _ _ fun o ho => mk _ _ fun e he => not_true.2 (q A o e hA ho he)
  obtain ⟨A, o, e, hA, ho, he, v1⟩ := ex i hi
  obtain ⟨A', o', e', hA', ho', he', v2⟩ := ex j hj
  simp only [valid, cnd, Nat.beq_eq] at v1 v2
  have eq : ∀ x, bit 511 x = true → (bit (tas i) x = true ↔ bit (tas j) x = true) := by
    intro x hx
    constructor
    · intro p; have := bit_land.2 ⟨p, hx⟩; rw [h] at this; exact (bit_land.1 this).1
    · intro p; have := bit_land.2 ⟨p, hx⟩; rw [← h] at this; exact (bit_land.1 this).1
  have seven : ∀ x, bit 7 x = true → bit 511 x = true := sub_iff.1 (by decide +kernel)
  have AA : A = A' := by
    have : Nat.shiftLeft 1 A = Nat.shiftLeft 1 A' := by
      rw [← v1.1, ← v2.1]; apply Nat.eq_of_testBit_eq; intro x
      rw [Bool.eq_iff_iff, ← bit_iff, ← bit_iff, bit_land, bit_land]
      constructor
      · rintro ⟨p, q⟩; exact ⟨(eq x (seven x q)).1 p, q⟩
      · rintro ⟨p, q⟩; exact ⟨(eq x (seven x q)).2 p, q⟩
    exact (bit_one.1 (this ▸ bit_one.2 rfl)).symm
  subst AA
  -- the combined test
  let a := Nat.lor (Nat.land (tas i) ER) (Nat.land (tas j) OR)
  have in1 : ∀ x, bit ER x = true → (bit a x = true ↔ bit (tas i) x = true) := by
    intro x hx
    simp only [a, bit_lor, bit_land]
    have : bit OR x = true → bit 511 x = true := fun k =>
      sub_iff.1 (by decide +kernel : sub (Nat.land ER OR) 511 = true) x (bit_land.2 ⟨hx, k⟩)
    constructor
    · rintro (⟨p, _⟩ | ⟨p, q⟩)
      · exact p
      · exact (eq x (this q)).2 p
    · exact fun p => .inl ⟨p, hx⟩
  have in2 : ∀ x, bit OR x = true → (bit a x = true ↔ bit (tas j) x = true) := by
    intro x hx
    simp only [a, bit_lor, bit_land]
    have : bit ER x = true → bit 511 x = true := fun k =>
      sub_iff.1 (by decide +kernel : sub (Nat.land ER OR) 511 = true) x (bit_land.2 ⟨k, hx⟩)
    constructor
    · rintro (⟨p, q⟩ | ⟨p, _⟩)
      · exact (eq x (this q)).1 p
      · exact p
    · exact fun p => .inr ⟨p, hx⟩
  have cut : ∀ m c, (∀ x, bit m x = true → (bit a x = true ↔ bit c x = true)) → Nat.land a m = Nat.land c m := by
    intro m c hc; apply Nat.eq_of_testBit_eq; intro x
    rw [Bool.eq_iff_iff, ← bit_iff, ← bit_iff, bit_land, bit_land]
    constructor
    · rintro ⟨p, q⟩; exact ⟨(hc x q).1 p, q⟩
    · rintro ⟨p, q⟩; exact ⟨(hc x q).2 p, q⟩
  have va : valid a A o' e = true := by
    simp only [valid, cnd, Nat.beq_eq]
    refine ⟨?_, ?_, ?_⟩
    · rw [cut 7 _ fun x hx => in1 x (sub_iff.1 (by decide +kernel : sub 7 ER = true) x hx)]; exact v1.1
    · rw [cut L3 _ fun x hx => in2 x (sub_iff.1 (by decide +kernel : sub L3 OR = true) x hx)]; exact v2.2.1
    · rw [cut L4 _ fun x hx => in1 x (sub_iff.1 (by decide +kernel : sub L4 ER = true) x hx)]; exact v1.2.2
  obtain ⟨b, hb, hv, hf⟩ := g.test a A o' e hA ho' he va
  refine ⟨b, hf, ?_⟩
  have key : ∀ m c, (∀ x, bit m x = true → (bit a x = true ↔ bit c x = true)) → sub (blk b) m = true → viol c b = true := by
    intro m c hc hm
    have hm := sub_iff.1 hm
    unfold viol at hv ⊢
    cases q : Nat.ble 366 b <;> rw [q] at hv <;> simp only [Bool.cond_true, Bool.cond_false] at hv ⊢
    · rw [sub_iff] at hv ⊢; exact fun x hx => (hc x (hm x hx)).1 (hv x hx)
    · rw [Nat.beq_eq] at hv ⊢
      apply Nat.eq_of_testBit_eq; intro x
      have : ¬bit (Nat.land (blk b) a) x = true := by rw [hv]; exact not_bit_zero
      rw [Nat.zero_testBit, ← Bool.not_eq_true, ← bit_iff, bit_land]
      rw [bit_land] at this
      rintro ⟨p, r⟩; exact this ⟨p, (hc x (hm x p)).2 r⟩
  have hp := all_iff parts_ok b hb
  by_cases q : (sub (blk b) ER = true ∧ bit EB b = true)
  · left
    have := all_iff (all_iff tfl_ok i hi) b hb
    rw [ite_true'] at this
    exact ⟨this (key ER _ in1 q.1), q.2⟩
  · right
    have q' : cond (sub (blk b) ER) (bit EB b) false = false := by rw [← Bool.not_eq_true, cnd]; exact q
    rw [q'] at hp
    have hp := cnd.1 hp
    have := all_iff (all_iff tfl_ok j hj) b hb
    rw [ite_true'] at this
    exact ⟨this (key OR _ in2 hp.1), hp.2⟩

theorem leaf_sound {c a K X : Nat} (h : leaf c a K X = true) : Ref K X := by
  intro S g hK hX
  have cases' : ∀ {b x y : Bool}, cond b x y = true → (b = true ∧ x = true) ∨ y = true := by
    intro b x y; cases b <;> simp; exact Or.inl
  unfold leaf at h
  rcases cases' h with ⟨-, h⟩ | h
  · rw [Nat.ble_eq] at h
    have := size_le hK; have := g.card; omega
  rcases cases' h with ⟨-, h⟩ | h
  · rw [cnd] at h
    exact absurd (fun i hi => hK i (sub_iff.1 h.2 i hi)) (hX a h.1)
  rcases cases' h with ⟨-, h⟩ | h
  · rw [cnd, Nat.ble_eq] at h
    exact ⟨a, h.1, fun i hi => hK i (sub_iff.1 h.2 i hi)⟩
  rw [frc_eq, frc_eq] at h
  generalize Nat.land a 511 = i at h
  generalize Nat.shiftRight a 9 = j at h
  rcases cases' h with ⟨-, h⟩ | h
  · simp only [cnd, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    obtain ⟨b, hb, h5⟩ := test_sound g h1 h2 h3
    refine absurd hb (hX b (sub_iff.1 h4 b ?_))
    rw [bit_lor, bit_land, bit_land]; exact h5
  rcases cases' h with ⟨-, h⟩ | h
  · simp only [cnd, Nat.ble_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨h133, b, b1, b2, b3, b4⟩ := g.base i (hK i h1) h2
    exact absurd b4 (hX b (sub_iff.1 h3 b ((basesAt_iff h133 b2).2 ⟨b1, b3⟩)))
  · simp only [cnd] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    have hi := hK i h1
    have h9 : 9 ≤ i ∧ i < 133 := by
      have : ∀ x, bit LV x = true → 9 ≤ x := by
        intro x hx; by_contra q
        have : ∀ y, y < 9 → ¬bit LV y = true := by decide +kernel
        exact this x (by omega) hx
      exact ⟨this i h2, (g.base i hi (this i h2)).1⟩
    have j440 : j < 440 := by
      by_contra q
      have := (bit_land.1 h4).2
      rw [bit_iff, Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide +kernel : m440 < 2 ^ 440) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
      cases this
    obtain ⟨j1, j2⟩ := (basesAt_iff h9.2 j440).1 h4
    obtain ⟨e, e1, e2, e3, e4⟩ := g.third i j h9.1 h2 j1 j440 j2 (fun x hx => hK x (sub_iff.1 h3 x hx))
    have ea := (ite_true'.1 (all_iff (all_iff edgesAt_ok i h9.2) e e1)) e2
    rcases bit_lor.1 (sub_iff.1 h5 e ea) with q | q
    · exact absurd e3 (hX e q)
    · have t := (ite_true'.1 (all_iff edgesIn_ok j j440)) (Nat.ble_eq.symm ▸ j1)
      exact absurd ((ite_true'.1 (all_iff t e e1)) q) e4

theorem split_sound {K X b : Nat} (hb : b < 440) (h1 : Ref (Nat.lor K (clo b)) X) (h2 : Ref K (Nat.lor X (Nat.shiftLeft 1 b))) :
    Ref K X := by
  intro S g hK hX
  by_cases q : Full b S
  · exact h1 S g (fun i hi => (bit_lor.1 hi).elim (hK i) (clo_sound g hb q i)) hX
  · exact h2 S g hK fun c hc => (bit_lor.1 hc).elim (hX c) fun h => bit_one.1 h ▸ q

theorem run_sound (n : Nat) : ∀ w st st', run n w st = some st' → (∀ p ∈ st', Ref p.1 p.2) → ∀ p ∈ st, Ref p.1 p.2 := by
  induction n with
  | zero => intro w st st' h; have h : some st = some st' := h; cases h; exact id
  | succ n ih =>
    intro w st st' h hr
    have h : (frc w fun w => frc (Nat.land w 7) fun c => frc (Nat.land (Nat.shiftRight w 3) 0x1fffff) fun a =>
      List.rec none (fun p st _ => Prod.rec (fun K X =>
      cond (Nat.beq c 0)
        (cond (Nat.ble (Nat.succ a) 440) (frc (Nat.lor K (clo a)) fun K1 => frc (Nat.lor X (Nat.shiftLeft 1 a)) fun X1 =>
          run n (Nat.shiftRight w 24) ((K1, X) :: (K, X1) :: st)) none)
        (cond (leaf c a K X) (run n (Nat.shiftRight w 24) st) none)) p) st) = some st' := h
    simp only [frc_eq] at h
    cases st with
    | nil => cases h
    | cons p st =>
      obtain ⟨K, X⟩ := p
      dsimp only at h
      cases c : Nat.beq (Nat.land w 7) 0
      · rw [c, Bool.cond_false] at h
        cases l : leaf (Nat.land w 7) (Nat.land (Nat.shiftRight w 3) 0x1fffff) K X
        · rw [l] at h; cases h
        · rw [l, Bool.cond_true] at h
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact leaf_sound l
          · exact ih _ _ _ h hr p hp
      · rw [c, Bool.cond_true] at h
        cases l : Nat.ble (Nat.succ (Nat.land (Nat.shiftRight w 3) 0x1fffff)) 440
        · rw [l] at h; cases h
        · rw [l, Bool.cond_true] at h
          have k := ih _ _ _ h hr
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact split_sound (Nat.le_of_ble_eq_true l) (k _ (.head _)) (k _ (.tail _ (.head _)))
          · exact k p (.tail _ (.tail _ hp))

theorem eqSt_eq : ∀ s t, eqSt s t = true → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqSt] at h
  | _ :: _, [], h => by simp [eqSt] at h
  | (a, b) :: s, (c, d) :: t, h => by
    simp only [eqSt, cnd, Nat.beq_eq] at h
    rw [h.1, h.2.1, eqSt_eq s t h.2.2]

theorem runs_sound {n w : Nat} {s t : List (Nat × Nat)} (h : runs n w s t = true) (ht : ∀ p ∈ t, Ref p.1 p.2) :
    ∀ p ∈ s, Ref p.1 p.2 := by
  unfold runs at h
  cases q : run n w s with
  | none => rw [q] at h; cases h
  | some r =>
    rw [q] at h
    have := eqSt_eq r t h
    exact run_sound n w s t (this ▸ q) ht

end EqualProducts
