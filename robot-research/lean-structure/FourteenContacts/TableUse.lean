import FourteenContacts.Large0
import FourteenContacts.Large1
import FourteenContacts.Large2
import FourteenContacts.Code

/-! The table for matrices with indices in `Fin 5`, and the weights at a loose basis. -/

open Finset

namespace FourteenContacts

theorem large_all : ∀ a ≤ 2, ∀ b ≤ 2, ∀ c ≤ 2, run (decr 682) [1073741888, 4295032832, 17246978048, 1099511628032, 4398046773248, 17592454479872, 70643622084608] (a * K 0 1 + b * K 0 2 + c * K 1 2) = true := by
  intro a ha b hb c hc
  interval_cases a <;> interval_cases b <;> interval_cases c
  exacts [large000, large001, large002, large010, large011, large012, large020, large021, large022, large100, large101, large102, large110, large111, large112, large120, large121, large122,
    large200, large201, large202, large210, large211, large212, large220, large221, large222]

/-! ### The table only looks at indices below five -/

theorem su_congr {α : Type} {f g : α → ℕ} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → su f l = su g l
  | [], _ => rfl
  | a :: l, h => by simp only [su]; rw [h a (by simp), su_congr fun b hb => h b (by simp [hb])]

theorem all_congr' {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.all p = l.all q
  | [], _ => rfl
  | a :: l, h => by rw [List.all_cons, List.all_cons, h a (by simp), all_congr' fun b hb => h b (by simp [hb])]

theorem go_congr {w w' : ℕ → ℕ} {ok ok' : ℕ → ℕ → Bool} : ∀ {l S : List ℕ}, (∀ i ∈ l, w i = w' i) → (∀ i ∈ l, ∀ j ∈ l ++ S, ok i j = ok' i j) → go w ok l S = go w' ok' l S
  | [], _, _, _ => rfl
  | i :: l, S, h1, h2 => by
    have a : S.all (ok i) = S.all (ok' i) := all_congr' fun j hj => h2 i (by simp) j (by simp [hj])
    have b := go_congr (l := l) (S := S) (fun k hk => h1 k (by simp [hk])) fun k hk j hj => h2 k (by simp [hk]) j (by simp at hj ⊢; tauto)
    have d := go_congr (l := l) (S := i :: S) (fun k hk => h1 k (by simp [hk])) fun k hk j hj => h2 k (by simp [hk]) j (by simp at hj ⊢; tauto)
    simp only [go]; rw [a, b, d, h1 i (by simp)]

theorem lt_of_five {i : ℕ} (h : i ∈ five) : i < 5 := by simp [five] at h; omega
theorem lt_of_pl {p : ℕ × ℕ} (h : p ∈ pl) : p.1 < 5 ∧ p.2 < 5 ∧ p.1 < p.2 := by
  simp only [pl, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem good_congr {r r' : ℕ → ℕ} {m m' : Mat} (hr : ∀ i < 5, r i = r' i) (hm : ∀ i < 5, ∀ j < 5, m i j = m' i j) : good r m = good r' m' := by
  have c : ∀ i < 5, ∀ j < 5, cn m i j = cn m' i j := fun i hi j hj => by
    simp only [cn, hm i hi 0 (by decide), hm i hi 1 (by decide), hm i hi 2 (by decide), hm i hi 3 (by decide), hm i hi 4 (by decide), hm j hj 0 (by decide), hm j hj 1 (by decide), hm j hj 2 (by decide), hm j hj 3 (by decide), hm j hj 4 (by decide)]
  have q : quick r m = quick r' m' := all_congr' fun p hp => by
    obtain ⟨h1, h2, -⟩ := lt_of_pl hp; simp only [c _ h1 _ h2, hm _ h1 _ h2, hr _ h1, hr _ h2]
  have i1 : inner m = inner m' := su_congr fun p hp => by obtain ⟨h1, h2, -⟩ := lt_of_pl hp; rw [hm _ h1 _ h2]
  have o1 : once m = once m' := su_congr fun p hp => by obtain ⟨h1, h2, -⟩ := lt_of_pl hp; rw [hm _ h1 _ h2, c _ h1 _ h2]
  have m1 : met r = met r' := su_congr fun i hi => by rw [hr _ (lt_of_five hi)]
  have cs : su (fun p => cost r m p.1 p.2) pl = su (fun p => cost r' m' p.1 p.2) pl := su_congr fun p hp => by
    obtain ⟨h1, h2, -⟩ := lt_of_pl hp; simp only [cost, c _ h1 _ h2, hm _ h1 _ h2, hr _ h1, hr _ h2]
  have b1 : best r (ind m) = best r' (ind m') := go_congr (fun i hi => by rw [hr _ (lt_of_five hi)]) fun i hi j hj => by
    simp only [ind]; rw [hm _ (lt_of_five hi) _ (lt_of_five (by simpa using hj))]
  have b2 : best r (adm m) = best r' (adm m') := go_congr (fun i hi => by rw [hr _ (lt_of_five hi)]) fun i hi j hj => by
    simp only [adm]; rw [hm _ (lt_of_five hi) _ (lt_of_five (by simpa using hj)), c _ (lt_of_five hi) _ (lt_of_five (by simpa using hj))]
  have x1 : exc r m = exc r' m' := by
    simp only [exc, i1, hr 0 (by decide), hr 1 (by decide), hr 2 (by decide), hr 3 (by decide), hr 4 (by decide), hm 2 (by decide) 3 (by decide), hm 2 (by decide) 4 (by decide), hm 3 (by decide) 4 (by decide)]
  simp only [good, bound, q, i1, o1, m1, cs, b1, b2, x1]

theorem decr_eq {r : ℕ → ℕ} (h : ∀ i < 5, r i ≤ 3) : ∀ i < 5, decr (r 0 + r 1 * 4 + r 2 * 16 + r 3 * 64 + r 4 * 256) i = r i := by
  have la : ∀ N, Nat.land N 3 = N % 4 := fun N => Nat.and_two_pow_sub_one_eq_mod N 2
  have sh : ∀ N k, Nat.shiftRight N k = N / 2 ^ k := fun N k => Nat.shiftRight_eq_div_pow N k
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide); have h3 := h 3 (by decide); have h4 := h 4 (by decide)
  intro i hi
  unfold decr; rw [la, sh]
  interval_cases i <;> norm_num <;> omega

/-- The properties of the marked graph that are used. -/
structure Valid (r : ℕ → ℕ) (m : Mat) : Prop where
  square : ∀ i < 5, ∀ j < 5, i ≠ j → ∀ k < 5, ∀ l < 5, m i k ≠ 0 → m j k ≠ 0 → m i l ≠ 0 → m j l ≠ 0 → k = l
  tri : ∀ i < 5, ∀ j < 5, m i j = 2 → ∀ k < 5, m i k ≠ 0 → m j k = 0
  centre : ∀ i < 5, ∀ j < 5, m i j ≠ 0 → 2 ≤ r i
  two : ∀ i < 5, ∀ j < 5, m i j = 2 → r i = 2
  small : ∀ i < 5, ∀ j < 5, m i j ≤ 2
  symm : ∀ i < 5, ∀ j < 5, m i j = m j i
  diag : ∀ i < 5, m i i = 0

theorem cn_zero {m : Mat} {i j : ℕ} : cn m i j = 0 ↔ ∀ k < 5, m i k ≠ 0 → m j k = 0 := by
  constructor
  · intro h k hk h1
    by_contra h2
    unfold cn at h; simp only [Nat.add_eq_zero_iff] at h
    have : cond (Nat.beq (m i k) 0 || Nat.beq (m j k) 0) 0 1 = 0 := by interval_cases k <;> tauto
    have a : Nat.beq (m i k) 0 = false := by rw [Bool.eq_false_iff]; exact fun e => h1 (Nat.eq_of_beq_eq_true e)
    have b : Nat.beq (m j k) 0 = false := by rw [Bool.eq_false_iff]; exact fun e => h2 (Nat.eq_of_beq_eq_true e)
    rw [a, b] at this; exact absurd this (by decide)
  · intro h
    have z : ∀ k < 5, cond (Nat.beq (m i k) 0 || Nat.beq (m j k) 0) 0 1 = 0 := fun k hk => by
      by_cases a : m i k = 0
      · rw [a]; rfl
      · rw [h k hk a]; cases Nat.beq (m i k) 0 <;> rfl
    unfold cn; simp only [z 0 (by decide), z 1 (by decide), z 2 (by decide), z 3 (by decide), z 4 (by decide)]

theorem quick_of {r : ℕ → ℕ} {m : Mat} (v : Valid r m) : quick r m = true := by
  have le1 : ∀ i < 5, ∀ j < 5, i ≠ j → cn m i j ≤ 1 := by
    intro i hi j hj ij
    have u := v.square i hi j hj ij
    have key : ∀ t0 t1 t2 t3 t4 : Bool, (t0 && t1 || t0 && t2 || t0 && t3 || t0 && t4 || t1 && t2 || t1 && t3 || t1 && t4 || t2 && t3 || t2 && t4 || t3 && t4) = false →
      cond (!t0) 0 1 + cond (!t1) 0 1 + cond (!t2) 0 1 + cond (!t3) 0 1 + cond (!t4) 0 1 ≤ 1 := by decide
    have tr : ∀ k, (Nat.beq (m i k) 0 || Nat.beq (m j k) 0) = !(m i k ≠ 0 && m j k ≠ 0) := fun k => by
      cases m i k <;> cases m j k <;> rfl
    unfold cn; simp only [tr]
    apply key
    by_contra hn
    simp only [Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
    rcases hn with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h <;> exact absurd (u _ (by decide) _ (by decide) h.1.1 h.1.2 h.2.1 h.2.2) (by decide)
  unfold quick
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨h1, h2, h3⟩ := lt_of_pl hp
  have c1 := v.centre _ h1 _ h2; have c2 := v.centre _ h2 _ h1; have t1 := v.two _ h1 _ h2; have t2 := v.two _ h2 _ h1
  rw [← v.symm _ h1 _ h2] at c2 t2
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  refine ⟨⟨le1 _ h1 _ h2 h3.ne, ?_⟩, ?_⟩
  · by_cases h : m p.1 p.2 = 0
    · exact .inl h
    · exact .inr ⟨c1 h, c2 h⟩
  · by_cases h : m p.1 p.2 = 2
    · exact .inr ⟨⟨t1 h, t2 h⟩, cn_zero.2 (v.tri _ h1 _ h2 h)⟩
    · exact .inl h

theorem bound_mono (r : ℕ → ℕ) (m : Mat) {L L' : ℕ} (h : L ≤ L') : bound r m L ≤ bound r m L' :=
  Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _) (Nat.mul_le_mul_right _ (min_le_min_right _ h))

set_option maxRecDepth 100000 in
theorem few : ∀ r0 r1 r2 r3 r4 : Fin 4, 1 ≤ r0.val → (r0.val ≤ r1.val ∧ r1.val ≤ r2.val ∧ r2.val ≤ r3.val ∧ r3.val ≤ r4.val) →
    r0.val.choose 2 + r1.val.choose 2 + r2.val.choose 2 + r3.val.choose 2 + r4.val.choose 2 ≤ 5 →
    (r0.val = 2 ∧ r1.val = 2 ∧ r2.val = 2 ∧ r3.val = 2 ∧ r4.val = 2) ∨ (r0.val = 1 ∧ r1.val = 2 ∧ r2.val = 2 ∧ r3.val = 2 ∧ r4.val = 2) ∨
      (r0.val = 1 ∧ r1.val = 1 ∧ r0.val + r1.val * 4 + r2.val * 16 + r3.val * 64 + r4.val * 256 ∈ [341, 597, 661, 677, 853, 917, 933]) := by decide +kernel

theorem k03 : K 0 3 = 1073741888 := by unfold K; norm_num
theorem k12 : K 1 2 = 4210688 := by unfold K; norm_num
theorem k13 : K 1 3 = 4295032832 := by unfold K; norm_num
theorem k23 : K 2 3 = 17246978048 := by unfold K; norm_num
theorem k04 : K 0 4 = 1099511628032 := by unfold K; norm_num
theorem k14 : K 1 4 = 4398046773248 := by unfold K; norm_num
theorem k24 : K 2 4 = 17592454479872 := by unfold K; norm_num
theorem k34 : K 3 4 = 70643622084608 := by unfold K; norm_num

theorem ec7 {A v0 v1 v2 v3 v4 v5 v6 k0 k1 k2 k3 k4 k5 k6 l0 l1 l2 l3 l4 l5 l6 : ℕ} (h0 : k0 = l0) (h1 : k1 = l1) (h2 : k2 = l2) (h3 : k3 = l3) (h4 : k4 = l4) (h5 : k5 = l5) (h6 : k6 = l6) : A + v0 * k0 + v1 * k1 + v2 * k2 + v3 * k3 + v4 * k4 + v5 * k5 + v6 * k6 = A + (List.zipWith (· * ·) [v0, v1, v2, v3, v4, v5, v6] [l0, l1, l2, l3, l4, l5, l6]).sum := by
  subst h0 h1 h2 h3 h4 h5 h6
  simp [Nat.add_assoc]
theorem es6 {v0 v1 v2 v3 v4 v5 k0 k1 k2 k3 k4 k5 l0 l1 l2 l3 l4 l5 z0 z1 z2 z3 : ℕ} (h0 : k0 = l0) (h1 : k1 = l1) (h2 : k2 = l2) (h3 : k3 = l3) (h4 : k4 = l4) (h5 : k5 = l5) : 0 * z0 + 0 * z1 + v0 * k0 + 0 * z2 + v1 * k1 + v2 * k2 + 0 * z3 + v3 * k3 + v4 * k4 + v5 * k5 = 0 + (List.zipWith (· * ·) [v0, v1, v2, v3, v4, v5] [l0, l1, l2, l3, l4, l5]).sum := by
  subst h0 h1 h2 h3 h4 h5
  simp [Nat.add_assoc]
theorem es3 {v0 v1 v2 k0 k1 k2 l0 l1 l2 z0 z1 z2 z3 z4 z5 z6 : ℕ} (h0 : k0 = l0) (h1 : k1 = l1) (h2 : k2 = l2) : 0 * z0 + 0 * z1 + 0 * z2 + 0 * z3 + 0 * z4 + v0 * k0 + 0 * z5 + 0 * z6 + v1 * k1 + v2 * k2 = 0 + (List.zipWith (· * ·) [v0, v1, v2] [l0, l1, l2]).sum := by
  subst h0 h1 h2
  simp [Nat.add_assoc]

attribute [local irreducible] K

theorem use_large {m : Mat} (b : ∀ i < 5, ∀ j < 5, m i j ≤ 2) : good (decr 682) (dec (code m)) = true := by
  have h := run_of (large_all _ (b 0 (by decide) 1 (by decide)) _ (b 0 (by decide) 2 (by decide)) _ (b 1 (by decide) 2 (by decide)))
    [m 0 3, m 1 3, m 2 3, m 0 4, m 1 4, m 2 4, m 3 4] rfl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [b 0 (by decide) 3 (by decide), b 1 (by decide) 3 (by decide), b 2 (by decide) 3 (by decide), b 0 (by decide) 4 (by decide), b 1 (by decide) 4 (by decide), b 2 (by decide) 4 (by decide), b 3 (by decide) 4 (by decide)])
  have ec : code m = m 0 1 * K 0 1 + m 0 2 * K 0 2 + m 1 2 * K 1 2 + (List.zipWith (· * ·) [m 0 3, m 1 3, m 2 3, m 0 4, m 1 4, m 2 4, m 3 4] [1073741888, 4295032832, 17246978048, 1099511628032, 4398046773248, 17592454479872, 70643622084608]).sum := by
    unfold code; exact ec7 k03 k13 k23 k04 k14 k24 k34
  rw [ec]; exact h

theorem use_middle {m : Mat} (b : ∀ i < 5, ∀ j < 5, m i j ≤ 2) (z0 : ∀ j < 5, m 0 j = 0) : good (decr 681) (dec (code m)) = true := by
  have h := run_of middle
    [m 1 2, m 1 3, m 2 3, m 1 4, m 2 4, m 3 4] rfl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [b 1 (by decide) 2 (by decide), b 1 (by decide) 3 (by decide), b 2 (by decide) 3 (by decide), b 1 (by decide) 4 (by decide), b 2 (by decide) 4 (by decide), b 3 (by decide) 4 (by decide)])
  have ec : code m = 0 + (List.zipWith (· * ·) [m 1 2, m 1 3, m 2 3, m 1 4, m 2 4, m 3 4] [4210688, 4295032832, 17246978048, 4398046773248, 17592454479872, 70643622084608]).sum := by
    unfold code; rw [z0 1 (by decide), z0 2 (by decide), z0 3 (by decide), z0 4 (by decide)]
    exact es6 k12 k13 k23 k14 k24 k34
  rw [ec]; exact h

theorem use_small {m : Mat} (b : ∀ i < 5, ∀ j < 5, m i j ≤ 2) {R : ℕ} (hR : R ∈ [341, 597, 661, 677, 853, 917, 933]) (z0 : ∀ j < 5, m 0 j = 0) (z1 : ∀ j < 5, m 1 j = 0) : good (decr R) (dec (code m)) = true := by
  have h := run_of (small _ hR)
    [m 2 3, m 2 4, m 3 4] rfl (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro a (rfl | rfl | rfl)
      exacts [b 2 (by decide) 3 (by decide), b 2 (by decide) 4 (by decide), b 3 (by decide) 4 (by decide)])
  have ec : code m = 0 + (List.zipWith (· * ·) [m 2 3, m 2 4, m 3 4] [17246978048, 17592454479872, 70643622084608]).sum := by
    unfold code; rw [z0 1 (by decide), z0 2 (by decide), z0 3 (by decide), z0 4 (by decide), z1 2 (by decide), z1 3 (by decide), z1 4 (by decide)]
    exact es3 k23 k24 k34
  rw [ec]; exact h

/-- **The table**: at most 15, with one exception. -/
theorem table {r : ℕ → ℕ} {m : Mat} (v : Valid r m) (lo : ∀ i < 5, 1 ≤ r i) (hi : ∀ i < 5, r i ≤ 3) (mono : r 0 ≤ r 1 ∧ r 1 ≤ r 2 ∧ r 2 ≤ r 3 ∧ r 3 ≤ r 4)
    (five : (r 0).choose 2 + (r 1).choose 2 + (r 2).choose 2 + (r 3).choose 2 + (r 4).choose 2 ≤ 5) {L : ℕ} (hL : L + met r ≤ 9 + inner m) : bound r m L ≤ 15 ∨ exc r m = true := by
  suffices g : good r m = true by
    unfold good at g
    rw [quick_of v, Nat.ble_eq_true_of_le (show met r ≤ 9 + inner m by omega)] at g
    simp only [Bool.cond_true, Bool.or_eq_true, Nat.ble_eq] at g
    refine g.imp (fun g => le_trans ?_ g) id
    exact bound_mono r m (by omega)
  have dc := dec_code v.small v.symm v.diag
  rw [← good_congr (decr_eq hi) dc]
  have z : ∀ i < 5, r i = 1 → ∀ j < 5, m i j = 0 := fun i hi h j hj => by by_contra k; have := v.centre i hi j hj k; omega
  have l0 := lo 0 (by decide); have l1 := lo 1 (by decide); have l2 := lo 2 (by decide); have l3 := lo 3 (by decide); have l4 := lo 4 (by decide)
  have u0 := hi 0 (by decide); have u1 := hi 1 (by decide); have u2 := hi 2 (by decide); have u3 := hi 3 (by decide); have u4 := hi 4 (by decide)
  have cases := few ⟨r 0, by omega⟩ ⟨r 1, by omega⟩ ⟨r 2, by omega⟩ ⟨r 3, by omega⟩ ⟨r 4, by omega⟩ l0 mono five
  simp only at cases
  rcases cases with ⟨e0, e1, e2, e3, e4⟩ | ⟨e0, e1, e2, e3, e4⟩ | ⟨e0, e1, hs⟩
  · rw [e0, e1, e2, e3, e4]; exact use_large v.small
  · rw [e0, e1, e2, e3, e4]; exact use_middle v.small (z 0 (by decide) e0)
  · exact use_small v.small hs (z 0 (by decide) e0) (z 1 (by decide) e1)

/-- A compatible set weighs at most `go`. -/
theorem le_go {w : ℕ → ℕ} {ok : ℕ → ℕ → Bool} {p : ℕ → Bool} : ∀ {l S : List ℕ}, (∀ i ∈ l, p i = true → ∀ s ∈ S, ok i s = true) → (∀ i ∈ l, ∀ j ∈ l, p i = true → p j = true → ok i j = true) →
    su (fun i => cond (p i) (w i) 0) l ≤ go w ok l S
  | [], _, _, _ => le_rfl
  | i :: l, S, h1, h2 => by
    have a := le_go (w := w) (ok := ok) (p := p) (l := l) (S := S) (fun k hk => h1 k (by simp [hk])) fun k hk j hj => h2 k (by simp [hk]) j (by simp [hj])
    simp only [su, go]
    cases hp : p i
    · simp only [cond_false, zero_add]
      cases S.all (ok i)
      · exact a
      · exact a.trans (le_max_left _ _)
    · have b := le_go (w := w) (ok := ok) (p := p) (l := l) (S := i :: S) (fun k hk pk s hs => by
        rcases List.mem_cons.1 hs with rfl | hs
        · exact h2 k (by simp [hk]) s (by simp) pk hp
        · exact h1 k (by simp [hk]) pk s hs) fun k hk j hj => h2 k (by simp [hk]) j (by simp [hj])
      have : S.all (ok i) = true := List.all_eq_true.2 (h1 i (by simp) hp)
      rw [this]; simp only [cond_true]
      exact (Nat.add_le_add_left b _).trans (le_max_right _ _)

end FourteenContacts
