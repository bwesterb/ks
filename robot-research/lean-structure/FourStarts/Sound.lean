import FourStarts.Check

/-!
# The test is sound

`Rep G k B W f`: the number `B` is the graph on `W` for the names `f 0, …, f (k-1)`.  `Valid k e m N`: every
graph on `k` vertices without a ring of four and with at least `e` edges is among the `m` graphs of `N`, up to
names.  `Valid.step`: from `k` to `k + 1` vertices, by removing a vertex of least degree.
-/

namespace FourStarts

open Classical NoFourfold SevenStarts SixStarts

lemma rw_bit {B i j : ℕ} (hj : j < 16) : (rw' B i).testBit j = B.testBit (16 * i + j) := by
  unfold rw'
  rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hj]

lemma countP_card {k : ℕ} (p : ℕ → Bool) : (List.range k).countP p = ((Finset.range k).filter fun i => p i = true).card := by
  rw [List.countP_eq_length_filter, Finset.card_def]
  show _ = Multiset.card (Multiset.filter _ (Multiset.range k))
  rw [Multiset.range, Multiset.filter_coe, Multiset.coe_card]
  congr 1
  exact List.filter_congr fun i _ => by simp

lemma mem_el {k B x : ℕ} : x ∈ el k B ↔ (∃ i < k, ∃ j < k, x = 16 * i + j) ∧ B.testBit x = true := by
  unfold el plc
  rw [List.mem_filter, List.mem_flatMap]
  simp only [List.mem_map, List.mem_range]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩

lemma el_length (k B : ℕ) : (el k B).length =
    ((Finset.range k ×ˢ Finset.range k).filter fun p => B.testBit (16 * p.1 + p.2) = true).card := by
  have h1 : (el k B).length =
      ((List.range k).map fun i => (List.range k).countP fun j => B.testBit (16 * i + j)).sum := by
    unfold el plc
    rw [List.filter_flatMap, List.length_flatMap]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    rw [List.filter_map, List.length_map, List.countP_eq_length_filter]; rfl
  have h2 : ∀ g : ℕ → ℕ, ((List.range k).map g).sum = ∑ i ∈ Finset.range k, g i := fun g => by
    simp [Finset.sum, Finset.range, Multiset.range]
  rw [h1, h2, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [countP_card, Finset.card_filter]

variable {V : Type} {G : SimpleGraph V}

/-- `B` is the table of the graph on `W`, for the names `f 0, …, f (k-1)`. -/
structure Rep (G : SimpleGraph V) (k B : ℕ) (W : Finset V) (f : ℕ → V) : Prop where
  inj : ∀ i < k, ∀ j < k, f i = f j → i = j
  im : (Finset.range k).image f = W
  adj : ∀ i < k, ∀ j < k, B.testBit (16 * i + j) = decide (G.Adj (f i) (f j))
  tot : B >>> 240 = pairs G W W
  small : ∀ i < k, rw' B i < 2 ^ k

/-- The list contains every graph on `k` vertices without a ring of four that has at least `e` edges. -/
def Valid (k e m : ℕ) (N : List ℕ) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), NoSquare G → ∀ W : Finset V, W.card = k → 2 * e ≤ pairs G W W →
    ∃ i < m, ∃ f, Rep G k (gr N i) W f

lemma Rep.mem {k B : ℕ} {W : Finset V} {f : ℕ → V} (h : Rep G k B W f) {i : ℕ} (hi : i < k) : f i ∈ W :=
  h.im ▸ Finset.mem_image_of_mem f (Finset.mem_range.2 hi)

lemma Rep.count {k B : ℕ} {W : Finset V} {f : ℕ → V} (h : Rep G k B W f) (Q : V → Prop)
    [DecidablePred Q] :
    (W.filter Q).card = ((Finset.range k).filter fun i => Q (f i)).card := by
  rw [← h.im, Finset.filter_image, Finset.card_image_of_injOn]
  intro i hi j hj e
  exact h.inj i (by simpa using (Finset.mem_filter.1 hi).1) j (by simpa using (Finset.mem_filter.1 hj).1) e

lemma Rep.dgr_eq {k B : ℕ} {W : Finset V} {f : ℕ → V} (h : Rep G k B W f) (hk : k ≤ 15) {i : ℕ} (hi : i < k) :
    dgr k B i = dg G W (f i) := by
  unfold dgr dg
  rw [countP_card, h.count]
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [rw_bit (by omega), h.adj i hi j hj]; simp

/-- Two rows with a common one. -/
lemma Rep.common {k B : ℕ} {W : Finset V} {f : ℕ → V} (h : Rep G k B W f) (hk : k ≤ 15) {i j : ℕ} (hi : i < k)
    (hj : j < k) : ((rw' B i &&& rw' B j) == 0) = false ↔ ∃ z ∈ W, G.Adj (f i) z ∧ G.Adj (f j) z := by
  rw [beq_eq_false_iff_ne]
  constructor
  · intro hn
    by_contra hc
    push Not at hc
    refine hn (Nat.eq_of_testBit_eq fun a => ?_)
    rw [Nat.zero_testBit, Nat.testBit_and]
    by_contra h3
    simp only [Bool.not_eq_false, Bool.and_eq_true] at h3
    have ha : a < k := by
      by_contra ha
      have := Nat.testBit_lt_two_pow ((h.small i hi).trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 ha)))
      rw [this] at h3; exact absurd h3.1 (by simp)
    rw [rw_bit (by omega), rw_bit (by omega), h.adj i hi a ha, h.adj j hj a ha] at h3
    simp only [decide_eq_true_eq] at h3
    exact hc _ (h.mem ha) h3.1 h3.2
  · rintro ⟨z, hz, h1, h2⟩ h0
    rw [← h.im] at hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
    have ha := Finset.mem_range.1 ha
    have := congrArg (fun x => Nat.testBit x a) h0
    simp only [Nat.zero_testBit, Nat.testBit_and] at this
    rw [rw_bit (by omega), rw_bit (by omega), h.adj i hi a ha, h.adj j hj a ha] at this
    simp [h1, h2] at this

/-! ### The choice of neighbours -/

lemma ext_mem {B : ℕ} {P : ℕ → Prop} (H : ∀ x y, P x → P y → x ≠ y → (rw' B x &&& rw' B y) == 0) :
    ∀ (o : List ℕ) (r : ℕ) (l : List ℕ), o.Nodup → (∀ y ∈ l, P y ∧ y ∉ o) → (o.filter fun x => P x).length = r →
      ∃ l' ∈ ext B o r l, (∀ i, i ∈ l' ↔ i ∈ l ∨ (i ∈ o ∧ P i)) ∧ l'.length = l.length + r := by
  intro o
  induction o with
  | nil =>
    intro r l _ _ hr
    obtain rfl : r = 0 := by simpa using hr.symm
    exact ⟨l, by simp [ext], by simp, rfl⟩
  | cons x o ih =>
    intro r l hn hl hr
    obtain ⟨xo, hn⟩ := List.nodup_cons.1 hn
    have hl' : ∀ y ∈ l, P y ∧ y ∉ o := fun y hy => ⟨(hl y hy).1, fun h => (hl y hy).2 (List.mem_cons_of_mem _ h)⟩
    by_cases hx : P x
    · rw [List.filter_cons_of_pos (by simpa using hx), List.length_cons] at hr
      obtain ⟨r, rfl⟩ : ∃ s, r = s + 1 := ⟨_, hr.symm⟩
      obtain ⟨l', h1, h2, h3⟩ := ih r (x :: l) hn (fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨hx, xo⟩
        · exact hl' y hy) (by omega)
      have hc : cmp B x l = true := by
        unfold cmp; rw [List.all_eq_true]
        exact fun y hy => H x y hx (hl y hy).1 fun e => (hl y hy).2 (e ▸ List.mem_cons_self)
      refine ⟨l', ?_, fun i => ?_, by rw [h3, List.length_cons]; omega⟩
      · rw [ext, ite_eq_left hc]; exact List.mem_append_left _ h1
      · rw [h2, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | h) | h)
          exacts [Or.inr ⟨Or.inl rfl, hx⟩, Or.inl h, Or.inr ⟨Or.inr h.1, h.2⟩]
        · rintro (h | ⟨rfl | h, h'⟩)
          exacts [Or.inl (Or.inr h), Or.inl (Or.inl rfl), Or.inr ⟨h, h'⟩]
    · rw [List.filter_cons_of_neg (by simpa using hx)] at hr
      obtain ⟨l', h1, h2, h3⟩ := ih r l hn hl' hr
      refine ⟨l', ?_, fun i => ?_, h3⟩
      · cases r with
        | zero => rw [ext] at h1 ⊢; exact h1
        | succ r => rw [ext]; exact List.mem_append_right _ h1
      · rw [h2, List.mem_cons]
        constructor
        · rintro (h | h)
          exacts [Or.inl h, Or.inr ⟨Or.inr h.1, h.2⟩]
        · rintro (h | ⟨rfl | h, h'⟩)
          exacts [Or.inl h, absurd h' hx, Or.inr ⟨h, h'⟩]

lemma cmpAll_of {B : ℕ} {P : ℕ → Prop} (H : ∀ x y, P x → P y → x ≠ y → (rw' B x &&& rw' B y) == 0) :
    ∀ l : List ℕ, l.Nodup → (∀ y ∈ l, P y) → cmpAll B l = true
  | [], _, _ => rfl
  | x :: l, hn, hl => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    rw [cmpAll, Bool.and_eq_true]
    refine ⟨?_, cmpAll_of H l h2 fun y hy => hl y (List.mem_cons_of_mem _ hy)⟩
    unfold cmp; rw [List.all_eq_true]
    exact fun y hy => H x y (hl x List.mem_cons_self) (hl y (List.mem_cons_of_mem _ hy)) fun e => h1 (e ▸ hy)

lemma split_length {P : ℕ → Prop} {A C : ℕ → Bool} : ∀ R : List ℕ,
    (∀ x ∈ R, (A x = true → P x ∧ C x = false) ∧ (P x → A x = true ∨ C x = true)) →
    (R.filter fun x => P x).length = (R.filter A).length + ((R.filter C).filter fun x => P x).length
  | [], _ => rfl
  | x :: R, h => by
    have ih := split_length R fun y hy => h y (List.mem_cons_of_mem _ hy)
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    rcases Bool.eq_false_or_eq_true (A x) with a | a
    · obtain ⟨p, c⟩ := h1 a
      rw [List.filter_cons_of_pos (by simpa using p), List.filter_cons_of_pos a,
        List.filter_cons_of_neg (by simp [c]), List.length_cons, List.length_cons, ih]
      omega
    · rw [List.filter_cons_of_neg (p := A) (by simp [a])]
      by_cases p : P x
      · have c := (h2 p).resolve_left (by simp [a])
        rw [List.filter_cons_of_pos (by simpa using p), List.filter_cons_of_pos (p := C) c,
          List.filter_cons_of_pos (by simpa using p), List.length_cons, List.length_cons, ih]
        omega
      · rw [List.filter_cons_of_neg (by simpa using p), ih]
        rcases Bool.eq_false_or_eq_true (C x) with c | c
        · rw [List.filter_cons_of_pos (p := C) c, List.filter_cons_of_neg (by simpa using p)]
        · rw [List.filter_cons_of_neg (p := C) (by simp [c])]

/-- The neighbours of the new vertex are found. -/
lemma kids_mem {k e B : ℕ} {W : Finset V} {f : ℕ → V} (h : Rep G k B W f) (hk : k ≤ 15) (hN : NoSquare G) {v : V}
    (hv : v ∉ W) (he : 2 * e ≤ pairs G W W + 2 * dg G W v)
    (ha : dg G W v * (k + 1) ≤ pairs G W W + 2 * dg G W v)
    (hm : ∀ u ∈ W, dg G W v ≤ dg G W u + if G.Adj u v then 1 else 0) :
    ∃ l ∈ kids k e B, (∀ i, i ∈ l ↔ i < k ∧ G.Adj v (f i)) ∧ l.length = dg G W v := by
  set c := dg G W v with hc
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, ∀ i, P i ↔ i < k ∧ G.Adj v (f i) := ⟨_, fun _ => Iff.rfl⟩
  have cP : ((List.range k).filter fun i => P i).length = c := by
    rw [← List.countP_eq_length_filter, countP_card, hc, dg, h.count]
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    simp [hP, Finset.mem_range.1 hi]
  have H : ∀ x y, P x → P y → x ≠ y → (rw' B x &&& rw' B y) == 0 := by
    intro x y px py xy
    obtain ⟨hx, vx⟩ := (hP x).1 px
    obtain ⟨hy, vy⟩ := (hP y).1 py
    by_contra hn
    obtain ⟨z, hz, h1, h2⟩ := (h.common hk hx hy).1 (by simpa using hn)
    rcases hN v (f x) z (f y) vx h1 h2.symm vy.symm with e | e
    · exact hv (e ▸ hz)
    · exact xy (h.inj x hx y hy e)
  have dgr' : ∀ i < k, dgr k B i = dg G W (f i) := fun i hi => h.dgr_eq hk hi
  have low : ∀ i < k, c ≤ dgr k B i + if G.Adj v (f i) then 1 else 0 := fun i hi => by
    have := hm _ (h.mem hi); rw [dgr' i hi]; simpa [G.adj_comm] using this
  have low' : ∀ i < k, c ≤ dgr k B i + 1 := fun i hi => (low i hi).trans (by split_ifs <;> omega)
  set l := (List.range k).filter fun i => dgr k B i + 1 == c with hl
  set o := (List.range k).filter fun i => Nat.ble c (dgr k B i) with ho
  have lP : ∀ y ∈ l, P y := fun y hy => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    have h1 := List.mem_range.1 h1
    have := low y h1
    have h2 : dgr k B y + 1 = c := by simpa using h2
    by_cases hh : G.Adj v (f y)
    · exact (hP y).2 ⟨h1, hh⟩
    · rw [ite_eq_right hh] at this; omega
  have lo : ∀ y ∈ l, y ∉ o := fun y hy hy' => by
    have h2 : dgr k B y + 1 = c := by simpa using (List.mem_filter.1 hy).2
    have h3 := Nat.le_of_ble_eq_true (List.mem_filter.1 hy').2
    omega
  have sp := split_length (P := P) (A := fun i => dgr k B i + 1 == c) (C := fun i => Nat.ble c (dgr k B i))
    (List.range k) (fun x hx => by
      have hx := List.mem_range.1 hx
      refine ⟨fun h => ⟨lP x (List.mem_filter.2 ⟨List.mem_range.2 hx, h⟩), ?_⟩, fun _ => ?_⟩
      · have h : dgr k B x + 1 = c := by simpa using h
        rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
      · rw [Nat.ble_eq, beq_iff_eq]; have := low' x hx; omega)
  rw [cP] at sp
  change c = l.length + (o.filter fun x => P x).length at sp
  obtain ⟨l', h1, h2, h3⟩ := ext_mem H o (c - l.length) l (List.nodup_range.filter _)
    (fun y hy => ⟨lP y hy, lo y hy⟩) (by omega)
  refine ⟨l', List.mem_flatMap.2 ⟨c, List.mem_range.2 ?_, ?_⟩, fun i => ?_, by omega⟩
  · have : c ≤ k := by rw [← cP]; exact (List.length_filter_le _ _).trans_eq (by simp)
    omega
  · unfold kidc
    rw [ite_eq_left (by
      rw [h.tot]
      exact ⟨he, ha, List.all_eq_true.2 fun i hi => by simpa using low' i (List.mem_range.1 hi)⟩)]
    show l' ∈ if cmpAll B l && Nat.ble l.length c then ext B o (c - l.length) l else []
    rw [ite_eq_left (by
      rw [Bool.and_eq_true]
      exact ⟨cmpAll_of H l (List.nodup_range.filter _) lP, Nat.ble_eq_true_of_le (by omega)⟩)]
    exact h1
  · rw [h2, ← hP]
    constructor
    · rintro (h | h)
      exacts [lP i h, h.2]
    · intro hp
      have hi := (hP i).1 hp
      by_cases hil : dgr k B i + 1 = c
      · exact Or.inl (List.mem_filter.2 ⟨List.mem_range.2 hi.1, by simpa using hil⟩)
      · exact Or.inr ⟨List.mem_filter.2 ⟨List.mem_range.2 hi.1, Nat.ble_eq_true_of_le (by have := low' i hi.1; omega)⟩, hp⟩

/-! ### New names -/

lemma Rep.child {k B B' q q' : ℕ} {W : Finset V} {f : ℕ → V} {v : V} {l : List ℕ} (h : Rep G k B W f) (hk : k ≤ 14)
    (hv : v ∉ W) (hl : ∀ i, i ∈ l ↔ i < k ∧ G.Adj v (f i)) (hc : l.length = dg G W v)
    (hf : fit k B (el k B) l B' q q' = true) (ht : (el (k + 1) B').length = B' >>> 240)
    (hs : ∀ i < k + 1, rw' B' i < 2 ^ (k + 1)) : ∃ f', Rep G (k + 1) B' (insert v W) f' := by
  simp only [fit, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Nat.blt_eq] at hf
  obtain ⟨⟨⟨q1, q2⟩, q3⟩, q4⟩ := hf
  let g : ℕ → V := fun i => if i < k then f i else v
  have gk : g k = v := by simp [g]
  have gf : ∀ i < k, g i = f i := fun i hi => by simp [g, hi]
  have ginj : ∀ i < k + 1, ∀ j < k + 1, g i = g j → i = j := by
    intro i hi j hj e
    by_cases a : i < k <;> by_cases b : j < k
    · rw [gf i a, gf j b] at e; exact h.inj i a j b e
    · obtain rfl : j = k := by omega
      rw [gf i a, gk] at e; exact absurd (e ▸ h.mem a) hv
    · obtain rfl : i = k := by omega
      rw [gf j b, gk] at e; exact absurd (e ▸ h.mem b) hv
    · omega
  have qinj : ∀ i < k + 1, ∀ j < k + 1, nib q i = nib q j → i = j := fun i hi j hj e => by
    rw [← (q1 i hi).2, ← (q1 j hj).2, e]
  have gim : (Finset.range (k + 1)).image g = insert v W := by
    rw [Finset.range_add_one, Finset.image_insert, gk]
    congr 1
    rw [← h.im]
    exact Finset.image_congr fun i hi => gf i (by simpa using hi)
  have surj : ∀ a < k + 1, ∃ i < k + 1, nib q i = a := by
    have : (Finset.range (k + 1)).image (nib q) = Finset.range (k + 1) :=
      Finset.eq_of_subset_of_card_le (fun a ha => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
        exact Finset.mem_range.2 (q1 i (Finset.mem_range.1 hi)).1)
        (by rw [Finset.card_image_of_injOn fun i hi j hj e => qinj i (by simpa using hi) j (by simpa using hj) e])
    intro a ha
    rw [← Finset.mem_range, ← this] at ha
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 ha
    exact ⟨i, Finset.mem_range.1 hi, e⟩
  have tot : B' >>> 240 = pairs G (insert v W) (insert v W) := by
    rw [q4, h.tot, hc, (pairs_erase (Finset.mem_insert_self v W)).1, Finset.erase_insert hv]
  -- the edges
  set R := Finset.range (k + 1) ×ˢ Finset.range (k + 1) with hR
  have mR : ∀ {i j}, (i, j) ∈ R ↔ i < k + 1 ∧ j < k + 1 := by simp [hR]
  set SG := R.filter fun p => G.Adj (g p.1) (g p.2) with hSG
  set SB := R.filter fun p => B'.testBit (16 * p.1 + p.2) = true with hSB
  have cG : SG.card = pairs G (insert v W) (insert v W) := by
    rw [hSG, Finset.card_filter, hR, Finset.sum_product]
    unfold pairs
    have hh : ∀ F : V → ℕ, ∑ u ∈ insert v W, F u = ∑ i ∈ Finset.range (k + 1), F (g i) := fun F => by
      rw [← gim, Finset.sum_image fun i hi j hj e => ginj i (by simpa using hi) j (by simpa using hj) e]
    rw [hh]
    exact Finset.sum_congr rfl fun i _ => by rw [hh]
  have cB : SB.card = SG.card := by
    rw [cG, ← tot, ← ht, el_length]
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => (nib q p.1, nib q p.2)
  have φinj : Set.InjOn φ (R : Set (ℕ × ℕ)) := by
    rintro ⟨i, j⟩ h1 ⟨i', j'⟩ h2 e
    have h1 := mR.1 (Finset.mem_coe.1 h1)
    have h2 := mR.1 (Finset.mem_coe.1 h2)
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    rw [qinj i h1.1 i' h2.1 e1, qinj j h1.2 j' h2.2 e2]
  have sub : SG.image φ ⊆ SB := by
    intro p hp
    obtain ⟨⟨i, j⟩, h1, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h1
    have h1 := mR.1 h1
    refine Finset.mem_filter.2 ⟨mR.2 ⟨(q1 i h1.1).1, (q1 j h1.2).1⟩, ?_⟩
    change G.Adj (g i) (g j) at h2
    show B'.testBit (16 * nib q i + nib q j) = true
    by_cases a : i < k <;> by_cases b : j < k
    · rw [gf i a, gf j b] at h2
      have := q2 (16 * i + j) (mem_el.2 ⟨⟨i, a, j, b, rfl⟩, by rw [h.adj i a j b]; simpa using h2⟩)
      rwa [show (16 * i + j) / 16 = i by omega, show (16 * i + j) % 16 = j by omega] at this
    · obtain rfl : j = k := by omega
      rw [gf i a, gk] at h2
      exact (q3 i ((hl i).2 ⟨a, h2.symm⟩)).2
    · obtain rfl : i = k := by omega
      rw [gf j b, gk] at h2
      exact (q3 j ((hl j).2 ⟨b, h2⟩)).1
    · obtain rfl : i = k := by omega
      obtain rfl : j = i := by omega
      exact absurd h2 (G.loopless.irrefl _)
  have eq : SG.image φ = SB := Finset.eq_of_subset_of_card_le sub (by
    rw [cB, Finset.card_image_of_injOn (φinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))])
  refine ⟨fun a => g (nib q' a), ?_, ?_, ?_, tot, hs⟩
  · intro a ha b hb e
    obtain ⟨i, hi, rfl⟩ := surj a ha
    obtain ⟨j, hj, rfl⟩ := surj b hb
    simp only [(q1 i hi).2, (q1 j hj).2] at e
    rw [ginj i hi j hj e]
  · rw [← gim]
    ext u
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨i, hi, rfl⟩ := surj a ha
      exact ⟨i, hi, by rw [(q1 i hi).2]⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨nib q i, (q1 i hi).1, by rw [(q1 i hi).2]⟩
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := surj a ha
    obtain ⟨j, hj, rfl⟩ := surj b hb
    simp only [(q1 i hi).2, (q1 j hj).2]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    have m1 : (nib q i, nib q j) ∈ SB ↔ B'.testBit (16 * nib q i + nib q j) = true := by
      rw [hSB, Finset.mem_filter]; exact and_iff_right (mR.2 ⟨ha, hb⟩)
    have m2 : (i, j) ∈ SG ↔ G.Adj (g i) (g j) := by
      rw [hSG, Finset.mem_filter]; exact and_iff_right (mR.2 ⟨hi, hj⟩)
    rw [← m1, ← m2, ← eq]
    constructor
    · intro hh
      obtain ⟨p, hp, e⟩ := Finset.mem_image.1 hh
      have := φinj (Finset.mem_coe.2 (Finset.mem_filter.1 hp).1) (Finset.mem_coe.2 (mR.2 ⟨hi, hj⟩)) e
      exact this ▸ hp
    · exact fun hh => Finset.mem_image_of_mem φ hh

lemma fits_mem {k B : ℕ} {E : List ℕ} {m : ℕ} {N : List ℕ} : ∀ (ls : List (List ℕ)) (z : ℕ), fits k B E m N ls z = true →
    ∀ l ∈ ls, ∃ i < m, ∃ q q', fit k B E l (gr N i) q q' = true
  | [], _, _, l, hl => by simp at hl
  | a :: ls, z, h, l, hl => by
    simp only [fits, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨_, h.1.1, _, _, h.1.2⟩
    · exact fits_mem ls _ h.2 l hl

/-- Part of the test: the graphs `i, i + 1, …`. -/
lemma chk_get {k e : ℕ} {N : List ℕ} {m' : ℕ} {N' : List ℕ} : ∀ (Z : List ℕ) (i : ℕ), chk k e N m' N' i Z = true →
    ∀ j, i ≤ j → j < i + Z.length → ∃ z, fits k (gr N j) (el k (gr N j)) m' N' (kids k e (gr N j)) z = true
  | [], i, _, j, h1, h2 => by simp at h2; omega
  | z :: Z, i, h, j, h1, h2 => by
    simp only [chk, Bool.and_eq_true] at h
    rw [List.length_cons] at h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact ⟨z, h.1⟩
    · exact chk_get Z (i + 1) h.2 j h1 (by omega)

/-- The parts of the test together. -/
lemma chk_more {k e : ℕ} {N : List ℕ} {m' : ℕ} {N' Z : List ℕ} {i i' : ℕ}
    (h0 : ∀ j < i, ∃ z, fits k (gr N j) (el k (gr N j)) m' N' (kids k e (gr N j)) z = true)
    (h : chk k e N m' N' i Z = true) (hl : i + Z.length = i') :
    ∀ j < i', ∃ z, fits k (gr N j) (el k (gr N j)) m' N' (kids k e (gr N j)) z = true := fun j hj => by
  rcases Nat.lt_or_ge j i with h1 | h1
  · exact h0 j h1
  · exact chk_get Z i h j h1 (hl ▸ hj)

lemma tots_more {k : ℕ} {N : List ℕ} {i n : ℕ} (h0 : ∀ j < i, tot k (gr N j) = true)
    (h : tots k N i n = true) : ∀ j < i + n, tot k (gr N j) = true := fun j hj => by
  rcases Nat.lt_or_ge j i with h1 | h1
  · exact h0 j h1
  · have := List.all_eq_true.1 h (j - i) (List.mem_range.2 (by omega))
    rwa [Nat.add_sub_cancel' h1] at this

/-- **The test is sound.** -/
theorem Valid.step {k e e' m m' : ℕ} {N N' : List ℕ} (h : Valid k e m N) (hk : k ≤ 14)
    (hm : ∀ M c, e' ≤ M → c * (k + 1) ≤ 2 * M → e ≤ M - c)
    (hc : ∀ i < m, ∃ z, fits k (gr N i) (el k (gr N i)) m' N' (kids k e' (gr N i)) z = true)
    (ht : ∀ i < m', tot (k + 1) (gr N' i) = true) : Valid (k + 1) e' m' N' := by
  intro V G hN W hW he
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image W (dg G W) (Finset.card_pos.1 (by omega))
  obtain ⟨p1, p2⟩ := pairs_erase (G := G) hv
  obtain ⟨M, m2⟩ := pairs_two (G := G) W
  set W0 := W.erase v with hW0
  have hv0 : v ∉ W0 := Finset.notMem_erase v W
  have eW : insert v W0 = W := Finset.insert_erase hv
  have avg : dg G W0 v * (k + 1) ≤ pairs G W W := by
    rw [← p2, pairs_dg, mul_comm, ← hW, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ hmin
  obtain ⟨i, hi, f, hf⟩ := h G hN W0 (by rw [hW0, Finset.card_erase_of_mem hv]; omega) (by
    have := hm M (dg G W0 v) (by omega) (by omega)
    omega)
  obtain ⟨l, h1, h2, h3⟩ := kids_mem (e := e') hf (by omega) hN hv0 (by omega) (by omega) (fun u hu => by
    have := hmin u (Finset.mem_of_mem_erase hu)
    rw [p2] at this
    refine this.trans_eq ?_
    unfold dg; simp only [Finset.card_filter]
    rw [← Finset.sum_erase_add _ _ hv])
  obtain ⟨z, hz⟩ := hc i hi
  obtain ⟨j, hj, q, q', hq⟩ := fits_mem _ _ hz l h1
  have hj' := ht j hj
  simp only [tot, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Nat.blt_eq] at hj'
  obtain ⟨f', hf'⟩ := hf.child hk hv0 h2 h3 hq hj'.1 hj'.2
  exact ⟨j, hj, f', eW ▸ hf'⟩

end FourStarts
