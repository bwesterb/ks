import EightyAngles.Signs

/-!
# Section 4 of 077c: counting the ten large vertices

READ THIS.  `count_false`: a graph on thirty vertices in which two vertices have at most one common neighbour, ten vertices (`C`) of degree six and twenty of degree five, and numbers `φ y z` with the properties of section 3: impossible.
Nothing about rays in this file.
-/

open Classical
open Finset

namespace EightyAngles

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The ordered adjacent pairs in a set are an even number. -/
theorem even_pairs (G : SimpleGraph V) (s : Finset V) : ∃ t, ((s ×ˢ s).filter fun p => G.Adj p.1 p.2).card = 2 * t := by
  let H : SimpleGraph V := { Adj := fun a b => a ∈ s ∧ b ∈ s ∧ G.Adj a b, symm := ⟨fun a b h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩, loopless := ⟨fun a h => G.loopless.irrefl a h.2.2⟩ }
  refine ⟨H.edgeFinset.card, ?_⟩
  rw [← H.sum_degrees_eq_twice_card_edges]
  have : ∀ v, H.degree v = (univ.filter fun w => H.Adj v w).card := fun v => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext w; simp
  rw [sum_congr rfl fun v _ => this v]
  have a : (univ.filter fun p : V × V => H.Adj p.1 p.2).card = ∑ v, (univ.filter fun w => H.Adj v w).card := by
    simp only [card_filter]; exact Fintype.sum_prod_type _
  rw [← a]
  congr 1; ext p
  simp only [mem_filter, mem_product, mem_univ, true_and, H]; tauto

/-- `φ` summed over some neighbours of `y`. -/
theorem part_le {s : Finset V} {φ : V → ℝ} {w : ℝ} (w0 : 0 ≤ w) (A1 : ∀ z ∈ s, φ z ^ 2 ≤ 1 / 2 * w) {k : ℕ} (hk : s.card ≤ k) : |∑ z ∈ s, φ z| ≤ √((k : ℝ) ^ 2 / 2) * √w := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.abs_le_sqrt ?_
  have c := sq_sum_le_card_mul_sum_sq (s := s) (f := φ)
  have d : ∑ z ∈ s, φ z ^ 2 ≤ s.card * (1 / 2 * w) := by rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum A1
  have hk : (s.card : ℝ) ≤ k := by exact_mod_cast hk
  have n : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  calc _ ≤ (s.card : ℝ) * (s.card * (1 / 2 * w)) := c.trans (mul_le_mul_of_nonneg_left d n)
    _ = s.card ^ 2 * (1 / 2 * w) := by ring
    _ ≤ (k : ℝ) ^ 2 * (1 / 2 * w) := by gcongr
    _ = _ := by ring

theorem count_false (hn : Fintype.card V = 30) (uniq : ∀ y z w w', y ≠ z → G.Adj w y → G.Adj w z → G.Adj w' y → G.Adj w' z → w = w') (N : V → Finset V) (hN : ∀ v y, y ∈ N v ↔ G.Adj v y) (C : Finset V) (c10 : C.card = 10)
    (d6 : ∀ v ∈ C, (N v).card = 6) (d5 : ∀ v, v ∉ C → (N v).card = 5) (φ : V → V → ℝ) (w : V → ℝ) (w0 : ∀ y, 0 ≤ w y) {δ : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ < 97 / 100) (sw : ∑ y, w y ≤ δ)
    (A1 : ∀ y, ∀ z ∈ N y, φ y z ^ 2 ≤ 1 / 2 * w y) (A2 : ∀ y, ∑ z ∈ N y, φ y z = w y) (A3 : ∀ y, ∀ z ∈ N y, ∀ z' ∈ N y, G.Adj z z' → φ y z + φ y z' = 0)
    (h5 : (∑ v ∈ C, ((N v ∩ C).card : ℝ)) / 2 + 47 / 20 * δ ≤ -∑ y, ∑ z ∈ N y ∩ C, φ y z) : False := by
  obtain ⟨k, hk⟩ : ∃ k : V → ℕ, ∀ y, k y = (N y ∩ C).card := ⟨_, fun _ => rfl⟩
  have kd : ∀ y, k y ≤ (N y).card := fun y => by rw [hk]; exact card_le_card inter_subset_left
  have sq0 : ∀ y, 0 ≤ √(w y) := fun y => Real.sqrt_nonneg _
  -- the three bounds
  have T1 : ∀ y, -∑ z ∈ N y ∩ C, φ y z ≤ √((k y : ℝ) ^ 2 / 2) * √(w y) := fun y => (neg_le_abs _).trans (part_le (w0 y) (fun z hz => A1 y z (mem_inter.1 hz).1) (hk y).ge)
  have T2 : ∀ y (j : ℕ), (N y).card ≤ k y + j → -∑ z ∈ N y ∩ C, φ y z ≤ √((j : ℝ) ^ 2 / 2) * √(w y) := fun y j hj => by
    have c : (N y \ C).card ≤ j := by have := card_sdiff_add_card_inter (N y) C; rw [← hk] at this; omega
    have a := (le_abs_self _).trans (part_le (w0 y) (fun z hz => A1 y z (mem_sdiff.1 hz).1) c)
    have s := sum_sdiff (f := φ y) (inter_subset_left : N y ∩ C ⊆ N y)
    rw [sdiff_inter_self_left] at s
    rw [A2] at s; have := w0 y; linarith
  have T3 : ∀ y, k y ≤ 3 → (∃ a ∈ N y ∩ C, ∃ b ∈ N y ∩ C, G.Adj a b) → -∑ z ∈ N y ∩ C, φ y z ≤ √(((1 : ℕ) : ℝ) ^ 2 / 2) * √(w y) := fun y k3 ⟨a, ha, b, hb, ab⟩ => by
    have hb' : b ∈ (N y ∩ C).erase a := mem_erase.2 ⟨ab.ne', hb⟩
    have c : (((N y ∩ C).erase a).erase b).card ≤ 1 := by rw [card_erase_of_mem hb', card_erase_of_mem ha, ← hk]; omega
    have p := (neg_le_abs _).trans (part_le (w0 y) (fun z hz => A1 y z (mem_inter.1 (mem_of_mem_erase (mem_of_mem_erase hz))).1) c)
    rw [← add_sum_erase _ _ ha, ← add_sum_erase _ _ hb']
    have := A3 y a (mem_inter.1 ha).1 b (mem_inter.1 hb).1 ab; linarith
  have mono : ∀ y {u v : ℝ}, u ≤ v → √u * √(w y) ≤ √v * √(w y) := fun y u v h => mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (sq0 y)
  -- the counts
  have s60 : ∑ y, k y = 60 := by
    have : ∑ y, k y = ∑ z ∈ C, (N z).card := by
      simp only [hk, card_eq_sum_ones]
      refine sum_comm' fun y z => ?_
      rw [mem_inter, hN, hN]; exact ⟨fun h => ⟨h.2.1.symm, h.2.2⟩, fun h => ⟨mem_univ _, h.1.symm, h.2⟩⟩
    rw [this, sum_congr rfl d6, sum_const, c10]; rfl
  let R : V → Finset (V × V) := fun y => (N y ∩ C).offDiag
  let Ad : Finset (V × V) := (C ×ˢ C).filter fun p => G.Adj p.1 p.2
  let Q : Finset (V × V) := Ad.filter fun p => ¬∃ y, p.1 ∈ N y ∧ p.2 ∈ N y
  have cR : ∀ y, (R y).card + k y = k y ^ 2 := fun y => by
    simp only [R, offDiag_card, ← hk, sq]; exact Nat.sub_add_cancel (Nat.le_mul_self _)
  have dis : (↑(univ : Finset V) : Set V).PairwiseDisjoint R := fun y _ y' _ n => by
    refine disjoint_left.2 fun p hp hp' => n ?_
    obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 hp; obtain ⟨h1', h2', -⟩ := mem_offDiag.1 hp'
    exact uniq _ _ _ _ h3 ((hN _ _).1 (mem_inter.1 h1).1) ((hN _ _).1 (mem_inter.1 h2).1) ((hN _ _).1 (mem_inter.1 h1').1) ((hN _ _).1 (mem_inter.1 h2').1)
  have sR : ∑ y, (R y).card + Q.card ≤ 90 := by
    rw [← card_biUnion dis, ← card_union_of_disjoint]
    · have : C.offDiag.card = 90 := by rw [offDiag_card, c10]
      rw [← this]
      refine card_le_card fun p hp => ?_
      rcases mem_union.1 hp with h | h
      · obtain ⟨y, -, h⟩ := mem_biUnion.1 h
        obtain ⟨h1, h2, h3⟩ := mem_offDiag.1 h
        exact mem_offDiag.2 ⟨(mem_inter.1 h1).2, (mem_inter.1 h2).2, h3⟩
      · have h := (mem_filter.1 (mem_filter.1 h).1)
        exact mem_offDiag.2 ⟨(mem_product.1 h.1).1, (mem_product.1 h.1).2, h.2.ne⟩
    · refine disjoint_left.2 fun p hp hq => (mem_filter.1 hq).2 ?_
      obtain ⟨y, -, h⟩ := mem_biUnion.1 hp
      obtain ⟨h1, h2, -⟩ := mem_offDiag.1 h
      exact ⟨y, (mem_inter.1 h1).1, (mem_inter.1 h2).1⟩
  have sq150 : ∑ y, k y ^ 2 + Q.card ≤ 150 := by
    rw [← sum_congr rfl fun y _ => cR y, sum_add_distrib, s60]; omega
  have cAd : Ad.card = ∑ v ∈ C, k v := by
    have a : Ad.card = ∑ v ∈ C, (C.filter fun z => G.Adj v z).card := by
      simp only [Ad, card_filter]; exact sum_product _ _ _
    rw [a]
    refine sum_congr rfl fun v _ => (congrArg card (Finset.ext fun z => ?_)).trans (hk v).symm
    rw [mem_filter, mem_inter, hN]; tauto
  obtain ⟨e, he⟩ := even_pairs G C
  have he : ∑ v ∈ C, k v = 2 * e := cAd.symm.trans he
  have spl : ∀ f : V → ℕ, ∑ y ∈ C, f y + ∑ y ∈ Cᶜ, f y = ∑ y, f y := fun f => sum_add_sum_compl C f
  have cB : Cᶜ.card = 20 := by rw [card_compl, hn, c10]
  have kB := spl k; rw [s60, he] at kB
  have qB := spl fun y => k y ^ 2
  have low : 5 * ∑ y ∈ Cᶜ, k y ≤ ∑ y ∈ Cᶜ, k y ^ 2 + 120 := by
    have : ∑ y ∈ Cᶜ, 5 * k y ≤ ∑ y ∈ Cᶜ, (k y ^ 2 + 6) := sum_le_sum fun y _ => by
      rcases Nat.lt_or_ge (k y) 3 with h | h
      · interval_cases k y <;> norm_num
      · nlinarith
    rw [← mul_sum, sum_add_distrib, sum_const, cB] at this; simpa using this
  have lowC : ∑ y ∈ C, k y ≤ ∑ y ∈ C, k y ^ 2 := sum_le_sum fun y _ => Nat.le_self_pow two_ne_zero _
  have e4 : 4 ≤ e := by omega
  have h5' : (e : ℝ) + 47 / 20 * δ ≤ ∑ y, -∑ z ∈ N y ∩ C, φ y z := by
    have : ∑ v ∈ C, ((N v ∩ C).card : ℝ) = 2 * e := by rw [← Nat.cast_sum, ← sum_congr rfl fun v _ => hk v, he]; push_cast; ring
    rw [this] at h5; rw [sum_neg_distrib]; linarith
  -- the conclusion from bounds `b`
  have fin : ∀ (b : V → ℝ) (L : ℝ), (∀ y, 0 ≤ b y) → (∀ y, -∑ z ∈ N y ∩ C, φ y z ≤ √(b y) * √(w y)) → ∑ y, b y ≤ L → ((e : ℝ) + 47 / 20 * δ) ^ 2 ≤ L * δ := fun b L b0 hb hL => by
    have a := h5'.trans (sum_le_sqrt univ (fun y _ => b0 y) (fun y _ => w0 y) fun y _ => hb y)
    have L0 : 0 ≤ L := (sum_nonneg fun y _ => b0 y).trans hL
    have c := a.trans (mul_le_mul (Real.sqrt_le_sqrt hL) (Real.sqrt_le_sqrt sw) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [← Real.sqrt_mul L0] at c
    have n : 0 ≤ (e : ℝ) + 47 / 20 * δ := by positivity
    have := pow_le_pow_left₀ n c 2
    rwa [Real.sq_sqrt (mul_nonneg L0 δ0)] at this
  have two : ∀ y, y ∉ C → -∑ z ∈ N y ∩ C, φ y z ≤ √2 * √(w y) := fun y hy => by
    rcases Nat.lt_or_ge (k y) 3 with h | h
    · refine (T1 y).trans (mono y ?_)
      have : (k y : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 h
      nlinarith [(Nat.cast_nonneg (k y) : (0 : ℝ) ≤ k y)]
    · refine (T2 y 2 (by rw [d5 y hy]; omega)).trans (mono y (by norm_num))
  have splR : ∀ f : V → ℝ, ∑ y, f y = ∑ y ∈ C, f y + ∑ y ∈ Cᶜ, f y := fun f => (sum_add_sum_compl C f).symm
  have onC : ∑ y ∈ C, (k y : ℝ) ^ 2 / 2 = ((∑ y ∈ C, k y ^ 2 : ℕ) : ℝ) / 2 := by rw [← sum_div]; push_cast; rfl
  rcases e4.eq_or_lt with h4 | h5e
  · -- four edges
    subst h4
    have a10 : ∑ y ∈ C, k y ^ 2 ≤ 10 := by omega
    have slack : ∑ y ∈ Cᶜ, k y ^ 2 + 2 * 60 + ∑ y ∈ C, k y ^ 2 + Q.card ≤ 270 := by omega
    -- no triangle in `C`
    have notri : ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, G.Adj a b → G.Adj a c → G.Adj b c → False := fun a ha b hb c hc ab ac bc => by
      have t : ∀ p ∈ C, ∀ q ∈ C, ∀ r ∈ C, q ≠ r → G.Adj p q → G.Adj p r → 2 ≤ k p := fun p _ q hq r hr qr pq pr => by
        rw [hk, ← card_pair qr]
        refine card_le_card fun z hz => ?_
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [mem_inter.2 ⟨(hN _ _).2 pq, hq⟩, mem_inter.2 ⟨(hN _ _).2 pr, hr⟩]
      have ka := t a ha b hb c hc bc.ne ab ac; have kb := t b hb a ha c hc ac.ne ab.symm bc; have kc := t c hc a ha b hb ab.ne ac.symm bc.symm
      have sub : ({a, b, c} : Finset V) ⊆ C := by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have l : ∑ y ∈ C, (k y + if y ∈ ({a, b, c} : Finset V) then 2 else 0) ≤ ∑ y ∈ C, k y ^ 2 := sum_le_sum fun y _ => by
        split_ifs with h
        · have : 2 ≤ k y := by simp only [mem_insert, mem_singleton] at h; rcases h with rfl | rfl | rfl <;> assumption
          nlinarith
        · simpa using Nat.le_self_pow two_ne_zero _
      have c3 : ({a, b, c} : Finset V).card = 3 := by rw [card_insert_of_notMem (by simp [ab.ne, ac.ne]), card_pair bc.ne]
      rw [sum_add_distrib, he, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 sub, sum_const, c3, smul_eq_mul] at l
      omega
    -- the vertices outside `C` that witness an edge
    let W : Finset V := Cᶜ.filter fun y => ∃ a ∈ N y ∩ C, ∃ b ∈ N y ∩ C, G.Adj a b
    let big : Finset V := Cᶜ.filter fun y => 4 ≤ k y
    have hbig : 2 * big.card + Q.card ≤ 2 := by
      have : ∑ y ∈ Cᶜ, (5 * k y + if 4 ≤ k y then 2 else 0) ≤ ∑ y ∈ Cᶜ, (k y ^ 2 + 6) := sum_le_sum fun y _ => by
        rcases Nat.lt_or_ge (k y) 4 with h | h
        · rw [if_neg (by omega)]; interval_cases k y <;> norm_num
        · rw [if_pos h]; nlinarith
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, sum_const, cB] at this
      simp only [smul_eq_mul] at this
      have : 5 * ∑ y ∈ Cᶜ, k y + big.card * 2 ≤ ∑ y ∈ Cᶜ, k y ^ 2 + 120 := by simpa [big] using this
      omega
    let M : V → Finset (V × V) := fun y => ((N y ∩ C) ×ˢ (N y ∩ C)).filter fun p => G.Adj p.1 p.2
    have cM : ∀ y ∈ W, (M y).card ≤ 2 + if 4 ≤ k y then 2 else 0 := fun y hy => by
      have yB : y ∉ C := mem_compl.1 (mem_filter.1 hy).1
      have k5 := (kd y).trans (d5 y yB).le
      have le : (M y).card ≤ k y := by
        rw [hk]
        refine card_le_card_of_injOn Prod.fst (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1) fun p hp q hq h => ?_
        obtain ⟨p1, p2⟩ := mem_filter.1 (mem_coe.1 hp); obtain ⟨q1, q2⟩ := mem_filter.1 (mem_coe.1 hq)
        have py := (hN _ _).1 (mem_inter.1 (mem_product.1 p1).1).1
        refine Prod.ext h (uniq p.1 y _ _ py.ne' p2.symm ((hN _ _).1 (mem_inter.1 (mem_product.1 p1).2).1).symm (by rw [h]; exact q2.symm) ((hN _ _).1 (mem_inter.1 (mem_product.1 q1).2).1).symm)
      obtain ⟨t, ht⟩ := even_pairs G (N y ∩ C)
      have ht : (M y).card = 2 * t := ht
      split_ifs <;> omega
    have cover : Ad \ Q ⊆ W.biUnion M := fun p hp => by
      obtain ⟨pA, pQ⟩ := mem_sdiff.1 hp
      obtain ⟨pC, pa⟩ := mem_filter.1 pA
      obtain ⟨p1, p2⟩ := mem_product.1 pC
      have : ∃ y, p.1 ∈ N y ∧ p.2 ∈ N y := by by_contra h; exact pQ (mem_filter.2 ⟨pA, h⟩)
      obtain ⟨y, y1, y2⟩ := this
      have yB : y ∈ Cᶜ := mem_compl.2 fun h => notri y h _ p1 _ p2 ((hN _ _).1 y1) ((hN _ _).1 y2) pa
      have m1 := mem_inter.2 ⟨y1, p1⟩; have m2 := mem_inter.2 ⟨y2, p2⟩
      exact mem_biUnion.2 ⟨y, mem_filter.2 ⟨yB, _, m1, _, m2, pa⟩, mem_filter.2 ⟨mem_product.2 ⟨m1, m2⟩, pa⟩⟩
    have W3 : 3 ≤ W.card := by
      have a := (card_le_card cover).trans card_biUnion_le
      have b := sum_le_sum cM
      rw [sum_add_distrib, sum_const, ← sum_filter, sum_const, smul_eq_mul, smul_eq_mul] at b
      have c : (W.filter fun y => 4 ≤ k y).card ≤ big.card := card_le_card fun y hy => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hy).1).1, (mem_filter.1 hy).2⟩
      have d : (Ad \ Q).card + Q.card = Ad.card := card_sdiff_add_card_eq_card (filter_subset _ _)
      rw [cAd, he] at d; omega
    have f := fin (fun y => if y ∈ C then (k y : ℝ) ^ 2 / 2 else if y ∈ W then 1 / 2 else 2) (81 / 2) (fun y => by split_ifs <;> positivity) (fun y => by
      split_ifs with h1 h2
      · exact T1 y
      · rcases Nat.lt_or_ge (k y) 4 with h | h
        · exact (T3 y (by omega) (mem_filter.1 h2).2).trans (mono y (by norm_num))
        · exact (T2 y 1 (by rw [d5 y h1]; omega)).trans (mono y (by norm_num))
      · exact two y h1) (by
      rw [splR, sum_congr rfl (s₁ := C) (g := fun y => (k y : ℝ) ^ 2 / 2) fun y hy => if_pos hy, onC, sum_congr rfl (s₁ := Cᶜ) (g := fun y => (2 : ℝ) - if y ∈ W then 3 / 2 else 0) fun y hy => by
        rw [if_neg (mem_compl.1 hy)]; split_ifs <;> norm_num]
      rw [sum_sub_distrib, sum_const, cB, ← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (filter_subset _ _), sum_const]
      have a : ((∑ y ∈ C, k y ^ 2 : ℕ) : ℝ) ≤ 10 := by exact_mod_cast a10
      have b : (3 : ℝ) ≤ W.card := by exact_mod_cast W3
      simp only [nsmul_eq_mul]; push_cast at a ⊢; linarith)
    push_cast at f; nlinarith
  · -- at least five edges
    have f := fin (fun y => if y ∈ C then (k y : ℝ) ^ 2 / 2 else 2) (25 + 5 * e) (fun y => by split_ifs <;> positivity) (fun y => by
      split_ifs with h1
      exacts [T1 y, two y h1]) (by
      rw [splR, sum_congr rfl (s₁ := C) (g := fun y => (k y : ℝ) ^ 2 / 2) fun y hy => if_pos hy, onC, sum_congr rfl (s₁ := Cᶜ) (g := fun _ => (2 : ℝ)) fun y hy => if_neg (mem_compl.1 hy), sum_const, cB]
      have a : ∑ y ∈ C, k y ^ 2 + 30 ≤ 10 * e := by omega
      have a : ((∑ y ∈ C, k y ^ 2 : ℕ) : ℝ) + 30 ≤ 10 * e := by exact_mod_cast a
      simp only [nsmul_eq_mul]; push_cast at a ⊢; linarith)
    have e5 : (5 : ℝ) ≤ e := by exact_mod_cast h5e
    nlinarith [mul_nonneg (sub_nonneg.2 e5) (sub_nonneg.2 δ1.le), mul_nonneg (sub_nonneg.2 e5) δ0, mul_nonneg δ0 (sub_nonneg.2 δ1.le)]

end EightyAngles
