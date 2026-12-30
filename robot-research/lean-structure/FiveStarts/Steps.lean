import FiveStarts.Greedy

/-!
# Right angles per step (math-model 034e, "Counting edges")

`plane`: vertices with a neighbour in the base `B` form a matching.  `late`: the claim for a step of the procedure.
`first_ten`: the first step, for blocks of 10 to 12 vertices.  `no_four`: no last component has four vertices.
`count`, `count_thirty`: the sums, `h i` = ordered right angles gained in step `i`.
-/

namespace FiveStarts

open Classical NoFourfold SevenStarts SixStarts

section
variable {V : Type} {G : SimpleGraph V}

lemma bare_pairs {S D : Finset V} (hS : Closed G S) (hd : Disjoint D S) :
    pairs G D S + (bare G S D).card = D.card := by
  rw [← touch_pairs hS hd, ← Finset.card_filter_add_card_filter_not (s := D) fun v => ∃ s ∈ S, G.Adj v s]
  unfold touch bare; congr 2
  exact Finset.filter_congr fun v _ => by push Not; rfl

/-- **Plane rays of a base**: those of `D` with a neighbour in `B` form a matching, and every other vertex is
joined to at most three of them. -/
lemma plane (hN : NoSquare G) {B D : Finset V} (hB : G.IsNClique 3 B) (hd : Disjoint D B)
    (h12 : (bare G B D).card ≤ 12) :
    pairs G D D ≤ D.card + 5 * (bare G B D).card + 2 * ff (bare G B D).card := by
  set Q := bare G B D with hQ
  have QD : Q ⊆ D := Finset.filter_subset _ _
  have nB : ∀ v ∈ D, v ∉ B := fun v hv => Finset.disjoint_left.1 hd hv
  have ax : ∀ v ∈ D \ Q, ∃ b ∈ B, G.Adj v b := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hv
    by_contra hc; push Not at hc; exact h2 (Finset.mem_filter.2 ⟨h1, hc⟩)
  have : Nonempty V := by
    obtain ⟨b, -⟩ := Finset.card_pos.1 (by rw [hB.card_eq]; norm_num : 0 < B.card)
    exact ⟨b⟩
  choose! lab hl hl' using ax
  have PD : ∀ v ∈ D \ Q, v ∈ D := fun v hv => (Finset.mem_sdiff.1 hv).1
  have p1 : ∀ v ∈ D \ Q, dg G (D \ Q) v ≤ 1 := fun v hv => by
    have := dg_label hN (F := D \ Q) (L := {lab v}) (lab := lab) (v := v) (fun u hu vu => ⟨by
      rw [Finset.mem_singleton]
      exact (same_axis hN hB (nB v (PD v hv)) (hl v hv) (hl u hu) vu (hl' v hv) (hl' u hu)
        (nB u (PD u hu))).symm, hl' u hu⟩)
      (by rw [Finset.mem_singleton]; rintro h; exact nB v (PD v hv) (h ▸ hl v hv))
    simpa using this
  have p3 : ∀ v ∈ Q, dg G (D \ Q) v ≤ 3 := fun v hv => by
    have := dg_label hN (F := D \ Q) (L := B) (lab := lab) (v := v) (fun u hu _ => ⟨hl u hu, hl' u hu⟩)
      (nB v (QD hv))
    rwa [hB.card_eq] at this
  have g := pairs_grow (G := G) (Finset.sdiff_subset : D \ Q ⊆ D)
  rw [Finset.sdiff_sdiff_eq_self QD] at g
  have := pairs_le_mul p1
  have := pairs_le_mul p3
  have := le_ff hN h12
  have := Finset.card_sdiff_add_card_eq_card QD
  omega

/-- No four vertices each have two neighbours among them. -/
lemma no_four (hN : NoSquare G) {U : Finset V} (h : ∀ v ∈ U, 2 ≤ dg G U v) : U.card ≠ 4 := by
  intro h4
  have ex : ∀ v ∈ U, ∀ p, ∃ w ∈ U, G.Adj v w ∧ w ≠ p := fun v hv p => by
    obtain ⟨w, hw, wp⟩ := Finset.exists_mem_ne (Nat.lt_of_succ_le (h v hv)) p
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
    exact ⟨w, h1, h2, wp⟩
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by omega : 0 < U.card)
  obtain ⟨a, ha, va, -⟩ := ex v hv v
  obtain ⟨b, hb, vb, ba⟩ := ex v hv a
  obtain ⟨c, hc⟩ := Finset.card_eq_one.1 (show (U \ {v, a, b}).card = 1 by
    rw [Finset.card_sdiff_of_subset (by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl <;> assumption), h4,
      Finset.card_eq_three.2 ⟨v, a, b, va.ne, vb.ne, ba.symm, rfl⟩])
  have hcU := Finset.mem_sdiff.1 (hc ▸ Finset.mem_singleton_self c)
  have all : ∀ u ∈ U, u = v ∨ u = a ∨ u = b ∨ u = c := fun u hu => by
    by_contra hn
    push Not at hn
    have : u ∈ U \ {v, a, b} := Finset.mem_sdiff.2 ⟨hu, by simp [hn.1, hn.2.1, hn.2.2.1]⟩
    rw [hc] at this; exact hn.2.2.2 (Finset.mem_singleton.1 this)
  have hn : c ≠ v ∧ c ≠ a ∧ c ≠ b := by simpa using hcU.2
  have sq : ∀ {p q r s}, G.Adj p q → G.Adj q r → G.Adj r s → G.Adj s p → p ≠ r → q ≠ s → False :=
    fun h1 h2 h3 h4 h5 h6 => (hN _ _ _ _ h1 h2 h3 h4).elim h5 h6
  -- `c` is not joined to both `a` and `b`
  have nab : ¬(G.Adj c a ∧ G.Adj c b) := fun ⟨h1, h2⟩ => sq va h1.symm h2 vb.symm hn.1.symm ba.symm
  -- so it is joined to `v` and one of them
  have key : ∀ a b, a ∈ U → b ∈ U → G.Adj v a → G.Adj v b → b ≠ a → c ≠ a → c ≠ b →
      (∀ u ∈ U, u = v ∨ u = a ∨ u = b ∨ u = c) → ¬(G.Adj c a ∧ G.Adj c b) → G.Adj c a → False := by
    intro a b ha hb va vb ba ca cb all nab h1
    have h2 : ¬G.Adj c b := fun h => nab ⟨h1, h⟩
    obtain ⟨w, hw, cw, wa⟩ := ex c hcU.1 a
    have cv : G.Adj c v := by
      rcases all w hw with rfl | rfl | rfl | rfl
      exacts [cw, absurd rfl wa, absurd cw h2, absurd cw (G.loopless.irrefl _)]
    obtain ⟨w, hw, bw, wv⟩ := ex b hb v
    have ab : G.Adj b a := by
      rcases all w hw with rfl | rfl | rfl | rfl
      exacts [absurd rfl wv, bw, absurd bw (G.loopless.irrefl _), absurd bw.symm h2]
    exact sq vb ab h1.symm cv va.ne cb.symm
  obtain ⟨w, hw, cw, wv⟩ := ex c hcU.1 v
  rcases all w hw with rfl | rfl | rfl | rfl
  · exact wv rfl
  · exact key w b hw hb va vb ba hn.2.1 hn.2.2 all nab cw
  · exact key w a hw ha vb va ba.symm hn.2.2 hn.2.1 (fun u hu => by have := all u hu; tauto)
      (fun h => nab h.symm) cw
  · exact G.loopless.irrefl _ cw

variable [Fintype V]

omit [Fintype V] in
/-- The first step with 10 to 12 vertices. -/
lemma first_ten (hN : NoSquare G) {S S' : Finset V} (hB : G.IsNClique 3 S) (h10 : 10 ≤ (S' \ S).card)
    (h12 : (S' \ S).card ≤ 12) (hv : ∃ v ∈ S' \ S, ∀ s ∈ S, ¬G.Adj v s) :
    2 * pairs G (S' \ S) S + pairs G (S' \ S) (S' \ S) + 6 ≤ 2 * (S' \ S).card + 2 * ff (S' \ S).card := by
  have hd : Disjoint (S' \ S) S := Finset.sdiff_disjoint
  have b := bare_pairs (closed_base hN hB) hd
  have f := le_ff hN h12
  have q : 1 ≤ (bare G S (S' \ S)).card := by
    obtain ⟨v, hv, h⟩ := hv
    exact Finset.card_pos.2 ⟨v, mem_bare.2 ⟨hv, h⟩⟩
  by_cases h : 3 ≤ (bare G S (S' \ S)).card
  · omega
  · have p := plane hN hB hd (by omega)
    have f2 : ff (bare G S (S' \ S)).card ≤ 1 := by
      interval_cases (bare G S (S' \ S)).card <;> simp [ff]
    have : 18 ≤ (S' \ S).card + 8 := by omega
    have : (S' \ S).card + 18 ≤ 2 * ff (S' \ S).card := by
      interval_cases (S' \ S).card <;> simp [ff]
    omega

lemma GStep.touches {S S' : Finset V} (h : GStep G S S') : ∃ c ∈ S' \ S, ∃ s ∈ S, G.Adj c s := by
  obtain ⟨v, e⟩ := h.gen
  have h3 := h.three
  by_contra hc
  push Not at hc
  have key : ∀ s ∈ S, ∀ u, G.Adj u s → G.Adj u v → s ≠ v → u ∈ insert v S := fun s hs u us uv sv => by
    have hu : u ∈ S' := h.closed' s (h.sub hs) v (e ▸ self_cl S v) u sv us uv
    by_contra hn
    exact hc u (Finset.mem_sdiff.2 ⟨hu, fun h => hn (Finset.mem_insert_of_mem h)⟩) s hs us
  have c : Closed G (insert v S) := by
    intro a ha b hb u ab ua ub
    rcases Finset.mem_insert.1 ha with av | ha'
    · rcases Finset.mem_insert.1 hb with bv | hb'
      · exact absurd (av.trans bv.symm) ab
      · exact key b hb' u ub (av ▸ ua) fun e => ab (av.trans e.symm)
    · rcases Finset.mem_insert.1 hb with bv | hb'
      · exact key a ha' u ua (bv ▸ ub) fun e => ab (e.trans bv.symm)
      · exact Finset.mem_insert_of_mem (h.closed a ha' b hb' u ab ua ub)
  have sub : S' ⊆ insert v S := fun u hu => c.built (by
    rw [e] at hu; rw [Finset.coe_insert]; exact mem_cl.1 hu)
  have := Finset.card_le_card sub
  have := Finset.card_insert_le v S
  omega

/-- **The claim for a step `j` of the procedure**: when all earlier steps from sets with an unknown vertex without
known neighbour have three vertices. -/
theorem late (hN : NoSquare G) {S : ℕ → Finset V} {j : ℕ} (hB : G.IsNClique 3 (S 0))
    (hs : ∀ i ≤ j, GStep G (S i) (S (i + 1))) (mono : ∀ b ≤ j, ∀ a ≤ b, S a ⊆ S b)
    (h3 : ∀ i < j, ¬OnB G (S i) → (S (i + 1)).card = (S i).card + 3)
    (h1 : (bare G (S j) (S (j + 1) \ S j)).card ≤ 1) :
    pairs G (S (j + 1) \ S j) (S (j + 1) \ S j) ≤
      3 * (S (j + 1) \ S j).card + 5 * (bare G (S j) (S (j + 1) \ S j)).card := by
  have hd : Disjoint (S (j + 1) \ S j) (S j) := Finset.sdiff_disjoint
  set D := S (j + 1) \ S j with hD
  have ex : ∃ m, ∀ v ∈ D, ∀ w ∈ S j, G.Adj v w → w ∈ S m := ⟨j, fun _ _ _ h _ => h⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, (∀ v ∈ D, ∀ w ∈ S j, G.Adj v w → w ∈ S m) ∧
      ∀ i < m, ¬∀ v ∈ D, ∀ w ∈ S j, G.Adj v w → w ∈ S i :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => Nat.find_min ex hi⟩
  have mj : m ≤ j := by
    by_contra hc; exact hmin j (by omega) fun _ _ _ h _ => h
  cases m with
  | zero =>
    have e : bare G (S 0) D = bare G (S j) D := by
      ext v; rw [mem_bare, mem_bare]; refine and_congr_right fun hv => ⟨fun h w hw vw => h w (hm v hv w hw vw) vw, fun h w hw => h w (mono j le_rfl 0 (by omega) hw)⟩
    have p := plane hN hB (hd.mono_right (mono j le_rfl 0 (by omega))) (by rw [e]; omega)
    rw [e] at p
    have : ff (bare G (S j) D).card = 0 := by interval_cases (bare G (S j) D).card <;> rfl
    omega
  | succ i =>
    have st := hs i (by omega)
    have hc := hmin i (by omega)
    push Not at hc
    obtain ⟨v, hv, w, hw, vw, wi⟩ := hc
    have ij := mono j le_rfl i (by omega)
    have vj : v ∉ S j := Finset.disjoint_left.1 hd hv
    have nb : ¬OnB G (S i) := fun h => by
      obtain ⟨s, hs', vs⟩ := h v fun h => vj (ij h)
      exact wi ((hs j le_rfl).closed.one_neighbour vj hw (ij hs') vw vs ▸ hs')
    have c := h3 i (by omega) nb
    exact claim hN st.closed st.sub (mono j le_rfl (i + 1) mj) (hs j le_rfl).closed hd (st.small nb c)
      (by rw [Finset.card_sdiff_of_subset st.sub]; omega) (st.base nb c) st.touches (hs j le_rfl).connected hm
      ⟨v, hv, w, Finset.mem_sdiff.2 ⟨hm v hv w hw vw, wi⟩, vw⟩ h1

end

/-! ### Sums -/

lemma ff_lin {d : ℕ} (h3 : 3 ≤ d) (h12 : d ≤ 12) : ff d + 3 ≤ 2 * d ∧ (d = 3 ∨ d = 12 ∨ ff d + 4 ≤ 2 * d) ∧
    (d = 3 ∨ 12 = d ∨ ff d + 3 < 2 * d) ∧ (d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ ff d + 4 < 2 * d) := by
  interval_cases d <;> simp [ff]

/-- What the steps give: `P` = number of steps before the last phase. -/
structure Steps (P k : ℕ) (d h : ℕ → ℕ) : Prop where
  three : ∀ i < k, 3 ≤ d i
  pairs : ∀ i < k, h i ≤ 2 * d i + 2 * ff (d i)
  pre : ∀ i < k, i < P → h i + 2 ≤ 2 * d i + 2 * ff (d i)
  first : h 0 + 4 ≤ 2 * d 0 + 2 * ff (d 0)
  even : ∀ i < k, ∃ m, h i = 2 * m
  four : ∀ i < k, P ≤ i → d i ≠ 4

section
variable {P k : ℕ} {d h : ℕ → ℕ} (H : Steps P k d h) (hP : 1 ≤ P) (hk : 6 ≤ k)
include H hP hk

omit hP hk in
/-- One step. -/
lemma Steps.one {i : ℕ} (hi : i < k) (h12 : d i ≤ 12) (h11 : d i = 12 → i < P) :
    h i + 8 + (if i = 0 then 2 else 0) ≤ 6 * d i + (if P ≤ i ∧ d i = 3 then 2 else 0) := by
  have a := H.three i hi
  have f := ff_lin a h12
  have p := H.pairs i hi
  have q := H.pre i hi
  have s := H.first
  by_cases i0 : i = 0
  · subst i0; simp; omega
  · rw [ite_eq_right i0]
    split_ifs with c <;> omega

omit hP in
/-- **The sum**, for any number of vertices and blocks of at most 12 (those of 12 before the last phase). -/
lemma count {n : ℕ} (hn : 3 + ∑ i ∈ Finset.range k, d i = n) (h29 : ∀ i < k, d i ≤ 12 ∧ (d i = 12 → i < P))
    {I : Finset ℕ} (hI : ∀ i, i ∈ I ↔ i < k ∧ P ≤ i ∧ d i = 3) :
    ∑ i ∈ Finset.range k, h i + 8 * k + 20 ≤
      6 * n + 2 * I.card := by
  obtain rfl : I = (Finset.range k).filter fun i => P ≤ i ∧ d i = 3 := by ext i; simp [hI i]
  have s := Finset.sum_le_sum fun i (hi : i ∈ Finset.range k) =>
    H.one (Finset.mem_range.1 hi) (h29 i (Finset.mem_range.1 hi)).1 (h29 i (Finset.mem_range.1 hi)).2
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_range.2 (by omega)), Finset.sum_const, Finset.card_range, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, smul_eq_mul] at s
  omega

omit hP in
lemma size {n i : ℕ} (hn : 3 + ∑ i ∈ Finset.range k, d i = n) (hi : i < k) : d i + 3 * k ≤ n := by
  have e := Finset.add_sum_erase (Finset.range k) d (Finset.mem_range.2 hi)
  have : ∑ j ∈ (Finset.range k).erase i, 3 ≤ ∑ j ∈ (Finset.range k).erase i, d j :=
    Finset.sum_le_sum fun j hj => H.three j (Finset.mem_range.1 (Finset.mem_of_mem_erase hj))
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, smul_eq_mul] at this
  omega

/-- **30 vertices**: two better. -/
lemma count_thirty (hn : 3 + ∑ i ∈ Finset.range k, d i = 30)
    (h12 : ∀ i < k, d i = 12 → (∀ l < k, l ≠ i → d l = 3) → h i + (if i = 0 then 2 else 0) ≤ 62)
    (h10 : ∀ i < k, P ≤ i → d i = 10 → (∀ l < P, l < k → d l = 3) → h i ≤ 50)
    {I : Finset ℕ} (hI : ∀ i, i ∈ I ↔ i < k ∧ P ≤ i ∧ d i = 3) :
    ∑ i ∈ Finset.range k, h i + 70 ≤
      180 + 2 * I.card := by
  obtain rfl : I = (Finset.range k).filter fun i => P ≤ i ∧ d i = 3 := by ext i; simp [hI i]
  have sz := fun i (hi : i < k) => size H hk hn hi
  by_cases k7 : 7 ≤ k
  · have := count H hk hn (fun i hi => by have := sz i hi; omega)
      (I := (Finset.range k).filter fun i => P ≤ i ∧ d i = 3) (fun i => by simp)
    omega
  obtain rfl : k = 6 := by omega
  by_cases ex : ∃ j < 6, d j = 12
  · obtain ⟨j, hj, dj⟩ := ex
    have oth : ∀ l < 6, l ≠ j → d l = 3 := by
      intro l hl lj
      have e := Finset.add_sum_erase (Finset.range 6) d (Finset.mem_range.2 hj)
      have hl' : l ∈ (Finset.range 6).erase j := Finset.mem_erase.2 ⟨lj, Finset.mem_range.2 hl⟩
      have e2 := Finset.add_sum_erase _ d hl'
      have : ∑ i ∈ ((Finset.range 6).erase j).erase l, 3 ≤ ∑ i ∈ ((Finset.range 6).erase j).erase l, d i :=
        Finset.sum_le_sum fun i hi => H.three i
          (Finset.mem_range.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))
      rw [Finset.sum_const, Finset.card_erase_of_mem hl', Finset.card_erase_of_mem (Finset.mem_range.2 hj),
        Finset.card_range, smul_eq_mul] at this
      have := H.three l hl
      omega
    have b := h12 j hj dj oth
    have s := Finset.sum_le_sum fun i (hi : i ∈ Finset.range 6) =>
      show h i + 8 + (if i = 0 then 2 else 0) + (if i = j then 2 else 0) ≤
        6 * d i + (if P ≤ i ∧ d i = 3 then 2 else 0) by
        by_cases ij : i = j
        · subst ij; rw [ite_eq_left rfl, dj]; omega
        · rw [ite_eq_right ij]
          have := oth i (Finset.mem_range.1 hi) ij
          exact H.one (Finset.mem_range.1 hi) (by omega) (by omega)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 hj), Finset.sum_const,
      Finset.card_range, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, smul_eq_mul] at s
    omega
  · push Not at ex
    have d11 : ∀ i < 6, d i ≤ 11 := fun i hi => by have := sz i hi; have := ex i hi; omega
    by_contra hc
    push Not at hc
    -- every step is extreme
    have one := fun i (hi : i < 6) => H.one hi (by have := d11 i hi; omega) (fun h => absurd h (ex i hi))
    have eq : ∀ j < 6, ¬h j + 10 + (if j = 0 then 2 else 0) ≤ 6 * d j + (if P ≤ j ∧ d j = 3 then 2 else 0) := by
      intro j hj hlt
      have s := Finset.sum_le_sum fun i (hi : i ∈ Finset.range 6) =>
        show h i + 8 + (if i = 0 then 2 else 0) + (if i = j then 2 else 0) ≤
          6 * d i + (if P ≤ i ∧ d i = 3 then 2 else 0) by
          by_cases ij : i = j
          · subst ij; rw [ite_eq_left (c := i = i) rfl]; omega
          · rw [ite_eq_right ij]; exact one i (Finset.mem_range.1 hi)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.2 (by omega)), ite_eq_left (Finset.mem_range.2 hj), Finset.sum_const,
        Finset.card_range, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, smul_eq_mul] at s
      omega
    have pre3 : ∀ i < 6, i < P → d i = 3 := by
      intro i hi hiP
      have a := H.three i hi
      have f := (ff_lin a (by have := d11 i hi; omega)).2.2.1
      have e := eq i hi
      have p := H.pre i hi hiP
      have q := H.first
      obtain ⟨m, hm⟩ := H.even i hi
      have := ex i hi
      rw [ite_eq_right (c := P ≤ i ∧ d i = 3) (by omega)] at e
      by_cases i0 : i = 0
      · subst i0; rw [ite_eq_left rfl] at e; omega
      · rw [ite_eq_right i0] at e; omega
    have odd : ∀ i < 6, ∃ m, d i = 2 * m + 1 := by
      intro i hi
      by_cases hiP : i < P
      · exact ⟨1, pre3 i hi hiP⟩
      have a := H.three i hi
      have f := (ff_lin a (by have := d11 i hi; omega)).2.2.2
      have e := eq i hi
      have p := H.pairs i hi
      obtain ⟨m, hm⟩ := H.even i hi
      have := ex i hi
      have := H.four i hi (by omega)
      rw [ite_eq_right (c := i = 0) (by omega)] at e
      by_cases d3 : d i = 3
      · exact ⟨1, d3⟩
      rw [ite_eq_right (c := P ≤ i ∧ d i = 3) (by omega)] at e
      by_cases d10 : d i = 10
      · have := h10 i hi (by omega) d10 fun l hl hl6 => pre3 l hl6 hl
        omega
      have : d i = 5 ∨ d i = 11 := by omega
      rcases this with h | h
      · exact ⟨2, h⟩
      · exact ⟨5, h⟩
    obtain ⟨m0, e0⟩ := odd 0 (by omega); obtain ⟨m1, e1⟩ := odd 1 (by omega)
    obtain ⟨m2, e2⟩ := odd 2 (by omega); obtain ⟨m3, e3⟩ := odd 3 (by omega)
    obtain ⟨m4, e4⟩ := odd 4 (by omega); obtain ⟨m5, e5⟩ := odd 5 (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hn
    omega

end

end FiveStarts
