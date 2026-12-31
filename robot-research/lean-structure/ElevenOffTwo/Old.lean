import ElevenOffTwo.Small

/-! # A smallest contradiction contains `Y` (057zs, section 2) -/

open scoped InnerProductSpace
open Classical TriangleRules FifteenActive TwoThreefold OutsideTwoPlanes

namespace ElevenOffTwo

variable {V : Type} [Fintype V] {x : V → E} {X Y : E} {R : V → V → Prop} {O : Set V}

/-- **Restoring a ray `w`** whose retained neighbours are at most `a` and `b`, if it lies in no pair context or `a = b`. -/
lemma put_back (hR : ∀ u v, R u v → R v u) (hp : ∀ u v, R u v → Perp x u v) (hx : Cutting.IsRays x) (hc : ∀ u v, InContext x X O u v → R u v) {w a b : V} (wO : w ∈ O) (hn : ∀ v, R w v → v = a ∨ v = b)
    (hs : a = b ∨ ∀ v ∈ O, Perp x w v → X ∉ Submodule.span ℝ {x w, x v}) (h : Sel x X R (O \ {w})) : Sel x X R O := by
  obtain ⟨c, c1, c2, c3, c4⟩ := h
  have cO : c ⊆ O := fun v hv => (c1 hv).1
  have tr : ∀ {u v}, u ∈ O → v ∈ O → Perp x w u → Perp x w v → Perp x u v → R w u ∧ R w v := fun {u v} hu hv h1 h2 h3 => ⟨hc _ _ ⟨wO, hu, h1, Or.inr ⟨v, hv, h2, h3⟩⟩, hc _ _ ⟨wO, hv, h2, Or.inr ⟨u, hu, h1, h3.symm⟩⟩⟩
  have old : ∀ {u}, u ∈ O → u ≠ w → u ∈ O \ {w} := fun hu n => ⟨hu, n⟩
  by_cases k : ∃ v ∈ c, R w v
  · -- the contexts at `w` are met already
    obtain ⟨v, vc, wv⟩ := k
    have T : ∀ {u v'}, u ∈ O → v' ∈ O → Perp x w u → Perp x w v' → Perp x u v' → u ∈ c ∨ v' ∈ c := fun {u v'} hu hv h1 h2 h3 => by
      obtain ⟨r1, r2⟩ := tr hu hv h1 h2 h3
      have n := perp_ne hx h3
      rcases hn _ r1 with rfl | rfl <;> rcases hn _ r2 with rfl | rfl <;> rcases hn _ wv with rfl | rfl <;> tauto
    have Q : ∀ {u}, u ∈ O → Perp x w u → X ∈ Submodule.span ℝ {x w, x u} → u ∈ c := fun {u} hu h1 h2 => by
      have r1 := hc _ _ ⟨wO, hu, h1, Or.inl h2⟩
      rcases hs with rfl | hs
      · have e1 : u = a := by simpa using hn _ r1
        have e2 : v = a := by simpa using hn _ wv
        rw [e1, ← e2]; exact vc
      · exact absurd h2 (hs u hu h1)
    refine ⟨c, cO, c2, fun a' ha b' hb d hd h1 h2 h3 => ?_, fun a' ha b' hb h1 h2 => ?_⟩
    · by_cases ka : a' = w
      · subst ka; exact Or.inr (T hb hd h1 h2 h3)
      by_cases kb : b' = w
      · subst kb; have := T ha hd h1.symm h3 h2; tauto
      by_cases kd : d = w
      · subst kd; have := T ha hb h2.symm h3.symm h1; tauto
      exact c3 a' (old ha ka) b' (old hb kb) d (old hd kd) h1 h2 h3
    · by_cases ka : a' = w
      · subst ka; exact Or.inr (Q hb h1 h2)
      by_cases kb : b' = w
      · subst kb; exact Or.inl (Q ha h1.symm (by rw [Set.pair_comm]; exact h2))
      exact c4 a' (old ha ka) b' (old hb kb) h1 h2
  · push Not at k
    refine ⟨insert w c, Set.insert_subset wO cO, ?_, fun a' ha b' hb d hd h1 h2 h3 => ?_, fun a' ha b' hb h1 h2 => ?_⟩
    · rintro u (rfl | hu) v (rfl | hv) r
      · exact perp_ne hx (hp _ _ r) rfl
      · exact k v hv r
      · exact k u hu (hR _ _ r)
      · exact c2 u hu v hv r
    · by_cases ka : a' = w
      · exact Or.inl (Or.inl ka)
      by_cases kb : b' = w
      · exact Or.inr (Or.inl (Or.inl kb))
      by_cases kd : d = w
      · exact Or.inr (Or.inr (Or.inl kd))
      exact (c3 a' (old ha ka) b' (old hb kb) d (old hd kd) h1 h2 h3).imp Or.inr (Or.imp Or.inr Or.inr)
    · by_cases ka : a' = w
      · exact Or.inl (Or.inl ka)
      by_cases kb : b' = w
      · exact Or.inr (Or.inl kb)
      exact (c4 a' (old ha ka) b' (old hb kb) h1 h2).imp Or.inr Or.inr

/-- The active rays of a family with the centre `Y`: `Y`, `F` and the Y-leaves. -/
lemma act_cases {v : V} (h : v ∈ act x X) : On x Y v ∨ v ∈ off x X Y ∨ v ∈ leaves x Y X := by
  by_cases k : ⟪x v, Y⟫_ℝ = 0
  · exact Or.inr (Or.inr (mem_leaves.2 ⟨k, h.1⟩))
  · by_cases o : On x Y v
    · exact Or.inl o
    · exact Or.inr (Or.inl (mem_off.2 ⟨h, k, fun r e => o ⟨r, e⟩⟩))

omit [Fintype V] in
/-- Two perpendicular Y-leaves: the third ray of their base is on the line of `Y`. -/
lemma wing (hx : Cutting.IsRays x) {l l' v : V} (h : Perp x l l') (h1 : ⟪x l, Y⟫_ℝ = 0) (h2 : ⟪x l', Y⟫_ℝ = 0) (h3 : Perp x l v) (h4 : Perp x l' v) (Y0 : Y ≠ 0) : On x Y v := by
  obtain ⟨t, e⟩ := FifteenActive.perp_unique (hx.ne_zero l) (hx.ne_zero l') h Y0 h3.symm h4.symm (by rw [real_inner_comm]; exact h1) (by rw [real_inner_comm]; exact h2)
  exact ⟨t, e⟩

/-- A Y-leaf has at most one perpendicular Y-leaf. -/
lemma leaf_mate (S : Dirs x X Y) {l m m' : V} (hl : l ∈ leaves x Y X) (h1 : Perp x m l) (h2 : ⟪x m, Y⟫_ℝ = 0) (h3 : Perp x m' l) (h4 : ⟪x m', Y⟫_ℝ = 0) : m = m' :=
  same ⟨S.rays.ne_zero, S.rays.not_parallel⟩ S.Y0 (fun t e => by
    have h := (mem_leaves.1 hl).1
    rw [e, real_inner_smul_left] at h
    rcases mul_eq_zero.1 h with t0 | k
    exacts [S.rays.ne_zero l (by rw [e, t0, zero_smul]), S.Y0 (inner_self_eq_zero.1 k)]) h2 h1 h4 h3

/-- **"Consequently `Y` is old."**  Without `Y` each leaf of a smallest contradiction lies in a base counted by `b` or `s`. -/
theorem centre_old (T : TenCase x X Y) (hO : O ⊆ act x X) (n : ¬Sel x X (Perp x) O) (hm : ∀ w ∈ O, Sel x X (Perp x) (O \ {w})) : ∃ q ∈ O, On x Y q := by
  have S := T.base.dirs
  have hx := T.base.filled.rays
  by_contra no
  push Not at no
  have P : ∀ l ∈ O, l ∈ leaves x Y X → ∃ s ∈ pairs x Y X ∪ singles x X Y, l ∈ s ∧ ∀ m ∈ s, m ∈ leaves x Y X → m = l := fun l lO hl => by
    obtain ⟨l1, l2⟩ := mem_leaves.1 hl
    by_contra k
    refine n ?_
    obtain ⟨c, c1, c2, c3, c4⟩ := hm l lO
    have old : ∀ {u}, u ∈ O → u ≠ l → u ∈ O \ {l} := fun hu n => ⟨hu, n⟩
    have offl : ∀ {v}, v ∈ off x X Y → v ∈ leaves x Y X → False := fun h1 h2 => (mem_off.1 h1).2.1 (mem_leaves.1 h2).1
    have tr : ∀ {u v}, u ∈ O → v ∈ O → Perp x l u → Perp x l v → Perp x u v → False := fun {u v} hu hv h1 h2 h3 => by
      have F : ∀ {u v}, u ∈ O → v ∈ O → Perp x l u → Perp x l v → Perp x u v → u ∈ off x X Y := fun {u v} hu hv h1 h2 h3 => by
        rcases act_cases (Y := Y) (hO hu) with h | h | h
        · exact absurd h (no u hu)
        · exact h
        · exact absurd (wing hx h1 l1 (mem_leaves.1 h).1 h2 h3 S.Y0) (no v hv)
      have fu := F hu hv h1 h2 h3
      have fv := F hv hu h2 h1 h3.symm
      refine k ⟨{l, u, v}, Finset.mem_union_left _ (mem_pairs.2 ⟨triad hx h1 h2 h3, l, by simp, hl, fun w hw => ?_⟩), by simp, fun m hm hl' => ?_⟩
      · obtain ⟨w1, w2⟩ := Finset.mem_erase.1 hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at w2
        rw [off_symm]
        rcases w2 with rfl | rfl | rfl
        exacts [absurd rfl w1, fu, fv]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        exacts [rfl, (offl fu hl').elim, (offl fv hl').elim]
    have pr : ∀ {u}, u ∈ O → Perp x l u → X ∈ Submodule.span ℝ {x l, x u} → False := fun {u} hu h1 h2 => by
      have fu : u ∈ off x X Y := by
        rcases act_cases (Y := Y) (hO hu) with h | h | h
        · exact absurd h (no u hu)
        · exact h
        · exact absurd (ip0 (perp_span h2 (ip0 l1) (ip0 (mem_leaves.1 h).1))) S.C
      obtain ⟨p, p1, p2⟩ := T.base.filled.projX u fu
      -- `p` is the third ray of the base
      have pl : Perp x p l := by
        obtain ⟨r, s, e⟩ := Submodule.mem_span_pair.1 h2
        have r0 : r ≠ 0 := by
          rintro rfl
          rw [zero_smul, zero_add] at e
          have s0 : s ≠ 0 := by rintro rfl; exact S.X0 (by rw [← e, zero_smul])
          exact (hO hu).2 s⁻¹ (by rw [← e, smul_smul, inv_mul_cancel₀ s0, one_smul])
        have := p2
        rw [← e, inner_add_right, real_inner_smul_right, real_inner_smul_right, p1, mul_zero, add_zero] at this
        exact (mul_eq_zero.1 this).resolve_left r0
      have pY : ⟪x p, Y⟫_ℝ ≠ 0 := fun k => absurd (wing hx pl k l1 p1 h1 S.Y0) (no u hu)
      refine k ⟨{p, l, u}, Finset.mem_union_right _ (mem_singles.2 ⟨triad hx pl p1 h1, p, by simp, l, by simp, u, by simp, mem_leaves.2 ⟨p2, pY⟩, hl, fu⟩), by simp, fun m hm hl' => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      exacts [absurd (mem_leaves.1 hl').1 pY, rfl, (offl fu hl').elim]
    refine ⟨c, fun v hv => (c1 hv).1, c2, fun a ha b hb d hd h1 h2 h3 => ?_, fun a ha b hb h1 h2 => ?_⟩
    · by_cases ka : a = l
      · subst ka; exact (tr hb hd h1 h2 h3).elim
      by_cases kb : b = l
      · subst kb; exact (tr ha hd h1.symm h3 h2).elim
      by_cases kd : d = l
      · subst kd; exact (tr ha hb h2.symm h3.symm h1).elim
      exact c3 a (old ha ka) b (old hb kb) d (old hd kd) h1 h2 h3
    · by_cases ka : a = l
      · subst ka; exact (pr hb h1 h2).elim
      by_cases kb : b = l
      · subst kb; exact (pr ha h1.symm (by rw [Set.pair_comm]; exact h2)).elim
      exact c4 a (old ha ka) b (old hb kb) h1 h2
  let A : Finset V := O.toFinset
  let L := A.filter fun v => v ∈ leaves x Y X
  have cL : L.card ≤ 7 := by
    have : L.card ≤ (pairs x Y X ∪ singles x X Y).card := by
      have P' : ∀ l ∈ L, ∃ s ∈ pairs x Y X ∪ singles x X Y, l ∈ s ∧ ∀ m ∈ s, m ∈ leaves x Y X → m = l := fun l hl => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl; exact P l (by simpa [A] using h1) h2
      choose! g g1 g2 g3 using P'
      refine Finset.card_le_card_of_injOn g (fun l hl => g1 l hl) fun l hl m hm e => ?_
      exact (g3 l hl m (by rw [show g l = g m from e]; exact g2 m hm) (Finset.mem_filter.1 hm).2).symm
    have := this.trans (Finset.card_union_le _ _)
    have := T.blocksY
    omega
  have sub : A ⊆ off x X Y ∪ L := fun v hv => by
    have vO : v ∈ O := by simpa [A] using hv
    rcases act_cases (Y := Y) (hO vO) with h | h | h
    · exact absurd h (no v vO)
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hv, h⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have s := T.size
  exact n (T.seventeenX O hO (by rw [Set.ncard_eq_toFinset_card']; change A.card ≤ 17; omega))

/-- **The case of exactly ten rays leads to the input of the search.** -/
theorem old_of (T : TenCase x X Y) : ∃ O R, OldTen x X Y O R := by
  have S := T.base.dirs
  have hx := T.base.filled.rays
  -- a smallest contradictory set of active rays
  obtain ⟨O, ⟨hO, hn⟩, min⟩ := Set.exists_min_image {O : Set V | O ⊆ act x X ∧ ¬Sel x X (Perp x) O} Set.ncard (Set.toFinite _) ⟨_, subset_rfl, T.sideX.contradiction⟩
  have hm : ∀ w ∈ O, Sel x X (Perp x) (O \ {w}) := fun w hw => by
    by_contra k
    have := min _ ⟨Set.sdiff_subset.trans hO, k⟩
    have := Set.ncard_sdiff_singleton_lt_of_mem hw (Set.toFinite O)
    omega
  have h18 : 18 ≤ O.ncard := by by_contra k; exact hn (T.seventeenX O hO (by omega))
  obtain ⟨q, qO, hq⟩ := centre_old T hO hn hm
  -- a smallest set of right angles
  let Good : (V → V → Prop) → Prop := fun R => (∀ a b, R a b → R b a) ∧ (∀ a b, R a b → a ∈ O ∧ b ∈ O ∧ Perp x a b) ∧ (∀ a b, InContext x X O a b → R a b) ∧
    (∀ a ∈ O, ∀ b ∈ O, On x Y a → Perp x a b → R a b) ∧ ¬Sel x X R O
  let size : (V → V → Prop) → ℕ := fun R => {p : V × V | R p.1 p.2}.ncard
  have g0 : Good fun a b => a ∈ O ∧ b ∈ O ∧ Perp x a b := by
    refine ⟨fun a b h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun a b h => h, fun a b h => ⟨h.1, h.2.1, h.2.2.1⟩, fun a ha b hb _ h => ⟨ha, hb, h⟩, ?_⟩
    rintro ⟨c, c1, c2, c3⟩
    exact hn ⟨c, c1, fun a ha b hb k => c2 a ha b hb ⟨c1 ha, c1 hb, k⟩, c3⟩
  obtain ⟨R, ⟨r1, r2, r3, r4, r5⟩, minR⟩ := Set.exists_min_image {R | Good R} size (Set.toFinite _) ⟨_, g0⟩
  have hv : ∀ w ∈ O, Sel x X R (O \ {w}) := fun w hw => (hm w hw).weaken fun a b h => (r2 a b h).2.2
  have d2 : ∀ w ∈ O, ∃ a b, a ≠ b ∧ R w a ∧ R w b := fun w hw => by
    by_contra k
    push Not at k
    refine r5 ?_
    by_cases e : ∃ a, R w a
    · obtain ⟨a, ha⟩ := e
      refine put_back r1 (fun u v h => (r2 u v h).2.2) hx r3 hw (a := a) (b := a) (fun v h => ?_) (Or.inl rfl) (hv w hw)
      by_contra k'
      exact k a v (fun e => k' (Or.inl e.symm)) ha h
    · push Not at e
      exact put_back r1 (fun u v h => (r2 u v h).2.2) hx r3 hw (a := w) (b := w) (fun v h => absurd h (e v)) (Or.inl rfl) (hv w hw)
  have d3 : ∀ w ∈ O, ∀ a ∈ O, ∀ b ∈ O, Perp x w a → Perp x w b → Perp x a b → ∃ d, d ≠ a ∧ d ≠ b ∧ R w d := fun w hw a ha b hb h1 h2 h3 => by
    by_contra k
    push Not at k
    have hn : ∀ v, R w v → v = a ∨ v = b := fun v h => by
      by_contra k'
      push Not at k'
      exact k v k'.1 k'.2 h
    refine r5 (put_back r1 (fun u v h => (r2 u v h).2.2) hx r3 hw hn (Or.inr fun v vO h sp => ?_) (hv w hw))
    rcases hn v (r3 _ _ ⟨hw, vO, h, Or.inl sp⟩) with rfl | rfl
    · exact (hO hb).1 (perp_span sp h2.symm h3.symm)
    · exact (hO ha).1 (perp_span sp h1.symm h3)
  have lf : ∀ l ∈ O, l ∈ leaves x Y X → ∃ v ∈ O, v ∈ off x X Y ∧ R l v := fun l lO hl => by
    by_contra no
    push Not at no
    have out : ∀ {v}, R l v → On x Y v ∨ v ∈ leaves x Y X := fun {v} h => by
      rcases act_cases (Y := Y) (hO (r2 _ _ h).2.1) with k | k | k
      exacts [Or.inl k, absurd h (no v (r2 _ _ h).2.1 k), Or.inr k]
    have uY : ∀ {u v}, On x Y u → On x Y v → u = v := fun {u v} ⟨r, e⟩ ⟨s, e'⟩ => by
      by_contra n
      have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero u (by rw [e, zero_smul])
      exact hx.not_parallel u v n (s * r⁻¹) (by rw [e, e', smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one])
    have uL : ∀ {u v}, R l u → R l v → u ∈ leaves x Y X → v ∈ leaves x Y X → u = v := fun h1 h2 k1 k2 =>
      leaf_mate S hl (r2 _ _ h1).2.2.symm (mem_leaves.1 k1).1 (r2 _ _ h2).2.2.symm (mem_leaves.1 k2).1
    obtain ⟨a, b, ab, ha, hb⟩ := d2 l lO
    have fin : ∀ {a b}, R l a → R l b → On x Y a → b ∈ leaves x Y X → False := fun {a b} ha hb ka kb => by
      have p : Perp x a b := by
        obtain ⟨r, e⟩ := ka
        unfold Perp; rw [e, real_inner_smul_left, real_inner_comm, (mem_leaves.1 kb).1, mul_zero]
      obtain ⟨d, da, db, hd⟩ := d3 l lO a (r2 _ _ ha).2.1 b (r2 _ _ hb).2.1 (r2 _ _ ha).2.2 (r2 _ _ hb).2.2 p
      rcases out hd with k | k
      exacts [da (uY k ka), db (uL hd hb k kb)]
    rcases out ha with ka | ka <;> rcases out hb with kb | kb
    exacts [ab (uY ka kb), fin ha hb ka kb, fin hb ha kb ka, ab (uL ha hb ka kb)]
  -- the numbers
  let A := (off x X Y).filter fun v => v ∈ O
  let L := (leaves x Y X).filter fun v => v ∈ O
  have cA : (O ∩ off x X Y).ncard = A.card := by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [A, and_comm]
  have cL : (O ∩ leaves x Y X).ncard = L.card := by rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [L, and_comm]
  have few := leaf_count S A L ((pairs x Y X).filter fun s : Finset V => ∀ v ∈ s, v ∈ O) (Finset.filter_subset _ _) (Finset.filter_subset _ _) (fun l hl => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hl
      obtain ⟨v, vO, hv, h⟩ := lf l h2 h1
      exact ⟨v, Finset.mem_filter.2 ⟨hv, vO⟩, (r2 _ _ h).2.2⟩) (Finset.filter_subset _ _) fun s hs v vs hv => Finset.mem_filter.2 ⟨hv, (Finset.mem_filter.1 hs).2 v vs⟩
  have many : O.ncard ≤ A.card + L.card + 1 := by
    have sub : O ⊆ ((insert q (A ∪ L) : Finset V) : Set V) := fun v vO => by
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_union]
      rcases act_cases (Y := Y) (hO vO) with h | h | h
      · left
        by_contra n
        obtain ⟨r, e⟩ := hq
        obtain ⟨s, e'⟩ := h
        have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero q (by rw [e, zero_smul])
        exact hx.not_parallel q v (Ne.symm n) (s * r⁻¹) (by rw [e, e', smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one])
      · exact Or.inr (Or.inl (Finset.mem_filter.2 ⟨h, vO⟩))
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨h, vO⟩))
    have h := Set.ncard_le_ncard sub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h
    exact h.trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_union_le _ _)))
  have cA' : A.card ≤ 10 := T.size ▸ Finset.card_filter_le _ _
  refine ⟨O, R, ⟨T, hO, ⟨q, qO, hq⟩, h18, r1, r2, r3, r4, r5, hv, fun a b hab nc na nb => ?_, lf, d2, d3, by rw [cA]; omega, by rw [cA, cL]; omega, by rw [cA, cL]; omega⟩⟩
  by_contra k
  let R' : V → V → Prop := fun u v => R u v ∧ ¬(u = a ∧ v = b) ∧ ¬(u = b ∧ v = a)
  have g : Good R' := by
    refine ⟨fun u v h => ⟨r1 _ _ h.1, fun e => h.2.2 ⟨e.2, e.1⟩, fun e => h.2.1 ⟨e.2, e.1⟩⟩, fun u v h => r2 _ _ h.1, fun u v h => ⟨r3 _ _ h, ?_, ?_⟩, fun u hu v hv ho h => ⟨r4 u hu v hv ho h, ?_, ?_⟩, k⟩
    · rintro ⟨rfl, rfl⟩; exact nc h
    · rintro ⟨rfl, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := h
      exact nc ⟨h2, h1, h3.symm, h4.imp (fun h => by rw [Set.pair_comm]; exact h) fun ⟨d, d1, d2, d3⟩ => ⟨d, d1, d3, d2⟩⟩
    · rintro ⟨rfl, rfl⟩; exact na ho
    · rintro ⟨rfl, rfl⟩; exact nb ho
  have h := minR R' g
  have : size R' < size R := Set.ncard_lt_ncard ⟨fun p hp => hp.1, fun sub => (sub (show (a, b) ∈ {p : V × V | R p.1 p.2} from hab)).2.1 ⟨rfl, rfl⟩⟩ (Set.toFinite _)
  omega

end ElevenOffTwo
