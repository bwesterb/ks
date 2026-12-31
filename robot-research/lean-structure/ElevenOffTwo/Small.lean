import ElevenOffTwo.Enlarge

/-! # Dropping the leaves that are not occupied (057zm, section 1; 057zq, section 1) -/

open scoped InnerProductSpace
open Classical TriangleRules FifteenActive TwoThreefold OutsideTwoPlanes

namespace ElevenOffTwo

attribute [-instance] Subtype.instDecidableEq

variable {V : Type} [Fintype V] {x : V → E} {X Y : E}

/-- **Restoring rays whose only active neighbours are `Y` and rays perpendicular to `Y`.**  "Restore the unoccupied leaves one wing at a time." -/
theorem restore (hx : Cutting.IsRays x) (S : Dirs x X Y) {q : V} (hq : On x Y q) {O : Set V} (hO : O ⊆ act x X) (qO : q ∈ O) (h : Sel x X (Perp x) O)
    (hout : ∀ u ∈ act x X, u ∉ O → ⟪x u, Y⟫_ℝ = 0 ∧ ∀ v ∈ act x X, Perp x u v → v = q ∨ ⟪x v, Y⟫_ℝ = 0) : Sel x X (Perp x) (act x X) := by
  obtain ⟨c, c1, c2, c3, c4⟩ := h
  obtain ⟨r, eq⟩ := hq
  have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero q (by rw [eq, zero_smul])
  have qp : ∀ {u}, Perp x u q ↔ ⟪x u, Y⟫_ℝ = 0 := fun {u} => by unfold Perp; rw [eq, real_inner_smul_right, mul_eq_zero, or_iff_right r0]
  -- two perpendicular rays, both perpendicular to `Y`: the third ray of their base is `q`
  have wing : ∀ {a b d}, Perp x a b → Perp x a d → Perp x b d → ⟪x a, Y⟫_ℝ = 0 → ⟪x b, Y⟫_ℝ = 0 → d = q := fun {a b d} h1 h2 h3 ha hb => by
    obtain ⟨t, e⟩ := FifteenActive.perp_unique (hx.ne_zero a) (hx.ne_zero b) h1 (hx.ne_zero q) h2.symm h3.symm (qp.2 ha).symm (qp.2 hb).symm
    by_contra n
    exact hx.not_parallel q d (Ne.symm n) t e
  have uni : ∀ {a u u'}, ⟪x a, Y⟫_ℝ = 0 → Perp x u a → ⟪x u, Y⟫_ℝ = 0 → Perp x u' a → ⟪x u', Y⟫_ℝ = 0 → u = u' := fun {a u u'} ha h1 h2 h3 h4 =>
    same hx S.Y0 (fun t e => by
      rw [e, real_inner_smul_left] at ha
      rcases mul_eq_zero.1 ha with t0 | k
      exacts [hx.ne_zero a (by rw [e, t0, zero_smul]), S.Y0 (inner_self_eq_zero.1 k)]) h2 h1 h4 h3
  -- a triple with a ray outside `O` contains `q`; a pair too
  have tri : ∀ {a b d}, a ∉ O → a ∈ act x X → b ∈ act x X → d ∈ act x X → Perp x a b → Perp x a d → Perp x b d → b = q ∨ d = q := fun {a b d} hn ha hb hd h1 h2 h3 => by
    obtain ⟨k1, k2⟩ := hout a ha hn
    rcases k2 b hb h1 with k | k
    exacts [Or.inl k, Or.inr (wing h1 h2 h3 k1 k)]
  have pr : ∀ {a b}, a ∉ O → a ∈ act x X → b ∈ act x X → Perp x a b → X ∈ Submodule.span ℝ {x a, x b} → b = q := fun {a b} hn ha hb h1 h2 => by
    obtain ⟨k1, k2⟩ := hout a ha hn
    exact (k2 b hb h1).resolve_right fun k => S.C (ip0 (perp_span h2 (ip0 k1) (ip0 k)))
  by_cases qc : q ∈ c
  · refine ⟨c, c1.trans hO, c2, fun a ha b hb d hd h1 h2 h3 => ?_, fun a ha b hb h1 h2 => ?_⟩
    · by_cases ka : a ∈ O
      · by_cases kb : b ∈ O
        · by_cases kd : d ∈ O
          · exact c3 a ka b kb d kd h1 h2 h3
          · rcases tri kd hd ha hb h2.symm h3.symm h1 with rfl | rfl
            exacts [Or.inl qc, Or.inr (Or.inl qc)]
        · rcases tri kb hb ha hd h1.symm h3 h2 with rfl | rfl
          exacts [Or.inl qc, Or.inr (Or.inr qc)]
      · rcases tri ka ha hb hd h1 h2 h3 with rfl | rfl
        exacts [Or.inr (Or.inl qc), Or.inr (Or.inr qc)]
    · by_cases ka : a ∈ O
      · by_cases kb : b ∈ O
        · exact c4 a ka b kb h1 h2
        · exact Or.inl (pr kb hb ha h1.symm (by rw [Set.pair_comm]; exact h2) ▸ qc)
      · exact Or.inr (pr ka ha hb h1 h2 ▸ qc)
  let e : V → ℕ := fun v => Fintype.equivFin V v
  have einj : ∀ {u v}, e u = e v → u = v := fun h => (Fintype.equivFin V).injective (Fin.ext h)
  let N : Set V := {u | u ∈ act x X ∧ u ∉ O ∧ ∀ u' ∈ act x X, Perp x u' u → u' ≠ q → u' ∉ c ∧ (u' ∉ O → e u < e u')}
  -- one of the two rays of a wing that is not in `O` completely
  have wg : ∀ {a d}, a ∉ O → a ∈ act x X → d ∈ act x X → Perp x a d → ⟪x d, Y⟫_ℝ = 0 → a ∈ N ∨ d ∈ c ∪ N := fun {a d} hn ha hd h1 dY => by
    obtain ⟨aY, -⟩ := hout a ha hn
    by_cases dc : d ∈ c
    · exact Or.inr (Or.inl dc)
    have u1 : ∀ u' ∈ act x X, Perp x u' a → u' ≠ q → u' = d := fun u' hu h2 h3 => uni aY h2 (((hout a ha hn).2 u' hu h2.symm).resolve_left h3) h1.symm dY
    by_cases dO : d ∈ O
    · exact Or.inl ⟨ha, hn, fun u' hu h2 h3 => by rw [u1 u' hu h2 h3]; exact ⟨dc, fun k => absurd dO k⟩⟩
    rcases Nat.lt_or_ge (e a) (e d) with lt | ge
    · exact Or.inl ⟨ha, hn, fun u' hu h2 h3 => by rw [u1 u' hu h2 h3]; exact ⟨dc, fun _ => lt⟩⟩
    · refine Or.inr (Or.inr ⟨hd, dO, fun u' hu h2 h3 => ?_⟩)
      have : u' = a := uni dY h2 (((hout d hd dO).2 u' hu h2.symm).resolve_left h3) h1 aY
      rw [this]
      exact ⟨fun k => hn (c1 k), fun _ => lt_of_le_of_ne ge fun k => perp_ne hx h1 (einj k.symm)⟩
  have tri' : ∀ {a b d}, a ∉ O → a ∈ act x X → b ∈ act x X → d ∈ act x X → Perp x a b → Perp x a d → Perp x b d → a ∈ c ∪ N ∨ b ∈ c ∪ N ∨ d ∈ c ∪ N := fun {a b d} hn ha hb hd h1 h2 h3 => by
    rcases tri hn ha hb hd h1 h2 h3 with rfl | rfl
    · rcases wg hn ha hd h2 (qp.1 h3.symm) with k | k
      exacts [Or.inl (Or.inr k), Or.inr (Or.inr k)]
    · rcases wg hn ha hb h1 (qp.1 h3) with k | k
      exacts [Or.inl (Or.inr k), Or.inr (Or.inl k)]
  have pr' : ∀ {a b}, a ∉ O → a ∈ act x X → b ∈ act x X → Perp x a b → X ∈ Submodule.span ℝ {x a, x b} → a ∈ c ∪ N := fun {a b} hn ha hb h1 h2 => by
    have bq := pr hn ha hb h1 h2
    refine Or.inr ⟨ha, hn, fun u' hu h3 h4 => ?_⟩
    have uY := ((hout a ha hn).2 u' hu h3.symm).resolve_left h4
    exact absurd (perp_span h2 h3 (by rw [bq]; exact qp.2 uY)) hu.1
  refine ⟨c ∪ N, Set.union_subset (c1.trans hO) fun u hu => hu.1, ?_, fun a ha b hb d hd h1 h2 h3 => ?_, fun a ha b hb h1 h2 => ?_⟩
  · have cn : ∀ a ∈ c, ∀ b ∈ N, ¬Perp x a b := fun a ha b hb k => (hb.2.2 a (hO (c1 ha)) k (by rintro rfl; exact qc ha)).1 ha
    rintro a (ha | ha) b (hb | hb) k
    · exact c2 a ha b hb k
    · exact cn a ha b hb k
    · exact cn b hb a ha k.symm
    · have h1 := (hb.2.2 a ha.1 k (by rintro rfl; exact ha.2.1 qO)).2 ha.2.1
      have h2 := (ha.2.2 b hb.1 k.symm (by rintro rfl; exact hb.2.1 qO)).2 hb.2.1
      omega
  · by_cases ka : a ∈ O
    · by_cases kb : b ∈ O
      · by_cases kd : d ∈ O
        · rcases c3 a ka b kb d kd h1 h2 h3 with k | k | k
          exacts [Or.inl (Or.inl k), Or.inr (Or.inl (Or.inl k)), Or.inr (Or.inr (Or.inl k))]
        · rcases tri' kd hd ha hb h2.symm h3.symm h1 with k | k | k
          exacts [Or.inr (Or.inr k), Or.inl k, Or.inr (Or.inl k)]
      · rcases tri' kb hb ha hd h1.symm h3 h2 with k | k | k
        exacts [Or.inr (Or.inl k), Or.inl k, Or.inr (Or.inr k)]
    · exact tri' ka ha hb hd h1 h2 h3
  · by_cases ka : a ∈ O
    · by_cases kb : b ∈ O
      · exact (c4 a ka b kb h1 h2).imp Or.inl Or.inl
      · exact Or.inr (pr' kb hb ha h1.symm (by rw [Set.pair_comm]; exact h2))
    · exact Or.inl (pr' ka ha hb h1 h2)

/-! ### The small family -/

/-- The rays kept: `X`, `Y`, `F` and the neighbours of `F`. -/
def Keep (x : V → E) (X Y : E) (w : V) : Prop := On x X w ∨ On x Y w ∨ w ∈ off x X Y ∨ ∃ v ∈ off x X Y, Perp x w v

/-- The small family. -/
def small (x : V → E) (X Y : E) : {w // Keep x X Y w} → E := fun w => x w

lemma mem_small {w : {w // Keep x X Y w}} : w ∈ off (small x X Y) X Y ↔ w.1 ∈ off x X Y := by simp only [mem_off, Active, small]

lemma off_map : off x X Y = (off (small x X Y) X Y).map (Function.Embedding.subtype _) := by
  ext w; rw [Finset.mem_map]
  exact ⟨fun h => ⟨⟨w, Or.inr (Or.inr (Or.inl h))⟩, mem_small.2 h, rfl⟩, by rintro ⟨v, hv, rfl⟩; exact mem_small.1 hv⟩

lemma keep_symm {w : V} : Keep x X Y w ↔ Keep x Y X w := by unfold Keep; rw [off_symm]; tauto

/-- A base with a member of `F` is kept. -/
lemma base_small (_ : Cutting.IsRays x) {s : Finset V} (hs : s ∈ bases (orthGraph x)) (h : ∀ w ∈ s, Keep x X Y w) : s.subtype (Keep x X Y) ∈ bases (orthGraph (small x X Y)) := by
  refine mem_bases.2 ⟨fun a ha b hb ab => ?_, ?_⟩
  · have := (mem_bases.1 hs).1 a.1 (Finset.mem_subtype.1 ha) b.1 (Finset.mem_subtype.1 hb) fun e => ab (Subtype.ext e)
    exact ⟨ab, this.2⟩
  · rw [← (mem_bases.1 hs).2, ← Finset.card_map (Function.Embedding.subtype _), Finset.subtype_map, Finset.filter_true_of_mem h]

lemma sub_inj {s t : Finset V} (hs : ∀ w ∈ s, Keep x X Y w) (ht : ∀ w ∈ t, Keep x X Y w) (e : s.subtype (Keep x X Y) = t.subtype (Keep x X Y)) : s = t := by
  have := congrArg (Finset.map (Function.Embedding.subtype _)) e
  rwa [Finset.subtype_map, Finset.subtype_map, Finset.filter_true_of_mem hs, Finset.filter_true_of_mem ht] at this

lemma keep_of {s : Finset V} (hs : s ∈ bases (orthGraph x)) {v : V} (vs : v ∈ s) (hv : v ∈ off x X Y) : ∀ w ∈ s, Keep x X Y w := fun w ws => by
  by_cases e : w = v
  · exact Or.inr (Or.inr (Or.inl (e ▸ hv)))
  · exact Or.inr (Or.inr (Or.inr ⟨v, hv, base_perp hs ws vs e⟩))

lemma triples_small (hx : Cutting.IsRays x) : (triples x X Y).card ≤ (triples (small x X Y) X Y).card := by
  have k : ∀ s ∈ triples x X Y, ∀ w ∈ s, Keep x X Y w := fun s hs w ws => Or.inr (Or.inr (Or.inl ((mem_triples.1 hs).2 ws)))
  refine Finset.card_le_card_of_injOn (fun s => s.subtype (Keep x X Y)) (fun s hs => ?_) fun s hs t ht e => sub_inj (k s hs) (k t ht) e
  exact mem_triples.2 ⟨base_small hx (mem_triples.1 hs).1 (k s hs), fun w hw => mem_small.2 ((mem_triples.1 hs).2 (Finset.mem_subtype.1 hw))⟩

lemma pairs_small (hx : Cutting.IsRays x) : (pairs x Y X).card ≤ (pairs (small x X Y) Y X).card := by
  have k : ∀ s ∈ pairs x Y X, ∀ w ∈ s, Keep x X Y w := fun s hs => by
    obtain ⟨b, l, ls, hl, sub⟩ := mem_pairs.1 hs
    obtain ⟨u, us, u1, -⟩ := third b l l
    exact keep_of b us (by rw [off_symm]; exact sub (Finset.mem_erase.2 ⟨u1, us⟩))
  refine Finset.card_le_card_of_injOn (fun s => s.subtype (Keep x X Y)) (fun s hs => ?_) fun s hs t ht e => sub_inj (k s hs) (k t ht) e
  obtain ⟨b, l, ls, hl, sub⟩ := mem_pairs.1 hs
  refine mem_pairs.2 ⟨base_small hx b (k s hs), ⟨l, k s hs l ls⟩, Finset.mem_subtype.2 ls, mem_leaves.2 ⟨(mem_leaves.1 hl).1, (mem_leaves.1 hl).2⟩, fun w hw => ?_⟩
  obtain ⟨w1, w2⟩ := Finset.mem_erase.1 hw
  have := sub (Finset.mem_erase.2 ⟨fun e => w1 (Subtype.ext e), Finset.mem_subtype.1 w2⟩)
  rw [off_symm] at this ⊢; exact mem_small.2 this

/-- `t + b ≥ 3`, and `t + b ≥ 4` unless a ray of `F` has a weight strictly between 0 and 1. -/
lemma Big.count (B : Big x X Y) : 3 ≤ (triples x X Y).card + (pairs x Y X).card ∧ (4 ≤ (triples x X Y).card + (pairs x Y X).card ∨ ∃ v ∈ off x X Y, 0 < weight X Y (x v) ∧ weight X Y (x v) < 1) := by
  have h := OutsideTwoPlanes.two B.ks B.dirs
  have d := delta_le (x := x) (X := X) (Y := Y)
  refine ⟨by omega, ?_⟩
  by_cases hN : NormalMate x X Y
  · obtain ⟨h, A, h1, h2, h3, h4⟩ := hN
    obtain ⟨v, hv, o⟩ := B.mateX h A h1 h2 h3 h4
    exact Or.inr ⟨v, hv, weight_between B.dirs h1 h2 h3 h4 hv o⟩
  · left
    have : delta x X Y = 0 := by unfold delta; rw [ite_eq_right hN]
    omega

/-- **The small family has all that does not depend on `f`.** -/
theorem Big.toSmall (B : Big x X Y) : Base (small x X Y) X Y ∧ (off (small x X Y) X Y).card = (off x X Y).card := by
  have hx : Cutting.IsRays x := ⟨B.ks.ne_zero, B.ks.not_parallel⟩
  have k : ∀ {w}, w ∈ off x X Y → Keep x X Y w := fun h => Or.inr (Or.inr (Or.inl h))
  refine ⟨⟨⟨⟨fun w => hx.ne_zero _, fun v w n r => hx.not_parallel _ _ (fun e => n (Subtype.ext e)) r⟩, B.dirs.C, B.dirs.ne, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, by rw [off_map (x := x), Finset.card_map]⟩
  · obtain ⟨v, hv⟩ := B.presentX; exact ⟨⟨v, Or.inl hv⟩, hv⟩
  · obtain ⟨v, hv⟩ := B.presentY; exact ⟨⟨v, Or.inr (Or.inl hv)⟩, hv⟩
  · intro v hv; obtain ⟨u, u1, u2⟩ := B.projX v (mem_small.1 hv); exact ⟨⟨u, Or.inr (Or.inr (Or.inr ⟨v, mem_small.1 hv, u1⟩))⟩, u1, u2⟩
  · intro v hv; obtain ⟨u, u1, u2⟩ := B.projY v (mem_small.1 hv); exact ⟨⟨u, Or.inr (Or.inr (Or.inr ⟨v, mem_small.1 hv, u1⟩))⟩, u1, u2⟩
  · rintro ⟨u, h | h | h | ⟨v, hv, h⟩⟩
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl (mem_small.2 h))), Or.inr (Or.inr (Or.inr ⟨⟨v, k hv⟩, mem_small.2 hv, h⟩))]
  · intro v hv; obtain ⟨w, hw, h⟩ := B.neighbour v (mem_small.1 hv); exact ⟨⟨w, k hw⟩, mem_small.2 hw, h⟩
  · intro v hv
    obtain ⟨h1, h2⟩ := mem_normalSide.1 hv
    obtain ⟨w, hw, w', hw', n, h, h'⟩ := B.two v (mem_normalSide.2 ⟨mem_small.1 h1, h2⟩)
    exact ⟨⟨w, k hw⟩, mem_small.2 hw, ⟨w', k hw'⟩, mem_small.2 hw', fun e => n (congrArg Subtype.val e), h, h'⟩
  · intro v hv
    obtain ⟨s, hs, vs⟩ := B.covered v (mem_small.1 hv)
    exact ⟨_, base_small hx hs (keep_of hs vs (mem_small.1 hv)), Finset.mem_subtype.2 vs⟩

lemma Base.dirs (B : Base x X Y) : Dirs x X Y := ⟨⟨B.filled.rays.ne_zero, B.filled.rays.not_parallel⟩, B.filled.nonorthogonal, B.filled.distinct⟩

/-- In the small family every Y-leaf is occupied. -/
lemma Base.occupied (B : Base x X Y) {l : V} (hl : l ∈ leaves x Y X) : ∃ v ∈ off x X Y, Perp x l v := by
  obtain ⟨h1, h2⟩ := mem_leaves.1 hl
  rcases B.filled.only l with ⟨r, e⟩ | ⟨r, e⟩ | h | h
  · rw [e, real_inner_smul_left] at h1
    rcases mul_eq_zero.1 h1 with r0 | k
    exacts [absurd (by rw [e, r0, zero_smul]) (B.filled.rays.ne_zero l), absurd k B.filled.nonorthogonal]
  · rw [e, real_inner_smul_left] at h1
    rcases mul_eq_zero.1 h1 with r0 | k
    exacts [absurd (by rw [e, r0, zero_smul]) (B.filled.rays.ne_zero l), absurd (inner_self_eq_zero.1 k) B.dirs.Y0]
  · exact absurd h1 (mem_off.1 h).2.1
  · exact h

/-- **One centre of the small family.** -/
theorem Big.side (B : Big x X Y) : Side (small x X Y) X Y := by
  have hx : Cutting.IsRays x := ⟨B.ks.ne_zero, B.ks.not_parallel⟩
  have hB := B.toSmall.1
  refine ⟨fun h => ?_, B.count.1.trans (add_le_add (triples_small hx) (pairs_small hx)), ?_⟩
  · refine no_sel B.ks B.dirs.X0 ?_
    obtain ⟨q, hq⟩ := B.presentY
    have h := (sel_image (x := x) (Function.Embedding.subtype (Keep x X Y)) (fun w => rfl) _).2 h
    have aq : q ∈ act x X := by
      obtain ⟨r, e⟩ := hq
      have r0 : r ≠ 0 := by rintro rfl; exact hx.ne_zero q (by rw [e, zero_smul])
      refine ⟨by rw [e, real_inner_smul_left]; exact mul_ne_zero r0 fun k => B.dirs.C (ip0 k), fun t k => B.dirs.ne (r⁻¹ * t) ?_⟩
      rw [mul_smul, ← k, e, smul_smul, inv_mul_cancel₀ r0, one_smul]
    refine restore (O := Function.Embedding.subtype (Keep x X Y) '' act (small x X Y) X) hx B.dirs hq (by rintro _ ⟨w, hw, rfl⟩; exact hw) ⟨⟨q, Or.inr (Or.inl hq)⟩, aq, rfl⟩ h fun u hu hn => ?_
    have nk : ¬Keep x X Y u := fun k => hn ⟨⟨u, k⟩, hu, rfl⟩
    unfold Keep at nk
    push Not at nk
    obtain ⟨n1, n2, n3, n4⟩ := nk
    refine ⟨?_, fun v hv o => ?_⟩
    · by_contra k; exact n3 (mem_off.2 ⟨hu, k, fun r e => n2 ⟨r, e⟩⟩)
    · by_contra k
      push Not at k
      refine n4 v (mem_off.2 ⟨hv, k.2, fun r e => k.1 ?_⟩) o
      by_contra n
      obtain ⟨t, et⟩ := hq
      have t0 : t ≠ 0 := by rintro rfl; exact hx.ne_zero q (by rw [et, zero_smul])
      exact hx.not_parallel q v (Ne.symm n) (r * t⁻¹) (by rw [e, et, smul_smul, mul_assoc, inv_mul_cancel₀ t0, mul_one])
  · have := leaf_count hB.dirs (off (small x X Y) X Y) (leaves (small x X Y) Y X) (pairs (small x X Y) Y X) subset_rfl subset_rfl (fun l hl => hB.occupied hl) subset_rfl (fun _ _ _ _ h => h)
    rwa [show (off (small x X Y) X Y).filter (fun v => v ∈ normalSide (small x X Y) X Y) = normalSide (small x X Y) X Y from by
      ext v; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_normalSide.1 h).1, h⟩⟩] at this

/-- **`s + e + a + 3 ≤ f`** in the small family (057zu, (1)). -/
theorem Big.blocks (B : Big x X Y) : (singles (small x X Y) X Y).card + (common (small x X Y) X Y).card + (pairs (small x X Y) X Y).card + 3 ≤ (off (small x X Y) X Y).card := by
  have hx : Cutting.IsRays x := ⟨B.ks.ne_zero, B.ks.not_parallel⟩
  have h1 := triples_small (X := X) (Y := Y) hx
  have h2 := pairs_small (X := X) (Y := Y) hx
  obtain ⟨c1, c2⟩ := B.count
  refine three_blocks_of B.toSmall.1.dirs (by omega) (c2.imp (fun h => by omega) ?_)
  rintro ⟨v, hv, h⟩
  exact ⟨⟨v, Or.inr (Or.inr (Or.inl hv))⟩, mem_small.2 hv, h⟩

/-- The number of active rays of the small family: `F`, `Y` and the Y-leaves. -/
lemma Base.act_card (B : Base x X Y) : (act x X).ncard = (off x X Y).card + (leaves x Y X).card + 1 := by
  have h := active_count B.dirs.symm
  have n : ¬Absent x Y := fun k => by obtain ⟨v, r, e⟩ := B.filled.presentY; exact k v r e
  rw [ite_eq_right n, off_symm] at h
  rw [← h, ← Set.ncard_coe_finset]
  congr 1; ext v; simp [act]

end ElevenOffTwo
