import ElevenOffTwo.Basic

/-! # Two counts by hand: occupied leaves (057zq, (1)) and three blocks (057zu, (1)) -/

open scoped InnerProductSpace
open Classical TriangleRules FifteenActive TwoThreefold OutsideTwoPlanes

namespace ElevenOffTwo

variable {V : Type} [Fintype V] {x : V → E} {X Y : E}

/-- An X-leaf cannot be on the line of `Y`, and so on: a ray of `F` has at most one neighbour perpendicular to `Y`. -/
lemma leaf_unique (S : Dirs x X Y) {v l l' : V} (hv : v ∈ off x X Y) (h1 : Perp x l v) (h2 : ⟪x l, Y⟫_ℝ = 0) (h3 : Perp x l' v) (h4 : ⟪x l', Y⟫_ℝ = 0) : l = l' :=
  same ⟨S.rays.ne_zero, S.rays.not_parallel⟩ S.Y0 (fun r e => (mem_off.1 hv).2.2 r e) h2 h1 h4 h3

lemma mem_normalSide {v : V} : v ∈ normalSide x X Y ↔ v ∈ off x X Y ∧ ∀ n : E, ⟪n, X⟫_ℝ = 0 → ⟪n, Y⟫_ℝ = 0 → ⟪n, x v⟫_ℝ = 0 := by simp [normalSide]

/-- **`L + |D| + b ≤ f`**, for any part `A` of `F`, any set `L` of Y-leaves with a neighbour in `A`, and any set `P` of pairs inside `A` completed by Y-leaves. -/
theorem leaf_count (S : Dirs x X Y) (A L : Finset V) (P : Finset (Finset V)) (hA : A ⊆ off x X Y) (hL : L ⊆ leaves x Y X) (hLA : ∀ l ∈ L, ∃ v ∈ A, Perp x l v)
    (hP : P ⊆ pairs x Y X) (hPA : ∀ s ∈ P, ∀ v ∈ s, v ∈ off x X Y → v ∈ A) : L.card + (A.filter fun v => v ∈ normalSide x X Y).card + P.card ≤ A.card := by
  have form : ∀ s ∈ P, ∃ l u v, s = {l, u, v} ∧ u ≠ v ∧ l ∈ leaves x Y X ∧ u ∈ A ∧ v ∈ A ∧ Perp x l u ∧ Perp x l v ∧ s ∈ bases (orthGraph x) := fun s hs => by
    obtain ⟨b, l, ls, hl, sub⟩ := mem_pairs.1 (hP hs)
    obtain ⟨u, us, u1, -⟩ := third b l l
    obtain ⟨v, vs, v1, v2⟩ := third b l u
    have m : ∀ z ∈ s, z ≠ l → z ∈ A := fun z zs zl => hPA s hs z zs (by rw [off_symm]; exact sub (Finset.mem_erase.2 ⟨zl, zs⟩))
    refine ⟨l, u, v, (Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_).symm, v2.symm, hl, m u us u1, m v vs v1, base_perp b ls us u1.symm, base_perp b ls vs v1.symm, b⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw; rcases hw with rfl | rfl | rfl <;> assumption
    · rw [(mem_bases.1 b).2, Finset.card_eq_three.2 ⟨l, u, v, u1.symm, v1.symm, v2.symm, rfl⟩]
  rcases isEmpty_or_nonempty V with hV | hV
  · have : P = ∅ := Finset.eq_empty_of_forall_notMem fun s hs => hV.elim (form s hs).choose
    simp [Finset.eq_empty_of_isEmpty L, Finset.eq_empty_of_isEmpty A, this]
  choose! l u v hs uv hl hu hv lu lv hb using form
  have us : ∀ s ∈ P, u s ∈ s := fun s h => (Finset.ext_iff.1 (hs s h) (u s)).2 (by simp)
  have vs : ∀ s ∈ P, v s ∈ s := fun s h => (Finset.ext_iff.1 (hs s h) (v s)).2 (by simp)
  have ls : ∀ s ∈ P, l s ∈ s := fun s h => (Finset.ext_iff.1 (hs s h) (l s)).2 (by simp)
  -- a ray of `F` in a pair determines the pair
  have det : ∀ s ∈ P, ∀ t ∈ P, ∀ w ∈ A, w ∈ s → w ∈ t → s = t := fun s h1 t h2 w hw ws wt =>
    same_at S.symm (by rw [off_symm]; exact hA hw) (hb s h1) (hb t h2) ws wt (ls s h1) (ls t h2) (mem_leaves.1 (hl s h1)).1 (mem_leaves.1 (hl t h2)).1
  set D := A.filter fun v => v ∈ normalSide x X Y
  -- a member of `D` has no Y-leaf
  have nD : ∀ {m w}, m ∈ leaves x Y X → Perp x m w → w ∉ D := fun {m w} hm h hw => by
    obtain ⟨hF, hn⟩ := mem_normalSide.1 (Finset.mem_filter.1 hw).2
    obtain ⟨n, n0, n1, n2⟩ := EighteenActive.exists_perp X Y
    obtain ⟨m1, m2⟩ := mem_leaves.1 hm
    obtain ⟨r, e⟩ := BowTies.perp_unique S.Y0 n0 (fun r e => (mem_off.1 hF).2.2 r e) n2 (hn n n1 n2) m1 h
    exact m2 (by rw [e, real_inner_smul_left, n1, mul_zero])
  -- each leaf has a neighbour that is no `u s`
  have pick : ∀ m ∈ L, ∃ w ∈ A, Perp x m w ∧ ∀ s ∈ P, w ≠ u s := fun m hm => by
    by_cases k : ∃ s ∈ P, l s = m
    · obtain ⟨s, h1, rfl⟩ := k
      exact ⟨v s, hv s h1, lv s h1, fun t h2 e => uv s h1 (by rw [det s h1 t h2 (v s) (hv s h1) (vs s h1) (e ▸ us t h2), ← e, det t h2 s h1 (u t) (hu t h2) (us t h2) (e ▸ vs s h1)])⟩
    · obtain ⟨w, hw, h⟩ := hLA m hm
      refine ⟨w, hw, h, fun s h1 e => k ⟨s, h1, ?_⟩⟩
      exact leaf_unique S (hA hw) (by rw [e]; exact lu s h1) (mem_leaves.1 (hl s h1)).1 h (mem_leaves.1 (hL hm)).1
  choose! g gA gp gu using pick
  have c1 : (L.image g).card = L.card := Finset.card_image_of_injOn fun m h1 m' h2 e =>
    leaf_unique S (hA (gA m h1)) (gp m h1) (mem_leaves.1 (hL h1)).1 (by have := gp m' h2; rwa [show g m' = g m from e.symm] at this) (mem_leaves.1 (hL h2)).1
  have c2 : (P.image u).card = P.card := Finset.card_image_of_injOn fun s h1 t h2 e => det s h1 t h2 (u s) (hu s h1) (us s h1) (by have := us t h2; rwa [show u t = u s from e.symm] at this)
  have d1 : Disjoint (L.image g) D := Finset.disjoint_left.2 fun w h1 h2 => by
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h1; exact nD (hL hm) (gp m hm) h2
  have d2 : Disjoint (L.image g ∪ D) (P.image u) := Finset.disjoint_left.2 fun w h1 h2 => by
    obtain ⟨s, h3, rfl⟩ := Finset.mem_image.1 h2
    rcases Finset.mem_union.1 h1 with h | h
    · obtain ⟨m, hm, e⟩ := Finset.mem_image.1 h; exact gu m hm s h3 e
    · exact nD (hl s h3) (lu s h3) h
  have c := Finset.card_le_card (show (L.image g ∪ D) ∪ P.image u ⊆ A from Finset.union_subset (Finset.union_subset (Finset.image_subset_iff.2 gA) (Finset.filter_subset _ _)) (Finset.image_subset_iff.2 hu))
  rwa [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, c1, c2] at c

/-! ### Three blocks -/

/-- **`s + e + a + 3 ≤ f`** (057zu, (1)): from `t + b ≥ 3`, and `t + b ≥ 4` unless some ray of `F` has a weight strictly between 0 and 1. -/
theorem three_blocks_of (S : Dirs x X Y) (h3 : 3 ≤ (triples x X Y).card + (pairs x Y X).card)
    (h4 : 4 ≤ (triples x X Y).card + (pairs x Y X).card ∨ ∃ v ∈ off x X Y, 0 < weight X Y (x v) ∧ weight X Y (x v) < 1) :
    (singles x X Y).card + (common x X Y).card + (pairs x X Y).card + 3 ≤ (off x X Y).card := by
  obtain ⟨R, β, B⟩ := exists_blocks S
  have c := (count S B).1
  have k := B.card
  suffices 3 ≤ R.card by omega
  by_contra lt
  have r2 : R.card = 2 := by
    have h0 : Nat.choose 0 2 = 0 := rfl
    have h1 : Nat.choose 1 2 = 0 := rfl
    rcases (by omega : R.card = 0 ∨ R.card = 1 ∨ R.card = 2) with e | e | e
    · rw [e] at c; omega
    · rw [e] at c; omega
    · exact e
  have ch : R.card.choose 2 = 1 := by rw [r2]; rfl
  rcases h4 with h4 | ⟨v, hv, v0, v1⟩
  · omega
  -- both blocks have a member of weight -1
  have h1 := card_rest (x := x) (X := X) (Y := Y)
  have h2 := card_rest_le S B
  have key : ∀ s ∈ twoOnes x X Y, ∃ w, Minus x X Y s w := fun s hs => twoOnes_minus S hs
  choose w hw using key
  let I : Finset V := (twoOnes x X Y).attach.image fun s => β (w s.1 s.2)
  have cI : I.card = (twoOnes x X Y).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    exact Subtype.ext ((hw s hs).block_unique S B (hw t ht) h)
  have IR : I = R := Finset.eq_of_subset_of_card_le (fun r hr => by
    obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.1 hr
    exact B.mem _ (hw s hs).2.1) (by omega)
  have vN : v ∈ off x X Y \ singletons x X Y := Finset.mem_sdiff.2 ⟨hv, fun h => by have := weight_singleton S h; linarith⟩
  have := B.mem v vN
  rw [← IR] at this
  obtain ⟨⟨s, hs⟩, -, e⟩ := Finset.mem_image.1 this
  have m := hw s hs
  by_cases n : w s hs = v
  · have := m.2.2.1; rw [n] at this; linarith
  · obtain h | ⟨p, hp, a1, a2⟩ := B.eq_or S m.2.1 vN e
    · exact n h
    · have := weight_paired S hp a1 a2 n (Finset.mem_sdiff.1 m.2.1).1 hv
      rw [m.2.2.1] at this; linarith

/-- A ray of `F` in the plane of `X` and the common perpendicular has a weight strictly between 0 and 1. -/
lemma weight_between (S : Dirs x X Y) {h A v : V} (hX : ⟪x h, X⟫_ℝ = 0) (hY : ⟪x h, Y⟫_ℝ = 0) (AX : ⟪x A, X⟫_ℝ = 0) (Ah : ⟪x A, x h⟫_ℝ = 0) (hv : v ∈ off x X Y) (Av : ⟪x A, x v⟫_ℝ = 0) :
    0 < weight X Y (x v) ∧ weight X Y (x v) < 1 := by
  have vX := (mem_off.1 hv).1
  rw [weight_plane S.C S.X0 (S.rays.ne_zero h) (S.rays.ne_zero A) hX hY AX Ah Av]
  have p1 : 0 < ⟪X, X⟫_ℝ := real_inner_self_pos.2 S.X0
  have p2 : 0 < ⟪x v, x v⟫_ℝ := real_inner_self_pos.2 (S.rays.ne_zero v)
  have n : ⟪X, x v⟫_ℝ ≠ 0 := fun k => vX.1 (ip0 k)
  refine ⟨by positivity, (div_lt_one (mul_pos p1 p2)).2 ?_⟩
  -- strict Cauchy inequality
  let d := x v - (⟪X, x v⟫_ℝ / ⟪X, X⟫_ℝ) • X
  have d0 : d ≠ 0 := sub_ne_zero.2 (vX.2 _)
  have dp : 0 < ⟪d, d⟫_ℝ := real_inner_self_pos.2 d0
  have e : ⟪d, d⟫_ℝ = ⟪x v, x v⟫_ℝ - ⟪X, x v⟫_ℝ ^ 2 / ⟪X, X⟫_ℝ := by
    simp only [d, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm X (x v)]
    field_simp; ring
  rw [e, sub_pos, div_lt_iff₀ p1] at dp
  linarith

end ElevenOffTwo
