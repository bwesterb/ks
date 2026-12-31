import OutsideTwoPlanes.Types

/-! # Section 2, the count: `t + b ≤ (m - δ) + m(m-1)/2` for the `m = |F| - s - a - e` blocks -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies FifteenActive TwoThreefold

namespace OutsideTwoPlanes

variable {V : Type} [Fintype V] {x : V → E} {X Y : E}

local notation "G" => orthGraph x

/-- **The blocks**, each given by one of its rays: a set `R` of `m` rays of `F` that are no singletons, and for every nonsingleton `v` of `F`
the representative `β v`, which is `v` itself or the other ray of its pair. -/
structure Blocks (x : V → E) (X Y : E) (R : Finset V) (β : V → V) : Prop where
  sub : R ⊆ off x X Y \ singletons x X Y
  card : R.card + (singles x X Y).card + (pairs x X Y).card + (common x X Y).card = (off x X Y).card
  mem : ∀ v ∈ off x X Y \ singletons x X Y, β v ∈ R
  or : ∀ v ∈ off x X Y \ singletons x X Y, β v = v ∨ ∃ p ∈ paired x X Y, v ∈ p ∧ β v ∈ p

theorem exists_blocks (S : Dirs x X Y) : ∃ R β, Blocks x X Y R β := by
  -- `rep p` leaves the list of representatives, `oth p` stays
  have key : ∀ p ∈ paired x X Y, ∃ u v, u ≠ v ∧ u ∈ p ∧ v ∈ p ∧ u ∈ off x X Y ∧ v ∈ off x X Y ∧ ∀ w ∈ p, w ∈ off x X Y → w = u ∨ w = v := fun p hp => by
    obtain ⟨-, c, u, v, e, uv, cX, uF, vF⟩ := paired_form hp
    refine ⟨u, v, uv, by rw [e]; simp, by rw [e]; simp, uF, vF, fun w hw wF => ?_⟩
    rw [e] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | h | h
    exacts [absurd rfl (off_ne wF cX), Or.inl h, Or.inr h]
  choose u v uv up vp uF vF only using key
  have same : ∀ {p q : Finset V}, p ∈ paired x X Y → q ∈ paired x X Y → ∀ {w}, w ∈ off x X Y → w ∈ p → w ∈ q → p = q := fun hp hq w wF wp wq => by
    obtain ⟨b, c, c1, c2, -⟩ := mem_paired.1 hp
    obtain ⟨b', c', c1', c2', -⟩ := mem_paired.1 hq
    exact same_at S wF b b' wp wq c1 c1' c2 c2'
  let D : Finset V := (paired x X Y).attach.image fun p => u p.1 p.2
  have cD : D.card = (paired x X Y).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    rintro ⟨p, hp⟩ ⟨q, hq⟩ e
    exact Subtype.ext (same hp hq (uF p hp) (up p hp) (by rw [show u p hp = u q hq from e]; exact up q hq))
  have mD : ∀ {w}, w ∈ D ↔ ∃ p, ∃ hp : p ∈ paired x X Y, u p hp = w := fun {w} => by simp [D]
  have DN : D ⊆ off x X Y \ singletons x X Y := fun w hw => by
    obtain ⟨p, hp, rfl⟩ := mD.1 hw
    exact Finset.mem_sdiff.2 ⟨uF p hp, paired_not_single S hp (up p hp)⟩
  refine ⟨(off x X Y \ singletons x X Y) \ D, fun w => if h : ∃ p, ∃ hp : p ∈ paired x X Y, u p hp = w then v h.choose h.choose_spec.choose else w,
    Finset.sdiff_subset, ?_, fun w hw => ?_, fun w hw => ?_⟩
  · have h1 := Finset.card_sdiff_add_card_eq_card DN
    have h2 := Finset.card_sdiff_add_card_eq_card (show singletons x X Y ⊆ off x X Y from Finset.filter_subset _ _)
    have h3 := card_singletons S
    have h4 := card_paired (x := x) (X := X) (Y := Y)
    omega
  · beta_reduce
    split_ifs with h
    · have hp := h.choose_spec.choose
      set p := h.choose
      refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨vF p hp, paired_not_single S hp (vp p hp)⟩, fun hD => ?_⟩
      obtain ⟨q, hq, e⟩ := mD.1 hD
      have : p = q := same hp hq (vF p hp) (vp p hp) (by rw [← e]; exact up q hq)
      subst this
      exact uv p hp e
    · exact Finset.mem_sdiff.2 ⟨hw, fun hD => h (mD.1 hD)⟩
  · beta_reduce
    split_ifs with h
    · have hp := h.choose_spec.choose
      have e := h.choose_spec.choose_spec
      have k : ∀ w', u h.choose hp = w' → w' ∈ h.choose := fun w' e' => e' ▸ up _ hp
      exact Or.inr ⟨h.choose, hp, k w e, vp _ hp⟩
    · exact Or.inl rfl

namespace Blocks

variable {R : Finset V} {β : V → V}

/-- Two rays of one block are equal or form a pair. -/
lemma eq_or (S : Dirs x X Y) (B : Blocks x X Y R β) {u v : V} (hu : u ∈ off x X Y \ singletons x X Y) (hv : v ∈ off x X Y \ singletons x X Y)
    (e : β u = β v) : u = v ∨ ∃ p ∈ paired x X Y, u ∈ p ∧ v ∈ p := by
  rcases B.or u hu with h | ⟨p, hp, h1, h2⟩ <;> rcases B.or v hv with h' | ⟨q, hq, h3, h4⟩
  · exact Or.inl (by rw [← h, ← h', e])
  · exact Or.inr ⟨q, hq, by rw [← h, e]; exact h4, h3⟩
  · exact Or.inr ⟨p, hp, h1, by rw [← h', ← e]; exact h2⟩
  · obtain ⟨b, c, c1, c2, -⟩ := mem_paired.1 hp
    obtain ⟨b', c', c1', c2', -⟩ := mem_paired.1 hq
    have wF := (Finset.mem_sdiff.1 (B.sub (B.mem u hu))).1
    have := same_at S wF b b' h2 (by rw [e]; exact h4) c1 c1' c2 c2'
    subst this
    exact Or.inr ⟨p, hp, h1, h3⟩

end Blocks

/-- The bases of `F` with at least two singletons. -/
noncomputable def twoOnes (x : V → E) (X Y : E) : Finset (Finset V) :=
  (triples x X Y).filter fun s => ∃ w p q, s = {w, p, q} ∧ p ≠ q ∧ p ∈ singletons x X Y ∧ q ∈ singletons x X Y

/-- `w` is the third ray of a base with two singletons, so its weight is -1. -/
def Minus (x : V → E) (X Y : E) (s : Finset V) (w : V) : Prop :=
  s ∈ bases (orthGraph x) ∧ w ∈ off x X Y \ singletons x X Y ∧ weight X Y (x w) = -1 ∧ ∃ p q, s = {w, p, q} ∧ p ≠ q ∧ weight X Y (x p) = 1 ∧ weight X Y (x q) = 1

lemma twoOnes_minus (S : Dirs x X Y) {s : Finset V} (hs : s ∈ twoOnes x X Y) : ∃ w, Minus x X Y s w := by
  obtain ⟨h, w, p, q, e, pq, hp, hq⟩ := Finset.mem_filter.1 hs
  obtain ⟨b, sub⟩ := mem_triples.1 h
  have h1 := weight_singleton S hp
  have h2 := weight_singleton S hq
  have h3 := weight_base S (e ▸ b)
  have hw : weight X Y (x w) = -1 := by linarith
  refine ⟨w, b, Finset.mem_sdiff.2 ⟨sub (by rw [e]; simp), fun h => ?_⟩, hw, p, q, e, pq, h1, h2⟩
  have := weight_singleton S h; linarith

/-- **"Any ray can serve in this role at most once by the quadratic argument."** -/
lemma Minus.unique (S : Dirs x X Y) {s t : Finset V} {w : V} (h : Minus x X Y s w) (h' : Minus x X Y t w) : s = t := by
  obtain ⟨b, -, -, p, q, rfl, pq, wp, wq⟩ := h
  obtain ⟨b', -, -, p', q', rfl, pq', wp', wq'⟩ := h'
  have a := CommonMate.triad b
  have a' := CommonMate.triad b'
  have : p' = p ∨ p' = q := by
    by_contra n
    push Not at n
    exact no_three S pq n.1.symm n.2.symm a.1.2 a.2.1.2 a'.1.2 wp wq wp'
  exact base_eq (CommonMate.sq S.rays) b b' a'.1.1 (by simp) (by rcases this with rfl | rfl <;> simp) (by simp) (by simp)

/-- **"In a paired block at most one member can do so because the weights sum to one."**  So the block determines the base. -/
lemma Minus.block_unique (S : Dirs x X Y) {R : Finset V} {β : V → V} (B : Blocks x X Y R β) {s t : Finset V} {w w' : V} (h : Minus x X Y s w)
    (h' : Minus x X Y t w') (e : β w = β w') : s = t := by
  by_cases n : w = w'
  · subst n; exact h.unique S h'
  · obtain h1 | ⟨r, hr, h1, h2⟩ := B.eq_or S h.2.1 h'.2.1 e
    · exact absurd h1 n
    · have := weight_paired S hr h1 h2 n (Finset.mem_sdiff.1 h.2.1).1 (Finset.mem_sdiff.1 h'.2.1).1
      rw [h.2.2.1, h'.2.2.1] at this; norm_num at this

/-- The members other than `l` of a base through the `X`-leaf `l` that avoids `X`: rays of `F` or `Y`-leaves. -/
lemma leaf_base (S : Dirs x X Y) {l z : V} {s : Finset V} (hl : l ∈ leaves x X Y) (hs : s ∈ bases G) (ls : l ∈ s) (hX : ∀ w ∈ s, ∀ r : ℝ, x w ≠ r • X)
    (zs : z ∈ s) (zl : z ≠ l) : z ∈ off x X Y ∨ z ∈ leaves x Y X := by
  obtain ⟨l1, l2⟩ := mem_leaves.1 hl
  have z1 : ⟪x z, X⟫_ℝ ≠ 0 := fun h => zl (one_perp S.rays S.X0 hs hX zs ls h l1)
  by_cases h : ⟪x z, Y⟫_ℝ = 0
  · exact Or.inr (mem_leaves.2 ⟨h, z1⟩)
  · refine Or.inl (mem_off.2 ⟨⟨z1, hX z zs⟩, h, fun r e => ?_⟩)
    have o := base_perp hs ls zs zl.symm
    rw [e, real_inner_smul_right] at o
    rcases mul_eq_zero.1 o with o | o
    · exact S.rays.ne_zero z (by rw [e, o, zero_smul])
    · exact l2 o

/-- **The base of `A`.**  If `δ = 1`, the third member `A` of the `X, h` basis is an `X`-leaf, its base is one of the `a` bases, and
every ray perpendicular to `A` has weight at least 0. -/
lemma normal_pair (S : Dirs x X Y) (hc : Covered x X Y) (hN : NormalMate x X Y) :
    ∃ A, ∃ p ∈ pairs x X Y, A ∈ p ∧ A ∉ off x X Y ∧ ∀ v, ⟪x A, x v⟫_ℝ = 0 → 0 ≤ weight X Y (x v) := by
  obtain ⟨h, A, hX, hY, AX, Ah⟩ := hN
  have hA : h ≠ A := by rintro rfl; exact S.rays.ne_zero h (inner_self_eq_zero.1 Ah)
  have nAY : ∀ r : ℝ, x A ≠ r • Y := fun r e => by
    rw [e, real_inner_smul_left] at AX
    rcases mul_eq_zero.1 AX with o | o
    · exact S.rays.ne_zero A (by rw [e, o, zero_smul])
    · exact S.C (ip0 o)
  have AY : ⟪x A, Y⟫_ℝ ≠ 0 := fun o => by
    obtain ⟨r, e⟩ := perp_unique S.X0 (S.rays.ne_zero h) S.ne hX hY AX o
    exact S.rays.not_parallel h A hA r e
  have hl : A ∈ leaves x X Y := mem_leaves.2 ⟨AX, AY⟩
  obtain ⟨p, hp, Ap, pX⟩ := hc A hl
  refine ⟨A, p, mem_pairs.2 ⟨hp, A, Ap, hl, fun z hz => ?_⟩, Ap, fun h => (mem_off.1 h).1.1 AX, fun v o => ?_⟩
  · obtain ⟨zA, zp⟩ := Finset.mem_erase.1 hz
    refine (leaf_base S hl hp Ap pX zp zA).resolve_right fun hz => ?_
    obtain ⟨z1, z2⟩ := mem_leaves.1 hz
    have : z = h := uniq S.rays S.Y0 nAY (base_perp hp zp Ap zA) z1 (ip0 Ah) hY
    exact z2 (this ▸ hX)
  · rw [weight_plane S.C S.X0 (S.rays.ne_zero h) (S.rays.ne_zero A) hX hY AX Ah o]
    exact div_nonneg (sq_nonneg _) (mul_nonneg real_inner_self_nonneg real_inner_self_nonneg)

/-- **At most `m` bases of `F` have two singletons, and at most `m - δ` if the `X`-leaves are covered**: "when `δ = 1` the block at `A`
cannot do so at all". -/
theorem card_twoOnes (S : Dirs x X Y) {R : Finset V} {β : V → V} (B : Blocks x X Y R β) :
    (twoOnes x X Y).card ≤ R.card ∧ (Covered x X Y → (twoOnes x X Y).card + delta x X Y ≤ R.card) := by
  have key : ∀ s ∈ twoOnes x X Y, ∃ w, Minus x X Y s w := fun s hs => twoOnes_minus S hs
  choose w hw using key
  let I : Finset V := (twoOnes x X Y).attach.image fun s => β (w s.1 s.2)
  have cI : I.card = (twoOnes x X Y).card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    exact Subtype.ext ((hw s hs).block_unique S B (hw t ht) h)
  have IR : I ⊆ R := fun r hr => by
    obtain ⟨⟨s, hs⟩, -, rfl⟩ := Finset.mem_image.1 hr
    exact B.mem _ (hw s hs).2.1
  refine ⟨cI ▸ Finset.card_le_card IR, fun hc => ?_⟩
  unfold delta
  split_ifs with hN
  · obtain ⟨A, p, hp, Ap, AF, pos⟩ := normal_pair S hc hN
    have hp' : p ∈ paired x X Y := Finset.mem_union_left _ hp
    obtain ⟨pb, c, u, v, e, uv, cX, uF, vF⟩ := paired_form hp'
    have up : u ∈ p := by rw [e]; simp
    have uN : u ∈ off x X Y \ singletons x X Y := Finset.mem_sdiff.2 ⟨uF, paired_not_single S hp' up⟩
    have nI : β u ∉ I := fun h => by
      obtain ⟨⟨s, hs⟩, -, h⟩ := Finset.mem_image.1 h
      have h : β (w s hs) = β u := h
      have m := hw s hs
      have wp : w s hs ∈ p := by
        rcases B.eq_or S m.2.1 uN h with h | ⟨q, hq, h1, h2⟩
        · rw [h]; exact up
        · obtain ⟨b, c, c1, c2, -⟩ := mem_paired.1 hq
          rwa [same_at S uF pb b up h2 (c := _) (c' := c) (by rw [e]; exact Finset.mem_insert_self _ _) c1 cX c2]
      have := pos _ (base_perp pb Ap wp (by rintro rfl; exact AF (Finset.mem_sdiff.1 m.2.1).1))
      rw [m.2.2.1] at this; norm_num at this
    have := Finset.card_le_card (Finset.insert_subset (B.mem u uN) IR)
    rw [Finset.card_insert_of_notMem nI] at this
    omega
  · rw [add_zero, ← cI]; exact Finset.card_le_card IR

/-- The other bases counted: those of `F` with at most one singleton, and the `b` pairs. -/
noncomputable def rest (x : V → E) (X Y : E) : Finset (Finset V) := (triples x X Y \ twoOnes x X Y) ∪ pairs x Y X

lemma triples_pairs_disjoint : Disjoint (triples x X Y) (pairs x Y X) := Finset.disjoint_left.2 fun s h h' => by
  obtain ⟨-, l, a, b, -⟩ := mem_pairs.1 h'
  exact (mem_off.1 ((mem_triples.1 h).2 a)).2.1 (mem_leaves.1 b).1

lemma card_rest : (triples x X Y).card + (pairs x Y X).card = (twoOnes x X Y).card + (rest x X Y).card := by
  rw [rest, Finset.card_union_of_disjoint (triples_pairs_disjoint.mono_left Finset.sdiff_subset)]
  have := Finset.card_sdiff_add_card_eq_card (show twoOnes x X Y ⊆ triples x X Y from Finset.filter_subset _ _)
  omega

/-- **"Every other triple in `F` and every one of the `b` pairs uses two nonsingletons"**, and it is not one of the `a + e` paired bases. -/
lemma rest_two (S : Dirs x X Y) {s : Finset V} (h : s ∈ rest x X Y) : s ∈ bases G ∧ s ∉ paired x X Y ∧ ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧
    u ∈ off x X Y \ singletons x X Y ∧ v ∈ off x X Y \ singletons x X Y := by
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨h, n2⟩ := Finset.mem_sdiff.1 h
    obtain ⟨b, sub⟩ := mem_triples.1 h
    refine ⟨b, fun hp => ?_, ?_⟩
    · obtain ⟨-, c, cs, cX, -⟩ := mem_paired.1 hp
      exact (mem_off.1 (sub cs)).1.1 cX
    · by_contra hn
      push Not at hn
      apply n2
      -- at most one member is no singleton
      have : (s.filter fun u => u ∉ singletons x X Y).card ≤ 1 := Finset.card_le_one.2 fun u hu v hv => by
        rw [Finset.mem_filter] at hu hv
        by_contra ne
        exact hn u hu.1 v hv.1 ne (Finset.mem_sdiff.2 ⟨sub hu.1, hu.2⟩) (Finset.mem_sdiff.2 ⟨sub hv.1, hv.2⟩)
      have c3 := Finset.card_filter_add_card_filter_not (s := s) (fun u => u ∉ singletons x X Y)
      rw [(mem_bases.1 b).2] at c3
      obtain ⟨p, q, hp, hq, pq⟩ := Finset.one_lt_card_iff.1 (show 1 < (s.filter fun u => ¬u ∉ singletons x X Y).card by omega)
      rw [Finset.mem_filter, not_not] at hp hq
      obtain ⟨w, e, -⟩ := CommonMate.mem_pair b hp.1 hq.1 pq
      exact Finset.mem_filter.2 ⟨h, w, p, q, by rw [e]; ext z; simp; tauto, pq, hp.2, hq.2⟩
  · have h1 : s ∈ paired x Y X := Finset.mem_union_left _ h
    obtain ⟨b, c, u, v, e, uv, cY, uF, vF⟩ := paired_form h1
    obtain ⟨-, l, ls, hl, sub⟩ := mem_pairs.1 h
    have N : ∀ w ∈ s, w ∈ off x Y X → w ∈ off x X Y \ singletons x X Y := fun w ws wF => Finset.mem_sdiff.2
      ⟨by rwa [off_symm], by rw [singletons_symm]; exact paired_not_single S.symm h1 ws⟩
    refine ⟨b, fun hp => ?_, u, by rw [e]; simp, v, by rw [e]; simp, uv, N u (by rw [e]; simp) uF, N v (by rw [e]; simp) vF⟩
    obtain ⟨-, d, ds, dX, -⟩ := mem_paired.1 hp
    by_cases dl : d = l
    · subst dl; exact (mem_leaves.1 hl).2 dX
    · exact (mem_off.1 (sub (Finset.mem_erase.2 ⟨dl, ds⟩))).2.1 dX

/-- **"Between any two blocks there is at most one perpendicular pair"**: two right angles between the same two blocks are the same. -/
lemma one_crossing (S : Dirs x X Y) {R : Finset V} {β : V → V} (B : Blocks x X Y R β) {u v u' v' : V} (hu : u ∈ off x X Y \ singletons x X Y)
    (hv : v ∈ off x X Y \ singletons x X Y) (hu' : u' ∈ off x X Y \ singletons x X Y) (hv' : v' ∈ off x X Y \ singletons x X Y)
    (a : (G).Adj u v) (a' : (G).Adj u' v') (n : β u ≠ β v) (e : β u = β u') (e' : β v = β v') : u = u' ∧ v = v' := by
  -- a common end
  have share : ∀ {u v v' : V}, u ∈ off x X Y \ singletons x X Y → v ∈ off x X Y \ singletons x X Y → v' ∈ off x X Y \ singletons x X Y →
      (G).Adj u v → (G).Adj u v' → β v = β v' → v = v' := fun {u v v'} hu hv hv' a a' e => by
    by_contra ne
    obtain h | ⟨p, hp, h1, h2⟩ := B.eq_or S hv hv' e
    · exact ne h
    obtain ⟨b, c, d, f, e, df, cX, dF, fF⟩ := paired_form hp
    have up : u ∈ p := close (CommonMate.sq S.rays) b h1 h2 ne a a'
    have F : ∀ {w}, w ∈ off x X Y \ singletons x X Y → w ∈ p → w ≠ c → w = d ∨ w = f := fun {w} _ hw hc => by
      rw [e] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw; tauto
    have nc : ∀ {w}, w ∈ off x X Y \ singletons x X Y → w ≠ c := fun hw => off_ne (Finset.mem_sdiff.1 hw).1 cX
    have i1 := F hu up (nc hu)
    have i2 := F hv h1 (nc hv)
    have i3 := F hv' h2 (nc hv')
    have := a.ne; have := a'.ne
    rcases i1 with rfl | rfl <;> rcases i2 with rfl | rfl <;> rcases i3 with rfl | rfl <;> simp_all
  by_cases h1 : u = u'
  · subst h1; exact ⟨rfl, share hu hv hv' a a' e'⟩
  by_cases h2 : v = v'
  · subst h2; exact ⟨share hv hu hu' a.symm a'.symm e, rfl⟩
  exfalso
  have adj : ∀ {u u' : V}, u ∈ off x X Y \ singletons x X Y → u' ∈ off x X Y \ singletons x X Y → β u = β u' → u ≠ u' → (G).Adj u u' := fun hu hu' e ne => by
    obtain h | ⟨p, hp, h1, h2⟩ := B.eq_or S hu hu' e
    · exact absurd h ne
    · exact (mem_bases.1 (mem_paired.1 hp).1).1 _ h1 _ h2 ne
  exact CommonMate.sq S.rays u v v' u' (by rintro rfl; exact n e'.symm) (by rintro rfl; exact n e) a (adj hv hv' e' h2) a'.symm (adj hu hu' e h1).symm

/-- **At most `m(m-1)/2` other bases**: "a crossing between blocks can be used in only one basis". -/
theorem card_rest_le (S : Dirs x X Y) {R : Finset V} {β : V → V} (B : Blocks x X Y R β) : (rest x X Y).card ≤ R.card.choose 2 := by
  have key : ∀ s ∈ rest x X Y, ∃ u v, s ∈ bases G ∧ u ∈ s ∧ v ∈ s ∧ (G).Adj u v ∧ u ∈ off x X Y \ singletons x X Y ∧ v ∈ off x X Y \ singletons x X Y ∧
      β u ≠ β v := fun s hs => by
    obtain ⟨b, np, u, us, v, vs, uv, hu, hv⟩ := rest_two S hs
    refine ⟨u, v, b, us, vs, (mem_bases.1 b).1 u us v vs uv, hu, hv, fun e => ?_⟩
    obtain h | ⟨p, hp, h1, h2⟩ := B.eq_or S hu hv e
    · exact uv h
    · exact np (base_eq (CommonMate.sq S.rays) b (mem_paired.1 hp).1 uv us vs h1 h2 ▸ hp)
  choose u v bs us vs uv hu hv n using key
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun s => if h : s ∈ rest x X Y then {β (u s h), β (v s h)} else ∅) (fun s hs => ?_) fun s hs t ht e => ?_
  · have hs : s ∈ rest x X Y := hs
    simp only [dif_pos hs]
    refine Finset.mem_coe.2 (Finset.mem_powersetCard.2 ⟨fun q hq => ?_, Finset.card_pair (n s hs)⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    exacts [B.mem _ (hu s hs), B.mem _ (hv s hs)]
  · have hs : s ∈ rest x X Y := hs
    have ht : t ∈ rest x X Y := ht
    simp only [dif_pos hs, dif_pos ht] at e
    have m1 : β (u s hs) ∈ ({β (u t ht), β (v t ht)} : Finset V) := by rw [← e]; simp
    have m2 : β (v s hs) ∈ ({β (u t ht), β (v t ht)} : Finset V) := by rw [← e]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    have ne := n s hs
    have fin : ∀ {a b : V}, a ∈ t → b ∈ t → u s hs = a → v s hs = b → s = t := fun {a b} ha hb e1 e2 =>
      base_eq (CommonMate.sq S.rays) (bs s hs) (bs t ht) (uv s hs).ne (us s hs) (vs s hs) (e1 ▸ ha) (e2 ▸ hb)
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
    · exact absurd (m1.trans m2.symm) ne
    · obtain ⟨i, j⟩ := one_crossing S B (hu s hs) (hv s hs) (hu t ht) (hv t ht) (uv s hs) (uv t ht) ne m1 m2
      exact fin (us t ht) (vs t ht) i j
    · obtain ⟨i, j⟩ := one_crossing S B (hu s hs) (hv s hs) (hv t ht) (hu t ht) (uv s hs) (uv t ht).symm ne m1 m2
      exact fin (vs t ht) (us t ht) i j
    · exact absurd (m1.trans m2.symm) ne

/-- **The combined count**: `t + b ≤ m + m(m-1)/2`, and `t + b ≤ (m - δ) + m(m-1)/2` if the `X`-leaves are covered.  Only right angles are
used, no uncolourability. -/
theorem count (S : Dirs x X Y) {R : Finset V} {β : V → V} (B : Blocks x X Y R β) :
    (triples x X Y).card + (pairs x Y X).card ≤ R.card + R.card.choose 2 ∧
    (Covered x X Y → (triples x X Y).card + (pairs x Y X).card + delta x X Y ≤ R.card + R.card.choose 2) := by
  have h1 := card_rest (x := x) (X := X) (Y := Y)
  have h2 := card_rest_le S B
  have h3 := card_twoOnes S B
  exact ⟨by have := h3.1; omega, fun hc => by have := h3.2 hc; omega⟩

end OutsideTwoPlanes
