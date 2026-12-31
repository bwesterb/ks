import OutsideTwoPlanes.Geometry

/-! # Section 1 for the family: the types of bases, the singletons, the matchings -/

open scoped InnerProductSpace
open Classical TriangleRules BowTies FifteenActive TwoThreefold

namespace OutsideTwoPlanes

variable {V : Type} [Fintype V] {x : V → E} {X Y : E}

local notation "G" => orthGraph x

set_option linter.unusedSectionVars false

/-- **The assumptions of sections 1 and 2 on the two directions**: different rays; `X` and `Y` neither at a right angle nor on one line. -/
structure Dirs (x : V → E) (X Y : E) : Prop where
  rays : IsRays x
  C : ⟪X, Y⟫_ℝ ≠ 0
  ne : ∀ r : ℝ, Y ≠ r • X

namespace Dirs

lemma X0 (S : Dirs x X Y) : X ≠ 0 := by rintro rfl; exact S.C (by simp)
lemma Y0 (S : Dirs x X Y) : Y ≠ 0 := by rintro rfl; exact S.C (by simp)

lemma symm (S : Dirs x X Y) : Dirs x Y X := ⟨S.rays, fun h => S.C (ip0 h), fun r h => by
  have r0 : r ≠ 0 := by rintro rfl; exact S.X0 (by rw [h, zero_smul])
  exact S.ne r⁻¹ (by rw [h, smul_smul, inv_mul_cancel₀ r0, one_smul])⟩

end Dirs

lemma base_perp {s : Finset V} (hs : s ∈ bases G) {u v : V} (hu : u ∈ s) (hv : v ∈ s) (n : u ≠ v) : ⟪x u, x v⟫_ℝ = 0 :=
  ((mem_bases.1 hs).1 u hu v hv n).2

/-- The common perpendicular is unique: a ray not on the line of `Z` has at most one neighbour perpendicular to `Z`. -/
lemma uniq (hx : IsRays x) {Z : E} (Z0 : Z ≠ 0) {v u w : V} (hv : ∀ r : ℝ, x v ≠ r • Z) (uv : ⟪x u, x v⟫_ℝ = 0) (uZ : ⟪x u, Z⟫_ℝ = 0)
    (wv : ⟪x w, x v⟫_ℝ = 0) (wZ : ⟪x w, Z⟫_ℝ = 0) : u = w := by
  by_contra n
  obtain ⟨r, h⟩ := perp_unique Z0 (hx.ne_zero u) hv uZ uv wZ wv
  exact hx.not_parallel u w n r h

/-- A base without the direction `Z` has at most one ray perpendicular to `Z`. -/
lemma one_perp (hx : IsRays x) {Z : E} (Z0 : Z ≠ 0) {s : Finset V} (hs : s ∈ bases G) (hZ : ∀ w ∈ s, ∀ r : ℝ, x w ≠ r • Z) {u w : V} (hu : u ∈ s)
    (hw : w ∈ s) (uZ : ⟪x u, Z⟫_ℝ = 0) (wZ : ⟪x w, Z⟫_ℝ = 0) : u = w := by
  obtain ⟨c, hc, h1, h2⟩ := third hs u w
  exact uniq hx Z0 (hZ c hc) (base_perp hs hu hc h1.symm) uZ (base_perp hs hw hc h2.symm) wZ

lemma mem_off {v : V} : v ∈ off x X Y ↔ Active x X v ∧ Active x Y v := by simp [off]
lemma mem_leaves {v : V} : v ∈ leaves x X Y ↔ ⟪x v, X⟫_ℝ = 0 ∧ ⟪x v, Y⟫_ℝ ≠ 0 := by simp [leaves]
lemma off_symm : off x X Y = off x Y X := by ext v; simp [mem_off, and_comm]
lemma mem_triples {s : Finset V} : s ∈ triples x X Y ↔ s ∈ bases G ∧ s ⊆ off x X Y := by simp [triples]
lemma mem_pairs {s : Finset V} : s ∈ pairs x X Y ↔ s ∈ bases G ∧ ∃ l ∈ s, l ∈ leaves x X Y ∧ s.erase l ⊆ off x X Y := by simp [pairs]
lemma mem_common {s : Finset V} : s ∈ common x X Y ↔ s ∈ bases G ∧ ∃ h ∈ s, (⟪x h, X⟫_ℝ = 0 ∧ ⟪x h, Y⟫_ℝ = 0) ∧ s.erase h ⊆ off x X Y := by
  simp [common]
lemma mem_singles {s : Finset V} : s ∈ singles x X Y ↔ s ∈ bases G ∧ ∃ l ∈ s, ∃ l' ∈ s, ∃ u ∈ s, l ∈ leaves x X Y ∧ l' ∈ leaves x Y X ∧
    u ∈ off x X Y := by simp [singles]
lemma mem_singletons {u : V} : u ∈ singletons x X Y ↔ u ∈ off x X Y ∧ ∃ s ∈ singles x X Y, u ∈ s := by simp [singletons]

lemma triples_symm : triples x X Y = triples x Y X := by ext s; rw [mem_triples, mem_triples, off_symm]
lemma common_symm : common x X Y = common x Y X := by
  ext s; simp only [mem_common, off_symm (X := X)]
  exact and_congr_right' (exists_congr fun h => and_congr_right' (and_congr_left' and_comm))
lemma singles_symm : singles x X Y = singles x Y X := by
  ext s; simp only [mem_singles, off_symm (X := X)]
  refine and_congr_right' ⟨?_, ?_⟩ <;> rintro ⟨l, a, l', b, u, c, d, e, f⟩ <;> exact ⟨l', b, l, a, u, c, e, d, f⟩
lemma singletons_symm : singletons x X Y = singletons x Y X := by
  ext s; simp only [mem_singletons, off_symm (X := X), singles_symm (X := X)]

/-- Two bases through a ray `u` of `F`, each with a ray perpendicular to `X`, are the same base.  (`u` has at most one neighbour in the plane.) -/
lemma same_at (S : Dirs x X Y) {u c c' : V} {s s' : Finset V} (hu : u ∈ off x X Y) (hs : s ∈ bases G) (hs' : s' ∈ bases G) (us : u ∈ s) (us' : u ∈ s')
    (cs : c ∈ s) (cs' : c' ∈ s') (hc : ⟪x c, X⟫_ℝ = 0) (hc' : ⟪x c', X⟫_ℝ = 0) : s = s' := by
  have hu := (mem_off.1 hu).1
  have n : ∀ {d}, ⟪x d, X⟫_ℝ = 0 → d ≠ u := by rintro d h rfl; exact hu.1 h
  have e := uniq S.rays S.X0 hu.2 (base_perp hs cs us (n hc)) hc (base_perp hs' cs' us' (n hc')) hc'
  subst e
  exact base_eq (CommonMate.sq S.rays) hs hs' (n hc) cs us cs' us'

/-- The `a + e` bases with two rays of `F` and a ray perpendicular to `X`. -/
noncomputable def paired (x : V → E) (X Y : E) : Finset (Finset V) := pairs x X Y ∪ common x X Y

lemma mem_paired {s : Finset V} : s ∈ paired x X Y ↔ s ∈ bases G ∧ ∃ c ∈ s, ⟪x c, X⟫_ℝ = 0 ∧ s.erase c ⊆ off x X Y := by
  rw [paired, Finset.mem_union, mem_pairs, mem_common, ← and_or_left]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro (⟨l, a, b, c⟩ | ⟨l, a, b, c⟩)
    exacts [⟨l, a, (mem_leaves.1 b).1, c⟩, ⟨l, a, b.1, c⟩]
  · rintro ⟨l, a, b, c⟩
    by_cases h : ⟪x l, Y⟫_ℝ = 0
    exacts [Or.inr ⟨l, a, ⟨b, h⟩, c⟩, Or.inl ⟨l, a, mem_leaves.2 ⟨b, h⟩, c⟩]

lemma off_ne {u c : V} (hu : u ∈ off x X Y) (hc : ⟪x c, X⟫_ℝ = 0) : u ≠ c := by rintro rfl; exact (mem_off.1 hu).1.1 hc
lemma off_ne' {u c : V} (hu : u ∈ off x X Y) (hc : ⟪x c, Y⟫_ℝ = 0) : u ≠ c := by rintro rfl; exact (mem_off.1 hu).2.1 hc

lemma card_paired : (paired x X Y).card = (pairs x X Y).card + (common x X Y).card := by
  refine Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun s h h' => ?_)
  obtain ⟨-, l, a, b, c⟩ := mem_pairs.1 h
  obtain ⟨-, m, a', b', c'⟩ := mem_common.1 h'
  by_cases e : m = l
  · subst e; exact (mem_leaves.1 b).2 b'.2
  · exact (mem_off.1 (c (Finset.mem_erase.2 ⟨e, a'⟩))).1.1 b'.1

/-- A paired base is `{c, u, v}` with `u`, `v` in `F` and `c` perpendicular to `X`. -/
lemma paired_form {s : Finset V} (h : s ∈ paired x X Y) : s ∈ bases G ∧ ∃ c u v, s = {c, u, v} ∧ u ≠ v ∧ ⟪x c, X⟫_ℝ = 0 ∧ u ∈ off x X Y ∧ v ∈ off x X Y := by
  obtain ⟨hs, c, a, b, d⟩ := mem_paired.1 h
  obtain ⟨u, v, uv, e⟩ := Finset.card_eq_two.1 (show (s.erase c).card = 2 by rw [Finset.card_erase_of_mem a, (mem_bases.1 hs).2])
  exact ⟨hs, c, u, v, by rw [← Finset.insert_erase a, e], uv, b, d (by rw [e]; simp), d (by rw [e]; simp)⟩

/-- A single base is `{l, l', u}`. -/
lemma single_form {s : Finset V} (h : s ∈ singles x X Y) : s ∈ bases G ∧ ∃ l l' u, s = {l, l', u} ∧ l ≠ l' ∧ l ∈ leaves x X Y ∧ l' ∈ leaves x Y X ∧
    u ∈ off x X Y := by
  obtain ⟨hs, l, a, l', b, u, c, d, e, f⟩ := mem_singles.1 h
  have n1 : l ≠ l' := by rintro rfl; exact (mem_leaves.1 d).2 (mem_leaves.1 e).1
  have n2 := off_ne f (mem_leaves.1 d).1
  have n3 := off_ne' f (mem_leaves.1 e).1
  refine ⟨hs, l, l', u, (Finset.eq_of_subset_of_card_le ?_ ?_).symm, n1, d, e, f⟩
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · rw [(mem_bases.1 hs).2, Finset.card_eq_three.2 ⟨l, l', u, n1, n2.symm, n3.symm, rfl⟩]

/-- **The pairs avoid all singletons.** -/
lemma paired_not_single (S : Dirs x X Y) {s : Finset V} (h : s ∈ paired x X Y) {u : V} (us : u ∈ s) : u ∉ singletons x X Y := by
  intro hu
  obtain ⟨uF, s', hs', us'⟩ := mem_singletons.1 hu
  obtain ⟨b, l, l', q, e, n, hl, hl', hq⟩ := single_form hs'
  obtain ⟨hs, c, cs, cX, sub⟩ := mem_paired.1 h
  have := same_at S uF hs b us us' cs (by rw [e]; simp) cX (mem_leaves.1 hl).1
  have l's : l' ∈ s := by rw [this, e]; simp
  have ls : l ∈ s := by rw [this, e]; simp
  by_cases q1 : l' = c
  · exact off_ne (sub (Finset.mem_erase.2 ⟨fun q2 => n (q2.trans q1.symm), ls⟩)) (mem_leaves.1 hl).1 rfl
  · exact off_ne' (sub (Finset.mem_erase.2 ⟨q1, l's⟩)) (mem_leaves.1 hl').1 rfl

/-- **"These `s` rays are distinct."** -/
theorem card_singletons (S : Dirs x X Y) : (singletons x X Y).card = (singles x X Y).card := by
  symm
  have key : ∀ s ∈ singles x X Y, ∃ u ∈ s, u ∈ singletons x X Y ∧ ∀ w ∈ s, w ∈ off x X Y → w = u := fun s hs => by
    obtain ⟨b, l, l', q, e, n, hl, hl', hq⟩ := single_form hs
    refine ⟨q, by rw [e]; simp, mem_singletons.2 ⟨hq, s, hs, by rw [e]; simp⟩, fun w hw wF => ?_⟩
    rw [e] at hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    exacts [absurd rfl (off_ne wF (mem_leaves.1 hl).1), absurd rfl (off_ne' wF (mem_leaves.1 hl').1), rfl]
  choose f f1 f2 f3 using key
  refine Finset.card_bij f f2 (fun s hs s' hs' e => ?_) fun u hu => ?_
  · obtain ⟨b, l, l', q, e1, n, hl, hl', hq⟩ := single_form hs
    obtain ⟨b', m, m', q', e1', n', hm, hm', hq'⟩ := single_form hs'
    exact same_at S (mem_singletons.1 (f2 s hs)).1 b b' (f1 s hs) (by rw [e]; exact f1 s' hs') (c := l) (c' := m) (by rw [e1]; simp)
      (by rw [e1']; simp) (mem_leaves.1 hl).1 (mem_leaves.1 hm).1
  · obtain ⟨uF, s, hs, us⟩ := mem_singletons.1 hu
    exact ⟨s, hs, (f3 s hs u us uF).symm⟩

/-! ### The weights in the family -/

lemma weight_base (S : Dirs x X Y) {a b c : V} (h : ({a, b, c} : Finset V) ∈ bases G) : weight X Y (x a) + weight X Y (x b) + weight X Y (x c) = 1 := by
  obtain ⟨h1, h2, h3⟩ := CommonMate.triad h
  exact weight_sum S.C (S.rays.ne_zero _) (S.rays.ne_zero _) (S.rays.ne_zero _) h1.2 h2.2 h3.2

/-- **Each singleton has weight one.** -/
theorem weight_singleton (S : Dirs x X Y) {u : V} (h : u ∈ singletons x X Y) : weight X Y (x u) = 1 := by
  obtain ⟨uF, s, hs, us⟩ := mem_singletons.1 h
  obtain ⟨b, l, l', q, rfl, n, hl, hl', hq⟩ := single_form hs
  have := weight_base S b
  rw [weight_zero (Or.inl (mem_leaves.1 hl).1), weight_zero (Or.inr (mem_leaves.1 hl').1)] at this
  simp only [Finset.mem_insert, Finset.mem_singleton] at us
  rcases us with rfl | rfl | rfl
  exacts [absurd rfl (off_ne uF (mem_leaves.1 hl).1), absurd rfl (off_ne' uF (mem_leaves.1 hl').1), by linarith]

/-- **Each pair has weight sum one.** -/
theorem weight_paired (S : Dirs x X Y) {s : Finset V} (h : s ∈ paired x X Y) {u v : V} (us : u ∈ s) (vs : v ∈ s) (uv : u ≠ v) (uF : u ∈ off x X Y)
    (vF : v ∈ off x X Y) : weight X Y (x u) + weight X Y (x v) = 1 := by
  obtain ⟨hs, c, cs, cX, -⟩ := mem_paired.1 h
  have e : s = {c, u, v} := by
    refine (Finset.eq_of_subset_of_card_le (fun q hq => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    · rw [(mem_bases.1 hs).2, Finset.card_eq_three.2 ⟨c, u, v, (off_ne uF cX).symm, (off_ne vF cX).symm, uv, rfl⟩]
  have := weight_base S (e ▸ hs)
  rwa [weight_zero (Or.inl cX), zero_add] at this

/-- **No ray is perpendicular to three rays of weight one** (in particular to three singletons).  The ray `v` may be any ray of the family. -/
theorem no_three (S : Dirs x X Y) {v p q r : V} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) (vp : ⟪x v, x p⟫_ℝ = 0) (vq : ⟪x v, x q⟫_ℝ = 0)
    (vr : ⟪x v, x r⟫_ℝ = 0) (wp : weight X Y (x p) = 1) (wq : weight X Y (x q) = 1) (wr : weight X Y (x r) = 1) : False :=
  no_three_ones S.C (S.rays.ne_zero v) (S.rays.ne_zero p) (S.rays.ne_zero q) (S.rays.ne_zero r) (S.rays.not_parallel p q pq) (S.rays.not_parallel p r pr)
    (S.rays.not_parallel q r qr) vp vq vr wp wq wr

/-- The same as a count: **at most two singletons are perpendicular to a given ray.** -/
theorem singletons_at (S : Dirs x X Y) (v : V) : ((singletons x X Y).filter fun u => ⟪x v, x u⟫_ℝ = 0).card ≤ 2 := by
  by_contra h
  obtain ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
  rw [Finset.mem_filter] at hp hq hr
  exact no_three S pq pr qr hp.2 hq.2 hr.2 (weight_singleton S hp.1) (weight_singleton S hq.1) (weight_singleton S hr.1)

end OutsideTwoPlanes
