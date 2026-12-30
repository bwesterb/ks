import NoFourfold.Numbers
import NoFourfold.Count
import BowTies.Space

/-!
# No ray in four of eleven bases on at least 29 rays

`charge`: the bounds of all rays, split into `v`, the other shared ray `x`, the leaves and the rays
outside the star, sum to at least 1.  The counts of `Count.lean` make every case less than 1.
-/

open scoped InnerProductSpace

namespace NoFourfold

open Classical TriangleRules
open TakeOver PatternRule StarBases

/-- **No ring of four right angles** among different rays of space. -/
theorem noSquare {V : Type} {x : V → E} (hx : BowTies.IsRays x) : NoSquare (orthGraph x) := by
  intro a b c d ab bc cd da
  by_contra h
  push Not at h
  obtain ⟨r, hr⟩ := BowTies.perp_unique (b := x b) (d := x d) (a := x a) (c := x c)
    (hx.ne_zero b) (hx.ne_zero a) (hx.not_parallel b d h.2) ab.2 (by rw [real_inner_comm]; exact da.2)
    (by rw [real_inner_comm]; exact bc.2) cd.2
  exact hx.not_parallel a c h.1 r hr

lemma position {V : Type} {x : V → E} (hx : BowTies.IsRays x) : TakeOver.Position (orthGraph x) x :=
  ⟨hx.ne_zero, fun _ _ h => h.2⟩

section
variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- The loss of a set of rays that are not shared, in terms of their number and of their extra
pairs: the two affine bounds. -/
lemma private_sum (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {Q : Finset V}
    (hQ : ∀ w ∈ Q, Covered T w ∧ ¬Shared T w) :
    ∑ w ∈ Q, dir.real (Event G T x w) ≤ 0.015567 * (e G T Q (T.biUnion id) : ℝ) ∧
    ∑ w ∈ Q, dir.real (Event G T x w) ≤ 0.02588 * Q.card + 0.002628 * (e G T Q (T.biUnion id) : ℝ) := by
  have h : ∀ w ∈ Q, dir.real (Event G T x w) ≤ 0.015567 * (e G T {w} (T.biUnion id) : ℝ) ∧
      dir.real (Event G T x w) ≤ 0.02588 + 0.002628 * (e G T {w} (T.biUnion id) : ℝ) := by
    intro w hw
    have b := (bounds x G T hx hT w (hQ w hw).1).2.2 (hQ w hw).2
    obtain ⟨p1, p2⟩ := private_bound (beaters G T w)
    have : (beaters G T w : ℝ) ≤ e G T {w} (T.biUnion id) := by
      exact_mod_cast beaters_private (hQ w hw).2
    constructor <;> linarith
  have s : (e G T Q (T.biUnion id) : ℝ) = ∑ w ∈ Q, (e G T {w} (T.biUnion id) : ℝ) := by
    rw [← Nat.cast_sum]; congr 1
  constructor
  · refine (Finset.sum_le_sum fun w hw => (h w hw).1).trans (le_of_eq ?_)
    rw [s, Finset.mul_sum]
  · refine (Finset.sum_le_sum fun w hw => (h w hw).2).trans (le_of_eq ?_)
    rw [s, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The loss of any ray: the two affine bounds. -/
lemma shared_loss (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {w : V}
    (hw : Covered T w) {k m : ℕ} (hk : (through T w).card = k) (hm : beaters G T w ≤ m) :
    dir.real (Event G T x w) ≤ 0.02731 * k + 0.00241 * m ∧
    dir.real (Event G T x w) ≤ 0.00488 * k + 0.0213 * m := by
  have hπ := Real.pi_pos
  have b := (bounds x G T hx hT w hw).2.1
  have b1 := b (Real.pi / 10) (by positivity) (by linarith)
  have b2 := b (Real.pi / 5) (by positivity) (by linarith)
  rw [hk] at b1 b2
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have m0 : (0:ℝ) ≤ beaters G T w := Nat.cast_nonneg _
  have hm' : (beaters G T w : ℝ) ≤ m := by exact_mod_cast hm
  have a1 := mul_le_mul_of_nonneg_left loss_ten.1 k0
  have a2 := mul_le_mul_of_nonneg_left loss_ten.2 m0
  have a3 := mul_le_mul_of_nonneg_left loss_five.1 k0
  have a4 := mul_le_mul_of_nonneg_left loss_five.2 m0
  constructor <;> linarith

/-- The shares of `v`, of the leaves that lie in no base outside the star, and of the rays outside. -/
lemma three_parts (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
    (hG : GraphUncolourable G T) (v : V) :
    1 ≤ dir.real (Event G T x v) + ∑ w ∈ leaves T v \ out T v, dir.real (Event G T x w) +
      ∑ w ∈ out T v, dir.real (Event G T x w) := by
  have h1 := shares_ge_one dir dir_ac hx (T := T) (fun t ht =>
    ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), fun v hv w hw hvw =>
      (hT t ht).isClique hv hw hvw⟩) hG
  have u : ∀ P Q : Finset V, ∑ w ∈ P ∪ Q, dir.real (Event G T x w) ≤
      ∑ w ∈ P, dir.real (Event G T x w) + ∑ w ∈ Q, dir.real (Event G T x w) := fun P Q => by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => MeasureTheory.measureReal_nonneg)
  have h2 : Finset.univ.filter (Covered T) ⊆ {v} ∪ (leaves T v \ out T v) ∪ out T v :=
    fun w hw => cover (mem_union_iff.2 (Finset.mem_filter.1 hw).2)
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg h2
    (f := fun w => dir.real (Event G T x w)) fun _ _ _ => MeasureTheory.measureReal_nonneg
  have h4 := u ({v} ∪ (leaves T v \ out T v)) (out T v)
  have h5 := u {v} (leaves T v \ out T v)
  rw [Finset.sum_singleton] at h5
  linarith

/-- **The theorem for a graph and its position**: `G` may be any graph without a ring of four whose
joined vertices are orthogonal; right angles that are not in `G` need not be known. -/
theorem no_fourfold_graph (hx : TakeOver.Position G x) (hN : NoSquare G) (h11 : T.card = 11)
    (hT : ∀ t ∈ T, G.IsNClique 3 t) (h29 : 29 ≤ (T.biUnion id).card) (hG : GraphUncolourable G T)
    (v : V) : (through T v).card ≤ 3 := by
  by_contra hv
  push Not at hv
  have hv4 : 4 ≤ (through T v).card := hv
  have cv : Covered T v := by
    obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (through T v).card)
    exact ⟨t, mem_through.1 ht⟩
  have parts := three_parts hx hT hG v
  have split := card_split (T := T) v
  rw [h11] at split
  -- the counts
  have c1 := star_out hN hT cv
  have c2 := out_out hN hT v
  have c3 := out_all (G := G) (T := T) v
  have c4 := star_all hN hT cv (P := leaves T v \ out T v) fun a ha => Or.inr (Finset.mem_sdiff.1 ha).1
  have c5 := star_all hN hT cv (P := {v}) fun a ha => Or.inl (Finset.mem_singleton.1 ha)
  have covl : ∀ w ∈ leaves T v \ out T v, Covered T w ∧ w ≠ v := fun w hw => by
    obtain ⟨h1, t, ht, -, h2⟩ := mem_leaves.1 (Finset.mem_sdiff.1 hw).1
    exact ⟨⟨t, ht, h2⟩, h1⟩
  have covo : ∀ w ∈ out T v, Covered T w ∧ w ≠ v := fun w hw => by
    obtain ⟨t, ht, h1, h2⟩ := mem_out.1 hw
    exact ⟨⟨t, ht, h2⟩, fun h => h1 (h ▸ h2)⟩
  have offd : ((away T v ×ˢ away T v).filter fun q => Disjoint q.1 q.2) ⊆ (away T v).offDiag := by
    intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
    obtain ⟨h3, h4⟩ := Finset.mem_product.1 h1
    refine Finset.mem_offDiag.2 ⟨h3, h4, fun h => ?_⟩
    rw [h, disjoint_self] at h2
    have := (hT _ (mem_away.1 h4).1).card_eq
    rw [h2] at this; simp at this
  rcases shapes hT h11 h29 hv4 with ⟨k5, only⟩ | ⟨k4, y, yv, y2, only⟩
  · -- only `v` is shared
    obtain ⟨l1, l2⟩ := private_sum hx hT (Q := leaves T v \ out T v)
      fun w hw => ⟨(covl w hw).1, fun h => (covl w hw).2 (only w h)⟩
    obtain ⟨o1, o2⟩ := private_sum hx hT (Q := out T v)
      fun w hw => ⟨(covo w hw).1, fun h => (covo w hw).2 (only w h)⟩
    have bv : beaters G T v ≤ e G T {v} (out T v) := by
      have : beaters G T v ≤ e G T {v} (T.biUnion id) := by
        unfold beaters e
        rw [Finset.sum_singleton, ← Finset.card_filter]
        refine Finset.card_le_card fun u hu => ?_
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
        exact Finset.mem_filter.2 ⟨mem_union_iff.2 h2, h1,
          h3.resolve_right fun h' => h1.ne' (only u h'.2)⟩
      exact this.trans c5
    obtain ⟨v1, v2⟩ := shared_loss hx hT cv rfl bv
    have n1 : (leaves T v \ out T v).card ≤ 2 * (through T v).card := by
      have h1 : leaves T v ⊆ (through T v).biUnion fun s => s.erase v := by
        intro w hw
        obtain ⟨wv, t, ht, vt, wt⟩ := mem_leaves.1 hw
        exact Finset.mem_biUnion.2 ⟨t, mem_through.2 ⟨ht, vt⟩, Finset.mem_erase.2 ⟨wv, wt⟩⟩
      refine (Finset.card_le_card (Finset.sdiff_subset.trans h1)).trans
        ((Finset.card_biUnion_le_card_mul _ _ 2 fun s hs => ?_).trans (by omega))
      rw [Finset.card_erase_of_mem (mem_through.1 hs).2, (hT s (mem_through.1 hs).1).card_eq]
    have n2 : (out T v).card ≤ 3 * (away T v).card :=
      (Finset.card_biUnion_le_card_mul _ _ 3 fun s hs => (hT s (mem_away.1 hs).1).card_eq.le).trans
        (by omega)
    have q1 := Finset.card_le_card offd
    rw [Finset.offDiag_card] at q1
    have q2 := free_card_le (T := T) v
    have mono := e_mono_left (G := G) (T := T) (Q := out T v)
      (Finset.sdiff_subset : leaves T v \ out T v ⊆ leaves T v)
    generalize e G T {v} (out T v) = m at *
    generalize e G T (leaves T v) (out T v) = D at *
    generalize e G T (leaves T v \ out T v) (out T v) = D' at *
    generalize e G T (leaves T v \ out T v) (T.biUnion id) = DL at *
    generalize e G T (out T v) (T.biUnion id) = DR at *
    generalize e G T (out T v) (out T v) = q at *
    generalize (through T v).card = k at *
    generalize (away T v).card = l at *
    have dl : DL + 3 * m ≤ 3 * l := by omega
    have dr : DR ≤ m + D' + q := c3
    have dl' : D' + 3 * m ≤ 3 * l := by omega
    have n1' : ((leaves T v \ out T v).card : ℝ) ≤ 2 * k := by exact_mod_cast n1
    have n2' : ((out T v).card : ℝ) ≤ 3 * l := by exact_mod_cast n2
    have dl2 : (DL : ℝ) + 3 * m ≤ 3 * l := by exact_mod_cast dl
    have dl3 : (D' : ℝ) + 3 * m ≤ 3 * l := by exact_mod_cast dl'
    have dr2 : (DR : ℝ) ≤ m + D' + q := by exact_mod_cast dr
    have hm : m ≤ 7 := by omega
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (k = 4 ∧ l = 7) ∨ (k = 5 ∧ l = 6) := by omega
    · have q3 : (q : ℝ) ≤ 42 := by exact_mod_cast (by omega : q ≤ 42)
      interval_cases m <;> push_cast at * <;> linarith
    · have q3 : (q : ℝ) ≤ 30 := by exact_mod_cast (by omega : q ≤ 30)
      interval_cases m <;> push_cast at * <;> linarith
  · -- one more shared ray `y`
    have l7 : (away T v).card = 7 := by omega
    have cy : Covered T y := by
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < (through T y).card)
      exact ⟨t, mem_through.1 ht⟩
    set α := ((through T v).filter fun s => y ∈ s).card with hα
    set β := ((away T v).filter fun s => y ∈ s).card with hβ
    have αβ : α + β = 2 := by
      rw [← y2, hα, hβ, ← Finset.card_union_of_disjoint]
      · congr 1; ext t
        simp only [Finset.mem_union, Finset.mem_filter, mem_through, mem_away]; tauto
      · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
        exact (mem_away.1 (Finset.mem_filter.1 h2).1).2 (mem_through.1 (Finset.mem_filter.1 h1).1).2
    have α1 : α ≤ 1 := Finset.card_le_one.2 fun s hs t ht => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 ht
      exact two_common hN hT (mem_through.1 h1).1 (mem_through.1 h3).1 yv.symm (mem_through.1 h1).2 h2
        (mem_through.1 h3).2 h4
    have yo : y ∈ out T v := by
      obtain ⟨t, ht⟩ := Finset.card_pos.1 (by omega : 0 < β)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
      exact mem_out.2 ⟨t, (mem_away.1 h1).1, (mem_away.1 h1).2, h2⟩
    obtain ⟨l1, l2⟩ := private_sum hx hT (Q := leaves T v \ out T v)
      fun w hw => ⟨(covl w hw).1, fun h => (only w h).elim (covl w hw).2
        fun h => (Finset.mem_sdiff.1 hw).2 (h ▸ yo)⟩
    obtain ⟨o1, o2⟩ := private_sum hx hT (Q := (out T v).erase y)
      fun w hw => ⟨(covo w (Finset.mem_of_mem_erase hw)).1, fun h => (only w h).elim
        (covo w (Finset.mem_of_mem_erase hw)).2 (Finset.ne_of_mem_erase hw)⟩
    have joint : (if ∃ t ∈ T, v ∈ t ∧ y ∈ t then 1 else 0) ≤ α := by
      split_ifs with h
      · obtain ⟨t, ht, h1, h2⟩ := h
        exact Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨mem_through.2 ⟨ht, h1⟩, h2⟩⟩
      · exact Nat.zero_le _
    have joint' : (if ∃ t ∈ T, y ∈ t ∧ v ∈ t then 1 else 0) ≤ α := by
      refine le_trans (le_of_eq ?_) joint
      congr 1; simp only [and_comm]
    have bv : beaters G T v ≤ e G T {v} (out T v) + α :=
      (beaters_shared only).trans (Nat.add_le_add c5 joint)
    have by' : beaters G T y ≤ e G T {y} (T.biUnion id) + α :=
      (beaters_shared fun u hu => (only u hu).symm).trans (Nat.add_le_add_left joint' _)
    obtain ⟨v1, v2⟩ := shared_loss hx hT cv k4 bv
    obtain ⟨y1, y2'⟩ := shared_loss hx hT cy y2 by'
    have n1 : (leaves T v \ out T v).card + α ≤ 8 := by
      have h1 : leaves T v \ out T v ⊆ (leaves T v).erase y := fun w hw => by
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
        exact Finset.mem_erase.2 ⟨fun h => h2 (h ▸ yo), h1⟩
      have h2 := Finset.card_le_card h1
      have h3 := card_leaves hT v y yv
      omega
    have n2 : ((out T v).erase y).card + β ≤ 21 := by
      have := card_out hT v y
      omega
    have so := Finset.add_sum_erase _ (fun w => dir.real (Event G T x w)) yo
    have se : e G T {y} (T.biUnion id) + e G T ((out T v).erase y) (T.biUnion id) =
        e G T (out T v) (T.biUnion id) := by
      unfold e
      rw [Finset.sum_singleton]
      exact Finset.add_sum_erase _ (fun a => ∑ b ∈ T.biUnion id, if Extra G T a b then 1 else 0) yo
    have q1 := Finset.card_le_card offd
    rw [Finset.offDiag_card, l7] at q1
    beta_reduce at so
    rw [← so] at parts
    have mono := e_mono_left (G := G) (T := T) (Q := out T v)
      (Finset.sdiff_subset : leaves T v \ out T v ⊆ leaves T v)
    obtain ⟨hα0, hβ2⟩ | ⟨hα1, hβ1⟩ : (α = 0 ∧ β = 2) ∨ (α = 1 ∧ β = 1) := by omega
    · -- `y` lies in two bases outside the star: these two are not disjoint
      obtain ⟨r, s, hrs, hrs'⟩ := Finset.card_eq_two.1 hβ2
      have hr : r ∈ away T v ∧ y ∈ r :=
        Finset.mem_filter.1 (show r ∈ (away T v).filter fun s => y ∈ s by rw [hrs']; simp)
      have hs : s ∈ away T v ∧ y ∈ s :=
        Finset.mem_filter.1 (show s ∈ (away T v).filter fun s => y ∈ s by rw [hrs']; simp)
      have nd : ¬Disjoint r s := Finset.not_disjoint_iff.2 ⟨y, hr.2, hs.2⟩
      have q2 : ((away T v ×ˢ away T v).filter fun q => Disjoint q.1 q.2) ⊆
          (((away T v).offDiag).erase (r, s)).erase (s, r) := by
        intro q hq
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, offd hq⟩⟩
        · rintro rfl; exact nd (Finset.mem_filter.1 hq).2.symm
        · rintro rfl; exact nd (Finset.mem_filter.1 hq).2
      have q3 := Finset.card_le_card q2
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by simp [Prod.ext_iff, hrs.symm],
          Finset.mem_offDiag.2 ⟨hs.1, hr.1, hrs.symm⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_offDiag.2 ⟨hr.1, hs.1, hrs⟩), Finset.offDiag_card,
        l7] at q3
      have q4 := free_card_le (T := T) v
      clear hrs'
      clear_value α β
      subst hα0 hβ2
      generalize e G T {v} (out T v) = m at *
      generalize e G T {y} (T.biUnion id) = t at *
      generalize e G T (leaves T v) (out T v) = D at *
      generalize e G T (leaves T v \ out T v) (out T v) = D' at *
      generalize e G T (leaves T v \ out T v) (T.biUnion id) = DL at *
      generalize e G T ((out T v).erase y) (T.biUnion id) = DR at *
      generalize e G T (out T v) (T.biUnion id) = DO at *
      generalize e G T (out T v) (out T v) = q at *
      have dl : DL + 3 * m ≤ 21 := by omega
      have dr : DR + t + 2 * m ≤ 61 := by omega
      have n1' : ((leaves T v \ out T v).card : ℝ) ≤ 8 := by exact_mod_cast n1
      have n2' : (((out T v).erase y).card : ℝ) ≤ 19 := by
        exact_mod_cast (by omega : ((out T v).erase y).card ≤ 19)
      have dl2 : (DL : ℝ) + 3 * m ≤ 21 := by exact_mod_cast dl
      have dr2 : (DR : ℝ) + t + 2 * m ≤ 61 := by exact_mod_cast dr
      have hm : m ≤ 7 := by omega
      interval_cases m <;> push_cast at * <;> linarith
    · -- `y` is a leaf of `v` and lies in one base `z` outside the star
      obtain ⟨z, hz⟩ := Finset.card_pos.1 (by omega : 0 < β)
      obtain ⟨hz, yz⟩ := Finset.mem_filter.1 hz
      obtain ⟨s, hs⟩ := Finset.card_pos.1 (by omega : 0 < α)
      obtain ⟨hs, ys⟩ := Finset.mem_filter.1 hs
      have yl : y ∈ leaves T v :=
        mem_leaves.2 ⟨yv, s, (mem_through.1 hs).1, (mem_through.1 hs).2, ys⟩
      have q4 : (free T v).card ≤ 6 := by
        have : free T v ⊆ (away T v).erase z :=
          fun o ho => by
            obtain ⟨h1, h2⟩ := mem_free.1 ho
            refine Finset.mem_erase.2 ⟨?_, h1⟩
            rintro rfl
            exact Finset.disjoint_left.1 (h2 s hs) ys yz
        have := Finset.card_le_card this
        rw [Finset.card_erase_of_mem hz, l7] at this
        exact this
      have c6 := star_all hN hT cv (P := {y}) fun a ha => Or.inr (Finset.mem_singleton.1 ha ▸ yl)
      have sl : e G T {y} (out T v) + e G T (leaves T v \ out T v) (out T v) ≤
          e G T (leaves T v) (out T v) := by
        have h1 := Finset.add_sum_erase _
          (fun a => ∑ b ∈ out T v, if Extra G T a b then 1 else 0) yl
        have h2 : leaves T v \ out T v ⊆ (leaves T v).erase y := fun w hw => by
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hw
          exact Finset.mem_erase.2 ⟨fun h => h2 (h ▸ yo), h1⟩
        have h3 := e_mono_left (G := G) (T := T) (Q := out T v) h2
        unfold e at h3 ⊢
        rw [Finset.sum_singleton]
        beta_reduce at h1
        omega
      clear_value α β
      subst hα1 hβ1
      generalize e G T {v} (out T v) = m at *
      generalize e G T {y} (T.biUnion id) = t at *
      generalize e G T {y} (out T v) = t' at *
      generalize e G T (leaves T v) (out T v) = D at *
      generalize e G T (leaves T v \ out T v) (out T v) = D' at *
      generalize e G T (leaves T v \ out T v) (T.biUnion id) = DL at *
      generalize e G T ((out T v).erase y) (T.biUnion id) = DR at *
      generalize e G T (out T v) (T.biUnion id) = DO at *
      generalize e G T (out T v) (out T v) = q at *
      have dl : DL + t + 3 * m ≤ 18 := by omega
      have dr : DR + 2 * t + 2 * m ≤ 60 := by omega
      have n1' : ((leaves T v \ out T v).card : ℝ) ≤ 7 := by
        exact_mod_cast (by omega : (leaves T v \ out T v).card ≤ 7)
      have n2' : (((out T v).erase y).card : ℝ) ≤ 20 := by
        exact_mod_cast (by omega : ((out T v).erase y).card ≤ 20)
      have dl2 : (DL : ℝ) + t + 3 * m ≤ 18 := by exact_mod_cast dl
      have dr2 : (DR : ℝ) + 2 * t + 2 * m ≤ 60 := by exact_mod_cast dr
      have hm : m ≤ 6 := by omega
      interval_cases m <;> push_cast at * <;> linarith

end

/-- **Eleven bases on at least 29 rays: no ray in four or more of them** (math-model 019). -/
theorem no_fourfold : NoFourfoldTheorem := fun _ _ hx h11 hT h29 hG v =>
  no_fourfold_graph (position hx) (noSquare hx) h11 hT h29 hG v

end NoFourfold
