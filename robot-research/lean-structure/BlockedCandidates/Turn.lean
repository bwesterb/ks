import BlockedCandidates.Rebate

/-!
# The turn of a centre (section 5): one blocker, and a mark

`gF F = F + F²/3`.  `gF_le`: `gF (sin² y) ≤ y²`.  `blocker_turn'`: one centre mate beats a winner of the other base with at most `155524 - 60000 gF`.  `mark_turn`: a mark at a centre has at
most the mass `122963 - 40000 gF`, by the hypothesis `MarkTurn`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace BlockedCandidates

open Classical TriangleRules
open NoFourfold (Covered Shared through)
open TakeOver PatternRule FlatBudget SharedOnce
open TwoAverages (Cand)
open Turns (nx nx_norm nx_zero)
open ReflectedRepairs (ex cm mass mass_mono mass_union)
open SixCycles (turn Opp)
open WeightedWinners (Fd cosq One)
open Polygon (Frame)
open Mates (at')

/-- `F + F² / 3`, a lower bound of `arcsin² √F`. -/
noncomputable def gF (F : ℝ) : ℝ := F + F ^ 2 / 3

lemma sin_cube {y : ℝ} (h0 : 0 ≤ y) : Real.sin y + Real.sin y ^ 3 / 6 ≤ y ∨ Real.sin y < 0 := by
  by_cases h : Real.sin y < 0
  · exact Or.inr h
  left
  have m : MonotoneOn (fun y => y - Real.sin y - Real.sin y ^ 3 / 6) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y _ => ?_
    have d : HasDerivAt (fun y => y - Real.sin y - Real.sin y ^ 3 / 6) (1 - Real.cos y - 3 * Real.sin y ^ 2 * Real.cos y / 6) y := by
      have := ((hasDerivAt_id y).sub (Real.hasDerivAt_sin y)).sub (((Real.hasDerivAt_sin y).pow 3).div_const 6)
      exact HasDerivAt.congr_deriv (f := fun y => y - Real.sin y - Real.sin y ^ 3 / 6) this (by push_cast; ring)
    rw [d.deriv]
    have c1 := Real.cos_le_one y
    have c2 := Real.neg_one_le_cos y
    have s := Real.sin_sq_add_cos_sq y
    have : Real.sin y ^ 2 = (1 - Real.cos y) * (1 + Real.cos y) := by linear_combination s
    rw [this]
    have : 1 - Real.cos y - 3 * ((1 - Real.cos y) * (1 + Real.cos y)) * Real.cos y / 6 = (1 - Real.cos y) * (1 - Real.cos y * (1 + Real.cos y) / 2) := by ring
    rw [this]
    exact mul_nonneg (by linarith) (by nlinarith)
  have := m (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h0) h0
  simp only [Real.sin_zero] at this
  linarith

lemma gF_le {y : ℝ} (h : |y| ≤ Real.pi / 2) : gF (Real.sin y ^ 2) ≤ y ^ 2 := by
  have s0 : 0 ≤ Real.sin |y| := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [Real.pi_pos])
  have e : Real.sin y ^ 2 = Real.sin |y| ^ 2 := by
    rcases abs_choice y with h | h <;> rw [h]
    rw [Real.sin_neg, neg_sq]
  have k := (sin_cube (abs_nonneg y)).resolve_right (not_lt.2 s0)
  rw [e, ← sq_abs y]
  set s := Real.sin |y|
  have := pow_le_pow_left₀ (by positivity) k 2
  unfold gF
  nlinarith [pow_nonneg s0 6]

/-- **One blocker**, with `gF`. -/
theorem one_blocker' {a m n b c : E} (h : Frame a m n) (F : Frame a b c) :
    mass (One a m n b 1) ≤ 155524 - 60000 * gF ((1 - 2 * ⟪b, m⟫_ℝ ^ 2) ^ 2) := by
  obtain ⟨d, hd, -, e, le⟩ := TwoWinners.normal h F
  have a0 := SixCycles.A0_le' h
  have g := SixCycles.gg_gt
  have gd : 0.024 * d ^ 2 ≤ TwoWinners.gg * d ^ 2 := mul_le_mul_of_nonneg_right g.le (sq_nonneg d)
  have k := gF_le (y := 2 * d) (by rw [abs_mul, abs_two]; linarith)
  rw [e]; unfold mass
  have : (2 * d) ^ 2 = 4 * d ^ 2 := by ring
  linarith

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

theorem blocker_turn' (hx : Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (c2 : (through T v).card = 2) {s t : Finset V}
    (hs : s ∈ through T v) (ht : t ∈ through T v) (st : s ≠ t) {y : V} (ys : y ∈ s) (yv : y ≠ v) :
    mass (LF x v {t} {y}) ≤ 155524 - 60000 * gF (turn T x v) := by
  obtain ⟨sT, vs⟩ := mem_through.1 hs
  obtain ⟨tT, vt⟩ := mem_through.1 ht
  obtain ⟨w, h1, h2, e⟩ := TakeOver.third (hT s sT) vs ys yv.symm
  obtain ⟨m, n, k1, k2, k3, e'⟩ := TakeOver.others (hT t tT) vt
  have vy : G.Adj v y := (hT s sT).isClique vs ys yv.symm
  have mt' : m ∈ t := by rw [e']; simp
  have nt : n ∈ t := by rw [e']; simp
  have b := one_blocker' (WeightedWinners.frame_of hx k1 k2 k3) (WeightedWinners.frame_of hx vy h1 h2)
  rw [WeightedWinners.cosq_un] at b
  rw [SixCycles.turn_eq hx hT c2 ⟨s, hs, t, ht, st, ys, yv, mt', k1.ne'⟩]
  refine (mass_mono ?_).trans b
  rintro p ⟨⟨r, hr, hw⟩, u, hu, hb⟩
  rw [Finset.mem_singleton] at hr hu; subst hr; subst hu
  have a1 := hw m mt' k1.ne'
  have a2 := hw n nt k2.ne'
  rw [Polygon.share_un, Polygon.share_un] at a1 a2 hb
  exact ⟨a1, a2, by rw [one_pow, one_mul]; exact hb⟩

/-- **The raw cost of a centre of code `11`** with one extra neighbour. -/
lemma raw_one' (hx : Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T) {v : V} {s t : Finset V} (st : s ≠ t) (h : through T v = {s, t})
    (c : cm T s v = 1) (c' : cm T t v = 1) (hm : ex G T v = 1) : mass (Lo G T x v) ≤ 234938 + 2 * (155524 - 60000 * gF (turn T x v)) := by
  change (mt T s v).card = 1 at c
  change (mt T t v).card = 1 at c'
  have hs : s ∈ through T v := by rw [h]; simp
  have ht : t ∈ through T v := by rw [h]; simp
  have c2 : (through T v).card = 2 := by rw [h, Finset.card_pair st]
  have cl : ∀ r ∈ through T v, G.IsNClique 3 r ∧ v ∈ r := fun r hr => ⟨hT r (mem_through.1 hr).1, (mem_through.1 hr).2⟩
  have sub : Lo G T x v ⊆ LF x v (through T v) (ext G T v) ∪ (LF x v {t} (mt T s v) ∪ LF x v {s} (mt T t v)) := by
    rintro p ⟨r, hr, w, u, hu, hb⟩
    have hu' := (counts_mem hT hL hr).1 hu
    have hr' := hr
    rcases Finset.mem_union.1 hu' with g | g
    · exact Or.inl ⟨⟨r, hr, w⟩, u, g, hb⟩
    right
    rw [h, Finset.mem_insert, Finset.mem_singleton] at hr'
    rcases hr' with rfl | rfl
    · rw [h, Finset.erase_insert (by simpa using st), Finset.singleton_biUnion] at g
      exact Or.inr ⟨⟨r, by simp, w⟩, u, g, hb⟩
    · rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using st.symm), Finset.singleton_biUnion] at g
      exact Or.inl ⟨⟨r, by simp, w⟩, u, g, hb⟩
  have e : mass (LF x v (through T v) (ext G T v)) ≤ 234938 := by
    change (ext G T v).card = 1 at hm
    obtain ⟨B, ar, hs'⟩ := lf_around hx cl (U := ext G T v) (fun u hu => (mem_ext.1 hu).1.1)
    have ne : Nonempty (through T v) := ⟨⟨s, hs⟩⟩
    have := (Fintype.card_eq_one_iff_nonempty_unique (α := ext G T v)).1 (by simpa using hm)
    have := this.some
    have := (measureReal_mono (μ := dir) hs').trans (ReflectedRepairs.two_one' ar (by simpa using c2))
    unfold mass; linarith
  have a := SixCycles.lf_sum (x := x) v {t} (mt T s v) fun u hu => blocker_turn' hx hT c2 hs ht st (mem_mt.1 hu).2.1 (mem_mt.1 hu).1
  have b := SixCycles.lf_sum (x := x) v {s} (mt T t v) fun u hu => blocker_turn' hx hT c2 ht hs st.symm (mem_mt.1 hu).2.1 (mem_mt.1 hu).1
  rw [c] at a; rw [c'] at b
  have m := (mass_mono sub).trans ((mass_union _ _).trans (add_le_add le_rfl (mass_union _ _)))
  push_cast at a b; linarith

/-- **A mark**: `v` a centre in `A`, `w` another ray of `A`. -/
lemma mark_turn (hM : MarkTurn) (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hF : Flat T) {A : Finset V} (hA : A ∈ T) {v w : V} (vA : v ∈ A) (wA : w ∈ A)
    (wv : w ≠ v) (sv : Shared T v) : 10 ^ 7 / 2 * dir.real (Al T x v w) ≤ 122963 - 40000 * gF (turn T x v) := by
  obtain ⟨u, u', f, e, D, hD, vD, DA, uD, uv⟩ := al_eq hx hT hF hA wA vA wv sv
  obtain ⟨c, h1, h2, eA⟩ := TakeOver.third (hT A hA) vA wA wv.symm
  have vw : G.Adj v w := (hT A hA).isClique vA wA wv.symm
  have fr : Frame (nx x v) (nx x w) (nx x c) := ReflectedRepairs.frame_of (pos_of hx) vw h1 h2
  obtain ⟨L, h0, l1, l2⟩ := exists_iso (frame_rot fr)
  obtain ⟨s, e1, e2⟩ := second_base fr f
  have cu : ∀ p, Cand (L p) (nx x u) ↔ Cand p (at' (ax 0) (ax 2) s) := fun p => by rw [e1, ← h0, ← l2, ← at_iso, cand_iso]
  have cu' : ∀ p, Cand (L p) (nx x u') ↔ Cand p (at' (ax 0) (ax 2) (s + Real.pi / 2)) := fun p => by
    rcases e2 with e2 | e2 <;> rw [e2] <;> (try rw [cand_neg']) <;> rw [← h0, ← l2, ← at_iso, cand_iso]
  have cz : ∀ p, Cand (L p) (nx x v) ↔ Cand p (ax 1) := fun p => by rw [← l1, cand_iso]
  have cv : ∀ p, Cand (L p) (nx x w) ↔ Cand p (ax 0) := fun p => by rw [← h0, cand_iso]
  have m : dir.real (Al T x v w) = dir.real (Mark s) := by
    rw [e, ← dir_iso L]; congr 1; ext p; simp only [Mark, Set.mem_ofPred_eq, cu, cu', cz, cv]; tauto
  have t : turn T x v = Real.cos (2 * s) ^ 2 := by
    rw [SixCycles.turn_eq (pos_of hx) hT (le_antisymm (hF v) (shared_iff.1 sv)) (y := w) (z := u)
      ⟨A, mem_through.2 ⟨hA, vA⟩, D, mem_through.2 ⟨hD, vD⟩, DA.symm, wA, wv, uD, uv⟩]
    have i : ⟪nx x w, nx x u⟫_ℝ = Real.cos s := by
      rw [e1]; unfold at'
      rw [inner_add_right, inner_smul_right, inner_smul_right, fr.bc, real_inner_self_eq_norm_sq, fr.nb]; ring
    have c : cosq (x w) (x u) = Real.cos s ^ 2 := by
      rw [← i, Turns.nx_inner, div_pow, mul_pow]; rfl
    unfold Fd; rw [c, Real.cos_two_mul]; ring
  rw [m, t]; exact hM s

end BlockedCandidates
