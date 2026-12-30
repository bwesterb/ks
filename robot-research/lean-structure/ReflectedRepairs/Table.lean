import ReflectedRepairs.Pay
import EndpointCaps.Three

/-!
# The table of 046 for the centres

`table`: the raw event of a centre costs at most `U`.  The constants of the first part are those of `FlatBudget` and
`EndpointCaps` (011, 013, 029b) with their last digits sharpened to the ones used in 046; `loss_mate'`, `ls_mate'`,
`lf_mate'` repeat proofs of `EndpointCaps/Three.lean`, with `545985` for `545992`.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace ReflectedRepairs

open Classical TriangleRules
open StarBases PatternRule Polygon Mates SharedWinner TakeOver FlatBudget
open EndpointCaps (arcs)
open NoFourfold (Covered Shared through Extra)

section Two
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] {a : E} {B : ι → E × E} {U : κ → E}

theorem two_one' [Unique κ] (h : Around a B U) (hi : Fintype.card ι = 2) :
    dir.real (LS a B U) ≤ 234938 / 10 ^ 7 := by
  have := ls_one h q6.1 q6.2
  have n := num_six
  have := Real.pi_gt_d20; have := Real.pi_lt_d20
  rw [hi] at *
  refine of_pi ?_
  norm_num at *; linarith

theorem two_two' (h : Around a B U) (hi : Fintype.card ι = 2) (hk : Fintype.card κ ≤ 2) :
    dir.real (LS a B U) ≤ 469875 / 10 ^ 7 := by
  have := ls_split h q6.1 q6.2
  have n := num_six
  have := Real.pi_gt_d20; have := Real.pi_lt_d20
  have hk' : (Fintype.card κ : ℝ) ≤ 2 := by exact_mod_cast hk
  rw [hi] at *
  refine of_pi ?_
  have := mul_nonneg (sub_nonneg.2 hk') (show 0 ≤ -2 * F (760/1161) by norm_num at n ⊢; linarith)
  norm_num at *; linarith

end Two

/-- The integral over the heights: `L ≤ 2π - 8η`, `π - 2η`, `6η` on three pieces. -/
lemma loss_mate' {a b c : E} (h : Frame a b c) (Φ : Fin 2 → ℝ) (Θ : Fin 3 → ℝ) (h' : Θ 0 = Φ 0) :
    dir.real (Loss a b c Φ Θ) ≤ 545985 / 10 ^ 7 := by
  have hπ := Real.pi_pos
  have p1 := z1_pos
  have s1 := z1_sq
  have s2 := z2_sq
  obtain ⟨l6, u6⟩ := q6
  obtain ⟨l8, u8⟩ := q8
  have := share_le h Φ Θ (n := 3) ![z1, 760/1161, 21614/31851] ![760/1161, 21614/31851, z2]
    ![fun z => 2 * Real.pi + (-8 : ℝ) * eta z, fun z => Real.pi + (-2 : ℝ) * eta z,
      fun z => 0 + (6 : ℝ) * eta z] ?_ ?_ ?_ ?_
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at this
    rw [integral_eta p1 l6 (by norm_num), integral_eta (by norm_num) (by norm_num) (by norm_num),
      integral_eta (by norm_num) u8 (by linarith), F_z1, F_z2] at this
    have n1 := num_six
    have n2 := num_eight
    have := Real.pi_gt_d20; have := Real.pi_lt_d20
    refine of_pi (‹_ ≤ _›.trans ?_)
    norm_num at *
    linarith
  · intro i; fin_cases i <;> simp <;> first | assumption | norm_num
  · intro i
    fin_cases i
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta p1))
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta (by norm_num)))
    · exact continuousOn_const.add (continuousOn_const.mul (continuousOn_eta (by norm_num)))
  · intro i
    fin_cases i
    · intro z (hz : z ∈ Icc z1 (760/1161))
      have := eta_le (p1.trans_le hz.1) (by nlinarith [hz.1])
      show (0:ℝ) ≤ 2 * Real.pi + (-8 : ℝ) * eta z
      linarith
    · intro z (hz : z ∈ Icc (760/1161) (21614/31851))
      have := eta_le (p1.trans_le (l6.trans hz.1)) (by nlinarith [hz.1])
      show (0:ℝ) ≤ Real.pi + (-2 : ℝ) * eta z
      linarith
    · intro z (hz : z ∈ Icc (21614/31851) z2)
      have := eta_nonneg (p1.trans_le (l8.trans hz.1))
      show (0:ℝ) ≤ 0 + (6 : ℝ) * eta z
      linarith
  · intro z z0 h3 h4
    have e0 := eta_nonneg z0
    have e1 := eta_le z0 h3.le
    obtain ⟨g1, g2⟩ := good_simple e0 e1 Φ Θ
    have g3 := arcs e0 e1 Φ Θ h'
    simp only [Fintype.card_fin] at g1 g2
    push_cast at g1 g2
    rcases le_total z (760/1161) with h5 | h5
    · exact ⟨0, ⟨z1_le z0 h3, h5⟩, g2.trans_eq (by simp; ring)⟩
    rcases le_total z (21614/31851) with h6 | h6
    · exact ⟨1, ⟨h5, h6⟩, g3.trans_eq (by simp; ring)⟩
    · exact ⟨2, ⟨h6, le_z2 z0 h4⟩, g1.trans_eq (by simp; ring)⟩

/-- **Three blockers including one mate**, for rays in space. -/
theorem ls_mate' {a : E} {B : Fin 2 → E × E} {U : Fin 3 → E} (h : Around a B U) (hm : U 0 = (B 0).1) :
    dir.real (LS a B U) ≤ 545985 / 10 ^ 7 := by
  have fr : ∀ i, Frame (un a) (un (B i).1) (un (B i).2) := fun i =>
    ⟨norm_un h.ne, norm_un (h.ne1 i), norm_un (h.ne2 i), inner_un (h.a1 i), inner_un (h.a2 i),
      inner_un (h.orth i)⟩
  choose Φ hΦ using fun i => exists_angle (fr 0) (norm_un (h.ne1 i)) (inner_un (h.a1 i))
  have : ∀ k, ∃ t : ℝ, (k = 0 → t = Φ 0) ∧ ∀ p : E, ⟪p, un (U k)⟫_ℝ = ⟪p, at' (un (B 0).1) (un (B 0).2) t⟫_ℝ := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact ⟨Φ 0, fun _ => rfl, fun p => by rw [hm]; exact hΦ 0 p⟩
    · obtain ⟨t, ht⟩ := exists_angle (fr 0) (norm_un (h.neU k)) (inner_un (h.aU k))
      exact ⟨t, fun e => absurd e hk, ht⟩
  choose Θ h0 hΘ using this
  refine (measureReal_mono ?_).trans (loss_mate' (fr 0) Φ Θ (h0 0 rfl))
  rintro p ⟨⟨i, h1, h2⟩, k, h3⟩
  rw [share_un, share_un (v := a)] at h1 h2
  rw [share_un, share_un (v := U k)] at h3
  refine ⟨⟨i, by rwa [← hΦ], ?_⟩, k, by rwa [← hΘ]⟩
  have s1 := (fr i).norm_sq p
  have s2 := ((fr 0).turn (Φ i)).norm_sq p
  have e := hΦ i p
  rw [← e] at s2
  linarith

variable {V : Type} {G : SimpleGraph V} {x : V → E}

/-- The same for a ray `v` in two bases `s`, `t`: blockers `p ∈ s`, `u`, `w`. -/
theorem lf_mate' (hx : TakeOver.Position G x) {v : V} {s t : Finset V} (hs : G.IsNClique 3 s)
    (ht : G.IsNClique 3 t) (vs : v ∈ s) (vt : v ∈ t) {p u w : V} (ps : p ∈ s) (pv : p ≠ v)
    (vu : G.Adj v u) (vw : G.Adj v w) : dir.real (LF x v {s, t} {p, u, w}) ≤ 545985 / 10 ^ 7 := by
  obtain ⟨p', h1, h2, e⟩ := TakeOver.third hs vs ps pv.symm
  obtain ⟨q, q', h3, h4, h5, e'⟩ := TakeOver.others ht vt
  have vp : G.Adj v p := hs.isClique vs ps pv.symm
  have ar : Around (x v) ![(x p, x p'), (x q, x q')] ![x p, x u, x w] := by
    refine ⟨hx.ne_zero v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i
    all_goals first | exact hx.ne_zero _ | exact hx.orth _ _ (by assumption)
  refine (measureReal_mono ?_).trans (ls_mate' ar rfl)
  rintro y ⟨⟨r, hr, hw⟩, k, hk, hb⟩
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, hw _ ps pv, hw p' (by rw [e]; simp) (G.ne_of_adj (by assumption)).symm⟩
    · exact ⟨1, hw q (by rw [e']; simp) h3.ne', hw q' (by rw [e']; simp) h4.ne'⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨0, hb⟩
    · exact ⟨1, hb⟩
    · exact ⟨2, hb⟩


/-- Two bases and any three blockers. -/
theorem lf_three (hx : TakeOver.Position G x) {v : V} {S : Finset (Finset V)} {U : Finset V}
    (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t) (hU : ∀ u ∈ U, G.Adj v u) (cS : S.card = 2) (cU : U.card = 3) :
    dir.real (LF x v S U) ≤ 562925 / 10 ^ 7 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
  obtain ⟨a', b, c, Φ, Θ, fr, h'⟩ := ls_sub h
  let e1 : Fin 2 ≃ S := (Fintype.equivFinOfCardEq (by simpa using cS)).symm
  let e2 : Fin 3 ≃ U := (Fintype.equivFinOfCardEq (by simpa using cU)).symm
  have := loss_three fr (Φ ∘ e1) (Θ ∘ e2)
  have e : Loss a' b c Φ Θ ⊆ Loss a' b c (Φ ∘ e1) (Θ ∘ e2) := by
    rintro p ⟨⟨i, hi⟩, k, hk⟩
    exact ⟨⟨e1.symm i, by simpa using hi⟩, e2.symm k, by simpa using hk⟩
  have := (measureReal_mono (μ := dir) (hs.trans (h'.trans e))).trans this
  exact this.trans (by norm_num)

/-- One mate and one extra neighbour. -/
theorem lf_ten (hC : CentreBounds) (hx : TakeOver.Position G x) {v : V} {s t : Finset V} (hs : G.IsNClique 3 s)
    (ht : G.IsNClique 3 t) (vs : v ∈ s) (vt : v ∈ t) {p u : V} (ps : p ∈ s) (pv : p ≠ v)
    (vu : G.Adj v u) : dir.real (LF x v {s, t} {p, u}) ≤ 382500 / 10 ^ 7 := by
  obtain ⟨p', h1, h2, e⟩ := TakeOver.third hs vs ps pv.symm
  obtain ⟨q, q', h3, h4, h5, e'⟩ := TakeOver.others ht vt
  have vp : G.Adj v p := hs.isClique vs ps pv.symm
  have ar : Around (x v) ![(x p, x p'), (x q, x q')] ![x p, x u] := by
    refine ⟨hx.ne_zero v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i
    all_goals first | exact hx.ne_zero _ | exact hx.orth _ _ (by assumption)
  refine (measureReal_mono ?_).trans (hC.1 _ _ _ ar rfl)
  rintro y ⟨⟨r, hr, hw⟩, k, hk, hb⟩
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, hw _ ps pv, hw p' (by rw [e]; simp) (G.ne_of_adj (by assumption)).symm⟩
    · exact ⟨1, hw q (by rw [e']; simp) h3.ne', hw q' (by rw [e']; simp) h4.ne'⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact ⟨0, hb⟩
    · exact ⟨1, hb⟩

/-- One mate in each base and one extra neighbour. -/
theorem lf_eleven (hC : CentreBounds) (hx : TakeOver.Position G x) {v : V} {s t : Finset V} (hs : G.IsNClique 3 s)
    (ht : G.IsNClique 3 t) (vs : v ∈ s) (vt : v ∈ t) {p q u : V} (ps : p ∈ s) (pv : p ≠ v) (qt : q ∈ t) (qv : q ≠ v)
    (vu : G.Adj v u) : dir.real (LF x v {s, t} {p, q, u}) ≤ 535000 / 10 ^ 7 := by
  obtain ⟨p', h1, h2, e⟩ := TakeOver.third hs vs ps pv.symm
  obtain ⟨q', h4, h5, e'⟩ := TakeOver.third ht vt qt qv.symm
  have vp : G.Adj v p := hs.isClique vs ps pv.symm
  have h3 : G.Adj v q := ht.isClique vt qt qv.symm
  have ar : Around (x v) ![(x p, x p'), (x q, x q')] ![x p, x q, x u] := by
    refine ⟨hx.ne_zero v, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> fin_cases i
    all_goals first | exact hx.ne_zero _ | exact hx.orth _ _ (by assumption)
  refine (measureReal_mono ?_).trans (hC.2 _ _ _ ar rfl rfl)
  rintro y ⟨⟨r, hr, hw⟩, k, hk, hb⟩
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨0, hw _ ps pv, hw p' (by rw [e]; simp) h1.ne'⟩
    · exact ⟨1, hw q qt qv, hw q' (by rw [e']; simp) h4.ne'⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨0, hb⟩
    · exact ⟨1, hb⟩
    · exact ⟨2, hb⟩

/-- **The table**: `P ≤ U` at a centre. -/
theorem table [Fintype V] {T : Finset (Finset V)} (hC : CentreBounds) (hx : TakeOver.Position G x)
    (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {v : V} {s t : Finset V} (hst : s ≠ t) (h : through T v = {s, t}) :
    mass (Lo G T x v) ≤ us (mt T s v).card (mt T t v).card (ext G T v).card := by
  -- the smaller number first
  have main : ∀ s t : Finset V, s ≠ t → through T v = {s, t} → (mt T s v).card ≤ (mt T t v).card →
      mass (Lo G T x v) ≤ uu (mt T t v).card (mt T s v).card (ext G T v).card := by
    intro s t hst h hab
    have hv : (through T v).card = 2 := by rw [h, Finset.card_pair hst]
    have sh := shared_iff.2 hv.ge
    have hs : s ∈ through T v := by rw [h]; simp
    have ht : t ∈ through T v := by rw [h]; simp
    obtain ⟨sT, vs⟩ := mem_through.1 hs
    obtain ⟨tT, vt⟩ := mem_through.1 ht
    have b2 : (mt T t v).card ≤ 2 := by
      rw [card_mt ht sh]; have := card_sharedIn_le hT (mem_through.1 ht).1; omega
    have a1 := lo_all hT hL v (x := x)
    have cb := card_blk (G := G) hL (Finset.Subset.refl (through T v))
    rw [h, Finset.sum_pair hst, ← h] at cb
    have eb : blk G T v (through T v) = ext G T v ∪ (mt T s v ∪ mt T t v) := by
      unfold blk; rw [h, Finset.biUnion_insert, Finset.singleton_biUnion]
    have adjb : ∀ u ∈ blk G T v (through T v), G.Adj v u := fun u hu => adj_blk hT subset_rfl hu
    have c := EndpointCaps.cost_pair hx hT hL hst h hab
    unfold mass
    by_cases h4 : 4 ≤ (ext G T v).card + (mt T t v).card + (mt T s v).card
    · have := lf_two_many hx (cl hT) adjb hv (by omega)
      rw [cb] at this
      rw [uu_big h4]; push_cast at this ⊢; linarith
    by_cases m0 : (ext G T v).card = 0
    · have a2 := lo_split hx hT hL v
      have es : (through T v).erase t = {s} := by
        rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm)]
      have et : (through T v).erase s = {t} := by rw [h, Finset.erase_insert (by simpa using hst)]
      rw [h, Finset.sum_pair hst, ← h, es, et, Finset.sum_singleton, Finset.sum_singleton,
        Finset.card_eq_zero.1 m0, lf_empty, measureReal_empty] at a2
      have e : ∀ a b, uu a b 0 = (a + b) * 155524 := fun a b => by
        unfold uu; split <;> first | omega | ring
      rw [m0, e]; push_cast; linarith
    rcases Nat.lt_or_ge 1 (mt T t v).card with t2 | t2
    · have e2 : (mt T t v).card = 2 := by omega
      have e1 : (mt T s v).card = 0 := by omega
      have e0 : (ext G T v).card = 1 := by omega
      rw [e2, e1, e0] at c ⊢
      norm_num [uu] at c ⊢; linarith
    rcases Nat.lt_or_ge 0 (mt T t v).card with t1 | t1
    · have e2 : (mt T t v).card = 1 := by omega
      obtain ⟨p, hp⟩ := Finset.card_eq_one.1 e2
      have pt : p ∈ mt T t v := by rw [hp]; simp
      rcases Nat.lt_or_ge 0 (mt T s v).card with s1 | s1
      · have e1 : (mt T s v).card = 1 := by omega
        obtain ⟨q, hq⟩ := Finset.card_eq_one.1 e1
        have qs : q ∈ mt T s v := by rw [hq]; simp
        have e0 : (ext G T v).card = 1 := by omega
        obtain ⟨u, hu⟩ := Finset.card_eq_one.1 e0
        have := lf_eleven hC hx (hT t tT) (hT s sT) vt vs (mem_mt.1 pt).2.1 (mem_mt.1 pt).1 (mem_mt.1 qs).2.1
          (mem_mt.1 qs).1 (mem_ext.1 (show u ∈ ext G T v by rw [hu]; simp)).1.1
        rw [eb, h, Finset.pair_comm s t, hp, hq, hu,
          show ({u} ∪ ({q} ∪ {p}) : Finset V) = {p, q, u} by ext; simp; tauto] at a1
        rw [e2, e1, e0]; norm_num [uu]; linarith
      · have e1 : (mt T s v).card = 0 := by omega
        rw [eb, h, Finset.pair_comm s t, Finset.card_eq_zero.1 e1, Finset.empty_union, hp] at a1
        have : (ext G T v).card = 1 ∨ (ext G T v).card = 2 := by omega
        rcases this with e0 | e0
        · obtain ⟨u, hu⟩ := Finset.card_eq_one.1 e0
          have := lf_ten hC hx (hT t tT) (hT s sT) vt vs (mem_mt.1 pt).2.1 (mem_mt.1 pt).1
            (mem_ext.1 (show u ∈ ext G T v by rw [hu]; simp)).1.1
          rw [hu, show ({u} ∪ {p} : Finset V) = {p, u} by ext; simp; tauto] at a1
          rw [e2, e1, e0]; norm_num [uu]; linarith
        · obtain ⟨u, w, -, hu⟩ := Finset.card_eq_two.1 e0
          have := lf_mate' hx (hT t tT) (hT s sT) vt vs (mem_mt.1 pt).2.1 (mem_mt.1 pt).1
            (mem_ext.1 (show u ∈ ext G T v by rw [hu]; simp)).1.1 (mem_ext.1 (show w ∈ ext G T v by rw [hu]; simp)).1.1
          rw [hu, show ({u, w} ∪ {p} : Finset V) = {p, u, w} by ext; simp; tauto] at a1
          rw [e2, e1, e0]; norm_num [uu]; linarith
    · have e2 : (mt T t v).card = 0 := by omega
      have e1 : (mt T s v).card = 0 := by omega
      rw [e1, e2] at cb
      rw [e1, e2]
      have : (ext G T v).card = 1 ∨ (ext G T v).card = 2 ∨ (ext G T v).card = 3 := by omega
      obtain ⟨B, ar, hs'⟩ := lf_around hx (cl hT) adjb
      have ne : Nonempty (through T v) := ⟨⟨s, hs⟩⟩
      rcases this with e0 | e0 | e0 <;> rw [e0] at cb ⊢
      · have := (Fintype.card_eq_one_iff_nonempty_unique (α := blk G T v (through T v))).1 (by simpa using cb)
        have := this.some
        have := (measureReal_mono (μ := dir) hs').trans (two_one' ar (by simpa using hv))
        norm_num [uu]; linarith
      · have := (measureReal_mono (μ := dir) hs').trans (two_two' ar (by simpa using hv) (by simpa using cb.le))
        norm_num [uu]; linarith
      · have := lf_three hx (cl hT) adjb hv cb
        norm_num [uu]; linarith
  rcases le_total (mt T s v).card (mt T t v).card with g | g
  · have := main s t hst h g
    unfold us; rwa [max_eq_right g, min_eq_left g]
  · have := main t s hst.symm (h.trans (Finset.pair_comm _ _)) g
    unfold us; rwa [max_eq_left g, min_eq_right g]

end ReflectedRepairs
