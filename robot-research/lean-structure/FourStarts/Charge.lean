import FiveStarts.Main

/-!
# The areas (math-model 034f)

`charge_three`: `w = 3|T| - n = 3`, all triangles are bases: `1 ≤ A (e + 4) + 8 C`, minus `0.0107533` for every
private ray with three or more further neighbours.  This is sharper than `SixStarts.charge_all` when all three
shared rays lie in one base (`loss_tri`).  `charge_loose'`: `SixStarts.charge_loose` with a saving for such rays.
-/

open scoped InnerProductSpace

namespace FourStarts

open Classical TriangleRules NoFourfold SevenStarts SixStarts
open TakeOver PatternRule Real MeasureTheory
open FlatBudget (Lo LF WinsAt ext mt mem_ext mem_mt)

section
variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

omit [Fintype V] in
/-- One base against the rays of `U`. -/
lemma lf_union (hx : TakeOver.Position G x) {v : V} {t : Finset V} (ht : G.IsNClique 3 t ∧ v ∈ t) {U : Finset V}
    (hU : ∀ u ∈ U, G.Adj v u) : dir.real (LF x v {t} U) ≤ 0.0155524 * U.card := by
  have hc : LF x v {t} U ⊆ ⋃ u ∈ U, LF x v {t} {u} := by
    rintro p ⟨h, u, hu, hb⟩
    simp only [Set.mem_iUnion]
    exact ⟨u, hu, h, u, Finset.mem_singleton_self u, hb⟩
  refine (measureReal_mono hc (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ (155524 / 10 ^ 7) fun u hu => ?_).trans_eq
    (by rw [nsmul_eq_mul]; norm_num; ring)
  refine FlatBudget.lf_one_one hx ?_ ?_ (Finset.card_singleton _) (Finset.card_singleton _)
  · intro t' h; rw [Finset.mem_singleton.1 h]; exact ht
  · intro u' h; rw [Finset.mem_singleton.1 h]; exact hU u hu

/-- **A shared ray in a base of three shared rays**, in one other base, whose other rays are private: at most
`(m + 2) A`. -/
lemma loss_tri (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V}
    {t : Finset V} (ht : t ∈ T) (hv : v ∈ t) (h2 : kk T v = 2) (hs : ∀ u, Shared T u → u ∈ t) :
    dir.real (Lo G T x v) ≤ 0.0155524 * (mm G T v + 2) := by
  have hL := linear hN hT
  have tt : t ∈ through T v := FlatBudget.mem_through.2 ⟨ht, hv⟩
  obtain ⟨s, hs'⟩ := Finset.card_eq_one.1 (show ((through T v).erase t).card = 1 by
    rw [Finset.card_erase_of_mem tt]; change kk T v - 1 = 1; omega)
  have hsT := Finset.mem_erase.1 (hs' ▸ Finset.mem_singleton_self s)
  obtain ⟨sT, vs⟩ := FlatBudget.mem_through.1 hsT.2
  have adjE : ∀ u ∈ ext G T v, G.Adj v u := fun u hu => (mem_ext.1 hu).1.1
  let N : Set E := {p | ∃ u, G.Adj v u ∧ share p (x v) = share p (x u)}
  have N0 : dir.real N = 0 := by
    have ties : ∀ᵐ p ∂(volume : Measure E), ∀ u, G.Adj v u → share p (x v) ≠ share p (x u) := by
      rw [ae_all_iff]; intro u
      by_cases hvu : G.Adj v u
      · have := ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.orth v u hvu)
        rw [ae_iff]
        simpa [hvu] using this
      · simp [hvu]
    have h := dir_ac.ae_le ties
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff]
    left
    have h' := ae_iff.1 h
    refine measure_mono_null (fun p hp => ?_) h'
    obtain ⟨u, h1, h2⟩ := hp
    exact fun h => h u h1 h2
  have hc : Lo G T x v ⊆ LF x v {t} (ext G T v) ∪ LF x v {s} (t.erase v) ∪ N := by
    rintro p ⟨r, hr, hw, u, hu, hb⟩
    by_cases hp : p ∈ N
    · exact Or.inr hp
    refine Or.inl ?_
    have ne : ∀ u, G.Adj v u → share p (x v) ≠ share p (x u) := fun u h1 h2 => hp ⟨u, h1, h2⟩
    have hu := (FlatBudget.counts_mem hT hL hr).1 hu
    -- when `v` wins `t`, it is beaten by an extra neighbour
    by_cases w : WinsAt x p t v
    · refine Or.inl ⟨⟨t, Finset.mem_singleton_self t, w⟩, u, ?_, hb⟩
      rcases Finset.mem_union.1 hu with h | h
      · exact h
      · exfalso
        obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 h
        obtain ⟨h1, -, h3⟩ := mem_mt.1 ha
        exact lt_asymm hb (w u (hs u h3) h1)
    · unfold WinsAt at w
      push Not at w
      obtain ⟨q, hq, qv, h3⟩ := w
      have rs : r = s := by
        have rt : r ≠ t := by rintro rfl; exact absurd (hw q hq qv) (not_lt.2 h3)
        exact Finset.mem_singleton.1 (hs' ▸ Finset.mem_erase.2 ⟨rt, hr⟩)
      exact Or.inr ⟨⟨s, Finset.mem_singleton_self s, rs ▸ hw⟩, q, Finset.mem_erase.2 ⟨qv, hq⟩,
        lt_of_le_of_ne h3 (ne q ((hT t ht).isClique hv hq qv.symm))⟩
  have a := lf_union hx ⟨hT t ht, hv⟩ adjE
  have b := lf_union hx ⟨hT s sT, vs⟩ (U := t.erase v) fun u hu =>
    (hT t ht).isClique hv (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm
  rw [Finset.card_erase_of_mem hv, (hT t ht).card_eq] at b
  have c := (measureReal_mono (μ := dir) hc (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_union_le _ _) _))
  rw [N0] at c
  unfold mm; push_cast at b; linarith

/-- A private ray with at least three extra neighbours. -/
lemma saving (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V}
    (hv : kk T v = 1) (hm : 3 ≤ mm G T v) :
    dir.real (Lo G T x v) ≤ 0.0155524 * mm G T v - 0.0107533 ∧
      dir.real (Lo G T x v) ≤ 0.021521 + 0.0047943 * mm G T v - 0.0013639 := by
  have cv : Covered T v := FlatBudget.covered_iff.2 hv.ge
  have ns : zz T v = 0 := by
    unfold zz; rw [ite_eq_right]; intro h; have := shared_kk.1 h; omega
  have a := eight hx hN hT cv
  have b := affine hx hN hT cv (w := π / 10) (by positivity) (by linarith [pi_pos]) loss_ten.1 loss_ten.2 (by norm_num)
  have m3 : (3:ℝ) ≤ mm G T v := by exact_mod_cast hm
  rw [hv, ns] at a b
  push_cast at a b
  constructor <;> linarith

lemma sum_zz_pairs (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) : ∑ v, zz T v ≤ pairs G (sh T) (sh T) := by
  unfold zz
  rw [← Finset.sum_filter, pairs_dg]
  refine Finset.sum_le_sum fun v _ => ?_
  have hL := linear hN hT
  have c : ((through T v).biUnion fun s => mt T s v).card = FlatBudget.Z T v := by
    refine Finset.card_biUnion fun s hs t ht hst => Finset.disjoint_left.2 fun u h1 h2 => hst ?_
    obtain ⟨h3, h4, -⟩ := mem_mt.1 h1
    obtain ⟨-, h5, -⟩ := mem_mt.1 h2
    obtain ⟨a1, a2⟩ := FlatBudget.mem_through.1 hs
    obtain ⟨b1, b2⟩ := FlatBudget.mem_through.1 ht
    exact two_common hN hT a1 b1 h3 h4 a2 h5 b2
  rw [← c]
  refine Finset.card_le_card fun u hu => ?_
  obtain ⟨s, hs, h⟩ := Finset.mem_biUnion.1 hu
  obtain ⟨h1, h2, h3⟩ := mem_mt.1 h
  obtain ⟨a1, a2⟩ := FlatBudget.mem_through.1 hs
  exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩, (hT s a1).isClique a2 h2 h1.symm⟩

lemma ite_sum (Z : Finset V) (c : ℝ) : ∑ v, (if v ∈ Z then c else 0) = Z.card * c := by
  rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]

/-- **Three shared incidences too many**: the refined inequality. -/
theorem charge_three (hx : TakeOver.Position G x) (hN : NoSquare G)
    (hG : GraphUncolourable G (G.cliqueFinset 3)) (hcov : ∀ v, Covered (G.cliqueFinset 3) v) {e : ℕ}
    (hw : 3 * (G.cliqueFinset 3).card = Fintype.card V + 3)
    (he : pairs G Finset.univ Finset.univ ≤ e + 6 * (G.cliqueFinset 3).card) {Z : Finset V}
    (hZ : ∀ v ∈ Z, kk (G.cliqueFinset 3) v = 1 ∧ 3 ≤ mm G (G.cliqueFinset 3) v) :
    (1:ℝ) ≤ 0.0155524 * (e + 4) + 8 * 0.003971 - 0.0107533 * Z.card := by
  have hT : ∀ t ∈ G.cliqueFinset 3, G.IsNClique 3 t := fun t ht => SimpleGraph.mem_cliqueFinset_iff.1 ht
  generalize hTT : G.cliqueFinset 3 = T at *
  obtain ⟨k1, k2, k3⟩ := sum_kk hT hcov hw
  have m := sum_mm hN hT he
  have m' : ((∑ v, mm G T v : ℕ) : ℝ) ≤ e := by exact_mod_cast m
  have z := sum_zz_pairs hN hT
  have one := one_le hx hT hG hcov
  have priv : ∀ v ∈ Z, ¬Shared T v := fun v hv h => by have := shared_kk.1 h; have := (hZ v hv).1; omega
  by_cases tri : (sh T).card = 3 ∧ 5 ≤ pairs G (sh T) (sh T)
  · -- the three shared rays form a base
    obtain ⟨c3, h5⟩ := tri
    obtain ⟨q, hq⟩ := pairs_two (G := G) (sh T)
    have cl := clique_of_pairs c3 (by omega : 6 ≤ pairs G (sh T) (sh T))
    have shT : sh T ∈ T := by
      have h := SimpleGraph.mem_cliqueFinset_iff.2 cl
      rwa [hTT] at h
    have two : ∀ v ∈ sh T, kk T v = 2 := by
      by_contra hc; push Not at hc
      obtain ⟨v, hv, hn⟩ := hc
      have ge : ∀ u ∈ sh T, 2 ≤ kk T u := fun u hu => shared_kk.1 (Finset.mem_filter.1 hu).2
      have : ∑ u ∈ sh T, 2 < ∑ u ∈ sh T, kk T u :=
        Finset.sum_lt_sum ge ⟨v, hv, by have := ge v hv; omega⟩
      rw [Finset.sum_const, smul_eq_mul] at this; omega
    have h : ∀ v, dir.real (Lo G T x v) ≤ 0.0155524 * mm G T v + (if v ∈ sh T then 2 * 0.0155524 else 0) +
        if v ∈ Z then -0.0107533 else 0 := by
      intro v
      by_cases hs : v ∈ sh T
      · have nz : v ∉ Z := fun h => priv v h (Finset.mem_filter.1 hs).2
        rw [ite_eq_left hs, ite_eq_right nz]
        have := loss_tri hx hN hT shT hs (two v hs) fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
        linarith
      · rw [ite_eq_right hs]
        by_cases hz : v ∈ Z
        · rw [ite_eq_left hz]; have := (saving hx hN hT (hZ v hz).1 (hZ v hz).2).1; linarith
        · rw [ite_eq_right hz]
          have k1 : kk T v = 1 := by
            have := FlatBudget.covered_iff.1 (hcov v)
            have h2 : ¬2 ≤ kk T v := fun h => hs (Finset.mem_filter.2 ⟨Finset.mem_univ _, shared_kk.2 h⟩)
            change 1 ≤ kk T v at this; omega
          have := private_loss hx hN hT k1; linarith
    have h := one.trans (Finset.sum_le_sum fun v _ => h v)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ite_sum, ite_sum, c3,
      ← Nat.cast_sum] at h
    push_cast at h m'; linarith
  · have h : ∀ v, dir.real (Lo G T x v) ≤ 0.0155524 * mm G T v + (0.0155524 - 0.003971) * zz T v +
        (if Shared T v then 0.003971 * (2 * (kk T v : ℝ)) + 2 * 0.0155524 * (kk T v - 2) else 0) +
        if v ∈ Z then -0.0107533 else 0 := by
      intro v
      by_cases hz : v ∈ Z
      · rw [ite_eq_left hz, ite_eq_right (priv v hz)]
        have := (saving hx hN hT (hZ v hz).1 (hZ v hz).2).1
        have : (0:ℝ) ≤ zz T v := Nat.cast_nonneg _
        linarith
      · rw [ite_eq_right hz, add_zero]; exact loss_all hx hN hT (hcov v)
    have h := one.trans (Finset.sum_le_sum fun v _ => h v)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, Finset.sum_const,
      nsmul_eq_mul, ite_sum] at h
    change (1:ℝ) ≤ _ + _ + (_ * (_ * ((∑ v ∈ sh T, kk T v : ℕ) : ℝ)) + _ * (((∑ v ∈ sh T, kk T v : ℕ) : ℝ) -
      ((sh T).card : ℝ) * 2)) + _ at h
    rw [k1] at h
    have f := le_ff hN (W := sh T) (by omega)
    have cases : ((sh T).card = 1 ∧ ∑ v, zz T v ≤ 0) ∨ ((sh T).card = 2 ∧ ∑ v, zz T v ≤ 2) ∨
        ((sh T).card = 3 ∧ ∑ v, zz T v ≤ 4) := by
      have : (sh T).card = 1 ∨ (sh T).card = 2 ∨ (sh T).card = 3 := by omega
      rcases this with c | c | c <;> rw [c] at f <;> simp only [ff] at f <;> omega
    rcases cases with ⟨c, d⟩ | ⟨c, d⟩ | ⟨c, d⟩ <;>
    · have d' : ((∑ v, zz T v : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 d
      rw [c] at h
      push_cast at h m' d'; linarith

/-- **Many rays of degree three, and some with many neighbours**: `L` as in `SixStarts.charge_loose`, `Z` private
rays with at least three extra neighbours. -/
theorem charge_loose' (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t)
    (hG : GraphUncolourable G T) (hcov : ∀ v, Covered T v) {w e : ℕ} (hw : 3 * T.card = Fintype.card V + w)
    (hw12 : w ≤ 12) (he : pairs G Finset.univ Finset.univ ≤ e + 6 * T.card) {L Z : Finset V}
    (hL : ∀ v ∈ L, kk T v = 1 ∧ mm G T v ≤ 1) (hZ : ∀ v ∈ Z, kk T v = 1 ∧ 3 ≤ mm G T v) :
    (1:ℝ) ≤ 0.0047943 * (e + 2 * ff (sh T).card) + 0.021521 * (3 * T.card - L.card) +
      (0.0155524 - 0.0047943) * L.card - 0.0013639 * Z.card := by
  have h : ∀ v, dir.real (Lo G T x v) ≤ 0.021521 * kk T v + 0.0047943 * mm G T v + 0.0047943 * zz T v +
      (if v ∈ L then (0.0155524 - 0.0047943 - 0.021521 : ℝ) else 0) + if v ∈ Z then -0.0013639 else 0 := by
    intro v
    have z0 : (0:ℝ) ≤ zz T v := Nat.cast_nonneg _
    by_cases hz : v ∈ Z
    · have nl : v ∉ L := fun h => by have := (hL v h).2; have := (hZ v hz).2; omega
      rw [ite_eq_left hz, ite_eq_right nl]
      have := (saving hx hN hT (hZ v hz).1 (hZ v hz).2).2
      rw [(hZ v hz).1]; push_cast; linarith
    rw [ite_eq_right hz]
    split_ifs with hv
    · obtain ⟨h1, h2⟩ := hL v hv
      have := private_loss hx hN hT h1
      have h2' : (mm G T v : ℝ) ≤ 1 := by exact_mod_cast h2
      rw [h1]; push_cast; linarith
    · have := eight hx hN hT (hcov v); linarith
  have h := (one_le hx hT hG hcov).trans (Finset.sum_le_sum fun v _ => h v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ite_sum, ite_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    ← Nat.cast_sum] at h
  obtain ⟨k1, k2, k3⟩ := sum_kk hT hcov hw
  have a : ∑ v, kk T v = 3 * T.card := SevenStarts.sum_through hT
  have z := sum_zz hN hT (show (sh T).card ≤ 12 by omega)
  have m := sum_mm hN hT he
  rw [a] at h
  have z' : ((∑ v, zz T v : ℕ) : ℝ) ≤ 2 * ff (sh T).card := by exact_mod_cast z
  have m' : ((∑ v, mm G T v : ℕ) : ℝ) ≤ e := by exact_mod_cast m
  push_cast at h z' m'
  linarith

end

end FourStarts
