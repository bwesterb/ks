import SixStarts.Angles
import SixStarts.Small

/-!
# The inequalities from areas (math-model 034b, "Bounds from all directions" and "The remaining case")

`T` a list of bases without a colouring that covers all `n` rays, `w = 3|T| - n ≤ 12`, `e` = twice the number of
right angles outside the bases, `f = ff` the table.  `A = 0.0155524`, `C = 0.003971`.

* `charge_all`: `1 ≤ A e + 2 (A - C)(f(w) - w) + 2 (A + C) w`, which is (1) of the text.
* `charge_loose`: with `ℓ` rays that lie in one base and have at most one further neighbour:
  `1 ≤ 0.0047943 (e + 2 f(s)) + 0.021521 (3|T| - ℓ) + 0.0107581 ℓ`, `s ≤ w` the number of shared rays.
* `charge_flat`: the same with every ray in at most two bases, sharper.
-/

open scoped InnerProductSpace

namespace SixStarts

set_option linter.unusedSectionVars false

open Classical TriangleRules NoFourfold SevenStarts
open TakeOver PatternRule Real
open FlatBudget (Lo ext mt mem_ext mem_mt)

section
variable {V : Type} [Fintype V] {x : V → E} {G : SimpleGraph V} {T : Finset (Finset V)}

/-- The shared mates of a shared ray (0 for a ray in one base). -/
noncomputable def zz (T : Finset (Finset V)) (v : V) : ℕ := if Shared T v then FlatBudget.Z T v else 0

/-- Extra neighbours. -/
noncomputable def mm (G : SimpleGraph V) (T : Finset (Finset V)) (v : V) : ℕ := (ext G T v).card

noncomputable def kk (T : Finset (Finset V)) (v : V) : ℕ := (through T v).card

lemma lo_sub (v : V) : Lo G T x v ⊆ NoFourfold.Event G T x v := by
  rintro p ⟨t, ht, hw, u, ⟨h1, h2, h3⟩, hb⟩
  obtain ⟨htT, hvt⟩ := FlatBudget.mem_through.1 ht
  unfold TakeOver.Private at h3
  push Not at h3
  obtain ⟨r, hr, hur, hvr⟩ := h3
  refine ⟨⟨t, htT, hvt, hw⟩, u, ⟨h1, ⟨r, hr, hur⟩, ?_⟩, hb⟩
  by_cases h : ∃ s ∈ T, v ∈ s ∧ u ∈ s
  · obtain ⟨s, hs, hvs, hus⟩ := h
    exact Or.inr ⟨⟨s, hs, t, htT, fun e => h2 (e ▸ hus), hvs, hvt⟩, ⟨s, hs, r, hr, fun e => hvr (e ▸ hvs), hus, hur⟩⟩
  · push Not at h
    exact Or.inl fun s hs hvs => h s hs hvs

lemma linear (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) : FlatBudget.Linear T := by
  intro s hs t ht hst
  by_contra hc
  push Not at hc
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 hc
  obtain ⟨a1, a2⟩ := Finset.mem_inter.1 ha
  obtain ⟨b1, b2⟩ := Finset.mem_inter.1 hb
  exact hst (two_common hN hT hs ht ab a1 b1 a2 b2)

lemma beaters_le (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (hv : Covered T v) :
    beaters G T v ≤ mm G T v + zz T v := by
  have ex : ∀ u, G.Adj v u → Covered T u → (∀ t ∈ T, v ∈ t → u ∉ t) → u ∈ ext G T v :=
    fun u h1 h2 h3 => mem_ext.2 ⟨⟨h1, h3⟩, hv, h2⟩
  unfold zz
  split_ifs with hs
  · have c := FlatBudget.card_blk (G := G) (linear hN hT) (Finset.Subset.refl (through T v))
    change _ = mm G T v + FlatBudget.Z T v at c
    rw [← c]
    refine Finset.card_le_card fun u hu => ?_
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
    by_cases h : ∀ t ∈ T, v ∈ t → u ∉ t
    · exact Finset.mem_union_left _ (ex u h1 h2 h)
    · push Not at h
      obtain ⟨t, ht, hvt, hut⟩ := h
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨t, FlatBudget.mem_through.2 ⟨ht, hvt⟩, ?_⟩)
      exact mem_mt.2 ⟨h1.ne', hut, (h3.resolve_left fun h => h t ht hvt hut).2⟩
  · refine Finset.card_le_card fun u hu => ?_
    obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.1 hu
    exact ex u h1 h2 (h3.resolve_right fun h => hs h.1)

/-- The affine bounds. -/
lemma affine (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V}
    (hv : Covered T v) {w a b : ℝ} (w0 : 0 < w) (w1 : w < π / 2) (ha : lossBase w ≤ a) (hb : lossBeater w ≤ b)
    (b0 : 0 ≤ b) : dir.real (Lo G T x v) ≤ a * kk T v + b * (mm G T v + zz T v) := by
  have h1 := (MeasureTheory.measureReal_mono (μ := dir) (lo_sub (G := G) (T := T) (x := x) v)).trans
    ((bounds x G T hx hT v hv).2.1 w w0 w1)
  have h2 : (beaters G T v : ℝ) ≤ mm G T v + zz T v := by exact_mod_cast beaters_le hN hT hv
  have h3 := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) (through T v).card)
  have h4 := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) (beaters G T v))
  have h5 := mul_le_mul_of_nonneg_left h2 b0
  unfold kk; linarith

lemma eight (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V}
    (hv : Covered T v) : dir.real (Lo G T x v) ≤ 0.021521 * kk T v + 0.0047943 * (mm G T v + zz T v) :=
  affine hx hN hT hv (by positivity) (by linarith [pi_pos]) loss_eight.1 loss_eight.2 (by norm_num)

lemma shared_kk {v : V} : Shared T v ↔ 2 ≤ kk T v := FlatBudget.shared_iff

lemma mates_le {s : Finset V} (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V} (hs : s ∈ through T v) :
    (mt T s v).card ≤ 2 := by
  obtain ⟨h1, h2⟩ := FlatBudget.mem_through.1 hs
  have : mt T s v ⊆ s.erase v := Finset.erase_subset_erase _ (Finset.filter_subset _ _)
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem h2, (hT s h1).card_eq] at this
  exact this

lemma zz_le (hT : ∀ t ∈ T, G.IsNClique 3 t) (v : V) : zz T v ≤ 2 * kk T v := by
  unfold zz
  split_ifs
  · refine (Finset.sum_le_card_nsmul _ _ 2 fun s h => mates_le hT h).trans (by simp [kk, mul_comm])
  · exact Nat.zero_le _

lemma private_loss (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V}
    (hv : kk T v = 1) : dir.real (Lo G T x v) ≤ 0.0155524 * mm G T v := by
  have := FlatBudget.cost_private hx hT (linear hN hT) hv
  unfold mm; norm_num at *; linarith

/-- One ray, for `charge_all`. -/
lemma loss_all (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V}
    (hv : Covered T v) : dir.real (Lo G T x v) ≤ 0.0155524 * mm G T v + (0.0155524 - 0.003971) * zz T v +
      (if Shared T v then 0.003971 * (2 * (kk T v : ℝ)) + 2 * 0.0155524 * (kk T v - 2) else 0) := by
  have hk : 1 ≤ kk T v := FlatBudget.covered_iff.1 hv
  by_cases hs : Shared T v
  · rw [ite_eq_left hs]
    have k2 := shared_kk.1 hs
    by_cases k3 : kk T v = 2
    · have := FlatBudget.cost_shared hx hT (linear hN hT) k3
      have z : zz T v = FlatBudget.Z T v := by unfold zz; rw [ite_eq_left hs]
      rw [z, k3]; unfold mm; norm_num at *; linarith
    · have a := affine hx hN hT hv (w := π / 6) (by positivity) (by linarith [pi_pos]) loss_six.1 loss_six.2
        (by norm_num)
      have z := zz_le hT v
      have k3' : (3:ℝ) ≤ kk T v := by exact_mod_cast (by omega : 3 ≤ kk T v)
      have z' : (zz T v : ℝ) ≤ 2 * kk T v := by exact_mod_cast z
      have m0 : (0:ℝ) ≤ mm G T v := Nat.cast_nonneg _
      linarith
  · rw [ite_eq_right hs]
    have := private_loss hx hN hT (v := v) (by have := mt shared_kk.2 hs; omega)
    have : zz T v = 0 := by unfold zz; rw [ite_eq_right hs]
    rw [this]; push_cast; linarith

/-- One ray in at most two bases, for `charge_flat`. -/
lemma loss_flat (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {v : V}
    (hv : Covered T v) (h2 : kk T v ≤ 2) : dir.real (Lo G T x v) ≤ 0.0091760 * kk T v + 0.0109645 * mm G T v +
      0.0109645 * zz T v + (if Shared T v then 0.0016953 * (4 - (zz T v : ℝ)) else 0) := by
  have hk : 1 ≤ kk T v := FlatBudget.covered_iff.1 hv
  have e := eight hx hN hT hv
  by_cases hs : Shared T v
  · rw [ite_eq_left hs]
    have k2 : kk T v = 2 := le_antisymm h2 (shared_kk.1 hs)
    have c := FlatBudget.cost_shared hx hT (linear hN hT) k2
    have zZ : FlatBudget.Z T v = zz T v := by unfold zz; rw [ite_eq_left hs]
    have zl := zz_le hT v
    have bl := beaters_le hN hT hv
    rw [zZ] at c
    change _ ≤ _ * ((mm G T v : ℝ) + _) + _ at c
    have nine : beaters G T v ≤ 3 → dir.real (Lo G T x v) ≤ 0.05631 := by
      intro h3
      have h1 := (MeasureTheory.measureReal_mono (μ := dir) (lo_sub (G := G) (T := T) (x := x) v)).trans
        ((bounds x G T hx hT v hv).2.1 w9 w9_pos w9_lt)
      have h1' := (MeasureTheory.measureReal_mono (μ := dir) (lo_sub (G := G) (T := T) (x := x) v)).trans
        ((bounds x G T hx hT v hv).2.1 (π / 8) (by positivity) (by linarith [pi_pos]))
      have l := loss_eight
      have l' := loss_two_three
      change _ ≤ (kk T v : ℝ) * _ + _ at h1
      change _ ≤ (kk T v : ℝ) * _ + _ at h1'
      rw [k2] at h1 h1'
      interval_cases beaters G T v <;> push_cast at h1 h1' <;> linarith
    have four : mm G T v + zz T v = 4 → dir.real (Lo G T x v) ≤ 4 * 0.0155524 := by
      intro h4
      have a := FlatBudget.lo_all (x := x) hT (linear hN hT) v
      have cb := FlatBudget.card_blk (G := G) (linear hN hT) (Finset.Subset.refl (through T v))
      change _ = mm G T v + FlatBudget.Z T v at cb
      rw [zZ, h4] at cb
      have := FlatBudget.lf_two_many hx (FlatBudget.cl hT) (fun u hu => FlatBudget.adj_blk hT subset_rfl hu)
        k2 cb.ge
      rw [cb] at this
      norm_num at *; linarith
    rw [k2] at e zl ⊢
    clear zZ
    generalize mm G T v = m at *
    generalize zz T v = z at *
    have mz : (0:ℝ) ≤ m := Nat.cast_nonneg _
    by_cases h5 : 5 ≤ m + z
    · have h5' : (5:ℝ) ≤ m + z := by exact_mod_cast h5
      have z4 : (z:ℝ) ≤ 4 := by exact_mod_cast zl
      push_cast at *; linarith
    by_cases h4 : m + z = 4
    · have f := four h4
      have h4' : (m:ℝ) + z = 4 := by exact_mod_cast h4
      have z4 : (z:ℝ) ≤ 4 := by exact_mod_cast zl
      push_cast at *; linarith
    have hm : m ≤ 3 := by omega
    have hz : z ≤ 3 := by omega
    interval_cases m <;> interval_cases z <;> first
      | omega
      | (norm_num at *; linarith)
      | (have := nine (by omega); norm_num at *; linarith)
  · rw [ite_eq_right hs]
    have k1 : kk T v = 1 := by have := mt shared_kk.2 hs; omega
    have p := private_loss hx hN hT k1
    have : zz T v = 0 := by unfold zz; rw [ite_eq_right hs]
    rw [this, k1] at e ⊢
    generalize mm G T v = m at *
    by_cases h3 : 3 ≤ m
    · have h3' : (3:ℝ) ≤ m := by exact_mod_cast h3
      push_cast at *; linarith
    · have : (m:ℝ) ≤ 2 := by exact_mod_cast (by omega : m ≤ 2)
      push_cast at *; linarith

/-! ### Sums -/

lemma sum_mm (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) {e : ℕ}
    (he : pairs G Finset.univ Finset.univ ≤ e + 6 * T.card) : ∑ v, mm G T v ≤ e := by
  have h := sum_extras hN hT
  have : ∑ v, mm G T v ≤ ∑ v, extras G T v := Finset.sum_le_sum fun v _ =>
    Finset.card_le_card fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_ext.1 hu).1⟩
  omega

/-- The shared rays. -/
noncomputable def sh (T : Finset (Finset V)) : Finset V := Finset.univ.filter (Shared T)

lemma sum_zz (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t) (h12 : (sh T).card ≤ 12) :
    ∑ v, zz T v ≤ 2 * ff (sh T).card := by
  refine le_trans ?_ (le_ff hN h12)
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

/-- `w = 3|T| - n` counts the shared rays, each once less than its bases. -/
lemma sum_kk (hT : ∀ t ∈ T, G.IsNClique 3 t) (hcov : ∀ v, Covered T v) {w : ℕ}
    (hw : 3 * T.card = Fintype.card V + w) : ∑ v ∈ sh T, kk T v = (sh T).card + w ∧
      2 * (sh T).card ≤ ∑ v ∈ sh T, kk T v ∧ (1 ≤ w → 1 ≤ (sh T).card) := by
  have a : ∑ v, kk T v = 3 * T.card := SevenStarts.sum_through hT
  have k1 : ∀ v, 1 ≤ kk T v := fun v => FlatBudget.covered_iff.1 (hcov v)
  have b := Finset.sum_filter_add_sum_filter_not Finset.univ (Shared T) (kk T)
  have c : ∑ v ∈ Finset.univ.filter (fun v => ¬Shared T v), kk T v =
      (Finset.univ.filter fun v => ¬Shared T v).card := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun v hv => ?_
    have := mt shared_kk.2 (Finset.mem_filter.1 hv).2
    have := k1 v; omega
  have d := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) (Shared T)
  rw [Finset.card_univ] at d
  have e : 2 * (sh T).card ≤ ∑ v ∈ sh T, kk T v := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => shared_kk.1 (Finset.mem_filter.1 hv).2
  change ∑ v ∈ sh T, kk T v + _ = _ at b
  change (sh T).card + _ = _ at d
  have g : ∑ v ∈ sh T, kk T v = (sh T).card + w := by omega
  refine ⟨g, e, fun h => ?_⟩
  by_contra h0
  have : sh T = ∅ := Finset.card_eq_zero.1 (by omega)
  rw [this] at g; simp at g; omega

lemma ff_step : ∀ w ≤ 12, ∀ s ≤ w, (1 ≤ w → 1 ≤ s) → ff s + w ≤ ff w + s := by decide

lemma ff_mono : ∀ w ≤ 12, ∀ s ≤ w, ff s ≤ ff w := by decide

variable (hx : TakeOver.Position G x) (hN : NoSquare G) (hT : ∀ t ∈ T, G.IsNClique 3 t)
  (hG : GraphUncolourable G T) (hcov : ∀ v, Covered T v) {w e : ℕ} (hw : 3 * T.card = Fintype.card V + w)
  (hw12 : w ≤ 12) (he : pairs G Finset.univ Finset.univ ≤ e + 6 * T.card)
include hx hN hT hG hcov

omit hN in
lemma one_le : (1:ℝ) ≤ ∑ v, dir.real (Lo G T x v) := by
  have h := FlatBudget.cover hx hT hG
  rwa [Finset.filter_true_of_mem fun v _ => hcov v] at h

include hw hw12 he

/-- **Inequality (1) of math-model 034b**, any multiplicities. -/
theorem charge_all : (1:ℝ) ≤ 0.0155524 * e + 2 * (0.0155524 - 0.003971) * (ff w - w) +
    2 * (0.0155524 + 0.003971) * w := by
  have h := (one_le hx hT hG hcov).trans (Finset.sum_le_sum fun v _ => loss_all hx hN hT (hcov v))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.sum_filter, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, Finset.sum_const,
    nsmul_eq_mul] at h
  obtain ⟨k1, k2, k3⟩ := sum_kk hT hcov hw
  have sw : (sh T).card ≤ w := by omega
  have z := sum_zz hN hT (sw.trans hw12)
  have m := sum_mm hN hT he
  change (1:ℝ) ≤ _ + _ + (_ * (_ * ((∑ v ∈ sh T, kk T v : ℕ) : ℝ)) + _ * (((∑ v ∈ sh T, kk T v : ℕ) : ℝ) -
    ((sh T).card : ℝ) * 2)) at h
  have f := ff_step w hw12 _ sw k3
  rw [k1] at h
  have z' : ((∑ v, zz T v : ℕ) : ℝ) ≤ 2 * ff (sh T).card := by exact_mod_cast z
  have m' : ((∑ v, mm G T v : ℕ) : ℝ) ≤ e := by exact_mod_cast m
  have f' : (ff (sh T).card : ℝ) + w ≤ ff w + (sh T).card := by exact_mod_cast f
  push_cast at h z' m'
  linarith

/-- **Many rays of degree three**: every ray of `L` is in one base and has at most one extra neighbour. -/
theorem charge_loose {L : Finset V} (hL : ∀ v ∈ L, kk T v = 1 ∧ mm G T v ≤ 1) :
    (1:ℝ) ≤ 0.0047943 * (e + 2 * ff (sh T).card) + 0.021521 * (3 * T.card - L.card) +
      (0.0155524 - 0.0047943) * L.card := by
  have h : ∀ v, dir.real (Lo G T x v) ≤ 0.021521 * kk T v + 0.0047943 * mm G T v + 0.0047943 * zz T v +
      if v ∈ L then (0.0155524 - 0.0047943 - 0.021521 : ℝ) else 0 := by
    intro v
    split_ifs with hv
    · obtain ⟨h1, h2⟩ := hL v hv
      have := private_loss hx hN hT h1
      have h2' : (mm G T v : ℝ) ≤ 1 := by exact_mod_cast h2
      have : (0:ℝ) ≤ zz T v := Nat.cast_nonneg _
      rw [h1]; push_cast; linarith
    · have := eight hx hN hT (hcov v); linarith
  have h := (one_le hx hT hG hcov).trans (Finset.sum_le_sum fun v _ => h v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const,
    nsmul_eq_mul, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum] at h
  obtain ⟨k1, k2, k3⟩ := sum_kk hT hcov hw
  have a : ∑ v, kk T v = 3 * T.card := SevenStarts.sum_through hT
  have z := sum_zz hN hT (show (sh T).card ≤ 12 by omega)
  have m := sum_mm hN hT he
  rw [a] at h
  have z' : ((∑ v, zz T v : ℕ) : ℝ) ≤ 2 * ff (sh T).card := by exact_mod_cast z
  have m' : ((∑ v, mm G T v : ℕ) : ℝ) ≤ e := by exact_mod_cast m
  push_cast at h z' m'
  linarith

/-- **The same when every ray is in at most two bases.** -/
theorem charge_flat {L : Finset V} (hL : ∀ v ∈ L, kk T v = 1 ∧ mm G T v ≤ 1) (h2 : ∀ v, kk T v ≤ 2) :
    (1:ℝ) ≤ 0.0091760 * (3 * T.card - L.card) + 0.0109645 * e + 2 * (0.0109645 - 0.0016953) * ff w +
      0.0067812 * w + (0.0155524 - 0.0109645) * L.card := by
  have h : ∀ v, dir.real (Lo G T x v) ≤ 0.0091760 * kk T v + 0.0109645 * mm G T v +
      (0.0109645 - 0.0016953) * zz T v + (if Shared T v then 0.0067812 else 0) +
      if v ∈ L then (0.0155524 - 0.0109645 - 0.0091760 : ℝ) else 0 := by
    intro v
    have ns : ¬Shared T v → zz T v = 0 := fun h => by unfold zz; rw [ite_eq_right h]
    split_ifs with hs hv hv
    · have := (hL v hv).1; have := shared_kk.1 hs; omega
    · have := loss_flat hx hN hT (hcov v) (h2 v)
      rw [ite_eq_left hs] at this; linarith
    · obtain ⟨h1, h2⟩ := hL v hv
      have := private_loss hx hN hT h1
      have h2' : (mm G T v : ℝ) ≤ 1 := by exact_mod_cast h2
      rw [h1, ns hs]; push_cast; linarith
    · have := loss_flat hx hN hT (hcov v) (h2 v)
      rw [ite_eq_right hs, ns hs] at this; rw [ns hs]; push_cast at *; linarith
  have h := (one_le hx hT hG hcov).trans (Finset.sum_le_sum fun v _ => h v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter,
    Finset.filter_univ_mem, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum] at h
  obtain ⟨k1, k2, k3⟩ := sum_kk hT hcov hw
  have sw : (sh T).card ≤ w := by omega
  have a : ∑ v, kk T v = 3 * T.card := SevenStarts.sum_through hT
  have z := (sum_zz hN hT (show (sh T).card ≤ 12 by omega)).trans
    (Nat.mul_le_mul_left 2 (ff_mono w hw12 _ sw))
  have m := sum_mm hN hT he
  change (1:ℝ) ≤ _ + ((sh T).card : ℝ) * _ + _ at h
  rw [a] at h
  have z' : ((∑ v, zz T v : ℕ) : ℝ) ≤ 2 * ff w := by exact_mod_cast z
  have m' : ((∑ v, mm G T v : ℕ) : ℝ) ≤ e := by exact_mod_cast m
  have s' : ((sh T).card : ℝ) ≤ w := by exact_mod_cast sw
  push_cast at h z' m'
  linarith

end

end SixStarts
