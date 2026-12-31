import TwoSidedRepairs.Cover

/-!
# The union bound with repairs (056ae section 4, inequality (1) of 056al)

Any number of bases, any table that satisfies the listed conditions, any number of repairs, if the contacts between repaired gaps are thin.
-/

open MeasureTheory Metric Set
open scoped InnerProductSpace
open TriangleRules Exchange Cutting ThreeSquares ActivePairs
open NineRequired hiding arc arc_meas arc_vol arc_inter

namespace TwoSidedRepairs

/-- **What a table must satisfy** besides `NineRequired.IsTable`: every row of positive weight is a `Row`, with threshold `θ i` and correction
`Γ i`; below the threshold there is no arc. -/
structure IsSided {ι : Type} (p : ι → ℝ) (w : ι → ℝ → ℝ) (θ Γ : ι → ℝ) : Prop where
  row : ∀ i, 0 < p i → Row (p i) (θ i) (w i) (Γ i)
  zero : ∀ i c, 0 < c → c ≤ θ i → w i c = 0
  Γ_nonneg : ∀ i, 0 ≤ Γ i

variable {V : Type} {x : V → E} {v : V} {F : Finset (Finset V)} {κ : Type} {Bl : Finset V → V → V → Prop}

/-- The repairs: `M` are the repaired pair contexts, `u t` is the added ray of `t`, on the side `up t`; `h t` is the third ray. -/
structure Repairs (x : V → E) (v : V) (F : Finset (Finset V)) (Bl : Finset V → V → V → Prop) (M : Finset (Finset V)) (u : Finset V → V)
    (up : Finset V → Bool) (h : Finset V → V) : Prop where
  mem : ∀ t ∈ M, t ∈ F
  memu : ∀ t ∈ M, u t ∈ t
  actu : ∀ t ∈ M, ⟪x v, x (u t)⟫_ℝ ≠ 0
  memh : ∀ t ∈ M, h t ∈ t
  h0 : ∀ t ∈ M, ⟪x v, x (h t)⟫_ℝ = 0
  lacks : ∀ t ∈ M, ∀ y, Bl t (u t) y → ¬Side x v (h t) (up t) y

/-- The contact `k` joins the added rays of `t` and `s`. -/
def Joins (a b : κ → V) (A B : κ → Finset V → Prop) (u : Finset V → V) (k : κ) (t s : Finset V) : Prop :=
  A k t ∧ u t = a k ∧ B k s ∧ u s = b k

open Classical in
/-- The contacts between added rays of members of `S`. -/
noncomputable def joined (K : Finset κ) (a b : κ → V) (A B : κ → Finset V → Prop) (u : Finset V → V) (S : Finset (Finset V)) : Finset κ :=
  K.filter fun k => ∃ t ∈ S, ∃ s ∈ S, Joins a b A B u k t s

/-- **The contacts between added rays are a forest**: at most `n - 1` of them inside any `n` repaired pair contexts, `n ≥ 1`. -/
def Thin (K : Finset κ) (a b : κ → V) (A B : κ → Finset V → Prop) (u : Finset V → V) (M : Finset (Finset V)) : Prop :=
  ∀ S ⊆ M, S.Nonempty → (joined K a b A B u S).card + 1 ≤ S.card

section
variable {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {θ Γ : ι → ℝ} {L B' C : ℝ}

/-- What a base costs without repairs. -/
theorem miss_cost {dir : E → UnitAddCircle} (hdir : GoodDir x v dir) (hx : IsRays x) (hT : IsTable p w L B' C) (hS : IsSided p w θ Γ)
    {t : Finset V} (ht : IsBase x t) (hvt : v ∉ t) [DecidablePred (Touched x v)] :
    ∑ i, p i * volume.real (miss x dir (p i) (rw' x v (p i) (θ i) (w i)) t) ≤ ∑ i, p i - if Touched x v t then B' else L := by
  classical
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((miss_le hdir hx hT ht hvt).trans (le_of_eq (by congr)))
  rcases (hT.p_nonneg i).eq_or_lt with hp | hp
  · rw [← hp, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (measureReal_mono (miss_mono dir hp fun a _ => ?_) (measure_ne_top _ _)) hp.le
  split_ifs with h
  · exact le_nw (hT.w_le i) (hS.zero i _ h)
  · exact (hS.row i hp).wd_nonneg

theorem Repairs.gapped {M : Finset (Finset V)} {u : Finset V → V} {up : Finset V → Bool} {h : Finset V → V} (HM : Repairs x v F Bl M u up h)
    {G : Finset (Finset V × Bool)} (hG : ∀ g, g ∈ G ↔ g.1 ∈ M ∧ g.2 = up g.1) : Gapped x v F Bl G (fun g => u g.1) h := by
  have k := fun g hg => ((hG g).1 hg).1
  exact ⟨fun g hg => HM.mem _ (k g hg), fun g hg => HM.memu _ (k g hg), fun g hg => HM.actu _ (k g hg), fun g hg => HM.memh _ (k g hg),
    fun g hg => HM.h0 _ (k g hg), fun g hg => by rw [((hG g).1 hg).2]; exact HM.lacks _ (k g hg)⟩

/-- One row: the union bound with one repair in each member of `M`. -/
theorem row_bound (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) {dir pole : E → UnitAddCircle} (hd : Dirs x v dir pole)
    {p θ Γ : ℝ} {w : ℝ → ℝ} (R : Row p θ w Γ) {K : Finset κ} {a b : κ → V} {A B : κ → Finset V → Prop} (N : Net x v F Bl K a b A B)
    {M : Finset (Finset V)} {u : Finset V → V} {up : Finset V → Bool} {h : Finset V → V} (HM : Repairs x v F Bl M u up h)
    (thin : Thin K a b A B u M) [DecidableEq (Finset V)] :
    p ≤ ∑ t ∈ F \ M, p * volume.real (miss x dir p (rw' x v p θ w) t) + ∑ t ∈ M, p * volume.real (miss x dir p (rw' x v p θ w) t) / 2 +
      ∑ k ∈ K, ovt p w (cosSq (x v) (x (a k))) (cosSq (x v) (x (b k))) + ((M.card - 1 : ℕ) : ℝ) * (Γ / 2) := by
  classical
  let G : Finset (Finset V × Bool) := M.image fun t => (t, up t)
  have hG : ∀ g, g ∈ G ↔ g.1 ∈ M ∧ g.2 = up g.1 := by
    rintro ⟨t, c⟩
    simp only [G, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨s, hs, rfl, rfl⟩; exact ⟨hs, rfl⟩
    · rintro ⟨h1, h2⟩; exact ⟨t, h1, rfl, h2.symm⟩
  have HG := HM.gapped hG
  let bk := fun t => gap x dir pole p (rw' x v p θ w) t (h t) (!up t)
  let cl := fun k => (ActivePairs.arc x dir p (rw' x v p θ w (a k)) (a k) ∪ plus x v dir pole p θ w G (fun g => u g.1) h (A k) (a k)) ∩
        (ActivePairs.arc x dir p (rw' x v p θ w (b k)) (b k) ∪ plus x v dir pole p θ w G (fun g => u g.1) h (B k) (b k))
  have hp := R.p_pos
  have g0 := R.Γ_nonneg
  have mb : ∀ t, MeasurableSet (bk t) := fun t =>
    ((Finset.measurableSet_biUnion _ fun a _ => ActivePairs.arc_meas dir p _ a).compl).inter (half_meas _ _)
  -- the points of the circle
  have : ∃ Z : Set UnitAddCircle, Z.Finite ∧ (univ : Set UnitAddCircle) ⊆
      (((⋃ t ∈ F \ M, miss x dir p (rw' x v p θ w) t) ∪ ⋃ t ∈ M, bk t) ∪ ⋃ k ∈ K, cl k) ∪ Z := by
    choose Z z1 z2 using fun t => miss_sub (x := x) dir pole p (rw' x v p θ w) t (h t) (up t)
    refine ⟨⋃ t ∈ M, Z t, M.finite_toSet.biUnion fun t _ => z1 t, fun y _ => ?_⟩
    rcases cover (dir := dir) (pole := pole) R hx N HG y with ⟨t, ht, h1, h2⟩ | ⟨k, hk, hy⟩
    · by_cases tM : t ∈ M
      · rcases z2 t h1 with (h3 | h3) | h3
        · exact absurd h3 (h2 (up t) ((hG _).2 ⟨tM, rfl⟩))
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.2 ⟨t, tM, h3⟩)))
        · exact Or.inr (mem_iUnion₂.2 ⟨t, tM, h3⟩)
      · exact Or.inl (Or.inl (Or.inl (mem_iUnion₂.2 ⟨t, Finset.mem_sdiff.2 ⟨ht, tM⟩, h1⟩)))
    · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨k, hk, hy⟩))
  obtain ⟨Z, hZ, cov⟩ := this
  have c1 := vol_fin hZ cov
  rw [vol_univ] at c1
  have c2 := c1.trans ((vol_union _ _).trans (add_le_add ((vol_union _ _).trans (add_le_add (measureReal_biUnion_finset_le _ _) le_rfl))
    (measureReal_biUnion_finset_le _ _)))
  -- the contacts
  have ck : ∀ k ∈ K, ∃ ts : Finset V × Finset V, (k ∈ joined K a b A B u M → ts.1 ∈ M ∧ ts.2 ∈ M ∧ Joins a b A B u k ts.1 ts.2) ∧
      p * volume.real (cl k) ≤ ovt p w (cosSq (x v) (x (a k))) (cosSq (x v) (x (b k))) +
        if k ∈ joined K a b A B u M then p * volume.real (bk ts.1 ∩ bk ts.2) + Γ / 2 else 0 := by
    intro k hk
    obtain ⟨X, Y, hX, hY, sub⟩ := clash_cases (dir := dir) (pole := pole) (p := p) (θ := θ) (w := w) hx hF HG (N.orth k hk) (N.acta k hk) (N.actb k hk)
      (N.blockA k hk) (N.blockB k hk)
    have le := clash_le R hx hF hd HG (N.orth k hk) (N.acta k hk) (N.actb k hk) hX hY sub
    have triv : X ∩ Y = ∅ → ∃ ts : Finset V × Finset V, (k ∈ joined K a b A B u M → ts.1 ∈ M ∧ ts.2 ∈ M ∧ Joins a b A B u k ts.1 ts.2) ∧
        p * volume.real (cl k) ≤ ovt p w (cosSq (x v) (x (a k))) (cosSq (x v) (x (b k))) +
        if k ∈ joined K a b A B u M then p * volume.real (bk ts.1 ∩ bk ts.2) + Γ / 2 else 0 := by
      intro e
      rw [e, measureReal_empty, mul_zero, add_zero] at le
      by_cases j : k ∈ joined K a b A B u M
      · obtain ⟨t, ht, s, hs, J⟩ := (Finset.mem_filter.1 j).2
        refine ⟨(t, s), fun _ => ⟨ht, hs, J⟩, le.trans ?_⟩
        rw [ite_eq_left j]
        have : 0 ≤ p * volume.real (bk t ∩ bk s) := mul_nonneg hp.le measureReal_nonneg
        linarith
      · exact ⟨(∅, ∅), fun h => absurd h j, by rw [ite_eq_right j, add_zero]; exact le⟩
    rcases hX with rfl | ⟨g, hg, A1, e1, n1, S1, rfl⟩
    · exact triv (empty_inter _)
    rcases hY with rfl | ⟨g', hg', B1, e2, n2, S2, rfl⟩
    · exact triv (inter_empty _)
    obtain ⟨gM, g2⟩ := (hG g).1 hg
    obtain ⟨gM', g2'⟩ := (hG g').1 hg'
    have j : k ∈ joined K a b A B u M := Finset.mem_filter.2 ⟨hk, g.1, gM, g'.1, gM', A1, e1, B1, e2⟩
    refine ⟨(g.1, g'.1), fun _ => ⟨gM, gM', A1, e1, B1, e2⟩, le.trans (add_le_add le_rfl ?_)⟩
    rw [ite_eq_left j]
    obtain ⟨a', T⟩ := HG.trio hx hF hg
    obtain ⟨b', S⟩ := HG.trio hx hF hg'
    change u g.1 = a k at e1
    change u g'.1 = b k at e2
    have := free_blocked R hx hd T S (up := g.2) (up' := g'.2) (by rw [e1, e2]; exact N.orth k hk) (by rw [e2]; exact S1) (by rw [e1]; exact S2)
    rw [g2, g2'] at this
    rw [g2, g2']
    exact this
  choose! ts t1 t2 using ck
  have hJ : joined K a b A B u M ⊆ K := Finset.filter_subset _ _
  have c3 := union_add_inter (M := M) (S := bk) (fun t _ => mb t) (K := joined K a b A B u M) (f := fun k => (ts k).1) (g := fun k => (ts k).2)
    (fun k hk => (t1 k (hJ hk) hk).1) (fun k hk => (t1 k (hJ hk) hk).2.1) fun T hT hn => by
      refine le_trans (Nat.add_le_add_right (Finset.card_le_card fun k hk => ?_) 1) (thin T hT hn)
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hk
      exact Finset.mem_filter.2 ⟨hJ h1, _, h2, _, h3, (t1 k (hJ h1) h1).2.2⟩
  have c4 : ∑ k ∈ K, p * volume.real (cl k) ≤ ∑ k ∈ K, ovt p w (cosSq (x v) (x (a k))) (cosSq (x v) (x (b k))) +
      (p * ∑ k ∈ joined K a b A B u M, volume.real (bk (ts k).1 ∩ bk (ts k).2) + ((M.card - 1 : ℕ) : ℝ) * (Γ / 2)) := by
    refine (Finset.sum_le_sum t2).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [← Finset.sum_filter, show (K.filter fun k => k ∈ joined K a b A B u M) = joined K a b A B u M by
      ext k; rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hJ h, h⟩⟩, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
    rcases M.eq_empty_or_nonempty with e | e
    · have : joined K a b A B u M = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro k hk
        obtain ⟨t, ht, -⟩ := (Finset.mem_filter.1 hk).2
        rw [e] at ht; exact absurd ht (Finset.notMem_empty _)
      rw [this]; simp
    · have := thin M le_rfl e
      exact_mod_cast (by omega : (joined K a b A B u M).card ≤ M.card - 1)
  have c5 : ∑ t ∈ M, p * volume.real (bk t) ≤ ∑ t ∈ M, p * volume.real (miss x dir p (rw' x v p θ w) t) / 2 := by
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨u', T⟩ := HG.trio hx hF ((hG (t, up t)).2 ⟨ht, rfl⟩)
    have := mul_le_mul_of_nonneg_left (gap_half R hx hd T (!up t)) hp.le
    change p * volume.real (gap x dir pole p (rw' x v p θ w) t (h t) (!up t)) ≤ _
    linarith
  have c6 := mul_le_mul_of_nonneg_left c2 hp.le
  have c7 := mul_le_mul_of_nonneg_left c3 hp.le
  rw [← Finset.mul_sum] at c4 c5
  rw [← Finset.mul_sum]
  rw [mul_one, mul_add, mul_add] at c6
  rw [mul_add] at c7
  linarith

/-- **The general inequality**: one repair in each pair context of `M`.
`P = ∑ p ≤ (cost of the other bases) + (half the cost of the members of M) + m C + (|M| - 1) (∑ Γ) / 2`. -/
theorem repair_one (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hT : IsTable p w L B' C) (hS : IsSided p w θ Γ) {K : Finset κ}
    {a b : κ → V} {A B : κ → Finset V → Prop} (N : Net x v F Bl K a b A B) {M : Finset (Finset V)} {u : Finset V → V} {up : Finset V → Bool}
    {h : Finset V → V} (HM : Repairs x v F Bl M u up h) (thin : Thin K a b A B u M) [DecidableEq (Finset V)] [DecidablePred (Touched x v)] :
    ∑ i, p i ≤ ∑ t ∈ F \ M, (∑ i, p i - if Touched x v t then B' else L) + M.card * ((∑ i, p i - B') / 2) + K.card * C +
      ((M.card - 1 : ℕ) : ℝ) * ((∑ i, Γ i) / 2) := by
  obtain ⟨dir, pole, hd⟩ := exists_dirs hx v
  have row : ∀ i, p i ≤ ∑ t ∈ F \ M, p i * volume.real (miss x dir (p i) (rw' x v (p i) (θ i) (w i)) t) +
      ∑ t ∈ M, p i * volume.real (miss x dir (p i) (rw' x v (p i) (θ i) (w i)) t) / 2 +
      ∑ k ∈ K, ovt (p i) (w i) (cosSq (x v) (x (a k))) (cosSq (x v) (x (b k))) + ((M.card - 1 : ℕ) : ℝ) * (Γ i / 2) := by
    intro i
    rcases (hT.p_nonneg i).eq_or_lt with hp | hp
    · have n1 : ∀ c d, 0 ≤ ovt (p i) (w i) c d := fun c d => by unfold ovt; split_ifs; exacts [le_max_left _ _, le_rfl]
      have n2 := Finset.sum_nonneg fun k (_ : k ∈ K) => n1 (cosSq (x v) (x (a k))) (cosSq (x v) (x (b k)))
      have n3 : 0 ≤ ((M.card - 1 : ℕ) : ℝ) * (Γ i / 2) := mul_nonneg (Nat.cast_nonneg _) (by linarith [hS.Γ_nonneg i])
      simp only [← hp, zero_mul, zero_div, Finset.sum_const_zero] at n2 n3 ⊢
      linarith
    · exact row_bound hx hF hd (hS.row i hp) N HM thin
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
  simp only [Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (s := Finset.univ) (t := F \ M), Finset.sum_comm (s := Finset.univ) (t := M),
    Finset.sum_comm (s := Finset.univ) (t := K)] at hsum
  have mc := fun t ht => miss_cost hd.good hx hT hS (hF t ht).1 (hF t ht).2
  have s1 := Finset.sum_le_sum fun t (ht : t ∈ F \ M) => mc t (Finset.mem_sdiff.1 ht).1
  have s2 : ∑ t ∈ M, ∑ i, p i * volume.real (miss x dir (p i) (rw' x v (p i) (θ i) (w i)) t) / 2 ≤ M.card * ((∑ i, p i - B') / 2) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun t ht => ?_
    have := mc t (HM.mem t ht)
    have tt : Touched x v t := ⟨h t, HM.memh t ht, HM.h0 t ht⟩
    have e : (if Touched x v t then B' else L) = B' := ite_eq_left tt
    rw [← Finset.sum_div]
    split_ifs at this
    linarith
  have s3 : ∑ k ∈ K, ∑ i, ovt (p i) (w i) (cosSq (x v) (x (a k))) (cosSq (x v) (x (b k))) ≤ K.card * C := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    exact hT.contact _ _ ((cosSq_pos_iff hx _).2 (N.acta k hk)) ((cosSq_pos_iff hx _).2 (N.actb k hk))
      (cosSq_add_le (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero v) (N.orth k hk))
  rw [← Finset.mul_sum, ← Finset.sum_div] at hsum
  have s1' : ∑ t ∈ F \ M, ∑ i, p i * volume.real (miss x dir (p i) (rw' x v (p i) (θ i) (w i)) t) ≤
      ∑ t ∈ F \ M, (∑ i, p i - if Touched x v t then B' else L) := s1.trans (le_of_eq (Finset.sum_congr rfl fun t _ => by congr))
  linarith

/-- **Both gaps of one pair context** are repaired, by two rays or by one: its whole cost is saved, and there is no correction. -/
theorem repair_both (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t ∧ v ∉ t) (hT : IsTable p w L B' C) (hS : IsSided p w θ Γ) {K : Finset κ}
    {a b : κ → V} {A B : κ → Finset V → Prop} (N : Net x v F Bl K a b A B) {t : Finset V} (ht : t ∈ F) {h : V} (hh : h ∈ t)
    (h0 : ⟪x v, x h⟫_ℝ = 0) {u : Bool → V} (hu : ∀ up, u up ∈ t) (au : ∀ up, ⟪x v, x (u up)⟫_ℝ ≠ 0)
    (lk : ∀ up y, Bl t (u up) y → ¬Side x v h up y) [DecidableEq (Finset V)] [DecidablePred (Touched x v)] :
    ∑ i, p i ≤ ∑ s ∈ F.erase t, (∑ i, p i - if Touched x v s then B' else L) + K.card * C := by
  classical
  obtain ⟨dir, pole, hd⟩ := exists_dirs hx v
  let G : Finset (Finset V × Bool) := {(t, true), (t, false)}
  have hG : ∀ g, g ∈ G ↔ g.1 = t := by
    rintro ⟨s, c⟩
    simp only [G, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    cases c <;> simp
  have HG : Gapped x v F Bl G (fun g => u g.2) fun _ => h := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro g hg <;> have e := (hG g).1 hg
    exacts [e ▸ ht, e ▸ hu _, au _, e ▸ hh, h0, by rw [e]; exact lk g.2]
  have row : ∀ i, p i ≤ ∑ s ∈ F.erase t, p i * volume.real (miss x dir (p i) (rw' x v (p i) (θ i) (w i)) s) +
      ∑ k ∈ K, ovt (p i) (w i) (cosSq (x v) (x (a k))) (cosSq (x v) (x (b k))) := by
    intro i
    rcases (hT.p_nonneg i).eq_or_lt with hp | hp
    · have n1 : ∀ c d, 0 ≤ ovt (p i) (w i) c d := fun c d => by unfold ovt; split_ifs; exacts [le_max_left _ _, le_rfl]
      have n2 := Finset.sum_nonneg fun k (_ : k ∈ K) => n1 (cosSq (x v) (x (a k))) (cosSq (x v) (x (b k)))
      simp only [← hp, zero_mul, Finset.sum_const_zero] at n2 ⊢
      linarith
    have R := hS.row i hp
    generalize p i = q at *
    generalize θ i = ϑ at *
    generalize w i = wt at *
    let cl := fun k => (ActivePairs.arc x dir q (rw' x v q ϑ wt (a k)) (a k) ∪ plus x v dir pole q ϑ wt G (fun g => u g.2) (fun _ => h) (A k) (a k)) ∩
        (ActivePairs.arc x dir q (rw' x v q ϑ wt (b k)) (b k) ∪ plus x v dir pole q ϑ wt G (fun g => u g.2) (fun _ => h) (B k) (b k))
    have : ∃ Z : Set UnitAddCircle, Z.Finite ∧ (univ : Set UnitAddCircle) ⊆
        ((⋃ s ∈ F.erase t, miss x dir q (rw' x v q ϑ wt) s) ∪ ⋃ k ∈ K, cl k) ∪ Z := by
      obtain ⟨Z, z1, z2⟩ := miss_sub (x := x) dir pole q (rw' x v q ϑ wt) t h true
      refine ⟨Z, z1, fun y _ => ?_⟩
      rcases cover (dir := dir) (pole := pole) R hx N HG y with ⟨s, hs, h1, h2⟩ | ⟨k, hk, hy⟩
      · by_cases e : s = t
        · subst e
          rcases z2 h1 with (h3 | h3) | h3
          · exact absurd h3 (h2 true ((hG _).2 rfl))
          · exact absurd h3 (h2 false ((hG _).2 rfl))
          · exact Or.inr h3
        · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨s, Finset.mem_erase.2 ⟨e, hs⟩, h1⟩))
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨k, hk, hy⟩))
    obtain ⟨Z, hZ, cov⟩ := this
    have c1 := vol_fin hZ cov
    rw [vol_univ] at c1
    have c2 := mul_le_mul_of_nonneg_left (c1.trans ((vol_union _ _).trans (add_le_add (measureReal_biUnion_finset_le _ _)
      (measureReal_biUnion_finset_le _ _)))) hp.le
    rw [mul_one, mul_add, Finset.mul_sum, Finset.mul_sum] at c2
    refine c2.trans (add_le_add le_rfl (Finset.sum_le_sum fun k hk => ?_))
    obtain ⟨X, Y, hX, hY, sub⟩ := clash_cases (dir := dir) (pole := pole) (p := q) (θ := ϑ) (w := wt) hx hF HG (N.orth k hk) (N.acta k hk)
      (N.actb k hk) (N.blockA k hk) (N.blockB k hk)
    have le := clash_le R hx hF hd HG (N.orth k hk) (N.acta k hk) (N.actb k hk) hX hY sub
    have : X ∩ Y = ∅ := by
      rcases hX with rfl | ⟨g, hg, A1, e1, n1, S1, rfl⟩
      · exact empty_inter _
      rcases hY with rfl | ⟨g', hg', B1, e2, n2, S2, rfl⟩
      · exact inter_empty _
      exfalso
      rw [(hG g).1 hg] at n1
      exact n1 (e2 ▸ hu g'.2)
    rwa [this, measureReal_empty, mul_zero, add_zero] at le
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => row i
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ) (t := F.erase t), Finset.sum_comm (s := Finset.univ) (t := K)] at hsum
  refine hsum.trans (add_le_add ((Finset.sum_le_sum fun s hs => ?_).trans (le_of_eq (Finset.sum_congr rfl fun t _ => by congr))) ?_)
  · exact miss_cost hd.good hx hT hS (hF s (Finset.mem_of_mem_erase hs)).1 (hF s (Finset.mem_of_mem_erase hs)).2
  · rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_
    exact hT.contact _ _ ((cosSq_pos_iff hx _).2 (N.acta k hk)) ((cosSq_pos_iff hx _).2 (N.actb k hk))
      (cosSq_add_le (hx.ne_zero _) (hx.ne_zero _) (hx.ne_zero v) (N.orth k hk))
end

end TwoSidedRepairs
