import NineOff.Main

/-! # Three bases of interiors at multiplicity sum seven (math-model 092g) -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul Together mem_bases triangle third close base_eq NoSquare)
open CommonMate (extraDeg Extra)
open TwoHighStars (Interiors)
open OneCut (RayCritical)
open NineOff

namespace InteriorBases

variable {V : Type} [Fintype V] {x : V → E}

/-- **`k(v)`**: the bases that miss `v` and contain one of its neighbours. -/
noncomputable def touch (x : V → E) (v : V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => v ∉ t ∧ ∃ h ∈ t, (orthGraph x).Adj v h

/-- **The bases entirely of interiors**: no ray of them is at a right angle to an axis in `F`. -/
noncomputable def inner (x : V → E) (F : Finset V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => ∀ a ∈ t, ∀ v ∈ F, ¬(orthGraph x).Adj v a

/-- **The sides of the axis `v`**: disjoint from `F`, with a ray at a right angle to `v`. -/
noncomputable def sides (x : V → E) (F : Finset V) (v : V) : Finset (Finset V) := (bases (orthGraph x)).filter fun t => Disjoint t F ∧ ∃ h ∈ t, (orthGraph x).Adj v h

/-- **One run of 092g**, key `abc`, `g`: no critical system of 29 rays with fourteen bases has a base with the multiplicities `a, b, c` and exactly `g` bases entirely of interiors. -/
def Run (a b c g : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] (x : V → E), RayCritical x → Fintype.card V = 29 → numB x = 14 → ∀ u v w, {u, v, w} ∈ bases (orthGraph x) →
    mul (orthGraph x) u = a → mul (orthGraph x) v = b → mul (orthGraph x) w = c → (inner x {u, v, w}).card ≠ g

/-- **The nine runs of 092g.** -/
structure Runs : Prop where
  r331 : ∀ g ≤ 2, Run 3 3 1 g
  r322 : ∀ g ≤ 2, Run 3 2 2 g
  r421 : ∀ g ≤ 2, Run 4 2 1 g

/-- A base disjoint from `F` is a side of at most one axis. -/
theorem one_side (h : IsKS x) {F t : Finset V} (hF : F ∈ bases (orthGraph x)) (ht : t ∈ bases (orthGraph x)) (d : Disjoint t F) {u v a b : V} (hu : u ∈ F) (hv : v ∈ F) (ha : a ∈ t) (hb : b ∈ t)
    (ua : (orthGraph x).Adj u a) (vb : (orthGraph x).Adj v b) : u = v := by
  by_contra n
  have aF := Finset.disjoint_left.1 d ha
  have uv := (mem_bases.1 hF).1 u hu v hv n
  by_cases e : a = b
  · subst e; exact aF (close (sq h) hF hu hv n ua.symm vb.symm)
  · have ab := (mem_bases.1 ht).1 a ha b hb e
    have ub : u ≠ b := fun q => Finset.disjoint_left.1 d hb (q ▸ hu)
    have av : a ≠ v := fun q => aF (q ▸ hv)
    exact sq h u a b v ub av ua ab vb.symm uv.symm

/-- **`k(v) = (r(u) - 1) + (r(w) - 1) + s(v)`**: the bases on the other axes, and the sides of `v`.  With sum seven this is `5 - r(v) + s(v)`. -/
theorem touch_card (h : IsKS x) {F : Finset V} (hF : F ∈ bases (orthGraph x)) {v : V} (hv : v ∈ F) :
    (touch x v).card + 2 = ∑ u ∈ F.erase v, mul (orthGraph x) u + (sides x F v).card := by
  have e : touch x v = ((F.erase v).biUnion fun u => ((bases (orthGraph x)).filter fun t => u ∈ t).erase F) ∪ sides x F v := by
    ext t
    simp only [touch, sides, Finset.mem_union, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨ht, vt, a, ha, va⟩
      by_cases d : Disjoint t F
      · exact Or.inr ⟨ht, d, a, ha, va⟩
      · obtain ⟨u, ut, uF⟩ := Finset.not_disjoint_iff.1 d
        exact Or.inl ⟨u, ⟨fun q => vt (q ▸ ut), uF⟩, fun q => vt (q ▸ hv), ht, ut⟩
    · rintro (⟨u, ⟨uv, uF⟩, n, ht, ut⟩ | ⟨ht, d, a, ha, va⟩)
      · have vu := (mem_bases.1 hF).1 v hv u uF (Ne.symm uv)
        exact ⟨ht, fun vt => n (base_eq (sq h) ht hF vu.1 vt ut hv uF), u, ut, vu⟩
      · exact ⟨ht, fun vt => Finset.disjoint_left.1 d vt hv, a, ha, va⟩
  rw [e, Finset.card_union_of_disjoint, Finset.card_biUnion]
  · have : ∀ u ∈ F.erase v, (((bases (orthGraph x)).filter fun t => u ∈ t).erase F).card + 1 = mul (orthGraph x) u := fun u hu => by
      rw [mul_eq]
      exact Finset.card_erase_add_one (Finset.mem_filter.2 ⟨hF, (Finset.mem_erase.1 hu).2⟩)
    have c : (F.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, (mem_bases.1 hF).2]
    have s : ∑ u ∈ F.erase v, ((((bases (orthGraph x)).filter fun t => u ∈ t).erase F).card + 1) = ∑ u ∈ F.erase v, mul (orthGraph x) u := Finset.sum_congr rfl this
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, c] at s
    omega
  · intro u hu w hw n
    have hu := (Finset.mem_erase.1 hu).2; have hw := (Finset.mem_erase.1 hw).2
    refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨t0, t1⟩ := Finset.mem_erase.1 h1
    obtain ⟨-, t2⟩ := Finset.mem_erase.1 h2
    obtain ⟨t1, t3⟩ := Finset.mem_filter.1 t1
    exact t0 (base_eq (sq h) t1 hF n t3 (Finset.mem_filter.1 t2).2 hu hw)
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨u, hu, h1⟩ := Finset.mem_biUnion.1 h1
    exact Finset.disjoint_left.1 (Finset.mem_filter.1 h2).2.1 (Finset.mem_filter.1 (Finset.mem_erase.1 h1).2).2 (Finset.mem_erase.1 hu).2

/-- **The bases disjoint from `F` are the sides and those entirely of interiors.** -/
theorem inner_card (h : IsKS x) {F : Finset V} (hF : F ∈ bases (orthGraph x)) :
    (inner x F).card + ∑ v ∈ F, (sides x F v).card = ((bases (orthGraph x)).filter fun t => Disjoint t F).card := by
  have e : (bases (orthGraph x)).filter (fun t => Disjoint t F) = inner x F ∪ F.biUnion (sides x F) := by
    ext t
    simp only [inner, sides, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨ht, d⟩
      by_cases k : ∀ a ∈ t, ∀ v ∈ F, ¬(orthGraph x).Adj v a
      · exact Or.inl ⟨ht, k⟩
      · push Not at k
        obtain ⟨a, ha, v, hv, va⟩ := k
        exact Or.inr ⟨v, hv, ht, d, a, ha, va⟩
    · rintro (⟨ht, k⟩ | ⟨v, hv, ht, d, -⟩)
      · refine ⟨ht, Finset.disjoint_left.2 fun a ha aF => ?_⟩
        obtain ⟨b, hb, n, -⟩ := third hF a a
        exact k a ha b hb ((mem_bases.1 hF).1 b hb a aF n)
      · exact ⟨ht, d⟩
  rw [e, Finset.card_union_of_disjoint, Finset.card_biUnion]
  · intro u hu v hv n
    refine Finset.disjoint_left.2 fun t h1 h2 => n ?_
    obtain ⟨ht, d, a, ha, ua⟩ := Finset.mem_filter.1 h1
    obtain ⟨-, -, b, hb, vb⟩ := Finset.mem_filter.1 h2
    exact one_side h hF ht d hu hv ha hb ua vb
  · refine Finset.disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨v, hv, h2⟩ := Finset.mem_biUnion.1 h2
    obtain ⟨-, -, a, ha, va⟩ := Finset.mem_filter.1 h2
    exact (Finset.mem_filter.1 h1).2 a ha v hv va

/-- **`k(x) + k(y) + k(z) + g = T + (r(x) + r(y) + r(z)) - 4`**, at every base of every system. -/
theorem touch_sum (h : IsKS x) {F : Finset V} (hF : F ∈ bases (orthGraph x)) :
    ∑ v ∈ F, (touch x v).card + (inner x F).card + 4 = numB x + ∑ v ∈ F, mul (orthGraph x) v := by
  have h1 := inner_card h hF
  have h2 := count_base h hF
  have h3 : ∑ v ∈ F, ((touch x v).card + 2) = ∑ v ∈ F, (∑ u ∈ F.erase v, mul (orthGraph x) u + (sides x F v).card) := Finset.sum_congr rfl fun v hv => touch_card h hF hv
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, (mem_bases.1 hF).2, smul_eq_mul] at h3
  have h4 : ∑ v ∈ F, ∑ u ∈ F.erase v, mul (orthGraph x) u + ∑ v ∈ F, mul (orthGraph x) v = 3 * ∑ v ∈ F, mul (orthGraph x) v := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun v hv => Finset.sum_erase_add _ _ hv, Finset.sum_const, (mem_bases.1 hF).2, smul_eq_mul]
  omega

/-- **The counts of section 1**: 29 rays, fourteen bases, sum seven.  Each axis has `k = 5 - r + s` and at most three sides; `g = 17 - Σ k`; and the axes have together at most three extra
neighbours. -/
theorem counts (C : Cited) (h : IsKS x) (h29 : Fintype.card V = 29) (hT : numB x = 14) {F : Finset V} (hF : F ∈ bases (orthGraph x)) (h7 : ∑ v ∈ F, mul (orthGraph x) v = 7) :
    (∀ v ∈ F, (touch x v).card + mul (orthGraph x) v = 5 + (sides x F v).card ∧ (sides x F v).card ≤ 3) ∧ (inner x F).card + ∑ v ∈ F, (touch x v).card = 17 ∧
    ∑ v ∈ F, extraDeg (orthGraph x) v ≤ 3 := by
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · have h1 := touch_card h hF hv
    have h2 := Finset.sum_erase_add F (mul (orthGraph x)) hv
    refine ⟨by omega, ?_⟩
    -- six bases are untouched at `v`; none of them contains an axis
    have h6 := C.plane x h (by omega) (x v) (h.ne_zero v)
    have h9 := count_base h hF
    have sub : QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) (x v) ∪ sides x F v ⊆ (bases (orthGraph x)).filter fun t => Disjoint t F := by
      intro t ht
      rcases Finset.mem_union.1 ht with ht | ht
      · obtain ⟨t1, t2⟩ := QuadrantSwitches.mem_untouched.1 ht
        have t1 : t ∈ bases (orthGraph x) := t1
        refine Finset.mem_filter.2 ⟨t1, Finset.disjoint_left.2 fun a ha aF => ?_⟩
        by_cases e : a = v
        · obtain ⟨d, hd, d1, -⟩ := third t1 v v
          exact t2 d hd ((mem_bases.1 t1).1 v (e ▸ ha) d hd d1.symm).2
        · exact t2 a ha ((mem_bases.1 hF).1 v hv a aF (Ne.symm e)).2
      · obtain ⟨t1, t2, -⟩ := Finset.mem_filter.1 ht
        exact Finset.mem_filter.2 ⟨t1, t2⟩
    have dis : Disjoint (QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) (x v)) (sides x F v) := by
      refine Finset.disjoint_left.2 fun t h1 h2 => ?_
      obtain ⟨-, -, d, hd, a⟩ := Finset.mem_filter.1 h2
      exact (QuadrantSwitches.mem_untouched.1 h1).2 d hd a.2
    have := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at this
    omega
  · have := touch_sum h hF; omega
  · have h1 := TwoHighStars.degree_bound C.interiors h (by omega) hF
    have h2 := Finset.sum_le_sum fun v (_ : v ∈ F) => degree_ge h v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    omega

set_option maxHeartbeats 1000000 in
/-- **The theorem of 092g.**  At a base with multiplicity sum seven at least three bases consist of interiors; equivalently `k(x) + k(y) + k(z) ≤ 14`. -/
theorem three_interior (C : Cited) (R : Runs) (hc : RayCritical x) (h29 : Fintype.card V = 29) (hT : numB x = 14) {F : Finset V} (hF : F ∈ bases (orthGraph x))
    (h7 : ∑ v ∈ F, mul (orthGraph x) v = 7) : 3 ≤ (inner x F).card ∧ ∑ v ∈ F, (touch x v).card ≤ 14 := by
  have h := hc.ks
  have eq := (counts C h h29 hT hF h7).2.1
  suffices s : 3 ≤ (inner x F).card from ⟨s, by omega⟩
  by_contra hn
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (mem_bases.1 hF).2
  rw [Finset.sum_insert (by simp [uv, uw]), Finset.sum_pair vw] at h7
  have lu := one_le hc u; have lv := one_le hc v; have lw := one_le hc w
  have cu := ten C h (by omega) u; have cv := ten C h (by omega) v; have cw := ten C h (by omega) w
  have p1 : ({u, w, v} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p2 : ({v, u, w} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p3 : ({v, w, u} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p4 : ({w, u, v} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have p5 : ({w, v, u} : Finset V) = {u, v, w} := by ext z; simp; tauto
  have g2 : (inner x {u, v, w}).card ≤ 2 := by omega
  have go : ∀ a b c, Run a b c (inner x {u, v, w}).card → ∀ p q r, ({p, q, r} : Finset V) = {u, v, w} → mul (orthGraph x) p = a → mul (orthGraph x) q = b → mul (orthGraph x) r = c → False :=
    fun a b c H p q r e h1 h2 h3 => H x hc h29 hT p q r (by rw [e]; exact hF) h1 h2 h3 (by rw [e])
  have k1 := go _ _ _ (R.r331 _ g2); have k2 := go _ _ _ (R.r322 _ g2); have k3 := go _ _ _ (R.r421 _ g2)
  have a1 := k1 u v w rfl; have a2 := k1 u w v p1; have a3 := k1 v w u p3
  have b1 := k2 u v w rfl; have b2 := k2 v u w p2; have b3 := k2 w u v p4
  have c1 := k3 u v w rfl; have c2 := k3 u w v p1; have c3 := k3 v u w p2; have c4 := k3 v w u p3; have c5 := k3 w u v p4; have c6 := k3 w v u p5
  clear k1 k2 k3 go eq g2 hn
  generalize mul (orthGraph x) u = ru at *
  generalize mul (orthGraph x) v = rv at *
  generalize mul (orthGraph x) w = rw' at *
  have : ru ≤ 4 := by omega
  have : rv ≤ 4 := by omega
  obtain rfl : rw' = 7 - ru - rv := by omega
  interval_cases ru <;> interval_cases rv <;> simp at * <;> omega

end InteriorBases
