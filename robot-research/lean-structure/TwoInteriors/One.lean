import TwoInteriors.Zero

/-! # Section 2: six blockers and one interior -/

open scoped InnerProductSpace
open Classical TriangleRules
open TwoThreefold (bases mul triangle)
open OneCut (RayCritical)
open LooseFull (base_adj base_card base_eq mem_of_two Thin Flat)
open InteriorChoice
open StarFilling (Octant Axes)

namespace TwoInteriors

variable {V : Type} [Fintype V] {x : V → E} {S F : Finset V} {D : V}

theorem sgn {r : ℝ} (h : r ≠ 0) : ∃ p : ℝ, p ^ 2 = 1 ∧ 0 < p * r := by
  rcases lt_or_gt_of_ne h with k | k
  · exact ⟨-1, by norm_num, by linarith⟩
  · exact ⟨1, by norm_num, by linarith⟩

theorem isym (a b : V) : ⟪x a, x b⟫_ℝ = ⟪x b, x a⟫_ℝ := real_inner_comm _ _

/-- **064p**: the base that a closed octant misses. -/
theorem miss (h : IsKS x) (c : Choice x S F) {e f g : V} (hF : F = {e, f, g}) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) {p q : ℝ} (hp : p ^ 2 = 1) (hq : q ^ 2 = 1) :
    ∃ t ∈ bases (orthGraph x), Disjoint t F ∧ t ≠ F ∧ (∀ v ∈ t, v ∉ Octant x e f g p q) ∧ (∀ v ∈ t, ⟪x v, x f⟫_ℝ ≠ 0 ∧ ⟪x v, x g⟫_ℝ ≠ 0) ∧
      ∀ v ∈ t, ⟪x v, x e⟫_ℝ = 0 → 0 < p * q * (⟪x v, x f⟫_ℝ * ⟪x v, x g⟫_ℝ) := by
  have A := axes h (hF ▸ c.base) ef eg fg
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, hu, hv, hw⟩ := h.uncolourable (Octant x e f g p q) (StarFilling.octant_free A hp hq)
  have t : ({u, v, w} : Finset V) ∈ bases (orthGraph x) := triangle ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩
  have B : Exchange.IsBase x {u, v, w} := SimpleGraph.mem_cliqueFinset_iff.1 t
  have out : ∀ a ∈ ({u, v, w} : Finset V), a ∉ Octant x e f g p q := fun a ha k => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    exacts [hu k, hv k, hw k]
  generalize ({u, v, w} : Finset V) = t₀ at t B out
  have hit : ¬StarFilling.Hits (Octant x e f g p q) t₀ := by rintro ⟨a, ha, k⟩; exact out a ha k
  have pf : ∀ a ∈ t₀, ⟪x a, x f⟫_ℝ ≠ 0 := fun a ha k => hit (StarFilling.octant_side A hp hq B ha k)
  have pg : ∀ a ∈ t₀, ⟪x a, x g⟫_ℝ ≠ 0 := fun a ha k => hit (by rw [Octant.swap]; exact StarFilling.octant_side A.swap hq hp B ha k)
  have dis : Disjoint t₀ F := by
    rw [Finset.disjoint_left]; intro a ha aF
    rw [hF] at aF
    simp only [Finset.mem_insert, Finset.mem_singleton] at aF
    rcases aF with rfl | rfl | rfl
    exacts [pf _ ha A.ef, pg _ ha A.fg, pf _ ha ((isym _ _).trans A.fg)]
  refine ⟨t₀, t, dis, fun k => ?_, out, fun a ha => ⟨pf a ha, pg a ha⟩, fun a ha k => ?_⟩
  · rw [k, Finset.disjoint_self_iff_empty, hF] at dis
    exact Finset.insert_ne_empty _ _ dis
  · by_contra no
    have p0 : p ≠ 0 := fun k => by rw [k] at hp; norm_num at hp
    have q0 : q ≠ 0 := fun k => by rw [k] at hq; norm_num at hq
    exact hit (StarFilling.octant_opposite A hp hq B ha k (lt_of_le_of_ne (not_lt.1 no) (mul_ne_zero (mul_ne_zero p0 q0) (mul_ne_zero (pf a ha) (pg a ha)))))

/-- An axis and the two others. -/
theorem frame_at (hF : F ∈ bases (orthGraph x)) {a : V} (aF : a ∈ F) : ∃ f g, F = {a, f, g} ∧ a ≠ f ∧ a ≠ g ∧ f ≠ g := by
  obtain ⟨f, fF, fa⟩ := Finset.exists_mem_ne (by rw [base_card hF]; norm_num : 1 < F.card) a
  obtain ⟨g, gF, ga, gf⟩ := third hF fa.symm
  exact ⟨f, g, eq_triple hF fa.symm ga.symm gf.symm aF fF gF, fa.symm, ga.symm, gf.symm⟩

/-- One frame is enough for `Positive`. -/
theorem positive_of (h : IsKS x) (hF : F ∈ bases (orthGraph x)) {s e f g : V} (sF : s ∉ F) (e1 : F = {e, f, g}) (es : (orthGraph x).Adj e s)
    (p : 0 < (⟪x D, x f⟫_ℝ * ⟪x D, x g⟫_ℝ) * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ)) : Positive x F D s := by
  intro e' f' g' e2 ef eg fg es'
  have m : e' ∈ F := by rw [e2]; simp
  have m1 : e ∈ F := by rw [e1]; simp
  obtain rfl := one_axis h hF m m1 sF es' es
  have f1 : f' ∈ F := by rw [e2]; simp
  have g1 : g' ∈ F := by rw [e2]; simp
  rw [e1] at f1 g1
  simp only [Finset.mem_insert, Finset.mem_singleton] at f1 g1
  rcases f1 with k | rfl | rfl
  · exact absurd k.symm ef
  · rcases g1 with k | k | rfl
    exacts [absurd k.symm eg, absurd k.symm fg, p]
  · rcases g1 with k | rfl | k
    · exact absurd k.symm eg
    · rw [mul_comm ⟪x D, x f'⟫_ℝ, mul_comm ⟪x s, x f'⟫_ℝ]; exact p
    · exact absurd k.symm fg

/-- The situation of section 2. -/
structure Sit (x : V → E) (S F : Finset V) (D : V) : Prop where
  crit : RayCritical x
  flat : Flat x
  choice : Choice x S F
  mem : D ∈ S
  interior : D ∈ interiors x F
  blockers : ∀ s ∈ S, s ≠ D → ∃ a ∈ F, (orthGraph x).Adj a s

section
variable (I : Sit x S F D)
include I

theorem Sit.le2 (v : V) : mul (orthGraph x) v ≤ 2 := by have := I.flat.once_or_twice v; omega

theorem Sit.int {a : V} (aF : a ∈ F) : ¬(orthGraph x).Adj a D := fun k => (Finset.mem_filter.1 I.interior).2 a aF k.2

theorem Sit.dis {t : Finset V} (ht : t ∈ bases (orthGraph x)) (Dt : D ∈ t) : Disjoint t F := Finset.disjoint_left.2 fun a at' aF =>
  I.int aF (base_adj ht at' Dt fun k => I.choice.misses D I.mem (k ▸ aF))

theorem Sit.neF {t : Finset V} (ht : t ∈ bases (orthGraph x)) (d : Disjoint t F) : t ≠ F := fun k => by
  rw [k, Finset.disjoint_self_iff_empty] at d
  have := base_card I.choice.base; rw [d] at this; simp at this

/-- A ray that is no axis, not in `S` and not interior is a mate. -/
theorem Sit.mate {v : V} (h1 : v ∉ F) (h2 : v ∉ S) (h3 : v ∉ interiors x F) : v ∈ matesOf x S F := by
  simp only [interiors, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at h3
  obtain ⟨a, aF, k⟩ := h3
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, a, aF, fun q => h1 (q ▸ aF), k⟩

/-- A base with a mate is an old pair or a side at `D`. -/
theorem Sit.mate_base {m : V} (hm : m ∈ matesOf x S F) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (mt : m ∈ t) : t ∈ old x F ∨ D ∈ t ∧ t ∈ sides x F := by
  obtain ⟨-, mF, mS, a, aF, am⟩ := Finset.mem_filter.1 hm
  have nF : t ≠ F := fun k => mF (k ▸ mt)
  by_cases d : Disjoint t F
  · right
    obtain ⟨s, sS, st⟩ := I.choice.meets t ht nF
    by_cases e : s = D
    · exact ⟨e ▸ st, Finset.mem_filter.2 ⟨ht, d⟩⟩
    · obtain ⟨b, bF, bs⟩ := I.blockers s sS e
      exact absurd am.2 ((Finset.mem_filter.1 (side_rule I.crit.ks I.choice.base ht d bF st mt (fun k => mS (k ▸ sS)) bs)).2 a aF)
  · exact Or.inl (Finset.mem_filter.2 ⟨ht, nF, d⟩)

theorem Sit.pairs {t : Finset V} (ht : t ∈ old x F) : ∃ a ∈ F, ∃ s ∈ S, ∃ m ∈ matesOf x S F, s ≠ D ∧ t = {a, s, m} ∧ (orthGraph x).Adj a s := by
  have hK := I.crit.ks
  obtain ⟨hB, tF, nd⟩ := Finset.mem_filter.1 ht
  rw [Finset.not_disjoint_iff] at nd
  obtain ⟨a, at', aF⟩ := nd
  obtain ⟨s, sS, st⟩ := I.choice.meets t hB tF
  have as' : a ≠ s := fun k => I.choice.misses s sS (k ▸ aF)
  obtain ⟨m, hm, ma, ms⟩ := third hB as'
  have am := base_adj hB at' hm ma.symm
  have mM : m ∈ matesOf x S F := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun k => tF (base_eq (thin hK) hB I.choice.base ma.symm at' hm aF k), fun k => ms (I.choice.one hB k sS hm st), a, aF, am⟩
  exact ⟨a, aF, s, sS, m, mM, fun k => Finset.disjoint_left.1 (I.dis hB (k ▸ st)) at' aF, eq_triple hB as' ma.symm ms.symm at' st hm, base_adj hB at' st as'⟩

/-- Two different old pairs have no common ray. -/
theorem Sit.apart {t t' : Finset V} (ht : t ∈ old x F) (ht' : t' ∈ old x F) (n : t ≠ t') : Disjoint t t' := by
  have hG := thin I.crit.ks
  refine Finset.disjoint_left.2 fun v v1 v2 => ?_
  obtain ⟨hB, tF, nd⟩ := Finset.mem_filter.1 ht
  obtain ⟨hB', tF', nd'⟩ := Finset.mem_filter.1 ht'
  rw [Finset.not_disjoint_iff] at nd nd'
  obtain ⟨a, a1, aF⟩ := nd; obtain ⟨b, b1, bF⟩ := nd'
  have ab : a = b := by
    by_cases vF : v ∈ F
    · have h1 : a = v := by by_contra k; exact tF (base_eq hG hB I.choice.base k a1 v1 aF vF)
      have h2 : b = v := by by_contra k; exact tF' (base_eq hG hB' I.choice.base k b1 v2 bF vF)
      exact h1.trans h2.symm
    · exact one_axis I.crit.ks I.choice.base aF bF vF (base_adj hB a1 v1 fun k => vF (k ▸ aF)) (base_adj hB' b1 v2 fun k => vF (k ▸ bF))
  subst ab
  have : 3 ≤ mul (orthGraph x) a := by
    rw [LooseFull.mul_eq, ← Finset.card_eq_three.2 ⟨t, t', F, n, tF, tF', rfl⟩]
    refine Finset.card_le_card fun u hu => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    exacts [Finset.mem_filter.2 ⟨hB, a1⟩, Finset.mem_filter.2 ⟨hB', b1⟩, Finset.mem_filter.2 ⟨I.choice.base, aF⟩]
  have := I.le2 a; omega

theorem Sit.side {t : Finset V} (ht : t ∈ sides x F) : ∃ y ∈ interiors x F, y ≠ D ∧ y ∈ t ∧ ((∃ s ∈ S, s ≠ D ∧ ∃ z ∈ interiors x F, z ≠ D ∧ t = {s, y, z} ∧ y ≠ z) ∨
    (∃ m ∈ matesOf x S F, t = {D, m, y}) ∨ ∃ z ∈ interiors x F, z ≠ D ∧ t = {D, y, z} ∧ y ≠ z) := by
  have hK := I.crit.ks
  obtain ⟨hB, d⟩ := Finset.mem_filter.1 ht
  obtain ⟨s, sS, st⟩ := I.choice.meets t hB (I.neF hB d)
  obtain ⟨y, yt, ys⟩ := Finset.exists_mem_ne (by rw [base_card hB]; norm_num : 1 < t.card) s
  obtain ⟨z, zt, zs, zy⟩ := third hB ys.symm
  have T := eq_triple hB ys.symm zs.symm zy.symm st yt zt
  have nS : ∀ {v}, v ∈ t → v ≠ s → v ∉ S := fun v1 n k => n (I.choice.one hB k sS v1 st)
  have nD : ∀ {v}, v ∈ t → v ≠ s → v ≠ D := fun v1 n k => nS v1 n (k ▸ I.mem)
  by_cases e : s = D
  · subst e
    have mt : ∀ {v}, v ∈ t → v ≠ s → v ∉ interiors x F → v ∈ matesOf x S F := fun v1 n k => I.mate (Finset.disjoint_left.1 d v1) (nS v1 n) k
    by_cases y1 : y ∈ interiors x F
    · refine ⟨y, y1, ys, yt, Or.inr ?_⟩
      by_cases z1 : z ∈ interiors x F
      · exact Or.inr ⟨z, z1, zs, T, zy.symm⟩
      · exact Or.inl ⟨z, mt zt zs z1, by rw [T]; congr 1; exact Finset.pair_comm _ _⟩
    · have ym := mt yt ys y1
      obtain ⟨-, -, -, a, aF, ay⟩ := Finset.mem_filter.1 ym
      exact ⟨z, side_rule hK I.choice.base hB d aF yt zt zy.symm ay, zs, zt, Or.inr (Or.inl ⟨y, ym, T⟩)⟩
  · obtain ⟨a, aF, as⟩ := I.blockers s sS e
    exact ⟨y, side_rule hK I.choice.base hB d aF st yt ys.symm as, nD yt ys, yt, Or.inl ⟨s, sS, e, z, side_rule hK I.choice.base hB d aF st zt zs.symm as, nD zt zs, T, zy.symm⟩⟩

/-- A fresh normal is compatible with every blocker. -/
theorem Sit.fresh_indep {m s : V} (hm : m ∈ fresh x S F) (sS : s ∈ S) (n : s ≠ D) : ¬(orthGraph x).Adj m s := fun k => by
  obtain ⟨hm, fr⟩ := Finset.mem_filter.1 hm
  obtain ⟨-, mF, mS, a, aF, am⟩ := Finset.mem_filter.1 hm
  obtain ⟨b, bF, bs⟩ := I.blockers s sS n
  have sF := I.choice.misses s sS
  by_cases ab : a = b
  · subst ab
    refine fr {a, s, m} (Finset.mem_filter.2 ⟨SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨bs, am, k.symm⟩), fun q => sF (q ▸ by simp), ?_⟩) (by simp)
    rw [Finset.not_disjoint_iff]; exact ⟨a, by simp, aF⟩
  · have := LooseFull.one_normal I.crit.ks (fun q => sF (q ▸ aF) : a ≠ s) (base_adj I.choice.base aF bF ab) am bs.symm k.symm
    exact mF (this ▸ bF)

/-- **A private `D` has no fresh normal**: otherwise replace `D` by it. -/
theorem Sit.twice (O : OneInterior) {m : V} (hm : m ∈ fresh x S F) {t : Finset V} (ht : t ∈ bases (orthGraph x)) (Dt : D ∈ t) (mt : m ∈ t) : mul (orthGraph x) D = 2 := by
  refine (I.flat.once_or_twice D).resolve_left fun d1 => ?_
  have hm' := hm
  obtain ⟨-, mF, mS, a, aF, am⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hm).1
  have mem : ∀ v, v ∈ insert m (S.erase D) ↔ v = m ∨ v ≠ D ∧ v ∈ S := fun v => by rw [Finset.mem_insert, Finset.mem_erase]
  have c' : Choice x (insert m (S.erase D)) F := by
    refine ⟨?_, I.choice.base, fun v hv w hw k => ?_, fun t' ht' n => ?_, fun v hv => ?_⟩
    · rw [Finset.card_insert_of_notMem fun k => mS (Finset.mem_of_mem_erase k), Finset.card_erase_of_mem I.mem, I.choice.seven]
    · rcases (mem v).1 hv with rfl | ⟨v1, v2⟩ <;> rcases (mem w).1 hw with rfl | ⟨w1, w2⟩
      · exact k.ne rfl
      · exact I.fresh_indep hm' w2 w1 k
      · exact I.fresh_indep hm' v2 v1 k.symm
      · exact I.choice.indep v v2 w w2 k
    · obtain ⟨s, sS, st⟩ := I.choice.meets t' ht' n
      by_cases e : s = D
      · refine ⟨m, (mem m).2 (Or.inl rfl), ?_⟩
        rw [LooseFull.mul_eq] at d1
        rw [Finset.card_le_one.1 d1.le t' (Finset.mem_filter.2 ⟨ht', e ▸ st⟩) t (Finset.mem_filter.2 ⟨ht, Dt⟩)]; exact mt
      · exact ⟨s, (mem s).2 (Or.inr ⟨e, sS⟩), st⟩
    · rcases (mem v).1 hv with rfl | ⟨-, v2⟩
      exacts [mF, I.choice.misses v v2]
  obtain ⟨s, sS, si⟩ := O V x I.crit.ks (by rw [I.flat.order]; norm_num) I.le2 _ F c'
  have si := (Finset.mem_filter.1 si).2
  rcases (mem s).1 sS with rfl | ⟨s1, s2⟩
  · exact si a aF am.2
  · obtain ⟨b, bF, bs⟩ := I.blockers s s2 s1; exact si b bF bs.2

theorem Sit.link (O : OneInterior) {t : Finset V} (ht : t ∈ sides x F) (Dt : D ∈ t) {m : V} (hm : m ∈ matesOf x S F) (mt : m ∈ t) :
    (∃ a ∈ F, ∃ s ∈ S, s ≠ D ∧ {a, s, m} ∈ old x F ∧ (orthGraph x).Adj a s ∧ Positive x F D s) ∨ m ∈ fresh x S F ∧ mul (orthGraph x) m = 1 ∧ mul (orthGraph x) D = 2 := by
  have hK := I.crit.ks
  have hB := (Finset.mem_filter.1 ht).1
  have mS := (Finset.mem_filter.1 hm).2.2.1
  have mF := (Finset.mem_filter.1 hm).2.1
  have Dm : (orthGraph x).Adj D m := base_adj hB Dt mt fun k => mS (k ▸ I.mem)
  by_cases fr : m ∈ fresh x S F
  · refine Or.inr ⟨fr, (I.flat.once_or_twice m).resolve_right fun m2 => ?_, I.twice O fr hB Dt mt⟩
    rw [LooseFull.mul_eq] at m2
    obtain ⟨A, B, AB, e⟩ := Finset.card_eq_two.1 m2
    have mA := Finset.mem_filter.1 (e ▸ Finset.mem_insert_self A {B})
    have mB := Finset.mem_filter.1 (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self B))
    have all : ∀ A ∈ bases (orthGraph x), m ∈ A → D ∈ A := fun A hA mA => ((I.mate_base hm hA mA).resolve_left fun k => (Finset.mem_filter.1 fr).2 A k mA).1
    exact AB (base_eq (thin hK) mA.1 mB.1 Dm.ne (all A mA.1 mA.2) mA.2 (all B mB.1 mB.2) mB.2)
  · left
    simp only [fresh, Finset.mem_filter, hm, true_and, not_forall, not_not] at fr
    obtain ⟨t', ht', mt'⟩ := fr
    obtain ⟨a, aF, s, sS, m', hm', sD, e, as⟩ := I.pairs ht'
    have mm : m = m' := by
      rw [e] at mt'
      simp only [Finset.mem_insert, Finset.mem_singleton] at mt'
      rcases mt' with rfl | rfl | k
      exacts [absurd aF mF, absurd sS mS, k]
    subst mm
    have hB' := (Finset.mem_filter.1 ht').1
    have am : (orthGraph x).Adj a m := base_adj hB' (by rw [e]; simp) (by rw [e]; simp) fun k => mF (k ▸ aF)
    have sm : (orthGraph x).Adj s m := base_adj hB' (by rw [e]; simp) (by rw [e]; simp) fun k => mS (k ▸ sS)
    refine ⟨a, aF, s, sS, sD, e ▸ ht', as, ?_⟩
    obtain ⟨f, g, hF, af, ag, fg⟩ := frame_at I.choice.base aF
    refine positive_of hK I.choice.base (I.choice.misses s sS) hF as ?_
    have A := axes hK (hF ▸ I.choice.base) af ag fg
    obtain ⟨k₁, k₂, k₃, h1, h2, h3, i⟩ := A.inner
    have i1 := Dm.2; have i2 := sm.2
    rw [i] at i1 i2
    rw [show ⟪x m, x a⟫_ℝ = 0 from (isym _ _).trans am.2] at i1 i2
    have nz : ∀ v, v ∉ F → (orthGraph x).Adj a v → ∀ b ∈ F, a ≠ b → ⟪x v, x b⟫_ℝ ≠ 0 := fun v vF av b bF ab k => ab (one_axis hK I.choice.base aF bF vF av ⟨fun q => vF (q ▸ bF), (isym _ _).trans k⟩)
    have fF : f ∈ F := by rw [hF]; simp
    have gF : g ∈ F := by rw [hF]; simp
    have mf := nz m mF am f fF af; have mg := nz m mF am g gF ag
    have sf := nz s (I.choice.misses s sS) as f fF af; have sg := nz s (I.choice.misses s sS) as g gF ag
    have Dz : ∀ b ∈ F, ⟪x D, x b⟫_ℝ ≠ 0 := fun b bF k => (Finset.mem_filter.1 I.interior).2 b bF ((isym _ _).trans k)
    have Df := Dz f fF; have Dg := Dz g gF
    generalize ⟪x m, x f⟫_ℝ = m₂ at *; generalize ⟪x m, x g⟫_ℝ = m₃ at *
    generalize ⟪x s, x f⟫_ℝ = s₂ at *; generalize ⟪x s, x g⟫_ℝ = s₃ at *
    generalize ⟪x D, x f⟫_ℝ = d₂ at *; generalize ⟪x D, x g⟫_ℝ = d₃ at *
    -- both products have the sign opposite to that of `m₂ m₃`
    have t1 : k₃ * (d₃ * m₃) = -(k₂ * (d₂ * m₂)) := by linarith
    have t2 : k₃ * (s₃ * m₃) = -(k₂ * (s₂ * m₂)) := by linarith
    have t3 : (k₃ * m₃) ^ 2 * ((d₂ * d₃) * (s₂ * s₃)) = (k₂ * m₂) ^ 2 * (d₂ * s₂) ^ 2 := by linear_combination (d₂ * s₂ * k₃ * s₃ * m₃) * t1 - (d₂ * s₂ * k₂ * d₂ * m₂) * t2
    have t4 : 0 < (k₂ * m₂) ^ 2 * (d₂ * s₂) ^ 2 := by positivity
    rw [← t3] at t4
    exact pos_of_mul_pos_right t4 (sq_nonneg _)

theorem Sit.signs {a : V} (aF : a ∈ F) : ∃ s ∈ S, s ≠ D ∧ (orthGraph x).Adj a s ∧ Positive x F D s ∧ ∃ t ∈ sides x F, s ∈ t := by
  have hK := I.crit.ks
  obtain ⟨f, g, hF, af, ag, fg⟩ := frame_at I.choice.base aF
  have fF : f ∈ F := by rw [hF]; simp
  have gF : g ∈ F := by rw [hF]; simp
  have Dz : ∀ b ∈ F, ⟪x D, x b⟫_ℝ ≠ 0 := fun b bF k => (Finset.mem_filter.1 I.interior).2 b bF ((isym _ _).trans k)
  obtain ⟨p, p2, hp⟩ := sgn (mul_ne_zero (Dz a aF) (Dz f fF))
  obtain ⟨q, q2, hq⟩ := sgn (mul_ne_zero (Dz a aF) (Dz g gF))
  obtain ⟨t, ht, d, nF, out, nz, pos⟩ := miss hK I.choice hF af ag fg p2 q2
  obtain ⟨s, sS, st⟩ := I.choice.meets t ht nF
  have sD : s ≠ D := fun k => out s st (k ▸ ⟨Dz a aF, hp.le, hq.le⟩)
  obtain ⟨b, bF, bs⟩ := I.blockers s sS sD
  have bz := (isym s b).trans bs.2
  rw [hF] at bF
  simp only [Finset.mem_insert, Finset.mem_singleton] at bF
  rcases bF with rfl | rfl | rfl
  · refine ⟨s, sS, sD, bs, positive_of hK I.choice.base (I.choice.misses s sS) hF bs ?_, t, Finset.mem_filter.2 ⟨ht, d⟩, st⟩
    have h := mul_pos (mul_pos hp hq) (pos s st bz)
    have e : p * (⟪x D, x b⟫_ℝ * ⟪x D, x f⟫_ℝ) * (q * (⟪x D, x b⟫_ℝ * ⟪x D, x g⟫_ℝ)) * (p * q * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ)) =
      (p * q * ⟪x D, x b⟫_ℝ) ^ 2 * ((⟪x D, x f⟫_ℝ * ⟪x D, x g⟫_ℝ) * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ)) := by ring
    rw [e] at h
    exact pos_of_mul_pos_right h (sq_nonneg _)
  · exact absurd bz (nz s st).1
  · exact absurd bz (nz s st).2

theorem Sit.octant {e f g : V} (hF : F = {e, f, g}) (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g) (ps : ∀ s ∈ S, (orthGraph x).Adj e s → Positive x F D s)
    (no : ∀ t ∈ sides x F, D ∈ t → ∀ m ∈ t, ¬(orthGraph x).Adj e m) : ∃ t ∈ bases (orthGraph x), D ∈ t ∧ (∀ v ∈ t, v ∈ interiors x F) ∧
      ∀ v ∈ t, ¬((⟪x D, x e⟫_ℝ * ⟪x D, x f⟫_ℝ) * (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ) < 0 ∧ 0 < (⟪x D, x e⟫_ℝ * ⟪x D, x g⟫_ℝ) * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ)) := by
  have hK := I.crit.ks
  have eF : e ∈ F := by rw [hF]; simp
  have fF : f ∈ F := by rw [hF]; simp
  have gF : g ∈ F := by rw [hF]; simp
  have Dz : ∀ b ∈ F, ⟪x D, x b⟫_ℝ ≠ 0 := fun b bF k => (Finset.mem_filter.1 I.interior).2 b bF ((isym _ _).trans k)
  obtain ⟨p, p2, hp⟩ := sgn (mul_ne_zero (Dz e eF) (Dz f fF))
  obtain ⟨q, q2, hq⟩ := sgn (mul_ne_zero (Dz e eF) (Dz g gF))
  obtain ⟨t, ht, d, nF, out, nz, pos⟩ := miss hK I.choice hF ef eg fg (p := -p) (by rw [neg_sq]; exact p2) q2
  obtain ⟨s, sS, st⟩ := I.choice.meets t ht nF
  have sD : s = D := by
    by_contra sD
    obtain ⟨b, bF, bs⟩ := I.blockers s sS sD
    have bz := (isym s b).trans bs.2
    rw [hF] at bF
    simp only [Finset.mem_insert, Finset.mem_singleton] at bF
    rcases bF with rfl | rfl | rfl
    · have h1 := mul_pos (mul_pos hp hq) (pos s st bz)
      have h2 := ps s sS bs _ _ _ hF ef eg fg bs
      have e : p * (⟪x D, x b⟫_ℝ * ⟪x D, x f⟫_ℝ) * (q * (⟪x D, x b⟫_ℝ * ⟪x D, x g⟫_ℝ)) * (-p * q * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ)) =
        -((p * q * ⟪x D, x b⟫_ℝ) ^ 2 * ((⟪x D, x f⟫_ℝ * ⟪x D, x g⟫_ℝ) * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ))) := by ring
      rw [e] at h1
      have := mul_nonneg (sq_nonneg (p * q * ⟪x D, x b⟫_ℝ)) h2.le; linarith
    · exact (nz s st).1 bz
    · exact (nz s st).2 bz
  subst sD
  refine ⟨t, ht, st, fun v vt => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun b bF k => ?_⟩, fun v vt ⟨h1, h2⟩ => ?_⟩
  · have ne : b ≠ v := fun q => Finset.disjoint_left.1 d vt (q ▸ bF)
    have bF' := bF; rw [hF] at bF'
    simp only [Finset.mem_insert, Finset.mem_singleton] at bF'
    rcases bF' with rfl | rfl | rfl
    · exact no t (Finset.mem_filter.2 ⟨ht, d⟩) st v vt ⟨ne, k⟩
    · exact (nz v vt).1 ((isym _ _).trans k)
    · exact (nz v vt).2 ((isym _ _).trans k)
  · refine out v vt ⟨fun k => by rw [k] at h1; simp at h1, ?_, ?_⟩
    · by_contra k; push Not at k
      have := mul_pos_of_neg_of_neg (show -(p * (⟪x s, x e⟫_ℝ * ⟪x s, x f⟫_ℝ)) < 0 by linarith) k
      have e' : -(p * (⟪x s, x e⟫_ℝ * ⟪x s, x f⟫_ℝ)) * (-p * (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ)) = p ^ 2 * ((⟪x s, x e⟫_ℝ * ⟪x s, x f⟫_ℝ) * (⟪x v, x e⟫_ℝ * ⟪x v, x f⟫_ℝ)) := by ring
      rw [e', p2] at this; linarith
    · by_contra k; push Not at k
      have := mul_neg_of_pos_of_neg hq k
      have e' : q * (⟪x s, x e⟫_ℝ * ⟪x s, x g⟫_ℝ) * (q * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ)) = q ^ 2 * ((⟪x s, x e⟫_ℝ * ⟪x s, x g⟫_ℝ) * (⟪x v, x e⟫_ℝ * ⟪x v, x g⟫_ℝ)) := by ring
      rw [e', q2] at this; linarith

/-- **The test at a sole blocker** (064zzh section 1): otherwise replace `C` by its axis and one free ray of each of its sides. -/
theorem Sit.sole {a C : V} (aF : a ∈ F) (CS : C ∈ S) (al : ∀ s ∈ S, (orthGraph x).Adj a s → s = C) :
    ∃ t ∈ sides x F, C ∈ t ∧ ∀ v ∈ t, v ≠ C → ∃ s ∈ S, s ≠ C ∧ (orthGraph x).Adj s v := by
  have hK := I.crit.ks
  have hG := thin hK
  obtain ⟨s, sS, -, as, -⟩ := I.signs aF
  obtain rfl := al s sS as
  by_contra no
  push Not at no
  haveI nV : Nonempty V := ⟨a⟩
  choose! y hy1 hy2 hy3 using no
  have yi : ∀ t ∈ sides x F, s ∈ t → y t ∈ interiors x F := fun t ht st => by
    obtain ⟨hB, d⟩ := Finset.mem_filter.1 ht
    exact side_rule hK I.choice.base hB d aF st (hy1 t ht st) (hy2 t ht st).symm as
  let A : Set V := {v | v ∈ S ∧ v ≠ s ∨ v = a ∨ ∃ t ∈ sides x F, s ∈ t ∧ v = y t}
  have half : ∀ v ∈ A, ∀ w ∈ A, (orthGraph x).Adj v w → (v ∈ S ∧ v ≠ s ∨ v = a ∧ w ≠ a ∧ ¬(w ∈ S ∧ w ≠ s)) → False := by
    rintro v hv w hw k (⟨v1, v2⟩ | ⟨rfl, w1, w2⟩)
    · rcases hw with ⟨w1, -⟩ | rfl | ⟨t, ht, st, rfl⟩
      · exact I.choice.indep v v1 w w1 k
      · exact v2 (al v v1 k.symm)
      · exact hy3 t ht st v v1 v2 k
    · rcases hw with h | h | ⟨t, ht, st, rfl⟩
      · exact w2 h
      · exact w1 h
      · exact (Finset.mem_filter.1 (yi t ht st)).2 v aF k.2
  have ind : ∀ v ∈ A, ∀ w ∈ A, ¬(orthGraph x).Adj v w := fun v hv w hw k => by
    by_cases v1 : v ∈ S ∧ v ≠ s
    · exact half v hv w hw k (Or.inl v1)
    by_cases w1 : w ∈ S ∧ w ≠ s
    · exact half w hw v hv k.symm (Or.inl w1)
    by_cases v2 : v = a
    · exact half v hv w hw k (Or.inr ⟨v2, fun q => k.ne (v2.trans q.symm), w1⟩)
    by_cases w2 : w = a
    · exact half w hw v hv k.symm (Or.inr ⟨w2, v2, v1⟩)
    obtain ⟨t, ht, st, rfl⟩ := (hv.resolve_left v1).resolve_left v2
    obtain ⟨t', ht', st', rfl⟩ := (hw.resolve_left w1).resolve_left w2
    have hB := (Finset.mem_filter.1 ht).1; have hB' := (Finset.mem_filter.1 ht').1
    have s1 := base_adj hB st (hy1 t ht st) (hy2 t ht st).symm
    have s2 := base_adj hB' st' (hy1 t' ht' st') (hy2 t' ht' st').symm
    have T : ({s, y t, y t'} : Finset V) ∈ bases (orthGraph x) := SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2 ⟨s1, s2, k⟩)
    have e1 := base_eq hG hB T s1.ne st (hy1 t ht st) (by simp) (by simp)
    have e2 := base_eq hG hB' T s2.ne st' (hy1 t' ht' st') (by simp) (by simp)
    exact k.ne (congrArg y (e1.trans e2.symm))
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := hK.uncolourable A fun p hp q hq n o => ind p hp q hq ⟨n, o⟩
  have hB : ({u, v, w} : Finset V) ∈ bases (orthGraph x) := triangle ⟨uv, o1⟩ ⟨uw, o2⟩ ⟨vw, o3⟩
  have out : ∀ p ∈ ({u, v, w} : Finset V), p ∉ A := fun p hp k => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    exacts [n1 k, n2 k, n3 k]
  generalize ({u, v, w} : Finset V) = t at hB out
  have at' : a ∉ t := fun k => out a k (Or.inr (Or.inl rfl))
  obtain ⟨r, rS, rt⟩ := I.choice.meets t hB fun k => at' (k ▸ aF)
  have rs : r = s := by by_contra n; exact out r rt (Or.inl ⟨rS, n⟩)
  subst rs
  have ht : t ∈ sides x F := Finset.mem_filter.2 ⟨hB, Finset.disjoint_left.2 fun b bt bF => at' (by
    have br := base_adj hB bt rt fun k => I.choice.misses r rS (k ▸ bF)
    exact one_axis hK I.choice.base aF bF (I.choice.misses r rS) as br ▸ bt)⟩
  exact out (y t) (hy1 t ht rt) (Or.inr (Or.inr ⟨t, ht, rt, rfl⟩))

/-- At most three old pairs. -/
theorem Sit.few : (old x F).card ≤ 3 := by
  rw [← base_card I.choice.base]
  have : ∀ t ∈ old x F, ∃ a ∈ F, a ∈ t := fun t ht => by
    obtain ⟨a, aF, s, -, m, -, -, e, -⟩ := I.pairs ht
    exact ⟨a, aF, by rw [e]; simp⟩
  haveI nV : Nonempty V := ⟨D⟩
  choose! a h1 h2 using this
  refine Finset.card_le_card_of_injOn a h1 fun t ht t' ht' k => ?_
  by_contra n
  exact Finset.disjoint_left.1 (I.apart ht ht' n) (h2 t ht) (by rw [show a t = a t' from k]; exact h2 t' ht')

theorem Sit.rows : (sides x F).card + (old x F).card = 12 := by
  have e : (bases (orthGraph x)).erase F = sides x F ∪ old x F := by
    ext t; simp only [sides, old, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨n, hB⟩; by_cases d : Disjoint t F
      exacts [Or.inl ⟨hB, d⟩, Or.inr ⟨hB, n, d⟩]
    · rintro (⟨hB, d⟩ | ⟨hB, n, -⟩)
      exacts [⟨I.neF hB d, hB⟩, ⟨n, hB⟩]
  have := Finset.card_erase_of_mem I.choice.base
  rw [I.flat.thirteen, e, Finset.card_union_of_disjoint] at this
  · exact this
  · exact Finset.disjoint_left.2 fun t h1 h2 => (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2

/-- The mates are the fresh normals and one ray in each old pair. -/
theorem Sit.mates : (matesOf x S F).card = (old x F).card + (fresh x S F).card := by
  have e : ((matesOf x S F).filter fun m => ¬∀ t ∈ old x F, m ∉ t) = (old x F).biUnion fun t => (matesOf x S F).filter fun m => m ∈ t := by
    ext m; simp only [Finset.mem_filter, Finset.mem_biUnion, not_forall, not_not]; tauto
  rw [← Finset.card_filter_add_card_filter_not (s := matesOf x S F) (fun m => ∀ t ∈ old x F, m ∉ t), add_comm, e]
  congr 1
  have dj : ∀ t ∈ old x F, ∀ t' ∈ old x F, t ≠ t' → Disjoint ((matesOf x S F).filter fun m => m ∈ t) ((matesOf x S F).filter fun m => m ∈ t') := fun t ht t' ht' n =>
    Finset.disjoint_left.2 fun m h1 h2 => Finset.disjoint_left.1 (I.apart ht ht' n) (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  rw [Finset.card_biUnion dj, Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨a, aF, s, sS, m, hm, -, e, -⟩ := I.pairs ht
  refine Finset.card_eq_one.2 ⟨m, ?_⟩
  ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨-, vF, vS, -⟩ := Finset.mem_filter.1 h1
    rw [e] at h2; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with rfl | rfl | h2
    exacts [absurd aF vF, absurd sS vS, h2]
  · rintro rfl; exact ⟨hm, by rw [e]; simp⟩

theorem Sit.total : (interiors x F).card + 9 + (old x F).card + (fresh x S F).card = 29 := by
  have d1 : Disjoint F (S.erase D) := Finset.disjoint_left.2 fun v a b => I.choice.misses v (Finset.mem_of_mem_erase b) a
  have d2 : Disjoint (F ∪ S.erase D) (matesOf x S F) := Finset.disjoint_left.2 fun v a b => by
    obtain ⟨-, n1, n2, -⟩ := Finset.mem_filter.1 b
    exact (Finset.mem_union.1 a).elim n1 fun k => n2 (Finset.mem_of_mem_erase k)
  have d3 : Disjoint (F ∪ S.erase D ∪ matesOf x S F) (interiors x F) := Finset.disjoint_left.2 fun v a b => by
    rcases Finset.mem_union.1 a with a | a
    · rcases Finset.mem_union.1 a with a | a
      · exact not_axis I.choice.base b a
      · obtain ⟨e, eF, es⟩ := I.blockers v (Finset.mem_of_mem_erase a) (Finset.ne_of_mem_erase a)
        exact (Finset.mem_filter.1 b).2 e eF es.2
    · obtain ⟨-, -, -, e, eF, es⟩ := Finset.mem_filter.1 a
      exact (Finset.mem_filter.1 b).2 e eF es.2
  have all : (Finset.univ : Finset V) = F ∪ S.erase D ∪ matesOf x S F ∪ interiors x F := by
    symm; rw [Finset.eq_univ_iff_forall]; intro v
    simp only [Finset.mem_union]
    by_cases k : v ∈ interiors x F; · exact Or.inr k
    by_cases vF : v ∈ F; · exact Or.inl (Or.inl (Or.inl vF))
    by_cases vS : v ∈ S; · exact Or.inl (Or.inl (Or.inr (Finset.mem_erase.2 ⟨fun q => k (q ▸ I.interior), vS⟩)))
    exact Or.inl (Or.inr (I.mate vF vS k))
  have c := I.flat.order
  rw [← Finset.card_univ, all, Finset.card_union_of_disjoint d3, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, base_card I.choice.base, Finset.card_erase_of_mem I.mem, I.choice.seven,
    I.mates] at c
  omega

/-- There are at most two fresh normals, so `n ≥ 15`. -/
theorem Sit.fresh_le : (fresh x S F).card ≤ 2 := by
  refine le_trans ?_ (I.le2 D)
  rw [LooseFull.mul_eq]
  have : ∀ m ∈ fresh x S F, ∃ t ∈ (bases (orthGraph x)).filter fun t => D ∈ t, m ∈ t := fun m hm => by
    obtain ⟨t, ht, mt⟩ := SixUntouched.covered_of I.crit m
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
    exact ⟨t, Finset.mem_filter.2 ⟨ht, ((I.mate_base h1 ht mt).resolve_left fun k => h2 t k mt).1⟩, mt⟩
  haveI nV : Nonempty V := ⟨D⟩
  choose! T h1 h2 using this
  refine Finset.card_le_card_of_injOn T h1 fun m hm m' hm' k => ?_
  by_contra n
  obtain ⟨hB, Dt⟩ := Finset.mem_filter.1 (h1 m hm)
  have mt' : m' ∈ T m := by rw [show T m = T m' from k]; exact h2 m' hm'
  obtain ⟨-, -, -, a, aF, am⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hm).1
  obtain ⟨-, -, -, b, bF, bm⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hm').1
  exact (Finset.mem_filter.1 (side_rule I.crit.ks I.choice.base hB (I.dis hB Dt) aF (h2 m hm) mt' n am)).2 b bF bm.2

/-- **Section 2**: everything in `InputOne` holds. -/
theorem Sit.input (O : OneInterior) : InputOne x S F D := by
  have t := I.total; have f := I.few; have g := I.fresh_le
  exact ⟨I.crit, I.flat, I.choice, I.mem, I.interior, I.blockers, I.choice.five ⟨I.crit, I.flat.order, I.flat.thirteen, I.le2⟩, fun t ht => I.pairs ht, fun t ht t' ht' n => I.apart ht ht' n, fun t ht => I.side ht,
    fun t ht Dt m hm mt => I.link O ht Dt hm mt, fun a aF m m' h1 h2 h3 h4 => LooseFull.one_normal I.crit.ks (fun k => I.choice.misses D I.mem (k ▸ aF) : a ≠ D) h1 h2 h3 h4, fun a aF => I.signs aF,
    fun e f g hF ef eg fg ps no => I.octant hF ef eg fg ps no, fun a aF C CS al => I.sole aF CS al, f, I.rows, t, by omega⟩

end

end TwoInteriors
