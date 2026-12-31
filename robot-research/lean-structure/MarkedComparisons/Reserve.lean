import MarkedComparisons.Matrix
import TurnsHarmonic.Harmonic

/-!
# The bound (2) with reserves

`reserve_inequality`: for any rays and any list of bases, any symmetric sets `N v` of blockers, any symmetric reserves
`b`, and any constants `μ`, `κ` with `V + μ J ≤ κ` for all orthogonal matrices.  No numbers.
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace MarkedComparisons

open Turns TurnsHarmonic

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- `D(y, m)`: the least penalty `(1 - √2 tan β)₊` over the bases of `T` with `y` and without `m`, `β` the angle between
`m` and the nearer mate of `y`.  (`Turns.D` is the least `cos² 2β`; `pn ∘ √` is increasing.) -/
noncomputable def pD (x : V → E) (T : Finset (Finset V)) (y m : V) : ℝ := pn √(D x T y m)

/-- The reward `(1 - 2 |cos (y, z)|)₊`. -/
noncomputable def rw' (x : V → E) (y z : V) : ℝ := gg √(cosSq x y z)

theorem pD_nonneg (y m : V) : 0 ≤ pD x T y m := pn_nonneg _

/-- The term of a turn. -/
noncomputable def term (x : V → E) (p : Turn V) : ℝ :=
  rw' x p.y p.z - pn √(cosTwoSq x p.m p.w) - pn √(cosTwoSq x p.m p.u)

theorem gg_pos {a : ℝ} (h : 0 < gg a) : a < 1 / 2 := by
  by_contra hn
  have : gg a = 0 := max_eq_left (by linarith)
  linarith

theorem gg_le_one {a : ℝ} (h : 0 ≤ a) : gg a ≤ 1 := max_le zero_le_one (by linarith)

theorem strong' (hx : BowTies.IsRays x) (hT : Bases x T) {p : Turn V} (h : IsWeakTurn x T p) (ha : 0 < term x p) :
    IsTurn x T p ∧ cosSq x p.y p.z < 1 := by
  have h2 := pn_nonneg √(cosTwoSq x p.m p.w)
  have h3 := pn_nonneg √(cosTwoSq x p.m p.u)
  have h4 : rw' x p.y p.z ≤ 1 := gg_le_one (Real.sqrt_nonneg _)
  unfold term at ha
  have h5 : √(cosSq x p.y p.z) < 1 / 2 := gg_pos (by unfold rw' at ha; linarith)
  have h6 : cosSq x p.y p.z < 1 := by
    have := Real.sq_sqrt (cosSq_nonneg (x := x) p.y p.z)
    nlinarith [Real.sqrt_nonneg (cosSq x p.y p.z)]
  refine ⟨⟨h.my, h.mz, ?_, h.not_orth, h.hB, h.hC, h.yB, h.zC, ?_, ?_, h.uB, h.wC, h.uy, h.wz⟩, h6⟩
  · intro e; rw [e, cosSq_self hx.ne_zero] at h6; linarith
  · intro hm; rw [in_base hx.ne_zero hT h.hB hm h.uB, Real.sqrt_one, pn_one] at ha; linarith
  · intro hm; rw [in_base hx.ne_zero hT h.hC hm h.wC, Real.sqrt_one, pn_one] at ha; linarith

theorem rowImb_nonneg {R : Matrix (Fin 3) (Fin 3) ℝ} {i j : Fin 3} (h : R i j ^ 2 < 1) : 0 ≤ rowImb R i j :=
  div_nonneg (abs_nonneg _) (by linarith)

theorem term_eq' (hx : BowTies.IsRays x) {p : Turn V} (h : IsTurn x T p) (hlt : cosSq x p.y p.z < 1)
    {b d : Fin 3 → V} (hb : Lists x p.B b) (hd : Lists x p.C d) {i j : Fin 3} (hi : b i = p.y)
    (hj : d j = p.z) : term x p = gg |Turns.trans x b d i j| - pn (rowImb (Turns.trans x b d) i j)
      - pn (colImb (Turns.trans x b d) i j) := by
  obtain ⟨k, hk⟩ := (hd.mem _).1 h.wC
  obtain ⟨l, hl⟩ := (hb.mem _).1 h.uB
  have h1 : cosTwoSq x p.m p.w = rowImb (Turns.trans x b d) i j ^ 2 := by
    rw [← hk]
    exact mates hx.ne_zero hb hd (by rw [hi]; exact h.my) (by rw [hj]; exact h.mz) (by rwa [hi, hj])
      (by rintro rfl; exact h.wz (hk.symm.trans hj))
  have h2 : cosTwoSq x p.m p.u = colImb (Turns.trans x b d) i j ^ 2 := by
    rw [← hl, mates hx.ne_zero hd hb (i := j) (j := i) (by rw [hj]; exact h.mz) (by rw [hi]; exact h.my)
      (by rw [hi, hj, cosSq_comm]; exact hlt) (by rintro rfl; exact h.uy (hl.symm.trans hi)),
      ← trans_transpose]
    rfl
  have h3 : cosSq x p.y p.z = Turns.trans x b d i j ^ 2 := by rw [Turns.trans, nx_sq, hi, hj]
  have h4 : Turns.trans x b d i j ^ 2 < 1 := by rw [← h3]; exact hlt
  have h5 : 0 ≤ colImb (Turns.trans x b d) i j := div_nonneg (abs_nonneg _) (by linarith)
  rw [term, rw', h1, h2, h3, Real.sqrt_sq (rowImb_nonneg h4), Real.sqrt_sq h5, Real.sqrt_sq_eq_abs]

theorem pair_mem' (hx : BowTies.IsRays x) (hT : Bases x T) {p : Turn V}
    (h : IsWeakTurn x T p) (ha : 0 < term x p) : p.pair ∈ pairsU x T := by
  obtain ⟨h, hlt⟩ := strong' hx hT h ha
  have hd := h.disjoint hx hT
  have hne : p.B ≠ p.C := by
    intro e; rw [← e] at hd; exact Finset.disjoint_left.1 hd h.yB h.yB
  have key : ∀ b ∈ p.B, ∀ c ∈ p.C, ⟪x b, x c⟫_ℝ ≠ 0 := by
    intro r hr s hs h0
    obtain ⟨b, hb⟩ := exists_list (hT _ h.hB)
    obtain ⟨d, hd⟩ := exists_list (hT _ h.hC)
    obtain ⟨i, hi⟩ := (hb.mem _).1 h.yB
    obtain ⟨j, hj⟩ := (hd.mem _).1 h.zC
    obtain ⟨k, hk⟩ := (hb.mem _).1 hr
    obtain ⟨l, hl⟩ := (hd.mem _).1 hs
    rw [term_eq' hx h hlt hb hd hi hj] at ha
    have := zero_all (trans_orth hx.ne_zero hb hd) (k := k) (l := l) (by rw [Turns.trans, hk, hl]; exact nx_zero h0)
      (i := i) (j := j) (lt_of_lt_of_le ha (le_max_right _ _))
    rw [Turns.trans, hi, hj] at this
    exact nx_ne hx.ne_zero h.not_orth this
  rw [pairsU, Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, Finset.card_pair hne⟩, ?_⟩
  · intro A hA
    rw [Turn.pair, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl
    exacts [h.hB, h.hC]
  · intro A hA B hB hAB
    rw [Turn.pair, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact absurd rfl hAB
    · exact ⟨hd, key⟩
    · exact ⟨hd.symm, fun b hb c hc => by rw [real_inner_comm]; exact key c hc b hb⟩
    · exact absurd rfl hAB

/-- The bound for the matrices that is used: `V + μ J ≤ κ`. -/
def Bound (μ κ : ℝ) : Prop :=
  ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Orth R → ∑ i, ∑ j, act R i j + μ * JJ R ≤ κ

variable {μ κ : ℝ}

theorem fibre' (hK : Bound μ κ) (hx : BowTies.IsRays x) (hT : Bases x T) {A B : Finset V}
    (hA : A ∈ T) (hB : B ∈ T) (P : Finset (Turn V))
    (hP : ∀ p ∈ P, IsWeakTurn x T p ∧ 0 < term x p ∧ p.pair = {A, B})
    (hinj : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, max 0 (term x p) ≤ κ - μ * Jp x A B := by
  obtain ⟨a, ha⟩ := exists_list (hT _ hA)
  obtain ⟨b, hb⟩ := exists_list (hT _ hB)
  have ex : ∀ p : Turn V, ∃ ij : Fin 3 × Fin 3, p ∈ P →
      s(a ij.1, b ij.2) = s(p.y, p.z) ∧ max 0 (term x p) = act (Turns.trans x a b) ij.1 ij.2 := by
    intro p
    by_cases hp : p ∈ P
    swap
    · exact ⟨(0, 0), fun h => absurd h hp⟩
    obtain ⟨hw, hpos, he⟩ := hP p hp
    obtain ⟨h, hlt⟩ := strong' hx hT hw hpos
    have hne : p.B ≠ p.C := by
      intro e; have hd := h.disjoint hx hT
      rw [← e] at hd; exact Finset.disjoint_left.1 hd h.yB h.yB
    have hBm : p.B = A ∨ p.B = B := by
      have : p.B ∈ p.pair := by simp [Turn.pair]
      simpa [he] using this
    have hCm : p.C = A ∨ p.C = B := by
      have : p.C ∈ p.pair := by simp [Turn.pair]
      simpa [he] using this
    rcases hBm with eB | eB <;> rcases hCm with eC | eC
    · exact absurd (eB.trans eC.symm) hne
    · obtain ⟨i, hi⟩ := (ha.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (hb.mem _).1 (eC ▸ h.zC)
      refine ⟨(i, j), fun _ => ⟨by rw [hi, hj], ?_⟩⟩
      rw [term_eq' hx h hlt (by rwa [eB]) (by rwa [eC]) hi hj]; rfl
    · obtain ⟨i, hi⟩ := (hb.mem _).1 (eB ▸ h.yB)
      obtain ⟨j, hj⟩ := (ha.mem _).1 (eC ▸ h.zC)
      refine ⟨(j, i), fun _ => ⟨by rw [hi, hj, Sym2.eq_swap], ?_⟩⟩
      rw [term_eq' hx h hlt (by rwa [eB]) (by rwa [eC]) hi hj, ← act_transpose, trans_transpose]; rfl
    · exact absurd (eB.trans eC.symm) hne
  choose g hg using ex
  have h1 : ∑ p ∈ P, max 0 (term x p) ≤ ∑ ij : Fin 3 × Fin 3, act (Turns.trans x a b) ij.1 ij.2 := by
    refine Finset.sum_le_sum_of_injOn g ?_ (Finset.subset_univ _) ?_ fun _ _ _ => act_nonneg _ _
    · intro p hp q hq e
      have e1 : s(p.y, p.z) = s(q.y, q.z) := by
        rw [← (hg p hp).1, ← (hg q hq).1, e]
      have h1 := hP p hp; have h2 := hP q hq
      exact hinj p hp q hq (mid_unique hx (strong' hx hT h1.1 h1.2.1).1 (strong' hx hT h2.1 h2.2.1).1 e1) e1
    · intro p hp; rw [(hg p hp).2]
  have h2 := hK _ (trans_orth hx.ne_zero ha hb)
  rw [Fintype.sum_prod_type] at h1
  rw [Jp_trans ha hb]
  linarith

/-- The turns, summed over the pairs of bases without a contact. -/
theorem turns_pairs' (hK : Bound μ κ) (hx : BowTies.IsRays x) (hT : Bases x T) (P : Finset (Turn V))
    (hP : ∀ p ∈ P, IsWeakTurn x T p)
    (hinj : ∀ p ∈ P, ∀ q ∈ P, p.m = q.m → s(p.y, p.z) = s(q.y, q.z) → p = q) :
    ∑ p ∈ P, max 0 (term x p) ≤ ∑ S ∈ pairsU x T, (κ - μ * JS x S) := by
  have h1 : ∑ p ∈ P, max 0 (term x p) = ∑ p ∈ P with 0 < term x p, max 0 (term x p) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · exact max_eq_left (not_lt.1 h)
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := Turn.pair) (t := pairsU x T)]
  · refine Finset.sum_le_sum fun S hS => ?_
    have hS' := Finset.mem_powersetCard.1 (Finset.mem_filter.1 hS).1
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.1 hS'.2
    rw [JS_pair hAB]
    refine fibre' hK hx hT (A := A) (B := B) (hS'.1 (by simp)) (hS'.1 (by simp)) _ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter] at hp
      exact ⟨hP p hp.1.1, hp.1.2, hp.2⟩
    · intro p hp q hq
      simp only [Finset.mem_filter] at hp hq
      exact hinj p hp.1.1 q hq.1.1
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact pair_mem' hx hT (hP p hp.1) hp.2

/-- One matching at every ray, before the penalties are taken out of the positive parts. -/
theorem turns_harmonic' [Fintype V] (hK : Bound μ κ) (hμ : 0 ≤ μ) (hx : BowTies.IsRays x) (hT : Bases x T)
    (M : V → Finset (V × V)) (hM : ∀ m, IsMatching x T m (M m)) :
    ∑ m, ∑ p ∈ M m, max 0 (rw' x p.1 p.2 - pD x T p.1 m - pD x T p.2 m) ≤
      κ * (untouched x T : ℝ) + μ * (21 / 8 * (T.card : ℝ) + ∑ v, (con x T v + sh x T v)) := by
  have ex : ∀ y m : V, ∃ Bu : Finset V × V, Eligible x T m y →
      Bu.1 ∈ T ∧ y ∈ Bu.1 ∧ m ∉ Bu.1 ∧ Bu.2 ∈ Bu.1 ∧ Bu.2 ≠ y ∧ D x T y m = cosTwoSq x m Bu.2 := by
    intro y m
    by_cases h : Eligible x T m y
    · obtain ⟨B, h1, h2, h3, u, h4, h5, h6⟩ := D_attained hT h
      exact ⟨(B, u), fun _ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
    · exact ⟨(∅, y), fun h' => absurd h' h⟩
  choose g hg using ex
  let mk : (_ : V) × (V × V) → Turn V := fun s =>
    ⟨s.2.1, s.1, s.2.2, (g s.2.1 s.1).1, (g s.2.2 s.1).1, (g s.2.1 s.1).2, (g s.2.2 s.1).2⟩
  have hmk : Function.Injective mk := by
    rintro ⟨m, y, z⟩ ⟨m', y', z'⟩ h
    simp only [mk, Turn.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, -⟩ := h
    rfl
  have key := turns_pairs' hK hx hT ((Finset.univ.sigma M).image mk) (by
      intro p hp
      obtain ⟨⟨m, y, z⟩, hs, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h1, h2, -, h4⟩ := (hM m).1 (y, z) (Finset.mem_sigma.1 hs).2
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hg y m h1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hg z m h2
      exact ⟨h1.1, h2.1, h4, a1, b1, a2, b2, a4, b4, a5, b5⟩) (by
      intro p hp q hq hpq he
      obtain ⟨⟨m, y, z⟩, hs, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨⟨m', y', z'⟩, hs', rfl⟩ := Finset.mem_image.1 hq
      obtain rfl : m = m' := hpq
      have he' : s(y, z) = s(y', z') := he
      have : (y, z) = (y', z') := by
        by_contra hne
        obtain ⟨k1, k2, -, -⟩ := (hM m).2 _ (Finset.mem_sigma.1 hs).2 _ (Finset.mem_sigma.1 hs').2 hne
        rcases Sym2.eq_iff.1 he' with ⟨e, -⟩ | ⟨e, -⟩
        exacts [k1 e, k2 e]
      rw [this])
  rw [Finset.sum_image fun _ _ _ _ h => hmk h, Finset.sum_sigma] at key
  have h2 := mul_le_mul_of_nonneg_left (harmonic_untouched hx hT) hμ
  have h3 : ∑ S ∈ pairsU x T, (κ - μ * JS x S) = κ * (untouched x T : ℝ) - μ * ∑ S ∈ pairsU x T, JS x S := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, untouched, pairsU]; ring
  rw [h3] at key
  refine le_trans (le_of_eq_of_le (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p hp => ?_) key)
    (by linarith)
  obtain ⟨h1, h2, -, -⟩ := (hM m).1 p hp
  simp only [mk, term, pD]
  rw [(hg p.1 m h1).2.2.2.2.2, (hg p.2 m h2).2.2.2.2.2]
  congr 1; ring

/-- **The bound (2) of 042c with reserves**, divided by the scale 18000, in general form.  `x`: rays, `T`: a finite list of
bases, `N v`: a set of blockers at every ray, symmetric, that contains the matching `M v`; `b`: symmetric reserves (`b ≥ 0` in the text; the sign is
not needed);
`μ ≥ 0`, `κ`: constants with `V + μ J ≤ κ`. -/
theorem reserve_inequality [Fintype V] (hK : Bound μ κ) (hμ : 0 ≤ μ) (hx : BowTies.IsRays x) (hT : Bases x T)
    (N : V → Finset V) (hN : ∀ v y, y ∈ N v ↔ v ∈ N y) (b : V → V → ℝ)
    (hs : ∀ v y, b v y = b y v) (M : V → Finset (V × V)) (hM : ∀ m, IsMatching x T m (M m))
    (hMN : ∀ m, ∀ p ∈ M m, p.1 ∈ N m ∧ p.2 ∈ N m) :
    ∑ v, (∑ p ∈ M v, max 0 (rw' x p.1 p.2 - b v p.1 - b v p.2) - ∑ y ∈ N v, max 0 (pD x T v y - b v y)
        - μ * (con x T v + sh x T v)) ≤
      κ * (untouched x T : ℝ) + μ * (21 / 8 * (T.card : ℝ)) := by
  have key := turns_harmonic' hK hμ hx hT M hM
  have sw : ∑ v, ∑ y ∈ N v, max 0 (pD x T v y - b v y) = ∑ m, ∑ y ∈ N m, max 0 (pD x T y m - b m y) := by
    rw [Finset.sum_comm' (s' := N) (t' := Finset.univ) (by intro a c; simp [hN a c])]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun y _ => by rw [hs]
  have one : ∀ m, ∑ p ∈ M m, max 0 (rw' x p.1 p.2 - b m p.1 - b m p.2) - ∑ y ∈ N m, max 0 (pD x T y m - b m y) ≤
      ∑ p ∈ M m, max 0 (rw' x p.1 p.2 - pD x T p.1 m - pD x T p.2 m) := by
    intro m
    have h1 : ∑ p ∈ M m, (max 0 (pD x T p.1 m - b m p.1) + max 0 (pD x T p.2 m - b m p.2)) ≤
        ∑ y ∈ N m, max 0 (pD x T y m - b m y) := by
      have h := hM m
      have i1 : Set.InjOn Prod.fst (M m : Set (V × V)) := by
        intro p hp q hq e; by_contra hne; exact (h.2 p hp q hq hne).1 e
      have i2 : Set.InjOn Prod.snd (M m : Set (V × V)) := by
        intro p hp q hq e; by_contra hne; exact (h.2 p hp q hq hne).2.2.2 e
      have hd : Disjoint ((M m).image Prod.fst) ((M m).image Prod.snd) := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨q, hq, e⟩ := Finset.mem_image.1 h2
        by_cases hpq : p = q
        · subst hpq; exact (h.1 p hp).2.2.1 e.symm
        · exact (h.2 p hp q hq hpq).2.1 e.symm
      rw [Finset.sum_add_distrib, ← Finset.sum_image (f := fun y => max 0 (pD x T y m - b m y)) i1,
        ← Finset.sum_image (f := fun y => max 0 (pD x T y m - b m y)) i2, ← Finset.sum_union hd]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => le_max_left _ _
      intro a ha
      rcases Finset.mem_union.1 ha with ha | ha <;> obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      · exact (hMN m p hp).1
      · exact (hMN m p hp).2
    refine le_trans (sub_le_sub_left h1 _) ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have a1 := le_max_left 0 (pD x T p.1 m - b m p.1)
    have a2 := le_max_right 0 (pD x T p.1 m - b m p.1)
    have a3 := le_max_left 0 (pD x T p.2 m - b m p.2)
    have a4 := le_max_right 0 (pD x T p.2 m - b m p.2)
    rcases le_total 0 (rw' x p.1 p.2 - b m p.1 - b m p.2) with h | h
    · rw [max_eq_right h]; exact le_trans (by linarith) (le_max_right _ _)
    · rw [max_eq_left h]; exact le_trans (by linarith) (le_max_left _ _)
  have h4 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => one m
  rw [Finset.sum_sub_distrib] at h4
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sw, ← Finset.mul_sum]
  linarith

/-- The same with a scale `K ≥ 0`: reserves `r`, rewards and penalties multiplied by `K`. -/
theorem reserve_scaled [Fintype V] {K : ℝ} (hK0 : 0 < K) (hK : Bound μ κ) (hμ : 0 ≤ μ) (hx : BowTies.IsRays x)
    (hT : Bases x T) (N : V → Finset V) (hN : ∀ v y, y ∈ N v ↔ v ∈ N y) (r : V → V → ℝ)
    (hs : ∀ v y, r v y = r y v) (M : V → Finset (V × V)) (hM : ∀ m, IsMatching x T m (M m))
    (hMN : ∀ m, ∀ p ∈ M m, p.1 ∈ N m ∧ p.2 ∈ N m) :
    ∑ v, (∑ p ∈ M v, max 0 (K * rw' x p.1 p.2 - r v p.1 - r v p.2) - ∑ y ∈ N v, max 0 (K * pD x T v y - r v y)
        - K * μ * (con x T v + sh x T v)) ≤
      K * κ * (untouched x T : ℝ) + K * μ * (21 / 8 * (T.card : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (reserve_inequality hK hμ hx hT N hN (fun v y => r v y / K)
    (fun v y => by rw [hs]) M hM hMN) hK0.le
  have e : ∀ a : ℝ, K * max 0 a = max 0 (K * a) := fun a => by rw [mul_max_of_nonneg _ _ hK0.le, mul_zero]
  rw [Finset.mul_sum] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) (h.trans (le_of_eq (by ring)))
  rw [mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have e1 : ∀ p : V × V, K * max 0 (rw' x p.1 p.2 - r v p.1 / K - r v p.2 / K) =
      max 0 (K * rw' x p.1 p.2 - r v p.1 - r v p.2) := fun p => by rw [e]; congr 1; field_simp
  have e2 : ∀ y, K * max 0 (pD x T v y - r v y / K) = max 0 (K * pD x T v y - r v y) := fun y => by
    rw [e]; congr 1; field_simp
  simp only [e1, e2]; ring

/-- The constants of 042c. -/
theorem bound_042c : Bound (1 / 6) (15850 / 18000) := fun R hR => by
  have := matrixBound R hR; linarith

end MarkedComparisons
