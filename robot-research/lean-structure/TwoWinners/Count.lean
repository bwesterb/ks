import TwoWinners.Select
import WeightedWinners.Single
import Turns.Rays
import TakeOver.General

/-! # From the price of a contact to the number of contacts -/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace TwoWinners

open Polygon (Frame)
open TakeOver (share)
open Turns (nx nx_sq nx_norm nx_zero cosSq cosTwoSq)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

theorem share_nx (p : E) (v : V) : share p (x v) = ⟪p, nx x v⟫_ℝ ^ 2 := by
  unfold share nx
  rw [inner_smul_right, mul_pow, inv_pow, div_eq_inv_mul]

/-- The directions at which `a` wins `A` and `b` wins `B`. -/
def Both (x : V → E) (q : (Finset V × Finset V) × V × V) : Set E :=
  {p | Winner (fun v => share p (x v)) q.1.1 q.2.1 ∧ Winner (fun v => share p (x v)) q.1.2 q.2.2}

theorem mem_contacts {q : (Finset V × Finset V) × V × V} : q ∈ contacts x T ↔
    q.1.1 ∈ T ∧ q.1.2 ∈ T ∧ Disjoint q.1.1 q.1.2 ∧ q.2.1 ∈ q.1.1 ∧ q.2.2 ∈ q.1.2 ∧
      (orthGraph x).Adj q.2.1 q.2.2 := by
  simp only [contacts, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, id]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, -⟩, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨⟨h1, h2⟩, ⟨_, h1, h4⟩, ⟨_, h2, h5⟩⟩, h3, h4, h5, h6⟩

/-- The other name of a contact. -/
def flip (q : (Finset V × Finset V) × V × V) : (Finset V × Finset V) × V × V := (q.1.swap, q.2.swap)

theorem flip_flip (q : (Finset V × Finset V) × V × V) : flip (flip q) = q := rfl

theorem flip_mem {q : (Finset V × Finset V) × V × V} (h : q ∈ contacts x T) : flip q ∈ contacts x T := by
  rw [mem_contacts] at h ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h2, h1, h3.symm, h5, h4, h6.symm⟩

theorem flip_ne {q : (Finset V × Finset V) × V × V} (h : q ∈ contacts x T) : flip q ≠ q := by
  intro e
  rw [mem_contacts] at h
  have : q.1.2 = q.1.1 := congrArg (fun q => q.1.1) e
  obtain ⟨-, -, h3, h4, -⟩ := h
  rw [this] at h3
  exact Finset.disjoint_left.1 h3 h4 h4

/-- The rays `a`, `b` of a contact are determined by the two bases. -/
theorem contact_unique (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {q r : (Finset V × Finset V) × V × V}
    (hq : q ∈ contacts x T) (hr : r ∈ contacts x T) (h : q.1 = r.1) : q = r := by
  obtain ⟨⟨A, B⟩, a, b⟩ := q
  obtain ⟨⟨A', B'⟩, a', b'⟩ := r
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rw [mem_contacts] at hq hr
  obtain ⟨hA, hB, dis, ha, hb, hab⟩ := hq
  obtain ⟨-, -, -, ha', hb', hab'⟩ := hr
  dsimp only at *
  have sep := separate_of_rays hx hT
  have nB : ∀ {v}, v ∈ A → v ∉ B := fun h h' => Finset.disjoint_left.1 dis h h'
  have nA : ∀ {v}, v ∈ B → v ∉ A := fun h h' => Finset.disjoint_left.1 dis h' h
  by_cases e1 : a = a'
  · subst e1
    rw [sep B hB a (nB ha) b hb b' hb' hab hab']
  · by_cases e2 : b = b'
    · subst e2
      exact absurd (sep A hA b (nA hb) a ha a' ha' hab.symm hab'.symm) e1
    · exact (BowTies.no_ring_of_four hx (a := a) (b := b) (c := b') (d := a')
        (fun h => nB ha (h ▸ hb')) (fun h => nB ha' (h ▸ hb)) hab.2
        ((hT B hB).isClique hb hb' e2).2 hab'.symm.2 ((hT A hA).isClique ha' ha (Ne.symm e1)).2).elim

/-- Every contact is listed exactly twice. -/
theorem card_contacts (hx : BowTies.IsRays x) (hT : Turns.Bases x T) :
    (contacts x T).card = 2 * numContacts x T := by
  let φ : (Finset V × Finset V) × V × V → Finset (Finset V) := fun q => {q.1.1, q.1.2}
  have maps : ∀ q ∈ contacts x T, φ q ∈ (T.powersetCard 2).filter fun P => ∃ A ∈ P, ∃ B ∈ P, Disjoint A B ∧
      ∃ a ∈ A, ∃ b ∈ B, (orthGraph x).Adj a b := by
    intro q hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_contacts.1 hq
    have ne : q.1.1 ≠ q.1.2 := fun e => Finset.disjoint_left.1 h3 h4 (e ▸ h4)
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨?_, Finset.card_pair ne⟩, q.1.1, by simp [φ], q.1.2, by simp [φ], h3, _, h4, _, h5, h6⟩
    intro A hA
    rcases Finset.mem_insert.1 hA with rfl | hA
    · exact h1
    · rw [Finset.mem_singleton.1 hA]; exact h2
  rw [Finset.card_eq_sum_card_fiberwise maps, numContacts, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hP
  obtain ⟨⟨hPT, hP2⟩, A, hA, B, hB, dis, a, ha, b, hb, hab⟩ := hP
  have hq : ((A, B), a, b) ∈ contacts x T := mem_contacts.2 ⟨hPT hA, hPT hB, dis, ha, hb, hab⟩
  have ne : A ≠ B := fun e => Finset.disjoint_left.1 dis ha (e ▸ ha)
  have eP : P = {A, B} := (Finset.eq_of_subset_of_card_le (by
    intro C hC
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact hA
    · rw [Finset.mem_singleton.1 hC]; exact hB) (by rw [hP2, Finset.card_pair ne])).symm
  have : (contacts x T).filter (fun q => φ q = P) = {((A, B), a, b), flip ((A, B), a, b)} := by
    ext r
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, e⟩
      have e : ({r.1.1, r.1.2} : Finset (Finset V)) = {A, B} := e.trans eP
      have : ({r.1.1, r.1.2} : Set (Finset V)) = {A, B} := by
        have := congrArg (fun F : Finset (Finset V) => (F : Set (Finset V))) e
        simpa using this
      have := Set.pair_eq_pair_iff.1 this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact contact_unique hx hT hr hq (Prod.ext h1 h2)
      · right; exact contact_unique hx hT hr (flip_mem hq) (Prod.ext h1 h2)
    · rintro (rfl | rfl)
      · exact ⟨hq, eP.symm⟩
      · exact ⟨flip_mem hq, by rw [eP]; exact Finset.pair_comm _ _⟩
  rw [this, Finset.card_pair (flip_ne hq).symm]

/-- The two mates of a ray in its base. -/
theorem mates (hT : Turns.Bases x T) {A : Finset V} (hA : A ∈ T) {a : V} (ha : a ∈ A) (hx : BowTies.IsRays x) :
    ∃ u w, u ≠ w ∧ A.erase a = {u, w} ∧ Frame (nx x a) (nx x u) (nx x w) := by
  have h2 : (A.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, (hT A hA).card_eq]
  obtain ⟨u, w, huw, e⟩ := Finset.card_eq_two.1 h2
  have hu : u ∈ A.erase a := by rw [e]; simp
  have hw : w ∈ A.erase a := by rw [e]; simp
  rw [Finset.mem_erase] at hu hw
  have c := (hT A hA).isClique
  exact ⟨u, w, huw, e, nx_norm hx.ne_zero _, nx_norm hx.ne_zero _, nx_norm hx.ne_zero _,
    nx_zero (c ha hu.2 hu.1.symm).2, nx_zero (c ha hw.2 hw.1.symm).2, nx_zero (c hu.2 hw.2 huw).2⟩

theorem frame_two {a m n b : E} (h : Frame a m n) (nb : ‖b‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) :
    ⟪b, m⟫_ℝ ^ 2 + ⟪b, n⟫_ℝ ^ 2 = 1 := by
  have := h.norm_sq b
  rw [nb, real_inner_comm, ab] at this
  linarith

/-- The two mates give the same number. -/
theorem turn_eq (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {A : Finset V} (hA : A ∈ T) {a b u : V}
    (ha : a ∈ A) (hab : ⟪x a, x b⟫_ℝ = 0) (hu : u ∈ A) (hua : u ≠ a) : turn x A a b = cosTwoSq x b u := by
  obtain ⟨m, n, hmn, e, fr⟩ := mates hT hA ha hx
  have h2 := frame_two fr (nx_norm hx.ne_zero b) (nx_zero hab)
  rw [nx_sq, nx_sq] at h2
  have e2 : cosTwoSq x b n = cosTwoSq x b m := by
    unfold cosTwoSq; rw [show cosSq x b n = 1 - cosSq x b m by linarith]; ring
  rw [turn, e, Finset.sum_pair hmn, e2]
  have : u ∈ A.erase a := Finset.mem_erase.2 ⟨hua, hu⟩
  rw [e, Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  · ring
  · rw [e2]; ring

theorem both_le {A₀ K : ℝ} (hp : ContactPrice A₀ K) (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    {q : (Finset V × Finset V) × V × V} (hq : q ∈ contacts x T) : PatternRule.dir.real (Both x q) ≤
      2 * A₀ - K * (turn x q.1.1 q.2.1 q.2.2 + turn x q.1.2 q.2.2 q.2.1) := by
  obtain ⟨⟨A, B⟩, a, b⟩ := q
  rw [mem_contacts] at hq
  obtain ⟨hA, hB, dis, ha, hb, hab⟩ := hq
  dsimp only at *
  obtain ⟨m, n, -, e, fr⟩ := mates hT hA ha hx
  obtain ⟨m', n', -, e', fr'⟩ := mates hT hB hb hx
  have hm : m ∈ A.erase a := by rw [e]; simp
  have hn : n ∈ A.erase a := by rw [e]; simp
  have hm' : m' ∈ B.erase b := by rw [e']; simp
  have hn' : n' ∈ B.erase b := by rw [e']; simp
  rw [Finset.mem_erase] at hm hn hm' hn'
  rw [turn_eq hx hT hA ha hab.2 hm.2 hm.1, turn_eq hx hT hB hb hab.symm.2 hm'.2 hm'.1, cosTwoSq, cosTwoSq,
    ← nx_sq, ← nx_sq]
  refine (measureReal_mono ?_).trans (hp _ _ _ _ _ _ fr fr' (nx_zero hab.2))
  rintro p ⟨h1, h2⟩
  simp only [Winner, share_nx] at h1 h2
  exact ⟨⟨h1.2 m hm.2 hm.1, h1.2 n hn.2 hn.1⟩, h2.2 m' hm'.2 hm'.1, h2.2 n' hn'.2 hn'.1⟩

theorem measurable_Both (q : (Finset V × Finset V) × V × V) : MeasurableSet (Both x q) := by
  have : ∀ (t : Finset V) (v : V), MeasurableSet {p : E | Winner (fun v => share p (x v)) t v} := by
    intro t v
    have e : {p : E | Winner (fun v => share p (x v)) t v} =
        {p | v ∈ t} ∩ ⋂ w ∈ t, ⋂ _ : w ≠ v, {p | share p (x w) < share p (x v)} := by
      ext p; simp [Winner]
    rw [e]
    exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun w _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (TakeOver.continuous_share _).measurable (TakeOver.continuous_share _).measurable)
  exact (this _ _).inter (this _ _)

/-- Almost every direction lies in the event of some contact. -/
theorem covered [Finite V] (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    (hG : GraphUncolourable (orthGraph x) T) : ∀ᵐ p ∂PatternRule.dir, ∃ q ∈ contacts x T, p ∈ Both x q := by
  have h : ∀ᵐ p ∂(volume : Measure E), ∀ v u, (orthGraph x).Adj v u → share p (x v) ≠ share p (x u) := by
    rw [ae_all_iff]; intro v
    rw [ae_all_iff]; intro u
    by_cases hvu : (orthGraph x).Adj v u
    · have := TakeOver.ties_null (hx.ne_zero v) (hx.ne_zero u) hvu.2
      rw [ae_iff]
      simpa [hvu] using this
    · simp [hvu]
  refine TakeOver.dir_ac.ae_le ?_
  filter_upwards [h] with p hp
  obtain ⟨A, hA, B, hB, a, b, dis, ha, hb, hab⟩ := selection (orthGraph x) T (fun v => share p (x v))
    (fun t ht => ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), (hT t ht).isClique⟩)
    (separate_of_rays hx hT) hp hG
  exact ⟨((A, B), a, b), mem_contacts.2 ⟨hA, hB, dis, ha.1, hb.1, hab⟩, ha, hb⟩

theorem count {A₀ K : ℝ} (hp : ContactPrice A₀ K) : CountTheorem A₀ K := by
  intro V _ x T hx hT hG
  have hc := covered hx hT hG
  have : IsProbabilityMeasure PatternRule.dir := inferInstance
  have I : ∀ q ∈ contacts x T, Integrable ((Both x q).indicator fun _ => (1 : ℝ)) PatternRule.dir := fun q _ =>
    (integrable_const _).indicator (measurable_Both q)
  have two : (2 : ℝ) ≤ ∑ q ∈ contacts x T, PatternRule.dir.real (Both x q) := by
    calc (2 : ℝ) = ∫ _, 2 ∂PatternRule.dir := by simp
      _ ≤ ∫ p, ∑ q ∈ contacts x T, (Both x q).indicator (fun _ => (1 : ℝ)) p ∂PatternRule.dir := by
          refine integral_mono_ae (integrable_const _) (integrable_finsetSum _ I) ?_
          filter_upwards [hc] with p hp
          obtain ⟨q, hq, hpq⟩ := hp
          have : ∑ r ∈ ({q, flip q} : Finset _), (Both x r).indicator (fun _ => (1 : ℝ)) p = 2 := by
            rw [Finset.sum_pair (flip_ne hq).symm, Set.indicator_of_mem hpq,
              Set.indicator_of_mem (show p ∈ Both x (flip q) from ⟨hpq.2, hpq.1⟩)]; norm_num
          rw [← this]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ =>
            Set.indicator_nonneg (fun _ _ => zero_le_one) _
          rcases Finset.mem_insert.1 hr with rfl | hr
          · exact hq
          · rw [Finset.mem_singleton.1 hr]; exact flip_mem hq
      _ = ∑ q ∈ contacts x T, PatternRule.dir.real (Both x q) := by
          rw [integral_finsetSum _ I]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [integral_indicator (measurable_Both q)]; simp
  have le := two.trans (Finset.sum_le_sum fun q hq => both_le hp hx hT hq)
  have sw : ∑ q ∈ contacts x T, turn x q.1.2 q.2.2 q.2.1 = turnSum x T :=
    Finset.sum_nbij' flip flip (fun _ => flip_mem) (fun _ => flip_mem) (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_contacts hx hT, ← Finset.mul_sum,
    Finset.sum_add_distrib, sw, ← turnSum] at le
  push_cast at le
  linarith

end TwoWinners
