import ThirtyFiveContacts.Average
import ThirtyFiveContacts.Limit

/-! # From the price of a contact to the number of contacts -/

open MeasureTheory Set
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtyFiveContacts
open Polygon (Frame)
open TwoWinners (Winner numContacts contacts turn mem_contacts flip flip_mem flip_ne card_contacts)
open Turns (nx nx_sq nx_norm nx_zero cosSq cosTwoSq)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

lemma score_nx (hx : BowTies.IsRays x) (p q : E) (u : V) : score p q (nx x u) = score p q (x u) :=
  score_smul (inv_ne_zero (norm_ne_zero_iff.2 (hx.ne_zero u))) p q (x u)

/-- The frames at which `a` wins `A` and `b` wins `B`. -/
def Both (x : V → E) (q : (Finset V × Finset V) × V × V) : Set (E × E) :=
  {f | Winner (fun u => score f.1 f.2 (x u)) q.1.1 q.2.1 ∧ Winner (fun u => score f.1 f.2 (x u)) q.1.2 q.2.2}

lemma measurable_Both (q : (Finset V × Finset V) × V × V) : MeasurableSet (Both x q) := by
  have : ∀ (t : Finset V) (v : V), MeasurableSet {f : E × E | Winner (fun u => score f.1 f.2 (x u)) t v} := by
    intro t v
    have e : {f : E × E | Winner (fun u => score f.1 f.2 (x u)) t v} =
        {f | v ∈ t} ∩ ⋂ w ∈ t, ⋂ _ : w ≠ v, {f | score f.1 f.2 (x w) < score f.1 f.2 (x v)} := by
      ext p; simp [Winner]
    rw [e]
    exact (MeasurableSet.const _).inter (Finset.measurableSet_biInter _ fun w _ => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_score _) (measurable_score _))
  exact (this _ _).inter (this _ _)

/-- Almost surely different rays have different scores. -/
theorem no_ties [Finite V] (hx : BowTies.IsRays x) :
    ∀ᵐ f ∂frames, ∀ v u, v ≠ u → score f.1 f.2 (x v) ≠ score f.1 f.2 (x u) := by
  rw [ae_all_iff]; intro v
  rw [ae_all_iff]; intro u
  by_cases hvu : v = u
  · simp [hvu]
  · filter_upwards [ties_null (hx.ne_zero v) (hx.ne_zero u) (hx.not_parallel v u hvu)] with f hf _ using hf

lemma nonempty_bases (hT : Turns.Bases x T) : ∀ t ∈ T, t.Nonempty ∧ (orthGraph x).IsClique t := fun t ht =>
  ⟨Finset.card_pos.1 (by rw [(hT t ht).card_eq]; norm_num), (hT t ht).isClique⟩

theorem covered [Finite V] (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (hG : GraphUncolourable (orthGraph x) T) :
    ∀ᵐ f ∂frames, ∃ q ∈ contacts x T, f ∈ Both x q := by
  filter_upwards [no_ties hx] with f hf
  obtain ⟨A, hA, B, hB, a, b, dis, ha, hb, hab⟩ := TwoWinners.selection (orthGraph x) T (fun v => score f.1 f.2 (x v))
    (nonempty_bases hT) (TwoWinners.separate_of_rays hx hT) (fun v u h => hf v u h.ne) hG
  exact ⟨((A, B), a, b), mem_contacts.2 ⟨hA, hB, dis, ha.1, hb.1, hab⟩, ha, hb⟩

/-- The probabilities of all contacts, each counted twice, have sum at least 2. -/
theorem two_le [Finite V] (hx : BowTies.IsRays x) (hT : Turns.Bases x T) (hG : GraphUncolourable (orthGraph x) T) :
    (2 : ℝ) ≤ ∑ q ∈ contacts x T, frames.real (Both x q) := by
  have I : ∀ q ∈ contacts x T, Integrable ((Both x q).indicator fun _ => (1 : ℝ)) frames := fun q _ =>
    (integrable_const _).indicator (measurable_Both q)
  calc (2 : ℝ) = ∫ _, 2 ∂frames := by simp
    _ ≤ ∫ p, ∑ q ∈ contacts x T, (Both x q).indicator (fun _ => (1 : ℝ)) p ∂frames := by
        refine integral_mono_ae (integrable_const _) (integrable_finsetSum _ I) ?_
        filter_upwards [covered hx hT hG] with p hp
        obtain ⟨q, hq, hpq⟩ := hp
        have : ∑ r ∈ ({q, flip q} : Finset _), (Both x r).indicator (fun _ => (1 : ℝ)) p = 2 := by
          rw [Finset.sum_pair (flip_ne hq).symm, indicator_of_mem hpq,
            indicator_of_mem (show p ∈ Both x (flip q) from ⟨hpq.2, hpq.1⟩)]; norm_num
        rw [← this]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
        rcases Finset.mem_insert.1 hr with rfl | hr
        · exact hq
        · rw [Finset.mem_singleton.1 hr]; exact flip_mem hq
    _ = ∑ q ∈ contacts x T, frames.real (Both x q) := by
        rw [integral_finsetSum _ I]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [integral_indicator (measurable_Both q)]; simp

/-- `d` at one end of a contact. -/
noncomputable def dEnd (x : V → E) (A : Finset V) (a b : V) : ℝ := max 0 (turn x A a b - 15 / 100)

lemma dd_eq (hx : BowTies.IsRays x) (hT : Turns.Bases x T) {A : Finset V} (hA : A ∈ T) {a b u : V} (ha : a ∈ A)
    (hab : ⟪x a, x b⟫_ℝ = 0) (hu : u ∈ A) (hua : u ≠ a) {α : ℝ} (h : Real.cos α ^ 2 = ⟪nx x b, nx x u⟫_ℝ ^ 2) :
    dd α = dEnd x A a b := by
  unfold dd dEnd
  rw [TwoWinners.turn_eq hx hT hA ha hab hu hua, cosTwoSq, ← nx_sq, ← h, Real.cos_two_mul]
  congr 2; ring

lemma both_end {A₀ K : ℝ} (hp : PriceBound A₀ K) (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
    {q : (Finset V × Finset V) × V × V} (hq : q ∈ contacts x T) : frames.real (Both x q) ≤
      A₀ - K * (dEnd x q.1.1 q.2.1 q.2.2 ^ 2 + dEnd x q.1.2 q.2.2 q.2.1 ^ 2) := by
  obtain ⟨⟨A, B⟩, a, b⟩ := q
  rw [mem_contacts] at hq
  obtain ⟨hA, hB, dis, ha, hb, hab⟩ := hq
  dsimp only at *
  obtain ⟨m, n, -, e, fr⟩ := TwoWinners.mates hT hA ha hx
  obtain ⟨m', n', -, e', fr'⟩ := TwoWinners.mates hT hB hb hx
  have hm : m ∈ A.erase a := by rw [e]; simp
  have hn : n ∈ A.erase a := by rw [e]; simp
  have hm' : m' ∈ B.erase b := by rw [e']; simp
  have hn' : n' ∈ B.erase b := by rw [e']; simp
  rw [Finset.mem_erase] at hm hn hm' hn'
  have cd : Continuous dd := by unfold dd; fun_prop
  obtain ⟨α, -, β, -, h1, h2, le⟩ := both_le (F := fun α β => A₀ - K * (dd α ^ 2 + dd β ^ 2)) (by fun_prop)
    (fun a b => by ring) hp fr fr' (nx_zero hab.2)
  have e1 : dd α = dEnd x A a b := by
    rcases h1 with h | h
    · exact dd_eq hx hT hA ha hab.2 hm.2 hm.1 h
    · exact dd_eq hx hT hA ha hab.2 hn.2 hn.1 h
  have e2 : dd β = dEnd x B b a := by
    rcases h2 with h | h
    · exact dd_eq hx hT hB hb hab.symm.2 hm'.2 hm'.1 h
    · exact dd_eq hx hT hB hb hab.symm.2 hn'.2 hn'.1 h
  rw [← e1, ← e2]
  refine (measureReal_mono ?_).trans le
  rintro f ⟨k1, k2⟩
  show (_ < _ ∧ _ < _) ∧ (_ < _ ∧ _ < _)
  simp only [score_nx hx]
  exact ⟨⟨k1.2 m hm.2 hm.1, k1.2 n hn.2 hn.1⟩, k2.2 m' hm'.2 hm'.1, k2.2 n' hn'.2 hn'.1⟩

theorem price_count {A₀ K : ℝ} (hp : PriceBound A₀ K) : PriceTheorem A₀ K := by
  intro V _ x T hx hT hG
  have le := (two_le hx hT hG).trans (Finset.sum_le_sum fun q hq => both_end hp hx hT hq)
  have sw : ∑ q ∈ contacts x T, dEnd x q.1.2 q.2.2 q.2.1 ^ 2 = dSum x T :=
    Finset.sum_nbij' flip flip (fun _ => flip_mem) (fun _ => flip_mem) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have sw' : ∑ q ∈ contacts x T, dEnd x q.1.1 q.2.1 q.2.2 ^ 2 = dSum x T := rfl
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_contacts hx hT, ← Finset.mul_sum,
    Finset.sum_add_distrib, sw, sw'] at le
  push_cast at le
  linarith

end ThirtyFiveContacts
