import ManyMates.Harmonic
import MarkedComparisons.Reserve

/-!
# The bound of 042c with reserves, for any harmonic costs

As in `MarkedComparisons/Reserve.lean`, with any numbers `L v` in place of the costs of the contacts at `v`, as long as they
bound the harmonic sum over the pairs of bases without a contact: here the costs with the correction (2).
-/

open scoped InnerProductSpace
open TriangleRules Classical

namespace ManyMates

open Turns TurnsHarmonic MarkedComparisons

variable {V : Type} {x : V → E} {T : Finset (Finset V)} {μ κ : ℝ}

/-- One matching at every ray, before the penalties are taken out of the positive parts. -/
theorem turns_L [Fintype V] (hK : Bound μ κ) (hμ : 0 ≤ μ) {L : V → ℝ}
    (hL : -(21 / 8 * (T.card : ℝ) + ∑ v, L v) ≤ ∑ S ∈ pairsU x T, JS x S) (hx : BowTies.IsRays x) (hT : Bases x T)
    (M : V → Finset (V × V)) (hM : ∀ m, IsMatching x T m (M m)) :
    ∑ m, ∑ p ∈ M m, max 0 (rw' x p.1 p.2 - pD x T p.1 m - pD x T p.2 m) ≤
      κ * (untouched x T : ℝ) + μ * (21 / 8 * (T.card : ℝ) + ∑ v, L v) := by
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
  have h2 := mul_le_mul_of_nonneg_left hL hμ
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
theorem reserve_inequality_L [Fintype V] (hK : Bound μ κ) (hμ : 0 ≤ μ) {L : V → ℝ}
    (hL : -(21 / 8 * (T.card : ℝ) + ∑ v, L v) ≤ ∑ S ∈ pairsU x T, JS x S) (hx : BowTies.IsRays x) (hT : Bases x T)
    (N : V → Finset V) (hN : ∀ v y, y ∈ N v ↔ v ∈ N y) (b : V → V → ℝ)
    (hs : ∀ v y, b v y = b y v) (M : V → Finset (V × V)) (hM : ∀ m, IsMatching x T m (M m))
    (hMN : ∀ m, ∀ p ∈ M m, p.1 ∈ N m ∧ p.2 ∈ N m) :
    ∑ v, (∑ p ∈ M v, max 0 (rw' x p.1 p.2 - b v p.1 - b v p.2) - ∑ y ∈ N v, max 0 (pD x T v y - b v y)
        - μ * L v) ≤
      κ * (untouched x T : ℝ) + μ * (21 / 8 * (T.card : ℝ)) := by
  have key := turns_L hK hμ hL hx hT M hM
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
theorem reserve_scaled_L [Fintype V] {K : ℝ} (hK0 : 0 < K) (hK : Bound μ κ) (hμ : 0 ≤ μ) {L : V → ℝ}
    (hL : -(21 / 8 * (T.card : ℝ) + ∑ v, L v) ≤ ∑ S ∈ pairsU x T, JS x S) (hx : BowTies.IsRays x)
    (hT : Bases x T) (N : V → Finset V) (hN : ∀ v y, y ∈ N v ↔ v ∈ N y) (r : V → V → ℝ)
    (hs : ∀ v y, r v y = r y v) (M : V → Finset (V × V)) (hM : ∀ m, IsMatching x T m (M m))
    (hMN : ∀ m, ∀ p ∈ M m, p.1 ∈ N m ∧ p.2 ∈ N m) :
    ∑ v, (∑ p ∈ M v, max 0 (K * rw' x p.1 p.2 - r v p.1 - r v p.2) - ∑ y ∈ N v, max 0 (K * pD x T v y - r v y)
        - K * μ * L v) ≤
      K * κ * (untouched x T : ℝ) + K * μ * (21 / 8 * (T.card : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (reserve_inequality_L hK hμ hL hx hT N hN (fun v y => r v y / K)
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

end ManyMates
