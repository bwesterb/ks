import TurnsHarmonic.Harmonic
import TurnsHarmonic.Select
import WeightedWinners.Local
import EndPrices.Main

/-!
# One ray: azimuths of its neighbours, its event, its contacts
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace TurnsHarmonic

open Turns
open TakeOver (share Position)
open SharedWinner WeightedWinners EndPrices StarBases Polygon Mates

variable {V : Type} {x : V → E}

/-! ### Azimuths -/

/-- The neighbours of the ray `v`, as seen along `v`: an orthonormal frame `a b c` with `a` on `v`, and an azimuth for
every ray. -/
structure Azi (x : V → E) (v : V) (a b c : E) (ang : V → ℝ) : Prop where
  frame : Frame a b c
  pole : ∀ p, share p (x v) = ⟪p, a⟫_ℝ ^ 2
  nbr : ∀ u, ⟪x v, x u⟫_ℝ = 0 → ∀ p, share p (x u) = ⟪p, at' b c (ang u)⟫_ℝ ^ 2

theorem exists_azi (h0 : ∀ v, x v ≠ 0) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) {v e : V} (hv : v ∈ B)
    (he : e ∈ B) (hev : e ≠ v) : ∃ a b c ang, Azi x v a b c ang ∧ ang e = 0 := by
  obtain ⟨d, hd, d0, d1⟩ := list_other hB hv he hev
  have o1 := hd.orth 0 1 (by decide)
  have o2 := hd.orth 0 2 (by decide)
  have o3 := hd.orth 1 2 (by decide)
  rw [d0] at o1 o2
  rw [d1] at o1 o3
  have fr : Frame (un (x v)) (un (x e)) (un (x (d 2))) :=
    ⟨norm_un (h0 _), norm_un (h0 _), norm_un (h0 _), inner_un o1, inner_un o2, inner_un o3⟩
  have ex : ∀ u, ∃ θ : ℝ, (u = e → θ = 0) ∧ (⟪x v, x u⟫_ℝ = 0 → ∀ p,
      share p (x u) = ⟪p, at' (un (x e)) (un (x (d 2))) θ⟫_ℝ ^ 2) := by
    intro u
    by_cases hue : u = e
    · subst hue
      refine ⟨0, fun _ => rfl, fun _ p => ?_⟩
      rw [share_un p (h0 _), at', Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
    · by_cases h : ⟪x v, x u⟫_ℝ = 0
      · obtain ⟨θ, hθ⟩ := azimuth fr (h0 u) (by rw [un, real_inner_smul_left, h, mul_zero])
        exact ⟨θ, fun h' => absurd h' hue, fun _ => hθ⟩
      · exact ⟨0, fun h' => absurd h' hue, fun h' => absurd h' h⟩
  choose ang h1 h2 using ex
  exact ⟨_, _, _, ang, ⟨fr, fun p => share_un p (h0 _), h2⟩, h1 e rfl⟩

namespace Azi

variable {v : V} {a b c : E} {ang : V → ℝ} (A : Azi x v a b c ang) (h0 : ∀ v, x v ≠ 0)
include A h0

theorem cosSq_eq {u w : V} (hu : ⟪x v, x u⟫_ℝ = 0) (hw : ⟪x v, x w⟫_ℝ = 0) :
    cosSq x u w = Real.cos (ang u - ang w) ^ 2 := by
  have e1 : cosSq x u w = share (un (x u)) (x w) := by
    rw [cosSq, share, un, real_inner_smul_left, mul_pow, inv_pow]
    have := norm_ne_zero_iff.2 (h0 u)
    have := norm_ne_zero_iff.2 (h0 w)
    field_simp
  have F := A.frame
  rw [e1, A.nbr w hw, real_inner_comm, ← share_un _ (h0 u), A.nbr u hu, inner_at, real_inner_comm, inner_at,
    real_inner_comm c (at' b c (ang w)), inner_at, inner_self_one F.nb, inner_self_one F.nc, F.bc,
    real_inner_comm b c, F.bc, Real.cos_sub]
  congr 1; ring

theorem cosTwoSq_eq {u w : V} (hu : ⟪x v, x u⟫_ℝ = 0) (hw : ⟪x v, x w⟫_ℝ = 0) :
    cosTwoSq x u w = F2 (ang u - ang w) := by
  rw [cosTwoSq, A.cosSq_eq h0 hu hw, F2, Real.cos_two_mul]; ring

/-- The third ray of a base is a quarter turn away. -/
theorem third {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) (hv : v ∈ B) {e f : V} (he : e ∈ B) (hf : f ∈ B)
    (hev : e ≠ v) (hfv : f ≠ v) (hef : e ≠ f) (p : E) :
    share p (x f) = ⟪p, at' b c (ang e + Real.pi / 2)⟫_ℝ ^ 2 := by
  have o1 := (hB.1 hv he hev.symm).2
  have o2 := (hB.1 hv hf hfv.symm).2
  have o3 := (hB.1 he hf hef).2
  have fr : Frame (un (x v)) (un (x e)) (un (x f)) :=
    ⟨norm_un (h0 _), norm_un (h0 _), norm_un (h0 _), inner_un o1, inner_un o2, inner_un o3⟩
  have t := A.frame.turn (ang e)
  have n1 := norm_sq_frame fr.na fr.nb fr.nc fr.ab fr.ac fr.bc p p
  have n2 := norm_sq_frame t.na t.nb t.nc t.ab t.ac t.bc p p
  have s1 := A.pole p
  have s2 := A.nbr e o1 p
  rw [share_un p (h0 _)] at s1 s2 ⊢
  linarith [sq (⟪p, un (x v)⟫_ℝ), sq (⟪p, un (x e)⟫_ℝ), sq (⟪p, un (x f)⟫_ℝ), sq (⟪p, a⟫_ℝ),
    sq (⟪p, at' b c (ang e)⟫_ℝ), sq (⟪p, at' b c (ang e + Real.pi / 2)⟫_ℝ)]

/-- The event of `v` in angles. -/
theorem beat_sub {T : Finset (Finset V)} (hT : Bases x T) {ω : V → V → ℝ} (hω : ∀ v u, 0 < ω v u) {ι κ : Type*}
    (φ : ι → ℝ) (hφ : ∀ t ∈ T, v ∈ t → ∃ i, ∃ e ∈ t, e ≠ v ∧ φ i = ang e) (g : κ → V)
    (hg : ∀ u, Blocks (orthGraph x) T v u → ∃ k, g k = u) :
    BeatB (orthGraph x) T x ω v ⊆ WLoss a b c φ (fun k => ang (g k)) fun k => ω (g k) v / ω v (g k) := by
  rintro p ⟨⟨t, ht, hw⟩, u, hu, hlt⟩
  obtain ⟨i, e, he, hev, hi⟩ := hφ t ht hw.1
  obtain ⟨k, rfl⟩ := hg u hu
  obtain ⟨d, hd, d0, d1⟩ := list_other (hT t ht) hw.1 he hev
  have m2 : d 2 ∈ t := (hd.mem _).2 ⟨2, rfl⟩
  have n2 : d 2 ≠ v := by rw [← d0]; exact hd.inj.ne (by decide)
  have n3 : e ≠ d 2 := by rw [← d1]; exact hd.inj.ne (by decide)
  refine ⟨⟨i, ?_, ?_⟩, k, ?_⟩
  · have := hw.2 e he hev
    rwa [A.pole, A.nbr e ((hT t ht).1 hw.1 he hev.symm).2, ← hi] at this
  · have := hw.2 _ m2 n2
    rwa [A.pole, A.third h0 (hT t ht) hw.1 he m2 hev n2 n3, ← hi] at this
  · rw [A.pole, A.nbr _ hu.1.2] at hlt
    rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos (hω _ _) 2)]; linarith

end Azi

/-! ### The contacts supplied by one ray -/

section Contacts
variable [Fintype V]

theorem bases_ok : Bases x (bases (orthGraph x)) := fun _ h => mem_bases.1 h

/-- The number of bases through `u` without a ray of `B`. -/
noncomputable def free (x : V → E) (B : Finset V) (u : V) : ℕ :=
  {C ∈ bases (orthGraph x) | Disjoint B C ∧ u ∈ C}.card

theorem conG_eq (h0 : ∀ v, x v ≠ 0) (g : Finset V → V → V → ℝ) (v : V) :
    conG x (bases (orthGraph x)) g v =
      ∑ B ∈ basesAt (bases (orthGraph x)) v, ∑ u with (orthGraph x).Adj v u, (free x B u : ℝ) * g B v u := by
  unfold conG
  refine Finset.sum_congr (by ext; simp [basesAt]) fun B _ => ?_
  have e : ∀ C ∈ bases (orthGraph x), (∑ u ∈ C with ⟪x v, x u⟫_ℝ = 0, g B v u) =
      ∑ u with (orthGraph x).Adj v u, if u ∈ C then g B v u else 0 := by
    intro C _
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by rintro rfl; exact h0 _ (inner_self_eq_zero.1 h2), h2⟩, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩
  rw [Finset.sum_congr rfl fun C hC => e C (Finset.mem_filter.1 hC).1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [free, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter]

variable (hx : BowTies.IsRays x)
include hx

theorem noSq : NoSquare (orthGraph x) := noSquare_of ⟨hx.ne_zero, hx.not_parallel, fun _ _ h => h.2⟩

omit hx [Fintype V] in
theorem free_self [Fintype V] {B : Finset V} {u : V} (hu : u ∈ B) : free x B u = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun _ _ h => Finset.disjoint_left.1 h.1 hu h.2)

/-- A base through a neighbour `u` of `v` without `v` has no ray of a base through `v` that does not contain `u`. -/
theorem disj {v u : V} (hvu : (orthGraph x).Adj v u) {B C : Finset V} (hB : B ∈ bases (orthGraph x))
    (hC : C ∈ bases (orthGraph x)) (hv : v ∈ B) (hu : u ∈ C) (huB : u ∉ B) (hvC : v ∉ C) : Disjoint B C := by
  rw [Finset.disjoint_left]
  intro w hwB hwC
  have hwv : w ≠ v := fun e => hvC (e ▸ hwC)
  have hwu : w ≠ u := fun e => huB (e ▸ hwB)
  exact hvC (mem_of_two (noSq hx) hC hu hwC hwu.symm hvu (adj_of hB hv hwB hwv.symm))

theorem free_partner {v u : V} (h : Partner (orthGraph x) v u) {B : Finset V} (hB : B ∈ bases (orthGraph x))
    (hv : v ∈ B) : free x B u = numBases (orthGraph x) u := by
  have h2 := (partner_iff.1 h).2
  unfold free numBases basesAt
  congr 1
  ext C
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, disj hx h.1 hB h1 hv h3 (fun hu => h2 ⟨B, hB, hv, hu⟩) fun hv' => h2 ⟨C, h1, hv', h3⟩, h3⟩

theorem free_mate {v u : V} {A B : Finset V} (hA : A ∈ bases (orthGraph x)) (hB : B ∈ bases (orthGraph x))
    (hvA : v ∈ A) (hvB : v ∈ B) (hAB : A ≠ B) (hu : u ∈ A) (huv : u ≠ v) :
    free x B u + 1 = numBases (orthGraph x) u := by
  have hvu := adj_of hA hvA hu huv.symm
  have huB : u ∉ B := fun h => hAB (base_unique (noSq hx) hA hB huv hu hvA h hvB)
  have e : {C ∈ bases (orthGraph x) | Disjoint B C ∧ u ∈ C} = (basesAt (bases (orthGraph x)) u).erase A := by
    ext C
    simp only [Finset.mem_filter, Finset.mem_erase, basesAt]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨fun e => Finset.disjoint_left.1 h2 hvB (e ▸ hvA), h1, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h2, disj hx hvu hB h2 hvB h3 huB fun hvC => h1 (base_unique (noSq hx) h2 hA huv h3 hvC hu hvA), h3⟩
  have hm : A ∈ basesAt (bases (orthGraph x)) u := by simp [basesAt, hA, hu]
  rw [free, e, Finset.card_erase_of_mem hm, numBases]
  have := Finset.card_pos.2 ⟨A, hm⟩
  omega

end Contacts

end TurnsHarmonic
