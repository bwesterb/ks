import FlatBudget.Budget
import FrameForest.Counts

/-!
# The average over all directions (math-model 033b, inequality (1))

`A = 155524` in units of `10⁻⁷`.  A ray `v` with `m` extra neighbours in `k ≤ 2` bases, `z` shared mates
(over its bases, only for a shared ray), costs at most `(k m + z) A`; the costs add up to at least 1.
From `FlatBudget`: `Lo` (the directions where `v` wins a base and is beaten), `cover`, `lo_deg`, `Z`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace FrameForest

open Classical TriangleRules
open NoFourfold (Covered Shared through Extra)
open TakeOver PatternRule FlatBudget

/-! ### Two bases, three neighbours -/

lemma loss_congr {ι κ ι' κ' : Type*} (f : ι' ≃ ι) (g : κ' ≃ κ) (a b c : E) (Φ : ι → ℝ) (Θ : κ → ℝ) :
    SharedWinner.Loss a b c Φ Θ = SharedWinner.Loss a b c (Φ ∘ f) (Θ ∘ g) := by
  ext p
  constructor
  · rintro ⟨⟨i, h⟩, k, h'⟩
    exact ⟨⟨f.symm i, by simpa using h⟩, g.symm k, by simpa using h'⟩
  · rintro ⟨⟨i, h⟩, k, h'⟩
    exact ⟨⟨f i, h⟩, g k, h'⟩

/-- `U(3) ≤ 555942`. -/
theorem two_three' {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] {a : E} {B : ι → E × E} {U : κ → E}
    (h : Around a B U) (hi : Fintype.card ι = 2) (hk : Fintype.card κ = 3) :
    dir.real (LS a B U) ≤ 555942 / 10 ^ 7 := by
  obtain ⟨a', b, c, Φ, Θ, fr, hs⟩ := ls_sub h
  refine (measureReal_mono hs).trans ?_
  rw [loss_congr (Fintype.equivFinOfCardEq hi).symm (Fintype.equivFinOfCardEq hk).symm]
  refine (SharedWinner.loss_three fr _ _).trans (by norm_num)

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

omit [Fintype V] in
lemma lf_two_three' (hx : TakeOver.Position G x) {v : V} {S : Finset (Finset V)} {U : Finset V}
    (hS : ∀ t ∈ S, G.IsNClique 3 t ∧ v ∈ t)
    (hU : ∀ u ∈ U, G.Adj v u) (cS : S.card = 2) (cU : U.card = 3) :
    dir.real (LF x v S U) ≤ 555942 / 10 ^ 7 := by
  obtain ⟨B, h, hs⟩ := lf_around hx hS hU
  have : Nonempty S := (Finset.card_pos.1 (by omega)).to_subtype
  exact (measureReal_mono hs).trans (two_three' h (by simpa using cS) (by simpa using cU))

/-- `z`: the shared mates of `v`, if `v` is shared itself. -/
noncomputable def zs (T : Finset (Finset V)) (v : V) : ℕ := if Shared T v then Z T v else 0

/-- **Every ray**: `(k m + z) A`. -/
theorem cost_any (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {v : V} (hv : (through T v).card ≤ 2) :
    dir.real (Lo G T x v) ≤
      155524 / 10 ^ 7 * ((through T v).card * (ext G T v).card + zs T v) := by
  refine (lo_deg hx hT v).trans_eq ?_
  congr 1
  have h1 : ∀ t ∈ through T v, (deg G T t v : ℝ) =
      (ext G T v).card + ∑ s ∈ (through T v).erase t, ((mt T s v).card : ℝ) := fun t ht => by
    rw [deg_eq hT hL ht]; push_cast; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  unfold zs
  split_ifs with hs
  · have h2 : (through T v).card = 2 := le_antisymm hv (shared_iff.1 hs)
    obtain ⟨s, t, hst, h⟩ := Finset.card_eq_two.1 h2
    unfold Z
    rw [h, Finset.sum_pair hst, Finset.sum_pair hst]
    have e1 : ({s, t} : Finset (Finset V)).erase s = {t} := by
      rw [Finset.erase_insert (by simpa using hst)]
    have e2 : ({s, t} : Finset (Finset V)).erase t = {s} := by
      rw [Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm)]
    rw [e1, e2, Finset.sum_singleton, Finset.sum_singleton]; push_cast; ring
  · rw [shared_iff] at hs
    rw [Nat.cast_zero]
    refine Finset.sum_eq_zero fun t ht => ?_
    have : (through T v).erase t = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem ht]; omega
    rw [this, Finset.sum_empty]

/-- **A shared ray with four or more neighbours that may beat it**: `(m + z) A`. -/
theorem cost_many (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {v : V} (hv : (through T v).card = 2) (h4 : 4 ≤ (ext G T v).card + Z T v) :
    dir.real (Lo G T x v) ≤ 155524 / 10 ^ 7 * ((ext G T v).card + Z T v) := by
  have c := card_blk (G := G) hL (Finset.Subset.refl (through T v))
  change (blk G T v (through T v)).card = _ + Z T v at c
  have := (lo_all hT hL v (x := x)).trans
    (lf_two_many hx (cl hT) (fun u hu => adj_blk hT subset_rfl hu) hv (by omega))
  rw [c] at this; push_cast at this; linarith

/-- **A shared ray with exactly three**: `555942`. -/
theorem cost_three (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t) (hL : Linear T)
    {v : V} (hv : (through T v).card = 2) (h3 : (ext G T v).card + Z T v = 3) :
    dir.real (Lo G T x v) ≤ 555942 / 10 ^ 7 := by
  have c := card_blk (G := G) hL (Finset.Subset.refl (through T v))
  change (blk G T v (through T v)).card = _ + Z T v at c
  exact (lo_all hT hL v (x := x)).trans
    (lf_two_three' hx (cl hT) (fun u hu => adj_blk hT subset_rfl hu) hv (by omega))

/-- **Inequality (1) of math-model 033b with savings.**  `s v` is any amount by which the cost of `v`
is known to be smaller than `(k m + z) A`. -/
theorem average (hx : TakeOver.Position G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
    (hG : GraphUncolourable G T) (s : V → ℕ)
    (hs : ∀ v, dir.real (Lo G T x v) ≤
      (155524 * ((through T v).card * (ext G T v).card + zs T v) - s v) / 10 ^ 7) :
    10 ^ 7 + ∑ v, s v ≤ 155524 * (∑ v, (through T v).card * (ext G T v).card + 2 * numPairs T) := by
  have h := cover hx hT hG
  have h1 : (1:ℝ) ≤ ∑ v, ((155524:ℝ) * ((through T v).card * (ext G T v).card + zs T v) - s v) / 10 ^ 7 :=
    h.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => measureReal_nonneg).trans (Finset.sum_le_sum fun v _ => hs v))
  rw [← Finset.sum_div, le_div_iff₀ (by positivity), Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib] at h1
  have h2 : ∑ v, zs T v = 2 * numPairs T := by
    rw [← sum_Z, Finset.sum_filter]; rfl
  have h3 : (∑ v, (zs T v : ℝ)) = 2 * numPairs T := by exact_mod_cast h2
  rw [h3] at h1
  have : (10 ^ 7 + ∑ v, (s v : ℝ)) ≤
      155524 * (∑ v, ((through T v).card * (ext G T v).card : ℝ) + 2 * numPairs T) := by linarith
  exact_mod_cast this

end FrameForest
