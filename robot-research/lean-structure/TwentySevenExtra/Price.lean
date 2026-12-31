import TwentySevenExtra.Statement
import BlockedCandidates.Second

/-!
# A sharper price of a centre of code 10 with many extra neighbours

056r and 056t take the price from the table `U` of 046f, which counts the blockers on a circle.  The library `BlockedCandidates` uses `155524 (m + 1)` there, which is too much at
`m = 6` in the tree.  `price10`: for `m ≥ 5` the two bases one after the other cost at most `V(m) + V(m + 1)`.
-/

open MeasureTheory
open scoped InnerProductSpace

namespace TwentySevenExtra

open Classical TriangleRules ReflectedRepairs SinksCandidates
open NoFourfold (Covered Shared through)
open FlatBudget TakeOver PatternRule BlockedCandidates
open SixCycles (savS savS_nonneg star_savS)

/-- The price of a centre of code `ab` with `m` extra neighbours. -/
def price10 (a b m : ℕ) : ℕ := if a = 1 ∧ b = 0 ∧ 5 ≤ m then vv m + vv (m + 1) else price a b m

variable {V : Type} [Fintype V] {G : SimpleGraph V} {T : Finset (Finset V)} {x : V → E}

lemma vv_big {m : ℕ} (h : 5 ≤ m) : 311048 ≤ vv m := by unfold vv; rw [min_eq_right (by omega)]; omega

section
variable (hx : IsEmbedding G x) (hT : ∀ t ∈ T, G.IsNClique 3 t)
include hx hT

/-- One base after the other. -/
lemma lo_both {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t}) : mass (Lo G T x a) ≤ vv (ex G T a + cm T t a) + vv (ex G T a + cm T s a) := by
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have hs : s ∈ through T a := by rw [h]; simp
  have ht : t ∈ through T a := by rw [h]; simp
  have et : (through T a).erase t = {s} := by rw [h, Finset.pair_comm, Finset.erase_insert (by simpa using hst.symm)]
  have o := on_ge hP hT hL hst h
  have sub : On G T x a t ⊆ LF x a {t} (blk G T a {s}) := by
    rintro p ⟨⟨r, hr, hw, u, hu, hb⟩, hwt, hh⟩
    obtain rfl := hh r hr hw
    refine ⟨⟨r, by simp, hwt⟩, u, ?_, hb⟩
    have := (counts_mem hT hL hr).1 hu
    rwa [et] at this
  have cc : (blk G T a {s}).card = ex G T a + cm T s a := by
    rw [card_blk hL (Finset.singleton_subset_iff.2 hs), Finset.sum_singleton]; rfl
  have lv := lf_vv hP (cl hT t ht).1 (cl hT t ht).2 (U := blk G T a {s}) fun u hu => adj_blk hT (Finset.singleton_subset_iff.2 hs) hu
  rw [cc] at lv
  have m1 := mass_mono sub
  have m2 : mass (LF x a {t} (blk G T a {s})) ≤ vv (ex G T a + cm T s a) := by unfold mass; linarith
  linarith

/-- **A centre takes one offer in each of its bases**, with the sharper price. -/
theorem centre_ok10 {b : Bool} {a : V} {s t : Finset V} (hst : s ≠ t) (h : through T a = {s, t})
    (hm : cm T s a + cm T t a ≤ 1 → 1 ≤ ex G T a) {r r' : ℝ} (h1 : Rew b G T x a s r) (h2 : Rew b G T x a t r') :
    mass (StarS G T x a) + r + r' ≤ price10 (max (cm T s a) (cm T t a)) (min (cm T s a) (cm T t a)) (ex G T a) := by
  unfold price10
  split_ifs with c
  swap
  · exact centre_ok hx hT hst h hm h1 h2
  obtain ⟨c1, c2, c5⟩ := c
  have hP := pos_of hx
  have hL := linear_of_embedding hx hT
  have sm := vv_big c5
  have sm' := vv_big (show 5 ≤ ex G T a + 1 by omega)
  have U : mass (Lo G T x a) ≤ ((vv (ex G T a) + vv (ex G T a + 1) : ℕ) : ℝ) := by
    have := lo_both hx hT hst h
    have : (cm T s a = 0 ∧ cm T t a = 1) ∨ (cm T s a = 1 ∧ cm T t a = 0) := by omega
    push_cast
    rcases this with ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp only [e, e', add_zero] at * <;> linarith
  have key : ∀ {s t : Finset V} {r : ℝ}, s ≠ t → through T a = {s, t} → cm T s a + cm T t a = 1 → Rew b G T x a t r →
      r ≤ savS G T x a t + (((vv (ex G T a) + vv (ex G T a + 1) : ℕ) : ℝ) - mass (Lo G T x a)) / 2 := by
    intro s t r hst h one hr
    have ht : t ∈ through T a := by rw [h]; simp
    have sh : Shared T a := shared_iff.2 (by rw [h, Finset.card_pair hst])
    have S0 := savS_nonneg (G := G) (T := T) (x := x) a t
    rcases hr with rfl | ⟨J, q, ⟨o1, -⟩, rfl⟩
    · linarith
    have cj : cm T t a + 1 = (sharedIn T t).card := by
      have := card_mt ht sh
      have p : 0 < (sharedIn T t).card := Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨(mem_through.1 ht).2, sh⟩⟩
      show (mt T t a).card + 1 = _; omega
    have o := on_ge hP hT hL hst h
    unfold kd
    rw [far_eq hT hst h, ← cj]
    have sm : (311048 : ℝ) ≤ vv (ex G T a) := by exact_mod_cast sm
    have sm' : (311048 : ℝ) ≤ vv (ex G T a + 1) := by exact_mod_cast sm'
    generalize savS G T x a t = S at *
    generalize mass (Lo G T x a) = P at *
    generalize mass (On G T x a t) = O at *
    push_cast at U ⊢
    have e : S + ((vv (ex G T a) : ℝ) + vv (ex G T a + 1) - P) / 2 = (2 * S + ((vv (ex G T a) : ℝ) + vv (ex G T a + 1) - P)) / 2 := by ring
    rw [e]
    have : (cm T s a = 0 ∧ cm T t a = 1) ∨ (cm T s a = 1 ∧ cm T t a = 0) := by omega
    rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] <;> rw [e2] at o <;> norm_num [save] <;> (try simp only [add_zero] at o)
    · exact half_max ((min_le_right _ _).trans (by linarith)) (by linarith)
    · exact half_max (by linarith) (by linarith)
  have k2 := key hst h (by omega) h2
  have k1 := key hst.symm (h.trans (Finset.pair_comm _ _)) (by omega) h1
  have := star_savS hT hL (G := G) (x := x) hst (show s ∈ through T a by rw [h]; simp)
  linarith

variable (hS : SavingsTable) (hF : Flat T) (a b : V → ℕ) (hab : ∀ v, Shared T v → OfType T v (a v) (b v) ∧ b v ≤ a v)
  (hm : ∀ v ∈ priv T, 1 ≤ ex G T v) (hm' : ∀ v, Shared T v → a v + b v ≤ 1 → 1 ≤ ex G T v)
include hS hF hab hm hm'

/-- **All costs and all savings**, with the sharper price. -/
theorem all_costs10 (c : Bool) : ∑ v ∈ priv T, cost c G T x v + ∑ v with Shared T v, mass (StarS G T x v) + ∑ t ∈ T, (saving c G T t : ℝ) ≤
    ∑ v ∈ priv T, pr c (ex G T v) + ∑ v with Shared T v, (price10 (a v) (b v) (ex G T v) : ℝ) := by
  have ch : ∀ t : Finset V, ∃ h : V → ℝ, t ∈ T → (∀ a ∈ t, Ok c G T x a t (h a)) ∧ (saving c G T t : ℝ) ≤ ∑ a ∈ t, h a := fun t => by
    by_cases ht : t ∈ T
    · obtain ⟨h, hh⟩ := base_save hS hT hF hx c ht hm; exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun h => absurd h ht⟩
  choose h hh using ch
  have s1 := Finset.sum_le_sum fun t ht => (hh t ht).2
  rw [sum_flat hF fun v t => h t v] at s1
  have s2 : ∑ v ∈ priv T, cost c G T x v + ∑ t ∈ T, ∑ v ∈ t with (through T v).card = 1, h t v ≤ ∑ v ∈ priv T, pr c (ex G T v) := by
    rw [sum_priv, sum_priv, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v hv => ((hh t ht).1 v (Finset.mem_filter.1 hv).1).1 (Finset.mem_filter.1 hv).2
  have s3 : ∑ v with Shared T v, mass (StarS G T x v) + ∑ v with Shared T v, ∑ s ∈ through T v, h s v ≤
      ∑ v with Shared T v, (price10 (a v) (b v) (ex G T v) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv => ?_
    have sh := (Finset.mem_filter.1 hv).2
    obtain ⟨⟨s, t, hst, e, e1, e2⟩, le⟩ := hab v sh
    have hs := mem_through.1 (show s ∈ through T v by rw [e]; simp)
    have ht := mem_through.1 (show t ∈ through T v by rw [e]; simp)
    have := centre_ok10 hx hT hst e (b := c) (by rw [e1, e2]; exact hm' v sh) (((hh s hs.1).1 v hs.2).2 sh) (((hh t ht.1).1 v ht.2).2 sh)
    rw [e1, e2, max_eq_left le, min_eq_right le] at this
    rw [e, Finset.sum_pair hst]
    linarith
  linarith
end

end TwentySevenExtra
