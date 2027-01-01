import SeventyTwo.Statement
import SeventyTwo.Centres
import SeventyTwo.Euler
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Algebra.Order.Chebyshev

/-!
# From arrangements to right angles (104c, section 3)
-/

open Finset TriangleRules
open scoped InnerProductSpace
open Classical

namespace SeventyTwo

/-- The coordinates of the rays. -/
def co {V : Type} (x : V → E) : V → V3 := fun v i => x v i

theorem D_co {V : Type} (x : V → E) (v w : V) : D (co x v) (co x w) = ⟪x v, x w⟫_ℝ := by
  simp [D, co, PiLp.inner_apply, Fin.sum_univ_three]; ring

variable {V : Type} [Fintype V] {x : V → E}

theorem co_ne (h : Rays x) (v : V) : co x v ≠ 0 := fun h0 => h.ne_zero v (by
  ext i; exact congrFun h0 i)

theorem co_par (h : Rays x) {v w : V} {c : ℝ} (hc : co x w = c • co x v) : w = v := by
  by_contra hne
  exact h.not_parallel v w (fun e => hne e.symm) c (by ext i; simpa [co] using congrFun hc i)

theorem co_X (h : Rays x) {v w : V} (hne : v ≠ w) : X (co x v) (co x w) ≠ 0 := fun h0 => by
  obtain ⟨c, hc⟩ := par_of_X (co_ne h v) h0
  exact hne (co_par h hc).symm

theorem mem_nb {v w : V} : w ∈ (orthGraph x).neighborFinset v ↔ v ≠ w ∧ D (co x v) (co x w) = 0 := by
  rw [SimpleGraph.mem_neighborFinset, D_co]; rfl

/-- The lines through the point `v` are those of its neighbours. -/
theorem zer_co (h : Rays x) (v : V) : zer (sg (co x) (co x v)) = (orthGraph x).neighborFinset v := by
  ext w; rw [mem_zer, sg_zero, mem_nb, D_comm]
  refine ⟨fun h0 => ⟨?_, h0⟩, fun h0 => h0.2⟩
  rintro rfl; exact co_ne h v (D_self_eq h0)

theorem card_zer_co (h : Rays x) (v : V) : (zer (sg (co x) (co x v))).card = deg x v := by
  rw [zer_co h, deg, SimpleGraph.card_neighborFinset_eq_degree]

theorem good (h : Rays x) [Nonempty V] (h3 : ∀ v, 3 ≤ deg x v) : Good (co x) := by
  refine ⟨fun i j hij => co_X h hij, fun z hz => ?_⟩
  by_contra hc; push Not at hc
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 := h3 v
  rw [← card_zer_co h] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < (zer (sg (co x) (co x v))).card)
  rw [mem_zer, sg_zero, D_comm] at ha hb
  have hvz : X (co x v) z ≠ 0 := fun h0 => by
    obtain ⟨c, rfl⟩ := par_of_X (co_ne h v) h0
    have := hc v
    rw [D_smul] at this
    rcases mul_eq_zero.1 this with rfl | h'
    · exact hz (zero_smul _ _)
    · exact co_ne h v (D_self_eq h')
  obtain ⟨c, hc'⟩ := par_of_two hvz (co_ne h a) ha (by rw [D_comm]; exact hc a) hb
    (by rw [D_comm]; exact hc b)
  exact hab (co_par h hc').symm

theorem ray_vert (h : Rays x) (h3 : ∀ v, 3 ≤ deg x v) (v : V) :
    sg (co x) (co x v) ∈ verts (co x) := by
  have h1 := h3 v
  rw [← card_zer_co h] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < (zer (sg (co x) (co x v))).card)
  exact mem_verts.2 ⟨⟨_, co_ne h v, rfl⟩, a, b, hab, mem_zer.1 ha, mem_zer.1 hb⟩

/-- Different rays are different points, also up to sign. -/
theorem ray_inj (h : Rays x) (h3 : ∀ v, 3 ≤ deg x v) {v w : V}
    (he : zer (sg (co x) (co x v)) = zer (sg (co x) (co x w))) : v = w := by
  have h1 := h3 v
  rw [← card_zer_co h] at h1
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < (zer (sg (co x) (co x v))).card)
  have ha' := he ▸ ha
  have hb' := he ▸ hb
  rw [mem_zer, sg_zero] at ha hb ha' hb'
  obtain ⟨c, hc⟩ := par_of_two (co_X h hab) (co_ne h v) ha hb ha' hb'
  exact (co_par h hc).symm

theorem zer_neg {L : Type} [Fintype L] [DecidableEq L] (v : Sg L) : zer (-v) = zer v := by
  ext i; simp [mem_zer]

theorem heavy (h : Rays x) [Nonempty V] (h3 : ∀ v, 3 ≤ deg x v) :
    (arr (good h h3)).Heavy2 := by
  intro a
  have h1 := h3 a
  rw [← card_zer_co h] at h1
  obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.1 (by omega : 1 < (zer (sg (co x) (co x a))).card)
  rw [mem_zer, sg_zero, D_comm] at hb hc
  refine ⟨_, ray_vert h h3 b, _, ray_vert h h3 c, sg_zero.2 hb, sg_zero.2 hc, ?_, ?_, ?_, ?_⟩
  · have := h3 b; rw [← card_zer_co h] at this; unfold Arr.Od; omega
  · have := h3 c; rw [← card_zer_co h] at this; unfold Arr.Od; omega
  · intro e; exact hbc (ray_inj h h3 (by rw [e]))
  · intro e; exact hbc (ray_inj h h3 (by rw [e, zer_neg]))

/-- Every two lines meet in one point, that is, in two antipodal vertices. -/
theorem pairs_count {L : Type} [Fintype L] [DecidableEq L] (A : Arr L) :
    ∑ v ∈ A.V, (zer v).card * ((zer v).card - 1) = 2 * (Fintype.card L * (Fintype.card L - 1)) := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A.V)
    (t := (univ : Finset L).offDiag) (fun v p => v p.1 = 0 ∧ v p.2 = 0)
  have h1 : ∀ v ∈ A.V, (bipartiteAbove (fun (v : Sg L) (p : L × L) => v p.1 = 0 ∧ v p.2 = 0)
      (univ : Finset L).offDiag v).card = (zer v).card * ((zer v).card - 1) := by
    intro v _
    rw [Nat.mul_sub_one, ← offDiag_card]
    congr 1; ext p; simp [bipartiteAbove, mem_zer, mem_offDiag]; tauto
  have h2 : ∀ p ∈ (univ : Finset L).offDiag, (bipartiteBelow
      (fun (v : Sg L) (p : L × L) => v p.1 = 0 ∧ v p.2 = 0) A.V p).card = 2 := by
    rintro ⟨i, j⟩ hp
    have hij : i ≠ j := (mem_offDiag.1 hp).2.2
    obtain ⟨v, hv, vi, vj⟩ := A.V_exists i j hij
    rw [card_eq_two]
    obtain ⟨k, hk⟩ := A.V_ne v hv
    refine ⟨v, -v, fun e => neg_ne hk (congrFun e k).symm, ?_⟩
    ext w; simp only [bipartiteBelow, mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hw, wi, wj⟩; exact A.V_unique v hv w hw i j hij vi vj wi wj
    · rintro (rfl | rfl)
      · exact ⟨hv, vi, vj⟩
      · exact ⟨A.V_neg v hv, by simp [vi], by simp [vj]⟩
  rw [sum_congr rfl h1, sum_congr rfl h2] at h
  rw [h, sum_const, smul_eq_mul, offDiag_card, card_univ, Nat.mul_sub_one, mul_comm]

/-- **104c (6)**, every vertex counted together with its antipode. -/
theorem six {L : Type} [Fintype L] [DecidableEq L] (A : Arr L) (H : A.Heavy2) :
    ∑ v ∈ A.V.filter (fun v => ¬Arr.Od v), (9 * ((zer v).card : ℤ) ^ 2 + 65 * (zer v).card - 254) ≤
      22 * ((Fintype.card L : ℤ) * (Fintype.card L - 1)) - 420 := by
  have h := A.arrangement H
  have h1 := pairs_count A
  have e : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℤ) = k * (k - 1) := by
    intro k; cases k <;> simp
  have h2 : (∑ v ∈ A.V, ((zer v).card : ℤ) * ((zer v).card - 1)) =
      2 * ((Fintype.card L : ℤ) * (Fintype.card L - 1)) := by
    rw [← e, ← sum_congr rfl fun v _ => e _]; exact_mod_cast h1
  rw [← sum_filter_add_sum_filter_not A.V (fun v => Arr.Od v)] at h2
  have h3 : (∑ v ∈ A.V.filter (fun v => Arr.Od v), ((zer v).card : ℤ) * ((zer v).card - 1)) =
      2 * A.nt := by
    rw [Arr.nt, sum_congr rfl fun v hv => ?_, sum_const, nsmul_eq_mul, mul_comm]
    have := (mem_filter.1 hv).2
    unfold Arr.Od at this; rw [this]; norm_num
  have h4 : ∑ v ∈ A.V.filter (fun v => ¬Arr.Od v),
      (9 * ((zer v).card : ℤ) ^ 2 + 65 * (zer v).card - 254) =
      11 * ∑ v ∈ A.V.filter (fun v => ¬Arr.Od v), ((zer v).card : ℤ) * ((zer v).card - 1) +
      2 * ∑ v ∈ A.V.filter (fun v => ¬Arr.Od v),
        (-((zer v).card : ℤ) ^ 2 + 38 * (zer v).card - 127) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
  rw [h4]; linarith

theorem sum_deg : ∑ v, deg x v = 2 * angles x :=
  SimpleGraph.sum_degrees_eq_twice_card_edges _

theorem weightedBound : WeightedBound := by
  intro V _ _ x h h3
  have h6 := six (arr (good h h3)) (heavy h h3)
  set A := arr (good h h3) with hA
  let p : V → Sg V := fun v => sg (co x) (co x v)
  have hpV : ∀ v, p v ∈ A.V := ray_vert h h3
  have hc : ∀ v, (zer (p v)).card = deg x v := card_zer_co h
  have i1 : Function.Injective p := fun v w e => ray_inj h h3 (by
    change zer (p v) = zer (p w); rw [e])
  have i2 : Function.Injective fun v => -p v := fun v w e => i1 (neg_injective e)
  have hdis : Disjoint (univ.image p) (univ.image fun v => -p v) := by
    rw [disjoint_left]; intro s hs ht
    obtain ⟨v, -, rfl⟩ := mem_image.1 hs
    obtain ⟨w, -, e⟩ := mem_image.1 ht
    have hwv : w = v := ray_inj h h3 (by
      change zer (p w) = zer (p v); rw [← e, zer_neg])
    subst hwv
    obtain ⟨k, hk⟩ := A.V_ne _ (hpV w)
    exact neg_ne hk (congrFun e k)
  have hsub : univ.image p ∪ univ.image (fun v => -p v) ⊆ A.V.filter fun v => ¬Arr.Od v := by
    intro s hs
    have := h3
    rcases mem_union.1 hs with hs | hs <;> obtain ⟨v, -, rfl⟩ := mem_image.1 hs
    · refine mem_filter.2 ⟨hpV v, ?_⟩
      have := h3 v; rw [← hc] at this; unfold Arr.Od; omega
    · refine mem_filter.2 ⟨A.V_neg _ (hpV v), ?_⟩
      have := h3 v; rw [← hc] at this; unfold Arr.Od; rw [zer_neg]; omega
  have hle := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun v => 9 * ((zer v).card : ℤ) ^ 2 + 65 * (zer v).card - 254) fun v hv _ => by
      have h2 := A.V_two v (mem_filter.1 hv).1
      have := (mem_filter.1 hv).2
      unfold Arr.Od at this
      have : (3 : ℤ) ≤ (zer v).card := by exact_mod_cast (by omega : 3 ≤ (zer v).card)
      nlinarith
  rw [sum_union hdis, sum_image fun a _ b _ e => i1 e, sum_image fun a _ b _ e => i2 e] at hle
  simp only [zer_neg, hc] at hle
  have hs : (∑ v, (deg x v : ℤ)) = 2 * angles x := by exact_mod_cast sum_deg
  have e : ∑ v, (9 * (deg x v : ℤ) ^ 2 + 65 * deg x v - 254) = 164 * ∑ v, (deg x v : ℤ)
      - 524 * Fintype.card V + 9 * ∑ v, ((deg x v : ℤ) - 5) * (deg x v - 6) := by
    rw [mul_sum, mul_sum, show (524 : ℤ) * Fintype.card V = ∑ _v : V, (524 : ℤ) by
      simp [mul_comm], ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  rw [e, hs] at hle
  linarith

/-- Two rays have at most one common neighbour: `Σ d(d-1) ≤ n(n-1)`. -/
theorem paths (h : Rays x) :
    ∑ v, deg x v * (deg x v - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  have hh := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (univ : Finset V))
    (t := (univ : Finset V).offDiag)
    (fun v p => p.1 ∈ (orthGraph x).neighborFinset v ∧ p.2 ∈ (orthGraph x).neighborFinset v)
  have h1 : ∀ v ∈ (univ : Finset V), (bipartiteAbove (fun (v : V) (p : V × V) =>
      p.1 ∈ (orthGraph x).neighborFinset v ∧ p.2 ∈ (orthGraph x).neighborFinset v)
      (univ : Finset V).offDiag v).card = deg x v * (deg x v - 1) := by
    intro v _
    rw [Nat.mul_sub_one, deg, ← SimpleGraph.card_neighborFinset_eq_degree, ← offDiag_card]
    congr 1; ext p; simp only [bipartiteAbove, mem_filter, mem_offDiag, mem_univ, true_and]; tauto
  have h2 : ∀ p ∈ (univ : Finset V).offDiag, (bipartiteBelow (fun (v : V) (p : V × V) =>
      p.1 ∈ (orthGraph x).neighborFinset v ∧ p.2 ∈ (orthGraph x).neighborFinset v)
      univ p).card ≤ 1 := by
    rintro ⟨i, j⟩ hp
    have hij : i ≠ j := (mem_offDiag.1 hp).2.2
    rw [card_le_one]
    intro v hv w hw
    simp only [bipartiteBelow, mem_filter, mem_nb, mem_univ, true_and] at hv hw
    obtain ⟨c, hc⟩ := par_of_two (co_X h hij) (co_ne h v) ((D_comm _ _).trans hv.1.2)
      ((D_comm _ _).trans hv.2.2) ((D_comm _ _).trans hw.1.2) ((D_comm _ _).trans hw.2.2)
    exact (co_par h hc).symm
  rw [sum_congr rfl h1] at hh
  rw [hh]
  refine le_trans (sum_le_sum h2) ?_
  rw [sum_const, smul_eq_mul, mul_one, offDiag_card, card_univ, Nat.mul_sub_one]

/-- `4 m² ≤ n (n (n - 1) + 2 m)`. -/
theorem cauchy (h : Rays x) : (2 * angles x : ℤ) ^ 2 ≤
    Fintype.card V * ((Fintype.card V : ℤ) * (Fintype.card V - 1) + 2 * angles x) := by
  have h1 := paths h
  have e : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℤ) = k * (k - 1) := by
    intro k; cases k <;> simp
  have h2 : ∑ v, (deg x v : ℤ) * (deg x v - 1) ≤
      (Fintype.card V : ℤ) * (Fintype.card V - 1) := by
    rw [← e, ← sum_congr rfl fun v _ => e _]; exact_mod_cast h1
  have hs : (∑ v, (deg x v : ℤ)) = 2 * angles x := by exact_mod_cast sum_deg
  have h3 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => (deg x v : ℤ))
  have h4 : ∑ v, (deg x v : ℤ) ^ 2 = ∑ v, (deg x v : ℤ) * (deg x v - 1) + 2 * angles x := by
    rw [← hs, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
  rw [hs, h4, card_univ] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- Leave out one ray. -/
theorem drop (v : V) : angles x ≤ angles (fun w : ({v}ᶜ : Set V) => x w) + deg x v := by
  have h1 := (orthGraph x).card_edgeFinset_induce_compl_singleton v
  rw [SimpleGraph.card_edgeFinset_deleteIncidenceSet] at h1
  have h2 : orthGraph (fun w : ({v}ᶜ : Set V) => x w) = (orthGraph x).induce {v}ᶜ := by
    ext a b; simp [orthGraph, Subtype.ext_iff]
  have h3 : angles (fun w : ({v}ᶜ : Set V) => x w) = ((orthGraph x).induce {v}ᶜ).edgeFinset.card := by
    unfold angles; congr!
  rw [h3, deg]
  have h4 : ((orthGraph x).induce {v}ᶜ).edgeFinset.card =
      (orthGraph x).edgeFinset.card - (orthGraph x).degree v := by convert h1
  rw [h4, angles]; omega

/-- The bound holds from one ray on. -/
theorem bound_pos (V : Type) [Fintype V] (x : V → E) (h : Rays x) (hn : 1 ≤ Fintype.card V) :
    (328 * angles x : ℤ) ≤ 11 * (Fintype.card V : ℤ) ^ 2 + 513 * Fintype.card V - 210 := by
  induction hk : Fintype.card V using Nat.strong_induction_on generalizing V with
  | _ k ih =>
    by_cases h7 : k ≤ 7
    · have hc := cauchy h
      rw [hk] at hc hn
      have hm : (0 : ℤ) ≤ angles x := by positivity
      generalize (angles x : ℤ) = m at hc hm ⊢
      interval_cases k <;> push_cast at hc ⊢ <;> nlinarith
    · by_cases h3 : ∀ v, 3 ≤ deg x v
      · have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
        have hw := weightedBound V x h h3
        have : (0 : ℤ) ≤ ∑ v, ((deg x v : ℤ) - 5) * (deg x v - 6) := by
          refine sum_nonneg fun v _ => ?_
          rcases le_or_gt (deg x v : ℤ) 5 with g | g
          · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
          · exact mul_nonneg (by linarith) (by linarith [Int.add_one_le_iff.2 g])
        rw [hk] at hw; linarith
      · push Not at h3
        obtain ⟨v, hv⟩ := h3
        have hcard : Fintype.card ({v}ᶜ : Set V) = k - 1 := by
          rw [Fintype.card_compl_set, hk]; simp
        have := ih (k - 1) (by omega) ({v}ᶜ : Set V) (fun w => x w)
          ⟨fun w => h.ne_zero w, fun a b hab => h.not_parallel a b fun e => hab (Subtype.ext e)⟩
          (by omega) hcard
        have hd := drop (x := x) v
        have hk1 : ((k - 1 : ℕ) : ℤ) = k - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ k)]; ring
        rw [hk1] at this
        have hd' : (angles x : ℤ) ≤ angles (fun w : ({v}ᶜ : Set V) => x w) + 2 := by
          exact_mod_cast hd.trans (by omega)
        have h8 : (8 : ℤ) ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
        nlinarith

theorem bound : Bound := fun V _ x h hn => bound_pos V x h (by omega)

/-- The bounds of 104b and of 104 for arbitrary families (without the sum over the degrees)
follow. -/
theorem bound104 (V : Type) [Fintype V] (x : V → E) (h : Rays x) (hn : 4 ≤ Fintype.card V) :
    (88 * angles x : ℤ) ≤ 3 * (Fintype.card V : ℤ) ^ 2 + 137 * Fintype.card V - 50 ∧
    (28 * angles x : ℤ) ≤ (Fintype.card V : ℤ) * (Fintype.card V + 44) - 18 := by
  have h1 := bound V x h hn
  have h2 : (4 : ℤ) ≤ Fintype.card V := by exact_mod_cast hn
  constructor <;> nlinarith

/-- The table of 104c. -/
theorem table : AtMost 26 62 ∧ AtMost 27 66 ∧ AtMost 28 69 ∧ AtMost 29 72 ∧ AtMost 30 76 ∧
    AtMost 31 80 := by
  have key : ∀ n m : ℕ, 4 ≤ n → (11 * (n : ℤ) ^ 2 + 513 * n - 210 < 328 * (m + 1)) → AtMost n m := by
    intro n m hn hm V _ x h hc
    have := bound V x h (by omega)
    rw [hc] at this
    have : (angles x : ℤ) < m + 1 := by linarith
    exact_mod_cast Int.lt_add_one_iff.1 this
  refine ⟨key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_, key _ _ ?_ ?_,
    key _ _ ?_ ?_⟩ <;> norm_num

end SeventyTwo
