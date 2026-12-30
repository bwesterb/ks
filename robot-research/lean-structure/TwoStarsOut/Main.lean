import TwoStarsOut.Rows
import TwoStarsOut.Loss

/-!
# The theorem for any list of bases

At a centre with three joined bases (`exists_closed`) some ray of `A` has `cos² = 1/6` with the centre.  It
belongs to one base of the star; the two leaves `m`, `n` of that base are beaten by two or three, and by
one or two rays.  Each of them stays at least `0.003` below its allowance (`save_two`, `save_one`).
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace TwoStarsOut

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false

open Classical TriangleRules NoFourfold
open StarBases PatternRule Polygon
open TakeOver (share)
open TwoStars (IsTwoStars allow loose)

variable {V : Type} [Fintype V] {x : V → E} {T : Finset (Finset V)}

/-- The covered rays at an extra right angle to `m`. -/
noncomputable def nb (x : V → E) (T : Finset (Finset V)) (m : V) : Finset V :=
  (T.biUnion id).filter (Extra (orthGraph x) T m)

lemma mem_nb {m u : V} : u ∈ nb x T m ↔ Covered T u ∧ Extra (orthGraph x) T m u := by
  unfold nb; rw [Finset.mem_filter, mem_union_iff]

lemma card_nb (m : V) : e (orthGraph x) T {m} (T.biUnion id) = (nb x T m).card := by
  unfold e nb; rw [Finset.sum_singleton, Finset.card_filter]

/-! ### One leaf -/

section
variable (hx : BowTies.IsRays x) {m b c : V} (ht : ({m, b, c} : Finset V) ∈ T)
  (fr : Frame (un (x m)) (un (x b)) (un (x c))) (hm : ¬Shared T m)
include hx ht hm fr

/-- The share of the event of `m` is at most `1/3` minus the share of the directions nearer to `m` than to
its mates and to all its extra neighbours. -/
lemma event_le : dir.real (Event (orthGraph x) T x m) ≤ 1 / 3 -
    sh {p : E | (⟪p, un (x b)⟫_ℝ ^ 2 < ⟪p, un (x m)⟫_ℝ ^ 2 ∧ ⟪p, un (x c)⟫_ℝ ^ 2 < ⟪p, un (x m)⟫_ℝ ^ 2) ∧
      ∀ u ∈ nb x T m, ⟪p, un (x u)⟫_ℝ ^ 2 < ⟪p, un (x m)⟫_ℝ ^ 2} := by
  set S := {p : E | (⟪p, un (x b)⟫_ℝ ^ 2 < ⟪p, un (x m)⟫_ℝ ^ 2 ∧
      ⟪p, un (x c)⟫_ℝ ^ 2 < ⟪p, un (x m)⟫_ℝ ^ 2) ∧
      ∀ u ∈ nb x T m, ⟪p, un (x u)⟫_ℝ ^ 2 < ⟪p, un (x m)⟫_ℝ ^ 2} with hS
  have mS : MeasurableSet S := by
    rw [hS, ofPred_and]
    refine (measurable_Win _ _ _).inter ?_
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)
  have mb : b ≠ m := by
    rintro rfl
    have := fr.ab; rw [real_inner_self_eq_norm_sq, fr.na] at this; norm_num at this
  have mc : c ≠ m := by
    rintro rfl
    have := fr.ac; rw [real_inner_self_eq_norm_sq, fr.na] at this; norm_num at this
  have key : ∀ p ∈ Event (orthGraph x) T x m, p ∈ Win (un (x m)) (un (x b)) (un (x c)) ∧
      ∃ u ∈ nb x T m, ⟪p, un (x m)⟫_ℝ ^ 2 < ⟪p, un (x u)⟫_ℝ ^ 2 := by
    rintro p ⟨⟨t, h1, h2, h3⟩, u, ⟨h4, h5, h6⟩, h7⟩
    have : t = {m, b, c} := not_shared hm h1 ht h2 (by simp)
    subst this
    refine ⟨⟨?_, ?_⟩, u, mem_nb.2 ⟨h5, h4, h6.resolve_right fun h => hm h.1⟩, ?_⟩
    · have := h3 b (by simp) mb; simpa only [share_un] using this
    · have := h3 c (by simp) mc; simpa only [share_un] using this
    · simpa only [share_un] using h7
  have m0 := sh_mono (A := Event (orthGraph x) T x m ∪ S) (B := Win (un (x m)) (un (x b)) (un (x c))) (by
    rintro p (hp | hp)
    · exact (key p hp).1
    · exact hp.1)
  rw [sh_union (disjoint_left.2 fun p h1 h2 => by
    obtain ⟨-, u, hu, hlt⟩ := key p h1
    exact lt_asymm hlt (h2.2 u hu)) mS, sh_Win fr] at m0
  rw [dir_real]; linarith

/-- The two quadrants: `J` the neighbours on one side, `K` on the other; `z`, `z'` good neighbours on the two
sides (at `cos² = 1/6` from `b`). -/
lemma event_split : ∃ J K : Finset V, J.card + K.card = (nb x T m).card ∧
    (∀ u ∈ nb x T m, (0 ≤ ⟪un (x u), un (x b)⟫_ℝ * ⟪un (x u), un (x c)⟫_ℝ ∧ u ∈ J) ∨
      (⟪un (x u), un (x b)⟫_ℝ * ⟪un (x u), un (x c)⟫_ℝ < 0 ∧ u ∈ K)) ∧
    ∃ P Q : ℝ, dir.real (Event (orthGraph x) T x m) ≤ 1 / 3 - P - Q ∧ Mates.s J.card ≤ P ∧
      Mates.s K.card ≤ Q ∧
      (∀ z ∈ J, ⟪un (x z), un (x b)⟫_ℝ ^ 2 = 1 / 6 → J.card = 1 → hh ≤ P) ∧
      (∀ z ∈ K, ⟪un (x z), un (x b)⟫_ℝ ^ 2 = 1 / 6 → K.card = 1 → hh ≤ Q) := by
  set N := nb x T m
  set J := N.filter fun u => 0 ≤ ⟪un (x u), un (x b)⟫_ℝ * ⟪un (x u), un (x c)⟫_ℝ with hJ
  set K := N.filter fun u => ¬0 ≤ ⟪un (x u), un (x b)⟫_ℝ * ⟪un (x u), un (x c)⟫_ℝ with hK
  have fr' : Frame (un (x m)) (un (x b)) (-un (x c)) := ⟨fr.na, fr.nb, by rw [norm_neg]; exact fr.nc, fr.ab,
    by rw [inner_neg_right, fr.ac, neg_zero], by rw [inner_neg_right, fr.bc, neg_zero]⟩
  have nu : ∀ j, ‖un (x j)‖ = 1 := fun j => norm_un (hx.ne_zero j)
  have au : ∀ j ∈ N, ⟪un (x m), un (x j)⟫_ℝ = 0 := fun j hj => inner_un (mem_nb.1 hj).2.1.2
  have pJ : ∀ j ∈ J, j ∈ N ∧ 0 ≤ ⟪un (x j), un (x b)⟫_ℝ * ⟪un (x j), un (x c)⟫_ℝ := fun j hj =>
    Finset.mem_filter.1 hj
  have pK : ∀ j ∈ K, j ∈ N ∧ ⟪un (x j), un (x b)⟫_ℝ * ⟪un (x j), un (x c)⟫_ℝ < 0 := fun j hj =>
    ⟨(Finset.mem_filter.1 hj).1, not_le.1 (Finset.mem_filter.1 hj).2⟩
  have pK' : ∀ j ∈ K, 0 ≤ ⟪un (x j), un (x b)⟫_ℝ * ⟪un (x j), -un (x c)⟫_ℝ := fun j hj => by
    rw [inner_neg_right]; linarith [(pK j hj).2]
  have all : ∀ u ∈ N, (0 ≤ ⟪un (x u), un (x b)⟫_ℝ * ⟪un (x u), un (x c)⟫_ℝ ∧ u ∈ J) ∨
      (⟪un (x u), un (x b)⟫_ℝ * ⟪un (x u), un (x c)⟫_ℝ < 0 ∧ u ∈ K) := fun u hu => by
    by_cases h : 0 ≤ ⟪un (x u), un (x b)⟫_ℝ * ⟪un (x u), un (x c)⟫_ℝ
    · exact Or.inl ⟨h, Finset.mem_filter.2 ⟨hu, h⟩⟩
    · exact Or.inr ⟨not_le.1 h, Finset.mem_filter.2 ⟨hu, h⟩⟩
  refine ⟨J, K, Finset.card_filter_add_card_filter_not _, all,
    sh (Side (un (x m)) (un (x b)) (un (x c)) (fun u => un (x u)) J),
    sh (Side (un (x m)) (un (x b)) (-un (x c)) (fun u => un (x u)) K), ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := event_le hx ht fr hm
    have h2 := two_sides fr (u := fun u => un (x u)) (N := N) (J := J) (K := K) (fun j _ => nu j) au
      (fun j hj => (all j hj).imp And.right And.right) (fun j hj => (pJ j hj).2) (fun j hj => (pK j hj).2.le)
    linarith
  · exact side_ge fr (fun j _ => nu j) (fun j hj => au j (pJ j hj).1) fun j hj => (pJ j hj).2
  · exact side_ge fr' (fun j _ => nu j) (fun j hj => au j (pK j hj).1) pK'
  · intro z hz h6 h1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
    have : z = y := by rw [hy] at hz; exact Finset.mem_singleton.1 hz
    rw [hy, ← this]
    exact side_one fr (nu z) (au z (pJ z hz).1) (pJ z hz).2 h6
  · intro z hz h6 h1
    obtain ⟨y, hy⟩ := Finset.card_eq_one.1 h1
    have : z = y := by rw [hy] at hz; exact Finset.mem_singleton.1 hz
    rw [hy, ← this]
    exact side_one fr' (nu z) (au z (pK z hz).1) (pK' z hz) h6

/-- **The leaf with two such neighbours**, on different sides, and at most one more. -/
lemma save_two {z z' : V} (hz : z ∈ nb x T m) (hz' : z' ∈ nb x T m)
    (h6 : ⟪un (x z), un (x b)⟫_ℝ ^ 2 = 1 / 6) (h6' : ⟪un (x z'), un (x b)⟫_ℝ ^ 2 = 1 / 6)
    (op : ⟪un (x z'), un (x b)⟫_ℝ * ⟪un (x z'), un (x c)⟫_ℝ =
      -(⟪un (x z), un (x b)⟫_ℝ * ⟪un (x z), un (x c)⟫_ℝ))
    (nz : ⟪un (x z), un (x b)⟫_ℝ * ⟪un (x z), un (x c)⟫_ℝ ≠ 0) (h3 : (nb x T m).card ≤ 3) :
    dir.real (Event (orthGraph x) T x m) + 0.003 ≤ allow (nb x T m).card := by
  obtain ⟨J, K, hc, all, P, Q, h, hP, hQ, oJ, oK⟩ := event_split hx ht fr hm
  have two : 1 ≤ J.card ∧ 1 ≤ K.card ∧ (J.card = 1 → hh ≤ P) ∧ (K.card = 1 → hh ≤ Q) := by
    rcases all z hz with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases all z' hz' with ⟨b, b'⟩ | ⟨b, b'⟩
    · exact absurd (le_antisymm (by linarith) a) nz
    · exact ⟨Finset.card_pos.2 ⟨_, a'⟩, Finset.card_pos.2 ⟨_, b'⟩, oJ _ a' h6, oK _ b' h6'⟩
    · exact ⟨Finset.card_pos.2 ⟨_, b'⟩, Finset.card_pos.2 ⟨_, a'⟩, oJ _ b' h6', oK _ a' h6⟩
    · linarith
  obtain ⟨j1, k1, hJ, hK⟩ := two
  have n1 := hh_ge
  have n2 := s_two_ge
  rw [← hc] at h3 ⊢
  unfold allow
  rcases Nat.lt_or_ge J.card 2 with j | j <;> rcases Nat.lt_or_ge K.card 2 with k | k
  · have ej : J.card = 1 := by omega
    have ek : K.card = 1 := by omega
    have := hJ ej; have := hK ek
    rw [ej, ek]; norm_num; linarith
  · have ej : J.card = 1 := by omega
    have ek : K.card = 2 := by omega
    have := hJ ej
    rw [ek] at hQ
    rw [ej, ek]; norm_num; linarith
  · have ej : J.card = 2 := by omega
    have ek : K.card = 1 := by omega
    have := hK ek
    rw [ej] at hP
    rw [ej, ek]; norm_num; linarith
  · omega

/-- **The leaf with one such neighbour** and at most one more. -/
lemma save_one {z : V} (hz : z ∈ nb x T m) (h6 : ⟪un (x z), un (x b)⟫_ℝ ^ 2 = 1 / 6)
    (h3 : (nb x T m).card ≤ 2) :
    dir.real (Event (orthGraph x) T x m) + 0.003 ≤ allow (nb x T m).card := by
  obtain ⟨J, K, hc, all, P, Q, h, hP, hQ, oJ, oK⟩ := event_split hx ht fr hm
  have n1 := hh_ge
  have n2 := s_two_ge
  have n3 := s1_ge
  have n4 := Mates.s_zero
  have fin : ∀ (j k : ℕ) (P Q : ℝ), 1 ≤ j → j + k ≤ 2 → Mates.s j ≤ P → Mates.s k ≤ Q →
      (j = 1 → hh ≤ P) → dir.real (Event (orthGraph x) T x m) ≤ 1 / 3 - P - Q →
      dir.real (Event (orthGraph x) T x m) + 0.003 ≤ allow (j + k) := by
    intro j k P Q j1 jk hP hQ o h
    unfold allow
    rcases Nat.lt_or_ge j 2 with hj | hj
    · obtain rfl : j = 1 := by omega
      have := o rfl
      rcases Nat.lt_or_ge k 1 with hk | hk
      · obtain rfl : k = 0 := by omega
        norm_num; linarith
      · obtain rfl : k = 1 := by omega
        norm_num; linarith
    · obtain rfl : j = 2 := by omega
      obtain rfl : k = 0 := by omega
      norm_num; linarith
  rw [← hc] at h3 ⊢
  rcases all z hz with ⟨-, a⟩ | ⟨-, a⟩
  · exact fin _ _ P Q (Finset.card_pos.2 ⟨_, a⟩) h3 hP hQ (oJ _ a h6) h
  · rw [add_comm J.card]
    exact fin _ _ Q P (Finset.card_pos.2 ⟨_, a⟩) (by omega) hQ hP (oK _ a h6) (by linarith)

end

/-! ### The neighbours of a leaf -/

section
variable {v w : V} {l l' : Fin 3 → V} {A B C : Finset V} {g g' g'' : Fin 3 → V} {d : E}
  (H : IsTwoStars x T v w) (t : Three x T v w l l' A B C g g' g'' d)
include H t

/-- A covered ray at an extra right angle to a leaf lies in `A`, `B`, `C`, or in the other star; and in the
other star there is at most one. -/
lemma places {m n : V} (hb : ({m, v, n} : Finset V) ∈ T) (vm : (orthGraph x).Adj v m) :
    (∀ u ∈ nb x T m, (∃ D, (D = A ∨ D = B ∨ D = C) ∧ u ∈ D) ∨ ∃ s ∈ through T w, u ∈ s) ∧
      ∀ u ∈ nb x T m, ∀ u' ∈ nb x T m, (∃ s ∈ through T w, u ∈ s) → (∃ s ∈ through T w, u' ∈ s) → u = u' := by
  have hN := noSquare H.rays
  have hT := H.base
  have vb : ({m, v, n} : Finset V) ∈ through T v := mem_through.2 ⟨hb, by simp⟩
  constructor
  · intro u hu
    obtain ⟨⟨s, hs, us⟩, ex⟩ := mem_nb.1 hu
    by_cases h1 : v ∈ s
    · exact (meet hN hT hb hs (z := v) (by simp) h1 (by simp) us ex).elim
    by_cases h2 : w ∈ s
    · exact Or.inr ⟨s, mem_through.2 ⟨hs, h2⟩, us⟩
    have hL : s ∈ loose T v w := (mem_loose H).2 ⟨hs, h1, h2⟩
    refine Or.inl ⟨s, t.only s hL fun b hb' h0 => ?_, us⟩
    have vs : v ∉ s := h1
    have e1 := extra_loose H hL hb' vs ⟨fun h => vs (h ▸ hb'), h0⟩
    exact vm.1 (unique hN hT hb hs (loose_star H hL _ vb) (by simp) hb' (by simp) us e1 ex).1
  · rintro u hu u' hu' ⟨s, hs, us⟩ ⟨s', hs', us'⟩
    obtain ⟨hq, ws⟩ := mem_through.1 hs
    obtain ⟨hq', ws'⟩ := mem_through.1 hs'
    have ex := (mem_nb.1 hu).2
    have ex' := (mem_nb.1 hu').2
    have dis : ∀ r ∈ T, w ∈ r → Disjoint ({m, v, n} : Finset V) r := fun r hr wr => by
      refine Finset.disjoint_left.2 fun y y1 y2 => ?_
      have : ({m, v, n} : Finset V) ≠ r := fun h => H.apart r hr (h ▸ by simp) wr
      rcases shared_only H ⟨_, hb, r, hr, this, y1, y2⟩ with rfl | rfl
      · exact H.apart r hr y2 wr
      · exact H.apart _ hb (by simp) y1
    by_cases h1 : u = w
    · subst h1
      exact (unique hN hT hb hq' (dis s' hq' ws') (by simp) ws' (by simp) us' ex ex').2
    by_cases h2 : u' = w
    · subst h2
      exact (unique hN hT hb hq (dis s hq ws) (by simp) us (by simp) ws ex ex').2
    · rcases hN w u m u' ((hT s hq).isClique ws us (Ne.symm h1)) ex.1.symm ex'.1
        ((hT s' hq').isClique us' ws' h2) with h | h
      · exact (Finset.disjoint_left.1 (dis s hq ws) (by simp) (h ▸ ws)).elim
      · exact h

/-- **The savings of the two leaves of one base.** -/
theorem savings_two (hAB : Jn x A B) (hAC : Jn x A C) : ∃ m n, m ≠ n ∧ m ∈ T.biUnion id ∧
    n ∈ T.biUnion id ∧ m ≠ v ∧ n ≠ v ∧ m ≠ w ∧ n ≠ w ∧
    dir.real (Event (orthGraph x) T x m) + 0.003 ≤ allow (nb x T m).card ∧
    dir.real (Event (orthGraph x) T x n) + 0.003 ≤ allow (nb x T n).card := by
  have hN := noSquare H.rays
  have hT := H.base
  have hx := H.rays
  have hA := ((mem_loose H).1 t.hA).1
  have hB := ((mem_loose H).1 t.hB).1
  have hC := ((mem_loose H).1 t.hC).1
  obtain ⟨k, h6⟩ := t.pat.sixth hx hT hA t.nA hAB hAC
  -- the leaves: `m` at a right angle to `g k`
  obtain ⟨m, n, hb, vm, vn, mn, mg⟩ : ∃ m n, ({m, v, n} : Finset V) ∈ T ∧ (orthGraph x).Adj v m ∧
      (orthGraph x).Adj v n ∧ (orthGraph x).Adj m n ∧ (orthGraph x).Adj m (g k) := by
    have hb := t.star.base k
    rcases t.pat.sA.leaf k with h | h
    · refine ⟨l k, l' k, ?_, t.star.cl k, t.star.cl' k, t.star.ll k, h⟩
      convert hb using 1; ext; simp; tauto
    · refine ⟨l' k, l k, ?_, t.star.cl' k, t.star.cl k, (t.star.ll k).symm, h⟩
      convert hb using 1; ext; simp; tauto
  have hb' : ({n, v, m} : Finset V) ∈ T := by convert hb using 1; ext; simp; tauto
  have thr : ({m, v, n} : Finset V) ∈ through T v := mem_through.2 ⟨hb, by simp⟩
  have nw : ∀ y ∈ ({m, v, n} : Finset V), y ≠ w := fun y hy h => H.apart _ hb (by simp) (h ▸ hy)
  have nsh : ∀ y ∈ ({m, v, n} : Finset V), y ≠ v → ¬Shared T y := fun y hy yv h => by
    rcases shared_only H h with h | h
    · exact yv h
    · exact nw y hy h
  have out : ∀ {D}, D ∈ loose T v w → ∀ y ∈ ({m, v, n} : Finset V), y ∉ D := fun hD y hy h =>
    Finset.disjoint_left.1 (loose_star H hD _ thr) hy h
  have dm : ⟪d, x m⟫_ℝ = 0 := (t.pat.centre hx _).2 vm.2
  have dn : ⟪d, x n⟫_ℝ = 0 := (t.pat.centre hx _).2 vn.2
  have dd := t.pat.unit hx
  -- the right angles
  have m2 : (orthGraph x).Adj m (g' k) := by
    refine ⟨fun h => out t.hB m (by simp) (h ▸ t.pat.sB.mem k), ?_⟩
    rw [(t.pat.ab k).inner]
    unfold half
    rw [inner_sub_right, inner_smul_right, mg.2, real_inner_comm d (x m), dm]; ring
  have n2 : (orthGraph x).Adj n (g'' k) := by
    refine ⟨fun h => out t.hC n (by simp) (h ▸ t.pat.sC.mem k), ?_⟩
    rw [(t.pat.ac k).inner]
    unfold turn
    rw [inner_add_right, inner_smul_right, real_inner_comm d (x n), dn, mul_zero, zero_add]
    -- `m` and `d × g k` are on one line
    have np : ∀ r : ℝ, x (g k) ≠ r • d := fun r h => by
      have g2 := t.pat.sA.mem (k + 1)
      have o := ((hT A hA).isClique (t.pat.sA.mem k) g2 fun h => by
        have := t.pat.sA.inj h; revert this; clear * -; revert k; decide).2
      rw [h, inner_smul_left] at o
      rcases mul_eq_zero.1 o with o | o
      · have r0 : r = 0 := by simpa using o
        exact hx.ne_zero (g k) (by rw [h, r0, zero_smul])
      · exact t.nA _ g2 ((t.pat.centre hx _).1 o)
    obtain ⟨r, hr⟩ := BowTies.perp_unique (b := d) (d := x (g k)) (a := x m)
      (c := BowTies.cross d (x (g k))) (fun h => by rw [h, inner_zero_left] at dd; norm_num at dd)
      (hx.ne_zero m) np (by rw [real_inner_comm]; exact dm) mg.2
      (by rw [real_inner_comm]; exact cross_left _ _) (by rw [real_inner_comm]; exact cross_right _ _)
    rw [hr, inner_smul_right, real_inner_comm, mn.2, mul_zero]
  have em1 := extra_loose H t.hA (t.pat.sA.mem k) (out t.hA m (by simp)) mg
  have em2 := extra_loose H t.hB (t.pat.sB.mem k) (out t.hB m (by simp)) m2
  have en := extra_loose H t.hC (t.pat.sC.mem k) (out t.hC n (by simp)) n2
  have z1 : g k ∈ nb x T m := mem_nb.2 ⟨⟨A, hA, t.pat.sA.mem k⟩, em1⟩
  have z2 : g' k ∈ nb x T m := mem_nb.2 ⟨⟨B, hB, t.pat.sB.mem k⟩, em2⟩
  have z3 : g'' k ∈ nb x T n := mem_nb.2 ⟨⟨C, hC, t.pat.sC.mem k⟩, en⟩
  have uq : ∀ {D}, D ∈ loose T v w → ∀ {a a' u u' : V}, a ∈ ({m, v, n} : Finset V) →
      a' ∈ ({m, v, n} : Finset V) → u ∈ D → u' ∈ D → Extra (orthGraph x) T a u →
      Extra (orthGraph x) T a' u' → a = a' ∧ u = u' := fun hD _ _ _ _ ha ha' hu hu' h h' =>
    unique hN hT hb ((mem_loose H).1 hD).1 (loose_star H hD _ thr) ha hu ha' hu' h h'
  obtain ⟨pm, qm⟩ := places H t hb vm
  obtain ⟨pn, qn⟩ := places H t hb' vn
  have cm : (nb x T m).card ≤ 3 := by
    set Y := (nb x T m).filter fun u => ∃ s ∈ through T w, u ∈ s with hY
    have y1 : Y.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      exact qm a a1 b b1 a2 b2
    have sub : nb x T m ⊆ insert (g k) (insert (g' k) Y) := fun u hu => by
      have ex := (mem_nb.1 hu).2
      simp only [Finset.mem_insert]
      rcases pm u hu with ⟨D, rfl | rfl | rfl, uD⟩ | h
      · exact Or.inl (uq t.hA (by simp) (by simp) uD (t.pat.sA.mem k) ex em1).2
      · exact Or.inr (Or.inl (uq t.hB (by simp) (by simp) uD (t.pat.sB.mem k) ex em2).2)
      · exact (mn.1 (uq t.hC (by simp) (by simp) uD (t.pat.sC.mem k) ex en).1).elim
      · exact Or.inr (Or.inr (Finset.mem_filter.2 ⟨hu, h⟩))
    have := (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
    omega
  have cn : (nb x T n).card ≤ 2 := by
    set Y := (nb x T n).filter fun u => ∃ s ∈ through T w, u ∈ s with hY
    have y1 : Y.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hb
      exact qn a a1 b b1 a2 b2
    have sub : nb x T n ⊆ insert (g'' k) Y := fun u hu => by
      have ex := (mem_nb.1 hu).2
      simp only [Finset.mem_insert]
      rcases pn u hu with ⟨D, rfl | rfl | rfl, uD⟩ | h
      · exact (mn.1 (uq t.hA (by simp) (by simp) (t.pat.sA.mem k) uD em1 ex).1).elim
      · exact (mn.1 (uq t.hB (by simp) (by simp) (t.pat.sB.mem k) uD em2 ex).1).elim
      · exact Or.inl (uq t.hC (by simp) (by simp) uD (t.pat.sC.mem k) ex en).2
      · exact Or.inr (Finset.mem_filter.2 ⟨hu, h⟩)
    have := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    omega
  -- the frames and the angles
  have uu : ∀ y, ‖un (x y)‖ = 1 := fun y => norm_un (hx.ne_zero y)
  have frm : Frame (un (x m)) (un (x v)) (un (x n)) := ⟨uu _, uu _, uu _, inner_un vm.symm.2, inner_un mn.2,
    inner_un vn.2⟩
  have frn : Frame (un (x n)) (un (x v)) (un (x m)) := ⟨uu _, uu _, uu _, inner_un vn.symm.2,
    inner_un mn.symm.2, inner_un vm.2⟩
  -- a unit vector on the line of `z`
  have onl : ∀ (y : V) (z : E), Par (x y) z → ⟪z, z⟫_ℝ = 1 → ∃ r : ℝ, r * r = 1 ∧ un (x y) = r • z := by
    intro y z hp hz
    obtain ⟨r, -, hr⟩ := (par_un (hx.ne_zero y)).symm.trans hp
    refine ⟨r, ?_, hr⟩
    have := un_one hx y
    rw [hr, inner_smul_left, inner_smul_right, hz] at this
    simpa using this
  have dv : ∀ y : E, ⟪y, un (x v)⟫_ℝ ^ 2 = ⟪d, y⟫_ℝ ^ 2 := fun y => by
    rcases t.pat.dd with h | h <;> rw [h, real_inner_comm]
    rw [inner_neg_left, neg_sq]
  have a1 := un_one hx (g k)
  obtain ⟨r, r1, hr⟩ := onl (g' k) _ (t.pat.ab' hx k) (by rw [half_inner dd]; exact a1)
  obtain ⟨r', r1', hr'⟩ := onl (g'' k) _ (t.pat.ac' hx k) (by rw [turn_inner dd]; exact a1)
  have hd : ∀ y, ⟪half d y, d⟫_ℝ = ⟪y, d⟫_ℝ := fun y => by
    unfold half; rw [inner_sub_left, inner_smul_left, dd, real_inner_comm d y]; simp; ring
  have td : ∀ y, ⟪d, turn d y⟫_ℝ = ⟪d, y⟫_ℝ := fun y => by
    unfold turn; rw [inner_add_right, inner_smul_right, dd, cross_left]; ring
  have hdv : ∀ y, ⟪half d y, un (x v)⟫_ℝ = ⟪y, un (x v)⟫_ℝ := fun y => by
    have := hd y
    rcases t.pat.dd with h | h
    · rw [← h]; exact this
    · rw [show un (x v) = -d by rw [h, neg_neg], inner_neg_right, inner_neg_right, this]
  have dn' : ⟪d, un (x n)⟫_ℝ = 0 := ((par_un (hx.ne_zero n)).inner d).1 dn
  have hn : ⟪half d (un (x (g k))), un (x n)⟫_ℝ = -⟪un (x (g k)), un (x n)⟫_ℝ := by
    unfold half; rw [inner_sub_left, inner_smul_left, dn']; ring
  have g6 : ⟪un (x (g k)), un (x v)⟫_ℝ ^ 2 = 1 / 6 := by rw [dv]; exact h6
  have g6' : ⟪un (x (g' k)), un (x v)⟫_ℝ ^ 2 = 1 / 6 := by
    rw [hr, inner_smul_left, hdv, mul_pow, g6, conj_trivial, pow_two, r1]; norm_num
  have g6'' : ⟪un (x (g'' k)), un (x v)⟫_ℝ ^ 2 = 1 / 6 := by
    rw [dv, hr', inner_smul_right, td, mul_pow, h6, pow_two, r1']; norm_num
  have op : ⟪un (x (g' k)), un (x v)⟫_ℝ * ⟪un (x (g' k)), un (x n)⟫_ℝ =
      -(⟪un (x (g k)), un (x v)⟫_ℝ * ⟪un (x (g k)), un (x n)⟫_ℝ) := by
    rw [hr, inner_smul_left, inner_smul_left, hdv, hn, conj_trivial]
    linear_combination (-(⟪un (x (g k)), un (x v)⟫_ℝ * ⟪un (x (g k)), un (x n)⟫_ℝ)) * r1
  have nz : ⟪un (x (g k)), un (x v)⟫_ℝ * ⟪un (x (g k)), un (x n)⟫_ℝ ≠ 0 := by
    have ns := frm.norm_sq (un (x (g k)))
    rw [uu, g6, show ⟪un (x (g k)), un (x m)⟫_ℝ = 0 from inner_un mg.symm.2] at ns
    intro h
    rcases mul_eq_zero.1 h with h | h
    · rw [h] at g6; norm_num at g6
    · rw [h] at ns; norm_num at ns
  exact ⟨m, n, mn.1, mem_union_iff.2 ⟨_, hb, by simp⟩, mem_union_iff.2 ⟨_, hb, by simp⟩, vm.1.symm, vn.1.symm,
    nw m (by simp), nw n (by simp),
    save_two hx hb frm (nsh m (by simp) vm.1.symm) z1 z2 g6 g6' op nz cm,
    save_one hx hb' frn (nsh n (by simp) vn.1.symm) z3 g6'' cn⟩
end

/-- **math-model 023.** -/
theorem main : MainTheorem := by
  intro h20 hS V _ x T v w H hG
  obtain ⟨v', w', K, l, l', A, B, C, g, g', g'', d, t, j, j'⟩ :
      ∃ v' w', IsTwoStars x T v' w' ∧ ∃ l l' A B C g g' g'' d, Three x T v' w' l l' A B C g g' g'' d ∧
        Jn x A B ∧ Jn x A C := by
    rcases h20 x T v w H hG with R | R
    · exact exists_closed H R
    · exact exists_closed (swap H) R
  obtain ⟨m, n, mn, m1, n1, mv, nv, mw, nw, sm, sn⟩ := savings_two K t j j'
  have := (hS x T v' w' K hG).2 {m, n} (fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact m1
    · rw [Finset.mem_singleton.1 hu]; exact n1) (by simp [mv.symm, nv.symm]) (by simp [mw.symm, nw.symm])
  rw [Finset.sum_pair mn, card_nb, card_nb] at this
  linarith

/-- **The orbit lemma.** -/
theorem orbitLemma : OrbitLemma := by
  intro v l l' e f hv l0 l0' vl vl' ll he hf ve vf el fl
  have hv' : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  rcases orbit hv' l0 l0' vl vl' ll he hf ve vf el fl with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- **At most four bases saturate a star.** -/
theorem atMostFour : AtMostFour := by
  intro V x T c hx hT h3 S hS dS hd hsat
  obtain ⟨l, l', hs⟩ := exists_star hT h3
  exact at_most_four hx hT hs hS dS hd hsat

end TwoStarsOut
