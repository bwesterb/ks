import EveryRay.Selection
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! # Interchanging the counts (par. 2) -/

open scoped InnerProductSpace
open Classical

namespace EveryRay

open TriangleRules

variable {V : Type} [Fintype V] {x : V → E}

theorem swap_card {α β : Type*} (s : Finset α) (t : Finset β) (r : α → β → Prop) [∀ a b, Decidable (r a b)] :
    ∑ a ∈ s, (t.filter fun b => r a b).card = ∑ b ∈ t, (s.filter fun a => r a b).card :=
  Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r

theorem base_erase {u : V} {B : Finset V} (hB : B ∈ basesAt x u) : (B.erase u).card = 2 := by
  obtain ⟨q, q', rfl, a, b, c⟩ := base_eq hB
  rw [Finset.erase_insert (by simp [a.ne, b.ne]), Finset.card_pair c.ne]

/-- The neighbours of `u` are its extra neighbours and its two mates in every base. -/
theorem IsRays.nb_split (h : IsRays x) (u : V) :
    nb x u = extra x u ∪ (basesAt x u).biUnion fun B => B.erase u := by
  ext y
  simp only [mem_nb, Finset.mem_union, mem_extra, Finset.mem_biUnion, Finset.mem_erase]
  constructor
  · intro a
    by_cases hc : ∃ B ∈ basesAt x u, y ∈ B
    · obtain ⟨B, hB, yB⟩ := hc; exact Or.inr ⟨B, hB, a.ne', yB⟩
    · push Not at hc; exact Or.inl ⟨a, hc⟩
  · rintro (a | ⟨B, hB, n, yB⟩)
    · exact a.1
    · exact base_adj hB yB n

/-- A sum over the neighbours of `u`: over the extra ones and over the bases. -/
theorem IsRays.sum_nb (h : IsRays x) (u : V) (f : V → ℕ) :
    ∑ y ∈ nb x u, f y = ∑ y ∈ extra x u, f y + ∑ B ∈ basesAt x u, ∑ y ∈ B.erase u, f y := by
  rw [h.nb_split u, Finset.sum_union, Finset.sum_biUnion]
  · intro B hB C hC n
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    rw [Finset.mem_erase] at hy hy'
    exact n (h.base_unique (Finset.mem_coe.1 hB) (Finset.mem_coe.1 hC) hy.2 hy'.2 hy.1)
  · rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨B, hB, hy'⟩ := Finset.mem_biUnion.1 hy'
    exact (mem_extra.1 hy).2 B hB (Finset.mem_of_mem_erase hy')

/-- `d = p + 2r`. -/
theorem IsRays.degree (h : IsRays x) (u : V) : (nb x u).card = (extra x u).card + 2 * (basesAt x u).card := by
  have := h.sum_nb u fun _ => 1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
  rw [this, Finset.sum_congr rfl fun B hB => base_erase hB, Finset.sum_const, smul_eq_mul, mul_comm]

theorem close_comm {y z : V} : Close x y z ↔ Close x z y := by
  unfold Close; rw [real_inner_comm]

/-- Ordered pairs of close extra neighbours. -/
theorem sum_close (h : IsRays x) (u : V) :
    ∑ y ∈ extra x u, ((extra x u).filter fun p => p ≠ y ∧ Close x p y).card = 2 * (closePairs x u).card := by
  have e : ∀ s ∈ closePairs x u, ((extra x u).filter fun y => y ∈ s).card = 2 := by
    intro s hs
    obtain ⟨hs, -⟩ := Finset.mem_filter.1 hs
    obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 hs
    rw [← h2]; congr 1; ext y; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hs h, h⟩⟩
  have : ∑ s ∈ closePairs x u, ((extra x u).filter fun y => y ∈ s).card = 2 * (closePairs x u).card := by
    rw [Finset.sum_congr rfl e, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← this, swap_card _ _ (fun s y => y ∈ s)]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.card_bij (fun p _ => {p, y})
  · intro p hp
    obtain ⟨hp, n, c⟩ := Finset.mem_filter.1 hp
    rw [Finset.mem_filter, closePairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_pair n]
    have self : ∀ t, Close x t t := by intro t; unfold Close; rw [h.self]; norm_num
    refine ⟨⟨⟨by intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption, rfl⟩, ?_⟩, by simp⟩
    intro a ha b hb
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact self _
    · exact c
    · exact close_comm.1 c
    · exact self _
  · intro p hp q hq e
    have : p ∈ ({q, y} : Finset V) := by rw [← e]; simp
    simp at this
    exact this.resolve_right (Finset.mem_filter.1 hp).2.1
  · intro s hs
    obtain ⟨hs, ys⟩ := Finset.mem_filter.1 hs
    obtain ⟨hs, hc⟩ := Finset.mem_filter.1 hs
    obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 hs
    obtain ⟨a, b, n, rfl⟩ := Finset.card_eq_two.1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ys
    rcases ys with rfl | rfl
    · exact ⟨b, Finset.mem_filter.2 ⟨hs (by simp), n.symm, hc _ (by simp) _ (by simp)⟩, Finset.pair_comm _ _⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨hs (by simp), n, hc _ (by simp) _ (by simp)⟩, rfl⟩

/-- **(3)** `Σ b(u,p)` over the neighbours `p` of `u` is `4 C(r,2) + 2rp + 2B + J`. -/
theorem IsRays.arm_sum (h : IsRays x) (u : V) :
    ∑ p ∈ nb x u, arm x p u = 4 * ((basesAt x u).card).choose 2 + 2 * (basesAt x u).card * (extra x u).card +
      2 * (closePairs x u).card + (ties x u).card := by
  unfold arm
  rw [Finset.sum_add_distrib]
  have h1 : ∑ p ∈ nb x u, ((basesAt x u).filter fun B => p ∉ B).card =
      (basesAt x u).card * ((nb x u).card - 2) := by
    rw [swap_card _ _ (fun p B => p ∉ B)]
    rw [Finset.sum_congr rfl (g := fun _ => (nb x u).card - 2), Finset.sum_const, smul_eq_mul]
    intro B hB
    have e1 := Finset.card_filter_add_card_filter_not (s := nb x u) (fun p => p ∈ B)
    have e2 : (nb x u).filter (fun p => p ∈ B) = B.erase u := by
      ext y; rw [Finset.mem_filter, Finset.mem_erase, mem_nb]
      exact ⟨fun h => ⟨h.1.ne', h.2⟩, fun h => ⟨base_adj hB h.2 h.1, h.2⟩⟩
    rw [e2, base_erase hB] at e1
    omega
  have h2 : ∑ p ∈ nb x u, ((extra x u).filter fun y => y ≠ p ∧ Close x p y).card =
      2 * (closePairs x u).card + ((extra x u).card * (basesAt x u).card + (ties x u).card) := by
    rw [swap_card _ _ (fun p y => y ≠ p ∧ Close x p y)]
    rw [← sum_close h u]
    have t : (extra x u).card * (basesAt x u).card + (ties x u).card =
        ∑ y ∈ extra x u, ∑ B ∈ basesAt x u, ((B.erase u).filter fun p => y ≠ p ∧ Close x p y).card := by
      rw [ties, Finset.card_filter, Finset.sum_product, ← Finset.card_product, Finset.card_eq_sum_ones,
        Finset.sum_product, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y hy
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro B hB
      obtain ⟨uy, hn⟩ := mem_extra.1 hy
      have hn := hn B hB
      obtain ⟨q, q', rfl, a, b, c⟩ := base_eq hB
      have pl := h.plane a b c uy
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rw [Finset.erase_insert (by simp [a.ne, b.ne]), Finset.filter_insert, Finset.filter_singleton]
      unfold Close
      rw [real_inner_comm (x y) (x q), real_inner_comm (x y) (x q')]
      have tie : (∀ z ∈ ({u, q, q'} : Finset V), z ≠ u → ⟪x y, x z⟫_ℝ ^ 2 = 1 / 2) ↔ ⟪x y, x q⟫_ℝ ^ 2 = 1 / 2 := by
        constructor
        · exact fun H => H q (by simp) a.ne'
        · intro H z hz n
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact absurd rfl n
          · exact H
          · linarith
      simp only [tie]
      have nq : y ≠ q := hn.2.1
      have nq' : y ≠ q' := hn.2.2
      simp only [ne_eq, nq, nq', not_false_eq_true, true_and]
      by_cases e : ⟪x y, x q⟫_ℝ ^ 2 = 1 / 2
      · have e' : ⟪x y, x q'⟫_ℝ ^ 2 = 1 / 2 := by linarith
        rw [if_pos e, if_pos (le_of_eq e.symm), if_pos (le_of_eq e'.symm), Finset.card_pair c.ne]
      · rw [if_neg e]
        by_cases l : 1 / 2 ≤ ⟪x y, x q⟫_ℝ ^ 2
        · have : ¬ 1 / 2 ≤ ⟪x y, x q'⟫_ℝ ^ 2 := fun h' => e (by linarith)
          rw [if_pos l, if_neg this]; simp
        · have : 1 / 2 ≤ ⟪x y, x q'⟫_ℝ ^ 2 := by linarith
          rw [if_neg l, if_pos this]; simp
    rw [t, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y hy
    rw [Finset.card_filter, h.sum_nb u]
    simp only [Finset.card_filter]
    congr 1
    apply Finset.sum_congr rfl; intro p _; simp only [ne_comm]
  rw [h1, h2, h.degree u]
  have c2 : 2 * ((basesAt x u).card).choose 2 = (basesAt x u).card * ((basesAt x u).card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  generalize (basesAt x u).card = r at *
  generalize (extra x u).card = p at *
  generalize (closePairs x u).card = B at *
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp at c2 ⊢
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have e : p + 2 * (k + 1) - 2 = p + 2 * k := by omega
    rw [e]
    simp only [Nat.add_sub_cancel] at c2
    have : 4 * (k + 1).choose 2 = 2 * ((k + 1) * k) := by rw [← c2]; ring
    rw [this]; ring

/-! ### At most three directions of a plane are pairwise more than 45 degrees apart -/

/-- No four vectors of the plane have pairwise negative products. -/
theorem no_four {a b c d a' b' c' d' : ℝ} (ab : a * b + a' * b' < 0) (ac : a * c + a' * c' < 0) (ad : a * d + a' * d' < 0)
    (bc : b * c + b' * c' < 0) (bd : b * d + b' * d' < 0) (cd : c * d + c' * d' < 0) : False := by
  have h1 : 0 < (b * c' - c * b') * (c * a' - a * c') := by
    have : (b * c' - c * b') * (c * a' - a * c') = (b * c + b' * c') * (a * c + a' * c') + -(a * b + a' * b') * (c ^ 2 + c' ^ 2) := by ring
    rw [this]; have := mul_pos_of_neg_of_neg bc ac; nlinarith [mul_nonneg (neg_nonneg.2 ab.le) (by positivity : 0 ≤ c ^ 2 + c' ^ 2)]
  have h2 : 0 < (b * c' - c * b') * (a * b' - b * a') := by
    have : (b * c' - c * b') * (a * b' - b * a') = (b * c + b' * c') * (a * b + a' * b') + -(a * c + a' * c') * (b ^ 2 + b' ^ 2) := by ring
    rw [this]; have := mul_pos_of_neg_of_neg bc ab; nlinarith [mul_nonneg (neg_nonneg.2 ac.le) (by positivity : 0 ≤ b ^ 2 + b' ^ 2)]
  have e : (b * c' - c * b') * (a * d + a' * d') + (c * a' - a * c') * (b * d + b' * d') + (a * b' - b * a') * (c * d + c' * d') = 0 := by ring
  rcases lt_trichotomy (b * c' - c * b') 0 with h | h | h
  · have h3 := neg_of_mul_pos_right h1 h.le
    have h4 := neg_of_mul_pos_right h2 h.le
    have := mul_pos_of_neg_of_neg h ad; have := mul_pos_of_neg_of_neg h3 bd; have := mul_pos_of_neg_of_neg h4 cd
    linarith
  · rw [h] at h1; simp at h1
  · have h3 := pos_of_mul_pos_right h1 h.le
    have h4 := pos_of_mul_pos_right h2 h.le
    have := mul_neg_of_pos_of_neg h ad; have := mul_neg_of_pos_of_neg h3 bd; have := mul_neg_of_pos_of_neg h4 cd
    linarith

/-- Rays perpendicular to `u`, pairwise more than 45 degrees apart: at most three (if `u` is in a base). -/
theorem IsRays.three_apart (h : IsRays x) {u : V} (hu : (basesAt x u).Nonempty) {P : Finset V}
    (hP : ∀ y ∈ P, (orthGraph x).Adj u y) (far : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → ¬Close x y z) : P.card ≤ 3 := by
  by_contra hc
  push Not at hc
  obtain ⟨Q, hQ, h4⟩ := Finset.exists_subset_card_eq (show 4 ≤ P.card by omega)
  obtain ⟨a, R, aR, rfl, hR⟩ := Finset.card_eq_succ.1 h4
  obtain ⟨b, c, d, bc, bd, cd, rfl⟩ := Finset.card_eq_three.1 hR
  obtain ⟨B, hB⟩ := hu
  obtain ⟨q, q', -, uq, uq', qq'⟩ := base_eq hB
  have F := h.frame uq uq' qq'
  have key : ∀ y ∈ P, ∀ z ∈ P, y ≠ z →
      (⟪x y, x q⟫_ℝ ^ 2 - ⟪x y, x q'⟫_ℝ ^ 2) * (⟪x z, x q⟫_ℝ ^ 2 - ⟪x z, x q'⟫_ℝ ^ 2) +
        (2 * ⟪x y, x q⟫_ℝ * ⟪x y, x q'⟫_ℝ) * (2 * ⟪x z, x q⟫_ℝ * ⟪x z, x q'⟫_ℝ) < 0 := by
    intro y hy z hz n
    have h1 := far y hy z hz n
    have h2 := h.plane uq uq' qq' (hP y hy)
    have h3 := h.plane uq uq' qq' (hP z hz)
    have h4 := F.inner (x y) (x z)
    rw [(hP y hy).symm.2, zero_mul, zero_add] at h4
    unfold Close at h1
    rw [h4] at h1
    have : (⟪x y, x q⟫_ℝ ^ 2 - ⟪x y, x q'⟫_ℝ ^ 2) * (⟪x z, x q⟫_ℝ ^ 2 - ⟪x z, x q'⟫_ℝ ^ 2) +
        (2 * ⟪x y, x q⟫_ℝ * ⟪x y, x q'⟫_ℝ) * (2 * ⟪x z, x q⟫_ℝ * ⟪x z, x q'⟫_ℝ) =
        2 * (⟪x y, x q⟫_ℝ * ⟪x z, x q⟫_ℝ + ⟪x y, x q'⟫_ℝ * ⟪x z, x q'⟫_ℝ) ^ 2 -
          (⟪x y, x q⟫_ℝ ^ 2 + ⟪x y, x q'⟫_ℝ ^ 2) * (⟪x z, x q⟫_ℝ ^ 2 + ⟪x z, x q'⟫_ℝ ^ 2) := by ring
    rw [this, h2, h3]; linarith
  have a' := hQ (show a ∈ _ by simp)
  have b' := hQ (show b ∈ _ by simp)
  have c' := hQ (show c ∈ _ by simp)
  have d' := hQ (show d ∈ _ by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at aR
  exact no_four (key a a' b b' aR.1) (key a a' c c' aR.2.1) (key a a' d d' aR.2.2) (key b b' c c' bc) (key b b' d d' bd) (key c c' d d' cd)

/-- Deleting one end of every pair: if every part of `P` that contains none of the pairs `F` has at
most `k` members, then `|P| ≤ |F| + k`, and with equality the pairs are disjoint. -/
theorem delete_ends {P : Finset V} {F : Finset (Finset V)} {k : ℕ} (ne : ∀ s ∈ F, s.Nonempty)
    (ind : ∀ Q ⊆ P, (∀ s ∈ F, ¬s ⊆ Q) → Q.card ≤ k) :
    P.card ≤ F.card + k ∧ (P.card = F.card + k → ∀ s ∈ F, ∀ t ∈ F, s ≠ t → Disjoint s t) := by
  have key : ∀ f : Finset V → V, (∀ s ∈ F, f s ∈ s) → P.card ≤ (F.image f).card + k := by
    intro f hf
    have := ind (P \ F.image f) Finset.sdiff_subset (by
      intro s hs hsub
      have := hsub (hf s hs)
      rw [Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_image_of_mem f hs))
    have h2 := Finset.le_card_sdiff (F.image f) P
    omega
  by_cases hF : F.Nonempty
  · haveI : Nonempty V := by obtain ⟨s, hs⟩ := hF; obtain ⟨v, -⟩ := ne s hs; exact ⟨v⟩
    choose! f hf using ne
    refine ⟨(key f hf).trans (by have := Finset.card_image_le (s := F) (f := f); omega), ?_⟩
    intro e s hs t ht n
    rw [Finset.disjoint_left]
    intro a has hat
    have := key (fun r => if a ∈ r then a else f r) (by intro r hr; split_ifs with h; exacts [h, hf r hr])
    have h2 : (F.image fun r => if a ∈ r then a else f r).card < F.card := by
      refine lt_of_le_of_ne Finset.card_image_le fun h' => n ?_
      exact Finset.card_image_iff.1 h' hs ht (by simp [has, hat])
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    have := ind P subset_rfl (by simp)
    exact ⟨by simpa using this, by simp⟩

/-- `B ≥ p - 3`, and with equality the close pairs are a matching. -/
theorem IsRays.close_count (h : IsRays x) {u : V} (hu : (basesAt x u).Nonempty) :
    (extra x u).card ≤ (closePairs x u).card + 3 ∧ ((extra x u).card = (closePairs x u).card + 3 →
      ∀ s ∈ closePairs x u, ∀ t ∈ closePairs x u, s ≠ t → Disjoint s t) := by
  have hm : ∀ s ∈ closePairs x u, s ⊆ extra x u ∧ s.card = 2 := fun s hs =>
    Finset.mem_powersetCard.1 (Finset.mem_filter.1 hs).1
  apply delete_ends
  · intro s hs; rw [← Finset.card_pos, (hm s hs).2]; norm_num
  · intro Q hQ hn
    refine h.three_apart hu (fun y hy => (mem_extra.1 (hQ hy)).1) fun y hy z hz n c => ?_
    have self : ∀ t, Close x t t := by intro t; unfold Close; rw [h.self]; norm_num
    refine hn {y, z} ?_ (by intro t ht; simp at ht; rcases ht with rfl | rfl <;> assumption)
    rw [closePairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.card_pair n]
    refine ⟨⟨by intro t ht; simp at ht; rcases ht with rfl | rfl; exacts [hQ hy, hQ hz], rfl⟩, ?_⟩
    intro a ha b hb
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact self _
    · exact c
    · exact close_comm.1 c
    · exact self _

end EveryRay
