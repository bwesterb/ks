import EightMargin.Cases
import EightMargin.Tables

/-!
# The angular count of 027d, and the theorem for eight bases

`eight`: the margin `1/1764` (the text has `1/3200`).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)
open NineRequired (ov U)
open SevenApart

namespace EightMargin

variable {V : Type} {x : V → E} {v : E} {d : ℝ} {F : Finset (Finset V)}

/-- **Inequality (1) of 027d** with a table `T`: `b` touched and `f` full bases, `K` the pairs of ends of the contacts. -/
theorem count {ι : Type} [Fintype ι] {p : ι → ℝ} {w : ι → ℝ → ℝ} {P L C β : ℝ} (T : Tilt p w P L C d β) (H : Conf x v d F)
    (hno : ∀ c : Set V, c ⊆ act x v d → NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c)
    (K : Finset (Sym2 V)) (hK : ∀ k ∈ K, ∃ a b, k = s(a, b) ∧ a ∈ act x v d ∧ b ∈ act x v d ∧ ⟪x a, x b⟫_ℝ = 0)
    (cov : ∀ S ∈ F, ∀ T ∈ F, ∀ a b, Contact x (act x v d) S T a b → s(a, b) ∈ K) :
    P ≤ (tou (act x v d) F).card * (P - β) + (ful (act x v d) F).card * (P - L) + K.card * C := by
  classical
  have pos : ∀ a ∈ act x v d, 0 < cosSq v (x a) := fun a h => H.nonneg.trans_lt h
  have := winners H.rays H.pole H.base pos hno T.p_nonneg T.w_nonneg T.w_le T.contact (fun t => if Touched (act x v d) t then β else L)
    (fun t ht => ?_) K hK cov
  · rw [T.sum] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not F (Touched (act x v d))]
    congr 1
    · rw [Finset.sum_congr rfl (g := fun _ => P - β) fun t ht => by rw [ite_eq_left (Finset.mem_filter.1 ht).2], Finset.sum_const, nsmul_eq_mul]
      unfold tou; congr!
    · rw [Finset.sum_congr rfl (g := fun _ => P - L) fun t ht => by rw [ite_eq_right (Finset.mem_filter.1 ht).2], Finset.sum_const, nsmul_eq_mul]
      unfold ful; congr!
  · obtain ⟨a, ha, b, hb, hab, aA, bA⟩ := H.two t ht
    obtain ⟨c, hc, hac, hbc⟩ := third_of (H.base t ht) a b
    have hs := height_sum H.rays H.pole (H.base t ht) ha hb hc hab hac hbc
    split_ifs with h
    · obtain ⟨h, hh, h0⟩ := h
      have ch : cosSq v (x c) ≤ d := by
        have : h = c := by
          by_contra hne
          have : ({a, b, c, h} : Finset V).card ≤ 3 := by
            rw [← (H.base t ht).card_eq]
            refine Finset.card_le_card fun z hz => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          rw [Finset.card_eq_four.2 ⟨a, b, c, h, hab, hac, fun e => h0 (e ▸ aA), hbc, fun e => h0 (e ▸ bA), Ne.symm hne, rfl⟩] at this
          omega
        rw [← this]; exact not_lt.1 h0
      have c0 : 0 ≤ cosSq v (x c) := by unfold cosSq; positivity
      exact Or.inr ⟨a, ha, b, hb, hab, aA, bA, T.pair _ _ (pos a aA) (pos b bA) (by linarith) (by linarith)⟩
    · have cA : c ∈ act x v d := by by_contra h'; exact h ⟨c, hc, h'⟩
      exact Or.inl ⟨a, ha, b, hb, c, hc, hab, hac, hbc, aA, bA, cA, T.triple _ _ _ (pos a aA) (pos b bA) (pos c cA) hs⟩

/-- **Theorem of math-model 027d, with a larger margin**: at most eight bases leave the margin `1/1764`. -/
theorem eight : Margin 8 (1 / 1764) := by
  classical
  intro V x v F hx hv hF hc
  rcases Nat.lt_or_ge F.card 8 with h7 | h8
  · exact (margin_seven.mono le_rfl (by norm_num)) V x v F hx hv hF (by omega)
  have hc : F.card = 8 := by omega
  by_contra hcon
  have hno : ∀ c : Set V, c ⊆ act x v (1 / 1764) → NoRightAngle x c → ∃ t ∈ F, ∀ a ∈ t, a ∉ c := by
    intro c c1 c2
    by_contra h
    push Not at h
    exact hcon ⟨c, c2, h, c1⟩
  -- every base has two active rays
  have two : ∀ t ∈ F, ∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ a ∈ act x v (1 / 1764) ∧ b ∈ act x v (1 / 1764) := by
    intro t ht
    by_contra h2
    push Not at h2
    obtain ⟨a, b, c, hab, hac, hbc, e⟩ := Finset.card_eq_three.1 (hF t ht).card_eq
    have ha : a ∈ t := by simp [e]
    have hb : b ∈ t := by simp [e]
    have hc' : c ∈ t := by simp [e]
    have hs := height_sum hx hv (hF t ht) ha hb hc' hab hac hbc
    obtain ⟨z, hz, h1⟩ : ∃ z ∈ t, 1 - 2 / 1764 ≤ cosSq v (x z) := by
      have q1 := h2 a ha b hb hab
      have q2 := h2 a ha c hc' hac
      have q3 := h2 b hb c hc' hbc
      simp only [act, Set.mem_ofPred_eq, not_lt] at q1 q2 q3
      by_cases k1 : 1 / 1764 < cosSq v (x a)
      · exact ⟨a, ha, by linarith [q1 k1, q2 k1]⟩
      · by_cases k2 : 1 / 1764 < cosSq v (x b)
        · exact ⟨b, hb, by linarith [q3 k2]⟩
        · exact ⟨c, hc', by linarith⟩
    obtain ⟨c, c1, c2, c3⟩ := margin_seven V x v (F.erase t) hx hv (fun s hs => hF s (Finset.mem_of_mem_erase hs))
      (by rw [Finset.card_erase_of_mem ht]; omega)
    have key : ∀ b ∈ c, ⟪x z, x b⟫_ℝ ≠ 0 := fun b hb h0 => by
      linarith [height_two hv (hx.ne_zero z) (hx.ne_zero b) h0, c3 b hb]
    obtain ⟨s, hs, h⟩ := hno ({z} ∪ c) (by
      rintro b (hb | hb)
      · rw [Set.mem_singleton_iff.1 hb]; change 1 / 1764 < cosSq v (x z); linarith
      · change 1 / 1764 < cosSq v (x b); linarith [c3 b hb]) (by
      rintro b (hb | hb) b' (hb' | hb') hne h0
      · exact hne ((Set.mem_singleton_iff.1 hb).trans (Set.mem_singleton_iff.1 hb').symm)
      · rw [Set.mem_singleton_iff.1 hb] at h0; exact key b' hb' h0
      · rw [Set.mem_singleton_iff.1 hb', real_inner_comm] at h0; exact key b hb h0
      · exact c1 b hb b' hb' hne h0)
    by_cases e : s = t
    · subst e; exact h z hz (Or.inl rfl)
    · obtain ⟨b, hb, hbc⟩ := c2 s (Finset.mem_erase.2 ⟨e, hs⟩)
      exact h b hb (Or.inr hbc)
  have H : Conf x v (1 / 1764) F := ⟨hx, hv, by norm_num, hF, two⟩
  obtain ⟨t₀, ht₀⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
  have : Nonempty V := ⟨(two t₀ ht₀).choose⟩
  obtain ⟨K, k1, k2, k3, k4⟩ := exists_ends hx hF (act x v (1 / 1764))
  have cm := card_meets x (act x v (1 / 1764)) F
  rw [hc, show Nat.choose 8 2 = 28 by decide] at cm
  have tf := tou_add_ful (act x v (1 / 1764)) F
  obtain ⟨b, hb⟩ : ∃ b, b = (tou (act x v (1 / 1764)) F).card := ⟨_, rfl⟩
  have hf : (ful (act x v (1 / 1764)) F).card = 8 - b := by omega
  have b8 : b ≤ 8 := by omega
  have c2 := count tilt2 H hno K k1 k2
  have c4 := count tilt4 H hno K k1 k2
  have c5 := count tilt5 H hno K k1 k2
  rw [← hb, hf, Nat.cast_sub b8] at c2 c4 c5
  have hap2 : (Merged x (act x v (1 / 1764)) F → (misses x (act x v (1 / 1764)) F).card ≤ 1) → ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      s(i, j) ≠ s(k, l) → misses x (act x v (1 / 1764)) F = {s(i, j), s(k, l)} → Apart (act x v (1 / 1764)) i j := by
    intro hm i j k l ik il jk jl hne h
    have m : Miss x (act x v (1 / 1764)) F i j := mem_misses.1 (by rw [h]; simp)
    have other : ∀ R ∈ F, ∀ S ∈ F, R ≠ i → R ≠ j → (S = i ∨ S = j) → InC x (act x v (1 / 1764)) S R := by
      intro R hR S hS ri rj hSS
      by_contra hcon
      have := mem_misses.2 (⟨hS, hR, by rintro rfl; rcases hSS with h | h <;> contradiction, hcon⟩ : Miss x (act x v (1 / 1764)) F S R)
      rw [h, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Sym2.eq_iff] at this
      rcases this with (⟨-, h⟩ | ⟨-, h⟩) | (⟨h, -⟩ | ⟨h, -⟩)
      · exact rj h
      · exact ri h
      · rcases hSS with h' | h'
        exacts [ik (h'.symm.trans h), jk (h'.symm.trans h)]
      · rcases hSS with h' | h'
        exacts [il (h'.symm.trans h), jl (h'.symm.trans h)]
    refine apart_of hx hv hF (margin_seven.mono (m' := 6) (by norm_num) (by norm_num)) (by omega) hno (fun hM => ?_) m.left m.right m.ne
      fun R hR h1 h2 => ⟨other R hR i m.left h1 h2 (Or.inl rfl), other R hR j m.right h1 h2 (Or.inr rfl)⟩
    have := hm hM
    rw [h, Finset.card_pair hne] at this; omega
  -- the number of distinct contacts
  have lim : ∀ n : ℕ, 28 ≤ n + K.card → (misses x (act x v (1 / 1764)) F).card ≤ n ∧
      (Merged x (act x v (1 / 1764)) F → (misses x (act x v (1 / 1764)) F).card + 1 ≤ n) :=
    fun n h => ⟨by omega, fun h' => by have := k4 h'; omega⟩
  have ge : ∀ n : ℕ, ((K.card : ℝ) + n ≤ 27 → False) → 28 ≤ n + K.card := fun n h => by
    by_contra h'
    refine h ?_
    have : K.card + n ≤ 27 := by omega
    exact_mod_cast this
  have K28 : (K.card : ℝ) ≤ 28 := by exact_mod_cast (by omega : K.card ≤ 28)
  rw [table2_P] at c2; rw [table4_P] at c4; rw [NineRequired.table5_P] at c5
  norm_num at c2 c4 c5
  interval_cases b
  · norm_num at c2; linarith
  · norm_num at c2; linarith
  · norm_num at c2; linarith
  · obtain ⟨l1, l2⟩ := lim 1 (ge 1 fun h => by norm_num at c4 h; linarith)
    refine H.three hb.symm hf l1 fun i j h => ?_
    have m : Miss x (act x v (1 / 1764)) F i j := mem_misses.1 (by rw [h]; simp)
    have other : ∀ R ∈ F, ∀ S ∈ F, R ≠ i → R ≠ j → (S = i ∨ S = j) → InC x (act x v (1 / 1764)) S R := by
      intro R hR S hS ri rj hSS
      by_contra hcon
      have := mem_misses.2 (⟨hS, hR, by rintro rfl; rcases hSS with h | h <;> contradiction, hcon⟩ : Miss x (act x v (1 / 1764)) F S R)
      rw [h, Finset.mem_singleton, Sym2.eq_iff] at this
      rcases this with ⟨-, h⟩ | ⟨-, h⟩
      exacts [rj h, ri h]
    refine apart_of hx hv hF (margin_seven.mono (m' := 6) (by norm_num) (by norm_num)) (by omega) hno (fun hM => ?_) m.left m.right m.ne
      fun R hR h1 h2 => ⟨other R hR i m.left h1 h2 (Or.inl rfl), other R hR j m.right h1 h2 (Or.inr rfl)⟩
    have := l2 hM
    rw [h, Finset.card_singleton] at this; omega
  · obtain ⟨l1, l2⟩ := lim 2 (ge 2 fun h => by norm_num at c4 h; linarith)
    exact H.four hb.symm hf l1 (hap2 fun h => by have := l2 h; omega)
  · obtain ⟨l1, l2⟩ := lim 2 (ge 2 fun h => by norm_num at c5 h; linarith)
    exact H.five hb.symm hf l1 (hap2 fun h => by have := l2 h; omega)
  · norm_num at c5; linarith
  · norm_num at c5; linarith
  · norm_num at c5; linarith

end EightMargin
