import OutsideTwoPlanes.General
import OutsideTwoPlanes.Twelve
import SixUntouched.Reduce

/-!
# A contradiction with at most sixteen active rays has no ray with many neighbours (057zm, section 1; used in 057zq)

From 028 (`Enumeration`) and 030 (`OnlyOne16`).
-/

open scoped InnerProductSpace
open Classical TriangleRules BowTies FifteenActive SeventeenActive

namespace ElevenOffTwo

/-- In the graph with fifteen rays each ray has at most four neighbours and lies in a base. -/
theorem table15 : (∀ i ∈ actives, (actives.filter fun j => oZ i j = true).card ≤ 4) ∧ ∀ i ∈ actives, ∃ j ∈ actives, ∃ k ∈ actives, oZ i j = true ∧ oZ i k = true ∧ oZ j k = true := by
  constructor <;> decide +kernel

/-- In the graph with sixteen rays each ray has at most five neighbours. -/
theorem table16 : ∀ i ∈ Finset.range 16, ((Finset.range 16).filter fun j => bit rowsG i j = true).card ≤ 5 := by decide +kernel

variable {W : Type} [Fintype W] {y : W → E} {p : E}

lemma example_zero {z : ℕ → E} (h : IsExample z p) {i j : ℕ} (hi : i ∈ actives) (hj : j ∈ actives) : ⟪z i, z j⟫_ℝ = 0 ↔ oZ i j = true := by
  obtain ⟨L, hL, -⟩ := h
  obtain ⟨r, r0, e⟩ := hL i hi
  obtain ⟨s, s0, e'⟩ := hL j hj
  rw [e, e', real_inner_smul_left, real_inner_smul_right, L.inner_map_map, ← inner_ex_zero]
  simp [r0, s0]

omit [Fintype W] in
/-- The neighbours of a ray, listed by labels. -/
lemma nbrs_le {l : ℕ → W} {A : Finset ℕ} {o : ℕ → ℕ → Bool} {m : ℕ} {S : Finset W} (hl : ∀ v ∈ S, ∃ i ∈ A, v = l i) (hz : ∀ i ∈ A, ∀ j ∈ A, ⟪y (l i), y (l j)⟫_ℝ = 0 → o i j = true)
    (hA : ∀ i ∈ A, (A.filter fun j => o i j = true).card ≤ m) {q : W} (hq : q ∈ S) : (S.filter fun w => ⟪y q, y w⟫_ℝ = 0).card ≤ m := by
  obtain ⟨i, hi, rfl⟩ := hl q hq
  refine le_trans (Finset.card_le_card (t := (A.filter fun j => o i j = true).image l) fun w hw => ?_) (Finset.card_image_le.trans (hA i hi))
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hw
  obtain ⟨j, hj, rfl⟩ := hl w h1
  exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, hz i hi j hj h2⟩, rfl⟩

/-- **At most sixteen active rays with a contradiction: every ray `q` has at least ten rays that are neither `q` nor at a right angle to it.** -/
theorem ten_beside (h : Enumeration) (h16 : OnlyOne16) {C : Set (Finset W)} (hg : IsGHZ y p C) (ha : ∀ w, Active y p w) (hC : FifteenActive.bases y ⊆ C) (hc : Fintype.card W ≤ 16) (q : W) :
    10 ≤ (Finset.univ.filter fun w => w ≠ q ∧ ⟪y q, y w⟫_ℝ ≠ 0).card := by
  by_contra lt
  have nn : ∀ w, ⟪y w, y w⟫_ℝ ≠ 0 := fun w => inner_self_ne_zero.2 (hg.ne_zero w)
  -- the three parts
  have parts : Fintype.card W = 1 + (Finset.univ.filter fun w => ⟪y q, y w⟫_ℝ = 0).card + (Finset.univ.filter fun w => w ≠ q ∧ ⟪y q, y w⟫_ℝ ≠ 0).card := by
    have e : (Finset.univ : Finset W) = insert q ((Finset.univ.filter fun w => ⟪y q, y w⟫_ℝ = 0) ∪ Finset.univ.filter fun w => w ≠ q ∧ ⟪y q, y w⟫_ℝ ≠ 0) := by
      ext w; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; tauto
    have k := congrArg Finset.card e
    rw [Finset.card_univ, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint] at k
    · omega
    · exact Finset.disjoint_left.2 fun w h1 h2 => (Finset.mem_filter.1 h2).2.2 (Finset.mem_filter.1 h1).2
    · intro k
      rcases Finset.mem_union.1 k with k | k
      exacts [nn q (Finset.mem_filter.1 k).2, (Finset.mem_filter.1 k).2.1 rfl]
  have h15 := h.1 _ _ _ _ hg ha
  rcases Nat.lt_or_ge (Fintype.card W) 16 with c | c
  · -- fifteen
    obtain ⟨l, hl, hP⟩ := h.2 _ _ _ _ hg ha (by omega)
    have := nbrs_le (y := y) (l := l) (A := actives) (o := oZ) (S := Finset.univ) (fun v _ => by
      obtain ⟨i, hi, e⟩ := hl.surjOn (Set.mem_univ v); exact ⟨i, hi, e.symm⟩) (fun i hi j hj => (example_zero hP.isExample hi hj).1) table15.1 (Finset.mem_univ q)
    omega
  rcases two_cases h h16 hg ha (by omega) hC with ⟨w, -, l, hP, hl⟩ | ⟨l, hP, hl⟩
  · by_cases wq : w = q
    · -- the fifteen rays without `q`: at least six leaves, each in a base with two other rays
      subst wq
      set A := Finset.univ.filter fun v => ⟪y w, y v⟫_ℝ = 0 with hA
      set B := Finset.univ.filter fun v => v ≠ w ∧ ⟪y w, y v⟫_ℝ ≠ 0 with hB
      have wl : ∀ i ∈ actives, l i ≠ w := fun i hi e => by
        -- sixteen rays, fifteen labels
        have : (Finset.univ : Finset W) ⊆ actives.image l := fun v _ => by
          by_cases vw : v = w
          · exact Finset.mem_image.2 ⟨i, hi, by rw [e, vw]⟩
          · obtain ⟨j, hj, e'⟩ := hl v vw; exact Finset.mem_image.2 ⟨j, hj, e'.symm⟩
        have := (Finset.card_le_card this).trans Finset.card_image_le
        rw [Finset.card_univ, show actives.card = 15 by decide] at this
        omega
      have key : ∀ a ∈ A, ∃ b d, b ∈ B ∧ d ∈ B ∧ ⟪y b, y d⟫_ℝ = 0 ∧ ⟪y b, y a⟫_ℝ = 0 ∧ ⟪y d, y a⟫_ℝ = 0 := by
        intro a ha'
        have wa := (Finset.mem_filter.1 ha').2
        obtain ⟨i, hi, rfl⟩ := hl a (by rintro rfl; exact nn _ wa)
        obtain ⟨j, hj, k, hk, o1, o2, o3⟩ := table15.2 i hi
        have z := fun {i j} hi hj => example_zero hP.isExample (i := i) (j := j) hi hj
        have ij : ⟪y (l i), y (l j)⟫_ℝ = 0 := (z hi hj).2 o1
        have ik : ⟪y (l i), y (l k)⟫_ℝ = 0 := (z hi hk).2 o2
        have jk : ⟪y (l j), y (l k)⟫_ℝ = 0 := (z hj hk).2 o3
        have ne : ∀ {m n}, m ∈ actives → ⟪y (l i), y (l m)⟫_ℝ = 0 → ⟪y (l i), y (l n)⟫_ℝ = 0 → ⟪y (l m), y (l n)⟫_ℝ = 0 → n ∈ actives → l m ∈ B := fun {m n} hm h1 h2 h3 hn => by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, wl m hm, fun h4 => ?_⟩
          obtain ⟨r, e⟩ := FifteenActive.perp_unique (hg.ne_zero (l i)) (hg.ne_zero (l m)) h1 (hg.ne_zero w) (by rw [real_inner_comm]; exact h2) (by rw [real_inner_comm]; exact h3) wa h4
          exact hg.not_parallel w (l n) (wl n hn).symm r e
        exact ⟨l j, l k, ne hj ij ik jk hk, ne hk ik ij (by rw [real_inner_comm]; exact jk) hj, jk, by rw [real_inner_comm]; exact ij, by rw [real_inner_comm]; exact ik⟩
      choose! f g hf hg' hfg fa ga using key
      -- a ray of `B` has only one neighbour in `A`
      have one : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ⟪y b, y a⟫_ℝ = 0 → ⟪y b, y a'⟫_ℝ = 0 → a = a' := fun a h1 a' h2 b hb h3 h4 => by
        by_contra n
        have wa := (Finset.mem_filter.1 h1).2
        have wa' := (Finset.mem_filter.1 h2).2
        obtain ⟨-, bw, nb⟩ := Finset.mem_filter.1 hb
        obtain ⟨r, e⟩ := BowTies.perp_unique (hg.ne_zero w) (hg.ne_zero a) (fun r e => hg.not_parallel w b bw.symm r e) (by rw [real_inner_comm]; exact wa) (by rw [real_inner_comm]; exact h3)
          (by rw [real_inner_comm]; exact wa') (by rw [real_inner_comm]; exact h4)
        exact hg.not_parallel a a' n r e
      have d1 : (A.image f ∪ A.image g).card = A.card + A.card := by
        rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
        · exact fun a h1 a' h2 e => one a h1 a' h2 (g a) (hg' a h1) (ga a h1) (by have := ga a' h2; rwa [show g a' = g a from e.symm] at this)
        · exact fun a h1 a' h2 e => one a h1 a' h2 (f a) (hf a h1) (fa a h1) (by have := fa a' h2; rwa [show f a' = f a from e.symm] at this)
        · refine Finset.disjoint_left.2 fun v h1 h2 => ?_
          obtain ⟨a, ha1, rfl⟩ := Finset.mem_image.1 h1
          obtain ⟨a', ha2, e⟩ := Finset.mem_image.1 h2
          have := one a ha1 a' ha2 (f a) (hf a ha1) (fa a ha1) (by rw [← e]; exact ga a' ha2)
          subst this
          have := hfg a ha1
          rw [e] at this
          exact nn _ this
      have d2 := Finset.card_le_card (show A.image f ∪ A.image g ⊆ B from Finset.union_subset (Finset.image_subset_iff.2 hf) (Finset.image_subset_iff.2 hg'))
      omega
    · have := nbrs_le (y := y) (l := l) (A := actives) (o := oZ) (S := Finset.univ.erase w) (fun v hv => hl v (Finset.ne_of_mem_erase hv))
        (fun i hi j hj => (example_zero hP.isExample hi hj).1) table15.1 (Finset.mem_erase.2 ⟨Ne.symm wq, Finset.mem_univ q⟩)
      have e : (Finset.univ.filter fun v => ⟪y q, y v⟫_ℝ = 0).card ≤ ((Finset.univ.erase w).filter fun v => ⟪y q, y v⟫_ℝ = 0).card + 1 := by
        rw [Finset.filter_erase]
        have := Finset.pred_card_le_card_erase (s := Finset.univ.filter fun v => ⟪y q, y v⟫_ℝ = 0) (a := w)
        omega
      omega
  · obtain ⟨e, m, hG, -, d⟩ := hP.rigid fun i _ => (ha (l i)).1
    have := nbrs_le (y := y) (l := l) (A := Finset.range 16) (o := bit rowsG) (S := Finset.univ) (fun v _ => hl v) (fun i hi j hj k => by
      rw [(d i hi).inner (d j hj), gr_zero hG (by have := Finset.mem_range.1 hi; omega) (by have := Finset.mem_range.1 hj; omega)] at k
      exact k) table16 (Finset.mem_univ q)
    omega

/-- The same with any set in place of the filter. -/
theorem ten_beside' (h : Enumeration) (h16 : OnlyOne16) {C : Set (Finset W)} (hg : IsGHZ y p C) (ha : ∀ w, Active y p w) (hC : FifteenActive.bases y ⊆ C) (hc : Fintype.card W ≤ 16) (q : W) :
    ∃ B : Finset W, 10 ≤ B.card ∧ ∀ w ∈ B, w ≠ q ∧ ⟪y q, y w⟫_ℝ ≠ 0 := ⟨_, ten_beside h h16 hg ha hC hc q, fun _ hw => (Finset.mem_filter.1 hw).2⟩

end ElevenOffTwo
