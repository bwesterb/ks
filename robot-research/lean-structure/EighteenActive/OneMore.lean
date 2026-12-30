import EighteenActive.Extension

/-! # The graph with sixteen active rays and one ray more (math-model 030c, "One more active ray") -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive

namespace EighteenActive

/-! ### The table -/

theorem rowsX_fact : ∀ i ∈ Finset.range 36, ∀ j ∈ Finset.range 36,
    (dotT (grX i) (grX j) = ⟨0, 0⟩ ↔ bit rowsX i j = true) := by decide +kernel

theorem grX_ne : ∀ i ∈ Finset.range 36, grX i 0 ≠ ⟨0, 0⟩ ∨ grX i 1 ≠ ⟨0, 0⟩ ∨ grX i 2 ≠ ⟨0, 0⟩ := by
  decide +kernel

theorem grX_old : ∀ i ∈ Finset.range 25, grX i = grZ i := by decide +kernel

/-- The directions of the table in a given frame. -/
noncomputable def gx (e : Fin 3 → E) (i : ℕ) : E := W e (grX i 0).val (grX i 1).val (grX i 2).val

theorem gx_old (e : Fin 3 → E) {i : ℕ} (hi : i < 25) : gx e i = gr e i := by
  rw [gx, gr, grX_old i (Finset.mem_range.2 hi)]

theorem gx_zero {e : Fin 3 → E} {m : ℝ} (h : GFrame e m) {i j : ℕ} (hi : i < 36) (hj : j < 36) :
    ⟪gx e i, gx e j⟫_ℝ = 0 ↔ bit rowsX i j = true := by
  rw [← rowsX_fact i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj), ← Zt.val_eq_zero, gx, gx,
    h.2.inner]
  have : m * 3 * (grX i 0).val * (grX j 0).val + m * (6 * theta) * (grX i 1).val * (grX j 1).val +
      m * (4 * theta - 6) * (grX i 2).val * (grX j 2).val = m * (dotT (grX i) (grX j)).val := by
    simp only [dotT, Zt.val_add, Zt.val_mul]
    simp only [show Zt.val ⟨3, 0⟩ = 3 by simp [Zt.val], show Zt.val ⟨0, 6⟩ = 6 * theta by simp [Zt.val],
      show Zt.val ⟨-6, 4⟩ = 4 * theta - 6 by simp [Zt.val]; ring]
    ring
  rw [this, mul_eq_zero]
  exact or_iff_right h.1.ne'

theorem gx_ne {e : Fin 3 → E} {m : ℝ} (h : GFrame e m) {i : ℕ} (hi : i < 36) : gx e i ≠ 0 :=
  h.2.ne (by simpa only [Ne, Zt.val_eq_zero] using grX_ne i (Finset.mem_range.2 hi))

/-- The directions at right angles to the state. -/
def horX : Finset ℕ := {16, 17, 18, 19, 20, 23, 24, 25, 26, 27, 28, 35}

/-- The seven labels that the new ray can have. -/
def newX : Finset ℕ := {22, 29, 30, 31, 32, 33, 34}

theorem goodX : ∀ z ∈ newX, Good (bit rowsX) 36 21 (actX z) horX (onesX z) (korsX z) := by
  intro z hz
  constructor <;> (revert z; decide +kernel)

/-- With no new label. -/
theorem goodX0 : Good (bit rowsX) 36 21 (Finset.range 16) horX {0, 3, 9, 12, 15} {18, 19} := by
  constructor <;> decide +kernel

/-- Two of the sixteen at a right angle: the third direction is one of the sixteen, or 22, or at a right
angle to the state. -/
theorem third_fact : ∀ i ∈ Finset.range 16, ∀ j ∈ Finset.range 16, bit rowsX i j = true →
    ∃ k ∈ Finset.range 16 ∪ {22} ∪ horX, bit rowsX k i = true ∧ bit rowsX k j = true := by
  decide +kernel

/-- For each of the sixteen: the direction `h` at a right angle to it and the state, and the partner. -/
theorem partner_fact : ∀ i ∈ Finset.range 16, ∃ h ∈ horX, ∃ k ∈ Finset.range 16 ∪ newX,
    bit rowsX h i = true ∧ bit rowsX k i = true ∧ bit rowsX k h = true := by decide +kernel

theorem horX_fact : ∀ h ∈ horX, h < 36 ∧ bit rowsX h 21 = true := by decide +kernel
theorem newX_lt : ∀ h ∈ newX, h < 36 := by decide

/-! ### The seven cases, and the ray in no base with an active ray -/

variable {V : Type} {x : V → E} {p : E}

/-- **One ray more is not enough**: a set of rays whose active rays are a placement of the graph with
sixteen rays and at most one ray more has a colouring with the state at 0. -/
theorem one_more_colouring (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    {l : ℕ → V} (hP : Placement16 (fun i => x (l i)) p)
    (hact : ∀ i ∈ Finset.range 16, ⟪x (l i), p⟫_ℝ ≠ 0) (w : V)
    (hl : ∀ v, Active x p v → v ≠ w → ∃ i ∈ Finset.range 16, v = l i) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
      ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c := by
  classical
  obtain ⟨e, m, hG, hp, d⟩ := hP.rigid hact
  have hp' : p = gx e 21 := by rw [hp, gx_old e (by norm_num)]
  have d' : ∀ i ∈ Finset.range 16, Dir (x (l i)) (gx e i) := fun i hi => by
    rw [gx_old e (by have := Finset.mem_range.1 hi; omega)]; exact d i hi
  have lt16 : ∀ i ∈ Finset.range 16, i < 36 := fun i hi => by have := Finset.mem_range.1 hi; omega
  have ex : ∀ v, Active x p v → v ≠ w → ∃ i ∈ Finset.range 16, Dir (x v) (gx e i) := by
    intro v hv hvw
    obtain ⟨i, hi, rfl⟩ := hl v hv hvw
    exact ⟨i, hi, d' i hi⟩
  have hz : ∀ i < 36, gx e i ≠ 0 := fun i hi => gx_ne hG hi
  have ho : ∀ i < 36, ∀ j < 36, (⟪gx e i, gx e j⟫_ℝ = 0 ↔ bit rowsX i j = true) :=
    fun i hi j hj => gx_zero hG hi hj
  have hdp : Dir p (gx e 21) := by rw [hp']; exact Dir.refl _
  -- the new ray has a label, or is not active, or lies in no base with an active ray
  have key : Active x p w → (∃ k ∈ Finset.range 16 ∪ newX, Dir (x w) (gx e k)) ∨ Lonely x p w := by
    intro hw
    by_contra hno
    push Not at hno
    obtain ⟨hno, hlon⟩ := hno
    simp only [Lonely, not_forall] at hlon
    obtain ⟨b, c, hb, wb, wc, bc, -⟩ := hlon
    have hbw : b ≠ w := by rintro rfl; exact h0 _ (inner_self_eq_zero.1 wb)
    obtain ⟨i, hi, di⟩ := ex b hb hbw
    have wb' : ⟪x w, gx e i⟫_ℝ = 0 := ((Dir.refl _).inner di).1 wb
    by_cases hc : ⟪x c, p⟫_ℝ = 0
    · obtain ⟨h, hh, k, hk, o1, o2, o3⟩ := partner_fact i hi
      obtain ⟨lh, oh⟩ := horX_fact h hh
      have lk : k < 36 := by
        rcases Finset.mem_union.1 hk with hk | hk
        exacts [lt16 k hk, newX_lt k hk]
      have hph : ⟪gx e h, p⟫_ℝ = 0 := by rw [hp']; exact (ho h lh 21 (by norm_num)).2 oh
      have dc : Dir (x c) (gx e h) := dir_perp' hP.state (fun r e' => hb.2 r e') (h0 c)
        (hz h lh) (symm0 bc) hc ((Dir.refl _).inner di |>.2 ((ho h lh i (lt16 i hi)).2 o1)) hph
      refine hno k hk (dir_perp (a := gx e i) (b := gx e h) (hz i (lt16 i hi)) (hz h lh)
        (symm0 ((ho h lh i (lt16 i hi)).2 o1)) (h0 w) (hz k lk) wb' (((Dir.refl _).inner dc).1 wc)
        ((ho k lk i (lt16 i hi)).2 o2) ((ho k lk h lh).2 o3))
    · have hcact : Active x p c := by
        refine ⟨hc, fun r e' => ?_⟩
        rw [e', real_inner_smul_right] at bc
        rcases mul_eq_zero.1 bc with hr | hr
        · exact h0 c (by rw [e', hr, zero_smul])
        · exact hb.1 hr
      have hcw : c ≠ w := by rintro rfl; exact h0 _ (inner_self_eq_zero.1 wc)
      obtain ⟨j, hj, dj⟩ := ex c hcact hcw
      obtain ⟨k, hk, o1, o2⟩ := third_fact i hi j hj ((ho i (lt16 i hi) j (lt16 j hj)).1
        ((di.inner dj).1 bc))
      have lk : k < 36 := by
        simp only [Finset.mem_union, Finset.mem_singleton] at hk
        rcases hk with (hk | rfl) | hk
        exacts [lt16 k hk, by norm_num, (horX_fact k hk).1]
      have dk : Dir (x w) (gx e k) := dir_perp (hz i (lt16 i hi)) (hz j (lt16 j hj))
        ((di.inner dj).1 bc) (h0 w) (hz k lk) wb' (((Dir.refl _).inner dj).1 wc)
        ((ho k lk i (lt16 i hi)).2 o1) ((ho k lk j (lt16 j hj)).2 o2)
      simp only [Finset.mem_union, Finset.mem_singleton] at hk
      rcases hk with (hk | rfl) | hk
      · exact hno k (Finset.mem_union_left _ hk) dk
      · exact hno 22 (by decide) dk
      · refine hw.1 ((dk.inner hdp).2 ((ho k lk 21 (by norm_num)).2 (horX_fact k hk).2))
  by_cases hz' : ∃ k ∈ newX, Dir (x w) (gx e k)
  · obtain ⟨k, hk, dk⟩ := hz'
    refine ((goodX k hk).zero hz ho hdp).colouring h0 hn fun v hv => Or.inl ?_
    by_cases hvw : v = w
    · subst hvw; exact ⟨k, Finset.mem_insert_self _ _, dk⟩
    · obtain ⟨i, hi, di⟩ := ex v hv hvw
      exact ⟨i, Finset.mem_insert_of_mem hi, di⟩
  · refine (goodX0.zero hz ho hdp).colouring h0 hn fun v hv => ?_
    by_cases hvw : v = w
    · subst hvw
      rcases key hv with ⟨k, hk, dk⟩ | h
      · rcases Finset.mem_union.1 hk with hk | hk
        · exact Or.inl ⟨k, hk, dk⟩
        · exact absurd ⟨k, hk, dk⟩ hz'
      · exact Or.inr h
    · exact Or.inl (ex v hv hvw)

/-- **The graph with sixteen rays needs two more active rays** (no hypothesis about an enumeration): in
a Kochen-Specker system that contains it, the active rays are not all among the sixteen and one further
ray `w`. -/
theorem never_second_plus_one (hx : IsKS x) {l : ℕ → V} (hP : Placement16 (fun i => x (l i)) p)
    (hact : ∀ i ∈ Finset.range 16, ⟪x (l i), p⟫_ℝ ≠ 0) (w : V)
    (hl : ∀ v, Active x p v → v ≠ w → ∃ i ∈ Finset.range 16, v = l i) : False := by
  obtain ⟨c, hc, hm⟩ := one_more_colouring hx.ne_zero hx.not_parallel hP hact w hl
  obtain ⟨t, ht, hno⟩ := (ghz_of_isKS hx hP.state).no_choice c hc
  obtain ⟨a, ha, hac⟩ := hm t ht
  exact hno a ha hac

end EighteenActive
