import HalfTurn.FiveLow
import HalfTurn.Main

/-!
# Which rings of five cycle the axes (math-model 060c)

`p 0, ..., p 4` are five different rays, next ones at right angles.  `g i` are the three axes of the frame of the edge
from `p i` to `p (i + 1)`: slot 0 is the ray `p i`, slot 1 the ray `p (i + 1)`, slot 2 the third axis.  At the pivot `p i`
the frame `g (i + 4)` turns to the frame `g i`; the bijection `β i` of the slots keeps the pivot, `β i 1 = 0`.  The incoming
neighbour `p (i + 4)` (slot 0) goes to the outgoing neighbour (`β i 0 = 1`, map A of the text) or to the other slot
(`β i 0 = 2`, map B). -/

open scoped InnerProductSpace
open Real TriangleRules BowTies FrameRings

namespace HalfTurn

/-- **A ring of five different rays**, next ones at right angles.  (Two rays of the ring that are not next to each other
are `p i` and `p (i + 2)` for some `i`.) -/
structure Ring5 (p : Fin 5 → E) : Prop where
  ne_zero : ∀ i, p i ≠ 0
  orth : ∀ i, ⟪p i, p (i + 1)⟫_ℝ = 0
  apart : ∀ i, ¬∃ r : ℝ, p (i + 2) = r • p i

/-- The squared cosine between the two neighbours of the ray `i`. -/
noncomputable def csq (p : Fin 5 → E) (i : Fin 5) : ℝ := cosSq (p (i + 4)) (p (i + 1))

/-- The frames of the five edges. -/
structure EdgeFrames (p : Fin 5 → E) (g : Fin 5 → Fin 3 → E) : Prop where
  isAxes : ∀ i, IsAxes (g i)
  fst : ∀ i, SameLine (p i) (g i 0)
  snd : ∀ i, SameLine (p (i + 1)) (g i 1)

/-- The turning at the pivot `i`. -/
noncomputable def turnAt (g : Fin 5 → Fin 3 → E) (β : Fin 5 → Equiv.Perm (Fin 3)) (i : Fin 5) : ℝ :=
  turning (g (i + 4)) fun l => g i (β i l)

/-- **A choice of shortest turns**: every bijection keeps the pivot and turns by at most 45 degrees. -/
def ShortChoice (g : Fin 5 → Fin 3 → E) (β : Fin 5 → Equiv.Perm (Fin 3)) : Prop :=
  ∀ i, β i 1 = 0 ∧ turnAt g β i ≤ π / 4

/-- Once around, from the frame `g 4` back to it. -/
def once (β : Fin 5 → Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) := β 4 * β 3 * β 2 * β 1 * β 0

/-! ### The five squared cosines -/

theorem cosSq_le_one (a b : E) : cosSq a b ≤ 1 := by
  unfold cosSq
  refine div_le_one_of_le₀ ?_ (mul_nonneg real_inner_self_nonneg real_inner_self_nonneg)
  have := real_inner_mul_inner_self_le a b
  rwa [pow_two]

theorem parallel_of_cosSq {a b : E} (hb : b ≠ 0) (ha : a ≠ 0) (h : cosSq a b = 1) : ∃ r : ℝ, a = r • b := by
  have pb := inner_self_pos hb
  have pa := inner_self_pos ha
  refine ⟨⟪a, b⟫_ℝ / ⟪b, b⟫_ℝ, ?_⟩
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  unfold cosSq at h
  rw [div_eq_one_iff_eq (by positivity)] at h
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm a b]
  field_simp
  linear_combination -h

/-- Five vectors in a row at right angles: the relation of 005. -/
theorem cos_relation {a b e f : E} (ha : a ≠ 0) (hb : b ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (h1 : ⟪b, e⟫_ℝ = 0)
    (h2 : ⟪e, f⟫_ℝ = 0) (h3 : ⟪f, a⟫_ℝ = 0) : cosSq a b = (1 - cosSq b f) * (1 - cosSq e a) := by
  obtain ⟨g, g0, ge, gf⟩ := OneCut.exists_perp2 he (v := f) fun r hr => by
    rw [hr, real_inner_smul_right] at h2
    rcases mul_eq_zero.1 h2 with h | h
    · rw [h, zero_smul] at hr; exact hf hr
    · exact he (inner_self_eq_zero.1 h)
  have hA : IsAxes ![e, f, g] := by
    refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (apply sym0; assumption)
  have sa := hA.sum_cosSq ha
  have sb := hA.sum_cosSq hb
  rw [Fin.sum_univ_three] at sa sb
  have sa : cosSq a e + cosSq a f + cosSq a g = 1 := sa
  have sb : cosSq b e + cosSq b f + cosSq b g = 1 := sb
  rw [cosSq_eq_zero (sym0 h3)] at sa
  rw [cosSq_eq_zero h1] at sb
  rw [show 1 - cosSq b f = cosSq b g by linarith, show 1 - cosSq e a = cosSq a g by rw [cosSq_comm e a]; linarith]
  -- `a` is a combination of `e` and `g`
  have ea : a = (⟪a, e⟫_ℝ / ⟪e, e⟫_ℝ) • e + (⟪a, g⟫_ℝ / ⟪g, g⟫_ℝ) • g := by
    have pe := (inner_self_pos he).ne'
    have pg := (inner_self_pos g0).ne'
    rw [← sub_eq_zero]
    refine hA.eq_zero fun i => ?_
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    fin_cases i
    · show ⟪a, e⟫_ℝ - (_ * ⟪e, e⟫_ℝ + _ * ⟪g, e⟫_ℝ) = 0
      rw [ge]; field_simp; ring
    · show ⟪a, f⟫_ℝ - (_ * ⟪e, f⟫_ℝ + _ * ⟪g, f⟫_ℝ) = 0
      rw [sym0 h3, h2, gf]; ring
    · show ⟪a, g⟫_ℝ - (_ * ⟪e, g⟫_ℝ + _ * ⟪g, g⟫_ℝ) = 0
      rw [sym0 ge]; field_simp; ring
  have eab : ⟪a, b⟫_ℝ = ⟪a, g⟫_ℝ / ⟪g, g⟫_ℝ * ⟪b, g⟫_ℝ := by
    conv_lhs => rw [ea]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, sym0 h1, real_inner_comm b g]; ring
  have pa := (inner_self_pos ha).ne'
  have pb := (inner_self_pos hb).ne'
  have pg := (inner_self_pos g0).ne'
  unfold cosSq
  rw [eab]
  field_simp

variable {p : Fin 5 → E} {g : Fin 5 → Fin 3 → E} {β : Fin 5 → Equiv.Perm (Fin 3)}

theorem idx5 : ∀ i : Fin 5, i + 4 + 1 = i ∧ i + 1 + 1 = i + 2 ∧ i + 2 + 1 = i + 3 ∧ i + 3 + 1 = i + 4 ∧ i + 2 + 4 = i + 1 ∧
    i + 3 + 4 = i + 2 ∧ i + 4 + 2 = i + 1 := by decide

theorem Ring5.isFive (h : Ring5 p) : IsFive (csq p) := by
  intro i
  obtain ⟨-, e2, e3, e4, e5, e6, -⟩ := idx5 i
  unfold csq
  rw [e5, e3, e6, e4]
  exact cos_relation (h.ne_zero _) (h.ne_zero _) (h.ne_zero _) (h.ne_zero _) (by have := h.orth (i + 1); rwa [e2] at this)
    (by have := h.orth (i + 2); rwa [e3] at this) (by have := h.orth (i + 3); rwa [e4] at this)

theorem Ring5.lt_one (h : Ring5 p) (i : Fin 5) : csq p i < 1 := by
  refine lt_of_le_of_ne (cosSq_le_one _ _) fun e => h.apart (i + 4) ?_
  rw [(idx5 i).2.2.2.2.2.2]
  unfold csq at e
  rw [cosSq_comm] at e
  exact parallel_of_cosSq (h.ne_zero _) (h.ne_zero _) e

/-- All five numbers are strictly between 0 and 1. -/
theorem Ring5.pos (h : Ring5 p) (i : Fin 5) : 0 < csq p i := by
  rw [h.isFive i]
  exact mul_pos (sub_pos.2 (h.lt_one _)) (sub_pos.2 (h.lt_one _))

/-- Every ring has edge frames. -/
theorem Ring5.exists_frames (h : Ring5 p) : ∃ g, EdgeFrames p g := by
  have : ∀ i, ∃ n : E, n ≠ 0 ∧ ⟪n, p i⟫_ℝ = 0 ∧ ⟪n, p (i + 1)⟫_ℝ = 0 := fun i =>
    OneCut.exists_perp2 (h.ne_zero i) fun r hr => by
      have h2 := h.orth i
      rw [hr, real_inner_smul_right] at h2
      rcases mul_eq_zero.1 h2 with h' | h'
      · rw [h', zero_smul] at hr; exact h.ne_zero _ hr
      · exact h.ne_zero i (inner_self_eq_zero.1 h')
  choose n n0 n1 n2 using this
  refine ⟨fun i => ![p i, p (i + 1), n i], fun i => ⟨fun j => ?_, fun j k hjk => ?_⟩, fun i => SameLine.refl _,
    fun i => SameLine.refl _⟩
  · fin_cases j
    exacts [h.ne_zero _, h.ne_zero _, n0 i]
  · have a := h.orth i
    have b := n1 i
    have c := n2 i
    fin_cases j <;> fin_cases k <;> first | exact absurd rfl hjk | assumption | (apply sym0; assumption)

/-! ### The two maps -/

theorem perm_cases : ∀ β : Equiv.Perm (Fin 3), β 1 = 0 → β 0 = 1 ∨ β 0 = 2 := by decide

theorem turnAt_eq (hg : EdgeFrames p g) {i : Fin 5} (h : β i 1 = 0) :
    turnAt g β i = lineAngle (p (i + 4)) (g i (β i 0)) := by
  have e := (idx5 i).1
  have a : SameLine (g (i + 4) 1) (g i (β i 1)) := by
    rw [h]
    have := hg.snd (i + 4)
    rw [e] at this
    exact this.symm.trans (hg.fst i)
  rw [lineAngle_line (hg.fst (i + 4))]
  exact (turning_eq (hg.isAxes (i + 4)) ((hg.isAxes i).comp (β i)) (by decide : (1 : Fin 3) ≠ 0) a).symm

/-- Map A costs `arccos √(csq p i)`. -/
theorem turnAt_A (hg : EdgeFrames p g) {i : Fin 5} (h : β i 1 = 0) (h' : β i 0 = 1) :
    turnAt g β i = arccos √(csq p i) := by
  rw [turnAt_eq hg h, h', lineAngle_comm, lineAngle_line (hg.snd i).symm, lineAngle_comm, lineAngle_eq]; rfl

/-- **Map B costs `arcsin √(csq p i)`.** -/
theorem turnAt_B (hg : EdgeFrames p g) {i : Fin 5} (h : β i 1 = 0) (h' : β i 0 = 2) (h0 : p (i + 4) ≠ 0) :
    turnAt g β i = arcsin √(csq p i) := by
  have s := (hg.isAxes i).sum_cosSq h0
  have o : cosSq (p (i + 4)) (g i 0) = 0 := by
    refine cosSq_eq_zero ?_
    have h1 := (hg.isAxes (i + 4)).orth 0 1 (by decide)
    have h2 := hg.snd (i + 4)
    rw [(idx5 i).1] at h2
    exact (hg.fst (i + 4)).symm.orth (sym0 ((h2.symm.trans (hg.fst i)).orth (sym0 h1)))
  have c : cosSq (p (i + 4)) (g i 1) = csq p i := by
    rw [cosSq_comm, cosSq_line (hg.snd i).symm, cosSq_comm]; rfl
  rw [Fin.sum_univ_three, o, c] at s
  rw [turnAt_eq hg h, h', lineAngle_eq, arcsin_eq_arccos (sqrt_nonneg _), sq_sqrt (show 0 ≤ csq p i from cosSq_nonneg _ _)]
  congr 2
  linarith

theorem short_A {x : ℝ} : arccos √x ≤ π / 4 ↔ 1 / 2 ≤ x := by
  rw [arccos_le_pi_div_four]
  constructor
  · intro h
    have h0 : 0 < √x := lt_of_lt_of_le (by positivity) h
    have := pow_le_pow_left₀ (by positivity) h 2
    rw [div_pow, sq_sqrt (by norm_num), sq_sqrt (sqrt_pos.1 h0).le] at this
    linarith
  · intro h
    apply le_sqrt_of_sq_le
    rw [div_pow, sq_sqrt (by norm_num)]; linarith

theorem short_B {x : ℝ} (h0 : 0 ≤ x) : arcsin √x ≤ π / 4 ↔ x ≤ 1 / 2 := by
  rw [arcsin_eq_arccos (sqrt_nonneg _), sq_sqrt h0, short_A]
  constructor <;> intro h <;> linarith

/-- The two maps: A exchanges the slots 0 and 1, B is `0 → 2 → 1 → 0`. -/
def mapAB : Bool → Equiv.Perm (Fin 3)
  | true => Equiv.swap 0 1
  | false => Equiv.swap 0 1 * Equiv.swap 0 2 

theorem eq_mapAB : ∀ β : Equiv.Perm (Fin 3), β 1 = 0 → β = mapAB (decide (β 0 = 1)) := by decide

instance (τ : Equiv.Perm (Fin 3)) : Decidable (MovesAll τ) := by unfold MovesAll; infer_instance

/-- No two A's at distance two: only the word BBBBB cycles the axes. -/
theorem word_cycles : ∀ a₀ a₁ a₂ a₃ a₄ : Bool, ¬(a₀ ∧ a₂) → ¬(a₁ ∧ a₃) → ¬(a₂ ∧ a₄) → ¬(a₃ ∧ a₀) → ¬(a₄ ∧ a₁) →
    (MovesAll (mapAB a₄ * mapAB a₃ * mapAB a₂ * mapAB a₁ * mapAB a₀) ↔
      a₀ = false ∧ a₁ = false ∧ a₂ = false ∧ a₃ = false ∧ a₄ = false) := by decide

/-- **When a choice of shortest turns cycles the three axes**: exactly if at each pivot the incoming neighbour goes to the
slot other than that of the outgoing neighbour. -/
theorem cycles_iff (hp : Ring5 p) (hg : EdgeFrames p g) (hβ : ShortChoice g β) : MovesAll (once β) ↔ ∀ i, β i 0 = 2 := by
  have key : ∀ i, decide (β i 0 = 1) = true → 1 / 2 ≤ csq p i := fun i h => by
    have := (hβ i).2
    rwa [turnAt_A hg (hβ i).1 (of_decide_eq_true h), short_A] at this
  have no : ∀ i, ¬(decide (β i 0 = 1) = true ∧ decide (β (i + 2) 0 = 1) = true) := fun i h => by
    linarith [hp.isFive.add_lt hp.pos hp.lt_one i, key _ h.1, key _ h.2]
  have w := word_cycles (decide (β 0 0 = 1)) (decide (β 1 0 = 1)) (decide (β 2 0 = 1)) (decide (β 3 0 = 1))
    (decide (β 4 0 = 1)) (no 0) (no 1) (no 2) (no 3) (no 4)
  simp only [← eq_mapAB _ (hβ _).1] at w
  have two : ∀ i, decide (β i 0 = 1) = false ↔ β i 0 = 2 := fun i => by
    rw [decide_eq_false_iff_not]
    rcases perm_cases _ (hβ i).1 with h | h <;> rw [h] <;> decide
  simp only [two] at w
  unfold once
  rw [w]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i <;> assumption
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩

/-- **Cycling is possible exactly if the five squared cosines are at most 1/2.** -/
theorem can_cycle_iff (hp : Ring5 p) (hg : EdgeFrames p g) :
    (∃ β, ShortChoice g β ∧ MovesAll (once β)) ↔ ∀ i, csq p i ≤ 1 / 2 := by
  constructor
  · rintro ⟨β, h1, h2⟩ i
    have := (h1 i).2
    rwa [turnAt_B hg (h1 i).1 ((cycles_iff hp hg h1).1 h2 i) (hp.ne_zero _), short_B (hp.pos i).le] at this
  · intro h
    have b : mapAB false 1 = 0 ∧ mapAB false 0 = 2 := by decide
    have hs : ShortChoice g fun _ => mapAB false := fun i => ⟨b.1, by
      rw [turnAt_B hg b.1 b.2 (hp.ne_zero _), short_B (hp.pos i).le]; exact h i⟩
    exact ⟨_, hs, (cycles_iff hp hg hs).2 fun i => b.2⟩

/-- **Cycling is forced exactly if all five are strictly smaller than 1/2.** -/
theorem must_cycle_iff (hp : Ring5 p) (hg : EdgeFrames p g) :
    (∀ β, ShortChoice g β → MovesAll (once β)) ↔ ∀ i, csq p i < 1 / 2 := by
  have b : mapAB false 1 = 0 ∧ mapAB false 0 = 2 ∧ mapAB true 1 = 0 ∧ mapAB true 0 = 1 := by decide
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨j, hj⟩ := hn
    have hs : ShortChoice g fun i => mapAB (decide (1 / 2 ≤ csq p i)) := by
      intro i
      by_cases k : 1 / 2 ≤ csq p i
      · have e : mapAB (decide (1 / 2 ≤ csq p i)) = mapAB true := by rw [decide_eq_true k]
        refine ⟨by simp only [e]; exact b.2.2.1, ?_⟩
        rw [turnAt_A (β := fun i => mapAB (decide (1 / 2 ≤ csq p i))) hg (by simp only [e]; exact b.2.2.1)
          (by simp only [e]; exact b.2.2.2), short_A]
        exact k
      · have e : mapAB (decide (1 / 2 ≤ csq p i)) = mapAB false := by rw [decide_eq_false k]
        refine ⟨by simp only [e]; exact b.1, ?_⟩
        rw [turnAt_B (β := fun i => mapAB (decide (1 / 2 ≤ csq p i))) hg (by simp only [e]; exact b.1)
          (by simp only [e]; exact b.2.1) (hp.ne_zero _), short_B (hp.pos i).le]
        push Not at k; exact k.le
    have h3 := (cycles_iff hp hg hs).1 (h _ hs) j
    simp only [decide_eq_true hj] at h3
    rw [b.2.2.2] at h3
    exact absurd h3 (by decide)
  · intro h β hβ
    refine (cycles_iff hp hg hβ).2 fun i => ?_
    rcases perm_cases _ (hβ i).1 with k | k
    · have := (hβ i).2
      rw [turnAt_A hg (hβ i).1 k, short_A] at this
      linarith [h i]
    · exact k

/-- **The sharp bounds.**  A choice of shortest turns that cycles the axes of a ring of five turns by at least
`120° + 2 arcsin (1/√3)` (190.52... degrees) and at most `5 arcsin ((√5 - 1)/2)` (190.86... degrees), and the loss
`2 - ∑ csq p i` is between 1/12 and `2 - 5 (3 - √5)/2` (0.0901...). -/
theorem five_bounds (hp : Ring5 p) (hg : EdgeFrames p g) (hβ : ShortChoice g β) (hm : MovesAll (once β)) :
    2 * π / 3 + 2 * arcsin (1 / √3) ≤ ∑ i, turnAt g β i ∧ ∑ i, turnAt g β i ≤ 5 * arcsin ((√5 - 1) / 2) ∧
    1 / 12 ≤ 2 - ∑ i, csq p i ∧ 2 - ∑ i, csq p i ≤ 2 - 5 * (3 - √5) / 2 := by
  have h2 := (can_cycle_iff hp hg).1 ⟨β, hβ, hm⟩
  have e : ∑ i, turnAt g β i = turnSum (csq p) := Finset.sum_congr rfl fun i _ =>
    turnAt_B hg (hβ i).1 ((cycles_iff hp hg hβ).1 hm i) (hp.ne_zero _)
  rw [e]
  exact ⟨le_turnSum hp.isFive h2, turnSum_le hp.isFive (hp.isFive.quarter h2) hp.lt_one, le_loss hp.isFive h2,
    (loss_le hp.isFive hp.pos hp.lt_one).1⟩

/-- The lower bound is more than 190 degrees. -/
theorem more_than_190 : 19 * π / 18 < 2 * π / 3 + 2 * arcsin (1 / √3) := by
  have hp := pi_pos
  have r3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have r0 : 0 < √3 := by positivity
  -- `cos 70° > 1/3`, from `cos 210° = 4 c³ - 3 c`
  have c : 1 / 3 < cos (7 * π / 18) := by
    have h := cos_three_mul (7 * π / 18)
    rw [show 3 * (7 * π / 18) = π / 6 + π by ring, cos_add_pi, cos_pi_div_six] at h
    by_contra hn
    push Not at hn
    have c0 : 0 ≤ cos (7 * π / 18) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have r : (1.7320 : ℝ) < √3 := lt_sqrt_of_sq_lt (by norm_num)
    nlinarith [mul_nonneg c0 (sub_nonneg.2 hn), mul_nonneg (mul_nonneg c0 c0) (sub_nonneg.2 hn)]
  have s : 1 / √3 ≤ 1 := by rw [div_le_one r0]; nlinarith
  have s0 : 0 < 1 / √3 := by positivity
  have h1 : cos (2 * arcsin (1 / √3)) = 1 / 3 := by
    rw [cos_two_mul', cos_sq', sin_arcsin (by linarith) s, div_pow, r3]; norm_num
  have h2 := arcsin_nonneg.2 s0.le
  have h3 := arcsin_le_pi_div_two (1 / √3)
  have : 7 * π / 18 < 2 * arcsin (1 / √3) := by
    by_contra hn
    push Not at hn
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hn
    linarith
  linarith

/-! ### Every solution comes from a ring -/

/-- **All data give real rings** (the converse in section 2). -/
theorem exists_ring {x : Fin 5 → ℝ} (h : IsFive x) (h0 : ∀ i, 0 < x i) (h1 : ∀ i, x i < 1) : ∃ p, Ring5 p ∧ csq p = x := by
  obtain ⟨a, ea⟩ : ∃ a, a = √(x 2) := ⟨_, rfl⟩
  obtain ⟨c, ec⟩ : ∃ c, c = √(1 - x 2) := ⟨_, rfl⟩
  obtain ⟨b, eb⟩ : ∃ b, b = √(x 3) := ⟨_, rfl⟩
  obtain ⟨d, ed⟩ : ∃ d, d = √(1 - x 3) := ⟨_, rfl⟩
  have a0 : 0 < a := ea ▸ sqrt_pos.2 (h0 2)
  have b0 : 0 < b := eb ▸ sqrt_pos.2 (h0 3)
  have c0 : 0 < c := ec ▸ sqrt_pos.2 (sub_pos.2 (h1 2))
  have d0 : 0 < d := ed ▸ sqrt_pos.2 (sub_pos.2 (h1 3))
  have a2 : a ^ 2 = x 2 := ea ▸ sq_sqrt (h0 2).le
  have b2 : b ^ 2 = x 3 := eb ▸ sq_sqrt (h0 3).le
  have c2 : c ^ 2 = 1 - x 2 := ec ▸ sq_sqrt (sub_pos.2 (h1 2)).le
  have d2 : d ^ 2 = 1 - x 3 := ed ▸ sq_sqrt (sub_pos.2 (h1 3)).le
  let p : Fin 5 → E := ![!₂[a * d, c * b, -(a * b)], !₂[0, a, c], !₂[1, 0, 0], !₂[0, 1, 0], !₂[b, 0, d]]
  have inn : ∀ u₀ u₁ u₂ v₀ v₁ v₂ : ℝ, ⟪(!₂[u₀, u₁, u₂] : E), !₂[v₀, v₁, v₂]⟫_ℝ = u₀ * v₀ + u₁ * v₁ + u₂ * v₂ := by
    intros; simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  have co : ∀ (u₀ u₁ u₂ v₀ v₁ v₂ r : ℝ), (!₂[u₀, u₁, u₂] : E) = r • !₂[v₀, v₁, v₂] → u₀ = r * v₀ ∧ u₁ = r * v₁ ∧ u₂ = r * v₂ := by
    intro u₀ u₁ u₂ v₀ v₁ v₂ r h
    exact ⟨by simpa using congrArg (fun z : E => z 0) h, by simpa using congrArg (fun z : E => z 1) h,
      by simpa using congrArg (fun z : E => z 2) h⟩
  have nz : ∀ u₀ u₁ u₂ : ℝ, (u₀ ≠ 0 ∨ u₁ ≠ 0 ∨ u₂ ≠ 0) → (!₂[u₀, u₁, u₂] : E) ≠ 0 := by
    intro u₀ u₁ u₂ h e
    obtain ⟨h1, h2, h3⟩ := co u₀ u₁ u₂ 0 0 0 0 (by rw [e, zero_smul])
    simp at h1 h2 h3
    rcases h with h | h | h <;> contradiction
  have hp : Ring5 p := by
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · exact nz _ _ _ (Or.inl (by positivity))
      · exact nz _ _ _ (Or.inr (Or.inl a0.ne'))
      · exact nz _ _ _ (Or.inl one_ne_zero)
      · exact nz _ _ _ (Or.inr (Or.inl one_ne_zero))
      · exact nz _ _ _ (Or.inl b0.ne')
    · fin_cases i
      · exact (inn _ _ _ _ _ _).trans (by ring)
      · exact (inn _ _ _ _ _ _).trans (by ring)
      · exact (inn _ _ _ _ _ _).trans (by ring)
      · exact (inn _ _ _ _ _ _).trans (by ring)
      · exact (inn _ _ _ _ _ _).trans (by ring)
    · rintro ⟨r, hr⟩
      fin_cases i
      · obtain ⟨h1, h2, -⟩ := co _ _ _ _ _ _ _ hr
        have : r = 0 := by rcases mul_eq_zero.1 h2.symm with h | h; exacts [h, absurd h (by positivity)]
        rw [this, zero_mul] at h1; exact one_ne_zero h1
      · obtain ⟨-, h1, h2⟩ := co _ _ _ _ _ _ _ hr
        have : r = 0 := by rcases mul_eq_zero.1 h2.symm with h | h; exacts [h, absurd h (by positivity)]
        rw [this, zero_mul] at h1; exact one_ne_zero h1
      · obtain ⟨-, -, h2⟩ := co _ _ _ _ _ _ _ hr
        rw [mul_zero] at h2; exact d0.ne' h2
      · obtain ⟨h1, -, -⟩ := co _ _ _ _ _ _ _ hr
        rw [mul_zero] at h1; exact (mul_pos a0 d0).ne' h1
      · obtain ⟨h1, h2, -⟩ := co _ _ _ _ _ _ _ hr
        rw [mul_zero] at h2; exact a0.ne' h2
  refine ⟨p, hp, ?_⟩
  have s2 : csq p 2 = x 2 := by
    show cosSq (!₂[0, a, c] : E) !₂[0, 1, 0] = x 2
    unfold cosSq
    rw [inn, inn, inn, ← a2, show 0 * 0 + a * a + c * c = 1 by nlinarith]; ring
  have s3 : csq p 3 = x 3 := by
    show cosSq (!₂[1, 0, 0] : E) !₂[b, 0, d] = x 3
    unfold cosSq
    rw [inn, inn, inn, ← b2, show b * b + 0 * 0 + d * d = 1 by nlinarith]; ring
  have s0 : csq p 0 = x 0 := by rw [hp.isFive.eqs.1, h.eqs.1, s2, s3]
  rw [hp.isFive.eq_five hp.lt_one, h.eq_five h1, s0, s2]

end HalfTurn
