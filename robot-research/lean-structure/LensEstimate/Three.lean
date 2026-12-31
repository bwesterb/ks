import LensEstimate.Errors
import ExceptionalTurn.Pay

/-!
# Inequality (3) of 057z
-/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace LensEstimate

open Turns hiding mates
open PatternRule (dir)
open TwoAverages (partners marks numContacts NoChoice Con)
open ExceptionalTurn (Wb)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-- `m_a + m_b + m_c = d(A)`. -/
theorem degree (hx : BowTies.IsRays x) (hT : Bases x T) {A : Finset V} (hA : A ∈ T) :
    ∑ v ∈ A, (partners x T A v).card = (T.filter fun B => Con x A B).card := by
  unfold partners
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B hB => ?_
  by_cases c : Con x A B
  · obtain ⟨d, a, ha, b, hb, e⟩ := id c
    rw [ite_eq_left c, Finset.sum_eq_single a]
    · exact ite_eq_left ⟨d, b, hb, e⟩
    · intro a' ha' ne
      exact ite_eq_right fun ⟨_, b', hb', e'⟩ => ne (TwoAverages.unique_angle hx hT hA hB d ha' ha hb' hb e' e).1
    · intro h; exact absurd ha h
  · rw [ite_eq_right c]
    exact Finset.sum_eq_zero fun a ha => ite_eq_right fun ⟨d, b, hb, e⟩ => c ⟨d, a, ha, b, hb, e⟩

/-- With disjoint bases every other base is in contact with `A` or missing. -/
theorem miss_degree (hx : BowTies.IsRays x) (hT : Bases x T) (hd : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) {A : Finset V} (hA : A ∈ T) :
    missAt x T A + ∑ v ∈ A, (partners x T A v).card + 1 = T.card := by
  rw [degree hx hT hA]
  have e : (T.erase A) = (T.filter fun B => (A, B) ∈ MM x T) ∪ T.filter fun B => Con x A B := by
    ext B
    rw [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_filter, mem_MM]
    constructor
    · rintro ⟨ne, hB⟩
      have d := hd A hA B hB ne.symm
      by_cases h : ∀ b ∈ A, ∀ c ∈ B, ⟪x b, x c⟫_ℝ ≠ 0
      · exact Or.inl ⟨hB, ⟨hA, hB, ne.symm⟩, d, h⟩
      · push Not at h
        obtain ⟨v, hv, y, hy, h0⟩ := h
        exact Or.inr ⟨hB, d, v, hv, y, hy, fun e => Finset.disjoint_left.1 d hv (e ▸ hy), h0⟩
    · rintro (⟨hB, h, -⟩ | ⟨hB, c⟩)
      · exact ⟨h.2.2.symm, hB⟩
      · exact ⟨c.ne.symm, hB⟩
  have dj : Disjoint (T.filter fun B => (A, B) ∈ MM x T) (T.filter fun B => Con x A B) := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    obtain ⟨-, v, hv, y, hy, h⟩ := (Finset.mem_filter.1 h2).2
    exact (mem_MM.1 (Finset.mem_filter.1 h1).2).2.2 v hv y hy h.2
  have := Finset.card_erase_add_one hA
  rw [e, Finset.card_union_of_disjoint dj] at this
  exact this

/-- The three rays of one base: `10 - d(A) ≤ (6 - m)₊ + (2 - m')₊ + (2 - m'')₊`. -/
lemma three_rays {l F G : ℝ} (l0 : 0 ≤ l) (hF : 2 * l * F ≤ G) (m e : Fin 3 → ℝ) {u : ℝ} (hu : u + ∑ i, m i = 10) (e0 : ∀ i, 0 ≤ e i)
    (eF : ∀ i, e i ≤ F) : l * (u * ∑ i, e i) ≤ ∑ i, (l * max 0 (6 - m i) * e i + G * max 0 (2 - m i)) := by
  have key : ∀ i j k : Fin 3, m i + m j + m k = ∑ i, m i → l * (u * e i) ≤ l * (max 0 (6 - m i) * e i) + l * F * max 0 (2 - m j) + l * F * max 0 (2 - m k) := by
    intro i j k h
    have h1 : u ≤ max 0 (6 - m i) + max 0 (2 - m j) + max 0 (2 - m k) := by
      have := le_max_right 0 (6 - m i); have := le_max_right 0 (2 - m j); have := le_max_right 0 (2 - m k); linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (e0 i)
    have h3 := mul_le_mul_of_nonneg_left (eF i) (le_max_left 0 (2 - m j))
    have h4 := mul_le_mul_of_nonneg_left (eF i) (le_max_left 0 (2 - m k))
    have : u * e i ≤ max 0 (6 - m i) * e i + F * max 0 (2 - m j) + F * max 0 (2 - m k) := by linarith
    have := mul_le_mul_of_nonneg_left this l0
    linarith
  have k0 := key 0 1 2 (by rw [Fin.sum_univ_three])
  have k1 := key 1 0 2 (by rw [Fin.sum_univ_three]; ring)
  have k2 := key 2 0 1 (by rw [Fin.sum_univ_three]; ring)
  have g : ∀ i, 2 * l * F * max 0 (2 - m i) ≤ G * max 0 (2 - m i) := fun i => mul_le_mul_of_nonneg_right hF (le_max_left _ _)
  have g0 := g 0; have g1 := g 1; have g2 := g 2
  simp only [Fin.sum_univ_three]
  linarith

lemma sum_list {A : Finset V} {b : Fin 3 → V} (hb : Lists x A b) (f : V → ℝ) : ∑ v ∈ A, f v = ∑ i, f (b i) := by
  have e : A = Finset.univ.image b := by ext v; rw [hb.mem]; simp
  rw [e, Finset.sum_image fun _ _ _ _ h => hb.inj h]

/-- `sin ρ = 13/80`: `2 · 85 μ · 4 (1 - cos ρ)/3 ≤ 1510`. -/
lemma cap_cost : 2 * (85 * 498) * (4 * (1 - √(1 - (13 / 80 : ℝ) ^ 2)) / 3) ≤ 1510 := by
  have : (9867 / 10000 : ℝ) ≤ √(1 - (13 / 80 : ℝ) ^ 2) := by rw [Real.le_sqrt' (by norm_num)]; norm_num
  linarith

/-- (1) for two bases of rays. -/
theorem lens_bases (h0 : ∀ v, x v ≠ 0) (hT : Bases x T) {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) :
    max 0 (2 - (21 / 4 - TurnsHarmonic.Jp x A B)) ≤ 85 * dir.real (KA (13 / 80) x A ∩ KA (13 / 80) x B) := by
  obtain ⟨b, hb⟩ := exists_list (hT A hA)
  obtain ⟨d, hd⟩ := exists_list (hT B hB)
  have := lens _ _ (on_list h0 hb) (on_list h0 hd)
  rw [KA_list hb, KA_list hd, TurnsHarmonic.Jp_trans hb hd]
  exact this

theorem noChoice (hT : Bases x T) (hd : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B) (unc : GraphUncolourable (orthGraph x) T) :
    NoChoice (orthGraph x) T := by
  intro f hf
  by_contra h
  push Not at h
  obtain ⟨B, hB, h2⟩ := unc (Set.range f) (by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ hadj
    by_cases e : A = B
    · subst e; exact (orthGraph x).loopless.irrefl _ hadj
    · exact h A B (hd A.1 A.2 B.1 B.2 fun e' => e (Subtype.ext e')) hadj)
  exact h2 _ (hf ⟨B, hB⟩) ⟨_, rfl⟩

/-- **Inequality (3).** -/
theorem inequality_three : InequalityThree := by
  intro V x T h unc
  obtain ⟨hx, hT, h11, hd, -⟩ := h
  have h0 := hx.ne_zero
  have c := charge hx hT (noChoice hT hd unc) (13 / 80) (M := 10 ^ 6) (l := 85 * 498) (by norm_num) (by rw [h11]; norm_num)
  have lens2 : ∑ q ∈ MM x T, max 0 (2 - (21 / 4 - TurnsHarmonic.Jp x q.1 q.2)) ≤
      85 * ∑ q ∈ MM x T, dir.real (KA (13 / 80) x q.1 ∩ KA (13 / 80) x q.2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun q hq => by have := (mem_MM.1 hq).1; exact lens_bases h0 hT this.1 this.2.1
  have each : ∀ A ∈ T, 85 * 498 * (missAt x T A * eA (13 / 80) x T A) ≤
      ∑ v ∈ A, (85 * 498 * max 0 (6 - ((partners x T A v).card : ℝ)) * dir.real (Ev (13 / 80) x T A v) +
        1510 * max 0 (2 - ((partners x T A v).card : ℝ))) := by
    intro A hA
    obtain ⟨b, hb⟩ := exists_list (hT A hA)
    have dg := miss_degree hx hT hd hA
    rw [h11] at dg
    have dg' : (missAt x T A : ℝ) + ∑ v ∈ A, ((partners x T A v).card : ℝ) = 10 := by
      have : (missAt x T A : ℝ) + ∑ v ∈ A, ((partners x T A v).card : ℝ) + 1 = 11 := by exact_mod_cast dg
      linarith
    unfold eA
    rw [sum_list hb] at dg' ⊢
    rw [sum_list hb]
    exact three_rays (by norm_num) cap_cost _ _ dg' (fun i => measureReal_nonneg)
      fun i => Ev_le h0 (hT A hA) (by norm_num) (by norm_num) ((hb.mem _).2 ⟨i, rfl⟩)
  have tot := Finset.sum_le_sum each
  rw [← Finset.mul_sum] at tot
  have e : ∑ A ∈ T, ∑ v ∈ A, cost x T A v = 10 ^ 6 * ∑ A ∈ T, ∑ v ∈ A, dir.real (Wb x T A v) +
      ∑ A ∈ T, ∑ v ∈ A, (85 * 498 * max 0 (6 - ((partners x T A v).card : ℝ)) * dir.real (Ev (13 / 80) x T A v) +
        1510 * max 0 (2 - ((partners x T A v).card : ℝ))) := by
    unfold cost
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  change _ ≤ _ - 498 * ((∑ q ∈ MM x T, max 0 (2 - (21 / 4 - TurnsHarmonic.Jp x q.1 q.2))) / 2)
  linarith

end LensEstimate
