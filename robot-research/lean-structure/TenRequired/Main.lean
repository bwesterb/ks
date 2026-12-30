import TenRequired.Count
import TenRequired.Select
import SharedWinner.Main

/-! # At most ten required bases always have a colouring -/

namespace TenRequired

open Real Classical MeasureTheory WeightedWinners
open TriangleRules
open Mates (at')
open TakeOver (share)
open scoped InnerProductSpace LinearAlgebra.Projectivization

/-! ### Lines -/

lemma share_smul (p v : E) {r : ℝ} (hr : r ≠ 0) : share p (r • v) = share p v := by
  unfold share
  rw [real_inner_smul_right, norm_smul, mul_pow, mul_pow, norm_eq_abs, sq_abs, mul_div_mul_left _ _ (pow_ne_zero 2 hr)]

lemma share_unit {p v : E} (hv : ‖v‖ = 1) : share p v = ⟪p, v⟫_ℝ ^ 2 := by unfold share; rw [hv]; norm_num

lemma rep_mk {v : E} (hv : v ≠ 0) : ∃ r : ℝ, r ≠ 0 ∧ (Projectivization.mk ℝ v hv).rep = r • v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  exact ⟨a, a.ne_zero, ha.symm⟩

lemma mk_eq_of_sq {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : ⟪u, v⟫_ℝ ^ 2 = 1) :
    Projectivization.mk ℝ u hu0 = Projectivization.mk ℝ v hv0 := by
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨⟪u, v⟫_ℝ, ?_⟩
  have : ‖⟪u, v⟫_ℝ • v - u‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, mul_pow, hu, hv, real_inner_smul_left, real_inner_comm u v, norm_eq_abs, sq_abs]
    linear_combination -h
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-! ### The event of a ray in a base -/

section list
variable {n : ℕ} {b : Fin n → Fin 3 → E} (hb : ∀ i, Orthonormal ℝ (b i))

/-- The marks at the ray `k` of the base `i`. -/
abbrev Mk (b : Fin n → Fin 3 → E) (i : Fin n) (k : Fin 3) :=
  {z : Fin n × Fin 3 // Con (b i) (b z.1) ∧ ⟪b i k, b z.1 z.2⟫_ℝ = 0}

noncomputable def th (b : Fin n → Fin 3 → E) (i : Fin n) (k : Fin 3) (z : Mk b i k) : ℝ :=
  if Sup (b i) (b z.1.1) k 0 z.1.2 then ang (b i) (b z.1.1) k 0 z.1.2 else π / 2 + ang (b i) (b z.1.1) k 1 z.1.2

/-- The directions at which the ray `k` of the base `i` is its strongest ray and some mark is stronger. -/
def Lost (b : Fin n → Fin 3 → E) (i : Fin n) (k : Fin 3) : Set E :=
  WLoss (b i k) (b i (k + 1)) (b i (k + 2)) (fun _ : Fin 1 => 0) (th b i k) fun _ => 1

include hb

lemma frame (i : Fin n) (k : Fin 3) : Polygon.Frame (b i k) (b i (k + 1)) (b i (k + 2)) :=
  ⟨(hb i).1 _, (hb i).1 _, (hb i).1 _, (hb i).2 (ne1 k).symm, (hb i).2 (ne2 k).symm, (hb i).2 (ne12 k)⟩

lemma lost_le (i : Fin n) (k : Fin 3) :
    PatternRule.dir.real (Lost b i k) ≤ qcost (marks b (i, k, 0)) + qcost (marks b (i, k, 1)) := by
  refine lost (frame hb i k) _ _ _ (fun x hx => marks_range hb hx) (fun x hx => marks_range hb hx) fun z => ?_
  unfold th
  split
  · next h => exact Or.inl (mem_marks.2 ⟨z.1, h, rfl⟩)
  · next h =>
    exact Or.inr ⟨_, mem_marks.2 ⟨z.1, (sup_cases (hb _) (hb _) z.2.1 z.2.2).resolve_left h, rfl⟩, rfl⟩

lemma mark_inner (p : E) (i : Fin n) (k : Fin 3) (z : Mk b i k) :
    ⟪p, at' (b i (k + 1)) (b i (k + 2)) (th b i k z)⟫_ℝ ^ 2 = ⟪p, b z.1.1 z.1.2⟫_ℝ ^ 2 := by
  unfold th
  split
  · next h =>
    obtain ⟨-, -, r, hr, e⟩ := mark_vec (hb _) (hb _) h
    rw [e]
    rw [real_inner_smul_right, mul_pow, hr, one_mul]; rfl
  · next h =>
    have h := (sup_cases (hb _) (hb _) z.2.1 z.2.2).resolve_left h
    obtain ⟨-, -, r, hr, e⟩ := mark_vec (hb _) (hb _) h
    rw [e]
    rw [real_inner_smul_right, mul_pow, hr, one_mul]
    have : at' (b i (k + 1)) (b i (k + 2)) (π / 2 + ang (b i) (b z.1.1) k 1 z.1.2) =
        cos (ang (b i) (b z.1.1) k 1 z.1.2) • e₁ (b i) k 1 + sin (ang (b i) (b z.1.1) k 1 z.1.2) • e₂ (b i) k 1 := by
      unfold at' e₁ e₂
      rw [cos_add, sin_add, cos_pi_div_two, sin_pi_div_two]
      simp only [one_ne_zero, ite_false]
      module
    rw [this]

lemma nz (i : Fin n) (k : Fin 3) : b i k ≠ 0 := (hb i).ne_zero k

/-- The line of a ray. -/
noncomputable def ln (i : Fin n) (k : Fin 3) : ℙ ℝ E := Projectivization.mk ℝ (b i k) (nz hb i k)

/-- **Selection.**  At a direction without ties that lies in no `Lost b i k`, the takeover rule gives a colouring. -/
lemma select_point (p : E)
    (tie : ∀ a a' : Fin n × Fin 3, ⟪b a.1 a.2, b a'.1 a'.2⟫_ℝ = 0 → share p (b a.1 a.2) ≠ share p (b a'.1 a'.2))
    (no : ∀ i k, p ∉ Lost b i k) : ∃ D : Finset (ℙ ℝ E), (∀ x ∈ D, ∀ y ∈ D, ¬⟪x.rep, y.rep⟫_ℝ = 0) ∧
      ∀ i, ∃ k, ln hb i k ∈ D := by
  have sh : ∀ i k, share p (ln hb i k).rep = share p (b i k) := by
    intro i k
    obtain ⟨r, hr, e⟩ := rep_mk (nz hb i k)
    unfold ln; rw [e, share_smul _ _ hr]
  have orth : ∀ i k j q, ⟪(ln hb i k).rep, (ln hb j q).rep⟫_ℝ = 0 ↔ ⟪b i k, b j q⟫_ℝ = 0 := by
    intro i k j q
    obtain ⟨r, hr, e⟩ := rep_mk (nz hb i k)
    obtain ⟨r', hr', e'⟩ := rep_mk (nz hb j q)
    unfold ln; rw [e, e', real_inner_smul_left, real_inner_smul_right]
    simp [hr, hr']
  let T : Fin n → Finset (ℙ ℝ E) := fun i => Finset.univ.image (ln hb i)
  have mT : ∀ i x, x ∈ T i ↔ ∃ k, ln hb i k = x := fun i x => by simp [T]
  obtain ⟨D, h1, h2⟩ := takeover (fun x y : ℙ ℝ E => ⟪x.rep, y.rep⟫_ℝ = 0)
    (fun x h => x.rep_nonzero (inner_self_eq_zero.1 h)) (fun x y h => by rw [real_inner_comm]; exact h)
    (fun x => share p x.rep) T
    (fun i j x hx y hy h => by
      obtain ⟨k, rfl⟩ := (mT i x).1 hx
      obtain ⟨q, rfl⟩ := (mT j y).1 hy
      simp only [sh]; exact tie (i, k) (j, q) ((orth i k j q).1 h))
    (fun i j x y hx mx hxy lt hy => by
      by_contra nx
      obtain ⟨k, rfl⟩ := (mT i x).1 hx
      obtain ⟨q, rfl⟩ := (mT j y).1 hy
      have h0 := (orth i k j q).1 hxy
      have mx : ∀ k', share p (b i k') ≤ share p (b i k) := fun k' => by
        have := mx (ln hb i k') ((mT i _).2 ⟨k', rfl⟩)
        rwa [sh, sh] at this
      rw [sh, sh] at lt
      -- the mark is on no ray of the base `i`
      have ny : ∀ k', ⟪b i k', b j q⟫_ℝ ^ 2 ≠ 1 := by
        intro k' h
        have e : ln hb i k' = ln hb j q := mk_eq_of_sq ((hb i).1 _) ((hb j).1 _) _ _ h
        have := mx k'
        rw [← sh i k', e, sh] at this; linarith
      have dj : Disj (b i) (b j) := by
        intro k' q' h
        by_cases e : k' = k
        · subst e
          exact nx ((mT j _).2 ⟨q', (mk_eq_of_sq ((hb i).1 _) ((hb j).1 _) _ _ h).symm⟩)
        · have qq : q ≠ q' := fun e => ny k' (e ▸ h)
          have z : ⟪b i k', b j q⟫_ℝ = 0 := by
            have s := sum_norm (hb j) ((hb i).1 k') q'
            simp only [real_inner_comm (b i k')] at s
            rcases others qq with rfl | rfl
            · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by nlinarith [sq_nonneg ⟪b i k', b j (q' + 1)⟫_ℝ, sq_nonneg ⟪b i k', b j (q' + 2)⟫_ℝ])
            · exact pow_eq_zero_iff (two_ne_zero) |>.1 (by nlinarith [sq_nonneg ⟪b i k', b j (q' + 1)⟫_ℝ, sq_nonneg ⟪b i k', b j (q' + 2)⟫_ℝ])
          obtain ⟨r, r1, r2⟩ : ∃ r : Fin 3, k ≠ r ∧ k' ≠ r := by
            clear * - e; revert k k'; decide
          exact ny r (on_third (hb i) ((hb j).1 q) r1 r2 (Ne.symm e) h0 z)
      -- so the direction is lost
      refine no i k ⟨⟨0, ?_, ?_⟩, ⟨(j, q), ⟨dj, k, q, h0⟩, h0⟩, ?_⟩
      · have t := tie (i, k + 1) (i, k) ((hb i).2 (ne1 k))
        have := lt_of_le_of_ne (mx (k + 1)) t
        rw [share_unit ((hb i).1 _), share_unit ((hb i).1 _)] at this
        simpa [at'] using this
      · have t := tie (i, k + 2) (i, k) ((hb i).2 (ne2 k))
        have := lt_of_le_of_ne (mx (k + 2)) t
        rw [share_unit ((hb i).1 _), share_unit ((hb i).1 _)] at this
        simpa [at'] using this
      · rw [mark_inner hb, one_pow, one_mul]
        rwa [share_unit ((hb i).1 _), share_unit ((hb j).1 _)] at lt)
  refine ⟨D, h1, fun i => ?_⟩
  obtain ⟨x, hx, hD⟩ := h2 i ⟨ln hb i 0, (mT i _).2 ⟨0, rfl⟩⟩
  obtain ⟨k, rfl⟩ := (mT i x).1 hx
  exact ⟨k, hD⟩

lemma ties_ae : ∀ᵐ p ∂PatternRule.dir, ∀ a a' : Fin n × Fin 3, ⟪b a.1 a.2, b a'.1 a'.2⟫_ℝ = 0 →
    share p (b a.1 a.2) ≠ share p (b a'.1 a'.2) := by
  suffices h : ∀ᵐ p ∂(volume : Measure E), ∀ a a' : Fin n × Fin 3, ⟪b a.1 a.2, b a'.1 a'.2⟫_ℝ = 0 →
      share p (b a.1 a.2) ≠ share p (b a'.1 a'.2) from TakeOver.dir_ac.ae_le h
  rw [ae_all_iff]; intro a
  rw [ae_all_iff]; intro a'
  by_cases h : ⟪b a.1 a.2, b a'.1 a'.2⟫_ℝ = 0
  · have := ties_null_w (nz hb a.1 a.2) (nz hb a'.1 a'.2) h one_pos one_pos
    rw [ae_iff]
    simpa [h] using this
  · simp [h]

/-- The theorem for orthonormal bases. -/
theorem ten_orthonormal (hn : n ≤ 10) : ∃ D : Finset (ℙ ℝ E), (∀ x ∈ D, ∀ y ∈ D, ¬⟪x.rep, y.rep⟫_ℝ = 0) ∧
    ∀ i, ∃ k, ln hb i k ∈ D := by
  by_contra hc
  have h : ∀ᵐ p ∂PatternRule.dir, p ∈ ⋃ a ∈ (Finset.univ : Finset (Fin n × Fin 3)), Lost b a.1 a.2 := by
    filter_upwards [ties_ae hb] with p hp
    by_contra hp'
    refine hc (select_point hb p hp fun i k hik => hp' ?_)
    simp only [Set.mem_iUnion]
    exact ⟨(i, k), Finset.mem_univ _, hik⟩
  have e : PatternRule.dir.real (⋃ a ∈ (Finset.univ : Finset (Fin n × Fin 3)), Lost b a.1 a.2) = 1 :=
    (measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ
  have s := e.symm.le.trans (measureReal_biUnion_finset_le _ _)
  have t := total hb hn
  have : ∑ t : Qu n, qcost (marks b t) = ∑ a : Fin n × Fin 3, (qcost (marks b (a.1, a.2, 0)) + qcost (marks b (a.1, a.2, 1))) := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  rw [this] at t
  exact absurd (s.trans (Finset.sum_le_sum fun a _ => lost_le hb a.1 a.2)) (not_le.2 t)

end list

/-! ### The theorems -/

/-- **math-model 036: at most ten required bases always have a colouring.** -/
theorem ten : TenTheorem := by
  intro n hn b hb
  let b' : Fin n → Fin 3 → E := fun i k => (‖b i k‖)⁻¹ • b i k
  have r0 : ∀ i k, (‖b i k‖)⁻¹ ≠ 0 := fun i k => inv_ne_zero (norm_ne_zero_iff.2 ((hb i).ne_zero k))
  have hb' : ∀ i, Orthonormal ℝ (b' i) := fun i =>
    ⟨fun k => by
      simp only [b']; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 ((hb i).ne_zero k))],
      fun k l h => by simp only [b']; rw [real_inner_smul_left, real_inner_smul_right, (hb i).orth k l h]; ring⟩
  obtain ⟨D, h1, h2⟩ := ten_orthonormal hb' hn
  let c : E → Prop := fun v => ∃ h : v ≠ 0, Projectivization.mk ℝ v h ∈ D
  have hc : IsColouring c := by
    constructor
    · intro r v hr
      have e : ∀ (h : r • v ≠ 0) (h' : v ≠ 0), Projectivization.mk ℝ (r • v) h = Projectivization.mk ℝ v h' := by
        intro h h'; rw [Projectivization.mk_eq_mk_iff']; exact ⟨r, rfl⟩
      constructor
      · rintro ⟨h, hD⟩
        have h' : v ≠ 0 := fun e => h (by rw [e, smul_zero])
        exact ⟨h', by rwa [← e h h']⟩
      · rintro ⟨h', hD⟩
        exact ⟨smul_ne_zero hr h', by rwa [e _ h']⟩
    · rintro u v hu hv huv ⟨⟨_, hDu⟩, ⟨_, hDv⟩⟩
      refine h1 _ hDu _ hDv ?_
      obtain ⟨r, -, e⟩ := rep_mk hu
      obtain ⟨r', -, e'⟩ := rep_mk hv
      rw [e, e', real_inner_smul_left, real_inner_smul_right, huv]; ring
  refine ⟨c, hc, fun i => ?_⟩
  obtain ⟨k, hk⟩ := h2 i
  have ck : c (b i k) := (hc.line _ _ (r0 i k)).1 ⟨nz hb' i k, hk⟩
  refine ⟨k, ck, fun l cl => ?_⟩
  by_contra ne
  exact hc.orth _ _ ((hb i).ne_zero l) ((hb i).ne_zero k) ((hb i).orth l k ne) ⟨cl, ck⟩

theorem ten_graph.{u} : TenGraph.{u} := by
  intro V G x T hx ho hT hc unc
  let f : ∀ t : T, Fin 3 → V := fun t k => ((t.1.equivFin.symm (Fin.cast (hT t.1 t.2).card_eq.symm k)) : V)
  have f1 : ∀ t k, f t k ∈ t.1 := fun t k => Finset.coe_mem _
  have f2 : ∀ t, Function.Injective (f t) := fun t k l h => by
    have := t.1.equivFin.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  let e := T.equivFin
  obtain ⟨c, h1, h2⟩ := ten T.card hc (fun i k => x (f (e.symm i) k)) fun i =>
    ⟨fun k => hx _, fun k l h => ho _ _
      ((hT _ (e.symm i).2).isClique (f1 _ k) (f1 _ l) fun e' => h (f2 _ e'))⟩
  obtain ⟨t, ht, no⟩ := unc {v | c (x v)} fun v hv w hw h =>
    h1.orth _ _ (hx v) (hx w) (ho v w h) ⟨hv, hw⟩
  obtain ⟨k, hk, -⟩ := h2 (e ⟨t, ht⟩)
  simp only [Equiv.symm_apply_apply] at hk
  exact no _ (f1 ⟨t, ht⟩ k) hk

theorem eleven_required.{u} : ElevenRequired.{u} := fun G x T hx ho hT unc => by
  by_contra h; exact ten_graph G x T hx ho hT (by omega) unc

theorem eleven_bases : ElevenBases := fun x h =>
  eleven_required (orthGraph x) x _ h.ne_zero (fun _ _ e => e.2) (fun _ ht => SimpleGraph.mem_cliqueFinset_iff.1 ht) h.uncol

end TenRequired
