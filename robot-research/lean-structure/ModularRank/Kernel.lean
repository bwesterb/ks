import ModularRank.Normals
import ModularRank.Density

/-!
# Independent rows: `t ≤ n - 5` (057zzav, section 2)

`card_add_five`: five quadratic functions of the rays (traceless symmetric matrices, in the axes of one base) are orthogonal to all rows.
-/

open scoped InnerProductSpace
open TriangleRules Finset
open SevenAndThree (third)

namespace ModularRank

open EvenBases

variable {V : Type} [DecidableEq V] {x : V → E} {T : Finset (Finset V)}

/-- Parseval over a base, polarised. -/
theorem sum_base' (h : Unit x T) {t : Finset V} (ht : t ∈ T) (w w' : E) : ∑ v ∈ t, ⟪w, x v⟫_ℝ * ⟪x v, w'⟫_ℝ = ⟪w, w'⟫_ℝ := by
  obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := SimpleGraph.is3Clique_iff.1 (h.base t ht)
  have F : IsFrame (x a) (x b) (x c) := ⟨h.one a, h.one b, h.one c, ab.2, ac.2, bc.2⟩
  rw [sum_insert (by simp [ab.1, ac.1]), sum_insert (by simp [bc.1]), sum_singleton, F.inner w w', real_inner_comm w' (x a), real_inner_comm w' (x b), real_inner_comm w' (x c)]
  ring

/-- A traceless quadratic function in the axes `a`, `b`, `c`. -/
noncomputable def quad (a b c : E) (d : Fin 5 → ℝ) (v : E) : ℝ :=
  d 0 * (⟪a, v⟫_ℝ * ⟪v, a⟫_ℝ - ⟪c, v⟫_ℝ * ⟪v, c⟫_ℝ) + d 1 * (⟪b, v⟫_ℝ * ⟪v, b⟫_ℝ - ⟪c, v⟫_ℝ * ⟪v, c⟫_ℝ) + d 2 * (⟪a, v⟫_ℝ * ⟪v, b⟫_ℝ) + d 3 * (⟪a, v⟫_ℝ * ⟪v, c⟫_ℝ) + d 4 * (⟪b, v⟫_ℝ * ⟪v, c⟫_ℝ)

theorem quad_base (h : Unit x T) {t : Finset V} (ht : t ∈ T) {a b c : E} (F : IsFrame a b c) (d : Fin 5 → ℝ) : ∑ v ∈ t, quad a b c d (x v) = 0 := by
  simp only [quad, sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_base' h ht]
  rw [self_one F.1, self_one F.2.1, self_one F.2.2.1, F.2.2.2.1, F.2.2.2.2.1, F.2.2.2.2.2]; ring

/-- **At most `n - 5` independent rows.** -/
theorem card_add_five (h : Unit x T) (lo : ∀ v ∈ used T, 2 ≤ mult T v) (ne : T.Nonempty) (ind : Indep ℝ T) : T.card + 5 ≤ (used T).card := by
  obtain ⟨t, ht⟩ := ne
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := SimpleGraph.is3Clique_iff.1 (h.base t ht)
  have F : IsFrame (x a) (x b) (x c) := ⟨h.one a, h.one b, h.one c, ab.2, ac.2, bc.2⟩
  have hat : a ∈ t := by simp [e]
  have hbt : b ∈ t := by simp [e]
  have hct : c ∈ t := by simp [e]
  have ua : ∀ {v}, v ∈ t → v ∈ used T := fun k => mem_used.2 ⟨t, ht, k⟩
  -- another base through an axis has a ray off the other two axes
  have off : ∀ {p q r}, p ∈ t → q ∈ t → r ∈ t → p ≠ q → p ≠ r → ∃ z ∈ used T, ⟪x p, x z⟫_ℝ = 0 ∧ ⟪x q, x z⟫_ℝ ≠ 0 ∧ ⟪x r, x z⟫_ℝ ≠ 0 := fun {p q r} hp hq hr pq pr => by
    obtain ⟨s, hs, ps, qs⟩ := further h (mate_of ht hq hp pq) (lo p (ua hp))
    obtain ⟨w, w', hw, hw', e1, e2, e3⟩ := others h hs ps
    have a1 := h.adj hs ps hw e1
    have no : ∀ {q'}, q' ∈ t → p ≠ q' → ⟪x q', x w⟫_ℝ ≠ 0 := fun hq' pq' k => by
      have wt := third h.sq (h.base t ht) hp hq' pq' a1 (adj_of0 h k)
      exact qs (h.eq_of hs ht e1 ps hw hp wt ▸ hq)
    exact ⟨w, mem_used.2 ⟨s, hs, hw⟩, a1.2, no hq pq, no hr pr⟩
  let Φ : ((T → ℝ) × (Fin 5 → ℝ)) →ₗ[ℝ] (used T → ℝ) :=
    { toFun := fun k v => ∑ s : T, k.1 s * (if v.1 ∈ s.1 then 1 else 0) + quad (x a) (x b) (x c) k.2 (x v)
      map_add' := fun k l => by ext v; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, sum_add_distrib, quad]; ring
      map_smul' := fun r k => by ext v; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, quad, RingHom.id_apply, mul_add, mul_sum, mul_assoc] }
  have inj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun k hk => ?_
    let C : Finset V → ℝ := fun s => if hs : s ∈ T then k.1 ⟨s, hs⟩ else 0
    have rC : ∀ v, rel T C v = ∑ s : T, k.1 s * (if v ∈ s.1 then 1 else 0) := fun v => by
      rw [rel, sum_filter, ← sum_coe_sort T]
      refine sum_congr rfl fun s _ => ?_
      simp only [C, s.2, dite_true]; split_ifs <;> simp
    have z : ∀ v ∈ used T, rel T C v + quad (x a) (x b) (x c) k.2 (x v) = 0 := fun v hv => by rw [rC]; exact congrFun hk ⟨v, hv⟩
    have s0 : ∑ v ∈ used T, quad (x a) (x b) (x c) k.2 (x v) ^ 2 = 0 := by
      have := sum_rel T C fun v => quad (x a) (x b) (x c) k.2 (x v)
      have r0 : ∑ s ∈ T, C s * ∑ v ∈ s, quad (x a) (x b) (x c) k.2 (x v) = 0 := sum_eq_zero fun s hs => by rw [quad_base h hs F, mul_zero]
      rw [← neg_eq_zero, ← this.trans r0, ← sum_neg_distrib]
      exact sum_congr rfl fun v hv => by rw [eq_neg_of_add_eq_zero_left (z v hv)]; ring
    have q0 : ∀ v ∈ used T, quad (x a) (x b) (x c) k.2 (x v) = 0 := fun v hv => pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 s0 v hv)
    have ba := ab.symm.2; have ca := ac.symm.2; have cb := bc.symm.2
    have ha := q0 a (ua hat); have hb := q0 b (ua hbt)
    simp only [quad, self_one (h.one _), ab.2, ac.2, bc.2, ba, ca, cb] at ha hb
    have d0 : k.2 0 = 0 := by linarith
    have d1 : k.2 1 = 0 := by linarith
    obtain ⟨u, hu, u1, u2, u3⟩ := off hat hbt hct ab.1 ac.1
    obtain ⟨v, hv, v1, v2, v3⟩ := off hbt hat hct ab.1.symm bc.1
    obtain ⟨w, hw, w1, w2, w3⟩ := off hct hat hbt ac.1.symm bc.1.symm
    have flip : ∀ {p q : V}, ⟪x p, x q⟫_ℝ = ⟪x q, x p⟫_ℝ := real_inner_comm _ _
    have hu := q0 u hu; have hv := q0 v hv; have hw := q0 w hw
    simp only [quad, d0, d1, u1, zero_mul, mul_zero, zero_add] at hu
    simp only [quad, d0, d1, v1, zero_mul, mul_zero, zero_add, add_zero, flip (p := v) (q := b)] at hv
    simp only [quad, d0, d1, w1, zero_mul, mul_zero, zero_add, add_zero, flip (p := w) (q := c)] at hw
    have d4 : k.2 4 = 0 := (mul_eq_zero.1 hu).resolve_right (mul_ne_zero u2 (by rw [flip]; exact u3))
    have d3 : k.2 3 = 0 := (mul_eq_zero.1 hv).resolve_right (mul_ne_zero v2 (by rw [flip]; exact v3))
    have d2 : k.2 2 = 0 := (mul_eq_zero.1 hw).resolve_right (mul_ne_zero w2 (by rw [flip]; exact w3))
    have k2 : k.2 = 0 := by ext i; fin_cases i <;> assumption
    have rz : ∀ v, rel T C v = 0 := fun v => by
      by_cases hv : v ∈ used T
      · have := z v hv; rw [k2] at this; simpa [quad] using this
      · exact rel_unused C hv
    have c0 := ind C rz
    refine Prod.ext (funext fun s => ?_) k2
    have := c0 s.1 s.2
    simp only [C, s.2, dite_true] at this; exact this
  have := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_prod] using this

end ModularRank
