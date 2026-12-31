import FiveMoreRays.Consequences
import TwoZeros.Examples
import ThreeOnAPlane.Examples
import FiveOnAPlane.Main
import Exchange.Examples

/-! # Controls -/

open scoped InnerProductSpace
open TriangleRules BowTies FifteenActive ThreeOnAPlane

namespace FiveMoreRays

/-! ### The hypotheses can be met -/

lemma self_copy (n : ℕ) (hn : 0 < n) (X : ℕ → E) : ∃ l, HasCopy (fun i : Fin n => X i) n X l := by
  have h := copy_self n hn X
  exact ⟨_, h.1.injOn, h.2⟩

/-- The four starting systems contain themselves, so the theorems speak about something (with no more ray). -/
theorem met : (∃ l, HasCopy (fun i : Fin 20 => ex i) 20 ex l) ∧ (∃ l, HasCopy (fun i : Fin 20 => TwoZeros.vec20 i) 20 TwoZeros.vec20 l) ∧
    (∃ l, HasCopy (fun i : Fin 20 => exB i) 20 exB l) ∧ ∃ l, HasCopy (fun i : Fin 21 => FiveOnAPlane.ex13 i) 21 FiveOnAPlane.ex13 l :=
  ⟨self_copy 20 (by norm_num) ex, self_copy 20 (by norm_num) TwoZeros.vec20, self_copy 20 (by norm_num) exB,
    self_copy 21 (by norm_num) FiveOnAPlane.ex13⟩

/-- The first system does force a 0. -/
theorem forced_met : ForcedIn TwoZeros.Examples.known Set.univ 19 := TwoZeros.Examples.known_forced

/-! ### The number of further rays matters -/

/-- **With 31 more rays every one of the statements is false**: add the rays of Conway and Kochen that are not there yet; then there is no
colouring at all. -/
theorem not_with_31 {n : ℕ} (hn : 0 < n) {X : ℕ → E} (hX : IsRays fun i : Fin n => X i) : ¬StaysFree 31 n X := by
  classical
  intro h
  have hk := Exchange.Examples.ck_isKS
  generalize Exchange.Examples.ck = K at hk
  let Q : Fin 31 → Prop := fun k => ∀ i : Fin n, ¬∃ r : ℝ, K k = r • X i
  let Y := Fin n ⊕ {k : Fin 31 // Q k}
  let y : Y → E := fun o => Sum.elim (fun i : Fin n => X i) (fun k : {k : Fin 31 // Q k} => K k) o
  have hy : IsRays y := by
    refine ⟨by rintro (i | k); exacts [hX.ne_zero i, hk.ne_zero k], ?_⟩
    rintro (i | k) (j | k') hne r
    · exact hX.not_parallel i j (fun e => hne (e ▸ rfl)) r
    · exact fun e => k'.2 i ⟨r, e⟩
    · intro e
      have e : X j = r • K k := e
      have hr : r ≠ 0 := by rintro rfl; exact hX.ne_zero j (by rw [e, zero_smul])
      exact k.2 j ⟨r⁻¹, by rw [e, smul_smul, inv_mul_cancel₀ hr, one_smul]⟩
    · exact hk.not_parallel k k' (fun e => hne (by rw [Subtype.ext e])) r
  obtain ⟨hl1, hl2⟩ := copy_self n hn X
  have hcopy : HasCopy y n X fun i => Sum.inl (if h : i < n then ⟨i, h⟩ else ⟨0, hn⟩) :=
    ⟨fun i hi j hj e => hl1.injOn hi hj (Sum.inl.inj e), hl2⟩
  have hcard : Fintype.card Y ≤ n + 31 := by
    have h1 : Fintype.card {k : Fin 31 // Q k} ≤ 31 := (Fintype.card_subtype_le _).trans (by simp)
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨c, hc, -⟩ := h Y y _ hy hcopy hcard (Sum.inl ⟨0, hn⟩)
  -- every ray of Conway and Kochen has a representative
  have rep : ∀ k, ∃ o : Y, ∃ r : ℝ, r ≠ 0 ∧ K k = r • y o := by
    intro k
    by_cases q : Q k
    · exact ⟨Sum.inr ⟨k, q⟩, 1, one_ne_zero, (one_smul ℝ (K k)).symm⟩
    · simp only [Q, not_forall, not_not] at q
      obtain ⟨i, r, e⟩ := q
      exact ⟨Sum.inl i, r, by rintro rfl; exact hk.ne_zero k (by rw [e, zero_smul]), e⟩
  choose f r hr0 hr using rep
  have hf : ∀ a b, ⟪K a, K b⟫_ℝ = 0 → Orth y (f a) (f b) := by
    intro a b o
    rw [hr a, hr b, real_inner_smul_left, real_inner_smul_right] at o
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 o).resolve_left (hr0 a))).resolve_left (hr0 b))
  obtain ⟨-, i2, i3⟩ := isCol_iff.1 hc
  obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, a, b, d⟩ := hk.uncolourable {k | f k ∈ c} fun a ha b hb hab o =>
    i2 _ ha _ hb (one' hy (hf a b o)) (hf a b o)
  rcases i3 _ trivial _ trivial _ trivial (hf _ _ o1) (hf _ _ o2) (hf _ _ o3) with h | h | h
  exacts [a h, b h, d h]

/-- The control for the four systems. -/
theorem not_with_31_four : ¬StaysFree 31 20 ex ∧ ¬StaysFree 31 20 TwoZeros.vec20 ∧ ¬StaysFree 31 20 exB ∧
    ¬StaysFree 31 21 FiveOnAPlane.ex13 :=
  ⟨not_with_31 (by norm_num) TwoZeros.Examples.known_rays, not_with_31 (by norm_num) TwoZeros.twenty_rays, not_with_31 (by norm_num) raysB_rays,
    not_with_31 (by norm_num) FiveOnAPlane.raysFive_rays⟩

end FiveMoreRays
