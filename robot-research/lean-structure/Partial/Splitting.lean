import Partial.Classes
import TenBases.Geometry

/-!
# A single row of squared cosines: math-model 018, the splitting theorem

`p` is an axis, `r 0, ..., r (n-1)` a closed walk of rays, each orthogonal to the next (rays may repeat).
`csq p v` is `cos²` of the angle between the lines of `p` and `v`.  `K` is a subfield of the real numbers that
contains all the numbers `csq p (r i)`; no `r i` is on the axis ("no poles").
-/

open scoped InnerProductSpace

namespace Partial

open TriangleRules Interval

/-! ### Proofs -/

/-- One right angle in coordinates: `a, b` the coordinates across the axis, `h` along it. -/
theorem step_real {a b h a' b' h' N N' : ℝ} (hN : N = a ^ 2 + b ^ 2 + h ^ 2) (hN' : N' = a' ^ 2 + b' ^ 2 + h' ^ 2)
    (ho : a * a' + b * b' + h * h' = 0) :
    (a * b' - b * a') ^ 2 = N * N' - N * h' ^ 2 - N' * h ^ 2 := by
  subst hN hN'
  linear_combination (-(a * a' + b * b' - h * h')) * ho

theorem frame_sum {p e₁ e₂ : E} (hp : p ≠ 0) (n1 : ‖e₁‖ = 1) (n2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
    (h1 : ⟪e₁, p⟫_ℝ = 0) (h2 : ⟪e₂, p⟫_ℝ = 0) (v w : E) :
    ⟪v, w⟫_ℝ = ⟪e₁, v⟫_ℝ * ⟪e₁, w⟫_ℝ + ⟪e₂, v⟫_ℝ * ⟪e₂, w⟫_ℝ + ⟪p, v⟫_ℝ / ‖p‖ * (⟪p, w⟫_ℝ / ‖p‖) := by
  have := norm_ne_zero_iff.2 hp
  have nz : ∀ e : E, ‖e‖ = 1 → e ≠ 0 := fun e h i => by rw [i, norm_zero] at h; exact zero_ne_one h
  rw [TenBases.frame_inner e₁ e₂ p (nz _ n1) (nz _ n2) hp h12 h1 h2 v w, n1, n2,
    real_inner_comm e₁ v, real_inner_comm e₁ w, real_inner_comm e₂ v, real_inner_comm e₂ w,
    real_inner_comm p v, real_inner_comm p w]
  field_simp

theorem csq_height {p v : E} : csq p v = (⟪p, v⟫_ℝ / ‖p‖) ^ 2 / ‖v‖ ^ 2 := by
  unfold csq; rw [div_pow, div_div]

section step
variable {p e₁ e₂ v w : E} (hp : p ≠ 0) (n1 : ‖e₁‖ = 1) (n2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫_ℝ = 0)
  (h1 : ⟪e₁, p⟫_ℝ = 0) (h2 : ⟪e₂, p⟫_ℝ = 0) (hv : v ≠ 0) (hw : w ≠ 0)
include hp n1 n2 h12 h1 h2 hv

theorem seen_norm : ‖seen e₁ e₂ v‖ ^ 2 = ‖v‖ ^ 2 * (1 - csq p v) := by
  have f := frame_sum hp n1 n2 h12 h1 h2 v v
  have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have e : ‖seen e₁ e₂ v‖ ^ 2 = ⟪e₁, v⟫_ℝ ^ 2 + ⟪e₂, v⟫_ℝ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, seen, Complex.normSq_add_mul_I]
  have g : ‖v‖ ^ 2 * csq p v = (⟪p, v⟫_ℝ / ‖p‖) ^ 2 := by rw [csq_height]; field_simp
  rw [e, mul_sub, g]
  rw [real_inner_self_eq_norm_sq] at f; rw [f]; ring

theorem seen_ne (hv1 : csq p v ≠ 1) : seen e₁ e₂ v ≠ 0 := by
  intro h
  have k := seen_norm hp n1 n2 h12 h1 h2 hv
  rw [h, norm_zero] at k
  have : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have : 1 - csq p v = 0 := (mul_eq_zero.1 (by linarith)).resolve_left this
  exact hv1 (by linarith)

include hw

/-- The doubled phase of one right angle: `±1` without a label, `turn2 s` with `s² = d` if it has one. -/
theorem doubled_step (ho : ⟪v, w⟫_ℝ = 0) (hv1 : csq p v ≠ 1) (hw1 : csq p w ≠ 1) :
    (¬Labelled (csq p v) (csq p w) → doubled e₁ e₂ v w = 1 ∨ doubled e₁ e₂ v w = -1) ∧
    (Labelled (csq p v) (csq p w) → 0 < lab (csq p v) (csq p w) ∧
      ∃ s : ℝ, s ^ 2 = lab (csq p v) (csq p w) ∧ doubled e₁ e₂ v w = turn2 s) := by
  have zv := seen_ne hp n1 n2 h12 h1 h2 hv hv1
  have zw := seen_ne hp n1 n2 h12 h1 h2 hw hw1
  have fo := frame_sum hp n1 n2 h12 h1 h2 v w
  have fv := frame_sum hp n1 n2 h12 h1 h2 v v
  have fw := frame_sum hp n1 n2 h12 h1 h2 w w
  rw [ho] at fo
  rw [real_inner_self_eq_norm_sq] at fv fw
  have Nv : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
  have Nw : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.2 hw) 2
  -- the quotient of modulus one, squared
  have dbl : doubled e₁ e₂ v w = (seen e₁ e₂ w * (starRingEnd ℂ) (seen e₁ e₂ v)) /
      ((starRingEnd ℂ) (seen e₁ e₂ w) * seen e₁ e₂ v) := by
    have nv := Complex.mul_conj' (seen e₁ e₂ v)
    have nw := Complex.mul_conj' (seen e₁ e₂ w)
    have a1 : (‖seen e₁ e₂ v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 zv
    have a2 : (‖seen e₁ e₂ w‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 zw
    have a3 : (starRingEnd ℂ) (seen e₁ e₂ w) ≠ 0 := (map_ne_zero _).2 zw
    unfold doubled
    generalize (‖seen e₁ e₂ v‖ : ℂ) = x at *
    generalize (‖seen e₁ e₂ w‖ : ℂ) = y at *
    generalize (starRingEnd ℂ) (seen e₁ e₂ v) = v' at *
    generalize (starRingEnd ℂ) (seen e₁ e₂ w) = w' at *
    generalize seen e₁ e₂ v = V at *
    generalize seen e₁ e₂ w = W at *
    field_simp
    rw [← nv, ← nw]; ring
  have hX : csq p v * ‖v‖ ^ 2 = (⟪p, v⟫_ℝ / ‖p‖) ^ 2 := by rw [csq_height]; field_simp
  have hY : csq p w * ‖w‖ ^ 2 = (⟪p, w⟫_ℝ / ‖p‖) ^ 2 := by rw [csq_height]; field_simp
  have key := step_real (a := ⟪e₁, v⟫_ℝ) (b := ⟪e₂, v⟫_ℝ) (h := ⟪p, v⟫_ℝ / ‖p‖) (a' := ⟪e₁, w⟫_ℝ)
    (b' := ⟪e₂, w⟫_ℝ) (h' := ⟪p, w⟫_ℝ / ‖p‖) (N := ‖v‖ ^ 2) (N' := ‖w‖ ^ 2) (by rw [fv]; ring)
    (by rw [fw]; ring) fo.symm
  rw [← hX, ← hY] at key
  -- numerator and denominator
  have num : seen e₁ e₂ w * (starRingEnd ℂ) (seen e₁ e₂ v) =
      ((-(⟪p, v⟫_ℝ / ‖p‖ * (⟪p, w⟫_ℝ / ‖p‖)) : ℝ) : ℂ) +
        ((⟪e₁, v⟫_ℝ * ⟪e₂, w⟫_ℝ - ⟪e₂, v⟫_ℝ * ⟪e₁, w⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [seen] <;> linarith
  have den : (starRingEnd ℂ) (seen e₁ e₂ w) * seen e₁ e₂ v =
      ((-(⟪p, v⟫_ℝ / ‖p‖ * (⟪p, w⟫_ℝ / ‖p‖)) : ℝ) : ℂ) -
        ((⟪e₁, v⟫_ℝ * ⟪e₂, w⟫_ℝ - ⟪e₂, v⟫_ℝ * ⟪e₁, w⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [seen] <;> linarith
  have num0 : seen e₁ e₂ w * (starRingEnd ℂ) (seen e₁ e₂ v) ≠ 0 := mul_ne_zero zw ((map_ne_zero _).2 zv)
  rw [num] at num0
  rw [dbl, num, den]
  generalize ⟪e₁, v⟫_ℝ * ⟪e₂, w⟫_ℝ - ⟪e₂, v⟫_ℝ * ⟪e₁, w⟫_ℝ = D at *
  generalize ⟪p, v⟫_ℝ / ‖p‖ = h at *
  generalize ⟪p, w⟫_ℝ / ‖p‖ = h' at *
  generalize csq p v = X at *
  generalize csq p w = Y at *
  generalize ‖v‖ ^ 2 = N at *
  generalize ‖w‖ ^ 2 = N' at *
  have key' : D ^ 2 = N * N' * (1 - X - Y) := by rw [key]; ring
  constructor
  · intro hn
    by_cases hz : h * h' = 0
    · right
      rw [hz] at num0 ⊢
      simp only [neg_zero, Complex.ofReal_zero, zero_add, zero_sub] at num0 ⊢
      rw [div_neg, div_self num0]
    · left
      have x0 : X ≠ 0 := by rintro rfl; apply hz; have : h = 0 := by nlinarith
                            rw [this, zero_mul]
      have y0 : Y ≠ 0 := by rintro rfl; apply hz; have : h' = 0 := by nlinarith
                            rw [this, mul_zero]
      have : X + Y = 1 := by by_contra i; exact hn ⟨x0, y0, i⟩
      have : D = 0 := by
        have : D ^ 2 = 0 := by rw [key', show 1 - X - Y = 0 by linarith, mul_zero]
        exact pow_eq_zero_iff two_ne_zero |>.1 this
      rw [this] at num0 ⊢
      simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero] at num0 ⊢
      exact div_self num0
  · rintro ⟨x0, y0, h1'⟩
    have hh0 : h ≠ 0 := by rintro rfl; exact x0 ((mul_eq_zero.1 (by linarith : X * N = 0)).resolve_right Nv.ne')
    have hh0' : h' ≠ 0 := by rintro rfl; exact y0 ((mul_eq_zero.1 (by linarith : Y * N' = 0)).resolve_right Nw.ne')
    have sq : (-(D / (h * h'))) ^ 2 = lab X Y := by
      unfold lab
      rw [neg_sq, div_pow, key', mul_pow, ← hX, ← hY]
      field_simp
    have D0 : D ≠ 0 := by
      rintro rfl
      have : N * N' * (1 - X - Y) = 0 := by rw [← key']; ring
      exact h1' (by linarith [(mul_eq_zero.1 this).resolve_left (mul_pos Nv Nw).ne'])
    refine ⟨by rw [← sq]; exact sq_pos_iff.2 (neg_ne_zero.2 (div_ne_zero D0 (mul_ne_zero hh0 hh0'))), -(D / (h * h')), sq, ?_⟩
    have c0 : (h : ℂ) ≠ 0 := by exact_mod_cast hh0
    have c1 : (h' : ℂ) ≠ 0 := by exact_mod_cast hh0'
    unfold turn2
    have e1 : ((-(h * h') : ℝ) : ℂ) + (D : ℂ) * Complex.I = -(h * h') * (1 + Complex.I * ((-(D / (h * h')) : ℝ) : ℂ)) := by
      push_cast; field_simp; ring
    have e2 : ((-(h * h') : ℝ) : ℂ) - (D : ℂ) * Complex.I = -(h * h') * (1 - Complex.I * ((-(D / (h * h')) : ℝ) : ℂ)) := by
      push_cast; field_simp; ring
    rw [e1, e2, mul_div_mul_left _ _ (neg_ne_zero.2 (mul_ne_zero c0 c1))]

end step

/-- An orthonormal pair orthogonal to the axis. -/
theorem exists_pair (p : E) (hp : p ≠ 0) : ∃ e₁ e₂ : E, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
    ⟪e₁, p⟫_ℝ = 0 ∧ ⟪e₂, p⟫_ℝ = 0 := by
  have hf : Module.finrank ℝ (ℝ ∙ p)ᗮ = 2 := by
    have := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ p)
    rw [finrank_span_singleton hp, finrank_euclideanSpace, Fintype.card_fin] at this
    omega
  let b := (stdOrthonormalBasis ℝ (ℝ ∙ p)ᗮ).reindex (finCongr hf)
  have m : ∀ i, ⟪((b i : (ℝ ∙ p)ᗮ) : E), p⟫_ℝ = 0 := fun i => by
    rw [real_inner_comm]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 (b i).2
  exact ⟨b 0, b 1, b.orthonormal.1 0, b.orthonormal.1 1, b.orthonormal.2 (by decide), m 0, m 1⟩

section
variable {n : ℕ} [NeZero n] {K : Subfield ℝ} {p : E} {r : Fin n → E}

theorem doubled_prod {z : Fin n → ℂ} (hz : ∀ i, z i ≠ 0) :
    ∏ i, (z (i + 1) / ‖z (i + 1)‖ / (z i / ‖z i‖)) ^ 2 = 1 := by
  have nz : ∀ i, z i / (‖z i‖ : ℂ) ≠ 0 := fun i =>
    div_ne_zero (hz i) (by exact_mod_cast norm_ne_zero_iff.2 (hz i))
  rw [Finset.prod_pow, Finset.prod_div_distrib]
  have : ∏ i, z (i + 1) / (‖z (i + 1)‖ : ℂ) = ∏ i, z i / (‖z i‖ : ℂ) :=
    Fintype.prod_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  rw [this, div_self (Finset.prod_ne_zero_iff.2 fun i _ => nz i), one_pow]

theorem lab_mem {X Y : ℝ} (hX : X ∈ K) (hY : Y ∈ K) : lab X Y ∈ K :=
  K.div_mem (K.sub_mem (K.sub_mem K.one_mem hX) hY) (K.mul_mem hX hY)

theorem splittingTheorem : SplittingTheorem := by
  classical
  intro n _ K p r h e₁ e₂ n1 n2 h12 h1 h2 b hb
  have st := fun i => doubled_step h.axis n1 n2 h12 h1 h2 (h.ne_zero i) (h.ne_zero (i + 1)) (h.orth i)
    (h.no_pole i) (h.no_pole (i + 1))
  have tot : ∏ i, doubled e₁ e₂ (r i) (r (i + 1)) = 1 :=
    doubled_prod (z := fun i => seen e₁ e₂ (r i)) fun i =>
      seen_ne h.axis n1 n2 h12 h1 h2 (h.ne_zero i) (h.no_pole i)
  let ι := {i // StepLabelled p r i}
  have pos : ∀ e : ι, 0 < stepLab p r e.1 := fun e => ((st e.1).2 e.2).1
  choose s hs hR using fun e : ι => ((st e.1).2 e.2).2
  have un : ∏ i with ¬StepLabelled p r i, doubled e₁ e₂ (r i) (r (i + 1)) = 1 ∨
      ∏ i with ¬StepLabelled p r i, doubled e₁ e₂ (r i) (r (i + 1)) = -1 := by
    refine Finset.prod_induction _ (fun z : ℂ => z = 1 ∨ z = -1) ?_ (Or.inl rfl) fun i hi =>
      (st i).1 (Finset.mem_filter.1 hi).2
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  have sub : ∏ e : ι, turn2 (s e) = ∏ i with StepLabelled p r i, doubled e₁ e₂ (r i) (r (i + 1)) := by
    rw [Finset.prod_subtype (Finset.univ.filter (StepLabelled p r)) (p := StepLabelled p r) (by simp)]
    exact Finset.prod_congr rfl fun e _ => (hR e).symm
  have hε : ∏ e : ι, turn2 (s e) = 1 ∨ ∏ e : ι, turn2 (s e) = -1 := by
    rw [← Finset.prod_filter_mul_prod_filter_not _ (StepLabelled p r), ← sub] at tot
    rcases un with u | u <;> rw [u] at tot
    · left; simpa using tot
    · right; linear_combination -tot
  have main := class_sign (K := K) (fun e : ι => lab_mem (h.mem e.1) (h.mem (e.1 + 1))) pos hs hε rfl ⟨b, hb⟩
  intro c
  have : c = ∏ e : ι with SameClass K (stepLab p r e.1) (stepLab p r b), turn2 (s e) := by
    symm
    refine Finset.prod_bij (fun e _ => e.1) (fun e he => ?_) (fun _ _ _ _ i => Subtype.ext i) (fun i hi => ?_)
      fun e _ => (hR e).symm
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, e.2, (Finset.mem_filter.1 he).2⟩
    · obtain ⟨-, a, b⟩ := Finset.mem_filter.1 hi
      exact ⟨⟨i, a⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, b⟩, rfl⟩
  rw [this]; exact main

theorem rowTest : RowTest := by
  classical
  intro n _ K p r h b hb
  obtain ⟨e₁, e₂, n1, n2, h12, h1, h2⟩ := exists_pair p h.axis
  have st := fun i => (doubled_step h.axis n1 n2 h12 h1 h2 (h.ne_zero i) (h.ne_zero (i + 1)) (h.orth i)
    (h.no_pole i) (h.no_pole (i + 1))).2
  have main := splittingTheorem K p r h e₁ e₂ n1 n2 h12 h1 h2 b hb
  obtain ⟨pb, s, hs, hR⟩ := st b hb
  constructor
  · by_contra hn
    push Not at hn
    have : ({i | StepLabelled p r i ∧ SameClass K (stepLab p r i) (stepLab p r b)} : Finset (Fin n)) = {b} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi => ?_, fun hi => by rw [hi]; exact ⟨hb, .refl _⟩⟩
      by_contra hne
      exact hn i hne hi.1 hi.2
    simp only [this, Finset.prod_singleton, hR] at main
    have s0 : s ≠ 0 := by rintro rfl; rw [← hs] at pb; simp at pb
    rcases main with i | i
    · exact (turn2_ne s s0).1 i
    · exact (turn2_ne s s0).2 i
  · intro c hcb hc hcl hall
    obtain ⟨-, t, ht, hR'⟩ := st c hc
    have : ({i | StepLabelled p r i ∧ SameClass K (stepLab p r i) (stepLab p r b)} : Finset (Fin n)) = {b, c} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hi => hall i hi.1 hi.2, ?_⟩
      rintro (e | e) <;> rw [e]
      · exact ⟨hb, .refl _⟩
      · exact ⟨hc, hcl⟩
    simp only [this, Finset.prod_pair hcb.symm, hR, hR'] at main
    have := turn2_pair main
    rw [hs, ht] at this
    exact this

theorem csq_sum {p a b c : E} (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : ⟪a, b⟫_ℝ = 0)
    (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) : csq p a + csq p b + csq p c = 1 := by
  have f := TenBases.frame_inner a b c ha hb hc hab hac hbc p p
  rw [real_inner_self_eq_norm_sq] at f
  have := norm_ne_zero_iff.2 hp
  have := norm_ne_zero_iff.2 ha
  have := norm_ne_zero_iff.2 hb
  have := norm_ne_zero_iff.2 hc
  have e : csq p a + csq p b + csq p c = (⟪p, a⟫_ℝ * ⟪p, a⟫_ℝ / ‖a‖ ^ 2 + ⟪p, b⟫_ℝ * ⟪p, b⟫_ℝ / ‖b‖ ^ 2
      + ⟪p, c⟫_ℝ * ⟪p, c⟫_ℝ / ‖c‖ ^ 2) / ‖p‖ ^ 2 := by unfold csq; field_simp
  rw [e, ← f, div_self (pow_ne_zero 2 ‹‖p‖ ≠ 0›)]

theorem baseClass : BaseClass := by
  intro K p a b c hp ha hb hc hab hac hbc ka kb kc a0 b0 c0
  have := csq_sum hp ha hb hc hab hac hbc
  refine ⟨(csq p a * csq p b)⁻¹, K.inv_mem (K.mul_mem ka kb), inv_ne_zero (mul_ne_zero a0 b0), ?_⟩
  unfold lab
  rw [show 1 - csq p a - csq p b = csq p c by linarith]
  field_simp

end

end Partial
