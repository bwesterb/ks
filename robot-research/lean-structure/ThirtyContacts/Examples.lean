import ThirtyContacts.Main

/-!
# Controls

1. The equations can fail: five disjoint bases with one contact between each two of them, in a pattern without four-cycle and without a further triangle, that no real rays have.
2. The equations can hold, and `Rays` is not empty: two real bases with a contact.
3. The two graphs of section 4 have no four-cycle, so `no_first` and `no_second` do not hold for a trivial reason.
4. `Nine` and the count on a simple graph: nine separate triangles.
-/

open scoped InnerProductSpace
open TriangleRules Finset

namespace ThirtyContacts.Examples

/-! ### 1 -/

/-- The graph with the listed edges. -/
def ofList {n : ℕ} (L : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance {n : ℕ} (L : List (Fin n × Fin n)) : DecidableRel (ofList L).Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ L ∨ (v, u) ∈ L)))

/-- Five bases `{3b, 3b+1, 3b+2}` with ten contacts, one for each two bases. -/
def five : List (Fin 15 × Fin 15) :=
  [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (7, 8), (9, 10), (9, 11), (10, 11), (12, 13), (12, 14), (13, 14),
    (0, 3), (1, 6), (2, 10), (2, 12), (4, 7), (4, 10), (3, 13), (6, 11), (8, 12), (9, 13)]

def fiveBases : Fin 5 → Fin 3 → Fin 15 := ![![0, 1, 2], ![3, 4, 5], ![6, 7, 8], ![9, 10, 11], ![12, 13, 14]]

/-- The graph has no four-cycle, and every triangle is one of the five bases. -/
theorem five_ok : (∀ u v : Fin 15, u ≠ v → (univ.filter fun w => (ofList five).Adj u w ∧ (ofList five).Adj v w).card ≤ 1) ∧
    ∀ u v w, (ofList five).Adj u v → (ofList five).Adj u w → (ofList five).Adj v w → u.val / 3 = v.val / 3 ∧ u.val / 3 = w.val / 3 := by
  constructor <;> decide +kernel

/-- **The equations have no solution**: eight of them add up to `0 = 1`. -/
theorem five_no_signs (σ : Fin 15 → Fin 15 → ZMod 2) (ω : Fin 5 → ZMod 2) : ¬SignEquations (ofList five) fiveBases σ ω := fun h => by
  have s := h.symm
  have h1 : σ 2 7 + σ 0 7 + σ 2 6 + σ 0 6 = 1 := h.column 0 2 (by decide) 1 0 (by decide)
  have h2 := h.normal 3 4 5 0 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := h.normal 3 4 5 0 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := h.normal 3 4 5 13 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h5 := h.normal 3 4 5 13 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h6 := h.path 8 12 7 13 6 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h7 := h.normal 9 11 10 13 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h8 := h.normal 1 2 0 6 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [s 7 2, s 6 2, s 7 13] at h6
  rw [s 6 0, s 10 0] at h8
  rw [s 13 6] at h7
  have two : (2 : ZMod 2) = 0 := rfl
  have : (0 : ZMod 2) = 1 := by
    linear_combination h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 - (σ 2 7 + σ 0 7 + σ 2 6 + σ 0 6 + σ 0 5 + σ 7 5 + σ 0 10 + σ 10 5 + σ 13 7 + σ 13 5 + σ 13 10 + σ 6 13 + σ 6 10) * two
  exact zero_ne_one this

/-- So no real rays have these right angles, though no four-cycle or triangle excludes them. -/
theorem five_no_rays (x : Fin 15 → E) : ¬Rays (ofList five) fiveBases x := no_rays five_no_signs x

/-! ### 2 -/

/-- Two bases with one contact, between the first rays. -/
def pair : List (Fin 6 × Fin 6) := [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3)]

def pairBases : Fin 2 → Fin 3 → Fin 6 := ![![0, 1, 2], ![3, 4, 5]]

/-- The rays: the axes and `(0, 3, -4)/5`, `(15, 16, 12)/25`, `(20, -12, -9)/25`. -/
noncomputable def pairRays : Fin 6 → E := ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[0, 3/5, -4/5], !₂[3/5, 16/25, 12/25], !₂[4/5, -12/25, -9/25]]

/-- **`Rays` holds for real vectors with a contact**, so `signs_of_real` says something. -/
theorem pair_rays : Rays (ofList pair) pairBases pairRays := by
  have u : ∀ v, ⟪pairRays v, pairRays v⟫_ℝ = 1 := fun v => by
    fin_cases v <;> simp [pairRays, PiLp.inner_apply, Fin.sum_univ_three, -real_inner_self_eq_norm_sq, -inner_self_eq_norm_sq_to_K] <;> norm_num
  have n : ∀ v w, v ≠ w → ⟪pairRays v, pairRays w⟫_ℝ ^ 2 ≠ 1 := fun v w h => by
    fin_cases v <;> fin_cases w <;> first | exact absurd rfl h | (simp [pairRays, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)
  refine ⟨fun v => ?_, fun v w h r e => n v w h ?_, fun v w h => ?_, by decide⟩
  · have := u v; rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (pairRays v)]
  · have k := u w; rw [e, real_inner_smul_left, real_inner_smul_right, u] at k
    rw [e, real_inner_smul_right, u]; linarith
  · revert h
    fin_cases v <;> fin_cases w <;> first | (intro h; exact absurd h (by decide)) | (intro _; simp [pairRays, PiLp.inner_apply, Fin.sum_univ_three]; try norm_num)

theorem pair_signs : ∃ σ ω, SignEquations (ofList pair) pairBases σ ω := ⟨_, _, signs_of_real pair_rays⟩

/-! ### 3 -/

def common : List (Fin 26 × Fin 26) := [(1, 0), (1, 2), (0, 2), (8, 9), (8, 10), (9, 10), (1, 8)]

/-- No four-cycle. -/
def Clean (L : List (Fin 26 × Fin 26)) : Prop :=
  ∀ u v : Fin 26, u ≠ v → (univ.filter fun w => (ofList (common ++ L)).Adj u w ∧ (ofList (common ++ L)).Adj v w).card ≤ 1

instance (L : List (Fin 26 × Fin 26)) : Decidable (Clean L) := by unfold Clean; infer_instance

theorem clean : Clean first ∧ Clean second := by decide +kernel

/-! ### 4 -/

/-- Nine separate triangles. -/
def nineGraph : SimpleGraph (Fin 9 × Fin 3) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem nine_separate : Nine nineGraph fun k => univ.filter fun v => v.1 = k := by
  have m : ∀ (k : Fin 9) (v : Fin 9 × Fin 3), v ∈ (univ.filter fun v : Fin 9 × Fin 3 => v.1 = k) ↔ v.1 = k := fun k v => by simp
  refine ⟨by decide, fun k v hv w hw vw => ?_, fun k l h => ?_, fun v => ⟨v.1, (m _ _).2 rfl⟩, fun u v w uv uw vw => ⟨u.1, ?_⟩, fun u v w z uv uw vw uz vz => ?_⟩
  · rw [m] at hv hw; exact ⟨hv.trans hw.symm, fun e => vw (Prod.ext (hv.trans hw.symm) e)⟩
  · exact (m l (k, 0)).1 (by rw [← show _ = _ from h]; exact (m k (k, 0)).2 rfl)
  · obtain ⟨i, a⟩ := u; obtain ⟨j, b⟩ := v; obtain ⟨l, c⟩ := w
    obtain ⟨rfl, h1⟩ := uv; obtain ⟨rfl, h2⟩ := uw; have h3 := vw.2
    ext ⟨i', d⟩; rw [m]; simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    simp only at h1 h2 h3
    have : d = a ∨ d = b ∨ d = c := by clear vw; revert a b c d; decide
    tauto
  · obtain ⟨i, a⟩ := u; obtain ⟨j, b⟩ := v; obtain ⟨l, c⟩ := w; obtain ⟨n, d⟩ := z
    obtain ⟨rfl, h1⟩ := uw; obtain ⟨rfl, h2⟩ := vw; obtain ⟨rfl, h3⟩ := uz; have h4 := vz.2
    simp only at h1 h2 h3 h4
    have ab : a ≠ b := fun e => uv (by rw [e])
    have : c = d := by clear vz uv; revert a b c d; decide
    rw [this]

open Classical in
/-- There `E = 0`; `count` then gives `J = 36`. -/
theorem nine_count : numContacts nineGraph (fun k => univ.filter fun v : Fin 9 × Fin 3 => v.1 = k) = 0 := by
  unfold numContacts
  rw [card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
  refine eq_bot_iff.2 fun u v ⟨a, k, l, h1, h2, d⟩ => ?_
  simp only [mem_filter, mem_univ, true_and] at h1 h2
  have : k = l := h1.symm.trans (a.1.trans h2)
  subst this
  exact (disjoint_left.1 d (show u ∈ _ by simp [h1]) (by simp [h1])).elim

end ThirtyContacts.Examples
