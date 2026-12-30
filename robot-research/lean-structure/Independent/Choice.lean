import Independent.Statement

/-! # Selection of compatible rays (note 007, "A pairwise compatibility condition") -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting Interval
open StarBases (norm_sq_frame un norm_un inner_un)

namespace Independent

lemma isBase_iff {V : Type} {x : V → E} {t : Finset V} : IsBase x t ↔ t.card = 3 ∧
    ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪x a, x b⟫_ℝ = 0 := by
  unfold IsBase
  rw [SimpleGraph.isNClique_iff, and_comm]
  refine and_congr_right fun _ => ⟨fun h a ha b hb hab => (h ha hb hab).2,
    fun h a ha b hb hab => ⟨hab, h a ha b hb hab⟩⟩

/-- `r·s = ‖n‖² (a·b)/((a·n)(b·n)) - 1`. -/
lemma inner_planar {n a b : E} (hn : n ≠ 0) (ha : ⟪a, n⟫_ℝ ≠ 0) (hb : ⟪b, n⟫_ℝ ≠ 0) :
    ⟪planar n a, planar n b⟫_ℝ = ‖n‖ ^ 2 * ⟪a, b⟫_ℝ / (⟪a, n⟫_ℝ * ⟪b, n⟫_ℝ) - 1 := by
  have h := norm_ne_zero_iff.2 hn
  simp only [planar, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
    real_inner_self_eq_norm_sq, real_inner_comm b n]
  field_simp; ring

lemma orth_iff_planar {n a b : E} (hn : n ≠ 0) (ha : ⟪a, n⟫_ℝ ≠ 0) (hb : ⟪b, n⟫_ℝ ≠ 0) :
    ⟪a, b⟫_ℝ = 0 ↔ ⟪planar n a, planar n b⟫_ℝ = -1 := by
  have h := norm_ne_zero_iff.2 hn
  rw [inner_planar hn ha hb]
  constructor
  · intro h; rw [h]; simp
  · intro h'
    have : ‖n‖ ^ 2 * ⟪a, b⟫_ℝ / (⟪a, n⟫_ℝ * ⟪b, n⟫_ℝ) = 0 := by linarith
    rw [div_eq_zero_iff] at this
    rcases this with h1 | h1
    · exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 h)
    · exact absurd h1 (mul_ne_zero ha hb)

/-- `2 (r·e)(s·e) ≥ (r·s - |r||s|) |e|²`: turn `s` over to the other side of `e`. -/
lemma two_mul_ge (r s e : E) :
    (⟪r, s⟫_ℝ - ‖r‖ * ‖s‖) * ‖e‖ ^ 2 ≤ 2 * (⟪r, e⟫_ℝ * ⟪s, e⟫_ℝ) := by
  set s' : E := (2 * ⟪s, e⟫_ℝ) • e - (‖e‖ ^ 2) • s with hs'
  have n : ‖s'‖ = ‖e‖ ^ 2 * ‖s‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq]
    simp only [hs', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_self_eq_norm_sq, real_inner_comm s e]
    ring
  have h := neg_le_of_abs_le (abs_real_inner_le_norm r s')
  rw [n] at h
  simp only [hs', inner_sub_right, inner_smul_right] at h
  linarith

lemma Compatible.not_orth {n a b : E} (hn : n ≠ 0) (ha : ⟪a, n⟫_ℝ ≠ 0) (hb : ⟪b, n⟫_ℝ ≠ 0)
    (h : Compatible n a b) : ⟪a, b⟫_ℝ ≠ 0 := by
  rw [Ne, orth_iff_planar hn ha hb]
  intro h1
  have := neg_le_of_abs_le (abs_real_inner_le_norm (planar n a) (planar n b))
  unfold Compatible at h; linarith

/-- Two compatible rays never block both options of a touched base `h, y, z` (`h ⟂ n`). -/
lemma not_both {n h y z a b : E} (hn : n ≠ 0) (h0 : h ≠ 0)
    (hh : ⟪h, n⟫_ℝ = 0) (hy : ⟪h, y⟫_ℝ = 0) (hz : ⟪h, z⟫_ℝ = 0) (yz : ⟪y, z⟫_ℝ = 0)
    (yn : ⟪y, n⟫_ℝ ≠ 0) (zn : ⟪z, n⟫_ℝ ≠ 0) (an : ⟪a, n⟫_ℝ ≠ 0) (bn : ⟪b, n⟫_ℝ ≠ 0)
    (hc : Compatible n a b) (hay : ⟪a, y⟫_ℝ = 0) (hbz : ⟪b, z⟫_ℝ = 0) : False := by
  have N := norm_ne_zero_iff.2 hn
  have py := (orth_iff_planar hn an yn).1 hay
  have pz := (orth_iff_planar hn bn zn).1 hbz
  have q := (orth_iff_planar hn yn zn).1 yz
  -- the planar vectors of the two options are `y'` and `- y'/|y'|²`
  set r := planar n a
  set s := planar n b
  set Y := planar n y with hY
  set Z := planar n z with hZ
  have par : ⟪Y, Y⟫_ℝ • Z = - Y := by
    -- everything orthogonal to `h` and `n` lies on one line
    have e : ∀ u : E, ⟪h, u⟫_ℝ = 0 → ⟪n, u⟫_ℝ = 0 → ∀ w : E, ⟪h, w⟫_ℝ = 0 → ⟪n, w⟫_ℝ = 0 →
        ⟪u, w⟫_ℝ • u = ⟪u, u⟫_ℝ • w := by
      intro u u1 u2 w w1 w2
      by_cases u0 : u = 0
      · simp [u0]
      have f := norm_sq_frame (norm_un h0) (norm_un hn) (norm_un u0) (inner_un hh)
        (inner_un u1) (inner_un u2)
      refine ext_inner_left ℝ fun p => ?_
      have g := f p w
      have i1 : ⟪w, un h⟫_ℝ = 0 := by simp [un, inner_smul_right, real_inner_comm, w1]
      have i2 : ⟪w, un n⟫_ℝ = 0 := by simp [un, inner_smul_right, real_inner_comm, w2]
      rw [i1, i2] at g
      have nu := norm_ne_zero_iff.2 u0
      simp only [un, inner_smul_right] at g ⊢
      rw [g, real_inner_self_eq_norm_sq, real_inner_comm w u]
      field_simp; ring
    have nn : ∀ c : E, ⟪c, n⟫_ℝ ≠ 0 → ⟪n, planar n c⟫_ℝ = 0 := by
      intro c hc
      simp only [planar, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm c n]
      field_simp; ring
    have hhp : ∀ c : E, ⟪h, c⟫_ℝ = 0 → ⟪h, planar n c⟫_ℝ = 0 := by
      intro c hc
      simp only [planar, inner_sub_right, inner_smul_right, hc, hh]; ring
    have := e Y (hhp y hy) (nn y yn) Z (hhp z hz) (nn z zn)
    rw [← this, q]; simp
  have b1 : ⟪s, Y⟫_ℝ = ‖Y‖ ^ 2 := by
    have := congrArg (fun u => ⟪s, u⟫_ℝ) par
    simp only [inner_smul_right, inner_neg_right, pz, real_inner_self_eq_norm_sq] at this
    linarith
  have k := two_mul_ge r s Y
  rw [py, b1] at k
  have p : 0 < ‖Y‖ ^ 2 := by
    rcases (sq_nonneg ‖Y‖).eq_or_lt with h' | h'
    · have : Y = 0 := by simpa using h'.symm
      rw [this, inner_zero_left] at q; norm_num at q
    · exact h'
  unfold Compatible at hc
  nlinarith

/-- **Selection** (math-model 007, "A pairwise compatibility condition"). -/
theorem selection : Selection := by
  classical
  intro V x F v hF r hr hc hf
  have n0 := hF.rays.ne_zero v
  -- the option of a touched base
  have opt : ∀ t, ∃ y, t ∈ F → ¬Untouched x v t → y ∈ t ∧ ⟪x y, x v⟫_ℝ ≠ 0 ∧
      ∀ s ∈ F, Untouched x v s → ⟪x (r s), x y⟫_ℝ ≠ 0 := by
    intro t
    by_cases ht : t ∈ F ∧ ¬Untouched x v t
    swap
    · exact ⟨v, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
    obtain ⟨tF, tT⟩ := ht
    obtain ⟨hb, vt⟩ := hF.misses t tF
    obtain ⟨c3, o⟩ := isBase_iff.1 hb
    unfold Untouched at tT; push Not at tT
    obtain ⟨h, ht, hh⟩ := tT
    obtain ⟨y, z, hy, hz, yz, rfl⟩ : ∃ y z, h ≠ y ∧ h ≠ z ∧ y ≠ z ∧ t = {h, y, z} := by
      have : (t.erase h).card = 2 := by rw [Finset.card_erase_of_mem ht, c3]
      obtain ⟨y, z, yz, e⟩ := Finset.card_eq_two.1 this
      have hy : y ∈ t.erase h := by rw [e]; simp
      have hz : z ∈ t.erase h := by rw [e]; simp
      exact ⟨y, z, (Finset.ne_of_mem_erase hy).symm, (Finset.ne_of_mem_erase hz).symm, yz, by
        rw [← e, Finset.insert_erase ht]⟩
    have ohy := o h (by simp) y (by simp) hy
    have ohz := o h (by simp) z (by simp) hz
    have oyz := o y (by simp) z (by simp) yz
    -- only one ray of a base that misses `v` is orthogonal to `v`
    have one : ∀ p q : V, v ≠ q → ⟪x h, x p⟫_ℝ = 0 → ⟪x h, x q⟫_ℝ = 0 → ⟪x p, x q⟫_ℝ = 0 →
        ⟪x p, x v⟫_ℝ ≠ 0 := by
      intro p q hq e1 e2 e3 e4
      obtain ⟨c, hc⟩ : ∃ c : ℝ, x q = c • x v := by
        refine ⟨⟪x q, x v⟫_ℝ / ‖x v‖ ^ 2, ?_⟩
        have f := norm_sq_frame (norm_un (hF.rays.ne_zero h)) (norm_un (hF.rays.ne_zero p))
          (norm_un n0) (inner_un e1) (inner_un hh) (inner_un e4)
        refine ext_inner_left ℝ fun w => ?_
        have g := f w (x q)
        have i1 : ⟪x q, un (x h)⟫_ℝ = 0 := by simp [un, inner_smul_right, real_inner_comm, e2]
        have i2 : ⟪x q, un (x p)⟫_ℝ = 0 := by simp [un, inner_smul_right, real_inner_comm, e3]
        rw [i1, i2] at g
        have nu := norm_ne_zero_iff.2 n0
        simp only [un, inner_smul_right] at g ⊢
        rw [g]; field_simp; ring
      exact hF.rays.not_parallel v q hq c hc
    have yn := one y z (fun e => vt (by rw [e]; simp)) ohy ohz oyz
    have zn := one z y (fun e => vt (by rw [e]; simp)) ohz ohy (by rw [real_inner_comm]; exact oyz)
    by_cases by' : ∀ s ∈ F, Untouched x v s → ⟪x (r s), x y⟫_ℝ ≠ 0
    · exact ⟨y, fun _ _ => ⟨by simp, yn, by'⟩⟩
    refine ⟨z, fun _ _ => ⟨by simp, zn, fun s sF sU bz => ?_⟩⟩
    push Not at by'
    obtain ⟨s', sF', sU', by'⟩ := by'
    exact not_both n0 (hF.rays.ne_zero h) hh ohy ohz oyz yn zn
      (sU' _ (hr _ sF' sU')) (sU _ (hr _ sF sU)) (hc _ sF' _ sF sU' sU) by' bz
  choose y hy using opt
  let pick : Finset V → V := fun t => if Untouched x v t then r t else y t
  let c : Set V := {a | a = v ∨ ∃ t ∈ F, a = pick t}
  have pv : ∀ t ∈ F, pick t ∈ t ∧ ⟪x (pick t), x v⟫_ℝ ≠ 0 := by
    intro t ht
    by_cases hU : Untouched x v t
    · simp only [pick, hU, ite_true]; exact ⟨hr t ht hU, hU _ (hr t ht hU)⟩
    · simp only [pick, hU, ite_false]; exact ⟨(hy t ht hU).1, (hy t ht hU).2.1⟩
  have pp : ∀ t ∈ F, ∀ s ∈ F, pick t ≠ pick s → ⟪x (pick t), x (pick s)⟫_ℝ ≠ 0 := by
    intro t ht s hs hne
    by_cases hU : Untouched x v t <;> by_cases hU' : Untouched x v s
    · simp only [pick, hU, hU', ite_true]
      exact (hc t ht s hs hU hU').not_orth n0 (hU _ (hr t ht hU)) (hU' _ (hr s hs hU'))
    · simp only [pick, hU, hU', ite_true, ite_false]; exact (hy s hs hU').2.2 t ht hU
    · simp only [pick, hU, hU', ite_true, ite_false]
      rw [real_inner_comm]; exact (hy t ht hU).2.2 s hs hU'
    · simp only [pick, hU, hU', ite_false] at hne ⊢
      exact hF.independent t ht s hs (fun e => hne (by rw [e])) hU hU' _ (hy t ht hU).1 _ (hy s hs hU').1
        (hy t ht hU).2.1 (hy s hs hU').2.1
  have nr : NoRightAngle x c := by
    rintro a (rfl | ⟨t, ht, rfl⟩) b (rfl | ⟨s, hs, rfl⟩) hab
    · exact absurd rfl hab
    · rw [real_inner_comm]; exact (pv s hs).2
    · exact (pv t ht).2
    · exact pp t ht s hs hab
  obtain ⟨t, ht, hm⟩ := hf c nr (Or.inl rfl)
  exact hm _ (pv t ht).1 (Or.inr ⟨t, ht, rfl⟩)

end Independent
