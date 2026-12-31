import FrameCubics.Octant
import FrameCubics.Space

/-! # Families of bases: special rays, private rays, completed frames -/

open scoped InnerProductSpace
open TriangleRules (E)

namespace FrameCubics

variable {V : Type*} {x : V → E} {T : Set (Finset V)} {C : E → E → E → ℝ}

theorem Special.scale (hC : IsCubic C) {a : E} (r : ℝ) (h : Special C a) : Special C (r • a) := by
  by_cases hr : r = 0
  · intro b c _ _ _; rw [hC.smul, hr, zero_mul]
  · refine Special.smul hC (inv_ne_zero hr) ?_
    rwa [smul_smul, inv_mul_cancel₀ hr, one_smul]

/-- In ℝ³ the third axis of a frame is determined by the two others. -/
theorem IsFrame.third {a b c z : E} (h : IsFrame a b c) (h1 : ⟪a, z⟫_ℝ = 0) (h2 : ⟪b, z⟫_ℝ = 0) :
    ∃ r : ℝ, z = r • c := by
  obtain ⟨u, ea, eb, ec⟩ := h.onb
  have na := norm_ne_zero_iff.2 h.ne_a
  have nb := norm_ne_zero_iff.2 h.ne_b
  have nc := norm_ne_zero_iff.2 h.ne_c
  rw [ea, inner_smul_left] at h1
  rw [eb, inner_smul_left] at h2
  refine ⟨⟪u 2, z⟫_ℝ / ‖c‖, ?_⟩
  have e := exp3 u z
  rw [(mul_eq_zero.1 h1).resolve_left (by simpa using h.ne_a), (mul_eq_zero.1 h2).resolve_left (by simpa using h.ne_b)] at e
  rw [e, ec]
  simp [smul_smul, norm_smul, h.ne_c, inner_smul_right]

/-- **Two different frames with value 0 through `v` make `v` special** (067, section 1). -/
theorem special_of_two (hC : IsCubic C) {v a b w : E} (f : IsFrame v a b) (h : C v a b = 0)
    (vw : ⟪v, w⟫_ℝ = 0) (na : ∀ r : ℝ, w ≠ r • a) (nb : ∀ r : ℝ, w ≠ r • b)
    (hw : ∀ z, IsFrame v w z → C v w z = 0) : Special C v := by
  obtain ⟨u, ev, ea, eb⟩ := f.onb
  have nv := norm_ne_zero_iff.2 f.ne_a
  have nna := norm_ne_zero_iff.2 f.ne_b
  have nnb := norm_ne_zero_iff.2 f.ne_c
  have w0 : ⟪u 0, w⟫_ℝ = 0 := by
    rw [ev, inner_smul_left] at vw
    exact (mul_eq_zero.1 vw).resolve_left (by simpa using f.ne_a)
  obtain ⟨β, hβ⟩ : ∃ β, β = ⟪u 1, w⟫_ℝ := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ⟪u 2, w⟫_ℝ := ⟨_, rfl⟩
  have ew := exp3 u w
  rw [w0, ← hβ, ← hγ, zero_smul, zero_add] at ew
  have g0 : γ ≠ 0 := by
    rintro rfl
    apply na (β / ‖a‖)
    rw [ea, smul_smul, norm_smul]
    simp only [u.orthonormal.1 1, norm_norm, mul_one]
    rw [div_mul_cancel₀ _ nna, ew, zero_smul, add_zero]
  have b0 : β ≠ 0 := by
    rintro rfl
    apply nb (γ / ‖b‖)
    rw [eb, smul_smul, norm_smul]
    simp only [u.orthonormal.1 2, norm_norm, mul_one]
    rw [div_mul_cancel₀ _ nnb, ew, zero_smul, zero_add]
  have n01 := onb_ne u (show (0 : Fin 3) ≠ 1 by decide)
  have n02 := onb_ne u (show (0 : Fin 3) ≠ 2 by decide)
  have n12 := onb_ne u (show (1 : Fin 3) ≠ 2 by decide)
  have n21 := onb_ne u (show (2 : Fin 3) ≠ 1 by decide)
  have g : IsFrame v w ((-γ) • u 1 + β • u 2) := by
    refine ⟨f.ne_a, ?_, ?_, vw, ?_, ?_⟩
    · intro e; apply b0; rw [hβ, e, inner_zero_right]
    · intro e
      have := congrArg (fun y => ⟪u 2, y⟫_ℝ) e
      simp [inner_add_right, inner_smul_right, n21] at this
      exact b0 this
    · rw [ev]; simp [inner_add_right, inner_smul_right, inner_smul_left, n01, n02]
    · rw [ew]; simp [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, n12, n21]; ring
  have k := hw _ g
  have c12 : C (u 0) (u 1) (u 2) = 0 := by
    rw [ev, ea, eb, hC.smul, hC.smul2, hC.smul3] at h
    simpa [nv, nna, nnb, f.ne_a, f.ne_b, f.ne_c, norm_smul] using h
  rw [ev, ew, hC.smul] at k
  have k := (mul_eq_zero.1 k).resolve_left nv
  simp only [hC.add2, hC.add3, hC.smul2, hC.smul3] at k
  rw [hC.swap' (u 0) (u 2) (u 1), c12] at k
  have : (β * γ) * (C (u 0) (u 1) (u 1) - C (u 0) (u 2) (u 2)) = 0 := by linear_combination -k
  have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero b0 g0)
  rw [ev]
  exact ((special_iff hC u).2 ⟨c12, by linarith⟩).scale hC _

/-- The labels of a listed basis, with a given member first. -/
theorem Bases.split (hB : Bases x T) {t : Finset V} (ht : t ∈ T) {v : V} (hv : v ∈ t) :
    ∃ a b, v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ (∀ m, m ∈ t ↔ m = v ∨ m = a ∨ m = b) ∧ IsFrame (x v) (x a) (x b) := by
  classical
  obtain ⟨h3, h0, ho⟩ := hB t ht
  have h2 : (t.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, h3]
  obtain ⟨a, b, ab, e⟩ := Finset.card_eq_two.1 h2
  have ha : a ∈ t.erase v := by rw [e]; simp
  have hb : b ∈ t.erase v := by rw [e]; simp
  rw [Finset.mem_erase] at ha hb
  refine ⟨a, b, ha.1.symm, hb.1.symm, ab, fun m => ?_, h0 v hv, h0 a ha.2, h0 b hb.2, ho _ hv _ ha.2 ha.1.symm,
    ho _ hv _ hb.2 hb.1.symm, ho _ ha.2 _ hb.2 ab⟩
  by_cases hm : m = v
  · simp [hm, hv]
  · have : m ∈ t.erase v ↔ m = a ∨ m = b := by rw [e]; simp
    simpa [hm] using this

theorem basePoly_eq {t : Finset V} {v a b : V} (va : v ≠ a) (vb : v ≠ b) (ab : a ≠ b)
    (h : ∀ m, m ∈ t ↔ m = v ∨ m = a ∨ m = b) : basePoly x t = framePoly (x v) (x a) (x b) := by
  classical
  have : t = {v, a, b} := by ext m; rw [h]; simp
  subst this
  ext s
  rw [basePoly, Finset.prod_insert (by simp [va, vb]), Finset.prod_insert (by simp [ab]), Finset.prod_singleton,
    framePoly, mul_assoc]

/-- `C` vanishes on the listed bases. -/
def Vanishes (C : E → E → E → ℝ) (x : V → E) (T : Set (Finset V)) : Prop :=
  ∀ t ∈ T, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, a ≠ b → a ≠ c → b ≠ c → C (x a) (x b) (x c) = 0

/-- A common selection of the zero frames colours the listed bases. -/
theorem IsSelection.colouring (hB : Bases x T) {S : Set E} (hS : IsSelection C S) (hv : Vanishes C x T) :
    IsColouring x T {v | x v ∈ S} := by
  refine ⟨fun v h w h' _ => hS.indep _ h _ h', fun t ht => ?_⟩
  obtain ⟨v, hvt⟩ := Finset.card_pos.1 (by rw [(hB t ht).1]; norm_num : 0 < t.card)
  obtain ⟨a, b, va, vb, ab, hm, f⟩ := hB.split ht hvt
  have ha := (hm a).2 (by simp)
  have hb := (hm b).2 (by simp)
  rcases hS.hits _ _ _ f (hv t ht v hvt a ha b hb va vb ab) with h | h | h
  · exact ⟨v, hvt, h⟩
  · exact ⟨a, ha, h⟩
  · exact ⟨b, hb, h⟩

/-- If only the cubic 0 vanishes on the listed bases, they have full rank. -/
theorem fullRank_of_no_cubic (hB : Bases x T)
    (hker : ∀ C, IsCubic C → IsHarmonic C → Vanishes C x T → ∀ a b c, C a b c = 0) : FullRank x T := by
  classical
  have ch : ∀ t : Finset V, ∃ v a b : E, t ∈ T → basePoly x t = framePoly v a b ∧ IsFrame v a b ∧
      ∀ C, IsCubic C → C v a b = 0 → ∀ p ∈ t, ∀ q ∈ t, ∀ r ∈ t, p ≠ q → p ≠ r → q ≠ r → C (x p) (x q) (x r) = 0 := by
    intro t
    by_cases ht : t ∈ T
    swap
    · exact ⟨0, 0, 0, fun h => absurd h ht⟩
    obtain ⟨v, hvt⟩ := Finset.card_pos.1 (by rw [(hB t ht).1]; norm_num : 0 < t.card)
    obtain ⟨a, b, va, vb, ab, hm, f⟩ := hB.split ht hvt
    refine ⟨x v, x a, x b, fun _ => ⟨basePoly_eq va vb ab hm, f, fun C hC h p hp q hq r hr pq pr qr => ?_⟩⟩
    have h1 : C (x v) (x b) (x a) = 0 := by rw [hC.swap', h]
    have h2 : C (x a) (x v) (x b) = 0 := by rw [hC.swap, h]
    have h3 : C (x a) (x b) (x v) = 0 := by rw [hC.swap', h2]
    have h4 : C (x b) (x v) (x a) = 0 := by rw [hC.swap, h1]
    have h5 : C (x b) (x a) (x v) = 0 := by rw [hC.swap', h4]
    rcases (hm p).1 hp with rfl | rfl | rfl <;> rcases (hm q).1 hq with rfl | rfl | rfl <;>
      rcases (hm r).1 hr with rfl | rfl | rfl <;> first
      | exact absurd rfl pq
      | exact absurd rfl pr
      | exact absurd rfl qr
      | assumption
  choose v a b H using ch
  obtain ⟨h1, n, hn, h2⟩ := span_of_no_cubic T v a b (fun t ht => (H t ht).2.1) fun C hC hh h =>
    hker C hC hh fun t ht => (H t ht).2.2 C hC (h t ht)
  refine ⟨?_, n, hn, ?_⟩
  · rw [← h1]; exact congrArg _ (Set.image_congr fun t ht => (H t ht).1)
  · have : (fun i => basePoly x (n i)) = fun j => framePoly (v (n j)) (a (n j)) (b (n j)) :=
      funext fun j => (H _ (hn j)).1
    rw [this]; exact h2

/-! ### Private rays -/

/-- The label lies in a listed basis. -/
def Covered (T : Set (Finset V)) (v : V) : Prop := ∃ t ∈ T, v ∈ t

/-- Every covered ray perpendicular to `v` lies on one of the two other rays of `t`. -/
def PrivateIn (x : V → E) (T : Set (Finset V)) (t : Finset V) (v : V) : Prop :=
  ∀ w, Covered T w → ⟪x v, x w⟫_ℝ = 0 → ∃ m ∈ t, m ≠ v ∧ ∃ r : ℝ, x w = r • x m

/-- The union of the three lines of a basis. -/
def lines (x : V → E) (t : Finset V) : Set E := {y | ∃ m ∈ t, ∃ r : ℝ, y = r • x m}

theorem lines_sub (hB : Bases x T) {t t' : Finset V} (ht : t ∈ T) (ht' : t' ∈ T) {v m w m' : V}
    (hv : v ∈ t) (hm : m ∈ t) (mv : m ≠ v) (hw : w ∈ t') (hm' : m' ∈ t') (_ : m' ≠ w)
    {r r' : ℝ} (e : x w = r • x m) (e' : x v = r' • x m') : lines x t' ⊆ lines x t := by
  have v0 := (hB t ht).2.1 v hv
  have w0 := (hB t' ht').2.1 w hw
  have r0 : r ≠ 0 := by rintro rfl; exact w0 (by rw [e, zero_smul])
  have r0' : r' ≠ 0 := by rintro rfl; exact v0 (by rw [e', zero_smul])
  rintro _ ⟨p, hp, s, rfl⟩
  by_cases pw : p = w
  · exact ⟨m, hm, s * r, by rw [pw, e, smul_smul]⟩
  by_cases pm : p = m'
  · exact ⟨v, hv, s * r'⁻¹, by rw [pm, e', smul_smul, mul_assoc, inv_mul_cancel₀ r0', mul_one]⟩
  obtain ⟨a, b, va, vb, ab, hM, f⟩ := hB.split ht hv
  have o := (hB t' ht').2.2
  have o1 : ⟪x m, x p⟫_ℝ = 0 := by
    have := o w hw p hp (Ne.symm pw)
    rw [e, inner_smul_left] at this
    exact (mul_eq_zero.1 this).resolve_left (by simpa using r0)
  have o2 : ⟪x v, x p⟫_ℝ = 0 := by
    rw [e', inner_smul_left, o m' hm' p hp (Ne.symm pm), mul_zero]
  rcases (hM m).1 hm with h | h | h
  · exact absurd h mv
  · subst h
    obtain ⟨q, hq⟩ := f.third o2 o1
    exact ⟨b, (hM b).2 (by simp), s * q, by rw [hq, smul_smul]⟩
  · subst h
    obtain ⟨q, hq⟩ := f.rotate.swap.rotate.rotate.third o2 o1
    exact ⟨a, (hM a).2 (by simp), s * q, by rw [hq, smul_smul]⟩

open Classical in
/-- If every listed basis has a private ray there is a colouring. -/
theorem colouring_of_private (hB : Bases x T) (h : ∀ t ∈ T, ∃ v ∈ t, PrivateIn x T t v) :
    ∃ c, IsColouring x T c := by
  have ex : ∀ t : Finset V, ∃ y : E, t ∈ T → ∃ t' ∈ T, lines x t' = lines x t ∧ ∃ v ∈ t', PrivateIn x T t' v ∧ y = x v := by
    intro t
    by_cases ht : t ∈ T
    · obtain ⟨v, hv, hp⟩ := h t ht
      exact ⟨x v, fun _ => ⟨t, ht, rfl, v, hv, hp, rfl⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  -- the choice depends on the three lines only
  let P : Set E → E → Prop := fun K y => ∃ t' ∈ T, lines x t' = K ∧ ∃ v ∈ t', PrivateIn x T t' v ∧ y = x v
  let φ : Set E → E := fun K => if h : ∃ y, P K y then h.choose else 0
  have hφ : ∀ t ∈ T, P (lines x t) (φ (lines x t)) := by
    intro t ht
    obtain ⟨y, hy⟩ := ex t
    have hP : ∃ y, P (lines x t) y := ⟨y, hy ht⟩
    simp only [φ, dite_eq_left hP]
    exact hP.choose_spec
  refine ⟨{v | ∃ t ∈ T, v ∈ t ∧ ∃ r : ℝ, r ≠ 0 ∧ φ (lines x t) = r • x v}, ?_, ?_⟩
  · rintro v ⟨t, ht, hv, r, r0, e⟩ w ⟨s, hs, hw, q, q0, e'⟩ - o
    obtain ⟨t', ht', l1, v', hv', p1, f1⟩ := hφ t ht
    obtain ⟨s', hs', l2, w', hw', p2, f2⟩ := hφ s hs
    have o' : ⟪x v', x w'⟫_ℝ = 0 := by
      rw [← f1, ← f2, e, e', inner_smul_left, inner_smul_right, o, mul_zero, mul_zero]
    obtain ⟨m, hm, mv, a, ea⟩ := p1 w' ⟨s', hs', hw'⟩ o'
    obtain ⟨m', hm', mw, b, eb⟩ := p2 v' ⟨t', ht', hv'⟩ (by rw [real_inner_comm]; exact o')
    have L : lines x t = lines x s := by
      rw [← l1, ← l2]
      exact Set.Subset.antisymm (lines_sub hB hs' ht' hw' hm' mw hv' hm mv eb ea)
        (lines_sub hB ht' hs' hv' hm mv hw' hm' mw ea eb)
    rw [L, f2] at f1
    rw [← f1] at o'
    exact (hB s' hs').2.1 w' hw' (inner_self_eq_zero.1 o')
  · intro t ht
    obtain ⟨t', ht', l1, v', hv', -, f1⟩ := hφ t ht
    have mem : x v' ∈ lines x t := by rw [← l1]; exact ⟨v', hv', 1, by rw [one_smul]⟩
    obtain ⟨m, hm, r, e⟩ := mem
    refine ⟨m, hm, t, ht, hm, r, ?_, by rw [f1, e]⟩
    rintro rfl
    exact (hB t' ht').2.1 v' hv' (by rw [e, zero_smul])

end FrameCubics
