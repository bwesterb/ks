import ThreeCuts.Statement
import TwoHighStars.Pair
import CommonMate.Main

/-!
# Any orthonormal frame: right angles to an axis, and the frame of two nonorthogonal rays

`perp_iff`: which rays are at a right angle to an axis that may be external; `untouched_dir`: the untouched bases of an axis in both languages;
`exists_frame`: the frame of section 2 for any two different nonorthogonal rays of any system.
-/

set_option linter.unusedSectionVars false
set_option linter.deprecated false

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne
open SixResidual hiding mult FourteenInterior
open SevenApart30
open TwoThreefold CommonMate
open TwoHighStars (Geo sides triples Full ax full_ks full_placed ax_line inl_ax geo)

namespace ThreeCuts

open Place

variable {V : Type} [Fintype V] {x : V → E} {e : Fin 3 → E}

local notation "𝔾" => orthGraph x

lemma adj_mem {t : Finset V} (ht : t ∈ bases 𝔾) {u v : V} (hu : u ∈ t) (hv : v ∈ t) (h : u ≠ v) : (𝔾).Adj u v := (mem_bases.1 ht).1 u hu v hv h

/-- **The rays at a right angle to the axis `i`**, which may be external. -/
lemma perp_iff (h : IsKS x) (he : Orthonormal ℝ e) (i : Fin 3) (v : V) :
    ⟪e i, x v⟫_ℝ = 0 ↔ (∃ j, j ≠ i ∧ placeOf x e v = axis j) ∨ ∃ s, placeOf x e v = plane i s := by
  have P := full_placed h he
  have a := adj_axis (ks_rays (full_ks h he)) ax_line i (Sum.inl v)
  have a : (orthGraph (Full x e)).Adj (ax x e i) (Sum.inl v) ↔ ⟪e i, x v⟫_ℝ = 0 := a
  rw [← a, P.axis_adj i]
  exact or_congr (exists_congr fun j => and_congr_right' (inl_ax h he j v).symm) Iff.rfl

/-- A ray on the line of `e i` is the axis `i`. -/
lemma axis_of_line (h : IsKS x) (he : Orthonormal ℝ e) {i : Fin 3} {v : V} {r : ℝ} (hr : x v = r • e i) : placeOf x e v = axis i :=
   place_of_ax (ax_of_onLine he (h.ne_zero v) ⟨r, hr⟩)

/-- The untouched bases of an axis. -/
lemma untouched_dir (h : IsKS x) (he : Orthonormal ℝ e) (i : Fin 3) :
    TwoHighStars.untouched 𝔾 (placeOf x e) i = QuadrantSwitches.untouched x (QuadrantSwitches.allBases x) (e i) := by
  ext t
  rw [QuadrantSwitches.mem_untouched]
  unfold TwoHighStars.untouched
  rw [Finset.mem_filter]
  refine and_congr_right fun ht => ⟨fun k v hv o => ?_, fun k v hv => ?_⟩
  · rcases (perp_iff h he i v).1 o with ⟨j, -, hj⟩ | ⟨s, hs⟩
    exacts [(k v hv).1 j hj, (k v hv).2 s hs]
  · refine ⟨fun j hj => ?_, fun s hs => k v hv ((perp_iff h he i v).2 (Or.inr ⟨s, hs⟩))⟩
    by_cases e' : j = i
    · subst e'
      obtain ⟨w, hw, wv, -⟩ := third ht v v
      refine k w hw ((perp_iff h he j w).2 ?_)
      exact ((geo h he).axis_adj j v hj w).1 (adj_mem ht hv hw wv.symm)
    · exact k v hv ((perp_iff h he i v).2 (Or.inl ⟨j, e', hj⟩))

/-- **The frame of section 2** for any two different nonorthogonal rays: `a` on the axis 0, `b` in the plane 2; the axis 2 is their common perpendicular. -/
theorem exists_frame (h : IsKS x) {a b : V} (ne : a ≠ b) (apart : ¬(𝔾).Adj a b) : ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ placeOf x e a = axis 0 ∧
    ∃ s, placeOf x e b = plane 2 s := by
  have hx := ks_rays h
  let n := TriangleRules.cross (x a) (x b)
  have n0 : n ≠ 0 := fun h0 => by
    obtain ⟨r, hr⟩ := parallel_of_cross (hx.ne_zero a) h0
    exact h.not_parallel a b ne r hr
  let f : Fin 3 → E := ![x a, TriangleRules.cross n (x a), n]
  have na : ⟪x a, n⟫_ℝ = 0 := inner_cross_left _ _
  have nb : ⟪x b, n⟫_ℝ = 0 := inner_cross_right _ _
  have h0 : ∀ i, f i ≠ 0 := by
    intro i
    fin_cases i
    · exact hx.ne_zero a
    · intro h0
      obtain ⟨r, hr⟩ := parallel_of_cross n0 h0
      rw [hr, real_inner_smul_left] at na
      rcases mul_eq_zero.1 na with h | h
      · exact hx.ne_zero a (by rw [hr, h, zero_smul])
      · exact n0 (inner_self_eq_zero.1 h)
    · exact n0
  have ho : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0 := by
    have o1 : ⟪x a, TriangleRules.cross n (x a)⟫_ℝ = 0 := inner_cross_right _ _
    have o2 : ⟪n, TriangleRules.cross n (x a)⟫_ℝ = 0 := inner_cross_left _ _
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact o1
      | exact na
      | exact o2
      | (rw [real_inner_comm]; first | exact o1 | exact na | exact o2)
  have he := unit_orthonormal h0 ho
  have la : OnLine x (unit f 0) a := (unit_onLine h0).2 ⟨1, (one_smul _ _).symm⟩
  have pa : placeOf x (unit f) a = axis 0 := place_of_ax (ax_of_onLine he (hx.ne_zero a) la)
  refine ⟨unit f, he, pa, ?_⟩
  have o : ⟪unit f 2, x b⟫_ℝ = 0 := by
    change ⟪‖n‖⁻¹ • n, x b⟫_ℝ = 0
    rw [real_inner_smul_left, real_inner_comm, nb, mul_zero]
  rcases (perp_iff h he 2 b).1 o with ⟨j, hj, hb⟩ | h'
  · exfalso
    have g := geo h he
    by_cases j0 : j = 0
    · subst j0; exact ne (g.axis_one 0 a b pa hb)
    · exact apart ((g.axis_axis pa hb).2 (Ne.symm j0))
  · exact h'

end ThreeCuts
