import Hinges.Blocks

/-! # Section 4 of 079: the hinges span three-space, also after leaving one out -/

open Matrix

namespace Hinges

variable {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {x : V → Fin 3 → F}
  {D : Derivation ℤ F F}

/-- Two points at one ray differ by a multiple of the ray, and not at all if the ray is no hinge. -/
theorem junction (hu : UnitRays x) (hd : Distinct x) {n : Fin 3 → F} {v y z : V} (hy : (perp x).Adj v y)
    (hz : (perp x).Adj v z) (hn : Hinge x D v → n ⬝ᵥ x v = 0) : n ⬝ᵥ (vel x D v y - vel x D v z) = 0 := by
  by_cases e : vel x D v y = vel x D v z
  · rw [e, sub_self, dotProduct_zero]
  · rw [line_diff hu hy hz, dotProduct_smul, hn ((hinge_iff hu hd v).2 ⟨y, z, hy, hz, e⟩), smul_zero]

/-- Along a walk through vertices with `Q`, the velocity changes only by multiples of hinges with `Q`. -/
theorem diff_perp (hu : UnitRays x) (hd : Distinct x) (Q : V → Prop) {n : Fin 3 → F}
    (hn : ∀ h, Hinge x D h → Q h → n ⬝ᵥ x h = 0) {s t : V}
    (hw : Relation.ReflTransGen (fun u v => (perp x).Adj u v ∧ Q v) s t) :
    Q s → ∀ s', (perp x).Adj s s' → ∀ t', (perp x).Adj t t' → n ⬝ᵥ (vel x D s s' - vel x D t t') = 0 := by
  induction hw using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hQ s' hs t' ht
    exact junction hu hd hs ht fun h => hn _ h hQ
  | @head a c h _ ih =>
    intro hQ s' hs t' ht
    have e1 := junction (n := n) hu hd hs h.1 fun h' => hn _ h' hQ
    have e2 := ih h.2 a h.1.symm t' ht
    rw [← vel_symm hu h.1] at e2
    have : vel x D a s' - vel x D t t' = (vel x D a s' - vel x D a c) + (vel x D a c - vel x D t t') := by abel
    rw [this, dotProduct_add, e1, e2, add_zero]

/-- If `u`, `w` are orthogonal to `n`, then `u × w` is parallel to `n`. -/
theorem cross_par {n u w : Fin 3 → F} (h1 : n ⬝ᵥ u = 0) (h2 : n ⬝ᵥ w = 0) :
    (n ⬝ᵥ n) • (u ⨯₃ w) = (n ⬝ᵥ (u ⨯₃ w)) • n := by
  have e := bac n n (u ⨯₃ w)
  have e' : n ⨯₃ (u ⨯₃ w) = 0 := by rw [bac, h1, h2]; simp
  have h0 : n ⨯₃ (0 : Fin 3 → F) = 0 := by simp
  rw [e', h0] at e
  exact (sub_eq_zero.1 e.symm).symm

/-- **The hinges do not lie in a plane.** -/
theorem plane (hm : Moving x D) {n : Fin 3 → F} (hn : ∀ h, Hinge x D h → n ⬝ᵥ x h = 0) : n = 0 := by
  by_contra hn0
  have hnn : n ⬝ᵥ n ≠ 0 := fun h => hn0 (eq_zero_of_dot_self h)
  have hu := hm.unit
  have hd := hm.distinct
  -- all differences of velocity points are orthogonal to `n`
  have dif : ∀ s s' t t', (perp x).Adj s s' → (perp x).Adj t t' → n ⬝ᵥ (vel x D s s' - vel x D t t') = 0 :=
    fun s s' t t' hs ht => diff_perp hu hd (fun _ => True) (fun h hh _ => hn h hh) (conn_walk hm.conn s t) trivial
      s' hs t' ht
  -- the inner products of the hinges are constant
  have con : ∀ u w, Hinge x D u → Hinge x D w → D (x u ⬝ᵥ x w) = 0 := by
    intro u w hhu hhw
    obtain ⟨u', hu'⟩ := hm.nbr u
    obtain ⟨w', hw'⟩ := hm.nbr w
    rw [D_dot, (vel_spec (D := D) hu hu').1, (vel_spec (D := D) hu hw').1, cross_dot (vel x D u u') (x u) (x w),
      dot_cross (vel x D w w') (x u) (x w)]
    have e := congrArg (fun t => (vel x D u u' - vel x D w w') ⬝ᵥ t) (cross_par (hn u hhu) (hn w hhw))
    simp only [dotProduct_smul, smul_eq_mul] at e
    rw [dotProduct_comm (vel x D u u' - vel x D w w') n, dif u u' w w' hu' hw', mul_zero] at e
    have := (mul_eq_zero.1 e).resolve_left hnn
    rw [sub_dotProduct] at this
    linarith
  -- one block, two of its hinges: they move every hinge
  obtain ⟨a, b, c, d, hab, hcd, ne⟩ := two_edges hm
  obtain ⟨m, hmp, m', hmp', nm, hh, hh'⟩ := two_hinges hm ⟨a, b, hab, rfl⟩
  have mov : ∀ z, Hinge x D z → Dv D (x z) = vel x D a b ⨯₃ x z := by
    intro z hz
    refine rot_of_coplanar (block_rot hu hmp) (block_rot hu hmp') (hd m m' nm) ?_ (con m z hh hz) (con m' z hh' hz)
    have e := congrArg (fun t => x z ⬝ᵥ t) (cross_par (hn m hh) (hn m' hh'))
    simp only [dotProduct_smul, smul_eq_mul] at e
    rw [dotProduct_comm (x z) n, hn z hz, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_left hnn
  -- so every block has the same point
  have all : ∀ s s', (perp x).Adj s s' → vel x D s s' = vel x D a b := by
    intro s s' hs
    obtain ⟨z, hz, z', hz', nz, hhz, hhz'⟩ := two_hinges hm ⟨s, s', hs, rfl⟩
    exact rot_unique ((block_rot hu hz).symm.trans (mov z hhz)) ((block_rot hu hz').symm.trans (mov z' hhz'))
      (hd z z' nz)
  exact ne (all c d hcd).symm

theorem span : SpanTheorem := by
  intro F V _ _ _ x D hm h₀ n hn
  apply plane hm
  intro h hh
  by_cases e : h = h₀
  · subst e
    obtain ⟨y, z, hy, hz, ne⟩ := (hinge_iff hm.unit hm.distinct h).1 hh
    have d := diff_perp hm.unit hm.distinct (fun v => v ≠ h) (fun g hg hne => hn g hg hne)
      (avoid_walk hm.two hy.1.symm hz.1.symm) hy.1.symm h hy.symm h hz.symm
    rw [← vel_symm hm.unit hy, ← vel_symm hm.unit hz, line_diff hm.unit hy hz, dotProduct_smul, smul_eq_mul] at d
    refine (mul_eq_zero.1 d).resolve_left fun h0 => ne ?_
    have := line_diff (D := D) hm.unit hy hz
    rw [h0, zero_smul] at this
    exact sub_eq_zero.1 this
  · exact hn h hh e

theorem four : FourTheorem := by
  intro F V _ _ _ x D hm a b c
  by_contra hcon
  push Not at hcon
  have key : ∀ h, Hinge x D h → h ≠ a → h = b ∨ h = c := by
    intro h hh ha
    by_contra hbc
    push Not at hbc
    exact hbc.2 (hcon h hh ha hbc.1)
  by_cases e : b = c
  · obtain ⟨w, hw⟩ := hm.nbr b
    have h0 := span x D hm a (x w) fun h hh ha => by
      rcases key h hh ha with rfl | rfl
      · rw [dotProduct_comm]; exact hw.2
      · rw [dotProduct_comm, ← e]; exact hw.2
    have := hm.unit w
    rw [h0] at this
    simp at this
  · refine hm.distinct b c e (span x D hm a _ fun h hh ha => ?_)
    rcases key h hh ha with rfl | rfl
    · rw [dotProduct_comm]; exact dot_self_cross _ _
    · rw [dotProduct_comm]; exact dot_cross_self _ _

theorem velocity_span : VelocitySpanTheorem := by
  intro F V _ _ _ x D hm n hn
  apply plane hm
  intro h hh
  obtain ⟨y, z, hy, hz, ne⟩ := (hinge_iff hm.unit hm.distinct h).1 hh
  have d := hn h y h z hy hz
  rw [line_diff hm.unit hy hz, dotProduct_smul, smul_eq_mul] at d
  refine (mul_eq_zero.1 d).resolve_left fun h0 => ne ?_
  have := line_diff (D := D) hm.unit hy hz
  rw [h0, zero_smul] at this
  exact sub_eq_zero.1 this

/-- From "no nonzero vector is orthogonal to `S`" to "`S` spans". -/
theorem span_eq_top {S : Set (Fin 3 → F)} (h : ∀ n : Fin 3 → F, (∀ v ∈ S, n ⬝ᵥ v = 0) → n = 0) :
    Submodule.span F S = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have rep : ∀ v : Fin 3 → F, f v = (fun i => f (Pi.single i 1)) ⬝ᵥ v := by
    intro v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 + v 2 • Pi.single 2 1 := by
      ext i; fin_cases i <;> simp
    conv_lhs => rw [hv]
    simp [dotProduct, Fin.sum_univ_three, mul_comm]
  have h0 := h (fun i => f (Pi.single i 1)) fun v hv => by
    rw [← rep]; exact hf (Submodule.subset_span hv)
  exact hf0 (LinearMap.ext fun v => by rw [rep, h0]; simp)

theorem span' : SpanTheorem' := by
  intro F V _ _ _ x D hm h₀
  apply span_eq_top
  intro n hn
  exact span x D hm h₀ n fun h hh hne => hn _ ⟨h, ⟨hh, hne⟩, rfl⟩

end Hinges
