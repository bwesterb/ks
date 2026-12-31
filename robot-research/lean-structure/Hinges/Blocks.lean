import Hinges.Velocity

/-! # Sections 2 and 3 of 079: blocks, their hinges, no triangle of blocks -/

open Matrix

namespace Hinges

variable {F V : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {x : V → Fin 3 → F}
  {D : Derivation ℤ F F}

/-- A vector orthogonal to `a`, `b` and `a × b ≠ 0` is zero. -/
theorem eq_zero_of_perp {a b w : Fin 3 → F} (h1 : w ⬝ᵥ a = 0) (h2 : w ⬝ᵥ b = 0) (h3 : w ⬝ᵥ (a ⨯₃ b) = 0)
    (hab : a ⨯₃ b ≠ 0) : w = 0 := by
  have e1 : (a ⨯₃ b) ⨯₃ w = 0 := by rw [cross_swap, bac, h1, h2]; simp
  have e2 := bac (a ⨯₃ b) (a ⨯₃ b) w
  have h0 : (a ⨯₃ b) ⨯₃ (0 : Fin 3 → F) = 0 := by simp
  rw [e1, h0, dotProduct_comm (a ⨯₃ b) w, h3, zero_smul, zero_sub] at e2
  have hc : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) ≠ 0 := fun h => hab (eq_zero_of_dot_self h)
  have := neg_eq_zero.1 e2.symm
  exact (smul_eq_zero.1 this).resolve_left hc

/-- If `a` and `b` are moved by the rotation `p`, and `z` is in their plane with constant inner products with
both, then `z` is moved by `p` too. -/
theorem rot_of_coplanar {a b z p : Fin 3 → F} (ha : Dv D a = p ⨯₃ a) (hb : Dv D b = p ⨯₃ b) (hab : a ⨯₃ b ≠ 0)
    (hz : z ⬝ᵥ (a ⨯₃ b) = 0) (h1 : D (a ⬝ᵥ z) = 0) (h2 : D (b ⬝ᵥ z) = 0) : Dv D z = p ⨯₃ z := by
  have key : ∀ c : Fin 3 → F, Dv D c = p ⨯₃ c → D (c ⬝ᵥ z) = 0 → (Dv D z - p ⨯₃ z) ⬝ᵥ c = 0 := by
    intro c hc h
    rw [D_dot, hc, cross_dot p c z] at h
    rw [sub_dotProduct, dotProduct_comm (Dv D z) c, cross_dot p z c, cross_swap z c, dotProduct_neg]
    linarith
  have h3 : D ((a ⨯₃ b) ⬝ᵥ z) = 0 := by rw [dotProduct_comm, hz]; simp
  exact sub_eq_zero.1 (eq_zero_of_perp (key a ha h1) (key b hb h2) (key _ (rot_cross ha hb) h3) hab)

/-! ### Blocks -/

theorem block_rot (hu : UnitRays x) {p : Fin 3 → F} {v : V} (hv : v ∈ Block x D p) : Dv D (x v) = p ⨯₃ x v := by
  obtain ⟨w, hw, rfl⟩ := hv
  exact (vel_spec hu hw).1

theorem block_edge (hu : UnitRays x) {p : Fin 3 → F} {u w : V} (h1 : u ∈ Block x D p) (h2 : w ∈ Block x D p)
    (h : (perp x).Adj u w) : vel x D u w = p :=
  vel_eq hu h (block_rot hu h1) (block_rot hu h2)

theorem block_const (hu : UnitRays x) {p : Fin 3 → F} {u w : V} (h1 : u ∈ Block x D p) (h2 : w ∈ Block x D p) :
    D (x u ⬝ᵥ x w) = 0 :=
  D_dot_rot D (block_rot hu h1) (block_rot hu h2)

theorem block_inter (hu : UnitRays x) (hd : Distinct x) {p q : Fin 3 → F} {u w : V} (hup : u ∈ Block x D p)
    (huq : u ∈ Block x D q) (hwp : w ∈ Block x D p) (hwq : w ∈ Block x D q) (ne : u ≠ w) : p = q :=
  rot_unique ((block_rot hu hup).symm.trans (block_rot hu huq)) ((block_rot hu hwp).symm.trans (block_rot hu hwq))
    (hd u w ne)

theorem block_hinge (hu : UnitRays x) (hd : Distinct x) {p q : Fin 3 → F} {u : V} (hp : u ∈ Block x D p)
    (hq : u ∈ Block x D q) (ne : p ≠ q) : Hinge x D u := by
  obtain ⟨y, hy, ey⟩ := hp
  obtain ⟨z, hz, ez⟩ := hq
  exact (hinge_iff hu hd u).2 ⟨y, z, hy, hz, by rw [ey, ez]; exact ne⟩

theorem hinge_blocks (hu : UnitRays x) (hd : Distinct x) {u : V} (h : Hinge x D u) :
    ∃ p q, p ≠ q ∧ u ∈ Block x D p ∩ Block x D q := by
  obtain ⟨y, z, hy, hz, ne⟩ := (hinge_iff hu hd u).1 h
  exact ⟨_, _, ne, ⟨y, hy, rfl⟩, ⟨z, hz, rfl⟩⟩

theorem block : BlockTheorem := by
  intro F V _ _ _ x D hu hd
  refine ⟨fun p u h1 w h2 h => block_edge hu h1 h2 h, fun p u h1 w h2 => block_const hu h1 h2,
    fun p q ne u h1 w h2 => ?_, fun p q ne u h => block_hinge hu hd h.1 h.2 ne, fun u h => hinge_blocks hu hd h⟩
  by_contra h
  exact ne (block_inter hu hd h1.1 h1.2 h2.1 h2.2 h)

/-! ### Walks -/

/-- Along a walk through vertices with `Q`, from an edge of velocity `p` to an edge of another velocity, some
vertex of the walk is a hinge in the block of `p`. -/
theorem first_change (hu : UnitRays x) (hd : Distinct x) (Q : V → Prop) {p : Fin 3 → F} {s t : V}
    (hw : Relation.ReflTransGen (fun u v => (perp x).Adj u v ∧ Q v) s t) :
    Q s → ∀ s', (perp x).Adj s s' → vel x D s s' = p → ∀ t', (perp x).Adj t t' → vel x D t t' ≠ p →
      ∃ m, Q m ∧ m ∈ Block x D p ∧ Hinge x D m := by
  induction hw using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hQ s' hs es t' ht et
    exact ⟨t, hQ, ⟨s', hs, es⟩, (hinge_iff hu hd t).2 ⟨s', t', hs, ht, by rw [es]; exact fun e => et e.symm⟩⟩
  | @head a c h _ ih =>
    intro hQ s' hs es t' ht et
    by_cases e : vel x D a c = p
    · exact ih h.2 a h.1.symm ((vel_symm hu h.1.symm).trans e) t' ht et
    · exact ⟨a, hQ, ⟨s', hs, es⟩, (hinge_iff hu hd a).2 ⟨s', c, hs, h.1, by rw [es]; exact fun e' => e e'.symm⟩⟩

theorem conn_walk (hc : (perp x).Connected) (s t : V) :
    Relation.ReflTransGen (fun u v => (perp x).Adj u v ∧ True) s t := by
  have r := (SimpleGraph.reachable_iff_reflTransGen s t).1 (hc.preconnected s t)
  induction r with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h, trivial⟩

theorem lift_aux {G : SimpleGraph V} {h : V} {a b : ({h}ᶜ : Set V)}
    (r : Relation.ReflTransGen (G.induce {h}ᶜ).Adj a b) :
    Relation.ReflTransGen (fun u v => G.Adj u v ∧ v ≠ h) (a : V) (b : V) := by
  induction r with
  | refl => exact .refl
  | @tail b c _ hbc ih => exact ih.tail ⟨hbc, c.2⟩

theorem avoid_walk (h2 : TwoConnected (perp x)) {h s t : V} (hs : s ≠ h) (ht : t ≠ h) :
    Relation.ReflTransGen (fun u v => (perp x).Adj u v ∧ v ≠ h) s t := by
  have r := (h2 h).preconnected ⟨s, by simpa using hs⟩ ⟨t, by simpa using ht⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at r
  exact lift_aux r

/-! ### Two blocks, two hinges in every block -/

theorem two_edges (hm : Moving x D) : ∃ a b c d, (perp x).Adj a b ∧ (perp x).Adj c d ∧ vel x D a b ≠ vel x D c d := by
  obtain ⟨u, w, h⟩ := hm.moves
  obtain ⟨a, ha⟩ := hm.nbr u
  obtain ⟨c, hc⟩ := hm.nbr w
  refine ⟨u, a, w, c, ha, hc, fun e => h ?_⟩
  have h1 := (vel_spec (D := D) hm.unit ha).1
  have h2 := (vel_spec (D := D) hm.unit hc).1
  rw [e] at h1
  exact D_dot_rot D h1 h2

theorem other_edge (hm : Moving x D) (p : Fin 3 → F) : ∃ c d, (perp x).Adj c d ∧ vel x D c d ≠ p := by
  obtain ⟨a, b, c, d, hab, hcd, ne⟩ := two_edges hm
  by_cases h : vel x D a b = p
  · exact ⟨c, d, hcd, fun e => ne (h.trans e.symm)⟩
  · exact ⟨a, b, hab, h⟩

theorem two_hinges (hm : Moving x D) {p : Fin 3 → F} (hp : (Block x D p).Nonempty) :
    ∃ u ∈ Block x D p, ∃ w ∈ Block x D p, u ≠ w ∧ Hinge x D u ∧ Hinge x D w := by
  obtain ⟨a, b, hab, e⟩ := hp
  obtain ⟨c, d, hcd, ne⟩ := other_edge hm p
  obtain ⟨m, -, hmp, hmh⟩ := first_change hm.unit hm.distinct (fun _ => True) (conn_walk hm.conn a c) trivial b hab e
    d hcd ne
  -- a second walk, avoiding `m`
  obtain ⟨s, s', hs, es, hsm⟩ : ∃ s s', (perp x).Adj s s' ∧ vel x D s s' = p ∧ s ≠ m := by
    by_cases h : a = m
    · exact ⟨b, a, hab.symm, (vel_symm hm.unit hab.symm).trans e, fun h' => hab.1 (h.trans h'.symm)⟩
    · exact ⟨a, b, hab, e, h⟩
  obtain ⟨t, t', ht, et, htm⟩ : ∃ t t', (perp x).Adj t t' ∧ vel x D t t' ≠ p ∧ t ≠ m := by
    by_cases h : c = m
    · exact ⟨d, c, hcd.symm, fun e' => ne ((vel_symm hm.unit hcd).trans e'), fun h' => hcd.1 (h.trans h'.symm)⟩
    · exact ⟨c, d, hcd, ne, h⟩
  obtain ⟨m', hm', hmp', hmh'⟩ := first_change hm.unit hm.distinct (fun v => v ≠ m) (avoid_walk hm.two hsm htm) hsm
    s' hs es t' ht et
  exact ⟨m, hmp, m', hmp', fun h => hm' h.symm, hmh, hmh'⟩

theorem two_hinges_thm : TwoHingesTheorem := by
  intro F V _ _ _ x D hm
  refine ⟨?_, fun p hp => two_hinges hm hp⟩
  obtain ⟨a, b, c, d, hab, hcd, ne⟩ := two_edges hm
  exact ⟨_, _, ne, ⟨a, b, hab, rfl⟩, ⟨c, d, hcd, rfl⟩⟩

/-! ### No triangle of blocks -/

theorem no_triangle : NoTriangleTheorem := by
  intro F V _ _ _ x D hu hd a b c hab hbc hac u v w huv hvw huw hU hV hW
  -- the differences of the three points are multiples of the three rays
  have par : ∀ (p q : Fin 3 → F) (r : V), r ∈ Block x D p → r ∈ Block x D q → p - q = (x r ⬝ᵥ (p - q)) • x r := by
    intro p q r hp hq
    apply eq_smul_of_cross (hu r)
    rw [cross_swap, map_sub, LinearMap.sub_apply, ← block_rot hu hp, ← block_rot hu hq, sub_self, neg_zero]
  have e1 := par a b u hU.1 hU.2
  have e2 := par b c v hV.1 hV.2
  have e3 := par c a w hW.1 hW.2
  have hγ : x w ⬝ᵥ (c - a) ≠ 0 := by
    intro h
    rw [h, zero_smul] at e3
    exact hac (sub_eq_zero.1 e3).symm
  -- so `w` is in the plane of `u` and `v`
  have hz : x w ⬝ᵥ (x u ⨯₃ x v) = 0 := by
    have s : (a - b) + (b - c) + (c - a) = 0 := by abel
    rw [e1, e2, e3] at s
    have := congrArg (fun t => t ⬝ᵥ (x u ⨯₃ x v)) s
    simp only [add_dotProduct, smul_dotProduct, dot_self_cross, dot_cross_self, smul_zero, zero_add,
      zero_dotProduct, smul_eq_mul, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hγ
  have hw : Dv D (x w) = b ⨯₃ x w :=
    rot_of_coplanar (block_rot hu hU.2) (block_rot hu hV.1) (hd u v huv) hz (block_const hu hU.1 hW.2)
      (block_const hu hV.2 hW.1)
  exact hbc (rot_unique ((block_rot hu hV.1).symm.trans (block_rot hu hV.2)) (hw.symm.trans (block_rot hu hW.1))
    (hd v w hvw))

/-- A block contains at most half the hinges. -/
theorem half : HalfTheorem := by
  intro F V _ _ _ x D hm p
  classical
  have ex : ∀ u, u ∈ Block x D p → Hinge x D u →
      ∃ g, Hinge x D g ∧ g ∉ Block x D p ∧ ∃ q, q ≠ p ∧ u ∈ Block x D q ∧ g ∈ Block x D q := by
    intro u hu hh
    obtain ⟨p₁, p₂, ne, h1, h2⟩ := hinge_blocks hm.unit hm.distinct hh
    obtain ⟨q, hq, huq⟩ : ∃ q, q ≠ p ∧ u ∈ Block x D q := by
      by_cases h : p₁ = p
      · exact ⟨p₂, fun e => ne (h.trans e.symm), h2⟩
      · exact ⟨p₁, h, h1⟩
    obtain ⟨m, hm1, m', hm1', nm, hh1, hh1'⟩ := two_hinges hm ⟨u, huq⟩
    obtain ⟨g, hg, hgq, hgu⟩ : ∃ g, Hinge x D g ∧ g ∈ Block x D q ∧ g ≠ u := by
      by_cases h : m = u
      · exact ⟨m', hh1', hm1', fun e => nm (h.trans e.symm)⟩
      · exact ⟨m, hh1, hm1, h⟩
    exact ⟨g, hg, fun hgp => hq (block_inter hm.unit hm.distinct hgq hgp huq hu hgu), q, hq, huq, hgq⟩
  refine ⟨fun u => if h : u ∈ Block x D p ∧ Hinge x D u then (ex u h.1 h.2).choose else u, ?_, ?_⟩
  · intro u hu hh
    have s := (ex u hu hh).choose_spec
    beta_reduce
    rw [dif_pos (show u ∈ Block x D p ∧ Hinge x D u from ⟨hu, hh⟩)]
    exact ⟨s.1, s.2.1⟩
  · intro u hu w hw hhu hhw e
    beta_reduce at e
    rw [dif_pos (show u ∈ Block x D p ∧ Hinge x D u from ⟨hu, hhu⟩),
      dif_pos (show w ∈ Block x D p ∧ Hinge x D w from ⟨hw, hhw⟩)] at e
    obtain ⟨-, gu, q, hq, huq, hgq⟩ := (ex u hu hhu).choose_spec
    obtain ⟨-, gw, q', hq', hwq', hgq'⟩ := (ex w hw hhw).choose_spec
    rw [← e] at gw hgq'
    by_contra huw
    have hqq : q ≠ q' := by
      rintro rfl
      exact hq (block_inter hm.unit hm.distinct huq hu hwq' hw huw)
    exact no_triangle x D hm.unit hm.distinct p q q' (Ne.symm hq) hqq (Ne.symm hq') u _ w
      (fun h => gu (by rw [← h]; exact hu)) (fun h => gw (by rw [h]; exact hw)) huw ⟨hu, huq⟩ ⟨hgq, hgq'⟩ ⟨hwq', hw⟩

end Hinges
