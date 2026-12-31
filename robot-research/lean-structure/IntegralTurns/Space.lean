import IntegralTurns.General
import DyadicAngles.Place
import FrameRings.Space

/-! # Real rays as a system over the field of real numbers -/

open scoped InnerProductSpace
open Matrix SimpleGraph TriangleRules BowTies FrameRings DyadicAngles

namespace IntegralTurns

variable {V : Type} {x : V → E} {O : ValuationSubring ℝ}

theorem inner_sum (a b : E) : ⟪a, b⟫_ℝ = ∑ i, a i * b i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

/-- The unit axes of the frames of a system of real rays. -/
noncomputable def realSystem (hx : IsRays x) (L : Axes x) : System ℝ V (Frame (orthGraph x)) where
  mem v F := v ∈ F
  axes F := Matrix.of fun s i => L.axis F s i / ‖L.axis F s‖
  slot := L.place
  orth F := by
    ext i j
    have h : ∀ i, ‖L.axis F i‖ ≠ 0 := fun i => norm_ne_zero_iff.2 ((L.isAxes F).ne_zero i)
    have e : (∑ l, L.axis F i l / ‖L.axis F i‖ * (L.axis F j l / ‖L.axis F j‖)) = ⟪L.axis F i, L.axis F j⟫_ℝ / (‖L.axis F i‖ * ‖L.axis F j‖) := by
      rw [inner_sum, Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [mul_apply]
    simp only [of_apply, transpose_apply]
    rw [e]
    by_cases hij : i = j
    · subst hij; rw [real_inner_self_eq_norm_mul_norm, one_apply_eq, div_self (mul_ne_zero (h i) (h i))]
    · rw [(L.isAxes F).orth i j hij, zero_div, one_apply_ne hij]
  inj F v w h h' e := L.inj F v h w h' e
  same F G v h h' := by
    left; ext i
    simp only [of_apply]
    rw [L.on_ray F v h, L.on_ray G v h']
  once F G h v w a b c d := common_unique hx h a b c d

theorem entry (hx : IsRays x) (L : Axes x) (F G : Frame (orthGraph x)) (i j : Fin 3) :
    (realSystem hx L).trans F G i j = ⟪L.axis F i, L.axis G j⟫_ℝ / (‖L.axis F i‖ * ‖L.axis G j‖) := by
  rw [inner_sum, Finset.sum_div]
  unfold System.trans
  rw [mul_apply]
  exact Finset.sum_congr rfl fun l _ => by simp only [realSystem, of_apply, transpose_apply]; ring

theorem entry_ray (hx : IsRays x) (L : Axes x) {F G : Frame (orthGraph x)} {a b : V} (ha : a ∈ F) (hb : b ∈ G) :
    (realSystem hx L).trans F G (L.place F a) (L.place G b) = Real.cos (InnerProductGeometry.angle (x a) (x b)) := by
  rw [entry, L.on_ray F a ha, L.on_ray G b hb, InnerProductGeometry.cos_angle]

theorem sqCos_eq (a b : E) : sqCos a b = Real.cos (InnerProductGeometry.angle a b) ^ 2 := by
  rw [InnerProductGeometry.cos_angle, sqCos]; ring

theorem sq_mem {t : ℝ} : t ^ 2 ∈ O ↔ t ∈ O := ⟨root_mem, fun h => pow_mem h 2⟩

/-- If one pair of rays has its cosine in `O`, the whole transition matrix is integral. -/
theorem rel_of_one (hx : IsRays x) (L : Axes x) {v a b : V} {F G : Frame (orthGraph x)} (h : v ∈ F) (h' : v ∈ G) (ha : a ∈ F) (hav : a ≠ v)
    (hb : b ∈ G) (hbv : b ≠ v) (hc : sqCos (x a) (x b) ∈ O) : (realSystem hx L).Rel O F G := by
  by_contra hn
  obtain ⟨g, g1, hg⟩ := height ((realSystem hx L).trans_orth F G) ((realSystem hx L).pivot (v := v) h h') hn
  have := hg (L.place F a) (L.place G b) (fun e => hav (L.inj F a ha v h e)) (fun e => hbv (L.inj G b hb v h' e))
  rw [entry_ray hx L ha hb] at this
  rw [sqCos_eq, sq_mem, mem_iff, this] at hc
  exact absurd g1 (not_lt.2 hc)

/-- The definition by rays and the definition by matrices agree. -/
theorem integral_iff_turn (hx : IsRays x) (L : Axes x) (v : V) (F G : Frame (orthGraph x)) :
    Integral x O v F G ↔ (realSystem hx L).Turn O v F G := by
  constructor
  · rintro ⟨h, h', k⟩
    obtain ⟨a, ha, hav⟩ := F.exists_ne v
    obtain ⟨b, hb, hbv⟩ := G.exists_ne v
    exact ⟨h, h', rel_of_one hx L h h' ha hav hb hbv (k a ha hav b hb hbv)⟩
  · rintro ⟨h, h', k⟩
    refine ⟨h, h', fun a ha _ b hb _ => ?_⟩
    rw [sqCos_eq, sq_mem, ← entry_ray hx L ha hb]; exact k _ _

theorem integral_eq (hx : IsRays x) (L : Axes x) : Integral x O = (realSystem hx L).Turn O := by
  funext v F G; exact propext (integral_iff_turn hx L v F G)

/-- **One pair of rays decides**: any ray of `F` and any ray of `G`, both different from the pivot. -/
theorem integral_iff_one (hx : IsRays x) {v a b : V} {F G : Frame (orthGraph x)} (h : v ∈ F) (h' : v ∈ G) (ha : a ∈ F) (hav : a ≠ v)
    (hb : b ∈ G) (hbv : b ≠ v) : Integral x O v F G ↔ sqCos (x a) (x b) ∈ O := by
  obtain ⟨L⟩ := exists_axes hx
  exact ⟨fun k => k.2.2 a ha hav b hb hbv, fun k => (integral_iff_turn hx L v F G).2 ⟨h, h', rel_of_one hx L h h' ha hav hb hbv k⟩⟩

/-- `cos θ ∈ O`, `sin θ ∈ O` and `cos² θ ∈ O` say the same. -/
theorem cos_sin_mem (θ : ℝ) : (Real.cos θ ∈ O ↔ Real.sin θ ∈ O) ∧ (Real.cos θ ∈ O ↔ Real.cos θ ^ 2 ∈ O) := by
  refine ⟨?_, sq_mem.symm⟩
  rw [← sq_mem, ← sq_mem (t := Real.sin θ)]
  constructor <;> intro h
  · rw [Real.sin_sq]; exact sub_mem O.one_mem h
  · rw [Real.cos_sq']; exact sub_mem O.one_mem h

/-- The test is the same for `θ + k π/2` and `-θ + k π/2`. -/
theorem cos_mem_shift {θ φ : ℝ} (k : ℤ) (h : φ = θ + k * (Real.pi / 2) ∨ φ = -θ + k * (Real.pi / 2)) : Real.cos φ ∈ O ↔ Real.cos θ ∈ O := by
  have key : ∀ (k : ℤ) (θ : ℝ), Real.cos (θ + k * (Real.pi / 2)) ∈ O ↔ Real.cos θ ∈ O := by
    have one : ∀ θ : ℝ, Real.cos (θ + Real.pi / 2) ∈ O ↔ Real.cos θ ∈ O := fun θ => by
      rw [Real.cos_add_pi_div_two, (cos_sin_mem θ).1]
      exact ⟨fun h => by simpa using O.neg_mem _ h, fun h => O.neg_mem _ h⟩
    intro k
    induction k using Int.induction_on with
    | zero => intro θ; simp
    | succ n ih =>
      intro θ
      rw [show θ + ((n : ℤ) + 1 : ℤ) * (Real.pi / 2) = θ + (n : ℤ) * (Real.pi / 2) + Real.pi / 2 by push_cast; ring, one, ih]
    | pred n ih =>
      intro θ
      rw [← one, show θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) * (Real.pi / 2) + Real.pi / 2 = θ + ((-(n : ℤ) : ℤ) : ℝ) * (Real.pi / 2) by push_cast; ring, ih]
  rcases h with rfl | rfl
  · exact key k θ
  · rw [key k (-θ), Real.cos_neg]

/-- **The definition of the text**: the turn is integral exactly if `cos θ ∈ O`, for every `θ` that is the angle between a ray of `F` and a ray of
`G` (not the pivot) up to sign and quarter-turns; the shorter rotation about `v` is one of these. -/
theorem integral_iff_cos (hx : IsRays x) {v a b : V} {F G : Frame (orthGraph x)} (h : v ∈ F) (h' : v ∈ G) (ha : a ∈ F) (hav : a ≠ v)
    (hb : b ∈ G) (hbv : b ≠ v) {θ : ℝ} (k : ℤ) (hθ : θ = InnerProductGeometry.angle (x a) (x b) + k * (Real.pi / 2) ∨
      θ = -InnerProductGeometry.angle (x a) (x b) + k * (Real.pi / 2)) : Integral x O v F G ↔ Real.cos θ ∈ O := by
  rw [integral_iff_one hx h h' ha hav hb hbv, sqCos_eq, sq_mem, cos_mem_shift k hθ]

/-! ### Frames of real rays -/

/-- Two rays at a right angle that both belong to a triangle or not: the frame with these two rays is unique. -/
theorem frame_unique (hx : IsRays x) {F G : Frame (orthGraph x)} {a b : V} (hab : a ≠ b) (h1 : a ∈ F) (h2 : b ∈ F) (h3 : a ∈ G) (h4 : b ∈ G) : F = G := by
  by_contra h; exact hab (common_unique hx h h1 h3 h2 h4)

/-- Three rays pairwise at right angles are in one frame. -/
theorem frame_of_triangle {a b c : V} (hab : (orthGraph x).Adj a b) (hac : (orthGraph x).Adj a c) (hbc : (orthGraph x).Adj b c) :
    ∃ F : Frame (orthGraph x), a ∈ F ∧ b ∈ F ∧ c ∈ F := by
  classical
  have m : ∀ u ∈ ({a, b, c} : Finset V), u ∈ ({a, b, c} : Finset V) := fun _ h => h
  exact ⟨⟨{a, b, c}, Or.inl (is3Clique_iff.2 ⟨a, b, c, hab, hac, hbc, rfl⟩)⟩, m a (by simp), m b (by simp), m c (by simp)⟩

/-- **A ring of frames of real rays has at least five turns.** -/
theorem five_le (hx : IsRays x) {m : ℕ} {F : ZMod m → Frame (orthGraph x)} {v : ZMod m → V} (h : IsRing (fun v F => v ∈ F) m F v) : 5 ≤ m := by
  have h2 := h.two_le
  have ne : ∀ i j : ℕ, i < m → j < m → i ≠ j → ((i : ℕ) : ZMod m) ≠ j := fun i j hi hj hij e => by
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e; exact hij e
  have adj : ∀ k, (orthGraph x).Adj (v k) (v (k + 1)) := fun k =>
    (F (k + 1)).adj (h.right k) (h.left (k + 1)) fun e => by
      have e := h.rays e
      have : ((1 : ℕ) : ZMod m) = ((0 : ℕ) : ZMod m) := by push_cast; linear_combination -e
      exact ne 1 0 (by omega) (by omega) one_ne_zero this
  by_contra hm
  have h' : m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases h' with rfl | rfl | rfl
  · have := frame_unique hx (fun e => absurd (h.rays e) (by decide) : v 0 ≠ v 1) (h.left 0) (h.right 1) (h.right 0) (h.left 1)
    exact absurd (h.frames this) (by decide)
  · obtain ⟨B, b0, b1, b2⟩ := frame_of_triangle (adj 0) (adj 2).symm (adj 1)
    have e1 := frame_unique hx (fun e => absurd (h.rays e) (by decide) : v 0 ≠ v 1) (h.right 0) (h.left 1) b0 b1
    have e2 := frame_unique hx (fun e => absurd (h.rays e) (by decide) : v 1 ≠ v 2) (h.right 1) (h.left 2) b1 b2
    exact absurd (h.frames (e1.trans e2.symm)) (by decide)
  · exact OneCut.noSquare_orthGraph hx (v 0) (v 1) (v 2) (v 3) (fun e => absurd (h.rays e) (by decide)) (fun e => absurd (h.rays e) (by decide))
      (adj 0) (adj 1) (adj 2) (adj 3)

theorem positive_iff [Fintype V] (v : V) (hx : IsRays x) : Positive x O v ↔ 0 < del x O v := by
  classical
  obtain ⟨L⟩ := exists_axes hx
  have hI := (realSystem hx L).agrees O
  rw [← integral_eq hx L] at hI
  have he := (realSystem hx L).rel_equiv (O := O)
  obtain ⟨K, hK⟩ := exists_selection he hI
  obtain ⟨h1, h2⟩ := delta_eq he hI hK v
  unfold del
  constructor
  · rintro ⟨F, G, hne, h⟩
    by_contra h0
    change ¬0 < delta (realSystem hx L).mem (Integral x O) v at h0
    have hs : framesAt (realSystem hx L).mem v \ framesAt K v = ∅ := Finset.card_eq_zero.1 (by omega)
    have kept : ∀ F, v ∈ F → K v F := fun F hF => by
      by_contra hn
      have : F ∈ framesAt (realSystem hx L).mem v \ framesAt K v := Finset.mem_sdiff.2 ⟨mem_framesAt.2 hF, fun k => hn (mem_framesAt.1 k)⟩
      rw [hs] at this; exact absurd this (Finset.notMem_empty _)
    exact hne (hK.only v F G (kept F h.1) (kept G h.2.1) h)
  · intro h
    change 0 < delta (realSystem hx L).mem (Integral x O) v at h
    rw [h1] at h
    obtain ⟨F, hF⟩ := Finset.card_pos.1 h
    obtain ⟨a, b⟩ := Finset.mem_sdiff.1 hF
    have a := mem_framesAt.1 a
    obtain ⟨G, k1, k2⟩ := hK.one v F a
    exact ⟨F, G, fun e => b (mem_framesAt.2 (e ▸ k1)), k2⟩

end IntegralTurns
