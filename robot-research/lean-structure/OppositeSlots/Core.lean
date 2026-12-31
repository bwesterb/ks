import OppositeSlots.Statement
import ThreeSquares.Space
import BowTies.Main

/-! # Squared cosines round the ring -/

open scoped InnerProductSpace
open TriangleRules BowTies ThreeSquares

namespace OppositeSlots

variable {r h : Fin 6 → E}

/-! ### General lemmas -/

/-- **Two frames**: removing the row and the column of `c`, `c'` from the table of the nine squared cosines leaves `1 + c(c, c')`. -/
theorem block {a b c a' b' c' : E} (h : ThreeSquares.IsBase a b c) (h' : ThreeSquares.IsBase a' b' c') :
    1 + cosSq c c' = cosSq a a' + cosSq a b' + cosSq b a' + cosSq b b' := by
  have h1 := baseSum a' b' c' a h' h.1
  have h2 := baseSum a' b' c' b h' h.2.1
  have h3 := baseSum a b c c' h h'.2.2.1
  rw [cosSq_comm c' a, cosSq_comm c' b, cosSq_comm c' c] at h3
  linarith

/-- **A path of three right angles** `p ⟂ a ⟂ b ⟂ q`: `c(p, q) = (1 − c(p, b)) (1 − c(a, q))`. -/
theorem path {p a b q : E} (hp : p ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (pa : ⟪p, a⟫_ℝ = 0) (ab : ⟪a, b⟫_ℝ = 0) (bq : ⟪b, q⟫_ℝ = 0) :
    cosSq p q = (1 - cosSq p b) * (1 - cosSq a q) := by
  have F := frame_cr (norm_nz ha) (norm_nz hb) (inner_nz_zero ab)
  have P := unit_sq F (norm_nz hp)
  have Q := unit_sq F (norm_nz hq)
  simp only [cosSq_nz]
  rw [real_inner_comm (nz q) (nz a), F.inner (nz p) (nz q)]
  have qb : ⟪nz q, nz b⟫_ℝ = 0 := inner_nz_zero (by rw [real_inner_comm]; exact bq)
  rw [inner_nz_zero pa] at P ⊢
  rw [qb] at Q ⊢
  rw [show 1 - ⟪nz p, nz b⟫_ℝ ^ 2 = ⟪nz p, cr (nz a) (nz b)⟫_ℝ ^ 2 by linarith,
    show 1 - ⟪nz q, nz a⟫_ℝ ^ 2 = ⟪nz q, cr (nz a) (nz b)⟫_ℝ ^ 2 by linarith]
  ring

theorem cosSq_pos {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (o : ⟪u, v⟫_ℝ ≠ 0) : 0 < cosSq u v := by
  have := norm_pos_iff.2 hu
  have := norm_pos_iff.2 hv
  unfold cosSq; positivity

/-! ### Turning the ring -/

/-- The ring with starting point `i`. -/
def rot {F : Type} (i : Fin 6) (r : Fin 6 → F) : Fin 6 → F := fun j => r (i + j)

theorem ClosedRing.rot (hr : ClosedRing r) (i : Fin 6) : ClosedRing (rot i r) :=
  ⟨fun j => hr.ne_zero _, fun j => by have := hr.perp (i + j); rwa [add_assoc] at this⟩

theorem ThirdSlots.rot (hh : ThirdSlots r h) (i : Fin 6) : ThirdSlots (OppositeSlots.rot i r) (OppositeSlots.rot i h) :=
  ⟨fun j => hh.ne_zero _, fun j => hh.left _, fun j => by have := hh.right (i + j); rwa [add_assoc] at this⟩

theorem rays_rot (hr : IsRays r) (i : Fin 6) : IsRays (rot i r) :=
  ⟨fun j => hr.ne_zero _, fun j k jk => hr.not_parallel _ _ fun e => jk (add_left_cancel e)⟩

theorem a_rot (i j : Fin 6) : a (rot i r) j = a r (i + j) := by simp only [a, rot, add_assoc]
theorem d_rot (i j : Fin 6) : d (rot i r) j = d r (i + j) := by simp only [d, rot, add_assoc]
theorem b_rot (i j : Fin 6) : b (rot i h) j = b h (i + j) := by simp only [b, rot, add_assoc]

theorem add33 (i : Fin 6) : i + 3 + 3 = i := by revert i; decide

theorem d_opp (i : Fin 6) : d r (i + 3) = d r i := by rw [d, d, add33, cosSq_comm]
theorem b_opp (i : Fin 6) : b h (i + 3) = b h i := by rw [b, b, add33, cosSq_comm]

/-! ### The two equations -/

theorem base_of (hr : ClosedRing r) (hh : ThirdSlots r h) (i : Fin 6) : ThreeSquares.IsBase (r i) (r (i + 1)) (h i) :=
  ⟨hr.ne_zero _, hr.ne_zero _, hh.ne_zero _, hr.perp i, sym0 (hh.left i), sym0 (hh.right i)⟩

/-- `1 + bᵢ = dᵢ + dᵢ₊₁ + aᵢ₊₁ + aᵢ₊₄`. -/
theorem frames (hr : ClosedRing r) (hh : ThirdSlots r h) (i : Fin 6) : 1 + b h i = d r i + d r (i + 1) + a r (i + 1) + a r (i + 4) := by
  have key : ∀ {r h : Fin 6 → E}, ClosedRing r → ThirdSlots r h → 1 + b h 0 = d r 0 + d r 1 + a r 1 + a r 4 := by
    intro r h hr hh
    have e : 1 + cosSq (h 0) (h 3) = cosSq (r 0) (r 3) + cosSq (r 0) (r 4) + cosSq (r 1) (r 3) + cosSq (r 1) (r 4) :=
      block (base_of hr hh 0) (base_of hr hh 3)
    have e4 : a r 4 = cosSq (r 0) (r 4) := cosSq_comm (r 4) (r 0)
    rw [e4]
    change 1 + cosSq (h 0) (h 3) = cosSq (r 0) (r 3) + cosSq (r 1) (r 4) + cosSq (r 1) (r 3) + _
    linarith
  have := key (hr.rot i) (hh.rot i)
  simpa only [a_rot, b_rot, d_rot, add_zero] using this

/-- `dᵢ = (1 − aᵢ) (1 − aᵢ₊₁)`. -/
theorem d_path (hr : ClosedRing r) (i : Fin 6) : d r i = (1 - a r i) * (1 - a r (i + 1)) := by
  have key : ∀ {r : Fin 6 → E}, ClosedRing r → d r 0 = (1 - a r 0) * (1 - a r 1) := fun {r} hr =>
    path (hr.ne_zero 0) (hr.ne_zero 1) (hr.ne_zero 2) (hr.ne_zero 3) (hr.perp 0) (hr.perp 1) (hr.perp 2)
  have := key (hr.rot i)
  simpa only [a_rot, d_rot, add_zero] using this

/-- **Both expressions of the text**: `dᵢ₊₁ = (1 − aᵢ₊₁) (1 − aᵢ₊₂) = (1 − aᵢ₊₄) (1 − aᵢ₊₅)`. -/
theorem d_two (hr : ClosedRing r) (i : Fin 6) :
    d r (i + 1) = (1 - a r (i + 1)) * (1 - a r (i + 2)) ∧ d r (i + 1) = (1 - a r (i + 4)) * (1 - a r (i + 5)) := by
  have h1 := d_path hr (i + 1)
  have h2 := d_path hr (i + 4)
  rw [add_assoc] at h1 h2
  refine ⟨h1, ?_⟩
  rw [← d_opp (i + 1), add_assoc]; exact h2

theorem identity : Identity := by
  intro r h hr hh i
  have f1 := frames hr hh i
  have f2 := frames hr hh (i + 1)
  obtain ⟨p1, p2⟩ := d_two hr i
  simp only [add_assoc] at f2
  change 1 + b h (i + 1) = d r (i + 1) + (d r (i + 2) + (a r (i + 2) + a r (i + 5))) at f2
  linarith

theorem positive : Positive := by
  intro r hr hd i
  have pos : ∀ i, 0 < d r i := by
    intro i
    have n1 : i ≠ i + 2 := by revert i; decide
    have n2 : i + 1 ≠ i + 3 := by revert i; decide
    refine cosSq_pos (hr.ne_zero _) (hr.ne_zero _) fun o => ?_
    have p1 := hr.perp (i + 1)
    have p2 := hr.perp (i + 2)
    rw [add_assoc] at p1 p2
    exact no_ring_of_four hd n1 n2 (hr.perp i) p1 p2 (sym0 o)
  refine ⟨pos i, ?_⟩
  have h1 := pos i
  have h2 : a r i ≤ 1 := cosSq_le_one _ _
  rw [d_path hr i] at h1
  exact lt_of_le_of_ne h2 fun e => by rw [e] at h1; simp at h1

theorem smallForcesSmall : SmallForcesSmall := by
  intro r h hr hd hh i
  have e := identity r h hr hh i
  have p1 := (positive r hr hd i).1
  have p2 := (positive r hr hd (i + 2)).1
  have q : ∀ j, 0 ≤ a r j := fun j => cosSq_nonneg _ _
  have := mul_nonneg (q (i + 1)) (q (i + 2))
  have := mul_nonneg (q (i + 4)) (q (i + 5))
  constructor <;> linarith

theorem oneOpposite : OneOpposite := by
  intro r h hr hd hh i j oi oj
  have zi : b h i = 0 := cosSq_orth oi
  have zj : b h j = 0 := cosSq_orth oj
  have zi' := (b_opp (h := h) i).trans zi
  have zj' := (b_opp (h := h) j).trans zj
  by_contra no
  have pick : ∀ i j : Fin 6, ¬(j = i ∨ j = i + 3) → ∃ k, (k = i ∨ k = i + 3 ∨ k = j ∨ k = j + 3) ∧ (k + 1 = i ∨ k + 1 = i + 3 ∨ k + 1 = j ∨ k + 1 = j + 3) := by
    decide
  obtain ⟨k, h1, h2⟩ := pick i j no
  have z1 : b h k = 0 := by rcases h1 with e | e | e | e <;> rw [e] <;> assumption
  have z2 : b h (k + 1) = 0 := by rcases h2 with e | e | e | e <;> rw [e] <;> assumption
  have := (smallForcesSmall r h hr hd hh k).1
  rw [z1, z2] at this; simp at this

/-! ### The third slot exists and is unique -/

theorem exists_slots (hr : ClosedRing r) : ∃ h, ThirdSlots r h := by
  have : ∀ i, ∃ w : E, w ≠ 0 ∧ ⟪w, r i⟫_ℝ = 0 ∧ ⟪w, r (i + 1)⟫_ℝ = 0 := by
    intro i
    have F := frame_cr (norm_nz (hr.ne_zero i)) (norm_nz (hr.ne_zero (i + 1))) (inner_nz_zero (hr.perp i))
    have un : ∀ {u : E} (w : E), u ≠ 0 → ⟪nz u, w⟫_ℝ = 0 → ⟪w, u⟫_ℝ = 0 := by
      intro u w hu e
      rw [nz, real_inner_smul_left] at e
      exact sym0 ((mul_eq_zero.1 e).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hu)))
    exact ⟨_, fun e => by have := F.2.2.1; rw [e] at this; simp at this, un _ (hr.ne_zero _) F.2.2.2.2.1, un _ (hr.ne_zero _) F.2.2.2.2.2⟩
  choose h h1 h2 h3 using this
  exact ⟨h, h1, h2, h3⟩

theorem orth_not_parallel {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) (o : ⟪u, v⟫_ℝ = 0) (c : ℝ) : v ≠ c • u := by
  rintro rfl
  rw [real_inner_smul_right] at o
  rcases mul_eq_zero.1 o with e | e
  · exact hv (by rw [e, zero_smul])
  · exact hu (inner_self_eq_zero.1 e)

theorem slots_unique {h' : Fin 6 → E} (hr : ClosedRing r) (hh : ThirdSlots r h) (hh' : ThirdSlots r h') (i : Fin 6) : ∃ c : ℝ, h' i = c • h i :=
  perp_unique (hr.ne_zero i) (hh.ne_zero i) (orth_not_parallel (hr.ne_zero i) (hr.ne_zero (i + 1)) (hr.perp i)) (hh.left i) (hh.right i) (hh'.left i) (hh'.right i)

end OppositeSlots
