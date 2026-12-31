import SignField.TwoLabels

/-!
# At most two square roots recover the signs of an independent set (math-model 049l)

`S`: nonzero vectors in 3-space on different lines, no two at a right angle (`Selection`); any number of them, also infinitely many.  `L` any subfield of the real numbers that
contains the squared cosines between rays of `S` (`partField x S`, the smallest one, is allowed).  `E = signField L x S`.
-/

open scoped InnerProductSpace
open TriangleRules LinearRelations CosineField

namespace SignField

variable {V : Type} {x : V → E} {S : Set V} {L F : Subfield ℝ}

/-! ### Fields with one or two roots -/

theorem TwoRoots.degree (h : TwoRoots L F) : L.relfinrank F = 1 ∨ L.relfinrank F = 2 ∨ L.relfinrank F = 4 := by
  obtain ⟨s, t, hs, ht, rfl⟩ := h; exact degree_adjoinTwo hs ht

theorem OneRoot.two (h : OneRoot L F) : TwoRoots L F := by
  obtain ⟨s, hs, e⟩ := h; exact ⟨s, 1, hs, by rw [one_pow]; exact L.one_mem, e⟩

theorem OneRoot.degree (h : OneRoot L F) : L.relfinrank F = 1 ∨ L.relfinrank F = 2 := by
  obtain ⟨s, hs, rfl⟩ := h
  by_cases m : s ∈ L
  · exact Or.inl (degree_one m L.one_mem)
  · exact Or.inr (degree_two hs m L.one_mem)

theorem adjoinTwo_roots (s t : ℝ) : adjoinTwo L s t = rootsField L {s ^ 2, t ^ 2} := by
  have ab : ∀ {K : Subfield ℝ} {r : ℝ}, |r| ∈ K ↔ r ∈ K := fun {K r} => by
    rcases abs_choice r with e | e <;> rw [e]
    exact ⟨fun m => by simpa using K.neg_mem m, fun m => K.neg_mem m⟩
  refine le_antisymm (Subfield.closure_le.2 ?_) (Subfield.closure_le.2 ?_)
  · rintro r (hr | rfl | hr)
    · exact Subfield.subset_closure (Or.inl hr)
    · exact ab.1 (Subfield.subset_closure (Or.inr ⟨r ^ 2, Or.inl rfl, Real.sqrt_sq_eq_abs r⟩))
    · rw [Set.mem_singleton_iff.1 hr]; exact ab.1 (Subfield.subset_closure (Or.inr ⟨t ^ 2, Or.inr rfl, Real.sqrt_sq_eq_abs t⟩))
  · rintro r (hr | ⟨_, rfl | hr, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hr)
    · rw [Real.sqrt_sq_eq_abs]; exact ab.2 (Subfield.subset_closure (Or.inr (Or.inl rfl)))
    · rw [Set.mem_singleton_iff.1 hr, Real.sqrt_sq_eq_abs]; exact ab.2 (Subfield.subset_closure (Or.inr (Or.inr rfl)))

/-- `TwoRoots` in the usual form: `F = L(√A, √B)` with `A, B ≥ 0` in `L`. -/
theorem twoRoots_iff : TwoRoots L F ↔ ∃ A ∈ L, ∃ B ∈ L, 0 ≤ A ∧ 0 ≤ B ∧ F = rootsField L {A, B} := by
  constructor
  · rintro ⟨s, t, hs, ht, e⟩; exact ⟨_, hs, _, ht, sq_nonneg s, sq_nonneg t, by rw [e, adjoinTwo_roots]⟩
  · rintro ⟨A, hA, B, hB, A0, B0, e⟩
    exact ⟨√A, √B, by rwa [Real.sq_sqrt A0], by rwa [Real.sq_sqrt B0], by rw [e, adjoinTwo_roots, Real.sq_sqrt A0, Real.sq_sqrt B0]⟩

/-! ### The theorem of 049l -/

/-- The generators of `E` are square roots of numbers of `L`. -/
theorem tri_sq_mem (hL : partField x S ≤ L) {i j k : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) : tri (x i) (x j) (x k) ^ 2 ∈ L := by
  rw [tri_eq]; exact t_mem hL hi hj hk

/-- **Two square roots always suffice**, and they are the signed products of two triangles of `S`. -/
theorem two_roots (h : Selection x S) (hL : partField x S ≤ L) (hS : S.Nonempty) : TwoRoots L (signField L x S) := by
  obtain ⟨a, ha, b, hb, c, hc, p, hp, q, hq, r, hr, e⟩ := h.two_triangles hL hS
  exact ⟨_, _, tri_sq_mem hL ha hb hc, tri_sq_mem hL hp hq hr, e⟩

/-- **`[E : L]` is 1, 2 or 4.** -/
theorem degree (h : Selection x S) (hL : partField x S ≤ L) (hS : S.Nonempty) :
    L.relfinrank (signField L x S) = 1 ∨ L.relfinrank (signField L x S) = 2 ∨ L.relfinrank (signField L x S) = 4 := (two_roots h hL hS).degree

/-- **One square root suffices if some triangle of three different rays has its signed product in `L`.** -/
theorem one_root_of_zero (h : Selection x S) (hL : partField x S ≤ L) (hz : ZeroLabel L x S) : OneRoot L (signField L x S) := by
  obtain ⟨a, ha, b, hb, c, hc, e⟩ := h.one_label hL hz
  exact ⟨_, tri_sq_mem hL ha hb hc, e⟩

/-- **On seven or more rays some triangle of three different rays has its signed product in `L`.** -/
theorem zero_of_seven (h : Selection x S) (hL : partField x S ≤ L) (h7 : 7 ≤ S.encard) : ZeroLabel L x S := h.zero_of_seven hL h7

/-- **One square root suffices for seven or more rays.** -/
theorem one_root_of_seven (h : Selection x S) (hL : partField x S ≤ L) (h7 : 7 ≤ S.encard) : OneRoot L (signField L x S) := one_root_of_zero h hL (h.zero_of_seven hL h7)

/-- Three different rays in one plane (at a right angle to `n`) have label zero. -/
theorem zero_of_plane (h : Selection x S) (hL : partField x S ≤ L) {n : E} (n0 : n ≠ 0) {i j k : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ni : ⟪n, x i⟫_ℝ = 0) (nj : ⟪n, x j⟫_ℝ = 0) (nk : ⟪n, x k⟫_ℝ = 0) : ZeroLabel L x S := by
  refine ⟨i, hi, j, hj, k, hk, ij, ik, jk, ?_⟩
  rw [tri_eq]
  by_contra nt
  have mem : ∀ m, ![i, j, k] m ∈ S := fun m => by fin_cases m <;> assumption
  refine not_indep_of_perp n0 (fun m => ?_) (h.indep hL mem nt)
  rw [real_inner_smul_right]
  fin_cases m
  · exact mul_eq_zero_of_right _ ni
  · exact mul_eq_zero_of_right _ nj
  · exact mul_eq_zero_of_right _ nk

/-- **One square root suffices if three different rays lie in a plane.** -/
theorem one_root_of_plane (h : Selection x S) (hL : partField x S ≤ L) {n : E} (n0 : n ≠ 0) {i j k : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ni : ⟪n, x i⟫_ℝ = 0) (nj : ⟪n, x j⟫_ℝ = 0) (nk : ⟪n, x k⟫_ℝ = 0) : OneRoot L (signField L x S) :=
  one_root_of_zero h hL (zero_of_plane h hL n0 hi hj hk ij ik jk ni nj nk)

/-- **Degree four needs four to six rays, no zero label, and no three rays in a plane.** -/
theorem degree_four (h : Selection x S) (hL : partField x S ≤ L) (h4 : L.relfinrank (signField L x S) = 4) : S.encard ≤ 6 ∧ ¬ZeroLabel L x S := by
  constructor
  · by_contra k
    have h7 : 7 ≤ S.encard := by
      have := Order.add_one_le_of_lt (not_le.1 k)
      exact this
    rcases (one_root_of_seven h hL h7).degree with e | e <;> omega
  · intro hz
    rcases (one_root_of_zero h hL hz).degree with e | e <;> omega

/-- `E` lies in the field `F` of all squared cosines, for a Kochen-Specker system (049b, section 2). -/
theorem signField_le_cosField (hx : IsKS x) (S : Set V) (hL : L ≤ cosField x) : signField L x S ≤ cosField x := by
  refine Subfield.closure_le.2 ?_
  rintro r (hr | ⟨i, -, j, -, k, -, rfl⟩)
  · exact hL hr
  · let w : ℕ → V := fun n => if n = 1 then j else if n = 2 then k else i
    have := closed_walk_mem hx 3 w rfl
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at this
    change ⟪x i, x j⟫_ℝ / ‖x i‖ ^ 2 * (⟪x j, x k⟫_ℝ / ‖x j‖ ^ 2) * (⟪x k, x i⟫_ℝ / ‖x k‖ ^ 2) ∈ cosField x at this
    rw [div_mul_div_comm, div_mul_div_comm] at this
    exact this

/-- A set of rays of a Kochen-Specker system without right angles is a `Selection`. -/
theorem selection_of_indep (hx : IsKS x) (hS : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) : Selection x S :=
  ⟨fun v _ => hx.ne_zero v, fun v _ w _ n => hx.not_parallel v w n, fun v hv w hw o => by
    by_cases e : v = w
    · subst e; exact hx.ne_zero v (inner_self_eq_zero.1 o)
    · exact hS v hv w hw ⟨e, o⟩⟩

end SignField
