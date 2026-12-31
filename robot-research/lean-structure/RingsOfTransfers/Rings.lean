import RingsOfTransfers.Signs

/-! # Fixed blockers and the count -/

set_option linter.unusedSectionVars false
open scoped InnerProductSpace
open Classical TriangleRules OneMistake TouchingIslands

namespace RingsOfTransfers
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {m : ℕ} {S : ZMod m → Set V} {F : ZMod m → Finset V} {r w : ZMod m → V} {e : ZMod m → E}

/-- **The ring of a closed walk through islands**, with coherent signs. -/
theorem exists_ring (hU : RaySystem x T) (W : IslandWalk x T m S F) : ∃ (r w : ZMod m → V) (e : ZMod m → E),
    IsRingOf (orthGraph x) T m S F r w ∧ PositiveRing x m r e ∧ ∀ a ∈ fixedSet S, ∀ i j, 0 < ⟪ray x a, e i⟫_ℝ * ⟪ray x a, e j⟫_ℝ := by
  obtain ⟨b, C⟩ := exists_core hU.sys W.walk
  obtain ⟨w, hw⟩ := C.ring hU.sys W.walk
  obtain ⟨e, h1, h2, h3⟩ := exists_positive hU W C
  have half := C.half
  set h := (m - 1) / 2
  refine ⟨_, w, fun i => e (h * i), hw, ⟨fun i => h1 _, fun i => ?_, fun i j c1 c2 => h2 _ _ (fun k => c1 ?_) fun k => c2 ?_⟩,
    fun a ha i j => h3 a ha _ _⟩
  · have a := hU.adj ((hw.adj i (i + 1)).2 (.inl rfl))
    rcases h1 (h * i) with q | q <;> rcases h1 (h * (i + 1)) with q' | q' <;> rw [q, q'] <;> simp [a]
  · linear_combination -2 * k + (j - i - 1) * half
  · linear_combination -2 * k + (i - j - 1) * half

section
variable (hU : RaySystem x T) (W : ClosedWalk (orthGraph x) T m S F) (R : IsRingOf (orthGraph x) T m S F r w) (P : PositiveRing x m r e)
include hU W R

omit hU W in
lemma IsRingOf.ne (n : ℕ) (h0 : 0 < n) (h5 : n < 5) : (n : ZMod m) ≠ 0 := cast_ne n h0 (by have := R.five; omega)

omit hU W in
lemma IsRingOf.half : 2 * (((m - 1) / 2 : ℕ) : ZMod m) = -1 := by
  obtain ⟨n, hn⟩ := R.odd
  have : ((2 * ((m - 1) / 2) + 1 : ℕ) : ZMod m) = 0 := by rw [show 2 * ((m - 1) / 2) + 1 = m by omega]; exact ZMod.natCast_self m
  push_cast at this ⊢; linear_combination this

/-- The base at the place `i`: missed at the time `h i`. -/
lemma place (i : ZMod m) : F (((m - 1) / 2 : ℕ) * i) = {r i, r (i + 1), w i} := by
  rw [R.missed, show -2 * ((((m - 1) / 2 : ℕ) : ZMod m) * i) = i by linear_combination -i * R.half]

lemma base_mem (i : ZMod m) : ({r i, r (i + 1), w i} : Finset V) ∈ T := by
  rw [← place hU W R]; exact (W.single _).miss.1

include P

omit hU W R in
lemma PositiveRing.orth_iff (v : E) (i : ZMod m) : ⟪v, e i⟫_ℝ = 0 ↔ ⟪v, ray x (r i)⟫_ℝ = 0 := by
  rcases P.rep i with q | q <;> rw [q] <;> simp

omit W R in
lemma PositiveRing.unit (i : ZMod m) : ‖e i‖ = 1 := by rcases P.rep i with q | q <;> rw [q] <;> simp [hU.unit]

/-- The frame at the place `i`. -/
lemma frame_at (i : ZMod m) (u v : E) : ⟪u, v⟫_ℝ = ⟪u, e i⟫_ℝ * ⟪v, e i⟫_ℝ + ⟪u, e (i + 1)⟫_ℝ * ⟪v, e (i + 1)⟫_ℝ +
    ⟪u, ray x (w i)⟫_ℝ * ⟪v, ray x (w i)⟫_ℝ := by
  have hB := base_mem hU W R i
  refine frame_unit (P.unit hU i) (P.unit hU _) (hU.unit _) (P.next i) ?_ ?_ u v
  · rw [real_inner_comm, P.orth_iff]; exact hU.adj (hU.sys.adj hB (by simp) (by simp) (R.off _ _))
  · rw [real_inner_comm, P.orth_iff]; exact hU.adj (hU.sys.adj hB (by simp) (by simp) (R.off _ _))

/-- **No other ring ray is orthogonal to `w i`** (lies in the plane of `r i`, `r (i+1)`). -/
lemma no_third {i l : ZMod m} (o : ⟪ray x (r l), ray x (w i)⟫_ℝ = 0) : l = i ∨ l = i + 1 := by
  by_contra hn
  push Not at hn
  have n1 := R.ne 1 (by norm_num) (by norm_num)
  have n2 := R.ne 2 (by norm_num) (by norm_num)
  have n3 := R.ne 3 (by norm_num) (by norm_num)
  have n4 := R.ne 4 (by norm_num) (by norm_num)
  push_cast at n1 n2 n3 n4
  have o' : ⟪e l, ray x (w i)⟫_ℝ = 0 := by rcases P.rep l with q | q <;> rw [q] <;> simp [o]
  have f : ∀ u, ⟪e l, u⟫_ℝ = ⟪e l, e i⟫_ℝ * ⟪u, e i⟫_ℝ + ⟪e l, e (i + 1)⟫_ℝ * ⟪u, e (i + 1)⟫_ℝ := fun u => by
    rw [frame_at hU W R P i (e l) u, o', zero_mul, add_zero]
  by_cases c1 : l = i - 1
  · -- use the neighbour `i - 2`
    have g := f (e (i - 2))
    have z1 : ⟪e l, e (i - 2)⟫_ℝ = 0 := by
      rw [real_inner_comm, c1, show i - 1 = i - 2 + 1 by ring]; exact P.next _
    have z2 : ⟪e l, e i⟫_ℝ = 0 := by have := P.next (i - 1); rwa [sub_add_cancel, ← c1] at this
    have p1 : 0 < ⟪e l, e (i + 1)⟫_ℝ := P.pos _ _ (fun k => n1 (by rw [c1] at k; linear_combination k)) fun k => n3 (by rw [c1] at k; linear_combination -k)
    have p2 : 0 < ⟪e (i - 2), e (i + 1)⟫_ℝ := P.pos _ _ (fun k => n2 (by linear_combination k)) fun k => n4 (by linear_combination -k)
    rw [z1, z2] at g
    nlinarith [mul_pos p1 p2]
  · have p0 : 0 < ⟪e l, e i⟫_ℝ := P.pos _ _ (fun k => c1 (by linear_combination -k)) fun k => hn.2 k
    have z1 : ⟪e l, e (l + 1)⟫_ℝ = 0 := P.next l
    have nn : ∀ a b, 0 ≤ ⟪e a, e b⟫_ℝ := by
      intro a b
      by_cases d1 : b = a + 1
      · rw [d1, P.next]
      by_cases d2 : a = b + 1
      · rw [d2, real_inner_comm, P.next]
      exact (P.pos _ _ d1 d2).le
    have g := f (e (l + 1))
    rw [z1] at g
    have t2 := mul_nonneg (nn l (i + 1)) (nn (l + 1) (i + 1))
    have t1 := mul_nonneg p0.le (nn (l + 1) i)
    have q1 : ⟪e (l + 1), e i⟫_ℝ = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) t1)).resolve_left p0.ne'
    have q2 : l + 1 = i - 1 := by
      by_contra d
      refine (P.pos (l + 1) i (fun k => d (by linear_combination -k)) fun k => hn.1 (by linear_combination k)).ne' q1
    have p1 : 0 < ⟪e l, e (i + 1)⟫_ℝ := P.pos _ _ (fun k => n2 (by linear_combination k + q2)) fun k => n4 (by linear_combination q2 - k)
    have p2 : 0 < ⟪e (l + 1), e (i + 1)⟫_ℝ := P.pos _ _ (fun k => n1 (by linear_combination k + q2)) fun k => n3 (by linear_combination q2 - k)
    nlinarith [mul_pos p1 p2]

/-- **The third members are different.** -/
theorem third_inj : Function.Injective w := by
  intro i j c
  have n2 := R.ne 2 (by norm_num) (by norm_num)
  push_cast at n2
  have hB := base_mem hU W R j
  have o1 : ⟪ray x (r j), ray x (w i)⟫_ℝ = 0 := by
    rw [c]; exact hU.adj (hU.sys.adj hB (by simp) (by simp) (R.off _ _).symm)
  have o2 : ⟪ray x (r (j + 1)), ray x (w i)⟫_ℝ = 0 := by
    rw [c]; exact hU.adj (hU.sys.adj hB (by simp) (by simp) (R.off _ _).symm)
  rcases no_third hU W R P o1 with k | k
  · exact k.symm
  · rcases no_third hU W R P o2 with k' | k'
    · exact absurd (by linear_combination k' - k) n2
    · linear_combination -k'

/-- **Each third member has a fixed blocker.** -/
theorem exists_blocker (i : ZMod m) : ∃ a ∈ fixedSet S, (orthGraph x).Adj (w i) a := by
  set k : ZMod m := ((m - 1) / 2 : ℕ) * i with hk
  have hB := base_mem hU W R i
  obtain ⟨z, hz, a⟩ := (W.single k).blocked hU.sys ⟨_, hB, by simp⟩ (R.out i k)
  by_cases c : ∃ l, z = r l
  · obtain ⟨l, rfl⟩ := c
    have h1 := no_third hU W R P (l := l) (i := i) (hU.adj a.symm)
    have h2 := (W.single k).miss.2 (r l) (by rw [hk, place hU W R]; rcases h1 with rfl | rfl <;> simp)
    exact absurd hz h2
  · push Not at c
    exact ⟨z, fun k' => R.fixed k z hz c k', a⟩

omit P hU in
lemma ring_selected (i : ZMod m) : ∃ k, r i ∈ S k := by
  refine ⟨((m - 1) / 2 : ℕ) * (i - 2), (R.window _ _).2 ⟨0, by have := R.five; omega, ?_⟩⟩
  push_cast; linear_combination (i - 2) * R.half

omit W R P in
/-- A blocker of `w i` is no blocker of `w (i+1)`. -/
lemma blockers_differ (W : ClosedWalk (orthGraph x) T m S F) (R : IsRingOf (orthGraph x) T m S F r w) (P : PositiveRing x m r e) {i : ZMod m} {a : V}
    (ha : a ∈ fixedSet S) (h1 : (orthGraph x).Adj (w i) a) (h2 : (orthGraph x).Adj (w (i + 1)) a) : False := by
  have n1 := R.ne 1 (by norm_num) (by norm_num)
  have n2 := R.ne 2 (by norm_num) (by norm_num)
  push_cast at n1 n2
  have f := frame_at hU W R P i (ray x a) (ray x (w (i + 1)))
  have hB := base_mem hU W R (i + 1)
  have z : ⟪ray x (w (i + 1)), e (i + 1)⟫_ℝ = 0 := by
    rw [P.orth_iff]; exact hU.adj (hU.sys.adj hB (by simp) (by simp) (R.off _ _))
  rw [hU.adj h2.symm, hU.adj h1.symm, z, mul_zero, zero_mul, add_zero, add_zero] at f
  rcases mul_eq_zero.1 f.symm with k | k
  · rw [P.orth_iff] at k
    obtain ⟨l, hl⟩ := ring_selected W R i
    exact hU.ne_zero (W.single l).one.indep (ha l) hl k
  · rw [P.orth_iff, real_inner_comm] at k
    rcases no_third hU W R P k with q | q
    · exact n1 (by linear_combination -q)
    · exact n2 (by linear_combination -q)

/-- **At least three fixed blockers.** -/
theorem three_blockers : ∃ A : Finset V, 3 ≤ A.card ∧ (∀ a ∈ A, a ∈ fixedSet S ∧ ∃ i, (orthGraph x).Adj (w i) a) ∧
    ∀ i, ∃ a ∈ A, (orthGraph x).Adj (w i) a := by
  have nz : NeZero m := ⟨by have := R.five; omega⟩
  choose a ha haw using exists_blocker hU W R P
  refine ⟨Finset.univ.image a, ?_, ?_, fun i => ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i), haw i⟩⟩
  · by_contra c
    have ne : ∀ i, a i ≠ a (i + 1) := fun i k => blockers_differ hU W R P (ha i) (haw i) (k ▸ haw (i + 1))
    have two : ∀ i, a (i + 2) = a i := by
      intro i
      by_contra d
      refine c ?_
      rw [← Finset.card_eq_three.2 ⟨a i, a (i + 1), a (i + 2), ne i, Ne.symm d, by have := ne (i + 1); rwa [show i + 1 + 1 = i + 2 by ring] at this, rfl⟩]
      refine Finset.card_le_card ?_
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨Finset.mem_image_of_mem a (Finset.mem_univ _), Finset.mem_image_of_mem a (Finset.mem_univ _), Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
    have all : ∀ (n : ℕ) i, a (i + 2 * n) = a i := by
      intro n i
      induction n with
      | zero => simp
      | succ n ih => rw [show i + 2 * ((n + 1 : ℕ) : ZMod m) = i + 2 * n + 2 by push_cast; ring, two, ih]
    have := all ((m - 1) / 2 + 1) 0
    refine ne 0 ?_
    rw [← this]
    congr 1
    push_cast; linear_combination R.half
  · intro b hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨ha i, i, haw i⟩

omit hU W R P in
/-- Fixed vertices lie on no missed base, and no two of them in one base. -/
lemma fixed_bases {G : SimpleGraph V} (hG : Sys G T) (W : ClosedWalk G T m S F) {a : V} (ha : a ∈ fixedSet S) :
    (∀ k, a ∉ F k) ∧ ∀ a' ∈ fixedSet S, ∀ t ∈ T, a ∈ t → a' ∈ t → a' = a := by
  refine ⟨fun k h => (W.single k).miss.2 a h (ha k), fun a' ha' t ht h h' => ?_⟩
  by_contra c
  exact (W.single 0).one.indep a' (ha' 0) a (ha 0) (hG.adj ht h' h c)

/-- **The count**: at least `2m + 3` rays in bases and `m + 3` bases. -/
theorem ring_count : 2 * m + 3 ≤ (used T).ncard ∧ m + 3 ≤ T.card := by
  have nz : NeZero m := ⟨by have := R.five; omega⟩
  obtain ⟨A, hA, hA1, -⟩ := three_blockers hU W R P
  have FT : ∀ k, F k ∈ T := fun k => (W.single k).miss.1
  have cr : (Finset.univ.image r).card = m := by rw [Finset.card_image_of_injective _ R.inj, Finset.card_univ, ZMod.card]
  have cw : (Finset.univ.image w).card = m := by rw [Finset.card_image_of_injective _ (third_inj hU W R P), Finset.card_univ, ZMod.card]
  have cF : (Finset.univ.image F).card = m := by rw [Finset.card_image_of_injective _ W.inj, Finset.card_univ, ZMod.card]
  constructor
  · have d1 : Disjoint (Finset.univ.image r) (Finset.univ.image w) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨j, -, k⟩ := Finset.mem_image.1 h2
      exact R.off j i k
    have d2 : Disjoint (Finset.univ.image r ∪ Finset.univ.image w) A := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      have h3 := (fixed_bases hU.sys W (hA1 v h2).1).1
      rcases Finset.mem_union.1 h1 with h1 | h1 <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
      · exact h3 _ (by rw [place hU W R i]; simp)
      · exact h3 _ (by rw [place hU W R i]; simp)
    have sub : (↑(Finset.univ.image r ∪ Finset.univ.image w ∪ A) : Set V) ⊆ used T := by
      intro v hv
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hv) with h1 | h1
      · rcases Finset.mem_union.1 h1 with h1 | h1 <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
        · exact ⟨_, base_mem hU W R i, by simp⟩
        · exact ⟨_, base_mem hU W R i, by simp⟩
      · exact (W.single 0).sub ((hA1 v h1).1 0)
    have := Set.ncard_le_ncard sub (used_finite T)
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, cr, cw] at this
    omega
  · have ex : ∀ a : V, ∃ t : Finset V, a ∈ A → t ∈ T ∧ a ∈ t := fun a => by
      by_cases c : a ∈ A
      · obtain ⟨t, h1, h2⟩ := (W.single 0).sub ((hA1 a c).1 0); exact ⟨t, fun _ => ⟨h1, h2⟩⟩
      · exact ⟨∅, fun h => absurd h c⟩
    choose t ht using ex
    have ci : (A.image t).card = A.card := Finset.card_image_of_injOn fun a ha a' ha' k => by
      have h1 := ht a ha
      have h2 := ht a' ha'
      exact (fixed_bases hU.sys W (hA1 a' ha').1).2 a (hA1 a ha).1 _ h1.1 (by rw [show t a = t a' from k]; exact h2.2) h1.2
    have d : Disjoint (Finset.univ.image F) (A.image t) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨a, ha, q⟩ := Finset.mem_image.1 h2
      exact (fixed_bases hU.sys W (hA1 a ha).1).1 k (q ▸ (ht a ha).2)
    have sub : Finset.univ.image F ∪ A.image t ⊆ T := by
      intro s hs
      rcases Finset.mem_union.1 hs with h1 | h1
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h1; exact FT k
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1; exact (ht a ha).1
    have := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint d, cF, ci] at this
    omega

end
end RingsOfTransfers
