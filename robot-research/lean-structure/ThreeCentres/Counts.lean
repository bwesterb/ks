import ThreeCentres.Systems

/-! # Counting rays, bases at a centre and extra pairs -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting StarsApart

namespace ThreeCentres

variable {V : Type} {x : V → E} {X Y Z : V} {T : Finset (Finset V)}

theorem mem_star {t : Finset V} {v : V} : t ∈ star T v ↔ t ∈ T ∧ v ∈ t := by simp [star]

theorem mem_covered {v : V} : v ∈ covered T ↔ ∃ t ∈ T, v ∈ t := by simp [covered]

theorem mem_allRays {v : V} : v ∈ allRays T X Y Z ↔ v = X ∨ v = Y ∨ v = Z ∨ ∃ t ∈ T, v ∈ t := by
  classical
  simp only [allRays, Finset.mem_union, mem_covered, Finset.mem_insert, Finset.mem_singleton, or_assoc]

theorem extras_finite {D : Set V} : (extras x T D).Finite := by
  refine (((covered T) ×ˢ (covered T)).finite_toSet.image fun p : V × V => s(p.1, p.2)).subset ?_
  rintro e ⟨a, ha, b, hb, -, -, -, -, -, rfl⟩
  exact ⟨(a, b), by simp [ha, hb], rfl⟩

theorem Terminals.not_perp_mem (C : Terminals x X Y Z) {t : Finset V} (ht : IsBase x t) : ¬(X ∈ t ∧ Y ∈ t) ∧ ¬(X ∈ t ∧ Z ∈ t) ∧ ¬(Y ∈ t ∧ Z ∈ t) :=
  ⟨fun h => C.XY (StarsApart.base_orth ht h.1 h.2 C.neXY), fun h => C.XZ (StarsApart.base_orth ht h.1 h.2 C.neXZ),
    fun h => C.YZ (StarsApart.base_orth ht h.1 h.2 C.neYZ)⟩

/-- A star with `r` bases has `2 r + 1` rays. -/
theorem star_rays [DecidableEq V] (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (X : V) : (insert X ((star T X).biUnion id)).card = 2 * (star T X).card + 1 := by
  have e : insert X ((star T X).biUnion id) = insert X ((star T X).biUnion fun t => t.erase X) := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_biUnion, id, Finset.mem_erase]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact Or.inl h
      · by_cases n : v = X
        exacts [Or.inl n, Or.inr ⟨t, ht, n, h⟩]
    · rintro (h | ⟨t, ht, -, h⟩)
      exacts [Or.inl h, Or.inr ⟨t, ht, h⟩]
  rw [e, Finset.card_insert_of_notMem (by simp), Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun t ht => by rw [Finset.card_erase_of_mem (mem_star.1 ht).2, (hT t (mem_star.1 ht).1).card_eq], Finset.sum_const, smul_eq_mul, mul_comm]
  · intro s hs t ht n
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    rw [Finset.mem_erase] at hv hv'
    have e1 : s = t := (base_eq hx (hT t (mem_star.1 ht).1) (hT s (mem_star.1 hs).1) hv.1 hv'.2 (mem_star.1 ht).2 hv.2 (mem_star.1 hs).2)
    exact n e1

/-- Two stars have at most one ray in common. -/
theorem stars_meet [DecidableEq V] (hx : IsRays x) (hT : ∀ t ∈ T, IsBase x t) (n : X ≠ Y) (o : ⟪x X, x Y⟫_ℝ ≠ 0) :
    (insert X ((star T X).biUnion id) ∩ insert Y ((star T Y).biUnion id)).card ≤ 1 := by
  have key : ∀ {X Y v : V}, ⟪x X, x Y⟫_ℝ ≠ 0 → X ≠ Y → v ∈ insert X ((star T X).biUnion id) → v ∈ insert Y ((star T Y).biUnion id) → ⟪x v, x X⟫_ℝ = 0 := by
    intro X Y v o n h1 h2
    simp only [Finset.mem_insert, Finset.mem_biUnion, id] at h1 h2
    rcases h1 with rfl | ⟨t, ht, h1⟩
    · rcases h2 with rfl | ⟨t, ht, h2⟩
      · exact absurd rfl n
      · exact absurd (StarsApart.base_orth (hT t (mem_star.1 ht).1) h2 (mem_star.1 ht).2 n) o
    · by_cases e : v = X
      · subst e
        rcases h2 with rfl | ⟨t, ht, h2⟩
        · exact absurd rfl n
        · exact absurd (StarsApart.base_orth (hT t (mem_star.1 ht).1) h2 (mem_star.1 ht).2 n) o
      · exact StarsApart.base_orth (hT t (mem_star.1 ht).1) h1 (mem_star.1 ht).2 e
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_inter] at ha hb
  have o' : ⟪x Y, x X⟫_ℝ ≠ 0 := fun h => o (StarsApart.sy h)
  obtain ⟨r, hr⟩ := BowTies.perp_unique (hx.ne_zero X) (hx.ne_zero a) (ray_ne hx n) (key o n ha.1 ha.2) (key o' n.symm ha.2 ha.1) (key o n hb.1 hb.2)
    (key o' n.symm hb.2 hb.1)
  exact eq_of_smul hx hr

/-- **`T` bases at three centres have at least `2 T` rays**, the centres included. -/
theorem Centred.rays_ge (C : Centred x X Y Z T) : 2 * T.card ≤ (allRays T X Y Z).card := by
  classical
  have a := star_rays C.rays C.base X
  have b := star_rays C.rays C.base Y
  have c := star_rays C.rays C.base Z
  have ab := stars_meet C.rays C.base C.neXY C.XY
  have ac := stars_meet C.rays C.base C.neXZ C.XZ
  have bc := stars_meet C.rays C.base C.neYZ C.YZ
  set A := insert X ((star T X).biUnion id)
  set B := insert Y ((star T Y).biUnion id)
  set D := insert Z ((star T Z).biUnion id)
  have e : A ∪ B ∪ D ⊆ allRays T X Y Z := by
    intro v hv
    simp only [A, B, D, Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, id, mem_star] at hv
    rw [mem_allRays]
    rcases hv with ((h | ⟨t, ht, h⟩) | (h | ⟨t, ht, h⟩)) | (h | ⟨t, ht, h⟩)
    exacts [Or.inl h, Or.inr (Or.inr (Or.inr ⟨t, ht.1, h⟩)), Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr ⟨t, ht.1, h⟩)), Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr ⟨t, ht.1, h⟩))]
  have h1 := Finset.card_union_add_card_inter A B
  have h2 := Finset.card_union_add_card_inter (A ∪ B) D
  have h3 : ((A ∪ B) ∩ D).card ≤ (A ∩ D).card + (B ∩ D).card := by rw [Finset.union_inter_distrib_right]; exact Finset.card_union_le _ _
  have h4 := Finset.card_le_card e
  have h5 : T.card ≤ (star T X).card + (star T Y).card + (star T Z).card := by
    have : T ⊆ star T X ∪ star T Y ∪ star T Z := fun t ht => by
      simp only [Finset.mem_union, mem_star]
      rcases C.centre t ht with h | h | h
      exacts [Or.inl (Or.inl ⟨ht, h⟩), Or.inl (Or.inr ⟨ht, h⟩), Or.inr ⟨ht, h⟩]
    exact (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

namespace Check

variable {m : ℕ} {D : Finset V} {L : Sys} {f : ℕ → V}

/-- The bases through the ray `f i`: at most the number of masks with bit `i`. -/
theorem Real.star_le (R : Real m D T L f) {i : ℕ} (hi : i < L.n) : (star T (f i)).card ≤ L.B.countP fun b => b.testBit i := by
  classical
  choose! g hg hg' using R.mask
  have : (star T (f i)).image g ⊆ (L.B.filter fun b => b.testBit i).toFinset := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hb
    rw [mem_star] at ht
    rw [List.mem_toFinset, List.mem_filter]
    exact ⟨hg t ht.1, (hg' t ht.1 i hi).2 ht.2⟩
  rw [List.countP_eq_length_filter, ← Finset.card_image_of_injOn (f := g) (s := star T (f i))]
  · exact (Finset.card_le_card this).trans (List.toFinset_card_le _)
  · intro s hs t ht e
    have hs := (mem_star.1 hs).1
    have ht := (mem_star.1 ht).1
    ext v
    constructor
    · intro hv
      obtain ⟨j, hj, rfl⟩ := R.cov s hs v hv
      rw [← hg' t ht j hj, ← e, hg' s hs j hj]; exact hv
    · intro hv
      obtain ⟨j, hj, rfl⟩ := R.cov t ht v hv
      rw [← hg' s hs j hj, e, hg' t ht j hj]; exact hv

/-- Pairs of labels off `D` give extra pairs. -/
theorem Real.extras_card (R : Real m D T L f) {F : Finset (ℕ × ℕ)}
    (hF : ∀ p ∈ F, p.1 < p.2 ∧ p.2 < L.n ∧ ⟪x (f p.1), x (f p.2)⟫_ℝ = 0 ∧ (¬∃ b ∈ L.B, b.testBit p.1 = true ∧ b.testBit p.2 = true) ∧ f p.1 ∉ D ∧ f p.2 ∉ D) :
    F.card ≤ (extras x T (D : Set V)).ncard := by
  classical
  have inj : Set.InjOn (fun p : ℕ × ℕ => s(f p.1, f p.2)) (F : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq e
    obtain ⟨p1, p2, -⟩ := hF _ hp
    obtain ⟨q1, q2, -⟩ := hF _ hq
    simp only at p1 p2 q1 q2
    rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [R.inj a (by omega) c (by omega) h1, R.inj b p2 d q2 h2]
    · have := R.inj a (by omega) d q2 h1
      have := R.inj b p2 c (by omega) h2
      omega
  rw [← Finset.card_image_of_injOn inj, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ extras_finite
  intro e he
  obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hF _ hp
  simp only at h1 h2 h3 h4 h5 h6
  have cov : ∀ {i}, i < L.n → f i ∉ D → f i ∈ covered T := fun hi n =>
    mem_covered.2 ((R.used _ hi).resolve_left fun h => n (R.mark _ h))
  refine ⟨f a, cov (by omega) h5, f b, cov h2 h6, h5, h6, fun e => ?_, h3, fun t ht h => ?_, rfl⟩
  · have := R.inj a (by omega) b h2 e; omega
  · obtain ⟨b', hb', e⟩ := R.mask t ht
    exact h4 ⟨b', hb', (e a (by omega)).2 h.1, (e b h2).2 h.2⟩

/-- There are at most 256 pairs of labels. -/
theorem few_all {J : Job} {y : ℕ → E} (h16 : J.n ≤ 16) (F : Finset (ℕ × ℕ)) (hF : ∀ p ∈ F, Extra J y p) : F.card ≤ 1000 := by
  have : F ⊆ Finset.range 16 ×ˢ Finset.range 16 := fun p hp => by
    have := hF p hp
    have h1 := this.1
    have h2 := this.2.1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
  have := Finset.card_le_card this
  rw [Finset.card_product, Finset.card_range] at this
  omega

end Check
end ThreeCentres
