import ForcedOne.Closing
import FifteenActive.Price

/-! # A direction gets a 1 and closed mistakes are avoided, at the price of two rays per mistake -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive BowTies

namespace ForcedOne

/-- Every ray of a context of two rays lies in a second context of the graph with fifteen rays. -/
theorem second_context : ∀ s ∈ contexts, s.card ≤ 2 → ∀ i ∈ s, ∃ s' ∈ contexts, i ∈ s' ∧ s' ≠ s := by
  decide +kernel

/-- **Closers.**  `v` is any direction and every mistake `k` (two rays `z k false`, `z k true`) is closed for
`v`.  If the active rays and two more per mistake are at most fifteen, and there is a mistake, then some
colouring has no ray at a right angle to `v`, and no mistake has both rays at 1.  The enumeration at
fifteen is used twice: fourteen rays never suffice, and with fifteen a closer would lie in two
contexts. -/
theorem closers (h : Enumeration) {W : Type} {y : W → E} (hy : IsRays y) {v : E}
    (hv : v ≠ 0) [Fintype {w // Active y v w}] {J : Type} [Fintype J] [Nonempty J] {z : J → Bool → W}
    (hc : ∀ k, Closed v (y (z k false)) (y (z k true)))
    (hle : Fintype.card {w // Active y v w} + 2 * Fintype.card J ≤ 15) :
    ∃ c : Set W, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪y a, y b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases y, ∃ a ∈ t, a ∈ c) ∧
      (∀ a ∈ c, ⟪y a, v⟫_ℝ ≠ 0) ∧ ∀ k, ¬(z k false ∈ c ∧ z k true ∈ c) := by
  classical
  by_contra hno
  push Not at hno
  let J' := {k // ∃ a b : E, ⟪a, v⟫_ℝ ≠ 0 ∧ ⟪b, v⟫_ℝ ≠ 0 ∧ ⟪a, y (z k false)⟫_ℝ = 0 ∧
    ⟪b, y (z k true)⟫_ℝ = 0 ∧ ⟪a, b⟫_ℝ = 0 ∧ v ∈ Submodule.span ℝ {a, b}}
  choose A B Av Bv Az Bz AB sp using fun k : J' => k.2
  let src : {w // Active y v w} ⊕ J' × Bool → E :=
    Sum.elim (fun w => y w.1) fun q => bif q.2 then B q.1 else A q.1
  have ne_of : ∀ {a : E}, ⟪a, v⟫_ℝ ≠ 0 → a ≠ 0 := by rintro a h rfl; exact h (inner_zero_left _)
  have src_v : ∀ s, ⟪src s, v⟫_ℝ ≠ 0 := by
    rintro (w | ⟨k, b⟩)
    · exact w.2.1
    · cases b; exacts [Av k, Bv k]
  have off : ∀ {a b : E}, ⟪a, v⟫_ℝ ≠ 0 → ⟪b, v⟫_ℝ ≠ 0 → ⟪a, b⟫_ℝ = 0 → ∀ r : ℝ, a ≠ r • v := by
    rintro _ b ha hb hab r rfl
    rw [real_inner_smul_left] at ha hab
    have hr : r ≠ 0 := by rintro rfl; simp at ha
    exact hb (symm0 ((mul_eq_zero.1 hab).resolve_left hr))
  have src_n : ∀ s, ∀ r : ℝ, src s ≠ r • v := by
    rintro (w | ⟨k, b⟩)
    · exact w.2.2
    · cases b
      exacts [off (Av k) (Bv k) (AB k), off (Bv k) (Av k) (symm0 (AB k))]
  have src_0 : ∀ s, src s ≠ 0 := fun s => ne_of (src_v s)
  let S : Setoid ({w // Active y v w} ⊕ J' × Bool) :=
    ⟨fun s t => Dir (src s) (src t), fun s => Dir.refl _, fun h => h.symm, fun h h' => h.trans h'⟩
  let yy : Quotient S → E := fun q => src q.out
  let mk : ({w // Active y v w} ⊕ J' × Bool) → Quotient S := fun s => Quotient.mk S s
  have dmk : ∀ s, Dir (yy (mk s)) (src s) := fun s => Quotient.mk_out (s := S) s
  have omk : ∀ s t, ⟪yy (mk s), yy (mk t)⟫_ℝ = 0 ↔ ⟪src s, src t⟫_ℝ = 0 := fun s t => (dmk s).inner (dmk t)
  have mk_eq : ∀ {s t}, mk s = mk t → Dir (src s) (src t) := fun h => Quotient.exact h
  have smem : ∀ s (T : Finset (Quotient S)), mk s ∈ T →
      src s ∈ Submodule.span ℝ (yy '' (T : Set (Quotient S))) := by
    intro s T hs
    obtain ⟨r, -, e⟩ := (dmk s).symm
    rw [e]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hs, rfl⟩)
  let qa : {w // Active y v w} → Quotient S := fun w => mk (Sum.inl w)
  let qb : J' → Bool → Quotient S := fun k b => mk (Sum.inr (k, b))
  let C : Set (Finset (Quotient S)) :=
    {T | ∃ t ∈ activeContexts y v (bases y), T = t.image qa} ∪ {T | ∃ k, T = {qb k false, qb k true}}
  have self : ∀ {a : E}, a ≠ 0 → ⟪a, a⟫_ℝ ≠ 0 := fun h => inner_self_ne_zero.2 h
  have hg : IsGHZ yy v C := by
    refine ⟨hv, fun q => src_0 _, ?_, ?_, ?_, ?_⟩
    · intro q q' hne r e
      apply hne
      have hr : r ≠ 0 := by rintro rfl; exact src_0 q'.out (by rw [show src q'.out = yy q' from rfl, e, zero_smul])
      exact (Quotient.out_equiv_out.1 (show Dir (src q'.out) (src q.out) from ⟨r, hr, e⟩)).symm
    · rintro T (⟨t, ⟨t0, ht0, -, hm⟩, rfl⟩ | ⟨k, rfl⟩) a ha b hb hab
      · obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hb
        exact (omk _ _).2 (ht0.2 _ ((hm _).1 ha') _ ((hm _).1 hb') fun e => hab (by rw [Subtype.ext e]))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact (omk _ _).2 (AB k)
        · exact (omk _ _).2 (symm0 (AB k))
        · exact absurd rfl hab
    · rintro T (⟨t, ⟨t0, ht0, hn, hm⟩, rfl⟩ | ⟨k, rfl⟩)
      · refine Submodule.span_le.2 ?_ (span_active hy.ne_zero ht0.2 (mem_span_base hy.ne_zero ht0 v))
        rintro _ ⟨w, ⟨hw, hwv⟩, rfl⟩
        exact smem (Sum.inl ⟨w, hwv, hn w hw⟩) _ (Finset.mem_image_of_mem _ ((hm _).2 hw))
      · refine Submodule.span_le.2 ?_ (sp k)
        rintro _ (rfl | rfl)
        · exact smem (Sum.inr (k, false)) _ (by simp [qb])
        · exact smem (Sum.inr (k, true)) _ (by simp [qb])
    · intro c hci
      by_contra hhit
      push Not at hhit
      have vv := self hv
      obtain ⟨k, k0, k1⟩ := hno {w | Dir (y w) v ∨ ∃ h : Active y v w, qa ⟨w, h⟩ ∈ c} (by
          rintro a (da | ⟨ha, hac⟩) b (db | ⟨hb, hbc⟩) hab
          · exact absurd (not_dir hy.not_parallel (da.trans db.symm)) (Ne.symm hab)
          · rw [Ne, da.zero_iff, real_inner_comm]; exact hb.1
          · rw [real_inner_comm, Ne, db.zero_iff, real_inner_comm]; exact ha.1
          · intro h0
            refine hci _ hac _ hbc (fun e => ?_) ((omk _ _).2 h0)
            exact hab (not_dir hy.not_parallel (mk_eq e)).symm) (by
          intro t0 ht0
          by_cases hd : ∃ w ∈ t0, Dir (y w) v
          · obtain ⟨w, hw, d⟩ := hd; exact ⟨w, hw, Or.inl d⟩
          · push Not at hd
            obtain ⟨q, hq, hqc⟩ := hhit _ (Or.inl ⟨t0.subtype (Active y v), ⟨t0, ht0, fun w hw r e =>
              hd w hw ⟨r, by rintro rfl; exact hy.ne_zero w (by rw [e, zero_smul]), e⟩,
              fun w => Finset.mem_subtype⟩, rfl⟩)
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hq
            exact ⟨w.1, Finset.mem_subtype.1 hw, Or.inr ⟨w.2, hqc⟩⟩) (by
          rintro a (d | ⟨ha, -⟩)
          · rw [Ne, d.zero_iff]; exact vv
          · exact ha.1)
      have nov : ∀ b, z k b ∈ {w | Dir (y w) v ∨ ∃ h : Active y v w, qa ⟨w, h⟩ ∈ c} → ⟪y (z k b), v⟫_ℝ ≠ 0 := by
        rintro b (d | ⟨ha, -⟩)
        · rw [Ne, d.zero_iff]; exact vv
        · exact ha.1
      rcases hc k with h0 | h0 | h0
      · exact nov _ k0 h0
      · exact nov _ k1 h0
      have clash : ∀ b, z k b ∈ {w | Dir (y w) v ∨ ∃ h : Active y v w, qa ⟨w, h⟩ ∈ c} →
          qb ⟨k, h0⟩ b ∈ c → False := by
        have o : ∀ b, ⟪src (Sum.inr (⟨k, h0⟩, b)), y (z k b)⟫_ℝ = 0 := by
          intro b; cases b; exacts [Az ⟨k, h0⟩, Bz ⟨k, h0⟩]
        rintro b (d | ⟨ha, hac⟩) hb
        · exact src_v (Sum.inr (⟨k, h0⟩, b)) (symm0 ((d.zero_iff _).1 (symm0 (o b))))
        · refine hci _ hb _ hac (fun e => ?_) ((omk _ _).2 (o b))
          have d := mk_eq e
          exact self (src_0 (Sum.inr (⟨k, h0⟩, b))) (symm0 ((d.zero_iff _).2 (symm0 (o b))))
      obtain ⟨q, hq, hqc⟩ := hhit _ (Or.inr ⟨⟨k, h0⟩, rfl⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · exact clash false k0 hqc
      · exact clash true k1 hqc
  have hact : ∀ q, Active yy v q := fun q => ⟨src_v _, src_n _⟩
  have c1 : 15 ≤ Fintype.card (Quotient S) := h.1 _ yy v C hg hact
  have c2 : Fintype.card (Quotient S) ≤ Fintype.card ({w // Active y v w} ⊕ J' × Bool) :=
    Fintype.card_quotient_le S
  have c3 : Fintype.card ({w // Active y v w} ⊕ J' × Bool) =
      Fintype.card {w // Active y v w} + Fintype.card J' * 2 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  have c4 : Fintype.card J' ≤ Fintype.card J := Fintype.card_subtype_le _
  have c5 : 0 < Fintype.card J := Fintype.card_pos
  have c6 : 0 < Fintype.card J' := by omega
  obtain ⟨k0⟩ := Fintype.card_pos_iff.1 c6
  have inj : Function.Injective mk :=
    ((Fintype.bijective_iff_surjective_and_card mk).2 ⟨Quotient.mk_surjective, by omega⟩).1
  obtain ⟨l, hl, hP⟩ := h.2 _ yy v C hg hact (by omega)
  have hC := contexts_unique hg hl hP
  have t0 : ({qb k0 false, qb k0 true} : Finset (Quotient S)) ∈ C := Or.inr ⟨k0, rfl⟩
  rw [hC] at t0
  obtain ⟨s0, hs0, e0⟩ := t0
  have sub0 := contexts_sub s0 hs0
  obtain ⟨i, hi, ei⟩ := hl.surjOn (Set.mem_univ (qb k0 false))
  have his : i ∈ s0 := (e0 i hi).1 (by rw [ei]; simp)
  obtain ⟨s1, hs1, hi1, hne⟩ := second_context s0 hs0 (by
    rw [← Finset.card_image_of_injOn (hl.injOn.mono (Finset.coe_subset.2 sub0))]
    refine (Finset.card_le_card fun q hq => ?_).trans (Finset.card_le_two (a := qb k0 false) (b := qb k0 true))
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    exact (e0 j (sub0 hj)).2 hj) i his
  have sub1 := contexts_sub s1 hs1
  have e1 : ∀ j ∈ actives, l j ∈ s1.image l ↔ j ∈ s1 := by
    intro j hj
    rw [Finset.mem_image]
    exact ⟨fun ⟨j', hj', e⟩ => hl.injOn (sub1 hj') hj e ▸ hj', fun h => ⟨j, h, rfl⟩⟩
  have t1 : s1.image l ∈ C := by rw [hC]; exact ⟨s1, hs1, e1⟩
  have m1 : qb k0 false ∈ s1.image l := by rw [← ei]; exact (e1 i hi).2 hi1
  rcases t1 with ⟨t, -, e⟩ | ⟨k, e⟩
  · rw [e] at m1
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 m1
    exact absurd (inj hw) (by simp)
  · rw [e] at m1
    have : k = k0 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at m1
      rcases m1 with m1 | m1
      · have := inj m1; simp only [Sum.inr.injEq, Prod.mk.injEq] at this; exact this.1.symm
      · have := inj m1; simp at this
    subst this
    apply hne
    ext j
    constructor
    · intro hj; exact (e0 j (sub1 hj)).1 (e ▸ (e1 j (sub1 hj)).2 hj)
    · intro hj; exact (e1 j (sub0 hj)).1 (e ▸ (e0 j (sub0 hj)).2 hj)

end ForcedOne
