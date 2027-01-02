import ProjectChoice.Statement

/-! # Projecting a choice repairs nine bases at any order (math-model 107zd): main theorems

READ THIS.  `onePlane` (no hypothesis), `eighteenAvailable`, `fourTwice`. -/

open scoped InnerProductSpace
open Classical Finset TriangleRules
open TwoThreefold (bases mul mem_bases)
open FewMarksThirty (times Repair)
open FourMarksNine NineInPaths

namespace ProjectChoice

variable {V : Type} [Fintype V] {x : V → E}

/-- A ray orthogonal to one mate and a ray orthogonal to the other mate have perpendicular projections. -/
theorem cr_zero {y m m' u v : E} (y0 : y ≠ 0) (m0 : m ≠ 0) (m0' : m' ≠ 0) (ym : ⟪y, m⟫_ℝ = 0) (ym' : ⟪y, m'⟫_ℝ = 0) (mm : ⟪m, m'⟫_ℝ = 0) (um : ⟪m, u⟫_ℝ = 0) (vm : ⟪m', v⟫_ℝ = 0) : cr y u v = 0 := by
  have ny := norm_ne_zero_iff.2 y0; have nm := norm_ne_zero_iff.2 m0; have nm' := norm_ne_zero_iff.2 m0'
  have unit : ∀ z : E, ‖z‖ ≠ 0 → ‖‖z‖⁻¹ • z‖ = 1 := fun z h => by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
  have z : ∀ (a b : ℝ) (p q : E), ⟪p, q⟫_ℝ = 0 → ⟪a • p, b • q⟫_ℝ = 0 := fun a b p q k => by rw [real_inner_smul_left, real_inner_smul_right, k]; ring
  have he : Orthonormal ℝ ![‖y‖⁻¹ • y, ‖m‖⁻¹ • m, ‖m'‖⁻¹ • m'] := by
    refine ⟨fun i => by fin_cases i; exacts [unit y ny, unit m nm, unit m' nm'], fun i j ij => ?_⟩
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact z _ _ _ _ ym | exact z _ _ _ _ ym' | exact z _ _ _ _ mm | (rw [real_inner_comm]; first | exact z _ _ _ _ ym | exact z _ _ _ _ ym' | exact z _ _ _ _ mm)
  have ex := FourMarksNine.inner_expand he u v
  rw [Fin.sum_univ_three] at ex
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, real_inner_smul_left, um, vm] at ex
  unfold cr; rw [ex]; field_simp; ring

/-- **Section 2.** -/
theorem onePlane : OnePlane := by
  intro V _ x hx S y yS iS hit P
  have pick : ∀ t, ∃ m, t ∈ bases (orthGraph x) → y ∈ t → m ∈ t ∧ m ≠ y ∧ ∀ s ∈ S, ⟪x m, x s⟫_ℝ ≠ 0 := fun t => by
    by_cases h : t ∈ bases (orthGraph x) ∧ y ∈ t
    swap
    · exact ⟨y, fun a b => absurd ⟨a, b⟩ h⟩
    obtain ⟨ht, yt⟩ := h
    obtain ⟨cl, c3⟩ := mem_bases.1 ht
    obtain ⟨m, m', n, e⟩ := card_eq_two.1 (show #(t.erase y) = 2 by rw [card_erase_of_mem yt, c3])
    obtain ⟨my, mt⟩ := mem_erase.1 (e ▸ mem_insert_self m {m'} : m ∈ t.erase y)
    obtain ⟨my', mt'⟩ := mem_erase.1 (e ▸ mem_insert_of_mem (mem_singleton_self m') : m' ∈ t.erase y)
    have a1 := LooseFull.base_adj ht yt mt my.symm; have a2 := LooseFull.base_adj ht yt mt' my'.symm; have a3 := LooseFull.base_adj ht mt mt' n
    by_cases k : ∀ s ∈ S, ⟪x m, x s⟫_ℝ ≠ 0
    · exact ⟨m, fun _ _ => ⟨mt, my, k⟩⟩
    by_cases k' : ∀ s ∈ S, ⟪x m', x s⟫_ℝ ≠ 0
    · exact ⟨m', fun _ _ => ⟨mt', my', k'⟩⟩
    push Not at k k'
    obtain ⟨u, uS, hu⟩ := k; obtain ⟨v, vS, hv⟩ := k'
    exfalso
    by_cases uv : u = v
    · -- then `u` and `y` are both at a right angle to `m` and `m'`
      subst uv
      have nu : ∀ m, ⟪x m, x u⟫_ℝ = 0 → u ≠ m := fun m h q => by rw [q, real_inner_self_eq_norm_sq] at h; exact norm_ne_zero_iff.2 (hx.1 m) (by simpa using h)
      have b1 : (orthGraph x).Adj m u := ⟨(nu m hu).symm, hu⟩
      have b2 : (orthGraph x).Adj m' u := ⟨(nu m' hv).symm, hv⟩
      have := FewMarksPair.unique_of_rays hx.1 hx.2 m m' y u n a1.symm a2.symm b1 b2
      exact yS (this ▸ uS)
    · exact P u uS v vS uv (cr_zero (hx.1 y) (hx.1 m) (hx.1 m') a1.2 a2.2 a3.2 hu hv)
  choose f hf using pick
  refine ⟨{w | w ∈ S ∨ ∃ t ∈ bases (orthGraph x), y ∈ t ∧ w = f t}, fun v hv => Or.inl hv, ?_, fun t ht => ?_⟩
  · rintro a (ha | ⟨t, ht, yt, rfl⟩) b (hb | ⟨s, hs, ys, rfl⟩) k
    · exact iS a ha b hb k
    · exact (hf s hs ys).2.2 a ha k.symm.2
    · exact (hf t ht yt).2.2 b hb k.2
    · obtain ⟨m1, m2, -⟩ := hf t ht yt; obtain ⟨n1, n2, -⟩ := hf s hs ys
      have a1 := LooseFull.base_adj ht yt m1 m2.symm; have a2 := LooseFull.base_adj hs ys n1 n2.symm
      have T : ({y, f t, f s} : Finset V) ∈ bases (orthGraph x) := mem_bases.2 ⟨by
        intro p hp q hq pq
        have hp : p = y ∨ p = f t ∨ p = f s := by simpa using hp
        have hq : q = y ∨ q = f t ∨ q = f s := by simpa using hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        exacts [absurd rfl pq, a1, a2, a1.symm, absurd rfl pq, k, a2.symm, k.symm, absurd rfl pq], by rw [card_insert_of_notMem (by simp [a1.ne, a2.ne]), card_pair k.ne]⟩
      have e1 := uniq hx T ht m2.symm (by simp) (by simp) yt m1
      have e2 := uniq hx T hs n2.symm (by simp) (by simp) ys n1
      exact k.ne (by rw [← e1, e2])
  · by_cases yt : y ∈ t
    · exact ⟨f t, (hf t ht yt).1, Or.inr ⟨t, ht, yt, rfl⟩⟩
    · obtain ⟨v, h1, h2⟩ := hit t ht yt; exact ⟨v, h1, Or.inl h2⟩

theorem missed_mem {u v : V} {t : Finset V} : t ∈ missed (orthGraph x) u v ↔ t ∈ bases (orthGraph x) ∧ u ∉ t ∧ v ∉ t := by simp [missed]

theorem missed_nine {u v : V} (n9 : #(missed (orthGraph x) u v) = 9) : Nine (orthGraph x) (missed (orthGraph x) u v) :=
  ⟨filter_subset _ _, n9, fun t ht k => missed_mem.2 ⟨ht, fun h => by obtain ⟨s, hs, a⟩ := k u h; exact (missed_mem.1 hs).2.1 a, fun h => by obtain ⟨s, hs, a⟩ := k v h; exact (missed_mem.1 hs).2.2 a⟩⟩

/-- A repair together with the two choices. -/
theorem good_of_repair {u v : V} (c : ¬(orthGraph x).Adj u v) (n9 : #(missed (orthGraph x) u v) = 9) {M : Set V} (hM : ∀ w, w ∈ M ↔ (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w) (h : Repair (orthGraph x) (missed (orthGraph x) u v) M) : Good x u v := by
  obtain ⟨I, h1, h2, h3⟩ := h
  have nu : ∀ b ∈ I, ¬(orthGraph x).Adj u b := fun b hb k => h1 b hb ((hM b).2 (Or.inl k))
  have nv : ∀ b ∈ I, ¬(orthGraph x).Adj v b := fun b hb k => h1 b hb ((hM b).2 (Or.inr k))
  obtain ⟨J, hJ⟩ : ∃ J : Set V, ∀ w, w ∈ J ↔ w = u ∨ w = v ∨ w ∈ I := ⟨{w | w = u ∨ w = v ∨ w ∈ I}, fun _ => Iff.rfl⟩
  refine ⟨J, (hJ u).2 (Or.inl rfl), (hJ v).2 (Or.inr (Or.inl rfl)), fun a ha b hb k => ?_, ?_⟩
  · rcases (hJ a).1 ha with e | e | e <;> rcases (hJ b).1 hb with e' | e' | e'
    · rw [e, e'] at k; exact k.ne rfl
    · rw [e, e'] at k; exact c k
    · rw [e] at k; exact nu b e' k
    · rw [e, e'] at k; exact c k.symm
    · rw [e, e'] at k; exact k.ne rfl
    · rw [e] at k; exact nv b e' k
    · rw [e'] at k; exact nu a e k.symm
    · rw [e'] at k; exact nv a e k.symm
    · exact h2 a e b e' k
  · have a := card_filter_add_card_filter_not (s := bases (orthGraph x)) fun t => ∃ a ∈ t, a ∈ J
    have sub : ({t ∈ bases (orthGraph x) | ¬∃ a ∈ t, a ∈ J} : Finset _) ⊆ ({t ∈ missed (orthGraph x) u v | ¬∃ a ∈ t, a ∈ I} : Finset _) := fun t ht => by
      obtain ⟨tb, k⟩ := mem_filter.1 ht
      exact mem_filter.2 ⟨missed_mem.2 ⟨tb, fun q => k ⟨u, q, (hJ u).2 (Or.inl rfl)⟩, fun q => k ⟨v, q, (hJ v).2 (Or.inr (Or.inl rfl))⟩⟩, fun ⟨w, q, r⟩ => k ⟨w, q, (hJ w).2 (Or.inr (Or.inr r))⟩⟩
    have b := card_filter_add_card_filter_not (s := missed (orthGraph x) u v) fun t => ∃ a ∈ t, a ∈ I
    have c' := card_le_card sub
    have h3' : 8 ≤ #{t ∈ missed (orthGraph x) u v | ∃ a ∈ t, a ∈ I} := by convert h3
    omega

/-- **The corollary of 107zf.** -/
theorem eighteenAvailable (C : Placements) : EighteenAvailable := by
  intro V _ x ks u v uv c n9 m5 a18
  have hx : BowTies.IsRays x := ⟨ks.ne_zero, ks.not_parallel⟩
  by_cases r : Repair (orthGraph x) (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w}
  · exact good_of_repair c n9 (fun _ => Iff.rfl) r
  obtain ⟨S, uS, vS, iS, hit, P⟩ := C V x hx _ u v (missed_nine n9) uv c (fun t ht => (missed_mem.1 ht).2) m5 a18 r
  obtain ⟨I, -, h2, h3⟩ := onePlane V x hx S v vS iS (fun t ht vt => by
    by_cases ut : u ∈ t
    · exact ⟨u, ut, uS⟩
    · exact hit t (missed_mem.2 ⟨ht, ut, vt⟩)) P
  exact absurd h3 fun h3 => GeneratingMinimum.no_ks ks h2 h3

/-- **The theorem of 107zd.** -/
theorem fourTwice (C : Placements) (F : FourMarksRepair.FourMarks) : FourTwice := by
  intro V _ x ks u v uv c n9 m5 tw r4
  have N := missed_nine n9
  by_cases m4 : nm (missed (orthGraph x) u v) {w | (orthGraph x).Adj u w ∨ (orthGraph x).Adj v w} ≤ 4
  · exact good_of_repair c n9 (fun _ => Iff.rfl) (F V x ⟨ks.ne_zero, ks.not_parallel⟩ _ _ N m4)
  · have t := total_twice N tw
    exact eighteenAvailable C V x ks u v uv c n9 m5 (by omega)

end ProjectChoice
