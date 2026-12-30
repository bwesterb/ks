import FlatFits.Generic

/-!
# From placements of connected cores to placements of everything  (math-model 022, "Sufficiency")

Systems here need not use all vertices of `V`; `FaithfulOn x T` speaks about the rays of `T` only.
-/

open scoped InnerProductSpace
open TriangleRules SimpleGraph Finset

namespace FlatFits

variable {V : Type*}

theorem FaithfulOn.faithful {x : V → E} {T : Finset (Finset V)} (h : FaithfulOn x T)
    (h3 : ∀ t ∈ T, t.card = 3) (hc : ∀ v, Covered T v) : Faithful x T where
  ne_zero v := h.ne_zero v (hc v)
  not_parallel v w := h.not_parallel v w (hc v) (hc w)
  bases t ht := ⟨h3 t ht, fun v _ => h.ne_zero v (hc v),
    fun v hv w hw hvw => (h.orth_iff v w (hc v) (hc w) hvw).2 ⟨t, ht, hv, hw⟩⟩
  only v w hvw := (h.orth_iff v w (hc v) (hc w) hvw).1

theorem Faithful.faithfulOn {x : V → E} {T : Finset (Finset V)} (h : Faithful x T) :
    FaithfulOn x T where
  ne_zero v _ := h.ne_zero v
  not_parallel v w _ _ := h.not_parallel v w
  orth_iff v w _ _ hvw := ⟨h.only v w hvw, fun ⟨t, ht, hv, hw⟩ => (h.bases t ht).2.2 v hv w hw hvw⟩

theorem covered_finite (T : Finset (Finset V)) : {v | Covered T v}.Finite := by
  have : {v | Covered T v} = ⋃ t ∈ T, (t : Set V) := by ext v; simp [Covered]
  rw [this]; exact T.finite_toSet.biUnion fun t _ => t.finite_toSet

open Classical in
set_option maxHeartbeats 2000000 in
/-- **Putting back a base with at most one old ray** (math-model 022). -/
theorem attach {T : Finset (Finset V)} {x : V → E} (h : FaithfulOn x T) {s p q : V} (sp : s ≠ p)
    (sq : s ≠ q) (pq : p ≠ q) (hp : ¬Covered T p) (hq : ¬Covered T q) :
    ∃ y, FaithfulOn y (insert {s, p, q} T) := by
  -- a vector `a` for `s`: the old one, or a general one
  have ha : ∃ a : E, a ≠ 0 ∧ (Covered T s → a = x s) ∧ ∀ v, Covered T v → v ≠ s →
      (∀ r : ℝ, x v ≠ r • a) ∧ (⟪a, x v⟫_ℝ = 0 ↔ ∃ t ∈ T, s ∈ t ∧ v ∈ t) := by
    by_cases hs : Covered T s
    · exact ⟨x s, h.ne_zero s hs, fun _ => rfl, fun v hv hvs =>
        ⟨h.not_parallel s v hs hv hvs.symm, h.orth_iff s v hs hv hvs.symm⟩⟩
    · obtain ⟨a, a0, ha⟩ := exists_generic (x '' {v | Covered T v}) ((covered_finite T).image x)
        (by rintro _ ⟨v, hv, rfl⟩; exact h.ne_zero v hv)
      refine ⟨a, a0, fun k => absurd k hs, fun v hv _ => ?_⟩
      have := ha (x v) ⟨v, hv, rfl⟩
      exact ⟨this.2, fun k => absurd k this.1, fun ⟨t, ht, h1, _⟩ => absurd ⟨t, ht, h1⟩ hs⟩
  obtain ⟨a, a0, -, ha⟩ := ha
  obtain ⟨P, Q, P0, Q0, Pa, Qa, PQ, hPQ⟩ := exists_base a a0 (x '' {v | Covered T v ∧ v ≠ s})
    (((covered_finite T).subset fun v hv => hv.1).image x)
    (by rintro _ ⟨v, hv, rfl⟩; exact (ha v hv.1 hv.2).1)
  have hPQ : ∀ v, Covered T v → v ≠ s → ⟪P, x v⟫_ℝ ≠ 0 ∧ ⟪Q, x v⟫_ℝ ≠ 0 :=
    fun v hv hs => hPQ _ ⟨v, ⟨hv, hs⟩, rfl⟩
  let y : V → E := fun v => if v = p then P else if v = q then Q else if v = s then a else x v
  have yp : y p = P := by simp [y]
  have yq : y q = Q := by simp [y, pq.symm]
  have ys : y s = a := by simp [y, sp, sq]
  have yv : ∀ v, Covered T v → v ≠ s → y v = x v := by
    intro v hv hs
    have h1 : v ≠ p := by rintro rfl; exact hp hv
    have h2 : v ≠ q := by rintro rfl; exact hq hv
    simp [y, h1, h2, hs]
  have cov : ∀ v, Covered (insert {s, p, q} T) v → v = s ∨ v = p ∨ v = q ∨ (Covered T v ∧ v ≠ s) := by
    rintro v ⟨t, ht, hv⟩
    rcases mem_insert.1 ht with rfl | ht
    · simp only [mem_insert, mem_singleton] at hv; tauto
    · by_cases hs : v = s
      · exact Or.inl hs
      · exact Or.inr (Or.inr (Or.inr ⟨⟨t, ht, hv⟩, hs⟩))
  have new : ∀ v w, v ∈ ({s, p, q} : Finset V) → w ∈ ({s, p, q} : Finset V) →
      ∃ t ∈ insert {s, p, q} T, v ∈ t ∧ w ∈ t := fun v w hv hw => ⟨_, mem_insert_self _ _, hv, hw⟩
  -- a private ray and an old ray lie in no common triple
  have none : ∀ z, (z = p ∨ z = q) → ∀ v, Covered T v → v ≠ s →
      ¬∃ t ∈ insert {s, p, q} T, z ∈ t ∧ v ∈ t := by
    rintro z hz v hv hs ⟨t, ht, h1, h2⟩
    have v1 : v ≠ p := by rintro rfl; exact hp hv
    have v2 : v ≠ q := by rintro rfl; exact hq hv
    rcases mem_insert.1 ht with rfl | hT
    · simp only [mem_insert, mem_singleton] at h2; tauto
    · rcases hz with rfl | rfl
      · exact hp ⟨t, hT, h1⟩
      · exact hq ⟨t, hT, h1⟩
  have n0 : ∀ v, Covered (insert {s, p, q} T) v → y v ≠ 0 := by
    intro v hv
    rcases cov v hv with rfl | rfl | rfl | ⟨h1, h2⟩
    · rwa [ys]
    · rwa [yp]
    · rwa [yq]
    · rw [yv v h1 h2]; exact h.ne_zero v h1
  -- orthogonality, for unordered pairs
  have O : ∀ v w, Covered (insert {s, p, q} T) v → Covered (insert {s, p, q} T) w → v ≠ w →
      (⟪y v, y w⟫_ℝ = 0 ↔ ∃ t ∈ insert {s, p, q} T, v ∈ t ∧ w ∈ t) := by
    have comm : ∀ v w, (⟪y v, y w⟫_ℝ = 0 ↔ ∃ t ∈ insert {s, p, q} T, v ∈ t ∧ w ∈ t) →
        (⟪y w, y v⟫_ℝ = 0 ↔ ∃ t ∈ insert {s, p, q} T, w ∈ t ∧ v ∈ t) := by
      intro v w k
      rw [real_inner_comm, k]; simp only [and_comm]
    have Osp : ⟪y s, y p⟫_ℝ = 0 ↔ ∃ t ∈ insert {s, p, q} T, s ∈ t ∧ p ∈ t :=
      iff_of_true (by rw [ys, yp, real_inner_comm]; exact Pa) (new _ _ (by simp) (by simp))
    have Osq : ⟪y s, y q⟫_ℝ = 0 ↔ ∃ t ∈ insert {s, p, q} T, s ∈ t ∧ q ∈ t :=
      iff_of_true (by rw [ys, yq, real_inner_comm]; exact Qa) (new _ _ (by simp) (by simp))
    have Opq : ⟪y p, y q⟫_ℝ = 0 ↔ ∃ t ∈ insert {s, p, q} T, p ∈ t ∧ q ∈ t :=
      iff_of_true (by rw [yp, yq]; exact PQ) (new _ _ (by simp) (by simp))
    have Opv : ∀ v, Covered T v → v ≠ s →
        (⟪y p, y v⟫_ℝ = 0 ↔ ∃ t ∈ insert {s, p, q} T, p ∈ t ∧ v ∈ t) := fun v hv hs =>
      iff_of_false (by rw [yp, yv v hv hs]; exact (hPQ v hv hs).1) (none p (Or.inl rfl) v hv hs)
    have Oqv : ∀ v, Covered T v → v ≠ s →
        (⟪y q, y v⟫_ℝ = 0 ↔ ∃ t ∈ insert {s, p, q} T, q ∈ t ∧ v ∈ t) := fun v hv hs =>
      iff_of_false (by rw [yq, yv v hv hs]; exact (hPQ v hv hs).2) (none q (Or.inr rfl) v hv hs)
    -- an old pair lies in the new triple only if it is not a pair
    have old : ∀ v w, Covered T w → w ≠ s → ((∃ t ∈ insert {s, p, q} T, v ∈ t ∧ w ∈ t) ↔
        ∃ t ∈ T, v ∈ t ∧ w ∈ t) := by
      intro v w hw hs
      constructor
      · rintro ⟨t, ht, h1, h2⟩
        rcases mem_insert.1 ht with rfl | ht
        · have w1 : w ≠ p := by rintro rfl; exact hp hw
          have w2 : w ≠ q := by rintro rfl; exact hq hw
          simp only [mem_insert, mem_singleton] at h2; tauto
        · exact ⟨t, ht, h1, h2⟩
      · rintro ⟨t, ht, h1, h2⟩; exact ⟨t, mem_insert_of_mem ht, h1, h2⟩
    have Osv : ∀ v, Covered T v → v ≠ s →
        (⟪y s, y v⟫_ℝ = 0 ↔ ∃ t ∈ insert {s, p, q} T, s ∈ t ∧ v ∈ t) := fun v hv hs => by
      rw [ys, yv v hv hs, old s v hv hs]; exact (ha v hv hs).2
    intro v w hv hw hvw
    rcases cov v hv with rfl | rfl | rfl | ⟨h1, h2⟩ <;>
      rcases cov w hw with rfl | rfl | rfl | ⟨k1, k2⟩
    · exact absurd rfl hvw
    · exact Osp
    · exact Osq
    · exact Osv w k1 k2
    · exact comm _ _ Osp
    · exact absurd rfl hvw
    · exact Opq
    · exact Opv w k1 k2
    · exact comm _ _ Osq
    · exact comm _ _ Opq
    · exact absurd rfl hvw
    · exact Oqv w k1 k2
    · exact comm _ _ (Osv v h1 h2)
    · exact comm _ _ (Opv v h1 h2)
    · exact comm _ _ (Oqv v h1 h2)
    · rw [yv v h1 h2, yv w k1 k2, old v w k1 k2]; exact h.orth_iff v w h1 k1 hvw
  -- different lines
  have two : ∀ {u v : E}, u ≠ 0 → ⟪u, v⟫_ℝ = 0 → ∀ r : ℝ, u ≠ r • v := by
    intro u v hu h0 r e
    exact hu (inner_self_eq_zero.1 (orth_of_mul e h0))
  have npar : ∀ v w, Covered (insert {s, p, q} T) v → Covered (insert {s, p, q} T) w → v ≠ w →
      ∀ r : ℝ, y w ≠ r • y v := by
    intro v w hv hw hvw r
    rcases cov v hv with rfl | rfl | rfl | ⟨h1, h2⟩ <;>
      rcases cov w hw with rfl | rfl | rfl | ⟨k1, k2⟩
    · exact absurd rfl hvw
    · rw [ys, yp]; exact two P0 Pa r
    · rw [ys, yq]; exact two Q0 Qa r
    · rw [ys, yv w k1 k2]; exact (ha w k1 k2).1 r
    · rw [ys, yp]; exact two a0 (by rw [real_inner_comm]; exact Pa) r
    · exact absurd rfl hvw
    · rw [yp, yq]; exact two Q0 (by rw [real_inner_comm]; exact PQ) r
    · rw [yp, yv w k1 k2]
      exact fun e => (hPQ w k1 k2).2 (orth_of_mul e (by rw [real_inner_comm]; exact PQ))
    · rw [ys, yq]; exact two a0 (by rw [real_inner_comm]; exact Qa) r
    · rw [yp, yq]; exact two P0 PQ r
    · exact absurd rfl hvw
    · rw [yq, yv w k1 k2]; exact fun e => (hPQ w k1 k2).1 (orth_of_mul e PQ)
    · rw [ys, yv v h1 h2]
      exact par_symm a0 (ha v h1 h2).1 r
    · rw [yp, yv v h1 h2]
      refine par_symm P0 (fun r e => (hPQ v h1 h2).2 (orth_of_mul e ?_)) r
      rw [real_inner_comm]; exact PQ
    · rw [yq, yv v h1 h2]
      exact par_symm Q0 (fun r e => (hPQ v h1 h2).1 (orth_of_mul e PQ)) r
    · rw [yv v h1 h2, yv w k1 k2]; exact h.not_parallel v w h1 k1 hvw r
  exact ⟨y, n0, npar, O⟩

open Classical in
/-- **Two systems without common rays**: turn one of them (math-model 022). -/
theorem join {T S : Finset (Finset V)} {x y : V → E} (h : FaithfulOn x T) (k : FaithfulOn y S)
    (hd : ∀ v, Covered T v → ¬Covered S v) : ∃ z, FaithfulOn z (T ∪ S) := by
  obtain ⟨f, hf⟩ := exists_rotation (x '' {v | Covered T v}) (y '' {v | Covered S v})
    ((covered_finite T).image x) ((covered_finite S).image y)
    (by rintro _ ⟨v, hv, rfl⟩; exact h.ne_zero v hv) (by rintro _ ⟨v, hv, rfl⟩; exact k.ne_zero v hv)
  have hf : ∀ v w, Covered T v → Covered S w → ⟪x v, f (y w)⟫_ℝ ≠ 0 ∧ ∀ r : ℝ, f (y w) ≠ r • x v :=
    fun v w hv hw => hf _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
  let z : V → E := fun v => if Covered T v then x v else f (y v)
  have zT : ∀ v, Covered T v → z v = x v := fun v hv => by simp [z, hv]
  have zS : ∀ v, Covered S v → z v = f (y v) := fun v hv => by
    have : ¬Covered T v := fun q => hd v q hv
    simp [z, this]
  have cov : ∀ v, Covered (T ∪ S) v → Covered T v ∨ Covered S v := by
    rintro v ⟨t, ht, hv⟩
    exact (mem_union.1 ht).imp (fun q => ⟨t, q, hv⟩) fun q => ⟨t, q, hv⟩
  have fy : ∀ w, Covered S w → f (y w) ≠ 0 := fun w hw => by simpa using k.ne_zero w hw
  have inT : ∀ v w, Covered T v → ((∃ t ∈ T ∪ S, v ∈ t ∧ w ∈ t) ↔ ∃ t ∈ T, v ∈ t ∧ w ∈ t) := by
    intro v w hv
    refine ⟨fun ⟨t, ht, h1, h2⟩ => ?_, fun ⟨t, ht, q⟩ => ⟨t, mem_union_left _ ht, q⟩⟩
    rcases mem_union.1 ht with ht | ht
    · exact ⟨t, ht, h1, h2⟩
    · exact absurd ⟨t, ht, h1⟩ (hd v hv)
  have inS : ∀ v w, Covered S v → ((∃ t ∈ T ∪ S, v ∈ t ∧ w ∈ t) ↔ ∃ t ∈ S, v ∈ t ∧ w ∈ t) := by
    intro v w hv
    refine ⟨fun ⟨t, ht, h1, h2⟩ => ?_, fun ⟨t, ht, q⟩ => ⟨t, mem_union_right _ ht, q⟩⟩
    rcases mem_union.1 ht with ht | ht
    · exact absurd hv (hd v ⟨t, ht, h1⟩)
    · exact ⟨t, ht, h1, h2⟩
  refine ⟨z, fun v hv => ?_, fun v w hv hw hvw r => ?_, fun v w hv hw hvw => ?_⟩
  · rcases cov v hv with hv | hv
    · rw [zT v hv]; exact h.ne_zero v hv
    · rw [zS v hv]; exact fy v hv
  · rcases cov v hv with hv | hv <;> rcases cov w hw with hw | hw
    · rw [zT v hv, zT w hw]; exact h.not_parallel v w hv hw hvw r
    · rw [zT v hv, zS w hw]; exact (hf v w hv hw).2 r
    · rw [zS v hv, zT w hw]; exact par_symm (h.ne_zero w hw) (hf w v hw hv).2 r
    · rw [zS v hv, zS w hw, ← map_smul]
      exact fun e => k.not_parallel v w hv hw hvw r (f.injective e)
  · rcases cov v hv with hv | hv <;> rcases cov w hw with hw | hw
    · rw [zT v hv, zT w hw, inT v w hv]; exact h.orth_iff v w hv hw hvw
    · rw [zT v hv, zS w hw, inT v w hv]
      exact iff_of_false (hf v w hv hw).1 fun ⟨t, ht, _, h2⟩ => hd w ⟨t, ht, h2⟩ hw
    · rw [zS v hv, zT w hw, inS v w hv]
      exact iff_of_false (by rw [real_inner_comm]; exact (hf w v hw hv).1)
        fun ⟨t, ht, _, h2⟩ => hd w hw ⟨t, ht, h2⟩
    · rw [zS v hv, zS w hw, inS v w hv, f.inner_map_map]; exact k.orth_iff v w hv hw hvw

theorem Linear.mono {S T : Finset (Finset V)} (h : Linear T) (hS : S ⊆ T) : Linear S :=
  ⟨fun t ht => h.three t (hS ht), fun s hs t ht => h.share s (hS hs) t (hS ht)⟩

/-- **From connected cores to everything** (math-model 022, "Sufficiency").  `T`: triples, two of
them with at most one common ray (a ray may lie in any number of triples).  If every connected part
of `T` in which each triple shares rays with at least two others has a faithful placement, then `T`
has one. -/
theorem placement_of_cores {T : Finset (Finset V)} (hT : Linear T)
    (hc : ∀ C ⊆ T, C.Nonempty → MinTwo C → Connected C → ∃ x, FaithfulOn x C) :
    ∃ x, FaithfulOn x T := by
  classical
  induction hn : T.card using Nat.strong_induction_on generalizing T with
  | _ n ih =>
    subst hn
    rcases T.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, fun v ⟨t, ht, _⟩ => by simp at ht, fun v w ⟨t, ht, _⟩ => by simp at ht,
        fun v w ⟨t, ht, _⟩ => by simp at ht⟩
    have sub : ∀ S ⊂ T, ∃ x, FaithfulOn x S := fun S hS => ih S.card (card_lt_card hS)
      (hT.mono hS.1) (fun C hC => hc C (hC.trans hS.1)) rfl
    by_cases h2 : MinTwo T
    · by_cases h1 : Connected T
      · exact hc T Subset.rfl hne h2 h1
      · -- two parts without common rays
        simp only [Connected, not_forall, exists_prop] at h1
        obtain ⟨S, hS, hSn, hST, hno⟩ := h1
        have hno : ∀ s ∈ S, ∀ t ∈ T, t ∉ S → Disjoint s t := by
          intro s hs t ht htS
          by_contra hd
          exact hno ⟨s, hs, t, ht, htS, hd⟩
        obtain ⟨x, hx⟩ := sub S (Finset.ssubset_iff_subset_ne.2 ⟨hS, hST⟩)
        obtain ⟨y, hy⟩ := sub (T \ S) (sdiff_ssubset hS hSn)
        obtain ⟨z, hz⟩ := join hx hy (by
          rintro v ⟨s, hs, h1⟩ ⟨t, ht, h2⟩
          rw [mem_sdiff] at ht
          exact disjoint_left.1 (hno s hs t ht.1 ht.2) h1 h2)
        rw [union_sdiff_of_subset hS] at hz
        exact ⟨z, hz⟩
    · -- a triple with at most one neighbour
      simp only [MinTwo, not_forall] at h2
      obtain ⟨t, ht, hno⟩ := h2
      obtain ⟨x, hx⟩ := sub (T.erase t) (erase_ssubset ht)
      have one : ∀ u ∈ t, ∀ v ∈ t, Covered (T.erase t) u → Covered (T.erase t) v → u = v := by
        rintro u hu v hv ⟨s, hs, h1⟩ ⟨s', hs', h2⟩
        rw [mem_erase] at hs hs'
        by_cases e : s = s'
        · subst e; exact hT.share s hs.2 t ht hs.1 u v h1 hu h2 hv
        · exact absurd ⟨s, hs.2, s', hs'.2, e, hs.1, hs'.1, not_disjoint_iff.2 ⟨u, h1, hu⟩,
            not_disjoint_iff.2 ⟨v, h2, hv⟩⟩ hno
      obtain ⟨a, b, c, ab, ac, bc, e⟩ := card_eq_three.1 (hT.three t ht)
      have ma : a ∈ t := by rw [e]; simp
      have mb : b ∈ t := by rw [e]; simp
      have mc : c ∈ t := by rw [e]; simp
      rw [← insert_erase ht]
      by_cases ca : Covered (T.erase t) a
      · have := attach hx ab ac bc (fun k => ab (one a ma b mb ca k)) fun k => ac (one a ma c mc ca k)
        rwa [← e] at this
      · by_cases cb : Covered (T.erase t) b
        · have := attach hx ab.symm bc ac ca fun k => bc (one b mb c mc cb k)
          rwa [show ({b, a, c} : Finset V) = t by rw [e]; ext; simp; tauto] at this
        · have := attach hx ac.symm bc.symm ab ca cb
          rwa [show ({c, a, b} : Finset V) = t by rw [e]; ext; simp; tauto] at this

end FlatFits
