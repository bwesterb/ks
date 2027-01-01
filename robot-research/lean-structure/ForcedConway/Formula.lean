import ForcedConway.Statement
import SharpContacts.Main

/-!
# Section 1 of 056bp42: the formula for `J`
-/

open scoped InnerProductSpace
open Classical TriangleRules SevenAndThree StrongLinks Finset

namespace ForcedConway

variable {V : Type} {n : ℕ} {x : V → E} {e : Fin n → Fin 3 → V}

theorem adj_base (h : Bases x e) (i : Fin n) {a b : Fin 3} (ab : a ≠ b) : (orthGraph x).Adj (e i a) (e i b) := ⟨fun k => ab (h.inj i k), h.base i a b ab⟩

theorem adj_of (h : Bases x e) {u v : V} (z : ⟪x u, x v⟫_ℝ = 0) : (orthGraph x).Adj u v :=
  ⟨fun k => h.rays.1 u (inner_self_eq_zero.1 (by rw [k] at z ⊢; exact z)), z⟩

/-- Two rays of one base: the third ray. -/
theorem third (a b : Fin 3) (ab : a ≠ b) : ∃ c, c ≠ a ∧ c ≠ b ∧ ∀ d, d = a ∨ d = b ∨ d = c := by revert a b; decide

/-- **A base through one ray of a right angle and a base through the other** have a common ray only if one of them contains both rays. -/
theorem share_iff (h : Bases x e) {u v : V} (uv : (orthGraph x).Adj u v) {i j : Fin n} (hi : u ∈ StrongLinks.setOf e i) (hj : v ∈ StrongLinks.setOf e j) : Share e i j ↔ v ∈ StrongLinks.setOf e i ∨ u ∈ StrongLinks.setOf e j := by
  have sq := SevenAndThree.noSquare h.rays.1 h.rays.2
  constructor
  · rintro ⟨a, b, k⟩
    by_contra no
    push Not at no
    obtain ⟨a0, rfl⟩ := StrongLinks.mem_setOf.1 hi
    obtain ⟨b0, rfl⟩ := StrongLinks.mem_setOf.1 hj
    have aa : a ≠ a0 := fun q => no.2 (StrongLinks.mem_setOf.2 ⟨b, by rw [← k, q]⟩)
    have bb : b ≠ b0 := fun q => no.1 (StrongLinks.mem_setOf.2 ⟨a, by rw [k, q]⟩)
    obtain ⟨c, ca, ca0, -⟩ := third a a0 aa
    -- `e i a0` and `e i a` have the common neighbours `e i c` and `e j b0`
    have := sq (e i a0) (e i a) (e i c) (e j b0) (fun q => aa (h.inj i q).symm) (adj_base h i ca0.symm) (adj_base h i ca.symm) uv (by rw [k]; exact adj_base h j bb)
    exact no.1 (StrongLinks.mem_setOf.2 ⟨c, this⟩)
  · rintro (k | k)
    · obtain ⟨a, ha⟩ := StrongLinks.mem_setOf.1 k; obtain ⟨b, hb⟩ := StrongLinks.mem_setOf.1 hj; exact ⟨a, b, ha.trans hb.symm⟩
    · obtain ⟨a, ha⟩ := StrongLinks.mem_setOf.1 hi; obtain ⟨b, hb⟩ := StrongLinks.mem_setOf.1 k; exact ⟨a, b, ha.trans hb.symm⟩

/-- **Two bases without a common ray have at most one right angle between them.** -/
theorem one_contact (h : Bases x e) {i j : Fin n} (ns : ¬Share e i j) {a a' b b' : Fin 3} (z : ⟪x (e i a), x (e j b)⟫_ℝ = 0) (z' : ⟪x (e i a'), x (e j b')⟫_ℝ = 0) : a = a' ∧ b = b' := by
  have sq := SevenAndThree.noSquare h.rays.1 h.rays.2
  have ne : ∀ a b, e i a ≠ e j b := fun a b k => ns ⟨a, b, k⟩
  have A := adj_of h z; have A' := adj_of h z'
  by_cases ha : a = a'
  · subst ha
    refine ⟨rfl, ?_⟩
    by_contra bb
    obtain ⟨c, cb, cb', -⟩ := third b b' bb
    exact ne a c (sq (e j b) (e j b') (e i a) (e j c) (fun q => bb (h.inj j q)) A.symm A'.symm (adj_base h j cb.symm) (adj_base h j cb'.symm))
  · exfalso
    by_cases hb : b = b'
    · subst hb
      obtain ⟨c, ca, ca', -⟩ := third a a' ha
      exact ne c b (sq (e i a) (e i a') (e i c) (e j b) (fun q => ha (h.inj i q)) (adj_base h i ca.symm) (adj_base h i ca'.symm) A A')
    · -- the four-cycle `e i a, e j b, e j b', e i a'`
      exact ne a' b (sq (e i a) (e j b') (e i a') (e j b) (ne a b') (adj_base h i ha) A'.symm A (adj_base h j (Ne.symm hb)))

/-- At most one listed base contains both rays of a right angle. -/
theorem common_eq (h : Bases x e) {u v : V} (uv : (orthGraph x).Adj u v) : (univ.filter fun i => u ∈ StrongLinks.setOf e i ∧ v ∈ StrongLinks.setOf e i).card = common e u v := by
  have sq := SevenAndThree.noSquare h.rays.1 h.rays.2
  unfold common
  split_ifs with ex
  · obtain ⟨i, hi⟩ := ex
    refine card_eq_one.2 ⟨i, eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, hi⟩, fun j hj => ?_⟩⟩
    have hj := (mem_filter.1 hj).2
    refine h.different ?_
    -- the third rays are equal
    have key : ∀ i j : Fin n, u ∈ StrongLinks.setOf e i ∧ v ∈ StrongLinks.setOf e i → u ∈ StrongLinks.setOf e j ∧ v ∈ StrongLinks.setOf e j → StrongLinks.setOf e j ⊆ StrongLinks.setOf e i := fun i j hi hj w hw => by
      obtain ⟨a, rfl⟩ := StrongLinks.mem_setOf.1 hj.1; obtain ⟨b, rfl⟩ := StrongLinks.mem_setOf.1 hj.2; obtain ⟨d, rfl⟩ := StrongLinks.mem_setOf.1 hw
      have ab : a ≠ b := fun q => uv.1 (by rw [q])
      obtain ⟨c, ca, cb, all⟩ := third a b ab
      rcases all d with rfl | rfl | rfl
      · exact hi.1
      · exact hi.2
      · obtain ⟨a', ha⟩ := StrongLinks.mem_setOf.1 hi.1; obtain ⟨b', hb⟩ := StrongLinks.mem_setOf.1 hi.2
        have ab' : a' ≠ b' := fun q => uv.1 (by rw [← ha, ← hb, q])
        obtain ⟨c', ca', cb', -⟩ := third a' b' ab'
        have := sq (e j a) (e j b) (e j d) (e i c') uv.1 (adj_base h j ca.symm) (adj_base h j cb.symm) (by rw [← ha]; exact adj_base h i ca'.symm) (by rw [← hb]; exact adj_base h i cb'.symm)
        exact StrongLinks.mem_setOf.2 ⟨c', this.symm⟩
    exact Subset.antisymm (key i j hi hj) (key j i hj hi)
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hi => ex ⟨i, hi⟩)

theorem common_comm (u v : V) : common e u v = common e v u := by unfold common; simp only [and_comm]

/-- The bases through `u` and not through `v`. -/
theorem card_only (h : Bases x e) {u v : V} (uv : (orthGraph x).Adj u v) : (univ.filter fun i => u ∈ StrongLinks.setOf e i ∧ v ∉ StrongLinks.setOf e i).card = mult e u - common e u v := by
  rw [← common_eq h uv, mult, ← card_sdiff_of_subset (fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩)]
  congr 1; ext i; simp only [mem_filter, mem_sdiff, mem_univ, true_and]; tauto

/-- The ordered pairs of bases without a common ray and in contact: twice `J`. -/
theorem card_ordered : (univ.filter fun p : Fin n × Fin n => ¬Marked x e p.1 p.2).card = 2 * (touching x e).card := by
  rw [← card_filter_add_card_filter_not (fun p : Fin n × Fin n => p.1 < p.2), two_mul]
  congr 1
  · congr 1; ext p; simp [mem_touching, and_comm]
  · refine card_nbij' Prod.swap Prod.swap (fun p hp => ?_) (fun p hp => ?_) (fun p _ => Prod.swap_swap p) (fun p _ => Prod.swap_swap p)
    · have hp := mem_filter.1 (mem_coe.1 hp)
      have hp1 := (mem_filter.1 hp.1).2
      have ne : p.1 ≠ p.2 := fun k => hp1 (Or.inl (by rw [k]; exact ⟨0, 0, rfl⟩))
      exact mem_coe.2 (mem_touching.2 ⟨lt_of_le_of_ne (not_lt.1 hp.2) ne.symm, fun m => hp1 m.symm⟩)
    · have hp := mem_touching.1 (mem_coe.1 hp)
      exact mem_coe.2 (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun m => hp.2 m.symm⟩, not_lt.2 hp.1.le⟩)

/-- **The formula for `J`** (section 1). -/
theorem formula : Formula := fun V n x e h => by
  let T : Finset ((Fin n × Fin 3) × (Fin n × Fin 3)) := univ.filter fun q => ¬Share e q.1.1 q.2.1 ∧ ⟪x (e q.1.1 q.1.2), x (e q.2.1 q.2.2)⟫_ℝ = 0
  have mT : ∀ q, q ∈ T ↔ ¬Share e q.1.1 q.2.1 ∧ ⟪x (e q.1.1 q.1.2), x (e q.2.1 q.2.2)⟫_ℝ = 0 := fun q => by simp [T]
  have c1 : T.card = 2 * (touching x e).card := by
    rw [← card_ordered]
    refine card_bij (fun q _ => (q.1.1, q.2.1)) (fun q hq => ?_) (fun q hq q' hq' k => ?_) (fun p hp => ?_)
    · have := (mT q).1 hq
      exact mem_filter.2 ⟨mem_univ _, fun m => m.elim this.1 fun m => m _ _ this.2⟩
    · have hq := (mT q).1 hq; have hq' := (mT q').1 hq'
      obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := q; obtain ⟨⟨i', a'⟩, ⟨j', b'⟩⟩ := q'
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      obtain ⟨rfl, rfl⟩ := one_contact h hq.1 hq.2 hq'.2
      rfl
    · have hp := (mem_filter.1 hp).2
      unfold Marked at hp
      push Not at hp
      obtain ⟨a, b, z⟩ := hp.2
      exact ⟨((p.1, a), (p.2, b)), (mT _).2 ⟨hp.1, z⟩, rfl⟩
  rw [← c1, card_eq_sum_card_fiberwise (f := fun q => (e q.1.1 q.1.2, e q.2.1 q.2.2)) (t := angles x e) fun q hq => by
    have := (mT q).1 (mem_coe.1 hq)
    exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨mem_image.2 ⟨q.1, mem_univ _, rfl⟩, mem_image.2 ⟨q.2, mem_univ _, rfl⟩⟩, this.2⟩)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨u, v⟩ := p
  have z : ⟪x u, x v⟫_ℝ = 0 := (mem_filter.1 hp).2
  have uv := adj_of h z
  rw [← card_only h uv, common_comm, ← card_only h uv.symm, ← card_product]
  refine card_bij (fun q _ => (q.1.1, q.2.1)) (fun q hq => ?_) (fun q hq q' hq' k => ?_) (fun p hp => ?_)
  · obtain ⟨hq, k⟩ := mem_filter.1 hq
    simp only [Prod.mk.injEq] at k
    have hi : u ∈ StrongLinks.setOf e q.1.1 := StrongLinks.mem_setOf.2 ⟨_, k.1⟩
    have hj : v ∈ StrongLinks.setOf e q.2.1 := StrongLinks.mem_setOf.2 ⟨_, k.2⟩
    have ns := mt (share_iff h uv hi hj).2 ((mT q).1 hq).1
    push Not at ns
    exact mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, hi, ns.1⟩, mem_filter.2 ⟨mem_univ _, hj, ns.2⟩⟩
  · obtain ⟨-, k1⟩ := mem_filter.1 hq; obtain ⟨-, k2⟩ := mem_filter.1 hq'
    obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := q; obtain ⟨⟨i', a'⟩, ⟨j', b'⟩⟩ := q'
    simp only [Prod.mk.injEq] at k k1 k2
    obtain ⟨rfl, rfl⟩ := k
    rw [h.inj i (k1.1.trans k2.1.symm), h.inj j (k1.2.trans k2.2.symm)]
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    obtain ⟨-, hi, ni⟩ := mem_filter.1 h1; obtain ⟨-, hj, nj⟩ := mem_filter.1 h2
    obtain ⟨a, ha⟩ := StrongLinks.mem_setOf.1 hi; obtain ⟨b, hb⟩ := StrongLinks.mem_setOf.1 hj
    refine ⟨((p.1, a), (p.2, b)), mem_filter.2 ⟨(mT _).2 ⟨fun s => ?_, by rw [ha, hb]; exact z⟩, by rw [ha, hb]⟩, rfl⟩
    rcases (share_iff h uv hi hj).1 s with k | k
    exacts [ni k, nj k]

end ForcedConway
