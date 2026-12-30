import Islands.Local

/-! # Islands: constant values, blockers, one sector -/

open MeasureTheory Set
open scoped InnerProductSpace Pointwise
open Classical TriangleRules OneMistake

namespace Islands

open StarBases (sh gap g)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

section
variable (hU : Uncolourable x T)
include hU

lemma cliques : Cliques (orthGraph x) T := fun t ht _ hv _ hw hne => (hU.triples t ht).isClique hv hw hne

lemma one_fails (p : E) : 1 ≤ (failing T (capSet (1 / 2) x p)).card :=
  Finset.card_pos.2 (failing_nonempty hU.uncol (capSet_indep le_rfl (orthogonal x) p))

/-- An island is the intersection of the caps of the rays in bases that are 1 there. -/
theorem island_eq {p : E} (hp : p ∈ single x T) :
    island x T p = {q | ∀ v, (∃ t ∈ T, v ∈ t) → Exchange.Near p (x v) → Exchange.Near q (x v)} := by
  have e : single x T = {q | (failing T (capSet (1 / 2) x q)).card = 1} := by
    ext q; unfold single; rw [mem_ofPred_eq, mem_ofPred_eq, cap_eq]
  unfold island
  rw [e] at hp ⊢
  rw [component_eq_cell le_rfl (orthogonal x) (cliques hU) (one_fails hU) hp, ← cell_union_neg le_rfl p]
  simp only [near_iff_cap]

omit hU in
theorem mem_island {p : E} (hp : p ∈ single x T) : p ∈ island x T p := Or.inl (mem_connectedComponentIn hp)

/-- On an island the same base fails everywhere and the rays in bases keep their values. -/
theorem island_same {p q : E} (hp : p ∈ single x T) (hq : q ∈ island x T p) :
    failing T (cap x q) = failing T (cap x p) ∧
      ∀ v, (∃ t ∈ T, v ∈ t) → (Exchange.Near q (x v) ↔ Exchange.Near p (x v)) := by
  rw [island_eq hU hp] at hq
  have hp' : (failing T (capSet (1 / 2) x p)).card = 1 := by rw [← cap_eq]; exact hp
  obtain ⟨h1, h2⟩ := same_caps le_rfl (orthogonal x) (cliques hU)
    (by rw [hp']; exact one_fails hU q) fun v hv hc => near_iff_cap.1 (hq v hv (near_iff_cap.2 hc))
  rw [cap_eq, cap_eq]
  exact ⟨h1, fun v hv => by rw [near_iff_cap, near_iff_cap]; exact h2 v hv⟩

theorem island_congr {p q : E} (hp : p ∈ single x T) (hq : q ∈ island x T p) :
    q ∈ single x T ∧ island x T q = island x T p := by
  obtain ⟨h1, h2⟩ := island_same hU hp hq
  have hq' : q ∈ single x T := by unfold single; rw [mem_ofPred_eq, h1]; exact hp
  refine ⟨hq', ?_⟩
  rw [island_eq hU hp, island_eq hU hq']
  ext r
  exact forall₂_congr fun v hv => by rw [h2 v hv]

/-- **Blockers**: each axis of the failing base has an orthogonal ray, in another base, that is 1. -/
theorem blocker {p : E} {A : Finset V} (hp : failing T (cap x p) = {A}) {a : V} (ha : a ∈ A) :
    ∃ v, (∃ t ∈ T, t ≠ A ∧ v ∈ t) ∧ Exchange.Near p (x v) ∧ ⟪x v, x a⟫_ℝ = 0 := by
  by_contra hn
  push Not at hn
  have fA : ∀ v ∈ A, ¬Exchange.Near p (x v) := by
    have : A ∈ failing T (cap x p) := by rw [hp]; exact Finset.mem_singleton_self A
    unfold failing at this
    exact (Finset.mem_filter.1 this).2
  have key : ∀ v, (∃ t ∈ T, v ∈ t) → Exchange.Near p (x v) → ⟪x v, x a⟫_ℝ ≠ 0 := by
    rintro v ⟨t, ht, hv⟩ h
    exact hn v ⟨t, ht, by rintro rfl; exact fA v hv h, hv⟩ h
  obtain ⟨t, ht, h⟩ := hU.uncol ({v | (∃ t ∈ T, v ∈ t) ∧ Exchange.Near p (x v)} ∪ {a}) (by
    rintro v (hv | hv) w (hw | hw) e
    · exact capSet_indep le_rfl (orthogonal x) p v (near_iff_cap.1 hv.2) w (near_iff_cap.1 hw.2) e
    · rw [mem_singleton_iff] at hw; subst hw; exact key v hv.1 hv.2 e.2
    · rw [mem_singleton_iff] at hv; subst hv
      exact key w hw.1 hw.2 (by rw [real_inner_comm]; exact e.2)
    · rw [mem_singleton_iff] at hv hw; subst hv; subst hw; exact e.1 rfl)
  have : t ∈ failing T (cap x p) := by
    unfold failing
    exact Finset.mem_filter.2 ⟨ht, fun v hv hc => h v hv (Or.inl ⟨⟨t, ht, hv⟩, hc⟩)⟩
  rw [hp, Finset.mem_singleton] at this
  subst this
  exact h a ha (Or.inr rfl)

end

/-- `sign_rule` for vectors of any length. -/
lemma sign_rule' {a b c u p : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hu : u ≠ 0)
    (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) (hua : ⟪u, a⟫_ℝ = 0)
    (h1 : ¬StarBases.Near p b) (h2 : ¬StarBases.Near p c) (h3 : StarBases.Near p u) :
    0 < (⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) * (⟪u, b⟫_ℝ * ⟪u, c⟫_ℝ) := by

  have k : ∀ v : E, v ≠ 0 → (StarBases.Near p (StarBases.un v) ↔ StarBases.Near p v) := fun v hv =>
    StarBases.near_smul p v (inv_ne_zero (norm_ne_zero_iff.2 hv))
  have := StarBases.sign_rule (StarBases.norm_un ha) (StarBases.norm_un hb) (StarBases.norm_un hc)
    (StarBases.norm_un hu) (StarBases.inner_un hab) (StarBases.inner_un hac) (StarBases.inner_un hbc)
    (StarBases.inner_un hua) ((k b hb).not.2 h1) ((k c hc).not.2 h2) ((k u hu).2 h3)
  have nb := norm_pos_iff.2 hb
  have nc := norm_pos_iff.2 hc
  have nu := norm_pos_iff.2 hu
  simp only [StarBases.un, inner_smul_left, inner_smul_right, conj_trivial] at this
  rw [show ‖b‖⁻¹ * ⟪p, b⟫_ℝ * (‖c‖⁻¹ * ⟪p, c⟫_ℝ) * (‖b‖⁻¹ * (‖u‖⁻¹ * ⟪u, b⟫_ℝ) * (‖c‖⁻¹ * (‖u‖⁻¹ * ⟪u, c⟫_ℝ))) =
    (‖b‖⁻¹ ^ 2 * ‖c‖⁻¹ ^ 2 * ‖u‖⁻¹ ^ 2) * ((⟪p, b⟫_ℝ * ⟪p, c⟫_ℝ) * (⟪u, b⟫_ℝ * ⟪u, c⟫_ℝ)) by ring] at this
  exact (mul_pos_iff_of_pos_left (by positivity)).1 this

lemma pos_trans {P Q R : ℝ} (h1 : 0 < P * Q) (h2 : 0 < Q * R) : 0 < P * R := by
  have h3 := mul_pos h1 h2
  have : Q ≠ 0 := by rintro rfl; simp at h1
  have h4 : 0 < Q ^ 2 * (P * R) := by nlinarith
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h4

/-- The sector of a direction in the sector is the same sector. -/
lemma sector_congr {A : Finset V} {p q : E} (h : q ∈ sector x A p) : sector x A q = sector x A p := by
  ext r
  refine forall₄_congr fun a ha b hb => ?_
  have := h a ha b hb
  exact ⟨fun k => pos_trans this k, fun k => pos_trans (by rw [mul_comm]; exact this) k⟩

section
variable (hU : Uncolourable x T)
include hU

omit hU in
lemma fails_all {p : E} {A : Finset V} (hp : failing T (cap x p) = {A}) :
    A ∈ T ∧ ∀ v ∈ A, ¬StarBases.Near p (x v) := by
  have : A ∈ failing T (cap x p) := by rw [hp]; exact Finset.mem_singleton_self A
  unfold failing at this
  exact Finset.mem_filter.1 this

/-- The sign rule for a blocker: `a` an axis, `v` near `p` and orthogonal to it, `b`, `c` the others. -/
lemma blocker_sign {p : E} {A : Finset V} (hp : failing T (cap x p) = {A}) {a b c v : V} (ha : a ∈ A)
    (hb : b ∈ A) (hc : c ∈ A) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (hn : Exchange.Near p (x v))
    (hv : ⟪x v, x a⟫_ℝ = 0) :
    0 < (⟪p, x b⟫_ℝ * ⟪p, x c⟫_ℝ) * (⟪x v, x b⟫_ℝ * ⟪x v, x c⟫_ℝ) := by
  obtain ⟨hA, f⟩ := fails_all hp
  have o := cliques hU A hA
  exact sign_rule' (hU.ne_zero a) (hU.ne_zero b) (hU.ne_zero c) (hU.ne_zero v) (o a ha b hb ab).2
    (o a ha c hc ac).2 (o b hb c hc bc).2 hv (f b hb) (f c hc) hn

/-- **The blockers determine the sector**: an island lies in one sector of its base. -/
theorem island_sector {p q : E} {A : Finset V} (hp : failing T (cap x p) = {A}) (hq : q ∈ island x T p) :
    q ∈ sector x A p := by
  have hs : p ∈ single x T := by unfold single; rw [mem_ofPred_eq, hp]; simp
  obtain ⟨h1, h2⟩ := island_same hU hs hq
  rw [hp] at h1
  obtain ⟨hA, -⟩ := fails_all hp
  have two : ∀ b ∈ A, ∀ c ∈ A, b ≠ c → 0 < (⟪p, x b⟫_ℝ * ⟪p, x c⟫_ℝ) * (⟪q, x b⟫_ℝ * ⟪q, x c⟫_ℝ) := by
    intro b hb c hc bc
    obtain ⟨a, ha, hac⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {b, c}) (t := A) (by
      rw [(hU.triples A hA).card_eq, Finset.card_pair bc]; norm_num)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hac
    obtain ⟨v, ⟨t, ht, -, hv⟩, hn, ho⟩ := blocker hU hp ha
    have k1 := blocker_sign hU hp ha hb hc hac.1 hac.2 bc hn ho
    have k2 := blocker_sign hU h1 ha hb hc hac.1 hac.2 bc ((h2 v ⟨t, ht, hv⟩).2 hn) ho
    exact pos_trans k1 (by rw [mul_comm]; exact k2)
  intro b hb c hc
  by_cases bc : b = c
  · subst bc
    obtain ⟨d, hd, hdb⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {b}) (t := A) (by
      rw [(hU.triples A hA).card_eq, Finset.card_singleton]; norm_num)
    have := (two b hb d hd fun e => hdb (by simp [e])).ne'
    have k1 := left_ne_zero_of_mul (left_ne_zero_of_mul this)
    have k2 := left_ne_zero_of_mul (right_ne_zero_of_mul this)
    exact mul_pos (mul_self_pos.2 k1) (mul_self_pos.2 k2)
  · exact two b hb c hc bc

/-- An island lies in exactly one sector. -/
theorem inSector_unique {P : Set E} {σ τ : Finset V × Set E} (h1 : InSector x T P σ)
    (h2 : InSector x T P τ) : σ = τ := by
  obtain ⟨p, hp, rfl, fp, sp⟩ := h1
  obtain ⟨q, hq, e, fq, sq⟩ := h2
  have hqp : q ∈ island x T p := by rw [e]; exact mem_island hq
  have h3 := (island_same hU hp hqp).1
  rw [fp, fq, Finset.singleton_inj] at h3
  refine Prod.ext h3.symm ?_
  rw [sp, sq, h3]
  exact (sector_congr (island_sector hU fp hqp)).symm

omit hU in
theorem exists_inSector {P : Set E} (h : P ∈ islands x T) : ∃ σ, InSector x T P σ := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨A, hA⟩ := Finset.card_eq_one.1 hp
  exact ⟨(A, sector x A p), p, hp, rfl, hA, rfl⟩

omit hU in
theorem mem_islands {P : Set E} {σ : Finset V × Set E} (h : InSector x T P σ) : P ∈ islands x T := by
  obtain ⟨p, hp, e, -⟩ := h; exact ⟨p, hp, e⟩

/-- **Islands in one sector.** -/
theorem sector_bound (S : Finset (Set E)) {σ : Finset V × Set E} (hS : ∀ P ∈ S, InSector x T P σ) :
    sh (⋃ P ∈ S, P) ≤ F S.card ∧ sh (⋃ P ∈ S, P) ≤ F (T.card - 1) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨P0, hP0⟩
  · have : sh (∅ : Set E) = 0 := by simp [sh]
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, this]
    exact ⟨F_nonneg _, F_nonneg _⟩
  obtain ⟨A, S'⟩ := σ
  obtain ⟨r, hr, -, fr, sr⟩ := hS P0 hP0
  simp only at fr sr
  obtain ⟨hA, -⟩ := fails_all fr
  have cA := cliques hU A hA
  -- a direction and a blocker for every island and axis
  have ch : ∀ P : Set E, ∃ p : E, P ∈ S → p ∈ single x T ∧ P = island x T p ∧ failing T (cap x p) = {A} ∧
      S' = sector x A p := fun P => by
    by_cases h : P ∈ S
    · obtain ⟨p, h1, h2, h3, h4⟩ := hS P h; exact ⟨p, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun k => absurd k h⟩
  choose π hπ using ch
  have ch2 : ∀ (P : Set E) (a : V), ∃ v : V, P ∈ S → a ∈ A → (∃ t ∈ T, t ≠ A ∧ v ∈ t) ∧
      Exchange.Near (π P) (x v) ∧ ⟪x v, x a⟫_ℝ = 0 := fun P a => by
    by_cases h : P ∈ S ∧ a ∈ A
    · obtain ⟨v, hv⟩ := blocker hU (hπ P h.1).2.2.1 h.2; exact ⟨v, fun _ _ => hv⟩
    · exact ⟨a, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose β hβ using ch2
  let K : V → Finset V := fun a => S.image fun P => β P a
  have c1 : ∀ a, (K a).card ≤ S.card := fun a => Finset.card_image_le
  -- every base other than `A` has at most one blocker of an axis
  have c2 : ∀ a ∈ A, (K a).card ≤ T.card - 1 := by
    intro a ha
    rw [← Finset.card_erase_of_mem hA]
    have : ∀ v ∈ K a, ∃ t ∈ T.erase A, v ∈ t := by
      intro v hv
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨⟨t, ht, hne, hv⟩, -⟩ := hβ P a hP ha
      exact ⟨t, Finset.mem_erase.2 ⟨hne, ht⟩, hv⟩
    choose! t ht1 ht2 using this
    refine Finset.card_le_card_of_injOn t ht1 fun v hv w hw e => ?_
    by_contra hne
    have o : ⟪x v, x w⟫_ℝ = 0 := (cliques hU (t v) (Finset.mem_of_mem_erase (ht1 v hv)) v (ht2 v hv) w
      (by rw [e]; exact ht2 w hw) hne).2
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a}) (t := A) (by
      rw [(hU.triples A hA).card_eq, Finset.card_singleton]; norm_num)
    obtain ⟨c, hc, hcab⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {a, b}) (t := A) (by
      rw [(hU.triples A hA).card_eq]; exact Finset.card_le_two.trans_lt (by norm_num))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hba hcab
    have sg : ∀ v ∈ K a, 0 < (⟪r, x b⟫_ℝ * ⟪r, x c⟫_ℝ) * (⟪x v, x b⟫_ℝ * ⟪x v, x c⟫_ℝ) ∧ ⟪x v, x a⟫_ℝ = 0 := by
      intro v hv
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨-, h2, h3⟩ := hβ P a hP ha
      obtain ⟨h4, -, h5, h6⟩ := hπ P hP
      have k1 := blocker_sign hU h5 ha hb hc (Ne.symm hba) (Ne.symm hcab.1) (Ne.symm hcab.2) h2 h3
      have k2 : π P ∈ sector x A r := by
        rw [← sr, h6]; exact island_sector hU h5 (mem_island h4)
      exact ⟨pos_trans (k2 b hb c hc) k1, h3⟩
    obtain ⟨v1, v2⟩ := sg v hv
    obtain ⟨w1, w2⟩ := sg w hw
    have p1 := pos_trans (by rw [mul_comm]; exact v1) w1
    have fr := TenBases.frame_inner (x a) (x b) (x c) (hU.ne_zero a) (hU.ne_zero b) (hU.ne_zero c)
      (cA a ha b hb (Ne.symm hba)).2 (cA a ha c hc (Ne.symm hcab.1)).2 (cA b hb c hc (Ne.symm hcab.2)).2 (x v) (x w)
    rw [o, v2] at fr
    have nb := norm_pos_iff.2 (hU.ne_zero b)
    have nc := norm_pos_iff.2 (hU.ne_zero c)
    have key : ∀ y z B C : ℝ, 0 < B → 0 < C → 0 < y * z → B * y + C * z = 0 → False := by
      intro y z B C hB hC h1 h2
      have : B * (y * y) + C * (y * z) = 0 := by linear_combination y * h2
      nlinarith [mul_pos hC h1, mul_nonneg hB.le (mul_self_nonneg y)]
    refine key (⟪x v, x b⟫_ℝ * ⟪x w, x b⟫_ℝ) (⟪x v, x c⟫_ℝ * ⟪x w, x c⟫_ℝ) ((‖x b‖ ^ 2)⁻¹) ((‖x c‖ ^ 2)⁻¹)
      (by positivity) (by positivity) (by nlinarith [p1]) ?_
    rw [fr]; field_simp; try ring
  obtain ⟨a, b, c, ab, ac, bc, e⟩ := Finset.card_eq_three.1 (hU.triples A hA).card_eq
  have ma : a ∈ A := by rw [e]; simp
  have mb : b ∈ A := by rw [e]; simp
  have mc : c ∈ A := by rw [e]; simp
  have hK : ∀ a ∈ A, ∀ u ∈ (K a).image x, u ≠ 0 ∧ ⟪u, x a⟫_ℝ = 0 := by
    intro a ha u hu
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨hU.ne_zero _, (hβ P a hP ha).2.2⟩
  have L := localBound (x a) (x b) (x c) r ((K a).image x) ((K b).image x) ((K c).image x) (hU.ne_zero a)
    (hU.ne_zero b) (hU.ne_zero c) (cA a ma b mb ab).2 (cA a ma c mc ac).2 (cA b mb c mc bc).2 (hK a ma) (hK b mb) (hK c mc)
  have sub : (⋃ P ∈ S, P) ⊆ {p | p ∈ gap (x a) (x b) (x c) ∧
      0 < (⟪r, x a⟫_ℝ * ⟪r, x b⟫_ℝ) * (⟪p, x a⟫_ℝ * ⟪p, x b⟫_ℝ) ∧
      0 < (⟪r, x a⟫_ℝ * ⟪r, x c⟫_ℝ) * (⟪p, x a⟫_ℝ * ⟪p, x c⟫_ℝ) ∧
      (∃ u ∈ (K a).image x, StarBases.Near p u) ∧ (∃ u ∈ (K b).image x, StarBases.Near p u) ∧
      ∃ u ∈ (K c).image x, StarBases.Near p u} := by
    intro p hp
    obtain ⟨P, hP, hpP⟩ := mem_iUnion₂.1 hp
    obtain ⟨h1, h2, h3, h4⟩ := hπ P hP
    rw [h2] at hpP
    obtain ⟨k1, k2⟩ := island_same hU h1 hpP
    rw [h3] at k1
    have f := (fails_all k1).2
    have s : p ∈ sector x A r := by rw [← sr, h4]; exact island_sector hU h3 hpP
    have bl : ∀ a ∈ A, ∃ u ∈ (K a).image x, StarBases.Near p u := by
      intro a ha
      obtain ⟨⟨t, ht, -, hv⟩, h5, -⟩ := hβ P a hP ha
      exact ⟨_, Finset.mem_image_of_mem x (Finset.mem_image_of_mem _ hP), (k2 _ ⟨t, ht, hv⟩).2 h5⟩
    exact ⟨⟨f a ma, f b mb, f c mc⟩, s a ma b mb, s a ma c mc, bl a ma, bl b mb, bl c mc⟩
  have L' := (StarBases.sh_mono sub).trans L
  have im : ∀ a, ((K a).image x).card ≤ (K a).card := fun a => Finset.card_image_le
  unfold F
  constructor
  · linarith [third_mono ((im a).trans (c1 a)), third_mono ((im b).trans (c1 b)), third_mono ((im c).trans (c1 c))]
  · linarith [third_mono ((im a).trans (c2 a ma)), third_mono ((im b).trans (c2 b mb)), third_mono ((im c).trans (c2 c mc))]

end

end Islands
