import EssentialBases.Main

/-!
# Controls

* `peres_attains`, `cubic_attains`: both systems satisfy all hypotheses, with an essential base that has exactly six disjoint bases;
  both are ray-critical.  So 32 rays and 12 bases in the corollaries cannot be replaced by 33 and 13.
* `optional_not_essential`: only thirteen of the sixteen bases of Peres are forced; the other three are redundant.
* `two_sharp`: `t(C) ≥ T - 2` is attained.
* `needs_uncolourable`: with a colouring, seven bases may have exactly six disjoint bases each.
-/

open scoped InnerProductSpace
open SixResidual Cutting TriangleRules

namespace EssentialBases.Examples

lemma away_eq {V : Type} [DecidableEq V] (T : Finset (Finset V)) (b : Finset V) : away T b = T.filter fun t => Disjoint b t := by
  ext t; rw [mem_away, Finset.mem_filter]

lemma frame_mem : Peres.set3 (0, 5, 24) ∈ Peres.T13 := by decide +kernel

set_option maxRecDepth 100000 in
lemma peres_counts : (Peres.T13.filter fun t => Disjoint (Peres.set3 (0, 5, 24)) t).card = 6 ∧
    (Peres.T16.filter fun t => Disjoint (Peres.set3 (0, 5, 24)) t).card = 6 ∧
    (Peres.T16.filter fun t => Disjoint (Peres.set3 (17, 30, 32)) t).card = 14 := by decide +kernel

/-- For every ray `v` a set of rays (as bits) without `v` that meets all bases that avoid `v`. -/
def rayCert : List ℕ := [537592940, 1151412249, 1086924873, 4341694661, 1086924873, 5965388, 1151412249, 4341694541, 4341694661, 538641516, 4341694541, 4308148301, 4333306957, 4341694541, 806035564, 4341694661, 4333245517, 13183053, 4333245517, 1086400601, 806035564, 1149315161, 1149315161, 4333306957, 3868200, 4308148301, 1086400601, 1086400601, 538641516, 1149315161, 13183053, 4333245517, 13183053]

def rchk (v : Fin 33) (k : ℕ) : Bool := !k.testBit v &&
  ((List.finRange 33).all fun w => !(k.testBit w) || Nat.beq (Nat.land (Peres.tab w) k) 0) &&
    (Peres.required ++ Peres.optional).all fun t => decide (t.1 = v) || decide (t.2.1 = v) || decide (t.2.2 = v) ||
      k.testBit t.1 || k.testBit t.2.1 || k.testBit t.2.2

set_option maxRecDepth 100000 in
lemma rchk_all : ((List.finRange 33).all fun v => rchk v (rayCert.getD v 0)) = true := by decide +kernel

/-- **Peres 33 is ray-critical**, with all sixteen bases (so also with thirteen). -/
theorem peres_critical {T : Finset (Finset (Fin 33))} (hT : T ⊆ Peres.T16) : RayCritical Peres.ray T := by
  intro v
  have h := List.all_eq_true.1 rchk_all v (List.mem_finRange v)
  set k := rayCert.getD v 0
  unfold rchk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨{w | k.testBit w = true}, fun h => ?_, fun u hu w hw _ h0 => ?_, fun t ht hv => ?_⟩
  · have h : k.testBit v = true := h
    rw [h] at h1; simp at h1
  · have hu : k.testBit u = true := hu
    have hw : k.testBit w = true := hw
    have := List.all_eq_true.1 h2 u (List.mem_finRange u)
    rw [hu] at this
    have a := congrArg (fun n => n.testBit w) (Nat.eq_of_beq_eq_true (by simpa using this) : Nat.land (Peres.tab u) k = 0)
    have a' : (Peres.tab u &&& k).testBit w = false := by simpa using a
    rw [Nat.testBit_and, hw, Bool.and_true] at a'
    have b := Peres.orth.1 h0
    rw [Peres.od, a'] at b; simp at b
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (hT ht))
    have := List.all_eq_true.1 h3 z hz
    simp only [Peres.set3, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    simp only [Ne.symm hv.1, Ne.symm hv.2.1, Ne.symm hv.2.2, decide_false, Bool.false_or, Bool.or_eq_true] at this
    rcases this with (h | h) | h
    exacts [⟨z.1, by simp [Peres.set3], h⟩, ⟨z.2.1, by simp [Peres.set3], h⟩, ⟨z.2.2, by simp [Peres.set3], h⟩]

lemma peres_essential {b : Finset (Fin 33)} (hb : b ∈ Peres.T13) : Essential Peres.ray Peres.T16 b := by
  classical
  obtain ⟨c, h1, h2⟩ := peres_needed.needed b hb
  refine ⟨c, fun v hv w hw _ h => h1 v hv w hw (by rw [peres_inner]; exact h), fun t ht htb => ?_⟩
  obtain ⟨u, v, w, uv, uw, vw, rfl⟩ := Finset.card_eq_three.1 (Peres.T16_good t ht).1
  have o := fun a ha b hb hab => peres_dot.2 ((Peres.T16_good _ ht).2 a ha b hb hab)
  rcases h2 u v w (o u (by simp) v (by simp) uv) (o u (by simp) w (by simp) uw) (o v (by simp) w (by simp) vw) with h | h | h | h
  · exact ⟨u, by simp, h⟩
  · exact ⟨v, by simp, h⟩
  · exact ⟨w, by simp, h⟩
  · exact absurd (Finset.eq_of_subset_of_card_le h (by rw [(Peres.T16_good _ ht).1, peres_needed.card b hb])).symm htb

/-- **Peres 33 attains equality**, with thirteen and with sixteen bases. -/
theorem peres_attains : IsRays Peres.ray ∧ Realizes Peres.ray Peres.T13 ∧ VectorUncolourable Peres.ray Peres.T13 ∧
    RayCritical Peres.ray Peres.T13 ∧ Peres.T13.card = 13 ∧ ∃ b ∈ Peres.T13, Essential Peres.ray Peres.T13 b ∧
      (away Peres.T13 b).card = 6 ∧ Essential Peres.ray (allBases Peres.ray) b ∧ (away (allBases Peres.ray) b).card = 6 := by
  have e := peres_essential frame_mem
  refine ⟨Peres.rays, Peres.realizes Peres.T13_sub, Peres.uncol_of subset_rfl, peres_critical Peres.T13_sub, Peres.count.2.1,
    _, frame_mem, ?_, ?_, ?_, ?_⟩
  · obtain ⟨c, h1, h2⟩ := e
    exact ⟨c, h1, fun t ht => h2 t (Peres.T13_sub ht)⟩
  · rw [away_eq]; exact peres_counts.1
  · rw [Peres.allBases_eq]; exact e
  · rw [Peres.allBases_eq, away_eq]; exact peres_counts.2.1

/-- **Three bases of Peres are redundant**: thirteen cannot be replaced by sixteen in the classification. -/
theorem optional_not_essential : ∀ b ∈ Peres.T16, b ∉ Peres.T13 → ¬Essential Peres.ray Peres.T16 b := by
  intro b _ hb
  rw [uncol_erase]
  exact Peres.uncol_of fun t ht => Finset.mem_erase.2 ⟨by rintro rfl; exact hb ht, Peres.T13_sub ht⟩

/-- `t(C) ≥ T - 2` in `six_have_many` is attained. -/
theorem two_sharp : ∃ b ∈ Peres.T16, ∃ c ∈ away Peres.T16 b, Essential Peres.ray Peres.T16 b ∧ (away Peres.T16 b).card = 6 ∧
    Peres.T16.card = (away Peres.T16 c).card + 2 := by
  refine ⟨_, Peres.T13_sub frame_mem, Peres.set3 (17, 30, 32), ?_, peres_essential frame_mem, ?_, ?_⟩
  · rw [away_eq, Finset.mem_filter]; decide +kernel
  · rw [away_eq]; exact peres_counts.2.1
  · rw [away_eq, peres_counts.2.2, Peres.count.1]

/-- The frame and the six bases that avoid it. -/
def sevenRays : Fin 7 → Fin 3 → Fin 33 := ![![0, 5, 24], ![17, 30, 32], ![16, 18, 31], ![3, 8, 15], ![19, 26, 27], ![7, 10, 13], ![21, 22, 29]]
def seven : Finset (Finset (Fin 33)) := Finset.univ.image fun n => Finset.univ.image (sevenRays n)

set_option maxRecDepth 100000 in
lemma seven_check : (∀ n n', n ≠ n' → ∀ i j, sevenRays n i ≠ sevenRays n' j) ∧
    ∀ n, (sevenRays n 0, sevenRays n 1, sevenRays n 2) ∈ Peres.required := by decide +kernel

/-- **Without "no colouring" `at_most_one` is false**: seven disjoint bases. -/
theorem needs_uncolourable : IsRays Peres.ray ∧ Realizes Peres.ray seven ∧ seven.card = 7 ∧
    ∀ b ∈ seven, (away seven b).card = 6 := by
  have dis : ∀ n n', n ≠ n' → Disjoint (Finset.univ.image (sevenRays n)) (Finset.univ.image (sevenRays n')) := by
    intro n n' h
    rw [Finset.disjoint_left]
    intro w hw hw'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hw'
    exact seven_check.1 n n' h i j hj.symm
  have no : ∀ n, ¬Disjoint (Finset.univ.image (sevenRays n)) (Finset.univ.image (sevenRays n)) := fun n h =>
    Finset.disjoint_left.1 h (Finset.mem_image_of_mem _ (Finset.mem_univ 0)) (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
  have h7 : seven.card = 7 := by
    rw [seven, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro n n' h
    by_contra hne
    have h : Finset.univ.image (sevenRays n) = Finset.univ.image (sevenRays n') := h
    exact no n (by conv_rhs => rw [h]
                   exact dis n n' hne)
  refine ⟨Peres.rays, Peres.realizes fun t ht => ?_, h7, fun b hb => ?_⟩
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 ht
    have e : Finset.univ.image (sevenRays n) = Peres.set3 (sevenRays n 0, sevenRays n 1, sevenRays n 2) := by
      ext w; simp [Peres.set3, Fin.exists_fin_succ, eq_comm]
    rw [e]; exact Peres.T13_sub (List.mem_toFinset.2 (List.mem_map_of_mem (seven_check.2 n)))
  · have : away seven b = seven.erase b := by
      ext t
      rw [mem_away, Finset.mem_erase, and_comm]
      refine and_congr_left fun ht => ?_
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hb
      obtain ⟨n', -, rfl⟩ := Finset.mem_image.1 ht
      constructor
      · rintro h e; rw [e] at h; exact no n h
      · intro h; exact dis n n' fun e => h (by rw [e])
    rw [this, Finset.card_erase_of_mem hb, h7]

/-! ### The cubic system -/

section
open CubicSystem

lemma cubic_mem {t : Finset Ray} (ht : t ∈ cubicBases) : ∃ b ∈ bases, Finset.univ.image b = t :=
  List.mem_map.1 (List.mem_toFinset.1 ht)

lemma cubic_rays : IsRays ray := ⟨ne_zero, CubicSystem.not_parallel⟩

lemma cubic_orth {v w : Ray} : ⟪ray v, ray w⟫_ℝ = 0 ↔ Listed v w :=
  ⟨ray_eq_or_orth, fun h => (CubicSystem.orth_iff h.ne).2 h⟩

lemma cubic_realizes : Realizes ray cubicBases := fun t ht => by
  obtain ⟨b, hb, rfl⟩ := cubic_mem ht
  refine ⟨cubic_needed.card _ ht, fun v _ => ne_zero v, fun v hv w hw hvw => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hw
  exact cubic_orth.2 (base_listed b hb i j fun e => hvw (by rw [e]))

lemma cubic_uncolourable : VectorUncolourable ray cubicBases := fun c hc => by
  obtain ⟨b, hb, h⟩ := cubic_needed.uncolourable c fun v hv w hw h => by
    have l := cubic_dot.1 h
    exact hc v hv w hw l.ne (cubic_orth.2 l)
  exact ⟨b, hb, h⟩

lemma cubic_essential {b : Finset Ray} (hb : b ∈ cubicBases) : Essential ray cubicBases b := by
  obtain ⟨b, hb1, rfl⟩ := cubic_mem hb
  obtain ⟨c, h1, h2⟩ := base_needed hb1
  refine ⟨c, fun v hv w hw _ h => h1 v hv w hw (cubic_orth.1 h), fun t ht htb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := cubic_mem ht
  obtain ⟨i, hi⟩ := h2 a ha fun e => htb (by rw [e])
  exact ⟨a i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

lemma cubic_critical : RayCritical ray cubicBases := fun v => by
  obtain ⟨c, h1, h2, h3⟩ := ray_needed v
  refine ⟨c, h1, fun a ha b hb _ h => h2 a ha b hb (cubic_orth.1 h), fun t ht hv => ?_⟩
  obtain ⟨b, hb, rfl⟩ := cubic_mem ht
  obtain ⟨i, hi⟩ := h3 b hb fun i e => hv (Finset.mem_image.2 ⟨i, Finset.mem_univ _, e⟩)
  exact ⟨b i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

/-- The frame. -/
def frameBase : Fin 3 → Ray := ![e 0, e 1, e 2]

set_option maxRecDepth 100000 in
lemma frame_check : frameBase ∈ bases ∧ (∀ i, frameBase i = e i) ∧
    ∀ k : Fin 16, (∃ i j, bases.get (k.cast bases_length.symm) i = e j) ∨ ∃ n, freeNr n = k := by decide +kernel

lemma cubic_count : (away cubicBases (Finset.univ.image frameBase)).card = 6 := by
  classical
  refine le_antisymm ?_ (six_away cubic_rays cubic_realizes cubic_uncolourable (cubic_base_mem frame_check.1))
  have : away cubicBases (Finset.univ.image frameBase) ⊆ Finset.univ.image fun n => Finset.univ.image (freeBase n) := fun t ht => by
    obtain ⟨h1, h2⟩ := mem_away.1 ht
    obtain ⟨b, hb, rfl⟩ := cubic_mem h1
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hb
    rcases frame_check.2.2 (k.cast bases_length) with ⟨i, j, h⟩ | ⟨n, h⟩
    · refine absurd (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩) (Finset.disjoint_right.1 h2
        (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩))
      rw [frame_check.2.1]; exact h
    · refine Finset.mem_image.2 ⟨n, Finset.mem_univ _, ?_⟩
      unfold freeBase; rw [h]; rfl
  refine (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))

/-- **The cubic system of 39 rays attains equality**, and all sixteen bases are essential. -/
theorem cubic_attains : IsRays ray ∧ Realizes ray cubicBases ∧ VectorUncolourable ray cubicBases ∧ RayCritical ray cubicBases ∧
    Fintype.card Ray = 39 ∧ cubicBases.card = 16 ∧ (∀ b ∈ cubicBases, Essential ray cubicBases b) ∧
      ∃ b ∈ cubicBases, (away cubicBases b).card = 6 :=
  ⟨cubic_rays, cubic_realizes, cubic_uncolourable, cubic_critical, by simp, cubicBases_card, fun _ => cubic_essential,
    _, cubic_base_mem frame_check.1, cubic_count⟩

end

end EssentialBases.Examples
