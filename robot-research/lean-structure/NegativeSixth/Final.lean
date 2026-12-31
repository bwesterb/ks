import NegativeSixth.Count

/-! # Section 3, end: from the local bound (7) to 39 contacts -/

open MeasureTheory
open scoped InnerProductSpace
open TriangleRules Classical

namespace NegativeSixth

open Turns hiding mates
open ExceptionalTurn (sT tT uT TurnList Wb tanNear mem_partners mem_marks)
open TwoAverages (partners marks numContacts NoChoice unique_angle sum_partners marks_le_partners)
open TurnsHarmonic (Fend)
open PatternRule (dir)
open Polygon (Frame)

variable {V : Type} {x : V → E} {T : Finset (Finset V)}

/-! ### `E ≤ 6` -/

theorem momentBound {P Q : ℝ} (hQ : 0 ≤ Q) (h : QuarterEstimate P Q) : MomentBound P Q := fun _ _ hx hT hG =>
  moment_of hQ ((by norm_num : (0:ℝ) ≤ 42150 / 10 ^ 6).trans cc_ge) h inequalityThree.1 hx hT hG

theorem momentBoundOne (h : Two) : MomentBoundOne := by
  intro V x T hx hT hG
  have m := momentBound (by norm_num) h x T hx hT hG
  have := mul_le_mul_of_nonneg_right cc_ge (Real.sqrt_nonneg (EE x T))
  linarith

/-- The number behind `E ≤ 6`. -/
theorem EE_bound (h : Two) (hx : BowTies.IsRays x) (hT : Bases x T) (hG : GraphUncolourable (orthGraph x) T) (h11 : T.card = 11)
    (hL : LL x T ≤ 76) : EE x T ≤ (10259 / 4215) ^ 2 := by
  have m := momentBoundOne h x T hx hT hG
  have hL : (LL x T : ℝ) ≤ 76 := by exact_mod_cast hL
  rw [h11] at m
  have s : √(EE x T) ≤ 10259 / 4215 := by push_cast at m; linarith
  have e : 0 ≤ EE x T := sq_nonneg _
  rw [← Real.sq_sqrt e]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) s 2

theorem smallE (h : Two) : SmallE := fun _ _ hx hT hG h11 hL => (EE_bound h hx hT hG h11 hL).trans (by norm_num)

/-! ### One ray of a disjoint list -/

theorem tan_eq (v u : V) : tanNear x v u = tanA (nx x v) (nx x u) := by
  unfold tanNear tanA ExceptionalTurn.ang
  rw [← nx_sq, Real.sqrt_sq_eq_abs]

theorem sT_eq (p : Turn V) : sT x p = |⟪nx x p.y, nx x p.z⟫_ℝ| := by
  unfold sT; rw [← nx_sq, Real.sqrt_sq_eq_abs]

/-- The term of (6) of one ray. -/
noncomputable def term6 (x : V → E) (T : Finset (Finset V)) (A : Finset V) (v : V) : ℝ :=
  10 ^ 6 * dir.real (Wb x T A v) + ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, mu39 (Fend x A v y) (Fend x B y v)

theorem base_frame (h0 : ∀ v, x v ≠ 0) {B : Finset V} (hB : (orthGraph x).IsNClique 3 B) {y : V} (hy : y ∈ B) :
    ∃ u w, (∀ z, z ∈ B ↔ z = y ∨ z = u ∨ z = w) ∧ u ≠ y ∧ w ≠ y ∧ Frame (nx x y) (nx x u) (nx x w) := by
  obtain ⟨u, hu, huy⟩ := Finset.exists_mem_ne (by rw [hB.card_eq]; norm_num) y
  obtain ⟨b, hb, b0, b1⟩ := TurnsHarmonic.list_other hB hy hu huy
  refine ⟨u, b 2, fun z => ?_, huy, ?_, ?_⟩
  · rw [hb.mem]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl b0
      · exact Or.inr (Or.inl b1)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, b0⟩, ⟨1, b1⟩, ⟨2, rfl⟩]
  · rw [← b0]; exact hb.inj.ne (by decide)
  · have := frame_of h0 hb 0
    rw [b0, show (0 : Fin 3) + 1 = 1 from rfl, b1] at this; exact this

/-- **The local bound at a ray of the list**, with the turns it uses. -/
theorem at_ray (H : LocalBound) (h : DisjointFull x T) (h11 : T.card = 11) {A : Finset V} (hA : A ∈ T) {v : V} (hv : v ∈ A) :
    ∃ P : Finset (Turn V), (∀ p ∈ P, IsTurn x T p ∧ p.m = v) ∧ (∀ p ∈ P, ∀ q ∈ P, s(p.y, p.z) = s(q.y, q.z) → p = q) ∧
      term6 x T A v - 565 * ∑ p ∈ P, rew39 (sT x p) (tT x p) (uT x p) ≤ 27085 + 6535 * (((partners x T A v).card : ℝ) - 2) := by
  obtain ⟨hx, hT, dj, full⟩ := h
  have h0 := hx.ne_zero
  obtain ⟨b, c, mA, bv, cv, FA⟩ := base_frame h0 (hT A hA) hv
  have bA : b ∈ A := (mA b).2 (by simp)
  have cA : c ∈ A := (mA c).2 (by simp)
  set m := (partners x T A v).card with hm
  let e : Fin m ≃ {B // B ∈ partners x T A v} := (partners x T A v).equivFin.symm
  have pr : ∀ i, (e i).1 ∈ T ∧ Disjoint A (e i).1 ∧ ∃ y ∈ (e i).1, (orthGraph x).Adj v y := fun i => mem_partners.1 (e i).2
  choose y yB vy using fun i => (pr i).2.2
  choose u w mB uy wy FB using fun i => base_frame h0 (hT _ (pr i).1) (yB i)
  have eT := fun i => (pr i).1
  have eD := fun i => (pr i).2.1
  have uB : ∀ i, u i ∈ (e i).1 := fun i => (mB i _).2 (by simp)
  have yA : ∀ i, y i ∉ A := fun i h' => Finset.disjoint_left.1 (eD i) h' (yB i)
  have vB : ∀ i, v ∉ (e i).1 := fun i h' => Finset.disjoint_left.1 (eD i) hv h'
  have ei : ∀ i j, i ≠ j → Disjoint (e i).1 (e j).1 := fun i j ne =>
    dj _ (eT i) _ (eT j) fun h' => ne (e.injective (Subtype.ext h'))
  have yy : ∀ i j, i ≠ j → y i ≠ y j := fun i j ne h' => Finset.disjoint_left.1 (ei i j ne) (yB i) (h' ▸ yB j)
  have sep := TwoAverages.separate_of_rays hx hT
  have off : ∀ i, ∀ a ∈ A, a ≠ v → ⟪nx x a, nx x (y i)⟫_ℝ ≠ 0 := by
    intro i a ha hav
    refine nx_ne h0 fun h' => ?_
    have ad : (orthGraph x).Adj (y i) a := ⟨fun q => yA i (q ▸ ha), by rw [real_inner_comm]; exact h'⟩
    exact hav (sep A hA (y i) (yA i) a ha v hv ad (vy i).symm)
  have yo : ∀ i j, i ≠ j → ⟪x (y i), x (y j)⟫_ℝ ≠ 0 := by
    intro i j ne h'
    have cl : (orthGraph x).IsNClique 3 {v, y i, y j} :=
      SimpleGraph.is3Clique_iff.2 ⟨v, y i, y j, vy i, vy j, ⟨yy i j ne, h'⟩, rfl⟩
    have cT := full _ (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [Finset.mem_biUnion.2 ⟨A, hA, hv⟩, Finset.mem_biUnion.2 ⟨_, eT i, yB i⟩, Finset.mem_biUnion.2 ⟨_, eT j, yB j⟩]) cl
    have : ({v, y i, y j} : Finset V) = A := by
      by_contra n
      exact Finset.disjoint_left.1 (dj _ cT _ hA n) (Finset.mem_insert_self _ _) hv
    exact yA i (this ▸ by simp)
  have par : ∀ i j, i ≠ j → ∀ s : ℝ, nx x (y i) ≠ s • nx x (y j) := by
    intro i j ne s h'
    have n1 := norm_ne_zero_iff.2 (h0 (y i))
    refine hx.not_parallel (y j) (y i) (yy i j ne).symm (‖x (y i)‖ * (s * (‖x (y j)‖)⁻¹)) ?_
    unfold nx at h'
    rw [← smul_smul, ← smul_smul, ← h', smul_smul, mul_inv_cancel₀ n1, one_smul]
  have L : Local (nx x v) (nx x b) (nx x c) (fun i => nx x (y i)) (fun i => nx x (u i)) (fun i => nx x (w i)) :=
    { base := FA
      opp := FB
      orth := fun i => nx_zero (vy i).2
      off := fun i => mul_ne_zero (off i b bA bv) (off i c cA cv)
      ne := fun i j ne => ⟨by have := par i j ne 1; rwa [one_smul] at this, by have := par i j ne (-1); rwa [neg_one_smul] at this⟩
      full := fun i j ne => nx_ne h0 (yo i j ne) }
  have m10 : m ≤ 10 := by
    have : partners x T A v ⊆ T.erase A := fun B hB => by
      obtain ⟨h1, h2, -⟩ := mem_partners.1 hB
      exact Finset.mem_erase.2 ⟨fun e' => Finset.disjoint_left.1 h2 hv (e' ▸ hv), h1⟩
    have := Finset.card_le_card this
    rw [Finset.card_erase_of_mem hA, h11] at this; exact this
  obtain ⟨P, hP, hS⟩ := H _ _ _ _ _ _ m10 L
  let τ : Fin m × Fin m → Turn V := fun q => ⟨y q.1, v, y q.2, (e q.1).1, (e q.2).1, u q.1, u q.2⟩
  have inj : ∀ p ∈ P, ∀ q ∈ P, s(y p.1, y p.2) = s(y q.1, y q.2) → p = q := by
    intro p hp q hq he
    have yi : Function.Injective y := fun i j h' => by by_contra ne; exact yy i j ne h'
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (yi h1) (yi h2)
    · have k1 := yi h1; have k2 := yi h2
      have a1 := hP p hp; have a2 := hP q hq
      rw [k1, k2] at a1; exact absurd a1 a2.not_gt
  refine ⟨P.image τ, fun p hp => ?_, fun p hp q hq he => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have ne := (hP q hq).ne
    exact ⟨⟨(vy _).2, (vy _).2, yy _ _ ne, yo _ _ ne, eT _, eT _, yB _, yB _, vB _, vB _, uB _, uB _, uy _, uy _⟩, rfl⟩
  · obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    rw [inj p' hp' q' hq' he]
  · refine le_trans (le_of_eq ?_) hS
    unfold term6 scoreL
    have w1 : Wb x T A v = Wloc (nx x v) (nx x b) (nx x c) (fun i => nx x (y i)) (fun i => nx x (u i)) (fun i => nx x (w i)) := by
      ext p
      unfold Wb Wloc
      rw [Set.mem_setOf_eq, Set.mem_setOf_eq, ← and_assoc]
      refine and_congr ⟨fun k => ⟨k b bA bv, k c cA cv⟩, fun k z hz ne => ?_⟩ ⟨?_, ?_⟩
      · rcases (mA z).1 hz with rfl | rfl | rfl
        exacts [absurd rfl ne, k.1, k.2]
      · rintro ⟨B, hB, y', hy', ad, l, k⟩
        obtain ⟨i, hi⟩ := e.surjective ⟨B, hB⟩
        have hB' : (e i).1 = B := by rw [hi]
        subst hB'
        have : y' = y i := (unique_angle hx hT hA (eT i) (eD i) hv hv hy' (yB i) ad (vy i)).2
        subst this
        exact ⟨i, l, k _ (uB i) (uy i), k _ ((mB i _).2 (by simp)) (wy i)⟩
      · rintro ⟨i, l, k1, k2⟩
        refine ⟨_, (e i).2, y i, yB i, vy i, l, fun z hz ne => ?_⟩
        rcases (mB i z).1 hz with rfl | rfl | rfl
        exacts [absurd rfl ne, k1, k2]
    have w2 : ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, mu39 (Fend x A v y) (Fend x B y v) =
        ∑ i, mu39 ((1 - 2 * ⟪nx x (y i), nx x b⟫_ℝ ^ 2) ^ 2) ((1 - 2 * ⟪nx x v, nx x (u i)⟫_ℝ ^ 2) ^ 2) := by
      rw [← Finset.sum_coe_sort, ← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (y i)]
      · rw [TurnsHarmonic.Fend_eq h0 (hT A hA) hv bA bv (vy i).2,
          TurnsHarmonic.Fend_eq h0 (hT _ (eT i)) (yB i) (uB i) (uy i) (vy i).symm.2, nx_sq, nx_sq]; rfl
      · intro y' hy' ne
        obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hy'
        exact absurd (unique_angle hx hT hA (eT i) (eD i) hv hv k1 (yB i) k2 (vy i)).2 ne
      · exact fun hn => absurd (Finset.mem_filter.2 ⟨yB i, vy i⟩) hn
    have w3 : ∑ p ∈ P.image τ, rew39 (sT x p) (tT x p) (uT x p) =
        ∑ q ∈ P, rew39 |⟪nx x (y q.1), nx x (y q.2)⟫_ℝ| (tanA (nx x v) (nx x (u q.2))) (tanA (nx x v) (nx x (u q.1))) := by
      rw [Finset.sum_image fun p hp q hq he => inj p hp q hq (by
        have h1 := congrArg Turn.y he; have h2 := congrArg Turn.z he
        rw [show y p.1 = y q.1 from h1, show y p.2 = y q.2 from h2])]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [sT_eq, tT, uT, tan_eq, tan_eq]
    rw [w1, w2, w3]

/-! ### The sum -/

/-- Disjoint bases: colourable or no choice of representatives. -/
theorem no_choice (h : DisjointFull x T) (hG : GraphUncolourable (orthGraph x) T) : NoChoice (orthGraph x) T := by
  refine ExceptionalTurn.noChoice_of h.rays h.bases ?_ hG
  rw [Finset.card_biUnion (t := id) fun A hA B hB ne => h.disj A hA B hB ne]
  have : ∑ A ∈ T, (id A).card = ∑ _A ∈ T, 3 := Finset.sum_congr rfl fun B hB => (h.bases B hB).card_eq
  rw [this, Finset.sum_const, smul_eq_mul]; omega

theorem LL_le (hx : BowTies.IsRays x) (hT : Bases x T) : LL x T ≤ 2 * numContacts x T := by
  rw [← sum_partners hx hT]
  exact Finset.sum_le_sum fun A hA => Finset.sum_le_sum fun v hv => marks_le_partners hx hT hA hv

/-- The rays of disjoint bases summed: (6) and (7), with `E` as it is. -/
theorem total (H : LocalBound) (h : DisjointFull x T) (h11 : T.card = 11) (hG : GraphUncolourable (orthGraph x) T) :
    (10 : ℝ) ^ 6 ≤ 33 * 27085 + 6535 * (2 * (numContacts x T : ℝ) - 66) + 565 * (11 / 4 * (121 / 2 - numContacts x T) + 5 * EE x T / 4) := by
  have ex : ∀ (A : Finset V) (v : V), ∃ P : Finset (Turn V), A ∈ T → v ∈ A → (∀ p ∈ P, IsTurn x T p ∧ p.m = v) ∧
      (∀ p ∈ P, ∀ q ∈ P, s(p.y, p.z) = s(q.y, q.z) → p = q) ∧
      term6 x T A v - 565 * ∑ p ∈ P, rew39 (sT x p) (tT x p) (uT x p) ≤ 27085 + 6535 * (((partners x T A v).card : ℝ) - 2) := by
    intro A v
    by_cases k : A ∈ T ∧ v ∈ A
    · obtain ⟨P, hP⟩ := at_ray H h h11 k.1 k.2; exact ⟨P, fun _ _ => hP⟩
    · exact ⟨∅, fun k1 k2 => absurd ⟨k1, k2⟩ k⟩
  choose P hP using ex
  let O := T.sigma fun A => A
  have memO : ∀ {o}, o ∈ O → o.1 ∈ T ∧ o.2 ∈ o.1 := fun h => Finset.mem_sigma.1 h
  have same : ∀ o ∈ O, ∀ r ∈ O, o.2 = r.2 → o = r := by
    rintro ⟨A, v⟩ ho ⟨B, w⟩ hr e
    obtain ⟨a1, a2⟩ := memO ho
    obtain ⟨b1, b2⟩ := memO hr
    dsimp only at a1 a2 b1 b2 e
    subst e
    have : A = B := by by_contra ne; exact Finset.disjoint_left.1 (h.disj A a1 B b1 ne) a2 b2
    rw [this]
  have fact := fun o (ho : o ∈ O) => hP o.1 o.2 (memO ho).1 (memO ho).2
  have tl : TurnList x T (O.biUnion fun o => P o.1 o.2) := by
    refine ⟨fun p hp => ?_, fun p hp q hq e1 e2 => ?_⟩
    · obtain ⟨o, ho, hp⟩ := Finset.mem_biUnion.1 hp
      exact ((fact o ho).1 p hp).1
    · obtain ⟨o, ho, hp⟩ := Finset.mem_biUnion.1 hp
      obtain ⟨r, hr, hq⟩ := Finset.mem_biUnion.1 hq
      have : o = r := same o ho r hr (by rw [← ((fact o ho).1 p hp).2, ← ((fact r hr).1 q hq).2, e1])
      subst this
      exact (fact o ho).2.1 p hp q hq e2
  have six := inequalitySix x T h.rays h.bases (no_choice h hG) _ tl
  rw [Finset.sum_biUnion] at six
  swap
  · intro o ho r hr ne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    exact ne (same o ho r hr (by rw [← ((fact o ho).1 p hp).2, ← ((fact r hr).1 p hq).2]))
  have s1 : ∑ A ∈ T, ∑ v ∈ A, (10 ^ 6 * dir.real (Wb x T A v)
      + ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, mu39 (Fend x A v y) (Fend x B y v)) = ∑ o ∈ O, term6 x T o.1 o.2 := by
    rw [Finset.sum_sigma]; rfl
  have s2 := Finset.sum_le_sum fun o ho => (fact o ho).2.2
  have s3 : ∑ o ∈ O, ((partners x T o.1 o.2).card : ℝ) = 2 * numContacts x T := by
    have := sum_partners h.rays h.bases
    rw [Finset.sum_sigma'] at this; exact_mod_cast this
  have s4 : (O.card : ℝ) = 33 := by
    have : O.card = 33 := by
      rw [Finset.card_sigma, Finset.sum_congr rfl fun B hB => (h.bases B hB).card_eq]; simp [h11]
    rw [this]; norm_num
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, s3, Finset.sum_const,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, s4] at s2
  rw [s1, h11] at six
  push_cast at six
  linarith

/-- **At least 39 contacts** for eleven disjoint bases, from (2) and (7). -/
theorem disjointCase (h2 : Two) (H : LocalBound) : DisjointCase := by
  intro V x T h h11 hG
  by_contra hn
  have hN : numContacts x T ≤ 38 := by omega
  have t := total H h h11 hG
  have hE := smallE h2 x T h.rays h.bases hG h11 ((LL_le h.rays h.bases).trans (by omega))
  have hN : (numContacts x T : ℝ) ≤ 38 := by exact_mod_cast hN
  linarith

/-- **At least 39 contacts.** -/
theorem thirtyNine (h2 : Two) (H : LocalBound) (hS : SharingCase) : ThirtyNine := by
  intro V x T hx full h11 hG
  by_cases s : ∃ A ∈ T, ∃ B ∈ T, A ≠ B ∧ ¬Disjoint A B
  · exact hS x T hx full h11 s hG
  · push Not at s
    exact disjointCase h2 H x T ⟨hx, fun B hB => (full B).1 hB, s, fun B _ hB => (full B).2 hB⟩ h11 hG

end NegativeSixth
