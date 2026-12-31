import SmallestTwoFailures.Position
import RigidFifteen.Main
import RigidFifteen.Apart

/-!
# Minimal failures (049zzj, section 2; 049zzh, 049zzi)

`exists_minimal`: a failure contains a minimal one.  `eq_copy`: a minimal failure with thirteen rays is a copy of Yu-Oh.  `loose_le`: how many bodies of a copy can be left to further rays.
`pair_cases`: what is left for two disjoint minimal failures.  `least`, `remains`: the theorems.
-/

open scoped Classical InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open BalancedCuts OneCopy
open RigidFifteen (Enumeration IsRoot IsCopy fifteen thirteen)

namespace SmallestTwoFailures

variable {U V : E ≃ₗᵢ[ℝ] E} {X A B : Finset Ray} {t : ℝ}

theorem exists_minimal {n : ℕ} : ∀ {A : Finset Ray}, A.card = n → Failure A → ∃ A' ⊆ A, Minimal A' := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hn hA
    by_cases k : ∃ v ∈ A, Failure (A.erase v)
    · obtain ⟨v, hv, f⟩ := k
      obtain ⟨A', s, m⟩ := ih _ (by rw [← hn]; exact Finset.card_erase_lt_of_mem hv) rfl f
      exact ⟨A', s.trans (Finset.erase_subset _ _), m⟩
    · push Not at k
      refine ⟨A, subset_rfl, hA, fun v => ?_⟩
      have c := k v.1 v.2
      rw [Failure, not_not] at c
      let f : (graph A).induce {w | w ≠ v} →g graph (A.erase v.1) := ⟨fun w => ⟨w.1.1, Finset.mem_erase.2 ⟨fun e => w.2 (Subtype.ext e), w.1.2⟩⟩, fun {a b} h => ⟨fun e => h.1 (Subtype.ext (show a.1.1 = b.1.1 from congrArg (fun z => z.1) e)), h.2⟩⟩
      exact c.of_hom f

theorem real_part (A : Finset Ray) : SevenAndThree.RealRays (RigidFifteen.part rep A) := ⟨fun v => rep_rays.ne_zero v.1, fun v w h => rep_rays.not_parallel v.1 w.1 fun e => h (Subtype.ext e)⟩

/-- The whole coordinates of the thirteen rays in the other list. -/
def pz (i : Fin 13) : ℤ × ℤ × ℤ := (RigidFifteen.poles i 0, RigidFifteen.poles i 1, RigidFifteen.poles i 2)

theorem eq_copy (h : IsCopy (RigidFifteen.part rep A) thirteen) : ∃ U, A = copy U := by
  obtain ⟨e, U, k⟩ := h
  have ok : ∀ i, Good (whole (pz i)) ∧ InList YV (whole (pz i)) := by decide +kernel
  refine ⟨U, Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_⟩
  · obtain ⟨i, hi⟩ := e.surjective ⟨p, hp⟩
    obtain ⟨r, hr⟩ := k i
    obtain ⟨gi, w, hw, z⟩ := ok i
    have hr : rep p = r • U (vec (whole (pz i))) := by
      have : rep (e i).1 = r • U (thirteen i) := hr
      rw [hi] at this; rw [this]; congr 2; ext j; fin_cases j <;> simp [thirteen, RigidFifteen.rv, vec, whole, pz, Num.val]
    have r0 : r ≠ 0 := by rintro rfl; exact rep_rays.ne_zero p (by rw [hr, zero_smul])
    obtain ⟨a, a0, e1⟩ := rep_pt (U := U) gi
    have : p = pt U (whole (pz i)) := by
      by_contra n
      refine rep_rays.not_parallel _ _ (Ne.symm n) (r * a⁻¹) ?_
      rw [e1, hr, smul_smul, mul_assoc, inv_mul_cancel₀ a0, mul_one]
    rw [this, (pt_eq gi (good_YV w hw)).2 z]; exact mem_rays.2 ⟨w, hw, rfl⟩
  · rw [card_copy]; have := Fintype.card_congr e; rw [Fintype.card_fin, Fintype.card_coe] at this; omega

/-! ### Families with an index set, for `RigidFifteen` -/

/-- The rays of `A` among those of `X`. -/
noncomputable def lift (X A : Finset Ray) : Finset X := Finset.univ.filter fun v => v.1 ∈ A

theorem copy_lift {W : Type} {y : W → E} (hA : A ⊆ X) (h : IsCopy (RigidFifteen.part rep A) y) : IsCopy (RigidFifteen.part (RigidFifteen.part rep X) (lift X A)) y := by
  obtain ⟨e, U, k⟩ := h
  let f : A ≃ lift X A := ⟨fun v => ⟨⟨v.1, hA v.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, v.2⟩⟩, fun v => ⟨v.1.1, (Finset.mem_filter.1 v.2).2⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨e.trans f, U, k⟩

theorem lift_disjoint (d : Disjoint A B) : Disjoint (lift X A) (lift X B) := Finset.disjoint_left.2 fun _ h1 h2 => Finset.disjoint_left.1 d (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2

theorem in_base (cov : AllCovered rep X) (v : X) : RigidFifteen.InBase (orthGraph (RigidFifteen.part rep X)) v := by
  obtain ⟨a, ha, b, hb, B⟩ := cov v.1 v.2
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨fun e => perp_ne B.1 (congrArg Subtype.val e), B.1⟩, ⟨fun e => perp_ne B.2.1 (congrArg Subtype.val e), B.2.1⟩, fun e => perp_ne B.2.2 (congrArg Subtype.val e), B.2.2⟩

/-! ### Bodies left to further rays -/

/-- The bodies of `U` in no base of `copy U ∪ D`. -/
noncomputable def left (U : E ≃ₗᵢ[ℝ] E) (D : Finset Ray) : Finset Ray := (rays U bodyV).filter fun p => ¬Covered rep (copy U ∪ D) p

/-- **Each of these bodies has its own further ray.** -/
theorem left_out {D : Finset Ray} (cov : AllCovered rep X) (hU : copy U ⊆ X) : ∃ a : Ray → Ray, (∀ p ∈ left U D, a p ∈ X \ (copy U ∪ D) ∧ ∃ b ∈ X, Base rep p (a p) b) ∧ Set.InjOn a (left U D) := by
  have ex : ∀ p ∈ left U D, ∃ a, a ∈ X \ (copy U ∪ D) ∧ ∃ b ∈ X, Base rep p a b := fun p hp => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨a, ha, b, hb, B⟩ := cov p (hU (body_copy h1))
    by_cases k : a ∈ copy U ∪ D
    · by_cases k' : b ∈ copy U ∪ D
      · exact absurd ⟨a, k, b, k', B⟩ h2
      · exact ⟨b, Finset.mem_sdiff.2 ⟨hb, k'⟩, a, ha, B.swap⟩
    · exact ⟨a, Finset.mem_sdiff.2 ⟨ha, k⟩, b, hb, B⟩
  choose! a h using ex
  refine ⟨a, h, fun p hp q hq e => ?_⟩
  obtain ⟨m, b, -, B⟩ := h p hp; obtain ⟨-, b', -, B'⟩ := h q hq
  exact one_body' (fun k => (Finset.mem_sdiff.1 m).2 (Finset.mem_union_left _ k)) (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hq).1 B.1 (by rw [e]; exact B'.1)

theorem out_card {D : Finset Ray} (hU : copy U ⊆ X) (hD : D ⊆ X) (d : Disjoint (copy U) D) : (X \ (copy U ∪ D)).card + 13 + D.card = X.card := by
  have := Finset.card_sdiff_add_card_eq_card (Finset.union_subset hU hD)
  rw [Finset.card_union_of_disjoint d, card_copy] at this; omega

theorem left_le {D : Finset Ray} (cov : AllCovered rep X) (hU : copy U ⊆ X) : (left U D).card ≤ (X \ (copy U ∪ D)).card := by
  obtain ⟨a, h, i⟩ := left_out (D := D) cov hU
  exact Finset.card_le_card_of_injOn a (fun p hp => (h p hp).1) i

/-! ### Two disjoint minimal failures -/

/-- **What is left for two disjoint minimal failures in a covered family with at most 31 rays**, the smaller one first. -/
theorem pair_cases (H1 : Enumeration) (H2 : TwoLoose) (ht : IsRoot t) (cov : AllCovered rep X) (le : X.card ≤ 31) (hA : A ⊆ X) (hB : B ⊆ X) (d : Disjoint A B) (mA : Minimal A) (mB : Minimal B) (ab : A.card ≤ B.card) :
    (∃ U V, A = copy U ∧ B = copy V) ∨ (∃ U, A = copy U ∧ B.card = 18) ∨ (∃ U, A = copy U ∧ B.card = 16 ∧ X.card = 31) ∨ IsCopy (RigidFifteen.part rep A) (fifteen t) ∧ A.card = 15 ∧ B.card = 16 := by
  have c : A.card + B.card ≤ X.card := by rw [← Finset.card_union_of_disjoint d]; exact Finset.card_le_card (Finset.union_subset hA hB)
  have sA := RigidFifteen.sizes H1 (real_part A) mA
  have sB := RigidFifteen.sizes H1 (real_part B) mB
  rw [Fintype.card_coe] at sA sB
  have cA := RigidFifteen.classify H1 ht (real_part A) mA (by rw [Fintype.card_coe]; omega)
  have hy := real_part X
  have hn : Fintype.card X ≤ 31 := by rw [Fintype.card_coe]; exact le
  have ib := in_base cov
  have dl := lift_disjoint (X := X) d
  have size : ∀ {A : Finset Ray} {m : ℕ} {y : Fin m → E}, IsCopy (RigidFifteen.part rep A) y → A.card = m := fun {A m y} h => by have := h.card; rwa [Fintype.card_coe, Fintype.card_fin] at this
  by_cases b15 : B.card ≤ 15
  · have cB := RigidFifteen.classify H1 ht (real_part B) mB (by rw [Fintype.card_coe]; exact b15)
    rcases cA with a | a <;> rcases cB with b | b
    · obtain ⟨U, hU⟩ := eq_copy a; obtain ⟨V, hV⟩ := eq_copy b; exact Or.inl ⟨U, V, hU, hV⟩
    · exact absurd dl (RigidFifteen.yu_oh_fifteen_apart ht hy ib hn (copy_lift hA a) (copy_lift hB b))
    · have := size a; have := size b; omega
    · exact absurd dl (RigidFifteen.fifteens_apart ht hy ib hn (copy_lift hA a) (copy_lift hB b))
  · rcases cA with a | a
    · obtain ⟨U, rfl⟩ := eq_copy a
      rw [card_copy] at c
      have o := out_card hA hB d
      by_cases b18 : B.card = 18
      · exact Or.inr (Or.inl ⟨U, rfl, b18⟩)
      · have two := H2 U B mB (by omega) d
        have := two.trans (left_le (D := B) cov hA)
        exact Or.inr (Or.inr (Or.inl ⟨U, rfl, by omega, by omega⟩))
    · have := size a
      exact Or.inr (Or.inr (Or.inr ⟨a, this, by omega⟩))

/-- **049zzj, the theorem.** -/
theorem least (H1 : Enumeration) (H2 : TwoLoose) (R : Room) : Least := fun X cov ⟨A, hA, B, hB, d, fA, fB⟩ => by
  by_cases le : X.card ≤ 30
  swap
  · exact ⟨by omega, fun e => by omega⟩
  obtain ⟨t, ht⟩ := RigidFifteen.exists_root
  obtain ⟨A', a1, mA⟩ := exists_minimal rfl fA
  obtain ⟨B', b1, mB⟩ := exists_minimal rfl fB
  have d' : Disjoint A' B' := Finset.disjoint_of_subset_left a1 (Finset.disjoint_of_subset_right b1 d)
  have main : ∀ A B : Finset Ray, A ⊆ X → B ⊆ X → Disjoint A B → Minimal A → Minimal B → A.card ≤ B.card → 30 ≤ X.card ∧ (X.card = 30 → ∃ g s c, X = rays g (family s c)) := by
    intro A B hA hB d mA mB ab
    have c : A.card + B.card ≤ X.card := by rw [← Finset.card_union_of_disjoint d]; exact Finset.card_le_card (Finset.union_subset hA hB)
    rcases pair_cases H1 H2 ht cov (by omega) hA hB d mA mB ab with ⟨U, V, rfl, rfl⟩ | ⟨U, rfl, k⟩ | ⟨U, rfl, k, k'⟩ | ⟨-, k, k'⟩
    · exact copies_thirty R cov (by omega) hA hB d
    · rw [card_copy] at c; omega
    · omega
    · omega
  rcases Nat.le_total A'.card B'.card with k | k
  · exact main A' B' (a1.trans hA) (b1.trans hB) d' mA mB k
  · exact main B' A' (b1.trans hB) (a1.trans hA) d'.symm mB mA k

/-- **Sixteen rays are impossible, too**, next to Yu-Oh. -/
theorem no_sixteen (H2 : TwoLoose) (H3 : SixteenTests) (cov : AllCovered rep X) (e : X.card = 31) (hU : copy U ⊆ X) (hB : B ⊆ X) (d : Disjoint (copy U) B) (mB : Minimal B) (h : B.card = 16) : False := by
  have o := out_card hU hB d
  have two : 2 ≤ (left U B).card := H2 U B mB (Or.inl h) d
  have le := left_le (D := B) cov hU
  obtain ⟨p, q, pq, l⟩ := Finset.card_eq_two.1 (show (left U B).card = 2 by omega)
  obtain ⟨a, ha, inj⟩ := left_out (D := B) cov hU
  have pm : p ∈ left U B := by rw [l]; simp
  have qm : q ∈ left U B := by rw [l]; simp
  have ne : a p ≠ a q := fun k => pq (inj pm qm k)
  have out : X \ (copy U ∪ B) = {a p, a q} := (Finset.eq_of_subset_of_card_le (fun r hr => by
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact (ha p pm).1
    · rw [Finset.mem_singleton.1 hr]; exact (ha q qm).1) (by rw [Finset.card_pair ne]; omega)).symm
  have all : X = copy U ∪ B ∪ {a p, a q} := by rw [← out]; exact (Finset.union_sdiff_of_subset (Finset.union_subset hU hB)).symm
  have nU : ∀ {p}, p ∈ left U B → a p ∉ copy U := fun hp k => (Finset.mem_sdiff.1 (ha _ hp).1).2 (Finset.mem_union_left _ k)
  -- the partner of `a p` is in the union
  have mate : ∀ p q, p ∈ left U B → q ∈ left U B → p ≠ q → X \ (copy U ∪ B) = {a p, a q} → ∃ w ∈ copy U ∪ B, Base rep (a p) p w := fun p q pm qm pq out => by
    obtain ⟨-, b, hb, Bp⟩ := ha p pm
    refine ⟨b, by_contra fun n => ?_, Bp.rot⟩
    have : b ∈ ({a p, a q} : Finset Ray) := out ▸ Finset.mem_sdiff.2 ⟨hb, n⟩
    rcases Finset.mem_insert.1 this with k | k
    · exact perp_ne Bp.2.2 k.symm
    · have k := Finset.mem_singleton.1 k
      obtain ⟨-, b', -, Bq⟩ := ha q qm
      exact pq (one_body' (nU qm) (Finset.mem_filter.1 pm).1 (Finset.mem_filter.1 qm).1 (k ▸ Bp.2.1) Bq.1)
  exact H3 U B mB h d p q pq l (a p) (a q) (mate p q pm qm pq out) (mate q p qm pm pq.symm (by rw [out, Finset.pair_comm])) (all ▸ cov)

/-- **What remains**, for a class of covered families in which two copies of Yu-Oh are never disjoint. -/
theorem remains_of (H1 : Enumeration) (H2 : TwoLoose) (H3 : SixteenTests) (H4 : FifteenSixteen) {P : Finset Ray → Prop} (cov : ∀ X, P X → AllCovered rep X)
    (no : ∀ X, P X → X.card ≤ 31 → ∀ U V, copy U ⊆ X → copy V ⊆ X → ¬Disjoint (copy U) (copy V)) : Remains P := fun X h le A hA B hB d mA mB => by
  obtain ⟨t, ht⟩ := RigidFifteen.exists_root
  have main : ∀ A B : Finset Ray, A ⊆ X → B ⊆ X → Disjoint A B → Minimal A → Minimal B → A.card ≤ B.card → (∃ U, A = copy U) ∧ B.card = 18 := by
    intro A B hA hB d mA mB ab
    have c : A.card + B.card = (A ∪ B).card := (Finset.card_union_of_disjoint d).symm
    have sub := Finset.union_subset hA hB
    have cs := Finset.card_le_card sub
    rcases pair_cases H1 H2 ht (cov X h) le hA hB d mA mB ab with ⟨U, V, rfl, rfl⟩ | ⟨U, k, k'⟩ | ⟨U, rfl, k, k'⟩ | ⟨a, k, k'⟩
    · exact absurd d (no X h le U V hA hB)
    · exact ⟨⟨U, k⟩, k'⟩
    · exact (no_sixteen H2 H3 (cov X h) k' hA hB d mB k).elim
    · have e : A ∪ B = X := Finset.eq_of_subset_of_card_le sub (by omega)
      exact absurd (by rw [e]; exact cov X h) (H4 t ht A B a mB k' d)
  rcases Nat.le_total A.card B.card with k | k
  · exact Or.inl (main A B hA hB d mA mB k)
  · exact Or.inr (main B A hB hA d.symm mB mA k)

/-- **Ray-critical systems.** -/
theorem remains_critical (H1 : Enumeration) (H2 : TwoLoose) (H3 : SixteenTests) (H4 : FifteenSixteen) (R : Room) (T : Tight) : Remains RayCritical :=
  remains_of H1 H2 H3 H4 (fun _ h => h.covered) (no_two_copies R T)

/-- **Covered systems without a KS colouring**, with the hypothesis `Positions` of `OneCopy` in place of `Room` and `Tight`. -/
theorem remains_covered (H1 : Enumeration) (H2 : TwoLoose) (H3 : SixteenTests) (H4 : FifteenSixteen) (hP : Positions) : Remains fun X => AllCovered rep X ∧ ¬Colourable X :=
  remains_of H1 H2 H3 H4 (fun _ h => h.1) fun X h le U V hU hV => not_disjoint hP ⟨hU, hV, le, fun p hp => h.1 p (hU (body_copy hp)), fun p hp => h.1 p (hV (body_copy hp))⟩ h.2

end SmallestTwoFailures
