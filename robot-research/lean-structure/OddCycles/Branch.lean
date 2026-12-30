import OddCycles.Count
import NoFourfold.Numbers

/-!
# Section 4 of 045b: no branching at a repeated ray

With at most 34 contacts every ray lies in at most two bases that contain a further repeated ray.  The text first shows that a
branching ray has no extra neighbour and exactly three repeated mates; here this is not needed: a mark at a branching ray `v`
is a mark at two or more of its three occurrences, so charging `v` once saves enough in every case.
-/

open MeasureTheory
open scoped InnerProductSpace
open Classical TriangleRules

namespace OddCycles

open TwoAverages
open Turns (nx nx_norm nx_zero)
open PatternRule (dir dir_real)
open StarBases (sh_mono sh_union)
open Polygon (Frame)
open NoFourfold (Win P lossBase lossBeater private_bound loss_five affine sh_Win measurable_Win)

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)}
variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx hT

/-- One occurrence with `r` marks: the winner is beaten with probability at most `0.015567 r`. -/
lemma win_le {A : Finset V} (hA : A ∈ T) {v : V} (hv : v ∈ A) :
    dir.real (Wev x T A v) ≤ 0.015567 * (marks x T A v).card := by
  obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hx hT hA hv
  have hb : b ∈ A := by rw [eA]; simp
  have hc : c ∈ A := by rw [eA]; simp
  refine le_trans ?_ (private_bound _).1
  let κ := {u // u ∈ marks x T A v}
  have ml := Mates.mates_le (ι := κ) fr (u := fun j => nx x j.1) (fun j => nx_norm hx.ne_zero _)
    (fun j => (mark_geo hx hT hA hv j.2).1)
  rw [Fintype.card_coe] at ml
  set S := {p : E | (⟪p, nx x b⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2 ∧ ⟪p, nx x c⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2) ∧
    ∀ j : κ, ⟪p, nx x j.1⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2} with hS
  have mS : MeasurableSet S := by
    rw [hS, Set.ofPred_and]
    refine (measurable_Win _ _ _).inter ?_
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) (by fun_prop)
  have m := sh_mono (A := Wev x T A v ∪ S) (B := Win (nx x v) (nx x b) (nx x c)) (by
    rintro p (hp | hp)
    · exact ⟨hp.1 b hb bv, hp.1 c hc cv⟩
    · exact hp.1)
  rw [sh_union (Set.disjoint_left.2 fun p h1 h2 => by
    obtain ⟨-, u, hu, hlt⟩ := h1
    exact lt_asymm hlt (h2.2 ⟨u, hu⟩)) mS, sh_Win fr] at m
  rw [dir_real]
  unfold P
  linarith

/-- The three or more occurrences of `v` together. -/
lemma star_le {v : V} {K : Finset (Finset V)} (hK : ∀ A ∈ K, A ∈ T ∧ v ∈ A) :
    dir.real (⋃ A ∈ K, Wev x T A v) ≤ 0.00488 * K.card + 0.0213 * (K.biUnion fun A => marks x T A v).card := by
  have ex : ∀ A : Finset V, ∃ q : V × V, A ∈ K → q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 ≠ v ∧ q.2 ≠ v ∧ Frame (nx x v) (nx x q.1) (nx x q.2) := by
    intro A
    by_cases h : A ∈ K
    · obtain ⟨b, c, eA, bv, cv, bc, fr⟩ := mates hx hT (hK A h).1 (hK A h).2
      exact ⟨(b, c), fun _ => ⟨by rw [eA]; simp, by rw [eA]; simp, bv, cv, fr⟩⟩
    · exact ⟨(v, v), fun h' => absurd h' h⟩
  choose q hq using ex
  have hπ := Real.pi_pos
  have a := affine K (K.biUnion fun A => marks x T A v) (a := nx x v) (b := fun A => nx x (q A).1) (c := fun A => nx x (q A).2)
    (u := fun y => nx x y) (nx_norm hx.ne_zero v) (fun A hA => (hq A hA).2.2.2.2) (fun y _ => nx_norm hx.ne_zero y)
    (fun y hy => by
      obtain ⟨A, hA, hy⟩ := Finset.mem_biUnion.1 hy
      exact (mark_geo hx hT (hK A hA).1 (hK A hA).2 hy).1) (w := Real.pi / 5) (by linarith) (by linarith)
  rw [dir_real]
  refine (sh_mono ?_).trans (a.trans ?_)
  · intro p hp
    obtain ⟨A, hA, hw, y, hy, l⟩ := Set.mem_iUnion₂.1 hp
    exact ⟨⟨A, hA, hw _ (hq A hA).1 (hq A hA).2.2.1, hw _ (hq A hA).2.1 (hq A hA).2.2.2.1⟩, y,
      Finset.mem_biUnion.2 ⟨A, hA, hy⟩, l⟩
  · have := mul_le_mul_of_nonneg_left loss_five.1 (Nat.cast_nonneg K.card : (0:ℝ) ≤ _)
    have := mul_le_mul_of_nonneg_left loss_five.2 (Nat.cast_nonneg (K.biUnion fun A => marks x T A v).card : (0:ℝ) ≤ _)
    linarith

/-- A base that contains a neighbour of `v` but not `v` is disjoint from each base through `v` without this neighbour. -/
lemma apart {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) {v y : V} (vA : v ∈ A) (vB : v ∉ B) (yB : y ∈ B) (yA : y ∉ A)
    (adj : (orthGraph x).Adj v y) : Disjoint A B := by
  rw [Finset.disjoint_left]
  intro z zA zB
  have zv : v ≠ z := fun h => vB (h ▸ zB)
  exact yA (separate_of_rays hx hT B hB v vB y yB z zB adj ((hT A hA).isClique vA zA zv) ▸ zA)

/-- Bases of `S` that supply the same mark. -/
lemma dup {A : Finset V} (hA : A ∈ T) {w y : V} (hw : w ∈ A) {S : Finset (Finset V)} (hS : S ⊆ partners x T A w)
    (hy : ∀ B ∈ S, y ∈ B) (adj : (orthGraph x).Adj w y) : S.card ≤ (partners x T A w).card - (marks x T A w).card + 1 := by
  have ex : ∀ z ∈ (marks x T A w).erase y, ∃ B ∈ partners x T A w \ S, z ∈ B := by
    intro z hz
    obtain ⟨ne, hz⟩ := Finset.mem_erase.1 hz
    obtain ⟨-, h1, B, hB, d, hzB⟩ := Finset.mem_filter.1 hz
    refine ⟨B, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hB, d, z, hzB, h1⟩, fun h => ne ?_⟩, hzB⟩
    exact (unique_angle hx hT hA hB d hw hw hzB (hy B h) h1 adj).2
  choose! f h1 h2 using ex
  have c := Finset.card_le_card_of_injOn f h1 fun u hu z hz e => by
    obtain ⟨-, hu'⟩ := Finset.mem_erase.1 hu
    obtain ⟨-, hz'⟩ := Finset.mem_erase.1 hz
    have b := Finset.mem_filter.1 (Finset.mem_sdiff.1 (h1 u hu)).1
    exact (unique_angle hx hT hA b.1 b.2.1 hw hw (h2 u hu) (e ▸ h2 z hz) (Finset.mem_filter.1 hu').2.1
      (Finset.mem_filter.1 hz').2.1).2
  rw [Finset.card_sdiff_of_subset hS] at c
  have := Finset.pred_card_le_card_erase (s := marks x T A w) (a := y)
  have := Finset.card_le_card hS
  have := marks_le_partners hx hT hA hw
  omega

/-- The bases through `v` that contain a further repeated ray. -/
noncomputable def linked (T : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  {A ∈ T | v ∈ A ∧ ∃ u ∈ A, u ≠ v ∧ ∃ B ∈ T, B ≠ A ∧ u ∈ B}

/-- **No branching.** -/
theorem no_branch (unc : GraphUncolourable (orthGraph x) T) (h34 : numContacts x T ≤ 34) (v : V) : (linked T v).card ≤ 2 := by
  by_contra hc
  have hc : 3 ≤ (linked T v).card := by omega
  let K : Finset (Finset V) := {A ∈ T | v ∈ A}
  have hK : ∀ A ∈ K, A ∈ T ∧ v ∈ A := fun A hA => Finset.mem_filter.1 hA
  have LK : linked T v ⊆ K := fun A hA => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hA).1, (Finset.mem_filter.1 hA).2.1⟩
  have cl := fun A hA => (hT A hA).isClique
  have same : ∀ {A B : Finset V}, A ∈ T → B ∈ T → ∀ {u w : V}, u ≠ w → u ∈ A → w ∈ A → u ∈ B → w ∈ B → A = B :=
    fun hA hB _ _ ne h1 h2 h3 h4 => same_base (clique hT) (separate_of_rays hx hT) hA hB ne h1 h2 h3 h4
  have ex : ∀ A ∈ linked T v, ∃ q : (_ : Finset V) × V, q.2 ∈ A ∧ q.2 ≠ v ∧ q.1 ∈ T ∧ q.1 ≠ A ∧ q.2 ∈ q.1 := by
    intro A hA
    obtain ⟨-, -, u, h1, h2, B, h3, h4, h5⟩ := Finset.mem_filter.1 hA
    exact ⟨⟨B, u⟩, h1, h2, h3, h4, h5⟩
  have : Nonempty ((_ : Finset V) × V) := ⟨⟨∅, v⟩⟩
  choose! q q1 q2 q3 q4 q5 using ex
  have vq : ∀ A ∈ linked T v, v ∉ (q A).1 := fun A hA h =>
    q4 A hA (same (q3 A hA) (hK A (LK hA)).1 (q2 A hA) (q5 A hA) h (q1 A hA) (hK A (LK hA)).2)
  have adj : ∀ A ∈ linked T v, (orthGraph x).Adj v (q A).2 := fun A hA => cl A (hK A (LK hA)).1 (hK A (LK hA)).2 (q1 A hA) (q2 A hA).symm
  have out : ∀ A ∈ linked T v, ∀ A' ∈ K, A' ≠ A → (q A).2 ∉ A' := fun A hA A' hA' ne h =>
    ne (same (hK A' hA').1 (hK A (LK hA)).1 (q2 A hA) h (hK A' hA').2 (q1 A hA) (hK A (LK hA)).2)
  have dis : ∀ A ∈ linked T v, ∀ A' ∈ K, A' ≠ A → Disjoint A' (q A).1 := fun A hA A' hA' ne =>
    apart hx hT (hK A' hA').1 (q3 A hA) (hK A' hA').2 (vq A hA) (q5 A hA) (out A hA A' hA' ne) (adj A hA)
  -- the duplicates
  let g : (_ : Finset V) × V → ℕ := fun a => (partners x T a.1 a.2).card - (marks x T a.1 a.2).card
  have eD : repeats x T = ∑ a ∈ T.sigma fun A => A, g a := by unfold repeats; rw [Finset.sum_sigma]
  have D3 : (linked T v).card * (K.card - 2) ≤ repeats x T := by
    rw [eD, ← smul_eq_mul, ← Finset.sum_const]
    have inj : Set.InjOn q (linked T v) := by
      intro A hA A' hA' e
      by_contra ne
      exact out A hA A' (LK hA') (Ne.symm ne) (by rw [e]; exact q1 A' hA')
    calc ∑ _ ∈ linked T v, (K.card - 2) ≤ ∑ A ∈ linked T v, g (q A) := Finset.sum_le_sum fun A hA => by
          have := dup hx hT (q3 A hA) (q5 A hA) (y := v) (S := K.erase A) (fun A' hA' => by
            obtain ⟨ne, hA'⟩ := Finset.mem_erase.1 hA'
            exact Finset.mem_filter.2 ⟨(hK A' hA').1, (dis A hA A' hA' ne).symm, v, (hK A' hA').2, (adj A hA).symm⟩)
            (fun A' hA' => (hK A' (Finset.mem_of_mem_erase hA')).2) (adj A hA).symm
          rw [Finset.card_erase_of_mem (LK hA)] at this
          simp only [g]; omega
      _ = ∑ a ∈ (linked T v).image q, g a := (Finset.sum_image inj).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset fun a ha => by
          obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 ha
          exact Finset.mem_sigma.2 ⟨q3 A hA, q5 A hA⟩
  -- the marks
  have sm : ∑ a ∈ T.sigma (fun A => A), (marks x T a.1 a.2).card + repeats x T = 2 * numContacts x T := by
    rw [eD, ← sum_partners hx hT, ← Finset.sum_add_distrib, Finset.sum_sigma' T fun A => A]
    refine Finset.sum_congr rfl fun a ha => ?_
    have := marks_le_partners hx hT (Finset.mem_sigma.1 ha).1 (Finset.mem_sigma.1 ha).2
    simp only [g]; omega
  -- the winners
  have all : 1 ≤ dir.real (⋃ a ∈ T.sigma fun A => A, Wev x T a.1 a.2) := by
    have h : ∀ᵐ p ∂dir, p ∈ ⋃ a ∈ T.sigma fun A => A, Wev x T a.1 a.2 := by
      filter_upwards [no_ties hx] with p hp
      obtain ⟨A, hA, v, hv, hw⟩ := some_win hx hT unc hp
      exact Set.mem_iUnion₂.2 ⟨⟨A, v⟩, Finset.mem_sigma.2 ⟨hA, hv⟩, hw⟩
    exact ((measureReal_congr (Filter.eventuallyEqSet_univ.2 h)).trans probReal_univ).ge
  let S₀ := (T.sigma fun A => A).filter fun a => a.2 ≠ v
  let S₁ := (T.sigma fun A => A).filter fun a => ¬a.2 ≠ v
  have w1 : ∀ s ⊆ T.sigma fun A => A, dir.real (⋃ a ∈ s, Wev x T a.1 a.2) ≤ 0.015567 * ((∑ a ∈ s, (marks x T a.1 a.2).card : ℕ) : ℝ) := by
    intro s hs
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => win_le hx hT (Finset.mem_sigma.1 (hs ha)).1 (Finset.mem_sigma.1 (hs ha)).2
  have many : 65 ≤ ∑ a ∈ T.sigma (fun A => A), (marks x T a.1 a.2).card := by
    have := all.trans (w1 _ subset_rfl)
    by_contra h
    have h : ((∑ a ∈ T.sigma (fun A => A), (marks x T a.1 a.2).card : ℕ) : ℝ) ≤ 64 := by exact_mod_cast (show _ ≤ 64 by omega)
    linarith
  have k3 : K.card = 3 := by
    have a := Finset.card_le_card LK
    by_contra h
    have : 3 * 2 ≤ (linked T v).card * (K.card - 2) := Nat.mul_le_mul hc (by omega)
    omega
  have eK : linked T v = K := Finset.eq_of_subset_of_card_le LK (by omega)
  have D3 : 3 ≤ repeats x T := by rw [k3] at D3; omega
  -- the marks at `v`
  let J := K.biUnion fun A => marks x T A v
  have mJ : ∀ y ∈ J, ∀ A ∈ K, y ∉ A → y ∈ marks x T A v := by
    intro y hy A hA yA
    obtain ⟨A', hA', hy⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨h0, h1, B, hB, d, hyB⟩ := Finset.mem_filter.1 hy
    exact Finset.mem_filter.2 ⟨h0, h1, B, hB, apart hx hT (hK A hA).1 hB (hK A hA).2
      (fun h => Finset.disjoint_left.1 d (hK A' hA').2 h) hyB yA h1, hyB⟩
  have R2 : 2 * J.card ≤ ∑ A ∈ K, (marks x T A v).card := by
    have e : ∑ A ∈ K, (marks x T A v).card = ∑ y ∈ J, (K.filter fun A => y ∈ marks x T A v).card := by
      have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := K) (t := J) (fun A y => y ∈ marks x T A v)
      refine Eq.trans ?_ this
      refine Finset.sum_congr rfl fun A hA => ?_
      congr 1; ext y
      simp only [Finset.bipartiteAbove, Finset.mem_filter]
      exact ⟨fun h => ⟨Finset.mem_biUnion.2 ⟨A, hA, h⟩, h⟩, fun h => h.2⟩
    rw [e, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun y hy => ?_
    have vy : v ≠ y := by
      obtain ⟨A', -, hy⟩ := Finset.mem_biUnion.1 hy
      exact (Finset.mem_filter.1 hy).2.1.ne
    have one : (K.filter fun A => y ∈ A).card ≤ 1 := Finset.card_le_one.2 fun A hA B hB => by
      obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hA
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hB
      exact same (hK A a1).1 (hK B b1).1 vy (hK A a1).2 a2 (hK B b1).2 b2
    have sp := Finset.card_filter_add_card_filter_not (s := K) fun A => y ∈ A
    have : (K.filter fun A => ¬y ∈ A).card ≤ (K.filter fun A => y ∈ marks x T A v).card :=
      Finset.card_le_card fun A hA => by
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 hA
        exact Finset.mem_filter.2 ⟨a1, mJ y hy A a1 a2⟩
    omega
  have J3 : 3 ≤ J.card := by
    rw [← k3]
    refine Finset.card_le_card_of_injOn (fun A => (q A).2) (fun A hA => ?_) fun A hA A' hA' e => ?_
    · have hA : A ∈ K := hA
      obtain ⟨A', hA', ne⟩ := Finset.exists_mem_ne (show 1 < K.card by omega) A
      have hL : A ∈ linked T v := eK ▸ hA
      exact Finset.mem_biUnion.2 ⟨A', hA', Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨_, q3 A hL, q5 A hL⟩, adj A hL, _, q3 A hL,
        dis A hL A' hA' ne, q5 A hL⟩⟩
    · by_contra ne
      have hL : A ∈ linked T v := eK ▸ hA
      have hL' : A' ∈ linked T v := eK ▸ hA'
      have e : (q A).2 = (q A').2 := e
      exact out A hL A' hA' (Ne.symm ne) (by rw [e]; exact q1 A' hL')
  -- together
  have e1 : ∑ a ∈ S₁, (marks x T a.1 a.2).card = ∑ A ∈ K, (marks x T A v).card := by
    refine Finset.sum_nbij' (fun a => a.1) (fun A => ⟨A, v⟩) (fun a ha => ?_) (fun A hA => ?_) (fun a ha => ?_) (fun A _ => rfl) fun a ha => ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
      have h2 := not_not.1 h2
      obtain ⟨h3, h4⟩ := Finset.mem_sigma.1 h1
      exact Finset.mem_filter.2 ⟨h3, h2 ▸ h4⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_sigma.2 (hK A hA), by simp⟩
    · have h2 := not_not.1 (Finset.mem_filter.1 ha).2
      exact Sigma.ext rfl (heq_of_eq h2.symm)
    · have h2 := not_not.1 (Finset.mem_filter.1 ha).2
      rw [h2]
  have sp := Finset.sum_filter_add_sum_filter_not (T.sigma fun A => A) (fun a => a.2 ≠ v) fun a => (marks x T a.1 a.2).card
  have e2 : (⋃ a ∈ S₁, Wev x T a.1 a.2) ⊆ ⋃ A ∈ K, Wev x T A v := by
    intro p hp
    obtain ⟨a, ha, hp⟩ := Set.mem_iUnion₂.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    have h2 := not_not.1 h2
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.1 h1
    rw [h2] at hp h4
    exact Set.mem_iUnion₂.2 ⟨a.1, Finset.mem_filter.2 ⟨h3, h4⟩, hp⟩
  have un : (⋃ a ∈ T.sigma fun A => A, Wev x T a.1 a.2) ⊆ (⋃ a ∈ S₀, Wev x T a.1 a.2) ∪ ⋃ A ∈ K, Wev x T A v := by
    intro p hp
    obtain ⟨a, ha, hp⟩ := Set.mem_iUnion₂.1 hp
    by_cases h : a.2 ≠ v
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩, hp⟩)
    · exact Or.inr (e2 (Set.mem_iUnion₂.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩, hp⟩))
  have t := all.trans ((measureReal_mono un).trans (measureReal_union_le _ _))
  have a := w1 S₀ (Finset.filter_subset _ _)
  have b := star_le hx hT hK
  rw [k3] at b
  have n0 : ∑ a ∈ S₀, (marks x T a.1 a.2).card + 2 * J.card ≤ 65 := by
    have : ∑ a ∈ S₀, (marks x T a.1 a.2).card + ∑ a ∈ S₁, (marks x T a.1 a.2).card = _ := sp
    omega
  have n0 : ((∑ a ∈ S₀, (marks x T a.1 a.2).card : ℕ) : ℝ) + 2 * J.card ≤ 65 := by exact_mod_cast n0
  have J3 : (3:ℝ) ≤ J.card := by exact_mod_cast J3
  change _ ≤ 0.00488 * ((3 : ℕ) : ℝ) + 0.0213 * (J.card : ℝ) at b
  push_cast at n0
  norm_num at a b t
  linarith

end

end OddCycles
