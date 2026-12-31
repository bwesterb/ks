import ActiveProblem.Classify
import TwoHighStars.Main

/-!
# The active problem around a threefold ray: main theorems (math-model 056ba, 056bb, 056bd; 056bc sections 3, 4)

* `exists_form_five`, `exists_form_four`: the hand part.  Every system of the situation gives a form on one of the listed shapes, with `k(X)` slots.
* `not_connected` (056bb), `needs_ordinary_mate` (056bd), `not_connected_thirty`, `not_connected_one_mate` (056bc); `extra_pairs` (056ba) is in `Pairs.lean`.

Hypotheses that are not proved in Lean: `ConnectedSearch`, `SplitSearch`, `ConnectedSearchFour` (searches), `DegreeRecords` (only for `extra_pairs`), and the
earlier results `TwoHighStars.AtMostOne` (056v), `NoExtraThreeTwo` (056z).
-/

open scoped InnerProductSpace
open Classical
open TriangleRules hiding sg sg_sq sg_ne away
open TwoThreefold CommonMate HeightSupports
open TwoHighStars (AtMostOne)

set_option linter.unusedSectionVars false

namespace ActiveProblem

variable {V : Type} [Fintype V] {x : V → E} {o : V}

local notation "𝔾" => orthGraph x

/-! ### The two situations of the texts -/

/-- With 056v every other ray is in one or two bases. -/
lemma low (A : AtMostOne) (h : Twelve x) (h29 : 29 ≤ Fintype.card V) (h3 : mul 𝔾 o = 3) (v : V) (hv : v ≠ o) : mul 𝔾 v = 1 ∨ mul 𝔾 v = 2 := by
  have a := h.one_le v
  have b := h.le_three v
  have c : mul 𝔾 v ≠ 3 := fun e => hv (Finset.card_le_one.1 (A x h h29) v (by simp [e]) o (by simp [h3]))
  omega

lemma mate_two {h h' : V} (oh : (𝔾).Adj o h) (oh' : (𝔾).Adj o h') (hh : (𝔾).Adj h h') (a : 1 ≤ mulAway 𝔾 o h) : 2 ≤ mul 𝔾 h ∧ Together 𝔾 o h := by
  have t : Together 𝔾 o h := ⟨_, triangle oh oh' hh, by simp, by simp⟩
  exact ⟨by have := mulAway_mate t; omega, t⟩

/-- All neighbours of `X` private. -/
theorem Setting.of_private (h : IsKS x) (h12 : (bases 𝔾).card = 12) (h3 : mul 𝔾 o = 3) (lo : ∀ v, v ≠ o → mul 𝔾 v = 1 ∨ mul 𝔾 v = 2)
    (hp : ∀ y, (𝔾).Adj o y → mul 𝔾 y = 1) : Setting x o :=
  ⟨h, h12, h3, lo, fun y oy => (mulAway_le y).trans (hp y oy).le, fun y y' oy oy' a _ yy => by
    have := (mate_two oy oy' yy a).1; rw [hp y oy] at this; omega⟩

/-- 056bc section 4: exactly one ordinary neighbour of `X`, and it is a mate. -/
theorem Setting.of_one_mate (h : IsKS x) (h12 : (bases 𝔾).card = 12) (h3 : mul 𝔾 o = 3) (lo : ∀ v, v ≠ o → mul 𝔾 v = 1 ∨ mul 𝔾 v = 2)
    {y : V} (hy : Mate 𝔾 o y) (only : ∀ u, (𝔾).Adj o u → u ≠ y → mul 𝔾 u = 1) : Setting x o := by
  have key : ∀ u, (𝔾).Adj o u → 2 ≤ mul 𝔾 u → u = y := fun u ou h2 => by
    by_contra n; rw [only u ou n] at h2; omega
  refine ⟨h, h12, h3, lo, fun u ou => ?_, fun u u' ou ou' a a' uu => ?_⟩
  · by_cases e : u = y
    · subst e
      have := mulAway_mate hy.2
      rcases lo u ou.ne' with h | h <;> omega
    · exact (mulAway_le u).trans (only u ou e).le
  · exact uu.ne ((key u ou (mate_two ou ou' uu a).1).trans (key u' ou' (mate_two ou' ou uu.symm a').1).symm)

/-- An active ray has its full multiplicity among the nine. -/
lemma mulAway_active {v : V} (n : v ≠ o) (h : ¬(𝔾).Adj o v) : mulAway 𝔾 o v = mul 𝔾 v := by
  unfold mulAway mul SixResidual.times away
  congr 1; ext t
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, fun h3 => h ((mem_bases.1 h1).1 _ h3 _ h2 n.symm)⟩, h2⟩⟩

lemma mulAway_pole : mulAway 𝔾 o o = 0 := by
  unfold mulAway
  exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun t ht => (mem_away.1 ht).2)

/-- **29 rays: five ordinary rays; 30 rays: four**, if all neighbours of `X` are private. -/
theorem ordinary_private (h12 : (bases 𝔾).card = 12) (h3 : mul 𝔾 o = 3) (lo : ∀ v, v ≠ o → mul 𝔾 v = 1 ∨ mul 𝔾 v = 2)
    (hp : ∀ y, (𝔾).Adj o y → mul 𝔾 y = 1) : (ordinary x o).card + Fintype.card V = 34 := by
  have a := ordinary_count h3 lo
  have : ordinary x o = Finset.univ.filter fun v => mul 𝔾 v = 2 := by
    ext v
    rw [mem_ordinary]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases n : v = o
    · subst n; rw [mulAway_pole, h3]; omega
    by_cases q : (𝔾).Adj o v
    · have := @mulAway_le V _ 𝔾 o v; rw [hp v q] at this ⊢; omega
    · rw [mulAway_active n q]
  rw [this]; omega

/-- **29 rays and one ordinary neighbour, a mate: four ordinary rays among the nine bases.** -/
theorem ordinary_one_mate (h12 : (bases 𝔾).card = 12) (h3 : mul 𝔾 o = 3) (lo : ∀ v, v ≠ o → mul 𝔾 v = 1 ∨ mul 𝔾 v = 2) (h29 : Fintype.card V = 29)
    {y : V} (hy : Mate 𝔾 o y) (y2 : mul 𝔾 y = 2) (only : ∀ u, (𝔾).Adj o u → u ≠ y → mul 𝔾 u = 1) : (ordinary x o).card = 4 := by
  rw [← four_active h3 lo h12 h29 hy.1 y2 fun u ou h2 => by by_contra n; rw [only u ou n] at h2; omega]
  congr 1; ext v
  rw [mem_ordinary]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    have n : v ≠ o := by rintro rfl; rw [mulAway_pole] at h; omega
    have q : ¬(𝔾).Adj o v := fun q => by
      by_cases e : v = y
      · subst e; have := once_away hy y2; omega
      · have := @mulAway_le V _ 𝔾 o v; rw [only v q e] at this; omega
    exact ⟨by rwa [← mulAway_active n q], n, q⟩
  · rintro ⟨h, n, q⟩; rwa [mulAway_active n q]

/-! ### The hand part -/

/-- **Sections 1 of 056ba, 056bb, 056bd; 056bd section 2**: with five ordinary rays the system gives a form on one of the 13 shapes. -/
theorem exists_form_five (S : Setting x o) (h : (ordinary x o).card = 5) :
    ∃ T ∈ connectedFive ++ splitFive, ∃ P F, P.card = load 𝔾 o ∧ Form (triples T) P F := by
  obtain ⟨T, hT, ι, N⟩ := names_five S h
  obtain ⟨F, -, hF⟩ := N.form S
  exact ⟨T, hT, _, F, N.card_slots S, hF⟩

/-- With four ordinary rays: one of the seven shapes. -/
theorem exists_form_four (S : Setting x o) (h : (ordinary x o).card = 4) :
    ∃ T ∈ connectedFour ++ splitFour, ∃ P F, P.card = load 𝔾 o ∧ Form (triples T) P F := by
  obtain ⟨T, hT, ι, N⟩ := names_four S h
  obtain ⟨F, -, hF⟩ := N.form S
  exact ⟨T, hT, _, F, N.card_slots S, hF⟩

/-! ### Components and loose bases of the shapes -/

/-- The number of triples of the table with the label `a`. -/
def cnt {m : ℕ} (T : Fin 9 → Fin 3 → Fin m) (a : Fin m) : ℕ := (Finset.univ.filter fun i : Fin 9 => ∃ j, T i j = a).card

/-- The triples do not cross the line between the labels `< k` and `≥ k`, and there is an ordinary label on both sides. -/
def parted {m : ℕ} (T : Fin 9 → Fin 3 → Fin m) (k : ℕ) : Bool :=
  decide ((∀ i, (∀ j, (T i j).1 < k) ∨ ∀ j, k ≤ (T i j).1) ∧ (∃ a : Fin m, a.1 < k ∧ cnt T a = 2) ∧ ∃ a : Fin m, k ≤ a.1 ∧ cnt T a = 2)

/-- The number of triples without an ordinary label. -/
def looseCount {m : ℕ} (T : Fin 9 → Fin 3 → Fin m) : ℕ := (Finset.univ.filter fun i : Fin 9 => ∀ j, cnt T (T i j) ≠ 2).card

set_option maxRecDepth 100000 in
lemma split_five_check : (splitFive.all fun T => (parted T 11 || parted T 12) && Nat.ble (looseCount T) 2) = true := by decide +kernel

theorem split_five_parted : ∀ T ∈ splitFive, (parted T 11 = true ∨ parted T 12 = true) ∧ looseCount T ≤ 2 := fun T hT => by
  have h := List.all_eq_true.1 split_five_check T hT
  rwa [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h

set_option maxRecDepth 100000 in
lemma split_four_check : (splitFour.all fun T => (parted T 12 || parted T 13) && Nat.ble (looseCount T) 3) = true := by decide +kernel

theorem split_four_parted : ∀ T ∈ splitFour, (parted T 12 = true ∨ parted T 13 = true) ∧ looseCount T ≤ 3 := fun T hT => by
  have h := List.all_eq_true.1 split_four_check T hT
  rwa [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h

section
variable {m : ℕ} {T : Fin 9 → Fin 3 → Fin m} {ι : Fin m → V} (S : Setting x o) (N : Names x o (triples T) ι)
include S N

lemma row_inj : Function.Injective fun i : Fin 9 => Finset.univ.image (T i) := by
  have h := N.B_card S
  unfold triples at h
  have := Finset.card_image_iff.1 (h.trans (by rfl : 9 = (Finset.univ : Finset (Fin 9)).card))
  exact fun i j e => this (Finset.mem_coe.2 (Finset.mem_univ i)) (Finset.mem_coe.2 (Finset.mem_univ j)) e

lemma times_cnt (a : Fin m) : times (triples T) a = cnt T a := by
  unfold times cnt
  symm
  refine Finset.card_bij (fun i _ => Finset.univ.image (T i)) (fun i hi => ?_) (fun i _ j _ e => row_inj S N e) fun t ht => ?_
  · obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hi).2
    simp only [Finset.mem_filter]
    exact ⟨Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩, Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩⟩
  · simp only [Finset.mem_filter] at ht
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h2
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, j, hj⟩, rfl⟩

lemma ordinary_iff (a : Fin m) : ι a ∈ ordinary x o ↔ cnt T a = 2 := by rw [mem_ordinary, ← N.times_eq, times_cnt S N]

lemma not_connected_of_parted {k : ℕ} (h : parted T k = true) : ¬Connected x o := by
  intro hc
  unfold parted at h
  obtain ⟨h1, ⟨a, a1, a2⟩, b, b1, b2⟩ := of_decide_eq_true h
  have key : ∀ v, Relation.ReflTransGen (fun a b => b ∈ ordinary x o ∧ ∃ t ∈ away 𝔾 o, a ∈ t ∧ b ∈ t) (ι a) v → ∃ c : Fin m, ι c = v ∧ c.1 < k := by
    intro v hv
    induction hv with
    | refl => exact ⟨a, rfl, a1⟩
    | tail _ h ih =>
      obtain ⟨c, rfl, hc⟩ := ih
      obtain ⟨-, t, ht, t1, t2⟩ := h
      obtain ⟨s, hs, rfl⟩ := (N.bases t).1 ht
      obtain ⟨d, d1, rfl⟩ := Finset.mem_image.1 t2
      refine ⟨d, rfl, ?_⟩
      have c1 := N.mem_image.1 t1
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 c1
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.1 d1
      rcases h1 i with h | h
      · exact h j'
      · have := h j; omega
  obtain ⟨c, e, hc⟩ := key _ (hc _ ((ordinary_iff S N a).2 a2) _ ((ordinary_iff S N b).2 b2))
  rw [N.inj e] at hc; omega

lemma loose_card : (loose x o).card = looseCount T := by
  symm
  unfold looseCount loose
  refine Finset.card_bij (fun i _ => (Finset.univ.image (T i)).image ι) (fun i hi => ?_)
    (fun i _ j _ e => row_inj S N (Finset.image_injective N.inj e)) fun t ht => ?_
  · refine Finset.mem_filter.2 ⟨N.base (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩), fun v hv => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
    rw [ordinary_iff S N]; exact (Finset.mem_filter.1 hi).2 j
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    obtain ⟨s, hs, rfl⟩ := (N.bases t).1 h1
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j => ?_⟩, rfl⟩
    rw [Ne, ← ordinary_iff S N]
    exact h2 _ (N.mem_image.2 (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))

end

/-! ### The theorems -/

/-- **056bb for a situation**: five ordinary rays among the nine bases, `k(X)` two or three. -/
theorem not_connected_of (H : ConnectedSearch) (S : Setting x o) (h5 : (ordinary x o).card = 5) (hb : load 𝔾 o = 2 ∨ load 𝔾 o = 3) :
    ¬Connected x o ∧ (loose x o).card ≤ 2 := by
  obtain ⟨T, hT, ι, N⟩ := names_five S h5
  obtain ⟨F, -, hF⟩ := N.form S
  rcases List.mem_append.1 hT with h | h
  · exact absurd hF (H T h _ F (by rwa [N.card_slots S]))
  · obtain ⟨p, q⟩ := split_five_parted T h
    exact ⟨p.elim (not_connected_of_parted S N) (not_connected_of_parted S N), by rwa [loose_card S N]⟩

/-- **056bc for a situation**: four ordinary rays. -/
theorem not_connected_four_of (H : ConnectedSearchFour) (S : Setting x o) (h4 : (ordinary x o).card = 4) (hb : load 𝔾 o = 2 ∨ load 𝔾 o = 3) :
    ¬Connected x o ∧ (loose x o).card ≤ 3 := by
  obtain ⟨T, hT, ι, N⟩ := names_four S h4
  obtain ⟨F, -, hF⟩ := N.form S
  rcases List.mem_append.1 hT with h | h
  · exact absurd hF (H T h _ F (by rwa [N.card_slots S]))
  · obtain ⟨p, q⟩ := split_four_parted T h
    exact ⟨p.elim (not_connected_of_parted S N) (not_connected_of_parted S N), by rwa [loose_card S N]⟩

/-- `k(X)` is two or three if all neighbours of `X` are private (056y, section 5). -/
lemma load_two_or_three (h : Twelve x) (h3 : mul 𝔾 o = 3) (lo : ∀ v, v ≠ o → mul 𝔾 v = 1 ∨ mul 𝔾 v = 2) (hp : ∀ y, (𝔾).Adj o y → mul 𝔾 y = 1) :
    load 𝔾 o = 2 ∨ load 𝔾 o = 3 := by
  have := two_or_three ⟨h.ks, h.one_le, fun v hv => by rcases lo v hv with h | h <;> omega⟩ h.critical h.order h.twelve h3 hp
  omega

/-- **The theorem of 056bb.**  A ray-critical uncolourable family of 29 rays with exactly twelve bases; `X` in three bases, with private neighbours only.
Then there are five ordinary rays, they are not all in one component, and at most two of the nine bases away from `X` are loose. -/
theorem not_connected (A : AtMostOne) (H : ConnectedSearch) (h : Twelve x) (h29 : Fintype.card V = 29) (h3 : mul 𝔾 o = 3)
    (hp : ∀ y, (𝔾).Adj o y → mul 𝔾 y = 1) : (ordinary x o).card = 5 ∧ ¬Connected x o ∧ (loose x o).card ≤ 2 := by
  have lo := low A h h29.ge h3
  have c := ordinary_private h.twelve h3 lo hp
  have c5 : (ordinary x o).card = 5 := by omega
  exact ⟨c5, not_connected_of H (.of_private h.ks h.twelve h3 lo hp) c5 (load_two_or_three h h3 lo hp)⟩

/-- **The theorem of 056bc, sections 3**: the same on 30 rays, four ordinary rays, at most three loose bases. -/
theorem not_connected_thirty (A : AtMostOne) (H : ConnectedSearchFour) (h : Twelve x) (h30 : Fintype.card V = 30) (h3 : mul 𝔾 o = 3)
    (hp : ∀ y, (𝔾).Adj o y → mul 𝔾 y = 1) : (ordinary x o).card = 4 ∧ ¬Connected x o ∧ (loose x o).card ≤ 3 := by
  have lo := low A h (by omega) h3
  have c := ordinary_private h.twelve h3 lo hp
  have c4 : (ordinary x o).card = 4 := by omega
  exact ⟨c4, not_connected_four_of H (.of_private h.ks h.twelve h3 lo hp) c4 (load_two_or_three h h3 lo hp)⟩

/-- **056bc, section 4**: 29 rays, `X` has exactly one ordinary neighbour, a mate, and `k(X)` is two or three. -/
theorem not_connected_one_mate (A : AtMostOne) (H : ConnectedSearchFour) (h : Twelve x) (h29 : Fintype.card V = 29) (h3 : mul 𝔾 o = 3)
    {y : V} (hy : Mate 𝔾 o y) (y2 : mul 𝔾 y = 2) (only : ∀ u, (𝔾).Adj o u → u ≠ y → mul 𝔾 u = 1) (hb : load 𝔾 o = 2 ∨ load 𝔾 o = 3) :
    (ordinary x o).card = 4 ∧ ¬Connected x o ∧ (loose x o).card ≤ 3 := by
  have lo := low A h h29.ge h3
  have c4 := ordinary_one_mate h.twelve h3 lo h29 hy y2 only
  exact ⟨c4, not_connected_four_of H (.of_one_mate h.ks h.twelve h3 lo hy only) c4 hb⟩

/-- No form at all with five ordinary rays: a threefold ray with private neighbours only is impossible on 29 rays. -/
theorem not_isolated (A : AtMostOne) (H₁ : ConnectedSearch) (H₂ : SplitSearch) (h : Twelve x) (h29 : Fintype.card V = 29) (h3 : mul 𝔾 o = 3) :
    ¬∀ y, (𝔾).Adj o y → mul 𝔾 y = 1 := by
  intro hp
  have lo := low A h h29.ge h3
  have c := ordinary_private h.twelve h3 lo hp
  obtain ⟨T, hT, P, F, hP, hF⟩ := exists_form_five (.of_private h.ks h.twelve h3 lo hp) (by omega)
  have hb := load_two_or_three h h3 lo hp
  rw [← hP] at hb
  exact (List.mem_append.1 hT).elim (fun h => H₁ T h P F hb hF) fun h => H₂ T h P F hb hF

/-- **The theorem of 056bd.**  A ray-critical uncolourable family of 29 rays with exactly twelve bases: a ray in three bases has a mate that is in two
bases.  Hypotheses: 056v, 056z, and the searches of 056bb and 056bd. -/
theorem needs_ordinary_mate (A : AtMostOne) (Z : NoExtraThreeTwo) (H₁ : ConnectedSearch) (H₂ : SplitSearch) (h : Twelve x)
    (h29 : Fintype.card V = 29) (h3 : mul 𝔾 o = 3) : ∃ y, Mate 𝔾 o y ∧ mul 𝔾 y = 2 := by
  by_contra hcon
  push Not at hcon
  refine not_isolated A H₁ H₂ h h29 h3 fun y oy => ?_
  have lo := low A h h29.ge h3 y oy.ne'
  refine lo.resolve_right fun y2 => ?_
  by_cases t : Together 𝔾 o y
  · exact hcon y ⟨oy, t⟩ y2
  · exact Z x h h29.ge o y ⟨oy, t⟩ h3 y2

/-- The same with the inputs of 056v written out. -/
theorem needs_ordinary_mate' (I : TwoHighStars.Interiors 15) (S₇ : SevenApart30.SevenSearch) (S : TwoThreefold.HighSearch) (T : ThreeStars.CentreTable)
    (D : TwoHighStars.DoubleSearch) (Z : NoExtraThreeTwo) (H₁ : ConnectedSearch) (H₂ : SplitSearch) (h : Twelve x)
    (h29 : Fintype.card V = 29) (h3 : mul 𝔾 o = 3) : ∃ y, Mate 𝔾 o y ∧ mul 𝔾 y = 2 :=
  needs_ordinary_mate (TwoHighStars.atMostOne I S₇ S T D) Z H₁ H₂ h h29 h3

end ActiveProblem
