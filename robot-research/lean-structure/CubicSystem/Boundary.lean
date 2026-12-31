import CubicSystem.BoundaryStatement
import CosineField.Core

/-! # The extension criterion and private rays: proofs (056b, sections 1 and 2) -/

namespace Boundary

variable {V ι : Type} {G : SimpleGraph V} {T : Set (Set V)} {b : ι → V} {c : Set V}

section States
variable (G T b c)

theorem state_F (i : ι) : state G T b c i = .F ↔ ¬Sel G b c i ∧ ¬Shared T b i := by
  unfold state; split_ifs <;> simp_all
theorem state_O (i : ι) : state G T b c i = .O ↔ ¬Sel G b c i ∧ Shared T b i := by
  unfold state; split_ifs <;> simp_all
theorem state_Z (i : ι) : state G T b c i = .Z ↔ Sel G b c i ∧ Hit T b c i := by
  unfold state; split_ifs <;> simp_all
theorem state_D (i : ι) : state G T b c i = .D ↔ Sel G b c i ∧ ¬Hit T b c i := by
  unfold state; split_ifs <;> simp_all

end States

/-- A hit pair at a shared ray contains a selected neighbour. -/
theorem sel_of_hit (hb : Frame G T b) {i : ι} (hi : b i ∉ c) (hs : Shared T b i) (h : Hit T b c i) : Sel G b c i := by
  obtain ⟨t, ht, m, ne⟩ := hs
  obtain ⟨v, hv, hc⟩ := h t ht m ne
  exact ⟨v, hc, hb.clique t ht _ m _ hv (by rintro rfl; exact hi hc)⟩

theorem hit_of_private {i : ι} (h : ¬Shared T b i) : Hit T b c i := fun t ht m ne => absurd ⟨t, ht, m, ne⟩ h

/-- Values possible at `b i`: 1 in the states `F`, `O`; -/
theorem can_be_one (i : ι) : ¬Sel G b c i ↔ state G T b c i = .F ∨ state G T b c i = .O := by
  rw [state_F, state_O]; tauto

/-- 0 in the states `F`, `Z`. -/
theorem can_be_zero (hb : Frame G T b) {i : ι} (hi : b i ∉ c) : Hit T b c i ↔ state G T b c i = .F ∨ state G T b c i = .Z := by
  rw [state_F, state_Z]
  constructor
  · intro h
    by_cases s : Sel G b c i
    · exact Or.inr ⟨s, h⟩
    · exact Or.inl ⟨s, fun hs => s (sel_of_hit hb hi hs h)⟩
  · rintro (h | h)
    · exact hit_of_private h.2
    · exact h.2

theorem ColOff.not_mem (hc : ColOff G T (Set.range b) c) (i : ι) : b i ∉ c := fun h => hc.off _ h ⟨i, rfl⟩

/-- Give one removed ray the value 1. -/
theorem insert_col (hc : ColOff G T (Set.range b) c) {i : ι} (h1 : ¬Sel G b c i)
    (h0 : ∀ j, j ≠ i → Hit T b c j) : Col G T (insert (b i) c) := by
  constructor
  · rintro v (rfl | hv) w (rfl | hw) h
    · exact G.loopless.irrefl _ h
    · exact h1 ⟨w, hw, h⟩
    · exact h1 ⟨v, hv, h.symm⟩
    · exact hc.indep v hv w hw h
  · intro t ht
    by_cases hi : b i ∈ t
    · exact ⟨_, hi, Set.mem_insert _ _⟩
    by_cases hj : ∃ j, b j ∈ t
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨v, hv, hvc⟩ := h0 j (by rintro rfl; exact hi hj) t ht hj (by rintro rfl; exact hi ⟨i, rfl⟩)
      exact ⟨v, hv, Set.mem_insert_of_mem _ hvc⟩
    · obtain ⟨v, hv, hvc⟩ := hc.hit t ht (by rintro v hv ⟨j, rfl⟩; exact hj ⟨j, hv⟩)
      exact ⟨v, hv, Set.mem_insert_of_mem _ hvc⟩

/-- **A colouring of the other rays extends to the removed base exactly if its row is not blocked.** -/
theorem extends_iff (hb : Frame G T b) (hc : ColOff G T (Set.range b) c) :
    (∃ c', Col G T c' ∧ ∀ v, v ∉ Set.range b → (v ∈ c' ↔ v ∈ c)) ↔ ¬Blocked (state G T b c) := by
  constructor
  · rintro ⟨c', hc', e⟩
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hc'.hit _ hb.mem
    have n : ∀ j, j ≠ i → b j ∉ c' := fun j hj h =>
      hc'.indep _ h _ hi (hb.clique _ hb.mem _ ⟨j, rfl⟩ _ ⟨i, rfl⟩ (hb.inj.ne hj))
    have s : ¬Sel G b c i := by
      rintro ⟨v, hv, a⟩
      exact hc'.indep _ hi v ((e v (hc.off v hv)).2 hv) a
    have h : ∀ j, j ≠ i → Hit T b c j := by
      intro j hj t ht m ne
      obtain ⟨v, hv, hvc⟩ := hc'.hit t ht
      refine ⟨v, hv, (e v ?_).1 hvc⟩
      rintro ⟨k, rfl⟩
      have : k ≠ j := by rintro rfl; exact n _ hj hvc
      exact ne (hb.single t ht k j this hv m)
    have si := (can_be_one (T := T) i).1 s
    have sj := fun j hj => (can_be_zero hb (hc.not_mem j)).1 (h j hj)
    rintro (⟨j, hD⟩ | ⟨j, k, jk, hj, hk⟩ | hZ)
    · by_cases hj : j = i
      · subst hj; rw [hD] at si; simp at si
      · have := sj j hj; rw [hD] at this; simp at this
    · have a : j = i := by by_contra a; have := sj j a; rw [hj] at this; simp at this
      have a' : k = i := by by_contra a; have := sj k a; rw [hk] at this; simp at this
      exact jk (a.trans a'.symm)
    · rw [hZ i] at si; simp at si
  · intro h
    simp only [Blocked, not_or, not_exists, not_and, not_forall] at h
    obtain ⟨hD, hO, hZ⟩ := h
    have key : ∃ i, ¬Sel G b c i ∧ ∀ j, j ≠ i → Hit T b c j := by
      by_cases o : ∃ i, state G T b c i = .O
      · obtain ⟨i, hi⟩ := o
        refine ⟨i, (can_be_one (T := T) i).2 (Or.inr hi), fun j hj => (can_be_zero hb (hc.not_mem j)).2 ?_⟩
        have := hD j; have := hO i j hj.symm hi
        cases h : state G T b c j <;> simp_all
      · push Not at o
        obtain ⟨i, hi⟩ := hZ
        have f : ∀ j, state G T b c j = .F ∨ state G T b c j = .Z := fun j => by
          have := hD j; have := o j
          cases h : state G T b c j <;> simp_all
        exact ⟨i, (can_be_one (T := T) i).2 (Or.inl ((f i).resolve_right hi)),
          fun j _ => (can_be_zero hb (hc.not_mem j)).2 (f j)⟩
    obtain ⟨i, h1, h0⟩ := key
    refine ⟨_, insert_col hc h1 h0, fun v hv => ⟨?_, Set.mem_insert_of_mem _⟩⟩
    rintro (rfl | h)
    · exact absurd ⟨i, rfl⟩ hv
    · exact h

/-- The rays outside `b` with value 1. -/
theorem Col.restrict (h : Col G T c) : ColOff G T (Set.range b) (c \ Set.range b) :=
  ⟨fun _ hv => hv.2, fun v hv w hw => h.indep v hv.1 w hw.1, fun t ht o => by
    obtain ⟨v, hv, hc⟩ := h.hit t ht
    exact ⟨v, hv, hc, o v hv⟩⟩

/-- **Extension criterion**: there is no colouring exactly if every row of the type is blocked. -/
theorem uncol_iff (hb : Frame G T b) : Uncol G T ↔ ∀ r ∈ rows G T b, Blocked r := by
  constructor
  · rintro h r ⟨c, hc, rfl⟩
    by_contra n
    obtain ⟨c', hc', -⟩ := (extends_iff hb hc).2 n
    exact h c' hc'
  · intro h c hc
    refine (extends_iff hb hc.restrict).1 ⟨c, hc, fun v hv => ?_⟩ (h _ ⟨_, hc.restrict, rfl⟩)
    simp [hv]

/-- An empty type (the other rays have no colouring) is a special case. -/
theorem uncol_of_empty (hb : Frame G T b) (h : rows G T b = ∅) : Uncol G T := (uncol_iff hb).2 (by simp [h])

/-- In every row a shared ray has a state `O`, `Z`, `D` and a private ray a state `F`, `Z`. -/
theorem rows_sub : rows G T b ⊆ {r | ∀ i, (Shared T b i → r i ≠ .F) ∧ (¬Shared T b i → r i = .F ∨ r i = .Z)} := by
  rintro r ⟨c, -, rfl⟩ i
  refine ⟨fun h e => ((state_F ..).1 e).2 h, fun h => ?_⟩
  by_cases s : Sel G b c i
  · exact Or.inr ((state_Z ..).2 ⟨s, hit_of_private h⟩)
  · exact Or.inl ((state_F ..).2 ⟨s, h⟩)

/-- **At most `3^d` rows** are possible for given private and shared rays: 27 for `d = 3`. -/
theorem rows_card [Fintype ι] : (rows G T b).ncard ≤ 3 ^ Fintype.card ι := by
  classical
  let S : ι → Finset St := fun i => if Shared T b i then {.O, .Z, .D} else {.F, .Z}
  have sub : rows G T b ⊆ (Fintype.piFinset S : Set (ι → St)) := by
    intro r hr
    simp only [Finset.mem_coe, Fintype.mem_piFinset, S]
    intro i
    obtain ⟨h1, h2⟩ := rows_sub hr i
    split_ifs with h
    · have := h1 h; cases e : r i <;> simp_all
    · have := h2 h; simpa using this
  refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, ← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod fun i _ => ?_
  simp only [S]; split_ifs <;> decide

/-- In a system without colouring, a colouring of the other rays that hits every other base has the row `Z…Z`. -/
theorem all_Z (hu : Uncol G T) (hc : ColOff G T (Set.range b) c) (h : ∀ i, Hit T b c i) (i : ι) :
    state G T b c i = .Z := by
  refine (state_Z ..).2 ⟨?_, h i⟩
  by_contra n
  exact hu _ (insert_col hc n fun j _ => h j)

/-- **The requirement to hit `b` is essential exactly if the row `Z…Z` occurs.** -/
theorem essential_iff [Nonempty ι] (hu : Uncol G T) : Essential G T b ↔ (fun _ => St.Z) ∈ rows G T b := by
  constructor
  · rintro ⟨c, hc⟩
    have n : ∀ i, b i ∉ c := fun i hi => hu c ⟨hc.indep, fun t ht => by
      by_cases e : t = Set.range b
      · exact ⟨b i, e ▸ ⟨i, rfl⟩, hi⟩
      · exact hc.hit t ⟨ht, e⟩⟩
    have off : ColOff G T (Set.range b) c := ⟨by rintro v hv ⟨i, rfl⟩; exact n i hv, hc.indep, fun t ht o =>
      hc.hit t ⟨ht, fun e => o (b (Classical.arbitrary ι)) (e ▸ ⟨_, rfl⟩) ⟨_, rfl⟩⟩⟩
    exact ⟨c, off, funext fun i => (all_Z hu off (fun i t ht _ ne => hc.hit t ⟨ht, ne⟩) i).symm⟩
  · rintro ⟨c, hc, e⟩
    refine ⟨c, hc.indep, fun t ht => ?_⟩
    by_cases h : ∃ i, b i ∈ t
    · obtain ⟨i, hi⟩ := h
      exact ((state_Z ..).1 (congrFun e i).symm).2 t ht.1 hi ht.2
    · exact hc.hit t ht.1 (by rintro v hv ⟨i, rfl⟩; exact h ⟨i, hv⟩)

/-! ### Private rays (section 2) -/

theorem eq_of_private {P : Set ι} (pr : ∀ i ∈ P, ¬Shared T b i) {t : Set V} (ht : t ∈ T) (h : ¬∀ v ∈ t, v ∉ b '' P) :
    t = Set.range b := by
  push Not at h
  obtain ⟨_, hv, i, hi, rfl⟩ := h
  by_contra ne
  exact pr i hi ⟨t, ht, hv, ne⟩

/-- **Delete a nonempty set `P` of private rays of `b`: in every colouring of the rest all surviving rays of `b` are 0, and
every deleted ray has a neighbour with value 1.**  Only "no colouring" is used, not criticality. -/
theorem private_deleted (hu : Uncol G T) {P : Set ι} (pr : ∀ i ∈ P, ¬Shared T b i)
    (hc : ColOff G T (b '' P) c) : (∀ i, b i ∉ c) ∧ ∀ i ∈ P, Sel G b c i := by
  have h0 : ∀ i, b i ∉ c := fun i hi => hu c ⟨hc.indep, fun t ht => by
    by_cases o : ∀ v ∈ t, v ∉ b '' P
    · exact hc.hit t ht o
    · exact ⟨b i, eq_of_private pr ht o ▸ ⟨i, rfl⟩, hi⟩⟩
  refine ⟨h0, fun i hi => ?_⟩
  by_contra n
  refine hu (insert (b i) c) ⟨?_, fun t ht => ?_⟩
  · rintro v (rfl | hv) w (rfl | hw) h
    · exact G.loopless.irrefl _ h
    · exact n ⟨w, hw, h⟩
    · exact n ⟨v, hv, h.symm⟩
    · exact hc.indep v hv w hw h
  · by_cases o : ∀ v ∈ t, v ∉ b '' P
    · obtain ⟨v, hv, hvc⟩ := hc.hit t ht o
      exact ⟨v, hv, Set.mem_insert_of_mem _ hvc⟩
    · exact ⟨b i, eq_of_private pr ht o ▸ ⟨i, rfl⟩, Set.mem_insert _ _⟩

/-- Such a colouring gives the row `Z…Z`. -/
theorem private_row (hu : Uncol G T) {P : Set ι} (pr : ∀ i ∈ P, ¬Shared T b i)
    (hc : ColOff G T (b '' P) c) : ColOff G T (Set.range b) c ∧ (fun _ => St.Z) = state G T b c := by
  have h0 := (private_deleted hu pr hc).1
  have off : ColOff G T (Set.range b) c := ⟨by rintro v hv ⟨i, rfl⟩; exact h0 i hv, hc.indep, fun t ht o =>
    hc.hit t ht fun v hv h => o v hv (Set.image_subset_range _ _ h)⟩
  refine ⟨off, funext fun i => (all_Z hu off (fun i t ht _ ne => hc.hit t ht ?_) i).symm⟩
  by_contra o
  exact ne (eq_of_private pr ht o)

/-- A larger deletion has a colouring too. -/
theorem ColOff.mono {S S' : Set V} (h : ColOff G T S c) (hs : S ⊆ S') : ColOff G T S' (c \ S') :=
  ⟨fun _ hv => hv.2, fun v hv w hw => h.indep v hv.1 w hw.1, fun t ht o => by
    obtain ⟨v, hv, hc⟩ := h.hit t ht fun v hv hS => o v hv (hs hS)
    exact ⟨v, hv, hc, o v hv⟩⟩

/-- **In a ray-critical system every base with a private ray is essential.**  It is enough that this one ray is needed. -/
theorem essential_of_private (hu : Uncol G T) {i : ι} (pr : ¬Shared T b i)
    (nd : ∃ c, ColOff G T {b i} c) : Essential G T b := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨c, hc⟩ := nd
  rw [← Set.image_singleton] at hc
  exact (essential_iff hu).2 ⟨c, private_row hu (P := {i}) (by rintro _ rfl; exact pr) hc⟩

/-- **Delete one private ray: every other ray of `b` is 0 in every colouring; if the private ray had only the neighbour `v`
outside `b`, then `v` is 1 in every colouring.** -/
theorem private_one (hu : Uncol G T) {i : ι} (pr : ¬Shared T b i) (hc : ColOff G T {b i} c) :
    (∀ j, b j ∉ c) ∧ ∀ v, (∀ w, w ∉ Set.range b → G.Adj (b i) w → w = v) → v ∈ c := by
  rw [← Set.image_singleton] at hc
  obtain ⟨h0, h1⟩ := private_deleted hu (P := {i}) (by rintro _ rfl; exact pr) hc
  refine ⟨h0, fun v hv => ?_⟩
  obtain ⟨w, hw, a⟩ := h1 i rfl
  rwa [← hv w (by rintro ⟨j, rfl⟩; exact h0 j hw) a]

/-! ### Clean rays -/

theorem Clean.shared {i : ι} (h : Clean G T b i) : Shared T b i := by
  obtain ⟨t, h1, ht, -⟩ := h
  exact ⟨t, ht, (h1 t ht).2 rfl⟩

/-- A clean ray has only the states `O` and `Z`. -/
theorem Clean.state {i : ι} (h : Clean G T b i) (hc : ColOff G T (Set.range b) c) :
    state G T b c i = .O ∨ state G T b c i = .Z := by
  by_cases s : Sel G b c i
  · refine Or.inr ((state_Z ..).2 ⟨s, fun t' ht' m ne => ?_⟩)
    obtain ⟨t, h1, ht, h2⟩ := h
    obtain ⟨v, hv, a⟩ := s
    rw [(h1 t' ht').1 ⟨m, ne⟩]
    exact ⟨v, h2 v (hc.off v hv) a, hv⟩
  · exact Or.inl ((state_O ..).2 ⟨s, h.shared⟩)

/-- For a clean ray: hit means state `Z`. -/
theorem Clean.hit_iff (hb : Frame G T b) {i : ι} (h : Clean G T b i) (hc : ColOff G T (Set.range b) c) : Hit T b c i ↔ Boundary.state G T b c i = .Z := by
  constructor
  · intro hh
    refine (h.state hc).resolve_left fun e => ?_
    exact ((state_O ..).1 e).1 (sel_of_hit hb (hc.not_mem i) h.shared hh)
  · exact fun e => ((state_Z ..).1 e).2

theorem private_state {i : ι} (h : ¬Shared T b i) : state G T b c i = .F ∨ state G T b c i = .Z := by
  by_cases s : Sel G b c i
  · exact Or.inr ((state_Z ..).2 ⟨s, hit_of_private h⟩)
  · exact Or.inl ((state_F ..).2 ⟨s, h⟩)

theorem blocked3 (x y z : St) : Blocked ![x, y, z] ↔ (x = .D ∨ y = .D ∨ z = .D) ∨
    (x = .O ∧ y = .O ∨ x = .O ∧ z = .O ∨ y = .O ∧ z = .O) ∨ (x = .Z ∧ y = .Z ∧ z = .Z) := by
  simp only [Blocked, Fin.exists_fin_succ, Fin.forall_fin_succ, IsEmpty.exists_iff, IsEmpty.forall_iff]
  cases x <;> cases y <;> cases z <;> simp

/-- The printed table: which rows are blocked, for 0, 1, 2, 3 clean rays (first in the order) and otherwise private rays. -/
theorem table : ∀ x y z : St,
    ((x = .F ∨ x = .Z) → (y = .F ∨ y = .Z) → (z = .F ∨ z = .Z) → (Blocked ![x, y, z] ↔ (x, y, z) = (.Z, .Z, .Z))) ∧
    ((x = .O ∨ x = .Z) → (y = .F ∨ y = .Z) → (z = .F ∨ z = .Z) → (Blocked ![x, y, z] ↔ (x, y, z) = (.Z, .Z, .Z))) ∧
    ((x = .O ∨ x = .Z) → (y = .O ∨ y = .Z) → (z = .F ∨ z = .Z) →
      (Blocked ![x, y, z] ↔ (x, y, z) ∈ [(St.Z, St.Z, St.Z), (.O, .O, .F), (.O, .O, .Z)])) ∧
    ((x = .O ∨ x = .Z) → (y = .O ∨ y = .Z) → (z = .O ∨ z = .Z) →
      (Blocked ![x, y, z] ↔ (x, y, z) ∈ [(St.Z, St.Z, St.Z), (.O, .O, .O), (.O, .O, .Z), (.O, .Z, .O), (.Z, .O, .O)])) := by
  intro x y z
  simp only [blocked3]
  cases x <;> cases y <;> cases z <;> simp

section Three
variable {b : Fin 3 → V}

/-- **Two clean rays, one private ray**: in every colouring of the other rays the two pairs are both hit or both missed;
if both are hit, then a neighbour of the private ray has value 1. -/
theorem two_clean (hb : Frame G T b) (hu : Uncol G T) (h0 : Clean G T b 0) (h1 : Clean G T b 1) (h2 : ¬Shared T b 2)
    (hc : ColOff G T (Set.range b) c) : (Hit T b c 0 ↔ Hit T b c 1) ∧ (Hit T b c 0 → Sel G b c 2) := by
  have bl := (uncol_iff hb).1 hu _ ⟨c, hc, rfl⟩
  rw [h0.hit_iff hb hc, h1.hit_iff hb hc]
  have e : state G T b c = ![state G T b c 0, state G T b c 1, state G T b c 2] := by ext i; fin_cases i <;> rfl
  have s2 : state G T b c 2 = .Z → Sel G b c 2 := fun h => ((state_Z ..).1 h).1
  rw [e, ((table _ _ _).2.2.1 (h0.state hc) (h1.state hc) (private_state h2))] at bl
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at bl
  rcases bl with ⟨a, b, c⟩ | ⟨a, b, -⟩ | ⟨a, b, -⟩
  · exact ⟨by rw [a, b], fun _ => s2 c⟩
  all_goals simp [a, b]

/-- **Three clean rays**: all three pairs are hit, or at most one; if the requirement on `b` is redundant, no two pairs are
ever hit together. -/
theorem three_clean (hb : Frame G T b) (hu : Uncol G T) (h : ∀ i, Clean G T b i) (hc : ColOff G T (Set.range b) c) :
    ((∀ i, Hit T b c i) ∨ ∀ i j, Hit T b c i → Hit T b c j → i = j) ∧
    (¬Essential G T b → ∀ i j, Hit T b c i → Hit T b c j → i = j) := by
  have bl := (uncol_iff hb).1 hu _ ⟨c, hc, rfl⟩
  have st := fun i => (h i).state hc
  have one : (∀ i, Hit T b c i) ∨ ∀ i j, Hit T b c i → Hit T b c j → i = j := by
    simp only [fun i => (h i).hit_iff hb hc]
    rcases bl with ⟨i, hi⟩ | ⟨i, j, ij, hi, hj⟩ | hZ
    · have := st i; rw [hi] at this; simp at this
    · refine Or.inr fun k l hk hl => ?_
      have : k ≠ i := by rintro rfl; rw [hi] at hk; cases hk
      have : k ≠ j := by rintro rfl; rw [hj] at hk; cases hk
      have : l ≠ i := by rintro rfl; rw [hi] at hl; cases hl
      have : l ≠ j := by rintro rfl; rw [hj] at hl; cases hl
      omega
    · exact Or.inl hZ
  refine ⟨one, fun ne => one.resolve_left fun hh => ne ?_⟩
  exact (essential_iff hu).2 ⟨c, hc, funext fun i => (all_Z hu hc hh i).symm⟩

/-- **One shared ray, two private rays**: the plane of the shared ray is hit in every colouring (first remark of section 3;
clean is not needed). -/
theorem one_shared (hu : Uncol G T) (h1 : ¬Shared T b 1) (h2 : ¬Shared T b 2)
    (hc : ColOff G T (Set.range b) c) : Sel G b c 0 := by
  by_contra s
  exact hu _ (insert_col hc s fun j hj => by
    fin_cases j
    · exact absurd rfl hj
    · exact hit_of_private h1
    · exact hit_of_private h2)

end Three

/-! ### Rays of Euclidean 3-space -/

open scoped InnerProductSpace
open TriangleRules CosineField

section Rays
variable {x : V → E} {b : Fin 3 → V}

theorem zero_coord {a : V} {i : Fin 3} (h : ⟪x (b i), x a⟫_ℝ = 0) : coord (x ∘ b) (x a) i = 0 := by
  rw [coord, Function.comp, real_inner_comm, h, zero_div]

/-- A ray with two zero coordinates is on the third axis. -/
theorem on_axis (np : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (ax : IsAxes (x ∘ b)) {a : V} {i j : Fin 3} (hij : i ≠ j)
    (hi : ⟪x (b i), x a⟫_ℝ = 0) (hj : ⟪x (b j), x a⟫_ℝ = 0) : a ∈ Set.range b := by
  obtain ⟨k, h1, h2, h3⟩ := fin3_third i j hij
  obtain ⟨r, hr⟩ := ax.eq_smul (p := x a) (l := k) fun n hn => by
    by_cases e : n = i
    · exact e ▸ zero_coord hi
    · by_cases e' : n = j
      · exact e' ▸ zero_coord hj
      · exact absurd (h3 n e e') hn
  by_contra h
  exact np (b k) a (fun e => h ⟨k, e⟩) r hr

/-- **The hypotheses of the criterion hold for rays in 3-space**: `T` any set of bases of `x`, one of them `b`. -/
theorem frame_of_rays (np : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (hT : ∀ t ∈ T, ∃ b' : Fin 3 → V, t = Set.range b' ∧ IsAxes (x ∘ b'))
    (hb : Set.range b ∈ T) (ax : IsAxes (x ∘ b)) : Frame (orthGraph x) T b where
  inj := by
    intro i j h
    by_contra n
    have := ax.orth i j n
    simp only [Function.comp, h] at this
    exact ax.ne_zero j (inner_self_eq_zero.1 this)
  mem := hb
  clique := by
    rintro t ht _ hv _ hw ne
    obtain ⟨b', rfl, ax'⟩ := hT t ht
    obtain ⟨i, rfl⟩ := hv
    obtain ⟨j, rfl⟩ := hw
    exact ⟨ne, ax'.orth i j fun e => ne (congrArg b' e)⟩
  single := by
    rintro t ht i j ij hi hj
    obtain ⟨b', rfl, ax'⟩ := hT t ht
    obtain ⟨m, hm⟩ := hi
    obtain ⟨n, hn⟩ := hj
    have sub : ∀ l, b' l ∈ Set.range b := fun l => by
      by_cases e : l = m
      · exact ⟨i, by rw [e, hm]⟩
      by_cases e' : l = n
      · exact ⟨j, by rw [e', hn]⟩
      · exact on_axis np ax ij (hm ▸ ax'.orth m l (Ne.symm e)) (hn ▸ ax'.orth n l (Ne.symm e'))
    choose σ hσ using sub
    have inj : Function.Injective σ := by
      intro k l h
      by_contra n
      have := ax'.orth k l n
      simp only [Function.comp, ← hσ, h] at this
      exact ax'.ne_zero l (by simpa [← hσ] using inner_self_eq_zero.1 this)
    have sur := Finite.surjective_of_injective inj
    ext v
    constructor
    · rintro ⟨l, rfl⟩; exact ⟨_, hσ l⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨l, rfl⟩ := sur k
      exact ⟨l, (hσ l).symm⟩

/-- **The three neighbourhoods are disjoint and no right angle joins two of them.** -/
theorem planes (np : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (ax : IsAxes (x ∘ b)) {v w : V} (hv : v ∉ Set.range b)
    (hw : w ∉ Set.range b) {i j : Fin 3} (ij : i ≠ j) (h1 : ⟪x (b i), x v⟫_ℝ = 0) (h2 : ⟪x (b j), x w⟫_ℝ = 0) :
    v ≠ w ∧ ⟪x v, x w⟫_ℝ ≠ 0 := by
  refine ⟨by rintro rfl; exact hv (on_axis np ax ij h1 h2), ?_⟩
  obtain ⟨k, hik, hjk, h3⟩ := fin3_third i j ij
  have nz : ∀ {a : V} {l : Fin 3}, a ∉ Set.range b → l ≠ k → ⟪x (b l), x a⟫_ℝ = 0 → coord (x ∘ b) (x a) k ≠ 0 := by
    intro a l ha lk hl h
    refine ha (on_axis np ax lk hl ?_)
    rw [coord, div_eq_zero_iff] at h
    rw [real_inner_comm]
    exact h.resolve_right (norm_ne_zero_iff.2 (ax.ne_zero k))
  rw [ax.inner, Finset.sum_eq_single k]
  · exact mul_ne_zero (nz hv hik h1) (nz hw hjk h2)
  · intro m _ hm
    by_cases e : m = i
    · rw [e, zero_coord h1, zero_mul]
    · rw [show m = j by by_contra e'; exact hm (h3 m e e'), zero_coord h2, mul_zero]
  · simp

end Rays

end Boundary
