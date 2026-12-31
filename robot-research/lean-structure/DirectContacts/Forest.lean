import DirectContacts.Estimate

/-! # Section 2: direct contacts cannot close up -/

open scoped InnerProductSpace
open TriangleRules hiding cross
open BowTies hiding cross
open FrameRings SixPaths PathsGenerate

namespace DirectContacts

variable {V : Type} {f : Fin 3 → E} {x : V → E}

open Classical in
/-- The octant that a base misses. -/
noncomputable def missing (f : Fin 3 → E) (x : V → E) (t : Finset V) : Fin 4 := if h : ∃ m, ∀ v ∈ t, octant f (x v) ≠ m then h.choose else 0

/-- The number `d_r(F)` of the ray `u` of the base `t`. -/
noncomputable def val (f : Fin 3 → E) (x : V → E) (t : Finset V) (u : V) : ℝ := d f (missing f x t) (x u)

theorem slot_comm : ∀ a b : Fin 4, slot a b = slot b a := by decide

theorem four_labels : ∀ a b c m m' : Fin 4, a ≠ b → a ≠ c → b ≠ c → a ≠ m → b ≠ m → c ≠ m → a ≠ m' → b ≠ m' → c ≠ m' → m = m' := by decide

section
variable (hf : IsAxes f) (h0 : ∀ v, Off f (x v))
include hf h0

theorem ne_of_right {u w : V} (o : (orthGraph x).Adj u w) : octant f (x u) ≠ octant f (x w) := octant_ne hf (h0 u) (h0 w) o.2

/-- A base misses only one octant. -/
theorem missing_unique {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {m m' : Fin 4} (h : ∀ v ∈ t, octant f (x v) ≠ m) (h' : ∀ v ∈ t, octant f (x v) ≠ m') :
    m = m' := by
  classical
  obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  exact four_labels _ _ _ _ _ (ne_of_right hf h0 h1) (ne_of_right hf h0 h2) (ne_of_right hf h0 h3) (h a (by simp)) (h b (by simp)) (h c (by simp))
    (h' a (by simp)) (h' b (by simp)) (h' c (by simp))

theorem missing_eq {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {m : Fin 4} (h : ∀ v ∈ t, octant f (x v) ≠ m) : missing f x t = m := by
  have ex : ∃ m, ∀ v ∈ t, octant f (x v) ≠ m := ⟨m, h⟩
  rw [missing, dite_eq_left ex]
  exact missing_unique hf h0 ht ex.choose_spec h

theorem two_val {t : Finset V} (ht : (orthGraph x).IsNClique 3 t) {m : Fin 4} (h : ∀ v ∈ t, octant f (x v) ≠ m) {u w : V} (hu : u ∈ t) (hw : w ∈ t) (ne : u ≠ w) :
    val f x t u + val f x t w < -1 / 2 := by
  obtain ⟨z, hz, z1, z2⟩ := exists_third ht.card_eq.ge u w
  unfold val
  rw [missing_eq hf h0 ht h]
  exact two_slots hf (h0 u) (h0 w) (h0 z) (ht.isClique hu hw ne).2 (ht.isClique hu hz z1.symm).2 (ht.isClique hw hz z2.symm).2 (h u hu) (h w hw) (h z hz)

theorem Direct.one_le_val {t t' : Finset V} {u w : V} (h : Direct f x t u t' w) : 1 ≤ val f x t u + val f x t' w := by
  have := one_le hf (h0 u) (h0 w) h.right
  unfold val d
  rw [missing_eq hf h0 h.base h.miss, missing_eq hf h0 h.base' h.miss', slot_comm (octant f (x w))]
  exact this

end

theorem Direct.symm {t t' : Finset V} {u w : V} (h : Direct f x t u t' w) : Direct f x t' w t u :=
  ⟨h.base', h.base, h.mem', h.mem, by rw [real_inner_comm]; exact h.right, h.miss', h.miss⟩

open Classical in
/-- The largest of the numbers of a base. -/
noncomputable def top (f : Fin 3 → E) (x : V → E) (t : Finset V) : ℝ := if h : t.Nonempty then t.sup' h (val f x t) else 0

theorem le_top {t : Finset V} {u : V} (hu : u ∈ t) : val f x t u ≤ top f x t := by
  rw [top, dite_eq_left ⟨u, hu⟩]; exact Finset.le_sup' _ hu

theorem exists_top {t : Finset V} (h : t.Nonempty) : ∃ u ∈ t, val f x t u = top f x t := by
  rw [top, dite_eq_left h]
  obtain ⟨u, hu, e⟩ := Finset.exists_mem_eq_sup' h (val f x t)
  exact ⟨u, hu, e.symm⟩

section
variable (hf : IsAxes f) (h0 : ∀ v, Off f (x v))
include hf h0

/-- **Contacts to a base with a smaller or equal maximum use the maximising slot.** -/
theorem Direct.strict {t t' : Finset V} {u w : V} (h : Direct f x t u t' w) (le : top f x t' ≤ top f x t) :
    val f x t u = top f x t ∧ 1 / 2 ≤ top f x t ∧ ∀ u' ∈ t, u' ≠ u → val f x t u' < val f x t u := by
  have c := h.one_le_val hf h0
  have c' := le_top (f := f) (x := x) h.mem'
  obtain ⟨u0, hu0, e⟩ := exists_top (f := f) (x := x) (t := t) ⟨u, h.mem⟩
  have e0 : u0 = u := by
    by_contra ne
    have := two_val hf h0 h.base h.miss hu0 h.mem ne
    linarith
  subst e0
  refine ⟨e, by linarith, fun u' hu' ne => ?_⟩
  have := two_val hf h0 h.base h.miss hu' h.mem ne
  linarith

/-- **No finite family without an end**: a nonempty finite family of direct contacts in which every contact can be continued at its first base by a contact at
another ray of this base, and in which the second base of each contact is the first base of some contact, does not exist. -/
theorem no_core {ι : Type*} [Finite ι] [Nonempty ι] {t t' : ι → Finset V} {u w : ι → V} (h : ∀ i, Direct f x (t i) (u i) (t' i) (w i))
    (h1 : ∀ i, ∃ j, t j = t i ∧ u j ≠ u i) (h2 : ∀ i, ∃ j, t j = t' i) : False := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => top f x (t i)
  have big : ∀ j, t j = t i → ∀ v ∈ t i, v ≠ u j → val f x (t i) v < val f x (t i) (u j) := fun j e => by
    obtain ⟨m, hm⟩ := h2 j
    have := ((h j).strict hf h0 (by rw [e, ← hm]; exact hi m)).2.2
    rwa [e] at this
  obtain ⟨j, e, ne⟩ := h1 i
  exact lt_asymm (big i rfl (u j) (e ▸ (h j).mem) ne) (big j e (u i) (h i).mem ne.symm)

/-- **The number of direct contacts**: a family of direct contacts for different pairs of octants needs more bases than it has members. -/
theorem card_direct {ι : Type*} [Fintype ι] {S : Finset (Finset V)} (hS : S.Nonempty) {t t' : ι → Finset V} {u w : ι → V}
    (h : ∀ i, Direct f x (t i) (u i) (t' i) (w i))
    (inj : ∀ i j, s(octant f (x (u i)), octant f (x (w i))) = s(octant f (x (u j)), octant f (x (w j))) → i = j)
    (m : ∀ i, t i ∈ S) (m' : ∀ i, t' i ∈ S) : Fintype.card ι + 1 ≤ S.card := by
  classical
  obtain ⟨t0, h1, h2⟩ := S.exists_min_image (top f x) hS
  -- the later base of each contact, its ray there and the ray at the other end
  have ex : ∀ i, ∃ q : Finset V × V × Finset V × V, Direct f x q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.1 ∈ S ∧ q.1 ≠ t0 ∧ top f x q.2.2.1 ≤ top f x q.1 ∧
      s(octant f (x q.2.1), octant f (x q.2.2.2)) = s(octant f (x (u i)), octant f (x (w i))) := by
    intro i
    have ne : t i ≠ t' i := fun e => (h i).miss' (u i) (e ▸ (h i).mem) rfl
    have A : t i ≠ t0 → top f x (t' i) ≤ top f x (t i) → ∃ q : Finset V × V × Finset V × V, Direct f x q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.1 ∈ S ∧ q.1 ≠ t0 ∧ top f x q.2.2.1 ≤ top f x q.1 ∧
        s(octant f (x q.2.1), octant f (x q.2.2.2)) = s(octant f (x (u i)), octant f (x (w i))) :=
      fun a b => ⟨(t i, u i, t' i, w i), h i, m i, a, b, rfl⟩
    have B : t' i ≠ t0 → top f x (t i) ≤ top f x (t' i) → ∃ q : Finset V × V × Finset V × V, Direct f x q.1 q.2.1 q.2.2.1 q.2.2.2 ∧ q.1 ∈ S ∧ q.1 ≠ t0 ∧ top f x q.2.2.1 ≤ top f x q.1 ∧
        s(octant f (x q.2.1), octant f (x q.2.2.2)) = s(octant f (x (u i)), octant f (x (w i))) :=
      fun a b => ⟨(t' i, w i, t i, u i), (h i).symm, m' i, a, b, Sym2.eq_swap⟩
    by_cases a : t i = t0
    · exact B (fun e => ne (a.trans e.symm)) (a ▸ h2 _ (m' i))
    by_cases b : t' i = t0
    · exact A a (b ▸ h2 _ (m i))
    rcases le_total (top f x (t' i)) (top f x (t i)) with c | c
    · exact A a c
    · exact B b c
  choose q q1 q2 q3 q4 q5 using ex
  have inj' : Function.Injective fun i => (q i).1 := fun i j (e : (q i).1 = (q j).1) => by
    have s1 := ((q1 i).strict hf h0 (q4 i)).2.2
    have s2 := ((q1 j).strict hf h0 (q4 j)).2.2
    have eu : (q i).2.1 = (q j).2.1 := by
      by_contra ne
      have a := s1 _ (e ▸ (q1 j).mem) (Ne.symm ne)
      have b := s2 _ (e ▸ (q1 i).mem) ne
      rw [e] at a
      exact lt_asymm a b
    have ew : octant f (x (q i).2.2.2) = octant f (x (q j).2.2.2) :=
      missing_unique hf h0 (q1 i).base (q1 i).miss (by rw [e]; exact (q1 j).miss)
    exact inj i j (by rw [← q5 i, ← q5 j, eu, ew])
  have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset ι)) (t := S.erase t0) (fun i => (q i).1)
    (fun i _ => Finset.mem_coe.2 (Finset.mem_erase.2 ⟨q3 i, q2 i⟩)) inj'.injOn
  rw [Finset.card_erase_of_mem h1, Finset.card_univ] at this
  have := Finset.card_pos.2 hS
  omega

/-- **No closed sequence of direct contacts** that enters and leaves each base at different rays. -/
theorem no_ring {L : ℕ} (hL : 0 < L) (t : ℕ → Finset V) (u w : ℕ → V) (h : ∀ i < L, Direct f x (t i) (u i) (t (i + 1)) (w (i + 1)))
    (ht : t L = t 0) (h1 : ∀ i < L, 0 < i → w i ≠ u i) (h2 : w L ≠ u 0) : False := by
  -- `(i, false)`: the contact from `t i` on; `(i, true)`: the same one from its other end
  have : Nonempty (Fin L × Bool) := ⟨(⟨0, hL⟩, false)⟩
  refine no_core (ι := Fin L × Bool) hf h0 (t := fun q => if q.2 then t (q.1 + 1) else t q.1) (t' := fun q => if q.2 then t q.1 else t (q.1 + 1))
    (u := fun q => if q.2 then w (q.1 + 1) else u q.1) (w := fun q => if q.2 then u q.1 else w (q.1 + 1)) ?_ ?_ ?_
  · rintro ⟨i, _ | _⟩
    · exact h i i.2
    · exact (h i i.2).symm
  · rintro ⟨⟨i, hi⟩, _ | _⟩
    · rcases Nat.eq_zero_or_pos i with rfl | c
      · exact ⟨(⟨L - 1, by omega⟩, true), by simp [show L - 1 + 1 = L by omega, ht], by simpa [show L - 1 + 1 = L by omega] using h2⟩
      · exact ⟨(⟨i - 1, by omega⟩, true), by simp [show i - 1 + 1 = i by omega], by simpa [show i - 1 + 1 = i by omega] using h1 i hi c⟩
    · by_cases c : i + 1 = L
      · exact ⟨(⟨0, hL⟩, false), by simp [c, ht], by simpa [c] using h2.symm⟩
      · exact ⟨(⟨i + 1, by omega⟩, false), by simp, by simpa using (h1 (i + 1) (by omega) (by omega)).symm⟩
  · rintro ⟨i, _ | _⟩
    · exact ⟨(i, true), by simp⟩
    · exact ⟨(i, false), by simp⟩

end

end DirectContacts
