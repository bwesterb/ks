import TwelveOff29.Graph

/-!
# Numbering a path component, and its middle (087e, section 1)

`exists_numbers`: a component that is no ring can be numbered from an end (by the distance from this end); `exists_middle`: a middle vertex of a longest path exists, and the longest path has at least three vertices.
-/

open Classical

namespace TwelveOff29

variable {B : Type} [Fintype B] {H : SimpleGraph B}

/-- The step back towards `a`. -/
theorem step_back {a b : B} {k : ℕ} (h : H.Reachable b a) (d : H.dist b a = k + 1) : ∃ c, H.Adj b c ∧ H.Reachable c a ∧ H.dist c a = k := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  rw [d] at hw
  cases w with
  | nil => simp at hw
  | cons e q =>
    rename_i c
    rw [SimpleGraph.Walk.length_cons] at hw
    have h1 := SimpleGraph.dist_le q
    have h2 := SimpleGraph.dist_le (SimpleGraph.Walk.cons e q.reachable.exists_walk_length_eq_dist.choose)
    rw [SimpleGraph.Walk.length_cons, q.reachable.exists_walk_length_eq_dist.choose_spec] at h2
    exact ⟨c, e, q.reachable, by omega⟩

/-- **With maximum degree two, a vertex is determined by its distance from an end.** -/
theorem dist_inj (h2 : ∀ b, H.degree b ≤ 2) {a : B} (ha : H.degree a ≤ 1) : ∀ k b c, H.Reachable b a → H.Reachable c a → H.dist b a = k → H.dist c a = k → b = c := by
  have few : ∀ {u : B} {s : Finset B}, (∀ v ∈ s, H.Adj u v) → s.card ≤ H.degree u := fun {u s} hs => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_le_card fun v hv => (H.mem_neighborFinset u v).2 (hs v hv)
  intro k
  induction k with
  | zero =>
    intro b c hb hc db dc
    rw [(hb.dist_eq_zero_iff).1 db, (hc.dist_eq_zero_iff).1 dc]
  | succ k ih =>
    intro b c hb hc db dc
    obtain ⟨u, bu, ru, du⟩ := step_back hb db
    obtain ⟨v, cv, rv, dv⟩ := step_back hc dc
    obtain rfl := ih u v ru rv du dv
    by_contra n
    cases k with
    | zero =>
      obtain rfl := (ru.dist_eq_zero_iff).1 du
      have := few (u := u) (s := {b, c}) (by simp [bu.symm, cv.symm])
      rw [Finset.card_pair n] at this; omega
    | succ k =>
      obtain ⟨w, uw, rw', dw⟩ := step_back ru du
      have wb : w ≠ b := by rintro rfl; omega
      have wc : w ≠ c := by rintro rfl; omega
      have := few (u := u) (s := {w, b, c}) (by simp [bu.symm, cv.symm, uw])
      rw [Finset.card_eq_three.2 ⟨w, b, c, wb, wc, n, rfl⟩] at this
      have := h2 u; omega

/-- **A component that is no ring is a path**: it can be numbered. -/
theorem exists_numbers (h2 : ∀ b, H.degree b ≤ 2) {C : H.ConnectedComponent} (hC : ¬Closed H C) : ∃ f : Fin (size H C) → B, Numbers H _ f ∧ ∀ b, H.connectedComponentMk b = C ↔ ∃ i, f i = b := by
  unfold Closed at hC
  push Not at hC
  obtain ⟨a, aC, a2⟩ := hC
  have ha : H.degree a ≤ 1 := by have := h2 a; omega
  have re : ∀ b, H.connectedComponentMk b = C ↔ H.Reachable b a := fun b => by rw [← aC]; exact SimpleGraph.ConnectedComponent.eq
  let S := Finset.univ.filter fun b => H.connectedComponentMk b = C
  have mS : ∀ b, b ∈ S ↔ H.Reachable b a := fun b => by rw [← re b]; exact mem_comp
  let D := S.image fun b => H.dist b a
  have cD : D.card = size H C := Finset.card_image_of_injOn fun b hb c hc e => dist_inj h2 ha _ b c ((mS b).1 hb) ((mS c).1 hc) e rfl
  have down : ∀ k m, m + k ∈ D → m ∈ D := by
    intro k
    induction k with
    | zero => intro m h; exact h
    | succ k ih =>
      intro m h
      obtain ⟨b, hb, e⟩ := Finset.mem_image.1 h
      obtain ⟨c, -, rc, dc⟩ := step_back (k := m + k) ((mS b).1 hb) e
      exact ih m (Finset.mem_image.2 ⟨c, (mS c).2 rc, dc⟩)
  have eD : D = Finset.range (size H C) := by
    refine Finset.eq_of_subset_of_card_le (fun m hm => ?_) (by rw [cD, Finset.card_range])
    have : Finset.range (m + 1) ⊆ D := fun j hj => by
      have := Finset.mem_range.1 hj
      exact down (m - j) j (by rw [show j + (m - j) = m by omega]; exact hm)
    have := Finset.card_le_card this
    rw [Finset.card_range, cD] at this
    exact Finset.mem_range.2 (by omega)
  have ex : ∀ i : Fin (size H C), ∃ b, H.Reachable b a ∧ H.dist b a = i.1 := fun i => by
    have : i.1 ∈ D := by rw [eD]; exact Finset.mem_range.2 i.2
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 this
    exact ⟨b, (mS b).1 hb, e⟩
  choose f rf df using ex
  have sur : ∀ b, H.Reachable b a → ∃ i, f i = b := fun b hb => by
    have : H.dist b a ∈ D := Finset.mem_image.2 ⟨b, (mS b).2 hb, rfl⟩
    rw [eD, Finset.mem_range] at this
    exact ⟨⟨_, this⟩, dist_inj h2 ha _ _ _ (rf _) hb (df _) rfl⟩
  have inj : Function.Injective f := fun i j e => Fin.ext (by rw [← df i, ← df j, e])
  have le : ∀ {b c}, H.Adj b c → H.Reachable c a → H.dist b a ≤ H.dist c a + 1 := fun {b c} h r => by
    obtain ⟨w, hw⟩ := r.exists_walk_length_eq_dist
    rw [← hw]; exact SimpleGraph.dist_le (SimpleGraph.Walk.cons h w)
  have back : ∀ i j : Fin (size H C), i.1 + 1 = j.1 → H.Adj (f j) (f i) := fun i j e => by
    obtain ⟨c, h, rc, dc⟩ := step_back (k := i.1) (rf j) (by rw [df, e])
    rw [dist_inj h2 ha _ _ _ (rf i) rc (df i) dc]; exact h
  refine ⟨f, ⟨inj, fun i j => ⟨fun h => ?_, fun h => ?_⟩, fun i b h => sur b (h.symm.reachable.trans (rf i))⟩, fun b => (re b).trans ⟨sur b, ?_⟩⟩
  · have h1 := le h (rf j); have h2 := le h.symm (rf i)
    rw [df, df] at h1 h2
    have : i.1 ≠ j.1 := fun k => h.ne (congrArg f (Fin.ext k))
    omega
  · rcases h with h | h
    exacts [(back i j h).symm, back j i h]
  · rintro ⟨i, rfl⟩; exact rf i

theorem mem_rings {C : H.ConnectedComponent} (h : Closed H C) : size H C ∈ rings H := Multiset.mem_map.2 ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩
theorem mem_paths {C : H.ConnectedComponent} (h : ¬Closed H C) : size H C ∈ paths H := Multiset.mem_map.2 ⟨C, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem no_closed {P : Multiset ℕ} (h : Pattern H 0 P) (C : H.ConnectedComponent) : ¬Closed H C := fun hC => by
  have := mem_rings hC
  rw [h.rings] at this; exact absurd this (Multiset.notMem_zero _)

theorem size_mem {P : Multiset ℕ} (h : Pattern H 0 P) (C : H.ConnectedComponent) : size H C ∈ P := by rw [← h.paths]; exact mem_paths (no_closed h C)

/-- If there is no ring, a longest path can be numbered, and a middle vertex exists. -/
theorem exists_middle {P : Multiset ℕ} (h : Pattern H 0 P) (ne : Nonempty B) : ∃ F, Middle H F := by
  obtain ⟨b⟩ := ne
  have : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk b⟩
  obtain ⟨C, hC⟩ := Finite.exists_max (size H)
  obtain ⟨f, hf, -⟩ := exists_numbers h.two (no_closed h C)
  have := size_pos C
  exact ⟨_, _, f, by omega, ⟨hf, hC⟩, rfl⟩

/-- With twelve vertices and five components a longest path has at least three vertices. -/
theorem three_le {P : Multiset ℕ} (h : Pattern H 0 P) (h12 : Fintype.card B = 12) (h5 : Multiset.card P = 5) {n : ℕ} (most : ∀ C, size H C ≤ n) : 3 ≤ n := by
  have s := (counts h.two).1
  rw [h.rings, h.paths, Multiset.sum_zero, h12] at s
  have := Multiset.sum_le_card_nsmul P n fun m hm => by
    rw [← h.paths] at hm
    obtain ⟨C, -, rfl⟩ := Multiset.mem_map.1 hm
    exact most C
  rw [h5, smul_eq_mul] at this
  omega

/-- A vertex with two neighbours or more on a ring or in the middle of a path. -/
theorem Numbers.degree_middle (h2 : ∀ b, H.degree b ≤ 2) {n : ℕ} {f : Fin n → B} (N : Numbers H n f) {i : ℕ} (h0 : i - 1 < n) (h1 : i < n) (h3 : i + 1 < n) (i1 : 1 ≤ i) : H.degree (f ⟨i, h1⟩) = 2 := by
  refine le_antisymm (h2 _) ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair (show f ⟨i - 1, h0⟩ ≠ f ⟨i + 1, h3⟩ from fun e => by have k : i - 1 = i + 1 := congrArg Fin.val (N.inj e); omega)]
  refine Finset.card_le_card fun u hu => (H.mem_neighborFinset _ _).2 ?_
  rcases Finset.mem_insert.1 hu with rfl | hu
  · exact (N.adj _ _).2 (Or.inr (by simp; omega))
  · rw [Finset.mem_singleton.1 hu]; exact (N.adj _ _).2 (Or.inl rfl)

end TwelveOff29
