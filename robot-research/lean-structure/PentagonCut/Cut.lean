import PentagonCut.Rows
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The two sides of a cut (055, sections 1 and 2)

`exists_cut`: if deleting the pentagon leaves a graph that is not connected, there is a cut.  `disjoint_rows`: no row extends to both sides.
`avoids`: on each side some base avoids a given vertex of the pentagon (this uses that every ray has three neighbours).
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting

namespace PentagonCut

variable {V : Type} [Fintype V] {x : V → E} {c : Fin 5 → V} {A B : Set V}

theorem mem_bases {t : Finset V} : t ∈ bases x ↔ IsBase x t := by classical simp [bases]

theorem mem_side {t : Finset V} : t ∈ side x c A ↔ IsBase x t ∧ ∀ a ∈ t, a ∈ A ∨ ∃ i, a = c i := by
  classical simp [side, mem_bases]

theorem side_base : ∀ t ∈ side x c A, IsBase x t := fun _ ht => (mem_side.1 ht).1

omit [Fintype V] in
/-- No base inside the pentagon. -/
theorem outside (hx : IsRays x) (hc : IsPentagon x c) {t : Finset V} (ht : IsBase x t) : ∃ a ∈ t, ∀ i, a ≠ c i := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨p, q, r, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 ht
  obtain ⟨i, rfl⟩ := hcon p (by simp)
  obtain ⟨j, rfl⟩ := hcon q (by simp)
  obtain ⟨k, rfl⟩ := hcon r (by simp)
  have ad : ∀ i j, (orthGraph x).Adj (c i) (c j) → j = i + 1 ∨ j = i + 4 := fun i j h => by
    rcases five i j with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl h.1
    · exact Or.inl rfl
    · exact absurd h.2 (hc.chord hx i)
    · exact absurd h.2 (hc.chord' hx i)
    · exact Or.inr rfl
  have d : ∀ i j k : Fin 5, (j = i + 1 ∨ j = i + 4) → (k = i + 1 ∨ k = i + 4) → (k = j + 1 ∨ k = j + 4) → False := by decide
  exact d i j k (ad _ _ h1) (ad _ _ h2) (ad _ _ h3)

omit [Fintype V] in
theorem IsCut.symm (h : IsCut x c A B) : IsCut x c B A where
  left := h.right
  right := h.left
  cover v := by rcases h.cover v with h | h | h <;> tauto
  off_left v hv := ⟨fun ha => (h.off_left v ha).1 hv, h.off_right v hv⟩
  off_right v hv := (h.off_left v hv).2
  cross a ha b hb := by rw [real_inner_comm]; exact h.cross b hb a ha

/-- Every base lies in exactly one side. -/
theorem IsCut.side_or (h : IsCut x c A B) (hx : IsRays x) (hc : IsPentagon x c) {t : Finset V} (ht : IsBase x t) :
    (t ∈ side x c A ∧ t ∉ side x c B) ∨ (t ∈ side x c B ∧ t ∉ side x c A) := by
  obtain ⟨a, ha, hac⟩ := outside hx hc ht
  have key : ∀ {A B : Set V}, IsCut x c A B → a ∈ A → t ∈ side x c A ∧ t ∉ side x c B := fun h haA => by
    refine ⟨mem_side.2 ⟨ht, fun b hb => ?_⟩, fun hB => ?_⟩
    · rcases h.cover b with hbA | hbB | hb'
      · exact Or.inl hbA
      · by_cases hab : a = b
        · subst hab; exact absurd hbB (h.off_left _ haA).1
        · exact absurd (ht.isClique ha hb hab).2 (h.cross a haA b hbB)
      · exact Or.inr hb'
    · rcases (mem_side.1 hB).2 a ha with h' | ⟨i, h'⟩
      · exact (h.off_left a haA).1 h'
      · exact hac i h'
  rcases h.cover a with haA | haB | ⟨i, hi⟩
  · exact Or.inl (key h haA)
  · exact Or.inr (key h.symm haB)
  · exact absurd hi (hac i)

open Classical in
/-- The two sides share out the bases that contain `v`; the same for all bases. -/
theorem IsCut.count (h : IsCut x c A B) (hx : IsRays x) (hc : IsPentagon x c) (p : Finset V → Prop) :
    {t ∈ side x c A | p t}.card + {t ∈ side x c B | p t}.card = {t ∈ bases x | p t}.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_union, Finset.mem_filter, mem_bases]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨side_base t h1, h2⟩
      · exact ⟨side_base t h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases h.side_or hx hc h1 with h3 | h3
      · exact Or.inl ⟨h3.1, h2⟩
      · exact Or.inr ⟨h3.1, h2⟩
  · rw [Finset.disjoint_left]
    intro t h1 h2
    rw [Finset.mem_filter] at h1 h2
    rcases h.side_or hx hc (side_base t h1.1) with h3 | h3
    · exact h3.2 h2.1
    · exact h3.2 h1.1

theorem IsCut.count_bases (h : IsCut x c A B) (hx : IsRays x) (hc : IsPentagon x c) : (side x c A).card + (side x c B).card = (bases x).card := by
  classical simpa using h.count hx hc fun _ => True

open Classical in
theorem IsCut.count_mult (h : IsCut x c A B) (hx : IsRays x) (hc : IsPentagon x c) (v : V) :
    mult (side x c A) v + mult (side x c B) v = mult (bases x) v := by
  unfold mult; convert h.count hx hc fun t => v ∈ t

open Classical in
/-- **No row extends to both sides**: two such colourings could be joined. -/
theorem disjoint_rows (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c) {S : Finset (Fin 5)}
    (h1 : Row x c (side x c A) S) (h2 : Row x c (side x c B) S) : False := by
  obtain ⟨s, s1, s2, s3⟩ := h1
  obtain ⟨r, r1, r2, r3⟩ := h2
  let u : Set V := {v | v ∈ s ∧ (v ∈ A ∨ ∃ i, v = c i) ∨ v ∈ r ∧ (v ∈ B ∨ ∃ i, v = c i)}
  have cs : ∀ i, c i ∈ s ↔ c i ∈ r := fun i => by rw [s3, r3]
  have hu : ∀ a ∈ u, ∀ b ∈ u, ¬(orthGraph x).Adj a b := by
    have mix : ∀ a b, a ∈ s → (a ∈ A ∨ ∃ i, a = c i) → b ∈ r → (b ∈ B ∨ ∃ i, b = c i) → ¬(orthGraph x).Adj a b := by
      rintro a b ha (haA | ⟨i, rfl⟩) hb (hbB | ⟨j, rfl⟩) hab
      · exact h.cross a haA b hbB hab.2
      · exact s1 a ha _ ((cs j).2 hb) hab.1 hab.2
      · exact r1 _ ((cs i).1 ha) _ hb hab.1 hab.2
      · exact r1 _ ((cs i).1 ha) _ hb hab.1 hab.2
    rintro a (⟨ha, ha'⟩ | ⟨ha, ha'⟩) b (⟨hb, hb'⟩ | ⟨hb, hb'⟩) hab
    · exact s1 a ha b hb hab.1 hab.2
    · exact mix a b ha ha' hb hb' hab
    · exact mix b a hb hb' ha ha' hab.symm
    · exact r1 a ha b hb hab.1 hab.2
  obtain ⟨t, ht, hn⟩ := hK.crit.uncol u hu
  have ht' : IsBase x t := SimpleGraph.mem_cliqueFinset_iff.1 ht
  rcases h.side_or hK.rays hc ht' with ⟨h3, -⟩ | ⟨h3, -⟩
  · obtain ⟨a, ha, has⟩ := s2 t h3
    exact hn a ha (Or.inl ⟨has, (mem_side.1 h3).2 a ha⟩)
  · obtain ⟨a, ha, has⟩ := r2 t h3
    exact hn a ha (Or.inr ⟨has, (mem_side.1 h3).2 a ha⟩)

/-- A ray of `A` lies in a base of the side `A` and has a third neighbour, which is in `A` or on the pentagon. -/
theorem IsCut.degree (hK : RayCritical x) (h : IsCut x c A B) {a : V} (ha : a ∈ A) {t : Finset V}
    (ht : t ∈ side x c A) (hat : a ∈ t) : ∃ d, d ∉ t ∧ ⟪x a, x d⟫_ℝ = 0 ∧ (d ∈ A ∨ ∃ i, d = c i) := by
  classical
  obtain ⟨p, q, h1, h2, h3, rfl⟩ := tri_mem (side_base t ht) hat
  obtain ⟨d, hd, d1, d2⟩ := hK.crit.third h1 h2 h3
  refine ⟨d, by simp [d1, d2, hd.1.symm], hd.2, ?_⟩
  rcases h.cover d with h' | h' | h'
  · exact Or.inl h'
  · exact absurd hd.2 (h.cross a ha d h')
  · exact Or.inr h'

theorem IsCut.in_base (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c) {a : V} (ha : a ∈ A) : ∃ t ∈ side x c A, a ∈ t := by
  classical
  obtain ⟨p, q, h1, h2, h3⟩ := hK.crit.in_triangle a
  have ht : IsBase x {a, p, q} := SimpleGraph.is3Clique_iff.2 ⟨a, p, q, h1, h2, h3, rfl⟩
  rcases h.side_or hK.rays hc ht with h' | h'
  · exact ⟨_, h'.1, by simp⟩
  · rcases (mem_side.1 h'.1).2 a (by simp) with h4 | ⟨i, h4⟩
    · exact absurd h4 (h.off_left a ha).1
    · exact absurd h4 ((h.off_left a ha).2 i)

omit [Fintype V] in
/-- A ray outside a base is not at a right angle to two rays of it. -/
theorem no_second (hx : IsRays x) {t : Finset V} (ht : IsBase x t) {s a b : V} (hs : s ∉ t) (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b)
    (h1 : ⟪x s, x a⟫_ℝ = 0) (h2 : ⟪x s, x b⟫_ℝ = 0) : False := hab (SevenApart.separate hx ht hs ha hb h1 h2)

omit [Fintype V] in
/-- A ray `a` off the pentagon that has two neighbours on it: they are consecutive. -/
theorem two_contacts (hx : IsRays x) (hc : IsPentagon x c) {a : V} (ha : ∀ i, a ≠ c i) {i j : Fin 5} (hij : i ≠ j)
    (h1 : ⟪x a, x (c i)⟫_ℝ = 0) (h2 : ⟪x a, x (c j)⟫_ℝ = 0) : j = i + 1 ∨ i = j + 1 := by
  have key : ∀ i, ⟪x a, x (c i)⟫_ℝ = 0 → ⟪x a, x (c (i + 2))⟫_ℝ = 0 → False := fun i h1 h2 => by
    have d : ∀ i : Fin 5, i ≠ i + 1 ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 2 := by decide
    obtain ⟨d1, d2, d3⟩ := d i
    have o := hc.orth (i + 1)
    rw [i11] at o
    exact SevenApart.noSquare hx a (c i) (c (i + 1)) (c (i + 2)) (ha _) (hc.ne d3) ⟨ha _, h1⟩ ⟨hc.ne d1, hc.orth i⟩ ⟨hc.ne d2, o⟩
      ⟨(ha _).symm, by rwa [real_inner_comm]⟩
  rcases five i j with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hij
  · exact Or.inl rfl
  · exact (key i h1 h2).elim
  · exact (key (i + 3) h2 (by rwa [i32])).elim
  · exact Or.inr (i41 i).symm

/-- **On each side at least one base avoids a given vertex of the pentagon.** -/
theorem IsCut.avoids (hK : RayCritical x) (h : IsCut x c A B) (hc : IsPentagon x c) (i : Fin 5) :
    mult (side x c A) (c i) < (side x c A).card := by
  classical
  by_contra hcon
  have all : ∀ t ∈ side x c A, c i ∈ t := by
    have e := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun t => c i ∈ t) (side x c A)) (not_lt.1 hcon)
    intro t ht
    rw [← e] at ht
    exact (Finset.mem_filter.1 ht).2
  obtain ⟨a, ha⟩ := h.left
  obtain ⟨t, ht, hat⟩ := h.in_base hK hc ha
  obtain ⟨d, hdt, had, hd⟩ := h.degree hK ha ht hat
  have hit := all t ht
  have hai : a ≠ c i := (h.off_left a ha).2 i
  have oai := ((side_base t ht).isClique hat hit hai).2
  -- `d` is not a neighbour of `c i`
  have far : ⟪x d, x (c i)⟫_ℝ ≠ 0 := fun h' => no_second hK.rays (side_base t ht) hdt hat hit hai (by rwa [real_inner_comm]) h'
  rcases hd with hd | ⟨j, rfl⟩
  · obtain ⟨t', ht', hdt'⟩ := h.in_base hK hc hd
    exact far ((side_base t' ht').isClique hdt' (all t' ht') ((h.off_left d hd).2 i)).2
  · have hij : i ≠ j := fun e => hdt (e ▸ hit)
    rcases two_contacts hK.rays hc (h.off_left a ha).2 hij oai had with rfl | rfl
    · exact far (by rw [real_inner_comm]; exact hc.orth i)
    · exact far (hc.orth j)

open Classical in
/-- If the graph without the pentagon is not connected there is a cut. -/
theorem exists_cut (hK : RayCritical x) (hc : IsPentagon x c) (h : ¬(rest x c).Connected) : ∃ A B, IsCut x c A B := by
  have ne : Nonempty {v // ∀ i, v ≠ c i} := by
    obtain ⟨t, ht, -⟩ := hK.crit.uncol ∅ (by simp)
    obtain ⟨a, -, ha⟩ := outside hK.rays hc (SimpleGraph.mem_cliqueFinset_iff.1 ht)
    exact ⟨a, ha⟩
  have hp : ¬(rest x c).Preconnected := fun hp => h ⟨hp⟩
  unfold SimpleGraph.Preconnected at hp
  push Not at hp
  obtain ⟨u, v, huv⟩ := hp
  refine ⟨{w | ∃ h : ∀ i, w ≠ c i, (rest x c).Reachable u ⟨w, h⟩}, {w | ∃ h : ∀ i, w ≠ c i, ¬(rest x c).Reachable u ⟨w, h⟩},
    ⟨u.1, u.2, SimpleGraph.Reachable.refl _⟩, ⟨v.1, v.2, huv⟩, fun w => ?_, ?_, ?_, ?_⟩
  · by_cases hw : ∃ i, w = c i
    · exact Or.inr (Or.inr hw)
    · push Not at hw
      by_cases hr : (rest x c).Reachable u ⟨w, hw⟩
      · exact Or.inl ⟨hw, hr⟩
      · exact Or.inr (Or.inl ⟨hw, hr⟩)
  · rintro w ⟨hw, hr⟩
    exact ⟨fun ⟨_, h⟩ => h hr, hw⟩
  · rintro w ⟨hw, -⟩; exact hw
  · rintro a ⟨ha, hra⟩ b ⟨hb, hrb⟩ hab
    refine hrb (hra.trans (SimpleGraph.Adj.reachable ?_))
    exact ⟨fun e => hrb (by subst e; exact hra), hab⟩

omit [Fintype V] in
/-- A cut separates the graph: the converse. -/
theorem IsCut.not_connected (h : IsCut x c A B) : ¬(rest x c).Connected := fun hcon => by
  obtain ⟨a, ha⟩ := h.left
  obtain ⟨b, hb⟩ := h.right
  have key : ∀ u v, (rest x c).Reachable u v → u.1 ∈ A → v.1 ∈ A := fun u v huv => by
    obtain ⟨w⟩ := huv
    induction w with
    | nil => exact id
    | @cons u v w huv _ ih =>
      intro hu
      apply ih
      rcases h.cover v.1 with h' | h' | ⟨i, h'⟩
      · exact h'
      · exact absurd huv.2 (h.cross _ hu _ h')
      · exact absurd h' (v.2 i)
  exact (h.off_left b (key ⟨a, (h.off_left a ha).2⟩ ⟨b, h.off_right b hb⟩ (hcon.preconnected _ _) ha)).1 hb

end PentagonCut
