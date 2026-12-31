import LastPattern.Place

/-!
# The right angles of a position

`Position.kinds`: every ray is an axis, a plane ray (`Pl`), or one of the named interior rays.  `Position.next`: the neighbours of a plane
ray of the plane `i` are the axis `i`, interior rays, and, for `p`, `q` and `n 0`, `e`, the other member of the pair.
-/

open scoped InnerProductSpace
open Classical TriangleRules

namespace LastPattern

open EndPrices
open TwoMoreLines
open SixResidual (InOct)

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {x : V → E} {j : Fin 3} {w : Fin 8 → Finset (Fin 4)} {f : Fin 3 → E} {A : Fin 3 → V} {p q e : V}
  {n : Fin 8 → V} {u : Fin 8 → Fin 4 → V}

local notation "𝔾" => orthGraph x

/-- A set of rays without a right angle misses a base. -/
theorem miss (h : IsKS x) (C : Set V) (hC : ∀ a ∈ C, ∀ b ∈ C, ¬(𝔾).Adj a b) : ∃ t ∈ bases 𝔾, ∀ v ∈ t, v ∉ C := by
  obtain ⟨a, b, c, ab, ac, bc, o1, o2, o3, n1, n2, n3⟩ := h.uncolourable C fun a ha b hb hab ho => hC a ha b hb ⟨hab, ho⟩
  exact ⟨{a, b, c}, base_of ⟨ab, o1⟩ ⟨ac, o2⟩ ⟨bc, o3⟩, by simp [n1, n2, n3]⟩

theorem fin3 : ∀ i k l : Fin 3, i ≠ k → i ≠ l → k ≠ l → ∀ m, m = i ∨ m = k ∨ m = l := by decide
theorem exists_third : ∀ i k : Fin 3, ∃ l, l ≠ i ∧ l ≠ k := by decide

/-- `h` is a plane ray of the plane `i`: at a right angle to the axis `i`, and no axis. -/
def Pln (x : V → E) (A : Fin 3 → V) (i : Fin 3) (h : V) : Prop := (orthGraph x).Adj (A i) h ∧ ∀ l, h ≠ A l

/-- The two members of a pair. -/
def Two (p q m e : V) (i : Fin 3) (h h' : V) : Prop :=
  (i = 0 ∧ (h = p ∧ h' = q ∨ h = q ∧ h' = p)) ∨ (i = 1 ∧ (h = m ∧ h' = e ∨ h = e ∧ h' = m))

namespace Position

section
variable (P : Position x j w f A p q e n u) (S : Covered11 x)
include P

theorem frame_mem : ({A 0, A 1, A 2} : Finset V) ∈ bases 𝔾 := (P.bases_iff _).2 (Or.inl rfl)
theorem wing_mem : ({A 0, p, q} : Finset V) ∈ bases 𝔾 := (P.bases_iff _).2 (Or.inr (Or.inl rfl))
theorem dee_mem : ({A 1, n 0, e} : Finset V) ∈ bases 𝔾 := (P.bases_iff _).2 (Or.inr (Or.inr (Or.inl rfl)))
theorem base_mem (k : Fin 8) : baseOf w n u k ∈ bases 𝔾 := (P.bases_iff _).2 (Or.inr (Or.inr (Or.inr ⟨k, rfl⟩)))

theorem ax_adj {i k : Fin 3} (h : i ≠ k) : (𝔾).Adj (A i) (A k) := by
  obtain ⟨h1, h2, h3⟩ := Named.tri P.frame_mem
  fin_cases i <;> fin_cases k <;> first
    | exact absurd rfl h
    | exact h1
    | exact h2
    | exact h3
    | exact h1.symm
    | exact h2.symm
    | exact h3.symm

theorem ax_inj {i k : Fin 3} (h : A i = A k) : i = k := by
  by_contra hne; exact (P.ax_adj hne).ne h

omit P in
theorem mem_frame {v : V} : v ∈ ({A 0, A 1, A 2} : Finset V) ↔ ∃ i, v = A i := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h | h); exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]
  · rintro ⟨i, h⟩; fin_cases i; exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]

theorem u_mem {k : Fin 8} {c : Fin 4} (hc : c ∈ w k) : u k c ∈ baseOf w n u k :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc)

omit P in
theorem n_mem {k : Fin 8} (hk : (w k).card = 2) : n k ∈ baseOf w n u k := by
  unfold baseOf; rw [ite_eq_left hk]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

omit P in
theorem mem_base {k : Fin 8} {v : V} (h : v ∈ baseOf w n u k) : (∃ c ∈ w k, v = u k c) ∨ ((w k).card = 2 ∧ v = n k) := by
  unfold baseOf at h
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h; exact Or.inl ⟨c, hc, rfl⟩
  · split_ifs at h with h2
    · exact Or.inr ⟨h2, Finset.mem_singleton.1 h⟩
    · simp at h

/-- An interior ray is at a right angle to no axis. -/
theorem u_ax {k : Fin 8} {c : Fin 4} (hc : c ∈ w k) (i : Fin 3) : ¬(𝔾).Adj (A i) (u k c) := by
  rintro ⟨-, h⟩
  obtain ⟨r, -, hr⟩ := P.axis i
  refine (P.octant k c hc).ne i ?_
  show ⟪f i, x (u k c)⟫_ℝ = 0
  rw [hr, real_inner_smul_left, h, mul_zero]

theorem u_ne_ax {k : Fin 8} {c : Fin 4} (hc : c ∈ w k) (i : Fin 3) : u k c ≠ A i := by
  intro h
  obtain ⟨l, hl, -⟩ := exists_third i i
  exact P.u_ax hc l (h ▸ P.ax_adj hl)

/-- The label of a side base. -/
theorem n_adj {k : Fin 8} (hk : (w k).card = 2) : (𝔾).Adj (A (plane (w k))) (n k) := P.side _ k (mem_sides.2 ⟨hk, rfl⟩)

theorem n_pln {k : Fin 8} (hk : (w k).card = 2) : Pln x A (plane (w k)) (n k) := by
  refine ⟨P.n_adj hk, fun l h => ?_⟩
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < (w k).card)
  have hne : n k ≠ u k c := fun h' => P.u_ax hc _ (h' ▸ P.n_adj hk)
  exact P.u_ax hc l (h ▸ adj_of (P.base_mem k) (n_mem hk) (P.u_mem hc) hne)

theorem u_not_pln {k : Fin 8} {c : Fin 4} (hc : c ∈ w k) {i : Fin 3} : ¬Pln x A i (u k c) := fun h => P.u_ax hc i h.1

theorem ax_not_base (k : Fin 8) (i : Fin 3) : A i ∉ baseOf w n u k := fun h => by
  rcases mem_base h with ⟨c, hc, h⟩ | ⟨h2, h⟩
  · exact P.u_ne_ax hc i h.symm
  · exact (P.n_pln h2).2 i h.symm

include S

theorem distinct : ({A 0, p, q} : Finset V) ≠ {A 0, A 1, A 2} ∧ ({A 1, n 0, e} : Finset V) ≠ {A 0, A 1, A 2} := by
  have key : ∀ s t : Finset V, (∀ b ∈ bases 𝔾, b = s ∨ b = t ∨ ∃ k, b = baseOf w n u k) → False := by
    intro s t h
    have : bases 𝔾 ⊆ {s, t} ∪ Finset.univ.image (baseOf w n u) := fun b hb => by
      rcases h b hb with h | h | ⟨k, h⟩ <;> simp [h]
    have h1 := Finset.card_le_card this
    have h2 := Finset.card_union_le ({s, t} : Finset (Finset V)) (Finset.univ.image (baseOf w n u))
    have h3 := Finset.card_le_two (a := s) (b := t)
    have h4 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 8))) (f := baseOf w n u)
    rw [S.eleven] at h1
    simp at h4
    omega
  constructor <;> intro h
  · refine key {A 0, A 1, A 2} {A 1, n 0, e} fun b hb => ?_
    rcases (P.bases_iff b).1 hb with k | k | k | k
    exacts [Or.inl k, Or.inl (k.trans h), Or.inr (Or.inl k), Or.inr (Or.inr k)]
  · refine key {A 0, A 1, A 2} {A 0, p, q} fun b hb => ?_
    rcases (P.bases_iff b).1 hb with k | k | k | k
    exacts [Or.inl k, Or.inr (Or.inl k), Or.inl (k.trans h), Or.inr (Or.inr k)]

/-- The members of the pairs are plane rays. -/
theorem pq_pln : Pln x A 0 p ∧ Pln x A 0 q := by
  obtain ⟨h1, h2, h3⟩ := Named.tri P.wing_mem
  have : ∀ h ∈ ({A 0, p, q} : Finset V), (𝔾).Adj (A 0) h → ∀ l, h ≠ A l := fun h hh ha l hl => by
    subst hl
    exact (P.distinct S).1 (base_unique S.square P.wing_mem P.frame_mem ha.ne (by simp) hh (by simp) (mem_frame.2 ⟨l, rfl⟩))
  exact ⟨⟨h1, this p (by simp) h1⟩, ⟨h2, this q (by simp) h2⟩⟩

theorem ne_pln : Pln x A 1 (n 0) ∧ Pln x A 1 e := by
  obtain ⟨h1, h2, h3⟩ := Named.tri P.dee_mem
  have : ∀ h ∈ ({A 1, n 0, e} : Finset V), (𝔾).Adj (A 1) h → ∀ l, h ≠ A l := fun h hh ha l hl => by
    subst hl
    exact (P.distinct S).2 (base_unique S.square P.dee_mem P.frame_mem ha.ne (by simp) hh (by simp) (mem_frame.2 ⟨l, rfl⟩))
  exact ⟨⟨h1, this _ (by simp) h1⟩, ⟨h2, this e (by simp) h2⟩⟩

theorem two_pln {i : Fin 3} {h h' : V} (t : Two p q (n 0) e i h h') : Pln x A i h ∧ Pln x A i h' ∧ (𝔾).Adj h h' := by
  have a1 := (Named.tri P.wing_mem).2.2
  have a2 := (Named.tri P.dee_mem).2.2
  have b1 := P.pq_pln S
  have b2 := P.ne_pln S
  rcases t with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [⟨b1.1, b1.2, a1⟩, ⟨b1.2, b1.1, a1.symm⟩, ⟨b2.1, b2.2, a2⟩, ⟨b2.2, b2.1, a2.symm⟩]

omit S in
/-- A plane ray is at a right angle to one axis only. -/
theorem pln_only (hN : NoSquare 𝔾) {i l : Fin 3} {h : V} (hh : Pln x A i h) (ha : (𝔾).Adj (A l) h) : l = i := by
  by_contra hne
  obtain ⟨m, h1, h2⟩ := exists_third i l
  exact hN (A i) (A l) h (A m) (fun k => hne (P.ax_inj k).symm) (hh.2 m) hh.1 (P.ax_adj h1.symm) ha (P.ax_adj h2.symm)

omit S in
/-- Two plane rays at a right angle lie in the same plane. -/
theorem pln_adj (hN : NoSquare 𝔾) {i i' : Fin 3} {h h' : V} (hh : Pln x A i h) (hh' : Pln x A i' h') (ha : (𝔾).Adj h h') : i = i' := by
  by_contra hne
  exact hN h (A i') (A i) h' (hh.2 i') (hh'.2 i).symm hh.1.symm ha (P.ax_adj (Ne.symm hne)) hh'.1

/-- **Two plane rays at a right angle are a pair.** -/
theorem pln_two {i i' : Fin 3} {h h' : V} (hh : Pln x A i h) (hh' : Pln x A i' h') (ha : (𝔾).Adj h h') :
    i = i' ∧ Two p q (n 0) e i h h' := by
  obtain rfl := P.pln_adj S.square hh hh' ha
  refine ⟨rfl, ?_⟩
  have m1 : h ∈ ({A i, h, h'} : Finset V) := by simp
  have m2 : h' ∈ ({A i, h, h'} : Finset V) := by simp
  have m0 : A i ∈ ({A i, h, h'} : Finset V) := by simp
  rcases (P.bases_iff _).1 (base_of hh.1 hh'.1 ha) with k | k | k | ⟨k, k'⟩
  · rw [k] at m1; obtain ⟨l, hl⟩ := mem_frame.1 m1; exact absurd hl (hh.2 l)
  · have b := P.pq_pln S
    rw [k] at m0 m1 m2
    simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
    have hi : i = 0 := by
      rcases m0 with m | m | m
      exacts [P.ax_inj m, absurd m.symm (b.1.2 i), absurd m.symm (b.2.2 i)]
    have m1 := m1.resolve_left (hh.2 0)
    have m2 := m2.resolve_left (hh'.2 0)
    refine Or.inl ⟨hi, ?_⟩
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
    exacts [absurd rfl ha.ne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl ha.ne]
  · have b := P.ne_pln S
    rw [k] at m0 m1 m2
    simp only [Finset.mem_insert, Finset.mem_singleton] at m0 m1 m2
    have hi : i = 1 := by
      rcases m0 with m | m | m
      exacts [P.ax_inj m, absurd m.symm (b.1.2 i), absurd m.symm (b.2.2 i)]
    have m1 := m1.resolve_left (hh.2 1)
    have m2 := m2.resolve_left (hh'.2 1)
    refine Or.inr ⟨hi, ?_⟩
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
    exacts [absurd rfl ha.ne, Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩, absurd rfl ha.ne]
  · exact absurd (k' ▸ m0) (P.ax_not_base k i)

/-- **Every ray** is an axis, a plane ray or a named interior ray. -/
theorem kinds (v : V) : (∃ i, v = A i) ∨ (∃ i, Pln x A i v) ∨ ∃ k, ∃ c ∈ w k, v = u k c := by
  obtain ⟨t, ht, hv⟩ := S.covered v
  rcases (P.bases_iff t).1 ht with rfl | rfl | rfl | ⟨k, rfl⟩
  · exact Or.inl (mem_frame.1 hv)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [Or.inl ⟨0, rfl⟩, Or.inr (Or.inl ⟨0, (P.pq_pln S).1⟩), Or.inr (Or.inl ⟨0, (P.pq_pln S).2⟩)]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    exacts [Or.inl ⟨1, rfl⟩, Or.inr (Or.inl ⟨1, (P.ne_pln S).1⟩), Or.inr (Or.inl ⟨1, (P.ne_pln S).2⟩)]
  · rcases mem_base hv with ⟨c, hc, h⟩ | ⟨h2, h⟩
    exacts [Or.inr (Or.inr ⟨k, c, hc, h⟩), Or.inr (Or.inl ⟨_, h ▸ P.n_pln h2⟩)]

/-- **The neighbours of a plane ray.** -/
theorem next {i : Fin 3} {h v : V} (hh : Pln x A i h) (ha : (𝔾).Adj h v) :
    v = A i ∨ (∃ k, ∃ c ∈ w k, v = u k c) ∨ Two p q (n 0) e i h v := by
  rcases P.kinds S v with ⟨l, rfl⟩ | ⟨l, hl⟩ | hv
  · left; rw [P.pln_only S.square hh ha.symm]
  · exact Or.inr (Or.inr (P.pln_two S hh hl ha).2)
  · exact Or.inr (Or.inl hv)

omit P S in
theorem inj0 : ∀ k : Fin 8, (k = 0 ∨ (k = 1 ∧ (0 : Fin 8) = 2) ∨ (k = 2 ∧ (0 : Fin 8) = 1)) → k = 0 := by decide

omit S in
/-- The plane ray of an unmarked side base is in no pair. -/
theorem n_not_two {i : Fin 3} {k : Fin 8} (hk : (w k).card = 2) (h0 : k ≠ 0) {v : V} : ¬Two p q (n 0) e i (n k) v := by
  have h1 := P.n_ne k hk
  have h2 : n k ≠ n 0 := fun h => h0 (inj0 k (P.n_inj k 0 hk (mem_sides.1 P.marked_side).1 h))
  rintro (⟨-, h | h⟩ | ⟨-, h | h⟩)
  exacts [h1.1 h.1, h1.2.1 h.1, h2 h.1, h1.2.2 h.1]

/-- The bases through the plane ray of an unmarked side base. -/
theorem n_bases {k : Fin 8} (hk : (w k).card = 2) (h0 : k ≠ 0) {t : Finset V} (ht : t ∈ bases 𝔾) (hn : n k ∈ t) :
    ∃ k', t = baseOf w n u k' ∧ (w k').card = 2 ∧ n k' = n k := by
  have h1 := P.n_ne k hk
  have h2 : n k ≠ n 0 := fun h => h0 (inj0 k (P.n_inj k 0 hk (mem_sides.1 P.marked_side).1 h))
  have h3 := (P.n_pln hk).2
  rcases (P.bases_iff t).1 ht with rfl | rfl | rfl | ⟨k', rfl⟩
  · obtain ⟨l, hl⟩ := mem_frame.1 hn; exact absurd hl (h3 l)
  · simp [h1.1, h1.2.1, h3 0] at hn
  · simp [h1.2.2, h2, h3 1] at hn
  · rcases mem_base hn with ⟨c, hc, h⟩ | ⟨h, h'⟩
    · exact absurd (h ▸ P.n_pln hk) (P.u_not_pln hc)
    · exact ⟨k', rfl, h, h'.symm⟩

end

end Position

end LastPattern
