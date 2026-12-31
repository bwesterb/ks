import TouchingIslands.Space

/-! # Touching islands: exchanges, one common point, at most three transfer points -/

open scoped InnerProductSpace
open Classical TriangleRules OneMistake

namespace TouchingIslands
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {S S' : Set V} {F F' : Finset V} {P Q : Set E}

section
variable (hU : RaySystem x T)
include hU

/-- **What changes when two islands touch.** -/
theorem touch_exchange (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') {p : E} (hp : p ∈ border P) (hq : p ∈ border Q) :
    (∀ v ∈ symmDiff S S', ∃! w, w ∈ symmDiff S S' ∧ (orthGraph x).Adj v w) ∧
    (F = F' → ∀ u ∈ S \ S', ∀ y ∈ S' \ S, (orthGraph x).Adj u y → Silent (orthGraph x) T u y) ∧
    (F ≠ F' → ∃ u ∈ S \ S', ∃ y ∈ S' \ S, Transfer (orthGraph x) T F F' u y ∧
      ∀ u' ∈ S \ S', ∀ y' ∈ S' \ S, (orthGraph x).Adj u' y' → (u' = u ∧ y' = y) ∨ Silent (orthGraph x) T u' y') := by
  rw [h.border hU] at hp
  rw [h'.border hU] at hq
  exact exchange hU.sys (h.spec hU).1 (h'.spec hU).1 (changes_matched hU (h.spec hU).1 (h'.spec hU).1 hp hq)

/-- **Two islands touch in at most one direction.** -/
theorem one_point (h : IsIsland x T P S F) (h' : IsIsland x T Q S' F') (hne : P ≠ Q) {p p' : E} (hp : p ∈ border P ∩ border Q)
    (hp' : p' ∈ border P ∩ border Q) : p' = p ∨ p' = -p := by
  have hS := (h.spec hU).1
  have hS' := (h'.spec hU).1
  rw [h.border hU, h'.border hU] at hp hp'
  have c := changes_ties hU hS hS' hp.1 hp.2
  have c' := changes_ties hU hS hS' hp'.1 hp'.2
  obtain ⟨u, hu, y, hy, a⟩ : ∃ u ∈ S \ S', ∃ y ∈ S' \ S, (orthGraph x).Adj u y := by
    have : (symmDiff S S').Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro e; exact h.ne hU h' hne (symmDiff_eq_bot.1 e)
    obtain ⟨v, hv | hv⟩ := this
    · obtain ⟨w, h1, h2, a⟩ := exists_partner hU.sys hS hS' hv.1 hv.2
      exact ⟨v, hv, w, ⟨h1, h2⟩, a⟩
    · obtain ⟨w, h1, h2, a⟩ := exists_partner hU.sys hS' hS hv.1 hv.2
      exact ⟨w, ⟨h1, h2⟩, v, hv, a.symm⟩
  exact one_bisector hU hS hu.1 a hp.1 hp'.1 (c (.inl hu)).2 (c (.inr hy)).2 (c' (.inl hu)).2 (c' (.inr hy)).2

/-- **At one direction at most two bases are missed** by the islands that meet there. -/
theorem two_bases {P₁ P₂ P₃ : Set E} {S₁ S₂ S₃ : Set V} {F₁ F₂ F₃ : Finset V} (h1 : IsIsland x T P₁ S₁ F₁) (h2 : IsIsland x T P₂ S₂ F₂)
    (h3 : IsIsland x T P₃ S₃ F₃) {p : E} (k1 : p ∈ border P₁) (k2 : p ∈ border P₂) (k3 : p ∈ border P₃) : F₁ = F₂ ∨ F₁ = F₃ ∨ F₂ = F₃ := by
  rw [h1.border hU] at k1
  rw [h2.border hU] at k2
  rw [h3.border hU] at k3
  exact two_missed hU.sys (ties_matched hU (T := T) k1.1) (h1.spec hU).1 (h2.spec hU).1 (h3.spec hU).1
    (changes_ties hU (h1.spec hU).1 (h2.spec hU).1 k1 k2) (changes_ties hU (h1.spec hU).1 (h3.spec hU).1 k1 k3)

/-- `p` is the transfer point of the axis `y ∈ F` with the blocker `u`. -/
structure At (x : V → E) (T : Finset (Finset V)) (S : Set V) (F : Finset V) (p : E) (y u : V) : Prop where
  axis : y ∈ F
  mem : u ∈ S
  adj : (orthGraph x).Adj u y
  only : ∀ z ∈ S, (orthGraph x).Adj y z → z = u
  tie_u : ⟪p, ray x u⟫_ℝ ^ 2 = 1 / 2
  tie_y : ⟪p, ray x y⟫_ℝ ^ 2 = 1 / 2
  closed : p ∈ closedCaps x S
  out : ∃ F', Transfer (orthGraph x) T F F' u y ∧ F' ∈ T ∧ ∀ t ∈ T, u ∈ t → t ≠ F' → y ∈ t

/-- **The transfer points of an island**: at each the new ray lies in the missed base and its blocker in the selection is unique. -/
theorem transfer_at (h : IsIsland x T P S F) {p : E} (hp : p ∈ transferPoints x T P F) : ∃ y u, At x T S F p y u := by
  obtain ⟨hp, Q, S', F', h', hne, hq⟩ := hp
  have hS := (h.spec hU).1
  have hS' := (h'.spec hU).1
  obtain ⟨-, -, e⟩ := touch_exchange hU h h' hp hq
  obtain ⟨u, hu, y, hy, t, -⟩ := e hne.symm
  rw [h.border hU] at hp
  rw [h'.border hU] at hq
  have c := changes_ties hU hS hS' hp hq
  refine ⟨y, u, t.mem.1, hu.1, t.adj, fun z hz a => ?_, (c (.inl hu)).2, (c (.inr hy)).2, hp, F', t, hS'.miss.1, fun s hs us ne =>
    partner_mem hU.sys hS hS' hu.1 hu.2 (fun w hw hw' b => changes_matched hU hS hS' hp hq u (.inl hu) w (.inr ⟨hw, hw'⟩) y (.inr hy) b t.adj) hs us ne⟩
  have hz' : z ∉ S' := fun k => hS'.one.indep y hy.1 z k a
  exact changes_matched hU hS hS' hp hq y (.inr hy) z (.inl ⟨hz, hz'⟩) u (.inl hu) a t.adj.symm

lemma At.same (h : IsIsland x T P S F) {p p' : E} {y u u' : V} (a : At x T S F p y u) (a' : At x T S F p' y u') : p' = p ∨ p' = -p := by
  have := a.only u' a'.mem a'.adj.symm
  subst this
  exact one_bisector hU (h.spec hU).1 a.mem a.adj a.closed a'.closed a.tie_u a.tie_y a'.tie_u a'.tie_y

/-- **At most three transfer points**, one for each axis of the missed base. -/
theorem three_points (h : IsIsland x T P S F) :
    ∃ C : Finset E, C.card ≤ 3 ∧ (C.card ≤ {y ∈ F | ∃ p ∈ transferPoints x T P F, ∃ u, At x T S F p y u}.card) ∧
      ∀ p ∈ transferPoints x T P F, p ∈ C ∨ -p ∈ C := by
  let A : Finset V := {y ∈ F | ∃ p ∈ transferPoints x T P F, ∃ u, At x T S F p y u}
  have hA : ∀ y : V, ∃ p : E, y ∈ A → ∃ u, At x T S F p y u := fun y => by
    by_cases c : y ∈ A
    · obtain ⟨p, -, u, k⟩ := (Finset.mem_filter.1 c).2; exact ⟨p, fun _ => ⟨u, k⟩⟩
    · exact ⟨0, fun k => absurd k c⟩
  choose f hf using hA
  refine ⟨A.image f, ?_, Finset.card_image_le, fun p hp => ?_⟩
  · refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    rw [(hU.sys.tri F (h.spec hU).1.miss.1).card_eq]
  · obtain ⟨y, u, k⟩ := transfer_at hU h hp
    have hy : y ∈ A := Finset.mem_filter.2 ⟨k.axis, p, hp, u, k⟩
    obtain ⟨u', k'⟩ := hf y hy
    rcases At.same hU h k k' with e | e
    · exact .inl (Finset.mem_image.2 ⟨y, hy, e⟩)
    · exact .inr (Finset.mem_image.2 ⟨y, hy, e⟩)

/-- If two directions do not suffice, every axis of the missed base has its transfer point. -/
lemma all_axes (h : IsIsland x T P S F) (h3 : ∀ C : Finset E, (∀ p ∈ transferPoints x T P F, p ∈ C ∨ -p ∈ C) → 3 ≤ C.card) :
    ∀ y ∈ F, ∃ p u, At x T S F p y u := by
  obtain ⟨C, -, h2, h4⟩ := three_points hU h
  have := (h3 C h4).trans h2
  have e : ({y ∈ F | ∃ p ∈ transferPoints x T P F, ∃ u, At x T S F p y u} : Finset V) = F :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [(hU.sys.tri F (h.spec hU).1.miss.1).card_eq]; exact this)
  intro y hy
  rw [← e] at hy
  obtain ⟨p, -, u, k⟩ := (Finset.mem_filter.1 hy).2
  exact ⟨p, u, k⟩

end
end TouchingIslands
