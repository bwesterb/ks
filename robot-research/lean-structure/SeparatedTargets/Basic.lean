import SeparatedTargets.Statement
import TypeCosts.Costs
import TypeCosts.Table57c

/-! # Simultaneous restoration, and what the lower bounds of 057c give -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting TypeCosts Classical
open SevenApart (noSquare)

namespace SeparatedTargets

variable {V : Type} {x : V → E} {F F' : Finset (Finset V)} {A B D t : Finset V} {a b u v w f g : V} {c : Set V}

theorem adj_ne (h : (orthGraph x).Adj a b) : a ≠ b := h.1

theorem mates_adj (h : Listed x F) (ht : t ∈ F) (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) : (orthGraph x).Adj a b :=
  (h.base t ht).isClique ha hb hab

/-- Two rays have at most one common neighbour. -/
theorem common (h : Listed x F) (hab : a ≠ b) (h1 : (orthGraph x).Adj a u) (h2 : (orthGraph x).Adj b u) (h3 : (orthGraph x).Adj a w)
    (h4 : (orthGraph x).Adj b w) : u = w := common_unique (noSquare h.rays) hab h1 h2 h3 h4

/-- A ray joined to two rays of a base is in the base. -/
theorem in_base (h : Listed x F) (ht : t ∈ F) (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) (h1 : (orthGraph x).Adj a w)
    (h2 : (orthGraph x).Adj b w) : w ∈ t := by
  obtain ⟨p, q, hp, hq, hpq, hm⟩ := triple_at (h.base t ht) ha
  rcases (hm b).1 hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · have hz : q ∈ t := (hm q).2 (by simp)
    rwa [common h hab h1 h2 (mates_adj h ht ha hz hq) (mates_adj h ht hb hz hpq)]
  · have hz : p ∈ t := (hm p).2 (by simp)
    rwa [common h hab h1 h2 (mates_adj h ht ha hz hp) (mates_adj h ht hb hz hpq.symm)]

/-- A neighbour of the target in the source base is the source. -/
theorem Source.unique_in (h : Listed x F) (s : Source x F A a v) (hw : w ∈ A) (hvw : (orthGraph x).Adj v w) : w = a := by
  by_contra hne
  exact s.out (in_base h s.base hw s.mem hne hvw.symm s.adj)

theorem Source.target_unique (s : Source x F A a v) (s' : Source x F B a w) : v = w :=
  (s'.near v s.adj).elim (fun k => (s.out (s'.only A s.base s.mem ▸ k)).elim) id

theorem Source.base_unique (s : Source x F A a v) (s' : Source x F B a w) : A = B := s'.only A s.base s.mem

/-- **Simultaneous restoration**: pairwise nonadjacent sources; drop their bases; then every colouring gives 1 to one of the targets. -/
theorem restore (h : Listed x F) {S : Finset V} {A : V → Finset V} {τ : V → V} (hs : ∀ a ∈ S, Source x F (A a) a (τ a))
    (hn : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) (hc : Colours (orthGraph x) (F \ S.image A) c) : ∃ a ∈ S, τ a ∈ c := by
  by_contra hno
  push Not at hno
  let R : Set V := {a | a ∈ S ∧ ∀ w ∈ A a, w ∈ c → w ∈ S}
  have key : ∀ a ∈ R, ∀ w ∈ c \ ↑S, ¬(orthGraph x).Adj a w := by
    rintro a ⟨ha, h2⟩ w ⟨hw, hwS⟩ k
    rcases (hs a ha).near w k with m | rfl
    · exact hwS (h2 w m hw)
    · exact hno a ha hw
  refine h.none (c \ ↑S ∪ R) ⟨?_, fun t ht => ?_⟩
  · rintro a (ha | ha) b (hb | hb) k
    · exact hc.indep a ha.1 b hb.1 k
    · exact key b hb a ha k.symm
    · exact key a ha b hb k
    · exact hn a ha.1 b hb.1 k
  · by_cases hA : ∃ a ∈ S, A a = t
    · obtain ⟨a, ha, rfl⟩ := hA
      by_cases k : ∃ w ∈ A a, w ∈ c ∧ w ∉ S
      · obtain ⟨w, h1, h2, h3⟩ := k; exact ⟨w, h1, Or.inl ⟨h2, h3⟩⟩
      · push Not at k; exact ⟨a, (hs a ha).mem, Or.inr ⟨ha, k⟩⟩
    · push Not at hA
      obtain ⟨w, h1, h2⟩ := hc.meets t (by simp only [Finset.mem_sdiff, Finset.mem_image, not_exists, not_and]; exact ⟨ht, hA⟩)
      exact ⟨w, h1, Or.inl ⟨h2, fun k => hA w k ((hs w k).only t ht h1).symm⟩⟩

/-- Pairwise nonadjacent sources have different bases. -/
theorem bases_inj (h : Listed x F) {S : Finset V} {A : V → Finset V} {τ : V → V} (hs : ∀ a ∈ S, Source x F (A a) a (τ a))
    (hn : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) : Set.InjOn A ↑S := fun a ha b hb e => by
  by_contra hab
  exact hn a ha b hb (mates_adj h (hs a ha).base (hs a ha).mem (e ▸ (hs b hb).mem) hab)

theorem card_dropped (h : Listed x F) {S : Finset V} {A : V → Finset V} {τ : V → V} (hs : ∀ a ∈ S, Source x F (A a) a (τ a))
    (hn : ∀ a ∈ S, ∀ b ∈ S, ¬(orthGraph x).Adj a b) : (F \ S.image A).card + S.card = F.card := by
  have h1 : S.image A ⊆ F := fun t ht => by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht; exact (hs a ha).base
  have := Finset.card_sdiff_add_card_eq_card h1
  rwa [Finset.card_image_of_injOn (bases_inj h hs hn)] at this

/-! ### Lower bounds -/

theorem Listed.eleven (h : Listed x F) : 11 ≤ F.card := none_eleven h.rays h.base h.none

/-- At most ten bases have a colouring. -/
theorem exists_colouring (hx : IsRays x) (hF : ∀ t ∈ F', IsBase x t) (h : F'.card ≤ 10) : ∃ c, Colours (orthGraph x) F' c := by
  by_contra hno
  have := none_eleven hx hF fun c hc => hno ⟨c, hc⟩
  omega

/-- At most nine bases have a colouring in which `v` is 0. -/
theorem zero_possible (hx : IsRays x) (hF : ∀ t ∈ F', IsBase x t) (h : F'.card ≤ 9) (v : V) : ∃ c, Colours (orthGraph x) F' c ∧ v ∉ c := by
  by_contra hno
  push Not at hno
  have := (one_ten hx hF ⟨exists_colouring hx hF (by omega), hno⟩).2.2.1
  omega

/-- A ray that is never 1 is missed by nine bases. -/
theorem never (hx : IsRays x) (hF : ∀ t ∈ F', IsBase x t) (h : ∀ c, Colours (orthGraph x) F' c → u ∉ c) : 9 + mult F' u ≤ F'.card := by
  have := zero_nine hx hF h
  unfold mult; convert this

theorem mult_pos : 0 < mult F v ↔ ∃ t ∈ F, v ∈ t := by
  unfold mult; rw [Finset.card_pos]; simp [Finset.Nonempty]

theorem mult_one_le (ht : t ∈ F) (hv : v ∈ t) (h : ∀ s ∈ F, v ∈ s → s = t) : mult F v = 1 := by
  unfold mult; rw [Finset.card_eq_one]
  refine ⟨t, ?_⟩
  ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun k => h s k.1 k.2, by rintro rfl; exact ⟨ht, hv⟩⟩

theorem only_of_le (h : mult F v ≤ 1) (ht : t ∈ F) (hv : v ∈ t) {s : Finset V} (hs : s ∈ F) (hvs : v ∈ s) : s = t :=
  Finset.card_le_one.1 h s (Finset.mem_filter.2 ⟨hs, hvs⟩) t (Finset.mem_filter.2 ⟨ht, hv⟩)

theorem Source.mult (s : Source x F A a v) : mult F a = 1 := mult_one_le s.base s.mem s.only

/-- In a list of `T` bases without a colouring every ray is in at most `T - 9` of them. -/
theorem Listed.mult_le (h : Listed x F) (v : V) : 9 + SeparatedTargets.mult F v ≤ F.card := never h.rays h.base fun c hc => (h.none c hc).elim

theorem mult_erase (h : v ∉ A) : mult (F.erase A) v = mult F v := by
  unfold mult; congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun k => ⟨k.1.2, k.2⟩, fun k => ⟨⟨fun e => h (e ▸ k.2), k.1⟩, k.2⟩⟩

end SeparatedTargets
