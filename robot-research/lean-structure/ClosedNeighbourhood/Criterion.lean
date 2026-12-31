import ClosedNeighbourhood.Basic

/-! # Section 2: the exact criterion, both directions, for every deleted set `W` of horizontal rays -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide

namespace ClosedNeighbourhood

variable {V : Type} {x : V → E} {v : V} {S W A c : Set V}

/-! ### The obstructions are a matching -/

theorem obstruction_hor {l : Set V} (hl : l ∈ obstructions x v S) : l ⊆ horizontal x v ∧ l.Nonempty := by
  rcases hl with ⟨h, h1, -, rfl⟩ | ⟨h, k, -, h1, h2, rfl⟩ | ⟨h, k, -, h1, h2, rfl⟩
  · exact ⟨by rintro _ rfl; exact h1.1, h, rfl⟩
  · exact ⟨by rintro _ (rfl | rfl); exacts [h1.1.1, h2.1.1], h, Or.inl rfl⟩
  · exact ⟨by rintro _ (rfl | rfl); exacts [h1.1.1, h2.1.1], h, Or.inl rfl⟩

/-- Different obstructions of a row have no ray in common. -/
theorem obstructions_disjoint (hx : IsRays x) {l m : Set V} (hl : l ∈ obstructions x v S) (hm : m ∈ obstructions x v S)
    {h : V} (h1 : h ∈ l) (h2 : h ∈ m) : l = m := by
  have key : ∀ {h k h' k' g : V}, Orth x v h → Orth x v k → Orth x v h' → Orth x v k' → Orth x h k → Orth x h' k' →
      g ∈ ({h, k} : Set V) → g ∈ ({h', k'} : Set V) → ({h, k} : Set V) = {h', k'} := by
    rintro h k h' k' g vh vk vh' vk' o o' (rfl | rfl) (rfl | e)
    · rw [partner_unique hx vh vk vk' o o']
    · obtain rfl : _ = k' := e
      rw [partner_unique hx vh vk vh' o (orth_symm o'), Set.pair_comm]
    · rw [partner_unique hx vk vh vk' (orth_symm o) o', Set.pair_comm]
    · obtain rfl : _ = k' := e
      rw [partner_unique hx vk vh vh' (orth_symm o) (orth_symm o')]
  rcases hl with ⟨a, a1, a2, rfl⟩ | ⟨a, b, o, a1, a2, rfl⟩ | ⟨a, b, o, a1, a2, rfl⟩ <;>
  rcases hm with ⟨a', b1, b2, rfl⟩ | ⟨a', b', o', b1, b2, rfl⟩ | ⟨a', b', o', b1, b2, rfl⟩
  · obtain rfl : h = a := h1
    obtain rfl : h = a' := h2
    rfl
  · obtain rfl : h = a := h1
    rcases h2 with rfl | rfl
    exacts [absurd a1 b1.2, absurd a1 b2.2]
  · obtain rfl : h = a := h1
    rcases h2 with rfl | rfl
    exacts [absurd a2 b1.2, absurd a2 b2.2]
  · obtain rfl : h = a' := h2
    rcases h1 with rfl | rfl
    exacts [absurd b1 a1.2, absurd b1 a2.2]
  · exact key a1.1.1 a2.1.1 b1.1.1 b2.1.1 o o' h1 h2
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [absurd b1.1 a1.2, absurd b2.1 a1.2, absurd b1.1 a2.2, absurd b2.1 a2.2]
  · obtain rfl : h = a' := h2
    rcases h1 with rfl | rfl
    exacts [absurd b2 a1.2, absurd b2 a2.2]
  · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [absurd a1.1 b1.2, absurd a1.1 b2.2, absurd a2.1 b1.2, absurd a2.1 b2.2]
  · exact key a1.1.1 a2.1.1 b1.1.1 b2.1.1 o o' h1 h2

/-! ### Forced values -/

theorem act_mem (hW : W ⊆ horizontal x v) {a : V} (ha : a ∈ active x v) : a ∈ Wᶜ := fun h => ha.2 (hW h)

/-- `P` forces a surviving horizontal ray to 1. -/
theorem mustOne_mem (hAa : active x v ⊆ A) (hc : IsColouring x A c)
    (hS : c ∩ active x v = S) {h : V} (hP : h ∈ mustOne x v S) (hh : h ∈ A) : h ∈ c := by
  obtain ⟨-, a, b, p, ha, hb⟩ := hP
  subst hS
  rcases col_hit hc hh (hAa p.left) (hAa p.right) p.ha p.hb p.ab with k | k | k
  exacts [k, absurd ⟨k, p.left⟩ ha, absurd ⟨k, p.right⟩ hb]

/-- `Q` forces it to 0. -/
theorem mustZero_not_mem (hx : IsRays x) (hc : IsColouring x A c) (hS : c ∩ active x v = S) {h : V}
    (hQ : h ∈ mustZero x v S) : h ∉ c := by
  obtain ⟨-, a, ha, haS⟩ := hQ
  subst hS
  exact fun hc' => col_indep hx hc hc' haS.1 ha.2

/-- The restriction of a colouring to the active rays is a row. -/
theorem row_of (hAa : active x v ⊆ A) (hc : IsColouring x A c) : IsRow x v (c ∩ active x v) :=
  ⟨fun _ h => h.2, fun a ha b hb => hc.not_orth a ha.1 b hb.1, fun T hT hA => by
    obtain ⟨i, hi⟩ := hc.meets T hT fun i => hAa (hA i)
    exact ⟨i, hi, hA i⟩⟩

/-! ### `v = 1` -/

/-- **The criterion for `v = 1`**: exactly when `P ⊆ W`. -/
theorem extendsOne_iff (hx : IsRays x) (hW : W ⊆ horizontal x v) (hS : IsRow x v S) :
    ExtendsOne x v W S ↔ mustOne x v S ⊆ W := by
  constructor
  · rintro ⟨c, hc, e, hv⟩ h hP
    by_contra hh
    exact col_indep hx hc hv (mustOne_mem (fun _ => act_mem hW) hc e hP hh) hP.1
  · intro hP
    refine ⟨insert v S, col_mk ?_ ?_ ?_, ?_, Or.inl rfl⟩
    · rintro a (rfl | ha)
      exacts [fun h => orth_irr hx a (hW h), act_mem hW (hS.subset ha)]
    · rintro a (rfl | ha) b (rfl | hb)
      · exact orth_irr hx _
      · exact (hS.subset hb).2
      · exact fun o => (hS.subset ha).2 (orth_symm o)
      · exact col_indep hx hS ha hb
    · intro a b d ha hb hd ab ad bd
      refine base_cases (v := v) hx ab ad bd ?_ (fun h p q vh pq e => ?_) (fun k1 k2 k3 => ?_)
      · rintro (rfl | rfl | rfl)
        exacts [Or.inl (Or.inl rfl), Or.inr (Or.inl (Or.inl rfl)), Or.inr (Or.inr (Or.inl rfl))]
      · have hh : h ∉ W := by
          have : h ∈ ({a, b, d} : Set V) := by rw [e]; simp
          rcases this with rfl | rfl | rfl <;> assumption
        have : p ∈ S ∨ q ∈ S := by
          by_contra hn
          push Not at hn
          exact hh (hP ⟨vh, p, q, pq, hn⟩)
        have m : ∀ {w}, w ∈ ({h, p, q} : Set V) → w ∈ S → a ∈ insert v S ∨ b ∈ insert v S ∨ d ∈ insert v S := by
          intro w hw hS
          rw [← e] at hw
          rcases hw with rfl | rfl | rfl
          exacts [Or.inl (Or.inr hS), Or.inr (Or.inl (Or.inr hS)), Or.inr (Or.inr (Or.inr hS))]
        rcases this with k | k
        exacts [m (by simp) k, m (by simp) k]
      · exact (col_hit hS k1 k2 k3 ab ad bd).imp Or.inr (Or.imp Or.inr Or.inr)
    · ext a
      constructor
      · rintro ⟨rfl | h, h'⟩
        exacts [absurd h' not_active_self, h]
      · exact fun h => ⟨Or.inr h, hS.subset h⟩

/-! ### `v = 0` -/

/-- The surviving horizontal rays that get a 1 when `v = 0`: those of `P`, and one of each other surviving pair. -/
def chosen (x : V → E) (v : V) (W S : Set V) : Set V :=
  {h | Orth x v h ∧ h ∉ W ∧ (h ∈ mustOne x v S ∨ h ∉ mustZero x v S ∧ ∃ k, Orth x v k ∧ k ∉ W ∧ Orth x h k ∧
    k ∉ mustOne x v S ∧ (k ∈ mustZero x v S ∨ WellOrderingRel h k))}

/-- **The criterion for `v = 0`**: exactly when `W` meets every obstruction. -/
theorem extendsZero_iff (hx : IsRays x) (hW : W ⊆ horizontal x v) (hS : IsRow x v S) :
    ExtendsZero x v W S ↔ ∀ l ∈ obstructions x v S, (l ∩ W).Nonempty := by
  have hvW : v ∈ Wᶜ := fun h => orth_irr hx v (hW h)
  constructor
  · rintro ⟨c, hc, e, hv⟩ l hl
    by_contra hn
    have hn : ∀ h ∈ l, h ∈ Wᶜ := fun h h1 h2 => hn ⟨h, h1, h2⟩
    have one : ∀ {h}, h ∈ mustOne x v S → h ∈ Wᶜ → h ∈ c := fun h1 h2 => mustOne_mem (fun _ => act_mem hW) hc e h1 h2
    have zero : ∀ {h}, h ∈ mustZero x v S → h ∉ c := fun h1 => mustZero_not_mem hx hc e h1
    rcases hl with ⟨h, h1, h2, rfl⟩ | ⟨h, k, o, h1, h2, rfl⟩ | ⟨h, k, o, h1, h2, rfl⟩
    · exact zero h2 (one h1 (hn h rfl))
    · rcases col_hit hc hvW (hn h (Or.inl rfl)) (hn k (Or.inr rfl)) h1.1.1 h2.1.1 o with g | g | g
      exacts [hv g, zero h1.1 g, zero h2.1 g]
    · exact col_indep hx hc (one h1.1 (hn h (Or.inl rfl))) (one h2.1 (hn k (Or.inr rfl))) o
  · intro H
    have hD : ∀ h, h ∉ W → h ∈ mustOne x v S → h ∈ mustZero x v S → False := fun h hh h1 h2 => by
      obtain ⟨g, rfl, hg⟩ := H {h} (Or.inl ⟨h, h1, h2, rfl⟩); exact hh hg
    have hZ : ∀ h k, h ∉ W → k ∉ W → Orth x h k → h ∈ mustZero x v S → k ∈ mustZero x v S → False := fun h k hh hk o h1 h2 => by
      obtain ⟨g, rfl | rfl, hg⟩ := H {h, k} (Or.inr (Or.inl ⟨h, k, o, ⟨h1, fun h' => hD h hh h' h1⟩,
        ⟨h2, fun h' => hD k hk h' h2⟩, rfl⟩))
      exacts [hh hg, hk hg]
    have hO : ∀ h k, h ∉ W → k ∉ W → Orth x h k → h ∈ mustOne x v S → k ∈ mustOne x v S → False := fun h k hh hk o h1 h2 => by
      obtain ⟨g, rfl | rfl, hg⟩ := H {h, k} (Or.inr (Or.inr ⟨h, k, o, ⟨h1, fun h' => hD h hh h1 h'⟩,
        ⟨h2, fun h' => hD k hk h2 h'⟩, rfl⟩))
      exacts [hh hg, hk hg]
    have hfree : ∀ h ∈ chosen x v W S, h ∉ mustZero x v S := by
      rintro h ⟨-, hh, h1 | h1⟩
      exacts [hD h hh h1, h1.1]
    -- a chosen ray and a member of `S`
    have hSh : ∀ h ∈ chosen x v W S, ∀ a ∈ S, ¬Orth x h a := fun h hh a ha o =>
      hfree h hh ⟨hh.1, a, ⟨hS.subset ha, o⟩, ha⟩
    -- two chosen rays
    have hch : ∀ h ∈ chosen x v W S, ∀ k ∈ chosen x v W S, ¬Orth x h k := by
      rintro h ⟨vh, hh, h1 | ⟨h1, k', vk', -, o', h2, h3⟩⟩ k ⟨vk, hk, k1 | ⟨k1, h', vh', -, p', k2, k3⟩⟩ o
      · exact hO h k hh hk o h1 k1
      · obtain rfl := partner_unique hx vk vh' vh p' (orth_symm o); exact k2 h1
      · obtain rfl := partner_unique hx vh vk' vk o' o; exact h2 k1
      · obtain rfl := partner_unique hx vh vk' vk o' o
        obtain rfl := partner_unique hx vk vh' vh p' (orth_symm o)
        exact asymm_of WellOrderingRel (h3.resolve_left k1) (k3.resolve_left h1)
    refine ⟨S ∪ chosen x v W S, col_mk ?_ ?_ ?_, ?_, ?_⟩
    · rintro a (ha | ha)
      exacts [act_mem hW (hS.subset ha), ha.2.1]
    · rintro a (ha | ha) b (hb | hb)
      exacts [col_indep hx hS ha hb, fun o => hSh b hb a ha (orth_symm o), hSh a ha b hb, hch a ha b hb]
    · -- a surviving pair of horizontal rays
      have pair : ∀ h k, h ∉ W → k ∉ W → Orth x v h → Orth x v k → Orth x h k → h ∈ chosen x v W S ∨ k ∈ chosen x v W S := by
        intro h k hh hk vh vk o
        by_cases h1 : h ∈ mustOne x v S
        · exact Or.inl ⟨vh, hh, Or.inl h1⟩
        by_cases k1 : k ∈ mustOne x v S
        · exact Or.inr ⟨vk, hk, Or.inl k1⟩
        by_cases h2 : h ∈ mustZero x v S
        · exact Or.inr ⟨vk, hk, Or.inr ⟨fun k2 => hZ h k hh hk o h2 k2, h, vh, hh, orth_symm o, h1, Or.inl h2⟩⟩
        by_cases k2 : k ∈ mustZero x v S
        · exact Or.inl ⟨vh, hh, Or.inr ⟨h2, k, vk, hk, o, k1, Or.inl k2⟩⟩
        rcases trichotomous_of WellOrderingRel h k with r | r | r
        · exact Or.inl ⟨vh, hh, Or.inr ⟨h2, k, vk, hk, o, k1, Or.inr r⟩⟩
        · exact absurd r (hx.ne_of_orth o)
        · exact Or.inr ⟨vk, hk, Or.inr ⟨k2, h, vh, hh, orth_symm o, h1, Or.inr r⟩⟩
      intro a b d ha hb hd ab ad bd
      refine base_cases (v := v) hx ab ad bd ?_ (fun h p q vh pq e => ?_) (fun k1 k2 k3 => ?_)
      · rintro (rfl | rfl | rfl)
        · exact Or.inr ((pair b d hb hd ab ad bd).imp Or.inr Or.inr)
        · exact (pair a d ha hd (orth_symm ab) bd ad).elim (fun h => Or.inl (Or.inr h)) fun h => Or.inr (Or.inr (Or.inr h))
        · exact (pair a b ha hb (orth_symm ad) (orth_symm bd) ab).elim (fun h => Or.inl (Or.inr h)) fun h =>
            Or.inr (Or.inl (Or.inr h))
      · have hh : h ∉ W := by
          have : h ∈ ({a, b, d} : Set V) := by rw [e]; simp
          rcases this with rfl | rfl | rfl <;> assumption
        have m : ∀ {w}, w ∈ ({h, p, q} : Set V) → w ∈ S ∪ chosen x v W S →
            a ∈ S ∪ chosen x v W S ∨ b ∈ S ∪ chosen x v W S ∨ d ∈ S ∪ chosen x v W S := by
          intro w hw hS
          rw [← e] at hw
          rcases hw with rfl | rfl | rfl
          exacts [Or.inl hS, Or.inr (Or.inl hS), Or.inr (Or.inr hS)]
        by_cases hp : p ∈ S
        · exact m (by simp) (Or.inl hp)
        by_cases hq : q ∈ S
        · exact m (by simp) (Or.inl hq)
        exact m (by simp) (Or.inr ⟨vh, hh, Or.inl ⟨vh, p, q, pq, hp, hq⟩⟩ : h ∈ _)
      · exact (col_hit hS k1 k2 k3 ab ad bd).imp Or.inl (Or.imp Or.inl Or.inl)
    · ext a
      constructor
      · rintro ⟨h | h, h'⟩
        exacts [h, absurd h' (not_active_hor h.1)]
      · exact fun h => ⟨Or.inl h, hS.subset h⟩
    · rintro (h | h)
      exacts [not_active_self (hS.subset h), orth_irr hx v h.1]

/-! ### The two possible bits of `v` after deleting `W` -/

theorem one_possible_iff (hx : IsRays x) (hW : W ⊆ horizontal x v) :
    (∃ c, IsColouring x Wᶜ c ∧ v ∈ c) ↔ ∃ S, IsRow x v S ∧ mustOne x v S ⊆ W := by
  constructor
  · rintro ⟨c, hc, hv⟩
    have hr := row_of (fun _ => act_mem hW) hc
    exact ⟨_, hr, (extendsOne_iff hx hW hr).1 ⟨c, hc, rfl, hv⟩⟩
  · rintro ⟨S, hS, h⟩
    obtain ⟨c, hc, -, hv⟩ := (extendsOne_iff hx hW hS).2 h
    exact ⟨c, hc, hv⟩

theorem zero_possible_iff (hx : IsRays x) (hW : W ⊆ horizontal x v) :
    (∃ c, IsColouring x Wᶜ c ∧ v ∉ c) ↔ ∃ S, IsRow x v S ∧ ∀ l ∈ obstructions x v S, (l ∩ W).Nonempty := by
  constructor
  · rintro ⟨c, hc, hv⟩
    have hr := row_of (fun _ => act_mem hW) hc
    exact ⟨_, hr, (extendsZero_iff hx hW hr).1 ⟨c, hc, rfl, hv⟩⟩
  · rintro ⟨S, hS, h⟩
    obtain ⟨c, hc, -, hv⟩ := (extendsZero_iff hx hW hS).2 h
    exact ⟨c, hc, hv⟩

/-- The condition of `extendsZero_iff` in letters: no surviving D, no surviving matched pair with `Q` twice or `P` twice. -/
theorem hit_iff : (∀ l ∈ obstructions x v S, (l ∩ W).Nonempty) ↔
    (∀ h, h ∉ W → h ∈ mustOne x v S → h ∉ mustZero x v S) ∧ ∀ h k, h ∉ W → k ∉ W → Orth x h k →
      ¬(h ∈ mustZero x v S ∧ k ∈ mustZero x v S) ∧ ¬(h ∈ mustOne x v S ∧ k ∈ mustOne x v S) := by
  constructor
  · intro H
    have hD : ∀ h, h ∉ W → h ∈ mustOne x v S → h ∉ mustZero x v S := fun h hh h1 h2 => by
      obtain ⟨g, rfl, hg⟩ := H {h} (Or.inl ⟨h, h1, h2, rfl⟩); exact hh hg
    refine ⟨hD, fun h k hh hk o => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
    · obtain ⟨g, rfl | rfl, hg⟩ := H {h, k} (Or.inr (Or.inl ⟨h, k, o, ⟨h1, fun h' => hD h hh h' h1⟩,
        ⟨h2, fun h' => hD k hk h' h2⟩, rfl⟩))
      exacts [hh hg, hk hg]
    · obtain ⟨g, rfl | rfl, hg⟩ := H {h, k} (Or.inr (Or.inr ⟨h, k, o, ⟨h1, hD h hh h1⟩, ⟨h2, hD k hk h2⟩, rfl⟩))
      exacts [hh hg, hk hg]
  · rintro ⟨H1, H2⟩ l hl
    by_contra hn
    have hn : ∀ h ∈ l, h ∉ W := fun h h1 h2 => hn ⟨h, h1, h2⟩
    rcases hl with ⟨h, h1, h2, rfl⟩ | ⟨h, k, o, h1, h2, rfl⟩ | ⟨h, k, o, h1, h2, rfl⟩
    exacts [H1 h (hn h rfl) h1 h2, (H2 h k (hn h (Or.inl rfl)) (hn k (Or.inr rfl)) o).1 ⟨h1.1, h2.1⟩,
      (H2 h k (hn h (Or.inl rfl)) (hn k (Or.inr rfl)) o).2 ⟨h1.1, h2.1⟩]

/-! ### The same conditions on the active rays -/

/-- **The equivalent test on the active rays**, for any deleted set `W`.  The first rule: no selection in both contact
sets of a surviving matched pair.  The second: every four rays from one pair on either side are hit.  The third is needed only at
a surviving ray `h` whose mate is absent, deleted, or has no pairs. -/
theorem active_test :
    (∀ l ∈ obstructions x v S, (l ∩ W).Nonempty) ↔
      (∀ h k, Orth x v h → Orth x v k → Orth x h k → h ∉ W → k ∉ W →
        (∀ a ∈ contact x v h, ∀ b ∈ contact x v k, a ∈ S → b ∉ S) ∧
        ∀ a b a' b', IsPair x v h a b → IsPair x v k a' b' → a ∈ S ∨ b ∈ S ∨ a' ∈ S ∨ b' ∈ S) ∧
      ∀ h, Orth x v h → h ∉ W → (∀ k, Orth x v k → Orth x h k → k ∉ W → ∀ a b, ¬IsPair x v k a b) →
        ∀ s ∈ contact x v h, s ∈ S → ∀ a b, IsPair x v h a b → a ∈ S ∨ b ∈ S := by
  constructor
  · intro H
    have hD : ∀ h, h ∉ W → h ∈ mustOne x v S → h ∈ mustZero x v S → False := fun h hh h1 h2 => by
      obtain ⟨g, rfl, hg⟩ := H {h} (Or.inl ⟨h, h1, h2, rfl⟩); exact hh hg
    refine ⟨fun h k vh vk o hh hk => ⟨fun a ha b hb aS bS => ?_, fun a b a' b' p q => ?_⟩, fun h vh hh _ s hs sS a b p => ?_⟩
    · have h1 : h ∈ mustZero x v S := ⟨vh, a, ha, aS⟩
      have h2 : k ∈ mustZero x v S := ⟨vk, b, hb, bS⟩
      obtain ⟨g, rfl | rfl, hg⟩ := H {h, k} (Or.inr (Or.inl ⟨h, k, o, ⟨h1, fun h' => hD h hh h' h1⟩,
        ⟨h2, fun h' => hD k hk h' h2⟩, rfl⟩))
      exacts [hh hg, hk hg]
    · by_contra hn
      push Not at hn
      have h1 : h ∈ mustOne x v S := ⟨vh, a, b, p, hn.1, hn.2.1⟩
      have h2 : k ∈ mustOne x v S := ⟨vk, a', b', q, hn.2.2⟩
      obtain ⟨g, rfl | rfl, hg⟩ := H {h, k} (Or.inr (Or.inr ⟨h, k, o, ⟨h1, fun h' => hD h hh h1 h'⟩,
        ⟨h2, fun h' => hD k hk h2 h'⟩, rfl⟩))
      exacts [hh hg, hk hg]
    · by_contra hn
      push Not at hn
      exact hD h hh ⟨vh, a, b, p, hn⟩ ⟨vh, s, hs, sS⟩
  · rintro ⟨H1, H2⟩ l hl
    by_contra hn
    have hn : ∀ h ∈ l, h ∉ W := fun h h1 h2 => hn ⟨h, h1, h2⟩
    rcases hl with ⟨h, ⟨vh, a, b, p, ha, hb⟩, ⟨-, s, hs, sS⟩, rfl⟩ | ⟨h, k, o, ⟨⟨vh, s, hs, sS⟩, -⟩, ⟨⟨vk, t, ht, tS⟩, -⟩, rfl⟩ |
      ⟨h, k, o, ⟨⟨vh, a, b, p, ha, hb⟩, -⟩, ⟨⟨vk, a', b', q, ha', hb'⟩, -⟩, rfl⟩
    · have hh := hn h rfl
      have : ∀ k, Orth x v k → Orth x h k → k ∉ W → ∀ a b, ¬IsPair x v k a b := by
        intro k vk o hk a' b' q
        obtain ⟨g1, g2⟩ := H1 h k vh vk o hh hk
        rcases g2 a b a' b' p q with g | g | g | g
        exacts [ha g, hb g, g1 s hs a' ⟨q.left, q.ha⟩ sS g, g1 s hs b' ⟨q.right, q.hb⟩ sS g]
      exact (H2 h vh hh this s hs sS a b p).elim ha hb
    · exact (H1 h k vh vk o (hn h (Or.inl rfl)) (hn k (Or.inr rfl))).1 s hs t ht sS tS
    · rcases (H1 h k vh vk o (hn h (Or.inl rfl)) (hn k (Or.inr rfl))).2 a b a' b' p q with g | g | g | g
      exacts [ha g, hb g, ha' g, hb' g]

end ClosedNeighbourhood
