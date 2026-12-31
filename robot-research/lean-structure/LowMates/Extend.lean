import LowMates.Statement
import ClosedNeighbourhood.Sizes

/-! # From the rays `R` back to all rays (051g and 051k, section 1) -/

open scoped InnerProductSpace
open TriangleRules BowTies OneCut OneSide ClosedNeighbourhood

namespace LowMates

variable {V : Type} {x : V → E} {u a b w : V} {S c : Set V}

theorem Mates.symm (h : Mates x u a b) : Mates x u b a := ⟨h.right, h.left, orth_symm h.orth⟩

theorem Mates.unique (hx : IsRays x) {b' : V} (h : Mates x u a b) (h' : Mates x u a b') : b = b' :=
  partner_unique hx h.left h.right h'.right h.orth h'.orth

theorem Mates.ne_left (hx : IsRays x) (h : Mates x u a b) : a ≠ u := hor_ne hx h.left

theorem Mates.not_rest (h : Mates x u a b) : a ∉ rest x u := fun k => k.2 b h

theorem self_not_rest : u ∉ rest x u := fun h => h.1 rfl

/-- The three kinds of rays. -/
theorem ray_cases (x : V → E) (u w : V) : w = u ∨ (∃ b, Mates x u w b) ∨ w ∈ rest x u := by
  by_cases h : w = u
  · exact Or.inl h
  by_cases h' : ∃ b, Mates x u w b
  · exact Or.inr (Or.inl h')
  · push Not at h'; exact Or.inr (Or.inr ⟨h, h'⟩)

/-- A neighbour of a mate is `u`, the other mate, or in `R`. -/
theorem neighbour_cases (hx : IsRays x) (h : Mates x u a b) (o : Orth x a w) : w = u ∨ w = b ∨ w ∈ contacts x u a := by
  rcases ray_cases x u w with k | ⟨b', k⟩ | k
  · exact Or.inl k
  · exact Or.inr (Or.inl (partner_unique hx h.left k.left h.right o h.orth))
  · exact Or.inr (Or.inr ⟨k, o⟩)

/-- A second base at a mate consists of the mate and two contacts. -/
theorem second_base (hx : IsRays x) (h : Mates x u a b) {p q : V} (pu : p ≠ u) (qu : q ≠ u) (ap : Orth x a p)
    (aq : Orth x a q) (pq : Orth x p q) : p ∈ contacts x u a ∧ q ∈ contacts x u a := by
  have key : ∀ {p q}, p ≠ u → q ≠ u → Orth x a p → Orth x a q → Orth x p q → p ∈ contacts x u a := by
    intro p q pu qu ap aq pq
    rcases neighbour_cases hx h ap with k | rfl | k
    · exact absurd k pu
    · exact absurd (third_unique hx h.orth (orth_symm aq) (orth_symm pq) h.left h.right).symm (Ne.symm qu)
    · exact k
  exact ⟨key pu qu ap aq pq, key qu pu aq ap (orth_symm pq)⟩

/-- The contacts of two different mates are different rays. -/
theorem contacts_disjoint (hx : IsRays x) {a' b' : V} (h : Mates x u a b) (h' : Mates x u a' b') (hw : w ∈ contacts x u a)
    (hw' : w ∈ contacts x u a') : a = a' :=
  common_unique hx (Ne.symm hw.1.1) (orth_symm h.left) hw.2 (orth_symm h'.left) hw'.2

/-- **A colouring of `R` extends to all rays with `u = 0` iff in every base `u, a, b`** not both mates are blocked, not both are
needed, and none is both. -/
theorem extends_iff (hx : IsRays x) (hS : IsColouring x (rest x u) S) :
    (∃ c, IsColouring x Set.univ c ∧ u ∉ c ∧ c ∩ rest x u = S) ↔
      ∀ a b, Mates x u a b → ¬(Blocked x S a ∧ Blocked x S b) ∧ ¬(Needed x u S a ∧ Needed x u S b) ∧
        ¬(Blocked x S a ∧ Needed x u S a) := by
  constructor
  · rintro ⟨c, hc, hu, rfl⟩ a b h
    have bl : ∀ {a}, Blocked x (c ∩ rest x u) a → a ∉ c := fun ⟨w, hw, o⟩ ha => col_indep hx hc ha hw.1 o
    have nd : ∀ {a b}, Mates x u a b → Needed x u (c ∩ rest x u) a → a ∈ c := by
      rintro a b h ⟨p, q, pu, qu, ap, aq, pq, hp, hq⟩
      obtain ⟨p', q'⟩ := second_base hx h pu qu ap aq pq
      rcases col_hit hc trivial trivial trivial ap aq pq with k | k | k
      exacts [k, absurd ⟨k, p'.1⟩ hp, absurd ⟨k, q'.1⟩ hq]
    refine ⟨fun k => ?_, fun k => col_indep hx hc (nd h k.1) (nd h.symm k.2) h.orth, fun k => bl k.1 (nd h k.2)⟩
    rcases col_hit hc trivial trivial trivial h.left h.right h.orth with m | m | m
    exacts [hu m, bl k.1 m, bl k.2 m]
  · intro H
    classical
    obtain ⟨r, hr⟩ := exists_wellFoundedLT V
    let P : Set V := {a | ∃ b, Mates x u a b ∧ ¬Blocked x S a ∧ (Blocked x S b ∨ Needed x u S a ∨ ¬Needed x u S b ∧ a < b)}
    have one : ∀ {a b}, Mates x u a b → a ∈ P ∨ b ∈ P := by
      intro a b h
      obtain ⟨h1, h2, h3⟩ := H a b h
      obtain ⟨-, -, h4⟩ := H b a h.symm
      by_contra hn
      push Not at hn
      have n1 := fun k1 k2 => hn.1 ⟨b, h, k1, k2⟩
      have n2 := fun k1 k2 => hn.2 ⟨a, h.symm, k1, k2⟩
      rcases lt_trichotomy a b with k | k | k
      · tauto
      · exact hx.ne_of_orth h.orth k
      · tauto
    have two : ∀ {a b}, Mates x u a b → a ∈ P → b ∉ P := by
      rintro a b h ⟨b', h', k1, k2⟩ ⟨a', h'', k3, k4⟩
      obtain rfl := h.unique hx h'
      obtain rfl := h.symm.unique hx h''
      obtain ⟨h1, h2, h3⟩ := H a b h
      have := fun h1 : a < b => lt_asymm h1
      tauto
    have free : ∀ {a w}, a ∈ P → w ∈ S → ¬Orth x a w := by
      rintro a w ⟨b, -, k, -⟩ hw o; exact k ⟨w, hw, o⟩
    have Pnot : ∀ {a}, a ∈ P → a ∉ rest x u := by rintro a ⟨b, h, -⟩; exact h.not_rest
    refine ⟨S ∪ P, col_mk (Set.subset_univ _) ?_ ?_, ?_, ?_⟩
    · rintro a (ha | ha) b (hb | hb) o
      · exact col_indep hx hS ha hb o
      · exact free hb ha (orth_symm o)
      · exact free ha hb o
      · obtain ⟨a', h, -⟩ := id ha
        obtain ⟨b', h', -⟩ := id hb
        exact two ⟨h.left, h'.left, o⟩ ha hb
    · intro a b d _ _ _ ab ad bd
      -- a base through `u`, a base with a mate, or a base inside `R`
      have thr : ∀ {b d}, Orth x u b → Orth x u d → Orth x b d → b ∈ S ∪ P ∨ d ∈ S ∪ P := fun h1 h2 h3 =>
        (one ⟨h1, h2, h3⟩).imp Or.inr Or.inr
      have sec : ∀ {a b d m}, Mates x u a m → b ≠ u → d ≠ u → Orth x a b → Orth x a d → Orth x b d →
          a ∈ S ∪ P ∨ b ∈ S ∪ P ∨ d ∈ S ∪ P := by
        intro a b d m h bu du ab ad bd
        by_contra hn
        push Not at hn
        have nd : Needed x u S a := ⟨b, d, bu, du, ab, ad, bd, fun k => hn.2.1 (Or.inl k), fun k => hn.2.2 (Or.inl k)⟩
        exact hn.1 (Or.inr ⟨m, h, fun k => (H a m h).2.2 ⟨k, nd⟩, Or.inr (Or.inl nd)⟩)
      by_cases au : a = u
      · subst au; exact Or.inr (thr ab ad bd)
      by_cases bu : b = u
      · subst bu; exact (thr (orth_symm ab) bd ad).imp_right Or.inr
      by_cases du : d = u
      · subst du; exact (thr (orth_symm ad) (orth_symm bd) ab).imp_right Or.inl
      rcases ray_cases x u a with k | ⟨m, k⟩ | ka
      · exact absurd k au
      · exact sec k bu du ab ad bd
      rcases ray_cases x u b with k | ⟨m, k⟩ | kb
      · exact absurd k bu
      · have := sec k au du (orth_symm ab) bd ad; tauto
      rcases ray_cases x u d with k | ⟨m, k⟩ | kd
      · exact absurd k du
      · have := sec k au bu (orth_symm ad) (orth_symm bd) ab; tauto
      have := col_hit hS ka kb kd ab ad bd
      exact this.imp Or.inl (Or.imp Or.inl Or.inl)
    · rintro (h | h)
      · exact self_not_rest (hS.subset h)
      · obtain ⟨b, h, -⟩ := h; exact h.ne_left hx rfl
    · ext w
      constructor
      · rintro ⟨h | h, k⟩
        exacts [h, absurd k (Pnot h)]
      · exact fun h => ⟨Or.inl h, hS.subset h⟩

end LowMates
