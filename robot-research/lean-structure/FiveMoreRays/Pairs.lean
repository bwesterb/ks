import FiveMoreRays.Start

/-! # Facts 1 and 2 of the text, read off the list of colourings -/

open scoped InnerProductSpace
open TriangleRules BowTies ThreeOnAPlane

namespace FiveMoreRays.Machine

/-- The colourings in which a pair of rays is 11. -/
def pr (S : Sy) (a b : ℕ) : ℕ := Nat.land (col S.C a) (col S.C b)

/-- The finite form: a colouring with a 0 in both pairs; and the same with `u` at 0, unless `u` and `h` can both be 0. -/
structure PairsOK (S : Sy) : Prop where
  both : ∀ a < S.n, ∀ a' < a, ∀ b < S.n, ∀ b' < b, Nat.beq (Nat.lor (pr S a a') (pr S b b')) (low S.nc) = false
  pres : ∀ u < S.n, ∀ h < S.n, Nat.beq (Nat.land (col S.NC u) (col S.NC h)) 0 = false ∨
    ∀ a < S.n, ∀ a' < a, h = a ∨ h = a' ∨ ∀ b < S.n, ∀ b' < b, h = b ∨ h = b' ∨
      Nat.beq (clr (col S.NC u) (Nat.lor (pr S a a') (pr S b b'))) 0 = false

theorem twoPairs_of {S : Sy} {adj : ℕ → ℕ → Bool} (h : SyOK S adj) (hp : PairsOK S) {Y : Type} {y : Y → E} {l : ℕ → Y}
    (linj : Set.InjOn l (Set.Iio S.n)) (ha : ∀ i < S.n, ∀ j < S.n, Orth y (l i) (l j) ↔ adj i j = true) : TwoPairs y (TS l S.n) := by
  have good : ∀ c < S.nc, IsColouring y (TS l S.n) {x | ∃ i < S.n, l i = x ∧ (col S.C i).testBit c = true} := by
    intro c hc
    have g : Good S y l S.n c := by
      constructor
      · intro i hi j hj v1 v2 o
        rw [vl_S hi, Nat.mod_eq_of_lt hc] at v1
        rw [vl_S hj, Nat.mod_eq_of_lt hc] at v2
        have := h.ind c hc i hi j hj ((ha i hi j hj).1 o)
        rw [v1, v2] at this; exact absurd this (by decide)
      · intro i hi j hj t ht o1 o2 o3
        rw [vl_S hi, vl_S hj, vl_S ht, Nat.mod_eq_of_lt hc]
        have := h.met i hi j hj ((ha i hi j hj).1 o1) t ht ((ha i hi t ht).1 o2) ((ha j hj t ht).1 o3) c hc
        rwa [Bool.or_eq_true, Bool.or_eq_true, or_assoc] at this
    have := g.isCol
    convert this using 1
    ext x; constructor
    · rintro ⟨i, hi, e, v⟩; exact ⟨i, hi, e, by rw [vl_S hi, Nat.mod_eq_of_lt hc]; exact v⟩
    · rintro ⟨i, hi, e, v⟩; exact ⟨i, hi, e, by rwa [vl_S hi, Nat.mod_eq_of_lt hc] at v⟩
  have off : ∀ {c i}, i < S.n → (col S.C i).testBit c = false → l i ∉ {x | ∃ i < S.n, l i = x ∧ (col S.C i).testBit c = true} := by
    rintro c i hi v ⟨j, hj, e, v'⟩
    rw [linj hj hi e, v] at v'; exact absurd v' (by simp)
  have offp : ∀ {c a a'}, a < S.n → a' < S.n → (pr S a a').testBit c = false →
      l a ∉ {x | ∃ i < S.n, l i = x ∧ (col S.C i).testBit c = true} ∨ l a' ∉ {x | ∃ i < S.n, l i = x ∧ (col S.C i).testBit c = true} := by
    intro c a a' h1 h2 v
    rw [pr, tb_land, Bool.and_eq_false_iff] at v
    exact v.imp (off h1) (off h2)
  have prs : ∀ a a', pr S a a' = pr S a' a := fun a a' => Nat.land_comm _ _
  have prlt : ∀ a < S.n, ∀ a', ∀ t, (pr S a a').testBit t = true → t < S.nc := by
    intro a ha a' t ht
    rw [pr, tb_land, Bool.and_eq_true] at ht
    exact tb_colC h ha ht.1
  constructor
  · rintro _ ⟨a, h1, rfl⟩ _ ⟨a', h2, rfl⟩ _ ⟨b, h3, rfl⟩ _ ⟨b', h4, rfl⟩ n1 n2
    have key : Nat.beq (Nat.lor (pr S a a') (pr S b b')) (low S.nc) = false := by
      have n1 : a ≠ a' := fun e => n1 (e ▸ rfl)
      have n2 : b ≠ b' := fun e => n2 (e ▸ rfl)
      rcases lt_or_gt_of_ne n1 with q | q <;> rcases lt_or_gt_of_ne n2 with r | r
      · rw [prs a, prs b]; exact hp.both a' h2 a q b' h4 b r
      · rw [prs a]; exact hp.both a' h2 a q b h3 b' r
      · rw [prs b]; exact hp.both a h1 a' q b' h4 b r
      · exact hp.both a h1 a' q b h3 b' r
    obtain ⟨c, hc, hcc⟩ : ∃ c < S.nc, (Nat.lor (pr S a a') (pr S b b')).testBit c = false := by
      by_contra hh
      push Not at hh
      have : Nat.lor (pr S a a') (pr S b b') = low S.nc := by
        apply Nat.eq_of_testBit_eq
        intro t
        rw [tb_low]
        by_cases ht : t < S.nc
        · rw [Bool.eq_true_of_not_eq_false (hh t ht), decide_eq_true ht]
        · simp only [ht, decide_false]
          rw [tb_lor, Bool.or_eq_false_iff]
          exact ⟨by by_contra hx; exact ht (prlt a h1 a' t (by simpa using hx)), by by_contra hx; exact ht (prlt b h3 b' t (by simpa using hx))⟩
      rw [this] at key
      have k2 : Nat.beq (low S.nc) (low S.nc) = true := by rw [Nat.beq_eq]
      rw [k2] at key; exact absurd key (by simp)
    rw [tb_lor, Bool.or_eq_false_iff] at hcc
    exact ⟨_, good c hc, offp h1 h2 hcc.1, offp h3 h4 hcc.2⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨k, hk, rfl⟩ _ ⟨a, h1, rfl⟩ _ ⟨a', h2, rfl⟩ _ ⟨b, h3, rfl⟩ _ ⟨b', h4, rfl⟩ n1 n2 m1 m2 m3 m4
    have nn : ∀ {i c}, i < S.n → (col S.NC i).testBit c = true → c < S.nc ∧ (col S.C i).testBit c = false := by
      intro i c hi hc
      have hlt := h.colNClt i hi c hc
      have := h.colNC i hi c hlt
      rw [hc] at this
      exact ⟨hlt, by simpa using this⟩
    rcases hp.pres u hu k hk with q | q
    · obtain ⟨c, hc⟩ := beq0'.1 q
      rw [tb_land, Bool.and_eq_true] at hc
      exact ⟨_, good c (nn hu hc.1).1, off hu (nn hu hc.1).2, Or.inl (off hk (nn hk hc.2).2)⟩
    · have n1 : a ≠ a' := fun e => n1 (e ▸ rfl)
      have n2 : b ≠ b' := fun e => n2 (e ▸ rfl)
      have m1 : k ≠ a := fun e => m1 (e ▸ rfl)
      have m2 : k ≠ a' := fun e => m2 (e ▸ rfl)
      have m3 : k ≠ b := fun e => m3 (e ▸ rfl)
      have m4 : k ≠ b' := fun e => m4 (e ▸ rfl)
      have key : Nat.beq (clr (col S.NC u) (Nat.lor (pr S a a') (pr S b b'))) 0 = false := by
        rcases lt_or_gt_of_ne n1 with r | r <;> rcases lt_or_gt_of_ne n2 with s | s
        · rw [prs a, prs b]
          exact (((q a' h2 a r).resolve_left m2).resolve_left m1 b' h4 b s |>.resolve_left m4).resolve_left m3
        · rw [prs a]
          exact (((q a' h2 a r).resolve_left m2).resolve_left m1 b h3 b' s |>.resolve_left m3).resolve_left m4
        · rw [prs b]
          exact (((q a h1 a' r).resolve_left m1).resolve_left m2 b' h4 b s |>.resolve_left m4).resolve_left m3
        · exact (((q a h1 a' r).resolve_left m1).resolve_left m2 b h3 b' s |>.resolve_left m3).resolve_left m4
      obtain ⟨c, hc⟩ := beq0'.1 key
      rw [tb_clr, Bool.and_eq_true, Bool.not_eq_true', tb_lor, Bool.or_eq_false_iff] at hc
      exact ⟨_, good c (nn hu hc.1).1, off hu (nn hu hc.1).2, Or.inr ⟨offp h1 h2 hc.2.1, offp h3 h4 hc.2.2⟩⟩

end FiveMoreRays.Machine
