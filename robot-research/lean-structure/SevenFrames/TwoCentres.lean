import SevenFrames.General

/-!
# Two rays that lie in two bases each: the geometric steps of sections 5 and 6 of 057e

* `shared_counts`: what the displayed pattern says about the shared ray and its mates, for the bases themselves.
* `two_centres` (section 5): bases `D 0, D 1` share `x`, bases `D 2, D 3` share `w`, there are four more bases, and all pairs except these
  two are disjoint and in contact; no mixed triple.  Then `x ⟂ w`.
* `four_contacts` (section 6): if `x` and `y` are not orthogonal and no ray of the four bases is orthogonal to both, one of the four cross
  pairs has no contact.
-/

open scoped InnerProductSpace
open TriangleRules BowTies

namespace SevenFrames

/-- The ray `v` is orthogonal to a ray of the base `B`. -/
def Meets (v : E) (B : Fin 3 → E) : Prop := ∃ c, ⟪v, B c⟫_ℝ = 0

/-- Two bases that are not the same have at most one common ray. -/
theorem shared_unique {A B : Fin 3 → E} (hA : IsBase A) (hB : IsBase B) (hne : ¬SameBase A B) {f g a b : Fin 3}
    (h : OnRay (A f) (B g)) (h' : OnRay (A a) (B b)) : a = f ∧ b = g := by
  have ha : a = f := by
    by_contra ha
    have hb : b ≠ g := by
      rintro rfl
      have h1 : ⟪A f, A a⟫_ℝ = 0 := hA.orth f a (Ne.symm ha)
      exact hA.ne_zero a (inner_self_eq_zero.1 ((h'.trans (h.symm (hA.ne_zero f))).orth h1))
    obtain ⟨c, hc1, hc2⟩ : ∃ c : Fin 3, c ≠ g ∧ c ≠ b := by clear * -; revert b g; decide
    exact mates_not_orth hA hB hne h ha hc1 (h'.orth (hB.orth b c (Ne.symm hc2)))
  refine ⟨ha, ?_⟩
  subst ha
  by_contra hb
  have h1 : ⟪B g, B b⟫_ℝ = 0 := hB.orth g b (Ne.symm hb)
  exact hB.ne_zero b (inner_self_eq_zero.1 (((h'.symm (hA.ne_zero _)).trans h).orth h1))

open Classical in
/-- **The shared ray handles exactly three of the five contacts, one mate the other two** (057e, introduction). -/
theorem shared_counts {B : Fin 7 → Fin 3 → E} {i₀ j₀ : Fin 7} (hB : ∀ i, IsBase (B i)) (hij : i₀ ≠ j₀)
    (hne : ¬SameBase (B i₀) (B j₀)) (hcon : ∀ i j, i ≠ j → ¬(i = i₀ ∧ j = j₀) → ¬(i = j₀ ∧ j = i₀) → Linked B i j)
    (hm : NoMixedTriple B) {a b : Fin 3} (hab : OnRay (B i₀ a) (B j₀ b)) :
    (Finset.univ.filter fun k => k ≠ i₀ ∧ k ≠ j₀ ∧ Meets (B i₀ a) (B k)).card = 3 ∧
      ∃ m, m ≠ a ∧ ∀ k, k ≠ i₀ → k ≠ j₀ → ¬Meets (B i₀ a) (B k) → Meets (B i₀ m) (B k) := by
  obtain ⟨σ, τ, hs, hc⟩ := sevenOnePair B i₀ j₀ hB hij (fun h => h a b hab) hne hcon hm
  have key : ∀ s o : Fin 7, ((s = 5 ∧ o = 6) ∨ (s = 6 ∧ o = 5)) → σ s = i₀ → σ o = j₀ →
      OnRay (B (σ s) (τ s 0)) (B (σ o) (τ o 0)) → (Finset.univ.filter fun k => k ≠ i₀ ∧ k ≠ j₀ ∧ Meets (B i₀ a) (B k)).card = 3 ∧
      ∃ m, m ≠ a ∧ ∀ k, k ≠ i₀ → k ≠ j₀ → ¬Meets (B i₀ a) (B k) → Meets (B i₀ m) (B k) := by
    rintro s o hso rfl rfl hray
    have ha : a = τ s 0 := (shared_unique (hB _) (hB _) hne hray hab).1
    subst ha
    have hc' : ∀ t, t ≠ s → t ≠ o → ⟪B (σ s) (τ s (shown s t)), B (σ t) (τ t (shown t s))⟫_ℝ = 0 := by
      intro t h1 h2
      refine hc s t (Ne.symm h1) ?_ ?_
      · rintro ⟨rfl, rfl⟩; rcases hso with h | h
        · exact h2 h.2.symm
        · exact absurd h.1 (by decide)
      · rintro ⟨rfl, rfl⟩; rcases hso with h | h
        · exact absurd h.1 (by decide)
        · exact h2 h.2.symm
    have hap : ∀ t, t ≠ s → t ≠ o → Apart (B (σ s)) (B (σ t)) := by
      intro t h1 h2
      exact (hcon _ _ (fun h => h1 (σ.injective h).symm) (fun h => h2 (σ.injective h.2)) (fun h => h1 (σ.injective h.2))).1
    have h01 : ∀ t, t ≠ s → t ≠ o → (shown s t = 0 ∧ t.val < 3) ∨ (shown s t = 1 ∧ ¬t.val < 3) := by
      rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hso3 : ¬s.val < 3 ∧ ¬o.val < 3 := by rcases hso with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hvia : ∀ t, t ≠ s → t ≠ o → (Meets (B (σ s) (τ s 0)) (B (σ t)) ↔ t.val < 3) := by
      intro t h1 h2
      have h3 := hc' t h1 h2
      rcases h01 t h1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · rw [h4] at h3; exact ⟨fun _ => h5, fun _ => ⟨_, h3⟩⟩
      · rw [h4] at h3
        refine ⟨fun ⟨c, hc⟩ => ?_, fun h => absurd h h5⟩
        have := (contact_unique (hB _) (hB _) (hap t h1 h2) hc h3).1
        exact absurd ((τ s).injective this) (by decide)
    constructor
    · have : (Finset.univ.filter fun k => k ≠ σ s ∧ k ≠ σ o ∧ Meets (B (σ s) (τ s 0)) (B k)) =
          (Finset.univ.filter fun t : Fin 7 => t.val < 3).image σ := by
        ext k
        obtain ⟨t, rfl⟩ := σ.surjective k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨t, (hvia t (fun h => h1 (by rw [h])) (fun h => h2 (by rw [h]))).1 h3, rfl⟩
        · rintro ⟨u, hu, h⟩
          obtain rfl := σ.injective h
          have h1 : u ≠ s := by rintro rfl; exact hso3.1 hu
          have h2 : u ≠ o := by rintro rfl; exact hso3.2 hu
          exact ⟨fun h => h1 (σ.injective h), fun h => h2 (σ.injective h), (hvia u h1 h2).2 hu⟩
      rw [this, Finset.card_image_of_injective _ σ.injective]
      decide
    · refine ⟨τ s 1, fun h => absurd ((τ s).injective h) (by decide), fun k h1 h2 h3 => ?_⟩
      obtain ⟨t, rfl⟩ := σ.surjective k
      have g1 : t ≠ s := fun h => h1 (by rw [h])
      have g2 : t ≠ o := fun h => h2 (by rw [h])
      rw [hvia t g1 g2] at h3
      have h4 := hc' t g1 g2
      rcases h01 t g1 g2 with ⟨-, h5⟩ | ⟨h5, -⟩
      · exact absurd h5 h3
      · rw [h5] at h4; exact ⟨_, h4⟩
  -- the pair 5, 6 is the pair `i₀, j₀`
  have hpair : (σ 5 = i₀ ∧ σ 6 = j₀) ∨ (σ 5 = j₀ ∧ σ 6 = i₀) := by
    by_contra h
    rw [not_or] at h
    exact (hcon (σ 5) (σ 6) (fun h => absurd (σ.injective h) (by decide)) h.1 h.2).1 _ _ hs
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key 5 6 (Or.inl ⟨rfl, rfl⟩) h1 h2 hs
  · exact key 6 5 (Or.inr ⟨rfl, rfl⟩) h2 h1 (hs.symm ((hB _).ne_zero _))

/-- Eight bases: `D 0, D 1` share a ray, `D 2, D 3` share a ray, all other pairs are disjoint and in contact. -/
structure TwoPairs (D : Fin 8 → Fin 3 → E) (a0 a1 b2 b3 : Fin 3) : Prop where
  base : ∀ i, IsBase (D i)
  mixed : NoMixedTriple D
  x : OnRay (D 0 a0) (D 1 a1)
  w : OnRay (D 2 b2) (D 3 b3)
  ne01 : ¬SameBase (D 0) (D 1)
  ne23 : ¬SameBase (D 2) (D 3)
  linked : ∀ i j, i ≠ j → ¬(i = 0 ∧ j = 1) → ¬(i = 1 ∧ j = 0) → ¬(i = 2 ∧ j = 3) → ¬(i = 3 ∧ j = 2) → Linked D i j

variable {D : Fin 8 → Fin 3 → E} {a0 a1 b2 b3 : Fin 3}

open Classical in
/-- The seven bases without number 3 (or 2): counts for `D 0`. -/
lemma TwoPairs.seven (h : TwoPairs D a0 a1 b2 b3) (e : Fin 8) (he : e = 2 ∨ e = 3) :
    (if Meets (D 0 a0) (D e) then 1 else 0) + (if Meets (D 0 a0) (D 4) then 1 else 0) + (if Meets (D 0 a0) (D 5) then 1 else 0) +
      (if Meets (D 0 a0) (D 6) then 1 else 0) + (if Meets (D 0 a0) (D 7) then 1 else 0) = 3 ∧
    ∃ m, m ≠ a0 ∧ ∀ k, k = e ∨ 4 ≤ k → ¬Meets (D 0 a0) (D k) → Meets (D 0 m) (D k) := by
  let g : Fin 7 → Fin 8 := ![0, 1, e, 4, 5, 6, 7]
  have hg : ∀ i j : Fin 7, i ≠ j → ¬(i = 0 ∧ j = 1) → ¬(i = 1 ∧ j = 0) → g i ≠ g j ∧ ¬(g i = 0 ∧ g j = 1) ∧ ¬(g i = 1 ∧ g j = 0) ∧
      ¬(g i = 2 ∧ g j = 3) ∧ ¬(g i = 3 ∧ g j = 2) := by
    rcases he with rfl | rfl <;> decide
  have h1 := shared_counts (B := fun i => D (g i)) (i₀ := 0) (j₀ := 1) (fun i => h.base _) (by decide) h.ne01
    (fun i j h1 h2 h3 => by
      obtain ⟨a, b, c, d, e⟩ := hg i j h1 h2 h3
      exact h.linked _ _ a b c d e)
    (fun i j k => h.mixed _ _ _) (a := a0) (b := a1) h.x
  obtain ⟨h1, m, hm, h2⟩ := h1
  constructor
  · rw [Finset.card_filter, Fin.sum_univ_seven] at h1
    simpa [g] using h1
  · refine ⟨m, hm, fun k hk hn => ?_⟩
    have : ∃ i : Fin 7, i ≠ 0 ∧ i ≠ 1 ∧ g i = k := by
      rcases hk with rfl | hk
      · exact ⟨2, by decide, by decide, rfl⟩
      · have : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by clear * - hk; revert k; decide
        rcases this with rfl | rfl | rfl | rfl
        exacts [⟨3, by decide, by decide, rfl⟩, ⟨4, by decide, by decide, rfl⟩, ⟨5, by decide, by decide, rfl⟩,
          ⟨6, by decide, by decide, rfl⟩]
    obtain ⟨i, i0, i1, rfl⟩ := this
    exact h2 i i0 i1 hn

/-- A ray of `D 0` that meets `D 2` and `D 3` is orthogonal to their common ray. -/
lemma TwoPairs.common (h : TwoPairs D a0 a1 b2 b3) {m : Fin 3} (h2 : Meets (D 0 m) (D 2)) (h3 : Meets (D 0 m) (D 3)) :
    ⟪D 0 m, D 2 b2⟫_ℝ = 0 := by
  obtain ⟨c, hc⟩ := h2
  obtain ⟨c', hc'⟩ := h3
  have := (shared_equiv (h.base 2) (h.base 3) (h.base 0) h.ne23 (h.linked 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1
    (h.linked 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).1 h.w hc hc').2.2 rfl
  rwa [← this]

/-- One half of the argument of section 5. -/
lemma TwoPairs.half (h : TwoPairs D a0 a1 b2 b3) : ⟪D 0 a0, D 2 b2⟫_ℝ = 0 ∨ ∃ m, m ≠ a0 ∧ ⟪D 0 m, D 2 b2⟫_ℝ = 0 := by
  classical
  obtain ⟨c2, m, hm, h2⟩ := h.seven 2 (Or.inl rfl)
  obtain ⟨c3, m', hm', h3⟩ := h.seven 3 (Or.inr rfl)
  by_cases v2 : Meets (D 0 a0) (D 2)
  · have v3 : Meets (D 0 a0) (D 3) := by
      by_contra v3
      rw [ite_eq_left v2] at c2; rw [ite_eq_right v3] at c3; omega
    exact Or.inl (h.common v2 v3)
  · have v3 : ¬Meets (D 0 a0) (D 3) := by
      intro v3
      rw [ite_eq_right v2] at c2; rw [ite_eq_left v3] at c3; omega
    right
    obtain ⟨k, hk, hv⟩ : ∃ k : Fin 8, 4 ≤ k ∧ ¬Meets (D 0 a0) (D k) := by
      by_contra hn
      push Not at hn
      rw [ite_eq_right v2, ite_eq_left (hn 4 (by decide)), ite_eq_left (hn 5 (by decide)), ite_eq_left (hn 6 (by decide)),
        ite_eq_left (hn 7 (by decide))] at c2
      omega
    obtain ⟨c, hc⟩ := h2 k (Or.inr hk) hv
    obtain ⟨c', hc'⟩ := h3 k (Or.inr hk) hv
    have hk0 : Apart (D 0) (D k) := by
      refine (h.linked 0 k ?_ ?_ ?_ ?_ ?_).1 <;> clear * - hk <;> revert k <;> decide
    obtain rfl := (contact_unique (h.base 0) (h.base k) hk0 hc hc').1
    exact ⟨m, hm, h.common (h2 2 (Or.inl rfl) v2) (h3 3 (Or.inl rfl) v3)⟩

/-- `D 0` and `D 1` exchanged. -/
lemma TwoPairs.swap (h : TwoPairs D a0 a1 b2 b3) : TwoPairs (fun i => D (Equiv.swap 0 1 i)) a1 a0 b2 b3 where
  base := fun i => h.base _
  mixed := fun i j k => h.mixed _ _ _
  x := h.x.symm ((h.base 0).ne_zero _)
  w := h.w
  ne01 := by
    intro h'
    refine h.ne01 fun x => ?_
    have h' : ∀ a, ∃ b, OnRay (D 1 a) (D 0 b) := h'
    choose g hg using h'
    have ginj : Function.Injective g := by
      intro y z hyz
      by_contra hy
      have h1 := (h.base 1).orth y z hy
      have h3 := (hg z).symm ((h.base 1).ne_zero z)
      rw [← hyz] at h3
      have h4 := ((hg y).trans h3).orth ((h.base 1).orth z y (Ne.symm hy))
      exact (h.base 1).ne_zero y (inner_self_eq_zero.1 h4)
    obtain ⟨y, rfl⟩ := (Finite.injective_iff_surjective.1 ginj) x
    exact ⟨y, (hg y).symm ((h.base 1).ne_zero y)⟩
  ne23 := h.ne23
  linked := by
    intro i j h1 h2 h3 h4 h5
    have : ∀ i j : Fin 8, i ≠ j → ¬(i = 0 ∧ j = 1) → ¬(i = 1 ∧ j = 0) → ¬(i = 2 ∧ j = 3) → ¬(i = 3 ∧ j = 2) →
        Equiv.swap (0 : Fin 8) 1 i ≠ Equiv.swap (0 : Fin 8) 1 j ∧ ¬(Equiv.swap (0 : Fin 8) 1 i = 0 ∧ Equiv.swap (0 : Fin 8) 1 j = 1) ∧
        ¬(Equiv.swap (0 : Fin 8) 1 i = 1 ∧ Equiv.swap (0 : Fin 8) 1 j = 0) ∧ ¬(Equiv.swap (0 : Fin 8) 1 i = 2 ∧ Equiv.swap (0 : Fin 8) 1 j = 3) ∧
        ¬(Equiv.swap (0 : Fin 8) 1 i = 3 ∧ Equiv.swap (0 : Fin 8) 1 j = 2) := by
      intro i j a b c d e
      have s0 : ∀ i : Fin 8, (Equiv.swap (0 : Fin 8) 1 i = 0 → i = 1) ∧ (Equiv.swap (0 : Fin 8) 1 i = 1 → i = 0) := by decide +kernel
      have s2 : ∀ i : Fin 8, (Equiv.swap (0 : Fin 8) 1 i = 2 → i = 2) ∧ (Equiv.swap (0 : Fin 8) 1 i = 3 → i = 3) := by decide +kernel
      exact ⟨fun h => a ((Equiv.swap (0 : Fin 8) 1).injective h), fun h => c ⟨(s0 i).1 h.1, (s0 j).2 h.2⟩, fun h => b ⟨(s0 i).2 h.1, (s0 j).1 h.2⟩,
        fun h => d ⟨(s2 i).1 h.1, (s2 j).2 h.2⟩, fun h => e ⟨(s2 i).2 h.1, (s2 j).1 h.2⟩⟩
    obtain ⟨a, b, c, d, e⟩ := this i j h1 h2 h3 h4 h5
    exact h.linked _ _ a b c d e

/-- **Section 5**: two pairs of bases with common rays `x = D 0 a0` and `w = D 2 b2`, four more bases, everything else disjoint and in contact:
then `x ⟂ w`. -/
theorem two_centres (h : TwoPairs D a0 a1 b2 b3) : ⟪D 0 a0, D 2 b2⟫_ℝ = 0 := by
  rcases h.half with h1 | ⟨m, hm, h1⟩
  · exact h1
  rcases h.swap.half with h2 | ⟨m', hm', h2⟩
  · exact h.x.orth h2
  exfalso
  have h2 : ⟪D 1 m', D 2 b2⟫_ℝ = 0 := h2
  have hne : ∀ r : ℝ, D 1 m' ≠ r • D 0 m := fun r hr =>
    hm (shared_unique (h.base 0) (h.base 1) h.ne01 h.x (OnRay.symm ((h.base 1).ne_zero m') ⟨r, hr⟩)).1
  have h3 : ⟪D 0 a0, D 0 m⟫_ℝ = 0 := (h.base 0).orth _ _ (Ne.symm hm)
  have h4 : ⟪D 0 a0, D 1 m'⟫_ℝ = 0 := h.x.orth ((h.base 1).orth _ _ (Ne.symm hm'))
  exact ((h.linked 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)).1.symm (h.base 2)) b2 a0
    (perp_unique ((h.base 0).ne_zero m) ((h.base 0).ne_zero a0) hne h3 h4 (sym0 h1) (sym0 h2))

/-- **Section 6, first step**: `A 0, A 1` share `x`, `B 0, B 1` share `y`, no ray of `A i` is a ray of `B j`, `x` and `y` are not orthogonal, and no ray of
the four bases is orthogonal to both.  Then some `A i` has no contact with some `B j`. -/
theorem four_contacts {A B : Fin 2 → Fin 3 → E} (hA : ∀ i, IsBase (A i)) (hB : ∀ i, IsBase (B i)) (nA : ¬SameBase (A 0) (A 1))
    (nB : ¬SameBase (B 0) (B 1)) {a b : Fin 2 → Fin 3} {x y : E} (hx : ∀ i, OnRay (A i (a i)) x) (hy : ∀ i, OnRay (B i (b i)) y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hap : ∀ i j, Apart (A i) (B j)) (hxy : ⟪x, y⟫_ℝ ≠ 0)
    (hA' : ∀ i s, ¬(⟪A i s, x⟫_ℝ = 0 ∧ ⟪A i s, y⟫_ℝ = 0)) (hB' : ∀ i s, ¬(⟪B i s, x⟫_ℝ = 0 ∧ ⟪B i s, y⟫_ℝ = 0)) :
    ∃ i j, ¬InContact (A i) (B j) := by
  by_contra hn
  push Not at hn
  have hx' : ∀ i, OnRay x (A i (a i)) := fun i => (hx i).symm ((hA i).ne_zero _)
  have hy' : ∀ i, OnRay y (B i (b i)) := fun i => (hy i).symm ((hB i).ne_zero _)
  choose s t hst using hn
  -- all contacts are between mates
  have hs : ∀ i j, s i j ≠ a i := by
    intro i j h
    have h1 := hst i j
    rw [h] at h1
    have h2 : ⟪x, B j (t i j)⟫_ℝ = 0 := (hx' i).orth h1
    by_cases h3 : t i j = b j
    · rw [h3] at h2; exact hxy (sym0 ((hy' j).orth (sym0 h2)))
    · exact hB' j _ ⟨sym0 h2, sym0 ((hy' j).orth ((hB j).orth _ _ (Ne.symm h3)))⟩
  have ht : ∀ i j, t i j ≠ b j := by
    intro i j h
    have h1 := hst i j
    rw [h] at h1
    have h2 : ⟪y, A i (s i j)⟫_ℝ = 0 := (hy' j).orth (sym0 h1)
    exact hA' i _ ⟨sym0 ((hx' i).orth ((hA i).orth _ _ (Ne.symm (hs i j)))), sym0 h2⟩
  have sA : OnRay (A 0 (a 0)) (A 1 (a 1)) := (hx 0).trans (hx' 1)
  have sB : OnRay (B 0 (b 0)) (B 1 (b 1)) := (hy 0).trans (hy' 1)
  -- different mates for the two bases on the other side
  have hs' : ∀ i, s i 0 ≠ s i 1 := by
    intro i h
    have := (shared_equiv (hB 0) (hB 1) (hA i) nB (hap i 0) (hap i 1) sB (hst i 0) (hst i 1)).2.2 h
    exact ht i 0 this
  have ht' : ∀ j, t 0 j ≠ t 1 j := by
    intro j h
    have := (shared_equiv (hA 0) (hA 1) (hB j) nA ((hap 0 j).symm (hB j)) ((hap 1 j).symm (hB j)) sA (sym0 (hst 0 j)) (sym0 (hst 1 j))).2.2 h
    exact hs 0 j this
  have oA : ∀ i j, ⟪x, A i (s i j)⟫_ℝ = 0 := fun i j => (hx' i).orth ((hA i).orth _ _ (Ne.symm (hs i j)))
  have oB : ∀ i j, ⟪y, B j (t i j)⟫_ℝ = 0 := fun i j => (hy' j).orth ((hB j).orth _ _ (Ne.symm (ht i j)))
  obtain ⟨r, hr⟩ := four_arms (c := x) (a := A 0 (s 0 0)) (a' := A 0 (s 0 1)) (b := A 1 (s 1 0)) (b' := A 1 (s 1 1)) (f := y)
    (d := B 0 (t 0 0)) (d' := B 0 (t 1 0)) (e := B 1 (t 0 1)) (e' := B 1 (t 1 1)) hx0 ((hA 0).ne_zero _) ((hA 0).ne_zero _)
    ((hA 1).ne_zero _) ((hA 1).ne_zero _) hy0 ((hB 0).ne_zero _) ((hB 0).ne_zero _) ((hB 1).ne_zero _)
    (oA 0 0) (oA 0 1) ((hA 0).orth _ _ (hs' 0)) (oA 1 0) (oA 1 1) ((hA 1).orth _ _ (hs' 1))
    (oB 0 0) (oB 1 0) ((hB 0).orth _ _ (ht' 0)) (sym0 (oB 0 1)) (sym0 (oB 1 1)) ((hB 1).orth _ _ (ht' 1))
    (sym0 (hst 0 0)) (sym0 (hst 0 1)) (sym0 (hst 1 0)) (sym0 (hst 1 1))
  exact ht 1 0 (shared_unique (hB 0) (hB 1) nB sB (OnRay.symm ((hB 1).ne_zero _) ⟨r, hr⟩)).1

end SevenFrames
