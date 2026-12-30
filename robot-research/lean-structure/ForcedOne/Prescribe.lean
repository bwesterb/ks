import ForcedOne.Vectors
import EighteenActive.OneMore

/-! # Colourings with the state at 0 and one more ray at 0 (math-model 037)

`u` is a ray at a right angle to the state `p`.  To give it a 0, the direction `m` at right angles to `p` and
`u` gets a 1, whether there is a ray in that direction or not. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive SeventeenActive EighteenActive

namespace ForcedOne

variable {V : Type} {x : V → E} {p : E}

/-- `SeventeenActive.ZeroV.colouring` with one more conclusion: a horizontal ray at a right angle to a chosen
horizontal direction gets a 0, also when that direction is not a ray. -/
theorem zeroV_colouring {S K : Set E} (h : ZeroV x p S K) (h0 : ∀ v, x v ≠ 0)
    (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (hK : ∀ k ∈ K, k ≠ 0) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧
      ∀ v ∈ c, ⟪x v, p⟫_ℝ = 0 → ∀ k ∈ K, ⟪x v, k⟫_ℝ ≠ 0 := by
  classical
  have hp0 := h.state
  let H : V → Prop := fun w => ⟪x w, p⟫_ℝ = 0
  let S' : V → Prop := fun w => ∃ k ∈ S, Dir (x w) k
  let G : V → Prop := fun w => (∀ s ∈ S, ⟪x w, s⟫_ℝ ≠ 0) ∧ ∀ k ∈ K, ⟪x w, k⟫_ℝ ≠ 0
  have mate' : ∀ a b b', H a → H b → H b' → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x b'⟫_ℝ = 0 → b' = b := by
    intro a b b' ha hb hb' h1 h2
    exact (not_dir hn (dir_perp (h0 a) hp0 ha (h0 b') (h0 b) (symm0 h2) hb' (symm0 h1) hb)).symm
  -- a horizontal ray in a chosen direction is good
  have kg : ∀ w, (∃ k ∈ K, Dir (x w) k) → G w := by
    rintro w ⟨k, hk, d⟩
    refine ⟨fun s hs e => h.sk s hs k hk ((d.zero_iff _).1 e), fun m hm e => ?_⟩
    have e := (d.zero_iff _).1 e
    by_cases hd : Dir m k
    · obtain ⟨r, hr, rfl⟩ := hd
      rw [real_inner_smul_right] at e
      exact inner_self_ne_zero.2 (d.ne (h0 w)) ((mul_eq_zero.1 e).resolve_left hr)
    · exact h.kk k hk m hm hd e
  -- in the plane: `a ⟂ k` and `a ⟂ b` put `b` on the line of `k`
  have turn : ∀ a b k, H a → H b → k ∈ K → k ≠ 0 → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, k⟫_ℝ = 0 → Dir (x b) k := by
    intro a b k ha hb hk k0 hab hak
    exact dir_perp (h0 a) hp0 ha (h0 b) k0 (symm0 hab) hb (symm0 hak) (h.hor k hk)
  have good : ∀ a b, H a → H b → ⟪x a, x b⟫_ℝ = 0 → G a ∨ G b := by
    intro a b ha hb hab
    by_contra hh
    obtain ⟨hna, hnb⟩ := not_or.1 hh
    have ka : ∀ k ∈ K, ⟪x a, k⟫_ℝ ≠ 0 := fun k hk e =>
      hnb (kg b ⟨k, hk, turn a b k ha hb hk (hK k hk) hab e⟩)
    have kb : ∀ k ∈ K, ⟪x b, k⟫_ℝ ≠ 0 := fun k hk e =>
      hna (kg a ⟨k, hk, turn b a k hb ha hk (hK k hk) (symm0 hab) e⟩)
    obtain ⟨s, hs, h1⟩ : ∃ s ∈ S, ⟪x a, s⟫_ℝ = 0 := by
      by_contra hc; push Not at hc; exact hna ⟨hc, ka⟩
    obtain ⟨s', hs', h2⟩ : ∃ s ∈ S, ⟪x b, s⟫_ℝ = 0 := by
      by_contra hc; push Not at hc; exact hnb ⟨hc, kb⟩
    exact h.blocked s hs s' hs' _ _ (h0 a) (h0 b) ha hb h1 h2 hab
  let P : V → Prop := fun w => H w ∧ G w ∧ ∀ w', H w' → ⟪x w, x w'⟫_ℝ = 0 → G w' → WellOrderingRel w w'
  have pp : ∀ a b, a ≠ b → P a → P b → ⟪x a, x b⟫_ℝ ≠ 0 := by
    rintro a b hab ⟨ha, ga, ha'⟩ ⟨hb, gb, hb'⟩ e
    exact asymm_of WellOrderingRel (ha' b hb e gb) (hb' a ha (symm0 e) ga)
  have hit : ∀ a b, H a → H b → ⟪x a, x b⟫_ℝ = 0 → P a ∨ P b := by
    intro a b ha hb hab
    have ma : ∀ w', H w' → ⟪x a, x w'⟫_ℝ = 0 → w' = b := fun w' hw h1 => mate' a b w' ha hb hw hab h1
    have mb : ∀ w', H w' → ⟪x b, x w'⟫_ℝ = 0 → w' = a :=
      fun w' hw h1 => mate' b a w' hb ha hw (symm0 hab) h1
    have hne : a ≠ b := by rintro rfl; exact h0 a (inner_self_eq_zero.1 hab)
    by_cases hga : G a
    · by_cases hgb : G b
      · rcases trichotomous_of WellOrderingRel a b with hlt | e | hlt
        · exact Or.inl ⟨ha, hga, fun w' hw h1 _ => by rw [ma w' hw h1]; exact hlt⟩
        · exact absurd e hne
        · exact Or.inr ⟨hb, hgb, fun w' hw h1 _ => by rw [mb w' hw h1]; exact hlt⟩
      · exact Or.inl ⟨ha, hga, fun w' hw h1 g => absurd (ma w' hw h1 ▸ g) hgb⟩
    · exact Or.inr ⟨hb, (good a b ha hb hab).resolve_left hga,
        fun w' hw h1 g => absurd (mb w' hw h1 ▸ g) hga⟩
  -- a chosen horizontal direction with a ray on it gets a 1
  have kp : ∀ w, (∃ k ∈ K, Dir (x w) k) → P w := by
    rintro w ⟨k, hk, d⟩
    have hw : H w := (d.zero_iff _).2 (h.hor k hk)
    exact ⟨hw, kg w ⟨k, hk, d⟩, fun w' _ h1 g => absurd (symm0 ((d.zero_iff _).1 h1)) (g.2 k hk)⟩
  have two : ∀ a b d, Active x p b → Active x p d → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x d⟫_ℝ = 0 →
      ⟪x b, x d⟫_ℝ = 0 → ∃ v, (v = a ∨ v = b ∨ v = d) ∧ (S' v ∨ P v) := by
    intro a b d hb hd hab had hbd
    obtain ⟨v, hv, u, hu | hu, du⟩ := h.cover a b d hb hd hab had hbd
    · exact ⟨v, hv, Or.inl ⟨u, hu, du⟩⟩
    · exact ⟨v, hv, Or.inr (kp v ⟨u, hu, du⟩)⟩
  refine ⟨{w | S' w ∨ P w}, ?_, ?_, ?_⟩
  · rintro a (⟨s, hs, d⟩ | ha) b (⟨s', hs', d'⟩ | hb) hab
    · intro h0
      by_cases e : Dir s' s
      · exact hab (not_dir hn (Dir.trans (Dir.trans d' e) (Dir.symm d)))
      · exact h.ss s hs s' hs' e ((d.inner d').1 h0)
    · exact fun h0 => hb.2.1.1 s hs (symm0 ((d.zero_iff _).1 h0))
    · exact fun h0 => ha.2.1.1 s' hs' (symm0 ((d'.zero_iff _).1 (symm0 h0)))
    · exact pp a b hab ha hb
  · rintro t ⟨h3, ht⟩
    by_contra hno
    push Not at hno
    have o : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → ⟪x a, x b⟫_ℝ = 0 := ht
    -- not two horizontal rays
    have hor2 : ∀ a ∈ t, ∀ b ∈ t, a ≠ b → H a → H b → False := by
      intro a ha b hb hab h1 h2
      rcases hit a b h1 h2 (o a ha b hb hab) with g | g
      exacts [hno a ha (Or.inr g), hno b hb (Or.inr g)]
    have line : ∀ a b, (∃ r : ℝ, x a = r • p) → ⟪x a, x b⟫_ℝ = 0 → H b := by
      rintro a b ⟨r, e⟩ h1
      have hr : r ≠ 0 := by rintro rfl; exact h0 a (by rw [e, zero_smul])
      rw [e, real_inner_smul_left] at h1
      exact symm0 ((mul_eq_zero.1 h1).resolve_left hr)
    have act2 : ∀ a ∈ t, ∀ b ∈ t, ∀ d ∈ t, a ≠ b → a ≠ d → b ≠ d → ¬H b → ¬H d → False := by
      intro a ha b hb d hd hab had hbd nb nd
      have act : ∀ e ∈ t, ¬H e → Active x p e := by
        intro e he hne
        refine ⟨hne, fun r er => ?_⟩
        by_cases eb : e = b
        · subst eb; exact nd (line e d ⟨r, er⟩ (o _ he _ hd hbd))
        · exact nb (line e b ⟨r, er⟩ (o _ he _ hb eb))
      obtain ⟨v, hv, hg⟩ := two a b d (act b hb nb) (act d hd nd) (o _ ha _ hb hab) (o _ ha _ hd had)
        (o _ hb _ hd hbd)
      rcases hv with rfl | rfl | rfl
      exacts [hno v ha hg, hno v hb hg, hno v hd hg]
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 h3
    have mu : u ∈ ({u, v, w} : Finset V) := by simp
    have mv : v ∈ ({u, v, w} : Finset V) := by simp
    have mw : w ∈ ({u, v, w} : Finset V) := by simp
    by_cases hu : H u
    · by_cases hv : H v
      · exact hor2 u mu v mv huv hu hv
      by_cases hw : H w
      · exact hor2 u mu w mw huw hu hw
      exact act2 u mu v mv w mw huv huw hvw hv hw
    by_cases hv : H v
    · by_cases hw : H w
      · exact hor2 v mv w mw hvw hv hw
      exact act2 v mv u mu w mw huv.symm hvw huw hu hw
    exact act2 w mw u mu v mv huw.symm hvw.symm huv hu hv
  · rintro v (⟨s, hs, d⟩ | hv) hvp
    · exact absurd ((d.zero_iff _).1 hvp) (h.active s hs)
    · exact hv.2.1.2

/-- **One more ray at 0.**  `m` is a horizontal direction at a right angle to no chosen direction. -/
theorem zeroV_prescribe {S K : Set E} (h : ZeroV x p S K) (h0 : ∀ v, x v ≠ 0)
    (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) (hK : ∀ k ∈ K, k ≠ 0) {m : E} (hm : m ≠ 0)
    (hmp : ⟪m, p⟫_ℝ = 0) (hS : ∀ s ∈ S, ⟪m, s⟫_ℝ ≠ 0) (hK' : ∀ k ∈ K, ⟪m, k⟫_ℝ ≠ 0) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧
      ∀ v, ⟪x v, p⟫_ℝ = 0 → ⟪x v, m⟫_ℝ = 0 → v ∉ c := by
  have z : ZeroV x p S (insert m K) := by
    refine ⟨h.state, h.active, ?_, h.ss, ?_, ?_, h.blocked, ?_⟩
    · rintro k (rfl | hk); exacts [hmp, h.hor k hk]
    · rintro u hu k (rfl | hk); exacts [hS u hu, h.sk u hu k hk]
    · rintro k (rfl | hk) l (rfl | hl) hd
      exacts [absurd (Dir.refl _) hd, hK' l hl, fun e => hK' k hk (symm0 e), h.kk k hk l hl hd]
    · intro a b d hb hd h1 h2 h3
      obtain ⟨v, hv, u, hu, du⟩ := h.cover a b d hb hd h1 h2 h3
      exact ⟨v, hv, u, hu.imp_right (Set.mem_insert_of_mem _), du⟩
  obtain ⟨c, c1, c2, c3⟩ := zeroV_colouring z h0 hn
    (by rintro k (rfl | hk); exacts [hm, hK k hk])
  exact ⟨c, c1, c2, fun v hv hvm hvc => c3 v hvc hv m (Set.mem_insert _ _) hvm⟩

/-- From labels to vectors (the first half of `SeventeenActive.Zero.colouring`). -/
theorem zeroV_of_zero {X : ℕ → E} {act S K : Finset ℕ} (h : Zero X p act S K) (h0 : ∀ v, x v ≠ 0)
    (ha : ∀ v, Active x p v → (∃ i ∈ act, Dir (x v) (X i)) ∨ Lonely x p v) :
    ZeroV x p (X '' S) (X '' K) := by
  refine ⟨h.state, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩; exact h.active i (h.sub hi)
  · rintro _ ⟨i, hi, rfl⟩; exact h.hor i hi
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hd
    exact h.ss i hi j hj (by rintro rfl; exact hd (Dir.refl _))
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; exact h.sk i hi j hj
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hd
    exact h.kk i hi j hj (by rintro rfl; exact hd (Dir.refl _))
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩; exact h.blocked i hi j hj
  · intro a b d hb hd hab had hbd
    obtain ⟨i, hi, di⟩ := (ha b hb).resolve_right fun hl => hl d a hd hbd (symm0 hab) (symm0 had)
    obtain ⟨j, hj, dj⟩ := (ha d hd).resolve_right fun hl =>
      hl b a hb (symm0 hbd) (symm0 had) (symm0 hab)
    rcases h.cover i hi j hj ((di.inner dj).1 hbd) with hs | hs | ⟨k, hk, k1, k2⟩
    · exact ⟨b, by simp, _, Or.inl ⟨i, hs, rfl⟩, di⟩
    · exact ⟨d, by simp, _, Or.inl ⟨j, hs, rfl⟩, dj⟩
    · have hk0 : X k ≠ 0 := by
        rcases hk with hk | hk
        · intro e; exact h.active k (h.sub hk) (by rw [e, inner_zero_left])
        · exact h.ne k hk
      exact ⟨a, by simp, _, hk.imp (fun hk => ⟨k, hk, rfl⟩) (fun hk => ⟨k, hk, rfl⟩),
        dir_perp (h0 b) (h0 d) hbd (h0 a) hk0 hab had
          (symm0 ((di.zero_iff _).2 (symm0 k1))) (symm0 ((dj.zero_iff _).2 (symm0 k2)))⟩

/-! ### Several colourings of a table: one of them suits every horizontal ray -/

/-- What the first colouring `S`, `K` of the list and the others must satisfy: a horizontal direction at a right
angle to a direction of the first is at a right angle to none of some other. -/
structure Suits (o : ℕ → ℕ → Bool) (N : ℕ) (hor S K : Finset ℕ) (L : List (Finset ℕ × Finset ℕ)) : Prop where
  s : ∀ i ∈ S, ∃ h ∈ hor, o h i = true ∧ ∃ a ∈ L, ∀ j ∈ a.1 ∪ a.2, o h j = false
  k : ∀ k ∈ K, ∃ a ∈ L, (∀ j ∈ a.2, ∃ u ∈ Finset.range N, o k u ≠ o j u) ∧
    ∀ j ∈ a.1, ∃ h ∈ hor, o h j = true ∧ o h k = false

variable {o : ℕ → ℕ → Bool} {N st : ℕ} {act hor S K : Finset ℕ} {L : List (Finset ℕ × Finset ℕ)}

theorem pick (g : ∀ a ∈ (S, K) :: L, Good o N st act hor a.1 a.2) (hs : Suits o N hor S K L) {X : ℕ → E}
    (h0 : ∀ i < N, X i ≠ 0) (ho : ∀ i < N, ∀ j < N, (⟪X i, X j⟫_ℝ = 0 ↔ o i j = true)) (hp : Dir p (X st))
    (hp0 : p ≠ 0) {m : E} (hm : m ≠ 0) (hmp : ⟪m, p⟫_ℝ = 0) :
    ∃ a ∈ (S, K) :: L, ∀ i ∈ a.1 ∪ a.2, ⟪m, X i⟫_ℝ ≠ 0 := by
  by_contra hno
  push Not at hno
  have g1 := g (S, K) (by simp)
  obtain ⟨lst, la, lh⟩ := g1.lt
  have lS : ∀ a ∈ (S, K) :: L, ∀ i ∈ a.1, i < N := fun a ha i hi => la i ((g a ha).sub.1 hi)
  have lK : ∀ a ∈ (S, K) :: L, ∀ i ∈ a.2, i < N := fun a ha i hi => lh i ((g a ha).sub.2 hi)
  have hh : ∀ k ∈ hor, ⟪X k, p⟫_ℝ = 0 := fun k hk =>
    ((Dir.refl _).inner hp).2 ((ho k (lh k hk) st lst).2 (g1.horiz k hk))
  have off : ∀ a ∈ (S, K) :: L, ∀ i ∈ a.1, ∀ r : ℝ, X i ≠ r • p := by
    intro a ha i hi r e
    obtain ⟨u, hu, hne⟩ := (g a ha).apart i hi
    have hu := Finset.mem_range.1 hu
    have li := lS a ha i hi
    have hr : r ≠ 0 := by rintro rfl; exact h0 i li (by rw [e, zero_smul])
    have d : Dir (X i) (X st) := Dir.trans ⟨r, hr, e⟩ hp
    apply hne
    rw [Bool.eq_iff_iff, ← ho i li u hu, ← ho st lst u hu]
    exact d.zero_iff _
  -- `m ⟂ X i` and `X h ⟂ X i`, both horizontal: the same line
  have side : ∀ a ∈ (S, K) :: L, ∀ i ∈ a.1, ∀ h ∈ hor, o h i = true → ⟪m, X i⟫_ℝ = 0 → Dir m (X h) := by
    intro a ha i hi h hh' oh e
    exact dir_perp' hp0 (off a ha i hi) hm (h0 h (lh h hh')) e hmp
      ((ho h (lh h hh') i (lS a ha i hi)).2 oh) (hh h hh')
  obtain ⟨i, hi, e⟩ := hno (S, K) (by simp)
  rcases Finset.mem_union.1 hi with hi | hi
  · obtain ⟨h, hh', oh, a, ha, hj⟩ := hs.s i hi
    have d := side (S, K) (by simp) i hi h hh' oh e
    obtain ⟨j, hj', e'⟩ := hno a (List.mem_cons_of_mem _ ha)
    have lj : j < N := (Finset.mem_union.1 hj').elim (lS a (List.mem_cons_of_mem _ ha) j)
      (lK a (List.mem_cons_of_mem _ ha) j)
    have := (ho h (lh h hh') j lj).1 ((d.zero_iff _).1 e')
    rw [hj j hj'] at this; exact absurd this (by decide)
  · obtain ⟨a, ha, h1, h2⟩ := hs.k i hi
    have ha' := List.mem_cons_of_mem (S, K) ha
    have li := lK (S, K) (by simp) i hi
    obtain ⟨j, hj, e'⟩ := hno a ha'
    rcases Finset.mem_union.1 hj with hj | hj
    · obtain ⟨h, hh', oh, ok⟩ := h2 j hj
      have := (ho h (lh h hh') i li).1 (((side a ha' j hj h hh' oh e').zero_iff _).1 e)
      rw [ok] at this; exact absurd this (by decide)
    · obtain ⟨u, hu, hne⟩ := h1 j hj
      have hu := Finset.mem_range.1 hu
      have lj := lK a ha' j hj
      have d : Dir (X i) (X j) := dir_perp hm hp0 hmp (h0 i li) (h0 j lj) (symm0 e)
        (hh i (g1.sub.2 hi)) (symm0 e') (hh j ((g a ha').sub.2 hj))
      apply hne
      rw [Bool.eq_iff_iff, ← ho i li u hu, ← ho j lj u hu]
      exact d.zero_iff _

/-- **A table with several colourings**: every active ray is listed or lonely; then each horizontal ray `u` is 0
in some colouring. -/
theorem table_prescribe (g : ∀ a ∈ (S, K) :: L, Good o N st act hor a.1 a.2) (hs : Suits o N hor S K L)
    {X : ℕ → E} (hX : ∀ i < N, X i ≠ 0) (ho : ∀ i < N, ∀ j < N, (⟪X i, X j⟫_ℝ = 0 ↔ o i j = true))
    (hp : Dir p (X st)) (hp0 : p ≠ 0) (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (ha : ∀ v, Active x p v → (∃ i ∈ act, Dir (x v) (X i)) ∨ Lonely x p v) {u : V} (hu : ⟪x u, p⟫_ℝ = 0) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧ u ∉ c := by
  have hm : cr p (x u) ≠ 0 := by
    intro e
    obtain ⟨r, hr⟩ := par_of_cr hp0 e
    rw [hr, real_inner_smul_left] at hu
    have := (mul_eq_zero.1 hu).resolve_right (inner_self_ne_zero.2 hp0)
    exact h0 u (by rw [hr, this, zero_smul])
  obtain ⟨a, ha', hne⟩ := pick g hs hX ho hp hp0 hm (cr_left _ _)
  have z := (g a ha').zero hX ho hp
  obtain ⟨c, c1, c2, c3⟩ := zeroV_prescribe (zeroV_of_zero z h0 ha) h0 hn
    (by rintro _ ⟨k, hk, rfl⟩; exact z.ne k hk) hm (cr_left _ _)
    (by rintro _ ⟨i, hi, rfl⟩; exact hne i (Finset.mem_union_left _ hi))
    (by rintro _ ⟨i, hi, rfl⟩; exact hne i (Finset.mem_union_right _ hi))
  exact ⟨c, c1, c2, c3 u hu (symm0 (cr_right _ _))⟩

/-! ### The two tables -/

theorem suitsC : Suits (bit rowsC) 53 horC {0, 5, 7, 12, 13, 20} {18, 33, 35, 38, 42, 47, 51}
    [({1, 4, 11, 16, 20, 23, 27, 30}, {8, 10, 15, 31, 44}),
      ({0, 5, 11, 13, 17, 22, 23, 24, 26, 28}, {8, 18, 49})] := by
  constructor <;> decide +kernel

theorem goodsC : ∀ a ∈ [(({0, 5, 7, 12, 13, 20} : Finset ℕ), ({18, 33, 35, 38, 42, 47, 51} : Finset ℕ)),
    ({1, 4, 11, 16, 20, 23, 27, 30}, {8, 10, 15, 31, 44}),
    ({0, 5, 11, 13, 17, 22, 23, 24, 26, 28}, {8, 18, 49})], Good (bit rowsC) 53 19 actC horC a.1 a.2 := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> constructor <;> decide +kernel

theorem suitsX : Suits (bit rowsX) 36 horX {0, 3, 9, 12, 15} {18, 19}
    [({4, 6, 11, 13, 15}, {16, 17, 20}), ({1, 2, 5, 6, 11, 14}, {20})] := by
  constructor <;> decide +kernel

theorem goodsX : ∀ a ∈ [(({0, 3, 9, 12, 15} : Finset ℕ), ({18, 19} : Finset ℕ)),
    ({4, 6, 11, 13, 15}, {16, 17, 20}), ({1, 2, 5, 6, 11, 14}, {20})],
    Good (bit rowsX) 36 21 (Finset.range 16) horX a.1 a.2 := by
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> constructor <;> decide +kernel

/-- **The example with fifteen active rays**: with at most one active ray outside the fifteen, every ray at a
right angle to the state is 0 in some colouring. -/
theorem fifteen_prescribe (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) {l : ℕ → V}
    (hP : Placement (fun i => x (l i)) p) (w : V) (hl : ∀ v, Active x p v → v ≠ w → ∃ i ∈ actives, v = l i)
    {u : V} (hu : ⟪x u, p⟫_ℝ = 0) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧ u ∉ c := by
  obtain ⟨Λ, hΛ, hp⟩ := hP.isExample
  have inC : ∀ v, Active x p v → v ≠ w → InClosure x Λ v := fun v hv hvw => by
    obtain ⟨i, hi, rfl⟩ := hl v hv hvw; exact inClosure_of hi (hΛ i hi)
  refine table_prescribe (X := fun i => Λ (cl i)) goodsC suitsC
    (fun i hi => (map_ne_zero_iff Λ Λ.injective).2 (cl_ne hi))
    (fun i hi j hj => by rw [Λ.inner_map_map]; exact cl_zero hi hj) (by rw [cl_ex (by norm_num)]; exact hp)
    hP.state h0 hn (fun v hv => ?_) hu
  by_cases hvc : InClosure x Λ v
  · exact Or.inl hvc
  · refine Or.inr (lonely h0 hp hv hvc fun v' hv' hne => inC v' hv' ?_)
    rintro rfl
    exact hvc (inC v hv hne.symm)

/-- **The graph with sixteen active rays**: every ray at a right angle to the state is 0 in some colouring. -/
theorem sixteen_prescribe (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) {l : ℕ → V}
    (hP : Placement16 (fun i => x (l i)) p) (hact : ∀ i ∈ Finset.range 16, ⟪x (l i), p⟫_ℝ ≠ 0)
    (hl : ∀ v, Active x p v → ∃ i ∈ Finset.range 16, v = l i) {u : V} (hu : ⟪x u, p⟫_ℝ = 0) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧ (∀ t ∈ bases x, ∃ a ∈ t, a ∈ c) ∧ u ∉ c := by
  obtain ⟨e, m, hG, hp, d⟩ := hP.rigid hact
  refine table_prescribe (X := gx e) goodsX suitsX (fun i hi => gx_ne hG hi) (fun i hi j hj => gx_zero hG hi hj)
    (by rw [gx_old e (by norm_num), ← hp]; exact Dir.refl _) hP.state h0 hn (fun v hv => Or.inl ?_) hu
  obtain ⟨i, hi, rfl⟩ := hl v hv
  exact ⟨i, hi, by rw [gx_old e (by have := Finset.mem_range.1 hi; omega)]; exact d i hi⟩

end ForcedOne
