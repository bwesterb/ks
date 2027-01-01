import MissThree.TwoCommon
import MissThree.ExceptionalTwo

/-!
# Four rays miss three bases, three rays miss four (096), from the theorem for five rays (064zzh)
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays StarFilling
open Classical

namespace MissThree

variable {V : Type} {x y : V → E} {F : Finset (Finset V)} {t₀ t₁ : Finset V} {A B C D a b c a' b' c' d' : V}

/-! ### Exactly three members block a missed base (096, section 1) -/

/-- A single blocker `B` of the axis `e` of `t₀`, every other member a blocker of `f` or `g`: then `t₁` has a ray perpendicular to
`e`, and none perpendicular to `f` or `g`. -/
theorem octant_second (hs : System x F) (b1 : IsBase x t₁) {S : Set V} (hit : ∀ t ∈ F, t ≠ t₀ → t ≠ t₁ → Hits S t) {e f g : V}
    (ax : Axes x e f g) (he : e ∈ t₀) (Be : ⟪x B, x e⟫_ℝ = 0) (Bf : ⟪x B, x f⟫_ℝ ≠ 0) (Bg : ⟪x B, x g⟫_ℝ ≠ 0)
    (all : ∀ s ∈ S, s = B ∨ ⟪x s, x f⟫_ℝ = 0 ∨ ⟪x s, x g⟫_ℝ = 0) :
    (∀ v ∈ t₁, ⟪x v, x f⟫_ℝ ≠ 0 ∧ ⟪x v, x g⟫_ℝ ≠ 0) ∧ ∃ v ∈ t₁, ⟪x v, x e⟫_ℝ = 0 := by
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ 0 < σ * (⟪x B, x f⟫_ℝ * ⟪x B, x g⟫_ℝ) := by
    rcases lt_or_gt_of_ne (mul_ne_zero Bf Bg) with h | h
    exacts [⟨-1, by norm_num, by linarith⟩, ⟨1, by norm_num, by linarith⟩]
  have key : ∀ p q : ℝ, p ^ 2 = 1 → q ^ 2 = 1 → p * q = -σ → ¬Hits (Octant x e f g p q) t₁ := by
    intro p q hp hq pq h1
    obtain ⟨t, ht, hm⟩ := hs.uncol _ (octant_free ax hp hq)
    have tb := hs.base t ht
    have no : ¬Hits (Octant x e f g p q) t := fun ⟨v, v1, v2⟩ => hm v v1 v2
    by_cases h0 : t = t₀
    · refine hm e (h0 ▸ he) ⟨(self_pos hs.rays e).ne', ?_, ?_⟩
      · rw [ax.ef]; simp
      · rw [ax.eg]; simp
    by_cases h1' : t = t₁
    · exact no (h1' ▸ h1)
    obtain ⟨s, st, sS⟩ := hit t ht h0 h1'
    rcases all s sS with rfl | h | h
    · exact no (octant_opposite ax hp hq tb st Be (by rw [pq]; linarith))
    · exact no (octant_side ax hp hq tb st h)
    · rw [Octant.swap] at no; exact no (octant_side ax.swap hq hp tb st h)
  have k1 := key 1 (-σ) (by norm_num) (by rw [neg_sq, hσ]) (by ring)
  have k2 := key (-1) σ (by norm_num) hσ (by ring)
  have o1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have o2 : (-σ) ^ 2 = 1 := by rw [neg_sq, hσ]
  refine ⟨fun v hv => ⟨fun h => k1 (octant_side ax o1 o2 b1 hv h), fun h => ?_⟩, ?_⟩
  · rw [Octant.swap] at k1; exact k1 (octant_side ax.swap o2 o1 b1 hv h)
  · by_contra hc
    push Not at hc
    by_cases h : ∀ v ∈ t₁, ⟪x v, x f⟫_ℝ ≠ 0 ∧ ⟪x v, x g⟫_ℝ ≠ 0
    · rcases octant_interior ax o2 b1 fun v hv => ⟨hc v hv, h v hv⟩ with h' | h'
      · exact k1 h'
      · rw [neg_neg] at h'; exact k2 h'
    · push Not at h
      obtain ⟨v, hv, h⟩ := h
      by_cases h1 : ⟪x v, x f⟫_ℝ = 0
      · exact k1 (octant_side ax o1 o2 b1 hv h1)
      · rw [Octant.swap] at k1; exact k1 (octant_side ax.swap o2 o1 b1 hv (h h1))

/-- **One of the four rays is interior** (096, section 1). -/
theorem exists_interior (hs : System x F) {S : Finset V} (c4 : S.card = 4) (b0 : IsBase x t₀) (b1 : IsBase x t₁)
    (hit : ∀ t ∈ F, t ≠ t₀ → t ≠ t₁ → Hits (S : Set V) t) (off : ∀ s ∈ S, s ∉ t₀) (bl : ∀ v ∈ t₀, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0) :
    ∃ D ∈ S, ∀ v ∈ t₀, ⟪x D, x v⟫_ℝ ≠ 0 := by
  by_contra hc
  push Not at hc
  have hx := hs.rays
  obtain ⟨e, f, g, m, mem⟩ := exists_miss hx b0
  obtain ⟨A, hA, Ae⟩ := bl e m.he
  obtain ⟨B, hB, Bf⟩ := bl f m.hf
  obtain ⟨C, hC, Cg⟩ := bl g m.hg
  have ax := m.ax
  have b1' : ∀ {s a b : V}, s ∈ S → a ∈ t₀ → b ∈ t₀ → ⟪x a, x b⟫_ℝ = 0 → ⟪x s, x a⟫_ℝ = 0 → ⟪x s, x b⟫_ℝ ≠ 0 :=
    fun hs' ha hb ab h => blocks_one hx b0 ha hb ab (off _ hs') h
  have Af := b1' hA m.he m.hf ax.ef Ae
  have Ag := b1' hA m.he m.hg ax.eg Ae
  have Be := b1' hB m.hf m.he (isym ax.ef) Bf
  have Bg := b1' hB m.hf m.hg ax.fg Bf
  have Ce := b1' hC m.hg m.he (isym ax.eg) Cg
  have Cf := b1' hC m.hg m.hf (isym ax.fg) Cg
  have AB : A ≠ B := by rintro rfl; exact Af Bf
  have AC : A ≠ C := by rintro rfl; exact Ag Cg
  have BC : B ≠ C := by rintro rfl; exact Bg Cg
  have sub : ({A, B, C} : Finset V) ⊆ S := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have c3 : ({A, B, C} : Finset V).card = 3 := Finset.card_eq_three.2 ⟨A, B, C, AB, AC, BC, rfl⟩
  have c1 : (S \ {A, B, C}).card = 1 := by rw [Finset.card_sdiff_of_subset sub, c4, c3]
  obtain ⟨D, hD⟩ := Finset.card_eq_one.1 c1
  have DS : D ∈ S := (Finset.mem_sdiff.1 (by rw [hD]; simp : D ∈ S \ {A, B, C})).1
  have all : ∀ s ∈ S, s = A ∨ s = B ∨ s = C ∨ s = D := by
    intro s hs'
    by_cases h : s ∈ ({A, B, C} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h; tauto
    · have : s ∈ S \ {A, B, C} := Finset.mem_sdiff.2 ⟨hs', h⟩
      rw [hD, Finset.mem_singleton] at this; tauto
  obtain ⟨v, hv, Dv⟩ := hc D DS
  have axf : Axes x f e g := ⟨hx, isym ax.ef, ax.fg, ax.eg⟩
  have axg : Axes x g e f := ⟨hx, isym ax.eg, isym ax.fg, ax.ef⟩
  have O := fun {e f g B : V} => octant_second (B := B) (e := e) (f := f) (g := g) hs b1 hit
  rcases mem v hv with rfl | rfl | rfl
  · obtain ⟨w, hw, h⟩ := (O axf m.hf Bf Be Bg (by intro s hs'; rcases all s hs' with rfl | rfl | rfl | rfl <;> simp [*])).2
    exact ((O axg m.hg Cg Ce Cf (by intro s hs'; rcases all s hs' with rfl | rfl | rfl | rfl <;> simp [*])).1 w hw).2 h
  · obtain ⟨w, hw, h⟩ := (O ax m.he Ae Af Ag (by intro s hs'; rcases all s hs' with rfl | rfl | rfl | rfl <;> simp [*])).2
    exact ((O axg m.hg Cg Ce Cf (by intro s hs'; rcases all s hs' with rfl | rfl | rfl | rfl <;> simp [*])).1 w hw).1 h
  · obtain ⟨w, hw, h⟩ := (O ax m.he Ae Af Ag (by intro s hs'; rcases all s hs' with rfl | rfl | rfl | rfl <;> simp [*])).2
    exact ((O axf m.hf Bf Be Bg (by intro s hs'; rcases all s hs' with rfl | rfl | rfl | rfl <;> simp [*])).1 w hw).1 h

/-- Three rays that block the three axes of a base: each has its own axis. -/
theorem three_axes (hx : IsRays x) {t : Finset V} (ht : IsBase x t) {T : Finset V} (c3 : T.card = 3) (off : ∀ s ∈ T, s ∉ t) (bl : ∀ v ∈ t, ∃ s ∈ T, ⟪x s, x v⟫_ℝ = 0) :
    ∃ α : V → V, ∀ s ∈ T, α s ∈ t ∧ ⟪x s, x (α s)⟫_ℝ = 0 ∧ ∀ s' ∈ T, s' ≠ s → ⟪x s', x (α s)⟫_ℝ ≠ 0 := by
  have : Nonempty V := (Finset.card_pos.1 (by omega : 0 < T.card)).to_type
  choose! β hβ using bl
  have inj : Set.InjOn β t := by
    intro a ha b hb e'
    by_contra n
    exact n (separate hx ht (fun h => off _ (hβ a ha).1 h) ha hb (hβ a ha).2 (by rw [e']; exact (hβ b hb).2))
  have im : t.image β = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro s hs'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs'; exact (hβ a ha).1
    · rw [Finset.card_image_of_injOn inj, ht.card_eq, c3]
  have sur : ∀ s ∈ T, ∃ v ∈ t, β v = s := by
    intro s hs'; rw [← im] at hs'; exact Finset.mem_image.1 hs'
  choose! α hα using sur
  refine ⟨α, fun s hs' => ⟨(hα s hs').1, ?_, fun s' hs'' n h => ?_⟩⟩
  · have := (hβ _ (hα s hs').1).2; rwa [(hα s hs').2] at this
  · obtain ⟨h1, h2⟩ := hα s' hs''
    obtain ⟨h3, h4⟩ := hα s hs'
    have h5 := (hβ _ h1).2
    rw [h2] at h5
    have := separate hx ht (off s' hs'') h1 h3 h5 h
    exact n (by rw [← h2, ← h4, this])

/-- The blocking pattern with names. -/
theorem mkBl (hx : IsRays x) {t : Finset V} (ht : IsBase x t) {S : Finset V} {α : V → V} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S) (AB : A ≠ B) (AC : A ≠ C) (BC : B ≠ C)
    (DA : D ≠ A) (DB : D ≠ B) (DC : D ≠ C)
    (h : ∀ s ∈ S, s ≠ D → α s ∈ t ∧ ⟪x s, x (α s)⟫_ℝ = 0 ∧ ∀ s' ∈ S, s' ≠ s → ⟪x s', x (α s)⟫_ℝ ≠ 0) : Bl x t A B C D (α A) (α B) (α C) := by
  obtain ⟨a1, a2, a3⟩ := h A hA DA.symm
  obtain ⟨b1, b2, b3⟩ := h B hB DB.symm
  obtain ⟨c1, c2, c3⟩ := h C hC DC.symm
  have nab : α A ≠ α B := fun e => b3 A hA AB (e ▸ a2)
  have nac : α A ≠ α C := fun e => c3 A hA AC (e ▸ a2)
  have nbc : α B ≠ α C := fun e => c3 B hB BC (e ▸ b2)
  exact ⟨⟨hx, base_orth ht a1 b1 nab, base_orth ht a1 c1 nac, base_orth ht b1 c1 nbc⟩, a1, b1, c1, a2, b3 A hA AB, c3 A hA AC, a3 B hB AB.symm, b2, c3 B hB BC,
    a3 C hC AC.symm, b3 C hC BC.symm, c2, a3 D hD DA, b3 D hD DB, c3 D hD DC⟩

/-! ### Witnesses (096, section 2) -/

/-- At most one pair of axes is at a right angle. -/
theorem Ctx.pair (k : Ctx x F t₀ t₁ A B C D) {f f' g g' : V} (hf : f ∈ t₀) (hf' : f' ∈ t₀) (n : f ≠ f') (hg : g ∈ t₁) (hg' : g' ∈ t₁) (n' : g ≠ g')
    (h : ⟪x f, x g⟫_ℝ = 0) : ⟪x f', x g'⟫_ℝ ≠ 0 := by
  intro h'
  have ne : f ≠ g' := fun e => k.disj f hf (e ▸ hg')
  have := one_perp k.hs.rays ne (isym h) (base_orth k.b1 hg hg' n') (base_orth k.b0 hf' hf n.symm) h'
  exact k.disj f' hf' (this ▸ hg)

/-- **A nonexceptional common blocker has a witness.** -/
theorem witness (k : Ctx x F t₀ t₁ A B C D) {f g : V} (hf : f ∈ t₀) (hg : g ∈ t₁) (Af : ⟪x A, x f⟫_ℝ = 0) (Ag : ⟪x A, x g⟫_ℝ = 0) (fg : ⟪x f, x g⟫_ℝ ≠ 0)
    (Bf : ⟪x B, x f⟫_ℝ ≠ 0) (Cf : ⟪x C, x f⟫_ℝ ≠ 0) (Df : ⟪x D, x f⟫_ℝ ≠ 0) (Bg : ⟪x B, x g⟫_ℝ ≠ 0) (Cg : ⟪x C, x g⟫_ℝ ≠ 0) (Dg : ⟪x D, x g⟫_ℝ ≠ 0) :
    R x A B C ∨ R x A B D ∨ R x A C D := by
  have q := k.q
  have k1 : NoRightAngle x ({B, C, D} ∪ {f, g}) := by
    rintro p ((rfl | rfl | rfl) | (rfl | rfl)) r ((rfl | rfl | rfl) | (rfl | rfl)) n
    all_goals first
      | exact absurd rfl n
      | assumption
      | exact isym' (by assumption)
      | exact q.bc | exact q.bd | exact q.cd
      | exact isym' q.bc | exact isym' q.bd | exact isym' q.cd
  have k2 : ∀ g' ∈ ({f, g} : Set V), ⟪x A, x g'⟫_ℝ = 0 := by rintro g' (rfl | rfl) <;> assumption
  have k3 : ∀ t ∈ F, A ∉ t → Hits ({B, C, D} ∪ {f, g}) t := by
    intro t ht At
    by_cases h0 : t = t₀
    · exact ⟨f, h0 ▸ hf, by simp⟩
    by_cases h1 : t = t₁
    · exact ⟨g, h1 ▸ hg, by simp⟩
    rcases k.hit t ht h0 h1 with h | h | h | h
    exacts [absurd h At, ⟨B, h, by simp⟩, ⟨C, h, by simp⟩, ⟨D, h, by simp⟩]
  obtain ⟨p, hp, r, hr, n, w⟩ := one_change k.hs k1 k2 k3 (by rintro p (rfl | rfl | rfl); exacts [q.AB.symm, q.AC.symm, q.AD.symm])
  rcases hp with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl
  exacts [absurd rfl n, Or.inl w, Or.inr (Or.inl w), Or.inl w.symm, absurd rfl n, Or.inr (Or.inr w), Or.inr (Or.inl w.symm), Or.inr (Or.inr w.symm), absurd rfl n]

/-! ### Three common blockers (096, section 3) -/

theorem plain_core (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B C D a' b' c') (r1 : R x A B C) (r2 : R x B A D)
    (r3 : R x C A D ∨ R x C B D) : False := by
  obtain ⟨X, Y, hXY, h⟩ := three_fill k.hs.rays k.q r1 r2 r3 (G := ∅) (by simp) (by simp)
  rw [Set.union_empty] at h
  rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact finish_two k f.ha f.hb g.ha g.hb g.ab f.Aa f.Bb f.Ca f.Da g.Aa g.Bb g.Ca g.Da g.Cb g.Db h
  · exact finish_two k.swapBC f.ha f.hc g.ha g.hc g.ac f.Aa f.Cc f.Ba f.Da g.Aa g.Cc g.Ba g.Da g.Bc g.Dc h

theorem three_common (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B C D a' b' c') : False := by
  have wA := fun h => witness k f.ha g.ha f.Aa g.Aa h f.Ba f.Ca f.Da g.Ba g.Ca g.Da
  have wB := fun h => witness k.swapAB f.hb g.hb f.Bb g.Bb h f.Ab f.Cb f.Db g.Ab g.Cb g.Db
  have wC := fun h => witness k.swapBC.swapAB f.hc g.hc f.Cc g.Cc h f.Ac f.Bc f.Dc g.Ac g.Bc g.Dc
  by_cases h1 : ⟪x a, x a'⟫_ℝ = 0
  · exact three_exceptional k f g h1 (wB (k.pair f.ha f.hb f.ab g.ha g.hb g.ab h1)) (wC (k.pair f.ha f.hc f.ac g.ha g.hc g.ac h1))
  by_cases h2 : ⟪x b, x b'⟫_ℝ = 0
  · exact three_exceptional k.swapAB f.swapAB g.swapAB h2 (wA h1) ((wC (k.pair f.hb f.hc f.bc g.hb g.hc g.bc h2)).imp R.symm Or.symm)
  by_cases h3 : ⟪x c, x c'⟫_ℝ = 0
  · exact three_exceptional k.swapBC.swapAB f.swapBC.swapAB g.swapBC.swapAB h3 ((wA h1).imp R.symm Or.symm) ((wB h2).imp R.symm Or.symm)
  obtain ⟨P, Q, T, -, r1, r2, r3, names⟩ := name_witnesses k.hs.rays k.q (wA h1) (wB h2) (wC h3)
  rcases names with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact plain_core k f g r1 r2 r3
  · exact plain_core k.swapBC f.swapBC g.swapBC r1 r2 r3
  · exact plain_core k.swapAB f.swapAB g.swapAB r1 r2 r3
  · exact plain_core k.swapAB.swapBC f.swapAB.swapBC g.swapAB.swapBC r1 r2 r3
  · exact plain_core k.swapBC.swapAB f.swapBC.swapAB g.swapBC.swapAB r1 r2 r3
  · exact plain_core k.swapBC.swapAB.swapBC f.swapBC.swapAB.swapBC g.swapBC.swapAB.swapBC r1 r2 r3

/-! ### Two common blockers (096, section 3) -/

theorem two_common_all (k : Ctx x F t₀ t₁ A B C D) (f : Bl x t₀ A B C D a b c) (g : Bl x t₁ A B D C a' b' d') : False := by
  have wA := fun h => witness k f.ha g.ha f.Aa g.Aa h f.Ba f.Ca f.Da g.Ba g.Da g.Ca
  have wB := fun h => witness k.swapAB f.hb g.hb f.Bb g.Bb h f.Ab f.Cb f.Db g.Ab g.Db g.Cb
  by_cases h1 : ⟪x a, x a'⟫_ℝ = 0
  · exact two_exceptional k f g h1 (wB (k.pair f.ha f.hb f.ab g.ha g.hb g.ab h1))
  by_cases h2 : ⟪x b, x b'⟫_ℝ = 0
  · exact two_exceptional k.swapAB f.swapAB g.swapAB h2 (wA h1)
  exact two_common k f g (wA h1) (wB h2)

/-! ### Four rays (096) -/

/-- **Four rays never miss exactly two bases, if every axis of both is blocked.** -/
theorem blocked_pair (hs : System x F) {S : Finset V} (hS : Sel x S) (c4 : S.card = 4) (hm : missed F S = {t₀, t₁}) (n01 : t₀ ≠ t₁)
    (bl : ∀ t ∈ missed F S, ∀ v ∈ t, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0) : False := by
  have hx := hs.rays
  have m0 : t₀ ∈ missed F S := by rw [hm]; simp
  have m1 : t₁ ∈ missed F S := by rw [hm]; simp
  obtain ⟨tF, off⟩ := mem_missed.1 m0
  obtain ⟨tF', off'⟩ := mem_missed.1 m1
  have b0 := hs.base t₀ tF
  have b1 := hs.base t₁ tF'
  have hit : ∀ t ∈ F, t ≠ t₀ → t ≠ t₁ → Hits (S : Set V) t := by
    intro t ht h0 h1
    by_contra hc
    have : t ∈ missed F S := mem_missed.2 ⟨ht, fun a ha h' => hc ⟨a, ha, h'⟩⟩
    rw [hm, Finset.mem_insert, Finset.mem_singleton] at this; exact this.elim h0 h1
  obtain ⟨D₀, hD₀, i0⟩ := exists_interior hs c4 b0 b1 hit (fun s h h' => off s h' h) (bl t₀ m0)
  obtain ⟨D₁, hD₁, i1⟩ := exists_interior hs c4 b1 b0 (fun t ht h h' => hit t ht h' h) (fun s h h' => off' s h' h) (bl t₁ m1)
  have ax : ∀ {t D}, IsBase x t → (∀ a ∈ t, a ∉ S) → (∀ v ∈ t, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0) → D ∈ S → (∀ v ∈ t, ⟪x D, x v⟫_ℝ ≠ 0) →
      ∃ α : V → V, ∀ s ∈ S, s ≠ D → α s ∈ t ∧ ⟪x s, x (α s)⟫_ℝ = 0 ∧ ∀ s' ∈ S, s' ≠ s → ⟪x s', x (α s)⟫_ℝ ≠ 0 := by
    intro t D ht off bl hD i
    obtain ⟨α, hα⟩ := three_axes (T := S.erase D) hx ht (by rw [Finset.card_erase_of_mem hD, c4]) (fun s h h' => off s h' (Finset.mem_of_mem_erase h)) (by
      intro v hv; obtain ⟨s, h1, h2⟩ := bl v hv
      exact ⟨s, Finset.mem_erase.2 ⟨by rintro rfl; exact i v hv h2, h1⟩, h2⟩)
    refine ⟨α, fun s hs' n => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hα s (Finset.mem_erase.2 ⟨n, hs'⟩)
    refine ⟨h1, h2, fun s' hs'' n' => ?_⟩
    by_cases e : s' = D
    · rw [e]; exact i _ h1
    · exact h3 s' (Finset.mem_erase.2 ⟨e, hs''⟩) n'
  obtain ⟨α, hα⟩ := ax b0 off (bl t₀ m0) hD₀ i0
  obtain ⟨β, hβ⟩ := ax b1 off' (bl t₁ m1) hD₁ i1
  -- two common blockers show that the bases are disjoint
  have disj : ∀ {X Y}, X ∈ S → Y ∈ S → X ≠ Y → X ≠ D₀ → X ≠ D₁ → Y ≠ D₀ → Y ≠ D₁ → ∀ w ∈ t₀, w ∉ t₁ := by
    intro X Y hX hY XY X0 X1 Y0 Y1 w w0 w1
    have one : ∀ {Z}, Z ∈ S → Z ≠ D₀ → Z ≠ D₁ → ⟪x Z, x w⟫_ℝ ≠ 0 → False := by
      intro Z hZ Z0 Z1 Zw
      obtain ⟨a1, a2, -⟩ := hα Z hZ Z0
      obtain ⟨b1', b2, -⟩ := hβ Z hZ Z1
      have aw : α Z ≠ w := by rintro e; rw [e] at a2; exact Zw a2
      have bw : β Z ≠ w := by rintro e; rw [e] at b2; exact Zw b2
      have Zw' : Z ≠ w := by rintro rfl; exact off _ w0 hZ
      have := one_perp hx Zw' (isym a2) (base_orth b0 a1 w0 aw) (isym b2) (base_orth b1 b1' w1 bw)
      rw [← this] at b1'
      exact n01 (base_ext hx b0 b1 aw a1 w0 b1' w1)
    by_cases h : ⟪x X, x w⟫_ℝ = 0
    · refine one hY Y0 Y1 fun h' => ?_
      obtain ⟨a1, a2, a3⟩ := hα X hX X0
      have : α X = w := by
        by_contra n; exact n (separate hx b0 (fun h => off _ h hX) a1 w0 a2 h)
      rw [← this] at h'; exact a3 Y hY XY.symm h'
    · exact one hX X0 X1 h
  have out0 : ∀ s ∈ S, s ∉ t₀ := fun s h h' => off s h' h
  have out1 : ∀ s ∈ S, s ∉ t₁ := fun s h h' => off' s h' h
  have quad : ∀ {A B C D}, A ∈ S → B ∈ S → C ∈ S → D ∈ S → A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → Quad x A B C D :=
    fun hA hB hC hD AB AC AD BC BD CD => ⟨AB, AC, AD, BC, BD, CD, hS _ hA _ hB AB, hS _ hA _ hC AC, hS _ hA _ hD AD, hS _ hB _ hC BC, hS _ hB _ hD BD, hS _ hC _ hD CD⟩
  have ctx : ∀ {A B C D}, A ∈ S → B ∈ S → C ∈ S → D ∈ S → A ≠ B → A ≠ C → A ≠ D → B ≠ C → B ≠ D → C ≠ D → (∀ w ∈ t₀, w ∉ t₁) → Ctx x F t₀ t₁ A B C D := by
    intro A B C D hA hB hC hD AB AC AD BC BD CD dj
    refine ⟨hs, quad hA hB hC hD AB AC AD BC BD CD, b0, b1, dj, ?_, ⟨out0 A hA, out0 B hB, out0 C hC, out0 D hD⟩, ⟨out1 A hA, out1 B hB, out1 C hC, out1 D hD⟩⟩
    intro t ht h0 h1
    obtain ⟨s, st, sS⟩ := hit t ht h0 h1
    have sub : ({A, B, C, D} : Finset V) ⊆ S := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    have e : ({A, B, C, D} : Finset V) = S := by
      apply Finset.eq_of_subset_of_card_le sub
      rw [c4, Finset.card_insert_of_notMem (by simp [AB, AC, AD]), Finset.card_insert_of_notMem (by simp [BC, BD]), Finset.card_pair CD]
    rw [← e] at sS
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at sS
    rcases sS with rfl | rfl | rfl | rfl <;> simp [st]
  by_cases e : D₀ = D₁
  · subst e
    obtain ⟨A, B, C, AB, AC, BC, h⟩ := Finset.card_eq_three.1 (show (S.erase D₀).card = 3 by rw [Finset.card_erase_of_mem hD₀, c4])
    have mem : ∀ s ∈ ({A, B, C} : Finset V), s ≠ D₀ ∧ s ∈ S := fun s hs' => Finset.mem_erase.1 (h ▸ hs')
    obtain ⟨A0, hA⟩ := mem A (by simp)
    obtain ⟨B0, hB⟩ := mem B (by simp)
    obtain ⟨C0, hC⟩ := mem C (by simp)
    exact three_common (ctx hA hB hC hD₀ AB AC A0 BC B0 C0 (disj hA hB AB A0 A0 B0 B0))
      (mkBl hx b0 hA hB hC hD₀ AB AC BC A0.symm B0.symm C0.symm hα) (mkBl hx b1 hA hB hC hD₀ AB AC BC A0.symm B0.symm C0.symm hβ)
  · obtain ⟨A, B, AB, h⟩ := Finset.card_eq_two.1 (show ((S.erase D₀).erase D₁).card = 2 by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm e, hD₁⟩), Finset.card_erase_of_mem hD₀, c4])
    have mem : ∀ s ∈ ({A, B} : Finset V), s ≠ D₁ ∧ s ≠ D₀ ∧ s ∈ S := fun s hs' => by
      rw [← h] at hs'; exact ⟨(Finset.mem_erase.1 hs').1, Finset.mem_erase.1 (Finset.mem_erase.1 hs').2⟩
    obtain ⟨A1, A0, hA⟩ := mem A (by simp)
    obtain ⟨B1, B0, hB⟩ := mem B (by simp)
    exact two_common_all (ctx hA hB hD₁ hD₀ AB A1 A0 B1 B0 (Ne.symm e) (disj hA hB AB A0 A1 B0 B1))
      (mkBl hx b0 hA hB hD₁ hD₀ AB A1 B1 A0.symm B0.symm e hα) (mkBl hx b1 hA hB hD₀ hD₁ AB A0 B0 A1.symm B1.symm (Ne.symm e) hβ)

/-- **096, first part**: four rays without a right angle miss at least three bases, if five miss at least two (064zzh). -/
theorem four_miss_three (h5 : FiveMissTwo) : FourMissThree := by
  intro V x F hs S hS c4
  have h2 := four_miss_two (le_refl 4) V x F hs S hS c4
  by_contra hc
  obtain ⟨t₀, t₁, n, hm⟩ := Finset.card_eq_two.1 (by omega : (missed F S).card = 2)
  refine blocked_pair hs hS c4 hm n fun t ht v hv => ?_
  by_contra h
  push Not at h
  obtain ⟨e1, e2⟩ := missed_insert ht hv
  have := h5 V x F hs _ (hS.insert (v := v) fun s hs' => isym' (h s hs')) (by omega)
  omega

/-! ### Three rays (096, section 4) -/

/-- Three rays block the axes of a base they miss: the equation of the axis at `A`, in the coordinates of a first such base. -/
theorem root_form {k₁ k₂ k₃ Af Ag Be Bg Ce Cf ue uf ug : ℝ} (h2 : k₂ ≠ 0) (h3 : k₃ ≠ 0) (hg : Ag ≠ 0)
    (o : k₂ * (Af * uf) + k₃ * (Ag * ug) = 0)
    (r : (k₁ * (ue * ue) + k₂ * (uf * uf) + k₃ * (ug * ug)) * (k₁ * (Be * Ce)) = (k₁ * (ue * Be) + k₃ * (ug * Bg)) * (k₁ * (ue * Ce) + k₂ * (uf * Cf))) :
    ∃ w, uf = k₃ * Ag * w ∧ ug = -(k₂ * Af * w) ∧
      w * (w * (k₁ * Be * Ce * (k₂ * k₃ * (k₃ * Ag ^ 2 + k₂ * Af ^ 2)) + k₂ ^ 2 * k₃ ^ 2 * (Af * Ag * Bg * Cf)) + ue * (k₁ * k₂ * k₃ * (Bg * Ce * Af - Be * Cf * Ag))) = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = uf / (k₃ * Ag) := ⟨_, rfl⟩
  have e1 : uf = k₃ * Ag * w := by rw [hw]; field_simp
  have e2 : ug = -(k₂ * Af * w) := by
    have : k₃ * Ag * ug = k₃ * Ag * -(k₂ * Af * w) := by rw [e1] at o; linear_combination o
    exact mul_left_cancel₀ (mul_ne_zero h3 hg) this
  refine ⟨w, e1, e2, ?_⟩
  rw [e1, e2] at r
  linear_combination r

/-- **A fixed triple of rays blocks all axes of at most two bases.** -/
theorem no_three_blocked (hx : IsRays x) {T : Finset V} (hT : Sel x T) (c3 : T.card = 3) {t t₂ t₃ : Finset V} (b1 : IsBase x t) (b2 : IsBase x t₂) (b3 : IsBase x t₃)
    (n12 : t ≠ t₂) (n13 : t ≠ t₃) (n23 : t₂ ≠ t₃) (off : ∀ s ∈ T, s ∉ t ∧ s ∉ t₂ ∧ s ∉ t₃)
    (bl : ∀ u, u = t ∨ u = t₂ ∨ u = t₃ → ∀ v ∈ u, ∃ s ∈ T, ⟪x s, x v⟫_ℝ = 0) : False := by
  obtain ⟨A, B, C, AB, AC, BC, rfl⟩ := Finset.card_eq_three.1 c3
  have hA : A ∈ ({A, B, C} : Finset V) := by simp
  have hB : B ∈ ({A, B, C} : Finset V) := by simp
  have hC : C ∈ ({A, B, C} : Finset V) := by simp
  -- a blocked base: its three axes
  have one : ∀ u, IsBase x u → (∀ s ∈ ({A, B, C} : Finset V), s ∉ u) → (∀ v ∈ u, ∃ s ∈ ({A, B, C} : Finset V), ⟪x s, x v⟫_ℝ = 0) →
      ∃ a b c, Axes x a b c ∧ a ∈ u ∧ b ∈ u ∧ ⟪x A, x a⟫_ℝ = 0 ∧ ⟪x A, x b⟫_ℝ ≠ 0 ∧ ⟪x A, x c⟫_ℝ ≠ 0 ∧ ⟪x B, x a⟫_ℝ ≠ 0 ∧ ⟪x B, x b⟫_ℝ = 0 ∧ ⟪x B, x c⟫_ℝ ≠ 0 ∧
        ⟪x C, x a⟫_ℝ ≠ 0 ∧ ⟪x C, x b⟫_ℝ ≠ 0 ∧ ⟪x C, x c⟫_ℝ = 0 := by
    intro u hu off bl
    obtain ⟨α, hα⟩ := three_axes hx hu c3 off bl
    obtain ⟨a1, a2, a3⟩ := hα A hA
    obtain ⟨b1, b2, b3⟩ := hα B hB
    obtain ⟨c1, c2, c3⟩ := hα C hC
    have nab : α A ≠ α B := fun e => b3 A hA AB (e ▸ a2)
    have nac : α A ≠ α C := fun e => c3 A hA AC (e ▸ a2)
    have nbc : α B ≠ α C := fun e => c3 B hB BC (e ▸ b2)
    exact ⟨α A, α B, α C, ⟨hx, base_orth hu a1 b1 nab, base_orth hu a1 c1 nac, base_orth hu b1 c1 nbc⟩, a1, b1, a2, b3 A hA AB, c3 A hA AC, a3 B hB AB.symm, b2, c3 B hB BC,
      a3 C hC AC.symm, b3 C hC BC.symm, c2⟩
  obtain ⟨e, f, g, ax, e1, f1, Ae, Af, Ag, Be, Bf, Bg, Ce, Cf, Cg⟩ := one t b1 (fun s h => (off s h).1) (bl t (Or.inl rfl))
  obtain ⟨u, u', u'', au, e2, f2, Au, -, -, Bu, Bu', -, Cu, -, Cu''⟩ := one t₂ b2 (fun s h => (off s h).2.1) (bl t₂ (Or.inr (Or.inl rfl)))
  obtain ⟨v, v', v'', av, e3, f3, Av, -, -, Bv, Bv', -, Cv, -, Cv''⟩ := one t₃ b3 (fun s h => (off s h).2.2) (bl t₃ (Or.inr (Or.inr rfl)))
  -- the axis at `A` determines the base
  have det : ∀ {s s' : Finset V} {p p' q q' : V}, IsBase x s → IsBase x s' → s ≠ s' → p ∈ s → p' ∈ s → q ∈ s' → q' ∈ s' → ⟪x p, x p'⟫_ℝ = 0 → ⟪x q, x q'⟫_ℝ = 0 →
      ⟪x B, x p⟫_ℝ ≠ 0 → ⟪x B, x p'⟫_ℝ = 0 → ⟪x B, x q'⟫_ℝ = 0 → B ∉ s → p ≠ q := by
    rintro s s' p p' q q' hs hs' n h1 h2 h3 h4 o o' Bp Bp' Bq' Bs rfl
    have pB : p ≠ B := by rintro rfl; exact Bs h1
    have pp : p ≠ p' := by rintro rfl; exact Bp Bp'
    have := one_perp hx pB (isym o) (isym Bp') (isym o') (isym Bq')
    subst this
    exact n (base_ext hx hs hs' pp h1 h2 h3 h4)
  have eu := det b1 b2 n12 e1 f1 e2 f2 ax.ef au.ef Be Bf Bu' (off B hB).1
  have ev := det b1 b3 n13 e1 f1 e3 f3 ax.ef av.ef Be Bf Bv' (off B hB).1
  have uv := det b2 b3 n23 e2 f2 e3 f3 au.ef av.ef Bu Bu' Bv' (off B hB).2.1
  have ru : R x u B C := R_of_blocked hx au.ef au.eg au.fg Bu' Cu''
  have rv : R x v B C := R_of_blocked hx av.ef av.eg av.fg Bv' Cv''
  obtain ⟨k₁, k₂, k₃, p1, p2, p3, i⟩ := ax.inner
  have fg : f ≠ g := by rintro rfl; exact Bg Bf
  have get : ∀ z, e ≠ z → ⟪x A, x z⟫_ℝ = 0 → R x z B C → ∃ w, w ≠ 0 ∧ ⟪x z, x f⟫_ℝ = k₃ * ⟪x A, x g⟫_ℝ * w ∧ ⟪x z, x g⟫_ℝ = -(k₂ * ⟪x A, x f⟫_ℝ * w) ∧
      w * (k₁ * ⟪x B, x e⟫_ℝ * ⟪x C, x e⟫_ℝ * (k₂ * k₃ * (k₃ * ⟪x A, x g⟫_ℝ ^ 2 + k₂ * ⟪x A, x f⟫_ℝ ^ 2)) + k₂ ^ 2 * k₃ ^ 2 * (⟪x A, x f⟫_ℝ * ⟪x A, x g⟫_ℝ * ⟪x B, x g⟫_ℝ * ⟪x C, x f⟫_ℝ)) +
        ⟪x z, x e⟫_ℝ * (k₁ * k₂ * k₃ * (⟪x B, x g⟫_ℝ * ⟪x C, x e⟫_ℝ * ⟪x A, x f⟫_ℝ - ⟪x B, x e⟫_ℝ * ⟪x C, x f⟫_ℝ * ⟪x A, x g⟫_ℝ)) = 0 := by
    intro z ez Az r
    unfold R at r
    rw [i, Ae] at Az
    rw [i z z, i B C, i z B, i z C, Bf, Cg] at r
    obtain ⟨w, w1, w2, w3⟩ := root_form (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) (Af := ⟪x A, x f⟫_ℝ) (uf := ⟪x z, x f⟫_ℝ) (ug := ⟪x z, x g⟫_ℝ) (ue := ⟪x z, x e⟫_ℝ) (Be := ⟪x B, x e⟫_ℝ) (Ce := ⟪x C, x e⟫_ℝ) (Bg := ⟪x B, x g⟫_ℝ) (Cf := ⟪x C, x f⟫_ℝ) p2.ne' p3.ne' Ag
      (by linear_combination Az) (by linear_combination r)
    have w0 : w ≠ 0 := by
      rintro rfl
      exact ez (one_perp hx fg ax.ef ax.eg (by rw [w1, mul_zero]) (by rw [w2]; simp))
    exact ⟨w, w0, w1, w2, (mul_eq_zero.1 w3).resolve_left w0⟩
  obtain ⟨w, w0, w1, w2, w3⟩ := get u eu Au ru
  obtain ⟨z, z0, z1, z2, z3⟩ := get v ev Av rv
  -- the equation is not zero: the common normal of `A` and `B`
  have nn : 0 < k₁ * (k₂ * k₃ * ⟪x A, x f⟫_ℝ * ⟪x B, x g⟫_ℝ) ^ 2 + k₂ * k₃ * (k₁ * ⟪x B, x e⟫_ℝ) ^ 2 * (k₃ * ⟪x A, x g⟫_ℝ ^ 2 + k₂ * ⟪x A, x f⟫_ℝ ^ 2) := by positivity
  have full : ∀ Γ Δ : ℝ, Γ = k₁ * ⟪x B, x e⟫_ℝ * ⟪x C, x e⟫_ℝ * (k₂ * k₃ * (k₃ * ⟪x A, x g⟫_ℝ ^ 2 + k₂ * ⟪x A, x f⟫_ℝ ^ 2)) + k₂ ^ 2 * k₃ ^ 2 * (⟪x A, x f⟫_ℝ * ⟪x A, x g⟫_ℝ * ⟪x B, x g⟫_ℝ * ⟪x C, x f⟫_ℝ) →
      Δ = k₁ * k₂ * k₃ * (⟪x B, x g⟫_ℝ * ⟪x C, x e⟫_ℝ * ⟪x A, x f⟫_ℝ - ⟪x B, x e⟫_ℝ * ⟪x C, x f⟫_ℝ * ⟪x A, x g⟫_ℝ) →
      (k₁ * ⟪x B, x e⟫_ℝ) * Γ + (k₂ * k₃ * ⟪x A, x f⟫_ℝ * ⟪x B, x g⟫_ℝ) * Δ = ⟪x C, x e⟫_ℝ *
        (k₁ * (k₂ * k₃ * ⟪x A, x f⟫_ℝ * ⟪x B, x g⟫_ℝ) ^ 2 + k₂ * k₃ * (k₁ * ⟪x B, x e⟫_ℝ) ^ 2 * (k₃ * ⟪x A, x g⟫_ℝ ^ 2 + k₂ * ⟪x A, x f⟫_ℝ ^ 2)) := by
    rintro Γ Δ rfl rfl; ring
  have full := full _ _ rfl rfl
  have prop : z * ⟪x u, x e⟫_ℝ = w * ⟪x v, x e⟫_ℝ := by
    revert w3 z3 full
    generalize k₁ * ⟪x B, x e⟫_ℝ * ⟪x C, x e⟫_ℝ * (k₂ * k₃ * (k₃ * ⟪x A, x g⟫_ℝ ^ 2 + k₂ * ⟪x A, x f⟫_ℝ ^ 2)) + k₂ ^ 2 * k₃ ^ 2 * (⟪x A, x f⟫_ℝ * ⟪x A, x g⟫_ℝ * ⟪x B, x g⟫_ℝ * ⟪x C, x f⟫_ℝ) = Γ
    generalize k₁ * k₂ * k₃ * (⟪x B, x g⟫_ℝ * ⟪x C, x e⟫_ℝ * ⟪x A, x f⟫_ℝ - ⟪x B, x e⟫_ℝ * ⟪x C, x f⟫_ℝ * ⟪x A, x g⟫_ℝ) = Δ
    intro w3 z3 full
    have Δ0 : Δ ≠ 0 := by
      rintro rfl
      have : Γ = 0 := by
        have : w * Γ = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left w0
      rw [this] at full
      exact mul_ne_zero Ce nn.ne' (by linarith)
    apply mul_left_cancel₀ Δ0
    linear_combination z * w3 - w * z3
  have par : ∀ m, z * ⟪x u, x m⟫_ℝ = w * ⟪x v, x m⟫_ℝ := by
    intro m
    rw [i u m, i v m, w1, w2, z1, z2]
    linear_combination (k₁ * ⟪x m, x e⟫_ℝ) * prop
  have h1 := par u; have h2 := par v
  have cs := cs_lt hx uv
  rw [real_inner_comm (x u) (x v)] at h1
  have : z * (⟪x u, x v⟫_ℝ ^ 2 - ⟪x u, x u⟫_ℝ * ⟪x v, x v⟫_ℝ) = 0 := by linear_combination ⟪x u, x v⟫_ℝ * h2 - ⟪x v, x v⟫_ℝ * h1
  rcases mul_eq_zero.1 this with h | h
  · exact z0 h
  · linarith

/-- **At most two of the bases missed by three rays have all their axes blocked** (the last remark of 096). -/
theorem two_blocked (hs : System x F) {S : Finset V} (hS : Sel x S) (c3 : S.card = 3) :
    ((missed F S).filter fun t => ∀ v ∈ t, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨t, h1, t₂, h2, t₃, h3, n12, n13, n23⟩ := Finset.two_lt_card.1 hc
  have m : ∀ {u}, u ∈ (missed F S).filter (fun t => ∀ v ∈ t, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0) → IsBase x u ∧ (∀ s ∈ S, s ∉ u) ∧ ∀ v ∈ u, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0 := by
    intro u hu
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hu
    obtain ⟨h3, h4⟩ := mem_missed.1 h1
    exact ⟨hs.base u h3, fun s hs' h => h4 s h hs', h2⟩
  refine no_three_blocked hs.rays hS c3 (m h1).1 (m h2).1 (m h3).1 n12 n13 n23 (fun s hs' => ⟨(m h1).2.1 s hs', (m h2).2.1 s hs', (m h3).2.1 s hs'⟩) ?_
  rintro u (rfl | rfl | rfl)
  exacts [(m h1).2.2, (m h2).2.2, (m h3).2.2]

/-- **096, second part**: three rays without a right angle miss at least four bases, if five miss at least two (064zzh). -/
theorem three_miss_four (h5 : FiveMissTwo) : ThreeMissFour := by
  intro V x F hs S hS c3
  have h3 := three_miss_three (le_refl 3) V x F hs S hS c3
  by_contra hc
  have h := two_blocked hs hS c3
  have : ((missed F S).filter fun t => ∀ v ∈ t, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0) = missed F S := by
    rw [Finset.filter_eq_self]
    intro t ht v hv
    by_contra h
    push Not at h
    obtain ⟨e1, e2⟩ := missed_insert ht hv
    have := four_miss_three h5 V x F hs _ (hS.insert (v := v) fun s hs' => isym' (h s hs')) (by omega)
    omega
  rw [this] at h; omega

/-- **The remark at equality**: three rays that miss exactly four bases can be enlarged in at least two of them, and then miss exactly three. -/
theorem equality_three (h5 : FiveMissTwo) (hs : System x F) {S : Finset V} (hS : Sel x S) (c3 : S.card = 3) (c4 : (missed F S).card = 4) :
    2 ≤ ((missed F S).filter fun t => ∃ v ∈ t, Sel x (insert v S) ∧ (missed F (insert v S)).card = 3).card := by
  have h := two_blocked hs hS c3
  have e := Finset.card_filter_add_card_filter_not (s := missed F S) (fun t => ∀ v ∈ t, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0)
  have sub : (missed F S).filter (fun t => ¬∀ v ∈ t, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0) ⊆ (missed F S).filter fun t => ∃ v ∈ t, Sel x (insert v S) ∧ (missed F (insert v S)).card = 3 := by
    intro t ht
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht
    push Not at h2
    obtain ⟨v, hv, h3⟩ := h2
    have sel := hS.insert (v := v) fun s hs' => isym' (h3 s hs')
    obtain ⟨e1, e2⟩ := missed_insert h1 hv
    have := four_miss_three h5 V x F hs _ sel (by omega)
    exact Finset.mem_filter.2 ⟨h1, v, hv, sel, by omega⟩
  have := Finset.card_le_card sub
  omega

/-- **Centres and arbitrary bases**: bases through four rays without a right angle and two further bases, or through three such rays and
three further bases, have a colouring. -/
theorem centres (h5 : FiveMissTwo) (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {S : Finset V} (hS : Sel x S)
    (h : (S.card = 4 ∧ (missed F S).card ≤ 2) ∨ (S.card = 3 ∧ (missed F S).card ≤ 3)) :
    ∃ c : Set V, NoRightAngle x c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  by_contra hc
  push Not at hc
  have hs : System x F := ⟨hx, hF, fun c hc' => hc c hc'⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := four_miss_three h5 V x F hs S hS h1; omega
  · have := three_miss_four h5 V x F hs S hS h1; omega

/-- **The sums of multiplicities**: at most `T - 4`, `T - 3`, `T - 2` over three, four, five rays without a right angle. -/
theorem sums (h5 : FiveMissTwo) (hs : System x F) {S : Finset V} (hS : Sel x S) :
    (S.card = 3 → ∑ s ∈ S, mult F s + 4 ≤ F.card) ∧ (S.card = 4 → ∑ s ∈ S, mult F s + 3 ≤ F.card) ∧ (S.card = 5 → ∑ s ∈ S, mult F s + 2 ≤ F.card) := by
  have h := count hs.base hS
  exact ⟨fun c => by have := three_miss_four h5 V x F hs S hS c; omega, fun c => by have := four_miss_three h5 V x F hs S hS c; omega,
    fun c => by have := h5 V x F hs S hS c; omega⟩

/-- **The bound on shared rays (096c), now from 064zzh alone.** -/
theorem shared_bound (h5 : FiveMissTwo) (hs : System x F) {S : Finset V} (hS : Sel x S) : ∑ s ∈ S, (mult F s - 1) + 7 ≤ F.card :=
  SharedRays.shared_bound h5 (four_miss_three h5) (three_miss_four h5) hs hS

end MissThree
