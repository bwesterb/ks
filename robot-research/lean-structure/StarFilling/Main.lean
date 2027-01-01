import StarFilling.OneMiss

/-!
# The theorem of 064m, and the octant rules of 064p

`Misses k m` (library SharedRays): in every uncolourable list of bases of distinct rays of real three-space, every `k` rays
without a right angle miss at least `m` bases of the list.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SevenApart SharedRays
open Classical

namespace StarFilling

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

/-- A base with its three rays named as a frame. -/
theorem exists_miss (hx : IsRays x) {t₀ : Finset V} (h0 : IsBase x t₀) : ∃ e f g, Miss x t₀ e f g ∧ ∀ v ∈ t₀, v = e ∨ v = f ∨ v = g := by
  obtain ⟨e, he⟩ : t₀.Nonempty := Finset.card_pos.1 (by rw [h0.card_eq]; norm_num)
  obtain ⟨f, hf, g, hg, ef, eg, fg, h⟩ := base_split h0 he
  exact ⟨e, f, g, ⟨⟨hx, ef, eg, fg⟩, he, hf, hg⟩, h⟩

/-- A ray outside the base that blocks one axis blocks no other. -/
theorem blocks_one (hx : IsRays x) {t₀ : Finset V} (h0 : IsBase x t₀) {e f A : V} (he : e ∈ t₀) (hf : f ∈ t₀) (ef : ⟪x e, x f⟫_ℝ = 0) (hA : A ∉ t₀)
    (Ae : ⟪x A, x e⟫_ℝ = 0) : ⟪x A, x f⟫_ℝ ≠ 0 := by
  intro Af
  have := separate hx h0 hA he hf Ae Af
  rw [this] at ef
  exact (self_pos hx f).ne' ef

/-- A selection that misses exactly `t₀` in an uncolourable system: every axis of `t₀` has a blocker. -/
theorem all_blocked (hs : System x F) {S : Finset V} (hS : Sel x S) {t₀ : Finset V} (hm : missed F S = {t₀}) : ∀ v ∈ t₀, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0 := by
  intro v hv
  by_contra hc
  push Not at hc
  have ht : t₀ ∈ missed F S := by rw [hm]; simp
  obtain ⟨-, h2⟩ := missed_insert ht hv
  have h3 := Finset.card_pos.2 (hs.miss (hS.insert fun s hs' => isym' (hc s hs')))
  rw [hm, Finset.card_singleton] at h2
  omega

/-- **Four rays without a right angle never miss exactly one base** (064m). -/
theorem no_single_miss (hs : System x F) {S : Finset V} (hS : Sel x S) (c4 : S.card ≤ 4) : (missed F S).card ≠ 1 := by
  intro h1
  obtain ⟨t₀, hm⟩ := Finset.card_eq_one.1 h1
  have hx := hs.rays
  obtain ⟨tF, off⟩ := mem_missed.1 (show t₀ ∈ missed F S by rw [hm]; simp)
  have h0 := hs.base t₀ tF
  have out : ∀ s ∈ S, s ∉ t₀ := fun s h h' => off s h' h
  have hit : ∀ t ∈ F, t ≠ t₀ → Hits (S : Set V) t := by
    intro t ht tt
    by_contra hc
    have : t ∈ missed F S := mem_missed.2 ⟨ht, fun a ha h' => hc ⟨a, ha, h'⟩⟩
    rw [hm, Finset.mem_singleton] at this; exact tt this
  have bl := all_blocked hs hS hm
  obtain ⟨e, f, g, m, -⟩ := exists_miss hx h0
  obtain ⟨A, hA, Ae⟩ := bl e m.he
  obtain ⟨B, hB, Bf⟩ := bl f m.hf
  obtain ⟨C, hC, Cg⟩ := bl g m.hg
  have ax := m.ax
  have b1 : ∀ {s a b : V}, s ∈ S → a ∈ t₀ → b ∈ t₀ → ⟪x a, x b⟫_ℝ = 0 → ⟪x s, x a⟫_ℝ = 0 → ⟪x s, x b⟫_ℝ ≠ 0 :=
    fun hs' ha hb ab h => blocks_one hx h0 ha hb ab (out _ hs') h
  have Af := b1 hA m.he m.hf ax.ef Ae
  have Ag := b1 hA m.he m.hg ax.eg Ae
  have Be := b1 hB m.hf m.he (isym ax.ef) Bf
  have Bg := b1 hB m.hf m.hg ax.fg Bf
  have Ce := b1 hC m.hg m.he (isym ax.eg) Cg
  have Cf := b1 hC m.hg m.hf (isym ax.fg) Cg
  have AB : A ≠ B := by rintro rfl; exact Af Bf
  have AC : A ≠ C := by rintro rfl; exact Ag Cg
  have BC : B ≠ C := by rintro rfl; exact Bg Cg
  have o : ∀ {p q : V}, p ∈ S → q ∈ S → p ≠ q → ⟪x p, x q⟫_ℝ ≠ 0 := fun hp hq n => hS _ hp _ hq n
  by_cases hD : ∃ D ∈ S, D ≠ A ∧ D ≠ B ∧ D ≠ C
  · obtain ⟨D, hD, DA, DB, DC⟩ := hD
    have all : ∀ s ∈ S, s = A ∨ s = B ∨ s = C ∨ s = D := by
      intro s hs'
      by_contra hc
      push Not at hc
      have : ({s, A, B, C, D} : Finset V) ⊆ S := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl <;> assumption
      have h5 := Finset.card_le_card this
      rw [Finset.card_insert_of_notMem (by simp [hc]), Finset.card_insert_of_notMem (by simp [AB, AC, DA.symm]), Finset.card_insert_of_notMem (by simp [BC, DB.symm]),
        Finset.card_pair DC.symm] at h5
      omega
    have q : Quad x A B C D := ⟨AB, AC, DA.symm, BC, DB.symm, DC.symm, o hA hB AB, o hA hC AC, o hA hD DA.symm, o hB hC BC, o hB hD DB.symm, o hC hD DC.symm⟩
    have hit4 : ∀ t ∈ F, t ≠ t₀ → A ∈ t ∨ B ∈ t ∨ C ∈ t ∨ D ∈ t := by
      intro t ht tt
      obtain ⟨s, st, hs'⟩ := hit t ht tt
      rcases all s hs' with rfl | rfl | rfl | rfl <;> simp [st]
    -- witnesses
    have wit : ∀ {P Q T U a : V}, a ∈ t₀ → ⟪x P, x a⟫_ℝ = 0 → (∀ s ∈ S, s ≠ P → ⟪x s, x a⟫_ℝ ≠ 0) → (∀ s ∈ S, s = P ∨ s = Q ∨ s = T ∨ s = U) →
        R x P Q T ∨ R x P Q U ∨ R x P T U := by
      intro P Q T U a ha Pa only al
      obtain ⟨p, hp, r, hr, pP, rP, pr, w⟩ := single_witness hs hS ha hit Pa only
      rcases (al p hp).resolve_left pP with rfl | rfl | rfl <;> rcases (al r hr).resolve_left rP with rfl | rfl | rfl
      · exact absurd rfl pr
      · exact Or.inl w
      · exact Or.inr (Or.inl w)
      · exact Or.inl w.symm
      · exact absurd rfl pr
      · exact Or.inr (Or.inr w)
      · exact Or.inr (Or.inl w.symm)
      · exact Or.inr (Or.inr w.symm)
      · exact absurd rfl pr
    have only : ∀ {P a : V}, (∀ s, (s = A ∨ s = B ∨ s = C ∨ s = D) → s ≠ P → ⟪x s, x a⟫_ℝ ≠ 0) → ∀ s ∈ S, s ≠ P → ⟪x s, x a⟫_ℝ ≠ 0 :=
      fun h s hs' n => h s (all s hs') n
    have allB : ∀ s ∈ S, s = B ∨ s = A ∨ s = C ∨ s = D := fun s h => by rcases all s h with h | h | h | h <;> simp [h]
    have allC : ∀ s ∈ S, s = C ∨ s = A ∨ s = B ∨ s = D := fun s h => by rcases all s h with h | h | h | h <;> simp [h]
    by_cases De : ⟪x D, x e⟫_ℝ = 0
    · -- `A` and `D` block `e`
      have Df := b1 hD m.he m.hf ax.ef De
      have Dg := b1 hD m.he m.hg ax.eg De
      have m' : Miss x t₀ f g e := ⟨⟨hx, ax.fg, isym ax.ef, isym ax.eg⟩, m.hf, m.hg, m.he⟩
      have q' : Quad x B C A D := ⟨BC, AB.symm, DB.symm, AC.symm, DC.symm, DA.symm, q.bc, isym' q.ab, q.bd, isym' q.ac, q.cd, q.ad⟩
      refine double_block hs m' q' (fun t ht tt => by rcases hit4 t ht tt with h | h | h | h <;> simp [h]) Bf Bg Be Cf Cg Ce Af Ag Ae Df Dg De
        (wit m.hf Bf (only ?_) fun s h => by rcases all s h with h | h | h | h <;> simp [h])
        (wit m.hg Cg (only ?_) fun s h => by rcases all s h with h | h | h | h <;> simp [h])
      · rintro s (rfl | rfl | rfl | rfl) n
        exacts [Af, absurd rfl n, Cf, Df]
      · rintro s (rfl | rfl | rfl | rfl) n
        exacts [Ag, Bg, absurd rfl n, Dg]
    by_cases Df : ⟪x D, x f⟫_ℝ = 0
    · have Dg := b1 hD m.hf m.hg ax.fg Df
      have m' : Miss x t₀ e g f := ⟨ax.swap, m.he, m.hg, m.hf⟩
      have q' : Quad x A C B D := q.swapBC
      refine double_block hs m' q' (fun t ht tt => by rcases hit4 t ht tt with h | h | h | h <;> simp [h]) Ae Ag Af Ce Cg Cf Be Bg Bf De Dg Df
        (wit m.he Ae (only ?_) fun s h => by rcases all s h with h | h | h | h <;> simp [h])
        (wit m.hg Cg (only ?_) fun s h => by rcases all s h with h | h | h | h <;> simp [h])
      · rintro s (rfl | rfl | rfl | rfl) n
        exacts [absurd rfl n, Be, Ce, De]
      · rintro s (rfl | rfl | rfl | rfl) n
        exacts [Ag, Bg, absurd rfl n, Dg]
    have wA := wit m.he Ae (only (by
      rintro s (rfl | rfl | rfl | rfl) n
      exacts [absurd rfl n, Be, Ce, De])) all
    have wB := wit m.hf Bf (only (by
      rintro s (rfl | rfl | rfl | rfl) n
      exacts [Af, absurd rfl n, Cf, Df])) allB
    by_cases Dg : ⟪x D, x g⟫_ℝ = 0
    · exact double_block hs m q hit4 Ae Af Ag Be Bf Bg Ce Cf Cg De Df Dg wA wB
    · have wC := wit m.hg Cg (only (by
        rintro s (rfl | rfl | rfl | rfl) n
        exacts [Ag, Bg, absurd rfl n, Dg])) allC
      exact three_single hs m q hit4 Ae Af Ag Be Bf Bg Ce Cf Cg wA wB wC De Df Dg
  · -- only three rays: two right angles on one triple
    push Not at hD
    have all : ∀ s ∈ S, s = A ∨ s = B ∨ s = C := by
      intro s hs'
      by_contra hc
      push Not at hc
      exact hc.2.2 (hD s hs' hc.1 hc.2.1)
    obtain ⟨p, hp, r, hr, pA, rA, pr, w⟩ := single_witness hs hS m.he hit Ae (by
      intro s hs' n; rcases all s hs' with rfl | rfl | rfl
      exacts [absurd rfl n, Be, Ce])
    obtain ⟨p', hp', r', hr', pB, rB, pr', w'⟩ := single_witness hs hS m.hf hit Bf (by
      intro s hs' n; rcases all s hs' with rfl | rfl | rfl
      exacts [Af, absurd rfl n, Cf])
    have w1 : R x A B C := by
      rcases (all p hp).resolve_left pA with rfl | rfl <;> rcases (all r hr).resolve_left rA with rfl | rfl
      exacts [absurd rfl pr, w, w.symm, absurd rfl pr]
    have w2 : R x B A C := by
      rcases all p' hp' with rfl | rfl | rfl <;> rcases all r' hr' with rfl | rfl | rfl
      exacts [absurd rfl pr', absurd rfl rB, w', absurd rfl pB, absurd rfl pB, absurd rfl pB, w'.symm, absurd rfl rB, absurd rfl pr']
    exact w1.unique hx AB (o hA hC AC) (o hB hC BC) w2

/-- Two bases with two common rays are equal. -/
theorem base_ext (hx : IsRays x) {t t' : Finset V} (ht : IsBase x t) (ht' : IsBase x t') {a b : V} (ab : a ≠ b) (h1 : a ∈ t) (h2 : b ∈ t) (h3 : a ∈ t') (h4 : b ∈ t') : t = t' := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    by_cases va : v = a
    · exact va ▸ h3
    by_cases vb : v = b
    · exact vb ▸ h4
    exact third_mem hx ht' h3 h4 ab (base_orth ht hv h1 va) (base_orth ht hv h2 vb)
  · rw [ht.card_eq, ht'.card_eq]

/-- **Three rays without a right angle never miss exactly two bases** (064m, section 5). -/
theorem no_double_miss (hs : System x F) {S : Finset V} (hS : Sel x S) (c3 : S.card ≤ 3) : (missed F S).card ≠ 2 := by
  intro h2
  have hx := hs.rays
  obtain ⟨t₀, t₁, n01, hm⟩ := Finset.card_eq_two.1 h2
  have m0 : t₀ ∈ missed F S := by rw [hm]; simp
  have m1 : t₁ ∈ missed F S := by rw [hm]; simp
  obtain ⟨tF, off⟩ := mem_missed.1 m0
  obtain ⟨tF', off'⟩ := mem_missed.1 m1
  have h0 := hs.base t₀ tF
  have h1 := hs.base t₁ tF'
  -- every axis of both bases is blocked
  have bl : ∀ t ∈ missed F S, ∀ v ∈ t, ∃ s ∈ S, ⟪x s, x v⟫_ℝ = 0 := by
    intro t ht v hv
    by_contra hc
    push Not at hc
    have sel := hS.insert (v := v) fun s hs' => isym' (hc s hs')
    obtain ⟨e1, e2⟩ := missed_insert ht hv
    have e3 := Finset.card_pos.2 (hs.miss sel)
    exact no_single_miss hs sel (by omega) (by omega)
  obtain ⟨e, f, g, m, mem⟩ := exists_miss hx h0
  obtain ⟨A, hA, Ae⟩ := bl t₀ m0 e m.he
  obtain ⟨B, hB, Bf⟩ := bl t₀ m0 f m.hf
  obtain ⟨C, hC, Cg⟩ := bl t₀ m0 g m.hg
  have ax := m.ax
  have b1 : ∀ {s a b : V}, s ∈ S → a ∈ t₀ → b ∈ t₀ → ⟪x a, x b⟫_ℝ = 0 → ⟪x s, x a⟫_ℝ = 0 → ⟪x s, x b⟫_ℝ ≠ 0 :=
    fun hs' ha hb ab h => blocks_one hx h0 ha hb ab (fun h' => off _ h' hs') h
  have Af := b1 hA m.he m.hf ax.ef Ae
  have Ag := b1 hA m.he m.hg ax.eg Ae
  have Be := b1 hB m.hf m.he (isym ax.ef) Bf
  have Bg := b1 hB m.hf m.hg ax.fg Bf
  have Ce := b1 hC m.hg m.he (isym ax.eg) Cg
  have Cf := b1 hC m.hg m.hf (isym ax.fg) Cg
  have AB : A ≠ B := by rintro rfl; exact Af Bf
  have AC : A ≠ C := by rintro rfl; exact Ag Cg
  have BC : B ≠ C := by rintro rfl; exact Bg Cg
  have all : ∀ s ∈ S, s = A ∨ s = B ∨ s = C := by
    intro s hs'
    by_contra hc
    push Not at hc
    have : ({s, A, B, C} : Finset V) ⊆ S := by
      intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> assumption
    have h5 := Finset.card_le_card this
    rw [Finset.card_insert_of_notMem (by simp [hc]), Finset.card_insert_of_notMem (by simp [AB, AC]), Finset.card_pair BC] at h5
    omega
  -- each of the three rays blocks an axis of the second base
  have bl1 : ∀ s ∈ S, ∃ a ∈ t₁, ⟪x s, x a⟫_ℝ = 0 := by
    choose! β hβ using bl t₁ m1
    have inj : Set.InjOn β t₁ := by
      intro a ha b hb e'
      by_contra n
      exact n (separate hx h1 (fun h => off' _ h (hβ a ha).1) ha hb (hβ a ha).2 (by rw [e']; exact (hβ b hb).2))
    have im : t₁.image β = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro s hs'; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs'; exact (hβ a ha).1
      · rw [Finset.card_image_of_injOn inj, h1.card_eq]; exact c3
    intro s hs'
    rw [← im] at hs'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hs'
    exact ⟨a, ha, (hβ a ha).2⟩
  have bl0 : ∀ s ∈ S, ∃ a ∈ t₀, ⟪x s, x a⟫_ℝ = 0 := by
    intro s hs'
    rcases all s hs' with rfl | rfl | rfl
    exacts [⟨e, m.he, Ae⟩, ⟨f, m.hf, Bf⟩, ⟨g, m.hg, Cg⟩]
  -- the two bases are disjoint
  have disj : ∀ w ∈ t₀, w ∉ t₁ := by
    intro w w0 w1
    obtain ⟨s, hs', sw⟩ : ∃ s ∈ S, ⟪x s, x w⟫_ℝ ≠ 0 := by
      rcases mem w w0 with rfl | rfl | rfl
      exacts [⟨B, hB, Be⟩, ⟨A, hA, Af⟩, ⟨A, hA, Ag⟩]
    obtain ⟨a, a0, sa⟩ := bl0 s hs'
    obtain ⟨b, b1', sb⟩ := bl1 s hs'
    have aw : a ≠ w := by rintro rfl; exact sw sa
    have bw : b ≠ w := by rintro rfl; exact sw sb
    have sw' : s ≠ w := by rintro rfl; exact off _ w0 hs'
    have := one_perp hx sw' (isym sa) (base_orth h0 a0 w0 aw) (isym sb) (base_orth h1 b1' w1 bw)
    subst this
    exact n01 (base_ext hx h0 h1 aw a0 w0 b1' w1)
  -- a ray whose two axes are compatible has a witness
  have wit : ∀ s ∈ S, ∀ a ∈ t₀, ∀ b ∈ t₁, ⟪x s, x a⟫_ℝ = 0 → ⟪x s, x b⟫_ℝ = 0 → ⟪x a, x b⟫_ℝ ≠ 0 → (∀ s' ∈ S, s' ≠ s → ⟪x s', x a⟫_ℝ ≠ 0 ∧ ⟪x s', x b⟫_ℝ ≠ 0) →
      ∃ p ∈ S, ∃ r ∈ S, p ≠ s ∧ r ≠ s ∧ p ≠ r ∧ R x s p r := by
    intro s hs' a ha b hb sa sb ab only
    have k1 : NoRightAngle x ({v | v ∈ S ∧ v ≠ s} ∪ {a, b}) := by
      rintro p (hp | hp) r (hr | hr) n
      · exact hS p hp.1 r hr.1 n
      · rcases hr with rfl | hr
        · exact (only p hp.1 hp.2).1
        · rw [Set.mem_singleton_iff.1 hr]; exact (only p hp.1 hp.2).2
      · rcases hp with rfl | hp
        · exact isym' (only r hr.1 hr.2).1
        · rw [Set.mem_singleton_iff.1 hp]; exact isym' (only r hr.1 hr.2).2
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hr
        rcases hp with rfl | rfl <;> rcases hr with rfl | rfl
        exacts [absurd rfl n, ab, isym' ab, absurd rfl n]
    have k2 : ∀ g ∈ ({a, b} : Set V), ⟪x s, x g⟫_ℝ = 0 := by
      intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl <;> assumption
    have k3 : ∀ t ∈ F, s ∉ t → Hits ({v | v ∈ S ∧ v ≠ s} ∪ {a, b}) t := by
      intro t ht st
      by_cases tm : t ∈ missed F S
      · rw [hm, Finset.mem_insert, Finset.mem_singleton] at tm
        rcases tm with rfl | rfl
        exacts [⟨a, ha, Or.inr (by simp)⟩, ⟨b, hb, Or.inr (by simp)⟩]
      · have : ∃ v ∈ t, v ∈ S := by
          by_contra hc; push Not at hc; exact tm (mem_missed.2 ⟨ht, hc⟩)
        obtain ⟨v, vt, vS⟩ := this
        exact ⟨v, vt, Or.inl ⟨vS, fun h => st (h ▸ vt)⟩⟩
    obtain ⟨p, hp, r, hr, n, w⟩ := one_change hs k1 k2 k3 fun k hk => hk.2
    exact ⟨p, hp.1, r, hr.1, hp.2, hr.2, n, w⟩
  obtain ⟨e', he', Ae'⟩ := bl1 A hA
  obtain ⟨f', hf', Bf'⟩ := bl1 B hB
  obtain ⟨g', hg', Cg'⟩ := bl1 C hC
  -- a second blocker of an axis of the second base would leave another axis free
  have uniq : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → ∀ a ∈ t₁, ⟪x p, x a⟫_ℝ = 0 → ⟪x r, x a⟫_ℝ ≠ 0 := by
    intro p hp r hr n a ha pa ra
    choose! β hβ using bl t₁ m1
    have inj : Set.InjOn β (t₁.erase a : Finset V) := by
      intro c hc b hb e'
      have hc := Finset.mem_of_mem_erase (Finset.mem_coe.1 hc)
      have hb := Finset.mem_of_mem_erase (Finset.mem_coe.1 hb)
      by_contra n
      exact n (separate hx h1 (fun h => off' _ h (hβ c hc).1) hc hb (hβ c hc).2 (by rw [e']; exact (hβ b hb).2))
    have sub : (t₁.erase a).image β ⊆ (S.erase p).erase r := by
      intro s hs'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hs'
      obtain ⟨ba, hb⟩ := Finset.mem_erase.1 hb
      have h3 := hβ b hb
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, h3.1⟩⟩
      · intro h'; rw [h'] at h3; exact ba (separate hx h1 (fun h => off' _ h hr) hb ha h3.2 ra)
      · intro h'; rw [h'] at h3; exact ba (separate hx h1 (fun h => off' _ h hp) hb ha h3.2 pa)
    have h4 := Finset.card_le_card sub
    rw [Finset.card_image_of_injOn inj, Finset.card_erase_of_mem ha, h1.card_eq, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨n.symm, hr⟩), Finset.card_erase_of_mem hp] at h4
    omega
  have o : ∀ {p q : V}, p ∈ S → q ∈ S → p ≠ q → ⟪x p, x q⟫_ℝ ≠ 0 := fun hp hq n => hS _ hp _ hq n
  have wA : ⟪x e, x e'⟫_ℝ ≠ 0 → R x A B C := by
    intro h
    obtain ⟨p, hp, r, hr, pA, rA, pr, w⟩ := wit A hA e m.he e' he' Ae Ae' h (by
      intro s hs' n
      refine ⟨?_, uniq A hA s hs' n.symm e' he' Ae'⟩
      rcases all s hs' with rfl | rfl | rfl
      exacts [absurd rfl n, Be, Ce])
    rcases (all p hp).resolve_left pA with rfl | rfl <;> rcases (all r hr).resolve_left rA with rfl | rfl
    exacts [absurd rfl pr, w, w.symm, absurd rfl pr]
  have wB : ⟪x f, x f'⟫_ℝ ≠ 0 → R x B A C := by
    intro h
    obtain ⟨p, hp, r, hr, pA, rA, pr, w⟩ := wit B hB f m.hf f' hf' Bf Bf' h (by
      intro s hs' n
      refine ⟨?_, uniq B hB s hs' n.symm f' hf' Bf'⟩
      rcases all s hs' with rfl | rfl | rfl
      exacts [Af, absurd rfl n, Cf])
    rcases all p hp with rfl | rfl | rfl <;> rcases all r hr with rfl | rfl | rfl
    exacts [absurd rfl pr, absurd rfl rA, w, absurd rfl pA, absurd rfl pA, absurd rfl pA, w.symm, absurd rfl rA, absurd rfl pr]
  have wC : ⟪x g, x g'⟫_ℝ ≠ 0 → R x C A B := by
    intro h
    obtain ⟨p, hp, r, hr, pA, rA, pr, w⟩ := wit C hC g m.hg g' hg' Cg Cg' h (by
      intro s hs' n
      refine ⟨?_, uniq C hC s hs' n.symm g' hg' Cg'⟩
      rcases all s hs' with rfl | rfl | rfl
      exacts [Ag, Bg, absurd rfl n])
    rcases all p hp with rfl | rfl | rfl <;> rcases all r hr with rfl | rfl | rfl
    exacts [absurd rfl pr, w, absurd rfl rA, w.symm, absurd rfl pr, absurd rfl rA, absurd rfl pA, absurd rfl pA, absurd rfl pA]
  -- at most one pair of axes is at a right angle
  have pair : ∀ {a b a' b' : V}, a ∈ t₀ → b ∈ t₀ → a ≠ b → a' ∈ t₁ → b' ∈ t₁ → a' ≠ b' → ⟪x a, x a'⟫_ℝ = 0 → ⟪x b, x b'⟫_ℝ = 0 → False := by
    intro a b a' b' ha hb ab ha' hb' ab' h h'
    have n : a ≠ b' := fun e' => disj a ha (e' ▸ hb')
    have := one_perp hx n (isym h) (base_orth h1 ha' hb' ab') (base_orth h0 hb ha ab.symm) h'
    exact disj b hb (this ▸ ha')
  have ef : e ≠ f := by rintro h; exact Af (h ▸ Ae)
  have eg : e ≠ g := by rintro h; exact Ag (h ▸ Ae)
  have fg : f ≠ g := by rintro h; exact Bg (h ▸ Bf)
  have ef' : e' ≠ f' := by rintro rfl; exact uniq A hA B hB AB e' he' Ae' Bf'
  have eg' : e' ≠ g' := by rintro rfl; exact uniq A hA C hC AC e' he' Ae' Cg'
  have fg' : f' ≠ g' := by rintro rfl; exact uniq B hB C hC BC f' hf' Bf' Cg'
  by_cases h3 : ⟪x e, x e'⟫_ℝ = 0
  · have w1 := wB fun h => pair m.he m.hf ef he' hf' ef' h3 h
    have w2 := wC fun h => pair m.he m.hg eg he' hg' eg' h3 h
    exact w1.symm.unique hx BC (isym' (o hA hB AB)) (isym' (o hA hC AC)) w2.symm
  by_cases h4 : ⟪x f, x f'⟫_ℝ = 0
  · have w2 := wC fun h => pair m.hf m.hg fg hf' hg' fg' h4 h
    exact (wA h3).symm.unique hx AC (o hA hB AB) (isym' (o hB hC BC)) w2
  · exact (wA h3).unique hx AB (o hA hC AC) (o hB hC BC) (wB h4)

/-- **Theorem of 064m, first part**: at most four rays without a right angle miss at least two bases. -/
theorem four_miss_two {k : ℕ} (hk : k ≤ 4) : Misses k 2 := by
  intro V x F hs S hS e
  have h1 := Finset.card_pos.2 (hs.miss hS)
  have h2 := no_single_miss hs hS (by omega)
  omega

/-- **Theorem of 064m, second part**: at most three rays without a right angle miss at least three bases. -/
theorem three_miss_three {k : ℕ} (hk : k ≤ 3) : Misses k 3 := by
  intro V x F hs S hS e
  have h1 := Finset.card_pos.2 (hs.miss hS)
  have h2 := no_single_miss hs hS (by omega)
  have h3 := no_double_miss hs hS (by omega)
  omega

/-- **The form with centres**: bases through at most four rays without a right angle, and one further base, always have a
colouring; with at most three rays two further bases are allowed. -/
theorem centres_and_bases {x : V → E} (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {S : Finset V} (hS : Sel x S)
    (h : (S.card ≤ 4 ∧ (missed F S).card ≤ 1) ∨ (S.card ≤ 3 ∧ (missed F S).card ≤ 2)) :
    ∃ c : Set V, NoRightAngle x c ∧ ∀ t ∈ F, ∃ a ∈ t, a ∈ c := by
  by_contra hc
  push Not at hc
  have hs : System x F := ⟨hx, hF, fun c hc' => hc c hc'⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := four_miss_two h1 V x F hs S hS rfl; omega
  · have := three_miss_three h1 V x F hs S hS rfl; omega

/-- **The sums of multiplicities** in an uncolourable list of `T` bases: at most `T - 2` over four rays without a right angle, at
most `T - 3` over three. -/
theorem multiplicities (hs : System x F) {S : Finset V} (hS : Sel x S) :
    (S.card ≤ 4 → ∑ s ∈ S, mult F s + 2 ≤ F.card) ∧ (S.card ≤ 3 → ∑ s ∈ S, mult F s + 3 ≤ F.card) := by
  have h := count hs.base hS
  exact ⟨fun c => by have := four_miss_two c V x F hs S hS rfl; omega, fun c => by have := three_miss_three c V x F hs S hS rfl; omega⟩

/-! ### The octant rules (064p, section 1) -/

/-- The sign of a blocker `s` at an axis, on the other two coordinates, is that of `r`. -/
def HasSign (x : V → E) (s f g : V) (r : ℝ) : Prop := 0 < r * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ)

/-- **One octant** (064p): a selection misses exactly the base `{e,f,g}` and its interior members lie in one octant with the signs
`p` (for `e`, `f`) and `q` (for `e`, `g`).  Then every axis has a blocker with the sign of this octant. -/
theorem one_octant (hs : System x F) {S : Finset V} (_ : Sel x S) {t₀ : Finset V} (hm : missed F S = {t₀}) {e f g : V} (m : Miss x t₀ e f g)
    {p q : ℝ} (hp : p ^ 2 = 1) (hq : q ^ 2 = 1)
    (int : ∀ s ∈ S, ⟪x s, x e⟫_ℝ ≠ 0 → ⟪x s, x f⟫_ℝ ≠ 0 → ⟪x s, x g⟫_ℝ ≠ 0 → HasSign x s e f p ∧ HasSign x s e g q) :
    (∃ s ∈ S, ⟪x s, x e⟫_ℝ = 0 ∧ HasSign x s f g (p * q)) ∧ (∃ s ∈ S, ⟪x s, x f⟫_ℝ = 0 ∧ HasSign x s e g q) ∧ ∃ s ∈ S, ⟪x s, x g⟫_ℝ = 0 ∧ HasSign x s e f p := by
  have hx := hs.rays
  obtain ⟨tF, off⟩ := mem_missed.1 (show t₀ ∈ missed F S by rw [hm]; simp)
  have h0 := hs.base t₀ tF
  have out : ∀ s ∈ (S : Set V), s ∉ t₀ := fun s h h' => off s h' h
  have hit : ∀ t ∈ F, t ≠ t₀ → Hits (S : Set V) t := by
    intro t ht tt
    by_contra hc
    have : t ∈ missed F S := mem_missed.2 ⟨ht, fun a ha h' => hc ⟨a, ha, h'⟩⟩
    rw [hm, Finset.mem_singleton] at this; exact tt this
  have ax := m.ax
  have hpq : (p * q) ^ 2 = 1 := by rw [mul_pow, hp, hq]; norm_num
  -- the third sign of the octant
  have third : ∀ s ∈ S, ⟪x s, x e⟫_ℝ ≠ 0 → ⟪x s, x f⟫_ℝ ≠ 0 → ⟪x s, x g⟫_ℝ ≠ 0 → 0 < p * q * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ) := by
    intro s hs' h1 h2 h3
    obtain ⟨a, b⟩ := int s hs' h1 h2 h3
    have := mul_pos a b
    have e' : p * (⟪x s, x e⟫_ℝ * ⟪x s, x f⟫_ℝ) * (q * (⟪x s, x e⟫_ℝ * ⟪x s, x g⟫_ℝ)) = p * q * (⟪x s, x f⟫_ℝ * ⟪x s, x g⟫_ℝ) * ⟪x s, x e⟫_ℝ ^ 2 := by ring
    rw [e'] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have bo := fun {a b : V} (ha : a ∈ t₀) (hb : b ∈ t₀) (ab : ⟪x a, x b⟫_ℝ = 0) (s : V) (hs' : s ∈ (S : Set V)) (h : ⟪x s, x a⟫_ℝ = 0) => blocks_one hx h0 ha hb ab (out s hs') h
  refine ⟨?_, ?_, ?_⟩
  · exact blocker_sign hs h0 ax m.he hit hp hq (fun s hs' h1 h2 h3 => ⟨h1, (int s hs' h1 h2 h3).1.le, (int s hs' h1 h2 h3).2.le⟩) out
      fun s hs' h => ⟨bo m.he m.hf ax.ef s hs' h, bo m.he m.hg ax.eg s hs' h⟩
  · have ax' : Axes x f e g := ⟨hx, isym ax.ef, ax.fg, ax.eg⟩
    obtain ⟨s, h1, h2, h3⟩ := blocker_sign hs h0 ax' m.hf hit hp hpq (fun s hs' h1 h2 h3 => ⟨h1, by have := (int s hs' h2 h1 h3).1; rw [HasSign, mul_comm ⟪x s, x e⟫_ℝ] at this; exact this.le,
      (third s hs' h2 h1 h3).le⟩) out fun s hs' h => ⟨bo m.hf m.he (isym ax.ef) s hs' h, bo m.hf m.hg ax.fg s hs' h⟩
    refine ⟨s, h1, h2, ?_⟩
    have e' : p * (p * q) = q := by rw [← mul_assoc, ← pow_two, hp, one_mul]
    rwa [e'] at h3
  · have ax' : Axes x g e f := ⟨hx, isym ax.eg, isym ax.fg, ax.ef⟩
    obtain ⟨s, h1, h2, h3⟩ := blocker_sign hs h0 ax' m.hg hit hq hpq (fun s hs' h1 h2 h3 => ⟨h1, by have := (int s hs' h2 h3 h1).2; rw [HasSign, mul_comm ⟪x s, x e⟫_ℝ] at this; exact this.le,
      by have := third s hs' h2 h3 h1; rw [mul_comm ⟪x s, x f⟫_ℝ] at this; exact this.le⟩) out fun s hs' h => ⟨bo m.hg m.he (isym ax.eg) s hs' h, bo m.hg m.hf (isym ax.fg) s hs' h⟩
    refine ⟨s, h1, h2, ?_⟩
    have e' : q * (p * q) = p := by rw [mul_comm p q, ← mul_assoc, ← pow_two, hq, one_mul]
    rwa [e'] at h3

/-- **No interior** (064p): if every member of the selection blocks an axis, every axis has blockers of both signs; so the
selection has at least six rays. -/
theorem no_interior (hs : System x F) {S : Finset V} (hS : Sel x S) {t₀ : Finset V} (hm : missed F S = {t₀}) {e f g : V} (m : Miss x t₀ e f g)
    (int : ∀ s ∈ S, ⟪x s, x e⟫_ℝ = 0 ∨ ⟪x s, x f⟫_ℝ = 0 ∨ ⟪x s, x g⟫_ℝ = 0) : 6 ≤ S.card := by
  have hx := hs.rays
  obtain ⟨tF, off⟩ := mem_missed.1 (show t₀ ∈ missed F S by rw [hm]; simp)
  have h0 := hs.base t₀ tF
  have noint : ∀ p q : ℝ, ∀ s ∈ S, ⟪x s, x e⟫_ℝ ≠ 0 → ⟪x s, x f⟫_ℝ ≠ 0 → ⟪x s, x g⟫_ℝ ≠ 0 → HasSign x s e f p ∧ HasSign x s e g q := by
    intro p q s hs' h1 h2 h3; rcases int s hs' with h | h | h
    exacts [absurd h h1, absurd h h2, absurd h h3]
  obtain ⟨a1, a2, a3⟩ := one_octant hs hS hm m (p := 1) (q := 1) (by norm_num) (by norm_num) (noint 1 1)
  obtain ⟨b1, b2, b3⟩ := one_octant hs hS hm m (p := -1) (q := 1) (by norm_num) (by norm_num) (noint (-1) 1)
  obtain ⟨c1, c2, c3⟩ := one_octant hs hS hm m (p := 1) (q := -1) (by norm_num) (by norm_num) (noint 1 (-1))
  have two : ∀ a b c : V, (∃ s ∈ S, ⟪x s, x a⟫_ℝ = 0 ∧ HasSign x s b c 1) → (∃ s ∈ S, ⟪x s, x a⟫_ℝ = 0 ∧ HasSign x s b c (-1)) → 2 ≤ (S.filter fun s => ⟪x s, x a⟫_ℝ = 0).card := by
    rintro a b c ⟨s, h1, h2, h3⟩ ⟨s', h1', h2', h3'⟩
    have n : s ≠ s' := by rintro rfl; unfold HasSign at h3 h3'; linarith
    rw [← Finset.card_pair n]
    apply Finset.card_le_card
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp [*]
  have t1 := two e f g (by simpa using a1) (by simpa using b1)
  have t2 := two f e g a2 c2
  have t3 := two g e f a3 b3
  have ax := m.ax
  have d : ∀ a b : V, a ∈ t₀ → b ∈ t₀ → ⟪x a, x b⟫_ℝ = 0 → Disjoint (S.filter fun s => ⟪x s, x a⟫_ℝ = 0) (S.filter fun s => ⟪x s, x b⟫_ℝ = 0) := by
    intro a b ha hb ab
    rw [Finset.disjoint_left]; intro s h h'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
    exact blocks_one hx h0 ha hb ab (fun h'' => off s h'' h1) h2 (Finset.mem_filter.1 h').2
  have u := Finset.card_le_card (show (S.filter fun s => ⟪x s, x e⟫_ℝ = 0) ∪ (S.filter fun s => ⟪x s, x f⟫_ℝ = 0) ∪ (S.filter fun s => ⟪x s, x g⟫_ℝ = 0) ⊆ S from
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d e g m.he m.hg ax.eg, d f g m.hf m.hg ax.fg⟩), Finset.card_union_of_disjoint (d e f m.he m.hf ax.ef)] at u
  omega

end StarFilling
