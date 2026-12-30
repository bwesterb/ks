import ThreeExtraEnds.Same

/-!
# Parts of five bases

`SafeR R F v`: `v` is a boundary ray of `F` at a base without which `F` has a perfect matching by rays with `R`.  For a part of five bases:
`nonsafe` (for some base there is none that avoids `u`), `safe_inR` (`Two.safe_in` for any `R`), `uniq` (avoiding each of two rays, avoiding
both), `both_safe` (a base where both are avoided).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Classical
open SharedDegree TwoExtraEnds
open NoFourfold (NoSquare)

namespace ThreeExtraEnds
variable {V : Type} {G : SimpleGraph V} {T : Finset (Finset V)} {h g p q : V}
variable {P : Finset (Finset (Finset V))} {C : Finset (Finset V)}

/-- As `Two.Safe`, for the rays with `R`. -/
def SafeR (R : V → Prop) (F : Finset (Finset V)) (v : V) : Prop := IsBoundary F v ∧ ∃ A ∈ F, v ∈ A ∧ Matchable (Use R) (F.erase A)

namespace Two
variable (E : Two G T h g p q)
include E

/-- Two bases share at most one ray. -/
theorem one_ray' {A B : Finset V} (hA : A ∈ T) (hB : B ∈ T) (n : A ≠ B) {a b : V} (a1 : a ∈ A) (a2 : a ∈ B) (b1 : b ∈ A) (b2 : b ∈ B) : a = b := by
  by_contra hab
  obtain ⟨w, hw, w1, w2, -⟩ := third (E.three A hA) a1 b1 hab
  by_cases hwB : w ∈ B
  · refine n (Finset.eq_of_subset_of_card_le (fun x hx => ?_) (by rw [E.three A hA, E.three B hB]))
    by_contra hxB
    exact hab (hit_le E.square (E.three B hB) (E.clique B hB) hxB a2 b2 (E.clique A hA x hx a a1 fun e => hxB (e ▸ a2))
      (E.clique A hA x hx b b1 fun e => hxB (e ▸ b2)))
  · exact hab (hit_le E.square (E.three B hB) (E.clique B hB) hwB a2 b2 (E.clique A hA w hw a a1 w1) (E.clique A hA w hw b b1 w2))

variable (hs : Strict (baseGraph V) T ∅ P C)
include hs

theorem nb_two {F : Finset (Finset V)} (hF : F ∈ P) (hF5 : F.card = 5 ∧ (bd F).card = 5) {A : Finset V} (hA : A ∈ F) : (nb F A).card = 2 := by
  obtain ⟨v, hv, hb⟩ := E.one_each hs hF hF5 A hA
  have a := E.setting.deg_add (subD hs hF) hA
  have b := bd_le_one E.setting (subD hs hF) (hs.critical F hF) (by omega) hA
  have := Finset.card_pos.2 ⟨v, Finset.mem_filter.2 ⟨hv, hb⟩⟩
  omega

/-- For some base there is no matching of the others without `u`. -/
theorem nonsafe {F : Finset (Finset V)} (hF : F ∈ P) (hF5 : F.card = 5 ∧ (bd F).card = 5) {u : V} (hu : Inside u F) :
    ∃ U ∈ F, ¬Matchable (Use (· ≠ u)) (F.erase U) := by
  have hT := subD hs hF
  obtain ⟨A₁, h1, A₂, h2, n, k1, k2⟩ := hu
  have hn := E.nb_two hs hF hF5 h1
  have m2 : A₂ ∈ nb F A₁ := mem_nb.2 ⟨h2, n, u, k1, k2⟩
  obtain ⟨Y, hY, nY⟩ := Finset.exists_mem_ne (by omega : 1 < (nb F A₁).card) A₂
  obtain ⟨Y1, Y2⟩ := mem_nb.1 hY
  refine ⟨Y, Y1, fun ⟨m, hm⟩ => ?_⟩
  obtain ⟨a1, ⟨a2, v, a3, a4, a5⟩, -⟩ := hm A₁ (Finset.mem_erase.2 ⟨Y2.1, h1⟩)
  obtain ⟨b1, b2⟩ := Finset.mem_erase.1 a1
  have e : m A₁ = A₂ := by
    by_contra n'
    have hsub : ({A₂, Y, m A₁} : Finset (Finset V)) ⊆ nb F A₁ := by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      exacts [m2, hY, mem_nb.2 ⟨b2, a2, v, a4, a5⟩]
    have := Finset.card_le_card hsub
    rw [Finset.card_eq_three.2 ⟨A₂, Y, m A₁, nY.symm, Ne.symm n', Ne.symm b1, rfl⟩] at this
    omega
  exact a3 (E.one_ray' (hT h1) (hT h2) n a4 (e ▸ a5) k1 k2)

/-- A colouring by rays with `R` of four of five bases gives a boundary ray at a base without which there is a matching with `R`, if there is
such a base at all, and the fifth base is none. -/
theorem safe_inR {R : V → Prop} {F : Finset (Finset V)} (hF : F ∈ P) (h5 : F.card = 5) {A₁ : Finset V} (hA1 : A₁ ∈ F) (hM1 : Matchable (Use R) (F.erase A₁))
    {U : Finset V} (hU : ¬Matchable (Use R) (F.erase U)) {c : Set V} (hc : Ind G c)
    (hR : ∀ v ∈ c, R v) (hm : ∀ A ∈ F.erase U, ∃ v ∈ A, v ∈ c) : ∃ v ∈ c, SafeR R F v := by
  have hT := subD hs hF
  set M₀ := F.filter fun A => ∃ v B, v ∈ A ∧ v ∈ c ∧ B ∈ F ∧ B ≠ A ∧ v ∈ B with hM0
  have ex : ∀ A, ∃ v B, A ∈ M₀ → v ∈ A ∧ v ∈ c ∧ B ∈ F ∧ B ≠ A ∧ v ∈ B := fun A => by
    by_cases e : A ∈ M₀
    · obtain ⟨v, B, h1⟩ := (Finset.mem_filter.1 e).2; exact ⟨v, B, fun _ => h1⟩
    · exact ⟨h, A, fun h1 => absurd h1 e⟩
  choose v m hvm using ex
  have MF : ∀ {A}, A ∈ M₀ → A ∈ F := fun hA => (Finset.mem_filter.1 hA).1
  have hmat : Matchable (Use R) M₀ := ⟨m, fun A hA => by
    obtain ⟨h1, h2, h3, h4, h6⟩ := hvm A hA
    have hm : m A ∈ M₀ := Finset.mem_filter.2 ⟨h3, v A, A, h6, h2, MF hA, h4.symm, h1⟩
    refine ⟨hm, ⟨h4.symm, v A, hR _ h2, h1, h6⟩, ?_⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := hvm _ hm
    have e : v (m A) = v A := by
      by_contra n; exact hc _ g2 _ h2 (E.clique _ (hT h3) _ g1 _ h6 n)
    rw [e] at g5
    rcases E.two _ (hT g3) _ (hT h3) _ (hT (MF hA)) _ g5 h6 h1 with e1 | e1 | e1
    · exact absurd e1 g4
    · exact e1
    · exact absurd e1 h4⟩
  obtain ⟨M, h1, h2, h3, h4⟩ := OneException.exists_max_superset (fun A hA => MF hA) hmat
  have h6 := h4 _ (Finset.erase_subset _ _) hM1
  rw [Finset.card_erase_of_mem hA1, h5] at h6
  have h7 := even_of_matchable h3
  have h8 := Finset.card_le_card h2
  have h9 : M.card = 4 := by obtain ⟨k, hk⟩ := h7; omega
  have h10 := Finset.card_sdiff_add_card_eq_card h2
  obtain ⟨A, hA⟩ := Finset.card_eq_one.1 (by omega : (F \ M).card = 1)
  have hAM : A ∈ F \ M := by rw [hA]; simp
  obtain ⟨a1, a2⟩ := Finset.mem_sdiff.1 hAM
  have eM : M = F.erase A := Finset.eq_of_subset_of_card_le (fun B hB => Finset.mem_erase.2 ⟨fun e => a2 (e ▸ hB), h2 hB⟩)
    (by rw [Finset.card_erase_of_mem a1, h5, h9])
  have hAU : A ≠ U := fun e => hU (e ▸ eM ▸ h3)
  obtain ⟨w, hw, hwc⟩ := hm A (Finset.mem_erase.2 ⟨hAU, a1⟩)
  have only : ∀ B ∈ F, w ∈ B → B = A := fun B hB hpB => by
    by_contra n
    exact a2 (h1 (Finset.mem_filter.2 ⟨a1, w, B, hw, hwc, hB, n, hpB⟩))
  exact ⟨w, hwc, ⟨⟨A, a1, hw⟩, fun B hB B' hB' b b' => (only B hB b).trans (only B' hB' b').symm⟩, A, a1, hw, eM ▸ h3⟩

/-- **Avoiding each of two rays, avoiding both**: a part of five bases without one of them has only one perfect matching. -/
theorem uniq {F : Finset (Finset V)} (hF : F ∈ P) (h5 : F.card = 5) {A : Finset V} (hA : A ∈ F) {R R' : V → Prop} (h1 : Matchable (Use R) (F.erase A))
    (h2 : Matchable (Use R') (F.erase A)) : Matchable (Use fun v => R v ∧ R' v) (F.erase A) := by
  have hT := subD hs hF
  have mT : ∀ {X}, X ∈ F.erase A → X ∈ T := fun h => hT (Finset.mem_of_mem_erase h)
  have c4 : (F.erase A).card = 4 := by rw [Finset.card_erase_of_mem hA, h5]
  obtain ⟨m, hm⟩ := h1
  obtain ⟨m', hm'⟩ := h2
  have same : ∀ X ∈ F.erase A, m X = m' X := by
    intro X hX
    by_contra n
    obtain ⟨y1, ⟨y2, a, -, y3, y4⟩, y5⟩ := hm X hX
    obtain ⟨z1, ⟨z2, d, -, z3, z4⟩, z5⟩ := hm' X hX
    obtain ⟨u1, ⟨u2, b, -, u3, u4⟩, u5⟩ := hm' (m X) y1
    obtain ⟨w1, ⟨w2, c, -, w3, w4⟩, w5⟩ := hm (m' X) z1
    -- the fourth base
    have e1 : m' (m X) ≠ X := fun e => n (by rw [← u5, e])
    have e2 : m (m' X) ≠ X := fun e => n (by rw [← w5, e])
    have e3 : m' (m X) ≠ m' X := fun e => y2 (by have := congrArg m' e; rw [u5, z5] at this; exact this.symm)
    have e4 : m (m' X) ≠ m X := fun e => z2 (by have := congrArg m e; rw [w5, y5] at this; exact this.symm)
    have eW : m' (m X) = m (m' X) := by
      by_contra n'
      have hsub : ({X, m X, m' X, m' (m X), m (m' X)} : Finset (Finset V)) ⊆ F.erase A := by
        intro Y hY; simp only [Finset.mem_insert, Finset.mem_singleton] at hY
        rcases hY with rfl | rfl | rfl | rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨y2, z2, e1.symm, e2.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨n, u2, e4.symm⟩),
        Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; push Not; exact ⟨e3.symm, w2⟩),
        Finset.card_insert_of_notMem (by simpa using n'), Finset.card_singleton] at this
      omega
    rw [eW] at u2 u4
    -- `a`, `b`, `c`, `d` form a ring of four
    have t := fun {X Y Z v} (hX : X ∈ F.erase A) (hY : Y ∈ F.erase A) (hZ : Z ∈ F.erase A) => E.two X (mT hX) Y (mT hY) Z (mT hZ) v
    have n1 : a ≠ b := fun e => by rcases t hX y1 w1 y3 y4 (e ▸ u4) with k | k | k; exacts [y2 k, e2 k.symm, u2 k]
    have n2 : b ≠ c := fun e => by rcases t y1 z1 w1 u3 (e ▸ w3) u4 with k | k | k; exacts [n k, u2 k, w2 k]
    have n3 : c ≠ d := fun e => by rcases t hX z1 w1 (e ▸ z3) w3 w4 with k | k | k; exacts [z2 k, e2 k.symm, w2 k]
    have n4 : d ≠ a := fun e => by rcases t hX y1 z1 z3 (e ▸ y4) z4 with k | k | k; exacts [y2 k, z2 k, n k]
    rcases E.square a b c d (E.clique _ (mT y1) a y4 b u3 n1) (E.clique _ (mT w1) b u4 c w4 n2) (E.clique _ (mT z1) c w3 d z4 n3)
      (E.clique _ (mT hX) d z3 a y3 n4) with e | e
    · rcases t hX y1 z1 y3 y4 (e ▸ w3) with k | k | k; exacts [y2 k, z2 k, n k]
    · rcases t hX y1 z1 z3 (e ▸ u3) z4 with k | k | k; exacts [y2 k, z2 k, n k]
  refine ⟨m, fun X hX => ?_⟩
  obtain ⟨y1, ⟨y2, a, y6, y3, y4⟩, y5⟩ := hm X hX
  obtain ⟨z1, ⟨z2, d, z6, z3, z4⟩, z5⟩ := hm' X hX
  rw [← same X hX] at z4
  have := E.one_ray' (mT hX) (mT y1) y2 y3 y4 z3 z4
  exact ⟨y1, ⟨y2, a, ⟨y6, this ▸ z6⟩, y3, y4⟩, y5⟩

/-- **A base without which both `u` and `w` can be avoided.** -/
theorem both_safe {F : Finset (Finset V)} (hF : F ∈ P) (hF5 : F.card = 5 ∧ (bd F).card = 5) {u w : V} (hu : Inside u F) (hw : Inside w F) :
    ∃ A ∈ F, Matchable (Use fun v => v ≠ u ∧ v ≠ w) (F.erase A) := by
  have hT := subD hs hF
  obtain ⟨A₁, h1, A₂, h2, n12, k1, k2⟩ := hu
  obtain ⟨A₃, h3, A₄, h4, n34, k3, k4⟩ := hw
  have s1 := E.safe_end hs hF h1 k1
  have s2 := E.safe_end hs hF h2 k2
  have s3 := E.safe_end hs hF h3 k3
  have s4 := E.safe_end hs hF h4 k4
  by_contra! hcon
  have n13 : A₁ ≠ A₃ := fun e => hcon A₁ h1 (E.uniq hs hF hF5.1 h1 s1 (e ▸ s3))
  have n14 : A₁ ≠ A₄ := fun e => hcon A₁ h1 (E.uniq hs hF hF5.1 h1 s1 (e ▸ s4))
  have n23 : A₂ ≠ A₃ := fun e => hcon A₂ h2 (E.uniq hs hF hF5.1 h2 s2 (e ▸ s3))
  have n24 : A₂ ≠ A₄ := fun e => hcon A₂ h2 (E.uniq hs hF hF5.1 h2 s2 (e ▸ s4))
  -- the fifth base
  have c4 : ({A₁, A₂, A₃, A₄} : Finset (Finset V)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]), Finset.card_insert_of_notMem (by simp [n23, n24]), Finset.card_pair n34]
  have hsub : ({A₁, A₂, A₃, A₄} : Finset (Finset V)) ⊆ F := by
    intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl <;> assumption
  have c1 := Finset.card_sdiff_add_card_eq_card hsub
  obtain ⟨X, hX⟩ := Finset.card_eq_one.1 (by omega : (F \ {A₁, A₂, A₃, A₄}).card = 1)
  have hXF : X ∈ F := Finset.sdiff_subset (hX ▸ Finset.mem_singleton_self X : X ∈ F \ {A₁, A₂, A₃, A₄})
  have five : ∀ Y ∈ F, Y = A₁ ∨ Y = A₂ ∨ Y = A₃ ∨ Y = A₄ ∨ Y = X := fun Y hY => by
    by_cases hY' : Y ∈ ({A₁, A₂, A₃, A₄} : Finset (Finset V))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hY'; tauto
    · have := Finset.mem_sdiff.2 ⟨hY, hY'⟩
      rw [hX, Finset.mem_singleton] at this; tauto
  -- `F` without an end of `u`: the matching uses `w`, so the other end is matched to `X`
  have key : ∀ {u w : V} {A₁ A₂ A₃ A₄ : Finset V}, A₁ ∈ F → A₂ ∈ F → A₃ ∈ F → A₄ ∈ F → A₁ ≠ A₂ → A₂ ≠ A₃ → A₂ ≠ A₄ → A₃ ≠ A₄ → u ∈ A₁ → u ∈ A₂ → w ∈ A₃ → w ∈ A₄ →
      (¬Matchable (Use fun v => v ≠ u ∧ v ≠ w) (F.erase A₁)) → (∀ Y ∈ F, Y = A₁ ∨ Y = A₂ ∨ Y = A₃ ∨ Y = A₄ ∨ Y = X) → X ∈ nb F A₂ := by
    intro u w A₁ A₂ A₃ A₄ h1 h2 h3 h4 n12 n23 n24 n34 k1 k2 k3 k4 hno five
    obtain ⟨m, hm⟩ := E.safe_end hs hF h1 k1
    have used : ∃ Y ∈ F.erase A₁, w ∈ Y ∧ w ∈ m Y := by
      by_contra! hn
      refine hno ⟨m, fun Y hY => ?_⟩
      obtain ⟨a1, ⟨a2, v, a3, a4, a5⟩, a6⟩ := hm Y hY
      exact ⟨a1, ⟨a2, v, ⟨a3, fun e => hn Y hY (e ▸ a4) (e ▸ a5)⟩, a4, a5⟩, a6⟩
    obtain ⟨Y, hY, y1, y2⟩ := used
    obtain ⟨y3, ⟨y4, -⟩, y5⟩ := hm Y hY
    have w34 : ∀ Z ∈ F, w ∈ Z → Z = A₃ ∨ Z = A₄ := fun Z hZ hwZ => by
      rcases E.two Z (hT hZ) A₃ (hT h3) A₄ (hT h4) w hwZ k3 k4 with e | e | e
      exacts [Or.inl e, Or.inr e, absurd e n34]
    obtain ⟨a1, ⟨a2, v, a3, a4, a5⟩, a6⟩ := hm A₂ (Finset.mem_erase.2 ⟨n12.symm, h2⟩)
    obtain ⟨b1, b2⟩ := Finset.mem_erase.1 a1
    have d1 := w34 Y (Finset.mem_of_mem_erase hY) y1
    have d2 := w34 (m Y) (Finset.mem_of_mem_erase y3) y2
    have n3 : m A₂ ≠ A₃ := fun e => by
      rcases d1 with r | r
      · rw [r] at y5 y4 d2
        have : m A₃ = A₂ := by rw [← e]; exact a6
        rw [this] at d2; rcases d2 with d2 | d2; exacts [n23 d2, n24 d2]
      · rw [r] at y4 d2 y5
        rcases d2 with d2 | d2
        · have : m A₃ = A₂ := by rw [← e]; exact a6
          rw [d2, this] at y5; exact n24 y5
        · exact y4 d2.symm
    have n4 : m A₂ ≠ A₄ := fun e => by
      rcases d1 with r | r
      · rw [r] at y4 d2 y5
        rcases d2 with d2 | d2
        · exact y4 d2.symm
        · have : m A₄ = A₂ := by rw [← e]; exact a6
          rw [d2, this] at y5; exact n23 y5
      · rw [r] at y5 y4 d2
        have : m A₄ = A₂ := by rw [← e]; exact a6
        rw [this] at d2; rcases d2 with d2 | d2; exacts [n23 d2, n24 d2]
    have : m A₂ = X := by
      rcases five _ b2 with e | e | e | e | e
      exacts [absurd e b1, absurd e.symm a2, absurd e n3, absurd e n4, e]
    exact mem_nb.2 ⟨hXF, this ▸ ⟨a2, v, a4, a5⟩⟩
  have x2 := key h1 h2 h3 h4 n12 n23 n24 n34 k1 k2 k3 k4 (hcon A₁ h1) five
  have x1 := key h2 h1 h3 h4 n12.symm n13 n14 n34 k2 k1 k3 k4 (hcon A₂ h2) fun Y hY => by have := five Y hY; tauto
  have sw : ∀ {B}, ¬Matchable (Use fun v => v ≠ u ∧ v ≠ w) (F.erase B) → ¬Matchable (Use fun v => v ≠ w ∧ v ≠ u) (F.erase B) := fun hn ⟨m, hm⟩ =>
    hn ⟨m, fun Y hY => by obtain ⟨a1, ⟨a2, v, a3, a4, a5⟩, a6⟩ := hm Y hY; exact ⟨a1, ⟨a2, v, a3.symm, a4, a5⟩, a6⟩⟩
  have x4 := key h3 h4 h1 h2 n34 n14.symm n24.symm n12 k3 k4 k1 k2 (sw (hcon A₃ h3)) fun Y hY => by have := five Y hY; tauto
  have hX2 := E.nb_two hs hF hF5 hXF
  have hs3 : ({A₁, A₂, A₄} : Finset (Finset V)) ⊆ nb F X := by
    intro Y hY; simp only [Finset.mem_insert, Finset.mem_singleton] at hY
    rcases hY with rfl | rfl | rfl
    exacts [mem_nb.2 ⟨h1, (mem_nb.1 x1).2.symm⟩, mem_nb.2 ⟨h2, (mem_nb.1 x2).2.symm⟩, mem_nb.2 ⟨h4, (mem_nb.1 x4).2.symm⟩]
  have := Finset.card_le_card hs3
  rw [Finset.card_eq_three.2 ⟨A₁, A₂, A₄, n12, n14, n24, rfl⟩] at this
  omega

end Two

end ThreeExtraEnds
