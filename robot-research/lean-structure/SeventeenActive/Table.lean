import FifteenActive.Main

/-! # Two colouring lemmas for rays whose active directions are listed

`X k` are vectors with labels, `p` is a direction.  The rays `x v` of a system need not be listed;
only the active ones are, up to length.  Nothing is computed here. -/

open scoped InnerProductSpace
open TriangleRules FifteenActive

namespace SeventeenActive

/-- An active ray that lies in no base with a second active ray. -/
def Lonely {V : Type} (x : V → E) (p : E) (v : V) : Prop :=
  ∀ b c, Active x p b → ⟪x v, x b⟫_ℝ = 0 → ⟪x v, x c⟫_ℝ = 0 → ⟪x b, x c⟫_ℝ = 0 → False

/-- What a colouring with `p` at 0 needs: the labels `S` of active and `K` of horizontal directions
that get a 1. -/
structure Zero (X : ℕ → E) (p : E) (act S K : Finset ℕ) : Prop where
  state : p ≠ 0
  sub : S ⊆ act
  active : ∀ i ∈ act, ⟪X i, p⟫_ℝ ≠ 0
  ne : ∀ k ∈ K, X k ≠ 0
  hor : ∀ k ∈ K, ⟪X k, p⟫_ℝ = 0
  ss : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪X i, X j⟫_ℝ ≠ 0
  sk : ∀ i ∈ S, ∀ k ∈ K, ⟪X k, X i⟫_ℝ ≠ 0
  kk : ∀ k ∈ K, ∀ m ∈ K, k ≠ m → ⟪X k, X m⟫_ℝ ≠ 0
  /-- The horizontal directions forbidden by two members of `S` are not at a right angle. -/
  blocked : ∀ i ∈ S, ∀ j ∈ S, ∀ a b : E, a ≠ 0 → b ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪b, p⟫_ℝ = 0 →
    ⟪a, X i⟫_ℝ = 0 → ⟪b, X j⟫_ℝ = 0 → ⟪a, b⟫_ℝ ≠ 0
  /-- A right angle between two active directions: one of them, or the third direction, gets a 1. -/
  cover : ∀ i ∈ act, ∀ j ∈ act, ⟪X i, X j⟫_ℝ = 0 →
    i ∈ S ∨ j ∈ S ∨ ∃ k, (k ∈ S ∨ k ∈ K) ∧ ⟪X k, X i⟫_ℝ = 0 ∧ ⟪X k, X j⟫_ℝ = 0

theorem _root_.FifteenActive.Dir.ne {w m : E} (h : Dir w m) (hw : w ≠ 0) : m ≠ 0 := by
  obtain ⟨r, -, rfl⟩ := h; rintro rfl; simp at hw

theorem _root_.FifteenActive.Dir.symm {w m : E} (h : Dir w m) : Dir m w := by
  obtain ⟨r, hr, rfl⟩ := h; exact ⟨r⁻¹, inv_ne_zero hr, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]⟩

theorem _root_.FifteenActive.Dir.refl (w : E) : Dir w w := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem _root_.FifteenActive.Dir.trans {u v w : E} (h : Dir u v) (h' : Dir v w) : Dir u w := by
  obtain ⟨r, hr, rfl⟩ := h; obtain ⟨s, hs, rfl⟩ := h'
  exact ⟨r * s, mul_ne_zero hr hs, by rw [smul_smul]⟩

theorem _root_.FifteenActive.Dir.zero_iff {w m : E} (h : Dir w m) (u : E) : ⟪w, u⟫_ℝ = 0 ↔ ⟪m, u⟫_ℝ = 0 :=
  h.inner (Dir.refl u)

/-- The direction at right angles to `a ⟂ b`. -/
theorem dir_perp {a b u w : E} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a, b⟫_ℝ = 0) (hu : u ≠ 0)
    (hw : w ≠ 0) (h1 : ⟪u, a⟫_ℝ = 0) (h2 : ⟪u, b⟫_ℝ = 0) (h3 : ⟪w, a⟫_ℝ = 0) (h4 : ⟪w, b⟫_ℝ = 0) :
    Dir u w := by
  obtain ⟨r, hr⟩ := perp_unique ha hb hab hw h1 h2 h3 h4
  exact ⟨r, by rintro rfl; exact hu (by rw [hr, zero_smul]), hr⟩

variable {V : Type} {x : V → E} {p : E} {X : ℕ → E} {act S K : Finset ℕ}

theorem not_dir (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) {v w : V} (h : Dir (x w) (x v)) :
    v = w := by
  by_contra hne; obtain ⟨r, -, e⟩ := h; exact hn v w hne r e

/-- The same for sets of vectors: `S` active and `K` horizontal directions get a 1.  Every base with
two active rays `b`, `d` has a ray in one of these directions. -/
structure ZeroV (x : V → E) (p : E) (S K : Set E) : Prop where
  state : p ≠ 0
  active : ∀ u ∈ S, ⟪u, p⟫_ℝ ≠ 0
  hor : ∀ k ∈ K, ⟪k, p⟫_ℝ = 0
  ss : ∀ u ∈ S, ∀ w ∈ S, ¬Dir w u → ⟪u, w⟫_ℝ ≠ 0
  sk : ∀ u ∈ S, ∀ k ∈ K, ⟪k, u⟫_ℝ ≠ 0
  kk : ∀ k ∈ K, ∀ m ∈ K, ¬Dir m k → ⟪k, m⟫_ℝ ≠ 0
  blocked : ∀ u ∈ S, ∀ w ∈ S, ∀ a b : E, a ≠ 0 → b ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪b, p⟫_ℝ = 0 →
    ⟪a, u⟫_ℝ = 0 → ⟪b, w⟫_ℝ = 0 → ⟪a, b⟫_ℝ ≠ 0
  cover : ∀ a b d, Active x p b → Active x p d → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x d⟫_ℝ = 0 →
    ⟪x b, x d⟫_ℝ = 0 → ∃ v, (v = a ∨ v = b ∨ v = d) ∧ ∃ u, (u ∈ S ∨ u ∈ K) ∧ Dir (x v) u

/-- **A colouring with the state at 0.**  There may be any number of further rays at a
right angle to `p`. -/
theorem ZeroV.colouring {S K : Set E} (h : ZeroV x p S K) (h0 : ∀ v, x v ≠ 0)
    (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
      ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c := by
  classical
  have hp0 := h.state
  let H : V → Prop := fun w => ⟪x w, p⟫_ℝ = 0
  let S' : V → Prop := fun w => ∃ k ∈ S, Dir (x w) k
  let K' : V → Prop := fun w => ∃ k ∈ K, Dir (x w) k
  let G : V → Prop := fun w => ∀ s ∈ S, ⟪x w, s⟫_ℝ ≠ 0
  have mate' : ∀ a b b', H a → H b → H b' → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x b'⟫_ℝ = 0 → b' = b := by
    intro a b b' ha hb hb' h1 h2
    exact (not_dir hn (dir_perp (h0 a) hp0 ha (h0 b') (h0 b) (symm0 h2) hb' (symm0 h1) hb)).symm
  have kg : ∀ w, K' w → G w := by
    rintro w ⟨k, hk, d⟩ s hs h0
    exact h.sk s hs k hk ((d.zero_iff _).1 h0)
  have kk : ∀ v w, v ≠ w → K' v → K' w → ⟪x v, x w⟫_ℝ ≠ 0 := by
    rintro v w hvw ⟨k, hk, d⟩ ⟨m, hm, d'⟩ h0
    by_cases hkm : Dir m k
    · exact hvw (not_dir hn (Dir.trans (Dir.trans d' hkm) (Dir.symm d)))
    · exact h.kk k hk m hm hkm ((d.inner d').1 h0)
  have good : ∀ a b, H a → H b → ⟪x a, x b⟫_ℝ = 0 → G a ∨ G b := by
    intro a b ha hb hab
    by_contra hh
    obtain ⟨hna, hnb⟩ := not_or.1 hh
    simp only [G, not_forall, not_not] at hna hnb
    obtain ⟨s, hs, h1⟩ := hna
    obtain ⟨s', hs', h2⟩ := hnb
    exact h.blocked s hs s' hs' _ _ (h0 a) (h0 b) ha hb h1 h2 hab
  let P : V → Prop := fun w => H w ∧ (K' w ∨ (G w ∧ ∀ w', H w' → ⟪x w, x w'⟫_ℝ = 0 →
    ¬K' w' ∧ (G w' → WellOrderingRel w w')))
  have pg : ∀ w, P w → G w := by
    rintro w ⟨-, hk | hg⟩
    · exact kg w hk
    · exact hg.1
  have pp : ∀ a b, a ≠ b → P a → P b → ⟪x a, x b⟫_ℝ ≠ 0 := by
    intro a b hab ha hb h0
    have hga := pg a ha
    have hgb := pg b hb
    obtain ⟨ha, hka | ⟨-, ha'⟩⟩ := ha <;> obtain ⟨hb, hkb | ⟨-, hb'⟩⟩ := hb
    · exact kk a b hab hka hkb h0
    · exact (hb' a ha (symm0 h0)).1 hka
    · exact (ha' b hb h0).1 hkb
    · exact asymm_of WellOrderingRel ((ha' b hb h0).2 hgb) ((hb' a ha (symm0 h0)).2 hga)
  have hit : ∀ a b, H a → H b → ⟪x a, x b⟫_ℝ = 0 → P a ∨ P b := by
    intro a b ha hb hab
    have ma : ∀ w', H w' → ⟪x a, x w'⟫_ℝ = 0 → w' = b := fun w' hw h1 => mate' a b w' ha hb hw hab h1
    have mb : ∀ w', H w' → ⟪x b, x w'⟫_ℝ = 0 → w' = a :=
      fun w' hw h1 => mate' b a w' hb ha hw (symm0 hab) h1
    by_cases hka : K' a
    · exact Or.inl ⟨ha, Or.inl hka⟩
    by_cases hkb : K' b
    · exact Or.inr ⟨hb, Or.inl hkb⟩
    have hne : a ≠ b := by rintro rfl; exact h0 a (inner_self_eq_zero.1 hab)
    by_cases hga : G a
    · by_cases hgb : G b
      · rcases trichotomous_of WellOrderingRel a b with hlt | e | hlt
        · exact Or.inl ⟨ha, Or.inr ⟨hga, fun w' hw h1 => by
            rw [ma w' hw h1]; exact ⟨hkb, fun _ => hlt⟩⟩⟩
        · exact absurd e hne
        · exact Or.inr ⟨hb, Or.inr ⟨hgb, fun w' hw h1 => by
            rw [mb w' hw h1]; exact ⟨hka, fun _ => hlt⟩⟩⟩
      · exact Or.inl ⟨ha, Or.inr ⟨hga, fun w' hw h1 => by
          rw [ma w' hw h1]; exact ⟨hkb, fun g => absurd g hgb⟩⟩⟩
    · have hgb := (good a b ha hb hab).resolve_left hga
      exact Or.inr ⟨hb, Or.inr ⟨hgb, fun w' hw h1 => by
        rw [mb w' hw h1]; exact ⟨hka, fun g => absurd g hga⟩⟩⟩
  -- a base with two active rays `b`, `d`
  have two : ∀ a b d, Active x p b → Active x p d → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x d⟫_ℝ = 0 →
      ⟪x b, x d⟫_ℝ = 0 → S' b ∨ S' d ∨ S' a ∨ P a := by
    intro a b d hb hd hab had hbd
    have fin : ∀ v, (∃ u, (u ∈ S ∨ u ∈ K) ∧ Dir (x v) u) → S' v ∨ (H v ∧ K' v) := by
      rintro v ⟨u, hu | hu, du⟩
      · exact Or.inl ⟨u, hu, du⟩
      · exact Or.inr ⟨(du.zero_iff _).2 (h.hor u hu), u, hu, du⟩
    obtain ⟨v, hv, hu⟩ := h.cover a b d hb hd hab had hbd
    rcases fin v hu with g | ⟨g, g'⟩ <;> rcases hv with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl g))
    · exact Or.inl g
    · exact Or.inr (Or.inl g)
    · exact Or.inr (Or.inr (Or.inr ⟨g, Or.inl g'⟩))
    · exact absurd g hb.1
    · exact absurd g hd.1
  refine ⟨{w | S' w ∨ P w}, ?_, ?_⟩
  · rintro a (⟨s, hs, d⟩ | ha) b (⟨s', hs', d'⟩ | hb) hab
    · intro h0
      by_cases e : Dir s' s
      · exact hab (not_dir hn (Dir.trans (Dir.trans d' e) (Dir.symm d)))
      · exact h.ss s hs s' hs' e ((d.inner d').1 h0)
    · exact fun h0 => pg b hb s hs (symm0 ((d.zero_iff _).1 h0))
    · exact fun h0 => pg a ha s' hs' (symm0 ((d'.zero_iff _).1 (symm0 h0)))
    · exact pp a b hab ha hb
  · rintro t ⟨h3, ht⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 h3
    have o1 : ⟪x u, x v⟫_ℝ = 0 := ht u (by simp) v (by simp) huv
    have o2 : ⟪x u, x w⟫_ℝ = 0 := ht u (by simp) w (by simp) huw
    have o3 : ⟪x v, x w⟫_ℝ = 0 := ht v (by simp) w (by simp) hvw
    have hor2 : ∀ a b, a ∈ ({u, v, w} : Finset V) → b ∈ ({u, v, w} : Finset V) → H a → H b →
        ⟪x a, x b⟫_ℝ = 0 → ∃ z ∈ ({u, v, w} : Finset V), S' z ∨ P z := by
      intro a b ha hb ha' hb' h0
      rcases hit a b ha' hb' h0 with h1 | h1
      · exact ⟨a, ha, Or.inr h1⟩
      · exact ⟨b, hb, Or.inr h1⟩
    have act2 : ∀ a b d, a ∈ ({u, v, w} : Finset V) → b ∈ ({u, v, w} : Finset V) →
        d ∈ ({u, v, w} : Finset V) → Active x p b → Active x p d → ⟪x a, x b⟫_ℝ = 0 →
        ⟪x a, x d⟫_ℝ = 0 → ⟪x b, x d⟫_ℝ = 0 → ∃ z ∈ ({u, v, w} : Finset V), S' z ∨ P z := by
      intro a b d ma mb md hb hd h1 h2 h3
      rcases two a b d hb hd h1 h2 h3 with g | g | g | g
      exacts [⟨b, mb, Or.inl g⟩, ⟨d, md, Or.inl g⟩, ⟨a, ma, Or.inl g⟩, ⟨a, ma, Or.inr g⟩]
    have line : ∀ a b, (∃ r : ℝ, x a = r • p) → ⟪x a, x b⟫_ℝ = 0 → H b := by
      rintro a b ⟨r, e⟩ h1
      have hr : r ≠ 0 := by rintro rfl; exact h0 a (by rw [e, zero_smul])
      rw [e, real_inner_smul_left] at h1
      exact symm0 ((mul_eq_zero.1 h1).resolve_left hr)
    have act : ∀ a, ¬H a → (¬∃ r : ℝ, x a = r • p) → Active x p a :=
      fun a h1 h2 => ⟨h1, fun r e => h2 ⟨r, e⟩⟩
    by_cases lu : ∃ r : ℝ, x u = r • p
    · exact hor2 v w (by simp) (by simp) (line u v lu o1) (line u w lu o2) o3
    by_cases lv : ∃ r : ℝ, x v = r • p
    · exact hor2 u w (by simp) (by simp) (line v u lv (symm0 o1)) (line v w lv o3) o2
    by_cases lw : ∃ r : ℝ, x w = r • p
    · exact hor2 u v (by simp) (by simp) (line w u lw (symm0 o2)) (line w v lw (symm0 o3)) o1
    by_cases hu : H u
    · by_cases hv : H v
      · exact hor2 u v (by simp) (by simp) hu hv o1
      by_cases hw : H w
      · exact hor2 u w (by simp) (by simp) hu hw o2
      exact act2 u v w (by simp) (by simp) (by simp) (act v hv lv) (act w hw lw) o1 o2 o3
    by_cases hv : H v
    · by_cases hw : H w
      · exact hor2 v w (by simp) (by simp) hv hw o3
      exact act2 v u w (by simp) (by simp) (by simp) (act u hu lu) (act w hw lw) (symm0 o1) o3 o2
    exact act2 w u v (by simp) (by simp) (by simp) (act u hu lu) (act v hv lv) (symm0 o2) (symm0 o3) o1

/-- **A colouring with the state at 0, from labels.**  Every active ray is listed or lonely. -/
theorem Zero.colouring (h : Zero X p act S K) (h0 : ∀ v, x v ≠ 0)
    (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (ha : ∀ v, Active x p v → (∃ i ∈ act, Dir (x v) (X i)) ∨ Lonely x p v) :
    ∃ c : Set V, (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
      ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c := by
  refine ZeroV.colouring (S := X '' S) (K := X '' K) ⟨h.state, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ h0 hn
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

/-- **A colouring with the state at 1.**  `C` are labels of active directions without a right angle;
every right angle between two listed directions has a member in `C`, or its third direction is in
`C`, or that third direction is `X k` and no ray of the system lies on it. -/
theorem one_colouring (hp0 : p ≠ 0) {C : Finset ℕ} {k : ℕ} (sub : C ⊆ act)
    (active : ∀ i ∈ act, ⟪X i, p⟫_ℝ ≠ 0)
    (cc : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ⟪X i, X j⟫_ℝ ≠ 0)
    (cover : ∀ i ∈ act, ∀ j ∈ act, ⟪X i, X j⟫_ℝ = 0 → i ∈ C ∨ j ∈ C ∨
      (∃ m ∈ C, ⟪X m, X i⟫_ℝ = 0 ∧ ⟪X m, X j⟫_ℝ = 0) ∨ (⟪X k, X i⟫_ℝ = 0 ∧ ⟪X k, X j⟫_ℝ = 0))
    (hk0 : X k ≠ 0) (h0 : ∀ v, x v ≠ 0) (hn : ∀ v w, v ≠ w → ∀ r : ℝ, x w ≠ r • x v)
    (ha : ∀ v, Active x p v → ∃ i ∈ act, Dir (x v) (X i)) (hk : ∀ v, ¬Dir (x v) (X k)) :
    ∃ c : Set V, (∀ v, Dir (x v) p → v ∈ c) ∧ (∀ a ∈ c, ∀ b ∈ c, a ≠ b → ⟪x a, x b⟫_ℝ ≠ 0) ∧
      ∀ t ∈ bases x, ∃ a ∈ t, a ∈ c := by
  classical
  let S' : V → Prop := fun w => ∃ k ∈ C, Dir (x w) (X k)
  refine ⟨{w | Dir (x w) p ∨ S' w}, fun v hv => Or.inl hv, ?_, ?_⟩
  · rintro a (d | ⟨i, hi, d⟩) b (d' | ⟨j, hj, d'⟩) hab
    · exact absurd (not_dir hn (d'.trans d.symm)) hab
    · rw [Ne, d.inner d', real_inner_comm]; exact active j (sub hj)
    · rw [Ne, d.inner d']; exact active i (sub hi)
    · rw [Ne, d.inner d']
      by_cases e : i = j
      · subst e; exact absurd (not_dir hn (d'.trans d.symm)) hab
      · exact cc i hi j hj e
  · have two : ∀ a b d, Active x p b → Active x p d → ⟪x a, x b⟫_ℝ = 0 → ⟪x a, x d⟫_ℝ = 0 →
        ⟪x b, x d⟫_ℝ = 0 → S' b ∨ S' d ∨ S' a := by
      intro a b d hb hd hab had hbd
      obtain ⟨i, hi, di⟩ := ha b hb
      obtain ⟨j, hj, dj⟩ := ha d hd
      have key : ∀ m, X m ≠ 0 → ⟪X m, X i⟫_ℝ = 0 → ⟪X m, X j⟫_ℝ = 0 → Dir (x a) (X m) :=
        fun m hm k1 k2 => dir_perp (h0 b) (h0 d) hbd (h0 a) hm hab had
          (symm0 ((di.zero_iff _).2 (symm0 k1))) (symm0 ((dj.zero_iff _).2 (symm0 k2)))
      rcases cover i hi j hj ((di.inner dj).1 hbd) with hs | hs | ⟨m, hm, k1, k2⟩ | ⟨k1, k2⟩
      · exact Or.inl ⟨i, hs, di⟩
      · exact Or.inr (Or.inl ⟨j, hs, dj⟩)
      · exact Or.inr (Or.inr ⟨m, hm, key m (fun e => active m (sub hm) (by
          rw [e, inner_zero_left])) k1 k2⟩)
      · exact absurd (key k hk0 k1 k2) (hk a)
    rintro t ⟨h3, ht⟩
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.1 h3
    have o1 : ⟪x u, x v⟫_ℝ = 0 := ht u (by simp) v (by simp) huv
    have o2 : ⟪x u, x w⟫_ℝ = 0 := ht u (by simp) w (by simp) huw
    have o3 : ⟪x v, x w⟫_ℝ = 0 := ht v (by simp) w (by simp) hvw
    by_contra hno
    push Not at hno
    have nu := hno u (by simp)
    have nv := hno v (by simp)
    have nw := hno w (by simp)
    simp only [Set.mem_ofPred_eq, not_or] at nu nv nw
    -- not two horizontal rays
    have hh : ∀ a b d, ⟪x a, x b⟫_ℝ = 0 → ⟪x d, x a⟫_ℝ = 0 → ⟪x d, x b⟫_ℝ = 0 → ⟪x a, p⟫_ℝ = 0 →
        ⟪x b, p⟫_ℝ = 0 → Dir (x d) p := fun a b d h1 h2 h3 h4 h5 =>
      dir_perp (h0 a) (h0 b) h1 (h0 d) hp0 h2 h3 (symm0 h4) (symm0 h5)
    have act : ∀ a, ⟪x a, p⟫_ℝ ≠ 0 → ¬Dir (x a) p → Active x p a := fun a h1 h2 =>
      ⟨h1, fun r e => h2 ⟨r, by rintro rfl; exact h0 a (by rw [e, zero_smul]), e⟩⟩
    by_cases hu : ⟪x u, p⟫_ℝ = 0
    · by_cases hv : ⟪x v, p⟫_ℝ = 0
      · exact nw.1 (hh u v w o1 (symm0 o2) (symm0 o3) hu hv)
      by_cases hw : ⟪x w, p⟫_ℝ = 0
      · exact nv.1 (hh u w v o2 (symm0 o1) o3 hu hw)
      rcases two u v w (act v hv nv.1) (act w hw nw.1) o1 o2 o3 with g | g | g
      exacts [nv.2 g, nw.2 g, nu.2 g]
    by_cases hv : ⟪x v, p⟫_ℝ = 0
    · by_cases hw : ⟪x w, p⟫_ℝ = 0
      · exact nu.1 (hh v w u o3 o1 o2 hv hw)
      rcases two v u w (act u hu nu.1) (act w hw nw.1) (symm0 o1) o3 o2 with g | g | g
      exacts [nu.2 g, nw.2 g, nv.2 g]
    rcases two w u v (act u hu nu.1) (act v hv nv.1) (symm0 o2) (symm0 o3) o1 with g | g | g
    exacts [nu.2 g, nv.2 g, nw.2 g]

/-! ### From a table of right angles -/

/-- Row `i`, bit `j` of a table. -/
def bit (rows : List ℕ) (i j : ℕ) : Bool := (rows.getD i 0).testBit j

/-- The finite conditions on a table `o` of right angles between `N` labels, `st` the state. -/
structure Good (o : ℕ → ℕ → Bool) (N st : ℕ) (act hor S K : Finset ℕ) : Prop where
  lt : st < N ∧ (∀ i ∈ act, i < N) ∧ ∀ i ∈ hor, i < N
  sub : S ⊆ act ∧ K ⊆ hor
  active : ∀ i ∈ act, o i st = false
  horiz : ∀ k ∈ hor, o k st = true
  ss : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → o i j = false
  sk : ∀ i ∈ S, ∀ k ∈ K, o k i = false
  kk : ∀ k ∈ K, ∀ m ∈ K, k ≠ m → o k m = false
  apart : ∀ i ∈ S, ∃ u ∈ Finset.range N, o i u ≠ o st u
  side : ∀ i ∈ S, ∃ h ∈ hor, o h i = true
  blocked : ∀ i ∈ S, ∀ j ∈ S, ∀ h ∈ hor, o h i = true → ∀ k ∈ hor, o k j = true → o h k = false
  cover : ∀ i ∈ act, ∀ j ∈ act, o i j = true → i ∈ S ∨ j ∈ S ∨ ∃ k ∈ S ∪ K, o k i = true ∧ o k j = true

/-- Two vectors at right angles to `u` and `p`, which are not on one line. -/
theorem dir_perp' {u p a h : E} (hp : p ≠ 0) (hu : ∀ r : ℝ, u ≠ r • p) (ha : a ≠ 0) (hh : h ≠ 0)
    (a1 : ⟪a, u⟫_ℝ = 0) (a2 : ⟪a, p⟫_ℝ = 0) (h1 : ⟪h, u⟫_ℝ = 0) (h2 : ⟪h, p⟫_ℝ = 0) : Dir a h := by
  have hpp : ⟪p, p⟫_ℝ ≠ 0 := inner_self_ne_zero.2 hp
  refine dir_perp (a := p) (b := u - (⟪p, u⟫_ℝ / ⟪p, p⟫_ℝ) • p) hp
    (fun e => hu _ (sub_eq_zero.1 e)) ?_ ha hh a2 ?_ h2 ?_
  · rw [inner_sub_right, real_inner_smul_right]; field_simp; ring
  · rw [inner_sub_right, real_inner_smul_right, a1, a2]; simp
  · rw [inner_sub_right, real_inner_smul_right, h1, h2]; simp

theorem Good.zero {o : ℕ → ℕ → Bool} {N st : ℕ} {act hor S K : Finset ℕ}
    (g : Good o N st act hor S K) {X : ℕ → E} (h0 : ∀ i < N, X i ≠ 0)
    (ho : ∀ i < N, ∀ j < N, (⟪X i, X j⟫_ℝ = 0 ↔ o i j = true)) {p : E} (hp : Dir p (X st)) :
    Zero X p act S K := by
  obtain ⟨lst, la, lh⟩ := g.lt
  have lS : ∀ i ∈ S, i < N := fun i hi => la i (g.sub.1 hi)
  have lK : ∀ i ∈ K, i < N := fun i hi => lh i (g.sub.2 hi)
  have no : ∀ {i j}, i < N → j < N → o i j = false → ⟪X i, X j⟫_ℝ ≠ 0 := by
    intro i j hi hj h e; rw [(ho i hi j hj).1 e] at h; exact absurd h (by decide)
  have op : ∀ u, ⟪u, p⟫_ℝ = 0 ↔ ⟪u, X st⟫_ℝ = 0 := fun u => (Dir.refl u).inner hp
  have hp0 : p ≠ 0 := by
    obtain ⟨r, hr, e⟩ := hp; rw [e]; exact smul_ne_zero hr (h0 st lst)
  have hh : ∀ k ∈ hor, ⟪X k, p⟫_ℝ = 0 := fun k hk =>
    (op _).2 ((ho k (lh k hk) st lst).2 (g.horiz k hk))
  refine ⟨hp0, g.sub.1, fun i hi e => no (la i hi) lst (g.active i hi) ((op _).1 e),
    fun k hk => h0 k (lK k hk), fun k hk => hh k (g.sub.2 hk),
    fun i hi j hj hij => no (lS i hi) (lS j hj) (g.ss i hi j hj hij),
    fun i hi k hk => no (lK k hk) (lS i hi) (g.sk i hi k hk),
    fun k hk m hm hkm => no (lK k hk) (lK m hm) (g.kk k hk m hm hkm), ?_, ?_⟩
  · intro i hi j hj a b ha hb ap bp ai bj hab
    have key : ∀ i ∈ S, ∀ a : E, a ≠ 0 → ⟪a, p⟫_ℝ = 0 → ⟪a, X i⟫_ℝ = 0 →
        ∃ h ∈ hor, o h i = true ∧ Dir a (X h) := by
      intro i hi a ha ap ai
      obtain ⟨h, hh', oh⟩ := g.side i hi
      refine ⟨h, hh', oh, dir_perp' hp0 ?_ ha (h0 h (lh h hh')) ai ap
        ((ho h (lh h hh') i (lS i hi)).2 oh) (hh h hh')⟩
      intro r e
      obtain ⟨u, hu, hne⟩ := g.apart i hi
      have hu := Finset.mem_range.1 hu
      have hr : r ≠ 0 := by rintro rfl; exact h0 i (lS i hi) (by rw [e, zero_smul])
      have d1 : Dir (X i) p := ⟨r, hr, e⟩
      have d : Dir (X i) (X st) := Dir.trans d1 hp
      apply hne
      rw [Bool.eq_iff_iff, ← ho i (lS i hi) u hu, ← ho st lst u hu]
      exact d.zero_iff _
    obtain ⟨h, hh1, oh, dh⟩ := key i hi a ha ap ai
    obtain ⟨k, hk1, ok, dk⟩ := key j hj b hb bp bj
    exact no (lh h hh1) (lh k hk1) (g.blocked i hi j hj h hh1 oh k hk1 ok) ((dh.inner dk).1 hab)
  · intro i hi j hj e
    rcases g.cover i hi j hj ((ho i (la i hi) j (la j hj)).1 e) with h | h | ⟨k, hk, k1, k2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hk' := Finset.mem_union.1 hk
      have lk : k < N := hk'.elim (lS k) (lK k)
      exact Or.inr (Or.inr ⟨k, hk', (ho k lk i (la i hi)).2 k1, (ho k lk j (la j hj)).2 k2⟩)

end SeventeenActive
