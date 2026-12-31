import SevenApart.Four
import SevenApart.Chain
import BowTies.Main

/-!
# Selecting forced rays (027e, section 2)

As long as an unmet base has only one available ray, that ray is selected.  `IsChain` records the selections; `procedure` says
how this ends: every unmet base has two available rays, provided that no base is ever blocked.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open ThreeSquares (cosSq)

namespace SevenApart

variable {V : Type} {x : V → E} {v : E} {F : Finset (Finset V)} {d : ℝ}

theorem noSquare (hx : IsRays x) : NoSquare (orthGraph x) := by
  intro a b c e hac hbe h1 h2 h3 h4
  exact BowTies.no_ring_of_four ⟨hx.ne_zero, hx.not_parallel⟩ hac hbe h1.2 h2.2 h3.2 h4.2

/-- A ray outside a base is at a right angle to at most one ray of it. -/
theorem separate (hx : IsRays x) {t : Finset V} (ht : IsBase x t) {s : V} (hs : s ∉ t) {a b : V} (ha : a ∈ t) (hb : b ∈ t)
    (h1 : ⟪x s, x a⟫_ℝ = 0) (h2 : ⟪x s, x b⟫_ℝ = 0) : a = b := by
  classical
  by_contra hab
  obtain ⟨w, hw, hwn⟩ : ∃ w ∈ t, w ∉ ({a, b} : Finset V) := by
    by_contra h
    push Not at h
    have := (Finset.card_le_card h).trans Finset.card_le_two
    have := ht.card_eq
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwn
  refine noSquare hx s a w b (fun h => hs (h ▸ hw)) hab ⟨fun h => hs (h ▸ ha), h1⟩ (ht.isClique ha hw (Ne.symm hwn.1))
    (ht.isClique hw hb hwn.2) ⟨fun h => hs (h ▸ hb), ?_⟩
  rw [real_inner_comm]; exact h2

/-- The unit vector on a ray. -/
noncomputable def nn (a : E) : E := ‖a‖⁻¹ • a

theorem nn_norm {a : E} (h : a ≠ 0) : ‖nn a‖ = 1 := by
  unfold nn; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

theorem nn_inner (a b : E) : ⟪nn a, nn b⟫_ℝ = ‖a‖⁻¹ * (‖b‖⁻¹ * ⟪a, b⟫_ℝ) := by
  unfold nn; rw [real_inner_smul_left, real_inner_smul_right]

theorem nn_orth {a b : E} (h : ⟪a, b⟫_ℝ = 0) : ⟪nn a, nn b⟫_ℝ = 0 := by rw [nn_inner, h]; ring

theorem nn_sq (a b : E) : ⟪nn a, nn b⟫_ℝ ^ 2 = cosSq a b := by
  rw [nn_inner]; unfold cosSq
  rw [div_eq_mul_inv, mul_inv]; ring

/-- Two orthogonal rays have heights with sum at most 1. -/
theorem height_two {a b : E} (hv : v ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (h : ⟪a, b⟫_ℝ = 0) : cosSq v a + cosSq v b ≤ 1 := by
  have := bessel_two (v := nn v) (nn_norm ha) (nn_norm hb) (nn_orth h)
  rwa [nn_norm hv, nn_sq, nn_sq, one_pow] at this

/-- `s 1, …, s k` are selected, `s j` being the only ray of the base `t j` available at that time. -/
structure IsChain (x : V → E) (v : E) (F : Finset (Finset V)) (d : ℝ) (k : ℕ) (s : ℕ → V) (t : ℕ → Finset V) : Prop where
  memF : ∀ j, 1 ≤ j → j ≤ k → t j ∈ F
  mem : ∀ j, 1 ≤ j → j ≤ k → s j ∈ t j
  high : ∀ j, 1 ≤ j → j ≤ k → d < cosSq v (x (s j))
  unav : ∀ j, 1 ≤ j → j ≤ k → ∀ a ∈ t j, a ≠ s j → cosSq v (x a) ≤ d ∨ ∃ i, 1 ≤ i ∧ i < j ∧ ⟪x (s i), x a⟫_ℝ = 0
  unmet : ∀ i j, 1 ≤ i → i < j → j ≤ k → s i ∉ t j
  indep : ∀ i j, 1 ≤ i → i < j → j ≤ k → ⟪x (s i), x (s j)⟫_ℝ ≠ 0

/-- Available after `k` selections. -/
def Avail (x : V → E) (v : E) (d : ℝ) (k : ℕ) (s : ℕ → V) (a : V) : Prop :=
  d < cosSq v (x a) ∧ ∀ i, 1 ≤ i → i ≤ k → ⟪x (s i), x a⟫_ℝ ≠ 0

theorem not_avail {k : ℕ} {s : ℕ → V} {a : V} (h : ¬Avail x v d k s a) :
    cosSq v (x a) ≤ d ∨ ∃ i, 1 ≤ i ∧ i < k + 1 ∧ ⟪x (s i), x a⟫_ℝ = 0 := by
  unfold Avail at h
  by_contra hcon
  push Not at hcon
  exact h ⟨hcon.1, fun i h1 h2 => hcon.2 i h1 (by omega)⟩

open Classical in
/-- The unmet bases. -/
noncomputable def unmetB (F : Finset (Finset V)) (k : ℕ) (s : ℕ → V) : Finset (Finset V) := {t ∈ F | ∀ i, 1 ≤ i → i ≤ k → s i ∉ t}

theorem mem_unmet {k : ℕ} {s : ℕ → V} {T : Finset V} : T ∈ unmetB F k s ↔ T ∈ F ∧ ∀ i, 1 ≤ i → i ≤ k → s i ∉ T := by
  simp only [unmetB, Finset.mem_filter]

theorem unmet_subset {k : ℕ} {s : ℕ → V} : unmetB F k s ⊆ F := fun _ h => (mem_unmet.1 h).1

theorem IsChain.card {k : ℕ} {s : ℕ → V} {t : ℕ → Finset V} (h : IsChain x v F d k s t) : k + (unmetB F k s).card ≤ F.card := by
  classical
  have inj : Set.InjOn t (Finset.Icc 1 k : Finset ℕ) := by
    intro i hi j hj hij
    rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd (hij ▸ h.mem i hi.1 hi.2) (h.unmet i j hi.1 h1 hj.2)
    · exact h1
    · exact absurd (hij ▸ h.mem j hj.1 hj.2) (h.unmet j i hj.1 h1 hi.2)
  have c1 : ((Finset.Icc 1 k).image t).card = k := by rw [Finset.card_image_of_injOn inj, Nat.card_Icc]; omega
  have dj : Disjoint ((Finset.Icc 1 k).image t) (unmetB F k s) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h1
    rw [Finset.mem_Icc] at hj
    exact (mem_unmet.1 h2).2 j hj.1 hj.2 (h.mem j hj.1 hj.2)
  have c2 := Finset.card_union_of_disjoint dj
  rw [c1] at c2
  rw [← c2]
  refine Finset.card_le_card (Finset.union_subset ?_ unmet_subset)
  intro T hT
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hT
  rw [Finset.mem_Icc] at hj
  exact h.memF j hj.1 hj.2

/-- The order of causes in a row: positive ones first, increasing. -/
def Before (κ : V → ℕ) (a b : V) : Prop := κ b = 0 ∨ κ a ≠ 0 ∧ κ a < κ b

theorem Before.trans {κ : V → ℕ} {a b c : V} (h1 : Before κ a b) (h2 : Before κ b c) : Before κ a c := by
  unfold Before at *; omega

theorem before_total {κ : V → ℕ} {a b : V} (h : κ a = κ b → κ a = 0) : Before κ a b ∨ Before κ b a := by
  unfold Before; omega

/-- Causes for the unavailable rays of an unmet base, different if positive. -/
theorem exists_cause (hx : IsRays x) {j : ℕ} {s : ℕ → V} {T : Finset V} (hT : IsBase x T) (hs : ∀ i, 1 ≤ i → i < j → s i ∉ T) :
    ∃ κ : V → ℕ, (∀ a ∈ T, (cosSq v (x a) ≤ d ∨ ∃ i, 1 ≤ i ∧ i < j ∧ ⟪x (s i), x a⟫_ℝ = 0) →
      κ a = 0 ∧ cosSq v (x a) ≤ d ∨ 1 ≤ κ a ∧ κ a < j ∧ ⟪x a, x (s (κ a))⟫_ℝ = 0) ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (cosSq v (x a) ≤ d ∨ ∃ i, 1 ≤ i ∧ i < j ∧ ⟪x (s i), x a⟫_ℝ = 0) →
        (cosSq v (x b) ≤ d ∨ ∃ i, 1 ≤ i ∧ i < j ∧ ⟪x (s i), x b⟫_ℝ = 0) → κ a = κ b → κ a = 0 := by
  classical
  have ex : ∀ a, ∃ n : ℕ, (cosSq v (x a) ≤ d ∨ ∃ i, 1 ≤ i ∧ i < j ∧ ⟪x (s i), x a⟫_ℝ = 0) →
      n = 0 ∧ cosSq v (x a) ≤ d ∨ 1 ≤ n ∧ n < j ∧ ⟪x a, x (s n)⟫_ℝ = 0 := by
    intro a
    by_cases h : cosSq v (x a) ≤ d
    · exact ⟨0, fun _ => Or.inl ⟨rfl, h⟩⟩
    · by_cases h' : ∃ i, 1 ≤ i ∧ i < j ∧ ⟪x (s i), x a⟫_ℝ = 0
      · obtain ⟨i, h1, h2, h3⟩ := h'
        exact ⟨i, fun _ => Or.inr ⟨h1, h2, by rw [real_inner_comm]; exact h3⟩⟩
      · exact ⟨0, fun h'' => absurd h'' (not_or.2 ⟨h, h'⟩)⟩
  choose κ hκ using ex
  refine ⟨κ, fun a _ h => hκ a h, fun a ha b hb hab h1 h2 he => ?_⟩
  by_contra h0
  obtain ⟨p1, p2, p3⟩ := (hκ a h1).resolve_left (fun h => h0 h.1)
  obtain ⟨-, -, q3⟩ := (hκ b h2).resolve_left (fun h => h0 (he.trans h.1))
  rw [← he] at q3
  exact hab (separate hx hT (hs _ p1 p2) ha hb (by rw [real_inner_comm]; exact p3) (by rw [real_inner_comm]; exact q3))

/-- A base without an available ray after `k` selections gives a blocked configuration. -/
theorem blocked_of (hx : IsRays x) (hv : v ≠ 0) (hF : ∀ t ∈ F, IsBase x t) (hd : 0 ≤ d) {k : ℕ} {s : ℕ → V} {t : ℕ → Finset V}
    (h : IsChain x v F d k s t) {T : Finset V} (hT : T ∈ unmetB F k s) (hno : ∀ a ∈ T, ¬Avail x v d k s a) :
    ∃ X y C, Blocked (nn v) k d X y C := by
  classical
  obtain ⟨hTF, hTs⟩ := mem_unmet.1 hT
  have hTb := hF T hTF
  have bad : ∀ a ∈ T, _ := fun a ha => not_avail (hno a ha)
  -- the last row
  obtain ⟨κ, k1, k2⟩ := exists_cause (v := v) (d := d) hx (j := k + 1) (s := s) hTb (fun i h1 h2 => hTs i h1 (by omega))
  have tot : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Before κ a b ∨ Before κ b a := fun a ha b hb hab =>
    before_total (k2 a ha b hb hab (bad a ha) (bad b hb))
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc, oab, obc⟩ : ∃ a b c, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Before κ a b ∧ Before κ b c := by
    obtain ⟨a, b, c, h1, h2, h3, rfl⟩ := SimpleGraph.is3Clique_iff.1 hTb
    have m1 : a ∈ ({a, b, c} : Finset V) := by simp
    have m2 : b ∈ ({a, b, c} : Finset V) := by simp
    have m3 : c ∈ ({a, b, c} : Finset V) := by simp
    rcases tot a m1 b m2 h1.1 with p | p <;> rcases tot b m2 c m3 h3.1 with q | q <;> rcases tot a m1 c m3 h2.1 with r | r
    · exact ⟨a, b, c, m1, m2, m3, h1.1, h2.1, h3.1, p, q⟩
    · exact ⟨a, b, c, m1, m2, m3, h1.1, h2.1, h3.1, p, q⟩
    · exact ⟨a, c, b, m1, m3, m2, h2.1, h1.1, h3.1.symm, r, q⟩
    · exact ⟨c, a, b, m3, m1, m2, h2.1.symm, h3.1.symm, h1.1, r, p⟩
    · exact ⟨b, a, c, m2, m1, m3, h1.1.symm, h3.1, h2.1, p, r⟩
    · exact ⟨b, c, a, m2, m3, m1, h3.1, h1.1.symm, h2.1.symm, q, r⟩
    · exact ⟨c, b, a, m3, m2, m1, h3.1.symm, h2.1.symm, h1.1.symm, q, p⟩
    · exact ⟨c, b, a, m3, m2, m1, h3.1.symm, h2.1.symm, h1.1.symm, q, p⟩
  -- the rows of the selected rays
  have rows : ∀ j, ∃ (a b : V) (κ : V → ℕ), 1 ≤ j → j ≤ k → a ∈ t j ∧ b ∈ t j ∧ a ≠ s j ∧ b ≠ s j ∧ a ≠ b ∧ Before κ a b ∧
      (κ a = 0 ∧ cosSq v (x a) ≤ d ∨ 1 ≤ κ a ∧ κ a < j ∧ ⟪x a, x (s (κ a))⟫_ℝ = 0) ∧
      (κ b = 0 ∧ cosSq v (x b) ≤ d ∨ 1 ≤ κ b ∧ κ b < j ∧ ⟪x b, x (s (κ b))⟫_ℝ = 0) := by
    intro j
    by_cases hj : 1 ≤ j ∧ j ≤ k
    swap
    · exact ⟨a, a, fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hj⟩
    obtain ⟨j1, j2⟩ := hj
    have hb := hF _ (h.memF j j1 j2)
    obtain ⟨κ, k1, k2⟩ := exists_cause (v := v) (d := d) hx (j := j) (s := s) hb (fun i h1 h2 => h.unmet i j h1 h2 j2)
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (show ((t j).erase (s j)).card = 2 by
      rw [Finset.card_erase_of_mem (h.mem j j1 j2), hb.card_eq])
    have ma : a ∈ (t j).erase (s j) := by rw [he]; simp
    have mb : b ∈ (t j).erase (s j) := by rw [he]; simp
    rw [Finset.mem_erase] at ma mb
    have ua := h.unav j j1 j2 a ma.2 ma.1
    have ub := h.unav j j1 j2 b mb.2 mb.1
    rcases before_total (k2 a ma.2 b mb.2 hab ua ub) with o | o
    · exact ⟨a, b, κ, fun _ _ => ⟨ma.2, mb.2, ma.1, mb.1, hab, o, k1 a ma.2 ua, k1 b mb.2 ub⟩⟩
    · exact ⟨b, a, κ, fun _ _ => ⟨mb.2, ma.2, mb.1, ma.1, hab.symm, o, k1 b mb.2 ub, k1 a ma.2 ua⟩⟩
  choose A B K hrow using rows
  let Y : ℕ → ℕ → V := fun j i => if j = k + 1 then (if i = 0 then a else if i = 1 then b else c) else (if i = 0 then A j else B j)
  let κ' : ℕ → V → ℕ := fun j => if j = k + 1 then κ else K j
  have Yl : Y (k + 1) 0 = a ∧ Y (k + 1) 1 = b ∧ Y (k + 1) 2 = c ∧ κ' (k + 1) = κ := by simp [Y, κ']
  have Yj : ∀ j, j ≤ k → Y j 0 = A j ∧ Y j 1 = B j ∧ κ' j = K j := fun j hj => by
    have : j ≠ k + 1 := by omega
    simp [Y, κ', this]
  have orth : ∀ {T : Finset V}, IsBase x T → ∀ {a b}, a ∈ T → b ∈ T → a ≠ b → ⟪nn (x a), nn (x b)⟫_ℝ = 0 := fun hT a b ha hb hab =>
    nn_orth (hT.isClique ha hb hab).2
  have un : ∀ a, ‖nn (x a)‖ = 1 := fun a => nn_norm (hx.ne_zero a)
  refine ⟨fun j => nn (x (s j)), fun j i => nn (x (Y j i)), fun j i => κ' j (Y j i), nn_norm hv, hd, fun j j1 j2 => ?_, fun j j1 j2 => ?_, ?_,
    fun j i j1 j2 hi => ?_, fun j i i' j1 j2 hii hi => ?_⟩
  · obtain ⟨e0, e1, -⟩ := Yj j j2
    obtain ⟨r1, r2, r3, r4, -⟩ := hrow j j1 j2
    have hb := hF _ (h.memF j j1 j2)
    simp only [e0, e1]
    exact ⟨un _, orth hb (h.mem j j1 j2) r1 r3.symm, orth hb (h.mem j j1 j2) r2 r4.symm⟩
  · rcases Nat.lt_or_ge k j with hj | hj
    · obtain rfl : j = k + 1 := by omega
      simp only [Yl.1, Yl.2.1]; exact ⟨un _, un _, orth hTb ha hb hab⟩
    · obtain ⟨e0, e1, -⟩ := Yj j hj
      obtain ⟨r1, r2, -, -, r5, -⟩ := hrow j j1 hj
      simp only [e0, e1]
      exact ⟨un _, un _, orth (hF _ (h.memF j j1 hj)) r1 r2 r5⟩
  · simp only [Yl.1, Yl.2.1, Yl.2.2.1]; exact ⟨un _, orth hTb ha hc hac, orth hTb hb hc hbc⟩
  · have fin : ∀ {κ : V → ℕ} {a : V}, (κ a = 0 ∧ cosSq v (x a) ≤ d ∨ 1 ≤ κ a ∧ κ a < j ∧ ⟪x a, x (s (κ a))⟫_ℝ = 0) →
        κ a = 0 ∧ ⟪nn v, nn (x a)⟫_ℝ ^ 2 ≤ d ∨ 1 ≤ κ a ∧ κ a < j ∧ ⟪nn (x a), nn (x (s (κ a)))⟫_ℝ = 0 := by
      intro κ a h
      rw [nn_sq]
      exact h.imp id fun h => ⟨h.1, h.2.1, nn_orth h.2.2⟩
    unfold size at hi
    rcases Nat.lt_or_ge k j with hj | hj
    · obtain rfl : j = k + 1 := by omega
      rw [ite_eq_left rfl] at hi
      interval_cases i
      · simp only [Yl.1, Yl.2.2.2]; exact fin (k1 a ha (bad a ha))
      · simp only [Yl.2.1, Yl.2.2.2]; exact fin (k1 b hb (bad b hb))
      · simp only [Yl.2.2.1, Yl.2.2.2]; exact fin (k1 c hc (bad c hc))
    · rw [ite_eq_right (by omega)] at hi
      obtain ⟨e0, e1, e2⟩ := Yj j hj
      obtain ⟨-, -, -, -, -, -, r7, r8⟩ := hrow j j1 hj
      interval_cases i
      · simp only [e0, e2]; exact fin r7
      · simp only [e1, e2]; exact fin r8
  · unfold size at hi
    change Before (κ' j) (Y j i) (Y j i')
    rcases Nat.lt_or_ge k j with hj | hj
    · obtain rfl : j = k + 1 := by omega
      rw [ite_eq_left rfl] at hi
      rcases (by omega : i = 0 ∧ i' = 1 ∨ i = 0 ∧ i' = 2 ∨ i = 1 ∧ i' = 2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Yl.1, Yl.2.1, Yl.2.2.2]; exact oab
      · rw [Yl.1, Yl.2.2.1, Yl.2.2.2]; exact oab.trans obc
      · rw [Yl.2.1, Yl.2.2.1, Yl.2.2.2]; exact obc
    · rw [ite_eq_right (by omega)] at hi
      obtain ⟨rfl, rfl⟩ : i = 0 ∧ i' = 1 := by omega
      obtain ⟨e0, e1, e2⟩ := Yj j hj
      rw [e0, e1, e2]
      exact (hrow j j1 hj).2.2.2.2.2.1

/-- **How the selection ends**: unless a base is blocked, every unmet base has two available rays. -/
theorem procedure (hx : IsRays x) (hv : v ≠ 0) (hne : F.Nonempty) (hF : ∀ t ∈ F, IsBase x t) (hd : 0 ≤ d)
    (hB : ∀ k, k + 1 ≤ F.card → ∀ X y C, ¬Blocked (nn v) k d X y C) :
    ∃ k s t, IsChain x v F d k s t ∧ ∀ T ∈ unmetB F k s, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Avail x v d k s a ∧ Avail x v d k s b := by
  classical
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨a₀, -⟩ : t₀.Nonempty := by rw [← Finset.card_pos, (hF _ ht₀).card_eq]; norm_num
  obtain ⟨k, ⟨s, t, h⟩, hmax⟩ : ∃ k, (∃ s t, IsChain x v F d k s t) ∧ ¬∃ s t, IsChain x v F d (k + 1) s t := by
    by_contra hcon
    push Not at hcon
    have all : ∀ k, ∃ s t, IsChain x v F d k s t := by
      intro k
      induction k with
      | zero => exact ⟨fun _ => a₀, fun _ => ∅, ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
      | succ k ih => exact hcon k ih
    obtain ⟨s, t, h⟩ := all (F.card + 1)
    have := h.card
    omega
  refine ⟨k, s, t, h, fun T hT => ?_⟩
  obtain ⟨hTF, hTs⟩ := mem_unmet.1 hT
  have hk : k + 1 ≤ F.card := by have := h.card; have := Finset.card_pos.2 ⟨T, hT⟩; omega
  obtain ⟨a, ha, aA⟩ : ∃ a ∈ T, Avail x v d k s a := by
    by_contra hcon
    push Not at hcon
    obtain ⟨X, y, C, hbl⟩ := blocked_of hx hv hF hd h hT hcon
    exact hB k hk X y C hbl
  by_contra hcon
  push Not at hcon
  have only : ∀ b ∈ T, b ≠ a → ¬Avail x v d k s b := fun b hb hba => hcon a ha b hb hba.symm aA
  apply hmax
  refine ⟨Function.update s (k + 1) a, Function.update t (k + 1) T, ?_⟩
  have s1 : ∀ i, i ≤ k → Function.update s (k + 1) a i = s i := fun i hi => Function.update_of_ne (by omega) ..
  have t1 : ∀ i, i ≤ k → Function.update t (k + 1) T i = t i := fun i hi => Function.update_of_ne (by omega) ..
  have s2 : Function.update s (k + 1) a (k + 1) = a := Function.update_self ..
  have t2 : Function.update t (k + 1) T (k + 1) = T := Function.update_self ..
  have cs : ∀ j, j ≤ k + 1 → j ≤ k ∨ j = k + 1 := fun j hj => by omega
  refine ⟨fun j j1 j2 => ?_, fun j j1 j2 => ?_, fun j j1 j2 => ?_, fun j j1 j2 b hb hbs => ?_, fun i j i1 hij j2 => ?_, fun i j i1 hij j2 => ?_⟩ <;>
    rcases cs j j2 with hj | rfl
  · rw [t1 j hj]; exact h.memF j j1 hj
  · rw [t2]; exact hTF
  · rw [t1 j hj, s1 j hj]; exact h.mem j j1 hj
  · rw [t2, s2]; exact ha
  · rw [s1 j hj]; exact h.high j j1 hj
  · rw [s2]; exact aA.1
  · rw [t1 j hj] at hb; rw [s1 j hj] at hbs
    refine (h.unav j j1 hj b hb hbs).imp id fun ⟨i, i1, i2, i3⟩ => ⟨i, i1, i2, ?_⟩
    rw [s1 i (by omega)]; exact i3
  · rw [t2] at hb; rw [s2] at hbs
    refine (not_avail (only b hb hbs)).imp id fun ⟨i, i1, i2, i3⟩ => ⟨i, i1, i2, ?_⟩
    rw [s1 i (by omega)]; exact i3
  · rw [t1 j hj, s1 i (by omega)]; exact h.unmet i j i1 hij hj
  · rw [t2, s1 i (by omega)]; exact hTs i i1 (by omega)
  · rw [s1 j hj, s1 i (by omega)]; exact h.indep i j i1 hij hj
  · rw [s2, s1 i (by omega)]; exact aA.2 i i1 (by omega)

/-- Rays that are available after the selections, no two at a right angle and one in every unmet base, complete the choice. -/
theorem finish {k : ℕ} {s : ℕ → V} {t : ℕ → Finset V} (h : IsChain x v F d k s t) {c : Set V} (hc : ∀ a ∈ c, Avail x v d k s a)
    (hi : NoRightAngle x c) (hm : ∀ T ∈ unmetB F k s, ∃ a ∈ T, a ∈ c) :
    ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ ∀ a ∈ c, d < cosSq v (x a) := by
  classical
  refine ⟨{a | ∃ i, 1 ≤ i ∧ i ≤ k ∧ a = s i} ∪ c, ?_, fun T hT => ?_, ?_⟩
  · rintro a (⟨i, i1, i2, rfl⟩ | ha) b (⟨j, j1, j2, rfl⟩ | hb) hab
    · rcases lt_trichotomy i j with h1 | h1 | h1
      · exact h.indep i j i1 h1 j2
      · subst h1; exact absurd rfl hab
      · rw [real_inner_comm]; exact h.indep j i j1 h1 i2
    · exact (hc b hb).2 i i1 i2
    · rw [real_inner_comm]; exact (hc a ha).2 j j1 j2
    · exact hi a ha b hb hab
  · by_cases hu : ∀ i, 1 ≤ i → i ≤ k → s i ∉ T
    · obtain ⟨a, ha, hac⟩ := hm T (mem_unmet.2 ⟨hT, hu⟩)
      exact ⟨a, ha, Or.inr hac⟩
    · push Not at hu
      obtain ⟨i, i1, i2, hi⟩ := hu
      exact ⟨s i, hi, Or.inl ⟨i, i1, i2, rfl⟩⟩
  · rintro a (⟨i, i1, i2, rfl⟩ | ha)
    · exact h.high i i1 i2
    · exact (hc a ha).1

/-- At most four unmet bases: the hand lemma finishes. -/
theorem finish_four (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {k : ℕ} {s : ℕ → V} {t : ℕ → Finset V} (h : IsChain x v F d k s t)
    (h2 : ∀ T ∈ unmetB F k s, ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧ Avail x v d k s a ∧ Avail x v d k s b) (h4 : (unmetB F k s).card ≤ 4) :
    ∃ c : Set V, NoRightAngle x c ∧ (∀ t ∈ F, ∃ a ∈ t, a ∈ c) ∧ ∀ a ∈ c, d < cosSq v (x a) := by
  obtain ⟨c, c1, c2, c3⟩ := four_triples (noSquare hx) (unmetB F k s) (fun T hT => hF T (mem_unmet.1 hT).1) h4
    {a | Avail x v d k s a} h2
  exact finish h (fun a ha => c1 ha) (fun a ha b hb hab h0 => c2 a ha b hb ⟨hab, h0⟩) c3

end SevenApart
