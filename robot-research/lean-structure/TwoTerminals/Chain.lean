import TwoTerminals.Hand
import SevenApart.Forced

/-!
# Selecting forced rays (027f, "From choices to a short list of causes")

`σ 0`, `σ 1` are the two prescribed rays, `σ 2, σ 3, …` the forced ones.  `outcome`: at most `m` bases; then the choice can be
completed, or a base is blocked after at most `m - 1` forced selections (`Blk`), or there are five unmet bases with two available
rays each.
-/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting
open SevenApart (nn nn_norm nn_orth separate noSquare four_triples)

namespace TwoTerminals

variable {V : Type} {x : V → E} {F : Finset (Finset V)}

/-- `σ (j+2)` is the only ray of the base `t j` that was available when `σ 0, …, σ (j+1)` were selected. -/
structure Chain (x : V → E) (F : Finset (Finset V)) (k : ℕ) (σ : ℕ → V) (t : ℕ → Finset V) : Prop where
  memF : ∀ j < k, t j ∈ F
  mem : ∀ j < k, σ (j + 2) ∈ t j
  unav : ∀ j < k, ∀ y ∈ t j, y ≠ σ (j + 2) → ∃ q < j + 2, ⟪x (σ q), x y⟫_ℝ = 0
  unmet : ∀ j < k, ∀ q < j + 2, σ q ∉ t j
  indep : ∀ p q, p < q → q < k + 2 → ⟪x (σ p), x (σ q)⟫_ℝ ≠ 0

/-- Available after `k` forced selections. -/
def Avail (x : V → E) (k : ℕ) (σ : ℕ → V) (y : V) : Prop := ∀ q < k + 2, ⟪x (σ q), x y⟫_ℝ ≠ 0

open Classical in
/-- The unmet bases. -/
noncomputable def unmetB (F : Finset (Finset V)) (k : ℕ) (σ : ℕ → V) : Finset (Finset V) := {t ∈ F | ∀ q < k + 2, σ q ∉ t}

theorem mem_unmet {k : ℕ} {σ : ℕ → V} {T : Finset V} : T ∈ unmetB F k σ ↔ T ∈ F ∧ ∀ q < k + 2, σ q ∉ T := by
  simp only [unmetB, Finset.mem_filter]

theorem Chain.card {k : ℕ} {σ : ℕ → V} {t : ℕ → Finset V} (h : Chain x F k σ t) : k + (unmetB F k σ).card ≤ F.card := by
  classical
  have inj : Set.InjOn t (Finset.range k : Finset ℕ) := by
    intro i hi j hj hij
    rw [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd (hij ▸ h.mem i hi) (h.unmet j hj (i + 2) (by omega))
    · exact h1
    · exact absurd (hij ▸ h.mem j hj) (h.unmet i hi (j + 2) (by omega))
  have c1 : ((Finset.range k).image t).card = k := by rw [Finset.card_image_of_injOn inj, Finset.card_range]
  have dj : Disjoint ((Finset.range k).image t) (unmetB F k σ) := by
    rw [Finset.disjoint_left]
    intro T h1 h2
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 h1
    rw [Finset.mem_range] at hj
    exact (mem_unmet.1 h2).2 (j + 2) (by omega) (h.mem j hj)
  have c2 := Finset.card_union_of_disjoint dj
  rw [c1] at c2
  rw [← c2]
  refine Finset.card_le_card (Finset.union_subset ?_ fun _ h => (mem_unmet.1 h).1)
  intro T hT
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hT
  exact h.memF j (Finset.mem_range.1 hj)

/-- `k` rays are forced one after the other and then a base is blocked.  `u 0`, `u 1` are the two prescribed unit vectors, `u (j+2)`
is the ray forced in row `j`; `z j i` are the rays of the base of row `j`, the forced one last; `C j i` is the number of a selected
ray that rules out `z j i`. -/
structure Blk (k : ℕ) (C : ℕ → ℕ → ℕ) (z : ℕ → ℕ → E) (u : ℕ → E) : Prop where
  u0 : ‖u 0‖ = 1
  u1 : ‖u 1‖ = 1
  base : ∀ j ≤ k, Base (z j 0) (z j 1) (z j 2)
  forced : ∀ j < k, u (j + 2) = z j 2
  cause : ∀ j ≤ k, ∀ i < 2, C j i < j + 2 ∧ ⟪u (C j i), z j i⟫_ℝ = 0
  third : C k 2 < k + 2 ∧ ⟪u (C k 2), z k 2⟫_ℝ = 0
  sorted : ∀ j ≤ k, C j 0 < C j 1
  sorted' : C k 1 < C k 2

/-- The rays of a base as unit vectors. -/
theorem base_of (hx : IsRays x) {T : Finset V} (hT : IsBase x T) {a b c : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) : Base (nn (x a)) (nn (x b)) (nn (x c)) :=
  ⟨nn_norm (hx.ne_zero a), nn_norm (hx.ne_zero b), nn_norm (hx.ne_zero c), nn_orth (hT.isClique ha hb hab).2,
    nn_orth (hT.isClique ha hc hac).2, nn_orth (hT.isClique hb hc hbc).2⟩

/-- Two rays of a base ruled out by selected rays outside the base: different causes, in increasing order. -/
theorem two_causes (hx : IsRays x) {T : Finset V} (hT : IsBase x T) {σ : ℕ → V} {n : ℕ} (hs : ∀ q < n, σ q ∉ T) {s : V} (hsT : s ∈ T)
    (h : ∀ y ∈ T, y ≠ s → ∃ q < n, ⟪x (σ q), x y⟫_ℝ = 0) :
    ∃ a b p q, a ∈ T ∧ b ∈ T ∧ a ≠ b ∧ a ≠ s ∧ b ≠ s ∧ p < q ∧ q < n ∧ ⟪x (σ p), x a⟫_ℝ = 0 ∧ ⟪x (σ q), x b⟫_ℝ = 0 := by
  classical
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (show (T.erase s).card = 2 by rw [Finset.card_erase_of_mem hsT, hT.card_eq])
  have ma : a ∈ T.erase s := by rw [he]; simp
  have mb : b ∈ T.erase s := by rw [he]; simp
  rw [Finset.mem_erase] at ma mb
  obtain ⟨p, hp, ep⟩ := h a ma.2 ma.1
  obtain ⟨q, hq, eq⟩ := h b mb.2 mb.1
  rcases lt_trichotomy p q with h1 | h1 | h1
  · exact ⟨a, b, p, q, ma.2, mb.2, hab, ma.1, mb.1, h1, hq, ep, eq⟩
  · subst h1; exact absurd (separate hx hT (hs p hp) ma.2 mb.2 ep eq) hab
  · exact ⟨b, a, q, p, mb.2, ma.2, hab.symm, mb.1, ma.1, h1, hp, eq, ep⟩

/-- The same for a completely blocked base. -/
theorem three_causes (hx : IsRays x) {T : Finset V} (hT : IsBase x T) {σ : ℕ → V} {n : ℕ} (hs : ∀ q < n, σ q ∉ T)
    (h : ∀ y ∈ T, ∃ q < n, ⟪x (σ q), x y⟫_ℝ = 0) :
    ∃ a b c p q r, a ∈ T ∧ b ∈ T ∧ c ∈ T ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ p < q ∧ q < r ∧ r < n ∧
      ⟪x (σ p), x a⟫_ℝ = 0 ∧ ⟪x (σ q), x b⟫_ℝ = 0 ∧ ⟪x (σ r), x c⟫_ℝ = 0 := by
  classical
  choose! κ h1 h2 using h
  -- `c` with the largest cause
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image T κ (by rw [← Finset.card_pos, hT.card_eq]; norm_num)
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 (show (T.erase c).card = 2 by rw [Finset.card_erase_of_mem hc, hT.card_eq])
  have ma : a ∈ T.erase c := by rw [he]; simp
  have mb : b ∈ T.erase c := by rw [he]; simp
  rw [Finset.mem_erase] at ma mb
  have inj : ∀ y ∈ T, ∀ z ∈ T, κ y = κ z → y = z := fun y hy z hz e =>
    separate hx hT (hs _ (h1 y hy)) hy hz (h2 y hy) (by rw [e]; exact h2 z hz)
  have ac : κ a < κ c := lt_of_le_of_ne (hmax a ma.2) fun e => ma.1 (inj a ma.2 c hc e)
  have bc : κ b < κ c := lt_of_le_of_ne (hmax b mb.2) fun e => mb.1 (inj b mb.2 c hc e)
  rcases lt_trichotomy (κ a) (κ b) with h3 | h3 | h3
  · exact ⟨a, b, c, _, _, _, ma.2, mb.2, hc, hab, ma.1, mb.1, h3, bc, h1 c hc, h2 a ma.2, h2 b mb.2, h2 c hc⟩
  · exact absurd (inj a ma.2 b mb.2 h3) hab
  · exact ⟨b, a, c, _, _, _, mb.2, ma.2, hc, hab.symm, mb.1, ma.1, h3, ac, h1 c hc, h2 b mb.2, h2 a ma.2, h2 c hc⟩

/-- A base without an available ray after `k` forced selections. -/
theorem blocked_of (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {k : ℕ} {σ : ℕ → V} {t : ℕ → Finset V} (h : Chain x F k σ t)
    {T : Finset V} (hT : T ∈ unmetB F k σ) (hno : ∀ y ∈ T, ¬Avail x k σ y) : ∃ C z, Blk k C z fun q => nn (x (σ q)) := by
  classical
  obtain ⟨hTF, hTs⟩ := mem_unmet.1 hT
  have hTb := hF T hTF
  obtain ⟨a, b, c, p, q, r, ha, hb, hc, hab, hac, hbc, pq, qr, rn, ea, eb, ec⟩ := three_causes hx hTb hTs (fun y hy => by
    have := hno y hy
    unfold Avail at this
    push Not at this
    exact this)
  have rows : ∀ j, ∃ (a b : V) (p q : ℕ), j < k → a ∈ t j ∧ b ∈ t j ∧ a ≠ b ∧ a ≠ σ (j + 2) ∧ b ≠ σ (j + 2) ∧ p < q ∧ q < j + 2 ∧
      ⟪x (σ p), x a⟫_ℝ = 0 ∧ ⟪x (σ q), x b⟫_ℝ = 0 := by
    intro j
    by_cases hj : j < k
    · obtain ⟨a, b, p, q, h1⟩ := two_causes hx (hF _ (h.memF j hj)) (h.unmet j hj) (h.mem j hj) (h.unav j hj)
      exact ⟨a, b, p, q, fun _ => h1⟩
    · exact ⟨a, a, 0, 0, fun h => absurd h hj⟩
  choose A B P Q hrow using rows
  refine ⟨fun j i => if j < k then (if i = 0 then P j else Q j) else if i = 0 then p else if i = 1 then q else r,
    fun j i => if j < k then (if i = 0 then nn (x (A j)) else if i = 1 then nn (x (B j)) else nn (x (σ (j + 2)))) else
      if i = 0 then nn (x a) else if i = 1 then nn (x b) else nn (x c), nn_norm (hx.ne_zero _), nn_norm (hx.ne_zero _),
    fun j _ => ?_, fun j hj => ?_, fun j hj i hi => ?_, ?_, fun j hj => ?_, ?_⟩
  · by_cases hj : j < k
    · obtain ⟨r1, r2, r3, r4, r5, -⟩ := hrow j hj
      simp only [hj, ite_true, one_ne_zero, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      exact base_of hx (hF _ (h.memF j hj)) r1 r2 (h.mem j hj) r3 r4 r5
    · simp only [hj, ite_true, one_ne_zero, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      exact base_of hx hTb ha hb hc hab hac hbc
  · simp [hj]
  · by_cases hj' : j < k
    · obtain ⟨-, -, -, -, -, r6, r7, r8, r9⟩ := hrow j hj'
      interval_cases i <;> simp only [hj', ite_true, one_ne_zero, ite_false]
      · exact ⟨by omega, nn_orth r8⟩
      · exact ⟨r7, nn_orth r9⟩
    · obtain rfl : j = k := by omega
      interval_cases i <;> simp only [hj', ite_true, one_ne_zero, ite_false]
      · exact ⟨by omega, nn_orth ea⟩
      · exact ⟨by omega, nn_orth eb⟩
  · simp only [lt_irrefl, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
    exact ⟨rn, nn_orth ec⟩
  · by_cases hj' : j < k
    · simp only [hj', ite_true, one_ne_zero, ite_false]; exact (hrow j hj').2.2.2.2.2.1
    · simp only [hj', ite_true, one_ne_zero, ite_false]; exact pq
  · simp only [lt_irrefl, ite_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, one_ne_zero, ite_true]; exact qr

/-- **How the selection ends**: a base is blocked, or every unmet base has two available rays. -/
theorem procedure (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {a b : V} (hab : ⟪x a, x b⟫_ℝ ≠ 0) :
    ∃ k σ t, σ 0 = a ∧ σ 1 = b ∧ Chain x F k σ t ∧ ((k + 1 ≤ F.card ∧ ∃ C z, Blk k C z fun q => nn (x (σ q))) ∨
      ∀ T ∈ unmetB F k σ, ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧ Avail x k σ y ∧ Avail x k σ z) := by
  classical
  obtain ⟨k, ⟨σ, t, h0, h1, h⟩, hmax⟩ : ∃ k, (∃ σ t, σ 0 = a ∧ σ 1 = b ∧ Chain x F k σ t) ∧
      ¬∃ σ t, σ 0 = a ∧ σ 1 = b ∧ Chain x F (k + 1) σ t := by
    by_contra hcon
    push Not at hcon
    have all : ∀ k, ∃ σ t, σ 0 = a ∧ σ 1 = b ∧ Chain x F k σ t := by
      intro k
      induction k with
      | zero =>
        refine ⟨fun n => if n = 0 then a else b, fun _ => ∅, rfl, rfl, ⟨by omega, by omega, by omega, by omega, fun p q hpq hq => ?_⟩⟩
        obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 1 := by omega
        exact hab
      | succ k ih => exact hcon k ih
    obtain ⟨σ, t, -, -, h⟩ := all (F.card + 1)
    have := h.card
    omega
  refine ⟨k, σ, t, h0, h1, h, ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨n1, n2⟩ := hcon
  push Not at n2
  obtain ⟨T, hT, hT2⟩ := n2
  obtain ⟨hTF, hTs⟩ := mem_unmet.1 hT
  have hk : k + 1 ≤ F.card := by have := h.card; have := Finset.card_pos.2 ⟨T, hT⟩; omega
  obtain ⟨y, hy, yA⟩ : ∃ y ∈ T, Avail x k σ y := by
    by_contra hcon
    push Not at hcon
    exact n1 ⟨hk, blocked_of hx hF h hT hcon⟩
  have only : ∀ z ∈ T, z ≠ y → ¬Avail x k σ z := fun z hz hzy => hT2 y hy z hz hzy.symm yA
  apply hmax
  have s1 : ∀ i, i < k + 2 → Function.update σ (k + 2) y i = σ i := fun i hi => Function.update_of_ne (by omega) ..
  have t1 : ∀ i, i < k → Function.update t k T i = t i := fun i hi => Function.update_of_ne (by omega) ..
  have s2 : Function.update σ (k + 2) y (k + 2) = y := Function.update_self ..
  have t2 : Function.update t k T k = T := Function.update_self ..
  refine ⟨Function.update σ (k + 2) y, Function.update t k T, by rw [s1 0 (by omega), h0], by rw [s1 1 (by omega), h1],
    ⟨fun j hj => ?_, fun j hj => ?_, fun j hj z hz hzs => ?_, fun j hj q hq => ?_, fun p q hpq hq => ?_⟩⟩
  · rcases (by omega : j < k ∨ j = k) with hj | rfl
    · rw [t1 j hj]; exact h.memF j hj
    · rw [t2]; exact hTF
  · rcases (by omega : j < k ∨ j = k) with hj | rfl
    · rw [t1 j hj, s1 _ (by omega)]; exact h.mem j hj
    · rw [t2, s2]; exact hy
  · rcases (by omega : j < k ∨ j = k) with hj | rfl
    · rw [t1 j hj] at hz; rw [s1 _ (by omega)] at hzs
      obtain ⟨q, q1, q2⟩ := h.unav j hj z hz hzs
      exact ⟨q, q1, by rw [s1 q (by omega)]; exact q2⟩
    · rw [t2] at hz; rw [s2] at hzs
      have := only z hz hzs
      unfold Avail at this
      push Not at this
      obtain ⟨q, q1, q2⟩ := this
      exact ⟨q, q1, by rw [s1 q q1]; exact q2⟩
  · rcases (by omega : j < k ∨ j = k) with hj | rfl
    · rw [t1 j hj, s1 q (by omega)]; exact h.unmet j hj q hq
    · rw [t2, s1 q hq]; exact hTs q hq
  · rcases (by omega : q < k + 2 ∨ q = k + 2) with hq | rfl
    · rw [s1 q hq, s1 p (by omega)]; exact h.indep p q hpq hq
    · rw [s2, s1 p hpq]; exact yA p hpq

/-- Available rays, no two at a right angle and one in every unmet base, complete the choice. -/
theorem finish {k : ℕ} {σ : ℕ → V} {t : ℕ → Finset V} (h : Chain x F k σ t) {c : Set V} (hc : ∀ y ∈ c, Avail x k σ y)
    (hi : NoRightAngle x c) (hm : ∀ T ∈ unmetB F k σ, ∃ y ∈ T, y ∈ c) : Extends x (σ 0) (σ 1) F := by
  classical
  refine ⟨{y | ∃ q, q < k + 2 ∧ y = σ q} ∪ c, ?_, Or.inl ⟨0, by omega, rfl⟩, Or.inl ⟨1, by omega, rfl⟩, fun T hT => ?_⟩
  · rintro a (⟨i, i1, rfl⟩ | ha) b (⟨j, j1, rfl⟩ | hb) hab
    · rcases lt_trichotomy i j with h1 | h1 | h1
      · exact h.indep i j h1 j1
      · subst h1; exact absurd rfl hab
      · rw [real_inner_comm]; exact h.indep j i h1 i1
    · exact hc b hb i i1
    · rw [real_inner_comm]; exact hc a ha j j1
    · exact hi a ha b hb hab
  · by_cases hu : ∀ q < k + 2, σ q ∉ T
    · obtain ⟨a, ha, hac⟩ := hm T (mem_unmet.2 ⟨hT, hu⟩)
      exact ⟨a, ha, Or.inr hac⟩
    · push Not at hu
      obtain ⟨i, i1, hi⟩ := hu
      exact ⟨σ i, hi, Or.inl ⟨i, i1, rfl⟩⟩

/-- **Outcome.**  If `a`, `b` do not extend over `F`, then a base is blocked after `k ≤ |F| - 1` forced selections, or `k` rays are
forced and at least five unmet bases are left, each with two available rays. -/
theorem outcome (hx : IsRays x) (hF : ∀ t ∈ F, IsBase x t) {a b : V} (hab : ⟪x a, x b⟫_ℝ ≠ 0) (hE : ¬Extends x a b F) :
    ∃ k σ t, σ 0 = a ∧ σ 1 = b ∧ Chain x F k σ t ∧ ((k + 1 ≤ F.card ∧ ∃ C z, Blk k C z fun q => nn (x (σ q))) ∨
      5 ≤ (unmetB F k σ).card ∧ ∀ T ∈ unmetB F k σ, ∃ y ∈ T, ∃ z ∈ T, y ≠ z ∧ Avail x k σ y ∧ Avail x k σ z) := by
  obtain ⟨k, σ, t, h0, h1, h, h2⟩ := procedure hx hF hab
  refine ⟨k, σ, t, h0, h1, h, h2.imp id fun h2 => ⟨?_, h2⟩⟩
  by_contra h5
  obtain ⟨c, c1, c2, c3⟩ := four_triples (noSquare hx) (unmetB F k σ) (fun T hT => hF T (mem_unmet.1 hT).1) (by omega)
    {y | Avail x k σ y} h2
  subst h0; subst h1
  exact hE (finish h (fun a ha => c1 ha) (fun a ha b hb hab h0 => c2 a ha b hb ⟨hab, h0⟩) c3)

end TwoTerminals
