import ThirtySixContacts.Rays

/-! # Inequality (5) at a turn, and all fields of `LocalAt` -/

open MeasureTheory Set Real
open scoped InnerProductSpace
open Classical TriangleRules

namespace ThirtySixContacts

open Turns (nx nx_norm nx_zero nx_sq cosSq cosTwoSq)
open TurnsHarmonic (Fend Fend_eq)
open TwoAverages (Cand partners marks mates mark_geo unique_angle Ang mem_Ang BeatA BothA h0)
open ExceptionalTurn (price score Wb Cb SameQ Perp LocalAt rew sT tT uT tanNear ang)
open Mates (at')
open Polygon (Frame)
open PatternRule (dir)
open TwoWinners (gapF Win)

/-- The angle to the nearer mate. -/
noncomputable def near (t : ℝ) : ℝ := min t (π / 2 - t)

lemma near_or (t : ℝ) : near t = t ∨ near t = π / 2 - t := min_choice _ _

lemma near_mem {t : ℝ} (h0 : 0 < t) (h1 : t < π / 2) : 0 < near t ∧ near t ≤ π / 4 :=
  ⟨lt_min h0 (by linarith), by unfold near; rcases min_cases t (π / 2 - t) with h | h <;> linarith⟩

lemma XX_sym (t : ℝ) : XX (π / 2 - t) = XX t := by
  unfold XX; rw [show 2 * (π / 2 - t) = π - 2 * t by ring, cos_pi_sub, neg_sq]

lemma XX_near (t : ℝ) : XX (near t) = XX t := by rcases near_or t with h | h <;> rw [h]; exact XX_sym t

lemma Q1_near (t : ℝ) : Q1 (near t) - EE (near t) = 10 ^ 6 * (gapF t + gapF (π / 2 - t) - 1 / 3) + 37000 * (h0 - dd t - dd (π / 2 - t)) := by
  unfold Q1
  rcases near_or t with h | h <;> rw [h]
  · ring
  · rw [sub_sub_cancel]; ring

/-- The two possible values of `s`. -/
lemma two_values {t₁ t₂ : ℝ} (a0 : 0 < t₁) (a1 : t₁ < π / 2) (b0 : 0 < t₂) (b1 : t₂ < π / 2) :
    |sin (t₁ - t₂)| = cos (near t₁ + near t₂) ∨ |sin (t₁ - t₂)| = |sin (near t₁ - near t₂)| := by
  have m1 := near_mem a0 a1; have m2 := near_mem b0 b1
  have c := cos_nonneg_of_neg_pi_div_two_le_of_le (x := near t₁ + near t₂) (by linarith) (by linarith)
  rcases near_or t₁ with h | h <;> rcases near_or t₂ with k | k <;> rw [h, k] at c ⊢
  · exact Or.inr rfl
  · left; rw [← abs_of_nonneg c, show t₁ + (π / 2 - t₂) = t₁ - t₂ + π / 2 by ring, cos_add_pi_div_two, abs_neg]
  · left; rw [← abs_of_nonneg c, show π / 2 - t₁ + t₂ = π / 2 - (t₁ - t₂) by ring, cos_pi_div_two_sub]
  · right; rw [show π / 2 - t₁ - (π / 2 - t₂) = -(t₁ - t₂) by ring, sin_neg, abs_neg]

section
variable {V : Type} {x : V → E} {T : Finset (Finset V)} {A : Finset V} {v : V}
variable (hx : BowTies.IsRays x) (hT : Turns.Bases x T)
include hx hT

/-- `v` wins `A`, `y` is stronger and wins `B`. -/
def Wy (x : V → E) (A B : Finset V) (v y : V) : Set E :=
  {p | (∀ w ∈ A, w ≠ v → ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x v⟫_ℝ ^ 2) ∧ ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 ∧
      ∀ w ∈ B, w ≠ y → ⟪p, nx x w⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2}

variable {b c : V} {τ : V → ℝ} {σ : V → Prop} (L : Loc x T A v b c τ σ)
include L

omit hx hT in
lemma beat_one {y : V} (hy : y ∈ marks x T A v) :
    dir.real (BeatA (nx x v) (nx x b) (nx x c) {an τ σ y}) = gapF (τ y) + gapF (π / 2 - τ y) - 1 / 3 := by
  have m1 : Marks [τ y] := ⟨by simp, by simpa using L.ran y hy⟩
  have m0 : Marks [] := ⟨by simp, by simp⟩
  by_cases h : σ y
  · have := beat_eq L.fr m0 m1
    rw [show Ang ([] : List ℝ).toFinset [τ y].toFinset = {an τ σ y} by ext t; simp [mem_Ang, an, h]] at this
    rw [this]; simp only [gapSum]; rw [sub_zero, sub_zero, gapF_half]; ring
  · have := beat_eq L.fr m1 m0
    rw [show Ang [τ y].toFinset ([] : List ℝ).toFinset = {an τ σ y} by ext t; simp [mem_Ang, an, h]] at this
    rw [this]; simp only [gapSum]; rw [sub_zero, sub_zero, gapF_half]; ring

/-- **One contact of a turn**: the probability with the loss taken off. -/
theorem one_contact (hA : A ∈ T) {B : Finset V} (hB : B ∈ partners x T A v) {y u : V} (hy : y ∈ B) (hyM : y ∈ marks x T A v) (hu : u ∈ B) (huy : u ≠ y)
    (pos : 0 < near (ang x v u)) :
    dir.real (Wy x A B v y) ≤ gapF (τ y) + gapF (π / 2 - τ y) - 1 / 3 - loss (near (τ y)) (near (ang x v u)) := by
  obtain ⟨hBT, d, -⟩ := Finset.mem_filter.1 hB
  have hv : v ∈ A := by rw [L.eA]; simp
  have hb : b ∈ A := by rw [L.eA]; simp
  have hc : c ∈ A := by rw [L.eA]; simp
  have o := (Finset.mem_filter.1 hyM).2.1.2
  have o' : ⟪x y, x v⟫_ℝ = 0 := by rw [real_inner_comm]; exact o
  obtain ⟨m, n, eB, my, ny, mn, fr⟩ := mates hx hT hBT hy
  have hm : m ∈ B := by rw [eB]; simp
  have hn : n ∈ B := by rw [eB]; simp
  have r := near_mem (L.ran y hyM).1 (L.ran y hyM).2
  have an1 : ang x v u ≤ π / 2 := arccos_le_pi_div_two.2 (sqrt_nonneg _)
  have cs1 : cosSq x v u ≤ 1 := by
    rw [← nx_sq, sq_le_one_iff_abs_le_one]
    have := abs_real_inner_le_norm (nx x v) (nx x u)
    rwa [nx_norm hx.ne_zero, nx_norm hx.ne_zero, one_mul] at this
  have q : cos (ang x v u) ^ 2 = cosSq x v u := by
    unfold ExceptionalTurn.ang
    rw [cos_arccos (by linarith [sqrt_nonneg (cosSq x v u)]) (sqrt_le_one.2 cs1), sq_sqrt (Turns.cosSq_nonneg v u)]
  have pos2 : near (ang x v u) ≤ π / 4 := by
    unfold near; rcases min_cases (ang x v u) (π / 2 - ang x v u) with h | h <;> linarith
  have T' := triangleLoss (nx x v) (nx x b) (nx x c) (nx x y) (nx x m) (nx x n) L.fr fr (nx_zero o) (near (τ y)) (near (ang x v u)) r.1 r.2 pos pos2
    (by
      show XX (near (τ y)) = _
      rw [XX_near, ← L.Fend_mark hx (hT A hA) hyM, nx_sq, Fend_eq hx.ne_zero (hT A hA) hv hb L.bv o]
      rfl)
    (by
      show XX (near (ang x v u)) = _
      rw [XX_near, nx_sq]
      have e1 := Fend_eq hx.ne_zero (hT B hBT) hy hu huy o'
      have e2 := Fend_eq hx.ne_zero (hT B hBT) hy hm my o'
      rw [e1] at e2
      unfold Turns.cosTwoSq at e2
      rw [← e2, ← q]
      unfold XX; rw [cos_two_mul]; ring)
  have one := beat_one L hyM
  have key := measureReal_inter_add_sdiff (μ := dir) (s := BeatA (nx x v) (nx x b) (nx x c) {an τ σ y})
    (TwoWinners.measurable_Win (nx x y) (nx x m) (nx x n))
  have s1 : dir.real (Wy x A B v y) ≤ dir.real (BeatA (nx x v) (nx x b) (nx x c) {an τ σ y} ∩ Win (nx x y) (nx x m) (nx x n)) := by
    refine measureReal_mono ?_
    rintro p ⟨h1, h2, h3⟩
    exact ⟨⟨h1 b hb L.bv, h1 c hc L.cv, _, Finset.mem_singleton_self _, by rwa [← L.sq_eq hyM]⟩, h3 m hm my, h3 n hn ny⟩
  have s2 : dir.real {p | p ∈ Win (nx x v) (nx x b) (nx x c) ∧ ⟪p, nx x v⟫_ℝ ^ 2 < ⟪p, nx x y⟫_ℝ ^ 2 ∧ p ∉ Win (nx x y) (nx x m) (nx x n)} ≤
      dir.real (BeatA (nx x v) (nx x b) (nx x c) {an τ σ y} \ Win (nx x y) (nx x m) (nx x n)) := by
    refine measureReal_mono ?_
    rintro p ⟨h1, h2, h3⟩
    exact ⟨⟨h1.1, h1.2, _, Finset.mem_singleton_self _, by rwa [← L.sq_eq hyM]⟩, h3⟩
  linarith

/-- **Inequality (5).** -/
theorem turn_le (N : TurnLocal) (hA : A ∈ T) (h2 : (marks x T A v).card = 2) (hs : ¬SameQ x T A v) (hm : (partners x T A v).card = 2)
    {p : Turns.Turn V} (hp : Turns.IsTurn x T p) (pm : p.m = v) (py : p.y ∈ marks x T A v) (pz : p.z ∈ marks x T A v)
    (pB : p.B ∈ partners x T A v) (pC : p.C ∈ partners x T A v) : score x T A v - 400 * rew (sT x p) (tT x p) (uT x p) ≤ 29760 := by
  have hπ := pi_pos
  have hv : v ∈ A := by rw [L.eA]; simp
  obtain ⟨sp, tp, -, up, -⟩ := ExceptionalTurn.turn_pos hx hT hp
  obtain ⟨hBT, dB, -⟩ := Finset.mem_filter.1 pB
  obtain ⟨hCT, dC, -⟩ := Finset.mem_filter.1 pC
  have oy := (Finset.mem_filter.1 py).2.1
  have oz := (Finset.mem_filter.1 pz).2.1
  have BC : p.B ≠ p.C := fun e => hp.ne (unique_angle hx hT hA hBT dB hv hv hp.yB (e ▸ hp.zC) oy oz).2
  have eP : partners x T A v = {p.B, p.C} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset pB (Finset.singleton_subset_iff.2 pC)) (by rw [hm, Finset.card_pair BC])).symm
  have eM : marks x T A v = {p.y, p.z} :=
    (Finset.eq_of_subset_of_card_le (Finset.insert_subset py (Finset.singleton_subset_iff.2 pz)) (by rw [h2, Finset.card_pair hp.ne])).symm
  have only : ∀ {B y y'}, B ∈ partners x T A v → y ∈ B → y' ∈ B → (orthGraph x).Adj v y → (orthGraph x).Adj v y' → y' = y :=
    fun hB h h' e e' => by
      obtain ⟨hB1, d, -⟩ := Finset.mem_filter.1 hB
      exact (unique_angle hx hT hA hB1 d hv hv h' h e' e).2
  -- the angles at the ends
  have an0 : ∀ u, 0 ≤ near (ang x v u) := fun u => le_min (arccos_nonneg _) (by
    have : ang x v u ≤ π / 2 := arccos_le_pi_div_two.2 (sqrt_nonneg _)
    linarith)
  have an1 : ∀ u, near (ang x v u) ≤ π / 4 := fun u => by
    unfold near; rcases min_cases (ang x v u) (π / 2 - ang x v u) with h | h <;> linarith
  have tt : tT x p = tan (near (ang x v p.w)) := by unfold ExceptionalTurn.tT ExceptionalTurn.tanNear near; rw [pm]
  have tu : uT x p = tan (near (ang x v p.u)) := by unfold ExceptionalTurn.uT ExceptionalTurn.tanNear near; rw [pm]
  have b1 : 0 < near (ang x v p.u) := (an0 _).lt_of_ne fun e => by rw [tu, ← e, tan_zero] at up; exact lt_irrefl _ up
  have b2 : 0 < near (ang x v p.w) := (an0 _).lt_of_ne fun e => by rw [tt, ← e, tan_zero] at tp; exact lt_irrefl _ tp
  have c1 := one_contact hx hT L hA pB hp.yB py hp.uB hp.uy b1
  have c2 := one_contact hx hT L hA pC hp.zC pz hp.wC hp.wz b2
  -- the first experiment
  have W : dir.real (Wb x T A v) ≤ dir.real (Wy x A p.B v p.y) + dir.real (Wy x A p.C v p.z) := by
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rintro q ⟨h1, B, hB, y, hy, e, h2, h3⟩
    have hB' := hB
    rw [eP, Finset.mem_insert, Finset.mem_singleton] at hB'
    rcases hB' with rfl | rfl
    · obtain rfl := only hB hp.yB hy oy e
      exact Or.inl ⟨h1, h2, h3⟩
    · obtain rfl := only hB hp.zC hy oz e
      exact Or.inr ⟨h1, h2, h3⟩
  -- the second experiment
  obtain ⟨y', z', yz, eM', sy, sz, ly, lz⟩ := L.split_two hx h2 hs
  have ry := L.ran _ py
  have rz := L.ran _ pz
  have C : dd (τ p.y) + dd (π / 2 - τ p.y) + (dd (τ p.z) + dd (π / 2 - τ p.z)) ≤ dir.real (Cb x T A v) := by
    refine le_trans ?_ L.events.2
    have m : ∀ y ∈ marks x T A v, Marks [τ y] := fun y hy => ⟨by simp, by simpa using L.ran y hy⟩
    have := both_ge L.fr (m y' (by rw [eM']; simp)) (m z' (by rw [eM']; simp))
    rw [ly, lz]
    refine le_trans (le_of_eq ?_) this
    simp only [ends, ite_eq_right (List.cons_ne_nil _ _), List.headD_cons, List.getLastD_cons, List.getLastD_nil]
    have : ({p.y, p.z} : Finset V) = {y', z'} := eM.symm.trans eM'
    have h1 : p.y ∈ ({y', z'} : Finset V) := by rw [← this]; simp
    have h2 : p.z ∈ ({y', z'} : Finset V) := by rw [← this]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    have ne := hp.ne
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) ne
    · rw [h1, h2]
    · rw [h1, h2]; ring
    · exact absurd (h1.trans h2.symm) ne
  -- the prices
  have cs : ∀ {u}, XX (near (ang x v u)) = cosTwoSq x v u := fun {u} => by
    have cs1 : cosSq x v u ≤ 1 := by
      rw [← nx_sq, sq_le_one_iff_abs_le_one]
      have := abs_real_inner_le_norm (nx x v) (nx x u)
      rwa [nx_norm hx.ne_zero, nx_norm hx.ne_zero, one_mul] at this
    rw [XX_near]
    unfold XX Turns.cosTwoSq ExceptionalTurn.ang
    rw [cos_two_mul, cos_arccos (by linarith [sqrt_nonneg (cosSq x v u)]) (sqrt_le_one.2 cs1), sq_sqrt (Turns.cosSq_nonneg v u)]; ring
  have P : ∑ B ∈ partners x T A v, ∑ y ∈ B with (orthGraph x).Adj v y, price (Fend x A v y) (Fend x B y v) =
      price (XX (near (τ p.y))) (XX (near (ang x v p.u))) + price (XX (near (τ p.z))) (XX (near (ang x v p.w))) := by
    have single : ∀ {B y}, B ∈ partners x T A v → y ∈ B → (orthGraph x).Adj v y → (B.filter fun y => (orthGraph x).Adj v y) = {y} :=
      fun hB h e => by
        ext z
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun k => only hB h k.1 e k.2, fun k => k ▸ ⟨h, e⟩⟩
    rw [eP, Finset.sum_pair BC, single pB hp.yB oy, single pC hp.zC oz, Finset.sum_singleton, Finset.sum_singleton,
      L.Fend_mark hx (hT A hA) py, L.Fend_mark hx (hT A hA) pz, XX_near (τ p.y), XX_near (τ p.z), cs, cs,
      Fend_eq hx.ne_zero (hT _ hBT) hp.yB hp.uB hp.uy (by rw [real_inner_comm]; exact oy.2),
      Fend_eq hx.ne_zero (hT _ hCT) hp.zC hp.wC hp.wz (by rw [real_inner_comm]; exact oz.2)]
  -- the value of `s`
  have dq : ¬(σ p.y ↔ σ p.z) := fun h => hs ((L.same_iff hx).2 ⟨_, py, _, pz, hp.ne, h⟩)
  have es : sT x p = |sin (τ p.y - τ p.z)| := by
    unfold ExceptionalTurn.sT
    rw [← nx_sq, L.sq_eq pz, sqrt_sq_eq_abs]
    have : |⟪nx x p.y, at' (nx x b) (nx x c) (an τ σ p.z)⟫_ℝ| = |cos (an τ σ p.y - an τ σ p.z)| := by
      rcases L.pt _ py with h | h <;> rw [h]
      · rw [inner_atat L.fr]
      · rw [inner_neg_left, abs_neg, inner_atat L.fr]
    rw [this]
    unfold an
    by_cases h : σ p.y <;> by_cases k : σ p.z
    · exact absurd (iff_of_true h k) dq
    · rw [ite_eq_left h, ite_eq_right k, show π / 2 + τ p.y - τ p.z = τ p.y - τ p.z + π / 2 by ring, cos_add_pi_div_two, abs_neg]
    · rw [ite_eq_right h, ite_eq_left k, show τ p.y - (π / 2 + τ p.z) = τ p.y - τ p.z - π / 2 by ring, cos_sub_pi_div_two]
    · exact absurd (iff_of_false h k) dq
  have ny := near_mem ry.1 ry.2
  have nz := near_mem rz.1 rz.2
  have F := N (near (τ p.y)) (near (τ p.z)) (near (ang x v p.u)) (near (ang x v p.w)) (sT x p) ny.1 ny.2 nz.1 nz.2 b1 (an1 _) b2 (an1 _)
    (by rw [es]; exact two_values ry.1 ry.2 rz.1 rz.2) sp
  unfold PP at F
  rw [Q1_near, Q1_near, ← tt, ← tu] at F
  unfold ExceptionalTurn.score
  rw [P, hm]
  push_cast
  linarith

/-- **All seven bounds** at one occurrence. -/
theorem localAt (N : TurnLocal) (hA : A ∈ T) : LocalAt x T A v := by
  have hπ := pi_pos
  have hv : v ∈ A := by rw [L.eA]; simp
  have S := L.score_bd hx hT hA hv
  have m1 := L.marks_list (Finset.filter_subset (fun y => ¬σ y) (marks x T A v))
  have m2 := L.marks_list (Finset.filter_subset (fun y => σ y) (marks x T A v))
  have B1 := QQ_bd _ (q1 x T A v τ σ) m1 rfl
  have B2 := QQ_bd _ (q2 x T A v τ σ) m2 rfl
  obtain ⟨l1, l2⟩ := L.len hx
  have l : (q1 x T A v τ σ).length + (q2 x T A v τ σ).length = (marks x T A v).card := by
    rw [l1, l2, add_comm, Finset.card_filter_add_card_filter_not]
  have apart : (marks x T A v).card = 2 → ¬SameQ x T A v → (q1 x T A v τ σ).length = 1 ∧ (q2 x T A v τ σ).length = 1 := fun h2 hs => by
    obtain ⟨y, z, -, -, -, -, a, b⟩ := L.split_two hx h2 hs
    rw [a, b]; exact ⟨rfl, rfl⟩
  constructor
  · intro h
    rw [h] at S l
    obtain ⟨a, b⟩ | ⟨a, b⟩ : ((q1 x T A v τ σ).length = 1 ∧ (q2 x T A v τ σ).length = 0) ∨
      ((q1 x T A v τ σ).length = 0 ∧ (q2 x T A v τ σ).length = 1) := by omega
    all_goals rw [a] at B1; rw [b] at B2; simp only [bd] at B1 B2; push_cast at S; linarith
  · intro h hs
    rw [h] at S l
    obtain ⟨y, hy, z, hz, ne, e⟩ := (L.same_iff hx).1 hs
    have two : (q1 x T A v τ σ).length ≠ 1 := fun h1 => by
      have h2 : (q2 x T A v τ σ).length = 1 := by omega
      rw [l1] at h1; rw [l2] at h2
      obtain ⟨y', h1⟩ := Finset.card_eq_one.1 h1
      obtain ⟨z', h2⟩ := Finset.card_eq_one.1 h2
      by_cases s : σ y
      · have a : y ∈ (marks x T A v).filter fun y => σ y := Finset.mem_filter.2 ⟨hy, s⟩
        have b : z ∈ (marks x T A v).filter fun y => σ y := Finset.mem_filter.2 ⟨hz, e.1 s⟩
        rw [h2, Finset.mem_singleton] at a b
        exact ne (a.trans b.symm)
      · have a : y ∈ (marks x T A v).filter fun y => ¬σ y := Finset.mem_filter.2 ⟨hy, s⟩
        have b : z ∈ (marks x T A v).filter fun y => ¬σ y := Finset.mem_filter.2 ⟨hz, fun h => s (e.2 h)⟩
        rw [h1, Finset.mem_singleton] at a b
        exact ne (a.trans b.symm)
    obtain ⟨a, b⟩ | ⟨a, b⟩ : ((q1 x T A v τ σ).length = 2 ∧ (q2 x T A v τ σ).length = 0) ∨
      ((q1 x T A v τ σ).length = 0 ∧ (q2 x T A v τ σ).length = 2) := by omega
    all_goals rw [a] at B1; rw [b] at B2; simp only [bd] at B1 B2; push_cast at S B1 B2; linarith
  · intro h2 hs h3
    obtain ⟨y, z, yz, eM, -, -, a, b⟩ := L.split_two hx h2 hs
    have S' := L.score_le hx hT hA hv
    have m := Loc.mult_sum hx hT hA hv
    have hy : y ∈ marks x T A v := by rw [eM]; simp
    have hz : z ∈ marks x T A v := by rw [eM]; simp
    have p1 := Loc.mult_pos hy
    have p2 := Loc.mult_pos hz
    rw [a, b, QQ_one, QQ_one, eM, Finset.sum_pair yz] at S'
    rw [eM, Finset.sum_pair yz] at m
    have ry := L.ran y hy
    have rz := L.ran z hz
    have o1 := fourRows.one _ ry.1 ry.2
    have o2 := fourRows.one _ rz.1 rz.2
    have d1 := fourRows.dup _ ry.1 ry.2
    have d2 := fourRows.dup _ rz.1 rz.2
    have m' : (mult x T A v y : ℝ) + mult x T A v z = (partners x T A v).card := by exact_mod_cast m
    have e1 := dup_step (τ y)
    have e2 := dup_step (τ z)
    have p1' : (1:ℝ) ≤ mult x T A v y := by exact_mod_cast p1
    have p2' : (1:ℝ) ≤ mult x T A v z := by exact_mod_cast p2
    obtain h | h : 2 ≤ mult x T A v y ∨ 2 ≤ mult x T A v z := by omega
    · have h' : (2:ℝ) ≤ mult x T A v y := by exact_mod_cast h
      have k1 := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 h')
      have k2 := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 p2')
      linarith
    · have h' : (2:ℝ) ≤ mult x T A v z := by exact_mod_cast h
      have k1 := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 p1')
      have k2 := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 h')
      linarith
  · intro h2 hs hm
    obtain ⟨a, b⟩ := apart h2 hs
    rw [h2, hm] at S; rw [a] at B1; rw [b] at B2
    simp only [bd] at B1 B2; linarith
  · intro h2 hs hm p hp pm py pz pB pC
    exact turn_le hx hT L N hA h2 hs hm hp pm py pz pB pC
  · rintro hs ⟨hm, h2, y₀, hy₀, z₀, hz₀, ne, o⟩ w hw
    obtain ⟨y, z, yz, eM, sy, sz, a, b⟩ := L.split_two hx h2 hs
    have hy : y ∈ marks x T A v := by rw [eM]; simp
    have hz : z ∈ marks x T A v := by rw [eM]; simp
    have ry := L.ran y hy
    have rz := L.ran z hz
    have o' : ⟪x y, x z⟫_ℝ = 0 := by
      rw [eM] at hy₀ hz₀
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy₀ hz₀
      rcases hy₀ with rfl | rfl <;> rcases hz₀ with rfl | rfl
      · exact absurd rfl ne
      · exact o
      · rw [real_inner_comm]; exact o
      · exact absurd rfl ne
    have c0 : cos (an τ σ y - an τ σ z) = 0 := by
      have := nx_zero o'
      rcases L.pt y hy with h | h <;> rcases L.pt z hz with k | k <;> rw [h, k] at this <;>
        simpa only [inner_neg_left, inner_neg_right, neg_neg, neg_eq_zero, inner_atat L.fr] using this
    unfold an at c0
    rw [ite_eq_right sy, ite_eq_left sz, show τ y - (π / 2 + τ z) = τ y - τ z - π / 2 by ring, cos_sub_pi_div_two] at c0
    have e : τ y = τ z := by
      have := (sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 c0; linarith
    have ew : τ w = τ y := by
      rw [eM] at hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rfl
      · exact e.symm
    rw [L.Fend_mark hx (hT A hA) hw, ew]
    rw [a, b, QQ_one, QQ_one, h2, hm, ← e] at S
    have := fourRows.perp _ ry.1 ry.2
    linarith
  · intro h3
    have lr : ((q1 x T A v τ σ).length : ℝ) + (q2 x T A v τ σ).length = (marks x T A v).card := by exact_mod_cast l
    rw [← l] at h3
    rw [← lr] at S ⊢
    generalize (q1 x T A v τ σ).length = k at *
    generalize (q2 x T A v τ σ).length = n at *
    match k, n, h3 with
    | 0, n + 3, _ => simp only [bd] at B1 B2; push_cast at *; linarith
    | 1, n + 2, _ => simp only [bd] at B1 B2; push_cast at *; linarith
    | k + 3, 0, _ => simp only [bd] at B1 B2; push_cast at *; linarith
    | k + 2, 1, _ => simp only [bd] at B1 B2; push_cast at *; linarith
    | k + 2, n + 2, _ => simp only [bd] at B1 B2; push_cast at *; linarith
end

/-- **`LocalScores` from the numbers.** -/
theorem localFromNumbers : LocalFromNumbers := by
  intro N V x T hx hT A hA v hv
  obtain ⟨b, c, τ, σ, L⟩ := exists_loc hx hT hA hv
  exact localAt hx hT L N hA

end ThirtySixContacts
