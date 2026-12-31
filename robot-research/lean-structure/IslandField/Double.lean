import IslandField.Single

/-! # The frame of the missed base with positive signs, a selected interior ray, and the second case of section 1 -/

open scoped InnerProductSpace
open TriangleRules CosineField LinearRelations OneFailure

namespace IslandField

variable {V : Type} {x : V → E} {S : Set V} {L : Subfield ℝ} {F : Fin 3 → V}

/-! ### A frame in which every blocker has positive coordinates -/

/-- The frame of the missed base with suitable signs: `e i` on the axis `F i`; a selected ray at a right angle to `F i` has coordinate 0 there and **positive
coordinates at the two other axes**. -/
structure Signed (x : V → E) (S : Set V) (F : Fin 3 → V) (y : V → E) (e : Fin 3 → E) : Prop where
  axis : ∀ i, ∃ r : ℝ, r ≠ 0 ∧ e i = r • x (F i)
  norm : ∀ i, ⟪e i, e i⟫_ℝ = 1
  orth : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℝ = 0
  zero : ∀ v i, (orthGraph x).Adj (F i) v → ⟪e i, y v⟫_ℝ = 0
  pos : ∀ v ∈ S, ∀ i, (orthGraph x).Adj (F i) v → ∀ j, j ≠ i → 0 < ⟪e j, y v⟫_ℝ

theorem Signed.expand {y : V → E} {e : Fin 3 → E} (h : Signed x S F y e) (p q : E) : ⟪p, q⟫_ℝ = ⟪e 0, p⟫_ℝ * ⟪e 0, q⟫_ℝ + ⟪e 1, p⟫_ℝ * ⟪e 1, q⟫_ℝ + ⟪e 2, p⟫_ℝ * ⟪e 2, q⟫_ℝ := by
  have n : ∀ i, e i ≠ 0 := fun i c => by have := h.norm i; rw [c, inner_zero_left] at this; norm_num at this
  have := parseval (n 0) (n 1) (n 2) (h.orth 0 1 (by decide)) (h.orth 0 2 (by decide)) (h.orth 1 2 (by decide)) p q
  rw [h.norm, h.norm, h.norm, div_one, div_one, div_one, real_inner_comm (e 0) p, real_inner_comm (e 1) p, real_inner_comm (e 2) p] at this
  exact this

theorem three : ∀ {i j k : Fin 3}, i ≠ j → j ≠ k → i ≠ k → ∀ l, l ∈ ({i, j, k} : Finset (Fin 3)) := by decide
theorem other : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ j ∧ k ≠ i := by decide
theorem next_ne : ∀ j : Fin 3, j ≠ j + 1 := by decide

section
variable (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F)
include hx h

theorem exists_signed {y : V → E} (hy : ∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v) (hz : ∀ v ∉ S, y v = 0)
    (hp : ∀ v ∈ S, ∀ w ∈ S, 0 < ⟪y v, y w⟫_ℝ) : ∃ e, Signed x S F y e := by
  have sq := square_of_ks hx
  have n0 : ∀ i, 0 < ‖x (F i)‖ := fun i => norm_pos_iff.2 (hx.ne_zero _)
  let g : Fin 3 → E := fun i => ‖x (F i)‖⁻¹ • x (F i)
  have gg : ∀ i, ⟪g i, g i⟫_ℝ = 1 := fun i => by
    have := (n0 i).ne'
    show ⟪‖x (F i)‖⁻¹ • x (F i), ‖x (F i)‖⁻¹ • x (F i)⟫_ℝ = 1
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have go : ∀ i j, i ≠ j → ⟪g i, g j⟫_ℝ = 0 := fun i j hij => by simp only [g, real_inner_smul_left, real_inner_smul_right, (h.base i j hij).2, mul_zero]
  have g0 : ∀ i, g i ≠ 0 := fun i c => by have := gg i; rw [c, inner_zero_left] at this; norm_num at this
  have par : ∀ p q : E, ⟪p, q⟫_ℝ = ∑ i, ⟪g i, p⟫_ℝ * ⟪g i, q⟫_ℝ := fun p q => by
    have := parseval (g0 0) (g0 1) (g0 2) (go 0 1 (by decide)) (go 0 2 (by decide)) (go 1 2 (by decide)) p q
    rw [gg, gg, gg, div_one, div_one, div_one, real_inner_comm (g 0) p, real_inner_comm (g 1) p, real_inner_comm (g 2) p] at this
    rw [this, Fin.sum_univ_three]
  have zero : ∀ v i, (orthGraph x).Adj (F i) v → ⟪g i, y v⟫_ℝ = 0 := fun v i a => by
    by_cases hv : v ∈ S
    · obtain ⟨-, r, -, e⟩ := hy v hv
      simp only [g, e, real_inner_smul_left, real_inner_smul_right, a.2, mul_zero]
    · rw [hz v hv, inner_zero_right]
  have nz : ∀ v ∈ S, ∀ i, (orthGraph x).Adj (F i) v → ∀ j, j ≠ i → ⟪g j, y v⟫_ℝ ≠ 0 := fun v hv i a j hij o => by
    obtain ⟨-, r, hr, e⟩ := hy v hv
    simp only [g, e, real_inner_smul_left, real_inner_smul_right, mul_eq_zero, inv_eq_zero, (n0 j).ne', hr, false_or] at o
    exact blocker_one sq h hv hij.symm a ⟨fun c => h.out j (c ▸ hv), o⟩
  -- a blocker of `F i` and one of `F k` have the same sign at the third axis
  have same : ∀ v ∈ S, ∀ w ∈ S, ∀ i j k : Fin 3, i ≠ j → j ≠ k → i ≠ k → (orthGraph x).Adj (F i) v → (orthGraph x).Adj (F k) w →
      0 < ⟪g j, y v⟫_ℝ * ⟪g j, y w⟫_ℝ := fun v hv w hw i j k hij hjk hik a b => by
    have := hp v hv w hw
    rw [par, ← Finset.sum_subset (Finset.subset_univ {i, j, k}) (fun l _ hl => absurd (three hij hjk hik l) hl), Finset.sum_insert (by simp [hij, hik]),
      Finset.sum_insert (by simp [hjk]), Finset.sum_singleton, zero v i a, zero w k b, zero_mul, mul_zero, zero_add, add_zero] at this
    exact this
  choose u hu using blockers_nonempty sq h (noColouring_of_ks hx)
  let σ : Fin 3 → ℝ := fun j => SignType.sign ⟪g j, y (u (j + 1))⟫_ℝ
  have σ0 : ∀ j, ⟪g j, y (u (j + 1))⟫_ℝ ≠ 0 := fun j => nz _ (hu (j + 1)).1 (j + 1) (hu (j + 1)).2 j (next_ne j)
  have σσ : ∀ j, σ j * σ j = 1 := fun j => by
    simp only [σ]
    rcases (σ0 j).lt_or_gt with c | c
    · rw [sign_neg c]; simp
    · rw [sign_pos c]; simp
  have σp : ∀ j, 0 < σ j * ⟪g j, y (u (j + 1))⟫_ℝ := fun j => by
    simp only [σ]
    rcases (σ0 j).lt_or_gt with c | c
    · rw [sign_neg c]; simp; exact c
    · rw [sign_pos c]; simp; exact c
  have key : ∀ v ∈ S, ∀ i, (orthGraph x).Adj (F i) v → ∀ j, j ≠ i → 0 < σ j * ⟪g j, y v⟫_ℝ := fun v hv i a j hij => by
    have : 0 < ⟪g j, y v⟫_ℝ * ⟪g j, y (u (j + 1))⟫_ℝ := by
      by_cases c : i = j + 1
      · -- both block the same axis: compare with the third one
        obtain ⟨k, hk, hk'⟩ : ∃ k : Fin 3, k ≠ j ∧ k ≠ i := other i j
        have h1 := same v hv _ (hu k).1 i j k hij.symm hk.symm hk'.symm a (hu k).2
        have h2 := same _ (hu (j + 1)).1 _ (hu k).1 (j + 1) j k (c ▸ hij.symm) hk.symm (c ▸ hk'.symm) (hu (j + 1)).2 (hu k).2
        have h3 : (0 : ℝ) < ⟪g j, y (u k)⟫_ℝ ^ 2 := by have := (mul_ne_zero_iff.1 h1.ne').2; positivity
        exact pos_of_mul_pos_left (a := ⟪g j, y v⟫_ℝ * ⟪g j, y (u (j + 1))⟫_ℝ) (b := ⟪g j, y (u k)⟫_ℝ ^ 2) (by nlinarith [mul_pos h1 h2]) h3.le
      · exact same v hv _ (hu (j + 1)).1 i j (j + 1) hij.symm (next_ne j) c a (hu (j + 1)).2
    have h4 := σp j
    have h5 : (0 : ℝ) < ⟪g j, y (u (j + 1))⟫_ℝ ^ 2 := by have := σ0 j; positivity
    exact pos_of_mul_pos_left (a := σ j * ⟪g j, y v⟫_ℝ) (b := ⟪g j, y (u (j + 1))⟫_ℝ ^ 2) (by nlinarith [mul_pos this h4]) h5.le
  have σn : ∀ j, σ j ≠ 0 := fun j c => by have := σσ j; rw [c] at this; norm_num at this
  refine ⟨fun i => σ i • g i, ⟨fun i => ⟨σ i * ‖x (F i)‖⁻¹, mul_ne_zero (σn i) (inv_ne_zero (n0 i).ne'), smul_smul _ _ _⟩, fun i => ?_, fun i j hij => ?_, fun v i a => ?_, fun v hv i a j hij => ?_⟩⟩
  · rw [real_inner_smul_left, real_inner_smul_right, gg, mul_one, σσ]
  · rw [real_inner_smul_left, real_inner_smul_right, go i j hij, mul_zero, mul_zero]
  · rw [real_inner_smul_left, zero v i a, mul_zero]
  · rw [real_inner_smul_left]; exact key v hv i a j hij

end

/-! ### A selected interior ray -/

/-- The rays selected for the contradiction: the axis 0 and, up to reversal, all with coordinates `> 0`, `≤ 0`, `≥ 0`. -/
def Chosen (p : ℝ × ℝ × ℝ) : Prop := p.1 ≠ 0 ∧ p.1 * p.2.1 ≤ 0 ∧ 0 ≤ p.1 * p.2.2

theorem Chosen.not_orth {p q : ℝ × ℝ × ℝ} (hp : Chosen p) (hq : Chosen q) : p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2 ≠ 0 := fun e => by
  obtain ⟨p0, p1, p2⟩ := hp
  obtain ⟨q0, q1, q2⟩ := hq
  have h1 : 0 ≤ (p.1 * p.2.1) * (q.1 * q.2.1) := mul_nonneg_of_nonpos_of_nonpos p1 q1
  have h2 : 0 ≤ (p.1 * p.2.2) * (q.1 * q.2.2) := mul_nonneg p2 q2
  have h3 : 0 < (p.1 * q.1) ^ 2 := by have := mul_ne_zero p0 q0; positivity
  have : (p.1 * q.1) * (p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2) = (p.1 * q.1) ^ 2 + (p.1 * p.2.1) * (q.1 * q.2.1) + (p.1 * p.2.2) * (q.1 * q.2.2) := by ring
  rw [e, mul_zero] at this
  linarith

/-- A base with a ray in one of the three planes, both other coordinates positive, has a chosen ray. -/
theorem chosen_of_plane {s q r : ℝ × ℝ × ℝ} (hs : (s.1 = 0 ∧ 0 < s.2.1 ∧ 0 < s.2.2) ∨ (0 < s.1 ∧ s.2.1 = 0 ∧ 0 < s.2.2) ∨ (0 < s.1 ∧ 0 < s.2.1 ∧ s.2.2 = 0))
    (q0 : q ≠ 0) (r0 : r ≠ 0) (sq : s.1 * q.1 + s.2.1 * q.2.1 + s.2.2 * q.2.2 = 0) (sr : s.1 * r.1 + s.2.1 * r.2.1 + s.2.2 * r.2.2 = 0)
    (qr : q.1 * r.1 + q.2.1 * r.2.1 + q.2.2 * r.2.2 = 0) : Chosen s ∨ Chosen q ∨ Chosen r := by
  obtain ⟨s0, s1, s2⟩ := s
  obtain ⟨a, b, c⟩ := q
  obtain ⟨a', b', c'⟩ := r
  simp only [ne_eq, Prod.mk_eq_zero, not_and] at q0 r0
  simp only at hs sq sr qr
  unfold Chosen
  simp only
  rcases hs with ⟨rfl, h1, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨h1, h2, rfl⟩
  · -- `s = (0, +, +)`
    right
    have e : c = -(b * s1 / s2) := by field_simp; linarith
    have e' : c' = -(b' * s1 / s2) := by field_simp; linarith
    have k : 0 < s1 / s2 := by positivity
    have f : ∀ a b : ℝ, a * -(b * s1 / s2) = -(a * b) * (s1 / s2) := fun a b => by ring
    by_cases a0 : a = 0
    · -- then `r` is the axis
      right
      subst a0
      have b0 : b ≠ 0 := fun h => by subst h; exact q0 rfl rfl (by rw [e]; simp)
      have : b * b' * (1 + (s1 / s2) ^ 2) = 0 := by rw [e, e'] at qr; linear_combination qr
      have b0' : b' = 0 := by
        rcases mul_eq_zero.1 this with h | h
        · exact (mul_eq_zero.1 h).resolve_left b0
        · exact absurd h (by positivity)
      subst b0'
      have : c' = 0 := by rw [e']; simp
      subst this
      exact ⟨fun h => r0 h rfl rfl, by simp, by simp⟩
    · by_cases a0' : a' = 0
      · left
        subst a0'
        have b0' : b' ≠ 0 := fun h => by subst h; exact r0 rfl rfl (by rw [e']; simp)
        have : b * b' * (1 + (s1 / s2) ^ 2) = 0 := by rw [e, e'] at qr; linear_combination qr
        have b0 : b = 0 := by
          rcases mul_eq_zero.1 this with h | h
          · exact (mul_eq_zero.1 h).resolve_right b0'
          · exact absurd h (by positivity)
        subst b0
        have : c = 0 := by rw [e]; simp
        subst this
        exact ⟨a0, by simp, by simp⟩
      · have : (a * b) * (a' * b') = -((b * b') ^ 2 * (1 + (s1 / s2) ^ 2)) := by rw [e, e'] at qr; linear_combination (b * b') * qr
        have le : (a * b) * (a' * b') ≤ 0 := by rw [this]; have : (0 : ℝ) ≤ (b * b') ^ 2 * (1 + (s1 / s2) ^ 2) := by positivity
                                                linarith
        by_cases n : a * b ≤ 0
        · exact Or.inl ⟨a0, n, by rw [e, f]; exact mul_nonneg (by linarith) k.le⟩
        · have n' : a' * b' ≤ 0 := by by_contra n'; exact absurd le (not_le.2 (mul_pos (not_le.1 n) (not_le.1 n')))
          exact Or.inr ⟨a0', n', by rw [e', f]; exact mul_nonneg (by linarith) k.le⟩
  · exact Or.inl ⟨h1.ne', by simp, by positivity⟩
  · -- `s = (+, +, 0)`
    right
    have e : b = -(a * s0 / s1) := by field_simp; linarith
    have e' : b' = -(a' * s0 / s1) := by field_simp; linarith
    have k : 0 < s0 / s1 := by positivity
    have f : ∀ a : ℝ, a * -(a * s0 / s1) ≤ 0 := fun a => by
      rw [show a * -(a * s0 / s1) = -(a ^ 2 * (s0 / s1)) by ring]; have : 0 ≤ a ^ 2 * (s0 / s1) := by positivity
      linarith
    have m : c * c' = -(a * a' * (1 + (s0 / s1) ^ 2)) := by rw [e, e'] at qr; linear_combination qr
    by_cases a0 : a = 0
    · right
      subst a0
      have b0 : b = 0 := by rw [e]; simp
      have c0 : c ≠ 0 := q0 rfl b0
      have c0' : c' = 0 := by rw [zero_mul, zero_mul, neg_zero] at m; exact (mul_eq_zero.1 m).resolve_left c0
      subst c0'
      refine ⟨fun h => ?_, by rw [e']; exact f a', by simp⟩
      subst h; exact r0 rfl (by rw [e']; simp) rfl
    · by_cases a0' : a' = 0
      · left
        subst a0'
        have b0' : b' = 0 := by rw [e']; simp
        have c0' : c' ≠ 0 := r0 rfl b0'
        have c0 : c = 0 := by rw [mul_zero, zero_mul, neg_zero] at m; exact (mul_eq_zero.1 m).resolve_right c0'
        subst c0
        exact ⟨a0, by rw [e]; exact f a, by simp⟩
      · have le : (a * c) * (a' * c') ≤ 0 := by
          rw [show (a * c) * (a' * c') = -((a * a') ^ 2 * (1 + (s0 / s1) ^ 2)) by linear_combination (a * a') * m]
          have : (0 : ℝ) ≤ (a * a') ^ 2 * (1 + (s0 / s1) ^ 2) := by positivity
          linarith
        by_cases n : 0 ≤ a * c
        · exact Or.inl ⟨a0, by rw [e]; exact f a, n⟩
        · refine Or.inr ⟨a0', by rw [e']; exact f a', ?_⟩
          by_contra n'
          exact absurd le (not_le.2 (mul_pos_of_neg_of_neg (not_le.1 n) (not_le.1 n')))

/-- **Some selected ray is interior** (any order, no criticality; one blocker per axis is enough): otherwise there is a colouring. -/
theorem exists_interior (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F) {y : V → E} (hy : ∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v)
    {e : Fin 3 → E} (he : Signed x S F y e) : ∃ t ∈ S, ∀ i, ⟪e i, y t⟫_ℝ ≠ 0 := by
  by_contra hcon
  push Not at hcon
  let X : V → ℝ × ℝ × ℝ := fun v => (⟪e 0, x v⟫_ℝ, ⟪e 1, x v⟫_ℝ, ⟪e 2, x v⟫_ℝ)
  have ip : ∀ v w, ⟪x v, x w⟫_ℝ = (X v).1 * (X w).1 + (X v).2.1 * (X w).2.1 + (X v).2.2 * (X w).2.2 := fun v w => he.expand _ _
  have X0 : ∀ v, X v ≠ 0 := fun v c => by
    have := ip v v
    rw [c] at this; simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at this
    exact hx.ne_zero v (inner_self_eq_zero.1 this)
  -- a selected ray has a positive multiple pattern in one of the planes
  have plane : ∀ s ∈ S, ∃ r : ℝ, r ≠ 0 ∧ ((r * (X s).1 = 0 ∧ 0 < r * (X s).2.1 ∧ 0 < r * (X s).2.2) ∨ (0 < r * (X s).1 ∧ r * (X s).2.1 = 0 ∧ 0 < r * (X s).2.2) ∨
      (0 < r * (X s).1 ∧ 0 < r * (X s).2.1 ∧ r * (X s).2.2 = 0)) := fun s hs => by
    obtain ⟨i, hi⟩ := hcon s hs
    obtain ⟨-, r, hr, ey⟩ := hy s hs
    have a : (orthGraph x).Adj (F i) s := by
      refine ⟨fun c => h.out i (c ▸ hs), ?_⟩
      obtain ⟨c, hc, ec⟩ := he.axis i
      rw [ec, ey, real_inner_smul_left, real_inner_smul_right] at hi
      simpa [hc, hr] using hi
    have z := he.zero s i a
    have p := he.pos s hs i a
    have cv : ∀ j, ⟪e j, y s⟫_ℝ = r * ⟪e j, x s⟫_ℝ := fun j => by rw [ey, real_inner_smul_right]
    refine ⟨r, hr, ?_⟩
    simp only [cv] at z p
    fin_cases i
    · exact Or.inl ⟨z, p 1 (by decide), p 2 (by decide)⟩
    · exact Or.inr (Or.inl ⟨p 0 (by decide), z, p 2 (by decide)⟩)
    · exact Or.inr (Or.inr ⟨p 0 (by decide), p 1 (by decide), z⟩)
  obtain ⟨a, b, d, hb, h1, h2, h3⟩ := noColouring_of_ks hx {v | Chosen (X v)} fun v hv w hw o => hv.not_orth hw (by rw [← ip]; exact o.2)
  have hit : ∀ s q r, Base (orthGraph x) s q r → ¬Chosen (X s) → ¬Chosen (X q) → ¬Chosen (X r) → s ∉ S := fun s q r hb n1 n2 n3 hs => by
    obtain ⟨c, hc, hp⟩ := plane s hs
    have k := chosen_of_plane (s := (c * (X s).1, c * (X s).2.1, c * (X s).2.2)) hp (X0 q) (X0 r)
      (by have := hb.1.2; rw [ip] at this; linear_combination c * this) (by have := hb.2.1.2; rw [ip] at this; linear_combination c * this)
      (by have := hb.2.2.2; rwa [ip] at this)
    rcases k with ⟨k1, k2, k3⟩ | k | k
    · have c2 : 0 < c ^ 2 := by positivity
      refine n1 ⟨(mul_ne_zero_iff.1 k1).2, ?_, ?_⟩
      · by_contra n; rw [not_le] at n; simp only at k2; nlinarith [mul_pos c2 n]
      · by_contra n; rw [not_le] at n; simp only at k3; nlinarith [mul_pos c2 (neg_pos.2 n)]
    · exact n2 k
    · exact n3 k
  have ax : Chosen (X (F 0)) := by
    have o : ∀ j, j ≠ 0 → ⟪e j, x (F 0)⟫_ℝ = 0 := fun j hj => by
      obtain ⟨c, -, ec⟩ := he.axis j
      rw [ec, real_inner_smul_left, (h.base j 0 hj).2, mul_zero]
    have o1 : (X (F 0)).2.1 = 0 := o 1 (by decide)
    have o2 : (X (F 0)).2.2 = 0 := o 2 (by decide)
    refine ⟨fun c => X0 (F 0) (Prod.ext c (Prod.ext o1 o2)), by rw [o1]; simp, by rw [o2]; simp⟩
  rcases h.met a b d hb with m | m | m | m
  · exact hit a b d hb h1 h2 h3 m
  · exact hit b a d hb.rot h2 h1 h3 m
  · exact hit d a b hb.swap.rot h3 h1 h2 m
  · rcases m 0 with c | c | c
    exacts [h1 (c ▸ ax), h2 (c ▸ ax), h3 (c ▸ ax)]

/-! ### The second case -/

/-- **The second case.**  Two different blockers of `F 0`, two of `F 1`, at least one of `F 2`: the rays of `S` are known over any field that contains their squared cosines.
(The text assumes two of each.) -/
theorem known_of_double {y : V → E} (hy : ∀ v ∈ S, ⟪y v, y v⟫_ℝ = 1 ∧ ∃ r : ℝ, r ≠ 0 ∧ y v = r • x v) (hx : IsKS x) (h : IsOneFailure (orthGraph x) S F)
    (hL : ∀ v ∈ S, ∀ w ∈ S, ⟪y v, y w⟫_ℝ ^ 2 ∈ L) {e : Fin 3 → E} (he : Signed x S F y e) {u u' v v' w : V} (hu : u ∈ blockers (orthGraph x) S (F 0))
    (hu' : u' ∈ blockers (orthGraph x) S (F 0)) (hv : v ∈ blockers (orthGraph x) S (F 1)) (hv' : v' ∈ blockers (orthGraph x) S (F 1))
    (hw : w ∈ blockers (orthGraph x) S (F 2)) (nu : u ≠ u') (nv : v ≠ v') : Known L x S := by
  let c : V → Fin 3 → ℝ := fun t i => ⟪e i, y t⟫_ℝ
  have ip : ∀ t t', ⟪y t, y t'⟫_ℝ = c t 0 * c t' 0 + c t 1 * c t' 1 + c t 2 * c t' 2 := fun t t' => he.expand _ _
  have n : ∀ t ∈ S, c t 0 ^ 2 + c t 1 ^ 2 + c t 2 ^ 2 = 1 := fun t ht => by have := (hy t ht).1; rw [ip] at this; linarith
  -- the coordinates of the blockers
  have b0 : ∀ {t}, t ∈ blockers (orthGraph x) S (F 0) → c t 0 = 0 ∧ 0 < c t 1 ∧ 0 < c t 2 := fun {t} ht => ⟨he.zero t 0 ht.2, he.pos t ht.1 0 ht.2 1 (by decide), he.pos t ht.1 0 ht.2 2 (by decide)⟩
  have b1 : ∀ {t}, t ∈ blockers (orthGraph x) S (F 1) → 0 < c t 0 ∧ c t 1 = 0 ∧ 0 < c t 2 := fun {t} ht => ⟨he.pos t ht.1 1 ht.2 0 (by decide), he.zero t 1 ht.2, he.pos t ht.1 1 ht.2 2 (by decide)⟩
  have b2 : ∀ {t}, t ∈ blockers (orthGraph x) S (F 2) → 0 < c t 0 ∧ 0 < c t 1 ∧ c t 2 = 0 := fun {t} ht => ⟨he.pos t ht.1 2 ht.2 0 (by decide), he.pos t ht.1 2 ht.2 1 (by decide), he.zero t 2 ht.2⟩
  -- equal coordinates: equal rays
  have same : ∀ {s t}, s ∈ S → t ∈ S → (∀ i, c s i = c t i) → s = t := fun {s t} hs ht hc => by
    by_contra ne
    have : ⟪y s - y t, y s - y t⟫_ℝ = 0 := by
      rw [he.expand]; simp only [inner_sub_right]
      have := hc 0; have := hc 1; have := hc 2
      simp only [c] at *; simp [*]
    have e1 := sub_eq_zero.1 (inner_self_eq_zero.1 this)
    obtain ⟨-, r, hr, e2⟩ := hy s hs
    obtain ⟨-, r', hr', e3⟩ := hy t ht
    exact hx.not_parallel s t ne (r'⁻¹ * r) (by rw [mul_smul, ← e2, e1, e3, smul_smul, inv_mul_cancel₀ hr', one_smul])
  have one : ∀ {a b a' b' : ℝ}, 0 < a → 0 < b → 0 < a' → 0 < b' → a ^ 2 + b ^ 2 = 1 → a' ^ 2 + b' ^ 2 = 1 → b ^ 2 = b' ^ 2 → a = a' ∧ b = b' := fun ha hb ha' hb' h1 h2 h3 =>
    ⟨(pow_left_inj₀ ha.le ha'.le two_ne_zero).1 (by linarith), (pow_left_inj₀ hb.le hb'.le two_ne_zero).1 h3⟩
  -- `U = u₂²` for the blockers of `F 0`
  have UV : ∀ {s t}, s ∈ blockers (orthGraph x) S (F 0) → t ∈ blockers (orthGraph x) S (F 1) → c s 2 ^ 2 * c t 2 ^ 2 ∈ L := fun {s t} hs ht => by
    have := hL s hs.1 t ht.1; rw [ip, (b0 hs).1, (b1 ht).2.1] at this
    rwa [show (0 * c t 0 + c s 1 * 0 + c s 2 * c t 2) ^ 2 = c s 2 ^ 2 * c t 2 ^ 2 by ring] at this
  have UW : ∀ {s}, s ∈ blockers (orthGraph x) S (F 0) → (1 - c s 2 ^ 2) * c w 1 ^ 2 ∈ L := fun {s} hs => by
    have := hL s hs.1 w hw.1; rw [ip, (b0 hs).1, (b2 hw).2.2] at this
    have n1 := n s hs.1; rw [(b0 hs).1] at n1
    rwa [show (0 * c w 0 + c s 1 * c w 1 + c s 2 * 0) ^ 2 = (1 - c s 2 ^ 2) * c w 1 ^ 2 by rw [show 1 - c s 2 ^ 2 = c s 1 ^ 2 by linarith]; ring] at this
  have n0 : ∀ {s}, s ∈ blockers (orthGraph x) S (F 0) → c s 1 ^ 2 + c s 2 ^ 2 = 1 := fun {s} hs => by have := n s hs.1; rw [(b0 hs).1] at this; linarith
  have n1 : ∀ {s}, s ∈ blockers (orthGraph x) S (F 1) → c s 0 ^ 2 + c s 2 ^ 2 = 1 := fun {s} hs => by have := n s hs.1; rw [(b1 hs).2.1] at this; linarith
  have neU : c u 2 ^ 2 ≠ c u' 2 ^ 2 := fun h => nu (by
    obtain ⟨e1, e2⟩ := one (b0 hu).2.1 (b0 hu).2.2 (b0 hu').2.1 (b0 hu').2.2 (n0 hu) (n0 hu') h
    refine same hu.1 hu'.1 fun i => ?_
    fin_cases i
    exacts [(b0 hu).1.trans (b0 hu').1.symm, e1, e2])
  have q0 : ∀ {s}, s ∈ blockers (orthGraph x) S (F 0) → 1 - c s 2 ^ 2 ≠ 0 := fun {s} hs => by
    rw [show 1 - c s 2 ^ 2 = c s 1 ^ 2 by linarith [n0 hs]]; have := (b0 hs).2.1; positivity
  have p2 : ∀ {r : ℝ}, 0 < r → r ^ 2 ≠ 0 := fun h => by positivity
  have hU' : c u' 2 ^ 2 ∈ L := solve_two (UV hu hv) (UV hu' hv) (UW hu) (UW hu') (p2 (b1 hv).2.2) (p2 (b2 hw).2.1) (p2 (b0 hu').2.2) (q0 hu') neU
  have hU : c u 2 ^ 2 ∈ L := solve_two (UV hu' hv) (UV hu hv) (UW hu') (UW hu) (p2 (b1 hv).2.2) (p2 (b2 hw).2.1) (p2 (b0 hu).2.2) (q0 hu) neU.symm
  have hV : ∀ {t}, t ∈ blockers (orthGraph x) S (F 1) → c t 2 ^ 2 ∈ L := fun {t} ht => by
    rw [← mul_div_cancel_left₀ (c t 2 ^ 2) (p2 (b0 hu).2.2)]; exact L.div_mem (UV hu ht) hU
  -- the slopes
  set a := c u 1 / c u 2 with ha
  set a' := c u' 1 / c u' 2 with ha'
  set b := c v 0 / c v 2 with hb
  set b' := c v' 0 / c v' 2 with hb'
  have a0 : 0 < a := div_pos (b0 hu).2.1 (b0 hu).2.2
  have a0' : 0 < a' := div_pos (b0 hu').2.1 (b0 hu').2.2
  have bb0 : 0 < b := div_pos (b1 hv).1 (b1 hv).2.2
  have bb0' : 0 < b' := div_pos (b1 hv').1 (b1 hv').2.2
  obtain ⟨aa, a2⟩ := slopes_mem (p := c u 1) (q := c u 2) (p' := c u' 1) (q' := c u' 2) hU hU' (n0 hu) (n0 hu')
    (by have := hL u hu.1 u' hu'.1; rw [ip, (b0 hu).1, zero_mul, zero_add] at this; exact this) (b0 hu).2.2.ne' (b0 hu').2.2.ne'
  obtain ⟨bb, bb2⟩ := slopes_mem (p := c v 0) (q := c v 2) (p' := c v' 0) (q' := c v' 2) (hV hv) (hV hv') (n1 hv) (n1 hv')
    (by have := hL v hv.1 v' hv'.1; rw [ip, (b1 hv).2.1, zero_mul, add_zero] at this; exact this) (b1 hv).2.2.ne' (b1 hv').2.2.ne'
  -- equal slopes: equal rays
  have slope : ∀ {p q p' q' : ℝ}, 0 < q → 0 < q' → p ^ 2 + q ^ 2 = 1 → p' ^ 2 + q' ^ 2 = 1 → p / q = p' / q' → q ^ 2 = q' ^ 2 := fun {p q p' q'} h1 h2 h3 h4 h5 => by
    rw [div_eq_div_iff h1.ne' h2.ne'] at h5
    have : p ^ 2 * q' ^ 2 = p' ^ 2 * q ^ 2 := by rw [← mul_pow, h5, mul_pow]
    nlinarith
  have na : a ≠ a' := fun h => neU (slope (b0 hu).2.2 (b0 hu').2.2 (n0 hu) (n0 hu') h)
  have nb : b ≠ b' := fun h => nv (by
    obtain ⟨e1, e2⟩ := one (b1 hv).1 (b1 hv).2.2 (b1 hv').1 (b1 hv').2.2 (n1 hv) (n1 hv') (slope (b1 hv).2.2 (b1 hv').2.2 (n1 hv) (n1 hv') h)
    refine same hv.1 hv'.1 fun i => ?_
    fin_cases i
    exacts [e1, (b1 hv).2.1.trans (b1 hv').2.1.symm, e2])
  -- overlaps of a ray with the blockers
  have oa : ∀ {s t}, s ∈ blockers (orthGraph x) S (F 0) → c s 2 ^ 2 ∈ L → t ∈ S → (c s 1 / c s 2 * c t 1 + c t 2) ^ 2 ∈ L := fun {s t} hs h2 ht => by
    have := hL s hs.1 t ht; rw [ip, (b0 hs).1] at this
    have z := (b0 hs).2.2.ne'
    rw [show (c s 1 / c s 2 * c t 1 + c t 2) ^ 2 = (0 * c t 0 + c s 1 * c t 1 + c s 2 * c t 2) ^ 2 / c s 2 ^ 2 by field_simp; ring]
    exact L.div_mem this h2
  have ob : ∀ {s t}, s ∈ blockers (orthGraph x) S (F 1) → t ∈ S → (c s 0 / c s 2 * c t 0 + c t 2) ^ 2 ∈ L := fun {s t} hs ht => by
    have := hL s hs.1 t ht; rw [ip, (b1 hs).2.1] at this
    have z := (b1 hs).2.2.ne'
    rw [show (c s 0 / c s 2 * c t 0 + c t 2) ^ 2 = (c s 0 * c t 0 + 0 * c t 1 + c s 2 * c t 2) ^ 2 / c s 2 ^ 2 by field_simp; ring]
    exact L.div_mem this (hV hs)
  have sqs : ∀ t ∈ S, c t 0 ^ 2 ∈ L ∧ c t 1 ^ 2 ∈ L ∧ c t 2 ^ 2 ∈ L := fun t ht =>
    squares_mem (k := a * a') (l := b * b') aa bb (mul_pos a0 a0') (mul_pos bb0 bb0') (diff_mem (oa hu hU ht) (oa hu' hU' ht) aa a2 a0.ne' na)
      (diff_mem (ob hv ht) (ob hv' ht) bb bb2 bb0.ne' nb) (n t ht)
  have ayz : ∀ t ∈ S, a * c t 1 * c t 2 ∈ L := fun t ht => by
    obtain ⟨-, h1, h2⟩ := sqs t ht
    rw [show a * c t 1 * c t 2 = ((a * c t 1 + c t 2) ^ 2 - a ^ 2 * c t 1 ^ 2 - c t 2 ^ 2) / 2 by ring]
    exact L.div_mem (L.sub_mem (L.sub_mem (oa hu hU ht) (L.mul_mem a2 h1)) h2) two_mem
  have bxz : ∀ t ∈ S, b * c t 0 * c t 2 ∈ L := fun t ht => by
    obtain ⟨h1, -, h2⟩ := sqs t ht
    rw [show b * c t 0 * c t 2 = ((b * c t 0 + c t 2) ^ 2 - b ^ 2 * c t 0 ^ 2 - c t 2 ^ 2) / 2 by ring]
    exact L.div_mem (L.sub_mem (L.sub_mem (ob hv ht) (L.mul_mem bb2 h1)) h2) two_mem
  -- the scaled frame
  have he' : IsAxes ![b • e 0, a • e 1, e 2] := by
    have ne : ∀ i, e i ≠ 0 := fun i c => by have := he.norm i; rw [c, inner_zero_left] at this; norm_num at this
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i
      exacts [smul_ne_zero bb0.ne' (ne 0), smul_ne_zero a0.ne' (ne 1), ne 2]
    · have o := fun i j hij => he.orth i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | simp [real_inner_smul_left, real_inner_smul_right, o]
  obtain ⟨γ, h1, h2⟩ := axes_basis he'
  have g0 : ⟪b • e 0, b • e 0⟫_ℝ = b ^ 2 := by rw [real_inner_smul_left, real_inner_smul_right, he.norm]; ring
  have g1 : ⟪a • e 1, a • e 1⟫_ℝ = a ^ 2 := by rw [real_inner_smul_left, real_inner_smul_right, he.norm]; ring
  refine ⟨γ, gramIn_axes he' h1 fun i => ?_, fun t ht => ?_⟩
  · fin_cases i
    · show ⟪b • e 0, b • e 0⟫_ℝ ∈ L; rw [g0]; exact bb2
    · show ⟪a • e 1, a • e 1⟫_ℝ ∈ L; rw [g1]; exact a2
    · show ⟪e 2, e 2⟫_ℝ ∈ L; rw [he.norm]; exact L.one_mem
  · obtain ⟨-, r, hr, et⟩ := hy t ht
    -- it is enough to find a factor for the unit vector
    suffices k : ∃ k : ℝ, k ≠ 0 ∧ k * (c t 0 / b) ∈ L ∧ k * (c t 1 / a) ∈ L ∧ k * c t 2 ∈ L by
      obtain ⟨k, k0, k1, k2, k3⟩ := k
      refine ⟨hx.ne_zero t, k * r, mul_ne_zero k0 hr, fun i => ?_⟩
      have e' : k * r * γ.repr (x t) i = k * γ.repr (y t) i := by rw [et, map_smul]; simp [mul_assoc]
      rw [e', h2]
      fin_cases i
      · show k * (⟪b • e 0, y t⟫_ℝ / ⟪b • e 0, b • e 0⟫_ℝ) ∈ L
        rw [g0, real_inner_smul_left, show b * ⟪e 0, y t⟫_ℝ / b ^ 2 = c t 0 / b by have := bb0.ne'; simp only [c]; field_simp]; exact k1
      · show k * (⟪a • e 1, y t⟫_ℝ / ⟪a • e 1, a • e 1⟫_ℝ) ∈ L
        rw [g1, real_inner_smul_left, show a * ⟪e 1, y t⟫_ℝ / a ^ 2 = c t 1 / a by have := a0.ne'; simp only [c]; field_simp]; exact k2
      · show k * (⟪e 2, y t⟫_ℝ / ⟪e 2, e 2⟫_ℝ) ∈ L
        rw [he.norm, div_one]; exact k3
    by_cases z : c t 2 = 0
    · -- a selected ray in the plane of `F 2`: use the selected interior ray
      obtain ⟨s, hs, hi⟩ := exists_interior hx h hy he
      have hi : ∀ i, c s i ≠ 0 := hi
      have ta : (orthGraph x).Adj (F 2) t := by
        refine ⟨fun c => h.out 2 (c ▸ ht), ?_⟩
        obtain ⟨m, hm, em⟩ := he.axis 2
        have z' : ⟪e 2, y t⟫_ℝ = 0 := z
        rw [em, et, real_inner_smul_left, real_inner_smul_right] at z'
        simpa [hm, hr] using z'
      have t1 : c t 1 ≠ 0 := (b2 ⟨ht, ta⟩).2.1.ne'
      obtain ⟨s0, s1, s2⟩ := sqs s hs
      obtain ⟨t0', t1', -⟩ := sqs t ht
      have m1 : c t 0 * c t 1 * (c s 0 * c s 1) ∈ L := by
        have := hL t ht s hs; rw [ip, z] at this
        rw [show c t 0 * c t 1 * (c s 0 * c s 1) = ((c t 0 * c s 0 + c t 1 * c s 1 + 0 * c s 2) ^ 2 - c t 0 ^ 2 * c s 0 ^ 2 - c t 1 ^ 2 * c s 1 ^ 2) / 2 by ring]
        exact L.div_mem (L.sub_mem (L.sub_mem this (L.mul_mem t0' s0)) (L.mul_mem t1' s1)) two_mem
      have m2 : a * b * (c s 0 * c s 1) ∈ L := by
        have q2 : c s 2 ^ 2 ≠ 0 := pow_ne_zero 2 (hi 2)
        rw [show a * b * (c s 0 * c s 1) = (a * c s 1 * c s 2) * (b * c s 0 * c s 2) / c s 2 ^ 2 by rw [eq_div_iff q2]; ring]
        exact L.div_mem (L.mul_mem (ayz s hs) (bxz s hs)) s2
      have a1 := a0.ne'; have b1 := bb0.ne'
      refine ⟨c t 1 / a, div_ne_zero t1 a1, ?_, ?_, by rw [z, mul_zero]; exact L.zero_mem⟩
      · have q0 := hi 0; have q1 := hi 1
        rw [show c t 1 / a * (c t 0 / b) = c t 0 * c t 1 * (c s 0 * c s 1) / (a * b * (c s 0 * c s 1)) by field_simp]; exact L.div_mem m1 m2
      · rw [show c t 1 / a * (c t 1 / a) = c t 1 ^ 2 / a ^ 2 by field_simp]; exact L.div_mem t1' a2
    · obtain ⟨-, -, t2⟩ := sqs t ht
      have a1 := a0.ne'; have b1 := bb0.ne'
      refine ⟨c t 2, z, ?_, ?_, by rw [← sq]; exact t2⟩
      · rw [show c t 2 * (c t 0 / b) = b * c t 0 * c t 2 / b ^ 2 by field_simp]; exact L.div_mem (bxz t ht) bb2
      · rw [show c t 2 * (c t 1 / a) = a * c t 1 * c t 2 / a ^ 2 by field_simp]; exact L.div_mem (ayz t ht) a2

end IslandField
