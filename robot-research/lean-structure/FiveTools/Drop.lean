import FiveTools.Types

/-! # Dropping some of the five selections -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling

namespace FiveTools

variable {V : Type} {x : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {pat : Fin 5 → Option (Fin 3)} {z : Fin 5 → V} {ax : Fin 3 → V}

/-- Other representatives. -/
theorem Five.same (k : Five x F t₀ pat z ax) {y : V → E} {l : V → ℝ} (h : Same x y l) : Five y F t₀ pat z ax where
  sys := h.system k.sys
  base := h.base.2 k.base
  mem := k.mem
  perp i j n := (h.zero _ _).2 (k.perp i j n)
  inj := k.inj
  non m n e := fun q => k.non m n e ((h.zero _ _).1 q)
  block n j := (h.zero _ _).trans (k.block n j)
  hit := k.hit

/-- No selection is an axis. -/
theorem Five.off (k : Five x F t₀ pat z ax) (two : ∀ n, ∃ i j, i ≠ j ∧ pat n ≠ some i ∧ pat n ≠ some j) (n : Fin 5) : z n ∉ t₀ := fun h => by
  obtain ⟨i, j, ij, h1, h2⟩ := two n
  have ne : ax i ≠ ax j := fun e => by have := k.perp i j ij; rw [e] at this; exact (self_pos k.sys.rays _).ne' this
  have m : ∀ i, pat n ≠ some i → z n = ax i := fun i h1 => by
    by_contra e
    exact h1 ((k.block n i).1 (SharedRays.base_orth k.base h (k.mem i) e))
  exact ne ((m i h1).symm.trans (m j h2))

/-- **A filling gives a contradiction** (with 064zj, section 1): every selection is kept or dropped, and an axis is prescribed, or only blockers are dropped and an axis is not blocked by the prescribed rays. -/
theorem Five.refute (k : Five x F t₀ pat z ax) {ι : Type} {c : ι → V} {P : Set V} (two : ∀ n, ∃ i j, i ≠ j ∧ pat n ≠ some i ∧ pat n ≠ some j) (f : Filled x c P) (cov : ∀ n, z n ∈ P ∨ ∃ i, c i = z n)
    (axis : (∃ j, ax j ∈ P) ∨ ((∀ i, ∃ n j, c i = z n ∧ pat n = some j) ∧ ∃ j, ∀ p ∈ P, ⟪x (ax j), x p⟫_ℝ ≠ 0)) : False := by
  obtain ⟨s, h1, h2, h3, h4⟩ := f
  have hits : ∀ t ∈ F, t ≠ t₀ → Hits s t := fun t ht n => by
    obtain ⟨m, hm⟩ := k.hit t ht n
    rcases cov m with h | ⟨i, h⟩
    · exact ⟨_, hm, h1 h⟩
    · exact h4 t (k.sys.base t ht) ⟨i, by rw [h]; exact hm⟩
  rcases axis with ⟨j, hj⟩ | ⟨a1, j, a2⟩
  · obtain ⟨t, ht, hm⟩ := k.sys.uncol s h2
    by_cases tt : t = t₀
    · exact hm (ax j) (tt ▸ k.mem j) (h1 hj)
    · obtain ⟨a, ha, ha'⟩ := hits t ht tt; exact hm a ha ha'
  · obtain ⟨s', -, g2, -, g4, g5⟩ := insert_axis k.sys.rays k.sys.base k.base (Z := Set.range c) h2 h1 (by rintro _ ⟨i, rfl⟩; exact h3 i) hits
      (fun t ht n => by
        obtain ⟨m, hm⟩ := k.hit t ht n
        rcases cov m with h | ⟨i, h⟩
        · exact Or.inl ⟨_, hm, h⟩
        · exact Or.inr ⟨_, ⟨i, rfl⟩, by rw [h]; exact hm⟩)
      (by rintro _ ⟨i, rfl⟩; obtain ⟨n, j', e, -⟩ := a1 i; rw [e]; exact k.off two n)
      (by rintro _ ⟨i, rfl⟩; obtain ⟨n, j', e, e'⟩ := a1 i; exact ⟨_, k.mem j', by rw [e]; exact (k.block n j').2 e'⟩) (k.mem j) a2
    obtain ⟨t, ht, hm⟩ := k.sys.uncol s' g2
    by_cases tt : t = t₀
    · obtain ⟨a, ha, ha'⟩ := g4; exact hm a (tt ▸ ha) ha'
    · obtain ⟨a, ha, ha'⟩ := g5 t ht tt; exact hm a ha ha'

theorem single_two : ∀ n, ∃ i j, i ≠ j ∧ single n ≠ some i ∧ single n ≠ some j := by decide
theorem double_two : ∀ n, ∃ i j, i ≠ j ∧ double n ≠ some i ∧ double n ≠ some j := by decide

/-- New signs for the five rays. -/
theorem Five.sign (k : Five x F t₀ pat z ax) {ε : Fin 5 → ℝ} (e0 : ∀ n, ε n ≠ 0) : ∃ (y : V → E) (l : V → ℝ), Same x y l ∧ ∀ n, y (z n) = ε n • x (z n) := by
  classical
  let l : V → ℝ := fun v => if h : ∃ n, z n = v then ε h.choose else 1
  have hl : ∀ n, l (z n) = ε n := fun n => by
    have h : ∃ m, z m = z n := ⟨n, rfl⟩
    change dite _ _ _ = _
    rw [dif_pos h]
    congr 1
    by_contra e; exact k.inj _ _ e h.choose_spec
  refine ⟨fun v => l v • x v, l, ⟨fun v => ?_, fun v w => by rw [real_inner_smul_left, real_inner_smul_right]; ring⟩, fun n => by change l (z n) • _ = _; rw [hl]⟩
  change dite _ _ _ ≠ 0
  split_ifs
  exacts [e0 _, one_ne_zero]

/-- **Dropping two single blockers** `z m`, `z n`, keeping the three others, no axis prescribed.  `N` a common normal, `ε` signs, and the word products of 064zh.  If all of them are positive the system is colourable. -/
theorem Five.drop_two (k : Five x F t₀ single z ax) {m n : Fin 5} (mn : m ≠ n) (hm : m.val < 3) (hn : n.val < 3) {N : E} (Nm : ⟪x (z m), N⟫_ℝ = 0) (Nn : ⟪x (z n), N⟫_ℝ = 0) {ε : Fin 5 → ℝ}
    (ht : ∀ p, p ≠ m → p ≠ n → 0 < ε p * ⟪N, x (z p)⟫_ℝ)
    (w1 : ∀ p q, p ≠ m → p ≠ n → q ≠ m → q ≠ n → p < q → 0 < ε p * ε q * (⟪x (z m), x (z m)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z m), x (z p)⟫_ℝ * ⟪x (z m), x (z q)⟫_ℝ))
    (w2 : ∀ p q, p ≠ m → p ≠ n → q ≠ m → q ≠ n → p < q → 0 < ε p * ε q * (⟪x (z n), x (z n)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z n), x (z p)⟫_ℝ * ⟪x (z n), x (z q)⟫_ℝ))
    (w3 : ∀ p q, p ≠ m → p ≠ n → q ≠ m → q ≠ n → 0 < ε p * ε q * (⟪x (z m), x (z m)⟫_ℝ * ⟪x (z n), x (z n)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z n), x (z n)⟫_ℝ * (⟪x (z m), x (z p)⟫_ℝ * ⟪x (z m), x (z q)⟫_ℝ)
        - ⟪x (z m), x (z m)⟫_ℝ * (⟪x (z n), x (z p)⟫_ℝ * ⟪x (z n), x (z q)⟫_ℝ) + ⟪x (z m), x (z n)⟫_ℝ * (⟪x (z m), x (z p)⟫_ℝ * ⟪x (z n), x (z q)⟫_ℝ))) : False := by
  have hx := k.sys.rays
  let ε' : Fin 5 → ℝ := fun p => if p = m ∨ p = n then 1 else ε p
  have e0 : ∀ p, ε' p ≠ 0 := fun p => by
    change ite _ _ _ ≠ 0
    split_ifs with h
    · exact one_ne_zero
    · push Not at h; exact left_ne_zero_of_mul (ht p h.1 h.2).ne'
  have em : ε' m = 1 := if_pos (Or.inl rfl)
  have en : ε' n = 1 := if_pos (Or.inr rfl)
  have eo : ∀ p, p ≠ m → p ≠ n → ε' p = ε p := fun p h h' => if_neg (by push Not; exact ⟨h, h'⟩)
  obtain ⟨y, l, sm, hy⟩ := k.sign e0
  have ky := k.same sm
  have ym : y (z m) = x (z m) := by rw [hy, em, one_smul]
  have yn : y (z n) = x (z n) := by rw [hy, en, one_smul]
  have yo : ∀ p, p ≠ m → p ≠ n → y (z p) = ε p • x (z p) := fun p h h' => by rw [hy, eo p h h']
  let P : Set V := z '' {p | p ≠ m ∧ p ≠ n}
  have sym : ∀ (c : V) p q, 0 < ε p * ε q * (⟪x c, x c⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x c, x (z p)⟫_ℝ * ⟪x c, x (z q)⟫_ℝ) → 0 < ε q * ε p * (⟪x c, x c⟫_ℝ * ⟪x (z q), x (z p)⟫_ℝ - ⟪x c, x (z q)⟫_ℝ * ⟪x c, x (z p)⟫_ℝ) := fun c p q h => by
    rw [real_inner_comm (x (z p)) (x (z q))]; linarith
  have all : ∀ c : Fin 5, (c = m ∨ c = n) → (∀ p q, p ≠ m → p ≠ n → q ≠ m → q ≠ n → p < q → 0 < ε p * ε q * (⟪x (z c), x (z c)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z c), x (z p)⟫_ℝ * ⟪x (z c), x (z q)⟫_ℝ)) →
      ∀ p ∈ P, ∀ q ∈ P, 0 < ⟪y (z c), y (z c)⟫_ℝ * ⟪y p, y q⟫_ℝ - ⟪y (z c), y p⟫_ℝ * ⟪y (z c), y q⟫_ℝ := by
    rintro c hc w _ ⟨p, ⟨p1, p2⟩, rfl⟩ _ ⟨q, ⟨q1, q2⟩, rfl⟩
    have yc : y (z c) = x (z c) := by rcases hc with rfl | rfl <;> assumption
    rw [yc, yo p p1 p2, yo q q1 q2]
    simp only [real_inner_smul_left, real_inner_smul_right]
    have g : 0 < ε p * ε q * (⟪x (z c), x (z c)⟫_ℝ * ⟪x (z p), x (z q)⟫_ℝ - ⟪x (z c), x (z p)⟫_ℝ * ⟪x (z c), x (z q)⟫_ℝ) := by
      rcases lt_trichotomy p q with h | h | h
      · exact w p q p1 p2 q1 q2 h
      · subst h
        have cs := cs_lt hx (k.inj c p (by rcases hc with rfl | rfl; exacts [p1.symm, p2.symm]))
        have ep : ε p ≠ 0 := by rw [← eo p p1 p2]; exact e0 p
        have : 0 < ε p * ε p := mul_self_pos.2 ep
        exact mul_pos this (by linarith)
      · exact sym _ _ _ (w q p q1 q2 p1 p2 h)
    linarith
  have f := two_stars ky.sys.rays (ky.non m n mn) (ky.inj m n mn) (P := P) (by rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h; exact ky.non p q fun e => h (by rw [e]))
    (by rintro ⟨p, hp, e⟩; exact k.inj p m hp.1 e) (by rintro ⟨p, hp, e⟩; exact k.inj p n hp.2 e) (N := N) (by rw [ym]; exact Nm) (by rw [yn]; exact Nn)
    (by rintro _ ⟨p, ⟨p1, p2⟩, rfl⟩; rw [yo p p1 p2, real_inner_smul_right]; exact ht p p1 p2)
    (all m (Or.inl rfl) w1) (all n (Or.inr rfl) w2)
    (by
      rintro _ ⟨p, ⟨p1, p2⟩, rfl⟩ _ ⟨q, ⟨q1, q2⟩, rfl⟩
      rw [ym, yn, yo p p1 p2, yo q q1 q2]
      simp only [real_inner_smul_left, real_inner_smul_right]
      have := w3 p q p1 p2 q1 q2; linarith)
  refine ky.refute single_two f (fun p => ?_) (Or.inr ⟨?_, ?_⟩)
  · by_cases h : p = m
    · exact Or.inr ⟨false, by rw [h]; rfl⟩
    by_cases h' : p = n
    · exact Or.inr ⟨true, by rw [h']; rfl⟩
    exact Or.inl ⟨p, ⟨h, h'⟩, rfl⟩
  · have b : ∀ p : Fin 5, p.val < 3 → ∃ j, single p = some j := by decide
    rintro (_ | _)
    · obtain ⟨j, hj⟩ := b m hm; exact ⟨m, j, rfl, hj⟩
    · obtain ⟨j, hj⟩ := b n hn; exact ⟨n, j, rfl, hj⟩
  · obtain ⟨j, hj, u⟩ := (by decide : ∀ p : Fin 5, p.val < 3 → ∃ j, single p = some j ∧ ∀ q, q ≠ p → single q ≠ some j) m hm
    refine ⟨j, ?_⟩
    rintro _ ⟨p, ⟨p1, -⟩, rfl⟩ e
    exact u p p1 ((ky.block p j).1 (isy e))

end FiveTools
