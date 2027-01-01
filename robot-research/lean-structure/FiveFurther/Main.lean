import FiveFurther.Table

/-! # Four further bases force low slots, five can force zero (091n, sections 1, 2, 4 and the criterion of section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases ThreeBases

namespace FiveFurther

/-- A selection for bases of the table is good on the table. -/
theorem good_of {D : Finset (Fin 11)} {c : Fin 11 → Fin 3} (h1 : ∀ k ∈ D, ⟪X, all k (c k)⟫_ℝ ≠ 0) (h2 : ∀ k ∈ D, ∀ l ∈ D, ⟪all k (c k), all l (c l)⟫_ℝ ≠ 0) : Good D c :=
  ⟨fun k hk => (ray_zero (by decide) (T_ne _ _)).not.1 (h1 k hk), fun k hk l hl => (ray_zero (T_ne _ _) (T_ne _ _)).not.1 (h2 k hk l hl)⟩

/-- A choice on the ten old bases as a choice on all. -/
def up (c : Fin 10 → Fin 3) (k : Fin 11) : Fin 3 := if h : k.1 < 10 then c ⟨k.1, h⟩ else 0

theorem up_old (c : Fin 10 → Fin 3) (k : Fin 10) : up c k.castSucc = c k := by
  unfold up; rw [dite_eq_left (show k.castSucc.1 < 10 from k.2)]; rfl

theorem old_all (k : Fin 10) (i : Fin 3) : old k i = all k.castSucc i := rfl

theorem good_old {c : Fin 10 → Fin 3} (h1 : ∀ k, ⟪X, old k (c k)⟫_ℝ ≠ 0) (h2 : ∀ k l, ⟪old k (c k), old l (c l)⟫_ℝ ≠ 0) : Good (Finset.univ.erase 10) (up c) := by
  have e : ∀ k ∈ Finset.univ.erase (10 : Fin 11), ∃ j : Fin 10, j.castSucc = k := by decide
  refine good_of (fun k hk => ?_) fun k hk l hl => ?_
  · obtain ⟨j, rfl⟩ := e k hk; rw [up_old]; exact h1 j
  · obtain ⟨j, rfl⟩ := e k hk; obtain ⟨j', rfl⟩ := e l hl; rw [up_old, up_old]; exact h2 j j'

/-- **Section 1**: with the two stars and four further bases, `X` can be selected, but every selection takes the slot `R` (slot 2) in all four further bases (bases 6 to 9). -/
theorem four_forced : Selectable X old ∧ ∀ c : Fin 10 → Fin 3, (∀ k, ⟪X, old k (c k)⟫_ℝ ≠ 0) → (∀ k l, ⟪old k (c k), old l (c l)⟫_ℝ ≠ 0) → c 6 = 2 ∧ c 7 = 2 ∧ c 8 = 2 ∧ c 9 = 2 := by
  refine ⟨?_, fun c h1 h2 => ?_⟩
  · obtain ⟨c, h1, h2⟩ := (sel_good 1 1 (by decide) (by decide)).selectable
    have m : ∀ k : Fin 10, k.castSucc ∈ Finset.univ.erase (10 : Fin 11) := by decide
    exact ⟨fun k => c ⟨k.castSucc, m k⟩, fun k => h1 ⟨_, m k⟩, fun k l => h2 ⟨_, m k⟩ ⟨_, m l⟩⟩
  · obtain ⟨-, a, b, d, e⟩ := forced (good_old h1 h2)
    exact ⟨a, b, d, e⟩

/-- **The heights** of `P`, `Q`, `R` are 4/9, 4/9, 1/9 in each of the four bases: the forced slot is the unique lowest one. -/
theorem heights : ∀ k : Fin 10, 6 ≤ k.1 → ⟪X, old k 0⟫_ℝ ^ 2 = 4 / 9 ∧ ⟪X, old k 1⟫_ℝ ^ 2 = 4 / 9 ∧ ⟪X, old k 2⟫_ℝ ^ 2 = 1 / 9 := by
  have key : ∀ v : Vec, v ≠ 0 → ip v v = (9, 0) → ⟪X, ray v⟫_ℝ ^ 2 = val (ip (z 0 0 1) v) ^ 2 / 9 := by
    intro v hv e
    have n : ‖toE v‖ ^ 2 = 9 := by rw [← real_inner_self_eq_norm_sq, toE_inner, e]; simp [val]
    have n' : ‖toE (z 0 0 1)‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, toE_inner, show ip (z 0 0 1) (z 0 0 1) = (1, 0) by decide]; simp [val]
    unfold X ray nz
    rw [real_inner_smul_left, real_inner_smul_right, toE_inner, mul_pow, mul_pow, inv_pow, inv_pow, n, n']; ring
  have tab : ∀ k : Fin 10, 6 ≤ k.1 → ∀ i, ip (T k.castSucc i) (T k.castSucc i) = (9, 0) ∧ ip (z 0 0 1) (T k.castSucc i) = (if i = 2 then 1 else 2, 0) := by decide
  intro k hk
  refine ⟨?_, ?_, ?_⟩ <;> rw [old, key _ (T_ne _ _) (tab k hk _).1, (tab k hk _).2] <;> norm_num [val]

/-- **Section 2**: with the fifth base `(1,τ,-2), (τ,3,2τ), (τ+4,-1,2)`, `X` cannot be selected. -/
theorem five_force : ¬Selectable X all := by
  rintro ⟨c, h1, h2⟩
  have G := good_of (D := Finset.univ) (fun k _ => h1 k) (fun k _ l _ => h2 k l)
  obtain ⟨⟨a, b, d, -⟩, -⟩ := forced (c := c) ⟨fun k _ => G.1 k (Finset.mem_univ _), fun k _ l _ => G.2 k (Finset.mem_univ _) l (Finset.mem_univ _)⟩
  have g1 := G.2 1 (Finset.mem_univ _) 10 (Finset.mem_univ _)
  have g2 := G.2 2 (Finset.mem_univ _) 10 (Finset.mem_univ _)
  have g3 := G.2 4 (Finset.mem_univ _) 10 (Finset.mem_univ _)
  rw [a] at g1; rw [b] at g2; rw [d] at g3
  exact (by decide : ∀ i, ip (T 1 1) (T 10 i) ≠ 0 → ip (T 2 1) (T 10 i) ≠ 0 → ip (T 4 1) (T 10 i) ≠ 0 → False) _ g1 g2 g3

/-- None of the five further bases has a horizontal slot. -/
theorem none_horizontal : ∀ k : Fin 11, 6 ≤ k.1 → ∀ i, ⟪X, all k i⟫_ℝ ≠ 0 := fun k hk i =>
  (ray_zero (by decide) (T_ne _ _)).not.2 ((by decide : ∀ k : Fin 11, 6 ≤ k.1 → ∀ i, ip (z 0 0 1) (T k i) ≠ 0) k hk i)

/-- For each base, a selection without it. -/
def without : Fin 11 → Fin 11 → Fin 3 := ![
  ![0, 1, 1, 1, 2, 2, 0, 0, 0, 0, 2], ![1, 0, 1, 1, 1, 1, 2, 2, 2, 1, 0], ![1, 1, 0, 1, 1, 1, 2, 1, 2, 2, 1], ![1, 1, 2, 0, 2, 2, 1, 1, 0, 0, 1],
  ![1, 1, 1, 1, 0, 1, 2, 2, 2, 0, 2], ![1, 1, 2, 2, 2, 0, 1, 2, 0, 0, 1], ![1, 1, 2, 1, 2, 2, 0, 1, 0, 0, 1], ![1, 1, 2, 2, 2, 2, 1, 0, 0, 0, 1],
  ![1, 1, 2, 2, 2, 1, 1, 2, 0, 0, 1], ![1, 1, 2, 1, 1, 2, 2, 1, 0, 0, 1], ![1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0]]

/-- **Section 4 for the example of section 2**: each of the eleven bases is needed. -/
theorem each_needed (m : Fin 11) : Selectable X (fun k : (Finset.univ.erase m : Finset (Fin 11)) => all k) :=
  Good.selectable (c := without m) ((by decide +kernel : ∀ m, Good (Finset.univ.erase m) (without m)) m)

/-! ### The criterion of section 3 -/

/-- The nine rays `(x, y, 1)`, `x, y ∈ {-2, 0, 2}`. -/
def S (i : Fin 9) : Vec := ![z (-2) (-2) 1, z (-2) 0 1, z (-2) 2 1, z 0 (-2) 1, z 0 0 1, z 0 2 1, z 2 (-2) 1, z 2 0 1, z 2 2 1] i

theorem S_ne : ∀ i, S i ≠ 0 := by decide

/-- The ten old bases and one more. -/
noncomputable def plus (G : Fin 3 → E) : Option (Fin 10) → Fin 3 → E
  | none => G
  | some k => old k

/-- **Criterion of section 3**: one more base `G` prevents the selection of `X` exactly if each of its slots is at a right angle to one of the nine rays `S`. -/
theorem closing {G : Fin 3 → E} (hG : Orthonormal ℝ G) : ¬Selectable X (plus G) ↔ ∀ i, ∃ j, ⟪ray (S j), G i⟫_ℝ = 0 := by
  constructor
  · intro no i
    by_contra hi
    push Not at hi
    refine no ?_
    -- one of two perpendicular leaves is free
    have free : ∀ v w : Vec, toE v + toE w = (2:ℝ) • toE (z 0 0 1) → v ≠ 0 → w ≠ 0 → ⟪ray v, G i⟫_ℝ ≠ 0 ∨ ⟪ray w, G i⟫_ℝ ≠ 0 := by
      intro v w e hv hw
      by_contra h
      push Not at h
      have un : ∀ {v : Vec}, v ≠ 0 → ⟪ray v, G i⟫_ℝ = 0 → ⟪toE v, G i⟫_ℝ = 0 := fun hv h => by
        unfold ray nz at h; rw [real_inner_smul_left] at h
        exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (toE_ne hv)))
      have s : ⟪toE v + toE w, G i⟫_ℝ = 0 := by rw [inner_add_left, un hv h.1, un hw h.2, add_zero]
      rw [e, real_inner_smul_left] at s
      have s := (mul_eq_zero.1 s).resolve_left two_ne_zero
      refine hi 4 ?_
      change ⟪nz (toE (z 0 0 1)), G i⟫_ℝ = 0
      unfold nz; rw [real_inner_smul_left, s, mul_zero]
    have sum : ∀ a b : ℤ, toE (z a b 1) + toE (z (-a) (-b) 1) = (2:ℝ) • toE (z 0 0 1) := fun a b => by
      ext k; fin_cases k <;> simp [toE, z, val]; norm_num
    obtain ⟨a, a0, ha⟩ : ∃ a : Fin 3, a ≠ 0 ∧ ⟪ray (T 0 a), G i⟫_ℝ ≠ 0 := by
      rcases free (z 1 0 1) (z (-1) 0 1) (sum 1 0) (by decide) (by decide) with h | h
      exacts [⟨1, by decide, h⟩, ⟨2, by decide, h⟩]
    obtain ⟨b, b0, hb⟩ : ∃ b : Fin 3, b ≠ 0 ∧ ⟪ray (T 3 b), G i⟫_ℝ ≠ 0 := by
      rcases free (z 0 1 1) (z 0 (-1) 1) (sum 0 1) (by decide) (by decide) with h | h
      exacts [⟨1, by decide, h⟩, ⟨2, by decide, h⟩]
    have g := sel_good a b a0 b0
    have m : ∀ k : Fin 10, k.castSucc ∈ Finset.univ.erase (10 : Fin 11) := by decide
    have ok : ∀ k : Fin 10, ⟪old k (sel a b k.castSucc), G i⟫_ℝ ≠ 0 := by
      intro k
      by_cases k0 : k = 0
      · rw [k0]; exact ha
      by_cases k3 : k = 3
      · rw [k3]; exact hb
      · have e1 : ∀ k : Fin 10, k ≠ 0 → k ≠ 3 → sel a b k.castSucc = sel 1 1 k.castSucc := by
          intro k h0 h3; fin_cases k <;> first | rfl | exact absurd rfl h0 | exact absurd rfl h3
        have e2 : ∀ k : Fin 10, k ≠ 0 → k ≠ 3 → ∃ j, T k.castSucc (sel 1 1 k.castSucc) = S j := by decide
        obtain ⟨j, hj⟩ := e2 k k0 k3
        unfold old; rw [e1 k k0 k3, hj]; exact hi j
    have gi : ⟪G i, G i⟫_ℝ ≠ 0 := by rw [inner_self_one (hG.1 i)]; exact one_ne_zero
    refine ⟨fun o => o.elim i fun k => sel a b k.castSucc, ?_, ?_⟩
    · rintro (_ | k)
      · exact hi 4
      · exact (ray_zero (by decide) (T_ne _ _)).not.2 (g.1 _ (m k))
    · rintro (_ | k) (_ | l)
      · exact gi
      · rw [real_inner_comm]; exact ok l
      · exact ok k
      · exact (ray_zero (T_ne _ _) (T_ne _ _)).not.2 (g.2 _ (m k) _ (m l))
  · rintro h ⟨c, h1, h2⟩
    obtain ⟨j, hj⟩ := h (c none)
    have g := good_old (c := fun k => c (some k)) (fun k => h1 (some k)) (fun k l => h2 (some k) (some l))
    obtain ⟨⟨a, b, d, e⟩, f1, f2, f3, f4⟩ := forced g
    by_cases j4 : j = 4
    · subst j4; exact h1 none hj
    obtain ⟨k, v, hk, e'⟩ := (by decide : ∀ j : Fin 9, j ≠ 4 → ∃ (k : Fin 10) (v : Fin 3), (k.castSucc, v) ∈ ({(1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (7, 2), (8, 2), (9, 2)} : Finset (Fin 11 × Fin 3)) ∧ T k.castSucc v = S j) j j4
    have cv : c (some k) = v := by
      rw [← up_old (fun k => c (some k)) k]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
      rcases hk with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;> assumption
    refine h2 (some k) none ?_
    change ⟪old k (c (some k)), G (c none)⟫_ℝ = 0
    rw [cv]; unfold old; rw [e']; exact hj

/-! ### The counts of section 2 -/

/-- The thirty rays. -/
def rays (i : Fin 30) : Vec := ![z 0 0 1, z 0 1 0, z 1 0 1, z (-1) 0 1, z 2 0 1, z (-1) 0 2, z (-2) 0 1, z 1 0 2, z 1 0 0, z 0 1 1, z 0 (-1) 1, z 0 2 1, z 0 (-1) 2, z 0 (-2) 1, z 0 1 2,
  T 6 0, T 6 1, T 6 2, T 7 0, T 7 1, T 7 2, T 8 0, T 8 1, T 8 2, T 9 0, T 9 1, T 9 2, T 10 0, T 10 1, T 10 2] i

/-- The cross product. -/
def cross (v w : Vec) : Vec := (mul v.2.1 w.2.2 - mul v.2.2 w.2.1, mul v.2.2 w.1 - mul v.1 w.2.2, mul v.1 w.2.1 - mul v.2.1 w.1)

/-- **The counts of section 2**: 30 different rays (no two parallel), 63 pairs at a right angle, 12 triples of pairwise right angles; the slots of the eleven bases and `X` are exactly these rays. -/
theorem counts : (∀ i j, i < j → cross (rays i) (rays j) ≠ 0) ∧ (Finset.univ.filter fun p : Fin 30 × Fin 30 => p.1 < p.2 ∧ ip (rays p.1) (rays p.2) = 0).card = 63 ∧
    (Finset.univ.filter fun p : Fin 30 × Fin 30 × Fin 30 => p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧ ip (rays p.1) (rays p.2.1) = 0 ∧ ip (rays p.1) (rays p.2.2) = 0 ∧ ip (rays p.2.1) (rays p.2.2) = 0).card = 12 ∧
    (∀ k i, ∃ j, T k i = rays j) ∧ ∀ j, rays j = z 0 0 1 ∨ ∃ k i, T k i = rays j := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **A colouring exists**: `A, V(1), V(1/2), V(-1/2)`, the four `P` and a slot of the fifth base: no two at a right angle, one in every triple of right angles. -/
theorem colouring : ∃ C : Finset (Fin 30), (∀ i ∈ C, ∀ j ∈ C, ip (rays i) (rays j) ≠ 0) ∧
    ∀ i j k, i < j → j < k → ip (rays i) (rays j) = 0 → ip (rays i) (rays k) = 0 → ip (rays j) (rays k) = 0 → i ∈ C ∨ j ∈ C ∨ k ∈ C :=
  ⟨{1, 9, 14, 12, 15, 18, 21, 24, 27}, by decide +kernel, by decide +kernel⟩

end FiveFurther
