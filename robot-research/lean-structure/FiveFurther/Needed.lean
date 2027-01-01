import FiveFurther.Count

/-! # Every base is needed (091n, section 4), and the table of section 3 -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases ThreeBases

namespace FiveFurther

variable {G : Fin 3 → E}

/-- What a vector of the table must satisfy so that no slot at a right angle to `S i` is at a right angle to it. -/
def Free (i j k : Fin 9) (p : Vec) : Prop := ip (cross (S i) p) (cross (S i) p) ≠ 0 ∧ mul (ip (cross (S i) p) (cross (S i) p)) (ip (S j) (S k)) ≠ mul (ip (S j) (cross (S i) p)) (ip (S k) (cross (S i) p))

instance (i j k p) : Decidable (Free i j k p) := by unfold Free; infer_instance

/-- **No accidental contact** of slot 0 with a vector of the table. -/
theorem free {i j k : Fin 9} {p : Vec} (t : Free i j k p) (B : Blocks (toE (S i)) (toE (S j)) (toE (S k)) G) : ⟪toE p, G 0⟫_ℝ ≠ 0 := by
  intro h
  have c := cr_perp B.2.1 h
  rw [← toE_cross] at c
  have r := B.root
  have n := inner_self_one (B.1.1 0)
  have t1 : ⟪toE (cross (S i) p), toE (cross (S i) p)⟫_ℝ ≠ 0 := by rw [toE_inner]; exact val_zero.not.2 t.1
  have t2 : ⟪toE (cross (S i) p), toE (cross (S i) p)⟫_ℝ * ⟪toE (S j), toE (S k)⟫_ℝ - ⟪toE (S j), toE (cross (S i) p)⟫_ℝ * ⟪toE (S k), toE (cross (S i) p)⟫_ℝ ≠ 0 := by
    intro h
    simp only [toE_inner, ← val_mul] at h
    refine t.2 (sub_eq_zero.1 (val_zero.1 ?_))
    rw [← h]; unfold val; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  generalize toE (cross (S i) p) = w at *
  have c0 := congrArg (fun v => ⟪v, G 0⟫_ℝ) c
  have cj := congrArg (fun v => ⟪toE (S j), v⟫_ℝ) c
  have ck := congrArg (fun v => ⟪toE (S k), v⟫_ℝ) c
  simp only [real_inner_smul_left, real_inner_smul_right, n, mul_one] at c0 cj ck
  generalize ⟪w, w⟫_ℝ = W at *; generalize ⟪w, G 0⟫_ℝ = q at *; generalize ⟪toE (S j), G 0⟫_ℝ = u at *; generalize ⟪toE (S k), G 0⟫_ℝ = v at *
  generalize ⟪toE (S j), w⟫_ℝ = u' at *; generalize ⟪toE (S k), w⟫_ℝ = v' at *; generalize ⟪toE (S j), toE (S k)⟫_ℝ = y at *
  have : W * (W * y - u' * v') = 0 := by linear_combination (-W ^ 2) * r + W * v * cj + q * u' * ck - u' * v' * c0
  exact t2 ((mul_eq_zero.1 this).resolve_left t1)

/-- The slots that are not horizontal, or belong to one of the four full bases. -/
def TabFree (i j k : Fin 9) (m : Fin 10) (v : Fin 3) : Prop := v ≠ 0 ∨ 6 ≤ m.1 → T m.castSucc v = S i ∨ Free i j k (T m.castSucc v)

instance (i j k m v) : Decidable (TabFree i j k m v) := by unfold TabFree; infer_instance

theorem tab_free : ∀ i j k : Fin 9, i ≠ j → i ≠ k → j ≠ k → ∀ (m : Fin 10) (v : Fin 3), TabFree i j k m v := by decide +kernel

/-- **A slot of a closing base has only one contact with the old nonhorizontal rays.** -/
theorem free_slot {j : Fin 3 → Fin 9} (inj : Function.Injective j) (B : Blocks (toE (S (j 0))) (toE (S (j 1))) (toE (S (j 2))) G) (i : Fin 3) (m : Fin 10) (v : Fin 3)
    (hv : v ≠ 0 ∨ 6 ≤ m.1) (ne : T m.castSucc v ≠ S (j i)) : ⟪toE (T m.castSucc v), G i⟫_ℝ ≠ 0 := by
  have n : ∀ {i i' : Fin 3}, i ≠ i' → j i ≠ j i' := fun h e => h (inj e)
  fin_cases i
  · exact free ((tab_free _ (j 1) (j 2) (n (by decide)) (n (by decide)) (n (by decide)) m v hv).resolve_left ne) B
  · exact free ((tab_free _ (j 2) (j 0) (n (by decide)) (n (by decide)) (n (by decide)) m v hv).resolve_left ne) B.turn
  · exact free ((tab_free _ (j 0) (j 1) (n (by decide)) (n (by decide)) (n (by decide)) m v hv).resolve_left ne) B.turn.turn

/-- Two selections without the old base `m` that have no common ray in `S` except `X`. -/
def omit₁ : Fin 10 → Fin 11 → Fin 3 := ![
  ![0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0],
  ![1, 0, 2, 1, 1, 2, 2, 1, 0, 1, 0],
  ![2, 2, 0, 1, 1, 2, 0, 1, 2, 1, 0],
  ![1, 1, 1, 0, 1, 1, 2, 2, 2, 2, 0],
  ![1, 1, 2, 1, 0, 2, 2, 1, 0, 0, 0],
  ![1, 1, 2, 2, 2, 0, 1, 2, 0, 0, 0],
  ![1, 1, 1, 1, 1, 1, 0, 2, 2, 2, 0],
  ![1, 1, 1, 1, 1, 1, 2, 0, 2, 2, 0],
  ![1, 1, 1, 1, 1, 1, 2, 2, 0, 2, 0],
  ![1, 1, 1, 1, 1, 1, 2, 2, 2, 0, 0]]
def omit₂ : Fin 10 → Fin 11 → Fin 3 := ![
  ![0, 2, 2, 1, 2, 2, 0, 0, 0, 0, 0],
  ![1, 0, 2, 2, 2, 1, 1, 2, 1, 0, 0],
  ![2, 2, 0, 2, 2, 1, 1, 0, 1, 2, 0],
  ![1, 2, 2, 0, 2, 2, 1, 1, 0, 0, 0],
  ![2, 2, 1, 1, 0, 2, 0, 0, 2, 1, 0],
  ![2, 2, 1, 2, 2, 0, 0, 0, 1, 2, 0],
  ![1, 2, 2, 1, 2, 2, 0, 1, 0, 0, 0],
  ![1, 2, 2, 2, 2, 2, 1, 0, 0, 0, 0],
  ![2, 2, 2, 1, 2, 2, 0, 0, 0, 1, 0],
  ![2, 2, 2, 2, 2, 2, 0, 0, 1, 0, 0]]

theorem omit_good : ∀ m : Fin 10, Good ((Finset.univ.erase 10).erase m.castSucc) (omit₁ m) ∧ Good ((Finset.univ.erase 10).erase m.castSucc) (omit₂ m) := by decide +kernel

theorem omit_common : ∀ m x : Fin 10, ∀ y : Fin 10, x ≠ m → y ≠ m → ∀ i : Fin 9, i ≠ 4 → T x.castSucc (omit₁ m x.castSucc) = S i → T y.castSucc (omit₂ m y.castSucc) ≠ S i := by decide +kernel

/-- **Section 4**: for every base `G` that closes the example, each of the eleven bases is needed: without `G` (`four_forced`), and without any one of the ten old bases, `X` can be selected. -/
theorem all_needed (hG : Orthonormal ℝ G) (no : ¬Selectable X (plus G)) (m : Fin 10) : Selectable X (fun o : {o : Option (Fin 10) // o ≠ some m} => plus G o) := by
  obtain ⟨j, inj, hj⟩ := closing_contacts hG no
  have B : Blocks (toE (S (j 0))) (toE (S (j 1))) (toE (S (j 2))) G := ⟨hG, (hj _ _).2 rfl, (hj _ _).2 rfl, (hj _ _).2 rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, j i ≠ 4 := by
    by_contra h; push Not at h
    exact absurd (inj ((h 0).trans (h 1).symm)) (by decide)
  -- a selection without the contact of slot `i`
  obtain ⟨c, hc, h⟩ : ∃ c, Good ((Finset.univ.erase 10).erase m.castSucc) c ∧ ∀ x : Fin 10, x ≠ m → T x.castSucc (c x.castSucc) ≠ S (j i) := by
    by_cases h : ∃ x : Fin 10, x ≠ m ∧ T x.castSucc (omit₁ m x.castSucc) = S (j i)
    · obtain ⟨x, hx, e⟩ := h
      exact ⟨_, (omit_good m).2, fun y hy => omit_common m x y hx hy _ hi e⟩
    · push Not at h; exact ⟨_, (omit_good m).1, h⟩
  have mem : ∀ {k : Fin 10}, k ≠ m → k.castSucc ∈ (Finset.univ.erase (10 : Fin 11)).erase m.castSucc := fun {k} h =>
    Finset.mem_erase.2 ⟨fun e => h (Fin.castSucc_injective _ e), (by decide : ∀ k : Fin 10, k.castSucc ∈ Finset.univ.erase (10 : Fin 11)) k⟩
  have ok : ∀ {k : Fin 10}, k ≠ m → ⟪old k (c k.castSucc), G i⟫_ℝ ≠ 0 := by
    intro k hk
    have hv : c k.castSucc ≠ 0 ∨ 6 ≤ k.1 := by
      by_contra h
      push Not at h
      have := hc.1 _ (mem hk)
      rw [h.1] at this
      exact this ((by decide : ∀ k : Fin 10, k.1 < 6 → ip (z 0 0 1) (T k.castSucc 0) = 0) k h.2)
    have := free_slot inj B i k _ hv (h k hk)
    unfold old ray nz; rw [real_inner_smul_left]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (toE_ne (T_ne _ _)))) this
  have gi : ⟪G i, G i⟫_ℝ ≠ 0 := by rw [inner_self_one (hG.1 i)]; exact one_ne_zero
  have XG : ⟪X, G i⟫_ℝ ≠ 0 := fun h => hi ((hj i 4).1 ((ray_zero' 4 _).1 h)).symm
  refine ⟨fun o => o.1.elim i fun k => c k.castSucc, ?_, ?_⟩
  · rintro ⟨_ | k, hk⟩
    · exact XG
    · exact (ray_zero (by decide) (T_ne _ _)).not.2 (hc.1 _ (mem fun e => hk (by rw [e])))
  · rintro ⟨_ | k, hk⟩ ⟨_ | l, hl⟩
    · exact gi
    · change ⟪G i, old l (c l.castSucc)⟫_ℝ ≠ 0
      rw [real_inner_comm]; exact ok fun e => hl (by rw [e])
    · exact ok fun e => hk (by rw [e])
    · exact (ray_zero (T_ne _ _) (T_ne _ _)).not.2 (hc.2 _ (mem fun e => hk (by rw [e])) _ (mem fun e => hl (by rw [e])))

/-! ### The table of section 3 -/

/-- The eight signed permutations of the two horizontal axes, acting on the numbers of the nine rays (`3 (x/2 + 1) + y/2 + 1`). -/
def act (s : Bool × Bool × Bool) (i : Fin 9) : Fin 9 :=
  let x : Fin 3 := ⟨i.1 / 3, by omega⟩
  let y : Fin 3 := ⟨i.1 % 3, by omega⟩
  let x' := bif s.1 then x.rev else x
  let y' := bif s.2.1 then y.rev else y
  let a := bif s.2.2 then y' else x'
  let b := bif s.2.2 then x' else y'
  ⟨3 * a.1 + b.1, by omega⟩

/-- The rows: three rays, `D`, the size of the orbit. -/
def rows : List ((Fin 9 × Fin 9 × Fin 9) × ℤ × ℕ) := [
  ((0, 1, 2), -100, 4), ((0, 1, 3), -84, 4), ((0, 1, 4), -4, 8), ((0, 1, 5), 76, 8), ((0, 1, 6), 124, 8), ((0, 1, 7), -116, 8), ((0, 1, 8), -356, 8), ((0, 2, 4), 60, 4),
  ((0, 2, 6), 284, 4), ((0, 2, 7), 220, 4), ((0, 4, 5), 28, 8), ((0, 4, 8), 28, 2), ((0, 5, 7), 108, 4), ((1, 3, 4), 12, 4), ((1, 3, 5), 76, 4), ((1, 4, 7), 12, 2)]

/-- The orbit of a row, as sets of three rays. -/
def orbit (t : Fin 9 × Fin 9 × Fin 9) : Finset (Finset (Fin 9)) := Finset.univ.image fun s => {act s t.1, act s t.2.1, act s t.2.2}

/-- **The table of section 3**, row by row: the value of `D`, the size of the orbit, and the 16 orbits make up all 84 triples. -/
theorem table_rows : (∀ r ∈ rows, D r.1.1 r.1.2.1 r.1.2.2 = r.2.1 ∧ (orbit r.1).card = r.2.2) ∧ (rows.map fun r => r.2.2).sum = 84 ∧
    (∀ i j k : Fin 9, i < j → j < k → ∃ r ∈ rows, {i, j, k} ∈ orbit r.1 ∧ D i j k = r.2.1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end FiveFurther
