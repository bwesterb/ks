import FiveFurther.Matching

/-! # The 104 bases that close the example (091n, section 3) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles StarsAndBases ThreeBases

namespace FiveFurther

/-- The products of the nine rays `S`. -/
def g (i j : Fin 9) : ℤ := (ip (S i) (S j)).1

/-- `D` for three of the nine rays. -/
def D (i j k : Fin 9) : ℤ := g i i * g j j * g k k - g k k * g i j ^ 2 - g j j * g i k ^ 2 - g i i * g j k ^ 2 - 2 * g i j * g i k * g j k

theorem g_eq (i j : Fin 9) : ⟪toE (S i), toE (S j)⟫_ℝ = g i j := by
  rw [toE_inner, (by decide +kernel : ∀ i j, ip (S i) (S j) = (g i j, 0)) i j]; simp [val]

theorem g_ne (i j : Fin 9) : ⟪toE (S i), toE (S j)⟫_ℝ ≠ 0 := by
  rw [g_eq]; exact_mod_cast (by decide +kernel : ∀ i j, g i j ≠ 0) i j

theorem disc_eq (i j k : Fin 9) : disc (toE (S i)) (toE (S j)) (toE (S k)) = D i j k := by
  unfold disc D; simp only [g_eq]; push_cast; ring

/-- **The table**: 84 triples, none with `D = 0`, 52 with `D > 0`, 32 of them without `X` (number 4 of the list); no positive `D` is a square. -/
theorem table : (Finset.univ.filter fun t : Fin 9 × Fin 9 × Fin 9 => t.1 < t.2.1 ∧ t.2.1 < t.2.2).card = 84 ∧
    (∀ i j k : Fin 9, i ≠ j → i ≠ k → j ≠ k → D i j k ≠ 0) ∧
    (Finset.univ.filter fun t : Fin 9 × Fin 9 × Fin 9 => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ 0 < D t.1 t.2.1 t.2.2).card = 52 ∧
    (Finset.univ.filter fun t : Fin 9 × Fin 9 × Fin 9 => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ 0 < D t.1 t.2.1 t.2.2 ∧ t.1 ≠ 4 ∧ t.2.1 ≠ 4 ∧ t.2.2 ≠ 4).card = 32 ∧
    ∀ i j k : Fin 9, i < j → j < k → ∀ m : Fin 18, D i j k ≠ (m.1 : ℤ) ^ 2 ∧ D i j k < 18 ^ 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem toE_cross (v w : Vec) : toE (cross v w) = cr (toE v) (toE w) := by
  have s : ∀ a b : Num, val (a - b) = val a - val b := fun a b => by unfold val; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  ext i; fin_cases i <;> simp [toE, cross, cr, s, val_mul]

/-- A vector at right angles to `a` and `a'` is parallel to their cross product. -/
theorem cr_perp {a a' p : E} (h : ⟪a, p⟫_ℝ = 0) (h' : ⟪a', p⟫_ℝ = 0) : ⟪cr a a', cr a a'⟫_ℝ • p = ⟪cr a a', p⟫_ℝ • cr a a' := by
  rw [inner_eq] at h h'
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, inner_eq]
  have c0 : (cr a a') 0 = a 1 * a' 2 - a 2 * a' 1 := rfl
  have c1 : (cr a a') 1 = a 2 * a' 0 - a 0 * a' 2 := rfl
  have c2 : (cr a a') 2 = a 0 * a' 1 - a 1 * a' 0 := rfl
  fin_cases i
  · change _ * p 0 = _ * (cr a a') 0
    rw [c0, c1, c2]
    linear_combination ((a 2 * a' 0 - a 0 * a' 2) * a 2 - (a 0 * a' 1 - a 1 * a' 0) * a 1) * h' - ((a 2 * a' 0 - a 0 * a' 2) * a' 2 - (a 0 * a' 1 - a 1 * a' 0) * a' 1) * h
  · change _ * p 1 = _ * (cr a a') 1
    rw [c0, c1, c2]
    linear_combination ((a 0 * a' 1 - a 1 * a' 0) * a 0 - (a 1 * a' 2 - a 2 * a' 1) * a 2) * h' - ((a 0 * a' 1 - a 1 * a' 0) * a' 0 - (a 1 * a' 2 - a 2 * a' 1) * a' 2) * h
  · change _ * p 2 = _ * (cr a a') 2
    rw [c0, c1, c2]
    linear_combination ((a 1 * a' 2 - a 2 * a' 1) * a 1 - (a 2 * a' 0 - a 0 * a' 2) * a 0) * h' - ((a 1 * a' 2 - a 2 * a' 1) * a' 1 - (a 2 * a' 0 - a 0 * a' 2) * a' 0) * h

variable {G : Fin 3 → E}

/-- **No accidental contact** of slot 0. -/
theorem once {i j k x : Fin 9} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (B : Blocks (toE (S i)) (toE (S j)) (toE (S k)) G) (h : ⟪toE (S x), G 0⟫_ℝ = 0) : x = i := by
  by_contra ne
  have tab := (by decide +kernel : ∀ i j k x : Fin 9, i ≠ j → i ≠ k → j ≠ k → x ≠ i → ip (cross (S i) (S x)) (cross (S i) (S x)) ≠ 0 ∧
    mul (ip (cross (S i) (S x)) (cross (S i) (S x))) (ip (S j) (S k)) ≠ mul (ip (S j) (cross (S i) (S x))) (ip (S k) (cross (S i) (S x)))) i j k x ij ik jk ne
  have c := cr_perp B.2.1 h
  rw [← toE_cross] at c
  have r := B.root
  have n := inner_self_one (B.1.1 0)
  have t1 : ⟪toE (cross (S i) (S x)), toE (cross (S i) (S x))⟫_ℝ ≠ 0 := by rw [toE_inner]; exact val_zero.not.2 tab.1
  have t2 : ⟪toE (cross (S i) (S x)), toE (cross (S i) (S x))⟫_ℝ * ⟪toE (S j), toE (S k)⟫_ℝ - ⟪toE (S j), toE (cross (S i) (S x))⟫_ℝ * ⟪toE (S k), toE (cross (S i) (S x))⟫_ℝ ≠ 0 := by
    intro h
    simp only [toE_inner, ← val_mul] at h
    refine tab.2 (sub_eq_zero.1 (val_zero.1 ?_))
    rw [← h]; unfold val; simp only [Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  generalize toE (cross (S i) (S x)) = w at *
  have c0 := congrArg (fun v => ⟪v, G 0⟫_ℝ) c
  have cj := congrArg (fun v => ⟪toE (S j), v⟫_ℝ) c
  have ck := congrArg (fun v => ⟪toE (S k), v⟫_ℝ) c
  simp only [real_inner_smul_left, real_inner_smul_right, n, mul_one] at c0 cj ck
  generalize ⟪w, w⟫_ℝ = W at *; generalize ⟪w, G 0⟫_ℝ = q at *; generalize ⟪toE (S j), G 0⟫_ℝ = u at *; generalize ⟪toE (S k), G 0⟫_ℝ = v at *
  generalize ⟪toE (S j), w⟫_ℝ = u' at *; generalize ⟪toE (S k), w⟫_ℝ = v' at *; generalize ⟪toE (S j), toE (S k)⟫_ℝ = y at *
  -- W u = q u', W v = q v', u v = y, W = q²
  have : W * (W * y - u' * v') = 0 := by linear_combination (-W ^ 2) * r + W * v * cj + q * u' * ck - u' * v' * c0
  exact t2 ((mul_eq_zero.1 this).resolve_left t1)

theorem Blocks.turn {a b c : E} (h : Blocks a b c G) : Blocks b c a ![G 1, G 2, G 0] := by
  obtain ⟨n1, n2, n3, o1, o2, o3⟩ := frame_of h.1
  exact ⟨of_frame ⟨n2, n3, n1, o3, sy o1, sy o2⟩, h.2.2.1, h.2.2.2, h.2.1⟩

/-- The contacts of a base with the nine rays. -/
def Contacts (j : Fin 3 → Fin 9) (G : Fin 3 → E) : Prop := ∀ i x, ⟪toE (S x), G i⟫_ℝ = 0 ↔ x = j i

theorem contacts {j : Fin 3 → Fin 9} (inj : Function.Injective j) (B : Blocks (toE (S (j 0))) (toE (S (j 1))) (toE (S (j 2))) G) : Contacts j G := by
  have n : ∀ {i i' : Fin 3}, i ≠ i' → j i ≠ j i' := fun h e => h (inj e)
  intro i x
  fin_cases i
  · exact ⟨fun h => once (n (by decide)) (n (by decide)) (n (by decide)) B h, fun h => by rw [h]; exact B.2.1⟩
  · exact ⟨fun h => once (n (by decide)) (n (by decide)) (n (by decide)) B.turn h, fun h => by rw [h]; exact B.2.2.1⟩
  · exact ⟨fun h => once (n (by decide)) (n (by decide)) (n (by decide)) B.turn.turn h, fun h => by rw [h]; exact B.2.2.2⟩

theorem ray_zero' (x : Fin 9) (v : E) : ⟪ray (S x), v⟫_ℝ = 0 ↔ ⟪toE (S x), v⟫_ℝ = 0 := by
  unfold ray nz; rw [real_inner_smul_left, mul_eq_zero]
  exact or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 (toE_ne (S_ne x))))

/-- **A closing base has three different contacts**, one for each slot, and no other contact with the nine rays. -/
theorem closing_contacts (hG : Orthonormal ℝ G) (no : ¬Selectable X (plus G)) : ∃ j, Function.Injective j ∧ Contacts j G := by
  have h := (closing hG).1 no
  choose j hj using h
  have hj : ∀ i, ⟪toE (S (j i)), G i⟫_ℝ = 0 := fun i => (ray_zero' _ _).1 (hj i)
  have F := frame_of hG
  have inj : Function.Injective j := by
    have key : ∀ {x y z : E}, IsFrame x y z → ∀ {p q : Fin 9}, ⟪toE (S p), x⟫_ℝ = 0 → ⟪toE (S p), y⟫_ℝ = 0 → ⟪toE (S q), z⟫_ℝ = 0 → False := by
      intro x y z F p q h1 h2 h3
      refine g_ne p q ?_
      rw [frame_inner F, h1, h2, h3]; ring
    obtain ⟨n1, n2, n3, o1, o2, o3⟩ := F
    have a := hj 0; have b := hj 1; have c := hj 2
    have h01 : j 0 ≠ j 1 := fun e => key ⟨n1, n2, n3, o1, o2, o3⟩ a (by rw [e]; exact b) c
    have h02 : j 0 ≠ j 2 := fun e => key ⟨n1, n3, n2, o2, o1, sy o3⟩ a (by rw [e]; exact c) b
    have h12 : j 1 ≠ j 2 := fun e => key ⟨n2, n3, n1, o3, sy o1, sy o2⟩ b (by rw [e]; exact c) a
    intro i i' e
    fin_cases i <;> fin_cases i' <;> first | rfl | exact absurd e h01 | exact absurd e h02 | exact absurd e h12 | exact absurd e.symm h01 | exact absurd e.symm h02 | exact absurd e.symm h12
  exact ⟨j, inj, contacts inj ⟨hG, hj 0, hj 1, hj 2⟩⟩

theorem Same.zero {G H : Fin 3 → E} (h : Same G H) (v : E) (i : Fin 3) : ⟪v, G i⟫_ℝ = 0 ↔ ⟪v, H i⟫_ℝ = 0 := by
  rcases h i with e | e <;> rw [e]
  rw [inner_neg_right, neg_eq_zero]

theorem Same.symm {G H : Fin 3 → E} (h : Same G H) : Same H G := fun i => (h i).imp Eq.symm fun e => by rw [e, neg_neg]

theorem Same.trans {G H K : Fin 3 → E} (h : Same G H) (k : Same H K) : Same G K := fun i => by
  rcases h i with e | e <;> rcases k i with e' | e' <;> rw [e, e'] <;> simp

/-- The index set: a triple of the nine rays with `D > 0`, in increasing order, and one of two bases. -/
abbrev I := {t : Fin 9 × Fin 9 × Fin 9 // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ 0 < D t.1 t.2.1 t.2.2} × Bool

/-- The three rays of an index. -/
def I.j (t : I) : Fin 3 → Fin 9 := ![t.1.1.1, t.1.1.2.1, t.1.1.2.2]

theorem I.mono (t : I) : StrictMono t.j := by
  obtain ⟨⟨⟨a, b, c⟩, h1, h2, h3⟩, d⟩ := t
  have h1 : a < b := h1
  have h2 : b < c := h2
  intro i i' h
  fin_cases i <;> fin_cases i' <;> first | exact absurd h (by decide) | exact h1 | exact h2 | exact h1.trans h2

/-- **Section 3: exactly 104 bases close the example**, 64 of them without a horizontal slot.  There are 104 bases `Γ t`; each one, added to the ten bases of section 1, prevents the selection
of `X`; and every base that does so consists of the same three rays as exactly one of them. -/
theorem hundred_and_four : Fintype.card I = 104 ∧ ∃ Γ : I → Fin 3 → E, (∀ t, Orthonormal ℝ (Γ t) ∧ ¬Selectable X (plus (Γ t))) ∧
    (∀ G, Orthonormal ℝ G → ¬Selectable X (plus G) → ∃! t, ∃ π : Equiv.Perm (Fin 3), Same (G ∘ π) (Γ t)) ∧
    (∀ t, (∀ i, ⟪X, Γ t i⟫_ℝ ≠ 0) ↔ ∀ i, t.j i ≠ 4) ∧ (Finset.univ.filter fun t : I => ∀ i, t.j i ≠ 4).card = 64 := by
  refine ⟨by decide +kernel, ?_⟩
  have ex : ∀ t : {t : Fin 9 × Fin 9 × Fin 9 // t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ 0 < D t.1 t.2.1 t.2.2}, _ := fun t =>
    two_bases (g_ne t.1.1 t.1.2.1) (c := toE (S t.1.2.2)) (by rw [disc_eq]; exact_mod_cast t.2.2.2)
  choose G₁ G₂ b1 b2 ne all using ex
  let Γ : I → Fin 3 → E := fun t => bif t.2 then G₁ t.1 else G₂ t.1
  have B : ∀ t : I, Blocks (toE (S (t.j 0))) (toE (S (t.j 1))) (toE (S (t.j 2))) (Γ t) := by
    rintro ⟨t, b | b⟩
    exacts [b2 t, b1 t]
  have C : ∀ t : I, Contacts t.j (Γ t) := fun t => contacts t.mono.injective (B t)
  refine ⟨Γ, fun t => ⟨(B t).1, (closing (B t).1).2 fun i => ⟨t.j i, (ray_zero' _ _).2 ((C t i _).2 rfl)⟩⟩, fun G hG no => ?_, fun t => ?_, by decide +kernel⟩
  · obtain ⟨j, inj, hj⟩ := closing_contacts hG no
    -- put the contacts in order
    have mono : StrictMono (j ∘ Tuple.sort j) := (Tuple.monotone_sort j).strictMono_of_injective (inj.comp (Tuple.sort j).injective)
    generalize Tuple.sort j = π at mono
    have on : Orthonormal ℝ (G ∘ π) := hG.comp π π.injective
    have hB : Blocks (toE (S (j (π 0)))) (toE (S (j (π 1)))) (toE (S (j (π 2)))) (G ∘ π) := ⟨on, (hj _ _).2 rfl, (hj _ _).2 rfl, (hj _ _).2 rfl⟩
    have Dp : 0 < D (j (π 0)) (j (π 1)) (j (π 2)) := by
      have h := hB.disc_sq
      rw [disc_eq] at h
      have n := table.2.1 _ _ _ (mono (show (0 : Fin 3) < 1 by decide)).ne (mono (show (0 : Fin 3) < 2 by decide)).ne (mono (show (1 : Fin 3) < 2 by decide)).ne
      exact lt_of_le_of_ne (by exact_mod_cast h) (Ne.symm n)
    obtain ⟨t, ht⟩ : ∃ t : I, Same (G ∘ π) (Γ t) := by
      rcases all ⟨(j (π 0), j (π 1), j (π 2)), mono (show (0 : Fin 3) < 1 by decide), mono (show (1 : Fin 3) < 2 by decide), Dp⟩ _ hB with h | h
      exacts [⟨(_, true), h⟩, ⟨(_, false), h⟩]
    have read : ∀ (t : I) (π : Equiv.Perm (Fin 3)), Same (G ∘ π) (Γ t) → t.j = j ∘ π := fun t π h => funext fun i =>
      (hj (π i) _).1 ((h.zero _ i).2 ((C t i _).2 rfl))
    refine ⟨t, ⟨π, ht⟩, ?_⟩
    rintro t' ⟨π', ht'⟩
    have r := read t π ht
    have r' := read t' π' ht'
    have ππ : π' = π := by
      have m : StrictMono (π⁻¹ * π' : Equiv.Perm (Fin 3)) := by
        intro a b ab
        have h := t'.mono ab
        rw [r'] at h
        refine mono.lt_iff_lt.1 ?_
        simpa using h
      have := (by decide : ∀ ρ : Equiv.Perm (Fin 3), ρ 0 < ρ 1 → ρ 1 < ρ 2 → ρ = 1) _ (m (show (0 : Fin 3) < 1 by decide)) (m (show (1 : Fin 3) < 2 by decide))
      exact (inv_mul_eq_one.1 this).symm
    subst ππ
    have e : t'.j = t.j := by rw [r, r']
    have same : Same (Γ t') (Γ t) := ht'.symm.trans ht
    obtain ⟨⟨⟨a, b, c⟩, h⟩, d⟩ := t
    obtain ⟨⟨⟨a', b', c'⟩, h'⟩, d'⟩ := t'
    have e0 : a' = a := congrFun e 0
    have e1 : b' = b := congrFun e 1
    have e2 : c' = c := congrFun e 2
    subst e0 e1 e2
    have n := ne ⟨(a', b', c'), h⟩
    cases d <;> cases d'
    · rfl
    · exact absurd same n
    · exact absurd same.symm n
    · rfl
  · refine forall_congr' fun i => not_congr ?_
    exact (ray_zero' 4 _).trans ((C t i 4).trans eq_comm)

end FiveFurther
