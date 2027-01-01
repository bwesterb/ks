import FourBases.Rows
import Mathlib.LinearAlgebra.Projectivization.Basic

/-! # Four bases: a compatible choice of height at least `D` (088e) -/

open scoped InnerProductSpace
open TriangleRules ThreeSquares FourAngles MissedAngles ThreeBases TwoUses SevenApart Exchange Cutting

namespace FourBases

theorem on3 {a b c : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (ab : ⟪a, b⟫_ℝ = 0) (ac : ⟪a, c⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) : Orthonormal ℝ ![a, b, c] := by
  constructor
  · intro i; fin_cases i; exacts [ha, hb, hc]
  · intro i j ij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl ij
      | exact ab | exact ac | exact bc
      | (rw [real_inner_comm]; first | exact ab | exact ac | exact bc)

/-- **Section 1**: no base is blocked after three forced selections, if `d < D`. -/
theorem no_block3' {l : ℝ} (L : IsL l) {h : E} {d : ℝ} (dD : d < TwoUses.D l) : ∀ X y C, ¬Blocked h 3 d X y C := by
  intro X y C B
  have D2 := (par L.1 L.2.1).D2
  have D3 : d < 0.14904 := dD.trans D2
  norm_num at D3
  have nh := B.unit
  have sy : ∀ {a b : E}, ⟪a, b⟫_ℝ = 0 → ⟪b, a⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
  have sz : ∀ j, j ≠ 4 → size 3 j = 2 := fun j hj => by unfold size; rw [ite_eq_right (by omega)]
  have sz4 : size 3 4 = 3 := rfl
  have row : ∀ j, 1 ≤ j → j ≤ 3 → Orthonormal ℝ ![X j, y j 0, y j 1] := fun j j1 j2 => by
    obtain ⟨s1, s2, s3⟩ := B.sel j j1 j2
    obtain ⟨t1, t2, t3⟩ := B.two j j1 (by omega)
    exact on3 s1 t1 t2 s2 s3 t3
  have cost : ∀ j, 1 ≤ j → j ≤ 3 → 1 - ⟪h, X j⟫_ℝ ^ 2 = ⟪h, y j 0⟫_ℝ ^ 2 + ⟪h, y j 1⟫_ℝ ^ 2 := fun j j1 j2 => by
    obtain ⟨s1, s2, s3⟩ := B.sel j j1 j2
    obtain ⟨t1, t2, t3⟩ := B.two j j1 (by omega)
    have := unit_sq (a := X j) (b := y j 0) (c := y j 1) ⟨s1, t1, t2, s2, s3, t3⟩ nh
    linarith
  have n1 := (B.sel 1 le_rfl (by norm_num)).1
  have n2 := (B.sel 2 (by norm_num) (by norm_num)).1
  have n3 := (B.sel 3 (by norm_num) (by norm_num)).1
  -- the row of the first selection
  have c10 : ⟪h, y 1 0⟫_ℝ ^ 2 ≤ d := by
    rcases B.cause 1 0 le_rfl (by norm_num) (by rw [sz 1 (by norm_num)]; norm_num) with c | c
    · exact c.2
    · omega
  have c11 : ⟪h, y 1 1⟫_ℝ ^ 2 ≤ d := by
    rcases B.cause 1 1 le_rfl (by norm_num) (by rw [sz 1 (by norm_num)]; norm_num) with c | c
    · exact c.2
    · omega
  have cx : 1 - ⟪h, X 1⟫_ℝ ^ 2 ≤ 2 * d := by rw [cost 1 le_rfl (by norm_num)]; linarith
  -- the row of the second selection
  have c20 : ⟪h, y 2 0⟫_ℝ ^ 2 ≤ d ∨ ⟪X 1, y 2 0⟫_ℝ = 0 := by
    rcases B.cause 2 0 (by norm_num) (by norm_num) (by rw [sz 2 (by norm_num)]; norm_num) with c | ⟨c1, c2, c3⟩
    · exact Or.inl c.2
    · rw [show C 2 0 = 1 by omega] at c3; exact Or.inr (sy c3)
  have c21 : ⟪h, y 2 1⟫_ℝ ^ 2 ≤ d := by
    have s := B.sorted 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by rw [sz 2 (by norm_num)]; norm_num)
    have q := B.cause 2 0 (by norm_num) (by norm_num) (by rw [sz 2 (by norm_num)]; norm_num)
    rcases B.cause 2 1 (by norm_num) (by norm_num) (by rw [sz 2 (by norm_num)]; norm_num) with c | c
    · exact c.2
    · omega
  have lx : ∀ {v : E}, ‖v‖ = 1 → ⟪v, X 1⟫_ℝ = 0 → ⟪h, v⟫_ℝ ^ 2 ≤ 2 * d := fun nv o => (MissedAngles.height_le n1 nv nh (sy o)).trans cx
  have cy : 1 - ⟪h, X 2⟫_ℝ ^ 2 ≤ 3 * d := by
    rw [cost 2 (by norm_num) (by norm_num)]
    rcases c20 with c | c
    · linarith [B.d_nonneg]
    · linarith [lx (B.two 2 (by norm_num) (by norm_num)).1 (sy c)]
  have ly : ∀ {v : E}, ‖v‖ = 1 → ⟪v, X 2⟫_ℝ = 0 → ⟪h, v⟫_ℝ ^ 2 ≤ 3 * d := fun nv o => (MissedAngles.height_le n2 nv nh (sy o)).trans cy
  -- the row of the third selection
  have r3 : Row h d (X 1) (X 2) (y 3 0) (y 3 1) := by
    have s := B.sorted 3 0 1 (by norm_num) (by norm_num) (by norm_num) (by rw [sz 3 (by norm_num)]; norm_num)
    rcases B.cause 3 0 (by norm_num) (by norm_num) (by rw [sz 3 (by norm_num)]; norm_num) with a | ⟨a1, a2, a3⟩ <;>
      rcases B.cause 3 1 (by norm_num) (by norm_num) (by rw [sz 3 (by norm_num)]; norm_num) with b | ⟨b1, b2, b3⟩
    · exact Or.inl ⟨a.2, b.2⟩
    · omega
    · rcases (by omega : C 3 0 = 1 ∨ C 3 0 = 2) with e | e <;> rw [e] at a3
      · exact Or.inr (Or.inl ⟨sy a3, b.2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨sy a3, b.2⟩))
    · rw [show C 3 0 = 1 by omega] at a3; rw [show C 3 1 = 2 by omega] at b3
      exact Or.inr (Or.inr (Or.inr ⟨sy a3, sy b3⟩))
  -- the blocked base
  obtain ⟨u0, u1, u01⟩ := B.two 4 (by norm_num) le_rfl
  obtain ⟨u2, u02, u12⟩ := B.third
  norm_num at u2 u02 u12
  have sum := unit_sq (a := y 4 0) (b := y 4 1) (c := y 4 2) ⟨u0, u1, u2, u01, u02, u12⟩ nh
  have d0 := B.d_nonneg
  have fin : ∀ {a b c : E}, Orthonormal ℝ ![a, b, c] → ⟪a, X 3⟫_ℝ = 0 → Row h d (X 1) (X 2) b c → False := fun {a b c} o z r =>
    rows L B.d_nonneg dD nh n1 (row 2 (by norm_num) (by norm_num)) (row 3 (by norm_num) (by norm_num)) o cx c21 c20 (sy z) r3 r
  have s01 := B.sorted 4 0 1 (by norm_num) le_rfl (by norm_num) (by rw [sz4]; norm_num)
  have s12 := B.sorted 4 1 2 (by norm_num) le_rfl (by norm_num) (by rw [sz4]; norm_num)
  have three : ∀ {n : ℕ}, 1 ≤ n → n < 4 → n = 1 ∨ n = 2 ∨ n = 3 := fun _ _ => by omega
  rcases B.cause 4 0 (by norm_num) le_rfl (by rw [sz4]; norm_num) with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
    rcases B.cause 4 1 (by norm_num) le_rfl (by rw [sz4]; norm_num) with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ <;>
    rcases B.cause 4 2 (by norm_num) le_rfl (by rw [sz4]; norm_num) with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩
  · linarith
  · omega
  · omega
  · omega
  · rcases three a1 a2 with e | e | e <;> rw [e] at a3
    · linarith [lx u0 a3]
    · linarith [ly u0 a3]
    · exact fin (on3 u0 u1 u2 u01 u02 u12) a3 (Or.inl ⟨b2, c2⟩)
  · omega
  · rcases (by omega : C 4 0 = 1 ∧ C 4 1 = 2 ∨ C 4 0 = 1 ∧ C 4 1 = 3 ∨ C 4 0 = 2 ∧ C 4 1 = 3) with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e] at a3 <;> rw [e'] at b3
    · linarith [lx u0 a3, ly u1 b3]
    · exact fin (on3 u1 u0 u2 (sy u01) u12 u02) b3 (Or.inr (Or.inl ⟨sy a3, c2⟩))
    · exact fin (on3 u1 u0 u2 (sy u01) u12 u02) b3 (Or.inr (Or.inr (Or.inl ⟨sy a3, c2⟩)))
  · rw [show C 4 0 = 1 by omega] at a3; rw [show C 4 1 = 2 by omega] at b3; rw [show C 4 2 = 3 by omega] at c3
    exact fin (on3 u2 u0 u1 (sy u02) (sy u12) u01) c3 (Or.inr (Or.inr (Or.inr ⟨sy a3, sy b3⟩)))

/-- **Four bases leave every margin below `D`** (for lists of bases in any system of rays; compare `SevenApart.margin_four`: 149/1000). -/
theorem margin_four' {l : ℝ} (L : IsL l) {d : ℝ} (d0 : 0 ≤ d) (dD : d < TwoUses.D l) : Margin 4 d := by
  have D2 := (par L.1 L.2.1).D2
  have D3 : d < 0.14904 := dD.trans D2
  norm_num at D3
  refine margin_small (by norm_num) d0 fun k hk v => ?_
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · exact no_block0 (by linarith)
  · exact no_block1 (by linarith)
  · exact no_block2 (by linarith)
  · exact no_block3' L dD

/-- From lists of bases in a system of rays to bases given by unit vectors. -/
theorem strict_of_margin {m : ℕ} {d : ℝ} (M : Margin m d) {h : E} (nh : ‖h‖ = 1) {F : Fin m → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) : StrictChoice h d F := by
  classical
  have n0 : ∀ k i, F k i ≠ 0 := fun k i => (hF k).ne_zero i
  let P : Fin m → Fin 3 → Projectivization ℝ E := fun k i => Projectivization.mk ℝ (F k i) (n0 k i)
  have rp : ∀ k i, ∃ a : ℝ, a ≠ 0 ∧ (P k i).rep = a • F k i := fun k i => by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ (F k i) (n0 k i)
    exact ⟨a, a.ne_zero, ha.symm⟩
  have hx : IsRays (fun v : Projectivization ℝ E => v.rep) := by
    refine ⟨fun v => v.rep_nonzero, fun v w vw r e => vw ?_⟩
    have r0 : r ≠ 0 := by rintro rfl; rw [zero_smul] at e; exact w.rep_nonzero e
    rw [← v.mk_rep, ← w.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨r⁻¹, by rw [e, smul_smul, inv_mul_cancel₀ r0, one_smul]⟩
  have orth : ∀ k i j, i ≠ j → ⟪(P k i).rep, (P k j).rep⟫_ℝ = 0 := fun k i j ij => by
    obtain ⟨a, -, ha⟩ := rp k i; obtain ⟨b, -, hb⟩ := rp k j
    rw [ha, hb, real_inner_smul_left, real_inner_smul_right, (hF k).2 ij, mul_zero, mul_zero]
  have inj : ∀ k, Function.Injective (P k) := fun k i j e => by
    by_contra ij
    have := orth k i j ij
    rw [e] at this; exact (P k j).rep_nonzero (inner_self_eq_zero.1 this)
  obtain ⟨c, c1, c2, c3⟩ := M _ (fun v : Projectivization ℝ E => v.rep) h (Finset.univ.image fun k => Finset.univ.image (P k)) hx (by rintro rfl; norm_num at nh) (by
    intro t ht
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ht
    refine ⟨?_, by rw [Finset.card_image_of_injective _ (inj k)]; rfl⟩
    intro a ha b hb ab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
    exact ⟨ab, orth k i j fun e => ab (by rw [e])⟩) (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
  have ex : ∀ k, ∃ i, P k i ∈ c := fun k => by
    obtain ⟨a, ha, hc⟩ := c2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨i, hc⟩
  choose s hs using ex
  refine ⟨s, fun k => ?_, fun k j o => ?_⟩
  · have := c3 _ (hs k)
    obtain ⟨a, a0, ha⟩ := rp k (s k)
    rw [ha] at this
    unfold ThreeSquares.cosSq at this
    rw [nh, norm_smul, (hF k).1, real_inner_smul_right, mul_one, one_pow, one_mul, mul_pow, Real.norm_eq_abs, sq_abs, mul_comm, mul_div_assoc, div_self (pow_ne_zero 2 a0), mul_one] at this
    exact this
  · obtain ⟨a, -, ha⟩ := rp k (s k); obtain ⟨b, -, hb⟩ := rp j (s j)
    have z : ⟪(P k (s k)).rep, (P j (s j)).rep⟫_ℝ = 0 := by rw [ha, hb, real_inner_smul_left, real_inner_smul_right, o, mul_zero, mul_zero]
    by_cases e : P k (s k) = P j (s j)
    · rw [e] at z; exact (P j (s j)).rep_nonzero (inner_self_eq_zero.1 z)
    · exact c1 _ (hs k) _ (hs j) e z

/-- There are only finitely many choices, so the margin `D` itself is reached. -/
theorem choice_of_margins {m : ℕ} {D : ℝ} (D0 : 0 < D) (M : ∀ d, 0 ≤ d → d < D → Margin m d) {h : E} (nh : ‖h‖ = 1) {F : Fin m → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) :
    Choice h D F := by
  classical
  by_contra no
  have ex : ∀ c : Fin m → Fin 3, ∃ δ, δ < D ∧ ((∀ k l, ⟪F k (c k), F l (c l)⟫_ℝ ≠ 0) → ∃ k, ⟪h, F k (c k)⟫_ℝ ^ 2 ≤ δ) := by
    intro c
    by_cases hc : ∀ k l, ⟪F k (c k), F l (c l)⟫_ℝ ≠ 0
    · have : ∃ k, ⟪h, F k (c k)⟫_ℝ ^ 2 < D := by
        by_contra n; push Not at n; exact no ⟨c, n, hc⟩
      obtain ⟨k, hk⟩ := this
      exact ⟨_, hk, fun _ => ⟨k, le_rfl⟩⟩
    · exact ⟨0, D0, fun h => absurd h hc⟩
  choose δ h1 h2 using ex
  have ne : (Finset.univ : Finset (Fin m → Fin 3)).Nonempty := Finset.univ_nonempty
  have lt : max (Finset.univ.sup' ne δ) 0 < D := max_lt ((Finset.sup'_lt_iff ne).2 fun c _ => h1 c) D0
  obtain ⟨c, c1, c2⟩ := strict_of_margin (M _ (le_max_right _ _) lt) nh hF
  obtain ⟨k, hk⟩ := h2 c c2
  have := (Finset.le_sup' δ (Finset.mem_univ c)).trans (le_max_left _ 0)
  linarith [c1 k]

/-- **Theorem of 088e.**  For any four bases and any pole there is a compatible choice of rays of height at least `D = 0.14903307...`. -/
theorem four_bases_choice {l : ℝ} (L : IsL l) {h : E} (nh : ‖h‖ = 1) {F : Fin 4 → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) : Choice h (TwoUses.D l) F := by
  have D1 := (par L.1 L.2.1).D1
  exact choice_of_margins (lt_trans (by norm_num) D1) (fun d d0 dD => margin_four' L d0 dD) nh hF

/-- **Every selection in the open cap `sin² ρ < D` can be extended to any four bases.** -/
theorem cap_extends {l : ℝ} (L : IsL l) {h : E} (nh : ‖h‖ = 1) {S : Set E} (hS : S ⊆ cap h (TwoUses.D l)) {F : Fin 4 → Fin 3 → E} (hF : ∀ k, Orthonormal ℝ (F k)) : Extends S F := by
  obtain ⟨c, c1, c2⟩ := (extends_cap nh hF).2 (four_bases_choice L nh hF)
  exact ⟨c, fun k s hs => c1 k s (hS hs), c2⟩

/-- **In an uncolourable system** every set of rays in such a cap misses at least five bases. -/
theorem cap_misses_five {V : Type} {x : V → E} {F : Finset (Finset V)} (H : SharedRays.System x F) {S : Finset V} {l : ℝ} (L : IsL l) {h : E} (nh : ‖h‖ = 1)
    (hS : ∀ a ∈ S, 1 - TwoUses.D l < ⟪h, nz (x a)⟫_ℝ ^ 2) : 5 ≤ (SharedRays.missed F S).card := by
  have D2 := (par L.1 L.2.1).D2
  norm_num at D2
  have sel : SharedRays.Sel x S := by
    intro a ha b hb n o
    have := MissedAngles.height_le (norm_nz (H.rays.ne_zero a)) (norm_nz (H.rays.ne_zero b)) nh (inner_nz_zero o)
    linarith [hS a ha, hS b hb]
  by_contra c
  obtain ⟨T, hT, cov⟩ := list_of (missed_nonempty H sel) (by omega : _ ≤ 4)
  obtain ⟨G, hG, no⟩ := not_extends H sel T hT cov
  refine no (cap_extends L nh ?_ hG)
  rintro v ⟨a, ha, rfl⟩
  exact ⟨norm_nz (H.rays.ne_zero a), hS a ha⟩

/-! ### Sharpness (section 4) -/

/-- If the two other slots of the base of `x`, `v₁`, `v₂` and `w` are excluded, nothing is left. -/
theorem blocked_choice {h x : E} {f g e k : Fin 3 → E} (C : Config h x f g e) (kx : k 0 = x) {c : Fin 4 → Fin 3}
    (ok : ∀ i j, ⟪(![k, f, g, e] : Fin 4 → Fin 3 → E) i (c i), (![k, f, g, e] : Fin 4 → Fin 3 → E) j (c j)⟫_ℝ ≠ 0)
    (k1 : c 0 ≠ 1) (k2 : c 0 ≠ 2) (f1 : c 1 ≠ 1) (g1 : c 2 ≠ 1) (e2 : c 3 ≠ 2) : False := by
  have third : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have a0 : c 0 = 0 := by rcases third (c 0) with e | e | e; exacts [e, absurd e k1, absurd e k2]
  have a1 : c 1 = 2 := by
    rcases third (c 1) with e | e | e
    · have := ok 0 1; rw [a0, e] at this
      exact absurd (show ⟪k 0, f 0⟫_ℝ = 0 by rw [kx]; exact C.xn) this
    · exact absurd e f1
    · exact e
  have a2 : c 2 = 2 := by
    rcases third (c 2) with e | e | e
    · have := ok 0 2; rw [a0, e] at this
      exact absurd (show ⟪k 0, g 0⟫_ℝ = 0 by rw [kx]; exact C.xn') this
    · exact absurd e g1
    · exact e
  rcases third (c 3) with e | e | e
  · have := ok 1 3; rw [a1, e] at this; exact this C.yu
  · have := ok 2 3; rw [a2, e] at this; exact this C.yu'
  · exact e2 e

/-- **The constant is best possible**: four bases and a pole without a compatible choice of heights above `D`. -/
theorem sharp {l : ℝ} (L : IsL l) : ∃ (h : E) (F : Fin 4 → Fin 3 → E), ‖h‖ = 1 ∧ (∀ k, Orthonormal ℝ (F k)) ∧ ¬StrictChoice h (TwoUses.D l) F := by
  obtain ⟨h, x, f, g, e, k, C, -, hf, hg, he, ok, kx, k1, k2⟩ := attained L
  refine ⟨h, ![k, f, g, e], C.nh, fun i => by fin_cases i; exacts [ok, C.hf, C.hg, C.he], ?_⟩
  rintro ⟨c, c1, c2⟩
  refine blocked_choice C kx c2 ?_ ?_ ?_ ?_ ?_ <;> intro z
  · have := c1 0; rw [z] at this; exact absurd k1 (ne_of_gt this)
  · have := c1 0; rw [z] at this; exact absurd k2 (ne_of_gt this)
  · have := c1 1; rw [z] at this; exact absurd hf (ne_of_gt this)
  · have := c1 2; rw [z] at this; exact absurd hg (ne_of_gt this)
  · have := c1 3; rw [z] at this; exact absurd he (ne_of_gt this)

/-- **The closed cap fails for extension**: five rays (at most) of height exactly `1 - D`, no two at a right angle, and four bases to which they cannot be extended. -/
theorem closed_cap_fails {l : ℝ} (L : IsL l) : ∃ (h : E) (S : Set E) (F : Fin 4 → Fin 3 → E), ‖h‖ = 1 ∧ S.ncard ≤ 5 ∧
    (∀ s ∈ S, ‖s‖ = 1 ∧ ⟪h, s⟫_ℝ ^ 2 = 1 - TwoUses.D l) ∧ (∀ a ∈ S, ∀ b ∈ S, ⟪a, b⟫_ℝ ≠ 0) ∧ (∀ k, Orthonormal ℝ (F k)) ∧ ¬Extends S F := by
  have D2 := (par L.1 L.2.1).D2
  norm_num at D2
  obtain ⟨h, x, f, g, e, k, C, -, hf, hg, he, ok, kx, k1, k2⟩ := attained L
  have pr : ∀ {v : E}, ‖v‖ = 1 → ⟪h, v⟫_ℝ ^ 2 = TwoUses.D l → ∃ p : E, ‖p‖ = 1 ∧ ⟪p, v⟫_ℝ = 0 ∧ ⟪h, p⟫_ℝ ^ 2 = 1 - TwoUses.D l := fun nv e => by
    obtain ⟨p, a, b, c⟩ := avail_cap.project C.nh nv
    exact ⟨p, a, b, by rw [c, e]⟩
  obtain ⟨p1, n1, o1, q1⟩ := pr (ok.1 1) k1
  obtain ⟨p2, n2, o2, q2⟩ := pr (ok.1 2) k2
  obtain ⟨p3, n3, o3, q3⟩ := pr (C.hf.1 1) hf
  obtain ⟨p4, n4, o4, q4⟩ := pr (C.hg.1 1) hg
  obtain ⟨p5, n5, o5, q5⟩ := pr (C.he.1 2) he
  have all : ∀ a ∈ ({p1, p2, p3, p4, p5} : Set E), ‖a‖ = 1 ∧ ⟪h, a⟫_ℝ ^ 2 = 1 - TwoUses.D l := by
    rintro a (rfl | rfl | rfl | rfl | rfl); exacts [⟨n1, q1⟩, ⟨n2, q2⟩, ⟨n3, q3⟩, ⟨n4, q4⟩, ⟨n5, q5⟩]
  refine ⟨h, {p1, p2, p3, p4, p5}, ![k, f, g, e], C.nh, ?_, all, fun a ha b hb o => ?_, fun i => by fin_cases i; exacts [ok, C.hf, C.hg, C.he], ?_⟩
  · classical
    have : ({p1, p2, p3, p4, p5} : Set E) = (({p1, p2, p3, p4, p5} : Finset E) : Set E) := by simp
    rw [this, Set.ncard_coe_finset]; exact Finset.card_le_five
  · have := MissedAngles.height_le (all a ha).1 (all b hb).1 C.nh o
    rw [(all a ha).2, (all b hb).2] at this
    linarith
  · rintro ⟨c, c1, c2⟩
    refine blocked_choice C kx c2 ?_ ?_ ?_ ?_ ?_ <;> intro z
    · have := c1 0 p1 (by simp); rw [z] at this; exact absurd o1 this
    · have := c1 0 p2 (by simp); rw [z] at this; exact absurd o2 this
    · have := c1 1 p3 (by simp); rw [z] at this; exact absurd o3 this
    · have := c1 2 p4 (by simp); rw [z] at this; exact absurd o4 this
    · have := c1 3 p5 (by simp); rw [z] at this; exact absurd o5 this

end FourBases
