import ThreeProjections.Main

/-! # The selection for three stars (064zd section 1, 064zh section 4), and the two examples -/

open scoped InnerProductSpace
open TriangleRules FourAngles MissedAngles StarsAndBases Widening Extension
open ThreeSquares hiding pr

namespace ThreeProjections

theorem arc_nz {P Q x : E} (P0 : P ≠ 0) (Q0 : Q ≠ 0) (h : Arc P Q x) : Arc (nz P) (nz Q) x := by
  obtain ⟨c, s, t, c0, s0, t0, st, e⟩ := h
  have p := norm_pos_iff.2 P0; have q := norm_pos_iff.2 Q0
  refine ⟨c, s * ‖P‖, t * ‖Q‖, c0, by positivity, by positivity, ?_, ?_⟩
  · rcases s0.eq_or_lt with r | r
    · rw [← r] at st ⊢; have := mul_pos (by linarith : 0 < t) q; linarith
    · have := mul_pos r p; have := mul_nonneg t0 q.le; linarith
  · have a : ∀ v : E, v ≠ 0 → ‖v‖ • nz v = v := fun v h => by unfold nz; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h), one_smul]
    rw [mul_smul, mul_smul, a P P0, a Q Q0, e]

theorem arc_of {P Q : E} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : 0 < s + t) : Arc P Q (s • P + t • Q) := ⟨1, s, t, one_ne_zero, hs, ht, st, by rw [one_smul]⟩

theorem Arc.smul {P Q x : E} {c : ℝ} (hc : c ≠ 0) (h : Arc P Q x) : Arc P Q (c • x) := by
  obtain ⟨d, s, t, d0, hs, ht, st, e⟩ := h
  exact ⟨c * d, s, t, mul_ne_zero hc d0, hs, ht, st, by rw [e, smul_smul]⟩

/-- The widening theorem without prescriptions, for end vectors of any length and with the inclusions tested at the ends. -/
theorem fill_of_arcs {C H : Fin 3 → E} (T : Tri C H) (P Q : Fin 3 → E) (CP : ∀ i, ⟪C i, P i⟫_ℝ = 0) (CQ : ∀ i, ⟪C i, Q i⟫_ℝ = 0) (pos : ∀ i, 0 < ⟪P i, Q i⟫_ℝ)
    (common : ∀ i j, i ≠ j → Arc (P i) (Q i) (H j)) (into : ∀ i j, i ≠ j → Arc (P j) (Q j) (proj (C j) (P i)) ∧ Arc (P j) (Q j) (proj (C j) (Q i)))
    {K : Type} (k : K → Fin 3) {a : K → Bool → E} (B : Bases (fun x => C (k x)) a) : ∃ s, Fill a s := by
  have P0 : ∀ i, P i ≠ 0 := fun i e => by have := pos i; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
  have Q0 : ∀ i, Q i ≠ 0 := fun i e => by have := pos i; rw [e, inner_zero_right] at this; exact lt_irrefl _ this
  have pos' : ∀ i, 0 < ⟪nz (P i), nz (Q i)⟫_ℝ := fun i => by
    unfold nz; rw [real_inner_smul_left, real_inner_smul_right]
    have := norm_pos_iff.2 (P0 i); have := norm_pos_iff.2 (Q0 i); have := pos i; positivity
  have nzs : ∀ i, ∀ x : E, Arc (P i) (Q i) x → Arc (nz (P i)) (nz (Q i)) x := fun i x h => arc_nz (P0 i) (Q0 i) h
  have ps : ∀ i (v : E), proj (C i) (nz v) = (‖v‖⁻¹) • proj (C i) v := fun i v => by unfold nz proj; rw [real_inner_smul_right]; module
  have diff : ∀ i j, i ≠ j → C i ≠ C j ∧ C i ≠ -C j := fun i j n => by
    constructor <;> intro e <;> have := T.dual i i <;> rw [e, if_pos rfl] at this
    · rw [T.dual, if_neg n.symm] at this; norm_num at this
    · rw [inner_neg_left, T.dual, if_neg n.symm] at this; norm_num at this
  obtain ⟨s, -, h, -⟩ := widening (A := C) (P := fun i => nz (P i)) (Q := fun i => nz (Q i)) (S := ∅) T.unit (fun i j n => ⟨T.skew i j, diff i j n⟩) (fun i => norm_nz (P0 i)) (fun i => norm_nz (Q0 i))
    (fun i => perp_nz (CP i)) (fun i => perp_nz (CQ i)) pos'
    (fun i j n h h0 o1 o2 => by
      obtain ⟨k, ik, jk⟩ : ∃ k, i ≠ k ∧ j ≠ k := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
      have e := expand T.dual n ik jk h
      rw [o1, o2, zero_smul, zero_smul, zero_add, zero_add] at e
      have c0 : ⟪C k, h⟫_ℝ ≠ 0 := fun c => h0 (by rw [e, c, zero_smul])
      rw [e]; exact nzs i _ (Arc.smul c0 (common i k ik)))
    (fun _ X hX => hX.elim)
    (fun i j n x hx => by
      obtain ⟨k, ik, jk⟩ : ∃ k, i ≠ k ∧ j ≠ k := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) i j
      exact ends_suffice (h := H k) (norm_ne_zero_iff.1 (by rw [norm_nz (P0 i)]; exact one_ne_zero)) (norm_ne_zero_iff.1 (by rw [norm_nz (Q0 i)]; exact one_ne_zero)) (pos' i)
        (norm_ne_zero_iff.1 (by rw [norm_nz (P0 j)]; exact one_ne_zero)) (norm_ne_zero_iff.1 (by rw [norm_nz (Q0 j)]; exact one_ne_zero)) (pos' j)
        (by rw [T.dual, if_neg jk]) (nzs i _ (common i k ik)) (nzs j _ (common j k jk))
        (by rw [ps]; exact Arc.smul (inv_ne_zero (norm_ne_zero_iff.2 (P0 i))) (nzs j _ (into i j n).1))
        (by rw [ps]; exact Arc.smul (inv_ne_zero (norm_ne_zero_iff.2 (Q0 i))) (nzs j _ (into i j n).2)) hx)
    k (fun x b => (B.leaf x b).1) (fun x b => (B.leaf x b).2.1) (fun x => (B x).2.2.2.2.2)
  exact ⟨s, h⟩

/-- **Without prescriptions the first check suffices** (064zd, section 1): three spanning centres whose normals have positive products. -/
theorem Tri.fill {C H : Fin 3 → E} (T : Tri C H) {K : Type} (k : K → Fin 3) {a : K → Bool → E} (B : Bases (fun x => C (k x)) a) : ∃ s, Fill a s := by
  have fix : ∀ i j, i ≠ j → proj (C i) (H j) = H j := fun i j n => by unfold proj; rw [T.dual, if_neg n, zero_smul, sub_zero]
  have L : ∀ {i j k}, i ≠ j → i ≠ k → j ≠ k → proj (C i) (H i) = (-⟪C i, C j⟫_ℝ) • H j + (-⟪C i, C k⟫_ℝ) • H k := fun {i j k} ij ik jk => by
    have e := expand T.dual ij ik jk (C i)
    unfold proj; rw [T.dual, if_pos rfl]
    nth_rw 1 [e]; rw [inner_self_one (T.unit i), real_inner_comm (C i) (C j), real_inner_comm (C i) (C k)]; module
  have lin : ∀ i (a b : ℝ) (x y : E), proj (C i) (a • x + b • y) = a • proj (C i) x + b • proj (C i) y := fun i a b x y => by
    unfold proj; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; module
  have left : ∀ {P Q : E}, Arc P Q P := fun {P Q} => ⟨1, 1, 0, one_ne_zero, zero_le_one, le_rfl, by norm_num, by module⟩
  have right : ∀ {P Q : E}, Arc P Q Q := fun {P Q} => ⟨1, 0, 1, one_ne_zero, le_rfl, zero_le_one, by norm_num, by module⟩
  have ex : ∀ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by decide
  by_cases h : ∃ x y, x ≠ y ∧ 0 < ⟪C x, C y⟫_ℝ
  · -- one positive overlap, at `x`, `y`; `z` the third centre
    obtain ⟨x, y, xy, g⟩ := h
    obtain ⟨z, xz, yz⟩ : ∃ z, x ≠ z ∧ y ≠ z := (by decide : ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k) x y
    have c1 := real_inner_comm (C x) (C y); have c2 := real_inner_comm (C x) (C z); have c3 := real_inner_comm (C y) (C z)
    have q0 : ⟪C x, C z⟫_ℝ < 0 := by
      by_contra n
      have n := lt_of_le_of_ne (not_lt.1 n) (T.skew x z).symm
      exact absurd (T.neg xy xz yz (mul_pos g n)).1 (not_lt.2 g.le)
    have r0 : ⟪C y, C z⟫_ℝ < 0 := by
      by_contra n
      have n := lt_of_le_of_ne (not_lt.1 n) (T.skew y z).symm
      exact absurd (T.neg xy.symm yz xz (by rw [c1]; exact mul_pos g n)).1 (by rw [c1]; exact not_lt.2 g.le)
    have e0 := T.cof xy xz yz
    have q1 := T.cof xz xy yz.symm; have r1 := T.cof yz xy.symm xz.symm
    rw [c3] at q1; rw [c1, c2] at r1
    have Lx := L xy xz yz; have Ly := L xy.symm yz xz; have Lz := L xz.symm yz.symm xy
    rw [c1] at Ly; rw [c2, c3] at Lz
    generalize ⟪C x, C y⟫_ℝ = p at *; generalize ⟪C x, C z⟫_ℝ = q at *; generalize ⟪C y, C z⟫_ℝ = r at *
    have q' : q ≠ 0 := q0.ne; have r' : r ≠ 0 := r0.ne
    -- the third normal in the two cones
    have zx : ∀ c d : ℝ, 0 ≤ d → 0 < c → Arc (H y) (proj (C x) (H x)) (c • H z + d • H y) := fun c d d0 c0 => by
      have : c • H z + d • H y = (c * p / -q + d) • H y + (c / -q) • proj (C x) (H x) := by rw [Lx]; match_scalars <;> field_simp <;> ring
      rw [this]
      have q2 : 0 < -q := by linarith
      exact arc_of (by positivity) (by positivity) (by positivity)
    have zy : ∀ c d : ℝ, 0 ≤ d → 0 < c → Arc (H x) (proj (C y) (H y)) (c • H z + d • H x) := fun c d d0 c0 => by
      have : c • H z + d • H x = (c * p / -r + d) • H x + (c / -r) • proj (C y) (H y) := by rw [Ly]; match_scalars <;> field_simp <;> ring
      rw [this]
      have q2 : 0 < -r := by linarith
      exact arc_of (by positivity) (by positivity) (by positivity)
    have zx1 : Arc (H y) (proj (C x) (H x)) (H z) := by have := zx 1 0 le_rfl zero_lt_one; rwa [one_smul, zero_smul, add_zero] at this
    have zy1 : Arc (H x) (proj (C y) (H y)) (H z) := by have := zy 1 0 le_rfl zero_lt_one; rwa [one_smul, zero_smul, add_zero] at this
    let P : Fin 3 → E := fun i => if i = x then H y else H x
    let Q : Fin 3 → E := fun i => if i = x then proj (C x) (H x) else if i = y then proj (C y) (H y) else H y
    have Px : P x = H y := if_pos rfl
    have Py : P y = H x := if_neg xy.symm
    have Pz : P z = H x := if_neg xz.symm
    have Qx : Q x = proj (C x) (H x) := if_pos rfl
    have Qy : Q y = proj (C y) (H y) := by change ite _ _ _ = _; rw [if_neg xy.symm, if_pos rfl]
    have Qz : Q z = H y := by change ite _ _ _ = _; rw [if_neg xz.symm, if_neg yz.symm]
    have all := ex x y z ⟨xy, xz, yz⟩
    have sw : ∀ i j, i ≠ j → ⟪H j, proj (C i) (H i)⟫_ℝ = ⟪H j, H i⟫_ℝ := fun i j n => by rw [(adj _ _ _).2, T.dual, if_neg n]; ring
    have pyLx : proj (C y) (proj (C x) (H x)) = (p * r - q) • H z + p ^ 2 • H x := by
      nth_rw 1 [Lx]; rw [lin, fix y z yz, Ly]; module
    have pxLy : proj (C x) (proj (C y) (H y)) = (p * q - r) • H z + p ^ 2 • H y := by
      nth_rw 1 [Ly]; rw [lin, fix x z xz, Lx]; module
    have pzLx : proj (C z) (proj (C x) (H x)) = (q ^ 2) • H x + (q * r - p) • H y := by
      nth_rw 1 [Lx]; rw [lin, fix z y yz.symm, Lz]; module
    have pzLy : proj (C z) (proj (C y) (H y)) = (q * r - p) • H x + (r ^ 2) • H y := by
      nth_rw 1 [Ly]; rw [lin, fix z x xz.symm, Lz]; module
    refine fill_of_arcs T P Q ?_ ?_ ?_ ?_ ?_ k B
    · intro i; rcases all i with e | e | e <;> rw [e]
      · rw [Px, T.dual, if_neg xy]
      · rw [Py, T.dual, if_neg xy.symm]
      · rw [Pz, T.dual, if_neg xz.symm]
    · intro i; rcases all i with e | e | e <;> rw [e]
      · rw [Qx]; exact perp_proj (T.unit x) _
      · rw [Qy]; exact perp_proj (T.unit y) _
      · rw [Qz, T.dual, if_neg yz.symm]
    · intro i; rcases all i with e | e | e <;> rw [e]
      · rw [Px, Qx, sw x y xy]; exact T.pos _ _
      · rw [Py, Qy, sw y x xy.symm]; exact T.pos _ _
      · rw [Pz, Qz]; exact T.pos _ _
    · intro i j n
      rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> rw [e, e'] at n ⊢
      · exact (n rfl).elim
      · rw [Px, Qx]; exact left
      · rw [Px, Qx]; exact zx1
      · rw [Py, Qy]; exact left
      · exact (n rfl).elim
      · rw [Py, Qy]; exact zy1
      · rw [Pz, Qz]; exact left
      · rw [Pz, Qz]; exact right
      · exact (n rfl).elim
    · intro i j n
      rcases all i with e | e | e <;> rcases all j with e' | e' | e' <;> rw [e, e'] at n ⊢
      · exact (n rfl).elim
      · rw [Px, Py, Qx, Qy, pyLx]; exact ⟨right, zy _ _ (sq_nonneg _) (by linarith)⟩
      · rw [Px, Pz, Qx, Qz, pzLx, fix z y yz.symm]; exact ⟨right, arc_of (sq_nonneg _) e0.le (by have := sq_nonneg q; linarith)⟩
      · rw [Px, Py, Qx, Qy, pxLy]; exact ⟨right, zx _ _ (sq_nonneg _) (by linarith)⟩
      · exact (n rfl).elim
      · rw [Py, Pz, Qy, Qz, pzLy, fix z x xz.symm]; exact ⟨left, arc_of e0.le (sq_nonneg _) (by have := sq_nonneg r; linarith)⟩
      · rw [Px, Pz, Qx, Qz, fix x y xy]; exact ⟨right, left⟩
      · rw [Py, Pz, Qy, Qz, fix y x xy.symm]; exact ⟨left, right⟩
      · exact (n rfl).elim
  · -- all overlaps negative: the cones are spanned by the normals
    push Not at h
    have ng : ∀ i j, i ≠ j → 0 < -⟪C i, C j⟫_ℝ := fun i j n => by have := lt_of_le_of_ne (h i j n) (T.skew i j); linarith
    let P : Fin 3 → E := fun i => H (i + 1)
    let Q : Fin 3 → E := fun i => H (i + 2)
    have n1 : ∀ i : Fin 3, i ≠ i + 1 ∧ i ≠ i + 2 ∧ i + 1 ≠ i + 2 := by decide
    have mem : ∀ i j, i ≠ j → Arc (P i) (Q i) (H j) := fun i j n => by
      rcases ex i (i + 1) (i + 2) (n1 i) j with e | e | e
      · exact (n e.symm).elim
      · rw [e]; exact left
      · rw [e]; exact right
    have mem' : ∀ i j, Arc (P i) (Q i) (proj (C i) (H j)) := fun i j => by
      by_cases n : i = j
      · subst n
        rw [L (n1 i).1 (n1 i).2.1 (n1 i).2.2]
        have a := ng _ _ (n1 i).1; have b := ng _ _ (n1 i).2.1
        exact arc_of a.le b.le (by linarith)
      · rw [fix i j n]; exact mem i j n
    exact fill_of_arcs T P Q (fun i => by change ⟪C i, H _⟫_ℝ = 0; rw [T.dual, if_neg (n1 i).1]) (fun i => by change ⟪C i, H _⟫_ℝ = 0; rw [T.dual, if_neg (n1 i).2.1]) (fun i => T.pos _ _) mem
      (fun i j _ => ⟨mem' j _, mem' j _⟩) k B

/-- **064zd with 064zf: the test by inner products.**  Three spanning centres that pass the first check; independent prescribed rays `S` that pass the orientation test; all words of one, two or three **different** letters positive on `S`.
Then any number of bases at the three centres can be filled, without the centres, together with `S`. -/
theorem three_stars {C H : Fin 3 → E} (T : Tri C H) {S : Set E} (SS : ∀ X ∈ S, ∀ Y ∈ S, ⟪Y, X⟫_ℝ ≠ 0) (hS : ∀ X ∈ S, Good C H X)
    (test : ∀ X ∈ S, ∀ Y ∈ S, ∀ l : List (Fin 3), l ≠ [] → l.Nodup → 0 < ⟪Y, pr C l X⟫_ℝ) {K : Type} (k : K → Fin 3) {a : K → Bool → E} (B : Bases (fun x => C (k x)) a) :
    ∃ s, Fill a s ∧ ∀ X ∈ S, ∀ x, ⟪X, a x (s x)⟫_ℝ ≠ 0 := by
  have n0 : ∀ X ∈ S, ∀ i, proj (C i) X ≠ 0 := fun X hX i e => by
    have := (T.good (hS X hX) i i).1; rw [e, inner_zero_left] at this; exact lt_irrefl _ this
  refine (exact B (fun _ _ => T.skew _ _) (fun X hX x => n0 X hX (k x)) SS (T.fill k B)).2 fun X hX Y hY l hl _ => ?_
  rw [pr_map]; exact (all_words T hS test X hX Y hY _ (by simpa using hl)).ne'

/-! ### The two examples, in whole numbers -/

/-- The inner product. -/
def dt (u v : ℤ × ℤ × ℤ) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- The projection onto `a⊥`, multiplied by `|a|²`. -/
def pz (a x : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (dt a a * x.1 - dt a x * a.1, dt a a * x.2.1 - dt a x * a.2.1, dt a a * x.2.2 - dt a x * a.2.2)

/-- **The bound three is sharp** (064zf, section 4): all products with at most two projections are positive, one with three is negative. -/
theorem sharp : let c : Fin 3 → ℤ × ℤ × ℤ := ![(-2, 1, -2), (0, -1, 1), (1, 1, 0)]; let h : Fin 3 → ℤ × ℤ × ℤ := ![(-1, 1, 1), (-2, 2, 3), (-1, 2, 2)]; let x : ℤ × ℤ × ℤ := (2, 1, 2)
    (∀ i j, dt (c i) (h j) = if i = j then 1 else 0) ∧ (∀ i j, 0 < dt (h i) (h j)) ∧ (∀ i, 0 < dt x (h i) ∧ 0 < dt x (pz (c i) (h i))) ∧ (∀ i, 0 < dt x (pz (c i) x)) ∧ (∀ i j, 0 < dt x (pz (c i) (pz (c j) x))) ∧
      dt (pz (c 2) x) (pz (c 0) (pz (c 1) x)) = -4 := by decide

/-- **Four centres differ** (064zd, section 6): all six common normals have positive products, but two projections of one of them are perpendicular. -/
theorem four_centres : let c : Fin 4 → ℤ × ℤ × ℤ := ![(1, -2, -2), (0, 1, -2), (1, -1, -1), (1, -1, 0)]
    let h : Fin 6 → ℤ × ℤ × ℤ := ![(6, 2, 1), (0, 1, -1), (2, 2, -1), (3, 2, 1), (2, 2, 1), (1, 1, 0)]; let e : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    (∀ i j, i ≠ j → dt (c i) (c j) ≠ 0) ∧ (∀ m, dt (c (e m).1) (h m) = 0 ∧ dt (c (e m).2) (h m) = 0) ∧ (∀ m n, 0 < dt (h m) (h n)) ∧ dt (pz (c 1) (h 1)) (pz (c 3) (h 1)) = 0 := by decide

end ThreeProjections
