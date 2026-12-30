import Pentagon.Checker
import Pentagon.Main

/-! Soundness of the checker. -/

open scoped InnerProductSpace

namespace Pentagon

open TriangleRules Interval Linear

/-- the ring of five vectors -/
def ringOf (a b c d e : E) : Fin 5 → E := ![a, b, c, d, e]

theorem ringOf_ring {a b c d e : E} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (ab : ⟪a, b⟫_ℝ = 0) (bc : ⟪b, c⟫_ℝ = 0) (cd : ⟪c, d⟫_ℝ = 0) (de : ⟪d, e⟫_ℝ = 0) (ea : ⟪e, a⟫_ℝ = 0) :
    IsRing (ringOf a b c d e) := by
  constructor
  · intro i; fin_cases i; exacts [ha, hb, hc, hd, he]
  · intro i; fin_cases i; exacts [ab, bc, cd, de, ea]

theorem ringOf_diag (a b c d e : E) : diag (ringOf a b c d e) = ![csq e b, csq a c, csq b d, csq c e, csq d a] := by
  funext i; fin_cases i <;> rfl

/-- the row `five` without denominators -/
theorem five_row {x : Fin 5 → ℝ} (h : Tup x) {P Q D : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hD : 0 < D) :
    let c0 : ℝ := P ^ 2 * Q ^ 2
    let c2 : ℝ := Q * (Q + D) * D ^ 2
    let c3 : ℝ := P * (P + D) * D ^ 2
    let K : ℝ := 2 * P * Q ^ 2 * D + 2 * P ^ 2 * Q * D + 3 * P * Q * D ^ 2
    2 * K + (c0 + c2 + c3) ≤ (c0 + c2 + c3 + K) * x 0 + (c3 + K) * x 1 + (c0 + c2 + K) * x 2
      + (c0 + c3 + K) * x 3 + (c2 + K) * x 4 := by
  intro c0 c2 c3 K
  have hP : (0 : ℝ) < P := by exact_mod_cast hP
  have hQ : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hD : (0 : ℝ) < D := by exact_mod_cast hD
  have t := h.tan 0 (p := P / D) (q := Q / D) (by positivity) (by positivity)
  unfold Tan at t
  rw [show (0 + 2 : Fin 5) = 2 from rfl, show (0 + 3 : Fin 5) = 3 from rfl, wt0, wt2, wt3, defect_eq] at t
  have := mul_le_mul_of_nonneg_left t (by positivity : (0 : ℝ) ≤ P ^ 2 * Q ^ 2)
  have e1 : (P : ℝ) ^ 2 * Q ^ 2 * ((2 / (P / D) + 2 / (Q / D) + 3 / (P / D * (Q / D))) *
      (2 - (x 0 + x 1 + x 2 + x 3 + x 4))) = K * (2 - (x 0 + x 1 + x 2 + x 3 + x 4)) := by
    simp only [K]; field_simp
  have e2 : ∀ u v w : ℝ, (P : ℝ) ^ 2 * Q ^ 2 * (u + (1 + 1 / (Q / D)) * v / (P / D) ^ 2 +
      (1 + 1 / (P / D)) * w / (Q / D) ^ 2) = c0 * u + c2 * v + c3 * w := by
    intro u v w; simp only [c0, c2, c3]; field_simp
  rw [e1, e2] at this
  linarith

section
variable {n : ℕ} {K : List (ℕ × ℕ)} {x : ℕ → E}
  (h0 : ∀ i < n, x i ≠ 0) (hn : ∀ e ∈ K, e.1 < n ∧ e.2 < n) (hK : ∀ e ∈ K, ⟪x e.1, x e.2⟫_ℝ = 0)

include hn hK in
theorem addAll_val {m : ℤ} : ∀ {ps : List (ℕ × ℕ × ℤ)} {t t' : Tree},
    addAll n (mask n K) m ps t = some t' → (∀ p ∈ ps, p.1 < n ∧ p.2.1 < n) ∧
      t'.val (gv n x) = t.val (gv n x) + m * (ps.map fun p => (p.2.2 : ℝ) * csq (x p.1) (x p.2.1)).sum := by
  intro ps
  induction ps with
  | nil => intro t t' h; obtain rfl := Option.some.inj h; simp
  | cons p ps ih =>
    intro t t' h
    simp only [addAll] at h
    split at h
    · next s e =>
      obtain ⟨h1, h2, h3⟩ := put_val hn hK e
      obtain ⟨h4, h5⟩ := ih h
      refine ⟨by simpa using ⟨⟨h1, h2⟩, fun a b c hab => h4 (a, b, c) hab⟩, ?_⟩
      rw [h5, h3, List.map_cons, List.sum_cons]; push_cast; ring
    · simp at h

include h0 hn hK in
theorem ring_of_joined {a b c d e : ℕ} (h : (joined n (mask n K) a b && joined n (mask n K) b c &&
    joined n (mask n K) c d && joined n (mask n K) d e && joined n (mask n K) e a) = true) :
    IsRing (ringOf (x a) (x b) (x c) (x d) (x e)) := by
  have J := fun {a b : ℕ} => joined_orth (a := a) (b := b) hn hK
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨na, nb, o1⟩ := J h1
  obtain ⟨-, nc, o2⟩ := J h2
  obtain ⟨-, nd, o3⟩ := J h3
  obtain ⟨-, ne, o4⟩ := J h4
  obtain ⟨-, -, o5⟩ := J h5
  exact ringOf_ring (h0 a na) (h0 b nb) (h0 c nc) (h0 d nd) (h0 e ne) o1 o2 o3 o4 o5

include h0 hn hK in
/-- Each row, with its multiplier, is true. -/
theorem row_le {L : Line} (h : L.fits n (mask n K) = true) (hp : ∀ p ∈ L.terms, p.1 < n ∧ p.2.1 < n) :
    (L.mult : ℝ) * (L.terms.map fun p => (p.2.2 : ℝ) * csq (x p.1) (x p.2.1)).sum ≤ L.mult * L.bound := by
  have J := fun {a b : ℕ} => joined_orth (a := a) (b := b) hn hK
  cases L with
  | old L =>
    have := line_le h0 hn hK (L := L) h (fun p hp' => hp (p.1, p.2, 1) (List.mem_map.2 ⟨p, hp', rfl⟩))
    have e : (L.right : ℝ) = L.mult * (Line.old L).bound := by
      cases L <;> simp [Linear.Line.right, Linear.Line.mult, Line.bound] <;> ring
    rw [e] at this
    refine le_trans (le_of_eq ?_) this
    simp only [Line.terms, Line.mult, List.map_map, Function.comp_def, Int.cast_one, one_mul]
  | path p a b q m =>
    simp only [Line.fits, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨np, na, o1⟩ := J h1
    obtain ⟨-, nb, o2⟩ := J h2
    obtain ⟨-, nq, o3⟩ := J h3
    have k := path _ _ _ _ (h0 p np) (h0 a na) (h0 b nb) (h0 q nq) o1 o2 o3
    refine mul_le_mul_of_nonneg_left ?_ (by simp [Line.mult])
    simp only [Line.terms, Line.bound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    nlinarith [mul_nonneg (csq_nonneg (x p) (x b)) (csq_nonneg (x a) (x q))]
  | five a b c d e P Q D m =>
    simp only [Line.fits, Bool.and_eq_true (decide _ && decide _ && decide _), Bool.and_eq_true (decide _ && decide _),
      Bool.and_eq_true (decide _), decide_eq_true_eq] at h
    obtain ⟨⟨⟨hP, hQ⟩, hD⟩, h⟩ := h
    have k := five_row (ring_of_joined h0 hn hK h).tup hP hQ hD
    rw [ringOf_diag] at k
    simp only [Matrix.cons_val] at k
    refine mul_le_mul_of_nonneg_left ?_ (by simp [Line.mult])
    simp only [Line.terms, Line.bound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linarith
  | two a b c d e a' c' d' m =>
    rw [Line.fits, Bool.and_eq_true] at h
    have r1 := (ring_of_joined h0 hn hK h.1).tup
    have r2 := (ring_of_joined h0 hn hK h.2).tup
    have k := strong_tup r1 r2 rfl
    rw [ringOf_diag, ringOf_diag, wt0, wt2, defect_eq, defect_eq] at k
    simp only [Matrix.cons_val] at k
    refine mul_le_mul_of_nonneg_left ?_ (by simp [Line.mult])
    simp only [Line.terms, Line.bound, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linarith

include h0 hn hK in
theorem run_le' : ∀ {Ls : List Line} {t t' : Tree} {r r' : ℤ},
    run n (mask n K) Ls t r = some (t', r') → t.val (gv n x) ≤ r → t'.val (gv n x) ≤ r' := by
  intro Ls
  induction Ls with
  | nil =>
    intro t t' r r' h hr
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact hr
  | cons L Ls ih =>
    intro t t' r r' h hr
    simp only [run] at h
    split_ifs at h with hf
    split at h
    · next s e =>
      obtain ⟨hp, hv⟩ := addAll_val hn hK e
      refine ih h ?_
      rw [hv]; push_cast
      exact add_le_add hr (row_le h0 hn hK hf hp)
    · simp at h

end

theorem checkSound : CheckSound := by
  rintro G C h ⟨x, h0, hK⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  split at h
  · next t r e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := run_le' h0 hn hK e (by simp [Tree.val])
    have h2 := Tree.val_nonneg (g := gv G.n x) (fun k => csq_nonneg _ _) h.1
    have h3 : (r : ℝ) < 0 := by exact_mod_cast h.2
    linarith
  · simp at h

theorem not_embeddable {G : Ring.Graph} {C : List Line} (h : check G C = true) : ¬Ring.Embeddable G :=
  fun e => checkSound G C h (placeable_of_embeddable e)

end Pentagon
