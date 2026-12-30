import Linear.Statement
import Interval.Cos

/-! RING5 and the soundness of the checker. -/

open scoped InnerProductSpace

namespace Linear

open TriangleRules Interval

theorem ring5 : Ring5 := by
  intro a b c d e ha hb hc hd he ab bc cd de ea
  have h1 := path a b c d ha hb hc hd ab bc cd
  have h2 := path b c d e hb hc hd he bc cd de
  have h3 := edge2 (v := c) ha he (by rw [real_inner_comm]; exact ea)
  rw [csq_comm a d] at h1
  rw [csq_comm b e] at h2
  rw [csq_comm c a] at h3
  rw [h1, h2]
  nlinarith [mul_nonneg (csq_nonneg b d) (sub_nonneg.2 h3)]

/-- The sum of totals times values. -/
noncomputable def Tree.val : (ℕ → ℝ) → Tree → ℝ
  | _, nil => 0
  | g, node c l r => c * g 0 + val (fun k => g (2 * k + 1)) l + val (fun k => g (2 * k + 2)) r

theorem Tree.val_parts (g : ℕ → ℝ) (t : Tree) : t.val g =
    t.top * g 0 + t.left.val (fun k => g (2 * k + 1)) + t.right.val (fun k => g (2 * k + 2)) := by
  cases t <;> simp [Tree.val, Tree.top, Tree.left, Tree.right]

theorem Tree.val_add {m : ℤ} : ∀ {f : ℕ} {g : ℕ → ℝ} {t t' : Tree} {k : ℕ},
    t.add f k m = some t' → t'.val g = t.val g + m * g k := by
  intro f
  induction f with
  | zero => intro g t t' k h; simp [Tree.add] at h
  | succ f ih =>
    intro g t t' k h
    rw [Tree.val_parts g t]
    simp only [Tree.add] at h
    split_ifs at h with h0 h1
    · obtain rfl := Option.some.inj h
      subst h0
      simp only [Tree.val]; push_cast; ring
    · split at h
      · next l e =>
        obtain rfl := Option.some.inj h
        have := ih (g := fun k => g (2 * k + 1)) e
        simp only [Tree.val, this]
        rw [show 2 * (k / 2) + 1 = k by omega]; ring
      · simp at h
    · split at h
      · next r e =>
        obtain rfl := Option.some.inj h
        have := ih (g := fun k => g (2 * k + 2)) e
        simp only [Tree.val, this]
        rw [show 2 * (k / 2 - 1) + 2 = k by omega]; ring
      · simp at h

theorem Tree.val_nonneg : ∀ {t : Tree} {g : ℕ → ℝ}, (∀ k, 0 ≤ g k) → t.nonneg = true →
    0 ≤ t.val g := by
  intro t
  induction t with
  | nil => intro g _ _; simp [Tree.val]
  | node c l r il ir =>
    intro g hg h
    simp only [Tree.nonneg, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast h.1.1
    have := mul_nonneg hc (hg 0)
    have := il (g := fun k => g (2 * k + 1)) (fun k => hg _) h.1.2
    have := ir (g := fun k => g (2 * k + 2)) (fun k => hg _) h.2
    simp only [Tree.val]; linarith

theorem key_div {n a b : ℕ} (ha : a < n) (hb : b < n) : key n a b / n = min a b := by
  have hn : 0 < n := by omega
  unfold key; split_ifs with h
  · rw [min_eq_left h, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb]; simp
  · rw [min_eq_right (by omega), Nat.add_comm, Nat.add_mul_div_right _ _ hn,
      Nat.div_eq_of_lt ha]; simp

theorem key_mod {n a b : ℕ} (ha : a < n) (hb : b < n) : key n a b % n = max a b := by
  unfold key; split_ifs with h
  · rw [max_eq_right h, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · rw [max_eq_left (by omega), Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem mask_mem {n k : ℕ} : ∀ {K : List (ℕ × ℕ)}, (mask n K).testBit k = true →
    ∃ e ∈ K, key n e.1 e.2 = k := by
  intro K
  induction K with
  | nil => intro h; simp [mask] at h
  | cons e K ih =>
    intro h
    simp only [mask, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨e, by simp, h⟩
    · obtain ⟨e', h1, h2⟩ := ih h
      exact ⟨e', by simp [h1], h2⟩

section
variable {n : ℕ} {K : List (ℕ × ℕ)} {x : ℕ → E}
  (h0 : ∀ i < n, x i ≠ 0) (hn : ∀ e ∈ K, e.1 < n ∧ e.2 < n) (hK : ∀ e ∈ K, ⟪x e.1, x e.2⟫_ℝ = 0)

include hn hK in
theorem bit_orth {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (mask n K).testBit (key n a b) = true) : ⟪x a, x b⟫_ℝ = 0 := by
  obtain ⟨e, he, hk⟩ := mask_mem h
  obtain ⟨h1, h2⟩ := hn e he
  have e1 := key_div h1 h2
  have e2 := key_mod h1 h2
  rw [hk, key_div ha hb] at e1
  rw [hk, key_mod ha hb] at e2
  have o := hK e he
  rcases (by omega : (a = e.1 ∧ b = e.2) ∨ (a = e.2 ∧ b = e.1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact o
  · rw [real_inner_comm]; exact o

include hn hK in
theorem joined_orth {a b : ℕ} (h : joined n (mask n K) a b = true) :
    a < n ∧ b < n ∧ ⟪x a, x b⟫_ℝ = 0 := by
  simp only [joined, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, bit_orth hn hK h.1.1 h.1.2 h.2⟩

/-- The value of a pair number. -/
noncomputable def gv (n : ℕ) (x : ℕ → E) (k : ℕ) : ℝ := csq (x (k / n)) (x (k % n))

theorem gv_key {a b : ℕ} (ha : a < n) (hb : b < n) : gv n x (key n a b) = csq (x a) (x b) := by
  rw [gv, key_div ha hb, key_mod ha hb]
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, csq_comm]

include hn hK in
theorem put_val {a b : ℕ} {m : ℤ} {t t' : Tree} (h : put n (mask n K) a b m t = some t') :
    a < n ∧ b < n ∧ t'.val (gv n x) = t.val (gv n x) + m * csq (x a) (x b) := by
  unfold put at h
  split_ifs at h with h1 h2
  · obtain rfl := Option.some.inj h
    exact ⟨h1.1, h1.2, by rw [csq_orth (bit_orth hn hK h1.1 h1.2 h2)]; ring⟩
  · exact ⟨h1.1, h1.2, by rw [Tree.val_add h, gv_key h1.1 h1.2]⟩

include hn hK in
theorem puts_val {m : ℤ} : ∀ {ps : List (ℕ × ℕ)} {t t' : Tree},
    puts n (mask n K) m ps t = some t' → (∀ p ∈ ps, p.1 < n ∧ p.2 < n) ∧
      t'.val (gv n x) = t.val (gv n x) + m * (ps.map fun p => csq (x p.1) (x p.2)).sum := by
  intro ps
  induction ps with
  | nil => intro t t' h; obtain rfl := Option.some.inj h; simp
  | cons p ps ih =>
    intro t t' h
    simp only [puts] at h
    split at h
    · next s e =>
      obtain ⟨h1, h2, h3⟩ := put_val hn hK e
      obtain ⟨h4, h5⟩ := ih h
      refine ⟨by simpa using ⟨⟨h1, h2⟩, fun a b hab => h4 (a, b) hab⟩, ?_⟩
      rw [h5, h3, List.map_cons, List.sum_cons]; ring
    · simp at h

include h0 hn hK in
/-- Each line is true. -/
theorem line_le {L : Line} (h : L.fits n (mask n K) = true) (hp : ∀ p ∈ L.pairs, p.1 < n ∧ p.2 < n) :
    (L.mult : ℝ) * (L.pairs.map fun p => csq (x p.1) (x p.2)).sum ≤ L.right := by
  have J := fun {a b : ℕ} => joined_orth (a := a) (b := b) hn hK
  cases L with
  | row v p y z m =>
    simp only [Line.fits, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨np, ny, o1⟩ := J h1
    obtain ⟨-, nz, o2⟩ := J h2
    obtain ⟨-, -, o3⟩ := J h3
    have nv : v < n := (hp (v, p) (by simp [Line.pairs])).1
    have := row3 (h0 v nv) (h0 p np) (h0 y ny) (h0 z nz) o1 o2 o3
    simp only [Line.pairs, Line.mult, Line.right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, ← add_assoc, this, mul_one, le_refl]
  | edge v a b m =>
    obtain ⟨na, nb, o⟩ := J h
    have := edge2 (v := x v) (h0 a na) (h0 b nb) o
    simp only [Line.pairs, Line.mult, Line.right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Int.cast_natCast]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  | ring a b c d e m =>
    simp only [Line.fits, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    obtain ⟨na, nb, o1⟩ := J h1
    obtain ⟨-, nc, o2⟩ := J h2
    obtain ⟨-, nd, o3⟩ := J h3
    obtain ⟨-, ne, o4⟩ := J h4
    obtain ⟨-, -, o5⟩ := J h5
    have := ring5 _ _ _ _ _ (h0 a na) (h0 b nb) (h0 c nc) (h0 d nd) (h0 e ne) o1 o2 o3 o4 o5
    simp only [Line.pairs, Line.mult, Line.right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat]
    nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

include h0 hn hK in
theorem run_le : ∀ {Ls : List Line} {t t' : Tree} {r r' : ℤ},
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
      obtain ⟨hp, hv⟩ := puts_val hn hK e
      refine ih h ?_
      rw [hv]; push_cast
      exact add_le_add hr (line_le h0 hn hK hf hp)
    · simp at h

end

theorem linearSound : LinearSound := by
  rintro G C h ⟨x, h0, hK⟩
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, h⟩ := h
  split at h
  · next t r e =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := run_le h0 hn hK e (by simp [Tree.val])
    have h2 := Tree.val_nonneg (g := gv G.n x) (fun k => csq_nonneg _ _) h.1
    have h3 : (r : ℝ) < 0 := by exact_mod_cast h.2
    linarith
  · simp at h

/-- Embeddable (distinct rays, coordinates) implies placeable. -/
theorem placeable_of_embeddable {G : Ring.Graph} (h : Ring.Embeddable G) : Placeable G := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i => !₂[x i 0, x i 1, x i 2], fun i hi h => hx.ne_zero i hi ?_, fun e he => ?_⟩
  · funext k
    have := congrArg (fun v : E => v k) h
    fin_cases k <;> simpa using this
  · have := hx.orth e he
    rw [inner_eq]
    simpa [dotProduct, Fin.sum_univ_three] using this

theorem linearSoundEmb : LinearSoundEmb :=
  fun G C h hG => linearSound G C h (placeable_of_embeddable hG)

end Linear
