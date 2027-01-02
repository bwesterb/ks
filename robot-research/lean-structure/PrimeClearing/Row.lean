import PrimeClearing.Rational

/-!
# A row and its consequences (math-model 110e, section 2)
-/

open PrimeRetraction Matrix

namespace PrimeClearing

/-- The length `d` is **nonsplit** at `q`: `-d` is not a square modulo `q` (so `q` does not divide `d`). -/
def Nonsplit (q : ℕ) (d : ℤ) : Prop := ¬∃ l : ℤ, (q : ℤ) ∣ l * l + d

theorem isotropic_square {p : ℤ} (hp : Prime p) {x z : Z3} (nz : ¬Dvd p z) (zz : p ∣ dot z z) (xz : p ∣ dot x z) : ∃ l : ℤ, p ∣ l * l + dot x x := by
  have cc : dot (cross x z) (cross x z) = dot x x * dot z z - dot x z ^ 2 := by simp [cross, dot]; ring
  have zc : dot z (cross x z) = 0 := by simp [cross, dot]; ring
  obtain ⟨l, hl⟩ := same_line hp nz zz (by rw [cc]; exact dvd_sub (zz.mul_left _) (dvd_pow xz two_ne_zero)) (by rw [zc]; exact dvd_zero _)
  refine ⟨l, ?_⟩
  unfold Dvd at nz; push Not at nz
  obtain ⟨k, hk⟩ := nz
  refine (hp.dvd_or_dvd (a := z k) ?_).resolve_left hk
  choose s hs using hl
  have e : ∀ i, cross x z i = l * z i + p * s i := fun i => by linarith [hs i]
  have t := triple x z x k
  have t' : cross x (cross x z) k = l * cross x z k + p * cross x s k := by
    fin_cases k
    · change x 1 * cross x z 2 - x 2 * cross x z 1 = l * (x 1 * z 2 - x 2 * z 1) + p * (x 1 * s 2 - x 2 * s 1); rw [e, e]; ring
    · change x 2 * cross x z 0 - x 0 * cross x z 2 = l * (x 2 * z 0 - x 0 * z 2) + p * (x 2 * s 0 - x 0 * s 2); rw [e, e]; ring
    · change x 0 * cross x z 1 - x 1 * cross x z 0 = l * (x 0 * z 1 - x 1 * z 0) + p * (x 0 * s 1 - x 1 * s 0); rw [e, e]; ring
  obtain ⟨m, hm⟩ := xz
  rw [t', e k, hm] at t
  exact ⟨x k * m - l * s k - cross x s k, by linear_combination t⟩

/-- Removing a common unit factor from the criterion. -/
theorem square_cancel {p : ℤ} (hp : Prime p) {n : ℕ} {N d e k : ℤ} (hN : ¬p ∣ N) (h : p ^ n ∣ k * k * d + N * N * e) : ∃ l, p ^ n ∣ l * l * d + e ∧ (p ∣ l → p ∣ k) := by
  obtain ⟨a, b, ab⟩ := (hp.coprime_iff_not_dvd.2 hN).pow_left (m := n)
  by_cases n0 : n = 0
  · subst n0; exact ⟨1, by simp, fun h => absurd (isUnit_of_dvd_one h) hp.not_unit⟩
  refine ⟨b * k, ?_, fun h => (hp.dvd_or_dvd h).resolve_left fun hb => hp.not_unit (isUnit_of_dvd_one ?_)⟩
  · have e1 : b * k * (b * k) * d + e = b * b * (k * k * d + N * N * e) + p ^ n * (a * (1 + b * N) * e) := by linear_combination (-(1 + b * N) * e) * ab
    rw [e1]; exact dvd_add (h.mul_left _) (dvd_mul_right _ _)
  · rw [← ab]; exact dvd_add ((dvd_pow_self p n0).mul_left _) (hb.mul_right _)

section two
variable {q : ℕ} (hq : q.Prime) {x y : Q3} {d e : ℤ}
include hq

/-- Two vectors, the first at level zero, as integral vectors. -/
theorem pair_model (hx : AtV q x) (xx : dq x x = d) : ∃ N : ℤ, ¬(q : ℤ) ∣ N ∧ ∃ v w : Z3, dot v v = N * N * d ∧ (∀ k, (v k : ℚ) = N * x k) ∧ (∀ k, (w k : ℚ) = N * ((q : ℚ) ^ lev q y * y k)) ∧ (0 < lev q y → ¬Dvd q w) := by
  obtain ⟨N, hN, w, hw, prim⟩ := integral_model hq ![x, y]
  have h0 : ∀ k, (w 0 k : ℚ) = N * x k := fun k => by rw [hw]; change (N : ℚ) * ((q : ℚ) ^ lev q x * x k) = _; rw [(lev_zero hq).2 hx]; ring
  refine ⟨N, hN, w 0, w 1, ?_, h0, fun k => hw 1 k, prim 1⟩
  have : ((dot (w 0) (w 0) : ℤ) : ℚ) = ((N * N * d : ℤ) : ℚ) := by unfold dot; push_cast; rw [h0, h0, h0, ← xx]; unfold dq; ring
  exact_mod_cast this

/-- **First observation**: seen from a nonsplit vector at level zero, a vector is integral when its dot product is. -/
theorem nonsplit_row (hx : AtV q x) (xx : dq x x = d) (ns : Nonsplit q d) (yy : At q (dq y y)) (xy : At q (dq x y)) : AtV q y := by
  by_contra no
  have l0 : 0 < lev q y := Nat.pos_of_ne_zero fun h => no ((lev_zero hq).1 h)
  obtain ⟨N, hN, v, w, vv, hv, hw, prim⟩ := pair_model (y := y) hq hx xx
  have hp := Nat.prime_iff_prime_int.1 hq
  have NN : ∀ {a}, At q a → At q ((N : ℚ) * N * a) := fun h => at_mul hq (at_mul hq (at_int hq N) (at_int hq N)) h
  have a1 : (q : ℤ) ^ (2 * lev q y) ∣ dot w w := dvd_of_at hq (NN yy) (by unfold dot dq; push_cast; rw [hw, hw, hw, two_mul, pow_add]; ring)
  have a2 : (q : ℤ) ^ lev q y ∣ dot v w := dvd_of_at hq (NN xy) (by unfold dot dq; push_cast; rw [hv, hv, hv, hw, hw, hw]; ring)
  obtain ⟨l, hl⟩ := isotropic_square hp (prim l0) ((dvd_pow_self _ (by omega)).trans a1) ((dvd_pow_self _ (by omega)).trans a2)
  rw [vv] at hl
  obtain ⟨m, hm, -⟩ := square_cancel hp (n := 1) (d := 1) (e := d) (k := l) hN (by simpa using hl)
  exact ns ⟨m, by simpa using hm⟩

/-- "The exact level of the other ray": the same power of `q` clears the vector and its entry in the row. -/
theorem level_of_row (hx : AtV q x) (xx : dq x x = d) (ns : Nonsplit q d) (yy : At q (dq y y)) (a : ℕ) : AtV q ((q : ℚ) ^ a • y) ↔ At q ((q : ℚ) ^ a * dq x y) := by
  have e1 : dq x ((q : ℚ) ^ a • y) = (q : ℚ) ^ a * dq x y := by unfold dq; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e2 : dq ((q : ℚ) ^ a • y) ((q : ℚ) ^ a • y) = ((q : ℚ) ^ a * (q : ℚ) ^ a) * dq y y := by unfold dq; simp only [Pi.smul_apply, smul_eq_mul]; ring
  have n := at_pow hq (at_nat hq q) a
  exact ⟨fun h => e1 ▸ at_dq hq hx h, fun h => nonsplit_row hq hx xx ns (by rw [e2]; exact at_mul hq (at_mul hq n n) yy) (by rwa [e1])⟩

/-- Writing a vector along `v` modulo `p`, with the second-order term. -/
theorem along {p : ℤ} {v w : Z3} {l : ℤ} (h : ∀ i, p ∣ w i - l * v i) : ∃ u : Z3, dot v w = l * dot v v + p * dot v u ∧ dot w w = 2 * l * dot v w - l * l * dot v v + p ^ 2 * dot u u := by
  choose u hu using h
  have e : ∀ i, w i = l * v i + p * u i := fun i => by linarith [hu i]
  refine ⟨u, ?_, ?_⟩ <;> unfold dot <;> rw [e, e, e] <;> ring

/-- **Second observation**: all rays at a right angle to a singular vector at level zero are at level zero. -/
theorem singular_row (hx : AtV q x) (xx : dq x x = d) (qd : (q : ℤ) ∣ d) (qd2 : ¬(q : ℤ) ^ 2 ∣ d) (yy : At q (dq y y)) (xy : dq x y = 0) : AtV q y := by
  by_contra no
  have l0 : 0 < lev q y := Nat.pos_of_ne_zero fun h => no ((lev_zero hq).1 h)
  obtain ⟨N, hN, v, w, vv, hv, hw, prim⟩ := pair_model (y := y) hq hx xx
  have hp := Nat.prime_iff_prime_int.1 hq
  have NN : ∀ {a}, At q a → At q ((N : ℚ) * N * a) := fun h => at_mul hq (at_mul hq (at_int hq N) (at_int hq N)) h
  have a1 : (q : ℤ) ^ 2 ∣ dot w w := (pow_dvd_pow _ (by omega)).trans (dvd_of_at hq (n := 2 * lev q y) (NN yy) (by unfold dot dq; push_cast; rw [hw, hw, hw, two_mul, pow_add]; ring))
  have a2 : dot v w = 0 := by
    have : ((dot v w : ℤ) : ℚ) = (q : ℚ) ^ lev q y * N * N * dq x y := by unfold dot dq; push_cast; rw [hv, hv, hv, hw, hw, hw]; ring
    rw [xy, mul_zero] at this; exact_mod_cast this
  have cN : ∀ {m : ℤ} {n : ℕ}, (q : ℤ) ^ n ∣ N * m → (q : ℤ) ^ n ∣ m := fun h => (((hp.coprime_iff_not_dvd.2 hN).pow_left)).dvd_of_dvd_mul_left h
  have nv : ¬Dvd q v := fun h => qd2 (by
    obtain ⟨a, ha⟩ := h 0; obtain ⟨b, hb⟩ := h 1; obtain ⟨c, hc⟩ := h 2
    refine cN (cN ?_)
    rw [← mul_assoc, ← vv]; unfold dot; rw [ha, hb, hc]; exact ⟨a * a + b * b + c * c, by ring⟩)
  obtain ⟨l, hl⟩ := same_line hp nv (by rw [vv]; exact qd.mul_left _) ((dvd_pow_self _ two_ne_zero).trans a1) (by rw [a2]; exact dvd_zero _)
  have nl : ¬(q : ℤ) ∣ l := fun h => prim l0 fun i => by
    have := dvd_add (hl i) (h.mul_right (v i)); rwa [sub_add_cancel] at this
  obtain ⟨u, -, e2⟩ := along hq hl
  rw [a2, vv] at e2
  have : (q : ℤ) ^ 2 ∣ l * (l * (N * (N * d))) := by
    rw [show l * (l * (N * (N * d))) = (q : ℤ) ^ 2 * dot u u - dot w w by linear_combination e2]; exact dvd_sub (dvd_mul_right _ _) a1
  have cl : ∀ {m : ℤ}, (q : ℤ) ^ 2 ∣ l * m → (q : ℤ) ^ 2 ∣ m := fun h => (((hp.coprime_iff_not_dvd.2 nl).pow_left)).dvd_of_dvd_mul_left h
  exact qd2 (cN (cN (cl (cl this))))

/-- A nonsplit and a singular squarefree length are never at a right angle. -/
theorem no_nonsplit_singular (hx : AtV q x) (hy : AtV q y) (xx : dq x x = d) (yy : dq y y = e) (ns : Nonsplit q d) (qe : (q : ℤ) ∣ e) (qe2 : ¬(q : ℤ) ^ 2 ∣ e) (xy : dq x y = 0) : False := by
  -- otherwise `y / q` would be integral
  have q0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hp := Nat.prime_iff_prime_int.1 hq
  obtain ⟨N, hN, v, w, vv, hv, hw, -⟩ := pair_model (y := y) hq hx xx
  rw [(lev_zero hq).2 hy] at hw
  have ww : dot w w = N * N * e := by
    have : ((dot w w : ℤ) : ℚ) = ((N * N * e : ℤ) : ℚ) := by unfold dot; push_cast; rw [hw, hw, hw, ← yy]; unfold dq; ring
    exact_mod_cast this
  have vw : dot v w = 0 := by
    have : ((dot v w : ℤ) : ℚ) = N * N * dq x y := by unfold dot dq; push_cast; rw [hv, hv, hv, hw, hw, hw]; ring
    rw [xy, mul_zero] at this; exact_mod_cast this
  by_cases nw : Dvd q w
  · obtain ⟨a, ha⟩ := nw 0; obtain ⟨b, hb⟩ := nw 1; obtain ⟨c, hc⟩ := nw 2
    have cN : ∀ {m : ℤ}, (q : ℤ) ^ 2 ∣ N * m → (q : ℤ) ^ 2 ∣ m := fun h => (((hp.coprime_iff_not_dvd.2 hN).pow_left)).dvd_of_dvd_mul_left h
    refine qe2 (cN (cN ?_))
    rw [← mul_assoc, ← ww]; unfold dot; rw [ha, hb, hc]; exact ⟨a * a + b * b + c * c, by ring⟩
  · obtain ⟨l, hl⟩ := isotropic_square hp nw (by rw [ww]; exact qe.mul_left _) (by rw [vw]; exact dvd_zero _)
    rw [vv] at hl
    obtain ⟨m, hm, -⟩ := square_cancel hp (n := 1) (d := 1) (e := d) (k := l) hN (by simpa using hl)
    exact ns ⟨m, by simpa using hm⟩

/-- Two singular squarefree lengths at a right angle: `-d e` is a square in the sense that `k ^ 2 d + e` is divisible by `q ^ 2`. -/
theorem singular_pair (hx : AtV q x) (hy : AtV q y) (xx : dq x x = d) (yy : dq y y = e) (qd : (q : ℤ) ∣ d) (qd2 : ¬(q : ℤ) ^ 2 ∣ d) (qe : (q : ℤ) ∣ e) (xy : dq x y = 0) : ∃ k : ℤ, (q : ℤ) ^ 2 ∣ k * k * d + e := by
  have hp := Nat.prime_iff_prime_int.1 hq
  obtain ⟨N, hN, v, w, vv, hv, hw, -⟩ := pair_model (y := y) hq hx xx
  rw [(lev_zero hq).2 hy] at hw
  have ww : dot w w = N * N * e := by
    have : ((dot w w : ℤ) : ℚ) = ((N * N * e : ℤ) : ℚ) := by unfold dot; push_cast; rw [hw, hw, hw, ← yy]; unfold dq; ring
    exact_mod_cast this
  have vw : dot v w = 0 := by
    have : ((dot v w : ℤ) : ℚ) = N * N * dq x y := by unfold dot dq; push_cast; rw [hv, hv, hv, hw, hw, hw]; ring
    rw [xy, mul_zero] at this; exact_mod_cast this
  have cN : ∀ {m : ℤ}, (q : ℤ) ^ 2 ∣ N * m → (q : ℤ) ^ 2 ∣ m := fun h => (((hp.coprime_iff_not_dvd.2 hN).pow_left)).dvd_of_dvd_mul_left h
  have nv : ¬Dvd q v := fun h => qd2 (by
    obtain ⟨a, ha⟩ := h 0; obtain ⟨b, hb⟩ := h 1; obtain ⟨c, hc⟩ := h 2
    refine cN (cN ?_)
    rw [← mul_assoc, ← vv]; unfold dot; rw [ha, hb, hc]; exact ⟨a * a + b * b + c * c, by ring⟩)
  obtain ⟨l, hl⟩ := same_line hp nv (by rw [vv]; exact qd.mul_left _) (by rw [ww]; exact qe.mul_left _) (by rw [vw]; exact dvd_zero _)
  obtain ⟨u, -, e2⟩ := along hq hl
  rw [vw, vv, ww] at e2
  exact ⟨l, cN (cN ⟨dot u u, by linear_combination e2⟩)⟩

end two

/-- **Third observation**: descending for a vector of largest level in a family takes all vectors at a right angle to it to level zero with it. -/
theorem descend_star {q : ℕ} (hq : q.Prime) {ι : Type} [Fintype ι] (x : ι → Q3) (o : ι) (top : ∀ i, lev q (x i) ≤ lev q (x o)) (self : ∀ i, At q (dq (x i) (x i))) :
    ∃ R, Turn q R ∧ AtV q (R *ᵥ x o) ∧ ∀ i, dq (x i) (x o) = 0 → AtV q (R *ᵥ x i) := by
  classical
  obtain ⟨R, t, h⟩ := clear_one hq (ι := {i // i = o ∨ dq (x i) (x o) = 0}) (fun i => x i.1) ⟨o, Or.inl rfl⟩ (fun i => top i.1) (fun i => self i.1) fun i => by
    rcases i.2 with e | e
    · rw [e]; exact self o
    · rw [e]; simpa using at_int hq 0
  exact ⟨R, t, h ⟨o, Or.inl rfl⟩, fun i hi => h ⟨i, Or.inr hi⟩⟩

/-- A single vector with integral length can be moved to level zero, without any hypothesis on the others. -/
theorem clear_vector {q : ℕ} (hq : q.Prime) (x : Q3) (self : At q (dq x x)) : ∃ R, Turn q R ∧ AtV q (R *ᵥ x) := by
  obtain ⟨R, t, h, -⟩ := descend_star hq (fun _ : Unit => x) () (fun _ => le_rfl) fun _ => self
  exact ⟨R, t, h⟩
end PrimeClearing
