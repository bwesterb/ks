import ExceptionalProducts.Main
import ExceptionalProducts.CKData
/-!
# 31 rays: either the actual system of Conway and Kochen in its standard frame, or relation (1)

If the image with all splits 1/2 is the Conway-Kochen system, the original system has the same 71 right angles (each is indispensable) and
the same zeros of the coordinates; the axes are among the 31 rays, and the coordinates follow (13 rays of math-model 035, then 18 common
perpendiculars).
-/

open scoped InnerProductSpace
open TriangleRules EqualProducts

namespace ExceptionalProducts

def ckd (k l : Fin 31) : ℤ := ck31 k 0 * ck31 l 0 + ck31 k 1 * ck31 l 1 + ck31 k 2 * ck31 l 2

theorem edges_all : ∀ k l : Fin 31, k < l → ckd k l = 0 → ∃ m, (k.val, l.val, m) ∈ ckEdges := by
  have : ∀ k l : Fin 31, k < l → ckd k l = 0 → ckEdges.any (fun e => e.1 == k.val && e.2.1 == l.val) = true := by decide +kernel
  intro k l h h0
  obtain ⟨⟨a, b, m⟩, h1, h2⟩ := List.any_eq_true.1 (this k l h h0)
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact ⟨m, by rw [← h2.1, ← h2.2]; exact h1⟩

theorem bases_all : ∀ k l m : Fin 31, k < l → l < m → ckd k l = 0 → ckd k m = 0 → ckd l m = 0 → (k.val, l.val, m.val) ∈ ckBases := by
  decide +kernel

/-- Each set of the table: the two ends of its right angle are the only two orthogonal members, and each base that does not contain both ends
has a member. -/
theorem masks_ok : ∀ e ∈ ckEdges, (∀ f ∈ ckEdges, e.2.2.testBit f.1 = true → e.2.2.testBit f.2.1 = true → f.1 = e.1 ∧ f.2.1 = e.2.1) ∧
    ∀ t ∈ ckBases, e.2.2.testBit t.1 = true ∨ e.2.2.testBit t.2.1 = true ∨ e.2.2.testBit t.2.2 = true ∨
      ((e.1 = t.1 ∨ e.1 = t.2.1 ∨ e.1 = t.2.2) ∧ (e.2.1 = t.1 ∨ e.2.1 = t.2.1 ∨ e.2.1 = t.2.2)) := by
  decide +kernel

theorem edges_count : ckEdges.length = 71 ∧ ckEdges.Nodup ∧ ckBases.length = 17 := by decide +kernel

theorem ckd_comm (k l : Fin 31) : ckd k l = ckd l k := by unfold ckd; ring

/-- **All 71 right angles are indispensable**: a Kochen-Specker system on 31 rays all of whose right angles are among those of Conway and
Kochen has all of them. -/
theorem all_edges {z : Fin 31 → E} (hz : IsKS z) (h : ∀ k l, ⟪z k, z l⟫_ℝ = 0 → ckd k l = 0) : ∀ k l, ckd k l = 0 → ⟪z k, z l⟫_ℝ = 0 := by
  have self : ∀ k : Fin 31, ckd k k ≠ 0 := by decide +kernel
  have main : ∀ k l : Fin 31, k < l → ckd k l = 0 → ⟪z k, z l⟫_ℝ = 0 := by
    intro k l lt h0
    by_contra no
    obtain ⟨m, hm⟩ := edges_all k l lt h0
    obtain ⟨m1, m2⟩ := masks_ok _ hm
    have pair : ∀ a b : Fin 31, a < b → m.testBit a = true → m.testBit b = true → ⟪z a, z b⟫_ℝ ≠ 0 := by
      intro a b ab ha hb o
      obtain ⟨m', h'⟩ := edges_all a b ab (h a b o)
      obtain ⟨e1, e2⟩ := m1 _ h' ha hb
      have e1 : a = k := Fin.ext e1
      have e2 : b = l := Fin.ext e2
      rw [e1, e2] at o; exact no o
    obtain ⟨u, v, w, uv, uw, vw, o1, o2, o3, n1, n2, n3⟩ := hz.uncolourable {a | m.testBit a = true} fun a ha b hb ne o => by
      rcases lt_or_gt_of_ne ne with q | q
      · exact pair a b q ha hb o
      · exact pair b a q hb ha (by rw [real_inner_comm]; exact o)
    have tri : ∀ u v w : Fin 31, u < v → v < w → ⟪z u, z v⟫_ℝ = 0 → ⟪z u, z w⟫_ℝ = 0 → ⟪z v, z w⟫_ℝ = 0 →
        ¬m.testBit u = true → ¬m.testBit v = true → ¬m.testBit w = true → False := by
      intro u v w uv vw o1 o2 o3 n1 n2 n3
      have t := bases_all u v w uv vw (h _ _ o1) (h _ _ o2) (h _ _ o3)
      have no' : ⟪z l, z k⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact no
      rcases m2 _ t with h | h | h | ⟨h1, h2⟩
      · exact n1 h
      · exact n2 h
      · exact n3 h
      · simp only [Fin.val_inj] at h1 h2
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
          first | exact lt_irrefl _ lt | exact no o1 | exact no o2 | exact no o3 | exact no' o1 | exact no' o2 | exact no' o3
    have n1 : ¬m.testBit u = true := n1
    have n2 : ¬m.testBit v = true := n2
    have n3 : ¬m.testBit w = true := n3
    have c : ∀ {a b}, ⟪z a, z b⟫_ℝ = 0 → ⟪z b, z a⟫_ℝ = 0 := fun h => by rw [real_inner_comm]; exact h
    rcases lt_or_gt_of_ne uv with a | a <;> rcases lt_or_gt_of_ne uw with b | b <;> rcases lt_or_gt_of_ne vw with d | d
    · exact tri u v w a d o1 o2 o3 n1 n2 n3
    · exact tri u w v b d o2 o1 (c o3) n1 n3 n2
    · exact absurd (a.trans d) (not_lt.2 b.le)
    · exact tri w u v b a (c o2) (c o3) o1 n3 n1 n2
    · exact tri v u w a b (c o1) o3 o2 n2 n1 n3
    · exact absurd (b.trans d) (not_lt.2 a.le)
    · exact tri v w u d b o3 (c o1) (c o2) n2 n3 n1
    · exact tri w v u d a (c o3) (c o2) (c o1) n3 n2 n1
  intro k l h0
  rcases lt_trichotomy k l with q | q | q
  · exact main k l q h0
  · subst q; exact absurd h0 (self k)
  · rw [real_inner_comm]; exact main l k q (by rw [ckd_comm]; exact h0)

/-! ### The coordinates -/

/-- A vector orthogonal to `u` and `v` is a multiple of a nonzero cross product. -/
theorem cross_par {w u v n : R3} (h1 : dot w u = 0) (h2 : dot w v = 0) (n0 : n 0 = u 1 * v 2 - u 2 * v 1) (n1 : n 1 = u 2 * v 0 - u 0 * v 2)
    (n2 : n 2 = u 0 * v 1 - u 1 * v 0) (hn : n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0) : ∃ t : ℝ, ∀ i, w i = t * n i := by
  unfold dot at h1 h2
  have c01 : w 0 * n 1 = w 1 * n 0 := by rw [n0, n1]; linear_combination v 2 * (-h1) + u 2 * h2
  have c02 : w 0 * n 2 = w 2 * n 0 := by rw [n0, n2]; linear_combination v 1 * h1 - u 1 * h2
  have c12 : w 1 * n 2 = w 2 * n 1 := by rw [n1, n2]; linear_combination v 0 * (-h1) + u 0 * h2
  rcases hn with h | h | h
  · refine ⟨w 0 / n 0, fun i => ?_⟩; fin_cases i <;> field_simp <;> simp <;> linarith
  · refine ⟨w 1 / n 1, fun i => ?_⟩; fin_cases i <;> field_simp <;> simp <;> linarith
  · refine ⟨w 2 / n 2, fun i => ?_⟩; fin_cases i <;> field_simp <;> simp <;> linarith

theorem steps_ok : ∀ s ∈ ckSteps, s.2.2.2 ≠ 0 ∧ ckd s.1 s.2.1 = 0 ∧ ckd s.1 s.2.2.1 = 0 ∧
    ck31 s.2.1 1 * ck31 s.2.2.1 2 - ck31 s.2.1 2 * ck31 s.2.2.1 1 = s.2.2.2 * ck31 s.1 0 ∧
    ck31 s.2.1 2 * ck31 s.2.2.1 0 - ck31 s.2.1 0 * ck31 s.2.2.1 2 = s.2.2.2 * ck31 s.1 1 ∧
    ck31 s.2.1 0 * ck31 s.2.2.1 1 - ck31 s.2.1 1 * ck31 s.2.2.1 0 = s.2.2.2 * ck31 s.1 2 := by decide +kernel

/-- Carry out the steps, starting with the rays in `K`; stop at a step that uses a ray not yet found. -/
def close : List (Fin 31) → List (Fin 31 × Fin 31 × Fin 31 × ℤ) → List (Fin 31)
  | K, [] => K
  | K, s :: S => if s.2.1 ∈ K ∧ s.2.2.1 ∈ K then close (s.1 :: K) S else K

theorem close_all : ∀ k, k ∈ close [15, 3, 0, 8] ckSteps := by decide +kernel

theorem close_ind {P : Fin 31 → Prop} : ∀ (S : List (Fin 31 × Fin 31 × Fin 31 × ℤ)) (K : List (Fin 31)), (∀ k ∈ K, P k) →
    (∀ s ∈ S, P s.2.1 → P s.2.2.1 → P s.1) → ∀ k ∈ close K S, P k
  | [], _, h, _ => h
  | s :: S, K, h, hs => by
    unfold close
    split_ifs with c
    · refine close_ind S _ (fun k hk => ?_) fun t ht => hs t (List.mem_cons_of_mem _ ht)
      rcases List.mem_cons.1 hk with rfl | hk
      · exact hs s List.mem_cons_self (h _ c.1) (h _ c.2)
      · exact h k hk
    · exact h

theorem ck_nonzero : ∀ k : Fin 31, ck31 k 0 ≠ 0 ∨ ck31 k 1 ≠ 0 ∨ ck31 k 2 ≠ 0 := by decide +kernel

/-- **One common perpendicular**, for vectors with the 71 right angles; coincidences allowed. -/
theorem common {y : Fin 31 → R3} (hn : ∀ k, y k ≠ 0) (ho : ∀ k l, ckd k l = 0 → dot (y k) (y l) = 0)
    (k i j : Fin 31) (u v n : R3) (s t : ℝ) (o1 : ckd k i = 0) (o2 : ckd k j = 0) (s0 : s ≠ 0) (t0 : t ≠ 0) (hi : ∀ l, y i l = s * u l)
    (hj : ∀ l, y j l = t * v l) (n0 : n 0 = u 1 * v 2 - u 2 * v 1) (n1 : n 1 = u 2 * v 0 - u 0 * v 2) (n2 : n 2 = u 0 * v 1 - u 1 * v 0)
    (h : n 0 ≠ 0 ∨ n 1 ≠ 0 ∨ n 2 ≠ 0) : ∃ t : ℝ, t ≠ 0 ∧ ∀ l, y k l = t * n l := by
  have e1 := ho k i o1; have e2 := ho k j o2
  unfold dot at e1 e2
  rw [hi, hi, hi] at e1; rw [hj, hj, hj] at e2
  obtain ⟨t, ht⟩ := cross_par (w := y k) (u := u) (v := v) (n := n) (mul_left_cancel₀ s0 (by unfold dot; linarith))
    (mul_left_cancel₀ t0 (by unfold dot; linarith)) n0 n1 n2 h
  refine ⟨t, ?_, ht⟩
  rintro rfl; exact hn k (funext fun l => by rw [ht]; simp)

/-- **The coordinates are determined** by the 71 right angles, up to lengths and the signs of the axes, if rays 15, 3, 0 are on the axes 0, 1, 2
and ray 8 has no coordinate 0.  Nothing is assumed about coincidences. -/
theorem ck_core {y : Fin 31 → R3} (hn : ∀ k, y k ≠ 0) (ho : ∀ k l, ckd k l = 0 → dot (y k) (y l) = 0)
    (y15 : ∃ t : ℝ, t ≠ 0 ∧ ∀ l, y 15 l = t * (![1, 0, 0] : R3) l) (y3 : ∃ t : ℝ, t ≠ 0 ∧ ∀ l, y 3 l = t * (![0, 1, 0] : R3) l)
    (y0 : ∃ t : ℝ, t ≠ 0 ∧ ∀ l, y 0 l = t * (![0, 0, 1] : R3) l) (g : ∀ i, y 8 i ≠ 0) :
    ∃ ε : Fin 3 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, y k i = r * (ε i * ck31 k i) := by
  have o : ∀ k l, ckd k l = 0 → y k 0 * y l 0 + y k 1 * y l 1 + y k 2 * y l 2 = 0 := ho
  have ne : ∀ k, ∀ n : R3, ∀ t : ℝ, (∀ i, y k i = t * n i) → t ≠ 0 := by
    rintro k n t h rfl; exact hn k (funext fun l => by rw [h]; simp)
  obtain ⟨p, hp⟩ : ∃ p, y 8 0 = p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, y 8 1 = q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, y 8 2 = r := ⟨_, rfl⟩
  have p0 : p ≠ 0 := hp ▸ g 0
  have q0 : q ≠ 0 := hq ▸ g 1
  have r0 : r ≠ 0 := hr ▸ g 2
  have Z0 : p ^ 2 + q ^ 2 ≠ 0 := by positivity
  have cp := common hn ho
  have y8 : ∀ l, y 8 l = 1 * (![p, q, r] : R3) l := by
    intro l; fin_cases l <;> simp [hp, hq, hr]
  obtain ⟨a15, b15, y15⟩ := y15; obtain ⟨a3, b3, y3⟩ := y3; obtain ⟨a0, b0, y0⟩ := y0
  obtain ⟨a6, b6, y6⟩ := cp 6 8 15 _ _ ![0, r, -q] _ _ (by decide) (by decide) one_ne_zero b15 y8 y15 (by simp) (by simp) (by simp) (by simp [r0])
  obtain ⟨a20, b20, y20⟩ := cp 20 0 8 _ _ ![-q, p, 0] _ _ (by decide) (by decide) b0 one_ne_zero y0 y8 (by simp) (by simp) (by simp) (by simp [p0])
  obtain ⟨a10, b10, y10⟩ := cp 10 20 0 _ _ ![p, q, 0] _ _ (by decide) (by decide) b20 b0 y20 y0 (by simp) (by simp) (by simp) (by simp [p0])
  obtain ⟨a11, b11, y11⟩ := cp 11 8 20 _ _ ![-(r * p), -(r * q), p ^ 2 + q ^ 2] _ _ (by decide) (by decide) one_ne_zero b20 y8 y20
    (by simp) (by simp) (by simp; ring) (by simp [p0, r0])
  obtain ⟨a4, b4, y4⟩ := cp 4 11 15 _ _ ![0, p ^ 2 + q ^ 2, r * q] _ _ (by decide) (by decide) b11 b15 y11 y15 (by simp) (by simp) (by simp) (by simp [q0, r0])
  obtain ⟨a14, b14, y14⟩ := cp 14 3 11 _ _ ![p ^ 2 + q ^ 2, 0, r * p] _ _ (by decide) (by decide) b3 b11 y3 y11 (by simp) (by simp) (by simp) (by simp [p0, r0])
  obtain ⟨a22, b22, y22⟩ := cp 22 6 10 _ _ ![q ^ 2, -(p * q), -(r * p)] _ _ (by decide) (by decide) b6 b10 y6 y10 (by simp; ring) (by simp; ring) (by simp) (by simp [q0])
  obtain ⟨a16, b16, y16⟩ := cp 16 3 14 _ _ ![r * p, 0, -(p ^ 2 + q ^ 2)] _ _ (by decide) (by decide) b3 b14 y3 y14 (by simp) (by simp) (by simp) (by simp [p0, r0])
  obtain ⟨a19, b19, y19⟩ := cp 19 4 10 _ _ ![-(r * q ^ 2), r * p * q, -((p ^ 2 + q ^ 2) * p)] _ _ (by decide) (by decide) b4 b10 y4 y10
    (by simp; ring) (by simp; ring) (by simp) (by simp [q0, r0])
  -- two more right angles
  have e1 := o 19 16 (by decide); have e2 := o 19 22 (by decide)
  rw [y19, y19, y19, y16, y16, y16] at e1; rw [y19, y19, y19, y22, y22, y22] at e2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e1 e2
  have e2 : p ^ 2 = q ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero b19 b22) r0) Z0); linear_combination e2
  have e1 : (p ^ 2 + q ^ 2) ^ 2 = r ^ 2 * q ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero b19 b16) p0); linear_combination e1
  have e3 : r ^ 2 = (2 * p) ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 p0); rw [← e2] at e1; linear_combination -e1
  -- the signs
  obtain ⟨ε, he, ey⟩ : ∃ ε : Fin 3 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i, y 8 i = p * (ε i * ck31 8 i) := by
    have c0 : ck31 8 0 = 1 := by decide
    have c1 : ck31 8 1 = -1 := by decide
    have c2 : ck31 8 2 = -2 := by decide
    refine ⟨![1, -(q / p), -(r / (2 * p))], fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · simp
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 e2 with h | h
        · right; simp [← h, p0]
        · left; simp [h, q0]
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 e3 with h | h
        · right; simp [h, p0]
        · left; simp [h, p0]
    · fin_cases i
      · simp [c0, hp]
      · simp [c1, hq]; field_simp
      · simp [c2, hr]; field_simp
  refine ⟨ε, he, ?_⟩
  have ee : ∀ i, ε i * ε i = 1 := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  -- all the others
  have start : ∀ k ∈ [(15 : Fin 31), 3, 0, 8], ∃ r : ℝ, r ≠ 0 ∧ ∀ i, y k i = r * (ε i * ck31 k i) := by
    have : ∀ (k : Fin 31) (i : Fin 3) (a : ℝ), a ≠ 0 → (∀ j, y k j = a * ck31 k j) → (∀ j, j ≠ i → ck31 k j = 0) →
        ∃ r : ℝ, r ≠ 0 ∧ ∀ i, y k i = r * (ε i * ck31 k i) := by
      intro k i a a0 h1 h2
      refine ⟨a * ε i, mul_ne_zero a0 fun h => by have := ee i; rw [h] at this; norm_num at this, fun j => ?_⟩
      by_cases ij : j = i
      · subst ij; rw [h1]; linear_combination -(a * ck31 k j) * ee j
      · rw [h1, h2 j ij]; push_cast; ring
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact this 15 0 a15 b15 (fun j => by rw [y15]; fin_cases j <;> simp [ck31]) (by decide)
    · exact this 3 1 a3 b3 (fun j => by rw [y3]; fin_cases j <;> simp [ck31]) (by decide)
    · exact this 0 2 a0 b0 (fun j => by rw [y0]; fin_cases j <;> simp [ck31]) (by decide)
    · exact ⟨p, p0, ey⟩
  refine fun k => close_ind (P := fun k => ∃ r : ℝ, r ≠ 0 ∧ ∀ i, y k i = r * (ε i * ck31 k i)) ckSteps _ start ?_ k (close_all k)
  rintro ⟨k, i, j, m⟩ hs ⟨s, s0, hi⟩ ⟨t, t0, hj⟩
  obtain ⟨m0, o1, o2, c0, c1, c2⟩ := steps_ok _ hs
  simp only at m0 o1 o2 c0 c1 c2 hi hj ⊢
  have e1 := o k i o1; have e2 := o k j o2
  simp only [hi] at e1; simp only [hj] at e2
  have m0' : (m : ℝ) ≠ 0 := by exact_mod_cast m0
  obtain ⟨w, hw⟩ := cross_par (w := fun l => ε l * y k l) (u := fun l => ck31 i l) (v := fun l => ck31 j l) (n := fun l => m * ck31 k l)
    (mul_left_cancel₀ s0 (by unfold dot; linarith)) (mul_left_cancel₀ t0 (by unfold dot; linarith))
    (by exact_mod_cast c0.symm) (by exact_mod_cast c1.symm) (by exact_mod_cast c2.symm)
    (by
      rcases ck_nonzero k with h | h | h
      · exact .inl (mul_ne_zero m0' (by exact_mod_cast h))
      · exact .inr (.inl (mul_ne_zero m0' (by exact_mod_cast h)))
      · exact .inr (.inr (mul_ne_zero m0' (by exact_mod_cast h))))
  have yk : ∀ l, y k l = w * m * (ε l * ck31 k l) := fun l => by
    have := hw l; linear_combination ε l * this - y k l * ee l
  exact ⟨w * m, ne k _ _ yk, yk⟩

/-- The same from the zeros of the coordinates. -/
theorem ck_coordinates {y : Fin 31 → R3} (h0 : ∀ k i, y k i = 0 ↔ ck31 k i = 0) (ho : ∀ k l, ckd k l = 0 → dot (y k) (y l) = 0) :
    ∃ ε : Fin 3 → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, y k i = r * (ε i * ck31 k i) := by
  have z : ∀ k i, ck31 k i = 0 → y k i = 0 := fun k i h => (h0 k i).2 h
  refine ck_core (fun k e => ?_) ho ⟨y 15 0, by rw [Ne, h0]; decide, fun l => ?_⟩ ⟨y 3 1, by rw [Ne, h0]; decide, fun l => ?_⟩
    ⟨y 0 2, by rw [Ne, h0]; decide, fun l => ?_⟩ fun i => by rw [Ne, h0]; revert i; decide
  · rcases ck_nonzero k with q | q | q <;> exact q ((h0 k _).1 (by rw [e]; rfl))
  · fin_cases l
    · simp
    · simpa using z 15 1 (by decide)
    · simpa using z 15 2 (by decide)
  · fin_cases l
    · simpa using z 3 0 (by decide)
    · simp
    · simpa using z 3 2 (by decide)
  · fin_cases l
    · simpa using z 0 0 (by decide)
    · simpa using z 0 1 (by decide)
    · simp

/-! ### The theorem for 31 rays -/

theorem sum_perm (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → ℝ) : f (σ.symm 0) + f (σ.symm 1) + f (σ.symm 2) = f 0 + f 1 + f 2 := by
  have := Equiv.sum_comp σ.symm f
  simpa [Fin.sum_univ_three] using this

variable {V : Type} {x : V → E} (b : OrthonormalBasis (Fin 3) ℝ E)

/-- Two rays with the coordinates of two of the 31 rays, up to a signed permutation, are orthogonal only if these two are. -/
theorem ckd_of_orth {σ : Equiv.Perm (Fin 3)} {ε : Fin 3 → ℝ} (he : ∀ i, ε i = 1 ∨ ε i = -1) {p q : E} {k l : Fin 31}
    (hp : ∃ r : ℝ, r ≠ 0 ∧ ∀ i, co b p i = r * (ε i * ck31 k (σ i))) (hq : ∃ r : ℝ, r ≠ 0 ∧ ∀ i, co b q i = r * (ε i * ck31 l (σ i)))
    (h : ⟪p, q⟫_ℝ = 0) : ckd k l = 0 := by
  have ee : ∀ i, ε i * ε i = 1 := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  obtain ⟨r, r0, hr⟩ := hp; obtain ⟨s, s0, hs⟩ := hq
  rw [orth_iff b] at h; unfold dot at h
  rw [hr, hr, hr, hs, hs, hs] at h
  have p := sum_perm σ.symm fun i => (ck31 k i : ℝ) * ck31 l i
  simp only [Equiv.symm_symm] at p
  have : ((ckd k l : ℤ) : ℝ) = 0 := by
    unfold ckd; push_cast; rw [← p]
    apply mul_left_cancel₀ (mul_ne_zero r0 s0)
    linear_combination h - r * s * (ck31 k (σ 0) * ck31 l (σ 0) * (ee 0) + ck31 k (σ 1) * ck31 l (σ 1) * (ee 1) + ck31 k (σ 2) * ck31 l (σ 2) * (ee 2))
  exact_mod_cast this

/-- A system with the zeros and among the right angles of a copy of Conway-Kochen *is* a copy. -/
theorem ck_of_image [Fintype V] (hx : IsKS x) {y : V → E} (hc : Fintype.card V = 31) (hy : IsKS y) (h2 : TwoEqual b y)
    (ho : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0) (hs : ∀ v i, co b (y v) i = 0 ↔ co b (x v) i = 0) : ContainsCK b x := by
  obtain ⟨σ, ε, f, he, hf⟩ := exactly_31 b hy h2 hc
  have ee : ∀ i, ε i * ε i = 1 := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  have e0 : ∀ i, ε i ≠ 0 := fun i h => by have := ee i; rw [h] at this; norm_num at this
  have hf : ∀ k, ∃ r : ℝ, r ≠ 0 ∧ ∀ i, co b (y (f k)) i = r * (ε i * ck31 k (σ i)) := hf
  have oy : ∀ k l, ⟪y (f k), y (f l)⟫_ℝ = 0 → ckd k l = 0 := fun k l h => ckd_of_orth b he (hf k) (hf l) h
  have hz : IsKS (x ∘ f) := by
    refine ⟨fun k => hx.ne_zero _, fun k l ne r => hx.not_parallel _ _ (fun e => ne (f.injective e)) r, fun c hc => ?_⟩
    obtain ⟨u, v, w, uv, uw, vw, p1, p2, p3, n1, n2, n3⟩ := hx.uncolourable (f '' c) (by
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ ne; exact hc v hv w hw fun e => ne (congrArg f e))
    obtain ⟨u, rfl⟩ := f.surjective u; obtain ⟨v, rfl⟩ := f.surjective v; obtain ⟨w, rfl⟩ := f.surjective w
    exact ⟨u, v, w, fun e => uv (congrArg f e), fun e => uw (congrArg f e), fun e => vw (congrArg f e), p1, p2, p3,
      fun h => n1 ⟨_, h, rfl⟩, fun h => n2 ⟨_, h, rfl⟩, fun h => n3 ⟨_, h, rfl⟩⟩
  have all := all_edges hz fun k l h => oy k l (ho _ _ h)
  obtain ⟨δ, hd, H⟩ := ck_coordinates (y := fun k i => co b (x (f k)) (σ.symm i)) (by
    intro k i
    obtain ⟨r, r0, hr⟩ := hf k
    show co b (x (f k)) (σ.symm i) = 0 ↔ _
    rw [← hs, hr, Equiv.apply_symm_apply]
    simp [r0, e0]) (by
    intro k l h
    have := (orth_iff b _ _).1 (all k l h)
    unfold dot at this ⊢
    rw [← sum_perm σ fun i => co b ((x ∘ f) k) i * co b ((x ∘ f) l) i] at this; exact this)
  refine ⟨σ, fun i => δ (σ i), fun i => hd _, fun k => ⟨f k, ?_⟩⟩
  obtain ⟨r, r0, hr⟩ := H k
  refine ⟨r, r0, fun i => ?_⟩
  have := hr (σ i)
  simp only [Equiv.symm_apply_apply] at this; exact this

/-- An image with all ratios powers of 2 exists only for the Conway-Kochen system in its standard frame. -/
theorem ck_of_uniform [Fintype V] (hx : IsKS x) (h31 : Fintype.card V ≤ 31) {y : V → E} (y0 : ∀ v, y v ≠ 0)
    (yo : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0) (ys : ∀ v i, SignType.sign (co b (y v) i) = SignType.sign (co b (x v) i))
    (yp : ∀ v i, co b (x v) i ≠ 0 → ∃ q : ℚ, |co b (y v) i| = 2 ^ (q : ℝ)) : Fintype.card V = 31 ∧ ContainsCK b x := by
  have pw : ∀ v i, co b (y v) i ≠ 0 → ∃ q : ℚ, |co b (y v) i| = 2 ^ (q : ℝ) := fun v i hi => yp v i ((sign_ne (ys _ _)).1 hi)
  obtain ⟨W, _, f, hf, hk, -⟩ := image_ks hx y0 yo
  have l1 := at_least_31 b hk (image_twoEqual b fun w i hi => pw (f w) i hi)
  have l2 := Fintype.card_le_of_injective f hf
  have hc : Fintype.card V = 31 := by omega
  obtain ⟨-, sur⟩ := (Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by omega⟩
  -- no two rays coincide
  have hy : IsKS y := by
    refine ⟨y0, fun v w ne r => ?_, fun c hc => ?_⟩
    · obtain ⟨v, rfl⟩ := sur v; obtain ⟨w, rfl⟩ := sur w
      exact hk.not_parallel v w (fun e => ne (congrArg f e)) r
    · obtain ⟨u, v, w, uv, uw, vw, p1, p2, p3, n⟩ := hx.uncolourable c fun v hv w hw ne h => hc v hv w hw ne (yo v w h)
      exact ⟨u, v, w, uv, uw, vw, yo _ _ p1, yo _ _ p2, yo _ _ p3, n⟩
  exact ⟨hc, ck_of_image b hx hc hy (image_twoEqual b pw) yo fun v i => not_iff_not.1 (sign_ne (ys v i))⟩

/-- **The theorem of 050b**, at most 31 rays, any frame: relation (1) between exceptional values, or the system is the one of Conway and
Kochen, in its standard frame up to a signed permutation of the axes. -/
theorem relation_or_ck [Fintype V] (hx : IsKS x) (h31 : Fintype.card V ≤ 31) :
    Relation (Exc b x) ∨ (Fintype.card V = 31 ∧ ContainsCK b x) := by
  rcases relation_or_image b hx.ne_zero with h | ⟨y, y0, yo, ys, yp⟩
  · exact .inl h
  · exact .inr (ck_of_uniform b hx h31 y0 yo ys yp)

/-- In the second case there is no exceptional value, so exactly one of the two cases holds. -/
theorem ck_no_exc [Fintype V] (h31 : Fintype.card V = 31) (h : ContainsCK b x) : Exc b x = ∅ := by
  rw [← twoEqual_iff]
  obtain ⟨σ, ε, f, he, hf, H⟩ := embedding b h
  have sur := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, by simp [h31]⟩).2
  have ee : ∀ i, |ε i| = 1 := fun i => by rcases he i with h | h <;> rw [h] <;> norm_num
  have two : ∀ k l : Fin 31, ckd k l = 0 → |ck31 k 0 * ck31 l 0| = |ck31 k 1 * ck31 l 1| ∨ |ck31 k 0 * ck31 l 0| = |ck31 k 2 * ck31 l 2| ∨
      |ck31 k 1 * ck31 l 1| = |ck31 k 2 * ck31 l 2| := by decide +kernel
  intro v w hv hw h0
  obtain ⟨k, rfl⟩ := sur v; obtain ⟨l, rfl⟩ := sur w
  obtain ⟨r, r0, hr⟩ := H k; obtain ⟨s, s0, hs⟩ := H l
  have pr : ∀ i, absProd b (x (f k)) (x (f l)) i = |r * s| * (|ck31 k (σ i) * ck31 l (σ i)| : ℤ) := by
    intro i; unfold absProd; rw [hr, hs]; push_cast
    simp only [abs_mul, ee]; ring
  have key : ∀ i j, i ≠ j → |ck31 k i * ck31 l i| = |ck31 k j * ck31 l j| → absProd b (x (f k)) (x (f l)) 0 = absProd b (x (f k)) (x (f l)) 1 ∨
      absProd b (x (f k)) (x (f l)) 0 = absProd b (x (f k)) (x (f l)) 2 ∨ absProd b (x (f k)) (x (f l)) 1 = absProd b (x (f k)) (x (f l)) 2 := by
    intro i j ij e
    have e' : absProd b (x (f k)) (x (f l)) (σ.symm i) = absProd b (x (f k)) (x (f l)) (σ.symm j) := by
      rw [pr, pr, Equiv.apply_symm_apply, Equiv.apply_symm_apply, e]
    have ne : σ.symm i ≠ σ.symm j := fun h => ij (σ.symm.injective h)
    generalize σ.symm i = i' at e' ne
    generalize σ.symm j = j' at e' ne
    fin_cases i' <;> fin_cases j' <;> simp at e' ne <;> simp [e']
  rcases two k l (ckd_of_orth b he ⟨r, r0, hr⟩ ⟨s, s0, hs⟩ h0) with e | e | e
  · exact key 0 1 (by decide) e
  · exact key 0 2 (by decide) e
  · exact key 1 2 (by decide) e

/-- **Exactly one of the two cases** holds. -/
theorem relation_xor_ck [Fintype V] (hx : IsKS x) (h31 : Fintype.card V ≤ 31) :
    Xor (Relation (Exc b x)) (Fintype.card V = 31 ∧ ContainsCK b x) := by
  rcases relation_or_ck b hx h31 with h | h
  · refine .inl ⟨h, fun k => ?_⟩
    have := h.pos; rw [ck_no_exc b k.1 k.2, Set.ncard_empty] at this; omega
  · refine .inr ⟨h, fun k => ?_⟩
    have := k.pos; rw [ck_no_exc b h.1 h.2, Set.ncard_empty] at this; omega

/-- With an exceptional value (`k ≥ 1`) and at most 31 rays there is no such image. -/
theorem no_uniform [Fintype V] (hx : IsKS x) (h31 : Fintype.card V ≤ 31) (he : (Exc b x).Nonempty) {y : V → E} (y0 : ∀ v, y v ≠ 0)
    (yo : ∀ v w, ⟪x v, x w⟫_ℝ = 0 → ⟪y v, y w⟫_ℝ = 0) (ys : ∀ v i, SignType.sign (co b (y v) i) = SignType.sign (co b (x v) i))
    (yp : ∀ v i, co b (x v) i ≠ 0 → ∃ q : ℚ, |co b (y v) i| = 2 ^ (q : ℝ)) : False := by
  obtain ⟨h, h'⟩ := ck_of_uniform b hx h31 y0 yo ys yp
  rw [ck_no_exc b h h'] at he; exact Set.not_nonempty_empty he

end ExceptionalProducts
