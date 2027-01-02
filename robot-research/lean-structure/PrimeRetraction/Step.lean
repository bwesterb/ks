import PrimeRetraction.Frame

/-!
# One step: the neighbouring lattice is mapped onto the integer lattice, and the common short rays are kept
-/

namespace PrimeRetraction

/-- The squared lengths of the 37 rays. -/
def Short (n : ℤ) : Prop := n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6

instance (n : ℤ) : Decidable (Short n) := by unfold Short; infer_instance

/-- A map of `p` times the neighbouring lattice, divided by `p`, to the integer lattice: it keeps scalar products and, up to sign, the rays of `G` that both lattices contain. -/
structure Step (p : ℤ) (K : Set Z3) (T : Z3 → Z3) : Prop where
  dot : ∀ v ∈ K, ∀ v' ∈ K, p ^ 2 * dot (T v) (T v') = dot v v'
  odd : ∀ v ∈ K, T (-v) = -T v
  fix : ∀ y, Short (PrimeRetraction.dot y y) → p • y ∈ K → T (p • y) = y ∨ T (p • y) = -y

def cross (x y : Z3) : Z3 := ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-! ### Three finite facts about `G` -/

def box : List ℤ := [-2, -1, 0, 1, 2]

theorem mem_box {y : Z3} (h : Short (dot y y)) : ∀ i, y i ∈ box := by
  have l : dot y y ≤ 6 := by rcases h with h | h | h | h | h <;> omega
  unfold dot at l
  have b : ∀ a : ℤ, a * a ≤ 6 → a ∈ box := fun a h => by
    have h1 : a < 3 := by nlinarith
    have h2 : -3 < a := by nlinarith
    interval_cases a <;> decide
  have h0 := b (y 0) (by nlinarith [mul_self_nonneg (y 1), mul_self_nonneg (y 2)])
  have h1 := b (y 1) (by nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 2)])
  have h2 := b (y 2) (by nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1)])
  intro i
  fin_cases i; exacts [h0, h1, h2]

def sn (a b c : ℤ) : Bool := decide (Short (a * a + b * b + c * c))

/-- For two rays of `G`: the squared length of the cross product is zero only for equal rays, and a prime divisor from eleven upwards is the whole of it. -/
def pairsOk : Bool := box.all fun a => box.all fun b => box.all fun c => !sn a b c || box.all fun d => box.all fun e => box.all fun f => !sn d e f ||
  (let w := (b * f - c * e) ^ 2 + (c * d - a * f) ^ 2 + (a * e - b * d) ^ 2
   decide (w ≤ 36) && (decide (w ≠ 0) || (decide (a = d ∧ b = e ∧ c = f) || decide (a = -d ∧ b = -e ∧ c = -f))) &&
    [11, 13, 17, 19, 23, 29, 31].all fun q => decide (w % q ≠ 0) || decide (w = q ∨ w = 0))

theorem pairs_ok : pairsOk = true := by decide +kernel

/-- The signed permutation with the entries `i, j, k` and the signs `r, s, t`. -/
def act (i j k : Fin 3) (r s t : ℤ) (v : Z3) : Z3 := ![r * v i, s * v j, t * v k]

def orbitOk : Bool := box.all fun a => box.all fun b => box.all fun c => !sn a b c || box.all fun d => box.all fun e => box.all fun f => !sn d e f ||
  (!decide (a * a + b * b + c * c = d * d + e * e + f * f) || [((0, 1, 2) : Fin 3 × Fin 3 × Fin 3), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)].any fun q =>
    [(1 : ℤ), -1].any fun r => [(1 : ℤ), -1].any fun s => [(1 : ℤ), -1].any fun t =>
      decide (r * ![a, b, c] q.1 = d ∧ s * ![a, b, c] q.2.1 = e ∧ t * ![a, b, c] q.2.2 = f))

theorem orbit_ok : orbitOk = true := by decide +kernel

theorem vec_eta (y : Z3) : ![y 0, y 1, y 2] = y := by funext i; fin_cases i <;> rfl

theorem pairs {y z : Z3} (hy : Short (dot y y)) (hz : Short (dot z z)) : dot (cross y z) (cross y z) ≤ 36 ∧
    (dot (cross y z) (cross y z) ≠ 0 ∨ y = z ∨ y = -z) ∧
    ∀ q ∈ [(11 : ℤ), 13, 17, 19, 23, 29, 31], q ∣ dot (cross y z) (cross y z) → dot (cross y z) (cross y z) = q ∨ dot (cross y z) (cross y z) = 0 := by
  have h := pairs_ok
  unfold pairsOk at h
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h _ (mem_box hy 0)) _ (mem_box hy 1)) _ (mem_box hy 2)
  rw [show sn (y 0) (y 1) (y 2) = true from decide_eq_true hy, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h _ (mem_box hz 0)) _ (mem_box hz 1)) _ (mem_box hz 2)
  rw [show sn (z 0) (z 1) (z 2) = true from decide_eq_true hz, Bool.not_true, Bool.false_or] at h
  have e : dot (cross y z) (cross y z) = (y 1 * z 2 - y 2 * z 1) ^ 2 + (y 2 * z 0 - y 0 * z 2) ^ 2 + (y 0 * z 1 - y 1 * z 0) ^ 2 := by simp [dot, cross]; ring
  rw [e]
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2.imp id (Or.imp (fun h => ext3 h.1 h.2.1 h.2.2) fun h => ext3 h.1 h.2.1 h.2.2), fun q hq d => ?_⟩
  exact (h3 q hq).resolve_left fun k => k (Int.emod_eq_zero_of_dvd d)

/-- Two rays of `G` of equal length are exchanged by a signed permutation. -/
theorem orbit {y z : Z3} (hy : Short (dot y y)) (hz : Short (dot z z)) (e : dot y y = dot z z) :
    ∃ s : Z3 → Z3, s y = z ∧ (∀ v v', dot (s v) (s v') = dot v v') ∧ ∀ v, s (-v) = -s v := by
  have h := orbit_ok
  unfold orbitOk at h
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h _ (mem_box hy 0)) _ (mem_box hy 1)) _ (mem_box hy 2)
  rw [show sn (y 0) (y 1) (y 2) = true from decide_eq_true hy, Bool.not_true, Bool.false_or] at h
  have h := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h _ (mem_box hz 0)) _ (mem_box hz 1)) _ (mem_box hz 2)
  rw [show sn (z 0) (z 1) (z 2) = true from decide_eq_true hz, Bool.not_true, Bool.false_or] at h
  rw [decide_eq_true (show y 0 * y 0 + y 1 * y 1 + y 2 * y 2 = z 0 * z 0 + z 1 * z 1 + z 2 * z 2 from e), Bool.not_true, Bool.false_or, vec_eta] at h
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 h
  obtain ⟨r, hr, h⟩ := List.any_eq_true.1 h
  obtain ⟨s, hs, h⟩ := List.any_eq_true.1 h
  obtain ⟨t, ht, h⟩ := List.any_eq_true.1 h
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
  have sq : ∀ r ∈ [(1 : ℤ), -1], r * r = 1 := by decide
  have r1 := sq r hr; have s1 := sq s hs; have t1 := sq t ht
  refine ⟨act q.1 q.2.1 q.2.2 r s t, ext3 h1 h2 h3, fun v v' => ?_, fun v => ?_⟩
  · have : dot (act q.1 q.2.1 q.2.2 r s t v) (act q.1 q.2.1 q.2.2 r s t v') = v q.1 * v' q.1 + v q.2.1 * v' q.2.1 + v q.2.2 * v' q.2.2 := by
      simp only [dot, act, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]
      linear_combination v q.1 * v' q.1 * r1 + v q.2.1 * v' q.2.1 * s1 + v q.2.2 * v' q.2.2 * t1
    rw [this]; unfold dot
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only; try ring)
  · funext i; fin_cases i <;> simp [act]

/-! ### The general step -/

theorem smul_apply' (p : ℤ) (y : Z3) (i : Fin 3) : (p • y) i = p * y i := by simp

/-- The coordinates with respect to an orthonormal basis of the neighbouring lattice. -/
theorem coords {p : ℤ} (p0 : 0 < p) {x g h : Z3} (xx : p ^ 2 ∣ dot x x) (hg : g ∈ Cell p x) (hh : h ∈ Cell p x) (gg : dot g g = p ^ 2) (hh2 : dot h h = p ^ 2) (gh : dot g h = 0) :
    ∃ T : Z3 → Z3, (∀ v ∈ Cell p x, ∀ v' ∈ Cell p x, p ^ 2 * dot (T v) (T v') = dot v v') ∧ ∀ v ∈ Cell p x, T (-v) = -T v := by
  have pn : p ≠ 0 := p0.ne'
  have gram : ∀ v v' : Z3, dot v (cross g h) * dot v' (cross g h) = p ^ 4 * dot v v' - p ^ 2 * (dot v g * dot v' g) - p ^ 2 * (dot v h * dot v' h) := by
    intro v v'
    have id : dot v (cross g h) * dot v' (cross g h) = dot v v' * (dot g g * dot h h - dot g h * dot g h) - dot v g * (dot v' g * dot h h - dot g h * dot v' h)
        + dot v h * (dot v' g * dot g h - dot g g * dot v' h) := by
      simp only [dot, cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val]; ring
    rw [id, gg, hh2, gh]; ring
  have key : ∀ v ∈ Cell p x, ∃ a b c, dot v g = p ^ 2 * a ∧ dot v h = p ^ 2 * b ∧ dot v (cross g h) = p ^ 3 * c := fun v hv => by
    obtain ⟨a, ha⟩ := integral xx hv hg
    obtain ⟨b, hb⟩ := integral xx hv hh
    obtain ⟨n, hn⟩ := integral xx hv hv
    have : (p ^ 3) ^ 2 ∣ dot v (cross g h) ^ 2 := ⟨n - a ^ 2 - b ^ 2, by rw [sq (dot v (cross g h)), gram, ha, hb, hn]; ring⟩
    obtain ⟨c, hc⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 this
    exact ⟨a, b, c, ha, hb, hc⟩
  have p2 : p ^ 2 ≠ 0 := pow_ne_zero _ pn
  have p3 : p ^ 3 ≠ 0 := pow_ne_zero _ pn
  have neg : ∀ v u : Z3, dot (-v) u = -dot v u := fun v u => by simp [dot]; ring
  refine ⟨fun v => ![dot v g / p ^ 2, dot v h / p ^ 2, dot v (cross g h) / p ^ 3], fun v hv v' hv' => ?_, fun v hv => ?_⟩
  · obtain ⟨a, b, c, h1, h2, h3⟩ := key v hv
    obtain ⟨a', b', c', h1', h2', h3'⟩ := key v' hv'
    have G := gram v v'
    rw [h1, h2, h3, h1', h2', h3'] at G
    beta_reduce
    rw [h1, h2, h3, h1', h2', h3', Int.mul_ediv_cancel_left _ p2, Int.mul_ediv_cancel_left _ p2, Int.mul_ediv_cancel_left _ p3, Int.mul_ediv_cancel_left _ p2, Int.mul_ediv_cancel_left _ p2,
      Int.mul_ediv_cancel_left _ p3]
    simp only [dot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at G ⊢
    refine mul_left_cancel₀ (pow_ne_zero 4 pn) ?_
    linear_combination G
  · obtain ⟨a, b, c, h1, h2, h3⟩ := key v hv
    beta_reduce
    rw [neg, neg, neg, h1, h2, h3, ← mul_neg, ← mul_neg, ← mul_neg, Int.mul_ediv_cancel_left _ p2, Int.mul_ediv_cancel_left _ p2, Int.mul_ediv_cancel_left _ p3, Int.mul_ediv_cancel_left _ p2,
      Int.mul_ediv_cancel_left _ p2, Int.mul_ediv_cancel_left _ p3]
    funext i; fin_cases i <;> simp

/-- A vector whose cross product with `x` is zero mod `p` is a multiple of `x`. -/
theorem parallel {p : ℤ} (hp : Prime p) {x w : Z3} (hx : ¬∀ i, p ∣ x i) (h : ∀ i j, p ∣ x i * w j - x j * w i) : ∃ l : ℤ, ∀ i, p ∣ w i - l * x i := by
  push Not at hx
  obtain ⟨i, hi⟩ := hx
  obtain ⟨r, s, e⟩ := hp.coprime_iff_not_dvd.2 hi
  refine ⟨s * w i, fun j => ?_⟩
  obtain ⟨k, hk⟩ := h i j
  exact ⟨r * w j + s * k, by linear_combination (-w j) * e + s * hk⟩

theorem mem_smul {p : ℤ} (p0 : 0 < p) {x y : Z3} (h : p • y ∈ Cell p x) : p ∣ dot y x := by
  obtain ⟨-, k, hk⟩ := h
  refine ⟨k, mul_left_cancel₀ p0.ne' ?_⟩
  unfold dot at hk ⊢; simp only [smul_apply'] at hk; linear_combination hk

/-- **The determinant forces a half-turn**: two rays of `G` in the overlap. -/
theorem half_turn {p : ℤ} (hp : Prime p) (p11 : 11 ≤ p) {x y z : Z3} (xx : p ^ 2 ∣ dot x x) (hx : ¬∀ i, p ∣ x i) (hy : Short (dot y y)) (hz : Short (dot z z))
    (yx : p ∣ dot y x) (zx : p ∣ dot z x) (ne : dot (cross y z) (cross y z) ≠ 0) : ∃ T, Step p (Cell p x) T := by
  have p0 : 0 < p := by omega
  obtain ⟨w, hw⟩ : ∃ w, w = cross y z := ⟨_, rfl⟩
  rw [← hw] at ne
  have w0 : w 0 = y 1 * z 2 - y 2 * z 1 := by rw [hw]; rfl
  have w1 : w 1 = y 2 * z 0 - y 0 * z 2 := by rw [hw]; rfl
  have w2 : w 2 = y 0 * z 1 - y 1 * z 0 := by rw [hw]; rfl
  obtain ⟨m, hm⟩ : ∃ l : ℤ, ∀ i, p ∣ w i - l * x i := by
    refine parallel hp hx ?_
    obtain ⟨a, ha⟩ := yx
    obtain ⟨b, hb⟩ := zx
    unfold dot at ha hb
    have c01 : p ∣ x 0 * w 1 - x 1 * w 0 := ⟨y 2 * b - z 2 * a, by rw [w0, w1]; linear_combination y 2 * hb - z 2 * ha⟩
    have c12 : p ∣ x 1 * w 2 - x 2 * w 1 := ⟨y 0 * b - z 0 * a, by rw [w1, w2]; linear_combination y 0 * hb - z 0 * ha⟩
    have c20 : p ∣ x 2 * w 0 - x 0 * w 2 := ⟨y 1 * b - z 1 * a, by rw [w0, w2]; linear_combination y 1 * hb - z 1 * ha⟩
    intro i j
    have fl : ∀ {a b : ℤ}, p ∣ a - b → p ∣ b - a := fun h => by rw [← neg_sub]; exact (dvd_neg.2 h)
    fin_cases i <;> fin_cases j
    · simp
    · exact c01
    · exact fl c20
    · exact fl c01
    · simp
    · exact c12
    · exact c20
    · exact fl c12
    · simp
  choose t ht using hm
  have ew : ∀ i, w i = m * x i + p * t i := fun i => by linear_combination ht i
  have pxx : p ∣ dot x x := (dvd_pow_self p two_ne_zero).trans xx
  have wx : ∀ v : Z3, p ∣ dot v x → p ∣ dot v w := fun v ⟨k, hk⟩ => ⟨m * k + dot v t, by unfold dot at hk ⊢; rw [ew 0, ew 1, ew 2]; linear_combination m * hk⟩
  have pw : p ∣ dot w w := wx w (by rw [dot_comm]; exact wx x pxx)
  -- the squared length is `p`
  obtain ⟨b36, -, all⟩ := pairs hy hz
  rw [← hw] at b36 all
  have pos : 0 < dot w w := lt_of_le_of_ne (by unfold dot; nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]) ne.symm
  have W : dot w w = p := by
    have p36 : p ≤ 36 := (Int.le_of_dvd pos pw).trans b36
    have mem : p ∈ [(11 : ℤ), 13, 17, 19, 23, 29, 31] := by
      have hn := Int.prime_iff_natAbs_prime.1 hp
      interval_cases p <;> first | decide | (exfalso; revert hn; norm_num)
    exact (all p mem pw).resolve_right ne
  have wn : ¬∀ i, p ∣ w i := fun h => by
    obtain ⟨a, ha⟩ := h 0; obtain ⟨b, hb⟩ := h 1; obtain ⟨c, hc⟩ := h 2
    have : p * (a * a + b * b + c * c) = 1 := by
      refine mul_left_cancel₀ p0.ne' ?_
      unfold dot at W; rw [ha, hb, hc] at W; linear_combination W
    have := Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ this); omega
  have mn : ¬p ∣ m := fun h => wn fun i => by rw [ew i]; exact dvd_add (h.mul_right _) (dvd_mul_right _ _)
  have key : ∀ v ∈ Cell p x, ∃ u : Z3, ∀ i, 2 * dot v w * w i - p * v i = p ^ 2 * u i := fun v hv => by
    have vv := integral xx hv hv
    obtain ⟨⟨l, hl⟩, hvx⟩ := hv
    obtain ⟨r, s, e⟩ := hp.coprime_iff_not_dvd.2 mn
    -- `v = k w + p z`
    obtain ⟨k, z, hz⟩ : ∃ (k : ℤ) (z : Z3), ∀ i, v i = k * w i + p * z i := by
      choose a ha using hl
      exact ⟨l * s, fun i => a i + l * r * x i - l * s * t i, fun i => by rw [ew i]; linear_combination ha i - l * x i * e⟩
    have vw : dot v w = p * (k + dot z w) := by unfold dot at W ⊢; rw [hz 0, hz 1, hz 2]; linear_combination k * W
    have d : p ∣ k + 2 * dot z w := by
      by_cases pk : p ∣ k
      · obtain ⟨k', hk'⟩ := pk
        have : p ∣ dot (fun i => k' * w i + z i) x := mem_smul p0 ⟨⟨0, fun i => ⟨k' * w i + z i, by rw [smul_apply']; ring⟩⟩, by
          have e : p • (fun i => k' * w i + z i) = v := by funext i; rw [smul_apply', hz i, hk']; ring
          rw [e]; exact hvx⟩
        obtain ⟨c, hc⟩ := wx _ this
        refine ⟨k' + 2 * (c - k'), ?_⟩
        unfold dot at hc W ⊢
        rw [hk']; linear_combination 2 * hc - 2 * k' * W
      · refine (hp.dvd_or_dvd (show p ∣ k * (k + 2 * dot z w) from ?_)).resolve_left pk
        obtain ⟨c, hc⟩ := vv
        refine ⟨c - dot z z, mul_left_cancel₀ p0.ne' ?_⟩
        unfold dot at hc W ⊢
        rw [hz 0, hz 1, hz 2] at hc
        linear_combination hc - k ^ 2 * W
    obtain ⟨c, hc⟩ := d
    exact ⟨fun i => c * w i - z i, fun i => by rw [vw, hz i]; linear_combination p * w i * hc⟩
  choose! T hT using key
  have p2 : p ^ 2 ≠ 0 := pow_ne_zero _ p0.ne'
  have neg : ∀ v u : Z3, dot (-v) u = -dot v u := fun v u => by simp [dot]; ring
  have cn : ∀ v ∈ Cell p x, -v ∈ Cell p x := fun v ⟨⟨l, hl⟩, h⟩ => ⟨⟨-l, fun i => by
    have := dvd_neg.2 (hl i); convert this using 1; simp; ring⟩, by rw [neg]; exact dvd_neg.2 h⟩
  refine ⟨T, fun v hv v' hv' => ?_, fun v hv => ?_, fun u hu hK => Or.inr ?_⟩
  · have a := hT v hv; have b := hT v' hv'
    refine mul_left_cancel₀ p2 ?_
    have e : p ^ 2 * (p ^ 2 * dot (T v) (T v')) = (p ^ 2 * T v 0) * (p ^ 2 * T v' 0) + (p ^ 2 * T v 1) * (p ^ 2 * T v' 1) + (p ^ 2 * T v 2) * (p ^ 2 * T v' 2) := by unfold dot; ring
    rw [e, ← a 0, ← a 1, ← a 2, ← b 0, ← b 1, ← b 2]
    have W' : w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = p := W
    have h1 : dot v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := rfl
    have h2 : dot v' w = v' 0 * w 0 + v' 1 * w 1 + v' 2 * w 2 := rfl
    have h3 : dot v v' = v 0 * v' 0 + v 1 * v' 1 + v 2 * v' 2 := rfl
    rw [h3]
    linear_combination 4 * dot v w * dot v' w * W' + 2 * p * dot v w * h2 + 2 * p * dot v' w * h1
  · funext i
    refine mul_left_cancel₀ p2 ?_
    have a := hT v hv i; have b := hT (-v) (cn v hv) i
    rw [neg] at b
    simp only [Pi.neg_apply] at b ⊢
    linear_combination -b - a
  · have d := wx u (mem_smul p0 hK)
    have u6 : dot u u ≤ 6 := by rcases hu with h | h | h | h | h <;> omega
    have cs : dot u w ^ 2 ≤ dot u u * dot w w := by unfold dot; nlinarith [sq_nonneg (u 0 * w 1 - u 1 * w 0), sq_nonneg (u 1 * w 2 - u 2 * w 1), sq_nonneg (u 2 * w 0 - u 0 * w 2)]
    have z : dot u w = 0 := by
      obtain ⟨k, hk⟩ := d
      rw [W, hk] at cs
      have : k ^ 2 * p ≤ 6 := by
        by_contra q
        nlinarith
      have k0 : k = 0 := by
        by_contra q
        have : 0 < k ^ 2 := by positivity
        nlinarith
      rw [hk, k0, mul_zero]
    funext i
    refine mul_left_cancel₀ p2 ?_
    have a := hT _ hK i
    have e : dot (p • u) w = 0 := by
      have : dot (p • u) w = p * dot u w := by unfold dot; simp only [smul_apply']; ring
      rw [this, z, mul_zero]
    rw [e, smul_apply'] at a
    simp only [Pi.neg_apply]; linear_combination -a

/-- **The step exists for every isotropic line**, for a prime from eleven upwards. -/
theorem exists_step {p : ℤ} (hp : Prime p) (p11 : 11 ≤ p) {x : Z3} (xx : p ^ 2 ∣ dot x x) (hx : ¬∀ i, p ∣ x i) : ∃ T, Step p (Cell p x) T := by
  have p0 : 0 < p := by omega
  by_cases two : ∃ y z, Short (dot y y) ∧ Short (dot z z) ∧ p ∣ dot y x ∧ p ∣ dot z x ∧ dot (cross y z) (cross y z) ≠ 0
  · obtain ⟨y, z, hy, hz, a, b, c⟩ := two
    exact half_turn hp p11 xx hx hy hz a b c
  obtain ⟨g, h, hg, hh, e1, e2, e3⟩ := frame hp p0 xx hx
  obtain ⟨T, T1, T2⟩ := coords p0 xx hg hh e1 e2 e3
  by_cases one : ∃ y, Short (dot y y) ∧ p • y ∈ Cell p x
  · obtain ⟨y, hy, yK⟩ := one
    have n : dot (T (p • y)) (T (p • y)) = dot y y := by
      have := T1 _ yK _ yK
      refine mul_left_cancel₀ (pow_ne_zero 2 p0.ne') (this.trans ?_)
      unfold dot; simp only [smul_apply']; ring
    obtain ⟨s, s1, s2, s3⟩ := orbit (by rw [n]; exact hy) hy n
    refine ⟨fun v => s (T v), fun v hv v' hv' => by rw [s2, T1 v hv v' hv'], fun v hv => by rw [T2 v hv, s3], fun z hz zK => ?_⟩
    have := (pairs hz hy).2.1.resolve_left fun k => two ⟨z, y, hz, hy, mem_smul p0 zK, mem_smul p0 yK, k⟩
    rcases this with rfl | rfl
    · exact Or.inl s1
    · left; rw [smul_neg, T2 _ yK, s3, s1]
  · exact ⟨T, T1, T2, fun y hy k => absurd ⟨y, hy, k⟩ one⟩

end PrimeRetraction
