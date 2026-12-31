import ParityBlocks.Place
import PathSigns.Sound

/-!
# The four graphs of 057zzay that need more than signs along paths (sections 3 and 4)

READ THIS.  `hard_refuted`: the four graphs on 22 rays have no embedding.  Three by a chain of cross products with two parameters `a, b > 0` and a right angle whose dot has terms of one sign only (section 4 of the
text); one by signs with the identity `u · v = Σ (u · z)(v · z)` over the basis `0, 2, 3` (section 3, the basis test) at the pairs `4, 12` and `4, 13`.  Nothing is assumed.  Written by search/gen_hard.py.
-/

open scoped InnerProductSpace
open TriangleRules PathSigns ThreeSquares
open SevenAndThree (RealRays)

namespace ParityBlocks

instance (n len b : ℕ) : DecidableRel (digitGraph n len b).Adj := fun v w => inferInstanceAs (Decidable (v ≠ w ∧ _ = true))

def hard0 : ℕ := 0x15628824101205005004004808802040024000690008002300161022880
def hard1 : ℕ := 0x1522882520220c0210110108002000d0208000a04420020900405001848
def hard2 : ℕ := 0x152288252022080210220208088020401a0010281020002900124000458
def hard3 : ℕ := 0x1522882420220802102802280a00224022100020023a000200421002418

theorem no0 {x : Fin 22 → E} (hx : RealRays x) (o : ∀ i j, (digitGraph 22 234 hard0).Adj i j → ⟪x i, x j⟫_ℝ = 0) : False := by
  obtain ⟨φ, a, b, a0, b0, h5, h8, h9, h10, h12⟩ := normal hx (i := 5) (j := 8) (k := 9) (p := 10) (q := 12) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
  have H := RealRays.map hx φ
  replace o : ∀ i j, (digitGraph 22 234 hard0).Adj i j → ⟪φ (x i), φ (x j)⟫_ℝ = 0 := fun i j e => by rw [φ.inner_map_map]; exact o i j e
  obtain ⟨h11, -⟩ := step H (p := 11) (q := 8) (r := 10) h8 h10 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (a) (0) (-1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h13, -⟩ := step H (p := 13) (q := 9) (r := 12) h9 h12 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-b) (1) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h20, -⟩ := step H (p := 20) (q := 11) (r := 13) h11 h13 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (1) (b) (a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h21, -⟩ := step H (p := 21) (q := 10) (r := 12) h10 h12 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a * b) (a) (b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h6, -⟩ := step H (p := 6) (q := 10) (r := 21) h10 h21 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a ^ 2) (-a ^ 2 * b - b) (a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h14, -⟩ := step H (p := 14) (q := 11) (r := 20) h11 h20 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (b) (-a ^ 2 - 1) (a * b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h16, -⟩ := step H (p := 16) (q := 12) (r := 21) h12 h21 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (b ^ 2) (-b) (a * b ^ 2 + a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h19, -⟩ := step H (p := 19) (q := 20) (r := 13) h20 h13 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a) (-a * b) (b ^ 2 + 1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h7, -⟩ := step H (p := 7) (q := 6) (r := 14) h6 h14 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a * b ^ 2 + a) (a * b) (b ^ 2 + a ^ 2) (a ^ 2 + 1) (by ring) (by ring) (by ring)
  obtain ⟨h17, -⟩ := step H (p := 17) (q := 16) (r := 19) h16 h19 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (a ^ 2 * b - b) (-b ^ 2 - a ^ 2) (-a * b) (b ^ 2 + 1) (by ring) (by ring) (by ring)
  obtain ⟨h3, -⟩ := step H (p := 3) (q := 6) (r := 7) h6 h7 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a ^ 2 * b ^ 3 - a ^ 4 * b - b ^ 3 - 2 * a ^ 2 * b) (a ^ 4 + a ^ 2) (-a ^ 3 * b ^ 3 - a * b ^ 3 + a * b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h2, -⟩ := step H (p := 2) (q := 3) (r := 5) h3 h5 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (0) (-a ^ 2 * b ^ 3 - b ^ 3 + b) (-a ^ 3 - a) (a) (by ring) (by ring) (by ring)
  obtain ⟨h4, -⟩ := step H (p := 4) (q := 2) (r := 5) h2 h5 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (0) (-a ^ 3 - a) (a ^ 2 * b ^ 3 + b ^ 3 - b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h18, -⟩ := step H (p := 18) (q := 19) (r := 17) h19 h17 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (b ^ 4 + 2 * a ^ 2 * b ^ 2 + b ^ 2 + a ^ 2) (a ^ 2 * b ^ 3 - b ^ 3 - b) (a ^ 3 * b ^ 2 + a ^ 3) (1) (by ring) (by ring) (by ring)
  have last := h4.zero h18 (o _ _ (by decide +kernel))
  have : 0 < a ^ 5 * b ^ 5 + a ^ 3 * b ^ 5 + a * b ^ 3 + a * b := by positivity
  linarith

theorem no1 {x : Fin 22 → E} (hx : RealRays x) (o : ∀ i j, (digitGraph 22 234 hard1).Adj i j → ⟪x i, x j⟫_ℝ = 0) : False := by
  obtain ⟨φ, a, b, a0, b0, h18, h6, h10, h3, h11⟩ := normal hx (i := 18) (j := 6) (k := 10) (p := 3) (q := 11) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
  have H := RealRays.map hx φ
  replace o : ∀ i j, (digitGraph 22 234 hard1).Adj i j → ⟪φ (x i), φ (x j)⟫_ℝ = 0 := fun i j e => by rw [φ.inner_map_map]; exact o i j e
  obtain ⟨h5, -⟩ := step H (p := 5) (q := 11) (r := 10) h11 h10 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (b) (-1) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h7, -⟩ := step H (p := 7) (q := 3) (r := 6) h3 h6 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a) (0) (1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h2, -⟩ := step H (p := 2) (q := 3) (r := 5) h3 h5 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (a) (a * b) (-1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h12, -⟩ := step H (p := 12) (q := 11) (r := 7) h11 h7 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (b) (-1) (a * b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h4, -⟩ := step H (p := 4) (q := 2) (r := 5) h2 h5 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-1) (-b) (-a * b ^ 2 - a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h13, -⟩ := step H (p := 13) (q := 12) (r := 7) h12 h7 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-1) (-a ^ 2 * b - b) (-a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h15, -⟩ := step H (p := 15) (q := 18) (r := 13) h18 h13 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (0) (a) (-a ^ 2 * b - b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h19, -⟩ := step H (p := 19) (q := 18) (r := 15) h18 h15 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (0) (a ^ 2 * b + b) (a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h21, -⟩ := step H (p := 21) (q := 11) (r := 12) h11 h12 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (a * b ^ 2) (-a * b) (-b ^ 2 - 1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h9, -⟩ := step H (p := 9) (q := 19) (r := 4) h19 h4 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a ^ 3 * b ^ 3 - a * b ^ 3 - a ^ 3 * b) (-a) (a ^ 2 * b + b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h20, -⟩ := step H (p := 20) (q := 19) (r := 21) h19 h21 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a ^ 2 * b ^ 2 - b ^ 2 - 1) (a ^ 2 * b) (-a ^ 3 * b ^ 2 - a * b ^ 2) (b) (by ring) (by ring) (by ring)
  have last := h9.zero h20 (o _ _ (by decide +kernel))
  have : 0 < a ^ 5 * b ^ 5 + 2 * a ^ 3 * b ^ 5 + a * b ^ 5 := by positivity
  linarith

theorem no2 {x : Fin 22 → E} (hx : RealRays x) (o : ∀ i j, (digitGraph 22 234 hard2).Adj i j → ⟪x i, x j⟫_ℝ = 0) : False := by
  obtain ⟨φ, a, b, a0, b0, h12, h10, h16, h11, h9⟩ := normal hx (i := 12) (j := 10) (k := 16) (p := 11) (q := 9) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (by decide) (by decide) (by decide) (by decide)
  have H := RealRays.map hx φ
  replace o : ∀ i j, (digitGraph 22 234 hard2).Adj i j → ⟪φ (x i), φ (x j)⟫_ℝ = 0 := fun i j e => by rw [φ.inner_map_map]; exact o i j e
  obtain ⟨h5, -⟩ := step H (p := 5) (q := 11) (r := 10) h11 h10 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a) (0) (1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h17, -⟩ := step H (p := 17) (q := 16) (r := 9) h16 h9 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-b) (1) (0) (1) (by ring) (by ring) (by ring)
  obtain ⟨h4, -⟩ := step H (p := 4) (q := 9) (r := 5) h9 h5 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (b) (-1) (a * b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h20, -⟩ := step H (p := 20) (q := 17) (r := 11) h17 h11 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (a) (a * b) (-1) (1) (by ring) (by ring) (by ring)
  obtain ⟨h2, -⟩ := step H (p := 2) (q := 4) (r := 5) h4 h5 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-1) (-a ^ 2 * b - b) (-a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h14, -⟩ := step H (p := 14) (q := 11) (r := 20) h11 h20 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a ^ 2 * b) (a ^ 2 + 1) (a * b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h21, -⟩ := step H (p := 21) (q := 17) (r := 20) h17 h20 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-1) (-b) (-a * b ^ 2 - a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h13, -⟩ := step H (p := 13) (q := 12) (r := 21) h12 h21 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (0) (a * b ^ 2 + a) (-b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h6, -⟩ := step H (p := 6) (q := 12) (r := 13) h12 h13 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (0) (b) (a * b ^ 2 + a) (1) (by ring) (by ring) (by ring)
  obtain ⟨h3, -⟩ := step H (p := 3) (q := 2) (r := 6) h2 h6 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a ^ 3 * b ^ 3 - a * b ^ 3 - a ^ 3 * b) (a * b ^ 2 + a) (-b) (1) (by ring) (by ring) (by ring)
  obtain ⟨h7, -⟩ := step H (p := 7) (q := 6) (r := 14) h6 h14 (by decide) (o _ _ (by decide +kernel)) (o _ _ (by decide +kernel)) (-a ^ 2 * b ^ 2 - a ^ 2 - 1) (-a ^ 2 * b ^ 3 - a ^ 2 * b) (a * b ^ 2) (a) (by ring) (by ring) (by ring)
  have last := h3.zero h7 (o _ _ (by decide +kernel))
  have : 0 < a ^ 5 * b ^ 5 + 2 * a ^ 5 * b ^ 3 + a ^ 5 * b := by positivity
  linarith

/-! ### The basis test -/

theorem two_ne : ∀ r s t : ZMod 2, ¬(r = s ∧ s = t) → r + 1 + s = 0 ∨ s + t + 1 = 0 := by decide

/-- **The basis test** for two rays `u, v` and a basis `a, b, c` with `u` at a right angle to `c`: the signs of `-u·v`, `(u·a)(v·a)`, `(u·b)(v·b)` are not equal. -/
theorem basis_signs {V : Type*} {G : SimpleGraph V} {x : V → E} (h : UnitRays G x) {u v a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) (uc : G.Adj u c)
    (uv : ⟪x u, x v⟫_ℝ ≠ 0) (ua : ⟪x u, x a⟫_ℝ ≠ 0) (va : ⟪x v, x a⟫_ℝ ≠ 0) (ub : ⟪x u, x b⟫_ℝ ≠ 0) (vb : ⟪x v, x b⟫_ℝ ≠ 0) :
    bit ⟪x u, x v⟫_ℝ + (bit ⟪x u, x a⟫_ℝ + bit ⟪x v, x a⟫_ℝ) = 0 ∨ bit ⟪x u, x a⟫_ℝ + bit ⟪x v, x a⟫_ℝ + (bit ⟪x u, x b⟫_ℝ + bit ⟪x v, x b⟫_ℝ) + 1 = 0 := by
  have e := (show IsFrame (x a) (x b) (x c) from ⟨h.unit a, h.unit b, h.unit c, h.orth _ _ ab, h.orth _ _ ac, h.orth _ _ bc⟩).inner (x u) (x v)
  rw [h.orth _ _ uc] at e
  have n := not_same (neg_ne_zero.2 uv) (show -⟪x u, x v⟫_ℝ + ⟪x u, x a⟫_ℝ * ⟪x v, x a⟫_ℝ + ⟪x u, x b⟫_ℝ * ⟪x v, x b⟫_ℝ = 0 by rw [e]; ring)
  rw [bit_neg' uv, bit_mul ua va, bit_mul ub vb] at n
  revert n
  generalize bit _ = p; generalize bit _ = q; generalize bit _ = r; generalize bit _ = s; generalize bit _ = t
  revert p q r s t; decide

set_option maxRecDepth 100000 in
theorem no3 : ¬∃ x, IsEmbedding (digitGraph 22 234 hard3) x := fun ⟨_, hx⟩ => by
  obtain ⟨y, h⟩ := exists_unit hx
  have R := read_digits (n := 22) (len := 234) (bits := hard3) (by decide) (by decide +kernel)
  have S := h.signSystem
  have w : ∀ {p q : Fin 22} (a b : Fin 22), (digitGraph 22 234 hard3).Adj p a ∧ (digitGraph 22 234 hard3).Adj a b ∧ (digitGraph 22 234 hard3).Adj b q ∧ p ≠ b ∧ a ≠ q → ⟪y p, y q⟫_ℝ ≠ 0 :=
    fun a b k => h.dot_ne ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩
  have k12 := basis_signs h (u := 4) (v := 12) (a := 0) (b := 3) (c := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (w (p := 4) (q := 12) 8 16 (by decide +kernel)) (w (p := 4) (q := 0) 2 3 (by decide +kernel)) (w (p := 12) (q := 0) 6 3 (by decide +kernel)) (w (p := 4) (q := 3) 2 0 (by decide +kernel)) (w (p := 12) (q := 3) 13 6 (by decide +kernel))
  have k13 := basis_signs h (u := 4) (v := 13) (a := 0) (b := 3) (c := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (w (p := 4) (q := 13) 8 12 (by decide +kernel)) (w (p := 4) (q := 0) 2 3 (by decide +kernel)) (w (p := 13) (q := 0) 6 3 (by decide +kernel)) (w (p := 4) (q := 3) 2 0 (by decide +kernel)) (w (p := 13) (q := 3) 12 6 (by decide +kernel))
  have one : ∀ z : ZMod 2, z = 0 → z ≠ 1 := by decide
  -- the values of the two alternatives
  have A : ∀ v < 22, bit ⟪y 4, y (Fin.ofNat 22 v)⟫_ℝ + (bit ⟪y 4, y 0⟫_ℝ + bit ⟪y (Fin.ofNat 22 v), y 0⟫_ℝ) = 0 →
      ∀ acc, ev (value (fun i => (⟨i % 22, Nat.mod_lt _ (by decide)⟩ : Fin 22)) (fun p q => bit ⟪y p, y q⟫_ℝ) fun c a b => bit (W (y a) (y c) (y b))) (dt 4 v (dt 4 0 (dt v 0 acc))) =
        ev (value (fun i => (⟨i % 22, Nat.mod_lt _ (by decide)⟩ : Fin 22)) (fun p q => bit ⟪y p, y q⟫_ℝ) fun c a b => bit (W (y a) (y c) (y b))) acc := fun v hv k acc => by
    rw [ev_dt S (by decide) (by omega), ev_dt S (by decide) (by decide), ev_dt S (by omega) (by decide)]
    refine Eq.trans ?_ ((congrArg (ev _ acc + ·) k).trans (add_zero _))
    change ev _ acc + bit ⟪y (Fin.ofNat 22 v), y 0⟫_ℝ + bit ⟪y 4, y 0⟫_ℝ + bit ⟪y 4, y (Fin.ofNat 22 v)⟫_ℝ = _
    ring
  have B : ∀ v < 22, bit ⟪y 4, y 0⟫_ℝ + bit ⟪y (Fin.ofNat 22 v), y 0⟫_ℝ + (bit ⟪y 4, y 3⟫_ℝ + bit ⟪y (Fin.ofNat 22 v), y 3⟫_ℝ) + 1 = 0 →
      ∀ acc, ev (value (fun i => (⟨i % 22, Nat.mod_lt _ (by decide)⟩ : Fin 22)) (fun p q => bit ⟪y p, y q⟫_ℝ) fun c a b => bit (W (y a) (y c) (y b))) (Nat.xor (dt 4 0 (dt v 0 (dt 4 3 (dt v 3 acc)))) 1) =
        ev (value (fun i => (⟨i % 22, Nat.mod_lt _ (by decide)⟩ : Fin 22)) (fun p q => bit ⟪y p, y q⟫_ℝ) fun c a b => bit (W (y a) (y c) (y b))) acc := fun v hv k acc => by
    rw [ev_xor, ev_one, ev_dt S (by decide) (by decide), ev_dt S (by omega) (by decide), ev_dt S (by decide) (by decide), ev_dt S (by omega) (by decide)]
    refine Eq.trans ?_ ((congrArg (ev _ acc + ·) k).trans (add_zero _))
    change ev _ acc + bit ⟪y (Fin.ofNat 22 v), y 3⟫_ℝ + bit ⟪y 4, y 3⟫_ℝ + bit ⟪y (Fin.ofNat 22 v), y 0⟫_ℝ + bit ⟪y 4, y 0⟫_ℝ + 1 = _
    ring
  rcases k12 with k | k
  · exact one _ ((A 12 (by decide) k 0).trans (ev_zero _)) (go_one S R (show go 234 (2 * hard3) 50 isOne 0x73d726b1107c96f93cee73cee9418d4418d92d4d830cd430cd6410c2250c3354b7c96a7acaa52caa331099418693ce65bce64b8e673d65724854248541045290456b1046a8a400c4473ce35bce34b8e3534c371cc35944351443490431880352ca26a8a272482620825148271c62698626186210c02618603986038c40 (dt 4 12 (dt 4 0 (dt 12 0 0))) = true by decide +kernel))
  · rcases k13 with l | l
    · exact one _ (((A 13 (by decide) l _).trans (B 12 (by decide) k 0)).trans (ev_zero _))
        (go_one S R (show go 234 (2 * hard3) 59 isOne 0x335555bdd43bdd43b93473d726b1107c96f7512e93cee73cee9418d4418d6d54d92d4d830cd6b0cd430cd6410c634cca554b6d54b3354b6a8ab7c96a7acaaab588ad12875128724884248894186ab58693ce65bce6a5545a248542485410452904500c45ad124aa8a46a8a45bce34b8e3634c3430c3594434904341043208037aca27248279c6271c6210c02698606186029040 (dt 4 13 (dt 4 0 (dt 13 0 (Nat.xor (dt 4 0 (dt 12 0 (dt 4 3 (dt 12 3 0)))) 1)))) = true by decide +kernel))
    · exact one _ (((B 13 (by decide) l _).trans (B 12 (by decide) k 0)).trans (ev_zero _))
        (go_one S R (show go 234 (2 * hard3) 6 isOne 0x6b0cd634cc634c36b0c36986061860 (Nat.xor (dt 4 0 (dt 13 0 (dt 4 3 (dt 13 3 (Nat.xor (dt 4 0 (dt 12 0 (dt 4 3 (dt 12 3 0)))) 1))))) 1) = true by decide +kernel))

/-- The four graphs. -/
def hards : List ℕ := [hard0, hard1, hard2, hard3]

theorem hard_refuted : (∀ b ∈ hards, b < 64 ^ 39) ∧ ∀ b ∈ hards, ThreeSquares.NotEmbeddable (g6Of 22 39 b) := by
  have small : ∀ b ∈ hards, b < 64 ^ 39 := by decide +kernel
  refine ⟨small, fun b hb => (notEmbeddable_iff (by decide) (small b hb)).2 ?_⟩
  have rays : ∀ {G : SimpleGraph (Fin 22)} {x : Fin 22 → E}, IsEmbedding G x → RealRays x := fun h => ⟨h.ne_zero, h.not_parallel⟩
  simp only [hards, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact fun ⟨x, h⟩ => no0 (rays h) h.orth
  · exact fun ⟨x, h⟩ => no1 (rays h) h.orth
  · exact fun ⟨x, h⟩ => no2 (rays h) h.orth
  · exact no3

end ParityBlocks
