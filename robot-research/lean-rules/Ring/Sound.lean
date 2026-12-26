import Ring.Space
import Ring.Fans

/-! Soundness of the ring test: an embedding gives a labelling that passes. -/

open Matrix

namespace Ring

namespace Frame
variable (F : Frame)

/-- Coordinates of the projection on the plane orthogonal to `F.r`. -/
def c (v : V) : P2 := (v ⬝ᵥ F.a, v ⬝ᵥ F.e)

theorem c_smul (t : ℝ) (v : V) : F.c (t • v) = t • F.c v := by
  ext <;> simp [c]

theorem pd_c (v w : V) : pd (F.c v) (F.c w) = v ⬝ᵥ w - (v ⬝ᵥ F.r) * (w ⬝ᵥ F.r) := by
  rw [F.parseval v w]; simp [pd, c]; ring

theorem eq_of_c_eq_zero {v : V} (h : F.c v = 0) : v = (v ⬝ᵥ F.r) • F.r := by
  have h1 : v ⬝ᵥ F.a = 0 := congrArg Prod.fst h
  have h2 : v ⬝ᵥ F.e = 0 := congrArg Prod.snd h
  have := F.expand v
  rw [h1, h2] at this
  simpa using this

theorem c_ne_zero_of_planar {v : V} (h0 : v ≠ 0) (h : v ⬝ᵥ F.r = 0) : F.c v ≠ 0 := by
  intro hc
  apply h0
  have := F.eq_of_c_eq_zero hc
  rw [h] at this; simpa using this

theorem c_ne_zero {v : V} (h : ∀ t : ℝ, v ≠ t • F.r) : F.c v ≠ 0 :=
  fun hc => h _ (F.eq_of_c_eq_zero hc)

theorem planar_parallel {v w : V} (hv : v ⬝ᵥ F.r = 0) (hw : w ⬝ᵥ F.r = 0) {t : ℝ}
    (h : F.c w = t • F.c v) : w = t • v := by
  have h1 : w ⬝ᵥ F.a = t * (v ⬝ᵥ F.a) := congrArg Prod.fst h
  have h2 : w ⬝ᵥ F.e = t * (v ⬝ᵥ F.e) := congrArg Prod.snd h
  calc w = (w ⬝ᵥ F.r) • F.r + (w ⬝ᵥ F.a) • F.a + (w ⬝ᵥ F.e) • F.e := F.expand w
    _ = t • ((v ⬝ᵥ F.r) • F.r + (v ⬝ᵥ F.a) • F.a + (v ⬝ᵥ F.e) • F.e) := by
        rw [hw, hv, h1, h2]; simp [smul_add, smul_smul]
    _ = t • v := by rw [← F.expand v]

end Frame

/-! ### The labelling read from the embedding -/

section Label
variable {Kz : ℤ} (Fn : Fan Kz) (F : Frame) (x : ℕ → V)

/-- The position of a nonzero vector of the plane. -/
noncomputable def posOf (z : P2) : ℤ :=
  if h : z ≠ 0 then Classical.choose (Fn.cover z h) else 0

theorem posOf_spec {z : P2} (h : z ≠ 0) :
    0 ≤ posOf Fn z ∧ posOf Fn z < 8 * Kz ∧ At Fn.u (posOf Fn z) z := by
  unfold posOf; rw [dif_pos h]; exact Classical.choose_spec (Fn.cover z h)

theorem posOf_eq {z : P2} (h : z ≠ 0) {p : ℤ} (hp : At Fn.u p z) (h0 : 0 ≤ p)
    (h1 : p < 8 * Kz) : posOf Fn z = p := by
  obtain ⟨a, b, c⟩ := posOf_spec Fn h
  exact Fn.at_unique c hp ⟨a, b⟩ ⟨h0, h1⟩

/-- The arrow of a ray that is not in the plane: the projection of the representative
on the side of `F.r`. -/
noncomputable def arrow (v : ℕ) : P2 := F.c ((x v ⬝ᵥ F.r) • x v)

/-- The label of a vertex: `8K + d` for a ray in the plane whose line has direction `d`,
the position of the arrow otherwise. -/
noncomputable def label (v : ℕ) : ℕ :=
  if x v ⬝ᵥ F.r = 0 then
    (if posOf Fn (F.c (x v)) < 4 * Kz then 8 * Kz + posOf Fn (F.c (x v))
      else 4 * Kz + posOf Fn (F.c (x v))).toNat
  else (posOf Fn (arrow F x v)).toNat

/-- The hypotheses on the frame and the embedding that are used throughout. -/
structure Setup (G : Graph) (r : ℕ) : Prop where
  emb : IsEmbedding G x
  hr : r < G.n
  par : ∃ t : ℝ, t ≠ 0 ∧ F.r = t • x r

variable {Fn F x} {G : Graph} {r : ℕ}

theorem Setup.not_par (S : Setup F x G r) {v : ℕ} (hv : v < G.n) (hvr : v ≠ r) (t : ℝ) :
    x v ≠ t • F.r := by
  obtain ⟨s, _, hs⟩ := S.par
  rw [hs, smul_smul]
  exact S.emb.not_parallel r S.hr v hv (Ne.symm hvr) _

theorem Setup.planar_of_orth (S : Setup F x G r) {v : ℕ} (h : x r ⬝ᵥ x v = 0) :
    x v ⬝ᵥ F.r = 0 := by
  obtain ⟨s, _, hs⟩ := S.par
  rw [hs, dotProduct_smul, dotProduct_comm, h, smul_zero]

/-- A ray in the plane: its label is `8K + d`, where the position is `d` or `d + 4K`. -/
theorem label_planar (S : Setup F x G r) {v : ℕ} (hv : v < G.n) (h : x v ⬝ᵥ F.r = 0) :
    ∃ p : ℤ, At Fn.u p (F.c (x v)) ∧ 0 ≤ p ∧ p < 8 * Kz ∧
      (((label Fn F x v : ℕ) : ℤ) = 8 * Kz + p ∧ p < 4 * Kz ∨
        ((label Fn F x v : ℕ) : ℤ) = 4 * Kz + p ∧ 4 * Kz ≤ p) := by
  have hK := Fn.hK
  obtain ⟨a, b, c⟩ := posOf_spec Fn (F.c_ne_zero_of_planar (S.emb.ne_zero v hv) h)
  refine ⟨_, c, a, b, ?_⟩
  unfold label; rw [if_pos h]
  split_ifs with h4
  · left; exact ⟨by omega, h4⟩
  · right; exact ⟨by omega, by omega⟩

theorem arrow_ne_zero (S : Setup F x G r) {v : ℕ} (hv : v < G.n) (hvr : v ≠ r)
    (h : x v ⬝ᵥ F.r ≠ 0) : arrow F x v ≠ 0 := by
  apply F.c_ne_zero
  intro t ht
  have : x v = (t / (x v ⬝ᵥ F.r)) • F.r := by
    rw [div_eq_inv_mul, ← smul_smul, ← ht, smul_smul, inv_mul_cancel₀ h, one_smul]
  exact S.not_par hv hvr _ this

/-- A ray off the plane: its label is the position of its arrow. -/
theorem label_off (S : Setup F x G r) {v : ℕ} (hv : v < G.n) (hvr : v ≠ r)
    (h : x v ⬝ᵥ F.r ≠ 0) :
    At Fn.u (label Fn F x v : ℕ) (arrow F x v) ∧ ((label Fn F x v : ℕ) : ℤ) < 8 * Kz := by
  obtain ⟨a, b, c⟩ := posOf_spec Fn (arrow_ne_zero S hv hvr h)
  unfold label; rw [if_neg h]
  rw [Int.toNat_of_nonneg a]
  exact ⟨c, b⟩

theorem label_of_at (S : Setup F x G r) {v : ℕ} (hv : v < G.n) (h : x v ⬝ᵥ F.r = 0)
    {p : ℤ} (hp : At Fn.u p (F.c (x v))) (h0 : 0 ≤ p) (h1 : p < 8 * Kz) :
    ((label Fn F x v : ℕ) : ℤ) = 8 * Kz + p ∧ p < 4 * Kz ∨
      ((label Fn F x v : ℕ) : ℤ) = 4 * Kz + p ∧ 4 * Kz ≤ p := by
  obtain ⟨q, hq, q0, q1, hl⟩ := label_planar (Fn := Fn) S hv h
  have : q = p := Fn.at_unique hq hp ⟨q0, q1⟩ ⟨h0, h1⟩
  subst this; exact hl

/-- Rule (R1): orthogonal rays off the plane have arrows more than a quarter turn apart. -/
theorem off_off (S : Setup F x G r) {v w : ℕ} (hv : v < G.n) (hw : w < G.n) (hvr : v ≠ r)
    (hwr : w ≠ r) (h1 : x v ⬝ᵥ F.r ≠ 0) (h2 : x w ⬝ᵥ F.r ≠ 0) (ho : x v ⬝ᵥ x w = 0) :
    ¬ Fan.Close Kz (label Fn F x v : ℕ) (label Fn F x w : ℕ) ∧
    (((label Fn F x v : ℕ) : ℤ) % 2 = 0 → ((label Fn F x w : ℕ) : ℤ) % 2 = 0 →
      ¬ (((label Fn F x w : ℕ) : ℤ) - (label Fn F x v : ℕ) = 2 * Kz ∨
         ((label Fn F x w : ℕ) : ℤ) - (label Fn F x v : ℕ) = -(2 * Kz) ∨
         ((label Fn F x w : ℕ) : ℤ) - (label Fn F x v : ℕ) = 6 * Kz ∨
         ((label Fn F x w : ℕ) : ℤ) - (label Fn F x v : ℕ) = -(6 * Kz))) := by
  obtain ⟨av, _⟩ := label_off (Fn := Fn) S hv hvr h1
  obtain ⟨aw, _⟩ := label_off (Fn := Fn) S hw hwr h2
  have neg : pd (arrow F x v) (arrow F x w) < 0 := by
    unfold arrow
    rw [F.pd_c]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, ho]
    have : 0 < (x v ⬝ᵥ F.r) ^ 2 * (x w ⬝ᵥ F.r) ^ 2 := by positivity
    nlinarith
  refine ⟨fun hc => ?_, fun e1 e2 hc => ?_⟩
  · have := Fn.pos_close av aw hc; linarith
  · have := Fn.zero_quarter av aw e1 e2 hc; linarith

/-- Rule (R2): a ray off the plane orthogonal to a ray in the plane. -/
theorem off_in (S : Setup F x G r) {v w : ℕ} (hv : v < G.n) (hw : w < G.n) (hvr : v ≠ r)
    (h1 : x v ⬝ᵥ F.r ≠ 0) (h2 : x w ⬝ᵥ F.r = 0) (ho : x v ⬝ᵥ x w = 0) :
    8 * Kz ≤ (label Fn F x w : ℕ) ∧ ((label Fn F x w : ℕ) : ℤ) < 12 * Kz ∧
    ((label Fn F x v : ℕ) : ℤ) < 8 * Kz ∧
    (((label Fn F x v : ℕ) : ℤ) - ((label Fn F x w : ℕ) - 8 * Kz) = 2 * Kz ∨
     ((label Fn F x v : ℕ) : ℤ) - ((label Fn F x w : ℕ) - 8 * Kz) = -(2 * Kz) ∨
     ((label Fn F x v : ℕ) : ℤ) - ((label Fn F x w : ℕ) - 8 * Kz) = 6 * Kz) := by
  have hK := Fn.hK
  obtain ⟨av, bv⟩ := label_off (Fn := Fn) S hv hvr h1
  obtain ⟨q, aw, q0, q1, hl⟩ := label_planar (Fn := Fn) S hw h2
  have z : pd (arrow F x v) (F.c (x w)) = 0 := by
    unfold arrow
    rw [F.pd_c]
    simp only [smul_dotProduct, smul_eq_mul, ho, h2]; ring
  have := Fn.orth_quarter av aw z (by omega)
  omega

/-- Rule (R3): two orthogonal rays in the plane. -/
theorem in_in (S : Setup F x G r) {v w : ℕ} (hv : v < G.n) (hw : w < G.n)
    (h1 : x v ⬝ᵥ F.r = 0) (h2 : x w ⬝ᵥ F.r = 0) (ho : x v ⬝ᵥ x w = 0) :
    8 * Kz ≤ (label Fn F x v : ℕ) ∧ ((label Fn F x v : ℕ) : ℤ) < 12 * Kz ∧
    8 * Kz ≤ (label Fn F x w : ℕ) ∧ ((label Fn F x w : ℕ) : ℤ) < 12 * Kz ∧
    (((label Fn F x w : ℕ) : ℤ) - (label Fn F x v : ℕ) = 2 * Kz ∨
     ((label Fn F x w : ℕ) : ℤ) - (label Fn F x v : ℕ) = -(2 * Kz)) := by
  have hK := Fn.hK
  obtain ⟨p, av, p0, p1, hlv⟩ := label_planar (Fn := Fn) S hv h1
  obtain ⟨q, aw, q0, q1, hlw⟩ := label_planar (Fn := Fn) S hw h2
  have z : pd (F.c (x v)) (F.c (x w)) = 0 := by
    rw [F.pd_c, ho, h1]; ring
  have := Fn.orth_quarter av aw z (by omega)
  omega

/-- Two different rays in the plane are not on the same line of the fan. -/
theorem in_inj (S : Setup F x G r) {v w : ℕ} (hv : v < G.n) (hw : w < G.n) (hvw : v ≠ w)
    (h1 : x v ⬝ᵥ F.r = 0) (h2 : x w ⬝ᵥ F.r = 0)
    (he : label Fn F x v = label Fn F x w) (h2' : ((label Fn F x v : ℕ) : ℤ) % 2 = 0) :
    False := by
  have hK := Fn.hK
  obtain ⟨p, av, p0, p1, hlv⟩ := label_planar (Fn := Fn) S hv h1
  obtain ⟨q, aw, q0, q1, hlw⟩ := label_planar (Fn := Fn) S hw h2
  rw [← he] at hlw
  obtain ⟨t, ht⟩ := Fn.parallel_of_even av aw (by omega) (by omega)
  exact S.emb.not_parallel v hv w hw hvw t (F.planar_parallel h1 h2 ht)

end Label
end Ring
