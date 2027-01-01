import PairTypes.Coordinates

/-! # Dropping `A`, `B`, `D` with slopes for the middle coordinate one (064x, section 3) -/

open scoped InnerProductSpace
open TriangleRules Exchange Cutting SharedRays StarFilling FiveTools FirstTypes

namespace PairTypes

/-- Vectors `κ(q - r, a, aq)`, `κ > 0`, `q` from `lo` to `hi`. -/
def SA (a r lo hi : ℝ) : Set E := {w | ∃ κ q : ℝ, 0 < κ ∧ lo ≤ q ∧ q ≤ hi ∧ w = !₂[κ * (q - r), κ * a, κ * (a * q)]}

/-- Vectors `κ(0, 1, q)`. -/
def SB (lo hi : ℝ) : Set E := {w | ∃ κ q : ℝ, 0 < κ ∧ lo ≤ q ∧ q ≤ hi ∧ w = !₂[0, κ, κ * q]}

theorem v3 {a b c a' b' c' : ℝ} (h1 : a = a') (h2 : b = b') (h3 : c = c') : (!₂[a, b, c] : E) = !₂[a', b', c'] := by subst h1 h2 h3; rfl

theorem add3 (a b c a' b' c' : ℝ) : (!₂[a, b, c] : E) + !₂[a', b', c'] = !₂[a + a', b + b', c + c'] := by ext i; fin_cases i <;> simp

theorem memA {a r lo hi w0 w1 w2 : ℝ} (a0 : 0 < a) (e : a * w0 + r * w1 - w2 = 0) (h1 : 0 < w1) (h2 : lo * w1 ≤ w2) (h3 : w2 ≤ hi * w1) : (!₂[w0, w1, w2] : E) ∈ SA a r lo hi :=
  ⟨w1 / a, w2 / w1, by positivity, (le_div_iff₀ h1).2 h2, (div_le_iff₀ h1).2 h3, v3 (by field_simp; linarith) (by field_simp) (by field_simp)⟩

theorem memB {lo hi w0 w1 w2 : ℝ} (e : w0 = 0) (h1 : 0 < w1) (h2 : lo * w1 ≤ w2) (h3 : w2 ≤ hi * w1) : (!₂[w0, w1, w2] : E) ∈ SB lo hi :=
  ⟨w1, w2 / w1, h1, (le_div_iff₀ h1).2 h2, (div_le_iff₀ h1).2 h3, v3 e rfl (by field_simp)⟩

/-- Weighted mean. -/
theorem mean {κ κ' q q' lo hi : ℝ} (h : 0 < κ) (h' : 0 < κ') (h1 : lo ≤ q) (h1' : lo ≤ q') (h2 : q ≤ hi) (h2' : q' ≤ hi) : lo ≤ (κ * q + κ' * q') / (κ + κ') ∧ (κ * q + κ' * q') / (κ + κ') ≤ hi := by
  have s := add_pos h h'
  rw [le_div_iff₀ s, div_le_iff₀ s]
  have := mul_le_mul_of_nonneg_left h1 h.le; have := mul_le_mul_of_nonneg_left h1' h'.le; have := mul_le_mul_of_nonneg_left h2 h.le; have := mul_le_mul_of_nonneg_left h2' h'.le
  constructor <;> linarith

/-- A symmetric bilinear form is positive on an interval if it is at the three corners. -/
theorem corners {A B C lo hi q q' : ℝ} (h1 : 0 < A + B * (lo + hi) + C * (lo * hi)) (h2 : 0 < A + B * (lo + lo) + C * (lo * lo)) (h3 : 0 < A + B * (hi + hi) + C * (hi * hi)) (a1 : lo ≤ q) (a2 : q ≤ hi) (b1 : lo ≤ q') (b2 : q' ≤ hi) :
    0 < A + B * (q + q') + C * (q * q') := by
  have aff : ∀ α β s : ℝ, lo ≤ s → s ≤ hi → 0 < α + β * lo → 0 < α + β * hi → 0 < α + β * s := fun α β s s1 s2 h h' => by
    rcases le_total 0 β with c | c
    · have := mul_le_mul_of_nonneg_left s1 c; linarith
    · have := mul_le_mul_of_nonpos_left s2 c; linarith
  have e : ∀ s, 0 < A + B * (s + lo) + C * (s * lo) → 0 < A + B * (s + hi) + C * (s * hi) → 0 < A + B * (s + q') + C * (s * q') := fun s h h' => by
    have := aff (A + B * s) (B + C * s) q' b1 b2 (by linarith) (by linarith); linarith
  have u := e lo h2 h1
  have v := e hi (by linarith) h3
  have := aff (A + B * q') (B + C * q') q a1 a2 (by linarith) (by linarith); linarith

/-- The conditions for a prescribed vector. -/
structure OkM (a r d α Q β Q' v0 v1 v2 : ℝ) : Prop where
  v10 : 0 < v1
  b1 : β * v1 ≤ v2
  b2 : v2 ≤ Q' * v1
  a0 : 0 < (a ^ 2 + 1) * v1 - r * (a * v0 - v2)
  a1 : α * ((a ^ 2 + 1) * v1 - r * (a * v0 - v2)) ≤ (a ^ 2 + r ^ 2) * v2 + a * v0 + r * v1
  a2 : (a ^ 2 + r ^ 2) * v2 + a * v0 + r * v1 ≤ Q * ((a ^ 2 + 1) * v1 - r * (a * v0 - v2))
  c1 : β * ((1 + d ^ 2) * v1) ≤ v2 - d * v0
  c2 : v2 - d * v0 ≤ Q' * ((1 + d ^ 2) * v1)
  d0 : 0 < (1 + a ^ 2) * ((1 + d ^ 2) * v1) + r * (1 + a * d) * (v2 - d * v0)
  d1 : α * ((1 + a ^ 2) * ((1 + d ^ 2) * v1) + r * (1 + a * d) * (v2 - d * v0)) ≤ r * ((1 + d ^ 2) * v1) + (a ^ 2 + r ^ 2 - a * d) * (v2 - d * v0)
  d2 : r * ((1 + d ^ 2) * v1) + (a ^ 2 + r ^ 2 - a * d) * (v2 - d * v0) ≤ Q * ((1 + a ^ 2) * ((1 + d ^ 2) * v1) + r * (1 + a * d) * (v2 - d * v0))

/-- **Dropping `A = (a,r,-1)`, `B = (1,0,0)`, `D = (1,0,d)`**, keeping the fifth and the fourth named ray. -/
theorem drop_ABD {V : Type} {y : V → E} {F : Finset (Finset V)} {t₀ : Finset V} {z : Fin 5 → V} {ax : Fin 3 → V} (k : Five y F t₀ single z ax) {m n o u w : Fin 5} (mn : m ≠ n) (mo : m ≠ o) (no : n ≠ o)
    (uw : ∀ p, p ≠ m → p ≠ n → p ≠ o → p = u ∨ p = w) {j : Fin 3} (hj : ∀ p, p ≠ m → p ≠ n → p ≠ o → single p ≠ some j)
    {a r d α Q β Q' : ℝ} (ym : y (z m) = !₂[a, r, -1]) (yn : y (z n) = !₂[1, 0, 0]) (yo : y (z o) = !₂[1, 0, d]) (a0 : 0 < a)
    (wA : 0 < (α - r) * (Q - r) + a ^ 2 * (1 + α * Q)) (wB : 0 < 1 + β * Q') (αβ : β ≤ α) (QQ : Q ≤ Q')
    (BA : ∀ q, β ≤ q → q ≤ Q' → 0 < 1 + a ^ 2 + r * q ∧ α * (1 + a ^ 2 + r * q) ≤ r + (a ^ 2 + r ^ 2) * q ∧ r + (a ^ 2 + r ^ 2) * q ≤ Q * (1 + a ^ 2 + r * q))
    (AD : ∀ q, α ≤ q → q ≤ Q → β * ((1 + d ^ 2) * a) ≤ (a - d) * q + r * d ∧ (a - d) * q + r * d ≤ Q' * ((1 + d ^ 2) * a))
    (DA : ∀ q, β ≤ (1 + d ^ 2) * q → (1 + d ^ 2) * q ≤ Q' → 0 < 1 + a ^ 2 + r * (1 + a * d) * q ∧ α * (1 + a ^ 2 + r * (1 + a * d) * q) ≤ r + (a ^ 2 + r ^ 2 - a * d) * q ∧ r + (a ^ 2 + r ^ 2 - a * d) * q ≤ Q * (1 + a ^ 2 + r * (1 + a * d) * q))
    (r1 : α ≤ r) (r2 : r ≤ Q) (q₀ : ℝ) (hq : q₀ * (1 + a * d) = r) (q01 : α ≤ q₀) (q02 : q₀ ≤ Q) (β0 : β ≤ 0) (Q0 : 0 ≤ Q')
    (hf : (∃ κ q : ℝ, κ ≠ 0 ∧ α ≤ q ∧ q ≤ Q ∧ y (ax j) = κ • !₂[q - r, a, a * q]) ∨ ∃ κ q : ℝ, κ ≠ 0 ∧ β ≤ q ∧ q ≤ Q' ∧ y (ax j) = κ • !₂[0, 1, q])
    {u0 u1 u2 w0 w1 w2 : ℝ} (yu : y (z u) = !₂[u0, u1, u2]) (yw : y (z w) = !₂[w0, w1, w2]) (oku : OkM a r d α Q β Q' u0 u1 u2) (okw : OkM a r d α Q β Q' w0 w1 w2)
    (pos : 0 < (1 + d ^ 2) * (u0 * w0 + u1 * w1 + u2 * w2) - (u0 + d * u2) * (w0 + d * w2)) : False := by
  have J0 : 0 < 1 + d ^ 2 := by positivity
  have AA : 0 < 1 + a ^ 2 + r ^ 2 := by positivity
  have a2 : 0 < a ^ 2 := by positivity
  have fv : ∃ f : E, (∃ κ : ℝ, κ ≠ 0 ∧ y (ax j) = κ • f) ∧ (f ∈ SA a r α Q ∨ f ∈ SB β Q') := by
    rcases hf with ⟨κ, q, h1, h2, h3, h4⟩ | ⟨κ, q, h1, h2, h3, h4⟩
    · exact ⟨_, ⟨κ, h1, h4⟩, Or.inl (memA a0 (by ring) a0 (by have := mul_le_mul_of_nonneg_right h2 a0.le; linarith) (by have := mul_le_mul_of_nonneg_right h3 a0.le; linarith))⟩
    · exact ⟨_, ⟨κ, h1, h4⟩, Or.inr (memB rfl one_pos (by linarith) (by linarith))⟩
  obtain ⟨f, f1, f2⟩ := fv
  have ok : ∀ p, p ≠ m → p ≠ n → p ≠ o → ∃ v0 v1 v2, y (z p) = !₂[v0, v1, v2] ∧ OkM a r d α Q β Q' v0 v1 v2 := fun p p1 p2 p3 => by
    rcases uw p p1 p2 p3 with rfl | rfl; exacts [⟨_, _, _, yu, oku⟩, ⟨_, _, _, yw, okw⟩]
  refine drop_three k mn mo no hj (SA a r α Q) (SB β Q') ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ !₂[0, 1, r] !₂[q₀ - r, a, a * q₀] !₂[0, 1, 0]
    ⟨memA a0 (by ring) one_pos (by linarith) (by linarith), memB rfl one_pos (by linarith) (by linarith)⟩
    ⟨memA a0 (by ring) a0 (by have := mul_le_mul_of_nonneg_right q01 a0.le; linarith) (by have := mul_le_mul_of_nonneg_right q02 a0.le; linarith), by rw [yo, ip3]; linarith⟩
    ⟨memB rfl one_pos (by linarith) (by linarith), by rw [yo, ip3]; ring⟩ f f1 f2 (fun _ => 1) (fun _ => one_ne_zero) (fun p p1 p2 p3 => ?_) (fun p q p1 p2 p3 q1 q2 q3 pq => ?_)
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩ s hs; rw [smv]; exact ⟨s * κ, q, mul_pos hs h, h1, h2, v3 (by ring) (by ring) (by ring)⟩
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩ s hs; rw [smv]; exact ⟨s * κ, q, mul_pos hs h, h1, h2, v3 (by ring) (by ring) (by ring)⟩
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩ _ ⟨κ', q', h', h1', h2', rfl⟩
    obtain ⟨m1, m2⟩ := mean h h' h1 h1' h2 h2'
    have s := (add_pos h h').ne'
    rw [add3]; exact ⟨κ + κ', _, add_pos h h', m1, m2, v3 (by field_simp; ring) (by ring) (by field_simp; try ring)⟩
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩ _ ⟨κ', q', h', h1', h2', rfl⟩
    obtain ⟨m1, m2⟩ := mean h h' h1 h1' h2 h2'
    have s := (add_pos h h').ne'
    rw [add3]; exact ⟨κ + κ', _, add_pos h h', m1, m2, v3 (by ring) rfl (by field_simp)⟩
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩; rw [ym, ip3]; ring
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩; rw [yn, ip3]; ring
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩ _ ⟨κ', q', h', h1', h2', rfl⟩
    rw [ip3]
    have d : ∀ s : ℝ, 0 < (r ^ 2 + a ^ 2) + -r * (s + s) + (1 + a ^ 2) * (s * s) := fun s => by
      have : 0 ≤ (s - r) ^ 2 + a ^ 2 * s ^ 2 := by positivity
      linarith
    have := corners (A := r ^ 2 + a ^ 2) (B := -r) (C := 1 + a ^ 2) (by linarith) (d α) (d Q) h1 h2 h1' h2'
    have := mul_pos (mul_pos h h') this; linarith
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩ _ ⟨κ', q', h', h1', h2', rfl⟩
    rw [ip3]
    have d : ∀ s : ℝ, 0 < (1 : ℝ) + 0 * (s + s) + 1 * (s * s) := fun s => by have := mul_self_nonneg s; linarith
    have := corners (A := 1) (B := 0) (C := 1) (by linarith) (d β) (d Q') h1 h2 h1' h2'
    have := mul_pos (mul_pos h h') this; linarith
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩
    have s := mul_pos h a0
    rw [yn, pj3]; exact memB (by ring) (by linarith) (by have := mul_le_mul_of_nonneg_right (αβ.trans h1) s.le; linarith) (by have := mul_le_mul_of_nonneg_right (h2.trans QQ) s.le; linarith)
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩
    obtain ⟨b0, b1, b2⟩ := BA q h1 h2
    have := mul_pos h b0; have := mul_le_mul_of_nonneg_left b1 h.le; have := mul_le_mul_of_nonneg_left b2 h.le
    rw [ym, pj3]; exact memA a0 (by ring) (by linarith) (by linarith) (by linarith)
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩
    obtain ⟨b1, b2⟩ := AD q h1 h2
    have := mul_pos h (mul_pos J0 a0); have := mul_le_mul_of_nonneg_left b1 h.le; have := mul_le_mul_of_nonneg_left b2 h.le
    rw [yn, yo, pj3, pj3]; exact memB (by ring) (by linarith) (by linarith) (by linarith)
  · rintro _ ⟨κ, q, h, h1, h2, rfl⟩
    have e : (1 + d ^ 2) * (q / (1 + d ^ 2)) = q := mul_div_cancel₀ _ J0.ne'
    obtain ⟨b0, b1, b2⟩ := DA (q / (1 + d ^ 2)) (by rw [e]; exact h1) (by rw [e]; exact h2)
    have t := mul_pos h J0
    have b0 := mul_pos t b0; have b1 := mul_le_mul_of_nonneg_left b1 t.le; have b2 := mul_le_mul_of_nonneg_left b2 t.le
    generalize q / (1 + d ^ 2) = s at *
    subst e
    rw [ym, yo, pj3, pj3]; exact memA a0 (by ring) (by linarith) (by linarith) (by linarith)
  · obtain ⟨v0, v1, v2, e, ⟨v10, b1, b2, a0', a1, a2, c1, c2, d0, d1, d2⟩⟩ := ok p p1 p2 p3
    rw [one_smul, e, ym, yn, yo]; simp only [pj3]
    have := mul_pos J0 v10
    exact ⟨memA a0 (by ring) (by linarith) (by linarith) (by linarith), memB (by ring) (by linarith) (by linarith) (by linarith), memA a0 (by ring) (by linarith) (by linarith) (by linarith), memB (by ring) (by linarith) (by linarith) (by linarith)⟩
  · rcases uw p p1 p2 p3 with rfl | rfl <;> rcases uw q q1 q2 q3 with rfl | rfl
    · exact (lt_irrefl _ pq).elim
    · rw [yo, yu, yw]; simp only [ip3]; linarith
    · rw [yo, yu, yw]; simp only [ip3]; linarith
    · exact (lt_irrefl _ pq).elim

end PairTypes
